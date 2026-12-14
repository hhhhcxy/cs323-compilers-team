package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Unroll {
    private record Counter(Inst.Phi iv, Operand start, Operand bound, boolean inclusive) {}

    private Unroll() {}

    static void tryExpand(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit, Inst.Branch br) {
        if (body.instructions().size() > 30) return;
        Map<Operand, Inst> defs = new HashMap<>();
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Alloca || inst instanceof Inst.Call c && !c.callee().equals("@__spl_pow"))
                return;
            if (inst.def() != null) defs.put(inst.def(), inst);
        }
        if (!(defs.get(br.condition()) instanceof Inst.ICmp cmp)) return;
        List<Inst.Phi> phis = body.phis();
        for (Inst.Phi phi : phis) {
            if (!(phi.def().type() instanceof IrType.I32)) continue;
            Operand start = phi.valueFrom(pre.label()), next = phi.valueFrom(body.label());
            if (defs.containsKey(start) || start instanceof Operand.Undef
                    || !(defs.get(next) instanceof Inst.Binary add) || add.op() != BinOp.ADD) continue;
            if (!(add.left().equals(phi.def()) && add.right().equals(Operand.i32(1))
                    || add.right().equals(phi.def()) && add.left().equals(Operand.i32(1)))) continue;
            boolean left = cmp.left().equals(next);
            if (!left && !cmp.right().equals(next)) continue;
            Operand bound = left ? cmp.right() : cmp.left();
            CmpPred pred = left ? cmp.pred() : cmp.pred().swapOperands();
            if (defs.containsKey(bound) || bound instanceof Operand.Undef
                    || pred != CmpPred.SLT && pred != CmpPred.SLE) continue;
            expand(fn, pre, body, exit, phis, new Counter(phi, start, bound, pred == CmpPred.SLE));
            return;
        }
    }

    private static Local binary(IrFunction fn, BasicBlock block, BinOp op, Operand a, Operand b) {
        Local result = fn.freshReg(a.type());
        block.insertBeforeTerminator(new Inst.Binary(result, op, a, b));
        return result;
    }

    private static Local compare(IrFunction fn, BasicBlock block, CmpPred pred, Operand a, Operand b) {
        Local result = fn.freshReg(IrType.I1.INSTANCE);
        block.insertBeforeTerminator(new Inst.ICmp(result, pred, a, b));
        return result;
    }

    private static void expand(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                               List<Inst.Phi> phis, Counter counter) {
        BasicBlock main = new BasicBlock(fn.freshLabel("body4"));
        BasicBlock rem = new BasicBlock(fn.freshLabel("remPre"));
        BasicBlock done = new BasicBlock(fn.freshLabel("unrollExit"));

        // Extend before subtraction: the inclusive range can have 2^32 elements.
        // With an inclusive INT_MAX bound, the original induction may wrap.
        Local start = fn.freshReg(IrType.I64.INSTANCE), bound = fn.freshReg(IrType.I64.INSTANCE);
        pre.insertBeforeTerminator(new Inst.Cast(start, Inst.CastOp.SEXT, counter.start()));
        pre.insertBeforeTerminator(new Inst.Cast(bound, Inst.CastOp.SEXT, counter.bound()));
        Local trips = binary(fn, pre, BinOp.SUB, bound, start);
        if (counter.inclusive()) trips = binary(fn, pre, BinOp.ADD, trips, Operand.i64(1));
        Local enough = compare(fn, pre, CmpPred.SGE, trips, Operand.i64(4));
        if (counter.inclusive()) {
            Local safe = compare(fn, pre, CmpPred.SLT, counter.bound(), Operand.i32(Integer.MAX_VALUE));
            enough = binary(fn, pre, BinOp.AND, enough, safe);
        }
        Local chunks = binary(fn, pre, BinOp.LSHR, trips, Operand.i64(2));
        // Short trips and rejected ranges keep the original first iteration.
        pre.setTerminator(new Inst.Branch(enough, main.label(), tail.label()));

        Local count = fn.freshReg(IrType.I64.INSTANCE);
        Map<Operand, Operand> entry = new HashMap<>();
        for (Inst.Phi phi : phis) entry.put(phi.def(), fn.freshReg(phi.def().type()));
        Map<Operand, Operand> carried = entry;
        Map<Operand, Operand> last = entry;
        for (int lane = 0; lane < 4; lane++) {
            Map<Operand, Operand> values = new HashMap<>(carried);
            for (Inst inst : tail.instructions()) {
                if (inst instanceof Inst.Phi || inst.isTerminator()) continue;
                Local def = inst.def() == null ? null : fn.freshReg(inst.def().type());
                main.add(inst.copyWith(def, v -> values.getOrDefault(v, v), s -> s));
                if (def != null) values.put(inst.def(), def);
            }
            // Parallel update: every backedge reads from the same lane, even
            // for swaps or self-referential phis. Preserve the final lane's
            // *inputs* separately for uses of old phi results outside the loop.
            carried = new HashMap<>();
            for (Inst.Phi phi : phis) {
                Operand back = phi.valueFrom(tail.label());
                carried.put(phi.def(), values.getOrDefault(back, back));
            }
            last = values;
        }
        Local dec = binary(fn, main, BinOp.SUB, count, Operand.i64(1));
        main.addPhi(NaturalLoops.merge(count, chunks, pre, dec, main));
        for (Inst.Phi phi : phis) {
            Operand value = carried.get(phi.def());
            main.addPhi(NaturalLoops.merge((Local) entry.get(phi.def()), phi.valueFrom(pre.label()), pre, value, main));
            phi.incomings().add(new Inst.PhiIncoming(value, rem.label()));
        }
        Local more = compare(fn, main, CmpPred.SGT, dec, Operand.i64(0));
        main.add(new Inst.Branch(more, main.label(), rem.label()));
        Local leftover = compare(fn, rem, counter.inclusive() ? CmpPred.SLE : CmpPred.SLT,
                carried.get(counter.iv().def()), counter.bound());
        rem.add(new Inst.Branch(leftover, tail.label(), done.label()));

        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), rem, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(main, rem, done));
    }
}
