package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import impl.opt.loop.NaturalLoops.UnitCounter;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

/**
 * Strip-mine the OUTER induction variable of an already validated rectangular
 * nest. A vector lane owns a complete column. Even a non-associative inner
 * recurrence keeps its original order. Replay the epilogue in scalar order
 * so checksum recurrences and final conversions do not block parallelism.
 */
final class ColumnPack {
    private static final int W = 16;
    private static final IrType I32 = IrType.I32.INSTANCE;
    private static final IrType V = new IrType.Vector(W, I32);

    private ColumnPack() {}

    static boolean tryPack(IrFunction fn, BasicBlock pre, BasicBlock head, List<BasicBlock> prefix,
                           BasicBlock body, BasicBlock join, BasicBlock latch, UnitCounter j, UnitCounter k,
                           Map<Operand, Inst> defs, Map<BasicBlock, BasicBlock> guarded, Licm licm,
                           Map<String, IrModule.StructDef> structs) {
        if (body.phis().size() != 2 || head.phis().size() > 3 || body.instructions().size() > 40
                || j.predicate() != CmpPred.SLT || k.predicate() != CmpPred.SLT
                || !(pre.terminator() instanceof Inst.Jump) || !body.instructions().contains(k.next())
                || !body.instructions().contains(k.test())) return false;
        BasicBlock innerPre = prefix.get(prefix.size() - 1);
        Inst.Phi acc = body.phis().get(0) == k.iv() ? body.phis().get(1) : body.phis().get(0);
        Operand init = acc.valueFrom(innerPre.label()), last = acc.valueFrom(body.label());
        if (acc.def().type() != I32 || init == null || init instanceof Operand.Undef || defs.containsKey(init)
                || !body.instructions().contains(defs.get(last)) || last.equals(k.next().def())) return false;
        for (BasicBlock b : prefix) {
            for (Inst i : b.instructions()) {
                if (i instanceof Inst.Phi p && b == head && p.def().type() == I32) continue;
                if (!i.isTerminator() && !Licm.pure(i)) return false;
            }
        }

        // Only final, unit-stride j subscripts may vary between lanes.
        // Reject pointer chains rooted inside the nest, indirect subscripts,
        // scalar outer carry dependencies, and any side effect in the k loop.
        Set<Operand> columns = new HashSet<>();
        List<Operand> reads = new ArrayList<>();
        var inner = NaturalLoops.definitions(List.of(body));
        for (Inst i : body.instructions()) {
            if (i instanceof Inst.Phi || i.isTerminator() || i == k.next() || i == k.test()) continue;
            if (i instanceof Inst.Gep g) {
                if (defs.containsKey(g.basePtr()) || !(g.baseType() instanceof IrType.Array)
                        || !NaturalLoops.isI32Element(g, structs) || g.indices().size() < 2) return false;
                boolean row = false;
                for (int d = 0; d < g.indices().size(); d++) {
                    Operand x = g.indices().get(d);
                    if (x.equals(k.iv().def())) row = true;
                    else if (x.equals(j.iv().def()) && d == g.indices().size()-1 && row)
                        columns.add(g.def());
                    else if (defs.containsKey(x) || x instanceof Operand.Undef) return false;
                }
            } else if (i instanceof Inst.Load l) {
                if (l.def().type() != I32 || !(inner.get(l.address()) instanceof Inst.Gep)) return false;
                reads.add(l.address());
            } else {
                if (i instanceof Inst.Store || !LoopVectorize.supported(i)) return false;
                for (Operand x : i.uses())
                    if (x instanceof Operand.Undef || defs.containsKey(x) && !inner.containsKey(x)
                            || x.equals(k.test().def())) return false;
            }
        }
        if (reads.stream().noneMatch(columns::contains)) return false;
        List<Inst> post = new ArrayList<>();
        Operand result = last;
        if (!join.phis().isEmpty()) {
            if (join.phis().size() != 1 || !last.equals(join.phis().get(0).valueFrom(body.label()))) return false;
            result = join.phis().get(0).def();
        }
        var geps = NaturalLoops.geps(fn);
        for (BasicBlock b : join == latch ? List.of(join) : List.of(join, latch)) {
            for (Inst i : b.instructions()) {
                if (i.isTerminator() || i == j.test() || i == j.next() || b == join && i instanceof Inst.Phi) continue;
                if (i instanceof Inst.Store s) {
                    for (Operand ptr : reads)
                        if (!NaturalLoops.distinctMemoryRoots(licm, geps, ptr, s.address())) return false;
                } else if (!(i instanceof Inst.Load) && !Licm.pure(i)) return false;
                post.add(i);
            }
        }
        // Any carried j state other than the counter must be produced entirely
        // by the ordered epilogue. Nothing defined in the prefix can leak in.
        Set<Operand> available = new HashSet<>(List.of(result, j.next().def()));
        for (Inst.Phi p : head.phis()) available.add(p.def());
        for (Inst i : post) {
            for (Operand x : i.uses()) if (defs.containsKey(x) && !available.contains(x)) return false;
            if (i.def() != null) available.add(i.def());
        }
        for (Inst.Phi p : head.phis()) {
            Operand back = p.valueFrom(latch.label());
            if (back == null || defs.containsKey(back) && !available.contains(back)) return false;
        }
        if (post.size() > 20) return false;
        emit(fn, pre, head, body, latch, j, k, acc, init, last, columns, result, post, guarded, defs);
        return true;
    }

    private static void emit(IrFunction fn, BasicBlock pre, BasicBlock head, BasicBlock body, BasicBlock latch,
                             UnitCounter j, UnitCounter k, Inst.Phi acc, Operand init, Operand last,
                             Set<Operand> columns, Operand result, List<Inst> post,
                             Map<BasicBlock, BasicBlock> guarded, Map<Operand, Inst> defs) {
        BasicBlock pack = new BasicBlock(fn.freshLabel("columns"));
        BasicBlock loop = new BasicBlock(fn.freshLabel("columnK"));
        BasicBlock drain = new BasicBlock(fn.freshLabel("columnPost"));
        BasicBlock step = new BasicBlock(fn.freshLabel("columnStep"));
        BasicBlock tail = new BasicBlock(fn.freshLabel("columnTail"));
        // Leave 1..W columns to the old loop. This preserves all live-outs,
        // including arbitrary phis on the original exit edge. Avoid i32 wrap.
        Operand limit = Unroll.binary(fn, pre, BinOp.SUB, Unroll.wide(fn, pre, j.bound()), Operand.i64(W));
        Operand enough = Unroll.compare(fn, pre, CmpPred.SLT, Unroll.wide(fn, pre, j.start()), limit);
        Operand nonempty = Unroll.compare(fn, pre, CmpPred.SLT, k.start(), k.bound());
        pre.setTerminator(new Inst.Branch(Unroll.binary(fn, pre, BinOp.AND, enough, nonempty),
                pack.label(), tail.label()));
        Local col = fn.freshReg(I32), row = fn.freshReg(I32), sum = fn.freshReg(V);
        Local nextCol = Unroll.binary(fn, step, BinOp.ADD, col, Operand.i32(W));
        pack.addPhi(NaturalLoops.merge(col, j.start(), pre, nextCol, step));
        var emitter = new LoopVectorize.Emitter(fn, pack, loop, W);
        Operand initial = emitter.broadcast(init);
        Map<Operand, Operand> scalar = new HashMap<>(), wide = new HashMap<>();
        scalar.put(j.iv().def(), col);
        scalar.put(k.iv().def(), row);
        wide.put(acc.def(), sum);
        Function<Operand, Operand> vector = x -> wide.computeIfAbsent(x, v ->
                scalar.containsKey(v) ? emitter.splat(loop, scalar.get(v)) : emitter.broadcast(v));
        for (Inst i : body.instructions()) {
            if (i instanceof Inst.Phi || i.isTerminator() || i == k.test()) continue;
            if (i instanceof Inst.Gep || i == k.next() || i instanceof Inst.Load l && !columns.contains(l.address())) {
                Local dest = fn.freshReg(i.def().type());
                loop.add(i.copyWith(dest, x -> scalar.getOrDefault(x, x), s -> s));
                scalar.put(i.def(), dest);
            } else if (i instanceof Inst.Load l) {
                Local dest = fn.freshReg(V);
                loop.add(new Inst.Load(dest, scalar.get(l.address()), 4));
                wide.put(i.def(), dest);
            } else if (i instanceof Inst.Binary bin && bin.op().mayTrap()) {
                wide.put(i.def(), emitter.division(bin, vector.apply(bin.left())));
            } else if (i instanceof Inst.Select s && NaturalLoops.minMax(s, s.trueValue(), defs) != null) {
                wide.put(i.def(), emitter.minMax(loop, NaturalLoops.minMax(s, s.trueValue(), defs),
                        vector.apply(s.trueValue()), vector.apply(s.falseValue())));
            } else {
                Local dest = fn.freshReg(new IrType.Vector(W, i.def().type()));
                loop.add(i.copyWith(dest, vector, s -> s));
                wide.put(i.def(), dest);
            }
        }
        Operand finalVec = vector.apply(last), nextRow = scalar.get(k.next().def());
        loop.addPhi(NaturalLoops.merge(row, k.start(), pack, nextRow, loop));
        loop.addPhi(NaturalLoops.merge(sum, initial, pack, finalVec, loop));
        pack.add(new Inst.Jump(loop.label()));
        loop.add(new Inst.Branch(Unroll.compare(fn, loop, CmpPred.SLT, nextRow, k.bound()), loop.label(), drain.label()));

        Local lane = fn.freshReg(I32), value = fn.freshReg(I32);
        Map<Operand, Operand> names = new HashMap<>();
        drain.add(new Inst.ExtractElement(value, finalVec, lane));
        names.put(result, value);
        Operand index = Unroll.binary(fn, drain, BinOp.ADD, col, lane);
        names.put(j.iv().def(), index);
        names.put(j.next().def(), Unroll.binary(fn, drain, BinOp.ADD, index, Operand.i32(1)));
        for (Inst.Phi p : head.phis()) if (p != j.iv()) names.put(p.def(), fn.freshReg(I32));
        for (Inst i : post) {
            Local dest = i.def() == null ? null : fn.freshReg(i.def().type());
            drain.add(i.copyWith(dest, x -> names.getOrDefault(x, x), s -> s));
            if (dest != null) names.put(i.def(), dest);
        }
        Local inc = Unroll.binary(fn, drain, BinOp.ADD, lane, Operand.i32(1));
        drain.addPhi(NaturalLoops.merge(lane, Operand.i32(0), loop, inc, drain));
        drain.add(new Inst.Branch(Unroll.compare(fn, drain, CmpPred.SLT, inc, Operand.i32(W)), drain.label(), step.label()));
        for (Inst.Phi p : head.phis()) {
            Operand start = p.valueFrom(pre.label()), after = nextCol;
            if (p != j.iv()) {
                Local state = fn.freshReg(I32);
                Operand back = p.valueFrom(latch.label());
                after = names.getOrDefault(back, back);
                pack.addPhi(NaturalLoops.merge(state, start, pre, after, step));
                drain.addPhi(NaturalLoops.merge((Local) names.get(p.def()), state, loop, after, drain));
            }
            Local resume = fn.freshReg(I32);
            tail.addPhi(NaturalLoops.merge(resume, start, pre, after, step));
            p.removePredecessor(pre.label());
            p.incomings().add(new Inst.PhiIncoming(resume, tail.label()));
        }
        step.add(new Inst.Branch(Unroll.compare(fn, step, CmpPred.SLT, Unroll.wide(fn, step, nextCol), limit),
                pack.label(), tail.label()));
        tail.add(new Inst.Jump(head.label()));
        guarded.remove(pre);
        guarded.put(tail, head);
        fn.blocks().addAll(List.of(pack, loop, drain, step, tail));
    }
}
