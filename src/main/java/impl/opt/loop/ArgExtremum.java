package impl.opt.loop;

import impl.ir.*;
import impl.ir.Inst.CmpPred;
import impl.ir.Operand.Local;
import java.util.*;

/** Split a read-only search into two independent reductions. The second
 * chooses the first/last matching IV. Both loops use the normal vectorizer. */
final class ArgExtremum {
    private static final IrType I32 = IrType.I32.INSTANCE;

    static boolean split(IrFunction fn, BasicBlock pre, BasicBlock b, BasicBlock exit,
                         Map<BasicBlock,BasicBlock> guarded) {
        if (b.phis().size()!=3 || b.instructions().size()>36) return false;
        var defs = NaturalLoops.definitions(List.of(b));
        var c = NaturalLoops.unitCounter(b,pre,b,defs);
        if (c==null || c.predicate()!=CmpPred.SLT ||
                Unroll.smallConstantTrips(c.start(),c.bound(),c.predicate(),1)>0) return false;
        for (Inst i : b.instructions()) {
            if (!(i instanceof Inst.Phi || i instanceof Inst.Load || i.isTerminator() || Licm.pure(i))
                    || i instanceof Inst.Call) return false;
        }
        for (var p : b.phis()) {
            if (p==c.iv() || !(defs.get(p.valueFrom(b.label())) instanceof Inst.Select best)
                    || NaturalLoops.minMax(best,p.def(),defs)==null) continue;
            Inst.Phi pos = b.phis().stream().filter(q -> q!=p && q!=c.iv()).findFirst().orElseThrow();
            if (!(defs.get(pos.valueFrom(b.label())) instanceof Inst.Select idx)
                    || pos.def().type()!=I32 || p.def().type()!=I32
                    || pos.valueFrom(pre.label()) instanceof Operand.Undef
                    || p.valueFrom(pre.label()) instanceof Operand.Undef) continue;
            boolean takeTrue = best.falseValue().equals(p.def());
            Operand term = takeTrue ? best.trueValue() : best.falseValue();
            if (!(defs.get(best.condition()) instanceof Inst.ICmp cmp)) continue;
            CmpPred pred = cmp.left().equals(term) ? cmp.pred() : cmp.pred().swapOperands();
            if (!takeTrue) pred = pred.negate();
            boolean last = pred==CmpPred.SLE || pred==CmpPred.SGE;
            if (last && (!(c.start() instanceof Operand.IntConst start) || start.value()==Integer.MIN_VALUE)) continue;
            boolean shared = idx.condition().equals(best.condition())
                    && (takeTrue ? idx.trueValue() : idx.falseValue()).equals(c.iv().def())
                    && (takeTrue ? idx.falseValue() : idx.trueValue()).equals(pos.def());
            if (!shared && (last || !masked(defs,idx,term,p.def(),pos.def(),c.iv().def(),pred))) continue;

            // Only the two final updates and the counter may escape. Keep the
            // term's backward slice, excluding any loop-carried state.
            Set<Operand> allowed = Set.of(best.def(),idx.def(),c.iv().def(),c.next().def());
            for (var block : fn.blocks()) if (block!=b) for (var i : block.instructions())
                for (var use : i.uses()) if (defs.containsKey(use) && !allowed.contains(use)) return false;
            Set<Operand> need = new HashSet<>(List.of(term,c.next().def(),c.test().def()));
            var slice = new ArrayList<Inst>();
            var code = b.instructions();
            for (int i=code.size()-1;i>=0;i--) {
                Inst inst = code.get(i);
                if (inst.def()==null || !need.contains(inst.def()) || inst==c.iv()) continue;
                if (inst instanceof Inst.Phi) return false;
                slice.add(inst);
                need.addAll(inst.uses());
            }
            if (slice.stream().noneMatch(i -> i instanceof Inst.Load)) return false;
            Collections.reverse(slice);
            var prep = new BasicBlock(fn.freshLabel("argPre"));
            var scan = new BasicBlock(fn.freshLabel("argScan"));
            var done = new BasicBlock(fn.freshLabel("argDone"));
            Local iv = fn.freshReg(I32), acc = fn.freshReg(I32);
            Map<Operand,Operand> map = new HashMap<>();
            map.put(c.iv().def(),iv);
            for (var inst : slice) {
                Local dest = fn.freshReg(inst.def().type());
                scan.add(inst.copyWith(dest,x->map.getOrDefault(x,x),x->x));
                map.put(inst.def(),dest);
            }
            Operand identity = Operand.i32(last ? Integer.MIN_VALUE : Integer.MAX_VALUE);
            Operand match = Unroll.compare(fn,scan,CmpPred.EQ,map.get(term),best.def());
            Local item = fn.freshReg(I32), next = fn.freshReg(I32);
            scan.add(new Inst.Select(item,match,iv,identity));
            Operand better = Unroll.compare(fn,scan,last ? CmpPred.SGT : CmpPred.SLT,item,acc);
            scan.add(new Inst.Select(next,better,item,acc));
            scan.addPhi(NaturalLoops.merge(iv,c.start(),prep,map.get(c.next().def()),scan));
            scan.addPhi(NaturalLoops.merge(acc,identity,prep,next,scan));
            scan.add(new Inst.Branch(map.get(c.test().def()),scan.label(),done.label()));
            prep.add(new Inst.Jump(scan.label()));
            // Strict ties with the seed keep the initial position, even if
            // the input contains a value exactly equal to that seed.
            Operand found = last ? Unroll.compare(fn,done,CmpPred.NE,next,identity)
                    : Unroll.compare(fn,done,CmpPred.NE,best.def(),p.valueFrom(pre.label()));
            done.add(new Inst.Select(idx.def(),found,next,pos.valueFrom(pre.label())));
            done.add(new Inst.Jump(exit.label()));
            for (var phi : exit.phis()) phi.renamePredecessor(b.label(),done.label());
            code.removeIf(i -> i!=p && i!=best && i!=cmp && i!=c.iv() && !i.isTerminator()
                    && !need.contains(i.def()));
            ((Inst.Branch)b.terminator()).setFalseLabel(prep.label());
            fn.blocks().addAll(List.of(prep,scan,done));
            guarded.put(prep,scan);
            return true;
        }
        return false;
    }

    // A masked strict min/max uses a neutral sentinel in the value reduction
    // and the original predicate in the nested position select.
    private static boolean masked(Map<Operand,Inst> defs, Inst.Select idx, Operand term,
                                  Operand best, Operand pos, Operand iv, CmpPred pred) {
        if (!(defs.get(term) instanceof Inst.Select mask) || !mask.condition().equals(idx.condition())
                || !mask.falseValue().equals(Operand.i32(pred==CmpPred.SLT ? Integer.MAX_VALUE : Integer.MIN_VALUE))
                || !idx.falseValue().equals(pos) || !(defs.get(idx.trueValue()) instanceof Inst.Select take)
                || !take.trueValue().equals(iv) || !take.falseValue().equals(pos)
                || !(defs.get(take.condition()) instanceof Inst.ICmp cmp)) return false;
        return cmp.left().equals(mask.trueValue()) && cmp.right().equals(best) && cmp.pred()==pred
                || cmp.right().equals(mask.trueValue()) && cmp.left().equals(best) && cmp.pred().swapOperands()==pred;
    }
}
