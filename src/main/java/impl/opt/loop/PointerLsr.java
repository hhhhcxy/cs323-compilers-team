package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

final class PointerLsr {
    private record Address(BasicBlock block, Inst.Gep gep, List<Operand> initial,
                           IrType element, long stride) {}

    private PointerLsr() {}

    static boolean hasCandidate(BasicBlock pre, BasicBlock body) {
        return !find(pre, body, body, List.of(body), 1).isEmpty();
    }

    static void reduce(IrFunction fn, BasicBlock pre, BasicBlock head, BasicBlock latch,
                       List<BasicBlock> region) {
        List<Address> addresses = find(pre, head, latch, region, 4);
        if (addresses.isEmpty()) return;
        Map<Operand, Operand> replacements = new HashMap<>();
        for (Address address : addresses) {
            Inst.Gep gep = address.gep();
            Local initial = fn.freshReg(IrType.Ptr.INSTANCE);
            Local pointer = fn.freshLocal("lsrPtr", IrType.Ptr.INSTANCE);
            Local next = fn.freshReg(IrType.Ptr.INSTANCE);
            pre.insertBeforeTerminator(new Inst.Gep(initial, gep.baseType(), gep.basePtr(), address.initial()));
            latch.insertBeforeTerminator(new Inst.Gep(next, address.element(), pointer,
                    List.of(Operand.i64(address.stride()))));
            head.addPhi(NaturalLoops.merge(pointer, initial, pre, next, latch));
            replacements.put(gep.def(), pointer);
            address.block().instructions().remove(gep);
        }
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) inst.replaceUses(v -> replacements.getOrDefault(v, v));
        }
    }

    private static List<Address> find(BasicBlock pre, BasicBlock head, BasicBlock latch,
                                      List<BasicBlock> region, int budget) {
        if (!(pre.terminator() instanceof Inst.Jump jump) || !jump.targetLabel().equals(head.label())
                || !(latch.terminator() instanceof Inst.Branch branch)) return List.of();
        boolean onTrue = branch.trueLabel().equals(head.label());
        if (onTrue == branch.falseLabel().equals(head.label())) return List.of();
        Map<Operand, Inst> defs = NaturalLoops.definitions(region);
        if (!(defs.get(branch.condition()) instanceof Inst.ICmp cmp)) return List.of();
        for (Inst.Phi phi : head.phis()) {
            Operand start = phi.valueFrom(pre.label()), back = phi.valueFrom(latch.label());
            if (phi.def().type() != IrType.I32.INSTANCE || start == null || !invariant(start, defs)
                    || !(defs.get(back) instanceof Inst.Binary update)) continue;
            int step = Unroll.constStep(update, phi.def());
            boolean onLeft = cmp.left().equals(back);
            if (step == 0 || !onLeft && !cmp.right().equals(back)) continue;
            CmpPred pred = onTrue ? cmp.pred() : cmp.pred().negate();
            if (!onLeft) pred = pred.swapOperands();
            Operand bound = onLeft ? cmp.right() : cmp.left();
            if (!invariant(bound, defs) || !cannotWrap(step, pred, bound)) continue;
            List<Address> addresses = new ArrayList<>();
            for (BasicBlock block : region) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Gep gep) {
                        Address address = match(block, gep, defs, phi.def(), start, step);
                        if (address != null) addresses.add(address);
                        if (addresses.size() == budget) return addresses;
                    }
                }
            }
            return addresses;
        }
        return List.of();
    }

    private static boolean invariant(Operand value, Map<Operand, Inst> defs) {
        return !(value instanceof Operand.Undef) && !defs.containsKey(value);
    }

    // Rotation establishes the continuation predicate for the initial IV.
    // Bound the last step as well, including the increment before loop exit.
    private static boolean cannotWrap(int step, CmpPred pred, Operand bound) {
        if (step > 0 && (pred == CmpPred.SLT || pred == CmpPred.SLE)) {
            long max = bound instanceof Operand.IntConst c ? c.value() : Integer.MAX_VALUE;
            return max - (pred == CmpPred.SLT ? 1 : 0) + step <= Integer.MAX_VALUE;
        }
        if (step < 0 && (pred == CmpPred.SGT || pred == CmpPred.SGE)) {
            long min = bound instanceof Operand.IntConst c ? c.value() : Integer.MIN_VALUE;
            return min + (pred == CmpPred.SGT ? 1 : 0) + step >= Integer.MIN_VALUE;
        }
        return false;
    }

    private static Address match(BasicBlock block, Inst.Gep gep, Map<Operand, Inst> defs,
                                 Operand iv, Operand start, int step) {
        List<Operand> indices = gep.indices();
        if (indices.size() < 2 || !(indices.get(0) instanceof Operand.IntConst zero) || zero.value() != 0
                || !invariant(gep.basePtr(), defs)) return null;
        int dimension = 0;
        long stride = 1;
        IrType type = gep.baseType();
        try {
            for (int i = 1; i < indices.size(); i++) {
                if (!(type instanceof IrType.Array array)) return null;
                type = array.element();
                if (dimension != 0) stride = Math.multiplyExact(stride, array.length());
                Operand index = indices.get(i);
                if (index.equals(iv)) {
                    if (dimension != 0) return null;
                    dimension = i;
                } else if (!invariant(index, defs)) return null;
            }
            if (dimension == 0 || stride <= 1) return null;
            List<Operand> initial = new ArrayList<>(indices);
            initial.set(dimension, start);
            return new Address(block, gep, initial, type, Math.multiplyExact(stride, step));
        } catch (ArithmeticException overflow) {
            return null;
        }
    }
}
