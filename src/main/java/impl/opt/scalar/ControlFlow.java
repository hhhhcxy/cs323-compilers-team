package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;

import java.util.HashMap;
import java.util.List;
import java.util.Map;

final class ControlFlow {
    private record Arm(String target, Inst.Store store) {}

    private final IrFunction fn;
    private final Map<String, BasicBlock> blocks;
    private final Map<String, List<String>> preds;
    private Map<Local, Inst> pointerDefs;

    ControlFlow(IrFunction fn) {
        this.fn = fn;
        blocks = fn.blockMap();
        preds = CfgAnalysis.predecessors(fn);
    }

    boolean run() {
        boolean changed = false;
        for (BasicBlock head : fn.blocks()) {
            if (!blocks.containsKey(head.label())) continue;
            while (head.terminator() instanceof Inst.Branch br
                    && (foldCondition(head, br, true) || foldCondition(head, br, false))) {
                changed = true;
            }
            if (head.terminator() instanceof Inst.Branch br) {
                // Only two existing i32 locations, both just read, no intervening effects.
                BasicBlock arm = blocks.get(br.trueLabel()), join = blocks.get(br.falseLabel());
                if (arm != null && join != null && arm != head && join != head && arm != join
                        && singleEntry(head, arm) && join.phis().isEmpty()
                        && arm.instructions().size() == 3 && arm.terminator() instanceof Inst.Jump j
                        && j.targetLabel().equals(join.label())
                        && arm.instructions().get(0) instanceof Inst.Store a
                        && arm.instructions().get(1) instanceof Inst.Store b
                        && a.value().type() instanceof IrType.I32 && b.value().type() instanceof IrType.I32
                        && writableAddress(a.address()) && writableAddress(b.address())) {
                    Inst.Load x = priorLoad(head, a), y = priorLoad(head, b);
                    if (x != null && y != null && x.dest().equals(b.value()) && y.dest().equals(a.value())) {
                        Local lo = fn.freshReg(a.value().type()), hi = fn.freshReg(b.value().type());
                        head.insertBeforeTerminator(new Inst.Select(lo, br.condition(), y.dest(), x.dest()));
                        head.insertBeforeTerminator(new Inst.Select(hi, br.condition(), x.dest(), y.dest()));
                        head.insertBeforeTerminator(new Inst.Store(lo, a.address()));
                        head.insertBeforeTerminator(new Inst.Store(hi, b.address()));
                        head.setTerminator(new Inst.Jump(join.label()));
                        preds.get(join.label()).remove(arm.label());
                        blocks.remove(arm.label());
                        preds.remove(arm.label());
                        changed = true;
                        continue;
                    }
                }
                changed |= convert(head, br);
            }
        }
        for (BasicBlock block : fn.blocks()) {
            if (blocks.containsKey(block.label()) && block != fn.entryBlock()
                    && block.instructions().size() == 1 && block.terminator() instanceof Inst.Jump jump) {
                changed |= bypass(block, blocks.get(jump.targetLabel()));
            }
        }
        fn.blocks().removeIf(b -> !blocks.containsKey(b.label()));
        changed |= foldPhis(fn);
        // Merging only renames predecessors, so the counts stay valid for a whole chain.
        for (BasicBlock a : CfgAnalysis.reversePostOrder(fn)) {
            if (!blocks.containsKey(a.label())) continue;
            while (a.terminator() instanceof Inst.Jump jump) {
                BasicBlock b = blocks.get(jump.targetLabel());
                if (b == a || b == fn.entryBlock() || preds.get(b.label()).size() != 1) break;
                a.instructions().remove(a.instructions().size() - 1);
                a.instructions().addAll(b.instructions());
                for (String next : b.successors()) {
                    for (Inst.Phi phi : blocks.get(next).phis()) phi.renamePredecessor(b.label(), a.label());
                }
                blocks.remove(b.label());
                changed = true;
            }
        }
        fn.blocks().removeIf(b -> !blocks.containsKey(b.label()));
        return changed;
    }

    static boolean foldPhis(IrFunction fn) {
        Map<Local, Operand> copies = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst.Phi phi : block.phis()) {
                if (phi.incomings().isEmpty()) continue;
                Operand first = phi.incomings().get(0).value();
                if (!phi.def().equals(first) && phi.incomings().stream().allMatch(i -> first.equals(i.value())))
                    copies.put(phi.def(), first);
            }
        }
        if (copies.isEmpty()) return false;
        for (var entry : copies.entrySet()) {
            Operand value = entry.getValue();
            while (value instanceof Local l && copies.containsKey(l)) value = copies.get(l);
            // Compress the whole chain even when blocks are out of dominance order.
            Local key = entry.getKey();
            while (copies.put(key, value) instanceof Local next && copies.containsKey(next)) key = next;
        }
        for (BasicBlock block : fn.blocks()) {
            block.instructions().removeIf(i -> i instanceof Inst.Phi && copies.containsKey(i.def()));
            for (Inst inst : block.instructions())
                inst.replaceUses(op -> op instanceof Local l ? copies.getOrDefault(l, l) : op);
        }
        return true;
    }

    private boolean bypass(BasicBlock empty, BasicBlock target) {
        if (empty == target) return false;
        List<String> incoming = preds.get(empty.label());
        List<String> direct = preds.get(target.label());
        if (!target.phis().isEmpty()) {
            if (incoming.size() != 1 || direct.contains(incoming.get(0))) return false;
            for (Inst.Phi phi : target.phis()) phi.renamePredecessor(empty.label(), incoming.get(0));
        }
        direct.remove(empty.label());
        for (String label : incoming) {
            BasicBlock p = blocks.get(label);
            if (p.terminator() instanceof Inst.Branch br) {
                if (br.trueLabel().equals(empty.label())) br.setTrueLabel(target.label());
                if (br.falseLabel().equals(empty.label())) br.setFalseLabel(target.label());
                if (br.trueLabel().equals(br.falseLabel())) p.setTerminator(new Inst.Jump(target.label()));
            } else {
                p.setTerminator(new Inst.Jump(target.label()));
            }
            if (!direct.contains(label)) direct.add(label);
        }
        blocks.remove(empty.label());
        return true;
    }

    private static int pureInstCost(Inst inst) {
        // Pointer range checks are conditional on valid, nonempty index
        // intervals. Keep their address calculations behind that guard.
        if (inst instanceof Inst.ICmp cmp && cmp.left().type() == IrType.Ptr.INSTANCE) return -1;
        if (inst instanceof Inst.Binary b) {
            if (!ScalarOptPass.safeBinary(b)) return -1;
            return switch (b.op()) {
                case SHL, ASHR, LSHR -> b.right() instanceof Operand.IntConst c && c.value() >= 0
                        && c.value() < ConstantFolding.width(b.def().type()) ? 1 : -1;
                case SDIV, SREM -> 4;
                case MUL -> 2;
                default -> 1;
            };
        }
        return inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Gep
                || inst instanceof Inst.Select || inst instanceof Inst.ExtractValue
                || inst instanceof Inst.InsertValue ? 1 : -1;
    }

    private static boolean withinBudget(List<Inst> instructions, int end, int budget) {
        for (int i = 0; i < end; i++) {
            int cost = pureInstCost(instructions.get(i));
            if (cost < 0 || (budget -= cost) < 0) return false;
        }
        return true;
    }

    private boolean singleEntry(BasicBlock head, BasicBlock arm) {
        return arm != null && arm != head && arm != fn.entryBlock()
                && preds.get(arm.label()).size() == 1 && preds.get(arm.label()).get(0).equals(head.label())
                && arm.phis().isEmpty();
    }

    private boolean foldCondition(BasicBlock head, Inst.Branch br, boolean and) {
        if (br.trueLabel().equals(br.falseLabel())) return false;
        String sharedLabel = and ? br.falseLabel() : br.trueLabel();
        BasicBlock next = blocks.get(and ? br.trueLabel() : br.falseLabel());
        if (!singleEntry(head, next) || !(next.terminator() instanceof Inst.Branch second)) return false;
        String otherLabel = and ? second.trueLabel() : second.falseLabel();
        if (!(and ? second.falseLabel() : second.trueLabel()).equals(sharedLabel)
                || otherLabel.equals(next.label())
                || !withinBudget(next.instructions(), next.instructions().size() - 1, 8)) return false;

        BasicBlock shared = blocks.get(sharedLabel), other = blocks.get(otherLabel);
        if (shared == null || other == null) return false;
        var sharedPhis = shared.phis();
        for (Inst.Phi phi : sharedPhis) {
            Operand direct = phi.valueFrom(head.label());
            if (direct == null || !direct.equals(phi.valueFrom(next.label()))) return false;
        }
        var otherPhis = other.phis();
        var otherPreds = preds.get(otherLabel);
        if (other != shared && !otherPhis.isEmpty() && otherPreds.contains(head.label())) return false;

        hoist(head, next);
        for (Inst.Phi phi : sharedPhis) phi.removePredecessor(next.label());
        preds.get(sharedLabel).remove(next.label());
        if (other == shared) {
            head.setTerminator(new Inst.Jump(sharedLabel));
        } else {
            Local condition = fn.freshReg(IrType.I1.INSTANCE);
            head.insertBeforeTerminator(new Inst.Select(condition, br.condition(),
                    and ? second.condition() : Operand.i1(true),
                    and ? Operand.i1(false) : second.condition()));
            for (Inst.Phi phi : otherPhis) phi.renamePredecessor(next.label(), head.label());
            otherPreds.remove(next.label());
            if (!otherPreds.contains(head.label())) otherPreds.add(head.label());
            head.setTerminator(new Inst.Branch(condition,
                    and ? otherLabel : sharedLabel, and ? sharedLabel : otherLabel));
        }
        return true;
    }

    private Arm armTarget(BasicBlock head, BasicBlock arm) {
        if (!singleEntry(head, arm) || !(arm.terminator() instanceof Inst.Jump jump)) return null;
        List<Inst> instructions = arm.instructions();
        int end = instructions.size() - 1;
        Inst.Store store = end > 0 && instructions.get(end - 1) instanceof Inst.Store s ? s : null;
        if (!withinBudget(instructions, store == null ? end : end - 1, store == null ? 12 : 10)) return null;
        return new Arm(jump.targetLabel(), store);
    }

    private boolean convert(BasicBlock head, Inst.Branch br) {
        if (br.trueLabel().equals(br.falseLabel())) return false;
        BasicBlock t = blocks.get(br.trueLabel()), f = blocks.get(br.falseLabel());
        if (t == null || f == null) return false;
        Arm ta = armTarget(head, t), fa = armTarget(head, f);
        BasicBlock merge;
        if (ta != null && f.label().equals(ta.target())) merge = f;
        else if (fa != null && t.label().equals(fa.target())) merge = t;
        else if (ta != null && fa != null && ta.target().equals(fa.target())) merge = blocks.get(ta.target());
        else return false;
        if (merge == null || merge == head) return false;

        String yes = t == merge ? head.label() : t.label();
        String no = f == merge ? head.label() : f.label();
        Inst.Store storeT = t == merge ? null : ta.store();
        Inst.Store storeF = f == merge ? null : fa.store();
        List<Inst.Phi> phis = merge.phis();
        Operand address = null, trueValue = null, falseValue = null;
        if (storeT != null || storeF != null) {
            if (t != merge && f != merge) {
                if (storeT == null || storeF == null || !storeT.address().equals(storeF.address())
                        || !storeT.value().type().equals(storeF.value().type())
                        || preds.get(merge.label()).contains(head.label())
                        || defines(t, storeT.address()) || defines(f, storeT.address())) return false;
                address = storeT.address();
                trueValue = storeT.value();
                falseValue = storeF.value();
            } else {
                Inst.Store store = storeT != null ? storeT : storeF;
                Inst.Load prior = priorLoad(head, store);
                if (prior == null || !writableAddress(store.address())) return false;
                address = store.address();
                trueValue = storeT != null ? storeT.value() : prior.dest();
                falseValue = storeF != null ? storeF.value() : prior.dest();
            }
        } else if (phis.isEmpty()) return false;

        if (t != merge) hoist(head, t);
        if (f != merge) hoist(head, f);
        if (address != null) {
            Local selected = fn.freshReg(trueValue.type());
            head.insertBeforeTerminator(new Inst.Select(selected, br.condition(), trueValue, falseValue));
            head.insertBeforeTerminator(new Inst.Store(selected, address));
        }
        for (Inst.Phi phi : phis) {
            Local dest = fn.freshReg(phi.def().type());
            head.insertBeforeTerminator(new Inst.Select(dest, br.condition(), phi.valueFrom(yes), phi.valueFrom(no)));
            phi.removePredecessor(yes);
            phi.removePredecessor(no);
            phi.incomings().add(new Inst.PhiIncoming(dest, head.label()));
        }
        List<String> incoming = preds.get(merge.label());
        incoming.remove(yes);
        incoming.remove(no);
        incoming.add(head.label());
        head.setTerminator(new Inst.Jump(merge.label()));
        return true;
    }

    private static boolean defines(BasicBlock block, Operand operand) {
        return operand instanceof Local local
                && block.instructions().stream().anyMatch(inst -> local.equals(inst.def()));
    }

    private static Inst.Load priorLoad(BasicBlock head, Inst.Store store) {
        List<Inst> instructions = head.instructions();
        for (int i = instructions.size() - 2; i >= 0; i--) {
            Inst inst = instructions.get(i);
            if (inst instanceof Inst.Store || inst instanceof Inst.Call) break;
            if (inst instanceof Inst.Load load && load.address().equals(store.address())
                    && load.dest().type().equals(store.value().type())) return load;
        }
        return null;
    }

    private boolean writableAddress(Operand address) {
        // SPL globals, stack objects, and array parameters are writable.
        if (address instanceof Operand.Global) return true;
        if (pointerDefs == null) {
            pointerDefs = new HashMap<>();
            for (BasicBlock block : blocks.values()) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Alloca || inst instanceof Inst.Gep)
                        pointerDefs.put(inst.def(), inst);
                }
            }
        }
        while (pointerDefs.get(address) instanceof Inst.Gep gep) address = gep.basePtr();
        return address instanceof Operand.Global || pointerDefs.get(address) instanceof Inst.Alloca
                || fn.parameters().contains(address);
    }

    private void hoist(BasicBlock head, BasicBlock arm) {
        for (Inst inst : arm.instructions()) {
            if (!inst.isTerminator() && !(inst instanceof Inst.Store)) head.insertBeforeTerminator(inst);
        }
        blocks.remove(arm.label());
        preds.remove(arm.label());
    }
}
