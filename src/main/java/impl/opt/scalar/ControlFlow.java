package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.Operand;
import impl.ir.Operand.Local;

import java.util.HashMap;
import java.util.List;
import java.util.Map;

final class ControlFlow {
    private final IrFunction fn;
    private final Map<String, BasicBlock> blocks;
    private final Map<String, List<String>> preds;

    ControlFlow(IrFunction fn) {
        this.fn = fn;
        blocks = fn.blockMap();
        preds = CfgAnalysis.predecessors(fn);
    }

    boolean run() {
        boolean changed = false;
        for (BasicBlock head : fn.blocks()) {
            if (head.terminator() instanceof Inst.Branch br) changed |= convert(head, br);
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

    private String armTarget(BasicBlock arm) {
        if (preds.get(arm.label()).size() != 1 || arm.instructions().size() > 5
                || !(arm.terminator() instanceof Inst.Jump jump)) return null;
        for (Inst inst : arm.instructions()) {
            if (inst instanceof Inst.Binary b) {
                if (!ScalarOptPass.safeBinary(b)) return null;
                switch (b.op()) {
                    case SHL, ASHR, LSHR -> {
                        if (!(b.right() instanceof Operand.IntConst c) || c.value() < 0
                                || c.value() >= ConstantFolding.width(b.def().type())) return null;
                    }
                    default -> {}
                }
            } else if (!(inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Gep
                    || inst instanceof Inst.Select || inst instanceof Inst.ExtractValue
                    || inst instanceof Inst.InsertValue || inst instanceof Inst.Jump)) return null;
        }
        return jump.targetLabel();
    }

    private boolean convert(BasicBlock head, Inst.Branch br) {
        BasicBlock t = blocks.get(br.trueLabel()), f = blocks.get(br.falseLabel());
        String tt = armTarget(t), ft = armTarget(f);
        BasicBlock merge;
        if (f.label().equals(tt)) merge = f;
        else if (t.label().equals(ft)) merge = t;
        else if (tt != null && tt.equals(ft)) merge = blocks.get(tt);
        else return false;
        if (merge == head || merge.phis().isEmpty()) return false;

        String yes = t == merge ? head.label() : t.label();
        String no = f == merge ? head.label() : f.label();
        if (t != merge) hoist(head, t);
        if (f != merge) hoist(head, f);
        for (Inst.Phi phi : merge.phis()) {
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

    private void hoist(BasicBlock head, BasicBlock arm) {
        for (Inst inst : arm.instructions()) {
            if (!inst.isTerminator()) head.insertBeforeTerminator(inst);
        }
        blocks.remove(arm.label());
    }
}
