package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class LoopUnswitch {
    private LoopUnswitch() {}

    static boolean tryUnswitch(IrFunction fn, BasicBlock head, BasicBlock outside, Set<String> members,
                               Map<String, List<String>> preds, CfgAnalysis.DominatorTree dom) {
        if (members.size() < 2 || members.size() > 8 || fn.blocks().size() >= 200) return false;
        Map<String, BasicBlock> region = new LinkedHashMap<>();
        Map<Operand, String> locations = new HashMap<>();
        Map<Operand, Inst.ICmp> comparisons = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            if (members.contains(block.label())) region.put(block.label(), block);
            for (Inst inst : block.instructions()) {
                if (inst.def() != null) locations.put(inst.def(), block.label());
                if (inst instanceof Inst.ICmp cmp) comparisons.put(cmp.def(), cmp);
            }
        }
        List<BasicBlock> exiting = new ArrayList<>();
        String exit = null;
        BasicBlock candidate = null;
        Inst.ICmp invariantTest = null;
        int size = 0;
        for (BasicBlock block : region.values()) {
            size += block.instructions().size();
            if (size > 40 || block.terminator() instanceof Inst.Ret) return false;
            for (Inst inst : block.instructions()) if (inst instanceof Inst.Alloca) return false;
            for (String pred : preds.get(block.label())) {
                if (!members.contains(pred) && (block != head || !pred.equals(outside.label())))
                    return false;
            }
            for (String succ : block.successors()) {
                if (members.contains(succ)) continue;
                if (exit != null && !exit.equals(succ)) return false;
                exit = succ;
                exiting.add(block);
            }
            if (candidate == null && block != head && block.terminator() instanceof Inst.Branch br
                    && !br.trueLabel().equals(br.falseLabel()) && members.contains(br.trueLabel())
                    && members.contains(br.falseLabel())) {
                if (available(br.condition(), fn, locations, members, dom, head)) candidate = block;
                else {
                    // SPL emits integer comparisons beside their branches.
                    // Materialize a comparison of two available operands at dispatch.
                    Inst.ICmp cmp = comparisons.get(br.condition());
                    if (cmp != null && available(cmp.left(), fn, locations, members, dom, head)
                            && available(cmp.right(), fn, locations, members, dom, head)) {
                        candidate = block;
                        invariantTest = cmp;
                    }
                }
            }
        }
        if (candidate == null || exit == null || fn.blocks().size() + region.size() + 2 >= 200) return false;
        unswitch(fn, head, outside, region, candidate, invariantTest, exiting, fn.blockMap().get(exit));
        return true;
    }

    private static boolean available(Operand value, IrFunction fn, Map<Operand, String> locations,
                                     Set<String> members, CfgAnalysis.DominatorTree dom, BasicBlock head) {
        String def = locations.get(value);
        return value instanceof Operand.IntConst || fn.parameters().contains(value)
                || def != null && !members.contains(def) && dom.dominates(def, head.label());
    }

    private record Copy(Map<String, BasicBlock> blocks, Map<Operand, Operand> values) {
        Operand value(Operand original) { return values.getOrDefault(original, original); }
        String label(String original) { return blocks.get(original).label(); }
    }

    private static Copy cloneLoop(IrFunction fn, Map<String, BasicBlock> region, BasicBlock candidate,
                                  BasicBlock outside, BasicBlock dispatch, BasicBlock exit,
                                  BasicBlock merge, boolean takeTrue) {
        Map<String, BasicBlock> blocks = new LinkedHashMap<>();
        Map<Operand, Operand> values = new HashMap<>();
        for (BasicBlock block : region.values()) {
            blocks.put(block.label(), new BasicBlock(fn.freshLabel(takeTrue ? "unswitchTrue" : "unswitchFalse")));
            for (Inst inst : block.instructions()) {
                if (inst.def() != null) values.put(inst.def(), fn.freshReg(inst.def().type()));
            }
        }
        Copy copy = new Copy(blocks, values);
        for (BasicBlock original : region.values()) {
            BasicBlock cloned = blocks.get(original.label());
            for (Inst inst : original.instructions()) {
                if (original == candidate && inst instanceof Inst.Branch br) {
                    cloned.add(new Inst.Jump(copy.label(takeTrue ? br.trueLabel() : br.falseLabel())));
                } else {
                    cloned.add(inst.copyWith((Local) values.get(inst.def()), copy::value, label -> {
                        if (region.containsKey(label)) return copy.label(label);
                        if (inst instanceof Inst.Phi && label.equals(outside.label())) return dispatch.label();
                        if (label.equals(exit.label())) return merge.label();
                        return label;
                    }));
                }
            }
        }
        return copy;
    }

    private static void unswitch(IrFunction fn, BasicBlock head, BasicBlock outside,
                                 Map<String, BasicBlock> region, BasicBlock candidate, Inst.ICmp invariantTest,
                                 List<BasicBlock> exiting, BasicBlock exit) {
        BasicBlock merge = new BasicBlock(fn.freshLabel("unswitchExit"));
        BasicBlock dispatch = outside;
        if (!(outside.terminator() instanceof Inst.Jump)) {
            dispatch = new BasicBlock(fn.freshLabel("unswitchDispatch"));
            String label = dispatch.label();
            outside.setTerminator(outside.terminator().copyWith(null, v -> v,
                    s -> s.equals(head.label()) ? label : s));
        }
        Copy yes = cloneLoop(fn, region, candidate, outside, dispatch, exit, merge, true);
        Copy no = cloneLoop(fn, region, candidate, outside, dispatch, exit, merge, false);
        List<Copy> copies = List.of(yes, no);
        Operand condition = invariantTest == null ? ((Inst.Branch) candidate.terminator()).condition()
                : Unroll.compare(fn, dispatch, invariantTest.pred(), invariantTest.left(), invariantTest.right());
        dispatch.setTerminator(new Inst.Branch(condition, yes.label(head.label()), no.label(head.label())));

        for (Inst.Phi phi : exit.phis()) {
            List<Inst.PhiIncoming> inputs = new ArrayList<>();
            for (BasicBlock source : exiting) {
                addInputs(inputs, copies, source, phi.valueFrom(source.label()));
                phi.removePredecessor(source.label());
            }
            Local value = fn.freshReg(phi.def().type());
            merge.addPhi(new Inst.Phi(value, inputs));
            phi.incomings().add(new Inst.PhiIncoming(value, merge.label()));
        }
        Map<Operand, Operand> escapes = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            if (region.containsKey(block.label())) continue;
            for (Inst inst : block.instructions()) {
                inst.replaceUses(v -> {
                    if (!yes.values().containsKey(v)) return v;
                    return escapes.computeIfAbsent(v, key -> {
                        List<Inst.PhiIncoming> inputs = new ArrayList<>();
                        for (BasicBlock source : exiting) addInputs(inputs, copies, source, key);
                        Local value = fn.freshReg(key.type());
                        merge.addPhi(new Inst.Phi(value, inputs));
                        return value;
                    });
                });
            }
        }
        merge.add(new Inst.Jump(exit.label()));
        if (dispatch != outside) fn.blocks().add(dispatch);
        for (Copy copy : copies) fn.blocks().addAll(copy.blocks().values());
        fn.blocks().add(merge);
    }

    private static void addInputs(List<Inst.PhiIncoming> inputs, List<Copy> copies,
                                  BasicBlock source, Operand value) {
        for (Copy copy : copies)
            inputs.add(new Inst.PhiIncoming(copy.value(value), copy.label(source.label())));
    }
}
