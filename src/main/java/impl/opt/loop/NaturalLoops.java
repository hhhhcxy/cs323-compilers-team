package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.UnaryOperator;

final class NaturalLoops {
    private final IrFunction fn;
    private final Map<String, BasicBlock> blocks;
    private final Map<String, List<String>> preds;
    private final Set<BasicBlock> guarded = new HashSet<>();

    NaturalLoops(IrFunction fn) {
        this.fn = fn;
        blocks = fn.blockMap();
        preds = CfgAnalysis.predecessors(fn);
    }

    // Keep only the backedges, not a copy of every enclosing loop's blocks.
    private record Loop(BasicBlock head, List<String> latches, int size) {}

    private Set<String> members(BasicBlock head, List<String> latches) {
        Set<String> result = new HashSet<>();
        result.add(head.label());
        var work = new ArrayDeque<>(latches);
        while (!work.isEmpty()) {
            String next = work.pop();
            if (result.add(next)) work.addAll(preds.get(next));
        }
        return result;
    }

    private List<Loop> discover(CfgAnalysis.DominatorTree dom) {
        Map<BasicBlock, List<String>> backEdges = new LinkedHashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (String dest : block.successors()) {
                if (dom.dominates(dest, block.label()))
                    backEdges.computeIfAbsent(blocks.get(dest), k -> new ArrayList<>()).add(block.label());
            }
        }
        List<Loop> loops = new ArrayList<>();
        backEdges.forEach((head, latches) -> loops.add(new Loop(head, latches, members(head, latches).size())));
        loops.sort(Comparator.comparingInt(Loop::size));
        return loops;
    }

    void optimize(Map<String, IrModule.StructDef> structs) {
        var dom = CfgAnalysis.computeDominators(fn);
        List<Loop> loops = discover(dom);
        if (loops.isEmpty()) return;
        for (Loop loop : loops) rotate(loop);

        if (!guarded.isEmpty()) {
            dom = CfgAnalysis.computeDominators(fn);
            loops = discover(dom);
        }
        int beforeSplit = fn.blocks().size();
        Map<BasicBlock, BasicBlock> entries = new HashMap<>();
        for (Loop loop : loops) {
            BasicBlock pre = preheader(loop);
            if (pre != null) entries.put(loop.head(), pre);
        }
        if (fn.blocks().size() != beforeSplit) dom = CfgAnalysis.computeDominators(fn);
        var licm = new Licm(fn, structs, dom);
        for (Loop loop : loops) {
            BasicBlock pre = entries.get(loop.head());
            if (pre == null) continue;
            var body = members(loop.head(), loop.latches());
            licm.hoist(body, pre, guarded.contains(pre), loop.latches());
        }
        for (Loop loop : loops) {
            BasicBlock head = loop.head(), pre = entries.get(head);
            if (pre != null && loop.size() == 1 && preds.get(head.label()).size() == 2
                    && head.terminator() instanceof Inst.Branch br && br.trueLabel().equals(head.label()))
                Unroll.tryExpand(fn, pre, head, blocks.get(br.falseLabel()), br);
        }
    }

    private void addBlock(BasicBlock b) {
        fn.blocks().add(b);
        blocks.put(b.label(), b);
        preds.put(b.label(), new ArrayList<>());
    }

    private void terminate(BasicBlock block, Inst term) {
        for (String s : block.successors()) preds.get(s).remove(block.label());
        block.setTerminator(term);
        for (String s : block.successors()) preds.get(s).add(block.label());
    }

    private List<String> outside(Loop loop) {
        List<String> outside = new ArrayList<>(preds.get(loop.head().label()));
        outside.removeAll(loop.latches());
        return outside;
    }

    private BasicBlock preheader(Loop loop) {
        BasicBlock head = loop.head();
        List<String> outside = outside(loop);
        if (outside.isEmpty()) return null;
        if (outside.size() == 1) {
            BasicBlock pred = blocks.get(outside.get(0));
            if (pred.terminator() instanceof Inst.Jump) return pred;
        }
        BasicBlock pre = new BasicBlock(fn.freshLabel("preheader"));
        addBlock(pre);
        for (Inst.Phi phi : head.phis()) {
            List<Inst.PhiIncoming> inputs = new ArrayList<>();
            for (String label : outside) {
                inputs.add(new Inst.PhiIncoming(phi.valueFrom(label), label));
                phi.removePredecessor(label);
            }
            Operand value = inputs.get(0).value();
            if (inputs.size() > 1) {
                Local merged = fn.freshReg(phi.def().type());
                pre.add(new Inst.Phi(merged, inputs));
                value = merged;
            }
            phi.incomings().add(new Inst.PhiIncoming(value, pre.label()));
        }
        for (String label : outside) {
            BasicBlock b = blocks.get(label);
            terminate(b, b.terminator().copyWith(null, v -> v, s -> s.equals(head.label()) ? pre.label() : s));
        }
        terminate(pre, new Inst.Jump(head.label()));
        return pre;
    }

    private void rotate(Loop loop) {
        BasicBlock head = loop.head();
        if (loop.size() < 2 || loop.latches().size() != 1
                || !(head.terminator() instanceof Inst.Branch br)) return;
        List<String> outside = outside(loop);
        if (outside.size() != 1) return;
        BasicBlock latch = blocks.get(loop.latches().get(0));
        if (!(latch.terminator() instanceof Inst.Jump j) || !j.targetLabel().equals(head.label())) return;
        var body = members(head, loop.latches());
        BasicBlock first = blocks.get(br.trueLabel()), exit = blocks.get(br.falseLabel());
        if (!body.contains(first.label()) || body.contains(exit.label())
                || preds.get(first.label()).size() != 1 || !first.phis().isEmpty()) return;
        for (String label : body) {
            if (label.equals(head.label())) continue;
            for (String succ : blocks.get(label).successors()) if (!body.contains(succ)) return;
        }
        List<Inst.Phi> phis = head.phis();
        var code = head.instructions();
        if (code.size() - phis.size() - 1 > 12) return;
        List<Inst> tests = new ArrayList<>(code.subList(phis.size(), code.size() - 1));
        // A load here executes on exactly the same paths, including the last test.
        for (Inst inst : tests) if (!(inst instanceof Inst.Load) && !Licm.pure(inst)) return;

        BasicBlock pre = new BasicBlock(fn.freshLabel("preheader"));
        BasicBlock join = new BasicBlock(fn.freshLabel("loopExit"));
        Map<Operand, Operand> initial = new HashMap<>(), next = new HashMap<>();
        Set<Operand> temporaries = new HashSet<>(), needed = new HashSet<>();
        for (Inst inst : tests) temporaries.add(inst.def());
        for (Inst.Phi phi : phis) {
            initial.put(phi.def(), phi.valueFrom(outside.get(0)));
            next.put(phi.def(), phi.valueFrom(latch.label()));
            if (temporaries.contains(next.get(phi.def()))) needed.add(next.get(phi.def()));
        }
        for (String label : body) {
            if (needed.size() == temporaries.size()) break;
            if (label.equals(head.label())) continue;
            for (Inst inst : blocks.get(label).instructions())
                for (Operand op : inst.uses()) if (temporaries.contains(op)) needed.add(op);
        }

        // Reuse the old header as the guard. Each condition temporary used by
        // the body, like each old phi, represents the value of the current test.
        code.subList(0, code.size() - 1).clear();
        List<Inst.Phi> carried = new ArrayList<>();
        for (Inst inst : tests) {
            Local def = inst.def();
            Local start = fn.freshReg(def.type()), back = fn.freshReg(def.type());
            head.insertBeforeTerminator(inst.copyWith(start, v -> initial.getOrDefault(v, v), s -> s));
            latch.insertBeforeTerminator(inst.copyWith(back, v -> next.getOrDefault(v, v), s -> s));
            initial.put(def, start);
            next.put(def, back);
            if (needed.contains(def)) carried.add(merge(def, start, pre, back, latch));
        }
        for (Inst.Phi phi : phis) {
            Local def = phi.def();
            carried.add(merge(def, initial.get(def), pre, next.get(def), latch));
        }
        first.instructions().addAll(0, carried);
        mergeEscapes(fn, body, head, initial, latch, next, join, exit);
        addBlock(pre);
        addBlock(join);
        terminate(pre, new Inst.Jump(first.label()));
        terminate(join, new Inst.Jump(exit.label()));
        terminate(head, new Inst.Branch(initial.getOrDefault(br.condition(), br.condition()), pre.label(), join.label()));
        terminate(latch, new Inst.Branch(next.getOrDefault(br.condition(), br.condition()), first.label(), join.label()));
        guarded.add(pre);
    }

    static Inst.Phi merge(Local def, Operand a, BasicBlock fromA, Operand b, BasicBlock fromB) {
        return new Inst.Phi(def, List.of(new Inst.PhiIncoming(a, fromA.label()),
                new Inst.PhiIncoming(b, fromB.label())));
    }

    // Both transforms split a single exiting edge. A dedicated join also works
    // when the original exit has unrelated predecessors (and its own phis).
    static void mergeEscapes(IrFunction fn, Set<String> inside, BasicBlock oldSource,
                             Map<Operand, Operand> first, BasicBlock other, Map<Operand, Operand> second,
                             BasicBlock join, BasicBlock exit) {
        Map<Operand, Operand> merged = new HashMap<>();
        UnaryOperator<Operand> repair = v -> {
            if (!second.containsKey(v)) return v;
            return merged.computeIfAbsent(v, key -> {
                Local def = fn.freshReg(key.type());
                join.add(merge(def, first.getOrDefault(key, key), oldSource, second.get(key), other));
                return def;
            });
        };
        for (BasicBlock block : fn.blocks()) {
            if (!inside.contains(block.label()))
                for (Inst inst : block.instructions()) inst.replaceUses(repair);
        }
        for (Inst.Phi phi : exit.phis()) phi.renamePredecessor(oldSource.label(), join.label());
    }
}
