package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.CfgAnalysis.DominatorTree;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.BitSet;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Mem2Reg {
    private static final int MAX_TOTAL_PHI_INPUTS = 50_000;
    private static final class Variable {
        final IrType type;
        final BitSet definitions = new BitSet();
        final BitSet liveSeed = new BitSet();
        Operand current;

        Variable(IrType type) {
            this.type = type;
            current = Operand.defaultZero(type);
        }

        void define(Operand value, Map<Variable, Operand> saved) {
            saved.putIfAbsent(this, current);
            current = value;
        }
    }

    private final IrFunction fn;
    private final DominatorTree tree;
    private final Map<String, BasicBlock> blocks;
    private final Map<Operand, Variable> variables = new LinkedHashMap<>();
    private final Map<String, Map<Variable, Inst.Phi>> phis = new LinkedHashMap<>();
    private final Replacements replacements = new Replacements();

    private Mem2Reg(IrFunction fn) {
        this.fn = fn;
        tree = CfgAnalysis.computeDominators(fn);
        blocks = fn.blockMap();
        var slots = MemoryOptPass.findSlots(fn, IrType::isInteger, (gep, type) -> false);
        slots.forEach((slot, type) -> variables.put(slot, new Variable(type)));
    }

    static void run(IrFunction fn) {
        CfgAnalysis.normalizeAndPruneUnreachable(fn);
        Mem2Reg pass = new Mem2Reg(fn);
        if (pass.variables.isEmpty()) return;
        pass.placePhis();
        pass.rename();
        pass.foldTrivialPhis();
        pass.replacements.apply(fn);
    }

    private void placePhis() {
        int nBlocks = fn.blocks().size();
        Map<String, Integer> blockIdx = new HashMap<>(nBlocks * 2);
        List<BasicBlock> blockList = fn.blocks();
        for (int i = 0; i < nBlocks; i++) {
            String label = blockList.get(i).label();
            blockIdx.put(label, i);
            phis.put(label, new LinkedHashMap<>());
        }

        // 入口活跃的种子是块内首次定义之前的读取。alloca 本身定义初始零值。
        for (int b = 0; b < nBlocks; b++) {
            BasicBlock block = blockList.get(b);
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Load load) {
                    Variable var = variables.get(load.address());
                    if (var != null && !var.definitions.get(b)) var.liveSeed.set(b);
                } else if (inst instanceof Inst.Store || inst instanceof Inst.Alloca) {
                    Operand slot = inst instanceof Inst.Store s ? s.address() : inst.def();
                    Variable var = variables.get(slot);
                    if (var != null) var.definitions.set(b);
                }
            }
        }

        var predMap = CfgAnalysis.predecessors(fn);
        int[][] preds = new int[nBlocks][];
        int[][] frontiers = new int[nBlocks][];
        for (int b = 0; b < nBlocks; b++) {
            String lbl = blockList.get(b).label();
            List<String> ps = predMap.getOrDefault(lbl, List.of());
            preds[b] = new int[ps.size()];
            for (int j = 0; j < ps.size(); j++) preds[b][j] = blockIdx.get(ps.get(j));
            Set<String> fs = tree.frontier(lbl);
            frontiers[b] = new int[fs.size()];
            int j = 0;
            for (String f : fs) frontiers[b][j++] = blockIdx.get(f);
        }

        BitSet liveIn = new BitSet(nBlocks);
        BitSet hasPhi = new BitSet(nBlocks);
        BitSet queued = new BitSet(nBlocks);
        int[] queue = new int[nBlocks];
        int totalPhiInputs = 0;

        var varIt = variables.entrySet().iterator();
        while (varIt.hasNext()) {
            Variable var = varIt.next().getValue();
            liveIn.clear();
            liveIn.or(var.liveSeed);
            int head = 0, tail = 0;
            for (int b = liveIn.nextSetBit(0); b >= 0; b = liveIn.nextSetBit(b + 1)) {
                queue[tail++] = b;
            }
            while (head < tail) {
                int cur = queue[head++];
                for (int pred : preds[cur]) {
                    if (!var.definitions.get(pred) && !liveIn.get(pred)) {
                        liveIn.set(pred);
                        queue[tail++] = pred;
                    }
                }
            }

            // 先计算该变量所需的 Phi 输入边总数，超预算时整变量保留在栈槽，防止多变量大汇合块耗尽 128MB 堆。
            hasPhi.clear();
            queued.clear();
            head = 0;
            tail = 0;
            for (int b = var.definitions.nextSetBit(0); b >= 0; b = var.definitions.nextSetBit(b + 1)) {
                queued.set(b);
                queue[tail++] = b;
            }
            int neededInputs = 0;
            while (head < tail) {
                int cur = queue[head++];
                for (int f : frontiers[cur]) {
                    if (!liveIn.get(f) || hasPhi.get(f)) continue;
                    hasPhi.set(f);
                    neededInputs += preds[f].length;
                    if (!queued.get(f)) {
                        queued.set(f);
                        queue[tail++] = f;
                    }
                }
            }
            if (neededInputs > 0 && totalPhiInputs + neededInputs > MAX_TOTAL_PHI_INPUTS) {
                varIt.remove();
                continue;
            }
            totalPhiInputs += neededInputs;
            for (int f = hasPhi.nextSetBit(0); f >= 0; f = hasPhi.nextSetBit(f + 1)) {
                BasicBlock fb = blockList.get(f);
                Inst.Phi phi = new Inst.Phi(fn.freshReg(var.type), List.of());
                fb.addPhi(phi);
                phis.get(fb.label()).put(var, phi);
            }
        }
    }

    private void rename() {
        // 显式栈先序遍历支配树。退出子树时只还原本块改过的变量。
        record Visit(String label, Map<Variable, Operand> restore) {}
        var stack = new ArrayDeque<Visit>();
        stack.push(new Visit(fn.entryBlock().label(), null));
        while (!stack.isEmpty()) {
            Visit visit = stack.pop();
            if (visit.restore() != null) {
                visit.restore().forEach((var, value) -> var.current = value);
                continue;
            }
            String label = visit.label();
            BasicBlock block = blocks.get(label);
            Map<Variable, Operand> saved = new HashMap<>();
            phis.get(label).forEach((var, phi) -> var.define(phi.dest(), saved));
            block.instructions().removeIf(inst -> promote(inst, saved));

            // CFG 规范化后每条前驱边只访问一次，包括循环回边。
            for (String succ : block.successors()) {
                phis.get(succ).forEach((var, phi) ->
                        phi.incomings().add(new Inst.PhiIncoming(var.current, label)));
            }
            stack.push(new Visit(label, saved));
            for (String child : tree.children(label)) stack.push(new Visit(child, null));
        }
    }

    private boolean promote(Inst inst, Map<Variable, Operand> saved) {
        if (inst instanceof Inst.Alloca a && variables.containsKey(a.dest())) {
            variables.get(a.dest()).define(Operand.defaultZero(a.allocatedType()), saved);
        } else if (inst instanceof Inst.Store store && variables.containsKey(store.address())) {
            variables.get(store.address()).define(replacements.resolve(store.value()), saved);
        } else if (inst instanceof Inst.Load load && variables.containsKey(load.address())) {
            replacements.put(load.dest(), variables.get(load.address()).current);
        } else {
            return false;
        }
        return true;
    }

    private void foldTrivialPhis() {
        // 重命名后不同路径可能给出同一个值。忽略自引用，只处理本轮新增的 Phi。
        Set<Inst.Phi> removed = new HashSet<>();
        boolean changed;
        do {
            changed = false;
            for (var group : phis.values()) {
                for (Inst.Phi phi : group.values()) {
                    if (removed.contains(phi)) continue;
                    Operand unique = uniqueIncoming(phi);
                    if (unique != null) {
                        replacements.put(phi.dest(), unique);
                        removed.add(phi);
                        changed = true;
                    }
                }
            }
        } while (changed);
        if (!removed.isEmpty()) {
            for (BasicBlock block : fn.blocks()) block.instructions().removeIf(removed::contains);
        }
    }

    private Operand uniqueIncoming(Inst.Phi phi) {
        Operand unique = null;
        for (Inst.PhiIncoming incoming : phi.incomings()) {
            Operand value = replacements.resolve(incoming.value());
            if (value.equals(phi.dest())) continue;
            if (unique != null && !unique.equals(value)) return null;
            unique = value;
        }
        return unique;
    }
}
