package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.Operand;
import impl.ir.Operand.Local;

import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class RegPressureSchedule {
    private static final int MIN_INSTRUCTIONS = 8;
    private static final int MAX_INSTRUCTIONS = 2000;

    private RegPressureSchedule() {}

    static void run(IrFunction fn) {
        List<List<Inst>> regions = new ArrayList<>();
        Map<Local, BasicBlock> owners = new HashMap<>();
        for (BasicBlock block : fn.blocks()) {
            List<Inst> instructions = block.instructions();
            int end = instructions.size() - (block.isTerminated() ? 1 : 0);
            int start = 0;
            while (start < end && instructions.get(start) instanceof Inst.Phi) start++;
            if (end - start < MIN_INSTRUCTIONS) continue;
            // Preserve the full prefix through the last alloca.
            for (int i = end - 1; i >= start; i--) {
                if (instructions.get(i) instanceof Inst.Alloca) {
                    start = i + 1;
                    break;
                }
            }
            if (start == end || end - start > MAX_INSTRUCTIONS) continue;
            List<Inst> middle = instructions.subList(start, end);
            regions.add(middle);
            for (Inst inst : middle) {
                if (movable(inst)) owners.put(inst.def(), block);
            }
        }
        if (owners.isEmpty()) return;

        Set<Local> liveOut = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand operand : inst.uses()) {
                    if (!(operand instanceof Local local)) continue;
                    BasicBlock owner = owners.get(local);
                    if (owner != null && (owner != block || inst.isTerminator() || inst instanceof Inst.Phi)) {
                        liveOut.add(local);
                    }
                }
            }
        }
        for (List<Inst> middle : regions) schedule(middle, liveOut);
    }

    private static void schedule(List<Inst> middle, Set<Local> liveOut) {
        int size = middle.size();
        Map<Local, Integer> defIndices = new HashMap<>();
        boolean[] pure = new boolean[size];
        boolean[] escapes = new boolean[size];
        int[] useCount = new int[size];
        int[] weight = new int[size];
        List<List<Integer>> dependencies = new ArrayList<>(size);

        for (int i = 0; i < size; i++) {
            Inst inst = middle.get(i);
            pure[i] = movable(inst);
            escapes[i] = pure[i] && liveOut.contains(inst.def());
            if (escapes[i]) useCount[i]++;
            List<Integer> deps = new ArrayList<>();
            for (Operand operand : inst.uses()) {
                Integer dep = defIndices.get(operand);
                if (dep == null) continue;
                useCount[dep]++;
                if (pure[dep]) deps.add(dep);
            }
            deps.sort((left, right) -> {
                int byWeight = Integer.compare(weight[right], weight[left]);
                return byWeight != 0 ? byWeight : Integer.compare(left, right);
            });
            dependencies.add(deps);
            if (inst.def() != null) defIndices.put(inst.def(), i);
            if (!pure[i]) continue;

            // Each distinct, already evaluated subtree holds one result register.
            weight[i] = 1;
            int held = 0;
            int previous = -1;
            for (int dep : deps) {
                if (dep == previous) continue;
                weight[i] = Math.max(weight[i], weight[dep] + held++);
                previous = dep;
            }
        }

        List<Inst> ordered = new ArrayList<>(size);
        boolean[] emitted = new boolean[size];
        int[] stack = new int[size];
        int[] nextDep = new int[size];
        for (int i = 0; i < size; i++) {
            if (!pure[i] || escapes[i]) emit(i, middle, dependencies, ordered, emitted, stack, nextDep);
        }
        // Keep unused pure roots when called independently of dead-code elimination.
        for (int i = 0; i < size; i++) {
            if (useCount[i] == 0) emit(i, middle, dependencies, ordered, emitted, stack, nextDep);
        }
        for (int i = 0; i < size; i++) middle.set(i, ordered.get(i));
    }

    private static void emit(int root, List<Inst> middle, List<List<Integer>> dependencies,
                             List<Inst> ordered, boolean[] emitted, int[] stack, int[] nextDep) {
        if (emitted[root]) return;
        stack[0] = root;
        int depth = 1;
        while (depth > 0) {
            int index = stack[depth - 1];
            List<Integer> deps = dependencies.get(index);
            if (nextDep[index] < deps.size()) {
                int dep = deps.get(nextDep[index]++);
                if (!emitted[dep]) stack[depth++] = dep;
            } else {
                emitted[index] = true;
                ordered.add(middle.get(index));
                depth--;
            }
        }
    }

    private static boolean movable(Inst inst) {
        if (inst instanceof Inst.Binary binary) {
            return ScalarOptPass.safeBinary(binary) && switch (binary.op()) {
                case SHL, LSHR, ASHR -> binary.right() instanceof Operand.IntConst
                        || binary.right() instanceof Operand.ConstVector || binary.right() instanceof Operand.ZeroInit;
                default -> true;
            };
        }
        return inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Select
                || inst instanceof Inst.Gep || inst instanceof Inst.ExtractValue || inst instanceof Inst.InsertValue
                || inst instanceof Inst.InsertElement || inst instanceof Inst.ExtractElement
                || inst instanceof Inst.ShuffleVector;
    }
}
