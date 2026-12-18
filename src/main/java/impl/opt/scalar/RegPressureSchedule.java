package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class RegPressureSchedule {
    private static final int MIN_INSTRUCTIONS = 8;
    private static final int MAX_INSTRUCTIONS = 2000;

    private RegPressureSchedule() {}

    static void run(IrFunction fn) {
        // Scalar layout changes also move vector kernels and their
        // epilogues. Leave the vectorizer's block and spill layout intact.
        boolean vector = fn.blocks().stream().flatMap(b -> b.instructions().stream())
                .anyMatch(i -> i.def() != null && i.def().type() instanceof IrType.Vector);
        if (!vector) {
            sinkAddresses(fn);
            layout(fn);
        }
        scheduleBlocks(fn);
    }

    // When every incoming pointer is &global[index], the integer phi
    // already carries all information needed to reconstruct the address.
    private static void mergeAddresses(BasicBlock block, Map<Operand, Inst.Gep> addresses) {
        List<Inst.Phi> phis = block.phis();
        for (Inst.Phi ptr : phis) {
            if (ptr.def().type() != IrType.Ptr.INSTANCE || ptr.incomings().isEmpty()) continue;
            Inst.Gep first = addresses.get(ptr.incomings().get(0).value());
            if (first == null) continue;
            for (Inst.Phi index : phis) {
                if (index.def().type() != IrType.I32.INSTANCE) continue;
                boolean same = true;
                for (var edge : ptr.incomings()) {
                    Inst.Gep g = addresses.get(edge.value());
                    if (g == null || !g.basePtr().equals(first.basePtr()) || !g.baseType().equals(first.baseType())
                            || !g.indices().get(1).equals(index.valueFrom(edge.blockLabel()))) {
                        same = false;
                        break;
                    }
                }
                if (!same) continue;
                Inst.Gep merged = new Inst.Gep(ptr.def(), first.baseType(), first.basePtr(),
                        List.of(Operand.i32(0), index.def()));
                block.instructions().remove(ptr);
                block.instructions().add(block.phis().size(), merged);
                addresses.put(ptr.def(), merged);
                break;
            }
        }
    }

    // Each use after a call, or in another block, can fold a cheap global
    // address into the memory operand instead of preserving a pointer.
    private static void sinkAddresses(IrFunction fn) {
        Map<Operand, Inst.Gep> addresses = new HashMap<>();
        for (BasicBlock b : fn.blocks()) {
            for (Inst inst : b.instructions()) {
                if (inst instanceof Inst.Gep g && g.basePtr() instanceof Operand.Global
                        && g.indices().size() == 2 && g.indices().get(0).equals(Operand.i32(0))
                        && g.indices().get(1) instanceof Local
                        && g.baseType() instanceof IrType.Array a
                        && a.element() == IrType.I32.INSTANCE)
                    addresses.put(g.def(), g);
            }
        }
        if (addresses.isEmpty()) return;
        for (BasicBlock block : fn.blocks()) mergeAddresses(block, addresses);
        Set<Operand> retained = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            Map<Operand, Local> available = new HashMap<>();
            var it = block.instructions().listIterator();
            while (it.hasNext()) {
                Inst inst = it.next();
                if (inst instanceof Inst.Gep gep) available.put(gep.def(), gep.def());
                if (inst instanceof Inst.Call call && !call.isPureIntrinsic()) available.clear();
                Operand ptr = inst instanceof Inst.Load load ? load.address()
                        : inst instanceof Inst.Store store ? store.address() : null;
                Inst.Gep gep = addresses.get(ptr);
                if (gep != null) {
                    Local nearby = available.get(ptr);
                    if (nearby == null) {
                        nearby = fn.freshReg(ptr.type());
                        it.previous();
                        it.add(gep.copyWith(nearby, v -> v, s -> s));
                        it.next();
                        available.put(ptr, nearby);
                    }
                    if (inst instanceof Inst.Load load) load.setAddress(nearby);
                    else ((Inst.Store) inst).setAddress(nearby);
                }
                for (Operand use : inst.uses()) if (addresses.containsKey(use)) retained.add(use);
            }
        }
        for (BasicBlock b : fn.blocks())
            b.instructions().removeIf(inst -> addresses.containsKey(inst.def()) && !retained.contains(inst.def()));
    }

    // Split after the last CFG cleanup. Keep all exits of a chained loop
    // off the hot path, including early exits before its final latch.
    private static void layout(IrFunction fn) {
        var dom = CfgAnalysis.computeDominators(fn);
        var order = dom.rpo();
        var preds = CfgAnalysis.predecessors(fn);
        var blocks = fn.blockMap();
        List<BasicBlock> cold = new ArrayList<>();
        // Short loops in recursive frames pay the extra exit jump on
        // every invocation. Reserve stubs there for multi-way joins.
        boolean recursive = order.stream().flatMap(b -> b.instructions().stream())
                .anyMatch(i -> i instanceof Inst.Call c && c.callee().equals(fn.name()));
        Map<String, List<String>> loops = new java.util.LinkedHashMap<>();
        for (BasicBlock latch : order) {
            for (String head : latch.successors()) {
                if (dom.dominates(head, latch.label()))
                    loops.computeIfAbsent(head, k -> new ArrayList<>()).add(latch.label());
            }
        }
        for (var entry : loops.entrySet()) {
            String head = entry.getKey();
            Set<String> body = new LinkedHashSet<>();
            body.add(head);
            var pending = new ArrayDeque<>(entry.getValue());
            while (!pending.isEmpty()) {
                String label = pending.pop();
                if (body.add(label)) pending.addAll(preds.get(label));
            }
            for (String label : body) {
                BasicBlock source = blocks.get(label);
                if (!(source.terminator() instanceof Inst.Branch br)
                        || br.trueLabel().equals(br.falseLabel())) continue;
                for (String target : source.successors()) {
                    BasicBlock exit = blocks.get(target);
                    if (exit == null || body.contains(target) || preds.get(target).size() < (recursive ? 3 : 2)
                            || exit.phis().isEmpty()) continue;
                    BasicBlock stub = new BasicBlock(fn.freshLabel("exitCopy"));
                    cold.add(stub);
                    stub.add(new Inst.Jump(target));
                    for (Inst.Phi phi : exit.phis()) phi.renamePredecessor(label, stub.label());
                    if (target.equals(br.trueLabel())) br.setTrueLabel(stub.label());
                    else br.setFalseLabel(stub.label());
                }
            }
        }
        fn.blocks().clear();
        fn.blocks().addAll(order);
        fn.blocks().addAll(cold);
    }

    private static void scheduleBlocks(IrFunction fn) {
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
        if (inst instanceof Inst.Call call) return call.isPureIntrinsic();
        return inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Select
                || inst instanceof Inst.Gep || inst instanceof Inst.ExtractValue || inst instanceof Inst.InsertValue
                || inst instanceof Inst.InsertElement || inst instanceof Inst.ExtractElement
                || inst instanceof Inst.ShuffleVector;
    }
}
