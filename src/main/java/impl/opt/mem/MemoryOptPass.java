package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.opt.OptimizationPass;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.BiPredicate;
import java.util.function.Predicate;

public final class MemoryOptPass implements OptimizationPass {
    static final Set<String> RUNTIME = Set.of("@read", "@write", "@__spl_pow");

    @Override
    public String name() {
        return "mem";
    }

    @Override
    public void run(IrModule module) {
        var structs = module.structMap();
        for (IrFunction fn : module.functions()) {
            if (fn.blocks().isEmpty()) continue;
            fn.syncSerialFloor();
            Sroa.run(fn, structs);
            Mem2Reg.run(fn);
        }
        Map<String, CallEffects> effects = callEffects(module);
        for (IrFunction fn : module.functions()) {
            if (!fn.blocks().isEmpty()) LocalMemory.run(fn, effects, structs);
        }
    }

    static final class CallEffects {
        private final Set<Operand.Global> readGlobals = new HashSet<>();
        private final Set<Operand.Global> writtenGlobals = new HashSet<>();
        private boolean readsPtrParam;
        private boolean writesPtrParam;
        private boolean unknownExternal;

        Set<Operand.Global> readGlobals() { return readGlobals; }
        Set<Operand.Global> writtenGlobals() { return writtenGlobals; }
        boolean readsPtrParam() { return readsPtrParam; }
        boolean writesPtrParam() { return writesPtrParam; }
        boolean unknownExternal() { return unknownExternal; }

        private boolean access(Operand root, boolean write) {
            if (root instanceof Operand.Global global) {
                return (write ? writtenGlobals : readGlobals).add(global);
            }
            if (root == null) {
                if (unknownExternal) return false;
                unknownExternal = true;
            } else if (write) {
                if (writesPtrParam) return false;
                writesPtrParam = true;
            } else {
                if (readsPtrParam) return false;
                readsPtrParam = true;
            }
            return true;
        }

        private boolean include(CallEffects callee, List<Operand> pointerRoots) {
            if (unknownExternal) return false;
            if (callee.unknownExternal) return access(null, true);
            boolean changed = readGlobals.addAll(callee.readGlobals);
            changed |= writtenGlobals.addAll(callee.writtenGlobals);
            // Pointer effects become global or parameter effects at the call site.
            for (Operand root : pointerRoots) {
                if (callee.readsPtrParam) changed |= access(root, false);
                if (callee.writesPtrParam) changed |= access(root, true);
            }
            return changed;
        }
    }

    private record CallSite(CallEffects callee, List<Operand> pointerRoots) {}

    static Operand pointerRoot(Operand ptr, Map<Operand, Inst.Gep> geps) {
        Inst.Gep gep;
        while ((gep = geps.get(ptr)) != null) ptr = gep.basePtr();
        return ptr;
    }

    static Map<String, CallEffects> callEffects(IrModule module) {
        Map<String, CallEffects> effects = new LinkedHashMap<>();
        for (IrFunction fn : module.functions()) {
            if (!fn.blocks().isEmpty()) effects.put(fn.name(), new CallEffects());
        }
        Map<String, List<CallSite>> calls = new HashMap<>();
        Map<String, Set<String>> callers = new HashMap<>();
        for (IrFunction fn : module.functions()) {
            CallEffects summary = effects.get(fn.name());
            if (summary == null) continue;
            Set<Operand> locals = new HashSet<>();
            Map<Operand, Inst.Gep> geps = new HashMap<>();
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Alloca alloca) locals.add(alloca.dest());
                    if (inst instanceof Inst.Gep gep) geps.put(gep.dest(), gep);
                }
            }
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Load load) {
                        recordAccess(summary, load.address(), false, fn, locals, geps);
                    } else if (inst instanceof Inst.Store store) {
                        recordAccess(summary, store.address(), true, fn, locals, geps);
                        if (store.value().type() instanceof IrType.Ptr) summary.access(null, true);
                    } else if (inst instanceof Inst.Call call && !call.isPureIntrinsic()
                            && !RUNTIME.contains(call.callee())) {
                        if (call.callee().equals("@memset") && !call.args().isEmpty()) {
                            recordAccess(summary, call.args().get(0), true, fn, locals, geps);
                            continue;
                        }
                        CallEffects callee = effects.get(call.callee());
                        if (callee == null) {
                            summary.access(null, true);
                            continue;
                        }
                        List<Operand> roots = List.of();
                        for (Operand arg : call.args()) {
                            if (!(arg.type() instanceof IrType.Ptr)) continue;
                            Operand root = pointerRoot(arg, geps);
                            if (locals.contains(root)) continue;
                            if (roots.isEmpty()) roots = new ArrayList<>();
                            roots.add(visibleRoot(fn, root));
                        }
                        calls.computeIfAbsent(fn.name(), name -> new ArrayList<>())
                                .add(new CallSite(callee, roots));
                        callers.computeIfAbsent(call.callee(), name -> new HashSet<>()).add(fn.name());
                    }
                }
            }
        }
        var work = new ArrayDeque<>(effects.keySet());
        Set<String> queued = new HashSet<>(effects.keySet());
        while (!work.isEmpty()) {
            String name = work.removeFirst();
            queued.remove(name);
            boolean changed = false;
            for (CallSite call : calls.getOrDefault(name, List.of())) {
                changed |= effects.get(name).include(call.callee(), call.pointerRoots());
            }
            if (changed) {
                for (String caller : callers.getOrDefault(name, Set.of())) {
                    if (queued.add(caller)) work.addLast(caller);
                }
            }
        }
        return effects;
    }

    private static void recordAccess(CallEffects summary, Operand address, boolean write,
                                     IrFunction fn, Set<Operand> locals, Map<Operand, Inst.Gep> geps) {
        Operand root = pointerRoot(address, geps);
        if (!locals.contains(root)) summary.access(visibleRoot(fn, root), write);
    }

    private static Operand visibleRoot(IrFunction fn, Operand root) {
        return root instanceof Operand.Global || fn.parameters().contains(root) ? root : null;
    }

    // 先收集定义，再逐个检查使用位置，不依赖基本块在函数中的排列顺序。
    static Map<Operand, IrType> findSlots(IrFunction fn, Predicate<IrType> candidate,
                                          BiPredicate<Inst.Gep, IrType> allowGep) {
        Map<Operand, IrType> slots = new LinkedHashMap<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca a && candidate.test(a.allocatedType())) {
                    slots.put(a.dest(), a.allocatedType());
                }
            }
        }
        if (slots.isEmpty()) return slots;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand slot : inst.uses()) {
                    IrType type = slots.get(slot);
                    if (type == null) continue;
                    if (inst instanceof Inst.Load load && load.dest().type().equals(type)) continue;
                    if (inst instanceof Inst.Store store && store.address().equals(slot)
                            && !store.value().equals(slot) && store.value().type().equals(type)) continue;
                    if (inst instanceof Inst.Gep gep && gep.basePtr().equals(slot)
                            && !gep.indices().contains(slot) && allowGep.test(gep, type)) continue;
                    slots.remove(slot);
                }
            }
        }
        return slots;
    }
}
