package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.opt.OptimizationPass;
import impl.opt.mem.MemoryOptPass.CallEffects;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

public final class GlobalPromotion implements OptimizationPass {
    private static final int MAX_CACHED_GLOBALS = 8;
    private static final int MAX_FUNCTION_BLOCKS = 4096;

    @Override
    public String name() {
        return "globals";
    }

    @Override
    public void run(IrModule module) {
        Set<Operand> globals = directScalarGlobals(module);
        if (globals.isEmpty()) return;
        Map<String, CallEffects> effects = MemoryOptPass.callEffects(module);
        for (IrFunction fn : module.functions()) {
            if (fn.blocks().isEmpty() || fn.blocks().size() > MAX_FUNCTION_BLOCKS) continue;
            List<Operand> hot = hotGlobals(fn, globals, effects);
            if (!hot.isEmpty()) promote(fn, hot, effects);
        }
    }

    private static Set<Operand> directScalarGlobals(IrModule module) {
        Set<Operand> globals = new HashSet<>();
        for (IrModule.GlobalVar global : module.globals()) {
            if (global.valueType() instanceof IrType.I32) globals.add(global.symbol());
        }
        if (globals.isEmpty()) return globals;
        for (IrFunction fn : module.functions()) {
            for (BasicBlock block : fn.blocks()) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Load load && load.dest().type() instanceof IrType.I32) continue;
                    if (inst instanceof Inst.Store store && store.value().type() instanceof IrType.I32) {
                        globals.remove(store.value());
                        continue;
                    }
                    inst.uses().forEach(globals::remove);
                }
            }
        }
        return globals;
    }

    private static List<Operand> hotGlobals(IrFunction fn, Set<Operand> globals,
                                            Map<String, CallEffects> effects) {
        var predecessors = CfgAnalysis.predecessors(fn);
        var blocks = fn.blockMap();
        List<BasicBlock> order = CfgAnalysis.reversePostOrder(fn);
        Set<String> visited = new HashSet<>(blocks.keySet());
        for (BasicBlock block : order) visited.remove(block.label());
        Set<Operand> hot = new LinkedHashSet<>();
        for (BasicBlock root : order) {
            if (!visited.add(root.label())) continue;
            var pending = new ArrayDeque<BasicBlock>();
            pending.push(root);
            List<BasicBlock> scc = new ArrayList<>();
            while (!pending.isEmpty()) {
                BasicBlock block = pending.pop();
                scc.add(block);
                for (String pred : predecessors.getOrDefault(block.label(), List.of())) {
                    if (visited.add(pred)) pending.push(blocks.get(pred));
                }
            }
            if (scc.size() == 1 && !root.successors().contains(root.label())) continue;

            Set<Operand> loads = new LinkedHashSet<>();
            Set<Operand> blockedByCall = new HashSet<>();
            Set<Operand> stores = new HashSet<>();
            for (BasicBlock block : scc) {
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Load load && globals.contains(load.address())) {
                        loads.add(load.address());
                    } else if (inst instanceof Inst.Store store) {
                        if (globals.contains(store.address())) stores.add(store.address());
                    } else if (inst instanceof Inst.Call call && !call.isPureIntrinsic()) {
                        if (isRuntime(call)) continue;
                        CallEffects effect = effects.get(call.callee());
                        if (effect == null || effect.unknownExternal()) {
                            blockedByCall.addAll(globals);
                        } else {
                            blockedByCall.addAll(effect.readGlobals());
                            blockedByCall.addAll(effect.writtenGlobals());
                        }
                    }
                }
            }
            for (Operand global : loads) {
                if (!blockedByCall.contains(global) && (scc.size() >= 3 || stores.contains(global))) {
                    hot.add(global);
                    if (hot.size() == MAX_CACHED_GLOBALS) return List.copyOf(hot);
                }
            }
        }
        return List.copyOf(hot);
    }

    private static boolean isRuntime(Inst.Call call) {
        return MemoryOptPass.RUNTIME.contains(call.callee())
                || (call.callee().equals("@memset") && !call.args().isEmpty());
    }

    private static void promote(IrFunction fn, List<Operand> globals, Map<String, CallEffects> effects) {
        fn.syncSerialFloor();
        Map<Operand, Operand.Local> slots = new LinkedHashMap<>();
        List<Inst.Alloca> newAllocas = new ArrayList<>();
        List<Inst> initCopies = new ArrayList<>();
        for (Operand global : globals) {
            Operand.Local slot = fn.freshSlot();
            slots.put(global, slot);
            newAllocas.add(new Inst.Alloca(slot, IrType.I32.INSTANCE));
            copy(fn, initCopies, global, slot);
        }
        BasicBlock entry = fn.entryBlock();
        for (BasicBlock block : fn.blocks()) {
            List<Inst> rewritten = new ArrayList<>(block.instructions().size());
            for (Inst inst : block.instructions()) {
                if (block == entry && inst instanceof Inst.Alloca alloca) {
                    newAllocas.add(alloca);
                    continue;
                }
                if (inst instanceof Inst.Load load && slots.containsKey(load.address())) {
                    load.setAddress(slots.get(load.address()));
                } else if (inst instanceof Inst.Store store && slots.containsKey(store.address())) {
                    store.setAddress(slots.get(store.address()));
                }
                if (inst instanceof Inst.Call call && !call.isPureIntrinsic() && !isRuntime(call)) {
                    syncCall(fn, rewritten, call, effects.get(call.callee()), slots);
                    continue;
                }
                if (inst instanceof Inst.Ret) {
                    slots.forEach((global, slot) -> copy(fn, rewritten, slot, global));
                }
                rewritten.add(inst);
            }
            block.instructions().clear();
            block.instructions().addAll(rewritten);
        }
        List<Inst> instructions = entry.instructions();
        int prefix = 0;
        while (prefix < instructions.size() && instructions.get(prefix) instanceof Inst.Phi) prefix++;
        instructions.addAll(prefix, newAllocas);
        instructions.addAll(prefix + newAllocas.size(), initCopies);
        Mem2Reg.run(fn);
    }

    private static void syncCall(IrFunction fn, List<Inst> rewritten, Inst.Call call,
                                 CallEffects effect, Map<Operand, Operand.Local> slots) {
        boolean unknown = effect == null || effect.unknownExternal();
        // A may-write can leave the old value intact on some callee paths.
        slots.forEach((global, slot) -> {
            if (unknown || effect.readGlobals().contains(global) || effect.writtenGlobals().contains(global)) {
                copy(fn, rewritten, slot, global);
            }
        });
        rewritten.add(call);
        slots.forEach((global, slot) -> {
            if (unknown || effect.writtenGlobals().contains(global)) copy(fn, rewritten, global, slot);
        });
    }

    private static void copy(IrFunction fn, List<Inst> instructions, Operand source, Operand destination) {
        Operand.Local value = fn.freshReg(IrType.I32.INSTANCE);
        instructions.add(new Inst.Load(value, source));
        instructions.add(new Inst.Store(value, destination));
    }
}
