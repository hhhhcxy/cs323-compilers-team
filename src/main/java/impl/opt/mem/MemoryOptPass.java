package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.opt.OptimizationPass;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.function.BiPredicate;
import java.util.function.Predicate;

public final class MemoryOptPass implements OptimizationPass {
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
            LocalMemory.run(fn);
        }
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
