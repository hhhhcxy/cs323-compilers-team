package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule.StructDef;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class Sroa {
    private static final int MAX_FIELDS = 16;
    private static final long MAX_TOTAL_LEAVES = 64;
    private static final int MAX_FUNCTION_ALLOCAS = 256;

    private Sroa() {}

    private static long leafCount(IrType type, Map<String, StructDef> structs, Map<String, Long> cache) {
        if (type instanceof IrType.Array arr) {
            long sub = leafCount(arr.element(), structs, cache);
            return sub > MAX_TOTAL_LEAVES ? MAX_TOTAL_LEAVES + 1 : Math.min(MAX_TOTAL_LEAVES + 1, arr.length() * sub);
        }
        if (type instanceof IrType.Struct s) {
            Long cached = cache.get(s.name());
            if (cached != null) return cached;
            StructDef def = structs.get(s.name());
            if (def == null) return MAX_TOTAL_LEAVES + 1;
            long sum = 0;
            for (IrType f : def.fields()) {
                sum += leafCount(f, structs, cache);
                if (sum > MAX_TOTAL_LEAVES) {
                    sum = MAX_TOTAL_LEAVES + 1;
                    break;
                }
            }
            cache.put(s.name(), sum);
            return sum;
        }
        return 1L;
    }

    private static int countAllocas(IrFunction fn) {
        int count = 0;
        for (BasicBlock bb : fn.blocks()) {
            for (Inst inst : bb.instructions()) {
                if (inst instanceof Inst.Alloca) count++;
            }
        }
        return count;
    }

    static void run(IrFunction fn, Map<String, StructDef> structs) {

        Map<String, Long> leafCache = new HashMap<>();
        // Pre-warm in struct declaration order (bottom-up) so arbitrarily deep struct chains use O(1) stack depth.
        for (StructDef def : structs.values()) {
            leafCount(new IrType.Struct(def.name()), structs, leafCache);
        }
        // A subarray passed by address can be indexed beyond the projected
        // part. Keep the original allocation for such derived pointers.
        Set<Operand> escaped = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Load) continue;
                if (inst instanceof Inst.Store store) {
                    if (store.value().type() == IrType.Ptr.INSTANCE) escaped.add(store.value());
                } else {
                    for (Operand use : inst.uses()) if (use.type() == IrType.Ptr.INSTANCE) escaped.add(use);
                }
            }
        }
        // 每轮只剥去最外层，同时限制单对象总叶子数与单函数总栈槽预算，杜绝深层嵌套结构体指数爆炸。
        while (true) {
            int currentAllocas = countAllocas(fn);
            if (currentAllocas >= MAX_FUNCTION_ALLOCAS) return;
            var candidates = MemoryOptPass.findSlots(fn,
                    type -> (type instanceof IrType.Struct s && structs.containsKey(s.name())
                            && structs.get(s.name()).fields().size() <= MAX_FIELDS
                            || type instanceof IrType.Array a && a.length() > 0 && a.length() <= MAX_FIELDS)
                            && leafCount(type, structs, leafCache) <= MAX_TOTAL_LEAVES,
                    (gep, type) -> gep.baseType().equals(type) && !escaped.contains(gep.dest())
                            && validIndices(gep.indices(), type, structs));
            if (candidates.isEmpty()) return;
            Map<Operand, IrType> slots = new java.util.LinkedHashMap<>();
            int budget = currentAllocas;
            for (var entry : candidates.entrySet()) {
                int added = parts(entry.getValue(), structs).size() - 1;
                if (budget + Math.max(0, added) > MAX_FUNCTION_ALLOCAS) break;
                budget += Math.max(0, added);
                slots.put(entry.getKey(), entry.getValue());
            }
            if (slots.isEmpty()) return;

            Map<Operand, List<Inst.Alloca>> fields = new HashMap<>();
            List<Inst.Alloca> allocations = new ArrayList<>();
            slots.forEach((slot, type) -> {
                var types = parts(type, structs);
                List<Inst.Alloca> parts = new ArrayList<>();
                for (IrType field : types) parts.add(new Inst.Alloca(fn.freshSlot(), field));
                fields.put(slot, parts);
                allocations.addAll(parts);
            });

            Replacements replacements = new Replacements();
            for (BasicBlock block : fn.blocks()) {
                List<Inst> out = new ArrayList<>();
                for (Inst inst : block.instructions()) {
                    if (inst instanceof Inst.Alloca a && fields.containsKey(a.dest())) continue;
                    if (inst instanceof Inst.Gep gep && fields.containsKey(gep.basePtr())) {
                        int index = ((Operand.IntConst) gep.indices().get(1)).asI32();
                        project(gep, fields.get(gep.basePtr()).get(index), out, replacements);
                    } else if (inst instanceof Inst.Load load && fields.containsKey(load.address())) {
                        Operand value = assemble(fn, load.dest().type(), fields.get(load.address()), out);
                        replacements.put(load.dest(), value);
                    } else if (inst instanceof Inst.Store store && fields.containsKey(store.address())) {
                        distribute(fn, store.value(), fields.get(store.address()), out);
                    } else {
                        out.add(inst);
                    }
                }
                block.instructions().clear();
                block.instructions().addAll(out);
            }
            fn.entryBlock().instructions().addAll(0, allocations);
            replacements.apply(fn);
        }
    }

    private static List<IrType> parts(IrType type, Map<String, StructDef> structs) {
        if (type instanceof IrType.Array arr) return java.util.Collections.nCopies((int)arr.length(), arr.element());
        return structs.get(((IrType.Struct) type).name()).fields();
    }

    private static boolean validIndices(List<Operand> indices, IrType type, Map<String, StructDef> structs) {
        if (indices.size() < 2 || !(indices.get(0) instanceof Operand.IntConst zero) || zero.value() != 0)
            return false;
        // A dynamic or out-of-range suffix could reach the next row in the
        // unsplit object, even when the first subscript is a valid constant.
        for (int i = 1; i < indices.size(); i++) {
            if (!(indices.get(i) instanceof Operand.IntConst k) || k.value() < 0) return false;
            if (type instanceof IrType.Array a && k.value() < a.length()) type = a.element();
            else if (type instanceof IrType.Struct s && structs.containsKey(s.name())
                    && k.value() < structs.get(s.name()).fields().size()) {
                type = structs.get(s.name()).fields().get(k.asI32());
            } else return false;
        }
        return true;
    }

    private static void project(Inst.Gep gep, Inst.Alloca field, List<Inst> out,
                                Replacements replacements) {
        if (gep.indices().size() == 2) {
            replacements.put(gep.dest(), field.dest());
        } else {
            List<Operand> indices = new ArrayList<>(gep.indices().subList(1, gep.indices().size()));
            indices.set(0, Operand.i32(0));
            out.add(new Inst.Gep(gep.dest(), field.allocatedType(), field.dest(), indices));
        }
    }

    private static Operand assemble(IrFunction fn, IrType type, List<Inst.Alloca> fields, List<Inst> out) {
        Operand value = Operand.defaultZero(type);
        for (int i = 0; i < fields.size(); i++) {
            Inst.Alloca field = fields.get(i);
            Operand.Local part = fn.freshReg(field.allocatedType());
            out.add(new Inst.Load(part, field.dest()));
            Operand.Local next = fn.freshReg(type);
            out.add(new Inst.InsertValue(next, value, part, i));
            value = next;
        }
        return value;
    }

    private static void distribute(IrFunction fn, Operand value, List<Inst.Alloca> fields, List<Inst> out) {
        for (int i = 0; i < fields.size(); i++) {
            Inst.Alloca field = fields.get(i);
            if (value instanceof Operand.ZeroInit) {
                out.add(new Inst.Store(Operand.defaultZero(field.allocatedType()), field.dest()));
            } else {
                Operand.Local part = fn.freshReg(field.allocatedType());
                out.add(new Inst.ExtractValue(part, value, i));
                out.add(new Inst.Store(part, field.dest()));
            }
        }
    }
}
