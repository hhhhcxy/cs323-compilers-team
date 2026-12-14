package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayDeque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

final class LocalMemory {
    private static final Set<String> RUNTIME = Set.of("@read", "@write", "@__spl_pow");

    // 快照保留每一级 GEP 的类型及下标，不能把不同的投影路径简单拼接。
    private record Step(IrType baseType, List<Operand> indices) {}
    private record Location(Operand root, List<Step> path, IrType valueType) {
        // 后续 GEP 的首下标若非零，可能从当前元素偏移到相邻元素。
        boolean staysWithin(int step) {
            for (int i = step + 1; i < path.size(); i++) {
                List<Operand> indices = path.get(i).indices();
                if (indices.isEmpty()) continue;
                if (!(indices.get(0) instanceof Operand.IntConst c) || c.value() != 0) return false;
            }
            return true;
        }
    }

    private final Set<Operand> locals = new HashSet<>();
    private final Set<Operand> arguments = new HashSet<>();
    private final Map<Operand, Inst.Gep> geps = new HashMap<>();
    private final Replacements replacements = new Replacements();

    // 两张表均以 Location 完全相等作为 MustAlias，且只在一个基本块内有效。
    private final Map<Location, Operand> available = new HashMap<>();
    private final Map<Location, Inst.Store> pending = new HashMap<>();
    private final Set<Inst> dead = new HashSet<>();

    private LocalMemory(IrFunction fn) {
        for (Operand.Local arg : fn.parameters()) {
            if (arg.type() instanceof IrType.Ptr) arguments.add(arg);
        }
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca a) locals.add(a.dest());
                if (inst instanceof Inst.Gep gep) geps.put(gep.dest(), gep);
            }
        }
    }

    static void run(IrFunction fn) {
        LocalMemory pass = new LocalMemory(fn);
        for (BasicBlock block : CfgAnalysis.reversePostOrder(fn)) pass.scan(block);
        pass.replacements.apply(fn);
    }

    private void scan(BasicBlock block) {
        clear();
        dead.clear();
        for (Inst inst : block.instructions()) {
            inst.replaceUses(replacements::resolve);
            if (inst instanceof Inst.Call call && !RUNTIME.contains(call.callee())) {
                clear();
            } else if (inst instanceof Inst.Load load) {
                read(load);
            } else if (inst instanceof Inst.Store store) {
                write(store);
            }
        }
        block.instructions().removeIf(dead::contains);
    }

    private void clear() {
        available.clear();
        pending.clear();
    }

    private void read(Inst.Load load) {
        Location loc = location(load.address(), load.dest().type());
        if (loc == null) {
            pending.clear();
            return;
        }
        Operand value = available.putIfAbsent(loc, load.dest());
        if (value != null) {
            replacements.put(load.dest(), value);
            dead.add(load);
        }
        // 转发掉的同址读取不会观察内存。其他可能被读取的写入必须保留。
        pending.keySet().removeIf(old -> old.equals(loc) ? value == null : !disjoint(old, loc));
    }

    private void write(Inst.Store store) {
        Location loc = location(store.address(), store.value().type());
        if (loc == null) {
            clear();
            return;
        }
        available.keySet().removeIf(old -> !disjoint(old, loc));
        available.put(loc, store.value());
        // 只有确切覆盖才删旧写入，块结束或调用时丢弃记录但保留指令。
        Inst.Store previous = pending.put(loc, store);
        if (previous != null) dead.add(previous);
    }

    private Location location(Operand ptr, IrType type) {
        var path = new ArrayDeque<Step>();
        Inst.Gep gep;
        while ((gep = geps.get(ptr)) != null) {
            for (Operand index : gep.indices()) {
                if (index instanceof Operand.Undef) return null;
            }
            path.addFirst(new Step(gep.baseType(), List.copyOf(gep.indices())));
            ptr = gep.basePtr();
        }
        if (!locals.contains(ptr) && !arguments.contains(ptr) && !(ptr instanceof Operand.Global)) {
            return null;
        }
        return new Location(ptr, List.copyOf(path), type);
    }

    private boolean disjoint(Location a, Location b) {
        if (!a.root().equals(b.root())) {
            // 形参可能与另一形参或全局数组指向同一对象。
            return locals.contains(a.root()) || locals.contains(b.root())
                    || (a.root() instanceof Operand.Global && b.root() instanceof Operand.Global);
        }
        // 同根只看公共前缀后的第一个差异。整体与子对象、动态下标均保守处理。
        for (int i = 0; i < Math.min(a.path().size(), b.path().size()); i++) {
            Step x = a.path().get(i), y = b.path().get(i);
            if (!x.baseType().equals(y.baseType())) return false;
            List<Operand> left = x.indices(), right = y.indices();
            for (int j = 0; j < Math.min(left.size(), right.size()); j++) {
                Operand p = left.get(j), q = right.get(j);
                if (p.equals(q)) continue;
                return p instanceof Operand.IntConst c && q instanceof Operand.IntConst d
                        && c.type().equals(d.type()) && c.value() != d.value()
                        && a.staysWithin(i) && b.staysWithin(i);
            }
            if (left.size() != right.size()) return false;
        }
        return false;
    }
}
