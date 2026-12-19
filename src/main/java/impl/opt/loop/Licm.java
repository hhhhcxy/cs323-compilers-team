package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;

final class Licm {
    private final IrFunction fn;
    private final Map<String, IrModule.StructDef> structs;
    private final CfgAnalysis.DominatorTree dom;
    private final Map<String, Integer> order = new HashMap<>();
    private final Map<Operand, Operand> roots = new HashMap<>();
    private final Map<Operand, Inst.Gep> geps = new HashMap<>();
    private final Map<Operand, Inst.Binary> addSubDefs = new HashMap<>();
    private final Set<Operand> slots = new HashSet<>();
    private final Set<Operand> parameters;

    Licm(IrFunction fn, Map<String, IrModule.StructDef> structs, CfgAnalysis.DominatorTree dom) {
        this.fn = fn;
        this.structs = structs;
        this.dom = dom;
        parameters = new HashSet<>(fn.parameters());
        for (BasicBlock block : dom.rpo()) order.put(block.label(), order.size());
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca a) slots.add(a.def());
                if (inst instanceof Inst.Gep g) geps.put(g.def(), g);
                if (inst instanceof Inst.Binary b && (b.op() == Inst.BinOp.ADD || b.op() == Inst.BinOp.SUB))
                    addSubDefs.put(b.def(), b);
            }
        }
    }

    static boolean pure(Inst inst) {
        if (inst instanceof Inst.Binary b) {
            return !b.op().mayTrap() || b.right() instanceof Operand.IntConst divisor
                    && !(divisor.type() instanceof IrType.I1) && divisor.value() != 0 && divisor.value() != -1;
        }
        if (inst instanceof Inst.Call call) return call.isPureIntrinsic();
        return inst instanceof Inst.ICmp || inst instanceof Inst.Cast || inst instanceof Inst.Select
                || inst instanceof Inst.Gep || inst instanceof Inst.ExtractValue || inst instanceof Inst.InsertValue;
    }

    private Operand root(Operand ptr) {
        if (!geps.containsKey(ptr)) return ptr;
        return roots.computeIfAbsent(ptr, key -> {
            Operand base = key;
            Inst.Gep gep;
            while ((gep = geps.get(base)) != null) base = gep.basePtr();
            return base;
        });
    }

    private boolean known(Operand base) {
        return base instanceof Operand.Global || slots.contains(base) || parameters.contains(base);
    }

    private boolean mayAlias(Operand a, Operand b) {
        if (a.equals(b) || !known(a) || !known(b)) return true;
        if (slots.contains(a) || slots.contains(b)) return false;
        return !(a instanceof Operand.Global && b instanceof Operand.Global);
    }

    private record IndexExpr(IrType type, Operand base, long offset) {}

    private IndexExpr normalizeIndex(Operand index) {
        IrType type = index.type();
        long offset = 0;
        if (type instanceof IrType.I32 || type instanceof IrType.I64) {
            for (int depth = 0; depth < 16; depth++) {
                Inst.Binary def = addSubDefs.get(index);
                if (def == null) break;
                if (def.right() instanceof Operand.IntConst c && c.type().equals(type)) {
                    offset += def.op() == Inst.BinOp.ADD ? c.value() : -c.value();
                    index = def.left();
                } else if (def.op() == Inst.BinOp.ADD
                        && def.left() instanceof Operand.IntConst c && c.type().equals(type)) {
                    offset += c.value();
                    index = def.right();
                } else break;
            }
        }
        if (index instanceof Operand.IntConst c) {
            offset += type instanceof IrType.I1 ? -c.value() : c.value();
            index = null;
        }
        return new IndexExpr(type, index, type instanceof IrType.I32 ? (int) offset : offset);
    }

    private List<Inst.Gep> path(Operand ptr) {
        var steps = new ArrayDeque<Inst.Gep>();
        Inst.Gep gep;
        while ((gep = geps.get(ptr)) != null) {
            steps.addFirst(gep);
            ptr = gep.basePtr();
        }
        return new ArrayList<>(steps);
    }

    boolean mayAliasAddresses(Operand a, IrType typeA, Operand b, IrType typeB) {
        Operand rootA = root(a), rootB = root(b);
        if (!rootA.equals(rootB)) return mayAlias(rootA, rootB);
        if (a.equals(b) || !known(rootA)) return true;
        List<Inst.Gep> pathA = path(a), pathB = path(b);
        for (int i = 0; i < Math.min(pathA.size(), pathB.size()); i++) {
            Inst.Gep ga = pathA.get(i), gb = pathB.get(i);
            if (!ga.baseType().equals(gb.baseType())) return true;
            IrType parent = ga.baseType();
            for (int j = 0; j < Math.min(ga.indices().size(), gb.indices().size()); j++) {
                IndexExpr p = normalizeIndex(ga.indices().get(j)), q = normalizeIndex(gb.indices().get(j));
                if (p.base() instanceof Operand.Undef || q.base() instanceof Operand.Undef) return true;
                IrType childA = j == 0 ? parent : element(parent, p, false);
                if (!p.equals(q)) {
                    if (!p.type().equals(q.type()) || !Objects.equals(p.base(), q.base())
                            || p.offset() == q.offset()) return true;
                    IrType childB = j == 0 ? parent : element(parent, q, false);
                    if (childA == null || childB == null) return true;
                    boolean scaled = j == 0 || parent instanceof IrType.Array;
                    if (scaled && !distinctElements(childA, p, q))
                        return true;
                    if (staysWithin(pathA, i, j, childA, typeA, true)
                            && staysWithin(pathB, i, j, childB, typeB, true)) return false;
                    // Identical suffix offsets preserve the distance between
                    // equally sized elements, even with a variable subscript.
                    return !(scaled && typeA.equals(typeB)
                            && sameSuffix(pathA, pathB, i, j)
                            && staysWithin(pathA, i, j, childA, typeA, false)
                            && staysWithin(pathB, i, j, childB, typeB, false));
                }
                if (childA == null) return true;
                parent = childA;
            }
            if (ga.indices().size() != gb.indices().size()) return true;
        }
        return true;
    }

    private IrType element(IrType parent, IndexExpr index, boolean requireBounds) {
        if (parent instanceof IrType.Array array) {
            if (requireBounds && (index.base() != null || index.offset() < 0 || index.offset() >= array.length()))
                return null;
            return array.element();
        }
        if (parent instanceof IrType.Struct struct && index.base() == null) {
            var def = structs.get(struct.name());
            if (def != null && index.offset() >= 0 && index.offset() < def.fields().size())
                return def.fields().get((int) index.offset());
        }
        return null;
    }

    // Each access must stay in the selected subobject. A zero leading index
    // followed by an out-of-range array index can still cross into a sibling.
    private boolean staysWithin(List<Inst.Gep> path, int step, int index, IrType type, IrType access,
                                boolean requireBounds) {
        for (int i = step; i < path.size(); i++) {
            Inst.Gep gep = path.get(i);
            int first = index + 1;
            if (i != step) {
                if (!gep.baseType().equals(type) || gep.indices().isEmpty()
                        || !(gep.indices().get(0) instanceof Operand.IntConst zero) || zero.value() != 0)
                    return false;
                first = 1;
            }
            for (int j = first; j < gep.indices().size(); j++) {
                type = element(type, normalizeIndex(gep.indices().get(j)), requireBounds);
                if (type == null) return false;
            }
        }
        return type.equals(access);
    }

    private boolean sameSuffix(List<Inst.Gep> a, List<Inst.Gep> b, int step, int index) {
        if (a.size() != b.size()) return false;
        for (int i = step; i < a.size(); i++) {
            Inst.Gep ga = a.get(i), gb = b.get(i);
            if (!ga.baseType().equals(gb.baseType()) || ga.indices().size() != gb.indices().size()) return false;
            for (int j = i == step ? index + 1 : 0; j < ga.indices().size(); j++) {
                IndexExpr p = normalizeIndex(ga.indices().get(j));
                if (p.base() instanceof Operand.Undef || !p.equals(normalizeIndex(gb.indices().get(j)))) return false;
            }
        }
        return true;
    }

    private boolean distinctElements(IrType element, IndexExpr p, IndexExpr q) {
        // GEP scales indices in pointer width. Bound the stride and the index
        // difference to keep distinct indices from wrapping to the same byte.
        long delta = p.offset() - q.offset();
        return maxStride(element) <= Integer.MAX_VALUE && (p.type() instanceof IrType.I32
                || p.type() instanceof IrType.I64 && delta >= -0xffffffffL && delta <= 0xffffffffL);
    }

    private long maxStride(IrType type) {
        long limit = 1L << 31;
        if (type instanceof IrType.Array array) {
            return Math.min(limit, array.length() * maxStride(array.element()));
        }
        if (type instanceof IrType.Struct struct) {
            var def = structs.get(struct.name());
            if (def == null) return limit;
            long size = 0;
            for (IrType field : def.fields()) {
                size += (maxStride(field) + 7) & ~7L;
                if (size >= limit) return limit;
            }
            return size;
        }
        return 8;
    }

    void hoist(Set<String> labels, BasicBlock pre, boolean guarded, List<String> latches) {
        List<BasicBlock> body = new ArrayList<>();
        Set<Operand> varying = new HashSet<>(), rootWrites = new HashSet<>();
        List<Inst.Store> writes = new ArrayList<>();
        boolean allowLoads = guarded;
        for (String label : labels) {
            BasicBlock block = dom.rpo().get(order.get(label));
            body.add(block);
            for (Inst inst : block.instructions()) {
                if (inst.def() != null) varying.add(inst.def());
                if (inst instanceof Inst.Store store) writes.add(store);
                if (inst instanceof Inst.Call call && !call.isPureIntrinsic()) {
                    switch (call.callee()) {
                        case "@read", "@write", "@__spl_pow" -> {}
                        case "@memset" -> {
                            if (call.args().isEmpty()) allowLoads = false;
                            else rootWrites.add(root(call.args().get(0)));
                        }
                        default -> allowLoads = false;
                    }
                }
            }
        }
        // Non-phi SSA definitions precede their uses in reverse postorder.
        // Removing a moved definition immediately exposes dependent invariants.
        body.sort(Comparator.comparingInt(b -> order.get(b.label())));
        for (BasicBlock block : body) {
            boolean mustExecute = allowLoads && latches.stream().allMatch(l -> dom.dominates(block.label(), l));
            // A conditional range check may only form its endpoint pointers
            // after proving that the iteration interval is nonempty and finite.
            if (!mustExecute && block.instructions().stream().anyMatch(inst ->
                    inst instanceof Inst.ICmp cmp && cmp.left().type() == IrType.Ptr.INSTANCE)) continue;
            var it = block.instructions().listIterator();
            while (it.hasNext()) {
                Inst inst = it.next();
                if (inst instanceof Inst.Load load) {
                    if (!mustExecute || varying.contains(load.address())) continue;
                    Operand base = root(load.address());
                    if (rootWrites.stream().anyMatch(w -> mayAlias(base, w))
                            || writes.stream().anyMatch(w -> mayAliasAddresses(load.address(), load.dest().type(),
                                    w.address(), w.value().type()))) continue;
                } else if (!pure(inst)) continue;
                if (inst.uses().stream().noneMatch(varying::contains)) {
                    it.remove();
                    pre.insertBeforeTerminator(inst);
                    varying.remove(inst.def());
                } else if (inst instanceof Inst.Gep gep) {
                    Inst.Gep suffix = split(gep, varying, pre);
                    if (suffix != null) it.set(suffix);
                }
            }
        }
    }

    private Inst.Gep split(Inst.Gep gep, Set<Operand> varying, BasicBlock pre) {
        var indices = gep.indices();
        if (indices.size() < 3 || varying.contains(gep.basePtr())
                || !(indices.get(0) instanceof Operand.IntConst zero) || zero.value() != 0) return null;
        IrType type = gep.baseType();
        int end = 1;
        while (end < indices.size() && !varying.contains(indices.get(end))) {
            if (type instanceof IrType.Array array) type = array.element();
            else if (type instanceof IrType.Struct struct && indices.get(end) instanceof Operand.IntConst k) {
                var def = structs.get(struct.name());
                if (def == null || k.value() < 0 || k.value() >= def.fields().size()) return null;
                type = def.fields().get((int) k.value());
            } else return null;
            end++;
        }
        if (end == 1 || end == indices.size()) return null;
        Local prefix = fn.freshReg(IrType.Ptr.INSTANCE);
        Inst.Gep leading = new Inst.Gep(prefix, gep.baseType(), gep.basePtr(), indices.subList(0, end));
        pre.insertBeforeTerminator(leading);
        geps.put(prefix, leading);
        List<Operand> suffix = new ArrayList<>();
        suffix.add(Operand.i32(0));
        suffix.addAll(indices.subList(end, indices.size()));
        Inst.Gep trailing = new Inst.Gep(gep.def(), type, prefix, suffix);
        geps.put(trailing.def(), trailing);
        return trailing;
    }
}
