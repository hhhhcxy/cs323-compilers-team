package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.CfgAnalysis.DominatorTree;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.opt.mem.MemoryOptPass.CallEffects;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.function.Predicate;

final class LocalMemory {
    private record IndexExpr(IrType type, Operand base, long offset) {}

    // 快照保留每一级 GEP 的类型及下标，不能把不同的投影路径简单拼接。
    private record Step(IrType baseType, List<IndexExpr> indices) {}
    private record Location(Operand root, List<Step> path, IrType valueType) {
        // 后续 GEP 的首下标若非零，可能从当前元素偏移到相邻元素。
        boolean staysWithin(int step) {
            for (int i = step + 1; i < path.size(); i++) {
                List<IndexExpr> indices = path.get(i).indices();
                if (indices.isEmpty()) continue;
                IndexExpr first = indices.get(0);
                if (first.base() != null || first.offset() != 0) return false;
            }
            return true;
        }
    }

    private record Undo(Location location, Operand previous) {}
    private record Frame(String label, int checkpoint) {}
    private record Writes(List<Location> stores, List<CallAccess> calls, boolean unknown) {}

    private final Set<Operand> locals = new HashSet<>();
    private final Set<Operand> escapedLocals = new HashSet<>();
    private final Set<Operand> arguments = new HashSet<>();
    private final Map<Operand, Inst.Gep> geps = new HashMap<>();
    private final Map<Operand, Inst.Binary> addSubDefs = new HashMap<>();
    private final Map<String, CallEffects> effects;
    private final Map<String, IrModule.StructDef> structs;
    private final Replacements replacements = new Replacements();

    // Available values flow down the dominator tree. Pending stores are block-local.
    private final Map<Location, Operand> available = new HashMap<>();
    private final List<Undo> undo = new ArrayList<>();
    private final Map<Location, Inst.Store> pending = new HashMap<>();
    private final Set<Inst> dead = new HashSet<>();

    private LocalMemory(IrFunction fn, Map<String, CallEffects> effects,
                        Map<String, IrModule.StructDef> structs) {
        this.effects = effects;
        this.structs = structs;
        for (Operand.Local arg : fn.parameters()) {
            if (arg.type() instanceof IrType.Ptr) arguments.add(arg);
        }
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Alloca a) locals.add(a.dest());
                if (inst instanceof Inst.Gep gep) geps.put(gep.dest(), gep);
                if (inst instanceof Inst.Binary b && (b.op() == Inst.BinOp.ADD || b.op() == Inst.BinOp.SUB)
                        && (b.def().type() instanceof IrType.I32 || b.def().type() instanceof IrType.I64)) {
                    addSubDefs.put(b.def(), b);
                }
            }
        }
        if (!locals.isEmpty()) findEscapes(fn);
    }

    static void run(IrFunction fn) {
        run(fn, Map.of());
    }

    static void run(IrFunction fn, Map<String, CallEffects> effects) {
        run(fn, effects, Map.of());
    }

    static void run(IrFunction fn, Map<String, CallEffects> effects,
                    Map<String, IrModule.StructDef> structs) {
        LocalMemory pass = new LocalMemory(fn, effects, structs);
        if (fn.blocks().isEmpty()) return;
        pass.scanDominators(fn);
        pass.replacements.apply(fn);
    }

    private void scanDominators(IrFunction fn) {
        DominatorTree dom = CfgAnalysis.computeDominators(fn);
        var preds = CfgAnalysis.predecessors(fn);
        var blocks = fn.blockMap();
        Map<String, Writes> writes = new HashMap<>();
        for (BasicBlock block : dom.rpo()) {
            Writes summary = summarizeWrites(block);
            if (summary.unknown() || !summary.stores().isEmpty() || !summary.calls().isEmpty()) {
                writes.put(block.label(), summary);
            }
        }

        var stack = new ArrayDeque<Frame>();
        stack.push(new Frame(fn.entryBlock().label(), -1));
        while (!stack.isEmpty()) {
            Frame frame = stack.pop();
            if (frame.checkpoint() >= 0) {
                restore(frame.checkpoint());
                continue;
            }
            String label = frame.label();
            stack.push(new Frame(label, undo.size()));
            filterIncoming(label, dom, preds, writes);
            scan(blocks.get(label));
            var children = dom.children(label);
            for (int i = children.size() - 1; i >= 0; i--) stack.push(new Frame(children.get(i), -1));
        }
    }

    private Writes summarizeWrites(BasicBlock block) {
        List<Location> stores = new ArrayList<>();
        List<CallAccess> calls = new ArrayList<>();
        for (Inst inst : block.instructions()) {
            if (inst instanceof Inst.Store store) {
                Location loc = location(store.address(), store.value().type());
                if (loc == null) return new Writes(List.of(), List.of(), true);
                stores.add(loc);
            } else if (inst instanceof Inst.Call call && !call.isPureIntrinsic()
                    && !MemoryOptPass.RUNTIME.contains(call.callee())) {
                CallAccess access = callAccess(call);
                if (access.unknown()) return new Writes(List.of(), List.of(), true);
                if (access.writesMemory()) calls.add(access);
            }
        }
        return new Writes(stores, calls, false);
    }

    private void filterIncoming(String label, DominatorTree dom, Map<String, List<String>> preds,
                                Map<String, Writes> writes) {
        String parent = dom.idom(label);
        if (parent == null || available.isEmpty()) return;
        List<String> incoming = preds.get(label);
        if (incoming.size() == 1 && incoming.get(0).equals(parent)) return;
        if (incoming.size() < 2) {
            invalidateAvailable(loc -> true);
            return;
        }

        // Walk backward to the parent's exit. A backedge can bring us through the
        // destination itself, whose writes then count against entry availability.
        var work = new ArrayDeque<>(incoming);
        Set<String> seen = new HashSet<>();
        while (!work.isEmpty() && !available.isEmpty()) {
            String between = work.removeFirst();
            if (between.equals(parent) || !dom.dominates(parent, between) || !seen.add(between)) continue;
            Writes summary = writes.get(between);
            if (summary != null) {
                invalidateAvailable(loc -> mayWrite(summary, loc));
            }
            work.addAll(preds.get(between));
        }
    }

    private boolean mayWrite(Writes writes, Location loc) {
        if (writes.unknown()) return true;
        for (Location store : writes.stores()) {
            if (!disjoint(store, loc)) return true;
        }
        for (CallAccess call : writes.calls()) {
            if (mayWrite(call, loc)) return true;
        }
        return false;
    }

    private void scan(BasicBlock block) {
        pending.clear();
        dead.clear();
        for (Inst inst : block.instructions()) {
            inst.replaceUses(replacements::resolve);
            if (inst instanceof Inst.Call call && !call.isPureIntrinsic()) {
                invalidateCall(call);
            } else if (inst instanceof Inst.Load load) {
                read(load);
            } else if (inst instanceof Inst.Store store) {
                write(store);
            }
        }
        block.instructions().removeIf(dead::contains);
    }

    private void findEscapes(IrFunction fn) {
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                if (inst instanceof Inst.Store store) {
                    markEscaped(store.value());
                } else if (inst instanceof Inst.Call call && !call.isPureIntrinsic()) {
                    CallEffects effect = effects.get(call.callee());
                    if (!MemoryOptPass.RUNTIME.contains(call.callee()) && !call.callee().equals("@memset")
                            && (effect == null || effect.unknownExternal())) {
                        call.args().forEach(this::markEscaped);
                    }
                } else if (inst instanceof Inst.Ret || inst instanceof Inst.InsertValue
                        || (!(inst instanceof Inst.Gep) && !(inst instanceof Inst.Load)
                            && inst.def() != null && inst.def().type() instanceof IrType.Ptr)) {
                    inst.uses().forEach(this::markEscaped);
                }
            }
        }
    }

    private void markEscaped(Operand ptr) {
        if (!(ptr.type() instanceof IrType.Ptr)) return;
        Operand root = MemoryOptPass.pointerRoot(ptr, geps);
        if (locals.contains(root)) escapedLocals.add(root);
    }

    private void invalidateCall(Inst.Call call) {
        if (MemoryOptPass.RUNTIME.contains(call.callee())) return;
        CallAccess access = callAccess(call);
        if (access.unknown()) {
            clear();
            return;
        }
        if (access.writesMemory()) invalidateAvailable(loc -> mayWrite(access, loc));
        if (access.localMemset() != null) {
            pending.keySet().removeIf(loc -> loc.root().equals(access.localMemset()));
        } else {
            pending.keySet().removeIf(loc -> touches(loc.root(), access.effect().writtenGlobals())
                    || touches(loc.root(), access.effect().readGlobals())
                    || (access.passed() != null && aliasesPassed(loc.root(), access.passed())));
        }
    }

    private record CallAccess(CallEffects effect, PassedPointers passed, Operand localMemset) {
        boolean unknown() {
            return localMemset == null && (effect == null || effect.unknownExternal());
        }

        boolean writesMemory() {
            return localMemset != null || effect.writesPtrParam() || !effect.writtenGlobals().isEmpty();
        }
    }

    private CallAccess callAccess(Inst.Call call) {
        if (call.callee().equals("@memset") && !call.args().isEmpty()) {
            Operand root = MemoryOptPass.pointerRoot(call.args().get(0), geps);
            if (locals.contains(root)) return new CallAccess(null, null, root);
        }
        CallEffects effect = effects.get(call.callee());
        PassedPointers passed = effect != null && (effect.readsPtrParam() || effect.writesPtrParam())
                ? passedPointers(call) : null;
        return new CallAccess(effect, passed, null);
    }

    private boolean mayWrite(CallAccess call, Location loc) {
        if (call.localMemset() != null) return loc.root().equals(call.localMemset());
        return touches(loc.root(), call.effect().writtenGlobals())
                || (call.effect().writesPtrParam() && aliasesPassed(loc.root(), call.passed()));
    }

    private record PassedPointers(Set<Operand> roots, boolean hasGlobal,
                                  boolean hasParameter, boolean unresolved) {}

    private PassedPointers passedPointers(Inst.Call call) {
        Set<Operand> roots = new HashSet<>();
        boolean hasGlobal = false;
        boolean hasParameter = false;
        boolean unresolved = false;
        for (Operand arg : call.args()) {
            if (!(arg.type() instanceof IrType.Ptr)) continue;
            Operand root = MemoryOptPass.pointerRoot(arg, geps);
            roots.add(root);
            if (root instanceof Operand.Global) hasGlobal = true;
            else if (arguments.contains(root)) hasParameter = true;
            else if (!locals.contains(root)) unresolved = true;
        }
        return new PassedPointers(roots, hasGlobal, hasParameter, unresolved);
    }

    private boolean touches(Operand root, Set<Operand.Global> globals) {
        return globals.contains(root) || (arguments.contains(root) && !globals.isEmpty());
    }

    private boolean aliasesPassed(Operand root, PassedPointers passed) {
        if (passed.unresolved() || passed.roots().contains(root)) return true;
        if (locals.contains(root)) return false;
        return passed.hasParameter() || (passed.hasGlobal() && arguments.contains(root));
    }

    private void clear() {
        invalidateAvailable(loc -> true);
        pending.clear();
    }

    private void invalidateAvailable(Predicate<Location> test) {
        var entries = available.entrySet().iterator();
        while (entries.hasNext()) {
            var entry = entries.next();
            if (test.test(entry.getKey())) {
                undo.add(new Undo(entry.getKey(), entry.getValue()));
                entries.remove();
            }
        }
    }

    private void remember(Location loc, Operand value) {
        undo.add(new Undo(loc, available.put(loc, value)));
    }

    private void restore(int checkpoint) {
        while (undo.size() > checkpoint) {
            Undo change = undo.remove(undo.size() - 1);
            if (change.previous() == null) available.remove(change.location());
            else available.put(change.location(), change.previous());
        }
    }

    private void read(Inst.Load load) {
        Location loc = location(load.address(), load.dest().type());
        if (loc == null) {
            pending.clear();
            return;
        }
        Operand value = available.get(loc);
        if (value == null) {
            remember(loc, load.dest());
        } else {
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
        invalidateAvailable(old -> !disjoint(old, loc));
        if (!(store.value() instanceof Operand.Undef)) remember(loc, store.value());
        // 只有确切覆盖才删旧写入，块结束或调用时丢弃记录但保留指令。
        Inst.Store previous = pending.put(loc, store);
        if (previous != null) dead.add(previous);
    }

    private Location location(Operand ptr, IrType type) {
        var path = new ArrayDeque<Step>();
        Inst.Gep gep;
        while ((gep = geps.get(ptr)) != null) {
            List<IndexExpr> indices = new ArrayList<>(gep.indices().size());
            for (Operand index : gep.indices()) {
                IndexExpr expr = normalizeIndex(index);
                if (expr.base() instanceof Operand.Undef) return null;
                indices.add(expr);
            }
            path.addFirst(new Step(gep.baseType(), List.copyOf(indices)));
            ptr = gep.basePtr();
        }
        if (escapedLocals.contains(ptr)
                || (!locals.contains(ptr) && !arguments.contains(ptr) && !(ptr instanceof Operand.Global))) {
            return null;
        }
        return new Location(ptr, List.copyOf(path), type);
    }

    private IndexExpr normalizeIndex(Operand op) {
        op = replacements.resolve(op);
        IrType type = op.type();
        boolean is32 = type instanceof IrType.I32;
        if (!is32 && !(type instanceof IrType.I64)) return new IndexExpr(type, op, 0L);
        long acc = 0L;
        Operand cur = op;
        for (int depth = 0; depth < 16; depth++) {
            if (cur instanceof Operand.IntConst constant) {
                acc += constant.value();
                return new IndexExpr(type, null, is32 ? (int) acc : acc);
            }
            Inst.Binary binary = addSubDefs.get(cur);
            if (binary == null || !binary.def().type().equals(type)) break;
            Operand left = replacements.resolve(binary.left());
            Operand right = replacements.resolve(binary.right());
            if (right instanceof Operand.IntConst constant) {
                acc += binary.op() == Inst.BinOp.ADD ? constant.value() : -constant.value();
                cur = left;
            } else if (binary.op() == Inst.BinOp.ADD && left instanceof Operand.IntConst constant) {
                acc += constant.value();
                cur = right;
            } else {
                break;
            }
            if (is32) acc = (int) acc;
        }
        return new IndexExpr(type, cur, acc);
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
            List<IndexExpr> left = x.indices(), right = y.indices();
            for (int j = 0; j < Math.min(left.size(), right.size()); j++) {
                IndexExpr p = left.get(j), q = right.get(j);
                if (p.equals(q)) continue;
                return p.type().equals(q.type()) && Objects.equals(p.base(), q.base())
                        && p.offset() != q.offset() && a.staysWithin(i) && b.staysWithin(i)
                        && disjointSelections(a, b, i, j, p, q);
            }
            if (left.size() != right.size()) return false;
        }
        return false;
    }

    private boolean disjointSelections(Location a, Location b, int step, int index,
                                       IndexExpr p, IndexExpr q) {
        IrType parent = a.path().get(step).baseType();
        for (int j = 1; j < index; j++) {
            parent = elementType(parent, a.path().get(step).indices().get(j), false);
        }
        IrType leftType = index == 0 ? parent : elementType(parent, p, false);
        IrType rightType = index == 0 ? parent : elementType(parent, q, false);
        boolean confined = withinSelection(a, step, index, leftType)
                && withinSelection(b, step, index, rightType);
        if (index > 0 && parent instanceof IrType.Struct) return confined;

        // LLVM scales sequential indices and wraps the byte offset at pointer width.
        long stride = allocationSize(leftType, false);
        if (stride == 0) return false;
        long width = stride;
        if (!confined) {
            List<IndexExpr> left = a.path().get(step).indices();
            List<IndexExpr> right = b.path().get(step).indices();
            if (!left.subList(index + 1, left.size()).equals(right.subList(index + 1, right.size()))
                    || !a.path().subList(step + 1, a.path().size())
                         .equals(b.path().subList(step + 1, b.path().size()))) return false;
            long leftWidth = byteSize(a.valueType(), false);
            long rightWidth = byteSize(b.valueType(), false);
            if (leftWidth == 0 || rightWidth == 0) return false;
            width = Math.max(leftWidth, rightWidth);
        }
        long delta = p.offset() - q.offset();
        if (p.type() instanceof IrType.I32 && p.base() != null) {
            // Sign extension can yield either signed difference for the same i32 residue.
            delta = Integer.toUnsignedLong((int) delta);
            if (!separated((delta - (1L << 32)) * stride, width)) return false;
        }
        return separated(delta * stride, width);
    }

    private boolean withinSelection(Location loc, int step, int index, IrType type) {
        for (int i = step; i < loc.path().size() && type != null; i++) {
            Step projection = loc.path().get(i);
            if (i != step && !projection.baseType().equals(type)) return false;
            int start = i == step ? index + 1 : 1;
            for (int j = start; j < projection.indices().size(); j++) {
                type = elementType(type, projection.indices().get(j), true);
            }
        }
        return loc.valueType().equals(type);
    }

    private IrType elementType(IrType type, IndexExpr index, boolean bounded) {
        if (type instanceof IrType.Array array
                && (!bounded || (index.base() == null && index.offset() >= 0 && index.offset() < array.length()))) {
            return array.element();
        }
        if (type instanceof IrType.Struct struct && index.base() == null) {
            IrModule.StructDef def = structs.get(struct.name());
            if (def != null && index.offset() >= 0 && index.offset() < def.fields().size()) {
                return def.fields().get((int) index.offset());
            }
        }
        return null;
    }

    private long byteSize(IrType type, boolean wordLayout) {
        if (type instanceof IrType.I32) return 4;
        if (!wordLayout && type instanceof IrType.I1) return 1;
        if (!wordLayout && type instanceof IrType.I64) return 8;
        if (type instanceof IrType.Vector vec) {
            long element = byteSize(vec.element(), wordLayout);
            return vec.lanes() > 0 && element <= Long.MAX_VALUE / vec.lanes() ? element * vec.lanes() : 0;
        }
        if (type instanceof IrType.Array array) {
            long element = allocationSize(array.element(), wordLayout);
            return array.length() > 0 && element <= Long.MAX_VALUE / array.length()
                    ? element * array.length() : 0;
        }
        if (type instanceof IrType.Struct struct) {
            IrModule.StructDef def = structs.get(struct.name());
            if (def == null) return 0;
            long size = 0;
            for (IrType field : def.fields()) {
                long fieldSize = allocationSize(field, true);
                if (fieldSize == 0 || fieldSize > Long.MAX_VALUE - size) return 0;
                size += fieldSize;
            }
            return size;
        }
        return 0;
    }

    private long allocationSize(IrType type, boolean wordLayout) {
        // Vector access widths do not establish allocation strides or struct padding.
        return type instanceof IrType.Vector ? 0 : byteSize(type, wordLayout);
    }

    private static boolean separated(long distance, long width) {
        return Long.compareUnsigned(distance, width) >= 0 && Long.compareUnsigned(-distance, width) >= 0;
    }
}
