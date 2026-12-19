package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import impl.opt.loop.NaturalLoops.PointerRange;
import impl.opt.loop.NaturalLoops.UnitCounter;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import java.util.function.IntUnaryOperator;

final class LoopVectorize {
    private static final IrType I1 = IrType.I1.INSTANCE;
    private static final IrType I32 = IrType.I32.INSTANCE;
    private static final IrType I64 = IrType.I64.INSTANCE;
    // Logical lanes, independent of the target ISA. Memory alignment stays at 4 bytes.
    private static final int WIDTH = 16;

    // The final subscript is iv +/- invariant + offset. A null invariant means zero.
    private record Shift(Operand invariant, boolean subtract) {}
    private static final Shift NONE = new Shift(null, false);
    private record Address(Operand base, IrType type, List<Operand> prefix,
                           Shift shift, int offset, int fields) {}
    private record Field(Address address, int index) {}
    private record Access(Operand pointer, Address address, boolean write) {}
    private record AliasPair(Access store, Access other) {}
    private record InvariantRead(Operand index, int storeOffset) {}
    private record IndexOffset(Operand base, int offset) {}
    private record ElementPath(Operand base, IrType type, List<Operand> indices) {}
    private record Reduction(Inst.Phi phi, Inst update, BinOp operation, CmpPred minMax) {}

    private record Plan(UnitCounter counter, int step, List<Reduction> reductions,
                        Set<Inst> skip, Map<Inst, Field> memory, Map<Inst, CmpPred> extrema,
                        boolean vectorIv, boolean twice) {}

    private LoopVectorize() {}

    private static UnitCounter descending(BasicBlock pre, BasicBlock body, Map<Operand, Inst> defs) {
        if (!(body.terminator() instanceof Inst.Branch br) || !br.trueLabel().equals(body.label())
                || !(defs.get(br.condition()) instanceof Inst.ICmp cmp)) return null;
        for (Inst.Phi phi : body.phis()) {
            Operand start = phi.valueFrom(pre.label()), back = phi.valueFrom(body.label());
            if (phi.def().type() != I32 || start == null || start instanceof Operand.Undef || defs.containsKey(start)
                    || !(defs.get(back) instanceof Inst.Binary next) || Unroll.constStep(next, phi.def()) != -1)
                continue;
            boolean left = cmp.left().equals(back);
            if (!left && !cmp.right().equals(back)) continue;
            Operand bound = left ? cmp.right() : cmp.left();
            CmpPred pred = left ? cmp.pred() : cmp.pred().swapOperands();
            if (!defs.containsKey(bound) && !(bound instanceof Operand.Undef)
                    && (pred == CmpPred.SGT || pred == CmpPred.SGE || pred == CmpPred.NE))
                return new UnitCounter(phi, start, bound, next, cmp, pred);
        }
        return null;
    }

    static boolean tryVectorize(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit,
                                Licm licm, Map<String, IrModule.StructDef> structs) {
        if (body.instructions().size() > 120) return false;
        Map<Operand, Inst> defs = NaturalLoops.definitions(List.of(body));
        UnitCounter counter = NaturalLoops.unitCounter(body, pre, body, defs);
        int step = counter == null ? -1 : 1;
        if (step < 0) counter = descending(pre, body, defs);
        if (counter == null) return false;
        if (Unroll.smallConstantTrips(counter.start(), counter.bound(), counter.predicate(), step) > 0) return false;

        Map<Operand, Set<Inst>> users = new HashMap<>();
        Set<Operand> escapes = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) {
                for (Operand use : inst.uses()) {
                    if (!defs.containsKey(use)) continue;
                    if (block == body) users.computeIfAbsent(use, key -> new HashSet<>()).add(inst);
                    else escapes.add(use);
                }
            }
        }
        if (users.getOrDefault(counter.test().def(), Set.of()).size() != 1) return false;
        List<Reduction> reductions = new ArrayList<>();
        Set<Operand> allowedEscapes = new HashSet<>(List.of(counter.iv().def(), counter.next().def()));
        for (Inst.Phi phi : body.phis()) {
            if (phi == counter.iv()) continue;
            Reduction reduction = reduction(pre, body, phi, defs, users);
            if (reduction == null || !allowedEscapes.add(reduction.update().def())) return false;
            reductions.add(reduction);
        }
        if (!allowedEscapes.containsAll(escapes)) return false;

        Map<Inst, Field> memory = new LinkedHashMap<>();
        List<Access> accesses = new ArrayList<>();
        var geps = NaturalLoops.geps(fn);
        Set<Inst> skip = new HashSet<>(List.of(counter.test(), body.terminator()));
        Map<Inst, CmpPred> extrema = new HashMap<>();
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Select select && select.def().type() == I32) {
                CmpPred pred = NaturalLoops.minMax(select, select.trueValue(), defs);
                if (pred != null) {
                    extrema.put(inst, pred);
                    if (users.get(select.condition()).size() == 1) skip.add(defs.get(select.condition()));
                }
            }
            Operand ptr;
            IrType type;
            boolean write = inst instanceof Inst.Store;
            if (inst instanceof Inst.Load load) {
                if (load.align() != 0 && load.align() < 4) return false;
                ptr = load.address();
                type = load.def().type();
            } else if (inst instanceof Inst.Store store) {
                if (store.value().type() != I32 || store.align() != 0 && store.align() < 4) return false;
                ptr = store.address();
                type = I32;
            } else continue;
            if (!defs.containsKey(ptr)) {
                if (write || type != I32 || ptr instanceof Operand.Undef) return false;
                accesses.add(new Access(ptr, null, false));
                continue;
            }
            Field field = address(ptr, type, defs, geps, counter.iv().def(), structs);
            if (field == null || write && field.address().fields() != 1) return false;
            accesses.add(new Access(ptr, field.address(), write));
            if (type == I32) memory.put(inst, field);
            else {
                // A by-value struct argument can become one load with several extracts after inlining.
                skip.add(inst);
                for (Inst use : users.getOrDefault(inst.def(), Set.of())) {
                    if (!(use instanceof Inst.ExtractValue ex) || ex.def().type() != I32
                            || ex.index() < 0 || ex.index() >= field.address().fields()) return false;
                    memory.put(use, new Field(field.address(), ex.index()));
                }
            }
        }
        Set<InvariantRead> invariantReads = new LinkedHashSet<>();
        Set<Shift> descendingReads = new LinkedHashSet<>();
        Set<AliasPair> aliases = new LinkedHashSet<>();
        if (memory.isEmpty() || !independent(fn, licm, accesses, geps, invariantReads, descendingReads, aliases, step))
            return false;

        // Walk backwards so nested index expressions used only by GEPs disappear as a unit.
        boolean vectorIv = false, expensive = false;
        int cost = 0;
        for (int i = body.instructions().size() - 1; i >= 0; i--) {
            Inst inst = body.instructions().get(i);
            if (inst instanceof Inst.Phi || skip.contains(inst)) continue;
            if (inst instanceof Inst.Gep || inst instanceof Inst.Binary) {
                boolean scalar = true;
                for (Inst user : users.getOrDefault(inst.def(), Set.of())) {
                    if (user == counter.iv() || skip.contains(user)) continue;
                    if (inst instanceof Inst.Gep && memory.containsKey(user)) continue;
                    scalar = false;
                }
                if (scalar && (inst instanceof Inst.Gep || !((Inst.Binary) inst).op().mayTrap())) {
                    skip.add(inst);
                    continue;
                }
            }
            if (!memory.containsKey(inst) && !supported(inst)
                    || inst.uses().stream().anyMatch(Operand.Undef.class::isInstance)) return false;
            if (inst instanceof Inst.Binary bin && bin.op().mayTrap()) {
                long d = Math.abs(((Operand.IntConst) bin.right()).value());
                expensive |= (d & (d - 1)) != 0;
                cost += 3;
            }
            vectorIv |= inst.uses().contains(counter.iv().def());
            cost += memory.containsKey(inst) ? memory.get(inst).address().fields() : 1;
        }
        // Charge interleaved loads for their extra chunks and keep wide i64 products single.
        Plan plan = new Plan(counter, step, reductions, skip, memory, extrema, vectorIv,
                cost <= 13 && reductions.size() <= 2 && !expensive);
        emit(fn, pre, body, exit, plan, invariantReads, descendingReads, aliases);
        return true;
    }

    private static Reduction reduction(BasicBlock pre, BasicBlock body, Inst.Phi phi,
                                       Map<Operand, Inst> defs, Map<Operand, Set<Inst>> users) {
        Operand acc = phi.def(), init = phi.valueFrom(pre.label());
        Inst update = defs.get(phi.valueFrom(body.label()));
        if (acc.type() != I32 || init == null || init instanceof Operand.Undef || defs.containsKey(init)
                || update == null || !users.getOrDefault(update.def(), Set.of()).equals(Set.of(phi))) return null;
        Set<Inst> accUsers = users.getOrDefault(acc, Set.of());
        if (update instanceof Inst.Binary bin && bin.op().isCommutative()) {
            // A field sum such as acc + p[i].x + p[i].y has multiple adds.
            // Every link must use the preceding result exactly once, with no side users.
            Operand link = acc;
            while (users.getOrDefault(link, Set.of()).size() == 1) {
                Inst user = users.get(link).iterator().next();
                if (!(user instanceof Inst.Binary op) || op.op() != bin.op()
                        || link.equals(op.left()) == link.equals(op.right())) break;
                if (user == update) return new Reduction(phi, bin, bin.op(), null);
                link = op.def();
            }
        }
        if (update instanceof Inst.Select select) {
            CmpPred pred = NaturalLoops.minMax(select, acc, defs);
            if (pred != null && accUsers.equals(Set.of(select, defs.get(select.condition())))
                    && users.getOrDefault(select.condition(), Set.of()).equals(Set.of(select)))
                return new Reduction(phi, select, null, pred);
        }
        return null;
    }

    private static boolean supported(Inst inst) {
        if (inst instanceof Inst.Binary bin) {
            if (bin.def().type() == I1)
                return bin.op() == BinOp.AND || bin.op() == BinOp.OR || bin.op() == BinOp.XOR;
            if (bin.def().type() != I32) return false;
            return switch (bin.op()) {
                case ADD, SUB, MUL, AND, OR, XOR -> true;
                case SHL, LSHR, ASHR -> bin.right() instanceof Operand.IntConst amount
                        && amount.value() >= 0 && amount.value() < 32;
                case SDIV, SREM -> bin.right() instanceof Operand.IntConst c && c.value() != 0;
                default -> false;
            };
        }
        if (inst instanceof Inst.ICmp cmp) return cmp.left().type() == I32 && cmp.right().type() == I32;
        if (inst instanceof Inst.Select select)
            return select.condition().type() == I1 && select.def().type() == I32;
        if (inst instanceof Inst.Cast cast)
            return cast.op() == Inst.CastOp.ZEXT && cast.source().type() == I1 && cast.def().type() == I32;
        return inst instanceof Inst.Load || inst instanceof Inst.Store;
    }

    private static Field address(Operand ptr, IrType loaded, Map<Operand, Inst> defs,
                                 Map<Operand, Inst.Gep> geps, Operand iv, Map<String, IrModule.StructDef> structs) {
        if (!(defs.get(ptr) instanceof Inst.Gep gep) || gep.indices().isEmpty()) return null;
        ElementPath path = elementPath(gep, geps);
        if (defs.containsKey(path.base()) || path.base() instanceof Operand.Undef) return null;
        List<Operand> indices = path.indices();
        int last = indices.size() - 1, fields = 1, field = 0;
        IrType type = path.type();
        for (int d = 1; d <= last; d++) {
            if (type instanceof IrType.Array array) type = array.element();
            else if (type instanceof IrType.Struct struct && indices.get(d) instanceof Operand.IntConst c) {
                var def = structs.get(struct.name());
                if (def == null || c.value() < 0 || c.value() >= def.fields().size()) return null;
                if (d == last && loaded == I32) {
                    field = c.asI32();
                    last--;
                    break;
                }
                type = def.fields().get(c.asI32());
            } else return null;
        }
        if (type instanceof IrType.Struct struct) {
            var def = structs.get(struct.name());
            if (def == null || (loaded == I32 ? last == indices.size() - 1 : !type.equals(loaded))) return null;
            fields = def.fields().size();
            if ((fields != 2 && fields != 3 && fields != 4) || field < 0 || field >= fields
                    || def.fields().stream().anyMatch(t -> t != I32)) return null;
        } else if (type != I32 || loaded != I32) return null;
        List<Operand> prefix = indices.subList(0, last);
        for (Operand index : prefix)
            if (defs.containsKey(index) || index instanceof Operand.Undef) return null;
        Operand index = indices.get(last);
        if (index.type() != I32) return null;
        long offset = 0;
        Shift shift = NONE;
        while (!index.equals(iv)) {
            if (!(defs.get(index) instanceof Inst.Binary bin)
                    || bin.op() != BinOp.ADD && bin.op() != BinOp.SUB) return null;
            boolean subtract = bin.op() == BinOp.SUB;
            Operand term = bin.right();
            index = bin.left();
            if (!subtract && !defs.containsKey(index)) {
                index = term;
                term = bin.left();
            }
            if (term instanceof Operand.IntConst c) {
                offset += subtract ? -c.value() : c.value();
                if (offset < Integer.MIN_VALUE || offset > Integer.MAX_VALUE) return null;
            } else {
                if (shift != NONE || term instanceof Operand.Undef || defs.containsKey(term) || fields != 1)
                    return null;
                shift = new Shift(term, subtract);
            }
        }
        return new Field(new Address(path.base(), path.type(), prefix, shift, (int) offset, fields), field);
    }

    private static ElementPath elementPath(Inst.Gep gep, Map<Operand, Inst.Gep> geps) {
        List<Operand> indices = gep.indices();
        Operand base = gep.basePtr();
        IrType type = gep.baseType();
        // LICM can hoist a row GEP while leaving the column GEP in the loop.
        while (indices.get(0) instanceof Operand.IntConst zero && zero.value() == 0) {
            Inst.Gep parent = geps.get(base);
            if (parent == null || parent.indices().isEmpty()) break;
            IrType element = parent.baseType();
            for (int d = 1; d < parent.indices().size() && element instanceof IrType.Array array; d++)
                element = array.element();
            if (!type.equals(element) || !(type instanceof IrType.Array || type instanceof IrType.Struct)) break;
            List<Operand> merged = new ArrayList<>(parent.indices());
            merged.addAll(indices.subList(1, indices.size()));
            indices = merged;
            base = parent.basePtr();
            type = parent.baseType();
        }
        return new ElementPath(base, type, indices);
    }

    private static boolean independent(IrFunction fn, Licm licm, List<Access> accesses,
                                       Map<Operand, Inst.Gep> geps, Set<InvariantRead> invariantReads,
                                       Set<Shift> descendingReads, Set<AliasPair> aliases, int step) {
        if (accesses.stream().noneMatch(Access::write)) return true;
        var defs = NaturalLoops.definitions(fn.blocks());
        for (int i = 0; i < accesses.size(); i++) {
            Access store = accesses.get(i);
            if (!store.write()) continue;
            for (int j = 0; j < accesses.size(); j++) {
                if (i == j) continue;
                Access other = accesses.get(j);
                // Check dependence across all lanes for accesses sharing a root.
                if (NaturalLoops.distinctMemoryRoots(licm, geps, store.pointer(), other.pointer())) continue;
                Address a = store.address(), b = other.address();
                Operand root = NaturalLoops.memoryRoot(geps, store.pointer());
                Operand otherRoot = NaturalLoops.memoryRoot(geps, other.pointer());
                if (!root.equals(otherRoot)) {
                    if (a.fields() != 1 || !fn.parameters().contains(root) && !fn.parameters().contains(otherRoot))
                        return false;
                    // A null address here is an invariant i32 load. Check a
                    // store/store pair only once, even if both roots are parameters.
                    if (!other.write() || i < j) aliases.add(new AliasPair(store, other));
                    if (aliases.size() > 4) return false;
                    continue;
                }
                if (b != null && b.fields() > 1) return false;
                if (a.equals(b) && (other.write() || j < i)) continue;
                if (b == null) {
                    if (a.shift() != NONE) return false;
                    Inst.Gep gep = geps.get(other.pointer());
                    if (gep == null || gep.indices().isEmpty()) return false;
                    ElementPath path = elementPath(gep, geps);
                    int last = a.prefix().size();
                    if (!a.base().equals(path.base()) || !a.type().equals(path.type())
                            || path.indices().size() != last + 1
                            || !a.prefix().equals(path.indices().subList(0, last))) return false;
                    Operand column = path.indices().get(last);
                    if (column.type() != I32 || column instanceof Operand.Undef) return false;
                    invariantReads.add(new InvariantRead(column, a.offset()));
                    continue;
                }
                if (!a.base().equals(b.base()) || !a.type().equals(b.type())
                        || a.prefix().size() != b.prefix().size()) return false;
                if (other.write()) {
                    if (!a.shift().equals(b.shift()) || !disjointRows(a, b, defs)) return false;
                    continue;
                }
                if (!a.shift().equals(b.shift())) {
                    // Descending load-before-store: read at or below the current index,
                    // strictly below all earlier writes. Guard the shift sign and both endpoints.
                    if (step > 0 || j >= i || !a.prefix().equals(b.prefix())
                            || a.shift() != NONE || a.offset() != b.offset()) return false;
                    descendingReads.add(b.shift());
                    continue;
                }
                if (step < 0 && j < i && a.prefix().equals(b.prefix()) && b.offset() <= a.offset()) continue;
                if (j < i && a.offset() == b.offset() && sameLaneOrDisjoint(a, b)) continue;
                if (!disjointRows(a, b, defs)) return false;
            }
        }
        return true;
    }

    private static boolean sameLaneOrDisjoint(Address a, Address b) {
        int last = a.prefix().size();
        long rowWidth = arrayStride(a.type(), last - 1);
        // All prefix strides are multiples of the row width. Bound their sum
        // so sign-extended i32 differences cannot wrap byte offsets into adjacent lanes.
        if (rowWidth < WIDTH) return false;
        long strides = 0;
        for (int d = 0; d < last; d++) {
            if (a.prefix().get(d).equals(b.prefix().get(d))) continue;
            if (a.prefix().get(d).type() != I32 || b.prefix().get(d).type() != I32) return false;
            strides += arrayStride(a.type(), d);
        }
        return strides < (1L << 28);
    }

    private static boolean disjointRows(Address a, Address b, Map<Operand, Inst> defs) {
        int dim = -1;
        for (int d = 0; d < a.prefix().size(); d++) {
            if (a.prefix().get(d).equals(b.prefix().get(d))) continue;
            if (d == 0 || dim >= 0) return false;
            dim = d;
        }
        if (dim < 1) return false;
        long stride = arrayStride(a.type(), dim);
        if (stride < WIDTH || stride > (1L << 28)) return false;
        Operand row = a.prefix().get(dim), otherRow = b.prefix().get(dim);
        if (row.type() != I32 || otherRow.type() != I32) return false;
        IndexOffset left = indexOffset(row, defs), right = indexOffset(otherRow, defs);
        if (!left.base().equals(right.base())) return false;
        int delta = right.offset() - left.offset();
        if (delta == 0 || delta < -16 || delta > 16 || Math.abs(delta) * stride > (1L << 28)) return false;
        long columnDelta = (long) b.offset() - a.offset();
        long regular = delta * stride + columnDelta;
        // The affine difference is modulo 2^32. After sign extension the
        // actual row difference can also be delta +/- 2^32.
        long wrapped = (delta - Long.signum(delta) * (1L << 32)) * stride + columnDelta;
        return Math.abs(regular) >= WIDTH && Math.abs(wrapped) >= WIDTH;
    }

    private static long arrayStride(IrType type, int dim) {
        if (dim < 0) return 0;
        long stride = 1;
        for (int d = 1; type instanceof IrType.Array array; d++) {
            if (array.length() <= 0) return 0;
            if (d > dim) stride = Math.min(1_000_000_001L, stride * array.length());
            type = array.element();
        }
        return type == I32 ? stride : 0;
    }

    private static IndexOffset indexOffset(Operand index, Map<Operand, Inst> defs) {
        int offset = 0;
        while (defs.get(index) instanceof Inst.Binary bin) {
            if (bin.right() instanceof Operand.IntConst c && (bin.op() == BinOp.ADD || bin.op() == BinOp.SUB)) {
                offset += bin.op() == BinOp.ADD ? c.asI32() : -c.asI32();
                index = bin.left();
            } else if (bin.op() == BinOp.ADD && bin.left() instanceof Operand.IntConst c) {
                offset += c.asI32();
                index = bin.right();
            } else break;
        }
        return index instanceof Operand.IntConst c ? new IndexOffset(Operand.i32(0), offset + c.asI32())
                : new IndexOffset(index, offset);
    }

    private record Guard(BasicBlock entry, Operand trips, Operand split, Operand remaining) {}

    private static Guard guard(IrFunction fn, BasicBlock pre, BasicBlock dispatch, BasicBlock tail,
                               Plan plan, Set<InvariantRead> invariantReads, Set<Shift> descendingReads,
                               Set<AliasPair> aliases) {
        UnitCounter counter = plan.counter();
        boolean down = plan.step() < 0;
        boolean inclusive = counter.predicate() == CmpPred.SLE || counter.predicate() == CmpPred.SGE;
        Local start = Unroll.wide(fn, pre, counter.start()), bound = Unroll.wide(fn, pre, counter.bound());
        Local trips = Unroll.binary(fn, pre, BinOp.SUB, down ? start : bound, down ? bound : start);
        if (inclusive) trips = Unroll.binary(fn, pre, BinOp.ADD, trips, Operand.i64(1));
        Operand total = trips, split = null, remaining = null;
        // With several possible conflicts or carried reductions, let the original
        // scalar tail finish from the first conflict as before.
        for (InvariantRead read : invariantReads) {
            Local column = Unroll.wide(fn, pre, read.index());
            if (read.storeOffset() != 0)
                column = Unroll.binary(fn, pre, BinOp.SUB, column, Operand.i64(read.storeOffset()));
            Local distance = Unroll.binary(fn, pre, BinOp.SUB, down ? start : column, down ? column : start);
            Local afterStart = Unroll.compare(fn, pre, CmpPred.SGE, distance, Operand.i64(0));
            Local beforeEnd = Unroll.compare(fn, pre, CmpPred.SLT, distance, trips);
            Local limit = Unroll.binary(fn, pre, BinOp.AND, afterStart, beforeEnd);
            Local safeTrips = fn.freshReg(I64);
            pre.insertBeforeTerminator(new Inst.Select(safeTrips, limit, distance, trips));
            trips = safeTrips;
            if (invariantReads.size() == 1 && plan.reductions().isEmpty()) {
                split = limit;
                Operand suffix = Unroll.binary(fn, pre, BinOp.SUB, total, distance);
                remaining = Unroll.binary(fn, pre, BinOp.SUB, suffix, Operand.i64(1));
            }
        }
        Local enough = Unroll.compare(fn, pre, CmpPred.SGE, split == null ? trips : total, Operand.i64(4));
        if (inclusive) {
            int extreme = down ? Integer.MIN_VALUE : Integer.MAX_VALUE;
            Local finite = Unroll.compare(fn, pre, CmpPred.NE, counter.bound(), Operand.i32(extreme));
            enough = Unroll.binary(fn, pre, BinOp.AND, enough, finite);
        }
        // On the positive-trip path the endpoints are ordered. For an exclusive
        // bound, move its one-element adjustment to the RHS of the comparison.
        Map<Shift, int[]> ranges = new LinkedHashMap<>();
        for (Field field : plan.memory().values()) {
            Address a = field.address();
            int[] range = ranges.computeIfAbsent(a.shift(), key -> new int[2]);
            range[0] = Math.min(range[0], a.offset());
            range[1] = Math.max(range[1], a.offset());
        }
        for (var entry : ranges.entrySet()) {
            Shift shift = entry.getKey();
            int min = entry.getValue()[0], max = entry.getValue()[1];
            Operand low = down ? bound : start, high = down ? start : bound;
            if (shift != NONE) {
                Operand delta = Unroll.wide(fn, pre, shift.invariant());
                BinOp op = shift.subtract() ? BinOp.SUB : BinOp.ADD;
                low = Unroll.binary(fn, pre, op, low, delta);
                high = Unroll.binary(fn, pre, op, high, delta);
                if (descendingReads.contains(shift)) {
                    Local safe = Unroll.compare(fn, pre, shift.subtract() ? CmpPred.SGE : CmpPred.SLE,
                            delta, Operand.i64(0));
                    enough = Unroll.binary(fn, pre, BinOp.AND, enough, safe);
                }
            }
            if (shift != NONE || min < 0) {
                long floor = (long) Integer.MIN_VALUE - min - (down && !inclusive ? 1 : 0);
                Local safe = Unroll.compare(fn, pre, CmpPred.SGE, low, Operand.i64(floor));
                enough = Unroll.binary(fn, pre, BinOp.AND, enough, safe);
            }
            if (shift != NONE || max > 0) {
                long ceiling = (long) Integer.MAX_VALUE - max + (!down && !inclusive ? 1 : 0);
                Local safe = Unroll.compare(fn, pre, CmpPred.SLE, high, Operand.i64(ceiling));
                enough = Unroll.binary(fn, pre, BinOp.AND, enough, safe);
            }
        }
        BasicBlock entry = pre;
        if (!aliases.isEmpty()) {
            entry = new BasicBlock(fn.freshLabel("vecAlias"));
            fn.blocks().add(entry);
            pre.setTerminator(new Inst.Branch(enough, entry.label(), tail.label()));
            for (Inst.Phi phi : tail.phis())
                phi.incomings().add(new Inst.PhiIncoming(phi.valueFrom(pre.label()), entry.label()));
            Operand low = down ? bound : start;
            if (down && !inclusive) low = Unroll.binary(fn, entry, BinOp.ADD, low, Operand.i64(1));
            Map<Access, PointerRange> cache = new HashMap<>();
            Operand safe = null;
            for (AliasPair pair : aliases) {
                PointerRange a = range(fn, entry, pair.store(), low, total, cache);
                PointerRange b = range(fn, entry, pair.other(), low, total, cache);
                Operand apart = NaturalLoops.disjoint(fn, entry, a, b);
                safe = safe == null ? apart : Unroll.binary(fn, entry, BinOp.AND, safe, apart);
            }
            entry.add(new Inst.Branch(safe, dispatch.label(), tail.label()));
        } else pre.setTerminator(new Inst.Branch(enough, dispatch.label(), tail.label()));
        return new Guard(entry, trips, split, remaining);
    }

    // The guard proves all subscripts fit in signed i32. Compute the half-open
    // interval in i64, including every i32 in an interleaved vector load.
    private static PointerRange range(IrFunction fn, BasicBlock block, Access access,
                                      Operand low, Operand total, Map<Access, PointerRange> cache) {
        if (cache.containsKey(access)) return cache.get(access);
        Address a = access.address();
        Operand first = access.pointer(), length = Operand.i64(1);
        if (a != null) {
            Shift shift = a.shift();
            if (shift != NONE)
                low = Unroll.binary(fn, block, shift.subtract() ? BinOp.SUB : BinOp.ADD,
                        low, Unroll.wide(fn, block, shift.invariant()));
            if (a.offset() != 0) low = Unroll.binary(fn, block, BinOp.ADD, low, Operand.i64(a.offset()));
            List<Operand> indices = new ArrayList<>(a.prefix());
            indices.add(low);
            Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
            block.add(new Inst.Gep(ptr, a.type(), a.base(), indices));
            first = ptr;
            length = a.fields() == 1 ? total : Unroll.binary(fn, block, BinOp.MUL, total, Operand.i64(a.fields()));
        }
        PointerRange result = new PointerRange(first, NaturalLoops.advanceI32(fn, block, first, length));
        cache.put(access, result);
        return result;
    }

    private static Local merge(IrFunction fn, BasicBlock join, Operand a, BasicBlock fromA,
                               Operand b, BasicBlock fromB) {
        Local result = fn.freshReg(a.type());
        join.addPhi(NaturalLoops.merge(result, a, fromA, b, fromB));
        return result;
    }

    private static void emit(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit, Plan plan,
                             Set<InvariantRead> invariantReads, Set<Shift> descendingReads, Set<AliasPair> aliases) {
        UnitCounter counter = plan.counter();
        BasicBlock dispatch = new BasicBlock(fn.freshLabel("vecCheck"));
        BasicBlock check = dispatch;
        Guard guard = guard(fn, pre, dispatch, tail, plan, invariantReads, descendingReads, aliases);
        Operand trips = guard.trips(), start = counter.start();
        BasicBlock conflict = null;
        Local pending = null, cursor = null;
        Operand resume = null;
        if (guard.split() != null) {
            conflict = new BasicBlock(fn.freshLabel("vecConflict"));
            cursor = fn.freshReg(I32);
            Map<Operand, Operand> values = Unroll.cloneLane(fn, tail, conflict,
                    Map.of(counter.iv().def(), cursor), Set.of(counter.test()));
            resume = values.get(counter.next().def());
            start = merge(fn, dispatch, start, guard.entry(), resume, conflict);
            trips = merge(fn, dispatch, trips, guard.entry(), guard.remaining(), conflict);
            pending = merge(fn, dispatch, guard.split(), guard.entry(), Operand.i1(false), conflict);
        }
        Operand current = start;
        Map<Reduction, Operand> scalars = new HashMap<>();
        for (Reduction r : plan.reductions()) scalars.put(r, r.phi().valueFrom(pre.label()));

        // The next block starts at the original IV plus the number of trips
        // rounded down to this width. No loop-carried IV is needed between stages.
        Local count = fn.freshReg(I32);
        check.add(new Inst.Cast(count, Inst.CastOp.TRUNC, trips));
        int chunk = plan.twice() ? WIDTH * 2 : WIDTH;
        for (int size = chunk; size >= 4; size /= 2) {
            boolean main = size == chunk;
            int width = Math.min(size, WIDTH);
            BasicBlock body = new BasicBlock(fn.freshLabel(main ? "vecBody" : "vec" + width));
            BasicBlock setup = main ? new BasicBlock(fn.freshLabel("vecPre")) : body;
            BasicBlock finish = main ? new BasicBlock(fn.freshLabel("vecReduce")) : body;
            BasicBlock join = new BasicBlock(fn.freshLabel("vecJoin"));
            fn.blocks().add(check);
            if (main) fn.blocks().add(setup);
            fn.blocks().add(body);
            if (main) fn.blocks().add(finish);

            Operand bits = Unroll.binary(fn, check, BinOp.AND, count, Operand.i32(main ? -size : size));
            Operand take = Unroll.compare(fn, check, CmpPred.NE, bits, Operand.i32(0));
            Operand span = main ? bits : Unroll.binary(fn, check, BinOp.AND, count, Operand.i32(-size));
            Operand end = Unroll.binary(fn, check, plan.step() > 0 ? BinOp.ADD : BinOp.SUB, start, span);
            check.add(new Inst.Branch(take, setup.label(), join.label()));
            Operand iv = main ? fn.freshReg(I32) : current;
            Emitter emitter = new Emitter(fn, plan, setup, body, width);
            Map<Reduction, Operand> results = new HashMap<>();
            for (int part = 0; part < size / width; part++) {
                int offset = plan.step() * part * width - (plan.step() < 0 ? width - 1 : 0);
                Operand first = offset == 0 ? iv : Unroll.binary(fn, body, BinOp.ADD, iv, Operand.i32(offset));
                Map<Operand, Operand> values = new HashMap<>();
                Map<Reduction, Operand> initials = new HashMap<>();
                for (Reduction r : plan.reductions()) {
                    // Fold the old scalar into exactly one accumulator. Arithmetic
                    // epilogues combine after the reduction to avoid inserting a lane.
                    boolean seed = part == 0 && (main || r.minMax() != null);
                    Operand initial = emitter.initial(r, seed ? scalars.get(r) : null);
                    values.put(r.phi().def(), main ? fn.freshReg(emitter.v32) : initial);
                    initials.put(r, initial);
                }
                emitter.emitBody(tail, first, values);
                for (Reduction r : plan.reductions()) {
                    Operand update = values.get(r.update().def());
                    if (main) body.addPhi(NaturalLoops.merge((Local) values.get(r.phi().def()),
                            initials.get(r), setup, update, body));
                    if (part > 0) update = emitter.combine(finish, r, results.get(r), update);
                    results.put(r, update);
                }
            }
            if (main) {
                Local next = Unroll.binary(fn, body, BinOp.ADD, iv, Operand.i32(plan.step() * size));
                setup.add(new Inst.Jump(body.label()));
                body.addPhi(NaturalLoops.merge((Local) iv, current, setup, next, body));
                Local more = Unroll.compare(fn, body, CmpPred.NE, next, end);
                body.add(new Inst.Branch(more, body.label(), finish.label()));
            }
            current = end;
            for (Reduction r : plan.reductions()) {
                Operand scalar = emitter.horizontal(finish, r, results.get(r));
                if (!main && r.operation() != null)
                    scalar = Unroll.binary(fn, finish, r.operation(), scalars.get(r), scalar);
                scalars.put(r, merge(fn, join, scalars.get(r), check, scalar, finish));
            }
            finish.add(new Inst.Jump(join.label()));
            check = join;
        }

        if (conflict != null) {
            // Run the 0..3 unprocessed lanes and exactly the conflict lane in
            // scalar order. The shared dispatch reloads broadcasts on re-entry,
            // even when either vector segment is empty.
            BasicBlock finish = new BasicBlock(fn.freshLabel("vecFinish"));
            Local splitIv = Unroll.binary(fn, check, plan.step() > 0 ? BinOp.ADD : BinOp.SUB, start, count);
            check.add(new Inst.Branch(pending, conflict.label(), finish.label()));
            conflict.addPhi(NaturalLoops.merge(cursor, current, check, resume, conflict));
            Operand atSplit = Unroll.compare(fn, conflict, CmpPred.EQ, cursor, splitIv);
            conflict.add(new Inst.Branch(atSplit, dispatch.label(), conflict.label()));
            fn.blocks().addAll(List.of(check, conflict));
            check = finish;
        }
        BasicBlock done = new BasicBlock(fn.freshLabel("vecDone"));
        Map<Operand, Operand> last = new HashMap<>();
        last.put(counter.iv().def(), Unroll.binary(fn, check, BinOp.SUB, current, Operand.i32(plan.step())));
        last.put(counter.next().def(), current);
        counter.iv().incomings().add(new Inst.PhiIncoming(current, check.label()));
        for (Reduction r : plan.reductions()) {
            r.phi().incomings().add(new Inst.PhiIncoming(scalars.get(r), check.label()));
            last.put(r.update().def(), scalars.get(r));
        }
        Local leftover = Unroll.compare(fn, check, counter.predicate(), current, counter.bound());
        check.add(new Inst.Branch(leftover, tail.label(), done.label()));
        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), check, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(check, done));
    }

    private static final class Emitter {
        private final IrFunction fn;
        private final Plan plan;
        private final BasicBlock setup, body;
        private final int width;
        private final IrType.Vector v32, v1;
        private final Map<Operand, Operand> splats = new HashMap<>();
        private final Map<Operand, Operand> broadcasts = new HashMap<>();

        Emitter(IrFunction fn, Plan plan, BasicBlock setup, BasicBlock body, int width) {
            this.fn = fn;
            this.plan = plan;
            this.setup = setup;
            this.body = body;
            this.width = width;
            v32 = new IrType.Vector(width, I32);
            v1 = new IrType.Vector(width, I1);
        }

        private Operand mask(IntUnaryOperator index) {
            List<Operand.IntConst> indices = new ArrayList<>(width);
            for (int i = 0; i < width; i++) indices.add(Operand.i32(index.applyAsInt(i)));
            return new Operand.ConstVector(v32, indices);
        }

        private Operand lanes(int value) {
            return new Operand.ConstVector(v32, Collections.nCopies(width, Operand.i32(value)));
        }

        private Local shuffle(BasicBlock block, Operand a, Operand b, Operand mask) {
            Local result = fn.freshReg(a.type());
            block.add(new Inst.ShuffleVector(result, a, b, mask));
            return result;
        }

        private Operand splat(BasicBlock block, Operand value) {
            IrType.Vector type = new IrType.Vector(width, value.type());
            if (value instanceof Operand.IntConst c) return new Operand.ConstVector(type, Collections.nCopies(width, c));
            Local lane = fn.freshReg(type);
            block.add(new Inst.InsertElement(lane, new Operand.Undef(type), value, Operand.i32(0)));
            return shuffle(block, lane, new Operand.Undef(type), new Operand.ZeroInit(v32));
        }

        private Operand broadcast(Operand value) {
            return splats.computeIfAbsent(value, v -> splat(setup, v));
        }

        private Operand initial(Reduction r, Operand init) {
            if (r.minMax() != null) {
                if (init != null) return broadcast(init);
                return lanes(r.minMax() == CmpPred.SLT ? Integer.MAX_VALUE : Integer.MIN_VALUE);
            }
            int id = switch (r.operation()) {
                case MUL -> 1;
                case AND -> -1;
                default -> 0;
            };
            if (init == null || init.equals(Operand.i32(id))) return lanes(id);
            Local first = fn.freshReg(v32);
            setup.add(new Inst.InsertElement(first, lanes(id), init, Operand.i32(0)));
            return first;
        }

        private Local intrinsic(BasicBlock block, IrType result, String op, Operand... args) {
            Local dest = fn.freshReg(result);
            block.add(new Inst.Call(dest, result, "@llvm." + op + ".v" + width + "i32", List.of(args)));
            return dest;
        }

        private Operand minMax(BasicBlock block, CmpPred pred, Operand a, Operand b) {
            return intrinsic(block, v32, pred == CmpPred.SLT ? "smin" : "smax", a, b);
        }

        private Operand combine(BasicBlock block, Reduction r, Operand a, Operand b) {
            if (r.operation() != null) return Unroll.binary(fn, block, r.operation(), a, b);
            return minMax(block, r.minMax(), a, b);
        }

        private Operand horizontal(BasicBlock block, Reduction r, Operand value) {
            if (r.operation() != null)
                return intrinsic(block, I32, "vector.reduce." + r.operation().llvm(), value);
            for (int distance = width / 2; distance > 0; distance /= 2) {
                int bit = distance;
                Operand other = shuffle(block, value, new Operand.Undef(v32), mask(i -> i ^ bit));
                value = minMax(block, r.minMax(), value, other);
            }
            Local result = fn.freshReg(I32);
            block.add(new Inst.ExtractElement(result, value, Operand.i32(0)));
            return result;
        }

        private void emitBody(BasicBlock tail, Operand first, Map<Operand, Operand> values) {
            if (plan.vectorIv()) {
                Operand lanes = Unroll.binary(fn, body, BinOp.ADD, splat(body, first), mask(i -> i));
                values.put(plan.counter().iv().def(), lanes);
            }
            Map<Address, Local> pointers = new HashMap<>();
            Map<Address, Operand[]> structs = new HashMap<>();
            Map<Field, Operand> fields = new HashMap<>();
            Function<Operand, Operand> vector = v ->
                    values.containsKey(v) ? values.get(v) : broadcast(v);
            for (Inst inst : tail.instructions()) {
                if (inst instanceof Inst.Phi || plan.skip().contains(inst)) continue;
                Field field = plan.memory().get(inst);
                Operand dest;
                if (field != null) {
                    Address a = field.address();
                    Local ptr = pointers.computeIfAbsent(a, key -> elementPointer(first, key));
                    if (inst instanceof Inst.Store store) {
                        body.add(new Inst.Store(vector.apply(store.value()), ptr, 4));
                        continue;
                    }
                    if (a.fields() == 1) dest = load(ptr);
                    else dest = fields.computeIfAbsent(field, f -> deinterleave(
                            structs.computeIfAbsent(a, key -> loadStruct(ptr, key.fields())), f.index()));
                } else if (inst instanceof Inst.Load load) {
                    dest = broadcasts.computeIfAbsent(load.address(), ptr -> {
                        Local scalar = fn.freshReg(I32);
                        setup.add(new Inst.Load(scalar, ptr, load.align()));
                        return broadcast(scalar);
                    });
                } else if (inst instanceof Inst.Select select && plan.extrema().containsKey(inst)) {
                    dest = minMax(body, plan.extrema().get(inst), vector.apply(select.trueValue()),
                            vector.apply(select.falseValue()));
                } else if (inst instanceof Inst.Binary bin && bin.op().mayTrap()) {
                    dest = division(bin, vector.apply(bin.left()));
                } else {
                    Local result = fn.freshReg(inst.def().type() == I1 ? v1 : v32);
                    if (inst instanceof Inst.Cast cast)
                        body.add(new Inst.Select(result, vector.apply(cast.source()), lanes(1), lanes(0)));
                    else body.add(inst.copyWith(result, vector, label -> label));
                    dest = result;
                }
                values.put(inst.def(), dest);
            }
        }

        private Local elementPointer(Operand iv, Address address) {
            Operand index = iv;
            Shift shift = address.shift();
            if (shift != NONE)
                index = Unroll.binary(fn, body, shift.subtract() ? BinOp.SUB : BinOp.ADD, index, shift.invariant());
            if (address.offset() != 0)
                index = Unroll.binary(fn, body, BinOp.ADD, index, Operand.i32(address.offset()));
            List<Operand> indices = new ArrayList<>(address.prefix());
            Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
            if (address.fields() == 1 && indices.stream().anyMatch(i -> i instanceof Local)) {
                Local row = fn.freshReg(IrType.Ptr.INSTANCE);
                indices.add(Operand.i32(0));
                setup.add(new Inst.Gep(row, address.type(), address.base(), indices));
                body.add(new Inst.Gep(ptr, I32, row, List.of(index)));
            } else {
                indices.add(index);
                body.add(new Inst.Gep(ptr, address.type(), address.base(), indices));
            }
            return ptr;
        }

        private Local load(Operand ptr) {
            Local result = fn.freshReg(v32);
            body.add(new Inst.Load(result, ptr, 4));
            return result;
        }

        private Operand[] loadStruct(Local ptr, int count) {
            Operand[] chunks = new Operand[count];
            chunks[0] = load(ptr);
            for (int i = 1; i < count; i++) {
                Local next = fn.freshReg(IrType.Ptr.INSTANCE);
                body.add(new Inst.Gep(next, I32, ptr, List.of(Operand.i32(i * width))));
                chunks[i] = load(next);
            }
            return chunks;
        }

        private Operand deinterleave(Operand[] chunks, int field) {
            if (chunks.length == 3) {
                Operand ab = shuffle(body, chunks[0], chunks[1],
                        mask(i -> 3 * i + field < 2 * width ? 3 * i + field : 0));
                return shuffle(body, ab, chunks[2],
                        mask(i -> 3 * i + field < 2 * width ? i : width + (3 * i + field - 2 * width)));
            }
            Operand parity = mask(i -> 2 * i + (field & 1));
            Operand lo = shuffle(body, chunks[0], chunks[1], parity);
            if (chunks.length == 2) return lo;
            Operand hi = shuffle(body, chunks[2], chunks[3], parity);
            return shuffle(body, lo, hi, mask(i -> 2 * i + (field >> 1)));
        }

        private Operand division(Inst.Binary bin, Operand x) {
            int divisor = ((Operand.IntConst) bin.right()).asI32();
            long ad = Math.abs((long) divisor);
            if (ad == 1) {
                if (bin.op() == BinOp.SREM) return lanes(0);
                return divisor == 1 ? x : Unroll.binary(fn, body, BinOp.SUB, lanes(0), x);
            }
            int k = 63 - Long.numberOfLeadingZeros(ad);
            Operand quotient;
            if ((ad & (ad - 1)) == 0) {
                Local sign = Unroll.binary(fn, body, BinOp.ASHR, x, lanes(31));
                Local bias = Unroll.binary(fn, body, BinOp.LSHR, sign, lanes(32 - k));
                Local adjusted = Unroll.binary(fn, body, BinOp.ADD, x, bias);
                if (bin.op() == BinOp.SREM) {
                    Local multiple = Unroll.binary(fn, body, BinOp.AND, adjusted, lanes((int) -ad));
                    return Unroll.binary(fn, body, BinOp.SUB, x, multiple);
                }
                quotient = Unroll.binary(fn, body, BinOp.ASHR, adjusted, lanes(k));
            } else {
                // 2^p < M*ad < 2^p+ad and |x|*ad < 2^p. The reciprocal error
                // is below 1/ad, with negative exact multiples rounded down by one.
                int p = 32 + k;
                long m = ((1L << p) + ad - 1) / ad;
                Local wide = fn.freshReg(new IrType.Vector(width, I64));
                body.add(new Inst.Cast(wide, Inst.CastOp.SEXT, x));
                Local product = Unroll.binary(fn, body, BinOp.MUL, wide, broadcast(Operand.i64(m)));
                Local shifted = Unroll.binary(fn, body, BinOp.ASHR, product, broadcast(Operand.i64(p)));
                Local narrow = fn.freshReg(v32);
                body.add(new Inst.Cast(narrow, Inst.CastOp.TRUNC, shifted));
                Local sign = Unroll.binary(fn, body, BinOp.LSHR, x, lanes(31));
                quotient = Unroll.binary(fn, body, BinOp.ADD, narrow, sign);
                if (bin.op() == BinOp.SREM) {
                    Local multiple = Unroll.binary(fn, body, BinOp.MUL, quotient, lanes((int) ad));
                    return Unroll.binary(fn, body, BinOp.SUB, x, multiple);
                }
            }
            return divisor > 0 ? quotient : Unroll.binary(fn, body, BinOp.SUB, lanes(0), quotient);
        }
    }
}
