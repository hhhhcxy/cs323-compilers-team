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
import impl.opt.loop.NaturalLoops.UnitCounter;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

final class LoopVectorize {
    private static final IrType I1 = IrType.I1.INSTANCE;
    private static final IrType I32 = IrType.I32.INSTANCE;
    private static final IrType I64 = IrType.I64.INSTANCE;
    // Logical lanes, independent of the target ISA. Memory alignment stays at 4 bytes.
    private static final int LOG_WIDTH = 4;
    private static final int WIDTH = 1 << LOG_WIDTH;
    private static final IrType.Vector V32 = new IrType.Vector(WIDTH, I32);
    private static final IrType.Vector V1 = new IrType.Vector(WIDTH, I1);
    private static final Operand ZERO = new Operand.ZeroInit(V32);

    private record Address(Operand base, IrType type, List<Operand> prefix, int offset) {}
    private record Access(Operand pointer, Address address, boolean write) {}
    private record InvariantRead(Operand index, int storeOffset) {}
    private record IndexOffset(Operand base, int offset) {}
    private record ElementPath(Operand base, IrType type, List<Operand> indices) {}
    private record Reduction(Inst.Phi phi, Inst update, BinOp operation, CmpPred minMax) {}

    private LoopVectorize() {}

    static boolean tryVectorize(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit,
                                Licm licm, Map<String, IrModule.StructDef> structs) {
        if (body.instructions().size() > 80) return false;
        Map<Operand, Inst> defs = NaturalLoops.definitions(List.of(body));
        UnitCounter counter = NaturalLoops.unitCounter(body, pre, body, defs);
        if (counter == null) return false;
        if (Unroll.smallConstantTrips(counter.start(), counter.bound(), counter.predicate(), 1) > 0) return false;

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

        Map<Inst, Address> addresses = new HashMap<>();
        List<Access> accesses = new ArrayList<>();
        var geps = NaturalLoops.geps(fn);
        for (Inst inst : body.instructions()) {
            Operand ptr;
            boolean write = inst instanceof Inst.Store;
            if (inst instanceof Inst.Load load && load.def().type() == I32
                    && (load.align() == 0 || load.align() >= 4)) ptr = load.address();
            else if (inst instanceof Inst.Store store && store.value().type() == I32
                    && (store.align() == 0 || store.align() >= 4)) ptr = store.address();
            else if (inst instanceof Inst.Load || inst instanceof Inst.Store) return false;
            else continue;
            Address address = address(ptr, defs, geps, counter.iv().def(), structs);
            if (write ? address == null
                    : address == null && (defs.containsKey(ptr) || ptr instanceof Operand.Undef)) return false;
            if (address != null) addresses.put(inst, address);
            accesses.add(new Access(ptr, address, write));
        }
        Set<InvariantRead> invariantReads = new LinkedHashSet<>();
        if (addresses.isEmpty() || !independent(fn, licm, accesses, geps, invariantReads)) return false;

        Set<Inst> scalarOnly = new HashSet<>(List.of(counter.test(), body.terminator()));
        for (Inst inst : addresses.keySet()) {
            Operand ptr = inst instanceof Inst.Load load ? load.address() : ((Inst.Store) inst).address();
            Inst.Gep gep = (Inst.Gep) defs.get(ptr);
            for (Inst user : users.getOrDefault(ptr, Set.of())) {
                if (!(user instanceof Inst.Load || user instanceof Inst.Store)) return false;
            }
            scalarOnly.add(gep);
        }
        // Address arithmetic can be omitted when all of its users are scalar
        // GEPs or the loop test. A shared ALU use still receives vector lanes.
        Set<Inst> indexMath = new HashSet<>();
        indexMath.add(counter.next());
        for (Inst inst : scalarOnly) {
            if (inst instanceof Inst.Gep gep
                    && defs.get(gep.indices().get(gep.indices().size() - 1)) instanceof Inst.Binary index)
                indexMath.add(index);
        }
        for (Inst index : indexMath)
            if (users.getOrDefault(index.def(), Set.of()).stream()
                    .allMatch(user -> user == counter.iv() || scalarOnly.contains(user))) scalarOnly.add(index);

        boolean vectorIv = false;
        for (Inst inst : body.instructions()) {
            if (inst instanceof Inst.Phi || scalarOnly.contains(inst)) continue;
            if (!supported(inst) || inst.uses().stream().anyMatch(Operand.Undef.class::isInstance)) return false;
            vectorIv |= inst.uses().contains(counter.iv().def());
        }
        emit(fn, pre, body, exit, counter, reductions, scalarOnly, addresses, invariantReads, vectorIv);
        return true;
    }

    private static Reduction reduction(BasicBlock pre, BasicBlock body, Inst.Phi phi,
                                       Map<Operand, Inst> defs, Map<Operand, Set<Inst>> users) {
        Operand acc = phi.def(), init = phi.valueFrom(pre.label());
        Inst update = defs.get(phi.valueFrom(body.label()));
        if (acc.type() != I32 || init == null || init instanceof Operand.Undef || defs.containsKey(init)
                || update == null || !users.getOrDefault(update.def(), Set.of()).equals(Set.of(phi))) return null;
        Set<Inst> accUsers = users.getOrDefault(acc, Set.of());
        if (update instanceof Inst.Binary bin && bin.op().isCommutative()
                && (acc.equals(bin.left()) != acc.equals(bin.right())) && accUsers.equals(Set.of(bin)))
            return new Reduction(phi, bin, bin.op(), null);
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
                case SDIV, SREM -> bin.right() instanceof Operand.IntConst c
                        && c.value() >= 2 && c.value() <= (1L << 30) && (c.value() & (c.value() - 1)) == 0;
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

    private static Address address(Operand ptr, Map<Operand, Inst> defs, Map<Operand, Inst.Gep> geps, Operand iv,
                                   Map<String, IrModule.StructDef> structs) {
        if (!(defs.get(ptr) instanceof Inst.Gep gep) || gep.indices().isEmpty()
                || defs.containsKey(gep.basePtr()) || gep.basePtr() instanceof Operand.Undef
                || !NaturalLoops.isI32Element(gep, structs)) return null;
        ElementPath path = elementPath(gep, geps);
        List<Operand> indices = path.indices();
        int last = indices.size() - 1;
        List<Operand> prefix = indices.subList(0, last);
        for (Operand index : prefix)
            if (defs.containsKey(index) || index instanceof Operand.Undef) return null;
        Operand index = indices.get(last);
        if (index.type() != I32) return null;
        int offset = 0;
        if (!index.equals(iv)) {
            if (!(defs.get(index) instanceof Inst.Binary bin)) return null;
            if (bin.left().equals(iv) && bin.right() instanceof Operand.IntConst c) {
                if (bin.op() == BinOp.ADD) offset = c.asI32();
                else if (bin.op() == BinOp.SUB) offset = -c.asI32();
                else return null;
            } else if (bin.op() == BinOp.ADD && bin.right().equals(iv) && bin.left() instanceof Operand.IntConst c) {
                offset = c.asI32();
            } else return null;
        }
        return new Address(path.base(), path.type(), prefix, offset);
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
            if (!type.equals(element) || !(type instanceof IrType.Array)) break;
            List<Operand> merged = new ArrayList<>(parent.indices());
            merged.addAll(indices.subList(1, indices.size()));
            indices = merged;
            base = parent.basePtr();
            type = parent.baseType();
        }
        return new ElementPath(base, type, indices);
    }

    private static boolean independent(IrFunction fn, Licm licm, List<Access> accesses,
                                       Map<Operand, Inst.Gep> geps, Set<InvariantRead> invariantReads) {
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
                if (a.equals(b) && (other.write() || j < i)) continue;
                // Different stores on the same root invalidate the load-before-store proof.
                if (other.write()) return false;
                if (b == null) {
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

    // distance 0 enumerates lanes. A power of two pairs the halves of each reduction group.
    private static Operand laneIndices(int distance) {
        List<Operand.IntConst> indices = new ArrayList<>(WIDTH);
        for (int i = 0; i < WIDTH; i++) indices.add(Operand.i32(i ^ distance));
        return new Operand.ConstVector(V32, indices);
    }

    private static Operand lanes(int value) {
        return new Operand.ConstVector(V32, Collections.nCopies(WIDTH, Operand.i32(value)));
    }

    private static Local shuffle(IrFunction fn, BasicBlock block, Operand value, Operand mask) {
        Local dest = fn.freshReg(value.type());
        block.add(new Inst.ShuffleVector(dest, value, new Operand.Undef(value.type()), mask));
        return dest;
    }

    private static Operand splat(IrFunction fn, BasicBlock pre, Operand value) {
        IrType.Vector type = value.type() == I1 ? V1 : V32;
        if (value instanceof Operand.IntConst c) return new Operand.ConstVector(type, Collections.nCopies(WIDTH, c));
        Local lane = fn.freshReg(type);
        pre.add(new Inst.InsertElement(lane, new Operand.Undef(type), value, Operand.i32(0)));
        return shuffle(fn, pre, lane, ZERO);
    }

    private static void emit(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                             UnitCounter counter, List<Reduction> reductions, Set<Inst> scalarOnly,
                             Map<Inst, Address> addresses, Set<InvariantRead> invariantReads, boolean vectorIv) {
        BasicBlock vecPre = new BasicBlock(fn.freshLabel("vecPre"));
        BasicBlock vecBody = new BasicBlock(fn.freshLabel("vecBody"));
        BasicBlock vecExit = new BasicBlock(fn.freshLabel("vecExit"));
        BasicBlock done = new BasicBlock(fn.freshLabel("vecDone"));
        Local chunks = guard(fn, pre, vecPre, tail, counter, addresses.values(), invariantReads);

        Local count = fn.freshReg(I64), iv = fn.freshReg(I32);
        Map<Operand, Operand> values = new HashMap<>();
        Map<Operand, Operand> splats = new HashMap<>();
        Map<Reduction, Operand> initials = new HashMap<>();
        Function<Operand, Operand> vector = value -> {
            Operand mapped = values.get(value);
            return mapped != null ? mapped : splats.computeIfAbsent(value, v -> splat(fn, vecPre, v));
        };
        Local laneIv = vectorIv ? fn.freshReg(V32) : null;
        if (laneIv != null) values.put(counter.iv().def(), laneIv);
        for (Reduction reduction : reductions) {
            Operand init = reduction.phi().valueFrom(pre.label());
            if (reduction.operation() == null) initials.put(reduction, vector.apply(init));
            else {
                int id = switch (reduction.operation()) {
                    case MUL -> 1;
                    case AND -> -1;
                    default -> 0;
                };
                Local first = fn.freshReg(V32);
                vecPre.add(new Inst.InsertElement(first, lanes(id), init, Operand.i32(0)));
                initials.put(reduction, first);
            }
            values.put(reduction.phi().def(), fn.freshReg(V32));
        }

        Map<Address, Local> pointers = new HashMap<>();
        for (Inst inst : tail.instructions()) {
            if (inst instanceof Inst.Phi || scalarOnly.contains(inst)) continue;
            Address address = addresses.get(inst);
            Local ptr = address == null ? null
                    : pointers.computeIfAbsent(address, a -> elementPointer(fn, vecPre, vecBody, iv, a));
            if (inst instanceof Inst.Load load) {
                if (ptr == null) {
                    Local loaded = fn.freshReg(I32);
                    vecPre.add(new Inst.Load(loaded, load.address(), load.align()));
                    values.put(load.def(), splat(fn, vecPre, loaded));
                } else {
                    Local dest = fn.freshReg(V32);
                    vecBody.add(new Inst.Load(dest, ptr, 4));
                    values.put(load.def(), dest);
                }
            } else if (inst instanceof Inst.Store store) {
                vecBody.add(new Inst.Store(vector.apply(store.value()), ptr, 4));
            } else {
                Local dest = fn.freshReg(inst.def().type() == I1 ? V1 : V32);
                if (inst instanceof Inst.Cast cast)
                    vecBody.add(new Inst.Select(dest, vector.apply(cast.source()), lanes(1), ZERO));
                else if (inst instanceof Inst.Binary bin && (bin.op() == BinOp.SDIV || bin.op() == BinOp.SREM))
                    emitDivision(fn, vecBody, dest, bin, vector.apply(bin.left()));
                else vecBody.add(inst.copyWith(dest, vector, label -> label));
                values.put(inst.def(), dest);
            }
        }

        Local next = Unroll.binary(fn, vecBody, BinOp.ADD, iv, Operand.i32(WIDTH));
        Local dec = Unroll.binary(fn, vecBody, BinOp.SUB, count, Operand.i64(1));
        vecBody.addPhi(NaturalLoops.merge(count, chunks, vecPre, dec, vecBody));
        vecBody.addPhi(NaturalLoops.merge(iv, counter.start(), vecPre, next, vecBody));
        if (laneIv != null) {
            Local first = Unroll.binary(fn, vecPre, BinOp.ADD, vector.apply(counter.start()), laneIndices(0));
            Local advance = Unroll.binary(fn, vecBody, BinOp.ADD, laneIv, lanes(WIDTH));
            vecBody.addPhi(NaturalLoops.merge(laneIv, first, vecPre, advance, vecBody));
        }
        Map<Operand, Operand> last = new HashMap<>();
        last.put(counter.iv().def(), Unroll.binary(fn, vecExit, BinOp.SUB, next, Operand.i32(1)));
        last.put(counter.next().def(), next);
        counter.iv().incomings().add(new Inst.PhiIncoming(next, vecExit.label()));
        for (Reduction reduction : reductions) {
            Operand update = values.get(reduction.update().def());
            Local acc = (Local) values.get(reduction.phi().def());
            vecBody.addPhi(NaturalLoops.merge(acc, initials.get(reduction), vecPre, update, vecBody));
            Local scalar = horizontal(fn, vecExit, reduction, update);
            reduction.phi().incomings().add(new Inst.PhiIncoming(scalar, vecExit.label()));
            last.put(reduction.update().def(), scalar);
        }
        vecPre.add(new Inst.Jump(vecBody.label()));
        Local more = Unroll.compare(fn, vecBody, CmpPred.SGT, dec, Operand.i64(0));
        vecBody.add(new Inst.Branch(more, vecBody.label(), vecExit.label()));
        Local leftover = Unroll.compare(fn, vecExit, counter.predicate(), next, counter.bound());
        vecExit.add(new Inst.Branch(leftover, tail.label(), done.label()));
        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), vecExit, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(vecPre, vecBody, vecExit, done));
    }

    private static void emitDivision(IrFunction fn, BasicBlock block, Local dest, Inst.Binary bin, Operand x) {
        int divisor = ((Operand.IntConst) bin.right()).asI32();
        int shift = Integer.numberOfTrailingZeros(divisor);
        Local sign = Unroll.binary(fn, block, BinOp.ASHR, x, lanes(31));
        Local bias = Unroll.binary(fn, block, BinOp.LSHR, sign, lanes(32 - shift));
        Local adjusted = Unroll.binary(fn, block, BinOp.ADD, x, bias);
        if (bin.op() == BinOp.SDIV) {
            block.add(new Inst.Binary(dest, BinOp.ASHR, adjusted, lanes(shift)));
        } else {
            Local multiple = Unroll.binary(fn, block, BinOp.AND, adjusted, lanes(-divisor));
            block.add(new Inst.Binary(dest, BinOp.SUB, x, multiple));
        }
    }

    private static Local guard(IrFunction fn, BasicBlock pre, BasicBlock vecPre, BasicBlock tail,
                               UnitCounter counter, Iterable<Address> addresses, Set<InvariantRead> invariantReads) {
        Local start = fn.freshReg(I64), bound = fn.freshReg(I64);
        pre.insertBeforeTerminator(new Inst.Cast(start, Inst.CastOp.SEXT, counter.start()));
        pre.insertBeforeTerminator(new Inst.Cast(bound, Inst.CastOp.SEXT, counter.bound()));
        Local trips = Unroll.binary(fn, pre, BinOp.SUB, bound, start);
        boolean inclusive = counter.predicate() == CmpPred.SLE;
        if (inclusive) trips = Unroll.binary(fn, pre, BinOp.ADD, trips, Operand.i64(1));
        // A broadcast load stays valid until the first store to its column.
        for (InvariantRead read : invariantReads) {
            Local column = fn.freshReg(I64);
            pre.insertBeforeTerminator(new Inst.Cast(column, Inst.CastOp.SEXT, read.index()));
            Local distance = Unroll.binary(fn, pre, BinOp.SUB, column, start);
            if (read.storeOffset() != 0)
                distance = Unroll.binary(fn, pre, BinOp.SUB, distance, Operand.i64(read.storeOffset()));
            Local afterStart = Unroll.compare(fn, pre, CmpPred.SGE, distance, Operand.i64(0));
            Local beforeEnd = Unroll.compare(fn, pre, CmpPred.SLT, distance, trips);
            Local limit = Unroll.binary(fn, pre, BinOp.AND, afterStart, beforeEnd);
            Local safeTrips = fn.freshReg(I64);
            pre.insertBeforeTerminator(new Inst.Select(safeTrips, limit, distance, trips));
            trips = safeTrips;
        }
        Local enough = Unroll.compare(fn, pre, CmpPred.SGE, trips, Operand.i64(WIDTH));
        if (inclusive) {
            Local finite = Unroll.compare(fn, pre, CmpPred.NE, counter.bound(), Operand.i32(Integer.MAX_VALUE));
            enough = Unroll.binary(fn, pre, BinOp.AND, enough, finite);
        }
        int min = 0, max = 0;
        for (Address address : addresses) {
            min = Math.min(min, address.offset());
            max = Math.max(max, address.offset());
        }
        if (min < 0) {
            Local low = Unroll.compare(fn, pre, CmpPred.SGE, start, Operand.i64((long) Integer.MIN_VALUE - min));
            enough = Unroll.binary(fn, pre, BinOp.AND, enough, low);
        }
        if (max > 0) {
            Local high = Unroll.compare(fn, pre, CmpPred.SLE, bound,
                    Operand.i64((long) Integer.MAX_VALUE - max + (inclusive ? 0 : 1)));
            enough = Unroll.binary(fn, pre, BinOp.AND, enough, high);
        }
        Local chunks = Unroll.binary(fn, pre, BinOp.LSHR, trips, Operand.i64(LOG_WIDTH));
        pre.setTerminator(new Inst.Branch(enough, vecPre.label(), tail.label()));
        return chunks;
    }

    private static Local elementPointer(IrFunction fn, BasicBlock pre, BasicBlock block, Local iv, Address address) {
        Operand index = address.offset() == 0 ? iv
                : Unroll.binary(fn, block, BinOp.ADD, iv, Operand.i32(address.offset()));
        List<Operand> indices = new ArrayList<>(address.prefix());
        Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
        if (indices.stream().anyMatch(i -> i instanceof Local)) {
            // Only the last index varies. Compute the address of column zero once.
            Local row = fn.freshReg(IrType.Ptr.INSTANCE);
            indices.add(Operand.i32(0));
            pre.add(new Inst.Gep(row, address.type(), address.base(), indices));
            block.add(new Inst.Gep(ptr, I32, row, List.of(index)));
        } else {
            indices.add(index);
            block.add(new Inst.Gep(ptr, address.type(), address.base(), indices));
        }
        return ptr;
    }

    private static Local horizontal(IrFunction fn, BasicBlock block, Reduction reduction, Operand value) {
        for (int distance = WIDTH / 2; distance > 0; distance /= 2) {
            Operand other = shuffle(fn, block, value, laneIndices(distance));
            value = combine(fn, block, reduction, value, other);
        }
        Local scalar = fn.freshReg(I32);
        block.add(new Inst.ExtractElement(scalar, value, Operand.i32(0)));
        return scalar;
    }

    private static Local combine(IrFunction fn, BasicBlock block, Reduction reduction, Operand a, Operand b) {
        if (reduction.operation() != null) return Unroll.binary(fn, block, reduction.operation(), a, b);
        Local cmp = fn.freshReg(V1), result = fn.freshReg(V32);
        block.add(new Inst.ICmp(cmp, reduction.minMax(), a, b));
        block.add(new Inst.Select(result, cmp, a, b));
        return result;
    }
}
