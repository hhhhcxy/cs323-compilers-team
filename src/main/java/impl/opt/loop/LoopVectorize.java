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
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;

final class LoopVectorize {
    private static final IrType I1 = IrType.I1.INSTANCE;
    private static final IrType I32 = IrType.I32.INSTANCE;
    private static final IrType I64 = IrType.I64.INSTANCE;
    private static final IrType.Vector V32 = new IrType.Vector(4, I32);
    private static final IrType.Vector V1 = new IrType.Vector(4, I1);
    private static final Operand ZERO = new Operand.ZeroInit(V32);

    private record Address(Operand base, IrType type, List<Operand> prefix, int offset) {}
    private record Access(Operand pointer, Address address, boolean write) {}
    private record Reduction(Inst.Phi phi, Inst update, BinOp operation, CmpPred minMax) {}

    private LoopVectorize() {}

    static boolean tryVectorize(IrFunction fn, BasicBlock pre, BasicBlock body, BasicBlock exit,
                                Licm licm, Map<String, IrModule.StructDef> structs) {
        if (body.instructions().size() > 40) return false;
        Map<Operand, Inst> defs = NaturalLoops.definitions(List.of(body));
        UnitCounter counter = NaturalLoops.unitCounter(body, pre, body, defs);
        if (counter == null) return false;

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
        for (Inst inst : body.instructions()) {
            Operand ptr;
            boolean write = inst instanceof Inst.Store;
            if (inst instanceof Inst.Load load && load.def().type() == I32
                    && (load.align() == 0 || load.align() >= 4)) ptr = load.address();
            else if (inst instanceof Inst.Store store && store.value().type() == I32
                    && (store.align() == 0 || store.align() >= 4)) ptr = store.address();
            else if (inst instanceof Inst.Load || inst instanceof Inst.Store) return false;
            else continue;
            Address address = address(ptr, defs, counter.iv().def(), structs);
            if (write ? address == null || address.offset() != 0
                    : address == null && (defs.containsKey(ptr) || ptr instanceof Operand.Undef)) return false;
            if (address != null) addresses.put(inst, address);
            accesses.add(new Access(ptr, address, write));
        }
        if (addresses.isEmpty() || !independent(fn, licm, accesses)) return false;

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
        emit(fn, pre, body, exit, counter, reductions, scalarOnly, addresses, vectorIv);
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

    private static Address address(Operand ptr, Map<Operand, Inst> defs, Operand iv,
                                   Map<String, IrModule.StructDef> structs) {
        if (!(defs.get(ptr) instanceof Inst.Gep gep) || gep.indices().isEmpty()
                || defs.containsKey(gep.basePtr()) || gep.basePtr() instanceof Operand.Undef
                || !NaturalLoops.isI32Element(gep, structs)) return null;
        List<Operand> indices = gep.indices();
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
        return new Address(gep.basePtr(), gep.baseType(), prefix, offset);
    }

    private static boolean independent(IrFunction fn, Licm licm, List<Access> accesses) {
        if (accesses.stream().noneMatch(Access::write)) return true;
        var geps = NaturalLoops.geps(fn);
        for (int i = 0; i < accesses.size(); i++) {
            Access store = accesses.get(i);
            if (!store.write()) continue;
            for (int j = 0; j < accesses.size(); j++) {
                if (i == j) continue;
                Access other = accesses.get(j);
                // LICM can prove a[i] and a[i+1] disjoint within one scalar
                // iteration. Only disjoint roots give that proof across lanes.
                if (NaturalLoops.distinctMemoryRoots(licm, geps, store.pointer(), other.pointer())) continue;
                if (!store.address().equals(other.address()) || !other.write() && i < j) return false;
            }
        }
        return true;
    }

    private static Operand lanes(int a, int b, int c, int d) {
        return new Operand.ConstVector(V32, List.of(Operand.i32(a), Operand.i32(b), Operand.i32(c), Operand.i32(d)));
    }

    private static Local shuffle(IrFunction fn, BasicBlock block, Operand value, Operand mask) {
        Local dest = fn.freshReg(value.type());
        block.add(new Inst.ShuffleVector(dest, value, new Operand.Undef(value.type()), mask));
        return dest;
    }

    private static Operand splat(IrFunction fn, BasicBlock pre, Operand value) {
        IrType.Vector type = value.type() == I1 ? V1 : V32;
        if (value instanceof Operand.IntConst c) return new Operand.ConstVector(type, List.of(c, c, c, c));
        Local lane = fn.freshReg(type);
        pre.add(new Inst.InsertElement(lane, new Operand.Undef(type), value, Operand.i32(0)));
        return shuffle(fn, pre, lane, ZERO);
    }

    private static void emit(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                             UnitCounter counter, List<Reduction> reductions, Set<Inst> scalarOnly,
                             Map<Inst, Address> addresses, boolean vectorIv) {
        BasicBlock vecPre = new BasicBlock(fn.freshLabel("vecPre"));
        BasicBlock vecBody = new BasicBlock(fn.freshLabel("vecBody"));
        BasicBlock vecExit = new BasicBlock(fn.freshLabel("vecExit"));
        BasicBlock done = new BasicBlock(fn.freshLabel("vecDone"));
        Local chunks = guard(fn, pre, vecPre, tail, counter, addresses.values());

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
                vecPre.add(new Inst.InsertElement(first, lanes(id, id, id, id), init, Operand.i32(0)));
                initials.put(reduction, first);
            }
            values.put(reduction.phi().def(), fn.freshReg(V32));
        }

        Map<Address, Local> pointers = new HashMap<>();
        for (Inst inst : tail.instructions()) {
            if (inst instanceof Inst.Phi || scalarOnly.contains(inst)) continue;
            Address address = addresses.get(inst);
            Local ptr = address == null ? null
                    : pointers.computeIfAbsent(address, a -> elementPointer(fn, vecBody, iv, a));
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
                    vecBody.add(new Inst.Select(dest, vector.apply(cast.source()), lanes(1, 1, 1, 1), ZERO));
                else vecBody.add(inst.copyWith(dest, vector, label -> label));
                values.put(inst.def(), dest);
            }
        }

        Local next = Unroll.binary(fn, vecBody, BinOp.ADD, iv, Operand.i32(4));
        Local dec = Unroll.binary(fn, vecBody, BinOp.SUB, count, Operand.i64(1));
        vecBody.addPhi(NaturalLoops.merge(count, chunks, vecPre, dec, vecBody));
        vecBody.addPhi(NaturalLoops.merge(iv, counter.start(), vecPre, next, vecBody));
        if (laneIv != null) {
            Local first = Unroll.binary(fn, vecPre, BinOp.ADD, vector.apply(counter.start()), lanes(0, 1, 2, 3));
            Local advance = Unroll.binary(fn, vecBody, BinOp.ADD, laneIv, lanes(4, 4, 4, 4));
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

    private static Local guard(IrFunction fn, BasicBlock pre, BasicBlock vecPre, BasicBlock tail,
                               UnitCounter counter, Iterable<Address> addresses) {
        Local start = fn.freshReg(I64), bound = fn.freshReg(I64);
        pre.insertBeforeTerminator(new Inst.Cast(start, Inst.CastOp.SEXT, counter.start()));
        pre.insertBeforeTerminator(new Inst.Cast(bound, Inst.CastOp.SEXT, counter.bound()));
        Local trips = Unroll.binary(fn, pre, BinOp.SUB, bound, start);
        boolean inclusive = counter.predicate() == CmpPred.SLE;
        if (inclusive) trips = Unroll.binary(fn, pre, BinOp.ADD, trips, Operand.i64(1));
        Local enough = Unroll.compare(fn, pre, CmpPred.SGE, trips, Operand.i64(4));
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
        Local chunks = Unroll.binary(fn, pre, BinOp.LSHR, trips, Operand.i64(2));
        pre.setTerminator(new Inst.Branch(enough, vecPre.label(), tail.label()));
        return chunks;
    }

    private static Local elementPointer(IrFunction fn, BasicBlock block, Local iv, Address address) {
        Operand index = address.offset() == 0 ? iv
                : Unroll.binary(fn, block, BinOp.ADD, iv, Operand.i32(address.offset()));
        List<Operand> indices = new ArrayList<>(address.prefix());
        indices.add(index);
        Local ptr = fn.freshReg(IrType.Ptr.INSTANCE);
        block.add(new Inst.Gep(ptr, address.type(), address.base(), indices));
        return ptr;
    }

    private static Local horizontal(IrFunction fn, BasicBlock block, Reduction reduction, Operand value) {
        Operand pairs = combine(fn, block, reduction, value, shuffle(fn, block, value, lanes(2, 3, 0, 1)));
        Operand all = combine(fn, block, reduction, pairs, shuffle(fn, block, pairs, lanes(1, 0, 3, 2)));
        Local scalar = fn.freshReg(I32);
        block.add(new Inst.ExtractElement(scalar, all, Operand.i32(0)));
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
