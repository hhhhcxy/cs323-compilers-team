package impl.opt.loop;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.Inst.BinOp;
import impl.ir.Inst.CmpPred;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.Local;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;

import static impl.ir.Operand.i32;
import static impl.ir.Operand.i64;
import static impl.opt.loop.Unroll.binary;
import static impl.opt.loop.Unroll.compare;

final class ModularLoopOpt {
    private record Term(Operand value, int divisor, long max) {}
    private record Recurrence(Inst.Phi x, Inst.Binary update, List<Inst.Phi> totals, Term term,
                              int modulus, int a1, int a2, int a3, boolean useA3, boolean fuseTotal) {}

    private ModularLoopOpt() {}

    static boolean tryExpand(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit) {
        if (tail.instructions().size() > 35) return false;
        for (Inst inst : tail.instructions()) {
            if (!(inst instanceof Inst.Phi || inst instanceof Inst.Branch || Licm.pure(inst))) return false;
        }
        var defs = NaturalLoops.definitions(List.of(tail));
        var counter = NaturalLoops.unitCounter(tail, pre, tail, defs);
        if (counter == null) return false;
        if (counter.start() instanceof Operand.IntConst start && start.value() < 0
                || counter.predicate() == CmpPred.SLE && counter.bound().equals(i32(Integer.MAX_VALUE)))
            return false;
        if (Unroll.smallConstantTrips(counter.start(), counter.bound(), counter.predicate(), 1) > 0)
            return false;
        for (Inst.Phi phi : tail.phis()) {
            if (phi == counter.iv()) continue;
            Recurrence recurrence = match(pre, tail, counter, defs, phi);
            if (recurrence == null) continue;
            expand(fn, pre, tail, exit, counter, recurrence, defs);
            return true;
        }
        return false;
    }

    private static Recurrence match(BasicBlock pre, BasicBlock body, NaturalLoops.UnitCounter counter,
                                    Map<Operand, Inst> defs, Inst.Phi x) {
        if (!validPhi(x, pre, defs) || !(defs.get(x.valueFrom(body.label())) instanceof Inst.Binary rem)
                || rem.op() != BinOp.SREM || !(rem.right() instanceof Operand.IntConst m)
                || m.value() < 3 || m.value() > 400_000_000) return null;
        int modulus = m.asI32();
        if ((modulus & (modulus - 1)) == 0) return null;

        Operand linear = rem.left(), term = i32(0);
        int a = coefficient(linear, x.def(), defs);
        if (a == 0 && defs.get(linear) instanceof Inst.Binary add && add.op() == BinOp.ADD) {
            a = coefficient(add.left(), x.def(), defs);
            term = add.right();
            if (a == 0) {
                a = coefficient(add.right(), x.def(), defs);
                term = add.left();
            }
        }
        if (a < 1 || a >= modulus) return null;
        Term input = matchTerm(term, defs, counter, modulus);
        if (input == null) return null;
        long a2 = (long) a * a % modulus, a3 = a2 * a % modulus;
        long limit = modulus - 1L, max = input.max();
        long room1 = Integer.MAX_VALUE - a * limit;
        long room2 = Integer.MAX_VALUE - a2 * limit;
        if (room1 < 0 || room2 < 0) return null;
        long safeTerm = Math.min(room1, room2 / (a + 1L));
        if (!defs.containsKey(term) && !(term instanceof Operand.IntConst)) {
            max = Math.min(max, safeTerm);
            input = new Term(term, 0, max);
        } else if (max > safeTerm) return null;
        // a3 multiplies x modulo m, but the nested affine term contains
        // the full a*a coefficient of the first input.
        boolean useA3 = a3 * limit + ((long) a * a + a + 1L) * max <= Integer.MAX_VALUE;
        List<Inst.Phi> totals = new ArrayList<>();
        for (Inst.Phi phi : body.phis()) {
            if (phi == x || phi == counter.iv()) continue;
            if (!validPhi(phi, pre, defs) || !(defs.get(phi.valueFrom(body.label())) instanceof Inst.Binary sumRem)
                    || sumRem.op() != BinOp.SREM || !sumRem.right().equals(m)
                    || !(defs.get(sumRem.left()) instanceof Inst.Binary sum) || sum.op() != BinOp.ADD
                    || !rem.def().equals(other(sum, phi.def()))) return null;
            for (Inst inst : body.instructions()) {
                if (inst != sum && inst.uses().contains(phi.def())) return null;
            }
            totals.add(phi);
        }
        return new Recurrence(x, rem, totals, input, modulus, a, (int) a2, (int) a3,
                useA3, 5L * limit <= Integer.MAX_VALUE);
    }

    private static boolean validPhi(Inst.Phi phi, BasicBlock pre, Map<Operand, Inst> defs) {
        Operand initial = phi.valueFrom(pre.label());
        return phi.def().type() == IrType.I32.INSTANCE && initial != null && !(initial instanceof Operand.Undef)
                && !defs.containsKey(initial);
    }

    private static Operand other(Inst.Binary bin, Operand value) {
        if (bin.left().equals(value)) return bin.right();
        return bin.right().equals(value) ? bin.left() : null;
    }

    private static int coefficient(Operand value, Operand x, Map<Operand, Inst> defs) {
        if (value.equals(x)) return 1;
        if (defs.get(value) instanceof Inst.Binary mul && mul.op() == BinOp.MUL
                && other(mul, x) instanceof Operand.IntConst a) return a.asI32();
        return 0;
    }

    private static Term matchTerm(Operand value, Map<Operand, Inst> defs,
                                  NaturalLoops.UnitCounter counter, int modulus) {
        if (value instanceof Operand.IntConst c)
            return c.value() >= 0 && c.value() < modulus ? new Term(c, 0, c.value()) : null;
        if (value instanceof Operand.Undef) return null;
        if (!defs.containsKey(value)) return new Term(value, 0, modulus - 1L);
        if (defs.get(value) instanceof Inst.Binary rem && rem.op() == BinOp.SREM
                && rem.left().equals(counter.iv().def()) && rem.right() instanceof Operand.IntConst d
                && d.value() >= 4 && d.value() < modulus)
            return new Term(value, d.asI32(), d.value() - 1);
        if (value.equals(counter.iv().def()) && counter.bound() instanceof Operand.IntConst bound) {
            long max = bound.value() - (counter.predicate() == CmpPred.SLE ? 0 : 1);
            if (max >= 0 && max < modulus) return new Term(value, 0, max);
        }
        return null;
    }

    private static void expand(IrFunction fn, BasicBlock pre, BasicBlock tail, BasicBlock exit,
                               NaturalLoops.UnitCounter counter, Recurrence rec, Map<Operand, Inst> defs) {
        BasicBlock peel = new BasicBlock(fn.freshLabel("modPeel"));
        BasicBlock fast = new BasicBlock(fn.freshLabel("modFastPre"));
        BasicBlock main = new BasicBlock(fn.freshLabel("modBody4"));
        BasicBlock rem = new BasicBlock(fn.freshLabel("modRemPre"));
        BasicBlock done = new BasicBlock(fn.freshLabel("modExit"));
        List<Inst.Phi> phis = tail.phis();

        Operand start = cast(fn, pre, IrType.I64.INSTANCE, Inst.CastOp.SEXT, counter.start());
        Operand bound = cast(fn, pre, IrType.I64.INSTANCE, Inst.CastOp.SEXT, counter.bound());
        Operand trips = binary(fn, pre, BinOp.SUB, bound, start);
        boolean inclusive = counter.predicate() == CmpPred.SLE;
        if (inclusive) trips = binary(fn, pre, BinOp.ADD, trips, i64(1));
        Operand guard = binary(fn, pre, BinOp.AND,
                compare(fn, pre, CmpPred.SGE, trips, i64(5)),
                compare(fn, pre, CmpPred.SGE, counter.start(), i32(0)));
        if (inclusive)
            guard = binary(fn, pre, BinOp.AND, guard,
                    compare(fn, pre, CmpPred.NE, counter.bound(), i32(Integer.MAX_VALUE)));
        Term term = rec.term();
        if (!defs.containsKey(term.value()) && !(term.value() instanceof Operand.IntConst)) {
            guard = binary(fn, pre, BinOp.AND, guard,
                    compare(fn, pre, CmpPred.ULE, term.value(), i32((int) term.max())));
        }
        pre.setTerminator(new Inst.Branch(guard, peel.label(), tail.label()));

        Map<Operand, Operand> inputs = new HashMap<>();
        for (Inst.Phi phi : phis) inputs.put(phi.def(), phi.valueFrom(pre.label()));
        Map<Operand, Operand> peeled = Unroll.nextInputs(phis, tail,
                Unroll.cloneLane(fn, tail, peel, inputs, Set.of()));
        // The peel uses the original wrapping arithmetic. Its signed remainders
        // prove the upper bounds, so only the signs need checking here.
        Operand nonnegative = compare(fn, peel, CmpPred.SGE, peeled.get(rec.x().def()), i32(0));
        for (Inst.Phi total : rec.totals())
            nonnegative = binary(fn, peel, BinOp.AND, nonnegative,
                    compare(fn, peel, CmpPred.SGE, peeled.get(total.def()), i32(0)));
        peel.add(new Inst.Branch(nonnegative, fast.label(), tail.label()));

        Local count = fn.freshLocal("modCount", IrType.I64.INSTANCE);
        Operand iv = fn.freshLocal("modIv", IrType.I32.INSTANCE);
        Operand x0 = fn.freshLocal("modX", IrType.I32.INSTANCE);
        Operand chunks = binary(fn, fast, BinOp.LSHR, binary(fn, fast, BinOp.SUB, trips, i64(1)), i64(2));
        Operand[] e = laneTerms(fn, fast, main, counter, term, peeled.get(counter.iv().def()), iv);
        Operand c01 = affine(fn, main, rec.a1(), e[0], e[1]);
        Operand c23 = affine(fn, main, rec.a1(), e[2], e[3]);
        Operand p1 = affine(fn, main, rec.a1(), x0, e[0]);
        Operand x1 = unsignedModI32(fn, main, p1, rec.modulus());
        Operand p2 = affine(fn, main, rec.a2(), x0, c01);
        Operand x2 = unsignedModI32(fn, main, p2, rec.modulus());
        Operand p3 = rec.useA3()
                ? affine(fn, main, rec.a3(), x0, affine(fn, main, rec.a1(), c01, e[2]))
                : affine(fn, main, rec.a1(), x2, e[2]);
        Operand x3 = unsignedModI32(fn, main, p3, rec.modulus());
        // Center the fourth coefficient modulo m to shorten the dependency
        // chain. For a negative coefficient use (m - x0) * abs(a4).
        int m = rec.modulus();
        int a4 = (int) ((long) rec.a2() * rec.a2() % m);
        if (a4 > m / 2) a4 -= m;
        long room = Integer.MAX_VALUE - (long) Math.abs(a4) * m;
        Operand p4;
        if (room >= 0 && term.max() <= room / (rec.a2() + 1L) / (rec.a1() + 1L)) {
            Operand base = a4 < 0 ? binary(fn, main, BinOp.SUB, i32(m), x0) : x0;
            p4 = affine(fn, main, Math.abs(a4), base, affine(fn, main, rec.a2(), c01, c23));
        } else p4 = affine(fn, main, rec.a2(), x2, c23);
        Operand x4 = unsignedModI32(fn, main, p4, m);

        Map<Operand, Operand> carried = new HashMap<>(), last = new HashMap<>();
        Operand ivNext = binary(fn, main, BinOp.ADD, iv, i32(4));
        carried.put(counter.iv().def(), ivNext);
        carried.put(rec.x().def(), x4);
        last.put(counter.iv().def(), binary(fn, rem, BinOp.SUB, ivNext, i32(1)));
        last.put(counter.next().def(), ivNext);
        last.put(rec.x().def(), x3);
        last.put(rec.update().def(), x4);
        if (term.divisor() != 0) last.put(term.value(), e[3]);
        Set<Operand> needed = escapedDefinitions(fn, tail, defs);
        Set<Operand> known = new HashSet<>(last.keySet());
        for (Inst.Phi total : rec.totals()) known.add(total.valueFrom(tail.label()));
        List<Inst> rebuild = exitComputations(tail, needed, known);
        // A fused total only needs the residue of the sum. Defer the
        // first three reductions when the entire sum fits in signed i32.
        long coeff = (long) rec.a1() + rec.a2() + rec.a3();
        long terms = (rec.a1() + 1L) * (rec.a1() + 1L) + 2;
        if (!rec.totals().isEmpty() && rec.fuseTotal() && rec.useA3()
                && (coeff + 2) * (m - 1L) + terms * term.max() <= Integer.MAX_VALUE) {
            x1 = p1;
            x2 = p2;
            x3 = p3;
        }
        addTotals(fn, main, rem, tail, rec, carried, last, needed, peeled, fast, x1, x2, x3, x4);

        Operand dec = binary(fn, main, BinOp.SUB, count, i64(1));
        main.addPhi(NaturalLoops.merge(count, chunks, fast, dec, main));
        main.addPhi(NaturalLoops.merge((Local) iv, peeled.get(counter.iv().def()), fast, ivNext, main));
        main.addPhi(NaturalLoops.merge((Local) x0, peeled.get(rec.x().def()), fast, x4, main));
        fast.add(new Inst.Jump(main.label()));
        main.add(new Inst.Branch(compare(fn, main, CmpPred.SGT, dec, i64(0)), main.label(), rem.label()));
        for (Inst.Phi phi : phis) {
            phi.incomings().add(new Inst.PhiIncoming(peeled.get(phi.def()), peel.label()));
            phi.incomings().add(new Inst.PhiIncoming(carried.get(phi.def()), rem.label()));
        }
        for (Inst inst : rebuild) {
            Local value = fn.freshReg(inst.def().type());
            rem.add(inst.copyWith(value, v -> last.getOrDefault(v, v), s -> s));
            last.put(inst.def(), value);
        }
        Operand leftover = last.get(counter.test().def());
        if (leftover == null)
            leftover = compare(fn, rem, counter.predicate(), ivNext, counter.bound());
        rem.add(new Inst.Branch(leftover, tail.label(), done.label()));
        NaturalLoops.mergeEscapes(fn, Set.of(tail.label()), tail, Map.of(), rem, last, done, exit);
        ((Inst.Branch) tail.terminator()).setFalseLabel(done.label());
        done.add(new Inst.Jump(exit.label()));
        fn.blocks().addAll(List.of(peel, fast, main, rem, done));
    }

    private static Operand[] laneTerms(IrFunction fn, BasicBlock fast, BasicBlock main,
                                       NaturalLoops.UnitCounter counter, Term term, Operand start, Operand iv) {
        Operand[] lanes = new Operand[4];
        int d = term.divisor();
        if (d != 0) {
            Operand initial = binary(fn, fast, BinOp.SREM, start, i32(d));
            Local r0 = fn.freshLocal("modResidue", IrType.I32.INSTANCE);
            lanes[0] = r0;
            Operand next = r0;
            for (int lane = 1; lane <= 4; lane++) {
                Operand t = binary(fn, main, BinOp.ADD, r0, i32(lane));
                Operand wrap = compare(fn, main, CmpPred.SGE, t, i32(d));
                Operand reduced = binary(fn, main, BinOp.ADD, r0, i32(lane - d));
                next = select(fn, main, wrap, reduced, t);
                if (lane < 4) lanes[lane] = next;
            }
            main.addPhi(NaturalLoops.merge(r0, initial, fast, next, main));
        } else if (term.value().equals(counter.iv().def())) {
            lanes[0] = iv;
            for (int lane = 1; lane < 4; lane++) lanes[lane] = binary(fn, main, BinOp.ADD, iv, i32(lane));
        } else {
            java.util.Arrays.fill(lanes, term.value());
        }
        return lanes;
    }

    private static Set<Operand> escapedDefinitions(IrFunction fn, BasicBlock tail, Map<Operand, Inst> defs) {
        Set<Operand> needed = new HashSet<>();
        for (BasicBlock block : fn.blocks()) {
            if (block == tail) continue;
            for (Inst inst : block.instructions())
                for (Operand use : inst.uses()) if (defs.containsKey(use)) needed.add(use);
        }
        return needed;
    }

    private static List<Inst> exitComputations(BasicBlock tail, Set<Operand> needed, Set<Operand> known) {
        List<Inst> rebuild = new ArrayList<>();
        var code = tail.instructions();
        for (int index = code.size() - 2; index >= 0; index--) {
            Inst inst = code.get(index);
            if (!(inst instanceof Inst.Phi) && needed.contains(inst.def()) && !known.contains(inst.def())) {
                rebuild.add(0, inst);
                needed.addAll(inst.uses());
            }
        }
        return rebuild;
    }

    private static void addTotals(IrFunction fn, BasicBlock main, BasicBlock rem, BasicBlock tail,
                                  Recurrence rec, Map<Operand, Operand> carried, Map<Operand, Operand> last,
                                  Set<Operand> needed, Map<Operand, Operand> peeled, BasicBlock fast,
                                  Operand x1, Operand x2, Operand x3, Operand x4) {
        if (rec.totals().isEmpty()) return;
        Operand s01 = null, sum = null;
        if (rec.fuseTotal()) {
            s01 = binary(fn, main, BinOp.ADD, x1, x2);
            Operand s23 = binary(fn, main, BinOp.ADD, x3, x4);
            sum = binary(fn, main, BinOp.ADD, s01, s23);
        }
        int m = rec.modulus();
        for (Inst.Phi total : rec.totals()) {
            Local total0 = fn.freshLocal("modTotal", IrType.I32.INSTANCE);
            boolean needsPrior = needed.contains(total.def());
            Operand total3 = null, total4;
            if (rec.fuseTotal()) {
                total4 = unsignedModI32(fn, main, binary(fn, main, BinOp.ADD, total0, sum), m);
                if (needsPrior) {
                    Operand firstThree = binary(fn, rem, BinOp.ADD, s01, x3);
                    total3 = unsignedModI32(fn, rem, binary(fn, rem, BinOp.ADD, total0, firstThree), m);
                }
            } else {
                total3 = reduceSum(fn, main, reduceSum(fn, main, reduceSum(fn, main, total0, x1, m), x2, m), x3, m);
                total4 = reduceSum(fn, main, total3, x4, m);
            }
            main.addPhi(NaturalLoops.merge(total0, peeled.get(total.def()), fast, total4, main));
            carried.put(total.def(), total4);
            if (needsPrior) last.put(total.def(), total3);
            last.put(total.valueFrom(tail.label()), total4);
        }
    }

    private static Operand affine(IrFunction fn, BasicBlock block, int multiplier, Operand x, Operand term) {
        if (multiplier == 0) return term;
        Operand prod = multiplier == 1 ? x : binary(fn, block, BinOp.MUL, i32(multiplier), x);
        return term.equals(i32(0)) ? prod : binary(fn, block, BinOp.ADD, prod, term);
    }

    private static Operand reduceSum(IrFunction fn, BasicBlock block, Operand a, Operand b, int m) {
        Operand sum = binary(fn, block, BinOp.ADD, a, b);
        Operand large = compare(fn, block, CmpPred.SGE, sum, i32(m));
        return select(fn, block, large, binary(fn, block, BinOp.SUB, sum, i32(m)), sum);
    }

    private static Operand unsignedModI32(IrFunction fn, BasicBlock block, Operand value, int m) {
        int p = 32 + (31 - Integer.numberOfLeadingZeros(m));
        long magic = ((1L << p) + m - 1) / m;
        int zeros = Long.numberOfTrailingZeros(magic);
        // Rounding the reciprocal up adds less than one unit at scale 2^p,
        // giving an exact quotient throughout the nonnegative signed i32 range.
        Operand wide = cast(fn, block, IrType.I64.INSTANCE, Inst.CastOp.ZEXT, value);
        Operand prod = binary(fn, block, BinOp.MUL, wide, i64(magic >>> zeros));
        Operand high = binary(fn, block, BinOp.LSHR, prod, i64(p - zeros));
        Operand q = cast(fn, block, IrType.I32.INSTANCE, Inst.CastOp.TRUNC, high);
        return binary(fn, block, BinOp.SUB, value, binary(fn, block, BinOp.MUL, q, i32(m)));
    }

    private static Local cast(IrFunction fn, BasicBlock block, IrType type, Inst.CastOp op, Operand value) {
        Local dest = fn.freshReg(type);
        block.insertBeforeTerminator(new Inst.Cast(dest, op, value));
        return dest;
    }

    private static Local select(IrFunction fn, BasicBlock block, Operand cond, Operand yes, Operand no) {
        Local dest = fn.freshReg(yes.type());
        block.add(new Inst.Select(dest, cond, yes, no));
        return dest;
    }
}
