package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.CfgAnalysis;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.IntConst;
import impl.ir.Operand.Local;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import static impl.ir.Inst.BinOp.*;

final class ValueNumbering {
    // Operands are already replaced by their dominating representatives.
    // Include the element index or GEP source type, not just the result type.
    private record Key(Object opcode, IrType type, Object detail, List<Operand> args) {}
    private record Frame(BasicBlock block, int checkpoint) {}

    private final IrFunction fn;
    private final Map<Key, Local> available = new HashMap<>();
    private final ArrayList<Key> scope = new ArrayList<>();
    private final Map<Local, Operand> replacements = new HashMap<>();
    private final Map<Local, Inst> definitions = new HashMap<>();
    private final Map<Local, String> defBlock = new HashMap<>();
    private final List<Inst> out = new ArrayList<>();
    private String currentBlockLabel;
    private boolean changed;

    ValueNumbering(IrFunction fn) {
        this.fn = fn;
    }

    boolean run() {
        var dom = CfgAnalysis.computeDominators(fn);
        var blocks = fn.blockMap();
        var stack = new ArrayDeque<Frame>();
        stack.push(new Frame(fn.entryBlock(), -1));
        while (!stack.isEmpty()) {
            Frame frame = stack.pop();
            if (frame.checkpoint() >= 0) {
                while (scope.size() > frame.checkpoint()) available.remove(scope.remove(scope.size() - 1));
                continue;
            }
            BasicBlock block = frame.block();
            currentBlockLabel = block.label();
            stack.push(new Frame(block, scope.size()));
            out.clear();
            for (Inst inst : block.instructions()) {
                inst.replaceUses(this::resolve);
                process(inst);
            }
            block.instructions().clear();
            block.instructions().addAll(out);
            for (String child : dom.children(block.label())) stack.push(new Frame(blocks.get(child), -1));
        }
        // Backedge phi operands can refer to instructions visited later.
        if (!replacements.isEmpty()) {
            for (BasicBlock block : fn.blocks())
                for (Inst.Phi phi : block.phis()) phi.replaceUses(this::resolve);
        }
        return changed || !replacements.isEmpty();
    }

    private Operand resolve(Operand op) {
        return op instanceof Local l ? replacements.getOrDefault(l, l) : op;
    }

    private static Key key(Inst inst) {
        Object opcode;
        Object detail = null;
        if (inst instanceof Inst.Binary b) {
            if (!ScalarOptPass.safeBinary(b)) return null;
            opcode = b.op();
        } else if (inst instanceof Inst.ICmp cmp) opcode = cmp.pred();
        else if (inst instanceof Inst.Cast cast) opcode = cast.op();
        else if (inst instanceof Inst.Select) opcode = Inst.Select.class;
        else if (inst instanceof Inst.ExtractValue e) {
            opcode = Inst.ExtractValue.class;
            detail = e.index();
        } else if (inst instanceof Inst.InsertValue i) {
            opcode = Inst.InsertValue.class;
            detail = i.index();
        } else if (inst instanceof Inst.Gep g) {
            opcode = Inst.Gep.class;
            detail = g.baseType();
        } else if (ConstantFolding.isPow(inst)) opcode = Inst.Call.class;
        else return null;
        return new Key(opcode, inst.def().type(), detail, inst.uses());
    }

    private void process(Inst inst) {
        if (inst.def() == null) {
            out.add(inst);
            return;
        }
        Operand replacement = null;
        if (inst instanceof Inst.Binary b) {
            replacement = simplify(b);
            // SPL's !!x can also arrive as two zero tests separated by zext.
            if (replacement == null && b.op() == XOR && Operand.i1(true).equals(b.right())
                    && definitions.get(b.left()) instanceof Inst.ICmp cmp
                    && cmp.pred() == Inst.CmpPred.EQ && cmp.right() instanceof IntConst c && c.value() == 0) {
                inst = new Inst.ICmp(b.def(), Inst.CmpPred.NE, cmp.left(), cmp.right());
                changed = true;
            }
        } else if (inst instanceof Inst.ICmp cmp) {
            canonicalize(cmp);
            if (cmp.left().equals(cmp.right())) {
                boolean value = switch (cmp.pred()) {
                    case EQ, SLE, SGE, ULE, UGE -> true;
                    default -> false;
                };
                replacement = cmp.def().type() instanceof IrType.Vector v
                        ? new Operand.ConstVector(v, java.util.Collections.nCopies(v.lanes(), Operand.i1(value)))
                        : Operand.i1(value);
            } else if (cmp.left() instanceof IntConst a && cmp.right() instanceof IntConst b) {
                replacement = ConstantFolding.compare(cmp.pred(), a, b);
            } else if (cmp.right() instanceof IntConst c) {
                if (c.value() == 0 && (cmp.pred() == Inst.CmpPred.EQ || cmp.pred() == Inst.CmpPred.NE)
                        && definitions.get(cmp.left()) instanceof Inst.Binary rem && rem.op() == SREM
                        && rem.def().type() == IrType.I32.INSTANCE && rem.right() instanceof IntConst divisor
                        && Math.abs(divisor.value()) > 1) {
                    int d = Math.abs(divisor.asI32());
                    if ((d & (d - 1)) == 0) {
                        Local low = fn.freshReg(IrType.I32.INSTANCE);
                        out.add(new Inst.Binary(low, AND, rem.left(), Operand.i32(d - 1)));
                        cmp.setLeft(low);
                        changed = true;
                    }
                }
                replacement = compareLimit(cmp, c);
                Operand test = cmp.left();
                boolean extended = false;
                if (definitions.get(test) instanceof Inst.Cast cast && cast.op() == Inst.CastOp.ZEXT
                        && cast.source().type() instanceof IrType.I1) {
                    test = cast.source();
                    extended = true;
                }
                if (replacement == null && test.type() instanceof IrType.I1 && (c.value() == 0
                        || extended && c.value() == 1)
                        && (cmp.pred() == Inst.CmpPred.EQ || cmp.pred() == Inst.CmpPred.NE)) {
                    if ((cmp.pred() == Inst.CmpPred.EQ) == c.asBool()) {
                        replacement = test;
                    } else {
                        changed = true;
                        process(new Inst.Binary(cmp.def(), XOR, test, Operand.i1(true)));
                        return;
                    }
                }
            }
        } else if (inst instanceof Inst.Cast cast && cast.source() instanceof IntConst c) {
            replacement = ConstantFolding.cast(cast, c);
        } else if (inst instanceof Inst.Select s) {
            while (definitions.get(s.condition()) instanceof Inst.Binary xor && xor.op() == XOR
                    && Operand.i1(true).equals(xor.right())) {
                s = new Inst.Select(s.def(), xor.left(), s.falseValue(), s.trueValue());
                inst = s;
                changed = true;
            }
            if (s.condition() instanceof IntConst c) replacement = c.asBool() ? s.trueValue() : s.falseValue();
            else if (s.trueValue().equals(s.falseValue())) replacement = s.trueValue();
            else if (s.def().type() instanceof IrType.I1) {
                if (Operand.i1(true).equals(s.trueValue()) && Operand.i1(false).equals(s.falseValue()))
                    replacement = s.condition();
                else if (Operand.i1(false).equals(s.trueValue()) && Operand.i1(true).equals(s.falseValue())) {
                    changed = true;
                    process(new Inst.Binary(s.def(), XOR, s.condition(), Operand.i1(true)));
                    return;
                }
            } else if (s.def().type() instanceof IrType.I32
                    && definitions.get(s.falseValue()) instanceof Inst.Phi phi
                    && s.def().equals(phi.valueFrom(currentBlockLabel))
                    && definitions.get(s.trueValue()) instanceof Inst.Binary add && add.op() == ADD
                    && !(definitions.get(s.condition()) instanceof Inst.ICmp cmp
                         && (isRemainder(cmp.left()) || isRemainder(cmp.right())))
                    && (add.left().equals(s.falseValue()) || add.right().equals(s.falseValue()))) {
                // select(ok, acc + x, acc) = acc + select(ok, x, 0).
                Operand acc = s.falseValue();
                Operand term = add.left().equals(acc) ? add.right() : add.left();
                Local masked = fn.freshReg(IrType.I32.INSTANCE);
                out.add(new Inst.Select(masked, s.condition(), term, Operand.i32(0)));
                inst = new Inst.Binary(s.def(), ADD, acc, masked);
                changed = true;
            } else if (s.def().type() instanceof IrType.I32
                    && definitions.get(s.trueValue()) instanceof Inst.Binary a
                    && definitions.get(s.falseValue()) instanceof Inst.Binary b
                    && a.op() == ADD && b.op() == ADD
                    // Keep immediate offsets in address and remainder corrections.
                    && !(a.right() instanceof IntConst && b.right() instanceof IntConst)
                    && (a.left().equals(b.left()) || a.left().equals(b.right())
                            || a.right().equals(b.left()) || a.right().equals(b.right()))) {
                Operand common = a.left().equals(b.left()) || a.left().equals(b.right()) ? a.left() : a.right();
                Local part = fn.freshReg(IrType.I32.INSTANCE);
                out.add(new Inst.Select(part, s.condition(), a.left().equals(common) ? a.right() : a.left(),
                        b.left().equals(common) ? b.right() : b.left()));
                inst = new Inst.Binary(s.def(), ADD, common, part);
                changed = true;
            } else if (s.def().type() instanceof IrType.I32
                    && definitions.get(s.condition()) instanceof Inst.Select both
                    && Operand.i1(false).equals(both.falseValue())
                    && definitions.get(both.condition()) instanceof Inst.ICmp
                    && definitions.get(both.trueValue()) instanceof Inst.ICmp cmp) {
                // All three operands already exist. No new loads or speculative evaluation.
                Local tmp = fn.freshReg(s.def().type());
                Operand x = s.trueValue(), best = s.falseValue();
                Inst.CmpPred pred = cmp.left().equals(x) && cmp.right().equals(best) ? cmp.pred()
                        : cmp.left().equals(best) && cmp.right().equals(x) ? cmp.pred().swapOperands() : null;
                boolean min = pred == Inst.CmpPred.SLT || pred == Inst.CmpPred.SLE;
                if (min || pred == Inst.CmpPred.SGT || pred == Inst.CmpPred.SGE) {
                    // If the guard fails, use the identity of min/max instead of reading best twice.
                    Operand neutral = Operand.i32(min ? Integer.MAX_VALUE : Integer.MIN_VALUE);
                    out.add(new Inst.Select(tmp, both.condition(), x, neutral));
                    Local test = fn.freshReg(IrType.I1.INSTANCE);
                    out.add(new Inst.ICmp(test, pred, tmp, best));
                    inst = new Inst.Select(s.def(), test, tmp, best);
                } else {
                    out.add(new Inst.Select(tmp, both.trueValue(), x, best));
                    inst = new Inst.Select(s.def(), both.condition(), tmp, best);
                }
                changed = true;
            } else if (Operand.i32(1).equals(s.trueValue()) && Operand.i32(0).equals(s.falseValue())) {
                changed = true;
                process(new Inst.Cast(s.def(), Inst.CastOp.ZEXT, s.condition()));
                return;
            }
        } else if (inst instanceof Inst.ExtractValue e) {
            replacement = forward(e);
        } else if (inst instanceof Inst.Gep gep) {
            replacement = foldGep(gep);
        } else if (inst instanceof Inst.Call call && ConstantFolding.isPow(inst)
                && call.args().get(1) instanceof IntConst exponent) {
            Operand base = call.args().get(0);
            int n = exponent.asI32();
            if (base instanceof IntConst c) replacement = ConstantFolding.pow(c.asI32(), n);
            else if (n <= 0) replacement = Operand.i32(n == 0 ? 1 : 0);
            else if (n == 1) replacement = base;
            else if (n <= 8) {
                changed = true;
                expandPower(call.def(), base, n);
                return;
            }
        }
        if (replacement == null) {
            Key key = key(inst);
            if (key != null) {
                replacement = available.putIfAbsent(key, inst.def());
                if (replacement == null) scope.add(key);
            }
        }
        if (replacement != null) replacements.put(inst.def(), replacement);
        else {
            definitions.put(inst.def(), inst);
            defBlock.put(inst.def(), currentBlockLabel);
            out.add(inst);
        }
    }

    private boolean isRemainder(Operand operand) {
        return definitions.get(operand) instanceof Inst.Binary bin && bin.op() == SREM;
    }

    private static IntConst compareLimit(Inst.ICmp cmp, IntConst c) {
        IrType type = cmp.left().type();
        if (!(type instanceof IrType.I32 || type instanceof IrType.I64)) return null;
        long min = type instanceof IrType.I32 ? Integer.MIN_VALUE : Long.MIN_VALUE;
        long max = type instanceof IrType.I32 ? Integer.MAX_VALUE : Long.MAX_VALUE;
        return switch (cmp.pred()) {
            case SLT -> c.value() == min ? Operand.i1(false) : null;
            case SGE -> c.value() == min ? Operand.i1(true) : null;
            case SGT -> c.value() == max ? Operand.i1(false) : null;
            case SLE -> c.value() == max ? Operand.i1(true) : null;
            case ULT -> c.value() == 0 ? Operand.i1(false) : null;
            case UGE -> c.value() == 0 ? Operand.i1(true) : null;
            default -> null;
        };
    }

    private Operand foldGep(Inst.Gep gep) {
        if (gep.indices().size() != 1 || !(gep.indices().get(0) instanceof IntConst index)) return null;
        if (index.value() == 0) return gep.basePtr();
        while (definitions.get(gep.basePtr()) instanceof Inst.Gep prev
                && prev.baseType().equals(gep.baseType()) && prev.indices().size() == 1
                && prev.indices().get(0) instanceof IntConst inner && inner.type().equals(index.type())) {
            IntConst sum = ConstantFolding.binary(ADD, inner, index);
            // GEP sign-extends each index to the pointer index width before scaling.
            // A wrapped narrow sum could change the address on a wider target.
            if (index.type() instanceof IrType.I32 && (long) inner.asI32() + index.asI32() != sum.value()
                    || index.type() instanceof IrType.I1 && index.asBool() && inner.asBool()) break;
            gep.setBasePtr(prev.basePtr());
            gep.indices().set(0, sum);
            changed = true;
            if (sum.value() == 0) return gep.basePtr();
            index = sum;
        }
        return null;
    }

    private void expandPower(Local dest, Operand base, int n) {
        Operand factor = base;
        if (n > 2) {
            Local temp = fn.freshReg(dest.type());
            expandPower(temp, base, n % 2 == 0 ? n / 2 : n - 1);
            factor = resolve(temp);
        }
        process(new Inst.Binary(dest, MUL, factor, n % 2 == 0 ? factor : base));
    }

    private Operand forward(Inst.ExtractValue e) {
        Operand agg = e.aggregate();
        while (definitions.get(agg) instanceof Inst.InsertValue insert) {
            if (insert.index() == e.index()) return insert.element();
            agg = insert.aggregate();
        }
        if (agg instanceof Operand.ZeroInit) return Operand.defaultZero(e.def().type());
        if (!agg.equals(e.aggregate())) {
            changed = true;
            Operand inner = agg;
            e.replaceUses(ignored -> inner);
        }
        return null;
    }

    private static boolean swap(Operand x, Operand y) {
        if (x instanceof IntConst) return !(y instanceof IntConst);
        return x instanceof Local a && y instanceof Local b && a.name().compareTo(b.name()) > 0;
    }

    private static void canonicalize(Inst.ICmp cmp) {
        if (swap(cmp.left(), cmp.right())) {
            Operand left = cmp.left();
            cmp.setLeft(cmp.right());
            cmp.setRight(left);
            cmp.setPred(cmp.pred().swapOperands());
        }
    }

    private Operand simplify(Inst.Binary b) {
        Operand x = b.left(), y = b.right();
        if (x instanceof IntConst a && y instanceof IntConst c)
            return ConstantFolding.binary(b.op(), a, c);
        if (b.op().isCommutative() && swap(x, y)) {
            b.setLeft(y);
            b.setRight(x);
            x = b.left();
            y = b.right();
        }
        IrType type = b.def().type();
        Inst px = definitions.get(x), py = definitions.get(y);
        switch (b.op()) {
            case ADD -> {
                // Group two independent loads before adding them to the reduction.
                if (type == IrType.I32.INSTANCE && (px instanceof Inst.Load || py instanceof Inst.Load)) {
                    Operand partial = px instanceof Inst.Load ? y : x;
                    if (definitions.get(partial) instanceof Inst.Binary sum && sum.op() == ADD) {
                        Operand acc = definitions.get(sum.left()) instanceof Inst.Phi ? sum.left() : sum.right();
                        Operand term = sum.left().equals(acc) ? sum.right() : sum.left();
                        if (definitions.get(acc) instanceof Inst.Phi phi && b.def().equals(phi.valueFrom(currentBlockLabel))
                                && definitions.get(term) instanceof Inst.Load) {
                            Local pair = fn.freshReg(type);
                            out.add(new Inst.Binary(pair, ADD, term, px instanceof Inst.Load ? x : y));
                            b.setLeft(acc);
                            b.setRight(pair);
                            changed = true;
                            return null;
                        }
                    }
                }
                if (px instanceof Inst.Binary prev && prev.op() == SUB && prev.right().equals(y))
                    return prev.left();
                if (py instanceof Inst.Binary prev && prev.op() == SUB && prev.right().equals(x))
                    return prev.left();
                if (py instanceof Inst.Binary neg && neg.op() == SUB && isZero(neg.left())) {
                    b.setOp(SUB);
                    b.setRight(neg.right());
                    changed = true;
                    return simplify(b);
                }
                if (px instanceof Inst.Binary neg && neg.op() == SUB && isZero(neg.left())) {
                    b.setOp(SUB);
                    b.setLeft(y);
                    b.setRight(neg.right());
                    changed = true;
                    return simplify(b);
                }
            }
            case SUB -> {
                if (x.equals(y)) return Operand.defaultZero(type);
                if (px instanceof Inst.Binary prev && prev.op() == ADD) {
                    if (prev.right().equals(y)) return prev.left();
                    if (prev.left().equals(y)) return prev.right();
                }
                if (py instanceof Inst.Binary neg && neg.op() == SUB && isZero(neg.left())) {
                    if (isZero(x)) return neg.right();
                    b.setOp(ADD);
                    b.setRight(neg.right());
                    changed = true;
                    return simplify(b);
                }
            }
            case AND, OR -> {
                if (x.equals(y)) return x;
            }
            case XOR -> {
                if (x.equals(y)) return Operand.defaultZero(type);
            }
            default -> {}
        }
        if (!(y instanceof IntConst c)) return null;
        long v = c.value();
        switch (b.op()) {
            case ADD, SUB -> {
                if (v == 0) return x;
                if (definitions.get(x) instanceof Inst.Binary prev && (prev.op() == ADD || prev.op() == SUB)
                        && prev.right() instanceof IntConst k) {
                    IntConst offset = prev.op() == ADD ? k : new IntConst(-k.value(), type);
                    IntConst folded = ConstantFolding.binary(b.op(), offset, c);
                    if (folded.value() == 0) return prev.left();
                    b.setOp(ADD);
                    b.setLeft(prev.left());
                    b.setRight(folded);
                    changed = true;
                }
            }
            case MUL -> {
                if (v == 0) return c;
                if (v == 1) return x;
                if (v == -1) {
                    negate(b);
                    return simplify(b);
                }
                if (px instanceof Inst.Binary prev) {
                    IntConst scale = multiplyScale(prev);
                    if (scale != null) {
                        b.setLeft(prev.left());
                        b.setRight(ConstantFolding.binary(MUL, scale, c));
                        changed = true;
                        return simplify(b);
                    }
                    if (currentBlockLabel.equals(defBlock.get(x))
                            && (prev.op() == ADD || prev.op() == SUB) && prev.right() instanceof IntConst offset
                            && currentBlockLabel.equals(defBlock.get(prev.left()))
                            && definitions.get(prev.left()) instanceof Inst.Binary inner) {
                        scale = multiplyScale(inner);
                        if (scale != null) return distributeMultiply(b, prev, inner, scale, offset, c);
                    }
                }
                if (v > 0 && (v & (v - 1)) == 0) {
                    b.setOp(SHL);
                    b.setRight(new IntConst(Long.numberOfTrailingZeros(v), type));
                    changed = true;
                }
            }
            case AND -> {
                if (v == 0) return c;
                if (isAllOnes(c)) return x;
            }
            case OR -> {
                if (v == 0) return x;
                if (isAllOnes(c)) return c;
            }
            case XOR -> {
                if (v == 0) return x;
                if (type instanceof IrType.I1 && c.asBool() && definitions.get(x) instanceof Inst.Binary prev
                        && prev.op() == XOR && c.equals(prev.right())) return prev.left();
            }
            case SHL, LSHR, ASHR -> {
                if (v == 0) return x;
            }
            case SDIV, SREM -> {
                if (type instanceof IrType.I1) return null;
                if (v == 1 || v == -1) {
                    if (b.op() == SREM) return Operand.defaultZero(type);
                    if (v == 1) return x;
                    negate(b);
                }
            }
            default -> {}
        }
        return null;
    }

    private static boolean isZero(Operand operand) {
        return operand instanceof IntConst c && c.value() == 0;
    }

    private static boolean isAllOnes(IntConst c) {
        return c.value() == (c.type() instanceof IrType.I1 ? 1 : -1);
    }

    private static IntConst multiplyScale(Inst.Binary binary) {
        if (!(binary.right() instanceof IntConst c)) return null;
        if (binary.op() == MUL) return c;
        if (binary.op() == SHL && c.value() >= 0 && c.value() < ConstantFolding.width(c.type()))
            return new IntConst(1L << c.value(), c.type());
        return null;
    }

    private Operand distributeMultiply(Inst.Binary b, Inst.Binary prev, Inst.Binary inner,
                                       IntConst scale, IntConst offset, IntConst c) {
        IrType type = b.def().type();
        IntConst newScale = ConstantFolding.binary(MUL, scale, c);
        IntConst signedOffset = prev.op() == ADD ? offset : new IntConst(-offset.value(), type);
        IntConst newOffset = ConstantFolding.binary(MUL, signedOffset, c);
        Local scaled = fn.freshReg(type);
        process(new Inst.Binary(scaled, MUL, inner.left(), newScale));
        Operand base = resolve(scaled);
        if (newOffset.value() == 0) return base;
        b.setOp(ADD);
        b.setLeft(base);
        b.setRight(newOffset);
        changed = true;
        return simplify(b);
    }

    private void negate(Inst.Binary b) {
        b.setOp(SUB);
        b.setRight(b.left());
        b.setLeft(Operand.defaultZero(b.def().type()));
        changed = true;
    }
}
