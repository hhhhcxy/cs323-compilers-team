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
    private final List<Inst> out = new ArrayList<>();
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
            if (cmp.left() instanceof IntConst a && cmp.right() instanceof IntConst b) {
                replacement = ConstantFolding.compare(cmp.pred(), a, b);
            } else if (cmp.right() instanceof IntConst c && c.value() == 0) {
                Operand test = cmp.left();
                if (definitions.get(test) instanceof Inst.Cast cast && cast.op() == Inst.CastOp.ZEXT)
                    test = cast.source();
                if (test.type() instanceof IrType.I1 && cmp.pred() == Inst.CmpPred.NE) replacement = test;
                if (test.type() instanceof IrType.I1 && cmp.pred() == Inst.CmpPred.EQ) {
                    changed = true;
                    process(new Inst.Binary(cmp.def(), XOR, test, Operand.i1(true)));
                    return;
                }
            }
        } else if (inst instanceof Inst.Cast cast && cast.source() instanceof IntConst c) {
            replacement = ConstantFolding.cast(cast, c);
        } else if (inst instanceof Inst.Select s) {
            if (s.condition() instanceof IntConst c) replacement = c.asBool() ? s.trueValue() : s.falseValue();
            else if (s.trueValue().equals(s.falseValue())) replacement = s.trueValue();
        } else if (inst instanceof Inst.ExtractValue e) {
            replacement = forward(e);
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
            out.add(inst);
        }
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
        if (b.op() == SUB && x.equals(y)) return Operand.defaultZero(type);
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
                if (v == -1) negate(b);
                else if (v > 0 && (v & (v - 1)) == 0) {
                    b.setOp(SHL);
                    b.setRight(new IntConst(Long.numberOfTrailingZeros(v), type));
                    changed = true;
                }
            }
            case XOR -> {
                if (type instanceof IrType.I1 && c.asBool() && definitions.get(x) instanceof Inst.Binary prev
                        && prev.op() == XOR && c.equals(prev.right())) return prev.left();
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

    private void negate(Inst.Binary b) {
        b.setOp(SUB);
        b.setRight(b.left());
        b.setLeft(Operand.defaultZero(b.def().type()));
        changed = true;
    }
}
