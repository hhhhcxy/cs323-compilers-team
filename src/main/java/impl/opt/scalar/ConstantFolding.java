package impl.opt.scalar;

import impl.ir.Inst;
import impl.ir.IrType;
import impl.ir.Operand;
import impl.ir.Operand.IntConst;

final class ConstantFolding {
    private ConstantFolding() {}

    static int width(IrType type) {
        return type instanceof IrType.I1 ? 1 : type instanceof IrType.I32 ? 32 : 64;
    }

    private static long signed(IntConst c) {
        return c.type() instanceof IrType.I1 ? -c.value() : c.value();
    }

    private static long unsigned(IntConst c) {
        return c.type() instanceof IrType.I32 ? Integer.toUnsignedLong(c.asI32()) : c.value();
    }

    // null means that the instruction must stay in the IR.
    static IntConst binary(Inst.BinOp op, IntConst a, IntConst b) {
        int bits = width(a.type());
        long x = signed(a), y = signed(b);
        if (op.mayTrap() && (y == 0 || (y == -1 && x == -(1L << (bits - 1))))) return null;
        if ((op == Inst.BinOp.SHL || op == Inst.BinOp.LSHR || op == Inst.BinOp.ASHR)
                && (y < 0 || y >= bits)) return null;

        if (bits < 64) {
            int lhs = (int) x, rhs = (int) y;
            // IntConst also masks the result to the low bit for i1.
            return new IntConst(switch (op) {
                case ADD -> lhs + rhs;
                case SUB -> lhs - rhs;
                case MUL -> lhs * rhs;
                case SDIV -> lhs / rhs;
                case SREM -> lhs % rhs;
                case AND -> lhs & rhs;
                case OR -> lhs | rhs;
                case XOR -> lhs ^ rhs;
                case SHL -> lhs << rhs;
                case LSHR -> a.asI32() >>> rhs;
                case ASHR -> lhs >> rhs;
            }, a.type());
        }
        return Operand.i64(switch (op) {
            case ADD -> x + y;
            case SUB -> x - y;
            case MUL -> x * y;
            case SDIV -> x / y;
            case SREM -> x % y;
            case AND -> x & y;
            case OR -> x | y;
            case XOR -> x ^ y;
            case SHL -> x << y;
            case LSHR -> x >>> y;
            case ASHR -> x >> y;
        });
    }

    static IntConst compare(Inst.CmpPred pred, IntConst a, IntConst b) {
        int s = Long.compare(signed(a), signed(b));
        int u = Long.compareUnsigned(unsigned(a), unsigned(b));
        return Operand.i1(switch (pred) {
            case EQ -> s == 0;
            case NE -> s != 0;
            case SLT -> s < 0;
            case SLE -> s <= 0;
            case SGT -> s > 0;
            case SGE -> s >= 0;
            case ULT -> u < 0;
            case ULE -> u <= 0;
            case UGT -> u > 0;
            case UGE -> u >= 0;
        });
    }

    static IntConst cast(Inst.Cast c, IntConst value) {
        return new IntConst(c.op() == Inst.CastOp.SEXT ? signed(value) : unsigned(value), c.def().type());
    }

    static boolean isPow(Inst inst) {
        return inst instanceof Inst.Call call && call.callee().equals("@__spl_pow")
                && call.returnType() instanceof IrType.I32 && call.args().size() == 2
                && call.args().get(0).type() instanceof IrType.I32
                && call.args().get(1).type() instanceof IrType.I32;
    }

    static IntConst pow(int base, int exponent) {
        if (exponent < 0) return Operand.i32(0);
        int result = 1;
        while (exponent != 0) {
            if ((exponent & 1) != 0) result *= base;
            base *= base;
            exponent >>>= 1;
        }
        return Operand.i32(result);
    }
}
