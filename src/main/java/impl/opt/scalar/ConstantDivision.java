package impl.opt.scalar;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrType;
import impl.ir.IrType.I32;
import impl.ir.Operand;
import impl.ir.Operand.Local;

import java.util.ArrayList;
import java.util.List;

import static impl.ir.Inst.BinOp.*;
import static impl.ir.Operand.i32;

final class ConstantDivision {
    private final IrFunction fn;
    private final List<Inst> out = new ArrayList<>();

    ConstantDivision(IrFunction fn) {
        this.fn = fn;
    }

    boolean lower() {
        boolean changed = false;
        for (BasicBlock block : fn.blocks()) {
            List<Inst> instructions = block.instructions();
            out.clear();
            for (int i = 0; i < instructions.size(); i++) {
                Inst inst = instructions.get(i);
                if (inst instanceof Inst.Binary b && b.op().mayTrap() && b.def().type() == I32.INSTANCE
                        && b.right() instanceof Operand.IntConst c && Math.abs(c.value()) >= 2) {
                    if (out.isEmpty()) out.addAll(instructions.subList(0, i));
                    emit(b, c.asI32());
                    changed = true;
                } else if (!out.isEmpty()) {
                    out.add(inst);
                }
            }
            if (!out.isEmpty()) {
                instructions.clear();
                instructions.addAll(out);
            }
        }
        return changed;
    }

    private Local binary(Inst.BinOp op, Operand x, Operand y) {
        Local dest = fn.freshReg(x.type());
        out.add(new Inst.Binary(dest, op, x, y));
        return dest;
    }

    private void emit(Inst.Binary b, int d) {
        Operand x = b.left();
        boolean rem = b.op() == SREM;
        if (d == Integer.MIN_VALUE) {
            Local eq = fn.freshReg(IrType.I1.INSTANCE);
            out.add(new Inst.ICmp(eq, Inst.CmpPred.EQ, x, i32(d)));
            if (rem) out.add(new Inst.Select(b.def(), eq, i32(0), x));
            else out.add(new Inst.Cast(b.def(), Inst.CastOp.ZEXT, eq));
            return;
        }

        long ad = Math.abs((long) d);
        int k = 63 - Long.numberOfLeadingZeros(ad);
        boolean power = ad == (1L << k);
        Local q = !rem && d > 0 ? b.def() : fn.freshReg(I32.INSTANCE);
        if (power) {
            Local sign = binary(ASHR, x, i32(31));
            Local bias = binary(LSHR, sign, i32(32 - k));
            Local biased = binary(ADD, x, bias);
            out.add(new Inst.Binary(q, ASHR, biased, i32(k)));
        } else {
            // Hacker's Delight signed reciprocal, using a full positive multiplier.
            // p = 32 + floor(log2(ad)) gives 2^31 <= M = ceil(2^p/ad) < 2^32.
            // 0 < (M*ad - 2^p)*|x| < 2^p for x != 0, so rounding never
            // crosses the next multiple. Negative inputs need +1 after ASHR,
            // including exact multiples. The signed product fits in i64.
            int p = 32 + k;
            long m = ((1L << p) + ad - 1) / ad;
            Local wide = fn.freshReg(IrType.I64.INSTANCE);
            out.add(new Inst.Cast(wide, Inst.CastOp.SEXT, x));
            Local product = binary(MUL, wide, Operand.i64(m));
            Local high = binary(ASHR, product, Operand.i64(p));
            Local q0 = fn.freshReg(I32.INSTANCE);
            out.add(new Inst.Cast(q0, Inst.CastOp.TRUNC, high));
            Local sign = binary(LSHR, x, i32(31));
            out.add(new Inst.Binary(q, ADD, q0, sign));
        }
        if (rem) {
            Local multiple = power ? binary(SHL, q, i32(k)) : binary(MUL, q, i32((int) ad));
            out.add(new Inst.Binary(b.def(), SUB, x, multiple));
        } else if (d < 0) {
            out.add(new Inst.Binary(b.def(), SUB, i32(0), q));
        }
    }
}
