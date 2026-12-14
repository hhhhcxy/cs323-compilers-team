package impl.opt.mem;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.Operand;
import java.util.HashMap;
import java.util.Map;

// 只记录已删除的 SSA 定义。回边上的 Phi 和跨块使用在整轮结束后统一改写。
final class Replacements {
    private final Map<Operand, Operand> values = new HashMap<>();

    void put(Operand.Local def, Operand value) {
        values.put(def, resolve(value));
    }

    Operand resolve(Operand value) {
        Operand result = value;
        while (values.containsKey(result)) result = values.get(result);
        if (result != value) values.put(value, result);
        return result;
    }

    void apply(IrFunction fn) {
        if (values.isEmpty()) return;
        for (BasicBlock block : fn.blocks()) {
            for (Inst inst : block.instructions()) inst.replaceUses(this::resolve);
        }
    }
}
