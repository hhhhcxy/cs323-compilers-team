package impl.ir;

import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.StringJoiner;

public final class IrFunction {
    private final String name;
    private final IrType returnType;
    private final List<Operand.Local> parameters;
    private final List<BasicBlock> blocks = new ArrayList<>();
    private int serial;

    public IrFunction(String name, IrType returnType, List<Operand.Local> parameters) {
        if (!Objects.requireNonNull(name).startsWith("@")) {
            throw new IllegalArgumentException("Function symbol must start with '@': " + name);
        }
        this.name = name;
        this.returnType = Objects.requireNonNull(returnType);
        this.parameters = new ArrayList<>(Objects.requireNonNull(parameters));
        this.serial = parameters.size() + 1;
    }

    public String name() { return name; }
    public IrType returnType() { return returnType; }
    public List<Operand.Local> parameters() { return parameters; }
    public List<BasicBlock> blocks() { return blocks; }

    public BasicBlock entryBlock() {
        if (blocks.isEmpty()) throw new IllegalStateException("Function " + name + " has no entry block");
        return blocks.get(0);
    }

    public Map<String, BasicBlock> blockMap() {
        Map<String, BasicBlock> map = new LinkedHashMap<>(blocks.size() * 2);
        for (BasicBlock bb : blocks) {
            map.put(bb.label(), bb);
        }
        return map;
    }

    public Operand.Local freshLocal(String prefix, IrType type) {
        return new Operand.Local("%" + prefix + "." + (serial++), type);
    }

    public Operand.Local freshReg(IrType type) {
        return freshLocal("v", type);
    }

    public Operand.Local freshSlot() {
        return freshLocal("slot", IrType.Ptr.INSTANCE);
    }

    public String freshLabel(String prefix) {
        return prefix + "." + (serial++);
    }

    public String freshLabel() {
        return freshLabel("bb");
    }

    public void syncSerialFloor() {
        for (BasicBlock bb : blocks) {
            bumpFromName(bb.label());
            for (Inst inst : bb.instructions()) {
                if (inst.def() != null) bumpFromName(inst.def().name());
            }
        }
    }

    private void bumpFromName(String s) {
        int dot = s.lastIndexOf('.');
        if (dot >= 0 && dot + 1 < s.length()) {
            try {
                int val = Integer.parseInt(s.substring(dot + 1));
                if (val >= serial) serial = val + 1;
            } catch (NumberFormatException ignored) {
            }
        }
    }

    public String render() {
        StringBuilder sb = new StringBuilder();
        StringJoiner params = new StringJoiner(", ");
        for (Operand.Local p : parameters) {
            params.add(p.typed());
        }
        sb.append("define ");
        if (!name.equals("@main0")) sb.append("internal ");
        sb.append(returnType.llvm()).append(' ').append(name)
          .append('(').append(params).append(')');
        // Use AVX2 only in functions that actually contain SIMD instructions.
        boolean vector = blocks.stream().flatMap(bb -> bb.instructions().stream())
                .anyMatch(inst -> inst.def() != null && inst.def().type() instanceof IrType.Vector);
        if (vector) sb.append(" \"target-features\"=\"+avx2\"");
        sb.append(" {\n");
        for (BasicBlock bb : blocks) {
            sb.append(bb.label()).append(":\n");
            for (Inst inst : bb.instructions()) {
                sb.append("  ").append(inst.render()).append('\n');
            }
        }
        sb.append("}\n");
        return sb.toString();
    }
}
