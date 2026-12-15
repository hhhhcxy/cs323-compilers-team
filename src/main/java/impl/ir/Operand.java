package impl.ir;

import java.util.Objects;

public sealed interface Operand permits Operand.Local, Operand.Global, Operand.IntConst,
        Operand.ZeroInit, Operand.Undef, Operand.ConstVector {

    IrType type();
    String llvm();

    default String typed() {
        return type().llvm() + " " + llvm();
    }

    static IntConst i1(boolean value) {
        return new IntConst(value ? 1L : 0L, IrType.I1.INSTANCE);
    }

    static IntConst i32(int value) {
        return new IntConst(value, IrType.I32.INSTANCE);
    }

    static IntConst i64(long value) {
        return new IntConst(value, IrType.I64.INSTANCE);
    }

    static Operand defaultZero(IrType type) {
        if (type instanceof IrType.I1) return i1(false);
        if (type instanceof IrType.I32) return i32(0);
        if (type instanceof IrType.I64) return i64(0L);
        return new ZeroInit(type);
    }

    record Local(String name, IrType type) implements Operand {
        public Local {
            Objects.requireNonNull(name, "name");
            Objects.requireNonNull(type, "type");
            if (!name.startsWith("%")) {
                throw new IllegalArgumentException("Local SSA name must start with '%': " + name);
            }
        }
        @Override public String llvm() { return name; }
        @Override public String toString() { return typed(); }
    }

    record Global(String name, IrType valueType) implements Operand {
        public Global {
            Objects.requireNonNull(name, "name");
            Objects.requireNonNull(valueType, "valueType");
            if (!name.startsWith("@")) {
                throw new IllegalArgumentException("Global symbol must start with '@': " + name);
            }
        }
        @Override public IrType type() { return IrType.Ptr.INSTANCE; }
        @Override public String llvm() { return name; }
        @Override public String toString() { return typed(); }
    }

    record IntConst(long value, IrType type) implements Operand {
        public IntConst {
            Objects.requireNonNull(type, "type");
            if (!type.isInteger()) {
                throw new IllegalArgumentException("IntConst requires integer type, got " + type);
            }
            if (type instanceof IrType.I1) {
                value = (value & 1L);
            } else if (type instanceof IrType.I32) {
                value = (int) value;
            }
        }
        public int asI32() { return (int) value; }
        public boolean asBool() { return value != 0L; }

        @Override
        public String llvm() {
            if (type instanceof IrType.I1) return value != 0L ? "true" : "false";
            if (type instanceof IrType.I32) return Integer.toString((int) value);
            return Long.toString(value);
        }
        @Override public String toString() { return typed(); }
    }

    record ZeroInit(IrType type) implements Operand {
        public ZeroInit { Objects.requireNonNull(type, "type"); }
        @Override public String llvm() { return "zeroinitializer"; }
        @Override public String toString() { return typed(); }
    }

    record Undef(IrType type) implements Operand {
        public Undef { Objects.requireNonNull(type, "type"); }
        @Override public String llvm() { return "undef"; }
        @Override public String toString() { return typed(); }
    }

    record ConstVector(IrType.Vector type, java.util.List<IntConst> elements) implements Operand {
        public ConstVector {
            Objects.requireNonNull(type, "type");
            Objects.requireNonNull(elements, "elements");
            elements = java.util.List.copyOf(elements);
            if (elements.size() != type.lanes()) {
                throw new IllegalArgumentException("ConstVector lane mismatch: " + elements.size() + " vs " + type.lanes());
            }
            for (IntConst el : elements) {
                if (!el.type().equals(type.element())) {
                    throw new IllegalArgumentException("ConstVector element type mismatch: " + el.type() + " vs " + type.element());
                }
            }
        }
        @Override public String llvm() {
            java.util.StringJoiner sj = new java.util.StringJoiner(", ", "<", ">");
            for (IntConst el : elements) sj.add(el.typed());
            return sj.toString();
        }
        @Override public String toString() { return typed(); }
    }
}
