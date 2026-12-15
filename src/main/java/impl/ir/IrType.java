package impl.ir;

public sealed interface IrType permits IrType.I1, IrType.I32, IrType.I64, IrType.Ptr,
        IrType.VoidType, IrType.Array, IrType.Struct, IrType.Vector {

    String llvm();

    default boolean isInteger() {
        return this instanceof I1 || this instanceof I32 || this instanceof I64;
    }

    default boolean isAggregate() {
        return this instanceof Array || this instanceof Struct;
    }

    enum I1 implements IrType {
        INSTANCE;
        @Override public String llvm() { return "i1"; }
        @Override public String toString() { return llvm(); }
    }

    enum I32 implements IrType {
        INSTANCE;
        @Override public String llvm() { return "i32"; }
        @Override public String toString() { return llvm(); }
    }

    enum I64 implements IrType {
        INSTANCE;
        @Override public String llvm() { return "i64"; }
        @Override public String toString() { return llvm(); }
    }

    enum Ptr implements IrType {
        INSTANCE;
        @Override public String llvm() { return "ptr"; }
        @Override public String toString() { return llvm(); }
    }

    enum VoidType implements IrType {
        INSTANCE;
        @Override public String llvm() { return "void"; }
        @Override public String toString() { return llvm(); }
    }

    record Array(int length, IrType element) implements IrType {
        @Override public String llvm() {
            return "[" + length + " x " + element.llvm() + "]";
        }
        @Override public String toString() { return llvm(); }
    }

    record Struct(String name) implements IrType {
        @Override public String llvm() {
            return "%struct." + name;
        }
        @Override public String toString() { return llvm(); }
    }

    record Vector(int lanes, IrType element) implements IrType {
        public Vector {
            if (lanes <= 0) throw new IllegalArgumentException("Vector lanes must be positive: " + lanes);
            if (!(element instanceof I1 || element instanceof I32 || element instanceof I64)) {
                throw new IllegalArgumentException("Unsupported vector element type: " + element);
            }
        }
        @Override public String llvm() {
            return "<" + lanes + " x " + element.llvm() + ">";
        }
        @Override public String toString() { return llvm(); }
    }
}
