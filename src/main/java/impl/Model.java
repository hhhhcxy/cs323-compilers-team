package impl;

import impl.ir.IrType;
import impl.ir.Operand;
import java.util.List;

interface Type {
    IrType toIr();

    default String llvm() {
        return toIr().llvm();
    }

    enum Int implements Type {
        INSTANCE;
        @Override public IrType toIr() { return IrType.I32.INSTANCE; }
    }

    record Array(int length, Type element) implements Type {
        @Override public IrType toIr() {
            return new IrType.Array(length, element.toIr());
        }
    }

    record Struct(String name) implements Type {
        @Override public IrType toIr() {
            return new IrType.Struct(name);
        }
    }
}

record Address(Type type, Operand pointer) {}

record Value(Type type, Operand operand) {}

record Signature(Type result, List<Type> parameters) {
    Signature {
        parameters = List.copyOf(parameters);
    }
}
