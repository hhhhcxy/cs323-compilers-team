package impl;

import java.util.List;

interface Type {
    String llvm();

    enum Int implements Type {
        INSTANCE;
        public String llvm() { return "i32"; }
    }
    record Array(int length, Type element) implements Type {
        public String llvm() { return "[" + length + " x " + element.llvm() + "]"; }
    }
    record Struct(String name) implements Type {
        public String llvm() { return "%struct." + name; }
    }
}

record Address(Type type, String operand) {}
record Value(Type type, String operand) {
    String typed() { return type.llvm() + " " + operand; }
}
record Signature(Type result, List<Type> parameters) {
    Signature { parameters = List.copyOf(parameters); }
}
