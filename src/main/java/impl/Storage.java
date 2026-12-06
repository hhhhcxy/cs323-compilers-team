package impl;

import generated.Splc;
import java.util.ArrayDeque;
import java.util.Deque;
import java.util.HashMap;
import java.util.Map;
import java.util.StringJoiner;

final class Storage {
    private record Field(int index, Type type) {}

    private final Generation g;
    private final Deque<Map<String, Address>> scopes = new ArrayDeque<>();
    private final Map<String, Map<String, Field>> layouts = new HashMap<>();

    Storage(Generation g) {
        this.g = g;
        enter(); // The bottom scope holds global variables.
    }

    void enter() { scopes.push(new HashMap<>()); }
    void leave() { scopes.pop(); }

    void bind(String name, Address location) {
        scopes.element().put(name, location);
    }

    private Address lookup(String name) {
        for (var scope : scopes) {
            Address address = scope.get(name);
            if (address != null) return address;
        }
        throw new IllegalStateException("Unknown variable: " + name);
    }

    void global(Splc.GlobalDefContext ctx) {
        if (ctx.structDef() != null) {
            defineStruct(ctx.structDef());
            return;
        }
        var declaration = ctx.globalVarDef().variableDecl();
        String name = declaration.Identifier().getText();
        Type type = declaredType(declaration);
        // Keep source globals distinct from linker/runtime names.
        Address global = new Address(type, "@global." + name);
        g.ir.moduleLine(global.operand() + " = global " + type.llvm() + " zeroinitializer");
        bind(name, global);
    }

    private void defineStruct(Splc.StructDefContext ctx) {
        String name = ctx.Identifier().getText();
        Map<String, Field> fields = new HashMap<>();
        StringJoiner llvmFields = new StringJoiner(", ");
        for (var member : ctx.fieldDef()) {
            var declaration = member.variableDecl();
            Type fieldType = declaredType(declaration);
            fields.put(declaration.Identifier().getText(), new Field(fields.size(), fieldType));
            llvmFields.add(fieldType.llvm());
        }
        layouts.put(name, fields);
        g.ir.moduleLine(new Type.Struct(name).llvm() + " = type { " + llvmFields + " }");
    }

    Type type(Splc.TypeContext ctx) {
        if (ctx.INT() != null) return Type.Int.INSTANCE;
        return new Type.Struct(ctx.Identifier().getText());
    }

    Type declaredType(Splc.VariableDeclContext ctx) {
        Type result = type(ctx.type());
        var dimensions = ctx.arrayDimension();
        // int a[2][3] is two rows, each containing three integers.
        for (int i = dimensions.size() - 1; i >= 0; --i) {
            int length = Integer.parseInt(dimensions.get(i).Number().getText());
            result = new Type.Array(length, result);
        }
        return result;
    }

    void local(Splc.LocalVarDefContext ctx) {
        var declaration = ctx.variableDecl();
        Address slot = g.ir.allocate(declaredType(declaration));
        bind(declaration.Identifier().getText(), slot);
        if (ctx.expression() != null) {
            store(slot, g.expressions.emitValue(ctx.expression()));
        }
    }

    void bindParameter(String name, Type type, String incomingOperand) {
        if (type instanceof Type.Array) {
            bind(name, new Address(type, incomingOperand));
        } else {
            Address slot = g.ir.allocate(type);
            bind(name, slot);
            store(slot, new Value(type, incomingOperand));
        }
    }

    Address emitAddress(Splc.ExpressionContext ctx) {
        if (ctx instanceof Splc.NameExprContext name) return lookup(name.Identifier().getText());
        if (ctx instanceof Splc.ParenExprContext paren) return emitAddress(paren.expression());

        if (ctx instanceof Splc.IndexExprContext index) {
            Address base = emitAddress(index.expression(0));
            Type.Array array = (Type.Array) base.type();
            Value subscript = g.expressions.emitValue(index.expression(1));
            return component(base, array.element(), subscript.operand());
        }
        if (ctx instanceof Splc.MemberExprContext member) {
            Address base = emitAddress(member.expression());
            Type.Struct struct = (Type.Struct) base.type();
            Field field = layouts.get(struct.name()).get(member.Identifier().getText());
            return component(base, field.type(), Integer.toString(field.index()));
        }

        // A struct returned by a call (or produced by assignment) has a value
        // but no source variable. Materialize it once for a following selection.
        Value aggregate = g.expressions.emitValue(ctx);
        if (!(aggregate.type() instanceof Type.Struct)) {
            throw new IllegalStateException("Expected a struct temporary: " + ctx.getText());
        }
        Address temporary = g.ir.allocate(aggregate.type());
        store(temporary, aggregate);
        return temporary;
    }

    private Address component(Address base, Type selectedType, String index) {
        String operation = "getelementptr " + base.type().llvm() + ", ptr " + base.operand()
                + ", i32 0, i32 " + index;
        return new Address(selectedType, g.ir.result(operation));
    }

    Value load(Address address) {
        String operation = "load " + address.type().llvm() + ", ptr " + address.operand();
        return new Value(address.type(), g.ir.result(operation));
    }

    void store(Address address, Value value) {
        g.ir.instruction("store " + value.typed() + ", ptr " + address.operand());
    }
}
