package impl;

import generated.Splc;
import impl.ir.Inst;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Deque;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

final class Storage {
    private static final int MAX_ZERO_INIT_SCALARS = 64;
    private record Field(int index, Type type) {}

    private final Generation g;
    private final Deque<Map<String, Address>> scopes = new ArrayDeque<>();
    private final Map<String, Map<String, Field>> layouts = new HashMap<>();
    private final Map<String, Long> structLeafCache = new HashMap<>();

    Storage(Generation g) {
        this.g = g;
        enter(); // Bottom scope holds global variables.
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

    void globalVar(Splc.GlobalVarDefContext ctx) {
        var declaration = ctx.variableDecl();
        String name = declaration.Identifier().getText();
        Type type = declaredType(declaration);
        Operand.Global global = new Operand.Global("@global." + name, type.toIr());
        g.ir.module().addGlobal(global, type.toIr());
        bind(name, new Address(type, global));
    }

    void defineStruct(Splc.StructDefContext ctx) {
        String name = ctx.Identifier().getText();
        Map<String, Field> fields = new HashMap<>();
        List<IrType> irFields = new ArrayList<>();
        long leafSum = 0L;
        for (var member : ctx.fieldDef()) {
            var declaration = member.variableDecl();
            Type fieldType = declaredType(declaration);
            fields.put(declaration.Identifier().getText(), new Field(fields.size(), fieldType));
            irFields.add(fieldType.toIr());
            leafSum += exactScalarLeaves(fieldType);
        }
        layouts.put(name, fields);
        structLeafCache.put(name, leafSum);
        g.ir.module().addStruct(name, irFields);
    }

    Type type(Splc.TypeContext ctx) {
        if (ctx.INT() != null) return Type.Int.INSTANCE;
        return new Type.Struct(ctx.Identifier().getText());
    }

    Type declaredType(Splc.VariableDeclContext ctx) {
        Type result = type(ctx.type());
        var dimensions = ctx.arrayDimension();
        for (int i = dimensions.size() - 1; i >= 0; --i) {
            int length = Integer.parseInt(dimensions.get(i).Number().getText());
            result = new Type.Array(length, result);
        }
        return result;
    }

    private long exactScalarLeaves(Type t) {
        if (t instanceof Type.Int) return 1L;
        if (t instanceof Type.Array arr) {
            return arr.length() * exactScalarLeaves(arr.element());
        }
        if (t instanceof Type.Struct st) {
            Long cached = structLeafCache.get(st.name());
            if (cached != null) return cached;
            Map<String, Field> map = layouts.get(st.name());
            if (map == null) return 0L;
            long sum = 0L;
            for (Field f : map.values()) {
                sum += exactScalarLeaves(f.type());
            }
            structLeafCache.put(st.name(), sum);
            return sum;
        }
        return 0L;
    }

    void local(Splc.LocalVarDefContext ctx) {
        var declaration = ctx.variableDecl();
        Type varType = declaredType(declaration);
        Address slot = g.ir.allocate(varType);
        bind(declaration.Identifier().getText(), slot);
        if (ctx.expression() != null) {
            store(slot, g.expressions.emitValue(ctx.expression()));
        } else {
            // Zero-initialize all uninitialized locals (scalars, structs, and arrays) on each declaration entry.
            // Use store zeroinitializer for small objects (so SROA + Mem2Reg promote cleanly) and @memset for large ones.
            long leaves = exactScalarLeaves(varType);
            if (leaves <= MAX_ZERO_INIT_SCALARS) {
                store(slot, new Value(varType, Operand.defaultZero(varType.toIr())));
            } else {
                g.ir.emit(new Inst.Call(null, IrType.Ptr.INSTANCE, "@memset",
                        List.of(slot.pointer(), Operand.i32(0), Operand.i64(leaves * 4L))));
            }
        }
    }

    void bindParameter(String name, Type type, Operand.Local incomingOperand) {
        if (type instanceof Type.Array) {
            bind(name, new Address(type, incomingOperand));
        } else {
            Address slot = g.ir.allocate(type);
            bind(name, slot);
            store(slot, new Value(type, incomingOperand));
        }
    }

    private static Splc.ExpressionContext unwrapParens(Splc.ExpressionContext ctx) {
        Splc.ExpressionContext cur = ctx;
        while (cur instanceof Splc.ParenExprContext paren) {
            cur = paren.expression();
        }
        return cur;
    }

    Address emitAddress(Splc.ExpressionContext ctx) {
        List<Splc.ExpressionContext> chain = new ArrayList<>();
        Splc.ExpressionContext cur = unwrapParens(ctx);
        while (cur instanceof Splc.IndexExprContext || cur instanceof Splc.MemberExprContext) {
            chain.add(cur);
            if (cur instanceof Splc.IndexExprContext idx) {
                cur = unwrapParens(idx.expression(0));
            } else {
                cur = unwrapParens(((Splc.MemberExprContext) cur).expression());
            }
        }

        Address root;
        if (cur instanceof Splc.NameExprContext name) {
            root = lookup(name.Identifier().getText());
        } else {
            Value aggregate = g.expressions.emitValue(cur);
            if (!(aggregate.type() instanceof Type.Struct)) {
                throw new IllegalStateException("Expected a struct temporary: " + cur.getText());
            }
            root = g.ir.allocate(aggregate.type());
            store(root, aggregate);
        }

        if (chain.isEmpty()) {
            return root;
        }

        List<Operand> indices = new ArrayList<>(chain.size() + 1);
        indices.add(Operand.i32(0));
        Type currentType = root.type();
        for (int i = chain.size() - 1; i >= 0; --i) {
            Splc.ExpressionContext step = chain.get(i);
            if (step instanceof Splc.IndexExprContext idx) {
                Type.Array array = (Type.Array) currentType;
                Value subscript = g.expressions.emitValue(idx.expression(1));
                indices.add(subscript.operand());
                currentType = array.element();
            } else if (step instanceof Splc.MemberExprContext member) {
                Type.Struct struct = (Type.Struct) currentType;
                Field field = layouts.get(struct.name()).get(member.Identifier().getText());
                indices.add(Operand.i32(field.index()));
                currentType = field.type();
            }
        }
        Operand.Local gepPtr = g.ir.gep(root.type().toIr(), root.pointer(), indices);
        return new Address(currentType, gepPtr);
    }

    Value load(Address address) {
        Operand.Local val = g.ir.load(address.type().toIr(), address.pointer());
        return new Value(address.type(), val);
    }

    void store(Address address, Value value) {
        g.ir.store(value.operand(), address.pointer());
    }
}
