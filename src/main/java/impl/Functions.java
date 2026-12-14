package impl;

import generated.Splc;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;

final class Functions {
    private final Generation g;
    private final Map<String, Signature> signatures = new HashMap<>();

    Functions(Generation g) {
        this.g = g;
        signatures.put("read", new Signature(Type.Int.INSTANCE, List.of()));
        signatures.put("write", new Signature(Type.Int.INSTANCE, List.of(Type.Int.INSTANCE)));
    }

    Signature signature(String name) {
        return Objects.requireNonNull(signatures.get(name), "Unknown function " + name);
    }

    static String llvmSymbol(String name) {
        return switch (name) {
            case "main0", "read", "write" -> "@" + name;
            default -> "@spl." + name;
        };
    }

    void declare(Splc.FunctionDefContext ctx) {
        String name = ctx.Identifier().getText();
        Type returnType = g.storage.type(ctx.type());
        var parameterList = ctx.parameterList();
        List<Splc.ParameterContext> parameters = parameterList == null
                ? List.of() : parameterList.parameter();
        List<Type> parameterTypes = new ArrayList<>(parameters.size());
        for (Splc.ParameterContext param : parameters) {
            parameterTypes.add(g.storage.declaredType(param.variableDecl()));
        }
        signatures.put(name, new Signature(returnType, parameterTypes));
    }

    void define(Splc.FunctionDefContext ctx) {
        String name = ctx.Identifier().getText();
        Signature sig = signature(name);
        Type returnType = sig.result();
        var parameterList = ctx.parameterList();
        List<Splc.ParameterContext> parameters = parameterList == null
                ? List.of() : parameterList.parameter();
        List<Type> parameterTypes = sig.parameters();
        List<Operand.Local> irParams = new ArrayList<>(parameters.size());
        for (int i = 0; i < parameterTypes.size(); i++) {
            Type type = parameterTypes.get(i);
            IrType irParamType = type instanceof Type.Array ? IrType.Ptr.INSTANCE : type.toIr();
            irParams.add(new Operand.Local("%arg." + i, irParamType));
        }

        g.ir.beginFunction(llvmSymbol(name), returnType.toIr(), irParams);

        g.storage.enter();
        for (int i = 0; i < parameters.size(); i++) {
            String parameterName = parameters.get(i).variableDecl().Identifier().getText();
            g.storage.bindParameter(parameterName, parameterTypes.get(i), irParams.get(i));
        }
        emitStatements(ctx.block());
        g.storage.leave();

        if (!g.ir.terminated()) {
            g.ir.ret(Operand.defaultZero(returnType.toIr()));
        }
        g.ir.endFunction();
    }

    private void emitScopedBlock(Splc.BlockContext block) {
        g.storage.enter();
        emitStatements(block);
        g.storage.leave();
    }

    private void emitStatements(Splc.BlockContext block) {
        for (var statement : block.statement()) {
            if (g.ir.terminated()) break;
            if (statement.localVarDef() != null) {
                g.storage.local(statement.localVarDef());
            } else if (statement.expressionStatement() != null) {
                g.expressions.emitValue(statement.expressionStatement().expression());
            } else if (statement.returnStatement() != null) {
                g.ir.ret(g.expressions.emitValue(statement.returnStatement().expression()).operand());
            } else if (statement.block() != null) {
                emitScopedBlock(statement.block());
            } else if (statement.ifStatement() != null) {
                emitIf(statement.ifStatement());
            } else if (statement.whileStatement() != null) {
                emitWhile(statement.whileStatement());
            } else {
                throw new IllegalStateException("Unexpected SPL statement: " + statement.getText());
            }
        }
    }

    private void emitIf(Splc.IfStatementContext statement) {
        String thenLabel = g.ir.freshLabel();
        String mergeLabel = g.ir.freshLabel();
        boolean hasElse = statement.ELSE() != null;
        String elseLabel = hasElse ? g.ir.freshLabel() : mergeLabel;
        g.expressions.emitBranch(statement.expression(), thenLabel, elseLabel);

        boolean reachesMerge = !hasElse;
        g.ir.startBlock(thenLabel);
        emitScopedBlock(statement.block(0));
        if (!g.ir.terminated()) {
            g.ir.jump(mergeLabel);
            reachesMerge = true;
        }

        if (hasElse) {
            g.ir.startBlock(elseLabel);
            emitScopedBlock(statement.block(1));
            if (!g.ir.terminated()) {
                g.ir.jump(mergeLabel);
                reachesMerge = true;
            }
        }

        if (reachesMerge) {
            g.ir.startBlock(mergeLabel);
        }
    }

    private void emitWhile(Splc.WhileStatementContext statement) {
        String conditionLabel = g.ir.freshLabel();
        String bodyLabel = g.ir.freshLabel();
        String exitLabel = g.ir.freshLabel();

        g.ir.jump(conditionLabel);
        g.ir.startBlock(conditionLabel);
        g.expressions.emitBranch(statement.expression(), bodyLabel, exitLabel);

        g.ir.startBlock(bodyLabel);
        emitScopedBlock(statement.block());
        if (!g.ir.terminated()) {
            g.ir.jump(conditionLabel);
        }

        g.ir.startBlock(exitLabel);
    }
}
