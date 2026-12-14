package impl;

import impl.ir.BasicBlock;
import impl.ir.Inst;
import impl.ir.IrFunction;
import impl.ir.IrModule;
import impl.ir.IrType;
import impl.ir.Operand;
import java.util.ArrayList;
import java.util.List;

final class IrBuilder {
    private final IrModule module = new IrModule();
    private final List<Inst.Alloca> entrySlots = new ArrayList<>();
    private IrFunction currentFunction;
    private BasicBlock currentBlock;

    IrModule module() {
        return module;
    }

    String freshLabel() {
        requireFunction();
        return currentFunction.freshLabel();
    }

    String currentBlock() {
        requireBlock();
        return currentBlock.label();
    }

    boolean terminated() {
        return currentBlock != null && currentBlock.isTerminated();
    }

    void beginFunction(String symbol, IrType returnType, List<Operand.Local> parameters) {
        if (currentFunction != null) {
            throw new IllegalStateException("Function still open: " + currentFunction.name());
        }
        currentFunction = new IrFunction(symbol, returnType, parameters);
        entrySlots.clear();
        currentBlock = new BasicBlock("entry");
        currentFunction.blocks().add(currentBlock);
    }

    void startBlock(String label) {
        requireFunction();
        if (currentBlock != null && !currentBlock.isTerminated()) {
            throw new IllegalStateException("Missing terminator in " + currentBlock.label());
        }
        currentBlock = new BasicBlock(label);
        currentFunction.blocks().add(currentBlock);
    }

    Address allocate(Type type) {
        requireFunction();
        Operand.Local slot = currentFunction.freshSlot();
        entrySlots.add(new Inst.Alloca(slot, type.toIr()));
        return new Address(type, slot);
    }

    void emit(Inst inst) {
        requireOpenBlock();
        currentBlock.add(inst);
    }

    Operand.Local binary(Inst.BinOp op, IrType resultType, Operand left, Operand right) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(resultType);
        currentBlock.add(new Inst.Binary(dest, op, left, right));
        return dest;
    }

    Operand.Local icmp(Inst.CmpPred pred, Operand left, Operand right) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(IrType.I1.INSTANCE);
        currentBlock.add(new Inst.ICmp(dest, pred, left, right));
        return dest;
    }

    Operand.Local zextI1ToI32(Operand condition) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(IrType.I32.INSTANCE);
        currentBlock.add(new Inst.Cast(dest, Inst.CastOp.ZEXT, condition));
        return dest;
    }

    Operand.Local freshSelect(IrType resultType, Operand conditionI1, Operand trueVal, Operand falseVal) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(resultType);
        currentBlock.add(new Inst.Select(dest, conditionI1, trueVal, falseVal));
        return dest;
    }

    Operand.Local gep(IrType baseType, Operand basePtr, List<Operand> indices) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(IrType.Ptr.INSTANCE);
        currentBlock.add(new Inst.Gep(dest, baseType, basePtr, indices));
        return dest;
    }

    Operand.Local load(IrType valueType, Operand address) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(valueType);
        currentBlock.add(new Inst.Load(dest, address));
        return dest;
    }

    void store(Operand value, Operand address) {
        requireOpenBlock();
        currentBlock.add(new Inst.Store(value, address));
    }

    Operand.Local phi(IrType type, List<Inst.PhiIncoming> incomings) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(type);
        currentBlock.add(new Inst.Phi(dest, incomings));
        return dest;
    }

    Operand.Local call(IrType returnType, String callee, List<Operand> args) {
        requireOpenBlock();
        Operand.Local dest = currentFunction.freshReg(returnType);
        currentBlock.add(new Inst.Call(dest, returnType, callee, args));
        return dest;
    }

    void jump(String label) {
        requireOpenBlock();
        currentBlock.add(new Inst.Jump(label));
    }

    void branch(Operand i1, String yes, String no) {
        requireOpenBlock();
        currentBlock.add(new Inst.Branch(i1, yes, no));
    }

    void ret(Operand value) {
        requireOpenBlock();
        currentBlock.add(new Inst.Ret(value));
    }

    void endFunction() {
        requireFunction();
        if (currentBlock == null || !currentBlock.isTerminated()) {
            throw new IllegalStateException("Missing return or branch in " + currentFunction.name());
        }
        currentFunction.entryBlock().instructions().addAll(0, entrySlots);
        entrySlots.clear();
        module.addFunction(currentFunction);
        currentFunction = null;
        currentBlock = null;
    }

    private void requireFunction() {
        if (currentFunction == null) {
            throw new IllegalStateException("Outside function");
        }
    }

    private void requireBlock() {
        if (currentBlock == null) {
            throw new IllegalStateException("No current basic block");
        }
    }

    private void requireOpenBlock() {
        if (currentBlock == null || currentBlock.isTerminated()) {
            throw new IllegalStateException("No open basic block");
        }
    }
}
