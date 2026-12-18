package impl.ir;

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.StringJoiner;
import java.util.function.Function;

public sealed abstract class Inst permits Inst.Alloca, Inst.Load, Inst.Store, Inst.Gep,
        Inst.Binary, Inst.ICmp, Inst.Cast, Inst.Select, Inst.ExtractValue, Inst.InsertValue,
        Inst.InsertElement, Inst.ExtractElement, Inst.ShuffleVector,
        Inst.Phi, Inst.Call, Inst.Jump, Inst.Branch, Inst.Ret {

    public enum BinOp {
        ADD("add"), SUB("sub"), MUL("mul"), SDIV("sdiv"), SREM("srem"),
        AND("and"), OR("or"), XOR("xor"), SHL("shl"), LSHR("lshr"), ASHR("ashr");

        private final String llvm;
        BinOp(String llvm) { this.llvm = llvm; }
        public String llvm() { return llvm; }

        public boolean isCommutative() {
            return this == ADD || this == MUL || this == AND || this == OR || this == XOR;
        }

        public boolean mayTrap() {
            return this == SDIV || this == SREM;
        }
    }

    public enum CmpPred {
        EQ("eq"), NE("ne"),
        SLT("slt"), SLE("sle"), SGT("sgt"), SGE("sge"),
        ULT("ult"), ULE("ule"), UGT("ugt"), UGE("uge");

        private final String llvm;
        CmpPred(String llvm) { this.llvm = llvm; }
        public String llvm() { return llvm; }

        public CmpPred negate() {
            return switch (this) {
                case EQ -> NE;
                case NE -> EQ;
                case SLT -> SGE;
                case SLE -> SGT;
                case SGT -> SLE;
                case SGE -> SLT;
                case ULT -> UGE;
                case ULE -> UGT;
                case UGT -> ULE;
                case UGE -> ULT;
            };
        }

        public CmpPred swapOperands() {
            return switch (this) {
                case EQ -> EQ;
                case NE -> NE;
                case SLT -> SGT;
                case SLE -> SGE;
                case SGT -> SLT;
                case SGE -> SLE;
                case ULT -> UGT;
                case ULE -> UGE;
                case UGT -> ULT;
                case UGE -> ULE;
            };
        }
    }

    public enum CastOp {
        ZEXT("zext"), SEXT("sext"), TRUNC("trunc");

        private final String llvm;
        CastOp(String llvm) { this.llvm = llvm; }
        public String llvm() { return llvm; }
    }

    public static final class PhiIncoming {
        private Operand value;
        private String blockLabel;

        public PhiIncoming(Operand value, String blockLabel) {
            this.value = Objects.requireNonNull(value, "value");
            this.blockLabel = Objects.requireNonNull(blockLabel, "blockLabel");
        }

        public Operand value() { return value; }
        public void setValue(Operand value) { this.value = Objects.requireNonNull(value); }
        public String blockLabel() { return blockLabel; }
        public void setBlockLabel(String label) { this.blockLabel = Objects.requireNonNull(label); }
    }

    public abstract Operand.Local def();
    public abstract List<Operand> uses();
    public abstract void replaceUses(Function<Operand, Operand> mapper);
    public abstract Inst copyWith(Operand.Local newDef,
                                  Function<Operand, Operand> operandMapper,
                                  Function<String, String> labelMapper);
    public abstract String render();

    public boolean isTerminator() { return false; }

    public void replaceOperand(Operand target, Operand replacement) {
        replaceUses(op -> op.equals(target) ? replacement : op);
    }

    @Override
    public String toString() {
        return render();
    }

    public static final class Alloca extends Inst {
        private final Operand.Local dest;
        private final IrType allocatedType;

        public Alloca(Operand.Local dest, IrType allocatedType) {
            this.dest = Objects.requireNonNull(dest);
            this.allocatedType = Objects.requireNonNull(allocatedType);
        }

        public Operand.Local dest() { return dest; }
        public IrType allocatedType() { return allocatedType; }
        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {}
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Alloca(newDef, allocatedType);
        }
        @Override public String render() {
            return dest.llvm() + " = alloca " + allocatedType.llvm();
        }
    }

    public static final class Load extends Inst {
        private final Operand.Local dest;
        private Operand address;
        private final int align;

        public Load(Operand.Local dest, Operand address) {
            this(dest, address, 0);
        }

        public Load(Operand.Local dest, Operand address, int align) {
            this.dest = Objects.requireNonNull(dest);
            this.address = Objects.requireNonNull(address);
            this.align = align;
        }

        public Operand.Local dest() { return dest; }
        public Operand address() { return address; }
        public int align() { return align; }
        public void setAddress(Operand address) { this.address = Objects.requireNonNull(address); }
        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(address); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            address = Objects.requireNonNull(mapper.apply(address));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Load(newDef, opMap.apply(address), align);
        }
        @Override public String render() {
            String base = dest.llvm() + " = load " + dest.type().llvm() + ", ptr " + address.llvm();
            return align > 0 ? (base + ", align " + align) : base;
        }
    }

    public static final class Store extends Inst {
        private Operand value;
        private Operand address;
        private final int align;

        public Store(Operand value, Operand address) {
            this(value, address, 0);
        }

        public Store(Operand value, Operand address, int align) {
            this.value = Objects.requireNonNull(value);
            this.address = Objects.requireNonNull(address);
            this.align = align;
        }

        public Operand value() { return value; }
        public void setValue(Operand value) { this.value = Objects.requireNonNull(value); }
        public Operand address() { return address; }
        public int align() { return align; }
        public void setAddress(Operand address) { this.address = Objects.requireNonNull(address); }
        @Override public Operand.Local def() { return null; }
        @Override public List<Operand> uses() { return List.of(value, address); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            value = Objects.requireNonNull(mapper.apply(value));
            address = Objects.requireNonNull(mapper.apply(address));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Store(opMap.apply(value), opMap.apply(address), align);
        }
        @Override public String render() {
            String base = "store " + value.typed() + ", ptr " + address.llvm();
            return align > 0 ? (base + ", align " + align) : base;
        }
    }

    public static final class Gep extends Inst {
        private final Operand.Local dest;
        private final IrType baseType;
        private Operand basePtr;
        private final List<Operand> indices;

        public Gep(Operand.Local dest, IrType baseType, Operand basePtr, List<Operand> indices) {
            this.dest = Objects.requireNonNull(dest);
            this.baseType = Objects.requireNonNull(baseType);
            this.basePtr = Objects.requireNonNull(basePtr);
            this.indices = new ArrayList<>(Objects.requireNonNull(indices));
        }

        public Operand.Local dest() { return dest; }
        public IrType baseType() { return baseType; }
        public Operand basePtr() { return basePtr; }
        public void setBasePtr(Operand basePtr) { this.basePtr = Objects.requireNonNull(basePtr); }
        public List<Operand> indices() { return indices; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() {
            List<Operand> all = new ArrayList<>(1 + indices.size());
            all.add(basePtr);
            all.addAll(indices);
            return all;
        }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            basePtr = Objects.requireNonNull(mapper.apply(basePtr));
            for (int i = 0; i < indices.size(); i++) {
                indices.set(i, Objects.requireNonNull(mapper.apply(indices.get(i))));
            }
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            List<Operand> mapped = new ArrayList<>(indices.size());
            for (Operand idx : indices) mapped.add(opMap.apply(idx));
            return new Gep(newDef, baseType, opMap.apply(basePtr), mapped);
        }
        @Override public String render() {
            StringJoiner sj = new StringJoiner(", ");
            sj.add(baseType.llvm());
            sj.add("ptr " + basePtr.llvm());
            for (Operand idx : indices) sj.add(idx.typed());
            return dest.llvm() + " = getelementptr " + sj;
        }
    }

    public static final class Binary extends Inst {
        private final Operand.Local dest;
        private BinOp op;
        private Operand left;
        private Operand right;

        public Binary(Operand.Local dest, BinOp op, Operand left, Operand right) {
            this.dest = Objects.requireNonNull(dest);
            this.op = Objects.requireNonNull(op);
            this.left = Objects.requireNonNull(left);
            this.right = Objects.requireNonNull(right);
        }

        public Operand.Local dest() { return dest; }
        public BinOp op() { return op; }
        public void setOp(BinOp op) { this.op = Objects.requireNonNull(op); }
        public Operand left() { return left; }
        public void setLeft(Operand left) { this.left = Objects.requireNonNull(left); }
        public Operand right() { return right; }
        public void setRight(Operand right) { this.right = Objects.requireNonNull(right); }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(left, right); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            left = Objects.requireNonNull(mapper.apply(left));
            right = Objects.requireNonNull(mapper.apply(right));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Binary(newDef, op, opMap.apply(left), opMap.apply(right));
        }
        @Override public String render() {
            return dest.llvm() + " = " + op.llvm() + " " + dest.type().llvm()
                    + " " + left.llvm() + ", " + right.llvm();
        }
    }

    public static final class ICmp extends Inst {
        private final Operand.Local dest;
        private CmpPred pred;
        private Operand left;
        private Operand right;

        public ICmp(Operand.Local dest, CmpPred pred, Operand left, Operand right) {
            this.dest = Objects.requireNonNull(dest);
            this.pred = Objects.requireNonNull(pred);
            this.left = Objects.requireNonNull(left);
            this.right = Objects.requireNonNull(right);
        }

        public Operand.Local dest() { return dest; }
        public CmpPred pred() { return pred; }
        public void setPred(CmpPred pred) { this.pred = Objects.requireNonNull(pred); }
        public Operand left() { return left; }
        public void setLeft(Operand left) { this.left = Objects.requireNonNull(left); }
        public Operand right() { return right; }
        public void setRight(Operand right) { this.right = Objects.requireNonNull(right); }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(left, right); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            left = Objects.requireNonNull(mapper.apply(left));
            right = Objects.requireNonNull(mapper.apply(right));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new ICmp(newDef, pred, opMap.apply(left), opMap.apply(right));
        }
        @Override public String render() {
            return dest.llvm() + " = icmp " + pred.llvm() + " " + left.type().llvm()
                    + " " + left.llvm() + ", " + right.llvm();
        }
    }

    public static final class Cast extends Inst {
        private final Operand.Local dest;
        private final CastOp op;
        private Operand source;

        public Cast(Operand.Local dest, CastOp op, Operand source) {
            this.dest = Objects.requireNonNull(dest);
            this.op = Objects.requireNonNull(op);
            this.source = Objects.requireNonNull(source);
        }

        public Operand.Local dest() { return dest; }
        public CastOp op() { return op; }
        public Operand source() { return source; }
        public void setSource(Operand source) { this.source = Objects.requireNonNull(source); }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(source); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            source = Objects.requireNonNull(mapper.apply(source));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Cast(newDef, op, opMap.apply(source));
        }
        @Override public String render() {
            return dest.llvm() + " = " + op.llvm() + " " + source.typed() + " to " + dest.type().llvm();
        }
    }

    public static final class Select extends Inst {
        private final Operand.Local dest;
        private Operand condition;
        private Operand trueValue;
        private Operand falseValue;

        public Select(Operand.Local dest, Operand condition, Operand trueValue, Operand falseValue) {
            this.dest = Objects.requireNonNull(dest);
            this.condition = Objects.requireNonNull(condition);
            this.trueValue = Objects.requireNonNull(trueValue);
            this.falseValue = Objects.requireNonNull(falseValue);
        }

        public Operand.Local dest() { return dest; }
        public Operand condition() { return condition; }
        public Operand trueValue() { return trueValue; }
        public Operand falseValue() { return falseValue; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(condition, trueValue, falseValue); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            condition = Objects.requireNonNull(mapper.apply(condition));
            trueValue = Objects.requireNonNull(mapper.apply(trueValue));
            falseValue = Objects.requireNonNull(mapper.apply(falseValue));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Select(newDef, opMap.apply(condition), opMap.apply(trueValue), opMap.apply(falseValue));
        }
        @Override public String render() {
            return dest.llvm() + " = select " + condition.typed() + ", "
                    + trueValue.typed() + ", " + falseValue.typed();
        }
    }

    public static final class ExtractValue extends Inst {
        private final Operand.Local dest;
        private Operand aggregate;
        private final int index;

        public ExtractValue(Operand.Local dest, Operand aggregate, int index) {
            this.dest = Objects.requireNonNull(dest);
            this.aggregate = Objects.requireNonNull(aggregate);
            this.index = index;
        }

        public Operand.Local dest() { return dest; }
        public Operand aggregate() { return aggregate; }
        public int index() { return index; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(aggregate); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            aggregate = Objects.requireNonNull(mapper.apply(aggregate));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new ExtractValue(newDef, opMap.apply(aggregate), index);
        }
        @Override public String render() {
            return dest.llvm() + " = extractvalue " + aggregate.typed() + ", " + index;
        }
    }

    public static final class InsertValue extends Inst {
        private final Operand.Local dest;
        private Operand aggregate;
        private Operand element;
        private final int index;

        public InsertValue(Operand.Local dest, Operand aggregate, Operand element, int index) {
            this.dest = Objects.requireNonNull(dest);
            this.aggregate = Objects.requireNonNull(aggregate);
            this.element = Objects.requireNonNull(element);
            this.index = index;
        }

        public Operand.Local dest() { return dest; }
        public Operand aggregate() { return aggregate; }
        public Operand element() { return element; }
        public int index() { return index; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(aggregate, element); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            aggregate = Objects.requireNonNull(mapper.apply(aggregate));
            element = Objects.requireNonNull(mapper.apply(element));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new InsertValue(newDef, opMap.apply(aggregate), opMap.apply(element), index);
        }
        @Override public String render() {
            return dest.llvm() + " = insertvalue " + aggregate.typed() + ", "
                    + element.typed() + ", " + index;
        }
    }

    public static final class InsertElement extends Inst {
        private final Operand.Local dest;
        private Operand vector;
        private Operand element;
        private Operand index;

        public InsertElement(Operand.Local dest, Operand vector, Operand element, Operand index) {
            this.dest = Objects.requireNonNull(dest);
            this.vector = Objects.requireNonNull(vector);
            this.element = Objects.requireNonNull(element);
            this.index = Objects.requireNonNull(index);
        }

        public Operand.Local dest() { return dest; }
        public Operand vector() { return vector; }
        public Operand element() { return element; }
        public Operand index() { return index; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(vector, element, index); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            vector = Objects.requireNonNull(mapper.apply(vector));
            element = Objects.requireNonNull(mapper.apply(element));
            index = Objects.requireNonNull(mapper.apply(index));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new InsertElement(newDef, opMap.apply(vector), opMap.apply(element), opMap.apply(index));
        }
        @Override public String render() {
            return dest.llvm() + " = insertelement " + vector.typed() + ", "
                    + element.typed() + ", " + index.typed();
        }
    }

    public static final class ExtractElement extends Inst {
        private final Operand.Local dest;
        private Operand vector;
        private Operand index;

        public ExtractElement(Operand.Local dest, Operand vector, Operand index) {
            this.dest = Objects.requireNonNull(dest);
            this.vector = Objects.requireNonNull(vector);
            this.index = Objects.requireNonNull(index);
        }

        public Operand.Local dest() { return dest; }
        public Operand vector() { return vector; }
        public Operand index() { return index; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(vector, index); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            vector = Objects.requireNonNull(mapper.apply(vector));
            index = Objects.requireNonNull(mapper.apply(index));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new ExtractElement(newDef, opMap.apply(vector), opMap.apply(index));
        }
        @Override public String render() {
            return dest.llvm() + " = extractelement " + vector.typed() + ", " + index.typed();
        }
    }

    public static final class ShuffleVector extends Inst {
        private final Operand.Local dest;
        private Operand first;
        private Operand second;
        private Operand mask;

        public ShuffleVector(Operand.Local dest, Operand first, Operand second, Operand mask) {
            this.dest = Objects.requireNonNull(dest);
            this.first = Objects.requireNonNull(first);
            this.second = Objects.requireNonNull(second);
            this.mask = Objects.requireNonNull(mask);
        }

        public Operand.Local dest() { return dest; }
        public Operand first() { return first; }
        public Operand second() { return second; }
        public Operand mask() { return mask; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.of(first, second, mask); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            first = Objects.requireNonNull(mapper.apply(first));
            second = Objects.requireNonNull(mapper.apply(second));
            mask = Objects.requireNonNull(mapper.apply(mask));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new ShuffleVector(newDef, opMap.apply(first), opMap.apply(second), opMap.apply(mask));
        }
        @Override public String render() {
            return dest.llvm() + " = shufflevector " + first.typed() + ", "
                    + second.typed() + ", " + mask.typed();
        }
    }

    public static final class Phi extends Inst {
        private final Operand.Local dest;
        private final List<PhiIncoming> incomings;

        public Phi(Operand.Local dest, List<PhiIncoming> incomings) {
            this.dest = Objects.requireNonNull(dest);
            this.incomings = new ArrayList<>(Objects.requireNonNull(incomings));
        }

        public Operand.Local dest() { return dest; }
        public List<PhiIncoming> incomings() { return incomings; }

        public Operand valueFrom(String blockLabel) {
            for (PhiIncoming inc : incomings) {
                if (inc.blockLabel().equals(blockLabel)) return inc.value();
            }
            return null;
        }

        public void removePredecessor(String blockLabel) {
            incomings.removeIf(inc -> inc.blockLabel().equals(blockLabel));
        }

        public void renamePredecessor(String oldLabel, String newLabel) {
            for (PhiIncoming inc : incomings) {
                if (inc.blockLabel().equals(oldLabel)) {
                    inc.setBlockLabel(newLabel);
                }
            }
        }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() {
            List<Operand> values = new ArrayList<>(incomings.size());
            for (PhiIncoming inc : incomings) values.add(inc.value());
            return values;
        }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            for (PhiIncoming inc : incomings) {
                inc.setValue(Objects.requireNonNull(mapper.apply(inc.value())));
            }
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            List<PhiIncoming> copied = new ArrayList<>(incomings.size());
            for (PhiIncoming inc : incomings) {
                copied.add(new PhiIncoming(opMap.apply(inc.value()), lblMap.apply(inc.blockLabel())));
            }
            return new Phi(newDef, copied);
        }
        @Override public String render() {
            StringJoiner sj = new StringJoiner(", ");
            for (PhiIncoming inc : incomings) {
                sj.add("[ " + inc.value().llvm() + ", %" + inc.blockLabel() + " ]");
            }
            return dest.llvm() + " = phi " + dest.type().llvm() + " " + sj;
        }
    }

    public static final class Call extends Inst {
        private final Operand.Local dest; // null if call result is unused / void
        private final IrType returnType;
        private final String callee;
        private final List<Operand> args;

        public Call(Operand.Local dest, IrType returnType, String callee, List<Operand> args) {
            this.dest = dest;
            this.returnType = Objects.requireNonNull(returnType);
            this.callee = Objects.requireNonNull(callee);
            this.args = new ArrayList<>(Objects.requireNonNull(args));
        }

        public Operand.Local dest() { return dest; }
        public IrType returnType() { return returnType; }
        public String callee() { return callee; }
        public boolean isPureIntrinsic() {
            return callee.startsWith("@llvm.smin.") || callee.startsWith("@llvm.smax.")
                    || callee.startsWith("@llvm.vector.reduce.");
        }
        public List<Operand> args() { return args; }

        @Override public Operand.Local def() { return dest; }
        @Override public List<Operand> uses() { return List.copyOf(args); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            for (int i = 0; i < args.size(); i++) {
                args.set(i, Objects.requireNonNull(mapper.apply(args.get(i))));
            }
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            List<Operand> mapped = new ArrayList<>(args.size());
            for (Operand a : args) mapped.add(opMap.apply(a));
            return new Call(dest == null ? null : newDef, returnType, callee, mapped);
        }
        @Override public String render() {
            StringJoiner sj = new StringJoiner(", ");
            for (Operand arg : args) sj.add(arg.typed());
            String callText = "call " + returnType.llvm() + " " + callee + "(" + sj + ")";
            return dest == null ? callText : (dest.llvm() + " = " + callText);
        }
    }

    public static final class Jump extends Inst {
        private String targetLabel;

        public Jump(String targetLabel) {
            this.targetLabel = Objects.requireNonNull(targetLabel);
        }

        public String targetLabel() { return targetLabel; }
        public void setTargetLabel(String targetLabel) {
            this.targetLabel = Objects.requireNonNull(targetLabel);
        }

        @Override public boolean isTerminator() { return true; }
        @Override public Operand.Local def() { return null; }
        @Override public List<Operand> uses() { return List.of(); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {}
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Jump(lblMap.apply(targetLabel));
        }
        @Override public String render() {
            return "br label %" + targetLabel;
        }
    }

    public static final class Branch extends Inst {
        private Operand condition;
        private String trueLabel;
        private String falseLabel;

        public Branch(Operand condition, String trueLabel, String falseLabel) {
            this.condition = Objects.requireNonNull(condition);
            this.trueLabel = Objects.requireNonNull(trueLabel);
            this.falseLabel = Objects.requireNonNull(falseLabel);
        }

        public Operand condition() { return condition; }
        public void setCondition(Operand condition) { this.condition = Objects.requireNonNull(condition); }
        public String trueLabel() { return trueLabel; }
        public void setTrueLabel(String trueLabel) { this.trueLabel = Objects.requireNonNull(trueLabel); }
        public String falseLabel() { return falseLabel; }
        public void setFalseLabel(String falseLabel) { this.falseLabel = Objects.requireNonNull(falseLabel); }

        @Override public boolean isTerminator() { return true; }
        @Override public Operand.Local def() { return null; }
        @Override public List<Operand> uses() { return List.of(condition); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            condition = Objects.requireNonNull(mapper.apply(condition));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Branch(opMap.apply(condition), lblMap.apply(trueLabel), lblMap.apply(falseLabel));
        }
        @Override public String render() {
            return "br i1 " + condition.llvm() + ", label %" + trueLabel + ", label %" + falseLabel;
        }
    }

    public static final class Ret extends Inst {
        private Operand value;

        public Ret(Operand value) {
            this.value = Objects.requireNonNull(value);
        }

        public Operand value() { return value; }
        public void setValue(Operand value) { this.value = Objects.requireNonNull(value); }

        @Override public boolean isTerminator() { return true; }
        @Override public Operand.Local def() { return null; }
        @Override public List<Operand> uses() { return List.of(value); }
        @Override public void replaceUses(Function<Operand, Operand> mapper) {
            value = Objects.requireNonNull(mapper.apply(value));
        }
        @Override public Inst copyWith(Operand.Local newDef, Function<Operand, Operand> opMap, Function<String, String> lblMap) {
            return new Ret(opMap.apply(value));
        }
        @Override public String render() {
            return "ret " + value.typed();
        }
    }
}
