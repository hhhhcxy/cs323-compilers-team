# P5 数据与存储模块交接

主实现为 Storage.java。IrBuilder.allocate 提供入口块栈槽，Expressions.emitValue 的名字、下标、字段分支共用一次寻址、一次读取。语法、框架入口与函数生成器沿用团队版本。

| 调用方 | 接口 | 行为 |
|---|---|---|
| 全局遍历 | global(ctx) | 按源码顺序输出具名结构体布局及零初始化的全局对象。 |
| B | emitAddress(expr)、load(address)、store(address,value) | 变量、括号、下标及字段支持组合；下标表达式求值一次。整体结构体使用聚合读写。结构体右值需要继续选字段时在临时槽中保存。输入遵循 P5 合法程序约定。 |
| C | type(ctx)、declaredType(ctx) | 获取标量或复合类型；数组维度完整保留。 |
| C | enter()、leave()、bindParameter(name,type,incomingOperand) | 在函数作用域绑定形参。数组操作数为 ptr，绑定调用方对象。int、结构体接收值，各自有本地副本。形参和最外层函数体共用作用域，嵌套块另开作用域。 |
| 声明与初始化 | local(ctx)、IrBuilder.allocate(type) | 每个声明有独立栈槽，统一分配在 entry；变量绑定和初始化仍在声明位置。 |

## 联调约定

B 生成调用时逐项查看 Signature.parameters()。数组形参传 ptr 加 emitAddress(actual).operand()（包括子数组），其他形参走 emitValue 的带类型值。C 生成定义时数组形参使用 ptr，其余使用 type.llvm()。函数入口调用 bindParameter，incomingOperand 是裸操作数，例如 %arg.0。局部 IR 命名应避开公共生成器的 %slot.*、%v.* 和 bb.*。结构体调用或赋值结果选字段时，Storage 会回调 B 对基表达式求值一次。

示例：函数分别接收结构体 s 与数组 a，修改 s 的字段只能影响副本；修改 a[1] 应影响调用方。建议 B/C 合并后把这两个情形组合进同一个 SPL 函数，再测二维数组的行参数。

## 验证记录

在 P5 基线 185f11c 上应用 A 改动，使用课程 VM、Java 17 兼容构建与 LLVM 19。标量遮蔽样例输出 7，官方数组样例输出 4。另用包含全局结构体数组、二维字段、结构体复制和返回值的程序核对输出 0、71、4、1、99、1、19、19。三份程序均通过 IR 校验、Clang 编译和执行。独立 ABI 探针验证 bindParameter 发出的 IR 可被调用、数组写入对调用方可见。团队基线的 C 暂不接受有参函数，B 尚未接入数组实参；完整公开套件留待集成。
