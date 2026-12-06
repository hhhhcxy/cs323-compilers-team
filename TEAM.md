# CS323 团队开发

默认分支 p5。每人从相同的 p5 创建个人分支（例如 p5-storage、p5-expressions、p5-functions），通过 PR 合回 p5。三个人各用自己的 clone。请在修改共享接口或语法标签前先和调用方确认。

| 负责 | 文件 | 后续任务 |
|---|---|---|
| A 数据与存储 | Storage.java | 结构体布局、全局变量、多维数组和字段寻址、形参绑定支持。用遮蔽和数组字段交叉验收。 |
| B 表达式 | Expressions.java | 完整算术及比较、幂、短路、复合值、各类实参。用副作用、连续赋值及数组按地址传递验收。 |
| C 函数与控制流 | Functions.java | 形参和函数作用域、递归、if/while、提前返回、基本块汇合与路径终止。用双分支返回和循环条件中短路验收。 |

公共接口在 impl 包内。IRGenerator 每次 generate 创建独立 Generation。Model 定义 Type、Address、Value 和 Signature。IrBuilder 管理 SSA 名、块和终结指令；比较指令产生的 i1 给 branch 使用，SPL 表达式结果按 i32 表示。

- A.emitAddress 的实际入口是 Storage.emitAddress(expr)，返回带 SPL 类型的地址。下标通过 Expressions.emitValue(index) 求值。结构体调用结果的字段可读，必要时提取字段或临时存储。
- B 对变量读取调用 Storage.load，对赋值使用 store；数组形参由调用方查 Functions.signature 后用 emitAddress 获取 ptr，签名仍保留数组维度。结构体按值传递。当前调用路径仅演示标量，B 和 C 应共同验收最终调用约定。
- C 在处理函数体前登记签名。绑定参数时应与最外层函数体共用作用域，嵌套块再 enter/leave。当前骨架支持无参函数和显式返回。C 需处理可达的函数末尾与已终止的分支。
- B/C 共用 IrBuilder。对子表达式求值可能切换基本块；生成 phi 时记录实际前驱。A 当前在声明处生成 alloca，完成循环时应考虑把固定大小的局部槽放在入口块，保留原处的绑定和初始化。
- add/sub、普通变量、局部初始化、标量调用及返回是可运行的参考实现。其余语义仍需完成，未支持的语法不应以虚假结果代替。

## 虚拟机验收

从仓库根目录运行，课程 VM 的 JAR 在 Labs 仓库中：

```sh
export ANTLR_JAR="$HOME/Labs/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar"
make build
make run SOURCE=examples/hello.spl STDIN=examples/hello.stdin
make run SOURCE=team-tests/scalar.spl STDIN=/dev/null
make test
make handin
```

前两个程序应分别输出 42、7。make test 是完整 P5 的验收，起始框架仅覆盖一部分。用同一个提交生成提交包并标记 p5-final。P6 待 P5 完成后，从课程 project6 starter 导入 p5-final 的 Splc.g4 和 impl/，保留 P6 自己的固定框架。

