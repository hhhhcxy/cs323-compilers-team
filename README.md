# CS323 · Project 6 协作入口

## 当前版本与复测

**第八次正式提交 Version B 已获 100 分 AC，50/50 正确性测试通过。** G031 的 B01 加速比从 2.4998× 升至 21.9854×，在 67 个有效小组中排名第二。B02、B05 均排名第一。以上为 2026 年 12 月 19 日的榜单截图记录。

- [第八次正式成绩、与第七次的对比及优化策略](OPTIMIZATIONS.md#round-8)
- [第八次提交包备份](team-tests/p6/version-b/version-b.zip) · [本地验证、独立开关与回退方法](VERSION_B_PLAN.md)

**后续提交协调**　此次回执显示当日已用 2/3 次、总计已用 8/10 次。下一次操作前请核对 OJ 实时额度，在组内同步提交人、Git 短哈希、ZIP 哈希和时间。新的有效成绩会覆盖此前成绩，请保留第八次原包并由一位同学操作。

### 第六版已有优化（历史记录）
- **向量化引擎**：默认启用 AVX-512（仅含向量指令的函数附加 `+avx512f,+avx512dq,+avx512bw,+avx512vl` 与 `alignstack(64)`，并可通过 `P6_VEC_ISA=avx2|sse2` 一键降级），支持 32/16/8/4 分层收尾、硬件最值内建指令、任意非零常数除余向量化、2/4 字段结构体数组并行、1D 展平下标与递减循环并行。
- **矩阵与模递推**：恢复并升级二维循环换序（覆盖直接写回、局部标量累加与先清零后累加三种形态）、新增大二维全局矩阵行填充（避缓存行冲突）、恢复四步模递推并行化。
- **标量、递归与控制流**：新增带界循环条件扁平化（衔接 AVX-512 并行）、后置部分尾递归消除、有界单层递归自内联、变步长/数据依赖/短路循环展开、乐观值域分析、紧凑单表自动记忆化及末轮 `-O0` 溢写精修。

详见 [优化说明与历次 OJ 记录](OPTIMIZATIONS.md) 和 [队内复测方法](team-tests/p6/README.md)。运行 `python3 team-tests/p6/compare.py --verify` 检查输出和边界情况。测试工具和实验数据不进入 OJ 包。

## 历史迁移记录

以下为迁移前的操作记录。当前版本请勿重复执行下方从 P5 恢复源码的命令。

团队的 [P5 分支](https://github.com/hhhhcxy/cs323-compilers-team/tree/p5) 用于完成 SPL 到 LLVM IR 的翻译。本分支从课程 project6（1b545fd）建立，带有 P5 团队起始框架（26a4ee8）和标量冒烟用例。三人目前先在 p5 开发。

## 检查环境和编译链

在课程虚拟机的仓库根目录运行：

```sh
export ANTLR_JAR="$HOME/Labs/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar"
make check-data
make run SOURCE=team-tests/scalar.spl STDIN=/dev/null
make handin
```

标量用例应输出 7。P6 的公开程序还用到 while、比较、乘法和取余，要等完整 P5 移入后运行。

## P5 定版后建立性能基线

由一位组员给实际提交的 P5 版本打 p5-final 标签并推送。在干净的 p6 分支执行：

```sh
git fetch origin --tags
git restore --source=p5-final --staged --worktree -- Splc.g4 src/main/java/impl
git diff --cached --stat
make test
make handin
```

用 P5 的回归用例额外检查输出和退出状态，再提交迁移改动并打 p6-baseline 标签。保留 P6 原有 Main、Makefile、runtime 和脚本。每次优化从同一基线对照，每个 PR 写明正确性条件、反例、测试输入及 CPU 时间。三人到时再确定各自的优化任务。

官方 make test 会验证 IR、链接并运行公开程序，核对输出后报告本机 CPU 耗时中位数。在同一虚拟机空闲时测量。OJ 的隐藏基准与本地公开程序不同。
