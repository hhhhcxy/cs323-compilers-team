# CS323 · Project 6 协作入口

## 当前版本与复测

当前 p6 已应用 **Speed**，每组处理 16 个 i32，仅含向量指令的函数启用 AVX2。运行相应程序需要 AVX2 支持。Speed 尚待 OJ 验证，参见 [优化说明与四个备选方案](OPTIMIZATIONS.md)、[本地性能对照](team-tests/p6/evidence/speed.csv) 和 [队内复测方法](team-tests/p6/README.md)。运行 `python3 team-tests/p6/compare.py --verify` 检查输出和边界情况。测试工具和实验数据不进入 OJ 包。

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
