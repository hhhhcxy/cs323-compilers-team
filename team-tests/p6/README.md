# P6 编译器对照测试

第八次 Version B 的[正式成绩与优化策略](../../OPTIMIZATIONS.md#round-8)、[专项测试与复现命令](../../VERSION_B_PLAN.md)和[本地对照数据](version-b/version-b.csv)已归档。下方为通用测试流程。

从仓库根目录运行。默认对照同源 C、改动前的 `e56bd8f` 和当前工作区（含未提交的代码）。使用 `--aggressive` 才会额外编译归档实验版。脚本复制源码到独立的 `/tmp/cs323-p6-*` 目录，不会切换分支、改写当前源码或覆盖 `submission.zip`。

```bash
python3 team-tests/p6/compare.py --list
python3 team-tests/p6/compare.py
python3 team-tests/p6/compare.py --rounds 10 --cpu 2 dot points state_field matpow
python3 team-tests/p6/compare.py --aggressive queens cond_bool cond_branch cond_one cond_rare
python3 team-tests/p6/compare.py --verify --aggressive
python3 team-tests/p6/compare.py --all --rounds 10 --cpu 2
```

- Linux，使用课程的 Python 3.10+、JDK 17、GNU Make、Git、tar、opt-19 和 clang-19。脚本优先读取 `ANTLR_JAR`，也会查找 Makefile 默认路径和课程 VM 的 Labs 路径。若需要可手动设置 `export ANTLR_JAR="$HOME/Labs/CS323-Compilers-2026F-Labs/libs/antlr-4.13.2-complete.jar"`。
- 需要本地 Git 历史里有 `e56bd8f`。浅克隆可先补齐历史。`--verify` 还会从 `p5-final` 读取 P5 用例，缺少时运行 `git fetch origin tag p5-final`。CPU 编号可选，机器上没有 2 号核心就去掉 `--cpu 2`。
- 默认抽测 8 例，`--all` 跑 70 组（含不同写法及输入规模）。`--seed` 是程序读取的第二个整数，部分程序不使用它。默认 41，建议再试 67。每次单独运行都会留下一份结果，首行显示目录。程序返回非零表示验证或执行失败，应先检查错误信息。
- `--verify` 单独运行正确性测试，含 P5 的 30 组、P6 公开样例、团队 8 组、点积/交换/点对距离 192 组小输入、265 组短路/别名/结构体/回溯等边界输入、两种 NTT 各 93 组。不与用例名或 `--all` 混用。
- 当前工作区和归档版都走默认完整优化流水线。每个程序先用 opt-19 做 verify，clang-19 -O0 编译，对照同源 C 的 stdout。SPL 的乘方在 C 参考侧显式调用课程运行时；新增含乘方的用例时需要一并核对 C 映射。
- 计时前先核对一次结果，再轮换顺序并正反交替。表中 `*_ms` 是进程 CPU 时间中位数，`*_speedup` 为同批 C 中位数除以对应版本中位数。`changed` 列出与 e56bd8f 的 LLVM IR 字节不同的版本。IR 相同仍可能有计时噪声，特别是小于几毫秒的用例。OJ 用均值、参考程序和机器也不同。
- 运行目录中的 `timings.jsonl` 留有每轮数据，`results/<用例>/` 中有输入源码、参考程序、各版本 IR 和可执行文件。可以在该目录里执行 `diff -u e56bd8f.ll current.ll`。学校提交脚本只收集语法和 impl 下的 Java，测试和记录不进提交包。

## 对比撤除两项循环优化的影响

当前工作区版本标记为 `current`。`--removal` 额外构建撤除前的 `7b215f9`，需要本地包含该提交。使用下列命令复跑原 70 组及另加的 3 组，第二条使用公开样例的实际输入 1000000 和 7。另加的两个矩阵用例分别位于 [dot_store.spl](evidence/removal/dot_store.spl) 和 [column_acc.spl](evidence/removal/column_acc.spl)，阶数为 300。

```bash
python3 team-tests/p6/compare.py --removal --all --rounds 10 --cpu 2
python3 team-tests/p6/compare.py --removal --rounds 10 --cpu 2 --seed 7
```

[打包实测](evidence/removal/comparison.csv) 中 lean 表示 7b215f9，submission 是从本次 ZIP 解包的 7a4481f。最后一列逐字节比较撤除前与新包的 IR。终端的 changed 列始终相对 e56bd8f。下方旧 SHA-256 清单仅适用于撤除前版本，复核时应比较对应版本的文件。

## 保留的证据

精简版源码提交为 `869b0641e5ef73b3732107feaa5af5103fdf558e`。合入后重新跑完 70 组，每份当前 IR 与精简实验版逐字节相同。[SHA-256 清单](evidence/current.sha256) 可用于核对同一环境中的复现结果。在仓库根目录运行 `sha256sum` 前，先记录清单的绝对路径，然后在 `--all` 输出目录中执行 `sha256sum -c 清单绝对路径`。不同 JDK 或指令命名也可能使摘要变化，应继续比较程序输出。

下表中的历史记录独立于当前运行。另有 [第一轮开关实验](evidence/variants.txt)，allow、u4、nosched、flip 分别对应放开指针强度削减的展开限制、固定四倍部分展开、关闭末轮调度、反向回边旋转。

[所有用例与成绩](evidence/RESULTS.md) · [优化原理与取舍](../../OPTIMIZATIONS.md) · [归档实验补丁](reference/trial6.diff)

| 记录 | 如何理解 |
|---|---|
| [full](evidence/full.txt)、[mixed](evidence/mixed.txt) 及同名 jsonl | 58 + 12 组，种子 41，10 轮。trial6 是含激进改动的实验版。mixed 另列 arrays，仅打开小数组拆分。 |
| [lean](evidence/lean.txt) | 精简版逐个编译并核对输出，每行列出与精简版 IR 完全一致的参考版本。不能将 trial6 的全部时间归到精简版。 |
| [lean67](evidence/lean67.txt) 和 [原始数据](evidence/lean67.jsonl) | 单独复测 13 组改变 IR 的用例，第二输入换为 67，每组 10 轮。此处的 lean 对应撤除前的精简版。 |
| [正确性](evidence/checklean.txt)、[边界](evidence/edge2.txt)、[NTT](evidence/nttlean.txt) | 精简版验证。check6、edge、ntt6 对应 trial6。 |
| [历史算法](evidence/algo.txt)、[小数组](evidence/arrays.txt) | candidate 是小数组改动前的三项实验，joint 是收窄地址重算前的中间版，两者只作历史记录。 |
| [DFS](evidence/dfs.txt)、[分项](evidence/dfs_ab.txt)、[递归](evidence/rec.txt)、[首项分支](evidence/prefix.txt) | guard 为短路合并，remat 为地址重算，recur 为单层递归内联，logical 加入逻辑值生成调整，prefix 保留长链首个分支。属于单独批次，不宜跨批次比较小差值。 |

## 激进版的用途和风险

[trial6.diff](reference/trial6.diff) 是相对 **e56bd8f** 的完整实验差异，已经包含精简版。请用 `--aggressive` 对比，直接叠加到当前分支会重复应用相同改动。该参考版固定在当时的源码，未来工作区的新修改不会自动进入它。

1. 逻辑表达式作为整数时复用条件跳转，最终通过 phi 得到 0 或 1。对于满足条件的一维全局整数数组判零链，短路时把后项下标改选为 0，再将判零合并。原访问被跳过时仍会读安全的第 0 项，有额外成本。不能把任意副作用、除法和未保护的数组访问提前。
2. 对已有读取且需要在另一个块集中写回的数组地址，在写回时重新生成 GEP，缩短指针存活期。早期宽松版本曾让并查集从 23.59 ms 退到 32.49 ms，因此归档版要求首次调用前至少有两个相关写地址。
3. 13 皇后从 273.38 降到 202.10 ms，随机短路分支从 26.45 降到 5.84 ms。但首条件始终拦截时从 4.46 升到 5.43 ms，几乎总拦截时从 5.05 升到 5.50 ms。保留首个分支能缓解退化，也损失部分收益。未将这些改动放入默认编译器。
