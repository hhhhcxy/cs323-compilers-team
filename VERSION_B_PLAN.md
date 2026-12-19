# P6 Version B 优化计划与接手记录

## 第八次提交已通过

G031 于 2026 年 12 月 19 日 07:46:44 UTC 提交 Version B，OJ 返回 100 分 Accepted，正确性 50/50，五项各通过 10/10。B01 达到 21.9854×，B02 和 B05 排名第一。详见[五项正式成绩与策略复盘](OPTIMIZATIONS.md#round-8)。

本轮回执记录当日 2/3、累计 8/10、总剩余 2、错误 0。该记录只反映提交当时的额度。后续以 [Version B 原包](team-tests/p6/version-b/version-b.zip) 为回退基线，Version A 仅供实验对照。

## 原计划与基线

p6 的 600e7dd 已含 ColumnPack、AdjacentScan。Version A 还含未提交的动态取模保护。第七轮参考 af33cfb，实际 ZIP 哈希未知。第七轮 B01~B05 分别为 2.4998×、10.5653×、1.8150×、1.9051×、10.3832×。B01 第四至五轮涨 31.86%，之后基本持平。跨行只读循环展开能解释这种走势，但隐藏题仍未知。

原定目标为 B01 先到 3×，争取 10×。团队选择在保证正确性的前提下扩大适用范围，记录其他程序的回退。第八次正式成绩已超过两档目标。

## 进度与顺序

- [x] 保存 A 和三个独立原型到 team-tests/p6/version-b/。version-a.zip 是完整提交源码，SHA-256 为 b148dfe1657d7360474eb7581d2189fcd48c1fc02d128e3b1ec70b74f277dd76，未上 OJ。version-a.patch 用于在 600e7dd 恢复动态取模及测试。B01-options.zip 内含初始实验程序、数据和复现说明，独立补丁相对 A，勿在 B 上重复应用。
- [x] P0 双外层状态，放行列号和两个状态，普通换序仍限两个 Phi。
- [x] P0 自动转置，复制函数后比较两种布局，支持矩形、局部、多读写。禁止地址逃逸、不可分析别名及不合法下标改写。限制试编次数。
- [x] P1 内层最多四个独立归约，支持不变偏移、非零起点、闭区间，用 i64 防回绕。尾部重叠只提交新列，保留标量出口。
- [x] P2 最值与位置分两次归约，保证并列和无命中语义。逆向前缀交换与固定地址交换，要求无额外读写。
- [x] 验收与打包。各模块独立开关，全关恢复 A。先对照 C 与 opt-19，再固定核心用种子 41、67，各 7 轮 CPU 时间中位数对照第七版、A、B 及独立模块。目标至少一类两个种子均提速 20%。运行 make test、compare.py --verify、B01 专项、双状态、布局及两种 ISA。验证 ZIP 文件清单、哈希及隔离重建。

## 提交包和本地实验

第八次归档 [version-b.zip](team-tests/p6/version-b/version-b.zip) 与提交前审查的根目录 `submission.zip` 逐字节一致，SHA-256 为 `eed35eaba8a8e6f23ead93a4f0965dd31e8135a5599f20a4c15a29cbbcc4d4d9`。只含 Splc.g4 和 46 个 Java 文件。已用 600e7dd 的独立框架执行 oj-compile.sh，源码逐文件比对一致，公开样例通过。重新打包可能因 ZIP 时间戳改变哈希。保留 [A 包](team-tests/p6/version-b/version-a.zip) 和提交回执对应的历史包，勿将 B01-options.zip 当作提交包。

在 Linux CPU 2 上轮换顺序，clang-19 -O0，参考 C 加 -fwrapv，两个种子各取 7 轮子进程 CPU 时间中位数。表中为 B 相对 A 耗时下降百分比，越高越好。每行以代表用例命名，组合收益包含其他同时触发的优化。完整的第七版、A、B、各单开版本及 C 耗时见 [version-b.csv](team-tests/p6/version-b/version-b.csv)。Single 只开该行对应开关，其他七项关闭。

| 用例 | 主要路径与独立开关 | 种子 41 | 种子 67 |
|---|---|---:|---:|
| argcol | 双外层状态 `P6_COLUMN_DUAL` | 83.41% | 83.79% |
| carry | 自动转置 `P6_TRANSPOSE` | 74.98% | 74.77% |
| paired | 多归约 `P6_COLUMN_MULTI` | 84.39% | 85.33% |
| offset | 偏移及闭区间 `P6_COLUMN_OFFSET` | 84.13% | 82.54% |
| plain | 尾部重叠 `P6_COLUMN_TAIL` | 14.54% | 18.11% |
| argpoint | 最值与位置 `P6_ARGMIN` | 61.22% | 59.37% |
| reverse | 逆向前缀交换 `P6_REVERSE_SCAN` | 46.15% | 46.36% |
| exchange | 固定位置交换 `P6_FIXED_SWAP` | 62.67% | 59.17% |

14 个专项程序有 12 个在两个种子上均达到耗时下降 20% 的目标。plain 和 eachmod 的收益较小。额外 70 个通用程序的 B 与 A 最终 IR 逐字节一致。84 个程序均核对了两个种子的 C 输出，八项全关时 IR 与 A 逐字节一致。隐藏 B01 的源码、规模和数据分布未知，不能将这些结果换算成 OJ 分数。

### 压力测试与已知回退

[stress.csv](team-tests/p6/version-b/stress.csv) 另测 8 个程序。已排序数据上，逆向和固定位置交换均有提速。把短矩阵点积重复 20,000 次时，21 列耗时增加 3.81% 和 4.87%，33 列增加 13.75% 和 15.87%。这两种长度最后只余 5 列和 1 列，无须重叠复算，仍需执行新路径的控制逻辑。单开尾部优化也能复现回退。32 列则节省 53.87% 和 49.97%。按团队的激进偏好保留默认开启。若实际成绩显示短循环回退，优先试关 `P6_COLUMN_TAIL`，保留另外七项。[每轮 CPU 时间](team-tests/p6/version-b/timings.json) 以毫秒为单位，按程序名和种子索引。

## 源码入口与限制

- [LoopInterchange](src/main/java/impl/opt/loop/LoopInterchange.java) 保留旧换序入口，新增结构交给 [ColumnPack](src/main/java/impl/opt/loop/ColumnPack.java)。内层不能依赖外层串行状态，允许最多四个 i32 归约。偏移限列号加减循环不变量，检查有符号回绕。剩余 6 至 16 列时复算一段只读数据，跳过已经提交的列，保留原标量出口。运行时模数为非正值时沿用原循环。
- [TransposeTrial](src/main/java/impl/opt/loop/TransposeTrial.java) 处理同一函数中直接访问的局部或全局二维 int 数组。依据循环嵌套和读写方向打分，最多考察 12 个数组，每函数至多试编一个副本，达到 150 块或超过 2400 条指令时跳过。同步交换数组类型和所有下标。宽度下降则放弃，同宽允许高分候选。依赖 SPL 合法下标，不能静态证明所有输入的动态下标范围。拒绝明显越界常量、跨函数共享和地址逃逸。
- [ArgExtremum](src/main/java/impl/opt/loop/ArgExtremum.java) 只拆只读搜索，先求最值，再找匹配下标。严格比较取首个，非严格取末个，未更新保留初始位置。额外读一遍数据，受缓存和向量化效果影响。
- [AdjacentScan](src/main/java/impl/opt/loop/AdjacentScan.java) 处理逆向相邻和正向固定位置交换。固定位置在扫描区间内时走原循环。额外写入和不匹配的更新不触发。

## 复测

要求本地历史含 af33cfb、600e7dd、e56bd8f 和 p5-final。在支持两种 ISA 的课程 VM，仓库根目录执行以下命令。按本机安装位置调整 ANTLR_JAR，若无 CPU 2 可省略 --cpu 2。

```bash
export ANTLR_JAR="$HOME/CS323-Compilers-2026F-Projects/libs/antlr-4.13.2-complete.jar"
make test
python3 team-tests/p6/compare.py --verify
repo="$PWD"
(cd "$(mktemp -d)" && python3 "$repo/team-tests/p6/b01_edges.py" "$repo")
python3 team-tests/p6/version-b/measure.py --suite --cpu 2
python3 team-tests/p6/version-b/measure.py --stress --cpu 2
```

make test 及 682 组常规对照通过。B 的隔离重建版在 AVX2 和 AVX-512 均通过 opt-19 验证及 10,831 组专项输入，含 2,310 组双状态，另有 576 组矩阵输入与 A 和 C 对照通过。measure.py 首行打印工作目录，内含 medians.csv 和各轮 JSON。它用当前 target/project.jar 和独立构建的历史版本，源码变动后先 make build。

提交前还用隔离重建的 JAR 通过 `CASES N` 协议核对同源 C 的输出。84 个通用及专项程序覆盖 420 组输入，34 个组合与边界程序覆盖 3,400 组，11 个布局程序覆盖 1,100 组，共 129 个程序、4,920 组输入。它们属于本地审查，与 OJ 的 50 组正确性测试分别统计。

## 交接与回退

本地通过将表中的环境变量置为 0 关闭单项，例如 `P6_TRANSPOSE=0 java ...`。这些变量在编译 SPL 时读取。打包时的环境不会写入 ZIP。需要提交关闭某项的版本时，在 [LoopOptions](src/main/java/impl/opt/loop/LoopOptions.java) 把相应默认值改为 false，重跑对应输出检查并重新打包。专项脚本的路径断言按八项全开编写。

继续实验时保留 B 原包，优先用独立开关分析差异。每次改变组合都要重新核对输出、IR 与计时。若需恢复本轮提交，可直接取归档 ZIP 并用 `sha256sum team-tests/p6/version-b/version-b.zip` 核对上文哈希。仅在隔离目录运行带 ZIP 的 `oj-compile.sh`，它会替换 impl 目录。
