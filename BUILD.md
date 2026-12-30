# 离线构建与核验

在仓库根目录运行。以下示例使用 Lean 4.33.1、Python 3.11 或更新版本（只用标准库）、Bash 及支持符号链接的文件系统。用 `lean --version` 核对实际工具链。下列脚本只使用本地输入。

## 准备依赖

按[来源与版本](SOURCES.md)列出的两个固定快照准备已展开的源码目录，分别置于 `.build/inputs/ptopin/` 和 `.build/inputs/tb1/`。`ptopin/` 下应能直接找到 `Replay.lean` 和 `lake-manifest.json`。如果两个目录位于其他位置，将第一条命令改为 `python3 -B scripts/prepare.py --inputs /path/to/inputs`。

```bash
python3 -B scripts/prepare.py
python3 -B scripts/build-upstream.py --check
```

第一步核验所需源码、重放器和外部库版本清单，提取至 `.build/repos/`。若已提取，用 `python3 -B scripts/prepare.py --check-only` 复核。第二步调用 Lean 解析直接导入并核对上游依赖闭包。

`LIBS` 应为绝对路径列表，指向与[上游锁](scripts/upstream-lock.json)中 `externalRevisions` 匹配、由同版 Lean 编译的外库对象目录，用 `:` 分隔。每个目录内应能直接找到相应的顶层包，例如 `Mathlib/` 或 `YesMetaZFC/`。只列入可信外库目录，避免混入其他工程的对象。若已将外库产物放在 `.build/external/`，可这样设置并构建上游。

```bash
export LIBS="$PWD/.build/external"
python3 -B scripts/build-upstream.py -j 4
```

上游输出在 `.build/upstream/`。若内存不足，减小 `-j`。版本清单和源码摘要无法鉴定外部二进制文件，需信任所用工具链、脚本和外库。

## 验收本地证明

保持同一 `LIBS`，运行

```bash
python3 -B scripts/verify.py -j 2
```

上游构建和本地验收分别要求各自的输出目录为空或尚不存在。重复验收时先移走旧的 `.build/proof/` 和 `.build/verify/`，可保留已核对的上游产物。以命令退出码为准，全部通过时最后一行以 `Verification complete` 开头。

1. 校验 `Proof/` 与 `PROOF.sha256`，核对重放器摘要、上游对象清单和本地直接导入。按实际导入图，用 `-DElab.async=false -DwarningAsError=true` 将全部本地模块编译到 `.build/proof/`。完成后再次核对源码。
2. 逐条审计本地声明，只允许依赖 `propext`、`Classical.choice`、`Quot.sound` 的子集。拒绝本地公理、`unsafe` 和 `partial`。本地重复记录只接受不同模块生成且类型、证明和相关参数一致的同名定理。
3. 将全部本地模块一次交给固定的 `ptopin/Replay.lean`。重放基环境只导入外部依赖。模块数和唯一声明数须与审计吻合，跳过数须为零。
4. 从主定理的类型和证明项递归收集联合依赖闭包，包括用到的上游声明、归纳类型、构造子及递归器规则。逐一核对入口的声明模块与定理身份，从 `mkEmptyEnvironment 0` 重建 `Eq`、`Quot` 和其余闭包，再比对全部类型及可取的值。闭包内拒绝额外公理和任何跳过项。

入口清单见 [`verify.py`](scripts/verify.py) 的 `GROUPS`。其中 `ZeroY.IBMS.first_question` 比较共同标准矩阵的严格初段序型，`ZeroY.IBMS.common_rank_le` 比较生成域字典秩，`ZeroY.IBMS.rank_le` 给出展开秩界。`ZeroY.IBMS.Strict.n2_counterexample` 与 `ZeroY.IBMS.Strict.n2_not_strict` 分别给出反例及其对严格比较的否定。

## 查看证据

`.build/verify/` 保留本次生成的 Lean 检查程序、`compile/` 中的逐模块日志和下列结果。

| 文件 | 内容 |
| --- | --- |
| `audit.log` | 本地声明计数、重复记录、各入口的 `#check` 和 `#print axioms` |
| `replay.log` | 本地联合重放的声明数与完成标记 |
| `closure.log` | 各入口新增的声明数、联合闭包公理、空环境及重放结果 |
| `graph.tsv` | 首次引入该声明的入口、所属模块、类别、名称、类型依赖、值依赖、结构依赖 |
| `records.tsv` | 每个闭包声明及其对应的模块记录，含同名记录 |
| `modules.tsv` | 取证环境的模块名、对象路径、声明数、`unsafe` 或 `partial` 数、公理数 |
| `excluded.tsv` | 取证环境中闭包外的 `unsafe` 或 `partial` 记录 |

各入口共享依赖。`additional=0` 表示该入口及其依赖已计入此前的闭包。空环境重放覆盖列出的入口和它们的依赖，未用到的外库实现不在此范围内。

## 本版核验结果

Lean 4.33.1 重编 202 个本地模块，5,371 条记录对应的 5,365 个不同声明全部通过公理审计和联合重放。`ZeroY.IBMS.first_question`、`ZeroY.IBMS.Price.native_four`、`ZeroY.IBMS.Branch.native`、`ZeroY.IBMS.LocalFreeze.formula`、`ZeroY.IBMS.Ascent.native`、`ZeroY.IBMS.Ascent.path_iff`、`ZeroY.IBMS.Closed.C.descendant`、`ZeroY.IBMS.Deep.identity`、`ZeroY.IBMS.Threshold.native_test`、`ZeroY.IBMS.More.native_closed`、`ZeroY.IBMS.Next.native_rows`、`ZeroY.IBMS.Next.remaining_rows`、`ZeroY.IBMS.Seven.native`、`ZeroY.IBMS.Seven.remaining`、`ZeroY.IBMS.Seven.Generic.uniform_pairs`、`ZeroY.IBMS.Seven.Layers.native_layers`、`ZeroY.IBMS.Seven.Layers.remaining_layers`、`ZeroY.IBMS.Seven.Deep.native_deep`、`ZeroY.IBMS.Seven.Deep.remaining_deep` 等 807 个入口的依赖从空环境重放，共核对 16,543 个类型和 15,493 个完整值，零跳过。所用公理限于 `propext`、`Classical.choice`、`Quot.sound` 的子集。

上游 234 个模块另行复编。单独重放整个上游时，有 29 个由编译器生成的运行时实现不进入内核重放。这些实现都不在上面 807 个入口的依赖闭包内。
