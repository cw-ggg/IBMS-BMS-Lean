# IBMS-BMS-Lean 的源码与离线复建

[上游锁](scripts/upstream-lock.json) 记录 Lean 4.33.1 下所需的 234 个上游模块。每项给出快照内路径、源码原始字节的 SHA-256 和 Lean 解析的直接导入（含隐式 `Init`，按首次出现顺序去重）。`rootOptions` 给出各源码根的编译选项。

| 输入目录 | 公开快照 | 模块 |
| --- | --- | ---: |
| `ptopin/` | [Phyrion1343/WO-PTO-Lean · b4dc2463930f30eea58652e6055ad94e9380e1be](https://github.com/Phyrion1343/WO-PTO-Lean/tree/b4dc2463930f30eea58652e6055ad94e9380e1be) | 44 |
| `tb1/` | [Phyrion1343/TBMS-1Y-Lean · be6ab829f27091d9d98b2e09d3d5532cc7a159e2](https://github.com/Phyrion1343/TBMS-1Y-Lean/tree/be6ab829f27091d9d98b2e09d3d5532cc7a159e2) | 190 |

`Proof/` 直接使用 `ptopin` 的 `ZeroY.Dynamics.Prefix`、`ZeroY.Expansion.Conjugacy`、`ZeroY.Forest.Blocker`、`ZeroY.Forest.Stack` 和 `ZeroY.Structural.ExpansionParents`，以及 `tb1` 的 `ZeroYNormalization.Rank`。从这五个入口递归展开得到锁内全部模块，共 284 条内部依赖。`tb1/formalization/Normalization/ZeroYNormalization/` 取 `Bridge`、`Expansion`、`Generated` 和 `Rank`，另外 186 项来自同一快照的 `research/bms-levels-review/`，包括 `BMVerified` 及其依赖。`Proof/` 还直接导入 `Mathlib.Data.Finset.Max` 与 `Mathlib.Data.Finset.Sort`。

## 输入与信任范围

准备好上表两份已展开的快照和同版外库产物。快照分别放在 `.build/inputs/ptopin/` 和 `.build/inputs/tb1/`，例如 `.build/inputs/ptopin/Replay.lean` 应直接可读。上游作品沿用各自的许可。[准备脚本](scripts/prepare.py) 只提取锁内源码、`ptopin/Replay.lean` 和 `ptopin/lake-manifest.json`，共 236 个文件。它按内容摘要核对所用文件，未用的文件可以缺省。两个脚本均不下载文件。

`externalRevisions` 完整记录上述清单的 11 个提交，其中 mathlib 为 `eba3d887fc52c98627f4b81507c0efc3096e91b9`，YesMetaZFC 为 `bae7e3d741f24a56d80da9b99c1345562cd10c2d`。本项目只需以下九个外库命名空间的相关产物。

```text
Mathlib  YesMetaZFC  Aesop  Batteries  ImportGraph  LeanSearchClient  Plausible  ProofWidgets  Qq
```

`LIBS` 是这些外库编译目录的绝对路径列表，目录下应直接有 `Mathlib/` 等，以冒号分隔。请使用与清单及 Lean 版本相符的可信产物，目录中勿混入本项目或其他项目的旧证明。脚本核对外库清单的文件摘要和提交号，无法从 `.olean` 反推实际提交。工具链和外库产物须另行信任。

## 在仓库根目录执行

以下示例使用 Bash、Python 3.11 或更新版本、Lean 4.33.1 和支持符号链接的文件系统，假定已将同版外库产物放在 `.build/external/`。

```bash
set -euo pipefail
unset LEAN_PATH LEAN_SRC_PATH
export LIBS="$PWD/.build/external"
python3 -B scripts/prepare.py
python3 -B scripts/build-upstream.py --check
python3 -B scripts/build-upstream.py -j 4
sha256sum -c --quiet PROOF.sha256
python3 -B scripts/verify.py -j 2
```

输入目录另有位置时，用 `python3 -B scripts/prepare.py --inputs "$INPUTS"` 指定含 `ptopin/` 和 `tb1/` 的目录。已有 `.build/repos/` 时，改用 `python3 -B scripts/prepare.py --check-only`。两个脚本都可用 `--repos` 指定待核验的源码目录。

[上游编译脚本](scripts/build-upstream.py) 的 `--check` 重新核对源码，以 `lean --deps-json` 验证导入、无环性和入口闭包。加 `--list` 可打印模块清单。编译时只向 Lean 暴露新产物和上述外库，输出目录 `.build/upstream/` 须为空或尚不存在。成功后 `upstream-modules.txt` 列出全部模块。`--target ZeroY.Syntax --out .build/sample` 可单独试编一个目标及其依赖。最后的 [验证脚本](scripts/verify.py) 负责本地证明的严编、审计和重放。
