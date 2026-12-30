# P2775 独立全量验证与工程复核报告

日期：2026-12-30  
工作目录：`<local>/pirten-isolated\opencode-gemini\workspace\P2775-Articles`

本报告汇总本轮离线独立全量验证（Lean 4.19.0 591 模块从零重编 + GCC `-O2` C++ 验证与 999 点压力实测）以及 `debug-reviewed/` 目录下最新的手工等价审计、内存峰值分析与输入防护复核结果，作为两篇技术文章（`ALGORITHM.md`、`PROOF-ARTICLE.md`）的数据与引用依据。

---

## 1. 关键源码版本、SHA256 与证据范围对照

| 文件路径 | 字节数 | SHA256（原始字节） | 定位与证据范围 |
|---|---:|---|---|
| `verified-591/FriendInitialized.cpp`（与 `validation/solver.cpp` 一致，428 行） | —（428 行） | `89655edc36323ca6d7c15bcd9c68658bd281ec320d4c9ffc839f4a1ca7f4d38c` | **冻结形式化对应版**：在原 proof9 源码基础上仅将 `Row::v[9]` 零初始化为 `Label v[9]{};`。对应 Lean 591 模块源级数学模型与合同；本轮完成 591/591 从零重编与 C++ 全量验证。**已知工程风险**：合法大树最坏实测可超过 125 MiB（如 `comb-273-378-105-1.in` 约 144.7 MiB），且无输入异常防护。 |
| `debug-reviewed/P2775-debug-fixed.cpp` | 22,958 | `e66fe65c9c5a9226b7581740bc54430940c378e4a7ea1fac0a3ee7c997e3ef02` | **低内存重构版（无输入规范化）**：采用分块页式 `Layer`、`where` 条带、后缀松弛与试算上界。Astra 在 `DEBUG-REPORT.md` 中给出相对冻结数学 DP 的手工等价审计，以及在 64 位 GCC 16.2 / libstdc++ 布局下合法树动态分配峰值 $\le 75{,}995{,}828\text{ B}$（约 72.48 MiB）的条件性证明。**未获 Lean 形式化验证**；在用户反馈的实际评测中 #4/#5/#6 仍报 MLE（且自造重复邻接 5 点例即可达到 134.3 MiB）。 |
| `debug-reviewed/P2775-debug-parser-safe.cpp` | 25,619 | `2778e252668ff9a6b599e8804fb22a7bade1567f16047fa412ab5cf1cd88332e` | **当前建议工程候选版**：第 1–575 行与 `P2775-debug-fixed.cpp` 逐字节一致，在此基础上恢复并整合输入校验、无向边去重与去自环、起点连通分量提取与重标号、合法树边数校验以及小规模 `exactSmall` 棋盘 BFS 分流。**未获 Lean 形式化验证**，正确性与内存边界依赖手工审计与本地实测；**尚未获得官方平台 AC**。 |
| `P2775-pirten-r6-submit.cpp` | — | `15e9a0a1fa795043d2ab3d932e2e983ecaa103602ea4bb44ce1a0562375a7a36` | **实验加速对照版（Pirten r6）**：引入更强剪枝与试算策略，仅作性能实验对照，未完成逐条独立数学审计，也未纳入 Lean 形式化。 |
| `debug-reviewed/P2775-strict-input-diagnostic.cpp` | — | — | **仅输入诊断工具**：遇重复边、非对称邻接、自环、越界、截断、起点占据冲突、非树或尾随输入时抛出异常（RE）。仅用于排查输入异常，**不作为正式算法提交推荐**。 |

> 说明：本轮验证未修改任何正式源码或 Lean 证明文件。

---

## 2. 验证组一：Lean 4.19.0 + Std 从零全量重编 591 模块

- **执行脚本**：`verify-lean.ps1`（经 `start-validation.ps1` 启动，原 PID `30036`）
- **工具链版本**：`Lean (version 4.19.0, x86_64-w64-windows-gnu, commit 6caaee842e94, Release)`（来自 `validation/lean-build.log` 第 2 行）
- **最终状态**：`validation/lean-status.txt` 为 `PASS 591/591; final axioms checked`
- **构建方式**：从无 `.olean` 的 `verified-591/` 源码目录按 `verified-591/MODULES.txt` 全部 591 个模块顺序从零编译（区别于 `verified-591/READ-FIRST-FINAL-SCOPE.md` 所记录的历史阶段 591 模块增量复编；二者分别对应历史增量验收与本轮全量从零重编）。
- **日志核对**（`validation/lean-build.log`，共 3,262 行）：
  - 第 1 行：`START 591 modules`
  - 第 3259 行：`PASS 591/591 DotLast574Joint`
  - 全文件检索 `FAIL` 与 `sorryAx` 均为 **0 命中**。
- **最终总定理公理审计**（脚本自动生成 `verified-591/ArticleFinalAxioms.lean` 并编译检查，`lean-build.log` 第 3260–3262 行）：
  ```text
  'P2775Temporal.Scan.FinalIntegration.verified_final_observed_witness' depends on axioms: [propext,
   Classical.choice,
   Quot.sound]
  ```
  仅依赖 Lean 标准公理 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx` 或自定义公理。

### 形式化覆盖与信任边界（核对 `READ-FIRST-FINAL-SCOPE.md`、`DOT-SOURCE-OBSERVATION-SCOPE.md`、`branch-Coverage/BRANCH-HANDOFF.md`、`branch-Contracts/BRANCH-HANDOFF.md`）

1. **已由 Lean 证明的对象**：底层树上单机器人移动数学问题的精确最小总步数 / 无解判定、源级数学执行模型结果与返回码、安全性质、所有权与生命周期记账、库合同（`FinalRushBill.Library` 且给出非空数学见证 `witnessLibrary`）下的抽象操作计数上界 `< 28825920241 * cube I.n`（即 $O(n^3)$）、逻辑单元空间 $O(n^2)$，以及修复 `FriendInitialized.cpp` 第 342 行 `line[i]` 观察缺口后的轨迹擦除投影（`AuditSetupObserver.source_observed_view`）。
2. **未由 Lean 证明的信任边界**：
   - 不是完整的 ISO C++ 可执行语义形式化，不证明实际 GCC 编译器、libstdc++ / MinGW-UCRT 二进制、异常或分配器行为；
   - 源程序到数学模型的转译以及普通 STL 容器操作语义属于人工审计/合同前提，而非机械证明；
   - 部分源码区域（如 `firstLog`、`setup`、`entries`）在观察轨迹中仍呈压缩块形式，第 342 行修补仅针对已定位的具体缺口；
   - `P2775-debug-fixed.cpp`、`P2775-debug-parser-safe.cpp` 与 `P2775-pirten-r6-submit.cpp` 均不在 591 模块 Lean 证明覆盖范围内；
   - 任何本地验证均不构成官方评测平台 AC 证明。

---

## 3. 验证组二：纯 GCC `-std=c++17 -O2` 参考测试与 999 点压力

- **执行脚本**：`verify-cpp.ps1`（经 `start-validation.ps1` 启动，原 PID `19984`），另加独立原生重定向压力日志 `validation/stress-verified.log`。
- **编译器版本**：`g++.exe (MinGW-W64 x86_64-ucrt-posix-seh, built by Brecht Sanders, r3) 16.2.0`（纯 `-std=c++17 -O2`）
- **状态文件**：`validation/cpp-status.txt` 为 `PASS`

### 3.1 正确性回归（`validation/cpp-check.log`，对 `validation/solver.cpp` = `FriendInitialized.cpp`）

| 测试集 | 规模与基准 | 实际结果 | 附带观测计数 |
|---|---|---|---:|
| `all 10` | $n \le 10$ 全部非同构树（106 棵 10 点树，累计 1–10 点共 201 棵树），对比真实棋盘 BFS 与未压缩 `full=true` DP | **6,633,117 / 6,633,117 全部一致**（无解 860,170 组） | `corridor calls=2,724,996`，`dropped by gap=0` |
| `random 50000` | 随机 $n \in [5, 13]$，8 类树型，对比真实棋盘 BFS 与 `full=true` DP（`seed=277509`） | **50,000 / 50,000 全部一致**（无解 22,972 组） | `corridor calls=35,823`，`dropped by gap=0` |
| `medium 5000` | 随机 $n \in [14, 36]$，对比未压缩 `full=true` DP（`seed=277509`） | **5,000 / 5,000 全部一致**（无解 1,437 组） | `corridor calls=5,981`，`dropped by gap=11,649` |
| `target 2000` | 定向 $n \in [24, 44]$ 易触发 9 标签价差剪枝结构，对比未压缩 `full=true` DP | **2,000 / 2,000 全部一致**（无解 6 组） | `corridor calls=8,624`，`dropped by gap=292,282` |

> 说明：四组测试可能有随机/小规模重合，不简单相加宣称“独立样本总数”。`target 2000` 中明确触发了 292,282 次 9 标签价差丢弃且与未压缩 DP 完全一致。

### 3.2 999 点压力实测（以 `validation/stress-verified.log` 为准）

> **日志有效性说明**：`validation/cpp-check.log` 末尾第 27–41 行因原 PowerShell `Get-Content | .\verify-solver.exe` 管道方式导致全部 15 项 `output=` 为空，**不计入有效压力输出**。以下全部以原生 stdin 重定向并校验精确输出的 `validation/stress-verified.log` 为准（运行程序为纯 `-O2` 编译的 `FriendInitialized.cpp`）：

| 压力输入文件 | 实测耗时（ms） | 精确输出 |
|---|---:|---:|
| `extra-999-299-233-0.in` | 901 | `31755` |
| `extra-999-299-233-1.in` | 969 | `29597` |
| `extra-999-333-221-0.in` | 486 | `39073` |
| `extra-999-333-221-1.in` | 544 | `36319` |
| `perf-comb-999.in` | 809 | `916` |
| `perf-cube-999.in` | 294 | `52961` |
| `perf-dense-999.in` | 290 | `22405` |
| `perf-fan-999.in` | 567 | `20700` |
| `perf-fork-999.in` | 464 | `51206` |
| `perf-late-999.in` | 329 | `53212` |
| `perf-many-999.in` | 207 | `50781` |
| `perf-path-999.in` | 160 | `No solution!` |
| `perf-probe-999.in` | 108 | `5` |
| `perf-star-999.in` | 117 | `5` |
| `perf-twins-999.in` | 250 | `66346` |

---

## 4. `debug-reviewed/` 内存复核、输入防护与未解现象汇总

以下结论均直接核对自 `debug-reviewed/DEBUG-REPORT.md`、`debug-reviewed/DEBUG-PARSER-REPORT.md` 及 `debug-reviewed/logs/` 下的原始日志：

1. **旧版冻结实现（`FriendInitialized.cpp`）在合法大树上的真实内存峰值**（`DEBUG-REPORT.md` 第 1 节）：
   - 在合法 999 点例 `comb-273-378-105-1.in` 上，冻结版无限预算轮在切口 261–262 出现 525,010 行（`sizeof(Row)=88 B`）与 1,706,808 个平铺 `cur` 状态，扩容瞬间直接分配约 196.8 MB，Windows `peakWS=144.703 MiB`，耗时 110.49 s；
   - 低内存重构候选（`P2775-debug-fixed.cpp`）在同一输入上实测 `peakWS=6.102 MiB`、耗时 `0.0397 s`、`maxRows=18`、`pages=1+1`，答案同为 `32042`（`logs/suite.log` 第 41–45 行）。
2. **低内存版在合法树上的条件性内存上界**（`DEBUG-REPORT.md` 第 5 节与 `logs/review-capacity.log`）：
   - 条带宽度满足 $x_0 + k \le \lfloor (3n+4)/4 \rfloor$（$n=999$ 时 $W=751$）、$k \le \lfloor (n+2)/2 \rfloor \le 500$，单层不同键数严格上界为 $502{,}002$；
   - 在 64 位 GCC 16.2 / libstdc++ 布局（`sizeof(Row)=64 B`、每页 1024 行）与翻倍扩容模型下，程序直接持有的动态分配保守上界（含不同时出现项叠加）为 **$75{,}995{,}828\text{ B} \approx 72.48\text{ MiB}$**；
   - 79 份测试套件 `logs/suite.log` 中，耗时最长的 `mixed-01.in` 实测 `0.2863 s`、`maxRows=3,203`、`maxLabels=7,872`、`pages=3+4`、`peakLive=1,874,668 B`、`peakWS=6.008 MiB`；高频分配例 `logs/parser-churn.log` 记录 132,631 次 C++ 分配请求、累计 151,412,060 B、同时存活峰值仅 268,804 B、`peakWS=4.918 MiB`。
   - **重要界定**：上述 72.48 MiB 是依赖特定 ABI/容器扩容模型的动态分配上界，不自动等于未知 Linux 评测机的整进程 RSS 上界。
3. **输入异常复现与防护版改进**（`DEBUG-PARSER-REPORT.md` 第 1–5 节与 `logs/parser-diagnose.log`、`logs/parser-wa-probe.log`、`logs/verify-exact-two.log`）：
   - **5 点自造重复邻接例**（物理链 0–1–2–3–4，后三条边各列 224 次）：无防护版 `P2775-debug-fixed.cpp` 因 `collect` 指数重复遍历，峰值飙升至 `peakWS=134.293 MiB`；输入防护版 `P2775-debug-parser-safe.cpp` 归一化后仅 `4.758 MiB`（`0.0113 s`），均输出 `2`。
   - **4 点自造重复末边例**（`4 0 2`，末边 2–3 列两次）：物理树无解；无防护版把点 3 重复计作两份空点供应，错误输出 `5`；防护版与物理棋盘 BFS 一致输出 `No solution!`。
   - **答案为 2 的充要条件核对**（`logs/verify-exact-two.log`）：在合法树上答案为 2 当且仅当（a）$D=2$ 且路径上中间点与终点均空，或（b）$D=1$、终点有障碍且存在除起点外另至少一个空邻点（实际可一滑障碍、一步到位）；11,000 组针对性合法用例（相邻 5,500 组 + 距离 2 5,500 组）在三份求解器上全部一致。
   - **外部评测现象的谨慎边界**：用户反馈的评测中，`P2775-debug-fixed.cpp` 出现 #1/#2 AC、#3 WA（读 4 期望 2）、#4/#5/#6 MLE；而严格输入诊断版 `P2775-strict-input-diagnostic.cpp`（见 `logs/strict-input-check.log` 的 8 类 RE 触发测试）使 #4/#5/#6 由 MLE 变为 RE、#1/#2 AC、#3 仍 WA。这些现象提示可能存在输入异常或尚未查明的其他语义/实现差异，但**上述自造测试不是隐藏评测数据，不能据此宣称官方数据已被证明错误**；当前亦**尚未获得官方 AC**。

---

## 5. 待复核项与后续边界

1. **官方评测与 #3 WA**：尚未复现任何合法规范树输入能使已验证模型与棋盘 BFS 产生分歧；#3 WA（输出 4 期望 2）的根因仍未定（需合法公开输入或提交源/题面核对，不可靠猜测隐藏数据特判）。
2. **形式化与工程候选的差距**：`P2775-debug-parser-safe.cpp` 的后缀松弛、跨行支配、条带页式存储、试算上界、输入去重/分量筛查与 `exactSmall` 分流均基于手工审计与本地实测，尚未纳入 Lean 591 模块证明。
3. **运算量统计口径**：现有 `logs/suite.log`、`logs/parser-churn.log`、`validation/stress-verified.log` 已提供充分的实测状态数、行/页数、分配次数、耗时与存活内存数据；文章中的 $n=999$ 运算量估算将明确区分“严格保守代数上界”、“实用结构估计”和“本地实测数据”，不把 $O(n^3)$ 阶数或 Lean 的抽象事件上界系数 $28{,}825{,}920{,}241\,n^3$ 混同为实际 CPU 指令数。
