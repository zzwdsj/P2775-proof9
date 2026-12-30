# P2775-proof9 公开勘误与复核记录

2026-12-30 · 独立副本，离线核验

**主要结论。** [13 点树](validation/historical.in)的最优解必须用首前探。禁止首前探仍能到达，最少步数从 42 增到 44。原文的无解论证有误。此次核验未发现主算法在合法输入上的反例。591 个 Lean 源文件、原始清单及已有求解器均未改动。

感谢 **chen_zhe** 指出匹配计费、在线压缩和空间证书引用问题，感谢 **kevinZ99** 指出命题 3.1 的反例并提出可行性构造。感谢 [**qwertim**](https://www.luogu.com.cn/user/780539) 提供第三份独立审查报告。

## 逐项判定

| 项目 | 判定与依据 | 修订位置 |
|---|---|---|
| 任意匹配取等 | 原说法错误。单边贡献 $p+q\ge\lvert p-q\rvert$。四点链交叉配对花 4，净流下界 2，顺序配对花 2。预留同投影直配后，余项可按投影顺序配对取等。 | [算法篇](ALGORITHM.md) §5.3、[证明篇](PROOF-ARTICLE.md) §§1.2、7.2、[简明证明](PROOF.md) §6.2 |
| 活跃行中间最低价 | 单调性错误。$k=5$ 时 $(3,9)$ 删除 $(2,10)$ 后中间组为空。`cap=100` 时活跃值由 10 升到 100，历史值仍为 10。每个历史项始终有活跃代表，代表可以在边界。 | 算法篇 §6.1、证明篇 §8.1、简明证明 §7.1、[工程审计](debug-reviewed/DEBUG-REPORT.md)的同行九标签论证 |
| 空间证书 | 原引交接文件缺失。[peak](verified-591/FinalIntegrationSpace.lean) 覆盖批次边界与瞬时容量，[source_certificate](verified-591/CostFinalCertificate.lean) 同时给出内层费用和逻辑单元界。[总定理](verified-591/DotFinalObservedWitness.lean) 顶层明列 `caseSpend` 的三次界，空间界还需看 [branch_eq 与 Projected](verified-591/FinalIntegrationResult.lean)。 | 证明篇 §10，区分抽象计费、空间单元和进程内存 |
| 13 点反例 | 原证明漏掉机器人先往后再换枝的动作。无限制、禁止开头两次机器人移动为 $4\to3\to4$、全程禁止机器人 $3\to4$ 的原状态 BFS 最短距离依次为 42、44、44。 | 证明篇摘要和 §3.1、算法篇 §2.1、简明证明 §2、[README](README.md) |
| 可行性扩展 | 手工证明成立。每次八步调配使后枝正盈余总和减一，恢复前方根的真空位。固定机器人逐分量恢复完整棋盘。无需调配时只删去两步机器人移动，再处理新开头。此构造不保证费用，也未加入 Lean。 | 证明篇 §3.1，附逐步棋盘表。最优轨迹规范形不变 |
| 起点冲突 | 差异属实，属于非法初态。`Board` 允许表示该标记，`InputTree.within` 要求起点无障碍，冻结版拒绝冲突。防护版先置 `h[s]=1` 再判断同点，清洗行为在证明范围外。 | [输入防护审查](debug-reviewed/DEBUG-PARSER-REPORT.md) §2、算法篇 §9.3、证明篇 §10.3、README |
| 入口运算量 | 原经验估计不能作最坏上限。复核给定树族的循环边界和早退条件，得到 $m(m-1)(m+7)/3$ 次调用的子集下界，配合上界得最坏入口枚举 $\Theta(n^3)$。 | 算法篇 §§8.1–8.2，含完整构造与求和 |

入口树族及下界来自 Root 提供的构造，本轮独立生成并计数。另将简明证明 §7.3 的三轮预算示例与冻结版至多九轮的实际策略分开。输入防护报告中缺少原始附件的历史链接已改为文件名或现存日志。本文的 13 点例与 [2009 年资料勘误](PUBLIC-ORIGINAL-DATA-AUDIT.md) 中的 19 点例是两组不同输入。

## 本次实际运行

在仓库根目录使用 Python 3、MinGW-w64 GCC 16.2.0 和本地 Lean 4.19.0 + Std。示例如下，`g++` 和相应版本的 `lean` 需在 PATH，或分别用 `CXX`、`LEAN` 指定本地可执行文件。定向脚本只在 `build/` 下生成临时文件。旧脚本 `verify.py --cpp` 使用系统临时目录，本次把它也指向仓库内。

~~~bat
if not exist build mkdir build
set "TMPDIR=%CD%\build"
set "TMP=%CD%\build"
set "TEMP=%CD%\build"
python -I -B verify.py --hash
python -I -B validation\errata\run.py
python -I -B validation\errata\lean_check.py
python -I -B -u verify.py --cpp
python -I -B validation\errata\docs.py
~~~

### 匹配、行插入、原棋盘和输入

[运行脚本](validation/errata/run.py) 用 `g++ -std=c++17 -O2` 编译[独立检查程序](validation/errata/check.cpp)、两份原版求解器，以及只在临时副本上加计数器的工程版。[完整输出](validation/errata/checks.log)含三份 C++ 的 SHA256。

- `PASS all 591 Lean module hashes and frozen C++ SHA256`。FriendInitialized.cpp 的 SHA256 为 `89655edc36323ca6d7c15bcd9c68658bd281ec320d4c9ffc839f4a1ca7f4d38c`。
- 匹配实算为 `crossed=4 net=2 ordered=2`。直接调用两份 `Row::add` 均只留下 `[(3,9)]`。检查器按 100 作为空组默认值读取行，C++ 内部仍用原来的 `INF`。
- BFS 独立枚举机器人、真空位掩码、前缀自动机的全部合法单步，不调用 DP 也不假设规范形。三次首次出队到达目标时累计出队数为 6,924、6,937、6,923。两条见证逐步检查物体、边、真空位和禁令。前 11 步与 13 步后都得到机器人在 7、真空位为 {0,4,6,8,9}，接相同 31 步到达目标。八步调配另在四点星形树上回放。
- 直接调用两个核心 DP 处理第 1 组均为 42。分别启动两个原版可执行程序，分组输入 `historical.in` 后均得到 42 和 17。单点和两点边的非法起点均被冻结版拒绝，防护版依次为 0、1。合法对照均为 0、1。

### 计数与实测

下表均为 999 点。列出的 `offer` 调用次数在过滤前统计，每份输入另用未插桩的原版防护程序运行五次，计时包含进程启动和管道读写。两版输出逐次相符。计数与用时分开测量，大例未做完整棋盘 BFS。

| 后方构造 | 前方堵链 | 全部调用 | 输出 | 原版中位数 |
|---|---:|---:|---:|---:|
| 两臂各 332，一空一堵 | 333 | 13,735,841 | 111232 | 80.01 ms |
| 114 点空链后接 238 空、262 堵，另有 34 空 | 349 | 83,001,887 | 111478 | 397.50 ms |
| 114 点空链后接 262 空、238 堵，另有 34 空 | 349 | 87,954,675 | 111478 | 475.91 ms |

每例首前方点另挂一片空叶。第一例的前探、两臂且 `r=z=NONE` 子集实测 12,417,796 次，与求和相等。以上只反映给定输入与本机环境，不给出绝对最大常数或评测时限保证。

### 定向复编与快速回归

- [定向 Lean 脚本](validation/errata/lean_check.py) 从无预编译文件的目录重建 `LineMatch` 和 `RowHistory` 的依赖闭包。[本轮日志](validation/errata/lean.log) 到 `PASS 194/194 RowHistory`。对 `line_lower`、`line_reserve`、`Represents.trans`、`Keeps.trans`、`RowOK.add`、`RowOK.stream`、`compress_spec` 执行 `#print axioms`，只出现 `propext`、`Classical.choice`、`Quot.sound` 的子集。直接 `#eval` 依次为 `10`、`[(3, 9)]`、`100`。本次对成本、空间和最终总定理核读源码，没有复编这些后段模块或重新检查总定理公理。公开版既有的 [591/591 日志](validation/lean-build.log) 单独保留。
- [快速回归日志](validation/errata/quick.log) 的 $n\le6$ 全非同构树累计 8,413 次查询，另有 100 随机 BFS、100 中型和 100 定向比较。中型和定向比较的是冻结版压缩与全表模式。两份 999 点输入的两版输出分别一致为 31755、29597。末行为 `PASS independent C++ checks`。未跑 `--full`。
- [文档核对](validation/errata/docs.py) 检查本地 Markdown 文件链接、两段内嵌 C++ 与原文件、见证步骤及 Lean 文件清单，不访问外部链接。

## 第三方报告和待核事项

- chen_zhe 报告独立运行 Lean 通过。kevinZ99 报告穷举 $n\le11$ 的 436 棵非同构无根树、所有有序起终点与合法障碍分布，共 35,750,557 个查询，直接调用冻结和工程核心 DP，未发现错误。这些规模均为反馈者报告。
- [**qwertim**](https://www.luogu.com.cn/user/780539) 的独立审查报告复编前 43 个模块、核对 591 个模块哈希并运行回归和 BFS，未发现合法输入反例。这里只记录所报告的范围。
- 公开副本未附相关论文原文。本轮未联网核验书目。按审查提供的线索，1996 年 ESA 版应区分精确 $O(n^4)$ 与 7 近似 $O(n^3)$，2001 年期刊摘要所列精确界为 $O(n^5)$。正式引用前仍需按版本核对原文、问题模型与计费方式。目前未找到同类同复杂度的公开成果，不能据此确认世界首次。
