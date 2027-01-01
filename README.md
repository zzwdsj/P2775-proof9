# P2775-proof9：树上单机器人路径规划研究

洛谷 [P2775](https://www.luogu.com.cn/problem/P2775) 的精确最少移动次数算法研究。
历史 proof9：确定性 O(n³) 时间、O(n²) 空间。

**2027-01-01 更新：严格二次算法及参数化扩展已发布。** 请见 [二次线的完整实现、自然证明与 Lean 复编记录](quadratic/README.md)：AF 的 513 模块、FastHoleBlack 的 609 模块，后者严格时间及逻辑空间为 O(n(min(B,H)+1))。下面原有立方 proof9 的材料与审查均原样保留。
本仓库邀同行独立核验，尤其欢迎指出证明、模型和程序之间的缺口。

## 从这里开始
- [公开勘误与复现](ERRATA.md)汇总核验范围、见证与日志。13 点树达到最优需要首前探，禁止首前探后仍可解，最少步数从 42 增至 44。
- [算法篇](ALGORITHM.md)：状态、转移、压缩、复杂度估算、两个完整 C++ 版本。
- [证明篇](PROOF-ARTICLE.md)：完整数学推导、关键引理及形式化信任边界。
- [简明证明](PROOF.md)保留 proof9 原始推导，并补正在线压缩不变量。
- [Lean 源码与说明](verified-591/READ-FIRST-FINAL-SCOPE.md)：591 个声明模块及原始 SHA256 清单，冻结 C++ 源码。
- [历史验证报告](VALIDATION-REPORT.md)记录公开版 Lean 4.19.0 + Std 全量复编及 C++ 独立测试。
- [工程调试审查](debug-reviewed/DEBUG-REPORT.md)：低内存优化及手工等价性审计；[输入防护审查](debug-reviewed/DEBUG-PARSER-REPORT.md)。
- [公开原始教学数据勘误](PUBLIC-ORIGINAL-DATA-AUDIT.md)：2009 年公开教学资料中一组合法树参考答案 20，正反向原状态 BFS 均为 44。该公开数据与当前洛谷评测文件的逐字同一性未验证；不能据此宣称官方 AC。

## 复现

依赖 Python 3.10+、C++17 GCC 和 Lean 4.19.0（Std，不依赖 mathlib）。
在仓库根目录：

```sh
python verify.py --hash
python -I -B validation/errata/run.py
python -I -B validation/errata/lean_check.py
python verify.py --lean
python verify.py --cpp
python verify.py --cpp --full
```

默认 C++ 为快速独立对拍；full 模式运行此前 6,633,117 个全非同构小树 BFS 查询、50,000 随机、5,000 中型和 2,000 定向测试。
Lean 模式会在临时目录复制声明模块，严格按 MODULES.txt 编译，不依赖预编译的 .olean，并检查最终定理的公理。
历史验证日志见 validation/。旧 C++ 压测脚本中的空输出并非有效结果；实际压力测试依据 stress-verified.log。记录为既有实测而非本次 GitHub 发布重跑。
独立状态图 BFS 校验器：python verify_bfs.py --help。可自行提供公开示例或生成实例；不会访问评测服务、不会按输入特判。

### 源码版本
- verified-591/FriendInitialized.cpp：冻结的源级数学模型对应源码，始终保留原始哈希。
- debug-reviewed/P2775-debug-parser-safe.cpp：工程候选，经过相对冻结版本的手工等价审计与独立对拍；新增输入防护和低内存逻辑未纳入冻结 Lean 形式化。 规范初态要求 `h[s]=1`。防护版遇到起点冲突会先将该位设为 1，冻结版拒绝冲突。该清洗是证明范围之外的扩展行为。
- debug-reviewed/P2775-strict-input-diagnostic.cpp：仅用于诊断不符合题意的输入，不作为判题提交推荐。
- [原始研究数据来源](https://byvoid.com/zhs/blog/lpf24-solution/)；不重分发评测数据或做数据特判。

## 重要边界
最终总定理：P2775Temporal.Scan.FinalIntegration.verified_final_observed_witness（DotFinalObservedWitness.lean）。
形式化覆盖数学模型、源级执行、安全与成本界；不是完整 ISO C++ / GCC / STL 二进制语义证明。
正常库合同和源到模型的对应仍受信任、手工审计范围限制。公开原始资料勘误不等同于对目前评测全部数据的断言。
欢迎通过 Issues 提交最小反例、独立运行结果、具体引理及源码对应问题。
