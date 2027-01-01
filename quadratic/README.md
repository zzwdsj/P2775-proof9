# P2775：严格二次与参数化精确算法

本目录于 2027-01-01 发布，保留此前的立方版、勘误与第三方审查。研究对象仍为原题单机器人、无身份可移动障碍、相邻真实空位及单位步代价。

| 版本 | 最坏时间 | 逻辑空间 | 验证范围 |
|---|---|---|---|
| [AF](AF-513/AF.cpp) | $O(n^2)$ | $O(n^2)$ | 513 模块 Lean 4.19.0 + Std 独立源码验证 |
| [FastHoleBlack](FastHoleBlack-609/FastHoleBlack.cpp) | $O(n(\min(B,H)+1))$ | $O(n(\min(B,H)+1))$ | 609/609 模块空缓存复编，含无解及真实源级成本与逻辑峰空间 |
| [AL](AL-experimental/AL/AL.cpp) | $O(n^2)$ | $O(n^2)$ | 低常数实验版，人工证明及实测，未纳入以上形式化 |

$B$ 是从 $s$ 向 $t$ 的主路上初始为黑的顶点数（不含 $s$），$H$ 是真实空顶点数（不含机器人）。当二者之一是 $o(n)$ 时，参数化时间严格亚二次；一般最坏情况仍为二次。

## AF：先读证明，再复编

- [阅读顺序](AF-513/proof/READING.md)
- [完整中文证明](AF-513/proof/proof.md) · [原物理模型](AF-513/proof/APPENDIX-A-physical.md) · [四入口](AF-513/proof/APPENDIX-B-entry.md)
- [形式化范围与主定理](AF-513/README.md) · [源代码对应](AF-513/SOURCE-MAP.md)
- [模块顺序](AF-513/MODULES.txt) · [最终验证日志](AF-513/FINAL-VERIFY.log)

最终联合定理 `AFComplete.whole_result_time_space` 证明真实合法输入的精确最优结果、包含全部构造开销的二次时间和逻辑峰值空间。

## FastHoleBlack：参数化扩展

- [参数化时间证明](FastHoleBlack-609/PARAMETER-PROOF.md) · [空间证明](FastHoleBlack-609/PARAMETER-SPACE-PROOF.md)
- [具体源结构与逻辑空间对应](FastHoleBlack-609/SPACE-MAP.md)
- [模块顺序](FastHoleBlack-609/MODULES.txt) · [构建状态](FastHoleBlack-609/BUILD-STATUS.txt) · [602 模块日志](FastHoleBlack-609/R28-CLEAN.log) · [新增 7 模块日志](FastHoleBlack-609/R29-CLEAN.log)

主定理 `AFParamComplete.result_time_space` 在同一实际布局与运行模型中同时证明精确答案（含无解）、时间与逻辑峰值上界。令 $U=(n+3)(\min(B,H)+1)$，保守数学上界分别是 $350001799U$ 和 $217000000U$。这些是逻辑计费常数，**不代表**实测耗时或分配器字节。

## 复现

每个形式化目录包含完整独立源码，不依赖另一个目录的旧 .olean。安装 Lean 4.19.0（Std，不需要 mathlib），在对应目录运行：

```powershell
pwsh -NoProfile -File REBUILD.ps1
```

也可用跨平台 Python 3 脚本：

```sh
python quadratic/rebuild.py AF-513
python quadratic/rebuild.py FastHoleBlack-609
```

在仓库根目录构建 C++：

```sh
g++ -std=c++17 -O2 quadratic/AF-513/AF.cpp -o af
g++ -std=c++17 -O2 quadratic/FastHoleBlack-609/FastHoleBlack.cpp -o fast-hole-black
```

## 验证边界

两份 Lean 工程证明的是与冻结 C++ 源级算法逐事件对应的数学执行模型、真实物理最优性和计费。在合法输入（编号、树结构、二值占用，$n\le1000$，机器人单独处理）假设下成立。不声称完整 ISO C++ 编译器/解析器/allocator 语义已形式化，也不把逻辑峰空间当成真实内存字节。AF 与 FastHoleBlack 未重新提交洛谷；本地证明和测试不等同于线上 AC。AL 单独标为人工证明与性能实验，不继承两份 Lean 结论。

所有 Lean 源文件及冻结 C++ 逐字保留；旧失败日志中的两条本机绝对路径已脱敏。公开目录 `SHA256SUMS` 可独立核对本次发布文件。

一般树的严格亚二次最坏时间仍是开放研究方向；这里不声称已经解决。
