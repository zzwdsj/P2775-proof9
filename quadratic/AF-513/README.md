# P2775 AF：513 模块完整独立 Lean 形式化源码
Lean 4.19.0 + Std。全部 513 个唯一模块在全新输出目录中，完全从源码原生复编成功；没有使用旧项目 olean。最终 VERIFY.lean 20 项 #print axioms 均仅 propext、Classical.choice、Quot.sound。原始试编过程中发现旧 StationRows 文件名同新 Rows 模块冲突及一个 Good 命名歧义；源码改为 LegacyStationRows 与显式 AFMain.Good，均只更改模块/限定名、没有更改定义、命题或算法。其余源与定理一致。后续续编只复用同一 fresh 目录里真实编译出的成功模块。原始中间失败日志亦保留，最终核验退出码为 0。

## 最终定理
- AFStrictQuadratic.quadratic_result：合法树的扫描/入口/全部普通与高段实际模型返回原题精确最优解，-1 当且仅当无解。无未经证明的最优性合同。
- AFStrictQuadratic.actual_nontrivial_result_charge：真正从原树构造 Layout，无须使用者假设某个布局已经正确。
- AFComplete.whole_result_time_space：统一根分支；resultSpec + 算法计费（含构造器）≤50,000,137(n+3)^2 + 逻辑峰值账本≤1,210,000,000(n+3)^2。这里的常数为保守数学上界，特别是逻辑空间把所有 selector scratch 调用的总额也计入峰值，不能当实际字节/运行时间预测。完整机器整数和索引结果见 SOURCE-MAP.md 和 AFMachine*.lean。
- 真实 stage/terminal label cap + INF 安全、普通及高段每个任意矩阵探测分数（包括非法格惩罚）都有明确 int32/int64 边界。
- C++ 固定源码 AF.cpp 25573B，SHA256 F6967717AD52B6FF8346531E76C4A789E08F44B64FBE072E7AF380ABE93D1421（保留默认 direct=7/prune=true）。源码层逐函数与事件模型对应见 SOURCE-MAP.md。

## 从零复编
在本目录使用 Windows PowerShell 执行：
    pwsh -NoProfile -File REBUILD.ps1
脚本要求 lean --version 为 4.19.0，生成新的 fresh-日期目录，环境 LEAN_PATH 仅指向该 fresh 目录，按 MODULES.txt 拓扑顺序编译 513 个模块，再运行 VERIFY.lean。无其他 Lean 项目依赖（除工具链内置 Std）。MANIFEST.json 列出每个源码和本次真实 fresh olean 的 SHA256；其他机器的新 olean 文件哈希不必完全相等，但源码哈希可校验。
缓存版 CHECK-CACHED.ps1 使用自身 olean；源码版请使用 REBUILD，二者严格区分。

## 范围与诚实说明
形式化证明的是与 AF.cpp 逐事件对应的数学列表、数组、物理移动模型及计费。输入必须是合法树、合法顶点编号、二值 occupancy、成功解析，n≤1000；数学 A s=true 是源机器人的约定。不是整个 C++ 语言/编译器/解析器/allocator 的形式语义证明，不保证任意 malformed input，不证明峰值 std::vector capacity 或 malloc 实际字节，不保证特定机器评测运行时间；逻辑字计数与实际内存大小要区分。
