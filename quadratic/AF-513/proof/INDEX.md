# 证明索引、证书范围和复核说明

面向读者主文：[proof.md](proof.md)。原棋盘数学证明可先读 [APPENDIX-A-physical.md](APPENDIX-A-physical.md)，四入口表见 [APPENDIX-B-entry.md](APPENDIX-B-entry.md)。这些附录引用冻结来源的自然文本而非重新声称另一个证明。早期独立自然版 [AF-REWRITTEN-PROOF-v1.md](AF-REWRITTEN-PROOF-v1.md) 保留其当时形式化进度；不应误把“尚待形式化”的旧状态当作今日结论。

## 最小依赖接口

| 主文 | 数学内容 | 已实际编译的 Lean 关键接口 |
|---|---|---|
| §1 | 原棋盘最优预算与归一贪心三整数账等价 | 旧591模块的规范形、能实现的运输匹配；R04 AFProbe.solves_af_iff、scan_af_iff、probe_budget_iff、entry_budget_iff |
| §2 | 全部四类真实入口（包括直接与锁尾）、精确 E、二次计费 | R06 AFEntryPrice.pay_entry_price/code_rows；R07 AFEntryMin、AFSigned；R08 AFInit.solves_E_init，AFEnterLoop；R09 AFGridRun、AFEntrySafe；R10 AFCachedEntry.count_actual_exact/build_once_exact，AFWholeFastEntry.solves_whole_fast_entry、entire_entrance_charge |
| §3 | 同净值/站前补停/站后真实边界、九槽完整覆盖 | R05 AFNine.middle_replace、boundary_witness、slot_same_or_gap、slot_station、slot_after_station、slot_terminal；AFDirectory.compress_station_iff/compress_after_station_iff/compress_terminal_iff；B2 AFVirtualShort.normalize_short_cover；AFStageNormalizeCover.pre_stage_cover |
| §4 | 实际单站六类与走廊闭式/三种曲线，核和目录连接 | R13 AFStationGroups、AFOrdinarySite、AFStableRadix.radix_actual_exact；R16 AFExactOrdinary.exactOrdinaryRule、exact_site_after_good；B2 AFChainKernel、AFOrdinaryComplete.ordinary_real；R19 AFExactSelectorMatch、AFSourceOrdinaryMatch.station_selector_match/corridor_selector_match；AFSourceUnitInputs.source_event_ordinary |
| §5 | 真 SMAWK 约简、递归、补行、四档着色，真实回调 | Pirten kernel_round2 Round2.minima_ok/minima_linear/select_ok、Bridge.dispatch；R17 AFSelectorRect.dispatch_ok_rect、ordinary_probe_bound；R19 exact ordinary equality |
| §6 | 旧源退还、入口非零锁、全释放、缺货五刀内清零 | B2 AFGlobalSaturation.global_zero_lock/global_release_saturated_with_zero；AFSaturation.physical_replacement_improves；AFZeroSmall.zero_small_all_stations；AFHighSource.all_current_release_actual/shortage_zero_actual/high_zero_to_window；AFHighClass.classify_high_unit/high_block_prefix |
| §7 | 固定库存真实价、停车序列/need、四种停数覆盖 | B2 AFFixed、AFParkGreedy.four_candidates；R12 AFParkingRun；R15 AFParkingArrays/AFSliceParking；R18 AFSourceExactPark.layout_exact_park；B2 AFParkingCover.parking_cover，AFHighExact.exact_callback_cover |
| §8 | 虚拟真实恢复、保护直配、清零刀不后移、六条 Monge 链 | B2 AFSelection.window_selection_replay/window_replay_with_suffix，AFVirtualPhysical.restore_virtual_suffix/virtual_recover_score，AFVirtualShort.virtual_real_short_suffix/selected_virtual_short_handoff；AFHighVirtual.virtual_callback_cover；R18 AFRowRank/AFSourceRowMatch.layout_row_match；R18 AFSourceBatchLayout.exact_source_ticket_batch_contract |
| §9 | 真切段/源几何/活跃票据、三带、六类 Ready 分支、初始化和终点 | R14 AFActiveTickets/AFActualTicket.calls_projection/AFInboxArray；R17 AFExactCausalLedger.exact_source_valid；R18 AFSourceLocalTicket.exact_source_singleton_batch_contract；B2 AFStageOrdinaryCover.ordinary_progress、AFStageGlobal.source_local_sound/source_local_stage、AFStageCausal.causal_sound/causal_verify；R19 AFActualInitial.initial_real_and_budget、AFActualFinish.source_finish_budget、AFOutputSpec.root_case_spec/source_output_spec_if_verified；B2 AFStrictQuadratic.quadratic_result |
| §10 | 实际普通宽度、SMAWK 调用、ticket/共享行/停车累计、入口和构造 | R11 AFScheduleBands.width_sum、entire_ordinary_inputs；AFScheduleRows.entire_shared_rows；R12 AFSelectorCharge.all_ticket_length、actual_ticket_calls；R17 AFActualOrdinaryLedger.source_ordinary_calls_covered；AFExactCausalLedger.full_charge_exact_causal；B2 AFQuadraticTotal.actual_nontrivial_result_charge、actual_root_result_charge；R20 AFPreRunCharge.whole_model_charge_with_constructor |
| §11 | 真累积写、峰值逻辑容量、有限数值 | R20 AFCausalWriteSpace.source_causal_total_writes；AFTableSpace.source_event_space；AFSegmentSpace.source_row_tape_space/source_parking_space；AFCoreSpace.source_core_space；AFSelectorSpace.source_ordinary_scratch/source_segment_scratch；AFStationSpace.source_station_intermediate_space；AFStageSpace.source_stage_workspace_bound；AFMachineBounds.all_work_counter_i64；B2 R14 AFMachineHigh.actual_high_value_safe、AFMachineSite.source_site_curves_machine、AFMachineLead.source_lead_curves_machine |

术语/namespace 对应：R04–R20 大部分定理在 P2775Temporal.AFBridge 命名空间；B2 文件多用对应文件名 namespace，如 AFStrictQuadratic、AFStageGlobal；旧 Scan.Adj 和 Scan.rows 依赖真实树/白点模型。表为定位指南，正式签名以源码为准。

## 实际源码代码段定位（冻结 AF.cpp，25573 B）

- 5–113: minima/selectRows 的列栈、奇行递归、端点和阈值分组队列。
- 117–193: merged/price/Row/Parking 真回调价格与停车有限序列。
- 195–350: root/order/visit/take/enter/entries，入口 A/Y 缓存与 E 的数组。
- 352–387: readBoard、category/Directory。
- 396–422: radix 和 Heights。
- 435–469: Solver 构造，根/主路/侧白和六窗口、阈值。
- 475–580: entrance 硬键、batch、station 六类、chain。
- 583–596: ordinary/finish，D 只在终点加一次。
- 601–658: schedule/trim/makeRows。
- 662–739: segment/propagate，39 组请求、真实写入和共享 tape。
- 742–775: run，从初始/普通表和未来 inbox 做严格因果处理。
这里的 C++ 对应包括手工源码审计；Lean 不直接解析和执行上述 C++ 机器语句。

## 复核记录与不夸大边界

1. R19 的全入口、真实普通核、终点接口独立原生编译并归档；R20 有 11 个模块（其中 2 是 B2 独立原样快照复编），45 项公理检查全标准，BAD=0。R20 ZIP SHA-256 EFC1652565FAD5A60F37253673CA9A1D39859DF5A825465B273C49251EB0DE14。
2. R20 独立编译 AFStrictQuadratic.lean 与 AFQuadraticTotal.lean 快照哈希分别 C5013ACEA4E2702BF6EA3CA933361475920F6966A68FF3D86B9F1EF89F238159、0C8D6CE47599686E2A4ACADDD02C3C9DFE5950311F2DB000475B8303B71C4B2C；二者所有最终检查仅 propext / Classical.choice / Quot.sound。复编用既有依赖缓存，不能据此证明整个依赖闭包干净可复编。B2 随后已成功完成统一源码包与无缓存构建；见下方最终状态。
3. B2 R14 原生编译及最终干净构建均验证了真实 ordinary/leading 矩阵所有候选的范围，以及高矩阵非法候选扩展值的 64 位安全；主文机器边界据此表述。具体有限整数证明按交付包源码检查。
4. 本轮 R21 不运行新程序、不提交评测、不运行第三方模型，仅数学重构、文件核对。自然证明不是另一个独立运行的 Lean 证明；其数学部分明确依托已经真实编译的对应定理，并逐条说明算法本质及手算交换。没有声称常数足以过某个新评测，也没有声称世界首次。
5. 代码只承诺合法输入：0 基编号、树、对称无重邻接、s 代表机器人位置并归一为白点（不是要求原始 h[s]=1）、n≤1000。若 s=t，原题答案 0，但真实 C++ 仍有读入与 Solver 构造；R20 补上这部分计费。物理分配器、编译器和机器码语义属于另一个验证项目。


## 最终统一源码验证结果（R21 定稿时已完成）

父任务/B2 已实际在独立目录从源码干净重编 513/513 模块通过，20 个关键总定理的公理检查只含标准公理，没有 sorry/admit/custom axiom。最终统一定理 AFComplete.whole_result_time_space 接受真实归一条件（机器人位置被视作无障碍白点 A(s)=true）、合法树和题目有限规模，以及 L 与真实源行的等式（非同点）；该等式由 AFStrictQuadratic.actual_nontrivial_result_charge 调用 actual_layout 构造，另有 root 分支。统一定理给出精确算法数学结果、包含构造器的总工作量 (le 50,000,137(n+3)^2)、逻辑峰值账本 (le 1,210,000,000(n+3)^2)。这里的数值不是实测内存或实际指令计数。513 模块源码包 P2775-AF-complete-513-source.zip，1,303,899 B，SHA256 11a0dfec8297efbb1d36fb47508d743a1f929c98648669d8bd9e6d3b3cd49d45。R20 的独立快照复编记录仍有价值，但不再是唯一的构建依据。

输入陈述的精确区别：A(s)=true 指把机器人占在的顶点定义为白点，原始输入 h[s] 位不参与该点以后是否为障碍的判断。冻结 AF.cpp 不读取 s 处的 h 位来生成前缀或选择真实后继（直接入口显式含深0白，前探及深入口、主路只访问其它点）；故不要求原始 h[s] 必为1。附录中的旧 proof9 原程序曾限制 h[s]，这不是当前 AF 算法的额外输入限制。输入仍必须是树、0基编号、其余顶点的合法标记与对称无重邻接。


独立核读本机 AFComplete.lean、BUILD-EVIDENCE.md 和 FINAL-VERIFY.log 后确认上述签名、SHA-256 及 20 项公理输出。清洁重编途中先后处理 StationRows 模块同名冲突及 Good 名称歧义，仅复用本次独立目录已从源生成的 .olean，没有旧原始编译文件。完整证据也随此阅读包附 LEAN-BUILD-EVIDENCE.md、LEAN-FINAL-VERIFY.log。源包可按其 REBUILD.ps1 重建。

