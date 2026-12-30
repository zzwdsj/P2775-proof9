# P2775 树上单机器人路径规划：$O(n^3)$ 时间、$O(n^2)$ 空间算法详解（proof9）

> 本文面向熟悉树形 DP、动态规划与基础摊还分析的 OI 读者，按直觉顺序介绍 P2775（树上单机器人避障最短路）的确定性 $O(n^3)$ 时间、$O(n^2)$ 空间精确算法（proof9），附手算小例、$n=999$ 运算量与内存分项分析、本机实测基准，以及两份完整可编译源码（最新低内存且带输入防护的工程候选版 `debug-reviewed/P2775-debug-parser-safe.cpp`，与对应 Lean 形式化模型的冻结基准版 `verified-591/FriendInitialized.cpp`）。严格数学证明与 Lean 形式化边界请见姊妹篇 `PROOF-ARTICLE.md`。

---

## 一、题意回顾与“空位行走”视角

### 1.1 题目模型（规范树域）

给定一棵 $n$ 个顶点的树（$1 \le n < 1000$），机器人初始位于顶点 $s$，目标是到达顶点 $t$。其余每个顶点要么放着一个障碍物（记 $h[u]=0$），要么空闲（记 $h[u]=1$）；规范题意下机器人所在点 $s$ 没有障碍，故记 $h[s]=1$。

每一步操作有两种选择，费用均为 $1$：
1. 把机器人移动到相邻的空点；
2. 把某个障碍物移动到相邻的空点（不能移到机器人所在点）。

要求求机器人到达 $t$ 的**最少总步数**（机器步数 $+$ 障碍步数），无解输出 `No solution!`。

> **关键条件**：题目**不约束**机器人到达 $t$ 之后障碍物的最终位置。这个“终态自由”条件不仅影响最终步数，在轨迹化简与临界替换证明中也有实质作用。

### 1.2 把障碍移动改写成“空位行走”

把**机器人当前所在点也算作无障碍点**，所有 $h[u]=1$ 的点统称为**空点**（注意：机器人仍然占据它的位置，障碍不能滑入机器人所在点）。于是：
- **机器人走一步**：机器人从 $u$ 走到相邻空点 $v$，空点集合**完全不变**；
- **障碍走一步**：障碍从 $y$ 滑到相邻空点 $x$（均不等于机器人位置），等价于**空点集合中一个空点从 $x$ 反向走到 $y$**。

以目标 $t$ 为根，记 $s \to t$ 的唯一简单路径为：
$$p_0 = s,\ p_1 = w,\ p_2,\ \dots,\ p_D = t$$
若 $s=t$（且 $h[s]=1$），答案显然为 $0$；若主路 $p_0 \dots p_D$ 初始全空，答案直接为 $D$。下文均设 $s \ne t$ 且主路上存在障碍。

### 1.3 两个基础操作：端点交换与直行段

在机器人固定不动时，有一条非常好用的引理：

1. **端点交换**：若空点 $x$ 与障碍点 $y$ 之间的树上唯一路径**不经过机器人**，则只需恰好 $d(x,y)$ 步障碍移动，就能把 $x$ 变成障碍、$y$ 变成空点，且路径上所有内部点的空/堵状态**原样恢复**。  
   做法很直观：从 $y$ 往 $x$ 找到第一个空点 $z$，把 $y \to z$ 之间连续的障碍整体往 $z$ 平移一格（此时 $y$ 变空、$z$ 变堵），再把 $z$ 当作新的待清空点继续往 $x$ 做，每条边恰好用一次。
2. **直行段重排**：只看机器人走过的顶点序列，在每次“立即原路折返”（如 $u \to v \to u$）的位置切开，每一段都是一条简单路径。可以把该段中途所有障碍移动全部推到**段首**或**段尾**完成，使机器人在整个直行段内**一口气走完**（整条简单路径在出发前同时为空），且不增加任何步数。

也就是说，整个问题可以抽象为：**决定机器人的若干次折返/停车，在每次停留处做一系列避开机器人的空点搬运，使下一段直行路径全部清空**。

---

## 二、机器人究竟怎么走？全局轨迹规范形与第一分叉

### 2.1 最优轨迹的全局规范形

在所有总步数最少的合法方案中，再选机器人步数最少的一条。可以证明（详见 `PROOF-ARTICLE.md` 第二节），这条轨迹一定长成下面三段：

1. **可选一次首前探** $s \to w \to s$（要求 $w \ne t$，且前探后必须立刻下行）；
2. **后方直行下行**：从 $s$ 沿远离 $t$ 的方向直走到某个后代 $y$（允许 $y=s$，即不下行）；
3. **一路上行并偶尔侧枝停车**：从 $y$ 沿唯一路径上行到 $t$，在路径上的每个严格内点 $u$ 处，至多插入一次单步侧枝停车 $u \to z \to u$（$z$ 是 $u$ 不在 $y \to t$ 路径上的某个孩子）。

直观理解：
- 为什么需要“侧枝停车 $u \to z \to u$”？因为机器人在主路上前进时，就像塞在管子里的塞子，身后留下的空点跨不过机器人。只要机器人躲进侧枝 $z$ 一步，主路就通了，身后的空点就能穿过 $u$ 运到前方去。
- 为什么精确算法要枚举**首前探**？机器人暂离 $s$ 到 $w$ 后，可以把一棵后枝的空点经 $s$ 调到另一棵后枝，再退回 $s$ 下行。在 [13 点例子](validation/historical.in)（第 1 组）中，全局最优为 $42$ 步，禁止最初两次机器人移动为 $4\to3\to4$ 后仍能到达，但最少要 $44$ 步。即使全程禁止机器人从 $3$ 回到 $4$，也有 $44$ 步解。这里首前探对达到最优必要。若只问可行性，可以用后枝间的调配消去首前探，费用可能增加，见[证明篇](PROOF-ARTICLE.md) §3.1。

### 2.2 为什么下行只需到“第一分叉”？

后方子树可能很深，难道要枚举树上所有后代 $y$ 吗？不需要！

- **情形 A（有首前探）**：因为机器人已经在 $w$ 停留过，可以在进入 $s$ 之前就跨过 $s$ 调配后方空点，因此可以直接把 $s$ 当作分叉点 $u=s$，下行终点 $y$ 只需枚举 $s$ 的直接孩子。
- **情形 B（无首前探）**：
  - 要么不下行（$y=s$）；
  - 要么直接停在 $s$ 的某个后方孩子（$u=s$）；
  - 要么沿 $s$ 的某棵后方子树往下走，找到**严格在 $s$ 之后的第一处分叉点 $u$**（即 $s$ 到 $u$ 之间全都是二度链，$\deg(u) \ge 3$），只需考虑 $y$ 是这个 $u$ 的直接孩子！

直觉上，如果下行越过第一分叉 $u$ 两步以上，机器人从首次进入 $u$ 到最终离开 $u$ 往 $t$ 去至少多走了 $4$ 步。我们可以把更深处用过的空点统一拉回 $u$ 处处理：最多在 $u$ 的两个孩子处各停一次（即“在一个孩子折返，回程在 $u$ 向另一个孩子停车”），省下来的机器人步数足以支付把入口孩子腾空/交换所需的 $2$ 步费用。

> **容易踩的坑**：无前探时，**不能**因为 $\deg(s) \ge 3$ 就认为 $s$ 已经是第一分叉从而只枚举 $s$ 的孩子！因为在 $s$ 处没有更靠前的停留点，调换 $s$ 的两个后方孩子会被机器人自己挡住。`validation/historical.in` 第 2 组（7 点树，答案 17）与 `validation/fixed.in` 第 5 组就是必须越过 $s$ 走到严格下方的第一分叉 $u$ 的反例。

归纳起来，所有后方入口只有**四类**：
1. **直接出发**：$y=s$；
2. **浅层无前探**：$u=s$，$y$ 是 $s$ 的后方孩子（因为未离开 $s$，各孩子分量内空点数守恒）；
3. **浅层有前探**：先 $s \to w \to s$，再下到 $s$ 的后方孩子 $y$（此时若 $w$ 原堵，需从前方借一个初始空点先清空 $w$）；
4. **深层第一分叉**：无前探，沿 $s$ 的某条后方二度链走到严格下方第一分叉 $u$（距 $s$ 为 $d \ge 1$），再下到 $u$ 的孩子 $y$。

---

## 三、时间充要条件：立即可用与尚待解锁的空点

固定好下行准备后机器人在 $y$ 的棋盘，把回程 $y \to t$ 从 $y$（第 $0$ 层）到 $t$ 依次编号，每条路外侧枝与它挂在主路上的中心归入同一层。

沿回程要完成哪些**任务**？
- 每个正层（$i \ge 1$）的主路中心必须为空（$1$ 个任务）；
- 若该层停车 $u \to z \to u$，侧邻点 $z$ 也必须为空（再加 $1$ 个任务）。停车中心和侧邻点在停车前后两段都要保持空，但只算作同一个任务。

谁来**供应**这些任务？每个任务恰好由一份供应完成，每份供应至多使用一次，费用为两者树上距离：
1. **初始供应**：所有位于**正层**的初始空点，在机器人位于 $y$ 时即可避开 $y$ 直接运到任意正层任务，**无时间限制**。
2. **释放供应**：第 $0$ 层的全部空点（含 $y$ 本身），以及每一个被服务完的任务在机器人离开后留下的空点。**关键时间限制**：第 $i$ 层的释放若想供应第 $j$ 层的任务，中间必须存在一次**严格位于两者之间的停车** $i < r < j$！

为什么是严格不等号 $i < r < j$？
- 机器人走到 $i$ 之后才把 $i$ 抛在身后；
- 在 $r$ 处停车躲进侧枝时，机器人把主路让出来，身后 $i < r$ 的空点才能穿过 $r$ 运到前方 $j > r$；
- 停车中心 $r$ 及其停车邻点 $z$ 本身在离开 $r$ 前都要一直空着，不能刚在 $r$ 处释放就拿去供 $r$ 之后的同一段，因此释放必须等到下一次停车之后才能解锁。

这一“严格跨过一次中间停车”的规则，立刻把所有已经产生的释放分成了两堆：
- **$a$（已解锁释放）**：已经跨过至少一次停车，随时可以拿去供应前方任意任务；
- **$l$（锁定释放）**：尚未跨过停车，当前不能用；但**只要前方任意一层停一次车，这 $l$ 份在离开该停车层后就全部瞬间解锁**（变成新的 $a$）！

---

## 四、在 $s$ 的切口解耦：后方入口如何汇总为二维表

把主路从 $s$ 往 $t$ 编号为 $p_0=s, p_1=w, \dots, p_D=t$，切口 $0$ 位于边 $(s,w)$ 上。不管后方发生了多复杂的下行与停车，跨越 $(s,w)$ 传给前方的信息只有**四个量**：

1. **$a$**：从后方送往前方、已经立即可用的空点份数；
2. **$l$**：从后方送往前方、尚待前方一次停车才能解锁的份数；
3. **$c \in \{0,1,2\}$**：从前方初始空点借回来支付后方停车（至多 $u$ 和 $s$ 两处）的份数，进入前方后记作 $b = -c$；
4. **$\mathrm{need} \in \{0,1\}$**：若做了首前探且 $w$ 原本有障碍，我们在第 $1$ 层先把 $w$ 当作临时空中心，同时标记 $\mathrm{need}=1$，表示前方还欠着一个真实原空点去捐给 $w$。

**费用如何记账？**
- 后方送出的每份供应，在入口处先付清“从原位置走到 $s$”的费用；
- 向后借来的每份前方空点，在入口处先付清“从 $s$ 走到后方目标”的费用；
- 跨过第一条主路边 $(s,w)$ 时，统一再收 $a + l + c$。

### 4.1 预处理调整与后方停车付款

对一个固定的下行终点 $y \ne s$（父节点 $u$，距 $s$ 为 $d \ge 0$），除 $u \to s$ 中心链外，后方分成三组：
- **$Y$**：以 $y$ 为根的子树（含 $y$），深度相对 $u$ 计算；
- **$G$**：$u$ 的其余后方孩子枝，深度相对 $u$ 计算；
- **$S$**：$s$ 除去通向 $u$ 的那一枝以外的其余后方枝（$d=0$ 时为空），深度相对 $s$ 计算。

记 $Y_0, G_0$ 为 $Y, G$ 原空点数，$B$ 为 $u \to s$ 中心链上原有障碍点数（不含 $s$）。枚举预处理后留在 $Y$ 里的空点数 $m$（$1 \le m \le |Y|$），则 $G$ 里剩下 $Y_0 + G_0 - B - m$ 个空点（无前探且 $d=0$ 时强制 $m = Y_0$）。

如何用最小代价把一组枝里的空点数调到指定值？非常贪心（对应代码里的 `Branches::adjust`）：
- **净输出 $j$ 个空点**：扔掉距连接点最近的 $j$ 个原空点，付它们的深度和；
- **净输入 $j$ 个空点**：补空距连接点最近的 $j$ 个原障碍点，付它们的深度和；
- 链上原有障碍点 $v$ 只能从 $u$ 端补空，各付 $d(u,v)$（总和即 $Bd - \sum_{\text{堵}} d(s,v)$）。

回程路径 $u \to s$ 上至多只有 $u$ 和 $s$ 两处可能停车（$d=0$ 时重合，只算一次）。回程中心本身已空，可以自供自己的任务；唯一的例外是当 $d>0$ 时，允许借用中间中心 $c_1$ 的初始空点去给 $u$ 停车，再用 $Y$ 的一份释放补给 $c_1$（总距 $\lambda_Y + 3$）。于是直接枚举 $u$ 处停车付款 $r$ 和 $s$ 处停车付款 $z$，各有 $5$ 种选择（不停车 `NONE`，或从 $G, S, F, Y$ 中取最浅的一份，共至多 $25$ 种组合）：

| 后方停车任务 | 取自 $G$ | 取自 $S$ | 借自前方 $F$ | 取自 $Y$ |
|---|---:|---:|---:|---:|
| $u$ 处停车（另加机器人绕行 $+2$） | $\lambda_G - 1$ | $\lambda_S + d + 1$ | $d + 1$ | $\lambda_Y + 3$（须 $d>0$） |
| $s$ 处停车（另加机器人绕行 $+2$） | $\lambda_G + d + 1$ | $\lambda_S - 1$ | $1$ | $\lambda_Y + d + 1$（须 $u$ 停车） |

> 为什么同组局部来源（如 $G$ 供 $u$、$S$ 供 $s$）费用是 $\lambda - 1$？因为我们可以**直接把该来源所在的那棵侧枝的根选作停车邻点**，空点少走一条根边！

付完后方停车后，把剩下的 $G, S, Y$ 空点以及回程中心 $c_0 \dots c_d$ 和停车邻点的释放，按照“离开 $s$ 时是否已经跨过停车”分别塞进 `ready` 和 `locked` 两个数组，各自排序做前缀和 `A[], L[]`，二维枚举 $(a, l)$ 更新入口表即可。

---

## 五、共享前方递推：三整数状态与局部费用

过了切口 $0$ 之后，前方不再关心后方是从哪个入口来的，只需要按 $i = 1, 2, \dots, D$ 逐层推进。

### 5.1 状态定义

切口 $i$（刚处理完主路点 $p_i$ 及其侧枝）的状态是四元组 $(a, l, b, \mathrm{need})$，通常按键 $(k, b, \mathrm{need})$ 分组存储（其中 $k = a + l$）：
- $a \ge 0$：已解锁释放数；
- $l \ge 0$：锁定释放数；
- $b \in \mathbb{Z}$：**前方初始供需净差** $=$（前方已选初始空点数）$-$（前方已分配给初始供应的任务数，含向后借出的 $c$）。
  - $b > 0$：有多余的前方初始空点正往右运；
  - $b < 0$：欠了 $|b|$ 份前方初始空点，必须由更右侧的初始空点往左还债。
- $\mathrm{need} \in \{0,1\}$：是否仍欠着一个前探捐出者。

### 5.2 捐出者规范与强制选空中心

若 $\mathrm{need}=1$，最终必须在某个层 $i$ 扣除一个**真实前方原空点**（不能用首层临时补空的 $w$ 自捐），支付水平距离 $i-1$ 加上它的侧枝深度 $h$。
- **优先捐中心**：若第 $i$ 层主路中心本身是真实空点，要在本层捐出时直接捐中心一定不亏；
- **强制选空中心**：扣完捐出者后，如果本层中心依然是空点，直接强制把它选入初始供应集合（若本来没选，让它自供本层中心任务并撤掉原先的外部供应弧，费用绝不增加）。

### 5.3 普通层（车站）的统一转移

在第 $i$ 层（记侧枝初始空点按深度排序后的前缀和为 $p[\cdot]$），依次决策：
1. 是否在本层还清捐出债 $\mathrm{give} \in \{0, \mathrm{need}\}$：若中心真为空则先扣中心，否则从侧枝多扣一个（记 $ds \in \{0,1\}$），中心剩余可用初始供应为 $\mathrm{own} \in \{0,1\}$；
2. 是否停车 $\sigma \in \{0, 1\}$（终点 $i=D$ 或无侧枝层只能 $\sigma=0$），本层任务数 $N = 1 + \sigma$；
3. 用 $x \in [0, \min(a, N)]$ 份已解锁释放来满足本层任务，其余 $N - x$ 个任务交给初始供应；
4. 选 $y \in [0, N]$ 个本层任务在将来产生释放（终点取 $y=0$）；
5. 从本层侧枝选最浅的 $m$ 个初始空点（另加捐出的 $ds$ 个，共取前缀和 $p[m + ds]$）。

**状态转移方程**（先满足本层需求，再由停车解锁旧的 $l$；本层新产生的 $y$ 仍锁定）：
$$\begin{aligned}
a' &= a - x + \sigma l, \\
l' &= (1 - \sigma) l + y, \\
b' &= b + \mathrm{own} + m - N + x, \\
\mathrm{need}' &= \mathrm{need} - \mathrm{give}.
\end{aligned}$$

**本层局部费用**：
$$\mathrm{local} = p[m + ds] + \mathrm{give} \cdot (i - 1) + 3\sigma + [y = 2] - 2[\sigma = 1,\ m > 0,\ x < N].$$
各项含义一目了然：
- $p[m+ds]$：本层所选侧枝空点走到主路中心 $p_i$ 的纵向深度和；
- $\mathrm{give}\cdot(i-1)$：捐出者沿主路走到 $w=p_1$ 的水平距离；
- $3\sigma$：若停车，机器人绕行 $u \to z \to u$ 的 $2$ 步 $+$ 停车邻点任务的深度 $1$；
- $[y=2]$：若只选 $1$ 份释放优先选主路中心（深度 $0$），选 $2$ 份释放时第二份必来自停车邻点（深度 $1$）；
- $-2[\sigma=1,\ m>0,\ x<N]$：**同枝直配优惠**——停车且既选了本地侧枝空点（$m>0$）又有任务由初始供应承担（$x<N$）时，把停车点选在该侧枝的根，省去往返根边的 $2$ 步！

**切口水平费用**（每跨过一条主路边 $(p_i, p_{i+1})$ 收取一次）：
$$\mathrm{cut} = |b'| + a' + l'.$$
为什么初始供应按 $|b'|$ 计费？任意匹配在一条边上若正、反向各跨 $p,q$ 次，实际贡献为 $p+q\ge |p-q|$。等号要求该边没有对向穿越。例如链 $1$–$2$–$3$–$4$ 上，源为 $\{1,3\}$，目标为 $\{2,4\}$。配成 $1\to4,3\to2$ 要花 $4$，三条边的净流绝对值却为 $1,0,1$。改配为 $1\to2,3\to4$ 恰花 $2$。树上的净流绝对值之和给出**最小**匹配费。

这里先预留同层直配，它们不改变任一主路切口的净差。余下的初始供应和对应任务按投影分别排序，顺序配对，便能同时在每个切口达到下界 $|b'|$。见 [line_lower](verified-591/LineCuts.lean) 与 [line_reserve](verified-591/LineMatch.lean)。释放供应有时间限制，另行计算，它们只向右走，跨边次数恰为 $a'+l'$。

到达终点 $i=D$ 时，只接受 $a'=l'=b'=\mathrm{need}'=0$ 的终态，最后加上主路固定机器人步数 $D$ 即可。

> **小优化（在工程候选版 `P2775-debug-parser-safe.cpp` 中使用）**：只要多用一份 $x$ 不破坏本地直配优惠，就可以把未来第一次正的 $x$ 提前到本层（不增费），因此不停车或 $m=0$ 时只需取 $x=\min(a,N)$，停车且 $m>0$ 时只需试 $x \in [\min(a,1), \min(a,2)]$。

---

## 六、如何把复杂度压到 $O(n^3)$：九标签与二度走廊

直接做上面的 DP，状态 $(a, l, b, \mathrm{need})$ 有 $O(n^3)$ 个，乘上每层转移会变成 $O(n^4)$。proof9 用两个结构性质把它压回了 $O(n^3)$ 时间、$O(n^2)$ 空间。

### 6.1 九标签支配：每行 $(k, b, \mathrm{need})$ 至多留 $9$ 个标签

固定切口上的键 $(k = a + l,\ b,\ \mathrm{need})$，只看 $a$ 与当前代价 $\mathrm{val}$：

1. **普通支配**：若两个标签同键且 $a_1 \ge a_2,\ \mathrm{val}_1 \le \mathrm{val}_2$，那么标签 $1$ 支配标签 $2$——因为已解锁的份数越多越自由，照搬标签 $2$ 的后续选择，在第一次停车后两者完全合一；如果一直不停，原解必须要求 $l_2 = 0$，此时 $a_1 = a_2 = k$ 也照样成立。
2. **九标签压缩**（只在**可停车层两侧**使用）：
   - **边界组**（至多 $5$ 个）：$a \in \{0, 1\}$ 或 $l \in \{0, 1, 2\}$，每个值只留最低价；
   - **中间组**（$a \ge 2$ 且 $l \ge 3$，至多 $4$ 个）：对固定的一批候选，若中间组非空，设其中最低价为 $M$，**只保留价格在 $M, M+1, M+2, M+3$ 这 $4$ 档里各自最大的 $a$**，凡价格 $\ge M+4$ 的中间标签全部扔掉！

**为什么多 $4$ 步就可以直接扔掉？** 核心操作只有一个：**把“不停车”强行改成“停车”，同时 $x \leftarrow x+1,\ y \leftarrow y+1$**。
- 当 $a \ge 2$ 时，原来不停车至多用 $x \le 1,\ y \le 1$，改停车后 $x+1 \le 2,\ y+1 \le 2$ 一定合法；
- 初始供需不变，输出的 $k', b'$ 完全相同，且新的锁定量 $l' = y + 1 \le 2$ 瞬间落回边界组；
- 多花的费用至多 $4$ 步（机器人绕行 $+2$、停车需求深度 $+1$、第二份释放深度 $+1$，且原有优惠不减少）。
- **层前**：价格 $\ge M+4$ 的中间项若下一步停车，最低价项 $M$ 直接照停（因为 $M$ 也有 $a \ge 2 \ge x$）且更便宜；若它不停，最低价项 $M$ 改停，相对原决策多付至多 $4$，由起始价差抵消，得到同键且 $l' \le 2$ 的更优状态。
- **层后**：刚出可停车层的最低价中间项既然有 $l \ge 3$，必然来自“本层没停车”，说明它同一个输入满足 $a_{\text{in}} \ge 2$；由同一输入改停即可产生价格 $\le M+4$ 且 $l' \le 2$ 的边界项，直接支配掉所有价格 $\ge M+4$ 的中间项！

**在线插入。** 历史中间最低价不会上升，活跃行的中间最低价却可能升高。例如 $k=5$，在 $(2,10)$ 后插入 $(3,9)$，只剩 $l=2$ 的边界项，`middleMin` 从 $10$ 回到空组默认值（取 `cap=100` 时为 $100$）。真正的不变量是每个历史项 $x$ 始终有活跃代表 $y$。要么 $y$ 普通支配 $x$，要么 $x$ 是中间项，$a_y\ge2$ 且 $y$ 至少便宜四步。允许边界代表，该关系可传递，故无须召回旧项。详见[证明篇](PROOF-ARTICLE.md) §8.1。

每个键 $(k,b,\mathrm{need})$ 最多保留 $5+4=9$ 个标签，单层状态数降至 $O(n^2)$。

### 6.2 无侧枝走廊：二度链整段 $O(r+1)$ 走完

如果主路上连续 $r$ 个严格内点 $p_i \dots p_j$ 都没有侧枝（不能停车），既不能在中间做 9 标签压缩，也不该为它们建 $r$ 层 DP 表。整段一起转移：
1. **贪心消耗 $a$**：每层无条件取 $x = [a > 0]$（有已解锁释放就立刻用掉）。如果原方案在某层有 $a>0$ 却不用，把后面第一次正的 $x$ 提前到这里，中间切口 $a$ 少 $1$、$b$ 多 $1$，$|b|+a+l$ 绝不增加。
2. **至多试首空中心捐出**：若 $\mathrm{need}=1$ 且要在走廊内捐出，只需试走廊内**第一个真实空中心** `first`（越靠前捐出费越小）。
3. **新增释放全移到走廊末尾**：走廊内不能停车，新产生的释放直到离开走廊都处于锁定状态。因此固定总新增释放数 $Y \in [0, r]$ 时，把它们全部安排在走廊**最后 $Y$ 个中心**，中间各切口锁定量之和最小。先按 $y=0$ 走一遍走廊累加切口费，最后枚举 $Y$，在出口把 $l$ 加上 $Y$，并补上走廊内部附加费 $Y(Y-1)/2$（出口切口的 $+Y$ 交给 `save/put` 统一收取）。

于是长度为 $r$ 的走廊，对每个输入状态只需 $O(r+1)$ 时间！

---

## 七、手算小树示例（逐行对照算法）

我们用项目里的真实小例 `validation/historical.in` 第 2 组（$n=7,\ s=2,\ t=0$，棋盘 BFS 精确答案为 `17`）来完整手算一遍。这也是说明“无前探时必须下到严格低于 $s$ 的第一分叉”的经典小树：

- 主路 $p_0=2\ (s, h=1) \to p_1=1\ (w, h=0) \to p_2=0\ (t, h=0)$，主路长度 $D=2$，前方无侧枝（`tasks[1]=2, holes[1]=0`）。
- $s=2$ 的后方有两个孩子：
  - 叶子 $4$：$h[4]=0$（有障碍）；
  - 分叉点 $3$（距 $s$ 为 $d=1$）：$h[3]=1$，挂着两个空叶子 $5\ (h=1)$ 和 $6\ (h=1)$。

```text
    5(空)
     |
    3(空) --- 2(s,空) --- 1(堵) --- 0(t,堵)
     |         |
    6(空)     4(堵)
```

### 第一步：入口 `entries()`

因为前方 `holes[1]=0` 且 $w=1$ 堵住，无法借前方空点（$c=0$）也不能首前探（$\mathrm{need}=0$）。只看深层第一分叉 $u=3\ (d=1,\ \text{blocked}=0,\ \text{chainCost}=0)$，选中孩子 $y=5$：
- $Y=\{5\}$（$Y_0=1$），$G=\{6\}$（$G_0=1$），$S=\{4\}$（无空点，但 `other.size()=1`，说明 $s=2$ 可以往叶子 $4$ 停车！）。
- 枚举 $m=1$（$Y$ 留 $1$ 个空点），则 $G$ 留 $1+1-0-1=1$ 个空点。下行+回程机器人基本步数 `cost = 2*(d+1) = 4`（$2\to 3\to 5\to 3\to 2$）。调整后 `yy=[1]`（点 5）、`gg=[1]`（点 6）、`ss=[]`。
- 枚举停车付款：取 $u=3$ 不停车（`r=NONE`），$s=2$ 停车且用 $G$ 中的点 $6$ 来付（`z=G`）：
  - 费用 `price = cost + 2(停车绕行) + gg[0](=1) + payS[G](=d+1=2) = 4 + 2 + 1 + 2 = 9`。
  - 物理含义：机器人在 $5$ 时把障碍 $4$ 跨过 $2,3$ 推到 $6$（花 $d(4,6)=3$ 步），再走 $5\to 3\to 2\to 4\to 2$（加之前 $2\to 3\to 5$ 共 $6$ 步机器人移动，$6+3=9$）。
- 汇总剩余供给（均计到 $s=2$）：
  - $G$ 已用完；$Y$ 的点 $5$ 因 $s$ 处停了车而**已解锁**，进入 `ready`，距离 $1+d=2$；
  - 中心 $c_0=3$ 因 $s$ 处停了车而**已解锁**，进入 `ready`，距离 $1$；
  - 中心 $s=2$（距离 $0$）和停车邻点 $4$（距离 $1$）进入 `locked`。
  - 排序求前缀和：`A = [0, 1, 3]`，`L = [0, 0, 1]`。
- 选 $a=2, l=0, c=0, \mathrm{need}=0$：入口费 `val = 9 + A[2] + L[0] = 12`，加上第一条主路边 $(2,1)$ 的切口费 $a+l+c=2$，得到切口 $0$ 的状态：
  $$(a=2,\ l=0,\ b=0,\ \mathrm{need}=0,\ \mathrm{val}=14).$$

### 第二步：共享前方递推

- **第 $1$ 层（$p_1=1$，堵，无侧枝）**：消耗 $x=1$ 份已解锁释放，不产新释放（$y=0$），得 $a'=1, l'=0, b'=0, \mathrm{need}'=0$。局部费 $0$，切口费 $|b'|+a'+l'=1$，故 $\mathrm{val}=14+1=15$。
- **第 $2$ 层（终点 $p_2=0$，堵，无侧枝）**：检查终态 $l=0,\ a=1 \le 1,\ m=1-a-b-\mathrm{own}=0$，合法！局部费 $0$，更新 `answer = 15`。

### 第三步：汇总最终步数

加上主路固定机器人步数 $D=2$，最终答案 $= 15 + 2 = \mathbf{17}$！

对应的一条真实 17 步动作序列：
1. 机器人 $2 \to 3 \to 5$（$2$ 步）；
2. 障碍 $4 \to 2 \to 3 \to 6$（$3$ 步，此时 $\{2,3,4,5\}$ 空）；
3. 机器人 $5 \to 3 \to 2 \to 4$（$3$ 步，在 $4$ 停车）；
4. 障碍 $1 \to 2 \to 3 \to 5$（$3$ 步），障碍 $0 \to 1 \to 2 \to 3$（$3$ 步，此时 $\{0,1,2,4\}$ 空）；
5. 机器人 $4 \to 2 \to 1 \to 0$（$3$ 步）。

合计 $2 + 3 + 3 + 3 + 3 + 3 = \mathbf{17}$ 步，与棋盘 BFS 完全吻合。

---

## 八、复杂度分析与 $n=999$ 运算量、内存分项估算

### 8.1 渐近复杂度推导

- **入口阶段**：$s$ 的所有孩子子树互不相交，各后方分量内第一分叉 $u$ 的孩子子树也互不相交，因此所有候选 $y$ 的子树大小之和为 $O(n)$，从而合法的 $(y, m)$ 对总计只有 $O(n)$ 组。每组有常数（至多 $25$）种停车付款方式，每种排序 $O(n\log n)$、二维枚举 $(a, l)$ 为 $O(n^2)$，总计 **$O(n^3)$ 时间、$O(n^2)$ 空间**。
- **前方阶段**：每个切口上 $k = a+l \in [0, O(n)]$、$|b| \in [0, O(n)]$、$\mathrm{need} \in \{0,1\}$，加上九标签压缩，单层活跃状态数 $O(n^2)$。
  - 若第 $i$ 层是车站，侧枝有 $H_i$ 个初始空点，每个输入状态枚举 $O(1 + H_i)$ 种选法，耗费 $O(n^2 (1 + H_i))$；
  - 若 $[i, j]$ 是长度 $r$ 的二度走廊，每个输入状态耗费 $O(r+1)$，整段耗费 $O(n^2 (r+1))$。
  - 所有车站的 $1+H_i$ 与所有走廊的 $r+1$ 之和为 $O(n)$，因此单轮前方递推总时间为 **$O(n^3)$**；两层轮换存储，空间 **$O(n^2)$**。
- **预算重试轮数**：
  - 冻结版 `FriendInitialized.cpp` 采用分档预算（$n \to 6n \to 24n \to \infty$ 加至多 $2$ 次低档和 $3$ 次高档自适应试探），总轮数严格 $\le 9$（见 `BudgetRounds.lean` 定理 `nine_rounds`），仍是常数倍；
  - 工程候选版 `P2775-debug-parser-safe.cpp` 先做至多 $1$ 次宽度 $96$ 的试算（寻找合法可行上界 $B$），再做 $1$ 次精确 DP（预算 $B-1$，试算失败则预算 $\infty$），总轮数至多 $2$ 轮，且前置 `gaps` / `potentials` / `bounds` 均为 $O(n^2)$，整体仍为 **$O(n^3)$ 时间、$O(n^2)$ 空间**。

**入口枚举确有三次量级的树族。** 令 $m\ge 6$（避开小图 BFS 分流），从 $s$ 向后接两条各 $m$ 点的链，一条全空、一条全堵。向前接 $m+1$ 点全堵链，末点为 $t$，首点 $w$ 另接一片空叶。共 $n=3m+3$ 点。以下分析[工程候选](debug-reviewed/P2775-debug-parser-safe.cpp) 的 `entries()` 循环，按调用 `offer` 的次数计，包括进入函数后被过滤的调用。

$D=m+1$，总空点数含 $s$ 为 $m+2$，故通过 `required[0]`（至多 $D$）的早退检查。前方有一份空点，$w$ 原堵，可以前探。首层可停车，`reach[0]=2`，`tasks[1]=m+2`，`centers[1]=0`，入口表宽 `M=m+3`。只数前探且 `r=z=NONE`。任选一条后臂作为当前臂，调配后在其中留 $j=1,\dots,m$ 个空点，对臂留 $m-j$ 个，都满足容量条件。此时可用表长为 $m-j$，锁定表含当前臂和 $s$，共 $j+1$ 份。枚举下界 `lo=1`，上界 `cap=m+2`，故 $a=1,\ldots,m-j$ 与 $l=0,\ldots,j+1$ 的所有组合都进 `offer`。两臂合计给出下界
$$
2\sum_{j=1}^{m}(m-j)(j+2)=\frac{m(m-1)(m+7)}{3}.
$$
结合入口上界，按算法随规模增长的通常分析，最坏入口枚举为 $\Theta(n^3)$。实际程序限定 $n<1000$。$m=332$ 时这一子集有 $12{,}417{,}796$ 次，全部入口有 $13{,}735{,}841$ 次。另一例从 $s$ 沿含分叉点的 $114$ 点全空链到分叉，再接 $262$ 点全空臂和 $238$ 点全堵臂。$s$ 另接 $34$ 点空链，前方为 $349$ 点全堵链，$w$ 另接一片空叶。实测共 $87{,}954{,}675$ 次。见[生成与计数程序](validation/errata/run.py)和[日志](validation/errata/checks.log)。实测值不代表绝对最大值，也不能保证任意输入的评测用时。

### 8.2 代入 $n=999$ 的分项估算（区分上界、实用估计与实测）

> **重要提醒**：请勿把 $O(n^3)$ 直接等同于 $999^3 \approx 10^9$ 条 CPU 指令，也**绝不要**把 Lean 形式化中为了方便机械求和而使用的极粗抽象事件上界（`28,825,920,241 * n^3`）当成真实运行时间——形式化上界是对模型抽象事件逐层放大十余倍乘积得到的保守界，而真实算法里各个维度（如后方点数 $P$ 与前方点数 $Q = n - P$）相互制约，不可能同时取满。

下面针对 $n=999$ 逐个实际循环拆解，严格标明**严格保守代数上界**、**实用结构估计**与**本地实测数值**：

| 模块 / 指标 | 严格保守代数上界（$n=999$） | 实用结构估计（典型对抗树） | 本地实测数据（来源） |
|---|---|---|---|
| **入口 $(y,m)$ 组数** | $\sum_y \lvert Y\rvert \le 3n \approx 3{,}000$（无前探浅层强制 $m=Y_0$，前探与深层各分担一份线性体积） | 通常几十至几百组；同色叶子剪枝后显著更少 | 999 点入口最大维度例 `parser-entry-999.in`：$M=501$，耗时极短，总 `peakWS=7.473 MiB`（`DEBUG-PARSER-REPORT.md`） |
| **入口二维 $(a,l)$ 与 `init` 表** | 候选版三角表 $M \le \lfloor(n+2)/2\rfloor + 1 = 501$，6 平面总格数 $\le 6 \times 501 \times 502 / 2 = 754{,}506$ 个 `int`（约 $3.02\text{ MB}$）；单组 $(y,m)$ 的 25 种付款最坏内循环 $\le 25 \times 501 \times 502 / 2 \approx 3.14 \times 10^6$ 次，但全树 $(y,m)$ 合计受 $H+U \le n$ 制约 | 入口表格数只计存储，同一格可以收到多次 `offer`。上节的深分叉例实测 87,954,675 次调用 | `suite.log` 中 `entry-500.in`：`init=566,370` 格，有效入口 `4,049` 项，总耗时 `0.0309 s` |
| **单层活跃键数 $(k,b,\mathrm{need})$** | **候选版条带严格证明上界**：设已过 $P$ 点、剩 $Q=n-P$ 点，有 $x_0+k \le \lfloor(3n+4)/4\rfloor = 750$（$W=751$）、$k \le \lfloor(n+2)/2\rfloor = 500$，单层不同键数严格 $\le 2\sum_{k=0}^{500}(751-k) = \mathbf{502{,}002}$。<br>**冻结版**：无跨行/后缀松弛，最坏 `where` 槽数 $2(K_{\max}+1)(K_{\max}+H_{\max}+1)$ 可达约 $10^6$ | 冻结版无限预算轮在 `comb` 树可达 $5 \times 10^5$ 行；候选版经后缀松弛与跨行支配过滤后通常仅几十至几千行 | **冻结版** `comb-273-378-105-1.in`：实测峰值 **539,376 行**、**1,771,284 标签**（`DEBUG-REPORT.md`）；<br>**候选版** 79 例套件 `suite.log` 最大为 `mixed-01.in`：**3,203 行**、**7,872 标签**、`maxCount=7`；同份 `comb` 树仅 **18 行**、**19 标签** |
| **单行标签数与 `Row::add`** | 严格 $\le 9$ 个标签（5 边界 + 4 中间），每次 `Row::add` 扫描 $\le 9$ 槽，常数次比较与压缩 | 实测平均每行约 $1.1 \sim 3.5$ 个标签，极少数行达 $7 \sim 8$ | `suite.log` 最大单行标签 `maxCount=8`；合成满载压力 `review-capacity.log` 验证 502,002 行中 $k \ge 8$ 行均达 9 标签且无越界 |
| **车站 `station` 与走廊 `corridor` 枚举** | 车站每标签枚举 $\le 2$（`give`）$\times 4$（无停/停+优惠分支）$\times 3$（$y$）$\times (H_i+1)$，跨全树 $\sum(H_i+1) \le 2n$；走廊每标签 $\le 2 \times (r+1)$ 次 `save/put`。若把全树每层都按 502,002 行 $\times 9$ 标签乘以 $n$，极端不可达松弛积约 $4.5 \times 10^9$ 次内层尝试（实际 $P$ 和 $Q$ 不可同时达峰且单层不可能全部 9 标签满载） | 候选版在 999 点对抗树上实际总 `put` 次数多在 $10^5 \sim 10^7$ 量级；冻结版在 15 组 999 压力例中多为 $0.1 \sim 1.0\text{ s}$ | 冻结版 `stress-verified.log` 15 组 999 例耗时 **108–969 ms**（但 `comb-273` 曾达 **110.49 s**）；候选版 `suite.log` 79 例最长 `mixed-01.in` 仅 **0.2863 s** |
| **走廊 `cache`（冻结版）** | 冻结版当 $r \ge 8$ 且 `cur.size()>=64` 时分配 `3*(r+1)*(2n+1)` 个 `int`（$n=999$ 最坏约 $3 \times 1000 \times 1999 \times 4 \approx 24\text{ MB}$）；候选版未开该大缓存 | 冻结版长链上显著减少重复走链；候选版因状态极少直接扫链更快 | `stress-verified.log` 含长链例 `extra-999-*` 在冻结版为 486–969 ms |
| **预算轮数** | 冻结版 $\le 9$ 轮；候选版 $\le 2$ 轮（1 次宽度 96 试算 + 1 次精确轮） | 大多数例 $1 \sim 2$ 轮结束 | 候选版试算失败也会安全回退无限制精确轮（40 点试算偏大例 `review-trial.log`：试算 113，精确轮正确修正为 103） |
| **直接寻址初始化与峰值内存** | **候选版条件性动态分配上界**（64 位 GCC 16.2 / libstdc++，`sizeof(Row)=64 B`，每页 1024 行）：两层页 $64{,}356{,}352\text{ B}$ + 条带 $2{,}008{,}008\text{ B}$ + `suffix` $3{,}992{,}004\text{ B}$ + `init` $3{,}018{,}024\text{ B}$ + 试算 $1.5\text{ MiB}$ + 辅助 $1\text{ MiB}$ = **$75{,}995{,}828\text{ B} \approx 72.48\text{ MiB}$**（详见 `DEBUG-REPORT.md` 第 5 节） | 合法 999 点树实测工作集通常 $5 \sim 8\text{ MiB}$ | **冻结版** `comb-273-378-105-1.in` 实测 `peakWS=144.703 MiB`（扩容瞬间 196.8 MB）；<br>**候选版** `suite.log` 79 例最大 `peakWS=6.852 MiB`（`rear.in`）、最大 `peakLive=2,746,576 B`（`entry-500.in`）；高频分配例 `parser-churn.log` 累计申请 151.4 MB（132,631 次）但同时存活峰值仅 **268,804 B**、`peakWS=4.918 MiB` |

---

## 九、版本区分、编译方式与实测基准

### 9.1 编译命令

所有版本均为标准 C++17 单文件，使用纯 `-O2` 编译：

```bash
g++ -std=c++17 -O2 debug-reviewed/P2775-debug-parser-safe.cpp -o solver
```

（若编译冻结形式化基准版，将文件名换为 `verified-591/FriendInitialized.cpp` 即可。）

### 9.2 四个本地版本的严格区分

| 版本 | SHA256 | 正确性证据 | 内存与输入防护现状 | 使用建议 |
|---|---|---|---|---|
| `debug-reviewed/P2775-debug-parser-safe.cpp` | `2778e252...332e` | 对冻结数学 DP 完成了手工等价审计；11,000 组答案为 2 专项测试、79 份套件、120 组加噪图 BFS 对照全通过；**未获 Lean 形式化验证** | 64 位 libstdc++ 布局下合法树动态分配条件性上界约 72.48 MiB；具备输入范围校验、无向边去重/去自环、起点连通分量筛选、树边数检查及 $N \le 18$ 棋盘 BFS 分流 | **当前建议工程候选版**（尚未获得官方平台 AC） |
| `verified-591/FriendInitialized.cpp` | `89655edc...38c` | **Lean 4.19.0 591/591 从零重编全通过**（对应源级数学模型）；[既有验证报告](VALIDATION-REPORT.md)记录 $n\le 10$ 全非同构树 **6,633,117** 次真实 BFS、50,000 随机 BFS、5,000 中型、2,000 定向全一致 | 合法大树（如 `comb-273`）实测可达 144.7 MiB（超出 125 MB 限制），且无异常输入防护 | **形式化验证冻结基准版**（用于学术核对与基准对照） |
| `P2775-pirten-r6-submit.cpp` | `15e9a0a1...a36` | 跑通 6,633,117 BFS 与大例对照，但新增剪枝**未逐条完成独立数学审计**，也未纳入 Lean | 实测内存约 5–9 MiB | **仅作实验速度对照，不作为已证明版本** |
| `debug-reviewed/P2775-strict-input-diagnostic.cpp` | — | 遇重复边、非对称邻接、自环、非树或尾随输入即抛异常（RE） | 仅用于排查输入格式 | **仅诊断工具，不可作为正式算法提交** |

### 9.3 本机实测基准对照

#### （1）冻结版 `FriendInitialized.cpp` 15 组 999 点压力实测（来源：`validation/stress-verified.log`，纯 GCC 16.2.0 `-std=c++17 -O2`，原生 stdin 重定向）

| 压力用例 | 耗时（ms） | 输出 | 压力用例 | 耗时（ms） | 输出 |
|---|---:|---:|---|---:|---:|
| `extra-999-299-233-0.in` | 901 | 31755 | `perf-fork-999.in` | 464 | 51206 |
| `extra-999-299-233-1.in` | 969 | 29597 | `perf-late-999.in` | 329 | 53212 |
| `extra-999-333-221-0.in` | 486 | 39073 | `perf-many-999.in` | 207 | 50781 |
| `extra-999-333-221-1.in` | 544 | 36319 | `perf-path-999.in` | 160 | `No solution!` |
| `perf-comb-999.in` | 809 | 916 | `perf-probe-999.in` | 108 | 5 |
| `perf-cube-999.in` | 294 | 52961 | `perf-star-999.in` | 117 | 5 |
| `perf-dense-999.in` | 290 | 22405 | `perf-twins-999.in` | 250 | 66346 |
| `perf-fan-999.in` | 567 | 20700 | | | |

#### （2）原版 / 冻结优化版 / 工程候选 / 实验对照 `Pirten r6` 同场对比（来源：`BENCHMARK.md` 与 `debug-reviewed/DEBUG-REPORT.md`）

| 999 点输入 | proof9 原版 / 冻结版 | 低内存工程候选（`debug-fixed` / `parser-safe`） | 实验对照 `Pirten r6`（未完全审计） |
|---|---:|---:|---:|
| `perf-dense-999` | 26.573 s（原版）/ 0.196 s（Dot 优化） | — | 0.055 s |
| `perf-comb-999` | 0.845 s（原版）/ 0.588 s（Dot 优化） | — | 0.035 s |
| `perf-fan-999` | 1.267 s（原版）/ 0.379 s（Dot 优化） | — | 0.024 s |
| `comb-273-378-105-1.in` | 110.49 s / `144.703 MiB`（冻结版） | **0.0397 s / `6.102 MiB`**（输出 `32042`） | 0.0341 s / `6.281 MiB` |
| `mixed-01.in`（79 套件最慢） | — | **0.2863 s / `6.008 MiB`**（输出 `5300`） | 0.3002 s / `6.508 MiB` |

#### （3）正式题意与异常输入工程防御的界限

在 `debug-reviewed/DEBUG-PARSER-REPORT.md` 中，自造了两类超出规范简单树邻接表约定的**独立工程测试**（**不是**官方隐藏评测数据）：
- **5 点重复邻接例**（物理链 $0\text{--}1\text{--}2\text{--}3\text{--}4$，后三条边各列 224 次）：无输入去重的 `P2775-debug-fixed.cpp` 因 `collect` 指数重复遍历飙升至 `134.293 MiB`，而 `P2775-debug-parser-safe.cpp` 归一化后仅 `4.758 MiB`（`0.0113 s`），均输出 `2`；
- **4 点重复末边例**（`4 0 2`，末边 $2\text{--}3$ 重复列两次）：物理树无解，无防护版把点 $3$ 重复计为两份供应误输出 `5`，防护版正确输出 `No solution!`。

另有**起点冲突**的扩展行为。单点 $s=t=0$ 且 $h[0]=0$ 表示机器人和障碍重叠，违反 §1.1。冻结版先拒绝该初态，输出 `No solution!`。工程版先置 `h[s]=1`，再判 `S==T`，输出 `0`。合法单点输入两版都输出 `0`。清洗策略未纳入冻结 Lean 证明，详见[输入防护报告](debug-reviewed/DEBUG-PARSER-REPORT.md)。

在用户反馈的外部评测现象中，无输入防护版出现 `#1/#2 AC、#3 WA（输出 4 期望 2）、#4/#5/#6 MLE`，严格诊断版使 `#4/#5/#6` 由 MLE 变为 RE、`#3` 仍 WA；同时 11,000 组针对答案为 2 的合法树测试在三份求解器上全部一致。以上现象提示可能存在输入异常或尚未查明的其他原因，但**不能据此宣称官方题目或测试数据已被证明错误**，也不应做任何针对评测点的特判。

---

## 十、完整可编译源码

下面优先给出当前建议使用的最新工程候选版完整代码（低内存页式条带 + 输入规范化防御），随后完整附上对应 Lean 591 模块的冻结基准源码。两份代码均与本地冻结/复核文件逐字节一致，未作任何改动。

### 10.1 推荐工程候选版：`debug-reviewed/P2775-debug-parser-safe.cpp`

- 字节数：`25,619`；SHA256：`2778e252668ff9a6b599e8804fb22a7bade1567f16047fa412ab5cf1cd88332e`
- 证据范围：相对冻结数学 DP 的手工等价审计 + 64 位 libstdc++ 约 72.48 MiB 条件性动态分配证明 + 本地大规模实测；**未纳入 Lean 形式化，尚未确认官方 AC**。

```cpp
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <memory>
#include <utility>
#include <vector>
using namespace std;

namespace robot {
using V = vector<int>;
using Graph = vector<V>;
constexpr int INF = 1000000000;
int len(const V& a) { return (int)a.size(); }
V prefix(V a) {
    sort(a.begin(),a.end());
    V p(1);
    p.reserve(a.size()+1);
    for(int x:a) p.push_back(p.back()+x);
    return p;
}
struct Branches {
    V h[2]; // occupied / free depths
    void order() { for(V& a:h) sort(a.begin(),a.end()); }
    int size() const { return len(h[0])+len(h[1]); }
    int count() const { return len(h[1]); }
    V adjust(int m,int& cost) const {
        int out=count()-m;
        if(out>=0) {
            for(int i=0;i<out;i++) cost+=h[1][i];
            return V(h[1].begin()+out,h[1].end());
        }
        V v=h[1];
        for(int i=0;i<-out;i++) cost+=h[0][i],v.push_back(h[0][i]);
        sort(v.begin(),v.end());
        return v;
    }
};
struct State { int a,l,b,need,val; };
// A row has at most five boundary and four interior labels.
struct Row {
    int next;
    short k,b;
    unsigned char need,count;
    short avail[9];
    int price[9];
    void reset(int K,int B,int N,int link) {
        k=K; b=B; need=N; next=link; count=0;
    }
    void add(int a,int val) {
        int m=INF;
        for(int i=0;i<count;i++) {
            int x=avail[i];
            if(x>=a && price[i]<=val) return;
            if(x>=2 && k-x>=3) m=min(m,price[i]);
        }
        if(a>=2 && k-a>=3) {
            if(val>=m+4) return;
            m=min(m,val);
        }
        int j=0;
        for(int i=0;i<count;i++) {
            int x=avail[i],p=price[i];
            if(x<=a && p>=val) continue;
            if(x>=2 && k-x>=3 && p>=m+4) continue;
            avail[j]=x;
            price[j++]=p;
        }
        assert(j<9);
        avail[j]=a;
        price[j]=val;
        count=j+1;
    }
};
// Only the current and the next block boundary are live. Pages never move
// and no flat copy of the labels is made when a boundary is complete.
static_assert(sizeof(Row)<=64);
struct Layer {
    static constexpr int page=1024;
    vector<unique_ptr<Row[]>> pages;
    int used=0;
    Row& operator[](int j) { return pages[j/page][j%page]; }
    void append(int k,int b,int need,int link) {
        if(used==int(pages.size())*page) pages.emplace_back(new Row[page]);
        (*this)[used++].reset(k,b,need,link);
    }
};
struct Solver {
    const Graph& g;
    const V& h; // 1 = free, including the robot
    int n,s,t,D;
    V line,tasks,holes;
    vector<V> where;
    vector<Branches> side;
    Layer rows,cur;
    int base=0;
    bool active=false;
    V head;
    struct Best { int any,lock,low[3]; };
    vector<Best> best;
    vector<State> beam;
    V init;
    int M=0,stride=0;
    bool canUnlock=false;
    int at(int j,int a,int k) const {
        return j*stride+(canUnlock?k*(k+1)/2:0)+a;
    }
    template<class Visit> void each(int i,Visit visit) {
        if(i==1) {
            // Before the first block ordinary dominance is safe, the gap
            // rule is not needed. Read the immutable triangular table in
            // both passes without materializing another list of states.
            for(int j=0;j<6;j++) for(int k=0;k<M;k++) {
                int bestPrice=INF;
                for(int a=k;a>=(canUnlock?0:k);a--) {
                    int val=init[at(j,a,k)];
                    if(val>=bestPrice) continue;
                    bestPrice=val;
                    visit(State{a,k-a,-(j/2),j%2,val});
                }
            }
        } else if(trial) {
            for(auto state:beam) visit(state);
        } else {
            for(int j=0;j<cur.used;++j) {
                const Row& r=cur[j];
                for(int p=0;p<r.count;++p)
                    visit(State{r.avail[p],r.k-r.avail[p],r.b,r.need,r.price[p]});
            }
        }
    }
    int answer=INF, budget=INF;
    bool trial=false;
    V centers, reach, L, R, overlap;
    V required,span,last;
    // Between successive stops the robot crosses a straight segment.
    // Both tasks at the previous stop are still unavailable.
    void gaps() {
        required.resize(D+1);span.resize(D+1);
        last.resize(D+1);
        for(int i=1;i<D;i++) last[i]=side[i].size()?i:last[i-1];
        for(int i=D-1;i>=0;i--) {
            int r=D-i,w=r;
            for(int j=i+1;j<D && j-i+1<r;j++)
                if(side[j].size()) {
                    r=min(r,max(j-i+1,2+span[j]));
                    w=min(w,max(j-i+1,span[j]));
                }
            span[i]=w;
            required[i]=r;
        }
    }
    bool possible(int i,int total,int locked) const {
        int avail=total-locked;
        if(avail>=D-i) return true;
        if(avail<reach[i]) return false;
        int j=last[i+avail-1];
        return j>i && total>=2+span[j];
    }
    // Relax the locks in the suffix. z=k+b-need, indexed by z+holes.
    // Charge one per intervening cut toward a pending donation.
    vector<V> suffix;
    void potentials() {
        suffix.resize(D+1);
        suffix[D].resize(1);
        for(int j=D;j>1;) {
            int i=j;
            bool chain=j<D && !side[j].size();
            if(chain) while(i>1 && !side[i-1].size()) i--;
            if(i==1) break;
            auto& f=suffix[i-1];
            f.resize(holes[i]+tasks[i]+1);
            const auto& next=suffix[j];
            bool release=tasks[j+1]>D-j;
            int low=required[j]-holes[j+1], high=tasks[j+1]-centers[j+1];
            V p=prefix(side[i].h[1]);
            for(int z=-holes[i];z<=tasks[i];z++) {
                int& out=f[z+holes[i]];
                out=INF;
                if(!possible(i-1,z+holes[i],0)) continue;
                if(chain) {
                    int r=j-i+1,x=z,cost=0;
                    for(int u=i;u<=j;u++) {
                        x-=!h[line[u]];
                        cost+=abs(x);
                    }
                    int hi=min(release?r:0,high-x);
                    for(int y=max(0,low-x);y<=hi;y++)
                        out=min(out,cost+y*(y+1)/2+next[x+y+holes[j+1]]);
                } else {
                    for(int m=0;m<len(p);m++) for(int stop=0;stop<=(i<D);stop++) {
                        if(stop && z+holes[i]<2+span[i]) continue;
                        int b=z+h[line[i]]+m-1-stop;
                        int cost=p[m]+stop*(m?1:3)+abs(b);
                        for(int y=0;y<=(release?1+stop:0);y++) {
                            if(b+y<low || b+y>high) continue;
                            out=min(out,cost+y+(y==2)+next[b+y+holes[j+1]]);
                        }
                    }
                }
            }
            j=i-1;
        }
    }
    struct Choice {
        int score;
        State z;
        bool operator<(const Choice& v) const {return score<v.score;}
    };
    vector<Choice> picks;
    V slot, touched;

    // Costs from cut i, including the horizontal charge for this cut.
    void bounds(int i) {
        // b-need >= -F and >= mandatory prefix centers - prefix tasks - 2.
        base=max(-holes[i+1],centers[1]-centers[i+1]-tasks[1]+tasks[i+1]-2);
        int left=0,right=0,over=0;
        L[0]=R[0]=overlap[0]=0;
        for(int j=i+1;j<=D;j++) {
            for(int c=h[line[j]]+side[j].count();c--;left++)
                L[left+1]=L[left]+j-i;
            for(int c=1+(j<D && side[j].size());c--;right++)
                R[right+1]=R[right]+j-i;
            while(over<max(left,right)) {
                overlap[over+1]=overlap[over]+2*(j-i-1);
                over++;
            }
        }
        if(trial) {
            for(int key:touched) slot[key]=-1;
            touched.clear();
            picks.clear();
        }
    }
    Solver(const Graph& G,const V& H,int S,int T):
        g(G),h(H),n(len(H)),s(S),t(T),D(0) {}
    bool path(int u,int p) {
        line.push_back(u);
        if(u==t) return true;
        for(int v:g[u]) if(v!=p && path(v,u)) return true;
        line.pop_back();
        return false;
    }
    void collect(Branches& r,int u,int p,int dep) {
        r.h[h[u]].push_back(dep);
        for(int v:g[u]) if(v!=p) collect(r,v,u,dep+1);
    }
    // For fixed need and k the possible offsets form a strip of length
    // <= 1 + min(3P/2+2,3(n-P)/2) - k, where P counts prefix vertices.
    int& index(int k,int b,int need) {
        int width=(3*n+4)/4-k+1;
        int x=b-need-base;
        assert(0<=x && x<width);
        V& strip=where[2*k+need];
        if(strip.empty()) strip.assign(width,-1);
        return strip[x];
    }
    void put(int i,int a,int l,int b,int need,int val) {
        int k=a+l;
        if(val>budget) return;
        if(i==D) {
            if(!k && !b && !need) answer=min(answer,val);
            return;
        }
        int q=k+max(0,b), d=max(0,-b)+need, e=k+b;
        if(q>tasks[i+1] || d>holes[i+1]) return;
        int left=D-i;
        if(e+centers[i+1]-need>tasks[i+1]) return;
        // Resources before the next unlock, and the final stretch without a stop.
        if(!possible(i,e+holes[i+1]-need,l)) return;
        if(tasks[i+1]==left && l) return;
        // Besides horizontal transport, future side supplies cost >=1,
        // newly selected releases cost >=2. Center supplies are free.
        int extra=max(0,left-e-centers[i+1]+need)+max(0,left-e-holes[i+1]+need);
        int lb=val+R[q]+L[d]+need*(i-1)+extra;
        // Reduced-balance relaxation plus unavoidable overlap of
        // carried releases and initial debt on future cuts.
        {
            int f=suffix[i][e-need+holes[i+1]];
            if(f==INF) return;
            lb=max(lb,val+k+abs(b)+i*need+f+overlap[min(k,d-need)]);
        }
        if(lb>budget) return;
        if(trial) {
            int key=(e+n)*9+min(2,a)*3+min(2,l);
            int& j=slot[key];
            if(j<0) {
                j=(int)picks.size();
                touched.push_back(key);
                picks.push_back({lb,{a,l,b,need,val+k+abs(b)}});
            } else if(lb<picks[j].score) picks[j]={lb,{a,l,b,need,val+k+abs(b)}};
            return;
        }
        int& z=index(k,b,need);
        if(z==-1) {
            z=rows.used;
            rows.append(k,b,need,head[k]);
            head[k]=z;
        }
        rows[z].add(a,val+k+abs(b));
    }
    void advance() {
        active=false;
        if(trial) {
            beam.clear();
            auto end=picks.begin()+min(96,(int)picks.size());
            partial_sort(picks.begin(),end,picks.end());
            for(auto it=picks.begin();it!=end && it->score<INF;it++) beam.push_back(it->z);
            active=!beam.empty();
            return;
        }
        // Same e=k+b and need. A cheaper label with no more k or l
        // can spend fewer x until the two k's coincide.
        fill(best.begin(),best.end(),Best{INF,0,{INF,INF,INF}});
        for(int k=0;k<=n;++k) {
            for(int j=head[k];j!=-1;j=rows[j].next) {
                auto& r=rows[j];
                index(k,r.b,r.need)=-1;
                auto& w=best[r.need*(2*n+1)+k+r.b+n];
                int kept=0;
                for(int p=0;p<r.count;p++) {
                    int a=r.avail[p],l=k-a,v=r.price[p];
                    if((w.any<=v && w.lock<=l) || w.low[min(l,2)]<=v) continue;
                    r.avail[kept]=a;
                    r.price[kept++]=v;
                    if(v<w.any || (v==w.any && l<w.lock)) w.any=v,w.lock=l;
                    for(int t=l;t<3;t++) w.low[t]=min(w.low[t],v);
                }
                r.count=kept;
                if(kept) active=true;
            }
            head[k]=-1;
        }
        swap(cur,rows);
        rows.used=0;
    }
    // Uncompressed special entry. d is the distance from s to the fork u.
    void entries() {
        int w=line[1], H=side[0].count()+1;
        M=min({H+2,tasks[1],tasks[1]-centers[1]+2})+1;
        canUnlock=tasks[1]>D;
        stride=canUnlock?M*(M+1)/2:M;
        init.assign(6*stride,INF);
        auto offer=[&](int a,int l,int c,int need,int val) {
            if(a+l>=M || (!canUnlock && l) || max(c,need)>holes[1]) return;
            if(a+l>tasks[1]-centers[1]+c || !possible(0,a+l+holes[1]-c,l)) return;
            int& z=init[at(2*c+need,a,a+l)];
            z=min(z,val+a+l+c);
        };
        V rear=side[0].h[1];
        rear.push_back(0);
        V p=prefix(move(rear));
        for(int l=0;l<len(p);l++) offer(0,l,0,0,p[l]);

        enum {G,S,F,Y,NONE}; // pay a parking task from one of four sources
        auto fork=[&](int u,int parent,int root,int d,int blocked,int chainCost,bool probe) {
            Branches other;
            if(d) {
                for(int v:g[s]) if(v!=w && v!=root) collect(other,v,s,1);
                other.order();
            }
            bool leaf[2]={};
            for(int y:g[u]) if(y!=parent) {
                // Equal-color leaves give identical inner and peer multisets.
                if(g[y].size()==1) {
                    if(leaf[h[y]]) continue;
                    leaf[h[y]]=true;
                }
                Branches inner,peer;
                for(int v:g[y]) if(v!=u) collect(inner,v,y,1);
                for(int v:g[u]) if(v!=parent && v!=y) collect(peer,v,u,1);
                inner.order(); peer.order();
                int y0=inner.count()+h[y];
                for(int m=1;m<=inner.size()+1;m++) {
                    int remain=y0+peer.count()-blocked-m;
                    if(remain<0 || remain>peer.size() || (!probe && !d && m!=y0)) continue;
                    if(probe && h[w] && m==y0) continue;
                    int cost=2*(d+1+probe)+chainCost+abs(m-y0);
                    V yy=inner.adjust(m-1,cost);
                    for(int& x:yy) ++x;
                    yy.insert(yy.begin(),1);
                    V gg=peer.adjust(remain,cost);
                    const V& ss=other.h[1];
                    for(int r=0;r<=NONE;r++) for(int z=0;z<=NONE;z++) {
                        if(r!=NONE && !peer.size()) continue;
                        if(z!=NONE && (!d || !other.size())) continue;
                        if((r==Y && !d) || (z==Y && r==NONE)) continue;
                        int cg=(r==G)+(z==G), cs=(r==S)+(z==S);
                        int cy=(r==Y)+(z==Y), c=(r==F)+(z==F);
                        if(cg>len(gg) || cs>len(ss) || cy>len(yy)) continue;
                        int price=cost+2*((r!=NONE)+(z!=NONE));
                        for(int i=0;i<cg;i++) price+=gg[i];
                        for(int i=0;i<cs;i++) price+=ss[i];
                        for(int i=0;i<cy;i++) price+=yy[i];
                        int payU[]={-1,d+1,d+1,3,0};
                        int payS[]={d+1,-1,1,d+1,0};
                        price+=payU[r]+payS[z];
                        if(c>holes[1]) continue;
                        V ready,locked;
                        ready.reserve(H+2);
                        if(canUnlock) locked.reserve(H+2);
                        for(int i=cg;i<len(gg);i++) ready.push_back(gg[i]+d);
                        for(int i=cs;i<len(ss);i++) ready.push_back(ss[i]);
                        for(int i=cy;i<len(yy);i++)
                            (r!=NONE || z!=NONE ? ready:locked).push_back(yy[i]+d);
                        locked.push_back(0); // s
                        for(int i=1;i<=d;i++) (z!=NONE?ready:locked).push_back(i);
                        if(r!=NONE) (z!=NONE?ready:locked).push_back(d+1);
                        if(z!=NONE) locked.push_back(1);
                        int lo=max(0,reach[0]+c-holes[1]);
                        int cap=min(M-1,tasks[1]-centers[1]+c);
                        if(lo>min(cap,len(ready))) continue;
                        V A=prefix(move(ready)),L=canUnlock?prefix(move(locked)):V{0};
                        int need=probe && !h[w];
                        for(int a=lo;a<len(A) && a<=cap;a++)
                            for(int l=0;l<len(L) && a+l<=cap;l++)
                                offer(a,l,c,need,price+A[a]+L[l]);
                    }
                }
            }
        };
        if(g[s].size()>=3) {
            fork(s,w,-1,0,0,0,false);
            if(w!=t && (h[w] || holes[1])) fork(s,w,-1,0,0,0,true);
        }
        for(int v:g[s]) if(v!=w) {
            int u=v,par=s,d=1,blocked=0,sum=0;
            while(g[u].size()==2) {
                if(!h[u]) {blocked++;sum+=d;}
                int next=g[u][0]^g[u][1]^par;
                par=u;u=next;d++;
            }
            if(g[u].size()<3) continue;
            if(!h[u]) {blocked++;sum+=d;}
            fork(u,par,v,d,blocked,blocked*d-sum,false);
        }
    }
    void station(int i) {
        V p=prefix(side[i].h[1]);
        int C=len(p)-1;
        if(i==D) {
            // All incoming releases must be consumed, the donor must
            // be settled, and b' must vanish. This fixes m uniquely.
            each(i,[&](State s0) {
                auto [a,l,b,need,v]=s0;
                if(l || a>1) return;
                int dc=need && h[t], ds=need-dc;
                int own=(h[t] || (i==1 && need))-dc;
                int m=1-a-b-own;
                if(m>=0 && m+ds<=C)
                    answer=min(answer,v+p[m+ds]+need*(i-1));
            });
            active=false;
            return;
        }
        bounds(i);
        bool release=tasks[i+1]>D-i;
        each(i,[&](State s0) {
            auto [a,l,b,need,v]=s0;
            int center=h[line[i]] || (i==1 && need);
            for(int give=0;give<=need;give++) {
                int dc=give && h[line[i]], ds=give-dc, own=center-dc;
                int rem=need-give;
                int hi=min(C-ds,tasks[i+1]-centers[i+1]+rem+2-(a+l+b+own));
                for(int m=0;m<=hi;m++) {
                    int fee=v+p[m+ds]+give*(i-1);
                    if(fee>budget) break;
                    // Without parking, greedily spend a release. With
                    // parking, also keep the last local discount.
                    int x=min(a,1);
                    int B=b+m+own-1;
                    if(!l || release) {
                        put(i,a-x,l,B+x,rem,fee);
                        if(release) put(i,a-x,l+1,B+x,rem,fee);
                    }
                    int top=min(a,2);
                    for(x=min(a,2-(m>0));x<=top;x++) {
                        int extra=m && x<2?1:3;
                        int A=a-x+l, bb=B-1+x;
                        put(i,A,0,bb,rem,fee+extra);
                        if(release) {
                            put(i,A,1,bb,rem,fee+extra);
                            put(i,A,2,bb,rem,fee+extra+1);
                        }
                    }
                }
            }
        });
        advance();
    }
    // No side edges from i through j. The next projection is a station or t.
    void corridor(int i,int j) {
        bounds(j);
        int first=i;
        while(first<=j && !h[line[first]]) first++;
        each(i,[&](State s0) {
            auto [a,l,b,need,v]=s0;
            for(int give=0;give<=int(need && first<=j);give++) {
                int cost=v+give*(first-1),A=a,B=b;
                for(int u=i;u<=j;u++) {
                    int c=(h[line[u]] || (u==1 && need))-(give && u==first);
                    int x=A>0;
                    A-=x;
                    B+=c-1+x;
                    if(u<j) cost+=A+l+abs(B);
                }
                int lim=min(j-i+1,tasks[j+1]-A-l-max(0,B));
                if(tasks[j+1]==D-j) lim=min(lim,0);
                if(cost>budget) continue;
                for(int y=0;y<=lim;y++) {
                    int v2=cost+y*(y-1)/2;
                    if(v2>budget) break;
                    put(j,A,l+y,B,need-give,v2);
                }
            }
        });
        advance();
    }
    int run() {
        if(!h[s]) return -1;
        path(s,-1);
        D=len(line)-1;
        if(all_of(line.begin(),line.end(),[&](int u){return h[u];})) return D;
        side.resize(D+1);
        centers.resize(D+2);reach.resize(D+1);L.resize(n+1);R.resize(n+1);
        tasks.resize(D+2);holes.resize(D+2);
        for(int i=D;i>=0;i--) {
            for(int u:g[line[i]]) if((!i || u!=line[i-1]) && (i==D || u!=line[i+1]))
                collect(side[i],u,line[i],1);
            tasks[i]=tasks[i+1]+1+(i<D && side[i].size());
            holes[i]=holes[i+1]+h[line[i]]+side[i].count();
            centers[i]=centers[i+1]+h[line[i]];
            if(i) reach[i-1]=min(1+reach[i],i<D && side[i].size()?2:INF);
        }
        gaps();
        if(holes[0]<required[0]) return -1;
        head.assign(n+1,-1);best.resize(4*n+2);
        where.resize(2*(n+1));
        potentials();
        overlap.resize(n+1);
        entries();
        auto sweep=[&](){
            active=true;
            for(int i=1;i<=D && active;) {
                bool first=i==1;
                if(i==D || side[i].size()) station(i++);
                else {
                    int j=i;
                    while(j+1<D && !side[j+1].size()) j++;
                    corridor(i,j);
                    i=j+1;
                }
                if(first && !trial) V().swap(init);
            }
        };
        // Only a complete path gives an upper bound. Then prove optimality
        // by running the exact DP with that bound (or no bound on failure).
        if(n>=40 && tasks[1]>D) {
            // Reuse the immutable entrance on the exact pass.
            beam.reserve(96);
            trial=true;
            slot.assign((2*n+1)*9,-1);
            sweep();
            if(answer<INF) budget=answer-1;
            trial=false;
            V().swap(slot);
            V().swap(touched);
            vector<Choice>().swap(picks);
            vector<State>().swap(beam);
        }
        sweep();
        return answer==INF?-1:answer+D;
    }
};
}
#ifndef ROBOT_TEST
// Exact configuration BFS for modest state spaces. This does not use
// trajectory normalization, DP clipping, or expected judge answers.
int exactSmall(const robot::Graph& g,const robot::V& h,int s,int t) {
    int n=g.size(),M=1<<n;
    int start=0;
    for(int i=0;i<n;i++) if(i!=s&&!h[i]) start|=1<<i;
    vector<int> dist(n*M,-1),q;
    auto push=[&](int x,int m,int d) {
        int k=x*M+m;
        if(dist[k]<0) {dist[k]=d;q.push_back(k);}
    };
    push(s,start,0);
    for(size_t j=0;j<q.size();j++) {
        int id=q[j],r=id/M,m=id%M,d=dist[id];
        if(r==t)return d;
        for(int x=0;x<n;x++) if(x==r||(m>>x&1))
            for(int y:g[x]) if(y!=r&&!(m>>y&1)) {
                if(x==r) push(y,m,d+1);
                else push(r,m^(1<<x)^(1<<y),d+1);
            }
    }
    return -1;
}
int main() {
    using namespace std;
    ios::sync_with_stdio(false); cin.tie(nullptr);
    int n,s,t;
    if(!(cin>>n>>s>>t))return 0;
    // Validate before any allocation; the problem explicitly bounds numbers.
    if(n<=0||n>=1000||s<0||s>=n||t<0||t>=n) {
        cerr<<"Invalid vertex count or endpoint\n"; return 0;
    }
    robot::V h(n);
    vector<pair<int,int>> edges;
    for(int i=0;i<n;i++){
        int m;
        if(!(cin>>h[i]>>m)||h[i]<0||h[i]>1||m<0||m>=1000) {
            cerr<<"Invalid adjacency header\n";return 0;
        }
        for(int j=0;j<m;j++){
            int v;
            if(!(cin>>v)||v<0||v>=n) {
                cerr<<"Invalid adjacency endpoint\n";return 0;
            }
            if(i!=v)edges.emplace_back(min(i,v),max(i,v));
        }
    }
    // Each physical connection is undirected. Duplicate listings and
    // self loops do not create additional moves or new vertices.
    sort(edges.begin(),edges.end());
    edges.erase(unique(edges.begin(),edges.end()),edges.end());
    robot::Graph g(n);
    for(auto [x,y]:edges)g[x].push_back(y),g[y].push_back(x);
    h[s]=1; // The stated robot occupies s, not a second obstacle.
    // Restrict to the component that can actually affect the robot.
    robot::V id(n,-1),ord={s};id[s]=0;
    for(int i=0;i<(int)ord.size();i++)
        for(int v:g[ord[i]])if(id[v]<0)id[v]=ord.size(),ord.push_back(v);
    if(id[t]<0){cout<<"No solution!\n";return 0;}
    robot::Graph G(ord.size());robot::V H(ord.size());
    int m=0;
    for(int x:ord){H[id[x]]=h[x];for(int v:g[x])G[id[x]].push_back(id[v]),m++;}
    vector<pair<int,int>>().swap(edges); robot::Graph().swap(g); robot::V().swap(h); int S=0,T=id[t],N=ord.size(),ans;
    if(S==T){cout<<0<<'\n';return 0;}
    int k=0;
    for(int i=0;i<N;i++)k+=!H[i];
    // n*C(n-1,k) bounds all distinguishable robot/obstacle states.
    long long comb=1;
    if(N<=18)for(int j=1;j<=min(k,N-1-k);j++)comb=comb*(N-j)/j;
    if(N<=18&&(m/2!=N-1||comb*N<=160000))ans=exactSmall(G,H,S,T);
    else if(m/2==N-1)ans=robot::Solver(G,H,S,T).run();
    else {cerr<<"Input component is not a tree; unsupported outside specified domain\n";return 0;}
    if(ans<0)cout<<"No solution!\n";else cout<<ans<<'\n';
}
#endif
```

### 10.2 冻结形式化基准版：`verified-591/FriendInitialized.cpp`

- 行数：`428` 行；SHA256：`89655edc36323ca6d7c15bcd9c68658bd281ec320d4c9ffc839f4a1ca7f4d38c`
- 证据范围：对应 `verified-591/` 全部 591 模块 Lean 4.19.0 从零重编与 `verified_final_observed_witness` 源级数学模型；[既有验证报告](VALIDATION-REPORT.md)记录了 6,633,117 次 BFS、50,000 随机、5,000 中型、2,000 定向及 15 组 999 点原生重定向压力测试。**注意**：在极端合法梳状大树上内存可能超过 125 MiB 且不含输入异常防护，工程提交请优先参考 10.1 节版本。

```cpp
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <set>
#include <tuple>
using namespace std;

namespace robot {
using V = vector<int>;
using Graph = vector<V>;
constexpr int INF = 1000000000;
int len(const V& a) { return (int)a.size(); }
V prefix(V a) {
    sort(a.begin(),a.end());
    V p(1);
    for(int x:a) p.push_back(p.back()+x);
    return p;
}
struct Branches {
    V h[2]; // occupied / free depths
    void order() { for(V& a:h) sort(a.begin(),a.end()); }
    int size() const { return len(h[0])+len(h[1]); }
    int count() const { return len(h[1]); }
    V adjust(int m,int& cost) const {
        int out=count()-m;
        if(out>=0) {
            for(int i=0;i<out;i++) cost+=h[1][i];
            return V(h[1].begin()+out,h[1].end());
        }
        V v=h[1];
        for(int i=0;i<-out;i++) cost+=h[0][i],v.push_back(h[0][i]);
        sort(v.begin(),v.end());
        return v;
    }
};
struct State { int a,l,b,need,val; };
struct Label { int a,val; };
struct Row {
    int k,b,need,sz=0;
    Label v[9]{};
#ifdef ROBOT_TEST
    vector<Label> ref;
    inline static long long discarded=0;
#endif
    Row(int K,int B,int N):k(K),b(B),need(N){}
    void add(int a,int val,bool full) {
#ifndef ROBOT_TEST
        (void)full;
#endif
#ifdef ROBOT_TEST
        if(full) {
            for(auto& z:ref) if(z.a==a) {z.val=min(z.val,val);return;}
            ref.push_back({a,val});
            return;
        }
#endif
        int pos=0;
        while(pos<sz&&v[pos].a<a) ++pos;
        if(pos<sz&&v[pos].val<=val) return;
        int m=(a>=2&&k-a>=3)?val:INF;
        int h=0;
        while(h<sz&&v[h].a<2) ++h;
        if(h<sz&&k-v[h].a>=3) m=min(m,v[h].val);
        if(a>=2&&k-a>=3&&val>=m+4) {
#ifdef ROBOT_TEST
            ++discarded;
#endif
            return;
        }
        int j=0,p2=0;
        for(int i=0;i<sz;i++) {
            auto z=v[i];
            if(z.a<=a&&z.val>=val) continue;
            if(z.a>=2&&k-z.a>=3&&z.val>=m+4) continue;
            p2+=(z.a<a);
            v[j++]=z;
        }
        assert(j<9);
        for(int i=j;i>p2;i--) v[i]=v[i-1];
        v[p2]={a,val};
        sz=j+1;
    }
};
struct Solver {
    const Graph& g;
    const V& h; // 1 = free, including the robot
    int n,s,t,D, Kmax, Hmax, stride;
    V line,where,tasks,holes;
    vector<V> taskLB,holeLB;
    vector<Branches> side;
    vector<Row> rows;
    vector<State> cur;
    int answer=INF, budget=INF;
    int lowTry=0,highTry=0,lastLow=0,lastHigh=0;
#ifdef ROBOT_TEST
    inline static long long batches=0, fallback=0;
#endif
    bool full;
    Solver(const Graph& G,const V& H,int S,int T,bool ref=false):
        g(G),h(H),n(len(H)),s(S),t(T),D(0),full(ref) {}
    bool path(int u,int p) {
        line.push_back(u);
        if(u==t) return true;
        for(int v:g[u]) if(v!=p && path(v,u)) return true;
        line.pop_back();
        return false;
    }
    void collect(Branches& r,int u,int p,int dep) {
        r.h[h[u]].push_back(dep);
        for(int v:g[u]) if(v!=p) collect(r,v,u,dep+1);
    }
    int id(int k,int b,int need) const {
        return (need*(Kmax+1)+k)*stride+b+Hmax;
    }
    int lower(int i,int k,int b) const {
        return b>=0?taskLB[i][k+b]:taskLB[i][k]+holeLB[i][-b];
    }
    void save(int i,int a,int k,int b,int need,int val) {
        if(budget<INF && val+lower(i,k,b)>budget) return;
        int& z=where[id(k,b,need)];
        if(z==-1) {
            z=(int)rows.size();
            rows.emplace_back(k,b,need);
        }
        rows[z].add(a,val+k+abs(b),full);
    }
    void advance() {
        cur.clear();
        if(cur.capacity()<rows.size()) cur.reserve(rows.size());
        for(auto& r:rows) {
            where[id(r.k,r.b,r.need)]=-1;
            #ifdef ROBOT_TEST
            if(full) {
                for(auto z:r.ref) cur.push_back({z.a,r.k-z.a,r.b,r.need,z.val});
                continue;
            }
#endif
            for(int i=0;i<r.sz;i++) {
                auto z=r.v[i];
                cur.push_back({z.a,r.k-z.a,r.b,r.need,z.val});
            }
        }
        rows.clear();
    }
    // Uncompressed special entry. d is the distance from s to the fork u.
    void entries() {
        int w=line[1], H=side[0].count()+1, M=min(H+2,tasks[1])+1;
        V init(6*M*M,INF);
        auto offer=[&](int a,int l,int c,int need,int val) {
            if(a+l>=M || max(c,need)>holes[1] || val+a+l+c>budget) return;
            int& z=init[((2*c+need)*M+a)*M+l];
            z=min(z,val+a+l+c);
        };
        V base=side[0].h[1];
        base.push_back(0);
        V p=prefix(base);
        for(int l=0;l<len(p);l++) offer(0,l,0,0,p[l]);

        enum {G,S,F,Y,NONE}; // pay a parking task from one of four sources
        auto fork=[&](int u,int parent,int root,int d,int blocked,int chainCost,bool probe) {
            Branches other;
            if(d) {
                for(int v:g[s]) if(v!=w && v!=root) collect(other,v,s,1);
                other.order();
            }
            // Only the multiset of (occupation, depth) in the chosen
            // branch matters. Equal signatures imply identical peer data.
            set<tuple<int,V,V>> seen;
            for(int y:g[u]) if(y!=parent) {
                Branches inner,peer;
                for(int v:g[y]) if(v!=u) collect(inner,v,y,1);
                inner.order();
                if(!seen.emplace(h[y],inner.h[0],inner.h[1]).second) continue;
                for(int v:g[u]) if(v!=parent && v!=y) collect(peer,v,u,1);
                peer.order();
                int y0=inner.count()+h[y];
                for(int m=1;m<=inner.size()+1;m++) {
                    int remain=y0+peer.count()-blocked-m;
                    if(remain<0 || remain>peer.size() || (!probe && !d && m!=y0)) continue;
                    int cost=2*(d+1+probe)+chainCost+abs(m-y0);
                    if(cost>budget) continue;
                    V yy=inner.adjust(m-1,cost);
                    for(int& x:yy) ++x;
                    yy.insert(yy.begin(),1);
                    V gg=peer.adjust(remain,cost);
                    const V& ss=other.h[1];
                    for(int r=0;r<=NONE;r++) for(int z=0;z<=NONE;z++) {
                        if(r!=NONE && !peer.size()) continue;
                        if(z!=NONE && (!d || !other.size())) continue;
                        if((r==Y && !d) || (z==Y && r==NONE)) continue;
                        int cg=(r==G)+(z==G), cs=(r==S)+(z==S);
                        int cy=(r==Y)+(z==Y), c=(r==F)+(z==F);
                        if(cg>len(gg) || cs>len(ss) || cy>len(yy)) continue;
                        int price=cost+2*((r!=NONE)+(z!=NONE));
                        for(int i=0;i<cg;i++) price+=gg[i];
                        for(int i=0;i<cs;i++) price+=ss[i];
                        for(int i=0;i<cy;i++) price+=yy[i];
                        int payU[]={-1,d+1,d+1,3,0};
                        int payS[]={d+1,-1,1,d+1,0};
                        price+=payU[r]+payS[z];
                        if(price+c>budget) continue;
                        V ready,locked;
                        for(int i=cg;i<len(gg);i++) ready.push_back(gg[i]+d);
                        for(int i=cs;i<len(ss);i++) ready.push_back(ss[i]);
                        for(int i=cy;i<len(yy);i++)
                            (r!=NONE || z!=NONE ? ready:locked).push_back(yy[i]+d);
                        locked.push_back(0); // s
                        for(int i=1;i<=d;i++) (z!=NONE?ready:locked).push_back(i);
                        if(r!=NONE) (z!=NONE?ready:locked).push_back(d+1);
                        if(z!=NONE) locked.push_back(1);
                        V A=prefix(ready),L=prefix(locked);
                        for(int a=0;a<len(A) && a<M && price+A[a]+a+c<=budget;a++)
                            for(int l=0;l<len(L) && a+l<M && price+A[a]+L[l]+a+l+c<=budget;l++) {
                                int val=price+A[a]+L[l];
                                if(budget<INF && val+lower(0,a+l,-c)>budget) break;
                                offer(a,l,c,probe && !h[w],val);
                            }
                    }
                }
            }
        };
        if(g[s].size()>=3) {
            fork(s,w,-1,0,0,0,false);
            if(w!=t && (h[w] || holes[1])) fork(s,w,-1,0,0,0,true);
        }
        for(int v:g[s]) if(v!=w) {
            int u=v,par=s,d=1,blocked=0,sum=0;
            while(g[u].size()==2) {
                if(!h[u]) {blocked++;sum+=d;}
                int next=g[u][0]^g[u][1]^par;
                par=u;u=next;d++;
            }
            if(g[u].size()<3) continue;
            if(!h[u]) {blocked++;sum+=d;}
            fork(u,par,v,d,blocked,blocked*d-sum,false);
        }
        for(int j=0;j<6;j++) for(int a=0;a<M;a++) for(int l=0;l<M;l++) {
            int val=init[(j*M+a)*M+l];
            if(val<INF) cur.push_back({a,l,-(j/2),j%2,val});
        }
    }
    void station(int i) {
        V p=prefix(side[i].h[1]);
        int C=len(p)-1,real=h[line[i]],canStop=(i<D && side[i].size());
        if(i==D && !full) {
            for(auto [a,l,b,need,v]:cur) {
                if(l || a>1) continue;
                int give=need,dc=give&&real,ds=give-dc;
                int own=(real||(i==1&&need))-dc;
                int m=1-a-b-own;
                if(m>=0&&m+ds<=C) {
                    int val=v+p[m+ds]+give*(i-1);
                    if(val<=budget) answer=min(answer,val);
                }
            }
            cur.clear();
            return;
        }
        for(auto [a,l,b,need,v]:cur) {
            int center=real || (i==1 && need);
            for(int give=0;give<=need;give++) {
                int dc=give && real, ds=give-dc, N=need-give;
                int available=holes[i+1]-N, T=tasks[i+1];
                if(available<0) continue;
                int v0=v+give*(i-1);
                for(int own=full?0:center-dc;own<=center-dc;own++)
                    for(int stop=0;stop<=canStop;stop++) {
                        int cnt=1+stop;
                        for(int x=0;x<=min(a,cnt);x++) {
                            int a1=a-x+stop*l,k0=a+l-x;
                            int b0=b+own-cnt+x;
                            int minm=max(0,-available-b0);
                            for(int y=0;y<=(i==D?0:cnt);y++) {
                                int K=k0+y;
                                if(K>T) break;
                                int maxm=min(C-ds,T-K-b0);
                                int extra=stop*3+(y==2);
                                int dis=(stop && x<cnt)?2:0;
                                for(int m=minm;m<=maxm;m++) {
                                    int fee=v0+p[m+ds]+extra-(m>0?dis:0);
                                    if(i==D) {if(fee<=budget) answer=min(answer,fee);}
                                    else save(i,a1,K,b0+m,N,fee);
                                }
                            }
                        }
                    }
            }
        }
        advance();
    }
    // No side edges from i through j. The next projection is a station or t.
    void corridor(int i,int j) {
#ifdef ROBOT_TEST
        ++batches;
#endif
        int first=i,r=j-i+1;
        while(first<=j && !h[line[first]]) first++;
        int sum=0;
        for(int u=i;u<=j;u++) sum+=h[line[u]];
        // Cost of the b-walk only depends on min(a,r), b, and
        // the donation mode, not on l or the incoming price.
        int stride=2*n+1;
        V cache;
        if(r>=8 && cur.size()>=64) cache.assign(3*(r+1)*stride,-1);
        for(auto [a,l,b,need,v]:cur) for(int give=0;give<=int(need && first<=j);give++) {
            int A=max(a-r,0),B=b+sum+(i==1&&need&&!h[line[i]])-give-r+min(a,r);
            int z=min(a,r-1);
            int cost=v+give*(first-1)+l*(r-1)+z*a-z*(z+1)/2;
            int slot=((need+give)*(r+1)+min(a,r))*stride+b+n;
            int w=cache.empty()?-1:cache[slot];
            if(w<0) {
                w=0;
                int q=b;
                for(int u=i;u<j;u++) {
                    int c=(h[line[u]] || (u==1 && need))-(give && u==first);
                    q+=c-1+(u-i<a);
                    w+=abs(q);
                }
                if(!cache.empty()) cache[slot]=w;
            }
            cost+=w;
            int lim=min(r,tasks[j+1]-A-l-max(0,B));
            if(max(0,-B)+need-give>holes[j+1]) continue;
            for(int y=0;y<=lim;y++) {
                int val=cost+y*(y-1)/2;
                if(budget<INF && val+lower(j,A+l+y,B)>budget) break;
                save(j,A,A+l+y,B,need-give,val);
            }
        }
        advance();
    }
    int run() {
        if(!h[s]) return -1;
        path(s,-1);
        D=len(line)-1;
        if(all_of(line.begin(),line.end(),[&](int u){return h[u];})) return D;
        side.resize(D+1);
        tasks.resize(D+2);holes.resize(D+2);
        for(int i=D;i>=0;i--) {
            for(int u:g[line[i]]) if((!i || u!=line[i-1]) && (i==D || u!=line[i+1]))
                collect(side[i],u,line[i],1);
            tasks[i]=tasks[i+1]+1+(i<D && side[i].size());
            holes[i]=holes[i+1]+h[line[i]]+side[i].count();
        }
        Kmax=tasks[1];Hmax=holes[1];stride=Kmax+Hmax+1;
        where.assign(2*(Kmax+1)*stride,-1);
        // Exact lower bounds: even all possible tasks / holes cannot
        // transport an outstanding unit faster than these suffix capacities.
        if(n>=80 && !full) {
            taskLB.assign(D+1,V(n+1));
            holeLB.assign(D+1,V(n+1));
            for(int i=D-1;i>=0;i--) {
                int T=tasks[i+1]-tasks[i+2],H=holes[i+1]-holes[i+2]+(i==0);
                for(int q=1;q<=n;q++) {
                    taskLB[i][q]=q+taskLB[i+1][max(0,q-T)];
                    holeLB[i][q]=q+holeLB[i+1][max(0,q-H)];
                }
            }
        }
        // Optional linear price limits followed by unlimited exact fallback.
        budget=(n>=80 && !full)?n:INF;
        for(;;) {
            entries();
            for(int i=1;i<=D && !cur.empty();) {
                if(i==D || side[i].size() || full) station(i++);
                else {
                    int j=i;
                    while(j+1<D && !side[j+1].size()) j++;
                    corridor(i,j);
                    if(n>=80 && !full && i==1 && j>=n/8 && !cur.empty() &&
                       ((lowTry<2 && budget==24*n)||(highTry<3 && budget==INF))) {
                        int best=INF;
                        for(auto z:cur) {
                            int k=z.a+z.l;
                            best=min(best,z.val+lower(j,k,z.b)-k-abs(z.b));
                        }
                        bool high=(budget==INF);
                        int trial=high?highTry:lowTry;
                        int delta=trial==0?n:(trial==1?3*n/2:3*n);
                        int bound=max(high?max(24*n+1,lastHigh+n/2):max(6*n+1,lastLow+n/2),best+delta);
                        if(bound<budget-n/2) {
                            if(high) {++highTry;lastHigh=bound;}
                            else {++lowTry;lastLow=bound;}
                            budget=bound;
                            int c=0;
                            for(auto z:cur) {
                                int k=z.a+z.l;
                                if(z.val+lower(j,k,z.b)-k-abs(z.b)<=budget)
                                    cur[c++]=z;
                            }
                            cur.resize(c);
                        }
                    }
                    i=j+1;
                }
            }
            if(answer<INF || budget==INF) break;
#ifdef ROBOT_TEST
            ++fallback;
#endif
            budget=(budget==n)?6*n:(budget==6*n||budget<24*n?24*n:INF);
        }
        return answer==INF?-1:answer+D;
    }
};
}
#ifndef ROBOT_TEST
int main() {
    using namespace std;
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n,s,t;
    while(cin>>n>>s>>t) {
        robot::Graph g(n);
        robot::V h(n);
        for(int i=0,m;i<n;i++) {
            cin>>h[i]>>m;
            g[i].resize(m);
            for(int& v:g[i]) cin>>v;
        }
        int ans=robot::Solver(g,h,s,t).run();
        if(ans<0) cout<<"No solution!\n";
        else cout<<ans<<'\n';
    }
}
#endif
```

## 十一、2009 年公开原始教学数据勘误

[BYVoid 的 2009 年公开教学资料发布页](https://byvoid.com/zhs/blog/lpf24-solution/)提供的原题归档内，`prog88/answer/tmp2.in` 是 19 点合法树，有 8 个真空位。参考文件给出 20，而独立正向完整棋盘 BFS 与反向多源完整棋盘 BFS 均得到 44；四份本地求解器也均输出 44。前两组参考答案 3、30 则均与独立 BFS 一致。用户澄清判题提示 `read 4 / expected 2` 指的是首字符差异，因此该结果与洛谷当前反馈吻合，但仍不能断言其当前私有输入文件与公开归档逐字相同。

这是一项原始教材测试数据的公开勘误证据，而非针对评测的特判依据。两个源码均未因该数据改变；不宣称候选获得官方 AC。证明细节与核验范围见《证明篇》及 `PUBLIC-ORIGINAL-DATA-AUDIT.md`。
