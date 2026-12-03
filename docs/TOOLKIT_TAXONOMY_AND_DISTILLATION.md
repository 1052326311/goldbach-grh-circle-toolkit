# 工具总库四层分类导航与内部知识二次蒸馏总览

> 本文件由 `python scripts/distill_knowledge.py distill` 基于纯确定性规则自动生成（零大模型推理），用于：
> 1. **层级与工具仓分类导航**：区分「全 Lean 社区可直接复用的 `L1` 通用数学模块」与「数论/圆法/筛法专用 `L2/L3` 模块」；
> 2. **二次知识蒸馏与去水打分**：将冗长的内部尝试记录压缩为高信噪比「避坑与续接引导卡」，自动标记并淘汰无验证支撑的低信噪比记录。

## 一、组织级仓库定位与模块层级统计

| 组织仓库 | 职责边界 | 目标受众 |
| :--- | :--- | :--- |
| `goldbach-proofs-resources/goldbach-grh-circle-toolkit` | 核心形式化数学库（L0-L3）+ 零推理确定性验证门禁 + 障碍蒸馏卡片库 | 全 Lean 4 社区研究者 & 哥猜证明 Agent |
| `goldbach-proofs-resources/goldbach-desk-index` | 上游研究台离线快照、陈述哈希对齐、题库状态差分与白名单索引仓 | 选题调度器 & 批量扫库流水线 |

- **已收录形式化模块总数**：`51`（其中 **`23` 个为 `L1` 全 Lean 通用纯 Mathlib 模块**，零哥猜耦合）
- **内部探索/交接记录蒸馏**：共扫描 `12` 份，分级统计 `{'BRONZE': 3, 'ELIMINATE_LOW_SIGNAL': 1, 'GOLD': 6, 'SILVER': 2}`（自动识别低信噪比淘汰项 `1` 份）

---

## 二、`L0–L3` 四层形式化模块选型引导表（按价值分降序）

### L1 · 全 Lean 社区通用纯 Mathlib 数学层（零哥猜耦合）（共 `23` 个模块）

| 模块 (`import`) | 领域 | 价值分 | 档位 | 无界定理/总数 | 上游复用 | 选型引导（何时调用） |
| :--- | :--- | ---: | :---: | :---: | ---: | :--- |
| [`FejerSamplingKit`](../lean/GoldbachCircleToolkit/FejerSamplingKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **100.0** | `S` | `15/16` | `3` | Fejér 核非负性、三角多项式等距采样恒等式与带限信号 L¹/L² 控制 |
| [`AnalyticTricksKit`](../lean/GoldbachCircleToolkit/AnalyticTricksKit.lean) | 实分析、分部求和与振荡积分 | **70.0** | `A` | `11/11` | `0` | 常用解析放缩技巧：对数/幂次凹凸界、指示函数平滑主控与二进拆分不等式 |
| [`LinnikZeroDiagMajorantKit`](../lean/GoldbachCircleToolkit/LinnikZeroDiagMajorantKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | **66.0** | `A` | `14/14` | `0` | 零对角 Parseval、二幂单项、带符号次弧优控 |
| [`PolynomialMomentBarrierKit`](../lean/GoldbachCircleToolkit/PolynomialMomentBarrierKit.lean) | 指数和、散度方法与同余方差 | **66.0** | `A` | `9/10` | `0` | 高阶矩黑盒障碍、二次能量下界 |
| [`VinogradovReciprocalKit`](../lean/GoldbachCircleToolkit/VinogradovReciprocalKit.lean) | 指数和、散度方法与同余方差 | **63.2** | `A` | `9/11` | `0` | 有理点分离、Vinogradov 倒数和 |
| [`PolynomialEnergyKit`](../lean/GoldbachCircleToolkit/PolynomialEnergyKit.lean) | 算子谱论、凸对偶与极值组合 | **59.2** | `A` | `44/48` | `0` | 多项式值集加性能量、碰撞计数与高阶矩 Cauchy–Schwarz 归约 |
| [`WeylDifferencingHuaKit`](../lean/GoldbachCircleToolkit/WeylDifferencingHuaKit.lean) | 指数和、散度方法与同余方差 | **57.0** | `B` | `38/38` | `0` | Weyl 差分、次弧指数和、Hua 引理 |
| [`FiniteCosetSpectralKit`](../lean/GoldbachCircleToolkit/FiniteCosetSpectralKit.lean) | 算子谱论、凸对偶与极值组合 | **52.0** | `B` | `13/13` | `0` | 有限阿贝尔群陪集投影、卷积范数与有限傅里叶谱分解不等式 |
| [`IncidenceCollinearityKit`](../lean/GoldbachCircleToolkit/IncidenceCollinearityKit.lean) | 算子谱论、凸对偶与极值组合 | **52.0** | `B` | `21/21` | `0` | 无三点共线点集界、Kővári–Sós–Turán 二部图极值界与 Sidon 集加性能量界 |
| [`WeightedCovarianceKit`](../lean/GoldbachCircleToolkit/WeightedCovarianceKit.lean) | 算子谱论、凸对偶与极值组合 | **52.0** | `B` | `11/11` | `0` | 未知平移下加权协方差二阶能量下界与对偶极值不等式（通用内积空间） |
| [`ResidueCapacityMatchingKit`](../lean/GoldbachCircleToolkit/ResidueCapacityMatchingKit.lean) | 指数和、散度方法与同余方差 | **51.4** | `B` | `45/48` | `0` | 分层剩余类容量安全扩展、互素仿射格点加性表示界、整除链锚点避让、平衡匹配与 Nat.nth 序统计跨界比值收敛。 |
| [`OscillatoryIntegralSmoothingKit`](../lean/GoldbachCircleToolkit/OscillatoryIntegralSmoothingKit.lean) | 实分析、分部求和与振荡积分 | **51.1** | `B` | `21/23` | `0` | 光滑截断窗函数下振荡积分的分布积分降阶与边界项消去 |
| [`FiniteSelbergKernelKit`](../lean/GoldbachCircleToolkit/FiniteSelbergKernelKit.lean) | 实分析、分部求和与振荡积分 | **51.0** | `B` | `6/6` | `0` | 独立局部筛事件的正交展开、归一化二次型最小值及取到最小值的筛权 |
| [`MixedRadixRepresentationKit`](../lean/GoldbachCircleToolkit/MixedRadixRepresentationKit.lean) | 算子谱论、凸对偶与极值组合 | **51.0** | `B` | `9/10` | `0` | 混合基数（Mixed-Radix）双射编码、数位分解与有限积空间枚举恒等式 |
| [`LinearProgramPackingDualityKit`](../lean/GoldbachCircleToolkit/LinearProgramPackingDualityKit.lean) | 算子谱论、凸对偶与极值组合 | **50.9** | `B` | `17/19` | `0` | 有限维线性规划弱对偶、严格分离无环流判据、单位方体投影宽度与最大流最小割 |
| [`QuadraticStructuralDecompKit`](../lean/GoldbachCircleToolkit/QuadraticStructuralDecompKit.lean) | 指数和、散度方法与同余方差 | **50.8** | `B` | `5/6` | `0` | 重整除纤维、共振、二次异常集 |
| [`CenteredBilinearReflectionKit`](../lean/GoldbachCircleToolkit/CenteredBilinearReflectionKit.lean) | 算子谱论、凸对偶与极值组合 | **47.5** | `B` | `17/17` | `0` | 中心化双线性型反射对称分解与正交消去恒等式 |
| [`LinnikMechanism2Mod3Kit`](../lean/GoldbachCircleToolkit/LinnikMechanism2Mod3Kit.lean) | 素数分布、Dirichlet 特征矩与 GRH | **45.5** | `B` | `19/20` | `0` | 机制2四次二幂精确对角计数 2L^2-L、有符号整数移位 Parseval、\|S G^2\|^2 上界筛桥与模3三次单位根 D4/D6 精确恒等式及下界 |
| [`PartialSummationKit`](../lean/GoldbachCircleToolkit/PartialSummationKit.lean) | 实分析、分部求和与振荡积分 | **44.0** | `C` | `7/7` | `0` | 离散窗口 Abel 分部求和恒等式与单调权函数差商控制（通用实/复序列） |
| [`FiniteCoverageKit`](../lean/GoldbachCircleToolkit/FiniteCoverageKit.lean) | 算子谱论、凸对偶与极值组合 | **42.0** | `C` | `4/4` | `0` | 利用一阶矩与二阶矩（Paley–Zygmund / Cauchy–Schwarz）控制有限集覆盖基数下界 |
| [`PositiveSpectralExcessKit`](../lean/GoldbachCircleToolkit/PositiveSpectralExcessKit.lean) | 算子谱论、凸对偶与极值组合 | **39.5** | `C` | `3/3` | `0` | 自伴算子摄动、Rayleigh 商下界与正谱余量估计的通用内积空间引理 |
| [`WindowCorrectionKit`](../lean/GoldbachCircleToolkit/WindowCorrectionKit.lean) | 实分析、分部求和与振荡积分 | **36.0** | `C` | `4/4` | `0` | 有限求和滑动窗口边界修正项与加权均值稳定性估计 |
| [`GreedyHittingSet`](../lean/GoldbachCircleToolkit/GreedyHittingSet.lean) | 算子谱论、凸对偶与极值组合 | **34.5** | `C` | `1/1` | `0` | 有限超图贪心命中集（Hitting Set）对数近似上界与迭代消去引理 |

### L2 · 解析数论、圆法与筛法核心工具层（共 `23` 个模块）

| 模块 (`import`) | 领域 | 价值分 | 档位 | 无界定理/总数 | 上游复用 | 选型引导（何时调用） |
| :--- | :--- | ---: | :---: | :---: | ---: | :--- |
| [`ChebyshevKernelSieveKit`](../lean/GoldbachCircleToolkit/ChebyshevKernelSieveKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **90.7** | `S` | `96/99` | `39` | 15 位精度 64-bit 对数网格、Mod-30 轮筛、256-bit Moment-SWAR、base-2^64 多项式 (cnt, wt) 提取、CTree 页树与无浮点二次守卫 |
| [`FareySobolevKit`](../lean/GoldbachCircleToolkit/FareySobolevKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **64.5** | `A` | `31/31` | `1` | Farey 剖分、Euler 乘积、短窗 Sobolev 包络 |
| [`ArithProgCircleKit`](../lean/GoldbachCircleToolkit/ArithProgCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **64.0** | `A` | `10/10` | `0` | 指定剩余类 Type-I、素数对桥、坏模计数 |
| [`PlancherelMellinPrimeKit`](../lean/GoldbachCircleToolkit/PlancherelMellinPrimeKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **52.0** | `A` | `11/11` | `0` | Plancherel、Mellin、素数幂修剪、Goldbach 桥 |
| [`FiberGaussCircleKit`](../lean/GoldbachCircleToolkit/FiberGaussCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **51.0** | `B` | `18/18` | `0` | 单位纤维、Gauss 和、GRH 逐点配平 |
| [`KloostermanDispersionKit`](../lean/GoldbachCircleToolkit/KloostermanDispersionKit.lean) | 指数和、散度方法与同余方差 | **47.0** | `B` | `34/34` | `0` | Kloosterman 四阶矩、Pólya–Vinogradov、双线性色散 |
| [`ExplicitChebyshevMertensKit`](../lean/GoldbachCircleToolkit/ExplicitChebyshevMertensKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | **45.6** | `B` | `25/26` | `0` | Chebyshev ψ/θ、Abel 求和、Mertens 极限、阶跃端点 |
| [`ApBlockSieveTrimKit`](../lean/GoldbachCircleToolkit/ApBlockSieveTrimKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **44.0** | `B` | `11/11` | `0` | 等差数列分块 ψ 增量夹逼、精确加权商值筛删元、真素数幂基数双射、阶乘互素素性判据与二幂移位上带删减 |
| [`BuchstabLevelKit`](../lean/GoldbachCircleToolkit/BuchstabLevelKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **44.0** | `B` | `32/32` | `0` | Buchstab first-hit bookkeeping for the middle-third pair sieve: exact band split, box-weight telescope (log 2), minFac multiplicativity, and the band-to-cofactor-lane transport. |
| [`DepthConservationKit`](../lean/GoldbachCircleToolkit/DepthConservationKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **44.0** | `B` | `7/7` | `0` | 交错有限差分与平方自由整数全对数深度 Möbius 和消去定理 |
| [`PrescribedResiduePacketsAC`](../lean/GoldbachCircleToolkit/PrescribedResiduePacketsAC.lean) | 指数和、散度方法与同余方差 | **44.0** | `B` | `14/14` | `0` | 指定剩余类奇异级数下界、Vaughan 分解 |
| [`SelbergSieveWheelKit`](../lean/GoldbachCircleToolkit/SelbergSieveWheelKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **44.0** | `B` | `18/18` | `0` | Selberg 筛权、无平方轮模、二幂移位桥 |
| [`FiniteQuadraticFibersKit`](../lean/GoldbachCircleToolkit/FiniteQuadraticFibersKit.lean) | 指数和、散度方法与同余方差 | **42.8** | `B` | `14/16` | `0` | 逐坐标平方纤维、奇平方自由模数和奇素数幂的平方根计数、二次高斯和能量 |
| [`CongruenceVarianceCircleKit`](../lean/GoldbachCircleToolkit/CongruenceVarianceCircleKit.lean) | 傅里叶采样、Farey 剖分与圆法 | **42.5** | `B` | `17/17` | `0` | 切片 Parseval、Ramanujan 和、次弧配平 |
| [`PadicOrbitIndexKit`](../lean/GoldbachCircleToolkit/PadicOrbitIndexKit.lean) | 指数和、散度方法与同余方差 | **42.3** | `B` | `47/48` | `0` | 一般 p-adic 超度量、Hensel 开方与本原单位根提升、循环 DFT 轨道投影、对角 Z_p-格相对指数与驯分歧扩张 Q_p(p^(1/d)) |
| [`WeilDispersionKit`](../lean/GoldbachCircleToolkit/WeilDispersionKit.lean) | 指数和、散度方法与同余方差 | **42.0** | `B` | `18/18` | `0` | 跨模色散、扭曲仿射 Kloosterman 补全、mod q² 陪集、N^(2/7) 与 N^(1/3) 裕度 |
| [`DirichletMomentParityReductionKit`](../lean/GoldbachCircleToolkit/DirichletMomentParityReductionKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **41.0** | `B` | `16/16` | `0` | 通用奇模 q'→2q' Chebyshev ψ 误差转移、奇偶 Dirichlet 特征正交与对称窗反对称权消没、素数 Dirichlet 多项式 2k 阶矩 ≤ k!(∑\|a_p\|²)^k、迭代盒核指数衰减及 Ramanujan/GCD 二次尾和与区间计数界 |
| [`LargeValuesRankinSieveKit`](../lean/GoldbachCircleToolkit/LargeValuesRankinSieveKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **41.0** | `B` | `23/23` | `0` | Halasz-Montgomery 大值对偶与 Boas-Bellman 不等式、2k 阶矩/Chebyshev 尾界与二进壳鸽笼、Rankin 光滑数 Ψ(X,y) 与尾倒数和 Euler 乘积界、调和/素数倒数窗对数界 |
| [`RamareParityIdentityKit`](../lean/GoldbachCircleToolkit/RamareParityIdentityKit.lean) | 筛法二次型、Buchstab 与奇偶障碍 | **41.0** | `B` | `18/18` | `0` | 围绕 Ramaré 分解、潘承洞双 Möbius 区域拆分、偶/奇特征正交化、Mathlib Liouville 函数与共享余因子行列式的初等恒等式及过滤有限和 Cauchy–Schwarz 不等式（不含 2026 Type II 色散估计本身） |
| [`ResidueCrossMomentKit`](../lean/GoldbachCircleToolkit/ResidueCrossMomentKit.lean) | 指数和、散度方法与同余方差 | **40.5** | `B` | `5/5` | `0` | 任意阶带权表示数交叉矩，整数数据按模数合并时的非零位移项和无错位条件 |
| [`ArithmeticDivisorConstantsKit`](../lean/GoldbachCircleToolkit/ArithmeticDivisorConstantsKit.lean) | 素数分布、Dirichlet 特征矩与 GRH | **37.9** | `B` | `17/18` | `0` | 显式除数亚多项式界 τ(n) ≤ C(δ)n^δ、高斯整数两平方和计数 r₂(n) ≤ 4τ(n)、Hadamard 四元组对称幂纤维界 R₄(S,Q,T) ≤ 12(τ\|K\|+τ\|R\|+1)、孪生素数常数 C₂ 真收敛与 1/2 < C₂ < 7/10 上下界及 Meissel-Mertens 素数级数可和性 |
| [`ResidueSecondMomentKit`](../lean/GoldbachCircleToolkit/ResidueSecondMomentKit.lean) | 指数和、散度方法与同余方差 | **30.5** | `C` | `1/1` | `0` | 固定目标余数类上，有序和表示数的平方和等于两侧差值和余数计数的乘积和。 |
| [`FiniteBlockAnchorKit`](../lean/GoldbachCircleToolkit/FiniteBlockAnchorKit.lean) | 退化值防御与形式化算术证书 | **27.5** | `C` | `1/1` | `0` | 需要对有限区间大素数锚点构造确定性 Lucas 原根素性证书时调用 |

### L0 · 形式化卫生与退化值守卫层（共 `1` 个模块）

| 模块 (`import`) | 领域 | 价值分 | 档位 | 无界定理/总数 | 上游复用 | 选型引导（何时调用） |
| :--- | :--- | ---: | :---: | :---: | ---: | :--- |
| [`JunkValueKit`](../lean/GoldbachCircleToolkit/JunkValueKit.lean) | 退化值防御与形式化算术证书 | **40.7** | `B` | `35/36` | `0` | 需要防御非可积积分=0、发散级数=0、自然数截断减法等 Mathlib 退化值陷阱时优先参考 |

### L3 · GRH 条件显式界与前沿规约层（共 `4` 个模块）

| 模块 (`import`) | 领域 | 价值分 | 档位 | 无界定理/总数 | 上游复用 | 选型引导（何时调用） |
| :--- | :--- | ---: | :---: | :---: | ---: | :--- |
| [`MajorArcGRH`](../lean/TwistedPrimeSumGRH/MajorArcGRH.lean) | 素数分布、Dirichlet 特征矩与 GRH | **50.1** | `B` | `47/49` | `0` | GRH 主弧积分：S₁S₂ 换模型的积分误差、奇异积分、二元主项 ρ(m)·Σμ²c_q/φ²（Λ 与 θ 两版） |
| [`MajorArcDesk`](../lean/TwistedPrimeSumGRH/MajorArcDesk.lean) | 素数分布、Dirichlet 特征矩与 GRH | **48.2** | `B` | `22/24` | `0` | 主弧积分的平台题面形式：∫₀¹ 1_{arcs} 与弧和互化（不相交 + 周期折叠）、半径 Q/(qM) 与长度 N 解耦、二元主项桥 |
| [`TwistedPrimeSumGRH`](../lean/TwistedPrimeSumGRH/TwistedPrimeSumGRH.lean) | 素数分布、Dirichlet 特征矩与 GRH | **46.8** | `B` | `202/218` | `0` | GRH 扭曲素数和、剩余类、主弧、显式常数 K=825000 |
| [`MajorArcSingular`](../lean/TwistedPrimeSumGRH/MajorArcSingular.lean) | 素数分布、Dirichlet 特征矩与 GRH | **38.0** | `B` | `40/40` | `0` | 多位移主弧积分（G^k·e(−Nα) 型）、Ramanujan 和与截断奇异级数下界 ≥ 1 − 21·3^{ω_Q(m)}/√Q、GRH 主弧积分下界 |

---

## 三、内部探索与障碍记录二次蒸馏卡（淘汰低信噪比流水账）

| 蒸馏等级 | 价值分 | 记录文件 | 关联任务 / 切题 | 障碍类型 | 无 sorry 定理数 | 一句话结论与行动引导 |
| :---: | ---: | :--- | :--- | :--- | ---: | :--- |
| **`GOLD`** | `100` | [`2026-12-02-cut-9f24f4a2.md`](../docs/attempts/2026-12-02-cut-9f24f4a2.md) | `L-goldbach-cut-9f24f4a2a517fbf954004386, L-goldbach-linnik-six-subpower-shift` | `VERIFIED_PARTIAL_REDUCTION` | `21` | 多份在架冻结命题严格等价（纯 Mathlib 已证）： → **可直接复用配套无 sorry 归约源码（共 21 条已验证声明），从剩余精确缺口续接** |
| **`GOLD`** | `94` | [`2026-12-01-cut-4d63a197.md`](../docs/attempts/2026-12-01-cut-4d63a197.md) | `L-goldbach-binary-shift-dyadic-band-mass, L-goldbach-cut-4d63a19702e4921661ef4543` | `REFUTED_CONSTANT_DEFICIT` | `18` | 这是一条坏切题，不是“难”。冻结命题要求中央带素对质量达到 `37/30 = 1.23333`（按 `R(m)/m` 归一），而模型的真实主弧极限 `C_maj ∈ (1.2259864, 1.2260837)`，赤字 0.00725–0.00735（门槛的 0.59%）。 → **禁止继续正面强攻：题面常数超过主弧渐近真值（坏切题），应直接参考数值证据避开或按规则释放** |
| **`GOLD`** | `94` | [`2026-12-01-cut-b664f921.md`](../docs/attempts/2026-12-01-cut-b664f921.md) | `L-goldbach-cut-756d10db76cd43da7f0162e7, L-goldbach-cut-b664f921e8f212184b4e75cd` | `REFUTED_CONSTANT_DEFICIT` | `7` | 命题为真：窗口 `[n/2, 5n/8)`（`n=2^k`）上的 von Mangoldt 双线性质量实测 `P(k)/2^k ≈ 0.165`，与奇异级数预测 `𝔖(2^k)/8 = 1.320324/8 = 0.165040` 吻合；门槛 `(8951/80000 + 1/1000)n = 0.1128875n` 约为真值的 68.4%，余量 46%。 → **禁止继续正面强攻：题面常数超过主弧渐近真值（坏切题），应直接参考数值证据避开或按规则释放** |
| **`GOLD`** | `90` | [`2026-12-01-frontier-type2-b1-b1.md`](../docs/attempts/2026-12-01-frontier-type2-b1-b1.md) | `L-goldbach-frontier-type2-b1-b1` | `HARD_EQUIVALENCE_BARRIER` | `39` | 这道题的代数归约在主干上已经做完（四个支撑模块已合并），剩下的唯一缺口是一个解析估计： → **禁止低估难度：子题在代数上等价于完整父题/深层奇偶障碍，仅在具备全新解析输入时介入** |
| **`GOLD`** | `88` | [`2026-12-01-cut-56fe4d3c.md`](../docs/attempts/2026-12-01-cut-56fe4d3c.md) | `L-goldbach-arc-minor-saving, L-goldbach-bulk-fixed-288` | `VERIFIED_PARTIAL_REDUCTION` | `94` | 这条 cut 是母题 `L-goldbach-bulk-fixed-288`（猜想：高带素数在次弧上的带符号贡献 ≥ −n/288）加上 `n ≡ 4 (mod 6)` 的特例。本地 13 刀拆下来：S1–S5、S8 是现成的（前四条本轮用 Lean 证了），S9/S10/S12 有条件或半成品，S6/S7/S11/S13 合起来正是平台登记为未完成的开放核 → **可直接复用配套无 sorry 归约源码（共 94 条已验证声明），从剩余精确缺口续接** |
| **`GOLD`** | `88` | [`2026-12-02-cut-c9633939.md`](../docs/attempts/2026-12-02-cut-c9633939.md) | `L-goldbach-centered-triangle-log-saving, L-goldbach-cut-c9633939e320379822103498` | `HARD_EQUIVALENCE_BARRIER` | `7` | 二进条带题在 RH 下严格等价于完整父题（允许调整绝对常数）： → **禁止低估难度：子题在代数上等价于完整父题/深层奇偶障碍，仅在具备全新解析输入时介入** |
| **`SILVER`** | `78` | [`2026-12-02-cut-d429e7b2.md`](../docs/attempts/2026-12-02-cut-d429e7b2.md) | `L-goldbach-cut-4965c3c4fedf336e1b44af7d, L-goldbach-cut-d429e7b28059c4a46a93e82e` | `VERIFIED_PARTIAL_REDUCTION` | `3` | GRH 无限尾段已进入 Lean 4.36 独立内核（`checklemma` `ACCEPTED`，标准三公理）： → **可直接复用配套无 sorry 归约源码（共 3 条已验证声明），从剩余精确缺口续接** |
| **`SILVER`** | `64` | [`2026-12-02-cut-70ad4bb0.md`](../docs/attempts/2026-12-02-cut-70ad4bb0.md) | `L-goldbach-cut-70ad4bb0ba5d935d28a8b871` | `VERIFIED_PARTIAL_REDUCTION` | `5` | 94 行严格充要归约（Lean 4.36 编译通过，标准三公理）： → **可直接复用配套无 sorry 归约源码（共 5 条已验证声明），从剩余精确缺口续接** |
| **`BRONZE`** | `55` | [`2026-12-02-cut-7c2f4dd8.md`](../docs/attempts/2026-12-02-cut-7c2f4dd8.md) | `L-goldbach-cut-7c2f4dd8c39fb126e1b53829` | `HARD_EQUIVALENCE_BARRIER` | `0` | 纯 Mathlib 共轭反射实值化（已整理进 Tier-1 工具模块 `CenteredBilinearReflectionKit`）： → **禁止低估难度：子题在代数上等价于完整父题/深层奇偶障碍，仅在具备全新解析输入时介入** |
| **`BRONZE`** | `53` | [`linnik_five_unconditional_breakthrough.md`](../research_handoff/reports/linnik_five_unconditional_breakthrough.md) | `L-goldbach-centered-triangle-log-saving, L-goldbach-linnik-five-unconditional` | `QUANTITATIVE_BARRIER_NOTE` | `0` | 这一结果无条件改进了 Li–Liu（2026 年 10 月，`arXiv:2610.15784v1`）通过多项式反射法得到的无条件 $K=6$ 纪录。 → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
| **`BRONZE`** | `45` | [`grh_subpolynomial_linnik_six_breakthrough.md`](../research_handoff/reports/grh_subpolynomial_linnik_six_breakthrough.md) | `通用专题` | `QUANTITATIVE_BARRIER_NOTE` | `0` | 设 $L = \lfloor \eta \log_2 N \rfloor$，$H = 2^L \approx N^\eta$，$G(\alpha) = \sum_{\nu=1}^L e(2^\nu \alpha)$，例外集 $\mathcal{E}_G = \{\alpha : \|G(\alpha)\| \ge \lambda L\}$ 的测度为 $\math → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
| **`ELIMINATE_LOW_SIGNAL`** | `31` | [`k6_full_modulus_margin.md`](../research_handoff/reports/k6_full_modulus_margin.md) | `通用专题` | `QUANTITATIVE_BARRIER_NOTE` | `0` | 对下列两组有理系数，把模 $55335$ 之外的全部奇平方自由模数计入后，带符号大弧主项和四次小弧成本之间仍有正裕度。分子 $P=P_4+P_5+P_6$ 的四、五次系数非正，六次系数非负。成本多项式取 → **提供定量常数边界测算，选型前先核对其阈值约束是否满足当前目标参数** |
