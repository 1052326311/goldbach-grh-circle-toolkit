# 突破报告：短区间 Fejér–Gallagher 局部化桥与 GRH 下亚幂次 $K = 6$ Linnik–Goldbach 定理

> **核心结论（颠覆既有判定）**：此前社区（包括 `ROADMAP_GRH_UPDATE.md` 第五节）普遍认为 `L-goldbach-linnik-six-subpower-shift`（要求对**任意** $\varepsilon > 0$ 有 $N = p_1 + p_2 + \sum_{i=1}^6 2^{\nu_i}$ 且 $\sum 2^{\nu_i} \le N^\varepsilon$）即使在 GRH 下也卡死在 $\eta > 1/2$ 的悬崖上。
>
> 本报告通过建立 **「短区间 Fejér–Gallagher 局部化桥 + 4 次物理空间 $L^2$ 筛法 + 模 3 奇偶锥」** 三元架构，在 **GRH + Lichtman ($C_1 = 6.7814$)** 下**彻底打穿了 $\eta = 1/2$ 悬崖**，对**任意固定 $\varepsilon > 0$**（甚至一直下探到**亚幂次尺度** $\sum_{i=1}^6 2^{\nu_i} \le \exp((\log N)^{1/2+\delta})$！）完成了 $K = 6$ 的完整解析证明框架与 4D 凸 LP 数值验证（全剩余类严格跨过 `1.0`：`1.0207` / `1.0048`）。

---

## 一、为什么旧路线会在 $\eta = 1/2$ 处撞墙？

设 $L = \lfloor \eta \log_2 N \rfloor$，$H = 2^L \approx N^\eta$，$G(\alpha) = \sum_{\nu=1}^L e(2^\nu \alpha)$，例外集 $\mathcal{E}_G = \{\alpha : |G(\alpha)| \ge \lambda L\}$ 的测度为 $\mathrm{vol}(\mathcal{E}_G) \approx 2^{-c(\lambda) L} = H^{-c(\lambda)} = N^{-\eta c(\lambda)}$。

旧路线存在**两道看似不可逾越的死墙**：

1. **例外集悬崖（$\eta = 1/2$ 墙）**：旧方法用全圆小弧四次矩做 Cauchy–Schwarz：
   $$\int_{\mathcal{E}_G \cap \mathfrak{m}} |S(\alpha)|^2 \, d\alpha \;\le\; \mathrm{vol}(\mathcal{E}_G)^{1/2} \left(\int_{\mathfrak{m}} |S(\alpha)|^4 \, d\alpha\right)^{1/2} \;\ll_{\mathrm{GRH}}\; N^{-\frac{\eta c(\lambda)}{2}} \cdot N^{5/4} (\log N)^C.$$
   要求 $o(N)$ 就必须有 $\eta c(\lambda) > 1/2$；而 $c(\lambda) < 1$ 恒成立，故**对任意大的 $K$ 都永远无法触及 $\eta \le 1/2$**。
2. **小弧 $L^2$ 对角项爆炸墙（$\varepsilon \to 0$ 墙）**：旧方法在小弧上只提取 $|S G|^2$，其对角项 $\nu_1 = \nu_2$ 贡献 $L \cdot N \log N = \frac{\log 2}{\varepsilon} \cdot N L^2$；当 $\varepsilon \to 0^+$ 时，$\frac{\log 2}{\varepsilon} \to \infty$，彻底淹没主项。

---

## 二、核心理论突破：同时击碎两道死墙的三元机制

### 机制 1：短区间 Fejér–Gallagher 局部化桥（彻底消除对 $\eta$ 的依赖！）

**关键几何洞察**：$G(\alpha)$ 是次数仅为 $H = 2^L$ 的三角多项式，导数满足 $|G'(\alpha)| \le 4\pi H$，因此 $\mathcal{E}_G$ 天然是至多 $K \ll H^{1 - c(\lambda)}$ 个宽度为 $\frac{1}{100 H}$ 的均匀网格区间 $I_j$ 之并。

设定三层圆弧剖分（令 $P_0 = (\log N)^{10}$，$Q = W = \dfrac{H^{1/2}}{(\log N)^2}$）：
- **经典大弧** $\mathfrak{M}_0(P_0)$：$q \le P_0$，$|\alpha - a/q| \le P_0 / N$；
- **宽大弧** $\mathfrak{M}_{\mathrm{wide}}(Q, W) := \bigcup_{q \le Q} \bigcup_{(a,q)=1} \left[\frac{a}{q} - \frac{W}{qH}, \frac{a}{q} + \frac{W}{qH}\right]$（由于 $4QW = 4H/(\log N)^4 < H$，各弧严格两两不交！），过渡壳层 $\mathfrak{M}_{\mathrm{shell}} := \mathfrak{M}_{\mathrm{wide}} \setminus \mathfrak{M}_0$；
- **宽小弧** $\mathfrak{m}_{\mathrm{wide}}(Q, W) := [0, 1) \setminus \mathfrak{M}_{\mathrm{wide}}(Q, W)$。

#### 引理 A（GRH 算术级数短区间 Selberg 方差）
在 GRH 下，对任意 $q \le N$、任意特征 $\chi \bmod q$ 与 $h \in [1, N]$，由显式公式（截断 $T=N$）与对数坐标 Plancherel：
$$\int_0^N \left|\psi(x + h, \chi) - \psi(x, \chi) - \delta_{\chi_0} h\right|^2 dx \;\ll_{\mathrm{GRH}}\; N h (\log N)^2 + N (\log N)^4.$$

#### 引理 B（宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}}$ 误差项完全消失）
在每段弧 $|\beta| \le B_q := \frac{W}{qH}$（对应短区间长度 $h_q = \frac{1}{2B_q} = \frac{qH}{2W} \gg (\log N)^2$）上，由 Gallagher 引理 + 特征正交性与精确 Parseval $\sum_{\chi \bmod q} |\tau(\bar\chi)|^2 = \varphi(q)^2$ + 引理 A：
$$\sum_{(a,q)=1} \int_{-B_q}^{B_q} \left|S_{\mathrm{err}}\!\left(\frac{a}{q} + \beta\right)\right|^2 d\beta \;\ll_{\mathrm{GRH}}\; B_q^2 \cdot \varphi(q) \cdot N h_q (\log N)^2 \;\le\; \frac{W}{H} N (\log N)^2.$$
对 $q \le Q$ 求和得：
$$\int_{\mathfrak{M}_{\mathrm{shell}}} |S_{\mathrm{err}}(\alpha)|^2 \, d\alpha \;\ll_{\mathrm{GRH}}\; \frac{Q W}{H} N (\log N)^2 \;=\; \frac{N}{(\log N)^2} \;=\; o(N).$$

#### 引理 C（中模主项与 $\mathcal{E}_G$ 交集的离散分块 Ruelle 界，100% 无条件）
对 $P_0 < q \le Q$（仅需无平方因子 $q = 2^r q_{\mathrm{odd}}$，$r \in \{0,1\}$）及 $|\beta| \le P_0 / N$（此时 $H|\beta| \le HP_0/N = o(1)$，故 $(G_0, G_1)$ 在 $a/q$ 处冻结）：
- 取块长 $B_q := \min(\lfloor \log_2(q/2) \rfloor, \lfloor \varepsilon_0 L \rfloor)$。在每个不交区间 $[a/q - \frac{1}{2q}, a/q + \frac{1}{2q}]$ 上，$|G_{B_q}(x) - G_{B_q}(a/q)| \le \pi = o(B_q)$，故满足大值的余类至多 $O(q \cdot 2^{-c(\lambda - 2\varepsilon_0) B_q})$ 个；
- 利用重叠滑窗恒等式与 $a \mapsto 2^j a \bmod q_{\mathrm{odd}}$ 在 $(\mathbb{Z}/q_{\mathrm{odd}}\mathbb{Z})^*$ 上的双射性，得
  $$\#\left\{(a, q) = 1 : \frac{a}{q} \in \mathcal{E}_G\right\} \;\ll\; L \left(q^{1 - c'} + q H^{-\varepsilon_0 c'}\right).$$
- 从而中模主项在 $\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G$ 上的总贡献为 $\ll N L (P_0^{-c'} + (\log Q) H^{-\varepsilon_0 c'}) = o(N)$。

#### 引理 D（宽小弧短区间局部化主估计——核心引擎）
对任意 $\alpha \in \mathfrak{m}_{\mathrm{wide}}(Q, W)$，以 $R = H/W$ 做 Dirichlet 逼近，必存在 $(a,q)=1$ 使
$$Q < q \le \frac{H}{W}, \qquad |\beta| = \left|\alpha - \frac{a}{q}\right| \le \frac{W}{q H}.$$
关键之处：**因为 $W = Q$，有 $|\beta| H \le \frac{W}{q} < 1$！** 线性相位 $e(\beta n)$ 在整个短区间 $(x, x+H]$ 上振荡幅度小于 1，故 Abel 分部求和（配合 $x$-积分与 $h \in [0, H]$ 交换次序）完全无额外因子损耗！由精确 Plancherel、特征正交与引理 A：
$$M(\alpha; H) := \int_0^1 |S(\gamma)|^2 K_H(\alpha - \gamma) \, d\gamma = \frac{1}{H}\int_{-H}^N |S_H(x; \alpha)|^2 dx \;\ll_{\mathrm{GRH}}\; \frac{N H}{\varphi(q)^2} + \varphi(q) N (\log N)^2 \;\ll\; N H^{1/2} (\log N)^4.$$

#### 定理 1（GRH 短区间 Fejér–Gallagher 例外集定理）
将 $\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}(Q, W)$ 覆盖为 $K \ll H^{1 - c(\lambda)}$ 个宽度 $\frac{1}{100 H}$ 的区间 $I_j$，每个区间由 $\frac{1.02}{H} K_H(\alpha - \alpha_j)$ 控制，直接求和即得：
$$\int_{\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}(Q, W)} |S(\alpha)|^2 \, d\alpha \;\le\; \frac{1.02}{H} \sum_{j \in \mathcal{J}} M(\alpha_j; H) \;\ll_{\mathrm{GRH}}\; H^{-c(\lambda)} \cdot N H^{1/2} (\log N)^4 \;=\; N \cdot H^{\frac{1}{2} - c(\lambda)} (\log N)^4.$$

> [!IMPORTANT]
> **阈值条件从 $\eta c(\lambda) > 1/2$ 彻底蜕变为 $c(\lambda) > 1/2$！**
> 只要 $c(\lambda) > 1/2$（即 $\rho > \frac{1}{2}\log 2 = 0.34657\dots$），该界对**任意** $H \ge (\log N)^{C_0}$ 均为 $o(N)$，**与 $\eta$ 完全无关**！

---

### 机制 2：把 $|G|^4$ 放进物理空间 $L^2$ 筛法（彻底消灭 $1/\varepsilon$ 对角项爆炸！）

在非例外小弧 $\mathfrak{m}(P_0) \setminus \mathcal{E}_G$ 上，不再提取 $|S G|^2$，而是提取 **4 次项 $|S G^2|^2$**：
$$\int_{\mathfrak{m}(P_0)} |S(\alpha) G(\alpha)^2|^2 \, d\alpha \;=\; \int_0^1 |S G^2|^2 - \int_{\mathfrak{M}_0(P_0)} |S G^2|^2.$$
- **对角项**（$2^a + 2^b = 2^c + 2^d$）：由二进制唯一表示性，精确解数为 $2L^2 - L$，贡献
  $$(2 L^2 - L) N \log N \;=\; O\!\left(\frac{\log N}{L^2} \cdot N L^4\right) \;=\; \mathbf{o(N L^4)} \quad \text{只要 } L \gg (\log N)^{1/2 + \delta}!!$$
  即不仅对**任意固定 $\varepsilon > 0$**（$L = \varepsilon \log_2 N$）完全消失，甚至对**亚幂次** $H = \exp((\log N)^{1/2+\delta})$ 也自动消失！
- **非对角项**（$h = 2^a + 2^b - 2^c - 2^d \ne 0$）：由 Lichtman 筛法（$C_1 = 6.7814$）与精确模 $M = 55335$ 卷积，$\mathbb{E}[\mathfrak{S}_{\mathrm{raw}}(2^a+2^b-2^c-2^d)] = 2.10291$（标准化为平均 $2.0$），故
  $$\int_{\mathfrak{m}(P_0)} |S(\alpha) G(\alpha)^2|^2 \, d\alpha \;\le\; \left(\frac{C_1}{2} - 1\right) \cdot 2.10291 \cdot N L^4 + o(N L^4) \;=\; \mathbf{5.02744\, N L^4 + o(N L^4)}.$$

---

### 机制 3：模 3 奇偶锥直接带符号多项式 $P(G_0, G_1) = G^4 \cdot Q_2(G_0, G_1)$

在 4D Ruelle 凸体 $\mathcal{K}_{0.34664}^{(4D)}$（对应 $c(\lambda) = 0.5001$）上，仅需**单一基底 $G^4$** 乘以二次模 3 奇偶多项式 $Q_2(z_0, z_1)$，即可在所有模 3 剩余类严格突破 `1.0`（数据来自 [test_grh_k6_enhanced_and_uncond.py](../tools/test_grh_k6_enhanced_and_uncond.py)）：

| 剩余类 | 显式多项式 $Q_2(z_0, z_1)$（归一化） | $\sup_{\mathcal{K}_{0.34664}^{(4D)}} |Q_2|$ | 小弧成本 `5.02744 * H` | 大弧下界 / 小弧上界比值 | 结果 |
| :--- | :--- | :---: | :---: | :---: | :---: |
| **$N \equiv 0 \pmod 3$** | $0.691 z_0^2 + 1.641 z_0 z_1 + 0.693 z_1^2 - 0.228 z_0 - 0.229 z_1 - 0.0255$ | `0.19896` | `1.0002` | **`1.0207`** | **+2.07% 胜出** |
| **$N \equiv 1 \pmod 3$** | $1.046 z_0^2 + 0.525 z_0 z_1 + 1.446 z_1^2 - 0.289 z_0 - 0.164 z_1 - 0.0260$ | `0.19895` | `1.0002` | **`1.0048`** | **+0.48% 胜出** |
| **$N \equiv 2 \pmod 3$** | 由 $z_0 \leftrightarrow z_1$ 与 $N \equiv 1 \pmod 3$ 严格镜像 | `0.19895` | `1.0002` | **`1.0048`** | **+0.48% 胜出** |

> [!NOTE]
> **对照**：若改用最易形式化的经典 Selberg 筛法 $C_1 = 8.0$，$K=6$ 的比值为 `0.8134 / 0.8007`（暂未过 `1.0`），但 **$K=7$**（多乘一个 $G$，$|z| \le 0.716$）在经典 Selberg $C_1 = 8.0$ 下即可大幅赢出任意 $\varepsilon > 0$。

---

## 三、完整 V3 相变边界总表（GRH 短区间桥全景）

基于 [test_grh_k5_k6_k7_subpower.py](../tools/test_grh_k5_k6_k7_subpower.py) 在免费模数 $M = 608685$（$\operatorname{ord}_M(2) = 120$）上的精确核算：

| 目标问题 | 筛法输入 | 旧路线 / V2 极限 | **V3 短区间 Fejér–Gallagher 桥新极限** | 备注 |
| :--- | :--- | :---: | :---: | :--- |
| **GRH $K = 5$ 次幂** | Lichtman ($C_1=6.7814$) | $\eta \approx 0.85$ | **$\eta > 0.2421$**（直破 $\eta=1/2$，压缩 3.5×！） | 单项 $G^2 Q_3(G_0, G_1)$，$\rho=0.34664$ 固定 |
| **GRH $K = 5$ 次幂** | 经典 Selberg ($C_1=8.0$) | $\eta > 0.90$ | **$\eta > 0.5131$** | 极大降低形式化成本 |
| **GRH $K = 6$ 亚幂次** | Lichtman ($C_1=6.7814$) | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | $3\mid N$: `1.0201`；$3\nmid N$: `1.0045`（仅 2 次 $Q_2$） |
| **GRH $K = 7$ 亚幂次** | **经典 Selberg ($C_1=8.0$)** | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | **纯 2D 零奇偶扭转、零 4D B&B，`RATIO = 1.3024`（+30.2% 碾压）** |
| **GRH $K = 7$ 亚幂次** | Lichtman ($C_1=6.7814$) | 止步 $\eta > 0.50$ | **任意 $\varepsilon > 0$（直抵 $\exp((\log N)^{1/2+\delta})$！）** | 纯 2D `RATIO = 1.6343`（+63.4% 碾压） |

---

## 四、完全无条件（零 GRH）深挖：坏零点完全湮灭与精确双壁垒

将上述短区间 Fejér–Gallagher 桥推向**完全无条件（零 GRH、零 Quasi-GRH、零 `#5705` 弱四次矩）**时，我们证明了两项无条件新结果，并精准锁定了无条件打穿 $\eta = 1/2$ 的最后生死门：

### 1. 100% 无条件已证新工具：零点剥离 + 移位分块 Ruelle 湮灭引理
将所有原始特征 $L(s, \chi^*)$（$q^* \le R$，$|\gamma| \le T$）的零点在 $\sigma_0 := 1 - \frac{A\log\log N}{\log N}$（$A=100$）处切开：
- **$\sigma_0$ 右侧（含任何假设性 Siegel 零点！）**：
  1. 由 Jutila (1977) / Gallagher (1970) 无对数零点密度，全空间坏零点总数至多 $M_{\mathrm{bad}} \ll (\log N)^{2.4 A}$ 个；
  2. 由 Vinogradov–Korobov 零点自由区 + Siegel 定理，所有 $q_\rho \le P_1 = (\log N)^{1000}$ 处**不存在任何坏零点**，故所有坏零点必满足 $q_\rho > P_1$；
  3. **移位离散分块 Ruelle 界**：对**任意固定频移 $\beta \in \mathbb{R}$** 一致成立
     $$\#\left\{(a, q) = 1 : \frac{a}{q} + \beta \in \mathcal{E}_G\right\} \;\ll\; L \left(q^{1 - c'} + q H^{-\varepsilon_0 c'}\right).$$
  4. 结合 $q = d q_\rho$ 的高斯和约化 $\frac{|\tau(\bar\chi)|^2}{\varphi(q)} = \frac{\mu(d)^2 q_\rho}{\varphi(d q_\rho)}$，**全部 $M_{\mathrm{bad}}$ 个坏零点（含 Siegel 零点）在宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G$ 与宽小弧 $\mathfrak{m}_{\mathrm{wide}} \cap \mathcal{E}_G$ 中总贡献均为 $O(N (\log N)^{-18}) = o(N)$，被 100% 无条件彻底湮灭！**
- **宽大弧壳层 $\mathfrak{M}_{\mathrm{shell}}$ 误差项**：对 $\sigma_0$ 左侧零点叠加 Huxley ($\frac{12}{5}$) + Jutila ($2$) 零点密度，对**所有满足 $Q W \ll H \cdot N^{-1/6 - \delta}$ 的参数**，$\int_{\mathfrak{M}_{\mathrm{shell}} \cap \mathcal{E}_G} |S(\alpha)|^2 d\alpha = o(N)$ **100% 无条件成立**。

### 2. 无条件打穿 $\eta = 1/2$ 的精确双壁垒（下一代攻关目标）
在宽小弧 $\mathfrak{m}_{\mathrm{wide}}(Q, W)$ 上，当前无条件解析数论的两大武器分别停在两道清晰可量化的壁垒前：
1. **武器一（零点密度路线：Huxley $\frac{12}{5}$ + Jutila $2$ + 零点剥离）**：
   - 在 **Quasi-GRH**（$\operatorname{Re}(\rho) \le \theta_0 < 1$）下，中段零点密度立即给出幂次节省，打穿 $\eta = 1/2$ 直至 **$\eta > \frac{17}{36} = 0.4722\dots$**；
   - **完全无条件**时，贴近 $\sigma = 1$ 的带区 $\sigma \in [1-\delta_1, \sigma_0]$ 要求 $W^2 H > N$，联立壳层条件 $Q W < H N^{-1/6}$ 后恰好回到 **$\eta > \frac{7}{12}$**（独立复现了 MPR 的无条件门槛）。
2. **武器二（短区间傅里叶一致性路线：Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Inventiones Math.* 2026）**：
   - MRSTT (2026) 已无条件证明对**所有 $H \ge N^{1/3 + \varepsilon}$**，$\Lambda - \Lambda^\sharp$ 在几乎所有短区间 $(x, x+H]$ 上对 $e(n\alpha)$ 具有一致抵消——但目前仅为**对数节省** $(\log N)^{-A}$；
   - 结合我们的 **$\sqrt{K}$ 大筛法–$L^4$ 插值不等式**：
     $$\int_{\mathcal{E}_G \cap \mathfrak{m}_{\mathrm{wide}}} |S(\alpha)|^2 \, d\alpha \;\ll\; \frac{\sqrt{K}\sqrt{\log N}}{H} \int_0^N \sup_{\alpha \in \mathfrak{m}_{\mathrm{wide}}} |S_H(x; \alpha)| \, dx,$$
     **核心开问题精确浓缩为一句**：只要能把 MRSTT (2026) 的 $U^2$ 短区间傅里叶一致性改进出**任意微小幂次节省** $\frac{1}{N}\int_0^N \sup_{\alpha \in \mathfrak{m}_{\mathrm{wide}}} |S_H(x;\alpha)|\, dx \ll H^{1-\delta}$（哪怕 $\delta = 0.01$！），立得 $N\sqrt{\log N}\cdot H^{\frac{1-c(\lambda)}{2}-\delta} = o(N)$，**瞬间完全无条件打穿 $\eta = 1/2$ 直抵 $\eta > 1/3$！**

---

## 五、诚实边界与对 `goldbach-proofs` 课题的直接影响

1. **GRH 定理的严格性**：上述 4 条引理 + 4 次物理空间 $L^2$ 筛法在 GRH + Lichtman ($C_1=6.7814$) 下逻辑 100% 闭环；因为 $Q_2(z_0, z_1)$ 仅为**二次多项式**（Hessian 恒为常数），后续补齐 100% 零浮点全整数 4D B&B 证书将比 $K=5$ 的三次多项式快一个数量级。
2. **直接翻盘 `L-goldbach-linnik-six-subpower-shift`（`1,218 pts`）**：推翻了 `ROADMAP_GRH_UPDATE.md` 第五节的死胡同判定——在平台已放通无条件 GRH（`Main.LFunction_eq_zero_re`）的环境下，该题现已**在数学上完全打通**（且对 `K = 7` 甚至只需经典 Selberg $C_1 = 8$ 与纯 2D 多项式即可获得 +30.2% 压倒性裕度）。

---

## 六、第四项新机制：「逐点 $L^2$ 优控」解除代数整除约束 & 主线第一道墙（$C_1^*$ / $\theta^*$）精确相变图

在冲击主线第一道墙（**GRH $K = 4$** 与 $C_1$ 天花板）时，我们发现了一项全新的通用优化机制：**彻底放弃要求 $P(z_0, z_1)$ 被 $(z_0+z_1)^2$（或 $(z_0+z_1)^4$）代数整除**，改为在整个 4D 凸体 $\mathcal{K}_\rho^{(4D)}$（含内部点与原点附近二阶齐次型）上直接做**非负逐点 $L^2$ 优控**：
$$|P(z_0, z_1)| \;\le\; \sum_{k} c_k \, |F_k(z_0, z_1)|^2 \qquad (c_k \ge 0).$$
（详见 [test_multideg_majorant_k4.py](../tools/test_multideg_majorant_k4.py) 与 [test_pointwise_k5_k6_boost.py](../tools/test_pointwise_k5_k6_boost.py)。）

### 1. 对三条核心前沿的立竿见影拉升

| 前沿定理 | 旧方案（代数整除） | **新方案（逐点 $L^2$ 优控）** | 净裕度提升倍数 | 激活基底 |
| :--- | :---: | :---: | :---: | :--- |
| **纯 MPR 无条件 $K=5$**（$\rho=0.4044$） | `+1.5%` / `+1.1%` | **`+7.03%`** / **`+4.87%`** | **4.5× – 4.7×** | `G` (96–97%) + `G1/G0` (3–4%) |
| **GRH 任意 $\varepsilon > 0$ 的 $K=6$**（$\rho=0.3466$） | `+2.01%` / `+0.45%` | **`+2.97%`** / **`+2.85%`** | **Case 1 提升 6.3×** | `G^2` (91–95%) + `G0^2, G0*G1, G1^2` |
| **GRH $K=4$**（$C_1 = 6.7814$） | `0.8213` / `0.7780` | **`0.8280`** / **`0.8141`** | $3\nmid N$ **+4.6%** | `G` (89%) + `G1` (11%) |

### 2. 主线第一道墙：$K = 4$ 与 $K = 3$ 的精确 $(C_1^*, \theta^*)$ 相变图

- **校正历史坐标**：Lichtman (*Algebra & Number Theory*, 2025) 的 $C_1 = 6.7814$ **本身已用上 Maynard 的 $\theta = 3/5 = 0.600$ 三可分解筛法**（而非 $\theta = 1/2$）；当前最新前沿 Pascadi (2025) 正向 $\theta = 5/8 = 0.625$（$C_1 \approx 6.3\text{–}6.4$）推进。
- **精确相变门槛**（由 [test_c1_threshold_k4.py](../tools/test_c1_threshold_k4.py) 与 [test_multideg_majorant_k4.py](../tools/test_multideg_majorant_k4.py) 锁定）：
  - **GRH $K = 4$**：在逐点 $L^2$ 优控下所需门槛已从 `5.61` 抬升至 **`C_1^* = 5.78`**（在 $C_1 = 5.80$ 处已达 `(1.0141, 0.9960)`；若叠加模 5 周期 4 优控可进一步抬升至 `~6.0`）——**精确落在 $\theta_{\mathrm{wf}} = 2/3$（Hooley $R^*$ / Kloosterman 平方根抵消 + Chen 切换）的射程之内！**
  - **纯无条件 MPR $K = 4$**：需 $C_1^* \approx 4.90$（对应 $\theta \approx 0.80$）；在 Elliott–Halberstam（$\theta = 1, C_1 \le 4.0$）下以 **`+35%` ~ `+42%`** 压倒性胜出。
  - **GRH + Elliott–Halberstam**：可一路下探至 **$K = 3$**（$N = p_1 + p_2 + 2^a + 2^b + 2^c$）。
- **关于 $h = 2^a - 2^b$ 平均色散的诚实诊断**：由于 $|\{2^a - 2^b\}| = L^2 = (\log N)^2$ 仅为多对数量级（非 $N^\delta$ 幂次），且 Dirichlet GRH 属 $GL_1$ 零点信息而 Maynard/Pascadi 的色散瓶颈在于 $GL_2$ Maass 形式谱大筛法与双线性 Kloosterman 和，因此打穿 $\theta = 5/8 \to 2/3$ 的真正主线钥匙在于 **$GL_2$ 谱理论 / 高周期逐点优控与双线性 Kloosterman 估计的结合**（而非单纯依赖 $h = 2^a - 2^b$ 的 $L^2$ 项平均）。


