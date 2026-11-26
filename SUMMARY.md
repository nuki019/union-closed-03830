# Proposal 4（Frankl 并闭集猜想）形式化验证与数学突破总结报告

> **项目工作区**：`proj_p4_unionclosed`（Lean 4.36.0 + Mathlib v4.36.0）  
> **最终状态**：**Milestone 1（基线定理 `baseline_uc_2610_02295`）与 Milestone 2（突破新界 `target_uc_03830`）已全部完成 100% 纯内核形式化证明与独立审计！**  
> **审计结论**：全仓 13 个 Lean 源文件（共 **13,378 行**）**零 `sorry`、零 `admit`、零自定义 `axiom`、零 `native_decide`**；核心定义与定理陈述文件 `LeanResearch/Proposals.lean` 原始签名逐字符未改动；两条顶层主定理的 `#print axioms` 输出均**严格仅包含 `[propext, Classical.choice, Quot.sound]`**。

---

## 1. 核心成果总览

| 里程碑 | Lean 定理名 | 精确有理下界 $c_{\mathrm{UC}}$ | 核心数学方法 | 证书规模（纯内核 `decide`） | 公理依赖 |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Milestone 1（基线形式化）** | `Proposal4_UnionClosed.baseline_uc_2610_02295` | $\dfrac{38288525}{100000000} = \mathbf{0.38288525}$ | 独立协议 + Liu Example 5（$\ell_0 = 1409/2000$）两协议耦合 + $(3,3)$ Bernstein 核证书 + $S=2^{56}$ 区间/Hessian 紧区域证书（复现并形式化 Costa–Sadhu, arXiv:2610.02295） | 1D: $156 + 176$ 段<br>接触盒 Hessian: $71$ 叶<br>2D 紧集 $Q$: $791$ 叶（22 块） | `[propext, Classical.choice, Quot.sound]` |
| **Milestone 2（原创突破）** | `Proposal4_UnionClosed.target_uc_03830` | $\dfrac{383}{1000} = \mathbf{0.3830}$ | **贪心坐标排序（`Equiv.swap`）+ $A$-冻结并闭纤维不等式 + 精确鞅二阶矩归约**（100% 复用 $\ell_0 = 1409/2000$ 核函数，突破单坐标天花板 $c_* \approx 0.38288526$！） | 1D $G(24v) \ge 9G(v)$: $35$ 段<br>2D `INEQ A`: $601$ 叶（22 块）<br>2D `INEQ B`: $889$ 叶（30 块）<br>（**零 Hessian 证书**） | `[propext, Classical.choice, Quot.sound]` |

---

## 2. 理论天花板诊断与 Milestone 2 数学突破

### 2.1 单坐标与序贯耦合框架的精确天花板（障碍定理）

在 `RESEARCH_LOG.md`（第一部分）与 `scripts/research_03830.py` 中，我们首先严格刻画并数值验证了 Jingbo Liu (arXiv:2306.08824) 与 Costa–Sadhu (arXiv:2610.02295) 单坐标耦合准则的精确理论极限：

- **测试分布 1（$P_\varepsilon$ 迫使 $w_0 \ge 1/(2m)$）**：取三点分布 $P_\varepsilon = (1 - m - \varepsilon(1-y))\delta_0 + (m - \varepsilon y)\delta_1 + \varepsilon\delta_y$（均值 $m$），可构造 2-分量条件 i.i.d. 混合 $\rho_\varepsilon = (1-\lambda) Q_B^{\otimes 2} + \lambda Q_A^{\otimes 2} \in \mathcal{C}_3(P_\varepsilon)$ 将原子 $1$ 与原子 $y$ 完全分离（且最大相关系数 $\rho_{\max}(\rho_\varepsilon) = O(\sqrt{\varepsilon}) \to 0$），使一切非独立协议贡献仅为 $o(\varepsilon)$，从而强制独立协议权重满足 $w_0 \ge 1/(2m)$。
- **测试分布 2（$P_q$ 锁死上界）**：取 $P_q = (1 - m/q)\delta_0 + (m/q)\delta_q$，由于 $P_q^{\otimes 2} \in \mathcal{C}_3(P_q)$ 且任意二元核熵不超过 $\ln 2$，代入 $w_0 \ge 1/(2m)$ 即得精确下界：
  $$m \ge \widehat{m} := \frac{1}{2} + \max_{q \in (0, 1)} \frac{q H(q) - \frac{1}{2} H(q^2)}{\ln 2} = \frac{1}{2} + \frac{(1 - q_*)\ln(1 + q_*)}{2\ln 2} \approx 0.6171147400332022,$$
  其中 $q_* \approx 0.6909077387254078$ 满足 $(1-q)\ln(1-q) + q\ln(1+q) = 0$。故**任何无并闭纤维结构约束的单坐标耦合框架（甚至推广至任意 $k$-路并集、固定 $B$-坐标块序贯耦合、或无并闭结构约束的排列平均）均无法超越天花板**：
  $$c_* := 1 - \widehat{m} \approx \mathbf{0.3828852599667978}.$$

### 2.2 Milestone 1 形式化架构（`baseline_uc_2610_02295`: $c_{\mathrm{UC}} \ge 0.38288525$）

1. **纯有限离散熵引擎（`LeanResearch/DiscreteEntropy.lean`）**：完全基于 `Finset` 有限求和（零测度论依赖），建立自然对数二元熵 `binEnt`（与 `KernelBound.H_bin` 按 `rfl` 定义相等）、香农熵最大值定理 `shannonEnt_le_log_card`、条件熵与数据处理/条件化减熵不等式 `condEnt_le_pushforward`、二元向量链式法则 `shannonEnt_chain_rule` 与按位或熵下界 `shannonEnt_union_ge_sum_pair_condEnt`。
2. **有限条件 i.i.d. 顺序耦合框架（`LeanResearch/Coupling.lean`）**：构造一般有限辅助空间协议 `FinCondIIDProtocol`，统一涵盖独立协议 `indepProtocol` 与 Liu Example 5 共享公平硬币协议 `example5Protocol`；通过路径概率归纳证明边缘分布保真、按位或封闭支撑、有限混合 Cauchy–Schwarz 正相关性 `coupledPrefixMarg_prod_ge_sq`，并导出两协议主归约定理 `entropy_reduction_example5`（以及多协议/一般有限测度版本）。
3. **调优核乘积不等式与解析归约（`LeanResearch/KernelBound.lean`）**：以**零无穷级数、纯初等微分分析**完成 Costa–Sadhu 第 4 节与第 6 节全部解析证明：
   - 选定调优参数 $\ell_0 = 1409/2000$、$\tau_0 = \ell_0^2 = 1985281/4000000$、$m_0 = 2468459/4000000$、$\alpha_0 = 8102221/10000000$、$\beta_0 = 1897779/10000000$；
   - 证明单变量对数二元熵二阶微分不等式 `lem_entropy_one_var`、弹性单调性 `lem_M_strictAnti` 以及 `[0, 45/64]^2` 上的 16 项精确有理 `(3,3)` Bernstein 多项式证书 `lem_bernstein_tuned`（`ring` + `positivity`），得出全正方形核乘积不等式 `kernel_bound_tuned`：$H(r_{\ell_0}(x, y)) \ge \sqrt{H(g_{\ell_0}(x))}\sqrt{H(g_{\ell_0}(y))}$；
   - 证明对数坐标函数 $G(u) = e^u H(e^{-u})$、$W_0(u) = e^{2u} H(g_{\ell_0}(e^{-u}))$ 的单调性、凹凸性与差分上界，解析处理 $(0, 1/1000]$ 与 $[8, \infty)$ 尾部（`W0_ge_eight_fifths_G_of_mid`、`G16_ge_of_mid`）及 Cases 1–3，将混合不等式归约为紧矩形 $Q = [1/2048, 17] \times [0, 15/17]$ 上的 `mixture_from_compact`。
4. **纯内核 $S = 2^{56}$ 区间算术引擎与紧集证书（`LeanResearch/IntervalCert.lean` + `LeanResearch/MixtureCert.lean`）**：
   - 采用固定缩放因子 $S = 2^{56}$ 的纯 `Int`/`Nat` 定点区间算术与纯 `Nat` 标量 Horner 逼近（`expPt`/`logPt`），配合窄区间凹性 `ivLog`、`1/exp(-u)` 复用及 $2^{28}$ 对齐中值中心；
   - 通过纯内核 `decide`（零 `native_decide`）验证 1D 网格（`cert_W0_mid`、`cert_G16_mid`）、三条标量不等式（`cert_scalar1/2/3`）、接触盒局部正定 Hessian（`cert_contact_box`，裕度 $+2.3046 \times 10^{-8}$）以及 22 块 2D 证书树（`cert_compact`），最终证得 `mixture_bound_tuned`。

### 2.3 Milestone 2 突破性架构（`target_uc_03830`: $c_{\mathrm{UC}} \ge 0.3830$）

为突破单坐标障碍 $c_* \approx 0.38288526$，Milestone 2 利用并闭集族的核心结构不变量——**冻结任意前缀坐标子集 $A$ 后所得的每条后缀纤维 $T_\alpha$ 依然按位或封闭**——并结合精确有限和鞅二阶矩恒等式，100% 复用 Milestone 1 的 $\ell_0 = 1409/2000$ 核函数与 `cert_W0_mid` 证书：

#### 精确有理参数表（`LeanResearch/Milestone2Analytic.lean`）

| 参数 | Lean 常量 | 精确有理值 | 十进制近似 | 作用 |
| :--- | :--- | :--- | :--- | :--- |
| $\ell_0, \tau_0, m_0$ | `ell0`, `tau0`, `m0` | $1409/2000$, $1985281/4000000$, $2468459/4000000$ | $0.7045$, $0.49632$, $0.61711475$ | **直接复用 Milestone 1** |
| $m$ | `m_target` | $617 / 1000$ | $0.6170$ | 目标下界 $1 - m = 383/1000 = 0.3830$ |
| $w_0', w_4'$ | `w0_m2`, `w4_m2` | $4089 / 5000$, $911 / 5000$ | $0.8178$, $0.1822$ | 两协议混合权重（$w_0' + w_4' = 1$） |
| $s_*$ | `s_star` | $6627 / 10000$ | $0.6627$ | 后段冻结零概率二阶矩分离阈值 |
| $\mu$ | `mu_m2` | $37 / 2000$ | $0.0185$ | `[INEQ A]` 二阶矩惩罚系数 |
| $\lambda$ | `lam_m2` | $477 / 50000$ | $0.00954$ | $A$-冻结并闭纤维加权熵乘子 |
| $\gamma$ | `gamma_m2` | $1 / 100000$ | $0.00001$ | 严格盈余因子 $1 + \gamma$ |

#### 五步纯有限和证明链（`LeanResearch/GreedyFiber.lean`）

1. **无条件加权纤维引理（`weighted_unionClosed_fiber_le`）**：复用 Milestone 1 混合不等式 `mixture_bound_tuned`，对任意有限非空按位或封闭集 $T \subseteq (\mathrm{Fin}\,k \to \mathrm{Bool})$（含 $k = 0$ 或 $|T| = 1$）直接得出 $\sum_{j} (P_T(Y_j = 0) - m_0) H_T(Y_j \mid Y_{<j}) \le 0$。
2. **Step 1：贪心坐标排序（`greedy_swap_ordering`）**：通过对 $n - r$ 做有限归纳与对换 `Equiv.swap`，得到同基数、保并闭、保零概率下界 $> m$ 的重排集族 $S'$ 与切分点 $r \le n$，使前段 $i < r$ 均满足 $L_i \ge (1 + \gamma) H_i$，而后段 $j \ge r$ 的前缀冻结泛函均满足 $\Phi'_\gamma(p', r, j) < 0$。
3. **Step 2：二阶矩严格正下界（`second_moment_pos_of_ineqA`）**：对后段坐标应用 `[INEQ A]`，由 $\Phi'_\gamma < 0$ 推出 $\mathbb{E}[S_k(S_k - s_*)] > 0$。
4. **Step 3：四行有限和鞅绝对差补偿（`martingale_abs_diff_bound`）**：由塔式恒等式 $\sum_v P(v) s(v) x(v) = \sum_\alpha q_A(\alpha) S(\alpha)^2$ 与 $s(v) \in [0, 1]$，四行初等推导得出
   $$2\bigl(E_S\,\mathbb{E}[s H(x)] - E_H\,\mathbb{E}[s x]\bigr) \ge -\sum_{v, w} P(v) P(w)\bigl|x(v) H(x(w)) - x(w) H(x(v))\bigr|。$$
5. **Step 4–5：融合 `[INEQ B]` 与 $A$-冻结并闭纤维求和（`sum_frozen_fiber_offset_le_zero` → `entropy_reduction_greedy_fiber`）**：将 Step 2、Step 3 代入 `[INEQ B]` 得每条后段坐标的补偿盈余不等式；对全部 $n$ 维坐标求和后，将后段纤维偏移项按前 $r$ 位前缀 $\alpha$ 分组，每条非空冻结纤维 $T_\alpha$ 均按位或封闭，由引理 3.1 使纤维总偏移项 $\le 0$，导出 $(1 + \gamma)\ln|\mathcal{F}| \le \ln|\mathcal{F}|$ 矛盾！

#### Milestone 2 解析归约与纯一阶中值证书（`Milestone2Analytic.lean` + `Milestone2CertEngine/A/B.lean`）

- **`Milestone2Analytic.lean`**：用五行初等放缩证明 `phi_A_pos`（零区间算术）；纯解析证明 `scalar2_m2`、`scalar3_m2` 及一维尾部 `G24_ge_of_mid`；并将全正方形 `[INEQ A]` 与 `[INEQ B]` 归约至紧矩形 $Q_2 = [1/2048, 25] \times [0, 23/25]$（`ineqA_from_compact`、`ineqB_from_compact`），同时导出 `F_A_coord` 与 `F_B_coord` 关于 $(t, \xi)$ 的显式一阶偏导 `HasDerivAt` 引理。
- **`Milestone2CertEngine.lean` / `Milestone2CertA.lean` / `Milestone2CertB.lean`**：复用 `IntervalCert.lean` 的 $S = 2^{56}$ 内核引擎，新增共享 `expPt`/端点 `ivLog` 的打包求值器（`valBundleIV`/`gradBundleIV`）与纯一阶中值证书树验证器（**零 Hessian**），由 `scripts/gen_m2_cert.py` 生成最小分块证书，经纯内核 `decide` 证得 `cert_G24_mid`、`cert_compact_A`/`ineqA_proved` 与 `cert_compact_B`/`ineqB_proved`。

#### 理论上限与后续展望（`RESEARCH_LOG.md` 第六部分）

- 在当前二维归约（`INEQ A + INEQ B`）下，固定 $\ell_0 = 1409/2000$ 的理论天花板为 $c_{\max}(\ell_0) \approx 0.38303125$；重调单协议核参数至全局最优 $\ell = 4/5$ 也仅提升至 $c_{\max} \approx 0.38305808$（双协议混合无额外增益），证实复用 $\ell_0 = 1409/2000$ 锁定 `383/1000` 为数学与工程双重最优甜点。
- 未松弛的贪心排序 + 冻结纤维鞅框架在 5 点对抗搜索中可达 `~0.3833`（$\ell_0=0.7045$）至 `~0.3840`（$\ell=1.0$）；未来若要冲击 `0.3831+`，关键在于在 Step 3 中保留 $S$ 与 $x$ 的条件方差耦合而不粗放退化至 $S \in \{0, 1\}$。

---

## 3. 代码架构、文件清单与证书/构建统计

### 3.1 模块依赖关系（完全无环 DAG）

```text
DiscreteEntropy.lean ──▶ Coupling.lean ──▶ GreedyFiber.lean ───────────────────────────────┐
                                                                                           ▼
KernelBound.lean ──┬──▶ IntervalCert.lean ──┬──▶ MixtureCert.lean ───────────────────▶ Proposals.lean ──▶ Main.lean ──▶ LeanResearch.lean
                   │                        │        │                                     ▲
                   └──▶ Milestone2Analytic ─┴──▶ Milestone2CertEngine ──▶ Milestone2CertA ─┴──▶ Milestone2CertB
```

### 3.2 Lean 源文件清单（共 13 个文件，13,378 物理行）

| 文件路径 | 物理行数 | 所属里程碑 | 核心职责 | 单模块构建耗时（`LEAN_NUM_THREADS=2`） |
| :--- | ---: | :---: | :--- | :---: |
| `LeanResearch/DiscreteEntropy.lean` | 726 | M1 | 有限离散香农熵、链式法则、条件化减熵、按位或下界 | ~20s |
| `LeanResearch/Coupling.lean` | 1,249 | M1 | 有限条件 i.i.d. 顺序耦合、`example5Protocol`、主归约定理 | 31s |
| `LeanResearch/KernelBound.lean` | 1,909 | M1 | `kernel_bound_tuned`（含 Bernstein 证书）、解析尾部、`mixture_from_compact` | 47s |
| `LeanResearch/IntervalCert.lean` | 4,058 | M1 | $S = 2^{56}$ 纯内核区间算术引擎（`expPt`/`logPt`/梯度/Hessian/树验证器） | 57s |
| `LeanResearch/MixtureCert.lean` | 417 | M1 | M1 紧区域证书（1D 156+176 段、Hessian 71 叶、2D 791 叶）→ `mixture_bound_tuned` | 273s |
| `LeanResearch/GreedyFiber.lean` | 1,399 | M2 | 纤维加权引理、贪心排序、鞅下界、`entropy_reduction_greedy_fiber` | 22s |
| `LeanResearch/Milestone2Analytic.lean` | 1,270 | M2 | M2 参数、`phi_A_pos`、`G24_ge_of_mid`、`ineqA/B_from_compact`、偏导引理 | 30s |
| `LeanResearch/Milestone2CertEngine.lean` | 1,558 | M2 | M2 纯内核区间引擎（`checkGridG24`、打包求值器、`checkTreeA/B`） | 25s |
| `LeanResearch/Milestone2CertA.lean` | 301 | M2 | `cert_G24_mid`（35 段）+ `cert_compact_A`（601 叶，22 块）→ `ineqA_proved` | 144s |
| `LeanResearch/Milestone2CertB.lean` | 373 | M2 | `cert_compact_B`（889 叶，30 块）→ `ineqB_proved` | 196s |
| `LeanResearch/Proposals.lean` | 79 | M1+M2 | 顶层核心定义（零改动）+ `baseline_uc_2610_02295` 与 `target_uc_03830` 完整证明 | 29s |
| `LeanResearch/Main.lean` | 37 | M1+M2 | 顶层封装定理与全量 `#print axioms` 审计入口 | 14s |
| `LeanResearch.lean` | 2 | M1+M2 | 库根模块（`import LeanResearch.Proposals` + `import LeanResearch.Main`） | 13s |
| **总计** | **13,378** | **M1+M2** | **全量零 `sorry`、零 `native_decide` 形式化验证库** | **全量构建 6622 jobs 通过** |

### 3.3 数值证书精细统计（M1 + M2）

| 证书项 | 生成脚本（耗时） | 目标区域 | 验证方法 | 网格段 / 叶节点数 | `decide` 分块数 | 最小认证裕度 |
| :--- | :--- | :--- | :--- | ---: | ---: | :--- |
| M1: `cert_W0_mid` | `scripts/gen_baseline_cert.py` (2.8s) | $[1/1000, 8]$ | 单调网格 | 156 段 | 4 | $> 0$ |
| M1: `cert_G16_mid` | `scripts/gen_baseline_cert.py` | $[1/1000, 8]$ | 单调网格 | 176 段 | 4 | $> 0$ |
| M1: `cert_contact_box` | `scripts/gen_baseline_cert.py` | $[t_c \pm 1/32] \times [0, 1/32]$ | 正定 Hessian 树 | 71 叶 | 1 | $+2.3046 \times 10^{-8}$ |
| M1: `cert_compact` | `scripts/gen_baseline_cert.py` | $[1/2048, 17] \times [0, 15/17]$ | 直接 + 1 阶 MV + 接触盒 | 791 叶 | 22 | $> 0$ |
| M2: `cert_G24_mid` | `scripts/gen_m2_cert.py` (4.97s) | $[1/1000, 8]$ | 单调网格 | 35 段 | 1 | $+2.42 \times 10^{-2}$ |
| M2: `cert_compact_A` | `scripts/gen_m2_cert.py` | $[1/2048, 25] \times [0, 23/25]$ | 直接(8) + 1 阶 MV(593) | 601 叶 | 22 | $+5.82 \times 10^{-5}$ |
| M2: `cert_compact_B` | `scripts/gen_m2_cert.py` | $[1/2048, 25] \times [0, 23/25]$ | 直接(8) + 1 阶 MV(881) | 889 叶 | 30 | $+5.43 \times 10^{-5}$ |

### 3.4 研究与生成脚本索引（`scripts/`）

- **证书生成器（精确复刻 Lean $S = 2^{56}$ 整数算术）**：`scripts/gen_baseline_cert.py`、`scripts/gen_m2_cert.py`
- **数学探索、障碍验证与蓝图脚本**：`scripts/research_03830.py`、`scripts/cert_03830_blueprint.py`、`scripts/exp_pareto_ell0.py`、`scripts/exp_pareto_complete.py`、`scripts/exp_tune_03830.py`、`scripts/exp_audit_03830.py`、`scripts/exp_final_2d_theorem.py`、`scripts/exp_second_moment_proof.py`、`scripts/exp_martingale_opt.py`、`scripts/exp_martingale_proof.py`、`scripts/exp_fiber_bootstrapping.py`、`scripts/exp_landscape.py`、`scripts/exp_tilt_and_global.py`、`scripts/exp_bump_proof.py`、`scripts/exp_max_HZ0.py`、`scripts/exp_analyze_martingale_proof.py`、`scripts/exp_bilinear_cert.py`、`scripts/exp_pareto_frontier.py`

---

## 4. 独立审计与验证记录

### 4.1 禁用关键字全仓扫描

在 `LeanResearch.lean` 与 `LeanResearch/*.lean` 全仓执行正则扫描 `\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|implemented_by|\bpartial\b`：
- **代码体命中数**：**0**（全部命中均位于模块文档注释 `/-! ... -/` 中对“零 `sorry`、零 `native_decide`”的中文说明）。
- **构建期 `sorry` 警告数**：**0**（`lake build` 全流程无任何 `declaration uses 'sorry'` 警告）。

### 4.2 红线审查（`LeanResearch/Proposals.lean`）

逐行比对原始文件与最终文件，确认以下全部核心定义与定理陈述**逐字符未改动**：
- `IsUnionClosed`
- `HasNonemptyMember`
- `freq`
- `IsUnionClosedLowerBound`
- `theorem baseline_uc_2610_02295 : IsUnionClosedLowerBound (38288525 / 100000000 : ℝ)`
- `theorem target_uc_03830 : IsUnionClosedLowerBound (383 / 1000 : ℝ)`

### 4.3 完整构建与 `#print axioms` 逐字输出

执行全仓构建 `lake build`（设置 `LEAN_NUM_THREADS=2`，注：Lake 5.0 不支持 `-j` 参数）：
```text
⚠ [6616/6622] Built LeanResearch.Proposals (29s)
⚠ [6618/6622] Built LeanResearch.Main (14s)
✔ [6620/6622] Built LeanResearch (13s)
Build completed successfully (6622 jobs).
```

执行 `lake env lean LeanResearch\Main.lean` 的**逐字（verbatim）`#print axioms` 输出**：
```text
'Proposal4_UnionClosed.baseline_uc_2610_02295' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.baseline_uc_2610_02295_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.target_uc_03830' depends on axioms: [propext, Classical.choice, Quot.sound]
'Proposal4_UnionClosed.target_uc_03830_proof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. 最小可复现构建与核验指令（Windows PowerShell）

```powershell
# 1. 配置 Lean 4 工具链与并发线程限制（Lake 5.0 不支持 -j）
$env:PATH = "$env:USERPROFILE\.elan\bin;$env:PATH"
$env:LEAN_NUM_THREADS = "2"

# 2. 全仓构建（自动构建 Proposals、Main 及全部 11 个子模块）
lake build

# 3. 验证顶层双定理的公理集合（必须严格仅为 propext, Classical.choice, Quot.sound）
lake env lean LeanResearch\Main.lean

# 4. 全仓禁用关键字审计扫描
Select-String -Path LeanResearch.lean,LeanResearch\*.lean `
  -Pattern '\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b|implemented_by|\bpartial\b'

# 5. （可选）从零重新生成 M1 / M2 数值证书源文件
D:\miniconda3\python.exe -u scripts\gen_baseline_cert.py
D:\miniconda3\python.exe -u scripts\gen_m2_cert.py
```
