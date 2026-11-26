# 课题 P4：并闭集猜想（Frankl 猜想）通用频率下界收紧

## 1. 原论文信息
- **标题**：*Beyond Liu's 0.382709 threshold for the union-closed sets conjecture*
- **作者**：Simone Costa, Ankan Sadhu
- **年份 / 编号**：2026 / `arXiv:2610.02295` (`math.CO`)
- **当前 SOTA 数值**：在 Jingbo Liu 的条件独立同分布耦合（conditionally i.i.d. coupling）框架下，组合独立协议与 Liu 的 Example 5，先严格证明了 Liu 猜想的 $0.3827090879\dots$ 门槛，进一步通过参数调优将并闭集猜想的通用频率下界推进至 **$c_{\mathrm{UC}} \ge 0.3828852549667978$**。

## 2. 目标新界与推进依据
- **目标新界**：在 Lean 4 中沿着「Gilmer ($0.01$) $\to$ Chase–Lovett / Sawin ($0.38234$) $\to$ Liu ($0.382709$) $\to$ Costa–Sadhu ($0.382885$)」的阶梯完成基线形式化，随后通过搜索**三协议混合 / 分段耦合核（multi-protocol coupling）**或更高阶联合采样分布，将通用下界推进至 **$c_{\mathrm{UC}} \ge 0.3830$**（长期冲击 **$0.3835+$**）。
- **为什么有希望推进**：该方向从 $0.01 \to 0.38 \to 0.38234 \to 0.382709 \to 0.382885$ 的每一次推进，核心瓶颈都不是组合结构本身，而是**耦合协议参数寻优 + 低维紧区域 $[0,1]^k$ 上二元熵不等式的严格证明**。AI 可以在外部使用非线性优化（CMA-ES / L-BFGS / 符号回归）搜索新的耦合转移矩阵，再用自适应区间细分（interval arithmetic branch-and-bound）生成有理 Taylor/Padé 上下界证书，由 Lean 4 机械验证。

## 3. Lean 4 基线复现难度与突破路线
- **基线复现难度**：**中（★★★☆☆）**。并闭集族本身的 Lean 4 定义不足 20 行（纯 `Finset (Finset α)`），主要前置工作是把有限离散熵 $H(X)$ 的链式法则与条件熵次可加性（约 150 行标准有限求和引理）封装完毕。
- **突破路线**：
  1. **离散熵引擎**：基于 Mathlib 的 `Real.log` 与 `Finset.sum` 封装有限分布的 Shannon 熵、KL 散度与条件 i.i.d. 耦合不等式框架（只需一次封装，所有阶梯复用）。
  2. **区间算术证书验证器**：在 Lean 4 中编写针对二元熵函数 $h(p) = -p\log_2 p - (1-p)\log_2(1-p)$ 的分段有理多项式包络（piecewise rational envelope），将外部搜索出的区间细分证明树导入 Lean 4，用 `nlinarith` / `norm_num` 自动闭合每个小网格。
  3. **多协议搜索突破**：突破 Costa–Sadhu 的两协议凸组合，搜索 $3\sim 4$ 协议分段耦合方案，在 $p$ 的临界区（如 $p \approx 0.383$ 附近）抬高熵比值下界，直接认证 $c_{\mathrm{UC}} \ge 0.3830$。

## 4. 核心入口文件
- 主定理声明：`LeanResearch/Proposals.lean`（`baseline_uc_2610_02295` 与 `target_uc_03830`）
