import LeanResearch.Coupling

/-!
# Milestone 2 贪心排序、冻结并闭纤维与鞅二阶矩归约框架（Greedy Fiber Reduction）

本文件以纯有限组合求和（零测度论依赖）实现突破单坐标障碍、迈向 `c_UC ≥ 383/1000`
（`target_uc_03830`）的全部离散熵与耦合归约核心：

1. `weighted_unionClosed_fiber_le`（引理 3.1）：对任意有限非空按位或封闭集族 `T`
   （含 `k = 0` 或 `|T| = 1`，无需非空成员假设），复用 Milestone 1 两协议逐点不等式
   直接给出无条件加权熵不等式 `∑_j (P(Y_j = 0) - m0) H(Y_j | Y_{<j}) ≤ 0`。
2. `greedy_swap_ordering`（Step 1）：基于 `Equiv.swap` 的 `n - r` 有限归纳，得到保持基数、
   按位或封闭性与全体坐标零概率下界的坐标重排集族 `S'` 与分割点 `r ≤ n`，满足前段
   `L_i ≥ (1 + γ) H_i`、后段 `Φ'_γ(p', r, j) < 0`。
3. `second_moment_pos_of_ineqA`（Step 2）：由 `[INEQ A]` 推出后段坐标的冻结零概率二阶矩
   严格下界 `E[S(S - s_*)] > 0`。
4. `martingale_abs_diff_bound`（Step 3）：四行纯有限和鞅绝对差补偿下界。
5. `entropy_reduction_greedy_fiber`（Step 4–5 主定理）：融合 `[INEQ A]`、`[INEQ B]`、
   Step 1–3 与 `A`-冻结并闭纤维引理，输出与 `IsUnionClosedLowerBound (1 - m)` 定义等价的
   并闭集下界结论（不导入 `LeanResearch.Proposals` 以保持依赖无环）。
-/

namespace Proposal4_UnionClosed

open scoped BigOperators

/-! ## 1. 坐标零概率、条件熵与两协议下界封装 -/

/-- 第 `j` 位取 `false`（即 0）的边缘概率 `P(X_j = 0)` -/
noncomputable def coordZeroProb {n : ℕ} (p : (Fin n → Bool) → ℝ) (j : Fin n) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x j = false), p x

/-- 第 `i` 位的条件二元熵 `H(X_i | X_{<i})` -/
noncomputable def coordCondEnt {n : ℕ} (p : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  ∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * binEnt (condZeroProb p i v)

/-- 第 `i` 位上的两协议（独立 + Example 5 剖面 `ψ`）加权并集熵下界 `L_i` -/
noncomputable def coordL (ψ : ℝ → ℝ) (w0 w4 : ℝ) {n : ℕ}
    (p : (Fin n → Bool) → ℝ) (i : Fin n) : ℝ :=
  w0 * (∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
        (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
          binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
  w4 * (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2

lemma coordCondEnt_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (i : Fin n) :
    0 ≤ coordCondEnt p i :=
  Finset.sum_nonneg fun v _ =>
    mul_nonneg (prefixMarg_nonneg hp _ _ _)
      (binEnt_nonneg (condZeroProb_mem_Icc hp i v).1 (condZeroProb_mem_Icc hp i v).2)

lemma coordL_nonneg (ψ : ℝ → ℝ) {w0 w4 : ℝ} (hw0 : 0 ≤ w0) (hw4 : 0 ≤ w4)
    {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (i : Fin n) :
    0 ≤ coordL ψ w0 w4 p i := by
  refine add_nonneg ?_ (mul_nonneg hw4 (sq_nonneg _))
  refine mul_nonneg hw0 (Finset.sum_nonneg fun v₁ _ => Finset.sum_nonneg fun v₂ _ => ?_)
  have hx₁ := condZeroProb_mem_Icc hp i v₁
  have hx₂ := condZeroProb_mem_Icc hp i v₂
  exact mul_nonneg
    (mul_nonneg (prefixMarg_nonneg hp _ _ _) (prefixMarg_nonneg hp _ _ _))
    (binEnt_nonneg (mul_nonneg hx₁.1 hx₂.1) (by nlinarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]))

lemma sum_coordL_le_log_card {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (huc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S)
    (f ψ : ℝ → ℝ) (w0 w4 : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x))
    (hw0 : 0 ≤ w0) (hw4 : 0 ≤ w4) (hw : w0 + w4 = 1)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f x * f y) ≥ ψ x * ψ y) :
    ∑ i : Fin n, coordL ψ w0 w4 (unifPMF S) i ≤ Real.log (S.card : ℝ) := by
  set p := unifPMF S
  have hp_nonneg : ∀ x, 0 ≤ p x := unifPMF_nonneg S
  have hp_sum : ∑ x : Fin n → Bool, p x = 1 := sum_univ_unifPMF hS
  have hp_supp : ∀ x, x ∉ S → p x = 0 := fun _ hx => unifPMF_eq_zero_of_not_mem hx
  set π := example5Protocol f hf
  have hsplit :
      ∑ i : Fin n, coordL ψ w0 w4 p i =
        w0 * (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
          (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
            binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
        w4 * (∑ i : Fin n,
          (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2) := by
    simp only [coordL, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit]
  have h0_le :
      ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
        (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
          binEnt (condZeroProb p i v₁ * condZeroProb p i v₂) ≤ Real.log (S.card : ℝ) :=
    le_trans (shannonEnt_union_indep_ge p hp_nonneg hp_sum)
      (shannonEnt_unionMarg_coupledPMF_le hS huc hp_nonneg hp_sum hp_supp indepProtocol)
  have h4_le :
      ∑ i : Fin n,
        (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2 ≤
      Real.log (S.card : ℝ) := by
    have hstep1 :
        ∑ i : Fin n,
          (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2 ≤
        ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
          coupledPrefixMarg p π i.1 i.2.le (v₁, v₂) *
            binEnt (π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (coupledPrefixMarg_prod_ge_sq p hp_nonneg hp_sum π i ψ) ?_
      refine Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => ?_
      have hker : π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂) =
          condZeroProb p i v₁ * condZeroProb p i v₂ +
            f (condZeroProb p i v₁) * f (condZeroProb p i v₂) :=
        example5Protocol_kernel f hf _ _
      rw [hker]
      exact mul_le_mul_of_nonneg_left
        (hK _ (condZeroProb_mem_Icc hp_nonneg i v₁) _ (condZeroProb_mem_Icc hp_nonneg i v₂))
        (coupledPrefixMarg_nonneg hp_nonneg π i.1 i.2.le (v₁, v₂))
    exact le_trans hstep1
      (le_trans (shannonEnt_union_coupledPMF_ge p hp_nonneg hp_sum π)
        (shannonEnt_unionMarg_coupledPMF_le hS huc hp_nonneg hp_sum hp_supp π))
  calc
    w0 * (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
          (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
            binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
      w4 * (∑ i : Fin n,
          (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2)
      ≤ w0 * Real.log (S.card : ℝ) + w4 * Real.log (S.card : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left h0_le hw0) (mul_le_mul_of_nonneg_left h4_le hw4)
    _ = (w0 + w4) * Real.log (S.card : ℝ) := by ring
    _ = Real.log (S.card : ℝ) := by rw [hw, one_mul]

/-! ## 2. 引理 3.1：无条件加权 Milestone 1 并闭纤维不等式 -/

/-- **引理 3.1（无条件加权并闭纤维不等式）**：对任意有限非空按位或封闭集 `T`
    （允许 `k = 0`，允许 `|T| = 1`，无需存在非空成员），均有
    `∑_j (P(Y_j = 0) - m0) H(Y_j | Y_{<j}) ≤ 0`。 -/
theorem weighted_unionClosed_fiber_le {k : ℕ} (T : Finset (Fin k → Bool))
    (hT : T.Nonempty) (huc : ∀ x ∈ T, ∀ y ∈ T, vecOr x y ∈ T)
    (f ψ : ℝ → ℝ) (α0 β0 m0 : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x))
    (hα0 : 0 ≤ α0) (hβ0 : 0 ≤ β0) (hαβ0 : α0 + β0 = 1) (hm0 : 0 < m0)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f x * f y) ≥ ψ x * ψ y)
    (hM0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          2 * m0 * (α0 * binEnt (x * y) + β0 * (ψ x * ψ y)) ≥ x * binEnt y + y * binEnt x) :
    ∑ j : Fin k, (coordZeroProb (unifPMF T) j - m0) * coordCondEnt (unifPMF T) j ≤ 0 := by
  set p := unifPMF T
  have hp_nonneg : ∀ x, 0 ≤ p x := unifPMF_nonneg T
  have hp_sum : ∑ x : Fin k → Bool, p x = 1 := sum_univ_unifPMF hT
  -- 逐坐标积分 hM0 得到 coordZeroProb * coordCondEnt ≤ m0 * coordL
  have hcoord : ∀ j : Fin k,
      coordZeroProb p j * coordCondEnt p j ≤ m0 * coordL ψ α0 β0 p j := by
    intro j
    have hint :
        ∑ v₁ : Fin j.1 → Bool, ∑ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (condZeroProb p j v₁ * binEnt (condZeroProb p j v₂) +
              condZeroProb p j v₂ * binEnt (condZeroProb p j v₁)) ≤
        ∑ v₁ : Fin j.1 → Bool, ∑ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (2 * m0 * (α0 * binEnt (condZeroProb p j v₁ * condZeroProb p j v₂) +
              β0 * (ψ (condZeroProb p j v₁) * ψ (condZeroProb p j v₂)))) :=
      Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ =>
        mul_le_mul_of_nonneg_left
          (hM0 _ (condZeroProb_mem_Icc hp_nonneg j v₁) _ (condZeroProb_mem_Icc hp_nonneg j v₂))
          (mul_nonneg (prefixMarg_nonneg hp_nonneg _ _ _) (prefixMarg_nonneg hp_nonneg _ _ _))
    have hlhs :
        ∑ v₁ : Fin j.1 → Bool, ∑ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (condZeroProb p j v₁ * binEnt (condZeroProb p j v₂) +
              condZeroProb p j v₂ * binEnt (condZeroProb p j v₁)) =
        2 * (coordZeroProb p j * coordCondEnt p j) := by
      have hterm : ∀ v₁ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (condZeroProb p j v₁ * binEnt (condZeroProb p j v₂) +
              condZeroProb p j v₂ * binEnt (condZeroProb p j v₁)) =
          (prefixMarg p j.1 j.2.le v₁ * condZeroProb p j v₁) *
            (prefixMarg p j.1 j.2.le v₂ * binEnt (condZeroProb p j v₂)) +
          (prefixMarg p j.1 j.2.le v₁ * binEnt (condZeroProb p j v₁)) *
            (prefixMarg p j.1 j.2.le v₂ * condZeroProb p j v₂) := fun _ _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_prefixMarg_mul_condZeroProb hp_nonneg j]
      change coordZeroProb p j * coordCondEnt p j + coordCondEnt p j * coordZeroProb p j =
        2 * (coordZeroProb p j * coordCondEnt p j)
      ring
    have hrhs :
        ∑ v₁ : Fin j.1 → Bool, ∑ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (2 * m0 * (α0 * binEnt (condZeroProb p j v₁ * condZeroProb p j v₂) +
              β0 * (ψ (condZeroProb p j v₁) * ψ (condZeroProb p j v₂)))) =
        2 * (m0 * coordL ψ α0 β0 p j) := by
      have hterm : ∀ v₁ v₂ : Fin j.1 → Bool,
          (prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
            (2 * m0 * (α0 * binEnt (condZeroProb p j v₁ * condZeroProb p j v₂) +
              β0 * (ψ (condZeroProb p j v₁) * ψ (condZeroProb p j v₂)))) =
          2 * m0 * (α0 * ((prefixMarg p j.1 j.2.le v₁ * prefixMarg p j.1 j.2.le v₂) *
              binEnt (condZeroProb p j v₁ * condZeroProb p j v₂)) +
            β0 * ((prefixMarg p j.1 j.2.le v₁ * ψ (condZeroProb p j v₁)) *
              (prefixMarg p j.1 j.2.le v₂ * ψ (condZeroProb p j v₂)))) := fun _ _ => by ring
      unfold coordL
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, sq]
      ring
    rw [hlhs, hrhs] at hint
    linarith
  -- 对 j 求和，结合 sum_coordL_le_log_card 与链式法则
  have hsum_le :
      ∑ j : Fin k, coordZeroProb p j * coordCondEnt p j ≤
        m0 * ∑ j : Fin k, coordCondEnt p j := by
    have hchain : ∑ j : Fin k, coordCondEnt p j = Real.log (T.card : ℝ) := by
      have h1 := shannonEnt_chain_rule p hp_nonneg hp_sum
      rw [shannonEnt_univ_unifPMF hT] at h1
      exact h1.symm
    calc
      ∑ j : Fin k, coordZeroProb p j * coordCondEnt p j
          ≤ ∑ j : Fin k, m0 * coordL ψ α0 β0 p j :=
            Finset.sum_le_sum fun j _ => hcoord j
      _ = m0 * ∑ j : Fin k, coordL ψ α0 β0 p j := (Finset.mul_sum ..).symm
      _ ≤ m0 * Real.log (T.card : ℝ) :=
            mul_le_mul_of_nonneg_left
              (sum_coordL_le_log_card hT huc f ψ α0 β0 hf hα0 hβ0 hαβ0 hK) hm0.le
      _ = m0 * ∑ j : Fin k, coordCondEnt p j := by rw [hchain]
  have hsub :
      ∑ j : Fin k, (coordZeroProb p j - m0) * coordCondEnt p j =
        (∑ j : Fin k, coordZeroProb p j * coordCondEnt p j) -
          m0 * ∑ j : Fin k, coordCondEnt p j := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-! ## 3. Step 1：前缀条件零概率、`greedyPhi` 与 `Equiv.swap` 贪心排序 -/

/-- 前 `r` 位前缀等于 `α` 且第 `j` 位取 `false` 的联合概率 -/
noncomputable def prefixCoordFalse {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false), p x

/-- 给定前 `r` 位前缀 `α` 时，第 `j` 位取 `false` 的条件概率 `S_{r,j}(α)` -/
noncomputable def prefixCondZeroProb {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) : ℝ :=
  prefixCoordFalse p r hr j α / prefixMarg p r hr α

/-- 贪心排序判别泛函 `Φ'_γ(p, r, j)` -/
noncomputable def greedyPhi (ψ : ℝ → ℝ) (w0 w4 gamma : ℝ) {n : ℕ}
    (p : (Fin n → Bool) → ℝ) (r : ℕ) (hr : r ≤ n) (j : Fin n) : ℝ :=
  w0 * (∑ α₁ : Fin r → Bool, ∑ α₂ : Fin r → Bool,
        (prefixMarg p r hr α₁ * prefixMarg p r hr α₂) *
          binEnt (prefixCondZeroProb p r hr j α₁ * prefixCondZeroProb p r hr j α₂)) +
  w4 * (∑ α : Fin r → Bool, prefixMarg p r hr α * ψ (prefixCondZeroProb p r hr j α)) ^ 2 -
  (1 + gamma) *
    (∑ α : Fin r → Bool, prefixMarg p r hr α * binEnt (prefixCondZeroProb p r hr j α))

lemma prefixCoordFalse_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) :
    0 ≤ prefixCoordFalse p r hr j α :=
  Finset.sum_nonneg fun x _ => hp x

lemma prefixCoordFalse_le_prefixMarg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) :
    prefixCoordFalse p r hr j α ≤ prefixMarg p r hr α := by
  unfold prefixCoordFalse prefixMarg
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hp x)
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩

lemma prefixCondZeroProb_mem_Icc {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) :
    prefixCondZeroProb p r hr j α ∈ Set.Icc (0 : ℝ) 1 := by
  unfold prefixCondZeroProb
  have ha := prefixCoordFalse_nonneg hp r hr j α
  have hw := prefixMarg_nonneg hp r hr α
  have hle := prefixCoordFalse_le_prefixMarg hp r hr j α
  refine ⟨div_nonneg ha hw, ?_⟩
  by_cases hw0 : prefixMarg p r hr α = 0
  · simp [hw0]
  · exact (div_le_one (lt_of_le_of_ne hw (Ne.symm hw0))).mpr hle

lemma prefixMarg_mul_prefixCondZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) :
    prefixMarg p r hr α * prefixCondZeroProb p r hr j α = prefixCoordFalse p r hr j α := by
  unfold prefixCondZeroProb
  by_cases hw0 : prefixMarg p r hr α = 0
  · have ha0 : prefixCoordFalse p r hr j α = 0 :=
      le_antisymm (hw0 ▸ prefixCoordFalse_le_prefixMarg hp r hr j α)
        (prefixCoordFalse_nonneg hp r hr j α)
    rw [hw0, ha0, zero_mul]
  · exact mul_div_cancel₀ _ hw0

lemma sum_prefixMarg_mul_prefixCondZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (r : ℕ) (hr : r ≤ n) (j : Fin n) :
    ∑ α : Fin r → Bool, prefixMarg p r hr α * prefixCondZeroProb p r hr j α =
      coordZeroProb p j := by
  simp_rw [prefixMarg_mul_prefixCondZeroProb hp r hr j]
  unfold prefixCoordFalse coordZeroProb
  have hfilt : ∀ α : Fin r → Bool,
      Finset.univ.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false) =
        (Finset.univ.filter (fun x : Fin n → Bool => x j = false)).filter
          (fun x => prefixVec hr x = α) := by
    intro α
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_comm
  simp_rw [hfilt]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

/-- 塔式恒等式：`r ≤ i` 时，精细前缀上 `P(v) x(v)` 按粗前缀 `α` 纤维求和等于 `q_r(α) S_{r,i}(α)` -/
lemma sum_fiber_prefixMarg_mul_condZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    {r : ℕ} {i : Fin n} (hri : r ≤ i.1) (α : Fin r → Bool) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin i.1 → Bool => prefixVec hri v = α),
        prefixMarg p i.1 i.2.le v * condZeroProb p i v =
      prefixMarg p r (le_trans hri i.2.le) α *
        prefixCondZeroProb p r (le_trans hri i.2.le) i α := by
  rw [prefixMarg_mul_prefixCondZeroProb hp r (le_trans hri i.2.le) i α]
  simp_rw [prefixMarg_mul_condZeroProb hp i]
  unfold prefixMarg prefixCoordFalse
  have hfilt : ∀ v ∈ Finset.univ.filter (fun v : Fin i.1 → Bool => prefixVec hri v = α),
      Finset.univ.filter (fun x : Fin n → Bool => prefixVec i.2 x = Fin.snoc v false) =
        (Finset.univ.filter (fun x : Fin n → Bool =>
          prefixVec (le_trans hri i.2.le) x = α ∧ x i = false)).filter
          (fun x => prefixVec i.2.le x = v) := by
    intro v hv
    have hv' : prefixVec hri v = α := (Finset.mem_filter.mp hv).2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixVec_succ_eq_snoc_iff i.2]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by rw [← prefixVec_comp hri i.2.le x, h1, hv'], h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩
      exact ⟨h1, h2⟩
  rw [Finset.sum_congr rfl fun v hv => by rw [hfilt v hv]]
  refine Finset.sum_fiberwise_of_maps_to ?_ p
  intro x hx
  have hx' := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [prefixVec_comp hri i.2.le x]
  exact hx'.1

lemma prefixCondZeroProb_diag {n : ℕ} (p : (Fin n → Bool) → ℝ)
    {r : ℕ} (hr : r < n) (α : Fin r → Bool) :
    prefixCondZeroProb p r hr.le ⟨r, hr⟩ α = condZeroProb p ⟨r, hr⟩ α := by
  unfold prefixCondZeroProb prefixCoordFalse condZeroProb prefixMarg
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp [prefixVec_succ_eq_snoc_iff hr]

lemma greedyPhi_diag (ψ : ℝ → ℝ) (w0 w4 gamma : ℝ) {n : ℕ}
    (p : (Fin n → Bool) → ℝ) {r : ℕ} (hr : r < n) :
    greedyPhi ψ w0 w4 gamma p r hr.le ⟨r, hr⟩ =
      coordL ψ w0 w4 p ⟨r, hr⟩ - (1 + gamma) * coordCondEnt p ⟨r, hr⟩ := by
  unfold greedyPhi coordL coordCondEnt
  simp_rw [prefixCondZeroProb_diag p hr]

/-! ### 坐标置换对前缀分布与 `greedyPhi` 的保持性 -/

/-- 坐标置换作用在二元向量上：`x ↦ x ∘ σ` -/
def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool) : Fin n → Bool :=
  fun i => x (σ i)

def permVecEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := permVec σ
  invFun := permVec σ.symm
  left_inv x := by funext i; simp [permVec]
  right_inv x := by funext i; simp [permVec]

/-- 坐标置换作用在有限集族上 -/
def permSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n → Bool)) :
    Finset (Fin n → Bool) :=
  S.image (permVec σ)

lemma permSet_card {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n → Bool)) :
    (permSet σ S).card = S.card :=
  Finset.card_image_of_injective S (permVecEquiv σ).injective

lemma permSet_nonempty {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) : (permSet σ S).Nonempty :=
  hS.image (permVec σ)

lemma permVec_vecOr {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n → Bool) :
    permVec σ (vecOr x y) = vecOr (permVec σ x) (permVec σ y) := by
  funext i
  rfl

lemma permSet_unionClosed {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Finset (Fin n → Bool)}
    (huc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S) :
    ∀ x ∈ permSet σ S, ∀ y ∈ permSet σ S, vecOr x y ∈ permSet σ S := by
  intro x hx y hy
  rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
  rw [← permVec_vecOr]
  exact Finset.mem_image.mpr ⟨vecOr a b, huc a ha b hb, rfl⟩

lemma unifPMF_permSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n → Bool))
    (x : Fin n → Bool) :
    unifPMF (permSet σ S) (permVec σ x) = unifPMF S x := by
  unfold unifPMF
  have hmem : permVec σ x ∈ permSet σ S ↔ x ∈ S := by
    simp only [permSet, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hxy⟩
      have := (permVecEquiv σ).injective hxy
      rwa [← this]
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [permSet_card]
  by_cases hx : x ∈ S
  · simp [hx, hmem.mpr hx]
  · simp [hx, show permVec σ x ∉ permSet σ S from mt hmem.mp hx]

lemma coordZeroProb_permSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n → Bool))
    (i : Fin n) :
    coordZeroProb (unifPMF (permSet σ S)) i = coordZeroProb (unifPMF S) (σ i) := by
  unfold coordZeroProb
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (permVecEquiv σ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if permVec σ x i = false then unifPMF (permSet σ S) (permVec σ x) else 0) =
    if x (σ i) = false then unifPMF S x else 0
  rw [unifPMF_permSet]
  rfl

lemma prefixVec_permVec_of_fix {n r k : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (hkr : k ≤ r) (hkn : k ≤ n) (x : Fin n → Bool) :
    prefixVec hkn (permVec σ x) = prefixVec hkn x := by
  funext j
  change x (σ ⟨j.1, lt_of_lt_of_le j.2 hkn⟩) = x ⟨j.1, lt_of_lt_of_le j.2 hkn⟩
  rw [hfix ⟨j.1, lt_of_lt_of_le j.2 hkn⟩ (lt_of_lt_of_le j.2 hkr)]

lemma prefixMarg_permSet_of_fix {n r k : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (hkr : k ≤ r) (hkn : k ≤ n)
    (S : Finset (Fin n → Bool)) (v : Fin k → Bool) :
    prefixMarg (unifPMF (permSet σ S)) k hkn v = prefixMarg (unifPMF S) k hkn v := by
  unfold prefixMarg
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (permVecEquiv σ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if prefixVec hkn (permVec σ x) = v then unifPMF (permSet σ S) (permVec σ x) else 0) =
    if prefixVec hkn x = v then unifPMF S x else 0
  rw [prefixVec_permVec_of_fix σ hfix hkr hkn x, unifPMF_permSet]

lemma condZeroProb_permSet_of_fix {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (S : Finset (Fin n → Bool))
    {i : Fin n} (hi : i.1 < r) (v : Fin i.1 → Bool) :
    condZeroProb (unifPMF (permSet σ S)) i v = condZeroProb (unifPMF S) i v := by
  unfold condZeroProb
  rw [prefixMarg_permSet_of_fix σ hfix (Nat.succ_le_of_lt hi) i.2 S,
    prefixMarg_permSet_of_fix σ hfix hi.le i.2.le S]

lemma coordCondEnt_permSet_of_fix {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (S : Finset (Fin n → Bool))
    {i : Fin n} (hi : i.1 < r) :
    coordCondEnt (unifPMF (permSet σ S)) i = coordCondEnt (unifPMF S) i := by
  unfold coordCondEnt
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [prefixMarg_permSet_of_fix σ hfix hi.le i.2.le S,
    condZeroProb_permSet_of_fix σ hfix S hi]

lemma coordL_permSet_of_fix (ψ : ℝ → ℝ) (w0 w4 : ℝ) {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (S : Finset (Fin n → Bool))
    {i : Fin n} (hi : i.1 < r) :
    coordL ψ w0 w4 (unifPMF (permSet σ S)) i = coordL ψ w0 w4 (unifPMF S) i := by
  unfold coordL
  simp_rw [prefixMarg_permSet_of_fix σ hfix hi.le i.2.le S,
    condZeroProb_permSet_of_fix σ hfix S hi]

lemma prefixCoordFalse_permSet_of_fix {n r : ℕ} (σ : Equiv.Perm (Fin n))
    (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (hr : r ≤ n)
    (S : Finset (Fin n → Bool)) (j : Fin n) (α : Fin r → Bool) :
    prefixCoordFalse (unifPMF (permSet σ S)) r hr j α =
      prefixCoordFalse (unifPMF S) r hr (σ j) α := by
  unfold prefixCoordFalse
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp (permVecEquiv σ)]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (if prefixVec hr (permVec σ x) = α ∧ permVec σ x j = false then
      unifPMF (permSet σ S) (permVec σ x) else 0) =
    if prefixVec hr x = α ∧ x (σ j) = false then unifPMF S x else 0
  rw [prefixVec_permVec_of_fix σ hfix (le_refl r) hr x, unifPMF_permSet]
  rfl

lemma greedyPhi_permSet_of_fix (ψ : ℝ → ℝ) (w0 w4 gamma : ℝ) {n r : ℕ}
    (σ : Equiv.Perm (Fin n)) (hfix : ∀ t : Fin n, t.1 < r → σ t = t) (hr : r ≤ n)
    (S : Finset (Fin n → Bool)) (j : Fin n) :
    greedyPhi ψ w0 w4 gamma (unifPMF (permSet σ S)) r hr j =
      greedyPhi ψ w0 w4 gamma (unifPMF S) r hr (σ j) := by
  have hcond : ∀ α : Fin r → Bool,
      prefixCondZeroProb (unifPMF (permSet σ S)) r hr j α =
        prefixCondZeroProb (unifPMF S) r hr (σ j) α := by
    intro α
    unfold prefixCondZeroProb
    rw [prefixCoordFalse_permSet_of_fix σ hfix hr S j α,
      prefixMarg_permSet_of_fix σ hfix (le_refl r) hr S α]
  unfold greedyPhi
  simp_rw [prefixMarg_permSet_of_fix σ hfix (le_refl r) hr S, hcond]

private lemma greedy_swap_aux (ψ : ℝ → ℝ) (w0 w4 gamma m : ℝ) {n : ℕ} :
    ∀ (d r : ℕ) (_hdr : r + d = n) (S : Finset (Fin n → Bool)),
      S.Nonempty →
      (∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S) →
      (∀ i : Fin n, m < coordZeroProb (unifPMF S) i) →
      (∀ i : Fin n, i.1 < r →
        (1 + gamma) * coordCondEnt (unifPMF S) i ≤ coordL ψ w0 w4 (unifPMF S) i) →
      ∃ (r' : ℕ) (hr' : r' ≤ n) (S' : Finset (Fin n → Bool)),
        S'.card = S.card ∧
        S'.Nonempty ∧
        (∀ x ∈ S', ∀ y ∈ S', vecOr x y ∈ S') ∧
        (∀ i : Fin n, m < coordZeroProb (unifPMF S') i) ∧
        (∀ i : Fin n, i.1 < r' →
          (1 + gamma) * coordCondEnt (unifPMF S') i ≤ coordL ψ w0 w4 (unifPMF S') i) ∧
        (∀ j : Fin n, r' ≤ j.1 →
          greedyPhi ψ w0 w4 gamma (unifPMF S') r' hr' j < 0) := by
  intro d
  induction d with
  | zero =>
    intro r hdr S hSne hSuc hzero hpref
    have hrn : r = n := by omega
    subst hrn
    refine ⟨r, le_refl r, S, rfl, hSne, hSuc, hzero, hpref, ?_⟩
    intro j hj
    exact absurd hj (not_le_of_gt j.2)
  | succ d ih =>
    intro r hdr S hSne hSuc hzero hpref
    have hr_lt : r < n := by omega
    by_cases hex :
        ∃ j : Fin n, r ≤ j.1 ∧ 0 ≤ greedyPhi ψ w0 w4 gamma (unifPMF S) r hr_lt.le j
    · rcases hex with ⟨j, hjr, hphi_j⟩
      set σ : Equiv.Perm (Fin n) := Equiv.swap ⟨r, hr_lt⟩ j
      have hfix : ∀ t : Fin n, t.1 < r → σ t = t := by
        intro t ht
        have h1 : t ≠ ⟨r, hr_lt⟩ := fun h => by rw [h] at ht; exact lt_irrefl r ht
        have h2 : t ≠ j := fun h => by rw [h] at ht; exact not_lt_of_ge hjr ht
        exact Equiv.swap_apply_of_ne_of_ne h1 h2
      set S₁ := permSet σ S
      have hpref₁ : ∀ i : Fin n, i.1 < r + 1 →
          (1 + gamma) * coordCondEnt (unifPMF S₁) i ≤ coordL ψ w0 w4 (unifPMF S₁) i := by
        intro i hi
        by_cases hir : i.1 < r
        · rw [coordCondEnt_permSet_of_fix σ hfix S hir,
            coordL_permSet_of_fix ψ w0 w4 σ hfix S hir]
          exact hpref i hir
        · have hieq : i = ⟨r, hr_lt⟩ := Fin.ext (by dsimp only; omega)
          rw [hieq]
          have hdiag := greedyPhi_diag ψ w0 w4 gamma (unifPMF S₁) hr_lt
          have hswap_phi :
              greedyPhi ψ w0 w4 gamma (unifPMF S₁) r hr_lt.le ⟨r, hr_lt⟩ =
                greedyPhi ψ w0 w4 gamma (unifPMF S) r hr_lt.le j := by
            rw [greedyPhi_permSet_of_fix ψ w0 w4 gamma σ hfix hr_lt.le S ⟨r, hr_lt⟩]
            simp [σ]
          linarith
      have hres := ih (r + 1) (by omega) S₁ (permSet_nonempty σ hSne)
        (permSet_unionClosed σ hSuc)
        (fun i => by rw [coordZeroProb_permSet]; exact hzero (σ i))
        hpref₁
      rcases hres with ⟨r', hr', S', hcard', hSne', hSuc', hzero', hpref', htail'⟩
      refine ⟨r', hr', S', ?_, hSne', hSuc', hzero', hpref', htail'⟩
      rw [hcard', permSet_card]
    · push Not at hex
      exact ⟨r, hr_lt.le, S, rfl, hSne, hSuc, hzero, hpref, hex⟩

/-- **Step 1（贪心坐标排序）**：存在坐标重排后的按位或封闭集族 `S'` 与分割点 `r ≤ n`，
    使前段 `i < r` 均满足 `L_i ≥ (1 + γ) H_i`，而后段 `j ≥ r` 均满足 `Φ'_γ(p', r, j) < 0`。 -/
theorem greedy_swap_ordering (ψ : ℝ → ℝ) (w0 w4 gamma m : ℝ) {n : ℕ}
    (S : Finset (Fin n → Bool))
    (hSne : S.Nonempty)
    (hSuc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S)
    (hzero : ∀ i : Fin n, m < coordZeroProb (unifPMF S) i) :
    ∃ (r : ℕ) (hr : r ≤ n) (S' : Finset (Fin n → Bool)),
      S'.card = S.card ∧
      S'.Nonempty ∧
      (∀ x ∈ S', ∀ y ∈ S', vecOr x y ∈ S') ∧
      (∀ i : Fin n, m < coordZeroProb (unifPMF S') i) ∧
      (∀ i : Fin n, i.1 < r →
        (1 + gamma) * coordCondEnt (unifPMF S') i ≤ coordL ψ w0 w4 (unifPMF S') i) ∧
      (∀ j : Fin n, r ≤ j.1 →
        greedyPhi ψ w0 w4 gamma (unifPMF S') r hr j < 0) :=
  greedy_swap_aux ψ w0 w4 gamma m n 0 (zero_add n) S hSne hSuc hzero
    (fun _ hi => absurd hi (Nat.not_lt_zero _))

/-! ## 4. Step 2 与 Step 3：二阶矩严格正下界与四行有限和鞅不等式 -/

/-- **Step 2**：在后段 `Φ'_γ < 0` 条件下，由 `[INEQ A]` 立即推出 `E[S(S - s_*)] > 0` -/
theorem second_moment_pos_of_ineqA {ι : Type*} [Fintype ι]
    (ψ : ℝ → ℝ) (m w0 w4 s_star mu gamma : ℝ)
    (hm : 0 < m) (hmu : 0 < mu) (hgamma : 0 < gamma)
    (hIneqA : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      2 * m * (w0 * binEnt (u * v) + w4 * (ψ u * ψ v)) + mu * u * v * (u + v - 2 * s_star) ≥
        (1 + gamma) * (u * binEnt v + v * binEnt u))
    (q S : ι → ℝ) (hq : ∀ α, 0 ≤ q α) (hS : ∀ α, S α ∈ Set.Icc (0 : ℝ) 1)
    (hmean : m < ∑ α : ι, q α * S α)
    (hphi :
      w0 * (∑ α₁ : ι, ∑ α₂ : ι, (q α₁ * q α₂) * binEnt (S α₁ * S α₂)) +
        w4 * (∑ α : ι, q α * ψ (S α)) ^ 2 -
        (1 + gamma) * (∑ α : ι, q α * binEnt (S α)) < 0) :
    0 < ∑ α : ι, q α * (S α * (S α - s_star)) := by
  set E_S : ℝ := ∑ α : ι, q α * S α
  set E_H : ℝ := ∑ α : ι, q α * binEnt (S α)
  have hES_pos : 0 < E_S := lt_trans hm hmean
  have hEH_nonneg : 0 ≤ E_H :=
    Finset.sum_nonneg fun α _ => mul_nonneg (hq α) (binEnt_nonneg (hS α).1 (hS α).2)
  have hint :
      ∑ α₁ : ι, ∑ α₂ : ι,
        (q α₁ * q α₂) * ((1 + gamma) * (S α₁ * binEnt (S α₂) + S α₂ * binEnt (S α₁))) ≤
      ∑ α₁ : ι, ∑ α₂ : ι,
        (q α₁ * q α₂) * (2 * m * (w0 * binEnt (S α₁ * S α₂) + w4 * (ψ (S α₁) * ψ (S α₂))) +
          mu * S α₁ * S α₂ * (S α₁ + S α₂ - 2 * s_star)) :=
    Finset.sum_le_sum fun α₁ _ => Finset.sum_le_sum fun α₂ _ =>
      mul_le_mul_of_nonneg_left (hIneqA (S α₁) (hS α₁) (S α₂) (hS α₂))
        (mul_nonneg (hq α₁) (hq α₂))
  have hlhs :
      ∑ α₁ : ι, ∑ α₂ : ι,
        (q α₁ * q α₂) * ((1 + gamma) * (S α₁ * binEnt (S α₂) + S α₂ * binEnt (S α₁))) =
      2 * (1 + gamma) * E_S * E_H := by
    have hterm : ∀ α₁ α₂ : ι,
        (q α₁ * q α₂) * ((1 + gamma) * (S α₁ * binEnt (S α₂) + S α₂ * binEnt (S α₁))) =
        (1 + gamma) * ((q α₁ * S α₁) * (q α₂ * binEnt (S α₂)) +
          (q α₁ * binEnt (S α₁)) * (q α₂ * S α₂)) := fun _ _ => by ring
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    change (1 + gamma) * (E_S * E_H + E_H * E_S) = 2 * (1 + gamma) * E_S * E_H
    ring
  have hrhs :
      ∑ α₁ : ι, ∑ α₂ : ι,
        (q α₁ * q α₂) * (2 * m * (w0 * binEnt (S α₁ * S α₂) + w4 * (ψ (S α₁) * ψ (S α₂))) +
          mu * S α₁ * S α₂ * (S α₁ + S α₂ - 2 * s_star)) =
      2 * m * (w0 * (∑ α₁ : ι, ∑ α₂ : ι, (q α₁ * q α₂) * binEnt (S α₁ * S α₂)) +
          w4 * (∑ α : ι, q α * ψ (S α)) ^ 2) +
        2 * mu * E_S * (∑ α : ι, q α * (S α * (S α - s_star))) := by
    have hterm : ∀ α₁ α₂ : ι,
        (q α₁ * q α₂) * (2 * m * (w0 * binEnt (S α₁ * S α₂) + w4 * (ψ (S α₁) * ψ (S α₂))) +
          mu * S α₁ * S α₂ * (S α₁ + S α₂ - 2 * s_star)) =
        (2 * m * (w0 * ((q α₁ * q α₂) * binEnt (S α₁ * S α₂)) +
          w4 * ((q α₁ * ψ (S α₁)) * (q α₂ * ψ (S α₂))))) +
        (mu * ((q α₁ * (S α₁ * (S α₁ - s_star))) * (q α₂ * S α₂) +
          (q α₁ * S α₁) * (q α₂ * (S α₂ * (S α₂ - s_star))))) := fun _ _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, sq]
    change 2 * m * (w0 * (∑ α₁, ∑ α₂, q α₁ * q α₂ * binEnt (S α₁ * S α₂)) +
        w4 * ((∑ α, q α * ψ (S α)) * (∑ α, q α * ψ (S α)))) +
      mu * ((∑ α, q α * (S α * (S α - s_star))) * E_S +
        E_S * (∑ α, q α * (S α * (S α - s_star)))) = _
    ring
  rw [hlhs, hrhs] at hint
  have hphi_lt :
      2 * m * (w0 * (∑ α₁ : ι, ∑ α₂ : ι, (q α₁ * q α₂) * binEnt (S α₁ * S α₂)) +
          w4 * (∑ α : ι, q α * ψ (S α)) ^ 2) <
      2 * m * ((1 + gamma) * E_H) := by
    nlinarith
  have hprod_pos : 0 < 2 * mu * E_S * (∑ α : ι, q α * (S α * (S α - s_star))) := by
    have hdiff : 0 ≤ 2 * (1 + gamma) * (E_S - m) * E_H := by
      have h1 : 0 ≤ 2 * (1 + gamma) * (E_S - m) := by nlinarith
      exact mul_nonneg h1 hEH_nonneg
    linarith
  have hcoeff_pos : 0 < 2 * mu * E_S := by positivity
  exact pos_of_mul_pos_right hprod_pos hcoeff_pos.le

/-- **Step 3（四行精确有限和鞅下界）**：对任意非负权重 `P`、值域 `[0, 1]` 的 `s` 及实函数 `x, H`，
    `2 (E_S E[s H] - E_H E[s x]) ≥ - ∑_{v, w} P(v) P(w) |x(v) H(w) - x(w) H(v)|`。 -/
theorem martingale_abs_diff_bound {ι : Type*} [Fintype ι] (P x H s : ι → ℝ)
    (hP : ∀ v, 0 ≤ P v) (hs : ∀ v, s v ∈ Set.Icc (0 : ℝ) 1) :
    -(∑ v : ι, ∑ w : ι, (P v * P w) * |x v * H w - x w * H v|) ≤
      2 * ((∑ v : ι, P v * x v) * (∑ v : ι, P v * s v * H v) -
           (∑ v : ι, P v * H v) * (∑ v : ι, P v * s v * x v)) := by
  set E_S : ℝ := ∑ v : ι, P v * x v
  set E_H : ℝ := ∑ v : ι, P v * H v
  -- (1) 将右侧写成 ∑_v P(v) s(v) (E_S H(v) - E_H x(v))
  have h1 :
      2 * (E_S * (∑ v : ι, P v * s v * H v) - E_H * (∑ v : ι, P v * s v * x v)) =
        2 * ∑ v : ι, P v * (s v * (E_S * H v - E_H * x v)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun v _ => by ring
  -- (2) 利用 s(v) ∈ [0, 1] 放缩为 min(0, E_S H(v) - E_H x(v))
  have h2 :
      2 * ∑ v : ι, P v * min 0 (E_S * H v - E_H * x v) ≤
        2 * ∑ v : ι, P v * (s v * (E_S * H v - E_H * x v)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by norm_num)
    refine mul_le_mul_of_nonneg_left ?_ (hP v)
    rcases le_total 0 (E_S * H v - E_H * x v) with hd | hd
    · rw [min_eq_left hd]
      exact mul_nonneg (hs v).1 hd
    · rw [min_eq_right hd]
      nlinarith [(hs v).2]
  -- (3) 利用 min(0, ∑_w P(w) d(w)) ≥ ∑_w P(w) min(0, d(w))
  have h3 :
      2 * ∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x w * H v - x v * H w) ≤
        2 * ∑ v : ι, P v * min 0 (E_S * H v - E_H * x v) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by norm_num)
    have hdiff : E_S * H v - E_H * x v = ∑ w : ι, P w * (x w * H v - x v * H w) := by
      simp only [E_S, E_H, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => by ring
    rw [hdiff]
    have hmin_le :
        ∑ w : ι, P w * min 0 (x w * H v - x v * H w) ≤
          min 0 (∑ w : ι, P w * (x w * H v - x v * H w)) := by
      refine le_min ?_ ?_
      · calc
          ∑ w : ι, P w * min 0 (x w * H v - x v * H w)
              ≤ ∑ w : ι, P w * 0 :=
                Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hP w)
          _ = 0 := by simp
      · exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (min_le_right _ _) (hP w)
    have hmul := mul_le_mul_of_nonneg_left hmin_le (hP v)
    rw [Finset.mul_sum] at hmul
    simpa only [mul_assoc] using hmul
  -- (4) 对称化并使用 min(0, D) + min(0, -D) = -|D|
  have h4 :
      2 * ∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x w * H v - x v * H w) =
        -(∑ v : ι, ∑ w : ι, (P v * P w) * |x v * H w - x w * H v|) := by
    have hswap :
        ∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x w * H v - x v * H w) =
          ∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x v * H w - x w * H v) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
    have htwo :
        2 * ∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x w * H v - x v * H w) =
          (∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x v * H w - x w * H v)) +
            (∑ v : ι, ∑ w : ι, (P v * P w) * min 0 (x w * H v - x v * H w)) := by
      linarith
    rw [htwo, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hmin_abs : ∀ d : ℝ, min 0 d + min 0 (-d) = -|d| := by
      intro d
      rcases le_total 0 d with hd | hd
      · rw [min_eq_left hd, min_eq_right (by linarith), abs_of_nonneg hd]
        ring
      · rw [min_eq_right hd, min_eq_left (by linarith), abs_of_nonpos hd]
        ring
    have hneg : x w * H v - x v * H w = -(x v * H w - x w * H v) := by ring
    rw [hneg]
    calc
      P v * P w * min 0 (x v * H w - x w * H v) +
          P v * P w * min 0 (-(x v * H w - x w * H v))
        = P v * P w * (min 0 (x v * H w - x w * H v) +
            min 0 (-(x v * H w - x w * H v))) := by ring
      _ = P v * P w * (-|x v * H w - x w * H v|) := by rw [hmin_abs]
      _ = -(P v * P w * |x v * H w - x w * H v|) := by ring
  linarith

/-! ## 5. `A`-冻结并闭纤维分解（Step 5 核心工具） -/

/-- 将长度为 `r` 的前缀 `α` 与长度为 `s` 的后缀 `y` 拼接为长度 `n = r + s` 的二元向量 -/
def appendVec {r s n : ℕ} (hrs : r + s = n) (α : Fin r → Bool) (y : Fin s → Bool) :
    Fin n → Bool :=
  fun i =>
    if h : i.1 < r then α ⟨i.1, h⟩
    else y ⟨i.1 - r, by omega⟩

/-- 提取长度 `n = r + s` 的二元向量的后 `s` 位 -/
def suffixVec {r s n : ℕ} (hrs : r + s = n) (x : Fin n → Bool) : Fin s → Bool :=
  fun k => x ⟨r + k.1, by omega⟩

lemma prefixVec_appendVec {r s n : ℕ} (hrs : r + s = n) (α : Fin r → Bool) (y : Fin s → Bool) :
    prefixVec (by omega : r ≤ n) (appendVec hrs α y) = α := by
  funext j
  simp [prefixVec, appendVec, j.2]

lemma suffixVec_appendVec {r s n : ℕ} (hrs : r + s = n) (α : Fin r → Bool) (y : Fin s → Bool) :
    suffixVec hrs (appendVec hrs α y) = y := by
  funext k
  have hnot : ¬ (r + k.1 < r) := by omega
  simp [suffixVec, appendVec, hnot]

lemma appendVec_prefix_suffix {r s n : ℕ} (hrs : r + s = n) (x : Fin n → Bool) :
    appendVec hrs (prefixVec (by omega : r ≤ n) x) (suffixVec hrs x) = x := by
  funext i
  by_cases h : i.1 < r
  · simp [appendVec, prefixVec, h]
  · simp only [appendVec, suffixVec, h, ↓reduceDIte]
    congr 1
    exact Fin.ext (by dsimp only; omega)

lemma appendVec_injective {r s n : ℕ} (hrs : r + s = n) (α : Fin r → Bool) :
    Function.Injective (appendVec hrs α) := by
  intro y₁ y₂ h
  have := congrArg (suffixVec hrs) h
  simpa only [suffixVec_appendVec] using this

lemma appendVec_vecOr {r s n : ℕ} (hrs : r + s = n) (α : Fin r → Bool)
    (y₁ y₂ : Fin s → Bool) :
    vecOr (appendVec hrs α y₁) (appendVec hrs α y₂) = appendVec hrs α (vecOr y₁ y₂) := by
  funext i
  by_cases h : i.1 < r
  · simp [vecOr, appendVec, h]
  · simp [vecOr, appendVec, h]

/-- 冻结前 `r` 位为 `α` 后，集族 `S` 诱导出的后缀纤维集族 `T_α ⊆ (Fin s → Bool)` -/
def frozenFiber {r s n : ℕ} (hrs : r + s = n) (S : Finset (Fin n → Bool))
    (α : Fin r → Bool) : Finset (Fin s → Bool) :=
  Finset.univ.filter (fun y : Fin s → Bool => appendVec hrs α y ∈ S)

lemma frozenFiber_unionClosed {r s n : ℕ} (hrs : r + s = n) {S : Finset (Fin n → Bool)}
    (huc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S) (α : Fin r → Bool) :
    ∀ y₁ ∈ frozenFiber hrs S α, ∀ y₂ ∈ frozenFiber hrs S α,
      vecOr y₁ y₂ ∈ frozenFiber hrs S α := by
  intro y₁ hy₁ y₂ hy₂
  have h1 : appendVec hrs α y₁ ∈ S := (Finset.mem_filter.mp hy₁).2
  have h2 : appendVec hrs α y₂ ∈ S := (Finset.mem_filter.mp hy₂).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  rw [← appendVec_vecOr hrs α y₁ y₂]
  exact huc _ h1 _ h2

/-- 均匀分布 `unifPMF S` 的前缀边缘概率等于匹配元素数除以 `|S|` -/
lemma prefixMarg_unifPMF {n : ℕ} (S : Finset (Fin n → Bool))
    (k : ℕ) (hk : k ≤ n) (v : Fin k → Bool) :
    prefixMarg (unifPMF S) k hk v =
      ((S.filter (fun x => prefixVec hk x = v)).card : ℝ) * (S.card : ℝ)⁻¹ := by
  unfold prefixMarg
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v), unifPMF S x =
        ∑ x ∈ S.filter (fun x : Fin n → Bool => prefixVec hk x = v), unifPMF S x := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    · intro x hx hnx
      have hxv := (Finset.mem_filter.mp hx).2
      exact unifPMF_eq_zero_of_not_mem (fun hxS => hnx (Finset.mem_filter.mpr ⟨hxS, hxv⟩))
  rw [h1]
  calc
    ∑ x ∈ S.filter (fun x : Fin n → Bool => prefixVec hk x = v), unifPMF S x
        = ∑ _x ∈ S.filter (fun x : Fin n → Bool => prefixVec hk x = v), (S.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun x hx => by simp [unifPMF, (Finset.mem_filter.mp hx).1]
    _ = ((S.filter (fun x : Fin n → Bool => prefixVec hk x = v)).card : ℝ) * (S.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma coordZeroProb_unifPMF {n : ℕ} (S : Finset (Fin n → Bool)) (j : Fin n) :
    coordZeroProb (unifPMF S) j =
      ((S.filter (fun x => x j = false)).card : ℝ) * (S.card : ℝ)⁻¹ := by
  unfold coordZeroProb
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x j = false), unifPMF S x =
        ∑ x ∈ S.filter (fun x : Fin n → Bool => x j = false), unifPMF S x := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    · intro x hx hnx
      have hxj := (Finset.mem_filter.mp hx).2
      exact unifPMF_eq_zero_of_not_mem (fun hxS => hnx (Finset.mem_filter.mpr ⟨hxS, hxj⟩))
  rw [h1]
  calc
    ∑ x ∈ S.filter (fun x : Fin n → Bool => x j = false), unifPMF S x
        = ∑ _x ∈ S.filter (fun x : Fin n → Bool => x j = false), (S.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun x hx => by simp [unifPMF, (Finset.mem_filter.mp hx).1]
    _ = ((S.filter (fun x : Fin n → Bool => x j = false)).card : ℝ) * (S.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

lemma prefixCoordFalse_unifPMF {n : ℕ} (S : Finset (Fin n → Bool))
    (r : ℕ) (hr : r ≤ n) (j : Fin n) (α : Fin r → Bool) :
    prefixCoordFalse (unifPMF S) r hr j α =
      ((S.filter (fun x => prefixVec hr x = α ∧ x j = false)).card : ℝ) * (S.card : ℝ)⁻¹ := by
  unfold prefixCoordFalse
  have h1 :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false),
          unifPMF S x =
        ∑ x ∈ S.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false),
          unifPMF S x := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    · intro x hx hnx
      have hxp := (Finset.mem_filter.mp hx).2
      exact unifPMF_eq_zero_of_not_mem (fun hxS => hnx (Finset.mem_filter.mpr ⟨hxS, hxp⟩))
  rw [h1]
  calc
    ∑ x ∈ S.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false), unifPMF S x
        = ∑ _x ∈ S.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false),
            (S.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun x hx => by simp [unifPMF, (Finset.mem_filter.mp hx).1]
    _ = ((S.filter (fun x : Fin n → Bool => prefixVec hr x = α ∧ x j = false)).card : ℝ) *
          (S.card : ℝ)⁻¹ := by
          rw [Finset.sum_const, nsmul_eq_mul]

/-- `prefixMarg` 与冻结纤维 `frozenFiber` 基数的精确关系 -/
lemma prefixMarg_eq_frozenFiber_card {r s n : ℕ} (hrs : r + s = n)
    (S : Finset (Fin n → Bool)) (α : Fin r → Bool) :
    prefixMarg (unifPMF S) r (by omega) α =
      ((frozenFiber hrs S α).card : ℝ) * (S.card : ℝ)⁻¹ := by
  rw [prefixMarg_unifPMF]
  congr 1
  norm_cast
  symm
  refine Finset.card_nbij (appendVec hrs α) ?_ ?_ ?_
  · intro y hy
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, prefixVec_appendVec hrs α y⟩
  · intro y₁ _ y₂ _ h
    exact appendVec_injective hrs α h
  · intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxS, hxpref⟩
    refine ⟨suffixVec hrs x, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← hxpref, appendVec_prefix_suffix]
    · rw [← hxpref, appendVec_prefix_suffix]

/-- 冻结前缀 `α`（纤维非空）后，坐标 `r + k` 的冻结条件零概率等于纤维 `T_α` 的第 `k` 位零概率 -/
lemma prefixCondZeroProb_eq_frozenFiber {r s n : ℕ} (hrs : r + s = n)
    {S : Finset (Fin n → Bool)} (hS : S.Nonempty) (α : Fin r → Bool)
    (hT : (frozenFiber hrs S α).Nonempty) (k : Fin s) :
    prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩ α =
      coordZeroProb (unifPMF (frozenFiber hrs S α)) k := by
  unfold prefixCondZeroProb
  rw [prefixCoordFalse_unifPMF, prefixMarg_eq_frozenFiber_card hrs S α, coordZeroProb_unifPMF]
  have hcard_eq :
      (S.filter (fun x => prefixVec (by omega : r ≤ n) x = α ∧
          x ⟨r + k.1, by omega⟩ = false)).card =
        ((frozenFiber hrs S α).filter (fun y => y k = false)).card := by
    symm
    refine Finset.card_nbij (appendVec hrs α) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyT, hyk⟩
      have hnot : ¬ (r + k.1 < r) := by omega
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).2, prefixVec_appendVec hrs α y, ?_⟩
      simpa [appendVec, hnot] using hyk
    · intro y₁ _ y₂ _ h
      exact appendVec_injective hrs α h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxpref, hxk⟩
      refine ⟨suffixVec hrs x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, hxk⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [← hxpref, appendVec_prefix_suffix]
      · rw [← hxpref, appendVec_prefix_suffix]
  rw [hcard_eq]
  have hS_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hT_ne : ((frozenFiber hrs S α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  field_simp [hS_ne, hT_ne]

/-- 冻结前缀 `α` 后，后段坐标 `r + k` 的前缀分布与纤维 `T_α` 的前缀分布成比例 `q_α` -/
lemma prefixMarg_append_eq_frozenFiber {r s n : ℕ} (hrs : r + s = n)
    (S : Finset (Fin n → Bool)) (α : Fin r → Bool)
    (hT : (frozenFiber hrs S α).Nonempty) {m : ℕ} (hm : m ≤ s) (u : Fin m → Bool) :
    prefixMarg (unifPMF S) (r + m) (by omega) (appendVec rfl α u) =
      prefixMarg (unifPMF S) r (by omega) α *
        prefixMarg (unifPMF (frozenFiber hrs S α)) m hm u := by
  rw [prefixMarg_unifPMF, prefixMarg_eq_frozenFiber_card hrs S α, prefixMarg_unifPMF]
  have hcard_eq :
      (S.filter (fun x => prefixVec (by omega : r + m ≤ n) x = appendVec rfl α u)).card =
        ((frozenFiber hrs S α).filter (fun y => prefixVec hm y = u)).card := by
    symm
    refine Finset.card_nbij (appendVec hrs α) ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hyT, hyu⟩
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hyT).2, ?_⟩
      funext j
      by_cases hj : j.1 < r
      · simp [prefixVec, appendVec, hj]
      · simp only [prefixVec, appendVec, hj, ↓reduceDIte]
        have hj' := congrFun hyu ⟨j.1 - r, by omega⟩
        simpa [prefixVec] using hj'
    · intro y₁ _ y₂ _ h
      exact appendVec_injective hrs α h
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxpref⟩
      have hxα : prefixVec (by omega : r ≤ n) x = α := by
        funext j
        have := congrFun hxpref ⟨j.1, by omega⟩
        simpa [prefixVec, appendVec, j.2] using this
      refine ⟨suffixVec hrs x, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rwa [← hxα, appendVec_prefix_suffix]
        · funext l
          have hnot : ¬ (r + l.1 < r) := by omega
          have := congrFun hxpref ⟨r + l.1, by omega⟩
          simpa [prefixVec, suffixVec, appendVec, hnot] using this
      · rw [← hxα, appendVec_prefix_suffix]
  rw [hcard_eq]
  have hT_ne : ((frozenFiber hrs S α).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  field_simp [hT_ne]

lemma snoc_appendVec_eq {r m : ℕ} (α : Fin r → Bool) (u : Fin m → Bool) (b : Bool) :
    Fin.snoc (appendVec rfl α u) b =
      appendVec (Nat.add_assoc r m 1).symm α (Fin.snoc u b) := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · have hnot : ¬ (r + m < r) := by omega
    simp only [Fin.snoc_last, appendVec, Fin.val_last, hnot, ↓reduceDIte]
    have hidx : (⟨r + m - r, by omega⟩ : Fin (m + 1)) = Fin.last m :=
      Fin.ext (by simp [Fin.val_last])
    rw [hidx, Fin.snoc_last]
  · intro i
    by_cases hi : i.1 < r
    · simp [Fin.snoc_castSucc, appendVec, hi]
    · simp only [Fin.snoc_castSucc, appendVec, Fin.val_castSucc, hi, ↓reduceDIte]
      have hidx : (⟨i.1 - r, by omega⟩ : Fin (m + 1)) = (⟨i.1 - r, by omega⟩ : Fin m).castSucc :=
        rfl
      rw [hidx, Fin.snoc_castSucc]

/-- 冻结前缀 `α`（纤维非空）后，单条纤维上的条件熵之和等于 `q_α * H_{T_α}(Y_k | Y_{<k})` -/
lemma fiber_condEnt_eq {r s n : ℕ} (hrs : r + s = n)
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (α : Fin r → Bool)
    (hT : (frozenFiber hrs S α).Nonempty) (k : Fin s) :
    ∑ v ∈ Finset.univ.filter (fun v : Fin (r + k.1) → Bool =>
        prefixVec (Nat.le_add_right r k.1) v = α),
      prefixMarg (unifPMF S) (r + k.1) (by omega) v *
        binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) =
    prefixMarg (unifPMF S) r (by omega) α *
      coordCondEnt (unifPMF (frozenFiber hrs S α)) k := by
  have hq_pos : 0 < prefixMarg (unifPMF S) r (by omega) α := by
    rw [prefixMarg_eq_frozenFiber_card hrs S α]
    exact mul_pos (Nat.cast_pos.mpr hT.card_pos) (inv_pos.mpr (Nat.cast_pos.mpr hS.card_pos))
  -- 用 u ↦ appendVec rfl α u 在过滤集与 Fin k.1 → Bool 之间建立双射
  symm
  unfold coordCondEnt
  rw [Finset.mul_sum]
  refine Finset.sum_nbij (appendVec rfl α) ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, prefixVec_appendVec rfl α u⟩
  · intro u₁ _ u₂ _ h
    exact appendVec_injective rfl α h
  · intro v hv
    have hvα : prefixVec (Nat.le_add_right r k.1) v = α := (Finset.mem_filter.mp hv).2
    exact ⟨suffixVec rfl v, Finset.mem_univ _, by rw [← hvα, appendVec_prefix_suffix]⟩
  · intro u _
    have hmarg :
        prefixMarg (unifPMF S) (r + k.1) (by omega) (appendVec rfl α u) =
          prefixMarg (unifPMF S) r (by omega) α *
            prefixMarg (unifPMF (frozenFiber hrs S α)) k.1 k.2.le u :=
      prefixMarg_append_eq_frozenFiber hrs S α hT k.2.le u
    have hmarg_succ :
        prefixMarg (unifPMF S) (r + k.1 + 1) (by omega) (Fin.snoc (appendVec rfl α u) false) =
          prefixMarg (unifPMF S) r (by omega) α *
            prefixMarg (unifPMF (frozenFiber hrs S α)) (k.1 + 1) k.2 (Fin.snoc u false) := by
      have h1 := prefixMarg_append_eq_frozenFiber hrs S α hT k.2 (Fin.snoc u false)
      have heq_vec : Fin.snoc (appendVec rfl α u) false =
          appendVec (Nat.add_assoc r k.1 1).symm α (Fin.snoc u false) :=
        snoc_appendVec_eq α u false
      have hcast :
          prefixMarg (unifPMF S) (r + k.1 + 1) (by omega) (Fin.snoc (appendVec rfl α u) false) =
            prefixMarg (unifPMF S) (r + (k.1 + 1)) (by omega)
              (appendVec rfl α (Fin.snoc u false)) := by
        rw [heq_vec]
        rfl
      rw [hcast, h1]
    have hcond :
        condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ (appendVec rfl α u) =
          condZeroProb (unifPMF (frozenFiber hrs S α)) k u := by
      unfold condZeroProb
      rw [hmarg_succ, hmarg, mul_div_mul_left _ _ hq_pos.ne']
    rw [hmarg, hcond, mul_assoc]

/-- 当冻结纤维 `T_α` 为空时，后段所有前缀落在 `α` 下的 `prefixMarg` 恒为 0 -/
lemma prefixMarg_eq_zero_of_frozenFiber_empty {r s n : ℕ} (hrs : r + s = n)
    (S : Finset (Fin n → Bool)) (α : Fin r → Bool)
    (hT : frozenFiber hrs S α = ∅) (k : Fin s)
    (v : Fin (r + k.1) → Bool) (hv : prefixVec (Nat.le_add_right r k.1) v = α) :
    prefixMarg (unifPMF S) (r + k.1) (by omega) v = 0 := by
  have hq0 : prefixMarg (unifPMF S) r (by omega) α = 0 := by
    rw [prefixMarg_eq_frozenFiber_card hrs S α, hT]
    simp
  have hle : prefixMarg (unifPMF S) (r + k.1) (by omega) v ≤
      prefixMarg (unifPMF S) r (by omega) α := by
    unfold prefixMarg
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => unifPMF_nonneg S x)
    intro x hx
    have hxv : prefixVec (by omega : r + k.1 ≤ n) x = v := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    rw [← hv, ← hxv, prefixVec_comp]
  exact le_antisymm (hq0 ▸ hle) (prefixMarg_nonneg (unifPMF_nonneg S) _ _ _)

/-- **Step 5 核心纤维求和引理**：将后段所有坐标的冻结偏移项按 `α` 分组求和后整体 `≤ 0` -/
lemma sum_frozen_fiber_offset_le_zero {r s n : ℕ} (hrs : r + s = n)
    (S : Finset (Fin n → Bool)) (hS : S.Nonempty)
    (huc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S)
    (f ψ : ℝ → ℝ) (α0 β0 m0 : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x))
    (hα0 : 0 ≤ α0) (hβ0 : 0 ≤ β0) (hαβ0 : α0 + β0 = 1) (hm0 : 0 < m0)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f x * f y) ≥ ψ x * ψ y)
    (hM0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          2 * m0 * (α0 * binEnt (x * y) + β0 * (ψ x * ψ y)) ≥ x * binEnt y + y * binEnt x) :
    ∑ k : Fin s, ∑ v : Fin (r + k.1) → Bool,
      prefixMarg (unifPMF S) (r + k.1) (by omega) v *
        (prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩
          (prefixVec (Nat.le_add_right r k.1) v) - m0) *
        binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) ≤ 0 := by
  -- 对每个 k，将 v 按粗前缀 α = prefixVec v 分组，再交换 k 与 α 的求和顺序
  have hgroup :
      ∑ k : Fin s, ∑ v : Fin (r + k.1) → Bool,
        prefixMarg (unifPMF S) (r + k.1) (by omega) v *
          (prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩
            (prefixVec (Nat.le_add_right r k.1) v) - m0) *
          binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) =
      ∑ α : Fin r → Bool, ∑ k : Fin s,
        (prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩ α - m0) *
          ∑ v ∈ Finset.univ.filter (fun v : Fin (r + k.1) → Bool =>
              prefixVec (Nat.le_add_right r k.1) v = α),
            prefixMarg (unifPMF S) (r + k.1) (by omega) v *
              binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := prefixVec (Nat.le_add_right r k.1))
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvα : prefixVec (Nat.le_add_right r k.1) v = α := (Finset.mem_filter.mp hv).2
    rw [hvα]
    ring
  rw [hgroup]
  refine Finset.sum_nonpos fun α _ => ?_
  by_cases hT : (frozenFiber hrs S α).Nonempty
  · have hrewrite :
        ∑ k : Fin s,
          (prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩ α - m0) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (r + k.1) → Bool =>
                prefixVec (Nat.le_add_right r k.1) v = α),
              prefixMarg (unifPMF S) (r + k.1) (by omega) v *
                binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) =
        prefixMarg (unifPMF S) r (by omega) α *
          ∑ k : Fin s,
            (coordZeroProb (unifPMF (frozenFiber hrs S α)) k - m0) *
              coordCondEnt (unifPMF (frozenFiber hrs S α)) k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [fiber_condEnt_eq hrs S hS α hT k, prefixCondZeroProb_eq_frozenFiber hrs hS α hT k]
      ring
    rw [hrewrite]
    exact mul_nonpos_of_nonneg_of_nonpos
      (prefixMarg_nonneg (unifPMF_nonneg S) _ _ _)
      (weighted_unionClosed_fiber_le (frozenFiber hrs S α) hT (frozenFiber_unionClosed hrs huc α)
        f ψ α0 β0 m0 hf hα0 hβ0 hαβ0 hm0 hK hM0)
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    have hzero :
        ∑ k : Fin s,
          (prefixCondZeroProb (unifPMF S) r (by omega) ⟨r + k.1, by omega⟩ α - m0) *
            ∑ v ∈ Finset.univ.filter (fun v : Fin (r + k.1) → Bool =>
                prefixVec (Nat.le_add_right r k.1) v = α),
              prefixMarg (unifPMF S) (r + k.1) (by omega) v *
                binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have hinner :
          ∑ v ∈ Finset.univ.filter (fun v : Fin (r + k.1) → Bool =>
              prefixVec (Nat.le_add_right r k.1) v = α),
            prefixMarg (unifPMF S) (r + k.1) (by omega) v *
              binEnt (condZeroProb (unifPMF S) ⟨r + k.1, by omega⟩ v) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [prefixMarg_eq_zero_of_frozenFiber_empty hrs S α hT k v (Finset.mem_filter.mp hv).2,
          zero_mul]
      rw [hinner, mul_zero]
    linarith

/-! ## 6. 主归约定理 `entropy_reduction_greedy_fiber`（Milestone 2 核心入口） -/

/-- 将 `Fin n` 上的求和拆分为前段 `Fin r` 与后段 `Fin s`（`r + s = n`） -/
private lemma sum_fin_split {r s n : ℕ} (hrs : r + s = n) (g : Fin n → ℝ) :
    ∑ i : Fin n, g i =
      (∑ j : Fin r, g ⟨j.1, by omega⟩) + (∑ k : Fin s, g ⟨r + k.1, by omega⟩) := by
  subst hrs
  rw [Fin.sum_univ_add]
  rfl

/-- **Milestone 2 主归约定理（贪心排序 + `A`-冻结并闭纤维 + 鞅二阶矩归约）**：
    给定 Milestone 1 纤维条件（`hf`, `hK`, `hM0`）与两条二维逐点不等式（`hIneqA`, `hIneqB`），
    推出与 `IsUnionClosedLowerBound (1 - m)` 定义等价的并闭集通用频率下界。 -/
theorem entropy_reduction_greedy_fiber
    (f ψ : ℝ → ℝ) (α0 β0 m0 m w0 w4 s_star mu lam gamma : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x))
    (hα0 : 0 ≤ α0) (hβ0 : 0 ≤ β0) (hαβ0 : α0 + β0 = 1) (hm0 : 0 < m0)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f x * f y) ≥ ψ x * ψ y)
    (hM0 : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          2 * m0 * (α0 * binEnt (x * y) + β0 * (ψ x * ψ y)) ≥ x * binEnt y + y * binEnt x)
    (hm : 0 < m) (hw0 : 0 ≤ w0) (hw4 : 0 ≤ w4) (hw : w0 + w4 = 1)
    (hs_star : 0 ≤ s_star ∧ s_star ≤ 1)
    (hmu : 0 < mu) (hlam : 0 < lam) (hgamma : 0 < gamma)
    (hIneqA : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          2 * m * (w0 * binEnt (u * v) + w4 * (ψ u * ψ v)) + mu * u * v * (u + v - 2 * s_star) ≥
            (1 + gamma) * (u * binEnt v + v * binEnt u))
    (hIneqB : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
          2 * m * (w0 * binEnt (u * v) + w4 * (ψ u * ψ v)) ≥
            (1 + gamma - lam * (s_star - m0)) * (u * binEnt v + v * binEnt u) +
              lam * |u * binEnt v - v * binEnt u|) :
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : Fin n, (1 - m) * (F.card : ℝ) ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  have _ := hs_star
  intro n F huc hne
  rcases hne with ⟨A₀, hA₀F, hA₀ne⟩
  have hFne : F.Nonempty := ⟨A₀, hA₀F⟩
  -- 情形 1：|F| ≤ 1，取非空成员 A₀ 中任意元素，频率为 1 ≥ 1 - m
  by_cases hcard : F.card ≤ 1
  · rcases hA₀ne with ⟨x₀, hx₀⟩
    refine ⟨x₀, ?_⟩
    have hcard1 : F.card = 1 := le_antisymm hcard hFne.card_pos
    have hmem : A₀ ∈ F.filter (fun A => x₀ ∈ A) := Finset.mem_filter.mpr ⟨hA₀F, hx₀⟩
    have hfreq1 : (1 : ℕ) ≤ (F.filter (fun A => x₀ ∈ A)).card :=
      Finset.card_pos.mpr ⟨A₀, hmem⟩
    have hfreqR : (1 : ℝ) ≤ ((F.filter (fun A => x₀ ∈ A)).card : ℝ) := by exact_mod_cast hfreq1
    rw [hcard1]
    simp only [Nat.cast_one, mul_one]
    linarith
  -- 情形 2：|F| ≥ 2，反证法执行五步证明
  · push Not at hcard
    by_contra hcontra
    push Not at hcontra
    set S₀ := F.image toIndicator
    have hS₀ne : S₀.Nonempty := hFne.image toIndicator
    have hS₀card : S₀.card = F.card := card_image_toIndicator F
    have hS₀uc : ∀ x ∈ S₀, ∀ y ∈ S₀, vecOr x y ∈ S₀ := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨A, hAF, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨B, hBF, rfl⟩
      rw [← toIndicator_union]
      exact Finset.mem_image.mpr ⟨A ∪ B, huc A hAF B hBF, rfl⟩
    have hS₀zero : ∀ i : Fin n, m < coordZeroProb (unifPMF S₀) i := by
      intro i
      change m < ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), unifPMF S₀ x
      rw [sum_unifPMF_indicator_false hFne i]
      have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
      have hdiv : ((F.filter fun A => i ∈ A).card : ℝ) / (F.card : ℝ) < 1 - m :=
        (div_lt_iff₀ hFpos).mpr (hcontra i)
      linarith
    -- Step 1：贪心坐标排序得到 S' 与分割点 r ≤ n
    rcases greedy_swap_ordering ψ w0 w4 gamma m S₀ hS₀ne hS₀uc hS₀zero with
      ⟨r, hr, S', hS'card, hS'ne, hS'uc, hS'zero, hpref, htail⟩
    set p' := unifPMF S'
    have hp'_nonneg : ∀ x, 0 ≤ p' x := unifPMF_nonneg S'
    have hp'_sum : ∑ x : Fin n → Bool, p' x = 1 := sum_univ_unifPMF hS'ne
    set s := n - r
    have hrs : r + s = n := by omega
    -- Step 2–4：对每个后段坐标 k : Fin s 证得补偿后的局部盈余不等式
    have hstep4 : ∀ k : Fin s,
        (1 + gamma) * coordCondEnt p' ⟨r + k.1, by omega⟩ ≤
          coordL ψ w0 w4 p' ⟨r + k.1, by omega⟩ +
            lam * ∑ v : Fin (r + k.1) → Bool,
              prefixMarg p' (r + k.1) (by omega) v *
                (prefixCondZeroProb p' r hr ⟨r + k.1, by omega⟩
                  (prefixVec (Nat.le_add_right r k.1) v) - m0) *
                binEnt (condZeroProb p' ⟨r + k.1, by omega⟩ v) := by
      intro k
      set i : Fin n := ⟨r + k.1, by omega⟩
      have hri : r ≤ i.1 := Nat.le_add_right r k.1
      set qA : (Fin r → Bool) → ℝ := prefixMarg p' r hr
      set Sk : (Fin r → Bool) → ℝ := prefixCondZeroProb p' r hr i
      -- Step 2：E[Sk (Sk - s_*)] > 0
      have hES_eq : ∑ α : Fin r → Bool, qA α * Sk α = coordZeroProb p' i :=
        sum_prefixMarg_mul_prefixCondZeroProb hp'_nonneg r hr i
      have hES_gt : m < ∑ α : Fin r → Bool, qA α * Sk α := by
        rw [hES_eq]
        exact hS'zero i
      have hmom_pos : 0 < ∑ α : Fin r → Bool, qA α * (Sk α * (Sk α - s_star)) :=
        second_moment_pos_of_ineqA ψ m w0 w4 s_star mu gamma hm hmu hgamma hIneqA
          qA Sk (fun α => prefixMarg_nonneg hp'_nonneg r hr α)
          (fun α => prefixCondZeroProb_mem_Icc hp'_nonneg r hr i α)
          hES_gt (htail i hri)
      -- 塔式恒等式：将二阶矩改写到精细前缀 v : Fin (r + k.1) → Bool 上
      set P : (Fin i.1 → Bool) → ℝ := prefixMarg p' i.1 i.2.le
      set x : (Fin i.1 → Bool) → ℝ := condZeroProb p' i
      set sv : (Fin i.1 → Bool) → ℝ := fun v => Sk (prefixVec hri v)
      have hP_nonneg : ∀ v, 0 ≤ P v := fun v => prefixMarg_nonneg hp'_nonneg _ _ _
      have hx_mem : ∀ v, x v ∈ Set.Icc (0 : ℝ) 1 := fun v => condZeroProb_mem_Icc hp'_nonneg i v
      have hsv_mem : ∀ v, sv v ∈ Set.Icc (0 : ℝ) 1 :=
        fun v => prefixCondZeroProb_mem_Icc hp'_nonneg r hr i _
      set E_S : ℝ := ∑ v : Fin i.1 → Bool, P v * x v
      set E_H : ℝ := ∑ v : Fin i.1 → Bool, P v * binEnt (x v)
      have hES_v : E_S = coordZeroProb p' i := sum_prefixMarg_mul_condZeroProb hp'_nonneg i
      have hES_gt_m : m < E_S := by rw [hES_v]; exact hS'zero i
      have hES_pos : 0 < E_S := lt_trans hm hES_gt_m
      have hEH_nonneg : 0 ≤ E_H := coordCondEnt_nonneg hp'_nonneg i
      have hmart_sq :
          ∑ v : Fin i.1 → Bool, P v * sv v * x v = ∑ α : Fin r → Bool, qA α * (Sk α) ^ 2 := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := prefixVec hri) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun α _ => ?_
        have hpull :
            ∑ v ∈ Finset.univ.filter (fun v : Fin i.1 → Bool => prefixVec hri v = α),
                P v * sv v * x v =
              Sk α * ∑ v ∈ Finset.univ.filter (fun v : Fin i.1 → Bool => prefixVec hri v = α),
                P v * x v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hvα : prefixVec hri v = α := (Finset.mem_filter.mp hv).2
          simp only [sv, hvα]
          ring
        rw [hpull, sum_fiber_prefixMarg_mul_condZeroProb hp'_nonneg hri α]
        change Sk α * (qA α * Sk α) = qA α * (Sk α) ^ 2
        ring
      have hmom_v : 0 < (∑ v : Fin i.1 → Bool, P v * sv v * x v) - s_star * E_S := by
        have hrew :
            (∑ v : Fin i.1 → Bool, P v * sv v * x v) - s_star * E_S =
              ∑ α : Fin r → Bool, qA α * (Sk α * (Sk α - s_star)) := by
          rw [hmart_sq, hES_v, ← hES_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ => by ring
        rw [hrew]
        exact hmom_pos
      -- Step 3：鞅绝对差下界
      have hmart := martingale_abs_diff_bound P x (fun v => binEnt (x v)) sv hP_nonneg hsv_mem
      -- Step 4：对 [INEQ B] 关于 P ⊗ P 积分
      have hintB :
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * ((1 + gamma - lam * (s_star - m0)) *
              (x v₁ * binEnt (x v₂) + x v₂ * binEnt (x v₁)) +
              lam * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)|) ≤
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * (2 * m * (w0 * binEnt (x v₁ * x v₂) + w4 * (ψ (x v₁) * ψ (x v₂)))) :=
        Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ =>
          mul_le_mul_of_nonneg_left (hIneqB (x v₁) (hx_mem v₁) (x v₂) (hx_mem v₂))
            (mul_nonneg (hP_nonneg v₁) (hP_nonneg v₂))
      have hB_lhs :
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * ((1 + gamma - lam * (s_star - m0)) *
              (x v₁ * binEnt (x v₂) + x v₂ * binEnt (x v₁)) +
              lam * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)|) =
          2 * (1 + gamma - lam * (s_star - m0)) * E_S * E_H +
            lam * ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
              (P v₁ * P v₂) * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)| := by
        have hterm : ∀ v₁ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * ((1 + gamma - lam * (s_star - m0)) *
              (x v₁ * binEnt (x v₂) + x v₂ * binEnt (x v₁)) +
              lam * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)|) =
            (1 + gamma - lam * (s_star - m0)) *
              ((P v₁ * x v₁) * (P v₂ * binEnt (x v₂)) +
                (P v₁ * binEnt (x v₁)) * (P v₂ * x v₂)) +
            lam * ((P v₁ * P v₂) * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)|) :=
          fun _ _ => by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul]
        change (1 + gamma - lam * (s_star - m0)) * (E_S * E_H + E_H * E_S) +
            lam * ∑ v₁, ∑ v₂, P v₁ * P v₂ * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)| = _
        ring
      have hB_rhs :
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * (2 * m * (w0 * binEnt (x v₁ * x v₂) + w4 * (ψ (x v₁) * ψ (x v₂)))) =
          2 * m * coordL ψ w0 w4 p' i := by
        have hterm : ∀ v₁ v₂ : Fin i.1 → Bool,
            (P v₁ * P v₂) * (2 * m * (w0 * binEnt (x v₁ * x v₂) + w4 * (ψ (x v₁) * ψ (x v₂)))) =
            2 * m * (w0 * ((P v₁ * P v₂) * binEnt (x v₁ * x v₂)) +
              w4 * ((P v₁ * ψ (x v₁)) * (P v₂ * ψ (x v₂)))) := fun _ _ => by ring
        unfold coordL
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.sum_mul, sq]
        rfl
      rw [hB_lhs, hB_rhs] at hintB
      -- 合并 Step 2 + Step 3 + [INEQ B]
      have hoffset_eq :
          ∑ v : Fin i.1 → Bool, P v * (sv v - m0) * binEnt (x v) =
            (∑ v : Fin i.1 → Bool, P v * sv v * binEnt (x v)) - m0 * E_H := by
        have hterm : ∀ v : Fin i.1 → Bool,
            P v * (sv v - m0) * binEnt (x v) =
              P v * sv v * binEnt (x v) - m0 * (P v * binEnt (x v)) := fun _ => by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rfl
      have hL_nonneg : 0 ≤ coordL ψ w0 w4 p' i := coordL_nonneg ψ hw0 hw4 hp'_nonneg i
      have h2ES_ge : 2 * m * coordL ψ w0 w4 p' i ≤ 2 * E_S * coordL ψ w0 w4 p' i := by nlinarith
      have hdrop : 0 ≤ 2 * lam * E_H * ((∑ v : Fin i.1 → Bool, P v * sv v * x v) - s_star * E_S) :=
        mul_nonneg (mul_nonneg (by linarith) hEH_nonneg) hmom_v.le
      have hcomb :
          2 * E_S * ((1 + gamma) * E_H) ≤
            2 * E_S * (coordL ψ w0 w4 p' i +
              lam * ∑ v : Fin i.1 → Bool, P v * (sv v - m0) * binEnt (x v)) := by
        have hmart_lam :
            -(lam * ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
                (P v₁ * P v₂) * |x v₁ * binEnt (x v₂) - x v₂ * binEnt (x v₁)|) ≤
            2 * lam * (E_S * (∑ v : Fin i.1 → Bool, P v * sv v * binEnt (x v)) -
                E_H * (∑ v : Fin i.1 → Bool, P v * sv v * x v)) := by
          have := mul_le_mul_of_nonneg_left hmart hlam.le
          linarith
        rw [hoffset_eq]
        linarith
      exact le_of_mul_le_mul_left hcomb (by positivity)
    -- Step 5：汇总前段与后段，结合 A-冻结并闭纤维引理推出 (1 + γ) log |F| ≤ log |F| 矛盾
    have htotal :
        (1 + gamma) * ∑ i : Fin n, coordCondEnt p' i ≤
          (∑ i : Fin n, coordL ψ w0 w4 p' i) +
            lam * ∑ k : Fin s, ∑ v : Fin (r + k.1) → Bool,
              prefixMarg p' (r + k.1) (by omega) v *
                (prefixCondZeroProb p' r hr ⟨r + k.1, by omega⟩
                  (prefixVec (Nat.le_add_right r k.1) v) - m0) *
                binEnt (condZeroProb p' ⟨r + k.1, by omega⟩ v) := by
      rw [sum_fin_split hrs (coordCondEnt p'), sum_fin_split hrs (coordL ψ w0 w4 p'), mul_add,
        Finset.mul_sum, Finset.mul_sum]
      have hfront :
          ∑ j : Fin r, (1 + gamma) * coordCondEnt p' ⟨j.1, by omega⟩ ≤
            ∑ j : Fin r, coordL ψ w0 w4 p' ⟨j.1, by omega⟩ :=
        Finset.sum_le_sum fun j _ => hpref ⟨j.1, by omega⟩ j.2
      have hback :
          ∑ k : Fin s, (1 + gamma) * coordCondEnt p' ⟨r + k.1, by omega⟩ ≤
            (∑ k : Fin s, coordL ψ w0 w4 p' ⟨r + k.1, by omega⟩) +
              lam * ∑ k : Fin s, ∑ v : Fin (r + k.1) → Bool,
                prefixMarg p' (r + k.1) (by omega) v *
                  (prefixCondZeroProb p' r hr ⟨r + k.1, by omega⟩
                    (prefixVec (Nat.le_add_right r k.1) v) - m0) *
                  binEnt (condZeroProb p' ⟨r + k.1, by omega⟩ v) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun k _ => hstep4 k
      linarith
    have hfiber_le :=
      sum_frozen_fiber_offset_le_zero hrs S' hS'ne hS'uc f ψ α0 β0 m0 hf hα0 hβ0 hαβ0 hm0 hK hM0
    have hL_le : ∑ i : Fin n, coordL ψ w0 w4 p' i ≤ Real.log (S'.card : ℝ) :=
      sum_coordL_le_log_card hS'ne hS'uc f ψ w0 w4 hf hw0 hw4 hw hK
    have hH_eq : ∑ i : Fin n, coordCondEnt p' i = Real.log (S'.card : ℝ) := by
      have h1 := shannonEnt_chain_rule p' hp'_nonneg hp'_sum
      rw [shannonEnt_univ_unifPMF hS'ne] at h1
      exact h1.symm
    have hlog_pos : 0 < Real.log (S'.card : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (S'.card : ℝ) := by
        rw [hS'card, hS₀card]
        exact_mod_cast hcard
      linarith
    have hlam_fiber : lam * ∑ k : Fin s, ∑ v : Fin (r + k.1) → Bool,
        prefixMarg p' (r + k.1) (by omega) v *
          (prefixCondZeroProb p' r hr ⟨r + k.1, by omega⟩
            (prefixVec (Nat.le_add_right r k.1) v) - m0) *
          binEnt (condZeroProb p' ⟨r + k.1, by omega⟩ v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hlam.le hfiber_le
    rw [hH_eq] at htotal
    nlinarith

end Proposal4_UnionClosed
