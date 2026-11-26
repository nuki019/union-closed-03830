import LeanResearch.DiscreteEntropy

/-!
# 有限条件独立同分布耦合与并闭集熵归约框架（Coupling & Entropy Reduction）

本文件以纯有限组合与概率构造（零测度论依赖、零 `sorry`、零 `native_decide`），
实现 Jingbo Liu 的顺序条件独立同分布耦合（conditionally i.i.d. coupling）框架与
Costa–Sadhu 多协议混合熵归约定理：

1. `FinCondIIDProtocol`：一般有限辅助变量空间上的条件 i.i.d. 协议，
   统一涵盖独立协议（`indepProtocol`）、Liu Example 5 共享硬币协议（`example5Protocol`）
   以及任意有限离散共享随机性协议。
2. `pathProb` / `coupledPMF` / `coupledPrefixMarg`：顺序耦合的有限概率质量函数，
   归纳证明边缘分布保真、按位或支撑集封闭性、前缀混合结构及逐坐标条件熵公式。
3. `coupledPrefixMarg_prod_ge_sq`：有限混合分布上的正相关性（Cauchy–Schwarz / Jensen）不等式。
4. 主归约定理：
   - `entropy_reduction_general_protocols`（最一般有限测度混合版本，支持任意 `k` 个协议与 `m(P) > m`）
   - `entropy_reduction_multi_example5_pmf`（多协议 Example 5 的一般 `m(P) > m` 测度版本）
   - `entropy_reduction_multi_example5`（多协议 Example 5 逐点 `(x, y)` 归约定理）
   - `entropy_reduction_example5`（两协议主归约定理：独立协议 + Liu Example 5）

注意：为避免模块依赖循环，本文件不导入 `LeanResearch.Proposals`，
所有主定理结论均直接以与 `IsUnionClosedLowerBound (1 - m)` 定义等价的展开形式给出。
-/

namespace Proposal4_UnionClosed

open scoped BigOperators

/-! ## 1. 有限条件独立同分布协议 `FinCondIIDProtocol` -/

/-- 有限辅助空间上的条件独立同分布单步耦合协议 -/
structure FinCondIIDProtocol where
  /-- 辅助随机变量的值域类型 -/
  Aux : Type
  /-- 有限类型实例 -/
  [fintypeAux : Fintype Aux]
  /-- 辅助变量的概率质量函数 -/
  auxPMF : Aux → ℝ
  /-- 概率非负 -/
  auxPMF_nonneg : ∀ u, 0 ≤ auxPMF u
  /-- 概率和为 1 -/
  auxPMF_sum : ∑ u : Aux, auxPMF u = 1
  /-- 给定辅助变量 `u` 与原始零概率 `x ∈ [0, 1]` 时，输出 `false`（即 0）的条件概率 -/
  zeroProb : Aux → ℝ → ℝ
  /-- 条件零概率落在 `[0, 1]` 内 -/
  zeroProb_mem : ∀ u, ∀ x ∈ Set.Icc (0 : ℝ) 1, zeroProb u x ∈ Set.Icc (0 : ℝ) 1
  /-- 对辅助变量取期望后还原原始零概率 `x` -/
  zeroProb_mean : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∑ u : Aux, auxPMF u * zeroProb u x = x

attribute [instance] FinCondIIDProtocol.fintypeAux

/-- 协议 `π` 在原始零概率 `(x, y)` 下产生的并集（按位或）零概率核 `E_u[q_u(x) q_u(y)]` -/
noncomputable def FinCondIIDProtocol.unionZeroKernel (π : FinCondIIDProtocol) (x y : ℝ) : ℝ :=
  ∑ u : π.Aux, π.auxPMF u * (π.zeroProb u x * π.zeroProb u y)

/-- 独立协议（Gilmer / Chase–Lovett / Sawin）：单点辅助空间，核为 `x * y` -/
noncomputable def indepProtocol : FinCondIIDProtocol where
  Aux := Unit
  auxPMF := fun _ => 1
  auxPMF_nonneg := fun _ => zero_le_one
  auxPMF_sum := by simp
  zeroProb := fun _ x => x
  zeroProb_mem := fun _ _ hx => hx
  zeroProb_mean := fun _ _ => by simp

lemma indepProtocol_kernel (x y : ℝ) :
    indepProtocol.unionZeroKernel x y = x * y := by
  unfold FinCondIIDProtocol.unionZeroKernel indepProtocol
  simp

/-- Liu Example 5 共享公平硬币协议：核为 `x * y + f x * f y` -/
noncomputable def example5Protocol (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x)) :
    FinCondIIDProtocol where
  Aux := Bool
  auxPMF := fun _ => (1 / 2 : ℝ)
  auxPMF_nonneg := fun _ => by norm_num
  auxPMF_sum := by
    rw [Fintype.sum_bool]
    norm_num
  zeroProb := fun u x => if u then x + f x else x - f x
  zeroProb_mem := fun u x hx => by
    have hfx := hf x hx
    have hfx1 : f x ≤ x := le_trans hfx.2 (min_le_left _ _)
    have hfx2 : f x ≤ 1 - x := le_trans hfx.2 (min_le_right _ _)
    cases u
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith [hx.1, hfx1], by linarith [hx.2, hfx.1]⟩
    · simp only [↓reduceIte]
      exact ⟨by linarith [hx.1, hfx.1], by linarith [hx.2, hfx2]⟩
  zeroProb_mean := fun x _ => by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true]
    ring

lemma example5Protocol_kernel (f : ℝ → ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x)) (x y : ℝ) :
    (example5Protocol f hf).unionZeroKernel x y = x * y + f x * f y := by
  unfold FinCondIIDProtocol.unionZeroKernel example5Protocol
  dsimp only
  rw [Fintype.sum_bool]
  simp only [↓reduceIte, Bool.false_eq_true]
  ring

/-- 参数化 Liu Example 5 函数 `f_ℓ(x) = ℓ x (1 - x)` 对任意 `ℓ ∈ [0, 1]` 均容许 -/
lemma example5_f_ell_admissible {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ ℓ * x * (1 - x) ∧ ℓ * x * (1 - x) ≤ min x (1 - x) := by
  intro x hx
  have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  have hℓx_nonneg : 0 ≤ ℓ * x := mul_nonneg hℓ0 hx.1
  have hℓx_le_x : ℓ * x ≤ x := by nlinarith [hx.1]
  have hℓx_le_one : ℓ * x ≤ 1 := le_trans hℓx_le_x hx.2
  refine ⟨mul_nonneg hℓx_nonneg h1x, le_min ?_ ?_⟩
  · calc
      ℓ * x * (1 - x) ≤ x * 1 := mul_le_mul hℓx_le_x (by linarith [hx.1]) h1x hx.1
      _ = x := mul_one x
  · calc
      ℓ * x * (1 - x) ≤ 1 * (1 - x) := mul_le_mul_of_nonneg_right hℓx_le_one h1x
      _ = 1 - x := one_mul _

/-- 参数化 Liu Example 5 的并集零概率核恒等式 -/
lemma example5_f_ell_kernel_eq (ℓ x y : ℝ) :
    x * y + (ℓ * x * (1 - x)) * (ℓ * y * (1 - y)) =
      x * y * (1 + ℓ ^ 2 * (1 - x) * (1 - y)) := by
  ring

/-! ## 2. 辅助向量与顺序耦合路径概率 -/

/-- `k` 步独立辅助变量向量的联合概率质量函数 -/
noncomputable def auxVecPMF (π : FinCondIIDProtocol) (k : ℕ) (u : Fin k → π.Aux) : ℝ :=
  ∏ j : Fin k, π.auxPMF (u j)

lemma auxVecPMF_nonneg (π : FinCondIIDProtocol) (k : ℕ) (u : Fin k → π.Aux) :
    0 ≤ auxVecPMF π k u :=
  Finset.prod_nonneg fun j _ => π.auxPMF_nonneg (u j)

lemma auxVecPMF_zero (π : FinCondIIDProtocol) (u : Fin 0 → π.Aux) :
    auxVecPMF π 0 u = 1 := by
  simp [auxVecPMF]

lemma auxVecPMF_snoc (π : FinCondIIDProtocol) {k : ℕ} (u : Fin k → π.Aux) (a : π.Aux) :
    auxVecPMF π (k + 1) (Fin.snoc u a) = auxVecPMF π k u * π.auxPMF a := by
  unfold auxVecPMF
  rw [Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma prefixVec_snoc_of_le {α : Type*} {k m : ℕ} (hkm : k ≤ m) (u : Fin m → α) (a : α) :
    prefixVec (Nat.le_succ_of_le hkm) (Fin.snoc u a) = prefixVec hkm u := by
  funext j
  have hj : (⟨j.1, lt_of_lt_of_le j.2 (Nat.le_succ_of_le hkm)⟩ : Fin (m + 1)) =
      (⟨j.1, lt_of_lt_of_le j.2 hkm⟩ : Fin m).castSucc := rfl
  simp only [prefixVec, hj, Fin.snoc_castSucc]

lemma prefixVec_snoc_self {α : Type*} {k : ℕ} (u : Fin k → α) (a : α) :
    prefixVec (Nat.le_succ k) (Fin.snoc u a) = u := by
  rw [prefixVec_snoc_of_le (le_refl k) u a, prefixVec_self]

/-- 对辅助向量多余后缀求和时，仅依赖于前 `k` 位的函数可精确边缘化 -/
lemma sum_auxVecPMF_prefix (π : FinCondIIDProtocol) {k m : ℕ} (hkm : k ≤ m)
    (F : (Fin k → π.Aux) → ℝ) :
    ∑ u : Fin m → π.Aux, auxVecPMF π m u * F (prefixVec hkm u) =
      ∑ u₀ : Fin k → π.Aux, auxVecPMF π k u₀ * F u₀ := by
  induction hkm with
  | refl =>
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [prefixVec_self]
  | @step m hkm ih =>
    rw [← Equiv.sum_comp (snocEquiv π.Aux m)]
    simp only [snocEquiv, Equiv.coe_fn_mk, auxVecPMF_snoc, prefixVec_snoc_of_le hkm]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u' : Fin m → π.Aux,
        ∑ a : π.Aux, auxVecPMF π m u' * π.auxPMF a * F (prefixVec hkm u') =
          auxVecPMF π m u' * F (prefixVec hkm u') := by
      intro u'
      have hfactor : ∀ a : π.Aux,
          auxVecPMF π m u' * π.auxPMF a * F (prefixVec hkm u') =
            (auxVecPMF π m u' * F (prefixVec hkm u')) * π.auxPMF a := fun a => by ring
      simp_rw [hfactor]
      rw [← Finset.mul_sum, π.auxPMF_sum, mul_one]
    simp_rw [hinner]
    exact ih

lemma sum_auxVecPMF (π : FinCondIIDProtocol) (k : ℕ) :
    ∑ u : Fin k → π.Aux, auxVecPMF π k u = 1 := by
  have h := sum_auxVecPMF_prefix π (Nat.zero_le k) (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [h, Fintype.sum_unique, auxVecPMF_zero]

/-- 协议 `π` 在第 `i` 位、给定辅助变量 `u` 与前缀 `v` 时输出比特 `b` 的条件转移概率 -/
noncomputable def stepK {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (i : Fin n) (u : π.Aux) (v : Fin i.1 → Bool) (b : Bool) : ℝ :=
  let q := π.zeroProb u (condZeroProb p i v)
  if b then 1 - q else q

lemma stepK_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (π : FinCondIIDProtocol) (i : Fin n) (u : π.Aux) (v : Fin i.1 → Bool) (b : Bool) :
    0 ≤ stepK p π i u v b := by
  have hq := π.zeroProb_mem u (condZeroProb p i v) (condZeroProb_mem_Icc hp i v)
  unfold stepK
  cases b
  · exact hq.1
  · exact sub_nonneg.mpr hq.2

lemma sum_stepK_bool {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (i : Fin n) (u : π.Aux) (v : Fin i.1 → Bool) :
    ∑ b : Bool, stepK p π i u v b = 1 := by
  rw [Fintype.sum_bool]
  simp only [stepK, ↓reduceIte, Bool.false_eq_true]
  ring

lemma sum_auxPMF_mul_stepK {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (π : FinCondIIDProtocol) (i : Fin n) (v : Fin i.1 → Bool) (b : Bool) :
    ∑ u : π.Aux, π.auxPMF u * stepK p π i u v b =
      if b then 1 - condZeroProb p i v else condZeroProb p i v := by
  have hx := condZeroProb_mem_Icc hp i v
  cases b
  · simpa [stepK] using π.zeroProb_mean (condZeroProb p i v) hx
  · simp only [stepK, ↓reduceIte, mul_sub, mul_one, Finset.sum_sub_distrib, π.auxPMF_sum,
      π.zeroProb_mean (condZeroProb p i v) hx]

lemma sum_auxPMF_mul_stepK_false_pair {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (π : FinCondIIDProtocol) (i : Fin n) (v₁ v₂ : Fin i.1 → Bool) :
    ∑ u : π.Aux, π.auxPMF u * (stepK p π i u v₁ false * stepK p π i u v₂ false) =
      π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂) :=
  rfl

/-- 给定前 `k` 步辅助变量 `u` 时，单条路径前缀 `x : Fin k → Bool` 的条件生成概率 -/
noncomputable def pathProb {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (k : ℕ) (hk : k ≤ n) (u : Fin k → π.Aux) (x : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, stepK p π ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (u j) (prefixVec j.2.le x) (x j)

lemma pathProb_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (π : FinCondIIDProtocol) (k : ℕ) (hk : k ≤ n) (u : Fin k → π.Aux) (x : Fin k → Bool) :
    0 ≤ pathProb p π k hk u x :=
  Finset.prod_nonneg fun _j _ => stepK_nonneg hp π _ _ _ _

lemma pathProb_zero {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (u : Fin 0 → π.Aux) (x : Fin 0 → Bool) :
    pathProb p π 0 (Nat.zero_le n) u x = 1 := by
  simp [pathProb]

lemma pathProb_snoc {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    {k : ℕ} (hk : k < n) (u : Fin k → π.Aux) (a : π.Aux) (v : Fin k → Bool) (b : Bool) :
    pathProb p π (k + 1) hk (Fin.snoc u a) (Fin.snoc v b) =
      pathProb p π k hk.le u v * stepK p π ⟨k, hk⟩ a v b := by
  unfold pathProb
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hpv : prefixVec j.castSucc.2.le (Fin.snoc v b) = prefixVec j.2.le v :=
      prefixVec_snoc_of_le j.2.le v b
    simp only [Fin.val_castSucc, Fin.snoc_castSucc, hpv]
  · have hpv : prefixVec (Fin.last k).2.le (Fin.snoc v b) = v :=
      prefixVec_snoc_self v b
    simp only [Fin.val_last, Fin.snoc_last, hpv]

/-- 固定辅助向量 `u` 时，对后缀所有路径求和精确等于前 `k` 位路径概率 -/
lemma sum_pathProb_prefix {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    {k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (u : Fin m → π.Aux) (v : Fin k → Bool) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => prefixVec hkm x = v),
        pathProb p π m hmn u x =
      pathProb p π k (le_trans hkm hmn) (prefixVec hkm u) v := by
  induction hkm with
  | refl =>
    have hfilt :
        Finset.univ.filter (fun x : Fin k → Bool => prefixVec (le_refl k) x = v) = {v} := by
      ext x
      simp [prefixVec_self]
    rw [hfilt, Finset.sum_singleton, prefixVec_self]
  | @step m hkm ih =>
    have hm_lt : m < n := hmn
    have hu_eq : u = Fin.snoc (Fin.init u) (u (Fin.last m)) := (Fin.snoc_init_self u).symm
    -- 利用 snocEquiv 将过滤和重写为前缀与末位的二重和
    have hsum_eq :
        ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → Bool =>
          prefixVec (Nat.le_succ_of_le hkm) x = v), pathProb p π (m + 1) hmn u x =
        ∑ wb : (Fin m → Bool) × Bool,
          if prefixVec hkm wb.1 = v then
            pathProb p π (m + 1) hmn u (Fin.snoc wb.1 wb.2)
          else 0 := by
      rw [Finset.sum_filter, ← Equiv.sum_comp (snocEquiv Bool m)]
      refine Finset.sum_congr rfl fun wb _ => ?_
      simp only [snocEquiv, Equiv.coe_fn_mk, prefixVec_snoc_of_le hkm]
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ w : Fin m → Bool,
        ∑ b : Bool, (if prefixVec hkm w = v then
            pathProb p π (m + 1) hmn u (Fin.snoc w b) else 0) =
        if prefixVec hkm w = v then
          pathProb p π m hm_lt.le (Fin.init u) w
        else 0 := by
      intro w
      split_ifs with hw
      · conv_lhs => rw [hu_eq]
        simp_rw [pathProb_snoc p π hm_lt (Fin.init u) (u (Fin.last m)) w]
        rw [← Finset.mul_sum, sum_stepK_bool, mul_one]
      · simp
    simp_rw [hinner]
    rw [← Finset.sum_filter, ih hm_lt.le (Fin.init u)]
    have hpref : prefixVec hkm (Fin.init u) = prefixVec (Nat.le_succ_of_le hkm) u := by
      conv_rhs => rw [hu_eq]
      exact (prefixVec_snoc_of_le hkm (Fin.init u) (u (Fin.last m))).symm
    rw [hpref]

lemma sum_pathProb {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (k : ℕ) (hk : k ≤ n) (u : Fin k → π.Aux) :
    ∑ x : Fin k → Bool, pathProb p π k hk u x = 1 := by
  have h := sum_pathProb_prefix p π (Nat.zero_le k) hk u Fin.elim0
  have hfilt : Finset.univ.filter (fun x : Fin k → Bool =>
      prefixVec (Nat.zero_le k) x = Fin.elim0) = Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (funext fun j => Fin.elim0 j)
  rw [hfilt, pathProb_zero] at h
  exact h

/-- 边缘保真定理：对辅助向量取平均后，路径概率恰好还原目标分布 `p` 的前缀边缘分布 -/
theorem sum_auxVecPMF_mul_pathProb {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) (k : ℕ) (hk : k ≤ n) (v : Fin k → Bool) :
    ∑ u : Fin k → π.Aux, auxVecPMF π k u * pathProb p π k hk u v =
      prefixMarg p k hk v := by
  induction k with
  | zero =>
    rw [Fintype.sum_unique, auxVecPMF_zero, pathProb_zero, mul_one, prefixMarg_zero, hsum]
  | succ k ih =>
    have hklt : k < n := hk
    have hv_eq : v = Fin.snoc (Fin.init v) (v (Fin.last k)) := (Fin.snoc_init_self v).symm
    rw [← Equiv.sum_comp (snocEquiv π.Aux k), Fintype.sum_prod_type]
    have hrewrite : ∀ u' : Fin k → π.Aux, ∀ a : π.Aux,
        auxVecPMF π (k + 1) (snocEquiv π.Aux k (u', a)) *
          pathProb p π (k + 1) hk (snocEquiv π.Aux k (u', a)) v =
        (auxVecPMF π k u' * pathProb p π k hklt.le u' (Fin.init v)) *
          (π.auxPMF a * stepK p π ⟨k, hklt⟩ a (Fin.init v) (v (Fin.last k))) := by
      intro u' a
      simp only [snocEquiv, Equiv.coe_fn_mk, auxVecPMF_snoc]
      conv_lhs => rw [hv_eq]
      rw [pathProb_snoc p π hklt u' a (Fin.init v) (v (Fin.last k))]
      ring
    simp_rw [hrewrite, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [ih hklt.le (Fin.init v), sum_auxPMF_mul_stepK hp π ⟨k, hklt⟩ (Fin.init v) (v (Fin.last k)),
      prefixMarg_mul_condBitProb hp ⟨k, hklt⟩ (Fin.init v) (v (Fin.last k)), ← hv_eq]

/-! ## 3. 联合耦合分布 `coupledPMF` 与前缀混合结构 `coupledPrefixMarg` -/

/-- 由协议 `π` 生成的 `(X, Y)` 联合耦合概率质量函数（给定辅助向量 `u` 时条件 i.i.d.） -/
noncomputable def coupledPMF {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (xy : (Fin n → Bool) × (Fin n → Bool)) : ℝ :=
  ∑ u : Fin n → π.Aux,
    auxVecPMF π n u * (pathProb p π n (le_refl n) u xy.1 * pathProb p π n (le_refl n) u xy.2)

/-- 前 `k` 位前缀对 `(X_{<k}, Y_{<k})` 的耦合边缘分布（条件 i.i.d. 有限凸混合） -/
noncomputable def coupledPrefixMarg {n : ℕ} (p : (Fin n → Bool) → ℝ) (π : FinCondIIDProtocol)
    (k : ℕ) (hk : k ≤ n) (vv : (Fin k → Bool) × (Fin k → Bool)) : ℝ :=
  ∑ u : Fin k → π.Aux,
    auxVecPMF π k u * (pathProb p π k hk u vv.1 * pathProb p π k hk u vv.2)

lemma coupledPMF_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (π : FinCondIIDProtocol) (xy : (Fin n → Bool) × (Fin n → Bool)) :
    0 ≤ coupledPMF p π xy :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (auxVecPMF_nonneg π n u)
      (mul_nonneg (pathProb_nonneg hp π n _ u xy.1) (pathProb_nonneg hp π n _ u xy.2))

lemma coupledPrefixMarg_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (π : FinCondIIDProtocol) (k : ℕ) (hk : k ≤ n) (vv : (Fin k → Bool) × (Fin k → Bool)) :
    0 ≤ coupledPrefixMarg p π k hk vv :=
  Finset.sum_nonneg fun u _ =>
    mul_nonneg (auxVecPMF_nonneg π k u)
      (mul_nonneg (pathProb_nonneg hp π k hk u vv.1) (pathProb_nonneg hp π k hk u vv.2))

/-- 第一边缘分布等于 `p` -/
theorem coupledPMF_marg_fst {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) (x : Fin n → Bool) :
    ∑ y : Fin n → Bool, coupledPMF p π (x, y) = p x := by
  unfold coupledPMF
  rw [Finset.sum_comm]
  have hinner : ∀ u : Fin n → π.Aux,
      ∑ y : Fin n → Bool,
        auxVecPMF π n u * (pathProb p π n (le_refl n) u x * pathProb p π n (le_refl n) u y) =
      auxVecPMF π n u * pathProb p π n (le_refl n) u x := by
    intro u
    have hfac : ∀ y : Fin n → Bool,
        auxVecPMF π n u * (pathProb p π n (le_refl n) u x * pathProb p π n (le_refl n) u y) =
        (auxVecPMF π n u * pathProb p π n (le_refl n) u x) * pathProb p π n (le_refl n) u y :=
      fun _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, sum_pathProb, mul_one]
  simp_rw [hinner]
  rw [sum_auxVecPMF_mul_pathProb hp hsum π n (le_refl n) x, prefixMarg_self]

/-- 第二边缘分布等于 `p` -/
theorem coupledPMF_marg_snd {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) (y : Fin n → Bool) :
    ∑ x : Fin n → Bool, coupledPMF p π (x, y) = p y := by
  have hsymm : ∀ x : Fin n → Bool, coupledPMF p π (x, y) = coupledPMF p π (y, x) := by
    intro x
    unfold coupledPMF
    refine Finset.sum_congr rfl fun u _ => by ring
  simp_rw [hsymm]
  exact coupledPMF_marg_fst hp hsum π y

lemma sum_coupledPMF {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) :
    ∑ xy : (Fin n → Bool) × (Fin n → Bool), coupledPMF p π xy = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [coupledPMF_marg_fst hp hsum π]
  exact hsum

lemma coupledPMF_eq_zero_of_fst_eq_zero {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) {x y : Fin n → Bool} (hx : p x = 0) :
    coupledPMF p π (x, y) = 0 := by
  have hle : coupledPMF p π (x, y) ≤ ∑ y' : Fin n → Bool, coupledPMF p π (x, y') :=
    Finset.single_le_sum (fun y' _ => coupledPMF_nonneg hp π (x, y')) (Finset.mem_univ y)
  rw [coupledPMF_marg_fst hp hsum π x, hx] at hle
  exact le_antisymm hle (coupledPMF_nonneg hp π (x, y))

lemma coupledPMF_eq_zero_of_snd_eq_zero {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) {x y : Fin n → Bool} (hy : p y = 0) :
    coupledPMF p π (x, y) = 0 := by
  have hle : coupledPMF p π (x, y) ≤ ∑ x' : Fin n → Bool, coupledPMF p π (x', y) :=
    Finset.single_le_sum (fun x' _ => coupledPMF_nonneg hp π (x', y)) (Finset.mem_univ x)
  rw [coupledPMF_marg_snd hp hsum π y, hy] at hle
  exact le_antisymm hle (coupledPMF_nonneg hp π (x, y))

/-- 若 `p` 支撑在按位或封闭集 `S` 内，则耦合后 `X ∨ Y` 的熵不超过 `log |S|` -/
theorem shannonEnt_unionMarg_coupledPMF_le {n : ℕ} {S : Finset (Fin n → Bool)}
    (hS : S.Nonempty) (huc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S)
    {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (hsupp : ∀ x, x ∉ S → p x = 0) (π : FinCondIIDProtocol) :
    shannonEnt Finset.univ (unionMarg (coupledPMF p π)) ≤ Real.log S.card := by
  refine shannonEnt_le_log_card_of_support hS
    (unionMarg_nonneg (coupledPMF_nonneg hp π))
    (by rw [sum_unionMarg, sum_coupledPMF hp hsum π]) ?_
  intro z hz
  unfold unionMarg
  refine Finset.sum_eq_zero fun xy hxy => ?_
  have hor : vecOr xy.1 xy.2 = z := (Finset.mem_filter.mp hxy).2
  by_cases h1 : xy.1 ∈ S
  · by_cases h2 : xy.2 ∈ S
    · exact absurd (hor ▸ huc xy.1 h1 xy.2 h2) hz
    · exact coupledPMF_eq_zero_of_snd_eq_zero hp hsum π (hsupp xy.2 h2)
  · exact coupledPMF_eq_zero_of_fst_eq_zero hp hsum π (hsupp xy.1 h1)

/-- 耦合分布的前 `k` 位前缀边缘概率恰好等于 `coupledPrefixMarg` -/
lemma coupledPrefixMarg_eq_filter_sum {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (π : FinCondIIDProtocol) (k : ℕ) (hk : k ≤ n) (v₁ v₂ : Fin k → Bool) :
    ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
      prefixVec hk xy.1 = v₁ ∧ prefixVec hk xy.2 = v₂), coupledPMF p π xy =
    coupledPrefixMarg p π k hk (v₁, v₂) := by
  unfold coupledPMF
  rw [Finset.sum_comm]
  have hfilt_prod :
      Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
        prefixVec hk xy.1 = v₁ ∧ prefixVec hk xy.2 = v₂) =
      (Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v₁)) ×ˢ
      (Finset.univ.filter (fun y : Fin n → Bool => prefixVec hk y = v₂)) := by
    ext ⟨x, y⟩
    simp
  rw [hfilt_prod]
  have hinner : ∀ u : Fin n → π.Aux,
      ∑ xy ∈ (Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v₁)) ×ˢ
             (Finset.univ.filter (fun y : Fin n → Bool => prefixVec hk y = v₂)),
        auxVecPMF π n u * (pathProb p π n (le_refl n) u xy.1 * pathProb p π n (le_refl n) u xy.2) =
      auxVecPMF π n u *
        (pathProb p π k hk (prefixVec hk u) v₁ * pathProb p π k hk (prefixVec hk u) v₂) := by
    intro u
    rw [← Finset.mul_sum, Finset.sum_product]
    have hfac :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v₁),
          ∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => prefixVec hk y = v₂),
            pathProb p π n (le_refl n) u x * pathProb p π n (le_refl n) u y =
        (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v₁),
            pathProb p π n (le_refl n) u x) *
        (∑ y ∈ Finset.univ.filter (fun y : Fin n → Bool => prefixVec hk y = v₂),
            pathProb p π n (le_refl n) u y) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [hfac, sum_pathProb_prefix p π hk (le_refl n) u v₁,
      sum_pathProb_prefix p π hk (le_refl n) u v₂]
  simp_rw [hinner]
  exact sum_auxVecPMF_prefix π hk
    (fun u₀ => pathProb p π k hk u₀ v₁ * pathProb p π k hk u₀ v₂)

/-- 给定前 `i` 位前缀 `(v₁, v₂)`，第 `i` 位按位或为 `false` 的联合概率分解为核乘积 -/
lemma coupledPMF_step_false_eq {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (π : FinCondIIDProtocol) (i : Fin n) (v₁ v₂ : Fin i.1 → Bool) :
    ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
      prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
      (xy.1 i || xy.2 i) = false), coupledPMF p π xy =
    coupledPrefixMarg p π i.1 i.2.le (v₁, v₂) *
      π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂) := by
  have hfilt :
      Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
        prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
        (xy.1 i || xy.2 i) = false) =
      Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
        prefixVec i.2 xy.1 = Fin.snoc v₁ false ∧ prefixVec i.2 xy.2 = Fin.snoc v₂ false) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_false_iff,
      prefixVec_succ_eq_snoc_iff i.2]
    tauto
  rw [hfilt,
    coupledPrefixMarg_eq_filter_sum p π (i.1 + 1) i.2 (Fin.snoc v₁ false) (Fin.snoc v₂ false)]
  unfold coupledPrefixMarg
  rw [← Equiv.sum_comp (snocEquiv π.Aux i.1), Fintype.sum_prod_type]
  have hrew : ∀ u' : Fin i.1 → π.Aux, ∀ a : π.Aux,
      auxVecPMF π (i.1 + 1) (snocEquiv π.Aux i.1 (u', a)) *
        (pathProb p π (i.1 + 1) i.2 (snocEquiv π.Aux i.1 (u', a)) (Fin.snoc v₁ false) *
         pathProb p π (i.1 + 1) i.2 (snocEquiv π.Aux i.1 (u', a)) (Fin.snoc v₂ false)) =
      (auxVecPMF π i.1 u' * (pathProb p π i.1 i.2.le u' v₁ * pathProb p π i.1 i.2.le u' v₂)) *
        (π.auxPMF a * (stepK p π i a v₁ false * stepK p π i a v₂ false)) := by
    intro u' a
    simp only [snocEquiv, Equiv.coe_fn_mk, auxVecPMF_snoc,
      pathProb_snoc p π i.2 u' a v₁ false, pathProb_snoc p π i.2 u' a v₂ false]
    ring
  simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, sum_auxPMF_mul_stepK_false_pair]

/-- 协议 `π` 耦合后按位或向量熵的逐坐标条件熵下界（主结构不等式） -/
theorem shannonEnt_union_coupledPMF_ge {n : ℕ}
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) :
    ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
      coupledPrefixMarg p π i.1 i.2.le (v₁, v₂) *
        binEnt (π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂))
    ≤ shannonEnt Finset.univ (unionMarg (coupledPMF p π)) := by
  refine le_trans ?_
    (shannonEnt_union_ge_sum_pair_condEnt (coupledPMF p π)
      (coupledPMF_nonneg hp π) (sum_coupledPMF hp hsum π))
  refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
  rw [condEnt_bool Finset.univ, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_congr rfl fun v₂ _ => ?_
  set pF := ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
      prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
      (xy.1 i || xy.2 i) = false), coupledPMF p π xy
  set pT := ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
      prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
      (xy.1 i || xy.2 i) = true), coupledPMF p π xy
  set W := coupledPrefixMarg p π i.1 i.2.le (v₁, v₂)
  set r := π.unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)
  have hpF : pF = W * r := coupledPMF_step_false_eq p π i v₁ v₂
  have hpFT : pF + pT = W := by
    have hsplit : pF + pT =
        ∑ b : Bool, ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
          (xy.1 i || xy.2 i) = b), coupledPMF p π xy := by
      rw [Fintype.sum_bool, add_comm]
    rw [hsplit]
    have hfilt : ∀ b : Bool,
        Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂ ∧
          (xy.1 i || xy.2 i) = b) =
        (Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          prefixVec i.2.le xy.1 = v₁ ∧ prefixVec i.2.le xy.2 = v₂)).filter
          (fun xy => (xy.1 i || xy.2 i) = b) := by
      intro b
      ext xy
      simp [and_assoc]
    simp_rw [hfilt]
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _),
      coupledPrefixMarg_eq_filter_sum p π i.1 i.2.le v₁ v₂]
  rw [hpFT, hpF]
  by_cases hW : W = 0
  · simp [hW]
  · rw [mul_div_cancel_left₀ r hW]

/-- 独立协议的前缀边缘恰好是乘积分布 `P_k ⊗ P_k` -/
lemma coupledPrefixMarg_indep {n : ℕ} {p : (Fin n → Bool) → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (k : ℕ) (hk : k ≤ n) (v₁ v₂ : Fin k → Bool) :
    coupledPrefixMarg p indepProtocol k hk (v₁, v₂) =
      prefixMarg p k hk v₁ * prefixMarg p k hk v₂ := by
  have : Unique (Fin k → indepProtocol.Aux) := inferInstanceAs (Unique (Fin k → Unit))
  have hpath : ∀ (u : Fin k → indepProtocol.Aux) (v : Fin k → Bool),
      pathProb p indepProtocol k hk u v = prefixMarg p k hk v := by
    intro u v
    have h := sum_auxVecPMF_mul_pathProb hp hsum indepProtocol k hk v
    have hu : u = default := Subsingleton.elim _ _
    rw [Fintype.sum_unique] at h
    have haux : auxVecPMF indepProtocol k default = 1 := by
      simp [auxVecPMF, indepProtocol]
    rw [haux, one_mul] at h
    rw [hu, h]
  unfold coupledPrefixMarg
  rw [Fintype.sum_unique]
  have haux : auxVecPMF indepProtocol k default = 1 := by
    simp [auxVecPMF, indepProtocol]
  rw [haux, one_mul, hpath, hpath]

/-- 独立耦合的按位或熵下界：`∑_i E_{P_i ⊗ P_i}[H(x y)] ≤ H(Z_0)` -/
theorem shannonEnt_union_indep_ge {n : ℕ}
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1) :
    ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
      (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
        binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)
    ≤ shannonEnt Finset.univ (unionMarg (coupledPMF p indepProtocol)) := by
  have h := shannonEnt_union_coupledPMF_ge p hp hsum indepProtocol
  simp_rw [coupledPrefixMarg_indep hp hsum, indepProtocol_kernel] at h
  exact h

/-- 有限混合正相关性（Cauchy–Schwarz / 方差非负）：`E_ρ[ψ(x) ψ(y)] ≥ (E_{P_i}[ψ])²` -/
theorem coupledPrefixMarg_prod_ge_sq {n : ℕ}
    (p : (Fin n → Bool) → ℝ) (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1)
    (π : FinCondIIDProtocol) (i : Fin n) (ψ : ℝ → ℝ) :
    (∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v)) ^ 2 ≤
      ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
        coupledPrefixMarg p π i.1 i.2.le (v₁, v₂) *
          (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) := by
  set a : (Fin i.1 → π.Aux) → ℝ :=
    fun u => ∑ v : Fin i.1 → Bool, pathProb p π i.1 i.2.le u v * ψ (condZeroProb p i v)
  set μ : ℝ := ∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * a u
  -- 第一步：证明 μ = E_{P_i}[ψ]
  have hμ : μ = ∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * ψ (condZeroProb p i v) := by
    simp only [μ, a, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hrew : ∀ u : Fin i.1 → π.Aux,
        auxVecPMF π i.1 u * (pathProb p π i.1 i.2.le u v * ψ (condZeroProb p i v)) =
        (auxVecPMF π i.1 u * pathProb p π i.1 i.2.le u v) * ψ (condZeroProb p i v) :=
      fun _ => by ring
    simp_rw [hrew, ← Finset.sum_mul, sum_auxVecPMF_mul_pathProb hp hsum π i.1 i.2.le v]
  -- 第二步：证明右侧等于 E_u[a(u)²]
  have hrhs :
      ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
        coupledPrefixMarg p π i.1 i.2.le (v₁, v₂) *
          (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) =
      ∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * (a u) ^ 2 := by
    simp only [coupledPrefixMarg, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hswap :
        ∑ v₁ : Fin i.1 → Bool, ∑ u : Fin i.1 → π.Aux, ∑ v₂ : Fin i.1 → Bool,
          auxVecPMF π i.1 u *
            (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
            (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) =
        ∑ u : Fin i.1 → π.Aux, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
          auxVecPMF π i.1 u *
            (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
            (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) := Finset.sum_comm
    -- 先把内层 v₂ 和 u 交换，再把外层 v₁ 和 u 交换
    have hinner_comm : ∀ v₁ : Fin i.1 → Bool,
        ∑ v₂ : Fin i.1 → Bool, ∑ u : Fin i.1 → π.Aux,
          auxVecPMF π i.1 u *
            (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
            (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) =
        ∑ u : Fin i.1 → π.Aux, ∑ v₂ : Fin i.1 → Bool,
          auxVecPMF π i.1 u *
            (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
            (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) :=
      fun _ => Finset.sum_comm
    calc
      ∑ v₂ : Fin i.1 → Bool, ∑ v₁ : Fin i.1 → Bool, ∑ u : Fin i.1 → π.Aux,
          auxVecPMF π i.1 u *
            (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
            (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂))
        = ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool, ∑ u : Fin i.1 → π.Aux,
            auxVecPMF π i.1 u *
              (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
              (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) := Finset.sum_comm
      _ = ∑ v₁ : Fin i.1 → Bool, ∑ u : Fin i.1 → π.Aux, ∑ v₂ : Fin i.1 → Bool,
            auxVecPMF π i.1 u *
              (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
              (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) :=
            Finset.sum_congr rfl fun v₁ _ => hinner_comm v₁
      _ = ∑ u : Fin i.1 → π.Aux, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            auxVecPMF π i.1 u *
              (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
              (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) := hswap
      _ = ∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * (a u) ^ 2 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hfac : ∀ v₁ v₂ : Fin i.1 → Bool,
                auxVecPMF π i.1 u *
                  (pathProb p π i.1 i.2.le u v₁ * pathProb p π i.1 i.2.le u v₂) *
                  (ψ (condZeroProb p i v₁) * ψ (condZeroProb p i v₂)) =
                auxVecPMF π i.1 u *
                  ((pathProb p π i.1 i.2.le u v₁ * ψ (condZeroProb p i v₁)) *
                   (pathProb p π i.1 i.2.le u v₂ * ψ (condZeroProb p i v₂))) :=
              fun _ _ => by ring
            simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sq]
            rfl
  -- 第三步：方差非负 E_u[(a(u) - μ)²] ≥ 0 ⇒ μ² ≤ E_u[a(u)²]
  rw [← hμ, hrhs]
  have hvar : 0 ≤ ∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * (a u - μ) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (auxVecPMF_nonneg π i.1 u) (sq_nonneg _)
  have hexpand :
      ∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * (a u - μ) ^ 2 =
        (∑ u : Fin i.1 → π.Aux, auxVecPMF π i.1 u * (a u) ^ 2) - μ ^ 2 := by
    have hterm : ∀ u : Fin i.1 → π.Aux,
        auxVecPMF π i.1 u * (a u - μ) ^ 2 =
          auxVecPMF π i.1 u * (a u) ^ 2 - 2 * μ * (auxVecPMF π i.1 u * a u) +
            μ ^ 2 * auxVecPMF π i.1 u := fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_auxVecPMF]
    change (∑ u, auxVecPMF π i.1 u * (a u) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
      (∑ u, auxVecPMF π i.1 u * (a u) ^ 2) - μ ^ 2
    ring
  linarith

/-! ## 4. 并闭集族的二元向量编码 -/

/-- 将子集 `A ⊆ Fin n` 编码为指示向量 `Fin n → Bool` -/
def toIndicator {n : ℕ} (A : Finset (Fin n)) : Fin n → Bool :=
  fun i => decide (i ∈ A)

lemma toIndicator_injective {n : ℕ} : Function.Injective (@toIndicator n) := by
  intro A B h
  ext i
  have hi := congrFun h i
  simpa [toIndicator] using hi

lemma toIndicator_union {n : ℕ} (A B : Finset (Fin n)) :
    toIndicator (A ∪ B) = vecOr (toIndicator A) (toIndicator B) := by
  funext i
  simp [toIndicator, vecOr]

lemma card_image_toIndicator {n : ℕ} (F : Finset (Finset (Fin n))) :
    (F.image toIndicator).card = F.card :=
  Finset.card_image_of_injective F toIndicator_injective

lemma sum_unifPMF_indicator_false {n : ℕ} {F : Finset (Finset (Fin n))} (hF : F.Nonempty)
    (i : Fin n) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false),
        unifPMF (F.image toIndicator) x =
      1 - ((F.filter fun A => i ∈ A).card : ℝ) / (F.card : ℝ) := by
  set S := F.image toIndicator
  have hS : S.Nonempty := hF.image toIndicator
  have hcard : (S.card : ℝ) = (F.card : ℝ) := by
    exact_mod_cast card_image_toIndicator F
  have hcard_ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_pos.ne'
  -- 只保留 S 中元素
  have hsum_false :
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), unifPMF S x =
        ((S.filter (fun x : Fin n → Bool => x i = false)).card : ℝ) * (S.card : ℝ)⁻¹ := by
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), unifPMF S x =
          ∑ x ∈ S.filter (fun x : Fin n → Bool => x i = false), unifPMF S x := by
      refine (Finset.sum_subset ?_ ?_).symm
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
      · intro x hx hnx
        have hxi := (Finset.mem_filter.mp hx).2
        have hnotS : x ∉ S := fun hxS => hnx (Finset.mem_filter.mpr ⟨hxS, hxi⟩)
        exact unifPMF_eq_zero_of_not_mem hnotS
    rw [h1]
    calc
      ∑ x ∈ S.filter (fun x : Fin n → Bool => x i = false), unifPMF S x
          = ∑ _x ∈ S.filter (fun x : Fin n → Bool => x i = false), (S.card : ℝ)⁻¹ :=
            Finset.sum_congr rfl fun x hx => by
              simp [unifPMF, (Finset.mem_filter.mp hx).1]
      _ = ((S.filter (fun x : Fin n → Bool => x i = false)).card : ℝ) * (S.card : ℝ)⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
  -- 计算 S 中第 i 位为 false 的基数
  have hfilt_eq : S.filter (fun x : Fin n → Bool => x i = false) =
      (F.filter (fun A => i ∉ A)).image toIndicator := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨A, hA, rfl⟩, hxi⟩
      refine ⟨A, ⟨hA, ?_⟩, rfl⟩
      simpa [toIndicator] using hxi
    · rintro ⟨A, ⟨hA, hiA⟩, rfl⟩
      exact ⟨⟨A, hA, rfl⟩, by simp [toIndicator, hiA]⟩
  have hcard_false : (S.filter (fun x : Fin n → Bool => x i = false)).card =
      (F.filter (fun A => i ∉ A)).card := by
    rw [hfilt_eq]
    exact Finset.card_image_of_injective _ toIndicator_injective
  have hcard_add :
      (F.filter (fun A => i ∉ A)).card + (F.filter (fun A => i ∈ A)).card = F.card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2)]
    congr 1
    ext A
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have hcast : ((F.filter (fun A => i ∉ A)).card : ℝ) =
      (F.card : ℝ) - ((F.filter (fun A => i ∈ A)).card : ℝ) := by
    have hnat : ((F.filter (fun A => i ∉ A)).card : ℝ) + ((F.filter (fun A => i ∈ A)).card : ℝ) =
        (F.card : ℝ) := by exact_mod_cast hcard_add
    linarith
  rw [hsum_false, hcard_false, hcard, hcast]
  field_simp [hcard_ne]

/-! ## 5. 主熵归约定理（一般多协议、测度级与 Example 5） -/

/-- 有限多协议通用熵归约定理（有限离散版的 Liu Proposition 3 / Costa–Sadhu Proposition 2.2）：
    给定独立协议权重 `α` 与 `k` 个有限条件 i.i.d. 协议 `π_j`（权重 `w_j`），
    若对每个满足均值 `E_P[X] > m` 且 `E_P[H(X)] > 0` 的有限分布 `(P, X)` 及任意条件 i.i.d. 混合 `Q_j`
    均有加权并集熵严格大于 `E_P[H(X)]`，则 `1 - m` 是并闭集猜想的通用下界。 -/
theorem entropy_reduction_general_protocols {k : ℕ}
    (π : Fin k → FinCondIIDProtocol) (α : ℝ) (w : Fin k → ℝ) (m : ℝ)
    (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j) (hsum : α + ∑ j : Fin k, w j = 1) (hm : 0 < m)
    (hP : ∀ (N : ℕ) (P X : Fin N → ℝ),
      (∀ a, 0 ≤ P a) → (∑ a, P a = 1) →
      (∀ a, X a ∈ Set.Icc (0 : ℝ) 1) →
      m < ∑ a, P a * X a →
      0 < ∑ a, P a * binEnt (X a) →
      ∀ (M : Fin k → ℕ)
        (lam : ∀ j : Fin k, Fin (M j) → ℝ)
        (Q : ∀ j : Fin k, Fin (M j) → Fin N → ℝ),
        (∀ j u, 0 ≤ lam j u) →
        (∀ j, ∑ u, lam j u = 1) →
        (∀ j u a, 0 ≤ Q j u a) →
        (∀ j u, ∑ a, Q j u a = 1) →
        (∀ j a, ∑ u, lam j u * Q j u a = P a) →
        ∑ a, P a * binEnt (X a) <
          α * (∑ a, ∑ b, P a * P b * binEnt (X a * X b)) +
          ∑ j : Fin k, w j *
            (∑ u, lam j u * ∑ a, ∑ b,
              (Q j u a * Q j u b) * binEnt ((π j).unionZeroKernel (X a) (X b)))) :
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : Fin n, (1 - m) * (F.card : ℝ) ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  intro n F huc hne
  rcases hne with ⟨A₀, hA₀F, hA₀ne⟩
  have hFne : F.Nonempty := ⟨A₀, hA₀F⟩
  -- 情形 1：|F| ≤ 1，直接取非空成员 A₀ 中的任意元素，频率为 1 ≥ 1 - m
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
  -- 情形 2：|F| ≥ 2，反证法结合链式法则与多协议耦合熵上界
  · push Not at hcard
    by_contra hcontra
    push Not at hcontra
    set S := F.image toIndicator
    have hSne : S.Nonempty := hFne.image toIndicator
    have hScard : S.card = F.card := card_image_toIndicator F
    have hSuc : ∀ x ∈ S, ∀ y ∈ S, vecOr x y ∈ S := by
      intro x hx y hy
      rcases Finset.mem_image.mp hx with ⟨A, hAF, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨B, hBF, rfl⟩
      rw [← toIndicator_union]
      exact Finset.mem_image.mpr ⟨A ∪ B, huc A hAF B hBF, rfl⟩
    set p := unifPMF S
    have hp_nonneg : ∀ x, 0 ≤ p x := unifPMF_nonneg S
    have hp_sum : ∑ x : Fin n → Bool, p x = 1 := sum_univ_unifPMF hSne
    have hp_supp : ∀ x, x ∉ S → p x = 0 := fun _ hx => unifPMF_eq_zero_of_not_mem hx
    -- 定义每个坐标 i 上的熵与加权并集条件熵
    let H_coord : Fin n → ℝ := fun i =>
      ∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * binEnt (condZeroProb p i v)
    let L_coord : Fin n → ℝ := fun i =>
      α * (∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
              binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
      ∑ j : Fin k, w j *
        (∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
          coupledPrefixMarg p (π j) i.1 i.2.le (v₁, v₂) *
            binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)))
    -- (1) ∑_i H_coord i = log |F| > 0
    have hsum_H : ∑ i : Fin n, H_coord i = Real.log (F.card : ℝ) := by
      have h1 := shannonEnt_chain_rule p hp_nonneg hp_sum
      rw [shannonEnt_univ_unifPMF hSne, hScard] at h1
      exact h1.symm
    have hlog_pos : 0 < Real.log (F.card : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      linarith
    have hH_nonneg : ∀ i : Fin n, 0 ≤ H_coord i := fun i =>
      Finset.sum_nonneg fun v _ =>
        mul_nonneg (prefixMarg_nonneg hp_nonneg _ _ _)
          (binEnt_nonneg (condZeroProb_mem_Icc hp_nonneg i v).1
            (condZeroProb_mem_Icc hp_nonneg i v).2)
    -- (2) 对任意坐标 i，L_coord i ≥ 0
    have hL_nonneg : ∀ i : Fin n, 0 ≤ L_coord i := by
      intro i
      refine add_nonneg ?_ ?_
      · refine mul_nonneg hα (Finset.sum_nonneg fun v₁ _ => Finset.sum_nonneg fun v₂ _ => ?_)
        have hx₁ := condZeroProb_mem_Icc hp_nonneg i v₁
        have hx₂ := condZeroProb_mem_Icc hp_nonneg i v₂
        refine mul_nonneg
          (mul_nonneg (prefixMarg_nonneg hp_nonneg _ _ _) (prefixMarg_nonneg hp_nonneg _ _ _))
          (binEnt_nonneg (mul_nonneg hx₁.1 hx₂.1) (by nlinarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]))
      · refine Finset.sum_nonneg fun j _ => mul_nonneg (hw j) ?_
        refine Finset.sum_nonneg fun v₁ _ => Finset.sum_nonneg fun v₂ _ => ?_
        refine mul_nonneg (coupledPrefixMarg_nonneg hp_nonneg (π j) _ _ _) ?_
        have hx₁ := condZeroProb_mem_Icc hp_nonneg i v₁
        have hx₂ := condZeroProb_mem_Icc hp_nonneg i v₂
        have hk0 : 0 ≤ (π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂) :=
          Finset.sum_nonneg fun u _ =>
            mul_nonneg ((π j).auxPMF_nonneg u)
              (mul_nonneg ((π j).zeroProb_mem u _ hx₁).1 ((π j).zeroProb_mem u _ hx₂).1)
        have hk1 : (π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂) ≤ 1 := by
          calc
            (π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)
                ≤ ∑ u : (π j).Aux, (π j).auxPMF u * 1 := by
                  refine Finset.sum_le_sum fun u _ => ?_
                  have hq₁ := (π j).zeroProb_mem u _ hx₁
                  have hq₂ := (π j).zeroProb_mem u _ hx₂
                  exact mul_le_mul_of_nonneg_left
                    (by nlinarith [hq₁.1, hq₁.2, hq₂.1, hq₂.2])
                    ((π j).auxPMF_nonneg u)
            _ = 1 := by simp [(π j).auxPMF_sum]
        exact binEnt_nonneg hk0 hk1
    -- (3) 对任意坐标 i，若 H_coord i > 0，则由假设 hP 有 H_coord i < L_coord i
    have hcoord_lt : ∀ i : Fin n, 0 < H_coord i → H_coord i < L_coord i := by
      intro i hHi
      let eV : (Fin i.1 → Bool) ≃ Fin (Fintype.card (Fin i.1 → Bool)) := Fintype.equivFin _
      let N := Fintype.card (Fin i.1 → Bool)
      let P_i : Fin N → ℝ := fun a => prefixMarg p i.1 i.2.le (eV.symm a)
      let X_i : Fin N → ℝ := fun a => condZeroProb p i (eV.symm a)
      have hPi_nonneg : ∀ a, 0 ≤ P_i a := fun a => prefixMarg_nonneg hp_nonneg _ _ _
      have hPi_sum : ∑ a : Fin N, P_i a = 1 := by
        rw [Equiv.sum_comp eV.symm (prefixMarg p i.1 i.2.le), sum_prefixMarg, hp_sum]
      have hXi_mem : ∀ a, X_i a ∈ Set.Icc (0 : ℝ) 1 := fun a => condZeroProb_mem_Icc hp_nonneg i _
      have hmean : m < ∑ a : Fin N, P_i a * X_i a := by
        rw [Equiv.sum_comp eV.symm (fun v => prefixMarg p i.1 i.2.le v * condZeroProb p i v),
          sum_prefixMarg_mul_condZeroProb hp_nonneg i, sum_unifPMF_indicator_false hFne i]
        have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
        have hci : ((F.filter fun A => i ∈ A).card : ℝ) < (1 - m) * (F.card : ℝ) := hcontra i
        have hdiv : ((F.filter fun A => i ∈ A).card : ℝ) / (F.card : ℝ) < 1 - m :=
          (div_lt_iff₀ hFpos).mpr hci
        linarith
      have hEnt_eq : ∑ a : Fin N, P_i a * binEnt (X_i a) = H_coord i :=
        Equiv.sum_comp eV.symm (fun v => prefixMarg p i.1 i.2.le v * binEnt (condZeroProb p i v))
      have hEnt_pos : 0 < ∑ a : Fin N, P_i a * binEnt (X_i a) := by
        rw [hEnt_eq]
        exact hHi
      let eU : ∀ j : Fin k, (Fin i.1 → (π j).Aux) ≃ Fin (Fintype.card (Fin i.1 → (π j).Aux)) :=
        fun j => Fintype.equivFin _
      let M : Fin k → ℕ := fun j => Fintype.card (Fin i.1 → (π j).Aux)
      let lam : ∀ j : Fin k, Fin (M j) → ℝ := fun j u => auxVecPMF (π j) i.1 ((eU j).symm u)
      let Q : ∀ j : Fin k, Fin (M j) → Fin N → ℝ :=
        fun j u a => pathProb p (π j) i.1 i.2.le ((eU j).symm u) (eV.symm a)
      have hspec := hP N P_i X_i hPi_nonneg hPi_sum hXi_mem hmean hEnt_pos M lam Q
        (fun j u => auxVecPMF_nonneg (π j) i.1 _)
        (fun j => by
          rw [Equiv.sum_comp (eU j).symm (auxVecPMF (π j) i.1), sum_auxVecPMF])
        (fun j u a => pathProb_nonneg hp_nonneg (π j) i.1 i.2.le _ _)
        (fun j u => by
          rw [Equiv.sum_comp eV.symm (pathProb p (π j) i.1 i.2.le ((eU j).symm u)), sum_pathProb])
        (fun j a => by
          rw [Equiv.sum_comp (eU j).symm (fun u =>
            auxVecPMF (π j) i.1 u * pathProb p (π j) i.1 i.2.le u (eV.symm a)),
            sum_auxVecPMF_mul_pathProb hp_nonneg hp_sum (π j) i.1 i.2.le])
      -- 将 hspec 两侧改写回 H_coord i 和 L_coord i
      rw [hEnt_eq] at hspec
      have hInd_eq :
          ∑ a : Fin N, ∑ b : Fin N, P_i a * P_i b * binEnt (X_i a * X_i b) =
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
              binEnt (condZeroProb p i v₁ * condZeroProb p i v₂) := by
        simp only [P_i, X_i]
        rw [Equiv.sum_comp eV.symm (fun v₁ => ∑ b : Fin N,
          prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le (eV.symm b) *
            binEnt (condZeroProb p i v₁ * condZeroProb p i (eV.symm b)))]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        exact Equiv.sum_comp eV.symm (fun v₂ =>
          prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂ *
            binEnt (condZeroProb p i v₁ * condZeroProb p i v₂))
      have hProt_eq : ∀ j : Fin k,
          ∑ u : Fin (M j), lam j u * ∑ a : Fin N, ∑ b : Fin N,
            (Q j u a * Q j u b) * binEnt ((π j).unionZeroKernel (X_i a) (X_i b)) =
          ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            coupledPrefixMarg p (π j) i.1 i.2.le (v₁, v₂) *
              binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)) := by
        intro j
        have hstep1 :
            ∑ u : Fin (M j), lam j u * ∑ a : Fin N, ∑ b : Fin N,
              (Q j u a * Q j u b) * binEnt ((π j).unionZeroKernel (X_i a) (X_i b)) =
            ∑ u : Fin i.1 → (π j).Aux, auxVecPMF (π j) i.1 u *
              ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
                (pathProb p (π j) i.1 i.2.le u v₁ * pathProb p (π j) i.1 i.2.le u v₂) *
                  binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)) := by
          simp only [lam, Q, X_i]
          rw [Equiv.sum_comp (eU j).symm (fun u => auxVecPMF (π j) i.1 u *
            ∑ a : Fin N, ∑ b : Fin N,
              pathProb p (π j) i.1 i.2.le u (eV.symm a) *
                pathProb p (π j) i.1 i.2.le u (eV.symm b) *
                binEnt ((π j).unionZeroKernel (condZeroProb p i (eV.symm a))
                  (condZeroProb p i (eV.symm b))))]
          refine Finset.sum_congr rfl fun u _ => ?_
          congr 1
          rw [Equiv.sum_comp eV.symm (fun v₁ => ∑ b : Fin N,
            pathProb p (π j) i.1 i.2.le u v₁ * pathProb p (π j) i.1 i.2.le u (eV.symm b) *
              binEnt ((π j).unionZeroKernel (condZeroProb p i v₁)
                (condZeroProb p i (eV.symm b))))]
          refine Finset.sum_congr rfl fun v₁ _ => ?_
          exact Equiv.sum_comp eV.symm (fun v₂ =>
            pathProb p (π j) i.1 i.2.le u v₁ * pathProb p (π j) i.1 i.2.le u v₂ *
              binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)))
        rw [hstep1]
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₂ _ => ?_
        unfold coupledPrefixMarg
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [hInd_eq] at hspec
      simp_rw [hProt_eq] at hspec
      exact hspec
    -- (4) 汇总得 log |F| < ∑_i L_coord i
    have hstrict : ∑ i : Fin n, H_coord i < ∑ i : Fin n, L_coord i := by
      have hexists : ∃ i₀ : Fin n, 0 < H_coord i₀ := by
        by_contra hall
        push Not at hall
        have hzero : ∑ i : Fin n, H_coord i ≤ 0 :=
          Finset.sum_nonpos fun i _ => hall i
        linarith
      rcases hexists with ⟨i₀, hi₀⟩
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, hcoord_lt i₀ hi₀⟩
      intro i _
      rcases eq_or_lt_of_le (hH_nonneg i) with hzero | hpos
      · rw [← hzero]
        exact hL_nonneg i
      · exact (hcoord_lt i hpos).le
    -- (5) 另一方面 ∑_i L_coord i ≤ α * H(Z_0) + ∑_j w_j * H(Z_j) ≤ log |F|
    have hupper : ∑ i : Fin n, L_coord i ≤ Real.log (F.card : ℝ) := by
      have hsplit :
          ∑ i : Fin n, L_coord i =
            α * (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
              (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
                binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
            ∑ j : Fin k, w j *
              (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
                coupledPrefixMarg p (π j) i.1 i.2.le (v₁, v₂) *
                  binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂))) := by
        simp only [L_coord, Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
      rw [hsplit]
      have h0_le :
          ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
              binEnt (condZeroProb p i v₁ * condZeroProb p i v₂) ≤ Real.log (F.card : ℝ) := by
        rw [← hScard]
        exact le_trans (shannonEnt_union_indep_ge p hp_nonneg hp_sum)
          (shannonEnt_unionMarg_coupledPMF_le hSne hSuc hp_nonneg hp_sum hp_supp indepProtocol)
      have hj_le : ∀ j : Fin k,
          ∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
            coupledPrefixMarg p (π j) i.1 i.2.le (v₁, v₂) *
              binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)) ≤
            Real.log (F.card : ℝ) := by
        intro j
        rw [← hScard]
        exact le_trans (shannonEnt_union_coupledPMF_ge p hp_nonneg hp_sum (π j))
          (shannonEnt_unionMarg_coupledPMF_le hSne hSuc hp_nonneg hp_sum hp_supp (π j))
      calc
        α * (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
              (prefixMarg p i.1 i.2.le v₁ * prefixMarg p i.1 i.2.le v₂) *
                binEnt (condZeroProb p i v₁ * condZeroProb p i v₂)) +
          ∑ j : Fin k, w j *
            (∑ i : Fin n, ∑ v₁ : Fin i.1 → Bool, ∑ v₂ : Fin i.1 → Bool,
              coupledPrefixMarg p (π j) i.1 i.2.le (v₁, v₂) *
                binEnt ((π j).unionZeroKernel (condZeroProb p i v₁) (condZeroProb p i v₂)))
          ≤ α * Real.log (F.card : ℝ) + ∑ j : Fin k, w j * Real.log (F.card : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left h0_le hα)
              (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj_le j) (hw j))
        _ = (α + ∑ j : Fin k, w j) * Real.log (F.card : ℝ) := by
            rw [← Finset.sum_mul, add_mul]
        _ = Real.log (F.card : ℝ) := by rw [hsum, one_mul]
    linarith

/-- 有限混合上平方型正相关不等式（用于 `entropy_reduction_multi_example5_pmf`） -/
private lemma mixture_prod_ge_sq {N M : ℕ}
    (P : Fin N → ℝ) (lam : Fin M → ℝ) (Q : Fin M → Fin N → ℝ) (g : Fin N → ℝ)
    (hlam : ∀ u, 0 ≤ lam u) (hlam_sum : ∑ u, lam u = 1)
    (hmarg : ∀ a, ∑ u, lam u * Q u a = P a) :
    (∑ a, P a * g a) ^ 2 ≤
      ∑ u, lam u * ∑ a, ∑ b, (Q u a * Q u b) * (g a * g b) := by
  set a_u : Fin M → ℝ := fun u => ∑ a : Fin N, Q u a * g a
  set μ : ℝ := ∑ u : Fin M, lam u * a_u u
  have hμ : μ = ∑ a : Fin N, P a * g a := by
    simp only [μ, a_u, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfac : ∀ u : Fin M, lam u * (Q u a * g a) = (lam u * Q u a) * g a := fun _ => by ring
    simp_rw [hfac, ← Finset.sum_mul, hmarg]
  have hrhs :
      ∑ u : Fin M, lam u * ∑ a : Fin N, ∑ b : Fin N, (Q u a * Q u b) * (g a * g b) =
        ∑ u : Fin M, lam u * (a_u u) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    have hfac : ∀ a b : Fin N, (Q u a * Q u b) * (g a * g b) = (Q u a * g a) * (Q u b * g b) :=
      fun _ _ => by ring
    simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rfl
  rw [← hμ, hrhs]
  have hvar : 0 ≤ ∑ u : Fin M, lam u * (a_u u - μ) ^ 2 :=
    Finset.sum_nonneg fun u _ => mul_nonneg (hlam u) (sq_nonneg _)
  have hexpand :
      ∑ u : Fin M, lam u * (a_u u - μ) ^ 2 =
        (∑ u : Fin M, lam u * (a_u u) ^ 2) - μ ^ 2 := by
    have hterm : ∀ u : Fin M,
        lam u * (a_u u - μ) ^ 2 =
          lam u * (a_u u) ^ 2 - 2 * μ * (lam u * a_u u) + μ ^ 2 * lam u := fun _ => by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hlam_sum]
    change (∑ u, lam u * (a_u u) ^ 2) - 2 * μ * μ + μ ^ 2 * 1 =
      (∑ u, lam u * (a_u u) ^ 2) - μ ^ 2
    ring
  linarith

/-- 多协议 Example 5 测度级归约定理（支持一般 `m(P) > m` 分布不等式，不强制要求逐点分解） -/
theorem entropy_reduction_multi_example5_pmf {k : ℕ}
    (f ψ : Fin k → ℝ → ℝ) (α : ℝ) (w : Fin k → ℝ) (m : ℝ)
    (hf : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f j x ∧ f j x ≤ min x (1 - x))
    (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j) (hsum : α + ∑ j : Fin k, w j = 1) (hm : 0 < m)
    (hK : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f j x * f j y) ≥ ψ j x * ψ j y)
    (hP : ∀ (N : ℕ) (P X : Fin N → ℝ),
          (∀ a, 0 ≤ P a) → (∑ a, P a = 1) →
          (∀ a, X a ∈ Set.Icc (0 : ℝ) 1) →
          m < ∑ a, P a * X a →
          0 < ∑ a, P a * binEnt (X a) →
          ∑ a, P a * binEnt (X a) <
            α * (∑ a, ∑ b, P a * P b * binEnt (X a * X b)) +
              ∑ j : Fin k, w j * (∑ a, P a * ψ j (X a)) ^ 2) :
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : Fin n, (1 - m) * (F.card : ℝ) ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  refine entropy_reduction_general_protocols (fun j => example5Protocol (f j) (hf j))
    α w m hα hw hsum hm ?_
  intro N P X hPn hPsum hX hmean hEnt M lam Q hlam hlam_sum hQ _ hmarg
  refine lt_of_lt_of_le (hP N P X hPn hPsum hX hmean hEnt) ?_
  refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
  refine le_trans (mixture_prod_ge_sq P (lam j) (Q j) (fun a => ψ j (X a))
    (hlam j) (hlam_sum j) (hmarg j)) ?_
  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hlam j u)
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [example5Protocol_kernel]
  exact mul_le_mul_of_nonneg_left (hK j (X a) (hX a) (X b) (hX b))
    (mul_nonneg (hQ j u a) (hQ j u b))

/-- 多协议 Example 5 逐点 `(x, y)` 归约定理（支持 `k` 个条件 i.i.d. 协议与独立协议混合） -/
theorem entropy_reduction_multi_example5 {k : ℕ}
    (f ψ : Fin k → ℝ → ℝ) (α : ℝ) (w : Fin k → ℝ) (m : ℝ)
    (hf : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f j x ∧ f j x ≤ min x (1 - x))
    (hα : 0 ≤ α) (hw : ∀ j, 0 ≤ w j) (hsum : α + ∑ j : Fin k, w j = 1) (hm : 0 < m)
    (hK : ∀ j, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f j x * f j y) ≥ ψ j x * ψ j y)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          2 * m * (α * binEnt (x * y) + ∑ j : Fin k, w j * (ψ j x * ψ j y)) ≥
            x * binEnt y + y * binEnt x) :
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : Fin n, (1 - m) * (F.card : ℝ) ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  refine entropy_reduction_multi_example5_pmf f ψ α w m hf hα hw hsum hm hK ?_
  intro N P X hPn _ hX hmean hEnt
  -- 对逐点不等式 hM 关于 P ⊗ P 求和
  have hint :
      ∑ a : Fin N, ∑ b : Fin N,
        (P a * P b) * (X a * binEnt (X b) + X b * binEnt (X a)) ≤
      ∑ a : Fin N, ∑ b : Fin N,
        (P a * P b) * (2 * m * (α * binEnt (X a * X b) +
          ∑ j : Fin k, w j * (ψ j (X a) * ψ j (X b)))) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (hM (X a) (hX a) (X b) (hX b)) (mul_nonneg (hPn a) (hPn b))
  have hlhs_eq :
      ∑ a : Fin N, ∑ b : Fin N,
        (P a * P b) * (X a * binEnt (X b) + X b * binEnt (X a)) =
      2 * (∑ a : Fin N, P a * X a) * (∑ a : Fin N, P a * binEnt (X a)) := by
    have hsplit : ∀ a b : Fin N,
        (P a * P b) * (X a * binEnt (X b) + X b * binEnt (X a)) =
          (P a * X a) * (P b * binEnt (X b)) + (P a * binEnt (X a)) * (P b * X b) :=
      fun _ _ => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hrhs_eq :
      ∑ a : Fin N, ∑ b : Fin N,
        (P a * P b) * (2 * m * (α * binEnt (X a * X b) +
          ∑ j : Fin k, w j * (ψ j (X a) * ψ j (X b)))) =
      2 * m * (α * (∑ a : Fin N, ∑ b : Fin N, P a * P b * binEnt (X a * X b)) +
        ∑ j : Fin k, w j * (∑ a : Fin N, P a * ψ j (X a)) ^ 2) := by
    have h1 : ∀ a b : Fin N,
        (P a * P b) * (2 * m * (α * binEnt (X a * X b) +
          ∑ j : Fin k, w j * (ψ j (X a) * ψ j (X b)))) =
        2 * m * (α * (P a * P b * binEnt (X a * X b)) +
          ∑ j : Fin k, w j * ((P a * ψ j (X a)) * (P b * ψ j (X b)))) := by
      intro a b
      have hsumj :
          P a * P b * (2 * m * ∑ j : Fin k, w j * (ψ j (X a) * ψ j (X b))) =
          2 * m * ∑ j : Fin k, w j * ((P a * ψ j (X a)) * (P b * ψ j (X b))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [mul_add, mul_add, mul_add, hsumj]
      ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    congr 1
    rw [Finset.sum_comm]
    have hswap :
        ∑ a : Fin N, ∑ j : Fin k, w j * ((P a * ψ j (X a)) * ∑ b : Fin N, P b * ψ j (X b)) =
        ∑ j : Fin k, ∑ a : Fin N, w j * ((P a * ψ j (X a)) * ∑ b : Fin N, P b * ψ j (X b)) :=
      Finset.sum_comm
    have hinner : ∀ a : Fin N,
        ∑ b : Fin N, ∑ j : Fin k, w j * ((P a * ψ j (X a)) * (P b * ψ j (X b))) =
        ∑ j : Fin k, w j * ((P a * ψ j (X a)) * ∑ b : Fin N, P b * ψ j (X b)) := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    calc
      ∑ b : Fin N, ∑ a : Fin N, ∑ j : Fin k, w j * ((P a * ψ j (X a)) * (P b * ψ j (X b)))
        = ∑ a : Fin N, ∑ b : Fin N, ∑ j : Fin k, w j * ((P a * ψ j (X a)) * (P b * ψ j (X b))) :=
            Finset.sum_comm
      _ = ∑ a : Fin N, ∑ j : Fin k, w j * ((P a * ψ j (X a)) * ∑ b : Fin N, P b * ψ j (X b)) :=
            Finset.sum_congr rfl fun a _ => hinner a
      _ = ∑ j : Fin k, ∑ a : Fin N, w j * ((P a * ψ j (X a)) * ∑ b : Fin N, P b * ψ j (X b)) :=
            hswap
      _ = ∑ j : Fin k, w j * (∑ a : Fin N, P a * ψ j (X a)) ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  rw [hlhs_eq, hrhs_eq] at hint
  have hstrict :
      2 * m * (∑ a : Fin N, P a * binEnt (X a)) <
        2 * (∑ a : Fin N, P a * X a) * (∑ a : Fin N, P a * binEnt (X a)) := by
    nlinarith
  have hcomb :
      2 * m * (∑ a : Fin N, P a * binEnt (X a)) <
        2 * m * (α * (∑ a : Fin N, ∑ b : Fin N, P a * P b * binEnt (X a * X b)) +
          ∑ j : Fin k, w j * (∑ a : Fin N, P a * ψ j (X a)) ^ 2) :=
    lt_of_lt_of_le hstrict hint
  exact lt_of_mul_lt_mul_left hcomb (by linarith)

/-- 两协议主熵归约定理（独立协议 + Liu Example 5，直接支撑 Costa–Sadhu 2026 基线定理） -/
theorem entropy_reduction_example5
    (f ψ : ℝ → ℝ) (α β m : ℝ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x ∧ f x ≤ min x (1 - x))
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (hm : 0 < m)
    (hK : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          binEnt (x * y + f x * f y) ≥ ψ x * ψ y)
    (hM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          2 * m * (α * binEnt (x * y) + β * (ψ x * ψ y)) ≥ x * binEnt y + y * binEnt x) :
    ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
      (∃ A ∈ F, A.Nonempty) →
      ∃ x : Fin n, (1 - m) * (F.card : ℝ) ≤ ((F.filter fun A => x ∈ A).card : ℝ) := by
  refine entropy_reduction_multi_example5 (k := 1) (fun _ => f) (fun _ => ψ) α (fun _ => β) m
    (fun _ => hf) hα (fun _ => hβ) (by simpa using hαβ) hm (fun _ => hK) ?_
  intro x hx y hy
  simpa using hM x hx y hy

end Proposal4_UnionClosed
