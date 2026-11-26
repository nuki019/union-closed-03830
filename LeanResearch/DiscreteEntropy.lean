import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# 有限离散熵引擎（Discrete Entropy Engine）

本文件以纯有限求和（无测度论依赖）建立并闭集猜想熵方法所需的全部基础离散信息论工具：
1. 自然对数二元熵 `binEnt` 及其基本性质（对称性、非负性、最大值 `log 2`、严格凹性）。
2. 有限集合上的香农熵 `shannonEnt` 与均匀分布最大化性质（`shannonEnt_le_log_card`）。
3. 条件熵 `condEnt`、二元链式法则 `shannonEnt_prod` 及条件化减熵不等式 `condEnt_le_pushforward`。
4. 二元向量 `Fin n → Bool` 的前缀边缘分布 `prefixMarg`、条件零概率 `condZeroProb`、
   链式法则 `shannonEnt_chain_rule` 与按位或向量熵的条件化下界 `shannonEnt_union_ge_sum_pair_condEnt`。
-/

namespace Proposal4_UnionClosed

open scoped BigOperators

/-! ## 1. 二元熵函数 `binEnt` -/

/-- 自然对数底的二元熵函数：`H(x) = -(x log x + (1 - x) log (1 - x))` -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -(x * Real.log x + (1 - x) * Real.log (1 - x))

lemma binEnt_eq_negMulLog (x : ℝ) :
    binEnt x = Real.negMulLog x + Real.negMulLog (1 - x) := by
  simp only [binEnt, Real.negMulLog]
  ring

@[simp]
lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

@[simp]
lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp only [binEnt, sub_sub_cancel]
  ring

lemma binEnt_half : binEnt (1 / 2) = Real.log 2 := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [binEnt, h1, one_div, Real.log_inv]
  ring

lemma binEnt_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ binEnt x := by
  rw [binEnt_eq_negMulLog]
  exact add_nonneg (Real.negMulLog_nonneg h0 h1)
    (Real.negMulLog_nonneg (sub_nonneg.mpr h1) (sub_le_self 1 h0))

lemma binEnt_pos {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < binEnt x := by
  rw [binEnt]
  have h1' : 0 < 1 - x := sub_pos.mpr h1
  have h2' : 1 - x < 1 := sub_lt_self 1 h0
  have ha : x * Real.log x < 0 := Real.mul_log_neg h0 h1
  have hb : (1 - x) * Real.log (1 - x) < 0 := Real.mul_log_neg h1' h2'
  linarith

@[fun_prop]
lemma continuous_binEnt : Continuous binEnt := by
  have h : binEnt = fun x => Real.negMulLog x + Real.negMulLog (1 - x) :=
    funext binEnt_eq_negMulLog
  rw [h]
  exact Real.continuous_negMulLog.add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))

lemma concaveOn_binEnt : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  have h1 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    Real.concaveOn_negMulLog.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have h1x : 1 - x ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hx.2
    have h1y : 1 - y ∈ Set.Ici (0 : ℝ) := sub_nonneg.mpr hy.2
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]
      nlinarith
    dsimp only
    rw [hlin]
    exact Real.concaveOn_negMulLog.2 h1x h1y ha hb hab
  have heq : binEnt = fun x => Real.negMulLog x + Real.negMulLog (1 - x) :=
    funext binEnt_eq_negMulLog
  rw [heq]
  exact h1.add h2

lemma binEnt_le_log_two {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : binEnt x ≤ Real.log 2 := by
  have hhalf : (1 / 2 : ℝ) * Real.negMulLog x + (1 / 2 : ℝ) * Real.negMulLog (1 - x) ≤
      Real.negMulLog ((1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (1 - x)) := by
    simpa only [smul_eq_mul] using
      Real.concaveOn_negMulLog.2 h0 (sub_nonneg.mpr h1) (by norm_num) (by norm_num) (by norm_num)
  have hsimp : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * (1 - x) = 1 / 2 := by ring
  have hlog : Real.negMulLog (1 / 2) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]
    ring
  rw [hsimp, hlog] at hhalf
  rw [binEnt_eq_negMulLog]
  linarith

/-! ## 2. 有限离散香农熵 `shannonEnt` 与最大值定理 -/

/-- 有限集 `s` 上分布 `p` 的自然对数香农熵 `∑_{a ∈ s} (-p(a) log p(a))` -/
noncomputable def shannonEnt {α : Type*} (s : Finset α) (p : α → ℝ) : ℝ :=
  ∑ a ∈ s, Real.negMulLog (p a)

lemma shannonEnt_nonneg {α : Type*} {s : Finset α} {p : α → ℝ}
    (h0 : ∀ a ∈ s, 0 ≤ p a) (h1 : ∀ a ∈ s, p a ≤ 1) : 0 ≤ shannonEnt s p :=
  Finset.sum_nonneg fun a ha => Real.negMulLog_nonneg (h0 a ha) (h1 a ha)

lemma shannonEnt_congr {α : Type*} {s : Finset α} {p q : α → ℝ}
    (h : ∀ a ∈ s, p a = q a) : shannonEnt s p = shannonEnt s q :=
  Finset.sum_congr rfl fun a ha => by rw [h a ha]

lemma shannonEnt_subset {α : Type*} {s t : Finset α} {p : α → ℝ}
    (hst : s ⊆ t) (h0 : ∀ a ∈ t, a ∉ s → p a = 0) :
    shannonEnt t p = shannonEnt s p := by
  unfold shannonEnt
  exact (Finset.sum_subset hst fun a ha hna => by rw [h0 a ha hna, Real.negMulLog_zero]).symm

lemma shannonEnt_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    shannonEnt Finset.univ (p ∘ e) = shannonEnt Finset.univ p := by
  unfold shannonEnt
  exact Equiv.sum_comp e (fun b => Real.negMulLog (p b))

/-- Jensen 不等式：有限集 `s` 上任意概率分布的香农熵不超过 `log |s|` -/
theorem shannonEnt_le_log_card {α : Type*} {s : Finset α} {p : α → ℝ}
    (hs : s.Nonempty) (h0 : ∀ a ∈ s, 0 ≤ p a) (hsum : ∑ a ∈ s, p a = 1) :
    shannonEnt s p ≤ Real.log s.card := by
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hw_nonneg : ∀ a ∈ s, (0 : ℝ) ≤ (s.card : ℝ)⁻¹ := fun _ _ => inv_nonneg.mpr hcard_pos.le
  have hw_sum : ∑ _a ∈ s, (s.card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hj := Real.concaveOn_negMulLog.le_map_sum hw_nonneg hw_sum (fun a ha => h0 a ha)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [hsum, mul_one, Real.negMulLog, Real.log_inv] at hj
  have hmul : (s.card : ℝ)⁻¹ * shannonEnt s p ≤ (s.card : ℝ)⁻¹ * Real.log s.card := by
    unfold shannonEnt
    linarith
  exact le_of_mul_le_mul_left hmul (inv_pos.mpr hcard_pos)

/-- 若分布 `p` 支撑在非空有限集 `s` 内，则全空间上的香农熵不超过 `log |s|` -/
theorem shannonEnt_le_log_card_of_support {α : Type*} [Fintype α] {s : Finset α} {p : α → ℝ}
    (hs : s.Nonempty) (h0 : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    (hsupp : ∀ a, a ∉ s → p a = 0) :
    shannonEnt Finset.univ p ≤ Real.log s.card := by
  rw [shannonEnt_subset (Finset.subset_univ s) (fun a _ ha => hsupp a ha)]
  have hsum_s : ∑ a ∈ s, p a = 1 := by
    rw [← hsum]
    exact Finset.sum_subset (Finset.subset_univ s) (fun a _ ha => hsupp a ha)
  exact shannonEnt_le_log_card hs (fun a _ => h0 a) hsum_s

/-- 有限集 `s` 上的均匀概率质量函数 -/
noncomputable def unifPMF {α : Type*} [DecidableEq α] (s : Finset α) (a : α) : ℝ :=
  if a ∈ s then (s.card : ℝ)⁻¹ else 0

lemma unifPMF_nonneg {α : Type*} [DecidableEq α] (s : Finset α) (a : α) :
    0 ≤ unifPMF s a := by
  unfold unifPMF
  split_ifs
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

lemma unifPMF_eq_zero_of_not_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α} (ha : a ∉ s) :
    unifPMF s a = 0 := by
  simp [unifPMF, ha]

lemma sum_unifPMF {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    ∑ a ∈ s, unifPMF s a = 1 := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  calc
    ∑ a ∈ s, unifPMF s a = ∑ _a ∈ s, (s.card : ℝ)⁻¹ :=
      Finset.sum_congr rfl fun a ha => by simp [unifPMF, ha]
    _ = (s.card : ℝ) * (s.card : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 1 := mul_inv_cancel₀ hcard

lemma sum_univ_unifPMF {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    ∑ a : α, unifPMF s a = 1 := by
  rw [← sum_unifPMF hs]
  exact (Finset.sum_subset (Finset.subset_univ s)
    (fun a _ ha => unifPMF_eq_zero_of_not_mem ha)).symm

/-- 均匀分布达到最大熵 `log |s|` -/
theorem shannonEnt_unifPMF {α : Type*} [DecidableEq α] {s : Finset α} (hs : s.Nonempty) :
    shannonEnt s (unifPMF s) = Real.log s.card := by
  have hcard : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.card_pos.ne'
  unfold shannonEnt
  calc
    ∑ a ∈ s, Real.negMulLog (unifPMF s a)
        = ∑ _a ∈ s, Real.negMulLog (s.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun a ha => by simp [unifPMF, ha]
    _ = (s.card : ℝ) * (-((s.card : ℝ)⁻¹) * Real.log (s.card : ℝ)⁻¹) := by
          rw [Finset.sum_const, nsmul_eq_mul, Real.negMulLog]
    _ = Real.log s.card := by
          rw [Real.log_inv]
          field_simp [hcard]

theorem shannonEnt_univ_unifPMF {α : Type*} [Fintype α] [DecidableEq α] {s : Finset α}
    (hs : s.Nonempty) :
    shannonEnt Finset.univ (unifPMF s) = Real.log s.card := by
  rw [shannonEnt_subset (Finset.subset_univ s)
    (fun a _ ha => unifPMF_eq_zero_of_not_mem ha)]
  exact shannonEnt_unifPMF hs

/-! ## 3. 条件熵、链式法则与条件化减熵 -/

/-- 纤维分解恒等式：对任意非负权 `p`，总熵等于总质量熵加上归一化条件熵 -/
lemma sum_negMulLog_eq_add_cond {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) :
    ∑ a ∈ s, Real.negMulLog (p a) =
      Real.negMulLog (∑ a ∈ s, p a) +
        (∑ a ∈ s, p a) * ∑ a ∈ s, Real.negMulLog (p a / ∑ a' ∈ s, p a') := by
  set q := ∑ a ∈ s, p a
  by_cases hq : q = 0
  · have hzero : ∀ a ∈ s, p a = 0 := fun a ha =>
      (Finset.sum_eq_zero_iff_of_nonneg hp).mp hq a ha
    have hlhs : ∑ a ∈ s, Real.negMulLog (p a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hzero a ha, Real.negMulLog_zero]
    rw [hlhs, hq, Real.negMulLog_zero, zero_mul, add_zero]
  · have hterm : ∀ a ∈ s, Real.negMulLog (p a) =
        (p a / q) * Real.negMulLog q + q * Real.negMulLog (p a / q) := by
      intro a _
      have hmul : q * (p a / q) = p a := mul_div_cancel₀ (p a) hq
      conv_lhs => rw [← hmul]
      exact Real.negMulLog_mul q (p a / q)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      ← Finset.sum_div]
    simp only [q]
    rw [div_self hq, one_mul]

/-- 条件熵 `H(B | A)`，定义在有限乘积集 `s ×ˢ t` 上 -/
noncomputable def condEnt {α β : Type*} (s : Finset α) (t : Finset β) (p : α × β → ℝ) : ℝ :=
  ∑ a ∈ s, (∑ b ∈ t, p (a, b)) * ∑ b ∈ t, Real.negMulLog (p (a, b) / ∑ b' ∈ t, p (a, b'))

lemma condEnt_nonneg {α β : Type*} (s : Finset α) (t : Finset β) (p : α × β → ℝ)
    (hp : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ p (a, b)) :
    0 ≤ condEnt s t p := by
  refine Finset.sum_nonneg fun a ha => ?_
  set w := ∑ b ∈ t, p (a, b)
  have hw : 0 ≤ w := Finset.sum_nonneg fun b hb => hp a ha b hb
  refine mul_nonneg hw (Finset.sum_nonneg fun b hb => ?_)
  have hpab : 0 ≤ p (a, b) := hp a ha b hb
  have hle : p (a, b) ≤ w := Finset.single_le_sum (fun b' hb' => hp a ha b' hb') hb
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hwpos : 0 < w := lt_of_le_of_ne hw (Ne.symm hw0)
    exact Real.negMulLog_nonneg (div_nonneg hpab hw) ((div_le_one hwpos).mpr hle)

/-- 二元乘积上的链式法则：`H(A, B) = H(A) + H(B | A)` -/
theorem shannonEnt_prod {α β : Type*} (s : Finset α) (t : Finset β) (p : α × β → ℝ)
    (hp : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ p (a, b)) :
    shannonEnt (s ×ˢ t) p =
      shannonEnt s (fun a => ∑ b ∈ t, p (a, b)) + condEnt s t p := by
  unfold shannonEnt condEnt
  rw [Finset.sum_product, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  exact sum_negMulLog_eq_add_cond t (fun b => p (a, b)) (fun b hb => hp a ha b hb)

theorem shannonEnt_univ_prod {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ)
    (hp : ∀ ab, 0 ≤ p ab) :
    shannonEnt Finset.univ p =
      shannonEnt Finset.univ (fun a => ∑ b : β, p (a, b)) +
        condEnt Finset.univ Finset.univ p := by
  have huniv : (Finset.univ : Finset (α × β)) = Finset.univ ×ˢ Finset.univ := rfl
  rw [huniv]
  exact shannonEnt_prod Finset.univ Finset.univ p (fun a _ b _ => hp (a, b))

/-- 有限前推（边缘化）分布 -/
noncomputable def pushforward {α β : Type*} [DecidableEq β]
    (s : Finset α) (g : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ s.filter (fun a => g a = b), p a

lemma pushforward_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {g : α → β} {p : α → ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (b : β) : 0 ≤ pushforward s g p b :=
  Finset.sum_nonneg fun a ha => hp a (Finset.mem_filter.mp ha).1

lemma sum_pushforward {α β : Type*} [DecidableEq β] {s : Finset α} {u : Finset β}
    {g : α → β} (hg : ∀ a ∈ s, g a ∈ u) (p : α → ℝ) :
    ∑ b ∈ u, pushforward s g p b = ∑ a ∈ s, p a := by
  unfold pushforward
  exact Finset.sum_fiberwise_of_maps_to hg p

/-- 条件化减熵（数据处理不等式）：`H(B | A) ≤ H(B | g(A))` -/
theorem condEnt_le_pushforward {α β γ : Type*} [DecidableEq γ]
    (s : Finset α) (t : Finset β) (u : Finset γ)
    (g : α → γ) (hg : ∀ a ∈ s, g a ∈ u)
    (p : α × β → ℝ) (hp : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ p (a, b)) :
    condEnt s t p ≤
      condEnt u t (fun cb => ∑ a ∈ s.filter (fun a => g a = cb.1), p (a, cb.2)) := by
  unfold condEnt
  rw [← Finset.sum_fiberwise_of_maps_to hg]
  refine Finset.sum_le_sum fun c _ => ?_
  set F := s.filter (fun a => g a = c)
  set w : α → ℝ := fun a => ∑ b ∈ t, p (a, b)
  set W : ℝ := ∑ b ∈ t, ∑ a ∈ F, p (a, b)
  have hW_eq : W = ∑ a ∈ F, w a := by
    simpa only [W, w] using Finset.sum_comm
  have hw_nonneg : ∀ a ∈ F, 0 ≤ w a := fun a ha =>
    Finset.sum_nonneg fun b hb => hp a (Finset.mem_filter.mp ha).1 b hb
  have hW_nonneg : 0 ≤ W := by
    rw [hW_eq]
    exact Finset.sum_nonneg hw_nonneg
  by_cases hW0 : W = 0
  · have hwa0 : ∀ a ∈ F, w a = 0 := fun a ha =>
      (Finset.sum_eq_zero_iff_of_nonneg hw_nonneg).mp (hW_eq.symm.trans hW0) a ha
    have hlhs : ∑ a ∈ F, w a * ∑ b ∈ t, Real.negMulLog (p (a, b) / w a) = 0 :=
      Finset.sum_eq_zero fun a ha => by rw [hwa0 a ha, zero_mul]
    rw [hlhs, hW0, zero_mul]
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nonneg (Ne.symm hW0)
    -- 交换求和后逐个 b ∈ t 应用 negMulLog 的凹性（Jensen 不等式）
    have hlhs_comm :
        ∑ a ∈ F, w a * ∑ b ∈ t, Real.negMulLog (p (a, b) / w a) =
          ∑ b ∈ t, ∑ a ∈ F, w a * Real.negMulLog (p (a, b) / w a) := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    rw [hlhs_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hlam_nonneg : ∀ a ∈ F, 0 ≤ w a / W := fun a ha => div_nonneg (hw_nonneg a ha) hW_nonneg
    have hlam_sum : ∑ a ∈ F, w a / W = 1 := by
      rw [← Finset.sum_div, ← hW_eq, div_self hW0]
    have hpt_nonneg : ∀ a ∈ F, 0 ≤ p (a, b) / w a := fun a ha =>
      div_nonneg (hp a (Finset.mem_filter.mp ha).1 b hb) (hw_nonneg a ha)
    have hj := Real.concaveOn_negMulLog.le_map_sum hlam_nonneg hlam_sum hpt_nonneg
    have havg : ∑ a ∈ F, (w a / W) • (p (a, b) / w a) = (∑ a ∈ F, p (a, b)) / W := by
      simp only [smul_eq_mul]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a ha => ?_
      by_cases hwa : w a = 0
      · have hpab0 : p (a, b) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun b' hb' =>
            hp a (Finset.mem_filter.mp ha).1 b' hb')).mp hwa b hb
        simp [hwa, hpab0]
      · field_simp [hwa, hW0]
    rw [havg] at hj
    have hmul := mul_le_mul_of_nonneg_left hj hW_nonneg
    rw [Finset.mul_sum] at hmul
    have hlhs_eq :
        ∑ a ∈ F, W * ((w a / W) • Real.negMulLog (p (a, b) / w a)) =
          ∑ a ∈ F, w a * Real.negMulLog (p (a, b) / w a) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [smul_eq_mul]
      field_simp [hW0]
    simpa only [hlhs_eq] using hmul

/-- 布尔值目标的条件熵化简为条件零概率的二元熵期望 -/
lemma condEnt_bool {α : Type*} (s : Finset α) (p : α × Bool → ℝ) :
    condEnt s Finset.univ p =
      ∑ a ∈ s, (p (a, false) + p (a, true)) *
        binEnt (p (a, false) / (p (a, false) + p (a, true))) := by
  unfold condEnt
  refine Finset.sum_congr rfl fun a _ => ?_
  have hsum : ∑ b : Bool, p (a, b) = p (a, false) + p (a, true) := by
    rw [Fintype.sum_bool, add_comm]
  rw [hsum]
  set w := p (a, false) + p (a, true)
  by_cases hw : w = 0
  · simp [hw]
  · have h1sub : 1 - p (a, false) / w = p (a, true) / w := by
      have : w - p (a, false) = p (a, true) := by simp [w]
      rw [one_sub_div hw, this]
    rw [Fintype.sum_bool, binEnt_eq_negMulLog, h1sub, add_comm]

/-! ## 4. 二元向量的前缀边缘分布与链式法则 -/

/-- 截断向量 `x : Fin n → α` 的前 `k` 个坐标 -/
def prefixVec {α : Type*} {n k : ℕ} (hk : k ≤ n) (x : Fin n → α) : Fin k → α :=
  fun j => x ⟨j.1, lt_of_lt_of_le j.2 hk⟩

@[simp]
lemma prefixVec_self {α : Type*} {n : ℕ} (x : Fin n → α) :
    prefixVec (le_refl n) x = x := by
  funext j
  rfl

lemma prefixVec_comp {α : Type*} {m k n : ℕ} (hmk : m ≤ k) (hkn : k ≤ n) (x : Fin n → α) :
    prefixVec hmk (prefixVec hkn x) = prefixVec (le_trans hmk hkn) x := by
  funext j
  rfl

lemma prefixVec_snoc_eq {α : Type*} {n k : ℕ} (hk : k < n) (x : Fin n → α) :
    prefixVec (Nat.succ_le_of_lt hk) x =
      Fin.snoc (prefixVec (le_of_lt hk) x) (x ⟨k, hk⟩) := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp [prefixVec, Fin.snoc_last]
  · intro i
    simp [prefixVec, Fin.snoc_castSucc]

/-- `(Fin k → α) × α ≃ (Fin (k + 1) → α)` 的尾部拼接等价 -/
def snocEquiv (α : Type*) (k : ℕ) : ((Fin k → α) × α) ≃ (Fin (k + 1) → α) where
  toFun vb := Fin.snoc vb.1 vb.2
  invFun w := (Fin.init w, w (Fin.last k))
  left_inv vb := by
    ext j
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  right_inv w := Fin.snoc_init_self w

lemma prefixVec_succ_eq_snoc_iff {α : Type*} {n k : ℕ} (hk : k < n)
    (x : Fin n → α) (v : Fin k → α) (b : α) :
    prefixVec (Nat.succ_le_of_lt hk) x = Fin.snoc v b ↔
      prefixVec (le_of_lt hk) x = v ∧ x ⟨k, hk⟩ = b := by
  rw [prefixVec_snoc_eq hk x]
  constructor
  · intro h
    have h1 : Fin.init (Fin.snoc (prefixVec (le_of_lt hk) x) (x ⟨k, hk⟩)) =
        Fin.init (Fin.snoc v b) :=
      congrArg (fun f : Fin (k + 1) → α => Fin.init f) h
    have h2 := congrFun h (Fin.last k)
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- `p : (Fin n → Bool) → ℝ` 在前 `k` 个坐标上的边缘分布 -/
noncomputable def prefixMarg {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (k : ℕ) (hk : k ≤ n) (v : Fin k → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = v), p x

/-- 给定前 `i` 位前缀 `v` 时，第 `i` 位取 `false`（即 0）的条件概率 -/
noncomputable def condZeroProb {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (i : Fin n) (v : Fin i.1 → Bool) : ℝ :=
  prefixMarg p (i.1 + 1) i.2 (Fin.snoc v false) / prefixMarg p i.1 i.2.le v

lemma prefixMarg_nonneg {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (k : ℕ) (hk : k ≤ n) (v : Fin k → Bool) :
    0 ≤ prefixMarg p k hk v :=
  Finset.sum_nonneg fun x _ => hp x

lemma sum_prefixMarg {n : ℕ} (p : (Fin n → Bool) → ℝ) (k : ℕ) (hk : k ≤ n) :
    ∑ v : Fin k → Bool, prefixMarg p k hk v = ∑ x : Fin n → Bool, p x := by
  unfold prefixMarg
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

lemma prefixMarg_zero {n : ℕ} (p : (Fin n → Bool) → ℝ) (v : Fin 0 → Bool) :
    prefixMarg p 0 (Nat.zero_le n) v = ∑ x : Fin n → Bool, p x := by
  unfold prefixMarg
  have hfilt : Finset.univ.filter (fun x : Fin n → Bool => prefixVec (Nat.zero_le n) x = v) =
      Finset.univ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (funext fun j => Fin.elim0 j)
  rw [hfilt]

lemma prefixMarg_self {n : ℕ} (p : (Fin n → Bool) → ℝ) (x : Fin n → Bool) :
    prefixMarg p n (le_refl n) x = p x := by
  unfold prefixMarg
  have hfilt : Finset.univ.filter (fun y : Fin n → Bool => prefixVec (le_refl n) y = x) = {x} := by
    ext y
    simp [prefixVec_self]
  rw [hfilt, Finset.sum_singleton]

lemma prefixMarg_succ_sum {n : ℕ} (p : (Fin n → Bool) → ℝ) {k : ℕ} (hk : k < n)
    (v : Fin k → Bool) :
    ∑ b : Bool, prefixMarg p (k + 1) hk (Fin.snoc v b) = prefixMarg p k hk.le v := by
  unfold prefixMarg
  have h1 : ∀ b : Bool,
      Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk x = Fin.snoc v b) =
        (Finset.univ.filter (fun x : Fin n → Bool => prefixVec hk.le x = v)).filter
          (fun x => x ⟨k, hk⟩ = b) := by
    intro b
    ext x
    simp [prefixVec_succ_eq_snoc_iff hk]
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

lemma prefixMarg_succ_add {n : ℕ} (p : (Fin n → Bool) → ℝ) {k : ℕ} (hk : k < n)
    (v : Fin k → Bool) :
    prefixMarg p (k + 1) hk (Fin.snoc v false) + prefixMarg p (k + 1) hk (Fin.snoc v true) =
      prefixMarg p k hk.le v := by
  rw [← prefixMarg_succ_sum p hk v, Fintype.sum_bool, add_comm]

lemma condZeroProb_mem_Icc {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin n) (v : Fin i.1 → Bool) :
    condZeroProb p i v ∈ Set.Icc (0 : ℝ) 1 := by
  unfold condZeroProb
  set a := prefixMarg p (i.1 + 1) i.2 (Fin.snoc v false)
  set b := prefixMarg p (i.1 + 1) i.2 (Fin.snoc v true)
  set w := prefixMarg p i.1 i.2.le v
  have ha : 0 ≤ a := prefixMarg_nonneg hp _ _ _
  have hb : 0 ≤ b := prefixMarg_nonneg hp _ _ _
  have hab : a + b = w := prefixMarg_succ_add p i.2 v
  have hw : 0 ≤ w := by linarith
  refine ⟨div_nonneg ha hw, ?_⟩
  by_cases hw0 : w = 0
  · simp [hw0]
  · rw [div_le_one (lt_of_le_of_ne hw (Ne.symm hw0))]
    linarith

lemma prefixMarg_mul_condZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin n) (v : Fin i.1 → Bool) :
    prefixMarg p i.1 i.2.le v * condZeroProb p i v =
      prefixMarg p (i.1 + 1) i.2 (Fin.snoc v false) := by
  unfold condZeroProb
  set a := prefixMarg p (i.1 + 1) i.2 (Fin.snoc v false)
  set b := prefixMarg p (i.1 + 1) i.2 (Fin.snoc v true)
  set w := prefixMarg p i.1 i.2.le v
  have ha : 0 ≤ a := prefixMarg_nonneg hp _ _ _
  have hb : 0 ≤ b := prefixMarg_nonneg hp _ _ _
  have hab : a + b = w := prefixMarg_succ_add p i.2 v
  by_cases hw0 : w = 0
  · have ha0 : a = 0 := by linarith
    rw [hw0, ha0, zero_mul]
  · exact mul_div_cancel₀ a hw0

lemma prefixMarg_mul_one_sub_condZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin n) (v : Fin i.1 → Bool) :
    prefixMarg p i.1 i.2.le v * (1 - condZeroProb p i v) =
      prefixMarg p (i.1 + 1) i.2 (Fin.snoc v true) := by
  have h1 := prefixMarg_mul_condZeroProb hp i v
  have h2 := prefixMarg_succ_add p i.2 v
  linarith

lemma prefixMarg_mul_condBitProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin n) (v : Fin i.1 → Bool) (b : Bool) :
    prefixMarg p i.1 i.2.le v * (if b then 1 - condZeroProb p i v else condZeroProb p i v) =
      prefixMarg p (i.1 + 1) i.2 (Fin.snoc v b) := by
  cases b
  · simpa using prefixMarg_mul_condZeroProb hp i v
  · simpa using prefixMarg_mul_one_sub_condZeroProb hp i v

/-- 第 `i` 位条件零概率的期望等于第 `i` 位为 `false` 的边缘概率 -/
lemma sum_prefixMarg_mul_condZeroProb {n : ℕ} {p : (Fin n → Bool) → ℝ} (hp : ∀ x, 0 ≤ p x)
    (i : Fin n) :
    ∑ v : Fin i.1 → Bool, prefixMarg p i.1 i.2.le v * condZeroProb p i v =
      ∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool => x i = false), p x := by
  simp_rw [prefixMarg_mul_condZeroProb hp i]
  unfold prefixMarg
  have h1 : ∀ v : Fin i.1 → Bool,
      Finset.univ.filter (fun x : Fin n → Bool => prefixVec i.2 x = Fin.snoc v false) =
        (Finset.univ.filter (fun x : Fin n → Bool => x i = false)).filter
          (fun x => prefixVec i.2.le x = v) := by
    intro v
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixVec_succ_eq_snoc_iff i.2]
    exact and_comm
  simp_rw [h1]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

/-- 一步链式法则：前缀长度从 `k` 增加到 `k + 1` 时，熵恰好增加第 `k` 位的条件二元熵 -/
lemma shannonEnt_prefixMarg_succ {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) {k : ℕ} (hk : k < n) :
    shannonEnt Finset.univ (prefixMarg p (k + 1) hk) =
      shannonEnt Finset.univ (prefixMarg p k hk.le) +
        ∑ v : Fin k → Bool,
          prefixMarg p k hk.le v * binEnt (condZeroProb p ⟨k, hk⟩ v) := by
  have heq : shannonEnt Finset.univ (prefixMarg p (k + 1) hk) =
      shannonEnt Finset.univ (fun vb : (Fin k → Bool) × Bool =>
        prefixMarg p (k + 1) hk (Fin.snoc vb.1 vb.2)) :=
    (shannonEnt_equiv (snocEquiv Bool k) (prefixMarg p (k + 1) hk)).symm
  rw [heq, shannonEnt_univ_prod _ (fun _ => prefixMarg_nonneg hp _ _ _)]
  have hmarg : (fun v : Fin k → Bool => ∑ b : Bool, prefixMarg p (k + 1) hk (Fin.snoc v b)) =
      prefixMarg p k hk.le :=
    funext fun v => prefixMarg_succ_sum p hk v
  rw [hmarg, condEnt_bool Finset.univ]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [prefixMarg_succ_add p hk v]
  rfl

/-- 二元向量的香农熵链式法则：`H(X) = ∑_{i=0}^{n-1} E[H(X_i | X_{<i})]` -/
theorem shannonEnt_chain_rule {n : ℕ} (p : (Fin n → Bool) → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hsum : ∑ x : Fin n → Bool, p x = 1) :
    shannonEnt Finset.univ p =
      ∑ i : Fin n, ∑ v : Fin i.1 → Bool,
        prefixMarg p i.1 i.2.le v * binEnt (condZeroProb p i v) := by
  suffices h : ∀ k (hk : k ≤ n),
      shannonEnt Finset.univ (prefixMarg p k hk) =
        ∑ i : Fin k, ∑ v : Fin i.1 → Bool,
          prefixMarg p i.1 (lt_of_lt_of_le i.2 hk).le v *
            binEnt (condZeroProb p ⟨i.1, lt_of_lt_of_le i.2 hk⟩ v) by
    have hn := h n (le_refl n)
    have hself : prefixMarg p n (le_refl n) = p := funext (prefixMarg_self p)
    rw [hself] at hn
    exact hn
  intro k
  induction k with
  | zero =>
    intro hk
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    unfold shannonEnt
    rw [Fintype.sum_unique]
    rw [prefixMarg_zero, hsum, Real.negMulLog_one]
  | succ k ih =>
    intro hk
    have hklt : k < n := hk
    rw [shannonEnt_prefixMarg_succ p hp hklt, ih hklt.le, Fin.sum_univ_castSucc]
    rfl

/-- 按位或运算（对应集合并） -/
def vecOr {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i => x i || y i

lemma prefixVec_vecOr {n k : ℕ} (hk : k ≤ n) (x y : Fin n → Bool) :
    prefixVec hk (vecOr x y) = vecOr (prefixVec hk x) (prefixVec hk y) := by
  funext j
  rfl

/-- 联合分布 `q` 在按位或映射 `(X, Y) ↦ X ∨ Y` 下的前推分布 -/
noncomputable def unionMarg {n : ℕ} (q : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (z : Fin n → Bool) : ℝ :=
  ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
    vecOr xy.1 xy.2 = z), q xy

lemma unionMarg_nonneg {n : ℕ} {q : (Fin n → Bool) × (Fin n → Bool) → ℝ}
    (hq : ∀ xy, 0 ≤ q xy) (z : Fin n → Bool) :
    0 ≤ unionMarg q z :=
  Finset.sum_nonneg fun xy _ => hq xy

lemma sum_unionMarg {n : ℕ} (q : (Fin n → Bool) × (Fin n → Bool) → ℝ) :
    ∑ z : Fin n → Bool, unionMarg q z = ∑ xy : (Fin n → Bool) × (Fin n → Bool), q xy := by
  unfold unionMarg
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) q

/-- 按位或向量的熵链式下界：`∑_i H(Z_i | X_{<i}, Y_{<i}) ≤ H(X ∨ Y)` -/
theorem shannonEnt_union_ge_sum_pair_condEnt {n : ℕ}
    (q : (Fin n → Bool) × (Fin n → Bool) → ℝ)
    (hq : ∀ xy, 0 ≤ q xy) (hsum : ∑ xy, q xy = 1) :
    ∑ i : Fin n,
      condEnt (Finset.univ : Finset ((Fin i.1 → Bool) × (Fin i.1 → Bool)))
        (Finset.univ : Finset Bool)
        (fun pvb => ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          prefixVec i.2.le xy.1 = pvb.1.1 ∧ prefixVec i.2.le xy.2 = pvb.1.2 ∧
          (xy.1 i || xy.2 i) = pvb.2), q xy)
    ≤ shannonEnt Finset.univ (unionMarg q) := by
  have hunion_nonneg : ∀ z, 0 ≤ unionMarg q z := unionMarg_nonneg hq
  have hunion_sum : ∑ z, unionMarg q z = 1 := by rw [sum_unionMarg, hsum]
  rw [shannonEnt_chain_rule (unionMarg q) hunion_nonneg hunion_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  -- 将目标右侧写成 (Z_{<i}, Z_i) 的条件熵
  set pPair : ((Fin i.1 → Bool) × (Fin i.1 → Bool)) × Bool → ℝ :=
    fun pvb => ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
      prefixVec i.2.le xy.1 = pvb.1.1 ∧ prefixVec i.2.le xy.2 = pvb.1.2 ∧
      (xy.1 i || xy.2 i) = pvb.2), q xy
  have hpPair_nonneg : ∀ a ∈ (Finset.univ : Finset ((Fin i.1 → Bool) × (Fin i.1 → Bool))),
      ∀ b ∈ (Finset.univ : Finset Bool), 0 ≤ pPair (a, b) :=
    fun _ _ _ _ => Finset.sum_nonneg fun xy _ => hq xy
  have hpush := condEnt_le_pushforward
    (Finset.univ : Finset ((Fin i.1 → Bool) × (Fin i.1 → Bool)))
    (Finset.univ : Finset Bool)
    (Finset.univ : Finset (Fin i.1 → Bool))
    (fun vv => vecOr vv.1 vv.2)
    (fun _ _ => Finset.mem_univ _)
    pPair hpPair_nonneg
  -- 证明前推分布恰好等于 (Z_{<i}, Z_i) 的联合分布
  have hpush_eq :
      (fun zb : (Fin i.1 → Bool) × Bool =>
        ∑ vv ∈ Finset.univ.filter (fun vv : (Fin i.1 → Bool) × (Fin i.1 → Bool) =>
          vecOr vv.1 vv.2 = zb.1), pPair (vv, zb.2)) =
      (fun zb : (Fin i.1 → Bool) × Bool =>
        prefixMarg (unionMarg q) (i.1 + 1) i.2 (Fin.snoc zb.1 zb.2)) := by
    funext ⟨w, b⟩
    -- 两侧都是满足 prefixVec (x ∨ y) = w ∧ (x i || y i) = b 的 xy 之和
    have hL :
        ∑ vv ∈ Finset.univ.filter (fun vv : (Fin i.1 → Bool) × (Fin i.1 → Bool) =>
          vecOr vv.1 vv.2 = w), pPair (vv, b) =
        ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          vecOr (prefixVec i.2.le xy.1) (prefixVec i.2.le xy.2) = w ∧
          (xy.1 i || xy.2 i) = b), q xy := by
      simp only [pPair]
      have hfilt : ∀ vv : (Fin i.1 → Bool) × (Fin i.1 → Bool),
          vv ∈ Finset.univ.filter (fun vv : (Fin i.1 → Bool) × (Fin i.1 → Bool) =>
            vecOr vv.1 vv.2 = w) →
          Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
            prefixVec i.2.le xy.1 = vv.1 ∧ prefixVec i.2.le xy.2 = vv.2 ∧
            (xy.1 i || xy.2 i) = b) =
          (Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
            vecOr (prefixVec i.2.le xy.1) (prefixVec i.2.le xy.2) = w ∧
            (xy.1 i || xy.2 i) = b)).filter
            (fun xy => (prefixVec i.2.le xy.1, prefixVec i.2.le xy.2) = vv) := by
        intro vv hvv
        rcases vv with ⟨v1, v2⟩
        have hvv' : vecOr v1 v2 = w := (Finset.mem_filter.mp hvv).2
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨by rw [h1, h2, hvv'], h3⟩, h1, h2⟩
        · rintro ⟨⟨_, h3⟩, h1, h2⟩
          exact ⟨h1, h2, h3⟩
      rw [Finset.sum_congr rfl fun vv hvv => by rw [hfilt vv hvv]]
      exact Finset.sum_fiberwise_of_maps_to
        (fun xy hxy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hxy).2.1⟩) q
    have hR :
        prefixMarg (unionMarg q) (i.1 + 1) i.2 (Fin.snoc w b) =
        ∑ xy ∈ Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
          vecOr (prefixVec i.2.le xy.1) (prefixVec i.2.le xy.2) = w ∧
          (xy.1 i || xy.2 i) = b), q xy := by
      unfold prefixMarg unionMarg
      have hfilt : ∀ z : Fin n → Bool,
          z ∈ Finset.univ.filter (fun z : Fin n → Bool => prefixVec i.2 z = Fin.snoc w b) →
          Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
            vecOr xy.1 xy.2 = z) =
          (Finset.univ.filter (fun xy : (Fin n → Bool) × (Fin n → Bool) =>
            vecOr (prefixVec i.2.le xy.1) (prefixVec i.2.le xy.2) = w ∧
            (xy.1 i || xy.2 i) = b)).filter (fun xy => vecOr xy.1 xy.2 = z) := by
        intro z hz
        have hz' : prefixVec i.2.le z = w ∧ z i = b :=
          (prefixVec_succ_eq_snoc_iff i.2 z w b).mp (Finset.mem_filter.mp hz).2
        ext xy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hxy
          refine ⟨⟨?_, ?_⟩, hxy⟩
          · rw [← prefixVec_vecOr, hxy, hz'.1]
          · change (vecOr xy.1 xy.2) i = b
            rw [hxy, hz'.2]
        · exact And.right
      rw [Finset.sum_congr rfl fun z hz => by rw [hfilt z hz]]
      refine Finset.sum_fiberwise_of_maps_to ?_ q
      intro xy hxy
      have hxy' := (Finset.mem_filter.mp hxy).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [prefixVec_succ_eq_snoc_iff i.2, prefixVec_vecOr]
      exact hxy'
    rw [hL, hR]
  rw [hpush_eq] at hpush
  refine le_trans hpush ?_
  rw [condEnt_bool Finset.univ]
  refine le_of_eq (Finset.sum_congr rfl fun w _ => ?_)
  rw [prefixMarg_succ_add (unionMarg q) i.2 w]
  rfl

end Proposal4_UnionClosed
