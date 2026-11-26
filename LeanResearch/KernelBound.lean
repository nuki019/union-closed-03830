import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Costa–Sadhu 核乘积不等式与混合不等式解析归约

本文件以零 `sorry`、零 `native_decide`、零自定义公理且不使用无穷级数的方式，形式化证明
Costa–Sadhu (arXiv:2610.02295) 第 4 节与第 6 节的全部解析核心：
1. 核乘积不等式 `kernel_bound_tuned`（Lemma 6.1），含 `lem_entropy_one_var`、
   `lem_M_strictAnti` 与 `(3,3)` 双变量精确 Bernstein 多项式证书 `lem_bernstein_tuned`；
2. 辅助函数 `G_fun`、`W0_fun` 的严格单调性、凹凸性与差分上界；
3. 两条一维全局不等式在 `(0, 1/1000]` 与 `[8, ∞)` 上的解析尾部证明；
4. 混合不等式解析归约定理 `mixture_from_compact`（Lemma 6.2 Cases 1–3）。
-/

namespace Proposal4_UnionClosed

noncomputable section

/-- 二元香农熵（自然对数），与 `DiscreteEntropy.binEnt` 定义一致 -/
def H_bin (x : ℝ) : ℝ := -(x * Real.log x + (1 - x) * Real.log (1 - x))

/-- 二元香农熵的一阶导数在 `(0, 1)` 上的显式表达式 -/
def H_bin_deriv (x : ℝ) : ℝ := Real.log (1 - x) - Real.log x

/-- 调优耦合参数 `ℓ₀ = 1409 / 2000` -/
def ell0 : ℝ := 1409 / 2000

/-- 调优耦合平方参数 `τ₀ = ℓ₀² = 1985281 / 4000000` -/
def tau0 : ℝ := ell0 ^ 2

/-- Example 5 耦合核函数 `r_{ℓ₀}(x, y) = x y (1 + τ₀ (1 - x)(1 - y))` -/
def rTuned (x y : ℝ) : ℝ := x * y * (1 + tau0 * (1 - x) * (1 - y))

/-- 核函数对角线 `g_{ℓ₀}(x) = r_{ℓ₀}(x, x)` -/
def gTuned (x : ℝ) : ℝ := rTuned x x

/-- 目标基线参数 `m₀ = 2468459 / 4000000`（对应 `1 - m₀ = 0.38288525`） -/
def m0 : ℝ := 2468459 / 4000000

/-- 独立协议混合权重 `α₀` -/
def alpha0 : ℝ := 8102221 / 10000000

/-- Example 5 协议混合权重 `β₀ = 1 - α₀` -/
def beta0 : ℝ := 1897779 / 10000000

/-- 对数坐标熵函数 `G(u) = e^u H(e^{-u})` -/
def G_fun (u : ℝ) : ℝ :=
  if u = 0 then 0 else Real.exp u * H_bin (Real.exp (-u))

/-- 对数坐标对角线核熵函数 `W₀(u) = e^{2u} H(g_{ℓ₀}(e^{-u}))` -/
def W0_fun (u : ℝ) : ℝ :=
  if u = 0 then 0 else Real.exp (2 * u) * H_bin (gTuned (Real.exp (-u)))

/-- 混合不等式对数坐标目标函数 `F₀(s, σ)` -/
def F0_fun (m α β s σ : ℝ) : ℝ :=
  α * G_fun (s + σ) - (G_fun s + G_fun σ) / (2 * m) + β * Real.sqrt (W0_fun s * W0_fun σ)

/-! ### 1. `H_bin`、`rTuned`、`gTuned` 的基础性质 -/

lemma tau0_eq : tau0 = 1985281 / 4000000 := by
  norm_num [tau0, ell0]

lemma tau0_pos : 0 < tau0 := by
  norm_num [tau0, ell0]

lemma tau0_lt_one : tau0 < 1 := by
  norm_num [tau0, ell0]

lemma rTuned_eq_add_mul (x y : ℝ) :
    rTuned x y = x * y + (ell0 * x * (1 - x)) * (ell0 * y * (1 - y)) := by
  simp only [rTuned, tau0]
  ring

lemma ell0_f_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ ell0 * x * (1 - x) ∧ ell0 * x * (1 - x) ≤ min x (1 - x) := by
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 ≤ 1 - x := by linarith
  have hell0 : 0 ≤ ell0 := by norm_num [ell0]
  have hell1 : ell0 ≤ 1 := by norm_num [ell0]
  refine ⟨by positivity, le_min ?_ ?_⟩
  · have h1 : ell0 * (1 - x) ≤ 1 := by nlinarith
    nlinarith
  · have h2 : ell0 * x ≤ 1 := by nlinarith
    nlinarith

lemma rTuned_symm (x y : ℝ) : rTuned x y = rTuned y x := by
  simp only [rTuned]
  ring

lemma rTuned_zero_left (y : ℝ) : rTuned 0 y = 0 := by
  simp [rTuned]

lemma rTuned_zero_right (x : ℝ) : rTuned x 0 = 0 := by
  simp [rTuned]

lemma gTuned_zero : gTuned 0 = 0 := by
  simp [gTuned, rTuned]

lemma gTuned_one : gTuned 1 = 1 := by
  simp [gTuned, rTuned]

lemma rTuned_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < rTuned x y := by
  have htau := tau0_pos
  have hW : 0 < 1 + tau0 * (1 - x) * (1 - y) := by
    have : 0 < tau0 * (1 - x) * (1 - y) := by positivity
    linarith
  exact mul_pos (mul_pos hx0 hy0) hW

lemma rTuned_lt_one {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    rTuned x y < 1 := by
  have htau : tau0 < 1 := tau0_lt_one
  have h1x : 0 < 1 - x := by linarith
  have h1y : 0 < 1 - y := by linarith
  have hxy : x * y < 1 := by nlinarith
  have hdiff : 1 - x * y * (1 + (1 - x) * (1 - y)) =
      (1 - x) * (1 - y) * (1 - x * y) + x * (1 - y) + y * (1 - x) := by ring
  have hpos : 0 < 1 - x * y * (1 + (1 - x) * (1 - y)) := by
    rw [hdiff]
    have h1 : 0 < (1 - x) * (1 - y) * (1 - x * y) :=
      mul_pos (mul_pos h1x h1y) (by linarith)
    have h2 : 0 < x * (1 - y) := mul_pos hx0 h1y
    have h3 : 0 < y * (1 - x) := mul_pos hy0 h1x
    linarith
  have hlt : rTuned x y < x * y * (1 + (1 - x) * (1 - y)) := by
    simp only [rTuned]
    have h12 : 0 < (1 - x) * (1 - y) := mul_pos h1x h1y
    have h1 : tau0 * ((1 - x) * (1 - y)) < 1 * ((1 - x) * (1 - y)) :=
      mul_lt_mul_of_pos_right htau h12
    have h2 : 1 + tau0 * (1 - x) * (1 - y) < 1 + (1 - x) * (1 - y) := by linarith
    exact mul_lt_mul_of_pos_left h2 (mul_pos hx0 hy0)
  linarith

lemma rTuned_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    rTuned x y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  have htau0 : 0 ≤ tau0 := le_of_lt tau0_pos
  have htau1 : tau0 ≤ 1 := le_of_lt tau0_lt_one
  have h1x : 0 ≤ 1 - x := by linarith
  have h1y : 0 ≤ 1 - y := by linarith
  constructor
  · simp only [rTuned]
    have hW : 0 ≤ 1 + tau0 * (1 - x) * (1 - y) := by positivity
    positivity
  · have hxy : x * y ≤ 1 := by nlinarith
    have hdiff : 1 - x * y * (1 + (1 - x) * (1 - y)) =
        (1 - x) * (1 - y) * (1 - x * y) + x * (1 - y) + y * (1 - x) := by ring
    have hnn : 0 ≤ 1 - x * y * (1 + (1 - x) * (1 - y)) := by
      rw [hdiff]
      have h1 : 0 ≤ (1 - x) * (1 - y) * (1 - x * y) :=
        mul_nonneg (mul_nonneg h1x h1y) (by linarith)
      have h2 : 0 ≤ x * (1 - y) := mul_nonneg hx0 h1y
      have h3 : 0 ≤ y * (1 - x) := mul_nonneg hy0 h1x
      linarith
    have hle : rTuned x y ≤ x * y * (1 + (1 - x) * (1 - y)) := by
      simp only [rTuned]
      have h12 : 0 ≤ (1 - x) * (1 - y) := mul_nonneg h1x h1y
      have h1 : tau0 * ((1 - x) * (1 - y)) ≤ 1 * ((1 - x) * (1 - y)) :=
        mul_le_mul_of_nonneg_right htau1 h12
      have h2 : 1 + tau0 * (1 - x) * (1 - y) ≤ 1 + (1 - x) * (1 - y) := by linarith
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg hx0 hy0)
    linarith

lemma gTuned_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < gTuned x :=
  rTuned_pos hx0 hx1 hx0 hx1

lemma gTuned_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : gTuned x < 1 :=
  rTuned_lt_one hx0 hx1 hx0 hx1

lemma gTuned_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : gTuned x ∈ Set.Icc (0 : ℝ) 1 :=
  rTuned_mem_Icc hx hx

lemma H_bin_zero : H_bin 0 = 0 := by
  simp [H_bin]

lemma H_bin_one : H_bin 1 = 0 := by
  simp [H_bin]

lemma H_bin_symm (x : ℝ) : H_bin (1 - x) = H_bin x := by
  simp only [H_bin]
  ring_nf

lemma H_bin_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < H_bin x := by
  have h1 : Real.log x < 0 := Real.log_neg hx0 hx1
  have h2 : Real.log (1 - x) < 0 := Real.log_neg (by linarith) (by linarith)
  simp only [H_bin]
  nlinarith

lemma H_bin_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ H_bin x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp [H_bin_zero]
  · rcases eq_or_lt_of_le hx1 with rfl | hx1'
    · simp [H_bin_one]
    · exact le_of_lt (H_bin_pos hx0' hx1')

lemma H_bin_continuous : Continuous H_bin := by
  unfold H_bin
  have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
  have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
    Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
  exact (h1.add h2).neg

lemma H_bin_eq_mul_deriv_sub_log (x : ℝ) :
    H_bin x = x * H_bin_deriv x - Real.log (1 - x) := by
  simp only [H_bin, H_bin_deriv]
  ring

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
  convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
  norm_num

lemma hasDerivAt_H_bin {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt H_bin (H_bin_deriv x) x := by
  have h1 : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx0))
  have h1' : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
    convert h1 using 1
    field_simp [ne_of_gt hx0]
  have h1x : 1 - x ≠ 0 := by linarith
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := hasDerivAt_one_sub x
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1x).comp x hsub
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) x :=
    hsub.mul hlog
  have h2' : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-Real.log (1 - x) - 1) x := by
    convert h2 using 1
    field_simp [h1x]
    ring
  have hsum := (h1'.add h2').neg
  have hfun : H_bin = fun t => -(t * Real.log t + (1 - t) * Real.log (1 - t)) := rfl
  rw [hfun]
  convert hsum using 1
  simp only [H_bin_deriv]
  ring

lemma hasDerivAt_H_bin_deriv {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt H_bin_deriv (-(1 / (x * (1 - x)))) x := by
  have hxne : x ≠ 0 := ne_of_gt hx0
  have h1xne : 1 - x ≠ 0 := by linarith
  have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := hasDerivAt_one_sub x
  have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
    (Real.hasDerivAt_log h1xne).comp x hsub
  have h2 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hxne
  have h3 := h1.sub h2
  have hfun : H_bin_deriv = fun t => Real.log (1 - t) - Real.log t := rfl
  rw [hfun]
  convert h3 using 1
  field_simp [hxne, h1xne]
  ring

lemma H_bin_deriv_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) : 0 < H_bin_deriv x := by
  simp only [H_bin_deriv]
  have : Real.log x < Real.log (1 - x) := Real.log_lt_log hx0 (by linarith)
  linarith

lemma H_bin_deriv_nonneg {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) : 0 ≤ H_bin_deriv x := by
  simp only [H_bin_deriv]
  have : Real.log x ≤ Real.log (1 - x) := Real.log_le_log hx0 (by linarith)
  linarith

lemma H_bin_deriv_nonpos {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) : H_bin_deriv x ≤ 0 := by
  simp only [H_bin_deriv]
  have : Real.log (1 - x) ≤ Real.log x := Real.log_le_log (by linarith) (by linarith)
  linarith

lemma H_bin_strictMonoOn : StrictMonoOn H_bin (Set.Icc 0 (1 / 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) H_bin_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_H_bin hx.1 (by linarith [hx.2])).deriv]
  exact H_bin_deriv_pos hx.1 hx.2

lemma H_bin_strictAntiOn : StrictAntiOn H_bin (Set.Icc (1 / 2) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1) H_bin_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_H_bin (by linarith [hx.1]) hx.2).deriv]
  simp only [H_bin_deriv]
  have : Real.log (1 - x) < Real.log x := Real.log_lt_log (by linarith [hx.2]) (by linarith [hx.1])
  linarith

lemma H_bin_le_two_mul_sqrt {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    H_bin u ≤ 2 * Real.sqrt (u * (1 - u)) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · simp [H_bin_zero]
  · rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · simp [H_bin_one]
    · have h1u : 0 < 1 - u := by linarith
      have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0'
      have hs1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u
      have hlog1 : -(u * Real.log u) ≤ 2 * (Real.sqrt u - u) := by
        have hinv : Real.log (1 / Real.sqrt u) ≤ 1 / Real.sqrt u - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have heq : -(u * Real.log u) = 2 * u * Real.log (1 / Real.sqrt u) := by
          rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hu0')]
          ring
        rw [heq]
        have hmul : 2 * u * Real.log (1 / Real.sqrt u) ≤ 2 * u * (1 / Real.sqrt u - 1) :=
          mul_le_mul_of_nonneg_left hinv (by linarith)
        have hsimp : 2 * u * (1 / Real.sqrt u - 1) = 2 * (Real.sqrt u - u) := by
          have hsq : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt (le_of_lt hu0')
          field_simp [ne_of_gt hsu]
          nlinarith [hsq]
        linarith
      have hlog2 : -((1 - u) * Real.log (1 - u)) ≤ 2 * (Real.sqrt (1 - u) - (1 - u)) := by
        have hinv : Real.log (1 / Real.sqrt (1 - u)) ≤ 1 / Real.sqrt (1 - u) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have heq : -((1 - u) * Real.log (1 - u)) =
            2 * (1 - u) * Real.log (1 / Real.sqrt (1 - u)) := by
          rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt h1u)]
          ring
        rw [heq]
        have hmul : 2 * (1 - u) * Real.log (1 / Real.sqrt (1 - u)) ≤
            2 * (1 - u) * (1 / Real.sqrt (1 - u) - 1) :=
          mul_le_mul_of_nonneg_left hinv (by linarith)
        have hsimp : 2 * (1 - u) * (1 / Real.sqrt (1 - u) - 1) =
            2 * (Real.sqrt (1 - u) - (1 - u)) := by
          have hsq : Real.sqrt (1 - u) * Real.sqrt (1 - u) = 1 - u :=
            Real.mul_self_sqrt (le_of_lt h1u)
          field_simp [ne_of_gt hs1u]
          nlinarith [hsq]
        linarith
      have hsu1 : Real.sqrt u ≤ 1 := by
        rw [Real.sqrt_le_one]
        exact hu1
      have hs1u1 : Real.sqrt (1 - u) ≤ 1 := by
        rw [Real.sqrt_le_one]
        linarith
      have halg : Real.sqrt u + Real.sqrt (1 - u) - 1 ≤ Real.sqrt (u * (1 - u)) := by
        rw [Real.sqrt_mul (le_of_lt hu0')]
        nlinarith [mul_nonneg (sub_nonneg.mpr hsu1) (sub_nonneg.mpr hs1u1)]
      simp only [H_bin]
      linarith

/-! ### 2. 核乘积不等式 `kernel_bound_tuned`（Costa–Sadhu Lemma 6.1） -/

/-- `Λ(u) = log(H(u))` 的一阶导数 -/
def Lambda_deriv (u : ℝ) : ℝ := H_bin_deriv u / H_bin u

/-- `Λ(u) = log(H(u))` 的二阶导数 -/
def Lambda_deriv2 (u : ℝ) : ℝ :=
  (-(1 / (u * (1 - u))) * H_bin u - (H_bin_deriv u) ^ 2) / (H_bin u) ^ 2

/-- 弹性函数 `M(u) = u H'(u) / H(u)` -/
def M_fun (u : ℝ) : ℝ := u * H_bin_deriv u / H_bin u

lemma hasDerivAt_log_H_bin {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun t => Real.log (H_bin t)) (Lambda_deriv u) u := by
  have hH : H_bin u ≠ 0 := ne_of_gt (H_bin_pos hu0 hu1)
  have h := (Real.hasDerivAt_log hH).comp u (hasDerivAt_H_bin hu0 hu1)
  change HasDerivAt (Real.log ∘ H_bin) (Lambda_deriv u) u
  convert h using 1
  unfold Lambda_deriv
  ring

lemma hasDerivAt_Lambda_deriv {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt Lambda_deriv (Lambda_deriv2 u) u := by
  have hH : H_bin u ≠ 0 := ne_of_gt (H_bin_pos hu0 hu1)
  have h := (hasDerivAt_H_bin_deriv hu0 hu1).div (hasDerivAt_H_bin hu0 hu1) hH
  have hfun : Lambda_deriv = H_bin_deriv / H_bin := rfl
  rw [hfun]
  convert h using 1
  unfold Lambda_deriv2
  ring

/-- Lemma 4.1 (`lem:entropy-one-variable`): 对 `0 < u < 1/2`，
`-Λ''(u) / Λ'(u) > 1/u + 1/(1-u)`。使用三次泰勒多项式下界，无无穷级数。 -/
lemma lem_entropy_one_var {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    -(Lambda_deriv2 u / Lambda_deriv u) > 1 / u + 1 / (1 - u) := by
  have hu1' : u < 1 := by linarith
  have h1u : 0 < 1 - u := by linarith
  have hH : 0 < H_bin u := H_bin_pos hu0 hu1'
  set lam := H_bin_deriv u with hlam_def
  set q := -Real.log (1 - u) with hq_def
  have hlam_pos : 0 < lam := H_bin_deriv_pos hu0 hu1
  have hq_pos : 0 < q := by
    rw [hq_def]
    have : Real.log (1 - u) < 0 := Real.log_neg h1u (by linarith)
    linarith
  have hH_eq : H_bin u = u * lam + q := by
    rw [H_bin_eq_mul_deriv_sub_log, hlam_def, hq_def]
    ring
  have hident : -(Lambda_deriv2 u / Lambda_deriv u) - (1 / u + 1 / (1 - u)) =
      (q * (1 - lam) + u * lam * (1 - u * lam)) / (u * (1 - u) * lam * H_bin u) := by
    simp only [Lambda_deriv2, Lambda_deriv]
    rw [← hlam_def]
    have hHne : H_bin u ≠ 0 := ne_of_gt hH
    have hlamne : lam ≠ 0 := ne_of_gt hlam_pos
    have hune : u ≠ 0 := ne_of_gt hu0
    have h1une : 1 - u ≠ 0 := ne_of_gt h1u
    field_simp [hHne, hlamne, hune, h1une]
    rw [hH_eq]
    ring
  have hnum_pos : 0 < q * (1 - lam) + u * lam * (1 - u * lam) := by
    by_cases hlam1 : lam ≤ 1
    · have h1 : 0 ≤ q * (1 - lam) := mul_nonneg (le_of_lt hq_pos) (by linarith)
      have h2 : u * lam < 1 := by nlinarith
      have h3 : 0 < u * lam * (1 - u * lam) := mul_pos (mul_pos hu0 hlam_pos) (by linarith)
      linarith
    · push Not at hlam1
      have hq_le : q ≤ u / (1 - u) := by
        have hlog : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hqeq : q = Real.log (1 / (1 - u)) := by
          rw [hq_def, one_div, Real.log_inv]
        have hrhs : 1 / (1 - u) - 1 = u / (1 - u) := by
          field_simp [ne_of_gt h1u]
          ring
        linarith
      have hstep1 : (u / (1 - u)) * (1 - lam) ≤ q * (1 - lam) := by nlinarith
      have halg : (u / (1 - u)) * (1 - lam) + u * lam * (1 - u * lam) =
          (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) := by
        field_simp [ne_of_gt h1u]
        ring
      have hexp_eq : Real.exp lam = (1 - u) / u := by
        rw [hlam_def, H_bin_deriv, Real.exp_sub, Real.exp_log h1u, Real.exp_log hu0]
      have hu_eq : u * (1 + Real.exp lam) = 1 := by
        rw [hexp_eq]
        field_simp [ne_of_gt hu0]
        ring
      have htaylor : 1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6 ≤ Real.exp lam := by
        have hsum := Real.sum_le_exp_of_nonneg (le_of_lt hlam_pos) 4
        simp [Finset.sum_range_succ, Nat.factorial] at hsum
        linarith
      have hcubic : lam * (lam + 1) < Real.exp lam := by
        have hpoly : (1 + lam + lam ^ 2 / 2 + lam ^ 3 / 6) - lam * (lam + 1) =
            1 / 3 + (lam - 2) ^ 2 * (lam + 1) / 6 := by ring
        have hnn : 0 ≤ (lam - 2) ^ 2 * (lam + 1) / 6 := by positivity
        linarith
      have hprod : u * lam * (lam + 1) < 1 := by
        have : u * (lam * (lam + 1)) < u * (1 + Real.exp lam) :=
          mul_lt_mul_of_pos_left (by linarith) hu0
        linarith
      have hfactor : 0 < 1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2 := by
        have : 0 ≤ u ^ 2 * lam ^ 2 := by positivity
        linarith
      have hfrac_pos : 0 < u / (1 - u) := div_pos hu0 h1u
      have : 0 < (u / (1 - u)) * (1 - u * lam * (lam + 1) + u ^ 2 * lam ^ 2) :=
        mul_pos hfrac_pos hfactor
      linarith
  have hden_pos : 0 < u * (1 - u) * lam * H_bin u := by positivity
  have hdiff_pos : 0 < -(Lambda_deriv2 u / Lambda_deriv u) - (1 / u + 1 / (1 - u)) := by
    rw [hident]
    exact div_pos hnum_pos hden_pos
  linarith

/-- Lemma 4.4 (`lem:M-decreasing`): `M(u) = u H'(u) / H(u)` 在 `(0, 1)` 上严格递减。
采用 `2609.08291` 的纯初等导数证明，无无穷级数。 -/
lemma lem_M_strictAnti : StrictAntiOn M_fun (Set.Ioo 0 1) := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt M_fun
        ((H_bin_deriv u * (-Real.log (1 - u)) - H_bin u / (1 - u)) / (H_bin u) ^ 2) u := by
    intro u hu
    have hHne : H_bin u ≠ 0 := ne_of_gt (H_bin_pos hu.1 hu.2)
    have hune : u ≠ 0 := ne_of_gt hu.1
    have h1une : 1 - u ≠ 0 := by linarith [hu.2]
    have hnum : HasDerivAt (fun t => t * H_bin_deriv t)
        (1 * H_bin_deriv u + u * (-(1 / (u * (1 - u))))) u :=
      (hasDerivAt_id u).mul (hasDerivAt_H_bin_deriv hu.1 hu.2)
    have hdiv := hnum.div (hasDerivAt_H_bin hu.1 hu.2) hHne
    have hfun : M_fun = (fun t => t * H_bin_deriv t) / H_bin := rfl
    rw [hfun]
    convert hdiv using 1
    have hHeq := H_bin_eq_mul_deriv_sub_log u
    field_simp [hHne, hune, h1une]
    rw [hHeq]
    ring
  have hcont : ContinuousOn M_fun (Set.Ioo 0 1) := fun u hu =>
    (hderiv u hu).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hcont
  intro u hu
  rw [interior_Ioo] at hu
  rw [(hderiv u hu).deriv]
  have h1u : 0 < 1 - u := by linarith [hu.2]
  have hH : 0 < H_bin u := H_bin_pos hu.1 hu.2
  have hl_pos : 0 < -Real.log (1 - u) := by
    have : Real.log (1 - u) < 0 := Real.log_neg h1u (by linarith [hu.1])
    linarith
  have hnum_neg : H_bin_deriv u * (-Real.log (1 - u)) - H_bin u / (1 - u) < 0 := by
    by_cases hu_half : 1 / 2 ≤ u
    · have hHd : H_bin_deriv u ≤ 0 := H_bin_deriv_nonpos hu_half hu.2
      have h1 : H_bin_deriv u * (-Real.log (1 - u)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hHd (le_of_lt hl_pos)
      have h2 : 0 < H_bin u / (1 - u) := div_pos hH h1u
      linarith
    · push Not at hu_half
      have hHd : 0 < H_bin_deriv u := H_bin_deriv_pos hu.1 hu_half
      have hl_le : -Real.log (1 - u) ≤ u / (1 - u) := by
        have hlog : Real.log (1 / (1 - u)) ≤ 1 / (1 - u) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have hleq : -Real.log (1 - u) = Real.log (1 / (1 - u)) := by
          rw [one_div, Real.log_inv]
        have hrhs : 1 / (1 - u) - 1 = u / (1 - u) := by
          field_simp [ne_of_gt h1u]
          ring
        linarith
      have hrew : H_bin_deriv u * (-Real.log (1 - u)) - H_bin u / (1 - u) =
          H_bin_deriv u * (-Real.log (1 - u) - u / (1 - u)) - (-Real.log (1 - u)) / (1 - u) := by
        rw [H_bin_eq_mul_deriv_sub_log]
        field_simp [ne_of_gt h1u]
        ring
      rw [hrew]
      have h1 : H_bin_deriv u * (-Real.log (1 - u) - u / (1 - u)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hHd) (by linarith)
      have h2 : 0 < (-Real.log (1 - u)) / (1 - u) := div_pos hl_pos h1u
      linarith
  exact div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hH)

/-- 精确 `(3,3)` 双变量 Bernstein 证书（Costa–Sadhu Proposition A.4）：
在 `[0, 45/64]^2` 上，`W * U * V ≥ τ₀ * (1 - rTuned x y)`。 -/
lemma lem_bernstein_tuned {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 45 / 64) (hy0 : 0 ≤ y) (hy1 : y ≤ 45 / 64) :
    (1 + tau0 * (1 - x) * (1 - y)) *
      (1 + tau0 * (1 - 2 * x) * (1 - y)) *
      (1 + tau0 * (1 - x) * (1 - 2 * y)) ≥
      tau0 * (1 - rTuned x y) := by
  set s := (64 / 45 : ℝ) * x
  set t := (64 / 45 : ℝ) * y
  have hs0 : 0 ≤ s := by positivity
  have hs1 : 0 ≤ 1 - s := by
    have : s ≤ 1 := by simp only [s]; linarith
    linarith
  have ht0 : 0 ≤ t := by positivity
  have ht1 : 0 ≤ 1 - t := by
    have : t ≤ 1 := by simp only [t]; linarith
    linarith
  have hx_eq : x = (45 / 64 : ℝ) * s := by simp only [s]; ring
  have hy_eq : y = (45 / 64 : ℝ) * t := by simp only [t]; ring
  set b0s := (1 - s) ^ 3
  set b1s := 3 * s * (1 - s) ^ 2
  set b2s := 3 * s ^ 2 * (1 - s)
  set b3s := s ^ 3
  set b0t := (1 - t) ^ 3
  set b1t := 3 * t * (1 - t) ^ 2
  set b2t := 3 * t ^ 2 * (1 - t)
  set b3t := t ^ 3
  have hpoly :
      (1 + tau0 * (1 - x) * (1 - y)) *
        (1 + tau0 * (1 - 2 * x) * (1 - y)) *
        (1 + tau0 * (1 - x) * (1 - 2 * y)) -
        tau0 * (1 - rTuned x y) =
      (182649748492441943041 / 64000000000000000000 : ℝ) * b0s * b0t +
      (1855597627430101943041 / 1024000000000000000000 : ℝ) * (b0s * b1t + b1s * b0t) +
      (281548971059214553904431 / 262144000000000000000000 : ℝ) * (b0s * b2t + b2s * b0t) +
      (4652778828628843621308587 / 8388608000000000000000000 : ℝ) * (b0s * b3t + b3s * b0t) +
      (21938877325392099443041 / 16384000000000000000000 : ℝ) * b1s * b1t +
      (3951230108711482663904431 / 4194304000000000000000000 : ℝ) * (b1s * b2t + b2s * b1t) +
      (82652110574249503141308587 / 134217728000000000000000000 : ℝ) * (b1s * b3t + b3s * b1t) +
      (860827378094547182553973921 / 1073741824000000000000000000 : ℝ) * b2s * b2t +
      (22586205673625099565386505317 / 34359738368000000000000000000 : ℝ) *
        (b2s * b3t + b3s * b2t) +
      (750212718458697533008718801209 / 1099511627776000000000000000000 : ℝ) * b3s * b3t := by
    rw [hx_eq, hy_eq]
    simp only [rTuned, tau0, ell0, b0s, b1s, b2s, b3s, b0t, b1t, b2t, b3t]
    ring
  have hnonneg :
      0 ≤ (1 + tau0 * (1 - x) * (1 - y)) *
        (1 + tau0 * (1 - 2 * x) * (1 - y)) *
        (1 + tau0 * (1 - x) * (1 - 2 * y)) -
        tau0 * (1 - rTuned x y) := by
    rw [hpoly]
    have hb0s : 0 ≤ b0s := by positivity
    have hb1s : 0 ≤ b1s := by positivity
    have hb2s : 0 ≤ b2s := by positivity
    have hb3s : 0 ≤ b3s := by positivity
    have hb0t : 0 ≤ b0t := by positivity
    have hb1t : 0 ≤ b1t := by positivity
    have hb2t : 0 ≤ b2t := by positivity
    have hb3t : 0 ≤ b3t := by positivity
    positivity
  linarith

/-- `rTuned` 对第一、二变量的偏导数及混合偏导数辅助定义 -/
private def rTuned_x (x y : ℝ) : ℝ := y * (1 + tau0 * (1 - 2 * x) * (1 - y))
private def rTuned_y (x y : ℝ) : ℝ := x * (1 + tau0 * (1 - x) * (1 - 2 * y))
private def rTuned_xy (x y : ℝ) : ℝ := 1 + tau0 * (1 - 2 * x) * (1 - 2 * y)

private lemma hasDerivAt_rTuned_x (x y : ℝ) :
    HasDerivAt (fun s => rTuned s y) (rTuned_x x y) x := by
  have h : (fun s => rTuned s y) =
      fun s => s * (y * (1 + tau0 * (1 - y))) - s ^ 2 * (y * tau0 * (1 - y)) := by
    ext s; simp only [rTuned]; ring
  rw [h]
  have hd1 : HasDerivAt (fun s => s * (y * (1 + tau0 * (1 - y))))
      (1 * (y * (1 + tau0 * (1 - y)))) x :=
    (hasDerivAt_id x).mul_const _
  have hd2 : HasDerivAt (fun s => s ^ 2 * (y * tau0 * (1 - y)))
      ((2 * x ^ (2 - 1)) * (y * tau0 * (1 - y))) x :=
    (hasDerivAt_pow 2 x).mul_const _
  convert hd1.sub hd2 using 1
  simp only [rTuned_x]
  ring

private lemma hasDerivAt_rTuned_y (x y : ℝ) :
    HasDerivAt (fun t => rTuned x t) (rTuned_y x y) y := by
  have h : (fun t => rTuned x t) = fun t => rTuned t x := by
    ext t; exact rTuned_symm x t
  rw [h]
  convert hasDerivAt_rTuned_x y x using 1
  simp only [rTuned_x, rTuned_y]
  ring

private lemma hasDerivAt_rTuned_y_in_x (x y : ℝ) :
    HasDerivAt (fun s => rTuned_y s y) (rTuned_xy x y) x := by
  have h : (fun s => rTuned_y s y) =
      fun s => s * (1 + tau0 * (1 - 2 * y)) - s ^ 2 * (tau0 * (1 - 2 * y)) := by
    ext s; simp only [rTuned_y]; ring
  rw [h]
  have hd1 : HasDerivAt (fun s => s * (1 + tau0 * (1 - 2 * y)))
      (1 * (1 + tau0 * (1 - 2 * y))) x :=
    (hasDerivAt_id x).mul_const _
  have hd2 : HasDerivAt (fun s => s ^ 2 * (tau0 * (1 - 2 * y)))
      ((2 * x ^ (2 - 1)) * (tau0 * (1 - 2 * y))) x :=
    (hasDerivAt_pow 2 x).mul_const _
  convert hd1.sub hd2 using 1
  simp only [rTuned_xy]
  ring

private lemma hasDerivAt_gTuned (x : ℝ) :
    HasDerivAt gTuned (2 * rTuned_y x x) x := by
  have h : gTuned = fun t => t ^ 2 * (1 + tau0) - 2 * tau0 * t ^ 3 + tau0 * t ^ 4 := by
    ext t; simp only [gTuned, rTuned]; ring
  rw [h]
  have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 + tau0)) ((2 * x ^ (2 - 1)) * (1 + tau0)) x :=
    (hasDerivAt_pow 2 x).mul_const _
  have hd2 : HasDerivAt (fun t : ℝ => 2 * tau0 * t ^ 3) ((2 * tau0) * (3 * x ^ (3 - 1))) x :=
    (hasDerivAt_pow 3 x).const_mul _
  have hd3 : HasDerivAt (fun t : ℝ => tau0 * t ^ 4) (tau0 * (4 * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul _
  convert (hd1.sub hd2).add hd3 using 1
  simp only [rTuned_y]
  ring

private lemma rTuned_x_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < rTuned_x x y := by
  have htau0 := tau0_pos
  have htau1 := tau0_lt_one
  have hU : 0 < 1 + tau0 * (1 - 2 * x) * (1 - y) := by
    have h1 : -(1 : ℝ) < 1 - 2 * x := by linarith
    have h2 : 0 < 1 - y := by linarith
    have h3 : 1 - y < 1 := by linarith
    have hprod : -(1 : ℝ) < (1 - 2 * x) * (1 - y) := by nlinarith
    nlinarith
  exact mul_pos hy0 hU

private lemma rTuned_y_pos {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    0 < rTuned_y x y := by
  have h := rTuned_x_pos hy0 hy1 hx0 hx1
  convert h using 1
  simp only [rTuned_x, rTuned_y]
  ring

lemma gTuned_strictMonoOn : StrictMonoOn gTuned (Set.Icc 0 1) := by
  have hcont : ContinuousOn gTuned (Set.Icc 0 1) := by
    unfold gTuned rTuned
    fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gTuned x).deriv]
  have hpos := rTuned_y_pos hx.1 hx.2 hx.1 hx.2
  linarith

lemma rTuned_strictMono_left {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    StrictMonoOn (fun s => rTuned s y) (Set.Icc 0 1) := by
  have hcont : ContinuousOn (fun s => rTuned s y) (Set.Icc 0 1) := by
    unfold rTuned
    fun_prop
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rTuned_x x y).deriv]
  exact rTuned_x_pos hx.1 hx.2 hy0 hy1

lemma gTuned_45_64_gt_half : (1 / 2 : ℝ) < gTuned (45 / 64) := by
  norm_num [gTuned, rTuned, tau0, ell0]

/-- 核乘积不等式（Costa–Sadhu Lemma 6.1）：
对所有 `x, y ∈ [0, 1]`，`H(r_{ℓ₀}(x, y)) ≥ √(H(g_{ℓ₀}(x))) · √(H(g_{ℓ₀}(y)))`。 -/
theorem kernel_bound_tuned :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      H_bin (rTuned x y) ≥ Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) := by
  have hopen : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      H_bin (rTuned x y) ≥ Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) := by
    intro x y hx0 hxy hy1
    let L2 : ℝ → ℝ → ℝ := fun s t => Lambda_deriv (rTuned s t) * rTuned_y s t
    have hL2_gt : ∀ a b : ℝ, 0 < a → a < b → b < 1 → L2 b b < L2 a b := by
      intro a b ha0 hab hb1
      have ha1 : a < 1 := lt_trans hab hb1
      have hb0 : 0 < b := lt_trans ha0 hab
      by_cases hgb : gTuned b < 1 / 2
      · -- Case A: `gTuned b < 1/2`
        have hb45 : b < 45 / 64 := by
          by_contra hle
          push Not at hle
          have h45_le : gTuned (45 / 64) ≤ gTuned b :=
            gTuned_strictMonoOn.monotoneOn (by norm_num) ⟨le_of_lt hb0, le_of_lt hb1⟩ hle
          linarith [gTuned_45_64_gt_half]
        have hderiv_L2 : ∀ s ∈ Set.Icc a b,
            HasDerivAt (fun u => L2 u b)
              (Lambda_deriv2 (rTuned s b) * rTuned_x s b * rTuned_y s b +
               Lambda_deriv (rTuned s b) * rTuned_xy s b) s := by
          intro s hs
          have hs0 : 0 < s := lt_of_lt_of_le ha0 hs.1
          have hs1 : s < 1 := lt_of_le_of_lt hs.2 hb1
          have hr0 : 0 < rTuned s b := rTuned_pos hs0 hs1 hb0 hb1
          have hr1 : rTuned s b < 1 := rTuned_lt_one hs0 hs1 hb0 hb1
          have hd1 : HasDerivAt (fun u => Lambda_deriv (rTuned u b))
              (Lambda_deriv2 (rTuned s b) * rTuned_x s b) s := by
            change HasDerivAt (Lambda_deriv ∘ fun u => rTuned u b) _ s
            exact (hasDerivAt_Lambda_deriv hr0 hr1).comp s (hasDerivAt_rTuned_x s b)
          have hd2 : HasDerivAt (fun u => rTuned_y u b) (rTuned_xy s b) s :=
            hasDerivAt_rTuned_y_in_x s b
          exact hd1.mul hd2
        have hcont : ContinuousOn (fun u => L2 u b) (Set.Icc a b) := fun s hs =>
          (hderiv_L2 s hs).continuousAt.continuousWithinAt
        have hanti : StrictAntiOn (fun u => L2 u b) (Set.Icc a b) := by
          apply strictAntiOn_of_deriv_neg (convex_Icc a b) hcont
          intro s hs
          rw [interior_Icc] at hs
          rw [(hderiv_L2 s ⟨le_of_lt hs.1, le_of_lt hs.2⟩).deriv]
          have hs0 : 0 < s := lt_trans ha0 hs.1
          have hs1 : s < 1 := lt_trans hs.2 hb1
          have hs45 : s ≤ 45 / 64 := by linarith [hs.2, hb45]
          have hr_le_gb : rTuned s b ≤ gTuned b :=
            (rTuned_strictMono_left hb0 hb1).monotoneOn
              ⟨le_of_lt hs0, le_of_lt hs1⟩ ⟨le_of_lt hb0, le_of_lt hb1⟩ (le_of_lt hs.2)
          have hr0 : 0 < rTuned s b := rTuned_pos hs0 hs1 hb0 hb1
          have hr_half : rTuned s b < 1 / 2 := lt_of_le_of_lt hr_le_gb hgb
          have hr1 : rTuned s b < 1 := by linarith
          have hrx : 0 < rTuned_x s b := rTuned_x_pos hs0 hs1 hb0 hb1
          have hry : 0 < rTuned_y s b := rTuned_y_pos hs0 hs1 hb0 hb1
          have hL' : 0 < Lambda_deriv (rTuned s b) :=
            div_pos (H_bin_deriv_pos hr0 hr_half) (H_bin_pos hr0 hr1)
          set W := 1 + tau0 * (1 - s) * (1 - b)
          set U := 1 + tau0 * (1 - 2 * s) * (1 - b)
          set V := 1 + tau0 * (1 - s) * (1 - 2 * b)
          have hW_pos : 0 < W := by
            have : 0 < tau0 * (1 - s) * (1 - b) := by
              have := tau0_pos; positivity
            linarith
          have hU_pos : 0 < U := by
            have : rTuned_x s b = b * U := rfl
            nlinarith
          have hV_pos : 0 < V := by
            have : rTuned_y s b = s * V := rfl
            nlinarith
          have hratio : rTuned_xy s b / (rTuned_x s b * rTuned_y s b) =
              1 / rTuned s b + tau0 / (W * U * V) := by
            have hrx_eq : rTuned_x s b = b * U := rfl
            have hry_eq : rTuned_y s b = s * V := rfl
            have hr_eq : rTuned s b = s * b * W := rfl
            rw [hrx_eq, hry_eq, hr_eq]
            field_simp [ne_of_gt hs0, ne_of_gt hb0,
              ne_of_gt hW_pos, ne_of_gt hU_pos, ne_of_gt hV_pos]
            simp only [rTuned_xy, W, U, V]
            ring
          have hbern : W * U * V ≥ tau0 * (1 - rTuned s b) :=
            lem_bernstein_tuned (le_of_lt hs0) hs45 (le_of_lt hb0) (le_of_lt hb45)
          have hfrac_le : tau0 / (W * U * V) ≤ 1 / (1 - rTuned s b) := by
            rw [div_le_div_iff₀ (by positivity) (by linarith)]
            linarith
          have hent := lem_entropy_one_var hr0 hr_half
          have hsum_neg : rTuned_xy s b / (rTuned_x s b * rTuned_y s b) +
              Lambda_deriv2 (rTuned s b) / Lambda_deriv (rTuned s b) < 0 := by
            linarith
          have hfac : Lambda_deriv2 (rTuned s b) * rTuned_x s b * rTuned_y s b +
              Lambda_deriv (rTuned s b) * rTuned_xy s b =
              Lambda_deriv (rTuned s b) * rTuned_x s b * rTuned_y s b *
                (rTuned_xy s b / (rTuned_x s b * rTuned_y s b) +
                 Lambda_deriv2 (rTuned s b) / Lambda_deriv (rTuned s b)) := by
            field_simp [ne_of_gt hL', ne_of_gt hrx, ne_of_gt hry]
            ring
          rw [hfac]
          exact mul_neg_of_pos_of_neg (by positivity) hsum_neg
        exact hanti ⟨le_refl a, le_of_lt hab⟩ ⟨le_of_lt hab, le_refl b⟩ hab
      · -- Case B: `gTuned b ≥ 1/2`
        push Not at hgb
        let A : ℝ → ℝ := fun u => rTuned_y u b / rTuned u b
        have hrab0 : 0 < rTuned a b := rTuned_pos ha0 ha1 hb0 hb1
        have hrab1 : rTuned a b < 1 := rTuned_lt_one ha0 ha1 hb0 hb1
        have hgb0 : 0 < gTuned b := gTuned_pos hb0 hb1
        have hgb1 : gTuned b < 1 := gTuned_lt_one hb0 hb1
        have hAa_pos : 0 < A a := div_pos (rTuned_y_pos ha0 ha1 hb0 hb1) hrab0
        have hAb_pos : 0 < A b := div_pos (rTuned_y_pos hb0 hb1 hb0 hb1) hgb0
        have hA_lt : A a < A b := by
          set Wa := 1 + tau0 * (1 - a) * (1 - b)
          set Wb := 1 + tau0 * (1 - b) * (1 - b)
          have hWa : 0 < Wa := by
            have := tau0_pos; positivity
          have hWb : 0 < Wb := by
            have := tau0_pos; positivity
          have hA_eq : ∀ u : ℝ, u ≠ 0 → 1 + tau0 * (1 - u) * (1 - b) ≠ 0 →
              A u = 1 / b - tau0 * (1 - u) / (1 + tau0 * (1 - u) * (1 - b)) := by
            intro u hune hWu
            simp only [A, rTuned_y, rTuned]
            field_simp [hune, ne_of_gt hb0, hWu]
            ring
          have hdiff : A b - A a = tau0 * (b - a) / (Wa * Wb) := by
            rw [hA_eq b (ne_of_gt hb0) (ne_of_gt hWb), hA_eq a (ne_of_gt ha0) (ne_of_gt hWa)]
            change (1 / b - tau0 * (1 - b) / Wb) - (1 / b - tau0 * (1 - a) / Wa) = _
            field_simp [ne_of_gt hWa, ne_of_gt hWb]
            simp only [Wa, Wb]
            ring
          have : 0 < A b - A a := by
            rw [hdiff]
            have := tau0_pos
            have : 0 < b - a := by linarith
            positivity
          linarith
        have hr_lt_gb : rTuned a b < gTuned b :=
          rTuned_strictMono_left hb0 hb1
            ⟨le_of_lt ha0, le_of_lt ha1⟩ ⟨le_of_lt hb0, le_of_lt hb1⟩ hab
        have hL2_eq_a : L2 a b = A a * M_fun (rTuned a b) := by
          simp only [L2, A, Lambda_deriv, M_fun]
          field_simp [ne_of_gt hrab0, ne_of_gt (H_bin_pos hrab0 hrab1)]
        have hL2_eq_b : L2 b b = A b * M_fun (gTuned b) := by
          have hbb0 : rTuned b b ≠ 0 := ne_of_gt hgb0
          have hHbb : H_bin (rTuned b b) ≠ 0 := ne_of_gt (H_bin_pos hgb0 hgb1)
          simp only [L2, A, Lambda_deriv, M_fun, gTuned]
          field_simp [hbb0, hHbb]
        rw [hL2_eq_a, hL2_eq_b]
        by_cases hr_half : rTuned a b < 1 / 2
        · have hMa : 0 < M_fun (rTuned a b) :=
            div_pos (mul_pos hrab0 (H_bin_deriv_pos hrab0 hr_half)) (H_bin_pos hrab0 hrab1)
          have hMb : M_fun (gTuned b) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hgb0) (H_bin_deriv_nonpos hgb hgb1))
              (le_of_lt (H_bin_pos hgb0 hgb1))
          have h1 : 0 < A a * M_fun (rTuned a b) := mul_pos hAa_pos hMa
          have h2 : A b * M_fun (gTuned b) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt hAb_pos) hMb
          linarith
        · push Not at hr_half
          have hM_lt : M_fun (gTuned b) < M_fun (rTuned a b) :=
            lem_M_strictAnti ⟨hrab0, hrab1⟩ ⟨hgb0, hgb1⟩ hr_lt_gb
          have hMa_le : M_fun (rTuned a b) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hrab0) (H_bin_deriv_nonpos hr_half hrab1))
              (le_of_lt (H_bin_pos hrab0 hrab1))
          have hMb_neg : M_fun (gTuned b) < 0 := lt_of_lt_of_le hM_lt hMa_le
          have h1 : A b * M_fun (gTuned b) < A a * M_fun (gTuned b) := by nlinarith
          have h2 : A a * M_fun (gTuned b) < A a * M_fun (rTuned a b) :=
            mul_lt_mul_of_pos_left hM_lt hAa_pos
          linarith
    let Δ : ℝ → ℝ := fun t =>
      Real.log (H_bin (rTuned x t)) -
        (1 / 2) * Real.log (H_bin (gTuned x)) -
        (1 / 2) * Real.log (H_bin (gTuned t))
    have hderiv_Δ : ∀ t ∈ Set.Icc x y, HasDerivAt Δ (L2 x t - L2 t t) t := by
      intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le hx0 ht.1
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hy1
      have hx1 : x < 1 := lt_trans hxy hy1
      have hr0 : 0 < rTuned x t := rTuned_pos hx0 hx1 ht0 ht1
      have hr1 : rTuned x t < 1 := rTuned_lt_one hx0 hx1 ht0 ht1
      have hg0 : 0 < gTuned t := gTuned_pos ht0 ht1
      have hg1 : gTuned t < 1 := gTuned_lt_one ht0 ht1
      have hd1 : HasDerivAt (fun u => Real.log (H_bin (rTuned x u))) (L2 x t) t := by
        change HasDerivAt ((fun z => Real.log (H_bin z)) ∘ fun u => rTuned x u) _ t
        exact (hasDerivAt_log_H_bin hr0 hr1).comp t (hasDerivAt_rTuned_y x t)
      have hd2 : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ) * Real.log (H_bin (gTuned x))) 0 t :=
        hasDerivAt_const t _
      have hd3 : HasDerivAt (fun u => (1 / 2 : ℝ) * Real.log (H_bin (gTuned u)))
          ((1 / 2) * (Lambda_deriv (gTuned t) * (2 * rTuned_y t t))) t := by
        have hcomp : HasDerivAt (fun u => Real.log (H_bin (gTuned u)))
            (Lambda_deriv (gTuned t) * (2 * rTuned_y t t)) t := by
          change HasDerivAt ((fun z => Real.log (H_bin z)) ∘ gTuned) _ t
          exact (hasDerivAt_log_H_bin hg0 hg1).comp t (hasDerivAt_gTuned t)
        exact hcomp.const_mul (1 / 2)
      convert (hd1.sub hd2).sub hd3 using 1
      simp only [L2, gTuned]
      ring
    have hcont_Δ : ContinuousOn Δ (Set.Icc x y) := fun t ht =>
      (hderiv_Δ t ht).continuousAt.continuousWithinAt
    have hmono_Δ : StrictMonoOn Δ (Set.Icc x y) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc x y) hcont_Δ
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv_Δ t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).deriv]
      have := hL2_gt x t hx0 ht.1 (lt_trans ht.2 hy1)
      linarith
    have hΔ_pos : 0 < Δ y := by
      have hΔx : Δ x = 0 := by simp only [Δ, gTuned]; ring
      have hlt := hmono_Δ ⟨le_refl x, le_of_lt hxy⟩ ⟨le_of_lt hxy, le_refl y⟩ hxy
      linarith
    have hx1 : x < 1 := lt_trans hxy hy1
    have hy0 : 0 < y := lt_trans hx0 hxy
    have hHr : 0 < H_bin (rTuned x y) :=
      H_bin_pos (rTuned_pos hx0 hx1 hy0 hy1) (rTuned_lt_one hx0 hx1 hy0 hy1)
    have hHgx : 0 < H_bin (gTuned x) := H_bin_pos (gTuned_pos hx0 hx1) (gTuned_lt_one hx0 hx1)
    have hHgy : 0 < H_bin (gTuned y) := H_bin_pos (gTuned_pos hy0 hy1) (gTuned_lt_one hy0 hy1)
    have hlog_ineq :
        Real.log (H_bin (gTuned x) * H_bin (gTuned y)) ≤ Real.log (H_bin (rTuned x y) ^ 2) := by
      rw [Real.log_mul (ne_of_gt hHgx) (ne_of_gt hHgy), Real.log_pow]
      simp only [Nat.cast_ofNat]
      simp only [Δ] at hΔ_pos
      linarith
    have hsq_ineq : H_bin (gTuned x) * H_bin (gTuned y) ≤ H_bin (rTuned x y) ^ 2 := by
      have := Real.exp_le_exp.mpr hlog_ineq
      rwa [Real.exp_log (mul_pos hHgx hHgy), Real.exp_log (sq_pos_of_pos hHr)] at this
    rw [ge_iff_le, ← Real.sqrt_mul (le_of_lt hHgx)]
    exact Real.sqrt_le_iff.mpr ⟨le_of_lt hHr, hsq_ineq⟩
  intro x hx y hy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp only [gTuned_zero, H_bin_zero, Real.sqrt_zero, zero_mul, ge_iff_le]
    have hm := rTuned_mem_Icc hx hy
    exact H_bin_nonneg hm.1 hm.2
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [gTuned_one, H_bin_one, Real.sqrt_zero, zero_mul, ge_iff_le]
    have hm := rTuned_mem_Icc hx hy
    exact H_bin_nonneg hm.1 hm.2
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp only [gTuned_zero, H_bin_zero, Real.sqrt_zero, mul_zero, ge_iff_le]
    have hm := rTuned_mem_Icc hx hy
    exact H_bin_nonneg hm.1 hm.2
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp only [gTuned_one, H_bin_one, Real.sqrt_zero, mul_zero, ge_iff_le]
    have hm := rTuned_mem_Icc hx hy
    exact H_bin_nonneg hm.1 hm.2
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hopen x y hx0 hlt hy1
  · simp only [gTuned, ge_iff_le]
    rw [Real.mul_self_sqrt (H_bin_nonneg (rTuned_mem_Icc hx hy).1 (rTuned_mem_Icc hx hy).2)]
  · rw [rTuned_symm, mul_comm]
    exact hopen y x hy0 hgt hx1

/-! ### 3. `G_fun` 与 `W0_fun` 的纯初等解析性质（零无穷级数） -/

lemma G_fun_eq (u : ℝ) : G_fun u = Real.exp u * H_bin (Real.exp (-u)) := by
  by_cases h : u = 0
  · subst h; simp [G_fun, H_bin]
  · simp [G_fun, h]

lemma W0_fun_eq (u : ℝ) : W0_fun u = Real.exp (2 * u) * H_bin (gTuned (Real.exp (-u))) := by
  by_cases h : u = 0
  · subst h; simp [W0_fun, gTuned, rTuned, H_bin]
  · simp [W0_fun, h]

lemma G_fun_zero : G_fun 0 = 0 := by simp [G_fun]

lemma W0_fun_zero : W0_fun 0 = 0 := by simp [W0_fun]

lemma G_fun_continuous : Continuous G_fun := by
  have h : G_fun = fun u => Real.exp u * H_bin (Real.exp (-u)) := funext G_fun_eq
  rw [h]
  exact Real.continuous_exp.mul (H_bin_continuous.comp (Real.continuous_exp.comp continuous_neg))

lemma W0_fun_continuous : Continuous W0_fun := by
  have h : W0_fun = fun u => Real.exp (2 * u) * H_bin (gTuned (Real.exp (-u))) := funext W0_fun_eq
  rw [h]
  have hg : Continuous gTuned := by unfold gTuned rTuned; fun_prop
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (H_bin_continuous.comp (hg.comp (Real.continuous_exp.comp continuous_neg)))

lemma G_fun_formula (u : ℝ) :
    G_fun u = u - (Real.exp u - 1) * Real.log (1 - Real.exp (-u)) := by
  rw [G_fun_eq, H_bin, Real.log_exp]
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (u + Real.log (1 - Real.exp (-u))) * hmul

lemma G_fun_pos {u : ℝ} (hu : 0 < u) : 0 < G_fun u := by
  rw [G_fun_eq]
  have hexp0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos u) (H_bin_pos hexp0 hexp1)

lemma W0_fun_pos {u : ℝ} (hu : 0 < u) : 0 < W0_fun u := by
  rw [W0_fun_eq]
  have hexp0 : 0 < Real.exp (-u) := Real.exp_pos (-u)
  have hexp1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  exact mul_pos (Real.exp_pos (2 * u))
    (H_bin_pos (gTuned_pos hexp0 hexp1) (gTuned_lt_one hexp0 hexp1))

lemma G_fun_gt_id {u : ℝ} (hu : 0 < u) : u < G_fun u := by
  rw [G_fun_formula]
  have hexp_gt : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have h1 : 0 < 1 - Real.exp (-u) := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h2 : 1 - Real.exp (-u) < 1 := by
    have : 0 < Real.exp (-u) := Real.exp_pos (-u)
    linarith
  have hlog : Real.log (1 - Real.exp (-u)) < 0 := Real.log_neg h1 h2
  nlinarith

lemma G_fun_lt_add_one {u : ℝ} (hu : 0 < u) : G_fun u < u + 1 := by
  rw [G_fun_formula]
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := by linarith
  have hne : (1 / (1 - x) : ℝ) ≠ 1 := by
    intro heq
    have : 1 - x = 1 := by
      rw [div_eq_iff (ne_of_gt h1x)] at heq
      linarith
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - x)) hne
  have hlog_eq : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
    rw [one_div, Real.log_inv]
  have hexp_eq : Real.exp u - 1 = (1 - x) / x := by
    have hmul : Real.exp u * x = 1 := by
      simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    field_simp [ne_of_gt hx0]
    linarith
  have hrhs : 1 / (1 - x) - 1 = x / (1 - x) := by
    field_simp [ne_of_gt h1x]
    ring
  have hprod : ((1 - x) / x) * (-Real.log (1 - x)) < ((1 - x) / x) * (x / (1 - x)) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos h1x hx0)
  have hcancel : ((1 - x) / x) * (x / (1 - x)) = 1 := by
    field_simp [ne_of_gt hx0, ne_of_gt h1x]
  rw [hcancel, ← hexp_eq] at hprod
  linarith

/-- `G_fun` 的一阶导数 -/
def G_fun_deriv (u : ℝ) : ℝ := -Real.exp u * Real.log (1 - Real.exp (-u))

/-- `G_fun` 的二阶导数 -/
def G_fun_deriv2 (u : ℝ) : ℝ := -Real.exp u * Real.log (1 - Real.exp (-u)) - 1 / (1 - Real.exp (-u))

lemma hasDerivAt_G_fun {u : ℝ} (hu : 0 < u) : HasDerivAt G_fun (G_fun_deriv u) u := by
  have hfun : G_fun = fun t => t - (Real.exp t - 1) * Real.log (1 - Real.exp (-t)) :=
    funext G_fun_formula
  rw [hfun]
  have h1x : 1 - Real.exp (-u) ≠ 0 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hd_exp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_neg u).exp using 1
    ring
  have hd_inner : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub hd_exp_neg using 1
    ring
  have hd_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    hd_inner.log h1x
  have hd_pref : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp u) u := by
    convert (Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ)) using 1
    ring
  have hd_prod := hd_pref.mul hd_log
  have hd_all := (hasDerivAt_id' u).sub hd_prod
  convert hd_all using 1
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold G_fun_deriv
  field_simp [h1x]
  linear_combination hmul

lemma hasDerivAt_G_fun_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt G_fun_deriv (G_fun_deriv2 u) u := by
  have h1x : 1 - Real.exp (-u) ≠ 0 := by
    have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hd_exp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
    convert (hasDerivAt_neg u).exp using 1
    ring
  have hd_inner : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-u)) u := by
    convert (hasDerivAt_const u (1 : ℝ)).sub hd_exp_neg using 1
    ring
  have hd_log : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-u) / (1 - Real.exp (-u))) u :=
    hd_inner.log h1x
  have hd_pref : HasDerivAt (fun t : ℝ => -Real.exp t) (-Real.exp u) u :=
    (Real.hasDerivAt_exp u).neg
  have hfun : G_fun_deriv = fun t => (-Real.exp t) * Real.log (1 - Real.exp (-t)) := by
    ext t; simp [G_fun_deriv]
  rw [hfun]
  convert hd_pref.mul hd_log using 1
  have hmul : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold G_fun_deriv2
  field_simp [h1x]
  linear_combination hmul

lemma G_fun_deriv_gt_one {u : ℝ} (hu : 0 < u) : 1 < G_fun_deriv u := by
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := by linarith
  have hne : (1 - x : ℝ) ≠ 1 := by linarith
  have hlog := Real.log_lt_sub_one_of_pos h1x hne
  have hmul : Real.exp u * x = 1 := by
    simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hstep : Real.exp u * Real.log (1 - x) < Real.exp u * (-x) :=
    mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos u)
  simp only [G_fun_deriv]
  linarith

lemma G_fun_deriv2_neg {u : ℝ} (hu : 0 < u) : G_fun_deriv2 u < 0 := by
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := by linarith
  have hne : (1 / (1 - x) : ℝ) ≠ 1 := by
    intro heq
    rw [div_eq_iff (ne_of_gt h1x)] at heq
    linarith
  have hlog := Real.log_lt_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - x)) hne
  have hlog_eq : -Real.log (1 - x) = Real.log (1 / (1 - x)) := by
    rw [one_div, Real.log_inv]
  have hrhs : 1 / (1 - x) - 1 = x / (1 - x) := by
    field_simp [ne_of_gt h1x]
    ring
  have hmul : Real.exp u * x = 1 := by
    simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hstep : Real.exp u * (-Real.log (1 - x)) < Real.exp u * (x / (1 - x)) :=
    mul_lt_mul_of_pos_left (by linarith) (Real.exp_pos u)
  have hsimp : Real.exp u * (x / (1 - x)) = 1 / (1 - x) := by
    field_simp [ne_of_gt h1x]
    exact hmul
  simp only [G_fun_deriv2]
  linarith

lemma G_fun_deriv2_gt_neg_inv {u : ℝ} (hu : 0 < u) : -(1 / u) < G_fun_deriv2 u := by
  have h1 : 1 < G_fun_deriv u := G_fun_deriv_gt_one hu
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := by linarith
  have hexp_gt : u < Real.exp u - 1 := by
    have := Real.add_one_lt_exp (ne_of_gt hu)
    linarith
  have hident : 1 - 1 / (1 - x) = -(1 / (Real.exp u - 1)) := by
    have hmul : Real.exp u * x = 1 := by
      simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hexp_sub : Real.exp u - 1 ≠ 0 := by linarith
    field_simp [ne_of_gt h1x, hexp_sub]
    linear_combination -hmul
  have hinv : 1 / (Real.exp u - 1) < 1 / u :=
    one_div_lt_one_div_of_lt hu hexp_gt
  have hG2 : G_fun_deriv2 u = G_fun_deriv u - 1 / (1 - x) := rfl
  linarith

lemma G_fun_strictMonoOn : StrictMonoOn G_fun (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) G_fun_continuous.continuousOn
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_G_fun hu).deriv]
  linarith [G_fun_deriv_gt_one hu]

lemma G_fun_sub_id_strictMonoOn : StrictMonoOn (fun u => G_fun u - u) (Set.Ici 0) := by
  have hcont : ContinuousOn (fun u => G_fun u - u) (Set.Ici 0) :=
    (G_fun_continuous.sub continuous_id).continuousOn
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) hcont
  intro u hu
  rw [interior_Ici] at hu
  have hd : HasDerivAt (fun t => G_fun t - t) (G_fun_deriv u - 1) u :=
    (hasDerivAt_G_fun hu).sub (hasDerivAt_id u)
  rw [hd.deriv]
  linarith [G_fun_deriv_gt_one hu]

lemma G_fun_deriv_strictAntiOn : StrictAntiOn G_fun_deriv (Set.Ioi 0) := by
  have hcont : ContinuousOn G_fun_deriv (Set.Ioi 0) := fun u hu =>
    (hasDerivAt_G_fun_deriv hu).continuousAt.continuousWithinAt
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0) hcont
  intro u hu
  rw [interior_Ioi] at hu
  rw [(hasDerivAt_G_fun_deriv hu).deriv]
  exact G_fun_deriv2_neg hu

lemma G_deficit_lt_sub {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G_fun s + G_fun σ - G_fun (s + σ) < G_fun s - s := by
  have hlt : G_fun σ - σ < G_fun (s + σ) - (s + σ) :=
    G_fun_sub_id_strictMonoOn (show σ ∈ Set.Ici 0 from le_of_lt hσ)
      (show s + σ ∈ Set.Ici 0 by change (0 : ℝ) ≤ s + σ; linarith) (by linarith)
  linarith

lemma G_deficit_lt_one {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G_fun s + G_fun σ - G_fun (s + σ) < 1 := by
  have h1 := G_deficit_lt_sub hs hσ
  have h2 := G_fun_lt_add_one hs
  linarith

/-- 无积分证明 `G(s) + G(σ) - G(s + σ) < (s + σ) H(s / (s + σ))`：
借助 `J(u) = G(u) + u log u` 在 `(0, ∞)` 上满足 `J''(u) = G''(u) + 1/u > 0`。 -/
lemma G_deficit_lt_H_bin {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ) :
    G_fun s + G_fun σ - G_fun (s + σ) < (s + σ) * H_bin (s / (s + σ)) := by
  let J : ℝ → ℝ := fun u => G_fun u + u * Real.log u
  let J' : ℝ → ℝ := fun u => G_fun_deriv u + Real.log u + 1
  have hJ_cont : Continuous J := G_fun_continuous.add Real.continuous_mul_log
  have hJ_deriv : ∀ u > 0, HasDerivAt J (J' u) u := by
    intro u hu
    have hmul : HasDerivAt (fun t : ℝ => t * Real.log t) (1 * Real.log u + u * u⁻¹) u :=
      (hasDerivAt_id u).mul (Real.hasDerivAt_log (ne_of_gt hu))
    have hmul' : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log u + 1) u := by
      convert hmul using 1
      field_simp [ne_of_gt hu]
    convert (hasDerivAt_G_fun hu).add hmul' using 1
    simp only [J']
    ring
  have hJ'_deriv : ∀ u > 0, HasDerivAt J' (G_fun_deriv2 u + 1 / u) u := by
    intro u hu
    have h1 := (hasDerivAt_G_fun_deriv hu).add (Real.hasDerivAt_log (ne_of_gt hu))
    have h2 := h1.add (hasDerivAt_const u (1 : ℝ))
    convert h2 using 1
    simp [one_div]
  have hJ'_mono : StrictMonoOn J' (Set.Ioi 0) := by
    have hcont : ContinuousOn J' (Set.Ioi 0) := fun u hu =>
      (hJ'_deriv u hu).continuousAt.continuousWithinAt
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
    intro u hu
    rw [interior_Ioi] at hu
    rw [(hJ'_deriv u hu).deriv]
    linarith [G_fun_deriv2_gt_neg_inv hu]
  let g : ℝ → ℝ := fun a => J (a + σ) - J a - J σ
  have hg_cont : ContinuousOn g (Set.Icc 0 s) := by
    have h1 : Continuous (fun a => J (a + σ)) := hJ_cont.comp (continuous_id.add continuous_const)
    exact ((h1.sub hJ_cont).sub continuous_const).continuousOn
  have hg_mono : StrictMonoOn g (Set.Icc 0 s) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont
    intro a ha
    rw [interior_Icc] at ha
    have ha0 : 0 < a := ha.1
    have has0 : 0 < a + σ := by linarith
    have hd1 : HasDerivAt (fun t => J (t + σ)) (J' (a + σ)) a := by
      have hshift : HasDerivAt (fun t : ℝ => t + σ) 1 a := by
        convert (hasDerivAt_id' a).add (hasDerivAt_const a σ) using 1
        ring
      change HasDerivAt (J ∘ fun t : ℝ => t + σ) (J' (a + σ)) a
      convert (hJ_deriv (a + σ) has0).comp a hshift using 1
      ring
    have hd : HasDerivAt g (J' (a + σ) - J' a) a := by
      have hsub := (hd1.sub (hJ_deriv a ha0)).sub (hasDerivAt_const a (J σ))
      convert hsub using 1
      ring
    rw [hd.deriv]
    have hlt : J' a < J' (a + σ) :=
      hJ'_mono (show a ∈ Set.Ioi 0 from ha0) (show a + σ ∈ Set.Ioi 0 from has0) (by linarith)
    linarith
  have hg0 : g 0 = 0 := by simp [g, J, G_fun_zero]
  have hgs : 0 < g s := by
    have := hg_mono ⟨le_refl 0, le_of_lt hs⟩ ⟨le_of_lt hs, le_refl s⟩ hs
    linarith
  -- 展开 `(s + σ) * H_bin (s / (s + σ))`
  have hsu : 0 < s + σ := by linarith
  have h1m : 1 - s / (s + σ) = σ / (s + σ) := by
    field_simp [ne_of_gt hsu]
    ring
  have hH_eq : (s + σ) * H_bin (s / (s + σ)) =
      (s + σ) * Real.log (s + σ) - s * Real.log s - σ * Real.log σ := by
    simp only [H_bin, h1m]
    rw [Real.log_div (ne_of_gt hs) (ne_of_gt hsu), Real.log_div (ne_of_gt hσ) (ne_of_gt hsu)]
    field_simp [ne_of_gt hsu]
    ring
  rw [hH_eq]
  simp only [g, J] at hgs
  linarith

/-- `W0_fun` 在 `[0, ∞)` 上严格递增（Costa–Sadhu 第 6 节初等导数证明）。 -/
lemma W0_fun_strictMonoOn : StrictMonoOn W0_fun (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) W0_fun_continuous.continuousOn
  intro v hv
  rw [interior_Ici] at hv
  have hv0 : 0 < v := hv
  set z := Real.exp (-v)
  have hz0 : 0 < z := Real.exp_pos (-v)
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q := gTuned z
  have hq0 : 0 < q := gTuned_pos hz0 hz1
  have hq1 : q < 1 := gTuned_lt_one hz0 hz1
  have hfun : W0_fun = fun u => Real.exp (2 * u) * H_bin (gTuned (Real.exp (-u))) :=
    funext W0_fun_eq
  have hd_e2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * v)) v := by
    have h2 : HasDerivAt (fun u : ℝ => 2 * u) 2 v := by
      convert (hasDerivAt_id' v).const_mul (2 : ℝ) using 1
      ring
    convert h2.exp using 1
    ring
  have hd_z : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-z) v := by
    convert (hasDerivAt_neg v).exp using 1
    change -Real.exp (-v) = Real.exp (-v) * -1
    ring
  have hd_g : HasDerivAt (fun u : ℝ => gTuned (Real.exp (-u))) ((2 * rTuned_y z z) * (-z)) v := by
    change HasDerivAt (gTuned ∘ fun u => Real.exp (-u)) _ v
    exact (hasDerivAt_gTuned z).comp v hd_z
  have hd_H : HasDerivAt (fun u : ℝ => H_bin (gTuned (Real.exp (-u))))
      (H_bin_deriv q * ((2 * rTuned_y z z) * (-z))) v := by
    change HasDerivAt (H_bin ∘ fun u => gTuned (Real.exp (-u))) _ v
    exact (hasDerivAt_H_bin hq0 hq1).comp v hd_g
  have hd_W : HasDerivAt W0_fun
      (2 * Real.exp (2 * v) * (-Real.log (1 - q) + tau0 * z ^ 3 * (1 - z) * H_bin_deriv q)) v := by
    rw [hfun]
    convert hd_e2.mul hd_H using 1
    have hHeq := H_bin_eq_mul_deriv_sub_log q
    have hq_rel : 2 * rTuned_y z z * z = 2 * q - 2 * tau0 * z ^ 3 * (1 - z) := by
      simp only [q, gTuned, rTuned, rTuned_y]
      ring
    rw [hHeq]
    linear_combination Real.exp (2 * v) * H_bin_deriv q * hq_rel
  rw [hd_W.deriv]
  have hlog_neg : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
  have hfactor : 0 < -Real.log (1 - q) + tau0 * z ^ 3 * (1 - z) * H_bin_deriv q := by
    by_cases hq_half : q ≤ 1 / 2
    · have hHd : 0 ≤ H_bin_deriv q := H_bin_deriv_nonneg hq0 hq_half
      have htau0 := tau0_pos
      have h1z : 0 < 1 - z := by linarith
      have hterm : 0 ≤ tau0 * z ^ 3 * (1 - z) * H_bin_deriv q := by positivity
      linarith
    · push Not at hq_half
      have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 hq1
      have hHd_gt : Real.log (1 - q) < H_bin_deriv q := by
        simp only [H_bin_deriv]; linarith
      have hcoeff_pos : 0 < tau0 * z ^ 3 * (1 - z) := by
        have htau0 := tau0_pos
        have h1z0 : 0 < 1 - z := by linarith
        positivity
      have hcoeff_lt : tau0 * z ^ 3 * (1 - z) < 1 := by
        have htau1 : tau0 < 1 := tau0_lt_one
        have hz3 : z ^ 3 < 1 := pow_lt_one₀ (le_of_lt hz0) hz1 (by norm_num)
        have h1z : 1 - z < 1 := by linarith
        have h1z0 : 0 < 1 - z := by linarith
        have hz30 : 0 < z ^ 3 := by positivity
        have hstep1 : tau0 * z ^ 3 < 1 * 1 := by nlinarith
        nlinarith
      have h1 : tau0 * z ^ 3 * (1 - z) * Real.log (1 - q) <
          tau0 * z ^ 3 * (1 - z) * H_bin_deriv q :=
        mul_lt_mul_of_pos_left hHd_gt hcoeff_pos
      have h2 : Real.log (1 - q) < tau0 * z ^ 3 * (1 - z) * Real.log (1 - q) := by
        nlinarith
      linarith
  have he2 : 0 < Real.exp (2 * v) := Real.exp_pos (2 * v)
  positivity

/-! ### 4. 一维全局不等式的解析尾部证明（`(0, 1/1000]` 与 `[8, ∞)`） -/

private lemma log_1000_gt_6 : (6 : ℝ) < Real.log 1000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp6]
  have hpow : Real.exp 1 ^ 6 < 3 ^ 6 := by
    gcongr
  norm_num at hpow
  linarith

private lemma log_two_lt_seven_tenths : Real.log 2 < 7 / 10 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma G_fun_le_small {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 1000) :
    G_fun v ≤ v + (1000 / 999 : ℝ) * v * (v - Real.log v) := by
  rw [G_fun_formula]
  have h1 : v * Real.exp (-v) ≤ 1 - Real.exp (-v) := by
    have h := Real.add_one_le_exp v
    have hmul : (v + 1) * Real.exp (-v) ≤ Real.exp v * Real.exp (-v) :=
      mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos (-v)))
    have hcancel : Real.exp v * Real.exp (-v) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hlog : -Real.log (1 - Real.exp (-v)) ≤ v - Real.log v := by
    have hlt := Real.log_le_log (mul_pos hv0 (Real.exp_pos (-v))) h1
    rw [Real.log_mul (ne_of_gt hv0) (ne_of_gt (Real.exp_pos (-v))), Real.log_exp] at hlt
    linarith
  have hexp_le : Real.exp v ≤ 1000 / 999 := by
    have h := Real.add_one_le_exp (-v)
    have h999 : (999 / 1000 : ℝ) ≤ Real.exp (-v) := by linarith
    have hmul : (999 / 1000 : ℝ) * Real.exp v ≤ Real.exp (-v) * Real.exp v :=
      mul_le_mul_of_nonneg_right h999 (le_of_lt (Real.exp_pos v))
    have hcancel : Real.exp (-v) * Real.exp v = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith
  have hexp_sub : Real.exp v - 1 ≤ (1000 / 999 : ℝ) * v := by
    have h := Real.add_one_le_exp (-v)
    have hmul : (-v + 1) * Real.exp v ≤ Real.exp (-v) * Real.exp v :=
      mul_le_mul_of_nonneg_right h (le_of_lt (Real.exp_pos v))
    have hcancel : Real.exp (-v) * Real.exp v = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hle1 : Real.exp v - 1 ≤ v * Real.exp v := by linarith
    have hle2 : v * Real.exp v ≤ v * (1000 / 999) :=
      mul_le_mul_of_nonneg_left hexp_le (le_of_lt hv0)
    linarith
  have h1x_pos : 0 < 1 - Real.exp (-v) := by
    have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1x_lt : 1 - Real.exp (-v) < 1 := by
    have : 0 < Real.exp (-v) := Real.exp_pos (-v)
    linarith
  have hneg_log_pos : 0 ≤ -Real.log (1 - Real.exp (-v)) := by
    have : Real.log (1 - Real.exp (-v)) < 0 := Real.log_neg h1x_pos h1x_lt
    linarith
  have hexp_sub_pos : 0 ≤ Real.exp v - 1 := by
    have : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv0
    linarith
  have hprod : (Real.exp v - 1) * (-Real.log (1 - Real.exp (-v))) ≤
      ((1000 / 999 : ℝ) * v) * (v - Real.log v) :=
    mul_le_mul hexp_sub hlog hneg_log_pos (by positivity)
  linarith

/-- 对任意 `v > 0`，`e^{2v}(1 - g_{ℓ₀}(e^{-v})) ≥ 2v` 且 `1 - g_{ℓ₀}(e^{-v}) ≤ 2v`。 -/
private lemma r_w_bounds {v : ℝ} (hv0 : 0 < v) :
    2 * v ≤ Real.exp (2 * v) * (1 - gTuned (Real.exp (-v))) ∧
    1 - gTuned (Real.exp (-v)) ≤ 2 * v := by
  set z := Real.exp (-v)
  have hz0 : 0 < z := Real.exp_pos (-v)
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hz2 : Real.exp (2 * v) * z ^ 2 = 1 := by
    simp only [z]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    have : 2 * v + (-v + -v) = 0 := by ring
    rw [this, Real.exp_zero]
  constructor
  · have hrew : Real.exp (2 * v) * (1 - gTuned z) =
        Real.exp (2 * v) - 1 - tau0 * (1 - z) ^ 2 := by
      simp only [gTuned, rTuned]
      linear_combination -(1 + tau0 * (1 - z) ^ 2) * hz2
    rw [hrew]
    have htaylor : 1 + 2 * v + (2 * v) ^ 2 / 2 ≤ Real.exp (2 * v) := by
      have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * v) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    have h1z_nn : 0 ≤ 1 - z := by linarith
    have h1z_le : 1 - z ≤ v := by
      have := Real.add_one_le_exp (-v)
      linarith
    have hsq : (1 - z) ^ 2 ≤ v ^ 2 := by nlinarith
    have htau1 : tau0 ≤ 1 := le_of_lt tau0_lt_one
    have htau_sq : tau0 * (1 - z) ^ 2 ≤ v ^ 2 := by nlinarith
    nlinarith
  · have hge : Real.exp (-2 * v) ≤ gTuned z := by
      simp only [gTuned, rTuned, z]
      have hsq : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
        rw [← Real.exp_add]; ring_nf
      rw [hsq]
      have htau0 := le_of_lt tau0_pos
      have hW : 1 ≤ 1 + tau0 * (1 - Real.exp (-v)) * (1 - Real.exp (-v)) := by
        have : 0 ≤ tau0 * (1 - Real.exp (-v)) * (1 - Real.exp (-v)) := by
          have : 0 ≤ 1 - Real.exp (-v) := by linarith
          positivity
        linarith
      nlinarith [Real.exp_pos (-2 * v)]
    have hexp_lb : 1 - 2 * v ≤ Real.exp (-2 * v) := by
      have := Real.add_one_le_exp (-2 * v)
      linarith
    linarith

/-- 解析尾部 1：`W0_fun v ≥ (8/5) * G_fun v` 在 `(0, 1/1000]` 与 `[8, ∞)` 成立，
故只需验证 `[1/1000, 8]`。 -/
lemma W0_ge_eight_fifths_G_of_mid
    (hmid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v) :
    ∀ v > 0, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v := by
  intro v hv0
  by_cases hv_small : v ≤ 1 / 1000
  · -- 小 `v` 尾部：`(0, 1/1000]`
    have hG := G_fun_le_small hv0 hv_small
    set z := Real.exp (-v)
    have hz0 : 0 < z := Real.exp_pos (-v)
    have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    set rv := 1 - gTuned z
    have hrv0 : 0 < rv := by linarith [gTuned_lt_one hz0 hz1]
    have hrv1 : rv < 1 := by linarith [gTuned_pos hz0 hz1]
    have ⟨herv, hrv_le⟩ := r_w_bounds hv0
    have hH_lb : rv * (-Real.log rv + (1 - rv)) ≤ H_bin rv := by
      have hlog : Real.log (1 - rv) ≤ -rv := by
        have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - rv)
        linarith
      have h1 : (1 - rv) * rv ≤ -((1 - rv) * Real.log (1 - rv)) := by nlinarith
      simp only [H_bin]
      linarith
    have hlog_rv : Real.log rv ≤ Real.log (2 * v) := Real.log_le_log hrv0 hrv_le
    have hbr_ge : -Real.log (2 * v) + (1 - 2 * v) ≤ -Real.log rv + (1 - rv) := by linarith
    have hbr_nn : 0 ≤ -Real.log (2 * v) + (1 - 2 * v) := by
      have : Real.log (2 * v) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    have hW_lb : 2 * v * (-Real.log (2 * v) + (1 - 2 * v)) ≤ W0_fun v := by
      rw [W0_fun_eq, ← H_bin_symm (gTuned z)]
      have hstep1 : Real.exp (2 * v) * (rv * (-Real.log rv + (1 - rv))) ≤
          Real.exp (2 * v) * H_bin rv :=
        mul_le_mul_of_nonneg_left hH_lb (le_of_lt (Real.exp_pos (2 * v)))
      have hstep2 : 2 * v * (-Real.log (2 * v) + (1 - 2 * v)) ≤
          (Real.exp (2 * v) * rv) * (-Real.log rv + (1 - rv)) :=
        mul_le_mul herv hbr_ge hbr_nn (by positivity)
      linarith
    have hlog2v : Real.log (2 * v) = Real.log 2 + Real.log v :=
      Real.log_mul (by norm_num) (ne_of_gt hv0)
    have hneglog : 6 < -Real.log v := by
      have h1 : Real.log v ≤ Real.log (1 / 1000) := Real.log_le_log hv0 hv_small
      have h2 : Real.log (1 / 1000 : ℝ) = -Real.log 1000 := by
        rw [one_div, Real.log_inv]
      linarith [log_1000_gt_6]
    have hlog2 := log_two_lt_seven_tenths
    have hcoeff : (8 / 5 : ℝ) * (1 + (1000 / 999 : ℝ) * (v - Real.log v)) ≤
        2 * (-Real.log (2 * v) + (1 - 2 * v)) := by
      rw [hlog2v]
      linarith
    have hmul : v * ((8 / 5 : ℝ) * (1 + (1000 / 999 : ℝ) * (v - Real.log v))) ≤
        v * (2 * (-Real.log (2 * v) + (1 - 2 * v))) :=
      mul_le_mul_of_nonneg_left hcoeff (le_of_lt hv0)
    linarith
  · push Not at hv_small
    by_cases hv_large : v ≤ 8
    · exact hmid v ⟨le_of_lt hv_small, hv_large⟩
    · -- 大 `v` 尾部：`[8, ∞)`
      push Not at hv_large
      set z := Real.exp (-v)
      have hz0 : 0 < z := Real.exp_pos (-v)
      have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      set q := gTuned z
      have hq0 : 0 < q := gTuned_pos hz0 hz1
      have hq1 : q < 1 := gTuned_lt_one hz0 hz1
      have hq_lb : Real.exp (-2 * v) ≤ q := by
        simp only [q, gTuned, rTuned, z]
        have hsq : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq]
        have htau0 := le_of_lt tau0_pos
        have h1z : 0 ≤ 1 - Real.exp (-v) := by linarith
        have hW : 1 ≤ 1 + tau0 * (1 - Real.exp (-v)) * (1 - Real.exp (-v)) := by
          have : 0 ≤ tau0 * (1 - Real.exp (-v)) * (1 - Real.exp (-v)) := by positivity
          linarith
        nlinarith [Real.exp_pos (-2 * v)]
      have hq_ub : q ≤ Real.exp (-2 * v) * (1 + tau0) := by
        simp only [q, gTuned, rTuned, z]
        have hsq : Real.exp (-v) * Real.exp (-v) = Real.exp (-2 * v) := by
          rw [← Real.exp_add]; ring_nf
        rw [hsq]
        have htau0 := le_of_lt tau0_pos
        have h1z0 : 0 ≤ 1 - Real.exp (-v) := by linarith
        have h1z1 : 1 - Real.exp (-v) ≤ 1 := by linarith
        have hW : 1 + tau0 * (1 - Real.exp (-v)) * (1 - Real.exp (-v)) ≤ 1 + tau0 := by
          have : (1 - Real.exp (-v)) * (1 - Real.exp (-v)) ≤ 1 := by nlinarith
          nlinarith
        exact mul_le_mul_of_nonneg_left hW (le_of_lt (Real.exp_pos (-2 * v)))
      have heq_ge : 1 ≤ Real.exp (2 * v) * q := by
        have hmul := mul_le_mul_of_nonneg_left hq_lb (le_of_lt (Real.exp_pos (2 * v)))
        have hcancel : Real.exp (2 * v) * Real.exp (-2 * v) = 1 := by
          rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
        linarith
      have hlogq : Real.log q ≤ -2 * v + tau0 := by
        have h1 : Real.log q ≤ Real.log (Real.exp (-2 * v) * (1 + tau0)) :=
          Real.log_le_log hq0 hq_ub
        have htau0 := tau0_pos
        rw [Real.log_mul (ne_of_gt (Real.exp_pos (-2 * v))) (by linarith), Real.log_exp] at h1
        have h2 : Real.log (1 + tau0) ≤ tau0 := by
          have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + tau0)
          linarith
        linarith
      have hH_lb : q * (-Real.log q) ≤ H_bin q := by
        have : Real.log (1 - q) < 0 := Real.log_neg (by linarith) (by linarith)
        simp only [H_bin]
        nlinarith
      have hW_lb : 2 * v - tau0 ≤ W0_fun v := by
        rw [W0_fun_eq]
        have h1 : Real.exp (2 * v) * (q * (-Real.log q)) ≤ Real.exp (2 * v) * H_bin q :=
          mul_le_mul_of_nonneg_left hH_lb (le_of_lt (Real.exp_pos (2 * v)))
        have h2 : 1 * (2 * v - tau0) ≤ (Real.exp (2 * v) * q) * (-Real.log q) := by
          have htau1 := tau0_lt_one
          exact mul_le_mul heq_ge (by linarith) (by linarith) (by positivity)
        linarith
      have hG_ub : G_fun v < v + 1 := G_fun_lt_add_one hv0
      have htau_half : tau0 < 1 / 2 := by norm_num [tau0, ell0]
      linarith

/-- 解析尾部 2：`G_fun (16 * v) ≥ (178/25) * G_fun v` 在 `(0, 1/1000]` 与 `[8, ∞)` 成立，
故只需验证 `[1/1000, 8]`。 -/
lemma G16_ge_of_mid
    (hmid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (178 / 25 : ℝ) * G_fun v ≤ G_fun (16 * v)) :
    ∀ v > 0, (178 / 25 : ℝ) * G_fun v ≤ G_fun (16 * v) := by
  intro v hv0
  by_cases hv_small : v ≤ 1 / 1000
  · -- 小 `v` 尾部：`(0, 1/1000]`
    have hG := G_fun_le_small hv0 hv_small
    set u := 16 * v
    have hu0 : 0 < u := by positivity
    have hu1 : u < 1 := by simp only [u]; linarith
    have hGu_lb : u * (1 - Real.log u) ≤ G_fun u := by
      rw [G_fun_formula]
      have hexp_ge : u ≤ Real.exp u - 1 := by
        have := Real.add_one_le_exp u; linarith
      have h1x_pos : 0 < 1 - Real.exp (-u) := by
        have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have h1x_le : 1 - Real.exp (-u) ≤ u := by
        have := Real.add_one_le_exp (-u); linarith
      have hlog : -Real.log u ≤ -Real.log (1 - Real.exp (-u)) := by
        have := Real.log_le_log h1x_pos h1x_le
        linarith
      have hneg_logu : 0 ≤ -Real.log u := by
        have := Real.log_neg hu0 hu1; linarith
      have hprod : u * (-Real.log u) ≤ (Real.exp u - 1) * (-Real.log (1 - Real.exp (-u))) :=
        mul_le_mul hexp_ge hlog hneg_logu (by linarith)
      linarith
    have hlog16v : Real.log u = 4 * Real.log 2 + Real.log v := by
      simp only [u]
      rw [Real.log_mul (by norm_num) (ne_of_gt hv0)]
      have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
      rw [h16, Real.log_pow]
      norm_num
    have hneglog : 6 < -Real.log v := by
      have h1 : Real.log v ≤ Real.log (1 / 1000) := Real.log_le_log hv0 hv_small
      have h2 : Real.log (1 / 1000 : ℝ) = -Real.log 1000 := by
        rw [one_div, Real.log_inv]
      linarith [log_1000_gt_6]
    have hlog2 := log_two_lt_seven_tenths
    have hcoeff : (178 / 25 : ℝ) * (1 + (1000 / 999 : ℝ) * (v - Real.log v)) ≤
        16 * (1 - Real.log u) := by
      rw [hlog16v]
      linarith
    have hmul : v * ((178 / 25 : ℝ) * (1 + (1000 / 999 : ℝ) * (v - Real.log v))) ≤
        v * (16 * (1 - Real.log u)) :=
      mul_le_mul_of_nonneg_left hcoeff (le_of_lt hv0)
    have hGu_lb' : v * (16 * (1 - Real.log u)) ≤ G_fun (16 * v) := by
      have : v * (16 * (1 - Real.log u)) = u * (1 - Real.log u) := by simp only [u]; ring
      linarith
    linarith
  · push Not at hv_small
    by_cases hv_large : v ≤ 8
    · exact hmid v ⟨le_of_lt hv_small, hv_large⟩
    · -- 大 `v` 尾部：`[8, ∞)`
      push Not at hv_large
      have h1 : 16 * v < G_fun (16 * v) := G_fun_gt_id (by linarith)
      have h2 : G_fun v < v + 1 := G_fun_lt_add_one hv0
      linarith

/-! ### 5. 混合不等式解析归约定理 `mixture_from_compact`（Costa–Sadhu Lemma 6.2） -/

/-- 混合不等式的纯解析归约（Costa–Sadhu Lemma 6.2 Cases 1–3）：
只需 `@cert-engine` 提供有限紧区间 `[1/1000, 8]` 上的两条 1D 证书、三条标量不等式
与紧矩形 `[1/2048, 17] × [0, 15/17]` 上 `F0_fun ≥ 0` 的 2D 证书，即可推出全正方形 `[0, 1]^2`
上的逐点混合不等式。 -/
theorem mixture_from_compact
    (m α β : ℝ)
    (hm : 0 < m)
    (hα : 1 / (2 * m) ≤ α)
    (hβ : 0 < β)
    (hW0_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v)
    (hG16_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (178 / 25 : ℝ) * G_fun v ≤ G_fun (16 * v))
    (hScalar1 : 1 / (2 * m) < (8 * β / 5) * Real.sqrt (178 / 25))
    (hScalar2 : 1 / (2 * m) < β * W0_fun 2)
    (hScalar3 : 1 / (2 * m) < 8 * β * Real.log 2)
    (hCompact : ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 17, ∀ ξ ∈ Set.Icc (0 : ℝ) (15 / 17),
      0 ≤ F0_fun m α β (t * (1 - ξ)) (t * (1 + ξ))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      2 * m * (α * H_bin (x * y) +
        β * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥
        x * H_bin y + y * H_bin x := by
  have hW0_all : ∀ v > 0, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v :=
    W0_ge_eight_fifths_G_of_mid hW0_mid
  have hG16_all : ∀ v > 0, (178 / 25 : ℝ) * G_fun v ≤ G_fun (16 * v) :=
    G16_ge_of_mid hG16_mid
  -- 先证明对数坐标下 `0 < s ≤ σ` 时 `0 ≤ F0_fun m α β s σ`
  have hF0_nonneg : ∀ s σ : ℝ, 0 < s → s ≤ σ → 0 ≤ F0_fun m α β s σ := by
    intro s σ hs hsσ
    have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
    have hδ : 0 ≤ α - 1 / (2 * m) := by linarith
    have hGu_pos : 0 < G_fun (s + σ) := G_fun_pos (by linarith)
    set D := G_fun s + G_fun σ - G_fun (s + σ)
    have hF0_rew : F0_fun m α β s σ =
        (α - 1 / (2 * m)) * G_fun (s + σ) - D / (2 * m) + β * Real.sqrt (W0_fun s * W0_fun σ) := by
      simp only [F0_fun, D]
      field_simp [ne_of_gt hm]
      ring
    rw [hF0_rew]
    have hδG : 0 ≤ (α - 1 / (2 * m)) * G_fun (s + σ) := mul_nonneg hδ (le_of_lt hGu_pos)
    by_cases hcase1 : (178 / 25 : ℝ) * G_fun s ≤ G_fun σ
    · -- Case 1: `G(σ) ≥ (178/25) * G(s)`
      have hGs_pos : 0 < G_fun s := G_fun_pos hs
      have hGσ_pos : 0 < G_fun σ := G_fun_pos hσ
      have hD_lt : D < G_fun s := by
        have := G_deficit_lt_sub hs hσ
        linarith
      have hWs := hW0_all s hs
      have hWσ := hW0_all σ hσ
      have hprod_ge : ((8 / 5 : ℝ) ^ 2 * (178 / 25 : ℝ)) * (G_fun s) ^ 2 ≤ W0_fun s * W0_fun σ := by
        have h1 : ((8 / 5 : ℝ) * G_fun s) * ((8 / 5 : ℝ) * G_fun σ) ≤ W0_fun s * W0_fun σ :=
          mul_le_mul hWs hWσ (by positivity) (le_of_lt (W0_fun_pos hs))
        have h2 : ((8 / 5 : ℝ) ^ 2 * (178 / 25 : ℝ)) * (G_fun s) ^ 2 ≤
            ((8 / 5 : ℝ) * G_fun s) * ((8 / 5 : ℝ) * G_fun σ) := by
          nlinarith
        linarith
      have hsqrt_ge :
          (8 / 5 : ℝ) * Real.sqrt (178 / 25) * G_fun s ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
        have hlhs : Real.sqrt (((8 / 5 : ℝ) ^ 2 * (178 / 25 : ℝ)) * (G_fun s) ^ 2) =
            (8 / 5 : ℝ) * Real.sqrt (178 / 25) * G_fun s := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
              Real.sqrt_sq (by norm_num), Real.sqrt_sq (le_of_lt hGs_pos)]
        rw [← hlhs]
        exact Real.sqrt_le_sqrt hprod_ge
      have hD_div : D / (2 * m) < G_fun s * (1 / (2 * m)) := by
        rw [div_eq_mul_inv, one_div]
        exact mul_lt_mul_of_pos_right hD_lt (inv_pos.mpr (by linarith))
      have hβ_mul : G_fun s * ((8 * β / 5) * Real.sqrt (178 / 25)) ≤
          β * Real.sqrt (W0_fun s * W0_fun σ) := by
        have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hβ)
        linarith
      have hmargin : 0 < G_fun s * ((8 * β / 5) * Real.sqrt (178 / 25) - 1 / (2 * m)) :=
        mul_pos hGs_pos (by linarith)
      linarith
    · push Not at hcase1
      by_cases hcase2 : 2 ≤ s
      · -- Case 2: `2 ≤ s ≤ σ`
        have hD_lt : D < 1 := G_deficit_lt_one hs hσ
        have hWs : W0_fun 2 ≤ W0_fun s :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hs) hcase2
        have hWσ : W0_fun 2 ≤ W0_fun σ :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hσ) (le_trans hcase2 hsσ)
        have hW2_pos : 0 < W0_fun 2 := W0_fun_pos (by norm_num)
        have hsqrt_ge : W0_fun 2 ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
          rw [← Real.sqrt_sq (le_of_lt hW2_pos), sq]
          exact Real.sqrt_le_sqrt (mul_le_mul hWs hWσ (le_of_lt hW2_pos) (le_of_lt (W0_fun_pos hs)))
        have hD_div : D / (2 * m) < 1 / (2 * m) :=
          div_lt_div_of_pos_right hD_lt (by linarith)
        have hβ_mul : β * W0_fun 2 ≤ β * Real.sqrt (W0_fun s * W0_fun σ) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hβ)
        linarith
      · push Not at hcase2
        by_cases hcase3 : σ ≤ 1 / 1024
        · -- Case 3: `0 < s ≤ σ ≤ 2^{-10}`
          set u := s + σ
          have hu0 : 0 < u := by linarith
          have hu_le : u ≤ 1 / 512 := by simp only [u]; linarith
          have hlam0 : 0 ≤ s / u := div_nonneg (le_of_lt hs) (le_of_lt hu0)
          have hlam1 : s / u ≤ 1 := (div_le_one hu0).mpr (by linarith)
          have h1m : 1 - s / u = σ / u := by
            field_simp [ne_of_gt hu0]; simp only [u]; ring
          have hD_lt : D < 2 * Real.sqrt (s * σ) := by
            have h1 := G_deficit_lt_H_bin hs hσ
            have h2 := H_bin_le_two_mul_sqrt hlam0 hlam1
            have h3 : u * (2 * Real.sqrt ((s / u) * (1 - s / u))) = 2 * Real.sqrt (s * σ) := by
              rw [h1m]
              have hprod : (s / u) * (σ / u) = (s * σ) / u ^ 2 := by rw [div_mul_div_comm, sq]
              rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hu0)]
              field_simp [ne_of_gt hu0]
            have h4 : u * H_bin (s / u) ≤ u * (2 * Real.sqrt ((s / u) * (1 - s / u))) :=
              mul_le_mul_of_nonneg_left h2 (le_of_lt hu0)
            linarith
          have hW_small : ∀ w : ℝ, 0 < w → w ≤ u → 2 * w * (8 * Real.log 2) ≤ W0_fun w := by
            intro w hw0 hwu
            set z := Real.exp (-w)
            have hz0 : 0 < z := Real.exp_pos (-w)
            have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
            set rw_ := 1 - gTuned z
            have hrw0 : 0 < rw_ := by linarith [gTuned_lt_one hz0 hz1]
            have hrw1 : rw_ < 1 := by linarith [gTuned_pos hz0 hz1]
            have ⟨herw, hrw_le⟩ := r_w_bounds hw0
            have hH_lb : rw_ * (-Real.log rw_) ≤ H_bin rw_ := by
              have : Real.log (1 - rw_) < 0 := Real.log_neg (by linarith) (by linarith)
              simp only [H_bin]; nlinarith
            have hlog_ge : 8 * Real.log 2 ≤ -Real.log rw_ := by
              have h1 : rw_ ≤ 1 / 256 := by linarith
              have h2 : Real.log rw_ ≤ Real.log (1 / 256) := Real.log_le_log hrw0 h1
              have h256 : Real.log (1 / 256 : ℝ) = -(8 * Real.log 2) := by
                rw [one_div, Real.log_inv]
                have h28 : (256 : ℝ) = 2 ^ 8 := by norm_num
                rw [h28, Real.log_pow]
                norm_num
              linarith
            have h8log2 : 0 ≤ 8 * Real.log 2 := by
              have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
              linarith
            rw [W0_fun_eq, ← H_bin_symm (gTuned z)]
            have h1 : Real.exp (2 * w) * (rw_ * (-Real.log rw_)) ≤ Real.exp (2 * w) * H_bin rw_ :=
              mul_le_mul_of_nonneg_left hH_lb (le_of_lt (Real.exp_pos (2 * w)))
            have h2 : 2 * w * (8 * Real.log 2) ≤ (Real.exp (2 * w) * rw_) * (-Real.log rw_) :=
              mul_le_mul herw hlog_ge h8log2 (by positivity)
            linarith
          have hWs := hW_small s hs (by linarith)
          have hWσ := hW_small σ hσ (by linarith)
          have h8log2 : 0 < 8 * Real.log 2 := by
            have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
            linarith
          have hsqrt_ge : 2 * (8 * Real.log 2) * Real.sqrt (s * σ) ≤
              Real.sqrt (W0_fun s * W0_fun σ) := by
            have hprod : (2 * (8 * Real.log 2)) ^ 2 * (s * σ) ≤ W0_fun s * W0_fun σ := by
              have h1 := mul_le_mul hWs hWσ (by positivity) (le_of_lt (W0_fun_pos hs))
              linarith
            have hlhs : Real.sqrt ((2 * (8 * Real.log 2)) ^ 2 * (s * σ)) =
                2 * (8 * Real.log 2) * Real.sqrt (s * σ) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
            rw [← hlhs]
            exact Real.sqrt_le_sqrt hprod
          have hD_div : D / (2 * m) < 2 * Real.sqrt (s * σ) * (1 / (2 * m)) := by
            rw [div_eq_mul_inv, one_div]
            exact mul_lt_mul_of_pos_right hD_lt (inv_pos.mpr (by linarith))
          have hβ_mul : 2 * Real.sqrt (s * σ) * (8 * β * Real.log 2) ≤
              β * Real.sqrt (W0_fun s * W0_fun σ) := by
            have := mul_le_mul_of_nonneg_left hsqrt_ge (le_of_lt hβ)
            linarith
          have hsσ_sqrt : 0 < Real.sqrt (s * σ) := Real.sqrt_pos.mpr (mul_pos hs hσ)
          have hmargin : 0 < 2 * Real.sqrt (s * σ) * (8 * β * Real.log 2 - 1 / (2 * m)) :=
            mul_pos (by positivity) (by linarith)
          linarith
        · -- 剩余紧集 `[1/2048, 17] × [0, 15/17]`
          push Not at hcase3
          have hσ_lt_16s : σ < 16 * s := by
            by_contra hge
            push Not at hge
            have h1 : G_fun (16 * s) ≤ G_fun σ :=
              G_fun_strictMonoOn.monotoneOn
                (show 16 * s ∈ Set.Ici 0 by change (0 : ℝ) ≤ 16 * s; linarith)
                (show σ ∈ Set.Ici 0 from le_of_lt hσ) hge
            have h2 := hG16_all s hs
            linarith
          set t := (s + σ) / 2
          set ξ := (σ - s) / (s + σ)
          have ht_lo : (1 : ℝ) / 2048 ≤ t := by simp only [t]; linarith
          have ht_hi : t ≤ 17 := by simp only [t]; linarith
          have hξ_lo : 0 ≤ ξ := div_nonneg (by linarith) (by linarith)
          have hξ_hi : ξ ≤ 15 / 17 := by
            simp only [ξ]
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]
            linarith
          have hs_eq : t * (1 - ξ) = s := by
            simp only [t, ξ]; field_simp [show s + σ ≠ 0 by linarith]; ring
          have hσ_eq : t * (1 + ξ) = σ := by
            simp only [t, ξ]; field_simp [show s + σ ≠ 0 by linarith]; ring
          have hc := hCompact t ⟨ht_lo, ht_hi⟩ ξ ⟨hξ_lo, hξ_hi⟩
          rw [hs_eq, hσ_eq, hF0_rew] at hc
          exact hc
  -- 从 `0 < y ≤ x < 1` 还原到 `[0, 1]^2`
  have hmain : ∀ x y : ℝ, 0 < y → y ≤ x → x < 1 →
      2 * m * (α * H_bin (x * y) +
        β * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥
        x * H_bin y + y * H_bin x := by
    intro x y hy0 hyx hx1
    have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
    have hy1 : y < 1 := lt_of_le_of_lt hyx hx1
    set s := -Real.log x
    set σ := -Real.log y
    have hs0 : 0 < s := by simp only [s]; linarith [Real.log_neg hx0 hx1]
    have hσ0 : 0 < σ := by simp only [σ]; linarith [Real.log_neg hy0 hy1]
    have hsσ : s ≤ σ := by
      simp only [s, σ]; linarith [Real.log_le_log hy0 hyx]
    have hF := hF0_nonneg s σ hs0 hsσ
    have hexp_s : Real.exp (-s) = x := by simp only [s, neg_neg, Real.exp_log hx0]
    have hexp_σ : Real.exp (-σ) = y := by simp only [σ, neg_neg, Real.exp_log hy0]
    have hexp_pos_s : Real.exp s = x⁻¹ := by
      rw [show s = -(-s) by ring, Real.exp_neg, hexp_s]
    have hexp_pos_σ : Real.exp σ = y⁻¹ := by
      rw [show σ = -(-σ) by ring, Real.exp_neg, hexp_σ]
    have hGs : G_fun s = H_bin x / x := by
      rw [G_fun_eq, hexp_s, hexp_pos_s, inv_mul_eq_div]
    have hGσ : G_fun σ = H_bin y / y := by
      rw [G_fun_eq, hexp_σ, hexp_pos_σ, inv_mul_eq_div]
    have hGsum : G_fun (s + σ) = H_bin (x * y) / (x * y) := by
      rw [G_fun_eq, neg_add, Real.exp_add, Real.exp_add, hexp_s, hexp_σ, hexp_pos_s, hexp_pos_σ]
      field_simp [ne_of_gt hx0, ne_of_gt hy0]
    have hWs : W0_fun s = H_bin (gTuned x) / x ^ 2 := by
      rw [W0_fun_eq, hexp_s, two_mul, Real.exp_add, hexp_pos_s]
      field_simp [ne_of_gt hx0]
    have hWσ : W0_fun σ = H_bin (gTuned y) / y ^ 2 := by
      rw [W0_fun_eq, hexp_σ, two_mul, Real.exp_add, hexp_pos_σ]
      field_simp [ne_of_gt hy0]
    have hHgx : 0 ≤ H_bin (gTuned x) :=
      H_bin_nonneg (le_of_lt (gTuned_pos hx0 hx1)) (le_of_lt (gTuned_lt_one hx0 hx1))
    have hHgy : 0 ≤ H_bin (gTuned y) :=
      H_bin_nonneg (le_of_lt (gTuned_pos hy0 hy1)) (le_of_lt (gTuned_lt_one hy0 hy1))
    have hsqrtW : Real.sqrt (W0_fun s * W0_fun σ) =
        Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y) := by
      rw [hWs, hWσ]
      have hrew : H_bin (gTuned x) / x ^ 2 * (H_bin (gTuned y) / y ^ 2) =
          (H_bin (gTuned x) * H_bin (gTuned y)) / (x * y) ^ 2 := by ring
      rw [hrew, Real.sqrt_div (mul_nonneg hHgx hHgy), Real.sqrt_mul hHgx,
          Real.sqrt_sq (le_of_lt (mul_pos hx0 hy0))]
    simp only [F0_fun] at hF
    rw [hGs, hGσ, hGsum, hsqrtW] at hF
    have hmul : 0 ≤ (2 * m * (x * y)) *
        (α * (H_bin (x * y) / (x * y)) - (H_bin x / x + H_bin y / y) / (2 * m) +
          β * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y))) :=
      mul_nonneg (by positivity) hF
    have hsimp : (2 * m * (x * y)) *
        (α * (H_bin (x * y) / (x * y)) - (H_bin x / x + H_bin y / y) / (2 * m) +
          β * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y))) =
        2 * m * (α * H_bin (x * y) +
          β * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) -
        (x * H_bin y + y * H_bin x) := by
      field_simp [ne_of_gt hm, ne_of_gt hx0, ne_of_gt hy0]
      ring
    linarith
  -- 处理边界与对称性
  intro x hx y hy
  have h2mα : 1 ≤ 2 * m * α := by
    have := mul_le_mul_of_nonneg_left hα (by linarith : 0 ≤ 2 * m)
    have hcancel : 2 * m * (1 / (2 * m)) = 1 := by field_simp [ne_of_gt hm]
    linarith
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [one_mul, gTuned_one, H_bin_one, Real.sqrt_zero,
      zero_mul, mul_zero, add_zero, ge_iff_le]
    have hHy : 0 ≤ H_bin y := H_bin_nonneg hy.1 hy.2
    nlinarith
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp only [mul_one, one_mul, gTuned_one, H_bin_one, Real.sqrt_zero,
      mul_zero, add_zero, zero_add, ge_iff_le]
    have hHx : 0 ≤ H_bin x := H_bin_nonneg hx.1 hx.2
    nlinarith
  rcases le_total y x with hyx | hxy
  · exact hmain x y hy0 hyx hx1
  · have h := hmain y x hx0 hxy hy1
    rw [mul_comm y x, mul_comm (Real.sqrt (H_bin (gTuned y))), add_comm (y * H_bin x)] at h
    exact h

end

end Proposal4_UnionClosed
