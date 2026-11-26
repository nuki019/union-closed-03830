import LeanResearch.KernelBound

/-!
# Milestone 2（`target_uc_03830`: $c_{\mathrm{UC}} \ge 383/1000$）解析归约与偏导引理

本文件完全复用 Milestone 1 已验证的 `LeanResearch.KernelBound`（$\ell_0 = 1409/2000$，
$\tau_0 = \ell_0^2$，$m_0 = 2468459/4000000$，$G$，$W_0$，`kernel_bound_tuned`），以零 `sorry`、
零 `native_decide`、零自定义公理且不使用无穷级数的方式证明 Milestone 2 的全部解析部分：
1. 精确有理参数常量（`m_target`, `w0_m2`, `w4_m2`, `s_star`, `mu_m2`, `lam_m2`, `gamma_m2`,
   `c_A`, `c_hi`, `c_lo`）及初等标量不等式 `scalar2_m2`、`scalar3_m2`；
2. 五行纯初等正性引理 `phi_A_pos`；
3. 一维辅助不等式的解析尾部归约 `G24_ge_of_mid`（`(0, 1/1000]` 与 `[8, ∞)`）；
4. 对数坐标目标函数 `F_A_fun`、`F_B_fun` 的全正方形归约定理 `ineqA_from_compact` 与
   `ineqB_from_compact`（Cases 1–3 与全部边界条件，紧矩形 `[1/2048, 25] × [0, 23/25]`）；
5. `t` 与 `ξ` 方向的一阶偏导 `HasDerivAt` 引理，供一阶中值区间证书直接调用。
-/

namespace Proposal4_UnionClosed

noncomputable section

/-! ### 1. Milestone 2 精确有理参数与基础标量不等式 -/

/-- Milestone 2 目标零概率上界 `m = 617 / 1000`（对应 `1 - m = 383 / 1000 = 0.3830`） -/
def m_target : ℝ := 617 / 1000

/-- Milestone 2 独立协议混合权重 `w₀' = 4089 / 5000` -/
def w0_m2 : ℝ := 4089 / 5000

/-- Milestone 2 Example 5 混合权重 `w₄' = 911 / 5000` -/
def w4_m2 : ℝ := 911 / 5000

/-- 冻结纤维零概率二阶矩分离阈值 `s_* = 6627 / 10000` -/
def s_star : ℝ := 6627 / 10000

/-- `INEQ A` 二阶矩惩罚系数 `μ = 37 / 2000` -/
def mu_m2 : ℝ := 37 / 2000

/-- $A$-冻结并闭纤维加权熵乘子 `λ = 477 / 50000` -/
def lam_m2 : ℝ := 477 / 50000

/-- 严格盈余因子 `γ = 1 / 100000` -/
def gamma_m2 : ℝ := 1 / 100000

/-- 对数坐标线性系数 `c_A = (1 + γ) / (2m)` -/
def c_A : ℝ := (1 + gamma_m2) / (2 * m_target)

/-- 对数坐标线性系数 `c_hi = (1 + γ + λ(1 + m₀ - s_*)) / (2m)` -/
def c_hi : ℝ := (1 + gamma_m2 + lam_m2 * (1 + m0 - s_star)) / (2 * m_target)

/-- 对数坐标线性系数 `c_lo = (1 + γ - λ(1 + s_* - m₀)) / (2m)` -/
def c_lo : ℝ := (1 + gamma_m2 - lam_m2 * (1 + s_star - m0)) / (2 * m_target)

lemma m_target_pos : 0 < m_target := by norm_num [m_target]
lemma w0_m2_nonneg : 0 ≤ w0_m2 := by norm_num [w0_m2]
lemma w4_m2_pos : 0 < w4_m2 := by norm_num [w4_m2]
lemma w0_add_w4_m2 : w0_m2 + w4_m2 = 1 := by norm_num [w0_m2, w4_m2]
lemma s_star_bounds : 0 ≤ s_star ∧ s_star ≤ 1 := by norm_num [s_star]
lemma mu_m2_pos : 0 < mu_m2 := by norm_num [mu_m2]
lemma lam_m2_pos : 0 < lam_m2 := by norm_num [lam_m2]
lemma gamma_m2_pos : 0 < gamma_m2 := by norm_num [gamma_m2]

lemma c_lo_pos : 0 < c_lo := by
  norm_num [c_lo, gamma_m2, lam_m2, s_star, m0, m_target]

lemma c_lo_lt_c_A : c_lo < c_A := by
  norm_num [c_lo, c_A, gamma_m2, lam_m2, s_star, m0, m_target]

lemma c_A_lt_c_hi : c_A < c_hi := by
  norm_num [c_A, c_hi, gamma_m2, lam_m2, s_star, m0, m_target]

lemma c_hi_lt_w0_m2 : c_hi < w0_m2 := by
  norm_num [c_hi, w0_m2, gamma_m2, lam_m2, s_star, m0, m_target]

lemma c_A_lt_w0_m2 : c_A < w0_m2 := lt_trans c_A_lt_c_hi c_hi_lt_w0_m2

lemma case1_margin_A : c_A < (24 / 5 : ℝ) * w4_m2 := by
  norm_num [c_A, w4_m2, gamma_m2, m_target]

lemma case1_margin_B : c_lo < (24 / 5 : ℝ) * w4_m2 := by
  norm_num [c_lo, w4_m2, gamma_m2, lam_m2, s_star, m0, m_target]

/-- 纯解析标量引理 3：`c_hi < 8 * w4_m2 * Real.log 2`（直接由 `Real.log_two_gt_d9` 证得） -/
lemma scalar3_m2 : c_hi < 8 * w4_m2 * Real.log 2 := by
  have hlog2 : (6931471803 / 10000000000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hw4 : (0 : ℝ) < 8 * w4_m2 := by norm_num [w4_m2]
  have hmul : 8 * w4_m2 * (6931471803 / 10000000000 : ℝ) < 8 * w4_m2 * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2 hw4
  have hnum : c_hi < 8 * w4_m2 * (6931471803 / 10000000000 : ℝ) := by
    norm_num [c_hi, w4_m2, gamma_m2, lam_m2, s_star, m0, m_target]
  linarith

/-- 纯解析标量引理 2：`c_hi < w4_m2 * W0_fun 2`（直接由 `Real.exp_one_gt_d9` 初等证得） -/
lemma scalar2_m2 : c_hi < w4_m2 * W0_fun 2 := by
  have he1 : (27 / 10 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have he2_gt : (7 : ℝ) < Real.exp 2 := by
    have hexp2 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2]
    nlinarith
  set z := Real.exp (-2)
  have hz0 : 0 < z := Real.exp_pos (-2)
  have hz_mul : Real.exp 2 * z = 1 := by
    simp only [z]; rw [← Real.exp_add]; norm_num
  have hz_lt : z < 1 / 7 := by
    have : 7 * z < Real.exp 2 * z := mul_lt_mul_of_pos_right he2_gt hz0
    linarith
  have hz1 : z < 1 := by linarith
  set wf := 1 + tau0 * (1 - z) ^ 2
  set q := gTuned z
  have hq0 : 0 < q := gTuned_pos hz0 hz1
  have hq1 : q < 1 := gTuned_lt_one hz0 hz1
  have htau_lb : (49 / 100 : ℝ) < tau0 := by norm_num [tau0, ell0]
  have htau_ub : tau0 < 1 / 2 := by norm_num [tau0, ell0]
  have h1z_gt : (6 / 7 : ℝ) < 1 - z := by linarith
  have hwf_gt : (136 / 100 : ℝ) < wf := by
    have hsq : (36 / 49 : ℝ) < (1 - z) ^ 2 := by nlinarith
    have hmul : (49 / 100 : ℝ) * (36 / 49) < tau0 * (1 - z) ^ 2 := by nlinarith
    simp only [wf]
    linarith
  have hwf_lt : wf < 3 / 2 := by
    have hsq : (1 - z) ^ 2 < 1 := by nlinarith
    simp only [wf]
    nlinarith
  have hq_eq : q = z ^ 2 * wf := by simp only [q, gTuned, rTuned, wf]; ring
  have hq_lt : q < 1 / 30 := by
    have hz2 : z ^ 2 < 1 / 49 := by nlinarith
    have hwf0 : 0 < wf := by linarith
    rw [hq_eq]
    nlinarith
  have he4_eq : Real.exp 4 * q = wf := by
    have hz4 : Real.exp 4 * z ^ 2 = 1 := by
      simp only [z]
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      norm_num
    rw [hq_eq]
    linear_combination wf * hz4
  have hlogq : Real.log q ≤ -7 / 2 := by
    have hq_ub : q ≤ Real.exp (-4) * (1 + tau0) := by
      have hz2 : z ^ 2 = Real.exp (-4) := by
        simp only [z]; rw [sq, ← Real.exp_add]; norm_num
      have hwf_le : wf ≤ 1 + tau0 := by
        have hsq : (1 - z) ^ 2 ≤ 1 := by nlinarith
        have htau0 := le_of_lt tau0_pos
        simp only [wf]
        nlinarith
      rw [hq_eq, hz2]
      exact mul_le_mul_of_nonneg_left hwf_le (le_of_lt (Real.exp_pos (-4)))
    have h1 := Real.log_le_log hq0 hq_ub
    have htau0 := tau0_pos
    rw [Real.log_mul (ne_of_gt (Real.exp_pos (-4))) (by linarith), Real.log_exp] at h1
    have h2 : Real.log (1 + tau0) ≤ tau0 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + tau0)
      linarith
    linarith
  have hH_lb : q * (134 / 30 : ℝ) ≤ H_bin q := by
    have hlog1q : Real.log (1 - q) ≤ -q := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - q)
      linarith
    have h1 : (1 - q) * q ≤ -((1 - q) * Real.log (1 - q)) := by nlinarith
    have h2 : q * (7 / 2 : ℝ) ≤ -(q * Real.log q) := by nlinarith
    have h3 : (29 / 30 : ℝ) ≤ 1 - q := by linarith
    simp only [H_bin]
    nlinarith
  have hW2_gt : (136 / 100 : ℝ) * (134 / 30) < W0_fun 2 := by
    rw [W0_fun_eq]
    have h22 : (2 * (2 : ℝ)) = 4 := by norm_num
    rw [h22]
    have h1 : Real.exp 4 * (q * (134 / 30 : ℝ)) ≤ Real.exp 4 * H_bin q :=
      mul_le_mul_of_nonneg_left hH_lb (le_of_lt (Real.exp_pos 4))
    have h2 : Real.exp 4 * (q * (134 / 30 : ℝ)) = wf * (134 / 30) := by
      linear_combination (134 / 30 : ℝ) * he4_eq
    linarith
  have hw4 := w4_m2_pos
  have hmul : w4_m2 * ((136 / 100 : ℝ) * (134 / 30)) < w4_m2 * W0_fun 2 :=
    mul_lt_mul_of_pos_left hW2_gt hw4
  have hnum : c_hi < w4_m2 * ((136 / 100 : ℝ) * (134 / 30)) := by
    norm_num [c_hi, w4_m2, gamma_m2, lam_m2, s_star, m0, m_target]
  linarith

/-! ### 2. 五行纯初等正性引理 `phi_A_pos` -/

/-- 五行纯初等引理：对一切 `v > 0`，
`(w0_m2 - c_A) * G_fun v + (mu_m2 / m_target) * (Real.exp (-v) - s_star) > 0`。 -/
theorem phi_A_pos {v : ℝ} (hv : 0 < v) :
    0 < (w0_m2 - c_A) * G_fun v + (mu_m2 / m_target) * (Real.exp (-v) - s_star) := by
  set a := w0_m2 - c_A
  set b := mu_m2 / m_target - a
  have ha : 0 < a := by norm_num [a, w0_m2, c_A, gamma_m2, m_target]
  have hb3a : 3 * a < b := by norm_num [a, b, w0_m2, c_A, mu_m2, gamma_m2, m_target]
  have h3a : (mu_m2 / m_target) * s_star < 3 * a := by
    norm_num [a, w0_m2, c_A, mu_m2, gamma_m2, m_target, s_star]
  have hG_lb : v + 1 - Real.exp (-v) ≤ G_fun v := by
    rw [G_fun_formula]
    have h1x : 0 < 1 - Real.exp (-v) := by
      have : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    have hlog : Real.log (1 - Real.exp (-v)) ≤ -Real.exp (-v) := by
      have := Real.log_le_sub_one_of_pos h1x
      linarith
    have hexp_sub : 0 ≤ Real.exp v - 1 := by
      have : 1 < Real.exp v := Real.one_lt_exp_iff.mpr hv
      linarith
    have hmul :
        (Real.exp v - 1) * Real.exp (-v) ≤ -(Real.exp v - 1) * Real.log (1 - Real.exp (-v)) := by
      nlinarith
    have hcancel : (Real.exp v - 1) * Real.exp (-v) = 1 - Real.exp (-v) := by
      have h1 : Real.exp v * Real.exp (-v) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linarith
    linarith
  have hlog_gt : 1 < Real.log (b / a) := by
    have hba_gt : Real.exp 1 < b / a := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h3 : (3 : ℝ) < b / a := by
        rw [lt_div_iff₀ ha]
        linarith
      linarith
    exact (Real.lt_log_iff_exp_lt (div_pos (by linarith) ha)).mpr hba_gt
  have hbe_lb : a * (1 + Real.log (b / a) - v) ≤ b * Real.exp (-v) := by
    have hexp := Real.add_one_le_exp (Real.log (b / a) - v)
    have hrew : Real.exp (Real.log (b / a) - v) = (b / a) * Real.exp (-v) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos (by linarith) ha)]
    rw [hrew] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt ha)
    have hcancel : a * ((b / a) * Real.exp (-v)) = b * Real.exp (-v) := by
      field_simp [ne_of_gt ha]
    linarith
  have hab : a + b = mu_m2 / m_target := by simp only [b]; ring
  nlinarith

/-! ### 3. 一维辅助不等式 `G_fun (24 * v) ≥ 9 * G_fun v` 的解析尾部归约 -/

private lemma log_1000_gt_6_m2 : (6 : ℝ) < Real.log 1000 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 ≤ Real.exp 1 := le_of_lt (Real.exp_pos 1)
  have hexp6 : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp6]
  have hpow : Real.exp 1 ^ 6 < 3 ^ 6 := by gcongr
  norm_num at hpow
  linarith

private lemma G_fun_le_small_m2 {v : ℝ} (hv0 : 0 < v) (hv1 : v ≤ 1 / 1000) :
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
  have hprod : (Real.exp v - 1) * (-Real.log (1 - Real.exp (-v))) ≤
      ((1000 / 999 : ℝ) * v) * (v - Real.log v) :=
    mul_le_mul hexp_sub hlog hneg_log_pos (by positivity)
  linarith

private lemma r_w_bounds_m2 {v : ℝ} (hv0 : 0 < v) :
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

/-- 解析尾部归约：`9 * G_fun v ≤ G_fun (24 * v)` 在 `(0, 1/1000]` 与 `[8, ∞)` 解析成立，
故只需在紧区间 `[1/1000, 8]` 上验证。 -/
theorem G24_ge_of_mid
    (hmid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, 9 * G_fun v ≤ G_fun (24 * v)) :
    ∀ v > 0, 9 * G_fun v ≤ G_fun (24 * v) := by
  intro v hv0
  by_cases hv_small : v ≤ 1 / 1000
  · have hG := G_fun_le_small_m2 hv0 hv_small
    set u := 24 * v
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
    have hlog24_lt : Real.log 24 < 7 / 2 := by
      have h1 : Real.log (24 : ℝ) < Real.log (32 : ℝ) := Real.log_lt_log (by norm_num) (by norm_num)
      have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
        have h25 : (32 : ℝ) = 2 ^ 5 := by norm_num
        rw [h25, Real.log_pow]
        norm_num
      have hlog2 : Real.log 2 < 7 / 10 := lt_trans Real.log_two_lt_d9 (by norm_num)
      linarith
    have hlog24v : Real.log u = Real.log 24 + Real.log v := by
      simp only [u]; exact Real.log_mul (by norm_num) (ne_of_gt hv0)
    have hneglog : 6 < -Real.log v := by
      have h1 : Real.log v ≤ Real.log (1 / 1000) := Real.log_le_log hv0 hv_small
      have h2 : Real.log (1 / 1000 : ℝ) = -Real.log 1000 := by
        rw [one_div, Real.log_inv]
      linarith [log_1000_gt_6_m2]
    have hcoeff : 9 * (1 + (1000 / 999 : ℝ) * (v - Real.log v)) ≤ 24 * (1 - Real.log u) := by
      rw [hlog24v]
      linarith
    have hmul : v * (9 * (1 + (1000 / 999 : ℝ) * (v - Real.log v))) ≤
        v * (24 * (1 - Real.log u)) :=
      mul_le_mul_of_nonneg_left hcoeff (le_of_lt hv0)
    have hGu_lb' : v * (24 * (1 - Real.log u)) ≤ G_fun (24 * v) := by
      have : v * (24 * (1 - Real.log u)) = u * (1 - Real.log u) := by simp only [u]; ring
      linarith
    linarith
  · push Not at hv_small
    by_cases hv_large : v ≤ 8
    · exact hmid v ⟨le_of_lt hv_small, hv_large⟩
    · push Not at hv_large
      have h1 : 24 * v < G_fun (24 * v) := G_fun_gt_id (by linarith)
      have h2 : G_fun v < v + 1 := G_fun_lt_add_one hv0
      linarith

/-! ### 4. 对数坐标目标函数 `F_A_fun`, `F_B_fun` 与全正方形归约定理 -/

/-- `INEQ A` 对数坐标目标函数 `F_A(s, σ)`（约定 `0 < s ≤ σ`） -/
def F_A_fun (s σ : ℝ) : ℝ :=
  w0_m2 * G_fun (s + σ) + w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) -
    c_A * (G_fun s + G_fun σ) +
    (mu_m2 / (2 * m_target)) * (Real.exp (-s) + Real.exp (-σ) - 2 * s_star)

/-- `INEQ B` 对数坐标目标函数 `F_B(s, σ)`（约定 `0 < s ≤ σ`，大项 `σ` 配系数 `c_hi`） -/
def F_B_fun (s σ : ℝ) : ℝ :=
  w0_m2 * G_fun (s + σ) + w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) -
    c_hi * G_fun σ - c_lo * G_fun s

/-- Case 1–3 共用尾部引理：当 `0 < s ≤ σ` 落在 Cases 1–3 时，对满足 `c_case1 < (24/5)*w4_m2`
与 `c_bound ≤ c_hi` 的常数，有直接下界；否则 `(t, ξ)` 必落入 `[1/2048, 25] × [0, 23/25]`。 -/
private lemma sqrt_W0_case1 {s σ : ℝ} (hs : 0 < s) (hσ : 0 < σ)
    (hW0_all : ∀ v > 0, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v)
    (hcase1 : 9 * G_fun s ≤ G_fun σ) :
    (24 / 5 : ℝ) * G_fun s ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
  have hGs_pos : 0 < G_fun s := G_fun_pos hs
  have hGσ_pos : 0 < G_fun σ := G_fun_pos hσ
  have hWs := hW0_all s hs
  have hWσ := hW0_all σ hσ
  have hprod_ge : ((24 / 5 : ℝ) * G_fun s) ^ 2 ≤ W0_fun s * W0_fun σ := by
    have h1 : ((8 / 5 : ℝ) * G_fun s) * ((8 / 5 : ℝ) * G_fun σ) ≤ W0_fun s * W0_fun σ :=
      mul_le_mul hWs hWσ (by positivity) (le_of_lt (W0_fun_pos hs))
    have h2 : ((24 / 5 : ℝ) * G_fun s) ^ 2 ≤ ((8 / 5 : ℝ) * G_fun s) * ((8 / 5 : ℝ) * G_fun σ) := by
      nlinarith
    linarith
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (24 / 5 : ℝ) * G_fun s)]
  exact Real.sqrt_le_sqrt hprod_ge

private lemma sqrt_W0_case3 {s σ : ℝ} (hs : 0 < s) (hsσ : s ≤ σ) (hσ_le : σ ≤ 1 / 1024) :
    G_fun s + G_fun σ - G_fun (s + σ) < 2 * Real.sqrt (s * σ) ∧
    2 * (8 * Real.log 2) * Real.sqrt (s * σ) ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
  have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
  set u := s + σ
  have hu0 : 0 < u := by linarith
  have hu_le : u ≤ 1 / 512 := by simp only [u]; linarith
  have hlam0 : 0 ≤ s / u := div_nonneg (le_of_lt hs) (le_of_lt hu0)
  have hlam1 : s / u ≤ 1 := (div_le_one hu0).mpr (by linarith)
  have h1m : 1 - s / u = σ / u := by
    field_simp [ne_of_gt hu0]; simp only [u]; ring
  constructor
  · have h1 := G_deficit_lt_H_bin hs hσ
    have h2 := H_bin_le_two_mul_sqrt hlam0 hlam1
    have h3 : u * (2 * Real.sqrt ((s / u) * (1 - s / u))) = 2 * Real.sqrt (s * σ) := by
      rw [h1m]
      have hprod : (s / u) * (σ / u) = (s * σ) / u ^ 2 := by rw [div_mul_div_comm, sq]
      rw [hprod, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hu0)]
      field_simp [ne_of_gt hu0]
    have h4 : u * H_bin (s / u) ≤ u * (2 * Real.sqrt ((s / u) * (1 - s / u))) :=
      mul_le_mul_of_nonneg_left h2 (le_of_lt hu0)
    linarith
  · have hW_small : ∀ w : ℝ, 0 < w → w ≤ u → 2 * w * (8 * Real.log 2) ≤ W0_fun w := by
      intro w hw0 hwu
      set z := Real.exp (-w)
      have hz0 : 0 < z := Real.exp_pos (-w)
      have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      set rw_ := 1 - gTuned z
      have hrw0 : 0 < rw_ := by linarith [gTuned_lt_one hz0 hz1]
      have hrw1 : rw_ < 1 := by linarith [gTuned_pos hz0 hz1]
      have ⟨herw, hrw_le⟩ := r_w_bounds_m2 hw0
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
    have hprod : (2 * (8 * Real.log 2)) ^ 2 * (s * σ) ≤ W0_fun s * W0_fun σ := by
      have h1 := mul_le_mul hWs hWσ (by positivity) (le_of_lt (W0_fun_pos hs))
      linarith
    have hlhs : Real.sqrt ((2 * (8 * Real.log 2)) ^ 2 * (s * σ)) =
        2 * (8 * Real.log 2) * Real.sqrt (s * σ) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [← hlhs]
    exact Real.sqrt_le_sqrt hprod

private lemma compact_coords_m2 {s σ : ℝ} (hs : 0 < s) (hsσ : s ≤ σ)
    (hG24_all : ∀ v > 0, 9 * G_fun v ≤ G_fun (24 * v))
    (hnc1 : G_fun σ < 9 * G_fun s) (hnc2 : s < 2) (hnc3 : 1 / 1024 < σ) :
    let t := (s + σ) / 2
    let ξ := (σ - s) / (s + σ)
    t ∈ Set.Icc ((1 : ℝ) / 2048) 25 ∧ ξ ∈ Set.Icc (0 : ℝ) (23 / 25) ∧
      t * (1 - ξ) = s ∧ t * (1 + ξ) = σ := by
  have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
  have hσ_lt_24s : σ < 24 * s := by
    by_contra hge
    push Not at hge
    have h1 : G_fun (24 * s) ≤ G_fun σ :=
      G_fun_strictMonoOn.monotoneOn
        (show 24 * s ∈ Set.Ici 0 by change (0 : ℝ) ≤ 24 * s; linarith)
        (show σ ∈ Set.Ici 0 from le_of_lt hσ) hge
    have h2 := hG24_all s hs
    linarith
  refine ⟨⟨by linarith, by linarith⟩, ⟨div_nonneg (by linarith) (by linarith), ?_⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  · field_simp [show s + σ ≠ 0 by linarith]; ring
  · field_simp [show s + σ ≠ 0 by linarith]; ring

/-- Milestone 2 `[INEQ A]` 解析归约定理：
给定 `[1/1000, 8]` 上的两条一维下界、两条标量界（亦可直接传 `scalar2_m2` / `scalar3_m2`）
及紧矩形 `[1/2048, 25] × [0, 23/25]` 上的 `F_A_fun ≥ 0` 证书，推出全正方形 `[0, 1]^2`
上的逐点 `[INEQ A]`。 -/
theorem ineqA_from_compact
    (hW0_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v)
    (hG24_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, 9 * G_fun v ≤ G_fun (24 * v))
    (hScalar2 : c_hi < w4_m2 * W0_fun 2)
    (hScalar3 : c_hi < 8 * w4_m2 * Real.log 2)
    (hCompactA : ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 25, ∀ ξ ∈ Set.Icc (0 : ℝ) (23 / 25),
      0 ≤ F_A_fun (t * (1 - ξ)) (t * (1 + ξ))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      2 * m_target * (w0_m2 * H_bin (x * y) +
        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) +
        mu_m2 * x * y * (x + y - 2 * s_star) ≥
        (1 + gamma_m2) * (x * H_bin y + y * H_bin x) := by
  have hW0_all := W0_ge_eight_fifths_G_of_mid hW0_mid
  have hG24_all := G24_ge_of_mid hG24_mid
  have hFA_nonneg : ∀ s σ : ℝ, 0 < s → s ≤ σ → 0 ≤ F_A_fun s σ := by
    intro s σ hs hsσ
    have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
    set D := G_fun s + G_fun σ - G_fun (s + σ)
    -- 利用 `G(s+σ) > (G(s)+G(σ))/2` 与 `phi_A_pos` 证明 `F_A > w4' √(W0 s W0 σ) - c_A D`
    have hFA_gt : w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_A * D < F_A_fun s σ := by
      have hGs_lt : G_fun s < G_fun (s + σ) :=
        G_fun_strictMonoOn (show s ∈ Set.Ici 0 from le_of_lt hs)
          (show s + σ ∈ Set.Ici 0 by change (0 : ℝ) ≤ s + σ; linarith) (by linarith)
      have hGσ_lt : G_fun σ < G_fun (s + σ) :=
        G_fun_strictMonoOn (show σ ∈ Set.Ici 0 from le_of_lt hσ)
          (show s + σ ∈ Set.Ici 0 by change (0 : ℝ) ≤ s + σ; linarith) (by linarith)
      have hwa : 0 < w0_m2 - c_A := by linarith [c_A_lt_w0_m2]
      have hphi_s := phi_A_pos hs
      have hphi_σ := phi_A_pos hσ
      have hrew : F_A_fun s σ - (w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_A * D) =
          (w0_m2 - c_A) * (G_fun (s + σ) - (G_fun s + G_fun σ) / 2) +
          (1 / 2) * ((w0_m2 - c_A) * G_fun s + (mu_m2 / m_target) * (Real.exp (-s) - s_star)) +
          (1 / 2) * ((w0_m2 - c_A) * G_fun σ + (mu_m2 / m_target) * (Real.exp (-σ) - s_star)) := by
        simp only [F_A_fun, D]
        ring
      have hterm1 : 0 < (w0_m2 - c_A) * (G_fun (s + σ) - (G_fun s + G_fun σ) / 2) :=
        mul_pos hwa (by linarith)
      linarith
    by_cases hcase1 : 9 * G_fun s ≤ G_fun σ
    · have hD_lt : D < G_fun s := by linarith [G_deficit_lt_sub hs hσ]
      have hsqrt := sqrt_W0_case1 hs hσ hW0_all hcase1
      have hGs_pos : 0 < G_fun s := G_fun_pos hs
      have hcA_pos : 0 < c_A := lt_trans c_lo_pos c_lo_lt_c_A
      have hw4 := w4_m2_pos
      have hm1 := case1_margin_A
      have : 0 < w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_A * D := by nlinarith
      linarith
    · push Not at hcase1
      by_cases hcase2 : 2 ≤ s
      · have hD_lt : D < 1 := G_deficit_lt_one hs hσ
        have hWs : W0_fun 2 ≤ W0_fun s :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hs) hcase2
        have hWσ : W0_fun 2 ≤ W0_fun σ :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hσ) (le_trans hcase2 hsσ)
        have hW2_pos : 0 < W0_fun 2 := W0_fun_pos (by norm_num)
        have hsqrt : W0_fun 2 ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
          rw [← Real.sqrt_sq (le_of_lt hW2_pos), sq]
          exact Real.sqrt_le_sqrt (mul_le_mul hWs hWσ (le_of_lt hW2_pos) (le_of_lt (W0_fun_pos hs)))
        have hcA_pos : 0 < c_A := lt_trans c_lo_pos c_lo_lt_c_A
        have hcA_lt : c_A < c_hi := c_A_lt_c_hi
        have hw4 := w4_m2_pos
        have : 0 < w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_A * D := by nlinarith
        linarith
      · push Not at hcase2
        by_cases hcase3 : σ ≤ 1 / 1024
        · have ⟨hD_lt, hsqrt⟩ := sqrt_W0_case3 hs hsσ hcase3
          have hsσ_sqrt : 0 < Real.sqrt (s * σ) := Real.sqrt_pos.mpr (mul_pos hs hσ)
          have hcA_pos : 0 < c_A := lt_trans c_lo_pos c_lo_lt_c_A
          have hcA_lt : c_A < c_hi := c_A_lt_c_hi
          have hw4 := w4_m2_pos
          have : 0 < w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_A * D := by nlinarith
          linarith
        · push Not at hcase3
          obtain ⟨ht, hξ, hs_eq, hσ_eq⟩ := compact_coords_m2 hs hsσ hG24_all hcase1 hcase2 hcase3
          have hc := hCompactA _ ht _ hξ
          rwa [hs_eq, hσ_eq] at hc
  -- 内部 `0 < y ≤ x < 1` 还原
  have hmain : ∀ x y : ℝ, 0 < y → y ≤ x → x < 1 →
      2 * m_target * (w0_m2 * H_bin (x * y) +
        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) +
        mu_m2 * x * y * (x + y - 2 * s_star) ≥
        (1 + gamma_m2) * (x * H_bin y + y * H_bin x) := by
    intro x y hy0 hyx hx1
    have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
    have hy1 : y < 1 := lt_of_le_of_lt hyx hx1
    set s := -Real.log x
    set σ := -Real.log y
    have hs0 : 0 < s := by simp only [s]; linarith [Real.log_neg hx0 hx1]
    have hσ0 : 0 < σ := by simp only [σ]; linarith [Real.log_neg hy0 hy1]
    have hsσ : s ≤ σ := by simp only [s, σ]; linarith [Real.log_le_log hy0 hyx]
    have hF := hFA_nonneg s σ hs0 hsσ
    have hexp_s : Real.exp (-s) = x := by simp only [s, neg_neg, Real.exp_log hx0]
    have hexp_σ : Real.exp (-σ) = y := by simp only [σ, neg_neg, Real.exp_log hy0]
    have hexp_pos_s : Real.exp s = x⁻¹ := by rw [show s = -(-s) by ring, Real.exp_neg, hexp_s]
    have hexp_pos_σ : Real.exp σ = y⁻¹ := by rw [show σ = -(-σ) by ring, Real.exp_neg, hexp_σ]
    have hGs : G_fun s = H_bin x / x := by rw [G_fun_eq, hexp_s, hexp_pos_s, inv_mul_eq_div]
    have hGσ : G_fun σ = H_bin y / y := by rw [G_fun_eq, hexp_σ, hexp_pos_σ, inv_mul_eq_div]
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
    simp only [F_A_fun] at hF
    rw [hGs, hGσ, hGsum, hsqrtW, hexp_s, hexp_σ] at hF
    have hm := m_target_pos
    have hmul : 0 ≤ (2 * m_target * (x * y)) *
        (w0_m2 * (H_bin (x * y) / (x * y)) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y)) -
          c_A * (H_bin x / x + H_bin y / y) +
          mu_m2 / (2 * m_target) * (x + y - 2 * s_star)) :=
      mul_nonneg (by positivity) hF
    have hsimp : (2 * m_target * (x * y)) *
        (w0_m2 * (H_bin (x * y) / (x * y)) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y)) -
          c_A * (H_bin x / x + H_bin y / y) +
          mu_m2 / (2 * m_target) * (x + y - 2 * s_star)) =
        2 * m_target * (w0_m2 * H_bin (x * y) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) +
        mu_m2 * x * y * (x + y - 2 * s_star) -
        (1 + gamma_m2) * (x * H_bin y + y * H_bin x) := by
      simp only [c_A]
      field_simp [ne_of_gt hm, ne_of_gt hx0, ne_of_gt hy0]
      ring
    linarith
  -- 边界 `x = 1, y ∈ (0, 1)` 专用引理
  have hbd_one : ∀ y : ℝ, 0 < y → y < 1 →
      2 * m_target * (w0_m2 * H_bin y) + mu_m2 * y * (1 + y - 2 * s_star) ≥
        (1 + gamma_m2) * H_bin y := by
    intro y hy0 hy1
    set v := -Real.log y
    have hv : 0 < v := by simp only [v]; linarith [Real.log_neg hy0 hy1]
    have hexp_v : Real.exp (-v) = y := by simp only [v, neg_neg, Real.exp_log hy0]
    have hGv : G_fun v = H_bin y / y := by
      rw [G_fun_eq, hexp_v, show v = -(-v) by ring, Real.exp_neg, hexp_v, inv_mul_eq_div]
    have hHy : H_bin y = y * G_fun v := by
      rw [hGv]; field_simp [ne_of_gt hy0]
    have hphi := phi_A_pos hv
    rw [hexp_v] at hphi
    have hwa : 0 < w0_m2 - c_A := by linarith [c_A_lt_w0_m2]
    have hGv_pos : 0 < G_fun v := G_fun_pos hv
    have h1s : 0 < 1 - s_star := by norm_num [s_star]
    have hmu := mu_m2_pos
    have hm := m_target_pos
    have hident : 2 * m_target * (w0_m2 * H_bin y) + mu_m2 * y * (1 + y - 2 * s_star) -
        (1 + gamma_m2) * H_bin y =
        m_target * y * ((w0_m2 - c_A) * G_fun v + (mu_m2 / m_target) * (y - s_star)) +
        m_target * y * ((w0_m2 - c_A) * G_fun v) + mu_m2 * y * (1 - s_star) := by
      rw [hHy]
      simp only [c_A]
      field_simp [ne_of_gt hm]
      ring
    have h1 : 0 < m_target * y * ((w0_m2 - c_A) * G_fun v + (mu_m2 / m_target) * (y - s_star)) :=
      mul_pos (mul_pos hm hy0) hphi
    have h2 : 0 < m_target * y * ((w0_m2 - c_A) * G_fun v) :=
      mul_pos (mul_pos hm hy0) (mul_pos hwa hGv_pos)
    have h3 : 0 < mu_m2 * y * (1 - s_star) := mul_pos (mul_pos hmu hy0) h1s
    linarith
  -- 合并全部情形（边界 + 对称）
  intro x hx y hy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · simp only [mul_one, gTuned_one, H_bin_one, Real.sqrt_zero, mul_zero, add_zero, ge_iff_le]
      norm_num [mu_m2, s_star]
    · simp only [one_mul, mul_one, gTuned_one, H_bin_one, Real.sqrt_zero,
        zero_mul, mul_zero, add_zero, ge_iff_le]
      exact hbd_one y hy0 hy1
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp only [mul_one, one_mul, gTuned_one, H_bin_one, Real.sqrt_zero,
      mul_zero, add_zero, zero_add, ge_iff_le]
    have h := hbd_one x hx0 hx1
    linarith
  rcases le_total y x with hyx | hxy
  · exact hmain x y hy0 hyx hx1
  · have h := hmain y x hx0 hxy hy1
    have hrew1 : y * x = x * y := mul_comm y x
    have hrew2 : Real.sqrt (H_bin (gTuned y)) * Real.sqrt (H_bin (gTuned x)) =
        Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) := mul_comm _ _
    have hrew3 :
        mu_m2 * y * x * (y + x - 2 * s_star) = mu_m2 * x * y * (x + y - 2 * s_star) := by ring
    have hrew4 : y * H_bin x + x * H_bin y = x * H_bin y + y * H_bin x := add_comm _ _
    rw [hrew1, hrew2, hrew3, hrew4] at h
    exact h

/-- Milestone 2 `[INEQ B]` 解析归约定理：
给定 `[1/1000, 8]` 上的两条一维下界、两条标量界（亦可直接传 `scalar2_m2` / `scalar3_m2`）
及紧矩形 `[1/2048, 25] × [0, 23/25]` 上的 `F_B_fun ≥ 0` 证书，推出全正方形 `[0, 1]^2`
上的逐点 `[INEQ B]`。 -/
theorem ineqB_from_compact
    (hW0_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, (8 / 5 : ℝ) * G_fun v ≤ W0_fun v)
    (hG24_mid : ∀ v ∈ Set.Icc (1 / 1000 : ℝ) 8, 9 * G_fun v ≤ G_fun (24 * v))
    (hScalar2 : c_hi < w4_m2 * W0_fun 2)
    (hScalar3 : c_hi < 8 * w4_m2 * Real.log 2)
    (hCompactB : ∀ t ∈ Set.Icc ((1 : ℝ) / 2048) 25, ∀ ξ ∈ Set.Icc (0 : ℝ) (23 / 25),
      0 ≤ F_B_fun (t * (1 - ξ)) (t * (1 + ξ))) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      2 * m_target * (w0_m2 * H_bin (x * y) +
        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥
        (1 + gamma_m2 - lam_m2 * (s_star - m0)) * (x * H_bin y + y * H_bin x) +
        lam_m2 * |x * H_bin y - y * H_bin x| := by
  have hW0_all := W0_ge_eight_fifths_G_of_mid hW0_mid
  have hG24_all := G24_ge_of_mid hG24_mid
  have hFB_nonneg : ∀ s σ : ℝ, 0 < s → s ≤ σ → 0 ≤ F_B_fun s σ := by
    intro s σ hs hsσ
    have hσ : 0 < σ := lt_of_lt_of_le hs hsσ
    set D := G_fun s + G_fun σ - G_fun (s + σ)
    have hFB_rew : F_B_fun s σ =
        (w0_m2 - c_hi) * G_fun (s + σ) + (c_hi - c_lo) * G_fun s +
          (w4_m2 * Real.sqrt (W0_fun s * W0_fun σ) - c_hi * D) := by
      simp only [F_B_fun, D]
      ring
    have hterm1 : 0 < (w0_m2 - c_hi) * G_fun (s + σ) :=
      mul_pos (by linarith [c_hi_lt_w0_m2]) (G_fun_pos (by linarith))
    have hterm2 : 0 < (c_hi - c_lo) * G_fun s :=
      mul_pos (by linarith [c_lo_lt_c_A, c_A_lt_c_hi]) (G_fun_pos hs)
    by_cases hcase1 : 9 * G_fun s ≤ G_fun σ
    · have hD_lt : D < G_fun s := by linarith [G_deficit_lt_sub hs hσ]
      have hsqrt := sqrt_W0_case1 hs hσ hW0_all hcase1
      have hGs_pos : 0 < G_fun s := G_fun_pos hs
      have hchi_pos : 0 < c_hi := lt_trans c_lo_pos (lt_trans c_lo_lt_c_A c_A_lt_c_hi)
      have hw4 := w4_m2_pos
      have hm1 := case1_margin_B
      rw [hFB_rew]
      nlinarith
    · push Not at hcase1
      by_cases hcase2 : 2 ≤ s
      · have hD_lt : D < 1 := G_deficit_lt_one hs hσ
        have hWs : W0_fun 2 ≤ W0_fun s :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hs) hcase2
        have hWσ : W0_fun 2 ≤ W0_fun σ :=
          W0_fun_strictMonoOn.monotoneOn (by norm_num) (le_of_lt hσ) (le_trans hcase2 hsσ)
        have hW2_pos : 0 < W0_fun 2 := W0_fun_pos (by norm_num)
        have hsqrt : W0_fun 2 ≤ Real.sqrt (W0_fun s * W0_fun σ) := by
          rw [← Real.sqrt_sq (le_of_lt hW2_pos), sq]
          exact Real.sqrt_le_sqrt (mul_le_mul hWs hWσ (le_of_lt hW2_pos) (le_of_lt (W0_fun_pos hs)))
        have hchi_pos : 0 < c_hi := lt_trans c_lo_pos (lt_trans c_lo_lt_c_A c_A_lt_c_hi)
        have hw4 := w4_m2_pos
        rw [hFB_rew]
        nlinarith
      · push Not at hcase2
        by_cases hcase3 : σ ≤ 1 / 1024
        · have ⟨hD_lt, hsqrt⟩ := sqrt_W0_case3 hs hsσ hcase3
          have hsσ_sqrt : 0 < Real.sqrt (s * σ) := Real.sqrt_pos.mpr (mul_pos hs hσ)
          have hchi_pos : 0 < c_hi := lt_trans c_lo_pos (lt_trans c_lo_lt_c_A c_A_lt_c_hi)
          have hw4 := w4_m2_pos
          rw [hFB_rew]
          nlinarith
        · push Not at hcase3
          obtain ⟨ht, hξ, hs_eq, hσ_eq⟩ := compact_coords_m2 hs hsσ hG24_all hcase1 hcase2 hcase3
          have hc := hCompactB _ ht _ hξ
          rwa [hs_eq, hσ_eq] at hc
  -- 内部 `0 < y ≤ x < 1` 还原（此时 `G(s) ≤ G(σ)` 自动消除绝对值）
  have hmain : ∀ x y : ℝ, 0 < y → y ≤ x → x < 1 →
      2 * m_target * (w0_m2 * H_bin (x * y) +
        w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) ≥
        (1 + gamma_m2 - lam_m2 * (s_star - m0)) * (x * H_bin y + y * H_bin x) +
        lam_m2 * |x * H_bin y - y * H_bin x| := by
    intro x y hy0 hyx hx1
    have hx0 : 0 < x := lt_of_lt_of_le hy0 hyx
    have hy1 : y < 1 := lt_of_le_of_lt hyx hx1
    set s := -Real.log x
    set σ := -Real.log y
    have hs0 : 0 < s := by simp only [s]; linarith [Real.log_neg hx0 hx1]
    have hσ0 : 0 < σ := by simp only [σ]; linarith [Real.log_neg hy0 hy1]
    have hsσ : s ≤ σ := by simp only [s, σ]; linarith [Real.log_le_log hy0 hyx]
    have hF := hFB_nonneg s σ hs0 hsσ
    have hexp_s : Real.exp (-s) = x := by simp only [s, neg_neg, Real.exp_log hx0]
    have hexp_σ : Real.exp (-σ) = y := by simp only [σ, neg_neg, Real.exp_log hy0]
    have hexp_pos_s : Real.exp s = x⁻¹ := by rw [show s = -(-s) by ring, Real.exp_neg, hexp_s]
    have hexp_pos_σ : Real.exp σ = y⁻¹ := by rw [show σ = -(-σ) by ring, Real.exp_neg, hexp_σ]
    have hGs : G_fun s = H_bin x / x := by rw [G_fun_eq, hexp_s, hexp_pos_s, inv_mul_eq_div]
    have hGσ : G_fun σ = H_bin y / y := by rw [G_fun_eq, hexp_σ, hexp_pos_σ, inv_mul_eq_div]
    have hG_le : G_fun s ≤ G_fun σ :=
      G_fun_strictMonoOn.monotoneOn (le_of_lt hs0) (le_of_lt hσ0) hsσ
    have hdiff_nn : 0 ≤ x * H_bin y - y * H_bin x := by
      rw [hGs, hGσ, div_le_div_iff₀ hx0 hy0] at hG_le
      linarith
    rw [abs_of_nonneg hdiff_nn]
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
    simp only [F_B_fun] at hF
    rw [hGs, hGσ, hGsum, hsqrtW] at hF
    have hm := m_target_pos
    have hmul : 0 ≤ (2 * m_target * (x * y)) *
        (w0_m2 * (H_bin (x * y) / (x * y)) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y)) -
          c_hi * (H_bin y / y) - c_lo * (H_bin x / x)) :=
      mul_nonneg (by positivity) hF
    have hsimp : (2 * m_target * (x * y)) *
        (w0_m2 * (H_bin (x * y) / (x * y)) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)) / (x * y)) -
          c_hi * (H_bin y / y) - c_lo * (H_bin x / x)) =
        2 * m_target * (w0_m2 * H_bin (x * y) +
          w4_m2 * (Real.sqrt (H_bin (gTuned x)) * Real.sqrt (H_bin (gTuned y)))) -
        ((1 + gamma_m2 - lam_m2 * (s_star - m0)) * (x * H_bin y + y * H_bin x) +
          lam_m2 * (x * H_bin y - y * H_bin x)) := by
      simp only [c_hi, c_lo]
      field_simp [ne_of_gt hm, ne_of_gt hx0, ne_of_gt hy0]
      ring
    linarith
  -- 合并全部情形（边界 + 对称）
  have h2m_w0_ge : 1 + gamma_m2 + lam_m2 * (1 + m0 - s_star) ≤ 2 * m_target * w0_m2 := by
    have hm := m_target_pos
    have hlt := c_hi_lt_w0_m2
    simp only [c_hi] at hlt
    have := (div_lt_iff₀ (by linarith : 0 < 2 * m_target)).mp hlt
    linarith
  intro x hx y hy
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · simp [gTuned_zero, H_bin_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · simp only [one_mul, gTuned_one, H_bin_one, Real.sqrt_zero,
      zero_mul, mul_zero, add_zero, sub_zero, ge_iff_le]
    have hHy : 0 ≤ H_bin y := H_bin_nonneg hy.1 hy.2
    rw [abs_of_nonneg hHy]
    nlinarith
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · simp only [mul_one, one_mul, gTuned_one, H_bin_one, Real.sqrt_zero,
      mul_zero, add_zero, zero_add, zero_sub, abs_neg, ge_iff_le]
    have hHx : 0 ≤ H_bin x := H_bin_nonneg hx.1 hx.2
    rw [abs_of_nonneg hHx]
    nlinarith
  rcases le_total y x with hyx | hxy
  · exact hmain x y hy0 hyx hx1
  · have h := hmain y x hx0 hxy hy1
    rw [mul_comm y x, mul_comm (Real.sqrt (H_bin (gTuned y))),
        add_comm (y * H_bin x), abs_sub_comm (y * H_bin x)] at h
    exact h

/-! ### 5. `F_A_fun`、`F_B_fun` 在 `(t, ξ)` 坐标下的一阶偏导 `HasDerivAt` 引理 -/

/-- `W0_fun` 的无下溢一阶导数表达式（与 `IntervalCert.W0_fun_deriv` 定义逐字符一致，`rfl` 可证相等） -/
def W0_deriv_m2 (u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let wf := 1 + tau0 * (1 - x) ^ 2
  let q := gTuned x
  Real.exp (2 * u) * (-2 * Real.log (1 - q)) +
    2 * tau0 * x * (1 - x) * (2 * u - Real.log wf + Real.log (1 - q))

lemma hasDerivAt_W0_fun_m2 {u : ℝ} (hu : 0 < u) :
    HasDerivAt W0_fun (W0_deriv_m2 u) u := by
  set z := Real.exp (-u)
  have hz0 : 0 < z := Real.exp_pos (-u)
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set wf := 1 + tau0 * (1 - z) ^ 2
  have hwf_pos : 0 < wf := by have := tau0_pos; positivity
  set q := gTuned z
  have hq0 : 0 < q := gTuned_pos hz0 hz1
  have hq1 : q < 1 := gTuned_lt_one hz0 hz1
  have hfun : W0_fun = fun v => Real.exp (2 * v) * H_bin (gTuned (Real.exp (-v))) :=
    funext W0_fun_eq
  have hd_e2 : HasDerivAt (fun v : ℝ => Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      convert (hasDerivAt_id' u).const_mul (2 : ℝ) using 1
      ring
    convert h2.exp using 1
    ring
  have hd_z : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-z) u := by
    convert (hasDerivAt_neg u).exp using 1
    change -Real.exp (-u) = Real.exp (-u) * -1
    ring
  have hd_gTuned : HasDerivAt gTuned (2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z))) z := by
    have hg : gTuned = fun t => t ^ 2 * (1 + tau0) - 2 * tau0 * t ^ 3 + tau0 * t ^ 4 := by
      ext t; simp only [gTuned, rTuned]; ring
    rw [hg]
    have hd1 : HasDerivAt (fun t : ℝ => t ^ 2 * (1 + tau0)) ((2 * z ^ (2 - 1)) * (1 + tau0)) z :=
      (hasDerivAt_pow 2 z).mul_const _
    have hd2 : HasDerivAt (fun t : ℝ => 2 * tau0 * t ^ 3) ((2 * tau0) * (3 * z ^ (3 - 1))) z :=
      (hasDerivAt_pow 3 z).const_mul _
    have hd3 : HasDerivAt (fun t : ℝ => tau0 * t ^ 4) (tau0 * (4 * z ^ (4 - 1))) z :=
      (hasDerivAt_pow 4 z).const_mul _
    convert (hd1.sub hd2).add hd3 using 1
    ring
  have hd_g : HasDerivAt (fun v : ℝ => gTuned (Real.exp (-v)))
      ((2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z))) * (-z)) u := by
    change HasDerivAt (gTuned ∘ fun v => Real.exp (-v)) _ u
    exact hd_gTuned.comp u hd_z
  have hd_H : HasDerivAt (fun v : ℝ => H_bin (gTuned (Real.exp (-v))))
      (H_bin_deriv q * ((2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z))) * (-z))) u := by
    change HasDerivAt (H_bin ∘ fun v => gTuned (Real.exp (-v))) _ u
    exact (hasDerivAt_H_bin hq0 hq1).comp u hd_g
  rw [hfun]
  convert hd_e2.mul hd_H using 1
  have hHeq := H_bin_eq_mul_deriv_sub_log q
  have hq_eq : q = z ^ 2 * wf := by simp only [q, gTuned, rTuned, wf]; ring
  have hq_rel : 2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z)) * z =
      2 * q - 2 * tau0 * z ^ 3 * (1 - z) := by
    simp only [q, gTuned, rTuned]
    ring
  have he2z2 : Real.exp (2 * u) * z ^ 2 = 1 := by
    simp only [z]
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    have : 2 * u + (-u + -u) = 0 := by ring
    rw [this, Real.exp_zero]
  have hlogq : Real.log q = -2 * u + Real.log wf := by
    rw [hq_eq, Real.log_mul (ne_of_gt (sq_pos_of_pos hz0)) (ne_of_gt hwf_pos),
        Real.log_pow, Real.log_exp]
    ring
  have hHd : H_bin_deriv q = 2 * u - Real.log wf + Real.log (1 - q) := by
    simp only [H_bin_deriv, hlogq]
    ring
  simp only [W0_deriv_m2]
  change Real.exp (2 * u) * (-2 * Real.log (1 - q)) +
      2 * tau0 * z * (1 - z) * (2 * u - Real.log wf + Real.log (1 - q)) = _
  rw [hHeq, ← hHd]
  linear_combination Real.exp (2 * u) * H_bin_deriv q * hq_rel -
    2 * tau0 * z * (1 - z) * H_bin_deriv q * he2z2

private lemma hasDerivAt_sqrt_m2 {y : ℝ} (hy : 0 < y) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := by
  have hsqrt_eq : ∀ t : ℝ, 0 < t → Real.sqrt t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
    intro t ht
    have hsq : Real.exp ((1 / 2 : ℝ) * Real.log t) ^ 2 = t := by
      rw [sq, ← Real.exp_add]
      have : (1 / 2 : ℝ) * Real.log t + (1 / 2 : ℝ) * Real.log t = Real.log t := by ring
      rw [this, Real.exp_log ht]
    have hnn : 0 ≤ Real.exp ((1 / 2 : ℝ) * Real.log t) := le_of_lt (Real.exp_pos _)
    have h := Real.sqrt_sq hnn
    rwa [hsq] at h
  have hlocal : ∀ᶠ t in nhds y, Real.sqrt t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hy] with t ht
    exact hsqrt_eq t ht
  have hd_inner : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * Real.log t) ((1 / 2 : ℝ) * y⁻¹) y :=
    (Real.hasDerivAt_log (ne_of_gt hy)).const_mul (1 / 2 : ℝ)
  have hd_exp := hd_inner.exp
  have heval : Real.exp ((1 / 2 : ℝ) * Real.log y) = Real.sqrt y := (hsqrt_eq y hy).symm
  refine (hd_exp.congr_of_eventuallyEq hlocal).congr_deriv ?_
  rw [heval]
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hy)
  have hsq_ne : Real.sqrt y ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hy)
  field_simp [ne_of_gt hy, hsq_ne]
  linarith

private lemma hasDerivAt_comp_sqrt_m2 {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun u => Real.sqrt (f u)) (f' / (2 * Real.sqrt (f x))) x := by
  have h := (hasDerivAt_sqrt_m2 hpos).comp x hf
  change HasDerivAt (Real.sqrt ∘ f) _ x
  convert h using 1
  ring

/-- 坐标变换下的 `F_A(t(1-ξ), t(1+ξ))` -/
def F_A_coord (t ξ : ℝ) : ℝ :=
  F_A_fun (t * (1 - ξ)) (t * (1 + ξ))

/-- `F_A_coord` 对 `t` 的偏导数 -/
def F_A_coord_dt (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_deriv_m2 s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_deriv_m2 σ / (2 * R)
  2 * w0_m2 * G_fun_deriv (2 * t) +
    w4_m2 * ((1 - ξ) * Rs + (1 + ξ) * Rsig) -
    c_A * ((1 - ξ) * G_fun_deriv s + (1 + ξ) * G_fun_deriv σ) -
    (mu_m2 / (2 * m_target)) * ((1 - ξ) * Real.exp (-s) + (1 + ξ) * Real.exp (-σ))

/-- `F_A_coord` 对 `ξ` 的偏导数 -/
def F_A_coord_dxi (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_deriv_m2 s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_deriv_m2 σ / (2 * R)
  t * (w4_m2 * (Rsig - Rs) +
    c_A * (G_fun_deriv s - G_fun_deriv σ) +
    (mu_m2 / (2 * m_target)) * (Real.exp (-s) - Real.exp (-σ)))

/-- 坐标变换下的 `F_B(t(1-ξ), t(1+ξ))` -/
def F_B_coord (t ξ : ℝ) : ℝ :=
  F_B_fun (t * (1 - ξ)) (t * (1 + ξ))

/-- `F_B_coord` 对 `t` 的偏导数 -/
def F_B_coord_dt (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_deriv_m2 s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_deriv_m2 σ / (2 * R)
  2 * w0_m2 * G_fun_deriv (2 * t) +
    w4_m2 * ((1 - ξ) * Rs + (1 + ξ) * Rsig) -
    c_hi * (1 + ξ) * G_fun_deriv σ -
    c_lo * (1 - ξ) * G_fun_deriv s

/-- `F_B_coord` 对 `ξ` 的偏导数 -/
def F_B_coord_dxi (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_deriv_m2 s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_deriv_m2 σ / (2 * R)
  t * (w4_m2 * (Rsig - Rs) - c_hi * G_fun_deriv σ + c_lo * G_fun_deriv s)

/-- `t ↦ F_A_fun (t*(1-ξ)) (t*(1+ξ))` 的一阶偏导 `HasDerivAt` 引理 -/
lemma hasDerivAt_F_A_coord_t {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun u => F_A_coord u ξ) (F_A_coord_dt t ξ) t := by
  have h2t : 0 < 2 * t := by linarith
  have hfun : (fun u => F_A_coord u ξ) = fun u =>
      w0_m2 * G_fun (2 * u) +
        w4_m2 * Real.sqrt (W0_fun (u * (1 - ξ)) * W0_fun (u * (1 + ξ))) -
        c_A * (G_fun (u * (1 - ξ)) + G_fun (u * (1 + ξ))) +
        (mu_m2 / (2 * m_target)) *
          (Real.exp (-(u * (1 - ξ))) + Real.exp (-(u * (1 + ξ))) - 2 * s_star) := by
    ext u
    simp only [F_A_coord, F_A_fun]
    have hsum : u * (1 - ξ) + u * (1 + ξ) = 2 * u := by ring
    rw [hsum]
  rw [hfun]
  have hd_2u : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1; ring
  have hd_G2 : HasDerivAt (fun u => G_fun (2 * u)) (G_fun_deriv (2 * t) * 2) t := by
    change HasDerivAt (G_fun ∘ fun u => 2 * u) _ t
    exact (hasDerivAt_G_fun h2t).comp t hd_2u
  have hd_s : HasDerivAt (fun u : ℝ => u * (1 - ξ)) (1 - ξ) t := by
    convert (hasDerivAt_id' t).mul_const (1 - ξ) using 1; ring
  have hd_σ : HasDerivAt (fun u : ℝ => u * (1 + ξ)) (1 + ξ) t := by
    convert (hasDerivAt_id' t).mul_const (1 + ξ) using 1; ring
  have hd_Gs : HasDerivAt (fun u => G_fun (u * (1 - ξ)))
      (G_fun_deriv (t * (1 - ξ)) * (1 - ξ)) t := by
    change HasDerivAt (G_fun ∘ fun u => u * (1 - ξ)) _ t
    exact (hasDerivAt_G_fun hs).comp t hd_s
  have hd_Gσ : HasDerivAt (fun u => G_fun (u * (1 + ξ)))
      (G_fun_deriv (t * (1 + ξ)) * (1 + ξ)) t := by
    change HasDerivAt (G_fun ∘ fun u => u * (1 + ξ)) _ t
    exact (hasDerivAt_G_fun hσ).comp t hd_σ
  have hd_Ws : HasDerivAt (fun u => W0_fun (u * (1 - ξ)))
      (W0_deriv_m2 (t * (1 - ξ)) * (1 - ξ)) t := by
    change HasDerivAt (W0_fun ∘ fun u => u * (1 - ξ)) _ t
    exact (hasDerivAt_W0_fun_m2 hs).comp t hd_s
  have hd_Wσ : HasDerivAt (fun u => W0_fun (u * (1 + ξ)))
      (W0_deriv_m2 (t * (1 + ξ)) * (1 + ξ)) t := by
    change HasDerivAt (W0_fun ∘ fun u => u * (1 + ξ)) _ t
    exact (hasDerivAt_W0_fun_m2 hσ).comp t hd_σ
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt_m2 hd_Wprod hWpos
  have hd_es : HasDerivAt (fun u : ℝ => Real.exp (-(u * (1 - ξ))))
      (Real.exp (-(t * (1 - ξ))) * -(1 - ξ)) t := hd_s.neg.exp
  have hd_eσ : HasDerivAt (fun u : ℝ => Real.exp (-(u * (1 + ξ))))
      (Real.exp (-(t * (1 + ξ))) * -(1 + ξ)) t := hd_σ.neg.exp
  have hd_term1 := hd_G2.const_mul w0_m2
  have hd_term2 := hd_R.const_mul w4_m2
  have hd_term3 := (hd_Gs.fun_add hd_Gσ).const_mul c_A
  have hd_term4 := ((hd_es.fun_add hd_eσ).fun_sub (hasDerivAt_const t (2 * s_star))).const_mul
    (mu_m2 / (2 * m_target))
  refine (((hd_term1.fun_add hd_term2).fun_sub hd_term3).fun_add hd_term4).congr_deriv ?_
  simp only [F_A_coord_dt]
  ring

/-- `ξ ↦ F_A_fun (t*(1-ξ)) (t*(1+ξ))` 的一阶偏导 `HasDerivAt` 引理 -/
lemma hasDerivAt_F_A_coord_xi {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun v => F_A_coord t v) (F_A_coord_dxi t ξ) ξ := by
  have hfun : (fun v => F_A_coord t v) = fun v =>
      w0_m2 * G_fun (2 * t) +
        w4_m2 * Real.sqrt (W0_fun (t * (1 - v)) * W0_fun (t * (1 + v))) -
        c_A * (G_fun (t * (1 - v)) + G_fun (t * (1 + v))) +
        (mu_m2 / (2 * m_target)) *
          (Real.exp (-(t * (1 - v))) + Real.exp (-(t * (1 + v))) - 2 * s_star) := by
    ext v
    simp only [F_A_coord, F_A_fun]
    have hsum : t * (1 - v) + t * (1 + v) = 2 * t := by ring
    rw [hsum]
  rw [hfun]
  have hd_s : HasDerivAt (fun v : ℝ => t * (1 - v)) (-t) ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) ξ := by
      convert (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id' ξ) using 1; norm_num
    convert h1.const_mul t using 1; ring
  have hd_σ : HasDerivAt (fun v : ℝ => t * (1 + v)) t ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 ξ := by
      convert (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id' ξ) using 1; norm_num
    convert h1.const_mul t using 1; ring
  have hd_Gs : HasDerivAt (fun v => G_fun (t * (1 - v)))
      (G_fun_deriv (t * (1 - ξ)) * (-t)) ξ := by
    change HasDerivAt (G_fun ∘ fun v => t * (1 - v)) _ ξ
    exact (hasDerivAt_G_fun hs).comp ξ hd_s
  have hd_Gσ : HasDerivAt (fun v => G_fun (t * (1 + v)))
      (G_fun_deriv (t * (1 + ξ)) * t) ξ := by
    change HasDerivAt (G_fun ∘ fun v => t * (1 + v)) _ ξ
    exact (hasDerivAt_G_fun hσ).comp ξ hd_σ
  have hd_Ws : HasDerivAt (fun v => W0_fun (t * (1 - v)))
      (W0_deriv_m2 (t * (1 - ξ)) * (-t)) ξ := by
    change HasDerivAt (W0_fun ∘ fun v => t * (1 - v)) _ ξ
    exact (hasDerivAt_W0_fun_m2 hs).comp ξ hd_s
  have hd_Wσ : HasDerivAt (fun v => W0_fun (t * (1 + v)))
      (W0_deriv_m2 (t * (1 + ξ)) * t) ξ := by
    change HasDerivAt (W0_fun ∘ fun v => t * (1 + v)) _ ξ
    exact (hasDerivAt_W0_fun_m2 hσ).comp ξ hd_σ
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt_m2 hd_Wprod hWpos
  have hd_es : HasDerivAt (fun v : ℝ => Real.exp (-(t * (1 - v))))
      (Real.exp (-(t * (1 - ξ))) * -(-t)) ξ := hd_s.neg.exp
  have hd_eσ : HasDerivAt (fun v : ℝ => Real.exp (-(t * (1 + v))))
      (Real.exp (-(t * (1 + ξ))) * -t) ξ := hd_σ.neg.exp
  have hd_term1 := hasDerivAt_const ξ (w0_m2 * G_fun (2 * t))
  have hd_term2 := hd_R.const_mul w4_m2
  have hd_term3 := (hd_Gs.fun_add hd_Gσ).const_mul c_A
  have hd_term4 := ((hd_es.fun_add hd_eσ).fun_sub (hasDerivAt_const ξ (2 * s_star))).const_mul
    (mu_m2 / (2 * m_target))
  refine (((hd_term1.fun_add hd_term2).fun_sub hd_term3).fun_add hd_term4).congr_deriv ?_
  simp only [F_A_coord_dxi]
  ring

/-- `t ↦ F_B_fun (t*(1-ξ)) (t*(1+ξ))` 的一阶偏导 `HasDerivAt` 引理 -/
lemma hasDerivAt_F_B_coord_t {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun u => F_B_coord u ξ) (F_B_coord_dt t ξ) t := by
  have h2t : 0 < 2 * t := by linarith
  have hfun : (fun u => F_B_coord u ξ) = fun u =>
      w0_m2 * G_fun (2 * u) +
        w4_m2 * Real.sqrt (W0_fun (u * (1 - ξ)) * W0_fun (u * (1 + ξ))) -
        c_hi * G_fun (u * (1 + ξ)) - c_lo * G_fun (u * (1 - ξ)) := by
    ext u
    simp only [F_B_coord, F_B_fun]
    have hsum : u * (1 - ξ) + u * (1 + ξ) = 2 * u := by ring
    rw [hsum]
  rw [hfun]
  have hd_2u : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    convert (hasDerivAt_id' t).const_mul (2 : ℝ) using 1; ring
  have hd_G2 : HasDerivAt (fun u => G_fun (2 * u)) (G_fun_deriv (2 * t) * 2) t := by
    change HasDerivAt (G_fun ∘ fun u => 2 * u) _ t
    exact (hasDerivAt_G_fun h2t).comp t hd_2u
  have hd_s : HasDerivAt (fun u : ℝ => u * (1 - ξ)) (1 - ξ) t := by
    convert (hasDerivAt_id' t).mul_const (1 - ξ) using 1; ring
  have hd_σ : HasDerivAt (fun u : ℝ => u * (1 + ξ)) (1 + ξ) t := by
    convert (hasDerivAt_id' t).mul_const (1 + ξ) using 1; ring
  have hd_Gs : HasDerivAt (fun u => G_fun (u * (1 - ξ)))
      (G_fun_deriv (t * (1 - ξ)) * (1 - ξ)) t := by
    change HasDerivAt (G_fun ∘ fun u => u * (1 - ξ)) _ t
    exact (hasDerivAt_G_fun hs).comp t hd_s
  have hd_Gσ : HasDerivAt (fun u => G_fun (u * (1 + ξ)))
      (G_fun_deriv (t * (1 + ξ)) * (1 + ξ)) t := by
    change HasDerivAt (G_fun ∘ fun u => u * (1 + ξ)) _ t
    exact (hasDerivAt_G_fun hσ).comp t hd_σ
  have hd_Ws : HasDerivAt (fun u => W0_fun (u * (1 - ξ)))
      (W0_deriv_m2 (t * (1 - ξ)) * (1 - ξ)) t := by
    change HasDerivAt (W0_fun ∘ fun u => u * (1 - ξ)) _ t
    exact (hasDerivAt_W0_fun_m2 hs).comp t hd_s
  have hd_Wσ : HasDerivAt (fun u => W0_fun (u * (1 + ξ)))
      (W0_deriv_m2 (t * (1 + ξ)) * (1 + ξ)) t := by
    change HasDerivAt (W0_fun ∘ fun u => u * (1 + ξ)) _ t
    exact (hasDerivAt_W0_fun_m2 hσ).comp t hd_σ
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt_m2 hd_Wprod hWpos
  have hd_term1 := hd_G2.const_mul w0_m2
  have hd_term2 := hd_R.const_mul w4_m2
  have hd_term3 := hd_Gσ.const_mul c_hi
  have hd_term4 := hd_Gs.const_mul c_lo
  refine (((hd_term1.fun_add hd_term2).fun_sub hd_term3).fun_sub hd_term4).congr_deriv ?_
  simp only [F_B_coord_dt]
  ring

/-- `ξ ↦ F_B_fun (t*(1-ξ)) (t*(1+ξ))` 的一阶偏导 `HasDerivAt` 引理 -/
lemma hasDerivAt_F_B_coord_xi {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun v => F_B_coord t v) (F_B_coord_dxi t ξ) ξ := by
  have hfun : (fun v => F_B_coord t v) = fun v =>
      w0_m2 * G_fun (2 * t) +
        w4_m2 * Real.sqrt (W0_fun (t * (1 - v)) * W0_fun (t * (1 + v))) -
        c_hi * G_fun (t * (1 + v)) - c_lo * G_fun (t * (1 - v)) := by
    ext v
    simp only [F_B_coord, F_B_fun]
    have hsum : t * (1 - v) + t * (1 + v) = 2 * t := by ring
    rw [hsum]
  rw [hfun]
  have hd_s : HasDerivAt (fun v : ℝ => t * (1 - v)) (-t) ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) ξ := by
      convert (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id' ξ) using 1; norm_num
    convert h1.const_mul t using 1; ring
  have hd_σ : HasDerivAt (fun v : ℝ => t * (1 + v)) t ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 ξ := by
      convert (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id' ξ) using 1; norm_num
    convert h1.const_mul t using 1; ring
  have hd_Gs : HasDerivAt (fun v => G_fun (t * (1 - v)))
      (G_fun_deriv (t * (1 - ξ)) * (-t)) ξ := by
    change HasDerivAt (G_fun ∘ fun v => t * (1 - v)) _ ξ
    exact (hasDerivAt_G_fun hs).comp ξ hd_s
  have hd_Gσ : HasDerivAt (fun v => G_fun (t * (1 + v)))
      (G_fun_deriv (t * (1 + ξ)) * t) ξ := by
    change HasDerivAt (G_fun ∘ fun v => t * (1 + v)) _ ξ
    exact (hasDerivAt_G_fun hσ).comp ξ hd_σ
  have hd_Ws : HasDerivAt (fun v => W0_fun (t * (1 - v)))
      (W0_deriv_m2 (t * (1 - ξ)) * (-t)) ξ := by
    change HasDerivAt (W0_fun ∘ fun v => t * (1 - v)) _ ξ
    exact (hasDerivAt_W0_fun_m2 hs).comp ξ hd_s
  have hd_Wσ : HasDerivAt (fun v => W0_fun (t * (1 + v)))
      (W0_deriv_m2 (t * (1 + ξ)) * t) ξ := by
    change HasDerivAt (W0_fun ∘ fun v => t * (1 + v)) _ ξ
    exact (hasDerivAt_W0_fun_m2 hσ).comp ξ hd_σ
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt_m2 hd_Wprod hWpos
  have hd_term1 := hasDerivAt_const ξ (w0_m2 * G_fun (2 * t))
  have hd_term2 := hd_R.const_mul w4_m2
  have hd_term3 := hd_Gσ.const_mul c_hi
  have hd_term4 := hd_Gs.const_mul c_lo
  refine (((hd_term1.fun_add hd_term2).fun_sub hd_term3).fun_sub hd_term4).congr_deriv ?_
  simp only [F_B_coord_dxi]
  ring

end

end Proposal4_UnionClosed
