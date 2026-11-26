import LeanResearch.KernelBound
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# 固定精度整数区间算术与零 `native_decide` 数值证书引擎

本文件实现面向 Costa–Sadhu (`arXiv:2610.02295`) 紧区域与一维不等式验证的纯内核区间算术：
- 固定缩放因子 `S = 2^56 = 72057594037927936`（约 `7.2 × 10^16`，提供 ~17 位十进制精度）；
- 所有运算基于纯 `Int`/`Nat` 运算与 `Option IV` 域守卫，可在 Lean 4 内核中直接由 `decide` 归约，
  完全不使用 `native_decide`、不使用任何自定义公理、零 `sorry`；
- 包含：`ivAdd`, `ivSub`, `ivNeg`, `ivMul`, `ivScaleRat`, `ivDivPos`, `ivSqrt`, `ivExp`, `ivLog`，
  以及 `G_fun`, `G'`, `G''`, `W0_fun`, `W0'`, `W0''`, `F0_fun`, `∇F0`, `Hess Φ` 的严格包络与证书树验证器。
-/

set_option linter.style.longLine false

namespace Proposal4_UnionClosed
namespace IntervalCert

/-! ## 1. 固定缩放整数区间算术基础 (`S = 2^56`) -/

/-- 缩放位数 `BITS = 56` -/
def BITS : Nat := 56

/-- 固定缩放因子 `S = 2^56 = 72057594037927936` -/
def S : Int := 72057594037927936

/-- 无符号自然数缩放因子 `SN = 2^56`（用于纯 `Nat` GMP 高速 Horner 归约） -/
def SN : Nat := 72057594037927936

/-- 实数缩放因子 `(S : ℝ)` -/
noncomputable def SR : ℝ := (S : ℝ)

lemma SN_cast_int : (SN : Int) = S := rfl

lemma SN_cast_real : (SN : ℝ) = SR := by unfold SR SN S; norm_num

lemma SN_pos : 0 < SN := by unfold SN; norm_num

lemma S_pos_int : (0 : Int) < S := by decide

lemma SR_pos : (0 : ℝ) < SR := by
  unfold SR S; norm_num

lemma SR_ne_zero : SR ≠ 0 := ne_of_gt SR_pos

/-- 纯 `Nat` 二分 `log₂` 单步（无变量遮蔽、零良基递归） -/
@[inline] def fastLog2Step (shift base : Nat) (acc n : Nat) (k : Nat → Nat → Nat) : Nat :=
  if base ≤ n then k (acc + shift) (n / base) else k acc n

/-- 纯 `Nat` 二分 `log₂`（零良基递归，覆盖 `0 ≤ n < 2^128`） -/
def fastLog2 (n : Nat) : Nat :=
  fastLog2Step 64 18446744073709551616 0 n fun a n =>
  fastLog2Step 32 4294967296 a n fun a n =>
  fastLog2Step 16 65536 a n fun a n =>
  fastLog2Step 8 256 a n fun a n =>
  fastLog2Step 4 16 a n fun a n =>
  fastLog2Step 2 4 a n fun a n =>
  if 2 ≤ n then a + 1 else a

/-- 向下整除（要求 `b > 0`） -/
def flDiv (a b : Int) : Int := a / b

/-- 向上整除（要求 `b > 0`） -/
def clDiv (a b : Int) : Int := -((-a) / b)

lemma flDiv_mul_le {a b : Int} (hb : 0 < b) : b * flDiv a b ≤ a := by
  unfold flDiv
  have h1 := Int.mul_ediv_add_emod a b
  have h2 := Int.emod_nonneg a (ne_of_gt hb)
  omega

lemma le_clDiv_mul {a b : Int} (hb : 0 < b) : a ≤ b * clDiv a b := by
  unfold clDiv
  have h1 := Int.mul_ediv_add_emod (-a) b
  have h2 := Int.emod_nonneg (-a) (ne_of_gt hb)
  rw [mul_neg]
  linarith

lemma flDiv_mul_le_real {a b : Int} (hb : 0 < b) :
    (b : ℝ) * (flDiv a b : ℝ) ≤ (a : ℝ) := by
  exact_mod_cast flDiv_mul_le (a := a) hb

lemma le_clDiv_mul_real {a b : Int} (hb : 0 < b) :
    (a : ℝ) ≤ (b : ℝ) * (clDiv a b : ℝ) := by
  exact_mod_cast le_clDiv_mul (a := a) hb

lemma flDiv_le_div_real {a b : Int} (hb : 0 < b) :
    (flDiv a b : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  linarith [flDiv_mul_le_real (a := a) hb]

lemma div_real_le_clDiv {a b : Int} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (clDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  linarith [le_clDiv_mul_real (a := a) hb]

/-- 定点整数区间 `[lo / S, hi / S]` -/
structure IV where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

/-- 实数 `x` 属于区间 `I` -/
def IV.contains (I : IV) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SR ≤ x ∧ x ≤ (I.hi : ℝ) / SR

/-- 带域守卫的区间结果 `Option IV` 正确性谓词 -/
def OIVOk (o : Option IV) (x : ℝ) : Prop :=
  ∀ I : IV, o = some I → I.contains x

lemma OIVOk_none (x : ℝ) : OIVOk none x := by
  intro I h; cases h

lemma OIVOk_some {I : IV} {x : ℝ} (h : I.contains x) : OIVOk (some I) x := by
  intro J hJ; cases hJ; exact h

lemma IV.contains_lo_le_hi {I : IV} {x : ℝ} (h : I.contains x) : I.lo ≤ I.hi := by
  have h1 : (I.lo : ℝ) / SR ≤ (I.hi : ℝ) / SR := le_trans h.1 h.2
  have h2 : (I.lo : ℝ) ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt SR_pos)
    rwa [div_mul_cancel₀ _ SR_ne_zero, div_mul_cancel₀ _ SR_ne_zero] at this
  exact_mod_cast h2

/-- 单点区间 `[v / S, v / S]` -/
def ivPt (v : Int) : IV := ⟨v, v⟩

lemma ivPt_contains (v : Int) : (ivPt v).contains ((v : ℝ) / SR) :=
  ⟨le_rfl, le_rfl⟩

/-- 有理数常量的严格区间包络 `num / den` (`den > 0`) -/
def ivRat (num den : Int) : IV := ⟨flDiv (num * S) den, clDiv (num * S) den⟩

lemma ivRat_contains {num den : Int} (hden : 0 < den) :
    (ivRat num den).contains ((num : ℝ) / (den : ℝ)) := by
  unfold ivRat IV.contains
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h1 := flDiv_mul_le_real (a := num * S) hden
  have h2 := le_clDiv_mul_real (a := num * S) hden
  push_cast at h1 h2
  constructor
  · rw [div_le_div_iff₀ SR_pos hdenR]
    have : (den : ℝ) * (flDiv (num * S) den : ℝ) ≤ (num : ℝ) * SR := by simpa [SR] using h1
    linarith
  · rw [div_le_div_iff₀ hdenR SR_pos]
    have : (num : ℝ) * SR ≤ (den : ℝ) * (clDiv (num * S) den : ℝ) := by simpa [SR] using h2
    linarith

/-- 区间加法 -/
def ivAdd (a b : IV) : IV := ⟨a.lo + b.lo, a.hi + b.hi⟩

lemma ivAdd_contains {a b : IV} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (ivAdd a b).contains (x + y) := by
  unfold ivAdd IV.contains at *
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

/-- 区间减法 -/
def ivSub (a b : IV) : IV := ⟨a.lo - b.hi, a.hi - b.lo⟩

lemma ivSub_contains {a b : IV} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (ivSub a b).contains (x - y) := by
  unfold ivSub IV.contains at *
  push_cast
  rw [sub_div, sub_div]
  exact ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

/-- 区间取负 -/
def ivNeg (a : IV) : IV := ⟨-a.hi, -a.lo⟩

lemma ivNeg_contains {a : IV} {x : ℝ} (hx : a.contains x) :
    (ivNeg a).contains (-x) := by
  unfold ivNeg IV.contains at *
  push_cast
  rw [neg_div, neg_div]
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

/-- 区间绝对值上界（缩放整数形式，无 `natAbs` 转换） -/
def ivAbsMax (a : IV) : Int := max (max a.lo (-a.lo)) (max a.hi (-a.hi))

lemma ivAbsMax_bound {a : IV} {x : ℝ} (hx : a.contains x) :
    |x| ≤ (ivAbsMax a : ℝ) / SR := by
  have h1 : -a.lo ≤ ivAbsMax a := by
    unfold ivAbsMax; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have h2 : a.hi ≤ ivAbsMax a := by
    unfold ivAbsMax; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have h1R : -(a.lo : ℝ) ≤ (ivAbsMax a : ℝ) := by exact_mod_cast h1
  have h2R : (a.hi : ℝ) ≤ (ivAbsMax a : ℝ) := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · have : -((ivAbsMax a : ℝ) / SR) ≤ (a.lo : ℝ) / SR := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt SR_pos)
    exact le_trans this hx.1
  · exact le_trans hx.2 (div_le_div_of_nonneg_right h2R (le_of_lt SR_pos))

/-- 区间乘法（含非负快速路径） -/
def ivMul (a b : IV) : IV :=
  if 0 ≤ a.lo ∧ 0 ≤ b.lo then
    ⟨flDiv (a.lo * b.lo) S, clDiv (a.hi * b.hi) S⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨flDiv (min (min p1 p2) (min p3 p4)) S, clDiv (max (max p1 p2) (max p3 p4)) S⟩

private lemma prod_bounds_four {a1 a2 b1 b2 x y : ℝ}
    (hx : a1 ≤ x ∧ x ≤ a2) (hy : b1 ≤ y ∧ y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ x * y ∧
    x * y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  have hx1 : min (a1 * y) (a2 * y) ≤ x * y := by
    by_cases h : 0 ≤ y
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right hx.1 h)
    · push Not at h
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right hx.2 (le_of_lt h))
  have hx2 : x * y ≤ max (a1 * y) (a2 * y) := by
    by_cases h : 0 ≤ y
    · exact le_trans (mul_le_mul_of_nonneg_right hx.2 h) (le_max_right _ _)
    · push Not at h
      exact le_trans (mul_le_mul_of_nonpos_right hx.1 (le_of_lt h)) (le_max_left _ _)
  have ha1_lo : min (a1 * b1) (a1 * b2) ≤ a1 * y := by
    by_cases h : 0 ≤ a1
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h)
    · push Not at h
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 (le_of_lt h))
  have ha2_lo : min (a2 * b1) (a2 * b2) ≤ a2 * y := by
    by_cases h : 0 ≤ a2
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h)
    · push Not at h
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 (le_of_lt h))
  have ha1_hi : a1 * y ≤ max (a1 * b1) (a1 * b2) := by
    by_cases h : 0 ≤ a1
    · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)
    · push Not at h
      exact le_trans (mul_le_mul_of_nonpos_left hy.1 (le_of_lt h)) (le_max_left _ _)
  have ha2_hi : a2 * y ≤ max (a2 * b1) (a2 * b2) := by
    by_cases h : 0 ≤ a2
    · exact le_trans (mul_le_mul_of_nonneg_left hy.2 h) (le_max_right _ _)
    · push Not at h
      exact le_trans (mul_le_mul_of_nonpos_left hy.1 (le_of_lt h)) (le_max_left _ _)
  exact ⟨le_trans (min_le_min ha1_lo ha2_lo) hx1, le_trans hx2 (max_le_max ha1_hi ha2_hi)⟩

lemma ivMul_contains {a b : IV} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    (ivMul a b).contains (x * y) := by
  unfold ivMul
  have hS : 0 < S := S_pos_int
  have hSR : 0 < SR := SR_pos
  have hxS : (a.lo : ℝ) ≤ x * SR ∧ x * SR ≤ (a.hi : ℝ) := by
    exact ⟨(div_le_iff₀ hSR).mp hx.1, (le_div_iff₀ hSR).mp hx.2⟩
  have hyS : (b.lo : ℝ) ≤ y * SR ∧ y * SR ≤ (b.hi : ℝ) := by
    exact ⟨(div_le_iff₀ hSR).mp hy.1, (le_div_iff₀ hSR).mp hy.2⟩
  split_ifs with hpos
  · rcases hpos with ⟨ha0, hb0⟩
    have ha0R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
    have hb0R : (0 : ℝ) ≤ (b.lo : ℝ) := by exact_mod_cast hb0
    have hx0 : 0 ≤ x * SR := le_trans ha0R hxS.1
    have hy0 : 0 ≤ y * SR := le_trans hb0R hyS.1
    have hlo_prod : (a.lo : ℝ) * (b.lo : ℝ) ≤ (x * SR) * (y * SR) :=
      mul_le_mul hxS.1 hyS.1 hb0R hx0
    have hhi_prod : (x * SR) * (y * SR) ≤ (a.hi : ℝ) * (b.hi : ℝ) :=
      mul_le_mul hxS.2 hyS.2 hy0 (le_trans hx0 hxS.2)
    have hfl : SR * (flDiv (a.lo * b.lo) S : ℝ) ≤ (a.lo : ℝ) * (b.lo : ℝ) := by
      simpa [SR] using flDiv_mul_le_real (a := a.lo * b.lo) hS
    have hcl : (a.hi : ℝ) * (b.hi : ℝ) ≤ SR * (clDiv (a.hi * b.hi) S : ℝ) := by
      simpa [SR] using le_clDiv_mul_real (a := a.hi * b.hi) hS
    unfold IV.contains
    constructor
    · rw [div_le_iff₀ hSR]
      nlinarith [hSR]
    · rw [le_div_iff₀ hSR]
      nlinarith [hSR]
  · have ⟨hlo_prod, hhi_prod⟩ := prod_bounds_four hxS hyS
    set mlo : Int := min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))
    set mhi : Int := max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))
    have hmlo : (mlo : ℝ) ≤ (x * SR) * (y * SR) := by
      have hcast : (mlo : ℝ) = min (min ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (min ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
        simp only [mlo]; push_cast; rfl
      rw [hcast]; exact hlo_prod
    have hmhi : (x * SR) * (y * SR) ≤ (mhi : ℝ) := by
      have hcast : (mhi : ℝ) = max (max ((a.lo : ℝ) * (b.lo : ℝ)) ((a.lo : ℝ) * (b.hi : ℝ)))
          (max ((a.hi : ℝ) * (b.lo : ℝ)) ((a.hi : ℝ) * (b.hi : ℝ))) := by
        simp only [mhi]; push_cast; rfl
      rw [hcast]; exact hhi_prod
    have hfl : SR * (flDiv mlo S : ℝ) ≤ (mlo : ℝ) := by
      simpa [SR] using flDiv_mul_le_real (a := mlo) hS
    have hcl : (mhi : ℝ) ≤ SR * (clDiv mhi S : ℝ) := by
      simpa [SR] using le_clDiv_mul_real (a := mhi) hS
    unfold IV.contains
    constructor
    · rw [div_le_iff₀ hSR]
      nlinarith [hSR]
    · rw [le_div_iff₀ hSR]
      nlinarith [hSR]

/-- 有理数标量乘法 `num / den * a`（要求 `den > 0`） -/
def ivScaleRat (num den : Int) (a : IV) : IV :=
  if 0 ≤ num then
    ⟨flDiv (num * a.lo) den, clDiv (num * a.hi) den⟩
  else
    ⟨flDiv (num * a.hi) den, clDiv (num * a.lo) den⟩

lemma ivScaleRat_contains {num den : Int} (hden : 0 < den) {a : IV} {x : ℝ} (hx : a.contains x) :
    (ivScaleRat num den a).contains (((num : ℝ) / (den : ℝ)) * x) := by
  unfold ivScaleRat
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hxS : (a.lo : ℝ) ≤ x * SR ∧ x * SR ≤ (a.hi : ℝ) :=
    ⟨(div_le_iff₀ SR_pos).mp hx.1, (le_div_iff₀ SR_pos).mp hx.2⟩
  split_ifs with hnum
  · have hnumR : (0 : ℝ) ≤ (num : ℝ) := by exact_mod_cast hnum
    have hfl : (den : ℝ) * (flDiv (num * a.lo) den : ℝ) ≤ (num : ℝ) * (a.lo : ℝ) := by
      simpa using flDiv_mul_le_real (a := num * a.lo) hden
    have hcl : (num : ℝ) * (a.hi : ℝ) ≤ (den : ℝ) * (clDiv (num * a.hi) den : ℝ) := by
      simpa using le_clDiv_mul_real (a := num * a.hi) hden
    unfold IV.contains
    constructor
    · rw [div_le_iff₀ SR_pos]
      have h1 : (den : ℝ) * (flDiv (num * a.lo) den : ℝ) ≤ (num : ℝ) * (x * SR) := by
        nlinarith [hxS.1]
      have h2 : (flDiv (num * a.lo) den : ℝ) ≤ ((num : ℝ) * (x * SR)) / (den : ℝ) :=
        (le_div_iff₀ hdenR).mpr (by linarith)
      linarith [show ((num : ℝ) * (x * SR)) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * x * SR by ring]
    · rw [le_div_iff₀ SR_pos]
      have h1 : (num : ℝ) * (x * SR) ≤ (den : ℝ) * (clDiv (num * a.hi) den : ℝ) := by
        nlinarith [hxS.2]
      have h2 : ((num : ℝ) * (x * SR)) / (den : ℝ) ≤ (clDiv (num * a.hi) den : ℝ) :=
        (div_le_iff₀ hdenR).mpr (by linarith)
      linarith [show ((num : ℝ) * (x * SR)) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * x * SR by ring]
  · push Not at hnum
    have hnumR : (num : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hnum
    have hfl : (den : ℝ) * (flDiv (num * a.hi) den : ℝ) ≤ (num : ℝ) * (a.hi : ℝ) := by
      simpa using flDiv_mul_le_real (a := num * a.hi) hden
    have hcl : (num : ℝ) * (a.lo : ℝ) ≤ (den : ℝ) * (clDiv (num * a.lo) den : ℝ) := by
      simpa using le_clDiv_mul_real (a := num * a.lo) hden
    unfold IV.contains
    constructor
    · rw [div_le_iff₀ SR_pos]
      have h1 : (den : ℝ) * (flDiv (num * a.hi) den : ℝ) ≤ (num : ℝ) * (x * SR) := by
        nlinarith [hxS.2]
      have h2 : (flDiv (num * a.hi) den : ℝ) ≤ ((num : ℝ) * (x * SR)) / (den : ℝ) :=
        (le_div_iff₀ hdenR).mpr (by linarith)
      linarith [show ((num : ℝ) * (x * SR)) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * x * SR by ring]
    · rw [le_div_iff₀ SR_pos]
      have h1 : (num : ℝ) * (x * SR) ≤ (den : ℝ) * (clDiv (num * a.lo) den : ℝ) := by
        nlinarith [hxS.1]
      have h2 : ((num : ℝ) * (x * SR)) / (den : ℝ) ≤ (clDiv (num * a.lo) den : ℝ) :=
        (div_le_iff₀ hdenR).mpr (by linarith)
      linarith [show ((num : ℝ) * (x * SR)) / (den : ℝ) = ((num : ℝ) / (den : ℝ)) * x * SR by ring]

/-- 严格正分母区间除法 `a / b`（带守卫 `b.lo > 0`） -/
def ivDivPos (a b : IV) : Option IV :=
  if 0 < b.lo ∧ b.lo ≤ b.hi then
    if 0 ≤ a.lo then
      some ⟨flDiv (a.lo * S) b.hi, clDiv (a.hi * S) b.lo⟩
    else if a.hi ≤ 0 then
      some ⟨flDiv (a.lo * S) b.lo, clDiv (a.hi * S) b.hi⟩
    else
      some ⟨flDiv (a.lo * S) b.lo, clDiv (a.hi * S) b.lo⟩
  else
    none

private lemma flDiv_S_le_div {p q : Int} (hq : 0 < q) :
    (flDiv (p * S) q : ℝ) / SR ≤ (p : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_div_iff₀ SR_pos hqR]
  have h := flDiv_mul_le_real (a := p * S) hq
  push_cast at h
  have : (q : ℝ) * (flDiv (p * S) q : ℝ) ≤ (p : ℝ) * SR := by simpa [SR] using h
  linarith

private lemma div_le_clDiv_S {p q : Int} (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (clDiv (p * S) q : ℝ) / SR := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_div_iff₀ hqR SR_pos]
  have h := le_clDiv_mul_real (a := p * S) hq
  push_cast at h
  have : (p : ℝ) * SR ≤ (q : ℝ) * (clDiv (p * S) q : ℝ) := by simpa [SR] using h
  linarith

lemma ivDivPos_ok {a b : IV} {x y : ℝ} (hx : a.contains x) (hy : b.contains y) :
    OIVOk (ivDivPos a b) (x / y) := by
  unfold ivDivPos
  split_ifs with hpos ha0 ha1
  · rcases hpos with ⟨hb0, hble⟩
    have hbhi : 0 < b.hi := lt_of_lt_of_le hb0 hble
    have hb0R : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb0
    have hbhiR : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
    have hypos : 0 < y := lt_of_lt_of_le (div_pos hb0R SR_pos) hy.1
    have ha0R : (0 : ℝ) ≤ (a.lo : ℝ) := by exact_mod_cast ha0
    have hx0 : 0 ≤ x := le_trans (div_nonneg ha0R (le_of_lt SR_pos)) hx.1
    apply OIVOk_some
    unfold IV.contains
    constructor
    · refine le_trans (flDiv_S_le_div hbhi) ?_
      rw [div_le_div_iff₀ hbhiR hypos]
      have hx' := (div_le_iff₀ SR_pos).mp hx.1
      have hy' := (le_div_iff₀ SR_pos).mp hy.2
      nlinarith [SR_pos]
    · refine le_trans ?_ (div_le_clDiv_S hb0)
      rw [div_le_div_iff₀ hypos hb0R]
      have hx' := (le_div_iff₀ SR_pos).mp hx.2
      have hy' := (div_le_iff₀ SR_pos).mp hy.1
      nlinarith [SR_pos]
  · rcases hpos with ⟨hb0, hble⟩
    have hbhi : 0 < b.hi := lt_of_lt_of_le hb0 hble
    have hb0R : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb0
    have hbhiR : (0 : ℝ) < (b.hi : ℝ) := by exact_mod_cast hbhi
    have hypos : 0 < y := lt_of_lt_of_le (div_pos hb0R SR_pos) hy.1
    have ha1R : (a.hi : ℝ) ≤ 0 := by exact_mod_cast ha1
    have hxle0 : x ≤ 0 := le_trans hx.2 (div_nonpos_of_nonpos_of_nonneg ha1R (le_of_lt SR_pos))
    apply OIVOk_some
    unfold IV.contains
    constructor
    · refine le_trans (flDiv_S_le_div hb0) ?_
      rw [div_le_div_iff₀ hb0R hypos]
      have hx' := (div_le_iff₀ SR_pos).mp hx.1
      have hy' := (div_le_iff₀ SR_pos).mp hy.1
      have halo : (a.lo : ℝ) ≤ 0 := by linarith [hx', show x * SR ≤ 0 by nlinarith [SR_pos]]
      nlinarith [SR_pos]
    · refine le_trans ?_ (div_le_clDiv_S hbhi)
      rw [div_le_div_iff₀ hypos hbhiR]
      have hx' := (le_div_iff₀ SR_pos).mp hx.2
      have hy' := (le_div_iff₀ SR_pos).mp hy.2
      nlinarith [SR_pos]
  · rcases hpos with ⟨hb0, _⟩
    have hb0R : (0 : ℝ) < (b.lo : ℝ) := by exact_mod_cast hb0
    have hypos : 0 < y := lt_of_lt_of_le (div_pos hb0R SR_pos) hy.1
    push Not at ha0 ha1
    have ha0R : (a.lo : ℝ) < 0 := by exact_mod_cast ha0
    have ha1R : (0 : ℝ) < (a.hi : ℝ) := by exact_mod_cast ha1
    apply OIVOk_some
    unfold IV.contains
    constructor
    · refine le_trans (flDiv_S_le_div hb0) ?_
      rw [div_le_div_iff₀ hb0R hypos]
      have hx' := (div_le_iff₀ SR_pos).mp hx.1
      have hy' := (div_le_iff₀ SR_pos).mp hy.1
      by_cases hx0 : 0 ≤ x
      · nlinarith [SR_pos]
      · nlinarith [SR_pos]
    · refine le_trans ?_ (div_le_clDiv_S hb0)
      rw [div_le_div_iff₀ hypos hb0R]
      have hx' := (le_div_iff₀ SR_pos).mp hx.2
      have hy' := (div_le_iff₀ SR_pos).mp hy.1
      by_cases hx0 : 0 ≤ x
      · nlinarith [SR_pos]
      · nlinarith [SR_pos]
  · exact OIVOk_none _

/-- 快速整数 Newton 平方根迭代（纯结构递归，内核 GMP `Nat.div` 加速） -/
def newtonStep (n s : Nat) : Nat :=
  if s = 0 then 0 else (s + n / s) / 2

def newtonLoop : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | k + 1, n, s => newtonLoop k n (newtonStep n s)

def sqrtGuess (n : Nat) : Nat :=
  (2 : Nat) ^ (fastLog2 n / 2 + 1)

def isqrtLo (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let s := newtonLoop 8 n (sqrtGuess n)
    if s * s ≤ n then s
    else if (s - 1) * (s - 1) ≤ n then s - 1
    else 0

def isqrtHi (n : Nat) : Nat :=
  if n = 0 then 0
  else
    let s := newtonLoop 8 n (sqrtGuess n)
    if n ≤ s * s then s
    else if n ≤ (s + 1) * (s + 1) then s + 1
    else n + 1

lemma isqrtLo_sq_le (n : Nat) : isqrtLo n * isqrtLo n ≤ n := by
  unfold isqrtLo
  by_cases h0 : n = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    set s := newtonLoop 8 n (sqrtGuess n)
    by_cases h1 : s * s ≤ n
    · simp [h1]
    · by_cases h2 : (s - 1) * (s - 1) ≤ n
      · simp [h1, h2]
      · simp [h1, h2]

lemma le_isqrtHi_sq (n : Nat) : n ≤ isqrtHi n * isqrtHi n := by
  unfold isqrtHi
  by_cases h0 : n = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    set s := newtonLoop 8 n (sqrtGuess n)
    by_cases h1 : n ≤ s * s
    · simp [h1]
    · by_cases h2 : n ≤ (s + 1) * (s + 1)
      · simp [h1, h2]
      · simp only [h1, h2, ↓reduceIte]; nlinarith

/-- 区间平方根（带守卫 `0 ≤ a.lo`） -/
def ivSqrt (a : IV) : Option IV :=
  if 0 ≤ a.lo ∧ a.lo ≤ a.hi then
    let sn : Nat := S.toNat
    let lo := Int.ofNat (isqrtLo (a.lo.toNat * sn))
    let hi := Int.ofNat (isqrtHi (a.hi.toNat * sn))
    some ⟨lo, hi⟩
  else
    none

lemma ivSqrt_ok {a : IV} {x : ℝ} (hx : a.contains x) :
    OIVOk (ivSqrt a) (Real.sqrt x) := by
  unfold ivSqrt
  split_ifs with h
  · rcases h with ⟨h0, hle⟩
    have hhi0 : 0 ≤ a.hi := le_trans h0 hle
    have hS0 : 0 ≤ S := le_of_lt S_pos_int
    have hlo_cast : (a.lo.toNat : Int) = a.lo := Int.toNat_of_nonneg h0
    have hhi_cast : (a.hi.toNat : Int) = a.hi := Int.toNat_of_nonneg hhi0
    have hS_cast : (S.toNat : Int) = S := Int.toNat_of_nonneg hS0
    apply OIVOk_some
    unfold IV.contains
    constructor
    · have h1 := isqrtLo_sq_le (a.lo.toNat * S.toNat)
      have h1R : ((isqrtLo (a.lo.toNat * S.toNat) : ℝ)) ^ 2 ≤ (a.lo : ℝ) * SR := by
        have hnat : ((isqrtLo (a.lo.toNat * S.toNat) * isqrtLo (a.lo.toNat * S.toNat) : Nat) : ℝ) ≤
            ((a.lo.toNat * S.toNat : Nat) : ℝ) := by exact_mod_cast h1
        have hloR : (a.lo.toNat : ℝ) = (a.lo : ℝ) := by exact_mod_cast hlo_cast
        have hSR' : (S.toNat : ℝ) = SR := by unfold SR; exact_mod_cast hS_cast
        push_cast at hnat
        rw [hloR, hSR'] at hnat
        nlinarith
      have hdiv : ((isqrtLo (a.lo.toNat * S.toNat) : ℝ) / SR) ^ 2 ≤ (a.lo : ℝ) / SR := by
        rw [div_pow, div_le_div_iff₀ (pow_pos SR_pos 2) SR_pos]
        nlinarith [SR_pos]
      have hsq : ((isqrtLo (a.lo.toNat * S.toNat) : ℝ) / SR) ^ 2 ≤ x := le_trans hdiv hx.1
      have hnn : 0 ≤ (isqrtLo (a.lo.toNat * S.toNat) : ℝ) / SR :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt SR_pos)
      have hres := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hnn] at hres
      simpa using hres
    · have h1 := le_isqrtHi_sq (a.hi.toNat * S.toNat)
      have h1R : (a.hi : ℝ) * SR ≤ ((isqrtHi (a.hi.toNat * S.toNat) : ℝ)) ^ 2 := by
        have hnat : ((a.hi.toNat * S.toNat : Nat) : ℝ) ≤
            ((isqrtHi (a.hi.toNat * S.toNat) * isqrtHi (a.hi.toNat * S.toNat) : Nat) : ℝ) := by
          exact_mod_cast h1
        have hhiR : (a.hi.toNat : ℝ) = (a.hi : ℝ) := by exact_mod_cast hhi_cast
        have hSR' : (S.toNat : ℝ) = SR := by unfold SR; exact_mod_cast hS_cast
        push_cast at hnat
        rw [hhiR, hSR'] at hnat
        nlinarith
      have hdiv : (a.hi : ℝ) / SR ≤ ((isqrtHi (a.hi.toNat * S.toNat) : ℝ) / SR) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ SR_pos (pow_pos SR_pos 2)]
        nlinarith [SR_pos]
      have hsq : x ≤ ((isqrtHi (a.hi.toNat * S.toNat) : ℝ) / SR) ^ 2 := le_trans hx.2 hdiv
      have hnn : 0 ≤ (isqrtHi (a.hi.toNat * S.toNat) : ℝ) / SR :=
        div_nonneg (Nat.cast_nonneg _) (le_of_lt SR_pos)
      have hres := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hnn] at hres
      simpa using hres
  · exact OIVOk_none _

/-! ## 2. 指数 `exp` 与对数 `log` 的严格区间算术 -/

/-- `atanh` 型有限和余项引理：对于 `|u| ≤ r < 1`，
`|log((1 + u)/(1 - u)) - 2 ∑_{j < K} u^(2j+1)/(2j+1)| ≤ (2 / (1 - r^2)) * |u|^(2K+1) / (2K+1)` -/
lemma log_atanh_remainder (K : ℕ) {r u : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hu : |u| ≤ r) :
    |Real.log ((1 + u) / (1 - u)) -
        2 * ∑ j ∈ Finset.range K, u ^ (2 * j + 1) / (2 * j + 1 : ℝ)| ≤
      (2 / (1 - r ^ 2)) * |u| ^ (2 * K + 1) / (2 * K + 1 : ℝ) := by
  have h1mr2 : 0 < 1 - r ^ 2 := by nlinarith
  set C : ℝ := 2 / (1 - r ^ 2)
  set f : ℝ → ℝ := fun t =>
    Real.log ((1 + t) / (1 - t)) - 2 * ∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)
  have hf_deriv : ∀ t ∈ Set.Icc (-r) r,
      HasDerivAt f (2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hlog1 : HasDerivAt (fun s => Real.log (1 + s)) (1 / (1 + t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
      simpa [one_div] using hlin.log (ne_of_gt ht1)
    have hlog2 : HasDerivAt (fun s => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have := hlin.log (ne_of_gt ht2)
      simpa [div_eq_mul_inv] using this
    have hlog_eq : ∀ᶠ s in nhds t, Real.log ((1 + s) / (1 - s)) = Real.log (1 + s) - Real.log (1 - s) := by
      have hc1 : Continuous (fun s : ℝ => 1 + s) := continuous_const.add continuous_id
      have hc2 : Continuous (fun s : ℝ => 1 - s) := continuous_const.sub continuous_id
      have hopen : IsOpen ({s : ℝ | 0 < 1 + s} ∩ {s : ℝ | 0 < 1 - s}) :=
        (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
      filter_upwards [hopen.mem_nhds ⟨ht1, ht2⟩] with s hs
      exact Real.log_div (ne_of_gt hs.1) (ne_of_gt hs.2)
    have hlog : HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
      have hsub := hlog1.fun_sub hlog2
      have hval : 1 / (1 + t) - -1 / (1 - t) = 2 / (1 - t ^ 2) := by
        field_simp [ne_of_gt ht1, ne_of_gt ht2, h1mt2]; ring
      rw [hval] at hsub
      exact hsub.congr_of_eventuallyEq hlog_eq
    have hsum : HasDerivAt
        (fun s => 2 * ∑ j ∈ Finset.range K, s ^ (2 * j + 1) / (2 * j + 1 : ℝ))
        (2 * ∑ j ∈ Finset.range K, t ^ (2 * j)) t := by
      have hterm : ∀ j ∈ Finset.range K,
          HasDerivAt (fun s : ℝ => s ^ (2 * j + 1) / (2 * j + 1 : ℝ)) (t ^ (2 * j)) t := by
        intro j _
        have hp := (hasDerivAt_pow (2 * j + 1) t).div_const (2 * j + 1 : ℝ)
        have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        have hval : ((2 * j + 1 : ℕ) : ℝ) * t ^ (2 * j + 1 - 1) / (2 * (j : ℝ) + 1) = t ^ (2 * j) := by
          push_cast; field_simp [hne]
        rwa [hval] at hp
      simpa using (HasDerivAt.fun_sum hterm).const_mul 2
    have hgeom : (1 - t ^ 2) * (∑ j ∈ Finset.range K, t ^ (2 * j)) = 1 - t ^ (2 * K) := by
      have h1 : ∀ j, t ^ (2 * j) = (t ^ 2) ^ j := fun j => by rw [pow_mul]
      simp_rw [h1]
      have h2 := geom_sum_mul (t ^ 2) K
      have h3 : (t ^ 2) ^ K = t ^ (2 * K) := by rw [← pow_mul]
      linarith
    have hval : 2 / (1 - t ^ 2) - 2 * ∑ j ∈ Finset.range K, t ^ (2 * j) =
        2 * t ^ (2 * K) / (1 - t ^ 2) := by
      field_simp [h1mt2]
      nlinarith
    rw [← hval]
    exact hlog.fun_sub hsum
  have hf0 : f 0 = 0 := by
    simp [f]
  have hf_bound_pos : ∀ v : ℝ, 0 ≤ v → v ≤ r →
      0 ≤ f v ∧ f v ≤ C * v ^ (2 * K + 1) / (2 * K + 1 : ℝ) := by
    intro v hv0 hvr
    constructor
    · rcases eq_or_lt_of_le hv0 with rfl | hvpos
      · simp [hf0]
      · have hcont : ContinuousOn f (Set.Icc 0 v) := fun t ht =>
          (hf_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt.continuousWithinAt
        have hdif : ∀ t ∈ Set.Ioo 0 v, HasDerivAt f (2 * t ^ (2 * K) / (1 - t ^ 2)) t := fun t ht =>
          hf_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f _ hvpos hcont hdif
        have h1mc2 : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have hc_nn : 0 ≤ 2 * c ^ (2 * K) / (1 - c ^ 2) :=
          div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hc.1) _)) (le_of_lt h1mc2)
        rw [hf0, sub_zero, sub_zero] at hslope
        have : 0 ≤ f v / v := hslope ▸ hc_nn
        exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [h.2])
    · rcases eq_or_lt_of_le hv0 with rfl | hvpos
      · simp [hf0]
      · set g : ℝ → ℝ := fun t => C * t ^ (2 * K + 1) / (2 * K + 1 : ℝ) - f t
        have hg0 : g 0 = 0 := by simp [g, hf0]
        have hg_deriv : ∀ t ∈ Set.Icc 0 v,
            HasDerivAt g (C * t ^ (2 * K) - 2 * t ^ (2 * K) / (1 - t ^ 2)) t := by
          intro t ht
          have hp := ((hasDerivAt_pow (2 * K + 1) t).const_mul C).div_const (2 * K + 1 : ℝ)
          have hne : (2 * (K : ℝ) + 1) ≠ 0 := by positivity
          have hval : C * (((2 * K + 1 : ℕ) : ℝ) * t ^ (2 * K + 1 - 1)) / (2 * (K : ℝ) + 1) =
              C * t ^ (2 * K) := by push_cast; field_simp [hne]
          rw [hval] at hp
          exact hp.fun_sub (hf_deriv t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        have hcont : ContinuousOn g (Set.Icc 0 v) := fun t ht =>
          (hg_deriv t ht).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hvpos hcont
          (fun t ht => hg_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
        have h1mc2 : 1 - r ^ 2 ≤ 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
        have hc_ge : 2 / (1 - c ^ 2) ≤ C :=
          div_le_div_of_nonneg_left (by norm_num) h1mr2 h1mc2
        have hpow_nn : 0 ≤ c ^ (2 * K) := pow_nonneg (le_of_lt hc.1) _
        have hderiv_nn : 0 ≤ C * c ^ (2 * K) - 2 * c ^ (2 * K) / (1 - c ^ 2) := by
          have : 2 * c ^ (2 * K) / (1 - c ^ 2) = (2 / (1 - c ^ 2)) * c ^ (2 * K) := by ring
          rw [this]
          nlinarith
        rw [hg0, sub_zero, sub_zero] at hslope
        have hgv : 0 ≤ g v := by
          have : 0 ≤ g v / v := hslope ▸ hderiv_nn
          exact (div_nonneg_iff.mp this).elim (fun h => h.1) (fun h => by linarith [h.2])
        simp only [g] at hgv
        linarith
  have hf_odd : ∀ t, |t| ≤ r → f (-t) = -f t := by
    intro t ht
    have hlog_neg : Real.log ((1 + -t) / (1 - -t)) = -Real.log ((1 + t) / (1 - t)) := by
      have hinv : (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ := by
        rw [inv_div]; ring_nf
      rw [hinv, Real.log_inv]
    have hsum_neg : (∑ j ∈ Finset.range K, (-t) ^ (2 * j + 1) / (2 * j + 1 : ℝ)) =
        -(∑ j ∈ Finset.range K, t ^ (2 * j + 1) / (2 * j + 1 : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Odd.neg_pow ⟨j, rfl⟩, neg_div]
    simp only [f, hlog_neg, hsum_neg]
    ring
  by_cases hu0 : 0 ≤ u
  · have hpos := hf_bound_pos u hu0 (by rwa [abs_of_nonneg hu0] at hu)
    rw [abs_of_nonneg hu0, abs_of_nonneg hpos.1]
    exact hpos.2
  · push Not at hu0
    have hneg_nn : 0 ≤ -u := by linarith
    have hneg_le : -u ≤ r := by rwa [abs_of_neg hu0] at hu
    have hpos := hf_bound_pos (-u) hneg_nn hneg_le
    have hodd := hf_odd u hu
    have hfu_le : f u ≤ 0 := by linarith [hpos.1]
    rw [abs_of_neg hu0, abs_of_nonpos hfu_le]
    linarith [hpos.2]

/-- `ln 2` 的 56 位定点区间包络（宽度仅 1 ULP） -/
def LN2 : IV := ⟨49946518145322873, 49946518145322874⟩

lemma LN2_contains : LN2.contains (Real.log 2) := by
  have h := log_atanh_remainder 18 (r := (1 : ℝ) / 3) (u := (1 : ℝ) / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 : ((1 : ℝ) + 1 / 3) / (1 - 1 / 3) = 2 := by norm_num
  rw [h2] at h
  have hlo : (LN2.lo : ℝ) / SR ≤ Real.log 2 := by
    have habs := (abs_le.mp h).1
    unfold LN2 SR S
    norm_num [Finset.sum_range_succ] at habs ⊢
    linarith
  have hhi : Real.log 2 ≤ (LN2.hi : ℝ) / SR := by
    have habs := (abs_le.mp h).2
    unfold LN2 SR S
    norm_num [Finset.sum_range_succ] at habs ⊢
    linarith
  exact ⟨hlo, hhi⟩

/-- 纯 `Nat` 14 阶 Horner 多项式求值 `∑_{m=0}^{14} (r / scale)^m / m!`（`scale` 参数化避免符号证明展开大字面量） -/
def hornerExpNat (scale : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | j + 1, r, acc => hornerExpNat scale j r (scale + (acc * r) / (scale * (j + 1)))

/-- 实数版 `hornerExp` -/
noncomputable def hornerExpR : Nat → ℝ → ℝ → ℝ
  | 0, _, acc => acc
  | j + 1, r, acc => hornerExpR j r (1 + r * acc / ((j + 1 : Nat) : ℝ))

private lemma nat_div_le_real (a b : Nat) (hb : 0 < b) :
    ((a / b : Nat) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma real_div_sub_one_le_nat_div (a b : Nat) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : Nat) : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hlt : a < (a / b + 1) * b := by
    have := Nat.lt_div_mul_add hb (a := a)
    nlinarith
  have hltR : (a : ℝ) < (((a / b : Nat) : ℝ) + 1) * (b : ℝ) := by exact_mod_cast hlt
  have hdiv : (a : ℝ) / (b : ℝ) < ((a / b : Nat) : ℝ) + 1 := (div_lt_iff₀ hbR).mpr hltR
  linarith

lemma hornerExpNat_bounds (scale : Nat) (hscale : 0 < scale) (n r : Nat) :
    ∀ (accN : Nat) (accR err : ℝ),
    r ≤ scale → 0 ≤ err →
    accR - err / (scale : ℝ) ≤ (accN : ℝ) / (scale : ℝ) → (accN : ℝ) / (scale : ℝ) ≤ accR →
    hornerExpR n ((r : ℝ) / (scale : ℝ)) accR - (err + (n : ℝ)) / (scale : ℝ) ≤
      (hornerExpNat scale n r accN : ℝ) / (scale : ℝ) ∧
    (hornerExpNat scale n r accN : ℝ) / (scale : ℝ) ≤ hornerExpR n ((r : ℝ) / (scale : ℝ)) accR := by
  have hscR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hsc_ne : (scale : ℝ) ≠ 0 := ne_of_gt hscR
  induction n with
  | zero =>
    intro accN accR err _ _ hlo hhi
    simp only [hornerExpNat, hornerExpR, Nat.cast_zero, add_zero]
    exact ⟨hlo, hhi⟩
  | succ j ih =>
    intro accN accR err hr herr hlo hhi
    simp only [hornerExpNat, hornerExpR]
    have hdenpos : 0 < scale * (j + 1) := Nat.mul_pos hscale (Nat.succ_pos j)
    have hjR : (0 : ℝ) < ((j + 1 : Nat) : ℝ) := by positivity
    have hrR_nn : (0 : ℝ) ≤ (r : ℝ) / (scale : ℝ) := div_nonneg (Nat.cast_nonneg r) (le_of_lt hscR)
    have hrR_le1 : (r : ℝ) / (scale : ℝ) ≤ 1 := by
      rw [div_le_one hscR]; exact_mod_cast hr
    have hdiv_le := nat_div_le_real (accN * r) (scale * (j + 1)) hdenpos
    have hdiv_ge := real_div_sub_one_le_nat_div (accN * r) (scale * (j + 1)) hdenpos
    have hcast_prod : ((accN * r : Nat) : ℝ) / ((scale * (j + 1) : Nat) : ℝ) / (scale : ℝ) =
        (r : ℝ) / (scale : ℝ) * ((accN : ℝ) / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul]; field_simp [hsc_ne, ne_of_gt hjR]
    have hnew_hi : ((scale + (accN * r) / (scale * (j + 1)) : Nat) : ℝ) / (scale : ℝ) ≤
        1 + (r : ℝ) / (scale : ℝ) * accR / ((j + 1 : Nat) : ℝ) := by
      rw [Nat.cast_add, add_div, div_self hsc_ne]
      have h1 : (((accN * r) / (scale * (j + 1)) : Nat) : ℝ) / (scale : ℝ) ≤
          (r : ℝ) / (scale : ℝ) * ((accN : ℝ) / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) := by
        rw [← hcast_prod]; exact div_le_div_of_nonneg_right hdiv_le (le_of_lt hscR)
      have h2 : (r : ℝ) / (scale : ℝ) * ((accN : ℝ) / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) ≤
          (r : ℝ) / (scale : ℝ) * accR / ((j + 1 : Nat) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hrR_nn) (le_of_lt hjR)
      linarith
    have hnew_lo : (1 + (r : ℝ) / (scale : ℝ) * accR / ((j + 1 : Nat) : ℝ)) - (err + 1) / (scale : ℝ) ≤
        ((scale + (accN * r) / (scale * (j + 1)) : Nat) : ℝ) / (scale : ℝ) := by
      rw [Nat.cast_add scale, add_div (scale : ℝ), div_self hsc_ne]
      have h1 : (r : ℝ) / (scale : ℝ) * ((accN : ℝ) / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) - 1 / (scale : ℝ) ≤
          (((accN * r) / (scale * (j + 1)) : Nat) : ℝ) / (scale : ℝ) := by
        have := div_le_div_of_nonneg_right hdiv_ge (le_of_lt hscR)
        rw [sub_div, hcast_prod] at this; exact this
      have h2 : (r : ℝ) / (scale : ℝ) * (accR - err / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) ≤
          (r : ℝ) / (scale : ℝ) * ((accN : ℝ) / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlo hrR_nn) (le_of_lt hjR)
      have hjge1 : (1 : ℝ) ≤ ((j + 1 : Nat) : ℝ) := by exact_mod_cast (Nat.succ_pos j)
      have hfrac : (r : ℝ) / (scale : ℝ) / ((j + 1 : Nat) : ℝ) ≤ 1 := by
        rw [div_le_one hjR]; exact le_trans hrR_le1 hjge1
      have herr_bound : (r : ℝ) / (scale : ℝ) / ((j + 1 : Nat) : ℝ) * (err / (scale : ℝ)) ≤ err / (scale : ℝ) := by
        have := mul_le_mul_of_nonneg_right hfrac (div_nonneg herr (le_of_lt hscR))
        linarith
      have hrew : (r : ℝ) / (scale : ℝ) * (accR - err / (scale : ℝ)) / ((j + 1 : Nat) : ℝ) =
          (r : ℝ) / (scale : ℝ) * accR / ((j + 1 : Nat) : ℝ) - (r : ℝ) / (scale : ℝ) / ((j + 1 : Nat) : ℝ) * (err / (scale : ℝ)) := by
        ring
      rw [add_div]
      linarith
    have hih := ih (scale + (accN * r) / (scale * (j + 1)))
      (1 + (r : ℝ) / (scale : ℝ) * accR / ((j + 1 : Nat) : ℝ)) (err + 1) hr (by linarith) hnew_lo hnew_hi
    have hcast_j : err + 1 + (j : ℝ) = err + ((j + 1 : Nat) : ℝ) := by push_cast; ring
    rwa [hcast_j] at hih

lemma hornerExpR_14_eq_sum (r : ℝ) :
    hornerExpR 14 r 1 = ∑ m ∈ Finset.range 15, r ^ m / (m.factorial : ℝ) := by
  simp only [hornerExpR, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial]
  norm_num
  ring

private lemma exp_sub_le_two_mul {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2 / 5) :
    Real.exp b - Real.exp a ≤ 2 * (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have hcont : ContinuousOn Real.exp (Set.Icc a b) := Real.continuous_exp.continuousOn
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.exp Real.exp hlt hcont
      (fun x _ => Real.hasDerivAt_exp x)
    have hcexp : Real.exp c ≤ 2 := by
      have hc1 : Real.exp c ≤ Real.exp (1 / 2) := Real.exp_le_exp.mpr (by linarith [hc.2])
      have hsq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      have he1 := Real.exp_one_lt_d9
      nlinarith [Real.exp_pos (1 / 2)]
    have heq : Real.exp b - Real.exp a = Real.exp c * (b - a) := by
      rw [hslope, div_mul_cancel₀ _ (by linarith)]
    nlinarith

/-- 原子化封装 14 阶纯 `Nat` 指数 Horner（防止证明中 `omega`/`linarith` 展开 14 层符号整除） -/
def hornerExp14 (r : Nat) : Nat := hornerExpNat SN 14 r SN

private lemma hornerExp14_exp_bounds_aux {r vN : Nat} {P : ℝ} (hr : (r : ℝ) / SR ≤ 2 / 5)
    (hv1 : P - 14 / SR ≤ (vN : ℝ) / SR) (hv2 : (vN : ℝ) / SR ≤ P)
    (hP : P = ∑ m ∈ Finset.range 15, ((r : ℝ) / SR) ^ m / (m.factorial : ℝ)) :
    (vN : ℝ) / SR - 1 / SR ≤ Real.exp ((r : ℝ) / SR) ∧
    Real.exp ((r : ℝ) / SR) ≤ (vN : ℝ) / SR + 15 / SR := by
  have hrem := Real.exp_bound (x := (r : ℝ) / SR) (by rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg r) (le_of_lt SR_pos))]; linarith)
    (n := 15) (by norm_num)
  rw [← hP] at hrem
  have hrem_le : |(r : ℝ) / SR| ^ 15 * ((16 : ℝ) / ((Nat.factorial 15 : ℝ) * 15)) ≤ 1 / SR := by
    have hpow : |(r : ℝ) / SR| ^ 15 ≤ ((2 : ℝ) / 5) ^ 15 :=
      pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (div_nonneg (Nat.cast_nonneg r) (le_of_lt SR_pos))]; exact hr) 15
    have hconst : ((2 : ℝ) / 5) ^ 15 * ((16 : ℝ) / ((Nat.factorial 15 : ℝ) * 15)) ≤ 1 / SR := by
      unfold SR S; norm_num [Nat.factorial]
    have hfac : (0 : ℝ) ≤ (16 : ℝ) / ((Nat.factorial 15 : ℝ) * 15) := by positivity
    exact le_trans (mul_le_mul_of_nonneg_right hpow hfac) hconst
  have hcast : ((Nat.succ 15 : Nat) : ℝ) / ((Nat.factorial 15 : ℝ) * (15 : Nat)) =
      (16 : ℝ) / ((Nat.factorial 15 : ℝ) * 15) := by norm_num
  rw [hcast] at hrem
  have ⟨hl, hu⟩ := abs_le.mp (le_trans hrem hrem_le)
  have h15 : (14 : ℝ) / SR + 1 / SR = 15 / SR := by ring
  exact ⟨by linarith, by linarith⟩

private lemma hornerExp14_exp_bounds {r : Nat} (hr : (r : ℝ) / SR ≤ 2 / 5) :
    ((hornerExp14 r : Nat) : ℝ) / SR - 1 / SR ≤ Real.exp ((r : ℝ) / SR) ∧
    Real.exp ((r : ℝ) / SR) ≤ ((hornerExp14 r : Nat) : ℝ) / SR + 15 / SR := by
  have hrSN : r ≤ SN := by
    have h1 : (r : ℝ) ≤ SR := by
      have := (div_le_iff₀ SR_pos).mp hr; linarith [SR_pos]
    rw [← SN_cast_real] at h1; exact_mod_cast h1
  have h1eq : (SN : ℝ) / (SN : ℝ) = 1 := div_self (by rw [SN_cast_real]; exact SR_ne_zero)
  have hhb := hornerExpNat_bounds SN SN_pos 14 r SN 1 0 hrSN le_rfl
    (by rw [zero_div, sub_zero, h1eq]) (by rw [h1eq])
  rw [SN_cast_real] at hhb
  have h14 : (0 + (14 : Nat) : ℝ) / SR = 14 / SR := by norm_num
  rw [h14] at hhb
  exact hornerExp14_exp_bounds_aux hr hhb.1 hhb.2 (hornerExpR_14_eq_sum _)

/-- `2^k` 缩放整数区间（`k : Int`） -/
def ivScalePow2 (k : Int) (I : IV) : IV :=
  if 0 ≤ k then
    let p : Int := (2 : Int) ^ k.toNat
    ⟨I.lo * p, I.hi * p⟩
  else
    let p : Int := (2 : Int) ^ (-k).toNat
    ⟨flDiv I.lo p, clDiv I.hi p⟩

lemma ivScalePow2_contains (k : Int) {I : IV} {x : ℝ} (hx : I.contains x) :
    (ivScalePow2 k I).contains ((2 : ℝ) ^ k * x) := by
  unfold ivScalePow2
  split_ifs with hk
  · set n : Nat := k.toNat
    have hkn : (n : Int) = k := Int.toNat_of_nonneg hk
    have h2eq : (2 : ℝ) ^ k = (2 : ℝ) ^ n := by rw [← hkn, zpow_natCast]
    have hp_pos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    unfold IV.contains at *
    push_cast
    rw [h2eq, mul_div_right_comm, mul_div_right_comm]
    exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · push Not at hk
    set n : Nat := (-k).toNat
    have hkn : (n : Int) = -k := Int.toNat_of_nonneg (by omega)
    have hp_int : (0 : Int) < (2 : Int) ^ n := by positivity
    have hp_R : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h2eq : (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ n := by
      rw [show k = -(n : Int) by omega, zpow_neg, zpow_natCast, one_div]
    have hfl : (2 : ℝ) ^ n * (flDiv I.lo ((2 : Int) ^ n) : ℝ) ≤ (I.lo : ℝ) := by
      simpa using flDiv_mul_le_real (a := I.lo) hp_int
    have hcl : (I.hi : ℝ) ≤ (2 : ℝ) ^ n * (clDiv I.hi ((2 : Int) ^ n) : ℝ) := by
      simpa using le_clDiv_mul_real (a := I.hi) hp_int
    unfold IV.contains at *
    rw [h2eq, one_div_mul_eq_div]
    constructor
    · have h1 : (flDiv I.lo ((2 : Int) ^ n) : ℝ) / SR ≤ (I.lo : ℝ) / SR / (2 : ℝ) ^ n := by
        rw [div_div, div_le_div_iff₀ SR_pos (mul_pos SR_pos hp_R)]
        nlinarith [SR_pos]
      exact le_trans h1 (div_le_div_of_nonneg_right hx.1 (le_of_lt hp_R))
    · have h1 : (I.hi : ℝ) / SR / (2 : ℝ) ^ n ≤ (clDiv I.hi ((2 : Int) ^ n) : ℝ) / SR := by
        rw [div_div, div_le_div_iff₀ (mul_pos SR_pos hp_R) SR_pos]
        nlinarith [SR_pos]
      exact le_trans (div_le_div_of_nonneg_right hx.2 (le_of_lt hp_R)) h1

/-- 单点指数区间 `exp(x / S)`：范围归约 `x = k ln 2 + r` + 纯 `Nat` 14 阶 Horner + 严格余项 -/
def expPt (x : Int) : Option IV :=
  let k : Int := (x + LN2.lo / 2) / LN2.lo
  let rLo : Int := if 0 ≤ k then x - k * LN2.hi else x - k * LN2.lo
  let rHi : Int := if 0 ≤ k then x - k * LN2.lo else x - k * LN2.hi
  let lim : Int := (2 * S) / 5
  if -lim ≤ rLo ∧ rHi ≤ lim then
    if 0 ≤ rLo then
      let v : Int := Int.ofNat (hornerExp14 rLo.toNat)
      some (ivScalePow2 k ⟨v - 1, v + 15 + 2 * (rHi - rLo)⟩)
    else if rHi ≤ 0 then
      let a : Nat := (-rHi).toNat
      let v : Int := Int.ofNat (hornerExp14 a)
      let eLo : Int := v - 1
      let eHi : Int := v + 15 + 2 * (rHi - rLo)
      if 0 < eLo then
        some (ivScalePow2 k ⟨flDiv (S * S) eHi, clDiv (S * S) eLo⟩)
      else none
    else
      some (ivScalePow2 k ⟨S + rLo, S + 2 * rHi⟩)
  else
    none

lemma expPt_ok (x : Int) : OIVOk (expPt x) (Real.exp ((x : ℝ) / SR)) := by
  unfold expPt
  dsimp only
  set k : Int := (x + LN2.lo / 2) / LN2.lo
  set rLo : Int := if 0 ≤ k then x - k * LN2.hi else x - k * LN2.lo
  set rHi : Int := if 0 ≤ k then x - k * LN2.lo else x - k * LN2.hi
  set lim : Int := (2 * S) / 5
  set r : ℝ := (x : ℝ) / SR - (k : ℝ) * Real.log 2
  have hLN2 := LN2_contains
  have hr_bounds : (rLo : ℝ) / SR ≤ r ∧ r ≤ (rHi : ℝ) / SR := by
    simp only [rLo, rHi, r]
    split_ifs with hk
    · have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      push_cast; rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc]
      exact ⟨by nlinarith [hLN2.2], by nlinarith [hLN2.1]⟩
    · push Not at hk
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hk
      push_cast; rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc]
      exact ⟨by nlinarith [hLN2.1], by nlinarith [hLN2.2]⟩
  have hlim_le : (lim : ℝ) / SR ≤ 2 / 5 := by unfold lim SR S; norm_num
  have hexp_eq : (2 : ℝ) ^ k * Real.exp r = Real.exp ((x : ℝ) / SR) := by
    have h2k : (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_intCast]
    rw [h2k, ← Real.exp_add]; congr 1; simp only [r]; ring
  by_cases hdom : -lim ≤ rLo ∧ rHi ≤ lim
  · simp only [hdom, and_self, ↓reduceIte]
    have hrHi_le : (rHi : ℝ) / SR ≤ 2 / 5 :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hdom.2) (le_of_lt SR_pos)) hlim_le
    have hrLo_ge : -(2 / 5 : ℝ) ≤ (rLo : ℝ) / SR := by
      have h1 : (-(lim : Int) : ℝ) / SR ≤ (rLo : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast hdom.1) (le_of_lt SR_pos)
      rw [neg_div] at h1; linarith
    have hrLo_le_rHi : (rLo : ℝ) / SR ≤ (rHi : ℝ) / SR := le_trans hr_bounds.1 hr_bounds.2
    by_cases hpos : 0 ≤ rLo
    · simp only [hpos, ↓reduceIte]
      apply OIVOk_some
      have ha_eq : (rLo.toNat : ℝ) = (rLo : ℝ) := by
        have h : (rLo.toNat : Int) = rLo := Int.toNat_of_nonneg hpos
        exact_mod_cast h
      have ha_le : (rLo.toNat : ℝ) / SR ≤ 2 / 5 := by rw [ha_eq]; linarith
      have hhb := hornerExp14_exp_bounds ha_le
      rw [ha_eq] at hhb
      have hlip := exp_sub_le_two_mul
        (div_nonneg (by exact_mod_cast hpos) (le_of_lt SR_pos)) hrLo_le_rHi hrHi_le
      have hmid : (IV.mk (Int.ofNat (hornerExp14 rLo.toNat) - 1)
          (Int.ofNat (hornerExp14 rLo.toNat) + 15 + 2 * (rHi - rLo))).contains (Real.exp r) := by
        unfold IV.contains; dsimp only; simp only [Int.ofNat_eq_natCast]; push_cast
        rw [sub_div, add_div, add_div, mul_div_assoc, sub_div]
        have hmono1 : Real.exp ((rLo : ℝ) / SR) ≤ Real.exp r := Real.exp_le_exp.mpr hr_bounds.1
        have hmono2 : Real.exp r ≤ Real.exp ((rHi : ℝ) / SR) := Real.exp_le_exp.mpr hr_bounds.2
        exact ⟨by linarith [hhb.1], by linarith [hhb.2]⟩
      have hscaled := ivScalePow2_contains k hmid
      rwa [hexp_eq] at hscaled
    · simp only [hpos, ↓reduceIte]
      by_cases hneg : rHi ≤ 0
      · simp only [hneg, ↓reduceIte]
        set a : Nat := (-rHi).toNat
        set v : Int := Int.ofNat (hornerExp14 a)
        set eLo : Int := v - 1
        set eHi : Int := v + 15 + 2 * (rHi - rLo)
        by_cases heLo : 0 < eLo
        · simp only [heLo, ↓reduceIte]
          apply OIVOk_some
          have ha_eq : (a : ℝ) = -(rHi : ℝ) := by
            have h : (a : Int) = -rHi := Int.toNat_of_nonneg (by omega)
            exact_mod_cast h
          have ha_le : (a : ℝ) / SR ≤ 2 / 5 := by rw [ha_eq, neg_div]; linarith
          have hhb := hornerExp14_exp_bounds ha_le
          rw [ha_eq, neg_div] at hhb
          have hlip := exp_sub_le_two_mul
            (by rw [← neg_div]; exact div_nonneg (by exact_mod_cast (by omega : 0 ≤ -rHi)) (le_of_lt SR_pos))
            (by linarith : -((rHi : ℝ) / SR) ≤ -((rLo : ℝ) / SR)) (by linarith)
          have hneg_in : (eLo : ℝ) / SR ≤ Real.exp (-r) ∧ Real.exp (-r) ≤ (eHi : ℝ) / SR := by
            simp only [eLo, eHi, v, Int.ofNat_eq_natCast]; push_cast
            rw [sub_div, add_div, add_div, mul_div_assoc, sub_div]
            have hmono1 : Real.exp (-((rHi : ℝ) / SR)) ≤ Real.exp (-r) := Real.exp_le_exp.mpr (by linarith [hr_bounds.2])
            have hmono2 : Real.exp (-r) ≤ Real.exp (-((rLo : ℝ) / SR)) := Real.exp_le_exp.mpr (by linarith [hr_bounds.1])
            exact ⟨by linarith [hhb.1], by linarith [hhb.2]⟩
          have heLoR : (0 : ℝ) < (eLo : ℝ) := by exact_mod_cast heLo
          have heHi_int : 0 < eHi := by
            have : rLo ≤ rHi := by
              have := (div_le_div_iff_of_pos_right SR_pos).mp hrLo_le_rHi
              exact_mod_cast this
            omega
          have heHiR : (0 : ℝ) < (eHi : ℝ) := by exact_mod_cast heHi_int
          have hinv_eq : Real.exp r = 1 / Real.exp (-r) := by rw [Real.exp_neg, one_div, inv_inv]
          have hmid : (IV.mk (flDiv (S * S) eHi) (clDiv (S * S) eLo)).contains (Real.exp r) := by
            unfold IV.contains; dsimp only; rw [hinv_eq]
            constructor
            · refine le_trans (flDiv_S_le_div heHi_int) ?_
              have h1 : (S : ℝ) / (eHi : ℝ) = 1 / ((eHi : ℝ) / SR) := by
                unfold SR; field_simp [SR_ne_zero, ne_of_gt heHiR]
              rw [h1]; exact one_div_le_one_div_of_le (Real.exp_pos (-r)) hneg_in.2
            · refine le_trans ?_ (div_le_clDiv_S heLo)
              have h1 : (S : ℝ) / (eLo : ℝ) = 1 / ((eLo : ℝ) / SR) := by
                unfold SR; field_simp [SR_ne_zero, ne_of_gt heLoR]
              rw [h1]; exact one_div_le_one_div_of_le (div_pos heLoR SR_pos) hneg_in.1
          have hscaled := ivScalePow2_contains k hmid
          rwa [hexp_eq] at hscaled
        · simp only [heLo, ↓reduceIte]; exact OIVOk_none _
      · simp only [hneg, ↓reduceIte]
        apply OIVOk_some
        have hrHi_pos : (0 : ℝ) ≤ (rHi : ℝ) / SR :=
          div_nonneg (by exact_mod_cast (by omega : 0 ≤ rHi)) (le_of_lt SR_pos)
        have hlo_e : 1 + (rLo : ℝ) / SR ≤ Real.exp r := by
          have h1 : 1 + (rLo : ℝ) / SR ≤ Real.exp ((rLo : ℝ) / SR) := by linarith [Real.add_one_le_exp ((rLo : ℝ) / SR)]
          exact le_trans h1 (Real.exp_le_exp.mpr hr_bounds.1)
        have hhi_e : Real.exp r ≤ 1 + 2 * ((rHi : ℝ) / SR) := by
          have h1 := exp_sub_le_two_mul le_rfl hrHi_pos hrHi_le
          rw [Real.exp_zero, sub_zero] at h1
          exact le_trans (Real.exp_le_exp.mpr hr_bounds.2) (by linarith)
        have hmid : (IV.mk (S + rLo) (S + 2 * rHi)).contains (Real.exp r) := by
          unfold IV.contains; dsimp only; push_cast
          rw [add_div, add_div, mul_div_assoc, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨hlo_e, hhi_e⟩
        have hscaled := ivScalePow2_contains k hmid
        rwa [hexp_eq] at hscaled
  · simp only [hdom, ↓reduceIte]; exact OIVOk_none _

/-- 区间指数（利用 `Real.exp` 严格单调，单点短路） -/
def ivExp (a : IV) : Option IV :=
  if a.lo = a.hi then expPt a.lo
  else
    match expPt a.lo, expPt a.hi with
    | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
    | _, _ => none

lemma ivExp_ok {a : IV} {x : ℝ} (hx : a.contains x) :
    OIVOk (ivExp a) (Real.exp x) := by
  unfold ivExp
  by_cases heq : a.lo = a.hi
  · simp only [heq, ↓reduceIte]
    have hxeq : x = (a.hi : ℝ) / SR := le_antisymm hx.2 (by rw [← heq]; exact hx.1)
    rw [hxeq]; exact expPt_ok a.hi
  · simp only [heq, ↓reduceIte]
    cases hlo : expPt a.lo with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : expPt a.hi with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := expPt_ok a.lo loI hlo
        have h2 := expPt_ok a.hi hiI hhi
        exact ⟨le_trans h1.1 (Real.exp_le_exp.mpr hx.1), le_trans (Real.exp_le_exp.mpr hx.2) h2.2⟩

/-- 纯 `Nat` 12 项 Horner 求值 `∑_{j=0}^{11} (u2 / scale)^j / (2j+1)`（`scale` 参数化避免符号证明展开大字面量） -/
def hornerAtanhNat (scale : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | j + 1, u2, acc => hornerAtanhNat scale j u2 (scale / (2 * j + 1) + (u2 * acc) / scale)

noncomputable def hornerAtanhR : Nat → ℝ → ℝ → ℝ
  | 0, _, acc => acc
  | j + 1, u2, acc => hornerAtanhR j u2 ((1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2 * acc)

lemma hornerAtanhNat_bounds (scale : Nat) (hscale : 0 < scale) (n u2N : Nat) (u2R : ℝ) :
    ∀ (accN : Nat) (accR err : ℝ),
    0 ≤ u2R → u2R ≤ 1 / 25 →
    u2R - 2 / (scale : ℝ) ≤ (u2N : ℝ) / (scale : ℝ) → (u2N : ℝ) / (scale : ℝ) ≤ u2R →
    0 ≤ accR → accR ≤ 2 → 0 ≤ err →
    accR - err / (scale : ℝ) ≤ (accN : ℝ) / (scale : ℝ) → (accN : ℝ) / (scale : ℝ) ≤ accR →
    hornerAtanhR n u2R accR - (err + 6 * (n : ℝ)) / (scale : ℝ) ≤
      (hornerAtanhNat scale n u2N accN : ℝ) / (scale : ℝ) ∧
    (hornerAtanhNat scale n u2N accN : ℝ) / (scale : ℝ) ≤ hornerAtanhR n u2R accR ∧
    0 ≤ hornerAtanhR n u2R accR ∧ hornerAtanhR n u2R accR ≤ 2 := by
  have hscR : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  have hsc_ne : (scale : ℝ) ≠ 0 := ne_of_gt hscR
  induction n with
  | zero =>
    intro accN accR err _ _ _ _ hacc0 hacc2 _ hlo hhi
    simp only [hornerAtanhNat, hornerAtanhR, Nat.cast_zero, mul_zero, add_zero]
    exact ⟨hlo, hhi, hacc0, hacc2⟩
  | succ j ih =>
    intro accN accR err hu0 hu25 hulo huhi hacc0 hacc2 herr hlo hhi
    simp only [hornerAtanhNat, hornerAtanhR]
    have h2jpos : 0 < 2 * j + 1 := by omega
    have h2jR : (0 : ℝ) < ((2 * j + 1 : Nat) : ℝ) := by positivity
    have h2jge1 : (1 : ℝ) ≤ ((2 * j + 1 : Nat) : ℝ) := by exact_mod_cast h2jpos
    have hinv_le1 : (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) ≤ 1 := by rw [div_le_one h2jR]; exact h2jge1
    have hnewR0 : 0 ≤ (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2R * accR := by positivity
    have hnewR2 : (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2R * accR ≤ 2 := by
      have hm := mul_le_mul hu25 hacc2 hacc0 (by norm_num)
      linarith
    have hd1_le := nat_div_le_real scale (2 * j + 1) h2jpos
    have hd1_ge := real_div_sub_one_le_nat_div scale (2 * j + 1) h2jpos
    have hd2_le := nat_div_le_real (u2N * accN) scale hscale
    have hd2_ge := real_div_sub_one_le_nat_div (u2N * accN) scale hscale
    have hterm1_le : ((scale / (2 * j + 1) : Nat) : ℝ) / (scale : ℝ) ≤ 1 / ((2 * j + 1 : Nat) : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hd1_le (le_of_lt hscR)
      rw [div_right_comm, div_self hsc_ne] at h1; exact h1
    have hterm1_ge : 1 / ((2 * j + 1 : Nat) : ℝ) - 1 / (scale : ℝ) ≤ ((scale / (2 * j + 1) : Nat) : ℝ) / (scale : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hd1_ge (le_of_lt hscR)
      rw [sub_div, div_right_comm, div_self hsc_ne] at h1; exact h1
    have hterm2_le : (((u2N * accN) / scale : Nat) : ℝ) / (scale : ℝ) ≤ ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right hd2_le (le_of_lt hscR)
      rw [Nat.cast_mul] at h1
      have hrew : (u2N : ℝ) * (accN : ℝ) / (scale : ℝ) / (scale : ℝ) = ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) := by ring
      linarith
    have hterm2_ge : ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) - 1 / (scale : ℝ) ≤ (((u2N * accN) / scale : Nat) : ℝ) / (scale : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hd2_ge (le_of_lt hscR)
      rw [sub_div, Nat.cast_mul] at h1
      have hrew : (u2N : ℝ) * (accN : ℝ) / (scale : ℝ) / (scale : ℝ) = ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) := by ring
      linarith
    have hu2N_nn : (0 : ℝ) ≤ (u2N : ℝ) / (scale : ℝ) := div_nonneg (Nat.cast_nonneg u2N) (le_of_lt hscR)
    have haccN_nn : (0 : ℝ) ≤ (accN : ℝ) / (scale : ℝ) := div_nonneg (Nat.cast_nonneg accN) (le_of_lt hscR)
    have hprod_le : ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) ≤ u2R * accR :=
      mul_le_mul huhi hhi haccN_nn hu0
    have hprod_diff : u2R * accR - ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) ≤ (err + 4) / (scale : ℝ) := by
      have hsplit : u2R * accR - ((u2N : ℝ) / (scale : ℝ)) * ((accN : ℝ) / (scale : ℝ)) =
          (u2R - (u2N : ℝ) / (scale : ℝ)) * accR + ((u2N : ℝ) / (scale : ℝ)) * (accR - (accN : ℝ) / (scale : ℝ)) := by ring
      have h1 : (u2R - (u2N : ℝ) / (scale : ℝ)) * accR ≤ (2 / (scale : ℝ)) * 2 :=
        mul_le_mul (by linarith) hacc2 hacc0 (div_nonneg (by norm_num) (le_of_lt hscR))
      have h2 : ((u2N : ℝ) / (scale : ℝ)) * (accR - (accN : ℝ) / (scale : ℝ)) ≤ 1 * (err / (scale : ℝ)) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      have h4 : (2 / (scale : ℝ)) * 2 = 4 / (scale : ℝ) := by ring
      rw [add_div]; linarith
    have hnew_hi : ((scale / (2 * j + 1) + (u2N * accN) / scale : Nat) : ℝ) / (scale : ℝ) ≤
        (1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2R * accR := by
      rw [Nat.cast_add, add_div]; linarith
    have hnew_lo : ((1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2R * accR) - (err + 6) / (scale : ℝ) ≤
        ((scale / (2 * j + 1) + (u2N * accN) / scale : Nat) : ℝ) / (scale : ℝ) := by
      rw [Nat.cast_add (scale / (2 * j + 1)), add_div err, add_div]
      rw [add_div] at hprod_diff
      have h6 : (4 : ℝ) / (scale : ℝ) + 1 / (scale : ℝ) + 1 / (scale : ℝ) = 6 / (scale : ℝ) := by ring
      linarith
    have hih := ih (scale / (2 * j + 1) + (u2N * accN) / scale)
      ((1 : ℝ) / ((2 * j + 1 : Nat) : ℝ) + u2R * accR) (err + 6)
      hu0 hu25 hulo huhi hnewR0 hnewR2 (by linarith) hnew_lo hnew_hi
    have hcast_j : err + 6 + 6 * (j : ℝ) = err + 6 * ((j + 1 : Nat) : ℝ) := by push_cast; ring
    rwa [hcast_j] at hih

lemma hornerAtanhR_11_eq_sum (u : ℝ) :
    2 * u * hornerAtanhR 11 (u * u) (1 / 23) =
      2 * ∑ j ∈ Finset.range 12, u ^ (2 * j + 1) / (2 * j + 1 : ℝ) := by
  simp only [hornerAtanhR, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num
  ring

/-- 启发式寻找 `k : Int` 使 `x / (S * 2^k) ∈ [2/3, 4/3]`（纯结构递归） -/
def findLogShiftLoop : Nat → Int → Int → Int
  | 0, _, k => k
  | fuel + 1, x, k =>
    if 0 ≤ k then
      let den := S * ((2 : Int) ^ k.toNat)
      if 3 * x > 4 * den then findLogShiftLoop fuel x (k + 1)
      else if 3 * x < 2 * den then findLogShiftLoop fuel x (k - 1)
      else k
    else
      let num := x * ((2 : Int) ^ (-k).toNat)
      if 3 * num > 4 * S then findLogShiftLoop fuel x (k + 1)
      else if 3 * num < 2 * S then findLogShiftLoop fuel x (k - 1)
      else k

/-- 原子化封装 12 项纯 `Nat` `atanh` Horner（防止证明中 `linarith` 展开 11 层符号整除） -/
def hornerAtanh11 (u2 : Nat) : Nat := hornerAtanhNat SN 11 u2 (SN / 23)

private lemma hornerAtanh11_bounds {u2N : Nat} {u2R : ℝ}
    (hu0 : 0 ≤ u2R) (hu25 : u2R ≤ 1 / 25)
    (hulo : u2R - 2 / SR ≤ (u2N : ℝ) / SR) (huhi : (u2N : ℝ) / SR ≤ u2R) :
    hornerAtanhR 11 u2R (1 / 23) - 67 / SR ≤ (hornerAtanh11 u2N : ℝ) / SR ∧
    (hornerAtanh11 u2N : ℝ) / SR ≤ hornerAtanhR 11 u2R (1 / 23) ∧
    0 ≤ hornerAtanhR 11 u2R (1 / 23) ∧ hornerAtanhR 11 u2R (1 / 23) ≤ 2 := by
  have hSN_nn : (0 : ℝ) ≤ (SN : ℝ) := Nat.cast_nonneg SN
  have hSN_ne : (SN : ℝ) ≠ 0 := by rw [SN_cast_real]; exact SR_ne_zero
  have hacc0_le : ((SN / 23 : Nat) : ℝ) / (SN : ℝ) ≤ 1 / 23 := by
    have h1 := div_le_div_of_nonneg_right (nat_div_le_real SN 23 (by decide)) hSN_nn
    rw [div_right_comm, div_self hSN_ne] at h1; simpa using h1
  have hacc0_ge : (1 : ℝ) / 23 - 1 / (SN : ℝ) ≤ ((SN / 23 : Nat) : ℝ) / (SN : ℝ) := by
    have h1 := div_le_div_of_nonneg_right (real_div_sub_one_le_nat_div SN 23 (by decide)) hSN_nn
    rw [sub_div, div_right_comm, div_self hSN_ne] at h1; simpa using h1
  have hulo' : u2R - 2 / (SN : ℝ) ≤ (u2N : ℝ) / (SN : ℝ) := by rw [SN_cast_real]; exact hulo
  have huhi' : (u2N : ℝ) / (SN : ℝ) ≤ u2R := by rw [SN_cast_real]; exact huhi
  have hsb := hornerAtanhNat_bounds SN SN_pos 11 u2N u2R (SN / 23) (1 / 23) 1
    hu0 hu25 hulo' huhi' (by norm_num) (by norm_num) (by norm_num) hacc0_ge hacc0_le
  rw [SN_cast_real] at hsb
  have h67 : (1 + 6 * (11 : Nat) : ℝ) / SR = 67 / SR := by norm_num
  rw [h67] at hsb
  exact hsb

/-- 给定归约后 `(num, den)` 与 `k` 计算对数区间（纯 `Nat` 标量 Horner） -/
def logFromShift (num den k : Int) : Option IV :=
  if 2 * den ≤ 3 * num ∧ 3 * num ≤ 4 * den ∧ 0 < den then
    let diff : Int := num - den
    let sumN : Nat := (num + den).toNat
    let uN : Nat := (diff.natAbs * SN) / sumN
    let u2N : Nat := (uN * uN) / SN
    let sN : Nat := hornerAtanh11 u2N
    let p : Int := Int.ofNat ((2 * uN * sN) / SN)
    let lm : IV := if 0 ≤ diff then ⟨p - 1, p + 33⟩ else ⟨-p - 33, -p + 1⟩
    if 0 ≤ k then some ⟨lm.lo + k * LN2.lo, lm.hi + k * LN2.hi⟩
    else some ⟨lm.lo + k * LN2.hi, lm.hi + k * LN2.lo⟩
  else
    none

private lemma logFromShift_ok {x num den k : Int} (hx : 0 < x)
    (hm_eq : (num : ℝ) / (den : ℝ) = ((x : ℝ) / SR) / ((2 : ℝ) ^ k)) :
    OIVOk (logFromShift num den k) (Real.log ((x : ℝ) / SR)) := by
  unfold logFromShift
  by_cases hguard : 2 * den ≤ 3 * num ∧ 3 * num ≤ 4 * den ∧ 0 < den
  · simp only [hguard, and_self, ↓reduceIte]
    rcases hguard with ⟨hlo_m, hhi_m, hden_pos⟩
    have hnum_pos : (0 : Int) < num := by omega
    have huDen_pos : (0 : Int) < num + den := by omega
    have hSNpos : 0 < SN := SN_pos
    have hsumN_pos : 0 < (num + den).toNat := by omega
    have hsumN_eq : ((num + den).toNat : ℝ) = (num : ℝ) + (den : ℝ) := by
      have h : ((num + den).toNat : Int) = num + den := Int.toNat_of_nonneg (by omega)
      have hR : ((num + den).toNat : ℝ) = ((num + den : Int) : ℝ) := by exact_mod_cast h
      push_cast at hR; exact hR
    have hnumR : (0 : ℝ) < (num : ℝ) := by exact_mod_cast hnum_pos
    have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
    set uR : ℝ := ((num : ℝ) - (den : ℝ)) / ((num : ℝ) + (den : ℝ))
    have huA_eq : ((num - den).natAbs : ℝ) / ((num + den).toNat : ℝ) = |uR| := by
      rw [hsumN_eq, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (num : ℝ) + (den : ℝ))]
      congr 1
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_sub]
    have huR_abs : |uR| ≤ 1 / 5 := by
      rw [abs_le]
      have hloR : 2 * (den : ℝ) ≤ 3 * (num : ℝ) := by exact_mod_cast hlo_m
      have hhiR : 3 * (num : ℝ) ≤ 4 * (den : ℝ) := by exact_mod_cast hhi_m
      constructor
      · rw [le_div_iff₀ (by linarith : (0 : ℝ) < (num : ℝ) + (den : ℝ))]; linarith
      · rw [div_le_iff₀ (by linarith : (0 : ℝ) < (num : ℝ) + (den : ℝ))]; linarith
    have hu_ratio : (1 + uR) / (1 - uR) = (num : ℝ) / (den : ℝ) := by
      have hsum_ne : (num : ℝ) + (den : ℝ) ≠ 0 := by linarith
      have h1mu : 1 - uR = 2 * (den : ℝ) / ((num : ℝ) + (den : ℝ)) := by
        simp only [uR]; field_simp [hsum_ne]; ring
      have h1pu' : 1 + uR = 2 * (num : ℝ) / ((num : ℝ) + (den : ℝ)) := by
        simp only [uR]; field_simp [hsum_ne]; ring
      rw [h1pu', h1mu]; field_simp [hsum_ne, ne_of_gt hdenR]
    set uN : Nat := ((num - den).natAbs * SN) / (num + den).toNat
    set u2N : Nat := (uN * uN) / SN
    set sN : Nat := hornerAtanh11 u2N
    set p : Int := Int.ofNat ((2 * uN * sN) / SN)
    have huN_le : (uN : ℝ) / SR ≤ |uR| := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_real ((num - den).natAbs * SN) (num + den).toNat hsumN_pos) (le_of_lt SR_pos)
      rw [Nat.cast_mul, SN_cast_real, mul_div_right_comm, mul_div_cancel_right₀ _ SR_ne_zero, huA_eq] at h1
      exact h1
    have huN_ge : |uR| - 1 / SR ≤ (uN : ℝ) / SR := by
      have h1 := div_le_div_of_nonneg_right (real_div_sub_one_le_nat_div ((num - den).natAbs * SN) (num + den).toNat hsumN_pos) (le_of_lt SR_pos)
      rw [sub_div, Nat.cast_mul, SN_cast_real, mul_div_right_comm, mul_div_cancel_right₀ _ SR_ne_zero, huA_eq] at h1
      exact h1
    have huN_nn : (0 : ℝ) ≤ (uN : ℝ) / SR := div_nonneg (Nat.cast_nonneg uN) (le_of_lt SR_pos)
    have hu2R_eq : uR * uR = |uR| * |uR| := by rw [← sq, ← sq, sq_abs]
    have hu2R_le : uR * uR ≤ 1 / 25 := by
      rw [hu2R_eq]
      have h := mul_le_mul huR_abs huR_abs (abs_nonneg uR) (by norm_num)
      linarith
    have hu2N_le : (u2N : ℝ) / SR ≤ uR * uR := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_real (uN * uN) SN hSNpos) (le_of_lt SR_pos)
      rw [Nat.cast_mul, SN_cast_real] at h1
      have hrew : (uN : ℝ) * (uN : ℝ) / SR / SR = ((uN : ℝ) / SR) * ((uN : ℝ) / SR) := by ring
      have hsq := mul_le_mul huN_le huN_le huN_nn (abs_nonneg uR)
      rw [hu2R_eq]; linarith
    have hu2N_ge : uR * uR - 2 / SR ≤ (u2N : ℝ) / SR := by
      have h1 := div_le_div_of_nonneg_right (real_div_sub_one_le_nat_div (uN * uN) SN hSNpos) (le_of_lt SR_pos)
      rw [sub_div, Nat.cast_mul, SN_cast_real] at h1
      have hrew : (uN : ℝ) * (uN : ℝ) / SR / SR = ((uN : ℝ) / SR) * ((uN : ℝ) / SR) := by ring
      have hdiff : |uR| * |uR| - ((uN : ℝ) / SR) * ((uN : ℝ) / SR) =
          (|uR| - (uN : ℝ) / SR) * (|uR| + (uN : ℝ) / SR) := by ring
      have hdiff_le : (|uR| - (uN : ℝ) / SR) * (|uR| + (uN : ℝ) / SR) ≤ (1 / SR) * (2 / 5) :=
        mul_le_mul (by linarith) (by linarith) (add_nonneg (abs_nonneg uR) huN_nn) (one_div_nonneg.mpr (le_of_lt SR_pos))
      rw [hu2R_eq]
      have h25 : (1 / SR) * (2 / 5 : ℝ) ≤ 1 / SR := by
        have hpos := one_div_pos.mpr SR_pos; linarith
      have h2eq : (1 : ℝ) / SR + 1 / SR = 2 / SR := by ring
      linarith
    have hsb := hornerAtanh11_bounds (mul_self_nonneg uR) hu2R_le hu2N_ge hu2N_le
    set sR : ℝ := hornerAtanhR 11 (uR * uR) (1 / 23)
    have hsN_nn : (0 : ℝ) ≤ (sN : ℝ) / SR := div_nonneg (Nat.cast_nonneg sN) (le_of_lt SR_pos)
    have hp_cast : (p : ℝ) = (((2 * uN * sN) / SN : Nat) : ℝ) := by
      simp only [p, Int.ofNat_eq_natCast, Int.cast_natCast]
    have hp_le : (p : ℝ) / SR ≤ 2 * |uR| * sR := by
      have h1 := div_le_div_of_nonneg_right (nat_div_le_real (2 * uN * sN) SN hSNpos) (le_of_lt SR_pos)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, SN_cast_real] at h1
      have hrew : 2 * (uN : ℝ) * (sN : ℝ) / SR / SR = 2 * ((uN : ℝ) / SR) * ((sN : ℝ) / SR) := by ring
      have hprod : ((uN : ℝ) / SR) * ((sN : ℝ) / SR) ≤ |uR| * sR :=
        mul_le_mul huN_le hsb.2.1 hsN_nn (abs_nonneg uR)
      rw [hp_cast]; linarith
    have hp_ge : 2 * |uR| * sR - 32 / SR ≤ (p : ℝ) / SR := by
      have h1 := div_le_div_of_nonneg_right (real_div_sub_one_le_nat_div (2 * uN * sN) SN hSNpos) (le_of_lt SR_pos)
      rw [sub_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, SN_cast_real] at h1
      have hrew : 2 * (uN : ℝ) * (sN : ℝ) / SR / SR = 2 * ((uN : ℝ) / SR) * ((sN : ℝ) / SR) := by ring
      have hsplit : 2 * |uR| * sR - 2 * ((uN : ℝ) / SR) * ((sN : ℝ) / SR) =
          2 * (|uR| - (uN : ℝ) / SR) * sR + 2 * ((uN : ℝ) / SR) * (sR - (sN : ℝ) / SR) := by ring
      have ht1 : 2 * (|uR| - (uN : ℝ) / SR) * sR ≤ 2 * (1 / SR) * 2 :=
        mul_le_mul (by linarith) hsb.2.2.2 hsb.2.2.1 (by have := one_div_nonneg.mpr (le_of_lt SR_pos); linarith)
      have hsb_lo : sR - (sN : ℝ) / SR ≤ 67 / SR := by linarith [hsb.1]
      have hsb_nn : 0 ≤ sR - (sN : ℝ) / SR := by linarith [hsb.2.1]
      have ht2 : 2 * ((uN : ℝ) / SR) * (sR - (sN : ℝ) / SR) ≤ 2 * (1 / 5) * (67 / SR) :=
        mul_le_mul (by linarith) hsb_lo hsb_nn (by norm_num)
      have h31 : 2 * (1 / SR) * 2 + 2 * (1 / 5 : ℝ) * (67 / SR) ≤ 31 / SR := by
        have hpos : 0 < 1 / SR := one_div_pos.mpr SR_pos
        have hlhs : 2 * (1 / SR) * 2 + 2 * (1 / 5 : ℝ) * (67 / SR) = (154 / 5) * (1 / SR) := by ring
        have hrhs : (31 : ℝ) / SR = 31 * (1 / SR) := by ring
        linarith
      have h32 : (31 : ℝ) / SR + 1 / SR = 32 / SR := by ring
      rw [hp_cast]; linarith
    have hrem := log_atanh_remainder 12 (r := (1 : ℝ) / 5) (u := uR) (by norm_num) (by norm_num) huR_abs
    rw [hu_ratio, ← hornerAtanhR_11_eq_sum] at hrem
    have hrem_le : (2 / (1 - ((1 : ℝ) / 5) ^ 2)) * |uR| ^ (2 * 12 + 1) / (2 * 12 + 1 : ℝ) ≤ 1 / SR := by
      have hpow : |uR| ^ 25 ≤ ((1 : ℝ) / 5) ^ 25 := pow_le_pow_left₀ (abs_nonneg uR) huR_abs 25
      have hconst : (2 / (1 - ((1 : ℝ) / 5) ^ 2)) * ((1 : ℝ) / 5) ^ 25 / (2 * 12 + 1 : ℝ) ≤ 1 / SR := by
        unfold SR S; norm_num
      have hcoeff : 0 ≤ (2 / (1 - ((1 : ℝ) / 5) ^ 2)) := by norm_num
      have h25 : (0 : ℝ) < (2 * 12 + 1 : ℝ) := by norm_num
      exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hcoeff) (le_of_lt h25)) hconst
    have ⟨hl_rem, hu_rem⟩ := abs_le.mp (le_trans hrem hrem_le)
    change -(1 / SR) ≤ Real.log ((num : ℝ) / (den : ℝ)) - 2 * uR * sR at hl_rem
    change Real.log ((num : ℝ) / (den : ℝ)) - 2 * uR * sR ≤ 1 / SR at hu_rem
    have h33 : (32 : ℝ) / SR + 1 / SR = 33 / SR := by ring
    set lm : IV := if 0 ≤ num - den then ⟨p - 1, p + 33⟩ else ⟨-p - 33, -p + 1⟩
    have hlm_iv : lm.contains (Real.log ((num : ℝ) / (den : ℝ))) := by
      simp only [lm]
      split_ifs with hdiff
      · have hden_le : (den : ℝ) ≤ (num : ℝ) := Int.cast_le.mpr (by omega)
        have huR_nn : 0 ≤ uR := div_nonneg (by linarith) (by linarith)
        have habs_eq : |uR| = uR := abs_of_nonneg huR_nn
        rw [habs_eq] at hp_le hp_ge
        unfold IV.contains; dsimp only; push_cast; rw [sub_div, add_div]
        exact ⟨by linarith, by linarith⟩
      · have hnum_le : (num : ℝ) ≤ (den : ℝ) := Int.cast_le.mpr (by omega)
        have huR_neg : uR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        have habs_eq : |uR| = -uR := abs_of_nonpos huR_neg
        rw [habs_eq] at hp_le hp_ge
        unfold IV.contains; dsimp only; push_cast; rw [sub_div, add_div, neg_div]
        exact ⟨by linarith, by linarith⟩
    have hlog_split : Real.log ((x : ℝ) / SR) = Real.log ((num : ℝ) / (den : ℝ)) + (k : ℝ) * Real.log 2 := by
      have hxposR : 0 < (x : ℝ) / SR := div_pos (by exact_mod_cast hx) SR_pos
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
      rw [hm_eq, Real.log_div (ne_of_gt hxposR) (ne_of_gt h2k_pos), Real.log_zpow]; ring
    have hLN2 := LN2_contains
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      apply OIVOk_some
      have hkR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      unfold IV.contains at hlm_iv ⊢; dsimp only; rw [hlog_split]
      push_cast; rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
      have hkl1 := mul_le_mul_of_nonneg_left hLN2.1 hkR
      have hkl2 := mul_le_mul_of_nonneg_left hLN2.2 hkR
      exact ⟨by linarith [hlm_iv.1], by linarith [hlm_iv.2]⟩
    · simp only [hk, ↓reduceIte]
      push Not at hk
      apply OIVOk_some
      have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hk
      unfold IV.contains at hlm_iv ⊢; dsimp only; rw [hlog_split]
      push_cast; rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
      have hkl1 := mul_le_mul_of_nonpos_left hLN2.2 hkR
      have hkl2 := mul_le_mul_of_nonpos_left hLN2.1 hkR
      exact ⟨by linarith [hlm_iv.1], by linarith [hlm_iv.2]⟩
  · simp only [hguard, ↓reduceIte]
    exact OIVOk_none _

/-- 单点对数区间 `log(x / S)`（要求 `x > 0`）：无良基递归 `fastLog2` + 12 项纯 `Nat` `atanh` -/
def logPt (x : Int) : Option IV :=
  if x ≤ 0 then none
  else
    let k0 : Int := Int.ofNat (fastLog2 x.toNat) - Int.ofNat BITS
    let k := findLogShiftLoop 6 x k0
    if 0 ≤ k then
      logFromShift x (S * ((2 : Int) ^ k.toNat)) k
    else
      logFromShift (x * ((2 : Int) ^ (-k).toNat)) S k

lemma logPt_ok (x : Int) : OIVOk (logPt x) (Real.log ((x : ℝ) / SR)) := by
  unfold logPt
  by_cases hx : x ≤ 0
  · simp only [hx, ↓reduceIte]; exact OIVOk_none _
  · simp only [hx, ↓reduceIte]
    have hxpos : 0 < x := by omega
    set k0 : Int := Int.ofNat (fastLog2 x.toNat) - Int.ofNat BITS
    set k : Int := findLogShiftLoop 6 x k0
    by_cases hk : 0 ≤ k
    · simp only [hk, ↓reduceIte]
      apply logFromShift_ok hxpos
      set n := k.toNat
      have hkn : (n : Int) = k := Int.toNat_of_nonneg hk
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ n := by rw [← hkn, zpow_natCast]
      push_cast; rw [h2k, div_div]; rfl
    · simp only [hk, ↓reduceIte]
      apply logFromShift_ok hxpos
      set n := (-k).toNat
      have hkn : (n : Int) = -k := Int.toNat_of_nonneg (by omega)
      have h2k : (2 : ℝ) ^ k = ((2 : ℝ) ^ n)⁻¹ := by
        rw [show k = -(n : Int) by omega, zpow_neg, zpow_natCast]
      push_cast; rw [h2k, div_inv_eq_mul, mul_div_right_comm]; rfl

/-- 区间对数（利用单调性 + 窄区间一阶凹性上界 `log(b) ≤ log(a) + (b - a)/a` 减半 `logPt` 调用） -/
def ivLog (a : IV) : Option IV :=
  if 0 < a.lo ∧ a.lo ≤ a.hi then
    if a.lo = a.hi then
      logPt a.lo
    else if (a.hi - a.lo) * 10000 ≤ a.lo then
      match logPt a.lo with
      | some loI => some ⟨loI.lo, loI.hi + clDiv ((a.hi - a.lo) * S) a.lo⟩
      | none => none
    else
      match logPt a.lo, logPt a.hi with
      | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
      | _, _ => none
  else
    none

lemma ivLog_ok {a : IV} {x : ℝ} (hx : a.contains x) :
    OIVOk (ivLog a) (Real.log x) := by
  unfold ivLog
  split_ifs with h heq hnarrow
  · have hxeq : x = (a.hi : ℝ) / SR := le_antisymm hx.2 (by rw [← heq]; exact hx.1)
    rw [heq, hxeq]; exact logPt_ok a.hi
  · rcases h with ⟨hpos, _⟩
    have halo : 0 < (a.lo : ℝ) / SR := div_pos (by exact_mod_cast hpos) SR_pos
    have hxpos : 0 < x := lt_of_lt_of_le halo hx.1
    have hahi : 0 < (a.hi : ℝ) / SR := lt_of_lt_of_le hxpos hx.2
    cases hlo : logPt a.lo with
    | none => exact OIVOk_none _
    | some loI =>
      apply OIVOk_some
      have h1 := logPt_ok a.lo loI hlo
      have hlog_diff : Real.log ((a.hi : ℝ) / SR) - Real.log ((a.lo : ℝ) / SR) ≤
          ((a.hi : ℝ) - (a.lo : ℝ)) / (a.lo : ℝ) := by
        rw [← Real.log_div (ne_of_gt hahi) (ne_of_gt halo)]
        have hstep := Real.log_le_sub_one_of_pos (div_pos hahi halo)
        have hrew : (a.hi : ℝ) / SR / ((a.lo : ℝ) / SR) - 1 = ((a.hi : ℝ) - (a.lo : ℝ)) / (a.lo : ℝ) := by
          have haloR : (a.lo : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
          field_simp [SR_ne_zero, haloR]
        linarith
      have hcl := div_le_clDiv_S (p := a.hi - a.lo) (q := a.lo) hpos
      rw [Int.cast_sub] at hcl
      have hmono2 : Real.log x ≤ Real.log ((a.hi : ℝ) / SR) := Real.log_le_log hxpos hx.2
      unfold IV.contains; dsimp only; push_cast; rw [add_div]
      exact ⟨le_trans h1.1 (Real.log_le_log halo hx.1), by linarith [h1.2]⟩
  · rcases h with ⟨hpos, _⟩
    have halo : 0 < (a.lo : ℝ) / SR := div_pos (by exact_mod_cast hpos) SR_pos
    have hxpos : 0 < x := lt_of_lt_of_le halo hx.1
    cases hlo : logPt a.lo with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : logPt a.hi with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := logPt_ok a.lo loI hlo
        have h2 := logPt_ok a.hi hiI hhi
        exact ⟨le_trans h1.1 (Real.log_le_log halo hx.1),
               le_trans (Real.log_le_log hxpos hx.2) h2.2⟩
  · exact OIVOk_none _

/-! ## 3. Costa–Sadhu 特殊函数与导数/Hessian 严格区间包络 -/

/-- 调优参数常量区间（宽度均为 1 ULP） -/
def TAU0 : IV := ivRat 1985281 4000000
def ALPHA0 : IV := ivRat 8102221 10000000
def BETA0 : IV := ivRat 1897779 10000000
def INV_2M0 : IV := ivRat 2000000 2468459

lemma TAU0_contains : TAU0.contains tau0 := by
  rw [tau0_eq]; simpa [TAU0] using ivRat_contains (num := 1985281) (den := 4000000) (by decide)

lemma ALPHA0_contains : ALPHA0.contains alpha0 := by
  simpa [ALPHA0, alpha0] using ivRat_contains (num := 8102221) (den := 10000000) (by decide)

lemma BETA0_contains : BETA0.contains beta0 := by
  simpa [BETA0, beta0] using ivRat_contains (num := 1897779) (den := 10000000) (by decide)

lemma INV_2M0_contains : INV_2M0.contains (1 / (2 * m0)) := by
  have h : (1 : ℝ) / (2 * m0) = (2000000 : ℝ) / 2468459 := by unfold m0; norm_num
  rw [h]
  simpa [INV_2M0] using ivRat_contains (num := 2000000) (den := 2468459) (by decide)

/-- `gTuned` 的导数公式 -/
lemma hasDerivAt_gTuned_formula (x : ℝ) :
    HasDerivAt gTuned (2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x))) x := by
  have hfun : gTuned = fun t => t ^ 2 * (1 + tau0 * ((1 - t) * (1 - t))) := by
    ext t; simp only [gTuned, rTuned]; ring
  rw [hfun]
  have hd1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
  have hd3 : HasDerivAt (fun t : ℝ => (1 - t) * (1 - t)) ((-1) * (1 - x) + (1 - x) * (-1)) x :=
    hd2.mul hd2
  have hd4 : HasDerivAt (fun t : ℝ => 1 + tau0 * ((1 - t) * (1 - t)))
      (tau0 * ((-1) * (1 - x) + (1 - x) * (-1))) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (hd3.const_mul tau0)
  convert hd1.mul hd4 using 1; ring

/-- `gTuned` 在 `[0, 1]` 上严格递增 -/
lemma gTuned_strictMonoOn_Icc : StrictMonoOn gTuned (Set.Icc (0 : ℝ) 1) := by
  have hcont : ContinuousOn gTuned (Set.Icc 0 1) := by
    have : Continuous gTuned := by unfold gTuned rTuned; fun_prop
    exact this.continuousOn
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_gTuned_formula x).deriv]
  have htau0 : 0 < tau0 := tau0_pos
  have htau1 : tau0 < 1 := tau0_lt_one
  have hquad : -(1 : ℝ) / 8 ≤ (1 - x) * (1 - 2 * x) := by nlinarith [sq_nonneg (4 * x - 3)]
  have hfac : 0 < 1 + tau0 * (1 - x) * (1 - 2 * x) := by nlinarith
  exact mul_pos (by linarith [hx.1]) hfac

/-- 单点 `gTuned(x / S)` 区间 -/
def gPt (x : Int) : IV :=
  let xv := ivPt x
  let omx := ivPt (S - x)
  let wf := ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul omx omx))
  ivMul (ivMul xv xv) wf

lemma gPt_contains (x : Int) : (gPt x).contains (gTuned ((x : ℝ) / SR)) := by
  have hx := ivPt_contains x
  have homx : (ivPt (S - x)).contains (1 - (x : ℝ) / SR) := by
    unfold ivPt IV.contains; push_cast
    rw [sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨le_rfl, le_rfl⟩
  have h1 : (IV.mk S S).contains (1 : ℝ) := by
    unfold IV.contains; dsimp only
    rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hwf := ivAdd_contains h1 (ivMul_contains TAU0_contains (ivMul_contains homx homx))
  have hres := ivMul_contains (ivMul_contains hx hx) hwf
  have heq : (x : ℝ) / SR * ((x : ℝ) / SR) * (1 + tau0 * ((1 - (x : ℝ) / SR) * (1 - (x : ℝ) / SR))) =
      gTuned ((x : ℝ) / SR) := by
    simp only [gTuned, rTuned]; ring
  rwa [heq] at hres

/-- 区间 `gTuned`（利用 `[0, 1]` 上严格单调性） -/
def ivGTuned (xI : IV) : Option IV :=
  if 0 ≤ xI.lo ∧ xI.lo ≤ xI.hi ∧ xI.hi ≤ S then
    some ⟨(gPt xI.lo).lo, (gPt xI.hi).hi⟩
  else
    none

lemma ivGTuned_ok {xI : IV} {x : ℝ} (hx : xI.contains x) :
    OIVOk (ivGTuned xI) (gTuned x) := by
  unfold ivGTuned
  split_ifs with h
  · rcases h with ⟨h0, _, h1⟩
    apply OIVOk_some
    have hlo0 : 0 ≤ (xI.lo : ℝ) / SR := div_nonneg (by exact_mod_cast h0) (le_of_lt SR_pos)
    have hhi1 : (xI.hi : ℝ) / SR ≤ 1 := by
      rw [div_le_one SR_pos]; unfold SR; exact_mod_cast h1
    have hlo_mem : (xI.lo : ℝ) / SR ∈ Set.Icc (0 : ℝ) 1 := ⟨hlo0, le_trans (le_trans hx.1 hx.2) hhi1⟩
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hlo0 hx.1, le_trans hx.2 hhi1⟩
    have hhi_mem : (xI.hi : ℝ) / SR ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hlo0 (le_trans hx.1 hx.2), hhi1⟩
    have hgl := gPt_contains xI.lo
    have hgh := gPt_contains xI.hi
    exact ⟨le_trans hgl.1 (gTuned_strictMonoOn_Icc.monotoneOn hlo_mem hx_mem hx.1),
           le_trans (gTuned_strictMonoOn_Icc.monotoneOn hx_mem hhi_mem hx.2) hgh.2⟩
  · exact OIVOk_none _

/-- 单点 `G_fun(u / S)` 区间包络（对 `u ≥ 12` 使用初等渐近界，否则由 `e^u = 1/e^{-u}` 省去第二次 `expPt`） -/
def GPt (u : Int) : Option IV :=
  if u ≤ 0 then none
  else if 12 * S ≤ u then
    match expPt (-u) with
    | some xI => some ⟨u + S - xI.hi, u + S⟩
    | none => none
  else
    match expPt (-u) with
    | some emu =>
      match ivDivPos ⟨S, S⟩ emu, ivLog ⟨S - emu.hi, S - emu.lo⟩ with
      | some eu, some lom =>
        some (ivAdd (ivPt u) (ivMul ⟨eu.lo - S, eu.hi - S⟩ (ivNeg lom)))
      | _, _ => none
    | none => none

lemma GPt_ok (u : Int) : OIVOk (GPt u) (G_fun ((u : ℝ) / SR)) := by
  unfold GPt
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    have hupos : (0 : ℝ) < (u : ℝ) / SR := div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    by_cases hbig : 12 * S ≤ u
    · simp only [hbig, ↓reduceIte]
      cases hx : expPt (-u) with
      | none => exact OIVOk_none _
      | some xI =>
        apply OIVOk_some
        have hxI : xI.contains (Real.exp (-((u : ℝ) / SR))) := by
          have := expPt_ok (-u) xI hx
          simpa [neg_div] using this
        have hGlt := G_fun_lt_add_one hupos
        have hGge : (u : ℝ) / SR + 1 - Real.exp (-((u : ℝ) / SR)) ≤ G_fun ((u : ℝ) / SR) := by
          rw [G_fun_formula]
          set x := Real.exp (-((u : ℝ) / SR))
          have hx1 : 0 < 1 - x := by linarith [Real.exp_lt_one_iff.mpr (show -((u : ℝ) / SR) < 0 by linarith)]
          have hlog : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos hx1]
          have heu1 : 0 ≤ Real.exp ((u : ℝ) / SR) - 1 := by linarith [Real.one_lt_exp_iff.mpr hupos]
          have hmul : Real.exp ((u : ℝ) / SR) * x = 1 := by
            simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          nlinarith
        unfold IV.contains; dsimp only; push_cast
        rw [sub_div, add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨by linarith [hxI.2], by linarith⟩
    · simp only [hbig, ↓reduceIte]
      cases hemu : expPt (-u) with
      | none => exact OIVOk_none _
      | some emu =>
        dsimp only
        have hemuI : emu.contains (Real.exp (-((u : ℝ) / SR))) := by
          simpa [neg_div] using expPt_ok (-u) emu hemu
        have h1 : (IV.mk S S).contains (1 : ℝ) := by
          unfold IV.contains; dsimp only
          rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨le_rfl, le_rfl⟩
        have hom : (IV.mk (S - emu.hi) (S - emu.lo)).contains (1 - Real.exp (-((u : ℝ) / SR))) := by
          unfold IV.contains; dsimp only; push_cast
          rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨by linarith [hemuI.2], by linarith [hemuI.1]⟩
        cases heu : ivDivPos ⟨S, S⟩ emu with
        | none => exact OIVOk_none _
        | some eu =>
          cases hlom : ivLog ⟨S - emu.hi, S - emu.lo⟩ with
          | none => exact OIVOk_none _
          | some lom =>
            apply OIVOk_some
            have heuI : eu.contains (Real.exp ((u : ℝ) / SR)) := by
              have h := ivDivPos_ok h1 hemuI eu heu
              have hinv : 1 / Real.exp (-((u : ℝ) / SR)) = Real.exp ((u : ℝ) / SR) := by
                rw [Real.exp_neg, one_div, inv_inv]
              rwa [hinv] at h
            have hlomI := ivLog_ok hom lom hlom
            have heum1 : (IV.mk (eu.lo - S) (eu.hi - S)).contains (Real.exp ((u : ℝ) / SR) - 1) := by
              unfold IV.contains; dsimp only; push_cast
              rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
              exact ⟨by linarith [heuI.1], by linarith [heuI.2]⟩
            have hres := ivAdd_contains (ivPt_contains u) (ivMul_contains heum1 (ivNeg_contains hlomI))
            have hform : (u : ℝ) / SR + (Real.exp ((u : ℝ) / SR) - 1) * (-Real.log (1 - Real.exp (-((u : ℝ) / SR)))) =
                G_fun ((u : ℝ) / SR) := by rw [G_fun_formula]; ring
            rwa [hform] at hres

/-- 区间 `G_fun`（利用 `G_fun_strictMonoOn`，单点短路） -/
def ivG (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    if uI.lo = uI.hi then GPt uI.lo
    else
      match GPt uI.lo, GPt uI.hi with
      | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
      | _, _ => none
  else
    none

lemma ivG_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivG uI) (G_fun u) := by
  unfold ivG
  split_ifs with h heq
  · have hueq : u = (uI.hi : ℝ) / SR := le_antisymm hu.2 (by rw [← heq]; exact hu.1)
    rw [heq, hueq]; exact GPt_ok uI.hi
  · rcases h with ⟨hpos, _⟩
    have hlo0 : 0 ≤ (uI.lo : ℝ) / SR := le_of_lt (div_pos (by exact_mod_cast hpos) SR_pos)
    cases hlo : GPt uI.lo with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : GPt uI.hi with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := GPt_ok uI.lo loI hlo
        have h2 := GPt_ok uI.hi hiI hhi
        exact ⟨le_trans h1.1 (G_fun_strictMonoOn.monotoneOn hlo0 (le_trans hlo0 hu.1) hu.1),
               le_trans (G_fun_strictMonoOn.monotoneOn (le_trans hlo0 hu.1) (le_trans hlo0 (le_trans hu.1 hu.2)) hu.2) h2.2⟩
  · exact OIVOk_none _

/-- 单点 `G_fun_deriv(u / S)` 区间包络（由 `e^u = 1/e^{-u}` 省去第二次 `expPt`） -/
def GpPt (u : Int) : Option IV :=
  if u ≤ 0 then none
  else if 12 * S ≤ u then
    match expPt (-u) with
    | some xI =>
      let omLo := S - xI.hi
      if 0 < omLo then some ⟨S, clDiv (S * S) omLo⟩ else none
    | none => none
  else
    match expPt (-u) with
    | some emu =>
      match ivDivPos ⟨S, S⟩ emu, ivLog ⟨S - emu.hi, S - emu.lo⟩ with
      | some eu, some lom => some (ivMul eu (ivNeg lom))
      | _, _ => none
    | none => none

lemma GpPt_ok (u : Int) : OIVOk (GpPt u) (G_fun_deriv ((u : ℝ) / SR)) := by
  unfold GpPt
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    have hupos : (0 : ℝ) < (u : ℝ) / SR := div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    by_cases hbig : 12 * S ≤ u
    · simp only [hbig, ↓reduceIte]
      cases hx : expPt (-u) with
      | none => exact OIVOk_none _
      | some xI =>
        dsimp only
        by_cases hom : 0 < S - xI.hi
        · simp only [hom, ↓reduceIte]
          apply OIVOk_some
          have hxI : xI.contains (Real.exp (-((u : ℝ) / SR))) := by
            simpa [neg_div] using expPt_ok (-u) xI hx
          have hgt1 := G_fun_deriv_gt_one hupos
          have hle_inv : G_fun_deriv ((u : ℝ) / SR) ≤ 1 / (1 - Real.exp (-((u : ℝ) / SR))) := by
            set x := Real.exp (-((u : ℝ) / SR))
            have hx0 : 0 < x := Real.exp_pos _
            have h1x : 0 < 1 - x := by linarith [Real.exp_lt_one_iff.mpr (show -((u : ℝ) / SR) < 0 by linarith)]
            have hlog : -Real.log (1 - x) ≤ x / (1 - x) := by
              have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - x))
              rw [one_div, Real.log_inv] at h1
              have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [ne_of_gt h1x]; ring
              linarith
            have hmul : Real.exp ((u : ℝ) / SR) * x = 1 := by
              simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
            have hstep : Real.exp ((u : ℝ) / SR) * (-Real.log (1 - x)) ≤
                Real.exp ((u : ℝ) / SR) * (x / (1 - x)) :=
              mul_le_mul_of_nonneg_left hlog (le_of_lt (Real.exp_pos _))
            have hrhs : Real.exp ((u : ℝ) / SR) * (x / (1 - x)) = 1 / (1 - x) := by
              field_simp [ne_of_gt h1x]; exact hmul
            simp only [G_fun_deriv]; linarith
          have homR : (0 : ℝ) < (S - xI.hi : ℝ) / SR := div_pos (by exact_mod_cast hom) SR_pos
          have hom_le : (S - xI.hi : ℝ) / SR ≤ 1 - Real.exp (-((u : ℝ) / SR)) := by
            rw [sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            linarith [hxI.2]
          have hinv_le : 1 / (1 - Real.exp (-((u : ℝ) / SR))) ≤ (S : ℝ) / (S - xI.hi : ℝ) := by
            have h1 := one_div_le_one_div_of_le homR hom_le
            have h2 : 1 / ((S - xI.hi : ℝ) / SR) = (S : ℝ) / (S - xI.hi : ℝ) := by
              unfold SR; field_simp [ne_of_gt homR, SR_ne_zero]
            linarith
          have hcl := div_le_clDiv_S (p := S) (q := S - xI.hi) hom
          rw [Int.cast_sub] at hcl
          unfold IV.contains; dsimp only
          rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨le_of_lt hgt1, le_trans hle_inv (le_trans hinv_le hcl)⟩
        · simp only [hom, ↓reduceIte]; exact OIVOk_none _
    · simp only [hbig, ↓reduceIte]
      cases hemu : expPt (-u) with
      | none => exact OIVOk_none _
      | some emu =>
        dsimp only
        have hemuI : emu.contains (Real.exp (-((u : ℝ) / SR))) := by
          simpa [neg_div] using expPt_ok (-u) emu hemu
        have h1 : (IV.mk S S).contains (1 : ℝ) := by
          unfold IV.contains; dsimp only
          rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨le_rfl, le_rfl⟩
        have hom : (IV.mk (S - emu.hi) (S - emu.lo)).contains (1 - Real.exp (-((u : ℝ) / SR))) := by
          unfold IV.contains; dsimp only; push_cast
          rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
          exact ⟨by linarith [hemuI.2], by linarith [hemuI.1]⟩
        cases heu : ivDivPos ⟨S, S⟩ emu with
        | none => exact OIVOk_none _
        | some eu =>
          cases hlom : ivLog ⟨S - emu.hi, S - emu.lo⟩ with
          | none => exact OIVOk_none _
          | some lom =>
            apply OIVOk_some
            have heuI : eu.contains (Real.exp ((u : ℝ) / SR)) := by
              have h := ivDivPos_ok h1 hemuI eu heu
              have hinv : 1 / Real.exp (-((u : ℝ) / SR)) = Real.exp ((u : ℝ) / SR) := by
                rw [Real.exp_neg, one_div, inv_inv]
              rwa [hinv] at h
            have hlomI := ivLog_ok hom lom hlom
            have hres := ivMul_contains heuI (ivNeg_contains hlomI)
            have heq : Real.exp ((u : ℝ) / SR) * (-Real.log (1 - Real.exp (-((u : ℝ) / SR)))) =
                G_fun_deriv ((u : ℝ) / SR) := by simp [G_fun_deriv]
            rwa [heq] at hres

/-- 区间 `G_fun_deriv`（利用 `G_fun_deriv_strictAntiOn` 严格递减，单点短路） -/
def ivGp (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    if uI.lo = uI.hi then GpPt uI.lo
    else
      match GpPt uI.hi, GpPt uI.lo with
      | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
      | _, _ => none
  else
    none

lemma ivGp_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivGp uI) (G_fun_deriv u) := by
  unfold ivGp
  split_ifs with h heq
  · have hueq : u = (uI.hi : ℝ) / SR := le_antisymm hu.2 (by rw [← heq]; exact hu.1)
    rw [heq, hueq]; exact GpPt_ok uI.hi
  · rcases h with ⟨hpos, _⟩
    have hlo0 : 0 < (uI.lo : ℝ) / SR := div_pos (by exact_mod_cast hpos) SR_pos
    have hu0 : 0 < u := lt_of_lt_of_le hlo0 hu.1
    have hhi0 : 0 < (uI.hi : ℝ) / SR := lt_of_lt_of_le hu0 hu.2
    cases hlo : GpPt uI.hi with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : GpPt uI.lo with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := GpPt_ok uI.hi loI hlo
        have h2 := GpPt_ok uI.lo hiI hhi
        exact ⟨le_trans h1.1 (G_fun_deriv_strictAntiOn.antitoneOn hu0 hhi0 hu.2),
               le_trans (G_fun_deriv_strictAntiOn.antitoneOn hlo0 hu0 hu.1) h2.2⟩
  · exact OIVOk_none _

/-- `G_fun_deriv2` 在 `(0, ∞)` 上严格递增（零无穷级数：直接利用 `x(1-x)^2 - (x - 2x^2) = x^3 > 0`） -/
lemma G_fun_deriv2_strictMonoOn : StrictMonoOn G_fun_deriv2 (Set.Ioi (0 : ℝ)) := by
  have hd : ∀ u > 0, HasDerivAt G_fun_deriv2
      (-Real.exp u * Real.log (1 - Real.exp (-u)) - (1 - 2 * Real.exp (-u)) / (1 - Real.exp (-u)) ^ 2) u := by
    intro u hu
    set x := Real.exp (-u)
    have h1x : 1 - x ≠ 0 := by linarith [Real.exp_lt_one_iff.mpr (show -u < 0 by linarith)]
    have hfun : G_fun_deriv2 = fun t => G_fun_deriv t - (1 - Real.exp (-t))⁻¹ := by
      ext t; simp [G_fun_deriv2, G_fun_deriv, one_div]
    rw [hfun]
    have hd_exp_neg : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-x) u := by
      convert (hasDerivAt_neg u).exp using 1; simp [x]
    have hd_omx : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) x u := by
      convert (hasDerivAt_const u (1 : ℝ)).fun_sub hd_exp_neg using 1; ring
    have hd_inv : HasDerivAt (fun t : ℝ => (1 - Real.exp (-t))⁻¹) (-x / (1 - x) ^ 2) u :=
      hd_omx.inv h1x
    convert (hasDerivAt_G_fun_deriv hu).fun_sub hd_inv using 1
    have halg : 1 / (1 - x) - x / (1 - x) ^ 2 = (1 - 2 * x) / (1 - x) ^ 2 := by
      field_simp [h1x]; ring
    simp only [G_fun_deriv2, x] at halg ⊢
    rw [neg_div]
    linarith
  have hcont : ContinuousOn G_fun_deriv2 (Set.Ioi 0) := fun u hu =>
    (hd u hu).continuousAt.continuousWithinAt
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont
  intro u hu
  rw [interior_Ioi] at hu
  have hu0 : 0 < u := hu
  rw [(hd u hu0).deriv]
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1x : 0 < 1 - x := by linarith
  have hlog : x ≤ -Real.log (1 - x) := by linarith [Real.log_le_sub_one_of_pos h1x]
  have hmul : Real.exp u * x = 1 := by
    simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hstep1 : 1 ≤ -Real.exp u * Real.log (1 - x) := by
    have := mul_le_mul_of_nonneg_left hlog (le_of_lt (Real.exp_pos u))
    linarith
  have hstep2 : (1 - 2 * x) / (1 - x) ^ 2 < 1 := by
    rw [div_lt_one (sq_pos_of_pos h1x)]
    nlinarith
  linarith

/-- 单点 `G_fun_deriv2(u / S)` 区间包络（由 `e^u = 1/e^{-u}` 省去第二次 `expPt`） -/
def GppPt (u : Int) : Option IV :=
  if u ≤ 0 then none
  else
    match expPt (-u) with
    | some emu =>
      let omx : IV := ⟨S - emu.hi, S - emu.lo⟩
      match ivDivPos ⟨S, S⟩ emu, ivDivPos ⟨S, S⟩ omx, ivLog omx with
      | some eu, some t1, some lom => some (ivNeg (ivAdd t1 (ivMul eu lom)))
      | _, _, _ => none
    | none => none

lemma GppPt_ok (u : Int) : OIVOk (GppPt u) (G_fun_deriv2 ((u : ℝ) / SR)) := by
  unfold GppPt
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    cases hemu : expPt (-u) with
    | none => exact OIVOk_none _
    | some emu =>
      dsimp only
      have hemuI : emu.contains (Real.exp (-((u : ℝ) / SR))) := by
        simpa [neg_div] using expPt_ok (-u) emu hemu
      have hom : (IV.mk (S - emu.hi) (S - emu.lo)).contains (1 - Real.exp (-((u : ℝ) / SR))) := by
        unfold IV.contains; dsimp only; push_cast
        rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨by linarith [hemuI.2], by linarith [hemuI.1]⟩
      have h1 : (IV.mk S S).contains (1 : ℝ) := by
        unfold IV.contains; dsimp only
        rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨le_rfl, le_rfl⟩
      cases heu : ivDivPos ⟨S, S⟩ emu with
      | none => exact OIVOk_none _
      | some eu =>
        cases ht1 : ivDivPos ⟨S, S⟩ ⟨S - emu.hi, S - emu.lo⟩ with
        | none => exact OIVOk_none _
        | some t1 =>
          cases hlom : ivLog ⟨S - emu.hi, S - emu.lo⟩ with
          | none => exact OIVOk_none _
          | some lom =>
            dsimp only
            apply OIVOk_some
            have heuI : eu.contains (Real.exp ((u : ℝ) / SR)) := by
              have h := ivDivPos_ok h1 hemuI eu heu
              have hinv : 1 / Real.exp (-((u : ℝ) / SR)) = Real.exp ((u : ℝ) / SR) := by
                rw [Real.exp_neg, one_div, inv_inv]
              rwa [hinv] at h
            have ht1I := ivDivPos_ok h1 hom t1 ht1
            have hlomI := ivLog_ok hom lom hlom
            have hres := ivNeg_contains (ivAdd_contains ht1I (ivMul_contains heuI hlomI))
            have heq : -(1 / (1 - Real.exp (-((u : ℝ) / SR))) +
                Real.exp ((u : ℝ) / SR) * Real.log (1 - Real.exp (-((u : ℝ) / SR)))) =
                G_fun_deriv2 ((u : ℝ) / SR) := by simp [G_fun_deriv2]; ring
            rwa [heq] at hres

/-- 区间 `G_fun_deriv2`（利用 `G_fun_deriv2_strictMonoOn` 严格递增） -/
def ivGpp (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    match GppPt uI.lo, GppPt uI.hi with
    | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
    | _, _ => none
  else
    none

lemma ivGpp_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivGpp uI) (G_fun_deriv2 u) := by
  unfold ivGpp
  split_ifs with h
  · rcases h with ⟨hpos, _⟩
    have hlo0 : 0 < (uI.lo : ℝ) / SR := div_pos (by exact_mod_cast hpos) SR_pos
    have hu0 : 0 < u := lt_of_lt_of_le hlo0 hu.1
    have hhi0 : 0 < (uI.hi : ℝ) / SR := lt_of_lt_of_le hu0 hu.2
    cases hlo : GppPt uI.lo with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : GppPt uI.hi with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := GppPt_ok uI.lo loI hlo
        have h2 := GppPt_ok uI.hi hiI hhi
        exact ⟨le_trans h1.1 (G_fun_deriv2_strictMonoOn.monotoneOn hlo0 hu0 hu.1),
               le_trans (G_fun_deriv2_strictMonoOn.monotoneOn hu0 hhi0 hu.2) h2.2⟩
  · exact OIVOk_none _

/-- `W0_fun` 无下溢代数恒等式：`W0(u) = W_fac * (2u - log W_fac) + e^{2u}(1-q)(-log(1-q))` -/
lemma W0_fun_formula (u : ℝ) :
    let x := Real.exp (-u)
    let wf := 1 + tau0 * (1 - x) ^ 2
    let q := gTuned x
    W0_fun u = wf * (2 * u - Real.log wf) + Real.exp (2 * u) * (1 - q) * (-Real.log (1 - q)) := by
  dsimp only
  set x := Real.exp (-u)
  set wf := 1 + tau0 * (1 - x) ^ 2
  set q := gTuned x
  have hwf_pos : 0 < wf := by
    have : 0 < tau0 := tau0_pos; positivity
  have hq_eq : q = Real.exp (-(2 * u)) * wf := by
    simp only [q, gTuned, rTuned, wf, x]
    have hsq : Real.exp (-u) * Real.exp (-u) = Real.exp (-(2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination wf * hsq
  have he2q : Real.exp (2 * u) * q = wf := by
    rw [hq_eq, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hlogq : Real.log q = -(2 * u) + Real.log wf := by
    rw [hq_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hwf_pos), Real.log_exp]
  rw [W0_fun_eq, H_bin]
  change Real.exp (2 * u) * -(q * Real.log q + (1 - q) * Real.log (1 - q)) = _
  rw [hlogq]
  linear_combination (2 * u - Real.log wf) * he2q

/-- 单点 `W0_fun(u / S)` 区间包络（对 `u ≥ 8` 使用 `W_fac*(1-q) ≤ e^{2u}(1-q)(-log(1-q)) ≤ W_fac` 避免下溢） -/
def W0Pt (u : Int) : Option IV :=
  if u ≤ 0 then none
  else
    match expPt (-u) with
    | none => none
    | some xI =>
      let omx : IV := ⟨S - xI.hi, S - xI.lo⟩
      let wf := ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul omx omx))
      match ivLog wf, ivGTuned xI with
      | some lwf, some qI =>
        let term1 := ivMul wf (ivSub ⟨2 * u, 2 * u⟩ lwf)
        let omq : IV := ⟨S - qI.hi, S - qI.lo⟩
        if 8 * S ≤ u then
          if 0 ≤ wf.lo ∧ 0 ≤ omq.lo then
            some (ivAdd term1 ⟨flDiv (wf.lo * omq.lo) S, wf.hi⟩)
          else none
        else
          match ivDivPos ⟨S, S⟩ (ivMul xI xI), ivLog omq with
          | some e2u, some lomq =>
            some (ivAdd term1 (ivMul (ivMul e2u omq) (ivNeg lomq)))
          | _, _ => none
      | _, _ => none

lemma W0Pt_ok (u : Int) : OIVOk (W0Pt u) (W0_fun ((u : ℝ) / SR)) := by
  unfold W0Pt
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    have hupos : (0 : ℝ) < (u : ℝ) / SR := div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    set uR : ℝ := (u : ℝ) / SR
    set x := Real.exp (-uR)
    set wfR := 1 + tau0 * (1 - x) ^ 2
    set q := gTuned x
    cases hx : expPt (-u) with
    | none => exact OIVOk_none _
    | some xI =>
      dsimp only
      have hxI : xI.contains x := by simpa [x, uR, neg_div] using expPt_ok (-u) xI hx
      have homx : (IV.mk (S - xI.hi) (S - xI.lo)).contains (1 - x) := by
        unfold IV.contains; dsimp only; push_cast
        rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
      have h1 : (IV.mk S S).contains (1 : ℝ) := by
        unfold IV.contains; dsimp only
        rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨le_rfl, le_rfl⟩
      set wf := ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul ⟨S - xI.hi, S - xI.lo⟩ ⟨S - xI.hi, S - xI.lo⟩))
      have hwfI : wf.contains wfR := by
        have h := ivAdd_contains h1 (ivMul_contains TAU0_contains (ivMul_contains homx homx))
        simpa [wfR, sq] using h
      cases hlwf : ivLog wf with
      | none => exact OIVOk_none _
      | some lwf =>
        cases hq : ivGTuned xI with
        | none => exact OIVOk_none _
        | some qI =>
          dsimp only
          have hlwfI := ivLog_ok hwfI lwf hlwf
          have hqI := ivGTuned_ok hxI qI hq
          have h2uI : (IV.mk (2 * u) (2 * u)).contains (2 * uR) := by
            unfold IV.contains; dsimp only; push_cast
            rw [mul_div_assoc]; exact ⟨le_rfl, le_rfl⟩
          have ht1I : (ivMul wf (ivSub ⟨2 * u, 2 * u⟩ lwf)).contains (wfR * (2 * uR - Real.log wfR)) :=
            ivMul_contains hwfI (ivSub_contains h2uI hlwfI)
          have homq : (IV.mk (S - qI.hi) (S - qI.lo)).contains (1 - q) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [hqI.2], by linarith [hqI.1]⟩
          rw [W0_fun_formula uR]
          by_cases hbig : 8 * S ≤ u
          · simp only [hbig, ↓reduceIte]
            by_cases hnn : 0 ≤ wf.lo ∧ 0 ≤ S - qI.hi
            · simp only [hnn]
              apply OIVOk_some
              have hx0 : 0 < x := Real.exp_pos _
              have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              have hq0 : 0 < q := gTuned_pos hx0 hx1
              have hq1 : q < 1 := gTuned_lt_one hx0 hx1
              have h1q : 0 < 1 - q := by linarith
              have he2q : Real.exp (2 * uR) * q = wfR := by
                simp only [q, gTuned, rTuned, wfR, x]
                have hmul : Real.exp (2 * uR) * (Real.exp (-uR) * Real.exp (-uR)) = 1 := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  have : 2 * uR + (-uR + -uR) = 0 := by ring
                  rw [this, Real.exp_zero]
                linear_combination wfR * hmul
              have ht2_lo : wfR * (1 - q) ≤ Real.exp (2 * uR) * (1 - q) * (-Real.log (1 - q)) := by
                have hlog : q ≤ -Real.log (1 - q) := by linarith [Real.log_le_sub_one_of_pos h1q]
                have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (mul_pos (Real.exp_pos (2 * uR)) h1q))
                linarith [show Real.exp (2 * uR) * (1 - q) * q = wfR * (1 - q) by linear_combination (1 - q) * he2q]
              have ht2_hi : Real.exp (2 * uR) * (1 - q) * (-Real.log (1 - q)) ≤ wfR := by
                have hlog : -Real.log (1 - q) ≤ q / (1 - q) := by
                  have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - q))
                  rw [one_div, Real.log_inv] at h1
                  have h2 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [ne_of_gt h1q]; ring
                  linarith
                have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (mul_pos (Real.exp_pos (2 * uR)) h1q))
                have hrhs : Real.exp (2 * uR) * (1 - q) * (q / (1 - q)) = wfR := by
                  field_simp [ne_of_gt h1q]; exact he2q
                linarith
              have ht2I : (IV.mk (flDiv (wf.lo * (S - qI.hi)) S) wf.hi).contains
                  (Real.exp (2 * uR) * (1 - q) * (-Real.log (1 - q))) := by
                have hwf0 : (0 : ℝ) ≤ (wf.lo : ℝ) / SR := div_nonneg (by exact_mod_cast hnn.1) (le_of_lt SR_pos)
                have homq0 : (0 : ℝ) ≤ ((S - qI.hi : Int) : ℝ) / SR :=
                  div_nonneg (by exact_mod_cast hnn.2) (le_of_lt SR_pos)
                have hprod : ((wf.lo : ℝ) / SR) * (((S - qI.hi : Int) : ℝ) / SR) ≤ wfR * (1 - q) :=
                  mul_le_mul hwfI.1 homq.1 homq0 (le_trans hwf0 hwfI.1)
                have hfl : (flDiv (wf.lo * (S - qI.hi)) S : ℝ) / SR ≤
                    ((wf.lo : ℝ) / SR) * (((S - qI.hi : Int) : ℝ) / SR) := by
                  have h1 := flDiv_mul_le_real (a := wf.lo * (S - qI.hi)) S_pos_int
                  push_cast at h1
                  rw [div_mul_div_comm, div_le_div_iff₀ SR_pos (mul_pos SR_pos SR_pos)]
                  have h1' : SR * (flDiv (wf.lo * (S - qI.hi)) S : ℝ) ≤ (wf.lo : ℝ) * ((S : ℝ) - (qI.hi : ℝ)) := by
                    simpa [SR] using h1
                  rw [Int.cast_sub]
                  nlinarith [SR_pos]
                exact ⟨le_trans hfl (le_trans hprod ht2_lo), le_trans ht2_hi hwfI.2⟩
              exact ivAdd_contains ht1I ht2I
            · simp only [hnn, ↓reduceIte]; exact OIVOk_none _
          · simp only [hbig, ↓reduceIte]
            cases he2u : ivDivPos ⟨S, S⟩ (ivMul xI xI) with
            | none => exact OIVOk_none _
            | some e2u =>
              cases hlomq : ivLog ⟨S - qI.hi, S - qI.lo⟩ with
              | none => exact OIVOk_none _
              | some lomq =>
                dsimp only
                apply OIVOk_some
                have he2uI : e2u.contains (Real.exp (2 * uR)) := by
                  have h := ivDivPos_ok h1 (ivMul_contains hxI hxI) e2u he2u
                  have hinv : 1 / (x * x) = Real.exp (2 * uR) := by
                    simp only [x, ← Real.exp_add]
                    rw [show -uR + -uR = -(2 * uR) by ring, Real.exp_neg, one_div, inv_inv]
                  rwa [hinv] at h
                have hlomqI := ivLog_ok homq lomq hlomq
                exact ivAdd_contains ht1I (ivMul_contains (ivMul_contains he2uI homq) (ivNeg_contains hlomqI))

/-- 区间 `W0_fun`（利用 `W0_fun_strictMonoOn` 严格递增，单点短路） -/
def ivW0 (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    if uI.lo = uI.hi then W0Pt uI.lo
    else
      match W0Pt uI.lo, W0Pt uI.hi with
      | some loI, some hiI => some ⟨loI.lo, hiI.hi⟩
      | _, _ => none
  else
    none

lemma ivW0_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivW0 uI) (W0_fun u) := by
  unfold ivW0
  split_ifs with h heq
  · have hueq : u = (uI.hi : ℝ) / SR := le_antisymm hu.2 (by rw [← heq]; exact hu.1)
    rw [heq, hueq]; exact W0Pt_ok uI.hi
  · rcases h with ⟨hpos, _⟩
    have hlo0 : 0 ≤ (uI.lo : ℝ) / SR := le_of_lt (div_pos (by exact_mod_cast hpos) SR_pos)
    cases hlo : W0Pt uI.lo with
    | none => exact OIVOk_none _
    | some loI =>
      cases hhi : W0Pt uI.hi with
      | none => exact OIVOk_none _
      | some hiI =>
        apply OIVOk_some
        have h1 := W0Pt_ok uI.lo loI hlo
        have h2 := W0Pt_ok uI.hi hiI hhi
        exact ⟨le_trans h1.1 (W0_fun_strictMonoOn.monotoneOn hlo0 (le_trans hlo0 hu.1) hu.1),
               le_trans (W0_fun_strictMonoOn.monotoneOn (le_trans hlo0 hu.1) (le_trans hlo0 (le_trans hu.1 hu.2)) hu.2) h2.2⟩
  · exact OIVOk_none _

/-- `W0_fun` 的一阶导数（无下溢形式） -/
noncomputable def W0_fun_deriv (u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let wf := 1 + tau0 * (1 - x) ^ 2
  let q := gTuned x
  Real.exp (2 * u) * (-2 * Real.log (1 - q)) +
    2 * tau0 * x * (1 - x) * (2 * u - Real.log wf + Real.log (1 - q))

lemma hasDerivAt_W0_fun {u : ℝ} (hu : 0 < u) :
    HasDerivAt W0_fun (W0_fun_deriv u) u := by
  set z := Real.exp (-u)
  have hz0 : 0 < z := Real.exp_pos (-u)
  have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set wf := 1 + tau0 * (1 - z) ^ 2
  have hwf_pos : 0 < wf := by have := tau0_pos; positivity
  set q := gTuned z
  have hq0 : 0 < q := gTuned_pos hz0 hz1
  have hq1 : q < 1 := gTuned_lt_one hz0 hz1
  have hfun : W0_fun = fun v => Real.exp (2 * v) * H_bin (gTuned (Real.exp (-v))) := funext W0_fun_eq
  have hd_e2 : HasDerivAt (fun v : ℝ => Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    convert h2.exp using 1; ring
  have hd_z : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-z) u := by
    convert (hasDerivAt_neg u).exp using 1; simp [z]
  have hd_g : HasDerivAt (fun v : ℝ => gTuned (Real.exp (-v)))
      ((2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z))) * (-z)) u := by
    change HasDerivAt (gTuned ∘ fun v => Real.exp (-v)) _ u
    exact (hasDerivAt_gTuned_formula z).comp u hd_z
  have hd_H : HasDerivAt (fun v : ℝ => H_bin (gTuned (Real.exp (-v))))
      (H_bin_deriv q * ((2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z))) * (-z))) u := by
    change HasDerivAt (H_bin ∘ fun v => gTuned (Real.exp (-v))) _ u
    exact (hasDerivAt_H_bin hq0 hq1).comp u hd_g
  rw [hfun]
  convert hd_e2.mul hd_H using 1
  have hHeq := H_bin_eq_mul_deriv_sub_log q
  have hq_rel : 2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z)) * z =
      2 * q - 2 * tau0 * z ^ 3 * (1 - z) := by
    simp only [q, gTuned, rTuned]; ring
  have hmul : Real.exp (2 * u) * z ^ 2 = 1 := by
    simp only [z, sq, ← Real.exp_add]
    have : 2 * u + (-u + -u) = 0 := by ring
    rw [this, Real.exp_zero]
  have hq_eq : q = Real.exp (-(2 * u)) * wf := by
    simp only [q, gTuned, rTuned, wf, z]
    have hsq : Real.exp (-u) * Real.exp (-u) = Real.exp (-(2 * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination wf * hsq
  have hHdq : H_bin_deriv q = 2 * u - Real.log wf + Real.log (1 - q) := by
    simp only [H_bin_deriv]
    rw [hq_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hwf_pos), Real.log_exp]
    ring
  simp only [W0_fun_deriv]
  symm
  change 2 * Real.exp (2 * u) * H_bin q +
      Real.exp (2 * u) * (H_bin_deriv q * (2 * z * (1 + tau0 * (1 - z) * (1 - 2 * z)) * -z)) =
    Real.exp (2 * u) * (-2 * Real.log (1 - q)) +
      2 * tau0 * z * (1 - z) * (2 * u - Real.log wf + Real.log (1 - q))
  rw [hHeq, ← hHdq]
  linear_combination -Real.exp (2 * u) * H_bin_deriv q * hq_rel +
    2 * tau0 * z * (1 - z) * H_bin_deriv q * hmul

/-- 区间 `W0_fun_deriv` 包络 -/
def ivW0p (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    match ivExp (ivNeg uI) with
    | none => none
    | some xI =>
      let omx : IV := ⟨S - xI.hi, S - xI.lo⟩
      let wf := ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul omx omx))
      match ivGTuned xI, ivLog wf with
      | some qI, some lwf =>
        let omq : IV := ⟨S - qI.hi, S - qI.lo⟩
        let t1_and_lomq : Option (IV × IV) :=
          if 8 * S ≤ uI.hi then
            if 0 < omq.lo ∧ 0 ≤ wf.lo ∧ 0 ≤ qI.hi then
              some (⟨2 * wf.lo, clDiv (2 * wf.hi * S) omq.lo⟩, ⟨-clDiv (qI.hi * S) omq.lo, 0⟩)
            else none
          else
            match ivDivPos ⟨S, S⟩ (ivMul xI xI), ivLog omq with
            | some e2u, some lomq =>
              some (ivMul e2u (ivScaleRat (-2) 1 lomq), lomq)
            | _, _ => none
        match t1_and_lomq with
        | none => none
        | some (t1, lomq) =>
          let coeff := ivScaleRat 2 1 (ivMul TAU0 (ivMul xI omx))
          let inner := ivAdd (ivSub ⟨2 * uI.lo, 2 * uI.hi⟩ lwf) lomq
          some (ivAdd t1 (ivMul coeff inner))
      | _, _ => none
  else
    none

lemma ivW0p_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivW0p uI) (W0_fun_deriv u) := by
  unfold ivW0p
  by_cases hdom : 0 < uI.lo ∧ uI.lo ≤ uI.hi
  · simp only [hdom]
    rcases hdom with ⟨hpos, _⟩
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos (by exact_mod_cast hpos) SR_pos) hu.1
    set x := Real.exp (-u)
    set wfR := 1 + tau0 * (1 - x) ^ 2
    set q := gTuned x
    cases hx : ivExp (ivNeg uI) with
    | none => exact OIVOk_none _
    | some xI =>
      dsimp only
      have hxI : xI.contains x := ivExp_ok (ivNeg_contains hu) xI hx
      have homx : (IV.mk (S - xI.hi) (S - xI.lo)).contains (1 - x) := by
        unfold IV.contains; dsimp only; push_cast
        rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
      have h1 : (IV.mk S S).contains (1 : ℝ) := by
        unfold IV.contains; dsimp only
        rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨le_rfl, le_rfl⟩
      set wf := ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul ⟨S - xI.hi, S - xI.lo⟩ ⟨S - xI.hi, S - xI.lo⟩))
      have hwfI : wf.contains wfR := by
        simpa [wfR, sq] using ivAdd_contains h1 (ivMul_contains TAU0_contains (ivMul_contains homx homx))
      cases hq : ivGTuned xI with
      | none => exact OIVOk_none _
      | some qI =>
        cases hlwf : ivLog wf with
        | none => exact OIVOk_none _
        | some lwf =>
          dsimp only
          have hqI := ivGTuned_ok hxI qI hq
          have hlwfI := ivLog_ok hwfI lwf hlwf
          have homq : (IV.mk (S - qI.hi) (S - qI.lo)).contains (1 - q) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [hqI.2], by linarith [hqI.1]⟩
          have h2uI : (IV.mk (2 * uI.lo) (2 * uI.hi)).contains (2 * u) := by
            unfold IV.contains; dsimp only; push_cast
            rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
          have hcoeff : (ivScaleRat 2 1 (ivMul TAU0 (ivMul xI ⟨S - xI.hi, S - xI.lo⟩))).contains
              (2 * tau0 * x * (1 - x)) := by
            have h := ivScaleRat_contains (num := 2) (den := 1) (by decide)
              (ivMul_contains TAU0_contains (ivMul_contains hxI homx))
            simpa [mul_assoc] using h
          have hfinish : ∀ (t1 lomq : IV),
              t1.contains (Real.exp (2 * u) * (-2 * Real.log (1 - q))) →
              lomq.contains (Real.log (1 - q)) →
              (ivAdd t1 (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivMul xI ⟨S - xI.hi, S - xI.lo⟩)))
                (ivAdd (ivSub ⟨2 * uI.lo, 2 * uI.hi⟩ lwf) lomq))).contains (W0_fun_deriv u) := by
            intro t1 lomq ht1 hlomq
            have hinner := ivAdd_contains (ivSub_contains h2uI hlwfI) hlomq
            have hprod := ivMul_contains hcoeff hinner
            simpa [W0_fun_deriv, x, wfR, q] using ivAdd_contains ht1 hprod
          by_cases hbig : 8 * S ≤ uI.hi
          · simp only [hbig, ↓reduceIte]
            by_cases hguard : 0 < S - qI.hi ∧ 0 ≤ wf.lo ∧ 0 ≤ qI.hi
            · simp only [hguard]
              apply OIVOk_some
              rcases hguard with ⟨homq_pos, _, hqhi_nn⟩
              have hx0 : 0 < x := Real.exp_pos _
              have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
              have hq0 : 0 < q := gTuned_pos hx0 hx1
              have hq1 : q < 1 := gTuned_lt_one hx0 hx1
              have h1q : 0 < 1 - q := by linarith
              have he2q : Real.exp (2 * u) * q = wfR := by
                simp only [q, gTuned, rTuned, wfR, x]
                have hmul : Real.exp (2 * u) * (Real.exp (-u) * Real.exp (-u)) = 1 := by
                  rw [← Real.exp_add, ← Real.exp_add]
                  have : 2 * u + (-u + -u) = 0 := by ring
                  rw [this, Real.exp_zero]
                linear_combination wfR * hmul
              have hlog_ge : q ≤ -Real.log (1 - q) := by linarith [Real.log_le_sub_one_of_pos h1q]
              have hlog_le : -Real.log (1 - q) ≤ q / (1 - q) := by
                have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 / (1 - q))
                rw [one_div, Real.log_inv] at h1
                have h2 : (1 - q)⁻¹ - 1 = q / (1 - q) := by field_simp [ne_of_gt h1q]; ring
                linarith
              have homq_posR : (0 : ℝ) < ((S : ℝ) - (qI.hi : ℝ)) / SR := by
                have : (0 : ℝ) < (S - qI.hi : Int) := by exact_mod_cast homq_pos
                rw [Int.cast_sub] at this
                exact div_pos this SR_pos
              have homq1 : ((S : ℝ) - (qI.hi : ℝ)) / SR ≤ 1 - q := by
                have := homq.1
                dsimp only at this; rw [Int.cast_sub] at this; exact this
              have ht1 : (IV.mk (2 * wf.lo) (clDiv (2 * wf.hi * S) (S - qI.hi))).contains
                  (Real.exp (2 * u) * (-2 * Real.log (1 - q))) := by
                unfold IV.contains; dsimp only
                constructor
                · push_cast; rw [mul_div_assoc]
                  have hlo1 : 2 * wfR ≤ Real.exp (2 * u) * (-2 * Real.log (1 - q)) := by
                    have := mul_le_mul_of_nonneg_left hlog_ge (le_of_lt (Real.exp_pos (2 * u)))
                    linarith
                  linarith [hwfI.1]
                · have hhi1 : Real.exp (2 * u) * (-2 * Real.log (1 - q)) ≤ 2 * wfR / (1 - q) := by
                    have hstep := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (Real.exp_pos (2 * u)))
                    have hrhs : Real.exp (2 * u) * (q / (1 - q)) = wfR / (1 - q) := by
                      field_simp [ne_of_gt h1q]; exact he2q
                    have hlhs : Real.exp (2 * u) * (-2 * Real.log (1 - q)) =
                        2 * (Real.exp (2 * u) * -Real.log (1 - q)) := by ring
                    have h2rhs : 2 * wfR / (1 - q) = 2 * (wfR / (1 - q)) := by ring
                    linarith
                  have hhi2 : 2 * wfR / (1 - q) ≤ (2 * (wf.hi : ℝ)) / ((S : ℝ) - (qI.hi : ℝ)) := by
                    have h2wf : 2 * wfR ≤ 2 * (wf.hi : ℝ) / SR := by
                      rw [mul_div_assoc]; linarith [hwfI.2]
                    have hwf_hi_nn : 0 ≤ 2 * (wf.hi : ℝ) / SR := by
                      have : 0 < wfR := by have := tau0_pos; positivity
                      linarith
                    have hdiv1 := div_le_div₀ hwf_hi_nn h2wf homq_posR homq1
                    have hsimp : (2 * (wf.hi : ℝ) / SR) / (((S : ℝ) - (qI.hi : ℝ)) / SR) =
                        (2 * (wf.hi : ℝ)) / ((S : ℝ) - (qI.hi : ℝ)) := by
                      field_simp [SR_ne_zero]
                    linarith
                  have hcl : (2 * (wf.hi : ℝ)) / ((S : ℝ) - (qI.hi : ℝ)) ≤
                      (clDiv (2 * wf.hi * S) (S - qI.hi) : ℝ) / SR := by
                    have h := div_le_clDiv_S (p := 2 * wf.hi) (q := S - qI.hi) homq_pos
                    rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sub] at h
                    exact h
                  exact le_trans hhi1 (le_trans hhi2 hcl)
              have hlomq : (IV.mk (-clDiv (qI.hi * S) (S - qI.hi)) 0).contains (Real.log (1 - q)) := by
                unfold IV.contains; dsimp only
                constructor
                · push_cast; rw [neg_div]
                  have hq_div : q / (1 - q) ≤ (qI.hi : ℝ) / ((S : ℝ) - (qI.hi : ℝ)) := by
                    have hqhiR : 0 ≤ (qI.hi : ℝ) / SR := div_nonneg (by exact_mod_cast hqhi_nn) (le_of_lt SR_pos)
                    have hdiv1 := div_le_div₀ hqhiR hqI.2 homq_posR homq1
                    have hsimp : ((qI.hi : ℝ) / SR) / (((S : ℝ) - (qI.hi : ℝ)) / SR) =
                        (qI.hi : ℝ) / ((S : ℝ) - (qI.hi : ℝ)) := by field_simp [SR_ne_zero]
                    linarith
                  have hcl := div_le_clDiv_S (p := qI.hi) (q := S - qI.hi) homq_pos
                  rw [Int.cast_sub] at hcl
                  linarith
                · rw [Int.cast_zero, zero_div]
                  exact le_of_lt (Real.log_neg h1q (by linarith))
              exact hfinish _ _ ht1 hlomq
            · simp only [hguard, ↓reduceIte]; exact OIVOk_none _
          · simp only [hbig, ↓reduceIte]
            cases he2u : ivDivPos ⟨S, S⟩ (ivMul xI xI) with
            | none => exact OIVOk_none _
            | some e2u =>
              cases hlomq : ivLog ⟨S - qI.hi, S - qI.lo⟩ with
              | none => exact OIVOk_none _
              | some lomq =>
                dsimp only
                apply OIVOk_some
                have he2uI : e2u.contains (Real.exp (2 * u)) := by
                  have h := ivDivPos_ok h1 (ivMul_contains hxI hxI) e2u he2u
                  have hinv : 1 / (x * x) = Real.exp (2 * u) := by
                    simp only [x, ← Real.exp_add]
                    rw [show -u + -u = -(2 * u) by ring, Real.exp_neg, one_div, inv_inv]
                  rwa [hinv] at h
                have hlomqI := ivLog_ok homq lomq hlomq
                have ht1 : (ivMul e2u (ivScaleRat (-2) 1 lomq)).contains
                    (Real.exp (2 * u) * (-2 * Real.log (1 - q))) := by
                  have hsc := ivScaleRat_contains (num := -2) (den := 1) (by decide) hlomqI
                  have hsc' : (ivScaleRat (-2) 1 lomq).contains (-2 * Real.log (1 - q)) := by simpa using hsc
                  exact ivMul_contains he2uI hsc'
                exact hfinish _ _ ht1 hlomqI
  · simp only [hdom, ↓reduceIte]; exact OIVOk_none _

/-- `W0_fun` 的二阶导数（供接触盒 Hessian 认证使用） -/
noncomputable def W0_fun_deriv2 (u : ℝ) : ℝ :=
  let x := Real.exp (-u)
  let q := gTuned x
  let gp := 2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x))
  let N := -2 * Real.log (1 - q) + 2 * tau0 * x ^ 3 * (1 - x) * H_bin_deriv q
  let Np := 2 * gp / (1 - q) + 2 * tau0 * (3 * x ^ 2 - 4 * x ^ 3) * H_bin_deriv q -
    2 * tau0 * x ^ 3 * (1 - x) * gp / (q * (1 - q))
  Real.exp (2 * u) * (2 * N - x * Np)

lemma hasDerivAt_W0_fun_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt W0_fun_deriv (W0_fun_deriv2 u) u := by
  set N_fn : ℝ → ℝ := fun x =>
    -2 * Real.log (1 - gTuned x) + 2 * tau0 * x ^ 3 * (1 - x) * H_bin_deriv (gTuned x)
  have hlocal : ∀ᶠ v in nhds u, W0_fun_deriv v = Real.exp (2 * v) * N_fn (Real.exp (-v)) := by
    filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds hu] with v hv
    set x := Real.exp (-v)
    set wf := 1 + tau0 * (1 - x) ^ 2
    set q := gTuned x
    have hwf_pos : 0 < wf := by have := tau0_pos; positivity
    have hq_eq : q = Real.exp (-(2 * v)) * wf := by
      simp only [q, gTuned, rTuned, wf, x]
      have hsq : Real.exp (-v) * Real.exp (-v) = Real.exp (-(2 * v)) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination wf * hsq
    have hHdq : H_bin_deriv q = 2 * v - Real.log wf + Real.log (1 - q) := by
      simp only [H_bin_deriv]
      rw [hq_eq, Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt hwf_pos), Real.log_exp]
      ring
    have hmul : Real.exp (2 * v) * x ^ 2 = 1 := by
      simp only [x, sq, ← Real.exp_add]
      have : 2 * v + (-v + -v) = 0 := by ring
      rw [this, Real.exp_zero]
    simp only [W0_fun_deriv, N_fn]
    change Real.exp (2 * v) * (-2 * Real.log (1 - q)) +
        2 * tau0 * x * (1 - x) * (2 * v - Real.log wf + Real.log (1 - q)) =
      Real.exp (2 * v) * (-2 * Real.log (1 - q) + 2 * tau0 * x ^ 3 * (1 - x) * H_bin_deriv q)
    rw [hHdq]
    linear_combination -(2 * tau0 * x * (1 - x) * (2 * v - Real.log wf + Real.log (1 - q))) * hmul
  set x := Real.exp (-u)
  have hx0 : 0 < x := Real.exp_pos (-u)
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set q := gTuned x
  have hq0 : 0 < q := gTuned_pos hx0 hx1
  have hq1 : q < 1 := gTuned_lt_one hx0 hx1
  have h1q : 1 - q ≠ 0 := by linarith
  set gp := 2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x))
  have hd_g : HasDerivAt gTuned gp x := hasDerivAt_gTuned_formula x
  have hd_1mg : HasDerivAt (fun t : ℝ => 1 - gTuned t) (-gp) x := by
    simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub hd_g
  have hd_log1mg : HasDerivAt (fun t : ℝ => Real.log (1 - gTuned t)) (-gp / (1 - q)) x := by
    convert hd_1mg.log h1q using 1
  have hd_logg : HasDerivAt (fun t : ℝ => Real.log (gTuned t)) (gp / q) x := by
    convert hd_g.log (ne_of_gt hq0) using 1
  have hd_Hdq : HasDerivAt (fun t : ℝ => H_bin_deriv (gTuned t)) (-gp / (q * (1 - q))) x := by
    have hfun : (fun t => H_bin_deriv (gTuned t)) = fun t => Real.log (1 - gTuned t) - Real.log (gTuned t) := by
      ext t; simp [H_bin_deriv]
    rw [hfun]
    convert hd_log1mg.fun_sub hd_logg using 1
    field_simp [ne_of_gt hq0, h1q]; ring
  have hd_poly : HasDerivAt (fun t : ℝ => 2 * tau0 * t ^ 3 * (1 - t))
      (2 * tau0 * (3 * x ^ 2 - 4 * x ^ 3)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by simpa using hasDerivAt_pow 3 x
    have h2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    convert (h1.const_mul (2 * tau0)).mul h2 using 1; ring
  have hd_N : HasDerivAt N_fn
      (2 * gp / (1 - q) + 2 * tau0 * (3 * x ^ 2 - 4 * x ^ 3) * H_bin_deriv q -
        2 * tau0 * x ^ 3 * (1 - x) * gp / (q * (1 - q))) x := by
    have ht1 : HasDerivAt (fun t : ℝ => -2 * Real.log (1 - gTuned t)) (2 * gp / (1 - q)) x := by
      convert hd_log1mg.const_mul (-2 : ℝ) using 1; ring
    have ht2 := hd_poly.mul hd_Hdq
    convert ht1.fun_add ht2 using 1; ring
  have hd_e2 : HasDerivAt (fun v : ℝ => Real.exp (2 * v)) (2 * Real.exp (2 * u)) u := by
    have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
      simpa using (hasDerivAt_id' u).const_mul (2 : ℝ)
    convert h2.exp using 1; ring
  have hd_z : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-x) u := by
    convert (hasDerivAt_neg u).exp using 1; simp [x]
  have hd_comp := hd_N.comp u hd_z
  change HasDerivAt (fun v : ℝ => N_fn (Real.exp (-v))) _ u at hd_comp
  have hd_prod := hd_e2.mul hd_comp
  refine (hd_prod.congr_of_eventuallyEq hlocal).congr_deriv ?_
  simp only [W0_fun_deriv2, N_fn, x, q, gp]
  ring

/-- 区间 `W0_fun_deriv2` 包络（仅在接触盒 `u ≈ 0.37` 上调用） -/
def ivW0pp (uI : IV) : Option IV :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    match ivExp ⟨2 * uI.lo, 2 * uI.hi⟩, ivExp (ivNeg uI) with
    | some e2u, some xI =>
      match ivGTuned xI with
      | none => none
      | some qI =>
        let omq : IV := ⟨S - qI.hi, S - qI.lo⟩
        let omx : IV := ⟨S - xI.hi, S - xI.lo⟩
        let oneM2x : IV := ⟨S - 2 * xI.hi, S - 2 * xI.lo⟩
        let gp := ivMul ⟨2 * xI.lo, 2 * xI.hi⟩ (ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul omx oneM2x)))
        match ivLog omq, ivLog qI with
        | some lomq, some lq =>
          let hp := ivSub lomq lq
          let x2 := ivMul xI xI
          let x3 := ivMul x2 xI
          let N := ivAdd (ivScaleRat (-2) 1 lomq)
            (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivMul x3 omx))) hp)
          match ivDivPos ⟨2 * gp.lo, 2 * gp.hi⟩ omq,
                ivDivPos (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivMul x3 omx))) gp) (ivMul qI omq) with
          | some np1, some np3 =>
            let poly := ivSub ⟨3 * x2.lo, 3 * x2.hi⟩ ⟨4 * x3.lo, 4 * x3.hi⟩
            let np2 := ivMul (ivScaleRat 2 1 (ivMul TAU0 poly)) hp
            let Np := ivSub (ivAdd np1 np2) np3
            some (ivMul e2u (ivSub ⟨2 * N.lo, 2 * N.hi⟩ (ivMul xI Np)))
          | _, _ => none
        | _, _ => none
    | _, _ => none
  else
    none

lemma ivW0pp_ok {uI : IV} {u : ℝ} (hu : uI.contains u) :
    OIVOk (ivW0pp uI) (W0_fun_deriv2 u) := by
  unfold ivW0pp
  by_cases hdom : 0 < uI.lo ∧ uI.lo ≤ uI.hi
  · simp only [hdom]
    have h2uI : (IV.mk (2 * uI.lo) (2 * uI.hi)).contains (2 * u) := by
      unfold IV.contains; dsimp only; push_cast
      rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    cases he2u : ivExp ⟨2 * uI.lo, 2 * uI.hi⟩ with
    | none => exact OIVOk_none _
    | some e2u =>
      cases hx : ivExp (ivNeg uI) with
      | none => exact OIVOk_none _
      | some xI =>
        dsimp only
        cases hq : ivGTuned xI with
        | none => exact OIVOk_none _
        | some qI =>
          dsimp only
          have he2uI := ivExp_ok h2uI e2u he2u
          have hxI := ivExp_ok (ivNeg_contains hu) xI hx
          have hqI := ivGTuned_ok hxI qI hq
          set x := Real.exp (-u)
          set q := gTuned x
          have homq : (IV.mk (S - qI.hi) (S - qI.lo)).contains (1 - q) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [hqI.2], by linarith [hqI.1]⟩
          have homx : (IV.mk (S - xI.hi) (S - xI.lo)).contains (1 - x) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
          have h1m2x : (IV.mk (S - 2 * xI.hi) (S - 2 * xI.lo)).contains (1 - 2 * x) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, mul_div_assoc, mul_div_assoc,
                show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [hxI.2], by linarith [hxI.1]⟩
          have h1 : (IV.mk S S).contains (1 : ℝ) := by
            unfold IV.contains; dsimp only
            rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨le_rfl, le_rfl⟩
          have h2x : (IV.mk (2 * xI.lo) (2 * xI.hi)).contains (2 * x) := by
            unfold IV.contains; dsimp only; push_cast
            rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
          set gpI := ivMul ⟨2 * xI.lo, 2 * xI.hi⟩ (ivAdd ⟨S, S⟩ (ivMul TAU0 (ivMul ⟨S - xI.hi, S - xI.lo⟩ ⟨S - 2 * xI.hi, S - 2 * xI.lo⟩)))
          have hgpI : gpI.contains (2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x))) := by
            have h := ivMul_contains h2x (ivAdd_contains h1 (ivMul_contains TAU0_contains (ivMul_contains homx h1m2x)))
            simpa [gpI, mul_assoc] using h
          cases hlomq : ivLog ⟨S - qI.hi, S - qI.lo⟩ with
          | none => exact OIVOk_none _
          | some lomq =>
            cases hlq : ivLog qI with
            | none => exact OIVOk_none _
            | some lq =>
              dsimp only
              have hlomqI := ivLog_ok homq lomq hlomq
              have hlqI := ivLog_ok hqI lq hlq
              have hhpI : (ivSub lomq lq).contains (H_bin_deriv q) := by
                simpa [H_bin_deriv] using ivSub_contains hlomqI hlqI
              have hx2I : (ivMul xI xI).contains (x ^ 2) := by simpa [sq] using ivMul_contains hxI hxI
              have hx3I : (ivMul (ivMul xI xI) xI).contains (x ^ 3) := by
                simpa [pow_succ] using ivMul_contains hx2I hxI
              have hc3 : (ivScaleRat 2 1 (ivMul TAU0 (ivMul (ivMul (ivMul xI xI) xI) ⟨S - xI.hi, S - xI.lo⟩))).contains
                  (2 * tau0 * x ^ 3 * (1 - x)) := by
                have h := ivScaleRat_contains (num := 2) (den := 1) (by decide)
                  (ivMul_contains TAU0_contains (ivMul_contains hx3I homx))
                simpa [mul_assoc] using h
              have htN1 : (ivScaleRat (-2) 1 lomq).contains (-2 * Real.log (1 - q)) := by
                simpa using ivScaleRat_contains (num := -2) (den := 1) (by decide) hlomqI
              have hNI := ivAdd_contains htN1 (ivMul_contains hc3 hhpI)
              have h2gp : (IV.mk (2 * gpI.lo) (2 * gpI.hi)).contains
                  (2 * (2 * x * (1 + tau0 * (1 - x) * (1 - 2 * x)))) := by
                unfold IV.contains; dsimp only; push_cast
                rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hgpI.1], by linarith [hgpI.2]⟩
              cases hnp1 : ivDivPos ⟨2 * gpI.lo, 2 * gpI.hi⟩ ⟨S - qI.hi, S - qI.lo⟩ with
              | none => exact OIVOk_none _
              | some np1 =>
                cases hnp3 : ivDivPos (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivMul (ivMul (ivMul xI xI) xI) ⟨S - xI.hi, S - xI.lo⟩))) gpI)
                    (ivMul qI ⟨S - qI.hi, S - qI.lo⟩) with
                | none => exact OIVOk_none _
                | some np3 =>
                  dsimp only
                  apply OIVOk_some
                  have hnp1I := ivDivPos_ok h2gp homq np1 hnp1
                  have hnp3I := ivDivPos_ok (ivMul_contains hc3 hgpI) (ivMul_contains hqI homq) np3 hnp3
                  have h3x2 : (IV.mk (3 * (ivMul xI xI).lo) (3 * (ivMul xI xI).hi)).contains (3 * x ^ 2) := by
                    unfold IV.contains; dsimp only; push_cast
                    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hx2I.1], by linarith [hx2I.2]⟩
                  have h4x3 : (IV.mk (4 * (ivMul (ivMul xI xI) xI).lo) (4 * (ivMul (ivMul xI xI) xI).hi)).contains (4 * x ^ 3) := by
                    unfold IV.contains; dsimp only; push_cast
                    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hx3I.1], by linarith [hx3I.2]⟩
                  have hpoly := ivSub_contains h3x2 h4x3
                  have hnp2 : (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivSub ⟨3 * (ivMul xI xI).lo, 3 * (ivMul xI xI).hi⟩
                      ⟨4 * (ivMul (ivMul xI xI) xI).lo, 4 * (ivMul (ivMul xI xI) xI).hi⟩))) (ivSub lomq lq)).contains
                      (2 * tau0 * (3 * x ^ 2 - 4 * x ^ 3) * H_bin_deriv q) := by
                    have h := ivMul_contains (ivScaleRat_contains (num := 2) (den := 1) (by decide)
                      (ivMul_contains TAU0_contains hpoly)) hhpI
                    simpa [mul_assoc] using h
                  have hNpI := ivSub_contains (ivAdd_contains hnp1I hnp2) hnp3I
                  set NI := ivAdd (ivScaleRat (-2) 1 lomq) (ivMul (ivScaleRat 2 1 (ivMul TAU0 (ivMul (ivMul (ivMul xI xI) xI) ⟨S - xI.hi, S - xI.lo⟩))) (ivSub lomq lq))
                  have h2N : (IV.mk (2 * NI.lo) (2 * NI.hi)).contains
                      (2 * (-2 * Real.log (1 - q) + 2 * tau0 * x ^ 3 * (1 - x) * H_bin_deriv q)) := by
                    unfold IV.contains; dsimp only; push_cast
                    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hNI.1], by linarith [hNI.2]⟩
                  have hres := ivMul_contains he2uI (ivSub_contains h2N (ivMul_contains hxI hNpI))
                  simpa [W0_fun_deriv2, x, q] using hres
  · simp only [hdom, ↓reduceIte]; exact OIVOk_none _

/-! ## 4. `F₀`、梯度、Hessian 包络与零 `native_decide` 证书树验证器 -/

/-- 正实数上的平方根导数（仅用 `Real.exp` 与 `Real.log`，无需额外导入） -/
lemma hasDerivAt_sqrt_of_pos {y : ℝ} (hy : 0 < y) :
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

private lemma hasDerivAt_fun_comp {g f : ℝ → ℝ} {g' f' x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' (f x)) :
    HasDerivAt (fun u => g (f u)) (g' * f') x :=
  hg.comp x hf

lemma hasDerivAt_comp_sqrt {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x := by
  have hc := hasDerivAt_fun_comp hf (hasDerivAt_sqrt_of_pos hpos)
  refine hc.congr_deriv ?_
  ring

/-! ### 4.1 坐标变换下的 `F₀(t(1-ξ), t(1+ξ))` 及其一阶偏导 -/

noncomputable def F0_coord (t ξ : ℝ) : ℝ :=
  F0_fun m0 alpha0 beta0 (t * (1 - ξ)) (t * (1 + ξ))

noncomputable def F0_coord_dt (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_fun_deriv s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_fun_deriv σ / (2 * R)
  2 * alpha0 * G_fun_deriv (2 * t) -
    (1 / (2 * m0)) * ((1 - ξ) * G_fun_deriv s + (1 + ξ) * G_fun_deriv σ) +
    beta0 * ((1 - ξ) * Rs + (1 + ξ) * Rsig)

noncomputable def F0_coord_dxi (t ξ : ℝ) : ℝ :=
  let s := t * (1 - ξ)
  let σ := t * (1 + ξ)
  let R := Real.sqrt (W0_fun s * W0_fun σ)
  let Rs := W0_fun_deriv s * W0_fun σ / (2 * R)
  let Rsig := W0_fun s * W0_fun_deriv σ / (2 * R)
  t * ((1 / (2 * m0)) * (G_fun_deriv s - G_fun_deriv σ) + beta0 * (Rsig - Rs))

lemma hasDerivAt_F0_coord_t {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun u => F0_coord u ξ) (F0_coord_dt t ξ) t := by
  have h2t : 0 < 2 * t := by linarith
  have hfun : (fun u => F0_coord u ξ) = fun u =>
      alpha0 * G_fun (2 * u) - (G_fun (u * (1 - ξ)) + G_fun (u * (1 + ξ))) / (2 * m0) +
        beta0 * Real.sqrt (W0_fun (u * (1 - ξ)) * W0_fun (u * (1 + ξ))) := by
    ext u; simp only [F0_coord, F0_fun]
    have hsum : u * (1 - ξ) + u * (1 + ξ) = 2 * u := by ring
    rw [hsum]
  rw [hfun]
  have hd_2u : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hd_G2 := hasDerivAt_fun_comp hd_2u (hasDerivAt_G_fun h2t)
  have hd_s : HasDerivAt (fun u : ℝ => u * (1 - ξ)) (1 - ξ) t := by
    simpa using (hasDerivAt_id' t).mul_const (1 - ξ)
  have hd_σ : HasDerivAt (fun u : ℝ => u * (1 + ξ)) (1 + ξ) t := by
    simpa using (hasDerivAt_id' t).mul_const (1 + ξ)
  have hd_Gs := hasDerivAt_fun_comp hd_s (hasDerivAt_G_fun hs)
  have hd_Gσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_G_fun hσ)
  have hd_Ws := hasDerivAt_fun_comp hd_s (hasDerivAt_W0_fun hs)
  have hd_Wσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_W0_fun hσ)
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt hd_Wprod hWpos
  have hd1 := hd_G2.const_mul alpha0
  have hd2 := (hd_Gs.fun_add hd_Gσ).div_const (2 * m0)
  have hd3 := hd_R.const_mul beta0
  refine ((hd1.fun_sub hd2).fun_add hd3).congr_deriv ?_
  simp only [F0_coord_dt]
  ring

lemma hasDerivAt_F0_coord_xi {t ξ : ℝ} (hs : 0 < t * (1 - ξ)) (hσ : 0 < t * (1 + ξ)) :
    HasDerivAt (fun v => F0_coord t v) (F0_coord_dxi t ξ) ξ := by
  have hfun : (fun v => F0_coord t v) = fun v =>
      alpha0 * G_fun (2 * t) - (G_fun (t * (1 - v)) + G_fun (t * (1 + v))) / (2 * m0) +
        beta0 * Real.sqrt (W0_fun (t * (1 - v)) * W0_fun (t * (1 + v))) := by
    ext v; simp only [F0_coord, F0_fun]
    have hsum : t * (1 - v) + t * (1 + v) = 2 * t := by ring
    rw [hsum]
  rw [hfun]
  have hd_s : HasDerivAt (fun v : ℝ => t * (1 - v)) (-t) ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 - v) (-1) ξ := by
      simpa using (hasDerivAt_const ξ (1 : ℝ)).fun_sub (hasDerivAt_id ξ)
    convert h1.const_mul t using 1; ring
  have hd_σ : HasDerivAt (fun v : ℝ => t * (1 + v)) t ξ := by
    have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 ξ := by
      simpa using (hasDerivAt_const ξ (1 : ℝ)).fun_add (hasDerivAt_id ξ)
    convert h1.const_mul t using 1; ring
  have hd_Gs := hasDerivAt_fun_comp hd_s (hasDerivAt_G_fun hs)
  have hd_Gσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_G_fun hσ)
  have hd_Ws := hasDerivAt_fun_comp hd_s (hasDerivAt_W0_fun hs)
  have hd_Wσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_W0_fun hσ)
  have hd_Wprod := hd_Ws.fun_mul hd_Wσ
  have hWpos : 0 < W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)) :=
    mul_pos (W0_fun_pos hs) (W0_fun_pos hσ)
  have hd_R := hasDerivAt_comp_sqrt hd_Wprod hWpos
  have hd1 := hasDerivAt_const ξ (alpha0 * G_fun (2 * t))
  have hd2 := (hd_Gs.fun_add hd_Gσ).div_const (2 * m0)
  have hd3 := hd_R.const_mul beta0
  refine ((hd1.fun_sub hd2).fun_add hd3).congr_deriv ?_
  simp only [F0_coord_dxi]
  ring

/-- 直接区间求值 `F₀(t(1-ξ), t(1+ξ))` -/
def ivF0Direct (tI xiI : IV) : Option IV :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivG ⟨2 * tI.lo, 2 * tI.hi⟩, ivG sI, ivG sigI, ivW0 sI, ivW0 sigI with
  | some g2t, some gs, some gsig, some ws, some wsig =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivAdd (ivSub (ivMul ALPHA0 g2t) (ivMul INV_2M0 (ivAdd gs gsig))) (ivMul BETA0 R))
    | none => none
  | _, _, _, _, _ => none

lemma ivF0Direct_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ) :
    OIVOk (ivF0Direct tI xiI) (F0_coord t ξ) := by
  unfold ivF0Direct
  dsimp only
  have homxi : (IV.mk (S - xiI.hi) (S - xiI.lo)).contains (1 - ξ) := by
    unfold IV.contains; dsimp only; push_cast
    rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have hopxi : (IV.mk (S + xiI.lo) (S + xiI.hi)).contains (1 + ξ) := by
    unfold IV.contains; dsimp only; push_cast
    rw [add_div, add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have h2t : (IV.mk (2 * tI.lo) (2 * tI.hi)).contains (2 * t) := by
    unfold IV.contains; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsI := ivMul_contains ht homxi
  have hsigI := ivMul_contains ht hopxi
  cases hg2t : ivG ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hgs : ivG (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => exact OIVOk_none _
    | some gs =>
      cases hgsig : ivG (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => exact OIVOk_none _
      | some gsig =>
        cases hws : ivW0 (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
        | none => exact OIVOk_none _
        | some ws =>
          cases hwsig : ivW0 (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
          | none => exact OIVOk_none _
          | some wsig =>
            dsimp only
            have hg2tI := ivG_ok h2t g2t hg2t
            have hgsI := ivG_ok hsI gs hgs
            have hgsigI := ivG_ok hsigI gsig hgsig
            have hwsI := ivW0_ok hsI ws hws
            have hwsigI := ivW0_ok hsigI wsig hwsig
            cases hR : ivSqrt (ivMul ws wsig) with
            | none => exact OIVOk_none _
            | some R =>
              dsimp only
              apply OIVOk_some
              have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
              have hres := ivAdd_contains
                (ivSub_contains (ivMul_contains ALPHA0_contains hg2tI)
                  (ivMul_contains INV_2M0_contains (ivAdd_contains hgsI hgsigI)))
                (ivMul_contains BETA0_contains hRI)
              have heq : alpha0 * G_fun (2 * t) -
                  1 / (2 * m0) * (G_fun (t * (1 - ξ)) + G_fun (t * (1 + ξ))) +
                  beta0 * Real.sqrt (W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ))) =
                  F0_coord t ξ := by
                simp only [F0_coord, F0_fun]
                have hsum : t * (1 - ξ) + t * (1 + ξ) = 2 * t := by ring
                rw [hsum]; ring
              rwa [heq] at hres

/-- 单点 `F₀(t0/S * (1 - xi0/S), t0/S * (1 + xi0/S))` 快速区间求值（`GPt (2*t0)` 仅算一次） -/
def ivF0Pt (t0 xi0 : Int) : Option IV :=
  let sI := ivMul (ivPt t0) (ivPt (S - xi0))
  let sigI := ivMul (ivPt t0) (ivPt (S + xi0))
  match GPt (2 * t0), ivG sI, ivG sigI, ivW0 sI, ivW0 sigI with
  | some g2t, some gs, some gsig, some ws, some wsig =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivAdd (ivSub (ivMul ALPHA0 g2t) (ivMul INV_2M0 (ivAdd gs gsig))) (ivMul BETA0 R))
    | none => none
  | _, _, _, _, _ => none

lemma ivF0Pt_ok (t0 xi0 : Int) :
    OIVOk (ivF0Pt t0 xi0) (F0_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR)) := by
  unfold ivF0Pt
  dsimp only
  have ht := ivPt_contains t0
  have homxi : (ivPt (S - xi0)).contains (1 - (xi0 : ℝ) / SR) := by
    unfold ivPt IV.contains; push_cast
    rw [sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hopxi : (ivPt (S + xi0)).contains (1 + (xi0 : ℝ) / SR) := by
    unfold ivPt IV.contains; push_cast
    rw [add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨le_rfl, le_rfl⟩
  have hsI := ivMul_contains ht homxi
  have hsigI := ivMul_contains ht hopxi
  cases hg2t : GPt (2 * t0) with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hgs : ivG (ivMul (ivPt t0) (ivPt (S - xi0))) with
    | none => exact OIVOk_none _
    | some gs =>
      cases hgsig : ivG (ivMul (ivPt t0) (ivPt (S + xi0))) with
      | none => exact OIVOk_none _
      | some gsig =>
        cases hws : ivW0 (ivMul (ivPt t0) (ivPt (S - xi0))) with
        | none => exact OIVOk_none _
        | some ws =>
          cases hwsig : ivW0 (ivMul (ivPt t0) (ivPt (S + xi0))) with
          | none => exact OIVOk_none _
          | some wsig =>
            dsimp only
            have hg2tI : g2t.contains (G_fun (2 * ((t0 : ℝ) / SR))) := by
              have h := GPt_ok (2 * t0) g2t hg2t
              push_cast at h; rw [mul_div_assoc] at h; exact h
            have hgsI := ivG_ok hsI gs hgs
            have hgsigI := ivG_ok hsigI gsig hgsig
            have hwsI := ivW0_ok hsI ws hws
            have hwsigI := ivW0_ok hsigI wsig hwsig
            cases hR : ivSqrt (ivMul ws wsig) with
            | none => exact OIVOk_none _
            | some R =>
              dsimp only
              apply OIVOk_some
              have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
              have hres := ivAdd_contains
                (ivSub_contains (ivMul_contains ALPHA0_contains hg2tI)
                  (ivMul_contains INV_2M0_contains (ivAdd_contains hgsI hgsigI)))
                (ivMul_contains BETA0_contains hRI)
              have heq : alpha0 * G_fun (2 * ((t0 : ℝ) / SR)) -
                  1 / (2 * m0) * (G_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) +
                    G_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) +
                  beta0 * Real.sqrt (W0_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) *
                    W0_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) =
                  F0_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR) := by
                simp only [F0_coord, F0_fun]
                have hsum : (t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR) +
                    (t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR) = 2 * ((t0 : ℝ) / SR) := by ring
                rw [hsum]; ring
              rwa [heq] at hres

/-- 区间梯度 `(∂_t F₀, ∂_ξ F₀)` 包络 -/
def ivF0Grad (tI xiI : IV) : Option (IV × IV) :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivGp ⟨2 * tI.lo, 2 * tI.hi⟩, ivGp sI, ivGp sigI, ivW0 sI, ivW0 sigI, ivW0p sI, ivW0p sigI with
  | some gp2t, some gps, some gpsig, some ws, some wsig, some wps, some wpsig =>
    match ivSqrt (ivMul ws wsig) with
    | none => none
    | some R =>
      let twoR : IV := ⟨2 * R.lo, 2 * R.hi⟩
      match ivDivPos (ivMul wps wsig) twoR, ivDivPos (ivMul ws wpsig) twoR with
      | some Rs, some Rsig =>
        let dt1 := ivScaleRat 2 1 (ivMul ALPHA0 gp2t)
        let dt2 := ivMul INV_2M0 (ivAdd (ivMul omxi gps) (ivMul opxi gpsig))
        let dt3 := ivMul BETA0 (ivAdd (ivMul omxi Rs) (ivMul opxi Rsig))
        let df_dt := ivAdd (ivSub dt1 dt2) dt3
        let dxi_in := ivAdd (ivMul INV_2M0 (ivSub gps gpsig)) (ivMul BETA0 (ivSub Rsig Rs))
        let df_dxi := ivMul tI dxi_in
        some (df_dt, df_dxi)
      | _, _ => none
  | _, _, _, _, _, _, _ => none

lemma ivF0Grad_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ)
    {gt gxi : IV} (h : ivF0Grad tI xiI = some (gt, gxi)) :
    gt.contains (F0_coord_dt t ξ) ∧ gxi.contains (F0_coord_dxi t ξ) := by
  unfold ivF0Grad at h
  dsimp only at h
  have homxi : (IV.mk (S - xiI.hi) (S - xiI.lo)).contains (1 - ξ) := by
    unfold IV.contains; dsimp only; push_cast
    rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
  have hopxi : (IV.mk (S + xiI.lo) (S + xiI.hi)).contains (1 + ξ) := by
    unfold IV.contains; dsimp only; push_cast
    rw [add_div, add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have h2t : (IV.mk (2 * tI.lo) (2 * tI.hi)).contains (2 * t) := by
    unfold IV.contains; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsI := ivMul_contains ht homxi
  have hsigI := ivMul_contains ht hopxi
  cases hgp2t : ivGp ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => simp [hgp2t] at h
  | some gp2t =>
    cases hgps : ivGp (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => simp [hgp2t, hgps] at h
    | some gps =>
      cases hgpsig : ivGp (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => simp [hgp2t, hgps, hgpsig] at h
      | some gpsig =>
        cases hws : ivW0 (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
        | none => simp [hgp2t, hgps, hgpsig, hws] at h
        | some ws =>
          cases hwsig : ivW0 (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
          | none => simp [hgp2t, hgps, hgpsig, hws, hwsig] at h
          | some wsig =>
            cases hwps : ivW0p (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
            | none => simp [hgp2t, hgps, hgpsig, hws, hwsig, hwps] at h
            | some wps =>
              cases hwpsig : ivW0p (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
              | none => simp [hgp2t, hgps, hgpsig, hws, hwsig, hwps, hwpsig] at h
              | some wpsig =>
                simp only [hgp2t, hgps, hgpsig, hws, hwsig, hwps, hwpsig] at h
                cases hR : ivSqrt (ivMul ws wsig) with
                | none => simp [hR] at h
                | some R =>
                  simp only [hR] at h
                  cases hRs : ivDivPos (ivMul wps wsig) ⟨2 * R.lo, 2 * R.hi⟩ with
                  | none => simp [hRs] at h
                  | some Rs =>
                    cases hRsig : ivDivPos (ivMul ws wpsig) ⟨2 * R.lo, 2 * R.hi⟩ with
                    | none => simp [hRs, hRsig] at h
                    | some Rsig =>
                      simp only [hRs, hRsig, Option.some.injEq, Prod.mk.injEq] at h
                      rcases h with ⟨rfl, rfl⟩
                      have hgp2tI := ivGp_ok h2t gp2t hgp2t
                      have hgpsI := ivGp_ok hsI gps hgps
                      have hgpsigI := ivGp_ok hsigI gpsig hgpsig
                      have hwsI := ivW0_ok hsI ws hws
                      have hwsigI := ivW0_ok hsigI wsig hwsig
                      have hwpsI := ivW0p_ok hsI wps hwps
                      have hwpsigI := ivW0p_ok hsigI wpsig hwpsig
                      have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
                      have h2R : (IV.mk (2 * R.lo) (2 * R.hi)).contains
                          (2 * Real.sqrt (W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ)))) := by
                        unfold IV.contains; dsimp only; push_cast
                        rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [hRI.1], by linarith [hRI.2]⟩
                      have hRsI := ivDivPos_ok (ivMul_contains hwpsI hwsigI) h2R Rs hRs
                      have hRsigI := ivDivPos_ok (ivMul_contains hwsI hwpsigI) h2R Rsig hRsig
                      constructor
                      · have hdt1 : (ivScaleRat 2 1 (ivMul ALPHA0 gp2t)).contains
                            (2 * alpha0 * G_fun_deriv (2 * t)) := by
                          simpa [mul_assoc] using ivScaleRat_contains (num := 2) (den := 1) (by decide)
                            (ivMul_contains ALPHA0_contains hgp2tI)
                        have hdt2 := ivMul_contains INV_2M0_contains
                          (ivAdd_contains (ivMul_contains homxi hgpsI) (ivMul_contains hopxi hgpsigI))
                        have hdt3 := ivMul_contains BETA0_contains
                          (ivAdd_contains (ivMul_contains homxi hRsI) (ivMul_contains hopxi hRsigI))
                        simpa [F0_coord_dt] using ivAdd_contains (ivSub_contains hdt1 hdt2) hdt3
                      · have hdxi_in := ivAdd_contains
                          (ivMul_contains INV_2M0_contains (ivSub_contains hgpsI hgpsigI))
                          (ivMul_contains BETA0_contains (ivSub_contains hRsigI hRsI))
                        simpa [F0_coord_dxi] using ivMul_contains ht hdxi_in

/-! ### 4.2 接触盒 `(t, d)` 坐标下的 `Φ(t, d) = F₀(t - d, t + d)` 及其 Hessian -/

noncomputable def Phi_fun (t d : ℝ) : ℝ :=
  F0_fun m0 alpha0 beta0 (t - d) (t + d)

noncomputable def Phi_t (t d : ℝ) : ℝ :=
  let s := t - d
  let σ := t + d
  let A := W0_fun s
  let Ap := W0_fun_deriv s
  let B := W0_fun σ
  let Bp := W0_fun_deriv σ
  let R := Real.sqrt (A * B)
  2 * alpha0 * G_fun_deriv (2 * t) - (G_fun_deriv s + G_fun_deriv σ) / (2 * m0) +
    beta0 * (R / 2 * (Ap / A + Bp / B))

noncomputable def Phi_d (t d : ℝ) : ℝ :=
  let s := t - d
  let σ := t + d
  let A := W0_fun s
  let Ap := W0_fun_deriv s
  let B := W0_fun σ
  let Bp := W0_fun_deriv σ
  let R := Real.sqrt (A * B)
  (G_fun_deriv s - G_fun_deriv σ) / (2 * m0) + beta0 * (R / 2 * (Bp / B - Ap / A))

noncomputable def Phi_tt (t d : ℝ) : ℝ :=
  let s := t - d
  let σ := t + d
  let A := W0_fun s
  let Ap := W0_fun_deriv s
  let App := W0_fun_deriv2 s
  let B := W0_fun σ
  let Bp := W0_fun_deriv σ
  let Bpp := W0_fun_deriv2 σ
  let R := Real.sqrt (A * B)
  let u := Ap / A
  let v := Bp / B
  let up := App / A - u * u
  let vp := Bpp / B - v * v
  4 * alpha0 * G_fun_deriv2 (2 * t) - (1 / (2 * m0)) * (G_fun_deriv2 s + G_fun_deriv2 σ) +
    beta0 * (R * ((1 / 4 : ℝ) * ((u + v) * (u + v)) + (1 / 2 : ℝ) * (up + vp)))

noncomputable def Phi_td (t d : ℝ) : ℝ :=
  let s := t - d
  let σ := t + d
  let A := W0_fun s
  let Ap := W0_fun_deriv s
  let App := W0_fun_deriv2 s
  let B := W0_fun σ
  let Bp := W0_fun_deriv σ
  let Bpp := W0_fun_deriv2 σ
  let R := Real.sqrt (A * B)
  let u := Ap / A
  let v := Bp / B
  let up := App / A - u * u
  let vp := Bpp / B - v * v
  (1 / (2 * m0)) * (G_fun_deriv2 s - G_fun_deriv2 σ) +
    beta0 * (R * ((1 / 4 : ℝ) * ((u + v) * (v - u)) + (1 / 2 : ℝ) * (vp - up)))

noncomputable def Phi_dd (t d : ℝ) : ℝ :=
  let s := t - d
  let σ := t + d
  let A := W0_fun s
  let Ap := W0_fun_deriv s
  let App := W0_fun_deriv2 s
  let B := W0_fun σ
  let Bp := W0_fun_deriv σ
  let Bpp := W0_fun_deriv2 σ
  let R := Real.sqrt (A * B)
  let u := Ap / A
  let v := Bp / B
  let up := App / A - u * u
  let vp := Bpp / B - v * v
  (-(1 / (2 * m0) * (G_fun_deriv2 s + G_fun_deriv2 σ))) +
    beta0 * (R * ((1 / 4 : ℝ) * ((v - u) * (v - u)) + (1 / 2 : ℝ) * (up + vp)))

lemma Phi_d_zero (t : ℝ) : Phi_d t 0 = 0 := by
  simp only [Phi_d, sub_zero, add_zero]; ring

private lemma phi_line_deriv_alg (α β m dt dd g2 gs gσ A Ap B Bp R : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0) (hm : m ≠ 0) (hRsq : R ^ 2 = A * B) :
    α * (g2 * (2 * dt)) - (gs * (dt - dd) + gσ * (dt + dd)) / (2 * m) +
      β * ((Ap * (dt - dd) * B + A * (Bp * (dt + dd))) / (2 * R)) =
    dt * (2 * α * g2 - (gs + gσ) / (2 * m) + β * (R / 2 * (Ap / A + Bp / B))) +
      dd * ((gs - gσ) / (2 * m) + β * (R / 2 * (Bp / B - Ap / A))) := by
  field_simp [hA, hB, hR, hm]
  ring_nf
  rw [hRsq]
  ring

private lemma phi_line_deriv2_alg (α β m dt dd g2 gs gσ A Ap App B Bp Bpp R : ℝ)
    (hA : A ≠ 0) (hB : B ≠ 0) (hR : R ≠ 0) (hm : m ≠ 0) (hRsq : R ^ 2 = A * B) :
    2 * α * dt * (g2 * (2 * dt)) - (dt - dd) / (2 * m) * (gs * (dt - dd)) -
      (dt + dd) / (2 * m) * (gσ * (dt + dd)) +
      β / 2 * ((Ap * (dt - dd) * B + A * (Bp * (dt + dd))) / (2 * R) *
          ((dt - dd) * (Ap / A) + (dt + dd) * (Bp / B)) +
        R * ((dt - dd) * ((App * (dt - dd) * A - Ap * (Ap * (dt - dd))) / A ^ 2) +
          (dt + dd) * ((Bpp * (dt + dd) * B - Bp * (Bp * (dt + dd))) / B ^ 2))) =
    dt ^ 2 * (4 * α * g2 - 1 / (2 * m) * (gs + gσ) +
        β * (R * (1 / 4 * ((Ap / A + Bp / B) * (Ap / A + Bp / B)) +
          1 / 2 * (App / A - Ap / A * (Ap / A) + (Bpp / B - Bp / B * (Bp / B)))))) +
      2 * dt * dd * (1 / (2 * m) * (gs - gσ) +
        β * (R * (1 / 4 * ((Ap / A + Bp / B) * (Bp / B - Ap / A)) +
          1 / 2 * (Bpp / B - Bp / B * (Bp / B) - (App / A - Ap / A * (Ap / A)))))) +
      dd ^ 2 * (-(1 / (2 * m) * (gs + gσ)) +
        β * (R * (1 / 4 * ((Bp / B - Ap / A) * (Bp / B - Ap / A)) +
          1 / 2 * (App / A - Ap / A * (Ap / A) + (Bpp / B - Bp / B * (Bp / B)))))) := by
  field_simp [hA, hB, hR, hm]
  ring_nf
  rw [hRsq]
  ring

/-- 沿线段 `γ(τ) = (t0 + τ * dt, τ * dd)` 计算 `Φ(γ(τ))` 的一阶导数 -/
lemma hasDerivAt_Phi_line (t0 dt dd τ : ℝ)
    (hs : 0 < (t0 + τ * dt) - τ * dd) (hσ : 0 < (t0 + τ * dt) + τ * dd) :
    HasDerivAt (fun u => Phi_fun (t0 + u * dt) (u * dd))
      (dt * Phi_t (t0 + τ * dt) (τ * dd) + dd * Phi_d (t0 + τ * dt) (τ * dd)) τ := by
  have h2t : 0 < 2 * (t0 + τ * dt) := by linarith
  have hA : 0 < W0_fun ((t0 + τ * dt) - τ * dd) := W0_fun_pos hs
  have hB : 0 < W0_fun ((t0 + τ * dt) + τ * dd) := W0_fun_pos hσ
  have hR : 0 < Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)) :=
    Real.sqrt_pos.mpr (mul_pos hA hB)
  have hfun : (fun u => Phi_fun (t0 + u * dt) (u * dd)) = fun u =>
      alpha0 * G_fun (2 * (t0 + u * dt)) -
        (G_fun ((t0 + u * dt) - u * dd) + G_fun ((t0 + u * dt) + u * dd)) / (2 * m0) +
        beta0 * Real.sqrt (W0_fun ((t0 + u * dt) - u * dd) * W0_fun ((t0 + u * dt) + u * dd)) := by
    ext u; simp only [Phi_fun, F0_fun]
    have hsum : (t0 + u * dt) - u * dd + ((t0 + u * dt) + u * dd) = 2 * (t0 + u * dt) := by ring
    rw [hsum]
  rw [hfun]
  have hd_t : HasDerivAt (fun u : ℝ => t0 + u * dt) dt τ := by
    simpa using (hasDerivAt_const τ t0).fun_add ((hasDerivAt_id' τ).mul_const dt)
  have hd_d : HasDerivAt (fun u : ℝ => u * dd) dd τ := by
    simpa using (hasDerivAt_id' τ).mul_const dd
  have hd_2t : HasDerivAt (fun u : ℝ => 2 * (t0 + u * dt)) (2 * dt) τ := hd_t.const_mul 2
  have hd_s : HasDerivAt (fun u : ℝ => (t0 + u * dt) - u * dd) (dt - dd) τ := hd_t.fun_sub hd_d
  have hd_σ : HasDerivAt (fun u : ℝ => (t0 + u * dt) + u * dd) (dt + dd) τ := hd_t.fun_add hd_d
  have hd_G2 := hasDerivAt_fun_comp hd_2t (hasDerivAt_G_fun h2t)
  have hd_Gs := hasDerivAt_fun_comp hd_s (hasDerivAt_G_fun hs)
  have hd_Gσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_G_fun hσ)
  have hd_Ws := hasDerivAt_fun_comp hd_s (hasDerivAt_W0_fun hs)
  have hd_Wσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_W0_fun hσ)
  have hd_R := hasDerivAt_comp_sqrt (hd_Ws.fun_mul hd_Wσ) (mul_pos hA hB)
  have hd_all := ((hd_G2.const_mul alpha0).fun_sub ((hd_Gs.fun_add hd_Gσ).div_const (2 * m0))).fun_add
    (hd_R.const_mul beta0)
  have heq :
      alpha0 * (G_fun_deriv (2 * (t0 + τ * dt)) * (2 * dt)) -
        (G_fun_deriv ((t0 + τ * dt) - τ * dd) * (dt - dd) +
          G_fun_deriv ((t0 + τ * dt) + τ * dd) * (dt + dd)) / (2 * m0) +
        beta0 * ((W0_fun_deriv ((t0 + τ * dt) - τ * dd) * (dt - dd) * W0_fun ((t0 + τ * dt) + τ * dd) +
          W0_fun ((t0 + τ * dt) - τ * dd) * (W0_fun_deriv ((t0 + τ * dt) + τ * dd) * (dt + dd))) /
          (2 * Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)))) =
      dt * Phi_t (t0 + τ * dt) (τ * dd) + dd * Phi_d (t0 + τ * dt) (τ * dd) := by
    have hRsq : Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)) ^ 2 =
        W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd) :=
      Real.sq_sqrt (le_of_lt (mul_pos hA hB))
    have hm0 : m0 ≠ 0 := by unfold m0; norm_num
    simp only [Phi_t, Phi_d]
    exact phi_line_deriv_alg alpha0 beta0 m0 dt dd
      (G_fun_deriv (2 * (t0 + τ * dt)))
      (G_fun_deriv ((t0 + τ * dt) - τ * dd))
      (G_fun_deriv ((t0 + τ * dt) + τ * dd))
      (W0_fun ((t0 + τ * dt) - τ * dd))
      (W0_fun_deriv ((t0 + τ * dt) - τ * dd))
      (W0_fun ((t0 + τ * dt) + τ * dd))
      (W0_fun_deriv ((t0 + τ * dt) + τ * dd))
      (Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)))
      (ne_of_gt hA) (ne_of_gt hB) (ne_of_gt hR) hm0 hRsq
  exact hd_all.congr_deriv heq

/-- 沿线段 `γ(τ) = (t0 + τ * dt, τ * dd)` 计算 `Φ(γ(τ))` 的二阶导数 -/
lemma hasDerivAt_Phi_line_deriv (t0 dt dd τ : ℝ)
    (hs : 0 < (t0 + τ * dt) - τ * dd) (hσ : 0 < (t0 + τ * dt) + τ * dd) :
    HasDerivAt (fun u => dt * Phi_t (t0 + u * dt) (u * dd) + dd * Phi_d (t0 + u * dt) (u * dd))
      (dt ^ 2 * Phi_tt (t0 + τ * dt) (τ * dd) +
        2 * dt * dd * Phi_td (t0 + τ * dt) (τ * dd) +
        dd ^ 2 * Phi_dd (t0 + τ * dt) (τ * dd)) τ := by
  have h2t : 0 < 2 * (t0 + τ * dt) := by linarith
  have hA : 0 < W0_fun ((t0 + τ * dt) - τ * dd) := W0_fun_pos hs
  have hB : 0 < W0_fun ((t0 + τ * dt) + τ * dd) := W0_fun_pos hσ
  have hR : 0 < Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)) :=
    Real.sqrt_pos.mpr (mul_pos hA hB)
  have hd_t : HasDerivAt (fun u : ℝ => t0 + u * dt) dt τ := by
    simpa using (hasDerivAt_const τ t0).fun_add ((hasDerivAt_id' τ).mul_const dt)
  have hd_d : HasDerivAt (fun u : ℝ => u * dd) dd τ := by
    simpa using (hasDerivAt_id' τ).mul_const dd
  have hd_2t : HasDerivAt (fun u : ℝ => 2 * (t0 + u * dt)) (2 * dt) τ := hd_t.const_mul 2
  have hd_s : HasDerivAt (fun u : ℝ => (t0 + u * dt) - u * dd) (dt - dd) τ := hd_t.fun_sub hd_d
  have hd_σ : HasDerivAt (fun u : ℝ => (t0 + u * dt) + u * dd) (dt + dd) τ := hd_t.fun_add hd_d
  have hd_Gp2 := hasDerivAt_fun_comp hd_2t (hasDerivAt_G_fun_deriv h2t)
  have hd_Gps := hasDerivAt_fun_comp hd_s (hasDerivAt_G_fun_deriv hs)
  have hd_Gpσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_G_fun_deriv hσ)
  have hd_Ws := hasDerivAt_fun_comp hd_s (hasDerivAt_W0_fun hs)
  have hd_Wσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_W0_fun hσ)
  have hd_Wps := hasDerivAt_fun_comp hd_s (hasDerivAt_W0_fun_deriv hs)
  have hd_Wpσ := hasDerivAt_fun_comp hd_σ (hasDerivAt_W0_fun_deriv hσ)
  have hd_R := hasDerivAt_comp_sqrt (hd_Ws.fun_mul hd_Wσ) (mul_pos hA hB)
  have hd_u := hd_Wps.fun_div hd_Ws (ne_of_gt hA)
  have hd_v := hd_Wpσ.fun_div hd_Wσ (ne_of_gt hB)
  have hfun : (fun u => dt * Phi_t (t0 + u * dt) (u * dd) + dd * Phi_d (t0 + u * dt) (u * dd)) =
      fun u =>
        (2 * alpha0 * dt) * G_fun_deriv (2 * (t0 + u * dt)) -
          ((dt - dd) / (2 * m0)) * G_fun_deriv ((t0 + u * dt) - u * dd) -
          ((dt + dd) / (2 * m0)) * G_fun_deriv ((t0 + u * dt) + u * dd) +
          (beta0 / 2) * (Real.sqrt (W0_fun ((t0 + u * dt) - u * dd) * W0_fun ((t0 + u * dt) + u * dd)) *
            ((dt - dd) * (W0_fun_deriv ((t0 + u * dt) - u * dd) / W0_fun ((t0 + u * dt) - u * dd)) +
             (dt + dd) * (W0_fun_deriv ((t0 + u * dt) + u * dd) / W0_fun ((t0 + u * dt) + u * dd)))) := by
    ext u; simp only [Phi_t, Phi_d]; ring
  rw [hfun]
  have hd_lin := (hd_u.const_mul (dt - dd)).fun_add (hd_v.const_mul (dt + dd))
  have hd_Rlin := hd_R.fun_mul hd_lin
  have hd_all := (((hd_Gp2.const_mul (2 * alpha0 * dt)).fun_sub
    (hd_Gps.const_mul ((dt - dd) / (2 * m0)))).fun_sub
    (hd_Gpσ.const_mul ((dt + dd) / (2 * m0)))).fun_add
    (hd_Rlin.const_mul (beta0 / 2))
  have heq :
      2 * alpha0 * dt * (G_fun_deriv2 (2 * (t0 + τ * dt)) * (2 * dt)) -
        (dt - dd) / (2 * m0) * (G_fun_deriv2 ((t0 + τ * dt) - τ * dd) * (dt - dd)) -
        (dt + dd) / (2 * m0) * (G_fun_deriv2 ((t0 + τ * dt) + τ * dd) * (dt + dd)) +
        beta0 / 2 *
          ((W0_fun_deriv ((t0 + τ * dt) - τ * dd) * (dt - dd) * W0_fun ((t0 + τ * dt) + τ * dd) +
            W0_fun ((t0 + τ * dt) - τ * dd) * (W0_fun_deriv ((t0 + τ * dt) + τ * dd) * (dt + dd))) /
              (2 * Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd))) *
            ((dt - dd) * (W0_fun_deriv ((t0 + τ * dt) - τ * dd) / W0_fun ((t0 + τ * dt) - τ * dd)) +
              (dt + dd) * (W0_fun_deriv ((t0 + τ * dt) + τ * dd) / W0_fun ((t0 + τ * dt) + τ * dd))) +
          Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)) *
            ((dt - dd) * ((W0_fun_deriv2 ((t0 + τ * dt) - τ * dd) * (dt - dd) * W0_fun ((t0 + τ * dt) - τ * dd) -
                W0_fun_deriv ((t0 + τ * dt) - τ * dd) * (W0_fun_deriv ((t0 + τ * dt) - τ * dd) * (dt - dd))) /
                W0_fun ((t0 + τ * dt) - τ * dd) ^ 2) +
              (dt + dd) * ((W0_fun_deriv2 ((t0 + τ * dt) + τ * dd) * (dt + dd) * W0_fun ((t0 + τ * dt) + τ * dd) -
                W0_fun_deriv ((t0 + τ * dt) + τ * dd) * (W0_fun_deriv ((t0 + τ * dt) + τ * dd) * (dt + dd))) /
                W0_fun ((t0 + τ * dt) + τ * dd) ^ 2))) =
      dt ^ 2 * Phi_tt (t0 + τ * dt) (τ * dd) +
        2 * dt * dd * Phi_td (t0 + τ * dt) (τ * dd) +
        dd ^ 2 * Phi_dd (t0 + τ * dt) (τ * dd) := by
    have hRsq : Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)) ^ 2 =
        W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd) :=
      Real.sq_sqrt (le_of_lt (mul_pos hA hB))
    have hm0 : m0 ≠ 0 := by unfold m0; norm_num
    simp only [Phi_tt, Phi_td, Phi_dd]
    exact phi_line_deriv2_alg alpha0 beta0 m0 dt dd
      (G_fun_deriv2 (2 * (t0 + τ * dt)))
      (G_fun_deriv2 ((t0 + τ * dt) - τ * dd))
      (G_fun_deriv2 ((t0 + τ * dt) + τ * dd))
      (W0_fun ((t0 + τ * dt) - τ * dd))
      (W0_fun_deriv ((t0 + τ * dt) - τ * dd))
      (W0_fun_deriv2 ((t0 + τ * dt) - τ * dd))
      (W0_fun ((t0 + τ * dt) + τ * dd))
      (W0_fun_deriv ((t0 + τ * dt) + τ * dd))
      (W0_fun_deriv2 ((t0 + τ * dt) + τ * dd))
      (Real.sqrt (W0_fun ((t0 + τ * dt) - τ * dd) * W0_fun ((t0 + τ * dt) + τ * dd)))
      (ne_of_gt hA) (ne_of_gt hB) (ne_of_gt hR) hm0 hRsq
  exact hd_all.congr_deriv heq

/-- 对角线点 `(tc/S, 0)` 处的 `Φ(tc/S, 0)` 区间包络 -/
def ivPhiDiag (tc : Int) : Option IV :=
  match GPt (2 * tc), GPt tc, W0Pt tc with
  | some g2t, some gt, some wt =>
    some (ivAdd (ivSub (ivMul ALPHA0 g2t) (ivScaleRat 2 1 (ivMul INV_2M0 gt))) (ivMul BETA0 wt))
  | _, _, _ => none

lemma ivPhiDiag_ok {tc : Int} (htc : 0 < tc) :
    OIVOk (ivPhiDiag tc) (Phi_fun ((tc : ℝ) / SR) 0) := by
  unfold ivPhiDiag
  cases hg2 : GPt (2 * tc) with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hg : GPt tc with
    | none => exact OIVOk_none _
    | some gt =>
      cases hw : W0Pt tc with
      | none => exact OIVOk_none _
      | some wt =>
        dsimp only
        apply OIVOk_some
        have hg2I : g2t.contains (G_fun (2 * ((tc : ℝ) / SR))) := by
          have h := GPt_ok (2 * tc) g2t hg2
          push_cast at h; rw [mul_div_assoc] at h; exact h
        have hgI := GPt_ok tc gt hg
        have hwI := W0Pt_ok tc wt hw
        have hsub : (ivScaleRat 2 1 (ivMul INV_2M0 gt)).contains
            (2 * (1 / (2 * m0) * G_fun ((tc : ℝ) / SR))) := by
          simpa using ivScaleRat_contains (num := 2) (den := 1) (by decide)
            (ivMul_contains INV_2M0_contains hgI)
        have hres := ivAdd_contains (ivSub_contains (ivMul_contains ALPHA0_contains hg2I) hsub)
          (ivMul_contains BETA0_contains hwI)
        have htcR : (0 : ℝ) < (tc : ℝ) / SR := div_pos (by exact_mod_cast htc) SR_pos
        have hWnn : 0 ≤ W0_fun ((tc : ℝ) / SR) := le_of_lt (W0_fun_pos htcR)
        have heq : alpha0 * G_fun (2 * ((tc : ℝ) / SR)) -
            2 * (1 / (2 * m0) * G_fun ((tc : ℝ) / SR)) + beta0 * W0_fun ((tc : ℝ) / SR) =
            Phi_fun ((tc : ℝ) / SR) 0 := by
          simp only [Phi_fun, F0_fun, sub_zero, add_zero, Real.sqrt_mul_self hWnn]
          rw [show (tc : ℝ) / SR + (tc : ℝ) / SR = 2 * ((tc : ℝ) / SR) by ring]
          ring
        rwa [heq] at hres

/-- 对角线点 `(tc/S, 0)` 处的 `Φ_t(tc/S, 0)` 区间包络 -/
def ivPhitDiag (tc : Int) : Option IV :=
  match GpPt (2 * tc), GpPt tc, ivW0p (ivPt tc) with
  | some gp2t, some gpt, some wpt =>
    some (ivAdd (ivSub (ivScaleRat 2 1 (ivMul ALPHA0 gp2t)) (ivScaleRat 2 1 (ivMul INV_2M0 gpt)))
      (ivMul BETA0 wpt))
  | _, _, _ => none

lemma ivPhitDiag_ok {tc : Int} (htc : 0 < tc) :
    OIVOk (ivPhitDiag tc) (Phi_t ((tc : ℝ) / SR) 0) := by
  unfold ivPhitDiag
  cases hgp2 : GpPt (2 * tc) with
  | none => exact OIVOk_none _
  | some gp2t =>
    cases hgp : GpPt tc with
    | none => exact OIVOk_none _
    | some gpt =>
      cases hwp : ivW0p (ivPt tc) with
      | none => exact OIVOk_none _
      | some wpt =>
        dsimp only
        apply OIVOk_some
        have hgp2I : gp2t.contains (G_fun_deriv (2 * ((tc : ℝ) / SR))) := by
          have h := GpPt_ok (2 * tc) gp2t hgp2
          push_cast at h; rw [mul_div_assoc] at h; exact h
        have hgpI := GpPt_ok tc gpt hgp
        have hwpI := ivW0p_ok (ivPt_contains tc) wpt hwp
        have ht1 : (ivScaleRat 2 1 (ivMul ALPHA0 gp2t)).contains
            (2 * alpha0 * G_fun_deriv (2 * ((tc : ℝ) / SR))) := by
          simpa [mul_assoc] using ivScaleRat_contains (num := 2) (den := 1) (by decide)
            (ivMul_contains ALPHA0_contains hgp2I)
        have ht2 : (ivScaleRat 2 1 (ivMul INV_2M0 gpt)).contains
            (2 * (1 / (2 * m0) * G_fun_deriv ((tc : ℝ) / SR))) := by
          simpa using ivScaleRat_contains (num := 2) (den := 1) (by decide)
            (ivMul_contains INV_2M0_contains hgpI)
        have hres := ivAdd_contains (ivSub_contains ht1 ht2) (ivMul_contains BETA0_contains hwpI)
        have htcR : (0 : ℝ) < (tc : ℝ) / SR := div_pos (by exact_mod_cast htc) SR_pos
        have hWpos : 0 < W0_fun ((tc : ℝ) / SR) := W0_fun_pos htcR
        have heq : 2 * alpha0 * G_fun_deriv (2 * ((tc : ℝ) / SR)) -
            2 * (1 / (2 * m0) * G_fun_deriv ((tc : ℝ) / SR)) +
            beta0 * W0_fun_deriv ((tc : ℝ) / SR) =
            Phi_t ((tc : ℝ) / SR) 0 := by
          simp only [Phi_t, sub_zero, add_zero, Real.sqrt_mul_self (le_of_lt hWpos)]
          field_simp [ne_of_gt hWpos]
          ring
        rwa [heq] at hres

/-- 接触盒上的 Hessian `(Φ_tt, Φ_td, Φ_dd)` 区间包络 -/
def ivHess (tI dI : IV) : Option (IV × IV × IV) :=
  let sI := ivSub tI dI
  let sigI := ivAdd tI dI
  match ivW0 sI, ivW0p sI, ivW0pp sI, ivW0 sigI, ivW0p sigI, ivW0pp sigI,
        ivGpp ⟨2 * tI.lo, 2 * tI.hi⟩, ivGpp sI, ivGpp sigI with
  | some A, some Ap, some App, some B, some Bp, some Bpp, some gpp2t, some gpps, some gppsig =>
    match ivSqrt (ivMul A B), ivDivPos Ap A, ivDivPos Bp B, ivDivPos App A, ivDivPos Bpp B with
    | some R, some u, some v, some AppA, some BppB =>
      let up := ivSub AppA (ivMul u u)
      let vp := ivSub BppB (ivMul v v)
      let uvSum := ivAdd u v
      let uvDiff := ivSub v u
      let upSum := ivAdd up vp
      let upDiff := ivSub vp up
      let Rtt := ivMul R (ivAdd (ivScaleRat 1 4 (ivMul uvSum uvSum)) (ivScaleRat 1 2 upSum))
      let Rtd := ivMul R (ivAdd (ivScaleRat 1 4 (ivMul uvSum uvDiff)) (ivScaleRat 1 2 upDiff))
      let Rdd := ivMul R (ivAdd (ivScaleRat 1 4 (ivMul uvDiff uvDiff)) (ivScaleRat 1 2 upSum))
      let Ptt := ivAdd (ivSub (ivScaleRat 4 1 (ivMul ALPHA0 gpp2t))
        (ivMul INV_2M0 (ivAdd gpps gppsig))) (ivMul BETA0 Rtt)
      let Ptd := ivAdd (ivMul INV_2M0 (ivSub gpps gppsig)) (ivMul BETA0 Rtd)
      let Pdd := ivAdd (ivNeg (ivMul INV_2M0 (ivAdd gpps gppsig))) (ivMul BETA0 Rdd)
      some (Ptt, Ptd, Pdd)
    | _, _, _, _, _ => none
  | _, _, _, _, _, _, _, _, _ => none

lemma ivHess_ok {tI dI : IV} {t d : ℝ} (ht : tI.contains t) (hd : dI.contains d)
    {Ptt Ptd Pdd : IV} (h : ivHess tI dI = some (Ptt, Ptd, Pdd)) :
    Ptt.contains (Phi_tt t d) ∧ Ptd.contains (Phi_td t d) ∧ Pdd.contains (Phi_dd t d) := by
  unfold ivHess at h
  dsimp only at h
  have hsI := ivSub_contains ht hd
  have hsigI := ivAdd_contains ht hd
  have h2t : (IV.mk (2 * tI.lo) (2 * tI.hi)).contains (2 * t) := by
    unfold IV.contains; dsimp only; push_cast
    rw [mul_div_assoc, mul_div_assoc]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  cases hA : ivW0 (ivSub tI dI) with
  | none => simp [hA] at h
  | some A =>
    cases hAp : ivW0p (ivSub tI dI) with
    | none => simp [hA, hAp] at h
    | some Ap =>
      cases hApp : ivW0pp (ivSub tI dI) with
      | none => simp [hA, hAp, hApp] at h
      | some App =>
        cases hB : ivW0 (ivAdd tI dI) with
        | none => simp [hA, hAp, hApp, hB] at h
        | some B =>
          cases hBp : ivW0p (ivAdd tI dI) with
          | none => simp [hA, hAp, hApp, hB, hBp] at h
          | some Bp =>
            cases hBpp : ivW0pp (ivAdd tI dI) with
            | none => simp [hA, hAp, hApp, hB, hBp, hBpp] at h
            | some Bpp =>
              cases hgpp2 : ivGpp ⟨2 * tI.lo, 2 * tI.hi⟩ with
              | none => simp [hA, hAp, hApp, hB, hBp, hBpp, hgpp2] at h
              | some gpp2t =>
                cases hgpps : ivGpp (ivSub tI dI) with
                | none => simp [hA, hAp, hApp, hB, hBp, hBpp, hgpp2, hgpps] at h
                | some gpps =>
                  cases hgppsig : ivGpp (ivAdd tI dI) with
                  | none => simp [hA, hAp, hApp, hB, hBp, hBpp, hgpp2, hgpps, hgppsig] at h
                  | some gppsig =>
                    simp only [hA, hAp, hApp, hB, hBp, hBpp, hgpp2, hgpps, hgppsig] at h
                    cases hR : ivSqrt (ivMul A B) with
                    | none => simp [hR] at h
                    | some R =>
                      cases hu : ivDivPos Ap A with
                      | none => simp [hR, hu] at h
                      | some u =>
                        cases hv : ivDivPos Bp B with
                        | none => simp [hR, hu, hv] at h
                        | some v =>
                          cases hAppA : ivDivPos App A with
                          | none => simp [hR, hu, hv, hAppA] at h
                          | some AppA =>
                            cases hBppB : ivDivPos Bpp B with
                            | none => simp [hR, hu, hv, hAppA, hBppB] at h
                            | some BppB =>
                              simp only [hR, hu, hv, hAppA, hBppB, Option.some.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, rfl, rfl⟩
                              have hAI := ivW0_ok hsI A hA
                              have hApI := ivW0p_ok hsI Ap hAp
                              have hAppI := ivW0pp_ok hsI App hApp
                              have hBI := ivW0_ok hsigI B hB
                              have hBpI := ivW0p_ok hsigI Bp hBp
                              have hBppI := ivW0pp_ok hsigI Bpp hBpp
                              have hgpp2I := ivGpp_ok h2t gpp2t hgpp2
                              have hgppsI := ivGpp_ok hsI gpps hgpps
                              have hgppsigI := ivGpp_ok hsigI gppsig hgppsig
                              have hRI := ivSqrt_ok (ivMul_contains hAI hBI) R hR
                              have huI := ivDivPos_ok hApI hAI u hu
                              have hvI := ivDivPos_ok hBpI hBI v hv
                              have hAppAI := ivDivPos_ok hAppI hAI AppA hAppA
                              have hBppBI := ivDivPos_ok hBppI hBI BppB hBppB
                              have hupI := ivSub_contains hAppAI (ivMul_contains huI huI)
                              have hvpI := ivSub_contains hBppBI (ivMul_contains hvI hvI)
                              have huvSum := ivAdd_contains huI hvI
                              have huvDiff := ivSub_contains hvI huI
                              have hupSum := ivAdd_contains hupI hvpI
                              have hupDiff := ivSub_contains hvpI hupI
                              have h14_sum := ivScaleRat_contains (num := 1) (den := 4) (by decide)
                                (ivMul_contains huvSum huvSum)
                              have h14_mix := ivScaleRat_contains (num := 1) (den := 4) (by decide)
                                (ivMul_contains huvSum huvDiff)
                              have h14_diff := ivScaleRat_contains (num := 1) (den := 4) (by decide)
                                (ivMul_contains huvDiff huvDiff)
                              have h12_sum := ivScaleRat_contains (num := 1) (den := 2) (by decide) hupSum
                              have h12_diff := ivScaleRat_contains (num := 1) (den := 2) (by decide) hupDiff
                              have hRtt := ivMul_contains hRI (ivAdd_contains h14_sum h12_sum)
                              have hRtd := ivMul_contains hRI (ivAdd_contains h14_mix h12_diff)
                              have hRdd := ivMul_contains hRI (ivAdd_contains h14_diff h12_sum)
                              refine ⟨?_, ?_, ?_⟩
                              · have ht1 : (ivScaleRat 4 1 (ivMul ALPHA0 gpp2t)).contains
                                    (4 * alpha0 * G_fun_deriv2 (2 * t)) := by
                                  simpa [mul_assoc] using ivScaleRat_contains (num := 4) (den := 1) (by decide)
                                    (ivMul_contains ALPHA0_contains hgpp2I)
                                have ht2 := ivMul_contains INV_2M0_contains (ivAdd_contains hgppsI hgppsigI)
                                simpa [Phi_tt] using ivAdd_contains (ivSub_contains ht1 ht2)
                                  (ivMul_contains BETA0_contains hRtt)
                              · have ht1 := ivMul_contains INV_2M0_contains (ivSub_contains hgppsI hgppsigI)
                                simpa [Phi_td] using ivAdd_contains ht1 (ivMul_contains BETA0_contains hRtd)
                              · have ht1 := ivNeg_contains (ivMul_contains INV_2M0_contains (ivAdd_contains hgppsI hgppsigI))
                                simpa [Phi_dd] using ivAdd_contains ht1 (ivMul_contains BETA0_contains hRdd)

/-! ### 4.3 一维单调网格验证器 (`W0 ≥ 8/5 G` 与 `G(16v) ≥ 178/25 G(v)`) -/

/-- 网格验证器：`W0(v) ≥ (8/5) * G(v)`（利用 `W0` 与 `G` 严格递增） -/
def checkGridW0G : Int → Int → List Int → Bool
  | u, b, [] =>
    if 0 < u ∧ u ≤ b then
      match W0Pt u, GPt b with
      | some wI, some gI => decide (8 * gI.hi ≤ 5 * wI.lo)
      | _, _ => false
    else false
  | u, b, v :: rest =>
    if 0 < u ∧ u ≤ v then
      match W0Pt u, GPt v with
      | some wI, some gI =>
        if 8 * gI.hi ≤ 5 * wI.lo then checkGridW0G v b rest else false
      | _, _ => false
    else false

private lemma stepW0G_sound {u v : Int} (hu : 0 < u)
    {wI gI : IV} (hw : W0Pt u = some wI) (hg : GPt v = some gI)
    (hineq : 8 * gI.hi ≤ 5 * wI.lo) {x : ℝ} (hlo : (u : ℝ) / SR ≤ x) (hhi : x ≤ (v : ℝ) / SR) :
    (8 / 5 : ℝ) * G_fun x ≤ W0_fun x := by
  have huR : (0 : ℝ) ≤ (u : ℝ) / SR := le_of_lt (div_pos (by exact_mod_cast hu) SR_pos)
  have hx0 : 0 ≤ x := le_trans huR hlo
  have hv0 : (0 : ℝ) ≤ (v : ℝ) / SR := le_trans hx0 hhi
  have hwI := W0Pt_ok u wI hw
  have hgI := GPt_ok v gI hg
  have hWmono : W0_fun ((u : ℝ) / SR) ≤ W0_fun x := W0_fun_strictMonoOn.monotoneOn huR hx0 hlo
  have hGmono : G_fun x ≤ G_fun ((v : ℝ) / SR) := G_fun_strictMonoOn.monotoneOn hx0 hv0 hhi
  have hineqR : 8 * (gI.hi : ℝ) ≤ 5 * (wI.lo : ℝ) := by exact_mod_cast hineq
  have hdiv : (8 / 5 : ℝ) * ((gI.hi : ℝ) / SR) ≤ (wI.lo : ℝ) / SR := by
    have h1 := div_le_div_of_nonneg_right hineqR (le_of_lt SR_pos)
    linarith [show 8 * (gI.hi : ℝ) / SR = 8 * ((gI.hi : ℝ) / SR) by ring,
              show 5 * (wI.lo : ℝ) / SR = 5 * ((wI.lo : ℝ) / SR) by ring]
  linarith [hwI.1, hgI.2]

lemma checkGridW0G_sound : ∀ (rest : List Int) (u b : Int),
    checkGridW0G u b rest = true →
    ∀ x : ℝ, (u : ℝ) / SR ≤ x → x ≤ (b : ℝ) / SR →
      (8 / 5 : ℝ) * G_fun x ≤ W0_fun x
  | [], u, b, hchk, x, hlo, hhi => by
    unfold checkGridW0G at hchk
    split_ifs at hchk with hdom
    cases hw : W0Pt u with
    | none => simp [hw] at hchk
    | some wI =>
      cases hg : GPt b with
      | none => simp [hw, hg] at hchk
      | some gI =>
        simp only [hw, hg, decide_eq_true_eq] at hchk
        exact stepW0G_sound hdom.1 hw hg hchk hlo hhi
  | v :: rest, u, b, hchk, x, hlo, hhi => by
    unfold checkGridW0G at hchk
    split_ifs at hchk with hdom
    cases hw : W0Pt u with
    | none => simp [hw] at hchk
    | some wI =>
      cases hg : GPt v with
      | none => simp [hw, hg] at hchk
      | some gI =>
        simp only [hw, hg] at hchk
        split_ifs at hchk with hineq
        by_cases hxv : x ≤ (v : ℝ) / SR
        · exact stepW0G_sound hdom.1 hw hg hineq hlo hxv
        · push Not at hxv
          exact checkGridW0G_sound rest v b hchk x (le_of_lt hxv) hhi

/-- 网格验证器：`G(16v) ≥ (178/25) * G(v)`（利用 `G` 单调性） -/
def checkGridG16 : Int → Int → List Int → Bool
  | u, b, [] =>
    if 0 < u ∧ u ≤ b then
      match GPt (16 * u), GPt b with
      | some g16I, some gI => decide (178 * gI.hi ≤ 25 * g16I.lo)
      | _, _ => false
    else false
  | u, b, v :: rest =>
    if 0 < u ∧ u ≤ v then
      match GPt (16 * u), GPt v with
      | some g16I, some gI =>
        if 178 * gI.hi ≤ 25 * g16I.lo then checkGridG16 v b rest else false
      | _, _ => false
    else false

private lemma stepG16_sound {u v : Int} (hu : 0 < u)
    {g16I gI : IV} (hg16 : GPt (16 * u) = some g16I) (hg : GPt v = some gI)
    (hineq : 178 * gI.hi ≤ 25 * g16I.lo) {x : ℝ} (hlo : (u : ℝ) / SR ≤ x) (hhi : x ≤ (v : ℝ) / SR) :
    (178 / 25 : ℝ) * G_fun x ≤ G_fun (16 * x) := by
  have huR : (0 : ℝ) ≤ (u : ℝ) / SR := le_of_lt (div_pos (by exact_mod_cast hu) SR_pos)
  have hx0 : 0 ≤ x := le_trans huR hlo
  have hv0 : (0 : ℝ) ≤ (v : ℝ) / SR := le_trans hx0 hhi
  have hg16I : g16I.contains (G_fun (16 * ((u : ℝ) / SR))) := by
    have h := GPt_ok (16 * u) g16I hg16
    push_cast at h; rw [mul_div_assoc] at h; exact h
  have hgI := GPt_ok v gI hg
  have hG16mono : G_fun (16 * ((u : ℝ) / SR)) ≤ G_fun (16 * x) :=
    G_fun_strictMonoOn.monotoneOn
      (show (0 : ℝ) ≤ 16 * ((u : ℝ) / SR) by linarith)
      (show (0 : ℝ) ≤ 16 * x by linarith) (by linarith)
  have hGmono : G_fun x ≤ G_fun ((v : ℝ) / SR) := G_fun_strictMonoOn.monotoneOn hx0 hv0 hhi
  have hineqR : 178 * (gI.hi : ℝ) ≤ 25 * (g16I.lo : ℝ) := by exact_mod_cast hineq
  have hdiv : (178 / 25 : ℝ) * ((gI.hi : ℝ) / SR) ≤ (g16I.lo : ℝ) / SR := by
    have h1 := div_le_div_of_nonneg_right hineqR (le_of_lt SR_pos)
    linarith [show 178 * (gI.hi : ℝ) / SR = 178 * ((gI.hi : ℝ) / SR) by ring,
              show 25 * (g16I.lo : ℝ) / SR = 25 * ((g16I.lo : ℝ) / SR) by ring]
  linarith [hg16I.1, hgI.2]

lemma checkGridG16_sound : ∀ (rest : List Int) (u b : Int),
    checkGridG16 u b rest = true →
    ∀ x : ℝ, (u : ℝ) / SR ≤ x → x ≤ (b : ℝ) / SR →
      (178 / 25 : ℝ) * G_fun x ≤ G_fun (16 * x)
  | [], u, b, hchk, x, hlo, hhi => by
    unfold checkGridG16 at hchk
    split_ifs at hchk with hdom
    cases hg16 : GPt (16 * u) with
    | none => simp [hg16] at hchk
    | some g16I =>
      cases hg : GPt b with
      | none => simp [hg16, hg] at hchk
      | some gI =>
        simp only [hg16, hg, decide_eq_true_eq] at hchk
        exact stepG16_sound hdom.1 hg16 hg hchk hlo hhi
  | v :: rest, u, b, hchk, x, hlo, hhi => by
    unfold checkGridG16 at hchk
    split_ifs at hchk with hdom
    cases hg16 : GPt (16 * u) with
    | none => simp [hg16] at hchk
    | some g16I =>
      cases hg : GPt v with
      | none => simp [hg16, hg] at hchk
      | some gI =>
        simp only [hg16, hg] at hchk
        split_ifs at hchk with hineq
        by_cases hxv : x ≤ (v : ℝ) / SR
        · exact stepG16_sound hdom.1 hg16 hg hineq hlo hxv
        · push Not at hxv
          exact checkGridG16_sound rest v b hchk x (le_of_lt hxv) hhi

/-! ### 4.4 接触盒 Hessian 正定性证书树与局部凸性下界 -/

inductive CertTreeHess where
  | leaf
  | splitT (m : Int) (l r : CertTreeHess)
  | splitD (m : Int) (l r : CertTreeHess)
  deriving Repr

def checkTreeHess : CertTreeHess → IV → IV → Bool
  | .leaf, tI, dI =>
    match ivHess tI dI with
    | some (Ptt, Ptd, Pdd) =>
      let tdMax := ivAbsMax Ptd
      decide (0 < Ptt.lo ∧ 0 < Pdd.lo ∧ tdMax * tdMax < Ptt.lo * Pdd.lo)
    | none => false
  | .splitT m l r, tI, dI =>
    if tI.lo ≤ m ∧ m ≤ tI.hi then
      checkTreeHess l ⟨tI.lo, m⟩ dI && checkTreeHess r ⟨m, tI.hi⟩ dI
    else false
  | .splitD m l r, tI, dI =>
    if dI.lo ≤ m ∧ m ≤ dI.hi then
      checkTreeHess l tI ⟨dI.lo, m⟩ && checkTreeHess r tI ⟨m, dI.hi⟩
    else false

lemma checkTreeHess_sound : ∀ (tree : CertTreeHess) (tI dI : IV),
    checkTreeHess tree tI dI = true →
    ∀ t d : ℝ, tI.contains t → dI.contains d →
      0 < Phi_tt t d ∧ 0 < Phi_dd t d ∧ Phi_td t d ^ 2 < Phi_tt t d * Phi_dd t d
  | .leaf, tI, dI, hchk, t, d, ht, hd => by
    unfold checkTreeHess at hchk
    cases hh : ivHess tI dI with
    | none => simp [hh] at hchk
    | some triple =>
      rcases triple with ⟨Ptt, Ptd, Pdd⟩
      simp only [hh, decide_eq_true_eq] at hchk
      rcases hchk with ⟨h1, h2, h3⟩
      have ⟨hPtt, hPtd, hPdd⟩ := ivHess_ok ht hd hh
      have hPtt_lo : 0 < (Ptt.lo : ℝ) / SR := div_pos (by exact_mod_cast h1) SR_pos
      have hPdd_lo : 0 < (Pdd.lo : ℝ) / SR := div_pos (by exact_mod_cast h2) SR_pos
      have htt_pos : 0 < Phi_tt t d := lt_of_lt_of_le hPtt_lo hPtt.1
      have hdd_pos : 0 < Phi_dd t d := lt_of_lt_of_le hPdd_lo hPdd.1
      have htd_abs := ivAbsMax_bound hPtd
      have htd_sq : Phi_td t d ^ 2 ≤ ((ivAbsMax Ptd : ℝ) / SR) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) htd_abs 2
      have hdet_int : ((ivAbsMax Ptd : ℝ) / SR) ^ 2 < ((Ptt.lo : ℝ) / SR) * ((Pdd.lo : ℝ) / SR) := by
        have h3R : (ivAbsMax Ptd : ℝ) * (ivAbsMax Ptd : ℝ) < (Ptt.lo : ℝ) * (Pdd.lo : ℝ) := by
          exact_mod_cast h3
        rw [sq, div_mul_div_comm, div_mul_div_comm]
        exact div_lt_div_of_pos_right h3R (mul_pos SR_pos SR_pos)
      have hprod_le : ((Ptt.lo : ℝ) / SR) * ((Pdd.lo : ℝ) / SR) ≤ Phi_tt t d * Phi_dd t d :=
        mul_le_mul hPtt.1 hPdd.1 (le_of_lt hPdd_lo) (le_of_lt htt_pos)
      exact ⟨htt_pos, hdd_pos, lt_of_le_of_lt htd_sq (lt_of_lt_of_le hdet_int hprod_le)⟩
  | .splitT m l r, tI, dI, hchk, t, d, ht, hd => by
    unfold checkTreeHess at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases htm : t ≤ (m : ℝ) / SR
    · exact checkTreeHess_sound l ⟨tI.lo, m⟩ dI hchk.1 t d ⟨ht.1, htm⟩ hd
    · exact checkTreeHess_sound r ⟨m, tI.hi⟩ dI hchk.2 t d ⟨le_of_not_ge htm, ht.2⟩ hd
  | .splitD m l r, tI, dI, hchk, t, d, ht, hd => by
    unfold checkTreeHess at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases hdm : d ≤ (m : ℝ) / SR
    · exact checkTreeHess_sound l tI ⟨dI.lo, m⟩ hchk.1 t d ht ⟨hd.1, hdm⟩
    · exact checkTreeHess_sound r tI ⟨m, dI.hi⟩ hchk.2 t d ht ⟨le_of_not_ge hdm, hd.2⟩

/-- 接触盒整体验证器：验证 `[tc-h, tc+h] × [0, h]` 上 Hessian 正定且中心泰勒下界严格为正 -/
def checkContactBox (tc h : Int) (htree : CertTreeHess) : Bool :=
  if 0 < h ∧ 2 * h < tc then
    if checkTreeHess htree ⟨tc - h, tc + h⟩ ⟨0, h⟩ then
      match ivPhiDiag tc, ivPhitDiag tc with
      | some phi0, some phit0 =>
        let pen := clDiv (ivAbsMax phit0 * h) S
        decide (0 < phi0.lo - pen)
      | _, _ => false
    else false
  else false

lemma checkContactBox_sound {tc h : Int} {htree : CertTreeHess}
    (hchk : checkContactBox tc h htree = true) :
    ∀ t d : ℝ,
      ((tc - h : Int) : ℝ) / SR ≤ t → t ≤ ((tc + h : Int) : ℝ) / SR →
      0 ≤ d → d ≤ (h : ℝ) / SR →
      0 ≤ Phi_fun t d := by
  unfold checkContactBox at hchk
  split_ifs at hchk with hdom htree_ok
  cases hphi0 : ivPhiDiag tc with
  | none => simp [hphi0] at hchk
  | some phi0 =>
    cases hphit0 : ivPhitDiag tc with
    | none => simp [hphi0, hphit0] at hchk
    | some phit0 =>
      simp only [hphi0, hphit0, decide_eq_true_eq] at hchk
      have htc_pos : 0 < tc := by omega
      have hphi0I := ivPhiDiag_ok htc_pos phi0 hphi0
      have hphit0I := ivPhitDiag_ok htc_pos phit0 hphit0
      intro t d ht_lo ht_hi hd_lo hd_hi
      set t0 : ℝ := (tc : ℝ) / SR
      set dt : ℝ := t - t0
      set hR : ℝ := (h : ℝ) / SR
      have hdt_abs : |dt| ≤ hR := by
        rw [abs_le]
        have hlo' : t0 - hR ≤ t := by
          have := ht_lo; rw [Int.cast_sub, sub_div] at this; exact this
        have hhi' : t ≤ t0 + hR := by
          have := ht_hi; rw [Int.cast_add, add_div] at this; exact this
        exact ⟨by linarith, by linarith⟩
      -- 沿线段 `γ(u) = (t0 + u * dt, u * d)` 应用一维单调导数与中值定理
      set φ : ℝ → ℝ := fun u => Phi_fun (t0 + u * dt) (u * d)
      set φ' : ℝ → ℝ := fun u => dt * Phi_t (t0 + u * dt) (u * d) + d * Phi_d (t0 + u * dt) (u * d)
      set φ'' : ℝ → ℝ := fun u =>
        dt ^ 2 * Phi_tt (t0 + u * dt) (u * d) +
          2 * dt * d * Phi_td (t0 + u * dt) (u * d) +
          d ^ 2 * Phi_dd (t0 + u * dt) (u * d)
      have hmem_seg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (IV.mk (tc - h) (tc + h)).contains (t0 + u * dt) ∧
          (IV.mk 0 h).contains (u * d) ∧
          0 < (t0 + u * dt) - u * d ∧
          0 < (t0 + u * dt) + u * d := by
        intro u hu
        have ht0_in : ((tc - h : Int) : ℝ) / SR ≤ t0 ∧ t0 ≤ ((tc + h : Int) : ℝ) / SR := by
          rw [Int.cast_sub, Int.cast_add, sub_div, add_div]
          have hh0 : 0 ≤ hR := div_nonneg (by exact_mod_cast le_of_lt hdom.1) (le_of_lt SR_pos)
          exact ⟨by linarith, by linarith⟩
        have htu_lo : ((tc - h : Int) : ℝ) / SR ≤ t0 + u * dt := by
          have : t0 + u * dt = (1 - u) * t0 + u * t := by simp only [dt]; ring
          rw [this]
          have h1u : 0 ≤ 1 - u := by linarith [hu.2]
          nlinarith [ht0_in.1, ht_lo, hu.1]
        have htu_hi : t0 + u * dt ≤ ((tc + h : Int) : ℝ) / SR := by
          have : t0 + u * dt = (1 - u) * t0 + u * t := by simp only [dt]; ring
          rw [this]
          have h1u : 0 ≤ 1 - u := by linarith [hu.2]
          nlinarith [ht0_in.2, ht_hi, hu.1]
        have hdu_lo : ((0 : Int) : ℝ) / SR ≤ u * d := by rw [Int.cast_zero, zero_div]; nlinarith [hu.1]
        have hdu_hi : u * d ≤ (h : ℝ) / SR := by nlinarith [hu.1, hu.2, hd_lo, hd_hi]
        have hs_pos : 0 < (t0 + u * dt) - u * d := by
          have h2h : (2 * h : Int) < tc := hdom.2
          have h2hR : 2 * (h : ℝ) < (tc : ℝ) := by exact_mod_cast h2h
          have htc_sub : ((tc - h : Int) : ℝ) / SR - (h : ℝ) / SR = ((tc : ℝ) - 2 * (h : ℝ)) / SR := by
            rw [Int.cast_sub]; ring
          have hdiff_pos : 0 < ((tc : ℝ) - 2 * (h : ℝ)) / SR := div_pos (by linarith) SR_pos
          linarith
        have hσ_pos : 0 < (t0 + u * dt) + u * d := by nlinarith [hu.1, hd_lo, hs_pos]
        exact ⟨⟨htu_lo, htu_hi⟩, ⟨hdu_lo, hdu_hi⟩, hs_pos, hσ_pos⟩
      have hφ_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' u) u := by
        intro u hu
        have ⟨_, _, hs, hσ⟩ := hmem_seg u hu
        exact hasDerivAt_Phi_line t0 dt d u hs hσ
      have hφ'_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' u) u := by
        intro u hu
        have ⟨_, _, hs, hσ⟩ := hmem_seg u hu
        exact hasDerivAt_Phi_line_deriv t0 dt d u hs hσ
      have hφ''_nn : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ φ'' u := by
        intro u hu
        have ⟨ht_in, hd_in, _, _⟩ := hmem_seg u hu
        have ⟨ha, hc, hdet⟩ := checkTreeHess_sound htree ⟨tc - h, tc + h⟩ ⟨0, h⟩ htree_ok
          (t0 + u * dt) (u * d) ht_in hd_in
        -- 二次型非负：`a*x^2 + 2*b*x*y + c*y^2 ≥ 0` 当 `a > 0` 且 `b^2 < a*c`
        set a := Phi_tt (t0 + u * dt) (u * d)
        set b := Phi_td (t0 + u * dt) (u * d)
        set c := Phi_dd (t0 + u * dt) (u * d)
        have hsq : 0 ≤ (a * dt + b * d) ^ 2 + (a * c - b ^ 2) * d ^ 2 := by
          have h1 : 0 ≤ (a * dt + b * d) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (a * c - b ^ 2) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          linarith
        have hid : a * (dt ^ 2 * a + 2 * dt * d * b + d ^ 2 * c) =
            (a * dt + b * d) ^ 2 + (a * c - b ^ 2) * d ^ 2 := by ring
        have hprod_nn : 0 ≤ a * φ'' u := by simpa [φ'', a, b, c, hid] using hsq
        exact nonneg_of_mul_nonneg_right hprod_nn ha
      have hφ'_mono : MonotoneOn φ' (Set.Icc (0 : ℝ) 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        · exact fun u hu => (hφ'_deriv u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hφ'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [(hφ'_deriv u (interior_subset hu)).deriv]
          exact hφ''_nn u (interior_subset hu)
      -- 对 `ψ(u) = φ(u) - φ'(0) * u` 在 `[0, 1]` 应用 1D MVT
      have hφ1_ge : φ 0 + φ' 0 ≤ φ 1 := by
        have hcont : ContinuousOn φ (Set.Icc 0 1) := fun u hu =>
          (hφ_deriv u hu).continuousAt.continuousWithinAt
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' (by norm_num : (0 : ℝ) < 1) hcont
          (fun u hu => hφ_deriv u ⟨le_of_lt hu.1, le_of_lt hu.2⟩)
        have hge : φ' 0 ≤ φ' c := hφ'_mono ⟨le_rfl, by norm_num⟩ ⟨le_of_lt hc.1, le_of_lt hc.2⟩ (le_of_lt hc.1)
        rw [sub_zero, div_one] at hslope
        linarith
      have hφ0_eq : φ 0 = Phi_fun t0 0 := by simp [φ]
      have hφ1_eq : φ 1 = Phi_fun t d := by simp [φ, dt]
      have hφ'0_eq : φ' 0 = dt * Phi_t t0 0 := by simp [φ', Phi_d_zero]
      have hdt_bound : -(hR * ((ivAbsMax phit0 : ℝ) / SR)) ≤ dt * Phi_t t0 0 := by
        have h1 : |dt * Phi_t t0 0| ≤ hR * ((ivAbsMax phit0 : ℝ) / SR) := by
          rw [abs_mul]
          exact mul_le_mul hdt_abs (ivAbsMax_bound hphit0I) (abs_nonneg _)
            (div_nonneg (by exact_mod_cast le_of_lt hdom.1) (le_of_lt SR_pos))
        exact (abs_le.mp h1).1
      have hpen_le : hR * ((ivAbsMax phit0 : ℝ) / SR) ≤ (clDiv (ivAbsMax phit0 * h) S : ℝ) / SR := by
        have hcl := le_clDiv_mul_real (a := ivAbsMax phit0 * h) S_pos_int
        push_cast at hcl
        have hcl' : (ivAbsMax phit0 : ℝ) * (h : ℝ) ≤ SR * (clDiv (ivAbsMax phit0 * h) S : ℝ) := by
          simpa [SR] using hcl
        simp only [hR]
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos SR_pos SR_pos) SR_pos]
        nlinarith [SR_pos]
      have hchkR : (clDiv (ivAbsMax phit0 * h) S : ℝ) / SR < (phi0.lo : ℝ) / SR := by
        have : (clDiv (ivAbsMax phit0 * h) S : ℝ) < (phi0.lo : ℝ) := by exact_mod_cast (by omega : clDiv (ivAbsMax phit0 * h) S < phi0.lo)
        exact div_lt_div_of_pos_right this SR_pos
      linarith [hphi0I.1]

/-! ### 4.5 二维紧区域 `Q = [2^{-11}, 17] × [0, 15/17]` 证书树验证器 -/

inductive CertTree2D where
  | box
  | direct
  | mv (t0 xi0 : Int)
  | splitT (m : Int) (l r : CertTree2D)
  | splitXi (m : Int) (l r : CertTree2D)
  deriving Repr

def checkTree2D (tc h : Int) : CertTree2D → IV → IV → Bool
  | .box, tI, xiI =>
    decide (tc - h ≤ tI.lo ∧ tI.hi ≤ tc + h ∧ 0 ≤ xiI.lo ∧ 0 ≤ tI.lo ∧ clDiv (tI.hi * xiI.hi) S ≤ h)
  | .direct, tI, xiI =>
    match ivF0Direct tI xiI with
    | some fI => decide (0 < fI.lo)
    | none => false
  | .mv t0 xi0, tI, xiI =>
    if 0 < tI.lo ∧ tI.lo ≤ t0 ∧ t0 ≤ tI.hi ∧ 0 ≤ xiI.lo ∧ xiI.lo ≤ xi0 ∧ xi0 ≤ xiI.hi ∧ xiI.hi < S then
      match ivF0Pt t0 xi0, ivF0Grad tI xiI with
      | some f0, some (gt, gxi) =>
        let penT := ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩
        let penXi := ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩
        decide (0 < f0.lo + penT.lo + penXi.lo)
      | _, _ => false
    else false
  | .splitT m l r, tI, xiI =>
    if tI.lo ≤ m ∧ m ≤ tI.hi then
      checkTree2D tc h l ⟨tI.lo, m⟩ xiI && checkTree2D tc h r ⟨m, tI.hi⟩ xiI
    else false
  | .splitXi m l r, tI, xiI =>
    if xiI.lo ≤ m ∧ m ≤ xiI.hi then
      checkTree2D tc h l tI ⟨xiI.lo, m⟩ && checkTree2D tc h r tI ⟨m, xiI.hi⟩
    else false

lemma checkTree2D_sound {tc h : Int}
    (hBox : ∀ t d : ℝ,
      ((tc - h : Int) : ℝ) / SR ≤ t → t ≤ ((tc + h : Int) : ℝ) / SR →
      0 ≤ d → d ≤ (h : ℝ) / SR → 0 ≤ Phi_fun t d) :
    ∀ (tree : CertTree2D) (tI xiI : IV),
      checkTree2D tc h tree tI xiI = true →
      ∀ t ξ : ℝ, tI.contains t → xiI.contains ξ → 0 ≤ F0_coord t ξ
  | .box, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTree2D at hchk
    simp only [decide_eq_true_eq] at hchk
    rcases hchk with ⟨h1, h2, h3, h4, h5⟩
    have ht_lo : ((tc - h : Int) : ℝ) / SR ≤ t :=
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h1) (le_of_lt SR_pos)) ht.1
    have ht_hi : t ≤ ((tc + h : Int) : ℝ) / SR :=
      le_trans ht.2 (div_le_div_of_nonneg_right (by exact_mod_cast h2) (le_of_lt SR_pos))
    have ht0 : 0 ≤ t := le_trans (div_nonneg (by exact_mod_cast h4) (le_of_lt SR_pos)) ht.1
    have hξ0 : 0 ≤ ξ := le_trans (div_nonneg (by exact_mod_cast h3) (le_of_lt SR_pos)) hξ.1
    have hd_lo : 0 ≤ t * ξ := mul_nonneg ht0 hξ0
    have hd_hi : t * ξ ≤ (h : ℝ) / SR := by
      have hprod : t * ξ ≤ ((tI.hi : ℝ) / SR) * ((xiI.hi : ℝ) / SR) :=
        mul_le_mul ht.2 hξ.2 hξ0 (le_trans ht0 ht.2)
      have hcl : ((tI.hi : ℝ) / SR) * ((xiI.hi : ℝ) / SR) ≤ (clDiv (tI.hi * xiI.hi) S : ℝ) / SR := by
        have h1' := le_clDiv_mul_real (a := tI.hi * xiI.hi) S_pos_int
        push_cast at h1'
        have h1'' : (tI.hi : ℝ) * (xiI.hi : ℝ) ≤ SR * (clDiv (tI.hi * xiI.hi) S : ℝ) := by simpa [SR] using h1'
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos SR_pos SR_pos) SR_pos]
        nlinarith [SR_pos]
      have hh : (clDiv (tI.hi * xiI.hi) S : ℝ) / SR ≤ (h : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast h5) (le_of_lt SR_pos)
      exact le_trans hprod (le_trans hcl hh)
    have hres := hBox t (t * ξ) ht_lo ht_hi hd_lo hd_hi
    have heq : Phi_fun t (t * ξ) = F0_coord t ξ := by
      simp only [Phi_fun, F0_coord]
      congr 1 <;> ring
    rwa [heq] at hres
  | .direct, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTree2D at hchk
    cases hf : ivF0Direct tI xiI with
    | none => simp [hf] at hchk
    | some fI =>
      simp only [hf, decide_eq_true_eq] at hchk
      have hfI := ivF0Direct_ok ht hξ fI hf
      have hpos : (0 : ℝ) < (fI.lo : ℝ) / SR := div_pos (by exact_mod_cast hchk) SR_pos
      linarith [hfI.1]
  | .mv t0 xi0, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTree2D at hchk
    split_ifs at hchk with hdom
    rcases hdom with ⟨ht_pos, ht0_lo, ht0_hi, hxi_nn, hxi0_lo, hxi0_hi, hxi_lt1⟩
    cases hf0 : ivF0Pt t0 xi0 with
    | none => simp [hf0] at hchk
    | some f0 =>
      cases hgrad : ivF0Grad tI xiI with
      | none => simp [hf0, hgrad] at hchk
      | some gr =>
        rcases gr with ⟨gt, gxi⟩
        simp only [hf0, hgrad, decide_eq_true_eq] at hchk
        have hf0I := ivF0Pt_ok t0 xi0 f0 hf0
        set t0R : ℝ := (t0 : ℝ) / SR
        set xi0R : ℝ := (xi0 : ℝ) / SR
        have ht0_in : tI.contains t0R :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast ht0_lo) (le_of_lt SR_pos),
           div_le_div_of_nonneg_right (by exact_mod_cast ht0_hi) (le_of_lt SR_pos)⟩
        have hxi0_in : xiI.contains xi0R :=
          ⟨div_le_div_of_nonneg_right (by exact_mod_cast hxi0_lo) (le_of_lt SR_pos),
           div_le_div_of_nonneg_right (by exact_mod_cast hxi0_hi) (le_of_lt SR_pos)⟩
        have hpos_all : ∀ u v : ℝ, tI.contains u → xiI.contains v →
            0 < u * (1 - v) ∧ 0 < u * (1 + v) := by
          intro u v hu hv
          have hu0 : 0 < u := lt_of_lt_of_le (div_pos (by exact_mod_cast ht_pos) SR_pos) hu.1
          have hv0 : 0 ≤ v := le_trans (div_nonneg (by exact_mod_cast hxi_nn) (le_of_lt SR_pos)) hv.1
          have hv1 : v < 1 := lt_of_le_of_lt hv.2 (by rw [div_lt_one SR_pos]; unfold SR; exact_mod_cast hxi_lt1)
          exact ⟨mul_pos hu0 (by linarith), mul_pos hu0 (by linarith)⟩
        -- 1D MVT 沿 `t` 方向：`F0_coord t ξ - F0_coord t0R ξ ∈ penT`
        have hdiff_t : ((ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩).lo : ℝ) / SR ≤
            F0_coord t ξ - F0_coord t0R ξ := by
          have hdt_in : (IV.mk (tI.lo - t0) (tI.hi - t0)).contains (t - t0R) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rcases lt_trichotomy t0R t with hlt | heq | hgt
          · have hcont : ContinuousOn (fun u => F0_coord u ξ) (Set.Icc t0R t) := fun u hu => by
              have hu_in : tI.contains u := ⟨le_trans ht0_in.1 hu.1, le_trans hu.2 ht.2⟩
              have ⟨hs, hσ⟩ := hpos_all u ξ hu_in hξ
              exact (hasDerivAt_F0_coord_t hs hσ).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F0_coord u ξ)
              (fun u => F0_coord_dt u ξ) hlt hcont (fun u hu => by
                have hu_in : tI.contains u := ⟨le_trans ht0_in.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) ht.2⟩
                have ⟨hs, hσ⟩ := hpos_all u ξ hu_in hξ
                exact hasDerivAt_F0_coord_t hs hσ)
            have hc_in : tI.contains c := ⟨le_trans ht0_in.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht.2⟩
            have hgc := (ivF0Grad_ok hc_in hξ hgrad).1
            have hmul := ivMul_contains hgc hdt_in
            have hrew : F0_coord t ξ - F0_coord t0R ξ = F0_coord_dt c ξ * (t - t0R) := by
              rw [hslope, div_mul_cancel₀ _ (by linarith)]
            rw [hrew]; exact hmul.1
          · rw [heq, sub_self]
            have h0_in : (IV.mk (tI.lo - t0) (tI.hi - t0)).contains (0 : ℝ) := by
              simpa [heq] using hdt_in
            have hgt0 := (ivF0Grad_ok ht hξ hgrad).1
            simpa using (ivMul_contains hgt0 h0_in).1
          · have hcont : ContinuousOn (fun u => F0_coord u ξ) (Set.Icc t t0R) := fun u hu => by
              have hu_in : tI.contains u := ⟨le_trans ht.1 hu.1, le_trans hu.2 ht0_in.2⟩
              have ⟨hs, hσ⟩ := hpos_all u ξ hu_in hξ
              exact (hasDerivAt_F0_coord_t hs hσ).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F0_coord u ξ)
              (fun u => F0_coord_dt u ξ) hgt hcont (fun u hu => by
                have hu_in : tI.contains u := ⟨le_trans ht.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) ht0_in.2⟩
                have ⟨hs, hσ⟩ := hpos_all u ξ hu_in hξ
                exact hasDerivAt_F0_coord_t hs hσ)
            have hc_in : tI.contains c := ⟨le_trans ht.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht0_in.2⟩
            have hgc := (ivF0Grad_ok hc_in hξ hgrad).1
            have hmul := ivMul_contains hgc hdt_in
            have hrew : F0_coord t ξ - F0_coord t0R ξ = F0_coord_dt c ξ * (t - t0R) := by
              have h1 : F0_coord t0R ξ - F0_coord t ξ = F0_coord_dt c ξ * (t0R - t) := by
                rw [hslope, div_mul_cancel₀ _ (by linarith)]
              linarith
            rw [hrew]; exact hmul.1
        -- 1D MVT 沿 `ξ` 方向：`F0_coord t0R ξ - F0_coord t0R xi0R ∈ penXi`
        have hdiff_xi : ((ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩).lo : ℝ) / SR ≤
            F0_coord t0R ξ - F0_coord t0R xi0R := by
          have hdxi_in : (IV.mk (xiI.lo - xi0) (xiI.hi - xi0)).contains (ξ - xi0R) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
          rcases lt_trichotomy xi0R ξ with hlt | heq | hgt
          · have hcont : ContinuousOn (fun v => F0_coord t0R v) (Set.Icc xi0R ξ) := fun v hv => by
              have hv_in : xiI.contains v := ⟨le_trans hxi0_in.1 hv.1, le_trans hv.2 hξ.2⟩
              have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in hv_in
              exact (hasDerivAt_F0_coord_xi hs hσ).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => F0_coord t0R v)
              (fun v => F0_coord_dxi t0R v) hlt hcont (fun v hv => by
                have hv_in : xiI.contains v := ⟨le_trans hxi0_in.1 (le_of_lt hv.1), le_trans (le_of_lt hv.2) hξ.2⟩
                have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in hv_in
                exact hasDerivAt_F0_coord_xi hs hσ)
            have hc_in : xiI.contains c := ⟨le_trans hxi0_in.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hξ.2⟩
            have hgc := (ivF0Grad_ok ht0_in hc_in hgrad).2
            have hmul := ivMul_contains hgc hdxi_in
            have hrew : F0_coord t0R ξ - F0_coord t0R xi0R = F0_coord_dxi t0R c * (ξ - xi0R) := by
              rw [hslope, div_mul_cancel₀ _ (by linarith)]
            rw [hrew]; exact hmul.1
          · rw [heq, sub_self]
            have h0_in : (IV.mk (xiI.lo - xi0) (xiI.hi - xi0)).contains (0 : ℝ) := by
              simpa [heq] using hdxi_in
            have hgxi0 := (ivF0Grad_ok ht0_in hξ hgrad).2
            simpa using (ivMul_contains hgxi0 h0_in).1
          · have hcont : ContinuousOn (fun v => F0_coord t0R v) (Set.Icc ξ xi0R) := fun v hv => by
              have hv_in : xiI.contains v := ⟨le_trans hξ.1 hv.1, le_trans hv.2 hxi0_in.2⟩
              have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in hv_in
              exact (hasDerivAt_F0_coord_xi hs hσ).continuousAt.continuousWithinAt
            obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => F0_coord t0R v)
              (fun v => F0_coord_dxi t0R v) hgt hcont (fun v hv => by
                have hv_in : xiI.contains v := ⟨le_trans hξ.1 (le_of_lt hv.1), le_trans (le_of_lt hv.2) hxi0_in.2⟩
                have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in hv_in
                exact hasDerivAt_F0_coord_xi hs hσ)
            have hc_in : xiI.contains c := ⟨le_trans hξ.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hxi0_in.2⟩
            have hgc := (ivF0Grad_ok ht0_in hc_in hgrad).2
            have hmul := ivMul_contains hgc hdxi_in
            have hrew : F0_coord t0R ξ - F0_coord t0R xi0R = F0_coord_dxi t0R c * (ξ - xi0R) := by
              have h1 : F0_coord t0R xi0R - F0_coord t0R ξ = F0_coord_dxi t0R c * (xi0R - ξ) := by
                rw [hslope, div_mul_cancel₀ _ (by linarith)]
              linarith
            rw [hrew]; exact hmul.1
        have hsum_pos : (0 : ℝ) < ((f0.lo + (ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩).lo +
            (ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩).lo : Int) : ℝ) / SR :=
          div_pos (by exact_mod_cast hchk) SR_pos
        push_cast at hsum_pos
        rw [add_div, add_div] at hsum_pos
        linarith [hf0I.1]
  | .splitT m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTree2D at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases htm : t ≤ (m : ℝ) / SR
    · exact checkTree2D_sound hBox l ⟨tI.lo, m⟩ xiI hchk.1 t ξ ⟨ht.1, htm⟩ hξ
    · exact checkTree2D_sound hBox r ⟨m, tI.hi⟩ xiI hchk.2 t ξ ⟨le_of_not_ge htm, ht.2⟩ hξ
  | .splitXi m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTree2D at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases hxim : ξ ≤ (m : ℝ) / SR
    · exact checkTree2D_sound hBox l tI ⟨xiI.lo, m⟩ hchk.1 t ξ ht ⟨hξ.1, hxim⟩
    · exact checkTree2D_sound hBox r tI ⟨m, xiI.hi⟩ hchk.2 t ξ ht ⟨le_of_not_ge hxim, hξ.2⟩

end IntervalCert
end Proposal4_UnionClosed
