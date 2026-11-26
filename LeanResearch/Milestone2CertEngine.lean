import LeanResearch.IntervalCert
import LeanResearch.Milestone2Analytic

/-!
# Milestone 2 (`target_uc_03830`: $c_{\mathrm{UC}} \ge 383/1000$) 纯内核数值证书引擎

本文件完全复用 `LeanResearch.IntervalCert` 的 `S = 2^56` 纯内核定点区间算术与
`LeanResearch.Milestone2Analytic` 的解析归约与一阶偏导引理，实现 Milestone 2 所需的全部
纯内核验证器与完备性（soundness）定理（零 `sorry`、零 `admit`、零 `axiom`、零 `native_decide`）：
1. Milestone 2 精确有理常量的 1-ULP 预求值定点区间常量；
2. 一维单调网格验证器 `checkGridG24` 及 `checkGridG24_sound`（验证 `9 * G(v) ≤ G(24 * v)`）；
3. 共享 `expPt(-u)` 与端点 `ivLog` 的打包求值器 `valBundleIV` / `gradBundleIV`（较逐项重复调用
   减少约 2.5 倍超越函数计算）；
4. `F_A_coord` 与 `F_B_coord` 的直接/单点/梯度区间包络 `ivFADirect`、`ivFAPt`、`ivFAGrad`、
   `ivFBDirect`、`ivFBPt`、`ivFBGrad`；
5. 二维一阶中值证书树验证器 `checkTreeA` / `checkTreeB` 与 `checkTreeA_sound` / `checkTreeB_sound`
   （无需 Hessian 证书）。
-/

set_option linter.style.longLine false

namespace Proposal4_UnionClosed
open IntervalCert

/-! ## 1. 辅助引理与 Milestone 2 定点区间常量 -/

private lemma div_le_clDiv_S_m2 {p q : Int} (hq : 0 < q) :
    (p : ℝ) / (q : ℝ) ≤ (clDiv (p * S) q : ℝ) / SR := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [div_le_div_iff₀ hqR SR_pos]
  have h := le_clDiv_mul_real (a := p * S) hq
  push_cast at h
  have : (p : ℝ) * SR ≤ (q : ℝ) * (clDiv (p * S) q : ℝ) := by simpa [SR] using h
  linarith

private lemma one_IV_contains : (IV.mk S S).contains (1 : ℝ) := by
  unfold IV.contains; dsimp only
  rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
  exact ⟨le_rfl, le_rfl⟩

private lemma one_sub_contains {a : IV} {x : ℝ} (hx : a.contains x) :
    (IV.mk (S - a.hi) (S - a.lo)).contains (1 - x) := by
  unfold IV.contains; dsimp only; push_cast
  rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
  exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

private lemma one_add_contains {a : IV} {x : ℝ} (hx : a.contains x) :
    (IV.mk (S + a.lo) (S + a.hi)).contains (1 + x) := by
  unfold IV.contains; dsimp only; push_cast
  rw [add_div, add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private lemma two_mul_contains {a : IV} {x : ℝ} (hx : a.contains x) :
    (IV.mk (2 * a.lo) (2 * a.hi)).contains (2 * x) := by
  unfold IV.contains; dsimp only; push_cast
  rw [mul_div_assoc, mul_div_assoc]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- 预求值的 1-ULP 定点常量（直接以整数字面量参与内核归约，避免重复整除） -/
def TAU0_M2 : IV := ⟨35763643087302902, 35763643087302903⟩
def W0_M2 : IV := ⟨58928700404217466, 58928700404217467⟩
def W4_M2 : IV := ⟨13128893633710469, 13128893633710470⟩
def C_A : IV := ⟨58394096121449202, 58394096121449203⟩
def C_HI : IV := ⟨58925775865304487, 58925775865304488⟩
def C_LO : IV := ⟨57811627652789361, 57811627652789362⟩
def MU_2M : IV := ⟨1080279975447055, 1080279975447056⟩
def TWO_SSTAR : IV := ⟨95505135137869686, 95505135137869687⟩

private lemma TAU0_M2_eq : TAU0_M2 = TAU0 := by decide
private lemma W0_M2_eq : W0_M2 = ivRat 4089 5000 := by decide
private lemma W4_M2_eq : W4_M2 = ivRat 911 5000 := by decide
private lemma C_A_eq : C_A = ivRat 100001 123400 := by decide
private lemma C_HI_eq : C_HI = ivRat 201823023343 246800000000 := by decide
private lemma C_LO_eq : C_LO = ivRat 198007023343 246800000000 := by decide
private lemma MU_2M_eq : MU_2M = ivRat 37 2468 := by decide
private lemma TWO_SSTAR_eq : TWO_SSTAR = ivRat 6627 5000 := by decide

lemma TAU0_M2_contains : TAU0_M2.contains tau0 := by
  rw [TAU0_M2_eq]; exact TAU0_contains

lemma W0_M2_contains : W0_M2.contains w0_m2 := by
  rw [W0_M2_eq]
  simpa [w0_m2] using ivRat_contains (num := 4089) (den := 5000) (by decide)

lemma W4_M2_contains : W4_M2.contains w4_m2 := by
  rw [W4_M2_eq]
  simpa [w4_m2] using ivRat_contains (num := 911) (den := 5000) (by decide)

lemma C_A_contains : C_A.contains c_A := by
  rw [C_A_eq]
  have h : c_A = (100001 : ℝ) / 123400 := by
    unfold c_A gamma_m2 m_target; norm_num
  rw [h]
  simpa using ivRat_contains (num := 100001) (den := 123400) (by decide)

lemma C_HI_contains : C_HI.contains c_hi := by
  rw [C_HI_eq]
  have h : c_hi = (201823023343 : ℝ) / 246800000000 := by
    unfold c_hi gamma_m2 lam_m2 m0 s_star m_target; norm_num
  rw [h]
  simpa using ivRat_contains (num := 201823023343) (den := 246800000000) (by decide)

lemma C_LO_contains : C_LO.contains c_lo := by
  rw [C_LO_eq]
  have h : c_lo = (198007023343 : ℝ) / 246800000000 := by
    unfold c_lo gamma_m2 lam_m2 m0 s_star m_target; norm_num
  rw [h]
  simpa using ivRat_contains (num := 198007023343) (den := 246800000000) (by decide)

lemma MU_2M_contains : MU_2M.contains (mu_m2 / (2 * m_target)) := by
  rw [MU_2M_eq]
  have h : mu_m2 / (2 * m_target) = (37 : ℝ) / 2468 := by
    unfold mu_m2 m_target; norm_num
  rw [h]
  simpa using ivRat_contains (num := 37) (den := 2468) (by decide)

lemma TWO_SSTAR_contains : TWO_SSTAR.contains (2 * s_star) := by
  rw [TWO_SSTAR_eq]
  have h : 2 * s_star = (6627 : ℝ) / 5000 := by
    unfold s_star; norm_num
  rw [h]
  simpa using ivRat_contains (num := 6627) (den := 5000) (by decide)

/-! ## 2. 一维单调网格验证器 `checkGridG24` (`9 * G(v) ≤ G(24 * v)`) -/

/-- 一维单调网格验证器：`G_fun (24 * v) ≥ 9 * G_fun v`（利用 `G_fun` 严格递增） -/
def checkGridG24 : Int → Int → List Int → Bool
  | u, b, [] =>
    if 0 < u ∧ u ≤ b then
      match GPt (24 * u), GPt b with
      | some g24I, some gI => decide (9 * gI.hi ≤ g24I.lo)
      | _, _ => false
    else false
  | u, b, v :: rest =>
    if 0 < u ∧ u ≤ v then
      match GPt (24 * u), GPt v with
      | some g24I, some gI =>
        if 9 * gI.hi ≤ g24I.lo then checkGridG24 v b rest else false
      | _, _ => false
    else false

private lemma stepG24_sound {u v : Int} (hu : 0 < u)
    {g24I gI : IV} (hg24 : GPt (24 * u) = some g24I) (hg : GPt v = some gI)
    (hineq : 9 * gI.hi ≤ g24I.lo) {x : ℝ} (hlo : (u : ℝ) / SR ≤ x) (hhi : x ≤ (v : ℝ) / SR) :
    9 * G_fun x ≤ G_fun (24 * x) := by
  have huR : (0 : ℝ) ≤ (u : ℝ) / SR := le_of_lt (div_pos (by exact_mod_cast hu) SR_pos)
  have hx0 : 0 ≤ x := le_trans huR hlo
  have hv0 : (0 : ℝ) ≤ (v : ℝ) / SR := le_trans hx0 hhi
  have hg24I : g24I.contains (G_fun (24 * ((u : ℝ) / SR))) := by
    have h := GPt_ok (24 * u) g24I hg24
    push_cast at h; rw [mul_div_assoc] at h; exact h
  have hgI := GPt_ok v gI hg
  have hG24mono : G_fun (24 * ((u : ℝ) / SR)) ≤ G_fun (24 * x) :=
    G_fun_strictMonoOn.monotoneOn
      (show (0 : ℝ) ≤ 24 * ((u : ℝ) / SR) by linarith)
      (show (0 : ℝ) ≤ 24 * x by linarith) (by linarith)
  have hGmono : G_fun x ≤ G_fun ((v : ℝ) / SR) :=
    G_fun_strictMonoOn.monotoneOn hx0 hv0 hhi
  have hineqR : 9 * (gI.hi : ℝ) ≤ (g24I.lo : ℝ) := by exact_mod_cast hineq
  have hdiv : 9 * ((gI.hi : ℝ) / SR) ≤ (g24I.lo : ℝ) / SR := by
    have h1 := div_le_div_of_nonneg_right hineqR (le_of_lt SR_pos)
    linarith [show 9 * (gI.hi : ℝ) / SR = 9 * ((gI.hi : ℝ) / SR) by ring]
  linarith [hg24I.1, hgI.2]

theorem checkGridG24_sound : ∀ (rest : List Int) (u b : Int),
    checkGridG24 u b rest = true →
    ∀ x : ℝ, (u : ℝ) / SR ≤ x → x ≤ (b : ℝ) / SR →
      9 * G_fun x ≤ G_fun (24 * x)
  | [], u, b, hchk, x, hlo, hhi => by
    unfold checkGridG24 at hchk
    split_ifs at hchk with hdom
    cases hg24 : GPt (24 * u) with
    | none => simp [hg24] at hchk
    | some g24I =>
      cases hg : GPt b with
      | none => simp [hg24, hg] at hchk
      | some gI =>
        simp only [hg24, hg, decide_eq_true_eq] at hchk
        exact stepG24_sound hdom.1 hg24 hg hchk hlo hhi
  | v :: rest, u, b, hchk, x, hlo, hhi => by
    unfold checkGridG24 at hchk
    split_ifs at hchk with hdom
    cases hg24 : GPt (24 * u) with
    | none => simp [hg24] at hchk
    | some g24I =>
      cases hg : GPt v with
      | none => simp [hg24, hg] at hchk
      | some gI =>
        simp only [hg24, hg] at hchk
        split_ifs at hchk with hineq
        by_cases hxv : x ≤ (v : ℝ) / SR
        · exact stepG24_sound hdom.1 hg24 hg hineq hlo hxv
        · push Not at hxv
          exact checkGridG24_sound rest v b hchk x (le_of_lt hxv) hhi

/-! ## 3. 共享 `exp(-u)` 与端点 `log` 的高速打包求值器 -/

/-- 给定 `xI` 包含 `exp(-u / S)`，计算 `G_fun (u / S)` 的包络 -/
def GPtOfX (u : Int) (xI : IV) : Option IV :=
  if u ≤ 0 then none
  else if 12 * S ≤ u then
    some ⟨u + S - xI.hi, u + S⟩
  else
    match ivDivPos ⟨S, S⟩ xI, ivLog ⟨S - xI.hi, S - xI.lo⟩ with
    | some eu, some lom =>
      some (ivAdd (ivPt u) (ivMul ⟨eu.lo - S, eu.hi - S⟩ (ivNeg lom)))
    | _, _ => none

private lemma GPtOfX_ok {u : Int} {xI : IV}
    (hxI : xI.contains (Real.exp (-((u : ℝ) / SR)))) :
    OIVOk (GPtOfX u xI) (G_fun ((u : ℝ) / SR)) := by
  unfold GPtOfX
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    have hupos : (0 : ℝ) < (u : ℝ) / SR :=
      div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    by_cases hbig : 12 * S ≤ u
    · simp only [hbig, ↓reduceIte]
      apply OIVOk_some
      have hGlt := G_fun_lt_add_one hupos
      have hGge : (u : ℝ) / SR + 1 - Real.exp (-((u : ℝ) / SR)) ≤ G_fun ((u : ℝ) / SR) := by
        rw [G_fun_formula]
        set x := Real.exp (-((u : ℝ) / SR))
        have hx1 : 0 < 1 - x := by
          linarith [Real.exp_lt_one_iff.mpr (show -((u : ℝ) / SR) < 0 by linarith)]
        have hlog : Real.log (1 - x) ≤ -x := by linarith [Real.log_le_sub_one_of_pos hx1]
        have heu1 : 0 ≤ Real.exp ((u : ℝ) / SR) - 1 := by
          linarith [Real.one_lt_exp_iff.mpr hupos]
        have hmul : Real.exp ((u : ℝ) / SR) * x = 1 := by
          simp only [x]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      unfold IV.contains; dsimp only; push_cast
      rw [sub_div, add_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
      exact ⟨by linarith [hxI.2], by linarith⟩
    · simp only [hbig, ↓reduceIte]
      have hom := one_sub_contains hxI
      cases heu : ivDivPos ⟨S, S⟩ xI with
      | none => exact OIVOk_none _
      | some eu =>
        cases hlom : ivLog ⟨S - xI.hi, S - xI.lo⟩ with
        | none => exact OIVOk_none _
        | some lom =>
          apply OIVOk_some
          have heuI : eu.contains (Real.exp ((u : ℝ) / SR)) := by
            have h := ivDivPos_ok one_IV_contains hxI eu heu
            have hinv : 1 / Real.exp (-((u : ℝ) / SR)) = Real.exp ((u : ℝ) / SR) := by
              rw [Real.exp_neg, one_div, inv_inv]
            rwa [hinv] at h
          have hlomI := ivLog_ok hom lom hlom
          have heum1 : (IV.mk (eu.lo - S) (eu.hi - S)).contains (Real.exp ((u : ℝ) / SR) - 1) := by
            unfold IV.contains; dsimp only; push_cast
            rw [sub_div, sub_div, show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
            exact ⟨by linarith [heuI.1], by linarith [heuI.2]⟩
          have hres := ivAdd_contains (ivPt_contains u) (ivMul_contains heum1 (ivNeg_contains hlomI))
          have hform : (u : ℝ) / SR +
              (Real.exp ((u : ℝ) / SR) - 1) * (-Real.log (1 - Real.exp (-((u : ℝ) / SR)))) =
              G_fun ((u : ℝ) / SR) := by rw [G_fun_formula]; ring
          rwa [hform] at hres

/-- 给定 `xI` 包含 `exp(-u / S)`，计算 `G_fun_deriv (u / S)` 的包络 -/
def GpPtOfX (u : Int) (xI : IV) : Option IV :=
  if u ≤ 0 then none
  else if 12 * S ≤ u then
    let omLo := S - xI.hi
    if 0 < omLo then some ⟨S, clDiv (S * S) omLo⟩ else none
  else
    match ivDivPos ⟨S, S⟩ xI, ivLog ⟨S - xI.hi, S - xI.lo⟩ with
    | some eu, some lom => some (ivMul eu (ivNeg lom))
    | _, _ => none

private lemma GpPtOfX_ok {u : Int} {xI : IV}
    (hxI : xI.contains (Real.exp (-((u : ℝ) / SR)))) :
    OIVOk (GpPtOfX u xI) (G_fun_deriv ((u : ℝ) / SR)) := by
  unfold GpPtOfX
  by_cases hu0 : u ≤ 0
  · simp only [hu0, ↓reduceIte]; exact OIVOk_none _
  · simp only [hu0, ↓reduceIte]
    have hupos : (0 : ℝ) < (u : ℝ) / SR :=
      div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    by_cases hbig : 12 * S ≤ u
    · simp only [hbig, ↓reduceIte]
      by_cases hom : 0 < S - xI.hi
      · simp only [hom, ↓reduceIte]
        apply OIVOk_some
        have hgt1 := G_fun_deriv_gt_one hupos
        have hle_inv : G_fun_deriv ((u : ℝ) / SR) ≤ 1 / (1 - Real.exp (-((u : ℝ) / SR))) := by
          set x := Real.exp (-((u : ℝ) / SR))
          have h1x : 0 < 1 - x := by
            linarith [Real.exp_lt_one_iff.mpr (show -((u : ℝ) / SR) < 0 by linarith)]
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
        have hcl := div_le_clDiv_S_m2 (p := S) (q := S - xI.hi) hom
        rw [Int.cast_sub] at hcl
        unfold IV.contains; dsimp only
        rw [show (S : ℝ) / SR = 1 by unfold SR; exact div_self SR_ne_zero]
        exact ⟨le_of_lt hgt1, le_trans hle_inv (le_trans hinv_le hcl)⟩
      · simp only [hom, ↓reduceIte]; exact OIVOk_none _
    · simp only [hbig, ↓reduceIte]
      have hom := one_sub_contains hxI
      cases heu : ivDivPos ⟨S, S⟩ xI with
      | none => exact OIVOk_none _
      | some eu =>
        cases hlom : ivLog ⟨S - xI.hi, S - xI.lo⟩ with
        | none => exact OIVOk_none _
        | some lom =>
          apply OIVOk_some
          have heuI : eu.contains (Real.exp ((u : ℝ) / SR)) := by
            have h := ivDivPos_ok one_IV_contains hxI eu heu
            have hinv : 1 / Real.exp (-((u : ℝ) / SR)) = Real.exp ((u : ℝ) / SR) := by
              rw [Real.exp_neg, one_div, inv_inv]
            rwa [hinv] at h
          have hlomI := ivLog_ok hom lom hlom
          have hres := ivMul_contains heuI (ivNeg_contains hlomI)
          have heq : Real.exp ((u : ℝ) / SR) * (-Real.log (1 - Real.exp (-((u : ℝ) / SR)))) =
              G_fun_deriv ((u : ℝ) / SR) := by simp [G_fun_deriv]
          rwa [heq] at hres

/-- 单端点 `W0` 完整缓存结果，供 `ivW0` 与 `ivW0p` 共享 `wf`/`q`/`log wf`/`e^{2u}`/`log(1-q)` -/
structure W0EndRes where
  w : IV
  wf : IV
  q : IV
  lwf : IV
  lowData : Option (IV × IV)

/-- 给定 `xI` 包含 `exp(-u / S)`，一次计算端点 `W0` 及导数所需的全部中间量 -/
def W0EndOfX (u : Int) (xI : IV) : Option W0EndRes :=
  if u ≤ 0 then none
  else
    let omx : IV := ⟨S - xI.hi, S - xI.lo⟩
    let wf := ivAdd ⟨S, S⟩ (ivMul TAU0_M2 (ivMul omx omx))
    match ivLog wf, ivGTuned xI with
    | some lwf, some qI =>
      let term1 := ivMul wf (ivSub ⟨2 * u, 2 * u⟩ lwf)
      let omq : IV := ⟨S - qI.hi, S - qI.lo⟩
      if 8 * S ≤ u then
        if 0 ≤ wf.lo ∧ 0 ≤ omq.lo then
          some ⟨ivAdd term1 ⟨flDiv (wf.lo * omq.lo) S, wf.hi⟩, wf, qI, lwf, none⟩
        else none
      else
        match ivDivPos ⟨S, S⟩ (ivMul xI xI), ivLog omq with
        | some e2u, some lomq =>
          some ⟨ivAdd term1 (ivMul (ivMul e2u omq) (ivNeg lomq)), wf, qI, lwf, some (e2u, lomq)⟩
        | _, _ => none
    | _, _ => none

private lemma W0EndOfX_ok {u : Int} {xI : IV} {res : W0EndRes}
    (hxI : xI.contains (Real.exp (-((u : ℝ) / SR))))
    (h : W0EndOfX u xI = some res) :
    let uR := (u : ℝ) / SR
    let x := Real.exp (-uR)
    let wfR := 1 + tau0 * (1 - x) ^ 2
    let q := gTuned x
    res.w.contains (W0_fun uR) ∧
    res.wf.contains wfR ∧
    res.q.contains q ∧
    res.lwf.contains (Real.log wfR) ∧
    (∀ e2u lomq, res.lowData = some (e2u, lomq) →
      e2u.contains (Real.exp (2 * uR)) ∧ lomq.contains (Real.log (1 - q))) := by
  dsimp only
  set uR : ℝ := (u : ℝ) / SR
  set x : ℝ := Real.exp (-uR)
  set wfR : ℝ := 1 + tau0 * (1 - x) ^ 2
  set q : ℝ := gTuned x
  unfold W0EndOfX at h
  by_cases hu0 : u ≤ 0
  · simp [hu0] at h
  · simp only [hu0, ↓reduceIte] at h
    have hupos : 0 < uR := div_pos (by exact_mod_cast (by omega : (0 : Int) < u)) SR_pos
    have homx : (IV.mk (S - xI.hi) (S - xI.lo)).contains (1 - x) := one_sub_contains hxI
    set wf := ivAdd ⟨S, S⟩ (ivMul TAU0_M2 (ivMul ⟨S - xI.hi, S - xI.lo⟩ ⟨S - xI.hi, S - xI.lo⟩))
    have hwfI : wf.contains wfR := by
      have h1 := ivAdd_contains one_IV_contains
        (ivMul_contains TAU0_M2_contains (ivMul_contains homx homx))
      simpa [wf, wfR, sq] using h1
    cases hlwf : ivLog wf with
    | none => simp [wf, hlwf] at h
    | some lwf =>
      cases hq : ivGTuned xI with
      | none => simp [wf, hlwf, hq] at h
      | some qI =>
        simp only [wf, hlwf, hq] at h
        have hlwfI := ivLog_ok hwfI lwf hlwf
        have hqI := ivGTuned_ok hxI qI hq
        have h2uI : (IV.mk (2 * u) (2 * u)).contains (2 * uR) := by
          unfold IV.contains; dsimp only; push_cast
          rw [mul_div_assoc]; exact ⟨le_rfl, le_rfl⟩
        have ht1I : (ivMul wf (ivSub ⟨2 * u, 2 * u⟩ lwf)).contains (wfR * (2 * uR - Real.log wfR)) :=
          ivMul_contains hwfI (ivSub_contains h2uI hlwfI)
        have homq : (IV.mk (S - qI.hi) (S - qI.lo)).contains (1 - q) := one_sub_contains hqI
        by_cases hbig : 8 * S ≤ u
        · simp only [hbig, ↓reduceIte] at h
          split_ifs at h with hnn
          simp only [Option.some.injEq] at h
          subst h
          have hnn' : 0 ≤ wf.lo ∧ 0 ≤ S - qI.hi := hnn
          refine ⟨?_, hwfI, hqI, hlwfI, by intro _ _ hno; cases hno⟩
          rw [W0_fun_formula uR]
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
            linarith [show Real.exp (2 * uR) * (1 - q) * q = wfR * (1 - q) by
              linear_combination (1 - q) * he2q]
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
            have hwf0 : (0 : ℝ) ≤ (wf.lo : ℝ) / SR :=
              div_nonneg (by exact_mod_cast hnn'.1) (le_of_lt SR_pos)
            have homq0 : (0 : ℝ) ≤ ((S - qI.hi : Int) : ℝ) / SR :=
              div_nonneg (by exact_mod_cast hnn'.2) (le_of_lt SR_pos)
            have hprod : ((wf.lo : ℝ) / SR) * (((S - qI.hi : Int) : ℝ) / SR) ≤ wfR * (1 - q) :=
              mul_le_mul hwfI.1 homq.1 homq0 (le_trans hwf0 hwfI.1)
            have hfl : (flDiv (wf.lo * (S - qI.hi)) S : ℝ) / SR ≤
                ((wf.lo : ℝ) / SR) * (((S - qI.hi : Int) : ℝ) / SR) := by
              have h1 := flDiv_mul_le_real (a := wf.lo * (S - qI.hi)) S_pos_int
              push_cast at h1
              rw [div_mul_div_comm, div_le_div_iff₀ SR_pos (mul_pos SR_pos SR_pos)]
              have h1' : SR * (flDiv (wf.lo * (S - qI.hi)) S : ℝ) ≤
                  (wf.lo : ℝ) * ((S : ℝ) - (qI.hi : ℝ)) := by simpa [SR] using h1
              rw [Int.cast_sub]; nlinarith [SR_pos]
            exact ⟨le_trans hfl (le_trans hprod ht2_lo), le_trans ht2_hi hwfI.2⟩
          exact ivAdd_contains ht1I ht2I
        · simp only [hbig, ↓reduceIte] at h
          cases he2u : ivDivPos ⟨S, S⟩ (ivMul xI xI) with
          | none => simp [he2u] at h
          | some e2u =>
            cases hlomq : ivLog ⟨S - qI.hi, S - qI.lo⟩ with
            | none => simp [he2u, hlomq] at h
            | some lomq =>
              simp only [he2u, hlomq, Option.some.injEq] at h
              subst h
              have he2uI : e2u.contains (Real.exp (2 * uR)) := by
                have h1 := ivDivPos_ok one_IV_contains (ivMul_contains hxI hxI) e2u he2u
                have hinv : 1 / (x * x) = Real.exp (2 * uR) := by
                  simp only [x, ← Real.exp_add]
                  rw [show -uR + -uR = -(2 * uR) by ring, Real.exp_neg, one_div, inv_inv]
                rwa [hinv] at h1
              have hlomqI := ivLog_ok homq lomq hlomq
              refine ⟨?_, hwfI, hqI, hlwfI, ?_⟩
              · rw [W0_fun_formula uR]
                exact ivAdd_contains ht1I (ivMul_contains (ivMul_contains he2uI homq) (ivNeg_contains hlomqI))
              · intro e2u' lomq' hpair
                simp only [Option.some.injEq, Prod.mk.injEq] at hpair
                rcases hpair with ⟨rfl, rfl⟩
                exact ⟨he2uI, hlomqI⟩

/-- 共享 `expPt` 的值打包求值器：同时返回 `(G(uI), W0(uI), exp(-uI))`（支持单点短路） -/
def valBundleIV (uI : IV) : Option (IV × IV × IV) :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    if uI.lo = uI.hi then
      match expPt (-uI.lo) with
      | none => none
      | some x =>
        match GPtOfX uI.lo x, W0EndOfX uI.lo x with
        | some g, some wres => some (g, wres.w, x)
        | _, _ => none
    else
      match expPt (-uI.lo), expPt (-uI.hi) with
      | some xLo, some xHi =>
        match GPtOfX uI.lo xLo, GPtOfX uI.hi xHi, W0EndOfX uI.lo xLo, W0EndOfX uI.hi xHi with
        | some gLo, some gHi, some wLo, some wHi =>
          some (⟨gLo.lo, gHi.hi⟩, ⟨wLo.w.lo, wHi.w.hi⟩, ⟨xHi.lo, xLo.hi⟩)
        | _, _, _, _ => none
      | _, _ => none
  else
    none

private lemma valBundleIV_ok {uI : IV} {u : ℝ} (hu : uI.contains u)
    {gI wI xI : IV} (h : valBundleIV uI = some (gI, wI, xI)) :
    gI.contains (G_fun u) ∧ wI.contains (W0_fun u) ∧ xI.contains (Real.exp (-u)) := by
  unfold valBundleIV at h
  by_cases hdom : 0 < uI.lo ∧ uI.lo ≤ uI.hi
  · simp only [hdom, and_self, ↓reduceIte] at h
    rcases hdom with ⟨hpos, _⟩
    have hlo0 : 0 < (uI.lo : ℝ) / SR := div_pos (by exact_mod_cast hpos) SR_pos
    by_cases heq : uI.lo = uI.hi
    · simp only [heq, ↓reduceIte] at h
      have hueq : u = (uI.hi : ℝ) / SR := le_antisymm hu.2 (by rw [← heq]; exact hu.1)
      cases hx : expPt (-uI.hi) with
      | none => simp [hx] at h
      | some x =>
        have hxI : x.contains (Real.exp (-((uI.hi : ℝ) / SR))) := by
          simpa [neg_div] using expPt_ok (-uI.hi) x hx
        cases hg : GPtOfX uI.hi x with
        | none => simp [hx, hg] at h
        | some g =>
          cases hw : W0EndOfX uI.hi x with
          | none => simp [hx, hg, hw] at h
          | some wres =>
            simp only [hx, hg, hw, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            rw [hueq]
            exact ⟨GPtOfX_ok hxI g hg, (W0EndOfX_ok hxI hw).1, hxI⟩
    · simp only [heq, ↓reduceIte] at h
      cases hxLo : expPt (-uI.lo) with
      | none => simp [hxLo] at h
      | some xLo =>
        cases hxHi : expPt (-uI.hi) with
        | none => simp [hxLo, hxHi] at h
        | some xHi =>
          have hxLoI : xLo.contains (Real.exp (-((uI.lo : ℝ) / SR))) := by
            simpa [neg_div] using expPt_ok (-uI.lo) xLo hxLo
          have hxHiI : xHi.contains (Real.exp (-((uI.hi : ℝ) / SR))) := by
            simpa [neg_div] using expPt_ok (-uI.hi) xHi hxHi
          cases hgLo : GPtOfX uI.lo xLo with
          | none => simp [hxLo, hxHi, hgLo] at h
          | some gLo =>
            cases hgHi : GPtOfX uI.hi xHi with
            | none => simp [hxLo, hxHi, hgLo, hgHi] at h
            | some gHi =>
              cases hwLo : W0EndOfX uI.lo xLo with
              | none => simp [hxLo, hxHi, hgLo, hgHi, hwLo] at h
              | some wLo =>
                cases hwHi : W0EndOfX uI.hi xHi with
                | none => simp [hxLo, hxHi, hgLo, hgHi, hwLo, hwHi] at h
                | some wHi =>
                  simp only [hxLo, hxHi, hgLo, hgHi, hwLo, hwHi, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl, rfl⟩
                  have hgLoI := GPtOfX_ok hxLoI gLo hgLo
                  have hgHiI := GPtOfX_ok hxHiI gHi hgHi
                  have hwLoI := (W0EndOfX_ok hxLoI hwLo).1
                  have hwHiI := (W0EndOfX_ok hxHiI hwHi).1
                  have hlo_nn : (0 : ℝ) ≤ (uI.lo : ℝ) / SR := le_of_lt hlo0
                  have hu_nn : 0 ≤ u := le_trans hlo_nn hu.1
                  have hhi_nn : (0 : ℝ) ≤ (uI.hi : ℝ) / SR := le_trans hu_nn hu.2
                  refine ⟨?_, ?_, ?_⟩
                  · exact ⟨le_trans hgLoI.1 (G_fun_strictMonoOn.monotoneOn hlo_nn hu_nn hu.1),
                           le_trans (G_fun_strictMonoOn.monotoneOn hu_nn hhi_nn hu.2) hgHiI.2⟩
                  · exact ⟨le_trans hwLoI.1 (W0_fun_strictMonoOn.monotoneOn hlo_nn hu_nn hu.1),
                           le_trans (W0_fun_strictMonoOn.monotoneOn hu_nn hhi_nn hu.2) hwHiI.2⟩
                  · exact ⟨le_trans hxHiI.1 (Real.exp_le_exp.mpr (by linarith [hu.2])),
                           le_trans (Real.exp_le_exp.mpr (by linarith [hu.1])) hxLoI.2⟩
  · simp [hdom] at h

/-- 由两端点缓存结果组装 `(G'(uI), W0(uI), W0'(uI), exp(-uI))`（零额外 `exp`/`log`） -/
def gradBundleAssemble (uI xLo xHi gpHi gpLo : IV) (wLo wHi : W0EndRes) :
    Option (IV × IV × IV × IV) :=
  let gpI : IV := ⟨gpLo.lo, gpHi.hi⟩
  let wI : IV := ⟨wLo.w.lo, wHi.w.hi⟩
  let xI : IV := ⟨xHi.lo, xLo.hi⟩
  let wfI : IV := ⟨wLo.wf.lo, wHi.wf.hi⟩
  let qI : IV := ⟨wHi.q.lo, wLo.q.hi⟩
  let lwfI : IV := ⟨wLo.lwf.lo, wHi.lwf.hi⟩
  let omxI : IV := ⟨S - xI.hi, S - xI.lo⟩
  let omqI : IV := ⟨S - qI.hi, S - qI.lo⟩
  let t1AndLomq : Option (IV × IV) :=
    if 8 * S ≤ uI.hi then
      if 0 < omqI.lo ∧ 0 ≤ wfI.lo ∧ 0 ≤ qI.hi then
        some (⟨2 * wfI.lo, clDiv (2 * wfI.hi * S) omqI.lo⟩, ⟨-clDiv (qI.hi * S) omqI.lo, 0⟩)
      else none
    else
      match wLo.lowData, wHi.lowData with
      | some (e2uLo, lomqLo), some (e2uHi, lomqHi) =>
        let e2uI : IV := ⟨e2uLo.lo, e2uHi.hi⟩
        let lomqI : IV := ⟨lomqLo.lo, lomqHi.hi⟩
        some (ivMul e2uI (ivScaleRat (-2) 1 lomqI), lomqI)
      | _, _ => none
  match t1AndLomq with
  | none => none
  | some (t1, lomqI) =>
    let coeff := ivScaleRat 2 1 (ivMul TAU0_M2 (ivMul xI omxI))
    let inner := ivAdd (ivSub ⟨2 * uI.lo, 2 * uI.hi⟩ lwfI) lomqI
    some (gpI, wI, ivAdd t1 (ivMul coeff inner), xI)

/-- 共享 `expPt` 与端点 `log` 的梯度打包求值器：同时返回 `(G'(uI), W0(uI), W0'(uI), exp(-uI))` -/
def gradBundleIV (uI : IV) : Option (IV × IV × IV × IV) :=
  if 0 < uI.lo ∧ uI.lo ≤ uI.hi then
    if uI.lo = uI.hi then
      match expPt (-uI.lo) with
      | none => none
      | some x =>
        match GpPtOfX uI.lo x, W0EndOfX uI.lo x with
        | some gp, some w => gradBundleAssemble uI x x gp gp w w
        | _, _ => none
    else
      match expPt (-uI.lo), expPt (-uI.hi) with
      | some xLo, some xHi =>
        match GpPtOfX uI.lo xLo, GpPtOfX uI.hi xHi, W0EndOfX uI.lo xLo, W0EndOfX uI.hi xHi with
        | some gpHi, some gpLo, some wLo, some wHi => gradBundleAssemble uI xLo xHi gpHi gpLo wLo wHi
        | _, _, _, _ => none
      | _, _ => none
  else
    none

private lemma gradBundle_assemble_ok {uI : IV} {u : ℝ} (hu : uI.contains u)
    (hpos : 0 < uI.lo)
    {xLo xHi gpHi gpLo : IV} {wLo wHi : W0EndRes}
    (hxLoI : xLo.contains (Real.exp (-((uI.lo : ℝ) / SR))))
    (hxHiI : xHi.contains (Real.exp (-((uI.hi : ℝ) / SR))))
    (hgpHiI : gpHi.contains (G_fun_deriv ((uI.lo : ℝ) / SR)))
    (hgpLoI : gpLo.contains (G_fun_deriv ((uI.hi : ℝ) / SR)))
    (hwLo_ok : wLo.w.contains (W0_fun ((uI.lo : ℝ) / SR)) ∧
      wLo.wf.contains (1 + tau0 * (1 - Real.exp (-((uI.lo : ℝ) / SR))) ^ 2) ∧
      wLo.q.contains (gTuned (Real.exp (-((uI.lo : ℝ) / SR)))) ∧
      wLo.lwf.contains (Real.log (1 + tau0 * (1 - Real.exp (-((uI.lo : ℝ) / SR))) ^ 2)) ∧
      (∀ e2u lomq, wLo.lowData = some (e2u, lomq) →
        e2u.contains (Real.exp (2 * ((uI.lo : ℝ) / SR))) ∧
        lomq.contains (Real.log (1 - gTuned (Real.exp (-((uI.lo : ℝ) / SR)))))))
    (hwHi_ok : wHi.w.contains (W0_fun ((uI.hi : ℝ) / SR)) ∧
      wHi.wf.contains (1 + tau0 * (1 - Real.exp (-((uI.hi : ℝ) / SR))) ^ 2) ∧
      wHi.q.contains (gTuned (Real.exp (-((uI.hi : ℝ) / SR)))) ∧
      wHi.lwf.contains (Real.log (1 + tau0 * (1 - Real.exp (-((uI.hi : ℝ) / SR))) ^ 2)) ∧
      (∀ e2u lomq, wHi.lowData = some (e2u, lomq) →
        e2u.contains (Real.exp (2 * ((uI.hi : ℝ) / SR))) ∧
        lomq.contains (Real.log (1 - gTuned (Real.exp (-((uI.hi : ℝ) / SR)))))))
    {gpI wI wpI xI : IV}
    (hasm : gradBundleAssemble uI xLo xHi gpHi gpLo wLo wHi = some (gpI, wI, wpI, xI)) :
    gpI.contains (G_fun_deriv u) ∧ wI.contains (W0_fun u) ∧
    wpI.contains (W0_deriv_m2 u) ∧ xI.contains (Real.exp (-u)) := by
  unfold gradBundleAssemble at hasm
  dsimp only at hasm
  obtain ⟨t1, lomqI, ht1_lomq, rfl, rfl, rfl, rfl⟩ :
      ∃ t1 lomqI,
        (if 8 * S ≤ uI.hi then
          if 0 < S - wLo.q.hi ∧ 0 ≤ wLo.wf.lo ∧ 0 ≤ wLo.q.hi then
            some (IV.mk (2 * wLo.wf.lo) (clDiv (2 * wHi.wf.hi * S) (S - wLo.q.hi)),
                  IV.mk (-clDiv (wLo.q.hi * S) (S - wLo.q.hi)) 0)
          else none
        else
          match wLo.lowData, wHi.lowData with
          | some (e2uLo, lomqLo), some (e2uHi, lomqHi) =>
            some (ivMul ⟨e2uLo.lo, e2uHi.hi⟩ (ivScaleRat (-2) 1 ⟨lomqLo.lo, lomqHi.hi⟩),
                  ⟨lomqLo.lo, lomqHi.hi⟩)
          | _, _ => none) = some (t1, lomqI) ∧
        gpI = ⟨gpLo.lo, gpHi.hi⟩ ∧ wI = ⟨wLo.w.lo, wHi.w.hi⟩ ∧
        wpI = ivAdd t1 (ivMul (ivScaleRat 2 1 (ivMul TAU0_M2 (ivMul ⟨xHi.lo, xLo.hi⟩ ⟨S - xLo.hi, S - xHi.lo⟩)))
          (ivAdd (ivSub ⟨2 * uI.lo, 2 * uI.hi⟩ ⟨wLo.lwf.lo, wHi.lwf.hi⟩) lomqI)) ∧
        xI = ⟨xHi.lo, xLo.hi⟩ := by
    generalize htl : (if 8 * S ≤ uI.hi then _ else _) = tl at hasm
    cases tl with
    | none => simp at hasm
    | some pair =>
      rcases pair with ⟨t1, lomqI⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hasm
      rcases hasm with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨t1, lomqI, rfl, rfl, rfl, rfl, rfl⟩
  set uLoR : ℝ := (uI.lo : ℝ) / SR
  set uHiR : ℝ := (uI.hi : ℝ) / SR
  have huLo0 : 0 < uLoR := div_pos (by exact_mod_cast hpos) SR_pos
  have hu0 : 0 < u := lt_of_lt_of_le huLo0 hu.1
  have huHi0 : 0 < uHiR := lt_of_lt_of_le hu0 hu.2
  set xLoR := Real.exp (-uLoR)
  set x := Real.exp (-u)
  set xHiR := Real.exp (-uHiR)
  have hxHi_pos : 0 < xHiR := Real.exp_pos _
  have hx_pos : 0 < x := Real.exp_pos _
  have hxLo_pos : 0 < xLoR := Real.exp_pos _
  have hxLo_lt1 : xLoR < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hx_lt1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hxHi_le_x : xHiR ≤ x := Real.exp_le_exp.mpr (by linarith [hu.2])
  have hx_le_xLo : x ≤ xLoR := Real.exp_le_exp.mpr (by linarith [hu.1])
  have hxI : (IV.mk xHi.lo xLo.hi).contains x :=
    ⟨le_trans hxHiI.1 hxHi_le_x, le_trans hx_le_xLo hxLoI.2⟩
  have hgpI : (IV.mk gpLo.lo gpHi.hi).contains (G_fun_deriv u) :=
    ⟨le_trans hgpLoI.1 (G_fun_deriv_strictAntiOn.antitoneOn hu0 huHi0 hu.2),
     le_trans (G_fun_deriv_strictAntiOn.antitoneOn huLo0 hu0 hu.1) hgpHiI.2⟩
  have hwI : (IV.mk wLo.w.lo wHi.w.hi).contains (W0_fun u) :=
    ⟨le_trans hwLo_ok.1.1 (W0_fun_strictMonoOn.monotoneOn (le_of_lt huLo0) (le_of_lt hu0) hu.1),
     le_trans (W0_fun_strictMonoOn.monotoneOn (le_of_lt hu0) (le_of_lt huHi0) hu.2) hwHi_ok.1.2⟩
  -- 单调包络 `wf`, `log wf`, `q`, `1 - q`
  set wfLoR := 1 + tau0 * (1 - xLoR) ^ 2
  set wfR := 1 + tau0 * (1 - x) ^ 2
  set wfHiR := 1 + tau0 * (1 - xHiR) ^ 2
  have htau0 : 0 < tau0 := tau0_pos
  have hwfLo_pos : 0 < wfLoR := by positivity
  have hwf_pos : 0 < wfR := by positivity
  have hwfLo_le : wfLoR ≤ wfR := by
    have h1 : 0 ≤ 1 - xLoR := by linarith
    have h2 : 1 - xLoR ≤ 1 - x := by linarith
    have hsq : (1 - xLoR) ^ 2 ≤ (1 - x) ^ 2 := by nlinarith
    simp only [wfLoR, wfR]; nlinarith
  have hwf_le_Hi : wfR ≤ wfHiR := by
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 1 - x ≤ 1 - xHiR := by linarith
    have hsq : (1 - x) ^ 2 ≤ (1 - xHiR) ^ 2 := by nlinarith
    simp only [wfR, wfHiR]; nlinarith
  have hwfI : (IV.mk wLo.wf.lo wHi.wf.hi).contains wfR :=
    ⟨le_trans hwLo_ok.2.1.1 hwfLo_le, le_trans hwf_le_Hi hwHi_ok.2.1.2⟩
  have hlwfI : (IV.mk wLo.lwf.lo wHi.lwf.hi).contains (Real.log wfR) :=
    ⟨le_trans hwLo_ok.2.2.2.1.1 (Real.log_le_log hwfLo_pos hwfLo_le),
     le_trans (Real.log_le_log hwf_pos hwf_le_Hi) hwHi_ok.2.2.2.1.2⟩
  set qLoR := gTuned xLoR
  set q := gTuned x
  set qHiR := gTuned xHiR
  have hqHi_le : qHiR ≤ q :=
    gTuned_strictMonoOn_Icc.monotoneOn ⟨le_of_lt hxHi_pos, by linarith⟩ ⟨le_of_lt hx_pos, le_of_lt hx_lt1⟩ hxHi_le_x
  have hq_le_Lo : q ≤ qLoR :=
    gTuned_strictMonoOn_Icc.monotoneOn ⟨le_of_lt hx_pos, le_of_lt hx_lt1⟩ ⟨le_of_lt hxLo_pos, le_of_lt hxLo_lt1⟩ hx_le_xLo
  have hqI : (IV.mk wHi.q.lo wLo.q.hi).contains q :=
    ⟨le_trans hwHi_ok.2.2.1.1 hqHi_le, le_trans hq_le_Lo hwLo_ok.2.2.1.2⟩
  have homxI : (IV.mk (S - xLo.hi) (S - xHi.lo)).contains (1 - x) := one_sub_contains hxI
  have homqI : (IV.mk (S - wLo.q.hi) (S - wHi.q.lo)).contains (1 - q) := one_sub_contains hqI
  have h2uI : (IV.mk (2 * uI.lo) (2 * uI.hi)).contains (2 * u) := two_mul_contains hu
  have hcoeff : (ivScaleRat 2 1 (ivMul TAU0_M2 (ivMul ⟨xHi.lo, xLo.hi⟩ ⟨S - xLo.hi, S - xHi.lo⟩))).contains
      (2 * tau0 * x * (1 - x)) := by
    have h := ivScaleRat_contains (num := 2) (den := 1) (by decide)
      (ivMul_contains TAU0_M2_contains (ivMul_contains hxI homxI))
    simpa [mul_assoc] using h
  have hfinish : t1.contains (Real.exp (2 * u) * (-2 * Real.log (1 - q))) →
      lomqI.contains (Real.log (1 - q)) →
      (ivAdd t1 (ivMul (ivScaleRat 2 1 (ivMul TAU0_M2 (ivMul ⟨xHi.lo, xLo.hi⟩ ⟨S - xLo.hi, S - xHi.lo⟩)))
        (ivAdd (ivSub ⟨2 * uI.lo, 2 * uI.hi⟩ ⟨wLo.lwf.lo, wHi.lwf.hi⟩) lomqI))).contains (W0_deriv_m2 u) := by
    intro ht1 hlomq
    have hinner := ivAdd_contains (ivSub_contains h2uI hlwfI) hlomq
    have hprod := ivMul_contains hcoeff hinner
    simpa [W0_deriv_m2, x, wfR, q] using ivAdd_contains ht1 hprod
  refine ⟨hgpI, hwI, ?_, hxI⟩
  by_cases hbig : 8 * S ≤ uI.hi
  · simp only [hbig, ↓reduceIte] at ht1_lomq
    by_cases hguard : 0 < S - wLo.q.hi ∧ 0 ≤ wLo.wf.lo ∧ 0 ≤ wLo.q.hi
    · simp only [hguard, and_self, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ht1_lomq
      rcases ht1_lomq with ⟨rfl, rfl⟩
      rcases hguard with ⟨homq_pos, _, hqhi_nn⟩
      have hq0 : 0 < q := gTuned_pos hx_pos hx_lt1
      have hq1 : q < 1 := gTuned_lt_one hx_pos hx_lt1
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
      have homq_posR : (0 : ℝ) < ((S : ℝ) - (wLo.q.hi : ℝ)) / SR := by
        have : (0 : ℝ) < (S - wLo.q.hi : Int) := by exact_mod_cast homq_pos
        rw [Int.cast_sub] at this; exact div_pos this SR_pos
      have homq1 : ((S : ℝ) - (wLo.q.hi : ℝ)) / SR ≤ 1 - q := by
        have := homqI.1; dsimp only at this; rw [Int.cast_sub] at this; exact this
      have ht1 : (IV.mk (2 * wLo.wf.lo) (clDiv (2 * wHi.wf.hi * S) (S - wLo.q.hi))).contains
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
          have hhi2 : 2 * wfR / (1 - q) ≤ (2 * (wHi.wf.hi : ℝ)) / ((S : ℝ) - (wLo.q.hi : ℝ)) := by
            have h2wf : 2 * wfR ≤ 2 * (wHi.wf.hi : ℝ) / SR := by
              rw [mul_div_assoc]; linarith [hwfI.2]
            have hwf_hi_nn : 0 ≤ 2 * (wHi.wf.hi : ℝ) / SR := by linarith
            have hdiv1 := div_le_div₀ hwf_hi_nn h2wf homq_posR homq1
            have hsimp : (2 * (wHi.wf.hi : ℝ) / SR) / (((S : ℝ) - (wLo.q.hi : ℝ)) / SR) =
                (2 * (wHi.wf.hi : ℝ)) / ((S : ℝ) - (wLo.q.hi : ℝ)) := by
              field_simp [SR_ne_zero]
            linarith
          have hcl : (2 * (wHi.wf.hi : ℝ)) / ((S : ℝ) - (wLo.q.hi : ℝ)) ≤
              (clDiv (2 * wHi.wf.hi * S) (S - wLo.q.hi) : ℝ) / SR := by
            have h := div_le_clDiv_S_m2 (p := 2 * wHi.wf.hi) (q := S - wLo.q.hi) homq_pos
            rw [Int.cast_mul, Int.cast_ofNat, Int.cast_sub] at h; exact h
          exact le_trans hhi1 (le_trans hhi2 hcl)
      have hlomq : (IV.mk (-clDiv (wLo.q.hi * S) (S - wLo.q.hi)) 0).contains (Real.log (1 - q)) := by
        unfold IV.contains; dsimp only
        constructor
        · push_cast; rw [neg_div]
          have hq_div : q / (1 - q) ≤ (wLo.q.hi : ℝ) / ((S : ℝ) - (wLo.q.hi : ℝ)) := by
            have hqhiR : 0 ≤ (wLo.q.hi : ℝ) / SR :=
              div_nonneg (by exact_mod_cast hqhi_nn) (le_of_lt SR_pos)
            have hdiv1 := div_le_div₀ hqhiR hqI.2 homq_posR homq1
            have hsimp : ((wLo.q.hi : ℝ) / SR) / (((S : ℝ) - (wLo.q.hi : ℝ)) / SR) =
                (wLo.q.hi : ℝ) / ((S : ℝ) - (wLo.q.hi : ℝ)) := by field_simp [SR_ne_zero]
            linarith
          have hcl := div_le_clDiv_S_m2 (p := wLo.q.hi) (q := S - wLo.q.hi) homq_pos
          rw [Int.cast_sub] at hcl; linarith
        · rw [Int.cast_zero, zero_div]
          exact le_of_lt (Real.log_neg h1q (by linarith))
      exact hfinish ht1 hlomq
    · simp only [hguard, ↓reduceIte] at ht1_lomq; cases ht1_lomq
  · simp only [hbig, ↓reduceIte] at ht1_lomq
    cases hldLo : wLo.lowData with
    | none => simp [hldLo] at ht1_lomq
    | some pLo =>
      rcases pLo with ⟨e2uLo, lomqLo⟩
      cases hldHi : wHi.lowData with
      | none => simp [hldLo, hldHi] at ht1_lomq
      | some pHi =>
        rcases pHi with ⟨e2uHi, lomqHi⟩
        simp only [hldLo, hldHi, Option.some.injEq, Prod.mk.injEq] at ht1_lomq
        rcases ht1_lomq with ⟨rfl, rfl⟩
        have ⟨he2uLoI, hlomqLoI⟩ := hwLo_ok.2.2.2.2 e2uLo lomqLo hldLo
        have ⟨he2uHiI, hlomqHiI⟩ := hwHi_ok.2.2.2.2 e2uHi lomqHi hldHi
        have he2uI : (IV.mk e2uLo.lo e2uHi.hi).contains (Real.exp (2 * u)) :=
          ⟨le_trans he2uLoI.1 (Real.exp_le_exp.mpr (by linarith [hu.1])),
           le_trans (Real.exp_le_exp.mpr (by linarith [hu.2])) he2uHiI.2⟩
        have h1qLo_pos : 0 < 1 - qLoR := by linarith [gTuned_lt_one hxLo_pos hxLo_lt1]
        have h1q_pos : 0 < 1 - q := by linarith [gTuned_lt_one hx_pos hx_lt1]
        have hlomqI : (IV.mk lomqLo.lo lomqHi.hi).contains (Real.log (1 - q)) :=
          ⟨le_trans hlomqLoI.1 (Real.log_le_log h1qLo_pos (by linarith)),
           le_trans (Real.log_le_log h1q_pos (by linarith)) hlomqHiI.2⟩
        have hsc : (ivScaleRat (-2) 1 ⟨lomqLo.lo, lomqHi.hi⟩).contains (-2 * Real.log (1 - q)) := by
          simpa using ivScaleRat_contains (num := -2) (den := 1) (by decide) hlomqI
        exact hfinish (ivMul_contains he2uI hsc) hlomqI

private lemma gradBundleIV_ok {uI : IV} {u : ℝ} (hu : uI.contains u)
    {gpI wI wpI xI : IV} (h : gradBundleIV uI = some (gpI, wI, wpI, xI)) :
    gpI.contains (G_fun_deriv u) ∧ wI.contains (W0_fun u) ∧
    wpI.contains (W0_deriv_m2 u) ∧ xI.contains (Real.exp (-u)) := by
  unfold gradBundleIV at h
  split_ifs at h with hdom heq
  · rcases hdom with ⟨hpos, _⟩
    cases hx : expPt (-uI.lo) with
    | none => simp [hx] at h
    | some x =>
      cases hgp : GpPtOfX uI.lo x with
      | none => simp [hx, hgp] at h
      | some gp =>
        cases hw : W0EndOfX uI.lo x with
        | none => simp [hx, hgp, hw] at h
        | some w =>
          simp only [hx, hgp, hw] at h
          have hxLoI : x.contains (Real.exp (-((uI.lo : ℝ) / SR))) := by
            simpa [neg_div] using expPt_ok (-uI.lo) x hx
          have hxHiI : x.contains (Real.exp (-((uI.hi : ℝ) / SR))) := by rwa [← heq]
          have hgpHiI := GpPtOfX_ok hxLoI gp hgp
          have hgpLoI : gp.contains (G_fun_deriv ((uI.hi : ℝ) / SR)) := by rwa [← heq]
          have hwLo_ok := W0EndOfX_ok hxLoI hw
          have hwHi_ok : w.w.contains (W0_fun ((uI.hi : ℝ) / SR)) ∧
              w.wf.contains (1 + tau0 * (1 - Real.exp (-((uI.hi : ℝ) / SR))) ^ 2) ∧
              w.q.contains (gTuned (Real.exp (-((uI.hi : ℝ) / SR)))) ∧
              w.lwf.contains (Real.log (1 + tau0 * (1 - Real.exp (-((uI.hi : ℝ) / SR))) ^ 2)) ∧
              (∀ e2u lomq, w.lowData = some (e2u, lomq) →
                e2u.contains (Real.exp (2 * ((uI.hi : ℝ) / SR))) ∧
                lomq.contains (Real.log (1 - gTuned (Real.exp (-((uI.hi : ℝ) / SR)))))) := by
            simpa [← heq] using hwLo_ok
          exact gradBundle_assemble_ok hu hpos hxLoI hxHiI hgpHiI hgpLoI hwLo_ok hwHi_ok h
  · rcases hdom with ⟨hpos, _⟩
    cases hxLo : expPt (-uI.lo) with
    | none => simp [hxLo] at h
    | some xLo =>
      cases hxHi : expPt (-uI.hi) with
      | none => simp [hxLo, hxHi] at h
      | some xHi =>
        cases hgpHi : GpPtOfX uI.lo xLo with
        | none => simp [hxLo, hxHi, hgpHi] at h
        | some gpHi =>
          cases hgpLo : GpPtOfX uI.hi xHi with
          | none => simp [hxLo, hxHi, hgpHi, hgpLo] at h
          | some gpLo =>
            cases hwLo : W0EndOfX uI.lo xLo with
            | none => simp [hxLo, hxHi, hgpHi, hgpLo, hwLo] at h
            | some wLo =>
              cases hwHi : W0EndOfX uI.hi xHi with
              | none => simp [hxLo, hxHi, hgpHi, hgpLo, hwLo, hwHi] at h
              | some wHi =>
                simp only [hxLo, hxHi, hgpHi, hgpLo, hwLo, hwHi] at h
                have hxLoI : xLo.contains (Real.exp (-((uI.lo : ℝ) / SR))) := by
                  simpa [neg_div] using expPt_ok (-uI.lo) xLo hxLo
                have hxHiI : xHi.contains (Real.exp (-((uI.hi : ℝ) / SR))) := by
                  simpa [neg_div] using expPt_ok (-uI.hi) xHi hxHi
                have hgpHiI := GpPtOfX_ok hxLoI gpHi hgpHi
                have hgpLoI := GpPtOfX_ok hxHiI gpLo hgpLo
                have hwLo_ok := W0EndOfX_ok hxLoI hwLo
                have hwHi_ok := W0EndOfX_ok hxHiI hwHi
                exact gradBundle_assemble_ok hu hpos hxLoI hxHiI hgpHiI hgpLoI hwLo_ok hwHi_ok h

/-! ## 4. `F_A_coord` 与 `F_B_coord` 的直接/单点/梯度区间包络 -/

/-- `F_A_coord t ξ` 直接区间求值 -/
def ivFADirect (tI xiI : IV) : Option IV :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivG ⟨2 * tI.lo, 2 * tI.hi⟩, valBundleIV sI, valBundleIV sigI with
  | some g2t, some (gs, ws, es), some (gsig, wsig, esig) =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivAdd
        (ivSub (ivAdd (ivMul W0_M2 g2t) (ivMul W4_M2 R)) (ivMul C_A (ivAdd gs gsig)))
        (ivMul MU_2M (ivSub (ivAdd es esig) TWO_SSTAR)))
    | none => none
  | _, _, _ => none

lemma ivFADirect_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ) :
    OIVOk (ivFADirect tI xiI) (F_A_coord t ξ) := by
  unfold ivFADirect; dsimp only
  have hsI := ivMul_contains ht (one_sub_contains hξ)
  have hsigI := ivMul_contains ht (one_add_contains hξ)
  have h2t := two_mul_contains ht
  cases hg2t : ivG ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hbs : valBundleIV (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => exact OIVOk_none _
    | some bs =>
      rcases bs with ⟨gs, ws, es⟩
      cases hbsig : valBundleIV (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => exact OIVOk_none _
      | some bsig =>
        rcases bsig with ⟨gsig, wsig, esig⟩
        dsimp only
        have hg2tI := ivG_ok h2t g2t hg2t
        have ⟨hgsI, hwsI, hesI⟩ := valBundleIV_ok hsI hbs
        have ⟨hgsigI, hwsigI, hesigI⟩ := valBundleIV_ok hsigI hbsig
        cases hR : ivSqrt (ivMul ws wsig) with
        | none => exact OIVOk_none _
        | some R =>
          dsimp only
          apply OIVOk_some
          have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
          have hres := ivAdd_contains
            (ivSub_contains
              (ivAdd_contains (ivMul_contains W0_M2_contains hg2tI) (ivMul_contains W4_M2_contains hRI))
              (ivMul_contains C_A_contains (ivAdd_contains hgsI hgsigI)))
            (ivMul_contains MU_2M_contains (ivSub_contains (ivAdd_contains hesI hesigI) TWO_SSTAR_contains))
          have heq : w0_m2 * G_fun (2 * t) +
              w4_m2 * Real.sqrt (W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ))) -
              c_A * (G_fun (t * (1 - ξ)) + G_fun (t * (1 + ξ))) +
              mu_m2 / (2 * m_target) * (Real.exp (-(t * (1 - ξ))) + Real.exp (-(t * (1 + ξ))) - 2 * s_star) =
              F_A_coord t ξ := by
            simp only [F_A_coord, F_A_fun]
            rw [show t * (1 - ξ) + t * (1 + ξ) = 2 * t by ring]
          rwa [heq] at hres

/-- `F_A_coord (t0/S) (xi0/S)` 单点快速区间求值 -/
def ivFAPt (t0 xi0 : Int) : Option IV :=
  let sI := ivMul (ivPt t0) (ivPt (S - xi0))
  let sigI := ivMul (ivPt t0) (ivPt (S + xi0))
  match GPt (2 * t0), valBundleIV sI, valBundleIV sigI with
  | some g2t, some (gs, ws, es), some (gsig, wsig, esig) =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivAdd
        (ivSub (ivAdd (ivMul W0_M2 g2t) (ivMul W4_M2 R)) (ivMul C_A (ivAdd gs gsig)))
        (ivMul MU_2M (ivSub (ivAdd es esig) TWO_SSTAR)))
    | none => none
  | _, _, _ => none

lemma ivFAPt_ok (t0 xi0 : Int) :
    OIVOk (ivFAPt t0 xi0) (F_A_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR)) := by
  unfold ivFAPt; dsimp only
  have ht := ivPt_contains t0
  have hξ := ivPt_contains xi0
  have hsI := ivMul_contains ht (one_sub_contains hξ)
  have hsigI := ivMul_contains ht (one_add_contains hξ)
  cases hg2t : GPt (2 * t0) with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hbs : valBundleIV (ivMul (ivPt t0) (ivPt (S - xi0))) with
    | none => exact OIVOk_none _
    | some bs =>
      rcases bs with ⟨gs, ws, es⟩
      cases hbsig : valBundleIV (ivMul (ivPt t0) (ivPt (S + xi0))) with
      | none => exact OIVOk_none _
      | some bsig =>
        rcases bsig with ⟨gsig, wsig, esig⟩
        dsimp only
        have hg2tI : g2t.contains (G_fun (2 * ((t0 : ℝ) / SR))) := by
          have h := GPt_ok (2 * t0) g2t hg2t
          push_cast at h; rw [mul_div_assoc] at h; exact h
        have ⟨hgsI, hwsI, hesI⟩ := valBundleIV_ok hsI hbs
        have ⟨hgsigI, hwsigI, hesigI⟩ := valBundleIV_ok hsigI hbsig
        cases hR : ivSqrt (ivMul ws wsig) with
        | none => exact OIVOk_none _
        | some R =>
          dsimp only
          apply OIVOk_some
          have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
          have hres := ivAdd_contains
            (ivSub_contains
              (ivAdd_contains (ivMul_contains W0_M2_contains hg2tI) (ivMul_contains W4_M2_contains hRI))
              (ivMul_contains C_A_contains (ivAdd_contains hgsI hgsigI)))
            (ivMul_contains MU_2M_contains (ivSub_contains (ivAdd_contains hesI hesigI) TWO_SSTAR_contains))
          have heq : w0_m2 * G_fun (2 * ((t0 : ℝ) / SR)) +
              w4_m2 * Real.sqrt (W0_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) *
                W0_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) -
              c_A * (G_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) +
                G_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) +
              mu_m2 / (2 * m_target) * (Real.exp (-((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR))) +
                Real.exp (-((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) - 2 * s_star) =
              F_A_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR) := by
            simp only [F_A_coord, F_A_fun]
            rw [show (t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR) + (t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR) =
              2 * ((t0 : ℝ) / SR) by ring]
          rwa [heq] at hres

/-- `F_A_coord` 区间梯度 `(∂_t F_A, ∂_ξ F_A)` 包络 -/
def ivFAGrad (tI xiI : IV) : Option (IV × IV) :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivGp ⟨2 * tI.lo, 2 * tI.hi⟩, gradBundleIV sI, gradBundleIV sigI with
  | some gp2t, some (gps, ws, wps, es), some (gpsig, wsig, wpsig, esig) =>
    match ivSqrt (ivMul ws wsig) with
    | none => none
    | some R =>
      let twoR : IV := ⟨2 * R.lo, 2 * R.hi⟩
      match ivDivPos (ivMul wps wsig) twoR, ivDivPos (ivMul ws wpsig) twoR with
      | some Rs, some Rsig =>
        let dt1 := ivScaleRat 2 1 (ivMul W0_M2 gp2t)
        let dt2 := ivMul W4_M2 (ivAdd (ivMul omxi Rs) (ivMul opxi Rsig))
        let dt3 := ivMul C_A (ivAdd (ivMul omxi gps) (ivMul opxi gpsig))
        let dt4 := ivMul MU_2M (ivAdd (ivMul omxi es) (ivMul opxi esig))
        let df_dt := ivSub (ivSub (ivAdd dt1 dt2) dt3) dt4
        let dxi_in := ivAdd
          (ivAdd (ivMul W4_M2 (ivSub Rsig Rs)) (ivMul C_A (ivSub gps gpsig)))
          (ivMul MU_2M (ivSub es esig))
        some (df_dt, ivMul tI dxi_in)
      | _, _ => none
  | _, _, _ => none

lemma ivFAGrad_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ)
    {gt gxi : IV} (h : ivFAGrad tI xiI = some (gt, gxi)) :
    gt.contains (F_A_coord_dt t ξ) ∧ gxi.contains (F_A_coord_dxi t ξ) := by
  unfold ivFAGrad at h; dsimp only at h
  have homxi := one_sub_contains hξ
  have hopxi := one_add_contains hξ
  have hsI := ivMul_contains ht homxi
  have hsigI := ivMul_contains ht hopxi
  have h2t := two_mul_contains ht
  cases hgp2t : ivGp ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => simp [hgp2t] at h
  | some gp2t =>
    cases hbs : gradBundleIV (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => simp [hgp2t, hbs] at h
    | some bs =>
      rcases bs with ⟨gps, ws, wps, es⟩
      cases hbsig : gradBundleIV (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => simp [hgp2t, hbs, hbsig] at h
      | some bsig =>
        rcases bsig with ⟨gpsig, wsig, wpsig, esig⟩
        simp only [hgp2t, hbs, hbsig] at h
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
              have ⟨hgpsI, hwsI, hwpsI, hesI⟩ := gradBundleIV_ok hsI hbs
              have ⟨hgpsigI, hwsigI, hwpsigI, hesigI⟩ := gradBundleIV_ok hsigI hbsig
              have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
              have h2RI := two_mul_contains hRI
              have hRsI := ivDivPos_ok (ivMul_contains hwpsI hwsigI) h2RI Rs hRs
              have hRsigI := ivDivPos_ok (ivMul_contains hwsI hwpsigI) h2RI Rsig hRsig
              constructor
              · have hdt1 : (ivScaleRat 2 1 (ivMul W0_M2 gp2t)).contains (2 * w0_m2 * G_fun_deriv (2 * t)) := by
                  simpa [mul_assoc] using ivScaleRat_contains (num := 2) (den := 1) (by decide)
                    (ivMul_contains W0_M2_contains hgp2tI)
                have hdt2 := ivMul_contains W4_M2_contains
                  (ivAdd_contains (ivMul_contains homxi hRsI) (ivMul_contains hopxi hRsigI))
                have hdt3 := ivMul_contains C_A_contains
                  (ivAdd_contains (ivMul_contains homxi hgpsI) (ivMul_contains hopxi hgpsigI))
                have hdt4 := ivMul_contains MU_2M_contains
                  (ivAdd_contains (ivMul_contains homxi hesI) (ivMul_contains hopxi hesigI))
                simpa [F_A_coord_dt] using ivSub_contains (ivSub_contains (ivAdd_contains hdt1 hdt2) hdt3) hdt4
              · have hd1 := ivMul_contains W4_M2_contains (ivSub_contains hRsigI hRsI)
                have hd2 := ivMul_contains C_A_contains (ivSub_contains hgpsI hgpsigI)
                have hd3 := ivMul_contains MU_2M_contains (ivSub_contains hesI hesigI)
                simpa [F_A_coord_dxi] using ivMul_contains ht (ivAdd_contains (ivAdd_contains hd1 hd2) hd3)

/-- `F_B_coord t ξ` 直接区间求值（注意 `σ = t(1+ξ)` 配 `C_HI`，`s = t(1-ξ)` 配 `C_LO`） -/
def ivFBDirect (tI xiI : IV) : Option IV :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivG ⟨2 * tI.lo, 2 * tI.hi⟩, valBundleIV sI, valBundleIV sigI with
  | some g2t, some (gs, ws, _), some (gsig, wsig, _) =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivSub (ivSub (ivAdd (ivMul W0_M2 g2t) (ivMul W4_M2 R)) (ivMul C_HI gsig)) (ivMul C_LO gs))
    | none => none
  | _, _, _ => none

lemma ivFBDirect_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ) :
    OIVOk (ivFBDirect tI xiI) (F_B_coord t ξ) := by
  unfold ivFBDirect; dsimp only
  have hsI := ivMul_contains ht (one_sub_contains hξ)
  have hsigI := ivMul_contains ht (one_add_contains hξ)
  have h2t := two_mul_contains ht
  cases hg2t : ivG ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hbs : valBundleIV (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => exact OIVOk_none _
    | some bs =>
      rcases bs with ⟨gs, ws, es⟩
      cases hbsig : valBundleIV (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => exact OIVOk_none _
      | some bsig =>
        rcases bsig with ⟨gsig, wsig, esig⟩
        dsimp only
        have hg2tI := ivG_ok h2t g2t hg2t
        have ⟨hgsI, hwsI, _⟩ := valBundleIV_ok hsI hbs
        have ⟨hgsigI, hwsigI, _⟩ := valBundleIV_ok hsigI hbsig
        cases hR : ivSqrt (ivMul ws wsig) with
        | none => exact OIVOk_none _
        | some R =>
          dsimp only
          apply OIVOk_some
          have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
          have hres := ivSub_contains
            (ivSub_contains
              (ivAdd_contains (ivMul_contains W0_M2_contains hg2tI) (ivMul_contains W4_M2_contains hRI))
              (ivMul_contains C_HI_contains hgsigI))
            (ivMul_contains C_LO_contains hgsI)
          have heq : w0_m2 * G_fun (2 * t) +
              w4_m2 * Real.sqrt (W0_fun (t * (1 - ξ)) * W0_fun (t * (1 + ξ))) -
              c_hi * G_fun (t * (1 + ξ)) - c_lo * G_fun (t * (1 - ξ)) =
              F_B_coord t ξ := by
            simp only [F_B_coord, F_B_fun]
            rw [show t * (1 - ξ) + t * (1 + ξ) = 2 * t by ring]
          rwa [heq] at hres

/-- `F_B_coord (t0/S) (xi0/S)` 单点快速区间求值 -/
def ivFBPt (t0 xi0 : Int) : Option IV :=
  let sI := ivMul (ivPt t0) (ivPt (S - xi0))
  let sigI := ivMul (ivPt t0) (ivPt (S + xi0))
  match GPt (2 * t0), valBundleIV sI, valBundleIV sigI with
  | some g2t, some (gs, ws, _), some (gsig, wsig, _) =>
    match ivSqrt (ivMul ws wsig) with
    | some R =>
      some (ivSub (ivSub (ivAdd (ivMul W0_M2 g2t) (ivMul W4_M2 R)) (ivMul C_HI gsig)) (ivMul C_LO gs))
    | none => none
  | _, _, _ => none

lemma ivFBPt_ok (t0 xi0 : Int) :
    OIVOk (ivFBPt t0 xi0) (F_B_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR)) := by
  unfold ivFBPt; dsimp only
  have ht := ivPt_contains t0
  have hξ := ivPt_contains xi0
  have hsI := ivMul_contains ht (one_sub_contains hξ)
  have hsigI := ivMul_contains ht (one_add_contains hξ)
  cases hg2t : GPt (2 * t0) with
  | none => exact OIVOk_none _
  | some g2t =>
    cases hbs : valBundleIV (ivMul (ivPt t0) (ivPt (S - xi0))) with
    | none => exact OIVOk_none _
    | some bs =>
      rcases bs with ⟨gs, ws, es⟩
      cases hbsig : valBundleIV (ivMul (ivPt t0) (ivPt (S + xi0))) with
      | none => exact OIVOk_none _
      | some bsig =>
        rcases bsig with ⟨gsig, wsig, esig⟩
        dsimp only
        have hg2tI : g2t.contains (G_fun (2 * ((t0 : ℝ) / SR))) := by
          have h := GPt_ok (2 * t0) g2t hg2t
          push_cast at h; rw [mul_div_assoc] at h; exact h
        have ⟨hgsI, hwsI, _⟩ := valBundleIV_ok hsI hbs
        have ⟨hgsigI, hwsigI, _⟩ := valBundleIV_ok hsigI hbsig
        cases hR : ivSqrt (ivMul ws wsig) with
        | none => exact OIVOk_none _
        | some R =>
          dsimp only
          apply OIVOk_some
          have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
          have hres := ivSub_contains
            (ivSub_contains
              (ivAdd_contains (ivMul_contains W0_M2_contains hg2tI) (ivMul_contains W4_M2_contains hRI))
              (ivMul_contains C_HI_contains hgsigI))
            (ivMul_contains C_LO_contains hgsI)
          have heq : w0_m2 * G_fun (2 * ((t0 : ℝ) / SR)) +
              w4_m2 * Real.sqrt (W0_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) *
                W0_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR))) -
              c_hi * G_fun ((t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR)) -
              c_lo * G_fun ((t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR)) =
              F_B_coord ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR) := by
            simp only [F_B_coord, F_B_fun]
            rw [show (t0 : ℝ) / SR * (1 - (xi0 : ℝ) / SR) + (t0 : ℝ) / SR * (1 + (xi0 : ℝ) / SR) =
              2 * ((t0 : ℝ) / SR) by ring]
          rwa [heq] at hres

/-- `F_B_coord` 区间梯度 `(∂_t F_B, ∂_ξ F_B)` 包络 -/
def ivFBGrad (tI xiI : IV) : Option (IV × IV) :=
  let omxi : IV := ⟨S - xiI.hi, S - xiI.lo⟩
  let opxi : IV := ⟨S + xiI.lo, S + xiI.hi⟩
  let sI := ivMul tI omxi
  let sigI := ivMul tI opxi
  match ivGp ⟨2 * tI.lo, 2 * tI.hi⟩, gradBundleIV sI, gradBundleIV sigI with
  | some gp2t, some (gps, ws, wps, _), some (gpsig, wsig, wpsig, _) =>
    match ivSqrt (ivMul ws wsig) with
    | none => none
    | some R =>
      let twoR : IV := ⟨2 * R.lo, 2 * R.hi⟩
      match ivDivPos (ivMul wps wsig) twoR, ivDivPos (ivMul ws wpsig) twoR with
      | some Rs, some Rsig =>
        let dt1 := ivScaleRat 2 1 (ivMul W0_M2 gp2t)
        let dt2 := ivMul W4_M2 (ivAdd (ivMul omxi Rs) (ivMul opxi Rsig))
        let dt3 := ivMul C_HI (ivMul opxi gpsig)
        let dt4 := ivMul C_LO (ivMul omxi gps)
        let df_dt := ivSub (ivSub (ivAdd dt1 dt2) dt3) dt4
        let dxi_in := ivAdd
          (ivSub (ivMul W4_M2 (ivSub Rsig Rs)) (ivMul C_HI gpsig))
          (ivMul C_LO gps)
        some (df_dt, ivMul tI dxi_in)
      | _, _ => none
  | _, _, _ => none

lemma ivFBGrad_ok {tI xiI : IV} {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ)
    {gt gxi : IV} (h : ivFBGrad tI xiI = some (gt, gxi)) :
    gt.contains (F_B_coord_dt t ξ) ∧ gxi.contains (F_B_coord_dxi t ξ) := by
  unfold ivFBGrad at h; dsimp only at h
  have homxi := one_sub_contains hξ
  have hopxi := one_add_contains hξ
  have hsI := ivMul_contains ht homxi
  have hsigI := ivMul_contains ht hopxi
  have h2t := two_mul_contains ht
  cases hgp2t : ivGp ⟨2 * tI.lo, 2 * tI.hi⟩ with
  | none => simp [hgp2t] at h
  | some gp2t =>
    cases hbs : gradBundleIV (ivMul tI ⟨S - xiI.hi, S - xiI.lo⟩) with
    | none => simp [hgp2t, hbs] at h
    | some bs =>
      rcases bs with ⟨gps, ws, wps, es⟩
      cases hbsig : gradBundleIV (ivMul tI ⟨S + xiI.lo, S + xiI.hi⟩) with
      | none => simp [hgp2t, hbs, hbsig] at h
      | some bsig =>
        rcases bsig with ⟨gpsig, wsig, wpsig, esig⟩
        simp only [hgp2t, hbs, hbsig] at h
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
              have ⟨hgpsI, hwsI, hwpsI, _⟩ := gradBundleIV_ok hsI hbs
              have ⟨hgpsigI, hwsigI, hwpsigI, _⟩ := gradBundleIV_ok hsigI hbsig
              have hRI := ivSqrt_ok (ivMul_contains hwsI hwsigI) R hR
              have h2RI := two_mul_contains hRI
              have hRsI := ivDivPos_ok (ivMul_contains hwpsI hwsigI) h2RI Rs hRs
              have hRsigI := ivDivPos_ok (ivMul_contains hwsI hwpsigI) h2RI Rsig hRsig
              constructor
              · have hdt1 : (ivScaleRat 2 1 (ivMul W0_M2 gp2t)).contains (2 * w0_m2 * G_fun_deriv (2 * t)) := by
                  simpa [mul_assoc] using ivScaleRat_contains (num := 2) (den := 1) (by decide)
                    (ivMul_contains W0_M2_contains hgp2tI)
                have hdt2 := ivMul_contains W4_M2_contains
                  (ivAdd_contains (ivMul_contains homxi hRsI) (ivMul_contains hopxi hRsigI))
                have hdt3 : (ivMul C_HI (ivMul ⟨S + xiI.lo, S + xiI.hi⟩ gpsig)).contains
                    (c_hi * (1 + ξ) * G_fun_deriv (t * (1 + ξ))) := by
                  simpa [mul_assoc] using ivMul_contains C_HI_contains (ivMul_contains hopxi hgpsigI)
                have hdt4 : (ivMul C_LO (ivMul ⟨S - xiI.hi, S - xiI.lo⟩ gps)).contains
                    (c_lo * (1 - ξ) * G_fun_deriv (t * (1 - ξ))) := by
                  simpa [mul_assoc] using ivMul_contains C_LO_contains (ivMul_contains homxi hgpsI)
                simpa [F_B_coord_dt] using ivSub_contains (ivSub_contains (ivAdd_contains hdt1 hdt2) hdt3) hdt4
              · have hd1 := ivMul_contains W4_M2_contains (ivSub_contains hRsigI hRsI)
                have hd2 := ivMul_contains C_HI_contains hgpsigI
                have hd3 := ivMul_contains C_LO_contains hgpsI
                simpa [F_B_coord_dxi] using ivMul_contains ht (ivAdd_contains (ivSub_contains hd1 hd2) hd3)

/-! ## 5. 二维紧区域一阶中值证书树验证器 (`checkTreeA` / `checkTreeB`) -/

/-- Milestone 2 二维证书树（纯直接求值 + 一阶中值形式，零 Hessian） -/
inductive CertTreeM2 where
  | direct
  | mv (t0 xi0 : Int)
  | splitT (m : Int) (l r : CertTreeM2)
  | splitXi (m : Int) (l r : CertTreeM2)
  deriving Repr

/-- 通用二维一阶中值叶节点完备性引理（同时供 `checkTreeA_sound` 与 `checkTreeB_sound` 调用） -/
private lemma mv_leaf_sound
    {F F_dt F_dxi : ℝ → ℝ → ℝ}
    (hdt : ∀ {t ξ : ℝ}, 0 < t * (1 - ξ) → 0 < t * (1 + ξ) →
      HasDerivAt (fun u => F u ξ) (F_dt t ξ) t)
    (hdxi : ∀ {t ξ : ℝ}, 0 < t * (1 - ξ) → 0 < t * (1 + ξ) →
      HasDerivAt (fun v => F t v) (F_dxi t ξ) ξ)
    {tI xiI : IV} {t0 xi0 : Int} {f0 gt gxi : IV}
    (hdom : 0 < tI.lo ∧ tI.lo ≤ t0 ∧ t0 ≤ tI.hi ∧
            0 ≤ xiI.lo ∧ xiI.lo ≤ xi0 ∧ xi0 ≤ xiI.hi ∧ xiI.hi < S)
    (hf0I : f0.contains (F ((t0 : ℝ) / SR) ((xi0 : ℝ) / SR)))
    (hgrad_ok : ∀ {u v : ℝ}, tI.contains u → xiI.contains v →
      gt.contains (F_dt u v) ∧ gxi.contains (F_dxi u v))
    (hineq : 0 < f0.lo + (ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩).lo +
                 (ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩).lo)
    {t ξ : ℝ} (ht : tI.contains t) (hξ : xiI.contains ξ) :
    0 ≤ F t ξ := by
  rcases hdom with ⟨ht_pos, ht0_lo, ht0_hi, hxi_nn, hxi0_lo, hxi0_hi, hxi_lt1⟩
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
    have hv1 : v < 1 := lt_of_le_of_lt hv.2
      (by rw [div_lt_one SR_pos]; unfold SR; exact_mod_cast hxi_lt1)
    exact ⟨mul_pos hu0 (by linarith), mul_pos hu0 (by linarith)⟩
  have hdiff_t : ((ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩).lo : ℝ) / SR ≤ F t ξ - F t0R ξ := by
    have hdt_in : (IV.mk (tI.lo - t0) (tI.hi - t0)).contains (t - t0R) := by
      unfold IV.contains; dsimp only; push_cast
      rw [sub_div, sub_div]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases lt_trichotomy t0R t with hlt | heq | hgt
    · have hcont : ContinuousOn (fun u => F u ξ) (Set.Icc t0R t) := fun u hu => by
        have ⟨hs, hσ⟩ := hpos_all u ξ ⟨le_trans ht0_in.1 hu.1, le_trans hu.2 ht.2⟩ hξ
        exact (hdt hs hσ).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F u ξ)
        (fun u => F_dt u ξ) hlt hcont (fun u hu => by
          have ⟨hs, hσ⟩ := hpos_all u ξ ⟨le_trans ht0_in.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) ht.2⟩ hξ
          exact hdt hs hσ)
      have hc_in : tI.contains c := ⟨le_trans ht0_in.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht.2⟩
      have hmul := ivMul_contains (hgrad_ok hc_in hξ).1 hdt_in
      have hrew : F t ξ - F t0R ξ = F_dt c ξ * (t - t0R) := by
        rw [hslope, div_mul_cancel₀ _ (by linarith)]
      rw [hrew]; exact hmul.1
    · rw [heq, sub_self]
      have h0_in : (IV.mk (tI.lo - t0) (tI.hi - t0)).contains (0 : ℝ) := by simpa [heq] using hdt_in
      simpa using (ivMul_contains (hgrad_ok ht hξ).1 h0_in).1
    · have hcont : ContinuousOn (fun u => F u ξ) (Set.Icc t t0R) := fun u hu => by
        have ⟨hs, hσ⟩ := hpos_all u ξ ⟨le_trans ht.1 hu.1, le_trans hu.2 ht0_in.2⟩ hξ
        exact (hdt hs hσ).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F u ξ)
        (fun u => F_dt u ξ) hgt hcont (fun u hu => by
          have ⟨hs, hσ⟩ := hpos_all u ξ ⟨le_trans ht.1 (le_of_lt hu.1), le_trans (le_of_lt hu.2) ht0_in.2⟩ hξ
          exact hdt hs hσ)
      have hc_in : tI.contains c := ⟨le_trans ht.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) ht0_in.2⟩
      have hmul := ivMul_contains (hgrad_ok hc_in hξ).1 hdt_in
      have hrew : F t ξ - F t0R ξ = F_dt c ξ * (t - t0R) := by
        have h1 : F t0R ξ - F t ξ = F_dt c ξ * (t0R - t) := by
          rw [hslope, div_mul_cancel₀ _ (by linarith)]
        linarith
      rw [hrew]; exact hmul.1
  have hdiff_xi : ((ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩).lo : ℝ) / SR ≤ F t0R ξ - F t0R xi0R := by
    have hdxi_in : (IV.mk (xiI.lo - xi0) (xiI.hi - xi0)).contains (ξ - xi0R) := by
      unfold IV.contains; dsimp only; push_cast
      rw [sub_div, sub_div]; exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rcases lt_trichotomy xi0R ξ with hlt | heq | hgt
    · have hcont : ContinuousOn (fun v => F t0R v) (Set.Icc xi0R ξ) := fun v hv => by
        have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in ⟨le_trans hxi0_in.1 hv.1, le_trans hv.2 hξ.2⟩
        exact (hdxi hs hσ).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => F t0R v)
        (fun v => F_dxi t0R v) hlt hcont (fun v hv => by
          have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in ⟨le_trans hxi0_in.1 (le_of_lt hv.1), le_trans (le_of_lt hv.2) hξ.2⟩
          exact hdxi hs hσ)
      have hc_in : xiI.contains c := ⟨le_trans hxi0_in.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hξ.2⟩
      have hmul := ivMul_contains (hgrad_ok ht0_in hc_in).2 hdxi_in
      have hrew : F t0R ξ - F t0R xi0R = F_dxi t0R c * (ξ - xi0R) := by
        rw [hslope, div_mul_cancel₀ _ (by linarith)]
      rw [hrew]; exact hmul.1
    · rw [heq, sub_self]
      have h0_in : (IV.mk (xiI.lo - xi0) (xiI.hi - xi0)).contains (0 : ℝ) := by simpa [heq] using hdxi_in
      simpa using (ivMul_contains (hgrad_ok ht0_in hξ).2 h0_in).1
    · have hcont : ContinuousOn (fun v => F t0R v) (Set.Icc ξ xi0R) := fun v hv => by
        have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in ⟨le_trans hξ.1 hv.1, le_trans hv.2 hxi0_in.2⟩
        exact (hdxi hs hσ).continuousAt.continuousWithinAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun v => F t0R v)
        (fun v => F_dxi t0R v) hgt hcont (fun v hv => by
          have ⟨hs, hσ⟩ := hpos_all t0R v ht0_in ⟨le_trans hξ.1 (le_of_lt hv.1), le_trans (le_of_lt hv.2) hxi0_in.2⟩
          exact hdxi hs hσ)
      have hc_in : xiI.contains c := ⟨le_trans hξ.1 (le_of_lt hc.1), le_trans (le_of_lt hc.2) hxi0_in.2⟩
      have hmul := ivMul_contains (hgrad_ok ht0_in hc_in).2 hdxi_in
      have hrew : F t0R ξ - F t0R xi0R = F_dxi t0R c * (ξ - xi0R) := by
        have h1 : F t0R xi0R - F t0R ξ = F_dxi t0R c * (xi0R - ξ) := by
          rw [hslope, div_mul_cancel₀ _ (by linarith)]
        linarith
      rw [hrew]; exact hmul.1
  have hsum_pos : (0 : ℝ) < ((f0.lo + (ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩).lo +
      (ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩).lo : Int) : ℝ) / SR :=
    div_pos (by exact_mod_cast hineq) SR_pos
  push_cast at hsum_pos
  rw [add_div, add_div] at hsum_pos
  linarith [hf0I.1]

/-- `INEQ A` 二维证书树验证器 -/
def checkTreeA : CertTreeM2 → IV → IV → Bool
  | .direct, tI, xiI =>
    match ivFADirect tI xiI with
    | some fI => decide (0 < fI.lo)
    | none => false
  | .mv t0 xi0, tI, xiI =>
    if 0 < tI.lo ∧ tI.lo ≤ t0 ∧ t0 ≤ tI.hi ∧ 0 ≤ xiI.lo ∧ xiI.lo ≤ xi0 ∧ xi0 ≤ xiI.hi ∧ xiI.hi < S then
      match ivFAPt t0 xi0, ivFAGrad tI xiI with
      | some f0, some (gt, gxi) =>
        let penT := ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩
        let penXi := ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩
        decide (0 < f0.lo + penT.lo + penXi.lo)
      | _, _ => false
    else false
  | .splitT m l r, tI, xiI =>
    if tI.lo ≤ m ∧ m ≤ tI.hi then
      checkTreeA l ⟨tI.lo, m⟩ xiI && checkTreeA r ⟨m, tI.hi⟩ xiI
    else false
  | .splitXi m l r, tI, xiI =>
    if xiI.lo ≤ m ∧ m ≤ xiI.hi then
      checkTreeA l tI ⟨xiI.lo, m⟩ && checkTreeA r tI ⟨m, xiI.hi⟩
    else false

theorem checkTreeA_sound : ∀ (tree : CertTreeM2) (tI xiI : IV),
    checkTreeA tree tI xiI = true →
    ∀ t ξ : ℝ, tI.contains t → xiI.contains ξ → 0 ≤ F_A_coord t ξ
  | .direct, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeA at hchk
    cases hf : ivFADirect tI xiI with
    | none => simp [hf] at hchk
    | some fI =>
      simp only [hf, decide_eq_true_eq] at hchk
      have hfI := ivFADirect_ok ht hξ fI hf
      have hpos : (0 : ℝ) < (fI.lo : ℝ) / SR := div_pos (by exact_mod_cast hchk) SR_pos
      linarith [hfI.1]
  | .mv t0 xi0, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeA at hchk
    split_ifs at hchk with hdom
    cases hf0 : ivFAPt t0 xi0 with
    | none => simp [hf0] at hchk
    | some f0 =>
      cases hgrad : ivFAGrad tI xiI with
      | none => simp [hf0, hgrad] at hchk
      | some gr =>
        rcases gr with ⟨gt, gxi⟩
        simp only [hf0, hgrad, decide_eq_true_eq] at hchk
        exact mv_leaf_sound hasDerivAt_F_A_coord_t hasDerivAt_F_A_coord_xi
          hdom (ivFAPt_ok t0 xi0 f0 hf0) (fun hu hv => ivFAGrad_ok hu hv hgrad) hchk ht hξ
  | .splitT m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeA at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases htm : t ≤ (m : ℝ) / SR
    · exact checkTreeA_sound l ⟨tI.lo, m⟩ xiI hchk.1 t ξ ⟨ht.1, htm⟩ hξ
    · exact checkTreeA_sound r ⟨m, tI.hi⟩ xiI hchk.2 t ξ ⟨le_of_not_ge htm, ht.2⟩ hξ
  | .splitXi m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeA at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases hxim : ξ ≤ (m : ℝ) / SR
    · exact checkTreeA_sound l tI ⟨xiI.lo, m⟩ hchk.1 t ξ ht ⟨hξ.1, hxim⟩
    · exact checkTreeA_sound r tI ⟨m, xiI.hi⟩ hchk.2 t ξ ht ⟨le_of_not_ge hxim, hξ.2⟩

/-- `INEQ B` 二维证书树验证器 -/
def checkTreeB : CertTreeM2 → IV → IV → Bool
  | .direct, tI, xiI =>
    match ivFBDirect tI xiI with
    | some fI => decide (0 < fI.lo)
    | none => false
  | .mv t0 xi0, tI, xiI =>
    if 0 < tI.lo ∧ tI.lo ≤ t0 ∧ t0 ≤ tI.hi ∧ 0 ≤ xiI.lo ∧ xiI.lo ≤ xi0 ∧ xi0 ≤ xiI.hi ∧ xiI.hi < S then
      match ivFBPt t0 xi0, ivFBGrad tI xiI with
      | some f0, some (gt, gxi) =>
        let penT := ivMul gt ⟨tI.lo - t0, tI.hi - t0⟩
        let penXi := ivMul gxi ⟨xiI.lo - xi0, xiI.hi - xi0⟩
        decide (0 < f0.lo + penT.lo + penXi.lo)
      | _, _ => false
    else false
  | .splitT m l r, tI, xiI =>
    if tI.lo ≤ m ∧ m ≤ tI.hi then
      checkTreeB l ⟨tI.lo, m⟩ xiI && checkTreeB r ⟨m, tI.hi⟩ xiI
    else false
  | .splitXi m l r, tI, xiI =>
    if xiI.lo ≤ m ∧ m ≤ xiI.hi then
      checkTreeB l tI ⟨xiI.lo, m⟩ && checkTreeB r tI ⟨m, xiI.hi⟩
    else false

theorem checkTreeB_sound : ∀ (tree : CertTreeM2) (tI xiI : IV),
    checkTreeB tree tI xiI = true →
    ∀ t ξ : ℝ, tI.contains t → xiI.contains ξ → 0 ≤ F_B_coord t ξ
  | .direct, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeB at hchk
    cases hf : ivFBDirect tI xiI with
    | none => simp [hf] at hchk
    | some fI =>
      simp only [hf, decide_eq_true_eq] at hchk
      have hfI := ivFBDirect_ok ht hξ fI hf
      have hpos : (0 : ℝ) < (fI.lo : ℝ) / SR := div_pos (by exact_mod_cast hchk) SR_pos
      linarith [hfI.1]
  | .mv t0 xi0, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeB at hchk
    split_ifs at hchk with hdom
    cases hf0 : ivFBPt t0 xi0 with
    | none => simp [hf0] at hchk
    | some f0 =>
      cases hgrad : ivFBGrad tI xiI with
      | none => simp [hf0, hgrad] at hchk
      | some gr =>
        rcases gr with ⟨gt, gxi⟩
        simp only [hf0, hgrad, decide_eq_true_eq] at hchk
        exact mv_leaf_sound hasDerivAt_F_B_coord_t hasDerivAt_F_B_coord_xi
          hdom (ivFBPt_ok t0 xi0 f0 hf0) (fun hu hv => ivFBGrad_ok hu hv hgrad) hchk ht hξ
  | .splitT m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeB at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases htm : t ≤ (m : ℝ) / SR
    · exact checkTreeB_sound l ⟨tI.lo, m⟩ xiI hchk.1 t ξ ⟨ht.1, htm⟩ hξ
    · exact checkTreeB_sound r ⟨m, tI.hi⟩ xiI hchk.2 t ξ ⟨le_of_not_ge htm, ht.2⟩ hξ
  | .splitXi m l r, tI, xiI, hchk, t, ξ, ht, hξ => by
    unfold checkTreeB at hchk
    split_ifs at hchk with hm
    simp only [Bool.and_eq_true] at hchk
    by_cases hxim : ξ ≤ (m : ℝ) / SR
    · exact checkTreeB_sound l tI ⟨xiI.lo, m⟩ hchk.1 t ξ ht ⟨hξ.1, hxim⟩
    · exact checkTreeB_sound r tI ⟨m, xiI.hi⟩ hchk.2 t ξ ht ⟨le_of_not_ge hxim, hξ.2⟩

end Proposal4_UnionClosed
