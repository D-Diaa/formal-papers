module

public import PaperLib.Geometry.MeanCurvatureBernstein.PolarCaccioppoli

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Jensen Logarithmic Area Bounds, Super-Exponential Blowup Iteration, and Energy Vanishing

Combines the log-weighted polar Caccioppoli inequality with Jensen's inequality for
`ψ(t) = (log (e² + t))²` to obtain Step 2 curvature-integral bounds on `Ω₀(u, r')` in terms of
`D₀(u, r'')`, proves the 1D super-exponential blowup iteration lemma (Step 5), and proves Step 6:
a quadratic area growth bound `A₀(u, r) ≤ C r²` implies `cEnergy u ≡ 0`, hence `u` is affine.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex
open scoped Topology ContDiff RealInnerProductSpace

namespace TauCeti

/-! ### Part 1: Concavity tangent bound for `ψ(t) = (log (e² + t))²` and Step 2 bounds -/

section JensenStep2

/-- Concavity tangent inequality for `ψ(t) = (log (e² + t))²` on `[0, ∞)`:
`(log (e² + t))² ≤ (log (e² + a))² + (2 log (e² + a) / (e² + a)) (t - a)`. -/
theorem sq_log_exp_two_add_le_tangent {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    (Real.log (Real.exp 2 + t)) ^ 2 ≤
      (Real.log (Real.exp 2 + a)) ^ 2 +
        (2 * Real.log (Real.exp 2 + a) / (Real.exp 2 + a)) * (t - a) := by
  let ψ : ℝ → ℝ := fun x ↦ (Real.log (Real.exp 2 + x)) ^ 2
  let ψ' : ℝ → ℝ := fun x ↦ 2 * Real.log (Real.exp 2 + x) / (Real.exp 2 + x)
  have hpos : ∀ x ∈ Ici (0 : ℝ), 0 < Real.exp 2 + x := fun x hx ↦
    add_pos_of_pos_of_nonneg (Real.exp_pos 2) hx
  have hlog2 : ∀ x ∈ Ici (0 : ℝ), 2 ≤ Real.log (Real.exp 2 + x) := fun x hx ↦ by
    have hle : Real.exp 2 ≤ Real.exp 2 + x := le_add_of_nonneg_right hx
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hle
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 2 + y) 1 x :=
      (hasDerivAt_id x).const_add (Real.exp 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.log (Real.exp 2 + y)) (1 / (Real.exp 2 + x)) x :=
      h1.log (hpos x hx).ne'
    have h3 := h2.pow 2
    convert h3 using 1
    dsimp only [ψ']; ring
  have hanti : AntitoneOn ψ' (Ici (0 : ℝ)) := by
    have hdiff : DifferentiableOn ℝ ψ' (interior (Ici (0 : ℝ))) := by
      intro x hx
      rw [interior_Ici] at hx
      have hpx : 0 < Real.exp 2 + x := hpos x hx.le
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 2 + y) 1 x :=
        (hasDerivAt_id x).const_add (Real.exp 2)
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (Real.exp 2 + y))
          (2 * (1 / (Real.exp 2 + x))) x := (h1.log hpx.ne').const_mul 2
      exact (h2.div h1 hpx.ne').differentiableAt.differentiableWithinAt
    have hcont : ContinuousOn ψ' (Ici (0 : ℝ)) := by
      intro x hx
      have hpx : 0 < Real.exp 2 + x := hpos x hx
      have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 2 + y) 1 x :=
        (hasDerivAt_id x).const_add (Real.exp 2)
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (Real.exp 2 + y))
          (2 * (1 / (Real.exp 2 + x))) x := (h1.log hpx.ne').const_mul 2
      exact (h2.div h1 hpx.ne').continuousAt.continuousWithinAt
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont hdiff fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hpx : 0 < Real.exp 2 + x := hpos x hx.le
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp 2 + y) 1 x :=
      (hasDerivAt_id x).const_add (Real.exp 2)
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.log (Real.exp 2 + y))
        (2 * (1 / (Real.exp 2 + x))) x := (h1.log hpx.ne').const_mul 2
    have h3 : HasDerivAt ψ'
        ((2 * (1 / (Real.exp 2 + x)) * (Real.exp 2 + x) - 2 * Real.log (Real.exp 2 + x) * 1) /
          (Real.exp 2 + x) ^ 2) x := h2.div h1 hpx.ne'
    rw [h3.deriv]
    have hnum : 2 * (1 / (Real.exp 2 + x)) * (Real.exp 2 + x) -
        2 * Real.log (Real.exp 2 + x) * 1 ≤ 0 := by
      have hcancel : 2 * (1 / (Real.exp 2 + x)) * (Real.exp 2 + x) = 2 := by
        field_simp [hpx.ne']
      rw [hcancel]
      linarith [hlog2 x hx.le]
    exact div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
  rcases lt_trichotomy a t with hlt | rfl | hgt
  · have hcont : ContinuousOn ψ (Icc a t) := fun x hx ↦
      (hderiv x (ha.trans hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hlt hcont
      (fun x hx ↦ hderiv x (ha.trans hx.1.le))
    have hcle : ψ' c ≤ ψ' a := hanti ha (ha.trans hc.1.le) hc.1.le
    have hdiff : ψ t - ψ a = ψ' c * (t - a) := by
      rw [hslope]; field_simp [(sub_pos.mpr hlt).ne']
    have hmul : ψ' c * (t - a) ≤ ψ' a * (t - a) :=
      mul_le_mul_of_nonneg_right hcle (sub_nonneg.mpr hlt.le)
    change ψ t ≤ ψ a + ψ' a * (t - a)
    linarith
  · simp
  · have hcont : ContinuousOn ψ (Icc t a) := fun x hx ↦
      (hderiv x (ht.trans hx.1)).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt hcont
      (fun x hx ↦ hderiv x (ht.trans hx.1.le))
    have hcge : ψ' a ≤ ψ' c := hanti (ht.trans hc.1.le) ha hc.2.le
    have hdiff : ψ a - ψ t = ψ' c * (a - t) := by
      rw [hslope]; field_simp [(sub_pos.mpr hgt).ne']
    have hmul : ψ' a * (a - t) ≤ ψ' c * (a - t) :=
      mul_le_mul_of_nonneg_right hcge (sub_nonneg.mpr hgt.le)
    change ψ t ≤ ψ a + ψ' a * (t - a)
    linarith

/-- Nonnegativity of the intercept `ψ(a) - a ψ'(a) ≥ 0` for `a ≥ 0`. -/
theorem sq_log_exp_two_add_sub_mul_deriv_nonneg {a : ℝ} (ha : 0 ≤ a) :
    0 ≤ (Real.log (Real.exp 2 + a)) ^ 2 -
      a * (2 * Real.log (Real.exp 2 + a) / (Real.exp 2 + a)) := by
  have hpos : 0 < Real.exp 2 + a := add_pos_of_pos_of_nonneg (Real.exp_pos 2) ha
  have hlog2 : 2 ≤ Real.log (Real.exp 2 + a) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) (le_add_of_nonneg_right ha)
  have hfrac : 2 * a / (Real.exp 2 + a) ≤ 2 := by
    rw [div_le_iff₀ hpos]; linarith [Real.exp_pos 2]
  have hfac : (Real.log (Real.exp 2 + a)) ^ 2 -
      a * (2 * Real.log (Real.exp 2 + a) / (Real.exp 2 + a)) =
      Real.log (Real.exp 2 + a) * (Real.log (Real.exp 2 + a) - 2 * a / (Real.exp 2 + a)) := by
    ring
  rw [hfac]
  exact mul_nonneg (by linarith) (by linarith)

/-- Area bound `volume (Ω₀(u, r)) ≤ π r²` with finiteness. -/
theorem volume_cOriginComp_toReal_le (u : ℂ → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (cOriginComp u r) ≠ ⊤ ∧ (volume (cOriginComp u r)).toReal ≤ Real.pi * r ^ 2 := by
  have hle : volume (cOriginComp u r) ≤ volume (ball (0 : ℂ) r) :=
    measure_mono (cOriginComp_subset_ball hr)
  have hball : volume (ball (0 : ℂ) r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
    rw [Complex.volume_ball, ENNReal.ofReal_mul Real.pi_pos.le,
      ENNReal.ofReal_pow hr.le, mul_comm, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [hball] at hle
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle, ?_⟩
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal (by positivity)] at hto

/-- Jensen + ball-volume bound:
`∫_{Ω₀(u, r)} (log (e² + W_u))² ≤ π r² (log (e² + D₀(u, r)))²`. -/
theorem integral_sq_log_cAreaElem_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    {r : ℝ} (hr : 0 < r) :
    (∫ z in cOriginComp u r, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) ≤
      Real.pi * r ^ 2 * (Real.log (Real.exp 2 + cAreaDensity u r)) ^ 2 := by
  have hopen : IsOpen (cOriginComp u r) := isOpen_cOriginComp hu.continuous r
  have ⟨hfin, hvol_le⟩ := volume_cOriginComp_toReal_le u hr
  have hW_cont : Continuous (cAreaElem u) := (contDiff_cAreaElem (n := 0) hu).continuous
  have hW_int : IntegrableOn (cAreaElem u) (cOriginComp u r) :=
    (hW_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ((cOriginComp_subset_ball hr).trans ball_subset_closedBall)
  have hlogW_cont : Continuous (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) :=
    ((continuous_const.add hW_cont).log fun z ↦
      ne_of_gt (add_pos (Real.exp_pos 2) (cAreaElem_pos u z))).pow 2
  have hlogW_int : IntegrableOn (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2)
      (cOriginComp u r) :=
    (hlogW_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ((cOriginComp_subset_ball hr).trans ball_subset_closedBall)
  have hA_nn : 0 ≤ cOriginArea u r := by
    rw [cOriginArea_def]
    exact setIntegral_nonneg hopen.measurableSet fun z _ ↦ (cAreaElem_pos u z).le
  set V := Real.pi * r ^ 2
  have hV_pos : 0 < V := by positivity
  set a := cOriginArea u r / V
  have ha : 0 ≤ a := div_nonneg hA_nn hV_pos.le
  set α := (Real.log (Real.exp 2 + a)) ^ 2 -
    a * (2 * Real.log (Real.exp 2 + a) / (Real.exp 2 + a))
  set β := 2 * Real.log (Real.exp 2 + a) / (Real.exp 2 + a)
  have hα_nn : 0 ≤ α := sq_log_exp_two_add_sub_mul_deriv_nonneg ha
  have hpt : ∀ z ∈ cOriginComp u r,
      (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 ≤ α + β * cAreaElem u z := by
    intro z _
    have ht := sq_log_exp_two_add_le_tangent ha (cAreaElem_pos u z).le
    dsimp only [α, β]; linarith
  have hInt_rhs : IntegrableOn (fun z ↦ α + β * cAreaElem u z) (cOriginComp u r) :=
    (integrableOn_const hfin).add (hW_int.const_mul β)
  have hstep1 : (∫ z in cOriginComp u r, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) ≤
      α * (volume (cOriginComp u r)).toReal + β * cOriginArea u r := by
    calc (∫ z in cOriginComp u r, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2)
        ≤ ∫ z in cOriginComp u r, (α + β * cAreaElem u z) :=
          setIntegral_mono_on hlogW_int hInt_rhs hopen.measurableSet hpt
      _ = (∫ _z in cOriginComp u r, α) + ∫ z in cOriginComp u r, β * cAreaElem u z :=
          integral_add (integrableOn_const hfin) (hW_int.const_mul β)
      _ = α * (volume (cOriginComp u r)).toReal + β * cOriginArea u r := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, integral_const_mul,
            ← cOriginArea_def, mul_comm α]
  have hstep2 : α * (volume (cOriginComp u r)).toReal + β * cOriginArea u r ≤
      V * (Real.log (Real.exp 2 + a)) ^ 2 := by
    have hmul : α * (volume (cOriginComp u r)).toReal ≤ α * V :=
      mul_le_mul_of_nonneg_left hvol_le hα_nn
    have hA_eq : cOriginArea u r = a * V := by dsimp only [a]; field_simp [hV_pos.ne']
    have hid : α * V + β * (a * V) = V * (Real.log (Real.exp 2 + a)) ^ 2 := by
      dsimp only [α, β]; ring
    rw [hA_eq]; linarith [hmul, hid]
  have ha_le : a ≤ cAreaDensity u r := by
    rw [cAreaDensity_def]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    dsimp only [a, V]
    rw [show Real.pi * r ^ 2 = r ^ 2 * Real.pi by ring, ← div_div]
    exact div_le_self (div_nonneg hA_nn (sq_nonneg r)) hpi
  have hlog_le : Real.log (Real.exp 2 + a) ≤ Real.log (Real.exp 2 + cAreaDensity u r) :=
    Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 2) ha) (by linarith)
  have hlog_nn : 0 ≤ Real.log (Real.exp 2 + a) :=
    Real.log_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)])
  have hsq_le : (Real.log (Real.exp 2 + a)) ^ 2 ≤
      (Real.log (Real.exp 2 + cAreaDensity u r)) ^ 2 :=
    (sq_le_sq₀ hlog_nn (hlog_nn.trans hlog_le)).mpr hlog_le
  exact (hstep1.trans hstep2).trans (mul_le_mul_of_nonneg_left hsq_le hV_pos.le)

private theorem continuous_cInvMetricForm_grad {u ζ : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    (hζ : ContDiff ℝ 1 ζ) :
    Continuous (fun z ↦ cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
  have heq : (fun z ↦ cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) =
      fun z ↦ ((1 + cDerivY u z ^ 2) * cDerivX ζ z ^ 2 -
        2 * cDerivX u z * cDerivY u z * cDerivX ζ z * cDerivY ζ z +
        (1 + cDerivX u z ^ 2) * cDerivY ζ z ^ 2) / cAreaElem u z ^ 2 :=
    funext fun z ↦ cInvMetricForm_apply u z (cDerivX ζ z) (cDerivY ζ z)
  rw [heq]
  have hW := (contDiff_cAreaElem (n := 0) hu).continuous
  have hux := (contDiff_cDerivX (n := 0) hu).continuous
  have huy := (contDiff_cDerivY (n := 0) hu).continuous
  have hζx := (contDiff_cDerivX (n := 0) hζ).continuous
  have hζy := (contDiff_cDerivY (n := 0) hζ).continuous
  exact (((((continuous_const.add (huy.pow 2)).mul (hζx.pow 2)).sub
    ((((continuous_const.mul hux).mul huy).mul hζx).mul hζy)).add
    ((continuous_const.add (hux.pow 2)).mul (hζy.pow 2))).div (hW.pow 2)
      fun z ↦ pow_ne_zero 2 (cAreaElem_pos u z).ne')

/-- The squared norm of the second fundamental form `cEnergy u = H² - 2 K` is nonnegative. -/
theorem cEnergy_nonneg {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (z : ℂ) : 0 ≤ cEnergy u z := by
  have hJ : 0 ≤ cInvMetricForm u z (cDerivX (cStereo1 u) z) (cDerivY (cStereo1 u) z) +
      cInvMetricForm u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z) :=
    add_nonneg (cInvMetricForm_nonneg _ _ _ _) (cInvMetricForm_nonneg _ _ _ _)
  rw [cStereoEnergy_eq hu z] at hJ
  have hpos : 0 < cAreaElem u z ^ 2 / (cAreaElem u z + 1) ^ 2 := by
    have := cAreaElem_pos u z; positivity
  exact nonneg_of_mul_nonneg_left (by simpa [mul_div_assoc] using hJ) hpos

/-- **Step 2 curvature-integral bounds** on `Ω₀(u, r')` (`0 < r' < r''`) in terms of
`D₀(u, r'')`, given `E_u ≤ Λ (-K_u)` and a bound `M` on `|deriv Real.smoothTransition|`. -/
theorem step2_curvature_bounds {u : ℂ → ℝ} {Λ r' r'' M : ℝ}
    (hu : ContDiff ℝ 2 u) (hΛ : 0 < Λ) (hqr : ∀ z, cEnergy u z ≤ Λ * (-cGaussCurv u z))
    (hr' : 0 < r') (hlt : r' < r'') (hMpos : 0 < M)
    (hM : ∀ s : ℝ, |deriv Real.smoothTransition s| ≤ M) :
    let Q := 512 * Real.pi * Λ * M ^ 2 * (r'' / (r'' - r')) ^ 2 *
      (Real.log (Real.exp 2 + cAreaDensity u r'')) ^ 2
    (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2) ≤ Q ∧
    (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z) ≤ Q ∧
    (∫ z in cOriginComp u r', √(cEnergy u z) * cAreaElem u z) ≤ r' * √(Real.pi * Λ * Q) ∧
    (∫ z in cOriginComp u r', |cMeanCurv u z| * cAreaElem u z) ≤
      r' * √(Real.pi * Λ * Q) := by
  intro Q
  have hr'' : 0 < r'' := hr'.trans hlt
  set r_m := (r' + r'') / 2
  have h1m : r' < r_m := by dsimp only [r_m]; linarith
  have hm2 : r_m < r'' := by dsimp only [r_m]; linarith
  set ζ := cRadialCutoff u r' r_m r''
  have hζ_cd : ContDiff ℝ 1 ζ := (contDiff_cRadialCutoff hu hr' h1m hm2).of_le (by norm_num)
  have hζ_cs : HasCompactSupport ζ := hasCompactSupport_cRadialCutoff hr''
  have hcacc := caccioppoli_log_weighted hu hζ_cd hζ_cs hΛ hqr
  have hW_cont : Continuous (cAreaElem u) := (contDiff_cAreaElem (n := 1) hu).continuous
  have hK_cont : Continuous (cGaussCurv u) := by
    have heq : cGaussCurv u = fun z ↦
        (cDerivX (cDerivX u) z * cDerivY (cDerivY u) z - cDerivY (cDerivX u) z ^ 2) /
          cAreaElem u z ^ 4 := by
      ext z
      rw [cGaussCurv_apply, cDerivXX_apply, cDerivYY_apply, cDerivXY_apply,
        ← cDerivX_apply, ← cDerivY_apply, ← cDerivY_apply]
    rw [heq]
    have hxx := (contDiff_cDerivX (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hxy := (contDiff_cDerivY (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hyy := (contDiff_cDerivY (n := 0) (contDiff_cDerivY (n := 1) hu)).continuous
    exact ((hxx.mul hyy).sub (hxy.pow 2)).div (hW_cont.pow 4)
      fun z ↦ pow_ne_zero 4 (cAreaElem_pos u z).ne'
  have hH_cont : Continuous (cMeanCurv u) := by
    have heq : cMeanCurv u = fun z ↦
        ((1 + cDerivY u z ^ 2) * cDerivX (cDerivX u) z -
          2 * cDerivX u z * cDerivY u z * cDerivY (cDerivX u) z +
          (1 + cDerivX u z ^ 2) * cDerivY (cDerivY u) z) / cAreaElem u z ^ 3 := by
      ext z
      rw [cMeanCurv_apply, cDerivXX_apply, cDerivYY_apply, cDerivXY_apply,
        ← cDerivX_apply, ← cDerivY_apply, ← cDerivY_apply]
    rw [heq]
    have hux := (contDiff_cDerivX (n := 1) hu).continuous
    have huy := (contDiff_cDerivY (n := 1) hu).continuous
    have hxx := (contDiff_cDerivX (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hxy := (contDiff_cDerivY (n := 0) (contDiff_cDerivX (n := 1) hu)).continuous
    have hyy := (contDiff_cDerivY (n := 0) (contDiff_cDerivY (n := 1) hu)).continuous
    exact ((((continuous_const.add (huy.pow 2)).mul hxx).sub
      (((continuous_const.mul hux).mul huy).mul hxy)).add
      ((continuous_const.add (hux.pow 2)).mul hyy)).div (hW_cont.pow 3)
        fun z ↦ pow_ne_zero 3 (cAreaElem_pos u z).ne'
  have hE_cont : Continuous (cEnergy u) := by
    have heq : cEnergy u = fun z ↦ cMeanCurv u z ^ 2 - 2 * cGaussCurv u z :=
      funext fun z ↦ cEnergy_apply u z
    rw [heq]; exact (hH_cont.pow 2).sub (continuous_const.mul hK_cont)
  have hE_nn : ∀ z, 0 ≤ cEnergy u z := cEnergy_nonneg hu
  have hK_nn : ∀ z, 0 ≤ -cGaussCurv u z := fun z ↦
    nonneg_of_mul_nonneg_right ((hE_nn z).trans (hqr z)) hΛ
  have hopen' : IsOpen (cOriginComp u r') := isOpen_cOriginComp hu.continuous r'
  have hopen'' : IsOpen (cOriginComp u r'') := isOpen_cOriginComp hu.continuous r''
  have hgrad_le : ∀ z, cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) ≤
      (4 * M / (r'' - r')) ^ 2 := by
    intro z
    have h1 := cInvMetricForm_cRadialCutoff_le hu hr' h1m hm2 hM z
    have h2 : 2 * M * r_m / (r_m ^ 2 - r' ^ 2) ≤ 4 * M / (r'' - r') := by
      have hden1 : 0 < r_m ^ 2 - r' ^ 2 := by nlinarith
      have hden2 : 0 < r'' - r' := sub_pos.mpr hlt
      rw [div_le_div_iff₀ hden1 hden2]
      have hfac : r_m ^ 2 - r' ^ 2 = (r_m - r') * (r_m + r') := by ring
      have hdiff : r_m - r' = (r'' - r') / 2 := by dsimp only [r_m]; ring
      rw [hfac, hdiff]
      have hpos : 0 < 2 * M * (r'' - r') * r' := by positivity
      linarith
    have hnn : 0 ≤ 2 * M * r_m / (r_m ^ 2 - r' ^ 2) := div_nonneg (by positivity) (by nlinarith)
    exact h1.trans ((sq_le_sq₀ hnn (hnn.trans h2)).mpr h2)
  have hInt_KW2_c : Integrable (fun z ↦ ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2) :=
    (((hζ_cd.continuous.pow 2).mul hK_cont.neg).mul (hW_cont.pow 2)
      ).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact fun z hz ↦
        subset_tsupport ζ fun h0 ↦ hz (by simp [h0]))
  have hInt_KW2_r' : IntegrableOn (fun z ↦ (-cGaussCurv u z) * cAreaElem u z ^ 2)
      (cOriginComp u r') :=
    ((hK_cont.neg.mul (hW_cont.pow 2)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r')).mono_set
      ((cOriginComp_subset_ball hr').trans ball_subset_closedBall)
  have hInt_logW_r'' : IntegrableOn (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2)
      (cOriginComp u r'') :=
    ((((continuous_const.add hW_cont).log fun z ↦
      ne_of_gt (add_pos (Real.exp_pos 2) (cAreaElem_pos u z))).pow 2).continuousOn
      |>.integrableOn_compact (isCompact_closedBall 0 r'')).mono_set
      ((cOriginComp_subset_ball hr'').trans ball_subset_closedBall)
  -- (a) `∫_{Ω₀(r')} (-K_u) W² ≤ Q`.
  have hQ_a : (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2) ≤ Q := by
    have h1 : (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2) ≤
        ∫ z : ℂ, ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2 := by
      have heq_r' : (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2) =
          ∫ z in cOriginComp u r', ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2 :=
        setIntegral_congr_fun hopen'.measurableSet fun z hz ↦ by
          dsimp only [ζ]; rw [cRadialCutoff_eq_one hr' h1m hm2 hz]; ring
      rw [heq_r']
      have hle : (∫ z in cOriginComp u r', ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2) ≤
          ∫ z in univ, ζ z ^ 2 * (-cGaussCurv u z) * cAreaElem u z ^ 2 :=
        setIntegral_mono_set hInt_KW2_c.integrableOn
          (Eventually.of_forall fun z ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (hK_nn z))
            (sq_nonneg _))
          (Eventually.of_forall (subset_univ _))
      rwa [setIntegral_univ] at hle
    have h2 : (∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) ≤
        (4 * M / (r'' - r')) ^ 2 *
          ∫ z in cOriginComp u r'', (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 := by
      have hrestrict : (∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
            cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) =
          ∫ z in cOriginComp u r'', (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
            cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
        obtain ⟨hx, hy⟩ := cRadialCutoff_deriv_eq_zero_of_notMem hu hr' h1m hm2 hz
        simp [ζ, cInvMetricForm_apply, hx, hy]
      rw [hrestrict, ← integral_const_mul]
      have hInt_L : IntegrableOn (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) (cOriginComp u r'') := by
        have hc : Continuous (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
            cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) := by
          have hlogc : Continuous (fun z ↦ (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) :=
            ((continuous_const.add hW_cont).log fun z ↦
              ne_of_gt (add_pos (Real.exp_pos 2) (cAreaElem_pos u z))).pow 2
          exact hlogc.mul (continuous_cInvMetricForm_grad (hu.of_le (by norm_num)) hζ_cd)
        exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 r'')).mono_set
          ((cOriginComp_subset_ball hr'').trans ball_subset_closedBall)
      exact setIntegral_mono_on hInt_L (hInt_logW_r''.const_mul _) hopen''.measurableSet
        fun z _ ↦ by
          rw [mul_comm ((4 * M / (r'' - r')) ^ 2)]
          exact mul_le_mul_of_nonneg_left (hgrad_le z) (sq_nonneg _)
    have hj := integral_sq_log_cAreaElem_le (hu.of_le (by norm_num)) hr''
    calc (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2)
        ≤ 32 * Λ * ∫ z : ℂ, (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2 *
            cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := h1.trans hcacc
      _ ≤ 32 * Λ * ((4 * M / (r'' - r')) ^ 2 *
            ∫ z in cOriginComp u r'', (Real.log (Real.exp 2 + cAreaElem u z)) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 32 * Λ * ((4 * M / (r'' - r')) ^ 2 *
            (Real.pi * r'' ^ 2 * (Real.log (Real.exp 2 + cAreaDensity u r'')) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (sq_nonneg _)) (by positivity)
      _ = Q := by dsimp only [Q]; ring
  -- (b) `∫_{Ω₀(r')} (-K_u) W ≤ Q`.
  have hQ_b : (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z) ≤ Q := by
    have hInt_KW : IntegrableOn (fun z ↦ (-cGaussCurv u z) * cAreaElem u z)
        (cOriginComp u r') :=
      ((hK_cont.neg.mul hW_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r')).mono_set
        ((cOriginComp_subset_ball hr').trans ball_subset_closedBall)
    have hmono : (∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z) ≤
        ∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2 :=
      setIntegral_mono_on hInt_KW hInt_KW2_r' hopen'.measurableSet fun z _ ↦ by
        have hW_sq : cAreaElem u z ≤ cAreaElem u z ^ 2 := by nlinarith [one_le_cAreaElem u z]
        exact mul_le_mul_of_nonneg_left hW_sq (hK_nn z)
    exact hmono.trans hQ_a
  -- (c) `∫_{Ω₀(r')} √E_u W ≤ r' √(π Λ Q)`.
  have hInt_sqE : IntegrableOn (fun z ↦ √(cEnergy u z) * cAreaElem u z) (cOriginComp u r') :=
    ((hE_cont.sqrt.mul hW_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r')).mono_set
      ((cOriginComp_subset_ball hr').trans ball_subset_closedBall)
  have hQ_c : (∫ z in cOriginComp u r', √(cEnergy u z) * cAreaElem u z) ≤
      r' * √(Real.pi * Λ * Q) := by
    have ⟨hfin', hvol'⟩ := volume_cOriginComp_toReal_le u hr'
    have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
    set I := ∫ z in cOriginComp u r', √(cEnergy u z) * cAreaElem u z
    have hI_nn : 0 ≤ I := setIntegral_nonneg hopen'.measurableSet fun z _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (cAreaElem_pos u z).le
    have hamgm : ∀ t > 0, I ≤ t / 2 * (Real.pi * r' ^ 2) + (Λ * Q) / (2 * t) := by
      intro t ht
      have hpt : ∀ z ∈ cOriginComp u r',
          √(cEnergy u z) * cAreaElem u z ≤
            t / 2 + Λ / (2 * t) * ((-cGaussCurv u z) * cAreaElem u z ^ 2) := by
        intro z _
        have hsq : (√(cEnergy u z) * cAreaElem u z) ^ 2 = cEnergy u z * cAreaElem u z ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (hE_nn z)]
        have hqrW : cEnergy u z * cAreaElem u z ^ 2 ≤
            Λ * ((-cGaussCurv u z) * cAreaElem u z ^ 2) := by
          have := hqr z; nlinarith [sq_nonneg (cAreaElem u z)]
        have ham : 0 ≤ (t * 1 - √(cEnergy u z) * cAreaElem u z) ^ 2 := sq_nonneg _
        have h1 : √(cEnergy u z) * cAreaElem u z ≤
            t / 2 + (cEnergy u z * cAreaElem u z ^ 2) / (2 * t) := by
          have h2 : 2 * t * (√(cEnergy u z) * cAreaElem u z) ≤
              t ^ 2 + cEnergy u z * cAreaElem u z ^ 2 := by nlinarith
          have h3 : (2 * t * (√(cEnergy u z) * cAreaElem u z)) / (2 * t) ≤
              (t ^ 2 + cEnergy u z * cAreaElem u z ^ 2) / (2 * t) :=
            div_le_div_of_nonneg_right h2 (by positivity)
          have hL : (2 * t * (√(cEnergy u z) * cAreaElem u z)) / (2 * t) =
              √(cEnergy u z) * cAreaElem u z := by field_simp [ht.ne']
          have hR : (t ^ 2 + cEnergy u z * cAreaElem u z ^ 2) / (2 * t) =
              t / 2 + (cEnergy u z * cAreaElem u z ^ 2) / (2 * t) := by field_simp [ht.ne']
          linarith
        have h2 : (cEnergy u z * cAreaElem u z ^ 2) / (2 * t) ≤
            Λ / (2 * t) * ((-cGaussCurv u z) * cAreaElem u z ^ 2) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hqrW (by positivity)
        linarith
      calc I ≤ ∫ z in cOriginComp u r',
              (t / 2 + Λ / (2 * t) * ((-cGaussCurv u z) * cAreaElem u z ^ 2)) :=
            setIntegral_mono_on hInt_sqE
              ((integrableOn_const hfin').add (hInt_KW2_r'.const_mul _)) hopen'.measurableSet hpt
        _ = t / 2 * (volume (cOriginComp u r')).toReal +
              Λ / (2 * t) * ∫ z in cOriginComp u r', (-cGaussCurv u z) * cAreaElem u z ^ 2 := by
            rw [integral_add (integrableOn_const hfin') (hInt_KW2_r'.const_mul _),
              setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm (t / 2),
              integral_const_mul]
        _ ≤ t / 2 * (Real.pi * r' ^ 2) + Λ / (2 * t) * Q :=
            add_le_add (mul_le_mul_of_nonneg_left hvol' (by positivity))
              (mul_le_mul_of_nonneg_left hQ_a (by positivity))
        _ = t / 2 * (Real.pi * r' ^ 2) + (Λ * Q) / (2 * t) := by ring
    have hsq := sq_le_mul_of_forall_amgm hI_nn (by positivity) (by positivity) hamgm
    have hrhs : Real.pi * r' ^ 2 * (Λ * Q) = (r' * √(Real.pi * Λ * Q)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hrhs] at hsq
    exact (sq_le_sq₀ hI_nn (by positivity)).mp hsq
  -- (d) `∫_{Ω₀(r')} |H_u| W ≤ r' √(π Λ Q)`.
  have hQ_d : (∫ z in cOriginComp u r', |cMeanCurv u z| * cAreaElem u z) ≤
      r' * √(Real.pi * Λ * Q) := by
    have hInt_H : IntegrableOn (fun z ↦ |cMeanCurv u z| * cAreaElem u z) (cOriginComp u r') :=
      ((hH_cont.abs.mul hW_cont).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r')).mono_set
        ((cOriginComp_subset_ball hr').trans ball_subset_closedBall)
    have hle : (∫ z in cOriginComp u r', |cMeanCurv u z| * cAreaElem u z) ≤
        ∫ z in cOriginComp u r', √(cEnergy u z) * cAreaElem u z :=
      setIntegral_mono_on hInt_H hInt_sqE hopen'.measurableSet fun z _ ↦ by
        have hH2 : cMeanCurv u z ^ 2 ≤ cEnergy u z := by
          rw [cEnergy_apply]; linarith [hK_nn z]
        have hH_le : |cMeanCurv u z| ≤ √(cEnergy u z) := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hH2
        exact mul_le_mul_of_nonneg_right hH_le (cAreaElem_pos u z).le
    exact hle.trans hQ_c
  exact ⟨hQ_a, hQ_b, hQ_c, hQ_d⟩

end JensenStep2

/-! ### Part 2: Step 5 — 1D super-exponential blowup iteration lemma -/

section SuperExpBlowup

private theorem nat_two_pow_ge_cubic (k : ℕ) :
    (k + 2) ^ 2 * (k + 1) ≤ 16 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hstep : (k + 4 + 2) ^ 2 * (k + 4 + 1) ≤ 2 * ((k + 3 + 2) ^ 2 * (k + 3 + 1)) := by
        nlinarith
      calc (k + 4 + 2) ^ 2 * (k + 4 + 1)
          ≤ 2 * ((k + 3 + 2) ^ 2 * (k + 3 + 1)) := hstep
        _ ≤ 2 * (16 * 2 ^ (k + 3)) := Nat.mul_le_mul_left 2 ih
        _ = 16 * 2 ^ (k + 4) := by ring

private theorem blowup_rad_bounds {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let θ : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2) ^ 2)
    let rad : ℕ → ℝ := Nat.rec r₀ (fun k prev ↦ (1 + θ k) * prev)
    (∀ k : ℕ, θ k ∈ Ioo (0 : ℝ) 1) ∧
    (∀ k : ℕ, r₀ ≤ rad k) ∧
    (∀ k : ℕ, rad k ≤ 4 * r₀) := by
  intro θ rad
  have hrad0 : rad 0 = r₀ := rfl
  have hθ_mem : ∀ k : ℕ, θ k ∈ Ioo (0 : ℝ) 1 := fun k ↦ by
    have hk : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨by dsimp only [θ]; positivity, ?_⟩
    dsimp only [θ]; rw [div_lt_one (by positivity)]; nlinarith
  have hrad_ge : ∀ k : ℕ, r₀ ≤ rad k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      change r₀ ≤ (1 + θ k) * rad k
      have hθ0 := (hθ_mem k).1
      nlinarith
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ hr₀.trans_le (hrad_ge k)
  have hrad_le_exp : ∀ k : ℕ, rad k ≤ Real.exp (1 - 1 / ((k : ℝ) + 2)) * r₀ := by
    intro k
    induction k with
    | zero =>
      rw [hrad0, Nat.cast_zero]
      have h1 : (1 : ℝ) ≤ Real.exp (1 - 1 / (0 + 2)) := Real.one_le_exp (by norm_num)
      nlinarith
    | succ k ih =>
      change (1 + θ k) * rad k ≤ Real.exp (1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) * r₀
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hθ_le : θ k ≤ 1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3) := by
        dsimp only [θ]
        rw [div_sub_div _ _ (by linarith) (by linarith)]
        have hnum : (1 : ℝ) * ((k : ℝ) + 3) - ((k : ℝ) + 2) * 1 = 1 := by ring
        rw [hnum]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
      have h1_le : 1 + θ k ≤ Real.exp (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) :=
        (Real.add_one_le_exp (θ k)).trans' (by linarith) |>.trans (Real.exp_le_exp.mpr hθ_le)
      calc (1 + θ k) * rad k
          ≤ Real.exp (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) *
              (Real.exp (1 - 1 / ((k : ℝ) + 2)) * r₀) :=
            mul_le_mul h1_le ih (hrad_pos k).le (Real.exp_pos _).le
        _ = (Real.exp (1 / ((k : ℝ) + 2) - 1 / ((k : ℝ) + 3)) *
              Real.exp (1 - 1 / ((k : ℝ) + 2))) * r₀ := by ring
        _ = Real.exp (1 - 1 / (((k + 1 : ℕ) : ℝ) + 2)) * r₀ := by
            rw [← Real.exp_add]; congr 2; push_cast; ring
  have hrad_le4 : ∀ k : ℕ, rad k ≤ 4 * r₀ := fun k ↦ by
    have he1 : Real.exp 1 ≤ 4 := by
      have h12 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h12
      have he12 : Real.exp (1 / 2) ≤ 2 := by
        rw [le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h12; linarith
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by ring, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2)]
    have hexp_le : Real.exp (1 - 1 / ((k : ℝ) + 2)) ≤ 4 :=
      (Real.exp_le_exp.mpr (sub_le_self 1 (div_nonneg zero_le_one (by positivity)))).trans he1
    exact (hrad_le_exp k).trans (mul_le_mul_of_nonneg_right hexp_le hr₀.le)
  exact ⟨hθ_mem, hrad_ge, hrad_le4⟩

private theorem blowup_step_ineq {C₀ S M yk yk1 : ℝ} {k : ℕ}
    (hC0_ge1 : 1 ≤ C₀) (hS_def : S = 128 * (2 * C₀ + 1)) (hM_def : M = S ^ 4)
    (hyk1_ge : Real.exp 2 ≤ yk1) (hyk_ge : M * (4 : ℝ) ^ k ≤ yk)
    (hrec : yk ≤ 2 * C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log yk1) ^ 2) :
    M * (4 : ℝ) ^ (k + 1) ≤ yk1 := by
  have hS_ge : 128 ≤ S := by linarith
  have hS_pos : 0 < S := by linarith
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
  have hlog_ge2 : 2 ≤ Real.log yk1 := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hyk1_ge
  have hlog_pos : 0 < Real.log yk1 := by linarith
  have hy_upper : M * (4 : ℝ) ^ k ≤ 2 * C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log yk1) ^ 2 :=
    hyk_ge.trans hrec
  have h2C0_le : 2 * C₀ ≤ (2 * C₀ + 1) ^ 2 := by nlinarith
  have hsq_bound : (S ^ 2 * (2 : ℝ) ^ k / ((2 * C₀ + 1) * ((k : ℝ) + 2) ^ 2)) ^ 2 ≤
      (Real.log yk1) ^ 2 := by
    have hden : 0 < ((2 * C₀ + 1) * ((k : ℝ) + 2) ^ 2) ^ 2 := by positivity
    rw [div_pow, div_le_iff₀ hden]
    have hL : (S ^ 2 * (2 : ℝ) ^ k) ^ 2 = M * (4 : ℝ) ^ k := by
      have h2k : (2 : ℝ) ^ (k * 2) = (2 ^ 2) ^ k := by rw [mul_comm, pow_mul]
      rw [hM_def, mul_pow, ← pow_mul, ← pow_mul, h2k]; norm_num
    rw [hL]
    calc M * (4 : ℝ) ^ k
        ≤ 2 * C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log yk1) ^ 2 := hy_upper
      _ ≤ (2 * C₀ + 1) ^ 2 * ((k : ℝ) + 2) ^ 4 * (Real.log yk1) ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h2C0_le (by positivity)) (sq_nonneg _)
      _ = (Real.log yk1) ^ 2 * ((2 * C₀ + 1) * ((k : ℝ) + 2) ^ 2) ^ 2 := by ring
  have hlog_lower :
      S ^ 2 * (2 : ℝ) ^ k / ((2 * C₀ + 1) * ((k : ℝ) + 2) ^ 2) ≤ Real.log yk1 :=
    (sq_le_sq₀ (by positivity) hlog_pos.le).mp hsq_bound
  have hS_simp : S ^ 2 * (2 : ℝ) ^ k / ((2 * C₀ + 1) * ((k : ℝ) + 2) ^ 2) =
      128 * S * (2 : ℝ) ^ k / ((k : ℝ) + 2) ^ 2 := by
    have hne : 2 * C₀ + 1 ≠ 0 := by linarith
    rw [sq, hS_def]; field_simp [hne, hk2_pos.ne']
  rw [hS_simp] at hlog_lower
  have hnat : ((k : ℝ) + 2) ^ 2 * ((k : ℝ) + 1) ≤ 16 * (2 : ℝ) ^ k := by
    exact_mod_cast nat_two_pow_ge_cubic k
  have h8S : 8 * S * ((k : ℝ) + 1) ≤ 128 * S * (2 : ℝ) ^ k / ((k : ℝ) + 2) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hk2_pos)]; nlinarith
  have h4S : 4 * S + 4 * ((k : ℝ) + 1) ≤ 8 * S * ((k : ℝ) + 1) := by nlinarith
  have hlogS : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS_pos).trans (by linarith)
  have hlog4 : Real.log 4 ≤ 4 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hM4 :
      Real.log (M * (4 : ℝ) ^ (k + 1)) = 4 * Real.log S + ((k : ℝ) + 1) * Real.log 4 := by
    rw [hM_def, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  have hlog_tgt : Real.log (M * (4 : ℝ) ^ (k + 1)) ≤ Real.log yk1 := by
    rw [hM4]
    have hmul4 : ((k : ℝ) + 1) * Real.log 4 ≤ 4 * ((k : ℝ) + 1) := by nlinarith
    linarith
  have hy_pos : 0 < yk1 := (Real.exp_pos 2).trans_le hyk1_ge
  exact (Real.log_le_log_iff (by positivity) hy_pos).mp hlog_tgt

/-- **Step 5 (Super-exponential blowup iteration)**: if `D : (0, ∞) → [0, ∞)` satisfies
`D(r) ≤ (s / r)² D(s)` for `0 < r ≤ s` and
`D(r) ≤ A + (B / θ²) (log (e² + D((1 + θ) r)))²` for all `r > 0` and `θ ∈ (0, 1)`,
then `D` is globally bounded on `(0, ∞)`. -/
theorem bounded_of_log_sq_growth {D : ℝ → ℝ} {A B : ℝ}
    (hnn : ∀ r > 0, 0 ≤ D r)
    (hmono : ∀ r s, 0 < r → r ≤ s → D r ≤ (s / r) ^ 2 * D s)
    (hstep : ∀ r > 0, ∀ θ ∈ Ioo (0 : ℝ) 1,
      D r ≤ A + B / θ ^ 2 * (Real.log (Real.exp 2 + D ((1 + θ) * r))) ^ 2) :
    ∃ M > 0, ∀ r > 0, D r ≤ M := by
  set C₀ := max (Real.exp 2 + A) (max (4 * B) 1)
  have hC0_ge1 : 1 ≤ C₀ := (le_max_right (4 * B) 1).trans (le_max_right _ _)
  have hC0_A : Real.exp 2 + A ≤ C₀ := le_max_left _ _
  have hC0_4B : 4 * B ≤ C₀ := (le_max_left (4 * B) 1).trans (le_max_right _ _)
  set S := 128 * (2 * C₀ + 1)
  have hS_pos : 0 < S := by linarith
  set M := S ^ 4
  have hM_pos : 0 < M := pow_pos hS_pos 4
  refine ⟨M, hM_pos, fun r₀ hr₀ ↦ ?_⟩
  by_contra hgt
  push Not at hgt
  let θ : ℕ → ℝ := fun k ↦ 1 / (2 * ((k : ℝ) + 2) ^ 2)
  let rad : ℕ → ℝ := Nat.rec r₀ (fun k prev ↦ (1 + θ k) * prev)
  have hrad0 : rad 0 = r₀ := rfl
  obtain ⟨hθ_mem, hrad_ge, hrad_le4⟩ := blowup_rad_bounds hr₀
  have hrad_pos : ∀ k : ℕ, 0 < rad k := fun k ↦ hr₀.trans_le (hrad_ge k)
  let y : ℕ → ℝ := fun k ↦ Real.exp 2 + D (rad k)
  have hy_ge : ∀ k : ℕ, M * (4 : ℝ) ^ k ≤ y k := fun k ↦ by
    induction k with
    | zero =>
      dsimp only [y]; rw [hrad0, pow_zero, mul_one]; linarith [Real.exp_pos 2]
    | succ k ih =>
      have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hyk1_ge : Real.exp 2 ≤ y (k + 1) := by
        dsimp only [y]; linarith [hnn (rad (k + 1)) (hrad_pos (k + 1))]
      have hlog_ge2 : 2 ≤ Real.log (y (k + 1)) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2) hyk1_ge
      have hst := hstep (rad k) (hrad_pos k) (θ k) (hθ_mem k)
      have hθsq : B / (θ k) ^ 2 = 4 * B * ((k : ℝ) + 2) ^ 4 := by
        dsimp only [θ]; field_simp [hk2_pos.ne']; ring
      have hrad_s : (1 + θ k) * rad k = rad (k + 1) := rfl
      rw [hθsq, hrad_s] at hst
      have hC0_le : Real.exp 2 + A ≤ C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log (y (k + 1))) ^ 2 := by
        have hk4 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 :=
          one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        have hl2 : (1 : ℝ) ≤ (Real.log (y (k + 1))) ^ 2 := by nlinarith
        have h1 : (1 : ℝ) ≤ ((k : ℝ) + 2) ^ 4 * (Real.log (y (k + 1))) ^ 2 := by nlinarith
        nlinarith
      have h4B_le : 4 * B * ((k : ℝ) + 2) ^ 4 * (Real.log (y (k + 1))) ^ 2 ≤
          C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log (y (k + 1))) ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC0_4B (by positivity)) (sq_nonneg _)
      have hrec : y k ≤ 2 * C₀ * ((k : ℝ) + 2) ^ 4 * (Real.log (y (k + 1))) ^ 2 := by
        dsimp only [y] at hst ⊢; linarith
      exact blowup_step_ineq hC0_ge1 rfl rfl hyk1_ge ih hrec
  have hy_upper_global : ∀ k : ℕ, M * (4 : ℝ) ^ k ≤ Real.exp 2 + 16 * D (4 * r₀) := by
    intro k
    have hD_le := hmono (rad k) (4 * r₀) (hrad_pos k) (hrad_le4 k)
    have hratio : 4 * r₀ / rad k ≤ 4 := by rw [div_le_iff₀ (hrad_pos k)]; linarith [hrad_ge k]
    have hratio2 : (4 * r₀ / rad k) ^ 2 ≤ 16 := by
      have h0 : 0 ≤ 4 * r₀ / rad k := div_nonneg (by positivity) (hrad_pos k).le
      nlinarith
    have hD16 : D (rad k) ≤ 16 * D (4 * r₀) :=
      hD_le.trans (mul_le_mul_of_nonneg_right hratio2 (hnn (4 * r₀) (by positivity)))
    exact (hy_ge k).trans (add_le_add_right hD16 (Real.exp 2))
  obtain ⟨k, hk⟩ := exists_nat_gt ((Real.exp 2 + 16 * D (4 * r₀)) / M)
  have h4k : (k : ℝ) ≤ (4 : ℝ) ^ k := by
    exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 4)).le
  have hlt_bad : Real.exp 2 + 16 * D (4 * r₀) < M * (4 : ℝ) ^ k := by
    rw [div_lt_iff₀ hM_pos] at hk
    rw [mul_comm (k : ℝ) M] at hk
    exact hk.trans_le (mul_le_mul_of_nonneg_left h4k hM_pos.le)
  exact not_lt_of_ge (hy_upper_global k) hlt_bad

end SuperExpBlowup

/-! ### Part 3: Step 6 — Quadratic area bound implies `cEnergy ≡ 0` and affine `u` -/

section EnergyVanishingStep6

/-- **Step 6a**: If `u ∈ C²(ℂ)` satisfies `E_u ≤ Λ (-K_u)` and has quadratic area growth
`A₀(u, r) ≤ C_A r²` for all `r > 0`, then `cEnergy u z = 0` for every `z ∈ ℂ`. -/
theorem cEnergy_eq_zero_of_quadratic_area_bound {u : ℂ → ℝ} {Λ C_A : ℝ}
    (hu : ContDiff ℝ 2 u) (hΛ : 0 < Λ) (hqr : ∀ z, cEnergy u z ≤ Λ * (-cGaussCurv u z))
    (hCA : 0 < C_A) (harea : ∀ r > 0, cOriginArea u r ≤ C_A * r ^ 2) :
    ∀ z : ℂ, cEnergy u z = 0 := by
  obtain ⟨M, hMpos, hM⟩ := exists_deriv_smoothTransition_bound
  have hE_nn : ∀ z, 0 ≤ cEnergy u z := cEnergy_nonneg hu
  have hK_nn : ∀ z, 0 ≤ -cGaussCurv u z := fun z ↦
    nonneg_of_mul_nonneg_right ((hE_nn z).trans (hqr z)) hΛ
  have hJ_nn : ∀ z, 0 ≤ cStereoJac u z := fun z ↦ by
    rw [cStereoJac_eq hu z]; have := cAreaElem_pos u z; have := hK_nn z; positivity
  have hf1_cd : ContDiff ℝ 1 (cStereo1 u) := contDiff_cStereo1 (n := 1) hu
  have hf2_cd : ContDiff ℝ 1 (cStereo2 u) := contDiff_cStereo2 (n := 1) hu
  have hJ_cont : Continuous (cStereoJac u) := by
    have hJ_eq : cStereoJac u = fun z ↦
        cDerivX (cStereo1 u) z * cDerivY (cStereo2 u) z -
          cDerivY (cStereo1 u) z * cDerivX (cStereo2 u) z := funext (cStereoJac_apply u)
    rw [hJ_eq]
    exact ((contDiff_cDerivX (n := 0) hf1_cd).continuous.mul
      (contDiff_cDerivY (n := 0) hf2_cd).continuous).sub
      ((contDiff_cDerivY (n := 0) hf1_cd).continuous.mul
        (contDiff_cDerivX (n := 0) hf2_cd).continuous)
  have hW_cont : Continuous (cAreaElem u) := (contDiff_cAreaElem (n := 1) hu).continuous
  set K₀ := 24 * Λ * M ^ 2 * C_A
  have hK0_pos : 0 < K₀ := by positivity
  -- Key step: for `R > 0`, `(∫_{Ω₀(R)} J_f)² ≤ K₀ (∫_{Ω₀(2R)} J_f - ∫_{Ω₀(R)} J_f)`.
  have hann : ∀ R > 0,
      (∫ z in cOriginComp u R, cStereoJac u z) ^ 2 ≤
        K₀ * ((∫ z in cOriginComp u (2 * R), cStereoJac u z) -
          (∫ z in cOriginComp u R, cStereoJac u z)) ∧
      (∫ z in cOriginComp u R, cStereoJac u z) ≤ K₀ := by
    intro R hR
    have hR1 : R < 3 * R / 2 := by linarith
    have hR2 : 3 * R / 2 < 2 * R := by linarith
    have h2R : 0 < 2 * R := by linarith
    set ζ := cRadialCutoff u R (3 * R / 2) (2 * R)
    set S := cOriginComp u (2 * R) \ cOriginComp u R
    have hopenR : IsOpen (cOriginComp u R) := isOpen_cOriginComp hu.continuous R
    have hopen2R : IsOpen (cOriginComp u (2 * R)) := isOpen_cOriginComp hu.continuous (2 * R)
    have hSm : MeasurableSet S := hopen2R.measurableSet.diff hopenR.measurableSet
    have hζ_cd : ContDiff ℝ 1 ζ := (contDiff_cRadialCutoff hu hR hR1 hR2).of_le (by norm_num)
    have hζ_cs : HasCompactSupport ζ := hasCompactSupport_cRadialCutoff h2R
    have hgrad0 : ∀ z ∉ S, cDerivX ζ z = 0 ∧ cDerivY ζ z = 0 := by
      intro z hz
      by_cases hz2 : z ∈ cOriginComp u (2 * R)
      · have hz1 : z ∈ cOriginComp u R := by
          by_contra h1; exact hz ⟨hz2, h1⟩
        exact cRadialCutoff_deriv_eq_zero_of_mem_cOriginComp hu.continuous hR hR1 hR2 hz1
      · exact cRadialCutoff_deriv_eq_zero_of_notMem hu hR hR1 hR2 hz2
    have hcacc := caccioppoli_preYoung_one hu hζ_cd hζ_cs hΛ hqr hSm hgrad0
    have hgrad_le : ∀ z, cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) ≤
        6 * M ^ 2 / R ^ 2 := by
      intro z
      have h1 := cInvMetricForm_cRadialCutoff_le hu hR hR1 hR2 hM z
      have h2 : (2 * M * (3 * R / 2) / ((3 * R / 2) ^ 2 - R ^ 2)) ^ 2 =
          144 / 25 * (M ^ 2 / R ^ 2) := by
        have hRne : R ≠ 0 := hR.ne'
        field_simp [hRne]; ring
      rw [h2] at h1
      have h144 : (144 : ℝ) / 25 ≤ 6 := by norm_num
      have hMR : 0 ≤ M ^ 2 / R ^ 2 := by positivity
      calc cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)
          ≤ 144 / 25 * (M ^ 2 / R ^ 2) := h1
        _ ≤ 6 * (M ^ 2 / R ^ 2) := mul_le_mul_of_nonneg_right h144 hMR
        _ = 6 * M ^ 2 / R ^ 2 := by ring
    have hB_le : (∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) ≤
        24 * M ^ 2 * C_A := by
      have hrestrict :
          (∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) =
          ∫ z in cOriginComp u (2 * R),
            cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z) := by
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_
        obtain ⟨hx, hy⟩ := cRadialCutoff_deriv_eq_zero_of_notMem hu hR hR1 hR2 hz
        simp [ζ, cInvMetricForm_apply, hx, hy]
      have hInt_L : IntegrableOn (fun z ↦ cAreaElem u z *
          cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) (cOriginComp u (2 * R)) := by
        have hginvc := continuous_cInvMetricForm_grad (hu.of_le (by norm_num)) hζ_cd
        exact ((hW_cont.mul hginvc).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 (2 * R))).mono_set
          ((cOriginComp_subset_ball h2R).trans ball_subset_closedBall)
      have hInt_W : IntegrableOn (cAreaElem u) (cOriginComp u (2 * R)) :=
        (hW_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))).mono_set
          ((cOriginComp_subset_ball h2R).trans ball_subset_closedBall)
      rw [hrestrict]
      calc (∫ z in cOriginComp u (2 * R),
              cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z))
          ≤ ∫ z in cOriginComp u (2 * R), (6 * M ^ 2 / R ^ 2) * cAreaElem u z :=
            setIntegral_mono_on hInt_L (hInt_W.const_mul _) hopen2R.measurableSet fun z _ ↦ by
              rw [mul_comm (6 * M ^ 2 / R ^ 2)]
              exact mul_le_mul_of_nonneg_left (hgrad_le z) (cAreaElem_pos u z).le
        _ = (6 * M ^ 2 / R ^ 2) * cOriginArea u (2 * R) := by
            rw [integral_const_mul, ← cOriginArea_def]
        _ ≤ (6 * M ^ 2 / R ^ 2) * (C_A * (2 * R) ^ 2) :=
            mul_le_mul_of_nonneg_left (harea (2 * R) h2R) (by positivity)
        _ = 24 * M ^ 2 * C_A := by field_simp [hR.ne']; ring
    have hInt_J2R : IntegrableOn (cStereoJac u) (cOriginComp u (2 * R)) :=
      (hJ_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))).mono_set
        ((cOriginComp_subset_ball h2R).trans ball_subset_closedBall)
    have hInt_ζJ : Integrable (fun z ↦ ζ z ^ 2 * cStereoJac u z) :=
      ((hζ_cd.continuous.pow 2).mul hJ_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hζ_cs.isCompact fun z hz ↦
          subset_tsupport ζ fun h0 ↦ hz (by simp [h0]))
    have hI_ge : (∫ z in cOriginComp u R, cStereoJac u z) ≤
        ∫ z : ℂ, ζ z ^ 2 * cStereoJac u z := by
      have heq : (∫ z in cOriginComp u R, cStereoJac u z) =
          ∫ z in cOriginComp u R, ζ z ^ 2 * cStereoJac u z :=
        setIntegral_congr_fun hopenR.measurableSet fun z hz ↦ by
          dsimp only [ζ]; rw [cRadialCutoff_eq_one hR hR1 hR2 hz]; ring
      rw [heq]
      have hle : (∫ z in cOriginComp u R, ζ z ^ 2 * cStereoJac u z) ≤
          ∫ z in univ, ζ z ^ 2 * cStereoJac u z :=
        setIntegral_mono_set hInt_ζJ.integrableOn
          (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (hJ_nn z))
          (Eventually.of_forall (subset_univ _))
      rwa [setIntegral_univ] at hle
    have hIS_le_I : (∫ z in S, ζ z ^ 2 * cStereoJac u z) ≤
        ∫ z : ℂ, ζ z ^ 2 * cStereoJac u z := by
      have hle : (∫ z in S, ζ z ^ 2 * cStereoJac u z) ≤
          ∫ z in univ, ζ z ^ 2 * cStereoJac u z :=
        setIntegral_mono_set hInt_ζJ.integrableOn
          (Eventually.of_forall fun z ↦ mul_nonneg (sq_nonneg _) (hJ_nn z))
          (Eventually.of_forall (subset_univ _))
      rwa [setIntegral_univ] at hle
    have hIS_le_diff : (∫ z in S, ζ z ^ 2 * cStereoJac u z) ≤
        (∫ z in cOriginComp u (2 * R), cStereoJac u z) -
          (∫ z in cOriginComp u R, cStereoJac u z) := by
      have h1 : (∫ z in S, ζ z ^ 2 * cStereoJac u z) ≤ ∫ z in S, cStereoJac u z :=
        setIntegral_mono_on hInt_ζJ.integrableOn (hInt_J2R.mono_set sdiff_subset) hSm
          fun z _ ↦ by
          have ⟨h0, hle1⟩ := cRadialCutoff_mem_Icc u R (3 * R / 2) (2 * R) z
          have hsq1 : ζ z ^ 2 ≤ 1 := by nlinarith
          nlinarith [hJ_nn z]
      have hsub : cOriginComp u R ⊆ cOriginComp u (2 * R) := cOriginComp_mono hR (by linarith)
      have hdiff_eq : (∫ z in S, cStereoJac u z) =
          (∫ z in cOriginComp u (2 * R), cStereoJac u z) -
            (∫ z in cOriginComp u R, cStereoJac u z) :=
        setIntegral_sdiff hopenR.measurableSet hInt_J2R hsub
      linarith
    have hIS_nn : 0 ≤ ∫ z in S, ζ z ^ 2 * cStereoJac u z :=
      setIntegral_nonneg hSm fun z _ ↦ mul_nonneg (sq_nonneg _) (hJ_nn z)
    have hI_nn : 0 ≤ ∫ z in cOriginComp u R, cStereoJac u z :=
      setIntegral_nonneg hopenR.measurableSet fun z _ ↦ hJ_nn z
    have hIζ_nn : 0 ≤ ∫ z : ℂ, ζ z ^ 2 * cStereoJac u z :=
      integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hJ_nn z)
    have hsq_K0 : (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ^ 2 ≤
        K₀ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) := by
      calc (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ^ 2
          ≤ Λ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) *
              (∫ z : ℂ, cAreaElem u z * cInvMetricForm u z (cDerivX ζ z) (cDerivY ζ z)) :=
            hcacc
        _ ≤ Λ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) * (24 * M ^ 2 * C_A) :=
            mul_le_mul_of_nonneg_left hB_le (mul_nonneg hΛ.le hIS_nn)
        _ = K₀ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) := by dsimp only [K₀]; ring
    constructor
    · calc (∫ z in cOriginComp u R, cStereoJac u z) ^ 2
          ≤ (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ^ 2 :=
            (sq_le_sq₀ hI_nn hIζ_nn).mpr hI_ge
        _ ≤ K₀ * (∫ z in S, ζ z ^ 2 * cStereoJac u z) := hsq_K0
        _ ≤ K₀ * ((∫ z in cOriginComp u (2 * R), cStereoJac u z) -
              (∫ z in cOriginComp u R, cStereoJac u z)) :=
            mul_le_mul_of_nonneg_left hIS_le_diff hK0_pos.le
    · have hIζ_le : (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ≤ K₀ := by
        have hsq' : (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) ^ 2 ≤
            K₀ * (∫ z : ℂ, ζ z ^ 2 * cStereoJac u z) :=
          hsq_K0.trans (mul_le_mul_of_nonneg_left hIS_le_I hK0_pos.le)
        nlinarith
      exact hI_ge.trans hIζ_le
  -- Monotone bounded sequence `a n = ∫_{Ω₀(2^n)} J_f` converges to `L = 0`.
  let a : ℕ → ℝ := fun n ↦ ∫ z in cOriginComp u ((2 : ℝ) ^ n), cStereoJac u z
  have ha_mono : Monotone a := by
    intro m n hmn
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hmn
    have hInt : IntegrableOn (cStereoJac u) (cOriginComp u ((2 : ℝ) ^ n)) :=
      (hJ_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((2 : ℝ) ^ n))).mono_set
        ((cOriginComp_subset_ball h2n).trans ball_subset_closedBall)
    exact setIntegral_mono_set hInt (Eventually.of_forall hJ_nn)
      (Eventually.of_forall (cOriginComp_mono h2m hle))
  have ha_bdd : BddAbove (range a) :=
    ⟨K₀, by rintro _ ⟨n, rfl⟩; exact (hann _ (by positivity)).2⟩
  set L := ⨆ n, a n
  have hlim : Tendsto a atTop (𝓝 L) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hlim_succ : Tendsto (fun n ↦ a (n + 1)) atTop (𝓝 L) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hL2_le : L ^ 2 ≤ K₀ * (L - L) := by
    refine le_of_tendsto_of_tendsto (hlim.pow 2) ((hlim_succ.sub hlim).const_mul K₀)
      (Eventually.of_forall fun n ↦ ?_)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have heq : 2 * (2 : ℝ) ^ n = (2 : ℝ) ^ (n + 1) := by ring
    simpa only [a, heq] using (hann ((2 : ℝ) ^ n) h2n).1
  have hL0 : L = 0 := by
    have hL_nn : 0 ≤ L := by
      have ha0 : 0 ≤ a 0 :=
        setIntegral_nonneg (isOpen_cOriginComp hu.continuous 1).measurableSet fun z _ ↦ hJ_nn z
      exact ha0.trans (le_ciSup ha_bdd 0)
    nlinarith
  have ha_zero : ∀ n : ℕ, a n = 0 := fun n ↦ by
    have hnn : 0 ≤ a n :=
      setIntegral_nonneg (isOpen_cOriginComp hu.continuous _).measurableSet fun z _ ↦ hJ_nn z
    have hle : a n ≤ 0 := hL0 ▸ le_ciSup ha_bdd n
    linarith
  -- Deduce `cStereoJac u z = 0` everywhere, hence `cGaussCurv u z = 0` and `cEnergy u z = 0`.
  intro z₀
  have hJ0 : cStereoJac u z₀ = 0 := by
    by_contra hne
    have hpos : 0 < cStereoJac u z₀ := lt_of_le_of_ne (hJ_nn z₀) (Ne.symm hne)
    obtain ⟨R, hR, hzR⟩ := exists_mem_cOriginComp hu.continuous z₀
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hRle : R ≤ (2 : ℝ) ^ n :=
      hn.le.trans (by exact_mod_cast (Nat.lt_pow_self one_lt_two).le)
    have hzn : z₀ ∈ cOriginComp u ((2 : ℝ) ^ n) := cOriginComp_mono hR hRle hzR
    have hopen :
        IsOpen (cOriginComp u ((2 : ℝ) ^ n) ∩ {z | cStereoJac u z₀ / 2 < cStereoJac u z}) :=
      (isOpen_cOriginComp hu.continuous _).inter (isOpen_lt continuous_const hJ_cont)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ ⟨hzn, half_lt_self hpos⟩
    have hInt : IntegrableOn (cStereoJac u) (cOriginComp u ((2 : ℝ) ^ n)) :=
      (hJ_cont.continuousOn.integrableOn_compact
        (isCompact_closedBall 0 ((2 : ℝ) ^ n))).mono_set
        ((cOriginComp_subset_ball (by positivity)).trans ball_subset_closedBall)
    have hball_sub : ball z₀ δ ⊆ cOriginComp u ((2 : ℝ) ^ n) := hball.trans inter_subset_left
    have hpos_int : 0 < a n := by
      have hvol_fin : volume (ball z₀ δ) ≠ ⊤ := by
        rw [Complex.volume_ball]
        exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
      have h1 :
          (∫ _z in ball z₀ δ, cStereoJac u z₀ / 2) ≤
            ∫ z in ball z₀ δ, cStereoJac u z :=
        setIntegral_mono_on (integrableOn_const hvol_fin)
          (hInt.mono_set hball_sub) measurableSet_ball fun z hz ↦ (hball hz).2.le
      have h2 : (∫ z in ball z₀ δ, cStereoJac u z) ≤ a n :=
        setIntegral_mono_set hInt (Eventually.of_forall hJ_nn) (Eventually.of_forall hball_sub)
      have hvol_pos : 0 < (volume (ball z₀ δ)).toReal := by
        rw [Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal hδ.le, ENNReal.coe_toReal, NNReal.coe_real_pi]
        positivity
      have hconst : (∫ _z in ball z₀ δ, cStereoJac u z₀ / 2) =
          (volume (ball z₀ δ)).toReal * (cStereoJac u z₀ / 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      linarith [mul_pos hvol_pos (half_pos hpos)]
    linarith [ha_zero n]
  rw [cStereoJac_eq hu z₀] at hJ0
  have hWpos := cAreaElem_pos u z₀
  have hK0 : -cGaussCurv u z₀ = 0 := by
    have hfac : 0 < cAreaElem u z₀ ^ 3 / (cAreaElem u z₀ + 1) ^ 2 := by positivity
    rw [mul_div_assoc] at hJ0
    exact (mul_eq_zero.mp hJ0).resolve_right hfac.ne'
  have hE_le : cEnergy u z₀ ≤ 0 := by
    have h := hqr z₀
    rw [hK0, mul_zero] at h
    exact h
  exact le_antisymm hE_le (hE_nn z₀)

/-- **Step 6b**: If `u ∈ C²(ℂ)` has `cEnergy u z = 0` everywhere, then `u` is affine on `ℂ`:
`∀ z, u z = u 0 + fderiv ℝ u 0 z`. -/
theorem eq_add_fderiv_zero_of_cEnergy_eq_zero {u : ℂ → ℝ} (hu : ContDiff ℝ 2 u)
    (hE : ∀ z : ℂ, cEnergy u z = 0) :
    ∀ z : ℂ, u z = u 0 + fderiv ℝ u 0 z := by
  have hginv_zero : ∀ z a b, cInvMetricForm u z a b = 0 → a = 0 ∧ b = 0 := by
    intro z a b h0
    rw [cInvMetricForm_apply] at h0
    have hWpos : cAreaElem u z ^ 2 ≠ 0 := pow_ne_zero 2 (cAreaElem_pos u z).ne'
    have hnum : (1 + cDerivY u z ^ 2) * a ^ 2 - 2 * cDerivX u z * cDerivY u z * a * b +
        (1 + cDerivX u z ^ 2) * b ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hWpos
    have hsq : a ^ 2 + b ^ 2 + (cDerivY u z * a - cDerivX u z * b) ^ 2 = 0 := by linarith
    have ha2 : a ^ 2 = 0 := by
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (cDerivY u z * a - cDerivX u z * b)]
    have hb2 : b ^ 2 = 0 := by
      nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (cDerivY u z * a - cDerivX u z * b)]
    exact ⟨sq_eq_zero_iff.mp ha2, sq_eq_zero_iff.mp hb2⟩
  have hf_deriv0 :
      ∀ z : ℂ, fderiv ℝ (cStereo1 u) z = 0 ∧ fderiv ℝ (cStereo2 u) z = 0 := by
    intro z
    have hsum : cInvMetricForm u z (cDerivX (cStereo1 u) z) (cDerivY (cStereo1 u) z) +
        cInvMetricForm u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z) = 0 := by
      rw [cStereoEnergy_eq hu z, hE z, zero_mul, zero_div]
    have h2_nn := cInvMetricForm_nonneg u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z)
    have h1 : cInvMetricForm u z (cDerivX (cStereo1 u) z) (cDerivY (cStereo1 u) z) = 0 :=
      le_antisymm (by linarith) (cInvMetricForm_nonneg _ _ _ _)
    have h2 : cInvMetricForm u z (cDerivX (cStereo2 u) z) (cDerivY (cStereo2 u) z) = 0 := by
      linarith
    obtain ⟨h1x, h1y⟩ := hginv_zero z _ _ h1
    obtain ⟨h2x, h2y⟩ := hginv_zero z _ _ h2
    have hzero_clm : ∀ L : ℂ →L[ℝ] ℝ, L 1 = 0 → L I = 0 → L = 0 := by
      intro L hL1 hLI
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
        apply Complex.ext <;> simp
      rw [hv, map_add, map_smul, map_smul, hL1, hLI]; simp
    exact ⟨hzero_clm _ (by rwa [← cDerivX_apply]) (by rwa [← cDerivY_apply]),
      hzero_clm _ (by rwa [← cDerivX_apply]) (by rwa [← cDerivY_apply])⟩
  have hf1_const : ∀ z : ℂ, cStereo1 u z = cStereo1 u 0 := fun z ↦
    is_const_of_fderiv_eq_zero ((contDiff_cStereo1 (n := 1) hu).differentiable one_ne_zero)
      (fun w ↦ (hf_deriv0 w).1) z 0
  have hf2_const : ∀ z : ℂ, cStereo2 u z = cStereo2 u 0 := fun z ↦
    is_const_of_fderiv_eq_zero ((contDiff_cStereo2 (n := 1) hu).differentiable one_ne_zero)
      (fun w ↦ (hf_deriv0 w).2) z 0
  have hW_const : ∀ z : ℂ, cAreaElem u z = cAreaElem u 0 := by
    intro z
    have hs : cStereoSq u z = cStereoSq u 0 := by
      rw [cStereoSq_apply, cStereoSq_apply, hf1_const z, hf2_const z]
    have h1 := one_sub_cStereoSq u z
    have h0 := one_sub_cStereoSq u 0
    rw [hs] at h1
    have heq : 2 / (cAreaElem u z + 1) = 2 / (cAreaElem u 0 + 1) := h1.symm.trans h0
    have hWz : cAreaElem u z + 1 ≠ 0 := by linarith [cAreaElem_pos u z]
    have hW0 : cAreaElem u 0 + 1 ≠ 0 := by linarith [cAreaElem_pos u 0]
    field_simp [hWz, hW0] at heq
    linarith
  have hdu_const : ∀ z : ℂ, fderiv ℝ u z = fderiv ℝ u 0 := by
    intro z
    have hux : cDerivX u z = cDerivX u 0 := by
      have h1 := hf1_const z
      rw [cStereo1_apply, cStereo1_apply, hW_const z] at h1
      have hW0 : cAreaElem u 0 + 1 ≠ 0 := by linarith [cAreaElem_pos u 0]
      field_simp [hW0] at h1; linarith
    have huy : cDerivY u z = cDerivY u 0 := by
      have h2 := hf2_const z
      rw [cStereo2_apply, cStereo2_apply, hW_const z] at h2
      have hW0 : cAreaElem u 0 + 1 ≠ 0 := by linarith [cAreaElem_pos u 0]
      field_simp [hW0] at h2; linarith
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    rw [← cDerivX_apply, ← cDerivX_apply, ← cDerivY_apply, ← cDerivY_apply, hux, huy]
  let g : ℂ → ℝ := fun z ↦ u z - u 0 - fderiv ℝ u 0 z
  have hg_diff : Differentiable ℝ g := fun z ↦
    (((hu.differentiable (by norm_num) z).sub (differentiableAt_const _)).sub
      (fderiv ℝ u 0).differentiableAt)
  have hg_deriv0 : ∀ z : ℂ, fderiv ℝ g z = 0 := fun z ↦ by
    have hd : HasFDerivAt g (fderiv ℝ u z - fderiv ℝ u 0) z := by
      have h1 : HasFDerivAt (fun w ↦ u w - u 0) (fderiv ℝ u z) z :=
        (hu.differentiable (by norm_num) z).hasFDerivAt.sub_const (u 0)
      exact h1.sub (fderiv ℝ u 0).hasFDerivAt
    rw [hd.fderiv, hdu_const z, sub_self]
  intro z
  have hgz : g z = g 0 := is_const_of_fderiv_eq_zero hg_diff hg_deriv0 z 0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgz
  dsimp only [g] at hgz
  linarith

end EnergyVanishingStep6

end TauCeti
