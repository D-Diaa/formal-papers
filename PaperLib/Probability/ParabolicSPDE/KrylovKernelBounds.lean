module

public import PaperLib.Probability.ParabolicSPDE.KrylovBesselCalculus

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Bessel Kernel Gradient and Large-Distance Harnack Comparability

Develops elementary, (under standard Lean axioms) analytical estimates for the Euclidean Bessel
potential kernel
`besselKernel`:

1. **Exact subordination formula for `fderiv ℝ (besselKernel β)`**: defines
   `besselGradCoeff β x`, proves `HasFDerivAt (besselKernel β)` for `x ≠ 0` with explicit
   gradient `(-besselGradCoeff β x) • innerSL ℝ x`, and establishes global `L¹` integrability of
   `‖fderiv ℝ (besselKernel β)‖` for `β > 1`.
2. **Elementary large-distance lower bound and Harnack comparability**: proves via pure 1D
   calculus on `subordInt γ r = ∫_{t > 0} t^γ exp(-t - r²/(4t)) dt` that for `‖u‖, ‖v‖ ≥ 1` with
   `‖u - v‖ ≤ L`, both `besselKernel β` and `besselGradCoeff β` are comparable up to constants
   depending only on `(β, d, L)`, and `‖fderiv ℝ (besselKernel β) u‖ ≍ besselKernel β u`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

/-! ### Elementary exponential-power bounds -/

section ElemBounds

/-- For any real exponent `a` and rate `c > 0`, `x ^ a * exp (-c * x)` is uniformly bounded on
`[1, ∞)`. -/
theorem exists_rpow_mul_exp_neg_mul_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M ≥ 0, ∀ x : ℝ, 1 ≤ x → x ^ a * exp (-c * x) ≤ M := by
  let n : ℕ := Nat.ceil (max 0 a)
  have hna : a ≤ (n : ℝ) := (le_max_right 0 a).trans (Nat.le_ceil _)
  refine ⟨c⁻¹ ^ n * (n.factorial : ℝ), by positivity, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpow : x ^ a ≤ x ^ n := by
    rw [← rpow_natCast x n]
    exact rpow_le_rpow_of_exponent_le hx hna
  have hexp : (c * x) ^ n / (n.factorial : ℝ) ≤ exp (c * x) :=
    Real.pow_div_factorial_le_exp (c * x) (by positivity) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcx : (c * x) ^ n ≤ (n.factorial : ℝ) * exp (c * x) := by
    rwa [div_le_iff₀ hfac, mul_comm (exp (c * x))] at hexp
  have hxn : x ^ n ≤ c⁻¹ ^ n * (n.factorial : ℝ) * exp (c * x) := by
    have heq : x ^ n = c⁻¹ ^ n * (c * x) ^ n := by
      rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc.ne', one_pow, one_mul]
    rw [heq]
    calc c⁻¹ ^ n * (c * x) ^ n
        ≤ c⁻¹ ^ n * ((n.factorial : ℝ) * exp (c * x)) :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = c⁻¹ ^ n * (n.factorial : ℝ) * exp (c * x) := by ring
  calc x ^ a * exp (-c * x)
      ≤ x ^ n * exp (-c * x) := mul_le_mul_of_nonneg_right hpow (exp_pos _).le
    _ ≤ (c⁻¹ ^ n * (n.factorial : ℝ) * exp (c * x)) * exp (-c * x) :=
        mul_le_mul_of_nonneg_right hxn (exp_pos _).le
    _ = c⁻¹ ^ n * (n.factorial : ℝ) * (exp (c * x) * exp (-c * x)) := by ring
    _ = c⁻¹ ^ n * (n.factorial : ℝ) := by
        rw [← exp_add, show c * x + -c * x = 0 by ring, exp_zero, mul_one]

/-- For any real exponent `a` and rate `c > 0`, `t ^ a * exp (-c / t)` is uniformly bounded on
`(0, 1]`. -/
theorem exists_rpow_mul_exp_neg_div_le (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ M ≥ 0, ∀ t ∈ Ioc (0 : ℝ) 1, t ^ a * exp (-c / t) ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_rpow_mul_exp_neg_mul_le (-a) hc
  refine ⟨M, hM0, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  have hinv : 1 ≤ t⁻¹ := one_le_inv₀ ht0 |>.mpr ht1
  have h := hM t⁻¹ hinv
  have h1 : (t⁻¹) ^ (-a) = t ^ a := by
    rw [inv_rpow ht0.le, rpow_neg ht0.le, inv_inv]
  have h2 : -c * t⁻¹ = -c / t := by ring
  rwa [h1, h2] at h

/-- Integrability of `t ↦ t ^ γ * exp (-a * t - b / t)` on `(0, ∞)` for any `γ : ℝ` and
`a, b > 0`. -/
theorem integrableOn_rpow_mul_exp_neg_sub_div (γ : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ γ * exp (-a * t - b / t)) (Ioi 0) volume := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ * exp (-a * t - b / t)) (Ioi 0) := by
    refine (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul ?_
    refine continuous_exp.comp_continuousOn ?_
    refine (continuousOn_const.mul continuousOn_id).sub ?_
    exact continuousOn_const.div continuousOn_id fun t ht ↦ ne_of_gt ht
  have hsmall : IntegrableOn (fun t : ℝ ↦ t ^ γ * exp (-a * t - b / t)) (Ioc 0 1) volume := by
    obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_div_le γ hb
    refine (integrableOn_const (C := M) (hs := measure_Ioc_lt_top.ne)).mono'
      ((hcont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht0 : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity)]
    have he : exp (-a * t - b / t) ≤ exp (-b / t) := by
      refine exp_le_exp.mpr ?_
      have : 0 < a * t := by positivity
      rw [neg_div]; linarith
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (hM t ht)
  have hlarge : IntegrableOn (fun t : ℝ ↦ t ^ γ * exp (-a * t - b / t)) (Ioi 1) volume := by
    obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_mul_le γ (half_pos ha)
    have hdom : IntegrableOn (fun t : ℝ ↦ M * exp (-(a / 2) * t)) (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -(a / 2) < 0) 1).const_mul M
    refine hdom.mono' ((hcont.mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
      measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    rw [Real.norm_of_nonneg (by positivity)]
    have hsplit : -a * t - b / t ≤ -(a / 2) * t + -(a / 2) * t := by
      have : 0 ≤ b / t := by positivity
      linarith
    calc t ^ γ * exp (-a * t - b / t)
        ≤ t ^ γ * exp (-(a / 2) * t + -(a / 2) * t) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hsplit) (by positivity)
      _ = (t ^ γ * exp (-(a / 2) * t)) * exp (-(a / 2) * t) := by rw [exp_add]; ring
      _ ≤ M * exp (-(a / 2) * t) :=
          mul_le_mul_of_nonneg_right (hM t ht1) (exp_pos _).le
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hsmall.union hlarge

end ElemBounds

/-! ### Exact subordination formula for the spatial gradient of `besselKernel` -/

section BesselGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spatial Fréchet derivative of the heat kernel:
`D_x K_t(x) = (-(2 * t)⁻¹ * K_t(x)) • innerSL ℝ x`. -/
theorem hasFDerivAt_heatKernel_space {t : ℝ} (ht : 0 < t) (x : E) :
    HasFDerivAt (heatKernel t) ((-(2 * t)⁻¹ * heatKernel t x) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    convert (hasStrictFDerivAt_norm_sq x).hasFDerivAt using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  have h2 : HasFDerivAt (fun y : E ↦ -‖y‖ ^ 2 / (4 * t))
      ((-(2 * t)⁻¹) • innerSL ℝ x) x := by
    have hmul : HasFDerivAt (fun y : E ↦ (-(4 * t)⁻¹) * ‖y‖ ^ 2)
        ((-(4 * t)⁻¹) • ((2 : ℝ) • innerSL ℝ x)) x :=
      h1.const_mul (-(4 * t)⁻¹)
    have hfun2 : (fun y : E ↦ -‖y‖ ^ 2 / (4 * t)) = fun y ↦ (-(4 * t)⁻¹) * ‖y‖ ^ 2 := by
      ext y; ring
    rw [hfun2]
    convert hmul using 1
    ext v
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    field_simp [ht.ne']
    ring
  have h3 := (h2.exp).const_mul ((4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hfun : heatKernel t = fun y : E ↦
      (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖y‖ ^ 2 / (4 * t)) :=
    funext fun y ↦ heatKernel_apply t y
  rw [hfun]
  convert h3 using 1
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

/-- Pointwise formula for `fderiv ℝ (heatKernel t) x v`. -/
theorem fderiv_heatKernel_apply {t : ℝ} (ht : 0 < t) (x v : E) :
    fderiv ℝ (heatKernel t) x v = -(2 * t)⁻¹ * heatKernel t x * ⟪x, v⟫_ℝ := by
  rw [(hasFDerivAt_heatKernel_space ht x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

/-- Exact operator norm of `fderiv ℝ (heatKernel t) x`. -/
theorem norm_fderiv_heatKernel {t : ℝ} (ht : 0 < t) (x : E) :
    ‖fderiv ℝ (heatKernel t) x‖ = (2 * t)⁻¹ * heatKernel t x * ‖x‖ := by
  rw [(hasFDerivAt_heatKernel_space ht x).fderiv, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg,
    abs_of_pos (inv_pos.mpr (by positivity)), abs_of_pos (heatKernel_pos ht x),
    innerSL_apply_norm]

/-- Positive radial gradient coefficient `besselGradCoeff β x` such that
`fderiv ℝ (besselKernel β) x = (-besselGradCoeff β x) • innerSL ℝ x` for `x ≠ 0`. -/
noncomputable def besselGradCoeff (β : ℝ) (x : E) : ℝ :=
  (Real.Gamma (β / 2))⁻¹ *
    ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x

/-- Definitional formula for `besselGradCoeff`. -/
theorem besselGradCoeff_def (β : ℝ) (x : E) :
    besselGradCoeff β x = (Real.Gamma (β / 2))⁻¹ *
      ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x := rfl

theorem besselGradCoeff_radial {β : ℝ} {x y : E} (h : ‖x‖ = ‖y‖) :
    besselGradCoeff β x = besselGradCoeff β y := by
  simp only [besselGradCoeff_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  simp only [heatKernel_apply, h]

@[simp]
theorem besselGradCoeff_neg (β : ℝ) (x : E) : besselGradCoeff β (-x) = besselGradCoeff β x :=
  besselGradCoeff_radial (norm_neg x)

theorem besselGradCoeff_nonneg {β : ℝ} (hβ : 0 < β) (x : E) : 0 ≤ besselGradCoeff β x := by
  rw [besselGradCoeff_def]
  have hγ : 0 ≤ (Real.Gamma (β / 2))⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos (half_pos hβ)).le
  refine mul_nonneg hγ (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_)
  have ht' : 0 < t := ht
  have hK : 0 < heatKernel t x := heatKernel_pos ht' x
  positivity

/-- For `β > 0` and `x ≠ 0`, `besselGradCoeff β x > 0`. -/
theorem besselGradCoeff_pos {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ≠ 0) :
    0 < besselGradCoeff β x := by
  have hγ : 0 < (Real.Gamma (β / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hβ))
  rw [besselGradCoeff_def]
  refine mul_pos hγ ?_
  have hint : IntegrableOn (fun t : ℝ ↦ (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x)
      (Ioi 0) volume := by
    have hbase : IntegrableOn
        (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (β / 2 - 2) * exp (-t) * heatKernel t x)) (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (β / 2 - 2) hx).const_mul _
    refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht' : 0 < t := ht
    have hpow : t⁻¹ * t ^ (β / 2 - 1) = t ^ (β / 2 - 2) := by
      rw [← rpow_neg_one t, ← rpow_add ht']; congr 1; ring
    rw [mul_inv, show (2 : ℝ)⁻¹ * t⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x =
      (2 : ℝ)⁻¹ * ((t⁻¹ * t ^ (β / 2 - 1)) * exp (-t) * heatKernel t x) by ring, hpow]
  have hsub : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun t ht ↦ lt_of_lt_of_le zero_lt_one ht.1
  let c : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) * 2 ^ (-|β / 2 - 1|) * exp (-2) *
    (8 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4)
  have hc : 0 < c := by positivity
  have hpos_on : ∀ t ∈ Icc (1 : ℝ) 2,
      c ≤ (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x := fun t ⟨ht1, ht2⟩ ↦ by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have h0 : (1 / 4 : ℝ) ≤ (2 * t)⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (by positivity)]; linarith
    have h1 : (1 / 2 : ℝ) * 2 ^ (-|β / 2 - 1|) ≤ t ^ (β / 2 - 1) := by
      have h2 : (2 : ℝ) ^ (-|β / 2 - 1|) ≤ t ^ (β / 2 - 1) := by
        by_cases hnonneg : 0 ≤ β / 2 - 1
        · calc (2 : ℝ) ^ (-|β / 2 - 1|)
              ≤ 1 := rpow_le_one_of_one_le_of_nonpos one_le_two (neg_nonpos.mpr (abs_nonneg _))
            _ ≤ t ^ (β / 2 - 1) := one_le_rpow ht1 hnonneg
        · push Not at hnonneg
          rw [abs_of_neg hnonneg, neg_neg]
          exact rpow_le_rpow_of_nonpos ht0 ht2 hnonneg.le
      have : 0 ≤ (2 : ℝ) ^ (-|β / 2 - 1|) := by positivity
      linarith
    have h2 : exp (-2) ≤ exp (-t) := exp_le_exp.mpr (by linarith)
    have h3 : (8 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4) ≤
        heatKernel t x := by
      rw [heatKernel_apply]
      have ha : (8 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≤
          (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) :=
        rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [pi_pos])
          (by have : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _; linarith)
      have hb : exp (-‖x‖ ^ 2 / 4) ≤ exp (-‖x‖ ^ 2 / (4 * t)) := by
        refine exp_le_exp.mpr ?_
        have : ‖x‖ ^ 2 / (4 * t) ≤ ‖x‖ ^ 2 / 4 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) (by linarith)
        rw [neg_div, neg_div]; linarith
      exact mul_le_mul ha hb (exp_pos _).le (by positivity)
    have h01 := mul_le_mul h0 h1 (by positivity) (by positivity)
    have h012 := mul_le_mul h01 h2 (exp_pos _).le (by positivity)
    calc c = ((1 / 4 : ℝ) * ((1 / 2 : ℝ) * 2 ^ (-|β / 2 - 1|)) * exp (-2)) *
          ((8 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / 4)) := by
            simp only [c]; ring
      _ ≤ ((2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t)) * heatKernel t x :=
          mul_le_mul h012 h3 (by positivity) (by positivity)
  have hmono1 : c ≤ ∫ t in Icc (1 : ℝ) 2,
      (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x := by
    have hconst : ∫ _ in Icc (1 : ℝ) 2, c = c := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc]
      norm_num
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Icc hpos_on
  have hmono2 : ∫ t in Icc (1 : ℝ) 2,
      (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x ≤
      ∫ t in Ioi (0 : ℝ), (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht' : 0 < t := ht; have hK := (heatKernel_pos ht' x).le; positivity)
      (Eventually.of_forall hsub)
  linarith

/-- Exact Fréchet derivative of `besselKernel β` at every `x ≠ 0`. -/
theorem hasFDerivAt_besselKernel (β : ℝ) {x : E} (hx : x ≠ 0) :
    HasFDerivAt (besselKernel β) ((-besselGradCoeff β x) • innerSL ℝ x) x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let s : Set E := ball x (‖x‖ / 2)
  have hs : s ∈ 𝓝 x := ball_mem_nhds x (half_pos hxpos)
  let F : E → ℝ → ℝ := fun y t ↦ t ^ (β / 2 - 1) * exp (-t) * heatKernel t y
  let F' : E → ℝ → E →L[ℝ] ℝ := fun y t ↦
    (t ^ (β / 2 - 1) * exp (-t)) • ((-(2 * t)⁻¹ * heatKernel t y) • innerSL ℝ y)
  let xhalf : E := (1 / 2 : ℝ) • x
  have hxhalf : xhalf ≠ 0 := smul_ne_zero (by norm_num) hx
  let bound : ℝ → ℝ := fun t ↦
    ((3 / 4 : ℝ) * ‖x‖) * (t ^ (β / 2 - 2) * exp (-t) * heatKernel t xhalf)
  have hbound_int : IntegrableOn bound (Ioi 0) volume :=
    (integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (β / 2 - 2) hxhalf).const_mul _
  have hF_meas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict (Ioi 0)) := by
    refine Eventually.of_forall fun y ↦ ?_
    have hK : ContinuousOn (fun t : ℝ ↦ heatKernel t y) (Ioi 0) := by
      have heq : (fun t : ℝ ↦ heatKernel t y) = fun t ↦
          (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖y‖ ^ 2 / (4 * t)) :=
        funext fun t ↦ heatKernel_apply t y
      rw [heq]
      refine (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun t ht ↦
        Or.inl (ne_of_gt (mul_pos (mul_pos (by norm_num) pi_pos) ht))).mul ?_
      exact continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ ne_of_gt (mul_pos (by norm_num) ht))
    have hcont : ContinuousOn (F y) (Ioi 0) :=
      ((ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht)).mul
        (continuous_exp.comp continuous_neg).continuousOn).mul hK
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F x) (Ioi 0) volume :=
    integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (β / 2 - 1) hx
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Ioi 0)) := by
    have hK : ContinuousOn (fun t : ℝ ↦ heatKernel t x) (Ioi 0) := by
      have heq : (fun t : ℝ ↦ heatKernel t x) = fun t ↦
          (4 * π * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) :=
        funext fun t ↦ heatKernel_apply t x
      rw [heq]
      refine (ContinuousOn.rpow_const (continuousOn_const.mul continuousOn_id) fun t ht ↦
        Or.inl (ne_of_gt (mul_pos (mul_pos (by norm_num) pi_pos) ht))).mul ?_
      exact continuous_exp.comp_continuousOn (continuousOn_const.div
        (continuousOn_const.mul continuousOn_id)
        fun t ht ↦ ne_of_gt (mul_pos (by norm_num) ht))
    have hscalar : ContinuousOn (fun t : ℝ ↦
        -(2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x) (Ioi 0) :=
      (((continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦
        ne_of_gt (mul_pos (by norm_num) ht)).neg.mul
        (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (ne_of_gt ht))).mul
        (continuous_exp.comp continuous_neg).continuousOn |>.mul hK
    have hcont : ContinuousOn (F' x) (Ioi 0) := by
      refine (hscalar.smul (continuousOn_const (c := innerSL ℝ x))).congr fun t _ ↦ ?_
      simp only [F', smul_smul]; congr 1; ring
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ y ∈ s, ‖F' y t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y hy
    have ht' : 0 < t := ht
    have hdist : ‖y - x‖ < ‖x‖ / 2 := by simpa [s, dist_eq_norm] using hy
    have hy_lo : ‖x‖ / 2 ≤ ‖y‖ := by
      have := norm_sub_norm_le x y
      rw [norm_sub_rev] at this
      linarith
    have hy_hi : ‖y‖ ≤ (3 / 2 : ℝ) * ‖x‖ := by
      have := norm_sub_norm_le y x
      linarith
    have hK_le : heatKernel t y ≤ heatKernel t xhalf := by
      rw [heatKernel_apply, heatKernel_apply]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
      have hxh : ‖xhalf‖ = ‖x‖ / 2 := by
        simp only [xhalf, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        ring
      have hsq : ‖xhalf‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [hxh]; exact sq_le_sq' (by linarith) hy_lo
      have hdiv : ‖xhalf‖ ^ 2 / (4 * t) ≤ ‖y‖ ^ 2 / (4 * t) :=
        div_le_div_of_nonneg_right hsq (by positivity)
      rw [neg_div, neg_div]; linarith
    have hpow : t ^ (β / 2 - 1) * (2 * t)⁻¹ = (2 : ℝ)⁻¹ * t ^ (β / 2 - 2) := by
      rw [mul_inv, show t ^ (β / 2 - 1) * ((2 : ℝ)⁻¹ * t⁻¹) =
        (2 : ℝ)⁻¹ * (t ^ (β / 2 - 1) * t⁻¹) by ring, ← rpow_neg_one t, ← rpow_add ht']
      congr 2; ring
    simp only [F', norm_smul, Real.norm_eq_abs, innerSL_apply_norm]
    rw [abs_of_nonneg (by positivity : 0 ≤ t ^ (β / 2 - 1) * exp (-t)),
      abs_mul, abs_neg, abs_of_pos (inv_pos.mpr (by positivity)),
      abs_of_pos (heatKernel_pos ht' y)]
    calc t ^ (β / 2 - 1) * exp (-t) * ((2 * t)⁻¹ * heatKernel t y * ‖y‖)
        = (t ^ (β / 2 - 1) * (2 * t)⁻¹) * exp (-t) * heatKernel t y * ‖y‖ := by ring
      _ = (2 : ℝ)⁻¹ * t ^ (β / 2 - 2) * exp (-t) * heatKernel t y * ‖y‖ := by rw [hpow]
      _ ≤ (2 : ℝ)⁻¹ * t ^ (β / 2 - 2) * exp (-t) * heatKernel t xhalf * ((3 / 2 : ℝ) * ‖x‖) := by
          have h1 := mul_le_mul_of_nonneg_left hK_le
            (by positivity : 0 ≤ (2 : ℝ)⁻¹ * t ^ (β / 2 - 2) * exp (-t))
          exact mul_le_mul h1 hy_hi (norm_nonneg y)
            (mul_nonneg (by positivity) (heatKernel_pos ht' xhalf).le)
      _ = bound t := by simp only [bound]; ring
  have h_diff : ∀ᵐ t ∂(volume.restrict (Ioi 0)), ∀ y ∈ s,
      HasFDerivAt (fun z ↦ F z t) (F' y t) y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht y _
    exact (hasFDerivAt_heatKernel_space ht y).const_mul (t ^ (β / 2 - 1) * exp (-t))
  have hderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff
  have hscaled := hderiv.const_mul (Real.Gamma (β / 2))⁻¹
  have hfun : besselKernel β = fun y ↦ (Real.Gamma (β / 2))⁻¹ * ∫ t in Ioi (0 : ℝ), F y t := rfl
  rw [hfun]
  convert hscaled using 1
  have hF'_eq : ∀ t : ℝ, F' x t =
      (-(2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x) • innerSL ℝ x := fun t ↦ by
    simp only [F', smul_smul]; congr 1; ring
  simp_rw [hF'_eq]
  rw [integral_smul_const, smul_smul, besselGradCoeff_def]
  congr 1
  rw [← mul_neg, ← integral_neg]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring

theorem fderiv_besselKernel (β : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (besselKernel β) x = (-besselGradCoeff β x) • innerSL ℝ x :=
  (hasFDerivAt_besselKernel β hx).fderiv

theorem fderiv_besselKernel_apply (β : ℝ) {x : E} (hx : x ≠ 0) (v : E) :
    fderiv ℝ (besselKernel β) x v = -besselGradCoeff β x * ⟪x, v⟫_ℝ := by
  rw [fderiv_besselKernel β hx]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]

theorem fderiv_besselKernel_neg (β : ℝ) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (besselKernel β) (-x) = -fderiv ℝ (besselKernel β) x := by
  rw [fderiv_besselKernel β (neg_ne_zero.mpr hx), fderiv_besselKernel β hx,
    besselGradCoeff_neg, map_neg, smul_neg, neg_smul, neg_neg]

theorem norm_fderiv_besselKernel {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (besselKernel β) x‖ = besselGradCoeff β x * ‖x‖ := by
  rw [fderiv_besselKernel β hx, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (besselGradCoeff_nonneg hβ x), innerSL_apply_norm]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For `β > 1`, the spatial gradient `fderiv ℝ (besselKernel β)` is globally integrable on `E`. -/
theorem integrable_norm_fderiv_besselKernel {β : ℝ} (hβ : 1 < β) :
    Integrable (fun x : E ↦ ‖fderiv ℝ (besselKernel β) x‖) volume := by
  have hβ0 : 0 < β := lt_trans zero_lt_one hβ
  by_cases hsub : Subsingleton E
  · have h0 : (fun x : E ↦ ‖fderiv ℝ (besselKernel β) x‖) = 0 := by
      ext x
      have hconst : besselKernel β = fun _ : E ↦ besselKernel β (0 : E) :=
        funext fun y ↦ congrArg (besselKernel β) (Subsingleton.elim y (0 : E))
      rw [hconst, fderiv_const_apply]; simp
    rw [h0]; exact integrable_zero E ℝ volume
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
  have hae0 : ∀ᵐ x : E ∂volume, x ≠ 0 := by
    rw [ae_iff]; simp [measure_singleton (0 : E)]
  have hmeas_int : Measurable (fun p : E × ℝ ↦
      ENNReal.ofReal
        ((2 * p.2)⁻¹ * p.2 ^ (β / 2 - 1) * exp (-p.2) * heatKernel p.2 p.1 * ‖p.1‖)) := by
    have hK : Measurable (fun q : ℝ × E ↦ heatKernel q.1 q.2) := by
      have heq : (fun q : ℝ × E ↦ heatKernel q.1 q.2) = fun q ↦
          (4 * π * q.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * exp (-‖q.2‖ ^ 2 / (4 * q.1)) :=
        funext fun q ↦ heatKernel_apply q.1 q.2
      rw [heq]; fun_prop
    refine ENNReal.measurable_ofReal.comp ?_
    have h1 : Measurable (fun p : E × ℝ ↦ (2 * p.2)⁻¹ * p.2 ^ (β / 2 - 1) * exp (-p.2)) :=
      ((measurable_const.mul measurable_snd).inv.mul (measurable_snd.pow_const _)).mul
        (continuous_exp.measurable.comp measurable_snd.neg)
    exact (h1.mul (hK.comp (measurable_snd.prodMk measurable_fst))).mul
      (continuous_norm.measurable.comp measurable_fst)
  have hmeas_n : AEStronglyMeasurable (fun x : E ↦ ‖fderiv ℝ (besselKernel β) x‖) volume := by
    have hmeas_g : Measurable (fun x : E ↦
        ((Real.Gamma (β / 2))⁻¹ *
          (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) *
            heatKernel t x * ‖x‖)).toReal)) :=
      measurable_const.mul (hmeas_int.lintegral_prod_right').ennreal_toReal
    refine hmeas_g.aestronglyMeasurable.congr (hae0.mono fun x hx ↦ ?_)
    dsimp only
    rw [norm_fderiv_besselKernel hβ0 hx, besselGradCoeff_def, mul_assoc, ← integral_mul_const]
    have hint : IntegrableOn (fun t : ℝ ↦
        (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖) (Ioi 0) volume := by
      have hbase : IntegrableOn
          (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (β / 2 - 2) * exp (-t) * heatKernel t x) * ‖x‖)
          (Ioi 0) volume :=
        ((integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (β / 2 - 2) hx).const_mul
          (2 : ℝ)⁻¹).mul_const ‖x‖
      refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht' : 0 < t := ht
      have hpow : t⁻¹ * t ^ (β / 2 - 1) = t ^ (β / 2 - 2) := by
        rw [← rpow_neg_one t, ← rpow_add ht']; congr 1; ring
      rw [mul_inv, show (2 : ℝ)⁻¹ * t⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖ =
        (2 : ℝ)⁻¹ * ((t⁻¹ * t ^ (β / 2 - 1)) * exp (-t) * heatKernel t x) * ‖x‖ by ring, hpow]
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := ht; have hK := (heatKernel_pos ht' x).le; positivity),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
        have ht' : 0 < t := ht; have hK := (heatKernel_pos ht' x).le; positivity)]
  refine ⟨hmeas_n, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  obtain ⟨C₁, hC₁⟩ := exists_integral_norm_iteratedFDeriv_heatKernel_le (E := E) 1
  have hγ : 0 < (Real.Gamma (β / 2))⁻¹ := inv_pos.mpr (Real.Gamma_pos_of_pos (half_pos hβ0))
  have hcongr : ∀ᵐ x : E ∂volume, ‖‖fderiv ℝ (besselKernel β) x‖‖ₑ =
      ENNReal.ofReal (Real.Gamma (β / 2))⁻¹ *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) *
          heatKernel t x * ‖x‖) := by
    filter_upwards [hae0] with x hx
    rw [Real.eNorm_eq_ofReal (norm_nonneg _), norm_fderiv_besselKernel hβ0 hx, besselGradCoeff_def,
      mul_assoc, ← integral_mul_const, ENNReal.ofReal_mul hγ.le]
    have hint : IntegrableOn (fun t : ℝ ↦
        (2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖) (Ioi 0) volume := by
      have hbase : IntegrableOn
          (fun t : ℝ ↦ (2 : ℝ)⁻¹ * (t ^ (β / 2 - 2) * exp (-t) * heatKernel t x) * ‖x‖)
          (Ioi 0) volume :=
        ((integrableOn_rpow_mul_exp_mul_heatKernel_of_ne_zero (E := E) (β / 2 - 2) hx).const_mul
          (2 : ℝ)⁻¹).mul_const ‖x‖
      refine hbase.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht' : 0 < t := ht
      have hpow : t⁻¹ * t ^ (β / 2 - 1) = t ^ (β / 2 - 2) := by
        rw [← rpow_neg_one t, ← rpow_add ht']; congr 1; ring
      rw [mul_inv, show (2 : ℝ)⁻¹ * t⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖ =
        (2 : ℝ)⁻¹ * ((t⁻¹ * t ^ (β / 2 - 1)) * exp (-t) * heatKernel t x) * ‖x‖ by ring, hpow]
    rw [ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioi).mono
      fun t ht ↦ by have ht' : 0 < t := ht; have hK := (heatKernel_pos ht' x).le; positivity)]
  rw [lintegral_congr_ae hcongr, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap hmeas_int.aemeasurable]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  have hinner : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x : E, ENNReal.ofReal ((2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖) ≤
      ENNReal.ofReal (max C₁ 0 * (t ^ ((β - 1) / 2 - 1) * exp (-t))) := fun t ht ↦ by
    have ht' : 0 < t := ht
    have hcoeff : 0 ≤ t ^ (β / 2 - 1) * exp (-t) := by positivity
    have hfac : ∀ x : E,
        ENNReal.ofReal ((2 * t)⁻¹ * t ^ (β / 2 - 1) * exp (-t) * heatKernel t x * ‖x‖) =
        ENNReal.ofReal (t ^ (β / 2 - 1) * exp (-t)) *
          ENNReal.ofReal (‖iteratedFDeriv ℝ 1 (heatKernel t) x‖) := fun x ↦ by
      rw [norm_iteratedFDeriv_one, norm_fderiv_heatKernel ht' x, ← ENNReal.ofReal_mul hcoeff]
      congr 1; ring
    simp_rw [hfac]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_iteratedFDeriv_heatKernel ht' 1).norm
        (.of_forall fun _ ↦ norm_nonneg _), ← ENNReal.ofReal_mul hcoeff]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := hC₁ t ht'
    rw [Nat.cast_one] at h1
    have hpow : t ^ (β / 2 - 1) * t ^ (-(1 : ℝ) / 2) = t ^ ((β - 1) / 2 - 1) := by
      rw [← rpow_add ht']; congr 1; ring
    calc t ^ (β / 2 - 1) * exp (-t) * ∫ x : E, ‖iteratedFDeriv ℝ 1 (heatKernel t) x‖
        ≤ t ^ (β / 2 - 1) * exp (-t) * (max C₁ 0 * t ^ (-(1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) hcoeff
      _ = max C₁ 0 * ((t ^ (β / 2 - 1) * t ^ (-(1 : ℝ) / 2)) * exp (-t)) := by ring
      _ = max C₁ 0 * (t ^ ((β - 1) / 2 - 1) * exp (-t)) := by rw [hpow]
  refine (setLIntegral_mono' measurableSet_Ioi hinner).trans_lt ?_
  have hγ_int : IntegrableOn (fun t : ℝ ↦ max C₁ 0 * (t ^ ((β - 1) / 2 - 1) * exp (-t)))
      (Ioi 0) volume :=
    ((Real.GammaIntegral_convergent (half_pos (sub_pos.mpr hβ))).congr_fun
      (fun t _ ↦ mul_comm _ _) measurableSet_Ioi).const_mul (max C₁ 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hγ_int ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht ↦ by have ht' : 0 < t := ht; positivity)]
  exact ENNReal.ofReal_lt_top

end BesselGrad

/-! ### Elementary 1D subordinate integral lower bound and Harnack comparability -/

section SubordHarnack

/-- The 1D subordinate integral `∫_{t > 0} t ^ γ * exp (-t - r ^ 2 / (4 * t)) dt`. -/
noncomputable def subordInt (γ r : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), t ^ γ * exp (-t - r ^ 2 / (4 * t))

theorem subordInt_def (γ r : ℝ) :
    subordInt γ r = ∫ t in Ioi (0 : ℝ), t ^ γ * exp (-t - r ^ 2 / (4 * t)) := rfl

@[simp]
theorem subordInt_neg (γ r : ℝ) : subordInt γ (-r) = subordInt γ r := by
  simp [subordInt_def]

theorem integrableOn_subordInt (γ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ t ^ γ * exp (-t - r ^ 2 / (4 * t))) (Ioi 0) volume := by
  have h := integrableOn_rpow_mul_exp_neg_sub_div γ zero_lt_one (by positivity : 0 < r ^ 2 / 4)
  refine h.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  congr 2; ring

theorem subordInt_nonneg (γ r : ℝ) : 0 ≤ subordInt γ r :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have ht' : 0 < t := ht; positivity

/-- Elementary 1D lower bound on `subordInt γ r` for `r ≥ 1`:
`subordInt γ r ≥ c * r ^ (γ + 1 / 2) * exp (-r)` with `c > 0`. -/
theorem exists_subordInt_ge (γ : ℝ) :
    ∃ c > 0, ∀ r : ℝ, 1 ≤ r → c * r ^ (γ + 1 / 2) * exp (-r) ≤ subordInt γ r := by
  let c : ℝ := (1 / 2 : ℝ) * exp (-1 / 2) * min (2 ^ (-γ)) 1
  have hc : 0 < c := by positivity
  refine ⟨c, hc, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hsr_pos : 0 < √r := sqrt_pos.mpr hr0
  have hsr_le : √r ≤ r := by
    have hsq : √r ^ 2 ≤ r ^ 2 := by rw [sq_sqrt hr0.le]; nlinarith
    exact le_of_sq_le_sq hsq hr0.le
  let a : ℝ := r / 2
  let b : ℝ := r / 2 + √r / 2
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun t ht ↦ lt_trans (half_pos hr0) ht.1
  have hint := integrableOn_subordInt γ hr0
  have hpt : ∀ t ∈ Ioc a b,
      exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r) ≤
        t ^ γ * exp (-t - r ^ 2 / (4 * t)) := fun t ⟨hta, htb⟩ ↦ by
    have ht_lo : r / 2 ≤ t := hta.le
    have ht_hi : t ≤ r := by dsimp only [b] at htb; linarith
    have ht0 : 0 < t := lt_of_lt_of_le (half_pos hr0) ht_lo
    have hpow : min (2 ^ (-γ)) 1 * r ^ γ ≤ t ^ γ := by
      by_cases hγ0 : 0 ≤ γ
      · have h1 : (r / 2) ^ γ ≤ t ^ γ := rpow_le_rpow (by positivity) ht_lo hγ0
        have h2 : (r / 2) ^ γ = 2 ^ (-γ) * r ^ γ := by
          rw [div_eq_mul_inv, mul_rpow hr0.le (by norm_num), inv_rpow (by norm_num),
            ← rpow_neg (by norm_num), mul_comm]
        calc min (2 ^ (-γ)) 1 * r ^ γ ≤ 2 ^ (-γ) * r ^ γ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (r / 2) ^ γ := h2.symm
          _ ≤ t ^ γ := h1
      · push Not at hγ0
        calc min (2 ^ (-γ)) 1 * r ^ γ ≤ 1 * r ^ γ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
          _ = r ^ γ := one_mul _
          _ ≤ t ^ γ := rpow_le_rpow_of_nonpos ht0 ht_hi hγ0.le
    have hquad : t + r ^ 2 / (4 * t) ≤ r + 1 / 2 := by
      have hid : t + r ^ 2 / (4 * t) - r = (2 * t - r) ^ 2 / (4 * t) := by
        field_simp [ht0.ne']; ring
      have hdiff_nn : 0 ≤ 2 * t - r := by linarith
      have hdiff_le : 2 * t - r ≤ √r := by dsimp only [b] at htb; linarith
      have hsq : (2 * t - r) ^ 2 ≤ r := by
        calc (2 * t - r) ^ 2 ≤ √r ^ 2 := sq_le_sq' (by linarith) hdiff_le
          _ = r := sq_sqrt hr0.le
      have hdiv : (2 * t - r) ^ 2 / (4 * t) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hexp : exp (-1 / 2) * exp (-r) ≤ exp (-t - r ^ 2 / (4 * t)) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    calc exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r)
        = (min (2 ^ (-γ)) 1 * r ^ γ) * (exp (-1 / 2) * exp (-r)) := by ring
      _ ≤ t ^ γ * exp (-t - r ^ 2 / (4 * t)) :=
          mul_le_mul hpow hexp (by positivity) (by positivity)
  have h1 : (√r / 2) * (exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r)) ≤
      ∫ t in Ioc a b, t ^ γ * exp (-t - r ^ 2 / (4 * t)) := by
    have hconst : ∫ _ in Ioc a b, (exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r)) =
        (√r / 2) * (exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r)) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      simp only [a, b]; ring
    rw [← hconst]
    exact setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      (hint.mono_set hsub) measurableSet_Ioc hpt
  have h2 : ∫ t in Ioc a b, t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤ subordInt γ r :=
    setIntegral_mono_set hint ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht' : 0 < t := ht; positivity) (Eventually.of_forall hsub)
  have hrpow : √r * r ^ γ = r ^ (γ + 1 / 2) := by
    rw [sqrt_eq_rpow, ← rpow_add hr0]; congr 1; ring
  calc c * r ^ (γ + 1 / 2) * exp (-r)
      = (√r / 2) * (exp (-1 / 2) * min (2 ^ (-γ)) 1 * r ^ γ * exp (-r)) := by
        simp only [c, ← hrpow]; ring
    _ ≤ subordInt γ r := h1.trans h2

/-- Small-`t` upper bound: on `(0, r / 4]` for `r ≥ 1`, the integral decays like
`C * exp (-r - r / 16)`. -/
theorem exists_subordInt_small_le (γ : ℝ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r →
      ∫ t in Ioc (0 : ℝ) (r / 4), t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤ C * exp (-r - r / 16) := by
  let C : ℝ := ∫ t in Ioi (0 : ℝ), t ^ γ * exp (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t)
  have hC_int := integrableOn_rpow_mul_exp_neg_sub_div γ (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 64)
  have hC0 : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have ht' : 0 < t := ht; positivity
  refine ⟨C, hC0, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hpt : ∀ t ∈ Ioc (0 : ℝ) (r / 4),
      t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
        exp (-r - r / 16) * (t ^ γ * exp (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t)) :=
    fun t ⟨ht0, ht4⟩ ↦ by
    have hid : t + r ^ 2 / (4 * t) = r + (r - 2 * t) ^ 2 / (4 * t) := by
      field_simp [ht0.ne']; ring
    have hdiff : r / 2 ≤ r - 2 * t := by linarith
    have hsq : r ^ 2 / 4 ≤ (r - 2 * t) ^ 2 := by
      have : (r / 2) ^ 2 ≤ (r - 2 * t) ^ 2 := sq_le_sq' (by linarith) hdiff
      linarith
    have h1 : r ^ 2 / (16 * t) ≤ (r - 2 * t) ^ 2 / (4 * t) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : r / 16 ≤ r ^ 2 / (64 * t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have h3 : (1 / 64 : ℝ) / t ≤ r ^ 2 / (64 * t) := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith
      rw [div_div]; exact div_le_div_of_nonneg_right hr2 (by positivity)
    have h4 : (1 / 2 : ℝ) * t ≤ r ^ 2 / (32 * t) := by
      rw [le_div_iff₀ (by positivity)]
      have h4t : 4 * t ≤ r := by linarith
      have : (4 * t) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) h4t
      nlinarith
    have hsum : r ^ 2 / (16 * t) = r ^ 2 / (64 * t) + r ^ 2 / (64 * t) + r ^ 2 / (32 * t) := by
      ring
    have hexp : -t - r ^ 2 / (4 * t) ≤ (-r - r / 16) + (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t) := by
      linarith
    calc t ^ γ * exp (-t - r ^ 2 / (4 * t))
        ≤ t ^ γ * exp ((-r - r / 16) + (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t)) :=
          mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)
      _ = exp (-r - r / 16) * (t ^ γ * exp (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t)) := by
          rw [exp_add]; ring
  have h1 : ∫ t in Ioc (0 : ℝ) (r / 4), t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
      ∫ t in Ioc (0 : ℝ) (r / 4),
        exp (-r - r / 16) * (t ^ γ * exp (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t)) :=
    setIntegral_mono_on ((integrableOn_subordInt γ hr0).mono_set Ioc_subset_Ioi_self)
      ((hC_int.mono_set Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc hpt
  rw [integral_const_mul] at h1
  have h2 : ∫ t in Ioc (0 : ℝ) (r / 4), t ^ γ * exp (-(1 / 2 : ℝ) * t - (1 / 64 : ℝ) / t) ≤ C :=
    setIntegral_mono_set hC_int ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
      have ht' : 0 < t := ht; positivity) (Eventually.of_forall Ioc_subset_Ioi_self)
  calc ∫ t in Ioc (0 : ℝ) (r / 4), t ^ γ * exp (-t - r ^ 2 / (4 * t))
      ≤ exp (-r - r / 16) * C := h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
    _ = C * exp (-r - r / 16) := mul_comm _ _

/-- **Elementary 1D Harnack comparability** for `subordInt γ`: for any `γ : ℝ` and `L ≥ 0`, there
exists `C ≥ 0` such that `subordInt γ r₁ ≤ C * subordInt γ r₂` whenever `r₁, r₂ ≥ 1` and
`|r₁ - r₂| ≤ L`. -/
theorem exists_subordInt_harnack (γ : ℝ) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ r₁ r₂ : ℝ, 1 ≤ r₁ → 1 ≤ r₂ → |r₁ - r₂| ≤ L →
      subordInt γ r₁ ≤ C * subordInt γ r₂ := by
  obtain ⟨c_lo, hc_lo, hlo⟩ := exists_subordInt_ge γ
  obtain ⟨C_sm, hC_sm0, hsm⟩ := exists_subordInt_small_le γ
  obtain ⟨M_dec, hM_dec0, hdec⟩ := exists_rpow_mul_exp_neg_mul_le (-(γ + 1 / 2))
    (by norm_num : (0 : ℝ) < 1 / 16)
  let C₁ : ℝ := C_sm * exp (L + L / 16) * M_dec / c_lo
  let C₂ : ℝ := exp (L * (2 + L))
  refine ⟨C₁ + C₂, by positivity, fun r₁ r₂ hr₁ hr₂ hdiff ↦ ?_⟩
  have hr₁0 : 0 < r₁ := lt_of_lt_of_le zero_lt_one hr₁
  have hr₂0 : 0 < r₂ := lt_of_lt_of_le zero_lt_one hr₂
  have hint₁ := integrableOn_subordInt γ hr₁0
  have hint₂ := integrableOn_subordInt γ hr₂0
  have hsplit : subordInt γ r₁ =
      (∫ t in Ioc (0 : ℝ) (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t))) +
      ∫ t in Ioi (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t)) := by
    rw [subordInt_def, ← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ r₁ / 4),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint₁.mono_set Ioc_subset_Ioi_self)
        (hint₁.mono_set (Ioi_subset_Ioi (by positivity)))]
  have hpart1 : ∫ t in Ioc (0 : ℝ) (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t)) ≤
      C₁ * subordInt γ r₂ := by
    have hr_ge : r₂ - L ≤ r₁ := by linarith [(abs_le.mp hdiff).1]
    have hexp_shift : exp (-r₁ - r₁ / 16) ≤ exp (L + L / 16) * exp (-r₂ - r₂ / 16) := by
      rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
    have hpow_absorb : exp (-r₂ - r₂ / 16) ≤ M_dec * (r₂ ^ (γ + 1 / 2) * exp (-r₂)) := by
      have hd := hdec r₂ hr₂
      have hmul : r₂ ^ (γ + 1 / 2) * r₂ ^ (-(γ + 1 / 2)) = 1 := by
        rw [← rpow_add hr₂0, add_neg_cancel, rpow_zero]
      calc exp (-r₂ - r₂ / 16)
          = (r₂ ^ (γ + 1 / 2) * r₂ ^ (-(γ + 1 / 2))) * (exp (-(1 / 16 : ℝ) * r₂) * exp (-r₂)) := by
            rw [hmul, one_mul, ← exp_add]; congr 1; ring
        _ = (r₂ ^ (-(γ + 1 / 2)) * exp (-(1 / 16 : ℝ) * r₂)) * (r₂ ^ (γ + 1 / 2) * exp (-r₂)) := by
            ring
        _ ≤ M_dec * (r₂ ^ (γ + 1 / 2) * exp (-r₂)) :=
            mul_le_mul_of_nonneg_right hd (by positivity)
    have hlow := hlo r₂ hr₂
    have hpow_le : r₂ ^ (γ + 1 / 2) * exp (-r₂) ≤ c_lo⁻¹ * subordInt γ r₂ := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc_lo]; linarith
    calc ∫ t in Ioc (0 : ℝ) (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t))
        ≤ C_sm * exp (-r₁ - r₁ / 16) := hsm r₁ hr₁
      _ ≤ C_sm * (exp (L + L / 16) * exp (-r₂ - r₂ / 16)) :=
          mul_le_mul_of_nonneg_left hexp_shift hC_sm0
      _ ≤ C_sm * (exp (L + L / 16) * (M_dec * (r₂ ^ (γ + 1 / 2) * exp (-r₂)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_absorb (exp_pos _).le) hC_sm0
      _ ≤ C_sm * (exp (L + L / 16) * (M_dec * (c_lo⁻¹ * subordInt γ r₂))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le hM_dec0) (exp_pos _).le)
            hC_sm0
      _ = C₁ * subordInt γ r₂ := by simp only [C₁]; ring
  have hpart2 : ∫ t in Ioi (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t)) ≤
      C₂ * subordInt γ r₂ := by
    have hpt : ∀ t ∈ Ioi (r₁ / 4),
        t ^ γ * exp (-t - r₁ ^ 2 / (4 * t)) ≤
          C₂ * (t ^ γ * exp (-t - r₂ ^ 2 / (4 * t))) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans (by positivity) ht
      have h4t : r₁ < 4 * t := by linarith [Set.mem_Ioi.mp ht]
      have hr2_le : r₂ ≤ r₁ + L := by linarith [(abs_le.mp hdiff).1]
      have hsq_diff : r₂ ^ 2 - r₁ ^ 2 ≤ L * (2 * r₁ + L) := by
        have : r₂ - r₁ ≤ L := by linarith [(abs_le.mp hdiff).1]
        nlinarith
      have hdiv : (r₂ ^ 2 - r₁ ^ 2) / (4 * t) ≤ L * (2 + L) := by
        rw [div_le_iff₀ (by positivity)]
        have hL2 : L * (2 * r₁ + L) ≤ L * (2 + L) * r₁ := by nlinarith [mul_nonneg hL hL, hr₁]
        nlinarith [mul_nonneg hL (show 0 ≤ 2 + L by linarith)]
      have hexp : -t - r₁ ^ 2 / (4 * t) ≤ L * (2 + L) + (-t - r₂ ^ 2 / (4 * t)) := by
        have heq : (r₂ ^ 2 - r₁ ^ 2) / (4 * t) = r₂ ^ 2 / (4 * t) - r₁ ^ 2 / (4 * t) := by
          rw [sub_div]
        linarith
      calc t ^ γ * exp (-t - r₁ ^ 2 / (4 * t))
          ≤ t ^ γ * exp (L * (2 + L) + (-t - r₂ ^ 2 / (4 * t))) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)
        _ = C₂ * (t ^ γ * exp (-t - r₂ ^ 2 / (4 * t))) := by
            simp only [C₂]; rw [exp_add]; ring
    have h1 := setIntegral_mono_on (hint₁.mono_set (Ioi_subset_Ioi (by positivity)))
      ((hint₂.mono_set (Ioi_subset_Ioi (by positivity))).const_mul C₂) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi (r₁ / 4), t ^ γ * exp (-t - r₂ ^ 2 / (4 * t)) ≤ subordInt γ r₂ :=
      setIntegral_mono_set hint₂ ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht; positivity)
        (Eventually.of_forall (Ioi_subset_Ioi (by positivity)))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
  rw [hsplit]
  calc (∫ t in Ioc (0 : ℝ) (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t))) +
        ∫ t in Ioi (r₁ / 4), t ^ γ * exp (-t - r₁ ^ 2 / (4 * t))
      ≤ C₁ * subordInt γ r₂ + C₂ * subordInt γ r₂ := add_le_add hpart1 hpart2
    _ = (C₁ + C₂) * subordInt γ r₂ := by ring

/-- Order shift upper bound: `subordInt (γ - 1) r ≤ C * r⁻¹ * subordInt γ r` for `r ≥ 1`. -/
theorem exists_subordInt_shift_le (γ : ℝ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → subordInt (γ - 1) r ≤ C * r⁻¹ * subordInt γ r := by
  obtain ⟨c_lo, hc_lo, hlo⟩ := exists_subordInt_ge γ
  obtain ⟨C_sm, hC_sm0, hsm⟩ := exists_subordInt_small_le (γ - 1)
  obtain ⟨M_dec, hM_dec0, hdec⟩ := exists_rpow_mul_exp_neg_mul_le (1 - (γ + 1 / 2))
    (by norm_num : (0 : ℝ) < 1 / 16)
  let C₁ : ℝ := C_sm * M_dec / c_lo
  refine ⟨C₁ + 4, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hint1 := integrableOn_subordInt (γ - 1) hr0
  have hint2 := integrableOn_subordInt γ hr0
  have hsplit : subordInt (γ - 1) r =
      (∫ t in Ioc (0 : ℝ) (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t))) +
      ∫ t in Ioi (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t)) := by
    rw [subordInt_def, ← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ r / 4),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint1.mono_set Ioc_subset_Ioi_self)
        (hint1.mono_set (Ioi_subset_Ioi (by positivity)))]
  have hpart1 : ∫ t in Ioc (0 : ℝ) (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t)) ≤
      C₁ * r⁻¹ * subordInt γ r := by
    have hpow_absorb : exp (-r - r / 16) ≤ M_dec * r⁻¹ * (r ^ (γ + 1 / 2) * exp (-r)) := by
      have hd := hdec r hr
      have hmul : r⁻¹ * r ^ (γ + 1 / 2) * r ^ (1 - (γ + 1 / 2)) = 1 := by
        rw [← rpow_neg_one r, ← rpow_add hr0, ← rpow_add hr0,
          show (-1 : ℝ) + (γ + 1 / 2) + (1 - (γ + 1 / 2)) = 0 by ring, rpow_zero]
      calc exp (-r - r / 16)
          = (r⁻¹ * r ^ (γ + 1 / 2) * r ^ (1 - (γ + 1 / 2))) *
              (exp (-(1 / 16 : ℝ) * r) * exp (-r)) := by
            rw [hmul, one_mul, ← exp_add]; congr 1; ring
        _ = (r ^ (1 - (γ + 1 / 2)) * exp (-(1 / 16 : ℝ) * r)) * r⁻¹ *
              (r ^ (γ + 1 / 2) * exp (-r)) := by ring
        _ ≤ M_dec * r⁻¹ * (r ^ (γ + 1 / 2) * exp (-r)) := by
            have h1 := mul_le_mul_of_nonneg_right hd (inv_nonneg.mpr hr0.le)
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hlow : r ^ (γ + 1 / 2) * exp (-r) ≤ c_lo⁻¹ * subordInt γ r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc_lo]; linarith [hlo r hr]
    calc ∫ t in Ioc (0 : ℝ) (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t))
        ≤ C_sm * exp (-r - r / 16) := hsm r hr
      _ ≤ C_sm * (M_dec * r⁻¹ * (r ^ (γ + 1 / 2) * exp (-r))) :=
          mul_le_mul_of_nonneg_left hpow_absorb hC_sm0
      _ ≤ C_sm * (M_dec * r⁻¹ * (c_lo⁻¹ * subordInt γ r)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlow (by positivity)) hC_sm0
      _ = C₁ * r⁻¹ * subordInt γ r := by simp only [C₁]; ring
  have hpart2 : ∫ t in Ioi (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t)) ≤
      4 * r⁻¹ * subordInt γ r := by
    have hpt : ∀ t ∈ Ioi (r / 4),
        t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t)) ≤
          (4 * r⁻¹) * (t ^ γ * exp (-t - r ^ 2 / (4 * t))) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans (by positivity) ht
      have hti : t⁻¹ ≤ 4 * r⁻¹ := by
        rw [show (4 : ℝ) * r⁻¹ = (r / 4)⁻¹ by field_simp [hr0.ne']]
        exact inv_anti₀ (by positivity) (Set.mem_Ioi.mp ht).le
      have hpow : t ^ (γ - 1) = t⁻¹ * t ^ γ := by
        rw [← rpow_neg_one t, ← rpow_add ht0]; congr 1; ring
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_right hti (by positivity)
    have h1 := setIntegral_mono_on (hint1.mono_set (Ioi_subset_Ioi (by positivity)))
      ((hint2.mono_set (Ioi_subset_Ioi (by positivity))).const_mul (4 * r⁻¹)) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi (r / 4), t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤ subordInt γ r :=
      setIntegral_mono_set hint2 ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht; positivity)
        (Eventually.of_forall (Ioi_subset_Ioi (by positivity)))
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [hsplit]
  calc (∫ t in Ioc (0 : ℝ) (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t))) +
        ∫ t in Ioi (r / 4), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t))
      ≤ C₁ * r⁻¹ * subordInt γ r + 4 * r⁻¹ * subordInt γ r := add_le_add hpart1 hpart2
    _ = (C₁ + 4) * r⁻¹ * subordInt γ r := by ring

/-- Order shift lower bound: `subordInt γ r ≤ C * r * subordInt (γ - 1) r` for `r ≥ 1`. -/
theorem exists_subordInt_le_shift (γ : ℝ) :
    ∃ C ≥ 0, ∀ r : ℝ, 1 ≤ r → subordInt γ r ≤ C * r * subordInt (γ - 1) r := by
  obtain ⟨c_lo, hc_lo, hlo⟩ := exists_subordInt_ge (γ - 1)
  obtain ⟨M_dec, hM_dec0, hdec⟩ := exists_rpow_mul_exp_neg_mul_le (-(γ + 1 / 2)) zero_lt_one
  have hI_int : IntegrableOn (fun t : ℝ ↦ t ^ γ * exp (-(1 / 2 : ℝ) * t)) (Ioi 1) volume := by
    obtain ⟨M, _, hM⟩ := exists_rpow_mul_exp_neg_mul_le γ (by norm_num : (0 : ℝ) < 1 / 4)
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ * exp (-(1 / 2 : ℝ) * t)) (Ioi 1) :=
      (ContinuousOn.rpow_const continuousOn_id fun t ht ↦
        Or.inl (ne_of_gt (lt_trans zero_lt_one ht))).mul
        (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 1).const_mul M).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    rw [Real.norm_of_nonneg (by have ht0 : 0 < t := lt_trans zero_lt_one ht; positivity)]
    have hsplit : -(1 / 2 : ℝ) * t = -(1 / 4 : ℝ) * t + -(1 / 4 : ℝ) * t := by ring
    rw [hsplit, exp_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hM t ht1) (exp_pos _).le
  let I : ℝ := ∫ t in Ioi (1 : ℝ), t ^ γ * exp (-(1 / 2 : ℝ) * t)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have ht0 : 0 < t := lt_trans zero_lt_one ht; positivity
  let C₂ : ℝ := I * M_dec / c_lo
  refine ⟨4 + C₂, by positivity, fun r hr ↦ ?_⟩
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hint1 := integrableOn_subordInt γ hr0
  have hint2 := integrableOn_subordInt (γ - 1) hr0
  have hsplit : subordInt γ r =
      (∫ t in Ioc (0 : ℝ) (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t))) +
      ∫ t in Ioi (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t)) := by
    rw [subordInt_def, ← Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ 4 * r),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint1.mono_set Ioc_subset_Ioi_self)
        (hint1.mono_set (Ioi_subset_Ioi (by positivity)))]
  have hpart1 : ∫ t in Ioc (0 : ℝ) (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
      4 * r * subordInt (γ - 1) r := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) (4 * r),
        t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
          (4 * r) * (t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t))) := fun t ⟨ht0, ht4⟩ ↦ by
      have hpow : t ^ γ = t * t ^ (γ - 1) := by
        conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
        rw [rpow_add ht0, rpow_one]
      rw [hpow, mul_assoc]
      exact mul_le_mul_of_nonneg_right ht4 (by positivity)
    have h1 := setIntegral_mono_on (hint1.mono_set Ioc_subset_Ioi_self)
      ((hint2.mono_set Ioc_subset_Ioi_self).const_mul (4 * r)) measurableSet_Ioc hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioc (0 : ℝ) (4 * r), t ^ (γ - 1) * exp (-t - r ^ 2 / (4 * t)) ≤
        subordInt (γ - 1) r :=
      setIntegral_mono_set hint2 ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht' : 0 < t := ht; positivity) (Eventually.of_forall Ioc_subset_Ioi_self)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hpart2 : ∫ t in Ioi (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
      C₂ * r * subordInt (γ - 1) r := by
    have hsub1 : Ioi (4 * r) ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi (by linarith)
    have hpt : ∀ t ∈ Ioi (4 * r),
        t ^ γ * exp (-t - r ^ 2 / (4 * t)) ≤
          exp (-2 * r) * (t ^ γ * exp (-(1 / 2 : ℝ) * t)) := fun t ht ↦ by
      have ht0 : 0 < t := lt_trans (by positivity) ht
      have h4r : 4 * r < t := ht
      have hexp : -t - r ^ 2 / (4 * t) ≤ -2 * r + -(1 / 2 : ℝ) * t := by
        have : 0 ≤ r ^ 2 / (4 * t) := by positivity
        linarith
      calc t ^ γ * exp (-t - r ^ 2 / (4 * t))
          ≤ t ^ γ * exp (-2 * r + -(1 / 2 : ℝ) * t) :=
            mul_le_mul_of_nonneg_left (exp_le_exp.mpr hexp) (by positivity)
        _ = exp (-2 * r) * (t ^ γ * exp (-(1 / 2 : ℝ) * t)) := by rw [exp_add]; ring
    have h1 := setIntegral_mono_on (hint1.mono_set (Ioi_subset_Ioi (by positivity)))
      ((hI_int.mono_set hsub1).const_mul (exp (-2 * r))) measurableSet_Ioi hpt
    rw [integral_const_mul] at h1
    have h2 : ∫ t in Ioi (4 * r), t ^ γ * exp (-(1 / 2 : ℝ) * t) ≤ I :=
      setIntegral_mono_set hI_int ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ by
        have ht0 : 0 < t := lt_trans zero_lt_one ht; positivity) (Eventually.of_forall hsub1)
    have hpow_absorb : exp (-2 * r) ≤ M_dec * r * (r ^ (γ - 1 + 1 / 2) * exp (-r)) := by
      have hd := hdec r hr
      have hmul : r * r ^ (γ - 1 + 1 / 2) * r ^ (-(γ + 1 / 2)) = 1 := by
        conv_lhs => arg 1; arg 1; rw [← rpow_one r]
        rw [← rpow_add hr0, ← rpow_add hr0,
          show (1 : ℝ) + (γ - 1 + 1 / 2) + -(γ + 1 / 2) = 0 by ring, rpow_zero]
      calc exp (-2 * r)
          = (r * r ^ (γ - 1 + 1 / 2) * r ^ (-(γ + 1 / 2))) * (exp (-1 * r) * exp (-r)) := by
            rw [hmul, one_mul, ← exp_add]; congr 1; ring
        _ = (r ^ (-(γ + 1 / 2)) * exp (-1 * r)) * r * (r ^ (γ - 1 + 1 / 2) * exp (-r)) := by ring
        _ ≤ M_dec * r * (r ^ (γ - 1 + 1 / 2) * exp (-r)) := by
            have h := mul_le_mul_of_nonneg_right hd hr0.le
            exact mul_le_mul_of_nonneg_right h (by positivity)
    have hlow : r ^ (γ - 1 + 1 / 2) * exp (-r) ≤ c_lo⁻¹ * subordInt (γ - 1) r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc_lo]; linarith [hlo r hr]
    calc ∫ t in Ioi (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t))
        ≤ exp (-2 * r) * I := h1.trans (mul_le_mul_of_nonneg_left h2 (exp_pos _).le)
      _ ≤ (M_dec * r * (r ^ (γ - 1 + 1 / 2) * exp (-r))) * I :=
          mul_le_mul_of_nonneg_right hpow_absorb hI0
      _ ≤ (M_dec * r * (c_lo⁻¹ * subordInt (γ - 1) r)) * I :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by positivity)) hI0
      _ = C₂ * r * subordInt (γ - 1) r := by simp only [C₂]; ring
  rw [hsplit]
  calc (∫ t in Ioc (0 : ℝ) (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t))) +
        ∫ t in Ioi (4 * r), t ^ γ * exp (-t - r ^ 2 / (4 * t))
      ≤ 4 * r * subordInt (γ - 1) r + C₂ * r * subordInt (γ - 1) r := add_le_add hpart1 hpart2
    _ = (4 + C₂) * r * subordInt (γ - 1) r := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expresses `besselKernel β x` as a positive constant times
`subordInt (β / 2 - d / 2 - 1) ‖x‖`. -/
theorem besselKernel_eq_subordInt (β : ℝ) (x : E) :
    besselKernel β x =
      (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖x‖ := by
  rw [besselKernel_def, subordInt_def, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  rw [heatKernel_apply, mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht'.le]
  have hpow : t ^ (β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      t ^ (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) := by
    rw [← rpow_add ht']; congr 1; ring
  have hexp : exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)) = exp (-t - ‖x‖ ^ 2 / (4 * t)) := by
    rw [← exp_add]; congr 1; ring
  calc t ^ (β / 2 - 1) * exp (-t) *
        ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖x‖ ^ 2 / (4 * t)))
      = (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((t ^ (β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)))) := by ring
    _ = (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (t ^ (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) * exp (-t - ‖x‖ ^ 2 / (4 * t))) := by
        rw [hpow, hexp]

/-- Expresses `besselGradCoeff β x` as a positive constant times
`subordInt (β / 2 - d / 2 - 2) ‖x‖`. -/
theorem besselGradCoeff_eq_subordInt (β : ℝ) (x : E) :
    besselGradCoeff β x =
      (2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) ‖x‖ := by
  rw [besselGradCoeff_def, subordInt_def, mul_inv, mul_comm (2 : ℝ)⁻¹, mul_assoc, mul_assoc]
  congr 1
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht' : 0 < t := ht
  rw [heatKernel_apply, mul_rpow (by positivity : (0 : ℝ) ≤ 4 * π) ht'.le, mul_inv]
  have hpow : t⁻¹ * t ^ (β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) =
      t ^ (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) := by
    rw [← rpow_neg_one t, ← rpow_add ht', ← rpow_add ht']; congr 1; ring
  have hexp : exp (-t) * exp (-‖x‖ ^ 2 / (4 * t)) = exp (-t - ‖x‖ ^ 2 / (4 * t)) := by
    rw [← exp_add]; congr 1; ring
  calc (2 : ℝ)⁻¹ * t⁻¹ * t ^ (β / 2 - 1) * exp (-t) *
        ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) * t ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          exp (-‖x‖ ^ 2 / (4 * t)))
      = (2 : ℝ)⁻¹ * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        ((t⁻¹ * t ^ (β / 2 - 1) * t ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
          (exp (-t) * exp (-‖x‖ ^ 2 / (4 * t))))) := by ring
    _ = (2 : ℝ)⁻¹ * ((4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (t ^ (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) * exp (-t - ‖x‖ ^ 2 / (4 * t)))) := by
        rw [hpow, hexp]

/-- Large-distance Harnack comparability for `besselKernel β`. -/
theorem exists_besselKernel_harnack {β : ℝ} (hβ : 0 < β) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ u v : E, 1 ≤ ‖u‖ → 1 ≤ ‖v‖ → ‖u - v‖ ≤ L →
      besselKernel β u ≤ C * besselKernel β v := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_subordInt_harnack (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) hL
  refine ⟨C, hC0, fun u v hu hv huv ↦ ?_⟩
  have hdiff : |‖u‖ - ‖v‖| ≤ L := (abs_norm_sub_norm_le u v).trans huv
  rw [besselKernel_eq_subordInt β u, besselKernel_eq_subordInt β v]
  have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
  have hc0 : 0 ≤ (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    positivity
  calc (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖u‖
      ≤ (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (C * subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖v‖) :=
        mul_le_mul_of_nonneg_left (hC ‖u‖ ‖v‖ hu hv hdiff) hc0
    _ = C * ((Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖v‖) := by ring

/-- Large-distance Harnack comparability for `besselGradCoeff β`. -/
theorem exists_besselGradCoeff_harnack {β : ℝ} (hβ : 0 < β) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C ≥ 0, ∀ u v : E, 1 ≤ ‖u‖ → 1 ≤ ‖v‖ → ‖u - v‖ ≤ L →
      besselGradCoeff β u ≤ C * besselGradCoeff β v := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_subordInt_harnack (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) hL
  refine ⟨C, hC0, fun u v hu hv huv ↦ ?_⟩
  have hdiff : |‖u‖ - ‖v‖| ≤ L := (abs_norm_sub_norm_le u v).trans huv
  rw [besselGradCoeff_eq_subordInt β u, besselGradCoeff_eq_subordInt β v]
  have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
  have hc0 : 0 ≤ (2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    positivity
  calc (2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) ‖u‖
      ≤ (2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (C * subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) ‖v‖) :=
        mul_le_mul_of_nonneg_left (hC ‖u‖ ‖v‖ hu hv hdiff) hc0
    _ = C * ((2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1 - 1) ‖v‖) := by ring

/-- For `‖u‖ ≥ 1`, `‖fderiv ℝ (besselKernel β) u‖ ≤ C * besselKernel β u`. -/
theorem exists_norm_fderiv_besselKernel_le_mul {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ u : E, 1 ≤ ‖u‖ → ‖fderiv ℝ (besselKernel β) u‖ ≤ C * besselKernel β u := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_subordInt_shift_le (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1)
  refine ⟨C / 2, by positivity, fun u hu ↦ ?_⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
  rw [norm_fderiv_besselKernel hβ hu0, besselGradCoeff_eq_subordInt β u,
    besselKernel_eq_subordInt β u]
  have h1 := hC ‖u‖ hu
  have hc0 : 0 ≤ (2 * Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    positivity
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hc0) (norm_nonneg u)
  have hru : ‖u‖⁻¹ * ‖u‖ = 1 := inv_mul_cancel₀ (by linarith)
  refine h2.trans_eq ?_
  rw [mul_inv]
  calc (2 : ℝ)⁻¹ * (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        (C * ‖u‖⁻¹ * subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖u‖) * ‖u‖
      = (C / 2) * ((Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖u‖) * (‖u‖⁻¹ * ‖u‖) := by ring
    _ = (C / 2) * ((Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        subordInt (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1) ‖u‖) := by rw [hru, mul_one]

/-- For `‖u‖ ≥ 1`, `besselKernel β u ≤ C * ‖fderiv ℝ (besselKernel β) u‖`. -/
theorem exists_besselKernel_le_mul_norm_fderiv {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ u : E, 1 ≤ ‖u‖ → besselKernel β u ≤ C * ‖fderiv ℝ (besselKernel β) u‖ := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_subordInt_le_shift (β / 2 - (Module.finrank ℝ E : ℝ) / 2 - 1)
  refine ⟨2 * C, by positivity, fun u hu ↦ ?_⟩
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hγ : 0 < Real.Gamma (β / 2) := Real.Gamma_pos_of_pos (half_pos hβ)
  rw [norm_fderiv_besselKernel hβ hu0, besselGradCoeff_eq_subordInt β u,
    besselKernel_eq_subordInt β u]
  have h1 := hC ‖u‖ hu
  have hc0 : 0 ≤ (Real.Gamma (β / 2))⁻¹ * (4 * π) ^ (-(Module.finrank ℝ E : ℝ) / 2) := by
    positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hc0
  refine h2.trans_eq ?_
  rw [mul_inv]; ring

end SubordHarnack

end KrylovBessel

end ProbabilityTheory
