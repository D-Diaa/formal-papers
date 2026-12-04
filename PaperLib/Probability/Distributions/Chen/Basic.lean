/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import TauCeti.Probability.Distributions.Gompertz.Basic

import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gompertz.Cdf
import TauCeti.Probability.Distributions.Gompertz.PDF

/-!
# The Chen Lifetime Distribution

This module defines and develops the two-parameter Chen lifetime distribution on `ℝ` with rate
parameter `η > 0` and shape parameter `lam > 0`, having density
`chenPDFReal η lam x = η * lam * x ^ (lam - 1) * exp (x ^ lam + η * (1 - exp (x ^ lam)))` on
`(0, ∞)` and closed-form cumulative distribution function `1 - exp (η * (1 - exp (x ^ lam)))` for
`x > 0`.

Following the totalized distribution convention, nonpositive parameters (`η ≤ 0` or `lam ≤ 0`)
yield the zero density and zero measure, making `chenMeasure` jointly Borel measurable in `(η, lam)`
while characterizing probability measures precisely on the positive quadrant `(0, ∞) × (0, ∞)`.
Via the power-root transformation `y ↦ y ^ lam⁻¹` of a unit-rate Gompertz law
`TauCeti.Probability.gompertzMeasure η 1` (equivalently `(log (1 + E / η)) ^ lam⁻¹` for
`E ∼ Exp(1)`), we derive the `withDensity` presentation, atomlessness, Bochner integrability
transfer, exact normalization, continuous CDF, and positive-half-line CDF differentiability.

## Main declarations

* `ProbabilityTheory.chenPDFReal`, `ProbabilityTheory.chenPDF`,
  `ProbabilityTheory.chenMeasure`: real density, `ℝ≥0∞`-valued density, and probability/zero law,
  with `chenPDFReal_def`, `chenPDF_eq_ofReal`, `chenMeasure_def`, `chenPDFReal_of_pos`,
  `chenPDFReal_of_nonpos`, `chenPDFReal_of_shape_nonpos`, `chenPDFReal_of_rate_nonpos`,
  `chenPDFReal_nonneg`, `chenPDFReal_pos`, `chenPDFReal_pos_iff`, `chenPDF_of_nonpos`,
  `chenPDF_of_shape_nonpos`, `chenPDF_of_rate_nonpos`, `toReal_chenPDF`, `support_chenPDF`,
  `chenMeasure_of_pos`, `chenMeasure_of_not_pos`, `measurable_chenPDFReal`, `measurable_chenPDF`,
  and `measurable_chenMeasure`.
* `ProbabilityTheory.isProbabilityMeasure_chenMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_chenMeasure_iff`,
  `ProbabilityTheory.instIsFiniteMeasureChenMeasure`, `ProbabilityTheory.ae_pos_chenMeasure`,
  `ProbabilityTheory.chenMeasure_Iic_zero`, `ProbabilityTheory.nullSingletonClass_chenMeasure`:
  probability characterization, finiteness, positive support concentration, and atomlessness.
* `ProbabilityTheory.chenMeasure_eq_map_gompertzMeasure`,
  `ProbabilityTheory.chenMeasure_one_eq_gompertzMeasure`,
  `ProbabilityTheory.chenMeasure_eq_withDensity`: exact Gompertz pushforward identity and
  change-of-variables `withDensity` representation.
* `ProbabilityTheory.integrable_chenMeasure_iff`, `ProbabilityTheory.integral_chenMeasure_eq`,
  `ProbabilityTheory.integrable_chenPDFReal`, `ProbabilityTheory.integral_chenPDFReal`,
  `ProbabilityTheory.lintegral_chenPDF_eq_one`: transfer API and normalization integrals.
* `ProbabilityTheory.cdf_chenMeasure_eq`, `ProbabilityTheory.one_sub_cdf_chenMeasure`,
  `ProbabilityTheory.cdf_chenMeasure_lt_one`, `ProbabilityTheory.continuous_cdf_chenMeasure`,
  `ProbabilityTheory.hasDerivAt_cdf_chenMeasure_of_pos`: closed-form CDF, survival function,
  strict sub-unity, global continuity, and derivative on `(0, ∞)`.
* `ProbabilityTheory.exists_isProbabilityMeasure_chenMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_chenMeasure_zero`: non-vacuity and parameter
  sharpness witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {η lam x : ℝ}

/-! ### Densities, measure definition, and elementary API -/

/-- The real-valued Chen probability density with rate parameter `η` and shape parameter `lam`.

It vanishes unless `η`, `lam`, and the sample point `x` are all strictly positive. -/
def chenPDFReal (η lam x : ℝ) : ℝ :=
  if 0 < η ∧ 0 < lam ∧ 0 < x then
    η * lam * x ^ (lam - 1) * Real.exp (x ^ lam + η * (1 - Real.exp (x ^ lam)))
  else 0

/-- The extended nonnegative Chen density, valued in `ℝ≥0∞`. -/
def chenPDF (η lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (chenPDFReal η lam x)

/-- The two-parameter Chen lifetime distribution on `ℝ` with rate `η` and shape `lam`,
constructed as the pushforward of a rate-one exponential law under
`e ↦ (Real.log (1 + e / η)) ^ lam⁻¹` for positive parameters, and `0` otherwise. -/
def chenMeasure (η lam : ℝ) : Measure ℝ :=
  if 0 < η ∧ 0 < lam then
    (expMeasure 1).map (fun e : ℝ ↦ (Real.log (1 + e / η)) ^ lam⁻¹)
  else 0

/-- Definitional unfolding of `chenPDFReal`. -/
theorem chenPDFReal_def (η lam x : ℝ) :
    chenPDFReal η lam x =
      if 0 < η ∧ 0 < lam ∧ 0 < x then
        η * lam * x ^ (lam - 1) * Real.exp (x ^ lam + η * (1 - Real.exp (x ^ lam)))
      else 0 := by rfl

/-- The `ℝ≥0∞`-valued Chen density is `ENNReal.ofReal` of `chenPDFReal`. -/
theorem chenPDF_eq_ofReal (η lam x : ℝ) :
    chenPDF η lam x = ENNReal.ofReal (chenPDFReal η lam x) := by rfl

/-- Definitional unfolding of `chenMeasure`. -/
theorem chenMeasure_def (η lam : ℝ) :
    chenMeasure η lam =
      if 0 < η ∧ 0 < lam then
        (expMeasure 1).map (fun e : ℝ ↦ (Real.log (1 + e / η)) ^ lam⁻¹)
      else 0 := by rfl

/-- On `(0, ∞)` at positive parameters, `chenPDFReal` takes its explicit formula. -/
@[simp, grind =]
theorem chenPDFReal_of_pos (hη : 0 < η) (hlam : 0 < lam) (hx : 0 < x) :
    chenPDFReal η lam x =
      η * lam * x ^ (lam - 1) * Real.exp (x ^ lam + η * (1 - Real.exp (x ^ lam))) := by
  rw [chenPDFReal_def, ite_eq_left ⟨hη, hlam, hx⟩]

/-- The real Chen density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem chenPDFReal_of_nonpos (hx : x ≤ 0) (η lam : ℝ) : chenPDFReal η lam x = 0 := by
  rw [chenPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2]

/-- The real Chen density vanishes when the shape parameter `lam` is nonpositive. -/
@[simp, grind =]
theorem chenPDFReal_of_shape_nonpos (hlam : lam ≤ 0) (η x : ℝ) : chenPDFReal η lam x = 0 := by
  rw [chenPDFReal_def, ite_eq_right fun h ↦ hlam.not_gt h.2.1]

/-- The real Chen density vanishes when the rate parameter `η` is nonpositive. -/
@[simp, grind =]
theorem chenPDFReal_of_rate_nonpos (hη : η ≤ 0) (lam x : ℝ) : chenPDFReal η lam x = 0 := by
  rw [chenPDFReal_def, ite_eq_right fun h ↦ hη.not_gt h.1]

/-- The real-valued Chen density is everywhere nonnegative. -/
theorem chenPDFReal_nonneg (η lam x : ℝ) : 0 ≤ chenPDFReal η lam x := by
  rw [chenPDFReal_def]
  split_ifs with h
  · have hx : 0 < x := h.2.2
    have hη : 0 < η := h.1
    have hlam : 0 < lam := h.2.1
    positivity
  · exact le_rfl

/-- At positive parameters and a positive point, `chenPDFReal` is strictly positive. -/
theorem chenPDFReal_pos (hη : 0 < η) (hlam : 0 < lam) (hx : 0 < x) :
    0 < chenPDFReal η lam x := by
  rw [chenPDFReal_of_pos hη hlam hx]
  positivity

/-- At positive parameters, `chenPDFReal η lam x` is strictly positive iff `0 < x`. -/
theorem chenPDFReal_pos_iff (hη : 0 < η) (hlam : 0 < lam) :
    0 < chenPDFReal η lam x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [chenPDFReal_of_nonpos hx η lam]
  · exact chenPDFReal_pos hη hlam

/-- The `ℝ≥0∞`-valued Chen density vanishes on the nonpositive half-line. -/
@[simp, grind =]
theorem chenPDF_of_nonpos (hx : x ≤ 0) (η lam : ℝ) : chenPDF η lam x = 0 := by
  rw [chenPDF_eq_ofReal, chenPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Chen density vanishes when the shape parameter is nonpositive. -/
@[simp, grind =]
theorem chenPDF_of_shape_nonpos (hlam : lam ≤ 0) (η x : ℝ) : chenPDF η lam x = 0 := by
  rw [chenPDF_eq_ofReal, chenPDFReal_of_shape_nonpos hlam, ENNReal.ofReal_zero]

/-- The `ℝ≥0∞`-valued Chen density vanishes when the rate parameter is nonpositive. -/
@[simp, grind =]
theorem chenPDF_of_rate_nonpos (hη : η ≤ 0) (lam x : ℝ) : chenPDF η lam x = 0 := by
  rw [chenPDF_eq_ofReal, chenPDFReal_of_rate_nonpos hη, ENNReal.ofReal_zero]

/-- Converting `chenPDF` to `ℝ` recovers `chenPDFReal`. -/
@[simp, grind =]
theorem toReal_chenPDF (η lam x : ℝ) : (chenPDF η lam x).toReal = chenPDFReal η lam x :=
  ENNReal.toReal_ofReal (chenPDFReal_nonneg η lam x)

/-- At positive parameters, `chenPDF` is supported on the open positive half-line `(0, ∞)`. -/
@[simp]
theorem support_chenPDF (hη : 0 < η) (hlam : 0 < lam) :
    Function.support (chenPDF η lam) = Ioi 0 := by
  ext x
  rw [Function.mem_support, chenPDF_eq_ofReal, ne_eq, ENNReal.ofReal_eq_zero, not_le, mem_Ioi]
  exact ⟨fun h ↦ lt_of_not_ge fun hx ↦ h.ne' (chenPDFReal_of_nonpos hx η lam),
    chenPDFReal_pos hη hlam⟩

/-- At positive parameters, `chenMeasure` equals its defining exponential pushforward. -/
theorem chenMeasure_of_pos (hη : 0 < η) (hlam : 0 < lam) :
    chenMeasure η lam =
      (expMeasure 1).map (fun e : ℝ ↦ (Real.log (1 + e / η)) ^ lam⁻¹) := by
  rw [chenMeasure_def, ite_eq_left ⟨hη, hlam⟩]

/-- At nonpositive rate or shape, `chenMeasure` equals the zero measure. -/
@[simp]
theorem chenMeasure_of_not_pos (h : ¬ (0 < η ∧ 0 < lam)) : chenMeasure η lam = 0 := by
  rw [chenMeasure_def, ite_eq_right h]

/-- The real Chen density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_chenPDFReal (η lam : ℝ) : Measurable (chenPDFReal η lam) := by
  have heq : chenPDFReal η lam = fun x ↦
      if 0 < η ∧ 0 < lam ∧ 0 < x then
        η * lam * x ^ (lam - 1) * Real.exp (x ^ lam + η * (1 - Real.exp (x ^ lam)))
      else 0 := funext (chenPDFReal_def η lam)
  rw [heq]
  exact Measurable.ite (by measurability) (by fun_prop) measurable_const

/-- The `ℝ≥0∞`-valued Chen density is Borel measurable in the sample point. -/
@[fun_prop]
theorem measurable_chenPDF (η lam : ℝ) : Measurable (chenPDF η lam) :=
  (measurable_chenPDFReal η lam).ennreal_ofReal

/-- The totalized Chen family is jointly Borel measurable in `(η, lam)`. -/
@[fun_prop]
theorem measurable_chenMeasure : Measurable fun p : ℝ × ℝ ↦ chenMeasure p.1 p.2 := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  have heq : (fun p : ℝ × ℝ ↦ chenMeasure p.1 p.2) = fun p ↦
      if 0 < p.1 ∧ 0 < p.2 then
        (expMeasure 1).map (fun e : ℝ ↦ (Real.log (1 + e / p.1)) ^ p.2⁻¹)
      else 0 := by
    funext p
    exact chenMeasure_def p.1 p.2
  rw [heq]
  apply Measurable.ite
    ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd))
  · exact TauCeti.MeasureTheory.measurable_map_of_measurable_uncurry
      (ν := expMeasure 1) (by fun_prop)
  · exact measurable_const

/-! ### Probability measure, support concentration, and Gompertz bridge -/

/-- For positive parameters `0 < η` and `0 < lam`, `chenMeasure η lam` is a probability measure. -/
theorem isProbabilityMeasure_chenMeasure (hη : 0 < η) (hlam : 0 < lam) :
    IsProbabilityMeasure (chenMeasure η lam) := by
  let _ := isProbabilityMeasure_expMeasure one_pos
  rw [chenMeasure_of_pos hη hlam]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `chenMeasure η lam` is a probability measure if and only if `0 < η ∧ 0 < lam`. -/
@[simp]
theorem isProbabilityMeasure_chenMeasure_iff :
    IsProbabilityMeasure (chenMeasure η lam) ↔ 0 < η ∧ 0 < lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_chenMeasure h.1 h.2⟩
  by_contra hnot
  rw [chenMeasure_of_not_pos hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- Every `chenMeasure η lam` is finite, including the zero measure at nonpositive parameters. -/
instance instIsFiniteMeasureChenMeasure (η lam : ℝ) : IsFiniteMeasure (chenMeasure η lam) := by
  by_cases h : 0 < η ∧ 0 < lam
  · let _ := isProbabilityMeasure_chenMeasure h.1 h.2
    infer_instance
  · rw [chenMeasure_of_not_pos h]
    infer_instance

private lemma chenTransform_pos (hη : 0 < η) {e : ℝ} (he : 0 < e) (lam : ℝ) :
    0 < (Real.log (1 + e / η)) ^ lam⁻¹ :=
  Real.rpow_pos_of_pos (Real.log_pos (by linarith [div_pos he hη])) _

/-- Samples from `chenMeasure η lam` are almost surely strictly positive at all parameters. -/
theorem ae_pos_chenMeasure (η lam : ℝ) : ∀ᵐ x ∂chenMeasure η lam, 0 < x := by
  by_cases h : 0 < η ∧ 0 < lam
  · rw [chenMeasure_of_pos h.1 h.2]
    apply (ae_map_iff (by fun_prop) measurableSet_Ioi).2
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
    exact chenTransform_pos h.1 he lam
  · simp [chenMeasure_of_not_pos h]

/-- Every `chenMeasure η lam` assigns zero mass to `(-∞, 0]`. -/
@[simp, grind =]
theorem chenMeasure_Iic_zero (η lam : ℝ) : chenMeasure η lam (Iic 0) = 0 :=
  measure_mono_null (fun _ hy ↦ not_lt.mpr (mem_Iic.mp hy))
    (ae_iff.mp (ae_pos_chenMeasure η lam))

/-- **Exact relation to Gompertz.** Pushing forward the unit-rate Gompertz law
`TauCeti.Probability.gompertzMeasure η 1` along `y ↦ y ^ lam⁻¹` yields `chenMeasure η lam`. -/
theorem chenMeasure_eq_map_gompertzMeasure (hη : 0 < η) (hlam : 0 < lam) :
    (TauCeti.Probability.gompertzMeasure η 1).map (fun y : ℝ ↦ y ^ lam⁻¹) =
      chenMeasure η lam := by
  rw [chenMeasure_of_pos hη hlam, TauCeti.Probability.gompertzMeasure_of_pos hη one_pos,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext e
  simp only [Function.comp_apply, div_one]

/-- At unit shape `lam = 1`, `chenMeasure η 1` coincides with `gompertzMeasure η 1` for all `η`. -/
theorem chenMeasure_one_eq_gompertzMeasure (η : ℝ) :
    chenMeasure η 1 = TauCeti.Probability.gompertzMeasure η 1 := by
  by_cases hη : 0 < η
  · rw [chenMeasure_of_pos hη one_pos, TauCeti.Probability.gompertzMeasure_of_pos hη one_pos]
    congr 1
    funext e
    simp
  · have hnot : ¬ (0 < η ∧ (0 : ℝ) < 1) := fun h ↦ hη h.1
    rw [chenMeasure_of_not_pos hnot, TauCeti.Probability.gompertzMeasure_of_not_pos hnot]

private lemma rpow_inv_image_Ioi (hlam : 0 < lam) :
    (fun y : ℝ ↦ y ^ lam⁻¹) '' Ioi 0 = Ioi 0 := by
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Real.rpow_pos_of_pos hy _, fun hx ↦ ?_⟩
  refine ⟨x ^ lam, Real.rpow_pos_of_pos hx lam, ?_⟩
  dsimp only
  rw [← Real.rpow_mul (mem_Ioi.mp hx).le, mul_inv_cancel₀ hlam.ne', Real.rpow_one]

private lemma injOn_rpow_inv_Ioi (hlam : 0 < lam) :
    InjOn (fun y : ℝ ↦ y ^ lam⁻¹) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hEq
  have hy₁' : 0 ≤ y₁ := (mem_Ioi.mp hy₁).le
  have hy₂' : 0 ≤ y₂ := (mem_Ioi.mp hy₂).le
  have hpow := congrArg (fun z : ℝ ↦ z ^ lam) hEq
  dsimp only at hpow
  rwa [← Real.rpow_mul hy₁', ← Real.rpow_mul hy₂', inv_mul_cancel₀ hlam.ne',
    Real.rpow_one, Real.rpow_one] at hpow

private lemma chenPDF_mul_abs_deriv (hη : 0 < η) (hlam : 0 < lam) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal |lam⁻¹ * y ^ (lam⁻¹ - 1)| * chenPDF η lam (y ^ lam⁻¹) =
      TauCeti.Probability.gompertzPDF η 1 y := by
  have hyl : 0 < y ^ lam⁻¹ := Real.rpow_pos_of_pos hy _
  have hd : 0 < lam⁻¹ * y ^ (lam⁻¹ - 1) := by positivity
  have hpow_lam : (y ^ lam⁻¹) ^ lam = y := by
    rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ hlam.ne', Real.rpow_one]
  have hpow_prod : y ^ (lam⁻¹ - 1) * (y ^ lam⁻¹) ^ (lam - 1) = 1 := by
    rw [← Real.rpow_mul hy.le, ← Real.rpow_add hy]
    have hexp : lam⁻¹ - 1 + lam⁻¹ * (lam - 1) = 0 := by field_simp [hlam.ne']; ring
    rw [hexp, Real.rpow_zero]
  rw [chenPDF_eq_ofReal, chenPDFReal_of_pos hη hlam hyl, abs_of_pos hd,
    ← ENNReal.ofReal_mul hd.le, TauCeti.Probability.gompertzPDF_eq_ofReal,
    TauCeti.Probability.gompertzPDFReal_of_pos hη one_pos hy]
  congr 1
  calc
    lam⁻¹ * y ^ (lam⁻¹ - 1) *
        (η * lam * (y ^ lam⁻¹) ^ (lam - 1) *
          Real.exp ((y ^ lam⁻¹) ^ lam + η * (1 - Real.exp ((y ^ lam⁻¹) ^ lam))))
        = η * (lam⁻¹ * lam) * (y ^ (lam⁻¹ - 1) * (y ^ lam⁻¹) ^ (lam - 1)) *
            Real.exp (y + η * (1 - Real.exp y)) := by
          rw [hpow_lam]; ring
    _ = η * 1 * Real.exp (1 * y) * Real.exp (-η * (Real.exp (1 * y) - 1)) := by
          rw [inv_mul_cancel₀ hlam.ne', hpow_prod, mul_one, mul_one]
          conv_rhs => rw [mul_assoc, ← Real.exp_add]
          simp only [one_mul]
          congr 2; ring

/-- **Lebesgue density presentation.** For all parameters `η, lam : ℝ`, `chenMeasure η lam` equals
Lebesgue measure weighted by `chenPDF η lam`. -/
theorem chenMeasure_eq_withDensity (η lam : ℝ) :
    chenMeasure η lam = volume.withDensity (chenPDF η lam) := by
  by_cases h : 0 < η ∧ 0 < lam
  · obtain ⟨hη, hlam⟩ := h
    have hmap := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
      (s := Ioi (0 : ℝ)) (φ := fun y : ℝ ↦ y ^ lam⁻¹)
      (φ' := fun y ↦ lam⁻¹ * y ^ (lam⁻¹ - 1)) (f := chenPDF η lam)
      measurableSet_Ioi
      (fun y hy ↦ (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).hasDerivWithinAt)
      (injOn_rpow_inv_Ioi hlam)
    have hw : (fun y : ℝ ↦ ENNReal.ofReal |lam⁻¹ * y ^ (lam⁻¹ - 1)| *
        chenPDF η lam (y ^ lam⁻¹)) =ᵐ[volume.restrict (Ioi 0)]
        TauCeti.Probability.gompertzPDF η 1 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact chenPDF_mul_abs_deriv hη hlam hy
    have hgomp : (volume.restrict (Ioi 0)).withDensity (TauCeti.Probability.gompertzPDF η 1) =
        TauCeti.Probability.gompertzMeasure η 1 := by
      rw [TauCeti.Probability.gompertzMeasure_eq_withDensity,
        ← withDensity_indicator measurableSet_Ioi]
      congr 1
      exact indicator_eq_self.mpr (TauCeti.Probability.support_gompertzPDF hη one_pos).le
    rw [withDensity_congr_ae hw, hgomp, chenMeasure_eq_map_gompertzMeasure hη hlam,
      rpow_inv_image_Ioi hlam] at hmap
    rw [hmap, ← withDensity_indicator measurableSet_Ioi]
    congr 1
    exact indicator_eq_self.mpr (support_chenPDF hη hlam).le
  · have hpdf : chenPDF η lam = 0 := by
      funext x
      rw [chenPDF_eq_ofReal, chenPDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1⟩,
        ENNReal.ofReal_zero]
      rfl
    rw [chenMeasure_of_not_pos h, hpdf, withDensity_zero]

/-- Every `chenMeasure η lam` is atomless (assigns zero mass to every singleton). -/
instance nullSingletonClass_chenMeasure (η lam : ℝ) : NullSingletonClass (chenMeasure η lam) := by
  rw [chenMeasure_eq_withDensity]
  infer_instance

/-! ### Integrability, integral transfer, and closed-form CDF -/

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function `g` is integrable with respect to `chenMeasure η lam`
if and only if `x ↦ chenPDFReal η lam x • g x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_chenMeasure_iff (η lam : ℝ) {g : ℝ → E} :
    Integrable g (chenMeasure η lam) ↔ Integrable (fun x ↦ chenPDFReal η lam x • g x) := by
  rw [chenMeasure_eq_withDensity, funext (chenPDF_eq_ofReal η lam)]
  exact TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_chenPDFReal η lam).aemeasurable (ae_of_all _ (chenPDFReal_nonneg η lam))

/-- **Integral transfer.** Bochner integration against `chenMeasure η lam` reduces to Lebesgue
integration against `chenPDFReal η lam`. -/
theorem integral_chenMeasure_eq (η lam : ℝ) (g : ℝ → E) :
    ∫ x, g x ∂chenMeasure η lam = ∫ x, chenPDFReal η lam x • g x := by
  rw [chenMeasure_eq_withDensity, funext (chenPDF_eq_ofReal η lam)]
  exact TauCeti.Probability.integral_withDensity_ofReal
    (measurable_chenPDFReal η lam).aemeasurable (ae_of_all _ (chenPDFReal_nonneg η lam)) g

end Transfer

/-- The real-valued Chen density `chenPDFReal η lam` is Lebesgue integrable for all `η, lam`. -/
theorem integrable_chenPDFReal (η lam : ℝ) : Integrable (chenPDFReal η lam) :=
  TauCeti.Probability.integrable_of_eq_withDensity (ν := chenMeasure η lam)
    (by rw [chenMeasure_eq_withDensity, funext (chenPDF_eq_ofReal η lam)])
    (measurable_chenPDFReal η lam).aemeasurable (ae_of_all _ (chenPDFReal_nonneg η lam))

/-- For positive `η` and `lam`, the real Chen density integrates to `1` over `ℝ`. -/
theorem integral_chenPDFReal (hη : 0 < η) (hlam : 0 < lam) :
    ∫ x, chenPDFReal η lam x = 1 := by
  let _ := isProbabilityMeasure_chenMeasure hη hlam
  have h := integral_chenMeasure_eq η lam (fun _ ↦ (1 : ℝ))
  simp only [smul_eq_mul, mul_one, integral_const, probReal_univ] at h
  exact h.symm

/-- For positive `η` and `lam`, the `ℝ≥0∞`-valued Chen density has Lebesgue integral `1`. -/
theorem lintegral_chenPDF_eq_one (hη : 0 < η) (hlam : 0 < lam) :
    ∫⁻ x, chenPDF η lam x = 1 := by
  let _ := isProbabilityMeasure_chenMeasure hη hlam
  rw [← Measure.restrict_univ (μ := volume), ← withDensity_apply _ MeasurableSet.univ,
    ← chenMeasure_eq_withDensity, measure_univ]

/-- **Closed-form Chen CDF.** For `0 < η` and `0 < lam`, `cdf (chenMeasure η lam) x` vanishes for
`x ≤ 0` and equals `1 - Real.exp (η * (1 - Real.exp (x ^ lam)))` for `x > 0`. -/
theorem cdf_chenMeasure_eq (hη : 0 < η) (hlam : 0 < lam) (x : ℝ) :
    cdf (chenMeasure η lam) x =
      if x ≤ 0 then 0 else 1 - Real.exp (η * (1 - Real.exp (x ^ lam))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη one_pos
  let _ := isProbabilityMeasure_chenMeasure hη hlam
  by_cases hx : x ≤ 0
  · rw [ite_eq_left hx, cdf_eq_real, measureReal_def,
      measure_mono_null (Iic_subset_Iic.mpr hx) (chenMeasure_Iic_zero η lam), ENNReal.toReal_zero]
  · have hx' : 0 < x := lt_of_not_ge hx
    have heq : (fun y : ℝ ↦ y ^ lam⁻¹) ⁻¹' Iic x =ᵐ[TauCeti.Probability.gompertzMeasure η 1]
        Iic (x ^ lam) := by
      filter_upwards [TauCeti.Probability.ae_pos_gompertzMeasure η 1] with y hy
      simp only [mem_preimage, mem_Iic]
      rw [← Real.rpow_le_rpow_iff (Real.rpow_nonneg hy.le _) hx'.le hlam,
        ← Real.rpow_mul hy.le, inv_mul_cancel₀ hlam.ne', Real.rpow_one]
    rw [ite_eq_right hx, cdf_eq_real, ← chenMeasure_eq_map_gompertzMeasure hη hlam,
      map_measureReal_apply (by fun_prop) measurableSet_Iic, measureReal_congr heq,
      ← cdf_eq_real, TauCeti.Probability.cdf_gompertzMeasure_eq hη one_pos,
      ite_eq_right (Real.rpow_pos_of_pos hx' lam).not_ge]
    simp only [one_mul]
    congr 2
    ring

/-- **Chen survival function.** On `[0, ∞)` at positive parameters,
`1 - cdf (chenMeasure η lam) x = Real.exp (η * (1 - Real.exp (x ^ lam)))`. -/
theorem one_sub_cdf_chenMeasure (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    1 - cdf (chenMeasure η lam) x = Real.exp (η * (1 - Real.exp (x ^ lam))) := by
  rw [cdf_chenMeasure_eq hη hlam]
  split_ifs with h
  · have hx0 : x = 0 := le_antisymm h hx
    simp [hx0, hlam.ne']
  · ring

/-- For positive `η` and `lam`, the Chen CDF is strictly less than `1` everywhere on `ℝ`. -/
theorem cdf_chenMeasure_lt_one (hη : 0 < η) (hlam : 0 < lam) (x : ℝ) :
    cdf (chenMeasure η lam) x < 1 := by
  rw [cdf_chenMeasure_eq hη hlam]
  split_ifs <;> linarith [Real.exp_pos (η * (1 - Real.exp (x ^ lam)))]

/-- For positive `η` and `lam`, `cdf (chenMeasure η lam)` is continuous everywhere on `ℝ`. -/
theorem continuous_cdf_chenMeasure (hη : 0 < η) (hlam : 0 < lam) :
    Continuous (cdf (chenMeasure η lam)) := by
  let _ := isProbabilityMeasure_chenMeasure hη hlam
  exact Measure.continuous_cdf_of_noAtoms (chenMeasure η lam)

/-- On `(0, ∞)` at positive parameters, `cdf (chenMeasure η lam)` is differentiable with
derivative equal to `chenPDFReal η lam x`. -/
theorem hasDerivAt_cdf_chenMeasure_of_pos (hη : 0 < η) (hlam : 0 < lam) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (cdf (chenMeasure η lam)) (chenPDFReal η lam x) x := by
  have hraw : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (η * (1 - Real.exp (t ^ lam))))
      (chenPDFReal η lam x) x := by
    have hp := (hasDerivAt_id x).rpow_const (p := lam) (Or.inl hx.ne')
    have hd := ((hp.exp.const_sub 1).const_mul η).exp.const_sub 1
    refine hd.congr_deriv ?_
    rw [chenPDFReal_of_pos hη hlam hx, Real.exp_add]
    simp only [id_eq]
    ring
  refine hraw.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx] with t ht
  rw [cdf_chenMeasure_eq hη hlam, ite_eq_right (not_le.mpr ht)]

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: there exist parameters `η, lam` (for instance `η = 1, lam = 1`) for which
`chenMeasure η lam` is a genuine probability measure. -/
theorem exists_isProbabilityMeasure_chenMeasure :
    ∃ η lam : ℝ, IsProbabilityMeasure (chenMeasure η lam) :=
  ⟨1, 1, isProbabilityMeasure_chenMeasure one_pos one_pos⟩

/-- Sharpness witness: neither `η = 0` nor `lam = 0` yields a probability measure. -/
theorem not_isProbabilityMeasure_chenMeasure_zero :
    ¬ IsProbabilityMeasure (chenMeasure 0 1) ∧ ¬ IsProbabilityMeasure (chenMeasure 1 0) := by
  simp

end ProbabilityTheory
