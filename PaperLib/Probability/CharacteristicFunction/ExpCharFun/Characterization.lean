module

public import PaperLib.Probability.CharacteristicFunction.ExpCharFun.Basic

import PaperLib.Analysis.Complex.HalfPlaneRigidity
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.ComplexMGF

/-!
# Henze–Meintanis Characterization of the Exponential Distribution

This module proves the Henze–Meintanis characteristic-function characterization of the exponential
distribution for probability measures concentrated on `[0, ∞)`, its scale-parametrized and
random-variable formulations, its symmetric-difference extension for independent random variables
`V - U` with `V` symmetric around zero, and a convolution sharpness counterexample showing that
the nonnegativity support hypothesis cannot be dropped.

## Main declarations

* `PaperLib.ProbabilityTheory.eq_expMeasure_one_of_charFun_im_eq_mul_re`: sufficiency of
  `(charFun μ t).im = t * (charFun μ t).re` for `μ = expMeasure 1` under a.s. nonnegativity.
* `PaperLib.ProbabilityTheory.eq_expMeasure_one_iff_charFun_im_eq_mul_re`,
  `PaperLib.ProbabilityTheory.eq_expMeasure_one_iff_charFun_im_eq_mul_re_of_measure_Iio_zero`:
  unit exponential characterization in both a.s.-nonnegative and `μ (Set.Iio 0) = 0` forms.
* `PaperLib.ProbabilityTheory.eq_expMeasure_inv_iff_charFun_im_eq`,
  `PaperLib.ProbabilityTheory.eq_expMeasure_inv_iff_charFun_im_eq_of_measure_Iio_zero`: scale-`θ`
  exponential characterizations (`expMeasure θ⁻¹`, `0 < θ`).
* `PaperLib.ProbabilityTheory.hasLaw_expMeasure_inv_iff_charFun_im_eq`,
  `PaperLib.ProbabilityTheory.hasLaw_expMeasure_one_iff_charFun_im_eq`: random-variable
  formulations.
* `PaperLib.ProbabilityTheory.hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero`,
  `PaperLib.ProbabilityTheory.hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero_of_ne_zero`,
  `PaperLib.ProbabilityTheory.hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero_of_charFun_ne_zero`:
  symmetric-difference characterizations for `V - U` with `V ⟂ᵢ[P] U` and symmetric `V`.
* `PaperLib.ProbabilityTheory.exists_measure_charFun_im_eq_mul_re_ne_expMeasure_one`: sharpness
  counterexample (`Exp(1) ∗ N(0, 1)`) showing that the nonnegativity support hypothesis cannot
  be dropped.

## References

* Norbert Henze and Simos G. Meintanis, *Recent and classical tests for exponentiality: a partial
  review with comparisons*, Metrika 61 (2005), 29–45. DOI: `10.1007/s001840400322`.
* Ludwig Baringhaus and Norbert Henze, *A class of consistent tests for exponentiality based on
  the empirical Laplace transform*, Annals of the Institute of Statistical Mathematics 43 (1991),
  551–564. DOI: `10.1007/bf00053372`.
* Patrick Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999.
  DOI: `10.1002/9780470316962`.
* Olav Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling 99, Springer, Cham, 2021. DOI: `10.1007/978-3-030-61871-1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PaperLib.ProbabilityTheory

open PaperLib.MeasureTheory

/-! ### 1. Henze–Meintanis unit and scaled exponential characterization -/

private lemma integrable_exp_mul_id_of_nonpos {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : s ≤ 0) :
    Integrable (fun x : ℝ ↦ Real.exp (s * x)) μ := by
  refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1 ?_
  filter_upwards [hpos] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg hs hx

private lemma mgf_id_le_one_of_nonpos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) {s : ℝ} (hs : s ≤ 0) :
    mgf id μ s ≤ 1 := by
  have hint := integrable_exp_mul_id_of_nonpos hpos hs
  calc
    mgf id μ s = ∫ x, Real.exp (s * x) ∂μ := by simp [mgf]
    _ ≤ ∫ _x : ℝ, (1 : ℝ) ∂μ := by
      refine integral_mono_ae hint (integrable_const 1) ?_
      filter_upwards [hpos] with x hx
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hs hx)
    _ = 1 := by simp

private lemma ae_nonneg_of_measure_Iio_zero {μ : Measure ℝ} (hpos : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, 0 ≤ x := by
  rw [ae_iff]
  convert hpos using 2
  ext x
  simp

/-- **Henze–Meintanis unit-exponential characterization (sufficiency)**: any Borel probability
measure `μ` on `ℝ` concentrated almost surely on `[0, ∞)` whose characteristic function satisfies
`(charFun μ t).im = t * (charFun μ t).re` for all `t : ℝ` equals `expMeasure 1`. -/
theorem eq_expMeasure_one_of_charFun_im_eq_mul_re {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) (hcf : ∀ t : ℝ, (charFun μ t).im = t * (charFun μ t).re) :
    μ = expMeasure 1 := by
  let h : ℂ → ℂ := fun z ↦ complexMGF id μ (Complex.I * z)
  have hIio : Set.Iio (0 : ℝ) ⊆ interior (integrableExpSet id μ) := by
    refine interior_maximal (fun s (hs : s < 0) ↦ ?_) isOpen_Iio
    exact integrable_exp_mul_id_of_nonpos hpos hs.le
  have hcont_h : ContinuousOn h {z : ℂ | 0 ≤ z.im} := by
    have hcm := TauCeti.continuousOn_complexMGF_of_nonneg (μ := μ) aemeasurable_id hpos
    refine hcm.comp (continuous_const.mul continuous_id).continuousOn fun z hz ↦ ?_
    simpa [Complex.mul_re] using hz
  have hholo_h : DifferentiableOn ℂ h {z : ℂ | 0 < z.im} := by
    have han := (analyticOnNhd_complexMGF (X := id) (μ := μ)).differentiableOn
    refine han.comp ((differentiable_const Complex.I).mul differentiable_id).differentiableOn
      fun z (hz : 0 < z.im) ↦ ?_
    refine hIio ?_
    simpa [Complex.mul_re] using hz
  have hnorm_h : ∀ z : ℂ, 0 ≤ z.im → ‖h z‖ ≤ 1 := by
    intro z hz
    have hre : (Complex.I * z).re ≤ 0 := by simpa [Complex.mul_re] using hz
    exact (norm_complexMGF_le_mgf (X := id) (μ := μ) (z := Complex.I * z)).trans
      (mgf_id_le_one_of_nonpos hpos hre)
  let G : ℂ → ℂ := fun z ↦ (1 - Complex.I * z) * h z
  have hcont_G : ContinuousOn G {z : ℂ | 0 ≤ z.im} :=
    (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).mul hcont_h
  have hholo_G : DifferentiableOn ℂ G {z : ℂ | 0 < z.im} :=
    ((differentiableOn_const 1).sub
      ((differentiableOn_const Complex.I).mul differentiableOn_id)).mul hholo_h
  have hlin_G : ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → ‖G z‖ ≤ C * (1 + ‖z‖) := by
    refine ⟨1, fun z hz ↦ ?_⟩
    have h1 : ‖1 - Complex.I * z‖ ≤ 1 + ‖z‖ := by
      calc
        ‖1 - Complex.I * z‖ ≤ ‖(1 : ℂ)‖ + ‖Complex.I * z‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ := by simp
    calc
      ‖G z‖ = ‖1 - Complex.I * z‖ * ‖h z‖ := norm_mul _ _
      _ ≤ (1 + ‖z‖) * 1 := mul_le_mul h1 (hnorm_h z hz) (norm_nonneg _) (by positivity)
      _ = 1 * (1 + ‖z‖) := by ring
  have hbdy_G : ∀ z : ℂ, z.im = 0 → (G z).im = 0 := by
    intro z hz
    have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
    have hh_eq : h z = charFun μ z.re := by
      dsimp only [h]
      conv_lhs => rw [hz_eq]
      rw [mul_comm Complex.I (z.re : ℂ), complexMGF_id_mul_I]
    dsimp only [G]
    rw [hh_eq]
    conv_lhs => rw [hz_eq]
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re, Complex.mul_re]
    linarith [hcf z.re]
  obtain ⟨a, b, hab⟩ := Complex.exists_real_affine_eq_of_im_eq_on_im_ge
    hcont_G hholo_G hbdy_G hlin_G
  have hG0 : G 0 = 1 := by
    dsimp only [G, h]
    simp [complexMGF]
  have hb : b = 1 := by
    have h0 := congrArg Complex.re (hab 0 (by simp))
    rw [hG0] at h0
    simpa using h0.symm
  have hGI_im : (G Complex.I).im = 0 := by
    have hGI : G Complex.I = ((2 * mgf id μ (-1) : ℝ) : ℂ) := by
      dsimp only [G, h]
      rw [show (1 : ℂ) - Complex.I * Complex.I = (2 : ℂ) by
          rw [Complex.I_mul_I]; norm_num,
        show Complex.I * Complex.I = ((-1 : ℝ) : ℂ) by rw [Complex.I_mul_I]; norm_num,
        complexMGF_ofReal]
      push_cast; rfl
    rw [hGI, Complex.ofReal_im]
  have ha : a = 0 := by
    have hI := congrArg Complex.im (hab Complex.I (by simp))
    rw [hGI_im] at hI
    simpa using hI.symm
  have hG_one : ∀ z : ℂ, 0 ≤ z.im → G z = 1 := by
    intro z hz
    rw [hab z hz, ha, hb]
    simp
  have hcf_eq : charFun μ = charFun (expMeasure 1) := by
    ext t
    have hGt := hG_one (t : ℂ) (by simp)
    have hht : h (t : ℂ) = charFun μ t := by
      dsimp only [h]
      rw [mul_comm Complex.I (t : ℂ), complexMGF_id_mul_I]
    dsimp only [G] at hGt
    rw [hht] at hGt
    have hne : 1 - Complex.I * (t : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    rw [charFun_expMeasure_one t, eq_div_iff hne, mul_comm]
    exact hGt
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  exact Measure.ext_of_charFun hcf_eq

/-- **Henze–Meintanis unit-exponential characterization**: a Borel probability measure `μ` on `ℝ`
concentrated almost surely on `[0, ∞)` equals `expMeasure 1` if and only if
`(charFun μ t).im = t * (charFun μ t).re` for all `t : ℝ`. -/
theorem eq_expMeasure_one_iff_charFun_im_eq_mul_re {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) :
    μ = expMeasure 1 ↔ ∀ t : ℝ, (charFun μ t).im = t * (charFun μ t).re := by
  refine ⟨fun h t ↦ ?_, eq_expMeasure_one_of_charFun_im_eq_mul_re hpos⟩
  rw [h]
  linarith [charFun_expMeasure_one_im_sub_mul_re t]

/-- **Henze–Meintanis unit-exponential characterization (measure-support form)**: a Borel
probability measure `μ` on `ℝ` satisfying `μ (Set.Iio 0) = 0` equals `expMeasure 1` if and only if
`(charFun μ t).im = t * (charFun μ t).re` for all `t : ℝ`. -/
theorem eq_expMeasure_one_iff_charFun_im_eq_mul_re_of_measure_Iio_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hpos : μ (Set.Iio 0) = 0) :
    μ = expMeasure 1 ↔ ∀ t : ℝ, (charFun μ t).im = t * (charFun μ t).re :=
  eq_expMeasure_one_iff_charFun_im_eq_mul_re (ae_nonneg_of_measure_Iio_zero hpos)

/-- **Henze–Meintanis scaled exponential characterization**: for `0 < θ`, a Borel probability
measure `μ` on `ℝ` concentrated almost surely on `[0, ∞)` equals `expMeasure θ⁻¹` (scale `θ`) if
and only if `(charFun μ t).im = θ * t * (charFun μ t).re` for all `t : ℝ`. -/
theorem eq_expMeasure_inv_iff_charFun_im_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : ∀ᵐ x ∂μ, 0 ≤ x) {θ : ℝ} (hθ : 0 < θ) :
    μ = expMeasure θ⁻¹ ↔ ∀ t : ℝ, (charFun μ t).im = θ * t * (charFun μ t).re := by
  refine ⟨fun h t ↦ ?_, fun hcf ↦ ?_⟩
  · rw [h]
    linarith [charFun_expMeasure_inv_im_sub_mul_re hθ t]
  · let ν : Measure ℝ := μ.map (θ⁻¹ * ·)
    have hνpos : ∀ᵐ x ∂ν, 0 ≤ x :=
      (ae_map_iff (by fun_prop) (measurableSet_le measurable_const measurable_id)).2
        (hpos.mono fun x hx ↦ mul_nonneg (inv_nonneg.mpr hθ.le) hx)
    have hνcf : ∀ t : ℝ, (charFun ν t).im = t * (charFun ν t).re := by
      intro t
      dsimp only [ν]
      rw [charFun_map_mul, hcf (θ⁻¹ * t), ← mul_assoc, mul_inv_cancel₀ hθ.ne', one_mul]
    have hνeq : ν = expMeasure 1 := eq_expMeasure_one_of_charFun_im_eq_mul_re hνpos hνcf
    have hmap := congrArg (Measure.map (θ * ·)) hνeq
    have hlhs : ν.map (θ * ·) = μ := by
      dsimp only [ν]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have hid : ((θ * ·) ∘ (θ⁻¹ * ·)) = id := by
        ext x
        simp [mul_inv_cancel_left₀ hθ.ne']
      rw [hid, Measure.map_id]
    have hrhs : (expMeasure 1).map (θ * ·) = expMeasure θ⁻¹ := by
      rw [TauCeti.Probability.expMeasure_map_const_mul hθ, one_div]
    rw [hlhs, hrhs] at hmap
    exact hmap

/-- **Henze–Meintanis scaled exponential characterization (measure-support form)**: for `0 < θ`, a
Borel probability measure `μ` on `ℝ` satisfying `μ (Set.Iio 0) = 0` equals `expMeasure θ⁻¹` if and
only if `(charFun μ t).im = θ * t * (charFun μ t).re` for all `t : ℝ`. -/
theorem eq_expMeasure_inv_iff_charFun_im_eq_of_measure_Iio_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hpos : μ (Set.Iio 0) = 0) {θ : ℝ} (hθ : 0 < θ) :
    μ = expMeasure θ⁻¹ ↔ ∀ t : ℝ, (charFun μ t).im = θ * t * (charFun μ t).re :=
  eq_expMeasure_inv_iff_charFun_im_eq (ae_nonneg_of_measure_Iio_zero hpos) hθ

/-! ### 2. Random-variable and symmetric-difference characterizations -/

/-- **Henze–Meintanis scaled exponential characterization for random variables**: for `0 < θ` and
an a.e.-measurable, almost surely nonnegative random variable `U : Ω → ℝ` on a probability space,
`U` has law `expMeasure θ⁻¹` if and only if
`(charFun (P.map U) t).im = θ * t * (charFun (P.map U) t).re` for all `t : ℝ`. -/
theorem hasLaw_expMeasure_inv_iff_charFun_im_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : AEMeasurable U P) (hU : ∀ᵐ ω ∂P, 0 ≤ U ω)
    {θ : ℝ} (hθ : 0 < θ) :
    HasLaw U (expMeasure θ⁻¹) P ↔
      ∀ t : ℝ, (charFun (P.map U) t).im = θ * t * (charFun (P.map U) t).re := by
  have hUpos : ∀ᵐ x ∂(P.map U), 0 ≤ x :=
    (ae_map_iff hUm (measurableSet_le measurable_const measurable_id)).2 hU
  rw [← eq_expMeasure_inv_iff_charFun_im_eq hUpos hθ]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hUm, h⟩⟩

/-- **Henze–Meintanis unit-exponential characterization for random variables**: an a.e.-measurable,
almost surely nonnegative random variable `U : Ω → ℝ` on a probability space has law
`expMeasure 1` if and only if `(charFun (P.map U) t).im = t * (charFun (P.map U) t).re` for all
`t : ℝ`. -/
theorem hasLaw_expMeasure_one_iff_charFun_im_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → ℝ} (hUm : AEMeasurable U P) (hU : ∀ᵐ ω ∂P, 0 ≤ U ω) :
    HasLaw U (expMeasure 1) P ↔
      ∀ t : ℝ, (charFun (P.map U) t).im = t * (charFun (P.map U) t).re := by
  simpa using hasLaw_expMeasure_inv_iff_charFun_im_eq hUm hU one_pos

/-- **Symmetric-difference exponential characterization**: if `V, U : Ω → ℝ` are independent
a.e.-measurable random variables on a probability space with `V` symmetric around zero
(`P.map (fun ω ↦ -V ω) = P.map V`), `{t : ℝ | (charFun (P.map V) t).re ≠ 0}` dense in `ℝ`, and
`U ≥ 0` almost surely, then for `0 < θ`, `U` has law `expMeasure θ⁻¹` if and only if
`(charFun (P.map fun ω ↦ V ω - U ω) t).im + θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0`
for all `t : ℝ`. -/
theorem hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V U : Ω → ℝ} (hVm : AEMeasurable V P)
    (hUm : AEMeasurable U P) (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V)
    (hVdense : Dense {t : ℝ | (charFun (P.map V) t).re ≠ 0}) (hU : ∀ᵐ ω ∂P, 0 ≤ U ω)
    {θ : ℝ} (hθ : 0 < θ) :
    HasLaw U (expMeasure θ⁻¹) P ↔
      ∀ t : ℝ,
        (charFun (P.map fun ω ↦ V ω - U ω) t).im +
          θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0 := by
  have hid (t : ℝ) :
      (charFun (P.map fun ω ↦ V ω - U ω) t).im +
          θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re =
        -(charFun (P.map V) t).re *
          ((charFun (P.map U) t).im - θ * t * (charFun (P.map U) t).re) := by
    rw [charFun_sub_im_of_map_neg_eq hVm hUm hVU hVsym t,
      charFun_sub_re_of_map_neg_eq hVm hUm hVU hVsym t]
    ring
  rw [hasLaw_expMeasure_inv_iff_charFun_im_eq hUm hU hθ]
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · rw [hid t, h t, sub_self, mul_zero]
  · have hcont_cf : Continuous (charFun (P.map U)) := continuous_charFun_real
    have hcont_lhs : Continuous fun t : ℝ ↦ (charFun (P.map U) t).im :=
      Complex.continuous_im.comp hcont_cf
    have hcont_rhs : Continuous fun t : ℝ ↦ θ * t * (charFun (P.map U) t).re :=
      (continuous_const.mul continuous_id).mul (Complex.continuous_re.comp hcont_cf)
    refine congrFun (Continuous.ext_on hVdense hcont_lhs hcont_rhs fun s hs ↦ ?_) t
    have hs' := hid s ▸ h s
    rcases mul_eq_zero.mp hs' with hV0 | hU0
    · exact absurd (neg_eq_zero.mp hV0) hs
    · exact sub_eq_zero.mp hU0

/-- **Symmetric-difference exponential characterization (nonzero cosine CF specialization)**: under
the independence, symmetry, and nonnegativity hypotheses of
`hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero`, if `(charFun (P.map V) t).re ≠ 0` for all
`t : ℝ`, then `U` has law `expMeasure θ⁻¹` (`0 < θ`) if and only if
`(charFun (P.map fun ω ↦ V ω - U ω) t).im + θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0`
for all `t : ℝ`. -/
theorem hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V U : Ω → ℝ} (hVm : AEMeasurable V P)
    (hUm : AEMeasurable U P) (hVU : V ⟂ᵢ[P] U) (hVsym : P.map (fun ω ↦ -V ω) = P.map V)
    (hVne : ∀ t : ℝ, (charFun (P.map V) t).re ≠ 0) (hU : ∀ᵐ ω ∂P, 0 ≤ U ω)
    {θ : ℝ} (hθ : 0 < θ) :
    HasLaw U (expMeasure θ⁻¹) P ↔
      ∀ t : ℝ,
        (charFun (P.map fun ω ↦ V ω - U ω) t).im +
          θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0 := by
  refine hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero hVm hUm hVU hVsym ?_ hU hθ
  rw [show {t : ℝ | (charFun (P.map V) t).re ≠ 0} = Set.univ from Set.eq_univ_of_forall hVne]
  exact dense_univ

/-- **Symmetric-difference exponential characterization (nonzero CF specialization)**: under the
independence, symmetry, and nonnegativity hypotheses of
`hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero`, if `charFun (P.map V) t ≠ 0` for all `t : ℝ`,
then `U` has law `expMeasure θ⁻¹` (`0 < θ`) if and only if
`(charFun (P.map fun ω ↦ V ω - U ω) t).im + θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0`
for all `t : ℝ`. -/
theorem hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero_of_charFun_ne_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {V U : Ω → ℝ}
    (hVm : AEMeasurable V P) (hUm : AEMeasurable U P) (hVU : V ⟂ᵢ[P] U)
    (hVsym : P.map (fun ω ↦ -V ω) = P.map V) (hVne : ∀ t : ℝ, charFun (P.map V) t ≠ 0)
    (hU : ∀ᵐ ω ∂P, 0 ≤ U ω) {θ : ℝ} (hθ : 0 < θ) :
    HasLaw U (expMeasure θ⁻¹) P ↔
      ∀ t : ℝ,
        (charFun (P.map fun ω ↦ V ω - U ω) t).im +
          θ * t * (charFun (P.map fun ω ↦ V ω - U ω) t).re = 0 := by
  refine hasLaw_expMeasure_inv_iff_charFun_sub_eq_zero_of_ne_zero hVm hUm hVU hVsym (fun t ht ↦ ?_)
    hU hθ
  have hsym : (P.map V).map Neg.neg = P.map V := by
    rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hVm]
    exact hVsym
  exact hVne t (by rw [charFun_eq_ofReal_re_of_map_neg_eq hsym t, ht, Complex.ofReal_zero])

/-! ### 3. Sharpness counterexample -/

private lemma charFun_expMeasure_one_conv_im_eq_mul_re {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hνsym : ν.map Neg.neg = ν) (t : ℝ) :
    (charFun ((expMeasure 1) ∗ ν) t).im = t * (charFun ((expMeasure 1) ∗ ν) t).re := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hcf :
      charFun ((expMeasure 1) ∗ ν) t = charFun (expMeasure 1) t * ((charFun ν t).re : ℂ) := by
    rw [MeasureTheory.charFun_conv]
    congr 1
    exact charFun_eq_ofReal_re_of_map_neg_eq hνsym t
  have hexp : (charFun (expMeasure 1) t).im = t * (charFun (expMeasure 1) t).re := by
    linarith [charFun_expMeasure_one_im_sub_mul_re t]
  rw [hcf]
  simp only [Complex.mul_im, Complex.ofReal_im, mul_zero, Complex.ofReal_re, zero_add,
    Complex.mul_re, sub_zero]
  rw [hexp]
  ring

/-- **Sharpness of the nonnegativity hypothesis**: there exists a Borel probability measure `μ` on
`ℝ` (namely `(expMeasure 1) ∗ (gaussianReal 0 1)`) satisfying
`(charFun μ t).im = t * (charFun μ t).re` for all `t : ℝ`, yet `0 < μ (Set.Iio 0)` and
`μ ≠ expMeasure 1`. Thus the nonnegativity support hypothesis in
`eq_expMeasure_one_of_charFun_im_eq_mul_re` cannot be dropped. -/
theorem exists_measure_charFun_im_eq_mul_re_ne_expMeasure_one :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (∀ t : ℝ, (charFun μ t).im = t * (charFun μ t).re) ∧
      0 < μ (Set.Iio 0) ∧ μ ≠ expMeasure 1 := by
  let μ : Measure ℝ := (expMeasure 1) ∗ (gaussianReal 0 1)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hgsym : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa [Neg.neg] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hcf : ∀ t : ℝ, (charFun μ t).im = t * (charFun μ t).re :=
    charFun_expMeasure_one_conv_im_eq_mul_re hgsym
  have hneg : 0 < μ (Set.Iio 0) := by
    have hIoc_pos : 0 < (expMeasure 1) (Set.Ioc 0 1) := by
      have hsub : Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 := Set.Ioi_subset_Ioi zero_le_one
      have hdiff : Set.Ioi (0 : ℝ) \ Set.Ioi 1 = Set.Ioc 0 1 := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_Ioc, not_lt]
      rw [← hdiff, measure_sdiff hsub measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
        TauCeti.Probability.measure_Ioi_expMeasure one_pos 0,
        TauCeti.Probability.measure_Ioi_expMeasure one_pos 1]
      simp only [le_refl, ↓reduceIte, zero_le_one, mul_zero, neg_zero, Real.exp_zero,
        ENNReal.ofReal_one, mul_one]
      rw [tsub_pos_iff_lt, ENNReal.ofReal_lt_one]
      exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hIcc_pos : 0 < (expMeasure 1) (Set.Icc 0 1) :=
      hIoc_pos.trans_le (measure_mono Set.Ioc_subset_Icc_self)
    have hgauss_pos : 0 < (gaussianReal 0 1) (Set.Iio (-1)) := by
      have : Measure.IsOpenPosMeasure (gaussianReal 0 1) :=
        (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
      exact isOpen_Iio.measure_pos (gaussianReal 0 1) ⟨-2, by norm_num⟩
    have hprod_pos :
        0 < (gaussianReal 0 1) (Set.Iio (-1)) * (expMeasure 1) (Set.Icc 0 1) :=
      ENNReal.mul_pos hgauss_pos.ne' hIcc_pos.ne'
    have hconv_ge :
        (gaussianReal 0 1) (Set.Iio (-1)) * (expMeasure 1) (Set.Icc 0 1) ≤ μ (Set.Iio 0) := by
      calc
        (gaussianReal 0 1) (Set.Iio (-1)) * (expMeasure 1) (Set.Icc 0 1)
          = ∫⁻ _ in Set.Icc (0 : ℝ) 1, (gaussianReal 0 1) (Set.Iio (-1)) ∂(expMeasure 1) := by
            rw [setLIntegral_const, mul_comm]
        _ = ∫⁻ x, (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (gaussianReal 0 1) (Set.Iio (-1))) x
              ∂(expMeasure 1) := (lintegral_indicator measurableSet_Icc _).symm
        _ ≤ ∫⁻ x, ∫⁻ y, (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) (x + y)
              ∂(gaussianReal 0 1) ∂(expMeasure 1) := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
            · rw [Set.indicator_of_mem hx, ← lintegral_indicator_one measurableSet_Iio]
              refine lintegral_mono fun y ↦ ?_
              by_cases hy : y ∈ Set.Iio (-1 : ℝ)
              · have hxy : x + y ∈ Set.Iio (0 : ℝ) := by
                  simp only [Set.mem_Icc] at hx
                  simp only [Set.mem_Iio] at hy ⊢
                  linarith
                simp [Set.indicator_of_mem hy, Set.indicator_of_mem hxy]
              · simp [Set.indicator_of_notMem hy]
            · simp [Set.indicator_of_notMem hx]
        _ = μ (Set.Iio 0) := by
            dsimp only [μ]
            exact (Measure.lintegral_conv
              (f := (Set.Iio (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞))
              (measurable_const.indicator measurableSet_Iio)).symm.trans
              (lintegral_indicator_one measurableSet_Iio)
    exact hprod_pos.trans_le hconv_ge
  have hne : μ ≠ expMeasure 1 := by
    intro h
    have hzero : expMeasure 1 (Set.Iio 0) = 0 := by
      refine measure_mono_null (fun x (hx : x < 0) ↦ ?_)
        (ae_iff.1 (TauCeti.Probability.ae_pos_expMeasure 1))
      exact not_lt.mpr hx.le
    rw [h, hzero] at hneg
    exact (lt_self_iff_false 0).mp hneg
  exact ⟨μ, hprob, hcf, hneg, hne⟩

end PaperLib.ProbabilityTheory

end
