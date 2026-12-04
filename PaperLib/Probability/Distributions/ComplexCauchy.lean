/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral.ChordalMetric
public import PaperLib.Geometry.Complex.ChordalMetric
public import PaperLib.Probability.CentralLimitTheorem.ComplexDistributionConvergence
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.SurfaceMeasure
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Complex Cauchy Distribution on $\mathbb{C}$ and the Riemann Sphere

Defines `ProbabilityTheory.complexCauchyMeasure` on $\mathbb{C}$ with density
$(\pi (1 + \|z\|^2)^2)^{-1}$ relative to Lebesgue measure, proves its $\mathrm{PSU}(2)$ Möbius
and conjugation symmetries, identifies it with the stereographic pushforward of the uniform
measure on $S^2 \subset \mathbb{R}^3$ and with the ratio of independent standard complex
Gaussians, and establishes $L^q$-integrability and expected log-chordal integral $-1/2$.

## Main declarations

* `Complex.sphericalMeasure_univ`: total mass $\pi$ of `Complex.sphericalMeasure`.
* `ProbabilityTheory.complexCauchyDensityReal`, `ProbabilityTheory.complexCauchyDensity`,
  `ProbabilityTheory.complexCauchyMeasure`: densities and probability measure on $\mathbb{C}$.
* `ProbabilityTheory.map_neg_complexCauchyMeasure`, `map_conj_complexCauchyMeasure`,
  `map_unit_mul_complexCauchyMeasure`, `map_inv_complexCauchyMeasure`,
  `map_su2_moebius_complexCauchyMeasure`: symmetry and $\mathrm{SU}(2)$ invariance theorems.
* `ProbabilityTheory.map_stereographicProj_uniformSphereMeasure`,
  `map_riemannSphereEquiv_uniformSphereMeasure`,
  `map_homeomorphSphere_symm_uniformSphereMeasure`: uniform $S^2$ pushforwards.
* `ProbabilityTheory.map_div_standardComplexGaussian_prod`,
  `HasLaw.div_standardComplexGaussian`: ratio of independent standard complex Gaussians.
* `ProbabilityTheory.memLp_log_chordalDist_complexCauchyMeasure`,
  `integrable_log_chordalDist_complexCauchyMeasure`,
  `integral_log_chordalDist_complexCauchyMeasure`: chordal $L^q$-integrability and expectation.
-/

public section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal OnePoint Topology

namespace Complex

/-- Total mass of `Complex.sphericalMeasure` on $\mathbb{C}$ is $\pi$. -/
theorem sphericalMeasure_univ : sphericalMeasure Set.univ = ENNReal.ofReal Real.pi := by
  rw [sphericalMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← Complex.lintegral_comp_polarCoord_symm]
  have hderiv (r : ℝ) :
      HasDerivAt (fun t : ℝ ↦ -(2 * (1 + t ^ 2))⁻¹) (r / (1 + r ^ 2) ^ 2) r := by
    convert ((((hasDerivAt_pow 2 r).const_add 1).const_mul (2 : ℝ)).inv
      (by positivity)).neg using 1; field_simp; ring
  have hlim : Tendsto (fun t : ℝ ↦ -(2 * (1 + t ^ 2))⁻¹) atTop (𝓝 0) := by
    simpa using ((Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)))
      |>.inv_tendsto_atTop.neg)
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ r / (1 + r ^ 2) ^ 2 :=
    fun r (hr : 0 < r) ↦ by positivity
  calc (∫⁻ p in _root_.polarCoord.target,
        ENNReal.ofReal p.1 • sphericalDensity (Complex.polarCoord.symm p))
      = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) := by
        rw [_root_.polarCoord_target]
        refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
        rw [smul_eq_mul, sphericalDensity_def, ← ENNReal.ofReal_mul hp.1.le,
          sphericalDensityReal_def, Complex.norm_polarCoord_symm, abs_of_pos hp.1,
          Real.rpow_neg (by positivity), Real.rpow_two, div_eq_mul_inv]
    _ = ENNReal.ofReal (2 * π) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r / (1 + r ^ 2) ^ 2) := by
        have hm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.1 / (1 + p.1 ^ 2) ^ 2) := by
          fun_prop
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
        simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
          show π - -π = 2 * π by ring, mul_comm _ (ENNReal.ofReal (2 * π))]
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal Real.pi := by
        rw [← ofReal_integral_eq_lintegral_ofReal
          (integrableOn_Ioi_deriv_of_nonneg' (fun r _ ↦ hderiv r) hnonneg hlim)
          (ae_restrict_of_forall_mem measurableSet_Ioi hnonneg),
          integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r) hnonneg hlim,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; norm_num; ring

end Complex

namespace ProbabilityTheory

namespace ComplexCauchy

/-- Borel measurable space on `OnePoint ℂ`, scoped to `ProbabilityTheory.ComplexCauchy`. -/
noncomputable scoped instance instMeasurableSpaceOnePointComplex :
    MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)

/-- Under `ProbabilityTheory.ComplexCauchy`, `OnePoint ℂ` is a `BorelSpace`. -/
scoped instance instBorelSpaceOnePointComplex : BorelSpace (OnePoint ℂ) := ⟨rfl⟩

end ComplexCauchy

open scoped ComplexCauchy

/-! ### Complex Cauchy densities and probability measure -/

/-- Real density $(\pi (1 + \|z\|^2)^2)^{-1}$ of the complex Cauchy law on $\mathbb{C}$. -/
noncomputable def complexCauchyDensityReal (z : ℂ) : ℝ := (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹

/-- Definitional unfolding of `ProbabilityTheory.complexCauchyDensityReal`. -/
theorem complexCauchyDensityReal_def :
    complexCauchyDensityReal = fun z : ℂ ↦ (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.complexCauchyDensityReal`. -/
@[simp] theorem complexCauchyDensityReal_apply (z : ℂ) :
    complexCauchyDensityReal z = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by rfl

/-- `ProbabilityTheory.complexCauchyDensityReal` is everywhere nonnegative. -/
theorem complexCauchyDensityReal_nonneg (z : ℂ) : 0 ≤ complexCauchyDensityReal z := by
  rw [complexCauchyDensityReal_apply]; positivity

/-- `ProbabilityTheory.complexCauchyDensityReal` is everywhere strictly positive. -/
theorem complexCauchyDensityReal_pos (z : ℂ) : 0 < complexCauchyDensityReal z := by
  rw [complexCauchyDensityReal_apply]; positivity

/-- Measurability of `ProbabilityTheory.complexCauchyDensityReal`. -/
@[fun_prop] theorem measurable_complexCauchyDensityReal :
    Measurable complexCauchyDensityReal := by
  rw [complexCauchyDensityReal_def]; fun_prop

/-- Relationship between `complexCauchyDensityReal` and `Complex.sphericalDensityReal`. -/
theorem complexCauchyDensityReal_eq_inv_pi_mul_sphericalDensityReal (z : ℂ) :
    complexCauchyDensityReal z = Real.pi⁻¹ * Complex.sphericalDensityReal z := by
  rw [complexCauchyDensityReal_apply, Complex.sphericalDensityReal_def,
    Real.rpow_neg (by positivity), Real.rpow_two, mul_inv]

/-- `ℝ≥0∞`-valued density of the complex Cauchy distribution on $\mathbb{C}$. -/
noncomputable def complexCauchyDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (complexCauchyDensityReal z)

/-- Definitional unfolding of `ProbabilityTheory.complexCauchyDensity`. -/
theorem complexCauchyDensity_def :
    complexCauchyDensity = fun z : ℂ ↦ ENNReal.ofReal (complexCauchyDensityReal z) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.complexCauchyDensity`. -/
@[simp] theorem complexCauchyDensity_apply (z : ℂ) :
    complexCauchyDensity z = ENNReal.ofReal ((Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹) := by rfl

/-- Measurability of `ProbabilityTheory.complexCauchyDensity`. -/
@[fun_prop] theorem measurable_complexCauchyDensity : Measurable complexCauchyDensity :=
  ENNReal.measurable_ofReal.comp measurable_complexCauchyDensityReal

/-- Relationship between `complexCauchyDensity` and `Complex.sphericalDensity`. -/
theorem complexCauchyDensity_eq_inv_pi_mul_sphericalDensity (z : ℂ) :
    complexCauchyDensity z = (ENNReal.ofReal Real.pi)⁻¹ * Complex.sphericalDensity z := by
  rw [complexCauchyDensity_apply, Complex.sphericalDensity_def,
    Complex.sphericalDensityReal_def, Real.rpow_neg (by positivity), Real.rpow_two, mul_inv,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos Real.pi_pos]

/-- Complex Cauchy probability measure on $\mathbb{C}$, normalizing `Complex.sphericalMeasure`
by $\pi^{-1}$. -/
noncomputable def complexCauchyMeasure : Measure ℂ :=
  (ENNReal.ofReal Real.pi)⁻¹ • Complex.sphericalMeasure

/-- Definitional unfolding of `ProbabilityTheory.complexCauchyMeasure`. -/
theorem complexCauchyMeasure_def :
    complexCauchyMeasure = (ENNReal.ofReal Real.pi)⁻¹ • Complex.sphericalMeasure := by rfl

/-- Evaluation of `ProbabilityTheory.complexCauchyMeasure` on a set. -/
theorem complexCauchyMeasure_apply (s : Set ℂ) :
    complexCauchyMeasure s = (ENNReal.ofReal Real.pi)⁻¹ * Complex.sphericalMeasure s := by
  rw [complexCauchyMeasure_def, smul_apply, smul_eq_mul]

/-- Lebesgue density presentation of `ProbabilityTheory.complexCauchyMeasure`. -/
theorem complexCauchyMeasure_eq_withDensity :
    complexCauchyMeasure = volume.withDensity complexCauchyDensity := by
  rw [complexCauchyMeasure_def, Complex.sphericalMeasure_def, ← withDensity_smul' _ _
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr Real.pi_pos).ne')]
  congr 1; ext z
  rw [Pi.smul_apply, smul_eq_mul, complexCauchyDensity_eq_inv_pi_mul_sphericalDensity]

instance isProbabilityMeasure_complexCauchyMeasure :
    IsProbabilityMeasure complexCauchyMeasure :=
  ⟨by rw [complexCauchyMeasure_apply, Complex.sphericalMeasure_univ, ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr Real.pi_pos).ne' ENNReal.ofReal_ne_top]⟩

/-! ### Invariance under symmetries and $\mathrm{SU}(2)$ Möbius transformations -/

private lemma norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma map_linearIsometryEquiv_complexCauchyMeasure (e : ℂ ≃ₗᵢ[ℝ] ℂ) :
    complexCauchyMeasure.map e = complexCauchyMeasure := by
  let me := e.toHomeomorph.toMeasurableEquiv
  rw [complexCauchyMeasure_eq_withDensity]
  change (volume.withDensity complexCauchyDensity).map me = _
  rw [MeasurableEquiv.map_withDensity, show (volume : Measure ℂ).map me = volume from
    e.measurePreserving.map_eq]
  congr 1; ext z; simp [complexCauchyDensity_apply, me]

/-- `ProbabilityTheory.complexCauchyMeasure` is invariant under negation. -/
theorem map_neg_complexCauchyMeasure :
    complexCauchyMeasure.map Neg.neg = complexCauchyMeasure := by
  simpa using map_linearIsometryEquiv_complexCauchyMeasure (LinearIsometryEquiv.neg ℝ)

/-- `ProbabilityTheory.complexCauchyMeasure` is invariant under complex conjugation. -/
theorem map_conj_complexCauchyMeasure :
    complexCauchyMeasure.map star = complexCauchyMeasure := by
  rw [show (star : ℂ → ℂ) = Complex.conjLIE from rfl]
  exact map_linearIsometryEquiv_complexCauchyMeasure Complex.conjLIE

/-- `ProbabilityTheory.complexCauchyMeasure` is invariant under unit-modulus rotation. -/
theorem map_unit_mul_complexCauchyMeasure {u : ℂ} (hu : ‖u‖ = 1) :
    complexCauchyMeasure.map (fun z ↦ u * z) = complexCauchyMeasure := by
  have hu0 : u ≠ 0 := fun h ↦ by simp [h] at hu
  exact map_linearIsometryEquiv_complexCauchyMeasure
    { toFun := fun z ↦ u * z, invFun := fun z ↦ u⁻¹ * z, map_add' := mul_add u
      left_inv := inv_mul_cancel_left₀ hu0, right_inv := mul_inv_cancel_left₀ hu0
      map_smul' := fun r z ↦ by simp [Algebra.smul_def]; ring
      norm_map' := fun z ↦ by simp [hu] }

private lemma volume_compl_affine_ne_zero (c d : ℂ) (hcd : c ≠ 0 ∨ d ≠ 0) :
    volume ({z : ℂ | c * z + d ≠ 0}ᶜ) = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [hcd.resolve_left (not_not.mpr rfl)]
  · rw [show ({z : ℂ | c * z + d ≠ 0}ᶜ) = {-d / c} from by
      ext z; simp [add_eq_zero_iff_eq_neg, eq_div_iff hc, mul_comm], measure_singleton]

private lemma setLIntegral_inter_ae_eq {U s : Set ℂ} (hU : volume Uᶜ = 0) (g : ℂ → ℝ≥0∞) :
    (∫⁻ z in s, g z) = ∫⁻ z in U ∩ s, g z :=
  setLIntegral_congr (ae_eq_set.mpr ⟨measure_mono_null (fun _ hz ↦
    (mem_compl_iff _ _).mpr fun h ↦ hz.2 ⟨h, hz.1⟩) hU,
    by rw [Set.sdiff_eq_empty.mpr inter_subset_right, measure_empty]⟩)

/-- `ProbabilityTheory.complexCauchyMeasure` is invariant under $\mathrm{SU}(2)$ Möbius
transformations. -/
theorem map_su2_moebius_complexCauchyMeasure {a b : ℂ} (hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    complexCauchyMeasure.map (fun z : ℂ ↦ (a * z + b) / (-star b * z + star a)) =
      complexCauchyMeasure := by
  let f : ℂ → ℂ := fun z ↦ (a * z + b) / (-star b * z + star a)
  let U : Set ℂ := {z : ℂ | -star b * z + star a ≠ 0}
  let V : Set ℂ := {w : ℂ | star b * w + a ≠ 0}
  have hf_meas : Measurable f := by fun_prop
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by rw [← not_and_or]; rintro ⟨rfl, rfl⟩; simp at hab
  have hdet : a * star a + b * star b = 1 := by
    simp_rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  have himg : f '' U = V := by
    ext w; simp only [mem_image, mem_ofPred_eq, U, V]; constructor
    · rintro ⟨z, hz, rfl⟩
      rw [show star b * f z + a = 1 / (-star b * z + star a) by
        dsimp only [f]; rw [eq_div_iff hz, add_mul, mul_div_assoc', div_mul_cancel₀ _ hz]
        linear_combination hdet]
      exact div_ne_zero one_ne_zero hz
    · intro hw
      let g := (star a * w - b) / (star b * w + a)
      have hden : -star b * g + star a = 1 / (star b * w + a) := by
        dsimp only [g]; rw [eq_div_iff hw, add_mul, mul_div_assoc', div_mul_cancel₀ _ hw]
        linear_combination hdet
      have hnum : a * g + b = w / (star b * w + a) := by
        dsimp only [g]; rw [eq_div_iff hw, add_mul, mul_div_assoc', div_mul_cancel₀ _ hw]
        linear_combination w * hdet
      exact ⟨g, by rw [hden]; exact div_ne_zero one_ne_zero hw,
        by dsimp only [f]; rw [hnum, hden, div_div_div_cancel_right₀ hw, div_one]⟩
  have hinj : InjOn f U := fun z₁ hz₁ z₂ hz₂ h ↦ by
    have := (div_eq_div_iff hz₁ hz₂).mp h
    rw [← sub_eq_zero, ← one_mul (z₁ - z₂), ← hdet]; linear_combination this
  have hjac : ∀ z ∈ U,
      ‖deriv f z‖ₑ ^ 2 * complexCauchyDensity (f z) = complexCauchyDensity z := fun z hz ↦ by
    have hderiv : deriv f z = ((-star b * z + star a) ^ 2)⁻¹ := by
      have hd1 := ((hasDerivAt_id z).const_mul a).add_const b
      have hd2 := ((hasDerivAt_id z).const_mul (-star b)).add_const (star a)
      rw [show deriv f z = _ from (hd1.div hd2 hz).deriv]; dsimp only [id_eq]
      rw [show a * 1 * (-star b * z + star a) - (a * z + b) * (-star b * 1) = 1 by
        linear_combination hdet, one_div]
    have hnorm_sq : ‖a * z + b‖ ^ 2 + ‖-star b * z + star a‖ ^ 2 = 1 + ‖z‖ ^ 2 := by
      rw [norm_sq_eq, norm_sq_eq, norm_sq_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im, Complex.star_def]
      have hab_re_im : a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) = 1 := by
        linarith [hab, norm_sq_eq a, norm_sq_eq b]
      linear_combination (z.re ^ 2 + z.im ^ 2 + 1) * hab_re_im
    rw [hderiv, complexCauchyDensity_apply, complexCauchyDensity_apply, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) 2)]
    congr 1; rw [norm_inv, norm_pow, inv_pow,
      show 1 + ‖f z‖ ^ 2 = (1 + ‖z‖ ^ 2) / ‖-star b * z + star a‖ ^ 2 from by
        dsimp only [f]; rw [norm_div, div_pow, one_add_div (pow_ne_zero 2
          (norm_ne_zero_iff.mpr hz)), add_comm (‖-star b * z + star a‖ ^ 2), hnorm_sq]]
    field_simp [show ‖-(star b * z) + star a‖ ≠ 0 by
      simpa [neg_mul] using norm_ne_zero_iff.mpr hz, Real.pi_pos.ne']
    rw [div_self (by simpa [neg_mul] using norm_ne_zero_iff.mpr hz)]
  have hU_meas : MeasurableSet U := (isOpen_ne.preimage (by fun_prop)).measurableSet
  ext s hs
  rw [Measure.map_apply hf_meas hs, complexCauchyMeasure_eq_withDensity,
    withDensity_apply _ (hf_meas hs), withDensity_apply _ hs]
  conv_lhs => rw [setLIntegral_inter_ae_eq (volume_compl_affine_ne_zero (-star b) (star a)
    (hab_ne.imp star_ne_zero.mpr (fun hb ↦ neg_ne_zero.mpr (star_ne_zero.mpr hb)) |>.symm))]
  conv_rhs => rw [setLIntegral_inter_ae_eq
    (volume_compl_affine_ne_zero (star b) a (hab_ne.symm.imp star_ne_zero.mpr id))]
  rw [← show f '' (U ∩ f ⁻¹' s) = V ∩ s from by rw [Set.image_inter_preimage, himg],
    TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun z (hz : z ∈ U ∩ f ⁻¹' s) ↦ by fun_prop (disch := exact hz.1))
      (hU_meas.inter (hf_meas hs)) (hinj.mono inter_subset_left) complexCauchyDensity]
  exact setLIntegral_congr_fun (hU_meas.inter (hf_meas hs)) fun z hz ↦ (hjac z hz.1).symm

/-- `ProbabilityTheory.complexCauchyMeasure` is invariant under complex inversion
$z \mapsto z^{-1}$. -/
theorem map_inv_complexCauchyMeasure :
    complexCauchyMeasure.map Inv.inv = complexCauchyMeasure := by
  rw [show (Inv.inv : ℂ → ℂ) = fun z ↦
      ((0 : ℂ) * z + Complex.I) / (-star Complex.I * z + star (0 : ℂ)) from funext fun z ↦ by
    by_cases hz : z = 0 <;> simp [hz, div_mul_cancel_left₀ Complex.I_ne_zero]]
  exact map_su2_moebius_complexCauchyMeasure (by simp)

/-! ### Pushforward of the uniform measure on $S^2$ -/

private noncomputable def latToRadius (φ : ℝ) : ℝ := Real.cos φ / (1 - Real.sin φ)

private lemma sin_lt_one_of_mem_Ioo {φ : ℝ} (hφ : φ ∈ Ioo (-π / 2) (π / 2)) :
    Real.sin φ < 1 := by
  simpa using Real.strictMonoOn_sin ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    ⟨by linarith [Real.pi_pos], le_rfl⟩ hφ.2

private lemma hasDerivAt_latToRadius {φ : ℝ} (hφ : φ ∈ Ioo (-π / 2) (π / 2)) :
    HasDerivAt latToRadius (1 - Real.sin φ)⁻¹ φ := by
  have hden : 1 - Real.sin φ ≠ 0 := (sub_pos.mpr (sin_lt_one_of_mem_Ioo hφ)).ne'
  refine ((Real.hasDerivAt_cos φ).div (by simpa using (Real.hasDerivAt_sin φ).const_sub 1)
    hden).congr_deriv ?_
  have hcs := Real.sin_sq_add_cos_sq φ; field_simp [hden]; linarith

private lemma latToRadius_injOn : InjOn latToRadius (Ioo (-π / 2) (π / 2)) := by
  have hsin (φ : ℝ) (hφ : φ ∈ Ioo (-π / 2) (π / 2)) :
      (latToRadius φ ^ 2 - 1) / (latToRadius φ ^ 2 + 1) = Real.sin φ := by
    have hden : 1 - Real.sin φ ≠ 0 := (sub_pos.mpr (sin_lt_one_of_mem_Ioo hφ)).ne'
    dsimp only [latToRadius]; field_simp [hden]
    rw [eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq φ)]; ring
  intro φ₁ hφ₁ φ₂ hφ₂ heq
  exact Real.strictMonoOn_sin.injOn ⟨by linarith [hφ₁.1], by linarith [hφ₁.2]⟩
    ⟨by linarith [hφ₂.1], by linarith [hφ₂.2]⟩ (by rw [← hsin φ₁ hφ₁, ← hsin φ₂ hφ₂, heq])

private lemma latToRadius_image : latToRadius '' Ioo (-π / 2) (π / 2) = Ioi 0 := by
  ext r; constructor
  · rintro ⟨φ, hφ, rfl⟩; exact div_pos (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hφ.1], hφ.2⟩) (sub_pos.mpr (sin_lt_one_of_mem_Ioo hφ))
  · intro (hr : 0 < r)
    set t : ℝ := (r ^ 2 - 1) / (r ^ 2 + 1)
    have ht1 : -1 < t := by rw [lt_div_iff₀ (by positivity)]; nlinarith [sq_pos_of_pos hr]
    have ht2 : t < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine ⟨Real.arcsin t, ⟨by rw [neg_div]; exact Real.neg_pi_div_two_lt_arcsin.mpr ht1,
      Real.arcsin_lt_pi_div_two.mpr ht2⟩, ?_⟩
    rw [latToRadius, Real.cos_arcsin, show 1 - t ^ 2 = (2 * r / (r ^ 2 + 1)) ^ 2 by
      dsimp [t]; field_simp; ring, Real.sqrt_sq (by positivity),
      Real.sin_arcsin ht1.le ht2.le]; dsimp [t]; field_simp; ring

private lemma stereographicProj_sphereParam (θ φ : ℝ) : Complex.stereographicProj
    (WithLp.ofLp (PaperLib.SphericalHarmonic.sphereParamSphere θ φ : EuclideanSpace ℝ (Fin 3))) =
      Complex.polarCoord.symm (latToRadius φ, θ) := by
  rw [Complex.stereographicProj_def, Complex.polarCoord_symm_apply]
  simp only [PaperLib.SphericalHarmonic.coe_sphereParamSphere,
    PaperLib.SphericalHarmonic.sphereParam_zero, PaperLib.SphericalHarmonic.sphereParam_one,
    PaperLib.SphericalHarmonic.sphereParam_two, latToRadius]
  push_cast; ring

private lemma measurable_stereographicProj_sphere : Measurable (fun x :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      Complex.stereographicProj (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))) := by
  simp_rw [Complex.stereographicProj_def]; fun_prop

/-- Stereographic projection from $S^2 \subset \mathbb{R}^3$ pushes the uniform sphere measure
forward to `ProbabilityTheory.complexCauchyMeasure`. -/
theorem map_stereographicProj_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          Complex.stereographicProj (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))) =
      complexCauchyMeasure := by
  let st : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ :=
    fun x ↦ Complex.stereographicProj (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))
  let ψ : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun p ↦ PaperLib.SphericalHarmonic.sphereParamSphere p.1 p.2
  have hst_meas : Measurable st := measurable_stereographicProj_sphere
  have hψ_meas : Measurable ψ := PaperLib.SphericalHarmonic.continuous_sphereParamSphere.measurable
  have hpol_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
    simp_rw [Complex.polarCoord_symm_apply]; fun_prop
  ext s hs
  rw [Measure.map_apply hst_meas hs, TauCeti.Probability.uniformSphereMeasure_def, smul_apply,
    smul_eq_mul, PaperLib.SphericalHarmonic.toSphere_volume_fin_three_univ,
    ← PaperLib.SphericalHarmonic.map_sphereParamSphere_eq_toSphere,
    Measure.map_apply hψ_meas (hst_meas hs),
    PaperLib.SphericalHarmonic.sphereParamMeasure_apply (hψ_meas (hst_meas hs)),
    ← Measure.restrict_restrict (hψ_meas (hst_meas hs)),
    ← lintegral_indicator (hψ_meas (hst_meas hs))]
  have hF_meas : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.cos p.2) * s.indicator 1 (st (ψ p))) :=
    (ENNReal.measurable_ofReal.comp (Real.continuous_cos.comp continuous_snd).measurable).mul
      ((measurable_one.indicator hs).comp (hst_meas.comp hψ_meas))
  have hG_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
      (ENNReal.ofReal (4 / (1 + p.1 ^ 2) ^ 2) * s.indicator 1 (Complex.polarCoord.symm p))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (4 / (1 + p.1 ^ 2) ^ 2)).mul
        ((measurable_one.indicator hs).comp hpol_meas))
  have hmain : (∫⁻ p in Ioo (-π) π ×ˢ Ioo (-π / 2) (π / 2),
        (ψ ⁻¹' (st ⁻¹' s)).indicator (fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.cos p.2)) p) =
      ENNReal.ofReal 4 * Complex.sphericalMeasure s := by
    simp_rw [show ∀ p : ℝ × ℝ, (ψ ⁻¹' (st ⁻¹' s)).indicator (fun q ↦
        ENNReal.ofReal (Real.cos q.2)) p = ENNReal.ofReal (Real.cos p.2) *
      s.indicator 1 (st (ψ p)) from fun p ↦ by by_cases hp : st (ψ p) ∈ s <;> simp [hp]]
    calc (∫⁻ p in Ioo (-π) π ×ˢ Ioo (-π / 2) (π / 2),
          ENNReal.ofReal (Real.cos p.2) * s.indicator 1 (st (ψ p)))
        = ∫⁻ θ in Ioo (-π) π, ∫⁻ φ in Ioo (-π / 2) (π / 2), ENNReal.ofReal (Real.cos φ) *
            s.indicator 1 (Complex.polarCoord.symm (latToRadius φ, θ)) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
            lintegral_prod _ hF_meas.aemeasurable]
          exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ setLIntegral_congr_fun
            measurableSet_Ioo fun φ _ ↦ by simp only [st, ψ, stereographicProj_sphereParam]
      _ = ∫⁻ θ in Ioo (-π) π, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
            (ENNReal.ofReal (4 / (1 + r ^ 2) ^ 2) *
              s.indicator 1 (Complex.polarCoord.symm (r, θ))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
          rw [← latToRadius_image, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
            (fun φ hφ ↦ (hasDerivAt_latToRadius hφ).hasDerivWithinAt) latToRadius_injOn]
          refine setLIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ ?_
          have hden : 0 < 1 - Real.sin φ := sub_pos.mpr (sin_lt_one_of_mem_Ioo hφ)
          have hr := div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩) hden
          have h1 : 1 + latToRadius φ ^ 2 = 2 / (1 - Real.sin φ) := by
            have := Real.sin_sq_add_cos_sq φ; dsimp [latToRadius]
            field_simp [hden.ne']; linarith
          have hlat : 0 ≤ latToRadius φ := hr.le
          rw [abs_of_pos (inv_pos.mpr hden), ← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (inv_pos.mpr hden).le,
            ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr hden).le hlat)]
          congr 2; rw [show Real.cos φ = (4 * latToRadius φ / (1 + latToRadius φ ^ 2) ^ 2) *
            (1 - Real.sin φ)⁻¹ by rw [h1]; dsimp [latToRadius]; field_simp [hden.ne']; ring]; ring
      _ = ENNReal.ofReal 4 * Complex.sphericalMeasure s := by
          have hm4 : Measurable (fun z : ℂ ↦ Complex.sphericalDensity z * s.indicator 1 z) :=
            Complex.measurable_sphericalDensity.mul (measurable_one.indicator hs)
          rw [← lintegral_prod_symm _ hG_meas.aemeasurable, Measure.prod_restrict,
            ← Measure.volume_eq_prod, Complex.sphericalMeasure_def, withDensity_apply _ hs,
            ← lintegral_indicator hs, show (fun z ↦ s.indicator Complex.sphericalDensity z) =
              fun z ↦ Complex.sphericalDensity z * s.indicator 1 z from funext fun z ↦ by
                by_cases hz : z ∈ s <;> simp [hz],
            ← lintegral_const_mul _ hm4, ← Complex.lintegral_comp_polarCoord_symm,
            _root_.polarCoord_target]
          refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp ↦ ?_
          rw [smul_eq_mul]; congr 1; rw [← mul_assoc (ENNReal.ofReal 4)]; congr 1
          rw [Complex.sphericalDensity_def, Complex.sphericalDensityReal_def,
            Complex.norm_polarCoord_symm, abs_of_pos hp.1, Real.rpow_neg (by positivity),
            Real.rpow_two, ← ENNReal.ofReal_mul (by norm_num)]; congr 1
  rw [hmain, complexCauchyMeasure_apply, ENNReal.ofReal_mul (by norm_num),
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
    mul_left_comm (ENNReal.ofReal π)⁻¹, ← mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) ENNReal.ofReal_ne_top, one_mul]

private lemma uniformSphereMeasure_northPole_eq_zero :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      {⟨WithLp.toLp 2 ![0, 0, 1], Complex.northPole_mem_sphere⟩} = 0 := by
  let north : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    ⟨WithLp.toLp 2 ![0, 0, 1], Complex.northPole_mem_sphere⟩
  have hm := PaperLib.SphericalHarmonic.continuous_sphereParamSphere.measurable
    (measurableSet_singleton north)
  rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul,
    ← PaperLib.SphericalHarmonic.map_sphereParamSphere_eq_toSphere,
    Measure.map_apply PaperLib.SphericalHarmonic.continuous_sphereParamSphere.measurable
      (measurableSet_singleton north),
    PaperLib.SphericalHarmonic.sphereParamMeasure_apply hm]
  suffices (fun p : ℝ × ℝ ↦ PaperLib.SphericalHarmonic.sphereParamSphere p.1 p.2) ⁻¹' {north} ∩
      (Ioo (-π) π ×ˢ Ioo (-π / 2) (π / 2)) = ∅ by
    rw [this, setLIntegral_empty, mul_zero]
  ext ⟨θ, φ⟩; simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod,
    mem_empty_iff_false, iff_false]
  rintro ⟨hne, _, hφ⟩
  have h2 := congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
    (x : EuclideanSpace ℝ (Fin 3)) 2) hne
  simp only [north, PaperLib.SphericalHarmonic.coe_sphereParamSphere,
    PaperLib.SphericalHarmonic.sphereParam_two] at h2
  exact (sin_lt_one_of_mem_Ioo hφ).ne h2

/-- `Complex.riemannSphereEquiv` pushes the uniform sphere measure on $S^2$ forward to
`ProbabilityTheory.complexCauchyMeasure` embedded into `OnePoint ℂ`. -/
theorem map_riemannSphereEquiv_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        Complex.riemannSphereEquiv =
      complexCauchyMeasure.map (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
  let st : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ :=
    fun x ↦ Complex.stereographicProj (WithLp.ofLp (x : EuclideanSpace ℝ (Fin 3)))
  have hae : Complex.riemannSphereEquiv =ᵐ[
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))]
      fun x ↦ (st x : OnePoint ℂ) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun x hx ↦ by
      by_contra hne
      exact hx (Complex.riemannSphereEquiv_of_ne hne)) uniformSphereMeasure_northPole_eq_zero
  rw [Measure.map_congr hae, show (fun x ↦ (st x : OnePoint ℂ)) = OnePoint.some ∘ st from rfl,
    ← Measure.map_map OnePoint.continuous_coe.measurable measurable_stereographicProj_sphere,
    map_stereographicProj_uniformSphereMeasure]

/-- `OnePoint.homeomorphSphere.symm` pushes the uniform sphere measure on $S^2$ forward to
`ProbabilityTheory.complexCauchyMeasure` embedded into `OnePoint ℂ`. -/
theorem map_homeomorphSphere_symm_uniformSphereMeasure :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        OnePoint.homeomorphSphere.symm =
      complexCauchyMeasure.map (fun z : ℂ ↦ (z : OnePoint ℂ)) := by
  have hstar_meas : Measurable (OnePoint.map (star : ℂ → ℂ)) := by
    rw [show OnePoint.map (star : ℂ → ℂ) =
        Complex.riemannSphereEquiv ∘ OnePoint.homeomorphSphere from by
      ext u; simp [Complex.riemannSphereEquiv_apply]]
    exact (Complex.riemannSphereEquiv.continuous.comp
      OnePoint.homeomorphSphere.continuous).measurable
  have hsymm : (OnePoint.homeomorphSphere.symm :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → OnePoint ℂ) =
      OnePoint.map (star : ℂ → ℂ) ∘ Complex.riemannSphereEquiv := by
    ext x; simp only [Function.comp_apply, Complex.riemannSphereEquiv_apply]
    induction OnePoint.homeomorphSphere.symm x using OnePoint.rec with
    | infty => rfl | coe z => simp [OnePoint.map_some]
  rw [hsymm, ← Measure.map_map hstar_meas Complex.riemannSphereEquiv.continuous.measurable,
    map_riemannSphereEquiv_uniformSphereMeasure,
    Measure.map_map hstar_meas OnePoint.continuous_coe.measurable,
    show OnePoint.map (star : ℂ → ℂ) ∘ (fun z : ℂ ↦ (z : OnePoint ℂ)) =
        (fun z : ℂ ↦ (z : OnePoint ℂ)) ∘ (star : ℂ → ℂ) from by ext z; simp [OnePoint.map_some],
    ← Measure.map_map OnePoint.continuous_coe.measurable continuous_star.measurable,
    map_conj_complexCauchyMeasure]

/-! ### Ratio of independent standard complex Gaussians -/

private noncomputable def complexGaussianDensity (z : ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(‖z‖ ^ 2)))

private lemma measurable_complexGaussianDensity : Measurable complexGaussianDensity := by
  unfold complexGaussianDensity; fun_prop

private lemma norm_sq_inv_sqrt_one_add (w : ℂ) :
    ‖(((Real.sqrt (1 + ‖w‖ ^ 2))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
    Real.sq_sqrt (by positivity)]

private lemma standardComplexGaussian_eq_withDensity :
    standardComplexGaussian = volume.withDensity complexGaussianDensity := by
  rw [standardComplexGaussian_eq_map_gaussianReal_prod,
    show (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) =
      Complex.measurableEquivRealProd.symm from funext fun p ↦ by apply Complex.ext <;> simp,
    gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
    prod_withDensity (measurable_gaussianPDF 0 (1 / 2)) (measurable_gaussianPDF 0 (1 / 2)),
    MeasurableEquiv.map_withDensity Complex.measurableEquivRealProd.symm (volume.prod volume),
    show (volume.prod volume).map Complex.measurableEquivRealProd.symm =
        (volume : Measure ℂ) from by
      rw [← Measure.volume_eq_prod]
      exact Complex.volume_preserving_equiv_real_prod.symm.map_eq]
  congr 1; ext z
  simp only [Complex.measurableEquivRealProd.symm_symm, Complex.measurableEquivRealProd_apply,
    gaussianPDF_def, gaussianPDFReal_def, sub_zero, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_ofNat, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring,
    show (2 : ℝ) * (1 / 2) = 1 by ring, div_one, complexGaussianDensity]
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
  rw [norm_sq_eq z, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le,
    ← Real.exp_add]; ring_nf

private lemma standardComplexGaussian_singleton (z : ℂ) : standardComplexGaussian {z} = 0 := by
  rw [standardComplexGaussian_eq_withDensity, withDensity_apply _ (measurableSet_singleton z),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

private lemma lintegral_complex_mul_left {a : ℂ} (ha : a ≠ 0) (F : ℂ → ℝ≥0∞) :
    (∫⁻ z : ℂ, F z) = ∫⁻ u : ℂ, ENNReal.ofReal (‖a‖ ^ 2) * F (a * u) := by
  rw [← setLIntegral_univ, ← show (fun u : ℂ ↦ a * u) '' Set.univ = Set.univ from by
      ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨a⁻¹ * z, trivial, by simp [ha]⟩⟩,
    TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
      (fun u _ ↦ differentiableAt_id.const_mul a) MeasurableSet.univ
      (fun _ _ _ _ h ↦ mul_left_cancel₀ ha h) F, setLIntegral_univ]
  exact lintegral_congr fun u ↦ by rw [show deriv (fun v : ℂ ↦ a * v) u = a by simp,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg a)]

/-- The ratio $Z_1 / Z_2$ of two independent standard complex Gaussian random variables has law
`ProbabilityTheory.complexCauchyMeasure`. -/
theorem map_div_standardComplexGaussian_prod :
    (standardComplexGaussian.prod standardComplexGaussian).map
        (fun p : ℂ × ℂ ↦ p.1 / p.2) =
      complexCauchyMeasure := by
  have hdiv_meas : Measurable (fun p : ℂ × ℂ ↦ p.1 / p.2) := by fun_prop
  ext s hs
  rw [Measure.map_apply hdiv_meas hs, Measure.prod_apply_symm (hdiv_meas hs)]
  change (∫⁻ z₂ : ℂ,
    standardComplexGaussian {z₁ : ℂ | z₁ / z₂ ∈ s} ∂standardComplexGaussian) = _
  have hinner (z₂ : ℂ) (hz₂ : z₂ ≠ 0) : standardComplexGaussian {z₁ : ℂ | z₁ / z₂ ∈ s} =
      ∫⁻ w in s, ENNReal.ofReal (‖z₂‖ ^ 2) * complexGaussianDensity (z₂ * w) := by
    have hs1 : MeasurableSet {z₁ : ℂ | z₁ / z₂ ∈ s} := (measurable_id.div_const z₂) hs
    rw [standardComplexGaussian_eq_withDensity, withDensity_apply _ hs1,
      ← lintegral_indicator hs1, show (fun z₁ : ℂ ↦ ({z₁ : ℂ | z₁ / z₂ ∈ s}).indicator
        complexGaussianDensity z₁) = fun z₁ ↦ complexGaussianDensity z₁ *
          s.indicator 1 (z₁ / z₂) from funext fun z₁ ↦ by by_cases h : z₁ / z₂ ∈ s <;> simp [h],
      lintegral_complex_mul_left hz₂, ← lintegral_indicator hs]
    refine lintegral_congr fun w ↦ ?_
    rw [mul_div_cancel_left₀ w hz₂]; by_cases hw : w ∈ s <;> simp [hw]
  have houter_ae : (fun z₂ : ℂ ↦ standardComplexGaussian {z₁ : ℂ | z₁ / z₂ ∈ s}) =ᵐ[
        standardComplexGaussian] fun z₂ : ℂ ↦
      ∫⁻ w in s, ENNReal.ofReal (‖z₂‖ ^ 2) * complexGaussianDensity (z₂ * w) := by
    rw [Filter.EventuallyEq, ae_iff]
    exact measure_mono_null (fun z₂ hz₂ ↦ by by_contra hne; exact hz₂ (hinner z₂ hne))
      (standardComplexGaussian_singleton 0)
  have hm_norm : Measurable (fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ 2)) := by fun_prop
  have hker_meas : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (‖p.1‖ ^ 2) *
      complexGaussianDensity (p.1 * p.2)) := by unfold complexGaussianDensity; fun_prop
  have hgauss_one : (∫⁻ u : ℂ, ENNReal.ofReal (‖u‖ ^ 2) * complexGaussianDensity u) = 1 := by
    have hnorm1 := (ofReal_integral_eq_lintegral_ofReal
      integrable_norm_sq_standardComplexGaussian (ae_of_all _ fun _ ↦ by positivity)).symm
    rw [integral_norm_sq_standardComplexGaussian, ENNReal.ofReal_one,
      standardComplexGaussian_eq_withDensity, lintegral_withDensity_eq_lintegral_mul volume
        measurable_complexGaussianDensity hm_norm] at hnorm1
    simpa only [Pi.mul_apply, mul_comm] using hnorm1
  have hinner_w (w : ℂ) : (∫⁻ z₂ : ℂ, complexGaussianDensity z₂ *
      (ENNReal.ofReal (‖z₂‖ ^ 2) * complexGaussianDensity (z₂ * w))) =
        complexCauchyDensity w := by
    let c : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    let a : ℂ := ((c⁻¹ : ℝ) : ℂ)
    have ha2 : ‖a‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := norm_sq_inv_sqrt_one_add w
    have hm_ug : Measurable fun u : ℂ ↦ ENNReal.ofReal (‖u‖ ^ 2) * complexGaussianDensity u :=
      hm_norm.mul measurable_complexGaussianDensity
    rw [lintegral_complex_mul_left (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne')),
      show (∫⁻ u : ℂ, ENNReal.ofReal (‖a‖ ^ 2) * (complexGaussianDensity (a * u) *
          (ENNReal.ofReal (‖a * u‖ ^ 2) * complexGaussianDensity (a * u * w)))) =
        ∫⁻ u : ℂ, complexCauchyDensity w * (ENNReal.ofReal (‖u‖ ^ 2) *
          complexGaussianDensity u) from lintegral_congr fun u ↦ by
        have hau : ‖a * u‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ * ‖u‖ ^ 2 := by rw [norm_mul, mul_pow, ha2]
        have hauw : ‖a * u * w‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ * ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [norm_mul, mul_pow, hau]; ring
        simp only [complexCauchyDensity_apply, complexGaussianDensity]
        iterate 5 rw [← ENNReal.ofReal_mul (by positivity)]
        have hexp : -(‖u‖ ^ 2) = -((1 + ‖w‖ ^ 2)⁻¹ * ‖u‖ ^ 2) +
            -((1 + ‖w‖ ^ 2)⁻¹ * ‖w‖ ^ 2 * ‖u‖ ^ 2) := by
          have hpos : 1 + ‖w‖ ^ 2 ≠ 0 := by positivity
          field_simp [hpos]; ring
        congr 1; rw [ha2, hau, hauw, hexp, Real.exp_add, mul_inv, ← inv_pow]; ring,
      lintegral_const_mul _ hm_ug, hgauss_one, mul_one]
  rw [lintegral_congr_ae houter_ae, standardComplexGaussian_eq_withDensity,
    lintegral_withDensity_eq_lintegral_mul volume measurable_complexGaussianDensity
      (hker_meas.lintegral_prod_right' (ν := volume.restrict s))]
  simp_rw [Pi.mul_apply]
  rw [lintegral_congr fun z₂ ↦ (lintegral_const_mul' (μ := volume.restrict s)
        (complexGaussianDensity z₂) _ ENNReal.ofReal_lt_top.ne).symm,
    show (∫⁻ z₂ : ℂ, ∫⁻ w in s, complexGaussianDensity z₂ *
          (ENNReal.ofReal (‖z₂‖ ^ 2) * complexGaussianDensity (z₂ * w))) =
        ∫⁻ w in s, ∫⁻ z₂ : ℂ, complexGaussianDensity z₂ *
          (ENNReal.ofReal (‖z₂‖ ^ 2) * complexGaussianDensity (z₂ * w)) from
      lintegral_lintegral_swap ((measurable_complexGaussianDensity.comp measurable_fst).mul
        hker_meas).aemeasurable,
    setLIntegral_congr_fun hs fun w _ ↦ hinner_w w,
    complexCauchyMeasure_eq_withDensity, withDensity_apply _ hs]

/-- If `Z₁` and `Z₂` are independent random variables with law
`ProbabilityTheory.standardComplexGaussian`, then their ratio `Z₁ / Z₂` has law
`ProbabilityTheory.complexCauchyMeasure`. -/
theorem HasLaw.div_standardComplexGaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Z₁ Z₂ : Ω → ℂ} (hZ₁ : HasLaw Z₁ standardComplexGaussian P)
    (hZ₂ : HasLaw Z₂ standardComplexGaussian P) (hIndep : IndepFun Z₁ Z₂ P) :
    HasLaw (fun ω ↦ Z₁ ω / Z₂ ω) complexCauchyMeasure P :=
  (HasLaw.mk (by fun_prop) map_div_standardComplexGaussian_prod).fun_comp
    (hIndep.hasLaw_prod hZ₁ hZ₂)

/-! ### Radial chordal $L^q$ regularity and exact expectation -/

private lemma sphericalMeasure_singleton (z : ℂ) : Complex.sphericalMeasure {z} = 0 := by
  rw [Complex.sphericalMeasure_def, withDensity_apply _ (measurableSet_singleton z),
    Measure.restrict_singleton, measure_singleton, zero_smul, lintegral_zero_measure]

private lemma complexCauchyMeasure_singleton (z : ℂ) : complexCauchyMeasure {z} = 0 := by
  rw [complexCauchyMeasure_apply, sphericalMeasure_singleton, mul_zero]

/-- For every finite exponent $q \neq \infty$, $z \mapsto \log d_{\chi}(z, u)$ belongs to
$L^q(\mathrm{complexCauchyMeasure})$ uniformly in $u \in \widehat{\mathbb{C}}$. -/
theorem memLp_log_chordalDist_complexCauchyMeasure (u : OnePoint ℂ) {q : ℝ≥0∞} (hq : q ≠ ⊤) :
    MemLp (fun z : ℂ ↦ Real.log (Complex.onePointChordalDist z u)) q complexCauchyMeasure := by
  have hm : Measurable (fun z : ℂ ↦ Real.log (Complex.onePointChordalDist z u)) :=
    (Complex.measurable_chordalDist_coe u).log
  by_cases hq0 : q = 0
  · subst hq0; exact memLp_zero_iff_aestronglyMeasurable.mpr hm.aestronglyMeasurable
  · have hp : 0 < q.toReal := ENNReal.toReal_pos hq0 hq
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hq0 hq hm.aestronglyMeasurable]
    let p : ℝ := q.toReal
    have hae : ∀ᵐ z : ℂ ∂Complex.sphericalMeasure,
        0 < Complex.onePointChordalDist z u ∧ Complex.onePointChordalDist z u ≤ 1 := by
      induction u using OnePoint.rec with
      | infty => exact ae_of_all _ fun z ↦
          ⟨Complex.chordalDist_infty_pos z, Complex.onePointChordalDist_le_one _ _⟩
      | coe w => exact ae_iff.mpr (measure_mono_null (t := {w}) (fun z hz ↦ by
          by_contra hne
          exact hz ⟨Complex.chordalDist_pos_of_ne hne, Complex.onePointChordalDist_le_one _ _⟩)
          (sphericalMeasure_singleton w))
    have hlog_le {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
        |Real.log s| ^ p ≤ p ^ p * s ^ (-1 : ℝ) := by
      have h1 : |Real.log s| ≤ p * s ^ (-p⁻¹) := by
        rw [abs_of_nonpos (Real.log_nonpos hs0.le hs1), show -Real.log s = p * Real.log
          (s ^ (-p⁻¹)) by rw [Real.log_rpow hs0, ← mul_assoc, mul_neg, mul_inv_cancel₀ hp.ne',
            neg_one_mul]]
        exact mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos
          (by positivity)).trans (by linarith)) hp.le
      calc |Real.log s| ^ p ≤ (p * s ^ (-p⁻¹)) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
        _ = p ^ p * s ^ (-1 : ℝ) := by rw [Real.mul_rpow hp.le (by positivity),
            ← Real.rpow_mul hs0.le, neg_mul, inv_mul_cancel₀ hp.ne']
    let ind : ℂ → ℝ≥0∞ := ({z : ℂ | 0 < Complex.onePointChordalDist z u ∧
      Complex.onePointChordalDist z u ≤ 1}).indicator
        fun z ↦ ENNReal.ofReal (Complex.onePointChordalDist z u ^ (-1 : ℝ))
    have hmono : (∫⁻ z : ℂ,
      ‖Real.log (Complex.onePointChordalDist z u)‖ₑ ^ p ∂complexCauchyMeasure) ≤
        ENNReal.ofReal (p ^ p) * (ENNReal.ofReal Real.pi)⁻¹ *
          ∫⁻ z : ℂ, ind z ∂Complex.sphericalMeasure := by
      rw [complexCauchyMeasure_def, lintegral_smul_measure, smul_eq_mul,
        mul_comm (ENNReal.ofReal (p ^ p)), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_; filter_upwards [hae] with z hz
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,
        show ind z = ENNReal.ofReal (Complex.onePointChordalDist z u ^ (-1 : ℝ)) from
          indicator_of_mem hz _, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hlog_le hz.1 hz.2)
    refine hmono.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (by simp [Real.pi_pos])) ((Complex.spherical_annulus_bound_pos u zero_le_one
        (by norm_num)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ENNReal.ofReal_lt_top)))

/-- $z \mapsto \log d_{\chi}(z, u)$ is integrable under `ProbabilityTheory.complexCauchyMeasure`
for every $u \in \widehat{\mathbb{C}}$. -/
theorem integrable_log_chordalDist_complexCauchyMeasure (u : OnePoint ℂ) :
    Integrable (fun z : ℂ ↦ Real.log (Complex.onePointChordalDist z u)) complexCauchyMeasure :=
  memLp_one_iff_integrable.mp
    (memLp_log_chordalDist_complexCauchyMeasure u ENNReal.one_ne_top)

private lemma integral_log_chordalDist_zero :
    ∫ z : ℂ, Real.log (Complex.onePointChordalDist z ((0 : ℂ) : OnePoint ℂ))
      ∂complexCauchyMeasure = -(1 / 2 : ℝ) := by
  let g : ℝ → ℝ := fun r ↦
    (Real.pi * (1 + r ^ 2) ^ 2)⁻¹ * Real.log (r / Real.sqrt (1 + r ^ 2))
  have hdens (z : ℂ) : (complexCauchyDensity z).toReal = (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    rw [complexCauchyDensity_apply, ENNReal.toReal_ofReal (by positivity)]
  have hint_r : IntegrableOn (fun r : ℝ ↦ r * g r) (Ioi 0) := by
    have hint := integrable_log_chordalDist_complexCauchyMeasure ((0 : ℂ) : OnePoint ℂ)
    rw [complexCauchyMeasure_eq_withDensity, integrable_withDensity_iff_integrable_smul'
      measurable_complexCauchyDensity (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
    simpa only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul] using
      (integrable_fun_norm_addHaar (volume : Measure ℂ) (f := g)).mp (hint.congr (ae_of_all _
        fun z ↦ by simp only [smul_eq_mul, hdens, Complex.chordalDist_coe_zero, g]))
  let v : ℝ → ℝ := fun r ↦ r ^ 2 / (1 + r ^ 2)
  let F : ℝ → ℝ := fun r ↦ (4 * Real.pi)⁻¹ * (v r * Real.log (v r) - v r)
  have hv_cont : Continuous v :=
    (continuous_pow 2).div (continuous_const.add (continuous_pow 2)) (fun _ ↦ by positivity)
  have hF_cont : Continuous F :=
    continuous_const.mul ((Real.continuous_mul_log.comp hv_cont).sub hv_cont)
  have hderiv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt F (r * g r) r := fun r (hr : 0 < r) ↦ by
    have hv_pos : 0 < v r := by dsimp [v]; positivity
    have hv_deriv : HasDerivAt v (2 * r / (1 + r ^ 2) ^ 2) r := by
      refine ((hasDerivAt_pow 2 r).div (by simpa using (hasDerivAt_pow 2 r).const_add 1)
        (by positivity)).congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    have hmul_deriv : HasDerivAt (fun t : ℝ ↦ t * Real.log t - t) (Real.log (v r)) (v r) := by
      refine (((hasDerivAt_id (v r)).mul (Real.hasDerivAt_log hv_pos.ne')).sub
        (hasDerivAt_id (v r))).congr_deriv ?_
      simp [hv_pos.ne']
    refine ((hmul_deriv.comp r hv_deriv).const_mul (4 * Real.pi)⁻¹).congr_deriv ?_
    rw [show v r = (r / Real.sqrt (1 + r ^ 2)) ^ 2 by
      dsimp [v]; rw [div_pow, Real.sq_sqrt (by positivity)], Real.log_pow, Nat.cast_ofNat]
    dsimp only [g]; field_simp [Real.pi_pos.ne']; norm_num
  have hlim : Tendsto F atTop (𝓝 (-(4 * Real.pi)⁻¹)) := by
    have hv_lim : Tendsto v atTop (𝓝 1) := by
      simpa [show v = fun r : ℝ ↦ 1 - (1 + r ^ 2)⁻¹ by ext r; dsimp [v]; field_simp; ring]
        using tendsto_const_nhds.sub (tendsto_atTop_add_const_left (atTop : Filter ℝ) 1
          (tendsto_pow_atTop two_ne_zero)).inv_tendsto_atTop
    simpa [F, Function.comp_def] using (((Real.continuous_mul_log.tendsto 1).sub
      (continuous_id.tendsto 1)).comp hv_lim).const_mul (4 * Real.pi)⁻¹
  rw [complexCauchyMeasure_eq_withDensity,
    integral_withDensity_eq_integral_toReal_smul measurable_complexCauchyDensity
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun z : ℂ ↦ (complexCauchyDensity z).toReal •
        Real.log (Complex.onePointChordalDist z ((0 : ℂ) : OnePoint ℂ))) = fun z : ℂ ↦ g ‖z‖
      from funext fun z ↦ by simp only [smul_eq_mul, hdens, Complex.chordalDist_coe_zero, g],
    integral_fun_norm_addHaar (volume : Measure ℂ) g]
  simp only [Complex.finrank_real_complex, Measure.real, Complex.volume_ball,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
    Nat.add_one_sub_one, pow_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hF_cont.continuousWithinAt hderiv hint_r hlim,
    show F 0 = 0 by simp [F, v], sub_zero]
  field_simp [Real.pi_pos.ne']; norm_num

/-- For every $u \in \widehat{\mathbb{C}}$, the expected log-chordal distance under
`ProbabilityTheory.complexCauchyMeasure` equals $-1 / 2$. -/
theorem integral_log_chordalDist_complexCauchyMeasure (u : OnePoint ℂ) :
    ∫ z : ℂ, Real.log (Complex.onePointChordalDist z u) ∂complexCauchyMeasure = -(1 / 2 : ℝ) := by
  induction u using OnePoint.rec with
  | infty =>
    have hae : (fun z : ℂ ↦ Real.log (Complex.onePointChordalDist z (∞ : OnePoint ℂ))) =ᵐ[
          complexCauchyMeasure]
        fun z : ℂ ↦ Real.log (Complex.onePointChordalDist (z⁻¹ : ℂ) ((0 : ℂ) : OnePoint ℂ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (fun z hz ↦ by
        by_contra hne
        exact hz (by rw [Complex.chordalDist_coe_inv_zero hne])) (complexCauchyMeasure_singleton 0)
    rw [integral_congr_ae hae, ← integral_map measurable_inv.aemeasurable
      ((Complex.measurable_chordalDist_coe _).log.aestronglyMeasurable),
      map_inv_complexCauchyMeasure, integral_log_chordalDist_zero]
  | coe w =>
    let c : ℝ := Real.sqrt (1 + ‖w‖ ^ 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    let a : ℂ := (c⁻¹ : ℝ); let b : ℂ := -a * w
    have ha2 : ‖a‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ := norm_sq_inv_sqrt_one_add w
    have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      rw [ha2, show ‖b‖ ^ 2 = (1 + ‖w‖ ^ 2)⁻¹ * ‖w‖ ^ 2 by
        dsimp [b]; rw [norm_mul, norm_neg, mul_pow, ha2]]; field_simp
    let f : ℂ → ℂ := fun z ↦ (a * z + b) / (-star b * z + star a)
    have hfw_den : -star b * w + star a ≠ 0 := by
      rw [show -star b * w + star a = a * (1 + (‖w‖ ^ 2 : ℂ)) by
        change -(starRingEnd ℂ (-a * w)) * w + starRingEnd ℂ a = a * (1 + (‖w‖ ^ 2 : ℂ))
        rw [map_mul, map_neg, show starRingEnd ℂ a = a by simp [a]]
        simp only [neg_mul, neg_neg, mul_assoc, mul_comm (starRingEnd ℂ w) w,
          Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]; ring]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hc_pos.ne'))
        (by exact_mod_cast (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2).ne')
    have hae : (fun z : ℂ ↦ Real.log (Complex.onePointChordalDist z (w : OnePoint ℂ))) =ᵐ[
          complexCauchyMeasure]
        fun z : ℂ ↦ Real.log (Complex.onePointChordalDist (f z) ((0 : ℂ) : OnePoint ℂ)) := by
      rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (show _ ⊆ ({z : ℂ | -star b * z + star a ≠ 0}ᶜ) from
        fun z hz ↦ (mem_compl_iff _ _).mpr fun hmem ↦ hz ?_)
        (by rw [complexCauchyMeasure_eq_withDensity]
            exact withDensity_absolutelyContinuous _ _ (volume_compl_affine_ne_zero
              (-star b) (star a) (Or.inr (star_ne_zero.mpr (Complex.ofReal_ne_zero.mpr
                (inv_ne_zero hc_pos.ne'))))))
      rw [show (0 : ℂ) = f w from by
        dsimp [f, b]; rw [show a * w + -a * w = 0 by ring, zero_div],
        Complex.chordalDist_moebius_su2 hab hmem hfw_den]
    rw [integral_congr_ae hae, ← integral_map (by fun_prop : Measurable f).aemeasurable
      ((Complex.measurable_chordalDist_coe _).log.aestronglyMeasurable),
      map_su2_moebius_complexCauchyMeasure hab, integral_log_chordalDist_zero]

end ProbabilityTheory
