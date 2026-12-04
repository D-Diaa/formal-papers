module

public import PaperLib.Analysis.Complex.PlanarPolar.Deriv
public import PaperLib.Analysis.Quasiconformal.AnnulusModulus

import PaperLib.Analysis.Quasiconformal.BeltramiVariational
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Polar Annulus Integration, Change of Variables, and Radial FTC

Polar-coordinate integration on concentric planar annuli `Complex.openAnnulusZero` and
`Complex.closedAnnulusZero` with angular domain `(0, 2π)`, planar Jacobian change-of-variables
formulas bridged to `Complex.complexJacobian`, and the radial Fundamental Theorem of Calculus along
rays and over annuli in terms of `PaperLib.Complex.radialNormDeriv` and
`PaperLib.Complex.polarNormalDeriv`.

## Main results

- **Sphere nullness & annulus measure**: `PaperLib.Complex.volume_sphere_eq_zero`,
  `PaperLib.Complex.openAnnulusZero_ae_eq_closedAnnulusZero`,
  `PaperLib.Complex.setLIntegral_closedAnnulusZero_eq_openAnnulusZero`,
  `PaperLib.Complex.integrableOn_closedAnnulusZero_iff_openAnnulusZero`,
  `PaperLib.Complex.setIntegral_closedAnnulusZero_eq_openAnnulusZero`,
  `PaperLib.Complex.volume_openAnnulusZero`, `PaperLib.Complex.volume_real_openAnnulusZero`,
  `PaperLib.Complex.volume_closedAnnulusZero`, `PaperLib.Complex.volume_real_closedAnnulusZero`.
- **Polar Fubini on `(0, 2π)` & slice integrability**:
  `PaperLib.Complex.setLIntegral_openAnnulusZero_eq_lintegral_polar`,
  `PaperLib.Complex.setLIntegral_openAnnulusZero_eq_lintegral_polar_of_aemeasurable`,
  `PaperLib.Complex.integrableOn_openAnnulusZero_iff_polar`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_eq_integral_polar`,
  `PaperLib.Complex.ae_integrableOn_circle_of_integrableOn_openAnnulusZero`,
  `PaperLib.Complex.ae_intervalIntegrable_circle_of_integrableOn_openAnnulusZero`,
  `PaperLib.Complex.ae_integrableOn_ray_of_integrableOn_openAnnulusZero`,
  `PaperLib.Complex.ae_intervalIntegrable_ray_of_integrableOn_openAnnulusZero`,
  `PaperLib.Complex.integrableOn_openAnnulusZero_radial_iff`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_radial`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_radial_of_continuousOn`.
- **Jacobian determinant & change of variables on open annuli**:
  `PaperLib.Complex.det_fderiv_real_eq_complexJacobian`,
  `PaperLib.Complex.setLIntegral_openAnnulusZero_comp_mul_complexJacobian`,
  `PaperLib.Complex.integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_comp_mul_complexJacobian`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_complexJacobian`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_complexJacobian_pos`,
  `PaperLib.Complex.exists_complexJacobian_pos_of_bijOn_openAnnulusZero`.
- **Radial FTC on rays & annuli**:
  `PaperLib.Complex.intervalIntegrable_radialNormDeriv_of_polarNormalDeriv`,
  `PaperLib.Complex.integral_ray_radialNormDeriv_eq_of_mapsTo_closedAnnulusZero`,
  `PaperLib.Complex.integral_ray_radialNormDeriv_eq`,
  `PaperLib.Complex.integrableOn_openAnnulusZero_radialNormDeriv_div_norm`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_radialNormDeriv_div_norm`.

## References

- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised
  Edition, CRC Press, 2015, DOI `10.1201/b18333`.
- O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Springer, 1973,
  DOI `10.1007/978-3-642-65513-5`.
- J. Malý, D. Swanson, and W. Ziemer, *The co-area formula for Sobolev mappings*,
  *Trans. Amer. Math. Soc.* 355 (2003), no. 2, 477–492, DOI `10.1090/s0002-9947-02-03091-x`.
- T. Iwaniec, P. Koskela, and J. Onninen, *Mappings of finite distortion: Monotonicity and
  continuity*, *Invent. Math.* 144 (2001), 507–531, DOI `10.1007/s002220100130`.
-/

public section

open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate ENNReal NNReal Real Topology

namespace PaperLib.Complex

/-! ### 1. Sphere nullness and concentric annulus measure -/

section AnnulusMeasure

/-- Every metric circle (sphere) in `ℂ` has planar Lebesgue measure zero. -/
theorem volume_sphere_eq_zero (c : ℂ) (r : ℝ) : volume (Metric.sphere c r) = 0 :=
  Measure.addHaar_sphere volume c r

/-- For any radii `r₁, r₂ : ℝ`, the concentric open and closed annuli `openAnnulusZero r₁ r₂` and
`closedAnnulusZero r₁ r₂` agree almost everywhere with respect to planar Lebesgue measure. -/
theorem openAnnulusZero_ae_eq_closedAnnulusZero (r₁ r₂ : ℝ) :
    (openAnnulusZero r₁ r₂ : Set ℂ) =ᵐ[volume] closedAnnulusZero r₁ r₂ := by
  rw [ae_eq_set]
  refine ⟨(sdiff_eq_empty.mpr (openAnnulusZero_subset_closedAnnulusZero r₁ r₂)) ▸ measure_empty,
    measure_mono_null (fun z ⟨hz_cl, hz_op⟩ ↦ ?_)
      (le_antisymm ((measure_union_le (sphere (0 : ℂ) r₁) (sphere (0 : ℂ) r₂)).trans_eq
        (by simp [volume_sphere_eq_zero])) bot_le)⟩
  rw [mem_closedAnnulusZero_iff] at hz_cl
  rw [mem_openAnnulusZero_iff, not_and_or, not_lt, not_lt] at hz_op
  exact hz_op.elim (fun hle ↦ Or.inl (mem_sphere_zero_iff_norm.mpr (le_antisymm hle hz_cl.1)))
    fun hge ↦ Or.inr (mem_sphere_zero_iff_norm.mpr (le_antisymm hz_cl.2 hge))

/-- The concentric closed and open annuli of radii `r₁, r₂` have equal planar Lebesgue measure. -/
theorem volume_closedAnnulusZero_eq_openAnnulusZero (r₁ r₂ : ℝ) :
    volume (closedAnnulusZero r₁ r₂) = volume (openAnnulusZero r₁ r₂) :=
  measure_congr (openAnnulusZero_ae_eq_closedAnnulusZero r₁ r₂).symm

/-- Lower Lebesgue integrals over `closedAnnulusZero r₁ r₂` and `openAnnulusZero r₁ r₂` coincide. -/
theorem setLIntegral_closedAnnulusZero_eq_openAnnulusZero {r₁ r₂ : ℝ} (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in closedAnnulusZero r₁ r₂, g z = ∫⁻ z in openAnnulusZero r₁ r₂, g z :=
  setLIntegral_congr (openAnnulusZero_ae_eq_closedAnnulusZero r₁ r₂).symm

/-- Bochner integrability on `closedAnnulusZero r₁ r₂` is equivalent to Bochner integrability on
`openAnnulusZero r₁ r₂`. -/
theorem integrableOn_closedAnnulusZero_iff_openAnnulusZero {E : Type*} [NormedAddCommGroup E]
    {r₁ r₂ : ℝ} {g : ℂ → E} :
    IntegrableOn g (closedAnnulusZero r₁ r₂) ↔ IntegrableOn g (openAnnulusZero r₁ r₂) :=
  integrableOn_congr_set_ae (openAnnulusZero_ae_eq_closedAnnulusZero r₁ r₂).symm

/-- Bochner set integrals over `closedAnnulusZero r₁ r₂` and `openAnnulusZero r₁ r₂` coincide. -/
theorem setIntegral_closedAnnulusZero_eq_openAnnulusZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (g : ℂ → E) :
    ∫ z in closedAnnulusZero r₁ r₂, g z = ∫ z in openAnnulusZero r₁ r₂, g z :=
  setIntegral_congr_set (openAnnulusZero_ae_eq_closedAnnulusZero r₁ r₂).symm

/-- Every concentric open annulus `openAnnulusZero r₁ r₂` has finite planar Lebesgue measure. -/
theorem volume_openAnnulusZero_lt_top (r₁ r₂ : ℝ) : volume (openAnnulusZero r₁ r₂) < ⊤ :=
  (measure_mono fun _ hz ↦
    mem_ball_zero_iff.mpr (mem_openAnnulusZero_iff.mp hz).2).trans_lt measure_ball_lt_top

/-- Exact planar Lebesgue measure of `openAnnulusZero r₁ r₂` for `0 ≤ r₁ ≤ r₂`:
`volume (openAnnulusZero r₁ r₂) = ENNReal.ofReal (π * (r₂ ^ 2 - r₁ ^ 2))`. -/
theorem volume_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume (openAnnulusZero r₁ r₂) = ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) := by
  rcases hr.eq_or_lt with rfl | hlt
  · simp [openAnnulusZero_eq_empty_of_ge le_rfl]
  · have hr₂ : 0 ≤ r₂ := hr₁.trans hr
    rw [openAnnulusZero_eq_ball_sdiff_closedBall,
      measure_sdiff (closedBall_subset_ball hlt) measurableSet_closedBall.nullMeasurableSet
        measure_closedBall_lt_top.ne,
      Complex.volume_ball, Complex.volume_closedBall]
    have hball : ∀ r : ℝ, 0 ≤ r →
        ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal (Real.pi * r ^ 2) :=
      fun r h0 ↦ by
        rw [← ENNReal.ofReal_pow h0, ← NNReal.coe_real_pi, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (sq_nonneg r), mul_comm]
    rw [hball r₂ hr₂, hball r₁ hr₁,
      ← ENNReal.ofReal_sub _ (mul_nonneg Real.pi_pos.le (sq_nonneg r₁)), ← mul_sub]

/-- Real-valued planar Lebesgue measure of `openAnnulusZero r₁ r₂` for `0 ≤ r₁ ≤ r₂`. -/
theorem volume_real_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume.real (openAnnulusZero r₁ r₂) = Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  rw [Measure.real_def, volume_openAnnulusZero hr₁ hr, ENNReal.toReal_ofReal
    (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ hr₁ hr 2)))]

/-- Exact planar Lebesgue measure of `closedAnnulusZero r₁ r₂` for `0 ≤ r₁ ≤ r₂`. -/
theorem volume_closedAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume (closedAnnulusZero r₁ r₂) = ENNReal.ofReal (Real.pi * (r₂ ^ 2 - r₁ ^ 2)) :=
  (volume_closedAnnulusZero_eq_openAnnulusZero r₁ r₂).trans (volume_openAnnulusZero hr₁ hr)

/-- Real-valued planar Lebesgue measure of `closedAnnulusZero r₁ r₂` for `0 ≤ r₁ ≤ r₂`. -/
theorem volume_real_closedAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    volume.real (closedAnnulusZero r₁ r₂) = Real.pi * (r₂ ^ 2 - r₁ ^ 2) := by
  rw [Measure.real_def, volume_closedAnnulusZero hr₁ hr, ← volume_openAnnulusZero hr₁ hr,
    ← Measure.real_def, volume_real_openAnnulusZero hr₁ hr]

end AnnulusMeasure

/-! ### 2. Polar Fubini on `openAnnulusZero` with angular interval `(0, 2π)` -/

section PolarAnnulusFubini

private lemma polarCoord_symm_eq_ofReal_mul_exp (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = (p.1 : ℂ) * exp ((p.2 : ℂ) * I) := by
  rw [Complex.polarCoord_symm_apply, exp_mul_I, ofReal_cos, ofReal_sin]

private lemma norm_ofReal_mul_exp_of_nonneg {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = t := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht, norm_exp_ofReal_mul_I, mul_one]

private lemma injOn_realPolarCoord_symm_Ioi_prod_two_pi :
    InjOn _root_.polarCoord.symm (Ioi (0 : ℝ) ×ˢ Ioo 0 (2 * Real.pi)) := by
  rintro ⟨t₁, θ₁⟩ ⟨ht₁, hθ₁⟩ ⟨t₂, θ₂⟩ ⟨ht₂, hθ₂⟩ heq
  have hc : (t₁ : ℂ) * exp ((θ₁ : ℂ) * I) = (t₂ : ℂ) * exp ((θ₂ : ℂ) * I) := by
    have hm := congrArg measurableEquivRealProd.symm heq
    rwa [measurableEquivRealProd_symm_polarCoord_symm_apply,
      measurableEquivRealProd_symm_polarCoord_symm_apply, polarCoord_symm_eq_ofReal_mul_exp,
      polarCoord_symm_eq_ofReal_mul_exp] at hm
  have ht_eq : t₁ = t₂ := by
    have hn := congrArg norm hc
    rwa [norm_ofReal_mul_exp_of_nonneg (mem_Ioi.mp ht₁).le,
      norm_ofReal_mul_exp_of_nonneg (mem_Ioi.mp ht₂).le] at hn
  subst ht_eq
  have hexp : exp ((θ₁ : ℂ) * I) = exp ((θ₂ : ℂ) * I) :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr (mem_Ioi.mp ht₁).ne') hc
  have hdiv : exp (((θ₁ - θ₂ : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_sub, sub_mul, exp_sub, hexp, div_self (exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hdiv
  have hsub : θ₁ - θ₂ = n * (2 * Real.pi) := by
    have him := congrArg im hn
    simp only [mul_assoc, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_one, mul_zero, add_zero,
      intCast_re, intCast_im, zero_mul, re_ofNat, im_ofNat] at him
    linarith
  have hn_lt : (-1 : ℝ) < (n : ℝ) ∧ (n : ℝ) < 1 :=
    ⟨by nlinarith [Real.two_pi_pos, hθ₁.1, hθ₂.2, hsub],
      by nlinarith [Real.two_pi_pos, hθ₁.2, hθ₂.1, hsub]⟩
  have hn0 : n = 0 := by
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hn_lt.1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hn_lt.2
    omega
  ext
  · rfl
  · dsimp only; rw [hn0, Int.cast_zero, zero_mul] at hsub; linarith

private lemma injOn_realPolarCoord_symm_Ioo {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    InjOn _root_.polarCoord.symm (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) :=
  injOn_realPolarCoord_symm_Ioi_prod_two_pi.mono
    (prod_mono (fun _ ht ↦ hr₁.trans_lt ht.1) Subset.rfl)

private lemma polarCoord_symm_image_eq (S : Set (ℝ × ℝ)) :
    Complex.polarCoord.symm '' S =
      measurableEquivRealProd.symm '' (_root_.polarCoord.symm '' S) := by
  rw [← image_comp]
  exact image_congr fun p _ ↦ (measurableEquivRealProd_symm_polarCoord_symm_apply p).symm

private lemma image_polarCoord_symm_Ioo_ae_eq_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) :
    (Complex.polarCoord.symm '' (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) : Set ℂ) =ᵐ[volume]
      openAnnulusZero r₁ r₂ := by
  set S := Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  have hsub : Complex.polarCoord.symm '' S ⊆ openAnnulusZero r₁ r₂ := by
    rintro _ ⟨⟨t, θ⟩, ⟨ht, _⟩, rfl⟩
    rw [mem_openAnnulusZero_iff, polarCoord_symm_eq_ofReal_mul_exp,
      norm_ofReal_mul_exp_of_nonneg (hr₁.trans ht.1.le)]
    exact ht
  have hempty : (Complex.polarCoord.symm '' S) \ openAnnulusZero r₁ r₂ = ∅ :=
    sdiff_eq_empty.mpr hsub
  rw [ae_eq_set]
  refine ⟨hempty ▸ measure_empty,
    measure_mono_null (t := (LinearMap.ker imLm : Set ℂ)) (fun z ⟨hzA, hznot⟩ ↦ ?_) ?_⟩
  · rw [SetLike.mem_coe, LinearMap.mem_ker, imLm_coe]
    by_contra him; apply hznot; rw [mem_openAnnulusZero_iff] at hzA
    have harg_lt : (-z).arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr (by simp [him]))
    have harg_gt : -Real.pi < (-z).arg := Complex.neg_pi_lt_arg (-z)
    refine ⟨(‖z‖, (-z).arg + Real.pi), ⟨hzA, ⟨by linarith, by linarith⟩⟩, ?_⟩
    rw [polarCoord_symm_eq_ofReal_mul_exp]; dsimp only
    rw [ofReal_add, add_mul, exp_add, exp_pi_mul_I, ← mul_assoc, ← norm_neg z,
      norm_mul_exp_arg_mul_I (-z)]; ring
  · apply Measure.addHaar_submodule; intro htop
    have hI : imLm I = (0 : ℂ →ₗ[ℝ] ℝ) I := by rw [← LinearMap.ker_eq_top.mp htop]
    simp at hI

/-- Polar change of variables for the lower Lebesgue integral on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`)
over the product rectangle `Ioo r₁ r₂ ×ˢ Ioo 0 (2 * π)`, valid for any `g : ℂ → ℝ≥0∞`. -/
theorem setLIntegral_openAnnulusZero_eq_lintegral_polar_prod {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (g : ℂ → ℝ≥0∞) :
    ∫⁻ z in openAnnulusZero r₁ r₂, g z =
      ∫⁻ p in Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi),
        ENNReal.ofReal p.1 * g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)) := by
  set S := Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hmp := volume_preserving_equiv_real_prod.symm.restrict_image_emb
    measurableEquivRealProd.symm.measurableEmbedding (_root_.polarCoord.symm '' S)
  rw [← setLIntegral_congr (image_polarCoord_symm_Ioo_ae_eq_openAnnulusZero hr₁),
    polarCoord_symm_image_eq S,
    ← hmp.lintegral_comp_emb measurableEquivRealProd.symm.measurableEmbedding,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (injOn_realPolarCoord_symm_Ioo hr₁)]
  refine setLIntegral_congr_fun hS_meas fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos (hr₁.trans_lt hp.1.1),
    measurableEquivRealProd_symm_polarCoord_symm_apply, polarCoord_symm_eq_ofReal_mul_exp]

/-- Iterated polar Fubini for the lower Lebesgue integral on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`)
with angular interval `(0, 2π)` under `AEMeasurable g (volume.restrict (openAnnulusZero r₁ r₂))`. -/
theorem setLIntegral_openAnnulusZero_eq_lintegral_polar_of_aemeasurable {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (openAnnulusZero r₁ r₂))) :
    ∫⁻ z in openAnnulusZero r₁ r₂, g z =
      ∫⁻ t in Ioo r₁ r₂, ENNReal.ofReal t *
        ∫⁻ θ in Ioo 0 (2 * Real.pi), g ((t : ℂ) * exp ((θ : ℂ) * I)) := by
  obtain ⟨g₀, hg₀_meas, hgg₀⟩ := hg
  set P : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)
  have hP_meas : Measurable P :=
    (Complex.measurable_ofReal.comp measurable_fst).mul (Continuous.measurable (by fun_prop))
  have hprod_meas : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g₀ (P p) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul (hg₀_meas.comp hP_meas)
  obtain ⟨M, hNM, hM_meas, hM_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hgg₀)
  have hgg₀_polar : (fun p : ℝ × ℝ ↦ g (P p)) =ᵐ[volume.restrict
      (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi))] fun p : ℝ × ℝ ↦ g₀ (P p) := by
    have h0 : ∫⁻ z in openAnnulusZero r₁ r₂, M.indicator (1 : ℂ → ℝ≥0∞) z = 0 := by
      rw [lintegral_indicator_one hM_meas]; exact hM_zero
    rw [setLIntegral_openAnnulusZero_eq_lintegral_polar_prod hr₁] at h0
    have hind_meas : Measurable fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * M.indicator (1 : ℂ → ℝ≥0∞) (P p) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        ((measurable_one.indicator hM_meas).comp hP_meas)
    filter_upwards [(lintegral_eq_zero_iff hind_meas).mp h0,
      ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hm
    by_contra hne
    have hpos : 0 < p.1 := hr₁.trans_lt hm.1.1
    change ENNReal.ofReal p.1 * M.indicator (1 : ℂ → ℝ≥0∞) (P p) = 0 at hp
    rw [indicator_of_mem (hNM hne), Pi.one_apply, mul_one, ENNReal.ofReal_eq_zero] at hp
    linarith
  rw [setLIntegral_openAnnulusZero_eq_lintegral_polar_prod hr₁ g,
    lintegral_congr_ae (hgg₀_polar.mono fun p (hp : g (P p) = g₀ (P p)) ↦
      congrArg (ENNReal.ofReal p.1 * ·) hp),
    Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod _ hprod_meas.aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hgg₀_polar
  exact lintegral_congr_ae ((Measure.ae_ae_of_ae_prod hgg₀_polar).mono fun t ht ↦
    congrArg _ (lintegral_congr_ae (ht.mono fun θ (hθ : g (P (t, θ)) = g₀ (P (t, θ))) ↦ hθ.symm)))

/-- Iterated polar Fubini for the lower Lebesgue integral on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`)
with angular interval `(0, 2π)` for measurable `g : ℂ → ℝ≥0∞`. -/
theorem setLIntegral_openAnnulusZero_eq_lintegral_polar {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in openAnnulusZero r₁ r₂, g z =
      ∫⁻ t in Ioo r₁ r₂, ENNReal.ofReal t *
        ∫⁻ θ in Ioo 0 (2 * Real.pi), g ((t : ℂ) * exp ((θ : ℂ) * I)) :=
  setLIntegral_openAnnulusZero_eq_lintegral_polar_of_aemeasurable hr₁ hg.aemeasurable

/-- Polar-coordinate characterization of `IntegrableOn` on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`) with
angular domain `Ioo 0 (2 * π)`. -/
theorem integrableOn_openAnnulusZero_iff_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {g : ℂ → E} :
    IntegrableOn g (openAnnulusZero r₁ r₂) ↔
      IntegrableOn
        (fun p : ℝ × ℝ ↦ p.1 • g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
        (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) := by
  set S := Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hmp := volume_preserving_equiv_real_prod.symm.restrict_image_emb
    measurableEquivRealProd.symm.measurableEmbedding (_root_.polarCoord.symm '' S)
  rw [← integrableOn_congr_set_ae (image_polarCoord_symm_Ioo_ae_eq_openAnnulusZero hr₁),
    polarCoord_symm_image_eq S, IntegrableOn,
    ← hmp.integrable_comp_emb measurableEquivRealProd.symm.measurableEmbedding]
  change IntegrableOn (g ∘ measurableEquivRealProd.symm) (_root_.polarCoord.symm '' S) volume ↔ _
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hS_meas
    (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
    (injOn_realPolarCoord_symm_Ioo hr₁)]
  refine integrableOn_congr_fun (fun p hp ↦ ?_) hS_meas
  rw [det_fderivPolarCoordSymm, abs_of_pos (hr₁.trans_lt hp.1.1), Function.comp_apply,
    measurableEquivRealProd_symm_polarCoord_symm_apply, polarCoord_symm_eq_ofReal_mul_exp]

/-- Polar change of variables for the Bochner set integral on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`)
over the product rectangle `Ioo r₁ r₂ ×ˢ Ioo 0 (2 * π)`. -/
theorem setIntegral_openAnnulusZero_eq_integral_polar_prod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (g : ℂ → E) :
    ∫ z in openAnnulusZero r₁ r₂, g z =
      ∫ p in Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi),
        p.1 • g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)) := by
  set S := Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hmp := volume_preserving_equiv_real_prod.symm.restrict_image_emb
    measurableEquivRealProd.symm.measurableEmbedding (_root_.polarCoord.symm '' S)
  rw [← setIntegral_congr_set (image_polarCoord_symm_Ioo_ae_eq_openAnnulusZero hr₁),
    polarCoord_symm_image_eq S,
    ← hmp.integral_comp measurableEquivRealProd.symm.measurableEmbedding,
    integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (injOn_realPolarCoord_symm_Ioo hr₁)]
  refine setIntegral_congr_fun hS_meas fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos (hr₁.trans_lt hp.1.1),
    measurableEquivRealProd_symm_polarCoord_symm_apply, polarCoord_symm_eq_ofReal_mul_exp]

/-- Iterated polar Fubini for Bochner integrals on `openAnnulusZero r₁ r₂` (`0 ≤ r₁ ≤ r₂`) with
angular interval `0..2π`. -/
theorem setIntegral_openAnnulusZero_eq_integral_polar {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) {g : ℂ → E}
    (hg : IntegrableOn g (openAnnulusZero r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, g z =
      ∫ t in r₁..r₂, t • ∫ θ in (0 : ℝ)..(2 * Real.pi), g ((t : ℂ) * exp ((θ : ℂ) * I)) := by
  have hp : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
      (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) :=
    (integrableOn_openAnnulusZero_iff_polar hr₁).mp hg
  rw [setIntegral_openAnnulusZero_eq_integral_polar_prod hr₁]
  rw [Measure.volume_eq_prod ℝ ℝ] at hp ⊢
  rw [setIntegral_prod _ hp]
  simp_rw [integral_smul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, ← intervalIntegral.integral_of_le hr]

/-- If `g` is integrable on `openAnnulusZero r₁ r₂` (`0 ≤ r₁`), then for almost every radius
`t ∈ Ioo r₁ r₂`, the circular slice `θ ↦ g (t * exp (θ * I))` is integrable on `Ioo 0 (2 * π)`. -/
theorem ae_integrableOn_circle_of_integrableOn_openAnnulusZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {g : ℂ → E}
    (hg : IntegrableOn g (openAnnulusZero r₁ r₂)) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ioo r₁ r₂),
      IntegrableOn (fun θ : ℝ ↦ g ((t : ℂ) * exp ((θ : ℂ) * I))) (Ioo 0 (2 * Real.pi)) := by
  have hp : Integrable (fun p : ℝ × ℝ ↦ p.1 • g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
      ((volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact (integrableOn_openAnnulusZero_iff_polar hr₁).mp hg
  filter_upwards [hp.prod_right_ae, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  exact (ht.smul t⁻¹).congr
    (Eventually.of_forall fun _ ↦ inv_smul_smul₀ (hr₁.trans_lt ht_mem.1).ne' _)

/-- Interval-integrable version of `ae_integrableOn_circle_of_integrableOn_openAnnulusZero`. -/
theorem ae_intervalIntegrable_circle_of_integrableOn_openAnnulusZero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) {g : ℂ → E}
    (hg : IntegrableOn g (openAnnulusZero r₁ r₂)) :
    ∀ᵐ (t : ℝ) ∂volume.restrict (Ioo r₁ r₂),
      IntervalIntegrable (fun θ : ℝ ↦ g ((t : ℂ) * exp ((θ : ℂ) * I))) volume 0 (2 * Real.pi) :=
  (ae_integrableOn_circle_of_integrableOn_openAnnulusZero hr₁ hg).mono fun _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le Real.two_pi_pos.le).mpr

/-- If `g` is integrable on `openAnnulusZero r₁ r₂` with `0 < r₁`, then for almost every angle
`θ ∈ Ioo 0 (2 * π)`, the radial slice `t ↦ g (t * exp (θ * I))` is integrable on `Ioo r₁ r₂`. -/
theorem ae_integrableOn_ray_of_integrableOn_openAnnulusZero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) {g : ℂ → E}
    (hg : IntegrableOn g (openAnnulusZero r₁ r₂)) :
    ∀ᵐ (θ : ℝ) ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      IntegrableOn (fun t : ℝ ↦ g ((t : ℂ) * exp ((θ : ℂ) * I))) (Ioo r₁ r₂) := by
  have hp : Integrable (fun p : ℝ × ℝ ↦ p.1 • g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
      ((volume.restrict (Ioo r₁ r₂)).prod (volume.restrict (Ioo 0 (2 * Real.pi)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
    exact (integrableOn_openAnnulusZero_iff_polar hr₁.le).mp hg
  filter_upwards [hp.prod_left_ae] with θ hθ
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Ioo r₁ r₂) :=
    ContinuousOn.inv₀ continuousOn_id fun t ht ↦ (hr₁.trans ht.1).ne'
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ g ((t : ℂ) * exp ((θ : ℂ) * I)))
      (volume.restrict (Ioo r₁ r₂)) :=
    ((hinv_cont.aestronglyMeasurable measurableSet_Ioo).smul hθ.aestronglyMeasurable).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact inv_smul_smul₀ (hr₁.trans ht.1).ne' _
  refine (hθ.norm.const_mul r₁⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := hr₁.trans ht.1
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  calc ‖g ((t : ℂ) * exp ((θ : ℂ) * I))‖
      = t⁻¹ * (t * ‖g ((t : ℂ) * exp ((θ : ℂ) * I))‖) := by field_simp [ht_pos.ne']
    _ ≤ r₁⁻¹ * (t * ‖g ((t : ℂ) * exp ((θ : ℂ) * I))‖) :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ ht.1.le) (by positivity)

/-- Interval-integrable version of `ae_integrableOn_ray_of_integrableOn_openAnnulusZero`. -/
theorem ae_intervalIntegrable_ray_of_integrableOn_openAnnulusZero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {g : ℂ → E} (hg : IntegrableOn g (openAnnulusZero r₁ r₂)) :
    ∀ᵐ (θ : ℝ) ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      IntervalIntegrable (fun t : ℝ ↦ g ((t : ℂ) * exp ((θ : ℂ) * I))) volume r₁ r₂ :=
  (ae_integrableOn_ray_of_integrableOn_openAnnulusZero hr₁ hg).mono fun _ ↦
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hr).mpr

/-- A radial function `z ↦ φ ‖z‖` is integrable on `openAnnulusZero r₁ r₂` (`0 ≤ r₁ ≤ r₂`) if and
only if `t ↦ t * φ t` is interval-integrable on `r₁..r₂`. -/
theorem integrableOn_openAnnulusZero_radial_iff {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    {φ : ℝ → ℝ} :
    IntegrableOn (fun z : ℂ ↦ φ ‖z‖) (openAnnulusZero r₁ r₂) ↔
      IntervalIntegrable (fun t : ℝ ↦ t * φ t) volume r₁ r₂ := by
  rw [integrableOn_openAnnulusZero_iff_polar hr₁, intervalIntegrable_iff_integrableOn_Ioo_of_le hr]
  have hcongr : IntegrableOn (fun p : ℝ × ℝ ↦ p.1 • φ ‖(p.1 : ℂ) * exp ((p.2 : ℂ) * I)‖)
      (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) ↔
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * φ p.1) (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) :=
    integrableOn_congr_fun (fun p hp ↦ by
      rw [norm_ofReal_mul_exp_of_nonneg (hr₁.trans hp.1.1.le), smul_eq_mul])
      (measurableSet_Ioo.prod measurableSet_Ioo)
  rw [hcongr, IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hν_ne : volume.restrict (Ioo 0 (2 * Real.pi)) ≠ 0 := fun h0 ↦ by
    have hv : volume (Ioo 0 (2 * Real.pi)) = 0 := by
      simpa using congrArg (fun μ : Measure ℝ ↦ μ univ) h0
    rw [Real.volume_Ioo, sub_zero, ENNReal.ofReal_eq_zero] at hv; linarith [Real.two_pi_pos]
  refine ⟨fun hp ↦ hp.of_comp_fst hν_ne, fun ht ↦ ?_⟩
  simpa [mul_one] using ht.mul_prod (integrableOn_const (C := (1 : ℝ)) (s := Ioo 0 (2 * Real.pi))
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))

/-- If `φ : ℝ → ℝ` is continuous on `Icc r₁ r₂` (`0 ≤ r₁ ≤ r₂`), then `z ↦ φ ‖z‖` is integrable on
`openAnnulusZero r₁ r₂`. -/
theorem integrableOn_openAnnulusZero_radial_of_continuousOn {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc r₁ r₂)) :
    IntegrableOn (fun z : ℂ ↦ φ ‖z‖) (openAnnulusZero r₁ r₂) :=
  (integrableOn_openAnnulusZero_radial_iff hr₁ hr).mpr
    ((continuousOn_id.mul hφ).intervalIntegrable_of_Icc hr)

/-- Radial polar integration formula on `openAnnulusZero r₁ r₂` (`0 ≤ r₁ ≤ r₂`):
`∫ z in openAnnulusZero r₁ r₂, φ ‖z‖ = 2 * π * ∫ t in r₁..r₂, t * φ t`. -/
theorem setIntegral_openAnnulusZero_radial {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂)
    {φ : ℝ → ℝ} (hφ : IntegrableOn (fun z : ℂ ↦ φ ‖z‖) (openAnnulusZero r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖z‖ = 2 * Real.pi * ∫ t in r₁..r₂, t * φ t := by
  rw [setIntegral_openAnnulusZero_eq_integral_polar hr₁ hr hφ]
  have hcongr : ∫ t in r₁..r₂,
      t • ∫ θ in (0 : ℝ)..(2 * Real.pi), φ ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ =
      ∫ t in r₁..r₂, (2 * Real.pi) * (t * φ t) := by
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    simp_rw [norm_ofReal_mul_exp_of_nonneg (hr₁.trans ht.1.le)]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, smul_eq_mul]; ring
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- Radial polar integration formula on `openAnnulusZero r₁ r₂` (`0 ≤ r₁ ≤ r₂`) for `φ` continuous
on `Icc r₁ r₂`. -/
theorem setIntegral_openAnnulusZero_radial_of_continuousOn {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖z‖ = 2 * Real.pi * ∫ t in r₁..r₂, t * φ t :=
  setIntegral_openAnnulusZero_radial hr₁ hr
    (integrableOn_openAnnulusZero_radial_of_continuousOn hr₁ hr hφ)

end PolarAnnulusFubini

/-! ### 3. Planar Jacobian determinant and change of variables on open annuli -/

section AnnulusChangeOfVariables

/-- The real linear determinant `(fderiv ℝ f z).det` of `f : ℂ → ℂ` at `z ∈ ℂ` coincides with the
planar Wirtinger Jacobian `Complex.complexJacobian f z`. -/
theorem det_fderiv_real_eq_complexJacobian (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ f z).det = complexJacobian f z := by
  change LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ) = complexJacobian f z
  rw [← LinearMap.det_toMatrix Complex.basisOneI (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ),
    ← det_fderivJacobianMatrix2 f z]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, Complex.basisOneI]

private lemma hasFDerivWithinAt_openAnnulusZero {r₁ r₂ : ℝ} {h : ℂ → ℂ}
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂)) :
    ∀ z ∈ openAnnulusZero r₁ r₂,
      HasFDerivWithinAt h (fderiv ℝ h z) (openAnnulusZero r₁ r₂) z := fun z hz ↦
  ((hh z hz).differentiableAt
    ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt

/-- Change of variables for lower Lebesgue integrals under an orientation-preserving
`ℝ`-differentiable bijection `h` from `openAnnulusZero r₁ r₂` onto `openAnnulusZero R₁ R₂`. -/
theorem setLIntegral_openAnnulusZero_comp_mul_complexJacobian {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) (ψ : ℂ → ℝ≥0∞) :
    ∫⁻ z in openAnnulusZero r₁ r₂, ψ (h z) * ENNReal.ofReal (complexJacobian h z) =
      ∫⁻ w in openAnnulusZero R₁ R₂, ψ w := by
  rw [← hbij.image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
    (measurableSet_openAnnulusZero r₁ r₂) (hasFDerivWithinAt_openAnnulusZero hh) hbij.injOn ψ]
  exact setLIntegral_congr_fun (measurableSet_openAnnulusZero r₁ r₂) fun z hz ↦ by
    rw [det_fderiv_real_eq_complexJacobian, abs_of_nonneg (hJ z hz), mul_comm]

/-- Change-of-variables characterization of `IntegrableOn` under an orientation-preserving
`ℝ`-differentiable bijection `h` between concentric open annuli. -/
theorem integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) {ψ : ℂ → E} :
    IntegrableOn (fun z ↦ complexJacobian h z • ψ (h z)) (openAnnulusZero r₁ r₂) ↔
      IntegrableOn ψ (openAnnulusZero R₁ R₂) := by
  rw [← hbij.image_eq, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (measurableSet_openAnnulusZero r₁ r₂) (hasFDerivWithinAt_openAnnulusZero hh) hbij.injOn ψ]
  exact integrableOn_congr_fun (fun z hz ↦ by
    rw [det_fderiv_real_eq_complexJacobian, abs_of_nonneg (hJ z hz)])
    (measurableSet_openAnnulusZero r₁ r₂)

/-- Change of variables for Bochner set integrals under an orientation-preserving
`ℝ`-differentiable bijection `h` from `openAnnulusZero r₁ r₂` onto `openAnnulusZero R₁ R₂`. -/
theorem setIntegral_openAnnulusZero_comp_mul_complexJacobian {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) (ψ : ℂ → E) :
    ∫ z in openAnnulusZero r₁ r₂, complexJacobian h z • ψ (h z) =
      ∫ w in openAnnulusZero R₁ R₂, ψ w := by
  rw [← hbij.image_eq, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableSet_openAnnulusZero r₁ r₂) (hasFDerivWithinAt_openAnnulusZero hh) hbij.injOn ψ]
  exact setIntegral_congr_fun (measurableSet_openAnnulusZero r₁ r₂) fun z hz ↦ by
    rw [det_fderiv_real_eq_complexJacobian, abs_of_nonneg (hJ z hz)]

/-- Radial pullback formula `∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * complexJacobian h z =
2 * π * ∫ τ in R₁..R₂, τ * φ τ` for integrable radial target density `w ↦ φ ‖w‖`. -/
theorem setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian_of_integrableOn
    {r₁ r₂ R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun w : ℂ ↦ φ ‖w‖) (openAnnulusZero R₁ R₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * complexJacobian h z =
      2 * Real.pi * ∫ τ in R₁..R₂, τ * φ τ := by
  rw [setIntegral_congr_fun (measurableSet_openAnnulusZero r₁ r₂)
      fun _ _ ↦ (mul_comm _ _).trans (smul_eq_mul _ _).symm,
    setIntegral_openAnnulusZero_comp_mul_complexJacobian hbij hh hJ (fun w ↦ φ ‖w‖),
    setIntegral_openAnnulusZero_radial hR₁ hR hφ]

/-- Radial pullback formula `∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * complexJacobian h z =
2 * π * ∫ τ in R₁..R₂, τ * φ τ` for `φ : ℝ → ℝ` continuous on `Icc R₁ R₂` (`0 ≤ R₁ ≤ R₂`). -/
theorem setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian {r₁ r₂ R₁ R₂ : ℝ}
    (hR₁ : 0 ≤ R₁) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc R₁ R₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * complexJacobian h z =
      2 * Real.pi * ∫ τ in R₁..R₂, τ * φ τ :=
  setIntegral_openAnnulusZero_radial_comp_mul_complexJacobian_of_integrableOn hR₁ hR hbij hh hJ
    (integrableOn_openAnnulusZero_radial_of_continuousOn hR₁ hR hφ)

/-- For an orientation-preserving `ℝ`-differentiable bijection `h` between concentric open annuli,
`complexJacobian h` is integrable on the source annulus `openAnnulusZero r₁ r₂`. -/
theorem integrableOn_openAnnulusZero_complexJacobian {r₁ r₂ R₁ R₂ : ℝ} {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    IntegrableOn (complexJacobian h) (openAnnulusZero r₁ r₂) := by
  simpa [smul_eq_mul, mul_one] using
    (integrableOn_openAnnulusZero_comp_mul_complexJacobian_iff hbij hh hJ).mpr
      (integrableOn_const (C := (1 : ℝ)) (volume_openAnnulusZero_lt_top R₁ R₂).ne)

/-- Area formula `∫ z in openAnnulusZero r₁ r₂, complexJacobian h z = π * (R₂ ^ 2 - R₁ ^ 2)` for
an orientation-preserving `ℝ`-differentiable bijection onto `openAnnulusZero R₁ R₂`
(`0 ≤ R₁ ≤ R₂`). -/
theorem setIntegral_openAnnulusZero_complexJacobian {r₁ r₂ R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    ∫ z in openAnnulusZero r₁ r₂, complexJacobian h z = Real.pi * (R₂ ^ 2 - R₁ ^ 2) := by
  simpa [smul_eq_mul, mul_one, setIntegral_const, volume_real_openAnnulusZero hR₁ hR] using
    setIntegral_openAnnulusZero_comp_mul_complexJacobian hbij hh hJ (fun _ : ℂ ↦ (1 : ℝ))

/-- Strict positivity of `∫ z in openAnnulusZero r₁ r₂, complexJacobian h z` when `0 ≤ R₁ < R₂`. -/
theorem setIntegral_openAnnulusZero_complexJacobian_pos {r₁ r₂ R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    0 < ∫ z in openAnnulusZero r₁ r₂, complexJacobian h z := by
  rw [setIntegral_openAnnulusZero_complexJacobian hR₁ hR.le hbij hh hJ]
  exact mul_pos Real.pi_pos (sub_pos.mpr ((sq_lt_sq₀ hR₁ (hR₁.trans_lt hR).le).mpr hR))

/-- Every orientation-preserving `ℝ`-differentiable bijection onto `openAnnulusZero R₁ R₂`
(`0 ≤ R₁ < R₂`) has strictly positive `complexJacobian` at some point of the source annulus. -/
theorem exists_complexJacobian_pos_of_bijOn_openAnnulusZero {r₁ r₂ R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁)
    (hR : R₁ < R₂) {h : ℂ → ℂ}
    (hbij : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    ∃ z ∈ openAnnulusZero r₁ r₂, 0 < complexJacobian h z := by
  by_contra! hle
  have hint0 : ∫ z in openAnnulusZero r₁ r₂, complexJacobian h z = 0 := by
    rw [setIntegral_congr_fun (measurableSet_openAnnulusZero r₁ r₂)
      (fun z hz ↦ le_antisymm (hle z hz) (hJ z hz)), integral_zero]
  exact (setIntegral_openAnnulusZero_complexJacobian_pos hR₁ hR hbij hh hJ).ne' hint0

end AnnulusChangeOfVariables

/-! ### 4. Radial Fundamental Theorem of Calculus along rays and over annuli -/

section RadialFTC

private lemma aestronglyMeasurable_radialNormDeriv_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {h : ℂ → ℂ} {γ : α → ℂ} (hhγ : AEStronglyMeasurable (fun x ↦ h (γ x)) μ)
    (hγ : Measurable γ) : AEStronglyMeasurable (fun x ↦ radialNormDeriv h (γ x)) μ := by
  have hunit : AEMeasurable (fun x ↦ conj (h (γ x)) / (‖h (γ x)‖ : ℂ)) μ :=
    (continuous_star.measurable.comp_aemeasurable hhγ.aemeasurable).div
      (continuous_ofReal.measurable.comp_aemeasurable hhγ.norm.aemeasurable)
  have hN : AEMeasurable (fun x ↦ polarNormalDeriv h (γ x)) μ :=
    ((measurable_polarNormalDeriv h).comp hγ).aemeasurable
  simp_rw [radialNormDeriv_apply]
  exact (Complex.measurable_re.comp_aemeasurable (hunit.mul hN)).aestronglyMeasurable

/-- Along any ray `t ↦ t * exp (θ * I)` across `closedAnnulusZero r₁ r₂` (`0 ≤ r₁ ≤ r₂`), if
`h` is continuous on `closedAnnulusZero r₁ r₂` and `t ↦ ‖polarNormalDeriv h (t * exp (θ * I))‖` is
interval-integrable on `r₁..r₂`, then `t ↦ radialNormDeriv h (t * exp (θ * I))` is
interval-integrable on `r₁..r₂`. -/
theorem intervalIntegrable_radialNormDeriv_of_polarNormalDeriv {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hr : r₁ ≤ r₂) {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂)) (θ : ℝ)
    (hN : IntervalIntegrable
      (fun t : ℝ ↦ ‖polarNormalDeriv h ((t : ℂ) * exp ((θ : ℂ) * I))‖) volume r₁ r₂) :
    IntervalIntegrable
      (fun t : ℝ ↦ radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I))) volume r₁ r₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr] at hN ⊢
  set γ : ℝ → ℂ := fun t ↦ (t : ℂ) * exp ((θ : ℂ) * I)
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hγ_mem : MapsTo γ (Icc r₁ r₂) (closedAnnulusZero r₁ r₂) := fun t ht ↦ by
    rw [mem_closedAnnulusZero_iff, norm_ofReal_mul_exp_of_nonneg (hr₁.trans ht.1)]
    exact ht
  have hhγ : AEStronglyMeasurable (fun t ↦ h (γ t)) (volume.restrict (Ioc r₁ r₂)) :=
    ((hh_cont.comp hγ_cont.continuousOn hγ_mem).mono Ioc_subset_Icc_self).aestronglyMeasurable
      measurableSet_Ioc
  refine hN.mono' (aestronglyMeasurable_radialNormDeriv_comp hhγ hγ_cont.measurable)
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_radialNormDeriv_le_norm_polarNormalDeriv h (γ t)

/-- **Radial Fundamental Theorem of Calculus along a ray (general target-annulus form).**
For `0 < r₁ ≤ r₂` and `R₁ ≤ R₂`, if `h` is continuous on `closedAnnulusZero r₁ r₂`,
`ℝ`-differentiable and nonvanishing on `openAnnulusZero r₁ r₂`, mapping `sphere 0 r₁ → sphere 0 R₁`,
`sphere 0 r₂ → sphere 0 R₂`, and `openAnnulusZero r₁ r₂ → closedAnnulusZero R₁ R₂`, the ray integral
of `φ ‖h (t * exp (θ * I))‖ * radialNormDeriv h (t * exp (θ * I))` equals `∫ τ in R₁..R₂, φ τ`. -/
theorem integral_ray_radialNormDeriv_eq_of_mapsTo_closedAnnulusZero {r₁ r₂ R₁ R₂ : ℝ}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hh_diff : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hh_ne : ∀ z ∈ openAnnulusZero r₁ r₂, h z ≠ 0)
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc R₁ R₂)) {θ : ℝ}
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I))) volume r₁ r₂) :
    ∫ t in r₁..r₂,
        φ ‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ * radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) =
      ∫ τ in R₁..R₂, φ τ := by
  let φ_ext : ℝ → ℝ := fun y ↦ φ (max R₁ (min R₂ y))
  have hclamp_eq : ∀ y ∈ Icc R₁ R₂, φ_ext y = φ y := fun y hy ↦ by
    dsimp only [φ_ext]; rw [min_eq_right hy.2, max_eq_right hy.1]
  have hφ_ext_cont : Continuous φ_ext := hφ.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun y ↦ ⟨le_max_left _ _, max_le hR (min_le_left _ _)⟩
  let Φ : ℝ → ℝ := fun y ↦ ∫ τ in R₁..y, φ_ext τ
  have hΦ_deriv : ∀ y : ℝ, HasDerivAt Φ (φ_ext y) y := fun y ↦
    (hφ_ext_cont.integral_hasStrictDerivAt R₁ y).hasDerivAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun y ↦ (hΦ_deriv y).continuousAt
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * exp ((θ : ℂ) * I)
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hγ_cl : MapsTo γ (Icc r₁ r₂) (closedAnnulusZero r₁ r₂) := fun t ht ↦ by
    rw [mem_closedAnnulusZero_iff, norm_ofReal_mul_exp_of_nonneg (hr₁.le.trans ht.1)]; exact ht
  have hγ_op : MapsTo γ (Ioo r₁ r₂) (openAnnulusZero r₁ r₂) := fun t ht ↦ by
    rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_nonneg (hr₁.trans ht.1).le]; exact ht
  have hγ_r₁ : γ r₁ ∈ sphere (0 : ℂ) r₁ :=
    mem_sphere_zero_iff_norm.mpr (norm_ofReal_mul_exp_of_nonneg hr₁.le θ)
  have hγ_r₂ : γ r₂ ∈ sphere (0 : ℂ) r₂ :=
    mem_sphere_zero_iff_norm.mpr (norm_ofReal_mul_exp_of_nonneg (hr₁.le.trans hr) θ)
  have hnorm_mem : ∀ t ∈ Icc r₁ r₂, ‖h (γ t)‖ ∈ Icc R₁ R₂ := fun t ht ↦ by
    rcases ht.1.eq_or_lt with rfl | hgt
    · rw [mem_sphere_zero_iff_norm.mp (hmap₁ hγ_r₁)]; exact ⟨le_rfl, hR⟩
    · rcases ht.2.eq_or_lt with rfl | hlt
      · rw [mem_sphere_zero_iff_norm.mp (hmap₂ hγ_r₂)]; exact ⟨hR, le_rfl⟩
      · exact mem_closedAnnulusZero_iff.mp (hmap (hγ_op ⟨hgt, hlt⟩))
  have hg_cont : ContinuousOn (fun t ↦ Φ ‖h (γ t)‖) (Icc r₁ r₂) :=
    hΦ_cont.comp_continuousOn (continuous_norm.comp_continuousOn
      (hh_cont.comp hγ_cont.continuousOn hγ_cl))
  have hg_deriv : ∀ t ∈ Ioo r₁ r₂,
      HasDerivAt (fun s ↦ Φ ‖h (γ s)‖) (φ ‖h (γ t)‖ * radialNormDeriv h (γ t)) t := fun t ht ↦ by
    have hz_op : γ t ∈ openAnnulusZero r₁ r₂ := hγ_op ht
    have hdiff_at : DifferentiableAt ℝ h (γ t) :=
      (hh_diff (γ t) hz_op).differentiableAt ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz_op)
    have hd_comp := (hΦ_deriv ‖h (γ t)‖).comp t
      (hasDerivAt_norm_comp_ofReal_mul_exp (hr₁.trans ht.1) hdiff_at (hh_ne (γ t) hz_op))
    rwa [hclamp_eq ‖h (γ t)‖ (hnorm_mem t (Ioo_subset_Icc_self ht))] at hd_comp
  have hφ_ray_cont : ContinuousOn (fun t ↦ φ ‖h (γ t)‖) (uIcc r₁ r₂) := by
    rw [uIcc_of_le hr]
    exact hφ.comp (continuous_norm.comp_continuousOn
      (hh_cont.comp hγ_cont.continuousOn hγ_cl)) hnorm_mem
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hg_cont hg_deriv
      (hint.continuousOn_mul hφ_ray_cont),
    mem_sphere_zero_iff_norm.mp (hmap₂ hγ_r₂), mem_sphere_zero_iff_norm.mp (hmap₁ hγ_r₁)]
  dsimp only [Φ]; rw [intervalIntegral.integral_same, sub_zero]
  exact intervalIntegral.integral_congr fun τ hτ ↦ hclamp_eq τ (uIcc_of_le hR ▸ hτ)

/-- **Radial Fundamental Theorem of Calculus along a ray in an open annulus.**
For `0 < r₁ ≤ r₂` and `0 < R₁ ≤ R₂`, under boundary circle mappings `sphere 0 r₁ → sphere 0 R₁` and
`sphere 0 r₂ → sphere 0 R₂` and `MapsTo h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂)`,
`∫ t in r₁..r₂, φ ‖h (t * exp (θ * I))‖ * radialNormDeriv h (t * exp (θ * I)) = ∫ τ in R₁..R₂, φ τ`.
-/
theorem integral_ray_radialNormDeriv_eq {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hh_diff : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc R₁ R₂)) {θ : ℝ}
    (hint : IntervalIntegrable
      (fun t : ℝ ↦ radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I))) volume r₁ r₂) :
    ∫ t in r₁..r₂,
        φ ‖h ((t : ℂ) * exp ((θ : ℂ) * I))‖ * radialNormDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) =
      ∫ τ in R₁..R₂, φ τ :=
  integral_ray_radialNormDeriv_eq_of_mapsTo_closedAnnulusZero hr₁ hr hR hh_cont hh_diff
    (fun _ hz ↦ norm_pos_iff.mp (hR₁.trans (mem_openAnnulusZero_iff.mp (hmap hz)).1))
    hmap₁ hmap₂ (hmap.mono_right (openAnnulusZero_subset_closedAnnulusZero R₁ R₂)) hφ hint

/-- Integrability of `z ↦ φ ‖h z‖ * radialNormDeriv h z / ‖z‖` on `openAnnulusZero r₁ r₂` (`0 < r₁`)
when `h` is `ℝ`-differentiable on `openAnnulusZero r₁ r₂` and maps into `closedAnnulusZero R₁ R₂`,
`φ` is continuous on `Icc R₁ R₂`, and `‖polarNormalDeriv h ·‖` is integrable on
`openAnnulusZero r₁ r₂`. -/
theorem integrableOn_openAnnulusZero_radialNormDeriv_div_norm {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc R₁ R₂))
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero r₁ r₂)) :
    IntegrableOn (fun z : ℂ ↦ φ ‖h z‖ * radialNormDeriv h z / ‖z‖) (openAnnulusZero r₁ r₂) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  set C := max M 0
  have hh_cont : ContinuousOn h (openAnnulusZero r₁ r₂) := hh_diff.continuousOn
  have hnorm_mem : MapsTo (fun z : ℂ ↦ ‖h z‖) (openAnnulusZero r₁ r₂) (Icc R₁ R₂) :=
    fun _ hz ↦ mem_closedAnnulusZero_iff.mp (hmap hz)
  have hφh_meas := (hφ.comp (continuous_norm.comp_continuousOn hh_cont) hnorm_mem)
    |>.aestronglyMeasurable (μ := volume) (measurableSet_openAnnulusZero r₁ r₂)
  have hrad_meas := aestronglyMeasurable_radialNormDeriv_comp
    (hh_cont.aestronglyMeasurable (μ := volume) (measurableSet_openAnnulusZero r₁ r₂)) measurable_id
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ φ ‖h z‖ * radialNormDeriv h z / ‖z‖)
      (volume.restrict (openAnnulusZero r₁ r₂)) :=
    (((hφh_meas.mul hrad_meas).aemeasurable).div
      continuous_norm.measurable.aemeasurable).aestronglyMeasurable
  refine (hN.const_mul (C / r₁)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero r₁ r₂)] with z hz
  have hz_gt : r₁ < ‖z‖ := (mem_openAnnulusZero_iff.mp hz).1
  have hφ_le : |φ ‖h z‖| ≤ C :=
    Real.norm_eq_abs _ ▸ (hM ‖h z‖ (hnorm_mem hz)).trans (le_max_left M 0)
  have hrad_le := abs_radialNormDeriv_le_norm_polarNormalDeriv h z
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (hr₁.trans hz_gt)]
  calc |φ ‖h z‖| * |radialNormDeriv h z| / ‖z‖
      ≤ C * ‖polarNormalDeriv h z‖ / ‖z‖ := by gcongr
    _ ≤ C * ‖polarNormalDeriv h z‖ / r₁ :=
        div_le_div_of_nonneg_left (mul_nonneg (le_max_right M 0) (norm_nonneg _)) hr₁ hz_gt.le
    _ = C / r₁ * ‖polarNormalDeriv h z‖ := by ring

/-- **Annulus-integrated Radial Fundamental Theorem of Calculus (general target-annulus form).**
Integrating `φ ‖h z‖ * radialNormDeriv h z / ‖z‖` over `openAnnulusZero r₁ r₂` yields
`2 * π * ∫ τ in R₁..R₂, φ τ`. -/
theorem setIntegral_openAnnulusZero_radialNormDeriv_div_norm_of_mapsTo_closedAnnulusZero
    {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hh_diff : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hh_ne : ∀ z ∈ openAnnulusZero r₁ r₂, h z ≠ 0)
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc R₁ R₂))
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * radialNormDeriv h z / ‖z‖ =
      2 * Real.pi * ∫ τ in R₁..R₂, φ τ := by
  set F : ℂ → ℝ := fun z ↦ φ ‖h z‖ * radialNormDeriv h z / ‖z‖
  have hF_int : IntegrableOn F (openAnnulusZero r₁ r₂) :=
    integrableOn_openAnnulusZero_radialNormDeriv_div_norm hr₁ hh_diff hmap hφ hN
  set G : ℝ × ℝ → ℝ := fun p ↦
    φ ‖h ((p.1 : ℂ) * exp ((p.2 : ℂ) * I))‖ *
      radialNormDeriv h ((p.1 : ℂ) * exp ((p.2 : ℂ) * I))
  have hFG_eq : EqOn (fun p : ℝ × ℝ ↦ p.1 • F ((p.1 : ℂ) * exp ((p.2 : ℂ) * I))) G
      (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) := fun p hp ↦ by
    have hp_pos : 0 < p.1 := hr₁.trans hp.1.1; dsimp only [F, G]
    rw [norm_ofReal_mul_exp_of_nonneg hp_pos.le, smul_eq_mul, mul_div_cancel₀ _ hp_pos.ne']
  have hG_int : IntegrableOn G (Ioo r₁ r₂ ×ˢ Ioo 0 (2 * Real.pi)) :=
    ((integrableOn_openAnnulusZero_iff_polar hr₁.le).mp hF_int).congr_fun hFG_eq
      (measurableSet_Ioo.prod measurableSet_Ioo)
  have hG_swap_int : IntegrableOn (fun p : ℝ × ℝ ↦ G p.swap)
      (Ioo 0 (2 * Real.pi) ×ˢ Ioo r₁ r₂) (volume.prod volume) := by
    rw [Measure.volume_eq_prod ℝ ℝ] at hG_int; exact hG_int.swap
  rw [setIntegral_openAnnulusZero_eq_integral_polar_prod hr₁.le F,
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) hFG_eq,
    Measure.volume_eq_prod ℝ ℝ, ← setIntegral_prod_swap,
    setIntegral_prod (fun p : ℝ × ℝ ↦ G p.swap) hG_swap_int]
  dsimp only [Prod.swap]
  have hray_ae : ∀ᵐ (θ : ℝ) ∂volume.restrict (Ioo 0 (2 * Real.pi)),
      ∫ t in Ioo r₁ r₂, G (t, θ) = ∫ τ in R₁..R₂, φ τ := by
    filter_upwards [ae_intervalIntegrable_ray_of_integrableOn_openAnnulusZero hr₁ hr hN] with θ hθ
    have hrad_int := intervalIntegrable_radialNormDeriv_of_polarNormalDeriv hr₁.le hr hh_cont θ hθ
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr]
    exact integral_ray_radialNormDeriv_eq_of_mapsTo_closedAnnulusZero hr₁ hr hR hh_cont hh_diff
      hh_ne hmap₁ hmap₂ hmap hφ hrad_int
  rw [integral_congr_ae hray_ae, setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left Real.two_pi_pos.le, smul_eq_mul]

/-- **Annulus-integrated Radial Fundamental Theorem of Calculus.**
Under `0 < r₁ ≤ r₂`, `0 < R₁ ≤ R₂`, `ContinuousOn h (closedAnnulusZero r₁ r₂)`,
`DifferentiableOn ℝ h (openAnnulusZero r₁ r₂)`, `sphere 0 r₁ → sphere 0 R₁`,
`sphere 0 r₂ → sphere 0 R₂`, `MapsTo h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂)`,
`ContinuousOn φ (Icc R₁ R₂)`, and `IntegrableOn (‖polarNormalDeriv h ·‖) (openAnnulusZero r₁ r₂)`:
`∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * radialNormDeriv h z / ‖z‖ = 2 * π * ∫ τ in R₁..R₂, φ τ`. -/
theorem setIntegral_openAnnulusZero_radialNormDeriv_div_norm {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ ≤ r₂) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hh_diff : DifferentiableOn ℝ h (openAnnulusZero r₁ r₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc R₁ R₂))
    (hN : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, φ ‖h z‖ * radialNormDeriv h z / ‖z‖ =
      2 * Real.pi * ∫ τ in R₁..R₂, φ τ :=
  setIntegral_openAnnulusZero_radialNormDeriv_div_norm_of_mapsTo_closedAnnulusZero hr₁ hr hR
    hh_cont hh_diff
    (fun _ hz ↦ norm_pos_iff.mp (hR₁.trans (mem_openAnnulusZero_iff.mp (hmap hz)).1))
    hmap₁ hmap₂ (hmap.mono_right (openAnnulusZero_subset_closedAnnulusZero R₁ R₂)) hφ hN

end RadialFTC

/-! ### 5. Concrete positive and negative non-vacuity checks -/

section Witnesses

/-- Positive benchmark on `id` over `openAnnulusZero 1 2`: `volume` is `3π` and the radial integral
of `‖z‖⁻¹` equals `2π`. -/
theorem volume_and_radial_inv_openAnnulusZero_one_two :
    volume (openAnnulusZero 1 2) = ENNReal.ofReal (3 * Real.pi) ∧
      ∫ z in openAnnulusZero 1 2, ‖z‖⁻¹ = 2 * Real.pi := by
  refine ⟨by rw [volume_openAnnulusZero zero_le_one one_le_two]; congr 1; ring, ?_⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Icc 1 2) :=
    ContinuousOn.inv₀ continuousOn_id fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
  rw [setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one one_le_two hcont]
  have hint : ∫ t in (1 : ℝ)..2, t * t⁻¹ = 1 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ mul_inv_cancel₀
      ((zero_lt_one : (0 : ℝ) < 1).trans_le (uIcc_of_le (one_le_two : (1 : ℝ) ≤ 2) ▸ ht).1).ne',
      intervalIntegral.integral_const]; norm_num
  rw [hint, mul_one]

/-- Positive nonlinear diffeomorphism witness `z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) * (z / ‖z‖)` mapping
`openAnnulusZero 1 2` bijectively onto `openAnnulusZero 1 4`, simultaneously inhabiting both the
planar Jacobian change-of-variables hypotheses and the radial FTC annulus hypotheses. -/
theorem radial_sq_profile_jacobian_and_radialNormDeriv_openAnnulusZero :
    let h : ℂ → ℂ := fun z ↦ ((‖z‖ ^ 2 : ℝ) : ℂ) * (z / ‖z‖)
    BijOn h (openAnnulusZero 1 2) (openAnnulusZero 1 4) ∧
      ∫ z in openAnnulusZero 1 2, complexJacobian h z = 15 * Real.pi ∧
      ∫ z in openAnnulusZero 1 2, ‖h z‖ * radialNormDeriv h z / ‖z‖ = 15 * Real.pi := by
  intro h
  have hh_eq : ∀ z : ℂ, h z = (‖z‖ : ℂ) * z := fun z ↦ by
    by_cases hz : z = 0
    · simp [h, hz]
    · dsimp only [h]; rw [ofReal_pow]; field_simp [ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)]
  have hh_norm : ∀ z : ℂ, ‖h z‖ = ‖z‖ ^ 2 := fun z ↦ by
    rw [hh_eq z, norm_mul, norm_real, Real.norm_eq_abs, abs_norm, sq]
  have hhd : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := fun r ↦ by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have hh_cont : ContinuousOn h (closedAnnulusZero 1 2) :=
    ((funext hh_eq ▸ (continuous_ofReal.comp continuous_norm).mul continuous_id :
      Continuous h)).continuousOn
  have hh_diff : DifferentiableOn ℝ h (openAnnulusZero 1 2) := fun z hz ↦
    (hasFDerivAt_ofReal_norm_mul_div_norm
      (norm_pos_iff.mp (zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz).1))
      (hhd ‖z‖)).differentiableAt.differentiableWithinAt
  have hbij : BijOn h (openAnnulusZero 1 2) (openAnnulusZero 1 4) := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [mem_openAnnulusZero_iff] at hz ⊢; rw [hh_norm]
      exact ⟨by nlinarith [hz.1], by nlinarith [hz.1, hz.2]⟩
    · have hn1 : 0 < ‖z₁‖ := zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz₁).1
      have hn2 : 0 < ‖z₂‖ := zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz₂).1
      have hnorm_eq : ‖z₁‖ = ‖z₂‖ :=
        (sq_eq_sq₀ hn1.le hn2.le).mp (by rw [← hh_norm, ← hh_norm, heq])
      rw [hh_eq, hh_eq, hnorm_eq] at heq
      exact mul_left_cancel₀ (ofReal_ne_zero.mpr hn2.ne') heq
    · rw [mem_openAnnulusZero_iff] at hw
      have hw_pos : 0 < ‖w‖ := zero_lt_one.trans hw.1
      let z : ℂ := (Real.sqrt ‖w‖ : ℂ) * (w / ‖w‖)
      have hzn : ‖z‖ = Real.sqrt ‖w‖ := by
        dsimp only [z]; rw [norm_mul, norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), norm_div, norm_real, Real.norm_eq_abs, abs_norm,
          div_self hw_pos.ne', mul_one]
      have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      refine ⟨z, ?_, ?_⟩
      · rw [mem_openAnnulusZero_iff, hzn]
        exact ⟨Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one hw.1,
          hsqrt4 ▸ Real.sqrt_lt_sqrt hw_pos.le hw.2⟩
      · rw [hh_eq z, hzn]; dsimp only [z]
        rw [← mul_assoc, ← ofReal_mul, ← sq, Real.sq_sqrt hw_pos.le,
          mul_div_cancel₀ _ (ofReal_ne_zero.mpr hw_pos.ne')]
  have hJ_nn : ∀ z ∈ openAnnulusZero 1 2, 0 ≤ complexJacobian h z := fun z hz ↦ by
    dsimp only [h]
    rw [complexJacobian_ofReal_norm_mul_div_norm
      (norm_pos_iff.mp (zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz).1)) (hhd ‖z‖)]
    positivity
  have hN_int : IntegrableOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (openAnnulusZero 1 2) := by
    have hcongr : EqOn (fun z : ℂ ↦ ‖polarNormalDeriv h z‖) (fun z : ℂ ↦ 2 * ‖z‖)
        (openAnnulusZero 1 2) := fun z hz ↦ by
      have hznz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz).1)
      dsimp only [h]
      rw [polarNormalDeriv_ofReal_norm_mul_div_norm hznz (hhd ‖z‖), norm_mul, norm_div, norm_real,
        norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hznz), mul_one, abs_of_nonneg (by positivity)]
    exact (integrableOn_openAnnulusZero_radial_of_continuousOn zero_le_one one_le_two
      (continuousOn_const.mul continuousOn_id)).congr_fun hcongr.symm
      (measurableSet_openAnnulusZero 1 2)
  have hmap₁ : MapsTo h (sphere 0 1) (sphere 0 1) := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [hh_norm, hz]; norm_num
  have hmap₂ : MapsTo h (sphere 0 2) (sphere 0 4) := fun z hz ↦ by
    rw [mem_sphere_zero_iff_norm] at hz ⊢; rw [hh_norm, hz]; norm_num
  refine ⟨hbij, ?_, ?_⟩
  · rw [setIntegral_openAnnulusZero_complexJacobian (by norm_num) (by norm_num) hbij hh_diff hJ_nn]
    ring
  · have hftc := setIntegral_openAnnulusZero_radialNormDeriv_div_norm zero_lt_one one_le_two
      zero_lt_one (by norm_num) hh_cont hh_diff hmap₁ hmap₂ hbij.mapsTo (φ := id) continuousOn_id
      hN_int
    simp only [id_eq] at hftc; rw [hftc, integral_id]; ring

/-- Negative orientation-sharpness witness: complex conjugation `conj` maps `openAnnulusZero 1 2`
bijectively onto itself and is `ℝ`-differentiable, yet violates `0 ≤ complexJacobian` and has
negative Jacobian integral `-3π ≠ volume.real (openAnnulusZero 1 2)`. -/
theorem setIntegral_openAnnulusZero_complexJacobian_conj_neg :
    BijOn conj (openAnnulusZero 1 2) (openAnnulusZero 1 2) ∧
      DifferentiableOn ℝ conj (openAnnulusZero 1 2) ∧
      ∫ z in openAnnulusZero 1 2, complexJacobian conj z = -(3 * Real.pi) ∧
      ∫ z in openAnnulusZero 1 2, complexJacobian conj z ≠
        volume.real (openAnnulusZero 1 2) := by
  have hbij : BijOn conj (openAnnulusZero 1 2) (openAnnulusZero 1 2) :=
    ⟨fun _ hz ↦ by simpa [mem_openAnnulusZero_iff] using hz, conjCLE.injective.injOn,
      fun w hw ↦ ⟨conj w, by simpa [mem_openAnnulusZero_iff] using hw, conj_conj w⟩⟩
  have hint : ∫ z in openAnnulusZero 1 2, complexJacobian conj z = -(3 * Real.pi) := by
    simp only [complexJacobian_conj, setIntegral_const,
      volume_real_openAnnulusZero zero_le_one one_le_two, smul_eq_mul]; ring
  refine ⟨hbij, conjCLE.differentiable.differentiableOn, hint, ?_⟩
  rw [hint, volume_real_openAnnulusZero zero_le_one one_le_two]; linarith [Real.pi_pos]

end Witnesses

end PaperLib.Complex
