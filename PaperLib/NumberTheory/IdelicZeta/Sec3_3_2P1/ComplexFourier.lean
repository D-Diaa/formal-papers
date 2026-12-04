/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Complex Tate Fourier Transform, Wirtinger Operators, and Complex Gaussians

Harmonic-analysis infrastructure on `ℂ` and `ℂˣ` for Tate's complex local zeta function:

1. Real-linear scaling Jacobians on `ℂ` (`z ↦ a * z` has determinant `‖a‖ ^ 2`;
   `z ↦ 2 * conj z` has determinant `-4`) and the multiplicative Tamagawa Haar measure
   `dμ_{ℂˣ} = 2 dx dy / ‖z‖²` on `ℂˣ`.
2. Tate's self-dual complex Fourier transform
   `complexFourier f z = 2 * ∫ w : ℂ, exp (2πi (z w + conj z * conj w)) * f w` on `𝓢(ℂ, ℂ)`,
   with Fourier inversion, evaluation at `0`, Parseval symmetry, and scaled bilinear symmetry.
3. The Wirtinger operators `∂ = (1/2)(∂₁ - i ∂_i)` and `∂̄ = (1/2)(∂₁ + i ∂_i)` on `𝓢(ℂ, ℂ)`,
   their commutativity, diagonalization under `complexFourier`, and Fourier-moment identity.
4. Standard complex Gaussians `exp(-2π ‖z‖²)`, `conj(z)^n exp(-2π ‖z‖²)`, `z^n exp(-2π ‖z‖²)`,
   their Wirtinger recurrences and exact complex Fourier transforms, and the pole witnesses
   `z^a conj(z)^b exp(-2π ‖z‖²)` with `(∂^a ∂̄^b f) 0 = a! * b!`.

## Main declarations

* `NumberField.IdelicZeta.complexMulLeftCLE`, `complexTwoConjCLE`, `map_complex_mul_left`,
  `integral_complex_comp_mul_left`, `integral_complex_comp_mul_right`,
  `integral_complex_comp_two_conj`.
* `NumberField.IdelicZeta.complexMulTamagawaMeasure`, `map_units_val_complexMulTamagawaMeasure`,
  `isMulLeftInvariant_complexMulTamagawaMeasure`, `integral_complexMulTamagawaMeasure`.
* `NumberField.IdelicZeta.complexFourier`, `complexFourier_eq_integral`,
  `complexFourier_complexFourier_apply`, `two_mul_integral_complexFourier`,
  `integral_complexFourier_mul_eq`, `integral_mul_complexFourier_comp_mul`.
* `NumberField.IdelicZeta.wirtingerDeriv`, `wirtingerDerivBar`, `wirtingerDeriv_comm`,
  `complexFourier_wirtingerDeriv_apply`, `complexFourier_wirtingerDerivBar_apply`,
  `complexFourier_moment`.
* `NumberField.IdelicZeta.gaussianComplexZero`, `gaussianComplexConjPow`, `gaussianComplexPow`,
  `wirtingerDeriv_gaussianComplexConjPow`, `wirtingerDerivBar_gaussianComplexPow`,
  `complexFourier_gaussianComplexZero`, `complexFourier_gaussianComplexConjPow`,
  `complexFourier_gaussianComplexPow`, `complexPoleWitness`,
  `wirtingerDeriv_iter_complexPoleWitness_zero`.
-/

public section
noncomputable section

open Complex MeasureTheory
open scoped FourierTransform LineDeriv SchwartzMap

namespace NumberField.IdelicZeta

/-! ### Complex Scaling Jacobian and Multiplicative Tamagawa Measure on `ℂˣ` -/

/-- `BorelSpace` instance for `ℂˣ` compatible with Mathlib's `Units.instMeasurableSpace`. -/
scoped instance instBorelSpaceUnitsComplex : BorelSpace ℂˣ := ⟨by
  change MeasurableSpace.comap (Units.val : ℂˣ → ℂ) inferInstance = borel ℂˣ
  rw [BorelSpace.measurable_eq (α := ℂ), ← borel_comap, Units.isEmbedding_val₀.eq_induced]⟩

/-- Left multiplication `z ↦ a * z` on `ℂ` as an `ℝ`-continuous linear equivalence for `a ≠ 0`. -/
def complexMulLeftCLE {a : ℂ} (ha : a ≠ 0) : ℂ ≃L[ℝ] ℂ where
  toFun z := a * z
  map_add' z w := mul_add a z w
  map_smul' r z := by simp [Complex.real_smul]; ring
  invFun z := a⁻¹ * z
  left_inv z := inv_mul_cancel_left₀ ha z
  right_inv z := mul_inv_cancel_left₀ ha z
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Evaluating `complexMulLeftCLE ha` at `z` gives `a * z`. -/
@[simp]
theorem complexMulLeftCLE_apply {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    complexMulLeftCLE ha z = a * z := by rfl

/-- Evaluating `(complexMulLeftCLE ha).symm` at `z` gives `a⁻¹ * z`. -/
@[simp]
theorem complexMulLeftCLE_symm_apply {a : ℂ} (ha : a ≠ 0) (z : ℂ) :
    (complexMulLeftCLE ha).symm z = a⁻¹ * z := by rfl

private lemma inv_two_mul_conj_two_conj (z : ℂ) :
    (2⁻¹ : ℂ) * starRingEnd ℂ (2 * starRingEnd ℂ z) = z := by
  simp only [map_mul, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply, ← mul_assoc]
  norm_num

private lemma two_mul_conj_inv_two_conj (z : ℂ) :
    2 * starRingEnd ℂ ((2⁻¹ : ℂ) * starRingEnd ℂ z) = z := by
  simp only [map_mul, map_inv₀, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply,
    ← mul_assoc]
  norm_num

/-- The `ℝ`-continuous linear equivalence `z ↦ 2 * starRingEnd ℂ z` on `ℂ`. -/
def complexTwoConjCLE : ℂ ≃L[ℝ] ℂ where
  toFun z := 2 * starRingEnd ℂ z
  map_add' z w := by simp [mul_add]
  map_smul' r z := by simp [Complex.real_smul]; ring
  invFun z := (2⁻¹ : ℂ) * starRingEnd ℂ z
  left_inv := inv_two_mul_conj_two_conj
  right_inv := two_mul_conj_inv_two_conj
  continuous_toFun := continuous_const.mul Complex.continuous_conj
  continuous_invFun := continuous_const.mul Complex.continuous_conj

/-- Evaluating `complexTwoConjCLE` at `z` gives `2 * starRingEnd ℂ z`. -/
@[simp]
theorem complexTwoConjCLE_apply (z : ℂ) :
    complexTwoConjCLE z = 2 * starRingEnd ℂ z := by rfl

/-- Evaluating `complexTwoConjCLE.symm` at `z` gives `2⁻¹ * starRingEnd ℂ z`. -/
@[simp]
theorem complexTwoConjCLE_symm_apply (z : ℂ) :
    complexTwoConjCLE.symm z = (2⁻¹ : ℂ) * starRingEnd ℂ z := by rfl

private lemma det_complexMulLeftCLE {a : ℂ} (ha : a ≠ 0) :
    LinearMap.det ((complexMulLeftCLE ha : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = ‖a‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, complexMulLeftCLE_apply, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_I_re, mul_I_im]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma det_complexTwoConjCLE :
    LinearMap.det ((complexTwoConjCLE : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -4 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, LinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_toLinearEquiv, complexTwoConjCLE_apply, Complex.coe_basisOneI_repr,
    Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one, Complex.conj_I,
    mul_neg, neg_re, neg_im, mul_re, mul_im, re_ofNat, im_ofNat, I_re, I_im]
  norm_num

private lemma map_complex_cle (e : ℂ ≃L[ℝ] ℂ) {d : ℝ}
    (hd : LinearMap.det ((e : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = d) (hd0 : d ≠ 0) :
    Measure.map e (volume : Measure ℂ) = ENNReal.ofReal |d⁻¹| • (volume : Measure ℂ) := by
  have hne : LinearMap.det ((e : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) ≠ 0 := hd ▸ hd0
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ) hne
  have hfn : (((e : ℂ ≃L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) : ℂ → ℂ) = e := rfl
  rw [hfn, hd] at hmap
  exact hmap

/-- Pushing Lebesgue measure on `ℂ` forward along `z ↦ a * z` (`a ≠ 0`) scales it by
`(‖a‖ ^ 2)⁻¹`. -/
theorem map_complex_mul_left {a : ℂ} (ha : a ≠ 0) :
    Measure.map (fun z : ℂ ↦ a * z) (volume : Measure ℂ) =
      ENNReal.ofReal ((‖a‖ ^ 2)⁻¹) • (volume : Measure ℂ) := by
  have h := map_complex_cle (complexMulLeftCLE ha) (det_complexMulLeftCLE ha)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha))
  rw [abs_of_nonneg (by positivity)] at h
  exact h

private lemma map_complex_two_conj :
    Measure.map (fun z : ℂ ↦ 2 * starRingEnd ℂ z) (volume : Measure ℂ) =
      ENNReal.ofReal ((4 : ℝ)⁻¹) • (volume : Measure ℂ) := by
  have h := map_complex_cle complexTwoConjCLE det_complexTwoConjCLE (by norm_num)
  rw [inv_neg, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹)] at h
  exact h

private lemma integral_complex_cle (e : ℂ ≃L[ℝ] ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hmap : Measure.map e (volume : Measure ℂ) = ENNReal.ofReal c • (volume : Measure ℂ))
    (F : ℂ → ℂ) :
    ∫ z : ℂ, F (e z) = c • ∫ w : ℂ, F w := by
  have h := integral_map_equiv (μ := (volume : Measure ℂ)) e.toHomeomorph.toMeasurableEquiv F
  change ∫ w : ℂ, F w ∂Measure.map e volume = ∫ z : ℂ, F (e z) at h
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal hc] at h
  exact h.symm

/-- Complex change-of-variables formula for left multiplication `z ↦ a * z` (`a ≠ 0`). -/
theorem integral_complex_comp_mul_left {a : ℂ} (ha : a ≠ 0) (F : ℂ → ℂ) :
    ∫ z : ℂ, F (a * z) = ((‖a‖ ^ 2)⁻¹ : ℝ) • ∫ w : ℂ, F w :=
  integral_complex_cle (complexMulLeftCLE ha) (by positivity) (map_complex_mul_left ha) F

/-- Complex change-of-variables formula for right multiplication `z ↦ z * a` (`a ≠ 0`). -/
theorem integral_complex_comp_mul_right {a : ℂ} (ha : a ≠ 0) (F : ℂ → ℂ) :
    ∫ z : ℂ, F (z * a) = ((‖a‖ ^ 2)⁻¹ : ℝ) • ∫ w : ℂ, F w := by
  simpa only [mul_comm _ a] using integral_complex_comp_mul_left ha F

/-- Complex change-of-variables formula for `z ↦ 2 * starRingEnd ℂ z`. -/
theorem integral_complex_comp_two_conj (F : ℂ → ℂ) :
    ∫ z : ℂ, F (2 * starRingEnd ℂ z) = ((4 : ℝ)⁻¹) • ∫ w : ℂ, F w :=
  integral_complex_cle complexTwoConjCLE (by norm_num) map_complex_two_conj F

/-- The multiplicative Tamagawa measure `dμ_{ℂˣ} = 2 dx dy / ‖z‖²` on `ℂˣ`, obtained by pulling
back the weighted Lebesgue measure `2 * (‖z‖ ^ 2)⁻¹ dz` along `Units.val : ℂˣ → ℂ`. -/
def complexMulTamagawaMeasure : Measure ℂˣ :=
  (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)).comap (Units.val : ℂˣ → ℂ)

/-- Unfolding formula for `complexMulTamagawaMeasure`. -/
theorem complexMulTamagawaMeasure_def :
    complexMulTamagawaMeasure =
      (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)).comap
        (Units.val : ℂˣ → ℂ) := by rfl

private lemma range_units_val_complex : Set.range (Units.val : ℂˣ → ℂ) = {0}ᶜ := by
  ext z
  simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hz ↦ ⟨Units.mk0 z hz, rfl⟩⟩

private lemma measurableEmbedding_units_val_complex :
    MeasurableEmbedding (Units.val : ℂˣ → ℂ) :=
  (⟨Units.isEmbedding_val₀, range_units_val_complex ▸ isOpen_compl_singleton⟩ :
    Topology.IsOpenEmbedding (Units.val : ℂˣ → ℂ)).measurableEmbedding

/-- Pushing `complexMulTamagawaMeasure` forward along `Units.val : ℂˣ → ℂ` recovers the weighted
Lebesgue measure `2 * (‖z‖ ^ 2)⁻¹ dz` on `ℂ` (since `{0}` has Lebesgue measure `0`). -/
theorem map_units_val_complexMulTamagawaMeasure :
    complexMulTamagawaMeasure.map (Units.val : ℂˣ → ℂ) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)) := by
  have hemb := measurableEmbedding_units_val_complex
  ext s hs
  rw [Measure.map_apply hemb.measurable hs, complexMulTamagawaMeasure_def, hemb.comap_apply,
    Set.image_preimage_eq_inter_range, range_units_val_complex, ← Set.sdiff_eq]
  have hzero : (volume.withDensity fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)) {0} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton 0),
      Measure.restrict_eq_zero.mpr (measure_singleton (0 : ℂ)), lintegral_zero_measure]
  exact measure_sdiff_null hzero

/-- `complexMulTamagawaMeasure` is left-multiplication invariant on `ℂˣ`. -/
instance isMulLeftInvariant_complexMulTamagawaMeasure :
    Measure.IsMulLeftInvariant complexMulTamagawaMeasure := by
  refine ⟨fun a ↦ ?_⟩
  have hemb := measurableEmbedding_units_val_complex
  ext s hs
  rw [Measure.map_apply (measurable_const_mul a) hs,
    complexMulTamagawaMeasure_def, hemb.comap_apply, hemb.comap_apply]
  have ha : (a : ℂ) ≠ 0 := a.ne_zero
  have himg : Units.val '' ((a * ·) ⁻¹' s) = ((a : ℂ) * ·) ⁻¹' (Units.val '' s) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨a * u, hu, by simp⟩
    · rintro ⟨u, hu, hzu⟩
      refine ⟨a⁻¹ * u, by simpa using hu, ?_⟩
      simp only [Units.val_mul, Units.val_inv_eq_inv_val]
      rw [hzu]
      exact inv_mul_cancel_left₀ ha z
  rw [himg, withDensity_apply _ (hemb.measurableSet_image.mpr hs),
    withDensity_apply _ ((hemb.measurableSet_image.mpr hs).preimage (measurable_const_mul _))]
  have hmeas_dens : Measurable (fun z : ℂ ↦ ENNReal.ofReal (2 * (‖(a : ℂ)⁻¹ * z‖ ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul (((continuous_const.mul continuous_id).norm.pow 2).measurable.inv))
  have hchange :
      ∫⁻ z in ((a : ℂ) * ·) ⁻¹' (Units.val '' s), ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹) =
        ENNReal.ofReal ((‖(a : ℂ)‖ ^ 2)⁻¹) *
          ∫⁻ w in Units.val '' s, ENNReal.ofReal (2 * (‖(a : ℂ)⁻¹ * w‖ ^ 2)⁻¹) := by
    rw [← lintegral_indicator (hemb.measurableSet_image.mpr hs),
      ← lintegral_indicator
        ((hemb.measurableSet_image.mpr hs).preimage (measurable_const_mul _))]
    have hlin := lintegral_map (μ := (volume : Measure ℂ))
      (f := (Units.val '' s).indicator
        (fun w : ℂ ↦ ENNReal.ofReal (2 * (‖(a : ℂ)⁻¹ * w‖ ^ 2)⁻¹)))
      (g := fun z : ℂ ↦ (a : ℂ) * z)
      (hmeas_dens.indicator (hemb.measurableSet_image.mpr hs)) (measurable_const_mul _)
    rw [map_complex_mul_left ha, lintegral_smul_measure, smul_eq_mul] at hlin
    rw [hlin]
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : (a : ℂ) * z ∈ Units.val '' s
    · rw [Set.indicator_of_mem (show z ∈ ((a : ℂ) * ·) ⁻¹' (Units.val '' s) from hz),
        Set.indicator_of_mem hz, inv_mul_cancel_left₀ ha]
    · rw [Set.indicator_of_notMem (show z ∉ ((a : ℂ) * ·) ⁻¹' (Units.val '' s) from hz),
        Set.indicator_of_notMem hz]
  rw [hchange, ← lintegral_const_mul _ hmeas_dens]
  refine setLIntegral_congr_fun (hemb.measurableSet_image.mpr hs) fun w _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hna : ‖(a : ℂ)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)
  rw [norm_mul, norm_inv, mul_pow, inv_pow, mul_inv, inv_inv]
  field_simp [hna]

/-- Integrating any function `F : ℂ → ℂ` against `complexMulTamagawaMeasure` over `ℂˣ` equals
`2 * ∫ z : ℂ, ((‖z‖ ^ 2)⁻¹ : ℝ) • F z`. -/
theorem integral_complexMulTamagawaMeasure (F : ℂ → ℂ) :
    ∫ u : ℂˣ, F (u : ℂ) ∂complexMulTamagawaMeasure =
      2 * ∫ z : ℂ, ((‖z‖ ^ 2)⁻¹ : ℝ) • F z := by
  have hemb := measurableEmbedding_units_val_complex
  have hmeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (2 * (‖z‖ ^ 2)⁻¹)) :=
    ENNReal.measurable_ofReal.comp
      (measurable_const.mul ((continuous_norm.pow 2).measurable.inv))
  rw [← hemb.integral_map, map_units_val_complexMulTamagawaMeasure,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.real_smul,
    ofReal_mul, ofReal_ofNat, mul_assoc]

/-! ### Complex Tate Fourier Transform on `𝓢(ℂ, ℂ)` -/

/-- Tate's self-dual complex Fourier transform on `𝓢(ℂ, ℂ)`:
`complexFourier f z = 2 * (𝓕⁻ f) (2 * starRingEnd ℂ z)`. -/
def complexFourier : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (2 : ℂ) • ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE).comp
    (FourierTransform.fourierInvCLM ℂ 𝓢(ℂ, ℂ)))

/-- Pointwise evaluation of `complexFourier f` at `z : ℂ`. -/
@[simp]
theorem complexFourier_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexFourier f z = 2 * (𝓕⁻ f) (2 * starRingEnd ℂ z) := by rfl

/-- Integral representation of `complexFourier`:
`complexFourier f z = 2 * ∫ w : ℂ, exp (2πi (z w + conj z * conj w)) * f w`. -/
theorem complexFourier_eq_integral (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexFourier f z =
      2 * ∫ w : ℂ,
        cexp (2 * (Real.pi : ℂ) * I * (z * w + starRingEnd ℂ z * starRingEnd ℂ w)) * f w := by
  rw [complexFourier_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [Circle.smul_def, Real.fourierChar_apply]
  congr 2
  have hinner : ((inner ℝ w (2 * starRingEnd ℂ z) : ℝ) : ℂ) =
      z * w + starRingEnd ℂ z * starRingEnd ℂ w := by
    rw [Complex.inner]
    have hre : (2 * starRingEnd ℂ z * starRingEnd ℂ w).re = 2 * (z * w).re := by
      rw [mul_assoc, ← map_mul, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, conj_re]
    rw [hre, ← Complex.add_conj (z * w), map_mul]
  push_cast
  rw [hinner]
  ring

private lemma inner_two_conj_symm (u v : ℂ) :
    inner ℝ (2 * starRingEnd ℂ u) v = inner ℝ u (2 * starRingEnd ℂ v) := by
  rw [Complex.inner, Complex.inner]
  have h : v * starRingEnd ℂ (2 * starRingEnd ℂ u) =
      starRingEnd ℂ (2 * starRingEnd ℂ v * starRingEnd ℂ u) := by
    simp only [map_mul, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [h, conj_re]

private lemma fourierInv_comp_complexTwoConjCLE (g : 𝓢(ℂ, ℂ)) (y : ℂ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE g)) y =
      (4⁻¹ : ℂ) * (𝓕⁻ g) ((2⁻¹ : ℂ) * starRingEnd ℂ y) := by
  rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourierInv_coe, Real.fourierInv_eq,
    Real.fourierInv_eq]
  let H : ℂ → ℂ := fun u ↦ Real.fourierChar (inner ℝ u ((2⁻¹ : ℂ) * starRingEnd ℂ y)) • g u
  have hfun :
      (fun w : ℂ ↦ Real.fourierChar (inner ℝ w y) •
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE g) w) =
      fun w : ℂ ↦ H (2 * starRingEnd ℂ w) := by
    ext w
    dsimp only [H]
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      complexTwoConjCLE_apply]
    congr 2
    have h1 := inner_two_conj_symm w ((2⁻¹ : ℂ) * starRingEnd ℂ y)
    rw [two_mul_conj_inv_two_conj] at h1
    exact h1.symm
  rw [hfun, integral_complex_comp_two_conj H, Complex.real_smul, ofReal_inv, ofReal_ofNat]

private lemma fourierInv_comp_complexTwoConjCLE_symm (g : 𝓢(ℂ, ℂ)) (u : ℂ) :
    (𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE.symm g)) u =
      (4 : ℂ) * (𝓕⁻ g) (2 * starRingEnd ℂ u) := by
  let h : 𝓢(ℂ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE.symm g
  have hcomp : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE h = g := by
    ext z
    simp only [h, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      complexTwoConjCLE_apply, complexTwoConjCLE_symm_apply, inv_two_mul_conj_two_conj]
  have h1 := fourierInv_comp_complexTwoConjCLE h (2 * starRingEnd ℂ u)
  rw [hcomp, inv_two_mul_conj_two_conj] at h1
  linear_combination -4 * h1

/-- **Complex Fourier inversion**: applying `complexFourier` twice negates the argument. -/
theorem complexFourier_complexFourier_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexFourier (complexFourier f) z = f (-z) := by
  rw [complexFourier_apply]
  have h1 : complexFourier f =
      (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE (𝓕⁻ f) := rfl
  rw [h1, FourierTransform.fourierInv_smul, smul_apply, smul_eq_mul,
    fourierInv_comp_complexTwoConjCLE, inv_two_mul_conj_two_conj,
    SchwartzMap.fourierInv_apply_eq_fourier_neg, FourierTransform.fourier_fourierInv_eq]
  ring

/-- Evaluating `f` at `0` via the integral of `complexFourier f`:
`2 * ∫ w : ℂ, complexFourier f w = f 0`. -/
theorem two_mul_integral_complexFourier (f : 𝓢(ℂ, ℂ)) :
    2 * ∫ w : ℂ, complexFourier f w = f 0 := by
  have h := complexFourier_complexFourier_apply f 0
  rw [neg_zero, complexFourier_eq_integral] at h
  simpa using h

/-- **Parseval symmetry for `complexFourier`**:
`∫ w : ℂ, complexFourier f w * g w = ∫ w : ℂ, f w * complexFourier g w`. -/
theorem integral_complexFourier_mul_eq (f g : 𝓢(ℂ, ℂ)) :
    ∫ w : ℂ, complexFourier f w * g w = ∫ w : ℂ, f w * complexFourier g w := by
  let gs : 𝓢(ℂ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ complexTwoConjCLE.symm g
  have hgs : ∀ w : ℂ, g w = gs (2 * starRingEnd ℂ w) := fun w ↦ by
    simp only [gs, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      complexTwoConjCLE_symm_apply, inv_two_mul_conj_two_conj]
  let H : ℂ → ℂ := fun u ↦ (𝓕⁻ f) u * gs u
  have h1 : ∫ w : ℂ, complexFourier f w * g w = (2⁻¹ : ℂ) * ∫ u : ℂ, H u := by
    have hfun : (fun w : ℂ ↦ complexFourier f w * g w) =
        fun w : ℂ ↦ (2 : ℂ) * H (2 * starRingEnd ℂ w) := by
      ext w; dsimp only [H]; rw [complexFourier_apply, hgs w, mul_assoc]
    rw [hfun, integral_const_mul, integral_complex_comp_two_conj H,
      Complex.real_smul, ofReal_inv, ofReal_ofNat, ← mul_assoc]
    norm_num
  rw [h1, show (∫ u : ℂ, H u) = ∫ u : ℂ, f u * (𝓕⁻ gs) u from
      SchwartzMap.integral_fourierInv_mul_eq f gs, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [fourierInv_comp_complexTwoConjCLE_symm g u, complexFourier_apply]
  ring

/-- **Scaled bilinear symmetry for `complexFourier`**: for `t ≠ 0`,
`∫ z : ℂ, f z * complexFourier g (t * z) = ∫ z : ℂ, g z * complexFourier f (t * z)`. -/
theorem integral_mul_complexFourier_comp_mul (f g : 𝓢(ℂ, ℂ)) {t : ℂ} (ht : t ≠ 0) :
    ∫ z : ℂ, f z * complexFourier g (t * z) = ∫ z : ℂ, g z * complexFourier f (t * z) := by
  let gt : 𝓢(ℂ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (complexMulLeftCLE (inv_ne_zero ht)) g
  have hgt_apply : ∀ w : ℂ, gt w = g (t⁻¹ * w) := fun _ ↦ rfl
  have hFgt : ∀ z : ℂ, complexFourier gt z = ((‖t‖ ^ 2 : ℝ) : ℂ) * complexFourier g (t * z) := by
    intro z
    rw [complexFourier_eq_integral, complexFourier_eq_integral]
    let H : ℂ → ℂ := fun u ↦
      cexp (2 * (Real.pi : ℂ) * I *
        ((t * z) * u + starRingEnd ℂ (t * z) * starRingEnd ℂ u)) * g u
    have hfun :
        (fun w : ℂ ↦
          cexp (2 * (Real.pi : ℂ) * I * (z * w + starRingEnd ℂ z * starRingEnd ℂ w)) * gt w) =
        fun w : ℂ ↦ H (t⁻¹ * w) := by
      ext w; dsimp only [H]; rw [hgt_apply]; congr 2
      have htw : t * (t⁻¹ * w) = w := mul_inv_cancel_left₀ ht w
      have htw' : starRingEnd ℂ t * starRingEnd ℂ (t⁻¹ * w) = starRingEnd ℂ w := by
        rw [← map_mul, htw]
      rw [map_mul (starRingEnd ℂ) t z]
      linear_combination -2 * (Real.pi : ℂ) * I * (z * htw + starRingEnd ℂ z * htw')
    rw [hfun, integral_complex_comp_mul_left (inv_ne_zero ht) H, norm_inv, inv_pow, inv_inv,
      Complex.real_smul]
    dsimp only [H]
    ring
  have hnt : ((‖t‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr ht))
  have h1 : ∫ z : ℂ, f z * complexFourier g (t * z) =
      (((‖t‖ ^ 2 : ℝ) : ℂ)⁻¹) * ∫ z : ℂ, complexFourier gt z * f z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [hFgt z]
    field_simp [hnt]
  rw [h1, integral_complexFourier_mul_eq gt f]
  let K : ℂ → ℂ := fun u ↦ g u * complexFourier f (t * u)
  have h2 : (fun z : ℂ ↦ gt z * complexFourier f z) = fun z : ℂ ↦ K (t⁻¹ * z) := by
    ext z; dsimp only [K]; rw [hgt_apply, mul_inv_cancel_left₀ ht]
  rw [h2, integral_complex_comp_mul_left (inv_ne_zero ht) K, norm_inv, inv_pow, inv_inv,
    Complex.real_smul, ← mul_assoc, inv_mul_cancel₀ hnt, one_mul]

/-! ### Wirtinger Operators on `𝓢(ℂ, ℂ)` and Complex Fourier-Moment Identity -/

/-- The holomorphic Wirtinger derivative `∂ = (1/2) (∂₁ - i ∂_i)` as a continuous `ℂ`-linear
operator on `𝓢(ℂ, ℂ)`. -/
def wirtingerDeriv : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (2⁻¹ : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) -
    I • LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) I)

/-- The antiholomorphic Wirtinger derivative `∂̄ = (1/2) (∂₁ + i ∂_i)` as a continuous `ℂ`-linear
operator on `𝓢(ℂ, ℂ)`. -/
def wirtingerDerivBar : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ) :=
  (2⁻¹ : ℂ) • (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) (1 : ℂ) +
    I • LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) I)

/-- Pointwise evaluation of `wirtingerDeriv f` at `z : ℂ`. -/
@[simp]
theorem wirtingerDeriv_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    wirtingerDeriv f z = (2⁻¹ : ℂ) * (∂_{(1 : ℂ)} f z - I * ∂_{I} f z) := by
  simp [wirtingerDeriv]

/-- Pointwise evaluation of `wirtingerDerivBar f` at `z : ℂ`. -/
@[simp]
theorem wirtingerDerivBar_apply (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    wirtingerDerivBar f z = (2⁻¹ : ℂ) * (∂_{(1 : ℂ)} f z + I * ∂_{I} f z) := by
  simp [wirtingerDerivBar]
  ring

/-- The Wirtinger operators `∂` and `∂̄` commute on `𝓢(ℂ, ℂ)`. -/
theorem wirtingerDeriv_comm (f : 𝓢(ℂ, ℂ)) :
    wirtingerDeriv (wirtingerDerivBar f) = wirtingerDerivBar (wirtingerDeriv f) := by
  have h1 : wirtingerDerivBar f = (2⁻¹ : ℂ) • (∂_{(1 : ℂ)} f + I • ∂_{I} f) := rfl
  have h2 : wirtingerDeriv f = (2⁻¹ : ℂ) • (∂_{(1 : ℂ)} f - I • ∂_{I} f) := rfl
  have hsub : ∀ (m : ℂ) (g h : 𝓢(ℂ, ℂ)), ∂_{m} (g - h) = ∂_{m} g - ∂_{m} h := fun m g h ↦
    map_sub (LineDeriv.lineDerivOpCLM ℂ 𝓢(ℂ, ℂ) m) g h
  ext z
  rw [wirtingerDeriv_apply, wirtingerDerivBar_apply, h1, h2]
  simp only [LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_add, hsub,
    smul_apply, add_apply, sub_apply, smul_eq_mul]
  have hc : ∂_{(1 : ℂ)} (∂_{I} f) z = ∂_{I} (∂_{(1 : ℂ)} f) z :=
    congrArg (fun φ : 𝓢(ℂ, ℂ) ↦ φ z) (SchwartzMap.lineDerivOp_comm f 1 I)
  rw [hc]
  ring

private lemma complexFourier_lineDeriv_apply (f : 𝓢(ℂ, ℂ)) (m w : ℂ) :
    complexFourier (∂_{m} f) w =
      (-(2 * (Real.pi : ℂ) * I) * (inner ℝ (2 * starRingEnd ℂ w) m : ℂ)) *
        complexFourier f w := by
  rw [complexFourier_apply, complexFourier_apply]
  have h := SchwartzMap.fourierInv_iterate_lineDerivOp_apply f m 1 (2 * starRingEnd ℂ w)
  simp only [Function.iterate_one, pow_one, smul_eq_mul] at h
  rw [h]
  ring

private lemma inner_two_conj_one (w : ℂ) :
    (inner ℝ (2 * starRingEnd ℂ w) (1 : ℂ) : ℂ) = 2 * (w.re : ℂ) := by
  rw [Complex.inner]; simp [mul_re]

private lemma inner_two_conj_I (w : ℂ) :
    (inner ℝ (2 * starRingEnd ℂ w) I : ℂ) = -2 * (w.im : ℂ) := by
  rw [Complex.inner]; simp [mul_re]

/-- `complexFourier` intertwines `wirtingerDeriv` with multiplication by `-(2πi) * w`. -/
theorem complexFourier_wirtingerDeriv_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier (wirtingerDeriv f) w = (-(2 * (Real.pi : ℂ) * I) * w) * complexFourier f w := by
  have hdef : wirtingerDeriv f = (2⁻¹ : ℂ) • (∂_{(1 : ℂ)} f - I • ∂_{I} f) := rfl
  rw [hdef, map_smul, map_sub, map_smul, smul_apply, sub_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, complexFourier_lineDeriv_apply, complexFourier_lineDeriv_apply,
    inner_two_conj_one, inner_two_conj_I]
  linear_combination -(2 * (Real.pi : ℂ) * I) * complexFourier f w * (Complex.re_add_im w)

/-- `complexFourier` intertwines `wirtingerDerivBar` with multiplication by
`-(2πi) * starRingEnd ℂ w`. -/
theorem complexFourier_wirtingerDerivBar_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexFourier (wirtingerDerivBar f) w =
      (-(2 * (Real.pi : ℂ) * I) * starRingEnd ℂ w) * complexFourier f w := by
  have hdef : wirtingerDerivBar f = (2⁻¹ : ℂ) • (∂_{(1 : ℂ)} f + I • ∂_{I} f) := rfl
  have hconj : starRingEnd ℂ w = (w.re : ℂ) - (w.im : ℂ) * I := by apply Complex.ext <;> simp
  rw [hdef, map_smul, map_add, map_smul, smul_apply, add_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, complexFourier_lineDeriv_apply, complexFourier_lineDeriv_apply,
    inner_two_conj_one, inner_two_conj_I, hconj]
  ring

/-- Iterating `wirtingerDeriv` `a` times multiplies `complexFourier f` by `(-(2πi) * w) ^ a`. -/
theorem complexFourier_iterate_wirtingerDeriv_apply (f : 𝓢(ℂ, ℂ)) (a : ℕ) (w : ℂ) :
    complexFourier (wirtingerDeriv^[a] f) w =
      (-(2 * (Real.pi : ℂ) * I) * w) ^ a * complexFourier f w := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Function.iterate_succ_apply', complexFourier_wirtingerDeriv_apply, ih, pow_succ]
    ring

/-- Iterating `wirtingerDerivBar` `b` times multiplies `complexFourier f` by
`(-(2πi) * starRingEnd ℂ w) ^ b`. -/
theorem complexFourier_iterate_wirtingerDerivBar_apply (f : 𝓢(ℂ, ℂ)) (b : ℕ) (w : ℂ) :
    complexFourier (wirtingerDerivBar^[b] f) w =
      (-(2 * (Real.pi : ℂ) * I) * starRingEnd ℂ w) ^ b * complexFourier f w := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', complexFourier_wirtingerDerivBar_apply, ih, pow_succ]
    ring

/-- **Complex Fourier-moment identity**:
`(-(2πi))^(a + b) * (2 * ∫ w, complexFourier f w * w^a * (conj w)^b) = (∂^a ∂̄^b f) 0`. -/
theorem complexFourier_moment (f : 𝓢(ℂ, ℂ)) (a b : ℕ) :
    (-(2 * (Real.pi : ℂ) * I)) ^ (a + b) *
        (2 * ∫ w : ℂ, complexFourier f w * w ^ a * (starRingEnd ℂ w) ^ b) =
      (wirtingerDeriv^[a] (wirtingerDerivBar^[b] f)) 0 := by
  rw [← two_mul_integral_complexFourier (wirtingerDeriv^[a] (wirtingerDerivBar^[b] f)),
    mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only
  rw [complexFourier_iterate_wirtingerDeriv_apply, complexFourier_iterate_wirtingerDerivBar_apply,
    mul_pow, mul_pow, pow_add]
  ring

/-! ### Standard Complex Gaussians and Pole Witnesses -/

private lemma hasTemperateGrowth_id_complex : (fun z : ℂ ↦ z).HasTemperateGrowth :=
  (ContinuousLinearMap.id ℝ ℂ).hasTemperateGrowth

private lemma hasTemperateGrowth_conj_complex :
    (fun z : ℂ ↦ starRingEnd ℂ z).HasTemperateGrowth :=
  Complex.conjCLE.toContinuousLinearMap.hasTemperateGrowth

private lemma hasTemperateGrowth_pow {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (n : ℕ) :
    (fun z : ℂ ↦ g z ^ n).HasTemperateGrowth :=
  hg.pow n

/-- The standard complex Gaussian `g₀(z) = exp(-2π ‖z‖²)` in `𝓢(ℂ, ℂ)`. -/
def gaussianComplexZero : 𝓢(ℂ, ℂ) :=
  SchwartzMap.gaussian (V := ℂ) (b := (2 * Real.pi : ℂ)) (by simp [Real.pi_pos])

/-- Value of `gaussianComplexZero` at `z : ℂ`. -/
@[simp]
theorem gaussianComplexZero_apply (z : ℂ) :
    gaussianComplexZero z = cexp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
  exact SchwartzMap.gaussian_apply _ z

/-- The complex Gaussian `z ↦ (starRingEnd ℂ z) ^ n * exp(-2π ‖z‖²)` in `𝓢(ℂ, ℂ)`. -/
def gaussianComplexConjPow (n : ℕ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ (starRingEnd ℂ z) ^ n) gaussianComplexZero

/-- The complex Gaussian `z ↦ z ^ n * exp(-2π ‖z‖²)` in `𝓢(ℂ, ℂ)`. -/
def gaussianComplexPow (n : ℕ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ n) gaussianComplexZero

/-- Value of `gaussianComplexConjPow n` at `z : ℂ`. -/
@[simp]
theorem gaussianComplexConjPow_apply (n : ℕ) (z : ℂ) :
    gaussianComplexConjPow n z =
      (starRingEnd ℂ z) ^ n * cexp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
  rw [gaussianComplexConjPow,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow hasTemperateGrowth_conj_complex n),
    smul_eq_mul, gaussianComplexZero_apply]

/-- Value of `gaussianComplexPow n` at `z : ℂ`. -/
@[simp]
theorem gaussianComplexPow_apply (n : ℕ) (z : ℂ) :
    gaussianComplexPow n z = z ^ n * cexp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
  rw [gaussianComplexPow,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow hasTemperateGrowth_id_complex n),
    smul_eq_mul, gaussianComplexZero_apply]

private lemma wirtingerDeriv_smulLeftCLM_clm (L : ℂ →L[ℝ] ℂ) (f : 𝓢(ℂ, ℂ)) :
    wirtingerDeriv (SchwartzMap.smulLeftCLM ℂ (fun z ↦ L z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z ↦ L z) (wirtingerDeriv f) +
        ((2⁻¹ : ℂ) * (L 1 - I * L I)) • f := by
  have hL : (fun z ↦ L z).HasTemperateGrowth := L.hasTemperateGrowth
  have hfd : ∀ v : ℂ, (fun x : ℂ ↦ fderiv ℝ (fun z ↦ L z) x v) = fun _ ↦ L v := fun v ↦ by
    ext x; rw [L.hasFDerivAt.fderiv]
  ext z
  simp only [wirtingerDeriv_apply, SchwartzMap.lineDerivOp_smulLeftCLM hL, hfd, add_apply,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const _),
    SchwartzMap.smulLeftCLM_apply_apply hL, smul_eq_mul]
  ring

private lemma wirtingerDerivBar_smulLeftCLM_clm (L : ℂ →L[ℝ] ℂ) (f : 𝓢(ℂ, ℂ)) :
    wirtingerDerivBar (SchwartzMap.smulLeftCLM ℂ (fun z ↦ L z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z ↦ L z) (wirtingerDerivBar f) +
        ((2⁻¹ : ℂ) * (L 1 + I * L I)) • f := by
  have hL : (fun z ↦ L z).HasTemperateGrowth := L.hasTemperateGrowth
  have hfd : ∀ v : ℂ, (fun x : ℂ ↦ fderiv ℝ (fun z ↦ L z) x v) = fun _ ↦ L v := fun v ↦ by
    ext x; rw [L.hasFDerivAt.fderiv]
  ext z
  simp only [wirtingerDerivBar_apply, SchwartzMap.lineDerivOp_smulLeftCLM hL, hfd, add_apply,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (Function.HasTemperateGrowth.const _),
    SchwartzMap.smulLeftCLM_apply_apply hL, smul_eq_mul]
  ring

private lemma wirtingerDeriv_smulLeftCLM_id (f : 𝓢(ℂ, ℂ)) :
    wirtingerDeriv (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z) (wirtingerDeriv f) + f := by
  have h := wirtingerDeriv_smulLeftCLM_clm (ContinuousLinearMap.id ℝ ℂ) f
  have hc : (2⁻¹ : ℂ) * ((1 : ℂ) - I * I) = 1 := by rw [Complex.I_mul_I]; norm_num
  simpa only [ContinuousLinearMap.coe_id', id_eq, hc, one_smul] using h

private lemma wirtingerDeriv_smulLeftCLM_conj (f : 𝓢(ℂ, ℂ)) :
    wirtingerDeriv (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) (wirtingerDeriv f) := by
  have h := wirtingerDeriv_smulLeftCLM_clm Complex.conjCLE.toContinuousLinearMap f
  have hc : (2⁻¹ : ℂ) * ((1 : ℂ) - I * (-I)) = 0 := by rw [mul_neg, Complex.I_mul_I]; norm_num
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I,
    hc, zero_smul, add_zero] using h

private lemma wirtingerDerivBar_smulLeftCLM_id (f : 𝓢(ℂ, ℂ)) :
    wirtingerDerivBar (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z) (wirtingerDerivBar f) := by
  have h := wirtingerDerivBar_smulLeftCLM_clm (ContinuousLinearMap.id ℝ ℂ) f
  have hc : (2⁻¹ : ℂ) * ((1 : ℂ) + I * I) = 0 := by rw [Complex.I_mul_I]; norm_num
  simpa only [ContinuousLinearMap.coe_id', id_eq, hc, zero_smul, add_zero] using h

private lemma wirtingerDerivBar_smulLeftCLM_conj (f : 𝓢(ℂ, ℂ)) :
    wirtingerDerivBar (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) (wirtingerDerivBar f) + f := by
  have h := wirtingerDerivBar_smulLeftCLM_clm Complex.conjCLE.toContinuousLinearMap f
  have hc : (2⁻¹ : ℂ) * ((1 : ℂ) + I * (-I)) = 1 := by rw [mul_neg, Complex.I_mul_I]; norm_num
  simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I,
    hc, one_smul] using h

private lemma lineDerivOp_gaussianComplexZero_apply (v z : ℂ) :
    ∂_{v} gaussianComplexZero z =
      (-(2 * (Real.pi : ℂ))) * (z * starRingEnd ℂ v + starRingEnd ℂ z * v) *
        cexp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : (gaussianComplexZero : ℂ → ℂ) =
      fun w : ℂ ↦ cexp (-(2 * (Real.pi : ℂ)) * (w * starRingEnd ℂ w)) := by
    ext w
    rw [gaussianComplexZero_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  rw [hfun]
  have hmul : HasFDerivAt (fun w : ℂ ↦ w * starRingEnd ℂ w)
      (z • Complex.conjCLE.toContinuousLinearMap +
        starRingEnd ℂ z • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).mul Complex.conjCLE.toContinuousLinearMap.hasFDerivAt
  rw [((hmul.const_mul (-(2 * (Real.pi : ℂ)))).cexp).fderiv]
  simp only [smul_apply, add_apply, ContinuousLinearMap.coe_id', id_eq,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, smul_eq_mul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, ofReal_pow]
  ring

private lemma smulLeftCLM_pow_zero (g : ℂ → ℂ) (f : 𝓢(ℂ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ g z ^ 0) f = f := by
  simp only [pow_zero, SchwartzMap.smulLeftCLM_const, one_smul, ContinuousLinearMap.id_apply]

private lemma smulLeftCLM_pow_succ {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (n : ℕ)
    (f : 𝓢(ℂ, ℂ)) :
    SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ g z ^ (n + 1)) f =
      SchwartzMap.smulLeftCLM ℂ g (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ g z ^ n) f) := by
  ext z
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow hg (n + 1)),
    SchwartzMap.smulLeftCLM_apply_apply hg,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow hg n),
    smul_eq_mul, smul_eq_mul, smul_eq_mul, pow_succ', mul_assoc]

/-- Action of `wirtingerDeriv` on `gaussianComplexConjPow n`:
`∂ (conj(z)^n exp(-2π ‖z‖²)) = -2π * conj(z)^(n + 1) exp(-2π ‖z‖²)`. -/
theorem wirtingerDeriv_gaussianComplexConjPow (n : ℕ) :
    wirtingerDeriv (gaussianComplexConjPow n) =
      (-(2 * (Real.pi : ℂ))) • gaussianComplexConjPow (n + 1) := by
  induction n with
  | zero =>
    rw [gaussianComplexConjPow, smulLeftCLM_pow_zero]
    ext z
    rw [wirtingerDeriv_apply, lineDerivOp_gaussianComplexZero_apply,
      lineDerivOp_gaussianComplexZero_apply, smul_apply, smul_eq_mul,
      gaussianComplexConjPow_apply, pow_one, map_one, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; ring
  | succ n ih =>
    have hstep (m : ℕ) : gaussianComplexConjPow (m + 1) =
        SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ starRingEnd ℂ z) (gaussianComplexConjPow m) :=
      smulLeftCLM_pow_succ hasTemperateGrowth_conj_complex m gaussianComplexZero
    rw [hstep n, wirtingerDeriv_smulLeftCLM_conj, ih, map_smul, ← hstep (n + 1)]

/-- Action of `wirtingerDerivBar` on `gaussianComplexPow n`:
`∂̄ (z^n exp(-2π ‖z‖²)) = -2π * z^(n + 1) exp(-2π ‖z‖²)`. -/
theorem wirtingerDerivBar_gaussianComplexPow (n : ℕ) :
    wirtingerDerivBar (gaussianComplexPow n) =
      (-(2 * (Real.pi : ℂ))) • gaussianComplexPow (n + 1) := by
  induction n with
  | zero =>
    rw [gaussianComplexPow, smulLeftCLM_pow_zero]
    ext z
    rw [wirtingerDerivBar_apply, lineDerivOp_gaussianComplexZero_apply,
      lineDerivOp_gaussianComplexZero_apply, smul_apply, smul_eq_mul,
      gaussianComplexPow_apply, pow_one, map_one, Complex.conj_I]
    ring_nf; simp only [Complex.I_sq]; ring
  | succ n ih =>
    have hstep (m : ℕ) : gaussianComplexPow (m + 1) =
        SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z) (gaussianComplexPow m) :=
      smulLeftCLM_pow_succ hasTemperateGrowth_id_complex m gaussianComplexZero
    rw [hstep n, wirtingerDerivBar_smulLeftCLM_id, ih, map_smul, ← hstep (n + 1)]

/-- `gaussianComplexZero` is fixed by `complexFourier`. -/
@[simp]
theorem complexFourier_gaussianComplexZero :
    complexFourier gaussianComplexZero = gaussianComplexZero := by
  ext z
  rw [complexFourier_apply, gaussianComplexZero, SchwartzMap.fourierInv_gaussian,
    SchwartzMap.gaussian_apply]
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdim : (Module.finrank ℝ ℂ : ℂ) = 2 := by
    rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin]
    norm_num
  rw [hdim, div_self (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_one]
  have hpref : (2 : ℂ) * ((Real.pi : ℂ) / (2 * (Real.pi : ℂ))) = 1 := by field_simp [hpi]
  have hnorm : ‖2 * starRingEnd ℂ z‖ = 2 * ‖z‖ := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_conj]
  rw [← mul_assoc, hpref, one_mul, hnorm]
  congr 1
  push_cast
  field_simp [hpi]

/-- Complex Fourier transform of `gaussianComplexConjPow n`:
`complexFourier (conj(z)^n exp(-2π ‖z‖²)) = i^n • (z^n exp(-2π ‖z‖²))`. -/
@[simp]
theorem complexFourier_gaussianComplexConjPow (n : ℕ) :
    complexFourier (gaussianComplexConjPow n) = I ^ n • gaussianComplexPow n := by
  induction n with
  | zero =>
    rw [gaussianComplexConjPow, gaussianComplexPow, smulLeftCLM_pow_zero, smulLeftCLM_pow_zero,
      pow_zero, one_smul, complexFourier_gaussianComplexZero]
  | succ n ih =>
    ext w
    have h1 := congrArg (fun φ : 𝓢(ℂ, ℂ) ↦ complexFourier φ w)
      (wirtingerDeriv_gaussianComplexConjPow n)
    rw [complexFourier_wirtingerDeriv_apply, ih, map_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    rw [smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (show -(2 * (Real.pi : ℂ)) ≠ 0 by simp [Real.pi_ne_zero])
    rw [← h1, gaussianComplexPow_apply, gaussianComplexPow_apply, pow_succ, pow_succ]
    ring

/-- Complex Fourier transform of `gaussianComplexPow n`:
`complexFourier (z^n exp(-2π ‖z‖²)) = i^n • (conj(z)^n exp(-2π ‖z‖²))`. -/
@[simp]
theorem complexFourier_gaussianComplexPow (n : ℕ) :
    complexFourier (gaussianComplexPow n) = I ^ n • gaussianComplexConjPow n := by
  induction n with
  | zero =>
    rw [gaussianComplexConjPow, gaussianComplexPow, smulLeftCLM_pow_zero, smulLeftCLM_pow_zero,
      pow_zero, one_smul, complexFourier_gaussianComplexZero]
  | succ n ih =>
    ext w
    have h1 := congrArg (fun φ : 𝓢(ℂ, ℂ) ↦ complexFourier φ w)
      (wirtingerDerivBar_gaussianComplexPow n)
    rw [complexFourier_wirtingerDerivBar_apply, ih, map_smul, smul_apply, smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    rw [smul_apply, smul_eq_mul]
    apply mul_left_cancel₀ (show -(2 * (Real.pi : ℂ)) ≠ 0 by simp [Real.pi_ne_zero])
    rw [← h1, gaussianComplexConjPow_apply, gaussianComplexConjPow_apply, pow_succ, pow_succ]
    ring

/-- The complex pole-witness Schwartz function `z ↦ z^a * conj(z)^b * exp(-2π ‖z‖²)`. -/
def complexPoleWitness (a b : ℕ) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b) gaussianComplexZero

/-- Value of `complexPoleWitness a b` at `z : ℂ`. -/
@[simp]
theorem complexPoleWitness_apply (a b : ℕ) (z : ℂ) :
    complexPoleWitness a b z =
      z ^ a * (starRingEnd ℂ z) ^ b * cexp (-(2 * (Real.pi : ℂ)) * (‖z‖ : ℂ) ^ 2) := by
  have htg : (fun z : ℂ ↦ z ^ a * (starRingEnd ℂ z) ^ b).HasTemperateGrowth :=
    (hasTemperateGrowth_pow hasTemperateGrowth_id_complex a).mul
      (hasTemperateGrowth_pow hasTemperateGrowth_conj_complex b)
  rw [complexPoleWitness, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul,
    gaussianComplexZero_apply]

private lemma iterate_clm_comm_add_id (D M : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ))
    (hcomm : ∀ f, D (M f) = M (D f) + f) (f : 𝓢(ℂ, ℂ)) (k : ℕ) :
    D^[k + 1] (M f) = M (D^[k + 1] f) + ((k + 1 : ℕ) : ℂ) • D^[k] f := by
  induction k with
  | zero => simpa using hcomm f
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_smul, hcomm]
    ext z
    simp only [Function.iterate_succ_apply', add_apply, smul_apply, smul_eq_mul]
    push_cast
    ring

private lemma iterate_clm_smulLeftCLM_pow_zero (D : 𝓢(ℂ, ℂ) →L[ℂ] 𝓢(ℂ, ℂ))
    {g : ℂ → ℂ} (hg : g.HasTemperateGrowth) (hg0 : g 0 = 0)
    (hcomm : ∀ h : 𝓢(ℂ, ℂ),
      D (SchwartzMap.smulLeftCLM ℂ g h) = SchwartzMap.smulLeftCLM ℂ g (D h) + h)
    (n : ℕ) (f : 𝓢(ℂ, ℂ)) :
    (D^[n] (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ g z ^ n) f)) 0 =
      (n.factorial : ℂ) * f 0 := by
  induction n generalizing f with
  | zero => rw [smulLeftCLM_pow_zero]; simp
  | succ n ih =>
    rw [smulLeftCLM_pow_succ hg,
      iterate_clm_comm_add_id D (SchwartzMap.smulLeftCLM ℂ g) hcomm,
      add_apply, SchwartzMap.smulLeftCLM_apply_apply hg, hg0, zero_smul, zero_add,
      smul_apply, smul_eq_mul, ih, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

private lemma wirtingerDerivBar_smulLeftCLM_pow_id (a : ℕ) (f : 𝓢(ℂ, ℂ)) :
    wirtingerDerivBar (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a) (wirtingerDerivBar f) := by
  induction a generalizing f with
  | zero => rw [smulLeftCLM_pow_zero, smulLeftCLM_pow_zero]
  | succ a ih =>
    rw [smulLeftCLM_pow_succ hasTemperateGrowth_id_complex, wirtingerDerivBar_smulLeftCLM_id, ih,
      ← smulLeftCLM_pow_succ hasTemperateGrowth_id_complex]

private lemma wirtingerDerivBar_iterate_smulLeftCLM_pow_id (a b : ℕ) (f : 𝓢(ℂ, ℂ)) :
    wirtingerDerivBar^[b] (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a) f) =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a) (wirtingerDerivBar^[b] f) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, wirtingerDerivBar_smulLeftCLM_pow_id,
      ← Function.iterate_succ_apply' wirtingerDerivBar b f]

/-- Evaluating `(∂^[a] (∂̄^[b] (complexPoleWitness a b)))` at `0` gives `a! * b!`. -/
theorem wirtingerDeriv_iter_complexPoleWitness_zero (a b : ℕ) :
    (wirtingerDeriv^[a] (wirtingerDerivBar^[b] (complexPoleWitness a b))) 0 =
      (a.factorial : ℂ) * (b.factorial : ℂ) := by
  have hfact : complexPoleWitness a b =
      SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ z ^ a)
        (SchwartzMap.smulLeftCLM ℂ (fun z : ℂ ↦ (starRingEnd ℂ z) ^ b) gaussianComplexZero) := by
    ext z
    rw [complexPoleWitness_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_pow hasTemperateGrowth_id_complex a),
      SchwartzMap.smulLeftCLM_apply_apply
        (hasTemperateGrowth_pow hasTemperateGrowth_conj_complex b),
      smul_eq_mul, smul_eq_mul, gaussianComplexZero_apply, mul_assoc]
  rw [hfact, wirtingerDerivBar_iterate_smulLeftCLM_pow_id,
    iterate_clm_smulLeftCLM_pow_zero wirtingerDeriv hasTemperateGrowth_id_complex rfl
      wirtingerDeriv_smulLeftCLM_id,
    iterate_clm_smulLeftCLM_pow_zero wirtingerDerivBar hasTemperateGrowth_conj_complex
      (map_zero _) wirtingerDerivBar_smulLeftCLM_conj,
    gaussianComplexZero_apply]
  simp

end NumberField.IdelicZeta
