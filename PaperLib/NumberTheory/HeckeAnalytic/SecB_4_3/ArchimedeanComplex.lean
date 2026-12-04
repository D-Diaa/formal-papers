/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.RingTheory.Complex
import TauCeti.Analysis.Fourier.ChangeOfVariables

/-!
# Complex Archimedean local Fourier transform of `log |z|_ℂ`

Complex Archimedean local distribution identity for the Weil explicit formula: the Fourier
transform of `log |z|_ℂ = log (‖z‖ ^ 2)` on `ℂ` with respect to the self-dual additive measure
`|dz ∧ d z̄| = 2 dx dy` and character `z ↦ exp (-4π i Re(z))`, together with its specialization to
complex infinite places of a field.

## Main declarations

* `complexAddMeasure`, `complexLocalFourier`: self-dual additive measure `2 • volume` and local
  Fourier transform on `𝓢(ℂ, ℂ)` (inversion, self-adjointness, Gaussian transform).
* `complexLogNorm`, `complexLogFourierPairing`, `complexMulAction`,
  `complexLogFourierPairing_dilation`: log-norm pairing, character symmetries, and `ℂˣ`-scaling.
* `complexPrincipalValue`, `tendsto_complexPrincipalValue`: regularized principal value of
  `f(z) / ‖z‖ ^ 2` and its cutoff limit as `ε → 0⁺`.
* `integral_complexLogNorm_mul_gaussian_two_pi`, `complexPrincipalValue_gaussian_two_pi`: exact
  evaluations on the self-dual Gaussian `z ↦ exp (-2π ‖z‖ ^ 2)`.
* `complexLogFourierPairing_eq_principalValue`, `two_pi_mul_complexLogFourierPairing_eq`,
  `tendsto_complexLogFourierPairing`, `complexLogFourierPairing_of_apply_zero`: complex
  Archimedean Weil distribution formula in principal-value, cutoff-limit, and `f 0 = 0` forms.
* `complexPlace_logFourierPairing_eq_principalValue`, `tendsto_complexPlace_logFourierPairing`:
  specialization to a complex infinite place `v : NumberField.InfinitePlace F`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set
open scoped ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap Topology

namespace TauCeti.HeckeAnalytic

/-! ### Self-dual additive measure and local Fourier transform on `ℂ` -/

/-- The self-dual additive Tamagawa measure `|dz ∧ d z̄| = 2 dx dy` on `ℂ`. -/
def complexAddMeasure : Measure ℂ := (2 : ℝ≥0∞) • volume

private instance : SFinite complexAddMeasure := by dsimp only [complexAddMeasure]; infer_instance

private lemma integral_complexAddMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : ℂ → E) : ∫ z : ℂ, h z ∂complexAddMeasure = (2 : ℝ) • ∫ z : ℂ, h z := by
  simp [complexAddMeasure, integral_smul_measure]

private lemma integrable_complexAddMeasure_iff {E : Type*} [NormedAddCommGroup E] {h : ℂ → E} :
    Integrable h complexAddMeasure ↔ Integrable h volume := by
  simp [complexAddMeasure, integrable_smul_measure]

private def scaleRealCLE {c : ℝ} (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  { toFun := (c • ·), invFun := (c⁻¹ • ·), map_add' := fun _ _ ↦ smul_add c _ _,
    map_smul' := fun r z ↦ smul_comm c r z, left_inv := inv_smul_smul₀ hc,
    right_inv := smul_inv_smul₀ hc, continuous_toFun := continuous_const_smul c,
    continuous_invFun := continuous_const_smul c⁻¹ }

private def mulLeftCLE (g : ℂˣ) : ℂ ≃L[ℝ] ℂ :=
  { toFun := ((g : ℂ) * ·), invFun := ((g⁻¹ : ℂ) * ·), map_add' := fun _ _ ↦ mul_add (g : ℂ) _ _,
    map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring,
    left_inv := fun _ ↦ by simp, right_inv := fun _ ↦ by simp,
    continuous_toFun := continuous_const.mul continuous_id,
    continuous_invFun := continuous_const.mul continuous_id }

/-- The self-dual local Fourier transform on `𝓢(ℂ, ℂ)` with respect to `complexAddMeasure` and
the additive character `z ↦ exp (-4π i Re(z))`. -/
def complexLocalFourier (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  (2 : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE two_ne_zero) (𝓕 f)

@[simp]
theorem complexLocalFourier_apply (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexLocalFourier f w = 2 * 𝓕 f ((2 : ℝ) • w) := by
  change (2 : ℂ) * (𝓕 f ((2 : ℝ) • w)) = _; rfl

/-- Integral formula for `complexLocalFourier` with respect to `complexAddMeasure` and the
character `z ↦ exp (-4π i Re(z w̄))`. -/
theorem complexLocalFourier_eq_integral (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexLocalFourier f w =
      ∫ z : ℂ, Complex.exp (-4 * Real.pi * Complex.I * (z * star w).re) * f z
        ∂complexAddMeasure := by
  rw [complexLocalFourier_apply, integral_complexAddMeasure, Complex.real_smul,
    SchwartzMap.fourier_coe, Real.fourier_eq]
  norm_num; congr 1 with z
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2; push_cast; ring

/-- Fourier inversion for `complexLocalFourier`: applying it twice reflects the argument. -/
theorem complexLocalFourier_inversion (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexLocalFourier (complexLocalFourier f) z = f (-z) := by
  rw [complexLocalFourier_apply]
  let S := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE two_ne_zero) (𝓕 f)
  change 2 * 𝓕 ((2 : ℂ) • S) ((2 : ℝ) • z) = f (-z)
  rw [FourierTransform.fourier_smul, smul_apply, smul_eq_mul, SchwartzMap.fourier_coe]
  let g : ℂ → ℂ := (𝓕 f : 𝓢(ℂ, ℂ))
  have h2 : (S : ℂ → ℂ) = fun w : ℂ ↦ g ((2 : ℝ) • w) := rfl
  rw [h2, TauCeti.fourier_comp_smul g (2 : ℝ) ((2 : ℝ) • z), Complex.finrank_real_complex,
    inv_smul_smul₀ two_ne_zero, Complex.real_smul,
    show (2 : ℂ) * ((2 : ℂ) * (((|(2 : ℝ) ^ 2|⁻¹ : ℝ) : ℂ) * 𝓕 g z)) = 𝓕 g z by
      norm_num [← mul_assoc],
    show 𝓕 g z = 𝓕⁻ g (-z) by rw [Real.fourierInv_eq_fourier_neg, neg_neg]]
  have hinv := congrArg (fun h : 𝓢(ℂ, ℂ) ↦ h (-z))
    (FourierTransform.fourierInv_fourier_eq (E := 𝓢(ℂ, ℂ)) (F := 𝓢(ℂ, ℂ)) f)
  exact (congrFun (SchwartzMap.fourierInv_coe (𝓕 f)) (-z)).symm.trans hinv

/-- Integrating `complexLocalFourier f` against `complexAddMeasure` recovers `f 0`. -/
theorem integral_complexLocalFourier_eq_zero (f : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, complexLocalFourier f z ∂complexAddMeasure = f 0 := by
  have h := complexLocalFourier_eq_integral (complexLocalFourier f) 0
  rw [complexLocalFourier_inversion, neg_zero] at h; simpa using h.symm

/-- Self-adjointness of `complexLocalFourier` with respect to `complexAddMeasure`. -/
theorem complexLocalFourier_selfAdjoint (f g : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, complexLocalFourier f z * g z ∂complexAddMeasure =
      ∫ z : ℂ, f z * complexLocalFourier g z ∂complexAddMeasure := by
  let gS : 𝓢(ℂ, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleRealCLE (inv_ne_zero two_ne_zero)) g
  have hlhs : ∫ z : ℂ, complexLocalFourier f z * g z ∂complexAddMeasure =
      ∫ u : ℂ, 𝓕 f u * gS u := by
    rw [integral_complexAddMeasure, Complex.real_smul]
    have hcov := Measure.integral_comp_smul (volume : Measure ℂ) (fun u : ℂ ↦ 𝓕 f u * gS u) (2 : ℝ)
    simp only [Complex.finrank_real_complex] at hcov
    rw [show (fun z : ℂ ↦ complexLocalFourier f z * g z) =
        fun z : ℂ ↦ (2 : ℂ) * (𝓕 f ((2 : ℝ) • z) * gS ((2 : ℝ) • z)) by
          ext z; simp [gS, scaleRealCLE, mul_assoc],
      integral_const_mul, hcov, Complex.real_smul]; norm_num; ring
  have hrhs : ∫ z : ℂ, f z * 𝓕 gS z =
      ∫ z : ℂ, f z * complexLocalFourier g z ∂complexAddMeasure := by
    rw [integral_complexAddMeasure, Complex.real_smul, ← integral_const_mul]; congr 1 with z
    rw [SchwartzMap.fourier_coe, complexLocalFourier_apply]
    have hgs : (gS : ℂ → ℂ) = fun u : ℂ ↦ g ((2 : ℝ)⁻¹ • u) := rfl
    rw [hgs, TauCeti.fourier_comp_smul (g : ℂ → ℂ) (2 : ℝ)⁻¹ z, Complex.finrank_real_complex,
      inv_inv, Complex.real_smul, ← SchwartzMap.fourier_coe]; norm_num; ring
  rw [hlhs, SchwartzMap.integral_fourier_mul_eq f gS, hrhs]

/-- The local Fourier transform of `z ↦ exp (-2π t ‖z‖ ^ 2)` (`t > 0`) is
`w ↦ t⁻¹ * exp (-(2π / t) ‖w‖ ^ 2)`. -/
theorem complexLocalFourier_gaussian {t : ℝ} (ht : 0 < t)
    (hb : 0 < (((2 * Real.pi * t : ℝ) : ℂ)).re) (w : ℂ) :
    complexLocalFourier (SchwartzMap.gaussian (V := ℂ) hb) w =
      (t : ℂ)⁻¹ * Complex.exp (-((2 * Real.pi / t : ℝ) : ℂ) * (‖w‖ ^ 2 : ℝ)) := by
  rw [complexLocalFourier_apply, SchwartzMap.fourier_coe, SchwartzMap.coe_gaussian,
    fourier_gaussian_innerProductSpace hb, Complex.finrank_real_complex]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [show (((Real.pi : ℂ) / ((2 * Real.pi * t : ℝ) : ℂ)) ^ ((2 : ℕ) / 2 : ℂ)) =
        (2 * (t : ℂ))⁻¹ by norm_num [Complex.cpow_one]; field_simp [hpi, htC],
    ← mul_assoc, norm_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  · field_simp [htC]
  · congr 1; push_cast; field_simp [hpi, htC]

/-- The standard Gaussian `z ↦ exp (-2π ‖z‖ ^ 2)` is fixed by `complexLocalFourier`. -/
theorem complexLocalFourier_gaussian_one (hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re) :
    complexLocalFourier (SchwartzMap.gaussian (V := ℂ) hb) =
      SchwartzMap.gaussian (V := ℂ) hb := by
  ext w
  have hb' : 0 < (((2 * Real.pi * 1 : ℝ) : ℂ)).re := by simpa using hb
  have h := complexLocalFourier_gaussian one_pos hb' w
  rw [show (SchwartzMap.gaussian (V := ℂ) hb' : 𝓢(ℂ, ℂ)) = SchwartzMap.gaussian (V := ℂ) hb by
    ext z; simp] at h
  simpa [SchwartzMap.gaussian_apply] using h

/-! ### Polar-coordinate radial integration and multiplicative change of variables -/

private lemma lintegral_radial_sq_complexAddMeasure {φ : ℝ → ℝ≥0∞} (hφm : Measurable φ) :
    ∫⁻ z : ℂ, φ (‖z‖ ^ 2) ∂complexAddMeasure =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioi (0 : ℝ), φ u := by
  rw [complexAddMeasure, lintegral_smul_measure, ← Complex.lintegral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p hp ↦ by simp [abs_of_pos hp.1] : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 • φ (‖Complex.polarCoord.symm p‖ ^ 2) =
          (ENNReal.ofReal p.1 * φ (p.1 ^ 2)) * 1),
    Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_mul (μ := volume.restrict (Ioi (0 : ℝ)))
      (ν := volume.restrict (Ioo (-Real.pi) Real.pi))
      (f := fun r : ℝ ↦ ENNReal.ofReal r * φ (r ^ 2)) (g := fun _ : ℝ ↦ (1 : ℝ≥0∞))
      (ENNReal.measurable_ofReal.mul (hφm.comp (measurable_id.pow_const 2))).aemeasurable
      aemeasurable_const,
    setLIntegral_one, Real.volume_Ioo, show Real.pi - -Real.pi = 2 * Real.pi by ring]
  have himg : (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext u; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ by positivity,
      fun hu ↦ ⟨√u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩⟩
  have hsq : ∫⁻ u in Ioi (0 : ℝ), φ u =
      (2 : ℝ≥0∞) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * φ (r ^ 2) := by
    calc ∫⁻ u in Ioi (0 : ℝ), φ u
        = ∫⁻ u in (fun r : ℝ ↦ r ^ 2) '' Ioi (0 : ℝ), φ u := by rw [himg]
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal |2 * r| * φ (r ^ 2) :=
            lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
              (fun r _ ↦ by simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt)
              (fun x hx y hy hxy ↦ by nlinarith [mem_Ioi.mp hx, mem_Ioi.mp hy]) φ
      _ = ∫⁻ r in Ioi (0 : ℝ), (2 : ℝ≥0∞) * (ENNReal.ofReal r * φ (r ^ 2)) :=
            setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
              rw [abs_of_pos (mul_pos two_pos hr), ENNReal.ofReal_mul zero_le_two,
                ENNReal.ofReal_ofNat, mul_assoc]
      _ = (2 : ℝ≥0∞) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * φ (r ^ 2) :=
            lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)
  rw [hsq, smul_eq_mul]; ring

private lemma integral_radial_sq_complexAddMeasure {L : Type*} [RCLike L] (φ : ℝ → L) :
    ∫ z : ℂ, φ (‖z‖ ^ 2) ∂complexAddMeasure =
      ((2 * Real.pi : ℝ) : L) * ∫ u in Ioi (0 : ℝ), φ u := by
  rw [integral_complexAddMeasure, ← Complex.integral_comp_polarCoord_symm]
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
      (fun p hp ↦ by simp [abs_of_pos hp.1, RCLike.real_smul_eq_coe_mul] :
        ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
          p.1 • φ (‖Complex.polarCoord.symm p‖ ^ 2) = ((p.1 : L) * φ (p.1 ^ 2)) * (1 : L)),
    Measure.volume_eq_prod, setIntegral_prod_mul (fun r : ℝ ↦ (r : L) * φ (r ^ 2))
      (fun _ : ℝ ↦ (1 : L)) (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)]
  simp only [setIntegral_const, mul_one, Measure.real_def, Real.volume_Ioo,
    show Real.pi - -Real.pi = 2 * Real.pi by ring,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, RCLike.real_smul_eq_coe_mul]
  have hsub : ∫ r in Ioi (0 : ℝ), (2 * r) • φ (r ^ 2) = ∫ u in Ioi (0 : ℝ), φ u := by
    rw [← integral_comp_rpow_Ioi_of_pos (g := φ) (p := 2) zero_lt_two]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  have h2 : ∫ r in Ioi (0 : ℝ), (2 * r) • φ (r ^ 2) =
      (2 : L) * ∫ r in Ioi (0 : ℝ), (r : L) * φ (r ^ 2) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
      rw [RCLike.real_smul_eq_coe_mul]; push_cast; ring
  rw [← hsub, h2]; push_cast; ring

private lemma integrable_radial_sq_complexAddMeasure_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {φ : ℝ → E} (hφm : Measurable φ) :
    Integrable (fun z : ℂ ↦ φ (‖z‖ ^ 2)) complexAddMeasure ↔ IntegrableOn φ (Ioi (0 : ℝ)) := by
  refine ⟨fun h ↦ ⟨hφm.aestronglyMeasurable, ?_⟩,
    fun h ↦ ⟨(hφm.comp (continuous_norm.pow 2).measurable).aestronglyMeasurable, ?_⟩⟩
  · have hfin := h.hasFiniteIntegral
    rw [HasFiniteIntegral, lintegral_radial_sq_complexAddMeasure hφm.eNorm] at hfin
    rcases ENNReal.mul_lt_top_iff.mp hfin with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'
    · rw [HasFiniteIntegral, h0]; exact ENNReal.zero_lt_top
  · rw [HasFiniteIntegral, lintegral_radial_sq_complexAddMeasure hφm.eNorm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.hasFiniteIntegral

private lemma ae_ne_zero_complexAddMeasure : ∀ᵐ z : ℂ ∂complexAddMeasure, z ≠ 0 := by
  have h := lintegral_radial_sq_complexAddMeasure (φ := Set.indicator {0} (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator (measurableSet_singleton 0))
  have hind : (fun z : ℂ ↦ Set.indicator {0} (fun _ ↦ (1 : ℝ≥0∞)) (‖z‖ ^ 2)) =
      Set.indicator ({0} : Set ℂ) (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext z; by_cases hz : z = 0 <;> simp [hz]
  rw [hind, lintegral_indicator (measurableSet_singleton 0), setLIntegral_one,
    lintegral_indicator (measurableSet_singleton 0), setLIntegral_one,
    Measure.restrict_apply (measurableSet_singleton 0),
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero] at h
  rw [ae_iff]; simpa using h

private lemma integral_comp_mul_complexAddMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℂˣ) (h : ℂ → E) :
    ∫ z : ℂ, h ((g : ℂ) * z) ∂complexAddMeasure =
      (‖(g : ℂ)‖ ^ 2)⁻¹ • ∫ z : ℂ, h z ∂complexAddMeasure := by
  rw [integral_complexAddMeasure, integral_complexAddMeasure, smul_comm]; congr 1
  have hdet : (mulLeftCLE g).toLinearEquiv.toLinearMap.det = ‖(g : ℂ)‖ ^ 2 := by
    have hlm : (mulLeftCLE g).toLinearEquiv.toLinearMap = Algebra.lmul ℝ ℂ (g : ℂ) := by ext z; rfl
    rw [hlm, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
  have hcov := integral_map_equiv (μ := (volume : Measure ℂ))
    (mulLeftCLE g).toHomeomorph.toMeasurableEquiv h
  simp only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph] at hcov
  have hgn : 0 < ‖(g : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr g.ne_zero)
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (by rw [hdet]; exact hgn.ne')
  simp only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv] at hmap
  change ∫ z : ℂ, h (mulLeftCLE g z) = _
  rw [← hcov, hmap, integral_smul_measure, hdet]; simp [abs_of_pos hgn]

/-- The multiplicative action `f_g(z) = f(g⁻¹ * z)` of `ℂˣ` on `𝓢(ℂ, ℂ)`. -/
def complexMulAction (g : ℂˣ) (f : 𝓢(ℂ, ℂ)) : 𝓢(ℂ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (mulLeftCLE g⁻¹) f

@[simp]
theorem complexMulAction_apply (g : ℂˣ) (f : 𝓢(ℂ, ℂ)) (z : ℂ) :
    complexMulAction g f z = f ((g⁻¹ : ℂ) * z) := by
  change f (((g⁻¹ : ℂˣ) : ℂ) * z) = f ((g⁻¹ : ℂ) * z); simp

/-- Transformation law of `complexLocalFourier` under the multiplicative action of `ℂˣ`. -/
theorem complexLocalFourier_complexMulAction (g : ℂˣ) (f : 𝓢(ℂ, ℂ)) (w : ℂ) :
    complexLocalFourier (complexMulAction g f) w =
      (‖(g : ℂ)‖ ^ 2 : ℂ) * complexLocalFourier f (star (g : ℂ) * w) := by
  rw [complexLocalFourier_eq_integral, complexLocalFourier_eq_integral]
  have hre (z : ℂ) : (z * star w).re = ((((g⁻¹ : ℂˣ) : ℂ) * z) * star (star (g : ℂ) * w)).re := by
    rw [show (((g⁻¹ : ℂˣ) : ℂ) * z) * star (star (g : ℂ) * w) = z * star w by
      rw [star_mul, star_star]; calc ((g⁻¹ : ℂˣ) : ℂ) * z * (star w * (g : ℂ))
          = (((g⁻¹ : ℂˣ) : ℂ) * (g : ℂ)) * (z * star w) := by ring
        _ = z * star w := by simp]
  let H : ℂ → ℂ := fun u ↦
    Complex.exp (-4 * Real.pi * Complex.I * (u * star (star (g : ℂ) * w)).re) * f u
  rw [show (fun z : ℂ ↦ Complex.exp (-4 * Real.pi * Complex.I * (z * star w).re) *
        complexMulAction g f z) = fun z : ℂ ↦ H (((g⁻¹ : ℂˣ) : ℂ) * z) by
      ext z; simp only [H, complexMulAction_apply, hre z, Units.val_inv_eq_inv_val],
    integral_comp_mul_complexAddMeasure g⁻¹ H, Complex.real_smul,
    show ‖((g⁻¹ : ℂˣ) : ℂ)‖ = ‖(g : ℂ)‖⁻¹ by simp, inv_pow, inv_inv]
  push_cast; rfl

/-! ### Normalized complex log-norm, Fourier pairing, symmetries, and scaling law -/

/-- The normalized complex log-norm `z ↦ Real.log (‖z‖ ^ 2) = log |z|_ℂ`. -/
def complexLogNorm (z : ℂ) : ℝ := Real.log (‖z‖ ^ 2)

private lemma integrableOn_radial_Ioc_complexAddMeasure {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ0 : φ 0 = 0) (hint : IntegrableOn φ (Ioc 0 1)) :
    IntegrableOn (fun z : ℂ ↦ φ (‖z‖ ^ 2)) {z : ℂ | ‖z‖ ^ 2 ≤ 1} complexAddMeasure := by
  have hm : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ 1} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  rw [← integrable_indicator_iff hm]
  have hind : Set.indicator {z : ℂ | ‖z‖ ^ 2 ≤ 1} (fun z : ℂ ↦ φ (‖z‖ ^ 2)) =
      fun z : ℂ ↦ Set.indicator (Ioc 0 1) φ (‖z‖ ^ 2) := by
    ext z; by_cases hz0 : z = 0
    · simp [hz0, hφ0]
    · have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz0)
      by_cases hle : ‖z‖ ^ 2 ≤ 1
      · have hmem : ‖z‖ ^ 2 ∈ Ioc (0 : ℝ) 1 := ⟨hpos, hle⟩
        rw [Set.indicator_of_mem hle, Set.indicator_of_mem hmem]
      · have hnmem : ‖z‖ ^ 2 ∉ Ioc (0 : ℝ) 1 := fun h ↦ hle h.2
        rw [Set.indicator_of_notMem hle, Set.indicator_of_notMem hnmem]
  rw [hind]
  refine (integrable_radial_sq_complexAddMeasure_iff (hφm.indicator measurableSet_Ioc)).mpr ?_
  rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
  change Integrable φ ((volume.restrict (Ioi 0)).restrict (Ioc 0 1))
  rw [Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr Ioc_subset_Ioi_self]
  exact hint

/-- For every Schwartz function `f : 𝓢(ℂ, ℂ)`, `z ↦ complexLogNorm z * f z` is integrable with
respect to `complexAddMeasure`. -/
theorem integrable_complexLogNorm_mul_schwartz (f : 𝓢(ℂ, ℂ)) :
    Integrable (fun z : ℂ ↦ (complexLogNorm z : ℂ) * f z) complexAddMeasure := by
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hmeas_ball : MeasurableSet {z : ℂ | ‖z‖ ^ 2 ≤ 1} :=
    (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
  have hball : IntegrableOn (fun z : ℂ ↦ |complexLogNorm z|) {z : ℂ | ‖z‖ ^ 2 ≤ 1}
      complexAddMeasure :=
    integrableOn_radial_Ioc_complexAddMeasure (continuous_abs.measurable.comp Real.measurable_log)
      (by simp) (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.abs
  have hdom1 := (integrable_indicator_iff hmeas_ball).mpr (hball.const_mul C)
  have hdom2 := integrable_complexAddMeasure_iff.mpr (f.integrable_pow_mul volume 2)
  refine (hdom1.add hdom2).mono' ((Complex.continuous_ofReal.measurable.comp
      (Real.measurable_log.comp (continuous_norm.pow 2).measurable)).mul
      f.continuous.measurable).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Pi.add_apply]
  by_cases hle : ‖z‖ ^ 2 ≤ 1
  · rw [Set.indicator_of_mem hle]
    have hfC : ‖f z‖ ≤ C := by simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 f z
    have h1 : |complexLogNorm z| * ‖f z‖ ≤ C * |complexLogNorm z| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hfC (abs_nonneg _)
    linarith [mul_nonneg (sq_nonneg ‖z‖) (norm_nonneg (f z))]
  · have hlt : 1 < ‖z‖ ^ 2 := lt_of_not_ge hle
    rw [Set.indicator_of_notMem hle, zero_add]
    have hlog : |complexLogNorm z| ≤ ‖z‖ ^ 2 := by
      rw [complexLogNorm, abs_of_nonneg (Real.log_nonneg hlt.le)]
      linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hlt)]
    exact mul_le_mul_of_nonneg_right hlog (norm_nonneg (f z))

/-- The pairing of `complexLogNorm` with `complexLocalFourier f` against `complexAddMeasure`. -/
def complexLogFourierPairing (f : 𝓢(ℂ, ℂ)) : ℂ :=
  ∫ z : ℂ, (complexLogNorm z : ℂ) * complexLocalFourier f z ∂complexAddMeasure

/-- Replacing the frequency argument `z` by `-z` leaves `complexLogFourierPairing` unchanged. -/
theorem complexLogFourierPairing_eq_neg (f : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, (complexLogNorm z : ℂ) * complexLocalFourier f (-z) ∂complexAddMeasure =
      complexLogFourierPairing f := by
  rw [complexLogFourierPairing, integral_complexAddMeasure, integral_complexAddMeasure]; congr 1
  let e := LinearIsometryEquiv.neg ℝ (E := ℂ)
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
    (fun z : ℂ ↦ (complexLogNorm z : ℂ) * complexLocalFourier f z)]
  congr 1 with z; simp [e, complexLogNorm]

/-- Replacing `Re(z w̄)` by `Re(z w)` in the additive character leaves `complexLogFourierPairing`
unchanged. -/
theorem complexLogFourierPairing_eq_star (f : 𝓢(ℂ, ℂ)) :
    ∫ z : ℂ, (complexLogNorm z : ℂ) *
        (∫ w : ℂ, Complex.exp (-4 * Real.pi * Complex.I * (z * w).re) * f w
          ∂complexAddMeasure) ∂complexAddMeasure =
      complexLogFourierPairing f := by
  have hstar (z : ℂ) :
      ∫ w : ℂ, Complex.exp (-4 * Real.pi * Complex.I * (z * w).re) * f w ∂complexAddMeasure =
        complexLocalFourier f (star z) := by
    rw [complexLocalFourier_eq_integral]; congr 1 with w; rw [star_star, mul_comm w z]
  simp_rw [hstar]
  rw [complexLogFourierPairing, integral_complexAddMeasure, integral_complexAddMeasure]; congr 1
  rw [← Complex.conjLIE.measurePreserving.integral_comp
    Complex.conjLIE.toHomeomorph.measurableEmbedding
    (fun z : ℂ ↦ (complexLogNorm z : ℂ) * complexLocalFourier f z)]
  congr 1 with z; simp [complexLogNorm]

/-- Scaling law for `complexLogFourierPairing` under the multiplicative action of `ℂˣ`. -/
theorem complexLogFourierPairing_dilation (g : ℂˣ) (f : 𝓢(ℂ, ℂ)) :
    complexLogFourierPairing (complexMulAction g f) =
      complexLogFourierPairing f - (complexLogNorm g : ℂ) * f 0 := by
  unfold complexLogFourierPairing; simp_rw [complexLocalFourier_complexMulAction g f]
  let gstar : ℂˣ := Units.mk0 (star (g : ℂ)) (by simp [g.ne_zero])
  let K : ℂ → ℂ := fun u ↦
    (complexLogNorm (((gstar⁻¹ : ℂˣ) : ℂ) * u) : ℂ) * complexLocalFourier f u
  have hsub :
      (fun z : ℂ ↦ (complexLogNorm z : ℂ) *
          ((‖(g : ℂ)‖ ^ 2 : ℂ) * complexLocalFourier f (star (g : ℂ) * z))) =
      fun z : ℂ ↦ (‖(g : ℂ)‖ ^ 2 : ℂ) * K ((gstar : ℂ) * z) := by
    ext z
    have hK : K ((gstar : ℂ) * z) =
        (complexLogNorm z : ℂ) * complexLocalFourier f (star (g : ℂ) * z) := by
      dsimp only [K]
      rw [show ((gstar⁻¹ : ℂˣ) : ℂ) * ((gstar : ℂ) * z) = z by
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]]; rfl
    rw [hK]; ring
  rw [hsub, integral_const_mul, integral_comp_mul_complexAddMeasure gstar K,
    show ‖(gstar : ℂ)‖ = ‖(g : ℂ)‖ by simp [gstar], Complex.real_smul]
  have hgn : (‖(g : ℂ)‖ ^ 2 : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr g.ne_zero)).ne'
  rw [← mul_assoc, show (‖(g : ℂ)‖ ^ 2 : ℂ) * (((‖(g : ℂ)‖ ^ 2)⁻¹ : ℝ) : ℂ) = 1 by
    push_cast; field_simp [hgn], one_mul]
  have hae : ∀ᵐ u ∂complexAddMeasure,
      K u = (complexLogNorm u : ℂ) * complexLocalFourier f u -
          (complexLogNorm g : ℂ) * complexLocalFourier f u := by
    filter_upwards [ae_ne_zero_complexAddMeasure] with u hu
    have hlog :
        complexLogNorm (((gstar⁻¹ : ℂˣ) : ℂ) * u) = complexLogNorm u - complexLogNorm g := by
      simp only [complexLogNorm, norm_mul, show ‖((gstar⁻¹ : ℂˣ) : ℂ)‖ = ‖(g : ℂ)‖⁻¹ by
        simp [gstar], ← div_eq_inv_mul, div_pow]
      exact Real.log_div (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'
        (sq_pos_of_pos (norm_pos_iff.mpr g.ne_zero)).ne'
    simp only [K, hlog]; push_cast; ring
  rw [integral_congr_ae hae, integral_sub
    (integrable_complexLogNorm_mul_schwartz (complexLocalFourier f))
    ((integrable_complexAddMeasure_iff.mpr (complexLocalFourier f).integrable).const_mul _),
    integral_const_mul, integral_complexLocalFourier_eq_zero]

/-! ### Regularized principal value on `ℂ` -/

/-- The regularized principal value of `f(z) / ‖z‖ ^ 2` against `complexAddMeasure`. -/
def complexPrincipalValue (f : 𝓢(ℂ, ℂ)) : ℂ :=
  (∫ z in {z : ℂ | ‖z‖ ^ 2 ≤ 1}, (f z - f 0) / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure) +
    ∫ z in {z : ℂ | 1 < ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure

private lemma integrableOn_sub_zero_div_norm_sq (f : 𝓢(ℂ, ℂ)) :
    IntegrableOn (fun z : ℂ ↦ (f z - f 0) / (‖z‖ ^ 2 : ℂ))
      {z : ℂ | ‖z‖ ^ 2 ≤ 1} complexAddMeasure := by
  have hinv : IntegrableOn (fun z : ℂ ↦ ‖z‖⁻¹) {z : ℂ | ‖z‖ ^ 2 ≤ 1} complexAddMeasure := by
    have h := integrableOn_radial_Ioc_complexAddMeasure (measurable_id.pow_const (-(1 / 2 : ℝ)))
      (by simp) (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).1
    refine h.congr_fun (fun z _ ↦ ?_)
      (isClosed_le (continuous_norm.pow 2) continuous_const).measurableSet
    dsimp only [id_eq]
    by_cases hz : z = 0
    · simp [hz]
    · rw [Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg z)]
  let C : ℝ := SchwartzMap.seminorm ℝ 0 1 f
  refine (hinv.const_mul C).mono' ((f.continuous.sub continuous_const).measurable.div
      ((Complex.continuous_ofReal.comp continuous_norm).pow 2).measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z = 0
  · simp [hz]
  · have hlip : ‖f z - f 0‖ ≤ C * ‖z‖ := by
      simpa [sub_zero] using Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ ↦ f.differentiableAt) (fun x _ ↦ by
          simpa [C, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℝ 0 1 f x)
        convex_univ (mem_univ 0) (mem_univ z)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
    exact (div_le_div_of_nonneg_right hlip (sq_nonneg _)).trans_eq
      (by field_simp [(norm_pos_iff.mpr hz).ne'])

private lemma integrableOn_div_norm_sq_of_pos (f : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun z : ℂ ↦ f z / (‖z‖ ^ 2 : ℂ))
      {z : ℂ | ε ≤ ‖z‖ ^ 2} complexAddMeasure := by
  refine ((integrable_complexAddMeasure_iff.mpr f.integrable.norm).integrableOn.const_mul ε⁻¹).mono'
    ((f.continuous.measurable.div
      ((Complex.continuous_ofReal.comp continuous_norm).pow 2).measurable).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem
    (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet] with z hz
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε hz) (norm_nonneg (f z))

private lemma integral_annulus_inv_norm_sq {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1}, (‖z‖ ^ 2 : ℂ)⁻¹ ∂complexAddMeasure =
      -(2 * Real.pi : ℂ) * (Real.log ε : ℂ) := by
  have hm : MeasurableSet {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} :=
    ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
      (isClosed_le (continuous_norm.pow 2) continuous_const)).measurableSet
  rw [← integral_indicator hm,
    show Set.indicator {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} (fun z : ℂ ↦ (‖z‖ ^ 2 : ℂ)⁻¹) =
        fun z : ℂ ↦ Set.indicator (Icc ε 1) (fun u : ℝ ↦ (u : ℂ)⁻¹) (‖z‖ ^ 2) by
      ext z; by_cases hz : ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]; push_cast; rfl
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz],
    integral_radial_sq_complexAddMeasure, setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr (fun u (hu : u ∈ Icc ε 1) ↦ hε.trans_le hu.1),
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hε1,
    show ∫ u in ε..1, (u : ℂ)⁻¹ = ((∫ u in ε..1, u⁻¹ : ℝ) : ℂ) by
      simpa [Complex.ofReal_inv] using intervalIntegral.integral_ofReal (f := fun u : ℝ ↦ u⁻¹)
        (a := ε) (b := 1),
    integral_inv_of_pos hε one_pos]
  simp

/-- The regularized cutoff integral `(∫_{ε ≤ ‖z‖²} f z / ‖z‖² dμ) + 2π f 0 log ε` converges to
`complexPrincipalValue f` as `ε → 0⁺`. -/
theorem tendsto_complexPrincipalValue (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        (∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure) +
          (2 * Real.pi : ℂ) * f 0 * (Real.log ε : ℂ))
      (𝓝[>] 0) (𝓝 (complexPrincipalValue f)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure) +
          (2 * Real.pi : ℂ) * f 0 * (Real.log ε : ℂ) =
        (∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1}, (f z - f 0) / (‖z‖ ^ 2 : ℂ)
            ∂complexAddMeasure) +
          ∫ z in {z : ℂ | 1 < ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hsplit : {z : ℂ | ε ≤ ‖z‖ ^ 2} =
        {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ∪ {z : ℂ | 1 < ‖z‖ ^ 2} := by
      ext z; simp only [mem_union, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ (le_or_gt (‖z‖ ^ 2) 1).imp (fun h1 ↦ ⟨h, h1⟩) id,
        fun h ↦ h.elim And.left (fun h1 ↦ le_of_lt (hε.2.trans h1))⟩
    have hdisj : Disjoint {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} {z : ℂ | 1 < ‖z‖ ^ 2} :=
      Set.disjoint_left.mpr fun _ hz1 hz2 ↦ not_lt_of_ge hz1.2 hz2
    have hm1 : MeasurableSet {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} :=
      ((isClosed_le continuous_const (continuous_norm.pow 2)).inter
        (isClosed_le (continuous_norm.pow 2) continuous_const)).measurableSet
    have hm2 : MeasurableSet {z : ℂ | 1 < ‖z‖ ^ 2} :=
      (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
    have hint_all := integrableOn_div_norm_sq_of_pos f hε.1
    rw [hsplit, setIntegral_union hdisj hm2 (hint_all.mono_set (fun _ hz ↦ hz.1))
      (hint_all.mono_set (fun _ hz ↦ le_of_lt (hε.2.trans hz)))]
    have hfin : complexAddMeasure {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} < ⊤ :=
      (measure_mono (fun z hz ↦ by
        simp only [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg z, hz.2] :
        {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ Metric.closedBall 0 1)).trans_lt
        (by simp [complexAddMeasure, ENNReal.mul_lt_top, measure_closedBall_lt_top])
    have hconst_int : IntegrableOn (fun z : ℂ ↦ f 0 * (‖z‖ ^ 2 : ℂ)⁻¹)
        {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} complexAddMeasure := by
      refine (integrableOn_const (C := ‖f 0‖ * ε⁻¹) (hs := hfin.ne)).mono'
        (measurable_const.mul
          (((Complex.continuous_ofReal.comp continuous_norm).pow 2).measurable.inv)
          |>.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hm1] with z hz
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hε.1 hz.1) (norm_nonneg (f 0))
    have hsub3 : {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1} ⊆ {z : ℂ | ‖z‖ ^ 2 ≤ 1} := fun _ hz ↦ hz.2
    rw [show (fun z : ℂ ↦ f z / (‖z‖ ^ 2 : ℂ)) =
          fun z : ℂ ↦ (f z - f 0) / (‖z‖ ^ 2 : ℂ) + f 0 * (‖z‖ ^ 2 : ℂ)⁻¹ by ext z; ring,
      integral_add ((integrableOn_sub_zero_div_norm_sq f).mono_set hsub3)
        hconst_int, integral_const_mul, integral_annulus_inv_norm_sq hε.1 hε.2.le]; ring
  rw [tendsto_congr' heq]; refine Tendsto.add ?_ tendsto_const_nhds
  let μ := complexAddMeasure.restrict {z : ℂ | ‖z‖ ^ 2 ≤ 1}
  have hrew (ε : ℝ) :
      ∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 ≤ 1}, (f z - f 0) / (‖z‖ ^ 2 : ℂ)
        ∂complexAddMeasure =
      ∫ z, Set.indicator {z : ℂ | ε ≤ ‖z‖ ^ 2} (fun z : ℂ ↦ (f z - f 0) / (‖z‖ ^ 2 : ℂ)) z ∂μ := by
    have hm : MeasurableSet {z : ℂ | ε ≤ ‖z‖ ^ 2} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
    rw [integral_indicator hm]; dsimp only [μ]; rw [Measure.restrict_restrict hm]; rfl
  simp_rw [hrew]
  refine tendsto_integral_filter_of_dominated_convergence
      (fun z : ℂ ↦ ‖(f z - f 0) / (‖z‖ ^ 2 : ℂ)‖)
      (Filter.Eventually.of_forall fun ε ↦ ((f.continuous.sub continuous_const).measurable.div
        ((Complex.continuous_ofReal.comp continuous_norm).pow 2).measurable).indicator
        (isClosed_le continuous_const
          (continuous_norm.pow 2)).measurableSet |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun z ↦ by
        by_cases h : ε ≤ ‖z‖ ^ 2
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
      (integrableOn_sub_zero_div_norm_sq f).norm ?_
  filter_upwards [ae_restrict_of_ae ae_ne_zero_complexAddMeasure] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (sq_pos_of_pos (norm_pos_iff.mpr hz))] with ε hε; simp [hε.2.le]

/-! ### Exponential integral helpers and self-dual Gaussian evaluations -/

private lemma integrableOn_exp_neg_mul_div_Ioi {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) / t) (Ioi ε) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t)) (Ioi ε) := by
    have hderiv : ∀ t ∈ Ici ε,
        HasDerivAt (fun x : ℝ ↦ -c⁻¹ * Real.exp (-c * x)) (Real.exp (-c * t)) t := fun t _ ↦ by
      convert ((Real.hasDerivAt_exp (-c * t)).comp t
        ((hasDerivAt_id t).const_mul (-c))).const_mul (-c⁻¹) using 1
      · ext x; simp
      · field_simp [hc.ne']
    exact integrableOn_Ioi_deriv_of_nonneg' hderiv (fun _ _ ↦ (Real.exp_pos _).le) (by
      simpa using (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)).const_mul (-c⁻¹))
  refine (h1.const_mul ε⁻¹).mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.div
      measurable_id).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le (hε.trans ht).le),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hε (mem_Ioi.mp ht).le) (Real.exp_pos _).le

private lemma integral_Ioi_exp_neg_mul_div {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t in Ioi ε, Real.exp (-c * t) / t = ∫ u in Ioi (c * ε), Real.exp (-u) / u := by
  rw [← integral_comp_mul_left_Ioi' (fun u : ℝ ↦ Real.exp (-u) / u) ε hc,
    smul_eq_mul, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [neg_mul]; field_simp [hc.ne', (hε.trans ht).ne']

private lemma integrableOn_log_mul_exp_neg_Ioi :
    IntegrableOn (fun v : ℝ ↦ Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [(Ioc_union_Ioi_eq_Ioi zero_le_one).symm, integrableOn_union]
  constructor
  · refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).1.abs.mono'
      (Real.measurable_log.mul (Real.continuous_exp.comp continuous_neg).measurable
        |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [hv.1]))
  · have h1 : IntegrableOn (fun v : ℝ ↦ v * Real.exp (-v)) (Ioi 1) :=
      ((Real.GammaIntegral_convergent (s := 2) (by norm_num)).mono_set
        (Ioi_subset_Ioi zero_le_one)).congr_fun (fun v _ ↦ by
          dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, mul_comm])
        measurableSet_Ioi
    refine h1.mono' (Real.measurable_log.mul (Real.continuous_exp.comp continuous_neg).measurable
        |>.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg (Real.log_nonneg (mem_Ioi.mp hv).le)]
    exact mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans hv)]) (Real.exp_pos _).le

private lemma tendsto_integral_Ioi_exp_neg_div_add_log :
    Tendsto (fun a : ℝ ↦ (∫ v in Ioi a, Real.exp (-v) / v) + Real.log a)
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  have heq : ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ v in Ioi a, Real.exp (-v) / v) + Real.log a =
        (1 - Real.exp (-a)) * Real.log a + ∫ v in Ioi a, Real.log v * Real.exp (-v) := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := mem_Ioi.mp ha
    have hderiv : ∀ v ∈ Ici a,
        HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * Real.log x)
          (Real.exp (-v) / v - Real.log v * Real.exp (-v)) v := fun v hv ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-v)) v := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-v)).comp v (hasDerivAt_neg v)
      convert h1.mul (Real.hasDerivAt_log (ha_pos.trans_le hv).ne') using 1; ring
    have htop : Tendsto (fun x : ℝ ↦ Real.exp (-x) * Real.log x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.log_nonneg hx)),
        pow_one, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hx)]) (Real.exp_pos _).le
    have hint1 : IntegrableOn (fun v : ℝ ↦ Real.exp (-v) / v) (Ioi a) := by
      simpa [one_mul] using integrableOn_exp_neg_mul_div_Ioi one_pos ha_pos
    have hint2 := integrableOn_log_mul_exp_neg_Ioi.mono_set (Ioi_subset_Ioi ha_pos.le)
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub hint2) htop
    rw [integral_sub hint1 hint2, zero_sub] at hftc; linarith
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun a : ℝ ↦ (1 - Real.exp (-a)) * Real.log a) (𝓝[>] 0) (𝓝 0) := by
    have hml : Tendsto (fun a : ℝ ↦ |Real.log a * a|) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.rpow_one] using (tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one).abs
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
    rw [Real.norm_eq_abs, abs_mul, abs_mul, mul_comm |Real.log a|]
    have hbd : |1 - Real.exp (-a)| ≤ |a| := by
      have hge : 1 - a ≤ Real.exp (-a) := by linarith [Real.add_one_le_exp (-a)]
      have hle : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ha.1])
      rw [abs_of_nonneg (by linarith), abs_of_pos ha.1]; linarith
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  have h2 : Tendsto (fun a : ℝ ↦ ∫ v in Ioi a, Real.log v * Real.exp (-v))
      (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
    rw [Real.eulerMascheroniConstant_eq_neg_integral_log, neg_neg]
    have hrew : ∀ a > (0 : ℝ),
        ∫ v in Ioi a, Real.log v * Real.exp (-v) =
          ∫ v in Ioi (0 : ℝ), Set.indicator (Ioi a) (fun x ↦ Real.log x * Real.exp (-x)) v :=
      fun a ha ↦ by
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr (Ioi_subset_Ioi ha.le)]
    refine Tendsto.congr'
      (by filter_upwards [self_mem_nhdsWithin] with a ha using (hrew a ha).symm) ?_
    refine tendsto_integral_filter_of_dominated_convergence
        (fun v : ℝ ↦ ‖Real.log v * Real.exp (-v)‖)
        (Filter.Eventually.of_forall fun a ↦ ((Real.measurable_log.mul
          (Real.continuous_exp.comp continuous_neg).measurable).indicator
          measurableSet_Ioi).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun a ↦ Filter.Eventually.of_forall fun v ↦ by
          by_cases h : a < v
          · rw [Set.indicator_of_mem h]
          · rw [Set.indicator_of_notMem h, norm_zero]; exact norm_nonneg _)
        integrableOn_log_mul_exp_neg_Ioi.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (mem_Ioi.mp hv)] with a ha; simp [ha.2]
  simpa using h1.add h2

private lemma tendsto_two_pi_mul_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ 2 * Real.pi * ε) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by
      have hc : Tendsto (fun ε : ℝ ↦ 2 * Real.pi * ε) (𝓝 0) (𝓝 (2 * Real.pi * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with ε hε; exact mul_pos Real.two_pi_pos hε)

/-- Evaluation of the log-norm integral against the self-dual Gaussian `z ↦ exp (-2π ‖z‖ ^ 2)`. -/
theorem integral_complexLogNorm_mul_gaussian_two_pi (hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re) :
    ∫ z : ℂ, (complexLogNorm z : ℂ) * SchwartzMap.gaussian (V := ℂ) hb z ∂complexAddMeasure =
      -((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
  rw [show (fun z : ℂ ↦ (complexLogNorm z : ℂ) * SchwartzMap.gaussian (V := ℂ) hb z) =
        fun z : ℂ ↦ ((Real.log (‖z‖ ^ 2) * Real.exp (-2 * Real.pi * ‖z‖ ^ 2) : ℝ) : ℂ) by
      ext z; simp only [complexLogNorm, SchwartzMap.gaussian_apply, Complex.ofReal_mul,
        Complex.ofReal_exp]; congr 2; push_cast; ring,
    integral_radial_sq_complexAddMeasure (fun u : ℝ ↦
      ((Real.log u * Real.exp (-2 * Real.pi * u) : ℝ) : ℂ)),
    integral_complex_ofReal (f := fun u : ℝ ↦ Real.log u * Real.exp (-2 * Real.pi * u))]
  have hsub := integral_comp_mul_left_Ioi
    (fun v : ℝ ↦ (Real.log v - Real.log (2 * Real.pi)) * Real.exp (-v)) 0 Real.two_pi_pos
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [show ∫ u in Ioi (0 : ℝ), Real.log u * Real.exp (-2 * Real.pi * u) = (2 * Real.pi)⁻¹ *
        ∫ v in Ioi (0 : ℝ), (Real.log v - Real.log (2 * Real.pi)) * Real.exp (-v) by
      rw [← hsub]; exact setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by
        rw [Real.log_mul Real.two_pi_pos.ne' (mem_Ioi.mp hu).ne', add_sub_cancel_left]
        congr 2; ring,
    show ∫ v in Ioi (0 : ℝ), (Real.log v - Real.log (2 * Real.pi)) * Real.exp (-v) =
        -(Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) by
      simp_rw [sub_mul]
      rw [integral_sub integrableOn_log_mul_exp_neg_Ioi
        ((integrableOn_exp_neg_Ioi 0).const_mul (Real.log (2 * Real.pi))),
        integral_const_mul, integral_exp_neg_Ioi_zero, mul_one,
        Real.eulerMascheroniConstant_eq_neg_integral_log]; ring]
  have hreal : (2 * Real.pi) *
      ((2 * Real.pi)⁻¹ * -(Real.log (2 * Real.pi) + Real.eulerMascheroniConstant)) =
      -(Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) := by
    rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using
    (congrArg Complex.ofReal hreal) |> fun h ↦ by simpa [Complex.ofReal_mul] using h

/-- Evaluation of `complexPrincipalValue` on the self-dual Gaussian `z ↦ exp (-2π ‖z‖ ^ 2)`. -/
theorem complexPrincipalValue_gaussian_two_pi (hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re) :
    complexPrincipalValue (SchwartzMap.gaussian (V := ℂ) hb) =
      -((2 * Real.pi * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant) : ℝ) : ℂ) := by
  refine tendsto_nhds_unique (tendsto_complexPrincipalValue (SchwartzMap.gaussian (V := ℂ) hb)) ?_
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2},
          SchwartzMap.gaussian (V := ℂ) hb z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure) +
          (2 * Real.pi : ℂ) * SchwartzMap.gaussian (V := ℂ) hb 0 * (Real.log ε : ℂ) =
        ((2 * Real.pi * (((∫ v in Ioi (2 * Real.pi * ε), Real.exp (-v) / v) +
            Real.log (2 * Real.pi * ε)) - Real.log (2 * Real.pi)) : ℝ) : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    have hm_eps : MeasurableSet {z : ℂ | ε ≤ ‖z‖ ^ 2} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
    rw [← integral_indicator hm_eps,
      show Set.indicator {z : ℂ | ε ≤ ‖z‖ ^ 2}
          (fun z : ℂ ↦ SchwartzMap.gaussian (V := ℂ) hb z / (‖z‖ ^ 2 : ℂ)) =
        fun z : ℂ ↦ Set.indicator (Ici ε)
          (fun u : ℝ ↦ ((Real.exp (-2 * Real.pi * u) / u : ℝ) : ℂ)) (‖z‖ ^ 2) by
        ext z; by_cases hz : ε ≤ ‖z‖ ^ 2
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz]
          simp only [SchwartzMap.gaussian_apply, Complex.ofReal_div, Complex.ofReal_exp]
          congr 2; · push_cast; ring
          · push_cast; rfl
        · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz],
      integral_radial_sq_complexAddMeasure, setIntegral_indicator measurableSet_Ici,
      Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hε_pos),
      Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
      integral_complex_ofReal (f := fun u : ℝ ↦ Real.exp (-2 * Real.pi * u) / u),
      show (fun u : ℝ ↦ Real.exp (-2 * Real.pi * u) / u) =
          fun u : ℝ ↦ Real.exp (-(2 * Real.pi) * u) / u by ext u; rw [neg_mul],
      integral_Ioi_exp_neg_mul_div Real.two_pi_pos hε_pos,
      Real.log_mul Real.two_pi_pos.ne' hε_pos.ne']
    simp [SchwartzMap.gaussian_apply]; ring
  rw [tendsto_congr' heq]
  have hlim := ((tendsto_integral_Ioi_exp_neg_div_add_log.comp
      tendsto_two_pi_mul_nhdsGT_zero).sub_const (Real.log (2 * Real.pi))).const_mul (2 * Real.pi)
  rw [show 2 * Real.pi * (-Real.eulerMascheroniConstant - Real.log (2 * Real.pi)) =
      -(2 * Real.pi * (Real.log (2 * Real.pi) + Real.eulerMascheroniConstant)) by ring] at hlim
  have hc := (Complex.continuous_ofReal.tendsto _).comp hlim
  rwa [Complex.ofReal_neg] at hc

/-! ### Heat-kernel proof of the complex Archimedean Weil distribution identity -/

private lemma integral_Ioi_exp_sub_exp_div {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∫ t in Ioi ε, (Real.exp (-2 * Real.pi * t * a) - Real.exp (-2 * Real.pi * t)) / t =
      ∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), Real.exp (-u) / u := by
  have hrew : (fun t : ℝ ↦ (Real.exp (-2 * Real.pi * t * a) - Real.exp (-2 * Real.pi * t)) / t) =
      fun t : ℝ ↦ Real.exp (-(2 * Real.pi * a) * t) / t - Real.exp (-(2 * Real.pi) * t) / t := by
    ext t; rw [sub_div, show -2 * Real.pi * t * a = -(2 * Real.pi * a) * t by ring,
      show -2 * Real.pi * t = -(2 * Real.pi) * t by ring]
  rw [hrew, integral_sub (integrableOn_exp_neg_mul_div_Ioi (mul_pos Real.two_pi_pos ha) hε)
    (integrableOn_exp_neg_mul_div_Ioi Real.two_pi_pos hε),
    integral_Ioi_exp_neg_mul_div (mul_pos Real.two_pi_pos ha) hε,
    integral_Ioi_exp_neg_mul_div Real.two_pi_pos hε,
    show 2 * Real.pi * a * ε = 2 * Real.pi * ε * a by ring]
  have hsplit_ge {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      (∫ u in Ioi x, Real.exp (-u) / u) - (∫ u in Ioi y, Real.exp (-u) / u) =
        ∫ u in x..y, Real.exp (-u) / u := by
    have hint (c : ℝ) (hc : 0 < c) : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) / u) (Ioi c) := by
      simpa [one_mul] using integrableOn_exp_neg_mul_div_Ioi one_pos hc
    have hadd := setIntegral_union (Ioc_disjoint_Ioi_same (a := x) (b := y)) measurableSet_Ioi
      ((hint x hx).mono_set Ioc_subset_Ioi_self) (hint y (hx.trans_le hxy))
    rw [Ioc_union_Ioi_eq_Ioi hxy] at hadd
    rw [intervalIntegral.integral_of_le hxy, hadd]; ring
  rcases le_total (2 * Real.pi * ε * a) (2 * Real.pi * ε) with hle | hle
  · exact hsplit_ge (by positivity) hle
  · rw [intervalIntegral.integral_symm, ← hsplit_ge (by positivity) hle]; ring

private lemma abs_integral_Ioi_exp_sub_exp_div_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    |∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), Real.exp (-u) / u| ≤ |Real.log a| := by
  have h2pe : 0 < 2 * Real.pi * ε := by positivity
  have hbd : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      |∫ u in x..y, Real.exp (-u) / u| ≤ Real.log (y / x) := fun {x y} hx hxy ↦ by
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) / u) volume x y := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hxy]
      exact (Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun u hu ↦ (hx.trans_le hu.1).ne'
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume x y :=
      intervalIntegral.intervalIntegrable_inv (fun u hu ↦ by
        rw [Set.uIcc_of_le hxy] at hu; exact (hx.trans_le hu.1).ne') continuousOn_id
    rw [abs_of_nonneg (intervalIntegral.integral_nonneg hxy fun u hu ↦
      div_nonneg (Real.exp_pos _).le (hx.trans_le hu.1).le),
      ← integral_inv_of_pos hx (hx.trans_le hxy)]
    exact intervalIntegral.integral_mono_on hxy hint1 hint2 fun u hu ↦ by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (hx.trans_le hu.1).le)
        (Real.exp_le_one_iff.mpr (by linarith [hx.trans_le hu.1]))
  rcases le_total a 1 with ha1 | ha1
  · have h := hbd (mul_pos h2pe ha) (mul_le_of_le_one_right h2pe.le ha1)
    rw [show (2 * Real.pi * ε) / (2 * Real.pi * ε * a) = a⁻¹ by field_simp [h2pe.ne', ha.ne'],
      Real.log_inv] at h
    rwa [abs_of_nonpos (Real.log_nonpos ha.le ha1)]
  · rw [intervalIntegral.integral_symm, abs_neg]
    have h := hbd h2pe (le_mul_of_one_le_right h2pe.le ha1)
    rw [show (2 * Real.pi * ε * a) / (2 * Real.pi * ε) = a by field_simp [h2pe.ne']] at h
    rwa [abs_of_nonneg (Real.log_nonneg ha1)]

private lemma tendsto_integral_exp_div_uIcc {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ ↦ ∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), Real.exp (-u) / u)
      (𝓝[>] 0) (𝓝 (-Real.log a)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), Real.exp (-u) / u) =
        -Real.log a -
          ∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), (1 - Real.exp (-u)) / u := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2pe : 0 < 2 * Real.pi * ε := mul_pos Real.two_pi_pos (mem_Ioi.mp hε)
    have hpos_u : ∀ u ∈ Set.uIcc (2 * Real.pi * ε * a) (2 * Real.pi * ε), 0 < u := fun u hu ↦ by
      rcases le_total a 1 with ha1 | ha1
      · rw [Set.uIcc_of_le (mul_le_of_le_one_right h2pe.le ha1)] at hu
        exact (mul_pos h2pe ha).trans_le hu.1
      · rw [Set.uIcc_of_ge (le_mul_of_one_le_right h2pe.le ha1)] at hu
        exact h2pe.trans_le hu.1
    have hint1 : IntervalIntegrable (fun u : ℝ ↦ u⁻¹) volume
        (2 * Real.pi * ε * a) (2 * Real.pi * ε) :=
      intervalIntegral.intervalIntegrable_inv (fun u hu ↦ (hpos_u u hu).ne') continuousOn_id
    have hint2 : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-u) / u) volume
        (2 * Real.pi * ε * a) (2 * Real.pi * ε) :=
      ((Real.continuous_exp.comp continuous_neg).continuousOn.div continuousOn_id
        fun u hu ↦ (hpos_u u hu).ne').intervalIntegrable
    have hsub : (fun u : ℝ ↦ (1 - Real.exp (-u)) / u) = fun u : ℝ ↦ u⁻¹ - Real.exp (-u) / u := by
      ext u; rw [sub_div, one_div]
    rw [hsub, intervalIntegral.integral_sub hint1 hint2,
      integral_inv_of_pos (mul_pos h2pe ha) h2pe,
      show (2 * Real.pi * ε) / (2 * Real.pi * ε * a) = a⁻¹ by
        have hε0 : ε ≠ 0 := (mem_Ioi.mp hε).ne'
        field_simp [Real.two_pi_pos.ne', hε0, ha.ne'],
      Real.log_inv]
    ring
  rw [tendsto_congr' heq]
  have hzero : Tendsto
      (fun ε : ℝ ↦ ∫ u in (2 * Real.pi * ε * a)..(2 * Real.pi * ε), (1 - Real.exp (-u)) / u)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ |2 * Real.pi * ε - 2 * Real.pi * ε * a|) := by fun_prop
    refine squeeze_zero_norm' ?_ (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h2pe : 0 < 2 * Real.pi * ε := mul_pos Real.two_pi_pos (mem_Ioi.mp hε)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun u hu ↦ ?_).trans_eq
      (one_mul _)
    have hu_pos : 0 < u := by
      rcases le_total a 1 with ha1 | ha1
      · rw [Set.uIoc_of_le (mul_le_of_le_one_right h2pe.le ha1)] at hu
        exact (mul_pos h2pe ha).trans hu.1
      · rw [Set.uIoc_of_ge (le_mul_of_one_le_right h2pe.le ha1)] at hu
        exact h2pe.trans hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg
      (by linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]) hu_pos.le),
      div_le_one hu_pos]
    linarith [Real.add_one_le_exp (-u)]
  simpa using tendsto_const_nhds.sub hzero

private lemma integral_Ioi_inv_sq_mul_exp_neg_div {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∫ t in Ioi ε, t⁻¹ ^ 2 * Real.exp (-c / t) = (1 - Real.exp (-c / ε)) / c := by
  have hderiv : ∀ t ∈ Ici ε,
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Real.exp (-c / x)) (t⁻¹ ^ 2 * Real.exp (-c / t)) t := by
    intro t ht
    have ht_pos : 0 < t := hε.trans_le ht
    have h1 : HasDerivAt (fun x : ℝ ↦ -c / x) (c / t ^ 2) t := by
      convert (hasDerivAt_inv ht_pos.ne').const_mul (-c) using 1
      · ext x; rw [div_eq_mul_inv]
      · ring
    convert ((Real.hasDerivAt_exp (-c / t)).comp t h1).const_mul c⁻¹ using 1
    · ext x; simp
    · field_simp [hc.ne', ht_pos.ne']
  have htop : Tendsto (fun x : ℝ ↦ c⁻¹ * Real.exp (-c / x)) atTop (𝓝 c⁻¹) := by
    simpa using (Real.continuous_exp.tendsto 0 |>.comp
      (tendsto_const_nhds.div_atTop tendsto_id)).const_mul c⁻¹
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun _ _ ↦ by positivity) htop]
  field_simp [hc.ne']

private lemma heat_kernel_inner_t (f : 𝓢(ℂ, ℂ)) {t : ℝ} (ht_pos : 0 < t) :
    (∫ z : ℂ, (((Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) /
        t : ℝ) : ℂ) * complexLocalFourier f z ∂complexAddMeasure) =
      (∫ w : ℂ, ((t⁻¹ ^ 2 * Real.exp (-2 * Real.pi * ‖w‖ ^ 2 / t) : ℝ) : ℂ) * f w
          ∂complexAddMeasure) -
        ((Real.exp (-2 * Real.pi * t) / t : ℝ) : ℂ) * f 0 := by
  have h2pt : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos ht_pos
  have hb : 0 < (((2 * Real.pi * t : ℝ) : ℂ)).re := by simpa using h2pt
  have hsplit : (fun z : ℂ ↦ (((Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) -
      Real.exp (-2 * Real.pi * t)) / t : ℝ) : ℂ) * complexLocalFourier f z) =
      fun z : ℂ ↦ ((t : ℂ)⁻¹ * (SchwartzMap.gaussian (V := ℂ) hb z * complexLocalFourier f z)) -
        ((Real.exp (-2 * Real.pi * t) / t : ℝ) : ℂ) * complexLocalFourier f z := by
    ext z; simp only [SchwartzMap.gaussian_apply, Complex.ofReal_div, Complex.ofReal_sub,
      Complex.ofReal_exp]
    rw [show Complex.exp (-((2 * Real.pi * t : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2) =
        Complex.exp ((-2 * Real.pi * t * ‖z‖ ^ 2 : ℝ) : ℂ) by congr 1; push_cast; ring]; ring
  have hint1 : Integrable (fun z : ℂ ↦ (t : ℂ)⁻¹ *
      (SchwartzMap.gaussian (V := ℂ) hb z * complexLocalFourier f z)) complexAddMeasure := by
    have hfhat := integrable_complexAddMeasure_iff.mpr (complexLocalFourier f).integrable.norm
    refine (hfhat.const_mul ‖(t : ℂ)⁻¹‖).mono' (continuous_const.mul
      ((SchwartzMap.gaussian (V := ℂ) hb).continuous.mul
        (complexLocalFourier f).continuous)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ?_) (norm_nonneg _)
    rw [SchwartzMap.gaussian_apply, Complex.norm_exp,
      show (-((2 * Real.pi * t : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2).re = -2 * Real.pi * t * ‖z‖ ^ 2 by
        simp [← Complex.ofReal_pow]]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
  rw [hsplit, integral_sub hint1
      ((integrable_complexAddMeasure_iff.mpr (complexLocalFourier f).integrable).const_mul _),
    integral_const_mul, integral_const_mul, integral_complexLocalFourier_eq_zero]
  congr 1
  have hsa := (complexLocalFourier_selfAdjoint (SchwartzMap.gaussian (V := ℂ) hb) f).symm
  have hcomm : ∫ z : ℂ, SchwartzMap.gaussian (V := ℂ) hb z * complexLocalFourier f z
      ∂complexAddMeasure =
      ∫ w : ℂ, complexLocalFourier (SchwartzMap.gaussian (V := ℂ) hb) w * f w
        ∂complexAddMeasure := by simpa only [mul_comm] using hsa
  rw [hcomm, ← integral_const_mul]; congr 1 with w
  rw [complexLocalFourier_gaussian ht_pos hb w]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_exp]
  rw [show Complex.exp (-((2 * Real.pi / t : ℝ) : ℂ) * (‖w‖ : ℂ) ^ 2) =
      Complex.exp ((-2 * Real.pi * ‖w‖ ^ 2 / t : ℝ) : ℂ) by congr 1; push_cast; ring]; ring

private lemma heat_kernel_cutoff_identity (f : 𝓢(ℂ, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℂ, ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε),
        Real.exp (-u) / u : ℝ) : ℂ) * complexLocalFourier f z ∂complexAddMeasure =
      (∫ w : ℂ, (((1 - Real.exp (-2 * Real.pi * ‖w‖ ^ 2 / ε)) /
          (2 * Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) * f w ∂complexAddMeasure) -
        ((∫ t in Ioi ε, Real.exp (-2 * Real.pi * t) / t : ℝ) : ℂ) * f 0 := by
  have hlhs_ae : ∀ᵐ z ∂complexAddMeasure,
      ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε), Real.exp (-u) / u : ℝ) : ℂ) *
          complexLocalFourier f z =
        ∫ t in Ioi ε, (((Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) /
          t : ℝ) : ℂ) * complexLocalFourier f z := by
    filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
    rw [← integral_Ioi_exp_sub_exp_div (sq_pos_of_pos (norm_pos_iff.mpr hz)) hε,
      ← integral_complex_ofReal, ← integral_mul_const]
  rw [integral_congr_ae hlhs_ae]
  have hsm_F : StronglyMeasurable (fun p : ℝ × ℂ ↦
      (((Real.exp (-2 * Real.pi * p.1 * ‖p.2‖ ^ 2) - Real.exp (-2 * Real.pi * p.1)) /
        p.1 : ℝ) : ℂ) * complexLocalFourier f p.2) :=
    ((Complex.continuous_ofReal.measurable.comp
      (((Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).mul
        ((continuous_norm.pow 2).measurable.comp measurable_snd))).sub
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).div
        measurable_fst)).mul
      ((complexLocalFourier f).continuous.measurable.comp measurable_snd)).stronglyMeasurable
  have hint_prod : Integrable (fun p : ℝ × ℂ ↦
      (((Real.exp (-2 * Real.pi * p.1 * ‖p.2‖ ^ 2) - Real.exp (-2 * Real.pi * p.1)) /
        p.1 : ℝ) : ℂ) * complexLocalFourier f p.2)
      ((volume.restrict (Ioi ε)).prod complexAddMeasure) := by
    rw [integrable_prod_iff' hsm_F.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
      have hpos : 0 < 2 * Real.pi * ‖z‖ ^ 2 :=
        mul_pos Real.two_pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hz))
      have hint_real : IntegrableOn (fun t : ℝ ↦
          (Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) / t) (Ioi ε) := by
        rw [show (fun t : ℝ ↦
            (Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) / t) =
            fun t : ℝ ↦ Real.exp (-(2 * Real.pi * ‖z‖ ^ 2) * t) / t -
              Real.exp (-(2 * Real.pi) * t) / t by
          ext t; rw [sub_div, show -2 * Real.pi * t * ‖z‖ ^ 2 = -(2 * Real.pi * ‖z‖ ^ 2) * t by
            ring, show -2 * Real.pi * t = -(2 * Real.pi) * t by ring]]
        exact (integrableOn_exp_neg_mul_div_Ioi hpos hε).sub
          (integrableOn_exp_neg_mul_div_Ioi Real.two_pi_pos hε)
      exact (hint_real.ofReal (𝕜 := ℂ)).mul_const (complexLocalFourier f z)
    · refine (integrable_complexLogNorm_mul_schwartz (complexLocalFourier f)).norm.mono'
        hsm_F.norm.integral_prod_left'.aestronglyMeasurable ?_
      filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
      have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
      have hconst_sign : ∀ t ∈ Ioi ε,
          ‖(((Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) /
            t : ℝ) : ℂ) * complexLocalFourier f z‖ =
          (if ‖z‖ ^ 2 ≤ 1 then
            (Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) / t
          else -((Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) - Real.exp (-2 * Real.pi * t)) / t)) *
            ‖complexLocalFourier f z‖ := fun t ht ↦ by
        have ht_pos : 0 < t := hε.trans ht
        have h2pt : 0 < 2 * Real.pi * t := mul_pos Real.two_pi_pos ht_pos
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; congr 1
        split_ifs with hle
        · exact abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
            ht_pos.le)
        · push Not at hle
          exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith))) ht_pos.le)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        setIntegral_congr_fun measurableSet_Ioi hconst_sign, integral_mul_const,
        norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      split_ifs with hle
      · rw [integral_Ioi_exp_sub_exp_div hz2 hε]
        exact (le_abs_self _).trans (abs_integral_Ioi_exp_sub_exp_div_le hz2 hε)
      · rw [integral_neg, integral_Ioi_exp_sub_exp_div hz2 hε]
        exact (neg_le_abs _).trans (abs_integral_Ioi_exp_sub_exp_div_le hz2 hε)
  rw [← integral_integral_swap hint_prod,
    setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ heat_kernel_inner_t f (hε.trans ht))]
  have hint_w_prod : Integrable (fun p : ℝ × ℂ ↦
      ((p.1⁻¹ ^ 2 * Real.exp (-2 * Real.pi * ‖p.2‖ ^ 2 / p.1) : ℝ) : ℂ) * f p.2)
      ((volume.restrict (Ioi ε)).prod complexAddMeasure) := by
    have hinv2 : IntegrableOn (fun t : ℝ ↦ t⁻¹ ^ 2) (Ioi ε) :=
      (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hε).congr_fun (fun t ht ↦ by
        dsimp only; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_neg (hε.trans ht).le, Real.rpow_natCast, inv_pow]) measurableSet_Ioi
    refine (hinv2.mul_prod (integrable_complexAddMeasure_iff.mpr f.integrable.norm)).mono'
      ((Complex.continuous_ofReal.measurable.comp ((measurable_fst.inv.pow_const 2).mul
        (Real.continuous_exp.measurable.comp ((measurable_const.mul
          ((continuous_norm.pow 2).measurable.comp measurable_snd)).div measurable_fst)))).mul
        (f.continuous.measurable.comp measurable_snd)).aestronglyMeasurable ?_
    have hae_fst : ∀ᵐ p : ℝ × ℂ ∂((volume.restrict (Ioi ε)).prod complexAddMeasure),
        p.1 ∈ Ioi ε := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioi.preimage measurable_fst)]
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact Filter.Eventually.of_forall fun _ ↦ ht
    filter_upwards [hae_fst] with p hp
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [Real.two_pi_pos, sq_nonneg ‖p.2‖]) (hε.trans hp).le))) (norm_nonneg _)
  have hint_term2 : IntegrableOn (fun t : ℝ ↦
      ((Real.exp (-2 * Real.pi * t) / t : ℝ) : ℂ) * f 0) (Ioi ε) :=
    IntegrableOn.congr_fun
      (((integrableOn_exp_neg_mul_div_Ioi Real.two_pi_pos hε).ofReal (𝕜 := ℂ)).mul_const (f 0))
      (fun t _ ↦ by simp [neg_mul]) measurableSet_Ioi
  rw [integral_sub hint_w_prod.integral_prod_left hint_term2, integral_mul_const,
    integral_complex_ofReal, integral_integral_swap hint_w_prod]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_complexAddMeasure] with w hw
  rw [integral_mul_const, integral_complex_ofReal,
    show (fun t : ℝ ↦ t⁻¹ ^ 2 * Real.exp (-2 * Real.pi * ‖w‖ ^ 2 / t)) =
      fun t : ℝ ↦ t⁻¹ ^ 2 * Real.exp (-(2 * Real.pi * ‖w‖ ^ 2) / t) by
      ext t; rw [neg_mul, neg_mul],
    integral_Ioi_inv_sq_mul_exp_neg_div
      (mul_pos Real.two_pi_pos (sq_pos_of_pos (norm_pos_iff.mpr hw))) hε]
  congr 2; rw [neg_mul, neg_mul]

private lemma tendsto_radial_rescale_schwartz (f : 𝓢(ℂ, ℂ)) {ψ : ℝ → ℝ} {s : Set ℝ}
    (hψm : Measurable ψ) (hs : MeasurableSet s)
    (hdom : IntegrableOn (fun ζ : ℂ ↦ |ψ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2|) {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s}
      complexAddMeasure) :
    Tendsto (fun ε : ℝ ↦ ∫ w in {w : ℂ | ‖w‖ ^ 2 / ε ∈ s},
        (((ψ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w ∂complexAddMeasure)
      (𝓝[>] 0) (𝓝 ((∫ ζ in {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s},
        (((ψ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2 : ℝ) : ℂ)) ∂complexAddMeasure) * f 0)) := by
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∫ w in {w : ℂ | ‖w‖ ^ 2 / ε ∈ s},
          (((ψ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w ∂complexAddMeasure) =
        ∫ ζ in {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s},
          (((ψ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2 : ℝ) : ℂ)) * f ((√ε : ℝ) • ζ) ∂complexAddMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    let g : ℂˣ := Units.mk0 (√ε : ℂ) (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε_pos).ne')
    have hgn : ‖(g : ℂ)‖ ^ 2 = ε := by
      simp [g, Real.norm_of_nonneg (Real.sqrt_nonneg ε), Real.sq_sqrt hε_pos.le]
    have hm1 : MeasurableSet {w : ℂ | ‖w‖ ^ 2 / ε ∈ s} :=
      hs.preimage ((continuous_norm.pow 2).measurable.div measurable_const)
    have hm2 : MeasurableSet {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s} :=
      hs.preimage (continuous_norm.pow 2).measurable
    rw [← integral_indicator hm1, ← integral_indicator hm2]
    let H : ℂ → ℂ := Set.indicator {w : ℂ | ‖w‖ ^ 2 / ε ∈ s}
      (fun w : ℂ ↦ (((ψ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w)
    have hcov := integral_comp_mul_complexAddMeasure g H
    rw [hgn] at hcov
    rw [show ∫ w : ℂ, H w ∂complexAddMeasure = ε • ∫ ζ : ℂ, H ((g : ℂ) * ζ) ∂complexAddMeasure by
        rw [hcov, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul], ← integral_smul]
    congr 1 with ζ
    have hnorm : ‖(g : ℂ) * ζ‖ ^ 2 = ε * ‖ζ‖ ^ 2 := by rw [norm_mul, mul_pow, hgn]
    have hdiv : ‖(g : ℂ) * ζ‖ ^ 2 / ε = ‖ζ‖ ^ 2 := by rw [hnorm, mul_div_cancel_left₀ _ hε_pos.ne']
    have hmem : (g : ℂ) * ζ ∈ {w : ℂ | ‖w‖ ^ 2 / ε ∈ s} ↔ ζ ∈ {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s} := by
      simp only [Set.mem_ofPred_eq, hdiv]
    by_cases hζ : ζ ∈ {ζ : ℂ | ‖ζ‖ ^ 2 ∈ s}
    · dsimp only [H]
      rw [Set.indicator_of_mem (hmem.mpr hζ), Set.indicator_of_mem hζ, hdiv, hnorm,
        Complex.real_smul, show (g : ℂ) * ζ = (√ε : ℝ) • ζ by simp [g, Complex.real_smul],
        ← mul_assoc]
      congr 1; have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
      push_cast; field_simp [hεC]
    · dsimp only [H]
      rw [Set.indicator_of_notMem (fun h ↦ hζ (hmem.mp h)), Set.indicator_of_notMem hζ, smul_zero]
  rw [tendsto_congr' heq, ← integral_mul_const]
  let C : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ : ℂ ↦ |ψ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2| * C)
      (Filter.Eventually.of_forall fun ε ↦ ((Complex.continuous_ofReal.measurable.comp ((hψm.comp
        (continuous_norm.pow 2).measurable).div (continuous_norm.pow 2).measurable)).mul
        (f.continuous.measurable.comp
          (continuous_const_smul (√ε)).measurable)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun ζ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (by simpa [C] using SchwartzMap.le_seminorm ℝ 0 0 f ((√ε : ℝ) • ζ)) (abs_nonneg _))
      (hdom.mul_const C) (Filter.Eventually.of_forall fun ζ ↦ tendsto_const_nhds.mul ?_)
  have hc : Continuous (fun ε : ℝ ↦ (√ε : ℝ) • ζ) := Real.continuous_sqrt.smul continuous_const
  exact (f.continuous.tendsto 0).comp (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)

private lemma integrableOn_heat_inner {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun w : ℂ ↦ |(1 - Real.exp (-2 * Real.pi * (‖w‖ ^ 2 / ε))) / ‖w‖ ^ 2|)
      {w : ℂ | ‖w‖ ^ 2 < ε} complexAddMeasure := by
  have hfin : complexAddMeasure {w : ℂ | ‖w‖ ^ 2 < ε} < ⊤ :=
    (measure_mono (fun w hw ↦ by
      simp only [Metric.mem_closedBall, dist_zero_right]
      exact le_of_lt ((Real.lt_sqrt (norm_nonneg w)).mpr hw) :
      {w : ℂ | ‖w‖ ^ 2 < ε} ⊆ Metric.closedBall 0 (√ε))).trans_lt
      (by simp [complexAddMeasure, ENNReal.mul_lt_top, measure_closedBall_lt_top])
  refine (integrableOn_const (C := 2 * Real.pi / ε) (hs := hfin.ne)).mono'
    (continuous_abs.measurable.comp ((measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_norm.pow 2).measurable.div measurable_const)))).div
      (continuous_norm.pow 2).measurable)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [Real.norm_eq_abs, abs_abs]
  by_cases hw0 : w = 0
  · rw [hw0, norm_zero, zero_pow two_ne_zero, div_zero, abs_zero]; positivity
  · have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw0)
    have hle1 : Real.exp (-2 * Real.pi * (‖w‖ ^ 2 / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.two_pi_pos, div_nonneg hpos.le hε.le])
    rw [abs_of_nonneg (div_nonneg (by linarith) hpos.le), div_le_iff₀ hpos]
    have hexp := Real.add_one_le_exp (-2 * Real.pi * (‖w‖ ^ 2 / ε))
    have hmul : -2 * Real.pi * (‖w‖ ^ 2 / ε) = -(2 * Real.pi / ε * ‖w‖ ^ 2) := by ring
    linarith

private lemma tendsto_heat_lhs (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ ↦ (2 * Real.pi : ℂ) *
        ∫ z : ℂ, ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε),
            Real.exp (-u) / u : ℝ) : ℂ) * complexLocalFourier f z ∂complexAddMeasure)
      (𝓝[>] 0) (𝓝 (-(2 * Real.pi : ℂ) * complexLogFourierPairing f)) := by
  have hdom : Tendsto (fun ε : ℝ ↦
      ∫ z : ℂ, ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε),
          Real.exp (-u) / u : ℝ) : ℂ) * complexLocalFourier f z ∂complexAddMeasure)
      (𝓝[>] 0) (𝓝 (-complexLogFourierPairing f)) := by
    rw [show -complexLogFourierPairing f =
        ∫ z : ℂ, (-(complexLogNorm z : ℂ)) * complexLocalFourier f z ∂complexAddMeasure by
          rw [complexLogFourierPairing, ← integral_neg]; congr 1 with z; ring]
    refine tendsto_integral_filter_of_dominated_convergence
        (fun z : ℂ ↦ ‖(complexLogNorm z : ℂ) * complexLocalFourier f z‖) ?_ ?_
        (integrable_complexLogNorm_mul_schwartz (complexLocalFourier f)).norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hae : (fun z : ℂ ↦ ((∫ t in Ioi ε, (Real.exp (-2 * Real.pi * t * ‖z‖ ^ 2) -
            Real.exp (-2 * Real.pi * t)) / t : ℝ) : ℂ) * complexLocalFourier f z)
          =ᵐ[complexAddMeasure] fun z : ℂ ↦
            ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε),
              Real.exp (-u) / u : ℝ) : ℂ) * complexLocalFourier f z := by
        filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
        rw [integral_Ioi_exp_sub_exp_div (sq_pos_of_pos (norm_pos_iff.mpr hz)) (mem_Ioi.mp hε)]
      have hm_sub : Measurable (fun p : ℝ × ℂ ↦
          (Real.exp (-2 * Real.pi * p.1 * ‖p.2‖ ^ 2) - Real.exp (-2 * Real.pi * p.1)) / p.1) :=
        ((Real.continuous_exp.measurable.comp ((measurable_const.mul measurable_fst).mul
          ((continuous_norm.pow 2).measurable.comp measurable_snd))).sub
          (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst))).div
          measurable_fst
      exact ((Complex.continuous_ofReal.measurable.comp
        hm_sub.stronglyMeasurable.integral_prod_left.measurable).mul
        (complexLocalFourier f).continuous.measurable).aestronglyMeasurable.congr hae
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (abs_integral_Ioi_exp_sub_exp_div_le (sq_pos_of_pos (norm_pos_iff.mpr hz)) (mem_Ioi.mp hε))
        (norm_nonneg _)
    · filter_upwards [ae_ne_zero_complexAddMeasure] with z hz
      have hlimC := (Complex.continuous_ofReal.tendsto (-complexLogNorm z)).comp
        (tendsto_integral_exp_div_uIcc (sq_pos_of_pos (norm_pos_iff.mpr hz)))
      rw [Complex.ofReal_neg] at hlimC; exact hlimC.mul_const (complexLocalFourier f z)
  simpa [mul_neg] using hdom.const_mul (2 * Real.pi : ℂ)

private lemma two_pi_mul_complexLogFourierPairing_eq_add_const :
    ∃ C₀ : ℂ, ∀ f : 𝓢(ℂ, ℂ),
      (2 * Real.pi : ℂ) * complexLogFourierPairing f = -complexPrincipalValue f + C₀ * f 0 := by
  let ψ₁ : ℝ → ℝ := fun u ↦ 1 - Real.exp (-2 * Real.pi * u)
  let ψ₂ : ℝ → ℝ := fun u ↦ Real.exp (-2 * Real.pi * u)
  let C₁ : ℂ := ∫ ζ in {ζ : ℂ | ‖ζ‖ ^ 2 ∈ Iio (1 : ℝ)},
    (((ψ₁ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2 : ℝ) : ℂ)) ∂complexAddMeasure
  let C₂ : ℂ := ∫ ζ in {ζ : ℂ | ‖ζ‖ ^ 2 ∈ Ici (1 : ℝ)},
    (((ψ₂ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2 : ℝ) : ℂ)) ∂complexAddMeasure
  let C₀ : ℂ := -(C₁ - C₂ + (2 * Real.pi : ℂ) * ((Real.log (2 * Real.pi) +
    Real.eulerMascheroniConstant : ℝ) : ℂ))
  refine ⟨C₀, fun f ↦ ?_⟩
  have hdom₂ : IntegrableOn (fun ζ : ℂ ↦ |ψ₂ (‖ζ‖ ^ 2) / ‖ζ‖ ^ 2|)
      {ζ : ℂ | ‖ζ‖ ^ 2 ∈ Ici (1 : ℝ)} complexAddMeasure := by
    have hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simpa using Real.two_pi_pos
    refine ((integrable_complexAddMeasure_iff.mpr
      (SchwartzMap.gaussian (V := ℂ) hb).integrable.norm).integrableOn
        (s := {ζ : ℂ | ‖ζ‖ ^ 2 ∈ Ici (1 : ℝ)})).mono'
      (continuous_abs.measurable.comp ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (continuous_norm.pow 2).measurable)).div
        (continuous_norm.pow 2).measurable)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ici.preimage (continuous_norm.pow 2).measurable)]
      with ζ hζ
    rw [Real.norm_eq_abs, abs_abs, SchwartzMap.gaussian_apply, Complex.norm_exp,
      show (-((2 * Real.pi : ℝ) : ℂ) * (‖ζ‖ : ℂ) ^ 2).re = -2 * Real.pi * ‖ζ‖ ^ 2 by
        simp [← Complex.ofReal_pow],
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact div_le_self (Real.exp_pos _).le (Set.mem_Ici.mp hζ)
  have hrhs_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (2 * Real.pi : ℂ) *
        (∫ z : ℂ, ((∫ u in (2 * Real.pi * ε * ‖z‖ ^ 2)..(2 * Real.pi * ε),
            Real.exp (-u) / u : ℝ) : ℂ) * complexLocalFourier f z ∂complexAddMeasure) =
      ((∫ w in {w : ℂ | ε ≤ ‖w‖ ^ 2}, f w / (‖w‖ ^ 2 : ℂ) ∂complexAddMeasure) +
          (2 * Real.pi : ℂ) * f 0 * (Real.log ε : ℂ)) +
        (∫ w in {w : ℂ | ‖w‖ ^ 2 / ε ∈ Iio (1 : ℝ)},
          (((ψ₁ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w ∂complexAddMeasure) -
        (∫ w in {w : ℂ | ‖w‖ ^ 2 / ε ∈ Ici (1 : ℝ)},
          (((ψ₂ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w ∂complexAddMeasure) -
        ((2 * Real.pi : ℂ) * ((((∫ v in Ioi (2 * Real.pi * ε), Real.exp (-v) / v) +
          Real.log (2 * Real.pi * ε)) - Real.log (2 * Real.pi) : ℝ) : ℂ)) * f 0 := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := mem_Ioi.mp hε
    rw [heat_kernel_cutoff_identity f hε_pos, mul_sub]
    have hpiC : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    rw [show (2 * Real.pi : ℂ) * (∫ w : ℂ, (((1 - Real.exp (-2 * Real.pi * ‖w‖ ^ 2 / ε)) /
            (2 * Real.pi * ‖w‖ ^ 2) : ℝ) : ℂ) * f w ∂complexAddMeasure) =
          ∫ w : ℂ, (((ψ₁ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w ∂complexAddMeasure by
        rw [← integral_const_mul]; congr 1 with w; rw [← mul_assoc]; congr 1
        simp only [ψ₁, show -2 * Real.pi * (‖w‖ ^ 2 / ε) = -2 * Real.pi * ‖w‖ ^ 2 / ε by ring]
        push_cast; field_simp [hpiC],
      show {w : ℂ | ‖w‖ ^ 2 / ε ∈ Iio (1 : ℝ)} = {w : ℂ | ‖w‖ ^ 2 < ε} by
        ext w; simp [div_lt_one hε_pos],
      show {w : ℂ | ‖w‖ ^ 2 / ε ∈ Ici (1 : ℝ)} = {w : ℂ | ε ≤ ‖w‖ ^ 2} by
        ext w; simp [one_le_div hε_pos]]
    have hdisj : Disjoint {w : ℂ | ‖w‖ ^ 2 < ε} {w : ℂ | ε ≤ ‖w‖ ^ 2} := by
      rw [Set.disjoint_left]; intro w h1 h2
      linarith [Set.mem_ofPred_eq.mp h1, Set.mem_ofPred_eq.mp h2]
    have hunion : {w : ℂ | ‖w‖ ^ 2 < ε} ∪ {w : ℂ | ε ≤ ‖w‖ ^ 2} = Set.univ := by
      ext w; simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]; exact lt_or_ge _ _
    have hm_ge : MeasurableSet {w : ℂ | ε ≤ ‖w‖ ^ 2} :=
      (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
    have hint_lt : IntegrableOn (fun w : ℂ ↦ (((ψ₁ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w)
        {w : ℂ | ‖w‖ ^ 2 < ε} complexAddMeasure :=
      ((integrableOn_heat_inner hε_pos).mul_const (SchwartzMap.seminorm ℝ 0 0 f)).mono'
        ((Complex.continuous_ofReal.measurable.comp ((measurable_const.sub
          (Real.continuous_exp.measurable.comp (measurable_const.mul
            ((continuous_norm.pow 2).measurable.div measurable_const)))).div
          (continuous_norm.pow 2).measurable)).mul f.continuous.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun w ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (by simpa using SchwartzMap.le_seminorm ℝ 0 0 f w) (abs_nonneg _))
    have hint_ge_exp : IntegrableOn (fun w : ℂ ↦ (((ψ₂ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w)
        {w : ℂ | ε ≤ ‖w‖ ^ 2} complexAddMeasure := by
      refine (integrableOn_div_norm_sq_of_pos f hε_pos).norm.mono'
        ((Complex.continuous_ofReal.measurable.comp ((Real.continuous_exp.measurable.comp
          (measurable_const.mul ((continuous_norm.pow 2).measurable.div measurable_const))).div
          (continuous_norm.pow 2).measurable)).mul f.continuous.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hm_ge] with w _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.exp_pos _).le (sq_nonneg _)),
        norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w)]
      have hle1 : Real.exp (-2 * Real.pi * (‖w‖ ^ 2 / ε)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          nlinarith [Real.two_pi_pos, div_nonneg (sq_nonneg ‖w‖) hε_pos.le])
      calc Real.exp (-2 * Real.pi * (‖w‖ ^ 2 / ε)) / ‖w‖ ^ 2 * ‖f w‖
          = (Real.exp (-2 * Real.pi * (‖w‖ ^ 2 / ε)) * ‖f w‖) / ‖w‖ ^ 2 := by ring
        _ ≤ ‖f w‖ / ‖w‖ ^ 2 := div_le_div_of_nonneg_right
            (mul_le_of_le_one_left (norm_nonneg (f w)) hle1) (sq_nonneg _)
    have hsplit_ge : (fun w : ℂ ↦ (((ψ₁ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w) =
        fun w : ℂ ↦ f w / (‖w‖ ^ 2 : ℂ) -
          (((ψ₂ (‖w‖ ^ 2 / ε) / ‖w‖ ^ 2 : ℝ) : ℂ)) * f w := by
      ext w; dsimp [ψ₁, ψ₂]; push_cast; ring
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hm_ge hint_lt
        (by rw [hsplit_ge]; exact (integrableOn_div_norm_sq_of_pos f hε_pos).sub hint_ge_exp),
      setIntegral_congr_fun hm_ge (fun w _ ↦ congrFun hsplit_ge w),
      integral_sub (integrableOn_div_norm_sq_of_pos f hε_pos) hint_ge_exp,
      show (fun t : ℝ ↦ Real.exp (-2 * Real.pi * t) / t) =
          fun t : ℝ ↦ Real.exp (-(2 * Real.pi) * t) / t by ext t; rw [neg_mul],
      integral_Ioi_exp_neg_mul_div Real.two_pi_pos hε_pos,
      Real.log_mul Real.two_pi_pos.ne' hε_pos.ne']
    push_cast; ring
  have hterm2 := tendsto_radial_rescale_schwartz f (ψ := ψ₁) (s := Iio (1 : ℝ))
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))) measurableSet_Iio
    (by simpa [ψ₁] using integrableOn_heat_inner one_pos)
  have hterm3 := tendsto_radial_rescale_schwartz f (ψ := ψ₂) (s := Ici (1 : ℝ))
    (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))
    measurableSet_Ici hdom₂
  have hterm4 := (((Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_integral_Ioi_exp_neg_div_add_log.comp tendsto_two_pi_mul_nhdsGT_zero).sub_const
        (Real.log (2 * Real.pi)))).const_mul (2 * Real.pi : ℂ)).mul_const (f 0)
  have heq_lim := tendsto_nhds_unique ((tendsto_heat_lhs f).congr' hrhs_eq)
    ((((tendsto_complexPrincipalValue f).add hterm2).sub hterm3).sub hterm4)
  have h1 : -(2 * Real.pi : ℂ) * complexLogFourierPairing f =
      complexPrincipalValue f - C₀ * f 0 := by
    rw [heq_lim]; simp only [C₀, C₁, C₂]; push_cast; ring
  linear_combination -h1

/-! ### Main complex Archimedean Weil distribution theorems -/

/-- **Complex Archimedean Weil distribution formula** (scaled by `2π`):
`2π * ∫ log |z|_ℂ f̂(z) |dz ∧ d z̄| = -PV(f) - 4π (log (2π) + γ) f(0)`. -/
theorem two_pi_mul_complexLogFourierPairing_eq (f : 𝓢(ℂ, ℂ)) :
    (2 * Real.pi : ℂ) * complexLogFourierPairing f =
      -complexPrincipalValue f -
        4 * Real.pi * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  obtain ⟨C₀, hC₀⟩ := two_pi_mul_complexLogFourierPairing_eq_add_const
  have hb : 0 < ((2 * Real.pi : ℝ) : ℂ).re := by simpa using Real.two_pi_pos
  have hg := hC₀ (SchwartzMap.gaussian (V := ℂ) hb)
  rw [show complexLogFourierPairing (SchwartzMap.gaussian (V := ℂ) hb) =
        -((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) by
      rw [complexLogFourierPairing, complexLocalFourier_gaussian_one hb,
        integral_complexLogNorm_mul_gaussian_two_pi hb],
    complexPrincipalValue_gaussian_two_pi hb,
    show SchwartzMap.gaussian (V := ℂ) hb 0 = 1 by simp [SchwartzMap.gaussian_apply], mul_one] at hg
  have hC₀_val : C₀ =
      -4 * Real.pi * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) := by
    push_cast at hg ⊢; linear_combination -hg
  rw [hC₀ f, hC₀_val]; ring

/-- **Complex Archimedean Weil distribution formula**:
`∫ log |z|_ℂ f̂(z) |dz ∧ d z̄| = -(1 / (2π)) PV(f) - 2 (log (2π) + γ) f(0)`. -/
theorem complexLogFourierPairing_eq_principalValue (f : 𝓢(ℂ, ℂ)) :
    complexLogFourierPairing f =
      -(1 / (2 * Real.pi : ℂ)) * complexPrincipalValue f -
        2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  refine mul_left_cancel₀ h2pi ?_
  rw [two_pi_mul_complexLogFourierPairing_eq f]; field_simp [h2pi]; ring

/-- Cutoff-limit form of the scaled complex Archimedean Weil distribution formula. -/
theorem tendsto_two_pi_mul_complexLogFourierPairing (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        -((∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure) +
            (2 * Real.pi : ℂ) * f 0 * (Real.log ε : ℂ)) -
          4 * Real.pi * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 ((2 * Real.pi : ℂ) * complexLogFourierPairing f)) := by
  rw [two_pi_mul_complexLogFourierPairing_eq f]
  exact (tendsto_complexPrincipalValue f).neg.sub_const _

/-- Cutoff-limit form of the complex Archimedean Weil distribution formula with Connes' canonical
multiplicative measure `d^* z = |dz ∧ d z̄| / (2π |z|²)`. -/
theorem tendsto_complexLogFourierPairing (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        -((∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (2 * Real.pi * (‖z‖ ^ 2 : ℂ))
              ∂complexAddMeasure) +
            f 0 * (Real.log ε : ℂ)) -
          2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 (complexLogFourierPairing f)) := by
  have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have h := (tendsto_two_pi_mul_complexLogFourierPairing f).const_mul (2 * Real.pi : ℂ)⁻¹
  rw [inv_mul_cancel_left₀ h2pi] at h
  refine h.congr fun ε ↦ ?_
  rw [mul_sub, mul_neg, mul_add, show (2 * Real.pi : ℂ)⁻¹ *
      ∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure =
      ∫ z in {z : ℂ | ε ≤ ‖z‖ ^ 2}, f z / (2 * Real.pi * (‖z‖ ^ 2 : ℂ)) ∂complexAddMeasure by
    rw [← integral_const_mul]; congr 1 with z; field_simp [h2pi]]
  field_simp [h2pi]; ring

/-- When `f 0 = 0`, `f(z) / ‖z‖ ^ 2` is globally integrable on `ℂ` and
`complexLogFourierPairing f = -(1 / (2π)) * ∫ f(z) / ‖z‖ ^ 2 |dz ∧ d z̄|`. -/
theorem complexLogFourierPairing_of_apply_zero {f : 𝓢(ℂ, ℂ)} (hf0 : f 0 = 0) :
    complexLogFourierPairing f =
      -(1 / (2 * Real.pi : ℂ)) * ∫ z : ℂ, f z / (‖z‖ ^ 2 : ℂ) ∂complexAddMeasure := by
  rw [complexLogFourierPairing_eq_principalValue f, hf0, mul_zero, sub_zero, complexPrincipalValue]
  simp only [hf0, sub_zero]; congr 1
  have hdisj : Disjoint {z : ℂ | ‖z‖ ^ 2 ≤ 1} {z : ℂ | 1 < ‖z‖ ^ 2} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Set.mem_ofPred_eq.mp h1) (Set.mem_ofPred_eq.mp h2)
  have hunion : {z : ℂ | ‖z‖ ^ 2 ≤ 1} ∪ {z : ℂ | 1 < ‖z‖ ^ 2} = Set.univ := by
    ext z; simp only [mem_union, Set.mem_ofPred_eq, mem_univ, iff_true]; exact le_or_gt _ _
  rw [← setIntegral_union hdisj (isOpen_lt continuous_const (continuous_norm.pow 2)).measurableSet
    (by simpa [hf0] using integrableOn_sub_zero_div_norm_sq f)
    ((integrableOn_div_norm_sq_of_pos f zero_lt_one).mono_set
      (fun _ hz ↦ le_of_lt (Set.mem_ofPred_eq.mp hz))), hunion, setIntegral_univ]

/-! ### Specialization to complex infinite places of a number field -/

section ComplexInfinitePlace

variable {F : Type*} [Field F] {v : NumberField.InfinitePlace F} (hv : v.IsComplex)

/-- The canonical isometric identification `v.Completion ≃ᵢ ℂ` at a complex infinite place `v`. -/
def complexPlaceEquiv : v.Completion ≃ᵢ ℂ :=
  NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv

/-- Pushforward of `complexAddMeasure` to `v.Completion` along `complexPlaceEquiv hv`. -/
def complexPlaceAddMeasure [MeasurableSpace v.Completion] : Measure v.Completion :=
  Measure.map (complexPlaceEquiv hv).symm complexAddMeasure

/-- Normalized log-norm `x ↦ log (completionNormalizedAbsValue v x)` on `v.Completion`. -/
def complexPlaceLogNorm (x : v.Completion) : ℝ :=
  Real.log (NumberField.InfinitePlace.completionNormalizedAbsValue v x)

/-- At a complex infinite place `v`, `complexPlaceLogNorm x` agrees with `complexLogNorm` of its
image under `complexPlaceEquiv hv`. -/
@[simp]
theorem complexPlaceLogNorm_eq_complexLogNorm (x : v.Completion) :
    complexPlaceLogNorm x = complexLogNorm (complexPlaceEquiv hv x) := by
  have hnorm : ‖complexPlaceEquiv hv x‖ = ‖x‖ :=
    (complexPlaceEquiv hv).isometry.norm_map_of_map_zero
      (map_zero (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv)) x
  rw [complexPlaceLogNorm, NumberField.InfinitePlace.completionNormalizedAbsValue_of_isComplex v hv,
    complexLogNorm, hnorm]

/-- **Complex infinite place Weil distribution formula** on `v.Completion`. -/
theorem complexPlace_logFourierPairing_eq_principalValue [MeasurableSpace v.Completion]
    [BorelSpace v.Completion] (f : 𝓢(ℂ, ℂ)) :
    ∫ x : v.Completion, (complexPlaceLogNorm x : ℂ) *
        complexLocalFourier f (complexPlaceEquiv hv x) ∂complexPlaceAddMeasure hv =
      -(1 / (2 * Real.pi : ℂ)) * complexPrincipalValue f -
        2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0 := by
  have hmp : MeasurePreserving (complexPlaceEquiv hv).symm complexAddMeasure
      (complexPlaceAddMeasure hv) := ⟨(complexPlaceEquiv hv).symm.continuous.measurable, rfl⟩
  rw [← hmp.integral_comp (complexPlaceEquiv hv).symm.toHomeomorph.measurableEmbedding,
    show (fun z : ℂ ↦ (complexPlaceLogNorm ((complexPlaceEquiv hv).symm z) : ℂ) *
        complexLocalFourier f (complexPlaceEquiv hv ((complexPlaceEquiv hv).symm z))) =
      fun z : ℂ ↦ (complexLogNorm z : ℂ) * complexLocalFourier f z by
      ext z; rw [complexPlaceLogNorm_eq_complexLogNorm hv, (complexPlaceEquiv hv).apply_symm_apply]]
  exact complexLogFourierPairing_eq_principalValue f

/-- Cutoff-limit form of the Weil distribution formula on `v.Completion` at a complex place. -/
theorem tendsto_complexPlace_logFourierPairing [MeasurableSpace v.Completion]
    [BorelSpace v.Completion] (f : 𝓢(ℂ, ℂ)) :
    Tendsto (fun ε : ℝ ↦
        -((∫ x in
            {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x},
            f (complexPlaceEquiv hv x) /
              (2 * Real.pi * (NumberField.InfinitePlace.completionNormalizedAbsValue v x : ℂ))
            ∂complexPlaceAddMeasure hv) + f 0 * (Real.log ε : ℂ)) -
        2 * ((Real.log (2 * Real.pi) + Real.eulerMascheroniConstant : ℝ) : ℂ) * f 0)
      (𝓝[>] 0) (𝓝 (∫ x : v.Completion, (complexPlaceLogNorm x : ℂ) *
        complexLocalFourier f (complexPlaceEquiv hv x) ∂complexPlaceAddMeasure hv)) := by
  have hmp : MeasurePreserving (complexPlaceEquiv hv).symm complexAddMeasure
      (complexPlaceAddMeasure hv) := ⟨(complexPlaceEquiv hv).symm.continuous.measurable, rfl⟩
  rw [complexPlace_logFourierPairing_eq_principalValue hv f,
    ← complexLogFourierPairing_eq_principalValue f]
  refine (tendsto_complexLogFourierPairing f).congr fun ε ↦ ?_
  have hnorm_symm (z : ℂ) : ‖(complexPlaceEquiv hv).symm z‖ = ‖z‖ :=
    (complexPlaceEquiv hv).symm.isometry.norm_map_of_map_zero
      (map_zero (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm) z
  have hset : (complexPlaceEquiv hv).symm ⁻¹'
      {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x} =
      {z : ℂ | ε ≤ ‖z‖ ^ 2} := by
    ext z; simp only [mem_preimage, Set.mem_ofPred_eq,
      NumberField.InfinitePlace.completionNormalizedAbsValue_of_isComplex v hv, hnorm_symm]
  have hm_v : MeasurableSet
      {x : v.Completion | ε ≤ NumberField.InfinitePlace.completionNormalizedAbsValue v x} := by
    have hc : Continuous (NumberField.InfinitePlace.completionNormalizedAbsValue v) := by
      rw [show (NumberField.InfinitePlace.completionNormalizedAbsValue v : v.Completion → ℝ) =
        fun x ↦ ‖x‖ ^ 2 from
        funext (NumberField.InfinitePlace.completionNormalizedAbsValue_of_isComplex v hv)]
      exact continuous_norm.pow 2
    exact (isClosed_le continuous_const hc).measurableSet
  have hm_c : MeasurableSet {z : ℂ | ε ≤ ‖z‖ ^ 2} :=
    (isClosed_le continuous_const (continuous_norm.pow 2)).measurableSet
  congr 3
  rw [← integral_indicator hm_v, ← integral_indicator hm_c,
    ← hmp.integral_comp (complexPlaceEquiv hv).symm.toHomeomorph.measurableEmbedding]
  congr 1 with z; by_cases hz : ε ≤ ‖z‖ ^ 2
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (by rw [← mem_preimage, hset]; exact hz),
      (complexPlaceEquiv hv).apply_symm_apply,
      NumberField.InfinitePlace.completionNormalizedAbsValue_of_isComplex v hv, hnorm_symm]
    push_cast; rfl
  · rw [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (by rw [← mem_preimage, hset]; exact hz)]

end ComplexInfinitePlace

end TauCeti.HeckeAnalytic
