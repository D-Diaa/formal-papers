module

public import PaperLib.Analysis.PDE.RieszWave.Kernel
public import PaperLib.Analysis.PDE.WaveKirchhoff.Kernel

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Fourier–Riesz Wave Integrals and Time-Weighted Spherical Bounds

This module develops the three-dimensional wave Fourier–Riesz integrability theory, radial split
bounds, spherical Riesz chord integrals, scaling homogeneity, and uniform time-weighted estimates
used in the regularity analysis of the stochastic wave equation on `EuclideanSpace ℝ (Fin 3)`.

## Main declarations

* `PaperLib.MeasureTheory.waveFourierSq`, `PaperLib.MeasureTheory.radialFourierRieszIntegrand`,
  `PaperLib.MeasureTheory.radialFourierRieszIntegral`: squared Fourier modulus `|ℱG(t)(ξ)|^2` of
  the 3D wave fundamental solution (defined directly via `waveFundSolFourier t ξ ^ 2`), radial
  Fourier–Riesz integrand, and improper radial integral `J_FR(γ, t)` together with its
  identification against `rieszSpectralMeasure γ` (`integral_waveFourierSq_rieszSpectralMeasure`)
  and uniform time-horizon bound (`exists_radialFourierRieszIntegral_le`).
* `PaperLib.MeasureTheory.radialRieszUnitSplit`, `PaperLib.MeasureTheory.radialRieszScaledSplit`:
  unit-threshold split `S_1(γ, t) = t^2 / γ + 1 / (2 - γ)` and `1/r`-threshold split
  `S_{1/r}(β, r) = (1 / β + 1 / (2 - β)) * r ^ (2 - β)`, plus exact scaling homogeneity
  `radialFourierRieszIntegral_eq_rpow_mul`.
* `PaperLib.MeasureTheory.unitSphereRieszChordIntegral`,
  `PaperLib.MeasureTheory.sphericalRieszIntegral`: normalized unit-sphere chord integral
  `C_sph(β) = 2 ^ (1 - β) / (2 - β)` and radius-`r` spherical Riesz integral
  `K_sph(β, r) = C_sph(β) * r ^ (2 - β)` for `β < 2`, `r ≥ 0`.
* Uniform time-weighted estimates (`exists_sphericalRieszIntegral_time_integral_le`,
  `exists_timeWeighted_sphericalRieszIntegral_le`, `exists_inv_time_sphericalRieszIntegral_le`,
  `exists_mul_inv_time_sphericalRieszIntegral_le`, and the corresponding `O(T)`, `O(T + h)`,
  `O(1)`, and `O(h)` bounds for `radialRieszScaledSplit`, `radialFourierRieszIntegral`, and
  `radialRieszUnitSplit`).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set intervalIntegral

namespace PaperLib.MeasureTheory

/-! ### 1. Wave Fourier Kernel and Radial Fourier–Riesz Integrals -/

section WaveFourierKernel

/-- Squared Fourier modulus `|ℱG(t)(ξ)|^2 = (waveFundSolFourier t ξ) ^ 2` of the 3D wave
fundamental solution on `EuclideanSpace ℝ (Fin 3)`. -/
def waveFourierSq (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  waveFundSolFourier t ξ ^ 2

/-- Definitional unfolding of `PaperLib.MeasureTheory.waveFourierSq`. -/
theorem waveFourierSq_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFourierSq t ξ = waveFundSolFourier t ξ ^ 2 := by
  rw [waveFourierSq]

/-- Evaluation of `PaperLib.MeasureTheory.waveFourierSq` at the origin `ξ = 0`. -/
@[simp, grind =] theorem waveFourierSq_zero_right (t : ℝ) :
    waveFourierSq t (0 : EuclideanSpace ℝ (Fin 3)) = t ^ 2 := by
  simp [waveFourierSq_def]

/-- Evaluation of `PaperLib.MeasureTheory.waveFourierSq` away from the origin `ξ ≠ 0`. -/
theorem waveFourierSq_of_ne_zero (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    waveFourierSq t ξ = (Real.sin (t * ‖ξ‖) / ‖ξ‖) ^ 2 := by
  simp [waveFourierSq_def, waveFundSolFourier_of_ne_zero t hξ]

/-- At `t = 0`, `PaperLib.MeasureTheory.waveFourierSq` vanishes identically. -/
@[simp, grind =] theorem waveFourierSq_zero_left (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFourierSq 0 ξ = 0 := by
  simp [waveFourierSq_def]

/-- Symmetry of `PaperLib.MeasureTheory.waveFourierSq` under time reversal. -/
theorem waveFourierSq_neg_left (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFourierSq (-t) ξ = waveFourierSq t ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [waveFourierSq_of_ne_zero, hξ, neg_mul, Real.sin_neg, neg_div]

/-- Evenness of `PaperLib.MeasureTheory.waveFourierSq` in frequency `ξ`. -/
@[simp, grind =] theorem waveFourierSq_neg_right (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFourierSq t (-ξ) = waveFourierSq t ξ := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp [waveFourierSq_of_ne_zero, hξ, norm_neg]

/-- `PaperLib.MeasureTheory.waveFourierSq` is nonnegative everywhere. -/
theorem waveFourierSq_nonneg (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ waveFourierSq t ξ :=
  sq_nonneg _

/-- Low-frequency bound `waveFourierSq t ξ ≤ t ^ 2`. -/
theorem waveFourierSq_le_sq_time (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFourierSq t ξ ≤ t ^ 2 := by
  rw [waveFourierSq_def]
  have h := abs_waveFundSolFourier_le t ξ
  simpa [← sq_abs] using sq_le_sq' (neg_le_of_abs_le h) (le_of_abs_le h)

/-- High-frequency bound `waveFourierSq t ξ ≤ ‖ξ‖ ^ (-2 : ℝ)` away from the origin. -/
theorem waveFourierSq_le_inv_norm_sq (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    waveFourierSq t ξ ≤ ‖ξ‖ ^ (-2 : ℝ) :=
  (waveFundSolFourier_sq_le t hξ).trans (min_le_right _ _)

/-- Combined pointwise bound `waveFourierSq t ξ ≤ min (t ^ 2) (‖ξ‖ ^ (-2 : ℝ))` for `ξ ≠ 0`. -/
theorem waveFourierSq_le_min (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    waveFourierSq t ξ ≤ min (t ^ 2) (‖ξ‖ ^ (-2 : ℝ)) :=
  waveFundSolFourier_sq_le t hξ

/-- Measurability of `PaperLib.MeasureTheory.waveFourierSq t`. -/
theorem measurable_waveFourierSq (t : ℝ) : Measurable (waveFourierSq t) := by
  have heq : waveFourierSq t = fun ξ ↦ (t * Real.sinc (t * ‖ξ‖)) ^ 2 :=
    funext fun ξ ↦ by rw [waveFourierSq_def, waveFundSolFourier_eq_mul_sinc]
  rw [heq]
  exact ((continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul continuous_norm))).pow 2).measurable

private def radialWaveProfile (t ρ : ℝ) : ℝ :=
  if ρ = 0 then t ^ 2 else (Real.sin (t * ρ) / ρ) ^ 2

private lemma radialWaveProfile_norm_eq (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    radialWaveProfile t ‖ξ‖ = waveFourierSq t ξ := by
  by_cases hξ : ξ = 0
  · subst hξ; simp [radialWaveProfile]
  · simp [radialWaveProfile, waveFourierSq_of_ne_zero t hξ, norm_eq_zero, hξ]

/-- Radial Fourier–Riesz integrand `4π ρ^(γ - 1) |ℱG(t)(ρ)|^2` on `(0, ∞)`. -/
def radialFourierRieszIntegrand (γ t ρ : ℝ) : ℝ :=
  radialRieszSpectralDensity γ ρ * (if ρ = 0 then t ^ 2 else (Real.sin (t * ρ) / ρ) ^ 2)

/-- Definitional unfolding of `PaperLib.MeasureTheory.radialFourierRieszIntegrand`. -/
theorem radialFourierRieszIntegrand_def (γ t ρ : ℝ) :
    radialFourierRieszIntegrand γ t ρ =
      radialRieszSpectralDensity γ ρ *
        (if ρ = 0 then t ^ 2 else (Real.sin (t * ρ) / ρ) ^ 2) := by
  rw [radialFourierRieszIntegrand]

/-- Evaluation formula for `PaperLib.MeasureTheory.radialFourierRieszIntegrand`. -/
@[simp, grind =] theorem radialFourierRieszIntegrand_apply (γ t ρ : ℝ) :
    radialFourierRieszIntegrand γ t ρ =
      radialRieszSpectralDensity γ ρ *
        (if ρ = 0 then t ^ 2 else (Real.sin (t * ρ) / ρ) ^ 2) := by
  rw [radialFourierRieszIntegrand]

/-- Explicit power simplification of `PaperLib.MeasureTheory.radialFourierRieszIntegrand` for
`ρ > 0`. -/
theorem radialFourierRieszIntegrand_of_pos (γ t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialFourierRieszIntegrand γ t ρ =
      4 * Real.pi * (Real.sin (t * ρ)) ^ 2 * ρ ^ (γ - 3) := by
  rw [radialFourierRieszIntegrand_apply, ite_eq_right hρ.ne', radialRieszSpectralDensity_apply,
    div_pow, ← Real.rpow_natCast ρ 2]
  have hpow : ρ ^ (γ - 1) / ρ ^ (2 : ℝ) = ρ ^ (γ - 3) := by
    rw [← Real.rpow_sub hρ]
    congr 1; ring
  calc
    4 * Real.pi * ρ ^ (γ - 1) * (Real.sin (t * ρ) ^ 2 / ρ ^ (2 : ℝ))
        = 4 * Real.pi * Real.sin (t * ρ) ^ 2 * (ρ ^ (γ - 1) / ρ ^ (2 : ℝ)) := by ring
    _ = 4 * Real.pi * Real.sin (t * ρ) ^ 2 * ρ ^ (γ - 3) := by rw [hpow]

/-- At `t = 0`, `PaperLib.MeasureTheory.radialFourierRieszIntegrand` vanishes for every
`ρ > 0`. -/
theorem radialFourierRieszIntegrand_zero_time (γ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialFourierRieszIntegrand γ 0 ρ = 0 := by
  rw [radialFourierRieszIntegrand_of_pos γ 0 hρ]
  simp

/-- Nonnegativity of `PaperLib.MeasureTheory.radialFourierRieszIntegrand` for `ρ ≥ 0`. -/
theorem radialFourierRieszIntegrand_nonneg (γ t : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ radialFourierRieszIntegrand γ t ρ := by
  rw [radialFourierRieszIntegrand_apply, radialRieszSpectralDensity_apply]
  refine mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hρ _)) ?_
  split_ifs <;> positivity

/-- Small-radius domination `radialFourierRieszIntegrand γ t ρ ≤ 4π (t^2 ρ^(γ - 1))` for `ρ > 0`. -/
theorem radialFourierRieszIntegrand_le_small (γ t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialFourierRieszIntegrand γ t ρ ≤ 4 * Real.pi * (t ^ 2 * ρ ^ (γ - 1)) := by
  rw [radialFourierRieszIntegrand_apply, ite_eq_right hρ.ne', radialRieszSpectralDensity_apply]
  have hsin : |Real.sin (t * ρ) / ρ| ≤ |t| := by
    rw [abs_div, abs_of_pos hρ, div_le_iff₀ hρ]
    simpa [abs_mul, abs_of_pos hρ] using Real.abs_sin_le_abs (x := t * ρ)
  have hsq : (Real.sin (t * ρ) / ρ) ^ 2 ≤ t ^ 2 := by
    simpa [← sq_abs] using sq_le_sq' (neg_le_of_abs_le hsin) (le_of_abs_le hsin)
  calc
    4 * Real.pi * ρ ^ (γ - 1) * (Real.sin (t * ρ) / ρ) ^ 2
        ≤ 4 * Real.pi * ρ ^ (γ - 1) * t ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (mul_nonneg (by positivity) (Real.rpow_nonneg hρ.le _))
    _ = 4 * Real.pi * (t ^ 2 * ρ ^ (γ - 1)) := by ring

/-- Large-radius domination `radialFourierRieszIntegrand γ t ρ ≤ 4π ρ^(γ - 3)` for `ρ > 0`. -/
theorem radialFourierRieszIntegrand_le_large (γ t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    radialFourierRieszIntegrand γ t ρ ≤ 4 * Real.pi * ρ ^ (γ - 3) := by
  rw [radialFourierRieszIntegrand_of_pos γ t hρ]
  have h1 : 4 * Real.pi * Real.sin (t * ρ) ^ 2 ≤ 4 * Real.pi * 1 :=
    mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _) (by positivity)
  rw [mul_one] at h1
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hρ.le _)

/-- Measurability of `PaperLib.MeasureTheory.radialFourierRieszIntegrand γ t`. -/
theorem measurable_radialFourierRieszIntegrand (γ t : ℝ) :
    Measurable (radialFourierRieszIntegrand γ t) := by
  have heq : radialFourierRieszIntegrand γ t =
      fun ρ ↦ (4 * Real.pi * ρ ^ (γ - 1)) *
        (if ρ = 0 then t ^ 2 else (Real.sin (t * ρ) / ρ) ^ 2) := by
    ext ρ; rw [radialFourierRieszIntegrand_apply, radialRieszSpectralDensity_apply]
  rw [heq]
  exact (by fun_prop : Measurable fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (γ - 1)).mul
    (Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop))

/-- Improper radial Fourier–Riesz integral `J_FR(γ, t) = ∫ ρ in Ioi 0, I_FR(γ, t, ρ)`. -/
def radialFourierRieszIntegral (γ t : ℝ) : ℝ :=
  ∫ ρ in Set.Ioi (0 : ℝ), radialFourierRieszIntegrand γ t ρ

/-- Definitional unfolding of `PaperLib.MeasureTheory.radialFourierRieszIntegral`. -/
theorem radialFourierRieszIntegral_def (γ t : ℝ) :
    radialFourierRieszIntegral γ t =
      ∫ ρ in Set.Ioi (0 : ℝ), radialFourierRieszIntegrand γ t ρ := by
  rw [radialFourierRieszIntegral]

/-- Evaluation formula for `PaperLib.MeasureTheory.radialFourierRieszIntegral`. -/
@[simp, grind =] theorem radialFourierRieszIntegral_apply (γ t : ℝ) :
    radialFourierRieszIntegral γ t =
      ∫ ρ in Set.Ioi (0 : ℝ), radialFourierRieszIntegrand γ t ρ := by
  rw [radialFourierRieszIntegral]

/-- Nonnegativity of `PaperLib.MeasureTheory.radialFourierRieszIntegral`. -/
theorem radialFourierRieszIntegral_nonneg (γ t : ℝ) :
    0 ≤ radialFourierRieszIntegral γ t := by
  rw [radialFourierRieszIntegral_apply]
  refine setIntegral_nonneg measurableSet_Ioi fun ρ hρ ↦ ?_
  exact radialFourierRieszIntegrand_nonneg γ t (le_of_lt hρ)

/-- At `t = 0`, `PaperLib.MeasureTheory.radialFourierRieszIntegral` vanishes. -/
theorem radialFourierRieszIntegral_zero (γ : ℝ) :
    radialFourierRieszIntegral γ 0 = 0 := by
  rw [radialFourierRieszIntegral_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ ↦ ?_
  exact radialFourierRieszIntegrand_zero_time γ hρ

/-- Radial integrability of `radialFourierRieszIntegrand γ t` on `(0, ∞)` for `0 < γ < 2`. -/
theorem integrableOn_radialFourierRieszIntegrand {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (t : ℝ) :
    IntegrableOn (radialFourierRieszIntegrand γ t) (Set.Ioi 0) := by
  have hmeas : AEStronglyMeasurable (radialFourierRieszIntegrand γ t) volume :=
    (measurable_radialFourierRieszIntegrand γ t).aestronglyMeasurable
  have hinner_dom : IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * (t ^ 2 * ρ ^ (γ - 1)))
      (Set.Ioc 0 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (t ^ 2)).const_mul
      (4 * Real.pi)
  have hinner : IntegrableOn (radialFourierRieszIntegrand γ t) (Set.Ioc 0 1) := by
    refine hinner_dom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ρ hρ
    rw [Real.norm_of_nonneg (radialFourierRieszIntegrand_nonneg γ t hρ.1.le)]
    exact radialFourierRieszIntegrand_le_small γ t hρ.1
  have houter_dom : IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (γ - 3)) (Set.Ioi 1) :=
    ((integrableOn_Ioi_rpow_iff zero_lt_one (s := γ - 3)).mpr (by linarith)).const_mul
      (4 * Real.pi)
  have houter : IntegrableOn (radialFourierRieszIntegrand γ t) (Set.Ioi 1) := by
    refine houter_dom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ
    rw [Real.norm_of_nonneg (radialFourierRieszIntegrand_nonneg γ t hρ0.le)]
    exact radialFourierRieszIntegrand_le_large γ t hρ0
  simpa only [Ioc_union_Ioi_eq_Ioi zero_le_one] using hinner.union houter

/-- Integrability of `waveFourierSq t` against the 3D Riesz spectral measure for `0 < γ < 2`. -/
theorem integrable_waveFourierSq_rieszSpectralMeasure {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2)
    (t : ℝ) :
    Integrable (waveFourierSq t) (rieszSpectralMeasure γ) := by
  have heq : waveFourierSq t = fun ξ : EuclideanSpace ℝ (Fin 3) ↦ radialWaveProfile t ‖ξ‖ := by
    ext ξ; exact (radialWaveProfile_norm_eq t ξ).symm
  rw [heq, integrable_norm_comp_rieszSpectralMeasure_iff γ (radialWaveProfile t)]
  exact (integrableOn_radialFourierRieszIntegrand hγ0 hγ2 t).congr_fun
    (fun ρ _ ↦ rfl) measurableSet_Ioi

/-- Polar-coordinate identification:
`∫ ξ, waveFourierSq t ξ ∂(rieszSpectralMeasure γ) = radialFourierRieszIntegral γ t`. -/
theorem integral_waveFourierSq_rieszSpectralMeasure (γ t : ℝ) :
    ∫ ξ : EuclideanSpace ℝ (Fin 3), waveFourierSq t ξ ∂(rieszSpectralMeasure γ) =
      radialFourierRieszIntegral γ t := by
  have heq : waveFourierSq t = fun ξ : EuclideanSpace ℝ (Fin 3) ↦ radialWaveProfile t ‖ξ‖ := by
    ext ξ; exact (radialWaveProfile_norm_eq t ξ).symm
  rw [heq, integral_norm_comp_rieszSpectralMeasure γ (radialWaveProfile t),
    radialFourierRieszIntegral_apply]
  rfl

end WaveFourierKernel

/-! ### 2. Split Upper Bounds, Scaling Homogeneity, and Spherical Riesz Chord Integrals -/

section SplitAndSphericalRiesz

/-- Unit-threshold split integral `S_1(γ, t) = ∫_0^1 t^2 ρ^(γ - 1) dρ + ∫_1^∞ ρ^(γ - 3) dρ`. -/
def radialRieszUnitSplit (γ t : ℝ) : ℝ :=
  (∫ ρ in (0 : ℝ)..1, t ^ 2 * ρ ^ (γ - 1)) + ∫ ρ in Set.Ioi (1 : ℝ), ρ ^ (γ - 3)

/-- Definitional unfolding of `PaperLib.MeasureTheory.radialRieszUnitSplit`. -/
theorem radialRieszUnitSplit_def (γ t : ℝ) :
    radialRieszUnitSplit γ t =
      (∫ ρ in (0 : ℝ)..1, t ^ 2 * ρ ^ (γ - 1)) + ∫ ρ in Set.Ioi (1 : ℝ), ρ ^ (γ - 3) := by
  rw [radialRieszUnitSplit]

/-- Evaluation formula for `PaperLib.MeasureTheory.radialRieszUnitSplit`. -/
@[simp, grind =] theorem radialRieszUnitSplit_apply (γ t : ℝ) :
    radialRieszUnitSplit γ t =
      (∫ ρ in (0 : ℝ)..1, t ^ 2 * ρ ^ (γ - 1)) + ∫ ρ in Set.Ioi (1 : ℝ), ρ ^ (γ - 3) := by
  rw [radialRieszUnitSplit]

/-- Closed-form evaluation `radialRieszUnitSplit γ t = t^2 / γ + 1 / (2 - γ)` for `0 < γ < 2`. -/
theorem radialRieszUnitSplit_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (t : ℝ) :
    radialRieszUnitSplit γ t = t ^ 2 / γ + 1 / (2 - γ) := by
  rw [radialRieszUnitSplit_apply, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : γ - 1 + 1 ≠ 0), sub_zero,
    integral_Ioi_rpow_of_lt (by linarith : γ - 3 < -1) zero_lt_one, Real.one_rpow]
  have h1 : γ - 1 + 1 = γ := by ring
  have h2 : γ - 3 + 1 = -(2 - γ) := by ring
  rw [h1, h2]
  have hne : 2 - γ ≠ 0 := sub_ne_zero.mpr hγ2.ne'
  field_simp [hγ0.ne', hne]

/-- Nonnegativity of `PaperLib.MeasureTheory.radialRieszUnitSplit` for `0 < γ < 2`. -/
theorem radialRieszUnitSplit_nonneg {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (t : ℝ) :
    0 ≤ radialRieszUnitSplit γ t := by
  rw [radialRieszUnitSplit_eq hγ0 hγ2 t]
  have : 0 < 2 - γ := by linarith
  positivity

/-- Domination `J_FR(γ, t) ≤ 4π * S_1(γ, t)` for `0 < γ < 2`. -/
theorem radialFourierRieszIntegral_le_unitSplit {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (t : ℝ) :
    radialFourierRieszIntegral γ t ≤ 4 * Real.pi * radialRieszUnitSplit γ t := by
  have hint := integrableOn_radialFourierRieszIntegrand hγ0 hγ2 t
  have hsplit : radialFourierRieszIntegral γ t =
      (∫ ρ in (0 : ℝ)..1, radialFourierRieszIntegrand γ t ρ) +
        ∫ ρ in Set.Ioi (1 : ℝ), radialFourierRieszIntegrand γ t ρ := by
    rw [radialFourierRieszIntegral_apply]
    exact (integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi zero_le_one))).symm
  have hinner_int : IntervalIntegrable (fun ρ : ℝ ↦ 4 * Real.pi * (t ^ 2 * ρ ^ (γ - 1)))
      volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (t ^ 2)).const_mul
      (4 * Real.pi)
  have hinner : ∫ ρ in (0 : ℝ)..1, radialFourierRieszIntegrand γ t ρ ≤
      4 * Real.pi * ∫ ρ in (0 : ℝ)..1, t ^ 2 * ρ ^ (γ - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
        (hint.mono_set Ioc_subset_Ioi_self))
      hinner_int fun ρ hρ ↦ ?_
    by_cases hρ0 : ρ = 0
    · exact le_of_eq (by simp [hρ0, radialRieszSpectralDensity_apply]; ring)
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ.1 (Ne.symm hρ0)
      exact radialFourierRieszIntegrand_le_small γ t hρ_pos
  have houter_int : IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (γ - 3)) (Set.Ioi 1) :=
    ((integrableOn_Ioi_rpow_iff zero_lt_one (s := γ - 3)).mpr (by linarith)).const_mul
      (4 * Real.pi)
  have houter : ∫ ρ in Set.Ioi (1 : ℝ), radialFourierRieszIntegrand γ t ρ ≤
      4 * Real.pi * ∫ ρ in Set.Ioi (1 : ℝ), ρ ^ (γ - 3) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi zero_le_one)) houter_int
      measurableSet_Ioi fun ρ hρ ↦ ?_
    exact radialFourierRieszIntegrand_le_large γ t (zero_lt_one.trans hρ)
  rw [hsplit, radialRieszUnitSplit_apply, mul_add]
  exact add_le_add hinner houter

/-- Closed-form domination `J_FR(γ, t) ≤ 4π (t^2 / γ + 1 / (2 - γ))` for `0 < γ < 2`. -/
theorem radialFourierRieszIntegral_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (t : ℝ) :
    radialFourierRieszIntegral γ t ≤ 4 * Real.pi * (t ^ 2 / γ + 1 / (2 - γ)) := by
  rw [← radialRieszUnitSplit_eq hγ0 hγ2 t]
  exact radialFourierRieszIntegral_le_unitSplit hγ0 hγ2 t

/-- Dalang–Sanz-Solé Eq. (2.5): for `0 < γ < 2` and `T : ℝ`, there exists `C > 0` such that
`radialFourierRieszIntegral γ t ≤ C * (1 + T ^ 2)` for all `t ∈ Icc 0 T`. -/
theorem exists_radialFourierRieszIntegral_le {γ : ℝ} (hγ0 : 0 < γ) (hγ2 : γ < 2) (T : ℝ) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, radialFourierRieszIntegral γ t ≤ C * (1 + T ^ 2) := by
  refine ⟨4 * Real.pi * max (1 / γ) (1 / (2 - γ)), ?_, fun t ht ↦ ?_⟩
  · have : 0 < 1 / γ := one_div_pos.mpr hγ0
    have : 0 < 1 / (2 - γ) := one_div_pos.mpr (by linarith)
    positivity
  · have ht_sq : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1, ht.2]) ht.2
    have hmax1 : 1 / γ ≤ max (1 / γ) (1 / (2 - γ)) := le_max_left _ _
    have hmax2 : 1 / (2 - γ) ≤ max (1 / γ) (1 / (2 - γ)) := le_max_right _ _
    have hstep : t ^ 2 / γ + 1 / (2 - γ) ≤ max (1 / γ) (1 / (2 - γ)) * (1 + T ^ 2) := by
      calc
        t ^ 2 / γ + 1 / (2 - γ) = (1 / γ) * t ^ 2 + 1 / (2 - γ) := by ring
        _ ≤ max (1 / γ) (1 / (2 - γ)) * T ^ 2 + max (1 / γ) (1 / (2 - γ)) * 1 :=
          add_le_add
            (mul_le_mul hmax1 ht_sq (sq_nonneg t) (by positivity))
            (by linarith)
        _ = max (1 / γ) (1 / (2 - γ)) * (1 + T ^ 2) := by ring
    calc
      radialFourierRieszIntegral γ t ≤ 4 * Real.pi * (t ^ 2 / γ + 1 / (2 - γ)) :=
        radialFourierRieszIntegral_le hγ0 hγ2 t
      _ ≤ 4 * Real.pi * (max (1 / γ) (1 / (2 - γ)) * (1 + T ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 4 * Real.pi * max (1 / γ) (1 / (2 - γ)) * (1 + T ^ 2) := by ring

/-- `1/r`-threshold split integral
`S_{1/r}(β, r) = ∫_0^{1/r} r^2 ρ^(β - 1) dρ + ∫_{1/r}^∞ ρ^(β - 3) dρ`. -/
def radialRieszScaledSplit (β r : ℝ) : ℝ :=
  (∫ ρ in (0 : ℝ)..r⁻¹, r ^ 2 * ρ ^ (β - 1)) + ∫ ρ in Set.Ioi r⁻¹, ρ ^ (β - 3)

/-- Definitional unfolding of `PaperLib.MeasureTheory.radialRieszScaledSplit`. -/
theorem radialRieszScaledSplit_def (β r : ℝ) :
    radialRieszScaledSplit β r =
      (∫ ρ in (0 : ℝ)..r⁻¹, r ^ 2 * ρ ^ (β - 1)) + ∫ ρ in Set.Ioi r⁻¹, ρ ^ (β - 3) := by
  rw [radialRieszScaledSplit]

/-- Evaluation formula for `PaperLib.MeasureTheory.radialRieszScaledSplit`. -/
@[simp, grind =] theorem radialRieszScaledSplit_apply (β r : ℝ) :
    radialRieszScaledSplit β r =
      (∫ ρ in (0 : ℝ)..r⁻¹, r ^ 2 * ρ ^ (β - 1)) + ∫ ρ in Set.Ioi r⁻¹, ρ ^ (β - 3) := by
  rw [radialRieszScaledSplit]

/-- Closed-form evaluation `radialRieszScaledSplit β r = (1 / β + 1 / (2 - β)) * r ^ (2 - β)`
for `0 < β < 2` and `0 < r`. -/
theorem radialRieszScaledSplit_eq {β r : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 < r) :
    radialRieszScaledSplit β r = (1 / β + 1 / (2 - β)) * r ^ (2 - β) := by
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  rw [radialRieszScaledSplit_apply, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith : β - 1 + 1 ≠ 0), sub_zero,
    integral_Ioi_rpow_of_lt (by linarith : β - 3 < -1) hr_inv]
  have h1 : β - 1 + 1 = β := by ring
  have h2 : β - 3 + 1 = -(2 - β) := by ring
  have hpow1 : r ^ 2 * ((r⁻¹) ^ β / β) = r ^ (2 - β) / β := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, ← Real.rpow_natCast r 2,
      mul_div_assoc', ← Real.rpow_add hr, Nat.cast_ofNat, ← sub_eq_add_neg]
  have hpow2 : (r⁻¹) ^ (-(2 - β)) = r ^ (2 - β) := by
    rw [Real.inv_rpow hr.le, ← Real.rpow_neg hr.le, neg_neg]
  rw [h1, h2, hpow1, neg_div, div_neg, neg_neg, hpow2]
  ring

/-- Nonnegativity of `PaperLib.MeasureTheory.radialRieszScaledSplit` for `0 < β < 2` and
`0 ≤ r`. -/
theorem radialRieszScaledSplit_nonneg {β r : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 ≤ r) :
    0 ≤ radialRieszScaledSplit β r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [radialRieszScaledSplit_apply, setIntegral_Ioi_zero_rpow]
  · rw [radialRieszScaledSplit_eq hβ0 hβ2 hr_pos]
    have : 0 < 2 - β := by linarith
    positivity

/-- Domination `J_FR(β, r) ≤ 4π * S_{1/r}(β, r)` for `0 < β < 2` and `0 < r`. -/
theorem radialFourierRieszIntegral_le_scaledSplit {β r : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hr : 0 < r) :
    radialFourierRieszIntegral β r ≤ 4 * Real.pi * radialRieszScaledSplit β r := by
  have hint := integrableOn_radialFourierRieszIntegrand hβ0 hβ2 r
  have hr_inv : 0 < r⁻¹ := inv_pos.mpr hr
  have hsplit : radialFourierRieszIntegral β r =
      (∫ ρ in (0 : ℝ)..r⁻¹, radialFourierRieszIntegrand β r ρ) +
        ∫ ρ in Set.Ioi r⁻¹, radialFourierRieszIntegrand β r ρ := by
    rw [radialFourierRieszIntegral_apply]
    exact (integral_interval_add_Ioi hint (hint.mono_set (Ioi_subset_Ioi hr_inv.le))).symm
  have hinner_int : IntervalIntegrable (fun ρ : ℝ ↦ 4 * Real.pi * (r ^ 2 * ρ ^ (β - 1)))
      volume 0 r⁻¹ :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (r ^ 2)).const_mul
      (4 * Real.pi)
  have hinner : ∫ ρ in (0 : ℝ)..r⁻¹, radialFourierRieszIntegrand β r ρ ≤
      4 * Real.pi * ∫ ρ in (0 : ℝ)..r⁻¹, r ^ 2 * ρ ^ (β - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hr_inv.le
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_inv.le).mpr
        (hint.mono_set Ioc_subset_Ioi_self))
      hinner_int fun ρ hρ ↦ ?_
    by_cases hρ0 : ρ = 0
    · exact le_of_eq (by simp [hρ0, radialRieszSpectralDensity_apply]; ring)
    · exact radialFourierRieszIntegrand_le_small β r (lt_of_le_of_ne hρ.1 (Ne.symm hρ0))
  have houter_int : IntegrableOn (fun ρ : ℝ ↦ 4 * Real.pi * ρ ^ (β - 3)) (Set.Ioi r⁻¹) :=
    ((integrableOn_Ioi_rpow_iff hr_inv (s := β - 3)).mpr (by linarith)).const_mul (4 * Real.pi)
  have houter : ∫ ρ in Set.Ioi r⁻¹, radialFourierRieszIntegrand β r ρ ≤
      4 * Real.pi * ∫ ρ in Set.Ioi r⁻¹, ρ ^ (β - 3) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on (hint.mono_set (Ioi_subset_Ioi hr_inv.le)) houter_int
      measurableSet_Ioi fun ρ hρ ↦ ?_
    exact radialFourierRieszIntegrand_le_large β r (hr_inv.trans hρ)
  rw [hsplit, radialRieszScaledSplit_apply, mul_add]
  exact add_le_add hinner houter

/-- Power domination `J_FR(β, r) ≤ 4π (1 / β + 1 / (2 - β)) * r ^ (2 - β)` for `0 < β < 2`
and `r ≥ 0`. -/
theorem radialFourierRieszIntegral_le_rpow {β r : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2) (hr : 0 ≤ r) :
    radialFourierRieszIntegral β r ≤ 4 * Real.pi * (1 / β + 1 / (2 - β)) * r ^ (2 - β) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · rw [radialFourierRieszIntegral_zero, Real.zero_rpow (by linarith : 2 - β ≠ 0), mul_zero]
  · calc
      radialFourierRieszIntegral β r ≤ 4 * Real.pi * radialRieszScaledSplit β r :=
        radialFourierRieszIntegral_le_scaledSplit hβ0 hβ2 hr_pos
      _ = 4 * Real.pi * ((1 / β + 1 / (2 - β)) * r ^ (2 - β)) := by
        rw [radialRieszScaledSplit_eq hβ0 hβ2 hr_pos]
      _ = 4 * Real.pi * (1 / β + 1 / (2 - β)) * r ^ (2 - β) := by ring

/-- Exact scaling homogeneity `J_FR(β, s) = s ^ (2 - β) * J_FR(β, 1)` for `β < 2` and
`s ≥ 0`. -/
theorem radialFourierRieszIntegral_eq_rpow_mul {β s : ℝ} (hβ2 : β < 2) (hs : 0 ≤ s) :
    radialFourierRieszIntegral β s = s ^ (2 - β) * radialFourierRieszIntegral β 1 := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [radialFourierRieszIntegral_zero, Real.zero_rpow (by linarith : 2 - β ≠ 0), zero_mul]
  · have hchg := MeasureTheory.integral_comp_mul_left_Ioi
        (radialFourierRieszIntegrand β 1) 0 hs_pos
    rw [mul_zero, smul_eq_mul] at hchg
    have hfun : Set.EqOn
        (fun ρ ↦ s ^ (3 - β) * radialFourierRieszIntegrand β 1 (s * ρ))
        (radialFourierRieszIntegrand β s) (Set.Ioi 0) := by
      intro ρ (hρ : 0 < ρ)
      have hsρ : 0 < s * ρ := mul_pos hs_pos hρ
      dsimp only
      rw [radialFourierRieszIntegrand_of_pos β 1 hsρ, radialFourierRieszIntegrand_of_pos β s hρ,
        one_mul, Real.mul_rpow hs_pos.le hρ.le]
      have hpow : s ^ (3 - β) * s ^ (β - 3) = 1 := by
        rw [← Real.rpow_add hs_pos]
        simp
      calc
        s ^ (3 - β) * (4 * Real.pi * Real.sin (s * ρ) ^ 2 * (s ^ (β - 3) * ρ ^ (β - 3)))
            = (s ^ (3 - β) * s ^ (β - 3)) *
                (4 * Real.pi * Real.sin (s * ρ) ^ 2 * ρ ^ (β - 3)) := by ring
        _ = 4 * Real.pi * Real.sin (s * ρ) ^ 2 * ρ ^ (β - 3) := by rw [hpow, one_mul]
    rw [radialFourierRieszIntegral_apply, ← setIntegral_congr_fun measurableSet_Ioi hfun,
      MeasureTheory.integral_const_mul, hchg, radialFourierRieszIntegral_apply]
    have hpow : s ^ (3 - β) * s⁻¹ = s ^ (2 - β) := by
      rw [← Real.rpow_neg_one s, ← Real.rpow_add hs_pos]
      congr 1; ring
    rw [← mul_assoc, hpow]

/-- Normalized unit-sphere Riesz chord integral `C_sph(β) = (1 / 2) * ∫ ρ in 0..2, ρ ^ (1 - β)`. -/
def unitSphereRieszChordIntegral (β : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..2, ρ ^ (1 - β)

/-- Definitional unfolding of `PaperLib.MeasureTheory.unitSphereRieszChordIntegral`. -/
theorem unitSphereRieszChordIntegral_def (β : ℝ) :
    unitSphereRieszChordIntegral β = (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..2, ρ ^ (1 - β) := by
  rw [unitSphereRieszChordIntegral]

/-- Evaluation formula for `PaperLib.MeasureTheory.unitSphereRieszChordIntegral`. -/
@[simp, grind =] theorem unitSphereRieszChordIntegral_apply (β : ℝ) :
    unitSphereRieszChordIntegral β = (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..2, ρ ^ (1 - β) := by
  rw [unitSphereRieszChordIntegral]

/-- Exact evaluation `unitSphereRieszChordIntegral β = 2 ^ (1 - β) / (2 - β)` for `β < 2`. -/
theorem unitSphereRieszChordIntegral_eq {β : ℝ} (hβ : β < 2) :
    unitSphereRieszChordIntegral β = 2 ^ (1 - β) / (2 - β) := by
  rw [unitSphereRieszChordIntegral_apply, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : 1 - β + 1 ≠ 0), sub_zero]
  have hexp : 1 - β + 1 = 2 - β := by ring
  rw [hexp]
  have htwo : (2 : ℝ) ^ (2 - β) = 2 * (2 : ℝ) ^ (1 - β) := by
    have h1 : (2 : ℝ) ^ (2 - β) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; ring
    simpa [Real.rpow_one] using h1
  rw [htwo]
  ring

/-- Positivity of `PaperLib.MeasureTheory.unitSphereRieszChordIntegral` for `β < 2`. -/
theorem unitSphereRieszChordIntegral_pos {β : ℝ} (hβ : β < 2) :
    0 < unitSphereRieszChordIntegral β := by
  rw [unitSphereRieszChordIntegral_eq hβ]
  have : 0 < 2 - β := by linarith
  positivity

/-- Radius-`r` spherical Riesz integral `K_sph(β, r) = (1 / 2) * ∫ u in 0..(2 * r), u ^ (1 - β)`. -/
def sphericalRieszIntegral (β r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(2 * r), u ^ (1 - β)

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalRieszIntegral`. -/
theorem sphericalRieszIntegral_def (β r : ℝ) :
    sphericalRieszIntegral β r = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(2 * r), u ^ (1 - β) := by
  rw [sphericalRieszIntegral]

/-- Evaluation formula for `PaperLib.MeasureTheory.sphericalRieszIntegral`. -/
@[simp, grind =] theorem sphericalRieszIntegral_apply (β r : ℝ) :
    sphericalRieszIntegral β r = (1 / 2 : ℝ) * ∫ u in (0 : ℝ)..(2 * r), u ^ (1 - β) := by
  rw [sphericalRieszIntegral]

/-- Exact evaluation `sphericalRieszIntegral β r = (2 ^ (1 - β) / (2 - β)) * r ^ (2 - β)`
for `β < 2` and `r ≥ 0`. -/
theorem sphericalRieszIntegral_eq {β r : ℝ} (hβ : β < 2) (hr : 0 ≤ r) :
    sphericalRieszIntegral β r = 2 ^ (1 - β) / (2 - β) * r ^ (2 - β) := by
  rw [sphericalRieszIntegral_apply, integral_rpow (Or.inl (by linarith)),
    Real.zero_rpow (by linarith : 1 - β + 1 ≠ 0), sub_zero]
  have hexp : 1 - β + 1 = 2 - β := by ring
  rw [hexp, Real.mul_rpow zero_le_two hr]
  have htwo : (2 : ℝ) ^ (2 - β) = 2 * (2 : ℝ) ^ (1 - β) := by
    have h1 : (2 : ℝ) ^ (2 - β) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 - β) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; ring
    simpa [Real.rpow_one] using h1
  rw [htwo]
  ring

/-- Factorization `sphericalRieszIntegral β r = unitSphereRieszChordIntegral β * r ^ (2 - β)`
for `β < 2` and `r ≥ 0`. -/
theorem sphericalRieszIntegral_eq_chord_mul {β r : ℝ} (hβ : β < 2) (hr : 0 ≤ r) :
    sphericalRieszIntegral β r = unitSphereRieszChordIntegral β * r ^ (2 - β) := by
  rw [sphericalRieszIntegral_eq hβ hr, unitSphereRieszChordIntegral_eq hβ]

/-- Nonnegativity of `PaperLib.MeasureTheory.sphericalRieszIntegral` for `β < 2` and `r ≥ 0`. -/
theorem sphericalRieszIntegral_nonneg {β r : ℝ} (hβ : β < 2) (hr : 0 ≤ r) :
    0 ≤ sphericalRieszIntegral β r := by
  rw [sphericalRieszIntegral_eq hβ hr]
  have : 0 < 2 - β := by linarith
  positivity

/-- Positivity of `PaperLib.MeasureTheory.sphericalRieszIntegral` for `β < 2` and `r > 0`. -/
theorem sphericalRieszIntegral_pos {β r : ℝ} (hβ : β < 2) (hr : 0 < r) :
    0 < sphericalRieszIntegral β r := by
  rw [sphericalRieszIntegral_eq hβ hr.le]
  have : 0 < 2 - β := by linarith
  positivity

end SplitAndSphericalRiesz

/-! ### 3. Time-Weighted Integrals and Uniform Dalang–Sanz-Solé Estimates -/

section TimeWeightedBounds

/-- Interval integrability of `r ↦ c * (t - r) ^ γ` on `[0, t]` whenever `-1 < γ`. -/
theorem intervalIntegrable_const_mul_time_sub_rpow (c : ℝ) {γ : ℝ} (hγ : -1 < γ) (t : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ c * (t - r) ^ γ) volume 0 t := by
  have h := (intervalIntegral.intervalIntegrable_rpow' hγ (a := (0 : ℝ)) (b := t)).comp_sub_left t
  simpa only [sub_self, sub_zero] using h.symm.const_mul c

/-- Exact evaluation `∫ r in 0..t, (t - r) ^ γ = t ^ (γ + 1) / (γ + 1)` for `-1 < γ`. -/
theorem integral_zero_time_sub_rpow {γ : ℝ} (hγ : -1 < γ) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, (t - r) ^ γ = t ^ (γ + 1) / (γ + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ γ) t, sub_self, sub_zero,
    integral_rpow (Or.inl hγ), Real.zero_rpow (by linarith : γ + 1 ≠ 0), sub_zero]

private lemma ae_uIoc_inv_mul_rpow (β t : ℝ) :
    (fun r : ℝ ↦ (t - r)⁻¹ * (t - r) ^ (2 - β)) =ᵐ[volume.restrict (uIoc 0 t)]
      fun r : ℝ ↦ (t - r) ^ (1 - β) := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with r hr
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hexp : (1 - β : ℝ) = (2 - β) - 1 := by ring
  rw [hexp, Real.rpow_sub_one htr, div_eq_inv_mul]

private lemma ae_uIoc_eq_inv_mul_rpow (β t h : ℝ) :
    (fun r : ℝ ↦ ((t + h - r) / (t - r)) * (t - r) ^ (2 - β)) =ᵐ[volume.restrict (uIoc 0 t)]
      fun r : ℝ ↦ (t - r) ^ (2 - β) + h * (t - r) ^ (1 - β) := by
  filter_upwards [ae_restrict_of_ae (volume.ae_ne t), ae_uIoc_inv_mul_rpow β t] with r hr hpow
  have htr : t - r ≠ 0 := sub_ne_zero.mpr hr.symm
  have hdiv : (t + h - r) / (t - r) = 1 + h * (t - r)⁻¹ := by
    field_simp [htr]
    ring
  calc
    ((t + h - r) / (t - r)) * (t - r) ^ (2 - β)
        = (1 + h * (t - r)⁻¹) * (t - r) ^ (2 - β) := by rw [hdiv]
    _ = (t - r) ^ (2 - β) + h * ((t - r)⁻¹ * (t - r) ^ (2 - β)) := by ring
    _ = (t - r) ^ (2 - β) + h * (t - r) ^ (1 - β) := by rw [hpow]

/-- Interval integrability of `r ↦ (t - r)⁻¹ * (t - r) ^ (2 - β)` on `[0, t]` for `β < 2`. -/
theorem intervalIntegrable_inv_mul_time_sub_rpow {β : ℝ} (hβ : β < 2) (t : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ (t - r)⁻¹ * (t - r) ^ (2 - β)) volume 0 t := by
  have hint := intervalIntegrable_const_mul_time_sub_rpow (1 : ℝ) (γ := 1 - β) (by linarith) t
  simp only [one_mul] at hint
  exact hint.congr_ae (ae_uIoc_inv_mul_rpow β t).symm

/-- Exact evaluation `∫ r in 0..t, (t - r)⁻¹ * (t - r) ^ (2 - β) = t ^ (2 - β) / (2 - β)` for
`β < 2`. -/
theorem integral_inv_mul_time_sub_rpow {β : ℝ} (hβ : β < 2) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * (t - r) ^ (2 - β) = t ^ (2 - β) / (2 - β) := by
  rw [intervalIntegral.integral_congr_ae_restrict (ae_uIoc_inv_mul_rpow β t),
    integral_zero_time_sub_rpow (by linarith : -1 < 1 - β)]
  have hexp : 1 - β + 1 = 2 - β := by ring
  rw [hexp]

/-- Interval integrability of the time-weighted kernel `((t + h - r) / (t - r)) * (t - r) ^ (2 - β)`
on `[0, t]` for `β < 2`. -/
theorem intervalIntegrable_timeWeighted_rpow {β : ℝ} (hβ : β < 2) (t h : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ ((t + h - r) / (t - r)) * (t - r) ^ (2 - β)) volume 0 t := by
  have h1 := intervalIntegrable_const_mul_time_sub_rpow (1 : ℝ) (γ := 2 - β) (by linarith) t
  have h2 := intervalIntegrable_const_mul_time_sub_rpow h (γ := 1 - β) (by linarith) t
  simp only [one_mul] at h1
  exact (h1.add h2).congr_ae (ae_uIoc_eq_inv_mul_rpow β t h).symm

/-- Exact evaluation of `∫ r in 0..t, ((t + h - r) / (t - r)) * (t - r) ^ (2 - β)` for
`β < 2`. -/
theorem integral_timeWeighted_rpow_eq {β : ℝ} (hβ : β < 2) (t h : ℝ) :
    ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * (t - r) ^ (2 - β) =
      t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β)) := by
  have h1 := intervalIntegrable_const_mul_time_sub_rpow (1 : ℝ) (γ := 2 - β) (by linarith) t
  have h2 := intervalIntegrable_const_mul_time_sub_rpow h (γ := 1 - β) (by linarith) t
  simp only [one_mul] at h1
  rw [intervalIntegral.integral_congr_ae_restrict (ae_uIoc_eq_inv_mul_rpow β t h),
    intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_zero_time_sub_rpow (by linarith : -1 < 2 - β),
    integral_zero_time_sub_rpow (by linarith : -1 < 1 - β)]
  have hexp1 : 2 - β + 1 = 3 - β := by ring
  have hexp2 : 1 - β + 1 = 2 - β := by ring
  rw [hexp1, hexp2]

private lemma exists_timeWeighted_of_eq_and_le_rpow {g : ℝ → ℝ} {β c₀ c T : ℝ}
    (hβ : β < 2) (hc : 0 ≤ c) (hT : 0 < T)
    (hg_eq : ∀ s, 0 < s → g s = c₀ * s ^ (2 - β))
    (hg_le : ∀ s, 0 < s → g s ≤ c * s ^ (2 - β)) :
    (∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∫ r in (0 : ℝ)..t, g (t - r) ≤ C * T) ∧
    (∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * g (t - r) ≤ C * (T + h)) ∧
    (∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * g (t - r) ≤ C) := by
  let C0 : ℝ := max (c + 1) 1 * max (T ^ (2 - β) / (3 - β)) (T ^ (2 - β) / (2 - β))
  have h3β : 0 < 3 - β := by linarith
  have h2β : 0 < 2 - β := by linarith
  have hC0 : 0 < C0 := by positivity
  refine ⟨⟨C0, hC0, fun t ht ↦ ?_⟩, ⟨C0, hC0, fun t ht h hh ↦ ?_⟩, ⟨C0, hC0, fun t ht ↦ ?_⟩⟩
  · have hint_g : IntervalIntegrable (fun r : ℝ ↦ g (t - r)) volume 0 t := by
      refine (intervalIntegrable_const_mul_time_sub_rpow c₀ (by linarith : -1 < 2 - β) t).congr_uIoo
        ?_
      rw [uIoo_of_le ht.1]
      exact fun r hr ↦ (hg_eq (t - r) (sub_pos.mpr hr.2)).symm
    have hint_c : IntervalIntegrable (fun r : ℝ ↦ c * (t - r) ^ (2 - β)) volume 0 t :=
      intervalIntegrable_const_mul_time_sub_rpow c (by linarith : -1 < 2 - β) t
    have hle : ∫ r in (0 : ℝ)..t, g (t - r) ≤ c * (t ^ (2 - β + 1) / (2 - β + 1)) := by
      calc
        ∫ r in (0 : ℝ)..t, g (t - r)
            ≤ ∫ r in (0 : ℝ)..t, c * (t - r) ^ (2 - β) :=
          intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hint_g hint_c
            fun r hr ↦ hg_le (t - r) (sub_pos.mpr hr.2)
        _ = c * (t ^ (2 - β + 1) / (2 - β + 1)) := by
          rw [intervalIntegral.integral_const_mul,
            integral_zero_time_sub_rpow (by linarith : -1 < 2 - β)]
    have hpow : t ^ (3 - β) ≤ T ^ (2 - β) * t := by
      have hexp : 3 - β = (2 - β) + 1 := by ring
      rw [hexp, Real.rpow_add_of_nonneg ht.1 (by linarith) zero_le_one, Real.rpow_one]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) ht.1
    have hdiv : c * (t ^ (2 - β + 1) / (2 - β + 1)) ≤
        max (c + 1) 1 * (T ^ (2 - β) / (3 - β) * T) := by
      have h3 : 2 - β + 1 = 3 - β := by ring
      rw [h3]
      calc
        c * (t ^ (3 - β) / (3 - β))
            ≤ c * (T ^ (2 - β) * T / (3 - β)) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ h3β.le) hc
          exact hpow.trans (mul_le_mul_of_nonneg_left ht.2 (Real.rpow_nonneg hT.le _))
        _ ≤ max (c + 1) 1 * (T ^ (2 - β) / (3 - β) * T) := by
          have hc_le : c ≤ max (c + 1) 1 := le_trans (by linarith) (le_max_left _ _)
          calc
            c * (T ^ (2 - β) * T / (3 - β)) = c * (T ^ (2 - β) / (3 - β) * T) := by ring
            _ ≤ max (c + 1) 1 * (T ^ (2 - β) / (3 - β) * T) :=
              mul_le_mul_of_nonneg_right hc_le (by positivity)
    exact hle.trans (hdiv.trans (by
      calc
        max (c + 1) 1 * (T ^ (2 - β) / (3 - β) * T)
            = max (c + 1) 1 * (T ^ (2 - β) / (3 - β)) * T := by ring
        _ ≤ C0 * T := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _)
            (by positivity)) hT.le))
  · have hint_g : IntervalIntegrable
        (fun r : ℝ ↦ ((t + h - r) / (t - r)) * g (t - r)) volume 0 t := by
      refine ((intervalIntegrable_timeWeighted_rpow hβ t h).const_mul c₀).congr_uIoo ?_
      rw [uIoo_of_le ht.1]
      intro r hr
      dsimp only
      rw [hg_eq (t - r) (sub_pos.mpr hr.2)]
      ring
    have hint_c : IntervalIntegrable
        (fun r : ℝ ↦ c * (((t + h - r) / (t - r)) * (t - r) ^ (2 - β))) volume 0 t :=
      (intervalIntegrable_timeWeighted_rpow hβ t h).const_mul c
    have hle : ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * g (t - r) ≤
        c * (t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β))) := by
      calc
        ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * g (t - r)
            ≤ ∫ r in (0 : ℝ)..t, c * (((t + h - r) / (t - r)) * (t - r) ^ (2 - β)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hint_g hint_c fun r hr ↦ ?_
          have htr : 0 < t - r := sub_pos.mpr hr.2
          have hw : 0 ≤ (t + h - r) / (t - r) := div_nonneg (by linarith) htr.le
          calc
            ((t + h - r) / (t - r)) * g (t - r)
                ≤ ((t + h - r) / (t - r)) * (c * (t - r) ^ (2 - β)) :=
              mul_le_mul_of_nonneg_left (hg_le (t - r) htr) hw
            _ = c * (((t + h - r) / (t - r)) * (t - r) ^ (2 - β)) := by ring
        _ = c * (t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β))) := by
          rw [intervalIntegral.integral_const_mul, integral_timeWeighted_rpow_eq hβ]
    have ht1 : t ^ (3 - β) ≤ T ^ (2 - β) * T := by
      have hexp : 3 - β = (2 - β) + 1 := by ring
      rw [hexp, Real.rpow_add_of_nonneg ht.1 (by linarith) zero_le_one, Real.rpow_one]
      exact mul_le_mul (Real.rpow_le_rpow ht.1 ht.2 (by linarith)) ht.2 ht.1 (by positivity)
    have ht2 : t ^ (2 - β) ≤ T ^ (2 - β) := Real.rpow_le_rpow ht.1 ht.2 (by linarith)
    have hsum : t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β)) ≤
        max (T ^ (2 - β) / (3 - β)) (T ^ (2 - β) / (2 - β)) * (T + h) := by
      calc
        t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β))
            ≤ T ^ (2 - β) / (3 - β) * T + T ^ (2 - β) / (2 - β) * h := by
          refine add_le_add ?_ ?_
          · calc
              t ^ (3 - β) / (3 - β) ≤ (T ^ (2 - β) * T) / (3 - β) :=
                div_le_div_of_nonneg_right ht1 h3β.le
              _ = T ^ (2 - β) / (3 - β) * T := by ring
          · rw [mul_comm h]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ht2 h2β.le) hh
        _ ≤ max (T ^ (2 - β) / (3 - β)) (T ^ (2 - β) / (2 - β)) * (T + h) := by
          rw [mul_add]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hT.le)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hh)
    have hc_le : c ≤ max (c + 1) 1 := le_trans (by linarith) (le_max_left _ _)
    refine hle.trans (by
      calc
        c * (t ^ (3 - β) / (3 - β) + h * (t ^ (2 - β) / (2 - β)))
            ≤ max (c + 1) 1 * (max (T ^ (2 - β) / (3 - β)) (T ^ (2 - β) / (2 - β)) * (T + h)) :=
          mul_le_mul hc_le hsum (add_nonneg (div_nonneg (Real.rpow_nonneg ht.1 _) h3β.le)
            (mul_nonneg hh (div_nonneg (Real.rpow_nonneg ht.1 _) h2β.le))) (by positivity)
        _ = C0 * (T + h) := by ring)
  · have hint_g : IntervalIntegrable (fun r : ℝ ↦ (t - r)⁻¹ * g (t - r)) volume 0 t := by
      refine ((intervalIntegrable_inv_mul_time_sub_rpow hβ t).const_mul c₀).congr_uIoo ?_
      rw [uIoo_of_le ht.1]
      intro r hr
      dsimp only
      rw [hg_eq (t - r) (sub_pos.mpr hr.2)]
      ring
    have hint_c : IntervalIntegrable
        (fun r : ℝ ↦ c * ((t - r)⁻¹ * (t - r) ^ (2 - β))) volume 0 t :=
      (intervalIntegrable_inv_mul_time_sub_rpow hβ t).const_mul c
    have hle : ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * g (t - r) ≤ c * (t ^ (2 - β) / (2 - β)) := by
      calc
        ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * g (t - r)
            ≤ ∫ r in (0 : ℝ)..t, c * ((t - r)⁻¹ * (t - r) ^ (2 - β)) := by
          refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 hint_g hint_c fun r hr ↦ ?_
          have htr : 0 < t - r := sub_pos.mpr hr.2
          calc
            (t - r)⁻¹ * g (t - r)
                ≤ (t - r)⁻¹ * (c * (t - r) ^ (2 - β)) :=
              mul_le_mul_of_nonneg_left (hg_le (t - r) htr) (inv_nonneg.mpr htr.le)
            _ = c * ((t - r)⁻¹ * (t - r) ^ (2 - β)) := by ring
        _ = c * (t ^ (2 - β) / (2 - β)) := by
          rw [intervalIntegral.integral_const_mul, integral_inv_mul_time_sub_rpow hβ]
    have ht2 : t ^ (2 - β) ≤ T ^ (2 - β) := Real.rpow_le_rpow ht.1 ht.2 (by linarith)
    have hc_le : c ≤ max (c + 1) 1 := le_trans (by linarith) (le_max_left _ _)
    refine hle.trans (by
      calc
        c * (t ^ (2 - β) / (2 - β))
            ≤ max (c + 1) 1 * (T ^ (2 - β) / (2 - β)) :=
          mul_le_mul hc_le (div_le_div_of_nonneg_right ht2 h2β.le)
            (div_nonneg (Real.rpow_nonneg ht.1 _) h2β.le) (by positivity)
        _ ≤ C0 := by
          refine mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))

/-- Interval integrability of `r ↦ ((t + h - r) / (t - r)) * sphericalRieszIntegral β (t - r)`
on `[0, t]` for `β < 2` and `t ≥ 0`. -/
theorem intervalIntegrable_timeWeighted_sphericalRieszIntegral {β t : ℝ} (hβ : β < 2)
    (ht : 0 ≤ t) (h : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ ((t + h - r) / (t - r)) * sphericalRieszIntegral β (t - r))
      volume 0 t := by
  have hint := (intervalIntegrable_timeWeighted_rpow hβ t h).const_mul (2 ^ (1 - β) / (2 - β))
  refine hint.congr fun r hr ↦ ?_
  rw [uIoc_of_le ht] at hr
  rw [sphericalRieszIntegral_eq hβ (sub_nonneg.mpr hr.2)]
  ring

/-- Interval integrability of `r ↦ (t - r)⁻¹ * sphericalRieszIntegral β (t - r)` on `[0, t]`
for `β < 2` and `t ≥ 0`. -/
theorem intervalIntegrable_inv_mul_sphericalRieszIntegral {β t : ℝ} (hβ : β < 2) (ht : 0 ≤ t) :
    IntervalIntegrable (fun r : ℝ ↦ (t - r)⁻¹ * sphericalRieszIntegral β (t - r)) volume 0 t := by
  have hint := (intervalIntegrable_inv_mul_time_sub_rpow hβ t).const_mul (2 ^ (1 - β) / (2 - β))
  refine hint.congr fun r hr ↦ ?_
  rw [uIoc_of_le ht] at hr
  rw [sphericalRieszIntegral_eq hβ (sub_nonneg.mpr hr.2)]
  ring

/-- Unweighted `O(T)` time bound for `sphericalRieszIntegral β (t - r)` when `β < 2`. -/
theorem exists_sphericalRieszIntegral_time_integral_le {β T : ℝ} (hβ : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∫ r in (0 : ℝ)..t, sphericalRieszIntegral β (t - r) ≤ C * T :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ (div_nonneg (by positivity) (by linarith)) hT
    (fun _ hs ↦ sphericalRieszIntegral_eq hβ hs.le)
    (fun _ hs ↦ (sphericalRieszIntegral_eq hβ hs.le).le)).1

/-- Time-weighted `O(T + h)` bound for `sphericalRieszIntegral β (t - r)` when `β < 2`. -/
theorem exists_timeWeighted_sphericalRieszIntegral_le {β T : ℝ} (hβ : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * sphericalRieszIntegral β (t - r) ≤
        C * (T + h) :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ (div_nonneg (by positivity) (by linarith)) hT
    (fun _ hs ↦ sphericalRieszIntegral_eq hβ hs.le)
    (fun _ hs ↦ (sphericalRieszIntegral_eq hβ hs.le).le)).2.1

/-- Unweighted `O(1)` inverse-time bound for `sphericalRieszIntegral β (t - r)` when `β < 2`. -/
theorem exists_inv_time_sphericalRieszIntegral_le {β T : ℝ} (hβ : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * sphericalRieszIntegral β (t - r) ≤ C :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ (div_nonneg (by positivity) (by linarith)) hT
    (fun _ hs ↦ sphericalRieszIntegral_eq hβ hs.le)
    (fun _ hs ↦ (sphericalRieszIntegral_eq hβ hs.le).le)).2.2

/-- Time-weighted `O(h)` bound for `h * ∫_0^t (t - r)⁻¹ K_sph(β, t - r) dr` when `β < 2`. -/
theorem exists_mul_inv_time_sphericalRieszIntegral_le {β T : ℝ} (hβ : β < 2) (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      h * ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * sphericalRieszIntegral β (t - r) ≤ C * h := by
  obtain ⟨C, hC, hbound⟩ := exists_inv_time_sphericalRieszIntegral_le hβ hT
  exact ⟨C, hC, fun t ht h hh ↦ by
    rw [mul_comm C h]
    exact mul_le_mul_of_nonneg_left (hbound t ht) hh⟩

/-- Unweighted `O(T)` time bound for `radialRieszScaledSplit β (t - r)` when `0 < β < 2`. -/
theorem exists_radialRieszScaledSplit_time_integral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, radialRieszScaledSplit β (t - r) ≤ C * T :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith))) hT
    (fun _ hs ↦ radialRieszScaledSplit_eq hβ0 hβ2 hs)
    (fun _ hs ↦ (radialRieszScaledSplit_eq hβ0 hβ2 hs).le)).1

/-- Time-weighted `O(T + h)` bound for `radialRieszScaledSplit β (t - r)` when `0 < β < 2`. -/
theorem exists_timeWeighted_radialRieszScaledSplit_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * radialRieszScaledSplit β (t - r) ≤
        C * (T + h) :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith))) hT
    (fun _ hs ↦ radialRieszScaledSplit_eq hβ0 hβ2 hs)
    (fun _ hs ↦ (radialRieszScaledSplit_eq hβ0 hβ2 hs).le)).2.1

/-- Unweighted `O(1)` inverse-time bound for `radialRieszScaledSplit β (t - r)` when
`0 < β < 2`. -/
theorem exists_inv_time_radialRieszScaledSplit_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * radialRieszScaledSplit β (t - r) ≤ C :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith))) hT
    (fun _ hs ↦ radialRieszScaledSplit_eq hβ0 hβ2 hs)
    (fun _ hs ↦ (radialRieszScaledSplit_eq hβ0 hβ2 hs).le)).2.2

/-- Time-weighted `O(h)` bound for `h * ∫_0^t (t - r)⁻¹ S_{1/r}(β, t - r) dr` when
`0 < β < 2`. -/
theorem exists_mul_inv_time_radialRieszScaledSplit_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      h * ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * radialRieszScaledSplit β (t - r) ≤ C * h := by
  obtain ⟨C, hC, hbound⟩ := exists_inv_time_radialRieszScaledSplit_le hβ0 hβ2 hT
  exact ⟨C, hC, fun t ht h hh ↦ by
    rw [mul_comm C h]
    exact mul_le_mul_of_nonneg_left (hbound t ht) hh⟩

/-- Unweighted `O(T)` time bound for `radialFourierRieszIntegral β (t - r)` when `0 < β < 2`. -/
theorem exists_radialFourierRieszIntegral_time_integral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, radialFourierRieszIntegral β (t - r) ≤ C * T :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (mul_nonneg (by positivity)
      (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith)))) hT
    (fun _ hs ↦ by rw [radialFourierRieszIntegral_eq_rpow_mul hβ2 hs.le, mul_comm])
    (fun _ hs ↦ radialFourierRieszIntegral_le_rpow hβ0 hβ2 hs.le)).1

/-- Time-weighted `O(T + h)` bound for `radialFourierRieszIntegral β (t - r)` when
`0 < β < 2`. -/
theorem exists_timeWeighted_radialFourierRieszIntegral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      ∫ r in (0 : ℝ)..t, ((t + h - r) / (t - r)) * radialFourierRieszIntegral β (t - r) ≤
        C * (T + h) :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (mul_nonneg (by positivity)
      (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith)))) hT
    (fun _ hs ↦ by rw [radialFourierRieszIntegral_eq_rpow_mul hβ2 hs.le, mul_comm])
    (fun _ hs ↦ radialFourierRieszIntegral_le_rpow hβ0 hβ2 hs.le)).2.1

/-- Dalang–Sanz-Solé Lemma 2.3 (`b = 1`): uniform `O(1)` bound for
`∫_0^t (t - r)⁻¹ J_FR(β, t - r) dr` when `0 < β < 2`. -/
theorem exists_inv_time_radialFourierRieszIntegral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * radialFourierRieszIntegral β (t - r) ≤ C :=
  (exists_timeWeighted_of_eq_and_le_rpow hβ2
    (mul_nonneg (by positivity)
      (add_nonneg (one_div_nonneg.mpr hβ0.le) (one_div_nonneg.mpr (by linarith)))) hT
    (fun _ hs ↦ by rw [radialFourierRieszIntegral_eq_rpow_mul hβ2 hs.le, mul_comm])
    (fun _ hs ↦ radialFourierRieszIntegral_le_rpow hβ0 hβ2 hs.le)).2.2

/-- Time-weighted `O(h)` bound for `h * ∫_0^t (t - r)⁻¹ J_FR(β, t - r) dr` when `0 < β < 2`. -/
theorem exists_mul_inv_time_radialFourierRieszIntegral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T, ∀ h ≥ 0,
      h * ∫ r in (0 : ℝ)..t, (t - r)⁻¹ * radialFourierRieszIntegral β (t - r) ≤ C * h := by
  obtain ⟨C, hC, hbound⟩ := exists_inv_time_radialFourierRieszIntegral_le hβ0 hβ2 hT
  exact ⟨C, hC, fun t ht h hh ↦ by
    rw [mul_comm C h]
    exact mul_le_mul_of_nonneg_left (hbound t ht) hh⟩

/-- Unweighted `O(T)` time bound for `radialRieszUnitSplit β (t - r)` when `0 < β < 2`. -/
theorem exists_radialRieszUnitSplit_time_integral_le {β T : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hT : 0 < T) :
    ∃ C > 0, ∀ t ∈ Set.Icc 0 T,
      ∫ r in (0 : ℝ)..t, radialRieszUnitSplit β (t - r) ≤ C * T := by
  refine ⟨T ^ 2 / (3 * β) + 1 / (2 - β), by
    have : 0 < 2 - β := by linarith
    positivity, fun t ht ↦ ?_⟩
  have hfun : (fun r : ℝ ↦ radialRieszUnitSplit β (t - r)) =
      fun r ↦ (1 / β) * (t - r) ^ (2 : ℝ) + (1 / (2 - β)) := by
    ext r
    rw [radialRieszUnitSplit_eq hβ0 hβ2 (t - r)]
    norm_num [div_eq_mul_inv, mul_comm]
  have h1 := intervalIntegrable_const_mul_time_sub_rpow (1 / β) (γ := (2 : ℝ)) (by norm_num) t
  have h2 := intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := t) (c := 1 / (2 - β))
  rw [hfun, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    integral_zero_time_sub_rpow (by norm_num : (-1 : ℝ) < 2),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpow : (1 / β) * (t ^ ((2 : ℝ) + 1) / ((2 : ℝ) + 1)) = t ^ 3 / (3 * β) := by
    have h3 : (2 : ℝ) + 1 = (3 : ℝ) := by norm_num
    rw [h3, Real.rpow_ofNat]
    ring
  rw [hpow]
  have ht3 : t ^ 3 ≤ T ^ 2 * T := by
    calc
      t ^ 3 = t ^ 2 * t := by ring
      _ ≤ T ^ 2 * T := mul_le_mul (sq_le_sq' (by linarith [ht.1, ht.2]) ht.2) ht.2 ht.1
        (sq_nonneg T)
  calc
    t ^ 3 / (3 * β) + t * (1 / (2 - β))
        ≤ (T ^ 2 * T) / (3 * β) + T * (1 / (2 - β)) :=
      add_le_add (div_le_div_of_nonneg_right ht3 (by positivity))
        (mul_le_mul_of_nonneg_right ht.2 (one_div_nonneg.mpr (by linarith)))
    _ = (T ^ 2 / (3 * β) + 1 / (2 - β)) * T := by ring

end TimeWeightedBounds

end PaperLib.MeasureTheory
