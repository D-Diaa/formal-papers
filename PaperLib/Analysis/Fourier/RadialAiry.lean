/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Fourier.L2Multiplier

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PaperLib.Analysis.Fourier.RadialBessel
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Two-Dimensional Disk Airy Fourier Transform and Gaussian Approximate Identity

This module establishes the radial Bessel antiderivative and closed-form two-dimensional Fourier
transforms for uniform circular apertures (Airy diffraction patterns) and scaled Gaussians on
`EuclideanSpace ℝ (Fin 2)`, together with the `L²` approximate-identity convergence of the
unit-integral Gaussian convolution family, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Bessel order-zero radial antiderivative**:
   Scaling the radial Bessel derivative identity `Real.hasDerivAt_mul_besselJ_one` from
   `PaperLib.Analysis.RadonTransform.BesselZero` proves `(r J₁(a r))' = a r J₀(a r)`
   (`MeasureTheory.hasDerivAt_mul_besselJ_one`) and the fundamental-theorem radial integral
   `∫ r in 0..θ, r J₀(a r) dr = (θ / a) J₁(a θ)` (`MeasureTheory.integral_mul_besselJ_zero`).
2. **Uniform 2D disk indicator and Airy pattern**:
   For `uniformDisk2D I₀ θ ρ = if ‖ρ‖ ≤ θ then I₀ else 0`, we establish `L¹` and `L²` membership
   (`MeasureTheory.integrable_uniformDisk2D`, `MeasureTheory.memLp_uniformDisk2D_two`), evaluate
   the zero-frequency integral `𝓕 (uniformDisk2D I₀ θ) 0 = I₀ π θ^2`
   (`MeasureTheory.fourier_uniformDisk2D_zero`) via the 2D closed-ball volume, and deduce the
   nonzero-frequency Airy formula
   `𝓕 (uniformDisk2D I₀ θ) ξ = I₀ π θ^2 (2 J₁(2π θ ‖ξ‖) / (2π θ ‖ξ‖))`
   (`MeasureTheory.fourier_uniformDisk2D_ne_zero`) from the 2D Bochner–Hankel radial Fourier
   theorem (`MeasureTheory.fourier_radial`), along with the inverse Fourier formulas
   (`MeasureTheory.fourierInv_uniformDisk2D_zero`,
   `MeasureTheory.fourierInv_uniformDisk2D_ne_zero`).
3. **Scaled 2D Gaussians and `L²` approximate identity**:
   For `scaledGaussian2D I₀ σ ρ = I₀ exp (-‖ρ‖^2 / (2 σ^2))` (`σ ≠ 0`), we establish `L¹` and `L²`
   membership (`MeasureTheory.integrable_scaledGaussian2D`,
   `MeasureTheory.memLp_scaledGaussian2D_two`) and evaluate its 2D Fourier transform
   `𝓕 (scaledGaussian2D I₀ σ) ξ = I₀ (2π σ^2) exp (-2π^2 σ^2 ‖ξ‖^2)`
   (`MeasureTheory.fourier_scaledGaussian2D`). Specializing to `I₀ = (2π ε^2)⁻¹` defines the
   unit-integral Gaussian kernel `MeasureTheory.unitGaussian2D`, which satisfies
   `∫ ρ, unitGaussian2D ε ρ = 1` (`MeasureTheory.integral_unitGaussian2D`),
   `𝓕 (unitGaussian2D ε) ξ = exp (-2π^2 ε^2 ‖ξ‖^2)` (`MeasureTheory.fourier_unitGaussian2D`),
   explicit `L²` convolution representation (`MeasureTheory.coeFn_unitGaussian2DMultiplier`,
   `MeasureTheory.toLp_unitGaussian2D_convolution_eq`), and strong `L²` approximate-identity
   convergence `‖unitGaussian2DMultiplier ε u - u‖ → 0` as `ε → 0⁺`
   (`MeasureTheory.tendsto_unitGaussian2D_conv_L2`).

## Main definitions

* `MeasureTheory.uniformDisk2D`: uniform two-dimensional disk indicator of amplitude `I₀` and
  radius `θ`.
* `MeasureTheory.scaledGaussian2D`: scaled two-dimensional Gaussian kernel
  `ρ ↦ I₀ * exp (-‖ρ‖ ^ 2 / (2 * σ ^ 2))`.
* `MeasureTheory.unitGaussian2D`: unit-integral two-dimensional Gaussian approximate-identity
  kernel `scaledGaussian2D (1 / (2 * π * ε ^ 2)) ε`.
* `MeasureTheory.unitGaussian2DSymbol`: the `L^∞` Fourier symbol `𝓕 (unitGaussian2D ε)`.
* `MeasureTheory.unitGaussian2DMultiplier`: the `L²` Fourier multiplier operator associated to
  `unitGaussian2DSymbol ε`.

## Main results

* `MeasureTheory.hasDerivAt_mul_besselJ_one`, `MeasureTheory.integral_mul_besselJ_zero`: Bessel
  order-zero radial antiderivative and definite integral on `[0, θ]`.
* `MeasureTheory.integrable_uniformDisk2D`, `MeasureTheory.memLp_uniformDisk2D_two`,
  `MeasureTheory.integral_uniformDisk2D`, `MeasureTheory.fourier_uniformDisk2D_zero`,
  `MeasureTheory.fourier_uniformDisk2D_ne_zero`, `MeasureTheory.fourierInv_uniformDisk2D_zero`,
  `MeasureTheory.fourierInv_uniformDisk2D_ne_zero`: integrability, square-integrability, and
  Airy Fourier/inverse-Fourier formulas for `uniformDisk2D`.
* `MeasureTheory.integrable_scaledGaussian2D`, `MeasureTheory.memLp_scaledGaussian2D_two`,
  `MeasureTheory.fourier_scaledGaussian2D`, `MeasureTheory.fourierInv_scaledGaussian2D`,
  `MeasureTheory.integral_scaledGaussian2D`: integrability, square-integrability, and closed-form
  Fourier transforms for `scaledGaussian2D`.
* `MeasureTheory.integrable_unitGaussian2D`, `MeasureTheory.memLp_unitGaussian2D_two`,
  `MeasureTheory.integral_unitGaussian2D`, `MeasureTheory.fourier_unitGaussian2D`,
  `MeasureTheory.memLp_fourier_unitGaussian2D_top`, `MeasureTheory.norm_unitGaussian2DSymbol_le`,
  `MeasureTheory.fourier_unitGaussian2DMultiplier`,
  `MeasureTheory.norm_unitGaussian2DMultiplier_le`,
  `MeasureTheory.norm_unitGaussian2DMultiplier_apply_le`,
  `MeasureTheory.coeFn_unitGaussian2DMultiplier`,
  `MeasureTheory.toLp_unitGaussian2D_convolution_eq`,
  `MeasureTheory.tendsto_unitGaussian2D_conv_L2`: unit-integral normalization, `L²` convolution
  representation, and strong `L²` approximate-identity convergence.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, New York, 2014,
  doi:10.1007/978-1-4939-1194-3.
* R. Bracewell, *Fourier Analysis and Imaging*, Springer, Boston, 2003,
  doi:10.1007/978-1-4419-8963-5.
* M. Pinsky, *Introduction to Fourier Analysis and Wavelets*, Graduate Studies in Mathematics
  102, American Mathematical Society, Providence, 2009, doi:10.1090/gsm/102.
* A. B. Bhatia and E. Wolf, *On the circle polynomials of Zernike and related orthogonal sets*,
  Math. Proc. Cambridge Philos. Soc. **50** (1954), 40–48, doi:10.1017/s0305004100029066.
* W. N. Everitt and H. Kalf, *The Bessel differential equation and the Hankel transform*,
  J. Comput. Appl. Math. **208** (2006), 3–19, doi:10.1016/j.cam.2006.10.029.

## Tags

Bessel functions, Airy disk, radial Fourier transform, Gaussian approximate identity, L2 multiplier
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform Real SchwartzMap

namespace MeasureTheory

/-! ### Part 1: Bessel Order-Zero Radial Antiderivative -/

/-- Radial Bessel antiderivative identity `\frac{d}{dr}(r J_1(a r)) = a r J_0(a r)` for all
`a, r : ℝ`. -/
theorem hasDerivAt_mul_besselJ_one (a : ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.besselJ 1 (a * t))
      (a * r * Real.besselJ 0 (a * r)) r := by
  by_cases ha : a = 0
  · subst ha
    simpa [Real.besselJ_zero] using hasDerivAt_const r (0 : ℝ)
  · have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a r := by
      simpa using (hasDerivAt_id' r).const_mul a
    have hcomp := ((Real.hasDerivAt_mul_besselJ_one (a * r)).comp r hlin).const_mul a⁻¹
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
    · dsimp only [Function.comp_def]
      field_simp [ha]
    · field_simp [ha]

/-- Radial Bessel integral `∫ r in 0..θ, r J_0(a r) dr = (θ / a) J_1(a θ)` for `a ≠ 0` and
every `θ : ℝ`. -/
theorem integral_mul_besselJ_zero {a θ : ℝ} (ha : a ≠ 0) :
    ∫ r in (0 : ℝ)..θ, r * Real.besselJ 0 (a * r) = (θ / a) * Real.besselJ 1 (a * θ) := by
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) θ,
      HasDerivAt (fun t : ℝ ↦ t * Real.besselJ 1 (a * t) / a)
        (r * Real.besselJ 0 (a * r)) r := fun r _ ↦ by
    refine ((hasDerivAt_mul_besselJ_one a r).div_const a).congr_deriv ?_
    field_simp [ha]
  have hcont : Continuous (fun r : ℝ ↦ r * Real.besselJ 0 (a * r)) := by
    have h0 : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    exact continuous_id.mul (h0.comp (continuous_const.mul continuous_id))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 θ)]
  ring

/-! ### Part 2: Uniform 2D Disk Indicator and Airy Fourier Transform -/

private lemma memLp_two_of_integrable_of_bound {E F : Type*} [MeasurableSpace E]
    {μ : Measure E} [NormedAddCommGroup F] {f : E → F} {C : ℝ}
    (hf : Integrable f μ) (hC : ∀ x, ‖f x‖ ≤ C) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable]
  have hmul : Integrable (fun x ↦ ‖f x‖ * ‖f x‖) μ :=
    hf.norm.bdd_mul hf.norm.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs, abs_norm] using hC x)
  simpa only [sq] using hmul

/-- Two-dimensional uniform disk aperture of amplitude `I₀` and radius `θ` on
`EuclideanSpace ℝ (Fin 2)`: equals `I₀` for `‖ρ‖ ≤ θ` and `0` outside. -/
@[expose] def uniformDisk2D (I₀ θ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if ‖ρ‖ ≤ θ then (I₀ : ℂ) else 0

/-- Unfolding lemma for `MeasureTheory.uniformDisk2D`. -/
theorem uniformDisk2D_def (I₀ θ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    uniformDisk2D I₀ θ ρ = if ‖ρ‖ ≤ θ then (I₀ : ℂ) else 0 :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.uniformDisk2D`. -/
@[simp]
theorem uniformDisk2D_apply (I₀ θ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    uniformDisk2D I₀ θ ρ = if ‖ρ‖ ≤ θ then (I₀ : ℂ) else 0 :=
  rfl

/-- Indicator representation of `MeasureTheory.uniformDisk2D` on `Metric.closedBall 0 θ`. -/
theorem uniformDisk2D_eq_indicator (I₀ θ : ℝ) :
    uniformDisk2D I₀ θ =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) θ).indicator (fun _ ↦ (I₀ : ℂ)) := by
  ext ρ
  by_cases h : ‖ρ‖ ≤ θ <;> simp [uniformDisk2D_apply, h]

/-- Radial evenness of `MeasureTheory.uniformDisk2D`:
`uniformDisk2D I₀ θ (-ρ) = uniformDisk2D I₀ θ ρ`. -/
theorem uniformDisk2D_neg (I₀ θ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    uniformDisk2D I₀ θ (-ρ) = uniformDisk2D I₀ θ ρ := by
  simp [uniformDisk2D_apply]

/-- The uniform 2D disk indicator `uniformDisk2D I₀ θ` is Lebesgue integrable for all `I₀, θ`. -/
theorem integrable_uniformDisk2D (I₀ θ : ℝ) : Integrable (uniformDisk2D I₀ θ) := by
  rw [uniformDisk2D_eq_indicator]
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) θ) ≠ ⊤ :=
    measure_closedBall_lt_top.ne
  exact (integrableOn_const (C := (I₀ : ℂ)) (hs := hvol)).integrable_indicator
    measurableSet_closedBall

/-- The uniform 2D disk indicator `uniformDisk2D I₀ θ` belongs to `L²` for all `I₀, θ`. -/
theorem memLp_uniformDisk2D_two (I₀ θ : ℝ) : MemLp (uniformDisk2D I₀ θ) 2 := by
  refine memLp_two_of_integrable_of_bound (C := |I₀|) (integrable_uniformDisk2D I₀ θ) fun ρ ↦ ?_
  rw [uniformDisk2D_apply]
  split_ifs <;> simp

/-- Total integral of the uniform 2D disk indicator: for `θ ≥ 0`,
`∫ ρ, uniformDisk2D I₀ θ ρ = I₀ * π * θ ^ 2`. -/
theorem integral_uniformDisk2D (I₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ ρ, uniformDisk2D I₀ θ ρ = ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) := by
  rw [uniformDisk2D_eq_indicator,
    integral_indicator_const _ measurableSet_closedBall,
    Measure.real, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hθ, ENNReal.toReal_ofReal Real.pi_pos.le,
    Complex.real_smul]
  push_cast
  ring

/-- Zero-frequency Fourier transform of the uniform 2D disk indicator: for `θ ≥ 0`,
`𝓕 (uniformDisk2D I₀ θ) 0 = I₀ * π * θ ^ 2`. -/
theorem fourier_uniformDisk2D_zero (I₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    𝓕 (uniformDisk2D I₀ θ) 0 = ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourier_eq']
  have hint :
      (fun ρ : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ ρ (0 : EuclideanSpace ℝ (Fin 2))) * Complex.I) •
          uniformDisk2D I₀ θ ρ) =
      uniformDisk2D I₀ θ := by
    ext ρ
    simp
  rw [hint, integral_uniformDisk2D I₀ hθ]

/-- Nonzero-frequency Airy Fourier transform of the uniform 2D disk indicator: for `θ ≥ 0` and
`ξ ≠ 0`, `𝓕 (uniformDisk2D I₀ θ) ξ = I₀ * π * θ ^ 2 * (2 * J₁(2π θ ‖ξ‖) / (2π θ ‖ξ‖))`. -/
theorem fourier_uniformDisk2D_ne_zero (I₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    𝓕 (uniformDisk2D I₀ θ) ξ =
      ((I₀ * Real.pi * θ ^ 2 *
        (2 * Real.besselJ 1 (2 * Real.pi * θ * ‖ξ‖) / (2 * Real.pi * θ * ‖ξ‖)) : ℝ) : ℂ) := by
  -- Step 1: degenerate `θ = 0` disk is null, so both sides vanish.
  rcases hθ.eq_or_lt with rfl | hθ_pos
  · have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 0) = 0 := by
      rw [EuclideanSpace.volume_closedBall_fin_two]
      simp
    have hzero : uniformDisk2D I₀ 0 =ᵐ[volume] 0 := by
      rw [uniformDisk2D_eq_indicator]
      exact indicator_ae_eq_zero.2 (measure_mono_null Set.inter_subset_left hvol)
    have hF : 𝓕 (uniformDisk2D I₀ 0) ξ = 0 := by
      rw [Real.fourier_eq']
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hzero] with ρ hρ
      simp only [hρ, Pi.zero_apply, smul_zero]
    simp [hF]
  -- Step 2: for `θ > 0`, reduce via the 2D radial Fourier transform (`fourier_radial`).
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let g : ℝ → ℂ := fun r ↦ if r ≤ θ then (I₀ : ℂ) else 0
    have hg_eq : uniformDisk2D I₀ θ = fun ρ : EuclideanSpace ℝ (Fin 2) ↦ g ‖ρ‖ := by
      ext ρ
      simp [g, uniformDisk2D_apply]
    have hg_int : Integrable (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ g ‖ρ‖) volume := by
      simpa only [← hg_eq] using integrable_uniformDisk2D I₀ θ
    rw [hg_eq, fourier_radial (n := 2) le_rfl hg_int hξ]
    have hexp0 : (((2 : ℕ) : ℝ) - 2) / 2 = 0 := by norm_num
    have hexp1 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
    rw [hexp0, hexp1, neg_zero, Real.rpow_zero, mul_one]
    -- Step 3: rewrite the `(0, ∞)` radial Bessel integral as an interval integral on `[0, θ]`.
    have hint_eq :
        ∫ r in Ioi (0 : ℝ),
          g r * (Real.besselJ 0 (2 * Real.pi * r * ‖ξ‖) : ℂ) * ((r ^ (1 : ℝ) : ℝ) : ℂ) =
        ((I₀ * ∫ r in (0 : ℝ)..θ, r * Real.besselJ 0 ((2 * Real.pi * ‖ξ‖) * r) : ℝ) : ℂ) := by
      have hcongr :
          ∫ r in Ioi (0 : ℝ),
            g r * (Real.besselJ 0 (2 * Real.pi * r * ‖ξ‖) : ℂ) * ((r ^ (1 : ℝ) : ℝ) : ℂ) =
          ∫ r in Ioi (0 : ℝ),
            (Ioc (0 : ℝ) θ).indicator
              (fun r : ℝ ↦
                ((I₀ * (r * Real.besselJ 0 ((2 * Real.pi * ‖ξ‖) * r)) : ℝ) : ℂ)) r := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
        rw [Set.indicator_apply]
        by_cases hr_le : r ≤ θ
        · have hmem : r ∈ Ioc (0 : ℝ) θ := ⟨hr, hr_le⟩
          simp only [hmem, ↓reduceIte, g, hr_le, Real.rpow_one]
          rw [show 2 * Real.pi * r * ‖ξ‖ = 2 * Real.pi * ‖ξ‖ * r by ring]
          push_cast
          ring
        · have hmem : r ∉ Ioc (0 : ℝ) θ := fun h ↦ hr_le h.2
          simp [hmem, g, hr_le]
      rw [hcongr, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right Set.Ioc_subset_Ioi_self,
        ← intervalIntegral.integral_of_le hθ, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_const_mul]
    -- Step 4: evaluate via `integral_mul_besselJ_zero` and normalize the Airy prefactor.
    have ha : 2 * Real.pi * ‖ξ‖ ≠ 0 := by positivity
    rw [hint_eq, integral_mul_besselJ_zero ha]
    have hmul_arg : (2 * Real.pi * ‖ξ‖) * θ = 2 * Real.pi * θ * ‖ξ‖ := by ring
    rw [hmul_arg, ← Complex.ofReal_mul]
    congr 1
    field_simp [Real.pi_ne_zero, hθ_pos.ne', hξ_pos.ne']

/-- Zero-frequency inverse Fourier transform of the uniform 2D disk indicator: for `θ ≥ 0`,
`𝓕⁻ (uniformDisk2D I₀ θ) 0 = I₀ * π * θ ^ 2`. -/
theorem fourierInv_uniformDisk2D_zero (I₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    𝓕⁻ (uniformDisk2D I₀ θ) 0 = ((I₀ * Real.pi * θ ^ 2 : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, neg_zero, fourier_uniformDisk2D_zero I₀ hθ]

/-- Nonzero-frequency inverse Fourier transform of the uniform 2D disk indicator: for `θ ≥ 0` and
`ξ ≠ 0`, `𝓕⁻ (uniformDisk2D I₀ θ) ξ = I₀ * π * θ ^ 2 * (2 * J₁(2π θ ‖ξ‖) / (2π θ ‖ξ‖))`. -/
theorem fourierInv_uniformDisk2D_ne_zero (I₀ : ℝ) {θ : ℝ} (hθ : 0 ≤ θ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ≠ 0) :
    𝓕⁻ (uniformDisk2D I₀ θ) ξ =
      ((I₀ * Real.pi * θ ^ 2 *
        (2 * Real.besselJ 1 (2 * Real.pi * θ * ‖ξ‖) / (2 * Real.pi * θ * ‖ξ‖)) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_uniformDisk2D_ne_zero I₀ hθ (neg_ne_zero.mpr hξ),
    norm_neg]

/-! ### Part 3: Scaled 2D Gaussians and Unit-Integral Approximate Identity -/

/-- Two-dimensional scaled Gaussian `ρ ↦ I₀ * exp (-‖ρ‖ ^ 2 / (2 * σ ^ 2))` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def scaledGaussian2D (I₀ σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  (I₀ : ℂ) * Complex.exp (-(‖ρ‖ ^ 2 / (2 * σ ^ 2) : ℝ))

/-- Unfolding lemma for `MeasureTheory.scaledGaussian2D`. -/
theorem scaledGaussian2D_def (I₀ σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    scaledGaussian2D I₀ σ ρ = (I₀ : ℂ) * Complex.exp (-(‖ρ‖ ^ 2 / (2 * σ ^ 2) : ℝ)) :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.scaledGaussian2D`. -/
@[simp]
theorem scaledGaussian2D_apply (I₀ σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    scaledGaussian2D I₀ σ ρ = (I₀ : ℂ) * Complex.exp (-(‖ρ‖ ^ 2 / (2 * σ ^ 2) : ℝ)) :=
  rfl

/-- Radial evenness of `MeasureTheory.scaledGaussian2D`. -/
theorem scaledGaussian2D_neg (I₀ σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    scaledGaussian2D I₀ σ (-ρ) = scaledGaussian2D I₀ σ ρ := by
  simp [scaledGaussian2D_apply]

/-- Pointwise norm bound `‖scaledGaussian2D I₀ σ ρ‖ ≤ |I₀|` for all `I₀, σ, ρ`. -/
theorem norm_scaledGaussian2D_le (I₀ σ : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    ‖scaledGaussian2D I₀ σ ρ‖ ≤ |I₀| := by
  rw [scaledGaussian2D_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have hexp : Real.exp (-(‖ρ‖ ^ 2 / (2 * σ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact mul_le_of_le_one_right (abs_nonneg I₀) hexp

private lemma gaussianParam_re_pos {σ : ℝ} (hσ : σ ≠ 0) :
    0 < (((1 / (2 * σ ^ 2) : ℝ) : ℂ)).re := by
  rw [Complex.ofReal_re]
  positivity

/-- For `σ ≠ 0`, `scaledGaussian2D I₀ σ` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_scaledGaussian2D (I₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    Integrable (scaledGaussian2D I₀ σ) := by
  have hgauss := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin 2)) (gaussianParam_re_pos hσ) 0 0
  refine (hgauss.const_mul (I₀ : ℂ)).congr (Eventually.of_forall fun ρ ↦ ?_)
  simp only [scaledGaussian2D_apply]
  congr 2
  push_cast
  ring

/-- For `σ ≠ 0`, `scaledGaussian2D I₀ σ` belongs to `L²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_scaledGaussian2D_two (I₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    MemLp (scaledGaussian2D I₀ σ) 2 :=
  memLp_two_of_integrable_of_bound (integrable_scaledGaussian2D I₀ hσ)
    (norm_scaledGaussian2D_le I₀ σ)

/-- Closed-form 2D Fourier transform of `scaledGaussian2D I₀ σ` for `σ ≠ 0`:
`𝓕 (scaledGaussian2D I₀ σ) ξ = I₀ * (2 * π * σ ^ 2) * exp (-2 * π ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2)`. -/
theorem fourier_scaledGaussian2D (I₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (scaledGaussian2D I₀ σ) ξ =
      ((I₀ * (2 * Real.pi * σ ^ 2) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  let b : ℂ := ((1 / (2 * σ ^ 2) : ℝ) : ℂ)
  -- Step 1: pull out amplitude `I₀` to match `fourier_gaussian_innerProductSpace`.
  have hscale : 𝓕 (scaledGaussian2D I₀ σ) ξ =
      (I₀ : ℂ) * 𝓕 (fun ρ : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (-b * ‖ρ‖ ^ 2)) ξ := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ρ ↦ ?_)
    simp only [scaledGaussian2D_apply, b]
    have hexp : -(‖ρ‖ ^ 2 / (2 * σ ^ 2) : ℝ) =
        -((1 / (2 * σ ^ 2) : ℝ) : ℂ) * (‖ρ‖ : ℂ) ^ 2 := by
      push_cast
      ring
    rw [hexp]
    ring
  -- Step 2: specialize dimension to `2` and simplify `(π / b) ^ (2 / 2)` and the exponent.
  have hf := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2))
    (gaussianParam_re_pos hσ) ξ
  rw [hscale, hf, finrank_euclideanSpace_fin]
  have hcpow : ((Real.pi : ℂ) / b) ^ (((2 : ℕ) : ℂ) / 2) =
      ((2 * Real.pi * σ ^ 2 : ℝ) : ℂ) := by
    have hone : (((2 : ℕ) : ℂ) / 2) = 1 := by norm_num
    rw [hone, Complex.cpow_one]
    simp only [b]
    push_cast
    field_simp [hσ]
  have hexp_arg : -(Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 / b =
      ((-2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [b]
    push_cast
    field_simp [hσ]
  rw [hcpow, hexp_arg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  ring

/-- Closed-form 2D inverse Fourier transform of `scaledGaussian2D I₀ σ` for `σ ≠ 0`. -/
theorem fourierInv_scaledGaussian2D (I₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕⁻ (scaledGaussian2D I₀ σ) ξ =
      ((I₀ * (2 * Real.pi * σ ^ 2) *
        Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_scaledGaussian2D I₀ hσ (-ξ), norm_neg]

/-- Total integral of `scaledGaussian2D I₀ σ` for `σ ≠ 0`:
`∫ ρ, scaledGaussian2D I₀ σ ρ = I₀ * (2 * π * σ ^ 2)`. -/
theorem integral_scaledGaussian2D (I₀ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    ∫ ρ, scaledGaussian2D I₀ σ ρ = ((I₀ * (2 * Real.pi * σ ^ 2) : ℝ) : ℂ) := by
  have h0 := fourier_scaledGaussian2D I₀ hσ 0
  rw [Real.fourier_eq'] at h0
  simpa using h0

/-- Unit-integral two-dimensional Gaussian approximate-identity kernel
`ρ ↦ (2 * π * ε ^ 2)⁻¹ * exp (-‖ρ‖ ^ 2 / (2 * ε ^ 2))`. -/
@[expose] def unitGaussian2D (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  scaledGaussian2D (1 / (2 * Real.pi * ε ^ 2)) ε ρ

/-- Unfolding lemma for `MeasureTheory.unitGaussian2D`. -/
theorem unitGaussian2D_def (ε : ℝ) :
    unitGaussian2D ε = scaledGaussian2D (1 / (2 * Real.pi * ε ^ 2)) ε :=
  rfl

/-- Pointwise evaluation of `MeasureTheory.unitGaussian2D`. -/
@[simp]
theorem unitGaussian2D_apply (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    unitGaussian2D ε ρ =
      ((1 / (2 * Real.pi * ε ^ 2) : ℝ) : ℂ) * Complex.exp (-(‖ρ‖ ^ 2 / (2 * ε ^ 2) : ℝ)) :=
  rfl

/-- Pointwise norm bound on `MeasureTheory.unitGaussian2D`. -/
theorem norm_unitGaussian2D_le (ε : ℝ) (ρ : EuclideanSpace ℝ (Fin 2)) :
    ‖unitGaussian2D ε ρ‖ ≤ |1 / (2 * Real.pi * ε ^ 2)| :=
  norm_scaledGaussian2D_le (1 / (2 * Real.pi * ε ^ 2)) ε ρ

private lemma unitGaussian2D_zero_eq : unitGaussian2D 0 = 0 := by
  ext ρ
  simp [unitGaussian2D_apply]

/-- For every `ε : ℝ`, `unitGaussian2D ε` is Lebesgue integrable on `EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_unitGaussian2D (ε : ℝ) : Integrable (unitGaussian2D ε) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [unitGaussian2D_zero_eq]
    exact integrable_zero _ _ _
  · exact integrable_scaledGaussian2D _ hε

/-- For every `ε : ℝ`, `unitGaussian2D ε` belongs to `L²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem memLp_unitGaussian2D_two (ε : ℝ) : MemLp (unitGaussian2D ε) 2 :=
  memLp_two_of_integrable_of_bound (integrable_unitGaussian2D ε) (norm_unitGaussian2D_le ε)

/-- Fourier transform of the unit-integral 2D Gaussian kernel `unitGaussian2D ε` for `ε ≠ 0`:
`𝓕 (unitGaussian2D ε) ξ = Complex.exp (-2 * Real.pi ^ 2 * ε ^ 2 * ‖ξ‖ ^ 2)`. -/
theorem fourier_unitGaussian2D {ε : ℝ} (hε : ε ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (unitGaussian2D ε) ξ = Complex.exp (-2 * Real.pi ^ 2 * ε ^ 2 * ‖ξ‖ ^ 2) := by
  rw [unitGaussian2D_def, fourier_scaledGaussian2D (1 / (2 * Real.pi * ε ^ 2)) hε ξ]
  have hpref : (1 / (2 * Real.pi * ε ^ 2)) * (2 * Real.pi * ε ^ 2) = 1 := by
    field_simp [Real.pi_ne_zero, hε]
  rw [hpref, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- Total integral of the unit-integral 2D Gaussian kernel `unitGaussian2D ε` for `ε ≠ 0`:
`∫ ρ, unitGaussian2D ε ρ = 1`. -/
theorem integral_unitGaussian2D {ε : ℝ} (hε : ε ≠ 0) :
    ∫ ρ, unitGaussian2D ε ρ = 1 := by
  have h0 := fourier_unitGaussian2D hε 0
  rw [Real.fourier_eq'] at h0
  simpa using h0

private lemma norm_fourier_unitGaussian2D_le (ε : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖𝓕 (unitGaussian2D ε) ξ‖ ≤ 1 := by
  rcases eq_or_ne ε 0 with rfl | hε
  · rw [unitGaussian2D_zero_eq, Real.fourier_eq']
    simp
  · rw [fourier_unitGaussian2D hε ξ,
      show -2 * (Real.pi : ℂ) ^ 2 * (ε : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2 =
        ((-2 * Real.pi ^ 2 * ε ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * ε * ‖ξ‖)])

/-- The Fourier transform `𝓕 (unitGaussian2D ε)` belongs to `L^∞` for every `ε : ℝ`. -/
theorem memLp_fourier_unitGaussian2D_top (ε : ℝ) :
    MemLp (𝓕 (unitGaussian2D ε)) ∞ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  memLp_top_of_bound (integrable_unitGaussian2D ε).continuous_fourier.aestronglyMeasurable
    1 (Eventually.of_forall (norm_fourier_unitGaussian2D_le ε))

/-- The `L^∞` Fourier symbol `𝓕 (unitGaussian2D ε)` of the unit-integral 2D Gaussian kernel. -/
@[expose] def unitGaussian2DSymbol (ε : ℝ) :
    Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (memLp_fourier_unitGaussian2D_top ε).toLp (𝓕 (unitGaussian2D ε))

/-- Unfolding lemma for `MeasureTheory.unitGaussian2DSymbol`. -/
theorem unitGaussian2DSymbol_def (ε : ℝ) :
    unitGaussian2DSymbol ε = (memLp_fourier_unitGaussian2D_top ε).toLp (𝓕 (unitGaussian2D ε)) :=
  rfl

/-- The `L^∞` norm of `unitGaussian2DSymbol ε` is at most `1` for every `ε : ℝ`. -/
theorem norm_unitGaussian2DSymbol_le (ε : ℝ) : ‖unitGaussian2DSymbol ε‖ ≤ 1 := by
  rw [unitGaussian2DSymbol_def, Lp.norm_toLp, eLpNorm_exponent_top]
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (norm_fourier_unitGaussian2D_le ε)))
  · exact (memLp_fourier_unitGaussian2D_top ε).aestronglyMeasurable

/-- The `L²` Fourier multiplier (convolution operator `u ↦ unitGaussian2D ε ⋆ u`) induced by
`unitGaussian2D ε`. -/
@[expose] def unitGaussian2DMultiplier (ε : ℝ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  Lp.fourierMultiplierCLM ℂ (unitGaussian2DSymbol ε)

/-- Unfolding lemma for `MeasureTheory.unitGaussian2DMultiplier`. -/
theorem unitGaussian2DMultiplier_def (ε : ℝ) :
    unitGaussian2DMultiplier ε = Lp.fourierMultiplierCLM ℂ (unitGaussian2DSymbol ε) :=
  rfl

/-- Fourier-side action of `MeasureTheory.unitGaussian2DMultiplier`:
`𝓕 (unitGaussian2DMultiplier ε u) = unitGaussian2DSymbol ε • 𝓕 u`. -/
@[simp]
theorem fourier_unitGaussian2DMultiplier (ε : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    𝓕 (unitGaussian2DMultiplier ε u) =
      (unitGaussian2DSymbol ε • 𝓕 u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :=
  Lp.fourier_fourierMultiplierCLM (unitGaussian2DSymbol ε) u

/-- Operator norm bound `‖unitGaussian2DMultiplier ε‖ ≤ 1` for every `ε : ℝ`. -/
theorem norm_unitGaussian2DMultiplier_le (ε : ℝ) : ‖unitGaussian2DMultiplier ε‖ ≤ 1 :=
  (Lp.norm_fourierMultiplierCLM_le (unitGaussian2DSymbol ε)).trans
    (norm_unitGaussian2DSymbol_le ε)

/-- `L²` contraction bound `‖unitGaussian2DMultiplier ε u‖ ≤ ‖u‖` for every `ε : ℝ` and `u ∈ L²`. -/
theorem norm_unitGaussian2DMultiplier_apply_le (ε : ℝ)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    ‖unitGaussian2DMultiplier ε u‖ ≤ ‖u‖ :=
  ((unitGaussian2DMultiplier ε).le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (norm_unitGaussian2DMultiplier_le ε))

/-- Almost-everywhere convolution representation of `MeasureTheory.unitGaussian2DMultiplier` on
all of `L²`: for `ε ≠ 0` and `u : Lp ℂ 2 volume`,
`unitGaussian2DMultiplier ε u x = ∫ y, unitGaussian2D ε (x - y) * u y` almost everywhere. -/
theorem coeFn_unitGaussian2DMultiplier {ε : ℝ} (hε : ε ≠ 0)
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    unitGaussian2DMultiplier ε u =ᵐ[volume]
      fun x ↦ ∫ y, unitGaussian2D ε (x - y) * u y := by
  let b : ℂ := ((2 * Real.pi ^ 2 * ε ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  let σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ) := SchwartzMap.gaussian hb
  -- Step 1: identify `unitGaussian2DSymbol ε` in `L^∞` with the Schwartz Gaussian `σ.toLp ∞`.
  have hsym_ae : (unitGaussian2DSymbol ε : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      𝓕 (unitGaussian2D ε) :=
    (memLp_fourier_unitGaussian2D_top ε).coeFn_toLp
  have hsym : unitGaussian2DSymbol ε = σ.toLp ∞ := by
    apply Lp.ext
    filter_upwards [hsym_ae, σ.coeFn_toLp ∞] with ξ h₁ h₂
    rw [h₁, h₂, fourier_unitGaussian2D hε ξ, SchwartzMap.gaussian_apply hb ξ]
    congr 1
    simp only [b]
    push_cast
    ring
  -- Step 2: compute `𝓕⁻ σ = unitGaussian2D ε` pointwise.
  have hker : ∀ z : EuclideanSpace ℝ (Fin 2),
      𝓕⁻ (σ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) z = unitGaussian2D ε z := by
    intro z
    rw [SchwartzMap.fourierInv_gaussian hb z, finrank_euclideanSpace_fin]
    have hcpow : ((Real.pi : ℂ) / b) ^ (((2 : ℕ) : ℂ) / 2) =
        ((1 / (2 * Real.pi * ε ^ 2) : ℝ) : ℂ) := by
      have hone : (((2 : ℕ) : ℂ) / 2) = 1 := by norm_num
      rw [hone, Complex.cpow_one]
      simp only [b]
      push_cast
      field_simp [Real.pi_ne_zero, hε]
    have hexp : -(Real.pi : ℂ) ^ 2 * (‖z‖ : ℂ) ^ 2 / b = -(‖z‖ ^ 2 / (2 * ε ^ 2) : ℝ) := by
      simp only [b]
      push_cast
      field_simp [Real.pi_ne_zero, hε]
    rw [hcpow, hexp, ← unitGaussian2D_apply]
  -- Step 3: apply `SchwartzMap.coeFn_fourierMultiplierCLM_toLp` for all `u ∈ L²`.
  have hconv := SchwartzMap.coeFn_fourierMultiplierCLM_toLp (F := ℂ) σ u
  rw [unitGaussian2DMultiplier_def, hsym]
  filter_upwards [hconv] with x hx
  simpa only [smul_eq_mul, hker] using hx

/-- Compatibility of `MeasureTheory.unitGaussian2DMultiplier` with `L¹` convolution on `L¹ ∩ L²`:
if `f` is integrable and square-integrable, then `unitGaussian2D ε ⋆ f` lies in `L¹ ∩ L²` and its
`L²` class equals `unitGaussian2DMultiplier ε (hf₂.toLp f)`. -/
theorem toLp_unitGaussian2D_convolution_eq (ε : ℝ)
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf₁ : Integrable f) (hf₂ : MemLp f 2) :
    ∃ hconv : MemLp (unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 2,
      hconv.toLp (unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f) =
        unitGaussian2DMultiplier ε (hf₂.toLp f) := by
  -- Step 1: establish `L¹ ∩ L²` membership of the convolution via Young/L^∞ kernel bound.
  have hconv_int : Integrable (unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f) :=
    ((integrable_unitGaussian2D ε).convolution_integrand
      (ContinuousLinearMap.mul ℂ ℂ) hf₁).integral_prod_left
  have hconv_mem₂ : MemLp (unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f) 2 := by
    refine memLp_two_of_integrable_of_bound hconv_int
      (C := |1 / (2 * Real.pi * ε ^ 2)| * ∫ y, ‖f y‖) fun x ↦ ?_
    calc ‖(unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f) x‖
        ≤ ∫ y, ‖unitGaussian2D ε y * f (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, |1 / (2 * Real.pi * ε ^ 2)| * ‖f (x - y)‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hf₁.comp_sub_left x).norm.const_mul _) ?_
          filter_upwards with y
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (norm_unitGaussian2D_le ε y) (norm_nonneg _)
      _ = |1 / (2 * Real.pi * ε ^ 2)| * ∫ y, ‖f y‖ := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun y ↦ ‖f y‖) volume x]
  -- Step 2: match the two `L²` classes via Plancherel injectivity and `fourier_mul_convolution_eq`.
  refine ⟨hconv_mem₂, (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin 2)) ℂ).injective ?_⟩
  change 𝓕 (hconv_mem₂.toLp (unitGaussian2D ε ⋆[ContinuousLinearMap.mul ℂ ℂ] f)) =
    𝓕 (unitGaussian2DMultiplier ε (hf₂.toLp f))
  rw [fourier_unitGaussian2DMultiplier]
  have hsym_ae : (unitGaussian2DSymbol ε : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume]
      𝓕 (unitGaussian2D ε) :=
    (memLp_fourier_unitGaussian2D_top ε).coeFn_toLp
  apply Lp.ext
  filter_upwards [hconv_int.coeFn_fourier_toLp hconv_mem₂,
    Lp.coeFn_lpSMul (r := 2) (unitGaussian2DSymbol ε) (𝓕 (hf₂.toLp f)),
    hsym_ae, hf₁.coeFn_fourier_toLp hf₂] with ξ h₁ h₂ h₃ h₄
  rw [h₁, h₂, Pi.smul_apply', h₃, h₄, smul_eq_mul,
    Real.fourier_mul_convolution_eq (integrable_unitGaussian2D ε) hf₁ ξ]

/-- **`L²` Gaussian approximate identity**: for every `u ∈ L²(ℝ²; ℂ)`,
`‖unitGaussian2DMultiplier ε u - u‖ → 0` as `ε → 0⁺`. -/
theorem tendsto_unitGaussian2D_conv_L2
    (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    Tendsto (fun ε : ℝ ↦ ‖unitGaussian2DMultiplier ε u - u‖) (𝓝[>] 0) (𝓝 0) := by
  let m₀ : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
    (memLp_top_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have hm₀_ae : m₀ =ᵐ[volume] fun _ ↦ (1 : ℂ) := (memLp_top_const (1 : ℂ)).coeFn_toLp
  have hm₀_id : Lp.fourierMultiplierCLM ℂ m₀ u = u := by
    rw [Lp.fourierMultiplierCLM_of_ae_eq_const (c := 1) hm₀_ae, one_smul,
      ContinuousLinearMap.id_apply]
  -- Step 1: sequentialize along `𝓝[>] 0` and apply dominated multiplier convergence on `L²`.
  have hlim :
      Tendsto (fun ε : ℝ ↦ unitGaussian2DMultiplier ε u) (𝓝[>] 0)
        (𝓝 (Lp.fourierMultiplierCLM ℂ m₀ u)) := by
    refine (tendsto_iff_seq_tendsto (k := 𝓝[>] (0 : ℝ))).2 fun τ hτ ↦ ?_
    have hτ_zero : Tendsto τ atTop (𝓝 0) := (tendsto_nhdsWithin_iff.1 hτ).1
    have hτ_pos : ∀ᶠ n in atTop, 0 < τ n := (tendsto_nhdsWithin_iff.1 hτ).2
    refine Lp.tendsto_fourierMultiplierCLM_apply (l := atTop) (m₀ := m₀) (C := 1)
      (Eventually.of_forall fun n ↦ norm_unitGaussian2DSymbol_le (τ n)) ?_ u
    -- Step 2: verify a.e. pointwise convergence `𝓕 (unitGaussian2D (τ n)) ξ → 1` as `n → ∞`.
    filter_upwards [ae_all_iff.2 fun n ↦ (memLp_fourier_unitGaussian2D_top (τ n)).coeFn_toLp,
      hm₀_ae] with ξ h₁ h₂
    rw [h₂]
    have hev :
        (fun n ↦ (unitGaussian2DSymbol (τ n) : EuclideanSpace ℝ (Fin 2) → ℂ) ξ) =ᶠ[atTop]
          fun n ↦ Complex.exp (-2 * Real.pi ^ 2 * (τ n) ^ 2 * ‖ξ‖ ^ 2) := by
      filter_upwards [hτ_pos] with n hn
      rw [unitGaussian2DSymbol_def, h₁ n, fourier_unitGaussian2D hn.ne' ξ]
    refine Tendsto.congr' hev.symm ?_
    have harg : Tendsto (fun n ↦ (-2 * Real.pi ^ 2 * (τ n) ^ 2 * ‖ξ‖ ^ 2 : ℂ)) atTop (𝓝 0) := by
      have hτc : Tendsto (fun n ↦ (τ n : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hτ_zero
      simpa using (((tendsto_const_nhds (x := (2 * (Real.pi : ℂ) ^ 2 : ℂ))).mul
        (hτc.pow 2)).mul_const ((‖ξ‖ : ℂ) ^ 2)).neg
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp harg
  rw [hm₀_id] at hlim
  simpa using (tendsto_sub_nhds_zero_iff.2 hlim).norm

end MeasureTheory

end
