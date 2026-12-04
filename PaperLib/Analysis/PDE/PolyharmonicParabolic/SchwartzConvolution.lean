/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Schwartz Convolution Calculus and Polyharmonic Integration by Parts

This file develops the convolution calculus against Schwartz test functions `ψ : 𝓢(E, ℝ)` on a
finite-dimensional real inner product space `E`, targeting bounded measurable, globally Lipschitz,
and bounded smooth (`C^k_b` / `BUC^k`) data `g : E → ℝ`. All results in this module are proved
under standard Lean axioms.

## Main definitions

* `PaperLib.PolyharmonicParabolic.schwartzConv`: convolution of a real Schwartz kernel `ψ` with a
  function `g : E → ℝ`, defined by `(ψ ⋆ g)(x) = ∫ y, ψ (x - y) * g y`.

## Main results

* `PaperLib.PolyharmonicParabolic.abs_schwartzConv_le`,
  `PaperLib.PolyharmonicParabolic.uniformContinuous_schwartzConv`,
  `PaperLib.PolyharmonicParabolic.abs_schwartzConv_sub_le_of_lipschitz`: sup-norm, uniform
  continuity, and Lipschitz approximation bounds for Schwartz convolutions.
* `PaperLib.PolyharmonicParabolic.tendsto_rescaled_schwartzConv_of_uniformContinuous`: uniform
  identity approximation for rescaled Schwartz kernels acting on bounded uniformly continuous data.
* `PaperLib.PolyharmonicParabolic.exists_integrable_sup_ball_iteratedFDeriv_schwartz`,
  `PaperLib.PolyharmonicParabolic.contDiff_schwartzConv`,
  `PaperLib.PolyharmonicParabolic.iteratedFDeriv_schwartzConv`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_schwartzConv_le`,
  `PaperLib.PolyharmonicParabolic.norm_iteratedFDeriv_schwartzConv_le_of_lipschitz`: uniform
  local ball domination, infinite differentiability, derivative formulas, derivative bounds, and
  cancellation gradient bounds for Lipschitz data.
* `PaperLib.PolyharmonicParabolic.laplacian_schwartzConv`,
  `PaperLib.PolyharmonicParabolic.iteratedLaplacian_schwartzConv`: action of the Laplacian and
  iterated Laplacian `Δ^m` on Schwartz convolutions.
* `PaperLib.PolyharmonicParabolic.iteratedFDeriv_schwartzConv_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.uniformContinuous_iteratedFDeriv_schwartzConv_of_contDiff`,
  `PaperLib.PolyharmonicParabolic.integral_lineDeriv_schwartz_mul_eq_neg`,
  `PaperLib.PolyharmonicParabolic.integral_laplacian_schwartz_mul_eq`,
  `PaperLib.PolyharmonicParabolic.integral_iteratedLaplacian_schwartz_mul_eq`: derivative
  pass-through and iterated Laplacian integration by parts for bounded smooth functions.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators. I: Distribution Theory
  and Fourier Analysis*][hormander2003], Classics in Mathematics, Springer, Berlin, 2003,
  Chapters 4 and 7.
-/

public section

noncomputable section

namespace PaperLib.PolyharmonicParabolic

open Filter MeasureTheory Metric
open scoped ContDiff Convolution Laplacian LineDeriv SchwartzMap Topology

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Convolution of a real Schwartz kernel `ψ` with `g : E → ℝ`, defined by
`schwartzConv ψ g x = ∫ y : E, ψ (x - y) * g y`. -/
def schwartzConv (ψ : 𝓢(E, ℝ)) (g : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, ψ (x - y) * g y

/-- Evaluation formula for `PaperLib.PolyharmonicParabolic.schwartzConv`. -/
theorem schwartzConv_apply (ψ : 𝓢(E, ℝ)) (g : E → ℝ) (x : E) :
    schwartzConv ψ g x = ∫ y : E, ψ (x - y) * g y := by
  rfl

/-- The convolution integrand `y ↦ ψ (x - y) * g y` is integrable when `g` is bounded and
`AEStronglyMeasurable`. -/
theorem integrable_schwartzConv_integrand {ψ : 𝓢(E, ℝ)} {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (x : E) :
    Integrable (fun y : E ↦ ψ (x - y) * g y) volume := by
  have hψ : Integrable (fun y : E ↦ ψ (x - y)) volume :=
    (ψ.integrable (μ := volume)).comp_sub_left x
  refine (hψ.norm.mul_const M).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
  · exact ((ψ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hg
  · simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)

/-- The swapped convolution integrand `y ↦ ψ y * g (x - y)` is integrable when `g` is bounded and
`AEStronglyMeasurable`. -/
theorem integrable_schwartzConv_integrand_sub {ψ : 𝓢(E, ℝ)} {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (x : E) :
    Integrable (fun y : E ↦ ψ y * g (x - y)) volume := by
  have hqmp :=
    MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
  have hg' : AEStronglyMeasurable (fun y : E ↦ g (x - y)) volume :=
    hg.comp_quasiMeasurePreserving hqmp
  refine ((ψ.integrable (μ := volume)).norm.mul_const M).mono'
    (ψ.continuous.aestronglyMeasurable.mul hg') (Filter.Eventually.of_forall fun y ↦ ?_)
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hM (x - y)) (abs_nonneg _)

/-- Change of variables `y ↦ x - y` in `schwartzConv`. -/
theorem schwartzConv_eq_integral_sub (ψ : 𝓢(E, ℝ)) (g : E → ℝ) (x : E) :
    schwartzConv ψ g x = ∫ y : E, ψ y * g (x - y) := by
  rw [schwartzConv_apply, ← MeasureTheory.integral_sub_left_eq_self
    (fun y : E ↦ ψ y * g (x - y)) volume x]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

/-- Identification of `schwartzConv ψ g` with Mathlib's `MeasureTheory.convolution`. -/
theorem schwartzConv_eq_convolution (ψ : 𝓢(E, ℝ)) (g : E → ℝ) :
    schwartzConv ψ g = (⇑ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  ext x
  rw [schwartzConv_eq_integral_sub, MeasureTheory.convolution_def]
  simp

/-- Pointwise sup-norm bound for `schwartzConv ψ g` when `|g y| ≤ M` everywhere. -/
theorem abs_schwartzConv_le (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M) (x : E) :
    |schwartzConv ψ g x| ≤ (∫ y : E, |ψ y|) * M := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  by_cases hi : Integrable (fun y : E ↦ ψ (x - y) * g y) volume
  · rw [schwartzConv_apply, ← MeasureTheory.integral_sub_left_eq_self (fun y : E ↦ |ψ y|) volume x,
      ← MeasureTheory.integral_mul_const]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.integral_mono hi.norm
        (((ψ.integrable (μ := volume)).norm.comp_sub_left x).mul_const M) fun y ↦ ?_)
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
  · rw [schwartzConv_apply, MeasureTheory.integral_undef hi, abs_zero]
    exact mul_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) hM0

/-- Convolving any Schwartz kernel with `0` gives `0`. -/
@[simp]
theorem schwartzConv_zero_right (ψ : 𝓢(E, ℝ)) (x : E) :
    schwartzConv ψ 0 x = 0 := by
  simp [schwartzConv_apply]

/-- Convolving the zero Schwartz kernel with any function gives `0`. -/
@[simp]
theorem schwartzConv_zero_left (g : E → ℝ) (x : E) :
    schwartzConv (0 : 𝓢(E, ℝ)) g x = 0 := by
  simp [schwartzConv_apply]

/-- Additivity of `schwartzConv` in the second argument under integrand integrability. -/
theorem schwartzConv_add {ψ : 𝓢(E, ℝ)} {g₁ g₂ : E → ℝ} {x : E}
    (h₁ : Integrable (fun y : E ↦ ψ (x - y) * g₁ y) volume)
    (h₂ : Integrable (fun y : E ↦ ψ (x - y) * g₂ y) volume) :
    schwartzConv ψ (g₁ + g₂) x = schwartzConv ψ g₁ x + schwartzConv ψ g₂ x := by
  simp only [schwartzConv_apply, Pi.add_apply, mul_add]
  exact MeasureTheory.integral_add h₁ h₂

/-- Additivity of `schwartzConv` in the second argument for bounded measurable functions. -/
theorem schwartzConv_add_of_bdd {ψ : 𝓢(E, ℝ)} {g₁ g₂ : E → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ y, |g₂ y| ≤ M₂) (x : E) :
    schwartzConv ψ (g₁ + g₂) x = schwartzConv ψ g₁ x + schwartzConv ψ g₂ x :=
  schwartzConv_add (integrable_schwartzConv_integrand hg₁ hM₁ x)
    (integrable_schwartzConv_integrand hg₂ hM₂ x)

/-- Subtractivity of `schwartzConv` in the second argument under integrand integrability. -/
theorem schwartzConv_sub {ψ : 𝓢(E, ℝ)} {g₁ g₂ : E → ℝ} {x : E}
    (h₁ : Integrable (fun y : E ↦ ψ (x - y) * g₁ y) volume)
    (h₂ : Integrable (fun y : E ↦ ψ (x - y) * g₂ y) volume) :
    schwartzConv ψ (g₁ - g₂) x = schwartzConv ψ g₁ x - schwartzConv ψ g₂ x := by
  simp only [schwartzConv_apply, Pi.sub_apply, mul_sub]
  exact MeasureTheory.integral_sub h₁ h₂

/-- Subtractivity of `schwartzConv` in the second argument for bounded measurable functions. -/
theorem schwartzConv_sub_of_bdd {ψ : 𝓢(E, ℝ)} {g₁ g₂ : E → ℝ} {M₁ M₂ : ℝ}
    (hg₁ : AEStronglyMeasurable g₁ volume) (hM₁ : ∀ y, |g₁ y| ≤ M₁)
    (hg₂ : AEStronglyMeasurable g₂ volume) (hM₂ : ∀ y, |g₂ y| ≤ M₂) (x : E) :
    schwartzConv ψ (g₁ - g₂) x = schwartzConv ψ g₁ x - schwartzConv ψ g₂ x :=
  schwartzConv_sub (integrable_schwartzConv_integrand hg₁ hM₁ x)
    (integrable_schwartzConv_integrand hg₂ hM₂ x)

/-- Negation in the second argument of `schwartzConv`. -/
theorem schwartzConv_neg (ψ : 𝓢(E, ℝ)) (g : E → ℝ) (x : E) :
    schwartzConv ψ (-g) x = -schwartzConv ψ g x := by
  simp only [schwartzConv_apply, Pi.neg_apply, mul_neg]
  exact MeasureTheory.integral_neg _

/-- Scalar homogeneity of `schwartzConv` in the second argument. -/
theorem schwartzConv_smul (ψ : 𝓢(E, ℝ)) (c : ℝ) (g : E → ℝ) (x : E) :
    schwartzConv ψ (c • g) x = c * schwartzConv ψ g x := by
  simp only [schwartzConv_apply, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact MeasureTheory.integral_const_mul c _

/-- Convolution of `ψ : 𝓢(E, ℝ)` with a constant function `c` equals `c * ∫ y, ψ y`. -/
theorem schwartzConv_const (ψ : 𝓢(E, ℝ)) (c : ℝ) (x : E) :
    schwartzConv ψ (fun _ : E ↦ c) x = c * ∫ y : E, ψ y := by
  rw [schwartzConv_eq_integral_sub]
  simp_rw [mul_comm (ψ _) c]
  exact MeasureTheory.integral_const_mul c (ψ : E → ℝ)

/-- Increment bound for `schwartzConv ψ g` in terms of the `L¹` translation modulus of `ψ`. -/
theorem abs_schwartzConv_sub_le_integral {ψ : 𝓢(E, ℝ)} {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (x₁ x₂ : E) :
    |schwartzConv ψ g x₁ - schwartzConv ψ g x₂| ≤
      M * ∫ y : E, |ψ (y + (x₁ - x₂)) - ψ y| := by
  have hi₁ : Integrable (fun y : E ↦ ψ (y + (x₁ - x₂)) * g (x₂ - y)) volume := by
    have heq : (fun y : E ↦ ψ (y + (x₁ - x₂)) * g (x₂ - y)) =
        fun y : E ↦ ψ ((x₁ - x₂) + y) * g (x₂ - y) := by
      ext y; rw [add_comm]
    rw [heq]
    have hqmp :=
      MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x₂
    refine (((ψ.integrable (μ := volume)).comp_add_left (x₁ - x₂)).norm.mul_const M).mono'
      (((ψ.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable).mul
        (hg.comp_quasiMeasurePreserving hqmp)) (Filter.Eventually.of_forall fun y ↦ ?_)
    simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hM (x₂ - y)) (abs_nonneg _)
  have hi₂ : Integrable (fun y : E ↦ ψ y * g (x₂ - y)) volume :=
    integrable_schwartzConv_integrand_sub hg hM x₂
  have hshift : schwartzConv ψ g x₁ = ∫ y : E, ψ (y + (x₁ - x₂)) * g (x₂ - y) := by
    rw [schwartzConv_apply, ← MeasureTheory.integral_sub_left_eq_self
      (fun z : E ↦ ψ (z + (x₁ - x₂)) * g (x₂ - z)) volume x₂]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have h1 : x₁ - y = (x₂ - y) + (x₁ - x₂) := by abel
    rw [sub_sub_cancel, h1]
  rw [hshift, schwartzConv_eq_integral_sub, ← MeasureTheory.integral_sub hi₁ hi₂]
  have hbound : Integrable (fun y : E ↦ M * |ψ (y + (x₁ - x₂)) - ψ y|) volume :=
    (((ψ.integrable (μ := volume)).comp_add_right (x₁ - x₂)).sub
      (ψ.integrable (μ := volume))).norm.const_mul M
  rw [← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono (hi₁.sub hi₂).norm hbound fun y ↦ ?_)
  dsimp only [Pi.sub_apply]
  have hsub : ψ (y + (x₁ - x₂)) * g (x₂ - y) - ψ y * g (x₂ - y) =
      (ψ (y + (x₁ - x₂)) - ψ y) * g (x₂ - y) := by
    ring
  rw [Real.norm_eq_abs, hsub, abs_mul, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM (x₂ - y)) (abs_nonneg _)

/-- Quantitative approximation error for convolution with a unit-integral Schwartz kernel against
a globally Lipschitz function `g`. -/
theorem abs_schwartzConv_sub_le_of_lipschitz {ψ : 𝓢(E, ℝ)} (hψ : ∫ y : E, ψ y = 1)
    {g : E → ℝ} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ a b : E, |g a - g b| ≤ L * ‖a - b‖) (x : E) :
    |schwartzConv ψ g x - g x| ≤ L * ∫ y : E, ‖y‖ * |ψ y| := by
  have hLip : LipschitzWith ⟨L, hL⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact hg a b
  have hg_cont : Continuous g := hLip.continuous
  have hi_yψ : Integrable (fun y : E ↦ ‖y‖ * |ψ y|) volume := by
    simpa [Real.norm_eq_abs] using ψ.integrable_pow_mul (μ := volume) 1
  have hi_main : Integrable (fun y : E ↦ ψ y * g (x - y)) volume := by
    refine (((ψ.integrable (μ := volume)).norm.const_mul |g x|).add
      (hi_yψ.const_mul L)).mono'
      (ψ.continuous.aestronglyMeasurable.mul
        (hg_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have htri : |g (x - y)| ≤ |g x| + L * ‖y‖ := by
      have h1 : |g (x - y) - g x| ≤ L * ‖y‖ := by
        simpa [sub_sub_cancel_left, norm_neg] using hg (x - y) x
      linarith [abs_sub_abs_le_abs_sub (g (x - y)) (g x)]
    calc ‖ψ y * g (x - y)‖ = |ψ y| * |g (x - y)| := by rw [Real.norm_eq_abs, abs_mul]
      _ ≤ |ψ y| * (|g x| + L * ‖y‖) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |g x| * ‖ψ y‖ + L * (‖y‖ * |ψ y|) := by
        rw [Real.norm_eq_abs]
        ring
  have hi_const : Integrable (fun y : E ↦ ψ y * g x) volume :=
    (ψ.integrable (μ := volume)).mul_const (g x)
  have hconst : g x = ∫ y : E, ψ y * g x := by
    rw [MeasureTheory.integral_mul_const, hψ, one_mul]
  rw [schwartzConv_eq_integral_sub, hconst, ← MeasureTheory.integral_sub hi_main hi_const]
  have heq : (fun y : E ↦ ψ y * g (x - y) - ψ y * g x) =
      fun y : E ↦ ψ y * (g (x - y) - g x) :=
    funext fun y ↦ by ring
  have hi_diff : Integrable (fun y : E ↦ ψ y * (g (x - y) - g x)) volume :=
    (hi_main.sub hi_const).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; ring)
  rw [heq, ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono hi_diff.norm (hi_yψ.const_mul L) fun y ↦ ?_)
  have hdiff : |g (x - y) - g x| ≤ L * ‖y‖ := by
    simpa [sub_sub_cancel_left, norm_neg] using hg (x - y) x
  calc ‖ψ y * (g (x - y) - g x)‖ = |ψ y| * |g (x - y) - g x| := by
        rw [Real.norm_eq_abs, abs_mul]
    _ ≤ |ψ y| * (L * ‖y‖) := mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
    _ = L * (‖y‖ * |ψ y|) := by ring

/-- Rescaled Schwartz identity approximation: if `Φ : 𝓢(E, ℝ)` has `∫ y, Φ y = 1` and `g` is
bounded and uniformly continuous, then the rescaled convolutions
`∫ y, r ^ (-dim E) * Φ (r⁻¹ • y) * g (x - y)` converge uniformly in `x` to `g x` as `r → 0⁺`. -/
theorem tendsto_rescaled_schwartzConv_of_uniformContinuous {Φ : 𝓢(E, ℝ)}
    (hΦ : ∫ y : E, Φ y = 1) {g : E → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (hg : UniformContinuous g) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) δ, ∀ x : E,
      |(∫ y : E, (r ^ (-(Module.finrank ℝ E : ℝ)) * Φ (r⁻¹ • y)) * g (x - y)) - g x| <
        ε := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  set I₁ : ℝ := ∫ z : E, |Φ z|
  set ε₁ : ℝ := ε / (2 * (I₁ + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.1 hg ε₁ hε₁_pos
  -- Dominated convergence for the tail `∫_{‖z‖ > n} |Φ z| → 0`.
  let tail : ℕ → E → ℝ := fun n z ↦ if ‖z‖ ≤ (n : ℝ) then 0 else |Φ z|
  have htail_meas : ∀ n : ℕ, AEStronglyMeasurable (tail n) volume := fun n ↦
    (Measurable.ite (measurableSet_le continuous_norm.measurable measurable_const)
      measurable_const Φ.continuous.abs.measurable).aestronglyMeasurable
  have htail_bound : ∀ n : ℕ, ∀ᵐ z ∂volume, ‖tail n z‖ ≤ |Φ z| := fun n ↦
    Filter.Eventually.of_forall fun z ↦ by
      dsimp only [tail]
      split_ifs
      · simp [abs_nonneg]
      · simp [Real.norm_eq_abs]
  have htail_lim : ∀ᵐ z ∂volume, Tendsto (fun n : ℕ ↦ tail n z) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun z ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      exact tendsto_const_nhds.congr' (Filter.eventually_atTop.2 ⟨N, fun n hn ↦ by
        have hzn : ‖z‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
        simp [tail, hzn]⟩)
  have hΦ_abs_int : Integrable (fun z : E ↦ |Φ z|) volume :=
    (Φ.integrable (μ := volume)).abs
  have htail_tendsto : Tendsto (fun n : ℕ ↦ ∫ z : E, tail n z) atTop (𝓝 0) := by
    simpa using MeasureTheory.tendsto_integral_of_dominated_convergence (fun z : E ↦ |Φ z|)
      htail_meas hΦ_abs_int htail_bound htail_lim
  obtain ⟨N, hN_int⟩ :=
    (tendsto_order.1 htail_tendsto).2 (ε / (4 * (M + 1))) (by positivity) |>.exists
  set R : ℝ := max (N : ℝ) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨η / R, by positivity, fun r hr x ↦ ?_⟩
  have hr0 : 0 < r := hr.1
  have hr_lt : r < η / R := hr.2
  have hrR : r * R < η := (lt_div_iff₀ hR_pos).1 hr_lt
  have hrescale :
      (∫ y : E, (r ^ (-(Module.finrank ℝ E : ℝ)) * Φ (r⁻¹ • y)) * g (x - y)) =
        ∫ z : E, Φ z * g (x - r • z) := by
    let H : E → ℝ := fun z ↦ Φ z * g (x - r • z)
    have hH : (fun y : E ↦ H (r⁻¹ • y)) = fun y : E ↦ Φ (r⁻¹ • y) * g (x - y) := by
      ext y
      simp [H, smul_inv_smul₀ hr0.ne']
    have hint := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure E) H hr0.le
    rw [hH] at hint
    have hrpow : r ^ (-(Module.finrank ℝ E : ℝ)) = (r ^ Module.finrank ℝ E)⁻¹ := by
      rw [Real.rpow_neg hr0.le, Real.rpow_natCast]
    have hmul :
        (fun y : E ↦ (r ^ (-(Module.finrank ℝ E : ℝ)) * Φ (r⁻¹ • y)) * g (x - y)) =
          fun y : E ↦ (r ^ Module.finrank ℝ E)⁻¹ * (Φ (r⁻¹ • y) * g (x - y)) := by
      ext y
      rw [hrpow]
      ring
    rw [hmul, MeasureTheory.integral_const_mul, hint, smul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]
  have hconst : g x = ∫ z : E, Φ z * g x := by
    rw [MeasureTheory.integral_mul_const, hΦ, one_mul]
  have hi_g : Integrable (fun z : E ↦ Φ z * g (x - r • z)) volume := by
    refine ((Φ.integrable (μ := volume)).norm.mul_const M).mono'
      (Φ.continuous.aestronglyMeasurable.mul
        (hg.continuous.comp (continuous_const.sub (continuous_const_smul r))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_mul_of_nonneg_left (hM (x - r • z)) (abs_nonneg _)
  have hi_c : Integrable (fun z : E ↦ Φ z * g x) volume :=
    (Φ.integrable (μ := volume)).mul_const (g x)
  have hi_tail : Integrable (tail N) volume :=
    hΦ_abs_int.mono' (htail_meas N) (htail_bound N)
  have hbound_int : Integrable (fun z : E ↦ ε₁ * |Φ z| + (2 * M) * tail N z) volume :=
    (hΦ_abs_int.const_mul ε₁).add (hi_tail.const_mul (2 * M))
  have hpt : ∀ z : E, ‖Φ z * (g (x - r • z) - g x)‖ ≤ ε₁ * |Φ z| + (2 * M) * tail N z := by
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    by_cases hz : ‖z‖ ≤ (N : ℝ)
    · have hzR : ‖z‖ ≤ R := hz.trans (le_max_left _ _)
      have hdist : dist (x - r • z) x < η := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hr0.le]
        exact (mul_le_mul_of_nonneg_left hzR hr0.le).trans_lt hrR
      have hdiff : |g (x - r • z) - g x| ≤ ε₁ := by
        simpa [Real.dist_eq] using (hη hdist).le
      have htail0 : 0 ≤ (2 * M) * tail N z :=
        mul_nonneg (by positivity) (by simp [tail, hz])
      calc |Φ z| * |g (x - r • z) - g x| ≤ |Φ z| * ε₁ :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = ε₁ * |Φ z| := mul_comm _ _
        _ ≤ ε₁ * |Φ z| + (2 * M) * tail N z := le_add_of_nonneg_right htail0
    · have htail_eq : tail N z = |Φ z| := by simp [tail, hz]
      have hdiff : |g (x - r • z) - g x| ≤ 2 * M := by
        have h1 := hM (x - r • z)
        have h2 := hM x
        linarith [abs_sub (g (x - r • z)) (g x)]
      calc |Φ z| * |g (x - r • z) - g x| ≤ |Φ z| * (2 * M) :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
        _ = (2 * M) * tail N z := by rw [htail_eq, mul_comm]
        _ ≤ ε₁ * |Φ z| + (2 * M) * tail N z :=
            le_add_of_nonneg_left (mul_nonneg hε₁_pos.le (abs_nonneg _))
  have hint_le :
      |∫ z : E, Φ z * (g (x - r • z) - g x)| ≤
        ε₁ * I₁ + (2 * M) * ∫ z : E, tail N z := by
    have h1 : |∫ z : E, Φ z * (g (x - r • z) - g x)| ≤
        ∫ z : E, ‖Φ z * (g (x - r • z) - g x)‖ :=
      MeasureTheory.norm_integral_le_integral_norm
        (μ := volume) (fun z : E ↦ Φ z * (g (x - r • z) - g x))
    have h2 : Integrable (fun z : E ↦ Φ z * (g (x - r • z) - g x)) volume :=
      (hi_g.sub hi_c).congr (Filter.Eventually.of_forall fun z ↦ by
        dsimp only [Pi.sub_apply]; ring)
    have h3 := MeasureTheory.integral_mono h2.norm hbound_int hpt
    rw [MeasureTheory.integral_add (hΦ_abs_int.const_mul ε₁) (hi_tail.const_mul (2 * M)),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at h3
    simpa only [I₁] using h1.trans h3
  have hterm1 : ε₁ * I₁ < ε / 2 := by
    dsimp only [ε₁]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (I₁ + 1))]
    nlinarith
  have hterm2 : (2 * M) * ∫ z : E, tail N z < ε / 2 := by
    calc (2 * M) * ∫ z : E, tail N z ≤ (2 * M) * (ε / (4 * (M + 1))) :=
          mul_le_mul_of_nonneg_left hN_int.le (by positivity)
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (M + 1))]
          nlinarith
  have hsub_int : (∫ z : E, Φ z * g (x - r • z)) - (∫ z : E, Φ z * g x) =
      ∫ z : E, Φ z * (g (x - r • z) - g x) := by
    rw [← MeasureTheory.integral_sub hi_g hi_c]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [Pi.sub_apply]
    ring
  rw [hrescale, hconst, hsub_int]
  linarith

end Convolution

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For any Schwartz map `ψ : 𝓢(E, F)` and order `n : ℕ`, there is an integrable domination
envelope `w : E → ℝ` controlling `‖iteratedFDeriv ℝ n ψ (z + h)‖` uniformly for `‖h‖ ≤ 1`. -/
theorem exists_integrable_sup_ball_iteratedFDeriv_schwartz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : 𝓢(E, F)) (n : ℕ) :
    ∃ w : E → ℝ, Integrable w volume ∧ ∀ z h : E, ‖h‖ ≤ 1 → ‖iteratedFDeriv ℝ n ψ (z + h)‖ ≤ w z :=
  SchwartzMap.exists_integrable_norm_iteratedFDeriv_add_le (μ := volume) ψ n

/-- Differentiating `x ↦ ∫ y, g y • iteratedFDeriv ℝ j ψ (x - y)` under the integral sign. -/
theorem hasFDerivAt_schwartzConv_of_iteratedFDeriv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) (x : E) :
    HasFDerivAt (fun z : E ↦ ∫ y : E, g y • iteratedFDeriv ℝ j ψ (z - y))
      (∫ y : E, g y • fderiv ℝ (iteratedFDeriv ℝ j ψ) (x - y)) x := by
  have hM0 : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0)
  obtain ⟨w, hw_int, hw⟩ := exists_integrable_sup_ball_iteratedFDeriv_schwartz ψ (j + 1)
  have hψj_cont : Continuous (iteratedFDeriv ℝ j ψ) :=
    (ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
  have hψj_diff : ContDiff ℝ 1 (iteratedFDeriv ℝ j ψ) :=
    (ψ.smooth ⊤).iteratedFDeriv_right (by simp)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y : E ↦ g y • iteratedFDeriv ℝ j ψ (z - y))
    (F' := fun z y : E ↦ g y • fderiv ℝ (iteratedFDeriv ℝ j ψ) (z - y))
    (Metric.ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ((hw_int.comp_sub_left x).const_mul M) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      hg.smul (hψj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine ((ψ.integrable_norm_iteratedFDeriv (μ := volume) j).comp_sub_left x |>.const_mul
      M).mono' (hg.smul (hψj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  · exact hg.smul ((hψj_diff.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y z hz ↦ ?_
    have hz1 : ‖z - x‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.1 hz).le
    rw [norm_smul, Real.norm_eq_abs, norm_fderiv_iteratedFDeriv]
    have hshift : z - y = (x - y) + (z - x) := by abel
    rw [hshift]
    exact mul_le_mul (hM y) (hw (x - y) (z - x) hz1) (norm_nonneg _) hM0
  · refine Filter.Eventually.of_forall fun y z _ ↦ ?_
    have hcomp : HasFDerivAt (fun u : E ↦ iteratedFDeriv ℝ j ψ (u - y))
        (fderiv ℝ (iteratedFDeriv ℝ j ψ) (z - y)) z := by
      simpa [Function.comp_def] using
        ((hψj_diff.differentiable one_ne_zero) (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)
    exact hcomp.const_smul (g y)

/-- A Schwartz convolution `schwartzConv ψ g` of a bounded `AEStronglyMeasurable` function `g` is
infinitely differentiable (`C^∞`). -/
theorem contDiff_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) :
    ContDiff ℝ ∞ (schwartzConv ψ g) := by
  rw [schwartzConv_eq_convolution]
  exact contDiff_convolution_left_of_dominated (ContinuousLinearMap.lsmul ℝ ℝ) (ψ.smooth ⊤)
    (fun n _ ↦ exists_integrable_sup_ball_iteratedFDeriv_schwartz ψ n) hg
    (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y)

/-- The `j`-th Fréchet derivative of `schwartzConv ψ g` equals
`∫ y, g (x - y) • iteratedFDeriv ℝ j ψ y`. -/
theorem iteratedFDeriv_schwartzConv_eq_integral_sub (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (schwartzConv ψ g) x = ∫ y : E, g (x - y) • iteratedFDeriv ℝ j ψ y := by
  rw [schwartzConv_eq_convolution, iteratedFDeriv_convolution_left_of_dominated
    (ContinuousLinearMap.lsmul ℝ ℝ) (ψ.smooth ⊤)
    (fun n _ ↦ exists_integrable_sup_ball_iteratedFDeriv_schwartz ψ n) hg
    (Filter.Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y) le_top,
    MeasureTheory.convolution_def]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  ext m
  simp [mul_comm]

/-- The `j`-th Fréchet derivative of `schwartzConv ψ g` equals
`∫ y, g y • iteratedFDeriv ℝ j ψ (x - y)`. -/
theorem iteratedFDeriv_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (schwartzConv ψ g) x = ∫ y : E, g y • iteratedFDeriv ℝ j ψ (x - y) := by
  rw [iteratedFDeriv_schwartzConv_eq_integral_sub ψ hg hM j x,
    ← MeasureTheory.integral_sub_left_eq_self
      (fun y : E ↦ g y • iteratedFDeriv ℝ j ψ (x - y)) volume x]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp [sub_sub_cancel]

/-- Derivative sup-norm bound `‖D^j (ψ ⋆ g) x‖ ≤ (∫ y, ‖D^j ψ y‖) * M` for bounded measurable
data `|g y| ≤ M`. -/
theorem norm_iteratedFDeriv_schwartzConv_le (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ j (schwartzConv ψ g) x‖ ≤ (∫ y : E, ‖iteratedFDeriv ℝ j ψ y‖) * M := by
  rw [iteratedFDeriv_schwartzConv_eq_integral_sub ψ hg hM j x, ← MeasureTheory.integral_mul_const]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono ?_
      ((ψ.integrable_norm_iteratedFDeriv (μ := volume) j).mul_const M) fun y ↦ ?_)
  · have hqmp :=
      MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
    have hψj_cont : Continuous (iteratedFDeriv ℝ j ψ) :=
      (ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
    refine (((ψ.integrable_norm_iteratedFDeriv (μ := volume) j).mul_const M).mono'
      ((hg.comp_quasiMeasurePreserving hqmp).smul hψj_cont.aestronglyMeasurable).norm
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [norm_norm, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM (x - y)) (norm_nonneg _)
  · rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (hM (x - y)) (norm_nonneg _)

/-- Every iterated Fréchet derivative of `schwartzConv ψ g` is globally Lipschitz when `g` is
bounded and `AEStronglyMeasurable`. -/
theorem lipschitzWith_iteratedFDeriv_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) :
    LipschitzWith ((∫ y : E, ‖iteratedFDeriv ℝ (j + 1) ψ y‖) * M).toNNReal
      (iteratedFDeriv ℝ j (schwartzConv ψ g)) := by
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ j (schwartzConv ψ g)) :=
    ((contDiff_schwartzConv ψ hg hM).iteratedFDeriv_right (by simp)).differentiable one_ne_zero
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, norm_fderiv_iteratedFDeriv]
  exact (norm_iteratedFDeriv_schwartzConv_le ψ hg hM (j + 1) x).trans (Real.le_coe_toNNReal _)

/-- Every iterated Fréchet derivative of `schwartzConv ψ g` is uniformly continuous when `g` is
bounded and `AEStronglyMeasurable`. -/
theorem uniformContinuous_iteratedFDeriv_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (j : ℕ) :
    UniformContinuous (iteratedFDeriv ℝ j (schwartzConv ψ g)) :=
  (lipschitzWith_iteratedFDeriv_schwartzConv ψ hg hM j).uniformContinuous

/-- The convolution `schwartzConv ψ g` of a bounded `AEStronglyMeasurable` function `g` is
globally Lipschitz, hence uniformly continuous. -/
theorem lipschitzWith_schwartzConv {ψ : 𝓢(E, ℝ)} {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) :
    LipschitzWith ((∫ y : E, ‖iteratedFDeriv ℝ 1 ψ y‖) * M).toNNReal (schwartzConv ψ g) := by
  have hdiff : Differentiable ℝ (schwartzConv ψ g) :=
    (contDiff_schwartzConv ψ hg hM).differentiable (by simp)
  refine lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one]
  exact (norm_iteratedFDeriv_schwartzConv_le ψ hg hM 1 x).trans (Real.le_coe_toNNReal _)

/-- The convolution `schwartzConv ψ g` of a bounded `AEStronglyMeasurable` function `g` is
uniformly continuous. -/
theorem uniformContinuous_schwartzConv {ψ : 𝓢(E, ℝ)} {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) :
    UniformContinuous (schwartzConv ψ g) :=
  (lipschitzWith_schwartzConv hg hM).uniformContinuous

/-- Every positive-order iterated Fréchet derivative of a Schwartz function integrates to zero. -/
private lemma integral_iteratedFDeriv_schwartz_eq_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : 𝓢(E, F)) {j : ℕ} (hj : 1 ≤ j) :
    ∫ y : E, iteratedFDeriv ℝ j ψ y = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hderiv : Integrable (fderiv ℝ (iteratedFDeriv ℝ k ψ)) volume := by
    refine ((ψ.integrable_norm_iteratedFDeriv (μ := volume) (k + 1)).mono'
      ((ψ.smooth ⊤).iteratedFDeriv_right (by simp) |>.continuous_fderiv one_ne_zero
        |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [norm_fderiv_iteratedFDeriv]
  have hf : ∫ y : E, fderiv ℝ (iteratedFDeriv ℝ k ψ) y = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [ContinuousLinearMap.integral_apply hderiv v, zero_apply]
    have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (μ := volume) (f := fun _ : E ↦ (1 : ℝ)) (g := iteratedFDeriv ℝ k ψ) (v := v)
      (by simp)
      (by
        simpa using ((hderiv.norm.mul_const ‖v‖).mono'
          (((ψ.smooth ⊤).iteratedFDeriv_right (by simp) |>.continuous_fderiv one_ne_zero
            |>.clm_apply continuous_const).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y ↦ ContinuousLinearMap.le_opNorm _ _)))
      (by
        simpa using (ψ.integrable_norm_iteratedFDeriv (μ := volume) k).mono'
          ((ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top) |>.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun y ↦ le_rfl))
      (fun _ _ ↦ differentiableAt_const _)
      fun x _ ↦ ((ψ.smooth ⊤).iteratedFDeriv_right (by simp) |>.differentiable one_ne_zero x)
    simpa using hibp
  let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) F)
    |>.symm.toContinuousLinearEquiv
  have heq : (fun y : E ↦ iteratedFDeriv ℝ (k + 1) ψ y) =
      fun y : E ↦ e (fderiv ℝ (iteratedFDeriv ℝ k ψ) y) := by
    ext y m
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  have he_int : e (∫ y : E, fderiv ℝ (iteratedFDeriv ℝ k ψ) y) =
      ∫ y : E, e (fderiv ℝ (iteratedFDeriv ℝ k ψ) y) :=
    (e.integral_comp_comm (fderiv ℝ (iteratedFDeriv ℝ k ψ))).symm
  rw [heq, ← he_int, hf, map_zero]

/-- Cancellation bound on `iteratedFDeriv ℝ j (schwartzConv ψ g)` when `∫ D^j ψ = 0` and `g` is
bounded and globally Lipschitz. -/
theorem norm_iteratedFDeriv_schwartzConv_le_of_integral_eq_zero (ψ : 𝓢(E, ℝ)) {g : E → ℝ}
    {M L : ℝ} {j : ℕ} (h0 : ∫ y : E, iteratedFDeriv ℝ j ψ y = 0) (hM : ∀ y, |g y| ≤ M)
    (hL : 0 ≤ L) (hg : ∀ a b : E, |g a - g b| ≤ L * ‖a - b‖) (x : E) :
    ‖iteratedFDeriv ℝ j (schwartzConv ψ g) x‖ ≤
      L * ∫ y : E, ‖y‖ * ‖iteratedFDeriv ℝ j ψ y‖ := by
  have hLip : LipschitzWith ⟨L, hL⟩ g := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    exact hg a b
  have hg_meas : AEStronglyMeasurable g volume := hLip.continuous.aestronglyMeasurable
  have hψj_int : Integrable (iteratedFDeriv ℝ j ψ) volume :=
    (ψ.integrable_norm_iteratedFDeriv (μ := volume) j).mono'
      ((ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ le_rfl)
  have hqmp :=
    MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant (volume : Measure E) x
  have hψj_cont : Continuous (iteratedFDeriv ℝ j ψ) :=
    (ψ.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)
  have hi₁ : Integrable (fun y : E ↦ g (x - y) • iteratedFDeriv ℝ j ψ y) volume := by
    refine ((ψ.integrable_norm_iteratedFDeriv (μ := volume) j).const_mul M).mono'
      ((hg_meas.comp_quasiMeasurePreserving hqmp).smul hψj_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM (x - y)) (norm_nonneg _)
  have hi₂ : Integrable (fun y : E ↦ g x • iteratedFDeriv ℝ j ψ y) volume :=
    hψj_int.smul (g x)
  have hzero : ∫ y : E, g x • iteratedFDeriv ℝ j ψ y = 0 := by
    rw [MeasureTheory.integral_smul, h0, smul_zero]
  have hsub_eq : (fun y : E ↦ g (x - y) • iteratedFDeriv ℝ j ψ y - g x • iteratedFDeriv ℝ j ψ y) =
      fun y : E ↦ (g (x - y) - g x) • iteratedFDeriv ℝ j ψ y := by
    ext y; rw [sub_smul]
  have hi_w : Integrable (fun y : E ↦ ‖y‖ * ‖iteratedFDeriv ℝ j ψ y‖) volume := by
    simpa only [pow_one] using ψ.integrable_pow_mul_norm_iteratedFDeriv (μ := volume) 1 j
  rw [iteratedFDeriv_schwartzConv_eq_integral_sub ψ hg_meas hM j x, ← sub_zero (∫ y, _),
    ← hzero, ← MeasureTheory.integral_sub hi₁ hi₂, hsub_eq, ← MeasureTheory.integral_const_mul]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans
    (MeasureTheory.integral_mono ?_ (hi_w.const_mul L) fun y ↦ ?_)
  · exact ((hi₁.sub hi₂).congr (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Pi.sub_apply]; rw [sub_smul])).norm
  · have hdiff : |g (x - y) - g x| ≤ L * ‖y‖ := by
      simpa [sub_sub_cancel_left, norm_neg] using hg (x - y) x
    rw [norm_smul, Real.norm_eq_abs]
    calc |g (x - y) - g x| * ‖iteratedFDeriv ℝ j ψ y‖
        ≤ (L * ‖y‖) * ‖iteratedFDeriv ℝ j ψ y‖ :=
          mul_le_mul_of_nonneg_right hdiff (norm_nonneg _)
      _ = L * (‖y‖ * ‖iteratedFDeriv ℝ j ψ y‖) := by ring

/-- Cancellation gradient bound on `iteratedFDeriv ℝ j (schwartzConv ψ g)` (`j ≥ 1`) for bounded
globally Lipschitz data `g`. -/
theorem norm_iteratedFDeriv_schwartzConv_le_of_lipschitz (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M L : ℝ}
    {j : ℕ} (hj : 1 ≤ j) (hM : ∀ y, |g y| ≤ M) (hL : 0 ≤ L)
    (hg : ∀ a b : E, |g a - g b| ≤ L * ‖a - b‖) (x : E) :
    ‖iteratedFDeriv ℝ j (schwartzConv ψ g) x‖ ≤
      L * ∫ y : E, ‖y‖ * ‖iteratedFDeriv ℝ j ψ y‖ :=
  norm_iteratedFDeriv_schwartzConv_le_of_integral_eq_zero ψ
    (integral_iteratedFDeriv_schwartz_eq_zero ψ hj) hM hL hg x

omit [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise compatibility of the Schwartz-space iterated Laplacian `Laplacian.laplacian^[m]`
with `InnerProductSpace.iteratedLaplacian m`. -/
theorem iterate_laplacian_schwartz_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (ψ : 𝓢(E, F)) (x : E) :
    ((Laplacian.laplacian^[m] ψ : 𝓢(E, F)) x) =
      InnerProductSpace.iteratedLaplacian m (ψ : E → F) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.laplacian_apply,
      InnerProductSpace.iteratedLaplacian_succ]
    have hfun : ((Laplacian.laplacian^[m] ψ : 𝓢(E, F)) : E → F) =
        InnerProductSpace.iteratedLaplacian m (ψ : E → F) := funext ih
    rw [hfun]

/-- The Laplacian commutes with Schwartz convolution onto the Schwartz kernel:
`Δ (schwartzConv ψ g) x = schwartzConv (Δ ψ) g x`. -/
theorem laplacian_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (x : E) :
    Δ (schwartzConv ψ g) x = schwartzConv (Δ ψ) g x := by
  set b := stdOrthonormalBasis ℝ E
  have hi : Integrable (fun y : E ↦ g y • iteratedFDeriv ℝ 2 ψ (x - y)) volume := by
    have hψ2_cont : Continuous (iteratedFDeriv ℝ 2 ψ) :=
      (ψ.smooth ⊤).continuous_iteratedFDeriv (by simp)
    refine ((ψ.integrable_norm_iteratedFDeriv (μ := volume) 2).comp_sub_left x |>.const_mul
      M).mono' (hg.smul (hψ2_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hM y) (norm_nonneg _)
  have hi_eval : ∀ i : Fin (Module.finrank ℝ E),
      Integrable (fun y : E ↦ g y * iteratedFDeriv ℝ 2 ψ (x - y) ![b i, b i]) volume := by
    intro i
    let ev : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ E) ℝ ![b i, b i]
    simpa [ev] using ev.integrable_comp hi
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (schwartzConv ψ g) b) x]
  simp_rw [iteratedFDeriv_schwartzConv ψ hg hM 2 x]
  have hsum : ∑ i : Fin (Module.finrank ℝ E),
      (∫ y : E, g y • iteratedFDeriv ℝ 2 ψ (x - y)) ![b i, b i] =
      ∑ i : Fin (Module.finrank ℝ E),
        ∫ y : E, g y * iteratedFDeriv ℝ 2 ψ (x - y) ![b i, b i] := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ContinuousMultilinearMap.integral_apply hi ![b i, b i]]
    simp [smul_eq_mul]
  rw [hsum, ← MeasureTheory.integral_finsetSum _ fun i _ ↦ hi_eval i, schwartzConv_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [SchwartzMap.laplacian_apply,
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis (ψ : E → ℝ) b)
      (x - y), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The `m`-fold iterated Laplacian commutes with Schwartz convolution onto the Schwartz kernel:
`Δ^m (schwartzConv ψ g) x = schwartzConv (Δ^[m] ψ) g x`. -/
theorem iteratedLaplacian_schwartzConv (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (m : ℕ) (x : E) :
    InnerProductSpace.iteratedLaplacian m (schwartzConv ψ g) x =
      schwartzConv (Laplacian.laplacian^[m] ψ) g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [InnerProductSpace.iteratedLaplacian_succ]
    have hfun : InnerProductSpace.iteratedLaplacian m (schwartzConv ψ g) =
        schwartzConv (Laplacian.laplacian^[m] ψ) g := funext ih
    rw [hfun, laplacian_schwartzConv (Laplacian.laplacian^[m] ψ) hg hM x,
      Function.iterate_succ_apply']

/-- Integral form of `iteratedLaplacian_schwartzConv`:
`Δ^m (schwartzConv ψ g) x = ∫ y, Δ^m ψ (x - y) * g y`. -/
theorem iteratedLaplacian_schwartzConv_eq_integral (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M : ℝ}
    (hg : AEStronglyMeasurable g volume) (hM : ∀ y, |g y| ≤ M) (m : ℕ) (x : E) :
    InnerProductSpace.iteratedLaplacian m (schwartzConv ψ g) x =
      ∫ y : E, InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) (x - y) * g y := by
  rw [iteratedLaplacian_schwartzConv ψ hg hM m x, schwartzConv_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [iterate_laplacian_schwartz_apply]

end Regularity

section SmoothData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma hasFDerivAt_integral_schwartz_smul_iteratedFDeriv (ψ : 𝓢(E, ℝ)) {g : E → ℝ}
    {k j : ℕ} (hg : ContDiff ℝ k g)
    (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M) (hj : j + 1 ≤ k) (x : E) :
    HasFDerivAt (fun z : E ↦ ∫ y : E, ψ y • iteratedFDeriv ℝ j g (z - y))
      (∫ y : E, ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (x - y)) x := by
  obtain ⟨Mj, hMj⟩ := hbd j (le_trans j.le_succ hj)
  obtain ⟨Mj1, hMj1⟩ := hbd (j + 1) hj
  have hj_cont : Continuous (iteratedFDeriv ℝ j g) :=
    hg.continuous_iteratedFDeriv (by exact_mod_cast (le_trans j.le_succ hj))
  have hj_diff : ContDiff ℝ 1 (iteratedFDeriv ℝ j g) :=
    hg.iteratedFDeriv_right (by exact_mod_cast (show 1 + j ≤ k by omega))
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y : E ↦ ψ y • iteratedFDeriv ℝ j g (z - y))
    (F' := fun z y : E ↦ ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (z - y))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun z ↦
      ψ.continuous.aestronglyMeasurable.smul
        (hj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    ?_ ?_ ?_ ((ψ.integrable (μ := volume)).norm.mul_const Mj1) ?_
  · refine ((ψ.integrable (μ := volume)).norm.mul_const Mj).mono'
      (ψ.continuous.aestronglyMeasurable.smul
        (hj_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hMj (x - y)) (norm_nonneg _)
  · exact ψ.continuous.aestronglyMeasurable.smul
      ((hj_diff.continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y z _ ↦ ?_
    rw [norm_smul, norm_fderiv_iteratedFDeriv]
    exact mul_le_mul_of_nonneg_left (hMj1 (z - y)) (norm_nonneg _)
  · refine Filter.Eventually.of_forall fun y z _ ↦ ?_
    have hcomp : HasFDerivAt (fun u : E ↦ iteratedFDeriv ℝ j g (u - y))
        (fderiv ℝ (iteratedFDeriv ℝ j g) (z - y)) z := by
      simpa [Function.comp_def] using
        ((hj_diff.differentiable one_ne_zero) (z - y)).hasFDerivAt.comp z
          ((hasFDerivAt_id z).sub_const y)
    exact hcomp.const_smul (ψ y)

/-- Derivative pass-through for `g ∈ C^k_b`: for `j ≤ k`,
`iteratedFDeriv ℝ j (schwartzConv ψ g) x = ∫ y, ψ y • iteratedFDeriv ℝ j g (x - y)`. -/
theorem iteratedFDeriv_schwartzConv_of_contDiff (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {k j : ℕ}
    (hg : ContDiff ℝ k g) (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M)
    (hj : j ≤ k) (x : E) :
    iteratedFDeriv ℝ j (schwartzConv ψ g) x = ∫ y : E, ψ y • iteratedFDeriv ℝ j g (x - y) := by
  induction j generalizing x with
  | zero =>
    let e := (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv
    have he_int : e (∫ y : E, ψ y * g (x - y)) = ∫ y : E, e (ψ y * g (x - y)) :=
      (e.integral_comp_comm (fun y : E ↦ ψ y * g (x - y))).symm
    rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, schwartzConv_eq_integral_sub]
    change e (∫ y : E, ψ y * g (x - y)) = _
    rw [he_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ext m
    simp [e]
  | succ j ih =>
    have hj' : j ≤ k := le_trans j.le_succ hj
    have hfun : iteratedFDeriv ℝ j (schwartzConv ψ g) =
        fun z : E ↦ ∫ y : E, ψ y • iteratedFDeriv ℝ j g (z - y) :=
      funext fun z ↦ ih hj' z
    have hderiv := hasFDerivAt_integral_schwartz_smul_iteratedFDeriv ψ hg hbd hj x
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ E) ℝ)
      |>.symm.toContinuousLinearEquiv
    have he_int : e (∫ y : E, ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (x - y)) =
        ∫ y : E, e (ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (x - y)) :=
      (e.integral_comp_comm (fun y : E ↦ ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (x - y))).symm
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hfun, hderiv.fderiv]
    change e (∫ y : E, ψ y • fderiv ℝ (iteratedFDeriv ℝ j g) (x - y)) = _
    rw [he_int]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    ext m
    simp [e, iteratedFDeriv_succ_eq_comp_left]

/-- For `g ∈ C^k_b`, every iterated derivative `iteratedFDeriv ℝ j (schwartzConv ψ g)` is
uniformly continuous on `E`. -/
theorem uniformContinuous_iteratedFDeriv_schwartzConv_of_contDiff (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {k : ℕ}
    (hg : ContDiff ℝ k g) (hbd : ∀ i ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M) (j : ℕ) :
    UniformContinuous (iteratedFDeriv ℝ j (schwartzConv ψ g)) := by
  obtain ⟨M0, hM0⟩ := hbd 0 (Nat.zero_le k)
  exact uniformContinuous_iteratedFDeriv_schwartzConv ψ hg.continuous.aestronglyMeasurable
    (fun y ↦ by simpa [norm_iteratedFDeriv_zero] using hM0 y) j

/-- Directional integration by parts between a Schwartz function `ψ` and a bounded `C¹` function
`g` with bounded gradient: `∫ y, fderiv ℝ ψ y v * g y = -∫ y, ψ y * fderiv ℝ g y v`. -/
theorem integral_lineDeriv_schwartz_mul_eq_neg (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {M₀ M₁ : ℝ}
    (hg : ContDiff ℝ 1 g) (hM₀ : ∀ x, |g x| ≤ M₀) (hM₁ : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁) (v : E) :
    ∫ y : E, fderiv ℝ ψ y v * g y = -∫ y : E, ψ y * fderiv ℝ g y v := by
  have hψd_cont : Continuous (fun y : E ↦ fderiv ℝ ψ y v) :=
    ((ψ.smooth 1).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgd_cont : Continuous (fun y : E ↦ fderiv ℝ g y v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h1 : Integrable (fun y : E ↦ fderiv ℝ ψ y v * g y) volume := by
    refine (((ψ.integrable_norm_iteratedFDeriv (μ := volume) 1).mul_const (‖v‖ * M₀)).mono'
      (hψd_cont.mul hg.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs,
      norm_iteratedFDeriv_one]
    calc ‖fderiv ℝ ψ y v‖ * ‖g y‖ ≤ (‖fderiv ℝ ψ y‖ * ‖v‖) * M₀ :=
          mul_le_mul ((fderiv ℝ ψ y).le_opNorm v) (hM₀ y) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖fderiv ℝ ψ y‖ * (‖v‖ * M₀) := by ring
  have h2 : Integrable (fun y : E ↦ ψ y * fderiv ℝ g y v) volume := by
    refine (((ψ.integrable (μ := volume)).norm.mul_const (M₁ * ‖v‖)).mono'
      (ψ.continuous.mul hgd_cont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (((fderiv ℝ g y).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hM₁ y) (norm_nonneg _))) (norm_nonneg _)
  have h3 : Integrable (fun y : E ↦ ψ y * g y) volume :=
    ((ψ.integrable (μ := volume)).norm.mul_const M₀).mono'
      (ψ.continuous.mul hg.continuous).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hM₀ y) (abs_nonneg _))
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) h1 h2 h3 (fun x _ ↦ ψ.differentiableAt)
    (fun x _ ↦ (hg.differentiable one_ne_zero).differentiableAt)
  exact neg_eq_iff_eq_neg.mp hibp.symm

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `g : E → ℝ` is `C^(k + 2)` with bounded derivatives up to order `k + 2`, then `Δ g` has
bounded derivatives up to order `k`. -/
theorem exists_bound_iteratedFDeriv_laplacian {g : E → ℝ} {k : ℕ} (hg : ContDiff ℝ (k + 2) g)
    (hbd : ∀ i ≤ k + 2, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    ∀ j ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j (Δ g) x‖ ≤ M := by
  intro j hj
  obtain ⟨M, hM⟩ := hbd (j + 2) (by omega)
  refine ⟨‖(TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ)‖ * M, fun x ↦ ?_⟩
  have hΔ : Δ g = (TauCeti.traceL : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ) ∘ fderiv ℝ (fderiv ℝ g) :=
    funext (TauCeti.laplacian_eq_traceL g)
  have hj1 : ((j + 1 : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 2 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (show j + 1 + 1 ≤ k + 2 by omega)
  have hD2 : ContDiff ℝ j (fderiv ℝ (fderiv ℝ g)) :=
    ((hg.fderiv_right hj1).fderiv_right le_rfl)
  rw [hΔ]
  refine (TauCeti.traceL.norm_iteratedFDeriv_comp_left hD2.contDiffAt le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- If `g : E → ℝ` is `C^(k + 2 * m)` with bounded derivatives up to order `k + 2 * m`, then
`Δ^m g` is `C^k` with bounded derivatives up to order `k`. -/
theorem exists_bound_iteratedFDeriv_iteratedLaplacian {g : E → ℝ} {k m : ℕ}
    (hg : ContDiff ℝ (k + 2 * m) g)
    (hbd : ∀ i ≤ k + 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M) :
    ∀ j ≤ k, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j (InnerProductSpace.iteratedLaplacian m g) x‖ ≤ M := by
  induction m generalizing k with
  | zero =>
    simpa [InnerProductSpace.iteratedLaplacian_zero] using hbd
  | succ m ih =>
    have hg' : ContDiff ℝ ((k + 2 : ℕ) + 2 * m) g := by
      refine hg.of_le ?_
      exact_mod_cast (show (k + 2) + 2 * m ≤ k + 2 * (m + 1) by omega)
    have hbd' : ∀ i ≤ (k + 2) + 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M :=
      fun i hi ↦ hbd i (by omega)
    have hm_cd : ContDiff ℝ (k + 2) (InnerProductSpace.iteratedLaplacian m g) := by
      refine hg'.iteratedLaplacian ?_
      exact_mod_cast le_rfl
    have hm_bd := ih hg' hbd'
    intro j hj
    rw [InnerProductSpace.iteratedLaplacian_succ]
    exact exists_bound_iteratedFDeriv_laplacian hm_cd hm_bd j hj

/-- Integration by parts for the Laplacian between a Schwartz function `ψ` and a bounded `C²`
function `g` with bounded first and second derivatives:
`∫ y, Δ ψ y * g y = ∫ y, ψ y * Δ g y`. -/
theorem integral_laplacian_schwartz_mul_eq (ψ : 𝓢(E, ℝ)) {g : E → ℝ} (hg : ContDiff ℝ 2 g)
    (hbd : ∀ j ≤ 2, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) :
    ∫ y : E, Δ (ψ : E → ℝ) y * g y = ∫ y : E, ψ y * Δ g y := by
  obtain ⟨M₀, hM₀⟩ := hbd 0 (by omega)
  obtain ⟨M₁, hM₁⟩ := hbd 1 (by omega)
  obtain ⟨M₂, hM₂⟩ := hbd 2 (by omega)
  have hM₀' : ∀ x, |g x| ≤ M₀ := fun x ↦ by simpa [norm_iteratedFDeriv_zero] using hM₀ x
  have hM₁' : ∀ x, ‖fderiv ℝ g x‖ ≤ M₁ := fun x ↦ by simpa [norm_iteratedFDeriv_one] using hM₁ x
  set b := stdOrthonormalBasis ℝ E
  have hψd : ∀ y : E, DifferentiableAt ℝ (fderiv ℝ (ψ : E → ℝ)) y :=
    fun y ↦ ((ψ.smooth ⊤).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hgd : ∀ y : E, DifferentiableAt ℝ (fderiv ℝ g) y :=
    fun y ↦ (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero y
  have hψ_int : ∀ i, Integrable
      (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y (b i) * g y) volume := by
    intro i
    have h1 : Continuous
        (fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y (b i) * g y) :=
      ((((((ψ.smooth ⊤).fderiv_right (m := 1) (by norm_num)).clm_apply
        (contDiff_const (c := b i))).continuous_fderiv one_ne_zero).clm_apply
        (continuous_const (y := b i))).mul hg.continuous)
    refine ((((∂_{b i} ψ : 𝓢(E, ℝ)).integrable_norm_iteratedFDeriv (μ := volume) 1).mul_const
      (‖b i‖ * (max M₀ 0))).mono' h1.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_))
    have hline : fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y =
        fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y := rfl
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs, hline,
      norm_iteratedFDeriv_one]
    calc ‖fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y (b i)‖ * ‖g y‖
        ≤ (‖fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y‖ * ‖b i‖) * max M₀ 0 :=
          mul_le_mul ((fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y).le_opNorm (b i))
            ((hM₀' y).trans (le_max_left _ _)) (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y‖ * (‖b i‖ * max M₀ 0) := by ring
  have hg_int : ∀ i, Integrable
      (fun y : E ↦ ψ y * fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i)) volume := by
    intro i
    have hg1 : ContDiff ℝ 1 (fun z : E ↦ fderiv ℝ g z (b i)) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := b i))
    have hnorm : ∀ y, ‖fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y‖ ≤ M₂ := by
      intro y
      rw [fderiv_clm_apply (hgd y) (differentiableAt_const (b i))]
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM₂ 0)) fun v ↦ ?_
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      have hbi : ‖b i‖ = 1 := b.norm_eq_one i
      calc ‖(fderiv ℝ (fderiv ℝ g) y v) (b i)‖ ≤ ‖fderiv ℝ (fderiv ℝ g) y v‖ * ‖b i‖ :=
            (fderiv ℝ (fderiv ℝ g) y v).le_opNorm (b i)
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) y‖ * ‖v‖) * 1 := by
            rw [hbi]
            exact mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) y).le_opNorm v) zero_le_one
        _ ≤ M₂ * ‖v‖ := by
            rw [mul_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right (hM₂ y) (norm_nonneg v)
    have hcont : Continuous
        (fun y : E ↦ ψ y * fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i)) :=
      ψ.continuous.mul
        ((hg1.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := b i)))
    refine (((ψ.integrable (μ := volume)).norm.mul_const (M₂ * ‖b i‖)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_))
    rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y).le_opNorm (b i)).trans
        (mul_le_mul_of_nonneg_right (hnorm y) (norm_nonneg _))) (norm_nonneg _)
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      ∫ y : E, fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y (b i) * g y =
        ∫ y : E, ψ y * fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i) := by
    intro i
    have hg1 : ContDiff ℝ 1 (fun z : E ↦ fderiv ℝ g z (b i)) :=
      (hg.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_const (c := b i))
    have hgi_0 : ∀ x, |fderiv ℝ g x (b i)| ≤ M₁ := fun x ↦ by
      have hbi : ‖b i‖ = 1 := b.norm_eq_one i
      calc |fderiv ℝ g x (b i)| = ‖fderiv ℝ g x (b i)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ g x‖ * ‖b i‖ := (fderiv ℝ g x).le_opNorm (b i)
        _ ≤ M₁ := by rw [hbi, mul_one]; exact hM₁' x
    have hgi_1 : ∀ x, ‖fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) x‖ ≤ M₂ := fun x ↦ by
      rw [fderiv_clm_apply (hgd x) (differentiableAt_const (b i))]
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hM₂ 0)) fun v ↦ ?_
      simp only [fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add,
        ContinuousLinearMap.flip_apply]
      have hbi : ‖b i‖ = 1 := b.norm_eq_one i
      calc ‖(fderiv ℝ (fderiv ℝ g) x v) (b i)‖ ≤ ‖fderiv ℝ (fderiv ℝ g) x v‖ * ‖b i‖ :=
            (fderiv ℝ (fderiv ℝ g) x v).le_opNorm (b i)
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) x‖ * ‖v‖) * 1 := by
            rw [hbi]
            exact mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ g) x).le_opNorm v) zero_le_one
        _ ≤ M₂ * ‖v‖ := by
            rw [mul_one, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
            exact mul_le_mul_of_nonneg_right (hM₂ x) (norm_nonneg v)
    have step1 := integral_lineDeriv_schwartz_mul_eq_neg (∂_{b i} ψ : 𝓢(E, ℝ))
      (hg.of_le (by norm_num)) hM₀' hM₁' (b i)
    have step2 := integral_lineDeriv_schwartz_mul_eq_neg ψ hg1 hgi_0 hgi_1 (b i)
    have hsub1 : (fun y : E ↦ fderiv ℝ (∂_{b i} ψ : 𝓢(E, ℝ)) y (b i) * g y) =
        fun y : E ↦ fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y (b i) * g y := rfl
    have hsub2 : (fun y : E ↦ (∂_{b i} ψ : 𝓢(E, ℝ)) y * fderiv ℝ g y (b i)) =
        fun y : E ↦ fderiv ℝ (ψ : E → ℝ) y (b i) * fderiv ℝ g y (b i) := rfl
    rw [hsub1, hsub2] at step1
    linarith
  have hL : (fun y : E ↦ Δ (ψ : E → ℝ) y * g y) =
      fun y : E ↦ ∑ i, fderiv ℝ (fun z ↦ fderiv ℝ (ψ : E → ℝ) z (b i)) y (b i) * g y := by
    ext y
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hψd y), Finset.sum_mul]
  have hR : (fun y : E ↦ ψ y * Δ g y) =
      fun y : E ↦ ∑ i, ψ y * fderiv ℝ (fun z ↦ fderiv ℝ g z (b i)) y (b i) := by
    ext y
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hgd y), Finset.mul_sum]
  rw [hL, hR, MeasureTheory.integral_finsetSum _ fun i _ ↦ hψ_int i,
    MeasureTheory.integral_finsetSum _ fun i _ ↦ hg_int i]
  exact Finset.sum_congr rfl fun i _ ↦ hterm i

/-- Integration by parts for the `m`-fold iterated Laplacian between a Schwartz function `ψ` and
a bounded `C^{2m}` function `g` with bounded derivatives up to order `2m`. -/
theorem integral_iteratedLaplacian_schwartz_mul_eq (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (2 * m) g)
    (hbd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) :
    ∫ y : E, InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) y * g y =
      ∫ y : E, ψ y * InnerProductSpace.iteratedLaplacian m g y := by
  induction m generalizing g with
  | zero => simp [InnerProductSpace.iteratedLaplacian_zero]
  | succ m ih =>
    have hg2 : ContDiff ℝ 2 g := hg.of_le (by exact_mod_cast (show 2 ≤ 2 * (m + 1) by omega))
    have hbd2 : ∀ j ≤ 2, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M := fun j hj ↦ hbd j (by omega)
    have hΔg_cd : ContDiff ℝ (2 * m) (Δ g) := by
      refine hg.laplacian ?_
      exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega)
    have hg_shift : ContDiff ℝ ((2 * m : ℕ) + 2) g := by
      refine hg.of_le ?_
      exact_mod_cast (show 2 * m + 2 ≤ 2 * (m + 1) by omega)
    have hbd_shift : ∀ i ≤ 2 * m + 2, ∃ M, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ M :=
      fun i hi ↦ hbd i (by omega)
    have hΔg_bd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j (Δ g) x‖ ≤ M :=
      exists_bound_iteratedFDeriv_laplacian hg_shift hbd_shift
    have hstep1 := ih hΔg_cd hΔg_bd
    have hstep2 := integral_laplacian_schwartz_mul_eq (Laplacian.laplacian^[m] ψ) hg2 hbd2
    have hψm : ((Laplacian.laplacian^[m] ψ : 𝓢(E, ℝ)) : E → ℝ) =
        InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) :=
      funext (iterate_laplacian_schwartz_apply m ψ)
    rw [hψm] at hstep2
    have hL : (fun y : E ↦ InnerProductSpace.iteratedLaplacian (m + 1) (ψ : E → ℝ) y * g y) =
        fun y : E ↦ Δ (InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ)) y * g y := by
      ext y; rw [InnerProductSpace.iteratedLaplacian_succ]
    have hR : (fun y : E ↦ ψ y * InnerProductSpace.iteratedLaplacian (m + 1) g y) =
        fun y : E ↦ ψ y * InnerProductSpace.iteratedLaplacian m (Δ g) y := by
      ext y; rw [InnerProductSpace.iteratedLaplacian_succ']
    rw [hL, hstep2, hR, hstep1]

/-- Shifted integration by parts for the `m`-fold iterated Laplacian against `g ∈ C^{2m}_b`:
`∫ y, Δ^m ψ (x - y) * g y = ∫ y, ψ (x - y) * Δ^m g y`. -/
theorem integral_iteratedLaplacian_schwartz_sub_mul_eq (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (2 * m) g)
    (hbd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) (x : E) :
    ∫ y : E, InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) (x - y) * g y =
      ∫ y : E, ψ (x - y) * InnerProductSpace.iteratedLaplacian m g y := by
  let gx : E → ℝ := fun z ↦ g (x - z)
  let negE : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun w ↦ -w
      invFun := fun w ↦ -w
      left_inv := neg_neg
      right_inv := neg_neg
      map_add' := neg_add
      map_smul' := fun r w ↦ by simp
      norm_map' := norm_neg }
  have haff : gx = (fun w ↦ g (x + w)) ∘ negE := by
    ext w
    simp [gx, negE, sub_eq_add_neg]
  have hgx_cd : ContDiff ℝ (2 * m) gx := by
    rw [haff]
    exact (hg.comp (contDiff_const.add contDiff_id)).comp negE.contDiff
  have hgx_bd : ∀ j ≤ 2 * m, ∃ M, ∀ z, ‖iteratedFDeriv ℝ j gx z‖ ≤ M := by
    intro j hj
    obtain ⟨M, hM⟩ := hbd j hj
    refine ⟨M, fun z ↦ ?_⟩
    have hnorm : ‖iteratedFDeriv ℝ j gx z‖ = ‖iteratedFDeriv ℝ j g (x - z)‖ := by
      rw [haff, negE.norm_iteratedFDeriv_comp_right]
      simp [negE, sub_eq_add_neg, iteratedFDeriv_comp_add_left]
    rw [hnorm]
    exact hM (x - z)
  have hΔgx : ∀ z : E,
      InnerProductSpace.iteratedLaplacian m gx z =
        InnerProductSpace.iteratedLaplacian m g (x - z) := by
    have hrec : ∀ n : ℕ, InnerProductSpace.iteratedLaplacian n gx =
        fun z : E ↦ InnerProductSpace.iteratedLaplacian n g (x - z) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        rw [InnerProductSpace.iteratedLaplacian_succ, ihn, TauCeti.laplacian_comp_sub_left,
          ← InnerProductSpace.iteratedLaplacian_succ]
    exact fun z ↦ congrFun (hrec m) z
  have hibp := integral_iteratedLaplacian_schwartz_mul_eq ψ hgx_cd hgx_bd
  have hL : ∫ y : E, InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) (x - y) * g y =
      ∫ z : E, InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) z * gx z := by
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun z : E ↦ InnerProductSpace.iteratedLaplacian m (ψ : E → ℝ) z * gx z) volume x]
    simp [gx, sub_sub_cancel]
  have hR : ∫ y : E, ψ (x - y) * InnerProductSpace.iteratedLaplacian m g y =
      ∫ z : E, ψ z * InnerProductSpace.iteratedLaplacian m gx z := by
    rw [← MeasureTheory.integral_sub_left_eq_self
      (fun z : E ↦ ψ z * InnerProductSpace.iteratedLaplacian m gx z) volume x]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [hΔgx, sub_sub_cancel]
  rw [hL, hR, hibp]

/-- Commutation of the `m`-fold iterated Laplacian with Schwartz convolution onto `g ∈ C^{2m}_b`:
`Δ^m (schwartzConv ψ g) x = schwartzConv ψ (Δ^m g) x`. -/
theorem iteratedLaplacian_schwartzConv_of_contDiff (ψ : 𝓢(E, ℝ)) {g : E → ℝ} {m : ℕ}
    (hg : ContDiff ℝ (2 * m) g)
    (hbd : ∀ j ≤ 2 * m, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M) (x : E) :
    InnerProductSpace.iteratedLaplacian m (schwartzConv ψ g) x =
      schwartzConv ψ (InnerProductSpace.iteratedLaplacian m g) x := by
  obtain ⟨M0, hM0⟩ := hbd 0 (Nat.zero_le _)
  have hM0' : ∀ y, |g y| ≤ M0 := fun y ↦ by simpa [norm_iteratedFDeriv_zero] using hM0 y
  rw [iteratedLaplacian_schwartzConv_eq_integral ψ hg.continuous.aestronglyMeasurable hM0' m x,
    integral_iteratedLaplacian_schwartz_sub_mul_eq ψ hg hbd x, schwartzConv_apply]

end SmoothData

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` exercising the Schwartz convolution calculus,
Lipschitz approximation, and polyharmonic integration by parts. -/
example :
    ∃ (Φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)) (g : EuclideanSpace ℝ (Fin 1) → ℝ),
      (∫ y, Φ y = 1) ∧
      ContDiff ℝ ∞ (schwartzConv Φ g) ∧
      (∀ x, |schwartzConv Φ g x - g x| ≤ ∫ y, ‖y‖ * |Φ y|) ∧
      (∀ x, InnerProductSpace.iteratedLaplacian 1 (schwartzConv Φ g) x =
        schwartzConv Φ (InnerProductSpace.iteratedLaplacian 1 g) x) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let Φ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) :=
    (b.hasCompactSupport_normed (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))).toSchwartzMap
      (b.contDiff_normed)
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1)).toContinuousLinearMap
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ Real.sin (p x)
  have hΦ_int : ∫ y, Φ y = 1 := by
    simpa [Φ] using b.integral_normed (μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))))
  have hg_cd : ContDiff ℝ 2 g := Real.contDiff_sin.comp p.contDiff
  have hg_M : ∀ y, |g y| ≤ 1 := fun y ↦ Real.abs_sin_le_one (p y)
  have hg_lip : ∀ x₁ x₂, |g x₁ - g x₂| ≤ 1 * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    rw [one_mul]
    have hsin_lip : |Real.sin (p x₁) - Real.sin (p x₂)| ≤ |p x₁ - p x₂| := by
      have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (Real.hasDerivAt_sin u).hasDerivWithinAt)
        (fun u _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one u)
        (Set.mem_univ (p x₂)) (Set.mem_univ (p x₁))
      simpa [Real.norm_eq_abs, one_mul] using h
    calc |Real.sin (p x₁) - Real.sin (p x₂)| ≤ |p x₁ - p x₂| := hsin_lip
      _ = |p (x₁ - x₂)| := by rw [← map_sub]
      _ ≤ ‖x₁ - x₂‖ := by simpa [p] using PiLp.norm_apply_le (x₁ - x₂) 0
  have hp : ‖p‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p zero_le_one fun v ↦ by
    simpa [p] using PiLp.norm_apply_le v 0
  have hfderiv_g : ∀ x, fderiv ℝ g x = Real.cos (p x) • p := fun x ↦
    (HasDerivAt.comp_hasFDerivAt x (Real.hasDerivAt_sin (p x)) p.hasFDerivAt).fderiv
  have hg_bd : ∀ j ≤ 2, ∃ M, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M := by
    intro j hj
    refine ⟨1, fun x ↦ ?_⟩
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simpa [norm_iteratedFDeriv_zero, g] using Real.abs_sin_le_one (p x)
    · rw [norm_iteratedFDeriv_one, hfderiv_g, norm_smul, Real.norm_eq_abs]
      calc |Real.cos (p x)| * ‖p‖ ≤ 1 * 1 :=
            mul_le_mul (Real.abs_cos_le_one _) hp (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · have hfd2 : HasFDerivAt (fderiv ℝ g) ((-Real.sin (p x) • p).smulRight p) x := by
        have hfun : fderiv ℝ g = fun z ↦ Real.cos (p z) • p := funext hfderiv_g
        rw [hfun]
        exact (HasDerivAt.comp_hasFDerivAt x
          (Real.hasDerivAt_cos (p x)) p.hasFDerivAt).smul_const p
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, hfd2.fderiv]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, smul_apply, norm_smul, norm_neg,
        Real.norm_eq_abs, one_mul]
      calc |Real.sin (p x)| * ‖p v‖ * ‖p‖
          ≤ (1 * (‖p‖ * ‖v‖)) * 1 :=
            mul_le_mul (mul_le_mul (Real.abs_sin_le_one _) (p.le_opNorm v) (norm_nonneg _)
              zero_le_one) hp (norm_nonneg _) (by positivity)
        _ ≤ (1 * (1 * ‖v‖)) * 1 := by gcongr
        _ = ‖v‖ := by ring
  refine ⟨Φ, g, hΦ_int, contDiff_schwartzConv Φ hg_cd.continuous.aestronglyMeasurable hg_M,
    fun x ↦ by
      simpa [one_mul] using abs_schwartzConv_sub_le_of_lipschitz hΦ_int zero_le_one hg_lip x,
    fun x ↦ iteratedLaplacian_schwartzConv_of_contDiff Φ (m := 1) hg_cd hg_bd x⟩

end PaperLib.PolyharmonicParabolic
