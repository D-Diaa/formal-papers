/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.Probability.Moments.CovarianceBilin

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Implicit BGK Effective Hamiltonians and Dispersion Thresholds

General implicit effective Hamiltonian theory for BGK / velocity-jump kinetic operators on a
finite-dimensional real inner product space `E` with a compactly supported velocity probability
measure `ν` (`∀ᵐ v ∂ν, ‖v‖ ≤ U`, `0 ≤ U`) and relaxation rate `μ > 0`.

## Main declarations

- Dispersion integral, threshold, and `ENNReal` criterion: `bgkDispersion`, `bgkThreshold`,
  `HasBGKDispersion`, `hasBGKDispersion_zero`, `hasBGKDispersion_iff_exists_gt`,
  `strictAntiOn_mul_bgkDispersion`, `continuousOn_mul_bgkDispersion`,
  `tendsto_mul_bgkDispersion_atTop`.
- Implicit BGK Hamiltonian and convexity: `bgkHamiltonian`, `bgkThreshold_lt_bgkHamiltonian`,
  `mul_bgkDispersion_bgkHamiltonian`, `eq_bgkHamiltonian_of_mul_bgkDispersion_eq`,
  `bgkHamiltonian_zero`, `bgkHamiltonian_eq_mul_one`, `neg_mul_norm_le_bgkHamiltonian`,
  `bgkHamiltonian_le_mul_norm`, `bgkHamiltonian_lt_mul_norm`, `neg_mul_norm_lt_bgkHamiltonian`,
  `abs_bgkHamiltonian_lt_mul_norm`, `convexOn_bgkHamiltonian`.
- Moments, gradient, and Hessian: `bgkMeanVel`, `bgkCovarianceOp`, `bgkCovarianceOp_apply`,
  `bgkCovarianceOp_inner_apply`, `bgkCovarianceOp_isSymmetric`,
  `bgkCovarianceOp_inner_self_nonneg`, `bgkCovarianceOp_inner_self_pos_iff`,
  `isOpen_hasBGKDispersion`, `contDiffAt_bgkHamiltonian`, `hasGradientAt_bgkHamiltonian`,
  `hasFDerivAt_bgkHamiltonian`, `smul_gradient_bgkHamiltonian`, `gradient_bgkHamiltonian_zero`,
  `inner_fderiv_gradient_bgkHamiltonian`, `fderiv_gradient_bgkHamiltonian_zero`,
  `inner_fderiv_gradient_bgkHamiltonian_nonneg`, `inner_fderiv_gradient_bgkHamiltonian_pos`.
- Non-vacuity and sharpness witnesses: `symTwoPointMeasure`, `bgkHamiltonian_symTwoPointMeasure`,
  `bgkHamiltonian_symTwoPointMeasure_real`, `asymTwoPointMeasure`,
  `gradient_bgkHamiltonian_asymTwoPointMeasure_zero_ne_zero`,
  `not_hasBGKDispersion_of_ae_norm_le_of_le`, `not_hasBGKDispersion_dirac_zero`.
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Topology InnerProductSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Pointwise ProbabilityTheory

namespace KineticTransport

/-! ### 1. Dispersion integral, threshold, and `ENNReal` dispersion condition -/

section Threshold

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The BGK dispersion threshold `-μ + U * ‖p‖`. -/
def bgkThreshold (U μ : ℝ) (p : E) : ℝ := -μ + U * ‖p‖

/-- Function-level unfolding lemma for `bgkThreshold`. -/
theorem bgkThreshold_def (U μ : ℝ) : bgkThreshold U μ = fun (p : E) ↦ -μ + U * ‖p‖ :=
  funext fun _ ↦ by rw [bgkThreshold]

/-- Pointwise evaluation lemma for `bgkThreshold`. -/
theorem bgkThreshold_apply (U μ : ℝ) (p : E) : bgkThreshold U μ p = -μ + U * ‖p‖ := by
  rw [bgkThreshold]

@[simp, grind =]
theorem bgkThreshold_zero (U μ : ℝ) : bgkThreshold U μ (0 : E) = -μ := by simp [bgkThreshold_apply]

end Threshold

section Dispersion

private lemma integral_pos_of_ae_pos {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {f : α → ℝ} (hf : Integrable f ν) (hpos : ∀ᵐ v ∂ν, 0 < f v) :
    0 < ∫ v, f v ∂ν := by
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h ↦ h.le) hf,
    measure_congr (hpos.mono fun v hv ↦ ⟨fun _ ↦ mem_univ v, fun _ ↦ ne_of_gt hv⟩),
    measure_univ]; exact zero_lt_one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The BGK dispersion integral `∫ v, (μ + h - ⟪v, p⟫_ℝ)⁻¹ ∂ν`. -/
def bgkDispersion (ν : Measure E) (μ : ℝ) (p : E) (h : ℝ) : ℝ := ∫ v, (μ + h - ⟪v, p⟫_ℝ)⁻¹ ∂ν

/-- Function-level unfolding lemma for `bgkDispersion`. -/
theorem bgkDispersion_def (ν : Measure E) (μ : ℝ) (p : E) :
    bgkDispersion ν μ p = fun h ↦ ∫ v, (μ + h - ⟪v, p⟫_ℝ)⁻¹ ∂ν :=
  funext fun _ ↦ by rw [bgkDispersion]

/-- Pointwise evaluation lemma for `bgkDispersion`. -/
theorem bgkDispersion_apply (ν : Measure E) (μ : ℝ) (p : E) (h : ℝ) :
    bgkDispersion ν μ p h = ∫ v, (μ + h - ⟪v, p⟫_ℝ)⁻¹ ∂ν := by rw [bgkDispersion]

/-- At `p = 0`, the BGK dispersion integral reduces to `(μ + h)⁻¹` for a probability measure. -/
@[simp, grind =]
theorem bgkDispersion_zero (ν : Measure E) [IsProbabilityMeasure ν] (μ h : ℝ) :
    bgkDispersion ν μ 0 h = (μ + h)⁻¹ := by simp [bgkDispersion_apply]

/-- The `ENNReal` dispersion condition `1 < μ * ∫⁻ v, (U * ‖p‖ - ⟪v, p⟫_ℝ)⁻¹ ∂ν` for a
probability measure `ν` supported in `closedBall 0 U`, avoiding Bochner totalized-zero pitfalls at
the threshold `h = bgkThreshold U μ p`. -/
def HasBGKDispersion (ν : Measure E) (μ U : ℝ) (p : E) : Prop :=
  0 < μ ∧ 0 ≤ U ∧ IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, ‖v‖ ≤ U) ∧
    1 < ENNReal.ofReal μ * ∫⁻ v, (ENNReal.ofReal (U * ‖p‖ - ⟪v, p⟫_ℝ))⁻¹ ∂ν

/-- Unfolding lemma for `HasBGKDispersion`. -/
theorem hasBGKDispersion_def (ν : Measure E) (μ U : ℝ) (p : E) :
    HasBGKDispersion ν μ U p ↔ 0 < μ ∧ 0 ≤ U ∧ IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, ‖v‖ ≤ U) ∧
      1 < ENNReal.ofReal μ * ∫⁻ v, (ENNReal.ofReal (U * ‖p‖ - ⟪v, p⟫_ℝ))⁻¹ ∂ν := Iff.rfl

/-- Every compactly supported velocity probability measure satisfies `HasBGKDispersion` at `0`. -/
theorem hasBGKDispersion_zero {ν : Measure E} {μ U : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U)
    (hν : IsProbabilityMeasure ν) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) : HasBGKDispersion ν μ U 0 :=
  ⟨hμ, hU, hν, hsupp, by
    simp only [norm_zero, mul_zero, inner_zero_right, sub_self, ENNReal.ofReal_zero,
      ENNReal.inv_zero, lintegral_const, measure_univ, mul_one,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hμ).ne']
    exact ENNReal.one_lt_top⟩

private lemma ae_denom_pos_of_gt {ν : Measure E} {μ U : ℝ} {p : E} {h : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) :
    ∀ᵐ v ∂ν, μ + h - U * ‖p‖ ≤ μ + h - ⟪v, p⟫_ℝ ∧
      0 < μ + h - U * ‖p‖ ∧ μ + h - ⟪v, p⟫_ℝ ≤ μ + h + U * ‖p‖ := by
  rw [bgkThreshold_apply] at hh; refine hsupp.mono fun v hv ↦ ?_
  have hcs := (abs_real_inner_le_norm v p).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg p))
  exact ⟨by linarith [(abs_le.mp hcs).2], by linarith, by linarith [(abs_le.mp hcs).1]⟩

section Borel

variable [BorelSpace E]

private lemma measurable_dispDenom (μ : ℝ) (p : E) (h : ℝ) :
    Measurable fun v : E ↦ μ + h - ⟪v, p⟫_ℝ :=
  (continuous_const.sub (continuous_id.inner continuous_const)).measurable

/-- For `h > bgkThreshold U μ p`, the dispersion integrand is `ν`-integrable. -/
theorem integrable_bgkDispersion_integrand {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ} {p : E}
    {h : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) :
    Integrable (fun v ↦ (μ + h - ⟪v, p⟫_ℝ)⁻¹) ν := by
  have hδ : 0 < μ + h - U * ‖p‖ := by rw [bgkThreshold_apply] at hh; linarith
  refine Integrable.of_bound (measurable_dispDenom μ p h).inv.aestronglyMeasurable
    (μ + h - U * ‖p‖)⁻¹ ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ ?_)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.trans_le hv.1).le)]; exact inv_anti₀ hδ hv.1

/-- For `h > bgkThreshold U μ p`, `0 < bgkDispersion ν μ p h` when `ν` is a probability measure. -/
theorem bgkDispersion_pos {ν : Measure E} [IsProbabilityMeasure ν] {μ U : ℝ} {p : E} {h : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) : 0 < bgkDispersion ν μ p h :=
  integral_pos_of_ae_pos (integrable_bgkDispersion_integrand hsupp hh)
    ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ inv_pos.mpr (hv.2.1.trans_le hv.1))

private lemma ofReal_bgkDispersion_eq_lintegral {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    {p : E} {h : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) :
    ENNReal.ofReal (bgkDispersion ν μ p h) = ∫⁻ v, (ENNReal.ofReal (μ + h - ⟪v, p⟫_ℝ))⁻¹ ∂ν := by
  have hnn := (ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ (inv_pos.mpr (hv.2.1.trans_le hv.1)).le
  rw [bgkDispersion_apply,
    ofReal_integral_eq_lintegral_ofReal (integrable_bgkDispersion_integrand hsupp hh) hnn]
  exact lintegral_congr_ae ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦
    ENNReal.ofReal_inv_of_pos (hv.2.1.trans_le hv.1))

/-- Equivalence between the `ENNReal` dispersion threshold condition and the existence of `h`
above `bgkThreshold U μ p` with `1 < μ * bgkDispersion ν μ p h`. -/
theorem hasBGKDispersion_iff_exists_gt {ν : Measure E} {μ U : ℝ} {p : E} :
    HasBGKDispersion ν μ U p ↔ 0 < μ ∧ 0 ≤ U ∧ IsProbabilityMeasure ν ∧ (∀ᵐ v ∂ν, ‖v‖ ≤ U) ∧
      ∃ h > bgkThreshold U μ p, 1 < μ * bgkDispersion ν μ p h := by
  rw [hasBGKDispersion_def]; constructor
  · rintro ⟨hμ, hU, hν, hsupp, hlt⟩
    let hseq : ℕ → ℝ := fun n ↦ bgkThreshold U μ p + ((n : ℝ) + 1)⁻¹
    let f : ℕ → E → ℝ≥0∞ := fun n v ↦ (ENNReal.ofReal (μ + hseq n - ⟪v, p⟫_ℝ))⁻¹
    have hmeas : ∀ n, AEMeasurable (f n) ν := fun n ↦
      (measurable_dispDenom μ p (hseq n)).ennreal_ofReal.inv.aemeasurable
    have hmono : ∀ᵐ v ∂ν, Monotone fun n ↦ f n v := ae_of_all _ fun _ _ _ hmn ↦
      ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal (by dsimp only [hseq]; gcongr))
    have ht_inv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have htend : ∀ᵐ v ∂ν, Tendsto (fun n ↦ f n v) atTop
        (𝓝 (ENNReal.ofReal (U * ‖p‖ - ⟪v, p⟫_ℝ))⁻¹) := ae_of_all _ fun v ↦ tendsto_inv_iff.mpr
      (ENNReal.tendsto_ofReal (by
        rw [show (fun n : ℕ ↦ μ + hseq n - ⟪v, p⟫_ℝ) =
          fun (n : ℕ) ↦ (U * ‖p‖ - ⟪v, p⟫_ℝ) + ((n : ℝ) + 1)⁻¹ by
            ext; simp only [hseq, bgkThreshold_apply]; ring]
        simpa using tendsto_const_nhds.add ht_inv))
    have hmul_lim : Tendsto (fun n ↦ ENNReal.ofReal μ * ∫⁻ v, f n v ∂ν) atTop
        (𝓝 (ENNReal.ofReal μ * ∫⁻ v, (ENNReal.ofReal (U * ‖p‖ - ⟪v, p⟫_ℝ))⁻¹ ∂ν)) :=
      ENNReal.Tendsto.const_mul (lintegral_tendsto_of_tendsto_of_monotone hmeas hmono htend)
        (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨N, hN⟩ := ((tendsto_order.mp hmul_lim).1 1 hlt).exists
    have hhN : bgkThreshold U μ p < hseq N := lt_add_of_pos_right _ (by positivity)
    refine ⟨hμ, hU, hν, hsupp, hseq N, hhN, ?_⟩
    rwa [← ofReal_bgkDispersion_eq_lintegral hsupp hhN, ← ENNReal.ofReal_mul hμ.le,
      ENNReal.one_lt_ofReal] at hN
  · rintro ⟨hμ, hU, hν, hsupp, h, hh, hgt⟩
    have h1 := ENNReal.one_lt_ofReal.mpr hgt
    rw [ENNReal.ofReal_mul hμ.le, ofReal_bgkDispersion_eq_lintegral hsupp hh] at h1
    exact ⟨hμ, hU, hν, hsupp, h1.trans_le (mul_le_mul_right (lintegral_mono_ae (ae_of_all _ fun _ ↦
      ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal (by rw [bgkThreshold_apply] at hh; linarith))))
      _)⟩

/-- `h ↦ bgkDispersion ν μ p h` is strictly antitone on `Ioi (bgkThreshold U μ p)`. -/
theorem strictAntiOn_bgkDispersion {ν : Measure E} [IsProbabilityMeasure ν] {μ U : ℝ} {p : E}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) : StrictAntiOn (bgkDispersion ν μ p) (Ioi (bgkThreshold U μ p)) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hint₁ := integrable_bgkDispersion_integrand hsupp hh₁
  have hint₂ := integrable_bgkDispersion_integrand hsupp hh₂
  have h_pos := integral_pos_of_ae_pos (hint₁.sub hint₂) ((ae_denom_pos_of_gt hsupp hh₁).mono
    fun _ hv₁ ↦ sub_pos.mpr (inv_strictAnti₀ (hv₁.2.1.trans_le hv₁.1) (by linarith)))
  change 0 < ∫ v, ((μ + h₁ - ⟪v, p⟫_ℝ)⁻¹ - (μ + h₂ - ⟪v, p⟫_ℝ)⁻¹) ∂ν at h_pos
  rw [integral_sub hint₁ hint₂] at h_pos; simp only [bgkDispersion_apply]; linarith

/-- `h ↦ μ * bgkDispersion ν μ p h` is strictly antitone on `Ioi (bgkThreshold U μ p)`. -/
theorem strictAntiOn_mul_bgkDispersion {ν : Measure E} [IsProbabilityMeasure ν] {μ U : ℝ}
    (hμ : 0 < μ) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (p : E) :
    StrictAntiOn (fun h ↦ μ * bgkDispersion ν μ p h) (Ioi (bgkThreshold U μ p)) :=
  fun _ hh₁ _ hh₂ hlt ↦ mul_lt_mul_of_pos_left (strictAntiOn_bgkDispersion hsupp hh₁ hh₂ hlt) hμ

/-- `h ↦ bgkDispersion ν μ p h` is continuous at every `h > bgkThreshold U μ p`. -/
theorem continuousAt_bgkDispersion {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ} {p : E} {h : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) :
    ContinuousAt (bgkDispersion ν μ p) h := by
  set δ := (h - bgkThreshold U μ p) / 2; have hδ : 0 < δ := half_pos (sub_pos.mpr hh)
  rw [bgkDispersion_def]
  refine continuousAt_of_dominated (bound := fun _ ↦ δ⁻¹) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [Metric.ball_mem_nhds h hδ] with h' _
    exact (measurable_dispDenom μ p h').inv.aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds h hδ] with h' hh'
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hh'
    filter_upwards [hsupp] with v hv
    have hcs := (le_abs_self _).trans
      ((abs_real_inner_le_norm v p).trans (mul_le_mul_of_nonneg_right hv (norm_nonneg p)))
    have hlow : δ < μ + h' - ⟪v, p⟫_ℝ := by
      have : δ = (h - bgkThreshold U μ p) / 2 := rfl; rw [bgkThreshold_apply] at this; linarith
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hδ.trans hlow).le)]; exact inv_anti₀ hδ hlow.le
  · filter_upwards [ae_denom_pos_of_gt hsupp hh] with _ hv
    exact ((continuousAt_const.add continuousAt_id).sub continuousAt_const).inv₀
      (hv.2.1.trans_le hv.1).ne'

/-- `h ↦ bgkDispersion ν μ p h` is continuous on `Ioi (bgkThreshold U μ p)`. -/
theorem continuousOn_bgkDispersion {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ} (p : E)
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) : ContinuousOn (bgkDispersion ν μ p) (Ioi (bgkThreshold U μ p)) :=
  fun _ hh ↦ (continuousAt_bgkDispersion hsupp hh).continuousWithinAt

/-- `h ↦ μ * bgkDispersion ν μ p h` is continuous on `Ioi (bgkThreshold U μ p)`. -/
theorem continuousOn_mul_bgkDispersion {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ} (p : E)
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) :
    ContinuousOn (fun h ↦ μ * bgkDispersion ν μ p h) (Ioi (bgkThreshold U μ p)) :=
  continuousOn_const.mul (continuousOn_bgkDispersion p hsupp)

/-- As `h → ∞`, `bgkDispersion ν μ p h → 0`. -/
theorem tendsto_bgkDispersion_atTop {ν : Measure E} [IsProbabilityMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (p : E) : Tendsto (bgkDispersion ν μ p) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (μ - U * ‖p‖) tendsto_id))
    ((eventually_gt_atTop (bgkThreshold U μ p)).mono fun _ hh ↦ (bgkDispersion_pos hsupp hh).le) ?_
  filter_upwards [eventually_gt_atTop (bgkThreshold U μ p)] with h hh
  have hi := integral_mono_ae (integrable_bgkDispersion_integrand hsupp hh) (integrable_const _)
    ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ inv_anti₀ hv.2.1 hv.1)
  simp only [integral_const, probReal_univ, one_smul, ← bgkDispersion_apply] at hi
  exact hi.trans_eq (congrArg Inv.inv (by dsimp; ring))

/-- As `h → ∞`, `μ * bgkDispersion ν μ p h → 0`. -/
theorem tendsto_mul_bgkDispersion_atTop {ν : Measure E} [IsProbabilityMeasure ν] (μ : ℝ)
    {U : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (p : E) :
    Tendsto (fun h ↦ μ * bgkDispersion ν μ p h) atTop (𝓝 0) := by
  simpa using tendsto_const_nhds.mul (tendsto_bgkDispersion_atTop hsupp p)

end Borel

end Dispersion

/-! ### 2. Implicit BGK effective Hamiltonian `bgkHamiltonian` -/

section Hamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The implicit BGK effective Hamiltonian `bgkHamiltonian ν μ p`, defined as the infimum of
values `h` for which `μ * bgkDispersion ν μ p h ≤ 1` and `μ + h - ⟪v, p⟫_ℝ` is uniformly bounded
away from zero `ν`-almost everywhere. -/
def bgkHamiltonian (ν : Measure E) (μ : ℝ) (p : E) : ℝ :=
  sInf {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ}

/-- Unfolding lemma for `bgkHamiltonian`. -/
theorem bgkHamiltonian_def (ν : Measure E) (μ : ℝ) (p : E) :
    bgkHamiltonian ν μ p =
      sInf {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ} :=
  by rw [bgkHamiltonian]

/-- At `p = 0`, `bgkHamiltonian ν μ 0 = 0` for any probability measure `ν` and `μ > 0`. -/
@[simp, grind =]
theorem bgkHamiltonian_zero (ν : Measure E) [IsProbabilityMeasure ν] {μ : ℝ} (hμ : 0 < μ) :
    bgkHamiltonian ν μ 0 = 0 := by
  rw [bgkHamiltonian_def]
  suffices {h : ℝ | μ * bgkDispersion ν μ 0 h ≤ 1 ∧
      ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, (0 : E)⟫_ℝ} = Ici 0 by rw [this, csInf_Ici]
  ext h; simp only [Set.mem_ofPred_eq, inner_zero_right, sub_zero, bgkDispersion_zero, mem_Ici]
  refine ⟨fun ⟨hle, r, hr, hrv⟩ ↦ ?_, fun h0 ↦ ⟨(div_le_one (by linarith)).mpr (by linarith),
    μ + h, by linarith, ae_of_all _ fun _ ↦ le_rfl⟩⟩
  obtain ⟨_, hv⟩ := hrv.exists; have hpos : 0 < μ + h := hr.trans_le hv
  have hle' := mul_le_mul_of_nonneg_right hle hpos.le
  rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, one_mul] at hle'; linarith

/-- Scaling relation `bgkHamiltonian ν μ p = μ * bgkHamiltonian ν 1 (μ⁻¹ • p)` for `μ > 0`. -/
theorem bgkHamiltonian_eq_mul_one (ν : Measure E) {μ : ℝ} (hμ : 0 < μ) (p : E) :
    bgkHamiltonian ν μ p = μ * bgkHamiltonian ν 1 (μ⁻¹ • p) := by
  rw [bgkHamiltonian_def, bgkHamiltonian_def]
  have hdisp_scale : ∀ h' : ℝ, bgkDispersion ν 1 (μ⁻¹ • p) h' =
      μ * bgkDispersion ν μ p (μ * h') := fun h' ↦ by
    simp only [bgkDispersion_apply, real_inner_smul_right, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
    rw [show μ + μ * h' - ⟪v, p⟫_ℝ = μ * (1 + h' - μ⁻¹ * ⟪v, p⟫_ℝ) by field_simp [hμ.ne'],
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul]
  suffices {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ} =
      μ • {h' : ℝ | 1 * bgkDispersion ν 1 (μ⁻¹ • p) h' ≤ 1 ∧
        ∃ r > 0, ∀ᵐ v ∂ν, r ≤ 1 + h' - ⟪v, μ⁻¹ • p⟫_ℝ} by
    rw [this, Real.sInf_smul_of_nonneg hμ.le, smul_eq_mul]
  ext h; simp only [Set.mem_ofPred_eq, mem_smul_set, smul_eq_mul, one_mul]; constructor
  · rintro ⟨hle, r, hr, hrv⟩
    refine ⟨μ⁻¹ * h, ⟨by rwa [hdisp_scale, ← mul_assoc, mul_inv_cancel₀ hμ.ne', one_mul],
      μ⁻¹ * r, mul_pos (inv_pos.mpr hμ) hr, hrv.mono fun v hv ↦ ?_⟩, by field_simp [hμ.ne']⟩
    rw [real_inner_smul_right]; rw [show 1 + μ⁻¹ * h - μ⁻¹ * ⟪v, p⟫_ℝ = μ⁻¹ * (μ + h - ⟪v, p⟫_ℝ) by
      field_simp [hμ.ne']]; exact mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr hμ.le)
  · rintro ⟨h', ⟨hle, r, hr, hrv⟩, rfl⟩
    refine ⟨by rwa [← hdisp_scale], μ * r, mul_pos hμ hr, hrv.mono fun v hv ↦ ?_⟩
    rw [show μ + μ * h' - ⟪v, p⟫_ℝ = μ * (1 + h' - ⟪v, μ⁻¹ • p⟫_ℝ) by
      rw [real_inner_smul_right]; field_simp [hμ.ne']]
    exact mul_le_mul_of_nonneg_left hv hμ.le

section Borel

variable [BorelSpace E]

private lemma bgkHamiltonianSet_props {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ}.Nonempty ∧
    ∃ h₀ > bgkThreshold U μ p,
      ∀ h ∈ {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ},
        h₀ < h := by
  obtain ⟨hμ, _, _, hsupp, h₀, hh₀, hgt⟩ := hasBGKDispersion_iff_exists_gt.mp hdisp
  refine ⟨?_, h₀, hh₀, fun h ⟨hle, r, hr, hrv⟩ ↦ ?_⟩
  · obtain ⟨H, hH1, hH2⟩ := ((eventually_gt_atTop (bgkThreshold U μ p)).and
      ((tendsto_mul_bgkDispersion_atTop μ hsupp p).eventually (Iic_mem_nhds zero_lt_one))).exists
    exact ⟨H, hH2, μ + H - U * ‖p‖, by rw [bgkThreshold_apply] at hH1; linarith,
      (ae_denom_pos_of_gt hsupp hH1).mono fun _ hv ↦ hv.1⟩
  · by_contra hnot
    have hint_h := Integrable.of_bound (measurable_dispDenom μ p h).inv.aestronglyMeasurable r⁻¹
      (hrv.mono fun _ hv ↦ by
        rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.mpr (hr.trans_le hv).le)]
        exact inv_anti₀ hr hv)
    have hdisp_le : bgkDispersion ν μ p h₀ ≤ bgkDispersion ν μ p h :=
      integral_mono_ae (integrable_bgkDispersion_integrand hsupp hh₀) hint_h
        (hrv.mono fun _ hv ↦ inv_anti₀ (hr.trans_le hv) (by linarith))
    linarith [mul_le_mul_of_nonneg_left hdisp_le hμ.le]

/-- Under `HasBGKDispersion ν μ U p`, the implicit Hamiltonian lies strictly above the threshold
`bgkThreshold U μ p`. -/
theorem bgkThreshold_lt_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) : bgkThreshold U μ p < bgkHamiltonian ν μ p := by
  obtain ⟨hne, h₀, hh₀, hbd⟩ := bgkHamiltonianSet_props hdisp
  exact hh₀.trans_le (le_csInf hne fun h hh ↦ (hbd h hh).le)

/-- Under `HasBGKDispersion ν μ U p`, `bgkHamiltonian ν μ p` solves the implicit dispersion
equation `μ * bgkDispersion ν μ p h = 1`. -/
theorem mul_bgkDispersion_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) : μ * bgkDispersion ν μ p (bgkHamiltonian ν μ p) = 1 := by
  obtain ⟨hne, h₀, _, hh₀⟩ := bgkHamiltonianSet_props hdisp
  have hhstar := bgkThreshold_lt_bgkHamiltonian hdisp; rcases hdisp with ⟨hμ, hU, hν, hsupp, hlt⟩
  set S := {h : ℝ | μ * bgkDispersion ν μ p h ≤ 1 ∧ ∃ r > 0, ∀ᵐ v ∂ν, r ≤ μ + h - ⟪v, p⟫_ℝ}
  have hcont : ContinuousAt (fun h ↦ μ * bgkDispersion ν μ p h) (sInf S) :=
    continuousAt_const.mul (continuousAt_bgkDispersion hsupp hhstar)
  have hbd : BddBelow S := ⟨h₀, fun h hh ↦ (hh₀ h hh).le⟩
  change μ * bgkDispersion ν μ p (sInf S) = 1; apply le_antisymm
  · by_contra hgt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont
      (μ * bgkDispersion ν μ p (sInf S) - 1) (sub_pos.mpr (lt_of_not_ge hgt))
    have hlow : sInf S + δ / 2 ≤ sInf S := le_csInf hne fun h hh ↦ by
      by_contra hnot
      have hball' := hball
        (by rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbd hh))]; linarith)
      rw [Real.dist_eq] at hball'; linarith [(abs_lt.mp hball').1, hh.1]
    linarith
  · by_contra hlt1
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont
      (1 - μ * bgkDispersion ν μ p (sInf S)) (sub_pos.mpr (lt_of_not_ge hlt1))
    set ε := min (δ / 2) ((sInf S - bgkThreshold U μ p) / 2)
    have hε : 0 < ε := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hhstar))
    have hh'_gt : bgkThreshold U μ p < sInf S - ε := by
      have := min_le_right (δ / 2) ((sInf S - bgkThreshold U μ p) / 2); linarith
    have hball' := hball (by
      rw [Real.dist_eq, show (sInf S - ε) - sInf S = -ε by ring, abs_neg, abs_of_pos hε]
      linarith [min_le_left (δ / 2) ((sInf S - bgkThreshold U μ p) / 2)])
    rw [Real.dist_eq] at hball'
    exact absurd (csInf_le hbd ⟨by linarith [(abs_lt.mp hball').2], μ + (sInf S - ε) - U * ‖p‖,
      by rw [bgkThreshold_apply] at hh'_gt; linarith,
      (ae_denom_pos_of_gt hsupp hh'_gt).mono fun _ hv ↦ hv.1⟩) (by linarith)

/-- Any `h > bgkThreshold U μ p` solving `μ * bgkDispersion ν μ p h = 1` witnesses
`HasBGKDispersion ν μ U p`. -/
theorem hasBGKDispersion_of_mul_bgkDispersion_eq {ν : Measure E} [IsProbabilityMeasure ν]
    {μ U : ℝ} {p : E} {h₀ : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U)
    (hh₀ : bgkThreshold U μ p < h₀) (heq : μ * bgkDispersion ν μ p h₀ = 1) :
    HasBGKDispersion ν μ U p := by
  rw [hasBGKDispersion_iff_exists_gt]
  have hmid : (bgkThreshold U μ p + h₀) / 2 ∈ Ioi (bgkThreshold U μ p) := by rw [mem_Ioi]; linarith
  exact ⟨hμ, hU, inferInstance, hsupp, (bgkThreshold U μ p + h₀) / 2, hmid,
    heq ▸ strictAntiOn_mul_bgkDispersion hμ hsupp p hmid hh₀ (by linarith)⟩

/-- Uniqueness of the solution to `μ * bgkDispersion ν μ p h = 1` on `Ioi (bgkThreshold U μ p)`. -/
theorem eq_bgkHamiltonian_of_mul_bgkDispersion_eq {ν : Measure E} [IsProbabilityMeasure ν]
    {μ U : ℝ} {p : E} {h : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U)
    (hh : bgkThreshold U μ p < h) (heq : μ * bgkDispersion ν μ p h = 1) :
    h = bgkHamiltonian ν μ p := by
  have hdisp := hasBGKDispersion_of_mul_bgkDispersion_eq hμ hU hsupp hh heq
  exact (strictAntiOn_mul_bgkDispersion hμ hsupp p).injOn hh
    (bgkThreshold_lt_bgkHamiltonian hdisp) (heq.trans (mul_bgkDispersion_bgkHamiltonian hdisp).symm)

/-- Lower linear growth bound `-U * ‖p‖ ≤ bgkHamiltonian ν μ p`. -/
theorem neg_mul_norm_le_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) : -U * ‖p‖ ≤ bgkHamiltonian ν μ p := by
  have hlt := bgkThreshold_lt_bgkHamiltonian hdisp
  by_cases hcmp : -U * ‖p‖ ≤ bgkThreshold U μ p
  · exact hcmp.trans hlt.le
  · have hh_gt : bgkThreshold U μ p < -U * ‖p‖ := lt_of_not_ge hcmp
    have hdisp' := hdisp; rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
    have hi := integral_mono_ae (integrable_const μ⁻¹)
      (integrable_bgkDispersion_integrand hsupp hh_gt) ((ae_denom_pos_of_gt hsupp hh_gt).mono
        fun _ hv ↦ inv_anti₀ (hv.2.1.trans_le hv.1) (by linarith [hv.2.2]))
    simp only [integral_const, probReal_univ, one_smul, ← bgkDispersion_apply] at hi
    have h1 : μ * bgkDispersion ν μ p (bgkHamiltonian ν μ p) ≤ μ * bgkDispersion ν μ p (-U * ‖p‖) :=
      by rw [mul_bgkDispersion_bgkHamiltonian hdisp', ← mul_inv_cancel₀ hμ.ne']; gcongr
    by_contra hnot
    linarith [strictAntiOn_mul_bgkDispersion hμ hsupp p hlt hh_gt (lt_of_not_ge hnot)]

/-- Upper linear growth bound `bgkHamiltonian ν μ p ≤ U * ‖p‖`. -/
theorem bgkHamiltonian_le_mul_norm {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) : bgkHamiltonian ν μ p ≤ U * ‖p‖ := by
  have hlt := bgkThreshold_lt_bgkHamiltonian hdisp
  have hdisp' := hdisp; rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
  have hh_gt : bgkThreshold U μ p < U * ‖p‖ := by rw [bgkThreshold_apply]; linarith
  have hi := integral_mono_ae (integrable_bgkDispersion_integrand hsupp hh_gt)
    (integrable_const μ⁻¹) ((ae_denom_pos_of_gt hsupp hh_gt).mono fun _ hv ↦
      inv_anti₀ hμ (by linarith [hv.1]))
  simp only [integral_const, probReal_univ, one_smul, ← bgkDispersion_apply] at hi
  have h1 : μ * bgkDispersion ν μ p (U * ‖p‖) ≤ μ * bgkDispersion ν μ p (bgkHamiltonian ν μ p) :=
    by rw [mul_bgkDispersion_bgkHamiltonian hdisp', ← mul_inv_cancel₀ hμ.ne']; gcongr
  by_contra hnot; linarith [strictAntiOn_mul_bgkDispersion hμ hsupp p hh_gt hlt (lt_of_not_ge hnot)]

private lemma ae_inner_eq_of_bgkHamiltonian_eq {ν : Measure E} {μ U c : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (heq : bgkHamiltonian ν μ p = c)
    (hsign : (∀ᵐ v ∂ν, 0 ≤ μ⁻¹ - (μ + c - ⟪v, p⟫_ℝ)⁻¹) ∨
      (∀ᵐ v ∂ν, 0 ≤ (μ + c - ⟪v, p⟫_ℝ)⁻¹ - μ⁻¹)) : ∀ᵐ v ∂ν, ⟪v, p⟫_ℝ = c := by
  have hh_gt : bgkThreshold U μ p < c := heq ▸ bgkThreshold_lt_bgkHamiltonian hdisp
  have hmul := heq ▸ mul_bgkDispersion_bgkHamiltonian hdisp; rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
  have hint := integrable_bgkDispersion_integrand hsupp hh_gt
  have hval : bgkDispersion ν μ p c = μ⁻¹ :=
    mul_left_cancel₀ hμ.ne' (by rw [hmul, mul_inv_cancel₀ hμ.ne'])
  rcases hsign with hpos | hneg
  · have hz : ∫ v, (μ⁻¹ - (μ + c - ⟪v, p⟫_ℝ)⁻¹) ∂ν = 0 := by
      rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul,
        ← bgkDispersion_apply, hval, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hpos ((integrable_const _).sub hint)).mp hz).mono
      fun v hv ↦ by linarith [inv_injective (sub_eq_zero.mp (hv : (_ : ℝ) = 0)).symm]
  · have hz : ∫ v, ((μ + c - ⟪v, p⟫_ℝ)⁻¹ - μ⁻¹) ∂ν = 0 := by
      rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul,
        ← bgkDispersion_apply, hval, sub_self]
    exact ((integral_eq_zero_iff_of_nonneg_ae hneg (hint.sub (integrable_const _))).mp hz).mono
      fun v hv ↦ by linarith [inv_injective (sub_eq_zero.mp (hv : (_ : ℝ) = 0))]

/-- Strict upper linear growth bound `bgkHamiltonian ν μ p < U * ‖p‖` when `ν` is not
concentrated on `{v | ⟪v, p⟫_ℝ = U * ‖p‖}`. -/
theorem bgkHamiltonian_lt_mul_norm {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (hne : ¬ ∀ᵐ v ∂ν, ⟪v, p⟫_ℝ = U * ‖p‖) :
    bgkHamiltonian ν μ p < U * ‖p‖ := by
  refine lt_of_le_of_ne (bgkHamiltonian_le_mul_norm hdisp) fun heq ↦ hne ?_
  have hh_gt : bgkThreshold U μ p < U * ‖p‖ := heq ▸ bgkThreshold_lt_bgkHamiltonian hdisp
  have hdisp' := hdisp; rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
  exact ae_inner_eq_of_bgkHamiltonian_eq hdisp' heq (Or.inl ((ae_denom_pos_of_gt hsupp hh_gt).mono
    fun _ hv ↦ sub_nonneg.mpr (inv_anti₀ hμ (by linarith [hv.1]))))

/-- Strict lower linear growth bound `-U * ‖p‖ < bgkHamiltonian ν μ p` when `ν` is not
concentrated on `{v | ⟪v, p⟫_ℝ = -(U * ‖p‖)}`. -/
theorem neg_mul_norm_lt_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (hne : ¬ ∀ᵐ v ∂ν, ⟪v, p⟫_ℝ = -(U * ‖p‖)) :
    -U * ‖p‖ < bgkHamiltonian ν μ p := by
  refine lt_of_le_of_ne (neg_mul_norm_le_bgkHamiltonian hdisp) fun heq ↦ hne ?_
  have hh_gt : bgkThreshold U μ p < -U * ‖p‖ := heq ▸ bgkThreshold_lt_bgkHamiltonian hdisp
  have hdisp' := hdisp; rcases hdisp with ⟨_, _, _, hsupp, _⟩
  simpa [neg_mul] using ae_inner_eq_of_bgkHamiltonian_eq hdisp' heq.symm
    (Or.inr ((ae_denom_pos_of_gt hsupp hh_gt).mono fun _ hv ↦
      sub_nonneg.mpr (inv_anti₀ (hv.2.1.trans_le hv.1) (by linarith [hv.2.2]))))

/-- Strict two-sided linear growth bound `|bgkHamiltonian ν μ p| < U * ‖p‖`. -/
theorem abs_bgkHamiltonian_lt_mul_norm {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (hne_pos : ¬ ∀ᵐ v ∂ν, ⟪v, p⟫_ℝ = U * ‖p‖)
    (hne_neg : ¬ ∀ᵐ v ∂ν, ⟪v, p⟫_ℝ = -(U * ‖p‖)) :
    |bgkHamiltonian ν μ p| < U * ‖p‖ :=
  abs_lt.mpr ⟨by linarith [neg_mul_norm_lt_bgkHamiltonian hdisp hne_neg],
    bgkHamiltonian_lt_mul_norm hdisp hne_pos⟩

end Borel

end Hamiltonian

/-! ### 3. Convexity of the implicit BGK Hamiltonian -/

section Convexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private lemma inv_convex_comb_le {a b d₁ d₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : (a * d₁ + b * d₂)⁻¹ ≤ a * d₁⁻¹ + b * d₂⁻¹ := by
  have hdenom : 0 < a * d₁ + b * d₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hd₂
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hd₁) (mul_nonneg hb hd₂.le)
  rw [inv_le_iff_one_le_mul₀ hdenom]
  have hsq : 0 ≤ a * b * (d₁ - d₂) ^ 2 * (d₁ * d₂)⁻¹ := by positivity
  have h1 : a ^ 2 + b ^ 2 = 1 - 2 * a * b := by have := congrArg (· ^ 2) hab; linarith
  have hid : (a * d₁⁻¹ + b * d₂⁻¹) * (a * d₁ + b * d₂) - 1 =
      a * b * (d₁ - d₂) ^ 2 * (d₁ * d₂)⁻¹ := by
    field_simp [hd₁.ne', hd₂.ne']
    rw [show (a * d₂ + d₁ * b) * (a * d₁ + b * d₂) - d₁ * d₂ =
      (a ^ 2 + b ^ 2) * (d₁ * d₂) + a * b * (d₁ ^ 2 + d₂ ^ 2) - d₁ * d₂ by ring, h1]; ring
  linarith

/-- On any convex set `K` where `HasBGKDispersion ν μ U` holds pointwise, `bgkHamiltonian ν μ`
is convex. -/
theorem convexOn_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {K : Set E} (hK : Convex ℝ K)
    (hdisp : ∀ p ∈ K, HasBGKDispersion ν μ U p) : ConvexOn ℝ K (bgkHamiltonian ν μ) := by
  refine ⟨hK, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have h1 := hdisp p₁ hp₁; have h2 := hdisp p₂ hp₂
  have h12 := hdisp (a • p₁ + b • p₂) (hK hp₁ hp₂ ha hb hab)
  have hdisp12 := h12; rcases h12 with ⟨hμ, hU, _, hsupp, _⟩
  have hh₁ := bgkThreshold_lt_bgkHamiltonian h1; have hh₂ := bgkThreshold_lt_bgkHamiltonian h2
  set h := a * bgkHamiltonian ν μ p₁ + b * bgkHamiltonian ν μ p₂
  have hh_comb : bgkThreshold U μ (a • p₁ + b • p₂) < h := by
    have hnorm : U * ‖a • p₁ + b • p₂‖ ≤ a * (U * ‖p₁‖) + b * (U * ‖p₂‖) :=
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) hU).trans_eq (by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; ring)
    have hthresh : bgkThreshold U μ (a • p₁ + b • p₂) ≤
        a * bgkThreshold U μ p₁ + b * bgkThreshold U μ p₂ := by
      simp only [bgkThreshold_apply]; nlinarith
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; exact hthresh.trans_lt (by simpa [h] using hh₂)
    · exact hthresh.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hh₁ ha')
        (mul_le_mul_of_nonneg_left hh₂.le hb))
  have h_ae : (fun v ↦ (μ + h - ⟪v, a • p₁ + b • p₂⟫_ℝ)⁻¹) ≤ᵐ[ν]
      ((fun v ↦ a * (μ + bgkHamiltonian ν μ p₁ - ⟪v, p₁⟫_ℝ)⁻¹) +
        fun v ↦ b * (μ + bgkHamiltonian ν μ p₂ - ⟪v, p₂⟫_ℝ)⁻¹) := by
    filter_upwards [ae_denom_pos_of_gt hsupp hh₁, ae_denom_pos_of_gt hsupp hh₂] with v hv₁ hv₂
    change (μ + h - ⟪v, a • p₁ + b • p₂⟫_ℝ)⁻¹ ≤ _ + _
    rw [show μ + h - ⟪v, a • p₁ + b • p₂⟫_ℝ = a * (μ + bgkHamiltonian ν μ p₁ - ⟪v, p₁⟫_ℝ) +
        b * (μ + bgkHamiltonian ν μ p₂ - ⟪v, p₂⟫_ℝ) by
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hμ_ab : (a + b) * μ = μ := by rw [hab, one_mul]
      dsimp [h]; linarith]
    exact inv_convex_comb_le ha hb hab (hv₁.2.1.trans_le hv₁.1) (hv₂.2.1.trans_le hv₂.1)
  have hint₁ := (integrable_bgkDispersion_integrand hsupp hh₁).const_mul a
  have hint₂ := (integrable_bgkDispersion_integrand hsupp hh₂).const_mul b
  have hi : ∫ v, (μ + h - ⟪v, a • p₁ + b • p₂⟫_ℝ)⁻¹ ∂ν ≤
      a * bgkDispersion ν μ p₁ (bgkHamiltonian ν μ p₁) +
        b * bgkDispersion ν μ p₂ (bgkHamiltonian ν μ p₂) :=
    (integral_mono_ae (integrable_bgkDispersion_integrand hsupp hh_comb)
      (hint₁.add hint₂) h_ae).trans_eq (by
        simpa only [Pi.add_apply, integral_const_mul, bgkDispersion_apply] using
          integral_add hint₁ hint₂)
  have hmul : μ * bgkDispersion ν μ (a • p₁ + b • p₂) h ≤
      μ * bgkDispersion ν μ (a • p₁ + b • p₂) (bgkHamiltonian ν μ (a • p₁ + b • p₂)) := by
    rw [mul_bgkDispersion_bgkHamiltonian hdisp12, bgkDispersion_apply]
    refine (mul_le_mul_of_nonneg_left hi hμ.le).trans_eq ?_
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm μ a, mul_comm μ b, mul_assoc a, mul_assoc b,
      mul_bgkDispersion_bgkHamiltonian h1, mul_bgkDispersion_bgkHamiltonian h2]; nlinarith
  by_contra hnot
  linarith [strictAntiOn_mul_bgkDispersion hμ hsupp (a • p₁ + b • p₂) hh_comb
    (bgkThreshold_lt_bgkHamiltonian hdisp12) (lt_of_not_ge (by simpa [smul_eq_mul] using hnot))]

end Convexity

/-! ### 4. Mean velocity, covariance operator, gradient, and Hessian -/

section MomentsAndDerivatives

section MeanAndCov

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The mean velocity `∫ v, v ∂ν` of a velocity measure `ν`. -/
def bgkMeanVel (ν : Measure E) : E := ∫ v, v ∂ν

/-- Unfolding lemma for `bgkMeanVel`. -/
theorem bgkMeanVel_def (ν : Measure E) : bgkMeanVel ν = ∫ v, v ∂ν := by rw [bgkMeanVel]

@[simp, grind =]
theorem bgkMeanVel_zero : bgkMeanVel (0 : Measure E) = 0 := by simp [bgkMeanVel_def]

@[simp, grind =]
theorem bgkMeanVel_dirac [BorelSpace E] [T1Space E] [CompleteSpace E] (v₀ : E) :
    bgkMeanVel (Measure.dirac v₀) = v₀ := by rw [bgkMeanVel_def, integral_dirac (fun v : E ↦ v) v₀]

/-- The centered velocity covariance operator
`w ↦ ∫ v, ⟪v - bgkMeanVel ν, w⟫_ℝ • (v - bgkMeanVel ν) ∂ν`
realized via the Riesz representation of `ProbabilityTheory.covarianceBilin ν`. -/
def bgkCovarianceOp [BorelSpace E] [CompleteSpace E] (ν : Measure E) : E →L[ℝ] E :=
  continuousLinearMapOfBilin (ProbabilityTheory.covarianceBilin ν)

/-- Unfolding lemma for `bgkCovarianceOp`. -/
theorem bgkCovarianceOp_def [BorelSpace E] [CompleteSpace E] (ν : Measure E) :
    bgkCovarianceOp ν = continuousLinearMapOfBilin (ProbabilityTheory.covarianceBilin ν) :=
  by rw [bgkCovarianceOp]

@[simp, grind =]
theorem bgkCovarianceOp_zero [BorelSpace E] [CompleteSpace E] :
    bgkCovarianceOp (0 : Measure E) = 0 := by simp [bgkCovarianceOp_def]

/-- The bilinear form of `bgkCovarianceOp ν` equals `ProbabilityTheory.covarianceBilin ν`. -/
theorem inner_bgkCovarianceOp_eq_covarianceBilin [BorelSpace E] [CompleteSpace E]
    (ν : Measure E) (w z : E) :
    ⟪bgkCovarianceOp ν w, z⟫_ℝ = ProbabilityTheory.covarianceBilin ν w z :=
  continuousLinearMapOfBilin_apply _ w z

/-- Bilinear integral representation of `bgkCovarianceOp ν` under finite second moment. -/
theorem bgkCovarianceOp_inner_apply [BorelSpace E] [CompleteSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] (hν : MemLp id 2 ν) (w z : E) :
    ⟪bgkCovarianceOp ν w, z⟫_ℝ =
      ∫ v, ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, z⟫_ℝ ∂ν := by
  rw [inner_bgkCovarianceOp_eq_covarianceBilin, ProbabilityTheory.covarianceBilin_apply hν]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only; rw [show ν[id] = bgkMeanVel ν from rfl, real_inner_comm w, real_inner_comm z])

/-- Pointwise Bochner-integral formula for `bgkCovarianceOp ν` under finite second moment. -/
theorem bgkCovarianceOp_apply [BorelSpace E] [CompleteSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] (hν : MemLp id 2 ν) (w : E) :
    bgkCovarianceOp ν w = ∫ v, ⟪v - bgkMeanVel ν, w⟫_ℝ • (v - bgkMeanVel ν) ∂ν := by
  refine (unique_continuousLinearMapOfBilin (ProbabilityTheory.covarianceBilin ν) fun z ↦ ?_).symm
  have hmem : MemLp (fun v ↦ v - bgkMeanVel ν) 2 ν := hν.sub (memLp_const _)
  have hint : Integrable (fun v ↦ ⟪v - bgkMeanVel ν, w⟫_ℝ • (v - bgkMeanVel ν)) ν :=
    memLp_one_iff_integrable.mp ((hmem.inner_const w).smul hmem)
  rw [real_inner_comm, ← integral_inner hint, ProbabilityTheory.covarianceBilin_apply hν]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only
    rw [show ν[id] = bgkMeanVel ν from rfl, real_inner_smul_right,
      real_inner_comm (v - bgkMeanVel ν) w])

/-- `bgkCovarianceOp ν` is symmetric on `E`. -/
theorem bgkCovarianceOp_isSymmetric [BorelSpace E] [CompleteSpace E] (ν : Measure E) :
    (bgkCovarianceOp ν : E →ₗ[ℝ] E).IsSymmetric := fun w z ↦ by
  rw [ContinuousLinearMap.coe_coe, inner_bgkCovarianceOp_eq_covarianceBilin,
    ProbabilityTheory.covarianceBilin_comm, real_inner_comm,
    ← inner_bgkCovarianceOp_eq_covarianceBilin]

/-- `bgkCovarianceOp ν` is positive semidefinite. -/
theorem bgkCovarianceOp_inner_self_nonneg [BorelSpace E] [CompleteSpace E] (ν : Measure E)
    (w : E) : 0 ≤ ⟪bgkCovarianceOp ν w, w⟫_ℝ :=
  (inner_bgkCovarianceOp_eq_covarianceBilin ν w w).symm ▸
    ProbabilityTheory.covarianceBilin_self_nonneg w

/-- `0 < ⟪bgkCovarianceOp ν w, w⟫_ℝ` if and only if `v ↦ ⟪v, w⟫_ℝ` is not `ν`-almost everywhere
constant. -/
theorem bgkCovarianceOp_inner_self_pos_iff [BorelSpace E] [CompleteSpace E] {ν : Measure E}
    [IsProbabilityMeasure ν] (hν : MemLp id 2 ν) (w : E) :
    0 < ⟪bgkCovarianceOp ν w, w⟫_ℝ ↔ ¬ ∃ c : ℝ, ∀ᵐ v ∂ν, ⟪v, w⟫_ℝ = c := by
  have hmem : MemLp (fun v ↦ v - bgkMeanVel ν) 2 ν := hν.sub (memLp_const _)
  have hint : Integrable (fun v ↦ ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, w⟫_ℝ) ν :=
    memLp_one_iff_integrable.mp ((hmem.inner_const w).mul (hmem.inner_const w))
  have hnn : 0 ≤ᵐ[ν] fun v ↦ ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, w⟫_ℝ :=
    ae_of_all _ fun _ ↦ mul_self_nonneg _
  rw [bgkCovarianceOp_inner_apply hν w w]
  refine ⟨fun hpos ⟨c, hc⟩ ↦ ?_, fun hne ↦ lt_of_le_of_ne (integral_nonneg_of_ae hnn) fun heq ↦ ?_⟩
  · have hmean : ⟪bgkMeanVel ν, w⟫_ℝ = c := by
      have hi : Integrable (fun v : E ↦ v) ν := hν.integrable one_le_two
      rw [bgkMeanVel_def, real_inner_comm, ← integral_inner hi,
        integral_congr_ae (hc.mono fun v hv ↦ by simpa [real_inner_comm] using hv)]; simp
    have hzero : ∫ v, ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, w⟫_ℝ ∂ν = 0 :=
      integral_eq_zero_of_ae (hc.mono fun v hv ↦ by
        dsimp only [Pi.zero_apply]; rw [inner_sub_left, hv, hmean, sub_self, zero_mul])
    linarith
  · refine hne ⟨⟪bgkMeanVel ν, w⟫_ℝ,
      ((integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq.symm).mono fun v hv ↦ ?_⟩
    have hv' := mul_self_eq_zero.mp hv; rw [inner_sub_left] at hv'; linarith

end MeanAndCov

section Calculus

open ContinuousLinearMap (fst snd inl inr comp_apply coe_fst' coe_snd' inl_apply inr_apply)

private def dispDomain {E : Type*} [SeminormedAddCommGroup E] (μ U : ℝ) : Set (E × ℝ) :=
  {x : E × ℝ | bgkThreshold U μ x.1 < x.2}

private lemma isOpen_dispDomain_set {E : Type*} [SeminormedAddCommGroup E] (μ U : ℝ) :
    IsOpen (dispDomain (E := E) μ U) :=
  isOpen_lt (continuous_const.add (continuous_const.mul continuous_fst.norm)) continuous_snd

section InnerHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def kernelDomain (μ : ℝ) : Set ((E × ℝ) × E) :=
  {z : (E × ℝ) × E | 0 < μ + z.1.2 - ⟪z.2, z.1.1⟫_ℝ}

private lemma isOpen_kernelDomain_set (μ : ℝ) : IsOpen (kernelDomain (E := E) μ) :=
  isOpen_lt continuous_const
    ((continuous_const.add continuous_fst.snd).sub (continuous_snd.inner continuous_fst.fst))

private lemma mem_kernelDomain_of_mem_dispDomain {μ U : ℝ} {x : E × ℝ} (hx : x ∈ dispDomain μ U)
    (v : closedBall (0 : E) U) : (x, v.1) ∈ kernelDomain μ := by
  have hcs := (le_abs_self _).trans ((abs_real_inner_le_norm v.1 x.1).trans
    (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp v.2) (norm_nonneg x.1)))
  have hx' : -μ + U * ‖x.1‖ < x.2 := by simpa [dispDomain, bgkThreshold_apply] using hx
  change 0 < μ + x.2 - ⟪v.1, x.1⟫_ℝ; linarith

private lemma contDiffOn_denom_inv (μ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : (E × ℝ) × E ↦ (μ + z.1.2 - ⟪z.2, z.1.1⟫_ℝ)⁻¹) (kernelDomain μ) :=
  ((contDiff_const.add contDiff_fst.snd).sub
    (contDiff_snd.inner ℝ contDiff_fst.fst)).contDiffOn.inv fun _ hz ↦ ne_of_gt hz

private lemma contDiffOn_denom_negTwo (μ : ℝ) :
    ContDiffOn ℝ ∞ (fun z : (E × ℝ) × E ↦ (μ + z.1.2 - ⟪z.2, z.1.1⟫_ℝ) ^ (-2 : ℤ))
      (kernelDomain μ) :=
  ((contDiffOn_denom_inv (E := E) μ).pow 2).congr fun _ _ ↦ by rw [zpow_neg, zpow_ofNat, inv_pow]

private lemma hasFDerivAt_denom_linear {μ : ℝ} (x : E × ℝ) (v : E) :
    HasFDerivAt (fun y : E × ℝ ↦ μ + y.2 - ⟪v, y.1⟫_ℝ)
      (snd ℝ E ℝ - innerSL ℝ v ∘L fst ℝ E ℝ) x :=
  (hasFDerivAt_snd.const_add μ).sub ((innerSL ℝ v).hasFDerivAt.comp x hasFDerivAt_fst)

private lemma hasFDerivAt_denom_inv {μ : ℝ} {x : E × ℝ} {v : E} (hx : (x, v) ∈ kernelDomain μ) :
    HasFDerivAt (fun y : E × ℝ ↦ (μ + y.2 - ⟪v, y.1⟫_ℝ)⁻¹)
      ((μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-2 : ℤ) • (innerSL ℝ v ∘L fst ℝ E ℝ - snd ℝ E ℝ)) x :=
  ((hasFDerivAt_inv (ne_of_gt hx)).comp x (hasFDerivAt_denom_linear x v)).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp [zpow_neg]; ring)

private lemma hasFDerivAt_denom_negTwo {μ : ℝ} {x : E × ℝ} {v : E}
    (hx : (x, v) ∈ kernelDomain μ) :
    HasFDerivAt (fun y : E × ℝ ↦ (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ))
      ((2 * (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-3 : ℤ)) •
        (innerSL ℝ v ∘L fst ℝ E ℝ - snd ℝ E ℝ)) x := by
  refine ((hasDerivAt_zpow (-2 : ℤ) (μ + x.2 - ⟪v, x.1⟫_ℝ)
    (Or.inl (ne_of_gt hx))).comp_hasFDerivAt x (hasFDerivAt_denom_linear x v)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ ?_)
  simp [show (-2 - 1 : ℤ) = -3 by norm_num]; ring

private lemma hasFDerivAt_denom_negTwo_inner {μ : ℝ} {x : E × ℝ} {v : E} (z₀ : E)
    (hx : (x, v) ∈ kernelDomain μ) :
    HasFDerivAt (fun y : E × ℝ ↦ (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ) * ⟪v, z₀⟫_ℝ)
      ((2 * (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-3 : ℤ) * ⟪v, z₀⟫_ℝ) •
        (innerSL ℝ v ∘L fst ℝ E ℝ - snd ℝ E ℝ)) x :=
  ((hasFDerivAt_denom_negTwo hx).mul_const ⟪v, z₀⟫_ℝ).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ by simp; ring)

end InnerHelpers

private lemma integral_closedBall_eq {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] {ν : Measure E} {U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (f : E → G) :
    ∫ v, f v ∂ν = ∫ v : closedBall (0 : E) U, f v.1 ∂(ν.comap Subtype.val) := by
  rw [integral_subtype_comap measurableSet_closedBall f,
    Measure.restrict_eq_self_of_ae_mem (hsupp.mono fun _ hv ↦ mem_closedBall_zero_iff.mpr hv)]

private lemma isFiniteMeasure_comap_closedBall {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] (U : ℝ) :
    IsFiniteMeasure (ν.comap (Subtype.val : closedBall (0 : E) U → E)) :=
  ⟨by rw [(MeasurableEmbedding.subtype_coe measurableSet_closedBall).comap_apply, Set.image_univ,
    Subtype.range_coe]; exact measure_lt_top ν _⟩

private lemma integrable_bounded_mul {E : Type*} [MeasurableSpace E] {ν : Measure E}
    {φ ψ : E → ℝ} (hφ : Integrable φ ν) (hψ : AEStronglyMeasurable ψ ν)
    {B : ℝ} (hb : ∀ᵐ v ∂ν, |ψ v| ≤ B) : Integrable (fun v ↦ φ v * ψ v) ν :=
  hφ.mul_bdd hψ (hb.mono fun _ hv ↦ by rwa [Real.norm_eq_abs])

private lemma integrable_denom_zpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ} {p : E}
    {h : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) (k : ℕ) :
    Integrable (fun v ↦ (μ + h - ⟪v, p⟫_ℝ) ^ (-(k : ℤ))) ν := by
  set δ := μ + h - U * ‖p‖; have hδ : 0 < δ := by rw [bgkThreshold_apply] at hh; linarith
  have hm : AEStronglyMeasurable (fun v : E ↦ (μ + h - ⟪v, p⟫_ℝ) ^ (-(k : ℤ))) ν := by
    rw [show (fun v : E ↦ (μ + h - ⟪v, p⟫_ℝ) ^ (-(k : ℤ))) =
      fun v ↦ ((μ + h - ⟪v, p⟫_ℝ) ^ k)⁻¹ by ext; rw [zpow_neg, zpow_natCast]]
    exact ((measurable_dispDenom μ p h).pow_const k).inv.aestronglyMeasurable
  refine Integrable.of_bound hm (δ ^ k)⁻¹ ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ ?_)
  rw [Real.norm_of_nonneg (zpow_nonneg (hδ.trans_le hv.1).le _), zpow_neg, zpow_natCast]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · exact inv_anti₀ (pow_pos hδ k) (pow_le_pow_left₀ hδ.le hv.1 k)

private lemma integrable_denom_negThree_mul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsFiniteMeasure ν]
    {μ U : ℝ} {p : E} {h : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h)
    (g w z : E) :
    Integrable (fun v ↦ (μ + h - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * ⟪v - g, w⟫_ℝ * ⟪v - g, z⟫_ℝ) ν := by
  have hb : ∀ u : E, ∀ᵐ v ∂ν, |⟪v - g, u⟫_ℝ| ≤ (max U 0 + ‖g‖) * ‖u‖ := fun u ↦
    hsupp.mono fun v hvu ↦ (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le v g).trans (add_le_add (hvu.trans (le_max_left U 0)) le_rfl)) (norm_nonneg u))
  exact integrable_bounded_mul
    (integrable_bounded_mul (integrable_denom_zpow hsupp hh 3)
      ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable (hb w))
    ((continuous_id.sub continuous_const).inner continuous_const).aestronglyMeasurable (hb z)

private lemma integral_denom_negTwo_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ν : Measure E} [IsProbabilityMeasure ν] {μ U : ℝ}
    {p : E} {h : ℝ} (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) (hh : bgkThreshold U μ p < h) :
    0 < ∫ v, (μ + h - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν :=
  integral_pos_of_ae_pos (integrable_denom_zpow hsupp hh 2)
    ((ae_denom_pos_of_gt hsupp hh).mono fun _ hv ↦ zpow_pos (hv.2.1.trans_le hv.1) _)

private def weightedSliceCLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] (ν : Measure E) (φ : E → ℝ) : E × ℝ →L[ℝ] ℝ :=
  innerSL ℝ (∫ v, φ v • v ∂ν) ∘L fst ℝ E ℝ - (∫ v, φ v ∂ν) • snd ℝ E ℝ

private lemma weightedSliceCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] {ν : Measure E} {φ : E → ℝ}
    (hvec : Integrable (fun v ↦ φ v • v) ν) (hsc : Integrable φ ν) (d : E × ℝ) :
    weightedSliceCLM ν φ d = ∫ v, φ v * (⟪v, d.1⟫_ℝ - d.2) ∂ν := by
  have h1 : ⟪∫ v, φ v • v ∂ν, d.1⟫_ℝ = ∫ v, φ v * ⟪v, d.1⟫_ℝ ∂ν := by
    rw [real_inner_comm d.1, ← integral_inner hvec]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      change ⟪d.1, φ v • v⟫_ℝ = φ v * ⟪v, d.1⟫_ℝ; rw [real_inner_smul_right, real_inner_comm v d.1])
  simp only [weightedSliceCLM, sub_apply, comp_apply, coe_fst', coe_snd', innerSL_apply_apply,
    smul_apply, smul_eq_mul, h1, ← integral_mul_const d.2]
  rw [← integral_sub
    ((hvec.inner_const d.1).congr (ae_of_all _ fun v ↦ real_inner_smul_left v d.1 (φ v)))
    (hsc.mul_const d.2)]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_smul_vel {ν : Measure E} {U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {φ : E → ℝ} (hφ : Integrable φ ν) :
    Integrable (fun v ↦ φ v • v) ν :=
  hφ.smul_bdd (max U 0) measurable_id.aestronglyMeasurable
    (hsupp.mono fun _ hvu ↦ hvu.trans (le_max_left U 0))

private lemma hasFDerivAt_closedBall_slice {ν : Measure E} [IsFiniteMeasure ν] {U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {W : Set ((E × ℝ) × E)} (hW : IsOpen W)
    {F : (E × ℝ) × E → ℝ} {φ : E → ℝ} (hφ : Integrable φ ν)
    (hF : ContDiffOn ℝ 1 F W) {x : E × ℝ} (hx : ∀ v : closedBall (0 : E) U, (x, v.1) ∈ W)
    (hD : ∀ v : closedBall (0 : E) U, HasFDerivAt (fun y ↦ F (y, v.1))
      (φ v.1 • (innerSL ℝ v.1 ∘L fst ℝ E ℝ - snd ℝ E ℝ)) x) :
    HasFDerivAt (fun y : E × ℝ ↦ ∫ v, F (y, v) ∂ν) (weightedSliceCLM ν φ) x := by
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) U)
  have := isFiniteMeasure_comap_closedBall (ν := ν) U
  have hd := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (g := fun _ ↦ (1 : ℝ))
    (μ := ν.comap (Subtype.val : closedBall (0 : E) U → E))
    (integrable_const 1) continuous_subtype_val hW hF hx
  rw [show (fun y : E × ℝ ↦ ∫ v, F (y, v) ∂ν) = fun y ↦ ∫ v : closedBall (0 : E) U,
      (1 : ℝ) • F (y, v.1) ∂(ν.comap Subtype.val) by
    ext y; simp only [integral_closedBall_eq hsupp, one_smul]]
  have hFp : ContDiffOn ℝ ((0 : WithTop ℕ∞) + 1) F W := by simpa using hF
  have hint_clm := TauCeti.integrable_smul_of_continuousOn
    (μ := ν.comap (Subtype.val : closedBall (0 : E) U → E)) (integrable_const (1 : ℝ))
    continuous_subtype_val (hFp.fderiv_partial_of_isOpen hW).continuousOn hx
  refine hd.congr_fderiv (ContinuousLinearMap.ext fun d ↦ ?_)
  rw [ContinuousLinearMap.integral_apply hint_clm,
    weightedSliceCLM_apply (integrable_smul_vel hsupp hφ) hφ d, integral_closedBall_eq hsupp]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by simp [(hD v).fderiv])

private lemma contDiffOn_bgkDispersion_prod {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) :
    ContDiffOn ℝ ∞ (fun x : E × ℝ ↦ bgkDispersion ν μ x.1 x.2) (dispDomain μ U) := by
  have := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : E) U)
  have := isFiniteMeasure_comap_closedBall (ν := ν) U
  exact (TauCeti.contDiffOn_integral_smul_of_contDiffOn (n := (⊤ : ℕ∞)) (g := fun _ ↦ (1 : ℝ))
    (μ := ν.comap (Subtype.val : closedBall (0 : E) U → E)) (integrable_const 1)
    continuous_subtype_val (isOpen_kernelDomain_set μ) (contDiffOn_denom_inv μ)
    (U := dispDomain μ U) fun _ hx v ↦ mem_kernelDomain_of_mem_dispDomain hx v).congr
    fun _ _ ↦ by simp only [bgkDispersion_apply, integral_closedBall_eq hsupp, one_smul]

private def zpowDerivCLM (ν : Measure E) (μ : ℝ) (k : ℕ) (x : E × ℝ) : E × ℝ →L[ℝ] ℝ :=
  weightedSliceCLM ν fun v ↦ (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-(k : ℤ))

private lemma zpowDerivCLM_apply {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {x : E × ℝ} (hx : x ∈ dispDomain μ U) (k : ℕ) (d : E × ℝ) :
    zpowDerivCLM ν μ k x d =
      ∫ v, (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-(k : ℤ)) * (⟪v, d.1⟫_ℝ - d.2) ∂ν :=
  weightedSliceCLM_apply (integrable_smul_vel hsupp (integrable_denom_zpow hsupp hx k))
    (integrable_denom_zpow hsupp hx k) d

private lemma hasFDerivAt_bgkDispersion_prod {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {x : E × ℝ} (hx : x ∈ dispDomain μ U) :
    HasFDerivAt (fun y : E × ℝ ↦ bgkDispersion ν μ y.1 y.2) (zpowDerivCLM ν μ 2 x) x :=
  (hasFDerivAt_closedBall_slice hsupp (isOpen_kernelDomain_set μ)
    (integrable_denom_zpow hsupp hx 2) ((contDiffOn_denom_inv μ).of_le (by simp))
    (fun v ↦ mem_kernelDomain_of_mem_dispDomain hx v)
    fun v ↦ hasFDerivAt_denom_inv (mem_kernelDomain_of_mem_dispDomain hx v)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ bgkDispersion_apply ν μ y.1 y.2)

private lemma hasFDerivAt_dispG_prod {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {p₀ : E} {h₀ : ℝ} (hh₀ : (p₀, h₀) ∈ dispDomain μ U) :
    HasFDerivAt (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
      (μ • zpowDerivCLM ν μ 2 (p₀, h₀)) (p₀, h₀) :=
  (((hasFDerivAt_bgkDispersion_prod hsupp hh₀).const_mul μ).sub_const 1).congr_fderiv
    (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma dispG_inr_apply {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {p₀ : E} {h₀ : ℝ} (hh₀ : (p₀, h₀) ∈ dispDomain μ U) (dh : ℝ) :
    fderiv ℝ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1) (p₀, h₀) (inr ℝ E ℝ dh) =
      (-μ * ∫ v, (μ + h₀ - ⟪v, p₀⟫_ℝ) ^ (-2 : ℤ) ∂ν) * dh := by
  rw [(hasFDerivAt_dispG_prod hsupp hh₀).fderiv, smul_apply, inr_apply,
    zpowDerivCLM_apply hsupp hh₀ 2, smul_eq_mul]
  simp only [Nat.cast_ofNat, inner_zero_right, zero_sub, mul_neg, integral_neg, integral_mul_const]
  ring

private lemma bgkImplicitSetup {ν : Measure E} {μ U : ℝ} {p₀ : E}
    (hdisp : HasBGKDispersion ν μ U p₀) :
    ∃ (hG_cd : ContDiffAt ℝ ∞ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
        (p₀, bgkHamiltonian ν μ p₀))
      (hinv : (fderiv ℝ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
        (p₀, bgkHamiltonian ν μ p₀) ∘L inr ℝ E ℝ).IsInvertible),
      (∀ᶠ p in 𝓝 p₀, (p, hG_cd.implicitFunction (by simp) hinv p) ∈ dispDomain μ U) ∧
      (∀ᶠ p in 𝓝 p₀,
        μ * bgkDispersion ν μ p (hG_cd.implicitFunction (by simp) hinv p) = 1) := by
  have hdisp₀ := hdisp; rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
  set h₀ := bgkHamiltonian ν μ p₀; set G : E × ℝ → ℝ := fun x ↦ μ * bgkDispersion ν μ x.1 x.2 - 1
  have hh₀ : (p₀, h₀) ∈ dispDomain μ U := bgkThreshold_lt_bgkHamiltonian hdisp₀
  have hG_cd : ContDiffAt ℝ ∞ G (p₀, h₀) :=
    (contDiffAt_const.mul ((contDiffOn_bgkDispersion_prod hsupp).contDiffAt
      ((isOpen_dispDomain_set μ U).mem_nhds hh₀))).sub contDiffAt_const
  set I₂ := ∫ v, (μ + h₀ - ⟪v, p₀⟫_ℝ) ^ (-2 : ℤ) ∂ν
  have hne : -μ * I₂ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hμ.ne') (integral_denom_negTwo_pos hsupp hh₀).ne'
  have hinr : ∀ dh, (fderiv ℝ G (p₀, h₀) ∘L inr ℝ E ℝ) dh = (-μ * I₂) * dh := fun dh ↦ by
    dsimp only [G]; rw [comp_apply, dispG_inr_apply hsupp hh₀]
  have hinv : (fderiv ℝ G (p₀, h₀) ∘L inr ℝ E ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.equivOfInverse (fderiv ℝ G (p₀, h₀) ∘L inr ℝ E ℝ)
      ((-μ * I₂)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (fun dh ↦ by
        simp only [hinr, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        exact inv_mul_cancel_left₀ hne dh)
      (fun dh ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hinr]
        exact mul_inv_cancel_left₀ hne dh), rfl⟩
  let ψ := hG_cd.implicitFunction (by simp) hinv
  refine ⟨hG_cd, hinv, (continuousAt_id.prodMk
      (hG_cd.contDiffAt_implicitFunction (by simp) hinv).continuousAt).preimage_mem_nhds
      (by simpa [ψ, hG_cd.implicitFunction_apply_self (by simp) hinv] using
        (isOpen_dispDomain_set μ U).mem_nhds hh₀),
    (hG_cd.eventually_apply_implicitFunction (by simp) hinv).mono fun _ hp ↦ sub_eq_zero.mp ?_⟩
  simpa only [G, h₀, mul_bgkDispersion_bgkHamiltonian hdisp₀, sub_self] using hp

/-- The set `{p : E | HasBGKDispersion ν μ U p}` is open in `E`. -/
theorem isOpen_hasBGKDispersion (ν : Measure E) (μ U : ℝ) :
    IsOpen {p : E | HasBGKDispersion ν μ U p} := by
  rw [isOpen_iff_mem_nhds]; intro p₀ hp₀
  obtain ⟨_, _, hdom, heq⟩ := bgkImplicitSetup hp₀; rcases hp₀ with ⟨hμ, hU, _, hsupp, _⟩
  filter_upwards [hdom, heq] with p hp_dom hp_eq
  exact hasBGKDispersion_of_mul_bgkDispersion_eq hμ hU hsupp hp_dom hp_eq

private lemma bgkHamiltonian_eventuallyEq_implicit {ν : Measure E} {μ U : ℝ} {p₀ : E}
    (hdisp : HasBGKDispersion ν μ U p₀) :
    ∃ (hG_cd : ContDiffAt ℝ ∞ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
        (p₀, bgkHamiltonian ν μ p₀))
      (hinv : (fderiv ℝ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
        (p₀, bgkHamiltonian ν μ p₀) ∘L inr ℝ E ℝ).IsInvertible),
      bgkHamiltonian ν μ =ᶠ[𝓝 p₀] hG_cd.implicitFunction (by simp) hinv := by
  obtain ⟨hG_cd, hinv, hdom, heq⟩ := bgkImplicitSetup hdisp; rcases hdisp with ⟨hμ, hU, _, hsupp, _⟩
  exact ⟨hG_cd, hinv, (hdom.and heq).mono fun _ ⟨hd, he⟩ ↦
    (eq_bgkHamiltonian_of_mul_bgkDispersion_eq hμ hU hsupp hd he).symm⟩

/-- `bgkHamiltonian ν μ` is smooth (`C^∞`) at every `p` where `HasBGKDispersion ν μ U p` holds. -/
theorem contDiffAt_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) : ContDiffAt ℝ ∞ (bgkHamiltonian ν μ) p := by
  obtain ⟨hG_cd, hinv, hev⟩ := bgkHamiltonian_eventuallyEq_implicit hdisp
  exact (hG_cd.contDiffAt_implicitFunction (by simp) hinv).congr_of_eventuallyEq hev

/-- Exact gradient formula for `bgkHamiltonian ν μ` at any `p` satisfying
`HasBGKDispersion ν μ U p`. -/
theorem hasGradientAt_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    HasGradientAt (bgkHamiltonian ν μ)
      ((∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν)⁻¹ •
        ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) • v ∂ν) p := by
  obtain ⟨hG_cd, hinv, hev⟩ := bgkHamiltonian_eventuallyEq_implicit hdisp
  have hh₀ : (p, bgkHamiltonian ν μ p) ∈ dispDomain μ U := bgkThreshold_lt_bgkHamiltonian hdisp
  rcases hdisp with ⟨hμ, _, _, hsupp, _⟩
  set h₀ := bgkHamiltonian ν μ p; set I₂ := ∫ v, (μ + h₀ - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν
  have hI₂ : 0 < I₂ := integral_denom_negTwo_pos hsupp hh₀
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (((hG_cd.hasStrictFDerivAt_implicitFunction (by simp) hinv).hasFDerivAt)
    |>.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
  simp only [toDual_apply_apply, real_inner_smul_left, comp_apply, neg_apply, inl_apply]
  have h_inl : fderiv ℝ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1) (p, h₀) (w, 0) =
      μ * ⟪∫ v, (μ + h₀ - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) • v ∂ν, w⟫_ℝ := by
    rw [(hasFDerivAt_dispG_prod hsupp hh₀).fderiv, smul_apply, smul_eq_mul]
    simp [zpowDerivCLM, weightedSliceCLM]
  have h_inr_inv : ∀ y : ℝ,
      (fderiv ℝ (fun x : E × ℝ ↦ μ * bgkDispersion ν μ x.1 x.2 - 1)
        (p, h₀) ∘L inr ℝ E ℝ).inverse y = (-μ * I₂)⁻¹ * y := fun y ↦ by
    rw [hinv.inverse_apply_eq, comp_apply, dispG_inr_apply hsupp hh₀]
    exact (mul_inv_cancel_left₀ (mul_ne_zero (neg_ne_zero.mpr hμ.ne') hI₂.ne') y).symm
  rw [h_inl, h_inr_inv]; field_simp [hμ.ne', hI₂.ne']

/-- Fréchet derivative of `bgkHamiltonian ν μ` at `p` under `HasBGKDispersion ν μ U p`. -/
theorem hasFDerivAt_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    HasFDerivAt (bgkHamiltonian ν μ)
      ((toDual ℝ E) ((∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν)⁻¹ •
        ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) • v ∂ν)) p :=
  hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_bgkHamiltonian hdisp)

/-- Exact first-derivative identity:
`(∫ v, (μ + H p - ⟪v, p⟫)⁻² ∂ν) • ∇H(p) = ∫ v, (μ + H p - ⟪v, p⟫)⁻² • v ∂ν`. -/
theorem smul_gradient_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    (∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν) •
        gradient (bgkHamiltonian ν μ) p =
      ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) • v ∂ν := by
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp
  rw [(hasGradientAt_bgkHamiltonian hdisp).gradient, smul_smul]
  rcases hdisp with ⟨_, _, _, hsupp, _⟩
  rw [mul_inv_cancel₀ (integral_denom_negTwo_pos hsupp hh₀).ne', one_smul]

/-- At `p = 0`, the gradient of `bgkHamiltonian ν μ` equals the mean velocity `bgkMeanVel ν`. -/
theorem gradient_bgkHamiltonian_zero {ν : Measure E} {μ U : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U)
    (hν : IsProbabilityMeasure ν) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) :
    gradient (bgkHamiltonian ν μ) 0 = bgkMeanVel ν := by
  rw [(hasGradientAt_bgkHamiltonian (hasBGKDispersion_zero hμ hU hν hsupp)).gradient,
    bgkHamiltonian_zero ν hμ]
  simp only [add_zero, inner_zero_right, sub_zero, integral_const, probReal_univ, one_smul]
  rw [integral_smul, smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ hμ.ne'), one_smul, bgkMeanVel_def]

private lemma hasFDerivAt_negTwo_prod {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {x : E × ℝ} (hx : x ∈ dispDomain μ U) :
    HasFDerivAt (fun y : E × ℝ ↦ ∫ v, (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ) ∂ν)
      (weightedSliceCLM ν fun v ↦ 2 * (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-3 : ℤ)) x :=
  hasFDerivAt_closedBall_slice hsupp (isOpen_kernelDomain_set μ)
    ((integrable_denom_zpow hsupp hx 3).const_mul 2) ((contDiffOn_denom_negTwo μ).of_le (by simp))
    (fun v ↦ mem_kernelDomain_of_mem_dispDomain hx v)
    fun v ↦ hasFDerivAt_denom_negTwo (mem_kernelDomain_of_mem_dispDomain hx v)

private lemma hasFDerivAt_negTwo_inner_prod {ν : Measure E} [IsFiniteMeasure ν] {μ U : ℝ}
    (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) {x : E × ℝ} (hx : x ∈ dispDomain μ U) (z : E) :
    HasFDerivAt (fun y : E × ℝ ↦ ∫ v, (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ) * ⟪v, z⟫_ℝ ∂ν)
      (weightedSliceCLM ν fun v ↦ 2 * (μ + x.2 - ⟪v, x.1⟫_ℝ) ^ (-3 : ℤ) * ⟪v, z⟫_ℝ) x :=
  hasFDerivAt_closedBall_slice hsupp (isOpen_kernelDomain_set μ)
    (integrable_bounded_mul ((integrable_denom_zpow hsupp hx 3).const_mul 2)
      (continuous_id.inner continuous_const).aestronglyMeasurable
      (hsupp.mono fun v hvu ↦ (abs_real_inner_le_norm v z).trans
        (mul_le_mul_of_nonneg_right (hvu.trans (le_max_left U 0)) (norm_nonneg z))))
    (((contDiffOn_denom_negTwo μ).mul (contDiff_snd.inner ℝ contDiff_const).contDiffOn).of_le
      (by simp)) (fun v ↦ mem_kernelDomain_of_mem_dispDomain hx v)
    fun v ↦ hasFDerivAt_denom_negTwo_inner z (mem_kernelDomain_of_mem_dispDomain hx v)

private lemma hasFDerivAt_bgkHamiltonian_grad {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    HasFDerivAt (bgkHamiltonian ν μ) (toDual ℝ E (gradient (bgkHamiltonian ν μ) p)) p := by
  rw [← hasGradientAt_iff_hasFDerivAt]
  simpa only [(hasGradientAt_bgkHamiltonian hdisp).gradient] using
    hasGradientAt_bgkHamiltonian hdisp

private lemma hasFDerivAt_I2_comp {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) :
    HasFDerivAt (fun q ↦ ∫ v, (μ + bgkHamiltonian ν μ q - ⟪v, q⟫_ℝ) ^ (-2 : ℤ) ∂ν)
      ((weightedSliceCLM ν fun v ↦ 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ)) ∘L
        ((ContinuousLinearMap.id ℝ E).prod (toDual ℝ E (gradient (bgkHamiltonian ν μ) p)))) p := by
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp; have hH := hasFDerivAt_bgkHamiltonian_grad hdisp
  rcases hdisp with ⟨_, _, _, hsupp, _⟩
  exact (HasFDerivAt.comp (g := fun y : E × ℝ ↦ ∫ v, (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ) ∂ν)
    (f := fun q : E ↦ (q, bgkHamiltonian ν μ q)) p (hasFDerivAt_negTwo_prod hsupp hh₀)
    ((hasFDerivAt_id p).prodMk hH)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma hasFDerivAt_I2_inner_comp {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (z : E) :
    HasFDerivAt
      (fun q ↦ (∫ v, (μ + bgkHamiltonian ν μ q - ⟪v, q⟫_ℝ) ^ (-2 : ℤ) ∂ν) *
        ⟪gradient (bgkHamiltonian ν μ) q, z⟫_ℝ)
      ((weightedSliceCLM ν
        fun v ↦ 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * ⟪v, z⟫_ℝ) ∘L
        ((ContinuousLinearMap.id ℝ E).prod (toDual ℝ E (gradient (bgkHamiltonian ν μ) p)))) p := by
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp; have hH := hasFDerivAt_bgkHamiltonian_grad hdisp
  have hmem_nhds := (isOpen_hasBGKDispersion ν μ U).mem_nhds hdisp
  rcases hdisp with ⟨_, _, _, hsupp, _⟩
  refine ((HasFDerivAt.comp
      (g := fun y : E × ℝ ↦ ∫ v, (μ + y.2 - ⟪v, y.1⟫_ℝ) ^ (-2 : ℤ) * ⟪v, z⟫_ℝ ∂ν)
      (f := fun q : E ↦ (q, bgkHamiltonian ν μ q)) p (hasFDerivAt_negTwo_inner_prod hsupp hh₀ z)
      ((hasFDerivAt_id p).prodMk hH)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ rfl)).congr_of_eventuallyEq ?_
  filter_upwards [hmem_nhds] with q hq
  have hsmul := congrArg (fun u ↦ ⟪u, z⟫_ℝ) (smul_gradient_bgkHamiltonian hq)
  have hint_q : Integrable (fun v ↦ (μ + bgkHamiltonian ν μ q - ⟪v, q⟫_ℝ) ^ (-2 : ℤ) • v) ν :=
    integrable_smul_vel hsupp (integrable_denom_zpow hsupp (bgkThreshold_lt_bgkHamiltonian hq) 2)
  dsimp only [Function.comp_apply]; simp only [real_inner_smul_left] at hsmul
  rw [hsmul, real_inner_comm z, ← integral_inner hint_q]
  exact integral_congr_ae (ae_of_all _ fun v ↦ by
    dsimp only; rw [real_inner_smul_right, real_inner_comm v z])

/-- Exact Hessian bilinear form identity for `bgkHamiltonian ν μ` at any `p` satisfying
`HasBGKDispersion ν μ U p`:
`⟪fderiv ℝ (∇H) p w, z⟫ = 2 * (∫ (μ + H p - ⟪v, p⟫)⁻² ∂ν)⁻¹ *`
`∫ (μ + H p - ⟪v, p⟫)⁻³ * ⟪v - ∇H(p), w⟫ * ⟪v - ∇H(p), z⟫ ∂ν`. -/
theorem inner_fderiv_gradient_bgkHamiltonian {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (w z : E) :
    ⟪fderiv ℝ (gradient (bgkHamiltonian ν μ)) p w, z⟫_ℝ =
      2 * (∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν)⁻¹ *
        ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
          ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ *
          ⟪v - gradient (bgkHamiltonian ν μ) p, z⟫_ℝ ∂ν := by
  have hgrad_diff := ((contDiffAt_bgkHamiltonian hdisp).gradient_right (m := 1)
    (by simp)).differentiableAt one_ne_zero
  have h_in : HasFDerivAt (fun q ↦ ⟪gradient (bgkHamiltonian ν μ) q, z⟫_ℝ)
      ((innerSL ℝ z) ∘L fderiv ℝ (gradient (bgkHamiltonian ν μ)) p) p :=
    ((innerSL ℝ z).hasFDerivAt.comp p hgrad_diff.hasFDerivAt).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hu := ContinuousLinearMap.ext_iff.mp
    (((hasFDerivAt_I2_comp hdisp).mul h_in).unique (hasFDerivAt_I2_inner_comp hdisp z)) w
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp; rcases hdisp with ⟨_, _, _, hsupp, _⟩
  have hφ1 : Integrable (fun v ↦ 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ)) ν :=
    (integrable_denom_zpow hsupp hh₀ 3).const_mul 2
  have hφ2 : Integrable
      (fun v ↦ 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * ⟪v, z⟫_ℝ) ν :=
    integrable_bounded_mul hφ1 (continuous_id.inner continuous_const).aestronglyMeasurable
      (hsupp.mono fun v hvu ↦ (abs_real_inner_le_norm v z).trans
        (mul_le_mul_of_nonneg_right (hvu.trans (le_max_left U 0)) (norm_nonneg z)))
  simp only [add_apply, smul_apply, comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, toDual_apply_apply, innerSL_apply_apply, smul_eq_mul,
    weightedSliceCLM_apply (integrable_smul_vel hsupp hφ1) hφ1,
    weightedSliceCLM_apply (integrable_smul_vel hsupp hφ2) hφ2] at hu
  rw [real_inner_comm (fderiv ℝ (gradient (bgkHamiltonian ν μ)) p w) z] at hu
  have hd_meas : AEStronglyMeasurable
      (fun v : E ↦ ⟪v, w⟫_ℝ - ⟪gradient (bgkHamiltonian ν μ) p, w⟫_ℝ) ν :=
    ((continuous_id.inner continuous_const).sub continuous_const).aestronglyMeasurable
  have hd_bd : ∀ᵐ v ∂ν, |⟪v, w⟫_ℝ - ⟪gradient (bgkHamiltonian ν μ) p, w⟫_ℝ| ≤
      (max U 0 + ‖gradient (bgkHamiltonian ν μ) p‖) * ‖w‖ := hsupp.mono fun v hvu ↦ by
    rw [← inner_sub_left]; exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((norm_sub_le _ _).trans (add_le_add (hvu.trans (le_max_left U 0)) le_rfl)) (norm_nonneg w))
  have h_diff_int :
      ∫ v, 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * ⟪v, z⟫_ℝ *
          (⟪v, w⟫_ℝ - ⟪gradient (bgkHamiltonian ν μ) p, w⟫_ℝ) ∂ν -
        ⟪gradient (bgkHamiltonian ν μ) p, z⟫_ℝ *
          ∫ v, 2 * (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
            (⟪v, w⟫_ℝ - ⟪gradient (bgkHamiltonian ν μ) p, w⟫_ℝ) ∂ν =
      2 * ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
          ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ *
          ⟪v - gradient (bgkHamiltonian ν μ) p, z⟫_ℝ ∂ν := by
    rw [← integral_const_mul, ← integral_sub (integrable_bounded_mul hφ2 hd_meas hd_bd)
      ((integrable_bounded_mul hφ1 hd_meas hd_bd).const_mul _), ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      dsimp only; rw [inner_sub_left, inner_sub_left]; ring)
  have h_solve : (∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν) *
      ⟪fderiv ℝ (gradient (bgkHamiltonian ν μ)) p w, z⟫_ℝ =
      2 * ∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
        ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ *
        ⟪v - gradient (bgkHamiltonian ν μ) p, z⟫_ℝ ∂ν := by linarith [hu, h_diff_int]
  rw [eq_inv_mul_iff_mul_eq₀ (integral_denom_negTwo_pos hsupp hh₀).ne' |>.mpr h_solve]; ring

/-- At `p = 0`, the Hessian operator `fderiv ℝ (gradient (bgkHamiltonian ν μ)) 0` equals
`(2 / μ) • bgkCovarianceOp ν`. -/
theorem fderiv_gradient_bgkHamiltonian_zero {ν : Measure E} {μ U : ℝ} (hμ : 0 < μ) (hU : 0 ≤ U)
    (hν : IsProbabilityMeasure ν) (hsupp : ∀ᵐ v ∂ν, ‖v‖ ≤ U) :
    fderiv ℝ (gradient (bgkHamiltonian ν μ)) 0 = (2 / μ) • bgkCovarianceOp ν := by
  have hmem : MemLp id 2 ν := MemLp.of_bound continuous_id.aestronglyMeasurable U hsupp
  refine ContinuousLinearMap.ext fun w ↦ ext_inner_right ℝ fun z ↦ ?_
  rw [inner_fderiv_gradient_bgkHamiltonian (hasBGKDispersion_zero hμ hU hν hsupp) w z,
    bgkHamiltonian_zero ν hμ, gradient_bgkHamiltonian_zero hμ hU hν hsupp, smul_apply,
    real_inner_smul_left, bgkCovarianceOp_inner_apply hmem w z]
  simp only [add_zero, inner_zero_right, sub_zero, integral_const, probReal_univ, one_smul]
  rw [show ∫ v, μ ^ (-3 : ℤ) * ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, z⟫_ℝ ∂ν =
      μ ^ (-3 : ℤ) * ∫ v, ⟪v - bgkMeanVel ν, w⟫_ℝ * ⟪v - bgkMeanVel ν, z⟫_ℝ ∂ν by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring),
    zpow_neg, zpow_ofNat, zpow_neg, zpow_ofNat, inv_inv]; field_simp [hμ.ne']

/-- Positive semidefiniteness of the Hessian of `bgkHamiltonian ν μ` at any `p` satisfying
`HasBGKDispersion ν μ U p`. -/
theorem inner_fderiv_gradient_bgkHamiltonian_nonneg {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (w : E) :
    0 ≤ ⟪fderiv ℝ (gradient (bgkHamiltonian ν μ)) p w, w⟫_ℝ := by
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp
  rw [inner_fderiv_gradient_bgkHamiltonian hdisp w w]; rcases hdisp with ⟨_, _, _, hsupp, _⟩
  have hI₂ := integral_denom_negTwo_pos hsupp hh₀
  refine mul_nonneg (by positivity) (integral_nonneg_of_ae
    ((ae_denom_pos_of_gt hsupp hh₀).mono fun v hv ↦ ?_))
  change 0 ≤ (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * _ * _
  rw [mul_assoc]; exact mul_nonneg (zpow_nonneg (hv.2.1.trans_le hv.1).le _) (mul_self_nonneg _)

/-- Strict positivity of the Hessian quadratic form `0 < ⟪fderiv ℝ (∇H) p w, w⟫_ℝ` when `ν` is
non-degenerate in direction `w` (i.e. `v ↦ ⟪v, w⟫_ℝ` is not `ν`-almost everywhere constant). -/
theorem inner_fderiv_gradient_bgkHamiltonian_pos {ν : Measure E} {μ U : ℝ} {p : E}
    (hdisp : HasBGKDispersion ν μ U p) (w : E) (hw : ¬ ∃ c : ℝ, ∀ᵐ v ∂ν, ⟪v, w⟫_ℝ = c) :
    0 < ⟪fderiv ℝ (gradient (bgkHamiltonian ν μ)) p w, w⟫_ℝ := by
  refine lt_of_le_of_ne (inner_fderiv_gradient_bgkHamiltonian_nonneg hdisp w) fun heq ↦ hw ?_
  have hh₀ := bgkThreshold_lt_bgkHamiltonian hdisp
  rw [inner_fderiv_gradient_bgkHamiltonian hdisp w w] at heq; rcases hdisp with ⟨_, _, _, hsupp, _⟩
  have hcoef : 2 * (∫ v, (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-2 : ℤ) ∂ν)⁻¹ ≠ 0 :=
    mul_ne_zero two_ne_zero (inv_ne_zero (integral_denom_negTwo_pos hsupp hh₀).ne')
  have hnn : 0 ≤ᵐ[ν] fun v ↦ (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
      ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ * ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ :=
    (ae_denom_pos_of_gt hsupp hh₀).mono fun v hv ↦ by
      change 0 ≤ (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) * _ * _
      rw [mul_assoc]; exact mul_nonneg (zpow_nonneg (hv.2.1.trans_le hv.1).le _) (mul_self_nonneg _)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_denom_negThree_mul hsupp hh₀
    (gradient (bgkHamiltonian ν μ) p) w w)).mp ((mul_eq_zero.mp heq.symm).resolve_left hcoef)
  refine ⟨⟪gradient (bgkHamiltonian ν μ) p, w⟫_ℝ, ?_⟩
  filter_upwards [hae, ae_denom_pos_of_gt hsupp hh₀] with v hv0 hvpos
  have hv0' : (μ + bgkHamiltonian ν μ p - ⟪v, p⟫_ℝ) ^ (-3 : ℤ) *
      (⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ *
        ⟪v - gradient (bgkHamiltonian ν μ) p, w⟫_ℝ) = 0 := by rw [← mul_assoc]; exact hv0
  have hsub0 := mul_self_eq_zero.mp
    ((mul_eq_zero.mp hv0').resolve_left (zpow_pos (hvpos.2.1.trans_le hvpos.1) _).ne')
  rw [inner_sub_left] at hsub0; linarith

end Calculus

end MomentsAndDerivatives

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

section TwoPointDefs

variable {E : Type*} [AddGroup E] [MeasurableSpace E]

/-- Symmetric two-point Dirac velocity measure `(1/2) δ_{v₀} + (1/2) δ_{-v₀}` on `E`. -/
def symTwoPointMeasure (v₀ : E) : Measure E :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac v₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-v₀)

/-- Unfolding lemma for `symTwoPointMeasure`. -/
theorem symTwoPointMeasure_def (v₀ : E) :
    symTwoPointMeasure v₀ =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac v₀ + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-v₀) := by
  rw [symTwoPointMeasure]

/-- `symTwoPointMeasure v₀` is a probability measure on `E`. -/
instance isProbabilityMeasure_symTwoPointMeasure (v₀ : E) :
    IsProbabilityMeasure (symTwoPointMeasure v₀) := ⟨by
  rw [symTwoPointMeasure_def]; simp [ENNReal.inv_two_add_inv_two]⟩

/-- Asymmetric two-point Dirac velocity measure `(3/4) δ_{v₀} + (1/4) δ_{-v₀}` on `E`. -/
def asymTwoPointMeasure (v₀ : E) : Measure E :=
  ((3 : ℝ≥0∞) / 4) • Measure.dirac v₀ + ((1 : ℝ≥0∞) / 4) • Measure.dirac (-v₀)

/-- Unfolding lemma for `asymTwoPointMeasure`. -/
theorem asymTwoPointMeasure_def (v₀ : E) :
    asymTwoPointMeasure v₀ =
      ((3 : ℝ≥0∞) / 4) • Measure.dirac v₀ + ((1 : ℝ≥0∞) / 4) • Measure.dirac (-v₀) := by
  rw [asymTwoPointMeasure]

/-- `asymTwoPointMeasure v₀` is a probability measure on `E`. -/
instance isProbabilityMeasure_asymTwoPointMeasure (v₀ : E) :
    IsProbabilityMeasure (asymTwoPointMeasure v₀) := ⟨by
  rw [asymTwoPointMeasure_def]; simp only [add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]; rw [← ENNReal.add_div, show (3 : ℝ≥0∞) + 1 = 4 by norm_num]
  exact ENNReal.div_self (by norm_num) (by simp)⟩

end TwoPointDefs

section SharpnessGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Sharpness witness for `HasBGKDispersion`: if `ν` is supported in a strict sub-ball of radius
`V < U`, then `HasBGKDispersion ν μ U p` fails whenever `μ ≤ (U - V) * ‖p‖`. -/
theorem not_hasBGKDispersion_of_ae_norm_le_of_le {ν : Measure E} {μ U V : ℝ} {p : E}
    (hVU : V < U) (hv : ∀ᵐ v ∂ν, ‖v‖ ≤ V) (hp : p ≠ 0) (hlarge : μ ≤ (U - V) * ‖p‖) :
    ¬ HasBGKDispersion ν μ U p := by
  rw [hasBGKDispersion_def]; rintro ⟨hμ, _, hν, _, hlt⟩
  have hgap : 0 < (U - V) * ‖p‖ := mul_pos (sub_pos.mpr hVU) (norm_pos_iff.mpr hp)
  have hle_int : ∫⁻ v, (ENNReal.ofReal (U * ‖p‖ - ⟪v, p⟫_ℝ))⁻¹ ∂ν ≤
      ENNReal.ofReal (((U - V) * ‖p‖)⁻¹) :=
    (lintegral_mono_ae (g := fun _ ↦ (ENNReal.ofReal ((U - V) * ‖p‖))⁻¹)
      (hv.mono fun v hvv ↦ by
        have hcs := (le_abs_self _).trans ((abs_real_inner_le_norm v p).trans
          (mul_le_mul_of_nonneg_right hvv (norm_nonneg p)))
        exact ENNReal.inv_le_inv' (ENNReal.ofReal_le_ofReal (by linarith)))).trans_eq
          (by simp [(ENNReal.ofReal_inv_of_pos hgap).symm])
  exact not_lt_of_ge ((mul_le_mul_right hle_int _).trans (by
    rw [← ENNReal.ofReal_mul hμ.le, ← div_eq_mul_inv, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_one hgap).mpr hlarge))) hlt

end SharpnessGeneral

private lemma ae_norm_le_twoPoint {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] (v₀ : E) (a b : ℝ≥0∞) :
    ∀ᵐ v ∂(a • Measure.dirac v₀ + b • Measure.dirac (-v₀)), ‖v‖ ≤ ‖v₀‖ := by
  have hs : MeasurableSet {v : E | ‖v‖ ≤ ‖v₀‖} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  rw [ae_add_measure_iff]; exact ⟨Measure.ae_smul_measure (by rw [ae_dirac_iff hs]) _,
    Measure.ae_smul_measure (by rw [ae_dirac_iff hs]; simp) _⟩

private lemma integral_twoPoint_eq {E G : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] (v₀ : E)
    {a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (f : E → G) :
    ∫ v, f v ∂(a • Measure.dirac v₀ + b • Measure.dirac (-v₀)) =
      a.toReal • f v₀ + b.toReal • f (-v₀) := by
  rw [integral_add_measure ((integrable_dirac (a := v₀) (by simp)).smul_measure ha)
    ((integrable_dirac (a := -v₀) (by simp)).smul_measure hb),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E]

private lemma symTwoPoint_root_props {v₀ p : E} {μ : ℝ} (hμ : 0 < μ)
    (hcol : |⟪v₀, p⟫_ℝ| = ‖v₀‖ * ‖p‖) :
    bgkThreshold ‖v₀‖ μ p < (-μ + Real.sqrt (μ ^ 2 + 4 * (‖v₀‖ * ‖p‖) ^ 2)) / 2 ∧
      μ * bgkDispersion (symTwoPointMeasure v₀) μ p
        ((-μ + Real.sqrt (μ ^ 2 + 4 * (‖v₀‖ * ‖p‖) ^ 2)) / 2) = 1 := by
  set a := ‖v₀‖ * ‖p‖; set hstar := (-μ + Real.sqrt (μ ^ 2 + 4 * a ^ 2)) / 2
  have hrad_pos : 0 < μ ^ 2 + 4 * a ^ 2 := by positivity
  have hhstar_gt : bgkThreshold ‖v₀‖ μ p < hstar := by
    rw [bgkThreshold_apply]
    have hstrict : 2 * a < Real.sqrt (μ ^ 2 + 4 * a ^ 2) :=
      lt_of_le_of_ne (Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg μ])) fun heq ↦ by
        have hsq := congrArg (· ^ 2) heq; rw [Real.sq_sqrt hrad_pos.le] at hsq; nlinarith [hμ]
    change -μ + a < (-μ + Real.sqrt (μ ^ 2 + 4 * a ^ 2)) / 2; linarith
  refine ⟨hhstar_gt, ?_⟩
  have h2 : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr two_ne_zero
  rw [bgkDispersion_apply, symTwoPointMeasure_def, integral_twoPoint_eq v₀ h2 h2]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul, inner_neg_left, sub_neg_eq_add]
  have hsq_in : ⟪v₀, p⟫_ℝ ^ 2 = a ^ 2 := by rw [← sq_abs, hcol]
  have h_abs : |⟪v₀, p⟫_ℝ| ≤ a := hcol.le
  have hd1 : 0 < μ + hstar - ⟪v₀, p⟫_ℝ := by
    have := (le_abs_self ⟪v₀, p⟫_ℝ).trans h_abs; change -μ + a < hstar at hhstar_gt; linarith
  have hd2 : 0 < μ + hstar + ⟪v₀, p⟫_ℝ := by
    have := (abs_le.mp h_abs).1; change -μ + a < hstar at hhstar_gt; linarith
  have hprod : (μ + hstar - ⟪v₀, p⟫_ℝ) * (μ + hstar + ⟪v₀, p⟫_ℝ) = μ * (μ + hstar) := by
    have hrt := Real.sq_sqrt hrad_pos.le
    rw [show (μ + hstar - ⟪v₀, p⟫_ℝ) * (μ + hstar + ⟪v₀, p⟫_ℝ) =
      (μ + hstar) ^ 2 - ⟪v₀, p⟫_ℝ ^ 2 by ring, hsq_in]
    calc (μ + hstar) ^ 2 - a ^ 2
        = (μ ^ 2 + 2 * μ * Real.sqrt (μ ^ 2 + 4 * a ^ 2) +
            Real.sqrt (μ ^ 2 + 4 * a ^ 2) ^ 2) / 4 - a ^ 2 := by dsimp [hstar]; ring
      _ = μ * (μ + hstar) := by rw [hrt]; dsimp [hstar]; ring
  field_simp [hd1.ne', hd2.ne']; nlinarith [hprod]

/-- For any `v₀ : E` and `μ > 0`, `symTwoPointMeasure v₀` satisfies `HasBGKDispersion` with
speed bound `‖v₀‖` on the collinear subspace `{p | |⟪v₀, p⟫_ℝ| = ‖v₀‖ * ‖p‖}` (in particular
for every `p ∈ ℝ` in 1D). -/
theorem hasBGKDispersion_symTwoPointMeasure {v₀ p : E} {μ : ℝ} (hμ : 0 < μ)
    (hcol : |⟪v₀, p⟫_ℝ| = ‖v₀‖ * ‖p‖) : HasBGKDispersion (symTwoPointMeasure v₀) μ ‖v₀‖ p := by
  obtain ⟨hgt, heq⟩ := symTwoPoint_root_props hμ hcol
  exact hasBGKDispersion_of_mul_bgkDispersion_eq hμ (norm_nonneg v₀)
    (by rw [symTwoPointMeasure_def]; exact ae_norm_le_twoPoint v₀ _ _) hgt heq

/-- Closed-form two-velocity telegrapher BGK Hamiltonian formula:
for `symTwoPointMeasure v₀` when `|⟪v₀, p⟫_ℝ| = ‖v₀‖ * ‖p‖`,
`bgkHamiltonian (symTwoPointMeasure v₀) μ p = (-μ + √(μ^2 + 4 * ‖v₀‖^2 * ‖p‖^2)) / 2`. -/
theorem bgkHamiltonian_symTwoPointMeasure {v₀ p : E} {μ : ℝ} (hμ : 0 < μ)
    (hcol : |⟪v₀, p⟫_ℝ| = ‖v₀‖ * ‖p‖) :
    bgkHamiltonian (symTwoPointMeasure v₀) μ p =
      (-μ + Real.sqrt (μ ^ 2 + 4 * ‖v₀‖ ^ 2 * ‖p‖ ^ 2)) / 2 := by
  obtain ⟨hgt, heq⟩ := symTwoPoint_root_props hμ hcol
  rw [show 4 * ‖v₀‖ ^ 2 * ‖p‖ ^ 2 = 4 * (‖v₀‖ * ‖p‖) ^ 2 by ring]
  exact (eq_bgkHamiltonian_of_mul_bgkDispersion_eq hμ (norm_nonneg v₀)
    (by rw [symTwoPointMeasure_def]; exact ae_norm_le_twoPoint v₀ _ _) hgt heq).symm

/-- 1D symmetric two-point Dirac witness `(1/2) δ_V + (1/2) δ_{-V}` on `ℝ`:
`bgkHamiltonian (symTwoPointMeasure V) μ p = (-μ + √(μ^2 + 4 * V^2 * ‖p‖^2)) / 2`. -/
theorem bgkHamiltonian_symTwoPointMeasure_real (V p : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    bgkHamiltonian (symTwoPointMeasure V) μ p =
      (-μ + Real.sqrt (μ ^ 2 + 4 * V ^ 2 * ‖p‖ ^ 2)) / 2 := by
  have hcol : |⟪V, p⟫_ℝ| = ‖V‖ * ‖p‖ := by simp [abs_mul, Real.norm_eq_abs, mul_comm]
  rw [bgkHamiltonian_symTwoPointMeasure hμ hcol, Real.norm_eq_abs, sq_abs]

/-- Mean velocity of `asymTwoPointMeasure v₀`:
`bgkMeanVel (asymTwoPointMeasure v₀) = (1 / 2) • v₀`. -/
theorem bgkMeanVel_asymTwoPointMeasure [CompleteSpace E] (v₀ : E) :
    bgkMeanVel (asymTwoPointMeasure v₀) = (2⁻¹ : ℝ) • v₀ := by
  rw [bgkMeanVel_def, asymTwoPointMeasure_def, integral_twoPoint_eq v₀
    (ENNReal.div_lt_top (by simp) (by norm_num)).ne
    (ENNReal.div_lt_top (by simp) (by norm_num)).ne, smul_neg, ← sub_eq_add_neg, ← sub_smul]
  norm_num [ENNReal.toReal_div]

/-- Non-symmetric 2-point witness: whenever `v₀ ≠ 0` and `μ > 0`, the BGK Hamiltonian of
`asymTwoPointMeasure v₀` has nonzero drift gradient at `p = 0`. -/
theorem gradient_bgkHamiltonian_asymTwoPointMeasure_zero_ne_zero [FiniteDimensional ℝ E]
    {v₀ : E} (hv₀ : v₀ ≠ 0) {μ : ℝ} (hμ : 0 < μ) :
    gradient (bgkHamiltonian (asymTwoPointMeasure v₀) μ) 0 ≠ 0 := by
  rw [gradient_bgkHamiltonian_zero hμ (norm_nonneg v₀) inferInstance
      (by rw [asymTwoPointMeasure_def]; exact ae_norm_le_twoPoint v₀ _ _),
    bgkMeanVel_asymTwoPointMeasure]; exact smul_ne_zero (by norm_num) hv₀

/-- Concrete sharpness instance: `Measure.dirac 0` fails `HasBGKDispersion` with speed bound
`U > 0` whenever `μ ≤ U * ‖p‖`. -/
theorem not_hasBGKDispersion_dirac_zero {μ U : ℝ} {p : E} (hU : 0 < U) (hp : p ≠ 0)
    (hlarge : μ ≤ U * ‖p‖) : ¬ HasBGKDispersion (Measure.dirac (0 : E)) μ U p := by
  refine not_hasBGKDispersion_of_ae_norm_le_of_le (V := 0) hU ?_ hp (by simpa using hlarge)
  rw [ae_dirac_iff (isClosed_le continuous_norm continuous_const).measurableSet, norm_zero]

end Witnesses

end KineticTransport

end
