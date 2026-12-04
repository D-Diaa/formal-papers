/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Globally Convex Perspective, Weak Continuity Solutions, and Displacement Interpolation

This module formalizes a standalone measure-theoretic formulation of the Benamou–Brenier dynamical
optimal transport problem on a real normed Borel space `E` with reference measure `μ`, proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.kineticEnergyIntegrand`: the globally convex Benamou–Brenier perspective
  integrand `Φ(r, p) = ‖p‖² / (2 r)` for `r > 0`, `0` at `(0, 0)`, and `⊤` otherwise (including all
  `r < 0`, even when `p = 0`).
* `PaperLib.MeasureTheory.continuousKineticEnergy`,
  `PaperLib.MeasureTheory.continuousKineticAction`: instantaneous kinetic energy and time-integrated
  kinetic action over `(0, 1]`.
* `PaperLib.MeasureTheory.IsContinuitySolution`: weak solutions `(ρ, m)` of the continuity equation
  `∂ₜ ρ + div m = 0` on `(0, 1)` coupled to boundary marginals `(ρ₀, ρ₁)` against all `C_c^1`
  test functions on `ℝ × E`.
* `PaperLib.MeasureTheory.benamouBrenierW2Sq`: dynamical squared 2-Wasserstein distance defined as
  the infimum of `2 * continuousKineticAction μ ρ m` over weak continuity solutions.
* `PaperLib.MeasureTheory.IsFluxConstrainedContinuitySolution`,
  `PaperLib.MeasureTheory.fluxConstrainedBenamouBrenierW2Sq`: concave-flux-constrained weak
  continuity solutions and dynamical optimal transport cost.
* `PaperLib.MeasureTheory.displacementInterpolation`: McCann displacement interpolation
  `((1 - t) • id + t • T)_# μ₀` on arbitrary measurable real vector spaces.

## Main results

* `PaperLib.MeasureTheory.kineticEnergyIntegrand_smul`,
  `PaperLib.MeasureTheory.kineticEnergyIntegrand_add_le`,
  `PaperLib.MeasureTheory.kineticEnergyIntegrand_convex_le`: positive homogeneity, subadditivity,
  and global convexity of the perspective integrand on `ℝ × E`.
* `PaperLib.MeasureTheory.continuousKineticEnergy_eq_top_of_neg`: negative density on a
  positive-measure set forces infinite kinetic energy even at zero momentum.
* `PaperLib.MeasureTheory.IsContinuitySolution.integral_fderiv_momentum_eq_sub`,
  `PaperLib.MeasureTheory.convex_isContinuitySolution_set`,
  `PaperLib.MeasureTheory.isContinuitySolution_const`: spatial test-function identity, convexity of
  the feasible solution set, and stationary constant-density solutions.
* `PaperLib.MeasureTheory.dual_sq_le_benamouBrenierW2Sq`,
  `PaperLib.MeasureTheory.benamouBrenierW2Sq_pos_of_ne_integral`: dual lower bound and
  non-collapse for `benamouBrenierW2Sq`.
* `PaperLib.MeasureTheory.convex_isFluxConstrainedContinuitySolution_set`: convexity of the
  flux-constrained continuity solution set for concave flux bounds `Q` on `[0, ∞)`.
* `PaperLib.MeasureTheory.displacementInterpolation_isProbabilityMeasure`: preservation of
  probability measures under McCann displacement interpolation.

## References

* J.-D. Benamou and Y. Brenier, *A computational fluid mechanics solution to the Monge–Kantorovich
  mass transfer problem*, Numer. Math. **84** (2000), 375–393, DOI:10.1007/s002110050002.
* L. Ambrosio, N. Gigli, and G. Savaré, *Gradient Flows in Metric Spaces and in the Space of
  Probability Measures*, Birkhäuser, 2005, DOI:10.1007/978-3-7643-8722-8.
* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  **338**, Springer, 2009, DOI:10.1007/978-3-540-71050-9.
* R. J. McCann, *A convexity principle for interacting gases*, Adv. Math. **128** (1997), 153–179,
  DOI:10.1006/aima.1997.1634.
* B. Simon, *Convexity: An Analytic Viewpoint*, Cambridge University Press, 2011,
  DOI:10.1017/cbo9780511910135.
* V. I. Bogachev, *Measure Theory, Vol. I*, Springer, 2007, DOI:10.1007/978-3-540-34514-5.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

/-! ### 1. Globally convex Benamou–Brenier perspective integrand -/

section KineticEnergyIntegrand

/-- Globally convex Benamou–Brenier perspective integrand on `ℝ × E`, returning `‖p‖² / (2 r)`
for `r > 0`, `0` at `(0, 0)`, and `⊤` elsewhere (in particular whenever `r < 0`,
even if `p = 0`). -/
def kineticEnergyIntegrand {E : Type*} [NormedAddCommGroup E] (r : ℝ) (p : E) : ℝ≥0∞ :=
  have := Classical.propDecidable (r = 0 ∧ p = 0)
  if 0 < r then ENNReal.ofReal (‖p‖ ^ 2 / (2 * r)) else if r = 0 ∧ p = 0 then 0 else ⊤

/-- Definitional unfolding of `kineticEnergyIntegrand`. -/
theorem kineticEnergyIntegrand_def {E : Type*} [NormedAddCommGroup E] (r : ℝ) (p : E) :
    kineticEnergyIntegrand r p =
      (have := Classical.propDecidable (r = 0 ∧ p = 0)
      if 0 < r then ENNReal.ofReal (‖p‖ ^ 2 / (2 * r))
      else if r = 0 ∧ p = 0 then 0 else ⊤) := by
  rfl

/-- At strictly positive density `r > 0`, `kineticEnergyIntegrand r p` equals
`ENNReal.ofReal (‖p‖ ^ 2 / (2 * r))`. -/
@[simp]
theorem kineticEnergyIntegrand_of_pos {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 < r) (p : E) :
    kineticEnergyIntegrand r p = ENNReal.ofReal (‖p‖ ^ 2 / (2 * r)) := by
  simp [kineticEnergyIntegrand_def, hr]

/-- At zero momentum `p = 0` and nonnegative density `0 ≤ r`, `kineticEnergyIntegrand r 0 = 0`. -/
@[simp]
theorem kineticEnergyIntegrand_zero_right {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : 0 ≤ r) :
    kineticEnergyIntegrand r (0 : E) = 0 := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [kineticEnergyIntegrand_def]
  · simp [hr_pos]

/-- At strictly negative density `r < 0`, `kineticEnergyIntegrand r p = ⊤` for all `p`. -/
@[simp]
theorem kineticEnergyIntegrand_of_neg {E : Type*} [NormedAddCommGroup E]
    {r : ℝ} (hr : r < 0) (p : E) :
    kineticEnergyIntegrand r p = ⊤ := by
  simp [kineticEnergyIntegrand_def, hr.not_gt, hr.ne]

/-- At zero density and nonzero momentum `p ≠ 0`, `kineticEnergyIntegrand 0 p = ⊤`. -/
theorem kineticEnergyIntegrand_zero_of_ne_zero {E : Type*} [NormedAddCommGroup E]
    {p : E} (hp : p ≠ 0) :
    kineticEnergyIntegrand 0 p = ⊤ := by
  simp [kineticEnergyIntegrand_def, hp]

/-- Positive homogeneity of `kineticEnergyIntegrand` under `ℝ≥0` scaling on `ℝ × E`. -/
theorem kineticEnergyIntegrand_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ≥0) (r : ℝ) (p : E) :
    kineticEnergyIntegrand ((c : ℝ) * r) ((c : ℝ) • p) =
      (c : ℝ≥0∞) * kineticEnergyIntegrand r p := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
    have hc_coe_ne : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc
    rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
    · have hcr : (c : ℝ) * r < 0 := mul_neg_of_pos_of_neg hc_pos hr_neg
      rw [kineticEnergyIntegrand_of_neg hcr, kineticEnergyIntegrand_of_neg hr_neg,
        ENNReal.mul_top hc_coe_ne]
    · by_cases hp : p = 0
      · subst hp
        simp
      · have hcp : (c : ℝ) • p ≠ 0 := by
          intro h
          exact hp ((smul_eq_zero.1 h).resolve_left hc_pos.ne')
        rw [mul_zero, kineticEnergyIntegrand_zero_of_ne_zero hcp,
          kineticEnergyIntegrand_zero_of_ne_zero hp, ENNReal.mul_top hc_coe_ne]
    · have hcr : 0 < (c : ℝ) * r := mul_pos hc_pos hr_pos
      rw [kineticEnergyIntegrand_of_pos hcr, kineticEnergyIntegrand_of_pos hr_pos]
      have hreal : ‖(c : ℝ) • p‖ ^ 2 / (2 * ((c : ℝ) * r)) =
          (c : ℝ) * (‖p‖ ^ 2 / (2 * r)) := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hc0 : (c : ℝ) ≠ 0 := hc_pos.ne'
        field_simp
      rw [hreal, ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_coe_nnreal]

/-- Subadditivity of `kineticEnergyIntegrand` on all of `ℝ × E`. -/
theorem kineticEnergyIntegrand_add_le {E : Type*} [NormedAddCommGroup E]
    (r₁ r₂ : ℝ) (p₁ p₂ : E) :
    kineticEnergyIntegrand (r₁ + r₂) (p₁ + p₂) ≤
      kineticEnergyIntegrand r₁ p₁ + kineticEnergyIntegrand r₂ p₂ := by
  by_cases hr₁ : r₁ < 0
  · simp [kineticEnergyIntegrand_of_neg hr₁]
  by_cases hr₂ : r₂ < 0
  · simp [kineticEnergyIntegrand_of_neg hr₂]
  have hr₁_nn : 0 ≤ r₁ := not_lt.1 hr₁
  have hr₂_nn : 0 ≤ r₂ := not_lt.1 hr₂
  rcases hr₁_nn.eq_or_lt with rfl | hr₁_pos
  · by_cases hp₁ : p₁ = 0
    · subst hp₁; simp
    · simp [kineticEnergyIntegrand_zero_of_ne_zero hp₁]
  rcases hr₂_nn.eq_or_lt with rfl | hr₂_pos
  · by_cases hp₂ : p₂ = 0
    · subst hp₂; simp
    · simp [kineticEnergyIntegrand_zero_of_ne_zero hp₂]
  have hsum : 0 < r₁ + r₂ := add_pos hr₁_pos hr₂_pos
  rw [kineticEnergyIntegrand_of_pos hsum, kineticEnergyIntegrand_of_pos hr₁_pos,
    kineticEnergyIntegrand_of_pos hr₂_pos, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have htri : ‖p₁ + p₂‖ ^ 2 ≤ (‖p₁‖ + ‖p₂‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_add_le p₁ p₂) 2
  have hdiv : ‖p₁ + p₂‖ ^ 2 / (2 * (r₁ + r₂)) ≤ (‖p₁‖ + ‖p₂‖) ^ 2 / (2 * (r₁ + r₂)) :=
    div_le_div_of_nonneg_right htri (by positivity)
  refine hdiv.trans ?_
  rw [div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (r₂ * ‖p₁‖ - r₁ * ‖p₂‖)]

/-- Global convexity (sublinearity) of `kineticEnergyIntegrand` on `ℝ × E`. -/
theorem kineticEnergyIntegrand_convex_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ≥0) (r₁ r₂ : ℝ) (p₁ p₂ : E) :
    kineticEnergyIntegrand ((a : ℝ) * r₁ + (b : ℝ) * r₂) ((a : ℝ) • p₁ + (b : ℝ) • p₂) ≤
      (a : ℝ≥0∞) * kineticEnergyIntegrand r₁ p₁ +
        (b : ℝ≥0∞) * kineticEnergyIntegrand r₂ p₂ := by
  refine (kineticEnergyIntegrand_add_le _ _ _ _).trans_eq ?_
  rw [kineticEnergyIntegrand_smul, kineticEnergyIntegrand_smul]

end KineticEnergyIntegrand

/-! ### 2. Instantaneous kinetic energy and kinetic action -/

section KineticEnergyAction

/-- Instantaneous Benamou–Brenier kinetic energy `∫ x, Φ(ρ x, m x) dμ`. -/
def continuousKineticEnergy {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (ρ : E → ℝ) (m : E → E) : ℝ≥0∞ :=
  ∫⁻ x, kineticEnergyIntegrand (ρ x) (m x) ∂μ

/-- Definitional unfolding of `continuousKineticEnergy`. -/
theorem continuousKineticEnergy_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (ρ : E → ℝ) (m : E → E) :
    continuousKineticEnergy μ ρ m = ∫⁻ x, kineticEnergyIntegrand (ρ x) (m x) ∂μ := by
  rfl

/-- Zero momentum and `μ`-a.e. nonnegative density yield zero instantaneous kinetic energy. -/
theorem continuousKineticEnergy_eq_zero_of_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) {ρ : E → ℝ} (hρ : ∀ᵐ x ∂μ, 0 ≤ ρ x) :
    continuousKineticEnergy μ ρ 0 = 0 := by
  rw [continuousKineticEnergy_def, lintegral_congr_ae (hρ.mono fun x hx ↦ by
    simpa using kineticEnergyIntegrand_zero_right (E := E) hx), lintegral_zero]

/-- Negative density on a positive-measure set forces infinite kinetic energy, even when `m = 0`. -/
theorem continuousKineticEnergy_eq_top_of_neg {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) {ρ : E → ℝ} (m : E → E) (hρ : AEMeasurable ρ μ)
    (hneg : μ {x | ρ x < 0} ≠ 0) :
    continuousKineticEnergy μ ρ m = ⊤ := by
  obtain ⟨T, hT_meas, hT_ae⟩ := hρ.nullMeasurable measurableSet_Iio
  have hT_ne : μ T ≠ 0 := by
    rwa [measure_congr hT_ae.symm]
  have hae_top : ∀ᵐ x ∂(μ.restrict T), kineticEnergyIntegrand (ρ x) (m x) = ⊤ := by
    have hsub : ∀ᵐ x ∂(μ.restrict T), x ∈ {x | ρ x < 0} :=
      (ae_restrict_iff' hT_meas).2 (hT_ae.mono fun x hx hxt ↦ hx.mpr hxt)
    exact hsub.mono fun x hx ↦ kineticEnergyIntegrand_of_neg hx (m x)
  have hres : ∫⁻ x in T, kineticEnergyIntegrand (ρ x) (m x) ∂μ = ⊤ := by
    rw [lintegral_congr_ae hae_top, lintegral_const, Measure.restrict_apply_univ,
      ENNReal.top_mul hT_ne]
  rw [continuousKineticEnergy_def]
  exact eq_top_iff.2 (hres ▸ setLIntegral_le_lintegral T _)

/-- Kinetic action `∫_{t ∈ (0, 1]} continuousKineticEnergy μ (ρ t) (m t) dt`. -/
def continuousKineticAction {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (ρ : ℝ → E → ℝ) (m : ℝ → E → E) : ℝ≥0∞ :=
  ∫⁻ t in Ioc (0 : ℝ) 1, continuousKineticEnergy μ (ρ t) (m t)

/-- Definitional unfolding of `continuousKineticAction`. -/
theorem continuousKineticAction_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (ρ : ℝ → E → ℝ) (m : ℝ → E → E) :
    continuousKineticAction μ ρ m =
      ∫⁻ t in Ioc (0 : ℝ) 1, continuousKineticEnergy μ (ρ t) (m t) := by
  rfl

/-- Zero momentum with `μ`-a.e. nonnegative density slices on `(0, 1]` has zero kinetic action. -/
theorem continuousKineticAction_eq_zero_of_zero {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) {ρ : ℝ → E → ℝ}
    (hρ : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ x ∂μ, 0 ≤ ρ t x) :
    continuousKineticAction μ ρ 0 = 0 := by
  have h0 : ∀ t ∈ Ioc (0 : ℝ) 1, continuousKineticEnergy μ (ρ t) ((0 : ℝ → E → E) t) = 0 :=
    fun t ht ↦ continuousKineticEnergy_eq_zero_of_zero μ (hρ t ht)
  rw [continuousKineticAction_def, setLIntegral_congr_fun measurableSet_Ioc h0, lintegral_zero]

end KineticEnergyAction

/-! ### 3. Weak continuity equation and Benamou–Brenier squared 2-Wasserstein distance -/

section ContinuitySolution

/-- Weak solution `(ρ, m)` of the continuity equation `∂ₜ ρ + div m = 0` on `(0, 1)` coupled
to boundary marginals `ρ₀` at `t = 0` and `ρ₁` at `t = 1`. -/
structure IsContinuitySolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (ρ₀ ρ₁ : E → ℝ)
    (ρ : ℝ → E → ℝ) (m : ℝ → E → E) : Prop where
  /-- Initial boundary density at `t = 0`. -/
  marginal_zero : ρ 0 = ρ₀
  /-- Terminal boundary density at `t = 1`. -/
  marginal_one : ρ 1 = ρ₁
  /-- Pointwise nonnegativity of the density on `[0, 1]`. -/
  nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ ρ t x
  /-- Unit total mass of each density slice on `[0, 1]`. -/
  integral_eq_one : ∀ t ∈ Icc (0 : ℝ) 1, ∫ x, ρ t x ∂μ = 1
  /-- Local integrability of the density on `[0, 1] × E` against `volume.prod μ`. -/
  locallyIntegrable_density :
    LocallyIntegrableOn (fun p : ℝ × E ↦ ρ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ)
  /-- Local integrability of the momentum on `[0, 1] × E` against `volume.prod μ`. -/
  locallyIntegrable_momentum :
    LocallyIntegrableOn (fun p : ℝ × E ↦ m p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ)
  /-- Coupled distributional continuity identity against all compactly supported `C^1` functions. -/
  weak_eq : ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ t x, m t x) ∂μ =
      (∫ x, φ (1, x) * ρ₁ x ∂μ) - (∫ x, φ (0, x) * ρ₀ x ∂μ)

/-- For every `t ∈ [0, 1]`, the spatial density slice `ρ t` is `μ`-integrable. -/
theorem IsContinuitySolution.integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ρ₀ ρ₁ : E → ℝ}
    {ρ : ℝ → E → ℝ} {m : ℝ → E → E} (h : IsContinuitySolution μ ρ₀ ρ₁ ρ m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Integrable (ρ t) μ := by
  by_contra hnot
  linarith [integral_undef hnot, h.integral_eq_one t ht]

/-- Specialization of `weak_eq` to test functions supported inside `(0, 1) × E`. -/
theorem IsContinuitySolution.weak_eq_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ρ₀ ρ₁ : E → ℝ}
    {ρ : ℝ → E → ℝ} {m : ℝ → E → E} (h : IsContinuitySolution μ ρ₀ ρ₁ ρ m)
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Ioo (0 : ℝ) 1 ×ˢ univ) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ t x, m t x) ∂μ = 0 := by
  rw [h.weak_eq hφ hφc]
  have h1 : ∀ x, φ (1, x) = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ by
    have := (hφs hx).1
    norm_num at this
  have h0 : ∀ x, φ (0, x) = 0 := fun x ↦ image_eq_zero_of_notMem_tsupport fun hx ↦ by
    have := (hφs hx).1
    norm_num at this
  simp [h1, h0]

/-- Spatial test-function identity obtained by pairing `ψ ∈ C_c^1(E)` with a smooth temporal cutoff
equal to `1` on `[0, 1]`. -/
theorem IsContinuitySolution.integral_fderiv_momentum_eq_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ₀ ρ₁ : E → ℝ} {ρ : ℝ → E → ℝ} {m : ℝ → E → E}
    (h : IsContinuitySolution μ ρ₀ ρ₁ ρ m) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ ψ x (m t x) ∂μ =
      (∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ) := by
  let b : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : ℝ × E → ℝ := fun p ↦ b p.1 * ψ p.2
  have hb_one : ∀ t ∈ Icc (0 : ℝ) 1, b t = 1 := fun t ht ↦ by
    refine b.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2]
  have hφ : ContDiff ℝ 1 φ :=
    ((b.contDiff (n := 1)).comp contDiff_fst).mul (hψ.comp contDiff_snd)
  have hφc : HasCompactSupport φ := by
    refine HasCompactSupport.of_support_subset_isCompact
      (b.hasCompactSupport.isCompact.prod hψc.isCompact) ?_
    rintro ⟨t, x⟩ htx
    rw [Function.mem_support] at htx
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul htx),
      subset_tsupport _ (right_ne_zero_of_mul htx)⟩
  have heq := h.weak_eq hφ hφc
  have hrhs1 : (fun x ↦ φ (1, x) * ρ₁ x) = fun x ↦ ψ x * ρ₁ x := by
    ext x
    simp [φ, hb_one 1 (by norm_num)]
  have hrhs0 : (fun x ↦ φ (0, x) * ρ₀ x) = fun x ↦ ψ x * ρ₀ x := by
    ext x
    simp [φ, hb_one 0 (by norm_num)]
  rw [hrhs1, hrhs0] at heq
  rw [← heq]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  congr 1
  ext x
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hb_deriv : HasFDerivAt (fun p : ℝ × E ↦ b p.1) (0 : ℝ × E →L[ℝ] ℝ) (t, x) := by
    have hconst : (fun p : ℝ × E ↦ b p.1) =ᶠ[𝓝 (t, x)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [continuousAt_fst.preimage_mem_nhds hIoo] with q hq
      exact hb_one q.1 (Ioo_subset_Icc_self hq)
    exact (hasFDerivAt_const (1 : ℝ) (t, x)).congr_of_eventuallyEq hconst
  have hψ_deriv : HasFDerivAt (fun p : ℝ × E ↦ ψ p.2)
      ((fderiv ℝ ψ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) (t, x) :=
    (hψ.differentiable one_ne_zero x).hasFDerivAt.comp (t, x)
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt
  have hφ_deriv : HasFDerivAt φ
      (b t • ((fderiv ℝ ψ x).comp (ContinuousLinearMap.snd ℝ ℝ E)) +
        ψ x • (0 : ℝ × E →L[ℝ] ℝ)) (t, x) :=
    hb_deriv.mul hψ_deriv
  rw [hφ_deriv.fderiv]
  simp [hb_one t (Ioo_subset_Icc_self ht)]

/-- A weak continuity solution with zero momentum preserves integrals against all `ψ ∈ C_c^1(E)`. -/
theorem IsContinuitySolution.integral_mul_eq_of_zero_momentum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {ρ₀ ρ₁ : E → ℝ} {ρ : ℝ → E → ℝ}
    (h : IsContinuitySolution μ ρ₀ ρ₁ ρ 0) {ψ : E → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, ψ x * ρ₁ x ∂μ = ∫ x, ψ x * ρ₀ x ∂μ := by
  have him := h.integral_fderiv_momentum_eq_sub hψ hψc
  simp only [Pi.zero_apply, map_zero, integral_zero] at him
  linarith

private lemma integrableOn_fderiv_continuity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
    {ρ : ℝ → E → ℝ} {m : ℝ → E → E}
    (hρ : LocallyIntegrableOn (fun p : ℝ × E ↦ ρ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    (hm : LocallyIntegrableOn (fun p : ℝ × E ↦ m p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    {φ : ℝ × E → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    IntegrableOn (fun p : ℝ × E ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2))
      (Ioo (0 : ℝ) 1 ×ˢ univ) (volume.prod μ) := by
  set K : Set (ℝ × E) := (Icc (0 : ℝ) 1 ×ˢ univ) ∩ tsupport φ
  have hK_comp : IsCompact K :=
    hφc.isCompact.inter_left (isClosed_Icc.prod isClosed_univ)
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hρK := hρ.integrableOn_compact_subset inter_subset_left hK_comp
  have hmK := hm.integrableOn_compact_subset inter_subset_left hK_comp
  have hL_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hL_cont.continuousOn
  have hΦK : IntegrableOn (fun p : ℝ × E ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2)) K
      (volume.prod μ) := by
    refine ((hρK.norm.add hmK.norm).const_mul C).mono' ?_ ?_
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        (hL_cont.aestronglyMeasurable.prodMk
          (hρK.aestronglyMeasurable.prodMk hmK.aestronglyMeasurable))
    · filter_upwards [ae_restrict_mem hK_meas] with p hp
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ φ p) _).trans ?_
      exact mul_le_mul (hC p hp.2) (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_nonneg _) ((norm_nonneg _).trans (hC p hp.2))
  have hΦ_eq : EqOn (fun p : ℝ × E ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2))
      (K.indicator fun p ↦ fderiv ℝ φ p (ρ p.1 p.2, m p.1 p.2)) (Ioo (0 : ℝ) 1 ×ˢ univ) := by
    rintro ⟨t, x⟩ htx
    by_cases hp : (t, x) ∈ K
    · simp [indicator_of_mem hp]
    · have hnot : (t, x) ∉ tsupport φ := fun hts ↦
        hp ⟨⟨Ioo_subset_Icc_self htx.1, mem_univ _⟩, hts⟩
      simp [indicator_of_notMem hp, fderiv_of_notMem_tsupport ℝ hnot]
  rw [integrableOn_congr_fun hΦ_eq (measurableSet_Ioo.prod MeasurableSet.univ)]
  exact ((integrable_indicator_iff hK_meas).2 hΦK).integrableOn.mono_set (subset_univ _)

private lemma continuity_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [SigmaFinite μ]
    {ρ₁ ρ₂ : ℝ → E → ℝ} {m₁ m₂ : ℝ → E → E} {B : (ℝ × E → ℝ) → ℝ}
    (hρ₁ : LocallyIntegrableOn (fun p : ℝ × E ↦ ρ₁ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    (hm₁ : LocallyIntegrableOn (fun p : ℝ × E ↦ m₁ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    (hρ₂ : LocallyIntegrableOn (fun p : ℝ × E ↦ ρ₂ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    (hm₂ : LocallyIntegrableOn (fun p : ℝ × E ↦ m₂ p.1 p.2) (Icc (0 : ℝ) 1 ×ˢ univ) (volume.prod μ))
    (hw₁ : ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x) ∂μ = B φ)
    (hw₂ : ∀ ⦃φ : ℝ × E → ℝ⦄, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∫ t in Ioo (0 : ℝ) 1, ∫ x, fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x) ∂μ = B φ)
    {a b : ℝ} (hab : a + b = 1) ⦃φ : ℝ × E → ℝ⦄ (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ t in Ioo (0 : ℝ) 1,
      ∫ x, fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x) ∂μ = B φ := by
  have hint₁ := integrableOn_fderiv_continuity hρ₁ hm₁ hφ hφc
  have hint₂ := integrableOn_fderiv_continuity hρ₂ hm₂ hφ hφc
  have hprod : (volume.prod μ).restrict (Ioo (0 : ℝ) 1 ×ˢ univ) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod μ := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, hprod] at hint₁ hint₂
  have hcongr : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      (∫ x, fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x) ∂μ) =
      a * (∫ x, fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x) ∂μ) +
      b * (∫ x, fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x) ∂μ) := by
    filter_upwards [hint₁.prod_right_ae, hint₂.prod_right_ae] with t ht₁ ht₂
    have hpt : (fun x ↦ fderiv ℝ φ (t, x) ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x)) =
        fun x ↦ a * fderiv ℝ φ (t, x) (ρ₁ t x, m₁ t x) +
          b * fderiv ℝ φ (t, x) (ρ₂ t x, m₂ t x) := by
      ext x
      have hpair : ((a • ρ₁ + b • ρ₂) t x, (a • m₁ + b • m₂) t x) =
          a • (ρ₁ t x, m₁ t x) + b • (ρ₂ t x, m₂ t x) := by
        ext <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hpair, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hpt, integral_add (ht₁.const_mul a) (ht₂.const_mul b),
      integral_const_mul, integral_const_mul]
  rw [setIntegral_congr_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).1 hcongr),
    integral_add (hint₁.integral_prod_left.const_mul a) (hint₂.integral_prod_left.const_mul b),
    integral_const_mul, integral_const_mul, hw₁ hφ hφc, hw₂ hφ hφc, ← add_mul, hab, one_mul]

/-- The set of weak continuity solutions `(ρ, m)` connecting fixed marginals `(ρ₀, ρ₁)`
is convex. -/
theorem convex_isContinuitySolution_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    (ρ₀ ρ₁ : E → ℝ) :
    Convex ℝ
      { p : (ℝ → E → ℝ) × (ℝ → E → E) | IsContinuitySolution μ ρ₀ ρ₁ p.1 p.2 } := by
  rintro ⟨ρₐ, mₐ⟩ hₐ ⟨ρ_b, m_b⟩ h_b a b ha hb hab
  rw [mem_ofPred_eq] at hₐ h_b ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    have ha0 := congrFun hₐ.marginal_zero x
    have hb0 := congrFun h_b.marginal_zero x
    dsimp only at ha0 hb0
    change a * ρₐ 0 x + b * ρ_b 0 x = ρ₀ x
    rw [ha0, hb0, ← add_mul, hab, one_mul]
  · ext x
    have ha1 := congrFun hₐ.marginal_one x
    have hb1 := congrFun h_b.marginal_one x
    dsimp only at ha1 hb1
    change a * ρₐ 1 x + b * ρ_b 1 x = ρ₁ x
    rw [ha1, hb1, ← add_mul, hab, one_mul]
  · exact fun t ht x ↦
      add_nonneg (mul_nonneg ha (hₐ.nonneg t ht x)) (mul_nonneg hb (h_b.nonneg t ht x))
  · intro t ht
    have hfun : ((a • (ρₐ, mₐ) + b • (ρ_b, m_b)).1) t = fun x ↦ a * ρₐ t x + b * ρ_b t x := rfl
    rw [hfun, integral_add ((hₐ.integrable ht).const_mul a) ((h_b.integrable ht).const_mul b),
      integral_const_mul, integral_const_mul, hₐ.integral_eq_one t ht,
      h_b.integral_eq_one t ht, mul_one, mul_one, hab]
  · exact (hₐ.locallyIntegrable_density.smul a).add (h_b.locallyIntegrable_density.smul b)
  · exact (hₐ.locallyIntegrable_momentum.smul a).add (h_b.locallyIntegrable_momentum.smul b)
  · intro φ hφ hφc
    exact continuity_add_smul hₐ.locallyIntegrable_density hₐ.locallyIntegrable_momentum
      h_b.locallyIntegrable_density h_b.locallyIntegrable_momentum
      hₐ.weak_eq h_b.weak_eq hab hφ hφc

/-- Any probability density `ρ₀` yields a stationary constant-density zero-momentum weak continuity
solution connecting `ρ₀` to itself. -/
theorem isContinuitySolution_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    {ρ₀ : E → ℝ} (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) (hρ₀_int : ∫ x, ρ₀ x ∂μ = 1) :
    IsContinuitySolution μ ρ₀ ρ₀ (fun _ ↦ ρ₀) 0 := by
  have hint : Integrable ρ₀ μ := by
    by_contra hnot
    linarith [integral_undef hnot]
  refine ⟨rfl, rfl, fun _ _ x ↦ hρ₀_nn x, fun _ _ ↦ hρ₀_int, ?_, locallyIntegrableOn_zero, ?_⟩
  · rintro ⟨t, x⟩ _
    have hU : Ioo (t - 1) (t + 1) ×ˢ (univ : Set E) ∈ 𝓝[(Icc (0 : ℝ) 1 ×ˢ univ)] (t, x) :=
      nhdsWithin_le_nhds
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨by constructor <;> linarith, mem_univ _⟩)
    have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo (t - 1) (t + 1)) volume :=
      integrableOn_const (by simp)
    have hprod_int : IntegrableOn (fun p : ℝ × E ↦ ρ₀ p.2)
        (Ioo (t - 1) (t + 1) ×ˢ univ) (volume.prod μ) := by
      have hm := h1.integrable.mul_prod hint
      simpa [IntegrableOn, ← Measure.prod_restrict] using hm
    exact ⟨Ioo (t - 1) (t + 1) ×ˢ univ, hU, hprod_int⟩
  · intro φ hφ hφc
    have hL_cont : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    obtain ⟨C, hC⟩ := hL_cont.bounded_above_of_compact_support (hφc.fderiv ℝ)
    have hmeas_deriv : StronglyMeasurable (fun p : ℝ × E ↦ fderiv ℝ φ p (1, 0)) :=
      (hL_cont.clm_apply continuous_const).stronglyMeasurable
    have hIoo_int : Integrable (fun p : ℝ × E ↦ ρ₀ p.2 * fderiv ℝ φ p (1, 0))
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) := by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤)).integrable
      have hdom : Integrable (fun p : ℝ × E ↦ (1 : ℝ) * (C * ‖ρ₀ p.2‖))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod μ) :=
        h1.mul_prod (hint.norm.const_mul C)
      refine hdom.mono' ?_ ?_
      · exact (hint.aestronglyMeasurable.comp_snd).mul hmeas_deriv.aestronglyMeasurable
      · filter_upwards with ⟨t, x⟩
        rw [Real.norm_eq_abs, abs_mul, one_mul, mul_comm C]
        have hle : ‖fderiv ℝ φ (t, x) (1, 0)‖ ≤ C := by
          refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
          have hnorm : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp
          rw [hnorm, mul_one]
          exact hC (t, x)
        exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hle) (norm_nonneg (ρ₀ x))
    have hpt : ∀ t x, fderiv ℝ φ (t, x) (ρ₀ x, (0 : E)) = ρ₀ x * fderiv ℝ φ (t, x) (1, 0) := by
      intro t x
      have hpair : (ρ₀ x, (0 : E)) = ρ₀ x • ((1 : ℝ), (0 : E)) :=
        Prod.ext (by simp) (by simp)
      rw [hpair, map_smul, smul_eq_mul]
    simp only [Pi.zero_apply]
    simp_rw [hpt]
    rw [integral_integral_swap hIoo_int]
    have hftc : ∀ x, ∫ t in Ioo (0 : ℝ) 1, ρ₀ x * fderiv ℝ φ (t, x) (1, 0) =
        ρ₀ x * (φ (1, x) - φ (0, x)) := by
      intro x
      rw [integral_const_mul]
      congr 1
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ φ (t, x))
        (fun t _ ↦ (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x)))
        (((hL_cont.clm_apply continuous_const).comp
          (continuous_id.prodMk continuous_const)).intervalIntegrable 0 1)
    simp_rw [hftc]
    have hsub_eq : (fun x ↦ ρ₀ x * (φ (1, x) - φ (0, x))) =
        fun x ↦ φ (1, x) * ρ₀ x - φ (0, x) * ρ₀ x := by
      ext x; ring
    rw [hsub_eq]
    obtain ⟨M, hM⟩ := hφ.continuous.bounded_above_of_compact_support hφc
    have hi1 : Integrable (fun x ↦ φ (1, x) * ρ₀ x) μ :=
      (hint.norm.const_mul M).mono'
        ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hint.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM (1, x)) (norm_nonneg _))
    have hi0 : Integrable (fun x ↦ φ (0, x) * ρ₀ x) μ :=
      (hint.norm.const_mul M).mono'
        ((hφ.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul
          hint.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hM (0, x)) (norm_nonneg _))
    exact integral_sub hi1 hi0

/-- Benamou–Brenier dynamical squared 2-Wasserstein distance
`⨅ ρ m (_ : IsContinuitySolution μ ρ₀ ρ₁ ρ m), 2 * continuousKineticAction μ ρ m`. -/
def benamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (ρ₀ ρ₁ : E → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → E → ℝ) (m : ℝ → E → E) (_ : IsContinuitySolution μ ρ₀ ρ₁ ρ m),
    2 * continuousKineticAction μ ρ m

/-- Definitional unfolding of `benamouBrenierW2Sq`. -/
theorem benamouBrenierW2Sq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (ρ₀ ρ₁ : E → ℝ) :
    benamouBrenierW2Sq μ ρ₀ ρ₁ =
      ⨅ (ρ : ℝ → E → ℝ) (m : ℝ → E → E) (_ : IsContinuitySolution μ ρ₀ ρ₁ ρ m),
        2 * continuousKineticAction μ ρ m := by
  rfl

/-- Any weak continuity solution connecting `ρ₀` and `ρ₁` upper-bounds `benamouBrenierW2Sq`. -/
theorem benamouBrenierW2Sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ρ₀ ρ₁ : E → ℝ}
    {ρ : ℝ → E → ℝ} {m : ℝ → E → E} (h : IsContinuitySolution μ ρ₀ ρ₁ ρ m) :
    benamouBrenierW2Sq μ ρ₀ ρ₁ ≤ 2 * continuousKineticAction μ ρ m :=
  iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ h))

/-- A uniform lower bound over all weak continuity solutions lower-bounds `benamouBrenierW2Sq`. -/
theorem le_benamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {ρ₀ ρ₁ : E → ℝ} {a : ℝ≥0∞}
    (ha : ∀ ρ m, IsContinuitySolution μ ρ₀ ρ₁ ρ m → a ≤ 2 * continuousKineticAction μ ρ m) :
    a ≤ benamouBrenierW2Sq μ ρ₀ ρ₁ :=
  le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun h ↦ ha ρ m h

/-- Self-distance vanishes for any probability density `ρ₀`. -/
theorem benamouBrenierW2Sq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    {ρ₀ : E → ℝ} (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) (hρ₀_int : ∫ x, ρ₀ x ∂μ = 1) :
    benamouBrenierW2Sq μ ρ₀ ρ₀ = 0 := by
  refine le_antisymm ?_ zero_le
  calc
    benamouBrenierW2Sq μ ρ₀ ρ₀
      ≤ 2 * continuousKineticAction μ (fun _ ↦ ρ₀) 0 :=
        benamouBrenierW2Sq_le (isContinuitySolution_const μ hρ₀_nn hρ₀_int)
    _ = 0 := by
        rw [continuousKineticAction_eq_zero_of_zero μ (fun _ _ ↦ ae_of_all _ hρ₀_nn), mul_zero]

/-- Dual lower bound for `benamouBrenierW2Sq` via `C_c^1(E)` test functions with bounded
derivative. -/
theorem dual_sq_le_benamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    (ρ₀ ρ₁ : E → ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    {L : ℝ} (hL_pos : 0 < L) (hL : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L) :
    ENNReal.ofReal (((∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ)) ^ 2 / L ^ 2) ≤
      benamouBrenierW2Sq μ ρ₀ ρ₁ := by
  refine le_benamouBrenierW2Sq fun ρ m h ↦ ?_
  set D : ℝ := |(∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ)|
  have hD_sq : ((∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ)) ^ 2 = D ^ 2 := by
    simp [D]
  rw [hD_sq]
  rcases eq_or_lt_of_le (abs_nonneg ((∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ))) with
    hD0 | hD_pos
  · have hDz : D = 0 := hD0.symm
    rw [hDz]
    simp
  rcases eq_or_ne (continuousKineticAction μ ρ m) ⊤ with hA_top | hA_ne_top
  · simp [hA_top]
  set K : Set E := tsupport ψ
  have hK_comp : IsCompact K := hψc.isCompact
  have hIK_comp : IsCompact (Icc (0 : ℝ) 1 ×ˢ K) := isCompact_Icc.prod hK_comp
  have hm_int : IntegrableOn (fun p : ℝ × E ↦ m p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ K)
      (volume.prod μ) :=
    (h.locallyIntegrable_momentum.integrableOn_compact_subset
      (prod_mono subset_rfl (subset_univ K)) hIK_comp).mono_set
      (prod_mono Ioo_subset_Icc_self subset_rfl)
  have hprod_meas : (volume.prod μ).restrict (Ioo (0 : ℝ) 1 ×ˢ K) =
      (volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.restrict K) := by
    rw [← Measure.prod_restrict]
  rw [IntegrableOn, hprod_meas] at hm_int
  have hL_int : Integrable (fun p : ℝ × E ↦ L * ‖m p.1 p.2‖)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.restrict K)) :=
    hm_int.norm.const_mul L
  have hD_le : ENNReal.ofReal D ≤
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (L * ‖m t x‖) ∂μ := by
    have hD_real : D ≤ ∫ t in Ioo (0 : ℝ) 1, ∫ x in K, L * ‖m t x‖ ∂μ := by
      have hid := h.integral_fderiv_momentum_eq_sub hψ hψc
      have hfd_eq : ∀ t, (∫ x, fderiv ℝ ψ x (m t x) ∂μ) =
          ∫ x in K, fderiv ℝ ψ x (m t x) ∂μ := fun t ↦ by
        rw [← setIntegral_univ (f := fun x ↦ fderiv ℝ ψ x (m t x)),
          setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (subset_univ K)]
        intro x hx
        simp [fderiv_of_notMem_tsupport ℝ hx.2]
      simp_rw [hfd_eq] at hid
      have hfd_int : Integrable (fun p : ℝ × E ↦ fderiv ℝ ψ p.2 (m p.1 p.2))
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (μ.restrict K)) := by
        refine hL_int.mono' ?_ ?_
        · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            (((hψ.continuous_fderiv one_ne_zero).comp continuous_snd).aestronglyMeasurable.prodMk
              hm_int.aestronglyMeasurable)
        · filter_upwards with ⟨t, x⟩
          exact (ContinuousLinearMap.le_opNorm (fderiv ℝ ψ x) (m t x)).trans
            (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
      have h1 : D ≤ ∫ t in Ioo (0 : ℝ) 1, ‖∫ x in K, fderiv ℝ ψ x (m t x) ∂μ‖ := by
        simpa [D, ← hid, Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t ↦ ∫ x in K, fderiv ℝ ψ x (m t x) ∂μ)
      have h2 : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          ‖∫ x in K, fderiv ℝ ψ x (m t x) ∂μ‖ ≤ ∫ x in K, L * ‖m t x‖ ∂μ := by
        filter_upwards [hfd_int.prod_right_ae, hL_int.prod_right_ae] with t ht_fd ht_L
        refine (norm_integral_le_integral_norm _).trans ?_
        refine integral_mono ht_fd.norm ht_L fun x ↦ ?_
        exact (ContinuousLinearMap.le_opNorm (fderiv ℝ ψ x) (m t x)).trans
          (mul_le_mul_of_nonneg_right (hL x) (norm_nonneg _))
      exact h1.trans (integral_mono_ae hfd_int.integral_prod_left.norm hL_int.integral_prod_left h2)
    have hD_enn : ENNReal.ofReal D ≤
        ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ∫ x in K, L * ‖m t x‖ ∂μ) :=
      ENNReal.ofReal_le_ofReal hD_real
    refine hD_enn.trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal hL_int.integral_prod_left]
    · refine lintegral_mono_ae ?_
      filter_upwards [hL_int.prod_right_ae] with t ht_int
      rw [ofReal_integral_eq_lintegral_ofReal ht_int
        (ae_of_all _ fun _ ↦ mul_nonneg hL_pos.le (norm_nonneg _))]
      exact setLIntegral_le_lintegral K _
    · filter_upwards [hL_int.prod_right_ae] with t _
      exact integral_nonneg fun _ ↦ mul_nonneg hL_pos.le (norm_nonneg _)
  have hα_bound : ∀ α : ℝ, 0 < α →
      ENNReal.ofReal D ≤ ENNReal.ofReal ((α / 2) * L ^ 2) +
        ENNReal.ofReal α⁻¹ * continuousKineticAction μ ρ m := by
    intro α hα
    refine hD_le.trans ?_
    have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
        ENNReal.ofReal (L * ‖m t x‖) ≤
          ENNReal.ofReal ((α / 2) * L ^ 2 * ρ t x) +
            ENNReal.ofReal α⁻¹ * kineticEnergyIntegrand (ρ t x) (m t x) := by
      intro t ht x
      have hr : 0 ≤ ρ t x := h.nonneg t (Ioo_subset_Icc_self ht) x
      rcases hr.eq_or_lt with hr0 | hr_pos
      · by_cases hm0 : m t x = 0
        · simp [← hr0, hm0]
        · rw [← hr0, kineticEnergyIntegrand_zero_of_ne_zero hm0,
            ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 hα)).ne']
          exact le_top
      · rw [kineticEnergyIntegrand_of_pos hr_pos,
          ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hsq : 0 ≤ (α * L * ρ t x - ‖m t x‖) ^ 2 / (2 * α * ρ t x) := by positivity
        have hid : (α / 2) * L ^ 2 * ρ t x + α⁻¹ * (‖m t x‖ ^ 2 / (2 * ρ t x)) - L * ‖m t x‖ =
            (α * L * ρ t x - ‖m t x‖) ^ 2 / (2 * α * ρ t x) := by
          field_simp
          ring
        linarith
    have htime : ∀ t ∈ Ioo (0 : ℝ) 1,
        (∫⁻ x, ENNReal.ofReal (L * ‖m t x‖) ∂μ) ≤
          ENNReal.ofReal ((α / 2) * L ^ 2) +
            ENNReal.ofReal α⁻¹ * continuousKineticEnergy μ (ρ t) (m t) := by
      intro t ht
      have hρt : Integrable (ρ t) μ := h.integrable (Ioo_subset_Icc_self ht)
      have hae : AEMeasurable (fun x ↦ ENNReal.ofReal ((α / 2) * L ^ 2 * ρ t x)) μ :=
        (hρt.aestronglyMeasurable.aemeasurable.const_mul _).ennreal_ofReal
      calc
        (∫⁻ x, ENNReal.ofReal (L * ‖m t x‖) ∂μ)
          ≤ ∫⁻ x, (ENNReal.ofReal ((α / 2) * L ^ 2 * ρ t x) +
              ENNReal.ofReal α⁻¹ * kineticEnergyIntegrand (ρ t x) (m t x)) ∂μ :=
            lintegral_mono (hpt t ht)
        _ = (∫⁻ x, ENNReal.ofReal ((α / 2) * L ^ 2 * ρ t x) ∂μ) +
              ∫⁻ x, ENNReal.ofReal α⁻¹ * kineticEnergyIntegrand (ρ t x) (m t x) ∂μ :=
            lintegral_add_left' hae _
        _ = ENNReal.ofReal ((α / 2) * L ^ 2) +
              ENNReal.ofReal α⁻¹ * continuousKineticEnergy μ (ρ t) (m t) := by
            congr 1
            · rw [← ofReal_integral_eq_lintegral_ofReal (hρt.const_mul _)
                (ae_of_all _ fun x ↦ mul_nonneg (by positivity)
                  (h.nonneg t (Ioo_subset_Icc_self ht) x)),
                integral_const_mul, h.integral_eq_one t (Ioo_subset_Icc_self ht), mul_one]
            · exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    calc
      (∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ x, ENNReal.ofReal (L * ‖m t x‖) ∂μ)
        ≤ ∫⁻ t in Ioo (0 : ℝ) 1, (ENNReal.ofReal ((α / 2) * L ^ 2) +
            ENNReal.ofReal α⁻¹ * continuousKineticEnergy μ (ρ t) (m t)) :=
          setLIntegral_mono' measurableSet_Ioo htime
      _ = (∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal ((α / 2) * L ^ 2)) +
            ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal α⁻¹ * continuousKineticEnergy μ (ρ t) (m t) :=
          lintegral_add_left measurable_const _
      _ = ENNReal.ofReal ((α / 2) * L ^ 2) +
            ENNReal.ofReal α⁻¹ * continuousKineticAction μ ρ m := by
          congr 1
          · simp [lintegral_const]
          · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, continuousKineticAction_def,
              Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hreal_bound : ∀ α : ℝ, 0 < α →
      D ≤ (α / 2) * L ^ 2 + α⁻¹ * (continuousKineticAction μ ρ m).toReal := by
    intro α hα
    have henn := hα_bound α hα
    rw [← ENNReal.ofReal_toReal hA_ne_top, ← ENNReal.ofReal_mul (inv_nonneg.2 hα.le),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at henn
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 henn
  have hα0 : 0 < D / L ^ 2 := div_pos hD_pos (sq_pos_of_pos hL_pos)
  have hspec := hreal_bound (D / L ^ 2) hα0
  have hsimp : (D / L ^ 2 / 2) * L ^ 2 + (D / L ^ 2)⁻¹ * (continuousKineticAction μ ρ m).toReal =
      D / 2 + (L ^ 2 / D) * (continuousKineticAction μ ρ m).toReal := by
    have hL0 : L ≠ 0 := hL_pos.ne'
    field_simp
  rw [hsimp] at hspec
  have hD_sq_le : D ^ 2 / L ^ 2 ≤ 2 * (continuousKineticAction μ ρ m).toReal := by
    have hD2 : D / 2 ≤ (L ^ 2 / D) * (continuousKineticAction μ ρ m).toReal := by linarith
    have hmul : 2 * D * (D / 2) ≤ 2 * D * ((L ^ 2 / D) * (continuousKineticAction μ ρ m).toReal) :=
      mul_le_mul_of_nonneg_left hD2 (by positivity)
    have hD_sq : D ^ 2 ≤ 2 * (continuousKineticAction μ ρ m).toReal * L ^ 2 := by
      have hD0 : D ≠ 0 := hD_pos.ne'
      calc
        D ^ 2 = 2 * D * (D / 2) := by ring
        _ ≤ 2 * D * ((L ^ 2 / D) * (continuousKineticAction μ ρ m).toReal) := hmul
        _ = 2 * (continuousKineticAction μ ρ m).toReal * L ^ 2 := by field_simp
    exact (div_le_iff₀ (sq_pos_of_pos hL_pos)).2 hD_sq
  calc
    ENNReal.ofReal (D ^ 2 / L ^ 2)
      ≤ ENNReal.ofReal (2 * (continuousKineticAction μ ρ m).toReal) :=
        ENNReal.ofReal_le_ofReal hD_sq_le
    _ = 2 * continuousKineticAction μ ρ m := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA_ne_top]

/-- Non-collapse: if some `ψ ∈ C_c^1(E)` separates the integrals of `ρ₀` and `ρ₁`, then
`0 < benamouBrenierW2Sq μ ρ₀ ρ₁`. -/
theorem benamouBrenierW2Sq_pos_of_ne_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    (ρ₀ ρ₁ : E → ℝ) {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hne : ∫ x, ψ x * ρ₁ x ∂μ ≠ ∫ x, ψ x * ρ₀ x ∂μ) :
    0 < benamouBrenierW2Sq μ ρ₀ ρ₁ := by
  obtain ⟨C, hC⟩ := (hψ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hψc.fderiv ℝ)
  let L : ℝ := max C 1
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos (le_max_right C 1)
  have hL : ∀ x, ‖fderiv ℝ ψ x‖ ≤ L := fun x ↦ (hC x).trans (le_max_left C 1)
  have hsub_ne : (∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ) ≠ 0 := sub_ne_zero.2 hne
  have hpos : 0 < ((∫ x, ψ x * ρ₁ x ∂μ) - (∫ x, ψ x * ρ₀ x ∂μ)) ^ 2 / L ^ 2 :=
    div_pos (sq_pos_of_ne_zero hsub_ne) (sq_pos_of_pos hL_pos)
  exact (ENNReal.ofReal_pos.2 hpos).trans_le
    (dual_sq_le_benamouBrenierW2Sq μ ρ₀ ρ₁ hψ hψc hL_pos hL)

end ContinuitySolution

/-! ### 4. General concave-flux-constrained dynamical optimal transport -/

section FluxConstrained

/-- A weak continuity solution `(ρ, m)` constrained by a flux bound `‖m t x‖ ≤ Q (ρ t x)` on
`[0, 1] × E`. -/
structure IsFluxConstrainedContinuitySolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Q : ℝ → ℝ) (ρ₀ ρ₁ : E → ℝ)
    (ρ : ℝ → E → ℝ) (m : ℝ → E → E) : Prop where
  /-- Underlying weak continuity solution. -/
  toIsContinuitySolution : IsContinuitySolution μ ρ₀ ρ₁ ρ m
  /-- Pointwise flux constraint `‖m t x‖ ≤ Q (ρ t x)` on `[0, 1] × E`. -/
  flux_le : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖m t x‖ ≤ Q (ρ t x)

/-- Characterization of `IsFluxConstrainedContinuitySolution` as a weak continuity solution
satisfying the pointwise flux bound. -/
theorem isFluxConstrainedContinuitySolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Q : ℝ → ℝ) (ρ₀ ρ₁ : E → ℝ)
    (ρ : ℝ → E → ℝ) (m : ℝ → E → E) :
    IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ ρ m ↔
      IsContinuitySolution μ ρ₀ ρ₁ ρ m ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, ‖m t x‖ ≤ Q (ρ t x) :=
  ⟨fun h ↦ ⟨h.toIsContinuitySolution, h.flux_le⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Flux-constrained Benamou–Brenier squared 2-Wasserstein cost. -/
def fluxConstrainedBenamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Q : ℝ → ℝ) (ρ₀ ρ₁ : E → ℝ) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → E → ℝ) (m : ℝ → E → E) (_ : IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ ρ m),
    2 * continuousKineticAction μ ρ m

/-- Definitional unfolding of `fluxConstrainedBenamouBrenierW2Sq`. -/
theorem fluxConstrainedBenamouBrenierW2Sq_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) (Q : ℝ → ℝ) (ρ₀ ρ₁ : E → ℝ) :
    fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₁ =
      ⨅ (ρ : ℝ → E → ℝ) (m : ℝ → E → E) (_ : IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ ρ m),
        2 * continuousKineticAction μ ρ m := by
  rfl

/-- Any flux-constrained solution upper-bounds `fluxConstrainedBenamouBrenierW2Sq`. -/
theorem fluxConstrainedBenamouBrenierW2Sq_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Q : ℝ → ℝ} {ρ₀ ρ₁ : E → ℝ}
    {ρ : ℝ → E → ℝ} {m : ℝ → E → E}
    (h : IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ ρ m) :
    fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₁ ≤ 2 * continuousKineticAction μ ρ m :=
  iInf_le_of_le ρ (iInf_le_of_le m (iInf_le _ h))

/-- A uniform lower bound over all flux-constrained solutions lower-bounds
`fluxConstrainedBenamouBrenierW2Sq`. -/
theorem le_fluxConstrainedBenamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Q : ℝ → ℝ} {ρ₀ ρ₁ : E → ℝ} {a : ℝ≥0∞}
    (ha : ∀ ρ m, IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ ρ m →
      a ≤ 2 * continuousKineticAction μ ρ m) :
    a ≤ fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₁ :=
  le_iInf fun ρ ↦ le_iInf fun m ↦ le_iInf fun h ↦ ha ρ m h

/-- The unconstrained Benamou–Brenier squared 2-Wasserstein distance is bounded above by any
flux-constrained dynamical transport cost. -/
theorem benamouBrenierW2Sq_le_fluxConstrainedBenamouBrenierW2Sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) (Q : ℝ → ℝ) (ρ₀ ρ₁ : E → ℝ) :
    benamouBrenierW2Sq μ ρ₀ ρ₁ ≤ fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₁ :=
  le_fluxConstrainedBenamouBrenierW2Sq fun _ _ h ↦ benamouBrenierW2Sq_le h.toIsContinuitySolution

/-- Convexity of the `Q`-flux-constrained continuity solution set when `Q` is concave
on `[0, ∞)`. -/
theorem convex_isFluxConstrainedContinuitySolution_set {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] {Q : ℝ → ℝ} (hQ : ConcaveOn ℝ (Ici (0 : ℝ)) Q)
    (ρ₀ ρ₁ : E → ℝ) :
    Convex ℝ
      { p : (ℝ → E → ℝ) × (ℝ → E → E) |
        IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₁ p.1 p.2 } := by
  rintro ⟨ρₐ, mₐ⟩ hₐ ⟨ρ_b, m_b⟩ h_b a b ha hb hab
  rw [mem_ofPred_eq] at hₐ h_b ⊢
  refine ⟨convex_isContinuitySolution_set μ ρ₀ ρ₁ hₐ.toIsContinuitySolution
    h_b.toIsContinuitySolution ha hb hab, fun t ht x ↦ ?_⟩
  change ‖a • mₐ t x + b • m_b t x‖ ≤ Q (a * ρₐ t x + b * ρ_b t x)
  calc
    ‖a • mₐ t x + b • m_b t x‖
      ≤ ‖a • mₐ t x‖ + ‖b • m_b t x‖ := norm_add_le _ _
    _ = a * ‖mₐ t x‖ + b * ‖m_b t x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * Q (ρₐ t x) + b * Q (ρ_b t x) :=
        add_le_add (mul_le_mul_of_nonneg_left (hₐ.flux_le t ht x) ha)
          (mul_le_mul_of_nonneg_left (h_b.flux_le t ht x) hb)
    _ ≤ Q (a * ρₐ t x + b * ρ_b t x) := by
        have hconc := hQ.2 (hₐ.toIsContinuitySolution.nonneg t ht x)
          (h_b.toIsContinuitySolution.nonneg t ht x) ha hb hab
        simpa [smul_eq_mul] using hconc

/-- Any probability density `ρ₀` with `0 ≤ Q (ρ₀ x)` yields a stationary flux-constrained
continuity solution connecting `ρ₀` to itself. -/
theorem isFluxConstrainedContinuitySolution_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [SigmaFinite μ] (Q : ℝ → ℝ) {ρ₀ : E → ℝ}
    (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) (hρ₀_int : ∫ x, ρ₀ x ∂μ = 1) (hQ : ∀ x, 0 ≤ Q (ρ₀ x)) :
    IsFluxConstrainedContinuitySolution μ Q ρ₀ ρ₀ (fun _ ↦ ρ₀) 0 :=
  ⟨isContinuitySolution_const μ hρ₀_nn hρ₀_int, fun _ _ x ↦ by simpa using hQ x⟩

/-- Flux-constrained self-distance vanishes whenever `0 ≤ Q (ρ₀ x)` pointwise. -/
theorem fluxConstrainedBenamouBrenierW2Sq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [SigmaFinite μ]
    (Q : ℝ → ℝ) {ρ₀ : E → ℝ} (hρ₀_nn : ∀ x, 0 ≤ ρ₀ x) (hρ₀_int : ∫ x, ρ₀ x ∂μ = 1)
    (hQ : ∀ x, 0 ≤ Q (ρ₀ x)) :
    fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₀ = 0 := by
  refine le_antisymm ?_ zero_le
  calc
    fluxConstrainedBenamouBrenierW2Sq μ Q ρ₀ ρ₀
      ≤ 2 * continuousKineticAction μ (fun _ ↦ ρ₀) 0 :=
        fluxConstrainedBenamouBrenierW2Sq_le
          (isFluxConstrainedContinuitySolution_const μ Q hρ₀_nn hρ₀_int hQ)
    _ = 0 := by
        rw [continuousKineticAction_eq_zero_of_zero μ (fun _ _ ↦ ae_of_all _ hρ₀_nn), mul_zero]

end FluxConstrained

/-! ### 5. Generalized McCann displacement interpolation -/

section DisplacementInterpolation

/-- Generalized McCann displacement interpolation `((1 - t) • id + t • T)_# μ₀` on any measurable
real vector space. -/
def displacementInterpolation {E : Type*} [AddCommMonoid E] [Module ℝ E] [MeasurableSpace E]
    (μ₀ : Measure E) (T : E → E) (t : ℝ) : Measure E :=
  μ₀.map fun x ↦ (1 - t) • x + t • T x

/-- Definitional unfolding of `displacementInterpolation`. -/
theorem displacementInterpolation_def {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (T : E → E) (t : ℝ) :
    displacementInterpolation μ₀ T t = μ₀.map fun x ↦ (1 - t) • x + t • T x := by
  rfl

/-- At `t = 0`, displacement interpolation recovers `μ₀`. -/
@[simp]
theorem displacementInterpolation_zero {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (T : E → E) :
    displacementInterpolation μ₀ T 0 = μ₀ := by
  simp [displacementInterpolation_def]

/-- At `t = 1`, displacement interpolation equals the pushforward `μ₀.map T`. -/
@[simp]
theorem displacementInterpolation_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (T : E → E) :
    displacementInterpolation μ₀ T 1 = μ₀.map T := by
  simp [displacementInterpolation_def]

/-- Displacement interpolation along the identity map fixes `μ₀` for every `t`. -/
@[simp]
theorem displacementInterpolation_id {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] (μ₀ : Measure E) (t : ℝ) :
    displacementInterpolation μ₀ id t = μ₀ := by
  have hfun : (fun x : E ↦ (1 - t) • x + t • id x) = id := by
    ext x
    simp [← add_smul]
  rw [displacementInterpolation_def, hfun, Measure.map_id]

/-- Displacement interpolation of a probability measure along an a.e.-measurable map is a
probability measure. -/
theorem displacementInterpolation_isProbabilityMeasure {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableConstSMul ℝ E]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀] {T : E → E} (hT : AEMeasurable T μ₀) (t : ℝ) :
    IsProbabilityMeasure (displacementInterpolation μ₀ T t) := by
  have hmeas : AEMeasurable (fun x : E ↦ (1 - t) • x + t • T x) μ₀ :=
    (aemeasurable_id.const_smul (1 - t)).add (hT.const_smul t)
  exact ⟨by
    rw [displacementInterpolation_def, Measure.map_apply_of_aemeasurable hmeas MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

end DisplacementInterpolation

/-! ### 6. Non-vacuity and non-collapse benchmarks -/

section Examples

example :
    IsContinuitySolution (volume : Measure ℝ)
      (Set.indicator (Icc (0 : ℝ) 1) 1) (Set.indicator (Icc (0 : ℝ) 1) 1)
      (fun _ ↦ Set.indicator (Icc (0 : ℝ) 1) 1) 0 ∧
    benamouBrenierW2Sq (volume : Measure ℝ)
      (Set.indicator (Icc (0 : ℝ) 1) 1) (Set.indicator (Icc (0 : ℝ) 1) 1) = 0 := by
  have hnn : ∀ x : ℝ, 0 ≤ Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x :=
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  have hint : ∫ x : ℝ, Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x = 1 := by
    rw [integral_indicator measurableSet_Icc]
    simp
  exact ⟨isContinuitySolution_const volume hnn hint, benamouBrenierW2Sq_self volume hnn hint⟩

example :
    0 < benamouBrenierW2Sq (volume : Measure ℝ)
      (Set.indicator (Icc (0 : ℝ) 1) 1) (Set.indicator (Icc (3 : ℝ) 4) 1) := by
  let ψ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hψ : ContDiff ℝ 1 ψ := ψ.contDiff (n := 1)
  have hψc : HasCompactSupport ψ := ψ.hasCompactSupport
  have h01 : ∫ x : ℝ, ψ x * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x = 1 := by
    have hcongr : (fun x : ℝ ↦ ψ x * Set.indicator (Icc (0 : ℝ) 1) (1 : ℝ → ℝ) x) =
        Set.indicator (Icc (0 : ℝ) 1) 1 := by
      ext x
      by_cases hx : x ∈ Icc (0 : ℝ) 1
      · have hball : x ∈ closedBall (1 / 2 : ℝ) (1 / 2) := by
          rw [mem_closedBall, Real.dist_eq, abs_le]
          constructor <;> linarith [hx.1, hx.2]
        simp [ψ.one_of_mem_closedBall hball, hx]
      · simp [hx]
    rw [hcongr, integral_indicator measurableSet_Icc]
    simp
  have h34 : ∫ x : ℝ, ψ x * Set.indicator (Icc (3 : ℝ) 4) (1 : ℝ → ℝ) x = 0 := by
    have hzero : (fun x : ℝ ↦ ψ x * Set.indicator (Icc (3 : ℝ) 4) (1 : ℝ → ℝ) x) = 0 := by
      ext x
      by_cases hx : x ∈ Icc (3 : ℝ) 4
      · have hnot : x ∉ ball (1 / 2 : ℝ) 1 := by
          intro hmem
          rw [mem_ball, Real.dist_eq, abs_lt] at hmem
          linarith [hx.1, hmem.2]
        have hψ0 : ψ x = 0 := Function.notMem_support.1 (by rwa [ψ.support_eq])
        simp [hψ0]
      · simp [hx]
    simp [hzero]
  exact benamouBrenierW2Sq_pos_of_ne_integral volume _ _ hψ hψc (by rw [h01, h34]; norm_num)

end Examples

end PaperLib.MeasureTheory
