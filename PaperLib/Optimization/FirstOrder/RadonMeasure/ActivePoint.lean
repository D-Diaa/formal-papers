/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.RadonMeasure.Basic

import PaperLib.MeasureTheory.Measure.VagueCompactness

/-!
# Primal-Dual-Active-Point Optimization and Convergence Rates on Radon Measures

Develops the Primal-Dual-Active-Point (PDAP) algorithm for Tikhonov–Radon variational
regularization over `MeasureTheory.FiniteMeasure K` and establishes its quantitative sublinear,
dual-violation, finite-stopping, asymptotic linear, and weak* cluster-point convergence theory.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Optimization.radonDualMax`, `PaperLib.Optimization.radonDualViolation`,
  `PaperLib.Optimization.radonInfVal`, `PaperLib.Optimization.radonResidual`.
- `PaperLib.Optimization.SparseIterate`, `PaperLib.Optimization.SparseIterate.toMeasure`,
  `PaperLib.Optimization.pdapInit`, `PaperLib.Optimization.pdapStep`,
  `PaperLib.Optimization.pdapIter`.

## Main results

- `PaperLib.Optimization.radonDual_le_radonDualMax`,
  `PaperLib.Optimization.exists_eq_radonDualMax`, `PaperLib.Optimization.radonDualMax_le_iff`,
  `PaperLib.Optimization.radonDualViolation_nonneg`,
  `PaperLib.Optimization.radonDualViolation_eq_zero_iff`,
  `PaperLib.Optimization.radonObjective_nonneg`,
  `PaperLib.Optimization.bddBelow_range_radonObjective`,
  `PaperLib.Optimization.radonInfVal_le_radonObjective`,
  `PaperLib.Optimization.radonResidual_nonneg`,
  `PaperLib.Optimization.radonObjective_le_zero_of_integral_sub_dual_eq_zero`,
  `PaperLib.Optimization.radonResidual_le_mul_radonDualViolation`.
- `PaperLib.Optimization.pdapIter_weights_pos`,
  `PaperLib.Optimization.pdapIter_isMinOn_activeSetObjective`,
  `PaperLib.Optimization.pdapIter_integral_sub_dual_eq_zero`,
  `PaperLib.Optimization.radonObjective_pdapIter_succ_le`,
  `PaperLib.Optimization.radonObjective_pdapIter_le_zero`,
  `PaperLib.Optimization.mass_pdapIter_le`.
- `PaperLib.Optimization.radonObjective_pdapIter_succ_le_of_lt_dualViolation`,
  `PaperLib.Optimization.radonObjective_pdapIter_zero_succ_le_quad`,
  `PaperLib.Optimization.radonResidual_pdapIter_zero_le_div_add_two`,
  `PaperLib.Optimization.exists_radonResidual_pdapIter_zero_le_div`,
  `PaperLib.Optimization.tendsto_radonDualViolation_pdapIter_zero`,
  `PaperLib.Optimization.exists_pdapIter_stopping`.
- `PaperLib.Optimization.exists_radonResidual_pdapIter_zero_succ_le_mul`,
  `PaperLib.Optimization.exists_geometric_radonResidual_pdapIter_zero_of_error_bound`,
  `PaperLib.Optimization.isMin_of_clusterPt_pdapIter_zero`,
  `PaperLib.Optimization.isMin_of_subseq_tendsto_pdapIter_zero`,
  `PaperLib.Optimization.exists_subseq_tendsto_pdapIter_zero`,
  `PaperLib.Optimization.exists_subseq_tendsto_and_isMin_pdapIter_zero`.

## References

- Vladimir I. Bogachev, *Measure Theory*, Springer (2007), DOI `10.1007/978-3-540-34514-5`.
- Patrick Billingsley, *Convergence of Probability Measures*, Wiley Series in Probability and
  Statistics, Wiley (1999), DOI `10.1002/9780470316962`.
- Kristian Bredies and Hanna Katriina Pikkarainen, *Inverse problems in spaces of measures*,
  ESAIM: Control, Optimisation and Calculus of Variations (2013), DOI `10.1051/cocv/2011205`.
- Vincent Duval and Gabriel Peyré, *Exact Support Recovery for Sparse Spikes Deconvolution*,
  Foundations of Computational Mathematics (2015), DOI `10.1007/s10208-014-9228-6`.
-/

public section
noncomputable section

open Filter Set Topology MeasureTheory
open PaperLib.MeasureTheory
open scoped ENNReal NNReal BoundedContinuousFunction CompactlySupported

namespace PaperLib.Optimization

/-! ### 1. Dual maxima, positive-part dual violation, and objective residual -/

private lemma real_univ_pos_of_ne_zero {K : Type*} [MeasurableSpace K] {μ : FiniteMeasure K}
    (hμ : μ ≠ 0) : 0 < (μ : Measure K).real Set.univ := by
  rcases eq_or_lt_of_le measureReal_nonneg with h0 | hpos
  · exfalso; apply hμ; apply FiniteMeasure.toMeasure_injective
    rw [FiniteMeasure.toMeasure_zero, ← Measure.measure_univ_eq_zero]
    exact ((ENNReal.toReal_eq_zero_iff _).mp h0.symm).resolve_right (measure_ne_top _ _)
  · exact hpos

section DualAndResidual

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Maximum value `sSup (Set.range (radonDual FStar d σ μ))` of the continuous dual potential
over `K`. -/
def radonDualMax (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) : ℝ :=
  sSup (Set.range (radonDual FStar d σ μ))

/-- Definitional unfolding of `radonDualMax`. -/
theorem radonDualMax_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ) (μ : FiniteMeasure K) :
    radonDualMax FStar d σ μ = sSup (Set.range (radonDual FStar d σ μ)) := by rfl

/-- Positive-part dual violation `max 0 (radonDualMax FStar d σ μ - α)` of a measure `μ`. -/
def radonDualViolation (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (μ : FiniteMeasure K) : ℝ :=
  max 0 (radonDualMax FStar d σ μ - α)

/-- Definitional unfolding of `radonDualViolation`. -/
theorem radonDualViolation_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    (μ : FiniteMeasure K) :
    radonDualViolation FStar d α σ μ = max 0 (radonDualMax FStar d σ μ - α) := by rfl

/-- Optimal objective value `sInf (Set.range (radonObjective FStar d α σ))` over
`FiniteMeasure K`. -/
def radonInfVal (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) : ℝ :=
  sInf (Set.range (radonObjective FStar d α σ))

/-- Definitional unfolding of `radonInfVal`. -/
theorem radonInfVal_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) :
    radonInfVal FStar d α σ = sInf (Set.range (radonObjective FStar d α σ)) := by rfl

/-- Objective optimality residual `radonObjective FStar d α σ μ - radonInfVal FStar d α σ`. -/
def radonResidual (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (μ : FiniteMeasure K) : ℝ :=
  radonObjective FStar d α σ μ - radonInfVal FStar d α σ

/-- Definitional unfolding of `radonResidual`. -/
theorem radonResidual_def (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (μ : FiniteMeasure K) :
    radonResidual FStar d α σ μ = radonObjective FStar d α σ μ - radonInfVal FStar d α σ := by rfl

@[simp, grind =] theorem radonDual_zero_zero (FStar : Y →L[ℝ] C(K, ℝ)) (σ : ℝ) :
    radonDual FStar 0 σ 0 = 0 := by rw [radonDual_def, radonMisfit_zero]; simp

private lemma bddAbove_range_radonDual (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ)
    (μ : FiniteMeasure K) : BddAbove (Set.range (radonDual FStar d σ μ)) :=
  (isCompact_range (radonDual FStar d σ μ).continuous).bddAbove

/-- Pointwise upper bound `radonDual FStar d σ μ x ≤ radonDualMax FStar d σ μ` on `K`. -/
theorem radonDual_le_radonDualMax (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ)
    (μ : FiniteMeasure K) (x : K) :
    radonDual FStar d σ μ x ≤ radonDualMax FStar d σ μ := by
  rw [radonDualMax_def]; exact le_csSup (bddAbove_range_radonDual FStar d σ μ) (mem_range_self x)

/-- On any nonempty compact space `K`, the continuous dual potential `radonDual FStar d σ μ`
attains its maximum `radonDualMax FStar d σ μ` at some `xHat : K`. -/
theorem exists_eq_radonDualMax [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ)
    (μ : FiniteMeasure K) :
    ∃ xHat : K, radonDual FStar d σ μ xHat = radonDualMax FStar d σ μ := by
  obtain ⟨xHat, -, hxHat⟩ :=
    isCompact_univ.exists_isMaxOn univ_nonempty (radonDual FStar d σ μ).continuous.continuousOn
  refine ⟨xHat, le_antisymm (radonDual_le_radonDualMax FStar d σ μ xHat) ?_⟩
  rw [radonDualMax_def]
  exact csSup_le (range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hxHat (mem_univ x))

/-- On a nonempty compact space `K`, `radonDualMax FStar d σ μ ≤ c` holds if and only if
`radonDual FStar d σ μ x ≤ c` for every `x : K`. -/
@[grind =] theorem radonDualMax_le_iff [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (σ : ℝ)
    (μ : FiniteMeasure K) {c : ℝ} :
    radonDualMax FStar d σ μ ≤ c ↔ ∀ x : K, radonDual FStar d σ μ x ≤ c := by
  rw [radonDualMax_def, csSup_le_iff (bddAbove_range_radonDual FStar d σ μ) (range_nonempty _),
    forall_mem_range]

@[simp, grind =] theorem radonDualMax_zero_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (σ : ℝ) :
    radonDualMax FStar 0 σ 0 = 0 := by
  obtain ⟨xHat, hxHat⟩ := exists_eq_radonDualMax FStar 0 σ 0
  rw [← hxHat, radonDual_zero_zero, ContinuousMap.zero_apply]

/-- The positive-part dual violation `radonDualViolation FStar d α σ μ` is always nonnegative. -/
theorem radonDualViolation_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    (μ : FiniteMeasure K) : 0 ≤ radonDualViolation FStar d α σ μ := by
  rw [radonDualViolation_def]; exact le_max_left 0 _

/-- On a nonempty compact space `K`, `radonDualViolation FStar d α σ μ = 0` holds if and only if
`radonDual FStar d σ μ x ≤ α` for all `x : K`. -/
@[grind =] theorem radonDualViolation_eq_zero_iff [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ : ℝ) (μ : FiniteMeasure K) :
    radonDualViolation FStar d α σ μ = 0 ↔ ∀ x : K, radonDual FStar d σ μ x ≤ α := by
  rw [radonDualViolation_def, max_eq_left_iff, sub_nonpos, radonDualMax_le_iff]

/-- Nonnegativity of `radonObjective FStar d α σ μ` whenever `0 ≤ α`. -/
theorem radonObjective_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α) (σ : ℝ)
    (μ : FiniteMeasure K) : 0 ≤ radonObjective FStar d α σ μ := by
  rw [radonObjective_def]; exact add_nonneg (by positivity) (mul_nonneg hα measureReal_nonneg)

/-- For `0 ≤ α`, the range of `radonObjective FStar d α σ` is bounded below. -/
theorem bddBelow_range_radonObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α)
    (σ : ℝ) : BddBelow (Set.range (radonObjective FStar d α σ)) :=
  ⟨0, by rintro _ ⟨μ, rfl⟩; exact radonObjective_nonneg FStar d hα σ μ⟩

/-- For `0 ≤ α`, the optimal value `radonInfVal FStar d α σ` is nonnegative. -/
theorem radonInfVal_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α) (σ : ℝ) :
    0 ≤ radonInfVal FStar d α σ := by
  rw [radonInfVal_def]
  exact le_csInf ⟨_, ⟨0, rfl⟩⟩ (by rintro _ ⟨μ, rfl⟩; exact radonObjective_nonneg FStar d hα σ μ)

/-- For `0 ≤ α`, `radonInfVal FStar d α σ` bounds `radonObjective FStar d α σ μ` from below. -/
theorem radonInfVal_le_radonObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α)
    (σ : ℝ) (μ : FiniteMeasure K) :
    radonInfVal FStar d α σ ≤ radonObjective FStar d α σ μ := by
  rw [radonInfVal_def]
  exact csInf_le (bddBelow_range_radonObjective FStar d hα σ) (mem_range_self μ)

/-- For `0 ≤ α`, the objective residual `radonResidual FStar d α σ μ` is nonnegative. -/
theorem radonResidual_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α) (σ : ℝ)
    (μ : FiniteMeasure K) : 0 ≤ radonResidual FStar d α σ μ := by
  rw [radonResidual_def]; exact sub_nonneg.mpr (radonInfVal_le_radonObjective FStar d hα σ μ)

/-- For `0 ≤ α`, the objective residual never exceeds the objective value itself. -/
theorem radonResidual_le_radonObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ} (hα : 0 ≤ α)
    (σ : ℝ) (μ : FiniteMeasure K) :
    radonResidual FStar d α σ μ ≤ radonObjective FStar d α σ μ := by
  rw [radonResidual_def]; linarith [radonInfVal_nonneg FStar d hα σ]

private lemma integrable_sub_radonDual (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    (μ ν : FiniteMeasure K) :
    Integrable (fun x : K ↦ α - radonDual FStar d σ ν x) (μ : Measure K) :=
  (continuous_const.sub (radonDual FStar d σ ν).continuous).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma mass_le_div_of_radonObjective_le (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ}
    (hα : 0 < α) (σ : ℝ) {μ : FiniteMeasure K} {B : ℝ} (hB : radonObjective FStar d α σ μ ≤ B) :
    (μ : Measure K).real Set.univ ≤ B / α := by
  rw [le_div_iff₀ hα]
  have hquad : 0 ≤ (1 / (2 * σ ^ 2)) * ‖radonForward FStar μ - d‖ ^ 2 := by positivity
  rw [radonObjective_def] at hB; linarith

/-- Whenever `σ ≠ 0` and the complementarity integral `∫ (α - φ_μ) dμ` vanishes, `μ` has objective
value at most `J(0) = radonObjective FStar d α σ 0`. -/
theorem radonObjective_le_zero_of_integral_sub_dual_eq_zero (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {μ : FiniteMeasure K}
    (hint : ∫ x, (α - radonDual FStar d σ μ x) ∂(μ : Measure K) = 0) :
    radonObjective FStar d α σ μ ≤ radonObjective FStar d α σ 0 := by
  have hsub := radonObjective_sub_eq FStar d α hσ 0 μ
  rw [FiniteMeasure.toMeasure_zero, integral_zero_measure, hint] at hsub
  have hquad : 0 ≤ (1 / (2 * σ ^ 2)) *
      ‖radonForward FStar 0 - radonForward FStar μ‖ ^ 2 := by positivity
  linarith

/-- If `μ ≠ 0` and `∫ (α - φ_μ) dμ = 0`, then the raw dual violation
`radonDualMax FStar d σ μ - α` is nonnegative. -/
theorem sub_nonneg_radonDualMax_of_integral_sub_dual_eq_zero
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) {μ : FiniteMeasure K} (hμ : μ ≠ 0)
    (hint : ∫ x, (α - radonDual FStar d σ μ x) ∂(μ : Measure K) = 0) :
    0 ≤ radonDualMax FStar d σ μ - α := by
  by_contra! hlt
  let c := α - radonDualMax FStar d σ μ
  have hc : 0 < c := sub_pos.mpr (by linarith)
  have hpt : ∀ x : K, c ≤ α - radonDual FStar d σ μ x := fun x ↦
    sub_le_sub_left (radonDual_le_radonDualMax FStar d σ μ x) α
  have hle : ∫ _x : K, c ∂(μ : Measure K) ≤
      ∫ x, (α - radonDual FStar d σ μ x) ∂(μ : Measure K) :=
    integral_mono (integrable_const c) (integrable_sub_radonDual FStar d α σ μ μ) hpt
  rw [integral_const, smul_eq_mul, hint] at hle
  linarith [mul_pos (real_univ_pos_of_ne_zero hμ) hc]

/-- Under `μ ≠ 0` and `∫ (α - φ_μ) dμ = 0`, the positive-part dual violation coincides with
`radonDualMax FStar d σ μ - α`. -/
theorem radonDualViolation_eq_sub_of_integral_sub_dual_eq_zero
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) {μ : FiniteMeasure K} (hμ : μ ≠ 0)
    (hint : ∫ x, (α - radonDual FStar d σ μ x) ∂(μ : Measure K) = 0) :
    radonDualViolation FStar d α σ μ = radonDualMax FStar d σ μ - α := by
  rw [radonDualViolation_def]
  exact max_eq_right (sub_nonneg_radonDualMax_of_integral_sub_dual_eq_zero FStar d α σ hμ hint)

/-- **Fundamental a posteriori dual-gap bound**: on a compact space `K` with `0 < α` and
`σ ≠ 0`, any measure `μ` satisfying `∫ (α - φ_μ) dμ = 0` obeys
`radonResidual FStar d α σ μ ≤ (radonObjective FStar d α σ 0 / α) *
radonDualViolation FStar d α σ μ`. -/
theorem radonResidual_le_mul_radonDualViolation (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α : ℝ} (hα : 0 < α) {σ : ℝ} (hσ : σ ≠ 0) {μ : FiniteMeasure K}
    (hint : ∫ x, (α - radonDual FStar d σ μ x) ∂(μ : Measure K) = 0) :
    radonResidual FStar d α σ μ ≤
      (radonObjective FStar d α σ 0 / α) * radonDualViolation FStar d α σ μ := by
  set J0 := radonObjective FStar d α σ 0
  set R := J0 / α
  set v := radonDualViolation FStar d α σ μ
  have hR_nn : 0 ≤ R := div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  have hv_nn : 0 ≤ v := radonDualViolation_nonneg FStar d α σ μ
  have hμ_le_J0 : radonObjective FStar d α σ μ ≤ J0 :=
    radonObjective_le_zero_of_integral_sub_dual_eq_zero FStar d α hσ hint
  rw [radonResidual_def, radonInfVal_def, sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
  rintro _ ⟨ν, rfl⟩
  rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add]
  rcases le_or_gt J0 (radonObjective FStar d α σ ν) with hJ0_le | hν_lt
  · linarith [mul_nonneg hR_nn hv_nn]
  · have hν_mass : (ν : Measure K).real Set.univ ≤ R :=
      mass_le_div_of_radonObjective_le FStar d hα σ hν_lt.le
    have hpt : ∀ x : K, -v ≤ α - radonDual FStar d σ μ x := fun x ↦ by
      have h1 := sub_le_sub_right (radonDual_le_radonDualMax FStar d σ μ x) α
      have h2 : radonDualMax FStar d σ μ - α ≤ v := by
        dsimp only [v]; rw [radonDualViolation_def]; exact le_max_right 0 _
      linarith
    have hint_le : ∫ _x : K, (-v) ∂(ν : Measure K) ≤
        ∫ x, (α - radonDual FStar d σ μ x) ∂(ν : Measure K) :=
      integral_mono (integrable_const (-v)) (integrable_sub_radonDual FStar d α σ ν μ) hpt
    rw [integral_const, smul_eq_mul] at hint_le
    have hsub := radonObjective_sub_eq FStar d α hσ ν μ
    rw [hint, sub_zero] at hsub
    have hquad : 0 ≤ (1 / (2 * σ ^ 2)) *
        ‖radonForward FStar ν - radonForward FStar μ‖ ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_right hν_mass hv_nn]

end DualAndResidual

/-! ### 2. Sparse iterates, PDAP step, and active-set invariants -/

/-- Finite atomic state bundling an active node count `count`, node tuple `nodes`, and intensity
weights `weights`. -/
structure SparseIterate (K : Type*) where
  /-- Number of candidate atoms in the iterate. -/
  count : ℕ
  /-- Active candidate node tuple in `K`. -/
  nodes : Fin count → K
  /-- Intensity weight vector associated with `nodes`. -/
  weights : Fin count → ℝ

namespace SparseIterate

/-- Finite nonnegative measure `FiniteMeasure.weightedDiracSum st.nodes st.weights` represented by
`st : SparseIterate K`. -/
def toMeasure {K : Type*} [MeasurableSpace K] (st : SparseIterate K) : FiniteMeasure K :=
  FiniteMeasure.weightedDiracSum st.nodes st.weights

/-- Definitional unfolding of `SparseIterate.toMeasure`. -/
theorem toMeasure_def {K : Type*} [MeasurableSpace K] (st : SparseIterate K) :
    st.toMeasure = FiniteMeasure.weightedDiracSum st.nodes st.weights := by rfl

@[simp, grind =] theorem toMeasure_mk {K : Type*} [MeasurableSpace K] (N : ℕ)
    (x : Fin N → K) (w : Fin N → ℝ) :
    (SparseIterate.mk N x w).toMeasure = FiniteMeasure.weightedDiracSum x w := by rfl

/-- Any `SparseIterate` with nonnegative weights induces an element of `FiniteMeasure.sparseCone K`.
-/
theorem toMeasure_mem_sparseCone {K : Type*} [MeasurableSpace K] {st : SparseIterate K}
    (hw : ∀ i, 0 ≤ st.weights i) : st.toMeasure ∈ FiniteMeasure.sparseCone K := by
  rw [toMeasure_def]; exact FiniteMeasure.weightedDiracSum_mem_sparseCone_of_nonneg hw

end SparseIterate

/-- Empty initial iterate `(0, Fin.elim0, Fin.elim0)` for the PDAP algorithm. -/
def pdapInit (K : Type*) : SparseIterate K := ⟨0, Fin.elim0, Fin.elim0⟩

/-- Definitional unfolding of `pdapInit`. -/
theorem pdapInit_def (K : Type*) : pdapInit K = ⟨0, Fin.elim0, Fin.elim0⟩ := by rfl

@[simp, grind =] theorem count_pdapInit (K : Type*) : (pdapInit K).count = 0 := by rfl

@[simp, grind =] theorem toMeasure_pdapInit (K : Type*) [MeasurableSpace K] :
    (pdapInit K).toMeasure = 0 := by
  rw [pdapInit_def, SparseIterate.toMeasure_mk, FiniteMeasure.weightedDiracSum_zero_len]

section PDAPAlgorithm

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private def pruneActiveMin (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) (hα : 0 < α)
    {N : ℕ} (x : Fin N → K) : SparseIterate K :=
  let w := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ x)
  ⟨FiniteMeasure.posWeightCount w, FiniteMeasure.pruneNodes x w, FiniteMeasure.pruneWeights w⟩

private lemma pruneActiveMin_weights_pos (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    (hα : 0 < α) {N : ℕ} (x : Fin N → K) :
    ∀ i, 0 < (pruneActiveMin FStar d α σ hα x).weights i := fun i ↦
  FiniteMeasure.pruneWeights_pos i

private lemma pruneActiveMin_toMeasure_eq (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ)
    (hα : 0 < α) {N : ℕ} (x : Fin N → K) :
    (pruneActiveMin FStar d α σ hα x).toMeasure =
      FiniteMeasure.weightedDiracSum x
        (Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ x)) :=
  FiniteMeasure.weightedDiracSum_prune_of_nonneg
    (Classical.choose_spec (exists_isMinOn_activeSetObjective FStar d hα σ x)).1

private lemma pruneActiveMin_radonObjective_le_of_nonneg (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ : ℝ) (hα : 0 < α) {N : ℕ} (x : Fin N → K) {u : Fin N → ℝ} (hu : ∀ i, 0 ≤ u i) :
    radonObjective FStar d α σ (pruneActiveMin FStar d α σ hα x).toMeasure ≤
      radonObjective FStar d α σ (FiniteMeasure.weightedDiracSum x u) := by
  let hspec := Classical.choose_spec (exists_isMinOn_activeSetObjective FStar d hα σ x)
  rw [pruneActiveMin_toMeasure_eq,
    ← activeSetObjective_eq_radonObjective_of_nonneg FStar d α σ x hspec.1,
    ← activeSetObjective_eq_radonObjective_of_nonneg FStar d α σ x hu]
  exact hspec.2 hu

private lemma pruneActiveMin_isMinOn_activeSetObjective (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (hα : 0 < α) {N : ℕ} (x : Fin N → K) :
    IsMinOn (activeSetObjective FStar d α σ (pruneActiveMin FStar d α σ hα x).nodes)
      {w | ∀ i, 0 ≤ w i} (pruneActiveMin FStar d α σ hα x).weights := by
  let w := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ x)
  obtain ⟨hw_nn, hw_min⟩ :=
    Classical.choose_spec (exists_isMinOn_activeSetObjective FStar d hα σ x)
  let st' := pruneActiveMin FStar d α σ hα x
  have hst'_nn : ∀ i, 0 ≤ st'.weights i := fun i ↦
    (pruneActiveMin_weights_pos FStar d α σ hα x i).le
  have hμ_eq : FiniteMeasure.weightedDiracSum st'.nodes st'.weights =
      FiniteMeasure.weightedDiracSum x w :=
    FiniteMeasure.weightedDiracSum_prune_of_nonneg hw_nn
  obtain ⟨hle_x, -⟩ := (isMinOn_activeSetObjective_iff_dual FStar d α hσ x hw_nn).mp hw_min
  have hle_st' : ∀ i, radonDual FStar d σ
      (FiniteMeasure.weightedDiracSum st'.nodes st'.weights) (st'.nodes i) ≤ α := fun i ↦ by
    obtain ⟨j, hj⟩ := FiniteMeasure.range_pruneNodes_subset x w ⟨i, rfl⟩
    change radonDual FStar d σ (FiniteMeasure.weightedDiracSum st'.nodes st'.weights)
      (FiniteMeasure.pruneNodes x w i) ≤ α
    rw [hμ_eq, ← hj]; exact hle_x j
  have hint0 : ∫ z, (α - radonDual FStar d σ
      (FiniteMeasure.weightedDiracSum st'.nodes st'.weights) z)
      ∂(FiniteMeasure.weightedDiracSum st'.nodes st'.weights : Measure K) = 0 := by
    rw [hμ_eq]
    exact integral_sub_radonDual_eq_zero_of_isMinOn_activeSetObjective FStar d α hσ x hw_nn hw_min
  let φ := radonDual FStar d σ (FiniteMeasure.weightedDiracSum st'.nodes st'.weights)
  have hsm : StronglyMeasurable fun z : K ↦ α - φ z :=
    (continuous_const.sub φ.continuous).stronglyMeasurable
  rw [FiniteMeasure.integral_weightedDiracSum_of_nonneg' st'.nodes hst'_nn hsm] at hint0
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin st'.count)),
      0 ≤ st'.weights i * (α - φ (st'.nodes i)) := fun i _ ↦
    mul_nonneg (hst'_nn i) (sub_nonneg.mpr (hle_st' i))
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hint0
  refine (isMinOn_activeSetObjective_iff_dual FStar d α hσ st'.nodes hst'_nn).mpr ⟨hle_st', ?_⟩
  intro i _
  have hsub0 : α - φ (st'.nodes i) = 0 :=
    (mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i))).resolve_left
      (pruneActiveMin_weights_pos FStar d α σ hα x i).ne'
  exact (sub_eq_zero.mp hsub0).symm

/-- One Primal-Dual-Active-Point (PDAP) iteration with stopping tolerance `tol`: selects a global
maximizer `xHat` of `radonDual FStar d σ st.toMeasure`; if `radonDual ... xHat > α + tol`,
appends `xHat`, solves the nonnegative active-set intensity problem, and prunes zero weights;
otherwise leaves already active-set-optimal strictly positive iterates fixed (and optimizes/prunes
on `st.nodes` if `st` is not yet active-set optimal). -/
def pdapStep [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ) (hα : 0 < α)
    (st : SparseIterate K) : SparseIterate K :=
  let xHat := Classical.choose (exists_eq_radonDualMax FStar d σ st.toMeasure)
  @ite _ (α + tol < radonDual FStar d σ st.toMeasure xHat) (Classical.propDecidable _)
    (let xHalf : Fin (st.count + 1) → K := Fin.append st.nodes (fun _ : Fin 1 ↦ xHat)
     let wHalf := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ xHalf)
     ⟨FiniteMeasure.posWeightCount wHalf, FiniteMeasure.pruneNodes xHalf wHalf,
       FiniteMeasure.pruneWeights wHalf⟩)
    (@ite _ ((∀ i, 0 < st.weights i) ∧
        IsMinOn (activeSetObjective FStar d α σ st.nodes) {w | ∀ i, 0 ≤ w i} st.weights)
      (Classical.propDecidable _)
      st
      (let wOpt := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ st.nodes)
       ⟨FiniteMeasure.posWeightCount wOpt, FiniteMeasure.pruneNodes st.nodes wOpt,
         FiniteMeasure.pruneWeights wOpt⟩))

/-- Definitional unfolding of `pdapStep`. -/
theorem pdapStep_def [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ) (hα : 0 < α)
    (st : SparseIterate K) :
    pdapStep FStar d α σ tol hα st =
      let xHat := Classical.choose (exists_eq_radonDualMax FStar d σ st.toMeasure)
      @ite _ (α + tol < radonDual FStar d σ st.toMeasure xHat) (Classical.propDecidable _)
        (let xHalf : Fin (st.count + 1) → K := Fin.append st.nodes (fun _ : Fin 1 ↦ xHat)
         let wHalf := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ xHalf)
         ⟨FiniteMeasure.posWeightCount wHalf, FiniteMeasure.pruneNodes xHalf wHalf,
           FiniteMeasure.pruneWeights wHalf⟩)
        (@ite _ ((∀ i, 0 < st.weights i) ∧
            IsMinOn (activeSetObjective FStar d α σ st.nodes) {w | ∀ i, 0 ≤ w i} st.weights)
          (Classical.propDecidable _)
          st
          (let wOpt := Classical.choose (exists_isMinOn_activeSetObjective FStar d hα σ st.nodes)
           ⟨FiniteMeasure.posWeightCount wOpt, FiniteMeasure.pruneNodes st.nodes wOpt,
             FiniteMeasure.pruneWeights wOpt⟩)) := by rfl

private lemma pdapStep_eq_prune [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ)
    (hα : 0 < α) (st : SparseIterate K) :
    pdapStep FStar d α σ tol hα st =
      let xHat := Classical.choose (exists_eq_radonDualMax FStar d σ st.toMeasure)
      @ite _ (α + tol < radonDual FStar d σ st.toMeasure xHat) (Classical.propDecidable _)
        (pruneActiveMin FStar d α σ hα (Fin.append st.nodes (fun _ : Fin 1 ↦ xHat)))
        (@ite _ ((∀ i, 0 < st.weights i) ∧
            IsMinOn (activeSetObjective FStar d α σ st.nodes) {w | ∀ i, 0 ≤ w i} st.weights)
          (Classical.propDecidable _)
          st
          (pruneActiveMin FStar d α σ hα st.nodes)) := by rfl

/-- Sequence of PDAP iterates starting at `pdapInit K` and evolving by `pdapStep`. -/
def pdapIter [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ) (hα : 0 < α) :
    ℕ → SparseIterate K
  | 0 => pdapInit K
  | k + 1 => pdapStep FStar d α σ tol hα (pdapIter FStar d α σ tol hα k)

/-- Definitional unfolding of `pdapIter`. -/
theorem pdapIter_def [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ) (hα : 0 < α) :
    pdapIter FStar d α σ tol hα =
      Nat.rec (pdapInit K) (fun _ st ↦ pdapStep FStar d α σ tol hα st) := by
  ext k; induction k with
  | zero => rfl
  | succ k ih => exact congrArg (pdapStep FStar d α σ tol hα) ih

@[simp, grind =] theorem pdapIter_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) :
    pdapIter FStar d α σ tol hα 0 = pdapInit K := by rfl

/-- Step recurrence for `pdapIter`. -/
theorem pdapIter_succ [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ) (hα : 0 < α)
    (k : ℕ) :
    pdapIter FStar d α σ tol hα (k + 1) =
      pdapStep FStar d α σ tol hα (pdapIter FStar d α σ tol hα k) := by rfl

private lemma pdapStep_cases [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ)
    (hα : 0 < α) (st : SparseIterate K) :
    (∃ (N : ℕ) (x : Fin N → K), pdapStep FStar d α σ tol hα st = pruneActiveMin FStar d α σ hα x) ∨
      (pdapStep FStar d α σ tol hα st = st ∧ (∀ i, 0 < st.weights i) ∧
        IsMinOn (activeSetObjective FStar d α σ st.nodes) {w | ∀ i, 0 ≤ w i} st.weights) := by
  rw [pdapStep_eq_prune]; dsimp only
  split_ifs with h1 h2
  · exact Or.inl ⟨_, _, rfl⟩
  · exact Or.inr ⟨rfl, h2⟩
  · exact Or.inl ⟨_, _, rfl⟩

private lemma pdapStep_eq_prune_append_of_lt [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) {st : SparseIterate K}
    (hlt : α + tol < radonDualMax FStar d σ st.toMeasure) :
    pdapStep FStar d α σ tol hα st =
      pruneActiveMin FStar d α σ hα (Fin.append st.nodes
        (fun _ : Fin 1 ↦ Classical.choose (exists_eq_radonDualMax FStar d σ st.toMeasure))) := by
  have hxHat := Classical.choose_spec (exists_eq_radonDualMax FStar d σ st.toMeasure)
  rw [pdapStep_eq_prune]; dsimp only
  rw [ite_eq_left_iff]
  exact fun h1 ↦ absurd (hxHat.symm ▸ hlt) h1

private lemma pdapStep_weights_pos [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) (st : SparseIterate K) :
    ∀ i, 0 < (pdapStep FStar d α σ tol hα st).weights i := by
  rcases pdapStep_cases FStar d α σ tol hα st with ⟨_, x, heq⟩ | ⟨heq, hpos, -⟩
  · rw [heq]; exact pruneActiveMin_weights_pos FStar d α σ hα x
  · rw [heq]; exact hpos

/-- Every PDAP iterate has strictly positive active weights. -/
theorem pdapIter_weights_pos [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ)
    (hα : 0 < α) (k : ℕ) (i : Fin (pdapIter FStar d α σ tol hα k).count) :
    0 < (pdapIter FStar d α σ tol hα k).weights i := by
  cases k with
  | zero => rw [pdapIter_zero, count_pdapInit] at i; exact Fin.elim0 i
  | succ k => exact pdapStep_weights_pos FStar d α σ tol hα _ i

/-- Every PDAP iterate measure belongs to `FiniteMeasure.sparseCone K`. -/
theorem pdapIter_toMeasure_mem_sparseCone [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    (pdapIter FStar d α σ tol hα k).toMeasure ∈ FiniteMeasure.sparseCone K :=
  SparseIterate.toMeasure_mem_sparseCone fun i ↦ (pdapIter_weights_pos FStar d α σ tol hα k i).le

private lemma pdapStep_isMinOn_activeSetObjective [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) (st : SparseIterate K) :
    IsMinOn (activeSetObjective FStar d α σ (pdapStep FStar d α σ tol hα st).nodes)
      {w | ∀ i, 0 ≤ w i} (pdapStep FStar d α σ tol hα st).weights := by
  rcases pdapStep_cases FStar d α σ tol hα st with ⟨_, x, heq⟩ | ⟨heq, -, hmin⟩
  · rw [heq]; exact pruneActiveMin_isMinOn_activeSetObjective FStar d α hσ hα x
  · rw [heq]; exact hmin

/-- For `σ ≠ 0`, the weights of every PDAP iterate minimize `activeSetObjective` over the
nonnegative orthant on its active nodes. -/
theorem pdapIter_isMinOn_activeSetObjective [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) (k : ℕ) :
    IsMinOn (activeSetObjective FStar d α σ (pdapIter FStar d α σ tol hα k).nodes)
      {w | ∀ i, 0 ≤ w i} (pdapIter FStar d α σ tol hα k).weights := by
  cases k with
  | zero =>
    rw [pdapIter_zero, pdapInit_def]
    intro w _
    rw [show w = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
    exact le_rfl
  | succ k =>
    exact pdapStep_isMinOn_activeSetObjective FStar d α hσ tol hα _

/-- For `σ ≠ 0`, every PDAP iterate satisfies the complementarity identity `∫ (α - φ_k) dμ^k = 0`.
-/
theorem pdapIter_integral_sub_dual_eq_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) (k : ℕ) :
    ∫ x, (α - radonDual FStar d σ (pdapIter FStar d α σ tol hα k).toMeasure x)
      ∂((pdapIter FStar d α σ tol hα k).toMeasure : Measure K) = 0 := by
  rw [SparseIterate.toMeasure_def]
  exact integral_sub_radonDual_eq_zero_of_isMinOn_activeSetObjective FStar d α hσ
    (pdapIter FStar d α σ tol hα k).nodes
    (fun i ↦ (pdapIter_weights_pos FStar d α σ tol hα k i).le)
    (pdapIter_isMinOn_activeSetObjective FStar d α hσ tol hα k)

/-- Monotone descent `J(μ^{k+1}) ≤ J(μ^k)` across every PDAP step. -/
theorem radonObjective_pdapIter_succ_le [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    radonObjective FStar d α σ (pdapIter FStar d α σ tol hα (k + 1)).toMeasure ≤
      radonObjective FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure := by
  let st := pdapIter FStar d α σ tol hα k
  have hst_nn : ∀ i, 0 ≤ st.weights i := fun i ↦
    (pdapIter_weights_pos FStar d α σ tol hα k i).le
  rw [pdapIter_succ, pdapStep_eq_prune]; dsimp only
  split_ifs with h1 h2
  · let xHat := Classical.choose (exists_eq_radonDualMax FStar d σ st.toMeasure)
    let wPad : Fin (st.count + 1) → ℝ := Fin.append st.weights (fun _ : Fin 1 ↦ 0)
    have hwPad : ∀ j, 0 ≤ wPad j := fun j ↦
      Fin.addCases (fun i ↦ by simpa [wPad] using hst_nn i) (fun _ ↦ by simp [wPad]) j
    have hle := pruneActiveMin_radonObjective_le_of_nonneg FStar d α σ hα
      (Fin.append st.nodes (fun _ : Fin 1 ↦ xHat)) hwPad
    have hpad_eq : FiniteMeasure.weightedDiracSum (Fin.append st.nodes (fun _ : Fin 1 ↦ xHat))
        wPad = st.toMeasure := by
      rw [FiniteMeasure.weightedDiracSum_append, SparseIterate.toMeasure_def,
        show (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 from rfl, FiniteMeasure.weightedDiracSum_zero_weights,
        add_zero]
    rwa [hpad_eq] at hle
  · exact le_rfl
  · rw [SparseIterate.toMeasure_def]
    exact pruneActiveMin_radonObjective_le_of_nonneg FStar d α σ hα st.nodes hst_nn

/-- Every PDAP iterate has objective value bounded above by `J(0) = radonObjective FStar d α σ 0`.
-/
theorem radonObjective_pdapIter_le_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) (k : ℕ) :
    radonObjective FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure ≤
      radonObjective FStar d α σ 0 := by
  induction k with
  | zero => rw [pdapIter_zero, toMeasure_pdapInit]
  | succ k ih => exact (radonObjective_pdapIter_succ_le FStar d α σ tol hα k).trans ih

/-- Uniform total-mass bound `μ^k(K) ≤ J(0) / α` across all PDAP iterates. -/
theorem mass_pdapIter_le [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ tol : ℝ)
    (hα : 0 < α) (k : ℕ) :
    ((pdapIter FStar d α σ tol hα k).toMeasure : Measure K).real Set.univ ≤
      radonObjective FStar d α σ 0 / α :=
  mass_le_div_of_radonObjective_le FStar d hα σ
    (radonObjective_pdapIter_le_zero FStar d α σ tol hα k)

/-- If `st` has strictly positive active-set-optimal weights and satisfies the stopping condition
`radonDualMax FStar d σ st.toMeasure ≤ α + tol`, then `pdapStep` leaves `st` fixed. -/
theorem pdapStep_eq_self_of_radonDualMax_le [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α σ tol : ℝ) (hα : 0 < α) {st : SparseIterate K} (hw_pos : ∀ i, 0 < st.weights i)
    (hw_min : IsMinOn (activeSetObjective FStar d α σ st.nodes) {w | ∀ i, 0 ≤ w i} st.weights)
    (hstop : radonDualMax FStar d σ st.toMeasure ≤ α + tol) :
    pdapStep FStar d α σ tol hα st = st := by
  have hxHat := Classical.choose_spec (exists_eq_radonDualMax FStar d σ st.toMeasure)
  rw [pdapStep_eq_prune]; dsimp only
  split_ifs with h1 h2
  · exact absurd h1 (not_lt.mpr (hxHat.trans_le hstop))
  · rfl
  · exact absurd ⟨hw_pos, hw_min⟩ h2

/-- Once a PDAP iterate (`σ ≠ 0`) satisfies `radonDualMax FStar d σ μ^{K_stop} ≤ α + tol`, all
subsequent iterates remain identical to `pdapIter FStar d α σ tol hα K_stop`. -/
theorem pdapIter_eq_of_radonDualMax_le [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) {K_stop : ℕ}
    (hstop : radonDualMax FStar d σ (pdapIter FStar d α σ tol hα K_stop).toMeasure ≤ α + tol)
    {k : ℕ} (hk : K_stop ≤ k) :
    pdapIter FStar d α σ tol hα k = pdapIter FStar d α σ tol hα K_stop := by
  induction hk with
  | refl => rfl
  | @step m _ ih =>
    rw [pdapIter_succ, ih]
    exact pdapStep_eq_self_of_radonDualMax_le FStar d α σ tol hα
      (pdapIter_weights_pos FStar d α σ tol hα K_stop)
      (pdapIter_isMinOn_activeSetObjective FStar d α hσ tol hα K_stop) hstop

end PDAPAlgorithm

/-! ### 3. One-step decrease, $O(1/k)$ sublinear rate, dual violation decay, and stopping -/

section ConvergenceRates

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **One-step PDAP sufficient decrease inequality**: for `0 < α`, `0 < σ`, `0 ≤ tol`, whenever
`tol < radonDualViolation FStar d α σ μ^k`, every convex combination weight `s ∈ [0, 1]` obeys
`J(μ^{k+1}) ≤ J(μ^k) - s * R * radonDualViolation ... μ^k + s^2 * (2 * R^2 * ‖FStar‖^2 / σ^2)`
with `R = radonObjective FStar d α σ 0 / α`. -/
theorem radonObjective_pdapIter_succ_le_of_lt_dualViolation [Nonempty K]
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α σ tol : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (htol : 0 ≤ tol) (k : ℕ)
    (hviol : tol < radonDualViolation FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    radonObjective FStar d α σ (pdapIter FStar d α σ tol hα (k + 1)).toMeasure ≤
      radonObjective FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure -
        s * (radonObjective FStar d α σ 0 / α) *
          radonDualViolation FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure +
        s ^ 2 * (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2) := by
  let st := pdapIter FStar d α σ tol hα k
  let μk := st.toMeasure
  let R := radonObjective FStar d α σ 0 / α
  let v := radonDualViolation FStar d α σ μk
  have hs0 : 0 ≤ s := hs.1
  have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hR_nn : 0 ≤ R := div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  have hst_nn : ∀ i, 0 ≤ st.weights i := fun i ↦
    (pdapIter_weights_pos FStar d α σ tol hα k i).le
  have hv_pos : 0 < radonDualMax FStar d σ μk - α := by
    by_contra! hle
    have hv0 : v = 0 := by dsimp only [v]; rw [radonDualViolation_def, max_eq_left hle]
    linarith
  have hv_eq : v = radonDualMax FStar d σ μk - α := by
    dsimp only [v]; rw [radonDualViolation_def, max_eq_right hv_pos.le]
  let xHat := Classical.choose (exists_eq_radonDualMax FStar d σ μk)
  have hxHat : radonDual FStar d σ μk xHat = radonDualMax FStar d σ μk :=
    Classical.choose_spec (exists_eq_radonDualMax FStar d σ μk)
  have hbranch : α + tol < radonDual FStar d σ μk xHat := by linarith
  let xHalf : Fin (st.count + 1) → K := Fin.append st.nodes (fun _ : Fin 1 ↦ xHat)
  have hstep_eq : pdapIter FStar d α σ tol hα (k + 1) = pruneActiveMin FStar d α σ hα xHalf := by
    rw [pdapIter_succ, pdapStep_eq_prune]; dsimp only
    split_ifs with h1
    · rfl
    · exact absurd hbranch h1
  let w1 : Fin st.count → ℝ := (1 - s) • st.weights
  let w2 : Fin 1 → ℝ := fun _ ↦ s * R
  let u : Fin (st.count + 1) → ℝ := Fin.append w1 w2
  have hw1 : ∀ i, 0 ≤ w1 i := fun i ↦ mul_nonneg hs1 (hst_nn i)
  have hw2 : ∀ j, 0 ≤ w2 j := fun _ ↦ mul_nonneg hs0 hR_nn
  have hu : ∀ j, 0 ≤ u j := fun j ↦
    Fin.addCases (fun i ↦ by simpa [u] using hw1 i) (fun j ↦ by simpa [u] using hw2 j) j
  let μs := FiniteMeasure.weightedDiracSum xHalf u
  have hJ_succ_le : radonObjective FStar d α σ
      (pdapIter FStar d α σ tol hα (k + 1)).toMeasure ≤ radonObjective FStar d α σ μs := by
    rw [hstep_eq]; exact pruneActiveMin_radonObjective_le_of_nonneg FStar d α σ hα xHalf hu
  have hμs_split : μs = FiniteMeasure.weightedDiracSum st.nodes w1 +
      FiniteMeasure.weightedDiracSum (fun _ : Fin 1 ↦ xHat) w2 :=
    FiniteMeasure.weightedDiracSum_append st.nodes (fun _ : Fin 1 ↦ xHat) w1 w2
  have hF_w1 : radonForward FStar (FiniteMeasure.weightedDiracSum st.nodes w1) =
      (1 - s) • radonForward FStar μk := by
    dsimp only [μk]
    rw [radonForward_weightedDiracSum_of_nonneg FStar st.nodes hw1,
      SparseIterate.toMeasure_def, radonForward_weightedDiracSum_of_nonneg FStar st.nodes hst_nn,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [w1]; rw [ Pi.smul_apply, smul_eq_mul,
      mul_smul]
  have hF_w2 : radonForward FStar (FiniteMeasure.weightedDiracSum (fun _ : Fin 1 ↦ xHat) w2) =
      (s * R) • radonForward FStar (FiniteMeasure.dirac xHat) := by
    rw [radonForward_weightedDiracSum_of_nonneg FStar _ hw2, Fin.sum_univ_one]
  have hF_diff : radonForward FStar μs - radonForward FStar μk =
      s • (R • radonForward FStar (FiniteMeasure.dirac xHat) - radonForward FStar μk) := by
    rw [hμs_split, radonForward_add, hF_w1, hF_w2]; module
  have hdirac_mass : ((FiniteMeasure.dirac xHat : FiniteMeasure K) : Measure K).real Set.univ =
      1 := by
    rw [FiniteMeasure.toMeasure_dirac, measureReal_def, Measure.dirac_apply_of_mem (mem_univ xHat),
      ENNReal.toReal_one]
  have hnorm_dirac : ‖radonForward FStar (FiniteMeasure.dirac xHat)‖ ≤ ‖FStar‖ := by
    simpa [hdirac_mass] using norm_radonForward_le FStar (FiniteMeasure.dirac xHat)
  have hnorm_μk : ‖radonForward FStar μk‖ ≤ ‖FStar‖ * R :=
    (norm_radonForward_le FStar μk).trans
      (mul_le_mul_of_nonneg_left (mass_pdapIter_le FStar d α σ tol hα k) (norm_nonneg FStar))
  have hnorm_diff : ‖radonForward FStar μs - radonForward FStar μk‖ ≤ s * (2 * R * ‖FStar‖) := by
    rw [hF_diff, norm_smul, Real.norm_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ?_ hs0
    calc ‖R • radonForward FStar (FiniteMeasure.dirac xHat) - radonForward FStar μk‖
        ≤ ‖R • radonForward FStar (FiniteMeasure.dirac xHat)‖ + ‖radonForward FStar μk‖ :=
          norm_sub_le _ _
      _ = R * ‖radonForward FStar (FiniteMeasure.dirac xHat)‖ + ‖radonForward FStar μk‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR_nn]
      _ ≤ R * ‖FStar‖ + ‖FStar‖ * R :=
          add_le_add (mul_le_mul_of_nonneg_left hnorm_dirac hR_nn) hnorm_μk
      _ = 2 * R * ‖FStar‖ := by ring
  have hquad_le : (1 / (2 * σ ^ 2)) * ‖radonForward FStar μs - radonForward FStar μk‖ ^ 2 ≤
      s ^ 2 * (2 * R ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2) := by
    calc (1 / (2 * σ ^ 2)) * ‖radonForward FStar μs - radonForward FStar μk‖ ^ 2
        ≤ (1 / (2 * σ ^ 2)) * (s * (2 * R * ‖FStar‖)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_diff 2) (by positivity)
      _ = s ^ 2 * (2 * R ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2) := by field_simp [hσ.ne']
  let φk := radonDual FStar d σ μk
  have hsm : StronglyMeasurable fun z : K ↦ α - φk z :=
    (continuous_const.sub φk.continuous).stronglyMeasurable
  have hint_μk : ∫ z, (α - φk z) ∂(μk : Measure K) = 0 :=
    pdapIter_integral_sub_dual_eq_zero FStar d α hσ.ne' tol hα k
  have hint_w1 : ∫ z, (α - φk z) ∂(FiniteMeasure.weightedDiracSum st.nodes w1 : Measure K) = 0 := by
    rw [FiniteMeasure.integral_weightedDiracSum_of_nonneg' st.nodes hw1 hsm]
    have h1 : (∑ i, w1 i * (α - φk (st.nodes i))) =
        (1 - s) * ∑ i, st.weights i * (α - φk (st.nodes i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [w1]; rw [Pi.smul_apply, smul_eq_mul]; ring
    have h2 : ∑ i, st.weights i * (α - φk (st.nodes i)) = 0 := by
      rw [← FiniteMeasure.integral_weightedDiracSum_of_nonneg' st.nodes hst_nn hsm]
      exact hint_μk
    rw [h1, h2, mul_zero]
  have hint_w2 : ∫ z, (α - φk z)
      ∂(FiniteMeasure.weightedDiracSum (fun _ : Fin 1 ↦ xHat) w2 : Measure K) = -s * R * v := by
    rw [FiniteMeasure.integral_weightedDiracSum_of_nonneg' _ hw2 hsm, Fin.sum_univ_one]
    dsimp only [w2, φk]; rw [hxHat, hv_eq]; ring
  have hint_μs : ∫ z, (α - φk z) ∂(μs : Measure K) = -s * R * v := by
    rw [hμs_split, FiniteMeasure.toMeasure_add,
      integral_add_measure (integrable_sub_radonDual FStar d α σ _ μk)
        (integrable_sub_radonDual FStar d α σ _ μk),
      hint_w1, hint_w2, zero_add]
  have hsub := radonObjective_sub_eq FStar d α hσ.ne' μs μk
  rw [hint_μs, hint_μk, sub_zero] at hsub
  linarith

/-- Unconditional one-step quadratic upper bound for exact PDAP (`tol = 0`): valid at every
iteration `k : ℕ` and step size `s ∈ [0, 1]`. -/
theorem radonObjective_pdapIter_zero_succ_le_quad [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    radonObjective FStar d α σ (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure ≤
      radonObjective FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure -
        s * (radonObjective FStar d α σ 0 / α) *
          radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure +
        s ^ 2 * (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2) := by
  let μk := (pdapIter FStar d α σ 0 hα k).toMeasure
  rcases eq_or_lt_of_le (radonDualViolation_nonneg FStar d α σ μk) with hv0 | hv_pos
  · rw [← hv0, mul_zero]
    have hdesc := radonObjective_pdapIter_succ_le FStar d α σ 0 hα k
    have hq_nn : 0 ≤ s ^ 2 *
        (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2) := by positivity
    linarith
  · exact radonObjective_pdapIter_succ_le_of_lt_dualViolation FStar d hα hσ le_rfl k hv_pos hs

/-- Explicit global $O(1/(k+2))$ sublinear residual bound for exact PDAP (`tol = 0`) across all
iterations `k : ℕ`. -/
theorem radonResidual_pdapIter_zero_le_div_add_two [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (k : ℕ) :
    radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ≤
      max (2 * radonObjective FStar d α σ 0)
        (4 * (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2)) /
        ((k : ℝ) + 2) := by
  set J0 := radonObjective FStar d α σ 0
  set R := J0 / α
  set L := 2 * R ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2
  set C := max (2 * J0) (4 * L)
  have hJ0_nn : 0 ≤ J0 := radonObjective_nonneg FStar d hα.le σ 0
  have hC_nn : 0 ≤ C := le_trans (by positivity) (le_max_left _ _)
  induction k with
  | zero =>
    rw [pdapIter_zero, toMeasure_pdapInit, Nat.cast_zero, zero_add]
    linarith [radonResidual_le_radonObjective FStar d hα.le σ 0, le_max_left (2 * J0) (4 * L)]
  | succ k ih =>
    let μk := (pdapIter FStar d α σ 0 hα k).toMeasure
    let μk1 := (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure
    let s : ℝ := 2 / ((k : ℝ) + 2)
    have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
    have hk3_pos : 0 < (k : ℝ) + 3 := by positivity
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hk2_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
    have hstep : radonObjective FStar d α σ μk1 ≤
        radonObjective FStar d α σ μk - s * R * radonDualViolation FStar d α σ μk + s ^ 2 * L :=
      radonObjective_pdapIter_zero_succ_le_quad FStar d hα hσ k hs_mem
    have hgap : radonResidual FStar d α σ μk ≤ R * radonDualViolation FStar d α σ μk :=
      radonResidual_le_mul_radonDualViolation FStar d hα hσ.ne'
        (pdapIter_integral_sub_dual_eq_zero FStar d α hσ.ne' 0 hα k)
    have hs_mul_gap : s * radonResidual FStar d α σ μk ≤
        s * R * radonDualViolation FStar d α σ μk := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hgap hs_mem.1
    have hr_rec : radonResidual FStar d α σ μk1 ≤
        (1 - s) * radonResidual FStar d α σ μk + s ^ 2 * L := by
      have hm1 := radonResidual_def FStar d α σ μk1
      have hm0 := radonResidual_def FStar d α σ μk
      linarith
    have h1ms_nn : 0 ≤ 1 - s := sub_nonneg.mpr hs_mem.2
    have h4L : 4 * L ≤ C := le_max_right _ _
    have halg : (1 - s) * (C / ((k : ℝ) + 2)) + s ^ 2 * L ≤ C / ((k : ℝ) + 3) := by
      rw [le_div_iff₀ hk3_pos]
      refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos hk2_pos)
      have h1 : ((1 - s) * (C / ((k : ℝ) + 2)) + s ^ 2 * L) * ((k : ℝ) + 3) *
          ((k : ℝ) + 2) ^ 2 = ((k : ℝ) * C + 4 * L) * ((k : ℝ) + 3) := by
        dsimp only [s]; field_simp [hk2_pos.ne']; ring
      rw [h1]; nlinarith
    rw [show ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 by push_cast; ring]
    have hmul_ih : (1 - s) * radonResidual FStar d α σ μk ≤ (1 - s) * (C / ((k : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left ih h1ms_nn
    linarith

/-- **Global $O(1/k)$ sublinear objective residual rate**: for `tol = 0`, `0 < α`, and `0 < σ`,
there exists a constant `C > 0` such that `radonResidual FStar d α σ μ^k ≤ C / k` for every
`k ≥ 1`. -/
theorem exists_radonResidual_pdapIter_zero_le_div [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k →
      radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ≤ C / (k : ℝ) := by
  let C₀ := max (2 * radonObjective FStar d α σ 0)
    (4 * (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2))
  have hC₀_nn : 0 ≤ C₀ :=
    le_trans (mul_nonneg zero_le_two (radonObjective_nonneg FStar d hα.le σ 0)) (le_max_left _ _)
  refine ⟨C₀ + 1, by linarith, fun k hk ↦ ?_⟩
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  calc radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure
      ≤ C₀ / ((k : ℝ) + 2) := radonResidual_pdapIter_zero_le_div_add_two FStar d hα hσ k
    _ ≤ (C₀ + 1) / ((k : ℝ) + 2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ ≤ (C₀ + 1) / (k : ℝ) := div_le_div_of_nonneg_left (by linarith) hk_pos (by linarith)

private lemma quad_step_min_bound {A M₂ : ℝ} (hA : 0 ≤ A) (hM₂ : 0 < M₂) :
    let s := min 1 (A / (2 * M₂))
    s ∈ Set.Icc (0 : ℝ) 1 ∧ min M₂ (A ^ 2 / (4 * M₂)) ≤ s * A - s ^ 2 * M₂ := by
  intro s
  refine ⟨⟨le_min zero_le_one (div_nonneg hA (by positivity)), min_le_left 1 _⟩, ?_⟩
  rcases le_or_gt (A / (2 * M₂)) 1 with hle | hgt
  · have hs_eq : s = A / (2 * M₂) := min_eq_right hle
    have hval : s * A - s ^ 2 * M₂ = A ^ 2 / (4 * M₂) := by
      rw [hs_eq]; field_simp [hM₂.ne']; ring
    rw [hval]; exact min_le_right M₂ _
  · have hs_eq : s = 1 := min_eq_left hgt.le
    have hA_gt : 2 * M₂ < A := (one_lt_div (by positivity)).mp hgt
    rw [hs_eq, one_mul, one_pow, one_mul]
    exact (min_le_left M₂ _).trans (by linarith)

/-- **Dual violation convergence**: for `tol = 0`, `0 < α`, and `0 < σ`, the positive-part dual
violation `radonDualViolation FStar d α σ μ^k` converges to `0` as `k → ∞`. -/
theorem tendsto_radonDualViolation_pdapIter_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Tendsto (fun k ↦ radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure)
      atTop (𝓝 0) := by
  set J0 := radonObjective FStar d α σ 0
  set R := J0 / α
  set L := 2 * R ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2
  set M₂ := L + 1
  have hR_nn : 0 ≤ R := div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  have hL_nn : 0 ≤ L := by positivity
  have hM₂_pos : 0 < M₂ := by linarith
  let Φ : ℕ → ℝ := fun k ↦ radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hJ0_zero : J0 = 0 := by have := (div_eq_iff hα.ne').mp hR0.symm; linarith
    have hd0 : d = 0 := by
      have h1 : (1 / (2 * σ ^ 2)) * ‖d‖ ^ 2 = 0 := by
        dsimp only [J0] at hJ0_zero; rwa [radonObjective_zero] at hJ0_zero
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_left (by positivity)))
    have hΦ_zero : ∀ k, Φ k = 0 := fun k ↦ by
      let μk := (pdapIter FStar d α σ 0 hα k).toMeasure
      have hmass_le : (μk : Measure K).real Set.univ ≤ R := mass_pdapIter_le FStar d α σ 0 hα k
      rw [← hR0] at hmass_le
      have hμk0 : μk = 0 := by by_contra hne; linarith [real_univ_pos_of_ne_zero hne]
      change radonDualViolation FStar d α σ μk = 0
      rw [hμk0, hd0, radonDualViolation_def, radonDualMax_zero_zero, zero_sub,
        max_eq_left (by linarith)]
    rw [show (fun k ↦ radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure) =
      fun _ ↦ (0 : ℝ) from funext hΦ_zero]
    exact tendsto_const_nhds
  · let Jseq : ℕ → ℝ := fun k ↦
      radonObjective FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure
    let g : ℕ → ℝ := fun k ↦ min M₂ ((R * Φ k) ^ 2 / (4 * M₂))
    have hg_nn : ∀ k, 0 ≤ g k := fun k ↦ le_min hM₂_pos.le (by positivity)
    have hg_le_diff : ∀ k, g k ≤ Jseq k - Jseq (k + 1) := fun k ↦ by
      have hA_nn : 0 ≤ R * Φ k := mul_nonneg hR_pos.le (radonDualViolation_nonneg _ _ _ _ _)
      obtain ⟨hs_mem, hmin_le⟩ := quad_step_min_bound hA_nn hM₂_pos
      let s := min 1 (R * Φ k / (2 * M₂))
      have hquad := radonObjective_pdapIter_zero_succ_le_quad FStar d hα hσ k hs_mem
      have hsL : s ^ 2 * L ≤ s ^ 2 * M₂ :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
      change min M₂ ((R * Φ k) ^ 2 / (4 * M₂)) ≤ Jseq k - Jseq (k + 1)
      linarith
    have hsum_le : ∀ N, ∑ k ∈ Finset.range N, g k ≤ J0 := fun N ↦ by
      calc ∑ k ∈ Finset.range N, g k
          ≤ ∑ k ∈ Finset.range N, (Jseq k - Jseq (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hg_le_diff k
        _ = Jseq 0 - Jseq N := Finset.sum_range_sub' Jseq N
        _ ≤ J0 := by
            have h0 : Jseq 0 = J0 := by simp [Jseq, J0]
            linarith [radonObjective_nonneg FStar d hα.le σ (pdapIter FStar d α σ 0 hα N).toMeasure]
    have hg_lim : Tendsto g atTop (𝓝 0) :=
      (summable_of_sum_range_le hg_nn hsum_le).tendsto_atTop_zero
    rw [Metric.tendsto_atTop]
    intro ε hε
    let δ := min (M₂ / 2) ((R * ε) ^ 2 / (4 * M₂))
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg_lim δ (lt_min (by positivity) (by positivity))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hΦ_nn : 0 ≤ Φ k := radonDualViolation_nonneg _ _ _ _ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hΦ_nn]
    have hgk_lt : g k < δ := by
      simpa [Real.dist_eq, abs_of_nonneg (hg_nn k)] using hN k hk
    have hgk_lt_M₂ : g k < M₂ := hgk_lt.trans_le ((min_le_left _ _).trans (by linarith))
    have hgk_eq : g k = (R * Φ k) ^ 2 / (4 * M₂) := by
      dsimp only [g] at hgk_lt_M₂ ⊢
      exact min_eq_right_of_lt (by by_contra! hle; rw [min_eq_left hle] at hgk_lt_M₂; linarith)
    have hsq_lt : (R * Φ k) ^ 2 < (R * ε) ^ 2 :=
      (div_lt_div_iff_of_pos_right (by positivity)).mp
        ((hgk_eq ▸ hgk_lt).trans_le (min_le_right _ _))
    exact lt_of_mul_lt_mul_left
      (by nlinarith [mul_nonneg hR_pos.le hΦ_nn, mul_pos hR_pos hε]) hR_pos.le

/-- Whenever a PDAP iterate (`σ ≠ 0`) is nonzero, its raw dual violation
`radonDualMax FStar d σ μ^k - α` is nonnegative. -/
theorem sub_nonneg_radonDualMax_pdapIter_of_ne_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) {k : ℕ}
    (hμ : (pdapIter FStar d α σ tol hα k).toMeasure ≠ 0) :
    0 ≤ radonDualMax FStar d σ (pdapIter FStar d α σ tol hα k).toMeasure - α :=
  sub_nonneg_radonDualMax_of_integral_sub_dual_eq_zero FStar d α σ hμ
    (pdapIter_integral_sub_dual_eq_zero FStar d α hσ tol hα k)

/-- Whenever a PDAP iterate (`σ ≠ 0`) is nonzero, `radonDualViolation` equals the raw dual
violation `radonDualMax FStar d σ μ^k - α`. -/
theorem radonDualViolation_pdapIter_eq_sub_of_ne_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ))
    (d : Y) (α : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (tol : ℝ) (hα : 0 < α) {k : ℕ}
    (hμ : (pdapIter FStar d α σ tol hα k).toMeasure ≠ 0) :
    radonDualViolation FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure =
      radonDualMax FStar d σ (pdapIter FStar d α σ tol hα k).toMeasure - α :=
  radonDualViolation_eq_sub_of_integral_sub_dual_eq_zero FStar d α σ hμ
    (pdapIter_integral_sub_dual_eq_zero FStar d α hσ tol hα k)

/-- For `d = 0` and `0 < α`, the initial iterate `pdapInit K` has strictly negative raw dual
violation `-α < 0`. -/
theorem radonDualMax_pdapInit_zero_sub_eq_neg [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ))
    {α : ℝ} (hα : 0 < α) (σ : ℝ) :
    radonDualMax FStar 0 σ (pdapInit K).toMeasure - α = -α ∧
      radonDualMax FStar 0 σ (pdapInit K).toMeasure - α < 0 := by
  rw [toMeasure_pdapInit, radonDualMax_zero_zero, zero_sub]
  exact ⟨rfl, neg_lt_zero.mpr hα⟩

/-- **Sub-threshold sharpness witness with nonzero observation**: on `K = Set.Icc (0 : ℝ) 1` with
`Y = ℝ`, `FStar = ContinuousLinearMap.smulRight 1 1`, `d = 1 ≠ 0`, `α = 2`, and `σ = 1`, every
exact PDAP iterate `k : ℕ` remains at the zero measure with strictly negative raw dual violation
`radonDualMax FStar d σ μ^k - α = -1 < 0`, demonstrating why `max 0 (radonDualMax - α)` is
essential in `tendsto_radonDualViolation_pdapIter_zero`. -/
private theorem sub_threshold_pdapIter_witness_Icc :
    let K := Set.Icc (0 : ℝ) 1
    have : Nonempty K := ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩⟩
    let FStar : ℝ →L[ℝ] C(K, ℝ) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : C(K, ℝ))
    (1 : ℝ) ≠ 0 ∧
      ∀ k : ℕ, (pdapIter FStar 1 2 1 0 two_pos k).toMeasure = 0 ∧
        radonDualMax FStar 1 1 (pdapIter FStar 1 2 1 0 two_pos k).toMeasure - 2 = -1 ∧
        radonDualMax FStar 1 1 (pdapIter FStar 1 2 1 0 two_pos k).toMeasure - 2 < 0 := by
  intro K hne FStar
  have hdual0 : ∀ x : K, radonDual FStar 1 1 0 x = 1 := fun x ↦ by
    rw [radonDual_apply, radonMisfit_zero, ContinuousLinearMap.smulRight_apply]; simp
  have hmax0 : radonDualMax FStar 1 1 0 = 1 := by
    obtain ⟨xHat, hxHat⟩ := exists_eq_radonDualMax FStar 1 1 0
    rw [← hxHat, hdual0 xHat]
  have hstop0 : radonDualMax FStar 1 1 (pdapIter FStar 1 2 1 0 two_pos 0).toMeasure ≤ 2 + 0 := by
    rw [pdapIter_zero, toMeasure_pdapInit, hmax0]; norm_num
  refine ⟨one_ne_zero, fun k ↦ ?_⟩
  have heq : pdapIter FStar 1 2 1 0 two_pos k = pdapInit K := by
    rw [pdapIter_eq_of_radonDualMax_le FStar 1 2 one_ne_zero 0 two_pos hstop0 (Nat.zero_le k),
      pdapIter_zero]
  rw [heq, toMeasure_pdapInit, hmax0]
  exact ⟨rfl, by norm_num, by norm_num⟩

/-- Any PDAP iterate (`0 < α`, `σ ≠ 0`, `0 ≤ tol`) satisfying the dual stopping criterion
`radonDualMax FStar d σ μ^k ≤ α + tol` obeys the explicit a posteriori residual bound
`radonResidual FStar d α σ μ^k ≤ (radonObjective FStar d α σ 0 / α) * tol`. -/
theorem radonResidual_pdapIter_le_mul_tol_of_radonDualMax_le [Nonempty K]
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α σ tol : ℝ} (hα : 0 < α) (hσ : σ ≠ 0) (htol : 0 ≤ tol)
    {k : ℕ} (hstop : radonDualMax FStar d σ (pdapIter FStar d α σ tol hα k).toMeasure ≤ α + tol) :
    radonResidual FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure ≤
      (radonObjective FStar d α σ 0 / α) * tol := by
  have hv_le : radonDualViolation FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure ≤ tol := by
    rw [radonDualViolation_def]; exact max_le htol (by linarith)
  have hR_nn : 0 ≤ radonObjective FStar d α σ 0 / α :=
    div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  exact (radonResidual_le_mul_radonDualViolation FStar d hα hσ
    (pdapIter_integral_sub_dual_eq_zero FStar d α hσ tol hα k)).trans
    (mul_le_mul_of_nonneg_left hv_le hR_nn)

/-- **Finite-step termination and a posteriori error bound**: for `0 < α`, `0 < σ`, and strictly
positive stopping tolerance `0 < tol`, `pdapIter FStar d α σ tol hα` halts at a finite index
`K_stop : ℕ` where `radonDualMax FStar d σ μ^{K_stop} ≤ α + tol`, remains stationary for all
`k ≥ K_stop`, and obeys `radonResidual FStar d α σ μ^k ≤ (radonObjective FStar d α σ 0 / α) * tol`
for all `k ≥ K_stop`. -/
theorem exists_pdapIter_stopping [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ tol : ℝ} (hα : 0 < α) (hσ : 0 < σ) (htol : 0 < tol) :
    ∃ K_stop : ℕ,
      (∀ k ≥ K_stop, pdapIter FStar d α σ tol hα k = pdapIter FStar d α σ tol hα K_stop) ∧
      radonDualMax FStar d σ (pdapIter FStar d α σ tol hα K_stop).toMeasure ≤ α + tol ∧
      ∀ k ≥ K_stop,
        radonResidual FStar d α σ (pdapIter FStar d α σ tol hα k).toMeasure ≤
          (radonObjective FStar d α σ 0 / α) * tol := by
  have hex : ∃ K_stop : ℕ,
      radonDualMax FStar d σ (pdapIter FStar d α σ tol hα K_stop).toMeasure ≤ α + tol := by
    by_contra! hall
    have heq : ∀ k, pdapIter FStar d α σ tol hα k = pdapIter FStar d α σ 0 hα k := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hgt : α + tol < radonDualMax FStar d σ (pdapIter FStar d α σ 0 hα k).toMeasure :=
          ih ▸ hall k
        rw [pdapIter_succ, pdapIter_succ, ih,
          pdapStep_eq_prune_append_of_lt FStar d α σ tol hα hgt,
          pdapStep_eq_prune_append_of_lt FStar d α σ 0 hα (by linarith)]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
      (tendsto_radonDualViolation_pdapIter_zero FStar d hα hσ) tol htol
    have hlt : radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα N).toMeasure < tol := by
      simpa [Real.dist_eq, abs_of_nonneg (radonDualViolation_nonneg _ _ _ _ _)] using hN N le_rfl
    rw [← heq N, radonDualViolation_def] at hlt
    linarith [hall N, le_max_right 0
      (radonDualMax FStar d σ (pdapIter FStar d α σ tol hα N).toMeasure - α)]
  obtain ⟨K_stop, hK_stop⟩ := hex
  have hstat : ∀ k ≥ K_stop, pdapIter FStar d α σ tol hα k = pdapIter FStar d α σ tol hα K_stop :=
    fun _ hk ↦ pdapIter_eq_of_radonDualMax_le FStar d α hσ.ne' tol hα hK_stop hk
  refine ⟨K_stop, hstat, hK_stop, fun k hk ↦ ?_⟩
  rw [hstat k hk]
  exact radonResidual_pdapIter_le_mul_tol_of_radonDualMax_le FStar d hα hσ.ne' htol.le hK_stop

/-! ### 4. Linear contraction under active error bounds and weak* cluster optimality -/

/-- **One-step linear residual contraction under active quadratic error bound**: for `tol = 0`,
`0 < α`, `0 < σ`, and `0 < κ_err`, there exists a contraction factor `ζ ∈ (0, 1)` depending only
on `κ_err`, `R = radonObjective FStar d α σ 0 / α`, `‖FStar‖`, and `σ` (independent of `k`) such
that whenever an iterate `k : ℕ` satisfies
`radonResidual FStar d α σ μ^k ≤ κ_err * (R * radonDualViolation FStar d α σ μ^k) ^ 2`, one has
`radonResidual FStar d α σ μ^{k+1} ≤ ζ * radonResidual FStar d α σ μ^k`. -/
theorem exists_radonResidual_pdapIter_zero_succ_le_mul [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ))
    (d : Y) {α σ κ_err : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hκ : 0 < κ_err) :
    let R := radonObjective FStar d α σ 0 / α
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
      radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ≤
        κ_err * (R * radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure) ^ 2 →
      radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure ≤
        ζ * radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure := by
  intro R
  let L := 2 * R ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2
  let M₂ := L + 1
  have hR_nn : 0 ≤ R := div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  have hL_nn : 0 ≤ L := by positivity
  have hM₂_pos : 0 < M₂ := by linarith
  let c := min (1 / 2 : ℝ) (1 / (4 * κ_err * M₂))
  have hc_pos : 0 < c := lt_min (by norm_num) (by positivity)
  have hc_le : c ≤ 1 / 2 := min_le_left _ _
  refine ⟨1 - c, ⟨by linarith, by linarith⟩, fun k herr ↦ ?_⟩
  let μk := (pdapIter FStar d α σ 0 hα k).toMeasure
  let μk1 := (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure
  let Φk := radonDualViolation FStar d α σ μk
  let rk := radonResidual FStar d α σ μk
  let rk1 := radonResidual FStar d α σ μk1
  have hrk_nn : 0 ≤ rk := radonResidual_nonneg FStar d hα.le σ μk
  have hA_nn : 0 ≤ R * Φk := mul_nonneg hR_nn (radonDualViolation_nonneg FStar d α σ μk)
  have hgap : rk ≤ R * Φk :=
    radonResidual_le_mul_radonDualViolation FStar d hα hσ.ne'
      (pdapIter_integral_sub_dual_eq_zero FStar d α hσ.ne' 0 hα k)
  rcases le_or_gt (R * Φk) (2 * M₂) with hsmall | hlarge
  · let s := R * Φk / (2 * M₂)
    have hs_mem : s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hA_nn (by positivity), (div_le_one (by positivity)).mpr hsmall⟩
    have hquad := radonObjective_pdapIter_zero_succ_le_quad FStar d hα hσ k hs_mem
    have hsL : s ^ 2 * L ≤ s ^ 2 * M₂ :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg s)
    have hval : s * R * Φk - s ^ 2 * M₂ = (R * Φk) ^ 2 / (4 * M₂) := by
      dsimp only [s]; field_simp [hM₂_pos.ne']; ring
    have hdrop1 : (R * Φk) ^ 2 / (4 * M₂) ≤ rk - rk1 := by
      dsimp only [rk, rk1]; rw [radonResidual_def, radonResidual_def]; linarith
    have hdrop2 : c * rk ≤ (R * Φk) ^ 2 / (4 * M₂) := by
      calc c * rk
          ≤ (1 / (4 * κ_err * M₂)) * rk := mul_le_mul_of_nonneg_right (min_le_right _ _) hrk_nn
        _ ≤ (1 / (4 * κ_err * M₂)) * (κ_err * (R * Φk) ^ 2) :=
            mul_le_mul_of_nonneg_left herr (by positivity)
        _ = (R * Φk) ^ 2 / (4 * M₂) := by field_simp [hκ.ne', hM₂_pos.ne']
    change rk1 ≤ (1 - c) * rk; linarith
  · have hquad := radonObjective_pdapIter_zero_succ_le_quad FStar d hα hσ k
      (right_mem_Icc.mpr zero_le_one)
    have hdrop1 : (1 / 2 : ℝ) * (R * Φk) ≤ rk - rk1 := by
      dsimp only [rk, rk1]; rw [radonResidual_def, radonResidual_def]; linarith
    have hdrop2 : c * rk ≤ (1 / 2 : ℝ) * (R * Φk) :=
      (mul_le_mul_of_nonneg_right hc_le hrk_nn).trans
        (mul_le_mul_of_nonneg_left hgap (by norm_num))
    change rk1 ≤ (1 - c) * rk; linarith

/-- **Asymptotic geometric residual convergence under tail active error bound**: if from some index
`K₀ : ℕ` onward `radonResidual FStar d α σ μ^k ≤ κ * (radonDualViolation FStar d α σ μ^k) ^ 2`
holds with `0 < κ`, then there exists `ζ ∈ (0, 1)` such that `r_J(μ^{k+1}) ≤ ζ * r_J(μ^k)` for all
`k ≥ K₀` and `r_J(μ^{K₀ + m}) ≤ ζ ^ m * r_J(μ^{K₀})` for all `m : ℕ`. -/
theorem exists_geometric_radonResidual_pdapIter_zero_of_error_bound [Nonempty K]
    (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α σ κ : ℝ} (hα : 0 < α) (hσ : 0 < σ) (hκ : 0 < κ)
    {K₀ : ℕ}
    (herr : ∀ k ≥ K₀, radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ≤
      κ * radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ^ 2) :
    ∃ ζ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ k ≥ K₀, radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure ≤
        ζ * radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure) ∧
      ∀ m : ℕ, radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (K₀ + m)).toMeasure ≤
        ζ ^ m * radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα K₀).toMeasure := by
  let R := radonObjective FStar d α σ 0 / α
  have hR_nn : 0 ≤ R := div_nonneg (radonObjective_nonneg FStar d hα.le σ 0) hα.le
  rcases eq_or_lt_of_le hR_nn with hR0 | hR_pos
  · have hr_zero : ∀ k : ℕ,
        radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure = 0 := fun k ↦ by
      have hgap := radonResidual_le_mul_radonDualViolation FStar d hα hσ.ne'
        (pdapIter_integral_sub_dual_eq_zero FStar d α hσ.ne' 0 hα k)
      have hnn := radonResidual_nonneg FStar d hα.le σ (pdapIter FStar d α σ 0 hα k).toMeasure
      change _ ≤ R * _ at hgap; rw [← hR0, zero_mul] at hgap; linarith
    exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun k _ ↦ by simp [hr_zero],
      fun m ↦ by simp [hr_zero]⟩
  · obtain ⟨ζ, hζ_mem, hζ_step⟩ :=
      exists_radonResidual_pdapIter_zero_succ_le_mul FStar d hα hσ
        (div_pos hκ (pow_pos hR_pos 2))
    have hstep_tail : ∀ k ≥ K₀,
        radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (k + 1)).toMeasure ≤
          ζ * radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure := fun k hk ↦ by
      refine hζ_step k ?_
      have heq : (κ / R ^ 2) *
          (R * radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure) ^ 2 =
          κ * radonDualViolation FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure ^ 2 := by
        field_simp [hR_pos.ne']
      rw [heq]; exact herr k hk
    refine ⟨ζ, hζ_mem, hstep_tail, fun m ↦ ?_⟩
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc, pow_succ', mul_assoc]
      exact (hstep_tail (K₀ + m) (Nat.le_add_right K₀ m)).trans
        (mul_le_mul_of_nonneg_left ih hζ_mem.1.le)

end ConvergenceRates

section NarrowCluster

section TopologicalDomain

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

private lemma continuous_real_univ_finiteMeasure :
    Continuous (fun μ : FiniteMeasure K ↦ (μ : Measure K).real Set.univ) := by
  have heq : (fun μ : FiniteMeasure K ↦ (μ : Measure K).real Set.univ) =
      fun μ : FiniteMeasure K ↦ ∫ x, (1 : C(K, ℝ)) x ∂(μ : Measure K) := by
    ext μ; simp
  rw [heq]; exact FiniteMeasure.continuous_integral_continuousMap (1 : C(K, ℝ))

private lemma continuous_radonObjective_aux (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) (α σ : ℝ) :
    Continuous (radonObjective FStar d α σ) := by
  rw [funext (radonObjective_def FStar d α σ)]
  exact (continuous_const.mul
    (((continuous_radonForward FStar).sub continuous_const).norm.pow 2)).add
    (continuous_const.mul continuous_real_univ_finiteMeasure)

private lemma tendsto_radonResidual_pdapIter_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    Tendsto (fun k ↦ radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure)
      atTop (𝓝 0) := by
  let C := max (2 * radonObjective FStar d α σ 0)
    (4 * (2 * (radonObjective FStar d α σ 0 / α) ^ 2 * ‖FStar‖ ^ 2 / σ ^ 2))
  have hlim_div : Tendsto (fun k : ℕ ↦ C / ((k : ℝ) + 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_div
    (fun k ↦ radonResidual_nonneg FStar d hα.le σ _)
    (fun k ↦ radonResidual_pdapIter_zero_le_div_add_two FStar d hα hσ k)

/-- **Weak* (narrow) cluster-point optimality**: when `Y` is finite-dimensional, every narrow
cluster point `μStar : FiniteMeasure K` of `(pdapIter FStar d α σ 0 hα ·).toMeasure` is a global
minimizer of `radonObjective FStar d α σ` over `FiniteMeasure K`. -/
theorem isMin_of_clusterPt_pdapIter_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) {μStar : FiniteMeasure K}
    (hclus : ClusterPt μStar
      (Filter.map (fun k ↦ (pdapIter FStar d α σ 0 hα k).toMeasure) atTop)) :
    ∀ μ : FiniteMeasure K,
      radonObjective FStar d α σ μStar ≤ radonObjective FStar d α σ μ := by
  have hcont_res : Continuous (radonResidual FStar d α σ) := by
    rw [funext (radonResidual_def FStar d α σ)]
    exact (continuous_radonObjective_aux FStar d α σ).sub continuous_const
  have hclus_res : ClusterPt (radonResidual FStar d α σ μStar)
      (Filter.map (fun k ↦ radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα k).toMeasure)
        atTop) := by
    change ClusterPt (radonResidual FStar d α σ μStar)
      (Filter.map ((radonResidual FStar d α σ) ∘
        fun k ↦ (pdapIter FStar d α σ 0 hα k).toMeasure) atTop)
    rw [← Filter.map_map]
    exact hclus.map hcont_res.continuousAt tendsto_map
  have hr0 : radonResidual FStar d α σ μStar = 0 :=
    eq_of_nhds_neBot
      (hclus_res.mono (tendsto_radonResidual_pdapIter_zero FStar d hα hσ)).neBot
  intro μ
  have hle := radonInfVal_le_radonObjective FStar d hα.le σ μ
  rw [radonResidual_def] at hr0; linarith

/-- When `Y` is finite-dimensional, the limit `μStar : FiniteMeasure K` of any narrowly convergent
subsequence `(pdapIter FStar d α σ 0 hα (φ m)).toMeasure` (`StrictMono φ`) is a global minimizer
of `radonObjective FStar d α σ` over `FiniteMeasure K`. -/
theorem isMin_of_subseq_tendsto_pdapIter_zero [Nonempty K] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) {μStar : FiniteMeasure K} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (htend : Tendsto (fun m ↦ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure) atTop (𝓝 μStar)) :
    ∀ μ : FiniteMeasure K,
      radonObjective FStar d α σ μStar ≤ radonObjective FStar d α σ μ := by
  have hcont_res : Continuous (radonResidual FStar d α σ) := by
    rw [funext (radonResidual_def FStar d α σ)]
    exact (continuous_radonObjective_aux FStar d α σ).sub continuous_const
  have h1 : Tendsto (fun m ↦ radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure)
      atTop (𝓝 (radonResidual FStar d α σ μStar)) :=
    (hcont_res.tendsto μStar).comp htend
  have h2 : Tendsto (fun m ↦ radonResidual FStar d α σ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure)
      atTop (𝓝 0) :=
    (tendsto_radonResidual_pdapIter_zero FStar d hα hσ).comp hφ.tendsto_atTop
  have hr0 : radonResidual FStar d α σ μStar = 0 := tendsto_nhds_unique h1 h2
  intro μ
  have hle := radonInfVal_le_radonObjective FStar d hα.le σ μ
  rw [radonResidual_def] at hr0; linarith

end TopologicalDomain

section MetricDomain

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [Nonempty K]

/-- On any nonempty compact metric Borel space `K`, the PDAP measure sequence
`(pdapIter FStar d α σ 0 hα ·).toMeasure` admits a narrowly convergent subsequence in
`FiniteMeasure K`. -/
theorem exists_subseq_tendsto_pdapIter_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y) {α : ℝ}
    (hα : 0 < α) (σ : ℝ) :
    ∃ μStar : FiniteMeasure K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure) atTop (𝓝 μStar) := by
  let μSeq : ℕ → Measure K := fun k ↦ ((pdapIter FStar d α σ 0 hα k).toMeasure : Measure K)
  let M : ℝ≥0∞ := ENNReal.ofReal (radonObjective FStar d α σ 0 / α)
  have hmass : ∀ k, μSeq k Set.univ ≤ M := fun k ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μSeq k) Set.univ)]
    exact ENNReal.ofReal_le_ofReal (mass_pdapIter_le FStar d α σ 0 hα k)
  obtain ⟨ν, φ, -, hν_fin, -, hφ_mono, hvague⟩ :=
    exists_subseq_vague_tendsto μSeq ENNReal.ofReal_ne_top hmass
  let μStar : FiniteMeasure K := ⟨ν, hν_fin⟩
  refine ⟨μStar, φ, hφ_mono, FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g ↦ ?_⟩
  let f : C_c(K, ℝ) := ⟨g.toContinuousMap, HasCompactSupport.of_compactSpace g⟩
  exact hvague f

/-- **Sequential weak* (narrow) compactness and global optimality of PDAP cluster points**: on a
nonempty compact metric Borel space `K` with finite-dimensional observation space `Y`, the exact
PDAP iterate sequence `(pdapIter FStar d α σ 0 hα ·).toMeasure` admits a narrowly convergent
subsequence, and the limit of every narrowly convergent subsequence is a global minimizer of
`radonObjective FStar d α σ`. -/
theorem exists_subseq_tendsto_and_isMin_pdapIter_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] (FStar : Y →L[ℝ] C(K, ℝ)) (d : Y)
    {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    (∃ μStar : FiniteMeasure K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure) atTop (𝓝 μStar)) ∧
    ∀ (μStar : FiniteMeasure K) (φ : ℕ → ℕ), StrictMono φ →
      Tendsto (fun m ↦ (pdapIter FStar d α σ 0 hα (φ m)).toMeasure) atTop (𝓝 μStar) →
      ∀ μ : FiniteMeasure K, radonObjective FStar d α σ μStar ≤ radonObjective FStar d α σ μ :=
  ⟨exists_subseq_tendsto_pdapIter_zero FStar d hα σ,
    fun _ _ hφ htend ↦ isMin_of_subseq_tendsto_pdapIter_zero FStar d hα hσ hφ htend⟩

end MetricDomain

end NarrowCluster

end PaperLib.Optimization
