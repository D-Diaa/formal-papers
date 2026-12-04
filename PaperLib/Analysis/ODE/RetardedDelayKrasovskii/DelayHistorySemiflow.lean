/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.ContinuousMap.Compact

import PaperLib.Analysis.DelayDifferential.MethodOfSteps
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# History-Segment Banach Spaces and Retarded Delay Solution Semiflows

Reusable theory under standard Lean axioms for constant-delay retarded functional differential
equations $x'(t) = F(x(t), x(t - \tau))$ on Banach history-segment spaces
$\mathcal{C}([-\tau, 0], E)$:

1. **Banach history segments (`HistorySegment`)**: canonical abbreviation
   `C(Set.Icc (-τ) 0, E)` inheriting its uniform Banach structure from Mathlib, together with
   sliding window extraction (`historySlice`, `historySliceOfIci`), endpoint evaluations
   (`evalZero`, `evalDelay`), norm bounds, translation identities, continuity of the history
   trajectory, and the autonomous and nonautonomous retarded solution predicates
   (`IsRetardedDelaySolution`, `IsNonautonomousRetardedSolution`).
2. **Method-of-steps well-posedness, semiflow cocycle, and continuous dependence**:
   global existence and uniqueness on any Banach space (`retardedMethodOfSteps_uniqueSolution`),
   nonautonomous uniqueness on `[0, T]` via Grönwall (`retardedNonautonomous_uniqueOn_Icc`),
   the history-space solution semiflow (`retardedSemiflow`) with identity and cocycle laws
   (`retardedSemiflow_zero`, `retardedSemiflow_add`), and explicit exponential continuous dependence
   (`retardedSolution_norm_sub_le`, `retardedSemiflow_dist_le`).
3. **Concrete non-vacuity witnesses**: `historySegment_witness`, `retardedSemiflow_witness`, and
   `retardedNonautonomous_witness`.

## Main declarations

* History segments & solutions: `Analysis.DelayKrasovskiiLienard.HistorySegment`,
  `Analysis.DelayKrasovskiiLienard.historySlice`,
  `Analysis.DelayKrasovskiiLienard.historySliceOfIci`,
  `Analysis.DelayKrasovskiiLienard.evalZero`, `Analysis.DelayKrasovskiiLienard.evalDelay`,
  `Analysis.DelayKrasovskiiLienard.IsRetardedDelaySolution`,
  `Analysis.DelayKrasovskiiLienard.IsNonautonomousRetardedSolution`.
* Method of steps & semiflow:
  `Analysis.DelayKrasovskiiLienard.retardedMethodOfSteps_uniqueSolution`,
  `Analysis.DelayKrasovskiiLienard.retardedNonautonomous_uniqueOn_Icc`,
  `Analysis.DelayKrasovskiiLienard.retardedSolution`,
  `Analysis.DelayKrasovskiiLienard.retardedSemiflow`,
  `Analysis.DelayKrasovskiiLienard.retardedSemiflow_zero`,
  `Analysis.DelayKrasovskiiLienard.retardedSemiflow_add`,
  `Analysis.DelayKrasovskiiLienard.retardedSolution_norm_sub_le`,
  `Analysis.DelayKrasovskiiLienard.retardedSemiflow_dist_le`.
* Witnesses: `Analysis.DelayKrasovskiiLienard.historySegment_witness`,
  `Analysis.DelayKrasovskiiLienard.retardedSemiflow_witness`,
  `Analysis.DelayKrasovskiiLienard.retardedNonautonomous_witness`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Analysis.DelayKrasovskiiLienard

/-! ### 1. Banach History Segments and Retarded Solution Predicates -/

section HistorySegments

/-- The space of continuous history segments on `[-τ, 0]` valued in `E`. When `E` is a normed or
Banach space over `ℝ`, this abbreviation inherits the uniform `NormedAddCommGroup`, `NormedSpace`,
and `CompleteSpace` instances directly from `ContinuousMap` on the compact `Set.Icc (-τ) 0`.
-/
abbrev HistorySegment (τ : ℝ) (E : Type*) [TopologicalSpace E] :=
  C(Set.Icc (-τ) 0, E)

/-- Extract the history segment `θ ↦ x (t + θ)` on `[-τ, 0]` from a curve `x : ℝ → E` continuous on
`[t - τ, t]`. -/
@[expose] def historySlice (τ : ℝ) {E : Type*} [TopologicalSpace E] (x : ℝ → E) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) : HistorySegment τ E :=
  ⟨fun θ ↦ x (t + θ.1),
    hx.comp_continuous (continuous_const.add continuous_subtype_val) fun θ ↦
      ⟨(sub_eq_add_neg t τ).trans_le (add_le_add_right θ.2.1 t),
        (add_le_add_right θ.2.2 t).trans_eq (add_zero t)⟩⟩

/-- Definitional unfolding of `historySlice`. -/
theorem historySlice_def (τ : ℝ) {E : Type*} [TopologicalSpace E] (x : ℝ → E) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) :
    historySlice τ x t hx =
      ⟨fun θ ↦ x (t + θ.1),
        hx.comp_continuous (continuous_const.add continuous_subtype_val) fun θ ↦
          ⟨(sub_eq_add_neg t τ).trans_le (add_le_add_right θ.2.1 t),
            (add_le_add_right θ.2.2 t).trans_eq (add_zero t)⟩⟩ :=
  rfl

/-- Pointwise evaluation of `historySlice`. -/
@[simp, grind =]
theorem historySlice_apply (τ : ℝ) {E : Type*} [TopologicalSpace E] (x : ℝ → E) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - τ) t)) (θ : Set.Icc (-τ) 0) :
    historySlice τ x t hx θ = x (t + θ.1) :=
  rfl

/-- History segment extracted at `max t 0` from a curve continuous on `Set.Ici (-τ)`. For every
`t ≥ 0` this coincides with `historySlice τ x t`, while remaining globally defined on `ℝ`. -/
def historySliceOfIci {τ : ℝ} {E : Type*} [TopologicalSpace E] {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici (-τ))) (t : ℝ) : HistorySegment τ E :=
  historySlice τ x (max t 0) (hx.mono fun s hs ↦ by
    simp only [Set.mem_Ici]
    linarith [le_max_right t 0, hs.1])

/-- Pointwise evaluation of `historySliceOfIci` for `0 ≤ t`. -/
@[simp, grind =]
theorem historySliceOfIci_apply_of_nonneg {τ : ℝ} {E : Type*} [TopologicalSpace E] {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) (θ : Set.Icc (-τ) 0) :
    historySliceOfIci hx t θ = x (t + θ.1) := by
  simp [historySliceOfIci, max_eq_left ht]

/-- At `t = 0`, `historySliceOfIci hx 0` evaluates to `x θ`. -/
theorem historySliceOfIci_zero_apply {τ : ℝ} {E : Type*} [TopologicalSpace E] {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici (-τ))) (θ : Set.Icc (-τ) 0) :
    historySliceOfIci hx 0 θ = x θ.1 := by
  simp [historySliceOfIci]

/-- Agreement of `historySliceOfIci hx t` with `historySlice τ x t` for `0 ≤ t`. -/
theorem historySliceOfIci_eq_historySlice {τ : ℝ} {E : Type*} [TopologicalSpace E] {x : ℝ → E}
    (hx : ContinuousOn x (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t)
    (hxt : ContinuousOn x (Set.Icc (t - τ) t)) :
    historySliceOfIci hx t = historySlice τ x t hxt := by
  ext θ
  exact historySliceOfIci_apply_of_nonneg hx ht θ

/-- Evaluate a history segment at the current time `θ = 0`. -/
@[expose] def evalZero {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) : E :=
  φ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

/-- Pointwise evaluation of `evalZero`. -/
@[simp, grind =]
theorem evalZero_apply {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) :
    evalZero hτ φ = φ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩ :=
  rfl

/-- Evaluating a history slice at `0` recovers `x t`. -/
theorem evalZero_historySlice {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (x : ℝ → E) (t : ℝ) (hx : ContinuousOn x (Set.Icc (t - τ) t)) :
    evalZero hτ (historySlice τ x t hx) = x t := by
  simp [evalZero]

/-- Evaluating `historySliceOfIci hx t` at `0` recovers `x t` for `0 ≤ t`. -/
theorem evalZero_historySliceOfIci {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    {x : ℝ → E} (hx : ContinuousOn x (Set.Ici (-τ))) {t : ℝ} (ht : 0 ≤ t) :
    evalZero hτ (historySliceOfIci hx t) = x t := by
  simp [evalZero, historySliceOfIci_apply_of_nonneg hx ht]

/-- Evaluate a history segment at the delayed endpoint `θ = -τ`. -/
@[expose] def evalDelay {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) : E :=
  φ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩

/-- Pointwise evaluation of `evalDelay`. -/
@[simp, grind =]
theorem evalDelay_apply {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) :
    evalDelay hτ φ = φ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩ :=
  rfl

/-- Evaluating a history slice at `-τ` recovers `x (t - τ)`. -/
theorem evalDelay_historySlice {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (x : ℝ → E) (t : ℝ) (hx : ContinuousOn x (Set.Icc (t - τ) t)) :
    evalDelay hτ (historySlice τ x t hx) = x (t - τ) := by
  simp [evalDelay, sub_eq_add_neg]

/-- Norm bound for `evalZero` in terms of the supremum norm on `HistorySegment τ E`. -/
theorem norm_evalZero_le {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [NormedAddCommGroup E]
    (φ : HistorySegment τ E) :
    ‖evalZero hτ φ‖ ≤ ‖φ‖ :=
  ContinuousMap.norm_coe_le_norm φ ⟨0, neg_nonpos.mpr hτ, le_rfl⟩

/-- Norm bound for `evalDelay` in terms of the supremum norm on `HistorySegment τ E`. -/
theorem norm_evalDelay_le {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [NormedAddCommGroup E]
    (φ : HistorySegment τ E) :
    ‖evalDelay hτ φ‖ ≤ ‖φ‖ :=
  ContinuousMap.norm_coe_le_norm φ ⟨-τ, le_rfl, neg_nonpos.mpr hτ⟩

/-- Uniform norm bound on a `historySlice` from a pointwise bound on `[t - τ, t]`. -/
theorem norm_historySlice_le {τ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {t M : ℝ} (hM : 0 ≤ M) (hx : ContinuousOn x (Set.Icc (t - τ) t))
    (hb : ∀ s ∈ Set.Icc (t - τ) t, ‖x s‖ ≤ M) :
    ‖historySlice τ x t hx‖ ≤ M := by
  refine (ContinuousMap.norm_le _ hM).2 fun θ ↦ ?_
  exact hb (t + θ.1) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

/-- Every value `x s` on `[t - τ, t]` has norm bounded by `‖historySlice τ x t hx‖`. -/
theorem norm_le_norm_historySlice {τ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} {t s : ℝ} (hx : ContinuousOn x (Set.Icc (t - τ) t))
    (hs : s ∈ Set.Icc (t - τ) t) :
    ‖x s‖ ≤ ‖historySlice τ x t hx‖ := by
  have hθ : s - t ∈ Set.Icc (-τ) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := ContinuousMap.norm_coe_le_norm (historySlice τ x t hx) ⟨s - t, hθ⟩
  simpa only [historySlice_apply, add_sub_cancel] using h

/-- Translation identity for `historySlice`: shifting the underlying trajectory by `s` shifts the
slice center from `t` to `s + t`. -/
theorem historySlice_add {τ : ℝ} {E : Type*} [TopologicalSpace E] (x : ℝ → E) (s t : ℝ)
    (hx : ContinuousOn x (Set.Icc (s + t - τ) (s + t)))
    (hx' : ContinuousOn (fun u ↦ x (s + u)) (Set.Icc (t - τ) t)) :
    historySlice τ (fun u ↦ x (s + u)) t hx' = historySlice τ x (s + t) hx := by
  ext θ
  simp [add_assoc]

/-- Continuity of the history trajectory `t ↦ historySliceOfIci hx t` on `[0, ∞)` valued in the
uniform normed space `HistorySegment τ E`. -/
theorem continuousOn_historySliceOfIci {τ : ℝ} {E : Type*} [NormedAddCommGroup E]
    {x : ℝ → E} (hx : ContinuousOn x (Set.Ici (-τ))) :
    ContinuousOn (historySliceOfIci hx) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  have hcomp : UniformContinuousOn x (Set.Icc (-τ) (t + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hx.mono Icc_subset_Ici_self)
  obtain ⟨δ₁, hδ₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hcomp (ε / 2) (half_pos hε)
  refine ⟨min δ₁ 1, lt_min hδ₁ zero_lt_one, fun t' ht' hdist ↦ ?_⟩
  have ht_nonneg : 0 ≤ t := mem_Ici.mp ht
  have ht'_nonneg : 0 ≤ t' := mem_Ici.mp ht'
  have hdist₁ : dist t' t < δ₁ := hdist.trans_le (min_le_left _ _)
  have hdist_one : dist t' t < 1 := hdist.trans_le (min_le_right _ _)
  have ht'_le : t' ≤ t + 1 := by
    rw [Real.dist_eq] at hdist_one
    linarith [(abs_lt.mp hdist_one).2]
  rw [dist_eq_norm]
  have hbound : ‖historySliceOfIci hx t' - historySliceOfIci hx t‖ ≤ ε / 2 := by
    refine (ContinuousMap.norm_le _ (half_pos hε).le).2 fun θ ↦ ?_
    change ‖historySliceOfIci hx t' θ - historySliceOfIci hx t θ‖ ≤ ε / 2
    rw [historySliceOfIci_apply_of_nonneg hx ht'_nonneg,
      historySliceOfIci_apply_of_nonneg hx ht_nonneg, ← dist_eq_norm]
    have hmem' : t' + θ.1 ∈ Set.Icc (-τ) (t + 1) :=
      ⟨by linarith [ht'_nonneg, θ.2.1], by linarith [ht'_le, θ.2.2]⟩
    have hmem : t + θ.1 ∈ Set.Icc (-τ) (t + 1) :=
      ⟨by linarith [ht_nonneg, θ.2.1], by linarith [θ.2.2]⟩
    have hshift : dist (t' + θ.1) (t + θ.1) < δ₁ := by
      simpa [Real.dist_eq] using hdist₁
    exact (huc (t' + θ.1) hmem' (t + θ.1) hmem hshift).le
  linarith

/-- Global autonomous retarded constant-delay solution predicate on `[-τ, ∞)` with initial history
segment `φ : HistorySegment τ E`. -/
@[expose] def IsRetardedDelaySolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) : Prop :=
  (∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Ici (-τ)) ∧
    ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t) (x (t - τ))) (Set.Ici 0) t

/-- Definitional unfolding of `IsRetardedDelaySolution`. -/
theorem isRetardedDelaySolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) :
    IsRetardedDelaySolution F τ φ x =
      ((∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t) (x (t - τ))) (Set.Ici 0) t) :=
  rfl

/-- Equivalent characterization of `IsRetardedDelaySolution`. -/
@[simp, grind =]
theorem isRetardedDelaySolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) :
    IsRetardedDelaySolution F τ φ x ↔
      (∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Ici (-τ)) ∧
        ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (F (x t) (x (t - τ))) (Set.Ici 0) t :=
  Iff.rfl

/-- Agreement of a retarded delay solution with its initial history segment on `[-τ, 0]`. -/
theorem IsRetardedDelaySolution.eqOn_history {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) :
    ∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ :=
  hx.1

/-- Continuity of a retarded delay solution on `[-τ, ∞)`. -/
theorem IsRetardedDelaySolution.continuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) :
    ContinuousOn x (Set.Ici (-τ)) :=
  hx.2.1

/-- Within-interval derivative of a retarded delay solution at any `t ∈ [0, ∞)`. -/
theorem IsRetardedDelaySolution.hasDerivWithinAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E → E} {τ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) {t : ℝ} (ht : t ∈ Set.Ici (0 : ℝ)) :
    HasDerivWithinAt x (F (x t) (x (t - τ))) (Set.Ici 0) t :=
  hx.2.2 t ht

/-- Two-sided derivative of a retarded delay solution at any strictly positive time `t > 0`. -/
theorem IsRetardedDelaySolution.hasDerivAt_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E → E} {τ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (F (x t) (x (t - τ))) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At time `t = 0`, the extracted history slice of a retarded delay solution equals `φ`. -/
theorem IsRetardedDelaySolution.historySliceOfIci_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E → E} {τ : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) :
    historySliceOfIci hx.continuousOn 0 = φ := by
  ext θ
  rw [historySliceOfIci_zero_apply]
  exact hx.eqOn_history θ

/-- Time-shift invariance of autonomous retarded delay solutions: for any `s ≥ 0`, the shifted
curve `u ↦ x (s + u)` is a retarded delay solution with initial history `historySliceOfIci hx s`.
-/
theorem IsRetardedDelaySolution.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ s : ℝ} {φ : HistorySegment τ E} {x : ℝ → E}
    (hx : IsRetardedDelaySolution F τ φ x) (hs : 0 ≤ s) :
    IsRetardedDelaySolution F τ (historySliceOfIci hx.continuousOn s) (fun u ↦ x (s + u)) := by
  refine ⟨fun θ ↦ (historySliceOfIci_apply_of_nonneg hx.continuousOn hs θ).symm, ?_, ?_⟩
  · refine hx.continuousOn.comp (continuous_const.add continuous_id).continuousOn ?_
    intro u hu
    simp only [Set.mem_Ici] at hu ⊢
    linarith
  · intro u hu
    have hsu : s + u ∈ Set.Ici (0 : ℝ) := by
      simp only [Set.mem_Ici] at hu ⊢
      linarith
    have hdx : HasDerivWithinAt x (F (x (s + u)) (x (s + u - τ))) (Set.Ici 0) (s + u) :=
      hx.hasDerivWithinAt hsu
    have hlin : HasDerivWithinAt (fun r : ℝ ↦ s + r) 1 (Set.Ici 0) u := by
      simpa using (hasDerivAt_id u).const_add s |>.hasDerivWithinAt (s := Set.Ici 0)
    have hmaps : Set.MapsTo (fun r : ℝ ↦ s + r) (Set.Ici 0) (Set.Ici 0) := by
      intro r hr
      simp only [Set.mem_Ici] at hr ⊢
      linarith
    have hcomp := hdx.scomp u hlin hmaps
    simpa [Function.comp_def, one_smul, add_sub_assoc] using hcomp

/-- Nonautonomous retarded constant-delay solution predicate on `[-τ, T]` with initial history
segment `φ : HistorySegment τ E`. -/
@[expose] def IsNonautonomousRetardedSolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E → E) (τ T : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) : Prop :=
  (∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Icc (-τ) T) ∧
    ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (F t (x t) (x (t - τ))) (Set.Icc 0 T) t

/-- Definitional unfolding of `IsNonautonomousRetardedSolution`. -/
theorem isNonautonomousRetardedSolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E → E) (τ T : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) :
    IsNonautonomousRetardedSolution F τ T φ x =
      ((∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Icc (-τ) T) ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (F t (x t) (x (t - τ))) (Set.Icc 0 T) t) :=
  rfl

/-- Equivalent characterization of `IsNonautonomousRetardedSolution`. -/
@[simp, grind =]
theorem isNonautonomousRetardedSolution_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ → E → E → E) (τ T : ℝ) (φ : HistorySegment τ E) (x : ℝ → E) :
    IsNonautonomousRetardedSolution F τ T φ x ↔
      (∀ θ : Set.Icc (-τ) 0, x θ.1 = φ θ) ∧ ContinuousOn x (Set.Icc (-τ) T) ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (F t (x t) (x (t - τ))) (Set.Icc 0 T) t :=
  Iff.rfl

end HistorySegments

/-! ### 2. Method of Steps, Semiflow Cocycle, and Continuous Dependence -/

section MethodOfStepsSemiflow

private def extendHistory {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) (s : ℝ) : E :=
  φ ⟨max (-τ) (min s 0), le_max_left _ _, max_le (neg_nonpos.mpr hτ) (min_le_right s 0)⟩

private lemma extendHistory_eq {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) {s : ℝ} (hs : s ∈ Set.Icc (-τ) 0) :
    extendHistory hτ φ s = φ ⟨s, hs⟩ := by
  dsimp [extendHistory]
  congr 1
  ext
  simp [min_eq_left hs.2, max_eq_right hs.1]

private lemma continuousOn_extendHistory {τ : ℝ} (hτ : 0 ≤ τ) {E : Type*} [TopologicalSpace E]
    (φ : HistorySegment τ E) :
    ContinuousOn (extendHistory hτ φ) (Set.Icc (-τ) 0) := by
  have hcont : Continuous (extendHistory hτ φ) := by
    refine φ.continuous.comp (Continuous.subtype_mk ?_ _)
    exact continuous_const.max (continuous_id.min continuous_const)
  exact hcont.continuousOn

private lemma isRetardedDelaySolution_iff_isDelayDiffSolOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} (hτ : 0 ≤ τ) (φ : HistorySegment τ E) (x : ℝ → E) :
    IsRetardedDelaySolution F τ φ x ↔ ODE.IsDelayDiffSolOn F τ (extendHistory hτ φ) x := by
  rw [isRetardedDelaySolution_iff, ODE.isDelayDiffSolOn_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun s hs ↦ ?_, h2, h3⟩
    rw [extendHistory_eq hτ φ hs]
    exact h1 ⟨s, hs⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun θ ↦ ?_, h2, h3⟩
    simpa only [extendHistory_eq hτ φ θ.2] using h1 θ.1 θ.2

/-- **Method-of-steps global existence and uniqueness** on Banach spaces: for any positive delay
`τ > 0`, continuous `Function.uncurry F`, globally `K`-Lipschitz first argument `F · z`, and
initial history segment `φ : HistorySegment τ E`, there exists a unique curve `x : ℝ → E`
satisfying `IsRetardedDelaySolution F τ φ x` and normalized by `x t = 0` for `t < -τ`. -/
theorem retardedMethodOfSteps_uniqueSolution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (φ : HistorySegment τ E) :
    ∃! x : ℝ → E, IsRetardedDelaySolution F τ φ x ∧ ∀ t < -τ, x t = 0 := by
  have hex := ODE.exists_unique_isDelayDiffSolOn hτ (continuousOn_extendHistory hτ.le φ) hF hLip
  simpa only [isRetardedDelaySolution_iff_isDelayDiffSolOn hτ.le φ] using hex

/-- Global uniqueness on `Set.Ici (-τ)` for any two solutions of `IsRetardedDelaySolution F τ φ`. -/
theorem retardedSolution_eqOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0} {φ : HistorySegment τ E} {x₁ x₂ : ℝ → E}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z))
    (hx₁ : IsRetardedDelaySolution F τ φ x₁) (hx₂ : IsRetardedDelaySolution F τ φ x₂) :
    Set.EqOn x₁ x₂ (Set.Ici (-τ)) :=
  ODE.eqOn_of_isDelayDiffSolOn hτ hF hLip
    ((isRetardedDelaySolution_iff_isDelayDiffSolOn hτ.le φ x₁).mp hx₁)
    ((isRetardedDelaySolution_iff_isDelayDiffSolOn hτ.le φ x₂).mp hx₂)

/-- **Nonautonomous uniqueness on `[-τ, T]`** via the method of steps and integral Grönwall:
for `τ > 0`, `T ≥ 0`, continuous `F : ℝ → E → E → E` uniformly `K`-Lipschitz in its second
argument, any two solutions of `IsNonautonomousRetardedSolution F τ T φ` agree on `[-τ, T]`. -/
theorem retardedNonautonomous_uniqueOn_Icc
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E → E} {τ T : ℝ} {K : ℝ≥0} {φ : HistorySegment τ E} {x₁ x₂ : ℝ → E}
    (hτ : 0 < τ) (hT : 0 ≤ T)
    (hF : Continuous (fun p : ℝ × E × E ↦ F p.1 p.2.1 p.2.2))
    (hLip : ∀ t z, LipschitzWith K (F t · z))
    (hx₁ : IsNonautonomousRetardedSolution F τ T φ x₁)
    (hx₂ : IsNonautonomousRetardedSolution F τ T φ x₂) :
    Set.EqOn x₁ x₂ (Set.Icc (-τ) T) := by
  have hstep : ∀ k : ℕ, Set.EqOn x₁ x₂ (Set.Icc (-τ) (min T ((k : ℝ) * τ))) := by
    intro k
    induction k with
    | zero =>
      intro s hs
      have hs0 : s ∈ Set.Icc (-τ) 0 := by
        simp only [Nat.cast_zero, zero_mul, min_eq_right hT] at hs
        exact hs
      exact (hx₁.1 ⟨s, hs0⟩).trans (hx₂.1 ⟨s, hs0⟩).symm
    | succ k ih =>
      let a : ℝ := min T ((k : ℝ) * τ)
      let b : ℝ := min T (((k + 1 : ℕ) : ℝ) * τ)
      have ha_nonneg : 0 ≤ a := le_min hT (mul_nonneg (Nat.cast_nonneg k) hτ.le)
      have hab : a ≤ b := min_le_min_left T <| by
        push_cast
        linarith
      have hsub_ab : Set.Icc a b ⊆ Set.Icc (-τ) T :=
        Set.Icc_subset_Icc (by linarith [hτ, ha_nonneg]) (min_le_left _ _)
      have hcont_diff : ContinuousOn (fun s ↦ x₁ s - x₂ s) (Set.Icc a b) :=
        (hx₁.2.1.mono hsub_ab).sub (hx₂.2.1.mono hsub_ab)
      have hint_norm : IntervalIntegrable (fun s ↦ ‖x₁ s - x₂ s‖) volume a b :=
        hcont_diff.norm.intervalIntegrable_of_Icc hab
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_diff
      have ha_eq : x₁ a = x₂ a := ih ⟨by linarith [hτ, ha_nonneg], le_rfl⟩
      have hgr_ineq : ∀ t ∈ Set.Icc a b,
          ‖x₁ t - x₂ t‖ ≤ 0 + (K : ℝ) * ∫ s in a..t, ‖x₁ s - x₂ s‖ := by
        intro t ht
        obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ (x₁ t - x₂ t)
        have hcont_g : ContinuousOn (fun s ↦ g (x₁ s - x₂ s)) (Set.Icc a t) :=
          g.continuous.comp_continuousOn (hcont_diff.mono (Icc_subset_Icc_right ht.2))
        have hderiv_g : ∀ s ∈ Set.Ioo a t,
            HasDerivAt (fun r ↦ g (x₁ r - x₂ r))
              (g (F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ)))) s := by
          intro s hs
          have hs_mem : Set.Icc 0 T ∈ 𝓝 s :=
            Icc_mem_nhds (ha_nonneg.trans_lt hs.1) (hs.2.trans_le (ht.2.trans (min_le_left _ _)))
          have hs_Icc : s ∈ Set.Icc 0 T :=
            ⟨ha_nonneg.trans hs.1.le, hs.2.le.trans (ht.2.trans (min_le_left _ _))⟩
          have hd1 := (hx₁.2.2 s hs_Icc).hasDerivAt hs_mem
          have hd2 := (hx₂.2.2 s hs_Icc).hasDerivAt hs_mem
          exact g.hasFDerivAt.comp_hasDerivAt s (hd1.sub hd2)
        have hcont_rhs : ∀ x : ℝ → E, ContinuousOn x (Set.Icc (-τ) T) →
            ContinuousOn (fun s ↦ F s (x s) (x (s - τ))) (Set.Icc a t) := by
          intro x hx_cont
          have h1 : ContinuousOn x (Set.Icc a t) :=
            hx_cont.mono (Icc_subset_Icc (by linarith [hτ, ha_nonneg])
              (ht.2.trans (min_le_left _ _)))
          have h2 : ContinuousOn (fun s ↦ x (s - τ)) (Set.Icc a t) :=
            hx_cont.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
              ⟨by linarith [ha_nonneg, hs.1],
                by linarith [ht.2, min_le_left T (((k + 1 : ℕ) : ℝ) * τ), hs.2]⟩
          exact hF.comp_continuousOn (continuousOn_id.prodMk (h1.prodMk h2))
        have hint_g : IntervalIntegrable
            (fun s ↦ g (F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ)))) volume a t :=
          (g.continuous.comp_continuousOn
            ((hcont_rhs x₁ hx₁.2.1).sub (hcont_rhs x₂ hx₂.2.1))).intervalIntegrable_of_Icc ht.1
        have hftc :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_g hderiv_g hint_g
        have hga : g (x₁ a - x₂ a) = 0 := by simp [ha_eq]
        rw [hga, sub_zero] at hftc
        have hint_K : IntervalIntegrable (fun s ↦ (K : ℝ) * ‖x₁ s - x₂ s‖) volume a t :=
          ((hcont_diff.mono (Icc_subset_Icc_right ht.2)).norm.const_mul
            (K : ℝ)).intervalIntegrable_of_Icc ht.1
        have hval : ‖x₁ t - x₂ t‖ = g (x₁ t - x₂ t) := by simpa using hg_val.symm
        rw [zero_add, hval, ← hftc, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on ht.1 hint_g hint_K fun s hs ↦ ?_
        have hs_del : s - τ ∈ Set.Icc (-τ) a := by
          refine ⟨by linarith [ha_nonneg, hs.1], le_min ?_ ?_⟩
          · linarith [ht.2, min_le_left T (((k + 1 : ℕ) : ℝ) * τ), hs.2]
          · have hsb : s ≤ ((k + 1 : ℕ) : ℝ) * τ :=
              (hs.2.trans ht.2).trans (min_le_right _ _)
            push_cast at hsb
            linarith
        have hdel_eq : x₁ (s - τ) = x₂ (s - τ) := ih hs_del
        calc g (F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ)))
            ≤ ‖g (F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ)))‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ))‖ := g.le_opNorm _
          _ ≤ 1 * ‖F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₂ (s - τ))‖ :=
              mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
          _ = ‖F s (x₁ s) (x₁ (s - τ)) - F s (x₂ s) (x₁ (s - τ))‖ := by rw [one_mul, hdel_eq]
          _ ≤ (K : ℝ) * ‖x₁ s - x₂ s‖ := (hLip s (x₁ (s - τ))).norm_sub_le (x₁ s) (x₂ s)
      have hgr := ODE.norm_le_exp_of_le_add_integral hab le_rfl K.coe_nonneg
        hint_norm ⟨M, hM⟩ hgr_ineq
      intro t ht
      by_cases hta : t ≤ a
      · exact ih ⟨ht.1, hta⟩
      · have ht_ab : t ∈ Set.Icc a b := ⟨(not_le.mp hta).le, ht.2⟩
        have hzero : ‖x₁ t - x₂ t‖ ≤ 0 := by simpa using hgr t ht_ab
        exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_gt (T / τ)
  have hTk : T ≤ (k : ℝ) * τ := ((div_lt_iff₀ hτ).mp hk).le
  exact hstep k ⟨ht.1, ht.2.trans (le_min le_rfl hTk)⟩

/-- Canonical global retarded constant-delay solution on `ℝ`, normalized to `0` on `(-∞, -τ)`. -/
noncomputable def retardedSolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) : ℝ → E := by
  classical
  exact if h : ∃ x : ℝ → E, IsRetardedDelaySolution F τ φ x ∧ ∀ t < -τ, x t = 0 then
    Classical.choose h
  else
    0

/-- Definitional unfolding of `retardedSolution`. -/
theorem retardedSolution_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) :
    retardedSolution F τ φ = by
      classical
      exact if h : ∃ x : ℝ → E, IsRetardedDelaySolution F τ φ x ∧ ∀ t < -τ, x t = 0 then
        Classical.choose h
      else
        0 :=
  retardedSolution.eq_def F τ φ

/-- Below `-τ`, `retardedSolution` vanishes identically. -/
@[simp, grind =]
theorem retardedSolution_of_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (φ : HistorySegment τ E) {t : ℝ} (ht : t < -τ) :
    retardedSolution F τ φ t = 0 := by
  classical
  rw [retardedSolution_def]
  split_ifs with h
  · exact (Classical.choose_spec h).2 t ht
  · rfl

/-- Specification of `retardedSolution` under global method-of-steps hypotheses. -/
theorem retardedSolution_spec
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (φ : HistorySegment τ E) :
    IsRetardedDelaySolution F τ φ (retardedSolution F τ φ) ∧
      ∀ t < -τ, retardedSolution F τ φ t = 0 := by
  classical
  obtain ⟨x, hx, _⟩ := retardedMethodOfSteps_uniqueSolution hτ hF hLip φ
  have hex : ∃ y : ℝ → E, IsRetardedDelaySolution F τ φ y ∧ ∀ t < -τ, y t = 0 := ⟨x, hx⟩
  rw [retardedSolution_def]
  split_ifs
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `retardedSolution`. -/
theorem retardedSolution_unique
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0} {φ : HistorySegment τ E} {x : ℝ → E}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z))
    (hx : IsRetardedDelaySolution F τ φ x) (hlt : ∀ t < -τ, x t = 0) :
    x = retardedSolution F τ φ := by
  classical
  have hex : ∃ y : ℝ → E, IsRetardedDelaySolution F τ φ y ∧ ∀ t < -τ, y t = 0 := ⟨x, hx, hlt⟩
  have hspec := Classical.choose_spec hex
  rw [retardedSolution_def]
  split_ifs
  ext t
  rcases lt_or_ge t (-τ) with ht | ht
  · exact (hlt t ht).trans (hspec.2 t ht).symm
  · exact retardedSolution_eqOn hτ hF hLip hx hspec.1 ht

/-- Solution semiflow on the Banach history space `HistorySegment τ E`, advancing an initial
segment `φ` by nonnegative time `t : ℝ≥0`. -/
noncomputable def retardedSemiflow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E → E) (τ : ℝ) (t : ℝ≥0) (φ : HistorySegment τ E) : HistorySegment τ E := by
  classical
  exact if h : ContinuousOn (retardedSolution F τ φ) (Set.Ici (-τ)) then
    historySliceOfIci h (t : ℝ)
  else
    0

/-- Pointwise evaluation of `retardedSemiflow` under global well-posedness hypotheses. -/
theorem retardedSemiflow_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (t : ℝ≥0) (φ : HistorySegment τ E)
    (θ : Set.Icc (-τ) 0) :
    retardedSemiflow F τ t φ θ = retardedSolution F τ φ ((t : ℝ) + θ.1) := by
  classical
  have hcont : ContinuousOn (retardedSolution F τ φ) (Set.Ici (-τ)) :=
    (retardedSolution_spec hτ hF hLip φ).1.continuousOn
  simp only [retardedSemiflow]
  split_ifs
  exact historySliceOfIci_apply_of_nonneg hcont t.coe_nonneg θ

/-- Identity law of the retarded solution semiflow: `Φ(0) φ = φ`. -/
theorem retardedSemiflow_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (φ : HistorySegment τ E) :
    retardedSemiflow F τ 0 φ = φ := by
  ext θ
  rw [retardedSemiflow_apply hτ hF hLip 0 φ θ]
  simp only [NNReal.coe_zero, zero_add]
  exact (retardedSolution_spec hτ hF hLip φ).1.eqOn_history θ

/-- Semiflow cocycle property: `Φ(t + s) φ = Φ(t) (Φ(s) φ)` for all `t, s : ℝ≥0`. -/
theorem retardedSemiflow_add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip : ∀ z, LipschitzWith K (F · z)) (t s : ℝ≥0) (φ : HistorySegment τ E) :
    retardedSemiflow F τ (t + s) φ = retardedSemiflow F τ t (retardedSemiflow F τ s φ) := by
  have hsol := (retardedSolution_spec hτ hF hLip φ).1
  have hshift := hsol.shift s.coe_nonneg
  have hψ_eq : historySliceOfIci hsol.continuousOn (s : ℝ) = retardedSemiflow F τ s φ := by
    ext θ
    rw [historySliceOfIci_apply_of_nonneg hsol.continuousOn s.coe_nonneg θ,
      retardedSemiflow_apply hτ hF hLip s φ θ]
  rw [hψ_eq] at hshift
  have hsol_ψ := (retardedSolution_spec hτ hF hLip (retardedSemiflow F τ s φ)).1
  have heqOn := retardedSolution_eqOn hτ hF hLip hshift hsol_ψ
  ext θ
  rw [retardedSemiflow_apply hτ hF hLip (t + s) φ θ,
    retardedSemiflow_apply hτ hF hLip t (retardedSemiflow F τ s φ) θ]
  have hmem : (t : ℝ) + θ.1 ∈ Set.Ici (-τ) := by
    simp only [Set.mem_Ici]
    linarith [t.coe_nonneg, θ.2.1]
  have hpt := (heqOn hmem).symm
  simpa only [NNReal.coe_add, add_assoc, add_left_comm] using hpt.symm

/-- **Exponential continuous dependence** of trajectories on initial history: if `F` is globally
`K₁`-Lipschitz in the current state and `K₂`-Lipschitz in the delayed state, then the difference
between any two solutions satisfies
`‖x₁ t - x₂ t‖ ≤ Real.exp ((K₁ + K₂) * t) * ‖φ₁ - φ₂‖` for all `t ≥ 0`. -/
theorem retardedSolution_norm_sub_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → E} {τ : ℝ} {K₁ K₂ : ℝ≥0}
    {φ₁ φ₂ : HistorySegment τ E} {x₁ x₂ : ℝ → E}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip₁ : ∀ z, LipschitzWith K₁ (F · z))
    (hLip₂ : ∀ y, LipschitzWith K₂ (F y ·))
    (hx₁ : IsRetardedDelaySolution F τ φ₁ x₁)
    (hx₂ : IsRetardedDelaySolution F τ φ₂ x₂)
    {T : ℝ} (hT : 0 ≤ T) :
    ∀ s ∈ Set.Icc (-τ) T,
      ‖x₁ s - x₂ s‖ ≤ Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * T) * ‖φ₁ - φ₂‖ := by
  let U : ℝ → ℝ := fun t ↦ sSup ((fun r ↦ ‖x₁ r - x₂ r‖) '' Set.Icc (-τ) t)
  have hcont_diff : ContinuousOn (fun r ↦ x₁ r - x₂ r) (Set.Ici (-τ)) :=
    hx₁.continuousOn.sub hx₂.continuousOn
  have hbdd : ∀ t ≥ 0, BddAbove ((fun r ↦ ‖x₁ r - x₂ r‖) '' Set.Icc (-τ) t) := by
    intro t ht
    exact (isCompact_Icc.image_of_continuousOn
      (hcont_diff.mono Icc_subset_Ici_self).norm).bddAbove
  have hle_U : ∀ t ≥ 0, ∀ r ∈ Set.Icc (-τ) t, ‖x₁ r - x₂ r‖ ≤ U t := fun t ht r hr ↦
    le_csSup (hbdd t ht) ⟨r, hr, rfl⟩
  have hU_nonneg : ∀ t ≥ 0, 0 ≤ U t := fun t ht ↦
    (norm_nonneg (x₁ 0 - x₂ 0)).trans (hle_U t ht 0 ⟨neg_nonpos.mpr hτ.le, ht⟩)
  have hU_mono : MonotoneOn U (Set.Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂ h12
    have hne : ((fun r ↦ ‖x₁ r - x₂ r‖) '' Set.Icc (-τ) t₁).Nonempty :=
      ⟨‖x₁ 0 - x₂ 0‖, 0, ⟨neg_nonpos.mpr hτ.le, ht₁.1⟩, rfl⟩
    exact csSup_le_csSup (hbdd t₂ ht₂.1) hne (Set.image_mono (Set.Icc_subset_Icc_right h12))
  have hint_U : IntervalIntegrable (fun s ↦ |U s|) volume 0 T := by
    have hmono_abs : MonotoneOn (fun s ↦ |U s|) (Set.Icc 0 T) := by
      intro t₁ ht₁ t₂ ht₂ h12
      dsimp only
      rw [abs_of_nonneg (hU_nonneg t₁ ht₁.1), abs_of_nonneg (hU_nonneg t₂ ht₂.1)]
      exact hU_mono ht₁ ht₂ h12
    have hmono_uIcc : MonotoneOn (fun s ↦ |U s|) (Set.uIcc 0 T) := by
      rw [uIcc_of_le hT]
      exact hmono_abs
    exact hmono_uIcc.intervalIntegrable
  have hbdd_U : ∃ M, ∀ s ∈ Set.Icc 0 T, |U s| ≤ M := by
    refine ⟨U T, fun s hs ↦ ?_⟩
    rw [abs_of_nonneg (hU_nonneg s hs.1)]
    exact hU_mono hs (right_mem_Icc.mpr hT) hs.2
  let L : ℝ := (K₁ : ℝ) + (K₂ : ℝ)
  have hL_nonneg : 0 ≤ L := add_nonneg K₁.coe_nonneg K₂.coe_nonneg
  have hgr_ineq : ∀ t ∈ Set.Icc 0 T, |U t| ≤ ‖φ₁ - φ₂‖ + L * ∫ s in 0..t, |U s| := by
    intro t ht
    rw [abs_of_nonneg (hU_nonneg t ht.1)]
    have hne : ((fun r ↦ ‖x₁ r - x₂ r‖) '' Set.Icc (-τ) t).Nonempty :=
      ⟨‖x₁ 0 - x₂ 0‖, 0, ⟨neg_nonpos.mpr hτ.le, ht.1⟩, rfl⟩
    have hint_Ut : IntervalIntegrable (fun s ↦ |U s|) volume 0 t := by
      refine hint_U.mono_set ?_
      rw [uIcc_of_le ht.1, uIcc_of_le hT]
      exact Icc_subset_Icc_right ht.2
    have hInt_nonneg : 0 ≤ ∫ s in 0..t, |U s| :=
      intervalIntegral.integral_nonneg ht.1 fun s _ ↦ abs_nonneg _
    refine csSup_le hne ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases le_or_gt r 0 with hr0 | hr0
    · have hmem : r ∈ Set.Icc (-τ) 0 := ⟨hr.1, hr0⟩
      have hφ : ‖x₁ r - x₂ r‖ ≤ ‖φ₁ - φ₂‖ := by
        rw [hx₁.eqOn_history ⟨r, hmem⟩, hx₂.eqOn_history ⟨r, hmem⟩]
        exact ContinuousMap.norm_coe_le_norm (φ₁ - φ₂) ⟨r, hmem⟩
      linarith [mul_nonneg hL_nonneg hInt_nonneg]
    · obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector'' ℝ (x₁ r - x₂ r)
      have hcont_g : ContinuousOn (fun s ↦ g (x₁ s - x₂ s)) (Set.Icc 0 r) :=
        g.continuous.comp_continuousOn
          (hcont_diff.mono fun s hs ↦ mem_Ici.mpr (by linarith [hτ, hs.1]))
      have hderiv_g : ∀ s ∈ Set.Ioo 0 r,
          HasDerivAt (fun u ↦ g (x₁ u - x₂ u))
            (g (F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ)))) s := fun s hs ↦
        g.hasFDerivAt.comp_hasDerivAt s
          ((hx₁.hasDerivAt_of_pos hs.1).sub (hx₂.hasDerivAt_of_pos hs.1))
      have hcont_F : ∀ x : ℝ → E, ContinuousOn x (Set.Ici (-τ)) →
          ContinuousOn (fun s ↦ F (x s) (x (s - τ))) (Set.Icc 0 r) := by
        intro x hx_c
        have h1 : ContinuousOn x (Set.Icc 0 r) :=
          hx_c.mono fun s hs ↦ mem_Ici.mpr (by linarith [hτ, hs.1])
        have h2 : ContinuousOn (fun s ↦ x (s - τ)) (Set.Icc 0 r) :=
          hx_c.comp (continuous_id.sub continuous_const).continuousOn fun s hs ↦
            mem_Ici.mpr (by linarith [hs.1])
        exact hF.comp_continuousOn (h1.prodMk h2)
      have hint_g : IntervalIntegrable
          (fun s ↦ g (F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ)))) volume 0 r :=
        (g.continuous.comp_continuousOn
          ((hcont_F x₁ hx₁.continuousOn).sub
            (hcont_F x₂ hx₂.continuousOn))).intervalIntegrable_of_Icc hr0.le
      have hftc :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr0.le hcont_g hderiv_g hint_g
      have h0_mem : (0 : ℝ) ∈ Set.Icc (-τ) 0 := ⟨neg_nonpos.mpr hτ.le, le_rfl⟩
      have hg0 : g (x₁ 0 - x₂ 0) ≤ ‖φ₁ - φ₂‖ := by
        calc g (x₁ 0 - x₂ 0)
            ≤ ‖g (x₁ 0 - x₂ 0)‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖x₁ 0 - x₂ 0‖ := g.le_opNorm _
          _ ≤ 1 * ‖x₁ 0 - x₂ 0‖ := mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
          _ = ‖φ₁ ⟨0, h0_mem⟩ - φ₂ ⟨0, h0_mem⟩‖ := by
              rw [one_mul, hx₁.eqOn_history ⟨0, h0_mem⟩, hx₂.eqOn_history ⟨0, h0_mem⟩]
          _ ≤ ‖φ₁ - φ₂‖ := ContinuousMap.norm_coe_le_norm (φ₁ - φ₂) ⟨0, h0_mem⟩
      have hint_Ur : IntervalIntegrable (fun s ↦ |U s|) volume 0 r := by
        refine hint_Ut.mono_set ?_
        rw [uIcc_of_le hr0.le, uIcc_of_le ht.1]
        exact Icc_subset_Icc_right hr.2
      have hint_mono_r : ∫ s in 0..r,
            g (F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))) ≤
          L * ∫ s in 0..r, |U s| := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on hr0.le hint_g (hint_Ur.const_mul L) fun s hs ↦ ?_
        have htri : ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖ ≤
            (K₁ : ℝ) * ‖x₁ s - x₂ s‖ + (K₂ : ℝ) * ‖x₁ (s - τ) - x₂ (s - τ)‖ := by
          calc ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖
              = ‖(F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₁ (s - τ))) +
                  (F (x₂ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ)))‖ := by abel_nf
            _ ≤ ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₁ (s - τ))‖ +
                  ‖F (x₂ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖ := norm_add_le _ _
            _ ≤ (K₁ : ℝ) * ‖x₁ s - x₂ s‖ + (K₂ : ℝ) * ‖x₁ (s - τ) - x₂ (s - τ)‖ :=
                add_le_add ((hLip₁ _).norm_sub_le _ _) ((hLip₂ _).norm_sub_le _ _)
        have hcur : ‖x₁ s - x₂ s‖ ≤ |U s| := by
          rw [abs_of_nonneg (hU_nonneg s hs.1)]
          exact hle_U s hs.1 s ⟨by linarith [hτ, hs.1], le_rfl⟩
        have hdel : ‖x₁ (s - τ) - x₂ (s - τ)‖ ≤ |U s| := by
          rw [abs_of_nonneg (hU_nonneg s hs.1)]
          exact hle_U s hs.1 (s - τ) ⟨by linarith [hs.1], by linarith [hτ]⟩
        calc g (F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ)))
            ≤ ‖g (F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ)))‖ := le_abs_self _
          _ ≤ ‖g‖ * ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖ := g.le_opNorm _
          _ ≤ 1 * ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖ :=
              mul_le_mul_of_nonneg_right hg_norm (norm_nonneg _)
          _ = ‖F (x₁ s) (x₁ (s - τ)) - F (x₂ s) (x₂ (s - τ))‖ := one_mul _
          _ ≤ (K₁ : ℝ) * ‖x₁ s - x₂ s‖ + (K₂ : ℝ) * ‖x₁ (s - τ) - x₂ (s - τ)‖ := htri
          _ ≤ (K₁ : ℝ) * |U s| + (K₂ : ℝ) * |U s| :=
              add_le_add (mul_le_mul_of_nonneg_left hcur K₁.coe_nonneg)
                (mul_le_mul_of_nonneg_left hdel K₂.coe_nonneg)
          _ = L * |U s| := by dsimp [L]; ring
      have hint_rt : ∫ s in 0..r, |U s| ≤ ∫ s in 0..t, |U s| := by
        have hint_tail : IntervalIntegrable (fun s ↦ |U s|) volume r t := by
          refine hint_Ut.mono_set ?_
          rw [uIcc_of_le hr.2, uIcc_of_le ht.1]
          exact Icc_subset_Icc_left hr0.le
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_Ur hint_tail
        have htail_nonneg : 0 ≤ ∫ s in r..t, |U s| :=
          intervalIntegral.integral_nonneg hr.2 fun s _ ↦ abs_nonneg _
        linarith
      have hval : ‖x₁ r - x₂ r‖ = g (x₁ r - x₂ r) := by simpa using hg_val.symm
      have hmul_rt := mul_le_mul_of_nonneg_left hint_rt hL_nonneg
      linarith
  have hgr := ODE.abs_le_exp_of_le_add_integral hT (norm_nonneg _) hL_nonneg hint_U hbdd_U hgr_ineq
  intro s hs
  have hUT := hgr T (right_mem_Icc.mpr hT)
  rw [abs_of_nonneg (hU_nonneg T hT), sub_zero] at hUT
  calc ‖x₁ s - x₂ s‖
      ≤ U T := hle_U T hT s hs
    _ ≤ ‖φ₁ - φ₂‖ * Real.exp (L * T) := hUT
    _ = Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * T) * ‖φ₁ - φ₂‖ := by dsimp [L]; ring

/-- Exponential Lipschitz dependence of the solution semiflow `retardedSemiflow F τ t` on its
initial history segment: `dist (Φ t φ₁) (Φ t φ₂) ≤ exp ((K₁ + K₂) * t) * dist φ₁ φ₂`. -/
theorem retardedSemiflow_dist_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E → E} {τ : ℝ} {K₁ K₂ : ℝ≥0}
    (hτ : 0 < τ) (hF : Continuous (Function.uncurry F))
    (hLip₁ : ∀ z, LipschitzWith K₁ (F · z))
    (hLip₂ : ∀ y, LipschitzWith K₂ (F y ·))
    (t : ℝ≥0) (φ₁ φ₂ : HistorySegment τ E) :
    dist (retardedSemiflow F τ t φ₁) (retardedSemiflow F τ t φ₂) ≤
      Real.exp (((K₁ : ℝ) + (K₂ : ℝ)) * (t : ℝ)) * dist φ₁ φ₂ := by
  have hx₁ := (retardedSolution_spec hτ hF hLip₁ φ₁).1
  have hx₂ := (retardedSolution_spec hτ hF hLip₁ φ₂).1
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun θ ↦ ?_
  change ‖retardedSemiflow F τ t φ₁ θ - retardedSemiflow F τ t φ₂ θ‖ ≤ _
  rw [retardedSemiflow_apply hτ hF hLip₁ t φ₁ θ, retardedSemiflow_apply hτ hF hLip₁ t φ₂ θ]
  exact retardedSolution_norm_sub_le hτ hF hLip₁ hLip₂ hx₁ hx₂ t.coe_nonneg ((t : ℝ) + θ.1)
    ⟨by linarith [t.coe_nonneg, θ.2.1], by linarith [θ.2.2]⟩

end MethodOfStepsSemiflow

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness for `HistorySegment`, `historySlice`, `evalZero`, `evalDelay`, and norm
bounds on the exponential curve `t ↦ exp (-t)` with delay `τ = 1`. -/
theorem historySegment_witness :
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let hx : ContinuousOn x (Set.Ici (-1 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    let φ : HistorySegment 1 ℝ := historySliceOfIci hx 0
    evalZero zero_le_one φ = 1 ∧ evalDelay zero_le_one φ = Real.exp 1 ∧
      ‖φ‖ ≤ Real.exp 1 := by
  intro x hx φ
  refine ⟨?_, ?_, ?_⟩
  · simp [φ, evalZero, x]
  · simp [φ, evalDelay, x]
  · refine (ContinuousMap.norm_le _ (Real.exp_pos 1).le).2 fun θ ↦ ?_
    rw [historySliceOfIci_zero_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by linarith [θ.2.1])

/-- Non-vacuity witness for `retardedMethodOfSteps_uniqueSolution` and `retardedSemiflow` on
`x'(t) = -x(t)` with delay `τ = 1`: the solution is `t ↦ exp (-t)` on `[-1, ∞)` and the semiflow
satisfies `Φ(t) φ (0) = exp (-t)`. -/
theorem retardedSemiflow_witness :
    let F : ℝ → ℝ → ℝ := fun y _ ↦ -y
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let hx : ContinuousOn x (Set.Ici (-1 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    let φ : HistorySegment 1 ℝ := historySliceOfIci hx 0
    IsRetardedDelaySolution F 1 φ x ∧
      ∀ t : ℝ≥0, evalZero zero_le_one (retardedSemiflow F 1 t φ) = Real.exp (-(t : ℝ)) := by
  intro F x hx φ
  have hF : Continuous (Function.uncurry F) := continuous_fst.neg
  have hLip : ∀ z : ℝ, LipschitzWith 1 (F · z) := fun _ ↦
    (LipschitzWith.id (α := ℝ)).neg
  have hsol : IsRetardedDelaySolution F 1 φ x := by
    refine ⟨fun θ ↦ (historySliceOfIci_zero_apply hx θ).symm, hx, fun t _ ↦ ?_⟩
    have hd : HasDerivAt x (-x t) t := by
      simpa [x] using (hasDerivAt_neg t).exp
    exact hd.hasDerivWithinAt
  refine ⟨hsol, fun t ↦ ?_⟩
  rw [evalZero_apply, retardedSemiflow_apply zero_lt_one hF hLip t φ]
  have hspec := (retardedSolution_spec zero_lt_one hF hLip φ).1
  have heq := retardedSolution_eqOn zero_lt_one hF hLip hspec hsol
  have hmem : (t : ℝ) + 0 ∈ Set.Ici (-1 : ℝ) := by
    simp only [add_zero, Set.mem_Ici]
    linarith [t.coe_nonneg]
  simpa [x] using heq hmem

/-- Non-vacuity witness for `IsNonautonomousRetardedSolution` and
`retardedNonautonomous_uniqueOn_Icc` on the time-varying delayed equation
`x'(t) = (Real.cos t - 1) * x(t) - Real.exp (-1) * Real.cos t * x(t - 1)` with delay `τ = 1`
and horizon `T = 1`: `x(t) = exp (-t)` is the unique solution on `[-1, 1]` matching
`φ = (x)_0`. -/
theorem retardedNonautonomous_witness :
    let F : ℝ → ℝ → ℝ → ℝ :=
      fun t y z ↦ (Real.cos t - 1) * y - Real.exp (-1) * Real.cos t * z
    let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let hx : ContinuousOn x (Set.Ici (-1 : ℝ)) :=
      (Real.continuous_exp.comp continuous_neg).continuousOn
    let φ : HistorySegment 1 ℝ := historySliceOfIci hx 0
    (0 < (1 : ℝ) ∧ 0 ≤ (1 : ℝ)) ∧
      Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) ∧
      (∀ t z : ℝ, LipschitzWith 2 (F t · z)) ∧
      IsNonautonomousRetardedSolution F 1 1 φ x ∧
      ∀ y : ℝ → ℝ, IsNonautonomousRetardedSolution F 1 1 φ y →
        Set.EqOn y x (Set.Icc (-1) 1) := by
  intro F x hx φ
  have hF : Continuous (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ × ℝ ↦ (Real.cos p.1 - 1) * p.2.1) :=
      ((Real.continuous_cos.comp continuous_fst).sub continuous_const).mul
        (continuous_fst.comp continuous_snd)
    have h2 : Continuous (fun p : ℝ × ℝ × ℝ ↦
        Real.exp (-1) * Real.cos p.1 * p.2.2) :=
      (continuous_const.mul (Real.continuous_cos.comp continuous_fst)).mul
        (continuous_snd.comp continuous_snd)
    exact h1.sub h2
  have hLip : ∀ t z : ℝ, LipschitzWith 2 (F t · z) := by
    intro t z
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : F t y₁ z - F t y₂ z = (Real.cos t - 1) * (y₁ - y₂) := by
      dsimp [F]; ring
    have hcoeff : |Real.cos t - 1| ≤ 2 := by
      calc |Real.cos t - 1| ≤ |Real.cos t| + |(1 : ℝ)| := abs_sub _ _
        _ ≤ 1 + 1 := by simp [Real.abs_cos_le_one]
        _ = 2 := by norm_num
    rw [hsub, abs_mul]
    simpa using mul_le_mul_of_nonneg_right hcoeff (abs_nonneg (y₁ - y₂))
  have hsol : IsNonautonomousRetardedSolution F 1 1 φ x := by
    refine ⟨fun θ ↦ (historySliceOfIci_zero_apply hx θ).symm,
      hx.mono Set.Icc_subset_Ici_self, fun t _ ↦ ?_⟩
    have hd : HasDerivAt x (-Real.exp (-t)) t := by
      simpa [x] using (hasDerivAt_neg t).exp
    have hFval : F t (x t) (x (t - 1)) = -Real.exp (-t) := by
      have hexp : Real.exp (-1) * Real.exp (-(t - 1)) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      dsimp [F, x]
      calc (Real.cos t - 1) * Real.exp (-t) - Real.exp (-1) * Real.cos t * Real.exp (-(t - 1))
          = (Real.cos t - 1) * Real.exp (-t) -
              Real.cos t * (Real.exp (-1) * Real.exp (-(t - 1))) := by ring
        _ = (Real.cos t - 1) * Real.exp (-t) - Real.cos t * Real.exp (-t) := by rw [hexp]
        _ = -Real.exp (-t) := by ring
    rw [hFval]
    exact hd.hasDerivWithinAt
  refine ⟨⟨zero_lt_one, zero_le_one⟩, hF, hLip, hsol, fun y hy ↦ ?_⟩
  exact retardedNonautonomous_uniqueOn_Icc zero_lt_one zero_le_one hF hLip hy hsol

end Witnesses

end Analysis.DelayKrasovskiiLienard
