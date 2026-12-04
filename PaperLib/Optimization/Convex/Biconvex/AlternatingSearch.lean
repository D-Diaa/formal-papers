module

public import PaperLib.Optimization.Convex.Biconvex.Problems

import Mathlib.Analysis.Convex.Mul

/-!
# Alternate Convex Search and Proximal Convergence for Biconvex Programs

This module formalizes Alternate Convex Search (ACS) and proximal-regularized ACS algorithms for
biconvex optimization programs over product spaces `E × F`:

1. **Standard, proximal, initialization, and penalty ACS sequences**:
   `PaperLib.Optimization.BiconvexProgram.IsACSSeq` (on arbitrary ambient types `E` and `F`),
   `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq` (with quadratic regularization
   `lam * ‖· - ·‖ ^ 2` on seminormed spaces), the specialization bridge
   `PaperLib.Optimization.BiconvexProgram.isACSSeq_iff_isProxACSSeq_zero`, and joint-slack
   relaxation sequences `PaperLib.Optimization.BiconvexProgram.IsInitACSSeq` and
   `PaperLib.Optimization.BiconvexProgram.IsPenaltyACSSeq`.
2. **Monotonic descent, value convergence, and stopping ordering**: feasibility preservation across
   all full and half iterates, the two-step proximal descent chain, objective antitonicity,
   convergence to `⨅ k, P.obj (x k, y k)` under lower boundedness, step-difference ordering
   `|obj(x_{k+1}, y_{k+1}) - obj(x_{k+1}, y_k)| ≤ |obj(x_{k+1}, y_{k+1}) - obj(x_k, y_k)|`, and
   vanishing of full and half-step objective differences (hence finite-step `ε`-termination).
3. **Proximal asymptotic regularity and limit-point partial optimality**: vanishing step norms
   `‖x (k + 1) - x k‖ → 0` and `‖y (k + 1) - y k‖ → 0` when `0 < lam`, partial optimality of
   limits of standard ACS sequences on uncoupled closed domains, and partial optimality of
   subsequential limits and cluster points of `lam`-proximal ACS sequences (`0 < lam`) on
   uncoupled biconvex programs.
4. **Sharpness counterexamples**: `PaperLib.Optimization.coupledDiscontinuityProgram` (showing that
   coupled equality slices allow a unique convergent standard ACS sequence on compact convex
   domains to converge to a non-partially-optimal point) and
   `PaperLib.Optimization.penaltyTrapProgram` (showing that penalty ACS can remain trapped at an
   infeasible positive-slack point for every `0 < ν` even when the original program is feasible).

## Main declarations

- `PaperLib.Optimization.BiconvexProgram.IsACSSeq`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq`,
  `PaperLib.Optimization.BiconvexProgram.isACSSeq_iff_isProxACSSeq_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsInitACSSeq`,
  `PaperLib.Optimization.BiconvexProgram.IsPenaltyACSSeq`.
- `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.obj_half_add_prox_le`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.obj_succ_add_prox_le`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.antitone_obj`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.tendsto_obj_iInf`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.abs_obj_succ_sub_half_le`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.tendsto_obj_succ_sub_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.tendsto_obj_half_sub_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.exists_abs_obj_succ_sub_lt`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.exists_abs_obj_half_sub_lt`.
- `PaperLib.Optimization.BiconvexProgram.IsACSSeq.antitone_obj`,
  `PaperLib.Optimization.BiconvexProgram.IsACSSeq.tendsto_obj_iInf`,
  `PaperLib.Optimization.BiconvexProgram.IsACSSeq.abs_obj_succ_sub_half_le`,
  `PaperLib.Optimization.BiconvexProgram.IsACSSeq.tendsto_obj_succ_sub_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsACSSeq.tendsto_obj_half_sub_zero`.
- `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.tendsto_norm_sub_left_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsProxACSSeq.tendsto_norm_sub_right_zero`,
  `PaperLib.Optimization.BiconvexProgram.IsACSSeq.isPartiallyOptimal_of_tendsto_uncoupled`,
  `BiconvexProgram.IsProxACSSeq.isPartiallyOptimal_of_tendsto_subseq_uncoupled`,
  `BiconvexProgram.IsProxACSSeq.isPartiallyOptimal_of_mapClusterPt_uncoupled`.
- `PaperLib.Optimization.coupledDiscontinuityProgram`,
  `PaperLib.Optimization.coupledDiscontinuityProgram_sharpness`,
  `PaperLib.Optimization.penaltyTrapProgram`,
  `PaperLib.Optimization.penaltyTrapProgram_sharpness`.

## References

- J. Gorski, F. Pfeuffer, and K. Klamroth, *Biconvex sets and optimization with biconvex
  functions: a survey and extensions*, Mathematical Methods of Operations Research (2007),
  doi:10.1007/s00186-007-0161-1.
- R. E. Wendell and A. P. Hurter, *Minimization of a non-separable objective function subject to
  disjoint constraints*, Operations Research (1976), doi:10.1287/opre.24.4.643.
-/

public section

open Filter _root_.Set
open scoped Topology BigOperators

namespace PaperLib.Optimization

/-! ### 1. Standard, Proximal, Initialization, and Penalty ACS Sequences -/

namespace BiconvexProgram

section StandardDef
variable {E F ιIneq ιEq : Type*}

/-- A sequence `(x, y) : (ℕ → E) × (ℕ → F)` is a *standard ACS sequence* for `P` if `(x 0, y 0)`
is feasible and at every iteration `k`, `x (k + 1)` minimizes `u ↦ P.obj (u, y k)` over
`P.feasibleSliceLeft (y k)` and `y (k + 1)` minimizes `v ↦ P.obj (x (k + 1), v)` over
`P.feasibleSliceRight (x (k + 1))`. -/
@[expose] def IsACSSeq (P : BiconvexProgram E F ιIneq ιEq) (x : ℕ → E) (y : ℕ → F) : Prop :=
  P.IsFeasible (x 0, y 0) ∧
    (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
      IsMinOn (fun u ↦ P.obj (u, y k)) (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
    (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
      IsMinOn (fun v ↦ P.obj (x (k + 1), v)) (P.feasibleSliceRight (x (k + 1))) (y (k + 1)))

lemma isACSSeq_def (P : BiconvexProgram E F ιIneq ιEq) (x : ℕ → E) (y : ℕ → F) :
    P.IsACSSeq x y = (P.IsFeasible (x 0, y 0) ∧
      (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
        IsMinOn (fun u ↦ P.obj (u, y k)) (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
      (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
        IsMinOn (fun v ↦ P.obj (x (k + 1), v))
          (P.feasibleSliceRight (x (k + 1))) (y (k + 1)))) := rfl

@[grind =] lemma isACSSeq_iff (P : BiconvexProgram E F ιIneq ιEq)
    (x : ℕ → E) (y : ℕ → F) :
    P.IsACSSeq x y ↔ P.IsFeasible (x 0, y 0) ∧
      (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
        IsMinOn (fun u ↦ P.obj (u, y k)) (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
      (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
        IsMinOn (fun v ↦ P.obj (x (k + 1), v))
          (P.feasibleSliceRight (x (k + 1))) (y (k + 1))) := .rfl

end StandardDef

section ProximalDef
variable {E F ιIneq ιEq : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- A sequence `(x, y)` is a *`lam`-proximal ACS sequence* for `P` if `(x 0, y 0)` is feasible
and at each step `k`, `x (k + 1)` minimizes `u ↦ P.obj (u, y k) + lam * ‖u - x k‖ ^ 2` over
`P.feasibleSliceLeft (y k)` and `y (k + 1)` minimizes
`v ↦ P.obj (x (k + 1), v) + lam * ‖v - y k‖ ^ 2` over `P.feasibleSliceRight (x (k + 1))`. -/
@[expose] def IsProxACSSeq (P : BiconvexProgram E F ιIneq ιEq) (lam : ℝ) (x : ℕ → E)
    (y : ℕ → F) : Prop :=
  P.IsFeasible (x 0, y 0) ∧
    (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
      IsMinOn (fun u ↦ P.obj (u, y k) + lam * ‖u - x k‖ ^ 2)
        (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
    (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
      IsMinOn (fun v ↦ P.obj (x (k + 1), v) + lam * ‖v - y k‖ ^ 2)
        (P.feasibleSliceRight (x (k + 1))) (y (k + 1)))

lemma isProxACSSeq_def (P : BiconvexProgram E F ιIneq ιEq) (lam : ℝ) (x : ℕ → E) (y : ℕ → F) :
    P.IsProxACSSeq lam x y = (P.IsFeasible (x 0, y 0) ∧
      (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
        IsMinOn (fun u ↦ P.obj (u, y k) + lam * ‖u - x k‖ ^ 2)
          (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
      (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
        IsMinOn (fun v ↦ P.obj (x (k + 1), v) + lam * ‖v - y k‖ ^ 2)
          (P.feasibleSliceRight (x (k + 1))) (y (k + 1)))) := rfl

@[grind =] lemma isProxACSSeq_iff (P : BiconvexProgram E F ιIneq ιEq)
    (lam : ℝ) (x : ℕ → E) (y : ℕ → F) :
    P.IsProxACSSeq lam x y ↔ P.IsFeasible (x 0, y 0) ∧
      (∀ k : ℕ, x (k + 1) ∈ P.feasibleSliceLeft (y k) ∧
        IsMinOn (fun u ↦ P.obj (u, y k) + lam * ‖u - x k‖ ^ 2)
          (P.feasibleSliceLeft (y k)) (x (k + 1))) ∧
      (∀ k : ℕ, y (k + 1) ∈ P.feasibleSliceRight (x (k + 1)) ∧
        IsMinOn (fun v ↦ P.obj (x (k + 1), v) + lam * ‖v - y k‖ ^ 2)
          (P.feasibleSliceRight (x (k + 1))) (y (k + 1))) := .rfl

/-- Standard ACS sequences coincide with `0`-proximal ACS sequences on seminormed spaces. -/
theorem isACSSeq_iff_isProxACSSeq_zero (P : BiconvexProgram E F ιIneq ιEq)
    (x : ℕ → E) (y : ℕ → F) :
    P.IsACSSeq x y ↔ P.IsProxACSSeq 0 x y := by
  simp only [isACSSeq_iff, isProxACSSeq_iff, zero_mul, add_zero]

end ProximalDef

section RelaxationSeqDefs
variable {E F ιIneq ιEq : Type*} [Fintype ιIneq] [Fintype ιEq]

/-- An *initialization ACS sequence* applies standard ACS with joint slack updates `(x, sL, tL)`
and `(y, sR, tR)` to the feasibility slack-penalty relaxation of `P`. -/
@[expose] def IsInitACSSeq (P : BiconvexProgram E F ιIneq ιEq) (x : ℕ → E) (y : ℕ → F)
    (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) : Prop :=
  x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
    (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
      ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
        slackPenalty (sL k) (tL k) ≤ slackPenalty s t) ∧
    (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
      ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
        slackPenalty (sR k) (tR k) ≤ slackPenalty s t)

lemma isInitACSSeq_def (P : BiconvexProgram E F ιIneq ιEq) (x : ℕ → E) (y : ℕ → F)
    (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) :
    P.IsInitACSSeq x y sL sR tL tR = (x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
        ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
          slackPenalty (sL k) (tL k) ≤ slackPenalty s t) ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
        ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
          slackPenalty (sR k) (tR k) ≤ slackPenalty s t)) := rfl

@[grind =] lemma isInitACSSeq_iff (P : BiconvexProgram E F ιIneq ιEq)
    (x : ℕ → E) (y : ℕ → F) (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) :
    P.IsInitACSSeq x y sL sR tL tR ↔ x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
        ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
          slackPenalty (sL k) (tL k) ≤ slackPenalty s t) ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
        ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
          slackPenalty (sR k) (tR k) ≤ slackPenalty s t) := .rfl

/-- If the left initialization subproblem at step `k` achieves zero slack penalty, then the
half-step iterate `(x (k + 1), y k)` is feasible for `P`. -/
theorem IsInitACSSeq.isFeasible_of_slack_zero_left {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsInitACSSeq x y sL sR tL tR) {k : ℕ}
    (hzero : slackPenalty (sL k) (tL k) = 0) :
    P.IsFeasible (x (k + 1), y k) :=
  (P.isFeasible_of_isRelaxFeasible_slack_zero (h.2.2.1 k).1 hzero).2.2

/-- If the right initialization subproblem at step `k` achieves zero slack penalty, then the
full-step iterate `(x (k + 1), y (k + 1))` is feasible for `P`. -/
theorem IsInitACSSeq.isFeasible_of_slack_zero_right {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsInitACSSeq x y sL sR tL tR) {k : ℕ}
    (hzero : slackPenalty (sR k) (tR k) = 0) :
    P.IsFeasible (x (k + 1), y (k + 1)) :=
  (P.isFeasible_of_isRelaxFeasible_slack_zero (h.2.2.2 k).1 hzero).2.2

/-- A *penalty ACS sequence* with parameter `ν` applies standard ACS with joint slack updates
`(x, sL, tL)` and `(y, sR, tR)` to the penalty relaxation `P.penaltyObjective ν`. -/
@[expose] def IsPenaltyACSSeq (P : BiconvexProgram E F ιIneq ιEq) (ν : ℝ) (x : ℕ → E)
    (y : ℕ → F) (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) : Prop :=
  x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
    (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
      ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
        P.penaltyObjective ν (x (k + 1), y k) (sL k) (tL k) ≤
          P.penaltyObjective ν (u, y k) s t) ∧
    (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
      ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
        P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k) ≤
          P.penaltyObjective ν (x (k + 1), v) s t)

lemma isPenaltyACSSeq_def (P : BiconvexProgram E F ιIneq ιEq) (ν : ℝ) (x : ℕ → E) (y : ℕ → F)
    (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) :
    P.IsPenaltyACSSeq ν x y sL sR tL tR = (x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
        ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
          P.penaltyObjective ν (x (k + 1), y k) (sL k) (tL k) ≤
            P.penaltyObjective ν (u, y k) s t) ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
        ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
          P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k) ≤
            P.penaltyObjective ν (x (k + 1), v) s t)) := rfl

@[grind =] lemma isPenaltyACSSeq_iff (P : BiconvexProgram E F ιIneq ιEq)
    (ν : ℝ) (x : ℕ → E) (y : ℕ → F) (sL sR : ℕ → ιIneq → ℝ) (tL tR : ℕ → ιEq → ℝ) :
    P.IsPenaltyACSSeq ν x y sL sR tL tR ↔ x 0 ∈ P.domainX ∧ y 0 ∈ P.domainY ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y k) (sL k) (tL k) ∧
        ∀ u s t, P.IsRelaxFeasible (u, y k) s t →
          P.penaltyObjective ν (x (k + 1), y k) (sL k) (tL k) ≤
            P.penaltyObjective ν (u, y k) s t) ∧
      (∀ k : ℕ, P.IsRelaxFeasible (x (k + 1), y (k + 1)) (sR k) (tR k) ∧
        ∀ v s t, P.IsRelaxFeasible (x (k + 1), v) s t →
          P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k) ≤
            P.penaltyObjective ν (x (k + 1), v) s t) := .rfl

/-- Half-step penalty descent: the left penalty update at step `k` improves upon any relax-feasible
slack pair `(s, t)` at `(x k, y k)`. -/
theorem IsPenaltyACSSeq.penaltyObjective_half_le {P : BiconvexProgram E F ιIneq ιEq}
    {ν : ℝ} {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsPenaltyACSSeq ν x y sL sR tL tR) {k : ℕ} {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hk : P.IsRelaxFeasible (x k, y k) s t) :
    P.penaltyObjective ν (x (k + 1), y k) (sL k) (tL k) ≤
      P.penaltyObjective ν (x k, y k) s t :=
  (h.2.2.1 k).2 (x k) s t hk

/-- Right-half penalty descent: at every iteration `k`, the right penalty update improves upon the
left half-step value. -/
theorem IsPenaltyACSSeq.penaltyObjective_succ_le_half {P : BiconvexProgram E F ιIneq ιEq}
    {ν : ℝ} {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsPenaltyACSSeq ν x y sL sR tL tR) (k : ℕ) :
    P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k) ≤
      P.penaltyObjective ν (x (k + 1), y k) (sL k) (tL k) :=
  (h.2.2.2 k).2 (y k) (sL k) (tL k) (h.2.2.1 k).1

/-- Full-step penalty descent: the full iteration `k` improves upon any relax-feasible slack pair
`(s, t)` at `(x k, y k)`. -/
theorem IsPenaltyACSSeq.penaltyObjective_succ_le {P : BiconvexProgram E F ιIneq ιEq}
    {ν : ℝ} {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsPenaltyACSSeq ν x y sL sR tL tR) {k : ℕ} {s : ιIneq → ℝ} {t : ιEq → ℝ}
    (hk : P.IsRelaxFeasible (x k, y k) s t) :
    P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k) ≤
      P.penaltyObjective ν (x k, y k) s t :=
  (h.penaltyObjective_succ_le_half k).trans (h.penaltyObjective_half_le hk)

/-- For any penalty ACS sequence, the post-iteration penalty values
`k ↦ P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k)` are nonincreasing. -/
theorem IsPenaltyACSSeq.antitone_penaltyObjective {P : BiconvexProgram E F ιIneq ιEq}
    {ν : ℝ} {x : ℕ → E} {y : ℕ → F} {sL sR : ℕ → ιIneq → ℝ} {tL tR : ℕ → ιEq → ℝ}
    (h : P.IsPenaltyACSSeq ν x y sL sR tL tR) :
    Antitone (fun k ↦ P.penaltyObjective ν (x (k + 1), y (k + 1)) (sR k) (tR k)) :=
  antitone_nat_of_succ_le fun k ↦ h.penaltyObjective_succ_le (h.2.2.2 k).1

end RelaxationSeqDefs

/-! ### 2. Monotonic Descent, Value Convergence, and Stopping Ordering -/

section RealStepHelpers

private lemma abs_succ_sub_mid_le {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    |a - b| ≤ |a - c| := by
  rw [abs_of_nonpos (sub_nonpos.mpr hab), abs_of_nonpos (sub_nonpos.mpr (hab.trans hbc))]
  linarith

private lemma tendsto_succ_sub_zero_of_antitone {f : ℕ → ℝ} (hanti : Antitone f)
    (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ f (k + 1) - f k) atTop (𝓝 0) := by
  have ht : Tendsto f atTop (𝓝 (⨅ k, f k)) := tendsto_atTop_ciInf hanti hbdd
  have ht1 : Tendsto (fun k ↦ f (k + 1)) atTop (𝓝 (⨅ k, f k)) :=
    (tendsto_add_atTop_iff_nat 1).mpr ht
  simpa using ht1.sub ht

private lemma tendsto_mid_sub_zero_of_antitone {f g : ℕ → ℝ}
    (hfg : ∀ k, f (k + 1) ≤ g k) (hgf : ∀ k, g k ≤ f k) (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ g k - f k) atTop (𝓝 0) := by
  have hanti : Antitone f := antitone_nat_of_succ_le fun k ↦ (hfg k).trans (hgf k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_succ_sub_zero_of_antitone hanti hbdd) tendsto_const_nhds
    (fun k ↦ sub_le_sub_right (hfg k) (f k)) (fun k ↦ sub_nonpos.mpr (hgf k))

private lemma tendsto_succ_sub_mid_zero_of_antitone {f g : ℕ → ℝ}
    (hfg : ∀ k, f (k + 1) ≤ g k) (hgf : ∀ k, g k ≤ f k) (hbdd : BddBelow (Set.range f)) :
    Tendsto (fun k ↦ f (k + 1) - g k) atTop (𝓝 0) := by
  have hanti : Antitone f := antitone_nat_of_succ_le fun k ↦ (hfg k).trans (hgf k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_succ_sub_zero_of_antitone hanti hbdd) tendsto_const_nhds
    (fun k ↦ sub_le_sub_left (hgf k) (f (k + 1))) (fun k ↦ sub_nonpos.mpr (hfg k))

private lemma exists_abs_lt_of_tendsto_zero {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    {eps : ℝ} (heps : 0 < eps) : ∃ k : ℕ, |d k| < eps := by
  have habs : Tendsto (fun k ↦ |d k|) atTop (𝓝 0) := by
    rw [← abs_zero]
    exact (continuous_abs.tendsto 0).comp hd
  exact (habs.eventually (gt_mem_nhds heps)).exists

end RealStepHelpers

section StandardDescent
variable {E F ιIneq ιEq : Type*}

/-- Every half-step iterate `(x (k + 1), y k)` of a standard ACS sequence is feasible for `P`. -/
theorem IsACSSeq.isFeasible_half {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) (k : ℕ) :
    P.IsFeasible (x (k + 1), y k) :=
  (P.mem_feasibleSliceLeft_iff).mp (h.2.1 k).1

/-- Every full-step iterate `(x k, y k)` of a standard ACS sequence is feasible for `P`. -/
theorem IsACSSeq.isFeasible {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) :
    ∀ k : ℕ, P.IsFeasible (x k, y k)
  | 0 => h.1
  | k + 1 => (P.mem_feasibleSliceRight_iff).mp (h.2.2 k).1

/-- Left half-step objective descent for a standard ACS sequence. -/
theorem IsACSSeq.obj_half_le {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) (k : ℕ) :
    P.obj (x (k + 1), y k) ≤ P.obj (x k, y k) :=
  (h.2.1 k).2 ((P.mem_feasibleSliceLeft_iff).mpr (h.isFeasible k))

/-- Right half-step objective descent for a standard ACS sequence. -/
theorem IsACSSeq.obj_succ_le_half {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) ≤ P.obj (x (k + 1), y k) :=
  (h.2.2 k).2 ((P.mem_feasibleSliceRight_iff).mpr (h.isFeasible_half k))

/-- Full-step objective descent for a standard ACS sequence. -/
theorem IsACSSeq.obj_succ_le {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) ≤ P.obj (x k, y k) :=
  (h.obj_succ_le_half k).trans (h.obj_half_le k)

/-- The sequence of objective values `k ↦ P.obj (x k, y k)` along a standard ACS sequence is
nonincreasing. -/
theorem IsACSSeq.antitone_obj {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) :
    Antitone (fun k ↦ P.obj (x k, y k)) :=
  antitone_nat_of_succ_le h.obj_succ_le

/-- If the objective values along a standard ACS sequence are bounded below, they converge to
their infimum `⨅ k, P.obj (x k, y k)`. -/
theorem IsACSSeq.tendsto_obj_iInf {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x k, y k)) atTop (𝓝 (⨅ k, P.obj (x k, y k))) :=
  tendsto_atTop_ciInf h.antitone_obj hbdd

/-- For any standard ACS sequence, the right half-step objective change is bounded by the full-step
objective change. -/
theorem IsACSSeq.abs_obj_succ_sub_half_le {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y) (k : ℕ) :
    |P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)| ≤
      |P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)| :=
  abs_succ_sub_mid_le (h.obj_succ_le_half k) (h.obj_half_le k)

/-- Along a standard ACS sequence with bounded-below objective values, full-step objective
differences converge to `0`. -/
theorem IsACSSeq.tendsto_obj_succ_sub_zero {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)) atTop (𝓝 0) :=
  tendsto_succ_sub_zero_of_antitone h.antitone_obj hbdd

/-- Along a standard ACS sequence with bounded-below objective values, left half-step objective
differences `P.obj (x (k + 1), y k) - P.obj (x k, y k)` converge to `0`. -/
theorem IsACSSeq.tendsto_obj_half_sub_zero {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y k) - P.obj (x k, y k)) atTop (𝓝 0) :=
  tendsto_mid_sub_zero_of_antitone h.obj_succ_le_half h.obj_half_le hbdd

/-- Along a standard ACS sequence with bounded-below objective values, right half-step objective
differences `P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)` converge to `0`. -/
theorem IsACSSeq.tendsto_obj_succ_sub_half_zero {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)) atTop (𝓝 0) :=
  tendsto_succ_sub_mid_zero_of_antitone h.obj_succ_le_half h.obj_half_le hbdd

/-- Along a standard ACS sequence with bounded-below objective values, every positive full-step
stopping tolerance `0 < eps` is met in finitely many steps. -/
theorem IsACSSeq.exists_abs_obj_succ_sub_lt {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) {eps : ℝ} (heps : 0 < eps) :
    ∃ k : ℕ, |P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)| < eps :=
  exists_abs_lt_of_tendsto_zero (h.tendsto_obj_succ_sub_zero hbdd) heps

/-- Along a standard ACS sequence with bounded-below objective values, every positive half-step
stopping tolerance `0 < eps` is met in finitely many steps. -/
theorem IsACSSeq.exists_abs_obj_half_sub_lt {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} (h : P.IsACSSeq x y)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) {eps : ℝ} (heps : 0 < eps) :
    ∃ k : ℕ, |P.obj (x (k + 1), y k) - P.obj (x k, y k)| < eps :=
  exists_abs_lt_of_tendsto_zero (h.tendsto_obj_half_sub_zero hbdd) heps

end StandardDescent

section ProximalDescent
variable {E F ιIneq ιEq : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- Every half-step iterate `(x (k + 1), y k)` of a proximal ACS sequence is feasible for `P`. -/
theorem IsProxACSSeq.isFeasible_half {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (k : ℕ) :
    P.IsFeasible (x (k + 1), y k) :=
  (P.mem_feasibleSliceLeft_iff).mp (h.2.1 k).1

/-- Every full-step iterate `(x k, y k)` of a proximal ACS sequence is feasible for `P`. -/
theorem IsProxACSSeq.isFeasible {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) :
    ∀ k : ℕ, P.IsFeasible (x k, y k)
  | 0 => h.1
  | k + 1 => (P.mem_feasibleSliceRight_iff).mp (h.2.2 k).1

/-- Left-block proximal descent inequality:
`P.obj (x (k + 1), y k) + lam * ‖x (k + 1) - x k‖ ^ 2 ≤ P.obj (x k, y k)`. -/
theorem IsProxACSSeq.obj_half_add_prox_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (k : ℕ) :
    P.obj (x (k + 1), y k) + lam * ‖x (k + 1) - x k‖ ^ 2 ≤ P.obj (x k, y k) := by
  have hle := (h.2.1 k).2 ((P.mem_feasibleSliceLeft_iff).mpr (h.isFeasible k))
  simpa using hle

/-- Right-block proximal descent inequality:
`P.obj (x (k + 1), y (k + 1)) + lam * ‖y (k + 1) - y k‖ ^ 2 ≤ P.obj (x (k + 1), y k)`. -/
theorem IsProxACSSeq.obj_succ_add_prox_right_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) + lam * ‖y (k + 1) - y k‖ ^ 2 ≤ P.obj (x (k + 1), y k) := by
  have hle := (h.2.2 k).2 ((P.mem_feasibleSliceRight_iff).mpr (h.isFeasible_half k))
  simpa using hle

/-- First inequality of the two-step proximal descent chain: adding both squared step norms to
`P.obj (x (k + 1), y (k + 1))` is bounded above by the half-step proximal value. -/
theorem IsProxACSSeq.obj_succ_add_prox_le_half {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) + lam * (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) ≤
      P.obj (x (k + 1), y k) + lam * ‖x (k + 1) - x k‖ ^ 2 := by
  have hle := h.obj_succ_add_prox_right_le k
  linarith

/-- Full two-step proximal descent inequality:
`P.obj (x (k + 1), y (k + 1)) + lam * (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) ≤
P.obj (x k, y k)`. -/
theorem IsProxACSSeq.obj_succ_add_prox_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) + lam * (‖x (k + 1) - x k‖ ^ 2 + ‖y (k + 1) - y k‖ ^ 2) ≤
      P.obj (x k, y k) :=
  (h.obj_succ_add_prox_le_half k).trans (h.obj_half_add_prox_le k)

/-- Left half-step objective descent for a `lam`-proximal ACS sequence with `0 ≤ lam`. -/
theorem IsProxACSSeq.obj_half_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam) (k : ℕ) :
    P.obj (x (k + 1), y k) ≤ P.obj (x k, y k) := by
  have hnn : 0 ≤ lam * ‖x (k + 1) - x k‖ ^ 2 := by positivity
  linarith [h.obj_half_add_prox_le k]

/-- Right half-step objective descent for a `lam`-proximal ACS sequence with `0 ≤ lam`. -/
theorem IsProxACSSeq.obj_succ_le_half {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) ≤ P.obj (x (k + 1), y k) := by
  have hnn : 0 ≤ lam * ‖y (k + 1) - y k‖ ^ 2 := by positivity
  linarith [h.obj_succ_add_prox_right_le k]

/-- Full-step objective descent for a `lam`-proximal ACS sequence with `0 ≤ lam`. -/
theorem IsProxACSSeq.obj_succ_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam) (k : ℕ) :
    P.obj (x (k + 1), y (k + 1)) ≤ P.obj (x k, y k) :=
  (h.obj_succ_le_half hlam k).trans (h.obj_half_le hlam k)

/-- For `0 ≤ lam`, the sequence of objective values `k ↦ P.obj (x k, y k)` along a `lam`-proximal
ACS sequence is nonincreasing. -/
theorem IsProxACSSeq.antitone_obj {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam) :
    Antitone (fun k ↦ P.obj (x k, y k)) :=
  antitone_nat_of_succ_le (h.obj_succ_le hlam)

/-- For `0 ≤ lam`, if the objective values along a `lam`-proximal ACS sequence are bounded below,
they converge to their infimum `⨅ k, P.obj (x k, y k)`. -/
theorem IsProxACSSeq.tendsto_obj_iInf {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x k, y k)) atTop (𝓝 (⨅ k, P.obj (x k, y k))) :=
  tendsto_atTop_ciInf (h.antitone_obj hlam) hbdd

/-- For `0 ≤ lam`, the right half-step objective change is bounded by the full-step objective
change along any `lam`-proximal ACS sequence. -/
theorem IsProxACSSeq.abs_obj_succ_sub_half_le {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam) (k : ℕ) :
    |P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)| ≤
      |P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)| :=
  abs_succ_sub_mid_le (h.obj_succ_le_half hlam k) (h.obj_half_le hlam k)

/-- For `0 ≤ lam` and bounded-below objectives, full-step objective differences along a
`lam`-proximal ACS sequence converge to `0`. -/
theorem IsProxACSSeq.tendsto_obj_succ_sub_zero {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)) atTop (𝓝 0) :=
  tendsto_succ_sub_zero_of_antitone (h.antitone_obj hlam) hbdd

/-- For `0 ≤ lam` and bounded-below objectives, left half-step objective differences
`P.obj (x (k + 1), y k) - P.obj (x k, y k)` converge to `0`. -/
theorem IsProxACSSeq.tendsto_obj_half_sub_zero {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y k) - P.obj (x k, y k)) atTop (𝓝 0) :=
  tendsto_mid_sub_zero_of_antitone (h.obj_succ_le_half hlam) (h.obj_half_le hlam) hbdd

/-- For `0 ≤ lam` and bounded-below objectives, right half-step objective differences
`P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)` converge to `0`. -/
theorem IsProxACSSeq.tendsto_obj_succ_sub_half_zero {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ P.obj (x (k + 1), y (k + 1)) - P.obj (x (k + 1), y k)) atTop (𝓝 0) :=
  tendsto_succ_sub_mid_zero_of_antitone (h.obj_succ_le_half hlam) (h.obj_half_le hlam) hbdd

/-- For `0 ≤ lam` and bounded-below objectives, every positive full-step stopping tolerance
`0 < eps` terminates in finitely many iterations. -/
theorem IsProxACSSeq.exists_abs_obj_succ_sub_lt {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) {eps : ℝ} (heps : 0 < eps) :
    ∃ k : ℕ, |P.obj (x (k + 1), y (k + 1)) - P.obj (x k, y k)| < eps :=
  exists_abs_lt_of_tendsto_zero (h.tendsto_obj_succ_sub_zero hlam hbdd) heps

/-- For `0 ≤ lam` and bounded-below objectives, every positive half-step stopping tolerance
`0 < eps` terminates in finitely many iterations. -/
theorem IsProxACSSeq.exists_abs_obj_half_sub_lt {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 ≤ lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) {eps : ℝ} (heps : 0 < eps) :
    ∃ k : ℕ, |P.obj (x (k + 1), y k) - P.obj (x k, y k)| < eps :=
  exists_abs_lt_of_tendsto_zero (h.tendsto_obj_half_sub_zero hlam hbdd) heps

end ProximalDescent

/-! ### 3. Proximal Asymptotic Regularity and Limit-Point Partial Optimality -/

section AsymptoticRegularity
variable {E F ιIneq ιEq : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

private lemma tendsto_norm_zero_of_sq_le_diff {V : Type*} [SeminormedAddCommGroup V]
    {u : ℕ → V} {d : ℕ → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hd : Tendsto d atTop (𝓝 0)) (hle : ∀ k, lam * ‖u k‖ ^ 2 ≤ d k) :
    Tendsto (fun k ↦ ‖u k‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun k ↦ ‖u k‖ ^ 2) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k ↦ lam⁻¹ * d k) atTop (𝓝 0) := by
      simpa using hd.const_mul lam⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (fun k ↦ sq_nonneg _) fun k ↦ ?_
    exact (le_inv_mul_iff₀ hlam).mpr (hle k)
  have hsqrt : Tendsto (fun k ↦ Real.sqrt (‖u k‖ ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

/-- Proximal asymptotic regularity for the left block: when `0 < lam` and objective values are
bounded below, `‖x (k + 1) - x k‖ → 0` as `k → ∞`. -/
theorem IsProxACSSeq.tendsto_norm_sub_left_zero {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 < lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun k ↦ P.obj (x k, y k) - P.obj (x (k + 1), y (k + 1))) atTop (𝓝 0) := by
    simpa using (h.tendsto_obj_succ_sub_zero hlam.le hbdd).neg
  refine tendsto_norm_zero_of_sq_le_diff hlam hdiff fun k ↦ ?_
  have hnn : 0 ≤ lam * ‖y (k + 1) - y k‖ ^ 2 := by positivity
  linarith [h.obj_succ_add_prox_le k]

/-- Proximal asymptotic regularity for the right block: when `0 < lam` and objective values are
bounded below, `‖y (k + 1) - y k‖ → 0` as `k → ∞`. -/
theorem IsProxACSSeq.tendsto_norm_sub_right_zero {P : BiconvexProgram E F ιIneq ιEq}
    {lam : ℝ} {x : ℕ → E} {y : ℕ → F} (h : P.IsProxACSSeq lam x y) (hlam : 0 < lam)
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k))) :
    Tendsto (fun k ↦ ‖y (k + 1) - y k‖) atTop (𝓝 0) := by
  have hdiff : Tendsto (fun k ↦ P.obj (x k, y k) - P.obj (x (k + 1), y (k + 1))) atTop (𝓝 0) := by
    simpa using (h.tendsto_obj_succ_sub_zero hlam.le hbdd).neg
  refine tendsto_norm_zero_of_sq_le_diff hlam hdiff fun k ↦ ?_
  have hnn : 0 ≤ lam * ‖x (k + 1) - x k‖ ^ 2 := by positivity
  linarith [h.obj_succ_add_prox_le k]

end AsymptoticRegularity

section UncoupledSliceHelpers
variable {E F ιIneq ιEq : Type*} [IsEmpty ιIneq] [IsEmpty ιEq]

private lemma feasibleSliceLeft_eq_domainX_uncoupled {P : BiconvexProgram E F ιIneq ιEq}
    {y : F} (hy : y ∈ P.domainY) :
    P.feasibleSliceLeft y = P.domainX := by
  ext u
  simp [mem_feasibleSliceLeft_iff, isFeasible_iff, hy]

private lemma feasibleSliceRight_eq_domainY_uncoupled {P : BiconvexProgram E F ιIneq ιEq}
    {x : E} (hx : x ∈ P.domainX) :
    P.feasibleSliceRight x = P.domainY := by
  ext v
  simp [mem_feasibleSliceRight_iff, isFeasible_iff, hx]

end UncoupledSliceHelpers

section StandardUncoupledConvergence
variable {E F ιIneq ιEq : Type*} [TopologicalSpace E] [TopologicalSpace F]
  [IsEmpty ιIneq] [IsEmpty ιEq]

/-- For an uncoupled program (`IsEmpty ιIneq` and `IsEmpty ιEq`) with closed block domains
`domainX` and `domainY` and continuous objective on `domainX ×ˢ domainY`, the limit `p` of any
convergent standard ACS sequence is partially optimal. -/
theorem IsACSSeq.isPartiallyOptimal_of_tendsto_uncoupled {P : BiconvexProgram E F ιIneq ιEq}
    {x : ℕ → E} {y : ℕ → F} {p : E × F} (h : P.IsACSSeq x y)
    (hX : IsClosed P.domainX) (hY : IsClosed P.domainY)
    (hcont : ContinuousOn P.obj (P.domainX ×ˢ P.domainY))
    (htend : Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 p)) :
    P.IsPartiallyOptimal p := by
  have hx : Tendsto x atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp htend
  have hy : Tendsto y atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp htend
  have hx1 : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 p.1) := (tendsto_add_atTop_iff_nat 1).mpr hx
  have hy1 : Tendsto (fun k ↦ y (k + 1)) atTop (𝓝 p.2) := (tendsto_add_atTop_iff_nat 1).mpr hy
  have hx_mem : ∀ k, x k ∈ P.domainX := fun k ↦ (h.isFeasible k).mem_domainX
  have hy_mem : ∀ k, y k ∈ P.domainY := fun k ↦ (h.isFeasible k).mem_domainY
  have hpX : p.1 ∈ P.domainX := hX.mem_of_tendsto hx (Eventually.of_forall hx_mem)
  have hpY : p.2 ∈ P.domainY := hY.mem_of_tendsto hy (Eventually.of_forall hy_mem)
  have hp_feas : P.IsFeasible p :=
    (P.isFeasible_iff p).mpr ⟨hpX, hpY, isEmptyElim, isEmptyElim⟩
  refine (P.isPartiallyOptimal_iff p).mpr ⟨hp_feas, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · have huX : u ∈ P.domainX := by
      rwa [feasibleSliceLeft_eq_domainX_uncoupled hpY] at hu
    have hle : ∀ k, P.obj (x (k + 1), y k) ≤ P.obj (u, y k) := fun k ↦ by
      refine (h.2.1 k).2 ?_
      rw [feasibleSliceLeft_eq_domainX_uncoupled (hy_mem k)]
      exact huX
    have hlhs : Tendsto (fun k ↦ P.obj (x (k + 1), y k)) atTop (𝓝 (P.obj (p.1, p.2))) :=
      (hcont (p.1, p.2) ⟨hpX, hpY⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx1.prodMk_nhds hy,
          Eventually.of_forall fun k ↦ ⟨hx_mem (k + 1), hy_mem k⟩⟩)
    have hrhs : Tendsto (fun k ↦ P.obj (u, y k)) atTop (𝓝 (P.obj (u, p.2))) :=
      (hcont (u, p.2) ⟨huX, hpY⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hy,
          Eventually.of_forall fun k ↦ ⟨huX, hy_mem k⟩⟩)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)
  · have hvY : v ∈ P.domainY := by
      rwa [feasibleSliceRight_eq_domainY_uncoupled hpX] at hv
    have hle : ∀ k, P.obj (x (k + 1), y (k + 1)) ≤ P.obj (x (k + 1), v) := fun k ↦ by
      refine (h.2.2 k).2 ?_
      rw [feasibleSliceRight_eq_domainY_uncoupled (hx_mem (k + 1))]
      exact hvY
    have hlhs : Tendsto (fun k ↦ P.obj (x (k + 1), y (k + 1))) atTop (𝓝 (P.obj (p.1, p.2))) :=
      (hcont (p.1, p.2) ⟨hpX, hpY⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx1.prodMk_nhds hy1,
          Eventually.of_forall fun k ↦ ⟨hx_mem (k + 1), hy_mem (k + 1)⟩⟩)
    have hrhs : Tendsto (fun k ↦ P.obj (x (k + 1), v)) atTop (𝓝 (P.obj (p.1, v))) :=
      (hcont (p.1, v) ⟨hpX, hvY⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hx1.prodMk_nhds tendsto_const_nhds,
          Eventually.of_forall fun k ↦ ⟨hx_mem (k + 1), hvY⟩⟩)
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle)

end StandardUncoupledConvergence

section ProximalUncoupledConvergence

private lemma tendsto_of_tendsto_and_norm_sub_zero {V : Type*} [SeminormedAddCommGroup V]
    {a a' : ℕ → V} {a₀ : V} (ha : Tendsto a atTop (𝓝 a₀))
    (hd : Tendsto (fun m ↦ ‖a' m - a m‖) atTop (𝓝 0)) :
    Tendsto a' atTop (𝓝 a₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at ha ⊢
  have hsum : Tendsto (fun m ↦ ‖a' m - a m‖ + ‖a m - a₀‖) atTop (𝓝 0) := by
    simpa using hd.add ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun m ↦ ?_
  calc ‖a' m - a₀‖ = ‖(a' m - a m) + (a m - a₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖a' m - a m‖ + ‖a m - a₀‖ := norm_add_le _ _

private lemma isMinOn_of_prox_limit {V W : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace W]
    {S : Set V} {T : Set W} {f : V → W → ℝ} {lam : ℝ}
    {a a' : ℕ → V} {b : ℕ → W} {a₀ : V} {b₀ : W}
    (hlam : 0 < lam) (hconvS : Convex ℝ S)
    (hconvf : ∀ m, ConvexOn ℝ S (fun u ↦ f u (b m)))
    (ha'S : ∀ m, a' m ∈ S) (hbT : ∀ m, b m ∈ T) (ha₀S : a₀ ∈ S) (hb₀T : b₀ ∈ T)
    (hcont : ContinuousOn (fun q : V × W ↦ f q.1 q.2) (S ×ˢ T))
    (hmin : ∀ m, IsMinOn (fun u ↦ f u (b m) + lam * ‖u - a m‖ ^ 2) S (a' m))
    (ha' : Tendsto a' atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hda : Tendsto (fun m ↦ ‖a' m - a m‖) atTop (𝓝 0)) :
    IsMinOn (fun u ↦ f u b₀) S a₀ := by
  intro u huS
  have ht_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      f a₀ b₀ ≤ f u b₀ + lam * t * ‖u - a₀‖ ^ 2 := by
    rintro t ⟨ht0, ht1⟩
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hstep : ∀ m, f (a' m) (b m) ≤ (1 - t) * f (a' m) (b m) + t * f u (b m) +
        lam * t ^ 2 * ‖u - a' m‖ ^ 2 +
        2 * lam * t * ‖u - a' m‖ * ‖a' m - a m‖ := fun m ↦ by
      let w : V := (1 - t) • a' m + t • u
      have hwS : w ∈ S := hconvS (ha'S m) huS h1t ht0.le (sub_add_cancel 1 t)
      have hprox : f (a' m) (b m) + lam * ‖a' m - a m‖ ^ 2 ≤
          f w (b m) + lam * ‖w - a m‖ ^ 2 := hmin m hwS
      have hcf : f w (b m) ≤ (1 - t) * f (a' m) (b m) + t * f u (b m) := by
        simpa [w, smul_eq_mul] using
          (hconvf m).2 (ha'S m) huS h1t ht0.le (sub_add_cancel 1 t)
      have hnorm : ‖w - a m‖ ≤ ‖a' m - a m‖ + t * ‖u - a' m‖ := by
        have hvec : w - a m = (a' m - a m) + t • (u - a' m) := by
          dsimp only [w]; module
        rw [hvec]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, Real.norm_of_nonneg ht0.le]
      have hsq : ‖w - a m‖ ^ 2 ≤ (‖a' m - a m‖ + t * ‖u - a' m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hmul : lam * ‖w - a m‖ ^ 2 ≤
          lam * (‖a' m - a m‖ + t * ‖u - a' m‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hlam.le
      linarith
    have hf_a' : Tendsto (fun m ↦ f (a' m) (b m)) atTop (𝓝 (f a₀ b₀)) :=
      (hcont (a₀, b₀) ⟨ha₀S, hb₀T⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨ha'.prodMk_nhds hb,
          Eventually.of_forall fun m ↦ ⟨ha'S m, hbT m⟩⟩)
    have hf_u : Tendsto (fun m ↦ f u (b m)) atTop (𝓝 (f u b₀)) :=
      (hcont (u, b₀) ⟨huS, hb₀T⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.prodMk_nhds hb,
          Eventually.of_forall fun m ↦ ⟨huS, hbT m⟩⟩)
    have hnorm_u : Tendsto (fun m ↦ ‖u - a' m‖) atTop (𝓝 ‖u - a₀‖) :=
      (continuous_norm.tendsto _).comp (tendsto_const_nhds.sub ha')
    have hrhs : Tendsto (fun m ↦ (1 - t) * f (a' m) (b m) + t * f u (b m) +
        lam * t ^ 2 * ‖u - a' m‖ ^ 2 +
        2 * lam * t * ‖u - a' m‖ * ‖a' m - a m‖) atTop
        (𝓝 ((1 - t) * f a₀ b₀ + t * f u b₀ + lam * t ^ 2 * ‖u - a₀‖ ^ 2 +
          2 * lam * t * ‖u - a₀‖ * 0)) :=
      (((hf_a'.const_mul (1 - t)).add (hf_u.const_mul t)).add
        ((hnorm_u.pow 2).const_mul (lam * t ^ 2))).add
        ((hnorm_u.const_mul (2 * lam * t)).mul hda)
    have hlim := le_of_tendsto_of_tendsto hf_a' hrhs (Eventually.of_forall hstep)
    have hmul_t : t * f a₀ b₀ ≤ t * (f u b₀ + lam * t * ‖u - a₀‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul_t ht0
  have htend_t : Tendsto (fun t : ℝ ↦ f u b₀ + lam * t * ‖u - a₀‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (f u b₀)) := by
    have hc : Continuous (fun t : ℝ ↦ f u b₀ + lam * t * ‖u - a₀‖ ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend_t
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ht ↦ ht_bound t ht)

variable {E F ιIneq ιEq : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  [IsEmpty ιIneq] [IsEmpty ιEq]

/-- For an uncoupled biconvex program (`IsEmpty ιIneq` and `IsEmpty ιEq`) with closed domains
`domainX` and `domainY` and continuous objective on `domainX ×ˢ domainY`, the limit `p` of any
convergent subsequence `(x (φ m), y (φ m))` of a `lam`-proximal ACS sequence (`0 < lam`) with
bounded-below objectives is partially optimal. -/
theorem IsProxACSSeq.isPartiallyOptimal_of_tendsto_subseq_uncoupled
    {P : BiconvexProgram E F ιIneq ιEq} {lam : ℝ} {x : ℕ → E} {y : ℕ → F}
    {φ : ℕ → ℕ} {p : E × F}
    (h : P.IsProxACSSeq lam x y) (hP : P.IsBiconvex) (hlam : 0 < lam)
    (hX : IsClosed P.domainX) (hY : IsClosed P.domainY)
    (hcont : ContinuousOn P.obj (P.domainX ×ˢ P.domainY))
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k)))
    (hφ : StrictMono φ) (htend : Tendsto (fun m ↦ (x (φ m), y (φ m))) atTop (𝓝 p)) :
    P.IsPartiallyOptimal p := by
  have hxφ : Tendsto (fun m ↦ x (φ m)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp htend
  have hyφ : Tendsto (fun m ↦ y (φ m)) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp htend
  have hdx : Tendsto (fun m ↦ ‖x (φ m + 1) - x (φ m)‖) atTop (𝓝 0) :=
    (h.tendsto_norm_sub_left_zero hlam hbdd).comp hφ.tendsto_atTop
  have hdy : Tendsto (fun m ↦ ‖y (φ m + 1) - y (φ m)‖) atTop (𝓝 0) :=
    (h.tendsto_norm_sub_right_zero hlam hbdd).comp hφ.tendsto_atTop
  have hxφ1 : Tendsto (fun m ↦ x (φ m + 1)) atTop (𝓝 p.1) :=
    tendsto_of_tendsto_and_norm_sub_zero hxφ hdx
  have hyφ1 : Tendsto (fun m ↦ y (φ m + 1)) atTop (𝓝 p.2) :=
    tendsto_of_tendsto_and_norm_sub_zero hyφ hdy
  have hx_mem : ∀ k, x k ∈ P.domainX := fun k ↦ (h.isFeasible k).mem_domainX
  have hy_mem : ∀ k, y k ∈ P.domainY := fun k ↦ (h.isFeasible k).mem_domainY
  have hpX : p.1 ∈ P.domainX :=
    hX.mem_of_tendsto hxφ (Eventually.of_forall fun m ↦ hx_mem (φ m))
  have hpY : p.2 ∈ P.domainY :=
    hY.mem_of_tendsto hyφ (Eventually.of_forall fun m ↦ hy_mem (φ m))
  have hp_feas : P.IsFeasible p :=
    (P.isFeasible_iff p).mpr ⟨hpX, hpY, isEmptyElim, isEmptyElim⟩
  have hminL : IsMinOn (fun u ↦ P.obj (u, p.2)) P.domainX p.1 :=
    isMinOn_of_prox_limit (f := fun u w ↦ P.obj (u, w)) hlam hP.convex_domainX
      (fun m ↦ hP.biconvexOn_obj.convexOn_left (hy_mem (φ m)))
      (fun m ↦ hx_mem (φ m + 1)) (fun m ↦ hy_mem (φ m)) hpX hpY hcont
      (fun m ↦ by
        have hm := (h.2.1 (φ m)).2
        rwa [feasibleSliceLeft_eq_domainX_uncoupled (hy_mem (φ m))] at hm)
      hxφ1 hyφ hdx
  have hcont_swap : ContinuousOn (fun q : F × E ↦ P.obj (q.2, q.1)) (P.domainY ×ˢ P.domainX) :=
    hcont.comp continuous_swap.continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hminR : IsMinOn (fun v ↦ P.obj (p.1, v)) P.domainY p.2 :=
    isMinOn_of_prox_limit (f := fun v w ↦ P.obj (w, v)) hlam hP.convex_domainY
      (fun m ↦ hP.biconvexOn_obj.convexOn_right (hx_mem (φ m + 1)))
      (fun m ↦ hy_mem (φ m + 1)) (fun m ↦ hx_mem (φ m + 1)) hpY hpX hcont_swap
      (fun m ↦ by
        have hm := (h.2.2 (φ m)).2
        rwa [feasibleSliceRight_eq_domainY_uncoupled (hx_mem (φ m + 1))] at hm)
      hyφ1 hxφ1 hdy
  refine (P.isPartiallyOptimal_iff p).mpr ⟨hp_feas, ?_, ?_⟩
  · rwa [feasibleSliceLeft_eq_domainX_uncoupled hpY]
  · rwa [feasibleSliceRight_eq_domainY_uncoupled hpX]

/-- Every cluster point `p` (`MapClusterPt p atTop (fun k ↦ (x k, y k))`) of a `lam`-proximal ACS
sequence (`0 < lam`) with bounded-below objectives on an uncoupled biconvex program with closed
domains and continuous objective is partially optimal. -/
theorem IsProxACSSeq.isPartiallyOptimal_of_mapClusterPt_uncoupled
    {P : BiconvexProgram E F ιIneq ιEq} {lam : ℝ} {x : ℕ → E} {y : ℕ → F} {p : E × F}
    (h : P.IsProxACSSeq lam x y) (hP : P.IsBiconvex) (hlam : 0 < lam)
    (hX : IsClosed P.domainX) (hY : IsClosed P.domainY)
    (hcont : ContinuousOn P.obj (P.domainX ×ˢ P.domainY))
    (hbdd : BddBelow (Set.range fun k ↦ P.obj (x k, y k)))
    (hcl : MapClusterPt p atTop (fun k ↦ (x k, y k))) :
    P.IsPartiallyOptimal p := by
  obtain ⟨φ, hφ, htend⟩ := hcl.tendsto_subseq
  exact h.isPartiallyOptimal_of_tendsto_subseq_uncoupled hP hlam hX hY hcont hbdd hφ htend

end ProximalUncoupledConvergence

end BiconvexProgram

/-! ### 4. Sharpness Counterexamples: Coupled Discontinuity and Penalty ACS Trap -/

section CoupledDiscontinuityWitness

/-- Coupled biconvex program on `(ℝ × ℝ) × ℝ` with compact convex block domains
`[0, 1]²` and `[0, 1]`, continuous objective `(x₁ - y) ^ 2 + y ^ 2 - x₂`, and coupled biaffine
equality constraint `x₂ * y = 0`. -/
@[expose, simps]
def coupledDiscontinuityProgram : BiconvexProgram (ℝ × ℝ) ℝ Empty (Fin 1) where
  domainX := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  domainY := Set.Icc (0 : ℝ) 1
  obj p := (p.1.1 - p.2) ^ 2 + p.2 ^ 2 - p.1.2
  ineqCon := isEmptyElim
  eqCon _ p := p.1.2 * p.2

/-- The left block domain `[0, 1] ×ˢ [0, 1]` of `coupledDiscontinuityProgram` is compact. -/
theorem isCompact_coupledDiscontinuityProgram_domainX :
    IsCompact coupledDiscontinuityProgram.domainX :=
  isCompact_Icc.prod isCompact_Icc

/-- The right block domain `[0, 1]` of `coupledDiscontinuityProgram` is compact. -/
theorem isCompact_coupledDiscontinuityProgram_domainY :
    IsCompact coupledDiscontinuityProgram.domainY :=
  isCompact_Icc

/-- The objective of `coupledDiscontinuityProgram` is continuous on `(ℝ × ℝ) × ℝ`. -/
theorem continuous_coupledDiscontinuityProgram_obj :
    Continuous coupledDiscontinuityProgram.obj := by
  dsimp only [coupledDiscontinuityProgram]
  fun_prop

/-- `coupledDiscontinuityProgram` is a validly biconvex program. -/
theorem coupledDiscontinuityProgram_isBiconvex : coupledDiscontinuityProgram.IsBiconvex := by
  have hX : Convex ℝ coupledDiscontinuityProgram.domainX :=
    (convex_Icc 0 1).prod (convex_Icc 0 1)
  have hY : Convex ℝ coupledDiscontinuityProgram.domainY := convex_Icc 0 1
  refine (coupledDiscontinuityProgram.isBiconvex_iff).mpr ⟨hX, hY, ?_, isEmptyElim, fun _ ↦ ?_⟩
  · let L₁ : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ) - LinearMap.snd ℝ (ℝ × ℝ) ℝ
    let L₂ : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ (ℝ × ℝ) ℝ
    let L₃ : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ :=
      -(LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.fst ℝ (ℝ × ℝ) ℝ)
    have hc1 : ConvexOn ℝ Set.univ (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.1 - p.2) ^ 2) :=
      even_two.convexOn_pow.comp_linearMap L₁
    have hc2 : ConvexOn ℝ Set.univ (fun p : (ℝ × ℝ) × ℝ ↦ p.2 ^ 2) :=
      even_two.convexOn_pow.comp_linearMap L₂
    have hc3 : ConvexOn ℝ Set.univ (fun p : (ℝ × ℝ) × ℝ ↦ -p.1.2) :=
      (PaperLib.LinearMap.affineOn L₃ convex_univ).convexOn
    have hjoint : ConvexOn ℝ (coupledDiscontinuityProgram.domainX ×ˢ
        coupledDiscontinuityProgram.domainY) coupledDiscontinuityProgram.obj := by
      refine ((hc1.add hc2).add hc3).subset (Set.subset_univ _) (hX.prod hY) |>.congr fun p _ ↦ ?_
      dsimp only [coupledDiscontinuityProgram, Pi.add_apply]; ring
    exact PaperLib.ConvexOn.biconvexOn hjoint hX hY
  · exact BiaffineOn.mul_prod (PaperLib.LinearMap.affineOn (LinearMap.snd ℝ ℝ ℝ) hX)
      (PaperLib.LinearMap.affineOn (LinearMap.id : ℝ →ₗ[ℝ] ℝ) hY)

private lemma inv_two_pow_mem_Icc (k : ℕ) : (2⁻¹ : ℝ) ^ k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg (by norm_num) k, pow_le_one₀ (by norm_num) (by norm_num)⟩

private lemma coupledDiscontinuity_left_step_unique {y₀ : ℝ} (hy0 : 0 < y₀)
    (hyIcc : y₀ ∈ Set.Icc (0 : ℝ) 1) {u : ℝ × ℝ}
    (hu_mem : u ∈ coupledDiscontinuityProgram.feasibleSliceLeft y₀)
    (hu_min : IsMinOn (fun z ↦ coupledDiscontinuityProgram.obj (z, y₀))
      (coupledDiscontinuityProgram.feasibleSliceLeft y₀) u) :
    u = (y₀, 0) := by
  have hu_feas : coupledDiscontinuityProgram.IsFeasible (u, y₀) :=
    (coupledDiscontinuityProgram.mem_feasibleSliceLeft_iff).mp hu_mem
  have hu2_mul : u.2 * y₀ = 0 := ((coupledDiscontinuityProgram.isFeasible_iff _).mp hu_feas).2.2.2 0
  have hu2 : u.2 = 0 := (mul_eq_zero.mp hu2_mul).resolve_right hy0.ne'
  have hcand_mem : (y₀, (0 : ℝ)) ∈ coupledDiscontinuityProgram.feasibleSliceLeft y₀ := by
    rw [coupledDiscontinuityProgram.mem_feasibleSliceLeft_iff,
      coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨hyIcc, by norm_num, by norm_num⟩, hyIcc, isEmptyElim, fun _ ↦ by simp⟩
  have hle : coupledDiscontinuityProgram.obj (u, y₀) ≤
      coupledDiscontinuityProgram.obj ((y₀, 0), y₀) := hu_min hcand_mem
  dsimp only [coupledDiscontinuityProgram] at hle
  rw [hu2] at hle
  have hsq : (u.1 - y₀) ^ 2 ≤ 0 := by linarith
  have hu1 : u.1 = y₀ := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  exact Prod.ext hu1 hu2

private lemma coupledDiscontinuity_right_step_unique {a : ℝ} (haIcc : a ∈ Set.Icc (0 : ℝ) 1)
    {v : ℝ} (hv_min : IsMinOn (fun w ↦ coupledDiscontinuityProgram.obj ((a, 0), w))
      (coupledDiscontinuityProgram.feasibleSliceRight (a, 0)) v) :
    v = a / 2 := by
  have hhalf_Icc : a / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [haIcc.1], by linarith [haIcc.2]⟩
  have hcand_mem : a / 2 ∈ coupledDiscontinuityProgram.feasibleSliceRight (a, 0) := by
    rw [coupledDiscontinuityProgram.mem_feasibleSliceRight_iff,
      coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨haIcc, by norm_num, by norm_num⟩, hhalf_Icc, isEmptyElim, fun _ ↦ by simp⟩
  have hle : coupledDiscontinuityProgram.obj ((a, 0), v) ≤
      coupledDiscontinuityProgram.obj ((a, 0), a / 2) := hv_min hcand_mem
  dsimp only [coupledDiscontinuityProgram] at hle
  have hsq : 2 * (v - a / 2) ^ 2 ≤ 0 := by linarith
  have hsq0 : (v - a / 2) ^ 2 ≤ 0 := by linarith [hsq]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))

/-- Any standard ACS sequence for `coupledDiscontinuityProgram` with `y 0 = 1` satisfies
`x (k + 1) = ((2⁻¹ : ℝ) ^ k, 0)` and `y k = (2⁻¹ : ℝ) ^ k` for every `k : ℕ`. -/
theorem coupledDiscontinuityProgram_isACSSeq_eq {x : ℕ → ℝ × ℝ} {y : ℕ → ℝ}
    (hy0 : y 0 = 1) (h : coupledDiscontinuityProgram.IsACSSeq x y) :
    (∀ k : ℕ, x (k + 1) = ((2⁻¹ : ℝ) ^ k, 0)) ∧ (∀ k : ℕ, y k = (2⁻¹ : ℝ) ^ k) := by
  have hy : ∀ k : ℕ, y k = (2⁻¹ : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simpa using hy0
    | succ k ih =>
      have hyk_pos : 0 < y k := by rw [ih]; positivity
      have hyk_Icc : y k ∈ Set.Icc (0 : ℝ) 1 := by rw [ih]; exact inv_two_pow_mem_Icc k
      have hxk1 : x (k + 1) = (y k, 0) :=
        coupledDiscontinuity_left_step_unique hyk_pos hyk_Icc (h.2.1 k).1 (h.2.1 k).2
      have hminR := (h.2.2 k).2
      rw [hxk1] at hminR
      have hyk1 := coupledDiscontinuity_right_step_unique hyk_Icc hminR
      rw [hyk1, ih, pow_succ]
      ring
  refine ⟨fun k ↦ ?_, hy⟩
  have hyk_pos : 0 < y k := by rw [hy k]; positivity
  have hyk_Icc : y k ∈ Set.Icc (0 : ℝ) 1 := by rw [hy k]; exact inv_two_pow_mem_Icc k
  have hxk1 := coupledDiscontinuity_left_step_unique hyk_pos hyk_Icc (h.2.1 k).1 (h.2.1 k).2
  rwa [hy k] at hxk1

/-- Any two standard ACS sequences for `coupledDiscontinuityProgram` initialized at `((1, 0), 1)`
are equal. -/
theorem coupledDiscontinuityProgram_isACSSeq_unique {x x' : ℕ → ℝ × ℝ} {y y' : ℕ → ℝ}
    (hx0 : x 0 = (1, 0)) (hy0 : y 0 = 1) (hx0' : x' 0 = (1, 0)) (hy0' : y' 0 = 1)
    (h : coupledDiscontinuityProgram.IsACSSeq x y)
    (h' : coupledDiscontinuityProgram.IsACSSeq x' y') :
    x = x' ∧ y = y' := by
  obtain ⟨hx, hy⟩ := coupledDiscontinuityProgram_isACSSeq_eq hy0 h
  obtain ⟨hx', hy'⟩ := coupledDiscontinuityProgram_isACSSeq_eq hy0' h'
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ (hy k).trans (hy' k).symm⟩
  cases k with
  | zero => exact hx0.trans hx0'.symm
  | succ k => exact (hx k).trans (hx' k).symm

/-- There exists a standard ACS sequence for `coupledDiscontinuityProgram` starting at
`((1, 0), 1)`. -/
theorem exists_coupledDiscontinuityProgram_isACSSeq :
    ∃ (x : ℕ → ℝ × ℝ) (y : ℕ → ℝ),
      x 0 = (1, 0) ∧ y 0 = 1 ∧ coupledDiscontinuityProgram.IsACSSeq x y := by
  let x : ℕ → ℝ × ℝ
    | 0 => (1, 0)
    | k + 1 => ((2⁻¹ : ℝ) ^ k, 0)
  let y : ℕ → ℝ := fun k ↦ (2⁻¹ : ℝ) ^ k
  refine ⟨x, y, rfl, pow_zero 2⁻¹, (coupledDiscontinuityProgram.isACSSeq_iff x y).mpr ?_⟩
  refine ⟨?_, fun k ↦ ⟨?_, fun u hu ↦ ?_⟩, fun k ↦ ⟨?_, fun v _ ↦ ?_⟩⟩
  · rw [coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, isEmptyElim, fun _ ↦ by simp [x, y]⟩
  · rw [coupledDiscontinuityProgram.mem_feasibleSliceLeft_iff,
      coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨inv_two_pow_mem_Icc k, by norm_num, by norm_num⟩, inv_two_pow_mem_Icc k,
      isEmptyElim, fun _ ↦ by simp [x, y]⟩
  · have hu_feas := (coupledDiscontinuityProgram.mem_feasibleSliceLeft_iff).mp hu
    have hu2_mul : u.2 * (2⁻¹ : ℝ) ^ k = 0 :=
      ((coupledDiscontinuityProgram.isFeasible_iff _).mp hu_feas).2.2.2 0
    have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ k := by positivity
    have hu2 : u.2 = 0 := (mul_eq_zero.mp hu2_mul).resolve_right hpos.ne'
    change coupledDiscontinuityProgram.obj (x (k + 1), y k) ≤
      coupledDiscontinuityProgram.obj (u, y k)
    dsimp only [coupledDiscontinuityProgram, x, y]
    rw [hu2]
    have hsq : 0 ≤ (u.1 - (2⁻¹ : ℝ) ^ k) ^ 2 := sq_nonneg _
    linarith
  · rw [coupledDiscontinuityProgram.mem_feasibleSliceRight_iff,
      coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨inv_two_pow_mem_Icc k, by norm_num, by norm_num⟩, inv_two_pow_mem_Icc (k + 1),
      isEmptyElim, fun _ ↦ by simp [x, y]⟩
  · change coupledDiscontinuityProgram.obj (x (k + 1), y (k + 1)) ≤
      coupledDiscontinuityProgram.obj (x (k + 1), v)
    dsimp only [coupledDiscontinuityProgram, x, y]
    have hsq : 0 ≤ 2 * (v - (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by positivity
    have hid : (v - (2⁻¹ : ℝ) ^ k) ^ 2 + v ^ 2 -
        (((2⁻¹ : ℝ) ^ (k + 1) - (2⁻¹ : ℝ) ^ k) ^ 2 + ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2) =
        2 * (v - (2⁻¹ : ℝ) ^ (k + 1)) ^ 2 := by
      rw [pow_succ]; ring
    linarith

/-- Every standard ACS sequence for `coupledDiscontinuityProgram` with `y 0 = 1` converges to
`((0, 0), 0)`. -/
theorem coupledDiscontinuityProgram_tendsto_of_isACSSeq {x : ℕ → ℝ × ℝ} {y : ℕ → ℝ}
    (hy0 : y 0 = 1) (h : coupledDiscontinuityProgram.IsACSSeq x y) :
    Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 ((0, 0), 0)) := by
  obtain ⟨hx_eq, hy_eq⟩ := coupledDiscontinuityProgram_isACSSeq_eq hy0 h
  have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hy_tend : Tendsto y atTop (𝓝 0) := by
    rw [funext hy_eq]
    exact hpow
  have hx1_tend : Tendsto (fun k ↦ x (k + 1)) atTop (𝓝 (0, 0)) := by
    rw [funext hx_eq]
    exact hpow.prodMk_nhds tendsto_const_nhds
  exact ((tendsto_add_atTop_iff_nat 1).mp hx1_tend).prodMk_nhds hy_tend

/-- On `coupledDiscontinuityProgram`, the limit point `((0, 0), 0)` is not partially optimal
because `(0, 1)` belongs to `feasibleSliceLeft 0` and achieves objective `-1 < 0`. -/
theorem coupledDiscontinuityProgram_not_isPartiallyOptimal_zero :
    ((0 : ℝ), (1 : ℝ)) ∈ coupledDiscontinuityProgram.feasibleSliceLeft 0 ∧
      coupledDiscontinuityProgram.obj ((0, 1), 0) = -1 ∧
      ¬ coupledDiscontinuityProgram.IsPartiallyOptimal ((0, 0), 0) := by
  have hmem : ((0 : ℝ), (1 : ℝ)) ∈ coupledDiscontinuityProgram.feasibleSliceLeft 0 := by
    rw [coupledDiscontinuityProgram.mem_feasibleSliceLeft_iff,
      coupledDiscontinuityProgram.isFeasible_iff]
    exact ⟨⟨by norm_num, by norm_num⟩, by norm_num, isEmptyElim, fun _ ↦ by simp⟩
  have hval : coupledDiscontinuityProgram.obj ((0, 1), 0) = -1 := by
    norm_num [coupledDiscontinuityProgram]
  refine ⟨hmem, hval, fun hopt ↦ ?_⟩
  have hle : coupledDiscontinuityProgram.obj ((0, 0), 0) ≤
      coupledDiscontinuityProgram.obj ((0, 1), 0) :=
    ((coupledDiscontinuityProgram.isPartiallyOptimal_iff _).mp hopt).2.1 hmem
  norm_num [coupledDiscontinuityProgram] at hle

/-- Coupled discontinuity sharpness summary: `coupledDiscontinuityProgram` is validly biconvex
with compact domains and continuous objective, admits a unique standard ACS sequence from
`((1, 0), 1)`, and that sequence converges to `((0, 0), 0)` which fails partial optimality. -/
theorem coupledDiscontinuityProgram_sharpness :
    coupledDiscontinuityProgram.IsBiconvex ∧
      IsCompact coupledDiscontinuityProgram.domainX ∧
      IsCompact coupledDiscontinuityProgram.domainY ∧
      Continuous coupledDiscontinuityProgram.obj ∧
      (∃! xy : (ℕ → ℝ × ℝ) × (ℕ → ℝ),
        xy.1 0 = (1, 0) ∧ xy.2 0 = 1 ∧ coupledDiscontinuityProgram.IsACSSeq xy.1 xy.2) ∧
      (∀ x y, x 0 = (1, 0) → y 0 = 1 → coupledDiscontinuityProgram.IsACSSeq x y →
        Tendsto (fun k ↦ (x k, y k)) atTop (𝓝 ((0, 0), 0))) ∧
      ¬ coupledDiscontinuityProgram.IsPartiallyOptimal ((0, 0), 0) := by
  obtain ⟨x, y, hx0, hy0, hxy⟩ := exists_coupledDiscontinuityProgram_isACSSeq
  refine ⟨coupledDiscontinuityProgram_isBiconvex,
    isCompact_coupledDiscontinuityProgram_domainX,
    isCompact_coupledDiscontinuityProgram_domainY,
    continuous_coupledDiscontinuityProgram_obj,
    ⟨(x, y), ⟨hx0, hy0, hxy⟩, fun ⟨x', y'⟩ ⟨hx0', hy0', hxy'⟩ ↦ ?_⟩,
    fun _ _ _ hy0' h ↦ coupledDiscontinuityProgram_tendsto_of_isACSSeq hy0' h,
    coupledDiscontinuityProgram_not_isPartiallyOptimal_zero.2.2⟩
  obtain ⟨heqx, heqy⟩ := coupledDiscontinuityProgram_isACSSeq_unique hx0' hy0' hx0 hy0 hxy' hxy
  exact Prod.ext heqx heqy

end CoupledDiscontinuityWitness

section PenaltyTrapWitness

/-- Coupled biaffine equality program on `ℝ × ℝ` over `[0, 1] × [0, 1]`: minimize `x ^ 2 + y ^ 2`
subject to `x * y - 1 = 0`. -/
@[expose, simps]
def penaltyTrapProgram : BiconvexProgram ℝ ℝ Empty (Fin 1) where
  domainX := Set.Icc (0 : ℝ) 1
  domainY := Set.Icc (0 : ℝ) 1
  obj p := p.1 ^ 2 + p.2 ^ 2
  ineqCon := isEmptyElim
  eqCon _ p := p.1 * p.2 - 1

/-- `penaltyTrapProgram` is validly biconvex. -/
theorem penaltyTrapProgram_isBiconvex : penaltyTrapProgram.IsBiconvex := by
  have hIcc : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
  refine (penaltyTrapProgram.isBiconvex_iff).mpr ⟨hIcc, hIcc, ?_, isEmptyElim, fun _ ↦ ?_⟩
  · have hc1 : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ p.1 ^ 2) :=
      even_two.convexOn_pow.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)
    have hc2 : ConvexOn ℝ Set.univ (fun p : ℝ × ℝ ↦ p.2 ^ 2) :=
      even_two.convexOn_pow.comp_linearMap (LinearMap.snd ℝ ℝ ℝ)
    exact PaperLib.ConvexOn.biconvexOn
      ((hc1.add hc2).subset (Set.subset_univ _) (hIcc.prod hIcc)) hIcc hIcc
  · refine (biaffineOn_iff).mpr ⟨hIcc, hIcc, fun y _ ↦ (affineOn_iff).mpr ⟨hIcc, ?_⟩,
      fun x _ ↦ (affineOn_iff).mpr ⟨hIcc, ?_⟩⟩
    · intro x₁ _ x₂ _ a b _ _ hab
      dsimp only [penaltyTrapProgram, smul_eq_mul]
      calc (a * x₁ + b * x₂) * y - 1
          = a * (x₁ * y - 1) + b * (x₂ * y - 1) + (a + b - 1) := by ring
        _ = a * (x₁ * y - 1) + b * (x₂ * y - 1) := by rw [hab]; ring
    · intro y₁ _ y₂ _ a b _ _ hab
      dsimp only [penaltyTrapProgram, smul_eq_mul]
      calc x * (a * y₁ + b * y₂) - 1
          = a * (x * y₁ - 1) + b * (x * y₂ - 1) + (a + b - 1) := by ring
        _ = a * (x * y₁ - 1) + b * (x * y₂ - 1) := by rw [hab]; ring

/-- `(1, 1)` is feasible for `penaltyTrapProgram`. -/
theorem penaltyTrapProgram_isFeasible_one : penaltyTrapProgram.IsFeasible (1, 1) := by
  rw [penaltyTrapProgram.isFeasible_iff]
  exact ⟨by norm_num, by norm_num, isEmptyElim, fun _ ↦ by norm_num⟩

/-- For every `ν : ℝ` (in particular every `0 < ν`), the constant sequence `(0, 0)` with equality
residual `-1` is a valid `IsPenaltyACSSeq` for `penaltyTrapProgram`, even though `(0, 0)` is
infeasible and has strictly positive slack penalty `1`. -/
theorem penaltyTrapProgram_isPenaltyACSSeq_zero (ν : ℝ) :
    penaltyTrapProgram.IsPenaltyACSSeq ν (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ isEmptyElim) (fun _ ↦ isEmptyElim)
      (fun _ _ ↦ -1) (fun _ _ ↦ -1) := by
  have hrel0 : penaltyTrapProgram.IsRelaxFeasible (0, 0) isEmptyElim (fun _ ↦ -1) := by
    rw [penaltyTrapProgram.isRelaxFeasible_iff]
    exact ⟨by norm_num, by norm_num, isEmptyElim, isEmptyElim, fun _ ↦ by norm_num⟩
  have hslack : ∀ s : Empty → ℝ, slackPenalty s (fun _ : Fin 1 ↦ (-1 : ℝ)) = 1 := fun s ↦ by
    rw [slackPenalty_def]
    simp
  refine (penaltyTrapProgram.isPenaltyACSSeq_iff _ _ _ _ _ _ _).mpr
    ⟨by norm_num, by norm_num, fun _ ↦ ⟨hrel0, fun u s t hrel ↦ ?_⟩,
      fun _ ↦ ⟨hrel0, fun v s t hrel ↦ ?_⟩⟩
  · have ht0 : t 0 = -1 := by
      have heq := ((penaltyTrapProgram.isRelaxFeasible_iff _ _ _).mp hrel).2.2.2.2 0
      dsimp only [penaltyTrapProgram] at heq
      linarith
    have ht_eq : t = fun _ ↦ -1 := funext fun j ↦ by fin_cases j; exact ht0
    rw [ht_eq, penaltyTrapProgram.penaltyObjective_def, penaltyTrapProgram.penaltyObjective_def,
      hslack isEmptyElim, hslack s]
    dsimp only [penaltyTrapProgram]
    have hsq : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  · have ht0 : t 0 = -1 := by
      have heq := ((penaltyTrapProgram.isRelaxFeasible_iff _ _ _).mp hrel).2.2.2.2 0
      dsimp only [penaltyTrapProgram] at heq
      linarith
    have ht_eq : t = fun _ ↦ -1 := funext fun j ↦ by fin_cases j; exact ht0
    rw [ht_eq, penaltyTrapProgram.penaltyObjective_def, penaltyTrapProgram.penaltyObjective_def,
      hslack isEmptyElim, hslack s]
    dsimp only [penaltyTrapProgram]
    have hsq : 0 ≤ v ^ 2 := sq_nonneg v
    linarith

/-- Penalty ACS trap sharpness summary: `penaltyTrapProgram` is validly biconvex and feasible at
`(1, 1)`, yet for every `0 < ν` the constant sequence `(0, 0)` with slack penalty `1 > 0` is a
valid penalty ACS sequence that never reaches feasibility. -/
theorem penaltyTrapProgram_sharpness :
    penaltyTrapProgram.IsBiconvex ∧
      penaltyTrapProgram.IsFeasible (1, 1) ∧
      ¬ penaltyTrapProgram.IsFeasible (0, 0) ∧
      slackPenalty (isEmptyElim : Empty → ℝ) (fun _ : Fin 1 ↦ (-1 : ℝ)) = 1 ∧
      ∀ ν : ℝ, 0 < ν →
        penaltyTrapProgram.IsPenaltyACSSeq ν (fun _ ↦ 0) (fun _ ↦ 0)
          (fun _ ↦ isEmptyElim) (fun _ ↦ isEmptyElim)
          (fun _ _ ↦ -1) (fun _ _ ↦ -1) := by
  refine ⟨penaltyTrapProgram_isBiconvex, penaltyTrapProgram_isFeasible_one, ?_, ?_,
    fun ν _ ↦ penaltyTrapProgram_isPenaltyACSSeq_zero ν⟩
  · rw [penaltyTrapProgram.isFeasible_iff]
    rintro ⟨_, _, _, heq⟩
    have h0 := heq 0
    norm_num [penaltyTrapProgram] at h0
  · rw [slackPenalty_def]
    simp

end PenaltyTrapWitness

end PaperLib.Optimization
