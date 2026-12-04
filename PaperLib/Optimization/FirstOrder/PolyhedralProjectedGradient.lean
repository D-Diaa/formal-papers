/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.FirstOrder.RestartedFastGradient

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R-Linear Convergence of Polyhedral Projected Gradient Descent

Global Q-linear objective convergence and R-linear iterate convergence of constant-stepsize
projected gradient descent for convex quadratic least squares over convex polyhedra in
finite-dimensional real inner product spaces (Luo–Tseng error-bound theory), proved under
standard Lean axioms:

1. **Projected gradient descent and sufficient decrease**: projected gradient step
   `PaperLib.Optimization.polyhedralLeastSquaresProjGradStep` for `Optimization.leastSquaresObj`
   using `TauCeti.leastSquaresGrad` and `GameTheory.hilbertProjection`, iterates
   `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter`, feasibility preservation, quadratic
   descent lemma `PaperLib.Optimization.polyhedralLeastSquaresObj_step_le` for all stepsizes
   `α > 0`, and monotone objective decrease whenever `α * ‖A‖ ^ 2 ≤ 2`.
2. **Gafni–Bertsekas stepsize scaling and Luo–Tseng cost-to-go bound**: global stepsize
   comparison `PaperLib.Optimization.norm_sub_hilbertProjection_le_max_inv` between unit and
   `α`-scaled projected gradient steps, combined with
   `TauCeti.exists_polyhedral_projected_grad_error_bound` to establish the quadratic cost-to-go
   bound `PaperLib.Optimization.exists_polyhedralLeastSquares_costToGo_bound`.
3. **Q-linear objective and R-linear iterate convergence**: geometric contraction of objective
   suboptimality `PaperLib.Optimization.exists_polyhedralLeastSquares_qlinear_obj` and
   Cauchy-sequence R-linear convergence of iterates
   `PaperLib.Optimization.exists_mem_polyhedralLeastSquaresOptSet_rlinear` and
   `PaperLib.Optimization.exists_mem_polyhedralLeastSquaresOptSet_tendsto` to a polyhedral
   least-squares minimizer for every stepsize `0 < α < 2 / ‖A‖ ^ 2` and every initial point `x₀`.
4. **Stepsize-threshold sharpness**: divergence
   `PaperLib.Optimization.not_tendsto_projGradIter_of_two_lt_step` on `EuclideanSpace ℝ (Fin 2)`
   for every stepsize `α > 2 / ‖A‖ ^ 2`.

## Main definitions

- `PaperLib.Optimization.polyhedralLeastSquaresProjGradStep`: constant-stepsize projected gradient
  step onto a nonempty complete convex set `P` for `Optimization.leastSquaresObj`.
- `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter`: `k`-th iterate of projected gradient
  descent initialized at `x₀`.

## Main results

- `PaperLib.Optimization.polyhedralLeastSquaresProjGradStep_def`,
  `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter_zero`,
  `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter_succ`,
  `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter_succ_apply`: unfolding and recurrence
  identities for the projected gradient step and iterates.
- `PaperLib.Optimization.polyhedralLeastSquaresProjGradStep_mem`,
  `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter_mem_of_mem`,
  `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter_mem_of_pos`,
  `PaperLib.Optimization.polyhedralLeastSquaresObj_step_le`,
  `PaperLib.Optimization.polyhedralLeastSquaresObj_step_le_self`,
  `PaperLib.Optimization.polyhedralLeastSquaresObj_iter_antitone`: feasibility preservation,
  sufficient decrease, and monotone objective decrease.
- `PaperLib.Optimization.norm_sub_hilbertProjection_le_max_inv`: Gafni–Bertsekas stepsize
  comparison for Hilbert projections.
- `PaperLib.Optimization.exists_polyhedralLeastSquares_costToGo_bound`,
  `PaperLib.Optimization.exists_polyhedralLeastSquares_qlinear_obj`,
  `PaperLib.Optimization.exists_mem_polyhedralLeastSquaresOptSet_rlinear`,
  `PaperLib.Optimization.exists_mem_polyhedralLeastSquaresOptSet_tendsto`: Luo–Tseng cost-to-go
  bound, Q-linear objective contraction, and R-linear iterate convergence.
- `PaperLib.Optimization.not_tendsto_projGradIter_of_two_lt_step`: divergence witness for
  stepsizes exceeding `2 / ‖A‖ ^ 2`.

## References

* Z.-Q. Luo and P. Tseng, *Error bounds and convergence analysis of feasible descent methods: a
  general approach*, Annals of Operations Research **46** (1993), 157–178.
* E. M. Gafni and D. P. Bertsekas, *Two-metric projection methods for constrained optimization*,
  SIAM Journal on Control and Optimization **22** (1984), no. 6, 936–964.
* P.-W. Wang and C.-J. Lin, *Iteration complexity of feasible descent methods for convex
  optimization*, Journal of Machine Learning Research **15** (2014), 1523–1548.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 4 & Ch. 9, ISBN 978-0-521-83378-3.

## Tags

projected gradient descent, convex polyhedron, least squares, Luo-Tseng error bound,
Q-linear convergence, R-linear convergence
-/

public section

noncomputable section

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace PaperLib.Optimization

/-! ### Projected gradient step and iterates -/

section Definitions

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- One step `x ↦ Π_P(x - α • TauCeti.leastSquaresGrad A b x)` of projected gradient descent with
constant stepsize `α` for Euclidean least squares over a nonempty complete convex set `P`. -/
@[expose]
def polyhedralLeastSquaresProjGradStep (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) : E :=
  GameTheory.hilbertProjection P hne hcomp hconv (x - α • TauCeti.leastSquaresGrad A b x)

/-- Definitional unfolding of `PaperLib.Optimization.polyhedralLeastSquaresProjGradStep`. -/
theorem polyhedralLeastSquaresProjGradStep_def (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) :
    polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x =
      GameTheory.hilbertProjection P hne hcomp hconv (x - α • TauCeti.leastSquaresGrad A b x) :=
  rfl

/-- The `k`-th iterate of projected gradient descent with constant stepsize `α` initialized at
`x₀`. -/
@[expose]
def polyhedralLeastSquaresProjGradIter (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E)
    (k : ℕ) : E :=
  (polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α)^[k] x₀

/-- Zeroth iterate of `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter`. -/
@[simp]
theorem polyhedralLeastSquaresProjGradIter_zero (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) :
    polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter`. -/
@[simp]
theorem polyhedralLeastSquaresProjGradIter_succ (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) (k : ℕ) :
    polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ (k + 1) =
      polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α
        (polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k) :=
  Function.iterate_succ_apply' _ _ _

/-- Shift recurrence for `PaperLib.Optimization.polyhedralLeastSquaresProjGradIter`: advancing
`k + 1` steps from `x₀` equals advancing `k` steps from the first projected gradient step. -/
theorem polyhedralLeastSquaresProjGradIter_succ_apply (A : E →L[ℝ] F) (b : F) (P : Set E)
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) (k : ℕ) :
    polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ (k + 1) =
      polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α
        (polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x₀) k :=
  Function.iterate_succ_apply _ _ _

end Definitions

/-! ### Projection variational estimate and stepsize scaling -/

section StepsizeScaling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Variational inner-product bound for a Hilbert metric projection `y = Π_P (x - α • g)` against
any feasible reference point `z ∈ P`: `⟪g, y - z⟫ ≤ (1 / α) * ⟪x - y, y - z⟫`. -/
private lemma inner_sub_hilbertProjection_smul_le {P : Set E} (hne : P.Nonempty)
    (hcomp : IsComplete P) (hconv : Convex ℝ P) {α : ℝ} (hα : 0 < α) {x g z : E} (hz : z ∈ P) :
    let y := GameTheory.hilbertProjection P hne hcomp hconv (x - α • g)
    ⟪g, y - z⟫ ≤ (1 / α) * ⟪x - y, y - z⟫ := by
  intro y
  have hvi : ⟪(x - α • g) - y, z - y⟫ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - α • g) hz
  have h1 : (x - α • g) - y = (x - y) - α • g := by abel
  have h2 : z - y = -(y - z) := by abel
  rw [h1, h2, inner_sub_left, inner_neg_right, inner_neg_right, inner_smul_left,
    conj_trivial] at hvi
  have hmul : α * ⟪g, y - z⟫ ≤ α * ((1 / α) * ⟪x - y, y - z⟫) := by
    rw [← mul_assoc, mul_one_div_cancel hα.ne', one_mul]
    linarith
  exact le_of_mul_le_mul_left hmul hα

/-- **Gafni–Bertsekas stepsize scaling bound.** For any nonempty complete convex subset `P`, any
`x : E`, any vector `g : E`, and any `α > 0`, the unit-stepsize projected step norm is bounded by
`max 1 α⁻¹` times the `α`-scaled projected step norm. -/
theorem norm_sub_hilbertProjection_le_max_inv {P : Set E} (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (x g : E) {α : ℝ} (hα : 0 < α) :
    ‖x - GameTheory.hilbertProjection P hne hcomp hconv (x - g)‖ ≤
      max 1 α⁻¹ * ‖x - GameTheory.hilbertProjection P hne hcomp hconv (x - α • g)‖ := by
  let p₁ := GameTheory.hilbertProjection P hne hcomp hconv (x - g)
  let pα := GameTheory.hilbertProjection P hne hcomp hconv (x - α • g)
  let u := x - p₁
  let v := x - pα
  have hvi₁ : ⟪u - g, u - v⟫ ≤ 0 := by
    have h := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - g)
      (GameTheory.hilbertProjection_mem P hne hcomp hconv (x - α • g))
    have h1 : (x - g) - p₁ = u - g := by simp only [u, p₁]; abel
    have h2 : pα - p₁ = u - v := by simp only [u, v, p₁, pα]; abel
    rwa [h1, h2] at h
  have hviα : ⟪v - α • g, -(u - v)⟫ ≤ 0 := by
    have h := GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv (x - α • g)
      (GameTheory.hilbertProjection_mem P hne hcomp hconv (x - g))
    have h1 : (x - α • g) - pα = v - α • g := by simp only [v, pα]; abel
    have h2 : p₁ - pα = -(u - v) := by simp only [u, v, p₁, pα]; abel
    rwa [h1, h2] at h
  have hg₁ : ⟪u, u - v⟫ ≤ ⟪g, u - v⟫ := by
    rw [inner_sub_left] at hvi₁; linarith
  have hgα : α * ⟪g, u - v⟫ ≤ ⟪v, u - v⟫ := by
    rw [inner_neg_right, inner_sub_left, inner_smul_left] at hviα
    simp only [conj_trivial] at hviα
    linarith
  have hcomb : ⟪u, u - v⟫ ≤ α⁻¹ * ⟪v, u - v⟫ := by
    have hmul : α * ⟪u, u - v⟫ ≤ α * (α⁻¹ * ⟪v, u - v⟫) := by
      rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
      exact (mul_le_mul_of_nonneg_left hg₁ hα.le).trans hgα
    exact le_of_mul_le_mul_left hmul hα
  have hquad : (α⁻¹ * ‖v‖ - ‖u‖) * (‖v‖ - ‖u‖) ≤ 0 := by
    have hu : ⟪u, u - v⟫ = ‖u‖ ^ 2 - ⟪u, v⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
    have hv : ⟪v, u - v⟫ = ⟪u, v⟫ - ‖v‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [hu, hv] at hcomb
    have hcs : ⟪u, v⟫ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    nlinarith [mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 1 + α⁻¹)]
  change ‖u‖ ≤ max 1 α⁻¹ * ‖v‖
  by_contra hlt
  push Not at hlt
  have h1 : α⁻¹ * ‖v‖ < ‖u‖ :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 α⁻¹) (norm_nonneg v)).trans_lt hlt
  have h2 : ‖v‖ < ‖u‖ := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left 1 α⁻¹) (norm_nonneg v)).trans_lt hlt
  nlinarith [mul_pos_of_neg_of_neg (sub_neg.mpr h1) (sub_neg.mpr h2)]

end StepsizeScaling

/-! ### Feasibility and sufficient decrease -/

section Descent

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Exact quadratic expansion for `Optimization.leastSquaresObj`. -/
private lemma leastSquaresObj_sub_eq (A : E →L[ℝ] F) (b : F) (u v : E) :
    leastSquaresObj A b u - leastSquaresObj A b v =
      ⟪TauCeti.leastSquaresGrad A b v, u - v⟫ + (1 / 2 : ℝ) * ‖A (u - v)‖ ^ 2 := by
  simp only [leastSquaresObj_apply]
  have hdiff : A u - b = (A v - b) + A (u - v) := by
    simp only [map_sub]; abel
  rw [hdiff, norm_add_sq_real, ← TauCeti.inner_leastSquaresGrad A b v (u - v)]
  ring

/-- Every projected gradient step lands in the constraint set `P`. -/
theorem polyhedralLeastSquaresProjGradStep_mem (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x : E) :
    polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x ∈ P :=
  GameTheory.hilbertProjection_mem P hne hcomp hconv _

/-- If `x₀ ∈ P`, then every iterate of projected gradient descent remains in `P`. -/
theorem polyhedralLeastSquaresProjGradIter_mem_of_mem (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) {x₀ : E}
    (hx₀ : x₀ ∈ P) (k : ℕ) :
    polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k ∈ P := by
  induction k with
  | zero => exact hx₀
  | succ k _ =>
    rw [polyhedralLeastSquaresProjGradIter_succ]
    exact polyhedralLeastSquaresProjGradStep_mem A b hne hcomp hconv α _

/-- Every positive-index iterate of projected gradient descent belongs to `P`, regardless of
whether the initial point `x₀` lies in `P`. -/
theorem polyhedralLeastSquaresProjGradIter_mem_of_pos (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) (α : ℝ) (x₀ : E) {k : ℕ}
    (hk : 0 < k) :
    polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k ∈ P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [polyhedralLeastSquaresProjGradIter_succ]
  exact polyhedralLeastSquaresProjGradStep_mem A b hne hcomp hconv α _

/-- **Sufficient decrease lemma for projected gradient descent.** For any nonempty complete convex
set `P`, any `x ∈ P`, and any stepsize `α > 0`, the projected gradient step
`y = polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x` satisfies
`f(y) + (1 / α - ‖A‖ ^ 2 / 2) * ‖y - x‖ ^ 2 ≤ f(x)`. -/
theorem polyhedralLeastSquaresObj_step_le (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) {α : ℝ} (hα : 0 < α)
    {x : E} (hx : x ∈ P) :
    leastSquaresObj A b
        (polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x) +
      (1 / α - ‖A‖ ^ 2 / 2) *
        ‖polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x - x‖ ^ 2 ≤
      leastSquaresObj A b x := by
  let y := polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x
  let g := TauCeti.leastSquaresGrad A b x
  have hgrad_le : ⟪g, y - x⟫ ≤ -(1 / α) * ‖y - x‖ ^ 2 := by
    have hvi := inner_sub_hilbertProjection_smul_le hne hcomp hconv hα (x := x) (g := g) hx
    have hneg : ⟪x - y, y - x⟫ = -‖y - x‖ ^ 2 := by
      rw [show x - y = -(y - x) by abel, inner_neg_left, real_inner_self_eq_norm_sq]
    change ⟪g, y - x⟫ ≤ (1 / α) * ⟪x - y, y - x⟫ at hvi
    rw [hneg] at hvi
    linarith
  have hquad : leastSquaresObj A b y - leastSquaresObj A b x ≤
      ⟪g, y - x⟫ + (1 / 2 : ℝ) * ‖A‖ ^ 2 * ‖y - x‖ ^ 2 := by
    rw [leastSquaresObj_sub_eq A b y x]
    have hop : ‖A (y - x)‖ ^ 2 ≤ (‖A‖ * ‖y - x‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm (y - x)) 2
    nlinarith [sq_nonneg ‖A (y - x)‖]
  change leastSquaresObj A b y + (1 / α - ‖A‖ ^ 2 / 2) * ‖y - x‖ ^ 2 ≤
    leastSquaresObj A b x
  linarith

/-- Monotone objective decrease of a single projected gradient step when `0 < α` and
`α * ‖A‖ ^ 2 ≤ 2`. -/
theorem polyhedralLeastSquaresObj_step_le_self (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α * ‖A‖ ^ 2 ≤ 2) {x : E} (hx : x ∈ P) :
    leastSquaresObj A b
        (polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x) ≤
      leastSquaresObj A b x := by
  have hdesc := polyhedralLeastSquaresObj_step_le A b hne hcomp hconv hα_pos hx
  have hcoef : 0 ≤ 1 / α - ‖A‖ ^ 2 / 2 := by
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num) hα_pos]
    linarith
  nlinarith [sq_nonneg ‖polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x - x‖]

/-- Monotone non-increasing property of objective values along projected gradient descent when
`0 < α`, `α * ‖A‖ ^ 2 ≤ 2`, and `x₀ ∈ P`. -/
theorem polyhedralLeastSquaresObj_iter_antitone (A : E →L[ℝ] F) (b : F) {P : Set E}
    (hne : P.Nonempty) (hcomp : IsComplete P) (hconv : Convex ℝ P) {α : ℝ} (hα_pos : 0 < α)
    (hα_le : α * ‖A‖ ^ 2 ≤ 2) {x₀ : E} (hx₀ : x₀ ∈ P) :
    Antitone (fun k ↦ leastSquaresObj A b
      (polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [polyhedralLeastSquaresProjGradIter_succ]
    exact polyhedralLeastSquaresObj_step_le_self A b hne hcomp hconv hα_pos hα_le
      (polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ k)

end Descent

/-! ### Luo–Tseng quadratic cost-to-go bound and linear convergence -/

private lemma one_div_sub_half_sq_pos {α L : ℝ} (hα_pos : 0 < α) (hα_lt : α * L < 2) :
    0 < 1 / α - L / 2 := by
  rw [sub_pos, div_lt_div_iff₀ (by norm_num) hα_pos]
  linarith

private lemma sub_leastSquaresObj_nonneg_of_mem_optSet {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A : E →L[ℝ] F}
    {b : F} {P : Set E} {x xBar : E} (hx : x ∈ P)
    (hxBar : xBar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P) :
    0 ≤ leastSquaresObj A b x - leastSquaresObj A b xBar := by
  simp only [leastSquaresObj_apply]
  linarith [hxBar.2 x hx]

section LinearConvergence

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Luo–Tseng quadratic cost-to-go error bound.** For convex quadratic least squares over a
convex polyhedron `P` with nonempty optimal set and constant stepsize `0 < α`, the post-step
suboptimality `f(step x) - f(x^*)` is bounded by a global constant multiple of the squared step
norm `‖step x - x‖ ^ 2`. -/
theorem exists_polyhedralLeastSquares_costToGo_bound {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (hopt : (TauCeti.polyhedralLeastSquaresOptSet A b P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) :
    ∃ μ > 0, ∀ x ∈ P, ∀ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P,
      leastSquaresObj A b
          (polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x) -
        leastSquaresObj A b xStar ≤
        μ * ‖polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x - x‖ ^ 2 := by
  -- Step 1: Obtain the Wang–Lin projected-gradient error bound and define `μ > 0`.
  obtain ⟨κ, hκ_pos, hκ⟩ := TauCeti.exists_polyhedral_projected_grad_error_bound hP hopt
  let c : ℝ := 1 + κ * max 1 α⁻¹
  let μ : ℝ := (1 / α + ‖A‖ ^ 2) * c
  have hmax_pos : 0 < max 1 α⁻¹ := lt_of_lt_of_le zero_lt_one (le_max_left 1 α⁻¹)
  have hc_pos : 0 < c := add_pos zero_lt_one (mul_pos hκ_pos hmax_pos)
  have hμ_pos : 0 < μ := mul_pos (by positivity) hc_pos
  refine ⟨μ, hμ_pos, fun x hxP xStar hxStar ↦ ?_⟩
  -- Step 2: Project `x` onto the optimal set `XOpt` and expand `f(y) - f(xBar)`.
  let XOpt := TauCeti.polyhedralLeastSquaresOptSet A b P
  let hOptComp : IsComplete XOpt :=
    (TauCeti.isClosed_polyhedralLeastSquaresOptSet hP.isClosed).isComplete
  let hOptConv : Convex ℝ XOpt := TauCeti.convex_polyhedralLeastSquaresOptSet hP.convex
  let xBar := GameTheory.hilbertProjection XOpt hopt hOptComp hOptConv x
  have hxBar_opt : xBar ∈ XOpt := GameTheory.hilbertProjection_mem XOpt hopt hOptComp hOptConv x
  have hAx_eq : A xBar = A xStar :=
    TauCeti.map_eq_of_mem_polyhedralLeastSquaresOptSet hP.convex hxBar_opt hxStar
  have hf_eq : leastSquaresObj A b xBar = leastSquaresObj A b xStar := by
    simp only [leastSquaresObj_apply, hAx_eq]
  rw [← hf_eq]
  let y := polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x
  let g := TauCeti.leastSquaresGrad A b x
  have hobj_le : leastSquaresObj A b y - leastSquaresObj A b xBar ≤
      ⟪TauCeti.leastSquaresGrad A b y, y - xBar⟫ := by
    have hexp := leastSquaresObj_sub_eq A b xBar y
    rw [show xBar - y = -(y - xBar) by abel, inner_neg_right] at hexp
    nlinarith [sq_nonneg ‖A (-(y - xBar))‖]
  -- Step 3: Bound `⟪g, y - xBar⟫` via the projection VI and `⟪∇f(y) - g, y - xBar⟫` via `‖A‖ ^ 2`.
  have hgx_le : ⟪g, y - xBar⟫ ≤ (1 / α) * (‖y - x‖ * ‖y - xBar‖) := by
    have hvi := inner_sub_hilbertProjection_smul_le hne hcomp hconv hα_pos
      (x := x) (g := g) hxBar_opt.1
    have hcs : ⟪x - y, y - xBar⟫ ≤ ‖y - x‖ * ‖y - xBar‖ := by
      simpa [norm_sub_rev] using real_inner_le_norm (x - y) (y - xBar)
    exact hvi.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  have hgy_le :
      ⟪TauCeti.leastSquaresGrad A b y - g, y - xBar⟫ ≤ ‖A‖ ^ 2 * (‖y - x‖ * ‖y - xBar‖) := by
    have hsub : TauCeti.leastSquaresGrad A b y - g = A.adjoint (A (y - x)) := by
      simp only [g, TauCeti.leastSquaresGrad_apply, ← map_sub, sub_sub_sub_cancel_right]
    rw [hsub, ContinuousLinearMap.adjoint_inner_left]
    calc ⟪A (y - x), A (y - xBar)⟫ ≤ ‖A (y - x)‖ * ‖A (y - xBar)‖ := real_inner_le_norm _ _
      _ ≤ (‖A‖ * ‖y - x‖) * (‖A‖ * ‖y - xBar‖) :=
          mul_le_mul (A.le_opNorm _) (A.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = ‖A‖ ^ 2 * (‖y - x‖ * ‖y - xBar‖) := by ring
  -- Step 4: Combine Wang–Lin and Gafni–Bertsekas scaling to bound `‖y - xBar‖ ≤ c * ‖y - x‖`.
  have hdist_xBar : ‖y - xBar‖ ≤ c * ‖y - x‖ := by
    have hstep_scale : ‖x - GameTheory.hilbertProjection P
        (Set.Nonempty.mono (TauCeti.polyhedralLeastSquaresOptSet_subset A b P) hopt)
        hP.isClosed.isComplete hP.convex (x - g)‖ ≤
        max 1 α⁻¹ * ‖y - x‖ := by
      rw [norm_sub_rev y x]
      exact norm_sub_hilbertProjection_le_max_inv hne hcomp hconv x g hα_pos
    have htri : ‖y - xBar‖ ≤ ‖y - x‖ + ‖x - xBar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (y - x) (x - xBar)
    have herr : ‖x - xBar‖ ≤ κ * (max 1 α⁻¹ * ‖y - x‖) :=
      (hκ x hxP).trans (mul_le_mul_of_nonneg_left hstep_scale hκ_pos.le)
    calc ‖y - xBar‖ ≤ ‖y - x‖ + κ * (max 1 α⁻¹ * ‖y - x‖) := by linarith
      _ = c * ‖y - x‖ := by simp only [c]; ring
  have hinner_split : ⟪TauCeti.leastSquaresGrad A b y, y - xBar⟫ =
      ⟪g, y - xBar⟫ + ⟪TauCeti.leastSquaresGrad A b y - g, y - xBar⟫ := by
    rw [← inner_add_left]; congr 1; abel
  calc leastSquaresObj A b y - leastSquaresObj A b xBar
      ≤ ⟪g, y - xBar⟫ + ⟪TauCeti.leastSquaresGrad A b y - g, y - xBar⟫ := by
          linarith [hobj_le, hinner_split]
    _ ≤ (1 / α + ‖A‖ ^ 2) * (‖y - x‖ * ‖y - xBar‖) := by linarith [hgx_le, hgy_le]
    _ ≤ (1 / α + ‖A‖ ^ 2) * (‖y - x‖ * (c * ‖y - x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hdist_xBar (norm_nonneg _)) (by positivity)
    _ = μ * ‖y - x‖ ^ 2 := by simp only [μ]; ring

/-- **Q-linear convergence of objective values.** Under the Luo–Tseng stepsize condition
`0 < α` and `α * ‖A‖ ^ 2 < 2`, there exists a uniform contraction factor `q ∈ [0, 1)` such that
`f(x_k) - f(x^*) ≤ q ^ k * (f(x₀) - f(x^*))` for all `x₀ ∈ P`, `x^* ∈ X^*`, and `k : ℕ`. -/
theorem exists_polyhedralLeastSquares_qlinear_obj {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (hopt : (TauCeti.polyhedralLeastSquaresOptSet A b P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖A‖ ^ 2 < 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
      ∀ x₀ ∈ P, ∀ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P, ∀ k : ℕ,
        leastSquaresObj A b
            (polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k) -
          leastSquaresObj A b xStar ≤
          q ^ k * (leastSquaresObj A b x₀ - leastSquaresObj A b xStar) := by
  obtain ⟨μ, hμ_pos, hμ⟩ :=
    exists_polyhedralLeastSquares_costToGo_bound hP hne hcomp hconv hopt hα_pos
  let η : ℝ := 1 / α - ‖A‖ ^ 2 / 2
  have hη_pos : 0 < η := one_div_sub_half_sq_pos hα_pos hα_lt
  let q : ℝ := μ / (μ + η)
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt_one : q < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨q, hq_nonneg, hq_lt_one, fun x₀ hx₀ xStar hxStar k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    let xk := polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k
    have hxk_mem : xk ∈ P :=
      polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ k
    let xk1 := polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α xk
    have hdesc := polyhedralLeastSquaresObj_step_le A b hne hcomp hconv hα_pos hxk_mem
    have hctg := hμ xk hxk_mem xStar hxStar
    have honly : leastSquaresObj A b xk1 - leastSquaresObj A b xStar ≤
        q * (leastSquaresObj A b xk - leastSquaresObj A b xStar) := by
      have hdesc' : leastSquaresObj A b xk1 + η * ‖xk1 - xk‖ ^ 2 ≤ leastSquaresObj A b xk := hdesc
      have hmul : (μ + η) * (leastSquaresObj A b xk1 - leastSquaresObj A b xStar) ≤
          (μ + η) * (q * (leastSquaresObj A b xk - leastSquaresObj A b xStar)) := by
        have hqeq : (μ + η) * (q * (leastSquaresObj A b xk - leastSquaresObj A b xStar)) =
            μ * (leastSquaresObj A b xk - leastSquaresObj A b xStar) := by
          simp only [q]
          field_simp [(by positivity : μ + η ≠ 0)]
        rw [hqeq]
        nlinarith [sq_nonneg ‖xk1 - xk‖, hdesc', hctg]
      exact le_of_mul_le_mul_left hmul (by positivity)
    rw [polyhedralLeastSquaresProjGradIter_succ, pow_succ', mul_assoc]
    exact honly.trans (mul_le_mul_of_nonneg_left ih hq_nonneg)

/-- R-linear convergence of iterates when the initial point `x₀` already lies in `P`. -/
private theorem exists_mem_polyhedralLeastSquaresOptSet_rlinear_of_mem {A : E →L[ℝ] F} {b : F}
    {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (hopt : (TauCeti.polyhedralLeastSquaresOptSet A b P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖A‖ ^ 2 < 2) {x₀ : E} (hx₀ : x₀ ∈ P) :
    ∃ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P,
      ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        ‖polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k - xStar‖ ≤ C * r ^ k := by
  -- Step 1: Extract objective Q-linear rate and define step-decay constants `M ≥ 0`, `r ∈ (0, 1)`.
  obtain ⟨q₀, hq₀_nonneg, hq₀_lt, hq₀⟩ :=
    exists_polyhedralLeastSquares_qlinear_obj hP hne hcomp hconv hopt hα_pos hα_lt
  let q : ℝ := max (1 / 4 : ℝ) q₀
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_lt : q < 1 := max_lt (by norm_num) hq₀_lt
  let η : ℝ := 1 / α - ‖A‖ ^ 2 / 2
  have hη_pos : 0 < η := one_div_sub_half_sq_pos hα_pos hα_lt
  obtain ⟨xBar, hxBar_opt⟩ := hopt
  let x : ℕ → E := polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀
  have hΔ₀_nonneg : 0 ≤ leastSquaresObj A b x₀ - leastSquaresObj A b xBar :=
    sub_leastSquaresObj_nonneg_of_mem_optSet hx₀ hxBar_opt
  let M : ℝ := Real.sqrt ((leastSquaresObj A b x₀ - leastSquaresObj A b xBar) / η)
  let r : ℝ := Real.sqrt q
  have hM_nonneg : 0 ≤ M := Real.sqrt_nonneg _
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hq_pos
  have hr_lt : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq_lt)
  -- Step 2: Deduce geometric step-norm decay `‖x (k + 1) - x k‖ ≤ M * r ^ k`.
  have hstep : ∀ k : ℕ, ‖x (k + 1) - x k‖ ≤ M * r ^ k := fun k ↦ by
    have hxk_mem : x k ∈ P :=
      polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ k
    have hxk1_mem : x (k + 1) ∈ P :=
      polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ (k + 1)
    have hΔk1_nonneg : 0 ≤ leastSquaresObj A b (x (k + 1)) - leastSquaresObj A b xBar :=
      sub_leastSquaresObj_nonneg_of_mem_optSet hxk1_mem hxBar_opt
    have hdesc : leastSquaresObj A b (x (k + 1)) + η * ‖x (k + 1) - x k‖ ^ 2 ≤
        leastSquaresObj A b (x k) := by
      simpa only [x, polyhedralLeastSquaresProjGradIter_succ, η] using
        polyhedralLeastSquaresObj_step_le A b hne hcomp hconv hα_pos hxk_mem
    have hq_bound : leastSquaresObj A b (x k) - leastSquaresObj A b xBar ≤
        q ^ k * (leastSquaresObj A b x₀ - leastSquaresObj A b xBar) :=
      (hq₀ x₀ hx₀ xBar hxBar_opt k).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀_nonneg (le_max_right _ _) k) hΔ₀_nonneg)
    have hsq : ‖x (k + 1) - x k‖ ^ 2 ≤ (M * r ^ k) ^ 2 := by
      have h1 : η * ‖x (k + 1) - x k‖ ^ 2 ≤
          q ^ k * (leastSquaresObj A b x₀ - leastSquaresObj A b xBar) := by
        linarith [hdesc, hq_bound, hΔk1_nonneg]
      have h2 : ‖x (k + 1) - x k‖ ^ 2 ≤
          ((leastSquaresObj A b x₀ - leastSquaresObj A b xBar) / η) * q ^ k := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη_pos, mul_comm _ η, mul_comm _ (q ^ k)]
        exact h1
      have hMr : (M * r ^ k) ^ 2 =
          ((leastSquaresObj A b x₀ - leastSquaresObj A b xBar) / η) * q ^ k := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
          Real.sq_sqrt (div_nonneg hΔ₀_nonneg hη_pos.le), Real.sq_sqrt hq_pos.le]
      exact h2.trans_eq hMr.symm
    have hsqrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg hM_nonneg (pow_nonneg hr_pos.le k))] at hsqrt
  -- Step 3: Pass to the Cauchy limit `xStar` via Mathlib geometric Cauchy convergence.
  have hdist : ∀ k : ℕ, dist (x k) (x (k + 1)) ≤ M * r ^ k := fun k ↦ by
    simpa [dist_eq_norm, norm_sub_rev] using hstep k
  obtain ⟨xStar, hxStar_lim⟩ :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric r M hr_lt hdist)
  have hxStar_mem_P : xStar ∈ P :=
    hP.isClosed.mem_of_tendsto hxStar_lim
      (Eventually.of_forall fun k ↦
        polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ k)
  have hxStar_opt : xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P := by
    refine ⟨hxStar_mem_P, fun y hyP ↦ ?_⟩
    have hf_lim1 : Tendsto (fun k ↦ leastSquaresObj A b (x k)) atTop
        (nhds (leastSquaresObj A b xStar)) :=
      ((continuous_leastSquaresObj A b).tendsto xStar).comp hxStar_lim
    have hq_lim : Tendsto (fun k : ℕ ↦
        q₀ ^ k * (leastSquaresObj A b x₀ - leastSquaresObj A b xBar)) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq₀_nonneg hq₀_lt).mul_const _
    have hf_lim2 : Tendsto (fun k ↦ leastSquaresObj A b (x k)) atTop
        (nhds (leastSquaresObj A b xBar)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hq_lim
      have hxk_mem : x k ∈ P :=
        polyhedralLeastSquaresProjGradIter_mem_of_mem A b hne hcomp hconv α hx₀ k
      rw [Real.norm_of_nonneg (sub_leastSquaresObj_nonneg_of_mem_optSet hxk_mem hxBar_opt)]
      exact hq₀ x₀ hx₀ xBar hxBar_opt k
    have hf_eq : leastSquaresObj A b xStar = leastSquaresObj A b xBar :=
      tendsto_nhds_unique hf_lim1 hf_lim2
    simp only [leastSquaresObj_apply] at hf_eq
    linarith [hxBar_opt.2 y hyP]
  -- Step 4: Conclude geometric tail convergence to `xStar`.
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt
  refine ⟨xStar, hxStar_opt, M / (1 - r) + 1,
    add_pos_of_nonneg_of_pos (div_nonneg hM_nonneg h1mr.le) zero_lt_one,
    r, ⟨hr_pos, hr_lt⟩, fun k ↦ ?_⟩
  have htail : ‖x k - xStar‖ ≤ (M / (1 - r)) * r ^ k := by
    simpa [dist_eq_norm, div_mul_eq_mul_div] using
      dist_le_of_le_geometric_of_tendsto r M hr_lt hdist hxStar_lim k
  exact htail.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le k))

/-- **R-linear convergence of polyhedral projected gradient descent.** For convex quadratic least
squares over a convex polyhedron `P` with nonempty optimal set, constant stepsize
`0 < α < 2 / ‖A‖ ^ 2`, and any initial point `x₀ : E`, the iterates converge R-linearly to an
optimal point `xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P`. -/
theorem exists_mem_polyhedralLeastSquaresOptSet_rlinear {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (hopt : (TauCeti.polyhedralLeastSquaresOptSet A b P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖A‖ ^ 2 < 2) (x₀ : E) :
    ∃ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P,
      ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
        ‖polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀ k - xStar‖ ≤ C * r ^ k := by
  let x₁ := polyhedralLeastSquaresProjGradStep A b P hne hcomp hconv α x₀
  have hx₁ : x₁ ∈ P := polyhedralLeastSquaresProjGradStep_mem A b hne hcomp hconv α x₀
  obtain ⟨xStar, hxStar, C₁, _, r, ⟨hr_pos, hr_lt⟩, hbound⟩ :=
    exists_mem_polyhedralLeastSquaresOptSet_rlinear_of_mem hP hne hcomp hconv hopt hα_pos hα_lt hx₁
  let C : ℝ := max (‖x₀ - xStar‖ + 1) (C₁ / r)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨xStar, hxStar, C, hC_pos, r, ⟨hr_pos, hr_lt⟩, fun k ↦ ?_⟩
  cases k with
  | zero =>
    simp only [polyhedralLeastSquaresProjGradIter_zero, pow_zero, mul_one]
    exact le_trans (by linarith) (le_max_left _ _)
  | succ m =>
    rw [polyhedralLeastSquaresProjGradIter_succ_apply]
    calc ‖polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₁ m - xStar‖
        ≤ C₁ * r ^ m := hbound m
      _ = (C₁ / r) * r ^ (m + 1) := by rw [pow_succ']; field_simp [hr_pos.ne']
      _ ≤ C * r ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_pos.le (m + 1))

/-- **Convergence of polyhedral projected gradient descent.** Under the hypotheses of
`PaperLib.Optimization.exists_mem_polyhedralLeastSquaresOptSet_rlinear`, the sequence of iterates
converges to a minimizer in `TauCeti.polyhedralLeastSquaresOptSet A b P`. -/
theorem exists_mem_polyhedralLeastSquaresOptSet_tendsto {A : E →L[ℝ] F} {b : F} {P : Set E}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) (hcomp : IsComplete P)
    (hconv : Convex ℝ P) (hopt : (TauCeti.polyhedralLeastSquaresOptSet A b P).Nonempty)
    {α : ℝ} (hα_pos : 0 < α) (hα_lt : α * ‖A‖ ^ 2 < 2) (x₀ : E) :
    ∃ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A b P,
      Tendsto (polyhedralLeastSquaresProjGradIter A b P hne hcomp hconv α x₀)
        atTop (nhds xStar) := by
  obtain ⟨xStar, hxStar, C, _, r, ⟨hr_pos, hr_lt⟩, hbound⟩ :=
    exists_mem_polyhedralLeastSquaresOptSet_rlinear hP hne hcomp hconv hopt hα_pos hα_lt x₀
  refine ⟨xStar, hxStar, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun k : ℕ ↦ C * r ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

end LinearConvergence

/-! ### Non-degenerate and stepsize-threshold witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma norm_proj_zero_finTwo :
    ‖(EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact PiLp.norm_apply_le x 0
  · have h := (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).le_opNorm
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    simpa [EuclideanSpace.proj, PiLp.norm_single] using h

private lemma adjoint_proj_zero_finTwo_apply (t : ℝ) :
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).adjoint t =
      t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
    EuclideanSpace.inner_single_left]
  simp [EuclideanSpace.proj, mul_comm]

-- Non-degenerate witness on the nonnegative orthant of `ℝ²` with rank-deficient operator
-- `A = EuclideanSpace.proj 0` (`‖A‖ = 1`), `b = 0`, and stepsize `α = 1`, showing R-linear
-- convergence despite non-unique minimizers `0` and `(0, 1)`.
private theorem exists_orthant_rankDeficient_rlinear_witness :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.Ici 0
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hP : TauCeti.IsConvexPolyhedron P := by
      have heq : P = {x : EuclideanSpace ℝ (Fin 2) |
          ∀ i : Fin 2, ⟪-(EuclideanSpace.single i (1 : ℝ)), x⟫ ≤ 0} := by
        ext x
        simp only [P, Set.mem_Ici, Set.mem_ofPred_eq, inner_neg_left,
          EuclideanSpace.inner_single_left, one_mul, conj_trivial, neg_nonpos]
        exact ⟨fun h i ↦ h i, fun h i ↦ h i⟩
      rw [heq]
      exact TauCeti.isConvexPolyhedron_halfspaceInter _ _
    have hne : P.Nonempty := ⟨0, show (0 : EuclideanSpace ℝ (Fin 2)) ≤ 0 from le_rfl⟩
    have hcomp : IsComplete P := hP.isClosed.isComplete
    have hconv : Convex ℝ P := hP.convex
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.polyhedralLeastSquaresOptSet A 0 P ∧
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ TauCeti.polyhedralLeastSquaresOptSet A 0 P ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        ∃ xStar ∈ TauCeti.polyhedralLeastSquaresOptSet A 0 P,
          ∃ C > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ,
            ‖polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv 1 x₀ k - xStar‖ ≤
              C * r ^ k := by
  intro P A hP hne hcomp hconv
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈ TauCeti.polyhedralLeastSquaresOptSet A 0 P :=
    ⟨show (0 : EuclideanSpace ℝ (Fin 2)) ≤ 0 from le_rfl, fun _ _ ↦ by simp [A, sq_nonneg]⟩
  have he1_opt :
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ TauCeti.polyhedralLeastSquaresOptSet A 0 P := by
    refine ⟨fun i ↦ ?_, fun _ _ ↦ by simp [A, EuclideanSpace.proj, sq_nonneg]⟩
    fin_cases i <;> simp [EuclideanSpace.single]
  have hα_lt : (1 : ℝ) * ‖A‖ ^ 2 < 2 := by
    rw [show ‖A‖ = 1 from norm_proj_zero_finTwo]; norm_num
  exact ⟨h0_opt, he1_opt, fun x₀ ↦
    exists_mem_polyhedralLeastSquaresOptSet_rlinear hP hne hcomp hconv ⟨0, h0_opt⟩ zero_lt_one
      hα_lt x₀⟩

/-- **Sharpness witness for the stepsize threshold `α < 2 / ‖A‖ ^ 2`.** On
`P = Set.univ` in `EuclideanSpace ℝ (Fin 2)` with `A = EuclideanSpace.proj 0` (`‖A‖ = 1`, so
`2 / ‖A‖ ^ 2 = 2`), `b = 0`, and initial point `x₀ = EuclideanSpace.single 0 1`, for every
stepsize `α > 2` the projected gradient iterates diverge in norm to `+∞` and fail to converge to
any limit in `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_tendsto_projGradIter_of_two_lt_step {α : ℝ} (hα : 2 < α) :
    let P : Set (EuclideanSpace ℝ (Fin 2)) := Set.univ
    let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have hne : P.Nonempty := Set.univ_nonempty
    have hcomp : IsComplete P := isClosed_univ.isComplete
    have hconv : Convex ℝ P := convex_univ
    (∀ k : ℕ, polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k =
        ((1 - α) ^ k) • x₀) ∧
      Tendsto (fun k ↦ ‖polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k‖)
        atTop atTop ∧
      ¬ ∃ xStar : EuclideanSpace ℝ (Fin 2),
        Tendsto (polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀)
          atTop (nhds xStar) := by
  intro P A x₀ hne hcomp hconv
  have hiter : ∀ k : ℕ, polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k =
      ((1 - α) ^ k) • x₀ := by
    intro k
    induction k with
    | zero => simp [polyhedralLeastSquaresProjGradIter_zero]
    | succ k ih =>
      rw [polyhedralLeastSquaresProjGradIter_succ, ih, polyhedralLeastSquaresProjGradStep_def,
        TauCeti.leastSquaresGrad_apply,
        GameTheory.hilbertProjection_eq_self hne hcomp hconv (Set.mem_univ _)]
      have hAx : A (((1 - α) ^ k) • x₀) - 0 = (1 - α) ^ k := by
        simp [A, x₀, EuclideanSpace.proj]
      rw [hAx, adjoint_proj_zero_finTwo_apply, ← one_smul ℝ (((1 - α) ^ k) • x₀), smul_smul,
        smul_smul, ← sub_smul, pow_succ']
      congr 1
      ring
  have hnorm_eq : ∀ k : ℕ,
      ‖polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k‖ = (α - 1) ^ k := by
    intro k
    rw [hiter k, norm_smul, show ‖x₀‖ = 1 by simp [x₀, PiLp.norm_single], mul_one,
      Real.norm_eq_abs, abs_pow, abs_of_neg (by linarith : 1 - α < 0), neg_sub]
  have hdiv : Tendsto (fun k ↦ ‖polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k‖)
      atTop atTop := by
    simp_rw [hnorm_eq]
    exact tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < α - 1)
  refine ⟨hiter, hdiv, ?_⟩
  rintro ⟨xStar, hlim⟩
  have hlim_norm :
      Tendsto (fun k ↦ ‖polyhedralLeastSquaresProjGradIter A 0 P hne hcomp hconv α x₀ k‖)
        atTop (nhds ‖xStar‖) :=
    hlim.norm
  exact not_tendsto_atTop_of_tendsto_nhds hlim_norm hdiv

end Witnesses

end PaperLib.Optimization
