/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Everett's Generalized Lagrange Multiplier Theorem

This module develops Everett's generalized Lagrange multiplier theory for unconstrained
penalized minimization of a real-valued objective `c : α → ℝ` against a scalar resource or
constraint penalty `p : α → ℝ` over an arbitrary decision space `α : Type*`, without requiring
convexity, differentiability, or topological structure on `α`.

Given a multiplier `μ : ℝ`, an element `x : α` is a *Lagrangian minimizer*
(`PaperLib.Optimization.IsLagrangianMinimizer c p μ x`) when `x` globally minimizes the penalized
Lagrangian `y ↦ c y + μ * p y` over `α`. Comparing minimizers `m` and `n` associated with
multipliers `μ` and `ν` yields Everett's sandwiched difference inequality, monotonicity of the
multiplier-penalty pairing, and global constrained optimality over equality level sets
`{y : α | p y = b}` (for arbitrary `μ : ℝ`) and inequality sublevel sets `{y : α | p y ≤ b}`
(for `μ ≥ 0` under complementary slackness `μ * (p m - b) = 0`).

## Main definitions

* `PaperLib.Optimization.IsLagrangianMinimizer`: global Lagrangian minimizer predicate
  `∀ y : α, c x + μ * p x ≤ c y + μ * p y`, together with its API lemmas
  `PaperLib.Optimization.isLagrangianMinimizer_def`,
  `PaperLib.Optimization.IsLagrangianMinimizer.le`,
  `PaperLib.Optimization.isLagrangianMinimizer_zero_iff`,
  `PaperLib.Optimization.isLagrangianMinimizer_congr`,
  `PaperLib.Optimization.isLagrangianMinimizer_add_const`, and
  `PaperLib.Optimization.isLagrangianMinimizer_smul_pos`.

## Main results

* **Sandwiched inequality and monotonicity**:
  `PaperLib.Optimization.everett_sandwiched_inequality`,
  `PaperLib.Optimization.everett_penalty_monotone`,
  `PaperLib.Optimization.everett_penalty_antitone_of_lt`,
  `PaperLib.Optimization.everett_penalty_gt_imp_le`,
  `PaperLib.Optimization.everett_penalty_lt_imp_ge`,
  `PaperLib.Optimization.everett_cost_monotone_of_penalty_le`.
* **Weak duality and constrained optimality**:
  `PaperLib.Optimization.everett_weak_duality_eq`,
  `PaperLib.Optimization.everett_weak_duality_le`,
  `PaperLib.Optimization.everett_constrained_optimal_of_eq`,
  `PaperLib.Optimization.everett_constrained_optimal_of_le`,
  `PaperLib.Optimization.everett_constrained_optimal_of_ge`,
  `PaperLib.Optimization.everett_penalty_le_of_eq_zero_feasible`,
  `PaperLib.Optimization.everett_cost_le_of_eq_zero_feasible`.
* **Quadratic witness and hypothesis sharpness**:
  `PaperLib.Optimization.quadWitness_isLagrangianMinimizer`,
  `PaperLib.Optimization.quadWitness_unique_minimizer`,
  `PaperLib.Optimization.quadWitness_constrained_optimal`,
  `PaperLib.Optimization.quadWitness_ineq_constrained_optimal`,
  `PaperLib.Optimization.quadWitness_complementary_slackness_sharp`,
  `PaperLib.Optimization.quadWitness_multiplier_sign_sharp`.

## References

* H. Everett, *Generalized Lagrange Multiplier Method for Solving Problems of Optimum Allocation of
  Resources*, Operations Research 11 (1963), 399–417. DOI: `10.1287/opre.11.3.399`.
* A. M. Geoffrion, *Lagrangean relaxation for integer programming*, Mathematical Programming
  Studies 2 (1974), 82–114. DOI: `10.1007/bfb0120690`.
* M. L. Fisher, *The Lagrangian Relaxation Method for Solving Integer Programming Problems*,
  Management Science 27 (1981), 1–18. DOI: `10.1287/mnsc.27.1.1`.
* G. Nemhauser and L. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988.
  DOI: `10.1002/9781118627372`.
* O. L. Mangasarian, *Nonlinear Programming*, Society for Industrial and Applied Mathematics, 1994.
  DOI: `10.1137/1.9781611971255`.
* M. S. Bazaraa, H. D. Sherali, and C. M. Shetty, *Nonlinear Programming*, Wiley, 2005.
  DOI: `10.1002/0471787779`.
-/

public section

namespace PaperLib.Optimization

section Definitions

/-- An element `x : α` is a Lagrangian minimizer for cost `c : α → ℝ` and penalty `p : α → ℝ`
at multiplier `μ : ℝ` if `c x + μ * p x ≤ c y + μ * p y` for all `y : α`. -/
def IsLagrangianMinimizer {α : Type*} (c p : α → ℝ) (μ : ℝ) (x : α) : Prop :=
  ∀ y : α, c x + μ * p x ≤ c y + μ * p y

/-- Unfolding characterization of `PaperLib.Optimization.IsLagrangianMinimizer`. -/
theorem isLagrangianMinimizer_def {α : Type*} (c p : α → ℝ) (μ : ℝ) (x : α) :
    IsLagrangianMinimizer c p μ x ↔ ∀ y : α, c x + μ * p x ≤ c y + μ * p y :=
  Iff.rfl

/-- Applying a Lagrangian minimizer hypothesis at an arbitrary comparison point `y : α`. -/
theorem IsLagrangianMinimizer.le {α : Type*} {c p : α → ℝ} {μ : ℝ} {x : α}
    (hx : IsLagrangianMinimizer c p μ x) (y : α) :
    c x + μ * p x ≤ c y + μ * p y :=
  hx y

/-- At multiplier `μ = 0`, Lagrangian minimization reduces to unconstrained minimization of `c`. -/
theorem isLagrangianMinimizer_zero_iff {α : Type*} (c p : α → ℝ) (x : α) :
    IsLagrangianMinimizer c p 0 x ↔ ∀ y : α, c x ≤ c y := by
  simp [isLagrangianMinimizer_def]

/-- Lagrangian minimization is invariant under pointwise equality of the cost and penalty maps. -/
theorem isLagrangianMinimizer_congr {α : Type*} {c₁ c₂ p₁ p₂ : α → ℝ} {μ : ℝ} {x : α}
    (hc : ∀ y, c₁ y = c₂ y) (hp : ∀ y, p₁ y = p₂ y) :
    IsLagrangianMinimizer c₁ p₁ μ x ↔ IsLagrangianMinimizer c₂ p₂ μ x := by
  simp only [isLagrangianMinimizer_def, hc, hp]

/-- Adding scalar constants `c₀` and `p₀` to the cost and penalty maps preserves Lagrangian
minimizers at every multiplier `μ`. -/
theorem isLagrangianMinimizer_add_const {α : Type*} (c p : α → ℝ) (c₀ p₀ μ : ℝ) (x : α) :
    IsLagrangianMinimizer (fun y ↦ c y + c₀) (fun y ↦ p y + p₀) μ x ↔
      IsLagrangianMinimizer c p μ x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy := h y
    linarith
  · have hy := h y
    linarith

/-- Positive scalar rescaling of both cost and penalty preserves Lagrangian minimizers at the same
multiplier `μ`. -/
theorem isLagrangianMinimizer_smul_pos {α : Type*} {c p : α → ℝ} {s μ : ℝ} {x : α} (hs : 0 < s) :
    IsLagrangianMinimizer (fun y ↦ s * c y) (fun y ↦ s * p y) μ x ↔
      IsLagrangianMinimizer c p μ x := by
  refine ⟨fun h y ↦ ?_, fun h y ↦ ?_⟩
  · have hy : s * (c x + μ * p x) ≤ s * (c y + μ * p y) := by linarith [h y]
    exact le_of_mul_le_mul_left hy hs
  · have hy := mul_le_mul_of_nonneg_left (h y) hs.le
    linarith

end Definitions

section SandwichAndMonotonicity

/-- **Everett's sandwiched inequality**: if `m` minimizes the Lagrangian at multiplier `μ` and `n`
minimizes the Lagrangian at multiplier `ν`, then the cost difference `c n - c m` is sandwiched
between `μ * (p m - p n)` and `ν * (p m - p n)`. -/
theorem everett_sandwiched_inequality {α : Type*} {c p : α → ℝ} {μ ν : ℝ} {m n : α}
    (hm : IsLagrangianMinimizer c p μ m) (hn : IsLagrangianMinimizer c p ν n) :
    μ * (p m - p n) ≤ c n - c m ∧ c n - c m ≤ ν * (p m - p n) := by
  refine ⟨?_, ?_⟩
  · linarith [hm.le n]
  · linarith [hn.le m]

/-- **Everett's multiplier-penalty monotonicity**: for Lagrangian minimizers `m` at `μ` and `n` at
`ν`, the product `(ν - μ) * (p m - p n)` is nonnegative. -/
theorem everett_penalty_monotone {α : Type*} {c p : α → ℝ} {μ ν : ℝ} {m n : α}
    (hm : IsLagrangianMinimizer c p μ m) (hn : IsLagrangianMinimizer c p ν n) :
    0 ≤ (ν - μ) * (p m - p n) := by
  obtain ⟨h1, h2⟩ := everett_sandwiched_inequality hm hn
  linarith

/-- Increasing the multiplier `μ < ν` cannot increase the optimal penalty (`p n ≤ p m`). -/
theorem everett_penalty_antitone_of_lt {α : Type*} {c p : α → ℝ} {μ ν : ℝ} {m n : α}
    (hm : IsLagrangianMinimizer c p μ m) (hn : IsLagrangianMinimizer c p ν n) (hμν : μ < ν) :
    p n ≤ p m := by
  have hprod := everett_penalty_monotone hm hn
  have hdiff : 0 < ν - μ := sub_pos.mpr hμν
  have hp : 0 ≤ p m - p n := nonneg_of_mul_nonneg_right hprod hdiff
  linarith

/-- If a Lagrangian minimizer `m` at `μ` has strictly larger penalty than a minimizer `n` at `ν`,
then `μ ≤ ν`. -/
theorem everett_penalty_gt_imp_le {α : Type*} {c p : α → ℝ} {μ ν : ℝ} {m n : α}
    (hm : IsLagrangianMinimizer c p μ m) (hn : IsLagrangianMinimizer c p ν n) (h : p n < p m) :
    μ ≤ ν := by
  have hprod := everett_penalty_monotone hm hn
  have hp : 0 < p m - p n := sub_pos.mpr h
  have hdiff : 0 ≤ ν - μ := nonneg_of_mul_nonneg_left hprod hp
  linarith

/-- If a Lagrangian minimizer `m` at `μ` has strictly smaller penalty than a minimizer `n` at `ν`,
then `ν ≤ μ`. -/
theorem everett_penalty_lt_imp_ge {α : Type*} {c p : α → ℝ} {μ ν : ℝ} {m n : α}
    (hm : IsLagrangianMinimizer c p μ m) (hn : IsLagrangianMinimizer c p ν n) (h : p m < p n) :
    ν ≤ μ :=
  everett_penalty_gt_imp_le hn hm h

/-- For a nonnegative multiplier `0 ≤ μ`, reducing the penalty from `p m` to `p n ≤ p m` cannot
decrease the objective cost (`c m ≤ c n`). -/
theorem everett_cost_monotone_of_penalty_le {α : Type*} {c p : α → ℝ} {μ : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) (hμ : 0 ≤ μ) {n : α} (hpn : p n ≤ p m) :
    c m ≤ c n := by
  have h1 : μ * (p m - p n) ≤ c n - c m := by linarith [hm.le n]
  have h2 : 0 ≤ μ * (p m - p n) := mul_nonneg hμ (sub_nonneg.mpr hpn)
  linarith

end SandwichAndMonotonicity

section ConstrainedOptimality

/-- Weak Lagrangian lower bound for equality constraints `p y = b`: the shifted Lagrangian value
`c m + μ * (p m - b)` at any Lagrangian minimizer `m` bounds `c y` from below. -/
theorem everett_weak_duality_eq {α : Type*} {c p : α → ℝ} {μ b : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) {y : α} (hpy : p y = b) :
    c m + μ * (p m - b) ≤ c y := by
  have hy := hm.le y
  rw [hpy] at hy
  linarith

/-- Weak Lagrangian lower bound for inequality constraints `p y ≤ b` when `0 ≤ μ`. -/
theorem everett_weak_duality_le {α : Type*} {c p : α → ℝ} {μ b : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) (hμ : 0 ≤ μ) {y : α} (hpy : p y ≤ b) :
    c m + μ * (p m - b) ≤ c y := by
  have hy := hm.le y
  have hmul : μ * p y ≤ μ * b := mul_le_mul_of_nonneg_left hpy hμ
  linarith

/-- **Everett's equality-constrained optimality theorem**: any Lagrangian minimizer `m` achieving
`p m = b` is globally optimal for `c` over all `y : α` satisfying `p y = b`. -/
theorem everett_constrained_optimal_of_eq {α : Type*} {c p : α → ℝ} {μ b : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) (hpm : p m = b) {y : α} (hpy : p y = b) :
    c m ≤ c y := by
  have hw := everett_weak_duality_eq hm hpy
  rw [hpm] at hw
  linarith

/-- **Everett's inequality-constrained optimality theorem**: if `m` is a Lagrangian minimizer at
`μ ≥ 0`, `p m ≤ b`, and complementary slackness `μ * (p m - b) = 0` holds, then `m` is globally
optimal for `c` over all `y : α` satisfying `p y ≤ b`. -/
theorem everett_constrained_optimal_of_le {α : Type*} {c p : α → ℝ} {μ b : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) (hμ : 0 ≤ μ) (hpm : p m ≤ b)
    (hcomp : μ * (p m - b) = 0) {y : α} (hpy : p y ≤ b) :
    c m ≤ c y := by
  rcases eq_or_lt_of_le hpm with heq | hlt
  · have hweak := everett_weak_duality_le hm hμ hpy
    rw [heq] at hweak
    linarith
  · have hneg : p m - b < 0 := sub_neg.mpr hlt
    have hμ0 : μ = 0 := (mul_eq_zero.mp hcomp).resolve_right (ne_of_lt hneg)
    have hy := hm.le y
    rw [hμ0] at hy
    linarith

/-- Symmetric inequality-constrained optimality theorem for lower-bounded penalties `b ≤ p y`
when `μ ≤ 0` and complementary slackness `μ * (p m - b) = 0` holds. -/
theorem everett_constrained_optimal_of_ge {α : Type*} {c p : α → ℝ} {μ b : ℝ} {m : α}
    (hm : IsLagrangianMinimizer c p μ m) (hμ : μ ≤ 0) (hpm : b ≤ p m)
    (hcomp : μ * (p m - b) = 0) {y : α} (hpy : b ≤ p y) :
    c m ≤ c y := by
  rcases eq_or_lt_of_le hpm with heq | hlt
  · have hweak := everett_weak_duality_le (c := c) (p := fun z ↦ -p z) (μ := -μ) (b := -b)
      (m := m) (fun z ↦ by linarith [hm.le z]) (neg_nonneg.mpr hμ) (neg_le_neg hpy)
    rw [← heq] at hweak
    linarith
  · have hpos : 0 < p m - b := sub_pos.mpr hlt
    have hμ0 : μ = 0 := (mul_eq_zero.mp hcomp).resolve_right (ne_of_gt hpos)
    have hy := hm.le y
    rw [hμ0] at hy
    linarith

/-- If `x₀` is a zero-penalty feasible point (`p x₀ = 0`) and `0 < μ`, then the penalty `p m` at
any Lagrangian minimizer `m` is bounded above by `(c x₀ - c m) / μ`. -/
theorem everett_penalty_le_of_eq_zero_feasible {α : Type*} {c p : α → ℝ} {μ : ℝ} {m x₀ : α}
    (hm : IsLagrangianMinimizer c p μ m) (hp0 : p x₀ = 0) (hμ : 0 < μ) :
    p m ≤ (c x₀ - c m) / μ := by
  have hm0 : c m + μ * p m ≤ c x₀ := by
    have h := hm.le x₀
    rw [hp0] at h
    linarith
  exact (le_div_iff₀ hμ).mpr (by linarith)

/-- If `x₀` is a zero-penalty feasible point (`p x₀ = 0`), `p` is globally nonnegative, and
`0 < μ`, then the objective cost at `m` cannot exceed the cost at `x₀`. -/
theorem everett_cost_le_of_eq_zero_feasible {α : Type*} {c p : α → ℝ} {μ : ℝ} {m x₀ : α}
    (hm : IsLagrangianMinimizer c p μ m) (hp0 : p x₀ = 0) (hp_nonneg : ∀ y, 0 ≤ p y) (hμ : 0 < μ) :
    c m ≤ c x₀ := by
  have hm0 : c m + μ * p m ≤ c x₀ := by
    have h := hm.le x₀
    rw [hp0] at h
    linarith
  have hmul : 0 ≤ μ * p m := mul_nonneg hμ.le (hp_nonneg m)
  linarith

end ConstrainedOptimality

section QuadraticWitness

/-- On `ℝ` with `c x = x ^ 2` and `p x = 1 - x`, the point `μ / 2` is a global Lagrangian
minimizer at every multiplier `μ : ℝ`. -/
theorem quadWitness_isLagrangianMinimizer (μ : ℝ) :
    IsLagrangianMinimizer (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 1 - x) μ (μ / 2) := by
  intro y
  have hsq : 0 ≤ (y - μ / 2) ^ 2 := sq_nonneg (y - μ / 2)
  linarith [show (y - μ / 2) ^ 2 = (y ^ 2 + μ * (1 - y)) - ((μ / 2) ^ 2 + μ * (1 - μ / 2)) by
    ring]

/-- Uniqueness of the quadratic Lagrangian minimizer on `ℝ`: `μ / 2` is the sole minimizer of
`x ↦ x ^ 2 + μ * (1 - x)`. -/
theorem quadWitness_unique_minimizer {μ x : ℝ}
    (hx : IsLagrangianMinimizer (fun z : ℝ ↦ z ^ 2) (fun z : ℝ ↦ 1 - z) μ x) :
    x = μ / 2 := by
  have hy := hx.le (μ / 2)
  have hsq : (x - μ / 2) ^ 2 ≤ 0 := by
    linarith [show (x - μ / 2) ^ 2 = (x ^ 2 + μ * (1 - x)) - ((μ / 2) ^ 2 + μ * (1 - μ / 2)) by
      ring]
  have hself : (x - μ / 2) * (x - μ / 2) = 0 := by
    have heq : (x - μ / 2) * (x - μ / 2) = (x - μ / 2) ^ 2 := by ring
    rw [heq]
    exact le_antisymm hsq (sq_nonneg (x - μ / 2))
  have hzero : x - μ / 2 = 0 := mul_self_eq_zero.mp hself
  linarith

/-- Constrained global optimality of `x = 1` (corresponding to multiplier `μ = 2`) for minimizing
`x ^ 2` subject to `1 - x = 0`, derived via Everett's equality-constrained optimality theorem. -/
theorem quadWitness_constrained_optimal : ∀ y : ℝ, 1 - y = 0 → (1 : ℝ) ^ 2 ≤ y ^ 2 := by
  intro y hy
  have hm := quadWitness_isLagrangianMinimizer 2
  have heq : (2 : ℝ) / 2 = 1 := by norm_num
  rw [heq] at hm
  exact everett_constrained_optimal_of_eq hm (by norm_num) hy

/-- Inequality-constrained global optimality of `x = 1` (`μ = 2`) for minimizing `x ^ 2` subject
to `1 - x ≤ 0`, derived via Everett's inequality-constrained optimality theorem. -/
theorem quadWitness_ineq_constrained_optimal : ∀ y : ℝ, 1 - y ≤ 0 → (1 : ℝ) ^ 2 ≤ y ^ 2 := by
  intro y hy
  have hm := quadWitness_isLagrangianMinimizer 2
  have heq : (2 : ℝ) / 2 = 1 := by norm_num
  rw [heq] at hm
  exact everett_constrained_optimal_of_le hm (by norm_num) (by norm_num) (by norm_num) hy

/-- Sharpness of complementary slackness in
`PaperLib.Optimization.everett_constrained_optimal_of_le`: at multiplier `μ = 4 > 0` and bound
`b = 0`, `m = 2` is a Lagrangian minimizer with `p 2 = -1 ≤ 0`, but `4 * (p 2 - 0) = -4 ≠ 0` and
`2 ^ 2 ≤ 1 ^ 2` fails even though `p 1 = 0 ≤ 0`. -/
theorem quadWitness_complementary_slackness_sharp :
    IsLagrangianMinimizer (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 1 - x) 4 2 ∧
      (1 - (2 : ℝ)) ≤ 0 ∧ (1 - (1 : ℝ)) ≤ 0 ∧ ¬ ((2 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := quadWitness_isLagrangianMinimizer 4
    have heq : (4 : ℝ) / 2 = 2 := by norm_num
    rwa [heq] at hm
  · norm_num
  · norm_num
  · norm_num

/-- Sharpness of multiplier nonnegativity `0 ≤ μ` in
`PaperLib.Optimization.everett_constrained_optimal_of_le`: at `μ = -2 < 0` and `b = 2`, `m = -1`
is a Lagrangian minimizer satisfying `p (-1) = 2 ≤ 2` and `(-2) * (p (-1) - 2) = 0`, yet
`p 0 = 1 ≤ 2` while `(-1) ^ 2 ≤ 0 ^ 2` fails. -/
theorem quadWitness_multiplier_sign_sharp :
    IsLagrangianMinimizer (fun x : ℝ ↦ x ^ 2) (fun x : ℝ ↦ 1 - x) (-2) (-1) ∧
      (1 - (-1 : ℝ)) ≤ 2 ∧ (-2 : ℝ) * ((1 - (-1 : ℝ)) - 2) = 0 ∧
      (1 - (0 : ℝ)) ≤ 2 ∧ ¬ ((-1 : ℝ) ^ 2 ≤ (0 : ℝ) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hm := quadWitness_isLagrangianMinimizer (-2)
    have heq : (-2 : ℝ) / 2 = -1 := by norm_num
    rwa [heq] at hm
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end QuadraticWitness

end PaperLib.Optimization
