module

public import PaperLib.Optimization.LinearProgramming.ColumnGeneration.Defs

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Restricted Master LP Duality, Reduced Costs, and Column Generation Convergence

This module develops primal–dual linear programming theory and exact finite-convergence guarantees
for column generation on block-allocation programs
(`PaperLib.Optimization.ColumnGeneration.BlockAllocationProgram`).

## Main definitions

- `PaperLib.Optimization.ColumnGeneration.reducedCost`: reduced cost of a composite segment plan
  relative to coupling and convexity dual multipliers.
- `PaperLib.Optimization.ColumnGeneration.IsRestrictedDualFeasible`,
  `PaperLib.Optimization.ColumnGeneration.IsFullDualFeasible`,
  `PaperLib.Optimization.ColumnGeneration.masterDualObjective`,
  `PaperLib.Optimization.ColumnGeneration.IsRestrictedDualOptimal`,
  `PaperLib.Optimization.ColumnGeneration.IsFullDualOptimal`: restricted and full master LP dual
  feasibility, objective, and optimality.

## Main results

- `PaperLib.Optimization.ColumnGeneration.rmp_objective_sub_dualObjective_eq`,
  `PaperLib.Optimization.ColumnGeneration.rmp_weak_duality`,
  `PaperLib.Optimization.ColumnGeneration.rmp_complementary_slackness`: exact primal–dual gap
  identity, weak duality, and complementary slackness for the restricted master LP.
- `PaperLib.Optimization.ColumnGeneration.exists_rmp_dualOptimal_of_isRestrictedLPOptimal`,
  `PaperLib.Optimization.ColumnGeneration.exists_rmp_primalOptimal_and_dualOptimal_of_bddBelow`,
  `PaperLib.Optimization.ColumnGeneration.exists_rmp_primalOptimal_and_dualOptimal_of_feasible`:
  unconditional strong LP duality for the restricted master problem via embedding into
  sign-unrestricted inequality linear programs.
- `PaperLib.Optimization.ColumnGeneration.isMasterLPOptimal_of_nonneg_reducedCost`,
  `PaperLib.Optimization.ColumnGeneration.isFullDualOptimal_of_nonneg_reducedCost`,
  `PaperLib.Optimization.ColumnGeneration.not_mem_subPlans_of_neg_reducedCost`,
  `PaperLib.Optimization.ColumnGeneration.columnGeneration_finite_convergence`: global master LP
  optimality criterion, pricing-pivot exclusion, and finite-step column generation convergence.

## References

- G. Desaulniers, J. Desrosiers, and M. M. Solomon (eds.), *Column Generation*, Springer, 2005,
  DOI: `10.1007/b135457`.
- G. B. Dantzig and P. Wolfe, *Decomposition Principle for Linear Programs*, Operations Research
  8 (1960), 101–111, DOI: `10.1287/opre.8.1.101`.
- C. Barnhart, E. L. Johnson, G. L. Nemhauser, M. W. P. Savelsbergh, and P. H. Vance,
  *Branch-and-Price: Column Generation for Solving Huge Integer Programs*, Operations Research
  46 (1998), 316–329, DOI: `10.1287/opre.46.3.316`.
- M. E. Lübbecke and J. Desrosiers, *Selected Topics in Column Generation*, Operations Research
  53 (2005), 1007–1023, DOI: `10.1287/opre.1050.0234`.
-/

public section

open scoped Matrix

namespace PaperLib.Optimization.ColumnGeneration

/-! ### 1. Reduced costs and restricted/full master LP duals -/

section DualDefs

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

/-- Reduced cost of segment plan `p : SegmentPlan (P.allocSet i)` with respect to coupling dual
multipliers `lam` and segment convexity multipliers `mu`. -/
def reducedCost (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) : ℝ :=
  planCost P i p -
    (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
      lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) -
    mu i

theorem reducedCost_def (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) :
    reducedCost P lam mu i p =
      planCost P i p -
        (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) -
        mu i := by rfl

@[simp, grind =] theorem reducedCost_apply (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) :
    reducedCost P lam mu i p =
      planCost P i p -
        (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) -
        mu i := by rfl

/-- Dual feasibility for the restricted master LP over `subPlans`: coupling multipliers
`lam s j` are nonnegative, active plans `p ∈ subPlans i` have nonnegative reduced cost, and
global columns satisfy dual equality constraints. -/
def IsRestrictedDualFeasible (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) : Prop :=
  (∀ s (j : Fin (P.couplingRows s)), 0 ≤ lam s j) ∧
    (∀ i, ∀ p ∈ subPlans i, 0 ≤ reducedCost P lam mu i p) ∧
    (∀ l : Fin q,
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
        P.globalCostZ l) ∧
    (∀ m : Fin r,
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
        P.globalCostR m)

theorem isRestrictedDualFeasible_def (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    IsRestrictedDualFeasible P subPlans lam mu =
      ((∀ s (j : Fin (P.couplingRows s)), 0 ≤ lam s j) ∧
        (∀ i, ∀ p ∈ subPlans i, 0 ≤ reducedCost P lam mu i p) ∧
        (∀ l : Fin q,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
            P.globalCostZ l) ∧
        (∀ m : Fin r,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
            P.globalCostR m)) := by rfl

@[grind =] theorem isRestrictedDualFeasible_iff {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ} :
    IsRestrictedDualFeasible P subPlans lam mu ↔
      (∀ s (j : Fin (P.couplingRows s)), 0 ≤ lam s j) ∧
        (∀ i, ∀ p ∈ subPlans i, 0 ≤ reducedCost P lam mu i p) ∧
        (∀ l : Fin q,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
            P.globalCostZ l) ∧
        (∀ m : Fin r,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
            P.globalCostR m) := .rfl

theorem IsRestrictedDualFeasible.nonneg_lam {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu)
    (s : Fin S) (j : Fin (P.couplingRows s)) : 0 ≤ lam s j := hlam.1 s j

theorem IsRestrictedDualFeasible.nonneg_reducedCost {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) (hp : p ∈ subPlans i) :
    0 ≤ reducedCost P lam mu i p := hlam.2.1 i p hp

theorem IsRestrictedDualFeasible.globalZ_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu) (l : Fin q) :
    (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
      P.globalCostZ l := hlam.2.2.1 l

theorem IsRestrictedDualFeasible.globalR_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu) (m : Fin r) :
    (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
      P.globalCostR m := hlam.2.2.2 m

theorem IsRestrictedDualFeasible.anti {P : BlockAllocationProgram n S q r d}
    {subPlans₁ subPlans₂ : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (hsub : ∀ i, subPlans₁ i ⊆ subPlans₂ i)
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans₂ lam mu) :
    IsRestrictedDualFeasible P subPlans₁ lam mu :=
  ⟨hlam.nonneg_lam, fun i p hp ↦ hlam.nonneg_reducedCost i p (hsub i hp),
    hlam.globalZ_eq, hlam.globalR_eq⟩

/-- Full master LP dual feasibility for `P`: restricted dual feasibility over all segment plans
`fun _ ↦ Finset.univ`. -/
def IsFullDualFeasible (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) : Prop :=
  IsRestrictedDualFeasible P (fun _ ↦ Finset.univ) lam mu

theorem isFullDualFeasible_def (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    IsFullDualFeasible P lam mu =
      IsRestrictedDualFeasible P (fun _ ↦ Finset.univ) lam mu := by rfl

@[grind =] theorem isFullDualFeasible_iff {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ} :
    IsFullDualFeasible P lam mu ↔
      (∀ s (j : Fin (P.couplingRows s)), 0 ≤ lam s j) ∧
        (∀ i (p : SegmentPlan (P.allocSet i)), 0 ≤ reducedCost P lam mu i p) ∧
        (∀ l : Fin q,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
            P.globalCostZ l) ∧
        (∀ m : Fin r,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
            P.globalCostR m) := by
  rw [isFullDualFeasible_def, isRestrictedDualFeasible_iff]
  simp

theorem IsFullDualFeasible.to_isRestrictedDualFeasible {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualFeasible P lam mu)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    IsRestrictedDualFeasible P subPlans lam mu :=
  hlam.anti fun _ ↦ Finset.subset_univ _

theorem IsFullDualFeasible.nonneg_lam {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualFeasible P lam mu)
    (s : Fin S) (j : Fin (P.couplingRows s)) : 0 ≤ lam s j := hlam.1 s j

theorem IsFullDualFeasible.nonneg_reducedCost {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualFeasible P lam mu)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) :
    0 ≤ reducedCost P lam mu i p := hlam.2.1 i p (Finset.mem_univ p)

theorem IsFullDualFeasible.globalZ_eq {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualFeasible P lam mu) (l : Fin q) :
    (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
      P.globalCostZ l := hlam.2.2.1 l

theorem IsFullDualFeasible.globalR_eq {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualFeasible P lam mu) (m : Fin r) :
    (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
      P.globalCostR m := hlam.2.2.2 m

/-- Master LP dual objective value for coupling multipliers `lam` and convexity multipliers `mu`. -/
def masterDualObjective (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) : ℝ :=
  (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.rhs s j * lam s j) + ∑ i : Fin n, mu i

theorem masterDualObjective_def (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    masterDualObjective P lam mu =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.rhs s j * lam s j) + ∑ i : Fin n, mu i := by rfl

@[simp, grind =] theorem masterDualObjective_apply (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    masterDualObjective P lam mu =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.rhs s j * lam s j) + ∑ i : Fin n, mu i := by rfl

/-- Dual optimality for the restricted master LP over `subPlans`. -/
def IsRestrictedDualOptimal (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) : Prop :=
  IsRestrictedDualFeasible P subPlans lam mu ∧
    ∀ lam' mu', IsRestrictedDualFeasible P subPlans lam' mu' →
      masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu

theorem isRestrictedDualOptimal_def (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    IsRestrictedDualOptimal P subPlans lam mu =
      (IsRestrictedDualFeasible P subPlans lam mu ∧
        ∀ lam' mu', IsRestrictedDualFeasible P subPlans lam' mu' →
          masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu) := by rfl

@[grind =] theorem isRestrictedDualOptimal_iff {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ} :
    IsRestrictedDualOptimal P subPlans lam mu ↔
      IsRestrictedDualFeasible P subPlans lam mu ∧
        ∀ lam' mu', IsRestrictedDualFeasible P subPlans lam' mu' →
          masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu := .rfl

theorem IsRestrictedDualOptimal.isRestrictedDualFeasible
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualOptimal P subPlans lam mu) :
    IsRestrictedDualFeasible P subPlans lam mu := hlam.1

theorem IsRestrictedDualOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualOptimal P subPlans lam mu)
    {lam' : ∀ s, Fin (P.couplingRows s) → ℝ} {mu' : Fin n → ℝ}
    (hlam' : IsRestrictedDualFeasible P subPlans lam' mu') :
    masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu := hlam.2 lam' mu' hlam'

/-- Dual optimality for the full master LP relaxation. -/
def IsFullDualOptimal (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) : Prop :=
  IsFullDualFeasible P lam mu ∧
    ∀ lam' mu', IsFullDualFeasible P lam' mu' →
      masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu

theorem isFullDualOptimal_def (P : BlockAllocationProgram n S q r d)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    IsFullDualOptimal P lam mu =
      (IsFullDualFeasible P lam mu ∧
        ∀ lam' mu', IsFullDualFeasible P lam' mu' →
          masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu) := by rfl

@[grind =] theorem isFullDualOptimal_iff {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ} :
    IsFullDualOptimal P lam mu ↔
      IsFullDualFeasible P lam mu ∧
        ∀ lam' mu', IsFullDualFeasible P lam' mu' →
          masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu := .rfl

theorem isFullDualOptimal_iff_isRestrictedDualOptimal_univ
    {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ} :
    IsFullDualOptimal P lam mu ↔
      IsRestrictedDualOptimal P (fun _ ↦ Finset.univ) lam mu := .rfl

theorem IsFullDualOptimal.isFullDualFeasible {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualOptimal P lam mu) : IsFullDualFeasible P lam mu := hlam.1

theorem IsFullDualOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsFullDualOptimal P lam mu)
    {lam' : ∀ s, Fin (P.couplingRows s) → ℝ} {mu' : Fin n → ℝ}
    (hlam' : IsFullDualFeasible P lam' mu') :
    masterDualObjective P lam' mu' ≤ masterDualObjective P lam mu := hlam.2 lam' mu' hlam'

end DualDefs

/-! ### 2. Weak duality and complementary slackness -/

section WeakDuality

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

private theorem sum_global_swap {S q : ℕ} {rows : Fin S → ℕ}
    (lam : ∀ s, Fin (rows s) → ℝ) (g : ∀ s, Fin (rows s) → Fin q → ℝ)
    (c : Fin q → ℝ) (y : Fin q → ℝ)
    (hc : ∀ l : Fin q, (∑ s : Fin S, ∑ j : Fin (rows s), lam s j * g s j l) = c l) :
    (∑ l : Fin q, c l * y l) =
      ∑ s : Fin S, ∑ j : Fin (rows s), lam s j * ∑ l : Fin q, g s j l * y l := by
  have h1 : (∑ l : Fin q, c l * y l) =
      ∑ l : Fin q, ∑ s : Fin S, ∑ j : Fin (rows s), lam s j * (g s j l * y l) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← hc l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

private theorem sum_reducedCost_mul_eq {n S q r : ℕ} {d : Fin n → Fin S → ℕ}
    (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ)
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ)
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (hsum : ∀ i, ∑ p ∈ subPlans i, z i p = 1) :
    (∑ i : Fin n, ∑ p ∈ subPlans i, reducedCost P lam mu i p * z i p) =
      (∑ i : Fin n, ∑ p ∈ subPlans i, planCost P i p * z i p) -
        (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j * ∑ i : Fin n, ∑ k : Fin (d i s),
            P.allocCoeff s j i k * naturalAlloc P z i s k) -
        ∑ i : Fin n, mu i := by
  have hsub1 : (∑ i : Fin n, ∑ p ∈ subPlans i, reducedCost P lam mu i p * z i p) =
      (∑ i : Fin n, ∑ p ∈ subPlans i, planCost P i p * z i p) -
        (∑ i : Fin n, ∑ p ∈ subPlans i,
          (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
            lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p) -
        ∑ i : Fin n, ∑ p ∈ subPlans i, mu i * z i p := by
    simp only [reducedCost_apply, sub_mul, Finset.sum_sub_distrib]
  have hmu : (∑ i : Fin n, ∑ p ∈ subPlans i, mu i * z i p) = ∑ i : Fin n, mu i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, hsum i, mul_one]
  have hcoupl : (∑ i : Fin n, ∑ p ∈ subPlans i,
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p) =
      ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        lam s j * ∑ i : Fin n, ∑ k : Fin (d i s),
          P.allocCoeff s j i k * naturalAlloc P z i s k := by
    have hstep1 : (∑ i : Fin n, ∑ p ∈ subPlans i,
        (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p) =
        ∑ i : Fin n, ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j * ∑ p ∈ subPlans i,
            (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_allocCoeff_mul_naturalAlloc_eq_sum_subPlans P hzero s j i]
  rw [hsub1, hmu, hcoupl]

/-- Exact primal–dual objective gap decomposition for the restricted master LP. -/
theorem rmp_objective_sub_dualObjective_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (hsum : ∀ i, ∑ p ∈ subPlans i, z i p = 1)
    (hZ : ∀ l : Fin q,
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffZ s j l) =
        P.globalCostZ l)
    (hR : ∀ m : Fin r,
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), lam s j * P.globalCoeffR s j m) =
        P.globalCostR m) :
    masterObjective P z yZ yR - masterDualObjective P lam mu =
      (∑ i : Fin n, ∑ p ∈ subPlans i, reducedCost P lam mu i p * z i p) +
        ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          lam s j *
            ((∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) - P.rhs s j) := by
  rw [masterObjective_eq_sum_subPlans P hzero yZ yR, masterDualObjective_apply,
    sum_global_swap lam P.globalCoeffZ P.globalCostZ yZ hZ,
    sum_global_swap lam P.globalCoeffR P.globalCostR yR hR,
    sum_reducedCost_mul_eq P subPlans z lam mu hzero hsum]
  have hrhs : (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
      lam s j *
        ((∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
          (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
          (∑ m : Fin r, P.globalCoeffR s j m * yR m) - P.rhs s j)) =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        lam s j * ∑ i : Fin n, ∑ k : Fin (d i s),
          P.allocCoeff s j i k * naturalAlloc P z i s k) +
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        lam s j * ∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        lam s j * ∑ m : Fin r, P.globalCoeffR s j m * yR m) -
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.rhs s j * lam s j) := by
    simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hrhs]
  ring

/-- **Restricted master LP weak duality**: for any restricted primal feasible `(z, yZ, yR)` and
restricted dual feasible `(lam, mu)`, `masterDualObjective P lam mu ≤ masterObjective P z yZ yR`. -/
theorem rmp_weak_duality {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (hlam : IsRestrictedDualFeasible P subPlans lam mu) :
    masterDualObjective P lam mu ≤ masterObjective P z yZ yR := by
  rw [← sub_nonneg, rmp_objective_sub_dualObjective_eq
    (fun _ _ hp ↦ hz.eq_zero_of_not_mem hp) hz.sum_subPlans_eq_one
    hlam.globalZ_eq hlam.globalR_eq]
  refine add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam.nonneg_reducedCost i p hp) (hz.nonneg i p))
    (Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg_lam s j) (sub_nonneg.mpr (hz.le_coupling s j)))

/-- **Full master LP weak duality**: for any full master primal feasible `(z, yZ, yR)` and full
master dual feasible `(lam, mu)`, `masterDualObjective P lam mu ≤ masterObjective P z yZ yR`. -/
theorem fullMaster_weak_duality {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR)
    (hlam : IsFullDualFeasible P lam mu) :
    masterDualObjective P lam mu ≤ masterObjective P z yZ yR :=
  rmp_weak_duality hz.to_isRestrictedLPFeasible_univ hlam

/-- **Restricted master LP complementary slackness**: for restricted primal feasible `(z, yZ, yR)`
and restricted dual feasible `(lam, mu)`, primal and dual objectives match if and only if
plan weights and coupling slacks satisfy complementary slackness. -/
theorem rmp_complementary_slackness {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (hlam : IsRestrictedDualFeasible P subPlans lam mu) :
    masterObjective P z yZ yR = masterDualObjective P lam mu ↔
      (∀ i, ∀ p ∈ subPlans i, reducedCost P lam mu i p * z i p = 0) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          lam s j *
            ((∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) - P.rhs s j) = 0 := by
  rw [← sub_eq_zero, rmp_objective_sub_dualObjective_eq
    (fun _ _ hp ↦ hz.eq_zero_of_not_mem hp) hz.sum_subPlans_eq_one
    hlam.globalZ_eq hlam.globalR_eq]
  have h1 : 0 ≤ ∑ i : Fin n, ∑ p ∈ subPlans i, reducedCost P lam mu i p * z i p :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam.nonneg_reducedCost i p hp) (hz.nonneg i p)
  have h2 : 0 ≤ ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
      lam s j *
        ((∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
          (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
          (∑ m : Fin r, P.globalCoeffR s j m * yR m) - P.rhs s j) :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg_lam s j) (sub_nonneg.mpr (hz.le_coupling s j))
  rw [add_eq_zero_iff_of_nonneg h1 h2]
  refine and_congr ?_ ?_
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun p hp ↦
      mul_nonneg (hlam.nonneg_reducedCost i p hp) (hz.nonneg i p)]
    refine forall_congr' fun i ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun p hp ↦
      mul_nonneg (hlam.nonneg_reducedCost i p hp) (hz.nonneg i p)]
    simp
  · rw [Finset.sum_eq_zero_iff_of_nonneg fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg_lam s j) (sub_nonneg.mpr (hz.le_coupling s j))]
    refine forall_congr' fun s ↦ ?_
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hlam.nonneg_lam s j) (sub_nonneg.mpr (hz.le_coupling s j))]
    simp

theorem isRestrictedLPOptimal_of_eq_dualObjective {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (hlam : IsRestrictedDualFeasible P subPlans lam mu)
    (heq : masterObjective P z yZ yR = masterDualObjective P lam mu) :
    IsRestrictedLPOptimal P subPlans z yZ yR :=
  isRestrictedLPOptimal_iff.mpr ⟨hz, fun _ _ _ hz' ↦ heq.trans_le (rmp_weak_duality hz' hlam)⟩

theorem isRestrictedDualOptimal_of_eq_primalObjective {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (hlam : IsRestrictedDualFeasible P subPlans lam mu)
    (heq : masterObjective P z yZ yR = masterDualObjective P lam mu) :
    IsRestrictedDualOptimal P subPlans lam mu :=
  ⟨hlam, fun _ _ hlam' ↦ (rmp_weak_duality hz hlam').trans_eq heq⟩

end WeakDuality

/-! ### 3. Strong LP duality for the restricted master problem -/

section StrongDuality

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

private abbrev RmpVar (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) : Type :=
  (Σ i : Fin n, {p // p ∈ subPlans i}) ⊕ Fin q ⊕ Fin r

private abbrev RmpRow (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) : Type :=
  (Σ s : Fin S, Fin (P.couplingRows s)) ⊕ Fin n ⊕ Fin n ⊕
    (Σ i : Fin n, {p // p ∈ subPlans i})

private noncomputable def rmpMatrix (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    Matrix (RmpRow P subPlans) (RmpVar P subPlans) ℝ :=
  Matrix.of fun row col ↦
    match row, col with
    | .inl ⟨s, j⟩, .inl ⟨i, p⟩ =>
        ∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k
    | .inl ⟨s, j⟩, .inr (.inl l) => P.globalCoeffZ s j l
    | .inl ⟨s, j⟩, .inr (.inr m) => P.globalCoeffR s j m
    | .inr (.inl i₀), .inl ⟨i, _⟩ => if i = i₀ then 1 else 0
    | .inr (.inl _), .inr _ => 0
    | .inr (.inr (.inl i₀)), .inl ⟨i, _⟩ => if i = i₀ then -1 else 0
    | .inr (.inr (.inl _)), .inr _ => 0
    | .inr (.inr (.inr x₀)), .inl x => if x = x₀ then 1 else 0
    | .inr (.inr (.inr _)), .inr _ => 0

private def rmpRhs (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    RmpRow P subPlans → ℝ
  | .inl ⟨s, j⟩ => P.rhs s j
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => -1
  | .inr (.inr (.inr _)) => 0

private def rmpCost (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    RmpVar P subPlans → ℝ
  | .inl ⟨i, p⟩ => planCost P i p.1
  | .inr (.inl l) => P.globalCostZ l
  | .inr (.inr m) => P.globalCostR m

private def rmpPrimalVec (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    RmpVar P subPlans → ℝ
  | .inl ⟨i, p⟩ => z i p.1
  | .inr (.inl l) => yZ l
  | .inr (.inr m) => yR m

private noncomputable def rmpToZ (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : RmpVar P subPlans → ℝ) (i : Fin n) (p : SegmentPlan (P.allocSet i)) : ℝ :=
  if hp : p ∈ subPlans i then X (.inl ⟨i, ⟨p, hp⟩⟩) else 0

private def rmpToYZ (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : RmpVar P subPlans → ℝ) (l : Fin q) : ℝ :=
  X (.inr (.inl l))

private def rmpToYR (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (X : RmpVar P subPlans → ℝ) (m : Fin r) : ℝ :=
  X (.inr (.inr m))

private def rmpToLam (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (Y : RmpRow P subPlans → ℝ) (s : Fin S) (j : Fin (P.couplingRows s)) : ℝ :=
  Y (.inl ⟨s, j⟩)

private def rmpToMu (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (Y : RmpRow P subPlans → ℝ) (i : Fin n) : ℝ :=
  Y (.inr (.inl i)) - Y (.inr (.inr (.inl i)))

private noncomputable def rmpDualVec (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    RmpRow P subPlans → ℝ
  | .inl ⟨s, j⟩ => lam s j
  | .inr (.inl i) => max (mu i) 0
  | .inr (.inr (.inl i)) => max (-mu i) 0
  | .inr (.inr (.inr ⟨i, p⟩)) => reducedCost P lam mu i p.1

private lemma sum_rmpVar {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (f : RmpVar P subPlans → ℝ) :
    (∑ col : RmpVar P subPlans, f col) =
      (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i}, f (.inl ⟨i, p⟩)) +
        (∑ l : Fin q, f (.inr (.inl l))) +
        (∑ m : Fin r, f (.inr (.inr m))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type, add_assoc]

private lemma sum_rmpRow {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (f : RmpRow P subPlans → ℝ) :
    (∑ row : RmpRow P subPlans, f row) =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), f (.inl ⟨s, j⟩)) +
        (∑ i : Fin n, f (.inr (.inl i))) +
        (∑ i : Fin n, f (.inr (.inr (.inl i)))) +
        (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i}, f (.inr (.inr (.inr ⟨i, p⟩)))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sigma]
  ring

private lemma rmpMatrix_mulVec_coupling {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) (s : Fin S) (j : Fin (P.couplingRows s)) :
    (rmpMatrix P subPlans *ᵥ X) (.inl ⟨s, j⟩) =
      (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i},
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * X (.inl ⟨i, p⟩)) +
        (∑ l : Fin q, P.globalCoeffZ s j l * X (.inr (.inl l))) +
        (∑ m : Fin r, P.globalCoeffR s j m * X (.inr (.inr m))) := by
  rw [Matrix.mulVec, dotProduct, sum_rmpVar]
  simp only [rmpMatrix, Matrix.of_apply]

private lemma rmpMatrix_mulVec_convLow {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) (i₀ : Fin n) :
    (rmpMatrix P subPlans *ᵥ X) (.inr (.inl i₀)) =
      ∑ p : {q // q ∈ subPlans i₀}, X (.inl ⟨i₀, p⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_rmpVar]
  simp only [rmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single i₀ fun i hne ↦ by simp [hne]]
  simp

private lemma rmpMatrix_mulVec_convHigh {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) (i₀ : Fin n) :
    (rmpMatrix P subPlans *ᵥ X) (.inr (.inr (.inl i₀))) =
      - ∑ p : {q // q ∈ subPlans i₀}, X (.inl ⟨i₀, p⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_rmpVar]
  simp only [rmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single i₀ fun i hne ↦ by simp [hne]]
  simp [Finset.sum_neg_distrib]

private lemma rmpMatrix_mulVec_nonneg {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) (i₀ : Fin n) (p₀ : {q // q ∈ subPlans i₀}) :
    (rmpMatrix P subPlans *ᵥ X) (.inr (.inr (.inr ⟨i₀, p₀⟩))) = X (.inl ⟨i₀, p₀⟩) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  simp only [rmpMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_eq_single (⟨i₀, p₀⟩ : Σ i : Fin n, {q // q ∈ subPlans i})
    fun x hne ↦ by simp [hne]]
  simp

private lemma rmpMatrix_transpose_mulVec_plan {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (Y : RmpRow P subPlans → ℝ) (i : Fin n) (p : {q // q ∈ subPlans i}) :
    ((rmpMatrix P subPlans)ᵀ *ᵥ Y) (.inl ⟨i, p⟩) =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * Y (.inl ⟨s, j⟩)) +
        Y (.inr (.inl i)) - Y (.inr (.inr (.inl i))) +
        Y (.inr (.inr (.inr ⟨i, p⟩))) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Matrix.transpose_apply, rmpMatrix, Matrix.of_apply]
  have h1 : (∑ i₀ : Fin n, (if i = i₀ then (1 : ℝ) else 0) * Y (.inr (.inl i₀))) =
      Y (.inr (.inl i)) := by
    rw [Fintype.sum_eq_single i fun i₀ hne ↦ by simp [Ne.symm hne]]
    simp
  have h2 : (∑ i₀ : Fin n, (if i = i₀ then (-1 : ℝ) else 0) * Y (.inr (.inr (.inl i₀)))) =
      -Y (.inr (.inr (.inl i))) := by
    rw [Fintype.sum_eq_single i fun i₀ hne ↦ by simp [Ne.symm hne]]
    simp
  have h3 : (∑ x₀ : (Σ i₀ : Fin n, {q // q ∈ subPlans i₀}),
      (if (⟨i, p⟩ : Σ i₀ : Fin n, {q // q ∈ subPlans i₀}) = x₀ then (1 : ℝ) else 0) *
        Y (.inr (.inr (.inr x₀)))) =
      Y (.inr (.inr (.inr ⟨i, p⟩))) := by
    rw [Fintype.sum_eq_single (⟨i, p⟩ : Σ i₀ : Fin n, {q // q ∈ subPlans i₀})
      fun x₀ hne ↦ by simp [Ne.symm hne]]
    simp
  rw [h1, h2, h3]
  ring

private lemma rmpMatrix_transpose_mulVec_globalZ {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (Y : RmpRow P subPlans → ℝ) (l : Fin q) :
    ((rmpMatrix P subPlans)ᵀ *ᵥ Y) (.inr (.inl l)) =
      ∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.globalCoeffZ s j l * Y (.inl ⟨s, j⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_rmpRow]
  simp [rmpMatrix]

private lemma rmpMatrix_transpose_mulVec_globalR {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (Y : RmpRow P subPlans → ℝ) (m : Fin r) :
    ((rmpMatrix P subPlans)ᵀ *ᵥ Y) (.inr (.inr m)) =
      ∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.globalCoeffR s j m * Y (.inl ⟨s, j⟩) := by
  rw [Matrix.mulVec, dotProduct, sum_rmpRow]
  simp [rmpMatrix]

private lemma rmpCost_dotProduct_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) :
    rmpCost P subPlans ⬝ᵥ X =
      (∑ i : Fin n, ∑ p : {q // q ∈ subPlans i}, planCost P i p.1 * X (.inl ⟨i, p⟩)) +
        (∑ l : Fin q, P.globalCostZ l * X (.inr (.inl l))) +
        (∑ m : Fin r, P.globalCostR m * X (.inr (.inr m))) := by
  rw [dotProduct, sum_rmpVar]
  rfl

private lemma rmpRhs_dotProduct_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (Y : RmpRow P subPlans → ℝ) :
    rmpRhs P subPlans ⬝ᵥ Y =
      (∑ s : Fin S, ∑ j : Fin (P.couplingRows s), P.rhs s j * Y (.inl ⟨s, j⟩)) +
        ∑ i : Fin n, (Y (.inr (.inl i)) - Y (.inr (.inr (.inl i)))) := by
  rw [dotProduct, sum_rmpRow]
  simp only [rmpRhs, one_mul, neg_one_mul, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, Finset.sum_sub_distrib, add_sub_assoc]

private lemma rmpToZ_eq_zero_of_not_mem {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) {i : Fin n} {p : SegmentPlan (P.allocSet i)}
    (hp : p ∉ subPlans i) :
    rmpToZ P subPlans X i p = 0 :=
  dite_eq_right hp

private lemma sum_subPlans_rmpToZ_eq {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) (i : Fin n) (g : SegmentPlan (P.allocSet i) → ℝ → ℝ) :
    (∑ p ∈ subPlans i, g p (rmpToZ P subPlans X i p)) =
      ∑ p : {q // q ∈ subPlans i}, g p.1 (X (.inl ⟨i, p⟩)) := by
  rw [← Finset.sum_coe_sort (subPlans i) fun p ↦ g p (rmpToZ P subPlans X i p)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [rmpToZ, dite_eq_left p.2]

private lemma isUnrestrictedIneqPrimalFeasible_rmpPrimalVec
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rmpMatrix P subPlans) (rmpRhs P subPlans) (rmpPrimalVec P subPlans z yZ yR) := by
  rintro (⟨s, j⟩ | i₀ | i₀ | ⟨i₀, p₀⟩)
  · rw [rmpMatrix_mulVec_coupling, rmpRhs]
    have hle := hz.le_coupling_subPlans s j
    have hconv : ∀ i : Fin n,
        (∑ p : {q // q ∈ subPlans i},
          (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * z i p.1) =
        ∑ p ∈ subPlans i,
          (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p := fun i ↦
      Finset.sum_coe_sort (subPlans i) fun p ↦
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p
    simp only [rmpPrimalVec]
    rw [Finset.sum_congr rfl fun i _ ↦ hconv i]
    exact hle
  · rw [rmpMatrix_mulVec_convLow, rmpRhs]
    change 1 ≤ ∑ p : {q // q ∈ subPlans i₀}, z i₀ p.1
    rw [Finset.sum_coe_sort (subPlans i₀) fun p ↦ z i₀ p, hz.sum_subPlans_eq_one i₀]
  · rw [rmpMatrix_mulVec_convHigh, rmpRhs]
    change -1 ≤ -∑ p : {q // q ∈ subPlans i₀}, z i₀ p.1
    rw [Finset.sum_coe_sort (subPlans i₀) fun p ↦ z i₀ p, hz.sum_subPlans_eq_one i₀]
  · rw [rmpMatrix_mulVec_nonneg, rmpRhs]
    exact hz.nonneg i₀ p₀.1

private lemma rmpCost_dotProduct_rmpPrimalVec
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ}
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    rmpCost P subPlans ⬝ᵥ rmpPrimalVec P subPlans z yZ yR = masterObjective P z yZ yR := by
  rw [rmpCost_dotProduct_eq, masterObjective_eq_sum_subPlans P hzero yZ yR]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_coe_sort (subPlans i) fun p ↦ planCost P i p * z i p

private lemma isRestrictedLPFeasible_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {X : RmpVar P subPlans → ℝ}
    (hX : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (rmpMatrix P subPlans) (rmpRhs P subPlans) X) :
    IsRestrictedLPFeasible P subPlans
      (rmpToZ P subPlans X) (rmpToYZ P subPlans X) (rmpToYR P subPlans X) := by
  refine isRestrictedLPFeasible_iff_sum_subPlans.mpr ⟨fun i p ↦ ?_,
    fun i p hp ↦ rmpToZ_eq_zero_of_not_mem X hp, fun i ↦ ?_, fun s j ↦ ?_⟩
  · by_cases hp : p ∈ subPlans i
    · rw [rmpToZ, dite_eq_left hp]
      have hi := hX.le_mulVec (.inr (.inr (.inr ⟨i, ⟨p, hp⟩⟩)))
      rwa [rmpMatrix_mulVec_nonneg, rmpRhs] at hi
    · rw [rmpToZ, dite_eq_right hp]
  · rw [sum_subPlans_rmpToZ_eq X i fun _ v ↦ v]
    have hlow := hX.le_mulVec (.inr (.inl i))
    have hhigh := hX.le_mulVec (.inr (.inr (.inl i)))
    rw [rmpMatrix_mulVec_convLow, rmpRhs] at hlow
    rw [rmpMatrix_mulVec_convHigh, rmpRhs] at hhigh
    linarith
  · have hc := hX.le_mulVec (.inl ⟨s, j⟩)
    rw [rmpMatrix_mulVec_coupling, rmpRhs] at hc
    have hconv : ∀ i : Fin n,
        (∑ p ∈ subPlans i,
          (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * rmpToZ P subPlans X i p) =
        ∑ p : {q // q ∈ subPlans i},
          (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * X (.inl ⟨i, p⟩) := fun i ↦
      sum_subPlans_rmpToZ_eq X i fun p v ↦
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * v
    simp_rw [hconv]
    exact hc

private lemma masterObjective_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (X : RmpVar P subPlans → ℝ) :
    masterObjective P (rmpToZ P subPlans X) (rmpToYZ P subPlans X) (rmpToYR P subPlans X) =
      rmpCost P subPlans ⬝ᵥ X := by
  rw [masterObjective_eq_sum_subPlans P (fun _ _ hp ↦ rmpToZ_eq_zero_of_not_mem X hp),
    rmpCost_dotProduct_eq]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact sum_subPlans_rmpToZ_eq X i fun p v ↦ planCost P i p * v

private lemma isUnrestrictedIneqPrimalOptimal_rmpPrimalVec
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (rmpMatrix P subPlans) (rmpRhs P subPlans) (rmpCost P subPlans)
      (rmpPrimalVec P subPlans z yZ yR) := by
  refine ⟨isUnrestrictedIneqPrimalFeasible_rmpPrimalVec hz.isRestrictedLPFeasible,
    fun X hX ↦ ?_⟩
  rw [rmpCost_dotProduct_rmpPrimalVec
    (fun _ _ hp ↦ hz.isRestrictedLPFeasible.eq_zero_of_not_mem hp), ← masterObjective_rmpTo X]
  exact hz.le_objective (isRestrictedLPFeasible_rmpTo hX)

private lemma isRestrictedLPOptimal_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {X : RmpVar P subPlans → ℝ}
    (hX : LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (rmpMatrix P subPlans) (rmpRhs P subPlans) (rmpCost P subPlans) X) :
    IsRestrictedLPOptimal P subPlans
      (rmpToZ P subPlans X) (rmpToYZ P subPlans X) (rmpToYR P subPlans X) := by
  refine isRestrictedLPOptimal_iff.mpr
    ⟨isRestrictedLPFeasible_rmpTo hX.isUnrestrictedIneqPrimalFeasible,
      fun z' yZ' yR' hz' ↦ ?_⟩
  rw [masterObjective_rmpTo X,
    ← rmpCost_dotProduct_rmpPrimalVec (fun _ _ hp ↦ hz'.eq_zero_of_not_mem hp)]
  exact hX.le_dotProduct (isUnrestrictedIneqPrimalFeasible_rmpPrimalVec hz')

private lemma isRestrictedDualFeasible_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {Y : RmpRow P subPlans → ℝ}
    (hY : LinearProgramming.IsUnrestrictedIneqDualFeasible
      (rmpMatrix P subPlans) (rmpCost P subPlans) Y) :
    IsRestrictedDualFeasible P subPlans (rmpToLam P subPlans Y) (rmpToMu P subPlans Y) := by
  have hT := hY.transpose_mulVec_eq
  refine isRestrictedDualFeasible_iff.mpr ⟨fun s j ↦ hY.nonneg (.inl ⟨s, j⟩),
    fun i p hp ↦ ?_, fun l ↦ ?_, fun m ↦ ?_⟩
  · have hrow := congrFun hT (.inl ⟨i, ⟨p, hp⟩⟩)
    rw [rmpMatrix_transpose_mulVec_plan, rmpCost] at hrow
    have hnonneg := hY.nonneg (.inr (.inr (.inr ⟨i, ⟨p, hp⟩⟩)))
    have hcomm : (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * Y (.inl ⟨s, j⟩)) =
        ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          Y (.inl ⟨s, j⟩) * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k :=
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hcomm] at hrow
    rw [reducedCost_apply]
    dsimp only [rmpToLam, rmpToMu]
    linarith
  · have hrow := congrFun hT (.inr (.inl l))
    rw [rmpMatrix_transpose_mulVec_globalZ, rmpCost] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · have hrow := congrFun hT (.inr (.inr m))
    rw [rmpMatrix_transpose_mulVec_globalR, rmpCost] at hrow
    rw [← hrow]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma masterDualObjective_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (Y : RmpRow P subPlans → ℝ) :
    masterDualObjective P (rmpToLam P subPlans Y) (rmpToMu P subPlans Y) =
      rmpRhs P subPlans ⬝ᵥ Y := by
  rw [masterDualObjective_apply, rmpRhs_dotProduct_eq]
  rfl

private lemma isUnrestrictedIneqDualFeasible_rmpDualVec
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu) :
    LinearProgramming.IsUnrestrictedIneqDualFeasible
      (rmpMatrix P subPlans) (rmpCost P subPlans) (rmpDualVec P subPlans lam mu) := by
  refine LinearProgramming.isUnrestrictedIneqDualFeasible_iff.mpr ⟨?_, ?_⟩
  · ext (⟨i, p⟩ | l | m)
    · rw [rmpMatrix_transpose_mulVec_plan, rmpCost]
      simp only [rmpDualVec]
      have hmax : max (mu i) 0 - max (-mu i) 0 = mu i := by
        rcases le_total 0 (mu i) with hi | hi
        · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
        · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]
      have hcomm : (∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
          (∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k) * lam s j) =
          ∑ s : Fin S, ∑ j : Fin (P.couplingRows s),
            lam s j * ∑ k : Fin (d i s), P.allocCoeff s j i k * (p.1 s).1 k :=
        Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [reducedCost_apply, hcomm]
      linarith
    · rw [rmpMatrix_transpose_mulVec_globalZ, rmpCost]
      simp only [rmpDualVec]
      have hz := hlam.globalZ_eq l
      rw [← hz]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    · rw [rmpMatrix_transpose_mulVec_globalR, rmpCost]
      simp only [rmpDualVec]
      have hr := hlam.globalR_eq m
      rw [← hr]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rintro (⟨s, j⟩ | i | i | ⟨i, p⟩)
    · exact hlam.nonneg_lam s j
    · exact le_max_right _ _
    · exact le_max_right _ _
    · exact hlam.nonneg_reducedCost i p.1 p.2

private lemma rmpRhs_dotProduct_rmpDualVec
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (lam : ∀ s, Fin (P.couplingRows s) → ℝ) (mu : Fin n → ℝ) :
    rmpRhs P subPlans ⬝ᵥ rmpDualVec P subPlans lam mu = masterDualObjective P lam mu := by
  rw [rmpRhs_dotProduct_eq, masterDualObjective_apply]
  simp only [rmpDualVec]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases le_total 0 (mu i) with hi | hi
  · rw [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), sub_zero]
  · rw [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), zero_sub, neg_neg]

private lemma isRestrictedDualOptimal_rmpTo
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {Y : RmpRow P subPlans → ℝ}
    (hY : LinearProgramming.IsUnrestrictedIneqDualOptimal
      (rmpMatrix P subPlans) (rmpRhs P subPlans) (rmpCost P subPlans) Y) :
    IsRestrictedDualOptimal P subPlans (rmpToLam P subPlans Y) (rmpToMu P subPlans Y) := by
  refine ⟨isRestrictedDualFeasible_rmpTo hY.isUnrestrictedIneqDualFeasible,
    fun lam' mu' hlam' ↦ ?_⟩
  rw [masterDualObjective_rmpTo Y, ← rmpRhs_dotProduct_rmpDualVec lam' mu']
  exact hY.dotProduct_le (isUnrestrictedIneqDualFeasible_rmpDualVec hlam')

/-- **Strong LP duality for the restricted master problem (dual attainment)**: every restricted
master LP optimal solution `(z, yZ, yR)` admits a restricted dual optimal pair `(lam, mu)` with
equal objective value. -/
theorem exists_rmp_dualOptimal_of_isRestrictedLPOptimal
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR) :
    ∃ lam mu, IsRestrictedDualOptimal P subPlans lam mu ∧
      masterDualObjective P lam mu = masterObjective P z yZ yR := by
  obtain ⟨Y, hY, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      (isUnrestrictedIneqPrimalOptimal_rmpPrimalVec hz)
  rw [rmpCost_dotProduct_rmpPrimalVec
      (fun _ _ hp ↦ hz.isRestrictedLPFeasible.eq_zero_of_not_mem hp),
    ← masterDualObjective_rmpTo Y] at hEq
  exact ⟨rmpToLam P subPlans Y, rmpToMu P subPlans Y, isRestrictedDualOptimal_rmpTo hY, hEq⟩

/-- **Strong LP duality for the restricted master problem (simultaneous primal–dual attainment from
boundedness below)**: whenever the restricted master LP over `subPlans` is primal feasible and its
objective image is bounded below, both primal and dual attain optimality with zero duality gap. -/
theorem exists_rmp_primalOptimal_and_dualOptimal_of_bddBelow
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (hfeas : ∃ z yZ yR, IsRestrictedLPFeasible P subPlans z yZ yR)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR,
      IsRestrictedLPFeasible P subPlans z yZ yR ∧ masterObjective P z yZ yR = v}) :
    ∃ z yZ yR lam mu,
      IsRestrictedLPOptimal P subPlans z yZ yR ∧
      IsRestrictedDualOptimal P subPlans lam mu ∧
      masterObjective P z yZ yR = masterDualObjective P lam mu := by
  obtain ⟨z₀, yZ₀, yR₀, hz₀⟩ := hfeas
  obtain ⟨δ, hδ⟩ := hbdd
  have hbddRmp : BddBelow ((rmpCost P subPlans ⬝ᵥ ·) ''
      {X | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (rmpMatrix P subPlans) (rmpRhs P subPlans) X}) :=
    ⟨δ, by
      rintro _ ⟨X, hX, rfl⟩
      change δ ≤ rmpCost P subPlans ⬝ᵥ X
      rw [← masterObjective_rmpTo X]
      exact hδ ⟨rmpToZ P subPlans X, rmpToYZ P subPlans X, rmpToYR P subPlans X,
        isRestrictedLPFeasible_rmpTo hX, rfl⟩⟩
  obtain ⟨X, Y, hX, hY, hEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨rmpPrimalVec P subPlans z₀ yZ₀ yR₀, isUnrestrictedIneqPrimalFeasible_rmpPrimalVec hz₀⟩
      hbddRmp
  rw [← masterObjective_rmpTo X, ← masterDualObjective_rmpTo Y] at hEq
  exact ⟨rmpToZ P subPlans X, rmpToYZ P subPlans X, rmpToYR P subPlans X,
    rmpToLam P subPlans Y, rmpToMu P subPlans Y,
    isRestrictedLPOptimal_rmpTo hX, isRestrictedDualOptimal_rmpTo hY, hEq⟩

/-- **Strong LP duality for the restricted master problem (simultaneous primal–dual attainment from
joint feasibility)**: whenever the restricted master LP over `subPlans` is both primal and dual
feasible, both primal and dual attain optimality with zero duality gap. -/
theorem exists_rmp_primalOptimal_and_dualOptimal_of_feasible
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (hP : ∃ z yZ yR, IsRestrictedLPFeasible P subPlans z yZ yR)
    (hD : ∃ lam mu, IsRestrictedDualFeasible P subPlans lam mu) :
    ∃ z yZ yR lam mu,
      IsRestrictedLPOptimal P subPlans z yZ yR ∧
      IsRestrictedDualOptimal P subPlans lam mu ∧
      masterObjective P z yZ yR = masterDualObjective P lam mu := by
  obtain ⟨lam₀, mu₀, hlam₀⟩ := hD
  refine exists_rmp_primalOptimal_and_dualOptimal_of_bddBelow hP
    ⟨masterDualObjective P lam₀ mu₀, ?_⟩
  rintro _ ⟨z, yZ, yR, hz, rfl⟩
  exact rmp_weak_duality hz hlam₀

end StrongDuality

/-! ### 4. Column generation optimality criterion and finite convergence -/

section ColumnGenerationConvergence

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

/-- **Column generation optimality criterion**: if `(z, yZ, yR)` is optimal for the restricted
master LP over `subPlans`, `(lam, mu)` is dual optimal for the restricted master LP over `subPlans`
with equal objective value, and every segment plan `p` has nonnegative reduced cost
`0 ≤ reducedCost P lam mu i p`, then `(z, yZ, yR)` is globally optimal for the full master LP. -/
theorem isMasterLPOptimal_of_nonneg_reducedCost
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR)
    (hlam : IsRestrictedDualOptimal P subPlans lam mu)
    (heq : masterObjective P z yZ yR = masterDualObjective P lam mu)
    (hrc : ∀ i p, 0 ≤ reducedCost P lam mu i p) :
    IsMasterLPOptimal P z yZ yR := by
  have hfullFeas : IsMasterLPFeasible P z yZ yR :=
    hz.isRestrictedLPFeasible.to_isMasterLPFeasible
  have hfullDual : IsFullDualFeasible P lam mu :=
    isFullDualFeasible_iff.mpr
      ⟨hlam.isRestrictedDualFeasible.nonneg_lam, hrc,
        hlam.isRestrictedDualFeasible.globalZ_eq, hlam.isRestrictedDualFeasible.globalR_eq⟩
  exact isMasterLPOptimal_iff.mpr ⟨hfullFeas, fun z' yZ' yR' hz' ↦
    heq.trans_le (fullMaster_weak_duality hz' hfullDual)⟩

/-- Under the hypotheses of the column generation optimality criterion, `(lam, mu)` is also
globally dual optimal for the full master LP. -/
theorem isFullDualOptimal_of_nonneg_reducedCost
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR)
    (hlam : IsRestrictedDualOptimal P subPlans lam mu)
    (heq : masterObjective P z yZ yR = masterDualObjective P lam mu)
    (hrc : ∀ i p, 0 ≤ reducedCost P lam mu i p) :
    IsFullDualOptimal P lam mu := by
  have hfullFeas : IsMasterLPFeasible P z yZ yR :=
    hz.isRestrictedLPFeasible.to_isMasterLPFeasible
  have hfullDual : IsFullDualFeasible P lam mu :=
    isFullDualFeasible_iff.mpr
      ⟨hlam.isRestrictedDualFeasible.nonneg_lam, hrc,
        hlam.isRestrictedDualFeasible.globalZ_eq, hlam.isRestrictedDualFeasible.globalR_eq⟩
  exact ⟨hfullDual, fun lam' mu' hlam' ↦
    (fullMaster_weak_duality hfullFeas hlam').trans_eq heq⟩

/-- **Pricing-pivot exclusion**: for any restricted dual feasible pair `(lam, mu)` over
`subPlans`, any plan `p` with strictly negative reduced cost `reducedCost P lam mu i p < 0` cannot
already belong to `subPlans i`. -/
theorem not_mem_subPlans_of_neg_reducedCost
    {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {lam : ∀ s, Fin (P.couplingRows s) → ℝ} {mu : Fin n → ℝ}
    (hlam : IsRestrictedDualFeasible P subPlans lam mu)
    {i : Fin n} {p : SegmentPlan (P.allocSet i)}
    (hneg : reducedCost P lam mu i p < 0) :
    p ∉ subPlans i :=
  fun hp ↦ absurd (hlam.nonneg_reducedCost i p hp) (not_le.mpr hneg)

private theorem sum_card_lt_of_pivot {P : BlockAllocationProgram n S q r d}
    {subPlans subPlans' : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (hsub : ∀ i', subPlans i' ⊆ subPlans' i')
    {i : Fin n} {p : SegmentPlan (P.allocSet i)}
    (hp_not : p ∉ subPlans i) (hp_in : p ∈ subPlans' i) :
    (∑ i' : Fin n, (subPlans i').card) + 1 ≤ ∑ i' : Fin n, (subPlans' i').card := by
  have hle : ∀ i', (subPlans i').card ≤ (subPlans' i').card := fun i' ↦
    Finset.card_le_card (hsub i')
  have hlt : (subPlans i).card + 1 ≤ (subPlans' i).card := by
    have hsubi : insert p (subPlans i) ⊆ subPlans' i :=
      Finset.insert_subset_iff.mpr ⟨hp_in, hsub i⟩
    have hcard := Finset.card_le_card hsubi
    rwa [Finset.card_insert_of_notMem hp_not] at hcard
  have hsplit1 : (∑ i' : Fin n, (subPlans i').card) =
      (∑ i' ∈ Finset.univ.erase i, (subPlans i').card) + (subPlans i).card :=
    (Finset.sum_erase_add Finset.univ (fun i' ↦ (subPlans i').card) (Finset.mem_univ i)).symm
  have hsplit2 : (∑ i' : Fin n, (subPlans' i').card) =
      (∑ i' ∈ Finset.univ.erase i, (subPlans' i').card) + (subPlans' i).card :=
    (Finset.sum_erase_add Finset.univ (fun i' ↦ (subPlans' i').card) (Finset.mem_univ i)).symm
  have herase : (∑ i' ∈ Finset.univ.erase i, (subPlans i').card) ≤
      ∑ i' ∈ Finset.univ.erase i, (subPlans' i').card :=
    Finset.sum_le_sum fun i' _ ↦ hle i'
  omega

private theorem sum_card_le_sum_fintype_card (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))) :
    (∑ i : Fin n, (subPlans i).card) ≤
      ∑ i : Fin n, Fintype.card (SegmentPlan (P.allocSet i)) :=
  Finset.sum_le_sum fun i _ ↦ Finset.card_le_univ (subPlans i)

private theorem columnGeneration_finite_convergence_aux
    (P : BlockAllocationProgram n S q r d)
    (subPlansSeq : ℕ → ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR, IsMasterLPFeasible P z yZ yR ∧
      masterObjective P z yZ yR = v})
    (hpivot : ∀ t z yZ yR lam mu,
      IsRestrictedLPOptimal P (subPlansSeq t) z yZ yR →
      IsRestrictedDualOptimal P (subPlansSeq t) lam mu →
      masterObjective P z yZ yR = masterDualObjective P lam mu →
      (∃ i p, reducedCost P lam mu i p < 0) →
      ∃ i p, reducedCost P lam mu i p < 0 ∧
        (∀ i', subPlansSeq t i' ⊆ subPlansSeq (t + 1) i') ∧
        p ∈ subPlansSeq (t + 1) i) :
    ∀ k t : ℕ,
      (∃ z yZ yR, IsRestrictedLPFeasible P (subPlansSeq t) z yZ yR) →
      (∑ i : Fin n, Fintype.card (SegmentPlan (P.allocSet i))) -
          (∑ i : Fin n, (subPlansSeq t i).card) ≤ k →
      ∃ t' ≥ t,
        t' - t ≤ (∑ i : Fin n, Fintype.card (SegmentPlan (P.allocSet i))) -
          (∑ i : Fin n, (subPlansSeq t i).card) ∧
        ∃ z yZ yR, IsRestrictedLPFeasible P (subPlansSeq t') z yZ yR ∧
          IsMasterLPOptimal P z yZ yR := by
  intro k
  induction k with
  | zero =>
    intro t hfeas hk
    have hbdd_t : BddBelow {v : ℝ | ∃ z yZ yR,
        IsRestrictedLPFeasible P (subPlansSeq t) z yZ yR ∧ masterObjective P z yZ yR = v} := by
      obtain ⟨δ, hδ⟩ := hbdd
      exact ⟨δ, by
        rintro v ⟨z, yZ, yR, hz, rfl⟩
        exact hδ ⟨z, yZ, yR, hz.to_isMasterLPFeasible, rfl⟩⟩
    obtain ⟨z, yZ, yR, lam, mu, hz, hlam, hEq⟩ :=
      exists_rmp_primalOptimal_and_dualOptimal_of_bddBelow hfeas hbdd_t
    by_cases hrc : ∀ i p, 0 ≤ reducedCost P lam mu i p
    · exact ⟨t, le_rfl, by omega, z, yZ, yR, hz.isRestrictedLPFeasible,
        isMasterLPOptimal_of_nonneg_reducedCost hz hlam hEq hrc⟩
    · push Not at hrc
      obtain ⟨i, p, hneg, hsub, hp_in⟩ := hpivot t z yZ yR lam mu hz hlam hEq hrc
      have hp_not := not_mem_subPlans_of_neg_reducedCost hlam.isRestrictedDualFeasible hneg
      have hlt := sum_card_lt_of_pivot hsub hp_not hp_in
      have hle := sum_card_le_sum_fintype_card P (subPlansSeq (t + 1))
      omega
  | succ k ih =>
    intro t hfeas hk
    have hbdd_t : BddBelow {v : ℝ | ∃ z yZ yR,
        IsRestrictedLPFeasible P (subPlansSeq t) z yZ yR ∧ masterObjective P z yZ yR = v} := by
      obtain ⟨δ, hδ⟩ := hbdd
      exact ⟨δ, by
        rintro v ⟨z, yZ, yR, hz, rfl⟩
        exact hδ ⟨z, yZ, yR, hz.to_isMasterLPFeasible, rfl⟩⟩
    obtain ⟨z, yZ, yR, lam, mu, hz, hlam, hEq⟩ :=
      exists_rmp_primalOptimal_and_dualOptimal_of_bddBelow hfeas hbdd_t
    by_cases hrc : ∀ i p, 0 ≤ reducedCost P lam mu i p
    · exact ⟨t, le_rfl, by omega, z, yZ, yR, hz.isRestrictedLPFeasible,
        isMasterLPOptimal_of_nonneg_reducedCost hz hlam hEq hrc⟩
    · push Not at hrc
      obtain ⟨i, p, hneg, hsub, hp_in⟩ := hpivot t z yZ yR lam mu hz hlam hEq hrc
      have hp_not := not_mem_subPlans_of_neg_reducedCost hlam.isRestrictedDualFeasible hneg
      have hlt := sum_card_lt_of_pivot hsub hp_not hp_in
      have hle := sum_card_le_sum_fintype_card P (subPlansSeq (t + 1))
      obtain ⟨z₀, yZ₀, yR₀, hz₀⟩ := hfeas
      have hfeas_next : ∃ z' yZ' yR', IsRestrictedLPFeasible P (subPlansSeq (t + 1)) z' yZ' yR' :=
        ⟨z₀, yZ₀, yR₀, hz₀.mono hsub⟩
      have hk_next : (∑ i' : Fin n, Fintype.card (SegmentPlan (P.allocSet i'))) -
          (∑ i' : Fin n, (subPlansSeq (t + 1) i').card) ≤ k := by omega
      obtain ⟨t', ht', hbound, z', yZ', yR', hz', hopt'⟩ := ih (t + 1) hfeas_next hk_next
      refine ⟨t', by omega, ?_, z', yZ', yR', hz', hopt'⟩
      omega

/-- **Finite convergence of column generation**: starting from any RMP-feasible initial plan family
`subPlansSeq 0` for a bounded-below full master LP, any column-generation sequence that pivots on a
negative reduced-cost column whenever one exists terminates in at most
`(∑ i, Fintype.card (SegmentPlan (P.allocSet i))) - ∑ i, (subPlansSeq 0 i).card` steps at an exact
global optimum of the full master LP. -/
theorem columnGeneration_finite_convergence
    (P : BlockAllocationProgram n S q r d)
    (subPlansSeq : ℕ → ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (hfeas : ∃ z yZ yR, IsRestrictedLPFeasible P (subPlansSeq 0) z yZ yR)
    (hbdd : BddBelow {v : ℝ | ∃ z yZ yR, IsMasterLPFeasible P z yZ yR ∧
      masterObjective P z yZ yR = v})
    (hpivot : ∀ t z yZ yR lam mu,
      IsRestrictedLPOptimal P (subPlansSeq t) z yZ yR →
      IsRestrictedDualOptimal P (subPlansSeq t) lam mu →
      masterObjective P z yZ yR = masterDualObjective P lam mu →
      (∃ i p, reducedCost P lam mu i p < 0) →
      ∃ i p, reducedCost P lam mu i p < 0 ∧
        (∀ i', subPlansSeq t i' ⊆ subPlansSeq (t + 1) i') ∧
        p ∈ subPlansSeq (t + 1) i) :
    ∃ t ≤ (∑ i : Fin n, Fintype.card (SegmentPlan (P.allocSet i))) -
        ∑ i : Fin n, (subPlansSeq 0 i).card,
      ∃ z yZ yR, IsRestrictedLPFeasible P (subPlansSeq t) z yZ yR ∧
        IsMasterLPOptimal P z yZ yR := by
  obtain ⟨t, _, hbound, z, yZ, yR, hz, hopt⟩ :=
    columnGeneration_finite_convergence_aux P subPlansSeq hbdd hpivot
      ((∑ i : Fin n, Fintype.card (SegmentPlan (P.allocSet i))) -
        ∑ i : Fin n, (subPlansSeq 0 i).card)
      0 hfeas le_rfl
  exact ⟨t, by simpa using hbound, z, yZ, yR, hz, hopt⟩

/-- Concrete non-degenerate `n = 2, S = 2` column-generation witness exhibiting a negative
reduced-cost pricing pivot (`p₁ ∉ subPlans₀ 0`), strict objective improvement across two pivots,
and certification of global full-master LP optimality via nonnegative reduced costs. -/
private theorem exists_nontrivial_columnGeneration_witness :
    ∃ (P : BlockAllocationProgram 2 2 1 1 (fun _ _ ↦ 1))
      (subPlans₀ subPlans₁ : ∀ i, Finset (SegmentPlan (P.allocSet i)))
      (z₀ : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ₀ : Fin 1 → ℝ) (yR₀ : Fin 1 → ℝ)
      (lam₀ : ∀ s, Fin (P.couplingRows s) → ℝ) (mu₀ : Fin 2 → ℝ)
      (pNew : SegmentPlan (P.allocSet 0))
      (z₁ : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ₁ : Fin 1 → ℝ) (yR₁ : Fin 1 → ℝ)
      (lam₁ : ∀ s, Fin (P.couplingRows s) → ℝ) (mu₁ : Fin 2 → ℝ),
      IsRestrictedLPOptimal P subPlans₀ z₀ yZ₀ yR₀ ∧
      IsRestrictedDualOptimal P subPlans₀ lam₀ mu₀ ∧
      masterObjective P z₀ yZ₀ yR₀ = masterDualObjective P lam₀ mu₀ ∧
      reducedCost P lam₀ mu₀ 0 pNew < 0 ∧
      pNew ∉ subPlans₀ 0 ∧
      subPlans₁ = Function.update subPlans₀ 0 (insert pNew (subPlans₀ 0)) ∧
      IsRestrictedLPOptimal P subPlans₁ z₁ yZ₁ yR₁ ∧
      IsRestrictedDualOptimal P subPlans₁ lam₁ mu₁ ∧
      masterObjective P z₁ yZ₁ yR₁ = masterDualObjective P lam₁ mu₁ ∧
      masterObjective P z₁ yZ₁ yR₁ < masterObjective P z₀ yZ₀ yR₀ ∧
      (∀ i p, 0 ≤ reducedCost P lam₁ mu₁ i p) ∧
      IsMasterLPOptimal P z₁ yZ₁ yR₁ := by
  classical
  let v0 : Fin 1 → ℝ := fun _ ↦ 0
  let v1 : Fin 1 → ℝ := fun _ ↦ 1
  let P : BlockAllocationProgram 2 2 1 1 (fun _ _ ↦ 1) :=
    { allocSet := fun _ _ ↦ {v0, v1}
      couplingRows := fun _ ↦ 1
      allocCoeff := fun _ _ _ _ ↦ 1
      globalCoeffZ := fun s _ _ ↦ if s = 0 then 1 else 0
      globalCoeffR := fun s _ _ ↦ if s = 1 then 1 else 0
      rhs := fun _ _ ↦ 2
      allocCost := fun _ _ u ↦ 2 * u 0
      globalCostZ := fun _ ↦ 2
      globalCostR := fun _ ↦ 2
      planTrajectoryCost := fun i u ↦
        if i = 0 then -3 * u 0 0 * u 1 0 else 0 }
  have hv0 : ∀ i s, v0 ∈ P.allocSet i s := fun _ _ ↦ by simp [P]
  have hv1 : ∀ i s, v1 ∈ P.allocSet i s := fun _ _ ↦ by simp [P]
  let pZero : ∀ i, SegmentPlan (P.allocSet i) := fun i _ ↦ ⟨v0, hv0 i _⟩
  let pOne : ∀ i, SegmentPlan (P.allocSet i) := fun i _ ↦ ⟨v1, hv1 i _⟩
  have hpNe : pOne 0 ≠ pZero 0 := fun h ↦ by
    have h0 := congrFun (Subtype.ext_iff.mp (congrFun h 0)) 0
    norm_num [pOne, pZero, v0, v1] at h0
  let subPlans₀ : ∀ i, Finset (SegmentPlan (P.allocSet i)) := fun i ↦ {pZero i}
  let z₀ : ∀ i, SegmentPlan (P.allocSet i) → ℝ := fun i p ↦ if p = pZero i then 1 else 0
  let yZ₀ : Fin 1 → ℝ := fun _ ↦ 2
  let yR₀ : Fin 1 → ℝ := fun _ ↦ 2
  let lam₀ : ∀ s, Fin (P.couplingRows s) → ℝ := fun _ _ ↦ 2
  let mu₀ : Fin 2 → ℝ := fun _ ↦ 0
  have hz₀Feas : IsRestrictedLPFeasible P subPlans₀ z₀ yZ₀ yR₀ := by
    refine isRestrictedLPFeasible_iff_sum_subPlans.mpr ⟨fun i p ↦ ?_, fun i p hp ↦ ?_,
      fun i ↦ ?_, fun s j ↦ ?_⟩
    · simp only [z₀]; split_ifs <;> norm_num
    · have hne : p ≠ pZero i := fun h ↦ hp (by simp [subPlans₀, h])
      simp [z₀, hne]
    · simp [subPlans₀, z₀]
    · fin_cases s <;> fin_cases j <;>
        simp only [P, subPlans₀, Fin.sum_univ_two, Fin.sum_univ_one, Finset.sum_singleton] <;>
        norm_num [z₀, pZero, v0, yZ₀, yR₀]
  have hlam₀Feas : IsRestrictedDualFeasible P subPlans₀ lam₀ mu₀ := by
    refine isRestrictedDualFeasible_iff.mpr ⟨fun s j ↦ ?_, fun i p hp ↦ ?_,
      fun l ↦ ?_, fun m ↦ ?_⟩
    · norm_num [lam₀]
    · have hpEq : p = pZero i := by simpa [subPlans₀] using hp
      subst hpEq
      fin_cases i <;>
        simp only [reducedCost_apply, planCost_apply, P, Fin.sum_univ_two, Fin.sum_univ_one] <;>
        norm_num [pZero, v0, lam₀, mu₀]
    · fin_cases l; simp [P, lam₀]
    · fin_cases m; simp [P, lam₀]
  have heq₀ : masterObjective P z₀ yZ₀ yR₀ = masterDualObjective P lam₀ mu₀ := by
    rw [masterObjective_eq_sum_subPlans P (z := z₀)
        (fun _ _ hp ↦ hz₀Feas.eq_zero_of_not_mem hp) yZ₀ yR₀,
      masterDualObjective_apply]
    simp only [subPlans₀, Fin.sum_univ_two, Fin.sum_univ_one, Finset.sum_singleton, z₀,
      planCost_apply, ↓reduceIte]
    norm_num [P, pZero, v0, yZ₀, yR₀, lam₀, mu₀]
  have hz₀Opt := isRestrictedLPOptimal_of_eq_dualObjective hz₀Feas hlam₀Feas heq₀
  have hlam₀Opt := isRestrictedDualOptimal_of_eq_primalObjective hz₀Feas hlam₀Feas heq₀
  have hneg : reducedCost P lam₀ mu₀ 0 (pOne 0) < 0 := by
    simp only [reducedCost_apply, planCost_apply, P, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [pOne, v1, lam₀, mu₀]
  have hnotMem := not_mem_subPlans_of_neg_reducedCost hlam₀Feas hneg
  let subPlans₁ := Function.update subPlans₀ 0 (insert (pOne 0) (subPlans₀ 0))
  let z₁ : ∀ i, SegmentPlan (P.allocSet i) → ℝ := fun i p ↦
    if i = 0 then (if p = pOne 0 then 1 else 0) else (if p = pZero 1 then 1 else 0)
  let yZ₁ : Fin 1 → ℝ := fun _ ↦ 1
  let yR₁ : Fin 1 → ℝ := fun _ ↦ 1
  let lam₁ : ∀ s, Fin (P.couplingRows s) → ℝ := fun _ _ ↦ 2
  let mu₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then -3 else 0
  have hsub₁0 : subPlans₁ 0 = {pOne 0, pZero 0} := by
    simp [subPlans₁, subPlans₀]
  have hsub₁1 : subPlans₁ 1 = {pZero 1} := by
    simp [subPlans₁, subPlans₀]
  have hz₁Feas : IsRestrictedLPFeasible P subPlans₁ z₁ yZ₁ yR₁ := by
    refine isRestrictedLPFeasible_iff_sum_subPlans.mpr ⟨fun i p ↦ ?_, fun i p hp ↦ ?_,
      fun i ↦ ?_, fun s j ↦ ?_⟩
    · fin_cases i <;> simp only [z₁] <;> split_ifs <;> norm_num
    · fin_cases i <;> dsimp at hp ⊢
      · rw [hsub₁0] at hp
        have h1 : p ≠ pOne 0 := fun h ↦ hp (by simp [h])
        simp [z₁, h1]
      · rw [hsub₁1] at hp
        have h1 : p ≠ pZero 1 := fun h ↦ hp (by simp [h])
        simp [z₁, h1]
    · fin_cases i <;> dsimp
      · rw [hsub₁0, Finset.sum_pair hpNe]
        simp [z₁, hpNe.symm]
      · rw [hsub₁1]
        simp [z₁]
    · fin_cases s <;> fin_cases j <;> dsimp
      · simp only [Fin.sum_univ_two, Fin.sum_univ_one, hsub₁0, hsub₁1, Finset.sum_pair hpNe,
          Finset.sum_singleton, z₁, hpNe.symm, ↓reduceIte]
        norm_num [P, pOne, pZero, v0, v1, yZ₁, yR₁]
      · simp only [Fin.sum_univ_two, Fin.sum_univ_one, hsub₁0, hsub₁1, Finset.sum_pair hpNe,
          Finset.sum_singleton, z₁, hpNe.symm, ↓reduceIte]
        norm_num [P, pOne, pZero, v0, v1, yZ₁, yR₁]
  have hrc₁ : ∀ i p, 0 ≤ reducedCost P lam₁ mu₁ i p := fun i p ↦ by
    have hbin : ∀ s : Fin 2, (p s).1 0 = 0 ∨ (p s).1 0 = 1 := fun s ↦ by
      have hm := (p s).2
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1
      · left; exact congrFun h0 0
      · right; exact congrFun h1 0
    fin_cases i <;> dsimp
    · rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
        simp [P, lam₁, mu₁, h0, h1]
    · rcases hbin 0 with h0 | h0 <;> rcases hbin 1 with h1 | h1 <;>
        simp [P, lam₁, mu₁, h0, h1]
  have hlam₁Feas : IsRestrictedDualFeasible P subPlans₁ lam₁ mu₁ := by
    refine isRestrictedDualFeasible_iff.mpr ⟨fun s j ↦ ?_, fun i p _ ↦ hrc₁ i p,
      fun l ↦ ?_, fun m ↦ ?_⟩
    · norm_num [lam₁]
    · fin_cases l; simp [P, lam₁]
    · fin_cases m; simp [P, lam₁]
  have heq₁ : masterObjective P z₁ yZ₁ yR₁ = masterDualObjective P lam₁ mu₁ := by
    rw [masterObjective_eq_sum_subPlans P (z := z₁)
        (fun _ _ hp ↦ hz₁Feas.eq_zero_of_not_mem hp) yZ₁ yR₁,
      masterDualObjective_apply]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, hsub₁0, hsub₁1, Finset.sum_pair hpNe,
      Finset.sum_singleton, z₁, planCost_apply, hpNe.symm, ↓reduceIte]
    norm_num [P, pOne, pZero, v0, v1, yZ₁, yR₁, lam₁, mu₁]
  have hz₁Opt := isRestrictedLPOptimal_of_eq_dualObjective hz₁Feas hlam₁Feas heq₁
  have hlam₁Opt := isRestrictedDualOptimal_of_eq_primalObjective hz₁Feas hlam₁Feas heq₁
  have himprove : masterObjective P z₁ yZ₁ yR₁ < masterObjective P z₀ yZ₀ yR₀ := by
    rw [heq₀, heq₁]
    simp only [masterDualObjective_apply, P, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [lam₀, mu₀, lam₁, mu₁]
  exact ⟨P, subPlans₀, subPlans₁, z₀, yZ₀, yR₀, lam₀, mu₀, pOne 0,
    z₁, yZ₁, yR₁, lam₁, mu₁, hz₀Opt, hlam₀Opt, heq₀, hneg, hnotMem, rfl,
    hz₁Opt, hlam₁Opt, heq₁, himprove, hrc₁,
    isMasterLPOptimal_of_nonneg_reducedCost hz₁Opt hlam₁Opt heq₁ hrc₁⟩

end ColumnGenerationConvergence

end PaperLib.Optimization.ColumnGeneration
