module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-Partitioning Reformulation and Master Programs for Column Generation

This module develops the foundational definitions and exact set-partitioning reformulation for
multi-segment, multi-epoch block-allocation programs decomposed by segment trajectory plans.

## Main definitions

- `PaperLib.Optimization.ColumnGeneration.SegmentPlan`: composite trajectory plans across epochs,
  with `Fintype`, `DecidableEq`, and `@[ext]` instances.
- `PaperLib.Optimization.ColumnGeneration.BlockAllocationProgram`: multi-segment, multi-epoch
  block-allocation mixed-integer programs with linear coupling constraints and non-separable
  trajectory costs.
- `PaperLib.Optimization.ColumnGeneration.IsPrimalFeasible`,
  `PaperLib.Optimization.ColumnGeneration.primalObjective`,
  `PaperLib.Optimization.ColumnGeneration.IsPrimalOptimal`: natural-variable mixed-integer
  formulation.
- `PaperLib.Optimization.ColumnGeneration.planCost`,
  `PaperLib.Optimization.ColumnGeneration.naturalAlloc`,
  `PaperLib.Optimization.ColumnGeneration.IsRestrictedLPFeasible`,
  `PaperLib.Optimization.ColumnGeneration.IsMasterLPFeasible`,
  `PaperLib.Optimization.ColumnGeneration.IsMasterIntFeasible`,
  `PaperLib.Optimization.ColumnGeneration.masterObjective`,
  `PaperLib.Optimization.ColumnGeneration.IsRestrictedLPOptimal`,
  `PaperLib.Optimization.ColumnGeneration.IsMasterLPOptimal`,
  `PaperLib.Optimization.ColumnGeneration.IsMasterIntOptimal`: restricted and full master LP
  relaxations and the binary set-partitioning master formulation.
- `PaperLib.Optimization.ColumnGeneration.toMasterPlan`,
  `PaperLib.Optimization.ColumnGeneration.toMasterWeights`,
  `PaperLib.Optimization.ColumnGeneration.fromMasterPlan`: bidirectional maps between natural
  allocations and composite plan weights.

## Main results

- `PaperLib.Optimization.ColumnGeneration.exists_unique_plan_of_isMasterIntFeasible`: unique plan
  selection under binary convexity constraints.
- `PaperLib.Optimization.ColumnGeneration.isMasterIntFeasible_toMasterWeights`,
  `PaperLib.Optimization.ColumnGeneration.masterObjective_toMasterWeights`,
  `PaperLib.Optimization.ColumnGeneration.isPrimalFeasible_fromMasterPlan`,
  `PaperLib.Optimization.ColumnGeneration.primalObjective_fromMasterPlan`: feasibility and exact
  objective preservation across the reformulation maps.
- `PaperLib.Optimization.ColumnGeneration.isPrimalOptimal_iff_isMasterIntOptimal`: exact
  equivalence of optimal solutions between natural-variable and set-partitioning master
  mixed-integer formulations.
- `PaperLib.Optimization.ColumnGeneration.sInf_primalObjective_eq_sInf_masterObjective`: equality
  of real infimal optimal values.

## References

- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  DOI: `10.1007/978-3-319-11008-0`.
- C. Barnhart, E. L. Johnson, G. L. Nemhauser, M. W. P. Savelsbergh, and P. H. Vance,
  *Branch-and-Price: Column Generation for Solving Huge Integer Programs*, Operations Research
  46 (1998), 316–329, DOI: `10.1287/opre.46.3.316`.
- F. Vanderbeck, *On Dantzig-Wolfe Decomposition in Integer Programming and Ways to Perform
  Branching in a Branch-and-Price Algorithm*, Operations Research 48 (2000), 111–128,
  DOI: `10.1287/opre.48.1.111.12453`.
- M. E. Lübbecke and J. Desrosiers, *Selected Topics in Column Generation*, Operations Research
  53 (2005), 1007–1023, DOI: `10.1287/opre.1050.0234`.
-/

public section

namespace PaperLib.Optimization.ColumnGeneration

/-! ### 1. Composite segment plans and block-allocation programs -/

section SegmentPlan

/-- A composite trajectory plan for a single segment across `S` decision epochs, selecting an
admissible allocation vector `p s ∈ allocSet s` at each epoch `s : Fin S`. -/
@[expose] def SegmentPlan {S : ℕ} {d : Fin S → ℕ}
    (allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)) : Type :=
  ∀ s : Fin S, {x // x ∈ allocSet s}

@[ext] theorem SegmentPlan.ext {S : ℕ} {d : Fin S → ℕ}
    {allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)}
    {p q : SegmentPlan allocSet} (h : ∀ s, (p s).1 = (q s).1) : p = q :=
  funext fun s ↦ Subtype.ext (h s)

/-- Finite type instance on composite segment plans `SegmentPlan allocSet` inherited from finite
coordinate sets `allocSet s`. -/
noncomputable instance instFintypeSegmentPlan {S : ℕ} {d : Fin S → ℕ}
    (allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)) :
    Fintype (SegmentPlan allocSet) :=
  Pi.instFintype

/-- Decidable equality on composite segment plans `SegmentPlan allocSet`. -/
noncomputable instance instDecidableEqSegmentPlan {S : ℕ} {d : Fin S → ℕ}
    (allocSet : ∀ s : Fin S, Finset (Fin (d s) → ℝ)) :
    DecidableEq (SegmentPlan allocSet) :=
  Classical.decEq _

end SegmentPlan

/-- A multi-segment, multi-epoch block-allocation program with `n` segments, `S` epochs, `q`
integer global variables, `r` continuous global variables, and segment-epoch action dimensions
`d : Fin n → Fin S → ℕ`. -/
structure BlockAllocationProgram (n S q r : ℕ) (d : Fin n → Fin S → ℕ) where
  /-- Finite admissible local allocation set for segment `i` at epoch `s`. -/
  allocSet : ∀ i s, Finset (Fin (d i s) → ℝ)
  /-- Number of linear inter-segment coupling rows at epoch `s`. -/
  couplingRows : Fin S → ℕ
  /-- Coupling constraint coefficient matrix on segment `i` allocations at epoch `s`, row `j`. -/
  allocCoeff : ∀ s, Fin (couplingRows s) → ∀ i, Fin (d i s) → ℝ
  /-- Coupling matrix on integer global variables at epoch `s`, row `j`. -/
  globalCoeffZ : ∀ s, Fin (couplingRows s) → Fin q → ℝ
  /-- Coupling matrix on continuous global variables at epoch `s`, row `j`. -/
  globalCoeffR : ∀ s, Fin (couplingRows s) → Fin r → ℝ
  /-- Lower-bound right-hand side for coupling constraint `(s, j)`. -/
  rhs : ∀ s, Fin (couplingRows s) → ℝ
  /-- Per-epoch resource allocation cost for segment `i` at epoch `s`. -/
  allocCost : ∀ i s, (Fin (d i s) → ℝ) → ℝ
  /-- Linear objective cost vector for integer global variables. -/
  globalCostZ : Fin q → ℝ
  /-- Linear objective cost vector for continuous global variables. -/
  globalCostR : Fin r → ℝ
  /-- Non-separable trajectory cost for segment `i` across all epochs. -/
  planTrajectoryCost : ∀ i, (∀ s, Fin (d i s) → ℝ) → ℝ

/-! ### 2. Natural-variable mixed-integer formulation -/

section NaturalProblem

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

/-- Natural-variable mixed-integer primal feasibility for `P`: every segment allocation
`x i s` lies in `P.allocSet i s`, and every coupling row `(s, j)` satisfies the lower bound
`P.rhs s j`. -/
def IsPrimalFeasible (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  (∀ i s, x i s ∈ P.allocSet i s) ∧
    ∀ s (j : Fin (P.couplingRows s)),
      P.rhs s j ≤
        (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * x i s k) +
          (∑ l : Fin q, P.globalCoeffZ s j l * (yZ l : ℝ)) +
          (∑ m : Fin r, P.globalCoeffR s j m * yR m)

theorem isPrimalFeasible_def (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsPrimalFeasible P x yZ yR =
      ((∀ i s, x i s ∈ P.allocSet i s) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * x i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * (yZ l : ℝ)) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m)) := by rfl

@[grind =] theorem isPrimalFeasible_iff {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsPrimalFeasible P x yZ yR ↔
      (∀ i s, x i s ∈ P.allocSet i s) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * x i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * (yZ l : ℝ)) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) := .rfl

theorem IsPrimalFeasible.mem_allocSet {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hx : IsPrimalFeasible P x yZ yR) (i : Fin n) (s : Fin S) :
    x i s ∈ P.allocSet i s := hx.1 i s

theorem IsPrimalFeasible.le_coupling {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hx : IsPrimalFeasible P x yZ yR) (s : Fin S) (j : Fin (P.couplingRows s)) :
    P.rhs s j ≤
      (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * x i s k) +
        (∑ l : Fin q, P.globalCoeffZ s j l * (yZ l : ℝ)) +
        (∑ m : Fin r, P.globalCoeffR s j m * yR m) := hx.2 s j

/-- Total objective value of a natural-variable solution `(x, yZ, yR)` for `P`. -/
def primalObjective (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : ℝ :=
  (∑ i : Fin n,
    (P.planTrajectoryCost i (fun s ↦ x i s) + ∑ s : Fin S, P.allocCost i s (x i s))) +
    (∑ l : Fin q, P.globalCostZ l * (yZ l : ℝ)) +
    (∑ m : Fin r, P.globalCostR m * yR m)

theorem primalObjective_def (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    primalObjective P x yZ yR =
      (∑ i : Fin n,
        (P.planTrajectoryCost i (fun s ↦ x i s) + ∑ s : Fin S, P.allocCost i s (x i s))) +
        (∑ l : Fin q, P.globalCostZ l * (yZ l : ℝ)) +
        (∑ m : Fin r, P.globalCostR m * yR m) := by rfl

@[simp, grind =] theorem primalObjective_apply (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    primalObjective P x yZ yR =
      (∑ i : Fin n,
        (P.planTrajectoryCost i (fun s ↦ x i s) + ∑ s : Fin S, P.allocCost i s (x i s))) +
        (∑ l : Fin q, P.globalCostZ l * (yZ l : ℝ)) +
        (∑ m : Fin r, P.globalCostR m * yR m) := by rfl

/-- Natural-variable mixed-integer primal optimality for `P`: `(x, yZ, yR)` is primal feasible
and minimizes `primalObjective P` among all primal feasible solutions. -/
def IsPrimalOptimal (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  IsPrimalFeasible P x yZ yR ∧
    ∀ x' yZ' yR', IsPrimalFeasible P x' yZ' yR' →
      primalObjective P x yZ yR ≤ primalObjective P x' yZ' yR'

theorem isPrimalOptimal_def (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsPrimalOptimal P x yZ yR =
      (IsPrimalFeasible P x yZ yR ∧
        ∀ x' yZ' yR', IsPrimalFeasible P x' yZ' yR' →
          primalObjective P x yZ yR ≤ primalObjective P x' yZ' yR') := by rfl

@[grind =] theorem isPrimalOptimal_iff {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsPrimalOptimal P x yZ yR ↔
      IsPrimalFeasible P x yZ yR ∧
        ∀ x' yZ' yR', IsPrimalFeasible P x' yZ' yR' →
          primalObjective P x yZ yR ≤ primalObjective P x' yZ' yR' := .rfl

theorem IsPrimalOptimal.isPrimalFeasible {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hx : IsPrimalOptimal P x yZ yR) : IsPrimalFeasible P x yZ yR := hx.1

theorem IsPrimalOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hx : IsPrimalOptimal P x yZ yR)
    {x' : ∀ i s, Fin (d i s) → ℝ} {yZ' : Fin q → ℤ} {yR' : Fin r → ℝ}
    (hx' : IsPrimalFeasible P x' yZ' yR') :
    primalObjective P x yZ yR ≤ primalObjective P x' yZ' yR' := hx.2 x' yZ' yR' hx'

end NaturalProblem

/-! ### 3. Set-partitioning and restricted master LP formulations -/

section MasterProblem

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

/-- Total cost of a composite segment plan `p : SegmentPlan (P.allocSet i)` for segment `i`. -/
def planCost (P : BlockAllocationProgram n S q r d) (i : Fin n)
    (p : SegmentPlan (P.allocSet i)) : ℝ :=
  P.planTrajectoryCost i (fun s ↦ (p s).1) + ∑ s : Fin S, P.allocCost i s (p s).1

theorem planCost_def (P : BlockAllocationProgram n S q r d) (i : Fin n)
    (p : SegmentPlan (P.allocSet i)) :
    planCost P i p =
      P.planTrajectoryCost i (fun s ↦ (p s).1) + ∑ s : Fin S, P.allocCost i s (p s).1 := by rfl

@[simp, grind =] theorem planCost_apply (P : BlockAllocationProgram n S q r d) (i : Fin n)
    (p : SegmentPlan (P.allocSet i)) :
    planCost P i p =
      P.planTrajectoryCost i (fun s ↦ (p s).1) + ∑ s : Fin S, P.allocCost i s (p s).1 := by rfl

/-- Natural resource allocation vector induced by plan weights `z` for segment `i` at epoch `s`. -/
noncomputable def naturalAlloc (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) :
    Fin (d i s) → ℝ :=
  fun k ↦ ∑ p : SegmentPlan (P.allocSet i), z i p * (p s).1 k

theorem naturalAlloc_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) :
    naturalAlloc P z i s =
      fun k ↦ ∑ p : SegmentPlan (P.allocSet i), z i p * (p s).1 k := by rfl

@[simp, grind =] theorem naturalAlloc_apply (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) (k : Fin (d i s)) :
    naturalAlloc P z i s k = ∑ p : SegmentPlan (P.allocSet i), z i p * (p s).1 k := by rfl

theorem naturalAlloc_eq_sum_subPlans (P : BlockAllocationProgram n S q r d)
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ}
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (i : Fin n) (s : Fin S) (k : Fin (d i s)) :
    naturalAlloc P z i s k = ∑ p ∈ subPlans i, z i p * (p s).1 k := by
  rw [naturalAlloc_apply]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
  rw [hzero i p hp, zero_mul]

theorem sum_allocCoeff_mul_naturalAlloc_eq_sum_subPlans (P : BlockAllocationProgram n S q r d)
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ}
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (s : Fin S) (j : Fin (P.couplingRows s)) (i : Fin n) :
    (∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) =
      ∑ p ∈ subPlans i, (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p := by
  simp_rw [naturalAlloc_eq_sum_subPlans P hzero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem sum_allocCoeff_mul_naturalAlloc_eq_sum_univ (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ)
    (s : Fin S) (j : Fin (P.couplingRows s)) (i : Fin n) :
    (∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) =
      ∑ p : SegmentPlan (P.allocSet i),
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p :=
  sum_allocCoeff_mul_naturalAlloc_eq_sum_subPlans P (fun _ _ hp ↦ absurd (Finset.mem_univ _) hp)
    s j i

/-- Restricted master LP feasibility for `P` over restricted plan subsets `subPlans`:
plan weights `z i p` are nonnegative, vanish outside `subPlans i`, sum to `1` over
`subPlans i` for each segment `i`, and satisfy the linear coupling constraints with continuous
global variables `(yZ, yR)`. -/
def IsRestrictedLPFeasible (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  (∀ i p, 0 ≤ z i p) ∧
    (∀ i p, p ∉ subPlans i → z i p = 0) ∧
    (∀ i, ∑ p ∈ subPlans i, z i p = 1) ∧
    ∀ s (j : Fin (P.couplingRows s)),
      P.rhs s j ≤
        (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
          (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
          (∑ m : Fin r, P.globalCoeffR s j m * yR m)

theorem isRestrictedLPFeasible_def (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsRestrictedLPFeasible P subPlans z yZ yR =
      ((∀ i p, 0 ≤ z i p) ∧
        (∀ i p, p ∉ subPlans i → z i p = 0) ∧
        (∀ i, ∑ p ∈ subPlans i, z i p = 1) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m)) := by rfl

@[grind =] theorem isRestrictedLPFeasible_iff {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsRestrictedLPFeasible P subPlans z yZ yR ↔
      (∀ i p, 0 ≤ z i p) ∧
        (∀ i p, p ∉ subPlans i → z i p = 0) ∧
        (∀ i, ∑ p ∈ subPlans i, z i p = 1) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) := .rfl

theorem isRestrictedLPFeasible_iff_sum_subPlans {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsRestrictedLPFeasible P subPlans z yZ yR ↔
      (∀ i p, 0 ≤ z i p) ∧
        (∀ i p, p ∉ subPlans i → z i p = 0) ∧
        (∀ i, ∑ p ∈ subPlans i, z i p = 1) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ p ∈ subPlans i,
              (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) := by
  rw [isRestrictedLPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hzero ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun s j ↦ ?_
  have hsum : (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) =
      ∑ i : Fin n, ∑ p ∈ subPlans i,
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p :=
    Finset.sum_congr rfl fun i _ ↦
      sum_allocCoeff_mul_naturalAlloc_eq_sum_subPlans P hzero s j i
  rw [hsum]

theorem IsRestrictedLPFeasible.nonneg {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) : 0 ≤ z i p := hz.1 i p

theorem IsRestrictedLPFeasible.eq_zero_of_not_mem {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    {i : Fin n} {p : SegmentPlan (P.allocSet i)} (hp : p ∉ subPlans i) : z i p = 0 :=
  hz.2.1 i p hp

theorem IsRestrictedLPFeasible.sum_subPlans_eq_one {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR) (i : Fin n) :
    ∑ p ∈ subPlans i, z i p = 1 := hz.2.2.1 i

theorem IsRestrictedLPFeasible.sum_univ_eq_one {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR) (i : Fin n) :
    ∑ p : SegmentPlan (P.allocSet i), z i p = 1 := by
  rw [← Finset.sum_subset (Finset.subset_univ (subPlans i))
    fun p _ hp ↦ hz.eq_zero_of_not_mem hp]
  exact hz.sum_subPlans_eq_one i

theorem IsRestrictedLPFeasible.le_coupling {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (s : Fin S) (j : Fin (P.couplingRows s)) :
    P.rhs s j ≤
      (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
        (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
        (∑ m : Fin r, P.globalCoeffR s j m * yR m) := hz.2.2.2 s j

theorem IsRestrictedLPFeasible.le_coupling_subPlans {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR)
    (s : Fin S) (j : Fin (P.couplingRows s)) :
    P.rhs s j ≤
      (∑ i : Fin n, ∑ p ∈ subPlans i,
        (∑ k : Fin (d i s), P.allocCoeff s j i k * (p s).1 k) * z i p) +
        (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
        (∑ m : Fin r, P.globalCoeffR s j m * yR m) :=
  (isRestrictedLPFeasible_iff_sum_subPlans.mp hz).2.2.2 s j

theorem IsRestrictedLPFeasible.mono {P : BlockAllocationProgram n S q r d}
    {subPlans₁ subPlans₂ : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    (hsub : ∀ i, subPlans₁ i ⊆ subPlans₂ i)
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans₁ z yZ yR) :
    IsRestrictedLPFeasible P subPlans₂ z yZ yR := by
  refine ⟨hz.nonneg, fun i p hp ↦ hz.eq_zero_of_not_mem fun hp1 ↦ hp (hsub i hp1), fun i ↦ ?_,
    hz.le_coupling⟩
  rw [← Finset.sum_subset (hsub i) fun p _ hp1 ↦ hz.eq_zero_of_not_mem hp1]
  exact hz.sum_subPlans_eq_one i

/-- Full master LP feasibility for `P`: restricted master LP feasibility over all segment plans
`fun _ ↦ Finset.univ`. -/
def IsMasterLPFeasible (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  IsRestrictedLPFeasible P (fun _ ↦ Finset.univ) z yZ yR

theorem isMasterLPFeasible_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsMasterLPFeasible P z yZ yR =
      IsRestrictedLPFeasible P (fun _ ↦ Finset.univ) z yZ yR := by rfl

@[grind =] theorem isMasterLPFeasible_iff {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsMasterLPFeasible P z yZ yR ↔
      (∀ i p, 0 ≤ z i p) ∧
        (∀ i, ∑ p : SegmentPlan (P.allocSet i), z i p = 1) ∧
        ∀ s (j : Fin (P.couplingRows s)),
          P.rhs s j ≤
            (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
              (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
              (∑ m : Fin r, P.globalCoeffR s j m * yR m) := by
  rw [isMasterLPFeasible_def, isRestrictedLPFeasible_iff]
  simp

theorem IsRestrictedLPFeasible.to_isMasterLPFeasible {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPFeasible P subPlans z yZ yR) :
    IsMasterLPFeasible P z yZ yR :=
  hz.mono fun _ ↦ Finset.subset_univ _

theorem IsMasterLPFeasible.to_isRestrictedLPFeasible_univ {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR) :
    IsRestrictedLPFeasible P (fun _ ↦ Finset.univ) z yZ yR := hz

theorem IsMasterLPFeasible.nonneg {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) : 0 ≤ z i p :=
  hz.to_isRestrictedLPFeasible_univ.nonneg i p

theorem IsMasterLPFeasible.sum_eq_one {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR) (i : Fin n) :
    ∑ p : SegmentPlan (P.allocSet i), z i p = 1 :=
  hz.to_isRestrictedLPFeasible_univ.sum_univ_eq_one i

theorem IsMasterLPFeasible.le_coupling {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPFeasible P z yZ yR)
    (s : Fin S) (j : Fin (P.couplingRows s)) :
    P.rhs s j ≤
      (∑ i : Fin n, ∑ k : Fin (d i s), P.allocCoeff s j i k * naturalAlloc P z i s k) +
        (∑ l : Fin q, P.globalCoeffZ s j l * yZ l) +
        (∑ m : Fin r, P.globalCoeffR s j m * yR m) :=
  hz.to_isRestrictedLPFeasible_univ.le_coupling s j

/-- Master mixed-integer (set-partitioning) feasibility for `P`: `(z, fun l ↦ (yZ l : ℝ), yR)`
is master LP feasible and every plan weight `z i p` is binary (`0` or `1`). -/
def IsMasterIntFeasible (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  IsMasterLPFeasible P z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1

theorem isMasterIntFeasible_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsMasterIntFeasible P z yZ yR =
      (IsMasterLPFeasible P z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1) := by rfl

@[grind =] theorem isMasterIntFeasible_iff {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsMasterIntFeasible P z yZ yR ↔
      IsMasterLPFeasible P z (fun l ↦ (yZ l : ℝ)) yR ∧ ∀ i p, z i p = 0 ∨ z i p = 1 := .rfl

theorem IsMasterIntFeasible.isMasterLPFeasible {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) :
    IsMasterLPFeasible P z (fun l ↦ (yZ l : ℝ)) yR := hz.1

theorem IsMasterIntFeasible.zero_or_one {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) (i : Fin n) (p : SegmentPlan (P.allocSet i)) :
    z i p = 0 ∨ z i p = 1 := hz.2 i p

/-- Objective value of a plan-based solution `(z, yZ, yR)` for `P`. -/
noncomputable def masterObjective (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ p : SegmentPlan (P.allocSet i), planCost P i p * z i p) +
    (∑ l : Fin q, P.globalCostZ l * yZ l) +
    (∑ m : Fin r, P.globalCostR m * yR m)

theorem masterObjective_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    masterObjective P z yZ yR =
      (∑ i : Fin n, ∑ p : SegmentPlan (P.allocSet i), planCost P i p * z i p) +
        (∑ l : Fin q, P.globalCostZ l * yZ l) +
        (∑ m : Fin r, P.globalCostR m * yR m) := by rfl

@[simp, grind =] theorem masterObjective_apply (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    masterObjective P z yZ yR =
      (∑ i : Fin n, ∑ p : SegmentPlan (P.allocSet i), planCost P i p * z i p) +
        (∑ l : Fin q, P.globalCostZ l * yZ l) +
        (∑ m : Fin r, P.globalCostR m * yR m) := by rfl

theorem masterObjective_eq_sum_subPlans (P : BlockAllocationProgram n S q r d)
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ}
    (hzero : ∀ i p, p ∉ subPlans i → z i p = 0)
    (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    masterObjective P z yZ yR =
      (∑ i : Fin n, ∑ p ∈ subPlans i, planCost P i p * z i p) +
        (∑ l : Fin q, P.globalCostZ l * yZ l) +
        (∑ m : Fin r, P.globalCostR m * yR m) := by
  rw [masterObjective_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ ?_).symm
  rw [hzero i p hp, mul_zero]

/-- Optimality for the restricted master LP over `subPlans`. -/
def IsRestrictedLPOptimal (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  IsRestrictedLPFeasible P subPlans z yZ yR ∧
    ∀ z' yZ' yR', IsRestrictedLPFeasible P subPlans z' yZ' yR' →
      masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR'

theorem isRestrictedLPOptimal_def (P : BlockAllocationProgram n S q r d)
    (subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i)))
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsRestrictedLPOptimal P subPlans z yZ yR =
      (IsRestrictedLPFeasible P subPlans z yZ yR ∧
        ∀ z' yZ' yR', IsRestrictedLPFeasible P subPlans z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR') := by rfl

@[grind =] theorem isRestrictedLPOptimal_iff {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsRestrictedLPOptimal P subPlans z yZ yR ↔
      IsRestrictedLPFeasible P subPlans z yZ yR ∧
        ∀ z' yZ' yR', IsRestrictedLPFeasible P subPlans z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR' := .rfl

theorem IsRestrictedLPOptimal.isRestrictedLPFeasible {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR) :
    IsRestrictedLPFeasible P subPlans z yZ yR := hz.1

theorem IsRestrictedLPOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {subPlans : ∀ i, Finset (SegmentPlan (P.allocSet i))}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsRestrictedLPOptimal P subPlans z yZ yR)
    {z' : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ' : Fin q → ℝ} {yR' : Fin r → ℝ}
    (hz' : IsRestrictedLPFeasible P subPlans z' yZ' yR') :
    masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR' := hz.2 z' yZ' yR' hz'

/-- Optimality for the full master LP relaxation. -/
def IsMasterLPOptimal (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) : Prop :=
  IsMasterLPFeasible P z yZ yR ∧
    ∀ z' yZ' yR', IsMasterLPFeasible P z' yZ' yR' →
      masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR'

theorem isMasterLPOptimal_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℝ) (yR : Fin r → ℝ) :
    IsMasterLPOptimal P z yZ yR =
      (IsMasterLPFeasible P z yZ yR ∧
        ∀ z' yZ' yR', IsMasterLPFeasible P z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR') := by rfl

@[grind =] theorem isMasterLPOptimal_iff {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsMasterLPOptimal P z yZ yR ↔
      IsMasterLPFeasible P z yZ yR ∧
        ∀ z' yZ' yR', IsMasterLPFeasible P z' yZ' yR' →
          masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR' := .rfl

theorem isMasterLPOptimal_iff_isRestrictedLPOptimal_univ
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ} :
    IsMasterLPOptimal P z yZ yR ↔
      IsRestrictedLPOptimal P (fun _ ↦ Finset.univ) z yZ yR := .rfl

theorem IsMasterLPOptimal.isMasterLPFeasible {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPOptimal P z yZ yR) : IsMasterLPFeasible P z yZ yR := hz.1

theorem IsMasterLPOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℝ} {yR : Fin r → ℝ}
    (hz : IsMasterLPOptimal P z yZ yR)
    {z' : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ' : Fin q → ℝ} {yR' : Fin r → ℝ}
    (hz' : IsMasterLPFeasible P z' yZ' yR') :
    masterObjective P z yZ yR ≤ masterObjective P z' yZ' yR' := hz.2 z' yZ' yR' hz'

/-- Optimality for the set-partitioning mixed-integer master formulation. -/
def IsMasterIntOptimal (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) : Prop :=
  IsMasterIntFeasible P z yZ yR ∧
    ∀ z' yZ' yR', IsMasterIntFeasible P z' yZ' yR' →
      masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
        masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR'

theorem isMasterIntOptimal_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    IsMasterIntOptimal P z yZ yR =
      (IsMasterIntFeasible P z yZ yR ∧
        ∀ z' yZ' yR', IsMasterIntFeasible P z' yZ' yR' →
          masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
            masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR') := by rfl

@[grind =] theorem isMasterIntOptimal_iff {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsMasterIntOptimal P z yZ yR ↔
      IsMasterIntFeasible P z yZ yR ∧
        ∀ z' yZ' yR', IsMasterIntFeasible P z' yZ' yR' →
          masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
            masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR' := .rfl

theorem IsMasterIntOptimal.isMasterIntFeasible {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntOptimal P z yZ yR) : IsMasterIntFeasible P z yZ yR := hz.1

theorem IsMasterIntOptimal.le_objective {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntOptimal P z yZ yR)
    {z' : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ' : Fin q → ℤ} {yR' : Fin r → ℝ}
    (hz' : IsMasterIntFeasible P z' yZ' yR') :
    masterObjective P z (fun l ↦ (yZ l : ℝ)) yR ≤
      masterObjective P z' (fun l ↦ (yZ' l : ℝ)) yR' := hz.2 z' yZ' yR' hz'

end MasterProblem

/-! ### 4. Set-partitioning equivalence and non-vacuity witness -/

section SetPartitioningEquivalence

variable {n S q r : ℕ} {d : Fin n → Fin S → ℕ}

/-- Map a natural-variable allocation family `x` satisfying `∀ i s, x i s ∈ P.allocSet i s`
to its corresponding family of composite segment plans. -/
def toMasterPlan (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (i : Fin n) : SegmentPlan (P.allocSet i) :=
  fun s ↦ ⟨x i s, hx i s⟩

theorem toMasterPlan_def (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (i : Fin n) :
    toMasterPlan P x hx i = fun s ↦ ⟨x i s, hx i s⟩ := by rfl

@[simp, grind =] theorem toMasterPlan_apply (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (i : Fin n) (s : Fin S) :
    (toMasterPlan P x hx i s).1 = x i s := by rfl

/-- Map a natural-variable allocation family `x` satisfying `∀ i s, x i s ∈ P.allocSet i s`
to binary plan selection weights picking `toMasterPlan P x hx i` for each segment `i`. -/
noncomputable def toMasterWeights (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s) :
    ∀ i, SegmentPlan (P.allocSet i) → ℝ :=
  fun i p ↦ if p = toMasterPlan P x hx i then 1 else 0

theorem toMasterWeights_def (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s) :
    toMasterWeights P x hx =
      fun i p ↦ if p = toMasterPlan P x hx i then 1 else 0 := by rfl

@[simp, grind =] theorem toMasterWeights_apply (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (i : Fin n) (p : SegmentPlan (P.allocSet i)) :
    toMasterWeights P x hx i p = if p = toMasterPlan P x hx i then 1 else 0 := by rfl

theorem toMasterWeights_self (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (i : Fin n) :
    toMasterWeights P x hx i (toMasterPlan P x hx i) = 1 := by
  simp

theorem toMasterWeights_of_ne (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    {i : Fin n} {p : SegmentPlan (P.allocSet i)} (hp : p ≠ toMasterPlan P x hx i) :
    toMasterWeights P x hx i p = 0 := by
  simp [hp]

/-- Recover natural-variable allocations `x i s` from plan weights `z` via `naturalAlloc P z`. -/
noncomputable def fromMasterPlan (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) :
    Fin (d i s) → ℝ :=
  naturalAlloc P z i s

theorem fromMasterPlan_def (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) :
    fromMasterPlan P z i s = naturalAlloc P z i s := by rfl

@[simp, grind =] theorem fromMasterPlan_apply (P : BlockAllocationProgram n S q r d)
    (z : ∀ i, SegmentPlan (P.allocSet i) → ℝ) (i : Fin n) (s : Fin S) :
    fromMasterPlan P z i s = naturalAlloc P z i s := by rfl

private theorem exists_unique_eq_one_of_binary_sum_eq_one {α : Type*} [Fintype α]
    {f : α → ℝ} (hbin : ∀ a, f a = 0 ∨ f a = 1) (hsum : ∑ a : α, f a = 1) :
    ∃! a : α, f a = 1 := by
  classical
  have hex : ∃ a : α, f a = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ a, f a = 0 := fun a ↦ (hbin a).resolve_right (hnone a)
    simp [hzero] at hsum
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hne
  have hnonneg : ∀ c, 0 ≤ f c := fun c ↦ by
    rcases hbin c with hc | hc <;> linarith
  have hsub : ({a, b} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
  have hle : ∑ c ∈ ({a, b} : Finset α), f c ≤ ∑ c : α, f c :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun c _ _ ↦ hnonneg c
  rw [Finset.sum_pair (Ne.symm hne), ha, hb, hsum] at hle
  linarith

/-- For any master mixed-integer feasible solution `(z, yZ, yR)` and any segment `i`, there is a
unique composite plan `p` with `z i p = 1`. -/
theorem exists_unique_plan_of_isMasterIntFeasible
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) (i : Fin n) :
    ∃! p : SegmentPlan (P.allocSet i), z i p = 1 :=
  exists_unique_eq_one_of_binary_sum_eq_one (hz.zero_or_one i) (hz.isMasterLPFeasible.sum_eq_one i)

private theorem eq_zero_of_isMasterIntFeasible_of_ne
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) {i : Fin n}
    {p q : SegmentPlan (P.allocSet i)} (hp : z i p = 1) (hne : q ≠ p) :
    z i q = 0 := by
  rcases hz.zero_or_one i q with hq0 | hq1
  · exact hq0
  · exact absurd ((exists_unique_plan_of_isMasterIntFeasible hz i).unique hq1 hp) hne

theorem fromMasterPlan_eq_of_eq_one
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) {i : Fin n}
    {p : SegmentPlan (P.allocSet i)} (hp : z i p = 1) (s : Fin S) :
    fromMasterPlan P z i s = (p s).1 := by
  ext k
  rw [fromMasterPlan_apply, naturalAlloc_apply, Fintype.sum_eq_single p
    fun q hne ↦ by rw [eq_zero_of_isMasterIntFeasible_of_ne hz hp hne, zero_mul]]
  rw [hp, one_mul]

theorem fromMasterPlan_mem_allocSet
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) (i : Fin n) (s : Fin S) :
    fromMasterPlan P z i s ∈ P.allocSet i s := by
  obtain ⟨p, hp, _⟩ := exists_unique_plan_of_isMasterIntFeasible hz i
  rw [fromMasterPlan_eq_of_eq_one hz hp s]
  exact (p s).2

@[simp] theorem fromMasterPlan_toMasterWeights
    (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s) :
    fromMasterPlan P (toMasterWeights P x hx) = x := by
  ext i s k
  rw [fromMasterPlan_apply, naturalAlloc_apply, Fintype.sum_eq_single (toMasterPlan P x hx i)
    fun q hne ↦ by rw [toMasterWeights_of_ne P x hx hne, zero_mul]]
  rw [toMasterWeights_self, one_mul, toMasterPlan_apply]

theorem toMasterWeights_fromMasterPlan
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) :
    toMasterWeights P (fromMasterPlan P z) (fromMasterPlan_mem_allocSet hz) = z := by
  ext i q
  obtain ⟨p, hp, _⟩ := exists_unique_plan_of_isMasterIntFeasible hz i
  have hplan : toMasterPlan P (fromMasterPlan P z) (fromMasterPlan_mem_allocSet hz) i = p := by
    ext s
    rw [toMasterPlan_apply, fromMasterPlan_eq_of_eq_one hz hp s]
  rw [toMasterWeights_apply, hplan]
  split_ifs with hqp
  · rw [hqp, hp]
  · exact (eq_zero_of_isMasterIntFeasible_of_ne hz hp hqp).symm

/-- Mapping a natural-variable primal feasible solution `(x, yZ, yR)` via `toMasterWeights`
produces a master mixed-integer feasible solution. -/
theorem isMasterIntFeasible_toMasterWeights
    {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hx : IsPrimalFeasible P x yZ yR) :
    IsMasterIntFeasible P (toMasterWeights P x hx.mem_allocSet) yZ yR := by
  refine ⟨isMasterLPFeasible_iff.mpr ⟨fun i p ↦ ?_, fun i ↦ ?_, fun s j ↦ ?_⟩, fun i p ↦ ?_⟩
  · rw [toMasterWeights_apply]
    split_ifs <;> norm_num
  · rw [Fintype.sum_eq_single (toMasterPlan P x hx.mem_allocSet i)
      fun q hne ↦ toMasterWeights_of_ne P x hx.mem_allocSet hne]
    exact toMasterWeights_self P x hx.mem_allocSet i
  · have hnat : ∀ i, naturalAlloc P (toMasterWeights P x hx.mem_allocSet) i s = x i s := fun i ↦
      congrFun (congrFun (fromMasterPlan_toMasterWeights P x hx.mem_allocSet) i) s
    simp_rw [hnat]
    exact hx.le_coupling s j
  · rw [toMasterWeights_apply]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- Mapping a natural-variable allocation family `x` via `toMasterWeights` preserves the exact
objective value. -/
theorem masterObjective_toMasterWeights
    (P : BlockAllocationProgram n S q r d)
    (x : ∀ i s, Fin (d i s) → ℝ) (hx : ∀ i s, x i s ∈ P.allocSet i s)
    (yZ : Fin q → ℤ) (yR : Fin r → ℝ) :
    masterObjective P (toMasterWeights P x hx) (fun l ↦ (yZ l : ℝ)) yR =
      primalObjective P x yZ yR := by
  rw [masterObjective_apply, primalObjective_apply]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_eq_single (toMasterPlan P x hx i)
    fun q hne ↦ by rw [toMasterWeights_of_ne P x hx hne, mul_zero]]
  rw [toMasterWeights_self, mul_one, planCost_apply]
  simp only [toMasterPlan_apply]

/-- Recovering natural-variable allocations via `fromMasterPlan` from a master mixed-integer
feasible solution yields a primal feasible natural-variable solution. -/
theorem isPrimalFeasible_fromMasterPlan
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) :
    IsPrimalFeasible P (fromMasterPlan P z) yZ yR := by
  refine isPrimalFeasible_iff.mpr ⟨fromMasterPlan_mem_allocSet hz, fun s j ↦ ?_⟩
  simp_rw [fromMasterPlan_apply]
  exact hz.isMasterLPFeasible.le_coupling s j

/-- Recovering natural-variable allocations via `fromMasterPlan` from a master mixed-integer
feasible solution preserves the exact objective value. -/
theorem primalObjective_fromMasterPlan
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) :
    primalObjective P (fromMasterPlan P z) yZ yR =
      masterObjective P z (fun l ↦ (yZ l : ℝ)) yR := by
  have h1 := masterObjective_toMasterWeights P (fromMasterPlan P z)
    (fromMasterPlan_mem_allocSet hz) yZ yR
  rw [toMasterWeights_fromMasterPlan hz] at h1
  exact h1.symm

/-- Exact equivalence of optimality between the natural-variable mixed-integer formulation and
the set-partitioning master mixed-integer formulation. -/
theorem isPrimalOptimal_iff_isMasterIntOptimal
    {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} (hx : ∀ i s, x i s ∈ P.allocSet i s)
    {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsPrimalOptimal P x yZ yR ↔
      IsMasterIntOptimal P (toMasterWeights P x hx) yZ yR := by
  constructor
  · rintro ⟨hfeas, hopt⟩
    refine ⟨isMasterIntFeasible_toMasterWeights hfeas, fun z' yZ' yR' hz' ↦ ?_⟩
    rw [masterObjective_toMasterWeights, ← primalObjective_fromMasterPlan hz']
    exact hopt _ _ _ (isPrimalFeasible_fromMasterPlan hz')
  · rintro ⟨hfeas, hopt⟩
    have hnat : IsPrimalFeasible P x yZ yR := by
      have h1 := isPrimalFeasible_fromMasterPlan hfeas
      rwa [fromMasterPlan_toMasterWeights] at h1
    refine ⟨hnat, fun x' yZ' yR' hx' ↦ ?_⟩
    rw [← masterObjective_toMasterWeights P x hx yZ yR,
      ← masterObjective_toMasterWeights P x' hx'.mem_allocSet yZ' yR']
    exact hopt _ _ _ (isMasterIntFeasible_toMasterWeights hx')

theorem isPrimalOptimal_iff_exists_isMasterIntOptimal
    {P : BlockAllocationProgram n S q r d}
    {x : ∀ i s, Fin (d i s) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ} :
    IsPrimalOptimal P x yZ yR ↔
      ∃ hx : ∀ i s, x i s ∈ P.allocSet i s,
        IsMasterIntOptimal P (toMasterWeights P x hx) yZ yR :=
  ⟨fun h ↦ ⟨h.isPrimalFeasible.mem_allocSet,
      (isPrimalOptimal_iff_isMasterIntOptimal h.isPrimalFeasible.mem_allocSet).mp h⟩,
    fun ⟨hx, h⟩ ↦ (isPrimalOptimal_iff_isMasterIntOptimal hx).mpr h⟩

theorem isMasterIntOptimal_iff_isPrimalOptimal
    {P : BlockAllocationProgram n S q r d}
    {z : ∀ i, SegmentPlan (P.allocSet i) → ℝ} {yZ : Fin q → ℤ} {yR : Fin r → ℝ}
    (hz : IsMasterIntFeasible P z yZ yR) :
    IsMasterIntOptimal P z yZ yR ↔
      IsPrimalOptimal P (fromMasterPlan P z) yZ yR := by
  have h1 := isPrimalOptimal_iff_isMasterIntOptimal
    (fromMasterPlan_mem_allocSet hz) (yZ := yZ) (yR := yR)
  rw [toMasterWeights_fromMasterPlan hz] at h1
  exact h1.symm

/-- Equality of feasible objective value sets between the natural-variable mixed-integer problem
and the set-partitioning mixed-integer master problem. -/
theorem primalObjectiveSet_eq_masterIntObjectiveSet
    (P : BlockAllocationProgram n S q r d) :
    {v : ℝ | ∃ x yZ yR, IsPrimalFeasible P x yZ yR ∧ primalObjective P x yZ yR = v} =
      {v : ℝ | ∃ z yZ yR, IsMasterIntFeasible P z yZ yR ∧
        masterObjective P z (fun l ↦ (yZ l : ℝ)) yR = v} := by
  ext v
  constructor
  · rintro ⟨x, yZ, yR, hx, rfl⟩
    exact ⟨toMasterWeights P x hx.mem_allocSet, yZ, yR,
      isMasterIntFeasible_toMasterWeights hx,
      masterObjective_toMasterWeights P x hx.mem_allocSet yZ yR⟩
  · rintro ⟨z, yZ, yR, hz, rfl⟩
    exact ⟨fromMasterPlan P z, yZ, yR,
      isPrimalFeasible_fromMasterPlan hz,
      primalObjective_fromMasterPlan hz⟩

/-- Equality of real infimal objective values between the natural-variable mixed-integer problem
and the set-partitioning mixed-integer master problem. -/
theorem sInf_primalObjective_eq_sInf_masterObjective
    (P : BlockAllocationProgram n S q r d) :
    sInf {v : ℝ | ∃ x yZ yR, IsPrimalFeasible P x yZ yR ∧ primalObjective P x yZ yR = v} =
      sInf {v : ℝ | ∃ z yZ yR, IsMasterIntFeasible P z yZ yR ∧
        masterObjective P z (fun l ↦ (yZ l : ℝ)) yR = v} :=
  congrArg sInf (primalObjectiveSet_eq_masterIntObjectiveSet P)

/-- Concrete non-degenerate `n = 2, S = 2` witness certifying set-partitioning equivalence of
natural and master integer optima together with a strict LP relaxation integrality gap. -/
private theorem exists_nontrivial_setPartitioning_witness :
    ∃ (P : BlockAllocationProgram 2 2 1 1 (fun _ _ ↦ 1))
      (x : Fin 2 → Fin 2 → Fin 1 → ℝ) (yZ : Fin 1 → ℤ) (yR : Fin 1 → ℝ)
      (hx : ∀ i s, x i s ∈ P.allocSet i s)
      (yZLP : Fin 1 → ℝ) (yRLP : Fin 1 → ℝ),
      (∀ i s, 1 < (P.allocSet i s).card) ∧
      IsPrimalOptimal P x yZ yR ∧
      IsMasterIntOptimal P (toMasterWeights P x hx) yZ yR ∧
      IsMasterLPFeasible P (toMasterWeights P x hx) yZLP yRLP ∧
      masterObjective P (toMasterWeights P x hx) yZLP yRLP < primalObjective P x yZ yR := by
  let v0 : Fin 1 → ℝ := fun _ ↦ 0
  let v1 : Fin 1 → ℝ := fun _ ↦ 1
  have hv01 : v0 ≠ v1 := fun h ↦ by have h0 := congrFun h 0; norm_num [v0, v1] at h0
  let P : BlockAllocationProgram 2 2 1 1 (fun _ _ ↦ 1) :=
    { allocSet := fun _ _ ↦ {v0, v1}
      couplingRows := fun _ ↦ 1
      allocCoeff := fun _ _ _ _ ↦ 1
      globalCoeffZ := fun s _ _ ↦ if s = 0 then 1 else 0
      globalCoeffR := fun s _ _ ↦ if s = 1 then 1 else 0
      rhs := fun s _ ↦ if s = 0 then (3 / 2 : ℝ) else 1
      allocCost := fun _ _ u ↦ 2 * u 0
      globalCostZ := fun _ ↦ 2
      globalCostR := fun _ ↦ 2
      planTrajectoryCost := fun i u ↦
        if i = 0 then -3 * u 0 0 * u 1 0 else -2 * u 0 0 * u 1 0 }
  let x : Fin 2 → Fin 2 → Fin 1 → ℝ := fun _ _ ↦ v1
  let yZ : Fin 1 → ℤ := fun _ ↦ 0
  let yR : Fin 1 → ℝ := fun _ ↦ -1
  have hx : ∀ i s, x i s ∈ P.allocSet i s := fun _ _ ↦ by
    simp [P, x]
  have hfeas : IsPrimalFeasible P x yZ yR := by
    refine isPrimalFeasible_iff.mpr ⟨hx, fun s j ↦ ?_⟩
    fin_cases s <;> fin_cases j <;>
      simp only [P, Fin.sum_univ_two, Fin.sum_univ_one] <;>
      norm_num [x, v1, yZ, yR]
  have hobj : primalObjective P x yZ yR = 1 := by
    simp only [primalObjective_apply, P, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num [x, v1, yZ, yR]
  have hopt : IsPrimalOptimal P x yZ yR := by
    refine ⟨hfeas, fun x' yZ' yR' hx' ↦ ?_⟩
    have hbin : ∀ i s : Fin 2, x' i s 0 = 0 ∨ x' i s 0 = 1 := fun i s ↦ by
      have hm := hx'.mem_allocSet i s
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h0 | h1
      · left; exact congrFun h0 0
      · right; exact congrFun h1 0
    have hc0 := hx'.le_coupling 0 0
    have hc1 := hx'.le_coupling 1 0
    simp only [P, Fin.sum_univ_two, Fin.sum_univ_one] at hc0 hc1
    norm_num at hc0 hc1
    have hyZ0 : (0 : ℝ) ≤ (yZ' 0 : ℝ) := by
      have hle1 : x' 0 0 0 ≤ 1 := by rcases hbin 0 0 with h | h <;> linarith
      have hle2 : x' 1 0 0 ≤ 1 := by rcases hbin 1 0 with h | h <;> linarith
      have hyZ_gt : (-1 : ℝ) < (yZ' 0 : ℝ) := by linarith
      have hyZ_int : (-1 : ℤ) < yZ' 0 := by exact_mod_cast hyZ_gt
      have hyZ_nonneg : (0 : ℤ) ≤ yZ' 0 := by omega
      exact_mod_cast hyZ_nonneg
    have hterm0 : (-1 : ℝ) ≤ x' 0 0 0 * (2 - 3 * x' 0 1 0) := by
      rcases hbin 0 0 with h0 | h0 <;> rcases hbin 0 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    have hterm1 : (0 : ℝ) ≤ x' 1 0 0 * (2 - 2 * x' 1 1 0) := by
      rcases hbin 1 0 with h0 | h0 <;> rcases hbin 1 1 with h1 | h1 <;> rw [h0, h1] <;> norm_num
    rw [hobj]
    simp only [primalObjective_apply, P, Fin.sum_univ_two, Fin.sum_univ_one]
    norm_num
    linarith
  let yZLP : Fin 1 → ℝ := fun _ ↦ -1 / 2
  let yRLP : Fin 1 → ℝ := fun _ ↦ -1
  have hLPFeas : IsMasterLPFeasible P (toMasterWeights P x hx) yZLP yRLP := by
    refine isMasterLPFeasible_iff.mpr ⟨fun i p ↦ ?_, fun i ↦ ?_, fun s j ↦ ?_⟩
    · rw [toMasterWeights_apply]
      split_ifs <;> norm_num
    · rw [Fintype.sum_eq_single (toMasterPlan P x hx i)
        fun q hne ↦ toMasterWeights_of_ne P x hx hne]
      exact toMasterWeights_self P x hx i
    · have hnat : ∀ i, naturalAlloc P (toMasterWeights P x hx) i s = x i s := fun i ↦
        congrFun (congrFun (fromMasterPlan_toMasterWeights P x hx) i) s
      simp_rw [hnat]
      fin_cases s <;> fin_cases j <;>
        simp only [P, Fin.sum_univ_two, Fin.sum_univ_one] <;>
        norm_num [x, v1, yZLP, yRLP]
  have hLPobj : masterObjective P (toMasterWeights P x hx) yZLP yRLP = 0 := by
    have h0 := masterObjective_toMasterWeights P x hx (fun _ ↦ 0) yRLP
    simp only [masterObjective_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      add_zero] at h0
    rw [masterObjective_apply]
    simp only [primalObjective_apply, P, Fin.sum_univ_two, Fin.sum_univ_one] at h0 ⊢
    norm_num [x, v1, yZLP, yRLP] at h0 ⊢
  refine ⟨P, x, yZ, yR, hx, yZLP, yRLP, fun i s ↦ ?_, hopt,
    (isPrimalOptimal_iff_isMasterIntOptimal hx).mp hopt, hLPFeas, ?_⟩
  · simp [P, Finset.card_pair hv01]
  · linarith

end SetPartitioningEquivalence

end PaperLib.Optimization.ColumnGeneration
