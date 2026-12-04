/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Constraint Covering Linear Programs and Standard-Form Duality

This module develops the theory of single-constraint covering linear programs
\[
  \min \Bigl\{ \sum_{r \in \iota} C_r x_r : x \ge 0,\; \sum_{r \in \iota} B_r x_r \ge 1 \Bigr\}
\]
over ordered commutative rings and linearly ordered fields, proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Covering objective, feasibility, and optimality**: linear objective `unitFlowCost`, feasibility
   predicate `IsUnitFlowCoveringFeasible`, and optimality predicate `IsUnitFlowCoveringOptimal`
   over partially ordered commutative semirings.
2. **Standard-form slack reformulation and weak duality**: embedding into `LinearProgramming` via
   the `1 × Option ι` slack constraint matrix `unitFlowMatrix`, augmented cost `unitFlowCostAug`,
   and augmented primal vector `unitFlowPrimalAug`, proving exact primal/dual feasibility
   characterizations and `unitFlowCovering_weak_duality` directly from
   `LinearProgramming.weak_duality`.
3. **Ratio optimal value and single-coordinate optimality**: over any linearly ordered field `F`
   (covering both `ℚ` and `ℝ`), `unitFlowCoveringOptVal C B` equals the infimal active
   cost-to-coefficient ratio $\inf \{C_r / B_r : 0 < B_r\}$ in `WithTop F` (taking `⊤` when
   `∀ r, B r ≤ 0`). Feasibility holds if and only if `∃ r, 0 < B r` (with no nonnegativity
   assumption on `B`). Whenever `∀ r, 0 ≤ C r`, `unitFlowCoveringOptVal C B` coincides with the
   covering LP optimal value and is attained by a single-coordinate vector
   `Pi.single r₀ (1 / B r₀)`. By contrast, negative costs (`C r < 0`) on coordinates with
   `B r ≤ 0` can make the covering LP unbounded below even while `unitFlowCoveringOptVal C B` is
   finite.

## Main definitions

- `PaperLib.Optimization.unitFlowCost`: linear objective `∑ r, C r * x r`.
- `PaperLib.Optimization.IsUnitFlowCoveringFeasible`: feasibility predicate `(∀ r, 0 ≤ x r)` and
  `1 ≤ ∑ r, B r * x r`.
- `PaperLib.Optimization.IsUnitFlowCoveringOptimal`: optimality predicate minimizing
  `unitFlowCost C` over covering-feasible vectors.
- `PaperLib.Optimization.unitFlowMatrix`: standard-form `Unit × Option ι` constraint matrix with
  slack coefficient `-1` at `none` and `B r` at `some r`.
- `PaperLib.Optimization.unitFlowCostAug`: augmented cost vector `0` at `none` and `C r` at
  `some r`.
- `PaperLib.Optimization.unitFlowPrimalAug`: augmented primal vector `(∑ r, B r * x r) - 1` at
  `none` and `x r` at `some r`.
- `PaperLib.Optimization.unitFlowCoveringOptVal`: infimal active cost-to-coefficient ratio
  `inf { C r / B r | 0 < B r }` in `WithTop F` (and `⊤` when `∀ r, B r ≤ 0`).

## Main results

- `PaperLib.Optimization.isDualFeasible_unitFlowMatrix_iff`,
  `PaperLib.Optimization.unitFlowCostAug_dotProduct_unitFlowPrimalAug`,
  `PaperLib.Optimization.isUnitFlowCoveringFeasible_iff_isPrimalFeasible`,
  `PaperLib.Optimization.isUnitFlowCoveringFeasible_comp_some_of_isPrimalFeasible`,
  `PaperLib.Optimization.unitFlowCovering_weak_duality`: standard-form slack equivalence and weak
  duality.
- `PaperLib.Optimization.unitFlowCoveringOptVal_eq_top_iff`,
  `PaperLib.Optimization.unitFlowCoveringOptVal_le_coe_of_pos`,
  `PaperLib.Optimization.le_unitFlowCoveringOptVal_iff`: order characterization of
  `unitFlowCoveringOptVal`.
- `PaperLib.Optimization.isUnitFlowCoveringFeasible_single`,
  `PaperLib.Optimization.exists_isUnitFlowCoveringFeasible_iff`: exact covering feasibility
  criterion without sign assumptions on `B`.
- `PaperLib.Optimization.le_unitFlowCost_of_isUnitFlowCoveringFeasible`,
  `PaperLib.Optimization.isUnitFlowCoveringOptimal_single`,
  `PaperLib.Optimization.exists_single_isUnitFlowCoveringOptimal`,
  `PaperLib.Optimization.unitFlowCoveringOptVal_le_coe_unitFlowCost`,
  `PaperLib.Optimization.IsUnitFlowCoveringOptimal.coe_unitFlowCost_eq_unitFlowCoveringOptVal`:
  dual ratio lower bound, single-coordinate optimality, attainment, and value coincidence under
  nonnegative costs `0 ≤ C`.

## References

- G. B. Dantzig, *Linear Programming and Extensions*, Princeton University Press, 1963,
  `doi:10.7249/r366`.
- A. Bachem and W. Kern, *Linear Programming Duality: An Introduction to Oriented Matroids*,
  Springer-Verlag, Berlin, 1992, `doi:10.1007/978-3-642-58152-6`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Algorithms and
  Combinatorics, Vol. 24, Springer-Verlag, Berlin, 2003.
- B. Korte and J. Vygen, *Combinatorial Optimization: Theory and Algorithms*, Algorithms and
  Combinatorics, Vol. 21, Springer, Berlin, 2012, `doi:10.1007/3-540-29297-7`.

## Tags

linear programming, covering LP, weak duality, slack variable, ratio minimization
-/

public section

open scoped Matrix

namespace PaperLib.Optimization

/-! ### Covering objective, feasibility, and optimality -/

section CoveringBasic

variable {ι R : Type*} [Fintype ι] [CommSemiring R]

/-- Linear objective `∑ r, C r * x r` of a single-constraint covering linear program. -/
@[expose] def unitFlowCost (C x : ι → R) : R := ∑ r, C r * x r

/-- Evaluating `unitFlowCost C` on a single-coordinate vector `Pi.single r₀ a` yields
`C r₀ * a`. -/
@[simp, grind =] lemma unitFlowCost_single [DecidableEq ι] (C : ι → R) (r₀ : ι) (a : R) :
    unitFlowCost C (Pi.single r₀ a) = C r₀ * a := by
  rw [unitFlowCost, Finset.sum_eq_single r₀]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ r₀))

/-- Nonnegativity of `unitFlowCost C x` when `0 ≤ C` and `0 ≤ x` coordinatewise. -/
theorem unitFlowCost_nonneg [PartialOrder R] [IsOrderedRing R] {C x : ι → R}
    (hC : ∀ r, 0 ≤ C r) (hx : ∀ r, 0 ≤ x r) : 0 ≤ unitFlowCost C x :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (hC r) (hx r)

section Order

variable [PartialOrder R]

/-- Feasibility for a single-constraint covering LP: `0 ≤ x r` for all `r` and
`1 ≤ ∑ r, B r * x r`. -/
@[expose] def IsUnitFlowCoveringFeasible (B x : ι → R) : Prop :=
  (∀ r, 0 ≤ x r) ∧ 1 ≤ ∑ r, B r * x r

/-- Characterization of `IsUnitFlowCoveringFeasible`. -/
@[grind =] lemma isUnitFlowCoveringFeasible_iff {B x : ι → R} :
    IsUnitFlowCoveringFeasible B x ↔ (∀ r, 0 ≤ x r) ∧ 1 ≤ ∑ r, B r * x r := .rfl

/-- Every coordinate of a covering-feasible vector is nonnegative. -/
theorem IsUnitFlowCoveringFeasible.nonneg {B x : ι → R}
    (hx : IsUnitFlowCoveringFeasible B x) (r : ι) : 0 ≤ x r := hx.1 r

/-- A covering-feasible vector satisfies the covering inequality `1 ≤ ∑ r, B r * x r`. -/
theorem IsUnitFlowCoveringFeasible.one_le_sum {B x : ι → R}
    (hx : IsUnitFlowCoveringFeasible B x) : 1 ≤ ∑ r, B r * x r := hx.2

/-- Optimality for a single-constraint covering LP: `x` is covering feasible for `B` and minimizes
`unitFlowCost C` over all covering-feasible vectors. -/
@[expose] def IsUnitFlowCoveringOptimal (C B x : ι → R) : Prop :=
  IsUnitFlowCoveringFeasible B x ∧
    ∀ x', IsUnitFlowCoveringFeasible B x' → unitFlowCost C x ≤ unitFlowCost C x'

/-- Characterization of `IsUnitFlowCoveringOptimal`. -/
lemma isUnitFlowCoveringOptimal_iff {C B x : ι → R} :
    IsUnitFlowCoveringOptimal C B x ↔
      IsUnitFlowCoveringFeasible B x ∧
        ∀ x', IsUnitFlowCoveringFeasible B x' → unitFlowCost C x ≤ unitFlowCost C x' := .rfl

/-- An optimal covering vector is covering feasible. -/
theorem IsUnitFlowCoveringOptimal.isFeasible {C B x : ι → R}
    (hx : IsUnitFlowCoveringOptimal C B x) : IsUnitFlowCoveringFeasible B x := hx.1

/-- An optimal covering vector minimizes `unitFlowCost C` over all feasible vectors. -/
theorem IsUnitFlowCoveringOptimal.le_cost {C B x x' : ι → R}
    (hx : IsUnitFlowCoveringOptimal C B x) (hx' : IsUnitFlowCoveringFeasible B x') :
    unitFlowCost C x ≤ unitFlowCost C x' := hx.2 x' hx'

end Order

end CoveringBasic

/-! ### Standard-form slack reformulation and weak duality -/

section SlackReformulation

variable {ι R : Type*} [CommRing R]

/-- Standard-form constraint matrix `Unit × Option ι` for `∑ r, B r * x r - s = 1`, placing `-1`
at the slack coordinate `none` and `B r` at `some r`. -/
@[expose] def unitFlowMatrix (B : ι → R) : Matrix Unit (Option ι) R :=
  Matrix.of fun _ j ↦ Option.elim j (-1) B

/-- Slack column entry of `unitFlowMatrix B` at `none`. -/
@[simp, grind =] lemma unitFlowMatrix_apply_none (B : ι → R) (u : Unit) :
    unitFlowMatrix B u none = -1 := rfl

/-- Coordinate column entry of `unitFlowMatrix B` at `some r`. -/
@[simp, grind =] lemma unitFlowMatrix_apply_some (B : ι → R) (u : Unit) (r : ι) :
    unitFlowMatrix B u (some r) = B r := rfl

/-- Augmented standard-form cost vector on `Option ι` assigning `0` to the slack coordinate `none`
and `C r` to `some r`. -/
@[expose] def unitFlowCostAug (C : ι → R) : Option ι → R :=
  fun j ↦ Option.elim j 0 C

/-- Value of `unitFlowCostAug C` at the slack coordinate `none`. -/
@[simp, grind =] lemma unitFlowCostAug_none (C : ι → R) :
    unitFlowCostAug C none = 0 := rfl

/-- Value of `unitFlowCostAug C` at `some r`. -/
@[simp, grind =] lemma unitFlowCostAug_some (C : ι → R) (r : ι) :
    unitFlowCostAug C (some r) = C r := rfl

/-- Standard-form dual feasibility characterization for `unitFlowMatrix B`: `y = fun _ ↦ lam` is
dual feasible for `unitFlowCostAug C` if and only if `0 ≤ lam` and `lam * B r ≤ C r` for all
`r`. -/
theorem isDualFeasible_unitFlowMatrix_iff [PartialOrder R] [IsOrderedRing R]
    (B C : ι → R) (lam : R) :
    LinearProgramming.IsDualFeasible (unitFlowMatrix B) (unitFlowCostAug C) (fun _ ↦ lam) ↔
      0 ≤ lam ∧ ∀ r, lam * B r ≤ C r := by
  rw [LinearProgramming.isDualFeasible_iff]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fintype.sum_unique,
    Option.forall, unitFlowMatrix_apply_none, unitFlowMatrix_apply_some, unitFlowCostAug_none,
    unitFlowCostAug_some, neg_one_mul, neg_nonpos]
  refine and_congr_right fun _ ↦ forall_congr' fun r ↦ ?_
  rw [mul_comm]

section FiniteSlack

variable [Fintype ι]

/-- Augmented standard-form primal vector on `Option ι` pairing `x` with slack
`(∑ r, B r * x r) - 1` at `none`. -/
@[expose] def unitFlowPrimalAug (B x : ι → R) : Option ι → R :=
  fun j ↦ Option.elim j ((∑ r, B r * x r) - 1) x

/-- Slack coordinate of `unitFlowPrimalAug B x` at `none`. -/
@[simp, grind =] lemma unitFlowPrimalAug_none (B x : ι → R) :
    unitFlowPrimalAug B x none = (∑ r, B r * x r) - 1 := rfl

/-- Coordinate value of `unitFlowPrimalAug B x` at `some r`. -/
@[simp, grind =] lemma unitFlowPrimalAug_some (B x : ι → R) (r : ι) :
    unitFlowPrimalAug B x (some r) = x r := rfl

/-- The standard-form objective `unitFlowCostAug C ⬝ᵥ unitFlowPrimalAug B x` coincides with
`unitFlowCost C x`. -/
@[simp] theorem unitFlowCostAug_dotProduct_unitFlowPrimalAug (C B x : ι → R) :
    unitFlowCostAug C ⬝ᵥ unitFlowPrimalAug B x = unitFlowCost C x := by
  simp [dotProduct, Fintype.sum_option, unitFlowCost]

section OrderedSlack

variable [PartialOrder R] [IsOrderedRing R]

/-- Exact equivalence between covering feasibility of `x` and standard-form LP primal feasibility of
`unitFlowPrimalAug B x` for `unitFlowMatrix B` with right-hand side `fun _ ↦ 1`. -/
theorem isUnitFlowCoveringFeasible_iff_isPrimalFeasible (B x : ι → R) :
    IsUnitFlowCoveringFeasible B x ↔
      LinearProgramming.IsPrimalFeasible (unitFlowMatrix B) (fun _ ↦ 1)
        (unitFlowPrimalAug B x) := by
  rw [isUnitFlowCoveringFeasible_iff, LinearProgramming.isPrimalFeasible_iff]
  have hmul : unitFlowMatrix B *ᵥ unitFlowPrimalAug B x = fun _ ↦ 1 := by
    ext u
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, unitFlowMatrix_apply_none,
      unitFlowMatrix_apply_some, unitFlowPrimalAug_none, unitFlowPrimalAug_some]
    ring
  simp only [hmul, true_and, Option.forall, unitFlowPrimalAug_none, unitFlowPrimalAug_some,
    sub_nonneg]
  exact and_comm

/-- Any standard-form primal feasible vector `z : Option ι → R` for `unitFlowMatrix B` projects via
`z ∘ some` to a covering-feasible vector for `B`. -/
theorem isUnitFlowCoveringFeasible_comp_some_of_isPrimalFeasible {B : ι → R} {z : Option ι → R}
    (hz : LinearProgramming.IsPrimalFeasible (unitFlowMatrix B) (fun _ ↦ 1) z) :
    IsUnitFlowCoveringFeasible B (z ∘ some) := by
  have h1 : (unitFlowMatrix B *ᵥ z) () = 1 := congrFun hz.mulVec_eq ()
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, unitFlowMatrix_apply_none,
    unitFlowMatrix_apply_some, neg_one_mul] at h1
  refine ⟨fun r ↦ hz.nonneg (some r), ?_⟩
  have hsum : ∑ r, B r * (z ∘ some) r = 1 + z none := by
    calc
      ∑ r, B r * (z ∘ some) r = z none + (-z none + ∑ r, B r * z (some r)) := by
        simp [Function.comp_apply]
      _ = 1 + z none := by rw [h1, add_comm]
  rw [hsum]
  exact le_add_of_nonneg_right (hz.nonneg none)

/-- **Weak duality for single-constraint covering LPs**, derived directly from
`LinearProgramming.weak_duality` via the slack reformulation `unitFlowMatrix B`. -/
theorem unitFlowCovering_weak_duality {B C x : ι → R} {lam : R}
    (hx : IsUnitFlowCoveringFeasible B x) (hlam : 0 ≤ lam) (hle : ∀ r, lam * B r ≤ C r) :
    lam ≤ unitFlowCost C x := by
  have hwd : (fun _ : Unit ↦ (1 : R)) ⬝ᵥ (fun _ : Unit ↦ lam) ≤
      unitFlowCostAug C ⬝ᵥ unitFlowPrimalAug B x :=
    LinearProgramming.weak_duality
      ((isUnitFlowCoveringFeasible_iff_isPrimalFeasible B x).mp hx)
      ((isDualFeasible_unitFlowMatrix_iff B C lam).mpr ⟨hlam, hle⟩)
  rw [unitFlowCostAug_dotProduct_unitFlowPrimalAug] at hwd
  simpa [dotProduct, Fintype.sum_unique] using hwd

end OrderedSlack

end FiniteSlack

end SlackReformulation

/-! ### Ratio optimal value and single-coordinate optimality over linearly ordered fields -/

section RatioOptVal

variable {ι F : Type*} [Fintype ι] [Field F] [LinearOrder F]

/-- Infimal active cost-to-coefficient ratio `inf { C r / B r | 0 < B r }` in `WithTop F`
(returning `⊤` when `∀ r, B r ≤ 0`). Whenever `∀ r, 0 ≤ C r`, this coincides with the covering LP
optimal value; by contrast, negative costs (`C r < 0`) on coordinates with `B r ≤ 0` can make the
covering LP unbounded below even when `unitFlowCoveringOptVal C B` is finite. -/
@[expose] noncomputable def unitFlowCoveringOptVal (C B : ι → F) : WithTop F := by
  classical
  exact Finset.univ.inf fun r ↦ if 0 < B r then ((C r / B r : F) : WithTop F) else ⊤

/-- `unitFlowCoveringOptVal C B = ⊤` if and only if no coordinate has strictly positive covering
coefficient. -/
theorem unitFlowCoveringOptVal_eq_top_iff (C B : ι → F) :
    unitFlowCoveringOptVal C B = ⊤ ↔ ∀ r, B r ≤ 0 := by
  classical
  simp only [unitFlowCoveringOptVal, Finset.inf_eq_top_iff, Finset.mem_univ, forall_const]
  refine forall_congr' fun r ↦ ?_
  by_cases hr : 0 < B r
  · simp [hr, not_le.mpr hr]
  · simp [hr, not_lt.mp hr]

/-- Every coordinate with `0 < B r` upper-bounds `unitFlowCoveringOptVal C B` by `C r / B r`. -/
theorem unitFlowCoveringOptVal_le_coe_of_pos (C B : ι → F) {r : ι} (hBr : 0 < B r) :
    unitFlowCoveringOptVal C B ≤ ((C r / B r : F) : WithTop F) := by
  classical
  have hle := Finset.inf_le (s := (Finset.univ : Finset ι))
    (f := fun r ↦ if 0 < B r then ((C r / B r : F) : WithTop F) else ⊤) (Finset.mem_univ r)
  simpa [unitFlowCoveringOptVal, hBr] using hle

/-- Greatest-lower-bound characterization of `unitFlowCoveringOptVal C B` in `WithTop F`. -/
theorem le_unitFlowCoveringOptVal_iff (C B : ι → F) (a : WithTop F) :
    a ≤ unitFlowCoveringOptVal C B ↔ ∀ r, 0 < B r → a ≤ ((C r / B r : F) : WithTop F) := by
  classical
  simp only [unitFlowCoveringOptVal, Finset.le_inf_iff, Finset.mem_univ, forall_const]
  refine forall_congr' fun r ↦ ?_
  by_cases hr : 0 < B r
  · simp [hr]
  · simp [hr]

section StrictOrderedField

variable [IsStrictOrderedRing F]

/-- Placing `1 / B r₀` units on a single coordinate with `0 < B r₀` is covering feasible. -/
theorem isUnitFlowCoveringFeasible_single [DecidableEq ι] {B : ι → F} {r₀ : ι} (hB : 0 < B r₀) :
    IsUnitFlowCoveringFeasible B (Pi.single r₀ (1 / B r₀)) := by
  refine ⟨Pi.single_nonneg.mpr (div_nonneg zero_le_one hB.le), ?_⟩
  rw [← unitFlowCost, unitFlowCost_single, mul_one_div_cancel hB.ne']

/-- Without assuming `0 ≤ B`, a single-constraint covering LP is feasible if and only if at least
one coordinate has strictly positive covering coefficient `0 < B r`. -/
theorem exists_isUnitFlowCoveringFeasible_iff {B : ι → F} :
    (∃ x : ι → F, IsUnitFlowCoveringFeasible B x) ↔ ∃ r : ι, 0 < B r := by
  classical
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨r₀, hr₀⟩ ↦ ⟨_, isUnitFlowCoveringFeasible_single hr₀⟩⟩
  by_contra hnone
  push Not at hnone
  have hnonpos : ∑ r, B r * x r ≤ 0 :=
    Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (hnone r) (hx.nonneg r)
  exact not_lt_of_ge (hx.one_le_sum.trans hnonpos) zero_lt_one

/-- Under `0 ≤ C` (with no sign assumption on `B`), any lower bound `lam` on active ratios
`C r / B r` (`0 < B r`) lower-bounds `unitFlowCost C x` for every covering-feasible vector `x`. -/
theorem le_unitFlowCost_of_isUnitFlowCoveringFeasible {C B x : ι → F} {lam : F}
    (hC : ∀ r, 0 ≤ C r) (hx : IsUnitFlowCoveringFeasible B x)
    (hlam : ∀ r, 0 < B r → lam ≤ C r / B r) : lam ≤ unitFlowCost C x := by
  by_cases h0 : 0 ≤ lam
  · refine unitFlowCovering_weak_duality hx h0 fun r ↦ ?_
    by_cases hBr : 0 < B r
    · exact (le_div_iff₀ hBr).mp (hlam r hBr)
    · exact (mul_nonpos_of_nonneg_of_nonpos h0 (not_lt.mp hBr)).trans (hC r)
  · exact (le_of_lt (not_le.mp h0)).trans (unitFlowCost_nonneg hC hx.nonneg)

/-- **Single-coordinate optimality criterion**: under `0 ≤ C` (with no sign assumption on `B`), if
`0 < B r₀` and `r₀` minimizes `C r / B r` over coordinates with `0 < B r`, then
`Pi.single r₀ (1 / B r₀)` is covering optimal for `(C, B)`. -/
theorem isUnitFlowCoveringOptimal_single [DecidableEq ι] {C B : ι → F} {r₀ : ι}
    (hC : ∀ r, 0 ≤ C r) (hBr₀ : 0 < B r₀)
    (hmin : ∀ r, 0 < B r → C r₀ / B r₀ ≤ C r / B r) :
    IsUnitFlowCoveringOptimal C B (Pi.single r₀ (1 / B r₀)) :=
  ⟨isUnitFlowCoveringFeasible_single hBr₀, fun _ hx' ↦ by
    rw [unitFlowCost_single, mul_one_div]
    exact le_unitFlowCost_of_isUnitFlowCoveringFeasible hC hx' hmin⟩

/-- **Existence of an optimal single-coordinate solution**: under `0 ≤ C` (with no sign assumption
on `B`) and `∃ r, 0 < B r`, some coordinate `r₀` with `0 < B r₀` yields an optimal vector
`Pi.single r₀ (1 / B r₀)` attaining `unitFlowCoveringOptVal C B`. -/
theorem exists_single_isUnitFlowCoveringOptimal [DecidableEq ι] {C B : ι → F}
    (hC : ∀ r, 0 ≤ C r) (hex : ∃ r, 0 < B r) :
    ∃ r₀ : ι, 0 < B r₀ ∧ IsUnitFlowCoveringOptimal C B (Pi.single r₀ (1 / B r₀)) ∧
      unitFlowCoveringOptVal C B = ((C r₀ / B r₀ : F) : WithTop F) := by
  classical
  let s : Finset ι := Finset.univ.filter fun r ↦ 0 < B r
  have hs : s.Nonempty := by
    obtain ⟨r, hr⟩ := hex
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  obtain ⟨r₀, hr₀, hmin⟩ := Finset.exists_min_image s (fun r ↦ C r / B r) hs
  have hBr₀ : 0 < B r₀ := (Finset.mem_filter.mp hr₀).2
  have hmin' : ∀ r, 0 < B r → C r₀ / B r₀ ≤ C r / B r :=
    fun r hr ↦ hmin r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
  exact ⟨r₀, hBr₀, isUnitFlowCoveringOptimal_single hC hBr₀ hmin',
    le_antisymm (unitFlowCoveringOptVal_le_coe_of_pos C B hBr₀)
      ((le_unitFlowCoveringOptVal_iff C B _).mpr fun r hr ↦ WithTop.coe_le_coe.mpr (hmin' r hr))⟩

/-- Under `0 ≤ C` (with no sign assumption on `B`), `unitFlowCoveringOptVal C B` lower-bounds
`unitFlowCost C x` for every covering-feasible vector `x`. -/
theorem unitFlowCoveringOptVal_le_coe_unitFlowCost {C B x : ι → F}
    (hC : ∀ r, 0 ≤ C r) (hx : IsUnitFlowCoveringFeasible B x) :
    unitFlowCoveringOptVal C B ≤ ((unitFlowCost C x : F) : WithTop F) := by
  classical
  obtain ⟨r₀, -, hopt, hval⟩ :=
    exists_single_isUnitFlowCoveringOptimal hC (exists_isUnitFlowCoveringFeasible_iff.mp ⟨x, hx⟩)
  rw [hval, WithTop.coe_le_coe]
  have hle := hopt.le_cost hx
  rw [unitFlowCost_single, mul_one_div] at hle
  exact hle

/-- Under `0 ≤ C` (with no sign assumption on `B`), every covering-optimal vector achieves objective
equal to `unitFlowCoveringOptVal C B`. -/
theorem IsUnitFlowCoveringOptimal.coe_unitFlowCost_eq_unitFlowCoveringOptVal {C B x : ι → F}
    (hC : ∀ r, 0 ≤ C r) (hopt : IsUnitFlowCoveringOptimal C B x) :
    ((unitFlowCost C x : F) : WithTop F) = unitFlowCoveringOptVal C B := by
  classical
  refine le_antisymm ((le_unitFlowCoveringOptVal_iff C B _).mpr fun r hr ↦ ?_)
    (unitFlowCoveringOptVal_le_coe_unitFlowCost hC hopt.isFeasible)
  have hle := hopt.le_cost (isUnitFlowCoveringFeasible_single hr)
  rw [unitFlowCost_single, mul_one_div] at hle
  exact WithTop.coe_le_coe.mpr hle

end StrictOrderedField

end RatioOptVal

/-! ### Non-vacuity and negative-cost sharpness checks -/

section Examples

example :
    let B : Fin 3 → ℚ := ![2, -1, 3]
    let C : Fin 3 → ℚ := ![4, 1, 3]
    IsUnitFlowCoveringOptimal C B (Pi.single 2 (1 / 3)) ∧
      unitFlowCoveringOptVal C B = ((1 : ℚ) : WithTop ℚ) := by
  intro B C
  have hC : ∀ r, 0 ≤ C r := fun r ↦ by fin_cases r <;> norm_num [C]
  have hBr₀ : 0 < B 2 := by norm_num [B]
  have hmin : ∀ r, 0 < B r → C 2 / B 2 ≤ C r / B r := fun r hr ↦ by
    fin_cases r
    · norm_num [B, C]
    · exact False.elim (by norm_num [B] at hr)
    · norm_num [B, C]
  have hopt : IsUnitFlowCoveringOptimal C B (Pi.single 2 (1 / 3)) := by
    simpa [B] using isUnitFlowCoveringOptimal_single hC hBr₀ hmin
  refine ⟨hopt, ?_⟩
  have hval := IsUnitFlowCoveringOptimal.coe_unitFlowCost_eq_unitFlowCoveringOptVal hC hopt
  simpa [unitFlowCost_single, B, C] using hval.symm

example (M : ℚ) :
    let B : Fin 3 → ℚ := ![1, 0, -1]
    let C : Fin 3 → ℚ := ![2, -1, 1]
    unitFlowCoveringOptVal C B = ((2 : ℚ) : WithTop ℚ) ∧
      ∃ x : Fin 3 → ℚ, IsUnitFlowCoveringFeasible B x ∧ unitFlowCost C x < M := by
  intro B C
  refine ⟨?_, ?_⟩
  · refine le_antisymm ?_ ((le_unitFlowCoveringOptVal_iff C B _).mpr fun r hr ↦ ?_)
    · simpa [B, C] using unitFlowCoveringOptVal_le_coe_of_pos C B (r := 0) (by norm_num [B])
    · fin_cases r
      · norm_num [B, C]
      · exact False.elim (by norm_num [B] at hr)
      · exact False.elim (by norm_num [B] at hr)
  · let t : ℚ := max 0 (3 - M)
    refine ⟨![1, t, 0], ⟨fun r ↦ by fin_cases r <;> simp [t], ?_⟩, ?_⟩
    · simp [B, Fin.sum_univ_three]
    · have hcost : unitFlowCost C ![1, t, 0] = 2 - t := by
        simp [unitFlowCost, Fin.sum_univ_three, C]
        ring
      rw [hcost]
      have hle : 2 - t ≤ M - 1 := by
        have ht : 3 - M ≤ t := le_max_right _ _
        calc
          2 - t ≤ 2 - (3 - M) := sub_le_sub_left ht 2
          _ = M - 1 := by ring
      exact hle.trans_lt (sub_one_lt M)

end Examples

end PaperLib.Optimization
