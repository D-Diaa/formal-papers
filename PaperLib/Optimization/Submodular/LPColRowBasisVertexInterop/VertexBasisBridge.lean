module

public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Optimization.LinearProgramming.BasicFeasible
public import PaperLib.Optimization.LinearProgramming.BasicSolutions

import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Ring

/-!
# Linear-Programming Column-Basis, Row-Basis, and Polyhedral Extreme-Point Bridge

This module builds a bidirectional interoperability layer between column-support basic solutions
(`LinearProgramming.IsBasicSolution`, `PaperLib.LinearProgramming.IsBasicFeasible`), active-row
bases (`LinearProgramming.IsRowBasis`), polyhedral extreme points (`Set.extremePoints` and
`Matrix.halfspacePolyhedron`), matrix row rank, and nondegenerate complementary-slackness
uniqueness over arbitrary fields and linearly ordered fields under standard Lean axioms:

1. **Standard-form slack, stacked active-row, and half-space constraint matrices**:
   `slackAugMatrix` (`[A | I_m]`), `stackedConstraintMatrix` (`[A ; I_n]`),
   `standardFormHalfspaceMatrix` (`[A ; -A ; -I_n]`), and `standardFormHalfspaceRhs`
   (`[b ; -b ; 0]`), together with entry evaluation, block matrix–vector products, and exact
   feasibility equivalences.
2. **Row-basis ↔ column-support basic-solution bridges**: exact equivalences between
   `LinearProgramming.IsBasicSolution` on `slackAugMatrix A` (and on equality form `A *ᵥ x = b`)
   and the existence of an active `LinearProgramming.IsRowBasis` of `stackedConstraintMatrix A`
   (`isRowBasis_standardSlack_isBasicSolution_compat`,
   `isRowBasis_basicSol_standardSlack_isBasicSolution`,
   `isBasicSolution_standardSlack_iff_exists_isRowBasis`,
   `isBasicSolution_iff_exists_isRowBasis_stacked`), plus finiteness of the active row-basis
   solution set (`finite_setOf_activeRowBasis_stacked`).
3. **Polyhedral extreme-point characterizations and row-rank support sparsity**:
   exact extreme-point equivalences for standard equality form
   (`isBasicSolution_nonneg_iff_polyhedronExtreme`,
   `isBasicSolution_nonneg_iff_halfspacePolyhedron_extreme`) and inequality form with nonnegative
   variables (`isBasicSolution_standardSlack_nonneg_iff_polyhedronExtreme`,
   `exists_isRowBasis_stacked_iff_polyhedronExtreme`), equality of matrix rank and row-space
   dimension (`matrix_rank_eq_rowRank`), and row-rank support sparsity bounds for basic solutions
   (`isBasicSolution_supportCard_le_rank`, `isBasicSolution_supportCard_le_rowRank`,
   `isBasicSolution_supportNcard_le_rowRank`).
4. **Nondegenerate complementary-slackness uniqueness**: primal optimal uniqueness under strict
   complementary slackness at a basic feasible solution
   (`eq_of_isPrimalOptimal_of_strictComplementarySlackness`,
   `existsUnique_isPrimalOptimal_of_strictComplementarySlackness`) and dual optimal uniqueness
   from a nondegenerate positive-support row basis of `Aᵀ`
   (`eq_of_isDualOptimal_of_nondegenerateRowBasis`,
   `existsUnique_isDualOptimal_of_nondegenerateBasicOptimal`).

## Main declarations (in `namespace Optimization.LPBasisHoffmanBlockInterop`)

- `slackAugMatrix`, `slackAugMatrix_mulVec_sumElim`, `isPrimalFeasible_slackAugMatrix_iff`,
  `stackedConstraintMatrix`, `stackedConstraintMatrix_dotProduct_inl`,
  `stackedConstraintMatrix_dotProduct_inr`, `standardFormHalfspaceMatrix`,
  `standardFormHalfspaceRhs`, `mem_halfspacePolyhedron_standardForm_iff`.
- `isRowBasis_standardSlack_isBasicSolution_compat`,
  `isRowBasis_basicSol_standardSlack_isBasicSolution`,
  `isBasicSolution_standardSlack_iff_exists_isRowBasis`,
  `isBasicSolution_iff_exists_isRowBasis_stacked`, `finite_setOf_activeRowBasis_stacked`.
- `isBasicSolution_nonneg_iff_polyhedronExtreme`,
  `isBasicSolution_nonneg_iff_halfspacePolyhedron_extreme`,
  `isBasicSolution_standardSlack_nonneg_iff_polyhedronExtreme`,
  `exists_isRowBasis_stacked_iff_polyhedronExtreme`, `matrix_rank_eq_rowRank`,
  `isBasicSolution_supportCard_le_rank`, `isBasicSolution_supportCard_le_rowRank`,
  `isBasicSolution_supportNcard_le_rowRank`.
- `eq_of_isPrimalOptimal_of_strictComplementarySlackness`,
  `existsUnique_isPrimalOptimal_of_strictComplementarySlackness`,
  `eq_of_isDualOptimal_of_nondegenerateRowBasis`,
  `existsUnique_isDualOptimal_of_nondegenerateBasicOptimal`.
-/

public section

open scoped Matrix

namespace Optimization.LPBasisHoffmanBlockInterop

/-! ### 1. Standard-form slack, stacked active-row, and half-space matrices -/

section BlockMatrices

variable {m n R : Type*}

/-- The standard-form slack-augmented matrix `[A | I_m]` of size `m × (n ⊕ m)`. -/
def slackAugMatrix [DecidableEq m] [Zero R] [One R] (A : Matrix m n R) : Matrix m (n ⊕ m) R :=
  Matrix.of fun i ↦ Sum.elim (A i) (fun k ↦ if i = k then 1 else 0)

/-- Definitional unfolding of `slackAugMatrix`. -/
lemma slackAugMatrix_def [DecidableEq m] [Zero R] [One R] (A : Matrix m n R) :
    slackAugMatrix A =
      Matrix.of fun i ↦ Sum.elim (A i) (fun k ↦ if i = k then 1 else 0) := by rfl

/-- Left-block entry of `slackAugMatrix A`. -/
@[simp, grind =] lemma slackAugMatrix_inl [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) (i : m) (j : n) :
    slackAugMatrix A i (.inl j) = A i j := by rfl

/-- Diagonal right-block entry of `slackAugMatrix A`. -/
@[simp, grind =] lemma slackAugMatrix_inr_self [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) (i : m) :
    slackAugMatrix A i (.inr i) = 1 := by
  simp [slackAugMatrix_def]

/-- Off-diagonal right-block entry of `slackAugMatrix A`. -/
@[simp, grind =] lemma slackAugMatrix_inr_of_ne [DecidableEq m] [Zero R] [One R]
    (A : Matrix m n R) {i k : m} (h : i ≠ k) :
    slackAugMatrix A i (.inr k) = 0 := by
  simp [slackAugMatrix_def, h]

/-- Block matrix–vector product for `slackAugMatrix A` against `Sum.elim x s`. -/
theorem slackAugMatrix_mulVec_sumElim [Fintype m] [Fintype n] [DecidableEq m]
    [NonAssocSemiring R] (A : Matrix m n R) (x : n → R) (s : m → R) :
    slackAugMatrix A *ᵥ Sum.elim x s = A *ᵥ x + s := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, slackAugMatrix_inl]
  congr 1
  have hsum : ∑ k : m, slackAugMatrix A i (.inr k) * s k =
      ∑ k : m, if i = k then s k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  rw [hsum, Finset.sum_ite_eq Finset.univ i s]
  simp

/-- Standard-form primal feasibility for `slackAugMatrix A` is equivalent to `s = b - A *ᵥ x`,
`A *ᵥ x ≤ b`, and coordinatewise nonnegativity of `x`. -/
theorem isPrimalFeasible_slackAugMatrix_iff [Fintype m] [Fintype n] [DecidableEq m]
    [CommRing R] [PartialOrder R] [IsOrderedAddMonoid R]
    {A : Matrix m n R} {b : m → R} {x : n → R} {s : m → R} :
    LinearProgramming.IsPrimalFeasible (slackAugMatrix A) b (Sum.elim x s) ↔
      s = b - A *ᵥ x ∧ A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j := by
  rw [LinearProgramming.isPrimalFeasible_iff, slackAugMatrix_mulVec_sumElim]
  constructor
  · rintro ⟨hAx, hnonneg⟩
    have hs : s = b - A *ᵥ x := eq_sub_of_add_eq' hAx
    refine ⟨hs, fun i ↦ ?_, fun j ↦ by simpa using hnonneg (.inl j)⟩
    have hsi : 0 ≤ s i := by simpa using hnonneg (.inr i)
    rw [hs, Pi.sub_apply, sub_nonneg] at hsi
    exact hsi
  · rintro ⟨rfl, hle, hx0⟩
    refine ⟨add_sub_cancel _ _, ?_⟩
    rintro (j | i)
    · simpa using hx0 j
    · simpa [sub_nonneg] using hle i

/-- The stacked active-row constraint matrix `[A ; I_n]` of size `(m ⊕ n) × n`. -/
def stackedConstraintMatrix [DecidableEq n] [Zero R] [One R] (A : Matrix m n R) :
    Matrix (m ⊕ n) n R :=
  Matrix.of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun k ↦ if k = j then 1 else 0) r

/-- Definitional unfolding of `stackedConstraintMatrix`. -/
lemma stackedConstraintMatrix_def [DecidableEq n] [Zero R] [One R] (A : Matrix m n R) :
    stackedConstraintMatrix A =
      Matrix.of fun r j ↦ Sum.elim (fun i ↦ A i j) (fun k ↦ if k = j then 1 else 0) r := by rfl

/-- Upper-block entry of `stackedConstraintMatrix A`. -/
@[simp, grind =] lemma stackedConstraintMatrix_inl [DecidableEq n] [Zero R] [One R]
    (A : Matrix m n R) (i : m) (j : n) :
    stackedConstraintMatrix A (.inl i) j = A i j := by rfl

/-- Diagonal lower-block entry of `stackedConstraintMatrix A`. -/
@[simp, grind =] lemma stackedConstraintMatrix_inr_self [DecidableEq n] [Zero R] [One R]
    (A : Matrix m n R) (j : n) :
    stackedConstraintMatrix A (.inr j) j = 1 := by
  simp [stackedConstraintMatrix_def]

/-- Off-diagonal lower-block entry of `stackedConstraintMatrix A`. -/
@[simp, grind =] lemma stackedConstraintMatrix_inr_of_ne [DecidableEq n] [Zero R] [One R]
    (A : Matrix m n R) {k j : n} (h : k ≠ j) :
    stackedConstraintMatrix A (.inr k) j = 0 := by
  simp [stackedConstraintMatrix_def, h]

/-- Evaluating an upper row of `stackedConstraintMatrix A` against `x` yields `(A *ᵥ x) i`. -/
@[simp, grind =] theorem stackedConstraintMatrix_dotProduct_inl [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (i : m) (x : n → R) :
    stackedConstraintMatrix A (.inl i) ⬝ᵥ x = (A *ᵥ x) i := by rfl

/-- Evaluating a lower row of `stackedConstraintMatrix A` against `x` extracts `x j`. -/
@[simp, grind =] theorem stackedConstraintMatrix_dotProduct_inr [Fintype n] [DecidableEq n]
    [NonAssocSemiring R] (A : Matrix m n R) (j : n) (x : n → R) :
    stackedConstraintMatrix A (.inr j) ⬝ᵥ x = x j := by
  simp only [dotProduct]
  have hsum : ∑ k : n, stackedConstraintMatrix A (.inr j) k * x k =
      ∑ k : n, if j = k then x k else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hsum, Finset.sum_ite_eq Finset.univ j x]
  simp

/-- Half-space constraint matrix `[A ; -A ; -I_n]` encoding `{x ≥ 0 | A *ᵥ x = b}` as
`M *ᵥ x ≤ d`. -/
def standardFormHalfspaceMatrix [DecidableEq n] [Zero R] [One R] [Neg R] (A : Matrix m n R) :
    Matrix ((m ⊕ m) ⊕ n) n R :=
  Matrix.of fun r j ↦ match r with
    | .inl (.inl i) => A i j
    | .inl (.inr i) => -(A i j)
    | .inr k => if k = j then -1 else 0

/-- Definitional unfolding of `standardFormHalfspaceMatrix`. -/
lemma standardFormHalfspaceMatrix_def [DecidableEq n] [Zero R] [One R] [Neg R]
    (A : Matrix m n R) :
    standardFormHalfspaceMatrix A =
      Matrix.of fun r j ↦ match r with
        | .inl (.inl i) => A i j
        | .inl (.inr i) => -(A i j)
        | .inr k => if k = j then -1 else 0 := by rfl

/-- Upper positive equality block entry of `standardFormHalfspaceMatrix A`. -/
@[simp, grind =] lemma standardFormHalfspaceMatrix_inl_inl [DecidableEq n] [Zero R] [One R]
    [Neg R] (A : Matrix m n R) (i : m) (j : n) :
    standardFormHalfspaceMatrix A (.inl (.inl i)) j = A i j := by rfl

/-- Upper negated equality block entry of `standardFormHalfspaceMatrix A`. -/
@[simp, grind =] lemma standardFormHalfspaceMatrix_inl_inr [DecidableEq n] [Zero R] [One R]
    [Neg R] (A : Matrix m n R) (i : m) (j : n) :
    standardFormHalfspaceMatrix A (.inl (.inr i)) j = -(A i j) := by rfl

/-- Diagonal lower nonnegativity block entry of `standardFormHalfspaceMatrix A`. -/
@[simp, grind =] lemma standardFormHalfspaceMatrix_inr_self [DecidableEq n] [Zero R] [One R]
    [Neg R] (A : Matrix m n R) (j : n) :
    standardFormHalfspaceMatrix A (.inr j) j = -1 := by
  simp [standardFormHalfspaceMatrix_def]

/-- Off-diagonal lower nonnegativity block entry of `standardFormHalfspaceMatrix A`. -/
@[simp, grind =] lemma standardFormHalfspaceMatrix_inr_of_ne [DecidableEq n] [Zero R] [One R]
    [Neg R] (A : Matrix m n R) {k j : n} (h : k ≠ j) :
    standardFormHalfspaceMatrix A (.inr k) j = 0 := by
  simp [standardFormHalfspaceMatrix_def, h]

/-- Half-space right-hand side `[b ; -b ; 0]` paired with `standardFormHalfspaceMatrix`. -/
def standardFormHalfspaceRhs [Zero R] [Neg R] (b : m → R) : (m ⊕ m) ⊕ n → R :=
  Sum.elim (Sum.elim b (-b)) (fun _ ↦ 0)

/-- Definitional unfolding of `standardFormHalfspaceRhs`. -/
lemma standardFormHalfspaceRhs_def [Zero R] [Neg R] (b : m → R) :
    (standardFormHalfspaceRhs b : (m ⊕ m) ⊕ n → R) =
      Sum.elim (Sum.elim b (-b)) (fun _ ↦ 0) := by rfl

/-- Upper positive block entry of `standardFormHalfspaceRhs b`. -/
@[simp, grind =] lemma standardFormHalfspaceRhs_inl_inl [Zero R] [Neg R] (b : m → R) (i : m) :
    (standardFormHalfspaceRhs b : (m ⊕ m) ⊕ n → R) (.inl (.inl i)) = b i := by rfl

/-- Upper negated block entry of `standardFormHalfspaceRhs b`. -/
@[simp, grind =] lemma standardFormHalfspaceRhs_inl_inr [Zero R] [Neg R] (b : m → R) (i : m) :
    (standardFormHalfspaceRhs b : (m ⊕ m) ⊕ n → R) (.inl (.inr i)) = -(b i) := by rfl

/-- Lower nonnegativity block entry of `standardFormHalfspaceRhs b`. -/
@[simp, grind =] lemma standardFormHalfspaceRhs_inr [Zero R] [Neg R] (b : m → R) (j : n) :
    (standardFormHalfspaceRhs b : (m ⊕ m) ⊕ n → R) (.inr j) = 0 := by rfl

private lemma standardFormHalfspaceMatrix_mulVec_inl_inl [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix m n R) (x : n → R) (i : m) :
    (standardFormHalfspaceMatrix A *ᵥ x) (.inl (.inl i)) = (A *ᵥ x) i := rfl

private lemma standardFormHalfspaceMatrix_mulVec_inl_inr [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix m n R) (x : n → R) (i : m) :
    (standardFormHalfspaceMatrix A *ᵥ x) (.inl (.inr i)) = -((A *ᵥ x) i) := by
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]

private lemma standardFormHalfspaceMatrix_mulVec_inr [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix m n R) (x : n → R) (j : n) :
    (standardFormHalfspaceMatrix A *ᵥ x) (.inr j) = -(x j) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∑ k : n, standardFormHalfspaceMatrix A (.inr j) k * x k =
      ∑ k : n, if j = k then -(x k) else 0 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  rw [hsum, Finset.sum_ite_eq Finset.univ j (fun k ↦ -(x k))]
  simp

/-- Membership in the real half-space polyhedron of `standardFormHalfspaceMatrix A` and
`standardFormHalfspaceRhs b` is equivalent to standard-form primal feasibility
`A *ᵥ x = b ∧ ∀ j, 0 ≤ x j`. -/
theorem mem_halfspacePolyhedron_standardForm_iff [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    x ∈ (standardFormHalfspaceMatrix A).halfspacePolyhedron (standardFormHalfspaceRhs b) ↔
      LinearProgramming.IsPrimalFeasible A b x := by
  rw [Matrix.halfspacePolyhedron_def, Set.mem_ofPred_eq, LinearProgramming.isPrimalFeasible_iff]
  constructor
  · intro hle
    refine ⟨funext fun i ↦ le_antisymm ?_ ?_, fun j ↦ ?_⟩
    · simpa [standardFormHalfspaceMatrix_mulVec_inl_inl] using hle (.inl (.inl i))
    · have h := hle (.inl (.inr i))
      rw [standardFormHalfspaceMatrix_mulVec_inl_inr, standardFormHalfspaceRhs_inl_inr,
        neg_le_neg_iff] at h
      exact h
    · have h := hle (.inr j)
      rw [standardFormHalfspaceMatrix_mulVec_inr, standardFormHalfspaceRhs_inr,
        neg_nonpos] at h
      exact h
  · rintro ⟨hAx, hx0⟩ ((i | i) | j)
    · rw [standardFormHalfspaceMatrix_mulVec_inl_inl, standardFormHalfspaceRhs_inl_inl, hAx]
    · rw [standardFormHalfspaceMatrix_mulVec_inl_inr, standardFormHalfspaceRhs_inl_inr, hAx]
    · rw [standardFormHalfspaceMatrix_mulVec_inr, standardFormHalfspaceRhs_inr, neg_nonpos]
      exact hx0 j

/-- Set equality identifying the half-space polyhedron of `standardFormHalfspaceMatrix A` and
`standardFormHalfspaceRhs b` with `{x : n → ℝ | A *ᵥ x = b ∧ ∀ j, 0 ≤ x j}`. -/
theorem halfspacePolyhedron_standardForm_eq [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : m → ℝ) :
    (standardFormHalfspaceMatrix A).halfspacePolyhedron (standardFormHalfspaceRhs b) =
      {x : n → ℝ | A *ᵥ x = b ∧ ∀ j, 0 ≤ x j} := by
  ext x
  rw [mem_halfspacePolyhedron_standardForm_iff, LinearProgramming.isPrimalFeasible_iff,
    Set.mem_ofPred_eq]

end BlockMatrices

/-! ### 2. Row-basis ↔ primal basic-solution bridges -/

section RowBasisBasicSolutionBridge

private lemma sumElim_eq_self {m n K : Type*} (z : n ⊕ m → K) :
    Sum.elim (fun j ↦ z (.inl j)) (fun i ↦ z (.inr i)) = z := by
  ext (j | i) <;> rfl

/-- Nullspace characterization of `IsBasicSolution (slackAugMatrix A) b (Sum.elim x (b - A *ᵥ x))`
in terms of the active rows of `stackedConstraintMatrix A` at `x`. -/
private lemma isBasicSolution_slackAug_iff_active_nullspace
    {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    LinearProgramming.IsBasicSolution (slackAugMatrix A) b (Sum.elim x (b - A *ᵥ x)) ↔
      ∀ w : n → K,
        (∀ r : m ⊕ n, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r →
          stackedConstraintMatrix A r ⬝ᵥ w = 0) →
        w = 0 := by
  rw [LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero]
  have heq : slackAugMatrix A *ᵥ Sum.elim x (b - A *ᵥ x) = b := by
    rw [slackAugMatrix_mulVec_sumElim, add_sub_cancel]
  rw [and_iff_right heq]
  constructor
  · intro hker w hw
    have hz0 : Sum.elim w (-(A *ᵥ w)) = 0 := by
      refine hker (Sum.elim w (-(A *ᵥ w))) ?_ ?_
      · rw [slackAugMatrix_mulVec_sumElim, add_neg_cancel]
      · rintro (j | i) hne hzero
        · exact hne (by simpa using hw (.inr j) (by simpa using hzero))
        · have hact : stackedConstraintMatrix A (.inl i) ⬝ᵥ x =
              Sum.elim b (0 : n → K) (.inl i) := by
            have hbi : b i - (A *ᵥ x) i = 0 := by simpa using hzero
            simpa using (sub_eq_zero.mp hbi).symm
          have hAw : (A *ᵥ w) i = 0 := by simpa using hw (.inl i) hact
          exact hne (by simp [hAw])
    ext j
    simpa using congrFun hz0 (.inl j)
  · intro hact z hAz hsupp
    let w : n → K := fun j ↦ z (.inl j)
    let u : m → K := fun i ↦ z (.inr i)
    have hz : z = Sum.elim w u := (sumElim_eq_self z).symm
    have hwu : A *ᵥ w + u = 0 := by
      rw [← slackAugMatrix_mulVec_sumElim, ← hz, hAz]
    have hu : u = -(A *ᵥ w) := eq_neg_of_add_eq_zero_right hwu
    have hw0 : w = 0 := by
      refine hact w ?_
      rintro (i | j) hr
      · have hbi : (b - A *ᵥ x) i = 0 := by
          rw [Pi.sub_apply, sub_eq_zero]
          simpa using hr.symm
        have hui : u i = 0 := by
          by_contra hne
          exact hsupp (.inr i) hne (by simpa using hbi)
        have hAw : (A *ᵥ w) i = 0 := by
          have := congrFun hu i
          rw [hui, Pi.neg_apply] at this
          exact neg_eq_zero.mp this.symm
        simpa using hAw
      · have hxj : x j = 0 := by simpa using hr
        have hwj : w j = 0 := by
          by_contra hne
          exact hsupp (.inl j) hne (by simpa using hxj)
        simpa using hwj
    rw [hz, hw0, hu, hw0, Matrix.mulVec_zero, neg_zero]
    ext (j | i) <;> rfl

/-- If every vector orthogonal to a family of rows `M r` (`r ∈ S`) vanishes, then those rows span
all of `n → K`. -/
private lemma span_rows_eq_top_of_orth_eq_zero {ι n K : Type*} [Fintype n] [Field K]
    (M : Matrix ι n K) (S : Finset ι)
    (horth : ∀ w : n → K, (∀ r ∈ S, M r ⬝ᵥ w = 0) → w = 0) :
    Submodule.span K (Set.range fun r : S ↦ M r.1) = ⊤ := by
  classical
  by_contra hne
  have hlt : Submodule.span K (Set.range fun r : S ↦ M r.1) < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨φ, hφ_ne, hφ_le⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  let w : n → K := fun j ↦ φ (Pi.single j 1)
  have hdot : ∀ v : n → K, v ⬝ᵥ w = φ v := fun v ↦ by
    have hv : v = ∑ j : n, v j • Pi.single j (1 : K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv]
    rw [map_sum]
    simp [dotProduct, w, map_smul, smul_eq_mul]
  have hw0 : w = 0 := by
    refine horth w fun r hr ↦ ?_
    rw [hdot]
    exact hφ_le (Submodule.subset_span ⟨⟨r, hr⟩, rfl⟩)
  exact hφ_ne <| LinearMap.ext fun v ↦ by
    rw [← hdot, hw0, dotProduct_zero, LinearMap.zero_apply]

/-- Extracting a row basis `B ⊆ S` from a spanning finset of rows `S`. -/
private lemma exists_isRowBasis_subset_of_span_eq_top {ι n K : Type*} [Fintype n] [Field K]
    (M : Matrix ι n K) (S : Finset ι)
    (hspan : Submodule.span K (Set.range fun r : S ↦ M r.1) = ⊤) :
    ∃ B : Finset ι, B ⊆ S ∧ LinearProgramming.IsRowBasis M B := by
  classical
  have hspan_img : ⊤ ≤ Submodule.span K ((fun r ↦ M r) '' (S : Set ι)) := by
    rw [← hspan]
    refine Submodule.span_mono ?_
    rintro v ⟨⟨r, hr⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent K ((fun r ↦ M r) '' (S : Set ι))
  have ht_top : Submodule.span K t = ⊤ := top_le_iff.mp (ht_span ▸ hspan_img)
  have ht_fin : t.Finite := ((S.finite_toSet).image (fun r ↦ M r)).subset ht_sub
  have hchoose : ∀ v : t, ∃ r ∈ S, M r = v.1 := fun v ↦ by
    obtain ⟨r, hr, hMr⟩ := ht_sub v.2
    exact ⟨r, hr, hMr⟩
  choose idx hidx_mem hidx_eq using hchoose
  have hidx_inj : Function.Injective idx := fun v₁ v₂ hEq ↦ Subtype.ext <| by
    rw [← hidx_eq v₁, ← hidx_eq v₂, hEq]
  let : Fintype t := ht_fin.fintype
  let B : Finset ι := Finset.univ.image idx
  have hB_sub : B ⊆ S := by
    intro r hr
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr
    exact hidx_mem v
  have hcard_t : Fintype.card t = Fintype.card n := by
    have hsp : ⊤ ≤ Submodule.span K (Set.range (Subtype.val : t → n → K)) := by
      rw [Subtype.range_coe]
      exact ht_top.ge
    let b : Module.Basis t K (n → K) := Module.Basis.mk ht_li hsp
    have hfr := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi] at hfr
    exact hfr.symm
  have hB_card : B.card = Fintype.card n := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, hcard_t]
  let e : t ≃ B :=
    { toFun := fun v ↦ ⟨idx v, Finset.mem_image_of_mem idx (Finset.mem_univ v)⟩
      invFun := fun r ↦ Classical.choose (Finset.mem_image.mp r.2)
      left_inv := fun v ↦ by
        have hspec := Classical.choose_spec
          (Finset.mem_image.mp (Finset.mem_image_of_mem idx (Finset.mem_univ v)))
        exact hidx_inj hspec.2
      right_inv := fun r ↦ Subtype.ext <|
        (Classical.choose_spec (Finset.mem_image.mp r.2)).2 }
  have hli_B : LinearIndependent K (fun r : B ↦ M r.1) := by
    have hcomp : (fun r : B ↦ M r.1) ∘ e = fun v : t ↦ v.1 := by
      funext v
      exact hidx_eq v
    exact (linearIndependent_equiv e).mp (hcomp.symm ▸ ht_li)
  exact ⟨B, hB_sub, hB_card, hli_B⟩

/-- **Row-basis to standard-slack basic-solution compatibility**: any active row basis `B` of the
stacked constraint matrix `stackedConstraintMatrix A` certifies that
`Sum.elim x (b - A *ᵥ x)` is a basic solution of `slackAugMatrix A *ᵥ z = b`. -/
theorem isRowBasis_standardSlack_isBasicSolution_compat
    {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
    {A : Matrix m n K} {b : m → K} {x : n → K} {B : Finset (m ⊕ n)}
    (hB : LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B)
    (hact : ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r) :
    LinearProgramming.IsBasicSolution (slackAugMatrix A) b (Sum.elim x (b - A *ᵥ x)) := by
  rw [isBasicSolution_slackAug_iff_active_nullspace]
  intro w hw
  have hwB : ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ w = 0 := fun r hr ↦ hw r (hact r hr)
  have h0B : ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ (0 : n → K) = 0 := fun _ _ ↦ dotProduct_zero _
  exact (hB.basicSol_eq_of_forall_eq (b := 0) hwB).trans
    (hB.basicSol_eq_of_forall_eq (b := 0) h0B).symm

/-- Specialization of `isRowBasis_standardSlack_isBasicSolution_compat` to the unique row-basis
solution `hB.basicSol (Sum.elim b 0)`. -/
theorem isRowBasis_basicSol_standardSlack_isBasicSolution
    {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
    {A : Matrix m n K} {b : m → K} {B : Finset (m ⊕ n)}
    (hB : LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B) :
    LinearProgramming.IsBasicSolution (slackAugMatrix A) b
      (Sum.elim (hB.basicSol (Sum.elim b 0)) (b - A *ᵥ hB.basicSol (Sum.elim b 0))) :=
  isRowBasis_standardSlack_isBasicSolution_compat hB fun _ hr ↦ hB.basicSol_spec (Sum.elim b 0) hr

/-- **Exact equivalence between standard-slack basic solutions and active stacked row bases**:
`Sum.elim x s` is a basic solution of `slackAugMatrix A *ᵥ z = b` if and only if
`s = b - A *ᵥ x` and there exists a row basis `B` of `stackedConstraintMatrix A` all of whose rows
are active at `x`. -/
theorem isBasicSolution_standardSlack_iff_exists_isRowBasis
    {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] [Field K]
    {A : Matrix m n K} {b : m → K} {x : n → K} {s : m → K} :
    LinearProgramming.IsBasicSolution (slackAugMatrix A) b (Sum.elim x s) ↔
      s = b - A *ᵥ x ∧
        ∃ B : Finset (m ⊕ n), LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B ∧
          ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r := by
  classical
  constructor
  · intro hbasic
    have hs : s = b - A *ᵥ x := by
      have hmul := hbasic.mulVec_eq
      rw [slackAugMatrix_mulVec_sumElim] at hmul
      exact eq_sub_of_add_eq' hmul
    refine ⟨hs, ?_⟩
    subst hs
    have horth := isBasicSolution_slackAug_iff_active_nullspace.mp hbasic
    let S : Finset (m ⊕ n) :=
      Finset.univ.filter fun r ↦ stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r
    have hspan : Submodule.span K (Set.range fun r : S ↦ stackedConstraintMatrix A r.1) = ⊤ :=
      span_rows_eq_top_of_orth_eq_zero (stackedConstraintMatrix A) S fun w hw ↦
        horth w fun r hr ↦ hw r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)
    obtain ⟨B, hBS, hB⟩ :=
      exists_isRowBasis_subset_of_span_eq_top (stackedConstraintMatrix A) S hspan
    exact ⟨B, hB, fun r hr ↦ (Finset.mem_filter.mp (hBS hr)).2⟩
  · rintro ⟨rfl, B, hB, hact⟩
    exact isRowBasis_standardSlack_isBasicSolution_compat hB hact

/-- **Exact equivalence for standard equality form**: `x` is a basic solution of `A *ᵥ x = b` if
and only if `A *ᵥ x = b` and there exists an active row basis `B` of
`stackedConstraintMatrix A`. -/
theorem isBasicSolution_iff_exists_isRowBasis_stacked
    {m n K : Type*} [Finite m] [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    LinearProgramming.IsBasicSolution A b x ↔
      A *ᵥ x = b ∧
        ∃ B : Finset (m ⊕ n), LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B ∧
          ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r := by
  classical
  have := Fintype.ofFinite m
  have hbridge :
      LinearProgramming.IsBasicSolution A b x ↔
        LinearProgramming.IsBasicSolution (slackAugMatrix A) b (Sum.elim x 0) := by
    rw [LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero,
      LinearProgramming.isBasicSolution_iff_eq_zero_of_mulVec_eq_zero,
      slackAugMatrix_mulVec_sumElim, add_zero]
    refine and_congr_right fun _ ↦ ⟨fun hker z hAz hsupp ↦ ?_, fun hker w hAw hsupp ↦ ?_⟩
    · let w : n → K := fun j ↦ z (.inl j)
      let u : m → K := fun i ↦ z (.inr i)
      have hz : z = Sum.elim w u := (sumElim_eq_self z).symm
      have hu : u = 0 := funext fun i ↦ by
        by_contra hne
        exact hsupp (.inr i) hne rfl
      have hAw : A *ᵥ w = 0 := by
        rw [hz, hu, slackAugMatrix_mulVec_sumElim, add_zero] at hAz
        exact hAz
      have hw : w = 0 := hker w hAw fun j hj ↦ hsupp (.inl j) hj
      rw [hz, hw, hu]
      ext (j | i) <;> rfl
    · have hz0 : Sum.elim w (0 : m → K) = 0 := by
        refine hker (Sum.elim w 0) ?_ ?_
        · rw [slackAugMatrix_mulVec_sumElim, hAw, add_zero]
        · rintro (j | i) hne
          · exact hsupp j hne
          · exact absurd rfl hne
      ext j
      simpa using congrFun hz0 (.inl j)
  rw [hbridge, isBasicSolution_standardSlack_iff_exists_isRowBasis]
  refine and_congr_left fun _ ↦ ?_
  rw [eq_comm, sub_eq_zero, eq_comm]

/-- **Finiteness of active stacked row-basis solutions**: transported directly from
`LinearProgramming.finite_setOf_isBasicSolution` via coordinate projection on the slack-augmented
system. -/
theorem finite_setOf_activeRowBasis_stacked
    {m n K : Type*} [Finite m] [Fintype n] [DecidableEq n] [Field K]
    (A : Matrix m n K) (b : m → K) :
    {x : n → K | ∃ B : Finset (m ⊕ n),
      LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B ∧
      ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r}.Finite := by
  classical
  have := Fintype.ofFinite m
  have hfin := (LinearProgramming.finite_setOf_isBasicSolution (slackAugMatrix A) b).image
    (fun z : n ⊕ m → K ↦ fun j : n ↦ z (.inl j))
  refine hfin.subset ?_
  rintro x ⟨B, hB, hact⟩
  exact ⟨Sum.elim x (b - A *ᵥ x), isRowBasis_standardSlack_isBasicSolution_compat hB hact, rfl⟩

end RowBasisBasicSolutionBridge

/-! ### 3. Polyhedral extreme-point characterizations and row-rank support sparsity -/

section ExtremePointsAndRank

/-- **Exact extreme-point characterization of nonnegative basic solutions**: over any linearly
ordered field `K`, `x` is a nonnegative basic solution of `A *ᵥ x = b` if and only if `x` is an
extreme point of `{y : n → K | A *ᵥ y = b ∧ ∀ j, 0 ≤ y j}`. -/
theorem isBasicSolution_nonneg_iff_polyhedronExtreme
    {m n K : Type*} [Finite m] [Fintype n] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    (LinearProgramming.IsBasicSolution A b x ∧ ∀ j, 0 ≤ x j) ↔
      x ∈ Set.extremePoints K {y : n → K | A *ᵥ y = b ∧ ∀ j, 0 ≤ y j} := by
  rw [← LinearProgramming.isBasicFeasible_iff_isBasicSolution_and_nonneg,
    PaperLib.LinearProgramming.isBasicFeasible_iff_mem_extremePoints]
  rfl

/-- Real half-space polyhedron specialization of `isBasicSolution_nonneg_iff_polyhedronExtreme` via
`standardFormHalfspaceMatrix` and `Matrix.halfspacePolyhedron`. -/
theorem isBasicSolution_nonneg_iff_halfspacePolyhedron_extreme
    {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} :
    (LinearProgramming.IsBasicSolution A b x ∧ ∀ j, 0 ≤ x j) ↔
      x ∈ Set.extremePoints ℝ
        ((standardFormHalfspaceMatrix A).halfspacePolyhedron (standardFormHalfspaceRhs b)) := by
  rw [halfspacePolyhedron_standardForm_eq]
  exact isBasicSolution_nonneg_iff_polyhedronExtreme

private lemma slackLift_combo {m n K : Type*} [Fintype n] [CommRing K]
    (A : Matrix m n K) (b : m → K) {a c : K} (hac : a + c = 1) (y₁ y₂ : n → K) :
    Sum.elim (a • y₁ + c • y₂) (b - A *ᵥ (a • y₁ + c • y₂)) =
      a • Sum.elim y₁ (b - A *ᵥ y₁) + c • Sum.elim y₂ (b - A *ᵥ y₂) := by
  ext (j | i)
  · simp [Pi.add_apply, Pi.smul_apply]
  · simp only [Sum.elim_inr, Pi.sub_apply, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    calc b i - (a * (A *ᵥ y₁) i + c * (A *ᵥ y₂) i)
        = (a + c) * b i - (a * (A *ᵥ y₁) i + c * (A *ᵥ y₂) i) := by rw [hac, one_mul]
      _ = a * (b i - (A *ᵥ y₁) i) + c * (b i - (A *ᵥ y₂) i) := by ring

/-- **Extreme-point characterization of inequality-form polyhedra via standard slack**: over any
linearly ordered field `K`, `x` is an extreme point of `{y : n → K | A *ᵥ y ≤ b ∧ ∀ j, 0 ≤ y j}`
if and only if `Sum.elim x (b - A *ᵥ x)` is a basic solution of `slackAugMatrix A *ᵥ z = b`,
`0 ≤ x`, and `A *ᵥ x ≤ b`. -/
theorem isBasicSolution_standardSlack_nonneg_iff_polyhedronExtreme
    {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    (LinearProgramming.IsBasicSolution (slackAugMatrix A) b (Sum.elim x (b - A *ᵥ x)) ∧
        (∀ j, 0 ≤ x j) ∧ A *ᵥ x ≤ b) ↔
      x ∈ Set.extremePoints K {y : n → K | A *ᵥ y ≤ b ∧ ∀ j, 0 ≤ y j} := by
  let P : Set (n → K) := {y : n → K | A *ᵥ y ≤ b ∧ ∀ j, 0 ≤ y j}
  let Q : Set (n ⊕ m → K) := {z : n ⊕ m → K | slackAugMatrix A *ᵥ z = b ∧ ∀ c, 0 ≤ z c}
  let φ : (n → K) → (n ⊕ m → K) := fun y ↦ Sum.elim y (b - A *ᵥ y)
  have hφ_mem : ∀ y, φ y ∈ Q ↔ y ∈ P := fun y ↦ by
    change LinearProgramming.IsPrimalFeasible (slackAugMatrix A) b (Sum.elim y (b - A *ᵥ y)) ↔ _
    rw [isPrimalFeasible_slackAugMatrix_iff]
    simp [P]
  have hQ_eq : ∀ z ∈ Q, ∃ y ∈ P, φ y = z := fun z hz ↦ by
    let y : n → K := fun j ↦ z (.inl j)
    let s : m → K := fun i ↦ z (.inr i)
    have hzy : z = Sum.elim y s := (sumElim_eq_self z).symm
    have hfeas : LinearProgramming.IsPrimalFeasible (slackAugMatrix A) b (Sum.elim y s) := by
      rwa [← hzy]
    obtain ⟨hs, hle, hy0⟩ := isPrimalFeasible_slackAugMatrix_iff.mp hfeas
    exact ⟨y, ⟨hle, hy0⟩, by simp only [φ, ← hs]; exact hzy.symm⟩
  have hφ_inj : Function.Injective φ := fun y₁ y₂ hEq ↦ funext fun j ↦ by
    simpa [φ] using congrFun hEq (.inl j)
  have hnonneg : (∀ c, 0 ≤ φ x c) ↔ (∀ j, 0 ≤ x j) ∧ A *ᵥ x ≤ b := by
    constructor
    · intro h
      exact ⟨fun j ↦ by simpa [φ] using h (.inl j),
        fun i ↦ sub_nonneg.mp (by simpa [φ] using h (.inr i))⟩
    · rintro ⟨hx0, hle⟩ (j | i)
      · simpa [φ] using hx0 j
      · simpa [φ, sub_nonneg] using hle i
  rw [← hnonneg]
  have hstep : (LinearProgramming.IsBasicSolution (slackAugMatrix A) b (φ x) ∧ ∀ c, 0 ≤ φ x c) ↔
      φ x ∈ Set.extremePoints K Q := isBasicSolution_nonneg_iff_polyhedronExtreme
  rw [hstep]
  constructor
  · intro hφx
    refine ⟨(hφ_mem x).mp hφx.1, fun y₁ hy₁ y₂ hy₂ hxseg ↦ ?_⟩
    obtain ⟨a, c, ha, hc, hac, hyEq⟩ := hxseg
    have hsegQ : φ x ∈ openSegment K (φ y₁) (φ y₂) :=
      ⟨a, c, ha, hc, hac, by rw [← slackLift_combo A b hac y₁ y₂, hyEq]⟩
    have hEq := hφx.2 ((hφ_mem y₁).mpr hy₁) ((hφ_mem y₂).mpr hy₂) hsegQ
    exact hφ_inj hEq
  · intro hx
    refine ⟨(hφ_mem x).mpr hx.1, fun z₁ hz₁ z₂ hz₂ hsegQ ↦ ?_⟩
    obtain ⟨y₁, hy₁, rfl⟩ := hQ_eq z₁ hz₁
    obtain ⟨y₂, hy₂, rfl⟩ := hQ_eq z₂ hz₂
    obtain ⟨a, c, ha, hc, hac, hzEq⟩ := hsegQ
    have hxseg : x ∈ openSegment K y₁ y₂ := by
      refine ⟨a, c, ha, hc, hac, ?_⟩
      ext j
      simpa [φ, Pi.add_apply, Pi.smul_apply] using congrFun hzEq (.inl j)
    have hEq := hx.2 hy₁ hy₂ hxseg
    exact congrArg φ hEq

/-- **Active row-basis extreme-point characterization for inequality polyhedra**: `x` is an
extreme point of `{y : n → K | A *ᵥ y ≤ b ∧ ∀ j, 0 ≤ y j}` if and only if `x` is feasible and
some row basis `B` of `stackedConstraintMatrix A` is active at `x`. -/
theorem exists_isRowBasis_stacked_iff_polyhedronExtreme
    {m n K : Type*} [Finite m] [Fintype n] [DecidableEq n]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {x : n → K} :
    ((A *ᵥ x ≤ b ∧ ∀ j, 0 ≤ x j) ∧
        ∃ B : Finset (m ⊕ n), LinearProgramming.IsRowBasis (stackedConstraintMatrix A) B ∧
          ∀ r ∈ B, stackedConstraintMatrix A r ⬝ᵥ x = Sum.elim b 0 r) ↔
      x ∈ Set.extremePoints K {y : n → K | A *ᵥ y ≤ b ∧ ∀ j, 0 ≤ y j} := by
  classical
  have := Fintype.ofFinite m
  rw [← isBasicSolution_standardSlack_nonneg_iff_polyhedronExtreme,
    isBasicSolution_standardSlack_iff_exists_isRowBasis]
  simp [and_comm]

/-- Equality of matrix rank and row-space dimension over a field. -/
theorem matrix_rank_eq_rowRank {m n K : Type*} [Finite m] [Fintype n] [Field K]
    (A : Matrix m n K) :
    A.rank = Module.finrank K (Submodule.span K (Set.range fun i : m ↦ A i)) := by
  have := Fintype.ofFinite m
  have hrange : LinearMap.range Aᵀ.mulVecLin = Submodule.span K (Set.range fun i : m ↦ A i) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      have hcomb : Aᵀ *ᵥ v = ∑ i : m, v i • A i := by
        ext j
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [Matrix.mulVecLin_apply, hcomb]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      classical
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp
  rw [← Matrix.rank_transpose, Matrix.rank, hrange]

/-- **Rank sparsity bound for basic solutions**: over a field with decidable equality, the finite
nonzero support of any basic solution of `A *ᵥ x = b` has cardinality at most `A.rank`. -/
theorem isBasicSolution_supportCard_le_rank {m n K : Type*} [Fintype n] [Field K] [DecidableEq K]
    {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : LinearProgramming.IsBasicSolution A b x) :
    (Finset.univ.filter fun j : n ↦ x j ≠ 0).card ≤ A.rank := by
  classical
  have hmem : ∀ j : n, (fun i : m ↦ A i j) ∈ LinearMap.range A.mulVecLin := fun j ↦
    ⟨Pi.single j 1, Matrix.mulVec_single_one A j⟩
  let v : {j : n // x j ≠ 0} → LinearMap.range A.mulVecLin := fun j ↦ ⟨fun i ↦ A i j.1, hmem j.1⟩
  have hli : LinearIndependent K v :=
    LinearIndependent.of_comp (LinearMap.range A.mulVecLin).subtype hx.linearIndependent
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_subtype] at hcard
  rw [Matrix.rank]
  convert hcard using 2

/-- **Row-rank support sparsity bound**: over a field with decidable equality, any basic solution
`x` of `A *ᵥ x = b` has at most `Module.finrank K (Submodule.span K (Set.range fun i : m ↦ A i))`
nonzero entries. -/
theorem isBasicSolution_supportCard_le_rowRank {m n K : Type*} [Finite m] [Fintype n]
    [Field K] [DecidableEq K] {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : LinearProgramming.IsBasicSolution A b x) :
    (Finset.univ.filter fun j : n ↦ x j ≠ 0).card ≤
      Module.finrank K (Submodule.span K (Set.range fun i : m ↦ A i)) := by
  rw [← matrix_rank_eq_rowRank A]
  exact isBasicSolution_supportCard_le_rank hx

/-- `Set.ncard` form of `isBasicSolution_supportCard_le_rowRank` without `[DecidableEq K]`. -/
theorem isBasicSolution_supportNcard_le_rowRank {m n K : Type*} [Finite m] [Fintype n]
    [Field K] {A : Matrix m n K} {b : m → K} {x : n → K}
    (hx : LinearProgramming.IsBasicSolution A b x) :
    {j : n | x j ≠ 0}.ncard ≤
      Module.finrank K (Submodule.span K (Set.range fun i : m ↦ A i)) := by
  classical
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  exact isBasicSolution_supportCard_le_rowRank hx

end ExtremePointsAndRank

/-! ### 4. Nondegenerate complementary-slackness uniqueness -/

section ComplementarySlacknessUniqueness

/-- **Primal optimal uniqueness under strict complementary slackness**: if `x` is basic feasible,
`y` is dual feasible with complementary slackness, and every zero coordinate of `x` has strictly
positive dual slack, then every primal optimal solution `x'` equals `x`. -/
theorem eq_of_isPrimalOptimal_of_strictComplementarySlackness
    {m n K : Type*} [Fintype m] [Fintype n] [CommRing K] [PartialOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c x x' : n → K} {y : m → K}
    (hx : PaperLib.LinearProgramming.IsBasicFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y)
    (hcs : ∀ j, LinearProgramming.dualSlack A c y j * x j = 0)
    (hstrict : ∀ j, x j = 0 → 0 < LinearProgramming.dualSlack A c y j)
    (hx' : LinearProgramming.IsPrimalOptimal A b c x') :
    x' = x := by
  have hxopt : LinearProgramming.IsPrimalOptimal A b c x :=
    LinearProgramming.isPrimalOptimal_of_complementary_slackness hx.isPrimalFeasible hy hcs
  have hobj_eq : c ⬝ᵥ x' = c ⬝ᵥ x :=
    le_antisymm (hx'.le_dotProduct hx.isPrimalFeasible) (hxopt.le_dotProduct hx'.isPrimalFeasible)
  have hgap : c ⬝ᵥ x = b ⬝ᵥ y :=
    (LinearProgramming.complementary_slackness_iff hx.isPrimalFeasible hy).mpr hcs
  have hcs' : ∀ j, LinearProgramming.dualSlack A c y j * x' j = 0 :=
    (LinearProgramming.complementary_slackness_iff hx'.isPrimalFeasible hy).mp (hobj_eq.trans hgap)
  have hsupp : ∀ j, x' j ≠ 0 → x j ≠ 0 := by
    intro j hx'ne hxj
    have hx'pos : 0 < x' j := lt_of_le_of_ne' (hx'.isPrimalFeasible.nonneg j) hx'ne
    have hprod : 0 < LinearProgramming.dualSlack A c y j * x' j :=
      mul_pos (hstrict j hxj) hx'pos
    exact (ne_of_gt hprod) (hcs' j)
  exact (LinearProgramming.eq_of_isBasicSolution_of_support_subset
    (LinearProgramming.IsBasicFeasible.isBasicSolution hx)
    hx'.isPrimalFeasible.mulVec_eq hsupp).symm

/-- **Existence and uniqueness of the primal optimal solution under strict complementary
slackness**. -/
theorem existsUnique_isPrimalOptimal_of_strictComplementarySlackness
    {m n K : Type*} [Fintype m] [Fintype n] [CommRing K] [PartialOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c x : n → K} {y : m → K}
    (hx : PaperLib.LinearProgramming.IsBasicFeasible A b x)
    (hy : LinearProgramming.IsDualFeasible A c y)
    (hcs : ∀ j, LinearProgramming.dualSlack A c y j * x j = 0)
    (hstrict : ∀ j, x j = 0 → 0 < LinearProgramming.dualSlack A c y j) :
    ∃! x' : n → K, LinearProgramming.IsPrimalOptimal A b c x' :=
  ⟨x, LinearProgramming.isPrimalOptimal_of_complementary_slackness hx.isPrimalFeasible hy hcs,
    fun _ hx' ↦ eq_of_isPrimalOptimal_of_strictComplementarySlackness hx hy hcs hstrict hx'⟩

/-- **Dual optimal uniqueness from a nondegenerate row basis of `Aᵀ`**: if `x` is primal feasible
and strictly positive on a row basis `B` of `Aᵀ`, and `y` is dual feasible with zero duality gap,
then every dual optimal solution `y'` equals `hB.basicSol c` (in particular, `y = hB.basicSol c`).
-/
theorem eq_of_isDualOptimal_of_nondegenerateRowBasis
    {m n K : Type*} [Fintype m] [Fintype n] [Field K] [PartialOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c x : n → K} {y y' : m → K} {B : Finset n}
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hB : LinearProgramming.IsRowBasis Aᵀ B)
    (hpos : ∀ j ∈ B, 0 < x j)
    (hy : LinearProgramming.IsDualFeasible A c y)
    (hgap : c ⬝ᵥ x = b ⬝ᵥ y)
    (hy' : LinearProgramming.IsDualOptimal A b c y') :
    y' = hB.basicSol c := by
  have hgap' : c ⬝ᵥ x = b ⬝ᵥ y' :=
    le_antisymm (hgap.trans_le (hy'.dotProduct_le hy))
      (LinearProgramming.weak_duality hx hy'.isDualFeasible)
  have hcs' : ∀ j, LinearProgramming.dualSlack A c y' j * x j = 0 :=
    (LinearProgramming.complementary_slackness_iff hx hy'.isDualFeasible).mp hgap'
  refine hB.basicSol_eq_of_forall_eq fun j hj ↦ ?_
  have hxj : x j ≠ 0 := ne_of_gt (hpos j hj)
  have hslack0 : LinearProgramming.dualSlack A c y' j = 0 :=
    (mul_eq_zero.mp (hcs' j)).resolve_right hxj
  rw [LinearProgramming.dualSlack_apply, sub_eq_zero] at hslack0
  exact hslack0.symm

/-- **Existence and uniqueness of the dual optimal solution at a nondegenerate basic optimal
pair**: under the hypotheses of `eq_of_isDualOptimal_of_nondegenerateRowBasis`, `y = hB.basicSol c`
and `y` is the unique dual optimal solution. -/
theorem existsUnique_isDualOptimal_of_nondegenerateBasicOptimal
    {m n K : Type*} [Fintype m] [Fintype n] [Field K] [PartialOrder K] [IsStrictOrderedRing K]
    {A : Matrix m n K} {b : m → K} {c x : n → K} {y : m → K} {B : Finset n}
    (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hB : LinearProgramming.IsRowBasis Aᵀ B)
    (hpos : ∀ j ∈ B, 0 < x j)
    (hy : LinearProgramming.IsDualFeasible A c y)
    (hgap : c ⬝ᵥ x = b ⬝ᵥ y) :
    y = hB.basicSol c ∧ ∃! y' : m → K, LinearProgramming.IsDualOptimal A b c y' := by
  have hcs : ∀ j, LinearProgramming.dualSlack A c y j * x j = 0 :=
    (LinearProgramming.complementary_slackness_iff hx hy).mp hgap
  have hyopt : LinearProgramming.IsDualOptimal A b c y :=
    LinearProgramming.isDualOptimal_of_complementary_slackness hx hy hcs
  have hy_eq : y = hB.basicSol c :=
    eq_of_isDualOptimal_of_nondegenerateRowBasis hx hB hpos hy hgap hyopt
  refine ⟨hy_eq, y, hyopt, fun y' hy' ↦ ?_⟩
  exact (eq_of_isDualOptimal_of_nondegenerateRowBasis hx hB hpos hy hgap hy').trans hy_eq.symm

end ComplementarySlacknessUniqueness

end Optimization.LPBasisHoffmanBlockInterop
