module

public import PaperLib.Optimization.IntegerProgramming.BlockFixing
public import PaperLib.Optimization.LinearProgramming.NormalEquations
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Matrix Incidence Bipartite Graphs, Row Activities, and Single-Row Propagation

Reusable mixed-integer linear programming presolve infrastructure in two parts:

1. **Variable–constraint incidence bipartite graphs (`namespace PaperLib.Matrix`)**: associates to
   any matrix `A : Matrix m n R` its bipartite simple graph
   `PaperLib.Matrix.incidenceBipartiteGraph` on vertex set `m ⊕ n` in which row vertex `Sum.inl i`
   and column vertex `Sum.inr j` are adjacent if and only if `A i j ≠ 0`. Connects vertex
   neighborhoods and degrees to `Matrix.rowSupport`, `Matrix.colSupport`, `Matrix.rowNnz`, and
   `Matrix.colNnz`, constructs the canonical bijection
   `PaperLib.Matrix.incidenceSupportEquivEdgeSet :`
   `A.supportPattern ≃ (PaperLib.Matrix.incidenceBipartiteGraph A).edgeSet`, and proves that the
   edge count equals `A.nnz`.
2. **Partial variable fixing, row activity bounds, redundancy, infeasibility, and single-row
   logical propagation (`namespace PaperLib.Optimization`)**: formalizes Savelsbergh's row-activity
   calculus over `ℝ` under partial fixing `x_j = x̂_j` (`j ∈ F`) with unfixed variable set `S`,
   establishing sharp unit-interval and binary row-activity bounds, exact `iff` characterizations
   of redundant and infeasible rows (`PaperLib.Optimization.IsRedundantRow`,
   `PaperLib.Optimization.IsInfeasibleRow`), exact `iff` characterizations and soundness of
   single-row logical variable fixing to zero and to one (`PaperLib.Optimization.RowFixesToZero`,
   `PaperLib.Optimization.RowFixesToOne`), monotone conservative soundness over supersets of
   negative row entries, and concrete `Fin 3` positive and negative benchmark witnesses.

## Main declarations

- **Matrix incidence bipartite graph (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.incidenceBipartiteGraph`,
  `PaperLib.Matrix.isBipartiteWith_incidenceBipartiteGraph`,
  `PaperLib.Matrix.isBipartite_incidenceBipartiteGraph`,
  `PaperLib.Matrix.neighborSet_incidenceBipartiteGraph_inl`,
  `PaperLib.Matrix.neighborSet_incidenceBipartiteGraph_inr`,
  `PaperLib.Matrix.degree_incidenceBipartiteGraph_inl`,
  `PaperLib.Matrix.degree_incidenceBipartiteGraph_inr`,
  `PaperLib.Matrix.incidenceSupportEquivEdgeSet`,
  `PaperLib.Matrix.natCard_edgeSet_incidenceBipartiteGraph_eq_nnz`,
  `PaperLib.Matrix.card_edgeFinset_incidenceBipartiteGraph_eq_nnz`,
  `PaperLib.Matrix.exists_incidenceBipartiteGraph_adj_and_nnz_fin_three`,
  `PaperLib.Matrix.exists_not_incidenceBipartiteGraph_adj_fin_three`.
- **Row activities and positive/negative supports (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.fixedRowShift`, `PaperLib.Optimization.maxUnfixedActivity`,
  `PaperLib.Optimization.minUnfixedActivity`, `PaperLib.Optimization.posRowSupport`,
  `PaperLib.Optimization.negRowSupport`,
  `PaperLib.Optimization.disjoint_posRowSupport_negRowSupport`,
  `PaperLib.Optimization.maxUnfixedActivity_eq_sum_posRowSupport`,
  `PaperLib.Optimization.minUnfixedActivity_eq_sum_negRowSupport`,
  `PaperLib.Optimization.dotProduct_eq_fixedRowShift_add_sum`,
  `PaperLib.Optimization.minUnfixedActivity_le_sum`,
  `PaperLib.Optimization.sum_le_maxUnfixedActivity`,
  `PaperLib.Optimization.exists_isBinaryVec_sum_eq_maxUnfixedActivity`,
  `PaperLib.Optimization.exists_isBinaryVec_sum_eq_minUnfixedActivity`.
- **Redundant and infeasible rows (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.IsRedundantRow`, `PaperLib.Optimization.IsInfeasibleRow`,
  `PaperLib.Optimization.isRedundantRow_iff_forall_unitInterval_on`,
  `PaperLib.Optimization.isRedundantRow_iff_forall_isBinary_on`,
  `PaperLib.Optimization.isInfeasibleRow_iff_not_exists_unitInterval_on`,
  `PaperLib.Optimization.isInfeasibleRow_iff_not_exists_isBinary_on`.
- **Single-row logical variable fixing (`PaperLib.Optimization`)**:
  `PaperLib.Optimization.RowFixesToZero`, `PaperLib.Optimization.RowFixesToOne`,
  `PaperLib.Optimization.rowFixesToOne_iff_sub`, `PaperLib.Optimization.rowFixesToOne_iff_erase`,
  `PaperLib.Optimization.rowFixesToZero_iff_not_exists_unitInterval_eq_one`,
  `PaperLib.Optimization.rowFixesToZero_iff_not_exists_isBinary_eq_one`,
  `PaperLib.Optimization.eq_zero_of_rowFixesToZero`,
  `PaperLib.Optimization.rowFixesToOne_iff_not_exists_unitInterval_eq_zero`,
  `PaperLib.Optimization.rowFixesToOne_iff_not_exists_isBinary_eq_zero`,
  `PaperLib.Optimization.eq_one_of_rowFixesToOne`,
  `PaperLib.Optimization.sum_le_sum_negRowSupport_of_superset_neg`,
  `PaperLib.Optimization.rowFixesToZero_of_superset_neg`,
  `PaperLib.Optimization.rowFixesToOne_of_superset_neg`,
  `PaperLib.Optimization.rowFixesToOne_of_superset_neg_erase`,
  `PaperLib.Optimization.exists_isRedundantRow_fin_three`,
  `PaperLib.Optimization.exists_not_isRedundantRow_fin_three`,
  `PaperLib.Optimization.exists_isInfeasibleRow_fin_three`,
  `PaperLib.Optimization.exists_rowFixesToZero_fin_three`,
  `PaperLib.Optimization.exists_not_rowFixesToZero_fin_three`,
  `PaperLib.Optimization.exists_rowFixesToOne_fin_three`,
  `PaperLib.Optimization.exists_not_rowFixesToOne_fin_three`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Matrix variable–constraint incidence bipartite graph -/

section IncidenceBipartiteGraph

/-- Variable–constraint incidence bipartite graph of a matrix `A : Matrix m n R` on vertex set
`m ⊕ n`, where constraint vertex `Sum.inl i` and variable vertex `Sum.inr j` are adjacent if and
only if `A i j ≠ 0`, and vertices within the same part are never adjacent. -/
@[expose]
def incidenceBipartiteGraph {m n R : Type*} [Zero R] (A : Matrix m n R) :
    SimpleGraph (m ⊕ n) where
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr j => A i j ≠ 0
    | Sum.inr j, Sum.inl i => A i j ≠ 0
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

theorem incidenceBipartiteGraph_def {m n R : Type*} [Zero R] (A : Matrix m n R) :
    incidenceBipartiteGraph A =
      { Adj := fun u v ↦ match u, v with
          | Sum.inl i, Sum.inr j => A i j ≠ 0
          | Sum.inr j, Sum.inl i => A i j ≠ 0
          | Sum.inl _, Sum.inl _ => False
          | Sum.inr _, Sum.inr _ => False
        symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
        loopless := ⟨fun u h ↦ by cases u <;> exact h⟩ } := rfl

@[simp, grind =]
theorem incidenceBipartiteGraph_adj_inl_inr {m n R : Type*} [Zero R] (A : Matrix m n R)
    (i : m) (j : n) :
    (incidenceBipartiteGraph A).Adj (Sum.inl i) (Sum.inr j) ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind =]
theorem incidenceBipartiteGraph_adj_inr_inl {m n R : Type*} [Zero R] (A : Matrix m n R)
    (j : n) (i : m) :
    (incidenceBipartiteGraph A).Adj (Sum.inr j) (Sum.inl i) ↔ A i j ≠ 0 := Iff.rfl

@[simp, grind .]
theorem not_incidenceBipartiteGraph_adj_inl_inl {m n R : Type*} [Zero R] (A : Matrix m n R)
    (i₁ i₂ : m) :
    ¬ (incidenceBipartiteGraph A).Adj (Sum.inl i₁) (Sum.inl i₂) := id

@[simp, grind .]
theorem not_incidenceBipartiteGraph_adj_inr_inr {m n R : Type*} [Zero R] (A : Matrix m n R)
    (j₁ j₂ : n) :
    ¬ (incidenceBipartiteGraph A).Adj (Sum.inr j₁) (Sum.inr j₂) := id

@[simp]
theorem incidenceBipartiteGraph_zero {m n R : Type*} [Zero R] :
    incidenceBipartiteGraph (0 : Matrix m n R) = ⊥ := by
  ext u v
  cases u <;> cases v <;> simp

/-- Decidability of adjacency in `incidenceBipartiteGraph A` when equality in `R` is decidable. -/
instance instDecidableRelIncidenceBipartiteGraphAdj {m n R : Type*} [Zero R] [DecidableEq R]
    (A : Matrix m n R) : DecidableRel (incidenceBipartiteGraph A).Adj
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (A i j ≠ 0))
  | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (A i j ≠ 0))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- `incidenceBipartiteGraph A` is bipartite with explicit parts `Set.range Sum.inl` and
`Set.range Sum.inr`. -/
theorem isBipartiteWith_incidenceBipartiteGraph {m n R : Type*} [Zero R] (A : Matrix m n R) :
    (incidenceBipartiteGraph A).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨i, hi⟩ ⟨j, hj⟩ ↦ Sum.inl_ne_inr (hi.trans hj.symm)
  mem_of_adj := by
    rintro (i | j) (i' | j') hadj
    · exact False.elim hadj
    · exact Or.inl ⟨⟨i, rfl⟩, ⟨j', rfl⟩⟩
    · exact Or.inr ⟨⟨j, rfl⟩, ⟨i', rfl⟩⟩
    · exact False.elim hadj

/-- Every matrix variable–constraint incidence graph `incidenceBipartiteGraph A` is bipartite
(`2`-colorable). -/
theorem isBipartite_incidenceBipartiteGraph {m n R : Type*} [Zero R] (A : Matrix m n R) :
    (incidenceBipartiteGraph A).IsBipartite :=
  (isBipartiteWith_incidenceBipartiteGraph A).isBipartite

/-- The neighbor set of row vertex `Sum.inl i` in `incidenceBipartiteGraph A` is the image of
`A.rowSupport i` under `Sum.inr`. -/
theorem neighborSet_incidenceBipartiteGraph_inl {m n R : Type*} [Zero R] (A : Matrix m n R)
    (i : m) :
    (incidenceBipartiteGraph A).neighborSet (Sum.inl i) = Sum.inr '' A.rowSupport i := by
  ext v
  cases v with
  | inl i' => simp
  | inr j => simp

/-- The neighbor set of column vertex `Sum.inr j` in `incidenceBipartiteGraph A` is the image of
`A.colSupport j` under `Sum.inl`. -/
theorem neighborSet_incidenceBipartiteGraph_inr {m n R : Type*} [Zero R] (A : Matrix m n R)
    (j : n) :
    (incidenceBipartiteGraph A).neighborSet (Sum.inr j) = Sum.inl '' A.colSupport j := by
  ext v
  cases v with
  | inl i => simp
  | inr j' => simp

/-- The degree of row vertex `Sum.inl i` in `incidenceBipartiteGraph A` equals `A.rowNnz i`. -/
theorem degree_incidenceBipartiteGraph_inl {m n R : Type*} [Zero R] (A : Matrix m n R) (i : m)
    [Fintype ((incidenceBipartiteGraph A).neighborSet (Sum.inl i))] :
    (incidenceBipartiteGraph A).degree (Sum.inl i) = A.rowNnz i := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_incidenceBipartiteGraph_inl,
    Set.ncard_image_of_injective _ Sum.inr_injective, rowNnz_def]

/-- The degree of column vertex `Sum.inr j` in `incidenceBipartiteGraph A` equals `A.colNnz j`. -/
theorem degree_incidenceBipartiteGraph_inr {m n R : Type*} [Zero R] (A : Matrix m n R) (j : n)
    [Fintype ((incidenceBipartiteGraph A).neighborSet (Sum.inr j))] :
    (incidenceBipartiteGraph A).degree (Sum.inr j) = A.colNnz j := by
  rw [← SimpleGraph.ncard_neighborSet, neighborSet_incidenceBipartiteGraph_inr,
    Set.ncard_image_of_injective _ Sum.inl_injective, colNnz_def]

/-- Explicit bijection between the nonzero support `A.supportPattern` of `A : Matrix m n R` and
the edge set `(incidenceBipartiteGraph A).edgeSet`, sending `⟨(i, j), hij⟩` to the undirected
edge `s(Sum.inl i, Sum.inr j)`. -/
def incidenceSupportEquivEdgeSet {m n R : Type*} [Zero R] (A : Matrix m n R) :
    A.supportPattern ≃ (incidenceBipartiteGraph A).edgeSet where
  toFun p := ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩
  invFun e :=
    (Sym2.hrec (motive := fun s ↦ s ∈ (incidenceBipartiteGraph A).edgeSet → A.supportPattern)
      (fun u v ↦ match u, v with
        | Sum.inl i, Sum.inr j => fun h ↦ ⟨(i, j), h⟩
        | Sum.inr j, Sum.inl i => fun h ↦ ⟨(i, j), h⟩
        | Sum.inl _, Sum.inl _ => fun h ↦ False.elim h
        | Sum.inr _, Sum.inr _ => fun h ↦ False.elim h)
      (fun x y ↦ Function.hfunext
        (congrArg (· ∈ (incidenceBipartiteGraph A).edgeSet) Sym2.eq_swap)
        fun h₁ _ _ ↦ heq_of_eq <| by
          cases x <;> cases y
          · exact False.elim h₁
          · rfl
          · rfl
          · exact False.elim h₁)
      e.1) e.2
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hij⟩
    rfl
  right_inv := by
    rintro ⟨e, he⟩
    refine Subtype.ext ?_
    induction e using Sym2.ind with
    | h u v =>
      cases u <;> cases v
      · exact False.elim he
      · rfl
      · exact Sym2.eq_swap
      · exact False.elim he

@[simp, grind =]
theorem incidenceSupportEquivEdgeSet_apply {m n R : Type*} [Zero R] (A : Matrix m n R)
    (p : A.supportPattern) :
    incidenceSupportEquivEdgeSet A p = ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), p.2⟩ := by rfl

@[simp, grind =]
theorem incidenceSupportEquivEdgeSet_symm_apply_inl_inr {m n R : Type*} [Zero R]
    (A : Matrix m n R) (i : m) (j : n)
    (h : s(Sum.inl i, Sum.inr j) ∈ (incidenceBipartiteGraph A).edgeSet) :
    (incidenceSupportEquivEdgeSet A).symm ⟨s(Sum.inl i, Sum.inr j), h⟩ = ⟨(i, j), h⟩ := by rfl

@[simp, grind =]
theorem incidenceSupportEquivEdgeSet_symm_apply_inr_inl {m n R : Type*} [Zero R]
    (A : Matrix m n R) (j : n) (i : m)
    (h : s(Sum.inr j, Sum.inl i) ∈ (incidenceBipartiteGraph A).edgeSet) :
    (incidenceSupportEquivEdgeSet A).symm ⟨s(Sum.inr j, Sum.inl i), h⟩ = ⟨(i, j), h⟩ := by rfl

/-- Over finite row and column index types, the cardinality `Nat.card` of the edge set of
`incidenceBipartiteGraph A` equals the nonzero count `A.nnz`. -/
theorem natCard_edgeSet_incidenceBipartiteGraph_eq_nnz {m n R : Type*} [Finite m] [Finite n]
    [Zero R] (A : Matrix m n R) :
    Nat.card (incidenceBipartiteGraph A).edgeSet = A.nnz := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [Nat.card_eq_fintype_card, nnz_def, ← Set.fintypeCard_eq_ncard]
  exact Fintype.card_congr (incidenceSupportEquivEdgeSet A).symm

/-- Over finite row and column `Fintype`s with decidable adjacency, the edge-finset cardinality
`#(incidenceBipartiteGraph A).edgeFinset` equals the nonzero count `A.nnz`. -/
theorem card_edgeFinset_incidenceBipartiteGraph_eq_nnz {m n R : Type*} [Fintype m] [Fintype n]
    [Zero R] (A : Matrix m n R) [DecidableRel (incidenceBipartiteGraph A).Adj] :
    (incidenceBipartiteGraph A).edgeFinset.card = A.nnz := by
  rw [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card]
  exact natCard_edgeSet_incidenceBipartiteGraph_eq_nnz A

/-- Positive benchmark witness on `Fin 3`: a sparse `3 × 3` real matrix with `4` nonzeros whose
incidence bipartite graph realizes the expected cross-part adjacencies and edge count `4`. -/
theorem exists_incidenceBipartiteGraph_adj_and_nnz_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      (incidenceBipartiteGraph A).Adj (Sum.inl 0) (Sum.inr 0) ∧
      (incidenceBipartiteGraph A).Adj (Sum.inl 0) (Sum.inr 2) ∧
      (incidenceBipartiteGraph A).Adj (Sum.inl 1) (Sum.inr 1) ∧
      (incidenceBipartiteGraph A).Adj (Sum.inl 2) (Sum.inr 2) ∧
      Nat.card (incidenceBipartiteGraph A).edgeSet = 4 ∧
      A.nnz = 4 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of fun i j ↦
      if (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 1) ∨ (i = 2 ∧ j = 2) then 1 else 0
  have hSupp : A.supportPattern = {((0 : Fin 3), (0 : Fin 3)), (0, 2), (1, 1), (2, 2)} := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [A]
  have hNnz : A.nnz = 4 := by
    rw [nnz_def, hSupp]
    simp
  refine ⟨A, by simp [A], by simp [A], by simp [A], by simp [A], ?_, hNnz⟩
  rw [natCard_edgeSet_incidenceBipartiteGraph_eq_nnz, hNnz]

/-- Negative benchmark witness on `Fin 3`: a nonzero `3 × 3` real matrix exhibiting both
zero-entry cross-part non-adjacency and structural intra-part non-adjacency in
`incidenceBipartiteGraph A`. -/
theorem exists_not_incidenceBipartiteGraph_adj_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A ≠ 0 ∧
      ¬ (incidenceBipartiteGraph A).Adj (Sum.inl 0) (Sum.inr 1) ∧
      ¬ (incidenceBipartiteGraph A).Adj (Sum.inl 0) (Sum.inl 1) ∧
      ¬ (incidenceBipartiteGraph A).Adj (Sum.inr 0) (Sum.inr 2) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  have hNe : A ≠ 0 := fun h0 ↦ by
    have h00 : A 0 0 = 0 := by rw [h0]; rfl
    simp [A] at h00
  exact ⟨A, hNe, by simp [A], by simp, by simp⟩

end IncidenceBipartiteGraph

end PaperLib.Matrix

open Optimization

namespace PaperLib.Optimization

/-! ### 2. Partial fixing, row activities, redundancy, and single-row propagation -/

section RowActivitiesAndPropagation

variable {n : Type*}

/-- Fixed-variable contribution `∑ j ∈ F, a j * xHat j` to row activity `a ⬝ᵥ x` when variables in
`F` are fixed to `xHat`. -/
def fixedRowShift (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) : ℝ := ∑ j ∈ F, a j * xHat j

theorem fixedRowShift_def (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) :
    fixedRowShift a F xHat = ∑ j ∈ F, a j * xHat j := by rfl

@[simp, grind =] theorem fixedRowShift_apply (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) :
    fixedRowShift a F xHat = ∑ j ∈ F, a j * xHat j := by rfl

theorem fixedRowShift_empty (a : n → ℝ) (xHat : n → ℝ) :
    fixedRowShift a ∅ xHat = 0 := by simp

/-- Maximum unfixed row activity `∑ s ∈ S, max (a s) 0` over `x_s ∈ [0, 1]` (`s ∈ S`). -/
def maxUnfixedActivity (a : n → ℝ) (S : Finset n) : ℝ := ∑ s ∈ S, max (a s) 0

theorem maxUnfixedActivity_def (a : n → ℝ) (S : Finset n) :
    maxUnfixedActivity a S = ∑ s ∈ S, max (a s) 0 := by rfl

@[simp, grind =] theorem maxUnfixedActivity_apply (a : n → ℝ) (S : Finset n) :
    maxUnfixedActivity a S = ∑ s ∈ S, max (a s) 0 := by rfl

theorem maxUnfixedActivity_empty (a : n → ℝ) :
    maxUnfixedActivity a ∅ = 0 := by simp

/-- Maximum unfixed row activity is always nonnegative. -/
theorem maxUnfixedActivity_nonneg (a : n → ℝ) (S : Finset n) : 0 ≤ maxUnfixedActivity a S :=
  Finset.sum_nonneg fun s _ ↦ le_max_right (a s) 0

/-- Minimum unfixed row activity `∑ s ∈ S, min (a s) 0` over `x_s ∈ [0, 1]` (`s ∈ S`). -/
def minUnfixedActivity (a : n → ℝ) (S : Finset n) : ℝ := ∑ s ∈ S, min (a s) 0

theorem minUnfixedActivity_def (a : n → ℝ) (S : Finset n) :
    minUnfixedActivity a S = ∑ s ∈ S, min (a s) 0 := by rfl

@[simp, grind =] theorem minUnfixedActivity_apply (a : n → ℝ) (S : Finset n) :
    minUnfixedActivity a S = ∑ s ∈ S, min (a s) 0 := by rfl

theorem minUnfixedActivity_empty (a : n → ℝ) :
    minUnfixedActivity a ∅ = 0 := by simp

/-- Minimum unfixed row activity is always nonpositive. -/
theorem minUnfixedActivity_nonpos (a : n → ℝ) (S : Finset n) : minUnfixedActivity a S ≤ 0 :=
  Finset.sum_nonpos fun s _ ↦ min_le_right (a s) 0

/-- Minimum unfixed row activity never exceeds maximum unfixed row activity. -/
theorem minUnfixedActivity_le_maxUnfixedActivity (a : n → ℝ) (S : Finset n) :
    minUnfixedActivity a S ≤ maxUnfixedActivity a S :=
  (minUnfixedActivity_nonpos a S).trans (maxUnfixedActivity_nonneg a S)

/-- Classical subset `{s ∈ S | 0 < a s}` of unfixed indices with strictly positive row
coefficients. -/
noncomputable def posRowSupport (a : n → ℝ) (S : Finset n) : Finset n :=
  @Finset.filter n (fun s ↦ 0 < a s) (Classical.decPred _) S

theorem posRowSupport_def (a : n → ℝ) (S : Finset n) :
    posRowSupport a S = @Finset.filter n (fun s ↦ 0 < a s) (Classical.decPred _) S := by rfl

@[simp, grind =] theorem mem_posRowSupport_iff {a : n → ℝ} {S : Finset n} {s : n} :
    s ∈ posRowSupport a S ↔ s ∈ S ∧ 0 < a s := by simp [posRowSupport_def]

/-- `posRowSupport a S` is a subset of `S`. -/
theorem posRowSupport_subset (a : n → ℝ) (S : Finset n) : posRowSupport a S ⊆ S :=
  fun _ hs ↦ (mem_posRowSupport_iff.mp hs).1

/-- Classical subset `{s ∈ S | a s < 0}` of unfixed indices with strictly negative row
coefficients. -/
noncomputable def negRowSupport (a : n → ℝ) (S : Finset n) : Finset n :=
  @Finset.filter n (fun s ↦ a s < 0) (Classical.decPred _) S

theorem negRowSupport_def (a : n → ℝ) (S : Finset n) :
    negRowSupport a S = @Finset.filter n (fun s ↦ a s < 0) (Classical.decPred _) S := by rfl

@[simp, grind =] theorem mem_negRowSupport_iff {a : n → ℝ} {S : Finset n} {s : n} :
    s ∈ negRowSupport a S ↔ s ∈ S ∧ a s < 0 := by simp [negRowSupport_def]

/-- `negRowSupport a S` is a subset of `S`. -/
theorem negRowSupport_subset (a : n → ℝ) (S : Finset n) : negRowSupport a S ⊆ S :=
  fun _ hs ↦ (mem_negRowSupport_iff.mp hs).1

/-- Positive and negative row supports inside `S` are disjoint. -/
theorem disjoint_posRowSupport_negRowSupport (a : n → ℝ) (S : Finset n) :
    Disjoint (posRowSupport a S) (negRowSupport a S) :=
  Finset.disjoint_left.mpr fun _ hp hn ↦
    lt_asymm (mem_posRowSupport_iff.mp hp).2 (mem_negRowSupport_iff.mp hn).2

/-- `maxUnfixedActivity a S` equals the sum of `a` over `posRowSupport a S`. -/
theorem maxUnfixedActivity_eq_sum_posRowSupport (a : n → ℝ) (S : Finset n) :
    maxUnfixedActivity a S = ∑ s ∈ posRowSupport a S, a s := by
  rw [maxUnfixedActivity_def, posRowSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : 0 < a s
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (not_lt.mp h)]

/-- `minUnfixedActivity a S` equals the sum of `a` over `negRowSupport a S`. -/
theorem minUnfixedActivity_eq_sum_negRowSupport (a : n → ℝ) (S : Finset n) :
    minUnfixedActivity a S = ∑ s ∈ negRowSupport a S, a s := by
  rw [minUnfixedActivity_def, negRowSupport_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : a s < 0
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.mp h)]

/-- Partition decomposition of row activity `a ⬝ᵥ x` across disjoint fixed indices `F` (where `x`
agrees with `xHat`) and unfixed indices `S` covering a finite variable type `n`. -/
theorem dotProduct_eq_fixedRowShift_add_sum [Fintype n] {a x xHat : n → ℝ} {F S : Finset n}
    (hDisj : Disjoint F S) (hCover : ∀ i : n, i ∈ F ∨ i ∈ S)
    (hFix : ∀ j ∈ F, x j = xHat j) :
    a ⬝ᵥ x = fixedRowShift a F xHat + ∑ s ∈ S, a s * x s := by
  classical
  have hUniv : F ∪ S = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    exact hCover i
  change ∑ i : n, a i * x i = fixedRowShift a F xHat + ∑ s ∈ S, a s * x s
  rw [← hUniv, Finset.sum_union hDisj, fixedRowShift_def]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by rw [hFix j hj]

/-- Lower row-activity bound on `S`: if `0 ≤ x s ≤ 1` for every `s ∈ S`, then
`minUnfixedActivity a S ≤ ∑ s ∈ S, a s * x s`. -/
theorem minUnfixedActivity_le_sum {a x : n → ℝ} {S : Finset n}
    (hx : ∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) :
    minUnfixedActivity a S ≤ ∑ s ∈ S, a s * x s := by
  rw [minUnfixedActivity_def]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rcases hx s hs with ⟨hx0, hx1⟩
  rcases le_or_gt 0 (a s) with ha | ha
  · rw [min_eq_right ha]
    exact mul_nonneg ha hx0
  · rw [min_eq_left ha.le]
    nlinarith

/-- Upper row-activity bound on `S`: if `0 ≤ x s ≤ 1` for every `s ∈ S`, then
`∑ s ∈ S, a s * x s ≤ maxUnfixedActivity a S`. -/
theorem sum_le_maxUnfixedActivity {a x : n → ℝ} {S : Finset n}
    (hx : ∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) :
    ∑ s ∈ S, a s * x s ≤ maxUnfixedActivity a S := by
  rw [maxUnfixedActivity_def]
  refine Finset.sum_le_sum fun s hs ↦ ?_
  rcases hx s hs with ⟨hx0, hx1⟩
  rcases le_or_gt 0 (a s) with ha | ha
  · rw [max_eq_left ha]
    nlinarith
  · rw [max_eq_right ha.le]
    exact mul_nonpos_of_nonpos_of_nonneg ha.le hx0

/-- Binary attainment of `maxUnfixedActivity`: there exists a binary vector `x : n → ℝ`
(`IsBinaryVec x`) attaining `∑ s ∈ S, a s * x s = maxUnfixedActivity a S`. -/
theorem exists_isBinaryVec_sum_eq_maxUnfixedActivity (a : n → ℝ) (S : Finset n) :
    ∃ x : n → ℝ, IsBinaryVec x ∧ ∑ s ∈ S, a s * x s = maxUnfixedActivity a S := by
  classical
  refine ⟨fun i ↦ if 0 < a i then 1 else 0, fun i ↦ isBinary_ite (0 < a i), ?_⟩
  rw [maxUnfixedActivity_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : 0 < a s
  · simp [h, max_eq_left h.le]
  · simp [h, max_eq_right (not_lt.mp h)]

/-- Binary attainment of `minUnfixedActivity`: there exists a binary vector `x : n → ℝ`
(`IsBinaryVec x`) attaining `∑ s ∈ S, a s * x s = minUnfixedActivity a S`. -/
theorem exists_isBinaryVec_sum_eq_minUnfixedActivity (a : n → ℝ) (S : Finset n) :
    ∃ x : n → ℝ, IsBinaryVec x ∧ ∑ s ∈ S, a s * x s = minUnfixedActivity a S := by
  classical
  refine ⟨fun i ↦ if a i < 0 then 1 else 0, fun i ↦ isBinary_ite (a i < 0), ?_⟩
  rw [minUnfixedActivity_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases h : a s < 0
  · simp [h, min_eq_left h.le]
  · simp [h, min_eq_right (not_lt.mp h)]

/-- Single-row redundancy predicate under partial fixing `(F, xHat)` with unfixed set `S`: the
maximum achievable row activity `fixedRowShift a F xHat + maxUnfixedActivity a S` is at most `b`. -/
def IsRedundantRow (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ) : Prop :=
  fixedRowShift a F xHat + maxUnfixedActivity a S ≤ b

theorem isRedundantRow_def (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ) :
    IsRedundantRow a F xHat S b = (fixedRowShift a F xHat + maxUnfixedActivity a S ≤ b) := by rfl

@[simp, grind =]
theorem isRedundantRow_iff {a : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n} {b : ℝ} :
    IsRedundantRow a F xHat S b ↔ fixedRowShift a F xHat + maxUnfixedActivity a S ≤ b := Iff.rfl

/-- Single-row infeasibility predicate under partial fixing `(F, xHat)` with unfixed set `S`: the
right-hand side `b` is strictly below `fixedRowShift a F xHat + minUnfixedActivity a S`. -/
def IsInfeasibleRow (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ) : Prop :=
  b < fixedRowShift a F xHat + minUnfixedActivity a S

theorem isInfeasibleRow_def (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ) :
    IsInfeasibleRow a F xHat S b = (b < fixedRowShift a F xHat + minUnfixedActivity a S) := by rfl

@[simp, grind =]
theorem isInfeasibleRow_iff {a : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n} {b : ℝ} :
    IsInfeasibleRow a F xHat S b ↔ b < fixedRowShift a F xHat + minUnfixedActivity a S := Iff.rfl

/-- Exact unit-interval characterization of row redundancy: `IsRedundantRow a F xHat S b` holds if
and only if `fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b` for every `x` with `x_s ∈ [0, 1]` on
`S`. -/
theorem isRedundantRow_iff_forall_unitInterval_on {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} :
    IsRedundantRow a F xHat S b ↔
      ∀ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) →
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  rw [isRedundantRow_def]
  refine ⟨fun hRed x hx ↦ ?_, fun hAll ↦ ?_⟩
  · linarith [sum_le_maxUnfixedActivity (a := a) hx]
  · obtain ⟨x, hxBin, hSum⟩ := exists_isBinaryVec_sum_eq_maxUnfixedActivity a S
    have hLe := hAll x fun s _ ↦ (hxBin s).mem_Icc
    rwa [hSum] at hLe

/-- Exact binary characterization of row redundancy: `IsRedundantRow a F xHat S b` holds if and
only if `fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b` for every `x` binary on `S`. -/
theorem isRedundantRow_iff_forall_isBinary_on {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} :
    IsRedundantRow a F xHat S b ↔
      ∀ x : n → ℝ, (∀ s ∈ S, IsBinary (x s)) →
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  refine ⟨fun hRed x hx ↦ isRedundantRow_iff_forall_unitInterval_on.mp hRed x
    fun s hs ↦ (hx s hs).mem_Icc, fun hAll ↦ ?_⟩
  rw [isRedundantRow_def]
  obtain ⟨x, hxBin, hSum⟩ := exists_isBinaryVec_sum_eq_maxUnfixedActivity a S
  have hLe := hAll x fun s _ ↦ hxBin s
  rwa [hSum] at hLe

/-- Exact unit-interval characterization of row infeasibility: `IsInfeasibleRow a F xHat S b` holds
if and only if no `x` with `x_s ∈ [0, 1]` on `S` satisfies
`fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b`. -/
theorem isInfeasibleRow_iff_not_exists_unitInterval_on {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} :
    IsInfeasibleRow a F xHat S b ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  rw [isInfeasibleRow_def]
  refine ⟨fun hInf ⟨x, hx, hLe⟩ ↦ ?_, fun hNo ↦ ?_⟩
  · linarith [minUnfixedActivity_le_sum (a := a) hx]
  · by_contra hNotLt
    obtain ⟨x, hxBin, hSum⟩ := exists_isBinaryVec_sum_eq_minUnfixedActivity a S
    exact hNo ⟨x, fun s _ ↦ (hxBin s).mem_Icc, by linarith⟩

/-- Exact binary characterization of row infeasibility: `IsInfeasibleRow a F xHat S b` holds if and
only if no `x` binary on `S` satisfies `fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b`. -/
theorem isInfeasibleRow_iff_not_exists_isBinary_on {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} :
    IsInfeasibleRow a F xHat S b ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, IsBinary (x s)) ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  refine ⟨fun hInf ⟨x, hx, hLe⟩ ↦ isInfeasibleRow_iff_not_exists_unitInterval_on.mp hInf
    ⟨x, fun s hs ↦ (hx s hs).mem_Icc, hLe⟩, fun hNo ↦ ?_⟩
  rw [isInfeasibleRow_def]
  by_contra hNotLt
  obtain ⟨x, hxBin, hSum⟩ := exists_isBinaryVec_sum_eq_minUnfixedActivity a S
  exact hNo ⟨x, fun s _ ↦ hxBin s, by linarith⟩

/-- Single-row logical variable fixing to `0` at `k`: `k` lies in `posRowSupport a S` and setting
`x_k = 1` forces minimum row activity strictly above `b`. -/
def RowFixesToZero (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ)
    (k : n) : Prop :=
  k ∈ posRowSupport a S ∧ b < a k + (∑ s ∈ negRowSupport a S, a s) + fixedRowShift a F xHat

theorem rowFixesToZero_def (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ)
    (k : n) :
    RowFixesToZero a F xHat S b k =
      (k ∈ posRowSupport a S ∧
        b < a k + (∑ s ∈ negRowSupport a S, a s) + fixedRowShift a F xHat) := by rfl

@[simp, grind =]
theorem rowFixesToZero_iff {a : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n} {b : ℝ}
    {k : n} :
    RowFixesToZero a F xHat S b k ↔
      k ∈ posRowSupport a S ∧
        b < a k + (∑ s ∈ negRowSupport a S, a s) + fixedRowShift a F xHat := Iff.rfl

/-- Single-row logical variable fixing to `1` at `k`: `k` lies in `negRowSupport a S` and setting
`x_k = 0` forces minimum row activity across `S \ {k}` strictly above `b`. -/
def RowFixesToOne (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ)
    (k : n) : Prop :=
  k ∈ negRowSupport a S ∧
    b < (∑ s ∈ @Finset.erase n (Classical.decEq n) (negRowSupport a S) k, a s) +
      fixedRowShift a F xHat

theorem rowFixesToOne_def (a : n → ℝ) (F : Finset n) (xHat : n → ℝ) (S : Finset n) (b : ℝ)
    (k : n) :
    RowFixesToOne a F xHat S b k =
      (k ∈ negRowSupport a S ∧
        b < (∑ s ∈ @Finset.erase n (Classical.decEq n) (negRowSupport a S) k, a s) +
          fixedRowShift a F xHat) := by rfl

@[simp, grind =]
theorem rowFixesToOne_iff {a : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n} {b : ℝ}
    {k : n} :
    RowFixesToOne a F xHat S b k ↔
      k ∈ negRowSupport a S ∧
        b < (∑ s ∈ @Finset.erase n (Classical.decEq n) (negRowSupport a S) k, a s) +
          fixedRowShift a F xHat := Iff.rfl

/-- Over a type with `[DecidableEq n]`, `RowFixesToOne` uses the ambient `(negRowSupport a S).erase`
operation independently of the classical decidability instance. -/
theorem rowFixesToOne_iff_erase [DecidableEq n] {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} {k : n} :
    RowFixesToOne a F xHat S b k ↔
      k ∈ negRowSupport a S ∧
        b < (∑ s ∈ (negRowSupport a S).erase k, a s) + fixedRowShift a F xHat := by
  rw [rowFixesToOne_def]
  have hEq :
      @Finset.erase n (Classical.decEq n) (negRowSupport a S) k = (negRowSupport a S).erase k :=
    congrArg (fun inst : DecidableEq n ↦ @Finset.erase n inst (negRowSupport a S) k)
      (Subsingleton.elim _ _)
  rw [hEq]

/-- Equivalent subtraction formulation of `RowFixesToOne` avoiding `Finset.erase`:
`b < (∑ s ∈ negRowSupport a S, a s) - a k + fixedRowShift a F xHat`. -/
theorem rowFixesToOne_iff_sub {a : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n} {b : ℝ}
    {k : n} :
    RowFixesToOne a F xHat S b k ↔
      k ∈ negRowSupport a S ∧
        b < (∑ s ∈ negRowSupport a S, a s) - a k + fixedRowShift a F xHat := by
  classical
  rw [rowFixesToOne_iff_erase]
  refine and_congr_right fun hk ↦ ?_
  have hAdd := Finset.sum_erase_add (negRowSupport a S) a hk
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma negRowSupport_erase_of_pos [DecidableEq n] {a : n → ℝ} {S : Finset n} {k : n}
    (hk : 0 < a k) :
    negRowSupport a (S.erase k) = negRowSupport a S := by
  ext s
  simp only [mem_negRowSupport_iff, Finset.mem_erase]
  refine ⟨fun ⟨⟨_, hsS⟩, hsNeg⟩ ↦ ⟨hsS, hsNeg⟩, fun ⟨hsS, hsNeg⟩ ↦ ⟨⟨?_, hsS⟩, hsNeg⟩⟩
  rintro rfl
  exact lt_asymm hk hsNeg

private lemma negRowSupport_erase_eq_erase [DecidableEq n] (a : n → ℝ) (S : Finset n) (k : n) :
    negRowSupport a (S.erase k) = (negRowSupport a S).erase k := by
  ext s
  simp only [mem_negRowSupport_iff, Finset.mem_erase]
  tauto

private lemma not_exists_unitInterval_eq_one_of_rowFixesToZero {a : n → ℝ} {F : Finset n}
    {xHat : n → ℝ} {S : Finset n} {b : ℝ} {k : n} (hFix : RowFixesToZero a F xHat S b k) :
    ¬ ∃ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) ∧ x k = 1 ∧
      fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  classical
  rcases rowFixesToZero_iff.mp hFix with ⟨hk, hLt⟩
  rcases mem_posRowSupport_iff.mp hk with ⟨hkS, hak⟩
  rintro ⟨x, hx, hxk, hLe⟩
  have hSplit : ∑ s ∈ S, a s * x s = a k + ∑ s ∈ S.erase k, a s * x s := by
    rw [← Finset.add_sum_erase S (fun s ↦ a s * x s) hkS, hxk, mul_one]
  have hMinErase : ∑ s ∈ negRowSupport a S, a s ≤ ∑ s ∈ S.erase k, a s * x s := by
    rw [← negRowSupport_erase_of_pos hak, ← minUnfixedActivity_eq_sum_negRowSupport]
    exact minUnfixedActivity_le_sum fun s hs ↦ hx s (Finset.mem_of_mem_erase hs)
  linarith

/-- Exact binary characterization of `RowFixesToZero` for `k ∈ posRowSupport a S`:
`RowFixesToZero a F xHat S b k` holds if and only if no `x` binary on `S` with `x k = 1` satisfies
the row inequality. -/
theorem rowFixesToZero_iff_not_exists_isBinary_eq_one {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} {k : n} (hk : k ∈ posRowSupport a S) :
    RowFixesToZero a F xHat S b k ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, IsBinary (x s)) ∧ x k = 1 ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  classical
  rcases mem_posRowSupport_iff.mp hk with ⟨hkS, hak⟩
  refine ⟨fun hFix ⟨x, hx, hxk, hLe⟩ ↦
    not_exists_unitInterval_eq_one_of_rowFixesToZero hFix
      ⟨x, fun s hs ↦ (hx s hs).mem_Icc, hxk, hLe⟩, fun hNo ↦ ⟨hk, ?_⟩⟩
  by_contra hNotLt
  let x : n → ℝ := fun i ↦ if i = k ∨ a i < 0 then 1 else 0
  have hxBin : IsBinaryVec x := fun i ↦ isBinary_ite (i = k ∨ a i < 0)
  have hxk : x k = 1 := by simp [x]
  have hSum : ∑ s ∈ S, a s * x s = a k + ∑ s ∈ negRowSupport a S, a s := by
    rw [← Finset.add_sum_erase S (fun s ↦ a s * x s) hkS, hxk, mul_one]
    congr 1
    rw [← negRowSupport_erase_of_pos hak, negRowSupport_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : s ≠ k := (Finset.mem_erase.mp hs).1
    by_cases hneg : a s < 0 <;> simp [x, hne, hneg]
  exact hNo ⟨x, fun s _ ↦ hxBin s, hxk, by linarith⟩

/-- Exact unit-interval characterization of `RowFixesToZero` for `k ∈ posRowSupport a S`:
`RowFixesToZero a F xHat S b k` holds if and only if no `x` with `x_s ∈ [0, 1]` on `S` and
`x k = 1` satisfies the row inequality. -/
theorem rowFixesToZero_iff_not_exists_unitInterval_eq_one {a : n → ℝ} {F : Finset n}
    {xHat : n → ℝ} {S : Finset n} {b : ℝ} {k : n} (hk : k ∈ posRowSupport a S) :
    RowFixesToZero a F xHat S b k ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) ∧ x k = 1 ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b :=
  ⟨not_exists_unitInterval_eq_one_of_rowFixesToZero, fun hNo ↦
    (rowFixesToZero_iff_not_exists_isBinary_eq_one hk).mpr fun ⟨x, hx, hxk, hLe⟩ ↦
      hNo ⟨x, fun s hs ↦ (hx s hs).mem_Icc, hxk, hLe⟩⟩

/-- Soundness of `RowFixesToZero`: any `x` that is binary on `S` and satisfies the row inequality
must satisfy `x k = 0`. -/
theorem eq_zero_of_rowFixesToZero {a x : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n}
    {b : ℝ} {k : n} (hFix : RowFixesToZero a F xHat S b k) (hx : ∀ s ∈ S, IsBinary (x s))
    (hRow : fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b) :
    x k = 0 := by
  have hk : k ∈ posRowSupport a S := hFix.1
  have hkS : k ∈ S := posRowSupport_subset a S hk
  rcases hx k hkS with h0 | h1
  · exact h0
  · exact False.elim <|
      (rowFixesToZero_iff_not_exists_isBinary_eq_one hk).mp hFix ⟨x, hx, h1, hRow⟩

private lemma not_exists_unitInterval_eq_zero_of_rowFixesToOne {a : n → ℝ} {F : Finset n}
    {xHat : n → ℝ} {S : Finset n} {b : ℝ} {k : n} (hFix : RowFixesToOne a F xHat S b k) :
    ¬ ∃ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) ∧ x k = 0 ∧
      fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  classical
  rcases rowFixesToOne_iff_erase.mp hFix with ⟨hk, hLt⟩
  have hkS : k ∈ S := negRowSupport_subset a S hk
  rintro ⟨x, hx, hxk, hLe⟩
  have hSplit : ∑ s ∈ S, a s * x s = ∑ s ∈ S.erase k, a s * x s := by
    rw [← Finset.add_sum_erase S (fun s ↦ a s * x s) hkS, hxk, mul_zero, zero_add]
  have hMinErase : ∑ s ∈ (negRowSupport a S).erase k, a s ≤ ∑ s ∈ S.erase k, a s * x s := by
    rw [← negRowSupport_erase_eq_erase, ← minUnfixedActivity_eq_sum_negRowSupport]
    exact minUnfixedActivity_le_sum fun s hs ↦ hx s (Finset.mem_of_mem_erase hs)
  linarith

/-- Exact binary characterization of `RowFixesToOne` for `k ∈ negRowSupport a S`:
`RowFixesToOne a F xHat S b k` holds if and only if no `x` binary on `S` with `x k = 0` satisfies
the row inequality. -/
theorem rowFixesToOne_iff_not_exists_isBinary_eq_zero {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S : Finset n} {b : ℝ} {k : n} (hk : k ∈ negRowSupport a S) :
    RowFixesToOne a F xHat S b k ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, IsBinary (x s)) ∧ x k = 0 ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b := by
  classical
  have hkS : k ∈ S := negRowSupport_subset a S hk
  refine ⟨fun hFix ⟨x, hx, hxk, hLe⟩ ↦
    not_exists_unitInterval_eq_zero_of_rowFixesToOne hFix
      ⟨x, fun s hs ↦ (hx s hs).mem_Icc, hxk, hLe⟩, fun hNo ↦ ?_⟩
  rw [rowFixesToOne_iff_erase]
  refine ⟨hk, ?_⟩
  by_contra hNotLt
  let x : n → ℝ := fun i ↦ if i ≠ k ∧ a i < 0 then 1 else 0
  have hxBin : IsBinaryVec x := fun i ↦ isBinary_ite (i ≠ k ∧ a i < 0)
  have hxk : x k = 0 := by simp [x]
  have hSum : ∑ s ∈ S, a s * x s = ∑ s ∈ (negRowSupport a S).erase k, a s := by
    rw [← Finset.add_sum_erase S (fun s ↦ a s * x s) hkS, hxk, mul_zero, zero_add,
      ← negRowSupport_erase_eq_erase, negRowSupport_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hne : s ≠ k := (Finset.mem_erase.mp hs).1
    by_cases hneg : a s < 0 <;> simp [x, hne, hneg]
  exact hNo ⟨x, fun s _ ↦ hxBin s, hxk, by linarith⟩

/-- Exact unit-interval characterization of `RowFixesToOne` for `k ∈ negRowSupport a S`:
`RowFixesToOne a F xHat S b k` holds if and only if no `x` with `x_s ∈ [0, 1]` on `S` and `x k = 0`
satisfies the row inequality. -/
theorem rowFixesToOne_iff_not_exists_unitInterval_eq_zero {a : n → ℝ} {F : Finset n}
    {xHat : n → ℝ} {S : Finset n} {b : ℝ} {k : n} (hk : k ∈ negRowSupport a S) :
    RowFixesToOne a F xHat S b k ↔
      ¬ ∃ x : n → ℝ, (∀ s ∈ S, 0 ≤ x s ∧ x s ≤ 1) ∧ x k = 0 ∧
        fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b :=
  ⟨not_exists_unitInterval_eq_zero_of_rowFixesToOne, fun hNo ↦
    (rowFixesToOne_iff_not_exists_isBinary_eq_zero hk).mpr fun ⟨x, hx, hxk, hLe⟩ ↦
      hNo ⟨x, fun s hs ↦ (hx s hs).mem_Icc, hxk, hLe⟩⟩

/-- Soundness of `RowFixesToOne`: any `x` that is binary on `S` and satisfies the row inequality
must satisfy `x k = 1`. -/
theorem eq_one_of_rowFixesToOne {a x : n → ℝ} {F : Finset n} {xHat : n → ℝ} {S : Finset n}
    {b : ℝ} {k : n} (hFix : RowFixesToOne a F xHat S b k) (hx : ∀ s ∈ S, IsBinary (x s))
    (hRow : fixedRowShift a F xHat + ∑ s ∈ S, a s * x s ≤ b) :
    x k = 1 := by
  have hk : k ∈ negRowSupport a S := hFix.1
  have hkS : k ∈ S := negRowSupport_subset a S hk
  rcases hx k hkS with h0 | h1
  · exact False.elim <|
      (rowFixesToOne_iff_not_exists_isBinary_eq_zero hk).mp hFix ⟨x, hx, h0, hRow⟩
  · exact h1

/-- Any superset `T ⊇ negRowSupport a S` consisting of strictly negative entries has sum at most
`∑ s ∈ negRowSupport a S, a s`. -/
theorem sum_le_sum_negRowSupport_of_superset_neg {a : n → ℝ} {S T : Finset n}
    (hSub : negRowSupport a S ⊆ T) (hNeg : ∀ t ∈ T, a t < 0) :
    ∑ t ∈ T, a t ≤ ∑ s ∈ negRowSupport a S, a s := by
  classical
  have hSplit := Finset.sum_sdiff hSub (f := a)
  have hNonpos : ∑ t ∈ T \ negRowSupport a S, a t ≤ 0 :=
    Finset.sum_nonpos fun t ht ↦ (hNeg t (Finset.sdiff_subset ht)).le
  linarith

/-- Monotone soundness of `RowFixesToZero`: summing over any superset `T ⊇ negRowSupport a S` of
strictly negative row entries yields a sound conservative sufficient condition for
`RowFixesToZero a F xHat S b k`. -/
theorem rowFixesToZero_of_superset_neg {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S T : Finset n} {b : ℝ} {k : n} (hk : k ∈ posRowSupport a S)
    (hSub : negRowSupport a S ⊆ T) (hNeg : ∀ t ∈ T, a t < 0)
    (hStrict : b < a k + (∑ t ∈ T, a t) + fixedRowShift a F xHat) :
    RowFixesToZero a F xHat S b k :=
  ⟨hk, by linarith [sum_le_sum_negRowSupport_of_superset_neg hSub hNeg]⟩

/-- Monotone soundness of `RowFixesToOne`: summing over any superset `T ⊇ negRowSupport a S` of
strictly negative row entries yields a sound conservative sufficient condition for
`RowFixesToOne a F xHat S b k`. -/
theorem rowFixesToOne_of_superset_neg {a : n → ℝ} {F : Finset n} {xHat : n → ℝ}
    {S T : Finset n} {b : ℝ} {k : n} (hk : k ∈ negRowSupport a S)
    (hSub : negRowSupport a S ⊆ T) (hNeg : ∀ t ∈ T, a t < 0)
    (hStrict : b < (∑ t ∈ T, a t) - a k + fixedRowShift a F xHat) :
    RowFixesToOne a F xHat S b k :=
  rowFixesToOne_iff_sub.mpr
    ⟨hk, by linarith [sum_le_sum_negRowSupport_of_superset_neg hSub hNeg]⟩

/-- Erase-form monotone soundness of `RowFixesToOne` over a superset `T ⊇ negRowSupport a S` of
strictly negative row entries. -/
theorem rowFixesToOne_of_superset_neg_erase [DecidableEq n] {a : n → ℝ} {F : Finset n}
    {xHat : n → ℝ} {S T : Finset n} {b : ℝ} {k : n} (hk : k ∈ negRowSupport a S)
    (hSub : negRowSupport a S ⊆ T) (hNeg : ∀ t ∈ T, a t < 0)
    (hStrict : b < (∑ t ∈ T.erase k, a t) + fixedRowShift a F xHat) :
    RowFixesToOne a F xHat S b k := by
  have hkT : k ∈ T := hSub hk
  have hErase : (∑ t ∈ T.erase k, a t) + a k = ∑ t ∈ T, a t := Finset.sum_erase_add T a hkT
  exact rowFixesToOne_of_superset_neg hk hSub hNeg (by linarith)

/-! ### 3. Concrete `Fin 3` positive and negative benchmark witnesses -/

private def benchF : Finset (Fin 3) := {0}

private def benchS : Finset (Fin 3) := {1, 2}

private def benchXHat : Fin 3 → ℝ := ![1, 0, 0]

private lemma benchF_disjoint_benchS : Disjoint benchF benchS := by decide

private lemma benchF_nonempty : benchF.Nonempty := Finset.singleton_nonempty 0

private lemma benchS_nonempty : benchS.Nonempty := ⟨1, by simp [benchS]⟩

private lemma fixedRowShift_bench (a : Fin 3 → ℝ) :
    fixedRowShift a benchF benchXHat = a 0 := by
  simp [benchF, benchXHat]

private lemma maxUnfixedActivity_bench (a : Fin 3 → ℝ) :
    maxUnfixedActivity a benchS = max (a 1) 0 + max (a 2) 0 := by
  simp [benchS]

private lemma minUnfixedActivity_bench (a : Fin 3 → ℝ) :
    minUnfixedActivity a benchS = min (a 1) 0 + min (a 2) 0 := by
  simp [benchS]

/-- Positive benchmark witness on `Fin 3` for `IsRedundantRow`: a non-vacuous partially fixed row
(`F = {0}`, `S = {1, 2}`) that is redundant and feasible at `b = 5`. -/
theorem exists_isRedundantRow_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ),
      Disjoint F S ∧ F.Nonempty ∧ S.Nonempty ∧
      IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b := by
  refine ⟨![2, 3, -4], benchXHat, benchF, benchS, 5, benchF_disjoint_benchS, benchF_nonempty,
    benchS_nonempty, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num

/-- Negative benchmark witness on `Fin 3` for `IsRedundantRow`: a MIP-feasible partially fixed row
(`F = {0}`, `S = {1, 2}`) that is neither redundant nor infeasible at `b = 4`. -/
theorem exists_not_isRedundantRow_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ),
      Disjoint F S ∧ F.Nonempty ∧ S.Nonempty ∧
      ¬ IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b := by
  refine ⟨![2, 3, -4], benchXHat, benchF, benchS, 4, benchF_disjoint_benchS, benchF_nonempty,
    benchS_nonempty, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num

/-- Positive benchmark witness on `Fin 3` for `IsInfeasibleRow`: a partially fixed row (`F = {0}`,
`S = {1, 2}`) whose minimum achievable activity `-2` exceeds `b = -3`. -/
theorem exists_isInfeasibleRow_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ),
      Disjoint F S ∧ F.Nonempty ∧ S.Nonempty ∧ IsInfeasibleRow a F xHat S b := by
  refine ⟨![2, 3, -4], benchXHat, benchF, benchS, -3, benchF_disjoint_benchS, benchF_nonempty,
    benchS_nonempty, ?_⟩
  rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num

/-- Positive benchmark witness on `Fin 3` for `RowFixesToZero`: on a MIP-feasible, non-redundant
row (`F = {0}`, `S = {1, 2}`, `b = 3`), variable `k = 1` has `a 1 = 5 > 0` and is uniquely forced
to `0`. -/
theorem exists_rowFixesToZero_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ) (k : Fin 3),
      Disjoint F S ∧ ¬ IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b ∧
      RowFixesToZero a F xHat S b k := by
  refine ⟨![2, 5, -3], benchXHat, benchF, benchS, 3, 1, benchF_disjoint_benchS, ?_, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num
  · rw [rowFixesToZero_def, ← minUnfixedActivity_eq_sum_negRowSupport, minUnfixedActivity_bench,
      fixedRowShift_bench, mem_posRowSupport_iff]
    refine ⟨⟨by simp [benchS], by norm_num⟩, by norm_num⟩

/-- Negative benchmark witness on `Fin 3` for `RowFixesToZero`: on a MIP-feasible, non-redundant
row (`F = {0}`, `S = {1, 2}`, `b = 4`), `1 ∈ posRowSupport a S` yet `RowFixesToZero` fails because
setting `x 1 = 1` and `x 2 = 1` achieves row activity `4 ≤ 4`. -/
theorem exists_not_rowFixesToZero_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ) (k : Fin 3),
      Disjoint F S ∧ k ∈ posRowSupport a S ∧
      ¬ IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b ∧
      ¬ RowFixesToZero a F xHat S b k := by
  have hk : (1 : Fin 3) ∈ posRowSupport (![2, 5, -3] : Fin 3 → ℝ) benchS :=
    mem_posRowSupport_iff.mpr ⟨by simp [benchS], by norm_num⟩
  refine ⟨![2, 5, -3], benchXHat, benchF, benchS, 4, 1, benchF_disjoint_benchS, hk, ?_, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num
  · rw [rowFixesToZero_def, ← minUnfixedActivity_eq_sum_negRowSupport, minUnfixedActivity_bench,
      fixedRowShift_bench]
    rintro ⟨_, hLt⟩
    norm_num at hLt

/-- Positive benchmark witness on `Fin 3` for `RowFixesToOne`: on a MIP-feasible, non-redundant
row (`F = {0}`, `S = {1, 2}`, `b = 1`), variable `k = 1` has `a 1 = -4 < 0` and is uniquely forced
to `1`. -/
theorem exists_rowFixesToOne_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ) (k : Fin 3),
      Disjoint F S ∧ ¬ IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b ∧
      RowFixesToOne a F xHat S b k := by
  refine ⟨![3, -4, -1], benchXHat, benchF, benchS, 1, 1, benchF_disjoint_benchS, ?_, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num
  · rw [rowFixesToOne_iff_sub, ← minUnfixedActivity_eq_sum_negRowSupport, minUnfixedActivity_bench,
      fixedRowShift_bench, mem_negRowSupport_iff]
    refine ⟨⟨by simp [benchS], by norm_num⟩, by norm_num⟩

/-- Negative benchmark witness on `Fin 3` for `RowFixesToOne`: on the same MIP-feasible,
non-redundant row (`F = {0}`, `S = {1, 2}`, `b = 1`), variable `k = 2` lies in `negRowSupport a S`
(`a 2 = -1 < 0`) yet `RowFixesToOne` fails because setting `x 2 = 0` and `x 1 = 1` achieves row
activity `-1 ≤ 1`. -/
theorem exists_not_rowFixesToOne_fin_three :
    ∃ (a xHat : Fin 3 → ℝ) (F S : Finset (Fin 3)) (b : ℝ) (k : Fin 3),
      Disjoint F S ∧ k ∈ negRowSupport a S ∧
      ¬ IsRedundantRow a F xHat S b ∧ ¬ IsInfeasibleRow a F xHat S b ∧
      ¬ RowFixesToOne a F xHat S b k := by
  have hk : (2 : Fin 3) ∈ negRowSupport (![3, -4, -1] : Fin 3 → ℝ) benchS :=
    mem_negRowSupport_iff.mpr ⟨by simp [benchS], by norm_num⟩
  refine ⟨![3, -4, -1], benchXHat, benchF, benchS, 1, 2, benchF_disjoint_benchS, hk, ?_, ?_, ?_⟩
  · rw [isRedundantRow_def, fixedRowShift_bench, maxUnfixedActivity_bench]; norm_num
  · rw [isInfeasibleRow_def, fixedRowShift_bench, minUnfixedActivity_bench]; norm_num
  · rw [rowFixesToOne_iff_sub, ← minUnfixedActivity_eq_sum_negRowSupport, minUnfixedActivity_bench,
      fixedRowShift_bench]
    rintro ⟨_, hLt⟩
    norm_num at hLt

end RowActivitiesAndPropagation

end PaperLib.Optimization
