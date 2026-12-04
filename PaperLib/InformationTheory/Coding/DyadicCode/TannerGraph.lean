module

public import PaperLib.InformationTheory.Coding.TannerGraph
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Bipartite Tanner Graphs over $\mathbb{F}_2$ and Block Adjacency Powers

This module develops `ZMod 2`-specialized Tanner-graph helpers and block adjacency matrix powers on
top of `InformationTheory.tannerGraph` (`PaperLib.InformationTheory.Coding.TannerGraph`):

1. **Zero-one integer lift and `ZMod 2` Tanner-graph symmetries**: defines `Matrix.toZeroOneInt`,
   `ZMod 2` edge characterizations (`InformationTheory.tannerGraph_adj_inl_inr_zmod2`,
   `InformationTheory.tannerGraph_adj_inr_inl_zmod2`, `InformationTheory.tannerGraph_adj_iff`),
   transposition symmetry `InformationTheory.tannerGraphTransposeIso`, and two-sided row/column
   reindexing invariance `InformationTheory.tannerGraphSubmatrixIso₂`.
2. **Block adjacency powers, walk counting, and traces**: defines
   `InformationTheory.tannerAdjMatrix`, identifies it with `(tannerGraph H).adjMatrix ℤ`
   (`InformationTheory.tannerAdjMatrix_eq_adjMatrix`), derives explicit block formulas for even and
   odd powers (`InformationTheory.tannerAdjMatrix_pow_two_mul`,
   `InformationTheory.tannerAdjMatrix_pow_two_mul_add_one`), connects entries to walk counts
   (`InformationTheory.tannerAdjMatrix_pow_apply_eq_card_walk`), and computes traces
   (`InformationTheory.trace_tannerAdjMatrix_pow_two_mul_add_one`,
   `InformationTheory.trace_tannerAdjMatrix_pow_two_mul`).
3. **Bipartite parity and girth lower bound**: proves that every closed walk and simple cycle in
   `tannerGraph H` has even length (`InformationTheory.even_length_of_closed_walk_tannerGraph`,
   `InformationTheory.even_length_of_isCycle_tannerGraph`), so
   `4 ≤ (tannerGraph H).egirth` (`InformationTheory.four_le_egirth_tannerGraph`).

## Main declarations

* `Matrix.toZeroOneInt`, `Matrix.toZeroOneInt_def`, `Matrix.toZeroOneInt_apply`.
* `InformationTheory.tannerGraph_adj_inl_inr_zmod2`,
  `InformationTheory.tannerGraph_adj_inr_inl_zmod2`, `InformationTheory.tannerGraph_adj_iff`,
  `InformationTheory.tannerGraphTransposeIso`, `InformationTheory.tannerGraphSubmatrixIso₂`.
* `InformationTheory.tannerAdjMatrix`, `InformationTheory.tannerAdjMatrix_def`,
  `InformationTheory.isSymm_tannerAdjMatrix`, `InformationTheory.tannerAdjMatrix_eq_adjMatrix`,
  `InformationTheory.tannerAdjMatrix_pow_two_mul`,
  `InformationTheory.tannerAdjMatrix_pow_two_mul_add_one`,
  `InformationTheory.tannerAdjMatrix_pow_apply_eq_card_walk`,
  `InformationTheory.trace_tannerAdjMatrix_pow_two_mul_add_one`,
  `InformationTheory.trace_tannerAdjMatrix_pow_two_mul_eq_add`,
  `InformationTheory.trace_tannerAdjMatrix_pow_two_mul`.
* `InformationTheory.even_length_of_closed_walk_tannerGraph`,
  `InformationTheory.even_length_of_isCycle_tannerGraph`,
  `InformationTheory.four_le_egirth_tannerGraph`, `InformationTheory.four_le_girth_tannerGraph`.

## Formalization notes

None.
-/

@[expose] public section

namespace Matrix

/-- Lift a binary matrix `H` over `ZMod 2` entrywise to a `{0, 1}`-valued integer matrix. -/
def toZeroOneInt {C V : Type*} (H : Matrix C V (ZMod 2)) : Matrix C V ℤ :=
  Matrix.of fun c v ↦ if H c v = 1 then 1 else 0

/-- Definitional expansion of `Matrix.toZeroOneInt`. -/
lemma toZeroOneInt_def {C V : Type*} (H : Matrix C V (ZMod 2)) :
    H.toZeroOneInt = Matrix.of fun c v ↦ if H c v = 1 then 1 else 0 := rfl

/-- Entry evaluation of `Matrix.toZeroOneInt`. -/
@[simp, grind =]
lemma toZeroOneInt_apply {C V : Type*} (H : Matrix C V (ZMod 2)) (c : C) (v : V) :
    H.toZeroOneInt c v = if H c v = 1 then 1 else 0 := rfl

end Matrix

namespace InformationTheory

open Matrix

section TannerGraph

variable {C V : Type*}

private lemma zmod2_eq_one_iff_ne_zero (a : ZMod 2) : a = 1 ↔ a ≠ 0 := by
  revert a
  decide

/-- Over `ZMod 2`, a variable node `Sum.inl v` and check node `Sum.inr c` are adjacent in
`tannerGraph H` if and only if `H c v = 1`. -/
lemma tannerGraph_adj_inl_inr_zmod2 (H : Matrix C V (ZMod 2)) (v : V) (c : C) :
    (tannerGraph H).Adj (Sum.inl v) (Sum.inr c) ↔ H c v = 1 :=
  (tannerGraph_adj_inl_inr H v c).trans (zmod2_eq_one_iff_ne_zero (H c v)).symm

/-- Over `ZMod 2`, a check node `Sum.inr c` and variable node `Sum.inl v` are adjacent in
`tannerGraph H` if and only if `H c v = 1`. -/
lemma tannerGraph_adj_inr_inl_zmod2 (H : Matrix C V (ZMod 2)) (c : C) (v : V) :
    (tannerGraph H).Adj (Sum.inr c) (Sum.inl v) ↔ H c v = 1 :=
  (tannerGraph_adj_inr_inl H c v).trans (zmod2_eq_one_iff_ne_zero (H c v)).symm

/-- Complete adjacency characterization in `tannerGraph H` over `ZMod 2`. -/
lemma tannerGraph_adj_iff (H : Matrix C V (ZMod 2)) (x y : V ⊕ C) :
    (tannerGraph H).Adj x y ↔
      (∃ v c, x = Sum.inl v ∧ y = Sum.inr c ∧ H c v = 1) ∨
      (∃ c v, x = Sum.inr c ∧ y = Sum.inl v ∧ H c v = 1) := by
  rcases x with v | c <;> rcases y with v' | c' <;> simp [zmod2_eq_one_iff_ne_zero]

/-- Transposing `H` swaps variable and check nodes in `tannerGraph`. -/
def tannerGraphTransposeIso (H : Matrix C V (ZMod 2)) :
    tannerGraph Hᵀ ≃g tannerGraph H where
  toEquiv := Equiv.sumComm C V
  map_rel_iff' := by
    rintro (c₁ | v₁) (c₂ | v₂) <;> simp

/-- Reindexing rows and columns by equivalences induces a Tanner graph isomorphism. -/
def tannerGraphSubmatrixIso₂ {C₁ V₁ C₂ V₂ : Type*} (eC : C₁ ≃ C₂) (eV : V₁ ≃ V₂)
    (H : Matrix C₂ V₂ (ZMod 2)) :
    tannerGraph (H.submatrix eC eV) ≃g tannerGraph H where
  toEquiv := Equiv.sumCongr eV eC
  map_rel_iff' := by
    rintro (v₁ | c₁) (v₂ | c₂) <;> simp

/-- Block adjacency matrix of `tannerGraph H` over `ℤ` with respect to the partition `V ⊕ C`. -/
def tannerAdjMatrix (H : Matrix C V (ZMod 2)) : Matrix (V ⊕ C) (V ⊕ C) ℤ :=
  Matrix.fromBlocks 0 H.toZeroOneIntᵀ H.toZeroOneInt 0

/-- Definitional expansion of `InformationTheory.tannerAdjMatrix`. -/
lemma tannerAdjMatrix_def (H : Matrix C V (ZMod 2)) :
    tannerAdjMatrix H = Matrix.fromBlocks 0 H.toZeroOneIntᵀ H.toZeroOneInt 0 := rfl

/-- `tannerAdjMatrix H` is symmetric. -/
@[simp]
lemma isSymm_tannerAdjMatrix (H : Matrix C V (ZMod 2)) : (tannerAdjMatrix H).IsSymm := by
  rw [Matrix.IsSymm, tannerAdjMatrix_def, Matrix.fromBlocks_transpose,
    Matrix.transpose_zero, Matrix.transpose_transpose]
  rfl

/-- The block matrix `tannerAdjMatrix H` coincides with `(tannerGraph H).adjMatrix ℤ`. -/
theorem tannerAdjMatrix_eq_adjMatrix (H : Matrix C V (ZMod 2)) :
    tannerAdjMatrix H = (tannerGraph H).adjMatrix ℤ := by
  classical
  ext (v | c) (v' | c') <;> simp [tannerAdjMatrix_def, zmod2_eq_one_iff_ne_zero]

private lemma tannerAdjMatrix_sq [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) :
    tannerAdjMatrix H ^ 2 =
      Matrix.fromBlocks (H.toZeroOneIntᵀ * H.toZeroOneInt) 0 0
        (H.toZeroOneInt * H.toZeroOneIntᵀ) := by
  rw [sq, tannerAdjMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Even powers of the Tanner adjacency matrix `tannerAdjMatrix H`. -/
theorem tannerAdjMatrix_pow_two_mul [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (H : Matrix C V (ZMod 2)) (k : ℕ) :
    tannerAdjMatrix H ^ (2 * k) =
      Matrix.fromBlocks ((H.toZeroOneIntᵀ * H.toZeroOneInt) ^ k) 0 0
        ((H.toZeroOneInt * H.toZeroOneIntᵀ) ^ k) := by
  rw [pow_mul, tannerAdjMatrix_sq, Matrix.fromBlocks_diagonal_pow]

/-- Odd powers of the Tanner adjacency matrix `tannerAdjMatrix H`. -/
theorem tannerAdjMatrix_pow_two_mul_add_one [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) (k : ℕ) :
    tannerAdjMatrix H ^ (2 * k + 1) =
      Matrix.fromBlocks 0 ((H.toZeroOneIntᵀ * H.toZeroOneInt) ^ k * H.toZeroOneIntᵀ)
        ((H.toZeroOneInt * H.toZeroOneIntᵀ) ^ k * H.toZeroOneInt) 0 := by
  rw [pow_succ, tannerAdjMatrix_pow_two_mul, tannerAdjMatrix_def, Matrix.fromBlocks_multiply]
  simp

/-- Entry `(x, y)` of `tannerAdjMatrix H ^ t` counts walks of length `t` from `x` to `y` in
`tannerGraph H`. -/
theorem tannerAdjMatrix_pow_apply_eq_card_walk [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) (t : ℕ) (x y : V ⊕ C) :
    (tannerAdjMatrix H ^ t) x y =
      Fintype.card { p : (tannerGraph H).Walk x y | p.length = t } := by
  rw [tannerAdjMatrix_eq_adjMatrix, SimpleGraph.adjMatrix_pow_apply_eq_card_walk]

private lemma trace_fromBlocks {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]
    (A : Matrix m m R) (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    Matrix.trace (Matrix.fromBlocks A B C D) = Matrix.trace A + Matrix.trace D := by
  simp [Matrix.trace, Fintype.sum_sum_type]

/-- Every odd power of `tannerAdjMatrix H` has trace zero, reflecting the absence of odd closed
walks in `tannerGraph H`. -/
@[simp]
theorem trace_tannerAdjMatrix_pow_two_mul_add_one [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) (k : ℕ) :
    Matrix.trace (tannerAdjMatrix H ^ (2 * k + 1)) = 0 := by
  rw [tannerAdjMatrix_pow_two_mul_add_one, trace_fromBlocks, Matrix.trace_zero, Matrix.trace_zero,
    add_zero]

/-- Trace of an even power `tannerAdjMatrix H ^ (2 * k)` expressed as the sum of the diagonal block
traces for any `k : ℕ`. -/
theorem trace_tannerAdjMatrix_pow_two_mul_eq_add [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) (k : ℕ) :
    Matrix.trace (tannerAdjMatrix H ^ (2 * k)) =
      Matrix.trace ((H.toZeroOneIntᵀ * H.toZeroOneInt) ^ k) +
        Matrix.trace ((H.toZeroOneInt * H.toZeroOneIntᵀ) ^ k) := by
  rw [tannerAdjMatrix_pow_two_mul, trace_fromBlocks]

private lemma mul_transpose_pow_succ {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommRing R] (B : Matrix m n R) (k : ℕ) :
    (B * Bᵀ) ^ (k + 1) = B * ((Bᵀ * B) ^ k * Bᵀ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (B * Bᵀ) ^ (k + 2)
        = (B * Bᵀ) ^ (k + 1) * (B * Bᵀ) := pow_succ _ _
      _ = (B * ((Bᵀ * B) ^ k * Bᵀ)) * (B * Bᵀ) := by rw [ih]
      _ = B * (((Bᵀ * B) ^ k * (Bᵀ * B)) * Bᵀ) := by simp only [Matrix.mul_assoc]
      _ = B * ((Bᵀ * B) ^ (k + 1) * Bᵀ) := by rw [← pow_succ]

/-- For every positive `k`, the trace of `tannerAdjMatrix H ^ (2 * k)` equals
`2 * Matrix.trace ((H.toZeroOneIntᵀ * H.toZeroOneInt) ^ k)`. -/
theorem trace_tannerAdjMatrix_pow_two_mul [Fintype V] [Fintype C]
    [DecidableEq V] [DecidableEq C] (H : Matrix C V (ZMod 2)) {k : ℕ} (hk : 0 < k) :
    Matrix.trace (tannerAdjMatrix H ^ (2 * k)) =
      2 * Matrix.trace ((H.toZeroOneIntᵀ * H.toZeroOneInt) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [trace_tannerAdjMatrix_pow_two_mul_eq_add, mul_transpose_pow_succ,
    Matrix.trace_mul_comm H.toZeroOneInt, Matrix.mul_assoc, ← pow_succ, two_mul]

/-- Every closed walk in `tannerGraph H` has even length. -/
theorem even_length_of_closed_walk_tannerGraph (H : Matrix C V (ZMod 2))
    {x : V ⊕ C} (w : (tannerGraph H).Walk x x) : Even w.length :=
  tannerGraph_closedWalk_even_length H w

/-- Every simple cycle in `tannerGraph H` has even length. -/
theorem even_length_of_isCycle_tannerGraph (H : Matrix C V (ZMod 2))
    {x : V ⊕ C} {w : (tannerGraph H).Walk x x} (hw : w.IsCycle) : Even w.length := by
  classical
  exact ⟨_, by rw [tannerGraph_isCycle_length_eq_two_mul_card_toLeft H hw, two_mul]⟩

/-- The extended girth of `tannerGraph H` is at least `4` (and `⊤` when acyclic). -/
theorem four_le_egirth_tannerGraph (H : Matrix C V (ZMod 2)) :
    4 ≤ (tannerGraph H).egirth := by
  rw [SimpleGraph.le_egirth]
  intro x w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  obtain ⟨k, hk⟩ := even_length_of_isCycle_tannerGraph H hw
  exact_mod_cast (by omega : 4 ≤ w.length)

/-- When `tannerGraph H` is not acyclic, its girth is at least `4`. -/
theorem four_le_girth_tannerGraph (H : Matrix C V (ZMod 2))
    (h : ¬ (tannerGraph H).IsAcyclic) : 4 ≤ (tannerGraph H).girth := by
  have hlt : (tannerGraph H).egirth < ⊤ :=
    lt_top_iff_ne_top.mpr (SimpleGraph.egirth_eq_top.not.mpr h)
  exact ENat.toNat_le_toNat (four_le_egirth_tannerGraph H) hlt.ne

end TannerGraph

end InformationTheory
