module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.PosDef

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Graph Sparsity, Clique Projections, and Zero-Padded Congruence

This module develops graph-sparse and edge-sparse symmetric real matrices, canonical and
order-indexed clique projection matrices, and zero-padded matrix extensions on canonical
`SimpleGraph` and `Matrix` carriers:

1. **Graph-sparse and edge-sparse symmetric matrices (`def:opt-gs-sparsity`)**:
   - `Optimization.IsGraphSparse`: symmetric real matrices `X : Matrix V V ℝ` whose off-diagonal
     entries vanish on non-edges of a simple graph `G : SimpleGraph V`, together with subspace
     closure, monotonicity under graph inclusion, and induced-subgraph restriction.
   - `Optimization.IsEdgeSparse` and `Optimization.edgeSimpleGraph`: symmetric matrices supported
     on a binary relation `E : Set (V × V)`, the induced loopless support graph
     `edgeSimpleGraph E hE`, and the equivalence `Optimization.isEdgeSparse_iff_isGraphSparse`
     for reflexive symmetric patterns.
2. **Clique projection matrices and zero-padding (`def:opt-gs-clique-proj`)**:
   - `Optimization.cliqueProj`: canonical `{0, 1}` coordinate projection matrix `Matrix S V ℝ`
     for `S : Set V`.
   - `Optimization.orderedCliqueProj`: order-indexed `{0, 1}` projection matrix
     `Matrix (Fin C.card) V ℝ` for `C : Finset V` on a linearly ordered vertex type.
   - `Optimization.padClique`: zero-padded extension of `Matrix S S ℝ` to `Matrix T T ℝ` along
     `S ⊆ T`.
3. **Congruence, sparsity, and positive-semidefiniteness preservation
   (`prop:opt-gs-clique-congruence`)**:
   - Entrywise evaluation `Optimization.cliqueProj_transpose_mul_mul_apply`, preservation of
     symmetry, positive semidefiniteness, `G`-sparsity on cliques, and `E`-sparsity on
     `E`-complete sets.
   - Order-isomorphism reindexing identities
     `Optimization.orderedCliqueProj_transpose_mul_mul_eq_cliqueProj` and
     `Optimization.cliqueProj_transpose_mul_mul_eq_orderedCliqueProj`, positive-semidefiniteness
     preservation `Optimization.PosSemidef.padClique`, and compatibility
     `Optimization.cliqueProj_padClique`.

All results are proved under standard Lean axioms.

## Main declarations

- `Optimization.IsGraphSparse`, `Optimization.IsEdgeSparse`, `Optimization.edgeSimpleGraph`,
  `Optimization.isEdgeSparse_iff_isGraphSparse`
- `Optimization.cliqueProj`, `Optimization.orderedCliqueProj`, `Optimization.padClique`
- `Optimization.cliqueProj_transpose_mul_mul_apply`,
  `Optimization.posSemidef_cliqueProj_transpose_mul_mul`,
  `Optimization.isGraphSparse_cliqueProj_transpose_mul_mul`,
  `Optimization.orderedCliqueProj_transpose_mul_mul_eq_cliqueProj`,
  `Optimization.cliqueProj_transpose_mul_mul_eq_orderedCliqueProj`,
  `Optimization.PosSemidef.padClique`, `Optimization.cliqueProj_padClique`
-/

public section

open Matrix SimpleGraph
open scoped BigOperators

namespace Optimization

section SparsityPatterns

variable {V : Type*}

/-! ### 1. Graph-Sparse and Edge-Sparse Symmetric Matrices -/

/-- A real matrix `X` is `G`-sparse for a simple graph `G` if `X` is symmetric and `X i j = 0`
whenever `i ≠ j` and `¬ G.Adj i j`. -/
def IsGraphSparse (G : SimpleGraph V) (X : Matrix V V ℝ) : Prop :=
  X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0

/-- Definitional expansion of `Optimization.IsGraphSparse`. -/
lemma isGraphSparse_def (G : SimpleGraph V) (X : Matrix V V ℝ) :
    IsGraphSparse G X = (X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0) := by
  rfl

-- `@[simp]` omitted on `isGraphSparse_iff` so `isGraphSparse_zero` and `isGraphSparse_neg_iff`
-- stay in `simpNF`.
/-- Logical characterization of `Optimization.IsGraphSparse`. -/
@[grind =]
theorem isGraphSparse_iff (G : SimpleGraph V) (X : Matrix V V ℝ) :
    IsGraphSparse G X ↔ X.IsSymm ∧ ∀ i j : V, i ≠ j → ¬ G.Adj i j → X i j = 0 :=
  Iff.rfl

/-- Symmetry extracted from `Optimization.IsGraphSparse`. -/
theorem IsGraphSparse.isSymm {G : SimpleGraph V} {X : Matrix V V ℝ} (h : IsGraphSparse G X) :
    X.IsSymm :=
  h.1

/-- Zero-entry property extracted from `Optimization.IsGraphSparse`. -/
theorem IsGraphSparse.apply_eq_zero {G : SimpleGraph V} {X : Matrix V V ℝ} (h : IsGraphSparse G X)
    {i j : V} (hij : i ≠ j) (hnadj : ¬ G.Adj i j) : X i j = 0 :=
  h.2 i j hij hnadj

/-- The zero matrix is `G`-sparse for every simple graph `G`. -/
@[simp]
theorem isGraphSparse_zero (G : SimpleGraph V) : IsGraphSparse G 0 :=
  ⟨Matrix.isSymm_zero, fun _ _ _ _ ↦ rfl⟩

/-- The sum of two `G`-sparse matrices is `G`-sparse. -/
theorem IsGraphSparse.add {G : SimpleGraph V} {X Y : Matrix V V ℝ}
    (hX : IsGraphSparse G X) (hY : IsGraphSparse G Y) : IsGraphSparse G (X + Y) :=
  ⟨hX.1.add hY.1, fun i j hij hnadj ↦ by simp [hX.2 i j hij hnadj, hY.2 i j hij hnadj]⟩

/-- The negation of a `G`-sparse matrix is `G`-sparse. -/
theorem IsGraphSparse.neg {G : SimpleGraph V} {X : Matrix V V ℝ} (hX : IsGraphSparse G X) :
    IsGraphSparse G (-X) :=
  ⟨hX.1.neg, fun i j hij hnadj ↦ by simp [hX.2 i j hij hnadj]⟩

/-- Negating preserves and reflects `G`-sparsity. -/
@[simp]
theorem isGraphSparse_neg_iff (G : SimpleGraph V) (X : Matrix V V ℝ) :
    IsGraphSparse G (-X) ↔ IsGraphSparse G X :=
  ⟨fun h ↦ neg_neg X ▸ h.neg, IsGraphSparse.neg⟩

/-- The difference of two `G`-sparse matrices is `G`-sparse. -/
theorem IsGraphSparse.sub {G : SimpleGraph V} {X Y : Matrix V V ℝ}
    (hX : IsGraphSparse G X) (hY : IsGraphSparse G Y) : IsGraphSparse G (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-- Scalar multiples of a `G`-sparse matrix are `G`-sparse. -/
theorem IsGraphSparse.smul {G : SimpleGraph V} (c : ℝ) {X : Matrix V V ℝ}
    (hX : IsGraphSparse G X) : IsGraphSparse G (c • X) :=
  ⟨hX.1.smul c, fun i j hij hnadj ↦ by simp [hX.2 i j hij hnadj]⟩

/-- Finite sums of `G`-sparse matrices are `G`-sparse. -/
theorem isGraphSparse_sum {ι : Type*} (G : SimpleGraph V) (s : Finset ι)
    {f : ι → Matrix V V ℝ} (hf : ∀ i ∈ s, IsGraphSparse G (f i)) :
    IsGraphSparse G (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `G`-sparsity is monotone with respect to graph inclusion `G ≤ H`. -/
theorem IsGraphSparse.mono {G H : SimpleGraph V} (hGH : G ≤ H) {X : Matrix V V ℝ}
    (hX : IsGraphSparse G X) : IsGraphSparse H X :=
  ⟨hX.1, fun i j hij hnadj ↦ hX.2 i j hij fun hadj ↦ hnadj (hGH hadj)⟩

/-- Principal submatrices of `G`-sparse matrices are sparse on the induced subgraph `G.induce S`. -/
theorem IsGraphSparse.induce {G : SimpleGraph V} {X : Matrix V V ℝ}
    (hX : IsGraphSparse G X) (S : Set V) :
    IsGraphSparse (G.induce S) (X.submatrix Subtype.val Subtype.val) :=
  ⟨hX.1.submatrix Subtype.val, fun i j hij hnadj ↦
    hX.2 i.1 j.1 (Subtype.coe_ne_coe.mpr hij) hnadj⟩

/-- A real matrix `X` is `E`-sparse for an edge relation `E : Set (V × V)` if `X` is symmetric
and `X i j = 0` whenever `(i, j) ∉ E`. -/
def IsEdgeSparse (E : Set (V × V)) (X : Matrix V V ℝ) : Prop :=
  X.IsSymm ∧ ∀ i j : V, (i, j) ∉ E → X i j = 0

/-- Definitional expansion of `Optimization.IsEdgeSparse`. -/
lemma isEdgeSparse_def (E : Set (V × V)) (X : Matrix V V ℝ) :
    IsEdgeSparse E X = (X.IsSymm ∧ ∀ i j : V, (i, j) ∉ E → X i j = 0) := by
  rfl

-- `@[simp]` omitted on `isEdgeSparse_iff` so `isEdgeSparse_zero` and `isEdgeSparse_neg_iff`
-- stay in `simpNF`.
/-- Logical characterization of `Optimization.IsEdgeSparse`. -/
@[grind =]
theorem isEdgeSparse_iff (E : Set (V × V)) (X : Matrix V V ℝ) :
    IsEdgeSparse E X ↔ X.IsSymm ∧ ∀ i j : V, (i, j) ∉ E → X i j = 0 :=
  Iff.rfl

/-- Symmetry extracted from `Optimization.IsEdgeSparse`. -/
theorem IsEdgeSparse.isSymm {E : Set (V × V)} {X : Matrix V V ℝ} (h : IsEdgeSparse E X) :
    X.IsSymm :=
  h.1

/-- Zero-entry property extracted from `Optimization.IsEdgeSparse`. -/
theorem IsEdgeSparse.apply_eq_zero {E : Set (V × V)} {X : Matrix V V ℝ} (h : IsEdgeSparse E X)
    {i j : V} (hnmem : (i, j) ∉ E) : X i j = 0 :=
  h.2 i j hnmem

/-- The zero matrix is `E`-sparse for every relation `E`. -/
@[simp]
theorem isEdgeSparse_zero (E : Set (V × V)) : IsEdgeSparse E 0 :=
  ⟨Matrix.isSymm_zero, fun _ _ _ ↦ rfl⟩

/-- The sum of two `E`-sparse matrices is `E`-sparse. -/
theorem IsEdgeSparse.add {E : Set (V × V)} {X Y : Matrix V V ℝ}
    (hX : IsEdgeSparse E X) (hY : IsEdgeSparse E Y) : IsEdgeSparse E (X + Y) :=
  ⟨hX.1.add hY.1, fun i j hnot ↦ by simp [hX.2 i j hnot, hY.2 i j hnot]⟩

/-- The negation of an `E`-sparse matrix is `E`-sparse. -/
theorem IsEdgeSparse.neg {E : Set (V × V)} {X : Matrix V V ℝ} (hX : IsEdgeSparse E X) :
    IsEdgeSparse E (-X) :=
  ⟨hX.1.neg, fun i j hnot ↦ by simp [hX.2 i j hnot]⟩

/-- Negating preserves and reflects `E`-sparsity. -/
@[simp]
theorem isEdgeSparse_neg_iff (E : Set (V × V)) (X : Matrix V V ℝ) :
    IsEdgeSparse E (-X) ↔ IsEdgeSparse E X :=
  ⟨fun h ↦ neg_neg X ▸ h.neg, IsEdgeSparse.neg⟩

/-- The difference of two `E`-sparse matrices is `E`-sparse. -/
theorem IsEdgeSparse.sub {E : Set (V × V)} {X Y : Matrix V V ℝ}
    (hX : IsEdgeSparse E X) (hY : IsEdgeSparse E Y) : IsEdgeSparse E (X - Y) := by
  rw [sub_eq_add_neg]
  exact hX.add hY.neg

/-- Scalar multiples of an `E`-sparse matrix are `E`-sparse. -/
theorem IsEdgeSparse.smul {E : Set (V × V)} (c : ℝ) {X : Matrix V V ℝ}
    (hX : IsEdgeSparse E X) : IsEdgeSparse E (c • X) :=
  ⟨hX.1.smul c, fun i j hnot ↦ by simp [hX.2 i j hnot]⟩

/-- Finite sums of `E`-sparse matrices are `E`-sparse. -/
theorem isEdgeSparse_sum {ι : Type*} (E : Set (V × V)) (s : Finset ι)
    {f : ι → Matrix V V ℝ} (hf : ∀ i ∈ s, IsEdgeSparse E (f i)) :
    IsEdgeSparse E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `E`-sparsity is monotone with respect to pattern inclusion `E ⊆ F`. -/
theorem IsEdgeSparse.mono {E F : Set (V × V)} (hEF : E ⊆ F) {X : Matrix V V ℝ}
    (hX : IsEdgeSparse E X) : IsEdgeSparse F X :=
  ⟨hX.1, fun i j hnot ↦ hX.2 i j fun hmem ↦ hnot (hEF hmem)⟩

/-- The loopless undirected simple graph induced by a symmetric relation `E : Set (V × V)`. -/
def edgeSimpleGraph (E : Set (V × V)) (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) :
    SimpleGraph V where
  Adj i j := i ≠ j ∧ (i, j) ∈ E
  symm := ⟨fun i j h ↦ ⟨h.1.symm, hE i j h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `Optimization.edgeSimpleGraph`. -/
lemma edgeSimpleGraph_def (E : Set (V × V)) (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) :
    edgeSimpleGraph E hE =
      { Adj := fun i j ↦ i ≠ j ∧ (i, j) ∈ E
        symm := ⟨fun i j h ↦ ⟨h.1.symm, hE i j h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by
  rfl

/-- Adjacency characterization of `Optimization.edgeSimpleGraph`. -/
@[simp, grind =]
theorem edgeSimpleGraph_adj (E : Set (V × V))
    (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) (i j : V) :
    (edgeSimpleGraph E hE).Adj i j ↔ i ≠ j ∧ (i, j) ∈ E :=
  Iff.rfl

/-- For a reflexive symmetric relation `E`, `E`-sparsity coincides with
`edgeSimpleGraph E hE`-sparsity. -/
theorem isEdgeSparse_iff_isGraphSparse {E : Set (V × V)}
    (hE : ∀ i j : V, (i, j) ∈ E → (j, i) ∈ E) (hRefl : ∀ i : V, (i, i) ∈ E)
    (X : Matrix V V ℝ) :
    IsEdgeSparse E X ↔ IsGraphSparse (edgeSimpleGraph E hE) X := by
  refine ⟨fun ⟨hsym, hsp⟩ ↦ ⟨hsym, fun i j hij hnadj ↦ hsp i j fun hmem ↦ hnadj ⟨hij, hmem⟩⟩,
    fun ⟨hsym, hsp⟩ ↦ ⟨hsym, fun i j hnot ↦ ?_⟩⟩
  rcases eq_or_ne i j with rfl | hij
  · exact (hnot (hRefl i)).elim
  · exact hsp i j hij fun hadj ↦ hnot hadj.2

end SparsityPatterns

section CliqueProjections

variable {V : Type*}

/-! ### 2. Clique Projection Matrices and Zero-Padding -/

/-- The canonical coordinate projection matrix `E_S ∈ ℝ^{S × V}` for a subset `S : Set V`,
with `(E_S)_{s, v} = 1` if `(s : V) = v` and `0` otherwise. -/
def cliqueProj (S : Set V) [DecidableEq V] : Matrix S V ℝ :=
  Matrix.of fun (i : S) (j : V) ↦ if i.1 = j then 1 else 0

/-- Definitional expansion of `Optimization.cliqueProj`. -/
lemma cliqueProj_def (S : Set V) [DecidableEq V] :
    cliqueProj S = Matrix.of fun (i : S) (j : V) ↦ if i.1 = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Optimization.cliqueProj`. -/
@[simp, grind =]
theorem cliqueProj_apply (S : Set V) [DecidableEq V] (i : S) (j : V) :
    cliqueProj S i j = if i.1 = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `(cliqueProj S)ᵀ * A * cliqueProj S`. -/
theorem cliqueProj_transpose_mul_mul_apply [DecidableEq V]
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (A : Matrix S S ℝ) (u v : V) :
    ((cliqueProj S)ᵀ * A * cliqueProj S) u v =
      if hu : u ∈ S then if hv : v ∈ S then A ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cliqueProj_apply]
  have hrow (b : S) :
      (∑ a : S, (if a.1 = u then (1 : ℝ) else 0) * A a b) =
        if hu : u ∈ S then A ⟨u, hu⟩ b else 0 := by
    split_ifs with hu
    · rw [Finset.sum_eq_single ⟨u, hu⟩]
      · simp
      · intro a _ hne
        have hne' : a.1 ≠ u := fun h ↦ hne (Subtype.ext h)
        simp [hne']
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne' : a.1 ≠ u := fun h ↦ hu (h ▸ a.2)
      simp [hne']
  simp_rw [hrow]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · simp only [hu, hv, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨v, hv⟩]
    · simp
    · intro b _ hne
      have hne' : b.1 ≠ v := fun h ↦ hne (Subtype.ext h)
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · simp only [hu, hv, ↓reduceDIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne' : b.1 ≠ v := fun h ↦ hv (h ▸ b.2)
    simp [hne']
  · simp only [hu, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
  · simp only [hu, ↓reduceDIte, zero_mul, Finset.sum_const_zero]

/-- Congruence by `cliqueProj S` preserves matrix symmetry. -/
theorem isSymm_cliqueProj_transpose_mul_mul [DecidableEq V]
    (S : Set V) [Fintype S] {A : Matrix S S ℝ} (hA : A.IsSymm) :
    ((cliqueProj S)ᵀ * A * cliqueProj S).IsSymm := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  ext u v
  simp only [Matrix.transpose_apply, cliqueProj_transpose_mul_mul_apply]
  split_ifs with hv hu hu'
  · exact hA.apply ⟨u, hu⟩ ⟨v, hv⟩
  · rfl
  · rfl
  · rfl

/-- Congruence by `cliqueProj S` preserves positive semidefiniteness. -/
theorem posSemidef_cliqueProj_transpose_mul_mul [DecidableEq V]
    (S : Set V) [Fintype S] {A : Matrix S S ℝ} (hA : A.PosSemidef) :
    ((cliqueProj S)ᵀ * A * cliqueProj S).PosSemidef := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  have hmat : (cliqueProj S)ᵀ * A * cliqueProj S =
      fun u v : V ↦ if hu : u ∈ S then if hv : v ∈ S then A ⟨u, hu⟩ ⟨v, hv⟩ else 0 else 0 := by
    ext u v
    exact cliqueProj_transpose_mul_mul_apply S A u v
  rw [hmat]
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v x ↦ ?_⟩
  · simp only [star_trivial]
    split_ifs <;> first | exact hA.isHermitian.apply _ _ | rfl
  · by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      let g : ι → S := fun i ↦ if hi : v i ∈ S then ⟨v i, hi⟩ else s₀
      let y : ι → ℝ := fun i ↦ if v i ∈ S then x i else 0
      have hnonneg := (TauCeti.posSemidef_iff_finite_sum.mp hA).2 g y
      refine hnonneg.trans_eq ?_
      simp only [star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g, y]
      split_ifs <;> ring
    · have hempty : ∀ u : V, u ∉ S := fun u hu ↦ hS ⟨⟨u, hu⟩⟩
      simp only [star_trivial]
      have hzero :
          (∑ i : ι, ∑ j : ι,
            x i * (if hu : v i ∈ S then
              if hv : v j ∈ S then A ⟨v i, hu⟩ ⟨v j, hv⟩ else 0 else 0) * x j) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [dite_eq_right_iff.mpr fun hu ↦ (hempty (v i) hu).elim]
        ring
      rw [hzero]

/-- Congruence by `cliqueProj S` of a symmetric matrix on a clique `S` of `G` is `G`-sparse. -/
theorem isGraphSparse_cliqueProj_transpose_mul_mul [DecidableEq V]
    {G : SimpleGraph V} {S : Set V} [Fintype S] (hS : G.IsClique S)
    {A : Matrix S S ℝ} (hA : A.IsSymm) :
    IsGraphSparse G ((cliqueProj S)ᵀ * A * cliqueProj S) := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  refine ⟨isSymm_cliqueProj_transpose_mul_mul S hA, fun u v huv hnadj ↦ ?_⟩
  rw [cliqueProj_transpose_mul_mul_apply]
  split_ifs with hu hv
  · exact (hnadj (hS hu hv huv)).elim
  · rfl
  · rfl

/-- Congruence by `cliqueProj S` of a symmetric matrix on an `E`-complete subset `S` is
`E`-sparse. -/
theorem isEdgeSparse_cliqueProj_transpose_mul_mul [DecidableEq V]
    {E : Set (V × V)} {S : Set V} [Fintype S] (hS : ∀ u ∈ S, ∀ v ∈ S, (u, v) ∈ E)
    {A : Matrix S S ℝ} (hA : A.IsSymm) :
    IsEdgeSparse E ((cliqueProj S)ᵀ * A * cliqueProj S) := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred _
  refine ⟨isSymm_cliqueProj_transpose_mul_mul S hA, fun u v hnot ↦ ?_⟩
  rw [cliqueProj_transpose_mul_mul_apply]
  split_ifs with hu hv
  · exact (hnot (hS u hu v hv)).elim
  · rfl
  · rfl

/-- For a linearly ordered vertex type `V` and finite subset `C : Finset V`, the ordered clique
projection matrix `E_C ∈ ℝ^{Fin C.card × V}` has `(E_C)_{i, v} = 1` iff `C(i) = v`. -/
def orderedCliqueProj [LinearOrder V] (C : Finset V) : Matrix (Fin C.card) V ℝ :=
  Matrix.of fun i j ↦ if (C.orderIsoOfFin rfl i : V) = j then 1 else 0

/-- Definitional expansion of `Optimization.orderedCliqueProj`. -/
lemma orderedCliqueProj_def [LinearOrder V] (C : Finset V) :
    orderedCliqueProj C =
      Matrix.of fun i j ↦ if (C.orderIsoOfFin rfl i : V) = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Optimization.orderedCliqueProj`. -/
@[simp, grind =]
theorem orderedCliqueProj_apply [LinearOrder V] (C : Finset V) (i : Fin C.card) (j : V) :
    orderedCliqueProj C i j = if (C.orderIsoOfFin rfl i : V) = j then 1 else 0 := by
  rfl

/-- Reindexing identity relating `orderedCliqueProj C` and `cliqueProj (C : Set V)`. -/
theorem orderedCliqueProj_transpose_mul_mul_eq_cliqueProj [LinearOrder V]
    (C : Finset V) (Z : Matrix (Fin C.card) (Fin C.card) ℝ) :
    (orderedCliqueProj C)ᵀ * Z * orderedCliqueProj C =
      (cliqueProj (C : Set V))ᵀ *
        (Z.submatrix (C.orderIsoOfFin rfl).symm (C.orderIsoOfFin rfl).symm) *
        cliqueProj (C : Set V) := by
  let e : Fin C.card ≃o (C : Set V) := C.orderIsoOfFin rfl
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, orderedCliqueProj_apply,
    cliqueProj_apply, Matrix.submatrix_apply]
  refine Fintype.sum_equiv e.toEquiv _ _ fun j ↦ ?_
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun i ↦ ?_
  dsimp only [e]
  simp

/-- Converse reindexing identity expressing `cliqueProj (C : Set V)` congruence via
`orderedCliqueProj C`. -/
theorem cliqueProj_transpose_mul_mul_eq_orderedCliqueProj [LinearOrder V]
    (C : Finset V) (A : Matrix (C : Set V) (C : Set V) ℝ) :
    (cliqueProj (C : Set V))ᵀ * A * cliqueProj (C : Set V) =
      (orderedCliqueProj C)ᵀ *
        (A.submatrix (C.orderIsoOfFin rfl) (C.orderIsoOfFin rfl)) *
        orderedCliqueProj C := by
  rw [orderedCliqueProj_transpose_mul_mul_eq_cliqueProj]
  congr 2
  ext a b
  simp

/-- Zero-padded extension of a matrix `A : Matrix S S ℝ` to `Matrix T T ℝ` along `S ⊆ T`. -/
def padClique {S T : Set V} [DecidablePred (· ∈ S)]
    (_hST : S ⊆ T) (A : Matrix S S ℝ) : Matrix T T ℝ :=
  Matrix.of fun (a b : T) ↦
    if ha : a.1 ∈ S then if hb : b.1 ∈ S then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0

/-- Definitional expansion of `Optimization.padClique`. -/
lemma padClique_def {S T : Set V} [DecidablePred (· ∈ S)]
    (hST : S ⊆ T) (A : Matrix S S ℝ) :
    padClique hST A = Matrix.of fun (a b : T) ↦
      if ha : a.1 ∈ S then if hb : b.1 ∈ S then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0 := by
  rfl

/-- Entrywise evaluation of `Optimization.padClique`. -/
@[simp, grind =]
theorem padClique_apply {S T : Set V} [DecidablePred (· ∈ S)]
    (hST : S ⊆ T) (A : Matrix S S ℝ) (a b : T) :
    padClique hST A a b =
      if ha : a.1 ∈ S then if hb : b.1 ∈ S then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0 := by
  rfl

/-- Zero-padding preserves positive semidefiniteness. -/
theorem PosSemidef.padClique {S T : Set V} [DecidablePred (· ∈ S)]
    (hST : S ⊆ T) {A : Matrix S S ℝ} (hA : A.PosSemidef) :
    (Optimization.padClique hST A).PosSemidef := by
  have hpad : Optimization.padClique hST A =
      fun a b : T ↦
        if ha : a.1 ∈ S then if hb : b.1 ∈ S then A ⟨a.1, ha⟩ ⟨b.1, hb⟩ else 0 else 0 := by
    ext a b
    rfl
  rw [hpad]
  refine TauCeti.posSemidef_iff_finite_sum.{_, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v x ↦ ?_⟩
  · simp only [star_trivial]
    split_ifs <;> first | exact hA.isHermitian.apply _ _ | rfl
  · by_cases hS : Nonempty S
    · obtain ⟨s₀⟩ := hS
      let g : ι → S := fun i ↦ if hi : (v i).1 ∈ S then ⟨(v i).1, hi⟩ else s₀
      let y : ι → ℝ := fun i ↦ if (v i).1 ∈ S then x i else 0
      have hnonneg := (TauCeti.posSemidef_iff_finite_sum.mp hA).2 g y
      refine hnonneg.trans_eq ?_
      simp only [star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [g, y]
      split_ifs <;> ring
    · have hempty : ∀ a : T, a.1 ∉ S := fun a ha ↦ hS ⟨⟨a.1, ha⟩⟩
      simp only [star_trivial]
      have hzero :
          (∑ i : ι, ∑ j : ι,
            x i * (if ha : (v i).1 ∈ S then
              if hb : (v j).1 ∈ S then
                A ⟨(v i).1, ha⟩ ⟨(v j).1, hb⟩ else 0 else 0) * x j) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
        rw [dite_eq_right_iff.mpr fun ha ↦ (hempty (v i) ha).elim]
        ring
      rw [hzero]

/-- Clique projection commutes with zero-padding along `S ⊆ T`. -/
theorem cliqueProj_padClique {S T : Set V} [DecidableEq V] [DecidablePred (· ∈ S)]
    (hST : S ⊆ T) [Fintype S] [Fintype T] (A : Matrix S S ℝ) :
    (cliqueProj T)ᵀ * padClique hST A * cliqueProj T = (cliqueProj S)ᵀ * A * cliqueProj S := by
  let _ : DecidablePred (· ∈ T) := Classical.decPred _
  ext u v
  simp only [cliqueProj_transpose_mul_mul_apply, padClique_apply]
  by_cases huS : u ∈ S
  · by_cases hvS : v ∈ S
    · have huT : u ∈ T := hST huS
      have hvT : v ∈ T := hST hvS
      simp [huS, hvS, huT, hvT]
    · have huT : u ∈ T := hST huS
      by_cases hvT : v ∈ T <;> simp [huS, hvS, huT, hvT]
  · by_cases huT : u ∈ T <;> by_cases hvT : v ∈ T <;> simp [huS, huT, hvT]

end CliqueProjections

end Optimization
