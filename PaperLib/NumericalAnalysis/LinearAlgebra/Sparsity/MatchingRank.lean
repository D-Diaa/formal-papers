/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.LinearAlgebra.Matrix.Rank
public import PaperLib.Combinatorics.HereditaryGraph.BipartitePart
public import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Subspaces

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Sparsity Bipartite Graphs, Row-Saturating Matchings, and Full Row Rank

This module develops the bipartite-graph matching characterization of full row rank for standard
matrix subspaces (`Matrix.sparsitySubmodule`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), following Belabbas, Chen, and Zelazo (2023):

1. **Row-column sparsity bipartite graph (`PaperLib.BipartiteGraph.ofSparsity`)**: associates to
   any sparsity pattern `S : Set (m × n)` the bipartite graph `BipartiteGraph m n` with edges
   `(i, j) ∈ S`, together with decidable adjacency and algebraic/support bridges.
2. **Row-saturating matchings (`PaperLib.BipartiteGraph.HasRowSaturatingMatching`)**: a matching
   subgraph `M` of `G.toSimpleGraph` covering every top-part vertex `Sum.inl a` (`a : A`),
   characterized by injective adjacency-preserving maps `f : A ↪ B`
   (`PaperLib.BipartiteGraph.hasRowSaturatingMatching_iff_exists_embedding`), with decidability,
   cardinality, empty/complete, and monotonicity lemmas.
3. **Full row rank equivalence (`PaperLib.Matrix.exists_mem_sparsitySubmodule_rank_eq_card_iff`)**:
   over any field `K` and finite index types `m` and `n`, `Matrix.sparsitySubmodule K S` contains
   a full row-rank matrix (`M.rank = Fintype.card m`) if and only if
   `PaperLib.BipartiteGraph.ofSparsity S` admits a row-saturating matching. Over any nontrivial
   commutative ring `R`, row-saturating matchings remain sufficient both for a `1`-valued `m × m`
   submatrix and for `M.rank = Fintype.card m`, and for square patterns `S : Set (n × n)` match
   `Matrix.IsNonsingularStandardSubspace R S`.
4. **Row/column support rank bounds**: explicit row- and column-support rank upper bounds and
   strict rank deficiency `M.rank < Fintype.card m` in the absence of a row-saturating matching.

## Main definitions

- `PaperLib.BipartiteGraph.ofSparsity`: row-column sparsity bipartite graph of `S : Set (m × n)`.
- `PaperLib.BipartiteGraph.HasRowSaturatingMatching`: existence of a matching in `G.toSimpleGraph`
  covering every top-part vertex.

## Main results

- `PaperLib.BipartiteGraph.hasRowSaturatingMatching_iff_exists_embedding`,
  `PaperLib.BipartiteGraph.hasRowSaturatingMatching_ofSparsity_iff`: injective-selector
  characterization of row-saturating matchings.
- `PaperLib.BipartiteGraph.HasRowSaturatingMatching.card_le`,
  `PaperLib.BipartiteGraph.HasRowSaturatingMatching.mono`: cardinality bound and monotonicity.
- `PaperLib.Matrix.rank_le_card_of_mem_sparsitySubmodule_rowSupport`,
  `PaperLib.Matrix.rank_le_card_of_mem_sparsitySubmodule_colSupport`: row- and column-support rank
  upper bounds for standard matrix subspaces.
- `PaperLib.Matrix.exists_mem_sparsitySubmodule_rank_eq_card_of_hasRowSaturatingMatching`,
  `PaperLib.Matrix.hasRowSaturatingMatching_of_mem_sparsitySubmodule_rank_eq_card`,
  `PaperLib.Matrix.exists_mem_sparsitySubmodule_rank_eq_card_iff`: matching characterization of
  full row rank.
- `PaperLib.Matrix.isNonsingularStandardSubspace_iff_hasRowSaturatingMatching`: characterization of
  square nonsingular standard subspaces over nontrivial commutative rings.

## References

- M.-A. Belabbas, X. Chen, and D. Zelazo, "On the structural rank of standard matrix subspaces",
  *IEEE Trans. Automat. Control* **68**(8), 2023.
- R. A. Brualdi and H. J. Ryser, *Combinatorial Matrix Theory*, Cambridge University Press, 1991,
  DOI `10.1017/cbo9781107325708`.
- T. A. Davis, *Direct Methods for Sparse Linear Systems*, SIAM, 2006,
  DOI `10.1137/1.9780898718881`.
- I. S. Duff, A. M. Erisman, and J. K. Reid, *Direct Methods for Sparse Matrices*, 2nd ed.,
  Oxford University Press, 2017, DOI `10.1093/acprof:oso/9780198508380.001.0001`.
- A. L. Dulmage and N. S. Mendelsohn, "Coverings of Bipartite Graphs", *Canad. J. Math.* **10**,
  1958, pp. 517–534, DOI `10.4153/cjm-1958-052-0`.
- J. Edmonds, "Systems of distinct representatives and linear algebra", *J. Res. Nat. Bur.
  Standards Sect. B* **71B**(4), 1967, pp. 241–245, DOI `10.6028/jres.071b.033`.
-/

public section

namespace PaperLib

namespace BipartiteGraph

open _root_.BipartiteGraph

/-! ### 1. Row-column bipartite graph of a sparsity pattern -/

section Sparsity

variable {m n : Type*}

/-- The row-column bipartite graph associated with a sparsity pattern `S : Set (m × n)`,
connecting row `i : m` to column `j : n` if and only if `(i, j) ∈ S`. -/
@[expose] def ofSparsity (S : Set (m × n)) : _root_.BipartiteGraph m n :=
  _root_.BipartiteGraph.ofAdj fun i j ↦ (i, j) ∈ S

/-- Definitional unfolding of `PaperLib.BipartiteGraph.ofSparsity`. -/
theorem ofSparsity_def (S : Set (m × n)) :
    ofSparsity S = _root_.BipartiteGraph.ofAdj fun i j ↦ (i, j) ∈ S := rfl

/-- Adjacency in `ofSparsity S` holds iff `(i, j) ∈ S`. -/
@[simp, grind =] theorem ofSparsity_adj (S : Set (m × n)) (i : m) (j : n) :
    (ofSparsity S).Adj i j ↔ (i, j) ∈ S := Iff.rfl

/-- The edge set of `ofSparsity S` equals `S`. -/
@[simp, grind =] theorem ofSparsity_edgeSet (S : Set (m × n)) :
    (ofSparsity S).edgeSet = S := by
  ext ⟨i, j⟩
  rfl

/-- Decidable adjacency on `PaperLib.BipartiteGraph.ofSparsity S` when membership in `S` is
decidable. -/
instance instDecidableRelOfSparsity (S : Set (m × n)) [DecidablePred (· ∈ S)] :
    DecidableRel (ofSparsity S).Adj :=
  fun a b ↦ ‹DecidablePred (· ∈ S)› (a, b)

/-- The bipartite graph of the empty sparsity pattern is `BipartiteGraph.emptyGraph`. -/
theorem ofSparsity_empty :
    ofSparsity (∅ : Set (m × n)) = emptyGraph m n :=
  ext_adj fun _ _ ↦ Iff.rfl

/-- The bipartite graph of the full sparsity pattern `Set.univ` is
`BipartiteGraph.completeGraph`. -/
theorem ofSparsity_univ :
    ofSparsity (Set.univ : Set (m × n)) = completeGraph m n :=
  ext_adj fun _ _ ↦ Iff.rfl

/-- Complementing a sparsity pattern commutes with `PaperLib.BipartiteGraph.ofSparsity`. -/
theorem ofSparsity_compl (S : Set (m × n)) :
    ofSparsity Sᶜ = (ofSparsity S).compl :=
  ext_adj fun _ _ ↦ Iff.rfl

/-- In `ofSparsity A.supportPattern`, row `i` is adjacent to column `j` iff `A i j ≠ 0`. -/
theorem ofSparsity_supportPattern_adj {R : Type*} [Zero R] (A : _root_.Matrix m n R)
    (i : m) (j : n) :
    (ofSparsity A.supportPattern).Adj i j ↔ A i j ≠ 0 := Iff.rfl

/-- The bipartite graph of the diagonal sparsity pattern on `Fin k` equals `matching k`. -/
theorem ofSparsity_diagSparsity (k : ℕ) :
    ofSparsity (_root_.Matrix.diagSparsity (Fin k)) = matching k :=
  ext_adj fun _ _ ↦ Iff.rfl

end Sparsity

/-! ### 2. Row-saturating matchings and embedding characterization -/

section RowSaturatingMatching

variable {A B m n : Type*}

/-- A bipartite graph `G : BipartiteGraph A B` admits a *row-saturating matching* if its
underlying simple graph `G.toSimpleGraph` on `A ⊕ B` contains a matching subgraph `M` covering
every top-part vertex `Sum.inl a` (`a : A`). -/
@[expose] def HasRowSaturatingMatching (G : _root_.BipartiteGraph A B) : Prop :=
  ∃ M : G.toSimpleGraph.Subgraph, M.IsMatching ∧ ∀ a : A, Sum.inl a ∈ M.verts

/-- Definitional unfolding of `PaperLib.BipartiteGraph.HasRowSaturatingMatching`. -/
theorem hasRowSaturatingMatching_def (G : _root_.BipartiteGraph A B) :
    HasRowSaturatingMatching G ↔
      ∃ M : G.toSimpleGraph.Subgraph, M.IsMatching ∧ ∀ a : A, Sum.inl a ∈ M.verts :=
  Iff.rfl

/-- A bipartite graph `G : BipartiteGraph A B` has a row-saturating matching if and only if
there exists an injective map `f : A ↪ B` selecting an adjacent bottom vertex `f a` for every
`a : A`. -/
theorem hasRowSaturatingMatching_iff_exists_embedding (G : _root_.BipartiteGraph A B) :
    HasRowSaturatingMatching G ↔ ∃ f : A ↪ B, ∀ a : A, G.Adj a (f a) := by
  constructor
  · -- Step 1: Extract the unique bottom neighbor of each `Sum.inl a` in `M`.
    rintro ⟨M, hM, hverts⟩
    have hex : ∀ a : A, ∃ b : B, M.Adj (Sum.inl a) (Sum.inr b) := by
      intro a
      obtain ⟨w, hw, -⟩ := hM (hverts a)
      cases w with
      | inl a' => exact False.elim ((G.toSimpleGraph_adj_inl_inl a a') (M.adj_sub hw))
      | inr b => exact ⟨b, hw⟩
    classical
    choose f hf using hex
    refine ⟨⟨f, fun a₁ a₂ ha ↦ ?_⟩, fun a ↦ (G.toSimpleGraph_adj_inl_inr a (f a)).mp
        (M.adj_sub (hf a))⟩
    exact Sum.inl.inj (hM.eq_of_adj_right (hf a₁) (ha ▸ hf a₂))
  · -- Step 2: Build the matching subgraph on `Sum.inl '' univ ∪ Sum.inr '' range f`.
    rintro ⟨f, hf⟩
    refine ⟨{
      verts := Set.range Sum.inl ∪ Set.range (fun a ↦ Sum.inr (f a))
      Adj := fun u v ↦
        (∃ a, u = Sum.inl a ∧ v = Sum.inr (f a)) ∨
          (∃ a, u = Sum.inr (f a) ∧ v = Sum.inl a)
      adj_sub := by
        rintro u v (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact (G.toSimpleGraph_adj_inl_inr a (f a)).mpr (hf a)
        · exact (G.toSimpleGraph_adj_inr_inl (f a) a).mpr (hf a)
      edge_vert := by
        rintro u v (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact Or.inl ⟨a, rfl⟩
        · exact Or.inr ⟨a, rfl⟩
      symm := ⟨by
        rintro u v (⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
        · exact Or.inr ⟨a, rfl, rfl⟩
        · exact Or.inl ⟨a, rfl, rfl⟩⟩
    }, ?_, fun a ↦ Or.inl ⟨a, rfl⟩⟩
    rintro v (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · refine ⟨Sum.inr (f a), Or.inl ⟨a, rfl, rfl⟩, ?_⟩
      rintro y (⟨a', ha', rfl⟩ | ⟨a', ha', _⟩)
      · cases Sum.inl.inj ha'
        rfl
      · cases ha'
    · refine ⟨Sum.inl a, Or.inr ⟨a, rfl, rfl⟩, ?_⟩
      rintro y (⟨a', ha', _⟩ | ⟨a', ha', rfl⟩)
      · cases ha'
      · cases f.injective (Sum.inr.inj ha')
        rfl

/-- Function-level characterization of `HasRowSaturatingMatching` via an injective map
`f : A → B` satisfying `∀ a, G.Adj a (f a)`. -/
theorem hasRowSaturatingMatching_iff_exists_injective (G : _root_.BipartiteGraph A B) :
    HasRowSaturatingMatching G ↔ ∃ f : A → B, Function.Injective f ∧ ∀ a : A, G.Adj a (f a) := by
  rw [hasRowSaturatingMatching_iff_exists_embedding]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, f.injective, hf⟩, fun ⟨f, hinj, hf⟩ ↦ ⟨⟨f, hinj⟩, hf⟩⟩

/-- Row-saturating matchings in `PaperLib.BipartiteGraph.ofSparsity S` correspond to injective
selectors `f : m ↪ n` with `(i, f i) ∈ S` for all `i : m`. -/
theorem hasRowSaturatingMatching_ofSparsity_iff (S : Set (m × n)) :
    HasRowSaturatingMatching (ofSparsity S) ↔ ∃ f : m ↪ n, ∀ i : m, (i, f i) ∈ S :=
  hasRowSaturatingMatching_iff_exists_embedding (ofSparsity S)

/-- Computable decidability of `HasRowSaturatingMatching G` for finite bipartite graphs with
decidable equality and adjacency. -/
instance instDecidableHasRowSaturatingMatching [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (G : _root_.BipartiteGraph A B) [DecidableRel G.Adj] :
    Decidable (HasRowSaturatingMatching G) :=
  decidable_of_iff (∃ f : A → B, Function.Injective f ∧ ∀ a : A, G.Adj a (f a))
    (hasRowSaturatingMatching_iff_exists_injective G).symm

/-- Any finite bipartite graph admitting a row-saturating matching satisfies
`Fintype.card A ≤ Fintype.card B`. -/
theorem HasRowSaturatingMatching.card_le [Fintype A] [Fintype B] {G : _root_.BipartiteGraph A B}
    (h : HasRowSaturatingMatching G) : Fintype.card A ≤ Fintype.card B := by
  obtain ⟨f, -⟩ := (hasRowSaturatingMatching_iff_exists_embedding G).mp h
  exact Fintype.card_le_of_injective f f.injective

/-- Every bipartite graph with an empty top part admits a row-saturating matching. -/
theorem hasRowSaturatingMatching_of_isEmpty_left [IsEmpty A] (G : _root_.BipartiteGraph A B) :
    HasRowSaturatingMatching G :=
  (hasRowSaturatingMatching_iff_exists_embedding G).mpr
    ⟨Function.Embedding.ofIsEmpty, fun a ↦ isEmptyElim a⟩

/-- A bipartite graph with a nonempty top part and an empty bottom part admits no row-saturating
matching. -/
theorem not_hasRowSaturatingMatching_of_isEmpty_right [Nonempty A] [IsEmpty B]
    (G : _root_.BipartiteGraph A B) : ¬ HasRowSaturatingMatching G := by
  intro h
  obtain ⟨f, -⟩ := (hasRowSaturatingMatching_iff_exists_embedding G).mp h
  obtain ⟨a⟩ := ‹Nonempty A›
  exact isEmptyElim (f a)

/-- `emptyGraph A B` admits a row-saturating matching if and only if `A` is empty. -/
@[simp] theorem hasRowSaturatingMatching_emptyGraph_iff :
    HasRowSaturatingMatching (emptyGraph A B) ↔ IsEmpty A := by
  rw [hasRowSaturatingMatching_iff_exists_embedding]
  constructor
  · rintro ⟨_, hf⟩
    exact ⟨fun a ↦ hf a⟩
  · intro _
    exact ⟨Function.Embedding.ofIsEmpty, fun a ↦ isEmptyElim a⟩

/-- `ofSparsity ∅` admits a row-saturating matching if and only if `m` is empty. -/
@[simp] theorem hasRowSaturatingMatching_ofSparsity_empty_iff :
    HasRowSaturatingMatching (ofSparsity (∅ : Set (m × n))) ↔ IsEmpty m := by
  rw [ofSparsity_empty, hasRowSaturatingMatching_emptyGraph_iff]

/-- `completeGraph A B` admits a row-saturating matching if and only if `Nonempty (A ↪ B)`. -/
@[simp] theorem hasRowSaturatingMatching_completeGraph_iff :
    HasRowSaturatingMatching (completeGraph A B) ↔ Nonempty (A ↪ B) := by
  rw [hasRowSaturatingMatching_iff_exists_embedding]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, fun _ ↦ trivial⟩⟩

/-- `ofSparsity Set.univ` admits a row-saturating matching if and only if `Nonempty (m ↪ n)`. -/
@[simp] theorem hasRowSaturatingMatching_ofSparsity_univ_iff :
    HasRowSaturatingMatching (ofSparsity (Set.univ : Set (m × n))) ↔ Nonempty (m ↪ n) := by
  rw [ofSparsity_univ, hasRowSaturatingMatching_completeGraph_iff]

/-- Every canonical matching graph `matching k` admits a row-saturating matching. -/
@[simp] theorem hasRowSaturatingMatching_matching (k : ℕ) :
    HasRowSaturatingMatching (matching k) :=
  (hasRowSaturatingMatching_iff_exists_embedding (matching k)).mpr
    ⟨Function.Embedding.refl (Fin k), fun _ ↦ rfl⟩

/-- Monotonicity of `HasRowSaturatingMatching` under adding edges. -/
theorem HasRowSaturatingMatching.mono {G₁ G₂ : _root_.BipartiteGraph A B}
    (hsub : ∀ a b, G₁.Adj a b → G₂.Adj a b) (h : HasRowSaturatingMatching G₁) :
    HasRowSaturatingMatching G₂ := by
  obtain ⟨f, hf⟩ := (hasRowSaturatingMatching_iff_exists_embedding G₁).mp h
  exact (hasRowSaturatingMatching_iff_exists_embedding G₂).mpr ⟨f, fun a ↦ hsub a (f a) (hf a)⟩

/-- Monotonicity of `HasRowSaturatingMatching` under edge-set inclusion. -/
theorem HasRowSaturatingMatching.of_edgeSet_subset {G₁ G₂ : _root_.BipartiteGraph A B}
    (hsub : G₁.edgeSet ⊆ G₂.edgeSet) (h : HasRowSaturatingMatching G₁) :
    HasRowSaturatingMatching G₂ :=
  h.mono (fun _ _ hab ↦ hsub hab)

/-- Enlarging a sparsity pattern preserves existence of a row-saturating matching. -/
theorem HasRowSaturatingMatching.ofSparsity_mono {S T : Set (m × n)} (hST : S ⊆ T)
    (hS : HasRowSaturatingMatching (ofSparsity S)) :
    HasRowSaturatingMatching (ofSparsity T) :=
  hS.mono (fun _ _ hab ↦ hST hab)

end RowSaturatingMatching

end BipartiteGraph

namespace Matrix

open _root_.Matrix
open PaperLib.BipartiteGraph

/-! ### 3. Support rank upper bounds and full row rank vs. row-saturating matchings -/

section SupportRankBounds

variable {R m n : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype n]

/-- Any matrix in `Matrix.sparsitySubmodule R S` has rank at most the size of any finset of
rows containing the row projection of `S`. -/
theorem rank_le_card_of_mem_sparsitySubmodule_rowSupport {S : Set (m × n)} {M : _root_.Matrix m n R}
    (hM : M ∈ sparsitySubmodule R S) {s : Finset m} (hs : ∀ i j, (i, j) ∈ S → i ∈ s) :
    M.rank ≤ s.card := by
  refine _root_.Matrix.rank_le_card_of_support_subset M s ?_
  intro i hi
  by_contra his
  apply hi
  ext j
  exact hM i j fun hij ↦ his (hs i j hij)

/-- Any matrix in `Matrix.sparsitySubmodule R S` has rank at most the size of any finset of
columns containing the column projection of `S`. -/
theorem rank_le_card_of_mem_sparsitySubmodule_colSupport {S : Set (m × n)} {M : _root_.Matrix m n R}
    (hM : M ∈ sparsitySubmodule R S) {t : Finset n} (ht : ∀ i j, (i, j) ∈ S → j ∈ t) :
    M.rank ≤ t.card := by
  classical
  let B : _root_.Matrix {j // j ∈ t} n R := _root_.Matrix.of fun a j ↦ if (a : n) = j then 1 else 0
  have hfac : M.submatrix id Subtype.val * B = M := by
    ext i j
    simp only [_root_.Matrix.mul_apply, _root_.Matrix.submatrix_apply, id_eq, B,
      _root_.Matrix.of_apply]
    by_cases hj : j ∈ t
    · rw [Finset.sum_eq_single (⟨j, hj⟩ : {x // x ∈ t})]
      · simp
      · intro a _ ha
        have hne : (a : n) ≠ j := fun heq ↦ ha (Subtype.ext heq)
        simp [hne]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · have hzero : M i j = 0 := hM i j fun hij ↦ hj (ht i j hij)
      rw [hzero]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : (a : n) ≠ j := fun heq ↦ hj (heq ▸ a.2)
      simp [hne]
  calc
    M.rank = (M.submatrix id Subtype.val * B).rank := by rw [hfac]
    _ ≤ (M.submatrix id Subtype.val).rank := _root_.Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card {x // x ∈ t} := _root_.Matrix.rank_le_card_width _
    _ = t.card := Fintype.card_coe t

end SupportRankBounds

section RingSufficiency

variable {R m n : Type*}

/-- Over any semiring `R`, if `PaperLib.BipartiteGraph.ofSparsity S` admits a row-saturating
matching, then `Matrix.sparsitySubmodule R S` contains a matrix with an identity `m × m`
submatrix. -/
theorem exists_mem_sparsitySubmodule_submatrix_eq_one_of_hasRowSaturatingMatching
    [Semiring R] [DecidableEq m] {S : Set (m × n)}
    (hS : HasRowSaturatingMatching (ofSparsity S)) :
    ∃ M ∈ sparsitySubmodule R S, ∃ f : m ↪ n, M.submatrix id f = 1 := by
  obtain ⟨f, hf⟩ := (hasRowSaturatingMatching_ofSparsity_iff S).mp hS
  classical
  let M : _root_.Matrix m n R := _root_.Matrix.of fun i j ↦ if j = f i then 1 else 0
  refine ⟨M, ?_, f, ?_⟩
  · intro i j hij
    have hne : j ≠ f i := fun h ↦ hij (h ▸ hf i)
    simp [M, hne]
  · ext i k
    simp [M, _root_.Matrix.one_apply, f.injective.eq_iff, eq_comm]

/-- Over any semiring `R`, if `PaperLib.BipartiteGraph.ofSparsity S` admits a row-saturating
matching, then `Matrix.sparsitySubmodule R S` contains a matrix with an invertible `m × m` column
submatrix. -/
theorem exists_mem_sparsitySubmodule_isUnit_submatrix_of_hasRowSaturatingMatching
    [Semiring R] [Fintype m] [DecidableEq m] {S : Set (m × n)}
    (hS : HasRowSaturatingMatching (ofSparsity S)) :
    ∃ M ∈ sparsitySubmodule R S, ∃ f : m ↪ n, IsUnit (M.submatrix id f) := by
  obtain ⟨M, hM, f, hf⟩ :=
    exists_mem_sparsitySubmodule_submatrix_eq_one_of_hasRowSaturatingMatching (R := R) hS
  exact ⟨M, hM, f, hf ▸ isUnit_one⟩

/-- Over any nontrivial commutative ring `R`, if `PaperLib.BipartiteGraph.ofSparsity S` admits a
row-saturating matching, then `Matrix.sparsitySubmodule R S` contains a matrix of full row
rank `Fintype.card m`. -/
theorem exists_mem_sparsitySubmodule_rank_eq_card_of_hasRowSaturatingMatching
    [CommRing R] [Nontrivial R] [Fintype m] [Fintype n] {S : Set (m × n)}
    (hS : HasRowSaturatingMatching (ofSparsity S)) :
    ∃ M ∈ sparsitySubmodule R S, M.rank = Fintype.card m := by
  classical
  obtain ⟨M, hM, f, hf⟩ :=
    exists_mem_sparsitySubmodule_submatrix_eq_one_of_hasRowSaturatingMatching (R := R) hS
  refine ⟨M, hM, le_antisymm M.rank_le_card_height ?_⟩
  calc
    Fintype.card m = (1 : _root_.Matrix m m R).rank := _root_.Matrix.rank_one.symm
    _ = (M.submatrix id f).rank := by rw [hf]
    _ ≤ M.rank := _root_.Matrix.rank_submatrix_le M id f

end RingSufficiency

section NecessityAndEquiv

/-- Over any commutative ring `R`, if `M ∈ Matrix.sparsitySubmodule R S` admits a column
embedding `c : m ↪ n` with `(M.submatrix id c).det ≠ 0`, then
`PaperLib.BipartiteGraph.ofSparsity S` has a row-saturating matching. -/
theorem hasRowSaturatingMatching_of_mem_sparsitySubmodule_det_submatrix_ne_zero
    {R m n : Type*} [CommRing R] [Fintype m] [DecidableEq m] {S : Set (m × n)}
    {M : _root_.Matrix m n R} (hM : M ∈ sparsitySubmodule R S)
    (hdet : ∃ c : m ↪ n, (M.submatrix id c).det ≠ 0) :
    HasRowSaturatingMatching (ofSparsity S) := by
  obtain ⟨c, hc⟩ := hdet
  rw [_root_.Matrix.det_apply'] at hc
  obtain ⟨σ, -, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have hnz : ∀ i : m, M i (c (σ.symm i)) ≠ 0 := by
    intro i hi
    apply hterm
    have hprod : (∏ j : m, (M.submatrix id c) (σ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ (σ.symm i)) (by simpa using hi)
    rw [hprod, mul_zero]
  refine (hasRowSaturatingMatching_ofSparsity_iff S).mpr
    ⟨σ.symm.toEmbedding.trans c, fun i ↦ ?_⟩
  by_contra hnot
  exact hnz i (hM i (c (σ.symm i)) hnot)

/-- Over any integral domain `R`, if `M ∈ Matrix.sparsitySubmodule R S` has linearly independent
rows, then `PaperLib.BipartiteGraph.ofSparsity S` has a row-saturating matching. -/
theorem hasRowSaturatingMatching_of_mem_sparsitySubmodule_linearIndependent_row
    {R m n : Type*} [CommRing R] [IsDomain R] [Finite m] [Finite n] {S : Set (m × n)}
    {M : _root_.Matrix m n R} (hM : M ∈ sparsitySubmodule R S)
    (hli : LinearIndependent R M.row) :
    HasRowSaturatingMatching (ofSparsity S) := by
  have _ : Fintype m := Fintype.ofFinite m
  classical
  exact hasRowSaturatingMatching_of_mem_sparsitySubmodule_det_submatrix_ne_zero hM
    (_root_.Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli)

/-- Over any field `K`, if `M ∈ Matrix.sparsitySubmodule K S` has full row rank
`M.rank = Fintype.card m`, then `PaperLib.BipartiteGraph.ofSparsity S` has a row-saturating
matching. -/
theorem hasRowSaturatingMatching_of_mem_sparsitySubmodule_rank_eq_card
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] {S : Set (m × n)}
    {M : _root_.Matrix m n K} (hM : M ∈ sparsitySubmodule K S)
    (hrank : M.rank = Fintype.card m) :
    HasRowSaturatingMatching (ofSparsity S) := by
  have hli : LinearIndependent K M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← M.rank_eq_finrank_span_row, hrank]
  exact hasRowSaturatingMatching_of_mem_sparsitySubmodule_linearIndependent_row hM hli

/-- **Matching characterization of full row rank**: over any field `K` and finite index types `m`
and `n`, the standard matrix subspace `Matrix.sparsitySubmodule K S` contains a matrix of full
row rank `Fintype.card m` if and only if the sparsity bipartite graph
`PaperLib.BipartiteGraph.ofSparsity S` admits a row-saturating matching. -/
theorem exists_mem_sparsitySubmodule_rank_eq_card_iff
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] (S : Set (m × n)) :
    (∃ M ∈ sparsitySubmodule K S, M.rank = Fintype.card m) ↔
      HasRowSaturatingMatching (ofSparsity S) := by
  refine ⟨?_, exists_mem_sparsitySubmodule_rank_eq_card_of_hasRowSaturatingMatching⟩
  rintro ⟨M, hM, hrank⟩
  exact hasRowSaturatingMatching_of_mem_sparsitySubmodule_rank_eq_card hM hrank

/-- If `PaperLib.BipartiteGraph.ofSparsity S` has no row-saturating matching, then every matrix in
`Matrix.sparsitySubmodule K S` over a field `K` is strictly row-rank-deficient
(`M.rank < Fintype.card m`). -/
theorem rank_lt_card_of_not_hasRowSaturatingMatching
    {K m n : Type*} [Field K] [Fintype m] [Fintype n] {S : Set (m × n)}
    (hS : ¬ HasRowSaturatingMatching (ofSparsity S))
    {M : _root_.Matrix m n K} (hM : M ∈ sparsitySubmodule K S) :
    M.rank < Fintype.card m := by
  refine lt_of_le_of_ne M.rank_le_card_height fun hrank ↦ hS ?_
  exact (exists_mem_sparsitySubmodule_rank_eq_card_iff S).mp ⟨M, hM, hrank⟩

/-- Over any nontrivial commutative ring `R`, a square sparsity pattern `S : Set (n × n)` defines
a nonsingular standard subspace (`Matrix.IsNonsingularStandardSubspace R S`) if and only if
`PaperLib.BipartiteGraph.ofSparsity S` has a row-saturating matching. -/
theorem isNonsingularStandardSubspace_iff_hasRowSaturatingMatching
    {R n : Type*} [CommRing R] [Nontrivial R] [Fintype n] [DecidableEq n] (S : Set (n × n)) :
    IsNonsingularStandardSubspace R S ↔
      HasRowSaturatingMatching (ofSparsity S) := by
  constructor
  · -- Step 1: A unit matrix `V ∈ sparsitySubmodule R S` gives `det V ≠ 0` along `id`.
    rintro ⟨V, hV, hunit⟩
    have hdet : V.det ≠ 0 := (V.isUnit_iff_isUnit_det.mp hunit).ne_zero
    refine hasRowSaturatingMatching_of_mem_sparsitySubmodule_det_submatrix_ne_zero hV
      ⟨Function.Embedding.refl n, ?_⟩
    have hsub : V.submatrix id (Function.Embedding.refl n) = V := by ext i j; rfl
    rwa [hsub]
  · -- Step 2: Permute columns via `f : n ↪ n` (a bijection on finite `n`) to get a unit.
    intro hS
    obtain ⟨M, hM, f, hf⟩ :=
      exists_mem_sparsitySubmodule_isUnit_submatrix_of_hasRowSaturatingMatching (R := R) hS
    let e : n ≃ n := Equiv.ofBijective f
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, rfl⟩)
    have hsub : IsUnit (M.submatrix (Equiv.refl n) e) := by
      simpa [e] using hf
    exact ⟨M, hM, (_root_.Matrix.isUnit_submatrix_equiv (Equiv.refl n) e).mp hsub⟩

end NecessityAndEquiv

/-! ### 4. Concrete positive and negative examples on `Fin 2 × Fin 3` -/

-- Positive example on `Fin 2 × Fin 3`: `S = {(0, 0), (1, 2)}` admits a row-saturating matching
-- and a rank-`2` realization over any nontrivial commutative ring `R`.
example {R : Type*} [CommRing R] [Nontrivial R] :
    let S : Set (Fin 2 × Fin 3) := {(0, 0), (1, 2)}
    HasRowSaturatingMatching (ofSparsity S) ∧
      ∃ M ∈ sparsitySubmodule R S, M.rank = 2 := by
  intro S
  have hmatch : HasRowSaturatingMatching (ofSparsity S) := by
    refine (hasRowSaturatingMatching_ofSparsity_iff S).mpr
      ⟨⟨fun i ↦ if i = 0 then 0 else 2, fun i₁ i₂ h ↦ ?_⟩, fun i ↦ ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp at h ⊢
    · fin_cases i
      · exact Set.mem_insert (0, 0) {(1, 2)}
      · exact Set.mem_insert_of_mem (0, 0) (Set.mem_singleton (1, 2))
  refine ⟨hmatch, ?_⟩
  simpa using exists_mem_sparsitySubmodule_rank_eq_card_of_hasRowSaturatingMatching (R := R)
    hmatch

-- Negative example on `Fin 2 × Fin 3`: `S = {(0, 0), (1, 0)}` admits no row-saturating matching
-- and every matrix in `sparsitySubmodule R S` has rank at most `1` (hence `≠ 2`).
example {R : Type*} [CommRing R] [Nontrivial R] :
    let S : Set (Fin 2 × Fin 3) := {(0, 0), (1, 0)}
    ¬ HasRowSaturatingMatching (ofSparsity S) ∧
      ∀ M ∈ sparsitySubmodule R S, M.rank ≤ 1 ∧ M.rank ≠ 2 := by
  intro S
  refine ⟨fun hmatch ↦ ?_, fun M hM ↦ ?_⟩
  · obtain ⟨f, hf⟩ := (hasRowSaturatingMatching_ofSparsity_iff S).mp hmatch
    have h0 : f 0 = 0 := by
      have hmem := hf 0
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, h⟩ | ⟨h01, _⟩
      · exact h
      · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) h01)
    have h1 : f 1 = 0 := by
      have hmem := hf 1
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
      rcases hmem with ⟨h10, _⟩ | ⟨_, h⟩
      · exact False.elim ((by decide : (1 : Fin 2) ≠ 0) h10)
      · exact h
    have h01 : (0 : Fin 2) = 1 := f.injective (h0.trans h1.symm)
    exact (by decide : (0 : Fin 2) ≠ 1) h01
  · have hle : M.rank ≤ 1 := by
      refine (rank_le_card_of_mem_sparsitySubmodule_colSupport hM (t := {(0 : Fin 3)})
        fun i j hij ↦ ?_).trans (by simp)
      simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hij
      rcases hij with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
    exact ⟨hle, fun h2 ↦ by omega⟩

end Matrix

end PaperLib
