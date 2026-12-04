module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.FinCases

/-!
# Even-Degree Vertex Subsets and Gallai's Even-Partition Theorem

This module defines even-degree vertex subsets of a simple graph and proves **Gallai's
even-partition theorem** (Lovász, *Combinatorial Problems and Exercises*, Problem 5.17): every
finite simple graph `H` admits a bipartition `V(H) = U ⊔ W` such that every vertex in the induced
subgraph `H[U]` has even degree in `H[U]` and every vertex in `H[W]` has even degree in `H[W]`.

## Main declarations

- **Even-degree vertex subsets and API**:
  - `SimpleGraph.IsEvenDegreeSet`: predicate asserting that every vertex `v ∈ U` has finitely many
    neighbors in `U` and an even number of neighbors in `U`.
  - `SimpleGraph.isEvenDegreeSet_def`, `SimpleGraph.isEvenDegreeSet_iff`,
    `SimpleGraph.isEvenDegreeSet_empty`, `SimpleGraph.isEvenDegreeSet_singleton`,
    `SimpleGraph.isEvenDegreeSet_bot`, `SimpleGraph.isEvenDegreeSet_of_subsingleton`,
    `SimpleGraph.isEvenDegreeSet_top_iff`, `SimpleGraph.isEvenDegreeSet_univ_iff`,
    `SimpleGraph.isEvenDegreeSet_univ_iff_degree`, `SimpleGraph.isEvenDegreeSet_finset_iff`,
    `SimpleGraph.isEvenDegreeSet_finset_inter_iff`,
    `SimpleGraph.isEvenDegreeSet_iff_even_degree_induce`,
    `SimpleGraph.isEvenDegreeSet_finset_iff_even_degree_induce`,
    `SimpleGraph.Iso.isEvenDegreeSet_image_iff`.
- **Gallai's even-partition theorem**:
  - `SimpleGraph.exists_isEvenDegreeSet_and_compl`: existence of a subset `U : Set V` such that
    both `U` and `Uᶜ` are even-degree sets of `H`.
  - `SimpleGraph.exists_isEvenDegreeSet_partition`: set-partition form `U ∪ W = Set.univ`.
  - `SimpleGraph.exists_isEvenDegreeSet_finset_partition`: finite-set partition form.
  - `SimpleGraph.exists_evenDegree_induce_partition`: induced-subgraph degree form.
- **Concrete positive and negative witnesses**:
  - `SimpleGraph.not_isEvenDegreeSet_univ_top_fin_two`,
    `SimpleGraph.isEvenDegreeSet_partition_top_fin_two_witness`: on `⊤ : SimpleGraph (Fin 2)`,
    the trivial partition fails while `({0}, {1})` succeeds.
  - `SimpleGraph.not_isEvenDegreeSet_univ_pathGraph_four`,
    `SimpleGraph.not_isEvenDegreeSet_pair_pathGraph_four`,
    `SimpleGraph.isEvenDegreeSet_partition_pathGraph_four_witness`: on `pathGraph 4`, both
    `Set.univ` and `{0, 1}` fail while `({0, 2}, {1, 3})` succeeds.
  - `SimpleGraph.not_isEvenDegreeSet_univ_top_fin_four`,
    `SimpleGraph.isEvenDegreeSet_partition_top_fin_four_witness`: asymmetric `(3, 1)` even
    partition `({0, 1, 2}, {3})` on `⊤ : SimpleGraph (Fin 4)`.
-/

public section

namespace SimpleGraph

/-! ### 1. Even-Degree Vertex Subsets and Basic API -/

section EvenDegreeSetAPI

variable {V W : Type*}

/-- A vertex subset `U : Set V` is an *even-degree set* of a simple graph `H : SimpleGraph V` if
every vertex `v ∈ U` has finitely many neighbors in `U` and its induced degree
`(H.neighborSet v ∩ U).ncard` is even. -/
def IsEvenDegreeSet (H : SimpleGraph V) (U : Set V) : Prop :=
  ∀ v ∈ U, (H.neighborSet v ∩ U).Finite ∧ Even (H.neighborSet v ∩ U).ncard

/-- Definitional expansion of `SimpleGraph.IsEvenDegreeSet`. -/
theorem isEvenDegreeSet_def (H : SimpleGraph V) (U : Set V) :
    H.IsEvenDegreeSet U =
      ∀ v ∈ U, (H.neighborSet v ∩ U).Finite ∧ Even (H.neighborSet v ∩ U).ncard := by
  unfold IsEvenDegreeSet
  rfl

/-- Logical characterization of `SimpleGraph.IsEvenDegreeSet`. -/
@[simp, grind =]
theorem isEvenDegreeSet_iff (H : SimpleGraph V) (U : Set V) :
    H.IsEvenDegreeSet U ↔
      ∀ v ∈ U, (H.neighborSet v ∩ U).Finite ∧ Even (H.neighborSet v ∩ U).ncard :=
  Iff.rfl

/-- The empty vertex set is vacuously an even-degree set of any simple graph. -/
theorem isEvenDegreeSet_empty (H : SimpleGraph V) : H.IsEvenDegreeSet ∅ := by
  simp

/-- Every singleton vertex subset is an even-degree set since simple graphs are loopless. -/
theorem isEvenDegreeSet_singleton (H : SimpleGraph V) (v : V) : H.IsEvenDegreeSet {v} := by
  rw [isEvenDegreeSet_iff]
  intro w hw
  rcases Set.mem_singleton_iff.mp hw with rfl
  have hinter : H.neighborSet w ∩ {w} = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro hadj rfl
    exact H.loopless.irrefl u hadj
  simp [hinter]

/-- Every vertex subset of the edgeless graph `⊥` is an even-degree set. -/
theorem isEvenDegreeSet_bot (U : Set V) : (⊥ : SimpleGraph V).IsEvenDegreeSet U := by
  rw [isEvenDegreeSet_iff]
  intro v _
  simp

/-- Every vertex subset of a simple graph on a subsingleton vertex type is an even-degree set. -/
theorem isEvenDegreeSet_of_subsingleton [Subsingleton V] (H : SimpleGraph V) (U : Set V) :
    H.IsEvenDegreeSet U := by
  rw [isEvenDegreeSet_iff]
  intro v _
  have hinter : H.neighborSet v ∩ U = ∅ := by
    ext u
    simp only [Set.mem_inter_iff, mem_neighborSet, Set.mem_empty_iff_false, iff_false, not_and]
    intro hadj _
    exact H.ne_of_adj hadj (Subsingleton.elim v u)
  rw [hinter]
  simp

/-- A subset `U` is an even-degree set of the complete graph `⊤` if and only if `U = ∅` or `U`
is finite of odd cardinality. -/
theorem isEvenDegreeSet_top_iff (U : Set V) :
    (⊤ : SimpleGraph V).IsEvenDegreeSet U ↔ U = ∅ ∨ (U.Finite ∧ Odd U.ncard) := by
  rw [isEvenDegreeSet_iff]
  constructor
  · intro h
    by_cases hne : U = ∅
    · exact Or.inl hne
    · right
      obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨hfin, heven⟩ := h v hv
      have hdiff : (⊤ : SimpleGraph V).neighborSet v ∩ U = U \ {v} := by
        ext u
        simp [and_comm]
      rw [hdiff] at hfin heven
      have hUfin : U.Finite := by
        rw [← Set.insert_sdiff_self_of_mem hv]
        exact hfin.insert v
      have hnc : (U \ {v}).ncard = U.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hv
      have hpos : 0 < U.ncard := (Set.ncard_pos hUfin).mpr ⟨v, hv⟩
      rw [hnc] at heven
      refine ⟨hUfin, ?_⟩
      rcases heven with ⟨k, hk⟩
      exact ⟨k, by omega⟩
  · rintro (rfl | ⟨hUfin, hUodd⟩)
    · intro v hv
      exact absurd hv (Set.notMem_empty v)
    · intro v hv
      have hdiff : (⊤ : SimpleGraph V).neighborSet v ∩ U = U \ {v} := by
        ext u
        simp [and_comm]
      rw [hdiff]
      refine ⟨hUfin.subset Set.sdiff_subset, ?_⟩
      rw [Set.ncard_sdiff_singleton_of_mem hv]
      rcases hUodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩

/-- On a finite vertex type, `Set.univ` is an even-degree set iff every vertex has even
neighborhood cardinality. -/
theorem isEvenDegreeSet_univ_iff [Finite V] (H : SimpleGraph V) :
    H.IsEvenDegreeSet Set.univ ↔ ∀ v : V, Even (H.neighborSet v).ncard := by
  simp [isEvenDegreeSet_iff, Set.toFinite]

/-- On a `Fintype` vertex type with decidable adjacency, `Set.univ` is an even-degree set iff
every vertex has even degree. -/
theorem isEvenDegreeSet_univ_iff_degree [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.IsEvenDegreeSet Set.univ ↔ ∀ v : V, Even (H.degree v) := by
  rw [isEvenDegreeSet_univ_iff]
  refine forall_congr' fun v ↦ ?_
  have heq : (H.neighborSet v).ncard = H.degree v := by
    classical
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
  rw [heq]

/-- Equivalence between `H.IsEvenDegreeSet (U : Set V)` and evenness of filtered neighbor counts
in `U : Finset V`. -/
theorem isEvenDegreeSet_finset_iff (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    H.IsEvenDegreeSet (U : Set V) ↔ ∀ v ∈ U, Even (U.filter (H.Adj v)).card := by
  rw [isEvenDegreeSet_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have hset : H.neighborSet v ∩ (U : Set V) = (U.filter (H.Adj v) : Set V) := by
    ext w
    simp [and_comm]
  rw [hset, Set.ncard_coe_finset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.finite_toSet _, h⟩⟩

/-- Intersection characterization of `H.IsEvenDegreeSet (U : Set V)` using `H.neighborFinset`. -/
theorem isEvenDegreeSet_finset_inter_iff [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    H.IsEvenDegreeSet (U : Set V) ↔ ∀ v ∈ U, Even (H.neighborFinset v ∩ U).card := by
  rw [isEvenDegreeSet_finset_iff]
  refine forall₂_congr fun v _ ↦ ?_
  have heq : U.filter (H.Adj v) = H.neighborFinset v ∩ U := by
    ext w
    simp [and_comm]
  rw [heq]

/-- A `Fintype` subset `U : Set V` is an even-degree set of `H` if and only if every vertex of the
induced subgraph `H.induce U` has even degree. -/
theorem isEvenDegreeSet_iff_even_degree_induce
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Set V) [Fintype U] :
    H.IsEvenDegreeSet U ↔ ∀ u : U, Even ((H.induce U).degree u) := by
  classical
  have hcoe : (U.toFinset : Set V) = U := Set.coe_toFinset U
  conv_lhs => rw [← hcoe]
  rw [isEvenDegreeSet_finset_iff]
  constructor
  · intro h ⟨u, hu⟩
    have hcard : (H.induce U).degree ⟨u, hu⟩ = (U.toFinset.filter (H.Adj u)).card := by
      rw [← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_
      · intro w hw
        simp only [mem_neighborFinset, induce_adj] at hw
        exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr w.2, hw⟩
      · intro w₁ _ w₂ _ h'
        exact Subtype.ext h'
      · intro w hw
        rw [Finset.mem_filter, Set.mem_toFinset] at hw
        refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
        simp [mem_neighborFinset, hw.2]
    rw [hcard]
    exact h u (Set.mem_toFinset.mpr hu)
  · intro h u hu
    have hu' : u ∈ U := Set.mem_toFinset.mp hu
    have hcard : (U.toFinset.filter (H.Adj u)).card = (H.induce U).degree ⟨u, hu'⟩ := by
      rw [← card_neighborFinset_eq_degree]
      refine (Finset.card_bij (fun w _ ↦ w.1) ?_ ?_ ?_).symm
      · intro w hw
        simp only [mem_neighborFinset, induce_adj] at hw
        exact Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr w.2, hw⟩
      · intro w₁ _ w₂ _ h'
        exact Subtype.ext h'
      · intro w hw
        rw [Finset.mem_filter, Set.mem_toFinset] at hw
        refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
        simp [mem_neighborFinset, hw.2]
    rw [hcard]
    exact h ⟨u, hu'⟩

/-- `Finset` specialization of `SimpleGraph.isEvenDegreeSet_iff_even_degree_induce`. -/
theorem isEvenDegreeSet_finset_iff_even_degree_induce
    (H : SimpleGraph V) [DecidableRel H.Adj] (U : Finset V) :
    H.IsEvenDegreeSet (U : Set V) ↔ ∀ u : U, Even ((H.induce (U : Set V)).degree u) :=
  isEvenDegreeSet_iff_even_degree_induce H (U : Set V)

/-- Graph isomorphisms preserve and reflect even-degree vertex subsets. -/
theorem Iso.isEvenDegreeSet_image_iff {H : SimpleGraph V} {H' : SimpleGraph W}
    (φ : H ≃g H') (U : Set V) :
    H'.IsEvenDegreeSet (φ '' U) ↔ H.IsEvenDegreeSet U := by
  rw [isEvenDegreeSet_iff, isEvenDegreeSet_iff]
  constructor
  · intro h v hv
    have himg : φ '' (H.neighborSet v ∩ U) = H'.neighborSet (φ v) ∩ (φ '' U) := by
      ext y
      constructor
      · rintro ⟨w, ⟨hadj, hw⟩, rfl⟩
        exact ⟨φ.map_adj_iff.mpr hadj, ⟨w, hw, rfl⟩⟩
      · rintro ⟨hadj, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨φ.map_adj_iff.mp hadj, hw⟩, rfl⟩
    obtain ⟨hfin, hev⟩ := h (φ v) ⟨v, hv, rfl⟩
    rw [← himg] at hfin hev
    refine ⟨(Set.finite_image_iff φ.injective.injOn).mp hfin, ?_⟩
    rwa [Set.ncard_image_of_injective _ φ.injective] at hev
  · intro h y hy
    obtain ⟨v, hv, rfl⟩ := hy
    have himg : φ '' (H.neighborSet v ∩ U) = H'.neighborSet (φ v) ∩ (φ '' U) := by
      ext z
      constructor
      · rintro ⟨w, ⟨hadj, hw⟩, rfl⟩
        exact ⟨φ.map_adj_iff.mpr hadj, ⟨w, hw, rfl⟩⟩
      · rintro ⟨hadj, ⟨w, hw, rfl⟩⟩
        exact ⟨w, ⟨φ.map_adj_iff.mp hadj, hw⟩, rfl⟩
    obtain ⟨hfin, hev⟩ := h v hv
    rw [← himg]
    refine ⟨hfin.image φ, ?_⟩
    rwa [Set.ncard_image_of_injective _ φ.injective]

end EvenDegreeSetAPI

/-! ### 2. Gallai's Even-Partition Theorem via Linear Algebra over `ZMod 2` -/

section GallaiEvenPartition

open Matrix

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isSymm_exists_mulVec_eq_of_forall_dotProduct_eq_zero
    {K V : Type*} [Field K] [Fintype V]
    {M : Matrix V V K} (hM : M.IsSymm) {d : V → K}
    (hd : ∀ x : V → K, M *ᵥ x = 0 → d ⬝ᵥ x = 0) :
    ∃ x : V → K, M *ᵥ x = d := by
  classical
  let e : (V → K) ≃ₗ[K] Module.Dual K (V → K) := dotProductEquiv K V
  have he_ann : e d ∈ (LinearMap.ker M.mulVecLin).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    exact hd x hx
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker M.mulVecLin] at he_ann
  obtain ⟨φ, hφ⟩ := he_ann
  refine ⟨e.symm φ, e.injective ?_⟩
  apply LinearMap.ext
  intro z
  have hdual : (M.mulVecLin.dualMap (e (e.symm φ))) z = (e d) z := by
    rw [LinearEquiv.apply_symm_apply, hφ]
  have hstep : (e (M *ᵥ e.symm φ)) z = (M.mulVecLin.dualMap (e (e.symm φ))) z := by
    change (M *ᵥ e.symm φ) ⬝ᵥ z = (e.symm φ) ⬝ᵥ (M *ᵥ z)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
  exact hstep.trans hdual

private lemma adjMatrix_zmodTwo_mulVec_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → ZMod 2) (v : V) :
    (H.adjMatrix (ZMod 2) *ᵥ x) v =
      (((Finset.univ.filter fun w : V ↦ x w = 1).filter (H.Adj v)).card : ZMod 2) := by
  classical
  rw [adjMatrix_mulVec_apply, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter,
    Finset.sum_filter]
  have hrewrite :
      ∑ u ∈ H.neighborFinset v, x u =
        ∑ u : V, if H.Adj v u then x u else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext u
    simp
  rw [hrewrite]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hadj : H.Adj v u <;> rcases zmodTwo_eq_zero_or_one (x u) with hx | hx <;>
    simp [hadj, hx]

private lemma adjMatrix_zmodTwo_dotProduct_mulVec_self {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → ZMod 2) :
    x ⬝ᵥ (H.adjMatrix (ZMod 2) *ᵥ x) = 0 := by
  classical
  let U : Finset V := Finset.univ.filter fun v ↦ x v = 1
  have hsum : x ⬝ᵥ (H.adjMatrix (ZMod 2) *ᵥ x) =
      ∑ v ∈ U, ((U.filter (H.Adj v)).card : ZMod 2) := by
    rw [dotProduct]
    have hsplit : ∑ v : V, x v * (H.adjMatrix (ZMod 2) *ᵥ x) v =
        ∑ v ∈ U, x v * (H.adjMatrix (ZMod 2) *ᵥ x) v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ x v = 1)]
      have hzero :
          ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ x v = 1),
            x v * (H.adjMatrix (ZMod 2) *ᵥ x) v = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finset.mem_filter] at hv
        rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
        · simp [h0]
        · exact absurd h1 hv.2
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [Finset.mem_filter] at hv
    rw [hv.2, one_mul, adjMatrix_zmodTwo_mulVec_apply]
  rw [hsum]
  have hdeg : ∑ v ∈ U, (U.filter (H.Adj v)).card = ∑ u : U, (H.induce (U : Set V)).degree u := by
    rw [← Finset.sum_coe_sort U]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw ↦ ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      simp only [mem_neighborFinset, induce_adj, hw'.2]
    · intro w₁ _ w₂ _ h
      exact congrArg Subtype.val h
    · intro ⟨w, hwU⟩ hw
      simp only [mem_neighborFinset, induce_adj] at hw
      exact ⟨w, Finset.mem_filter.mpr ⟨hwU, hw⟩, rfl⟩
  have hcast := congrArg (Nat.cast (R := ZMod 2))
    (hdeg.trans (H.induce (U : Set V)).sum_degrees_eq_twice_card_edges)
  rw [Nat.cast_sum, Nat.cast_mul, (by decide : ((2 : ℕ) : ZMod 2) = 0), zero_mul] at hcast
  exact hcast

/-- **Gallai's even-partition theorem** (complement form): every finite simple graph `H` admits
a vertex subset `U : Set V` such that both `U` and `Uᶜ` are even-degree sets of `H`. -/
theorem exists_isEvenDegreeSet_and_compl {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ U : Set V, H.IsEvenDegreeSet U ∧ H.IsEvenDegreeSet Uᶜ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let d : V → ZMod 2 := fun v ↦ (H.degree v : ZMod 2)
  let M : Matrix V V (ZMod 2) := H.adjMatrix (ZMod 2) + Matrix.diagonal d
  have hMsym : M.IsSymm := by
    change Mᵀ = M
    simp [M, Matrix.transpose_add, H.transpose_adjMatrix, Matrix.diagonal_transpose]
  have hd_orth : ∀ x : V → ZMod 2, M *ᵥ x = 0 → d ⬝ᵥ x = 0 := by
    intro x hx
    have hdot : x ⬝ᵥ (M *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    have hquad : x ⬝ᵥ (M *ᵥ x) = d ⬝ᵥ x := by
      simp only [M, Matrix.add_mulVec, dotProduct_add, adjMatrix_zmodTwo_dotProduct_mulVec_self,
        zero_add]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Matrix.mulVec_diagonal]
      rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
      · simp [h0]
      · simp [h1]
    exact hquad.symm.trans hdot
  obtain ⟨x, hx⟩ := isSymm_exists_mulVec_eq_of_forall_dotProduct_eq_zero hMsym hd_orth
  let U : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let W : Finset V := Uᶜ
  have hU_even : H.IsEvenDegreeSet (U : Set V) := by
    rw [isEvenDegreeSet_finset_iff]
    intro v hv
    have hxv : x v = 1 := (Finset.mem_filter.mp hv).2
    have hrow := congrFun hx v
    simp only [M, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hxv, mul_one,
      add_eq_right] at hrow
    rw [adjMatrix_zmodTwo_mulVec_apply, ZMod.natCast_eq_zero_iff] at hrow
    exact even_iff_two_dvd.mpr hrow
  have hW_even : H.IsEvenDegreeSet (W : Set V) := by
    rw [isEvenDegreeSet_finset_iff]
    intro v hv
    have hxv : x v = 0 := by
      have hvU : v ∉ U := (Finset.mem_compl.mp hv)
      rw [Finset.mem_filter] at hvU
      rcases zmodTwo_eq_zero_or_one (x v) with h0 | h1
      · exact h0
      · exact absurd ⟨Finset.mem_univ v, h1⟩ hvU
    have hrow := congrFun hx v
    simp only [M, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, hxv, mul_zero,
      add_zero] at hrow
    rw [adjMatrix_zmodTwo_mulVec_apply] at hrow
    change ((U.filter (H.Adj v)).card : ZMod 2) = d v at hrow
    have hsplit : (U.filter (H.Adj v)).card + (W.filter (H.Adj v)).card = H.degree v := by
      rw [← card_neighborFinset_eq_degree]
      have h1 : U.filter (H.Adj v) = (H.neighborFinset v).filter (· ∈ U) := by
        ext w; simp [and_comm]
      have h2 : W.filter (H.Adj v) = (H.neighborFinset v).filter (· ∉ U) := by
        ext w; simp [W, and_comm]
      rw [h1, h2, Finset.card_filter_add_card_filter_not]
    have hcast : ((U.filter (H.Adj v)).card : ZMod 2) +
        ((W.filter (H.Adj v)).card : ZMod 2) = d v := by
      simpa only [Nat.cast_add] using congrArg (Nat.cast (R := ZMod 2)) hsplit
    have hWzero : ((W.filter (H.Adj v)).card : ZMod 2) = 0 := by
      simpa [hrow] using hcast
    rw [ZMod.natCast_eq_zero_iff] at hWzero
    exact even_iff_two_dvd.mpr hWzero
  have hWc : (W : Set V) = (U : Set V)ᶜ := by
    ext v
    simp [W]
  exact ⟨(U : Set V), hU_even, hWc ▸ hW_even⟩

/-- **Gallai's even-partition theorem** (set-partition form): every finite simple graph `H`
admits a partition `V(H) = U ⊔ W` into two even-degree vertex subsets. -/
theorem exists_isEvenDegreeSet_partition {V : Type*} [Finite V] (H : SimpleGraph V) :
    ∃ U W : Set V, Disjoint U W ∧ U ∪ W = Set.univ ∧
      H.IsEvenDegreeSet U ∧ H.IsEvenDegreeSet W := by
  obtain ⟨U, hU, hUc⟩ := exists_isEvenDegreeSet_and_compl H
  exact ⟨U, Uᶜ, disjoint_compl_right, Set.union_compl_self U, hU, hUc⟩

/-- **Gallai's even-partition theorem** (`Finset` partition form): every `Fintype` simple graph
`H` admits a `Finset` bipartition `U ∪ W = Finset.univ` into even-degree vertex subsets. -/
theorem exists_isEvenDegreeSet_finset_partition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    ∃ U W : Finset V, Disjoint U W ∧ U ∪ W = Finset.univ ∧
      H.IsEvenDegreeSet (U : Set V) ∧ H.IsEvenDegreeSet (W : Set V) := by
  classical
  obtain ⟨U₀, W₀, hdisj, hunion, hU₀, hW₀⟩ := exists_isEvenDegreeSet_partition H
  refine ⟨U₀.toFinset, W₀.toFinset, ?_, ?_, ?_, ?_⟩
  · simpa [Finset.disjoint_coe] using hdisj
  · rw [← Finset.coe_inj, Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset, hunion,
      Finset.coe_univ]
  · simpa using hU₀
  · simpa using hW₀

/-- **Gallai's even-partition theorem** (induced-subgraph degree form): every `Fintype` simple
graph `H` admits a bipartition `U ∪ W = Finset.univ` such that all vertex degrees in both
`H.induce (U : Set V)` and `H.induce (W : Set V)` are even. -/
theorem exists_evenDegree_induce_partition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∃ U W : Finset V, Disjoint U W ∧ U ∪ W = Finset.univ ∧
      (∀ u : U, Even ((H.induce (U : Set V)).degree u)) ∧
      (∀ w : W, Even ((H.induce (W : Set V)).degree w)) := by
  obtain ⟨U, W, hdisj, hunion, hU, hW⟩ := exists_isEvenDegreeSet_finset_partition H
  exact ⟨U, W, hdisj, hunion,
    (isEvenDegreeSet_finset_iff_even_degree_induce H U).mp hU,
    (isEvenDegreeSet_finset_iff_even_degree_induce H W).mp hW⟩

end GallaiEvenPartition

/-! ### 3. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Negative witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `Set.univ` is not an even-degree
set, so nontrivial partitioning is required. -/
theorem not_isEvenDegreeSet_univ_top_fin_two :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsEvenDegreeSet Set.univ := by
  rw [isEvenDegreeSet_top_iff]
  push Not
  refine ⟨Set.univ_nonempty, fun _ ↦ ?_⟩
  simp

/-- Positive witness on `K₂` (`⊤ : SimpleGraph (Fin 2)`): `({0}, {1})` is an even-degree
bipartition of `K₂`. -/
theorem isEvenDegreeSet_partition_top_fin_two_witness :
    Disjoint ({0} : Set (Fin 2)) {1} ∧
      ({0} : Set (Fin 2)) ∪ {1} = Set.univ ∧
      (⊤ : SimpleGraph (Fin 2)).IsEvenDegreeSet {0} ∧
      (⊤ : SimpleGraph (Fin 2)).IsEvenDegreeSet {1} := by
  refine ⟨?_, ?_, isEvenDegreeSet_singleton _ 0, isEvenDegreeSet_singleton _ 1⟩
  · simp
  · ext x
    fin_cases x <;> simp

/-- Negative witness on `P₄` (`pathGraph 4`): `Set.univ` is not an even-degree set since the
endpoints `0` and `3` have degree `1`. -/
theorem not_isEvenDegreeSet_univ_pathGraph_four :
    ¬ (pathGraph 4).IsEvenDegreeSet Set.univ := by
  intro h
  have h0 := (isEvenDegreeSet_univ_iff_degree (pathGraph 4)).mp h 0
  have hdeg : (pathGraph 4).degree 0 = 1 := by decide
  rw [hdeg] at h0
  exact Nat.not_even_one h0

/-- Negative subset witness on `P₄` (`pathGraph 4`): the adjacent pair `{0, 1}` is not an
even-degree set. -/
theorem not_isEvenDegreeSet_pair_pathGraph_four :
    ¬ (pathGraph 4).IsEvenDegreeSet ({0, 1} : Set (Fin 4)) := by
  intro h
  have hfin : (pathGraph 4).IsEvenDegreeSet (({0, 1} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa [Finset.coe_insert, Finset.coe_singleton] using h
  have h0 := (isEvenDegreeSet_finset_iff (pathGraph 4) {0, 1}).mp hfin 0 (by decide)
  have hcard : (({0, 1} : Finset (Fin 4)).filter ((pathGraph 4).Adj 0)).card = 1 := by decide
  rw [hcard] at h0
  exact Nat.not_even_one h0

/-- Positive witness on `P₄` (`pathGraph 4`): `({0, 2}, {1, 3})` is an even-degree bipartition
of `P₄`. -/
theorem isEvenDegreeSet_partition_pathGraph_four_witness :
    Disjoint ({0, 2} : Set (Fin 4)) {1, 3} ∧
      ({0, 2} : Set (Fin 4)) ∪ {1, 3} = Set.univ ∧
      (pathGraph 4).IsEvenDegreeSet {0, 2} ∧
      (pathGraph 4).IsEvenDegreeSet {1, 3} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    fin_cases x <;> simp at hx1 hx2
  · ext x
    fin_cases x <;> simp
  · have h1 : (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) = {0, 2} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [← h1, isEvenDegreeSet_finset_iff]
    decide
  · have h2 : (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) = {1, 3} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [← h2, isEvenDegreeSet_finset_iff]
    decide

/-- Negative witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`): `Set.univ` has degree `3` at every
vertex, so it is not an even-degree set. -/
theorem not_isEvenDegreeSet_univ_top_fin_four :
    ¬ (⊤ : SimpleGraph (Fin 4)).IsEvenDegreeSet Set.univ := by
  rw [isEvenDegreeSet_top_iff]
  push Not
  refine ⟨Set.univ_nonempty, fun _ ↦ ?_⟩
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- Positive asymmetric `(3, 1)` witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`):
`({0, 1, 2}, {3})` is an even-degree bipartition into a triangle `K₃` and a singleton `K₁`. -/
theorem isEvenDegreeSet_partition_top_fin_four_witness :
    Disjoint ({0, 1, 2} : Set (Fin 4)) {3} ∧
      ({0, 1, 2} : Set (Fin 4)) ∪ {3} = Set.univ ∧
      (⊤ : SimpleGraph (Fin 4)).IsEvenDegreeSet {0, 1, 2} ∧
      (⊤ : SimpleGraph (Fin 4)).IsEvenDegreeSet {3} := by
  refine ⟨?_, ?_, ?_, isEvenDegreeSet_singleton _ 3⟩
  · rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    fin_cases x <;> simp at hx1 hx2
  · ext x
    fin_cases x <;> simp
  · have h1 : (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) = {0, 1, 2} := by
      simp [Finset.coe_insert, Finset.coe_singleton]
    rw [← h1, isEvenDegreeSet_finset_iff]
    decide

end Witnesses

end SimpleGraph
