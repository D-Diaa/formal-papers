module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Optimization.Control.StructuralControllability.Basic

import Mathlib.Algebra.Polynomial.UnitTrinomial
import Mathlib.LinearAlgebra.Matrix.Basis
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Hosoe's Generic Dimension Formula and Fixed Nodes on Acyclic Digraphs

This module develops input-rooted directed stems, vertex-disjoint stem packings, the stem-forest
subdigraph realization, Hosoe's combinatorial generic controllability dimension theorem on finite
acyclic digraphs, the resulting combinatorial fixed-node criterion, and a concrete four-vertex
loopless cyclic counterexample demonstrating sharpness of acyclicity, building on
`PaperLib.Combinatorics.Digraph.Acyclic`,
`PaperLib.Combinatorics.Digraph.DirectedPathCycle`, and
`PaperLib.Optimization.Control.StructuralControllability.Basic`:

1. **Stems, vertex-disjoint stem packings, and `maxStemCover`**:
   `PaperLib.Digraph.IsStem`, `PaperLib.Digraph.IsDisjointStemPacking`,
   `PaperLib.Digraph.stemPackingVertices`, exact covered cardinality
   `PaperLib.Digraph.IsDisjointStemPacking.card_stemPackingVertices_eq_sum_length`, stem-count
   bound `#S ≤ #L`, and maximum stem-cover cardinality `PaperLib.Digraph.maxStemCover` with
   explicit `Nonempty` and `BddAbove` guards, attainment, monotonicity, and `#L ≤ maxStemCover D L`.
2. **Stem-forest realizations, universal lower bound, and Hosoe's theorem on DAGs**:
   `PaperLib.Digraph.stemPackingDigraph`, exact controllability subspace and rank identities for
   its `0`-`1` indicator matrix over arbitrary fields, the universal lower bound
   `PaperLib.Digraph.maxStemCover_le_genericControllabilityRank` on all finite digraphs over
   infinite fields, the acyclic upper bound
   `PaperLib.Digraph.IsAcyclic.controllabilityRank_le_maxStemCover`
   over arbitrary fields via Kalman block adaptation and polynomial minor expansion, and Hosoe's
   identity `PaperLib.Digraph.IsAcyclic.genericControllabilityRank_eq_maxStemCover` on finite
   acyclic digraphs over infinite fields.
3. **Combinatorial fixed-node criterion on finite acyclic digraphs**:
   `PaperLib.Digraph.IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq`, infinite-field invariance
   `PaperLib.Digraph.IsAcyclic.isFixedNode_iff_isFixedNode`, strict stem-cover increase outside
   maximum packings, and `PaperLib.Digraph.IsAcyclic.not_isFixedNode_of_notMem_stemPackingVertices`.
4. **Loopless cyclic sharpness counterexample**:
   the `4`-vertex loopless cyclic digraph `PaperLib.Digraph.cyclicBudFinFour`
   (`0 → 1`, `0 → 2`, `2 ↔ 3`) with single leader `{0}`, satisfying `maxStemCover = 3` and
   `genericControllabilityRank = 4` over every field `K`.

## Main declarations

- `PaperLib.Digraph.IsStem`, `PaperLib.Digraph.IsDisjointStemPacking`,
  `PaperLib.Digraph.stemPackingVertices`,
  `PaperLib.Digraph.IsDisjointStemPacking.card_stemPackingVertices_eq_sum_length`,
  `PaperLib.Digraph.maxStemCover`
- `PaperLib.Digraph.stemPackingDigraph`,
`PaperLib.Digraph.IsDisjointStemPacking.controllabilitySubspace_stemPackingDigraph_indicatorMatrix`,
  `PaperLib.Digraph.IsDisjointStemPacking.controllabilityRank_stemPackingDigraph_indicatorMatrix`,
  `PaperLib.Digraph.maxStemCover_le_genericControllabilityRank`
- `PaperLib.Digraph.IsAcyclic.controllabilityRank_le_maxStemCover_of_influenceDigraph_le`,
  `PaperLib.Digraph.IsAcyclic.controllabilityRank_le_maxStemCover`,
  `PaperLib.Digraph.IsAcyclic.genericControllabilityRank_le_maxStemCover`,
  `PaperLib.Digraph.IsAcyclic.genericControllabilityRank_eq_maxStemCover`
- `PaperLib.Digraph.IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq`,
  `PaperLib.Digraph.IsAcyclic.isFixedNode_iff_isFixedNode`,
  `PaperLib.Digraph.maxStemCover_add_one_le_insert_of_notMem_stemPackingVertices`,
  `PaperLib.Digraph.IsAcyclic.not_isFixedNode_of_notMem_stemPackingVertices`,
  `PaperLib.Digraph.IsAcyclic.mem_stemPackingVertices_of_isFixedNode`
- `PaperLib.Digraph.cyclicBudFinFour`, `PaperLib.Digraph.cyclicBudFinFour_maxStemCover`,
  `PaperLib.Digraph.cyclicBudFinFour_genericControllabilityRank`,
  `PaperLib.Digraph.cyclicBudFinFour_maxStemCover_lt_genericControllabilityRank`

## References

- S. Hosoe, *Determination of generic dimensions of controllable subspaces and its application*,
  IEEE Transactions on Automatic Control 25 (1980), no. 6, 1192–1196,
  `doi:10.1109/tac.1980.1102521`.
- C.-T. Lin, *Structural controllability*, IEEE Transactions on Automatic Control 19 (1974),
  no. 3, 201–208, `doi:10.1109/tac.1974.1100557`.
- C. Commault and J.-M. Dion, *A graph-theoretic approach to the characterization of fixed
  controllable nodes in structured systems*, IEEE Transactions on Automatic Control 62 (2017),
  no. 4, 1749–1760, `doi:10.1109/tac.2016.2584184`.
- K. Murota, *Matrices and Matroids for Systems Analysis*, Algorithms and Combinatorics, vol. 20,
  Springer, Berlin, Heidelberg, 2009, `doi:10.1007/978-3-642-03994-2`.
- J. Oxley, *Matroid Theory*, 2nd ed., Oxford University Press, 2011,
  `doi:10.1093/acprof:oso/9780198566946.001.0001`.
-/

public section

open Finset
open scoped Matrix Polynomial

namespace PaperLib.Digraph

/-! ### Section 1: Stems, Disjoint Stem Packings, and `maxStemCover` -/

section StemsAndPackings
variable {V : Type*}

/-- A vertex list `P : List V` is an `L`-stem in `D` if it is a directed path in `D` whose initial
vertex belongs to the leader set `L`. -/
@[expose] def IsStem (D : Digraph V) (L : Finset V) (P : List V) : Prop :=
  D.IsDirectedPath P ∧ ∃ ℓ ∈ L, P.head? = some ℓ
/-- Definitional unfolding of `PaperLib.Digraph.IsStem`. -/
theorem isStem_def (D : Digraph V) (L : Finset V) (P : List V) :
    IsStem D L P = (D.IsDirectedPath P ∧ ∃ ℓ ∈ L, P.head? = some ℓ) := rfl
/-- Characterization of `PaperLib.Digraph.IsStem`. -/
@[grind =] theorem isStem_iff {D : Digraph V} {L : Finset V} {P : List V} :
    IsStem D L P ↔ D.IsDirectedPath P ∧ ∃ ℓ ∈ L, P.head? = some ℓ := Iff.rfl
/-- Every `L`-stem in `D` is a directed path in `D`. -/
theorem IsStem.isDirectedPath {D : Digraph V} {L : Finset V} {P : List V} (h : IsStem D L P) :
    D.IsDirectedPath P := h.1
/-- Extract the leader origin witness `∃ ℓ ∈ L, P.head? = some ℓ` of an `L`-stem. -/
theorem IsStem.exists_head?_mem {D : Digraph V} {L : Finset V} {P : List V} (h : IsStem D L P) :
    ∃ ℓ ∈ L, P.head? = some ℓ := h.2
/-- The head vertex `P.head h.isDirectedPath.ne_nil` of an `L`-stem `P` belongs to `L`. -/
theorem IsStem.head_mem {D : Digraph V} {L : Finset V} {P : List V} (h : IsStem D L P) :
    P.head h.isDirectedPath.ne_nil ∈ L := by
  obtain ⟨ℓ, hℓ, hhead⟩ := h.2
  have hEq : P.head h.isDirectedPath.ne_nil = ℓ := by
    simpa [List.head?_eq_some_head h.isDirectedPath.ne_nil] using hhead
  exact hEq ▸ hℓ
/-- The empty list is never an `L`-stem. -/
theorem not_isStem_nil (D : Digraph V) (L : Finset V) : ¬ IsStem D L [] :=
  fun h ↦ h.isDirectedPath.ne_nil rfl
/-- No list is a stem starting in the empty leader set `∅`. -/
theorem not_isStem_empty_left (D : Digraph V) (P : List V) : ¬ IsStem D ∅ P := by
  rintro ⟨-, ℓ, hℓ, -⟩; exact notMem_empty ℓ hℓ
/-- A singleton vertex list `[v]` is an `L`-stem in `D` if and only if `v ∈ L`. -/
theorem isStem_singleton_iff {D : Digraph V} {L : Finset V} {v : V} :
    IsStem D L [v] ↔ v ∈ L := by
  rw [isStem_iff]
  refine ⟨?_, fun hv ↦ ⟨D.isDirectedPath_singleton v, v, hv, rfl⟩⟩
  rintro ⟨-, ℓ, hℓ, hEq⟩; exact (Option.some.inj hEq).symm ▸ hℓ
/-- For every leader `v ∈ L`, the singleton list `[v]` is an `L`-stem in `D`. -/
theorem isStem_singleton_of_mem (D : Digraph V) {L : Finset V} {v : V} (hv : v ∈ L) :
    IsStem D L [v] := isStem_singleton_iff.mpr hv
/-- Enlarging the leader set `L` preserves `PaperLib.Digraph.IsStem`. -/
theorem IsStem.mono_left {D : Digraph V} {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂) {P : List V}
    (h : IsStem D L₁ P) : IsStem D L₂ P :=
  let ⟨ℓ, hℓ, hhead⟩ := h.2; ⟨h.1, ℓ, hL hℓ, hhead⟩
/-- Enlarging the digraph `D` preserves `PaperLib.Digraph.IsStem`. -/
theorem IsStem.mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {L : Finset V} {P : List V}
    (h : IsStem D₁ L P) : IsStem D₂ L P := ⟨h.1.mono hle, h.2⟩

/-- Equivalence between `PaperLib.Digraph.IsStem` and existence of endpoints `ℓ ∈ L` and `v : V`
with `D.IsDirectedPathFromTo P ℓ v`. -/
theorem isStem_iff_exists_isDirectedPathFromTo {D : Digraph V} {L : Finset V} {P : List V} :
    IsStem D L P ↔ ∃ ℓ ∈ L, ∃ v : V, D.IsDirectedPathFromTo P ℓ v := by
  rw [isStem_iff]
  refine ⟨fun ⟨hP, ℓ, hℓ, hhead⟩ ↦ ⟨ℓ, hℓ, P.getLast hP.ne_nil,
      Digraph.isDirectedPathFromTo_iff.mpr
        ⟨hP, hhead, List.getLast?_eq_some_getLast hP.ne_nil⟩⟩,
    fun ⟨ℓ, hℓ, _, hP⟩ ↦ ⟨hP.isDirectedPath, ℓ, hℓ, hP.head?_eq⟩⟩

/-- A finite collection `S : Finset (List V)` is a vertex-disjoint `L`-stem packing in `D` if
every `P ∈ S` is an `L`-stem in `D` and distinct stems in `S` are vertex-disjoint. -/
@[expose] def IsDisjointStemPacking (D : Digraph V) (L : Finset V) (S : Finset (List V)) : Prop :=
  (∀ P ∈ S, IsStem D L P) ∧ (S : Set (List V)).Pairwise List.Disjoint
/-- Definitional unfolding of `PaperLib.Digraph.IsDisjointStemPacking`. -/
theorem isDisjointStemPacking_def (D : Digraph V) (L : Finset V) (S : Finset (List V)) :
    IsDisjointStemPacking D L S =
      ((∀ P ∈ S, IsStem D L P) ∧ (S : Set (List V)).Pairwise List.Disjoint) := rfl
/-- Characterization of `PaperLib.Digraph.IsDisjointStemPacking`. -/
@[grind =] theorem isDisjointStemPacking_iff {D : Digraph V} {L : Finset V}
    {S : Finset (List V)} :
    IsDisjointStemPacking D L S ↔
      (∀ P ∈ S, IsStem D L P) ∧ (S : Set (List V)).Pairwise List.Disjoint := Iff.rfl
/-- Every member of a disjoint `L`-stem packing is an `L`-stem in `D`. -/
theorem IsDisjointStemPacking.isStem {D : Digraph V} {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) {P : List V} (hP : P ∈ S) : IsStem D L P := hS.1 P hP
/-- Distinct members of a disjoint `L`-stem packing are vertex-disjoint lists. -/
theorem IsDisjointStemPacking.pairwise_disjoint {D : Digraph V} {L : Finset V}
    {S : Finset (List V)} (hS : IsDisjointStemPacking D L S) :
    (S : Set (List V)).Pairwise List.Disjoint := hS.2
/-- The empty stem family `∅` is a vertex-disjoint `L`-stem packing in `D`. -/
theorem isDisjointStemPacking_empty (D : Digraph V) (L : Finset V) :
    IsDisjointStemPacking D L ∅ := ⟨fun _ hP ↦ (notMem_empty _ hP).elim, by simp⟩
/-- A singleton family `{P}` is a disjoint `L`-stem packing if and only if `P` is an `L`-stem. -/
theorem isDisjointStemPacking_singleton_iff {D : Digraph V} {L : Finset V} {P : List V} :
    IsDisjointStemPacking D L {P} ↔ IsStem D L P := by
  rw [isDisjointStemPacking_iff]
  exact ⟨fun h ↦ h.1 P (mem_singleton_self P),
    fun h ↦ ⟨fun _ hQ ↦ mem_singleton.mp hQ ▸ h, by simp⟩⟩
/-- Restricting a disjoint `L`-stem packing to a subset preserves `IsDisjointStemPacking`. -/
theorem IsDisjointStemPacking.subset {D : Digraph V} {L : Finset V} {S₁ S₂ : Finset (List V)}
    (hsub : S₁ ⊆ S₂) (hS : IsDisjointStemPacking D L S₂) : IsDisjointStemPacking D L S₁ :=
  ⟨fun P hP ↦ hS.1 P (hsub hP), hS.2.mono (Finset.coe_subset.mpr hsub)⟩
/-- Enlarging the leader set `L` preserves `IsDisjointStemPacking`. -/
theorem IsDisjointStemPacking.mono_left {D : Digraph V} {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂)
    {S : Finset (List V)} (hS : IsDisjointStemPacking D L₁ S) : IsDisjointStemPacking D L₂ S :=
  ⟨fun P hP ↦ (hS.1 P hP).mono_left hL, hS.2⟩
/-- Enlarging the digraph `D` preserves `IsDisjointStemPacking`. -/
theorem IsDisjointStemPacking.mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {L : Finset V}
    {S : Finset (List V)} (hS : IsDisjointStemPacking D₁ L S) : IsDisjointStemPacking D₂ L S :=
  ⟨fun P hP ↦ (hS.1 P hP).mono_digraph hle, hS.2⟩

/-- Every disjoint `L`-stem packing `S` contains at most `#L` stems, because stem origins inject
`S` into `L`. -/
theorem IsDisjointStemPacking.card_le {D : Digraph V} {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) : #S ≤ #L := by
  let f : S → L := fun P ↦
    ⟨P.1.head (hS.isStem P.2).isDirectedPath.ne_nil, (hS.isStem P.2).head_mem⟩
  have hinj : Function.Injective f := fun P₁ P₂ hEq ↦ by
    by_contra hne
    have hne' : P₁.1 ≠ P₂.1 := Subtype.coe_ne_coe.mpr hne
    have hm₁ : P₁.1.head (hS.isStem P₁.2).isDirectedPath.ne_nil ∈ P₁.1 := List.head_mem _
    have hm₂ : P₂.1.head (hS.isStem P₂.2).isDirectedPath.ne_nil ∈ P₂.1 := List.head_mem _
    exact hS.2 P₁.2 P₂.2 hne' hm₁ (Subtype.mk.inj hEq ▸ hm₂)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- The finite set of vertices covered by a stem family `S : Finset (List V)`. -/
@[expose] def stemPackingVertices [DecidableEq V] (S : Finset (List V)) : Finset V :=
  S.biUnion List.toFinset
/-- Definitional unfolding of `PaperLib.Digraph.stemPackingVertices`. -/
theorem stemPackingVertices_def [DecidableEq V] (S : Finset (List V)) :
    stemPackingVertices S = S.biUnion List.toFinset := rfl
/-- Membership characterization for `PaperLib.Digraph.stemPackingVertices`. -/
@[grind =] theorem mem_stemPackingVertices_iff [DecidableEq V] {S : Finset (List V)}
    {v : V} : v ∈ stemPackingVertices S ↔ ∃ P ∈ S, v ∈ P := by simp [stemPackingVertices]
/-- The empty stem family covers `∅`. -/
@[simp] theorem stemPackingVertices_empty [DecidableEq V] :
    stemPackingVertices (∅ : Finset (List V)) = ∅ := rfl
/-- A singleton stem family `{P}` covers `P.toFinset`. -/
@[simp] theorem stemPackingVertices_singleton [DecidableEq V] (P : List V) :
    stemPackingVertices {P} = P.toFinset := by ext v; simp [mem_stemPackingVertices_iff]
/-- Inserting `P` into `S` unions `P.toFinset` with `stemPackingVertices S`. -/
@[simp] theorem stemPackingVertices_insert [DecidableEq V] (P : List V) (S : Finset (List V)) :
    stemPackingVertices (insert P S) = P.toFinset ∪ stemPackingVertices S := by
  ext v; simp [mem_stemPackingVertices_iff]
/-- Monotonicity of `stemPackingVertices` with respect to stem-family inclusion. -/
theorem stemPackingVertices_mono [DecidableEq V] {S₁ S₂ : Finset (List V)} (h : S₁ ⊆ S₂) :
    stemPackingVertices S₁ ⊆ stemPackingVertices S₂ := fun _ hv ↦ by
  obtain ⟨P, hP, hvP⟩ := mem_stemPackingVertices_iff.mp hv
  exact mem_stemPackingVertices_iff.mpr ⟨P, h hP, hvP⟩

/-- For any vertex-disjoint `L`-stem packing `S`, the number of covered vertices equals the sum of
the lengths of the stems in `S`. -/
theorem IsDisjointStemPacking.card_stemPackingVertices_eq_sum_length [DecidableEq V]
    {D : Digraph V} {L : Finset V} {S : Finset (List V)} (hS : IsDisjointStemPacking D L S) :
    #(stemPackingVertices S) = ∑ P ∈ S, P.length := by
  rw [stemPackingVertices_def, card_biUnion]
  · exact sum_congr rfl fun P hP ↦ List.toFinset_card_of_nodup (hS.isStem hP).isDirectedPath.nodup
  · exact fun _ hP₁ _ hP₂ hne ↦ List.disjoint_toFinset_iff_disjoint.mpr (hS.2 hP₁ hP₂ hne)

private lemma stemPackingVertices_congr_decidableEq (inst₁ inst₂ : DecidableEq V)
    (S : Finset (List V)) :
    @stemPackingVertices V inst₁ S = @stemPackingVertices V inst₂ S := by
  ext v; simp only [@mem_stemPackingVertices_iff V inst₁, @mem_stemPackingVertices_iff V inst₂]

/-- The maximum number `ν(D, L)` of vertices covered by a vertex-disjoint `L`-stem packing in `D`.
-/
noncomputable def maxStemCover (D : Digraph V) (L : Finset V) : ℕ := by
  classical
  exact sSup {n : ℕ | ∃ S : Finset (List V),
    IsDisjointStemPacking D L S ∧ #(stemPackingVertices S) = n}

/-- Characterization of `PaperLib.Digraph.maxStemCover` over any `DecidableEq V` instance. -/
theorem maxStemCover_def [DecidableEq V] (D : Digraph V) (L : Finset V) :
    maxStemCover D L = sSup {n : ℕ | ∃ S : Finset (List V),
      IsDisjointStemPacking D L S ∧ #(stemPackingVertices S) = n} := by
  dsimp [maxStemCover]
  congr 1; ext n; refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  rw [stemPackingVertices_congr_decidableEq]

/-- The set of covered vertex counts of disjoint `L`-stem packings in `D` is nonempty (`0` is
attained by `∅`). -/
theorem nonempty_setOf_isDisjointStemPacking_card [DecidableEq V] (D : Digraph V)
    (L : Finset V) :
    {n : ℕ | ∃ S : Finset (List V),
      IsDisjointStemPacking D L S ∧ #(stemPackingVertices S) = n}.Nonempty :=
  ⟨0, ∅, isDisjointStemPacking_empty D L, by simp⟩

/-- On a finite vertex type `V`, the set of covered vertex counts of disjoint `L`-stem packings in
`D` is bounded above. -/
theorem bddAbove_setOf_isDisjointStemPacking_card [Finite V] [DecidableEq V] (D : Digraph V)
    (L : Finset V) :
    BddAbove {n : ℕ | ∃ S : Finset (List V),
      IsDisjointStemPacking D L S ∧ #(stemPackingVertices S) = n} := by
  cases nonempty_fintype V
  exact ⟨Fintype.card V, by rintro _ ⟨S, -, rfl⟩; exact card_le_univ (stemPackingVertices S)⟩

/-- Every disjoint `L`-stem packing on a finite digraph covers at most `maxStemCover D L`
vertices. -/
theorem card_stemPackingVertices_le_maxStemCover [Finite V] [DecidableEq V] {D : Digraph V}
    {L : Finset V} {S : Finset (List V)} (hS : IsDisjointStemPacking D L S) :
    #(stemPackingVertices S) ≤ maxStemCover D L := by
  rw [maxStemCover_def]
  exact le_csSup (bddAbove_setOf_isDisjointStemPacking_card D L) ⟨S, hS, rfl⟩
/-- Attainment of `PaperLib.Digraph.maxStemCover`: on a finite digraph, there exists a
vertex-disjoint `L`-stem packing covering `maxStemCover D L` vertices. -/
theorem exists_isDisjointStemPacking_card_eq [Finite V] [DecidableEq V] (D : Digraph V)
    (L : Finset V) :
    ∃ S : Finset (List V),
      IsDisjointStemPacking D L S ∧ #(stemPackingVertices S) = maxStemCover D L := by
  rw [maxStemCover_def]
  exact Nat.sSup_mem (nonempty_setOf_isDisjointStemPacking_card D L)
    (bddAbove_setOf_isDisjointStemPacking_card D L)
/-- Upper-bound characterization of `maxStemCover D L` on a finite vertex type. -/
theorem maxStemCover_le_iff [Finite V] [DecidableEq V] {D : Digraph V} {L : Finset V} {m : ℕ} :
    maxStemCover D L ≤ m ↔
      ∀ S : Finset (List V), IsDisjointStemPacking D L S → #(stemPackingVertices S) ≤ m := by
  rw [maxStemCover_def, csSup_le_iff (bddAbove_setOf_isDisjointStemPacking_card D L)
    (nonempty_setOf_isDisjointStemPacking_card D L)]
  refine ⟨fun h S hS ↦ h #(stemPackingVertices S) ⟨S, hS, rfl⟩, ?_⟩
  rintro h _ ⟨S, hS, rfl⟩; exact h S hS
/-- On a finite vertex type `V`, `maxStemCover D L ≤ Fintype.card V`. -/
theorem maxStemCover_le_card [Fintype V] (D : Digraph V) (L : Finset V) :
    maxStemCover D L ≤ Fintype.card V := by
  classical exact maxStemCover_le_iff.mpr fun S _ ↦ card_le_univ (stemPackingVertices S)
/-- With an empty leader set, `maxStemCover D ∅ = 0`. -/
@[simp] theorem maxStemCover_empty (D : Digraph V) : maxStemCover D ∅ = 0 := by
  classical
  rw [maxStemCover_def]
  have hset : {n : ℕ | ∃ S : Finset (List V),
      IsDisjointStemPacking D ∅ S ∧ #(stemPackingVertices S) = n} = {0} := by
    ext n; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨S, hS, hn⟩ ↦ ?_, fun h ↦ ⟨∅, isDisjointStemPacking_empty D ∅, by simp [h]⟩⟩
    have hSemp : S = ∅ := eq_empty_iff_forall_notMem.mpr fun P hP ↦
      not_isStem_empty_left D P (hS.isStem hP)
    simpa [hSemp] using hn.symm
  rw [hset, csSup_singleton]
/-- Monotonicity of `maxStemCover D L` in the leader set `L` on a finite vertex type. -/
theorem maxStemCover_mono_left [Finite V] (D : Digraph V) {L₁ L₂ : Finset V} (hL : L₁ ⊆ L₂) :
    maxStemCover D L₁ ≤ maxStemCover D L₂ := by
  classical
  exact maxStemCover_le_iff.mpr fun _ hS ↦
    card_stemPackingVertices_le_maxStemCover (hS.mono_left hL)
/-- Monotonicity of `maxStemCover D L` with respect to spanning subdigraph inclusion on a finite
vertex type. -/
theorem maxStemCover_mono_digraph [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (L : Finset V) :
    maxStemCover D₁ L ≤ maxStemCover D₂ L := by
  classical
  exact maxStemCover_le_iff.mpr fun _ hS ↦
    card_stemPackingVertices_le_maxStemCover (hS.mono_digraph hle)
/-- Every finite digraph satisfies `#L ≤ maxStemCover D L`, witnessed by the singleton stem family
`{[ℓ] | ℓ ∈ L}`. -/
theorem card_le_maxStemCover [Finite V] (D : Digraph V) (L : Finset V) :
    #L ≤ maxStemCover D L := by
  classical
  let S : Finset (List V) := L.image fun ℓ ↦ [ℓ]
  have hS : IsDisjointStemPacking D L S := by
    refine ⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hne ↦ ?_⟩
    · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.mp hP; exact isStem_singleton_of_mem D hℓ
    · obtain ⟨ℓ₁, -, rfl⟩ := mem_image.mp hP₁
      obtain ⟨ℓ₂, -, rfl⟩ := mem_image.mp hP₂
      intro x hx₁ hx₂; rw [List.mem_singleton] at hx₁ hx₂
      exact hne (congrArg (fun z ↦ [z]) (hx₁.symm.trans hx₂))
  have hcov : stemPackingVertices S = L := by
    ext v; simp only [mem_stemPackingVertices_iff, S, mem_image, exists_exists_and_eq_and,
      List.mem_singleton]
    exact ⟨fun ⟨_, hℓ, hv⟩ ↦ hv ▸ hℓ, fun hv ↦ ⟨v, hv, rfl⟩⟩
  exact le_of_eq_of_le (congrArg card hcov.symm) (card_stemPackingVertices_le_maxStemCover hS)

end StemsAndPackings

/-! ### Section 2: Stem-Forest Realizations, Lower Bound, and Hosoe's Theorem on DAGs -/

section StemForestLowerBound
variable {V : Type*}

/-- The spanning stem-forest subdigraph induced by `S : Finset (List V)`, having an arc `u → v`
precisely when `u = P[k]` and `v = P[k + 1]` for some `P ∈ S` and `k + 1 < P.length`. -/
@[expose] def stemPackingDigraph (S : Finset (List V)) : Digraph V where
  Adj u v := ∃ P ∈ S, ∃ (k : ℕ) (hk : k + 1 < P.length), P[k] = u ∧ P[k + 1] = v
/-- Definitional unfolding of `PaperLib.Digraph.stemPackingDigraph`. -/
theorem stemPackingDigraph_def (S : Finset (List V)) :
    stemPackingDigraph S =
      ⟨fun u v ↦ ∃ P ∈ S, ∃ (k : ℕ) (hk : k + 1 < P.length), P[k] = u ∧ P[k + 1] = v⟩ := rfl
/-- Adjacency characterization for `PaperLib.Digraph.stemPackingDigraph`. -/
@[simp, grind =] theorem stemPackingDigraph_adj (S : Finset (List V)) (u v : V) :
    (stemPackingDigraph S).Adj u v ↔
      ∃ P ∈ S, ∃ (k : ℕ) (hk : k + 1 < P.length), P[k] = u ∧ P[k + 1] = v := Iff.rfl
/-- For any disjoint `L`-stem packing `S` in `D`, `stemPackingDigraph S ≤ D`. -/
theorem IsDisjointStemPacking.stemPackingDigraph_le {D : Digraph V} {L : Finset V}
    {S : Finset (List V)} (hS : IsDisjointStemPacking D L S) : stemPackingDigraph S ≤ D := by
  rintro u v ⟨P, hP, k, hk, rfl, rfl⟩
  exact List.isChain_iff_getElem.mp (hS.isStem hP).isDirectedPath.isChain k hk

private lemma IsDisjointStemPacking.stemPackingDigraph_adj_unique {D : Digraph V} {L : Finset V}
    {S : Finset (List V)} (hS : IsDisjointStemPacking D L S) {P : List V} (hP : P ∈ S)
    {k : ℕ} (hk : k < P.length) {w : V} :
    (stemPackingDigraph S).Adj P[k] w ↔ ∃ hk1 : k + 1 < P.length, P[k + 1] = w := by
  constructor
  · rintro ⟨Q, hQ, j, hj, hju, hjw⟩
    have hPQ : Q = P := by
      by_contra hne
      exact hS.2 hQ hP hne (hju ▸ List.getElem_mem (Nat.lt_of_succ_lt hj)) (List.getElem_mem hk)
    subst hPQ
    have hjk : j = k := by
      have hinj := List.nodup_iff_injective_getElem.mp (hS.isStem hP).isDirectedPath.nodup
      have hfin : (⟨j, Nat.lt_of_succ_lt hj⟩ : Fin Q.length) = ⟨k, hk⟩ := hinj hju
      exact Fin.mk.inj hfin
    subst hjk
    exact ⟨hj, hjw⟩
  · rintro ⟨hk1, rfl⟩
    exact ⟨P, hP, k, hk1, rfl, rfl⟩

private lemma mulVec_single_one_apply [Fintype V] [DecidableEq V] {R : Type*} [CommRing R]
    (M : Matrix V V R) (u w : V) : (M *ᵥ Pi.single u (1 : R)) w = M w u := by
  simp [Matrix.mulVec_single]

private lemma IsDisjointStemPacking.indicatorMatrix_mulVec_single_step [Fintype V] [DecidableEq V]
    {D : Digraph V} {L : Finset V} {S : Finset (List V)} (hS : IsDisjointStemPacking D L S)
    (R : Type*) [CommRing R] {P : List V} (hP : P ∈ S) {k : ℕ} (hk1 : k + 1 < P.length) :
    indicatorMatrix (stemPackingDigraph S) R *ᵥ Pi.single P[k] (1 : R) =
      Pi.single P[k + 1] (1 : R) := by
  have hk : k < P.length := Nat.lt_of_succ_lt hk1
  ext w
  rw [mulVec_single_one_apply]
  by_cases hw : w = P[k + 1]
  · subst hw
    rw [indicatorMatrix_apply_of_adj (stemPackingDigraph S) R
      ((hS.stemPackingDigraph_adj_unique hP hk).mpr ⟨hk1, rfl⟩), Pi.single_eq_same]
  · have hnot : ¬ (stemPackingDigraph S).Adj P[k] w := by
      rw [hS.stemPackingDigraph_adj_unique hP hk]
      rintro ⟨_, hEq⟩
      exact hw hEq.symm
    rw [indicatorMatrix_apply_of_not_adj (stemPackingDigraph S) R hnot, Pi.single_eq_of_ne hw]

private lemma IsDisjointStemPacking.indicatorMatrix_mulVec_single_last [Fintype V] [DecidableEq V]
    {D : Digraph V} {L : Finset V} {S : Finset (List V)} (hS : IsDisjointStemPacking D L S)
    (R : Type*) [CommRing R] {P : List V} (hP : P ∈ S) {k : ℕ} (hk : k < P.length)
    (hlast : ¬ k + 1 < P.length) :
    indicatorMatrix (stemPackingDigraph S) R *ᵥ Pi.single P[k] (1 : R) = 0 := by
  ext w
  rw [mulVec_single_one_apply, Pi.zero_apply]
  refine indicatorMatrix_apply_of_not_adj (stemPackingDigraph S) R ?_
  rw [hS.stemPackingDigraph_adj_unique hP hk]
  rintro ⟨hk1, -⟩
  exact hlast hk1

private lemma indicatorMatrix_stemPackingDigraph_mulVec_single_of_notMem [Fintype V]
    [DecidableEq V] (S : Finset (List V)) (R : Type*) [CommRing R] {u : V}
    (hu : u ∉ stemPackingVertices S) :
    indicatorMatrix (stemPackingDigraph S) R *ᵥ Pi.single u (1 : R) = 0 := by
  ext w
  rw [mulVec_single_one_apply, Pi.zero_apply]
  refine indicatorMatrix_apply_of_not_adj (stemPackingDigraph S) R ?_
  rintro ⟨P, hP, k, hk, rfl, -⟩
  exact hu (mem_stemPackingVertices_iff.mpr ⟨P, hP, List.getElem_mem (Nat.lt_of_succ_lt hk)⟩)

/-- **0-1 stem-forest controllability subspace identity.** Over any commutative ring `R`, for any
vertex-disjoint `L`-stem packing `S` in `D`, the Kalman controllability subspace of
`(indicatorMatrix (stemPackingDigraph S) R, leaderInputMatrix R L)` is the `R`-span of the
standard coordinate vectors on `stemPackingVertices S ∪ L`. -/
theorem IsDisjointStemPacking.controllabilitySubspace_stemPackingDigraph_indicatorMatrix
    [Fintype V] [DecidableEq V] {D : Digraph V} {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) (R : Type*) [CommRing R] :
    Matrix.controllabilitySubspace (indicatorMatrix (stemPackingDigraph S) R)
        (leaderInputMatrix R L) =
      Submodule.span R ((fun v : V ↦ Pi.single v (1 : R)) ''
        ((stemPackingVertices S ∪ L : Finset V) : Set V)) := by
  let A₀ : Matrix V V R := indicatorMatrix (stemPackingDigraph S) R
  let B₀ : Matrix V L R := leaderInputMatrix R L
  let T : Finset V := stemPackingVertices S ∪ L
  let W : Submodule R (V → R) :=
    Submodule.span R ((fun v : V ↦ Pi.single v (1 : R)) '' (T : Set V))
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · have hgen : ∀ u ∈ T, A₀ *ᵥ Pi.single u (1 : R) ∈ W := fun u _ ↦ by
      by_cases huS : u ∈ stemPackingVertices S
      · obtain ⟨P, hP, huP⟩ := mem_stemPackingVertices_iff.mp huS
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem huP
        by_cases hk1 : k + 1 < P.length
        · rw [hS.indicatorMatrix_mulVec_single_step R hP hk1]
          exact Submodule.subset_span ⟨P[k + 1], mem_union.mpr (.inl
            (mem_stemPackingVertices_iff.mpr ⟨P, hP, List.getElem_mem hk1⟩)), rfl⟩
        · rw [hS.indicatorMatrix_mulVec_single_last R hP hk hk1]
          exact W.zero_mem
      · rw [indicatorMatrix_stemPackingDigraph_mulVec_single_of_notMem S R huS]
        exact W.zero_mem
    have hinv : ∀ x ∈ W, A₀ *ᵥ x ∈ W := fun x hx ↦
      Submodule.span_induction
        (p := fun y _ ↦ A₀ *ᵥ y ∈ W)
        (fun _ hy ↦ by obtain ⟨u, hu, rfl⟩ := hy; exact hgen u hu)
        (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [Matrix.mulVec_add]; exact add_mem h₁ h₂)
        (fun c _ _ hy ↦ by rw [Matrix.mulVec_smul]; exact W.smul_mem c hy)
        hx
    have hpow : ∀ t : ℕ, ∀ x ∈ W, (A₀ ^ t) *ᵥ x ∈ W := fun t ↦ by
      induction t with
      | zero => intro x hx; simpa using hx
      | succ t ih => intro x hx; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hinv _ (ih x hx)
    rw [Matrix.controllabilitySubspace_eq_reachableSubmodule, Matrix.reachableSubmodule_def]
    refine iSup_le fun t ↦ ?_
    rintro _ ⟨u, rfl⟩
    have huB : B₀ *ᵥ u ∈ W := by
      have hm : B₀ *ᵥ u ∈ LinearMap.range B₀.mulVecLin := ⟨u, rfl⟩
      rw [range_mulVecLin_leaderInputMatrix] at hm
      exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr subset_union_right)) hm
    change (A₀ ^ t * B₀) *ᵥ u ∈ W
    rw [← Matrix.mulVec_mulVec]
    exact hpow t _ huB
  · rintro _ ⟨v, hv, rfl⟩
    dsimp only
    rcases mem_union.mp hv with hvS | hvL
    · obtain ⟨P, hP, hvP⟩ := mem_stemPackingVertices_iff.mp hvS
      have hstem_mem : ∀ (k : ℕ) (hk : k < P.length),
          Pi.single P[k] (1 : R) ∈ Matrix.controllabilitySubspace A₀ B₀ := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hhead : P[0]'hk = P.head (hS.isStem hP).isDirectedPath.ne_nil :=
            (List.head_eq_getElem_zero (hS.isStem hP).isDirectedPath.ne_nil).symm
          rw [hhead]
          exact single_mem_controllabilitySubspace_leaderInputMatrix_of_mem A₀
            (hS.isStem hP).head_mem
        | succ k ih =>
          intro hk
          have ihmem := ih (Nat.lt_of_succ_lt hk)
          rw [← hS.indicatorMatrix_mulVec_single_step R hP hk]
          rw [Matrix.controllabilitySubspace_eq_reachableSubmodule] at ihmem ⊢
          exact Matrix.map_mulVecLin_reachableSubmodule_le A₀ B₀ ⟨_, ihmem, rfl⟩
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hvP
      exact hstem_mem k hk
    · exact single_mem_controllabilitySubspace_leaderInputMatrix_of_mem A₀ hvL

/-- **0-1 stem-forest controllability rank identity.** Over any field `K`, for any vertex-disjoint
`L`-stem packing `S` in `D`, the Kalman controllability rank of
`(indicatorMatrix (stemPackingDigraph S) K, leaderInputMatrix K L)` equals
`#(stemPackingVertices S ∪ L)`. -/
theorem IsDisjointStemPacking.controllabilityRank_stemPackingDigraph_indicatorMatrix
    [Fintype V] [DecidableEq V] {D : Digraph V} {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) (K : Type*) [Field K] :
    Matrix.controllabilityRank (indicatorMatrix (stemPackingDigraph S) K)
        (leaderInputMatrix K L) =
      #(stemPackingVertices S ∪ L) := by
  let T : Finset V := stemPackingVertices S ∪ L
  rw [Matrix.controllabilityRank_def,
    hS.controllabilitySubspace_stemPackingDigraph_indicatorMatrix K]
  have hli : LinearIndependent K (fun v : T ↦ (Pi.single v.1 (1 : K) : V → K)) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc v ↦ ?_
    simpa [Finset.sum_apply, Pi.single_apply] using congrFun hc v.1
  have hrange : Set.range (fun v : T ↦ (Pi.single v.1 (1 : K) : V → K)) =
      (fun v : V ↦ Pi.single v (1 : K)) '' (T : Set V) := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- **Universal stem-cover lower bound.** On any finite digraph `D` (cyclic or acyclic) over an
infinite field `K`, `maxStemCover D L ≤ genericControllabilityRank D K L`. -/
theorem maxStemCover_le_genericControllabilityRank [Fintype V] [DecidableEq V] (D : Digraph V)
    (K : Type*) [Field K] [Infinite K] (L : Finset V) :
    maxStemCover D L ≤ genericControllabilityRank D K L := by
  obtain ⟨S, hS, hcard⟩ := exists_isDisjointStemPacking_card_eq D L
  have hsupp : ∀ u v, indicatorMatrix (stemPackingDigraph S) K u v ≠ 0 → D.Adj v u := by
    intro u v hne
    have hadj := (indicatorMatrix_mem_structuredMatrices (stemPackingDigraph S) K u v).mp hne
    exact hS.stemPackingDigraph_le hadj
  calc
    maxStemCover D L = #(stemPackingVertices S) := hcard.symm
    _ ≤ #(stemPackingVertices S ∪ L) := card_le_card subset_union_left
    _ = Matrix.controllabilityRank (indicatorMatrix (stemPackingDigraph S) K)
          (leaderInputMatrix K L) :=
        (hS.controllabilityRank_stemPackingDigraph_indicatorMatrix K).symm
    _ ≤ genericControllabilityRank D K L :=
        controllabilityRank_le_genericControllabilityRank_of_support_le D K hsupp L

end StemForestLowerBound

section AcyclicUpperBound
variable {V : Type*}

/-- Every matrix `A` whose influence digraph is contained in a finite acyclic digraph `D` is
nilpotent of index at most `Fintype.card V`. -/
private lemma IsAcyclic.matrix_pow_card_eq_zero [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {R : Type*} [Semiring R] {A : Matrix V V R}
    (hA : PaperLib.Matrix.influenceDigraph A ≤ D) : A ^ Fintype.card V = 0 := by
  obtain ⟨τ, hτ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hD
  have hstep : ∀ (k : ℕ) (i j : V), (A ^ k) i j ≠ 0 → (τ j : ℕ) + k ≤ (τ i : ℕ) := by
    intro k
    induction k with
    | zero =>
      intro i j hne
      have hij : i = j := by
        by_contra h
        exact hne (by simp [Matrix.one_apply_ne h])
      subst hij; omega
    | succ k ih =>
      intro i j hne
      rw [pow_succ, Matrix.mul_apply] at hne
      obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hne
      have hiw := ih i w (left_ne_zero_of_mul hw)
      have hwj : D.Adj j w :=
        hA ((PaperLib.Matrix.influenceDigraph_adj A j w).mpr (right_ne_zero_of_mul hw))
      have hlt : (τ j : ℕ) < (τ w : ℕ) := hτ hwj
      omega
  ext i j
  by_contra hne
  have hle := hstep (Fintype.card V) i j hne
  have _hlt := (τ i).isLt
  omega

/-- Over a commutative ring, the `(|ι|-th)` coefficient of `∏ i : ι, (C (a i) + X * C (b i))`
equals `∏ i : ι, b i`. -/
private lemma coeff_prod_C_add_X_mul_C {ι R : Type*} [Fintype ι] [CommRing R] (a b : ι → R) :
    (∏ i : ι, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff (Fintype.card ι) =
      ∏ i : ι, b i := by
  suffices ∀ s : Finset ι,
      (∀ m > #s, (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff m = 0) ∧
      (∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))).coeff #s =
        ∏ i ∈ s, b i from (this Finset.univ).2
  intro s
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨k, rfl⟩
    simp [Polynomial.coeff_one]
  | cons i₀ s hi₀ ih =>
    let Ps : R[X] := ∏ i ∈ s, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i))
    have hprod : ∏ i ∈ s.cons i₀ hi₀, (Polynomial.C (a i) + Polynomial.X * Polynomial.C (b i)) =
        Polynomial.C (a i₀) * Ps + Polynomial.C (b i₀) * (Polynomial.X * Ps) := by
      rw [prod_cons, add_mul, mul_comm Polynomial.X (Polynomial.C (b i₀)), mul_assoc]
    rw [card_cons, hprod]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨k, rfl⟩
      rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.1 (k + 1) (by omega), ih.1 k (by omega), mul_zero, mul_zero,
        add_zero]
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_mul, ih.1 (#s + 1) (Nat.lt_succ_self #s), ih.2, mul_zero, zero_add,
        prod_cons]

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ x ∈ s, f x).coeff n = ∑ x ∈ s, (f x).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ hnot ih => rw [sum_insert hnot, Polynomial.coeff_add, ih, sum_insert hnot]

private lemma map_C_mul {X₁ X₂ X₃ R : Type*} [Fintype X₂] [CommSemiring R] (U₁ : Matrix X₁ X₂ R)
    (U₂ : Matrix X₂ X₃ R) :
    U₁.map Polynomial.C * U₂.map Polynomial.C = (U₁ * U₂).map Polynomial.C :=
  Matrix.ext fun _ _ ↦ by simp [Matrix.mul_apply, map_sum, map_mul]

/-- Over a commutative ring, the `d`-th coefficient of `det (J₀.map C + X • N₀.map C)` on `Fin d`
equals `det N₀`. -/
private lemma coeff_det_map_C_add_X_smul {d : ℕ} {R : Type*} [CommRing R]
    (J₀ N₀ : Matrix (Fin d) (Fin d) R) :
    ((J₀.map Polynomial.C + (Polynomial.X : R[X]) • N₀.map Polynomial.C).det).coeff d = N₀.det := by
  rw [Matrix.det_apply, coeff_finset_sum, Matrix.det_apply]
  refine sum_congr rfl fun σ _ ↦ ?_
  have hentry :
      (∏ i : Fin d, (J₀.map Polynomial.C + (Polynomial.X : R[X]) • N₀.map Polynomial.C)
        (σ i) i) =
      ∏ i : Fin d, (Polynomial.C (J₀ (σ i) i) + Polynomial.X * Polynomial.C (N₀ (σ i) i)) := by
    refine prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hentry]
  have hc : (∏ i : Fin d, (Polynomial.C (J₀ (σ i) i) +
      Polynomial.X * Polynomial.C (N₀ (σ i) i))).coeff d = ∏ i : Fin d, N₀ (σ i) i := by
    simpa [Fintype.card_fin] using
      coeff_prod_C_add_X_mul_C (fun i ↦ J₀ (σ i) i) (fun i ↦ N₀ (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · rw [hsign, one_smul, one_smul, hc]
  · rw [hsign, Units.neg_smul, one_smul, Units.neg_smul, one_smul, Polynomial.coeff_neg, hc]

/-- If `N : Matrix m m R` is nilpotent (`N ^ k = 0`), then `(1 - X • N.map C).det` is a unit in
`R[X]`. -/
private lemma isUnit_det_one_sub_X_smul_of_pow_eq_zero {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] {N : Matrix m m R} {k : ℕ} (hk : N ^ k = 0) :
    IsUnit ((1 : Matrix m m R[X]) - (Polynomial.X : R[X]) • N.map Polynomial.C).det := by
  let Y : Matrix m m R[X] := (Polynomial.X : R[X]) • N.map Polynomial.C
  have htel : ∀ t : ℕ, (1 - Y) * (∑ j ∈ range t, Y ^ j) = 1 - Y ^ t := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]
  have hpow : (N.map Polynomial.C) ^ k = (N ^ k).map Polynomial.C :=
    (map_pow (RingHom.mapMatrix Polynomial.C) N k).symm
  have hYk : Y ^ k = 0 := by
    rw [smul_pow, hpow, hk]
    exact Matrix.ext fun _ _ ↦ by simp
  have hmul : (1 - Y) * (∑ j ∈ range k, Y ^ j) = 1 := by
    rw [htel k, hYk, sub_zero]
  exact Matrix.isUnit_det_of_right_inverse hmul

/-- Kalman controllable block adaptation onto `Fin d ⊕ Fin (n - d)`: produces `P : Matrix Idx V K`
and `Q : Matrix V Idx K` with `P * Q = 1`, `Q * P = 1`, `P * A * Q = fromBlocks A₁ A₂ 0 A₃`,
`P * B = fromRows B₁ 0`, and a `d × d` nonsingular submatrix of `fromCols (-A₁) B₁`. -/
private lemma exists_kalman_controllable_adaptation [Fintype V] [DecidableEq V] {K : Type*}
    [Field K] {U : Type*} [Fintype U] (A : Matrix V V K) (B : Matrix V U K) :
    let d := Matrix.controllabilityRank A B
    let n := Fintype.card V
    ∃ (P : Matrix (Fin d ⊕ Fin (n - d)) V K)
      (Q : Matrix V (Fin d ⊕ Fin (n - d)) K)
      (A₁ : Matrix (Fin d) (Fin d) K)
      (A₂ : Matrix (Fin d) (Fin (n - d)) K)
      (A₃ : Matrix (Fin (n - d)) (Fin (n - d)) K)
      (B₁ : Matrix (Fin d) U K)
      (κ : Fin d ↪ Fin d ⊕ U),
      P * Q = 1 ∧ Q * P = 1 ∧
      P * A * Q = Matrix.fromBlocks A₁ A₂ 0 A₃ ∧
      P * B = Matrix.fromRows B₁ 0 ∧
      ((Matrix.fromCols (-A₁) B₁).submatrix id κ).det ≠ 0 := by
  intro d n
  let W : Submodule K (V → K) := Matrix.controllabilitySubspace A B
  have hWdim : Module.finrank K W = d := rfl
  obtain ⟨W', hWW'⟩ := Submodule.exists_isCompl W
  have hW'dim : Module.finrank K W' = n - d := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWW'
    rw [Module.finrank_fintype_fun_eq_card, hWdim] at hsum; omega
  let bW : Module.Basis (Fin d) K W := (Module.finBasis K W).reindex (finCongr hWdim)
  let bW' : Module.Basis (Fin (n - d)) K W' := (Module.finBasis K W').reindex (finCongr hW'dim)
  let eWW' : (W × W') ≃ₗ[K] (V → K) := Submodule.prodEquivOfIsCompl W W' hWW'
  let bSum : Module.Basis (Fin d ⊕ Fin (n - d)) K (V → K) := (bW.prod bW').map eWW'
  let bStd : Module.Basis V K (V → K) := Pi.basisFun K V
  let P : Matrix (Fin d ⊕ Fin (n - d)) V K := bSum.toMatrix bStd
  let Q : Matrix V (Fin d ⊕ Fin (n - d)) K := bStd.toMatrix bSum
  have hPQ : P * Q = 1 := bSum.toMatrix_mul_toMatrix_flip bStd
  have hQP : Q * P = 1 := bStd.toMatrix_mul_toMatrix_flip bSum
  have hPAQ : P * A * Q = LinearMap.toMatrix bSum bSum A.mulVecLin := by
    have hAstd : LinearMap.toMatrix bStd bStd A.mulVecLin = A := by ext; simp [bStd]
    rw [show P * A * Q = bSum.toMatrix bStd * LinearMap.toMatrix bStd bStd A.mulVecLin *
        bStd.toMatrix bSum by rw [hAstd]]
    exact basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix bSum bStd bSum bStd A.mulVecLin
  have hbSum_inl (i : Fin d) : bSum (Sum.inl i) ∈ W := by
    change eWW' ((bW.prod bW') (Sum.inl i)) ∈ W
    simp [eWW', Module.Basis.prod, Submodule.coe_prodEquivOfIsCompl']
  have hbSum_repr_inr {v : V → K} (hv : v ∈ W) (j : Fin (n - d)) :
      bSum.repr v (Sum.inr j) = 0 := by
    change (bW.prod bW').repr (eWW'.symm v) (Sum.inr j) = 0
    rw [Submodule.prodEquivOfIsCompl_symm_apply_left W W' hWW' (⟨v, hv⟩ : W)]
    simp [Module.Basis.prod_repr_inr]
  have hP_mulVec (v : V → K) : P *ᵥ v = bSum.repr v := by
    ext idx
    have hv : v = ∑ x : V, v x • bStd x := by ext y; simp [bStd, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    simp [P, Matrix.mulVec, dotProduct, Module.Basis.toMatrix_apply, Finset.sum_apply, mul_comm]
  let A' := P * A * Q
  let B' := P * B
  let A₁ := A'.toBlocks₁₁; let A₂ := A'.toBlocks₁₂; let A₃ := A'.toBlocks₂₂; let B₁ := B'.toRows₁
  have hA'_eq : A' = Matrix.fromBlocks A₁ A₂ 0 A₃ := by
    ext (i | j) (i' | j')
    · rfl
    · rfl
    · simp only [A', hPAQ, LinearMap.toMatrix_apply, Matrix.mulVecLin_apply,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      refine hbSum_repr_inr ?_ j
      have hmem := hbSum_inl i'
      rw [show W = Matrix.reachableSubmodule A B from
        Matrix.controllabilitySubspace_eq_reachableSubmodule A B] at hmem ⊢
      exact Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨_, hmem, rfl⟩
    · rfl
  have hB'_eq : B' = Matrix.fromRows B₁ 0 := by
    classical
    ext (i | j) u
    · rfl
    · have hcol : B *ᵥ Pi.single u (1 : K) ∈ W := by
        rw [show W = Matrix.reachableSubmodule A B from
          Matrix.controllabilitySubspace_eq_reachableSubmodule A B]
        exact Matrix.mulVec_mem_reachableSubmodule A B _
      have heq : (P * B) (Sum.inr j) u = (P *ᵥ (B *ᵥ Pi.single u 1)) (Sum.inr j) := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
      simpa [B', heq, hP_mulVec] using hbSum_repr_inr hcol j
  have hpow_block : ∀ t : ℕ, P * (A ^ t * B) = Matrix.fromRows (A₁ ^ t * B₁) 0 := fun t ↦ by
    induction t with
    | zero => simpa [B'] using hB'_eq
    | succ t ih =>
      calc
        P * (A ^ (t + 1) * B) = (P * A * Q) * (P * (A ^ t * B)) := by
          simp only [pow_succ', ← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (P * A) Q, hQP, Matrix.mul_one]
        _ = Matrix.fromBlocks A₁ A₂ 0 A₃ * Matrix.fromRows (A₁ ^ t * B₁) 0 := by rw [← hA'_eq, ih]
        _ = Matrix.fromRows (A₁ ^ (t + 1) * B₁) 0 := by
          rw [Matrix.fromBlocks_mul_fromRows, pow_succ', Matrix.mul_assoc,
            Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero]
  have hli_row : LinearIndependent K (Matrix.fromCols (-A₁) B₁).row := by
    classical
    rw [← Matrix.vecMul_injective_iff]
    intro w₁ w₂ hw; dsimp only at hw
    have hsub : (w₁ - w₂) ᵥ* Matrix.fromCols (-A₁) B₁ = 0 := by rw [Matrix.sub_vecMul, hw, sub_self]
    suffices w₁ - w₂ = 0 from sub_eq_zero.mp this
    set w := w₁ - w₂
    have hwA : w ᵥ* A₁ = 0 := by
      ext i
      exact neg_eq_zero.mp (by
        simpa [Matrix.vecMul_fromCols, Matrix.vecMul_neg] using congrFun hsub (Sum.inl i))
    have hwB : w ᵥ* B₁ = 0 := by ext u; exact congrFun hsub (Sum.inr u)
    have hw_pow : ∀ t : ℕ, w ᵥ* (A₁ ^ t * B₁) = 0 := fun t ↦ by
      induction t with
      | zero => simpa using hwB
      | succ t _ =>
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hwA, Matrix.zero_vecMul]
    let proj : (V → K) →ₗ[K] K :=
      { toFun := fun x ↦ w ⬝ᵥ fun i : Fin d ↦ (P *ᵥ x) (Sum.inl i)
        map_add' := fun x y ↦ by
          simp only [Matrix.mulVec_add]
          exact dotProduct_add w (fun i ↦ (P *ᵥ x) (Sum.inl i)) (fun i ↦ (P *ᵥ y) (Sum.inl i))
        map_smul' := fun c x ↦ by
          simp only [Matrix.mulVec_smul]; exact dotProduct_smul c w (fun i ↦ (P *ᵥ x) (Sum.inl i)) }
    have hproj_W : W ≤ LinearMap.ker proj := by
      rw [show W = Matrix.reachableSubmodule A B from
        Matrix.controllabilitySubspace_eq_reachableSubmodule A B, Matrix.reachableSubmodule_def]
      refine iSup_le fun t ↦ ?_
      rintro _ ⟨u, rfl⟩; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      have hPx : P *ᵥ ((A ^ t * B) *ᵥ u) = (Matrix.fromRows (A₁ ^ t * B₁) 0) *ᵥ u := by
        rw [Matrix.mulVec_mulVec, hpow_block t]
      have hinl : (fun i : Fin d ↦ (P *ᵥ ((A ^ t * B) *ᵥ u)) (Sum.inl i)) = (A₁ ^ t * B₁) *ᵥ u := by
        ext i; rw [hPx]; rfl
      change w ⬝ᵥ (fun i : Fin d ↦ (P *ᵥ ((A ^ t * B) *ᵥ u)) (Sum.inl i)) = 0
      rw [hinl, Matrix.dotProduct_mulVec, hw_pow t, zero_dotProduct]
    ext i₀
    have hi₀ : proj (bSum (Sum.inl i₀)) = 0 := hproj_W (hbSum_inl i₀)
    change w ⬝ᵥ (fun i : Fin d ↦ (P *ᵥ bSum (Sum.inl i₀)) (Sum.inl i)) = 0 at hi₀
    rw [hP_mulVec, Module.Basis.repr_self] at hi₀
    have hsingle : (fun i : Fin d ↦
        (Finsupp.single (Sum.inl i₀ : Fin d ⊕ Fin (n - d)) (1 : K)) (Sum.inl i)) =
        Pi.single i₀ (1 : K) := by ext i; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]
    simpa [hsingle] using hi₀
  obtain ⟨κ, hκ⟩ := Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero.mp hli_row
  exact ⟨P, Q, A₁, A₂, A₃, B₁, κ, hPQ, hQP, hA'_eq, hB'_eq, hκ⟩

/-- Inductive sink-peeling decomposition: if `H` is an acyclic digraph supported on `S : Finset V`
in which every vertex has out-degree at most `1` and every vertex of `S` either lies in `L` or has
an incoming arc in `H`, then `S` is the exact covered vertex set of a disjoint `L`-stem packing in
`H`. -/
private lemma IsAcyclic.exists_isDisjointStemPacking_stemPackingVertices_eq [DecidableEq V]
    {H : Digraph V} (hH : H.IsAcyclic) {L S : Finset V}
    (hsupp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S)
    (hout : ∀ ⦃u v₁ v₂ : V⦄, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂)
    (hin : ∀ v ∈ S, v ∈ L ∨ ∃ u : V, H.Adj u v) :
    ∃ F : Finset (List V), IsDisjointStemPacking H L F ∧ stemPackingVertices F = S := by
  classical
  suffices ∀ (k : ℕ) (H : Digraph V), H.IsAcyclic → ∀ S : Finset V, #S = k →
      (∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S) →
      (∀ ⦃u v₁ v₂ : V⦄, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂) →
      (∀ v ∈ S, v ∈ L ∨ ∃ u : V, H.Adj u v) →
      ∃ F : Finset (List V), IsDisjointStemPacking H L F ∧ stemPackingVertices F = S from
    this #S H hH S rfl hsupp hout hin
  intro k
  induction k with
  | zero =>
    intro H _ S hcard _ _ _
    rw [card_eq_zero.mp hcard]
    exact ⟨∅, isDisjointStemPacking_empty H L, rfl⟩
  | succ k ih =>
    intro H hH S hcard hsupp hout hin
    have hSne : S.Nonempty := card_pos.mp (by omega)
    have : Nonempty (S : Set V) := hSne.to_set.to_subtype
    obtain ⟨⟨s, hsS⟩, hsink⟩ := (hH.induce (S : Set V)).exists_isSink
    have hs_no_out : ∀ w : V, ¬ H.Adj s w := fun w hsw ↦
      hsink ⟨w, (hsupp hsw).2⟩ (Digraph.induce_adj.mpr hsw)
    let S' : Finset V := S.erase s
    let H' : Digraph V := ⟨fun u v ↦ H.Adj u v ∧ v ≠ s⟩
    have hH'le : H' ≤ H := fun _ _ h ↦ h.1
    have hS'card : #S' = k := by
      have hce : #S' = #S - 1 := card_erase_of_mem hsS
      omega
    have hsupp' : ∀ ⦃u v : V⦄, H'.Adj u v → u ∈ S' ∧ v ∈ S' := by
      rintro u v ⟨huv, hvne⟩
      have ⟨huS, hvS⟩ := hsupp huv
      have hune : u ≠ s := by rintro rfl; exact hs_no_out v huv
      exact ⟨mem_erase.mpr ⟨hune, huS⟩, mem_erase.mpr ⟨hvne, hvS⟩⟩
    have hout' : ∀ ⦃u v₁ v₂ : V⦄, H'.Adj u v₁ → H'.Adj u v₂ → v₁ = v₂ :=
      fun _ _ _ h₁ h₂ ↦ hout h₁.1 h₂.1
    have hin' : ∀ v ∈ S', v ∈ L ∨ ∃ u : V, H'.Adj u v := fun v hvS' ↦ by
      have ⟨hvne, hvS⟩ := mem_erase.mp hvS'
      exact (hin v hvS).imp_right fun ⟨u, huv⟩ ↦ ⟨u, huv, hvne⟩
    obtain ⟨F', hF', hcov'⟩ := ih H' (hH.anti hH'le) S' hS'card hsupp' hout' hin'
    have hs_notMem : s ∉ stemPackingVertices F' := by
      rw [hcov']; exact notMem_erase s S
    by_cases hex_in : ∃ u : V, H.Adj u s
    · obtain ⟨u, hus⟩ := hex_in
      have huS' : u ∈ S' := mem_erase.mpr ⟨hH.isLoopless.ne_of_adj hus, (hsupp hus).1⟩
      obtain ⟨P₀, hP₀, huP₀⟩ := mem_stemPackingVertices_iff.mp (hcov'.symm ▸ huS')
      obtain ⟨idx, hidx, hget_u⟩ := List.getElem_of_mem huP₀
      have hP₀stem : IsStem H' L P₀ := hF'.isStem hP₀
      have hlast_idx : ¬ idx + 1 < P₀.length := fun hlt ↦ by
        have hadj' : H'.Adj P₀[idx] P₀[idx + 1] :=
          List.isChain_iff_getElem.mp hP₀stem.isDirectedPath.isChain idx hlt
        rw [hget_u] at hadj'
        exact hadj'.2 (hout hadj'.1 hus)
      have hP₀ne : P₀ ≠ [] := hP₀stem.isDirectedPath.ne_nil
      have hlast_eq : P₀.getLast hP₀ne = u := by
        rw [List.getLast_eq_getElem]
        have hEqIdx : P₀.length - 1 = idx := by omega
        simpa [hEqIdx] using hget_u
      have hs_not_P₀ : s ∉ P₀ := fun hsP₀ ↦
        hs_notMem (mem_stemPackingVertices_iff.mpr ⟨P₀, hP₀, hsP₀⟩)
      let P₁ : List V := P₀ ++ [s]
      have hP₁stem : IsStem H L P₁ := by
        have hP₀H := hP₀stem.mono_digraph hH'le
        have hnd : P₁.Nodup := List.nodup_append.mpr
          ⟨hP₀H.isDirectedPath.nodup, List.nodup_singleton s,
            fun x hx y hy hxy ↦ hs_not_P₀ (by
              subst hxy; rw [List.mem_singleton.mp hy] at hx; exact hx)⟩
        have hch : P₁.IsChain H.Adj := by
          rw [List.isChain_append]
          refine ⟨hP₀H.isDirectedPath.isChain, List.isChain_singleton s, fun x hx y hy ↦ ?_⟩
          have hx' : u = x := by
            simpa [List.getLast?_eq_some_getLast hP₀ne, hlast_eq] using hx
          have hy' : s = y := by simpa using hy
          rwa [← hx', ← hy']
        obtain ⟨ℓ, hℓ, hhead⟩ := hP₀H.exists_head?_mem
        exact ⟨⟨by simp [P₁], hnd, hch⟩, ℓ, hℓ,
          by rw [List.head?_append_of_ne_nil _ hP₀ne, hhead]⟩
      let F : Finset (List V) := insert P₁ (F'.erase P₀)
      have hF : IsDisjointStemPacking H L F := by
        refine ⟨fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_⟩
        · rcases mem_insert.mp hQ with rfl | hQ'
          · exact hP₁stem
          · exact (hF'.isStem (mem_of_mem_erase hQ')).mono_digraph hH'le
        · have hdisjP₁ : ∀ Q ∈ F'.erase P₀, List.Disjoint P₁ Q := fun Q hQ w hw₁ hwQ ↦ by
            have ⟨hQne, hQF'⟩ := mem_erase.mp hQ
            rcases List.mem_append.mp hw₁ with hw₀ | hws
            · exact hF'.2 hP₀ hQF' hQne.symm hw₀ hwQ
            · rw [List.mem_singleton] at hws
              exact hs_notMem (mem_stemPackingVertices_iff.mpr ⟨Q, hQF', hws ▸ hwQ⟩)
          rcases mem_insert.mp hQ₁ with rfl | hQ₁' <;> rcases mem_insert.mp hQ₂ with rfl | hQ₂'
          · exact (hne rfl).elim
          · exact hdisjP₁ Q₂ hQ₂'
          · exact (hdisjP₁ Q₁ hQ₁').symm
          · exact hF'.2 (mem_of_mem_erase hQ₁') (mem_of_mem_erase hQ₂') hne
      have hcov : stemPackingVertices F = S := by
        ext v
        simp only [F, stemPackingVertices_insert, mem_union, List.mem_toFinset, P₁,
          List.mem_append, List.mem_singleton, mem_stemPackingVertices_iff, mem_erase]
        constructor
        · rintro ((hvP₀ | rfl) | ⟨Q, ⟨_, hQF'⟩, hvQ⟩)
          · have hv' : v ∈ S' := hcov' ▸ mem_stemPackingVertices_iff.mpr ⟨P₀, hP₀, hvP₀⟩
            exact erase_subset s S hv'
          · exact hsS
          · have hv' : v ∈ S' := hcov' ▸ mem_stemPackingVertices_iff.mpr ⟨Q, hQF', hvQ⟩
            exact erase_subset s S hv'
        · intro hvS
          by_cases hvs : v = s
          · exact .inl (.inr hvs)
          · have hvS' : v ∈ stemPackingVertices F' := hcov'.symm ▸ mem_erase.mpr ⟨hvs, hvS⟩
            obtain ⟨Q, hQF', hvQ⟩ := mem_stemPackingVertices_iff.mp hvS'
            by_cases hQP₀ : Q = P₀
            · exact .inl (.inl (hQP₀ ▸ hvQ))
            · exact .inr ⟨Q, ⟨hQP₀, hQF'⟩, hvQ⟩
      exact ⟨F, hF, hcov⟩
    · have hsL : s ∈ L := (hin s hsS).resolve_right hex_in
      let F : Finset (List V) := insert [s] F'
      have hF : IsDisjointStemPacking H L F := by
        refine ⟨fun Q hQ ↦ ?_, fun Q₁ hQ₁ Q₂ hQ₂ hne ↦ ?_⟩
        · rcases mem_insert.mp hQ with rfl | hQ'
          · exact isStem_singleton_of_mem H hsL
          · exact (hF'.isStem hQ').mono_digraph hH'le
        · have hdisj_s : ∀ Q ∈ F', List.Disjoint [s] Q := fun Q hQ ↦
            (List.disjoint_singleton.mpr fun hsQ ↦
              hs_notMem (mem_stemPackingVertices_iff.mpr ⟨Q, hQ, hsQ⟩)).symm
          rcases mem_insert.mp hQ₁ with rfl | hQ₁' <;> rcases mem_insert.mp hQ₂ with rfl | hQ₂'
          · exact (hne rfl).elim
          · exact hdisj_s Q₂ hQ₂'
          · exact (hdisj_s Q₁ hQ₁').symm
          · exact hF'.2 hQ₁' hQ₂' hne
      have hcov : stemPackingVertices F = S := by
        ext v
        simp only [F, stemPackingVertices_insert, mem_union, List.mem_toFinset,
          List.mem_singleton, hcov', S', mem_erase]
        refine ⟨?_, fun hvS ↦ if hvs : v = s then .inl hvs else .inr ⟨hvs, hvS⟩⟩
        rintro (rfl | ⟨-, hvS⟩)
        exacts [hsS, hvS]
      exact ⟨F, hF, hcov⟩

/-- Polynomial minor extraction for a nilpotent state matrix: produces an injective column choice
`g : V → V ⊕ U` such that the `d`-th coefficient of `det (M.submatrix id g)` is nonzero, where
`d = Matrix.controllabilityRank A B`. -/
private lemma exists_injective_minor_det_coeff_ne_zero [Fintype V] [DecidableEq V] {K : Type*}
    [Field K] {U : Type*} [Fintype U] (A : Matrix V V K) (B : Matrix V U K)
    (hAnil : A ^ Fintype.card V = 0) :
    let α : Matrix V (V ⊕ U) K := Matrix.fromCols 1 0
    let β : Matrix V (V ⊕ U) K := Matrix.fromCols (-A) B
    let M : Matrix V (V ⊕ U) K[X] := α.map Polynomial.C + (Polynomial.X : K[X]) • β.map Polynomial.C
    ∃ g : V → V ⊕ U, Function.Injective g ∧
      ((M.submatrix id g).det).coeff (Matrix.controllabilityRank A B) ≠ 0 := by
  intro α β M
  classical
  let d := Matrix.controllabilityRank A B
  let n := Fintype.card V
  have hdn : d ≤ n := Matrix.controllabilityRank_le A B
  obtain ⟨P, Q, A₁, A₂, A₃, B₁, κ, hPQ, hQP, hPAQ, hPB, hN₀_det⟩ :=
    exists_kalman_controllable_adaptation A B
  have hA₃nil : A₃ ^ n = 0 := by
    let A' := Matrix.fromBlocks A₁ A₂ 0 A₃
    have hA'pow : ∀ t : ℕ, A' ^ t = P * A ^ t * Q := fun t ↦ by
      induction t with
      | zero => simpa [A'] using hPQ.symm
      | succ t ih =>
        calc
          A' ^ (t + 1) = (P * A * Q) * (P * A ^ t * Q) := by rw [pow_succ', ih, hPAQ]
          _ = P * (A * ((Q * P) * A ^ t)) * Q := by simp only [Matrix.mul_assoc]
          _ = P * A ^ (t + 1) * Q := by rw [hQP, Matrix.one_mul, ← pow_succ']
    have hblk : ∀ t : ℕ, (∀ (j : Fin (n - d)) (i : Fin d), (A' ^ t) (Sum.inr j) (Sum.inl i) = 0) ∧
        (∀ i j : Fin (n - d), (A' ^ t) (Sum.inr i) (Sum.inr j) = (A₃ ^ t) i j) := fun t ↦ by
      induction t with
      | zero => refine ⟨fun _ _ ↦ rfl, fun i j ↦ by simp [Matrix.one_apply]⟩
      | succ t ih =>
        refine ⟨fun j i ↦ ?_, fun i j ↦ ?_⟩
        · rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type]; simp [ih.1, A']
        · rw [pow_succ, Matrix.mul_apply, Fintype.sum_sum_type, pow_succ, Matrix.mul_apply]
          simp [ih.1, ih.2, A']
    ext i j
    have hzero : (A' ^ n) (Sum.inr i) (Sum.inr j) = 0 := by
      rw [hA'pow n, hAnil, Matrix.mul_zero, Matrix.zero_mul]; rfl
    exact ((hblk n).2 i j).symm.trans hzero
  let Idx := Fin d ⊕ Fin (n - d)
  let Q_ext : Matrix (V ⊕ U) (Idx ⊕ U) K := Matrix.fromBlocks Q 0 0 1
  let γ : Idx → Idx ⊕ U := Sum.elim
    (fun i ↦ match κ i with
      | Sum.inl a => Sum.inl (Sum.inl a)
      | Sum.inr u => Sum.inr u)
    (fun j ↦ Sum.inl (Sum.inr j))
  let J₀ : Matrix (Fin d) (Fin d) K := (Matrix.fromCols 1 0).submatrix id κ
  let N₀ : Matrix (Fin d) (Fin d) K := (Matrix.fromCols (-A₁) B₁).submatrix id κ
  let M₁ : Matrix (Fin d) (Fin d) K[X] :=
    J₀.map Polynomial.C + (Polynomial.X : K[X]) • N₀.map Polynomial.C
  let M₂ : Matrix (Fin d) (Fin (n - d)) K[X] := -((Polynomial.X : K[X]) • A₂.map Polynomial.C)
  let M₃ : Matrix (Fin (n - d)) (Fin (n - d)) K[X] :=
    1 - (Polynomial.X : K[X]) • A₃.map Polynomial.C
  have hM'_eq : (P.map Polynomial.C * M * Q_ext.map Polynomial.C).submatrix id γ =
      Matrix.fromBlocks M₁ M₂ 0 M₃ := by
    have hα : P * α * Q_ext = Matrix.fromCols 1 0 := by
      dsimp only [α, Q_ext]
      rw [Matrix.mul_fromCols, Matrix.mul_one, Matrix.mul_zero]
      ext i (x | u)
      · rw [Matrix.mul_apply, Fintype.sum_sum_type]
        simpa [← Matrix.mul_apply] using congrFun (congrFun hPQ i) x
      · rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp
    have hβ : P * β * Q_ext =
        Matrix.fromCols (-(Matrix.fromBlocks A₁ A₂ 0 A₃)) (Matrix.fromRows B₁ 0) := by
      rw [← hPAQ, ← hPB]
      dsimp only [β, Q_ext]
      rw [Matrix.mul_fromCols, Matrix.mul_neg]
      ext i (x | u)
      · rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [Matrix.mul_apply, sum_neg_distrib]
      · rw [Matrix.mul_apply, Fintype.sum_sum_type]; simp [← Matrix.mul_apply]
    have hfull : P.map Polynomial.C * M * Q_ext.map Polynomial.C =
        (Matrix.fromCols (1 : Matrix Idx Idx K) (0 : Matrix Idx U K)).map Polynomial.C +
          (Polynomial.X : K[X]) •
            (Matrix.fromCols (-(Matrix.fromBlocks A₁ A₂ 0 A₃))
              (Matrix.fromRows B₁ 0)).map Polynomial.C := by
      dsimp only [M]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        map_C_mul P α, map_C_mul (P * α) Q_ext, map_C_mul P β, map_C_mul (P * β) Q_ext, hα, hβ]
    rw [hfull]
    refine Matrix.ext fun r c ↦ ?_
    rcases r with r | r <;> rcases c with c | c
    · cases hκ : κ c with
      | inl a => simp [γ, hκ, M₁, J₀, N₀, Matrix.one_apply]
      | inr u => simp [γ, hκ, M₁, J₀, N₀]
    · simp [γ, M₂]
    · cases hκ : κ c with
      | inl a => simp [γ, hκ]
      | inr u => simp [γ, hκ]
    · simp [γ, M₃, sub_eq_add_neg, Matrix.one_apply]
  have hdet_M' : (((P.map Polynomial.C * M * Q_ext.map Polynomial.C).submatrix id γ).det).coeff d
      ≠ 0 := by
    rw [hM'_eq, Matrix.det_fromBlocks_zero₂₁]
    obtain ⟨u, hu, hu_eq⟩ :=
      Polynomial.isUnit_iff.mp (isUnit_det_one_sub_X_smul_of_pow_eq_zero hA₃nil)
    rw [← hu_eq, mul_comm, Polynomial.coeff_C_mul, coeff_det_map_C_add_X_smul]
    exact mul_ne_zero hu.ne_zero hN₀_det
  have hcard_idx : Fintype.card V = Fintype.card Idx := by
    simp only [Idx, Fintype.card_sum, Fintype.card_fin]; omega
  let eIdx : V ≃ Idx := Fintype.equivOfCardEq hcard_idx
  let P_sq : Matrix V V K := P.submatrix eIdx id
  let Q₁ : Matrix (V ⊕ U) V K := (Q_ext.submatrix id γ).submatrix id eIdx
  have hprod_sq : ((P.map Polynomial.C * M * Q_ext.map Polynomial.C).submatrix id γ).submatrix
      eIdx eIdx = P_sq.map Polynomial.C * (M * Q₁.map Polynomial.C) := by
    rw [Matrix.mul_assoc]; exact Matrix.ext fun _ _ ↦ rfl
  have hdet_MQ₁ : ((M * Q₁.map Polynomial.C).det).coeff d ≠ 0 := fun hzero ↦ by
    apply hdet_M'
    have hreidx := Matrix.det_reindex_self eIdx.symm
      ((P.map Polynomial.C * M * Q_ext.map Polynomial.C).submatrix id γ)
    rw [Matrix.reindex_apply, Equiv.symm_symm] at hreidx
    have hCdet : (P_sq.map Polynomial.C).det = Polynomial.C P_sq.det := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [← hreidx, hprod_sq, Matrix.det_mul, hCdet, Polynomial.coeff_C_mul, hzero, mul_zero]
  let detM := (Matrix.detRowAlternating : AlternatingMap K[X] (V → K[X]) K[X] V).toMultilinearMap
  have harg : ((M * Q₁.map Polynomial.C)ᵀ : V → V → K[X]) =
      fun j : V ↦ ∑ x : V ⊕ U, Polynomial.C (Q₁ x j) • fun i : V ↦ M i x := by
    funext j i; simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul, mul_comm]
  have htr : (M * Q₁.map Polynomial.C).det =
      detM (fun j : V ↦ ∑ x : V ⊕ U, Polynomial.C (Q₁ x j) • fun i : V ↦ M i x) := by
    rw [← Matrix.det_transpose]; change detM ((M * Q₁.map Polynomial.C)ᵀ) = _; rw [harg]
  rw [htr, MultilinearMap.map_sum, coeff_finset_sum] at hdet_MQ₁
  obtain ⟨g, -, hg_ne⟩ := exists_ne_zero_of_sum_ne_zero hdet_MQ₁
  have hsmul : detM (fun j : V ↦ Polynomial.C (Q₁ (g j) j) • fun i : V ↦ M i (g j)) =
      (∏ j : V, Polynomial.C (Q₁ (g j) j)) * (M.submatrix id g).det := by
    rw [MultilinearMap.map_smul_univ]
    have hd : detM (fun j i : V ↦ M i (g j)) = ((M.submatrix id g)ᵀ).det := rfl
    rw [hd, Matrix.det_transpose, smul_eq_mul]; rfl
  rw [hsmul, ← map_prod Polynomial.C, Polynomial.coeff_C_mul] at hg_ne
  have hg_coeff : ((M.submatrix id g).det).coeff d ≠ 0 := right_ne_zero_of_mul hg_ne
  refine ⟨g, ?_, hg_coeff⟩
  by_contra hnot; rw [Function.Injective] at hnot; push Not at hnot
  obtain ⟨j₁, j₂, hEq, hne⟩ := hnot
  have hdet0 : (M.submatrix id g).det = 0 := by
    rw [← Matrix.det_transpose]
    exact Matrix.detRowAlternating.map_eq_zero_of_eq ((M.submatrix id g)ᵀ)
      (by funext i; simp [hEq]) hne
  exact hg_coeff (by simp [hdet0])

/-- **Acyclic controllability rank upper bound (support-inclusion form).** Over any field `K`, if
`D` is a finite acyclic digraph and `A : Matrix V V K` satisfies
`PaperLib.Matrix.influenceDigraph A ≤ D`, then
`Matrix.controllabilityRank A (leaderInputMatrix K L) ≤ maxStemCover D L`. -/
theorem IsAcyclic.controllabilityRank_le_maxStemCover_of_influenceDigraph_le
    [Fintype V] [DecidableEq V] {D : Digraph V} (hD : D.IsAcyclic) {K : Type*} [Field K]
    (L : Finset V) {A : Matrix V V K} (hA : PaperLib.Matrix.influenceDigraph A ≤ D) :
    Matrix.controllabilityRank A (leaderInputMatrix K L) ≤ maxStemCover D L := by
  let B := leaderInputMatrix K L
  let d := Matrix.controllabilityRank A B
  let α : Matrix V (V ⊕ L) K := Matrix.fromCols 1 0
  let β : Matrix V (V ⊕ L) K := Matrix.fromCols (-A) B
  let M : Matrix V (V ⊕ L) K[X] := α.map Polynomial.C + (Polynomial.X : K[X]) • β.map Polynomial.C
  obtain ⟨g, hg_inj, hg_coeff⟩ :=
    exists_injective_minor_det_coeff_ne_zero A B (IsAcyclic.matrix_pow_card_eq_zero hD hA)
  change ((M.submatrix id g).det).coeff d ≠ 0 at hg_coeff
  rw [Matrix.det_apply, coeff_finset_sum] at hg_coeff
  obtain ⟨σ, -, hσ_ne⟩ := exists_ne_zero_of_sum_ne_zero hg_coeff
  let ψ : V → V ⊕ L := fun i ↦ g (σ.symm i)
  have hψ_inj : Function.Injective ψ := hg_inj.comp σ.symm.injective
  have hprod_ne : (∏ i : V, (Polynomial.C (α i (ψ i)) +
      Polynomial.X * Polynomial.C (β i (ψ i)))).coeff d ≠ 0 := by
    have hent : (∏ j : V, (M.submatrix id g) (σ j) j) =
        ∏ i : V, (Polynomial.C (α i (ψ i)) + Polynomial.X * Polynomial.C (β i (ψ i))) := by
      rw [← Equiv.prod_comp σ.symm]
      refine prod_congr rfl fun i _ ↦ ?_
      simp [M, ψ, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hent, Units.smul_def] at hσ_ne
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simpa [hs] using hσ_ne
  have hex_S : ∃ S : Finset V, #S = d ∧ (∀ i ∈ S, β i (ψ i) ≠ 0) ∧
      (∀ v : V, v ∉ S → α v (ψ v) ≠ 0) := by
    have hexp : (∏ i ∈ (univ : Finset V),
        (Polynomial.X * Polynomial.C (β i (ψ i)) + Polynomial.C (α i (ψ i)))).coeff d ≠ 0 := by
      simpa [add_comm] using hprod_ne
    rw [prod_add, coeff_finset_sum] at hexp
    obtain ⟨S, -, hS_ne⟩ := exists_ne_zero_of_sum_ne_zero hexp
    have hmon : (∏ i ∈ S, (Polynomial.X * Polynomial.C (β i (ψ i)))) *
          (∏ i ∈ univ \ S, Polynomial.C (α i (ψ i))) =
        Polynomial.C ((∏ i ∈ S, β i (ψ i)) * (∏ i ∈ univ \ S, α i (ψ i))) *
          Polynomial.X ^ #S := by
      rw [prod_mul_distrib, prod_const, ← map_prod Polynomial.C, ← map_prod Polynomial.C,
        mul_comm (Polynomial.X ^ #S), mul_assoc, mul_comm (Polynomial.X ^ #S), ← mul_assoc,
        ← Polynomial.C.map_mul]
    rw [hmon, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hS_ne
    by_cases hcard : d = #S
    · simp only [hcard, ↓reduceIte, mul_one] at hS_ne
      have hβS := prod_ne_zero_iff.mp (left_ne_zero_of_mul hS_ne)
      have hαS := prod_ne_zero_iff.mp (right_ne_zero_of_mul hS_ne)
      exact ⟨S, hcard.symm, hβS, fun v hv ↦ hαS v (mem_sdiff.mpr ⟨mem_univ v, hv⟩)⟩
    · simp [hcard] at hS_ne
  obtain ⟨S, hScard, hβS, hαS⟩ := hex_S
  have hfix_out : ∀ v : V, v ∉ S → ψ v = Sum.inl v := fun v hv ↦ by
    have hαv := hαS v hv
    cases hψv : ψ v with
    | inl u =>
      rw [hψv] at hαv
      have hvu : v = u := by
        by_contra hne
        simp [α, Matrix.one_apply_ne hne] at hαv
      exact congrArg Sum.inl hvu.symm
    | inr ℓ =>
      rw [hψv] at hαv
      simp [α] at hαv
  let H : Digraph V := ⟨fun u v ↦ u ∈ S ∧ v ∈ S ∧ ψ v = Sum.inl u⟩
  have hHD : H ≤ D := by
    rintro u v ⟨-, hvS, hψv⟩
    have hβv := hβS v hvS
    rw [hψv] at hβv
    have hAvu : A v u ≠ 0 := by simpa [β] using hβv
    exact hA ((PaperLib.Matrix.influenceDigraph_adj A u v).mpr hAvu)
  have hsupp : ∀ ⦃u v : V⦄, H.Adj u v → u ∈ S ∧ v ∈ S := fun _ _ h ↦ ⟨h.1, h.2.1⟩
  have hout : ∀ ⦃u v₁ v₂ : V⦄, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂ :=
    fun _ _ _ h₁ h₂ ↦ hψ_inj (h₁.2.2.trans h₂.2.2.symm)
  have hin : ∀ v ∈ S, v ∈ L ∨ ∃ u : V, H.Adj u v := fun v hvS ↦ by
    have hβv := hβS v hvS
    cases hψv : ψ v with
    | inl u =>
      refine .inr ⟨u, ?_, hvS, hψv⟩
      by_contra huS
      have hψu := hfix_out u huS
      have hvu : v = u := hψ_inj (hψv.trans hψu.symm)
      exact huS (hvu ▸ hvS)
    | inr ℓ =>
      rw [hψv] at hβv
      have hvℓ : v = ℓ.1 := by
        by_contra hne
        simp [β, B, leaderInputMatrix_apply, hne] at hβv
      exact .inl (hvℓ ▸ ℓ.2)
  obtain ⟨F, hF, hcov⟩ := IsAcyclic.exists_isDisjointStemPacking_stemPackingVertices_eq
    (hD.anti hHD) hsupp hout hin
  calc
    d = #S := hScard.symm
    _ = #(stemPackingVertices F) := congrArg Finset.card hcov.symm
    _ ≤ maxStemCover D L := card_stemPackingVertices_le_maxStemCover (hF.mono_digraph hHD)

/-- **Acyclic controllability rank upper bound.** Over any field `K`, if `D` is a finite acyclic
digraph and `A ∈ structuredMatrices D K`, then
`Matrix.controllabilityRank A (leaderInputMatrix K L) ≤ maxStemCover D L`. -/
theorem IsAcyclic.controllabilityRank_le_maxStemCover [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsAcyclic) {K : Type*} [Field K] (L : Finset V) {A : Matrix V V K}
    (hA : A ∈ structuredMatrices D K) :
    Matrix.controllabilityRank A (leaderInputMatrix K L) ≤ maxStemCover D L :=
  IsAcyclic.controllabilityRank_le_maxStemCover_of_influenceDigraph_le hD L
    (mem_structuredMatrices_iff_influenceDigraph_eq.mp hA).le

/-- Over any field `K`, the generic controllability rank of a finite acyclic digraph `D` from `L`
is at most `maxStemCover D L`. -/
theorem IsAcyclic.genericControllabilityRank_le_maxStemCover [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (K : Type*) [Field K] (L : Finset V) :
    genericControllabilityRank D K L ≤ maxStemCover D L :=
  genericControllabilityRank_le_iff.mpr fun _ hA ↦
    IsAcyclic.controllabilityRank_le_maxStemCover hD L hA

/-- **Hosoe's Generic Dimension Formula on Finite Acyclic Digraphs.** Over any infinite field `K`,
the generic controllability rank of a finite acyclic digraph `D` from leader set `L` equals the
maximum number `maxStemCover D L` of vertices covered by pairwise vertex-disjoint `L`-stems. -/
theorem IsAcyclic.genericControllabilityRank_eq_maxStemCover [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsAcyclic) (K : Type*) [Field K] [Infinite K] (L : Finset V) :
    genericControllabilityRank D K L = maxStemCover D L :=
  le_antisymm (IsAcyclic.genericControllabilityRank_le_maxStemCover hD K L)
    (maxStemCover_le_genericControllabilityRank D K L)

end AcyclicUpperBound

/-! ### Section 3: Combinatorial Fixed-Node Criterion on Acyclic Digraphs -/

/-- On any finite digraph `D`, if `S` is a maximum vertex-disjoint `L`-stem packing and `k` is not
covered by `S`, then adjoining `[k]` yields `maxStemCover D L + 1 ≤ maxStemCover D (insert k L)`.
-/
theorem maxStemCover_add_one_le_insert_of_notMem_stemPackingVertices {V : Type*} [Finite V]
    [DecidableEq V] {D : Digraph V} {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) (hmax : #(stemPackingVertices S) = maxStemCover D L)
    {k : V} (hk : k ∉ stemPackingVertices S) :
    maxStemCover D L + 1 ≤ maxStemCover D (insert k L) := by
  have hS' : IsDisjointStemPacking D (insert k L) (insert [k] S) := by
    refine ⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hne ↦ ?_⟩
    · rcases mem_insert.mp hP with rfl | hP'
      · exact isStem_singleton_of_mem D (mem_insert_self k L)
      · exact (hS.isStem hP').mono_left (subset_insert k L)
    · have hdisj_k : ∀ P ∈ S, List.Disjoint [k] P := fun P hP ↦
        (List.disjoint_singleton.mpr fun hkP ↦
          hk (mem_stemPackingVertices_iff.mpr ⟨P, hP, hkP⟩)).symm
      rcases mem_insert.mp hP₁ with rfl | hP₁' <;> rcases mem_insert.mp hP₂ with rfl | hP₂'
      · exact (hne rfl).elim
      · exact hdisj_k P₂ hP₂'
      · exact (hdisj_k P₁ hP₁').symm
      · exact hS.2 hP₁' hP₂' hne
  have hcov_eq : stemPackingVertices (insert [k] S) = insert k (stemPackingVertices S) := by
    ext v; simp
  have hcard' : #(stemPackingVertices (insert [k] S)) = maxStemCover D L + 1 := by
    rw [hcov_eq, card_insert_of_notMem hk, hmax]
  rw [← hcard']
  exact card_stemPackingVertices_le_maxStemCover hS'

section AcyclicFixedNodes
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Combinatorial Fixed-Node Criterion on Finite Acyclic Digraphs.** Over any infinite field `K`,
a vertex `k : V` of a finite acyclic digraph `D` is a fixed node of `(D, L)` if and only if
inserting `k` into `L` leaves `maxStemCover D` unchanged. -/
theorem IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq {D : Digraph V} (hD : D.IsAcyclic)
    (K : Type*) [Field K] [Infinite K] (L : Finset V) (k : V) :
    IsFixedNode D K L k ↔ maxStemCover D (insert k L) = maxStemCover D L := by
  rw [isFixedNode_iff_genericControllabilityRank_insert_eq D K L k,
    IsAcyclic.genericControllabilityRank_eq_maxStemCover hD K (insert k L),
    IsAcyclic.genericControllabilityRank_eq_maxStemCover hD K L]

/-- **Infinite-field invariance of fixed nodes on finite acyclic digraphs.** On a finite acyclic
digraph `D`, fixedness of a node `k` from `L` agrees across any two infinite fields `K₁` and `K₂`.
-/
theorem IsAcyclic.isFixedNode_iff_isFixedNode {D : Digraph V} (hD : D.IsAcyclic)
    (K₁ K₂ : Type*) [Field K₁] [Infinite K₁] [Field K₂] [Infinite K₂]
    (L : Finset V) (k : V) :
    IsFixedNode D K₁ L k ↔ IsFixedNode D K₂ L k := by
  rw [IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq hD K₁ L k,
    IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq hD K₂ L k]

/-- **Uncovered vertices are not fixed on DAGs.** On a finite acyclic digraph `D` over an infinite
field `K`, any vertex `k` omitted from a maximum vertex-disjoint `L`-stem packing `S` is not a
fixed node of `(D, L)`. -/
theorem IsAcyclic.not_isFixedNode_of_notMem_stemPackingVertices {D : Digraph V} (hD : D.IsAcyclic)
    (K : Type*) [Field K] [Infinite K] {L : Finset V} {S : Finset (List V)}
    (hS : IsDisjointStemPacking D L S) (hmax : #(stemPackingVertices S) = maxStemCover D L)
    {k : V} (hk : k ∉ stemPackingVertices S) :
    ¬ IsFixedNode D K L k := by
  rw [IsAcyclic.isFixedNode_iff_maxStemCover_insert_eq hD K L k]
  have hlt := maxStemCover_add_one_le_insert_of_notMem_stemPackingVertices hS hmax hk
  omega

/-- Every fixed node of `(D, L)` on a finite acyclic digraph `D` over an infinite field `K` belongs
to `stemPackingVertices S` for every maximum vertex-disjoint `L`-stem packing `S`. -/
theorem IsAcyclic.mem_stemPackingVertices_of_isFixedNode {D : Digraph V} (hD : D.IsAcyclic)
    {K : Type*} [Field K] [Infinite K] {L : Finset V} {k : V} (hfix : IsFixedNode D K L k)
    {S : Finset (List V)} (hS : IsDisjointStemPacking D L S)
    (hmax : #(stemPackingVertices S) = maxStemCover D L) :
    k ∈ stemPackingVertices S := by
  by_contra hk
  exact IsAcyclic.not_isFixedNode_of_notMem_stemPackingVertices hD K hS hmax hk hfix

end AcyclicFixedNodes

/-! ### Section 4: Loopless Cyclic Sharpness Counterexample -/

section CyclicSharpness

/-- The `4`-vertex loopless cyclic digraph on `Fin 4` with directed arcs `0 → 1`, `0 → 2`,
`2 → 3`, and `3 → 2`, witnessing failure of the pure stem-cover formula from leader `{0}` once
directed cycles are present. -/
@[expose] def cyclicBudFinFour : Digraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
/-- Definitional unfolding of `PaperLib.Digraph.cyclicBudFinFour`. -/
theorem cyclicBudFinFour_def :
    cyclicBudFinFour =
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩ := rfl
/-- Adjacency characterization for `PaperLib.Digraph.cyclicBudFinFour`. -/
@[simp, grind =] theorem cyclicBudFinFour_adj (u v : Fin 4) :
    cyclicBudFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := Iff.rfl
/-- Decidability of adjacency in `PaperLib.Digraph.cyclicBudFinFour`. -/
instance instDecidableRelCyclicBudFinFourAdj : DecidableRel cyclicBudFinFour.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))
/-- `cyclicBudFinFour` has no self-loops. -/
theorem cyclicBudFinFour_isLoopless : cyclicBudFinFour.IsLoopless := by
  intro v; fin_cases v <;> decide
/-- `cyclicBudFinFour` is not acyclic (`2 ↔ 3` forms a directed `2`-cycle). -/
theorem cyclicBudFinFour_not_isAcyclic : ¬ cyclicBudFinFour.IsAcyclic := fun h ↦ by
  have h23 : cyclicBudFinFour.Adj 2 3 := by decide
  have h32 : cyclicBudFinFour.Adj 3 2 := by decide
  exact h.not_transGen_self 2 ((Relation.TransGen.single h23).tail h32)
/-- `cyclicBudFinFour` is influenceable from the single leader `{0}`. -/
theorem cyclicBudFinFour_isInfluenceable : IsInfluenceable cyclicBudFinFour {0} := fun v ↦ by
  refine ⟨0, mem_singleton_self 0, ?_⟩
  fin_cases v
  · exact .refl
  · exact .single (by decide)
  · exact .single (by decide)
  · exact (Relation.ReflTransGen.single (by decide : cyclicBudFinFour.Adj 0 2)).tail (by decide)

private lemma cyclicBudFinFour_stem_length_le_three {P : List (Fin 4)}
    (hP : IsStem cyclicBudFinFour {0} P) : P.length ≤ 3 := by
  have hnd := hP.isDirectedPath.nodup
  have hlen4 : P.length ≤ 4 := by
    simpa [List.toFinset_card_of_nodup hnd] using card_le_univ P.toFinset
  by_contra hgt
  have hlen_eq : P.length = 4 := by omega
  have huniv : P.toFinset = univ := eq_univ_of_card P.toFinset
    (by rw [List.toFinset_card_of_nodup hnd, hlen_eq, Fintype.card_fin])
  have h1mem : (1 : Fin 4) ∈ P := List.mem_toFinset.mp (huniv ▸ mem_univ 1)
  obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem h1mem
  obtain ⟨ℓ, hℓ, hhead⟩ := hP.exists_head?_mem
  have hℓ0 : ℓ = 0 := mem_singleton.mp hℓ
  have hP0 : P[0]'(by omega) = 0 := by
    simpa [hℓ0, List.head?_eq_some_head hP.isDirectedPath.ne_nil, List.head_eq_getElem_zero]
      using hhead
  have _hk_ne0 : k ≠ 0 := by
    rintro rfl
    exact absurd (hk1.symm.trans hP0) (by decide)
  have hk_last : ¬ k + 1 < P.length := fun hklt ↦ by
    have hadj := List.isChain_iff_getElem.mp hP.isDirectedPath.isChain k hklt
    rw [hk1] at hadj
    generalize P[k + 1] = w at hadj
    fin_cases w <;> simp at hadj
  have hk3 : k = 3 := by omega
  have hadj_prev := List.isChain_iff_getElem.mp hP.isDirectedPath.isChain 2 (by omega)
  have hk1' : P[3]'(by omega) = 1 := by simpa [hk3] using hk1
  rw [hk1'] at hadj_prev
  have hP2_eq0 : P[2]'(by omega) = 0 := by
    generalize P[2]'(by omega) = u at hadj_prev
    fin_cases u <;> simp_all
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have h20 : (⟨2, by omega⟩ : Fin P.length) = ⟨0, by omega⟩ := hinj (hP2_eq0.trans hP0.symm)
  exact absurd (Fin.mk.inj h20) (by decide)

/-- The maximum stem-cover cardinality of `(cyclicBudFinFour, {0})` is `3`. -/
@[simp] theorem cyclicBudFinFour_maxStemCover : maxStemCover cyclicBudFinFour {0} = 3 := by
  refine le_antisymm (maxStemCover_le_iff.mpr fun S hS ↦ ?_) ?_
  · rw [hS.card_stemPackingVertices_eq_sum_length]
    have hcard : #S ≤ 1 := hS.card_le.trans_eq (by decide)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [card_eq_zero.mp h0]; simp
    · obtain ⟨P, rfl⟩ := card_eq_one.mp h1
      simpa using cyclicBudFinFour_stem_length_le_three (hS.isStem (mem_singleton_self P))
  · let P : List (Fin 4) := [0, 2, 3]
    have hstem : IsStem cyclicBudFinFour {0} P :=
      ⟨⟨by decide, by decide, by decide⟩, 0, mem_singleton_self 0, rfl⟩
    have hpack : IsDisjointStemPacking cyclicBudFinFour {0} {P} :=
      isDisjointStemPacking_singleton_iff.mpr hstem
    have hcov : #(stemPackingVertices ({P} : Finset (List (Fin 4)))) = 3 := by
      rw [hpack.card_stemPackingVertices_eq_sum_length]; decide
    exact le_of_eq_of_le hcov.symm (card_stemPackingVertices_le_maxStemCover hpack)

/-- Over every field `K`, `(cyclicBudFinFour, {0})` has full generic controllability rank `4`. -/
@[simp] theorem cyclicBudFinFour_genericControllabilityRank (K : Type*) [Field K] :
    genericControllabilityRank cyclicBudFinFour K {0} = 4 := by
  refine le_antisymm (by simpa using genericControllabilityRank_le_card cyclicBudFinFour K {0}) ?_
  let A : Matrix (Fin 4) (Fin 4) K := indicatorMatrix cyclicBudFinFour K
  let B : Matrix (Fin 4) ({0} : Finset (Fin 4)) K := leaderInputMatrix K {0}
  have hA : A ∈ structuredMatrices cyclicBudFinFour K :=
    indicatorMatrix_mem_structuredMatrices cyclicBudFinFour K
  let b₀ : Fin 4 → K := Pi.single 0 1
  let b₁ : Fin 4 → K := A *ᵥ b₀
  let b₂ : Fin 4 → K := A *ᵥ b₁
  let b₃ : Fin 4 → K := A *ᵥ b₂
  have hb₁_eq : b₁ = Pi.single 1 1 + Pi.single 2 1 := by
    ext i; fin_cases i <;> simp [b₁, b₀, A, Matrix.mulVec_single]
  have hb₂_eq : b₂ = Pi.single 3 1 := by
    ext i
    rw [show b₂ = A *ᵥ (Pi.single 1 1 + Pi.single 2 1) from congrArg (A *ᵥ ·) hb₁_eq,
      Matrix.mulVec_add]
    fin_cases i <;> simp [A, Matrix.mulVec_single]
  have hb₃_eq : b₃ = Pi.single 2 1 := by
    ext i; rw [show b₃ = A *ᵥ Pi.single 3 1 from congrArg (A *ᵥ ·) hb₂_eq]
    fin_cases i <;> simp [A, Matrix.mulVec_single]
  have hstep {x : Fin 4 → K} (hx : x ∈ Matrix.controllabilitySubspace A B) :
      A *ᵥ x ∈ Matrix.controllabilitySubspace A B := by
    rw [Matrix.controllabilitySubspace_eq_reachableSubmodule] at hx ⊢
    exact Matrix.map_mulVecLin_reachableSubmodule_le A B ⟨x, hx, rfl⟩
  have hb₀_mem : b₀ ∈ Matrix.controllabilitySubspace A B :=
    single_mem_controllabilitySubspace_leaderInputMatrix_of_mem A (mem_singleton_self 0)
  have hb₁_mem : b₁ ∈ Matrix.controllabilitySubspace A B := hstep hb₀_mem
  have hb₂_mem : b₂ ∈ Matrix.controllabilitySubspace A B := hstep hb₁_mem
  have hb₃_mem : b₃ ∈ Matrix.controllabilitySubspace A B := hstep hb₂_mem
  have htop : Matrix.controllabilitySubspace A B = ⊤ := by
    rw [Submodule.eq_top_iff']; intro x
    have he1 : Pi.single (1 : Fin 4) (1 : K) ∈ Matrix.controllabilitySubspace A B := by
      have hsub := sub_mem hb₁_mem hb₃_mem
      rwa [hb₁_eq, hb₃_eq, add_sub_cancel_right] at hsub
    have hexp : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 +
        x 3 • Pi.single 3 1 := by ext i; fin_cases i <;> simp
    rw [hexp]
    exact add_mem (add_mem (add_mem
      (Submodule.smul_mem _ _ hb₀_mem) (Submodule.smul_mem _ _ he1))
      (Submodule.smul_mem _ _ (hb₃_eq ▸ hb₃_mem)))
      (Submodule.smul_mem _ _ (hb₂_eq ▸ hb₂_mem))
  have hrank : Matrix.controllabilityRank A B = 4 := by
    simpa using (Matrix.controllabilityRank_eq_card_iff_subspace_eq_top A B).mpr htop
  exact le_of_eq_of_le hrank.symm (controllabilityRank_le_genericControllabilityRank hA)

/-- Over every field `K`,
`maxStemCover cyclicBudFinFour {0} < genericControllabilityRank cyclicBudFinFour K {0}`, showing
`IsAcyclic` cannot be dropped in Hosoe's pure stem-cover formula. -/
theorem cyclicBudFinFour_maxStemCover_lt_genericControllabilityRank (K : Type*) [Field K] :
    maxStemCover cyclicBudFinFour {0} < genericControllabilityRank cyclicBudFinFour K {0} := by
  simp

/-- **Bundled cyclic sharpness witness.** `cyclicBudFinFour` is loopless, non-acyclic, and
influenceable from `{0}`, with `maxStemCover = 3 < 4 = genericControllabilityRank` over every field
`K`. -/
private theorem cyclicBudFinFour_witness (K : Type*) [Field K] :
    cyclicBudFinFour.IsLoopless ∧
      ¬ cyclicBudFinFour.IsAcyclic ∧
      IsInfluenceable cyclicBudFinFour {0} ∧
      maxStemCover cyclicBudFinFour {0} = 3 ∧
      genericControllabilityRank cyclicBudFinFour K {0} = 4 :=
  ⟨cyclicBudFinFour_isLoopless,
    cyclicBudFinFour_not_isAcyclic,
    cyclicBudFinFour_isInfluenceable,
    cyclicBudFinFour_maxStemCover,
    cyclicBudFinFour_genericControllabilityRank K⟩

end CyclicSharpness

end PaperLib.Digraph
