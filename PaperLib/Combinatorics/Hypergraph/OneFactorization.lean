/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Hypergraph.Transversal

import Mathlib.Data.Finset.Powerset

/-!
# Hypergraph Factors, 1-Factorizations, and Complete Level Hypergraphs

This module develops (under standard Lean axioms) `ℓ`-factors, `1`-factors (spanning perfect
matchings), `ℓ`-factorizations, `1`-factorizations, and complete level hypergraphs
`PaperLib.Hypergraph.completeLayers` and `PaperLib.Hypergraph.completeUpTo` on set-based
undirected hypergraphs (`Hypergraph V`), together with isomorphism invariance, double-counting
formulas for `1`-factorizations of complete level hypergraphs, and the multilevel one-factorization
dichotomy conjecture.

## Main definitions

- `PaperLib.Hypergraph.IsFactor`, `PaperLib.Hypergraph.IsOneFactor`,
  `PaperLib.Hypergraph.IsFactorization`, `PaperLib.Hypergraph.IsOneFactorization`,
  `PaperLib.Hypergraph.IsFactorable`, `PaperLib.Hypergraph.IsOneFactorable`:
  `ℓ`-factors (spanning subhypergraphs covering every vertex in `V(H)` in exactly `ℓ` edges),
  `1`-factors (spanning perfect matchings), edge-partition factorizations, and factorability.
- `PaperLib.Hypergraph.completeLayers`, `PaperLib.Hypergraph.completeUpTo`:
  complete hypergraphs on a vertex set consisting of all finite subsets with cardinality in a given
  family `L : Set ℕ` or in `Set.Icc 1 k`.
- `PaperLib.Hypergraph.MultilevelOneFactorizationConjecture`: the conjectured congruence dichotomy
  for `1`-factorability of `completeLayers (Set.univ : Set (Fin n)) L` for sufficiently large `n`.

## Main results

- `PaperLib.Hypergraph.isFactor_one_iff_isOneFactor`,
  `PaperLib.Hypergraph.isFactorization_one_iff_isOneFactorization`:
  characterizations relating `1`-factors and `1`-factorizations to matching covers.
- `PaperLib.Hypergraph.IsOneFactorization.card_eq_incEdges_ncard`,
  `PaperLib.Hypergraph.IsOneFactorization.card_completeLayers_eq_sum`,
  `PaperLib.Hypergraph.IsOneFactorization.card_completeLayers_singleton_eq_choose`:
  double-counting the number of `1`-factors in a `1`-factorization of `completeLayers S L`.
- `PaperLib.Hypergraph.IsOneFactor.image_equiv`,
  `PaperLib.Hypergraph.IsOneFactorization.image_equiv`,
  `PaperLib.Hypergraph.IsOneFactorable.image_equiv`,
  `PaperLib.Hypergraph.completeLayers_image_equiv`,
  `PaperLib.Hypergraph.completeLayers_univ_isOneFactorable_iff`:
  transport and invariance of `1`-factors, `1`-factorizations, and `1`-factorability
  under vertex bijections.

## References

- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, Amsterdam (1989),
  `doi:10.1016/s0924-6509(08)x7007-2`.
- A. Bretto, *Hypergraph Theory*, Springer, Cham (2013), `doi:10.1007/978-3-319-00080-0`.
- C. J. Colbourn and A. Rosa, *Triple Systems*, Oxford University Press, Oxford (1999),
  `doi:10.1093/oso/9780198535768.001.0001`.
- Z. Füredi, *Matchings and covers in hypergraphs*, Graphs and Combinatorics **4** (1988), no. 1,
  115–206, `doi:10.1007/bf01864160`.

## Tags

hypergraph, 1-factor, 1-factorization, complete level hypergraph, Baranyai
-/

public section

open scoped Finset

namespace PaperLib.Hypergraph

open _root_.Hypergraph

section Factors

variable {V : Type*}

/-- A spanning subhypergraph `F` is an *`ℓ`-factor* of `H` if `V(F) = V(H)`, `E(F) ⊆ E(H)`, and
every vertex `v ∈ V(H)` is contained in finitely many, and precisely `ℓ`, edges of `F`. -/
@[expose]
def IsFactor (H F : _root_.Hypergraph V) (ℓ : ℕ) : Prop :=
  V(F) = V(H) ∧ E(F) ⊆ E(H) ∧ ∀ v ∈ V(H), (F.incEdges v).Finite ∧ F.degree v = ℓ

/-- Logical characterization of `PaperLib.Hypergraph.IsFactor`. -/
theorem isFactor_iff {H F : _root_.Hypergraph V} {ℓ : ℕ} :
    IsFactor H F ℓ ↔
      V(F) = V(H) ∧ E(F) ⊆ E(H) ∧ ∀ v ∈ V(H), (F.incEdges v).Finite ∧ F.degree v = ℓ :=
  Iff.rfl

/-- An `ℓ`-factor `F` of `H` has the same vertex set as `H`. -/
theorem IsFactor.vertexSet_eq {H F : _root_.Hypergraph V} {ℓ : ℕ} (hF : IsFactor H F ℓ) :
    V(F) = V(H) :=
  hF.1

/-- The hyperedge set of an `ℓ`-factor `F` of `H` is contained in `E(H)`. -/
theorem IsFactor.edgeSet_subset {H F : _root_.Hypergraph V} {ℓ : ℕ} (hF : IsFactor H F ℓ) :
    E(F) ⊆ E(H) :=
  hF.2.1

/-- Every vertex `v ∈ V(H)` is incident to only finitely many edges of an `ℓ`-factor `F`. -/
theorem IsFactor.finite_incEdges {H F : _root_.Hypergraph V} {ℓ : ℕ} (hF : IsFactor H F ℓ)
    {v : V} (hv : v ∈ V(H)) : (F.incEdges v).Finite :=
  (hF.2.2 v hv).1

/-- An `ℓ`-factor of `H` is a subhypergraph of `H`. -/
theorem IsFactor.isSubhypergraph {H F : _root_.Hypergraph V} {ℓ : ℕ} (hF : IsFactor H F ℓ) :
    F.IsSubhypergraph H :=
  ⟨hF.1.le, hF.2.1⟩

/-- Every vertex in `V(H)` has degree `ℓ` in an `ℓ`-factor `F`. -/
theorem IsFactor.degree_eq {H F : _root_.Hypergraph V} {ℓ : ℕ} (hF : IsFactor H F ℓ)
    {v : V} (hv : v ∈ V(H)) : F.degree v = ℓ :=
  (hF.2.2 v hv).2

/-- A hyperedge family `M : Set (Set V)` is a *`1`-factor* (perfect matching) of `H` if `M` is a
matching of `H` (`M ⊆ E(H)` and `M.Pairwise Disjoint`) whose union covers `V(H)`. -/
@[expose]
def IsOneFactor (H : _root_.Hypergraph V) (M : Set (Set V)) : Prop :=
  H.IsMatching M ∧ ⋃₀ M = V(H)

/-- Logical characterization of `PaperLib.Hypergraph.IsOneFactor`. -/
@[grind =]
theorem isOneFactor_iff {H : _root_.Hypergraph V} {M : Set (Set V)} :
    IsOneFactor H M ↔ H.IsMatching M ∧ ⋃₀ M = V(H) := Iff.rfl

/-- Every `1`-factor of `H` is a matching of `H`. -/
theorem IsOneFactor.isMatching {H : _root_.Hypergraph V} {M : Set (Set V)}
    (hM : IsOneFactor H M) : H.IsMatching M :=
  hM.1

/-- The hyperedges of a `1`-factor cover the entire vertex set `V(H)`. -/
theorem IsOneFactor.sUnion_eq {H : _root_.Hypergraph V} {M : Set (Set V)}
    (hM : IsOneFactor H M) : ⋃₀ M = V(H) :=
  hM.2

/-- Every vertex `v ∈ V(H)` belongs to a unique hyperedge of a `1`-factor `M`. -/
theorem IsOneFactor.existsUnique_mem {H : _root_.Hypergraph V} {M : Set (Set V)}
    (hM : IsOneFactor H M) {v : V} (hv : v ∈ V(H)) : ∃! e ∈ M, v ∈ e := by
  have hv' : v ∈ ⋃₀ M := hM.2 ▸ hv
  obtain ⟨e, heM, hve⟩ := Set.mem_sUnion.mp hv'
  refine ⟨e, ⟨heM, hve⟩, fun e' ⟨he'M, hve'⟩ ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hM.1.2 he'M heM hne) hve' hve

/-- Equivalent characterization of `1`-factors via `Set.Pairwise Disjoint`, covering `V(H)`, and
containment in `E(H)`. -/
theorem isOneFactor_iff_existsUnique {H : _root_.Hypergraph V} {M : Set (Set V)} :
    IsOneFactor H M ↔ M ⊆ E(H) ∧ ∀ v ∈ V(H), ∃! e ∈ M, v ∈ e := by
  constructor
  · intro hM
    exact ⟨hM.1.1, fun v hv ↦ hM.existsUnique_mem hv⟩
  · rintro ⟨hME, huniq⟩
    refine ⟨⟨hME, fun e₁ he₁ e₂ he₂ hne ↦ Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_⟩, ?_⟩
    · have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet (hME he₁) hv₁
      obtain ⟨e₀, _, he₀uniq⟩ := huniq v hvV
      exact hne ((he₀uniq e₁ ⟨he₁, hv₁⟩).trans (he₀uniq e₂ ⟨he₂, hv₂⟩).symm)
    · refine Set.Subset.antisymm (Set.sUnion_subset fun e he ↦ H.subset_vertexSet_of_mem_edgeSet
        (hME he)) fun v hv ↦ ?_
      obtain ⟨e, ⟨heM, hve⟩, _⟩ := huniq v hv
      exact Set.mem_sUnion_of_mem hve heM

/-- The `1`-factor condition `IsFactor H F 1` holds if and only if `V(F) = V(H)` and `E(F)` is a
`1`-factor (`IsOneFactor H E(F)`). -/
theorem isFactor_one_iff_isOneFactor {H F : _root_.Hypergraph V} :
    IsFactor H F 1 ↔ V(F) = V(H) ∧ IsOneFactor H E(F) := by
  constructor
  · intro hF
    refine ⟨hF.1, isOneFactor_iff_existsUnique.mpr ⟨hF.2.1, fun v hv ↦ ?_⟩⟩
    obtain ⟨_, hdeg⟩ := hF.2.2 v hv
    rw [degree_def, Set.ncard_eq_one] at hdeg
    obtain ⟨e, he⟩ := hdeg
    have heinc : e ∈ F.incEdges v := by rw [he]; exact Set.mem_singleton e
    refine ⟨e, ⟨heinc.1, heinc.2⟩, fun e' ⟨he'E, hve'⟩ ↦ ?_⟩
    have he'inc : e' ∈ F.incEdges v := ⟨he'E, hve'⟩
    rw [he, Set.mem_singleton_iff] at he'inc
    exact he'inc
  · rintro ⟨hV, hM⟩
    refine ⟨hV, hM.1.1, fun v hv ↦ ?_⟩
    obtain ⟨e, ⟨heE, hve⟩, heuniq⟩ := hM.existsUnique_mem hv
    have hinc : F.incEdges v = {e} := by
      ext e'
      simp only [mem_incEdges_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ heuniq e' h, fun h ↦ h ▸ ⟨heE, hve⟩⟩
    rw [degree_def, hinc]
    exact ⟨Set.finite_singleton e, Set.ncard_singleton e⟩

/-- An indexed family `F : ι → Set (Set V)` is an *`ℓ`-factorization* (for subhypergraphs
`H.spanningSub (F i)`) of `H` if each `H.spanningSub (F i)` is an `ℓ`-factor of `H`, distinct
edge classes `F i` are disjoint, and `⋃ i, F i = E(H)`. -/
@[expose]
def IsFactorization (H : _root_.Hypergraph V) (ℓ : ℕ) {ι : Type*}
    (F : ι → Set (Set V)) : Prop :=
  (∀ i, IsFactor H (H.spanningSub (F i)) ℓ) ∧
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ (⋃ i, F i) = E(H)

/-- Logical characterization of `PaperLib.Hypergraph.IsFactorization`. -/
theorem isFactorization_iff {H : _root_.Hypergraph V} {ℓ : ℕ} {ι : Type*}
    {F : ι → Set (Set V)} :
    IsFactorization H ℓ F ↔
      (∀ i, IsFactor H (H.spanningSub (F i)) ℓ) ∧
        Pairwise (fun i j ↦ Disjoint (F i) (F j)) ∧ (⋃ i, F i) = E(H) := Iff.rfl

/-- Every class `F i` of an `ℓ`-factorization induces an `ℓ`-factor `H.spanningSub (F i)`. -/
theorem IsFactorization.isFactor {H : _root_.Hypergraph V} {ℓ : ℕ} {ι : Type*}
    {F : ι → Set (Set V)} (hF : IsFactorization H ℓ F) (i : ι) :
    IsFactor H (H.spanningSub (F i)) ℓ :=
  hF.1 i

/-- Distinct classes in an `ℓ`-factorization are hyperedge-disjoint. -/
theorem IsFactorization.pairwise_disjoint {H : _root_.Hypergraph V} {ℓ : ℕ} {ι : Type*}
    {F : ι → Set (Set V)} (hF : IsFactorization H ℓ F) :
    Pairwise (fun i j ↦ Disjoint (F i) (F j)) :=
  hF.2.1

/-- The classes of an `ℓ`-factorization partition `E(H)`. -/
theorem IsFactorization.iUnion_eq {H : _root_.Hypergraph V} {ℓ : ℕ} {ι : Type*}
    {F : ι → Set (Set V)} (hF : IsFactorization H ℓ F) : (⋃ i, F i) = E(H) :=
  hF.2.2

/-- An indexed family `M : ι → Set (Set V)` is a *`1`-factorization* of `H` if each `M i` is a
`1`-factor of `H`, distinct factors are hyperedge-disjoint, and `⋃ i, M i = E(H)`. -/
@[expose]
def IsOneFactorization (H : _root_.Hypergraph V) {ι : Type*} (M : ι → Set (Set V)) : Prop :=
  (∀ i, IsOneFactor H (M i)) ∧
    Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ (⋃ i, M i) = E(H)

/-- Logical characterization of `PaperLib.Hypergraph.IsOneFactorization`. -/
theorem isOneFactorization_iff {H : _root_.Hypergraph V} {ι : Type*} {M : ι → Set (Set V)} :
    IsOneFactorization H M ↔
      (∀ i, IsOneFactor H (M i)) ∧
        Pairwise (fun i j ↦ Disjoint (M i) (M j)) ∧ (⋃ i, M i) = E(H) := Iff.rfl

/-- Every component `M i` of a `1`-factorization is a `1`-factor of `H`. -/
theorem IsOneFactorization.isOneFactor {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) (i : ι) : IsOneFactor H (M i) :=
  hM.1 i

/-- Distinct factors in a `1`-factorization are hyperedge-disjoint. -/
theorem IsOneFactorization.pairwise_disjoint {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) :
    Pairwise (fun i j ↦ Disjoint (M i) (M j)) :=
  hM.2.1

/-- The factors of a `1`-factorization cover `E(H)`. -/
theorem IsOneFactorization.iUnion_eq {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) : (⋃ i, M i) = E(H) :=
  hM.2.2

/-- Equivalence between `IsFactorization H 1 M` and `IsOneFactorization H M`. -/
theorem isFactorization_one_iff_isOneFactorization {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} :
    IsFactorization H 1 M ↔ IsOneFactorization H M := by
  simp only [isFactorization_iff, isOneFactorization_iff, isFactor_one_iff_isOneFactor,
    spanningSub_vertexSet, spanningSub_edgeSet, true_and]
  refine and_congr_left fun ⟨_, hunion⟩ ↦ forall_congr' fun i ↦ ?_
  have hsub : M i ⊆ E(H) := fun _ he ↦ hunion ▸ Set.mem_iUnion_of_mem i he
  rw [Set.inter_eq_self_of_subset_left hsub]

/-- Reindexing a `1`-factorization along an equivalence of index types. -/
theorem IsOneFactorization.comp_equiv {H : _root_.Hypergraph V} {ι ι' : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) (e : ι' ≃ ι) :
    IsOneFactorization H (M ∘ e) := by
  refine ⟨fun i ↦ hM.1 (e i), fun i j hij ↦ hM.2.1 (e.injective.ne hij), ?_⟩
  rw [← hM.2.2]
  ext s
  simp only [Set.mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨e.symm i, by simpa using hi⟩⟩

/-- Every hyperedge `e ∈ E(H)` belongs to a unique `1`-factor in a `1`-factorization. -/
theorem IsOneFactorization.existsUnique_mem {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) {e : Set V} (he : e ∈ E(H)) :
    ∃! i : ι, e ∈ M i := by
  have he' : e ∈ ⋃ i, M i := hM.2.2 ▸ he
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp he'
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (hM.2.1 hne) hj hi

/-- A hypergraph `H` is *`ℓ`-factorable* if it admits a finite-indexed `ℓ`-factorization. -/
@[expose]
def IsFactorable (H : _root_.Hypergraph V) (ℓ : ℕ) : Prop :=
  ∃ (m : ℕ) (F : Fin m → Set (Set V)), IsFactorization H ℓ F

/-- Logical characterization of `PaperLib.Hypergraph.IsFactorable`. -/
theorem isFactorable_iff {H : _root_.Hypergraph V} {ℓ : ℕ} :
    IsFactorable H ℓ ↔ ∃ (m : ℕ) (F : Fin m → Set (Set V)), IsFactorization H ℓ F := Iff.rfl

/-- A hypergraph `H` is *`1`-factorable* if it admits a finite-indexed `1`-factorization. -/
@[expose]
def IsOneFactorable (H : _root_.Hypergraph V) : Prop :=
  ∃ (m : ℕ) (M : Fin m → Set (Set V)), IsOneFactorization H M

/-- Logical characterization of `PaperLib.Hypergraph.IsOneFactorable`. -/
theorem isOneFactorable_iff {H : _root_.Hypergraph V} :
    IsOneFactorable H ↔ ∃ (m : ℕ) (M : Fin m → Set (Set V)), IsOneFactorization H M := Iff.rfl

/-- Any `1`-factorization indexed by a finite type `ι` witnesses `IsOneFactorable H`. -/
theorem IsOneFactorization.isOneFactorable {H : _root_.Hypergraph V} {ι : Type*} [Finite ι]
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) : IsOneFactorable H := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact ⟨Fintype.card ι, M ∘ (Fintype.equivFin ι).symm, hM.comp_equiv (Fintype.equivFin ι).symm⟩

/-- On a hypergraph `H` with vertex `v ∈ V(H)`, any `1`-factorization `M` indexed by a finite
type `ι` has cardinality equal to `(H.incEdges v).ncard`. -/
theorem IsOneFactorization.card_eq_incEdges_ncard {H : _root_.Hypergraph V} {ι : Type*} [Fintype ι]
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) {v : V} (hv : v ∈ V(H)) :
    Fintype.card ι = (H.incEdges v).ncard := by
  classical
  have hmem : ∀ i : ι, ∃! e ∈ M i, v ∈ e := fun i ↦ (hM.1 i).existsUnique_mem hv
  let φ : ι → H.incEdges v := fun i ↦
    ⟨(hmem i).choose, (hM.1 i).1.1 (hmem i).choose_spec.1.1, (hmem i).choose_spec.1.2⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun i j hij ↦ ?_, fun ⟨e, heE, hve⟩ ↦ ?_⟩
    · have hi : (φ i : Set V) ∈ M i := (hmem i).choose_spec.1.1
      have hj : (φ i : Set V) ∈ M j := Subtype.ext_iff.mp hij ▸ (hmem j).choose_spec.1.1
      by_contra hne
      exact Set.disjoint_left.mp (hM.2.1 hne) hi hj
    · obtain ⟨i, hiM, _⟩ := hM.existsUnique_mem heE
      refine ⟨i, Subtype.ext ((hmem i).choose_spec.2 e ⟨hiM, hve⟩).symm⟩
  have hcard : Nat.card ι = Nat.card (H.incEdges v) := Nat.card_eq_of_bijective φ hbij
  rw [Nat.card_eq_fintype_card] at hcard
  exact hcard.trans (Set.ncard_def (H.incEdges v)).symm

end Factors

section CompleteLevelHypergraphs

variable {V W : Type*}

/-- The complete level hypergraph on vertex set `S : Set V` whose hyperedges are all finite
subsets `e ⊆ S` with `e.ncard ∈ L` (`L : Set ℕ`). Note that for `0 ∉ L`, all hyperedges are
nonempty. -/
@[expose]
def completeLayers (S : Set V) (L : Set ℕ) : _root_.Hypergraph V where
  vertexSet := S
  edgeSet := {e : Set V | e ⊆ S ∧ e.Finite ∧ e.ncard ∈ L}
  subset_vertexSet_of_mem_edgeSet' _ he := he.1

/-- The vertex set of `completeLayers S L` is `S`. -/
@[simp]
theorem completeLayers_vertexSet (S : Set V) (L : Set ℕ) :
    V(completeLayers S L) = S := rfl

/-- Membership characterization for hyperedges of `completeLayers S L`. -/
@[grind =]
theorem mem_completeLayers_edgeSet_iff {S : Set V} {L : Set ℕ} {e : Set V} :
    e ∈ E(completeLayers S L) ↔ e ⊆ S ∧ e.Finite ∧ e.ncard ∈ L := Iff.rfl

/-- Every hyperedge of `completeLayers S L` is a subset of `S`. -/
theorem subset_of_mem_completeLayers_edgeSet {S : Set V} {L : Set ℕ} {e : Set V}
    (he : e ∈ E(completeLayers S L)) : e ⊆ S :=
  he.1

/-- Every hyperedge of `completeLayers S L` is finite. -/
theorem finite_of_mem_completeLayers_edgeSet {S : Set V} {L : Set ℕ} {e : Set V}
    (he : e ∈ E(completeLayers S L)) : e.Finite :=
  he.2.1

/-- Every hyperedge of `completeLayers S L` has cardinality in `L`. -/
theorem ncard_mem_of_mem_completeLayers_edgeSet {S : Set V} {L : Set ℕ} {e : Set V}
    (he : e ∈ E(completeLayers S L)) : e.ncard ∈ L :=
  he.2.2

/-- `completeLayers S ∅` equals `trivialOn S`. -/
@[simp]
theorem completeLayers_empty (S : Set V) : completeLayers S ∅ = trivialOn S := by
  ext <;> simp [mem_completeLayers_edgeSet_iff]

/-- When `0 ∉ L`, `completeLayers S L` has nonempty hyperedges. -/
theorem completeLayers_hasNonemptyEdges {S : Set V} {L : Set ℕ} (h0 : 0 ∉ L) :
    (completeLayers S L).HasNonemptyEdges := by
  intro e he
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact h0 (by simpa using he.2.2)

/-- `completeLayers S {k}` is `k`-uniform. -/
theorem completeLayers_singleton_isUniform (S : Set V) (k : ℕ) :
    (completeLayers S {k}).IsUniform k :=
  fun _ he ↦ ⟨he.2.1, he.2.2⟩

/-- When `V` is a `Fintype`, `completeLayers Set.univ {k}` agrees with
`(TauCeti.UniformHypergraph.complete k V).toHypergraph`. -/
theorem completeLayers_singleton_univ_eq_tauCeti [Fintype V] (k : ℕ) :
    completeLayers (Set.univ : Set V) {k} =
      (TauCeti.UniformHypergraph.complete k V).toHypergraph := by
  ext e
  · simp
  · simp only [mem_completeLayers_edgeSet_iff, Set.subset_univ, Set.mem_singleton_iff, true_and,
      TauCeti.UniformHypergraph.toHypergraph_edgeSet, TauCeti.UniformHypergraph.mem_edges_complete,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hfin, hcard⟩
      exact ⟨hfin.toFinset, by simpa [Set.ncard_eq_toFinset_card e hfin] using hcard,
        Set.Finite.coe_toFinset hfin⟩
    · rintro ⟨f, hcard, rfl⟩
      exact ⟨f.finite_toSet, by simpa [Set.ncard_coe_finset] using hcard⟩

/-- The complete non-uniform hypergraph `K_S^{\le k}` on `S : Set V`, whose hyperedges are all
nonempty finite subsets of `S` of cardinality at most `k` (`1 ≤ |e| ≤ k`). -/
@[expose]
def completeUpTo (S : Set V) (k : ℕ) : _root_.Hypergraph V :=
  completeLayers S (Set.Icc 1 k)

/-- Definitional identification of `completeUpTo S k` with `completeLayers S (Set.Icc 1 k)`. -/
theorem completeUpTo_def (S : Set V) (k : ℕ) :
    completeUpTo S k = completeLayers S (Set.Icc 1 k) := rfl

/-- The vertex set of `completeUpTo S k` is `S`. -/
@[simp]
theorem completeUpTo_vertexSet (S : Set V) (k : ℕ) :
    V(completeUpTo S k) = S := rfl

/-- Membership characterization for hyperedges of `completeUpTo S k`. -/
@[grind =]
theorem mem_completeUpTo_edgeSet_iff {S : Set V} {k : ℕ} {e : Set V} :
    e ∈ E(completeUpTo S k) ↔ e ⊆ S ∧ e.Finite ∧ 1 ≤ e.ncard ∧ e.ncard ≤ k := by
  simp [completeUpTo_def, mem_completeLayers_edgeSet_iff]

/-- `completeUpTo S 0` equals `trivialOn S`. -/
@[simp]
theorem completeUpTo_zero (S : Set V) : completeUpTo S 0 = trivialOn S := by
  ext <;> simp only [completeUpTo_vertexSet, trivialOn_vertexSet, mem_completeUpTo_edgeSet_iff,
    nonpos_iff_eq_zero, trivialOn_edgeSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ _ h1 h0
  omega

/-- Every hyperedge of `completeUpTo S k` is nonempty. -/
theorem completeUpTo_hasNonemptyEdges (S : Set V) (k : ℕ) :
    (completeUpTo S k).HasNonemptyEdges :=
  completeLayers_hasNonemptyEdges (by simp)

/-- On a finite vertex type `V`, `(completeLayers Set.univ L).incEdges v` has cardinality
`∑ j ∈ L, (Fintype.card V - 1).choose (j - 1)` when `0 ∉ L`. -/
theorem card_incEdges_completeLayers [Fintype V] {L : Finset ℕ} (h0 : 0 ∉ L) (v : V) :
    ((completeLayers (Set.univ : Set V) (L : Set ℕ)).incEdges v).ncard =
      ∑ j ∈ L, (Fintype.card V - 1).choose (j - 1) := by
  classical
  -- Step 1: Identify `(completeLayers Set.univ L).incEdges v` with the finset `E_v`.
  let E_v : Finset (Finset V) :=
    (Finset.univ.powerset.filter fun e : Finset V ↦ v ∈ e ∧ e.card ∈ L)
  have himg : (completeLayers (Set.univ : Set V) (L : Set ℕ)).incEdges v =
      (fun e : Finset V ↦ (e : Set V)) '' (E_v : Set (Finset V)) := by
    ext e
    simp only [mem_incEdges_iff, mem_completeLayers_edgeSet_iff, Set.subset_univ, true_and,
      Finset.mem_coe, Set.mem_image, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      E_v]
    constructor
    · rintro ⟨⟨hfin, hcard⟩, hv⟩
      exact ⟨hfin.toFinset, ⟨(Set.Finite.mem_toFinset hfin).mpr hv,
        by simpa [Set.ncard_eq_toFinset_card _ hfin] using hcard⟩, Set.Finite.coe_toFinset hfin⟩
    · rintro ⟨f, ⟨hvf, hcard⟩, rfl⟩
      exact ⟨⟨f.finite_toSet, by simpa [Set.ncard_coe_finset] using hcard⟩, Finset.mem_coe.mp hvf⟩
  rw [himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  -- Step 2: Partition `E_v` by edge cardinality `j ∈ L` and remove `v`.
  have hpart : E_v = L.biUnion fun j ↦ (Finset.univ.erase v).powersetCard (j - 1) |>.image
      (insert v) := by
    ext e
    simp only [E_v, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase]
    constructor
    · rintro ⟨hve, heL⟩
      refine ⟨e.card, heL, e.erase v, ⟨Finset.notMem_erase v e, ?_⟩, Finset.insert_erase hve⟩
      rw [Finset.card_erase_of_mem hve]
    · rintro ⟨j, hjL, t, ⟨hvnt, htcard⟩, hte⟩
      rw [← hte]
      refine ⟨Finset.mem_insert_self v t, ?_⟩
      have hj0 : 0 < j := Nat.pos_of_ne_zero fun hj ↦ h0 (hj ▸ hjL)
      rw [Finset.card_insert_of_notMem hvnt, htcard, Nat.sub_add_cancel hj0]
      exact hjL
  -- Step 3: Count each disjoint fiber via `Finset.card_powersetCard`.
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_image_of_injOn]
    · rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ]
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_erase] at ha hb
      have h1 : (insert v a).erase v = a := Finset.erase_insert ha.1.2
      have h2 : (insert v b).erase v = b := Finset.erase_insert hb.1.2
      rw [← h1, ← h2, hab]
  · intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_erase] at he₁ he₂
    obtain ⟨t₁, ⟨⟨_, ht₁v⟩, hc₁⟩, hte₁⟩ := he₁
    obtain ⟨t₂, ⟨⟨_, ht₂v⟩, hc₂⟩, hte₂⟩ := he₂
    have hj₁0 : 0 < j₁ := Nat.pos_of_ne_zero fun hj ↦ h0 (hj ▸ hj₁)
    have hj₂0 : 0 < j₂ := Nat.pos_of_ne_zero fun hj ↦ h0 (hj ▸ hj₂)
    have hcard : (insert v t₁).card = (insert v t₂).card := by rw [hte₁, hte₂]
    rw [Finset.card_insert_of_notMem ht₁v, Finset.card_insert_of_notMem ht₂v, hc₁, hc₂,
      Nat.sub_add_cancel hj₁0, Nat.sub_add_cancel hj₂0] at hcard
    exact hne hcard

/-- Any `1`-factorization of `completeLayers (Set.univ : Set V) L` on a nonempty finite vertex
type `V` (`0 ∉ L`) uses exactly `∑ j ∈ L, (Fintype.card V - 1).choose (j - 1)` `1`-factors. -/
theorem IsOneFactorization.card_completeLayers_eq_sum [Fintype V] [Nonempty V]
    {L : Finset ℕ} (h0 : 0 ∉ L) {ι : Type*} [Fintype ι] {M : ι → Set (Set V)}
    (hM : IsOneFactorization (completeLayers (Set.univ : Set V) (L : Set ℕ)) M) :
    Fintype.card ι = ∑ j ∈ L, (Fintype.card V - 1).choose (j - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [hM.card_eq_incEdges_ncard (Set.mem_univ v), card_incEdges_completeLayers h0 v]

/-- Any `1`-factorization of `completeLayers (Set.univ : Set V) {k}` on a nonempty finite vertex
type `V` (`0 < k`) uses `(Fintype.card V - 1).choose (k - 1)` `1`-factors. -/
theorem IsOneFactorization.card_completeLayers_singleton_eq_choose [Fintype V] [Nonempty V]
    {k : ℕ} (hk : 0 < k) {ι : Type*} [Fintype ι] {M : ι → Set (Set V)}
    (hM : IsOneFactorization (completeLayers (Set.univ : Set V) {k}) M) :
    Fintype.card ι = (Fintype.card V - 1).choose (k - 1) := by
  have hM' :
      IsOneFactorization (completeLayers (Set.univ : Set V) (({k} : Finset ℕ) : Set ℕ)) M := by
    simpa using hM
  have h0 : 0 ∉ ({k} : Finset ℕ) := by
    rw [Finset.mem_singleton]
    exact hk.ne
  simpa using hM'.card_completeLayers_eq_sum h0

end CompleteLevelHypergraphs

section Transport

variable {V W : Type*}

/-- Transporting `IsOneFactor` across a vertex bijection `e : V ≃ W`. -/
theorem IsOneFactor.image_equiv {H : _root_.Hypergraph V} {M : Set (Set V)}
    (hM : IsOneFactor H M) (e : V ≃ W) :
    IsOneFactor (H.image e) ((Set.image e) '' M) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨s, hM.1.1 hs, rfl⟩
  · rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hne
    have hsne : s₁ ≠ s₂ := fun h ↦ hne (congrArg (Set.image e) h)
    exact Set.disjoint_image_of_injective e.injective (hM.1.2 hs₁ hs₂ hsne)
  · ext w
    obtain ⟨v, rfl⟩ := e.surjective w
    simp only [image_vertexSet, Set.mem_image, Set.mem_sUnion, exists_exists_and_eq_and]
    constructor
    · rintro ⟨s, hsM, x, hxs, hxw⟩
      have hx : x = v := e.injective hxw
      exact ⟨v, hM.2 ▸ Set.mem_sUnion_of_mem (hx ▸ hxs) hsM, rfl⟩
    · rintro ⟨v', hv', hev⟩
      have hv'U : v' ∈ ⋃₀ M := hM.2 ▸ hv'
      obtain ⟨s, hsM, hvs⟩ := Set.mem_sUnion.mp hv'U
      exact ⟨s, hsM, v', hvs, hev⟩

/-- Transporting `IsOneFactorization` across a vertex bijection `e : V ≃ W`. -/
theorem IsOneFactorization.image_equiv {H : _root_.Hypergraph V} {ι : Type*}
    {M : ι → Set (Set V)} (hM : IsOneFactorization H M) (e : V ≃ W) :
    IsOneFactorization (H.image e) (fun i ↦ (Set.image e) '' (M i)) := by
  refine ⟨fun i ↦ (hM.1 i).image_equiv e, ?_, ?_⟩
  · intro i j hij
    exact Set.disjoint_image_of_injective (Set.image_injective.mpr e.injective) (hM.2.1 hij)
  · ext s
    simp only [image_edgeSet, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨i, a, ha, rfl⟩
      exact ⟨a, hM.2.2 ▸ Set.mem_iUnion_of_mem i ha, rfl⟩
    · rintro ⟨a, haE, rfl⟩
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hM.2.2 ▸ haE)
      exact ⟨i, a, hi, rfl⟩

/-- Transporting `IsOneFactorable` across a vertex bijection `e : V ≃ W`. -/
theorem IsOneFactorable.image_equiv {H : _root_.Hypergraph V}
    (hH : IsOneFactorable H) (e : V ≃ W) : IsOneFactorable (H.image e) := by
  obtain ⟨m, M, hM⟩ := hH
  exact ⟨m, fun i ↦ (Set.image e) '' (M i), hM.image_equiv e⟩

/-- `completeLayers S L` pushes forward under an equivalence `e : V ≃ W` to
`completeLayers (e '' S) L`. -/
theorem completeLayers_image_equiv (S : Set V) (L : Set ℕ) (e : V ≃ W) :
    (completeLayers S L).image e = completeLayers (e '' S) L := by
  ext x
  · rfl
  · simp only [image_edgeSet, mem_completeLayers_edgeSet_iff, Set.mem_image]
    constructor
    · rintro ⟨a, ⟨haS, hafin, hacard⟩, rfl⟩
      refine ⟨Set.image_mono haS, hafin.image e, ?_⟩
      rwa [Set.ncard_image_of_injective a e.injective]
    · rintro ⟨hxS, hxfin, hxcard⟩
      refine ⟨e.symm '' x, ⟨?_, hxfin.image e.symm, ?_⟩, ?_⟩
      · rintro v ⟨w, hw, rfl⟩
        obtain ⟨u, huS, huw⟩ := hxS hw
        exact (e.symm_apply_eq.mpr huw.symm) ▸ huS
      · rwa [Set.ncard_image_of_injective x e.symm.injective]
      · ext w
        simp

/-- `completeLayers (Set.univ : Set V) L` is `1`-factorable if and only if
`completeLayers (Set.univ : Set W) L` is `1`-factorable whenever `e : V ≃ W`. -/
theorem completeLayers_univ_isOneFactorable_iff (e : V ≃ W) (L : Set ℕ) :
    IsOneFactorable (completeLayers (Set.univ : Set V) L) ↔
      IsOneFactorable (completeLayers (Set.univ : Set W) L) := by
  have himg1 : (e '' Set.univ : Set W) = Set.univ := by
    rw [Set.image_univ, e.surjective.range_eq]
  have himg2 : (e.symm '' Set.univ : Set V) = Set.univ := by
    rw [Set.image_univ, e.symm.surjective.range_eq]
  have heq₁ : (completeLayers (Set.univ : Set V) L).image e =
      completeLayers (Set.univ : Set W) L := by
    rw [completeLayers_image_equiv, himg1]
  have heq₂ : (completeLayers (Set.univ : Set W) L).image e.symm =
      completeLayers (Set.univ : Set V) L := by
    rw [completeLayers_image_equiv, himg2]
  exact ⟨fun h ↦ heq₁ ▸ h.image_equiv e, fun h ↦ heq₂ ▸ h.image_equiv e.symm⟩

end Transport

section Conjecture

/-- **Multilevel One-Factorization Dichotomy Conjecture** (He–Huang–Ma): for every nonempty finite
set `L : Finset ℕ` of positive integers with maximum element `k`, either:
(i) for all sufficiently large `n`, `completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)` is
`1`-factorable if and only if `k ∣ n`, or
(ii) for all sufficiently large `n`, `completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)` is
`1`-factorable if and only if `k ∣ n ∨ k ∣ n + 1`. -/
@[expose]
def MultilevelOneFactorizationConjecture : Prop :=
  ∀ (L : Finset ℕ) (hne : L.Nonempty), (∀ j ∈ L, 0 < j) →
    let k := L.max' hne
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (IsOneFactorable (completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)) ↔ k ∣ n)) ∨
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (IsOneFactorable (completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)) ↔
        k ∣ n ∨ k ∣ n + 1))

/-- Characterization of `PaperLib.Hypergraph.MultilevelOneFactorizationConjecture`. -/
theorem multilevelOneFactorizationConjecture_iff :
    MultilevelOneFactorizationConjecture ↔
      ∀ (L : Finset ℕ) (hne : L.Nonempty), (∀ j ∈ L, 0 < j) →
        let k := L.max' hne
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (IsOneFactorable (completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)) ↔ k ∣ n)) ∨
        (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          (IsOneFactorable (completeLayers (Set.univ : Set (Fin n)) (L : Set ℕ)) ↔
            k ∣ n ∨ k ∣ n + 1)) := Iff.rfl

end Conjecture

section Witnesses

-- Positive non-vacuity sanity example on `Fin 2`: `completeLayers Set.univ {1}` is `1`-factorable
-- using a single `1`-factor `{{0}, {1}}`, and `completeUpTo Set.univ 1` equals
-- `completeLayers Set.univ {1}` and is also `1`-factorable.
example :
    IsOneFactorable (completeLayers (Set.univ : Set (Fin 2)) {1}) ∧
      IsOneFactorable (completeUpTo (Set.univ : Set (Fin 2)) 1) := by
  have heq :
      completeUpTo (Set.univ : Set (Fin 2)) 1 =
        completeLayers (Set.univ : Set (Fin 2)) {1} := by
    rw [completeUpTo_def, Set.Icc_self]
  have hfac : IsOneFactorable (completeLayers (Set.univ : Set (Fin 2)) {1}) := by
    refine ⟨1, fun _ ↦ {({0} : Set (Fin 2)), ({1} : Set (Fin 2))}, ?_, ?_, ?_⟩
    · intro _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rintro e (rfl | rfl) <;> simp [mem_completeLayers_edgeSet_iff]
      · rintro e₁ (rfl | rfl) e₂ (rfl | rfl) hne
        · exact (hne rfl).elim
        · simp
        · simp
        · exact (hne rfl).elim
      · ext x
        fin_cases x <;> simp
    · intro i j hij
      fin_cases i; fin_cases j; exact (hij rfl).elim
    · ext e
      simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_completeLayers_edgeSet_iff, Set.subset_univ, true_and, exists_const]
      constructor
      · rintro (rfl | rfl) <;> simp
      · rintro ⟨_, hc⟩
        obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp hc
        fin_cases x <;> simp [hx]
  exact ⟨hfac, heq ▸ hfac⟩

-- Negative sanity example on `Fin 3`: `completeLayers Set.univ {2}` is not `1`-factorable, since
-- any `1`-factor partitions a `3`-element set into `2`-element sets, which is impossible.
example :
    ¬ IsOneFactorable (completeLayers (Set.univ : Set (Fin 3)) {2}) := by
  rintro ⟨m, M, hM⟩
  have hm0 : 0 < m := by
    by_contra hm
    have hm' : m = 0 := by omega
    subst hm'
    have hmem : ({0, 1} : Set (Fin 3)) ∈ E(completeLayers (Set.univ : Set (Fin 3)) {2}) := by
      rw [mem_completeLayers_edgeSet_iff]
      refine ⟨Set.subset_univ _, Set.toFinite _, ?_⟩
      simp [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
    have hu : ({0, 1} : Set (Fin 3)) ∈ ⋃ i : Fin 0, M i := hM.2.2 ▸ hmem
    simp at hu
  have h1 := hM.1 ⟨0, hm0⟩
  have hcard : ∀ e ∈ M ⟨0, hm0⟩, e.ncard = 2 := fun e he ↦
    Set.mem_singleton_iff.mp (h1.1.1 he).2.2
  have hfin : (M ⟨0, hm0⟩).Finite := (Set.finite_univ.powerset).subset
    (fun e he ↦ (h1.1.1 he).1)
  have hdisj : (M ⟨0, hm0⟩).Pairwise Disjoint := h1.1.2
  have hunion : ⋃₀ (M ⟨0, hm0⟩) = Set.univ := h1.2
  have hsum : (Set.univ : Set (Fin 3)).ncard = ∑ e ∈ hfin.toFinset, e.ncard := by
    rw [← hunion, Set.sUnion_eq_biUnion]
    classical
    have hd : (hfin.toFinset : Set (Set (Fin 3))).PairwiseDisjoint
        (fun e ↦ (Set.toFinite e).toFinset) := by
      intro a ha b hb hab
      have haM : a ∈ M ⟨0, hm0⟩ := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_coe.mp ha)
      have hbM : b ∈ M ⟨0, hm0⟩ := (Set.Finite.mem_toFinset hfin).mp (Finset.mem_coe.mp hb)
      rw [Function.onFun, Finset.disjoint_left]
      intro x hxa hxb
      exact Set.disjoint_left.mp (hdisj haM hbM hab)
        ((Set.Finite.mem_toFinset _).mp hxa) ((Set.Finite.mem_toFinset _).mp hxb)
    have hbi : ⋃ e ∈ M ⟨0, hm0⟩, e =
        ((hfin.toFinset.biUnion fun e ↦ (Set.toFinite e).toFinset) : Finset (Fin 3)) := by
      ext x
      simp
    rw [hbi, Set.ncard_coe_finset, Finset.card_biUnion hd]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Set.ncard_eq_toFinset_card e (Set.toFinite e)]
  have hsum2 : ∑ e ∈ hfin.toFinset, e.ncard = 2 * hfin.toFinset.card := by
    have : ∀ e ∈ hfin.toFinset, e.ncard = 2 := fun e he ↦
      hcard e ((Set.Finite.mem_toFinset hfin).mp he)
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum2, Set.ncard_univ, Nat.card_fin] at hsum
  omega

end Witnesses

end PaperLib.Hypergraph
