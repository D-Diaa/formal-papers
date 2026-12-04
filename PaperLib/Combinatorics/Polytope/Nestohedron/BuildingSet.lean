module

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Building Sets, Decompositions, Closures, and Graphical Building Sets

This module develops finite building sets on ground types `V`, connected building sets,
isomorphisms (`IsBuildingSetEquiv`), restrictions (`restrictBuildingSet`,
`restrictBuildingSetSubtype`), maximal connected-component decompositions (`maxSubsetsOf`),
disjoint products (`prodBuildingSet`), minimal building set closures (`buildingSetClosure`),
reverse-inclusion single-element extensions, standard families (`singletonsBuildingSet`,
`simplexBuildingSet`, `permutohedronBuildingSet`, `associahedronBuildingSet`), and graphical
building sets (`graphicalBuildingSet`) including the path-graph characterization of the
associahedron building set.

## Main definitions

- `PaperLib.Nestohedron.IsBuildingSet`, `PaperLib.Nestohedron.IsConnectedBuildingSet`: axiomatic
  finite building sets and connected building sets.
- `PaperLib.Nestohedron.mapBuildingSet`, `PaperLib.Nestohedron.IsBuildingSetEquiv`: transport and
  isomorphism along ground bijections.
- `PaperLib.Nestohedron.restrictBuildingSet`, `PaperLib.Nestohedron.restrictBuildingSetSubtype`,
  `PaperLib.Nestohedron.maxSubsetsOf`: restrictions and maximal component decompositions.
- `PaperLib.Nestohedron.prodBuildingSet`, `PaperLib.Nestohedron.buildingSetClosure`: disjoint
  products and minimal building set closures.
- `PaperLib.Nestohedron.singletonsBuildingSet`, `PaperLib.Nestohedron.simplexBuildingSet`,
  `PaperLib.Nestohedron.permutohedronBuildingSet`,
  `PaperLib.Nestohedron.associahedronBuildingSet`,
  `PaperLib.Nestohedron.graphicalBuildingSet`: standard families and graphical building sets.

## Main results

- `PaperLib.Nestohedron.IsBuildingSet.union_biUnion_mem`: star-union closure of building sets.
- `PaperLib.Nestohedron.IsBuildingSet.pairwiseDisjoint_maxSubsetsOf`,
  `PaperLib.Nestohedron.IsBuildingSet.biUnion_maxSubsetsOf`,
  `PaperLib.Nestohedron.IsBuildingSet.card_restrictBuildingSet_eq_sum_maxSubsetsOf`: maximal
  component partitions and restriction cardinalities.
- `PaperLib.Nestohedron.isBuildingSet_buildingSetClosure`,
  `PaperLib.Nestohedron.IsBuildingSet.insert_of_maximal_sdiff`: building set closures and
  reverse-inclusion single-element extensions.
- `PaperLib.Nestohedron.isBuildingSet_graphicalBuildingSet`,
  `PaperLib.Nestohedron.permutohedronBuildingSet_eq_graphicalBuildingSet_top`,
  `PaperLib.Nestohedron.associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph`: graphical
  models for permutohedra and associahedra.

## References

- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
- M. Carr and S. L. Devadoss, *Coxeter complexes and graph-associahedra*, Topology Appl. 153
  (2006), no. 12, 2155–2168. DOI: 10.1016/j.topol.2005.08.010.
- V. M. Buchstaber and T. E. Panov, *Toric Topology*, Mathematical Surveys and Monographs,
  vol. 204, AMS, 2015. DOI: 10.1090/surv/204.
-/

public section

namespace PaperLib.Nestohedron

/-! ### 1. Building sets and connected building sets -/

section Core

variable {V : Type*} [DecidableEq V]

/-- A finite collection `B` of subsets of `V` is a building set if every member is nonempty,
every singleton `{v}` belongs to `B`, and `B` is closed under unions of overlapping members. -/
def IsBuildingSet (B : Finset (Finset V)) : Prop :=
  (∀ S ∈ B, S.Nonempty) ∧ (∀ v : V, {v} ∈ B) ∧
    ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ B → S₂ ∈ B → ¬ Disjoint S₁ S₂ → S₁ ∪ S₂ ∈ B

/-- Definitional unfolding of `IsBuildingSet`. -/
lemma isBuildingSet_def (B : Finset (Finset V)) :
    IsBuildingSet B =
      ((∀ S ∈ B, S.Nonempty) ∧ (∀ v : V, {v} ∈ B) ∧
        ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ B → S₂ ∈ B → ¬ Disjoint S₁ S₂ → S₁ ∪ S₂ ∈ B) := by rfl

/-- Equivalence unfolding `IsBuildingSet`. -/
@[grind =]
lemma isBuildingSet_iff {B : Finset (Finset V)} :
    IsBuildingSet B ↔
      (∀ S ∈ B, S.Nonempty) ∧ (∀ v : V, {v} ∈ B) ∧
        ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ B → S₂ ∈ B → ¬ Disjoint S₁ S₂ → S₁ ∪ S₂ ∈ B := Iff.rfl

instance instDecidablePredIsBuildingSet [Fintype V] :
    DecidablePred (IsBuildingSet (V := V)) := fun B ↦
  decidable_of_iff
    ((∀ S ∈ B, S.Nonempty) ∧ (∀ v : V, {v} ∈ B) ∧
      ∀ S₁ ∈ B, ∀ S₂ ∈ B, ¬ Disjoint S₁ S₂ → S₁ ∪ S₂ ∈ B)
    (by
      rw [isBuildingSet_iff]
      exact ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun S₁ S₂ hS₁ hS₂ hnd ↦ h₃ S₁ hS₁ S₂ hS₂ hnd⟩,
        fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun S₁ hS₁ S₂ hS₂ hnd ↦ h₃ hS₁ hS₂ hnd⟩⟩)

namespace IsBuildingSet

lemma nonempty_of_mem {B : Finset (Finset V)} (hB : IsBuildingSet B) {S : Finset V} (hS : S ∈ B) :
    S.Nonempty := (isBuildingSet_iff.mp hB).1 S hS

lemma notMem_empty {B : Finset (Finset V)} (hB : IsBuildingSet B) : (∅ : Finset V) ∉ B :=
  fun h ↦ Finset.not_nonempty_empty (hB.nonempty_of_mem h)

lemma singleton_mem {B : Finset (Finset V)} (hB : IsBuildingSet B) (v : V) : ({v} : Finset V) ∈ B :=
  (isBuildingSet_iff.mp hB).2.1 v

lemma union_mem {B : Finset (Finset V)} (hB : IsBuildingSet B) {S₁ S₂ : Finset V}
    (hS₁ : S₁ ∈ B) (hS₂ : S₂ ∈ B) (hnd : ¬ Disjoint S₁ S₂) : S₁ ∪ S₂ ∈ B :=
  (isBuildingSet_iff.mp hB).2.2 hS₁ hS₂ hnd

/-- Star-union closure: if `T ∈ B` and every `M ∈ A` belongs to `B` and overlaps `T`, then
`T ∪ A.biUnion id ∈ B`. -/
theorem union_biUnion_mem {B : Finset (Finset V)} (hB : IsBuildingSet B) {T : Finset V}
    (hT : T ∈ B) {A : Finset (Finset V)} (hAB : A ⊆ B)
    (hover : ∀ M ∈ A, ¬ Disjoint M T) : T ∪ A.biUnion id ∈ B := by
  classical
  induction A using Finset.induction with
  | empty => simpa using hT
  | @insert M A' _ ih =>
    have ihmem := ih (fun S hS ↦ hAB (Finset.mem_insert_of_mem hS))
      fun S hS ↦ hover S (Finset.mem_insert_of_mem hS)
    have hMT : ¬ Disjoint M T := hover M (Finset.mem_insert_self M A')
    have hnd : ¬ Disjoint (T ∪ A'.biUnion id) M := by
      rw [Finset.not_disjoint_iff] at hMT ⊢
      obtain ⟨x, hxM, hxT⟩ := hMT
      exact ⟨x, Finset.mem_union_left _ hxT, hxM⟩
    have heq : T ∪ (insert M A').biUnion id = (T ∪ A'.biUnion id) ∪ M := by
      rw [Finset.biUnion_insert, id_eq]; ext x; simp only [Finset.mem_union]; tauto
    rw [heq]; exact hB.union_mem ihmem (hAB (Finset.mem_insert_self M A')) hnd

end IsBuildingSet

/-- A building set on a finite type `V` is connected if `Finset.univ ∈ B`. -/
def IsConnectedBuildingSet [Fintype V] (B : Finset (Finset V)) : Prop :=
  IsBuildingSet B ∧ Finset.univ ∈ B

/-- Definitional unfolding of `IsConnectedBuildingSet`. -/
lemma isConnectedBuildingSet_def [Fintype V] (B : Finset (Finset V)) :
    IsConnectedBuildingSet B = (IsBuildingSet B ∧ Finset.univ ∈ B) := by rfl

/-- Equivalence unfolding `IsConnectedBuildingSet`. -/
@[simp, grind =]
lemma isConnectedBuildingSet_iff [Fintype V] {B : Finset (Finset V)} :
    IsConnectedBuildingSet B ↔ IsBuildingSet B ∧ Finset.univ ∈ B := Iff.rfl

instance instDecidablePredIsConnectedBuildingSet [Fintype V] :
    DecidablePred (IsConnectedBuildingSet (V := V)) := fun B ↦
  decidable_of_iff (IsBuildingSet B ∧ Finset.univ ∈ B) isConnectedBuildingSet_iff.symm

namespace IsConnectedBuildingSet

variable [Fintype V]

lemma isBuildingSet {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) : IsBuildingSet B :=
  (isConnectedBuildingSet_iff.mp hB).1

lemma univ_mem {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) :
    (Finset.univ : Finset V) ∈ B := (isConnectedBuildingSet_iff.mp hB).2

/-- A connected building set forces `V` to be nonempty because `Finset.univ ∈ B` is nonempty. -/
theorem nonempty {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) : Nonempty V := by
  obtain ⟨v, _⟩ := hB.isBuildingSet.nonempty_of_mem hB.univ_mem; exact ⟨v⟩

lemma nonempty_univ {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) :
    (Finset.univ : Finset V).Nonempty := by
  have : Nonempty V := hB.nonempty; exact Finset.univ_nonempty

end IsConnectedBuildingSet

end Core

/-! ### 2. Transport, equivalences, restrictions, and component decompositions -/

section MapAndEquiv

variable {V₁ V₂ V₃ : Type*}

/-- Transport a collection of subsets along a ground bijection `e : V₁ ≃ V₂`. -/
def mapBuildingSet (e : V₁ ≃ V₂) (B : Finset (Finset V₁)) : Finset (Finset V₂) :=
  B.map e.finsetCongr.toEmbedding

/-- Definitional unfolding of `mapBuildingSet`. -/
lemma mapBuildingSet_def (e : V₁ ≃ V₂) (B : Finset (Finset V₁)) :
    mapBuildingSet e B = B.map e.finsetCongr.toEmbedding := by rfl

@[simp, grind =]
lemma mem_mapBuildingSet_iff {e : V₁ ≃ V₂} {B : Finset (Finset V₁)} {T : Finset V₂} :
    T ∈ mapBuildingSet e B ↔ e.symm.finsetCongr T ∈ B := by
  simp only [mapBuildingSet_def, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, fun h ↦ ⟨e.symm.finsetCongr T, h, ?_⟩⟩
  · rintro ⟨S, hS, rfl⟩; rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]; exact hS
  · rw [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply]

@[simp]
lemma mapBuildingSet_id (B : Finset (Finset V₁)) : mapBuildingSet (Equiv.refl V₁) B = B := by
  ext S; simp

lemma mapBuildingSet_comp (e₁ : V₁ ≃ V₂) (e₂ : V₂ ≃ V₃) (B : Finset (Finset V₁)) :
    mapBuildingSet (e₁.trans e₂) B = mapBuildingSet e₂ (mapBuildingSet e₁ B) := by
  ext T; simp only [mem_mapBuildingSet_iff]
  rw [Equiv.symm_trans, ← Equiv.finsetCongr_trans, Equiv.trans_apply]

@[simp]
lemma mapBuildingSet_symm_mapBuildingSet (e : V₁ ≃ V₂) (B : Finset (Finset V₁)) :
    mapBuildingSet e.symm (mapBuildingSet e B) = B := by
  rw [← mapBuildingSet_comp, Equiv.self_trans_symm, mapBuildingSet_id]

lemma card_mapBuildingSet (e : V₁ ≃ V₂) (B : Finset (Finset V₁)) :
    (mapBuildingSet e B).card = B.card := by rw [mapBuildingSet_def, Finset.card_map]

/-- Transporting a building set along a bijection yields a building set. -/
theorem IsBuildingSet.mapBuildingSet [DecidableEq V₁] [DecidableEq V₂] {B : Finset (Finset V₁)}
    (hB : IsBuildingSet B) (e : V₁ ≃ V₂) :
    IsBuildingSet (PaperLib.Nestohedron.mapBuildingSet e B) := by
  refine isBuildingSet_iff.mpr ⟨fun T hT ↦ ?_, fun v₂ ↦ ?_, fun T₁ T₂ h₁ h₂ hnd ↦ ?_⟩
  · simpa using hB.nonempty_of_mem (mem_mapBuildingSet_iff.mp hT)
  · rw [mem_mapBuildingSet_iff]; simpa [Equiv.finsetCongr_apply] using hB.singleton_mem (e.symm v₂)
  · rw [mem_mapBuildingSet_iff] at h₁ h₂ ⊢
    have hdisj : ¬ Disjoint (e.symm.finsetCongr T₁) (e.symm.finsetCongr T₂) := by
      rw [Finset.not_disjoint_iff] at hnd ⊢
      obtain ⟨v, hv₁, hv₂⟩ := hnd
      exact ⟨e.symm v, by simpa using hv₁, by simpa using hv₂⟩
    have hunion : e.symm.finsetCongr (T₁ ∪ T₂) =
        e.symm.finsetCongr T₁ ∪ e.symm.finsetCongr T₂ := by ext x; simp
    rw [hunion]; exact hB.union_mem h₁ h₂ hdisj

/-- Transporting a connected building set along a bijection yields a connected building set. -/
theorem IsConnectedBuildingSet.mapBuildingSet [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] {B : Finset (Finset V₁)} (hB : IsConnectedBuildingSet B) (e : V₁ ≃ V₂) :
    IsConnectedBuildingSet (PaperLib.Nestohedron.mapBuildingSet e B) := by
  refine isConnectedBuildingSet_iff.mpr
    ⟨hB.isBuildingSet.mapBuildingSet e, mem_mapBuildingSet_iff.mpr ?_⟩
  have huniv : e.symm.finsetCongr (Finset.univ : Finset V₂) = Finset.univ := by ext x; simp
  rw [huniv]; exact hB.univ_mem

/-- Two subset families `B₁` and `B₂` are equivalent if a ground bijection sends `B₁` to `B₂`. -/
def IsBuildingSetEquiv (B₁ : Finset (Finset V₁)) (B₂ : Finset (Finset V₂)) : Prop :=
  ∃ e : V₁ ≃ V₂, mapBuildingSet e B₁ = B₂

/-- Definitional unfolding of `IsBuildingSetEquiv`. -/
lemma isBuildingSetEquiv_def (B₁ : Finset (Finset V₁)) (B₂ : Finset (Finset V₂)) :
    IsBuildingSetEquiv B₁ B₂ = (∃ e : V₁ ≃ V₂, mapBuildingSet e B₁ = B₂) := by rfl

@[grind =]
lemma isBuildingSetEquiv_iff {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)} :
    IsBuildingSetEquiv B₁ B₂ ↔ ∃ e : V₁ ≃ V₂, mapBuildingSet e B₁ = B₂ := Iff.rfl

namespace IsBuildingSetEquiv

lemma refl (B : Finset (Finset V₁)) : IsBuildingSetEquiv B B := ⟨Equiv.refl V₁, mapBuildingSet_id B⟩

lemma symm {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)} (h : IsBuildingSetEquiv B₁ B₂) :
    IsBuildingSetEquiv B₂ B₁ := by
  obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h
  exact ⟨e.symm, mapBuildingSet_symm_mapBuildingSet e B₁⟩

lemma trans {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)} {B₃ : Finset (Finset V₃)}
    (h₁₂ : IsBuildingSetEquiv B₁ B₂) (h₂₃ : IsBuildingSetEquiv B₂ B₃) :
    IsBuildingSetEquiv B₁ B₃ := by
  obtain ⟨e₁, rfl⟩ := isBuildingSetEquiv_iff.mp h₁₂
  obtain ⟨e₂, rfl⟩ := isBuildingSetEquiv_iff.mp h₂₃
  exact ⟨e₁.trans e₂, mapBuildingSet_comp e₁ e₂ B₁⟩

lemma card_eq {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)}
    (h : IsBuildingSetEquiv B₁ B₂) : B₁.card = B₂.card := by
  obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h; exact (card_mapBuildingSet e B₁).symm

lemma isBuildingSet_iff [DecidableEq V₁] [DecidableEq V₂] {B₁ : Finset (Finset V₁)}
    {B₂ : Finset (Finset V₂)} (h : IsBuildingSetEquiv B₁ B₂) :
    IsBuildingSet B₁ ↔ IsBuildingSet B₂ := by
  refine ⟨fun hB₁ ↦ ?_, fun hB₂ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h; exact hB₁.mapBuildingSet e
  · obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h.symm; exact hB₂.mapBuildingSet e

lemma isConnectedBuildingSet_iff [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)}
    (h : IsBuildingSetEquiv B₁ B₂) : IsConnectedBuildingSet B₁ ↔ IsConnectedBuildingSet B₂ := by
  refine ⟨fun hB₁ ↦ ?_, fun hB₂ ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h; exact hB₁.mapBuildingSet e
  · obtain ⟨e, rfl⟩ := isBuildingSetEquiv_iff.mp h.symm; exact hB₂.mapBuildingSet e

end IsBuildingSetEquiv

end MapAndEquiv

section RestrictionAndDecomp

variable {V : Type*} [DecidableEq V]

/-- Restriction `B|_S = {S' ∈ B | S' ⊆ S}` as a finset of subsets of `V`. -/
def restrictBuildingSet (B : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  B.filter (· ⊆ S)

/-- Definitional unfolding of `restrictBuildingSet`. -/
lemma restrictBuildingSet_def (B : Finset (Finset V)) (S : Finset V) :
    restrictBuildingSet B S = B.filter (· ⊆ S) := by rfl

@[simp, grind =]
lemma mem_restrictBuildingSet_iff {B : Finset (Finset V)} {S S' : Finset V} :
    S' ∈ restrictBuildingSet B S ↔ S' ∈ B ∧ S' ⊆ S := by
  rw [restrictBuildingSet_def, Finset.mem_filter]

lemma restrictBuildingSet_subset (B : Finset (Finset V)) (S : Finset V) :
    restrictBuildingSet B S ⊆ B := Finset.filter_subset _ B

@[simp]
lemma restrictBuildingSet_univ [Fintype V] (B : Finset (Finset V)) :
    restrictBuildingSet B Finset.univ = B := by ext S'; simp

lemma restrictBuildingSet_restrictBuildingSet (B : Finset (Finset V)) (S₁ S₂ : Finset V) :
    restrictBuildingSet (restrictBuildingSet B S₁) S₂ = restrictBuildingSet B (S₁ ∩ S₂) := by
  ext T; simp only [mem_restrictBuildingSet_iff, Finset.subset_inter_iff]; tauto

/-- Restriction `B|_S` regarded as a collection of subsets of the subtype `{v : V // v ∈ S}`. -/
def restrictBuildingSetSubtype (B : Finset (Finset V)) (S : Finset V) : Finset (Finset S) :=
  (restrictBuildingSet B S).image (Finset.subtype (· ∈ S))

/-- Definitional unfolding of `restrictBuildingSetSubtype`. -/
lemma restrictBuildingSetSubtype_def (B : Finset (Finset V)) (S : Finset V) :
    restrictBuildingSetSubtype B S =
      (restrictBuildingSet B S).image (Finset.subtype (· ∈ S)) := by rfl

@[simp, grind =]
lemma mem_restrictBuildingSetSubtype_iff {B : Finset (Finset V)} {S : Finset V} {U : Finset S} :
    U ∈ restrictBuildingSetSubtype B S ↔ U.map (Function.Embedding.subtype _) ∈ B := by
  rw [restrictBuildingSetSubtype_def, Finset.mem_image]
  refine ⟨?_, fun hU ↦ ⟨U.map (Function.Embedding.subtype _), ?_, ?_⟩⟩
  · rintro ⟨T, hT, rfl⟩
    rcases mem_restrictBuildingSet_iff.mp hT with ⟨hTB, hTS⟩
    rwa [Finset.subtype_map_of_mem hTS]
  · exact mem_restrictBuildingSet_iff.mpr ⟨hU, fun _ hx ↦ Finset.property_of_mem_map_subtype U hx⟩
  · ext ⟨x, hx⟩
    simp only [Finset.mem_subtype, Finset.mem_map, Function.Embedding.coe_subtype,
      Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- Restricting a building set `B` to `S` gives a building set on `{v : V // v ∈ S}`. -/
theorem IsBuildingSet.restrictBuildingSetSubtype {B : Finset (Finset V)} (hB : IsBuildingSet B)
    (S : Finset V) : IsBuildingSet (PaperLib.Nestohedron.restrictBuildingSetSubtype B S) := by
  refine isBuildingSet_iff.mpr ⟨fun U hU ↦ ?_, fun ⟨v, _⟩ ↦ ?_, fun U₁ U₂ h₁ h₂ hnd ↦ ?_⟩
  · exact Finset.map_nonempty.mp (hB.nonempty_of_mem (mem_restrictBuildingSetSubtype_iff.mp hU))
  · rw [mem_restrictBuildingSetSubtype_iff]; simpa using hB.singleton_mem v
  · rw [mem_restrictBuildingSetSubtype_iff] at h₁ h₂ ⊢
    have hdisj : ¬ Disjoint (U₁.map (Function.Embedding.subtype _))
        (U₂.map (Function.Embedding.subtype _)) := by
      rw [Finset.not_disjoint_iff] at hnd ⊢
      obtain ⟨x, hx₁, hx₂⟩ := hnd
      exact ⟨x.1, Finset.mem_map.mpr ⟨x, hx₁, rfl⟩, Finset.mem_map.mpr ⟨x, hx₂, rfl⟩⟩
    rw [Finset.map_union]; exact hB.union_mem h₁ h₂ hdisj

/-- `B|_S` is a connected building set on `S` if and only if `S ∈ B`. -/
theorem IsBuildingSet.isConnectedBuildingSet_restrictBuildingSetSubtype_iff
    {B : Finset (Finset V)} (hB : IsBuildingSet B) {S : Finset V} :
    IsConnectedBuildingSet (PaperLib.Nestohedron.restrictBuildingSetSubtype B S) ↔ S ∈ B := by
  rw [isConnectedBuildingSet_iff, mem_restrictBuildingSetSubtype_iff]
  have huniv : (Finset.univ : Finset S).map (Function.Embedding.subtype _) = S := by ext x; simp
  rw [huniv]; exact ⟨fun h ↦ h.2, fun hS ↦ ⟨hB.restrictBuildingSetSubtype S, hS⟩⟩

lemma card_restrictBuildingSetSubtype (B : Finset (Finset V)) (S : Finset V) :
    (restrictBuildingSetSubtype B S).card = (restrictBuildingSet B S).card := by
  rw [restrictBuildingSetSubtype_def, Finset.card_image_of_injOn]
  intro T₁ hT₁ T₂ hT₂ heq
  rw [← Finset.subtype_map_of_mem (mem_restrictBuildingSet_iff.mp hT₁).2,
    ← Finset.subtype_map_of_mem (mem_restrictBuildingSet_iff.mp hT₂).2, heq]

/-- Inclusion-maximal elements of `B|_T`. -/
def maxSubsetsOf (B : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  (restrictBuildingSet B T).filter fun M ↦ ∀ U ∈ restrictBuildingSet B T, M ⊆ U → M = U

/-- Definitional unfolding of `maxSubsetsOf`. -/
lemma maxSubsetsOf_def (B : Finset (Finset V)) (T : Finset V) :
    maxSubsetsOf B T =
      (restrictBuildingSet B T).filter fun M ↦ ∀ U ∈ restrictBuildingSet B T, M ⊆ U → M = U := by
  rfl

@[grind =]
lemma mem_maxSubsetsOf_iff {B : Finset (Finset V)} {T M : Finset V} :
    M ∈ maxSubsetsOf B T ↔ M ∈ B ∧ M ⊆ T ∧ ∀ U ∈ B, U ⊆ T → M ⊆ U → M = U := by
  simp only [maxSubsetsOf_def, Finset.mem_filter, mem_restrictBuildingSet_iff, and_imp]; tauto

lemma maxSubsetsOf_subset_restrictBuildingSet (B : Finset (Finset V)) (T : Finset V) :
    maxSubsetsOf B T ⊆ restrictBuildingSet B T := Finset.filter_subset _ _

lemma maxSubsetsOf_subset (B : Finset (Finset V)) (T : Finset V) :
    maxSubsetsOf B T ⊆ B :=
  (maxSubsetsOf_subset_restrictBuildingSet B T).trans (restrictBuildingSet_subset B T)

/-- Every element of `B|_T` is contained in some inclusion-maximal element of `B|_T`. -/
theorem exists_mem_maxSubsetsOf_superset {B : Finset (Finset V)} {T S : Finset V}
    (hS : S ∈ restrictBuildingSet B T) : ∃ M ∈ maxSubsetsOf B T, S ⊆ M := by
  let C := (restrictBuildingSet B T).filter (S ⊆ ·)
  obtain ⟨M, hMC, hM_card⟩ :=
    Finset.exists_max_image C Finset.card ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
  rcases Finset.mem_filter.mp hMC with ⟨hMT, hSM⟩
  rcases mem_restrictBuildingSet_iff.mp hMT with ⟨hMB, hMTsub⟩
  refine ⟨M, mem_maxSubsetsOf_iff.mpr ⟨hMB, hMTsub, fun U hUB hUT hMU ↦ ?_⟩, hSM⟩
  exact Finset.eq_of_subset_of_card_le hMU (hM_card U (Finset.mem_filter.mpr
    ⟨mem_restrictBuildingSet_iff.mpr ⟨hUB, hUT⟩, hSM.trans hMU⟩))

/-- Maximal elements of `B|_T` are pairwise disjoint. -/
theorem IsBuildingSet.pairwiseDisjoint_maxSubsetsOf {B : Finset (Finset V)} (hB : IsBuildingSet B)
    (T : Finset V) : (maxSubsetsOf B T : Set (Finset V)).PairwiseDisjoint id := by
  intro M₁ hM₁ M₂ hM₂ hne
  rcases mem_maxSubsetsOf_iff.mp hM₁ with ⟨hM₁B, hM₁T, hM₁max⟩
  rcases mem_maxSubsetsOf_iff.mp hM₂ with ⟨hM₂B, hM₂T, hM₂max⟩
  by_contra hnd
  have hUB : M₁ ∪ M₂ ∈ B := hB.union_mem hM₁B hM₂B hnd
  have hUT : M₁ ∪ M₂ ⊆ T := Finset.union_subset hM₁T hM₂T
  exact hne ((hM₁max _ hUB hUT Finset.subset_union_left).trans
    (hM₂max _ hUB hUT Finset.subset_union_right).symm)

/-- Maximal elements of `B|_T` partition `T`. -/
theorem IsBuildingSet.biUnion_maxSubsetsOf {B : Finset (Finset V)} (hB : IsBuildingSet B)
    (T : Finset V) : (maxSubsetsOf B T).biUnion id = T := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun M hM ↦
    (mem_maxSubsetsOf_iff.mp hM).2.1) fun x hx ↦ ?_
  obtain ⟨M, hM, hxM⟩ := exists_mem_maxSubsetsOf_superset
    (mem_restrictBuildingSet_iff.mpr ⟨hB.singleton_mem x, Finset.singleton_subset_iff.mpr hx⟩)
  exact Finset.mem_biUnion.mpr ⟨M, hM, hxM (Finset.mem_singleton_self x)⟩

lemma IsBuildingSet.sum_card_maxSubsetsOf {B : Finset (Finset V)} (hB : IsBuildingSet B)
    (T : Finset V) : ∑ M ∈ maxSubsetsOf B T, M.card = T.card :=
  (Finset.card_biUnion (hB.pairwiseDisjoint_maxSubsetsOf T)).symm.trans
    (congrArg Finset.card (hB.biUnion_maxSubsetsOf T))

lemma IsBuildingSet.card_maxSubsetsOf_le {B : Finset (Finset V)} (hB : IsBuildingSet B)
    (T : Finset V) : (maxSubsetsOf B T).card ≤ T.card :=
  (Finset.card_le_card_biUnion (hB.pairwiseDisjoint_maxSubsetsOf T) fun _ hM ↦
    hB.nonempty_of_mem (maxSubsetsOf_subset B T hM)).trans_eq
    (congrArg Finset.card (hB.biUnion_maxSubsetsOf T))

lemma IsBuildingSet.maxSubsetsOf_nonempty {B : Finset (Finset V)} (hB : IsBuildingSet B)
    {T : Finset V} (hT : T.Nonempty) : (maxSubsetsOf B T).Nonempty := by
  obtain ⟨x, hx⟩ := hT
  obtain ⟨M, hM, _⟩ := exists_mem_maxSubsetsOf_superset
    (mem_restrictBuildingSet_iff.mpr ⟨hB.singleton_mem x, Finset.singleton_subset_iff.mpr hx⟩)
  exact ⟨M, hM⟩

@[simp]
theorem maxSubsetsOf_self {B : Finset (Finset V)} {T : Finset V} (hT : T ∈ B) :
    maxSubsetsOf B T = {T} := by
  ext M; rw [mem_maxSubsetsOf_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hMT, hmax⟩ ↦ hmax T hT Finset.Subset.rfl hMT, ?_⟩
  rintro rfl; exact ⟨hT, Finset.Subset.rfl, fun U _ hUT hTU ↦ Finset.Subset.antisymm hTU hUT⟩

lemma maxSubsetsOf_eq_singleton_iff {B : Finset (Finset V)} {T : Finset V} :
    maxSubsetsOf B T = {T} ↔ T ∈ B :=
  ⟨fun h ↦ (mem_maxSubsetsOf_iff.mp (h ▸ Finset.mem_singleton_self T)).1, maxSubsetsOf_self⟩

theorem maxSubsetsOf_univ_of_isConnected [Fintype V] {B : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) : maxSubsetsOf B Finset.univ = {Finset.univ} :=
  maxSubsetsOf_self hB.univ_mem

/-- For any `S ∈ B` with `S ⊆ T`, there is a unique `M ∈ maxSubsetsOf B T` containing `S`. -/
theorem IsBuildingSet.existsUnique_mem_maxSubsetsOf_superset {B : Finset (Finset V)}
    (hB : IsBuildingSet B) {T S : Finset V} (hSB : S ∈ B) (hST : S ⊆ T) :
    ∃! M, M ∈ maxSubsetsOf B T ∧ S ⊆ M := by
  obtain ⟨M, hM, hSM⟩ := exists_mem_maxSubsetsOf_superset
    (mem_restrictBuildingSet_iff.mpr ⟨hSB, hST⟩)
  refine ⟨M, ⟨hM, hSM⟩, fun M' ⟨hM', hSM'⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := hB.nonempty_of_mem hSB
  exact Finset.disjoint_left.mp (hB.pairwiseDisjoint_maxSubsetsOf T hM' hM hne)
    (hSM' hx) (hSM hx)

theorem restrictBuildingSet_eq_biUnion_maxSubsetsOf (B : Finset (Finset V)) (T : Finset V) :
    restrictBuildingSet B T = (maxSubsetsOf B T).biUnion (restrictBuildingSet B) := by
  ext S; simp only [Finset.mem_biUnion, mem_restrictBuildingSet_iff]
  refine ⟨fun ⟨hSB, hST⟩ ↦ ?_, fun ⟨M, hM, hSB, hSM⟩ ↦
    ⟨hSB, hSM.trans (mem_maxSubsetsOf_iff.mp hM).2.1⟩⟩
  obtain ⟨M, hM, hSM⟩ := exists_mem_maxSubsetsOf_superset
    (mem_restrictBuildingSet_iff.mpr ⟨hSB, hST⟩)
  exact ⟨M, hM, hSB, hSM⟩

theorem IsBuildingSet.pairwiseDisjoint_restrictBuildingSet_maxSubsetsOf
    {B : Finset (Finset V)} (hB : IsBuildingSet B) (T : Finset V) :
    (maxSubsetsOf B T : Set (Finset V)).PairwiseDisjoint (restrictBuildingSet B) := by
  intro M₁ hM₁ M₂ hM₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro S hS₁ hS₂
  rcases mem_restrictBuildingSet_iff.mp hS₁ with ⟨hSB, hSM₁⟩
  rcases mem_restrictBuildingSet_iff.mp hS₂ with ⟨_, hSM₂⟩
  obtain ⟨x, hx⟩ := hB.nonempty_of_mem hSB
  exact Finset.disjoint_left.mp (hB.pairwiseDisjoint_maxSubsetsOf T hM₁ hM₂ hne)
    (hSM₁ hx) (hSM₂ hx)

/-- Cardinality decomposition `|B|_T| = ∑_{M ∈ maxSubsetsOf B T} |B|_M|`. -/
theorem IsBuildingSet.card_restrictBuildingSet_eq_sum_maxSubsetsOf
    {B : Finset (Finset V)} (hB : IsBuildingSet B) (T : Finset V) :
    (restrictBuildingSet B T).card = ∑ M ∈ maxSubsetsOf B T, (restrictBuildingSet B M).card := by
  conv_lhs => rw [restrictBuildingSet_eq_biUnion_maxSubsetsOf B T]
  exact Finset.card_biUnion (hB.pairwiseDisjoint_restrictBuildingSet_maxSubsetsOf T)

end RestrictionAndDecomp

section ProdClosureAndExtension

private lemma map_inl_disjoint_map_inr {V₁ V₂ : Type*} (S₁ : Finset V₁) (S₂ : Finset V₂) :
    Disjoint (S₁.map (Function.Embedding.inl (α := V₁) (β := V₂)))
      (S₂.map (Function.Embedding.inr (α := V₁) (β := V₂))) := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx₁
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hx₂; simp at hb

/-- Disjoint product `B₁ · B₂` of building sets on `V₁ ⊕ V₂`. -/
def prodBuildingSet {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Finset (Finset V₁)) (B₂ : Finset (Finset V₂)) : Finset (Finset (V₁ ⊕ V₂)) :=
  B₁.image (Finset.map Function.Embedding.inl) ∪ B₂.image (Finset.map Function.Embedding.inr)

/-- Definitional unfolding of `prodBuildingSet`. -/
lemma prodBuildingSet_def {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Finset (Finset V₁)) (B₂ : Finset (Finset V₂)) :
    prodBuildingSet B₁ B₂ =
      B₁.image (Finset.map Function.Embedding.inl) ∪
        B₂.image (Finset.map Function.Embedding.inr) := by rfl

@[grind =]
lemma mem_prodBuildingSet_iff {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)} {S : Finset (V₁ ⊕ V₂)} :
    S ∈ prodBuildingSet B₁ B₂ ↔
      (∃ S₁ ∈ B₁, S₁.map (Function.Embedding.inl (α := V₁) (β := V₂)) = S) ∨
        ∃ S₂ ∈ B₂, S₂.map (Function.Embedding.inr (α := V₁) (β := V₂)) = S := by
  simp [prodBuildingSet_def]

/-- The product of two building sets is a building set on `V₁ ⊕ V₂`. -/
theorem IsBuildingSet.prodBuildingSet {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Finset (Finset V₁)} {B₂ : Finset (Finset V₂)}
    (hB₁ : IsBuildingSet B₁) (hB₂ : IsBuildingSet B₂) :
    IsBuildingSet (PaperLib.Nestohedron.prodBuildingSet B₁ B₂) := by
  refine isBuildingSet_iff.mpr ⟨fun S hS ↦ ?_, fun v ↦ ?_, fun S T hS hT hnd ↦ ?_⟩
  · rcases mem_prodBuildingSet_iff.mp hS with ⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩
    · exact Finset.map_nonempty.mpr (hB₁.nonempty_of_mem hS₁)
    · exact Finset.map_nonempty.mpr (hB₂.nonempty_of_mem hS₂)
  · rcases v with v₁ | v₂
    · exact mem_prodBuildingSet_iff.mpr (Or.inl ⟨{v₁}, hB₁.singleton_mem v₁, by simp⟩)
    · exact mem_prodBuildingSet_iff.mpr (Or.inr ⟨{v₂}, hB₂.singleton_mem v₂, by simp⟩)
  · rcases mem_prodBuildingSet_iff.mp hS with ⟨S₁, hS₁, rfl⟩ | ⟨S₂, hS₂, rfl⟩ <;>
      rcases mem_prodBuildingSet_iff.mp hT with ⟨T₁, hT₁, rfl⟩ | ⟨T₂, hT₂, rfl⟩
    · refine mem_prodBuildingSet_iff.mpr (Or.inl ⟨S₁ ∪ T₁, hB₁.union_mem hS₁ hT₁ ?_, ?_⟩)
      · rwa [← Finset.disjoint_map (Function.Embedding.inl (α := V₁) (β := V₂))]
      · exact Finset.map_union S₁ T₁
    · exact (hnd (map_inl_disjoint_map_inr S₁ T₂)).elim
    · exact (hnd (map_inl_disjoint_map_inr T₁ S₂).symm).elim
    · refine mem_prodBuildingSet_iff.mpr (Or.inr ⟨S₂ ∪ T₂, hB₂.union_mem hS₂ hT₂ ?_, ?_⟩)
      · rwa [← Finset.disjoint_map (Function.Embedding.inr (α := V₁) (β := V₂))]
      · exact Finset.map_union S₂ T₂

theorem IsBuildingSet.card_prodBuildingSet {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Finset (Finset V₁)} (hB₁ : IsBuildingSet B₁) (B₂ : Finset (Finset V₂)) :
    (PaperLib.Nestohedron.prodBuildingSet B₁ B₂).card = B₁.card + B₂.card := by
  rw [prodBuildingSet_def, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ (Finset.map_injective _),
    Finset.card_image_of_injective _ (Finset.map_injective _)]
  rw [Finset.disjoint_left]; rintro S h₁ h₂
  rcases Finset.mem_image.mp h₁ with ⟨S₁, hS₁, rfl⟩
  rcases Finset.mem_image.mp h₂ with ⟨S₂, _, h_eq⟩
  obtain ⟨v, hv⟩ := hB₁.nonempty_of_mem hS₁
  have hmem : Sum.inl v ∈ S₂.map (Function.Embedding.inr (α := V₁) (β := V₂)) :=
    h_eq ▸ Finset.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem; simp at hw

private lemma finsetCongr_sumCongr_map_inl {V₁ V₂ W₁ W₂ : Type*} (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)
    (S : Finset V₁) :
    (e₁.sumCongr e₂).finsetCongr (S.map (Function.Embedding.inl (α := V₁) (β := V₂))) =
      (e₁.finsetCongr S).map (Function.Embedding.inl (α := W₁) (β := W₂)) := by
  ext (x | y) <;> simp [Equiv.finsetCongr_apply]

private lemma finsetCongr_sumCongr_map_inr {V₁ V₂ W₁ W₂ : Type*} (e₁ : V₁ ≃ W₁) (e₂ : V₂ ≃ W₂)
    (S : Finset V₂) :
    (e₁.sumCongr e₂).finsetCongr (S.map (Function.Embedding.inr (α := V₁) (β := V₂))) =
      (e₂.finsetCongr S).map (Function.Embedding.inr (α := W₁) (β := W₂)) := by
  ext (x | y) <;> simp [Equiv.finsetCongr_apply]

/-- Products respect building set equivalence. -/
theorem IsBuildingSetEquiv.prodBuildingSet {V₁ V₂ W₁ W₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq W₁] [DecidableEq W₂]
    {B₁ : Finset (Finset V₁)} {B₁' : Finset (Finset W₁)}
    {B₂ : Finset (Finset V₂)} {B₂' : Finset (Finset W₂)}
    (h₁ : IsBuildingSetEquiv B₁ B₁') (h₂ : IsBuildingSetEquiv B₂ B₂') :
    IsBuildingSetEquiv (PaperLib.Nestohedron.prodBuildingSet B₁ B₂)
      (PaperLib.Nestohedron.prodBuildingSet B₁' B₂') := by
  obtain ⟨e₁, rfl⟩ := isBuildingSetEquiv_iff.mp h₁
  obtain ⟨e₂, rfl⟩ := isBuildingSetEquiv_iff.mp h₂
  refine ⟨e₁.sumCongr e₂, ?_⟩; ext S
  simp only [mem_mapBuildingSet_iff, mem_prodBuildingSet_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨T₁, hT₁, hS⟩ | ⟨T₂, hT₂, hS⟩)
    · refine Or.inl ⟨e₁.finsetCongr T₁, ?_, ?_⟩
      · rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]; exact hT₁
      · have h' := congrArg (e₁.sumCongr e₂).finsetCongr hS
        rw [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply] at h'
        rw [← h', finsetCongr_sumCongr_map_inl]
    · refine Or.inr ⟨e₂.finsetCongr T₂, ?_, ?_⟩
      · rw [← Equiv.finsetCongr_symm, Equiv.symm_apply_apply]; exact hT₂
      · have h' := congrArg (e₁.sumCongr e₂).finsetCongr hS
        rw [← Equiv.finsetCongr_symm, Equiv.apply_symm_apply] at h'
        rw [← h', finsetCongr_sumCongr_map_inr]
  · rintro (⟨T₁, hT₁, rfl⟩ | ⟨T₂, hT₂, rfl⟩)
    · refine Or.inl ⟨e₁.symm.finsetCongr T₁, hT₁, ?_⟩
      rw [Equiv.sumCongr_symm, finsetCongr_sumCongr_map_inl]
    · refine Or.inr ⟨e₂.symm.finsetCongr T₂, hT₂, ?_⟩
      rw [Equiv.sumCongr_symm, finsetCongr_sumCongr_map_inr]

/-- Minimal building set closure `buildingSetClosure F` containing every nonempty member of `F`. -/
def buildingSetClosure {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    Finset (Finset V) :=
  (Finset.univ.powerset.erase ∅).filter fun S ↦
    ∀ B ∈ (Finset.univ.powerset.erase ∅).powerset,
      IsBuildingSet B → (∀ T ∈ F, T.Nonempty → T ∈ B) → S ∈ B

/-- Definitional unfolding of `buildingSetClosure`. -/
lemma buildingSetClosure_def {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    buildingSetClosure F =
      (Finset.univ.powerset.erase ∅).filter fun S ↦
        ∀ B ∈ (Finset.univ.powerset.erase ∅).powerset,
          IsBuildingSet B → (∀ T ∈ F, T.Nonempty → T ∈ B) → S ∈ B := by rfl

/-- Membership characterization in `buildingSetClosure F`. -/
lemma mem_buildingSetClosure_iff {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {S : Finset V} :
    S ∈ buildingSetClosure F ↔
      S.Nonempty ∧ ∀ B : Finset (Finset V), IsBuildingSet B →
        (∀ T ∈ F, T.Nonempty → T ∈ B) → S ∈ B := by
  rw [buildingSetClosure_def, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
  refine ⟨fun ⟨⟨hne, _⟩, h⟩ ↦ ⟨Finset.nonempty_iff_ne_empty.mpr hne, fun B hB hFB ↦ ?_⟩,
    fun ⟨hne, h⟩ ↦ ⟨⟨hne.ne_empty, Finset.subset_univ S⟩, fun B _ hB hFB ↦ h B hB hFB⟩⟩
  refine h B (Finset.mem_powerset.mpr fun T hT ↦ Finset.mem_erase.mpr
    ⟨(hB.nonempty_of_mem hT).ne_empty, Finset.mem_powerset.mpr (Finset.subset_univ T)⟩) hB hFB

/-- The building set closure of any family is a building set. -/
theorem isBuildingSet_buildingSetClosure {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Finset V)) : IsBuildingSet (buildingSetClosure F) := by
  refine isBuildingSet_iff.mpr
    ⟨fun S hS ↦ (mem_buildingSetClosure_iff.mp hS).1, fun v ↦ ?_, fun S₁ S₂ h₁ h₂ hnd ↦ ?_⟩
  · exact mem_buildingSetClosure_iff.mpr
      ⟨Finset.singleton_nonempty v, fun B hB _ ↦ hB.singleton_mem v⟩
  · rw [mem_buildingSetClosure_iff] at h₁ h₂ ⊢
    exact ⟨h₁.1.mono Finset.subset_union_left, fun B hB hFB ↦
      hB.union_mem (h₁.2 B hB hFB) (h₂.2 B hB hFB) hnd⟩

lemma mem_buildingSetClosure_of_mem {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} {S : Finset V} (hSF : S ∈ F) (hSne : S.Nonempty) :
    S ∈ buildingSetClosure F :=
  mem_buildingSetClosure_iff.mpr ⟨hSne, fun _ _ hFB ↦ hFB S hSF hSne⟩

/-- Every collection of nonempty subsets is contained in its building set closure. -/
theorem subset_buildingSetClosure {V : Type*} [Fintype V] [DecidableEq V]
    {F : Finset (Finset V)} (hF : ∀ S ∈ F, S.Nonempty) : F ⊆ buildingSetClosure F :=
  fun S hS ↦ mem_buildingSetClosure_of_mem hS (hF S hS)

/-- Minimality of `buildingSetClosure F`. -/
theorem buildingSetClosure_subset {V : Type*} [Fintype V] [DecidableEq V]
    {F B : Finset (Finset V)} (hB : IsBuildingSet B) (hFB : F ⊆ B) :
    buildingSetClosure F ⊆ B :=
  fun _ hS ↦ (mem_buildingSetClosure_iff.mp hS).2 B hB fun _ hT _ ↦ hFB hT

lemma IsBuildingSet.buildingSetClosure_eq_self {V : Type*} [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsBuildingSet B) : buildingSetClosure B = B :=
  Finset.Subset.antisymm (buildingSetClosure_subset hB Finset.Subset.rfl)
    (subset_buildingSetClosure fun _ hS ↦ hB.nonempty_of_mem hS)

lemma buildingSetClosure_mono {V : Type*} [Fintype V] [DecidableEq V]
    {F₁ F₂ : Finset (Finset V)} (h : F₁ ⊆ F₂) : buildingSetClosure F₁ ⊆ buildingSetClosure F₂ :=
  fun _ hS ↦ mem_buildingSetClosure_iff.mpr
    ⟨(mem_buildingSetClosure_iff.mp hS).1, fun B hB hF₂B ↦
      (mem_buildingSetClosure_iff.mp hS).2 B hB fun T hT hTne ↦ hF₂B T (h hT) hTne⟩

@[simp]
lemma buildingSetClosure_idem {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    buildingSetClosure (buildingSetClosure F) = buildingSetClosure F :=
  (isBuildingSet_buildingSetClosure F).buildingSetClosure_eq_self

section Extension

variable {V : Type*} [DecidableEq V]

/-- Reverse-inclusion building set step: adjoining an inclusion-maximal element `S` of
`B₁ \ B₀` to `B₀` yields a building set. -/
theorem IsBuildingSet.insert_of_maximal_sdiff {B₀ B₁ : Finset (Finset V)}
    (hB₀ : IsBuildingSet B₀) (hB₁ : IsBuildingSet B₁) (h₀₁ : B₀ ⊆ B₁) {S : Finset V}
    (hS : S ∈ B₁ \ B₀) (hmax : ∀ T ∈ B₁ \ B₀, S ⊆ T → S = T) :
    IsBuildingSet (insert S B₀) := by
  have hSB₁ : S ∈ B₁ := (Finset.mem_sdiff.mp hS).1
  have hsub : insert S B₀ ⊆ B₁ := Finset.insert_subset_iff.mpr ⟨hSB₁, h₀₁⟩
  refine isBuildingSet_iff.mpr ⟨fun T hT ↦ hB₁.nonempty_of_mem (hsub hT),
    fun v ↦ Finset.mem_insert_of_mem (hB₀.singleton_mem v), fun A C hA hC hnd ↦ ?_⟩
  rcases Finset.mem_insert.mp hA with rfl | hAB₀
  · have hUB₁ : A ∪ C ∈ B₁ := hB₁.union_mem hSB₁ (hsub hC) hnd
    by_cases hUB₀ : A ∪ C ∈ B₀
    · exact Finset.mem_insert_of_mem hUB₀
    · exact (hmax (A ∪ C) (Finset.mem_sdiff.mpr ⟨hUB₁, hUB₀⟩) Finset.subset_union_left) ▸
        Finset.mem_insert_self A B₀
  · rcases Finset.mem_insert.mp hC with rfl | hCB₀
    · have hUB₁ : A ∪ C ∈ B₁ := hB₁.union_mem (h₀₁ hAB₀) hSB₁ hnd
      by_cases hUB₀ : A ∪ C ∈ B₀
      · exact Finset.mem_insert_of_mem hUB₀
      · exact (hmax (A ∪ C) (Finset.mem_sdiff.mpr ⟨hUB₁, hUB₀⟩) Finset.subset_union_right) ▸
          Finset.mem_insert_self C B₀
    · exact Finset.mem_insert_of_mem (hB₀.union_mem hAB₀ hCB₀ hnd)

/-- Connected reverse-inclusion building set step: adjoining an inclusion-maximal element `S`
of `B₁ \ B₀` to a connected building set `B₀` yields a connected building set. -/
theorem IsConnectedBuildingSet.insert_of_maximal_sdiff [Fintype V] {B₀ B₁ : Finset (Finset V)}
    (hB₀ : IsConnectedBuildingSet B₀) (hB₁ : IsBuildingSet B₁) (h₀₁ : B₀ ⊆ B₁) {S : Finset V}
    (hS : S ∈ B₁ \ B₀) (hmax : ∀ T ∈ B₁ \ B₀, S ⊆ T → S = T) :
    IsConnectedBuildingSet (insert S B₀) :=
  isConnectedBuildingSet_iff.mpr ⟨hB₀.isBuildingSet.insert_of_maximal_sdiff hB₁ h₀₁ hS hmax,
    Finset.mem_insert_of_mem hB₀.univ_mem⟩

end Extension

end ProdClosureAndExtension

/-! ### 3. Standard families and graphical building sets -/

section StandardFamilies

/-- The singleton building set `{{v} | v : V}` on a finite type `V`. -/
def singletonsBuildingSet (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.image singleton

lemma singletonsBuildingSet_def (V : Type*) [Fintype V] [DecidableEq V] :
    singletonsBuildingSet V = Finset.univ.image singleton := by rfl

@[grind =]
lemma mem_singletonsBuildingSet_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V} :
    S ∈ singletonsBuildingSet V ↔ ∃ v : V, S = {v} := by
  simp only [singletonsBuildingSet_def, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, hv.symm⟩⟩

theorem isBuildingSet_singletonsBuildingSet (V : Type*) [Fintype V] [DecidableEq V] :
    IsBuildingSet (singletonsBuildingSet V) := by
  refine isBuildingSet_iff.mpr ⟨fun S hS ↦ ?_,
    fun v ↦ mem_singletonsBuildingSet_iff.mpr ⟨v, rfl⟩, fun S₁ S₂ h₁ h₂ hnd ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := mem_singletonsBuildingSet_iff.mp hS; exact Finset.singleton_nonempty v
  · obtain ⟨v₁, rfl⟩ := mem_singletonsBuildingSet_iff.mp h₁
    obtain ⟨v₂, rfl⟩ := mem_singletonsBuildingSet_iff.mp h₂
    rw [Finset.not_disjoint_iff] at hnd; obtain ⟨x, hx₁, hx₂⟩ := hnd
    obtain rfl : x = v₁ := Finset.mem_singleton.mp hx₁
    obtain rfl : x = v₂ := Finset.mem_singleton.mp hx₂
    rw [Finset.union_idempotent]; exact mem_singletonsBuildingSet_iff.mpr ⟨x, rfl⟩

theorem not_isConnectedBuildingSet_singletonsBuildingSet (V : Type*) [Fintype V] [DecidableEq V]
    [Nontrivial V] : ¬ IsConnectedBuildingSet (singletonsBuildingSet V) := by
  intro hconn; obtain ⟨v, hv⟩ := mem_singletonsBuildingSet_iff.mp hconn.univ_mem
  obtain ⟨w, hne⟩ := exists_ne v; exact hne (Finset.mem_singleton.mp (hv ▸ Finset.mem_univ w))

/-- The simplex building set `{Finset.univ} ∪ {{v} | v : V}` on a finite type `V`. -/
def simplexBuildingSet (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  insert Finset.univ (singletonsBuildingSet V)

lemma simplexBuildingSet_def (V : Type*) [Fintype V] [DecidableEq V] :
    simplexBuildingSet V = insert Finset.univ (singletonsBuildingSet V) := by rfl

@[grind =]
lemma mem_simplexBuildingSet_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V} :
    S ∈ simplexBuildingSet V ↔ S = Finset.univ ∨ ∃ v : V, S = {v} := by
  simp [simplexBuildingSet_def, mem_singletonsBuildingSet_iff]

theorem isBuildingSet_simplexBuildingSet (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    IsBuildingSet (simplexBuildingSet V) := by
  refine isBuildingSet_iff.mpr ⟨fun S hS ↦ ?_,
    fun v ↦ mem_simplexBuildingSet_iff.mpr (Or.inr ⟨v, rfl⟩), fun S₁ S₂ h₁ h₂ hnd ↦ ?_⟩
  · rcases mem_simplexBuildingSet_iff.mp hS with rfl | ⟨v, rfl⟩
    · exact Finset.univ_nonempty
    · exact Finset.singleton_nonempty v
  · rcases mem_simplexBuildingSet_iff.mp h₁ with rfl | ⟨v₁, rfl⟩
    · simp [mem_simplexBuildingSet_iff]
    · rcases mem_simplexBuildingSet_iff.mp h₂ with rfl | ⟨v₂, rfl⟩
      · simp [mem_simplexBuildingSet_iff]
      · rw [Finset.not_disjoint_iff] at hnd; obtain ⟨x, hx₁, hx₂⟩ := hnd
        obtain rfl : x = v₁ := Finset.mem_singleton.mp hx₁
        obtain rfl : x = v₂ := Finset.mem_singleton.mp hx₂
        rw [Finset.union_idempotent]; exact mem_simplexBuildingSet_iff.mpr (Or.inr ⟨x, rfl⟩)

theorem isConnectedBuildingSet_simplexBuildingSet (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] : IsConnectedBuildingSet (simplexBuildingSet V) :=
  isConnectedBuildingSet_iff.mpr
    ⟨isBuildingSet_simplexBuildingSet V, mem_simplexBuildingSet_iff.mpr (Or.inl rfl)⟩

/-- The permutohedron building set `2^V \ {∅}` of all nonempty subsets of `V`. -/
def permutohedronBuildingSet (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  Finset.univ.powerset.erase ∅

lemma permutohedronBuildingSet_def (V : Type*) [Fintype V] [DecidableEq V] :
    permutohedronBuildingSet V = Finset.univ.powerset.erase ∅ := by rfl

@[simp, grind =]
lemma mem_permutohedronBuildingSet_iff {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V} :
    S ∈ permutohedronBuildingSet V ↔ S.Nonempty := by
  simp [permutohedronBuildingSet_def, Finset.nonempty_iff_ne_empty]

theorem isBuildingSet_permutohedronBuildingSet (V : Type*) [Fintype V] [DecidableEq V] :
    IsBuildingSet (permutohedronBuildingSet V) := by
  refine isBuildingSet_iff.mpr ⟨fun _ hS ↦ mem_permutohedronBuildingSet_iff.mp hS,
    fun v ↦ mem_permutohedronBuildingSet_iff.mpr (Finset.singleton_nonempty v),
    fun _ _ h₁ _ _ ↦ mem_permutohedronBuildingSet_iff.mpr
      ((mem_permutohedronBuildingSet_iff.mp h₁).mono Finset.subset_union_left)⟩

theorem isConnectedBuildingSet_permutohedronBuildingSet (V : Type*) [Fintype V] [DecidableEq V]
    [Nonempty V] : IsConnectedBuildingSet (permutohedronBuildingSet V) :=
  isConnectedBuildingSet_iff.mpr ⟨isBuildingSet_permutohedronBuildingSet V,
    mem_permutohedronBuildingSet_iff.mpr Finset.univ_nonempty⟩

/-- The associahedron building set of nonempty intervals `[i, j]` in `Fin n`. -/
def associahedronBuildingSet (n : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).image
    fun p ↦ Finset.Icc p.1 p.2

lemma associahedronBuildingSet_def (n : ℕ) :
    associahedronBuildingSet n =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≤ p.2).image
        fun p ↦ Finset.Icc p.1 p.2 := by rfl

@[grind =]
lemma mem_associahedronBuildingSet_iff {n : ℕ} {S : Finset (Fin n)} :
    S ∈ associahedronBuildingSet n ↔ ∃ i j : Fin n, i ≤ j ∧ S = Finset.Icc i j := by
  simp only [associahedronBuildingSet_def, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩, fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, h.symm⟩⟩

/-- Graphical building set `B(G)` consisting of all `J : Finset V` inducing connected
subgraphs of `G`. -/
noncomputable def graphicalBuildingSet {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical exact Finset.univ.powerset.filter fun J ↦ (G.induce (J : Set V)).Connected

lemma graphicalBuildingSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphicalBuildingSet G =
      @Finset.filter (Finset V) (fun J ↦ (G.induce (J : Set V)).Connected) (Classical.decPred _)
        Finset.univ.powerset := by rfl

@[simp, grind =]
lemma mem_graphicalBuildingSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {J : Finset V} :
    J ∈ graphicalBuildingSet G ↔ (G.induce (J : Set V)).Connected := by
  classical simp [graphicalBuildingSet_def]

/-- The graphical building set `B(G)` of any simple graph `G` is a building set. -/
theorem isBuildingSet_graphicalBuildingSet {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsBuildingSet (graphicalBuildingSet G) := by
  refine isBuildingSet_iff.mpr ⟨fun J hJ ↦ ?_, fun v ↦ ?_, fun S₁ S₂ h₁ h₂ hnd ↦ ?_⟩
  · obtain ⟨⟨v, hv⟩⟩ := (mem_graphicalBuildingSet_iff.mp hJ).nonempty; exact ⟨v, hv⟩
  · rw [mem_graphicalBuildingSet_iff, Finset.coe_singleton, SimpleGraph.connected_iff]
    exact ⟨SimpleGraph.Preconnected.of_subsingleton, ⟨⟨v, Set.mem_singleton v⟩⟩⟩
  · rw [mem_graphicalBuildingSet_iff] at h₁ h₂ ⊢; rw [Finset.coe_union]
    refine SimpleGraph.induce_union_connected h₁.preconnected h₂.preconnected ?_
    rw [Finset.not_disjoint_iff] at hnd; obtain ⟨v, hv₁, hv₂⟩ := hnd; exact ⟨v, hv₁, hv₂⟩

/-- `graphicalBuildingSet G` is connected if and only if `G` is connected. -/
theorem isConnectedBuildingSet_graphicalBuildingSet_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : IsConnectedBuildingSet (graphicalBuildingSet G) ↔ G.Connected := by
  rw [isConnectedBuildingSet_iff, mem_graphicalBuildingSet_iff, Finset.coe_univ]
  exact ⟨fun h ↦ G.induceUnivIso.connected_iff.mp h.2,
    fun h ↦ ⟨isBuildingSet_graphicalBuildingSet G, G.induceUnivIso.connected_iff.mpr h⟩⟩

/-- The permutohedron building set on `V` equals `graphicalBuildingSet ⊤`. -/
theorem permutohedronBuildingSet_eq_graphicalBuildingSet_top (V : Type*) [Fintype V]
    [DecidableEq V] : permutohedronBuildingSet V = graphicalBuildingSet (⊤ : SimpleGraph V) := by
  ext S; rw [mem_permutohedronBuildingSet_iff, mem_graphicalBuildingSet_iff]
  have hind : (⊤ : SimpleGraph V).induce (S : Set V) = ⊤ := by ext ⟨a, ha⟩ ⟨b, hb⟩; simp
  rw [hind, SimpleGraph.connected_top_iff, Set.nonempty_coe_sort, Finset.coe_nonempty]

private lemma pathGraph_induce_Icc_connected {n : ℕ} {i j : Fin n} (hij : i ≤ j) :
    ((SimpleGraph.pathGraph n).induce (Finset.Icc i j : Set (Fin n))).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨i, Finset.mem_coe.mpr (Finset.left_mem_Icc.mpr hij)⟩, ?_⟩
  have hreach : ∀ (d : ℕ) (k : Fin n) (hk : k ∈ (Finset.Icc i j : Set (Fin n))),
      k.val = i.val + d →
      ((SimpleGraph.pathGraph n).induce (Finset.Icc i j : Set (Fin n))).Reachable
        ⟨i, Finset.mem_coe.mpr (Finset.left_mem_Icc.mpr hij)⟩ ⟨k, hk⟩ := by
    intro d; induction d with
    | zero =>
      intro k hk hd; obtain rfl : k = i := Fin.ext (by omega); exact SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro k hk hd
      have hk_lt : i.val + d < n := by have := k.isLt; omega
      have hkj : k.val ≤ j.val := (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).2
      let prev : Fin n := ⟨i.val + d, hk_lt⟩
      have hprev_mem : prev ∈ (Finset.Icc i j : Set (Fin n)) := Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr ⟨Fin.mk_le_of_le_val (Nat.le_add_right _ _),
          Fin.le_def.mpr (by dsimp [prev]; omega)⟩)
      refine (ih prev hprev_mem rfl).trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.induce_adj, SimpleGraph.pathGraph_adj]
      exact Or.inl (by dsimp [prev]; exact hd.symm)
  rintro ⟨k, hk⟩
  exact hreach (k.val - i.val) k hk
    (Nat.add_sub_cancel' (Finset.mem_Icc.mp (Finset.mem_coe.mp hk)).1).symm

/-- The associahedron building set on `Fin n` equals `graphicalBuildingSet (pathGraph n)`. -/
theorem associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph (n : ℕ) :
    associahedronBuildingSet n = graphicalBuildingSet (SimpleGraph.pathGraph n) := by
  ext S; rw [mem_associahedronBuildingSet_iff, mem_graphicalBuildingSet_iff]
  refine ⟨?_, fun hconn ↦ ?_⟩
  · rintro ⟨i, j, hij, rfl⟩; exact pathGraph_induce_Icc_connected hij
  · obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    have hSne : S.Nonempty := ⟨v₀, hv₀⟩
    let i := S.min' hSne; let j := S.max' hSne
    have hiS : i ∈ S := Finset.min'_mem S hSne
    have hjS : j ∈ S := Finset.max'_mem S hSne
    refine ⟨i, j, Finset.min'_le S j hjS, Finset.Subset.antisymm
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩)
      fun k hk ↦ ?_⟩
    rcases Finset.mem_Icc.mp hk with ⟨hik, hkj⟩; by_contra hkS
    obtain ⟨w⟩ := hconn.preconnected ⟨i, hiS⟩ ⟨j, hjS⟩
    let L : Set (S : Set (Fin n)) := {x | x.1 < k}
    have hiL : (⟨i, hiS⟩ : (S : Set (Fin n))) ∈ L :=
      lt_of_le_of_ne hik fun h_eq ↦ hkS (h_eq ▸ hiS)
    have hjL : (⟨j, hjS⟩ : (S : Set (Fin n))) ∉ L := not_lt_of_ge hkj
    obtain ⟨d, -, ha, hb⟩ := w.exists_boundary_dart L hiL hjL
    have hadj : (SimpleGraph.pathGraph n).Adj d.fst.1 d.snd.1 := d.adj
    rw [SimpleGraph.pathGraph_adj] at hadj
    have ha_lt : d.fst.1.val < k.val := ha
    have hb_ge : k.val ≤ d.snd.1.val := not_lt.mp hb
    exact hkS (Fin.ext (by omega : d.snd.1.val = k.val) ▸ d.snd.2)

theorem isBuildingSet_associahedronBuildingSet (n : ℕ) :
    IsBuildingSet (associahedronBuildingSet n) := by
  rw [associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph]
  exact isBuildingSet_graphicalBuildingSet _

theorem isConnectedBuildingSet_associahedronBuildingSet {n : ℕ} (hn : n ≠ 0) :
    IsConnectedBuildingSet (associahedronBuildingSet n) := by
  rw [associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph,
    isConnectedBuildingSet_graphicalBuildingSet_iff, SimpleGraph.connected_pathGraph]
  exact hn

end StandardFamilies

/-! ### 4. Separation and non-vacuity witnesses -/

section Witnesses

theorem exists_isBuildingSet_not_isConnected :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B : Finset (Finset V)), IsBuildingSet B ∧ ¬ IsConnectedBuildingSet B :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, singletonsBuildingSet (Fin 2),
    isBuildingSet_singletonsBuildingSet (Fin 2),
    not_isConnectedBuildingSet_singletonsBuildingSet (Fin 2)⟩

theorem exists_isConnectedBuildingSet :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B : Finset (Finset V)), IsConnectedBuildingSet B :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, simplexBuildingSet (Fin 2),
    isConnectedBuildingSet_simplexBuildingSet (Fin 2)⟩

theorem exists_not_isBuildingSet :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B : Finset (Finset V)), ¬ IsBuildingSet B :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, ∅, fun h ↦ by
    have h0 := h.singleton_mem (0 : Fin 2); simp at h0⟩

theorem exists_isBuildingSetEquiv :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B₁ B₂ : Finset (Finset V)), IsBuildingSet B₁ ∧ IsBuildingSetEquiv B₁ B₂ :=
  ⟨Fin 2, inferInstance, inferInstance, inferInstance, simplexBuildingSet (Fin 2),
    simplexBuildingSet (Fin 2), isBuildingSet_simplexBuildingSet (Fin 2),
    IsBuildingSetEquiv.refl _⟩

theorem exists_not_isBuildingSetEquiv :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B₁ B₂ : Finset (Finset V)), IsBuildingSet B₁ ∧ IsBuildingSet B₂ ∧
        ¬ IsBuildingSetEquiv B₁ B₂ := by
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance,
    singletonsBuildingSet (Fin 2), simplexBuildingSet (Fin 2),
    isBuildingSet_singletonsBuildingSet (Fin 2), isBuildingSet_simplexBuildingSet (Fin 2), ?_⟩
  intro h; have hcard := h.card_eq; revert hcard; decide

/-- The connected simplex building set on `Fin 3` is not graphical for any `SimpleGraph (Fin 3)`. -/
theorem not_exists_graphicalBuildingSet_eq_simplexBuildingSet_three :
    ¬ ∃ G : SimpleGraph (Fin 3), simplexBuildingSet (Fin 3) = graphicalBuildingSet G := by
  rintro ⟨G, hG⟩
  have hconn : G.Connected := by
    rw [← isConnectedBuildingSet_graphicalBuildingSet_iff, ← hG]
    exact isConnectedBuildingSet_simplexBuildingSet (Fin 3)
  obtain ⟨v, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial (0 : Fin 3)
  have hpair : ({0, v} : Finset (Fin 3)) ∈ graphicalBuildingSet G := by
    rw [mem_graphicalBuildingSet_iff, Finset.coe_insert, Finset.coe_singleton]
    exact SimpleGraph.induce_pair_connected_of_adj hadj
  rw [← hG, mem_simplexBuildingSet_iff] at hpair
  have hcard : ({0, v} : Finset (Fin 3)).card = 2 := Finset.card_pair hadj.ne
  rcases hpair with huniv | ⟨w, hw⟩
  · have h3 : ({0, v} : Finset (Fin 3)).card = 3 := by rw [huniv]; decide
    omega
  · have h1 : ({0, v} : Finset (Fin 3)).card = 1 := by rw [hw, Finset.card_singleton]
    omega

theorem exists_not_graphicalBuildingSet :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B : Finset (Finset V)), IsConnectedBuildingSet B ∧ ∀ G : SimpleGraph V,
        B ≠ graphicalBuildingSet G :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, simplexBuildingSet (Fin 3),
    isConnectedBuildingSet_simplexBuildingSet (Fin 3),
    fun G h ↦ not_exists_graphicalBuildingSet_eq_simplexBuildingSet_three ⟨G, h⟩⟩

theorem exists_graphicalBuildingSet :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nontrivial V)
      (B : Finset (Finset V)) (G : SimpleGraph V),
      IsConnectedBuildingSet B ∧ B = graphicalBuildingSet G :=
  ⟨Fin 3, inferInstance, inferInstance, inferInstance, associahedronBuildingSet 3,
    SimpleGraph.pathGraph 3, isConnectedBuildingSet_associahedronBuildingSet (by decide),
    associahedronBuildingSet_eq_graphicalBuildingSet_pathGraph 3⟩

end Witnesses

end PaperLib.Nestohedron
