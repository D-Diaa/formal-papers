module

public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import PaperLib.Combinatorics.Polytope.Nestohedron.BuildingSet

/-!
# Nested Sets, Flag Building Sets, Residual Partitions, and One-Step Insertion

This module develops nested sets for arbitrary (not necessarily connected) finite building sets,
the nested-set simplicial precomplex `nestedSetComplex`, flag building sets (`IsFlagBuildingSet`),
flagness of graphical building sets, non-containing-overlap witness existence, residual
partitions and triangular inversion for maximal nested sets, and the one-step insertion bridge for
single-element building set extensions.

## Main definitions

- `PaperLib.Nestohedron.BuildingFacet`, `PaperLib.Nestohedron.AreCompatible`,
  `PaperLib.Nestohedron.IsPairwiseCompatible`, `PaperLib.Nestohedron.HasNoDisjointUnionIn`,
  `PaperLib.Nestohedron.IsNestedSet`, `PaperLib.Nestohedron.nestedSetComplex`,
  `PaperLib.Nestohedron.IsFlagBuildingSet`, `PaperLib.Nestohedron.nestedResidual`,
  `PaperLib.Nestohedron.IsMaximalNestedSet`.

## Main results

- `PaperLib.Nestohedron.isFlagBuildingSet_graphicalBuildingSet`,
  `PaperLib.Nestohedron.not_isFlagBuildingSet_simplexBuildingSet`: flagness of graphical
  building sets and non-flagness of simplex building sets on `≥ 3` vertices.
- `PaperLib.Nestohedron.sdiff_biUnion_nonContainingOverlaps_nonempty`,
  `PaperLib.Nestohedron.IsMaximalNestedSet.card_eq`,
  `PaperLib.Nestohedron.IsMaximalNestedSet.eq_of_sum_eq`,
  `PaperLib.Nestohedron.isNestedSet_insert_iff`: residual partitions, maximal cardinality,
  triangular sum inversion, and one-step insertion.

## References

- A. Postnikov, *Permutohedra, Associahedra, and Beyond*, Int. Math. Res. Not. IMRN (2009),
  no. 6, 1026–1106. DOI: 10.1093/imrn/rnn153.
- A. Zelevinsky, *Nested Complexes and their Polyhedral Realizations*, Pure Appl. Math. Q. 2
  (2006), no. 3, 655–671. DOI: 10.4310/pamq.2006.v2.n3.a3.
-/

public section

namespace PaperLib.Nestohedron

/-! ### 1. Building facets, compatibility, and nested sets -/

section FacetsAndNested

variable {V : Type*}

/-- Facet subtype `B \ maxSubsetsOf B Finset.univ` of proper building set elements. -/
abbrev BuildingFacet [Fintype V] [DecidableEq V] (B : Finset (Finset V)) : Type _ :=
  {S : Finset V // S ∈ B \ maxSubsetsOf B Finset.univ}

/-- For a connected building set `B`, `B \ maxSubsetsOf B Finset.univ = B.erase Finset.univ`. -/
theorem sdiff_maxSubsetsOf_univ_of_isConnected [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) :
    B \ maxSubsetsOf B Finset.univ = B.erase Finset.univ := by
  rw [maxSubsetsOf_univ_of_isConnected hB, Finset.sdiff_singleton_eq_erase]

lemma buildingFacet_mem [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (S : BuildingFacet B) : (S : Finset V) ∈ B \ maxSubsetsOf B Finset.univ := S.2

lemma BuildingFacet.mem_buildingSet [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (S : BuildingFacet B) : (S : Finset V) ∈ B := (Finset.mem_sdiff.mp S.2).1

lemma BuildingFacet.notMem_maxSubsetsOf_univ [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (S : BuildingFacet B) : (S : Finset V) ∉ maxSubsetsOf B Finset.univ :=
  (Finset.mem_sdiff.mp S.2).2

lemma BuildingFacet.nonempty [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    (hB : IsBuildingSet B) (S : BuildingFacet B) : (S : Finset V).Nonempty :=
  hB.nonempty_of_mem S.mem_buildingSet

/-- Two subsets are compatible if one contains the other or they are disjoint. -/
def AreCompatible (S₁ S₂ : Finset V) : Prop :=
  S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ ∨ Disjoint S₁ S₂

/-- Equivalence unfolding `AreCompatible`. -/
@[simp, grind =]
lemma areCompatible_iff {S₁ S₂ : Finset V} :
    AreCompatible S₁ S₂ ↔ S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ ∨ Disjoint S₁ S₂ := Iff.rfl

instance instDecidableRelAreCompatible [DecidableEq V] :
    DecidableRel (AreCompatible (V := V)) := fun S₁ S₂ ↦
  decidable_of_iff (S₁ ⊆ S₂ ∨ S₂ ⊆ S₁ ∨ Disjoint S₁ S₂) areCompatible_iff.symm

lemma AreCompatible.refl (S : Finset V) : AreCompatible S S :=
  areCompatible_iff.mpr (Or.inl Finset.Subset.rfl)

lemma AreCompatible.symm {S₁ S₂ : Finset V} (h : AreCompatible S₁ S₂) : AreCompatible S₂ S₁ := by
  rcases areCompatible_iff.mp h with h₁₂ | h₂₁ | hdisj
  · exact areCompatible_iff.mpr (Or.inr (Or.inl h₁₂))
  · exact areCompatible_iff.mpr (Or.inl h₂₁)
  · exact areCompatible_iff.mpr (Or.inr (Or.inr hdisj.symm))

/-- A finset `N` is pairwise compatible if every pair of elements in `N` is compatible. -/
def IsPairwiseCompatible (N : Finset (Finset V)) : Prop :=
  ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ N → S₂ ∈ N → AreCompatible S₁ S₂

/-- Equivalence unfolding `IsPairwiseCompatible`. -/
@[grind =]
lemma isPairwiseCompatible_iff {N : Finset (Finset V)} :
    IsPairwiseCompatible N ↔ ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ N → S₂ ∈ N → AreCompatible S₁ S₂ :=
  Iff.rfl

instance instDecidablePredIsPairwiseCompatible [DecidableEq V] :
    DecidablePred (IsPairwiseCompatible (V := V)) := fun N ↦
  decidable_of_iff (∀ S₁ ∈ N, ∀ S₂ ∈ N, AreCompatible S₁ S₂)
    ⟨fun h ↦ isPairwiseCompatible_iff.mpr fun _ _ ha hb ↦ h _ ha _ hb,
      fun h _ h₁ _ h₂ ↦ isPairwiseCompatible_iff.mp h h₁ h₂⟩

lemma IsPairwiseCompatible.subset {N₁ N₂ : Finset (Finset V)} (hsub : N₁ ⊆ N₂)
    (h : IsPairwiseCompatible N₂) : IsPairwiseCompatible N₁ :=
  isPairwiseCompatible_iff.mpr fun _ _ h₁ h₂ ↦ isPairwiseCompatible_iff.mp h (hsub h₁) (hsub h₂)

lemma isPairwiseCompatible_empty : IsPairwiseCompatible (∅ : Finset (Finset V)) :=
  isPairwiseCompatible_iff.mpr fun _ _ h ↦ (Finset.notMem_empty _ h).elim

lemma isPairwiseCompatible_singleton (S : Finset V) : IsPairwiseCompatible ({S} : Finset _) := by
  rw [isPairwiseCompatible_iff]; intro S₁ S₂ h₁ h₂
  rcases Finset.mem_singleton.mp h₁ with rfl
  rcases Finset.mem_singleton.mp h₂ with rfl
  exact AreCompatible.refl _

lemma isPairwiseCompatible_insert [DecidableEq V] {S : Finset V} {N : Finset (Finset V)} :
    IsPairwiseCompatible (insert S N) ↔
      IsPairwiseCompatible N ∧ ∀ T ∈ N, AreCompatible S T := by
  rw [isPairwiseCompatible_iff, isPairwiseCompatible_iff]
  refine ⟨fun h ↦ ⟨fun _ _ h₁ h₂ ↦ h (Finset.mem_insert_of_mem h₁) (Finset.mem_insert_of_mem h₂),
    fun T hT ↦ h (Finset.mem_insert_self S N) (Finset.mem_insert_of_mem hT)⟩,
    fun ⟨hN, hS⟩ A C hA hC ↦ ?_⟩
  rcases Finset.mem_insert.mp hA with rfl | hAN <;> rcases Finset.mem_insert.mp hC with rfl | hCN
  · exact AreCompatible.refl _
  · exact hS C hCN
  · exact (hS A hAN).symm
  · exact hN hAN hCN

/-- `N` has no nontrivial pairwise-disjoint subcollection whose union belongs to `B`. -/
def HasNoDisjointUnionIn [DecidableEq V] (B N : Finset (Finset V)) : Prop :=
  ∀ ⦃A : Finset (Finset V)⦄, A ⊆ N → 2 ≤ A.card →
    (A : Set (Finset V)).PairwiseDisjoint id → A.biUnion id ∉ B

/-- Equivalence unfolding `HasNoDisjointUnionIn`. -/
@[grind =]
lemma hasNoDisjointUnionIn_iff [DecidableEq V] {B N : Finset (Finset V)} :
    HasNoDisjointUnionIn B N ↔ ∀ ⦃A : Finset (Finset V)⦄, A ⊆ N → 2 ≤ A.card →
      (A : Set (Finset V)).PairwiseDisjoint id → A.biUnion id ∉ B := Iff.rfl

instance instDecidablePredHasNoDisjointUnionIn [DecidableEq V] (B : Finset (Finset V)) :
    DecidablePred (HasNoDisjointUnionIn B) := fun N ↦
  decidable_of_iff
    (∀ A ∈ N.powerset, 2 ≤ A.card →
      (∀ S₁ ∈ A, ∀ S₂ ∈ A, S₁ ≠ S₂ → Disjoint S₁ S₂) → A.biUnion id ∉ B)
    (by
      rw [hasNoDisjointUnionIn_iff]
      refine ⟨fun h A hAN hcard hpd ↦
        h A (Finset.mem_powerset.mpr hAN) hcard fun S₁ h₁ S₂ h₂ hne ↦ hpd h₁ h₂ hne,
        fun h A hA hcard hpd ↦
          h (Finset.mem_powerset.mp hA) hcard fun S₁ h₁ S₂ h₂ hne ↦ hpd S₁ h₁ S₂ h₂ hne⟩)

lemma HasNoDisjointUnionIn.subset [DecidableEq V] {B N₁ N₂ : Finset (Finset V)}
    (hsub : N₁ ⊆ N₂) (h : HasNoDisjointUnionIn B N₂) : HasNoDisjointUnionIn B N₁ :=
  hasNoDisjointUnionIn_iff.mpr fun _ hAN₁ ↦ hasNoDisjointUnionIn_iff.mp h (hAN₁.trans hsub)

lemma hasNoDisjointUnionIn_empty [DecidableEq V] (B : Finset (Finset V)) :
    HasNoDisjointUnionIn B ∅ := by
  rw [hasNoDisjointUnionIn_iff]; intro A hA hcard
  rw [Finset.subset_empty.mp hA, Finset.card_empty] at hcard; omega

lemma hasNoDisjointUnionIn_singleton [DecidableEq V] (B : Finset (Finset V)) (S : Finset V) :
    HasNoDisjointUnionIn B {S} := by
  rw [hasNoDisjointUnionIn_iff]; intro A hA hcard
  have hle := Finset.card_le_card hA; rw [Finset.card_singleton] at hle; omega

/-- A subcollection `N` of `B \ maxSubsetsOf B Finset.univ` is nested in `B` if it is pairwise
compatible and contains no pairwise-disjoint `≥ 2`-subcollection whose union lies in `B`. -/
def IsNestedSet [Fintype V] [DecidableEq V] (B N : Finset (Finset V)) : Prop :=
  N ⊆ B \ maxSubsetsOf B Finset.univ ∧ IsPairwiseCompatible N ∧ HasNoDisjointUnionIn B N

/-- Equivalence unfolding `IsNestedSet`. -/
@[grind =]
lemma isNestedSet_iff [Fintype V] [DecidableEq V] {B N : Finset (Finset V)} :
    IsNestedSet B N ↔
      N ⊆ B \ maxSubsetsOf B Finset.univ ∧ IsPairwiseCompatible N ∧ HasNoDisjointUnionIn B N :=
  Iff.rfl

instance instDecidablePredIsNestedSet [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    DecidablePred (IsNestedSet B) := fun N ↦
  decidable_of_iff
    (N ⊆ B \ maxSubsetsOf B Finset.univ ∧ IsPairwiseCompatible N ∧ HasNoDisjointUnionIn B N)
    isNestedSet_iff.symm

namespace IsNestedSet

variable [Fintype V] [DecidableEq V] {B N N' : Finset (Finset V)}

lemma subset_sdiff (h : IsNestedSet B N) : N ⊆ B \ maxSubsetsOf B Finset.univ :=
  (isNestedSet_iff.mp h).1

lemma subset_buildingSet (h : IsNestedSet B N) : N ⊆ B :=
  h.subset_sdiff.trans Finset.sdiff_subset

lemma notMem_maxSubsetsOf_univ (h : IsNestedSet B N) {S : Finset V} (hS : S ∈ N) :
    S ∉ maxSubsetsOf B Finset.univ := (Finset.mem_sdiff.mp (h.subset_sdiff hS)).2

lemma pairwiseCompatible (h : IsNestedSet B N) : IsPairwiseCompatible N :=
  (isNestedSet_iff.mp h).2.1

lemma hasNoDisjointUnionIn (h : IsNestedSet B N) : HasNoDisjointUnionIn B N :=
  (isNestedSet_iff.mp h).2.2

lemma subset (hsub : N' ⊆ N) (h : IsNestedSet B N) : IsNestedSet B N' :=
  isNestedSet_iff.mpr
    ⟨hsub.trans h.subset_sdiff, h.pairwiseCompatible.subset hsub,
      h.hasNoDisjointUnionIn.subset hsub⟩

lemma nonempty_of_mem (hB : IsBuildingSet B) (h : IsNestedSet B N) {S : Finset V} (hS : S ∈ N) :
    S.Nonempty := hB.nonempty_of_mem (h.subset_buildingSet hS)

end IsNestedSet

lemma isNestedSet_empty [Fintype V] [DecidableEq V] (B : Finset (Finset V)) :
    IsNestedSet B ∅ :=
  isNestedSet_iff.mpr
    ⟨Finset.empty_subset _, isPairwiseCompatible_empty, hasNoDisjointUnionIn_empty B⟩

lemma isNestedSet_singleton_iff [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {S : Finset V} : IsNestedSet B {S} ↔ S ∈ B \ maxSubsetsOf B Finset.univ := by
  rw [isNestedSet_iff, Finset.singleton_subset_iff]
  exact ⟨fun h ↦ h.1, fun h ↦
    ⟨h, isPairwiseCompatible_singleton S, hasNoDisjointUnionIn_singleton B S⟩⟩

lemma isNestedSet_pair_iff [Fintype V] [DecidableEq V] {B : Finset (Finset V)}
    {S₁ S₂ : Finset V} (hne : S₁ ≠ S₂) :
    IsNestedSet B {S₁, S₂} ↔
      S₁ ∈ B \ maxSubsetsOf B Finset.univ ∧ S₂ ∈ B \ maxSubsetsOf B Finset.univ ∧
        AreCompatible S₁ S₂ ∧ (Disjoint S₁ S₂ → S₁ ∪ S₂ ∉ B) := by
  rw [isNestedSet_iff, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  refine ⟨fun ⟨⟨h₁, h₂⟩, hcomp, hno⟩ ↦ ⟨h₁, h₂, hcomp (Finset.mem_insert_self _ _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), fun hdisj ↦ ?_⟩, ?_⟩
  · have hpd : (({S₁, S₂} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
      simp [Set.pairwiseDisjoint_insert, hdisj]
    simpa using hno Finset.Subset.rfl (by simp [Finset.card_pair hne]) hpd
  · rintro ⟨h₁, h₂, hcomp, hdisj⟩
    refine ⟨⟨h₁, h₂⟩, ?_, ?_⟩
    · rw [isPairwiseCompatible_insert]
      exact ⟨isPairwiseCompatible_singleton S₂, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hcomp⟩
    · intro A hA hcard hpd hmem
      have hsub : {S₁, S₂} ⊆ A := by
        have := Finset.card_le_card hA; rw [Finset.card_pair hne] at this
        have heq : A = {S₁, S₂} := Finset.eq_of_subset_of_card_le hA
          (by rw [Finset.card_pair hne]; omega)
        exact heq ▸ Finset.Subset.rfl
      have hA_eq := Finset.Subset.antisymm hA hsub
      have hpd' : Disjoint S₁ S₂ := hpd (hA_eq ▸ Finset.mem_insert_self _ _)
        (hA_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hne
      apply hdisj hpd'
      simpa [hA_eq] using hmem

lemma IsConnectedBuildingSet.isNestedSet_iff_erase_univ [Fintype V] [DecidableEq V]
    {B : Finset (Finset V)} (hB : IsConnectedBuildingSet B) {N : Finset (Finset V)} :
    IsNestedSet B N ↔ N ⊆ B.erase Finset.univ ∧ IsPairwiseCompatible N ∧
      HasNoDisjointUnionIn B N := by
  rw [isNestedSet_iff, sdiff_maxSubsetsOf_univ_of_isConnected hB]

end FacetsAndNested

/-! ### 2. Nested-set simplicial complex and flag building sets -/

section NestedComplexAndFlag

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The simplicial precomplex on `BuildingFacet B` whose faces are nonempty nested sets. -/
def nestedSetComplex (B : Finset (Finset V)) :
    PreAbstractSimplicialComplex (BuildingFacet B) where
  faces := {σ : Finset (BuildingFacet B) |
    σ.Nonempty ∧ IsNestedSet B (σ.map (Function.Embedding.subtype _))}
  isRelLowerSet_faces := by
    intro σ ⟨_, hnest⟩
    refine ⟨by assumption, fun τ hτ hτne ↦ ⟨hτne, hnest.subset (Finset.map_subset_map.mpr hτ)⟩⟩

lemma nestedSetComplex_def (B : Finset (Finset V)) :
    (nestedSetComplex B).faces = {σ : Finset (BuildingFacet B) |
      σ.Nonempty ∧ IsNestedSet B (σ.map (Function.Embedding.subtype _))} := by rfl

@[simp, grind =]
lemma mem_nestedSetComplex_iff {B : Finset (Finset V)} {σ : Finset (BuildingFacet B)} :
    σ ∈ nestedSetComplex B ↔
      σ.Nonempty ∧ IsNestedSet B (σ.map (Function.Embedding.subtype _)) := Iff.rfl

lemma singleton_mem_nestedSetComplex (B : Finset (Finset V)) (S : BuildingFacet B) :
    {S} ∈ nestedSetComplex B := by
  rw [mem_nestedSetComplex_iff, Finset.map_singleton, Function.Embedding.coe_subtype,
    isNestedSet_singleton_iff]
  exact ⟨Finset.singleton_nonempty S, S.2⟩

/-- A building set `B` is flag if its nested-set complex `(nestedSetComplex B)` is a flag
simplicial complex. -/
def IsFlagBuildingSet (B : Finset (Finset V)) : Prop :=
  (nestedSetComplex B).IsFlag

lemma isFlagBuildingSet_def (B : Finset (Finset V)) :
    IsFlagBuildingSet B = (nestedSetComplex B).IsFlag := by rfl

/-- Combinatorial characterization of flag building sets: `B` is flag iff every subcollection `N`
of `B \ maxSubsetsOf B Finset.univ` whose pairs are compatible and have no disjoint union in `B`
satisfies `HasNoDisjointUnionIn B N`. -/
theorem isFlagBuildingSet_iff {B : Finset (Finset V)} :
    IsFlagBuildingSet B ↔
      ∀ ⦃N : Finset (Finset V)⦄, N ⊆ B \ maxSubsetsOf B Finset.univ →
        IsPairwiseCompatible N →
        (∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ N → S₂ ∈ N → S₁ ≠ S₂ → Disjoint S₁ S₂ → S₁ ∪ S₂ ∉ B) →
        HasNoDisjointUnionIn B N := by
  rw [isFlagBuildingSet_def, PreAbstractSimplicialComplex.isFlag_iff]
  refine ⟨fun hflag N hN hcomp hpair A hAN hcard hpd hU ↦ ?_, fun h σ hσ hsub ↦ ?_⟩
  · let σ : Finset (BuildingFacet B) := A.subtype (· ∈ B \ maxSubsetsOf B Finset.univ)
    have hmap : σ.map (Function.Embedding.subtype _) = A := by
      ext S
      simp only [Finset.mem_map, Function.Embedding.coe_subtype, σ, Finset.mem_subtype,
        Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hN (hAN h), h⟩⟩
    have hσne : σ.Nonempty := by
      rw [← Finset.map_nonempty (f := Function.Embedding.subtype _), hmap]
      exact Finset.card_pos.mp (by omega)
    have hσmem : σ ∈ nestedSetComplex B := by
      refine hflag hσne fun τ hτne hτ hτcard ↦ ?_
      rw [mem_nestedSetComplex_iff]
      refine ⟨hτne, (Finset.map_subset_map.mpr hτ).trans
        (by rw [hmap]; exact hAN.trans hN), ?_, ?_⟩
      · exact hcomp.subset ((Finset.map_subset_map.mpr hτ).trans (by rw [hmap]; exact hAN))
      · intro C hC hCcard hCpd hCU
        have hC2 : C.card = 2 := by
          have hle : C.card ≤ (τ.map (Function.Embedding.subtype _)).card := Finset.card_le_card hC
          rw [Finset.card_map] at hle; omega
        obtain ⟨S₁, S₂, h₁, h₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < C.card)
        have hCsub : C ⊆ A := hC.trans ((Finset.map_subset_map.mpr hτ).trans (by rw [hmap]))
        have heq2 : C = {S₁, S₂} :=
          (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
            ⟨h₁, Finset.singleton_subset_iff.mpr h₂⟩)
            (by rw [Finset.card_pair hne, hC2])).symm
        apply hpair (hAN (hCsub h₁)) (hAN (hCsub h₂)) hne (hCpd h₁ h₂ hne)
        simpa [heq2] using hCU
    have hnest := (mem_nestedSetComplex_iff.mp hσmem).2
    rw [hmap] at hnest
    exact hnest.hasNoDisjointUnionIn Finset.Subset.rfl hcard hpd hU
  · rw [mem_nestedSetComplex_iff]
    have hsub_facets : σ.map (Function.Embedding.subtype _) ⊆ B \ maxSubsetsOf B Finset.univ :=
      fun S hS ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hS; exact x.2
    have hpair_compat : IsPairwiseCompatible (σ.map (Function.Embedding.subtype _)) := by
      intro S₁ S₂ h₁ h₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h₁
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp h₂
      have hτmem : ({x₁, x₂} : Finset (BuildingFacet B)) ∈ nestedSetComplex B :=
        hsub (Finset.insert_nonempty _ _)
          (Finset.insert_subset_iff.mpr ⟨hx₁, Finset.singleton_subset_iff.mpr hx₂⟩)
          Finset.card_le_two
      exact (mem_nestedSetComplex_iff.mp hτmem).2.pairwiseCompatible
        (Finset.mem_map.mpr ⟨x₁, Finset.mem_insert_self _ _, rfl⟩)
        (Finset.mem_map.mpr ⟨x₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩)
    refine ⟨hσ, hsub_facets, hpair_compat, h hsub_facets hpair_compat
      fun S₁ S₂ h₁ h₂ hne hdisj ↦ ?_⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_map.mp h₂
    have hτmem : ({x₁, x₂} : Finset (BuildingFacet B)) ∈ nestedSetComplex B :=
      hsub (Finset.insert_nonempty _ _)
        (Finset.insert_subset_iff.mpr ⟨hx₁, Finset.singleton_subset_iff.mpr hx₂⟩)
        Finset.card_le_two
    have hτnest := (mem_nestedSetComplex_iff.mp hτmem).2
    have hτpair := (isNestedSet_pair_iff hne).mp (by simpa [Finset.map_insert] using hτnest)
    exact hτpair.2.2.2 hdisj

/-- Equivalent flag criterion: every pairwise-disjoint `A ⊆ B \ maxSubsetsOf B Finset.univ` of
size `≥ 2` with union in `B` contains two distinct elements whose union already lies in `B`. -/
theorem isFlagBuildingSet_iff_exists_union_mem {B : Finset (Finset V)} :
    IsFlagBuildingSet B ↔
      ∀ ⦃A : Finset (Finset V)⦄, A ⊆ B \ maxSubsetsOf B Finset.univ →
        2 ≤ A.card → (A : Set (Finset V)).PairwiseDisjoint id → A.biUnion id ∈ B →
        ∃ S₁ ∈ A, ∃ S₂ ∈ A, S₁ ≠ S₂ ∧ S₁ ∪ S₂ ∈ B := by
  rw [isFlagBuildingSet_iff]
  refine ⟨fun hflag A hA hcard hpd hU ↦ ?_, fun hex N hN _ hpair A hAN hcard hpd hU ↦ ?_⟩
  · by_contra hno; push Not at hno
    exact hflag hA (isPairwiseCompatible_iff.mpr fun S₁ S₂ h₁ h₂ ↦ by
      by_cases heq : S₁ = S₂
      · exact heq ▸ AreCompatible.refl S₁
      · exact areCompatible_iff.mpr (Or.inr (Or.inr (hpd h₁ h₂ heq))))
      (fun S₁ S₂ h₁ h₂ hne _ ↦ hno S₁ h₁ S₂ h₂ hne) Finset.Subset.rfl hcard hpd hU
  · obtain ⟨S₁, h₁, S₂, h₂, hne, hmem⟩ := hex (hAN.trans hN) hcard hpd hU
    exact hpair (hAN h₁) (hAN h₂) hne (hpd h₁ h₂ hne) hmem

/-- For any subcollection `N ⊆ graphicalBuildingSet G`, `HasNoDisjointUnionIn` reduces to
pairs: `N` has no pairwise-disjoint `≥ 2`-subcollection merging in `B(G)` iff no disjoint pair in
`N` merges in `B(G)`. -/
theorem hasNoDisjointUnionIn_graphicalBuildingSet_iff {G : SimpleGraph V}
    {N : Finset (Finset V)} (hNG : N ⊆ graphicalBuildingSet G) :
    HasNoDisjointUnionIn (graphicalBuildingSet G) N ↔
      ∀ ⦃S₁ S₂ : Finset V⦄, S₁ ∈ N → S₂ ∈ N → S₁ ≠ S₂ → Disjoint S₁ S₂ →
        S₁ ∪ S₂ ∉ graphicalBuildingSet G := by
  refine ⟨fun h S₁ S₂ h₁ h₂ hne hdisj ↦ ?_, fun h A hAN hcard hpd hU ↦ ?_⟩
  · have hpd : (({S₁, S₂} : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
      simp [Set.pairwiseDisjoint_insert, hdisj]
    simpa using h (Finset.insert_subset_iff.mpr ⟨h₁, Finset.singleton_subset_iff.mpr h₂⟩)
      (by simp [Finset.card_pair hne]) hpd
  · obtain ⟨S₁, S₂', h₁, h₂', hne⟩ := Finset.one_lt_card_iff.mp hcard
    have hS₁conn : (G.induce (S₁ : Set V)).Connected :=
      mem_graphicalBuildingSet_iff.mp (hNG (hAN h₁))
    have hS₂'conn : (G.induce (S₂' : Set V)).Connected :=
      mem_graphicalBuildingSet_iff.mp (hNG (hAN h₂'))
    have hUconn : (G.induce ((A.biUnion id : Finset V) : Set V)).Connected :=
      mem_graphicalBuildingSet_iff.mp hU
    obtain ⟨⟨u, hu⟩⟩ := hS₁conn.nonempty
    obtain ⟨⟨v, hv⟩⟩ := hS₂'conn.nonempty
    have huU : u ∈ ((A.biUnion id : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S₁, h₁, hu⟩)
    have hvU : v ∈ ((A.biUnion id : Finset V) : Set V) :=
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨S₂', h₂', hv⟩)
    obtain ⟨w⟩ := hUconn.preconnected ⟨u, huU⟩ ⟨v, hvU⟩
    let L : Set ((A.biUnion id : Finset V) : Set V) := {x | x.1 ∈ S₁}
    have huL : (⟨u, huU⟩ : ((A.biUnion id : Finset V) : Set V)) ∈ L := hu
    have hvL : (⟨v, hvU⟩ : ((A.biUnion id : Finset V) : Set V)) ∉ L :=
      Finset.disjoint_left.mp (hpd h₂' h₁ hne.symm) hv
    obtain ⟨d, -, ha, hb⟩ := w.exists_boundary_dart L huL hvL
    have hb_mem : d.snd.1 ∈ A.biUnion id := d.snd.2
    obtain ⟨S₂, h₂, hbd⟩ := Finset.mem_biUnion.mp hb_mem
    have hne₁₂ : S₁ ≠ S₂ := fun heq ↦ hb (show d.snd.1 ∈ S₁ from heq ▸ hbd)
    have hS₂conn : (G.induce (S₂ : Set V)).Connected :=
      mem_graphicalBuildingSet_iff.mp (hNG (hAN h₂))
    apply h (hAN h₁) (hAN h₂) hne₁₂ (hpd h₁ h₂ hne₁₂)
    rw [mem_graphicalBuildingSet_iff, Finset.coe_union]
    exact SimpleGraph.connected_induce_union hS₁conn.preconnected hS₂conn.preconnected
      ha hbd d.adj

/-- Every graphical building set `graphicalBuildingSet G` is flag. -/
theorem isFlagBuildingSet_graphicalBuildingSet (G : SimpleGraph V) :
    IsFlagBuildingSet (graphicalBuildingSet G) :=
  isFlagBuildingSet_iff.mpr fun _ hN _ hpair ↦
    (hasNoDisjointUnionIn_graphicalBuildingSet_iff
      (hN.trans Finset.sdiff_subset)).mpr hpair

/-- For any finite type `V` with `3 ≤ Fintype.card V`, the simplex building set
`simplexBuildingSet V` is not flag. -/
theorem not_isFlagBuildingSet_simplexBuildingSet (hcard : 3 ≤ Fintype.card V) :
    ¬ IsFlagBuildingSet (simplexBuildingSet V) := by
  rw [isFlagBuildingSet_iff_exists_union_mem]
  intro hex
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let A : Finset (Finset V) := singletonsBuildingSet V
  have hsub : A ⊆ simplexBuildingSet V \ maxSubsetsOf (simplexBuildingSet V) Finset.univ := by
    rw [sdiff_maxSubsetsOf_univ_of_isConnected (isConnectedBuildingSet_simplexBuildingSet V)]
    intro S hS
    obtain ⟨v, rfl⟩ := mem_singletonsBuildingSet_iff.mp hS
    refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, mem_simplexBuildingSet_iff.mpr (Or.inr ⟨v, rfl⟩)⟩
    have hc := congrArg Finset.card heq
    rw [Finset.card_singleton, Finset.card_univ] at hc
    omega
  have hAcard : 2 ≤ A.card := by
    dsimp only [A]
    rw [singletonsBuildingSet_def, Finset.card_image_of_injective _ Finset.singleton_injective,
      Finset.card_univ]
    omega
  have hApd : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro X hX Y hY hne
    obtain ⟨x, rfl⟩ := mem_singletonsBuildingSet_iff.mp hX
    obtain ⟨y, rfl⟩ := mem_singletonsBuildingSet_iff.mp hY
    exact Finset.disjoint_singleton.mpr fun hxy ↦ hne (congrArg _ hxy)
  have hbiU : A.biUnion id ∈ simplexBuildingSet V := by
    have heq : A.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨{v}, mem_singletonsBuildingSet_iff.mpr ⟨v, rfl⟩, Finset.mem_singleton_self v⟩
    rw [heq, mem_simplexBuildingSet_iff]
    exact Or.inl rfl
  obtain ⟨S₁, h₁, S₂, h₂, hne, hmem⟩ := hex hsub hAcard hApd hbiU
  obtain ⟨v₁, rfl⟩ := mem_singletonsBuildingSet_iff.mp h₁
  obtain ⟨v₂, rfl⟩ := mem_singletonsBuildingSet_iff.mp h₂
  rw [mem_simplexBuildingSet_iff] at hmem
  rcases hmem with huniv | ⟨v, hv⟩
  · have hc := congrArg Finset.card huniv
    rw [Finset.card_univ] at hc
    have hle : ({v₁} ∪ {v₂} : Finset V).card ≤ 2 :=
      (Finset.card_union_le {v₁} {v₂}).trans (by simp)
    omega
  · have hv₁ : v₁ ∈ ({v} : Finset V) :=
      hv ▸ Finset.mem_union_left _ (Finset.mem_singleton_self v₁)
    have hv₂ : v₂ ∈ ({v} : Finset V) :=
      hv ▸ Finset.mem_union_right _ (Finset.mem_singleton_self v₂)
    rw [Finset.mem_singleton] at hv₁ hv₂
    exact hne (by rw [hv₁, hv₂])

end NestedComplexAndFlag

/-! ### 3. Overlap witnesses, residual partitions, and maximal nested sets -/

section WitnessesAndResiduals

variable {V : Type*} [DecidableEq V]

/-- Elements of `N` overlapping `T` that do not contain `T`. -/
def nonContainingOverlaps (N : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  N.filter fun S ↦ ¬ Disjoint S T ∧ ¬ T ⊆ S

lemma nonContainingOverlaps_def (N : Finset (Finset V)) (T : Finset V) :
    nonContainingOverlaps N T = N.filter fun S ↦ ¬ Disjoint S T ∧ ¬ T ⊆ S := by rfl

@[grind =]
lemma mem_nonContainingOverlaps_iff {N : Finset (Finset V)} {T S : Finset V} :
    S ∈ nonContainingOverlaps N T ↔ S ∈ N ∧ ¬ Disjoint S T ∧ ¬ T ⊆ S := by
  rw [nonContainingOverlaps_def, Finset.mem_filter]

/-- Inclusion-maximal elements of `nonContainingOverlaps N T`. -/
def maxNonContainingOverlaps (N : Finset (Finset V)) (T : Finset V) : Finset (Finset V) :=
  (nonContainingOverlaps N T).filter fun S ↦ ∀ S' ∈ nonContainingOverlaps N T, S ⊆ S' → S = S'

lemma maxNonContainingOverlaps_def (N : Finset (Finset V)) (T : Finset V) :
    maxNonContainingOverlaps N T =
      (nonContainingOverlaps N T).filter fun S ↦
        ∀ S' ∈ nonContainingOverlaps N T, S ⊆ S' → S = S' := by rfl

@[grind =]
lemma mem_maxNonContainingOverlaps_iff {N : Finset (Finset V)} {T S : Finset V} :
    S ∈ maxNonContainingOverlaps N T ↔
      S ∈ nonContainingOverlaps N T ∧ ∀ S' ∈ nonContainingOverlaps N T, S ⊆ S' → S = S' := by
  rw [maxNonContainingOverlaps_def, Finset.mem_filter]

private lemma nonContainingOverlaps_subset (N : Finset (Finset V)) (T : Finset V) :
    nonContainingOverlaps N T ⊆ N := Finset.filter_subset _ _

private lemma maxNonContainingOverlaps_subset (N : Finset (Finset V)) (T : Finset V) :
    maxNonContainingOverlaps N T ⊆ nonContainingOverlaps N T := Finset.filter_subset _ _

private lemma exists_superset_filter_max {P : Finset V → Prop} [DecidablePred P]
    {N : Finset (Finset V)} {S : Finset V} (hS : S ∈ N.filter P) :
    ∃ M ∈ (N.filter P).filter (fun X ↦ ∀ Y ∈ N.filter P, X ⊆ Y → X = Y), S ⊆ M := by
  let C := (N.filter P).filter (S ⊆ ·)
  obtain ⟨M, hMC, hmax⟩ :=
    Finset.exists_max_image C Finset.card ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩⟩
  rcases Finset.mem_filter.mp hMC with ⟨hM, hSM⟩
  refine ⟨M, Finset.mem_filter.mpr ⟨hM, fun Y hY hMY ↦ ?_⟩, hSM⟩
  exact Finset.eq_of_subset_of_card_le hMY
    (hmax Y (Finset.mem_filter.mpr ⟨hY, hSM.trans hMY⟩))

private lemma biUnion_maxNonContainingOverlaps (N : Finset (Finset V)) (T : Finset V) :
    (maxNonContainingOverlaps N T).biUnion id = (nonContainingOverlaps N T).biUnion id := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset_biUnion_of_subset_left id
    (maxNonContainingOverlaps_subset N T)) ?_
  rw [Finset.biUnion_subset]
  intro S hS
  obtain ⟨M, hM, hSM⟩ := exists_superset_filter_max
    (show S ∈ N.filter (fun X ↦ ¬ Disjoint X T ∧ ¬ T ⊆ X) from hS)
  exact hSM.trans (Finset.subset_biUnion_of_mem id hM)

/-- Overlap-witness nonemptiness: for any building set `B`, nested set `N`, and `T ∈ B`, the set
`T \ ⋃ nonContainingOverlaps N T` is nonempty. -/
theorem sdiff_biUnion_nonContainingOverlaps_nonempty [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) {T : Finset V} (hT : T ∈ B) :
    (T \ (nonContainingOverlaps N T).biUnion id).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset,
    ← biUnion_maxNonContainingOverlaps] at hemp
  let A := maxNonContainingOverlaps N T
  change T ⊆ A.biUnion id at hemp
  have hAN : A ⊆ N := (maxNonContainingOverlaps_subset N T).trans (nonContainingOverlaps_subset N T)
  have hApd : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro S₁ h₁ S₂ h₂ hne
    rcases (mem_maxNonContainingOverlaps_iff.mp h₁) with ⟨h₁O, h₁max⟩
    rcases (mem_maxNonContainingOverlaps_iff.mp h₂) with ⟨h₂O, h₂max⟩
    rcases hN.pairwiseCompatible (hAN h₁) (hAN h₂) with hsub | hsub | hdisj
    · exact (hne (h₁max S₂ h₂O hsub)).elim
    · exact (hne (h₂max S₁ h₁O hsub).symm).elim
    · exact hdisj
  have hAcard : 2 ≤ A.card := by
    by_contra! hlt
    have hpos : A.Nonempty := by
      by_contra hAemp
      rw [Finset.not_nonempty_iff_eq_empty] at hAemp
      rw [hAemp, Finset.biUnion_empty] at hemp
      obtain ⟨x, hx⟩ := hB.nonempty_of_mem hT
      exact Finset.notMem_empty x (hemp hx)
    have hA1 : A.card = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) (Finset.card_pos.mpr hpos)
    obtain ⟨S, hS⟩ := Finset.card_eq_one.mp hA1
    have hSM : S ∈ maxNonContainingOverlaps N T := show S ∈ A from hS ▸ Finset.mem_singleton_self S
    have hTS : T ⊆ S := by simpa [A, hS] using hemp
    exact (mem_nonContainingOverlaps_iff.mp (mem_maxNonContainingOverlaps_iff.mp hSM).1).2.2 hTS
  have hU : A.biUnion id ∈ B := by
    have hunion : T ∪ A.biUnion id = A.biUnion id := Finset.union_eq_right.mpr hemp
    rw [← hunion]
    exact hB.union_biUnion_mem hT (hAN.trans hN.subset_buildingSet)
      fun M hM ↦ (mem_nonContainingOverlaps_iff.mp (mem_maxNonContainingOverlaps_iff.mp hM).1).2.1
  exact hN.hasNoDisjointUnionIn hAN hAcard hApd hU

/-- Constructive hyperplane witness: for `T ∈ B` and nested `N`, there exists `x ∈ T` belonging
to `S ∈ N` iff `T ⊆ S`. -/
theorem exists_mem_forall_mem_iff_subset [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) {T : Finset V} (hT : T ∈ B) :
    ∃ x ∈ T, ∀ S ∈ N, x ∈ S ↔ T ⊆ S := by
  obtain ⟨x, hx⟩ := sdiff_biUnion_nonContainingOverlaps_nonempty hB hN hT
  rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxnot⟩
  refine ⟨x, hxT, fun S hS ↦ ⟨fun hxS ↦ ?_, fun hTS ↦ hTS hxT⟩⟩
  by_contra hnot
  apply hxnot
  exact Finset.mem_biUnion.mpr ⟨S, mem_nonContainingOverlaps_iff.mpr
    ⟨hS, Finset.not_disjoint_iff.mpr ⟨x, hxS, hxT⟩, hnot⟩, hxS⟩

/-- Inclusion-maximal elements of `N` strictly contained in `S`. -/
def maxProperSubsetsIn (N : Finset (Finset V)) (S : Finset V) : Finset (Finset V) :=
  (N.filter (· ⊂ S)).filter fun T ↦ ∀ T' ∈ N.filter (· ⊂ S), T ⊆ T' → T = T'

lemma maxProperSubsetsIn_def (N : Finset (Finset V)) (S : Finset V) :
    maxProperSubsetsIn N S =
      (N.filter (· ⊂ S)).filter fun T ↦ ∀ T' ∈ N.filter (· ⊂ S), T ⊆ T' → T = T' := by rfl

@[grind =]
lemma mem_maxProperSubsetsIn_iff {N : Finset (Finset V)} {S T : Finset V} :
    T ∈ maxProperSubsetsIn N S ↔ T ∈ N ∧ T ⊂ S ∧ ∀ T' ∈ N, T' ⊂ S → T ⊆ T' → T = T' := by
  simp only [maxProperSubsetsIn_def, Finset.mem_filter, and_imp]; tauto

lemma IsPairwiseCompatible.pairwiseDisjoint_maxProperSubsetsIn {N : Finset (Finset V)}
    (hN : IsPairwiseCompatible N) (S : Finset V) :
    (maxProperSubsetsIn N S : Set (Finset V)).PairwiseDisjoint id := by
  intro T₁ h₁ T₂ h₂ hne
  rcases mem_maxProperSubsetsIn_iff.mp h₁ with ⟨h₁N, _, h₁max⟩
  rcases mem_maxProperSubsetsIn_iff.mp h₂ with ⟨h₂N, _, h₂max⟩
  rcases hN h₁N h₂N with hsub | hsub | hdisj
  · exact (hne (h₁max T₂ h₂N (mem_maxProperSubsetsIn_iff.mp h₂).2.1 hsub)).elim
  · exact (hne (h₂max T₁ h₁N (mem_maxProperSubsetsIn_iff.mp h₁).2.1 hsub).symm).elim
  · exact hdisj

lemma biUnion_maxProperSubsetsIn (N : Finset (Finset V)) (S : Finset V) :
    (maxProperSubsetsIn N S).biUnion id = (N.filter (· ⊂ S)).biUnion id := by
  refine Finset.Subset.antisymm (Finset.biUnion_subset_biUnion_of_subset_left id
    (Finset.filter_subset _ _)) ?_
  rw [Finset.biUnion_subset]
  intro T hT
  obtain ⟨M, hM, hTM⟩ := exists_superset_filter_max (show T ∈ N.filter (· ⊂ S) from hT)
  exact hTM.trans (Finset.subset_biUnion_of_mem id hM)

/-- Residual set `nestedResidual N S = S \ ⋃ {T ∈ N | T ⊂ S}`. -/
def nestedResidual (N : Finset (Finset V)) (S : Finset V) : Finset V :=
  S \ (N.filter (· ⊂ S)).biUnion id

lemma nestedResidual_def (N : Finset (Finset V)) (S : Finset V) :
    nestedResidual N S = S \ (N.filter (· ⊂ S)).biUnion id := by rfl

@[grind =]
lemma mem_nestedResidual_iff {N : Finset (Finset V)} {S : Finset V} {x : V} :
    x ∈ nestedResidual N S ↔ x ∈ S ∧ ∀ T ∈ N, T ⊂ S → x ∉ T := by
  simp [nestedResidual_def, Finset.mem_sdiff, Finset.mem_biUnion]

lemma nestedResidual_subset (N : Finset (Finset V)) (S : Finset V) :
    nestedResidual N S ⊆ S := Finset.sdiff_subset

/-- Residuals of any `S ∈ B` relative to a nested set `N` in `B` are nonempty. -/
theorem IsNestedSet.nonempty_nestedResidual [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) {S : Finset V} (hS : S ∈ B) :
    (nestedResidual N S).Nonempty := by
  obtain ⟨x, hx⟩ := sdiff_biUnion_nonContainingOverlaps_nonempty hB hN hS
  rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxnot⟩
  refine ⟨x, mem_nestedResidual_iff.mpr ⟨hxS, fun T hTN hTS hxT ↦ hxnot ?_⟩⟩
  refine Finset.mem_biUnion.mpr ⟨T, mem_nonContainingOverlaps_iff.mpr
    ⟨hTN, Finset.not_disjoint_iff.mpr ⟨x, hxT, hxS⟩, not_le_of_gt hTS⟩, hxT⟩

/-- Residuals over `N ∪ maxSubsetsOf B Finset.univ` are pairwise disjoint. -/
theorem IsNestedSet.pairwiseDisjoint_nestedResidual [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) :
    ((N ∪ maxSubsetsOf B Finset.univ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint
      (nestedResidual N) := by
  intro S₁ h₁ S₂ h₂ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  have hx₁S : x ∈ S₁ := nestedResidual_subset N S₁ hx₁
  have hx₂S : x ∈ S₂ := nestedResidual_subset N S₂ hx₂
  rcases Finset.mem_union.mp h₁ with h₁N | h₁M <;> rcases Finset.mem_union.mp h₂ with h₂N | h₂M
  · rcases hN.pairwiseCompatible h₁N h₂N with hsub | hsub | hdisj
    · exact (mem_nestedResidual_iff.mp hx₂).2 S₁ h₁N (lt_of_le_of_ne hsub hne) hx₁S
    · exact (mem_nestedResidual_iff.mp hx₁).2 S₂ h₂N (lt_of_le_of_ne hsub hne.symm) hx₂S
    · exact Finset.disjoint_left.mp hdisj hx₁S hx₂S
  · obtain ⟨M, hM, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
      (hN.subset_buildingSet h₁N) (Finset.subset_univ S₁)
    by_cases heq : M = S₂
    · exact (mem_nestedResidual_iff.mp hx₂).2 S₁ h₁N
        (lt_of_le_of_ne (heq ▸ hM.2) hne) hx₁S
    · exact Finset.disjoint_left.mp (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hM.1 h₂M heq)
        (hM.2 hx₁S) hx₂S
  · obtain ⟨M, hM, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
      (hN.subset_buildingSet h₂N) (Finset.subset_univ S₂)
    by_cases heq : M = S₁
    · exact (mem_nestedResidual_iff.mp hx₁).2 S₂ h₂N
        (lt_of_le_of_ne (heq ▸ hM.2) hne.symm) hx₂S
    · exact Finset.disjoint_left.mp
        (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ h₁M hM.1 (Ne.symm heq))
        hx₁S (hM.2 hx₂S)
  · exact Finset.disjoint_left.mp (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ h₁M h₂M hne)
      hx₁S hx₂S

/-- Residuals over `N ∪ maxSubsetsOf B Finset.univ` cover `Finset.univ`. -/
theorem biUnion_nestedResidual_eq_univ [Fintype V] {B : Finset (Finset V)}
    (hB : IsBuildingSet B) (N : Finset (Finset V)) :
    (N ∪ maxSubsetsOf B Finset.univ).biUnion (nestedResidual N) = Finset.univ := by
  refine Finset.Subset.antisymm (Finset.subset_univ _) fun x _ ↦ ?_
  let C := (N ∪ maxSubsetsOf B Finset.univ).filter (x ∈ ·)
  have hC : C.Nonempty := by
    have hmem : x ∈ (maxSubsetsOf B Finset.univ).biUnion id := by
      rw [hB.biUnion_maxSubsetsOf Finset.univ]; exact Finset.mem_univ x
    obtain ⟨M, hM, hxM⟩ := Finset.mem_biUnion.mp hmem
    exact ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hM, hxM⟩⟩
  obtain ⟨S, hSC, hmin⟩ := Finset.exists_min_image C Finset.card hC
  rcases Finset.mem_filter.mp hSC with ⟨hSU, hxS⟩
  refine Finset.mem_biUnion.mpr ⟨S, hSU, mem_nestedResidual_iff.mpr ⟨hxS, fun T hTN hTS hxT ↦ ?_⟩⟩
  have hlt := Finset.card_lt_card hTS
  have := hmin T (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hTN, hxT⟩)
  omega

/-- Partition identity: `∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, (nestedResidual N S).card = |V|`. -/
theorem IsNestedSet.sum_card_nestedResidual_eq_card_univ [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) :
    ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, (nestedResidual N S).card = Fintype.card V := by
  rw [← Finset.card_biUnion (hN.pairwiseDisjoint_nestedResidual hB),
    biUnion_nestedResidual_eq_univ hB N, Finset.card_univ]

lemma IsNestedSet.disjoint_maxSubsetsOf_univ [Fintype V] {B N : Finset (Finset V)}
    (hN : IsNestedSet B N) : Disjoint N (maxSubsetsOf B Finset.univ) :=
  Finset.disjoint_left.mpr fun _ hS hM ↦ hN.notMem_maxSubsetsOf_univ hS hM

/-- Upper bound `N.card ≤ |V| - (maxSubsetsOf B Finset.univ).card`. -/
theorem IsNestedSet.card_le [Fintype V] {B N : Finset (Finset V)} (hB : IsBuildingSet B)
    (hN : IsNestedSet B N) :
    N.card ≤ Fintype.card V - (maxSubsetsOf B Finset.univ).card := by
  have hle := Finset.card_le_card_biUnion (hN.pairwiseDisjoint_nestedResidual hB) fun S hS ↦ by
    have hSB : S ∈ B := by
      rcases Finset.mem_union.mp hS with hSN | hSM
      · exact hN.subset_buildingSet hSN
      · exact maxSubsetsOf_subset B Finset.univ hSM
    exact hN.nonempty_nestedResidual hB hSB
  rw [biUnion_nestedResidual_eq_univ hB N, Finset.card_univ,
    Finset.card_union_of_disjoint hN.disjoint_maxSubsetsOf_univ] at hle
  omega

/-- Connected upper bound `N.card ≤ Fintype.card V - 1`. -/
theorem IsNestedSet.card_le_card_univ_sub_one [Fintype V] {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hN : IsNestedSet B N) :
    N.card ≤ Fintype.card V - 1 := by
  have := hN.card_le hB.isBuildingSet
  rwa [maxSubsetsOf_univ_of_isConnected hB, Finset.card_singleton] at this

lemma IsNestedSet.sum_nestedResidual_card_sub_one [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) :
    ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, ((nestedResidual N S).card - 1) =
      Fintype.card V - (maxSubsetsOf B Finset.univ).card - N.card := by
  have h1 : ∀ S ∈ N ∪ maxSubsetsOf B Finset.univ, 1 ≤ (nestedResidual N S).card := fun S hS ↦ by
    have hSB : S ∈ B := by
      rcases Finset.mem_union.mp hS with hSN | hSM
      · exact hN.subset_buildingSet hSN
      · exact maxSubsetsOf_subset B Finset.univ hSM
    exact Finset.card_pos.mpr (hN.nonempty_nestedResidual hB hSB)
  have hsum : ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, ((nestedResidual N S).card - 1) +
      (N ∪ maxSubsetsOf B Finset.univ).card = Fintype.card V := by
    calc
      ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, ((nestedResidual N S).card - 1) +
          (N ∪ maxSubsetsOf B Finset.univ).card
        = ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, ((nestedResidual N S).card - 1 + 1) := by
            rw [Finset.sum_add_distrib, Finset.card_eq_sum_ones, Finset.sum_const, smul_eq_mul,
              mul_one]
      _ = ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, (nestedResidual N S).card :=
            Finset.sum_congr rfl fun S hS ↦ Nat.sub_add_cancel (h1 S hS)
      _ = Fintype.card V := hN.sum_card_nestedResidual_eq_card_univ hB
  rw [Finset.card_union_of_disjoint hN.disjoint_maxSubsetsOf_univ] at hsum
  omega

/-- A nested set `N` in `B` is maximal if no proper superset of `N` is nested in `B`. -/
def IsMaximalNestedSet [Fintype V] (B N : Finset (Finset V)) : Prop :=
  IsNestedSet B N ∧ ∀ ⦃N' : Finset (Finset V)⦄, IsNestedSet B N' → N ⊆ N' → N = N'

@[grind =]
lemma isMaximalNestedSet_iff [Fintype V] {B N : Finset (Finset V)} :
    IsMaximalNestedSet B N ↔
      IsNestedSet B N ∧ ∀ ⦃N' : Finset (Finset V)⦄, IsNestedSet B N' → N ⊆ N' → N = N' :=
  Iff.rfl

instance instDecidablePredIsMaximalNestedSet [Fintype V] (B : Finset (Finset V)) :
    DecidablePred (IsMaximalNestedSet B) := fun N ↦
  decidable_of_iff
    (IsNestedSet B N ∧ ∀ N' ∈ B.powerset, IsNestedSet B N' → N ⊆ N' → N = N')
    ⟨fun ⟨hN, hmax⟩ ↦ isMaximalNestedSet_iff.mpr ⟨hN, fun N' hN' hsub ↦
        hmax N' (Finset.mem_powerset.mpr hN'.subset_buildingSet) hN' hsub⟩,
      fun h ↦ ⟨(isMaximalNestedSet_iff.mp h).1, fun _ _ hN' hsub ↦
        (isMaximalNestedSet_iff.mp h).2 hN' hsub⟩⟩

lemma IsMaximalNestedSet.isNestedSet [Fintype V] {B N : Finset (Finset V)}
    (h : IsMaximalNestedSet B N) : IsNestedSet B N := (isMaximalNestedSet_iff.mp h).1

lemma IsMaximalNestedSet.eq_of_subset [Fintype V] {B N N' : Finset (Finset V)}
    (h : IsMaximalNestedSet B N) (hN' : IsNestedSet B N') (hsub : N ⊆ N') : N = N' :=
  (isMaximalNestedSet_iff.mp h).2 hN' hsub

/-- Every nested set extends to a maximal nested set. -/
theorem exists_isMaximalNestedSet_superset [Fintype V] {B N : Finset (Finset V)}
    (hN : IsNestedSet B N) : ∃ Nmax, IsMaximalNestedSet B Nmax ∧ N ⊆ Nmax := by
  let C := B.powerset.filter fun N' ↦ IsNestedSet B N' ∧ N ⊆ N'
  obtain ⟨Nmax, hC, hmax⟩ := Finset.exists_max_image C Finset.card
    ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hN.subset_buildingSet, hN,
      Finset.Subset.rfl⟩⟩
  rcases Finset.mem_filter.mp hC with ⟨_, hNmax, hNNmax⟩
  refine ⟨Nmax, isMaximalNestedSet_iff.mpr ⟨hNmax, fun N' hN' hsub ↦ ?_⟩, hNNmax⟩
  exact Finset.eq_of_subset_of_card_le hsub (hmax N' (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hN'.subset_buildingSet, hN', hNNmax.trans hsub⟩))

private lemma exists_insert_isNestedSet_aux [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hN : IsNestedSet B N) {S₀ : Finset V}
    (hS₀ : S₀ ∈ N ∪ maxSubsetsOf B Finset.univ) (hcard : 2 ≤ (nestedResidual N S₀).card) :
    ∃ T ∈ B \ maxSubsetsOf B Finset.univ, T ∉ N ∧ IsNestedSet B (insert T N) := by
  have hS₀B : S₀ ∈ B := by
    rcases Finset.mem_union.mp hS₀ with hSN | hSM
    · exact hN.subset_buildingSet hSN
    · exact maxSubsetsOf_subset B Finset.univ hSM
  obtain ⟨x, y, hx, hy, hxy⟩ := Finset.one_lt_card_iff.mp hcard
  have hy_er : y ∈ S₀.erase x := Finset.mem_erase.mpr ⟨hxy.symm, nestedResidual_subset N S₀ hy⟩
  obtain ⟨T, hT, hyT⟩ := exists_mem_maxSubsetsOf_superset
    (mem_restrictBuildingSet_iff.mpr ⟨hB.singleton_mem y, Finset.singleton_subset_iff.mpr hy_er⟩)
  have hyT' : y ∈ T := hyT (Finset.mem_singleton_self y)
  rcases mem_maxSubsetsOf_iff.mp hT with ⟨hTB, hT_er, hTmax⟩
  have hxS₀ : x ∈ S₀ := nestedResidual_subset N S₀ hx
  have hxT : x ∉ T := fun hxT ↦ (Finset.mem_erase.mp (hT_er hxT)).1 rfl
  have hTS₀ : T ⊂ S₀ := ssubset_iff_subset_ne.mpr
    ⟨hT_er.trans (Finset.erase_subset x S₀), fun heq ↦ hxT (heq ▸ hxS₀)⟩
  have hT_notMax : T ∉ maxSubsetsOf B Finset.univ := fun hTM ↦
    hTS₀.ne ((mem_maxSubsetsOf_iff.mp hTM).2.2 S₀ hS₀B (Finset.subset_univ S₀) hTS₀.subset)
  have hTN : T ∉ N := fun hTN ↦ (mem_nestedResidual_iff.mp hy).2 T hTN hTS₀ hyT'
  have hT_sub_sdiff : T ∈ B \ maxSubsetsOf B Finset.univ := Finset.mem_sdiff.mpr ⟨hTB, hT_notMax⟩
  have hcomp : IsPairwiseCompatible (insert T N) := by
    rw [isPairwiseCompatible_insert]
    refine ⟨hN.pairwiseCompatible, fun S hSN ↦ ?_⟩
    by_cases hdisj : Disjoint T S
    · exact areCompatible_iff.mpr (Or.inr (Or.inr hdisj))
    · obtain ⟨z, hzT, hzS⟩ := Finset.not_disjoint_iff.mp hdisj
      have hS_rel : S₀ ⊆ S ∨ S ⊂ S₀ := by
        rcases Finset.mem_union.mp hS₀ with hS₀N | hS₀M
        · rcases hN.pairwiseCompatible hS₀N hSN with h | h | hd
          · exact Or.inl h
          · by_cases heq : S = S₀
            · exact Or.inl heq.symm.subset
            · exact Or.inr (lt_of_le_of_ne h heq)
          · exact (Finset.disjoint_left.mp hd (hTS₀.subset hzT) hzS).elim
        · obtain ⟨M, hM, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
            (hN.subset_buildingSet hSN) (Finset.subset_univ S)
          have heq : M = S₀ := by
            by_contra hne
            exact Finset.disjoint_left.mp (hB.pairwiseDisjoint_maxSubsetsOf Finset.univ hM.1 hS₀M
              hne) (hM.2 hzS) (hTS₀.subset hzT)
          exact Or.inr (lt_of_le_of_ne (heq ▸ hM.2)
            fun hEq ↦ hN.notMem_maxSubsetsOf_univ hSN (hEq ▸ hS₀M))
      rcases hS_rel with hS₀S | hSS₀
      · exact areCompatible_iff.mpr (Or.inl (hTS₀.subset.trans hS₀S))
      · have hxS : x ∉ S := (mem_nestedResidual_iff.mp hx).2 S hSN hSS₀
        have hS_er : S ⊆ S₀.erase x := fun w hw ↦
          Finset.mem_erase.mpr ⟨fun hwx ↦ hxS (hwx ▸ hw), hSS₀.subset hw⟩
        obtain ⟨M, hM, _⟩ := hB.existsUnique_mem_maxSubsetsOf_superset
          (hN.subset_buildingSet hSN) hS_er
        by_cases heq : M = T
        · exact areCompatible_iff.mpr (Or.inr (Or.inl (heq ▸ hM.2)))
        · exact areCompatible_iff.mpr (Or.inr (Or.inr (Disjoint.mono_right hM.2
            (hB.pairwiseDisjoint_maxSubsetsOf (S₀.erase x) hT hM.1 (Ne.symm heq)))))
  refine ⟨T, hT_sub_sdiff, hTN, isNestedSet_iff.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨hT_sub_sdiff, hN.subset_sdiff⟩, hcomp, ?_⟩⟩
  intro A hA hAcard hApd hAB
  by_cases hTA : T ∈ A
  · let A' := A.erase T
    have hA'N : A' ⊆ N := fun S hS ↦
      (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hS))).resolve_left
        (Finset.ne_of_mem_erase hS)
    have hA'ne : A'.Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hTA]; omega)
    have hall_or : (∀ S ∈ A', S ⊂ S₀) ∨
        ∃ _ : S₀ ∈ N, (A'.filter (Disjoint · S₀)).Nonempty := by
      rcases Finset.mem_union.mp hS₀ with hS₀N | hS₀M
      · by_cases hfilt : (A'.filter (Disjoint · S₀)).Nonempty
        · exact Or.inr ⟨hS₀N, hfilt⟩
        · left
          rw [Finset.not_nonempty_iff_eq_empty] at hfilt
          intro S hSA'
          have hSN : S ∈ N := hA'N hSA'
          have hnd : ¬ Disjoint S S₀ := fun hd ↦
            Finset.notMem_empty S (hfilt ▸ Finset.mem_filter.mpr ⟨hSA', hd⟩)
          rcases hN.pairwiseCompatible hSN hS₀N with hSS₀ | hS₀S | hdisj
          · exact lt_of_le_of_ne hSS₀ fun heq ↦
              Finset.disjoint_left.mp (hApd hTA (Finset.mem_of_mem_erase hSA')
                (Finset.ne_of_mem_erase hSA').symm) hyT' (heq ▸ hTS₀.subset hyT')
          · exact (Finset.disjoint_left.mp (hApd hTA (Finset.mem_of_mem_erase hSA')
              (Finset.ne_of_mem_erase hSA').symm) hyT' (hS₀S (hTS₀.subset hyT'))).elim
          · exact (hnd hdisj).elim
      · left
        have hU_sub : A.biUnion id ⊆ S₀ := by
          have hU_nd : ¬ Disjoint (A.biUnion id) S₀ :=
            Finset.not_disjoint_iff.mpr
              ⟨y, Finset.mem_biUnion.mpr ⟨T, hTA, hyT'⟩, hTS₀.subset hyT'⟩
          have hUU := hB.union_mem hAB hS₀B hU_nd
          have hS₀_max := (mem_maxSubsetsOf_iff.mp hS₀M).2.2 _ hUU (Finset.subset_univ _)
            Finset.subset_union_right
          exact hS₀_max ▸ Finset.subset_union_left
        intro S hSA'
        have hSS₀ : S ⊆ S₀ :=
          (Finset.subset_biUnion_of_mem id (Finset.mem_of_mem_erase hSA')).trans hU_sub
        exact lt_of_le_of_ne hSS₀ fun heq ↦
          hN.notMem_maxSubsetsOf_univ (hA'N hSA') (heq ▸ hS₀M)
    rcases hall_or with hall | ⟨hS₀N, hfilt⟩
    · have hU_er : A.biUnion id ⊆ S₀.erase x := by
        rw [Finset.biUnion_subset]
        intro S hSA
        by_cases hST : S = T
        · exact hST ▸ hT_er
        · have hSA' : S ∈ A' := Finset.mem_erase.mpr ⟨hST, hSA⟩
          have hxS : x ∉ S := (mem_nestedResidual_iff.mp hx).2 S (hA'N hSA') (hall S hSA')
          exact fun w hw ↦ Finset.mem_erase.mpr ⟨fun hwx ↦ hxS (hwx ▸ hw), (hall S hSA').subset hw⟩
      have hT_eq := hTmax (A.biUnion id) hAB hU_er (Finset.subset_biUnion_of_mem id hTA)
      obtain ⟨S, hSA'⟩ := hA'ne
      have hSne : S.Nonempty := hN.nonempty_of_mem hB (hA'N hSA')
      obtain ⟨w, hwS⟩ := hSne
      exact Finset.disjoint_left.mp (hApd hTA (Finset.mem_of_mem_erase hSA')
        (Finset.ne_of_mem_erase hSA').symm)
        (hT_eq ▸ Finset.mem_biUnion.mpr ⟨S, Finset.mem_of_mem_erase hSA', hwS⟩) hwS
    · let Aout := A'.filter (Disjoint · S₀)
      let E := insert S₀ Aout
      have hEN : E ⊆ N := Finset.insert_subset_iff.mpr
        ⟨hS₀N, (Finset.filter_subset _ _).trans hA'N⟩
      have hS₀_not_out : S₀ ∉ Aout := fun h ↦
        Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hxS₀ hxS₀
      have hEcard : 2 ≤ E.card := by
        rw [Finset.card_insert_of_notMem hS₀_not_out]
        have hpos : 0 < Aout.card := Finset.card_pos.mpr hfilt
        omega
      have hEpd : (E : Set (Finset V)).PairwiseDisjoint id := by
        rw [Finset.coe_insert]
        exact Set.pairwiseDisjoint_insert.mpr
          ⟨hApd.subset ((Finset.filter_subset _ _).trans (Finset.erase_subset T A)),
            fun S hS _ ↦ (Finset.mem_filter.mp hS).2.symm⟩
      have hEU_eq : E.biUnion id = S₀ ∪ A.biUnion id := by
        ext w; simp only [E, Aout, Finset.biUnion_insert, id_eq, Finset.mem_union,
          Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨?_, ?_⟩
        · rintro (hw | ⟨S, ⟨hSA', _⟩, hwS⟩)
          · exact Or.inl hw
          · exact Or.inr ⟨S, Finset.mem_of_mem_erase hSA', hwS⟩
        · rintro (hw | ⟨S, hSA, hwS⟩)
          · exact Or.inl hw
          · by_cases hST : S = T
            · exact Or.inl (hTS₀.subset (hST ▸ hwS))
            · have hSA' : S ∈ A' := Finset.mem_erase.mpr ⟨hST, hSA⟩
              by_cases hdisj : Disjoint S S₀
              · exact Or.inr ⟨S, ⟨hSA', hdisj⟩, hwS⟩
              · rcases hN.pairwiseCompatible (hA'N hSA') hS₀N with hSS₀ | hS₀S | hd
                · exact Or.inl (hSS₀ hwS)
                · exact (Finset.disjoint_left.mp (hApd hTA hSA (fun h ↦ hST h.symm))
                    hyT' (hS₀S (hTS₀.subset hyT'))).elim
                · exact (hdisj hd).elim
      have hnd_U : ¬ Disjoint S₀ (A.biUnion id) := Finset.not_disjoint_iff.mpr
        ⟨y, hTS₀.subset hyT', Finset.mem_biUnion.mpr ⟨T, hTA, hyT'⟩⟩
      exact hN.hasNoDisjointUnionIn hEN hEcard hEpd (hEU_eq ▸ hB.union_mem hS₀B hAB hnd_U)
  · exact hN.hasNoDisjointUnionIn (fun S hS ↦ (Finset.mem_insert.mp (hA hS)).resolve_left
      (fun heq ↦ hTA (heq ▸ hS))) hAcard hApd hAB

/-- If any residual `nestedResidual N S₀` has size `≥ 2`, `N` is not maximal nested. -/
theorem exists_insert_isNestedSet_of_one_lt_card_nestedResidual [Fintype V]
    {B N : Finset (Finset V)} (hB : IsBuildingSet B) (hN : IsNestedSet B N) {S₀ : Finset V}
    (hS₀ : S₀ ∈ N ∪ maxSubsetsOf B Finset.univ) (hcard : 1 < (nestedResidual N S₀).card) :
    ∃ T ∈ B \ maxSubsetsOf B Finset.univ, T ∉ N ∧ IsNestedSet B (insert T N) :=
  exists_insert_isNestedSet_aux hB hN hS₀ hcard

/-- Every residual of a maximal nested set is a singleton. -/
theorem IsMaximalNestedSet.card_nestedResidual_eq_one [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N) {S : Finset V}
    (hS : S ∈ N ∪ maxSubsetsOf B Finset.univ) : (nestedResidual N S).card = 1 := by
  have hSB : S ∈ B := by
    rcases Finset.mem_union.mp hS with hSN | hSM
    · exact hmax.isNestedSet.subset_buildingSet hSN
    · exact maxSubsetsOf_subset B Finset.univ hSM
  have hpos : 0 < (nestedResidual N S).card :=
    Finset.card_pos.mpr (hmax.isNestedSet.nonempty_nestedResidual hB hSB)
  by_contra hne
  obtain ⟨T, _, hTN, hTnest⟩ :=
    exists_insert_isNestedSet_aux hB hmax.isNestedSet hS (by omega)
  exact hTN ((hmax.eq_of_subset hTnest (Finset.subset_insert T N)) ▸ Finset.mem_insert_self T N)

/-- Pure maximal cardinality: `N.card = Fintype.card V - (maxSubsetsOf B Finset.univ).card`. -/
theorem IsMaximalNestedSet.card_eq [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N) :
    N.card = Fintype.card V - (maxSubsetsOf B Finset.univ).card := by
  have hsum := hmax.isNestedSet.sum_nestedResidual_card_sub_one hB
  have h0 : ∑ S ∈ N ∪ maxSubsetsOf B Finset.univ, ((nestedResidual N S).card - 1) = 0 :=
    Finset.sum_eq_zero fun S hS ↦ by simp [hmax.card_nestedResidual_eq_one hB hS]
  have hle := hmax.isNestedSet.card_le hB
  omega

/-- Connected pure maximal cardinality: `N.card = Fintype.card V - 1`. -/
theorem IsMaximalNestedSet.card_eq_of_isConnected [Fintype V] {B N : Finset (Finset V)}
    (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N) :
    N.card = Fintype.card V - 1 := by
  rw [hmax.card_eq hB.isBuildingSet, maxSubsetsOf_univ_of_isConnected hB, Finset.card_singleton]

/-- `IsMaximalNestedSet B N ↔ IsNestedSet B N ∧ N.card = |V| - (maxSubsetsOf B univ).card`. -/
theorem isMaximalNestedSet_iff_card_eq [Fintype V] {B N : Finset (Finset V)}
    (hB : IsBuildingSet B) :
    IsMaximalNestedSet B N ↔
      IsNestedSet B N ∧ N.card = Fintype.card V - (maxSubsetsOf B Finset.univ).card := by
  refine ⟨fun h ↦ ⟨h.isNestedSet, h.card_eq hB⟩, fun ⟨hN, hcard⟩ ↦ ?_⟩
  refine isMaximalNestedSet_iff.mpr ⟨hN, fun N' hN' hsub ↦ ?_⟩
  exact Finset.eq_of_subset_of_card_le hsub (hcard.symm ▸ hN'.card_le hB)

/-- Triangular sum relation: over any `AddCommGroup G`, summing over `nestedResidual N S` equals
the sum over `S` minus the sums over the maximal proper subsets of `S` in `N`. -/
theorem sum_nestedResidual_eq_sub {G : Type*} [AddCommGroup G] {N : Finset (Finset V)}
    (hN : IsPairwiseCompatible N) (S : Finset V) (f : V → G) :
    ∑ v ∈ nestedResidual N S, f v =
      ∑ v ∈ S, f v - ∑ T ∈ maxProperSubsetsIn N S, ∑ v ∈ T, f v := by
  have hdisj : Disjoint (nestedResidual N S) ((maxProperSubsetsIn N S).biUnion id) := by
    rw [nestedResidual_def, biUnion_maxProperSubsetsIn]
    exact Finset.sdiff_disjoint
  have hunion : nestedResidual N S ∪ (maxProperSubsetsIn N S).biUnion id = S := by
    rw [nestedResidual_def, biUnion_maxProperSubsetsIn, Finset.sdiff_union_of_subset]
    exact Finset.biUnion_subset.mpr fun T hT ↦ (Finset.mem_filter.mp hT).2.subset
  have hsum : ∑ v ∈ S, f v =
      ∑ v ∈ nestedResidual N S, f v + ∑ T ∈ maxProperSubsetsIn N S, ∑ v ∈ T, f v := by
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_biUnion (hN.pairwiseDisjoint_maxProperSubsetsIn S)]
    simp only [id_eq]
  exact eq_sub_of_add_eq hsum.symm

/-- Triangular inversion: for any maximal nested set `N`, two `G`-valued functions on `V` with the
same subset sums on `N ∪ maxSubsetsOf B Finset.univ` are equal. -/
theorem IsMaximalNestedSet.eq_of_sum_eq [Fintype V] {G : Type*} [AddCommGroup G]
    {B N : Finset (Finset V)} (hB : IsBuildingSet B) (hmax : IsMaximalNestedSet B N)
    {f g : V → G} (hfg : ∀ S ∈ N ∪ maxSubsetsOf B Finset.univ, ∑ v ∈ S, f v = ∑ v ∈ S, g v) :
    f = g := by
  ext v
  have hv : v ∈ (N ∪ maxSubsetsOf B Finset.univ).biUnion (nestedResidual N) := by
    rw [biUnion_nestedResidual_eq_univ hB N]; exact Finset.mem_univ v
  obtain ⟨S, hS, hvS⟩ := Finset.mem_biUnion.mp hv
  have hcard1 := hmax.card_nestedResidual_eq_one hB hS
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
  have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hvS)
  have hres : nestedResidual N S = {v} := hvw ▸ hw
  have hsum_eq : ∑ x ∈ nestedResidual N S, f x = ∑ x ∈ nestedResidual N S, g x := by
    rw [sum_nestedResidual_eq_sub hmax.isNestedSet.pairwiseCompatible S f,
      sum_nestedResidual_eq_sub hmax.isNestedSet.pairwiseCompatible S g, hfg S hS]
    congr 1
    refine Finset.sum_congr rfl fun T hT ↦
      hfg T (Finset.mem_union_left _ (mem_maxProperSubsetsIn_iff.mp hT).1)
  simpa [hres] using hsum_eq

/-- Connected triangular inversion over `N ∪ {Finset.univ}`. -/
theorem IsMaximalNestedSet.eq_of_sum_eq_of_isConnected [Fintype V] {G : Type*} [AddCommGroup G]
    {B N : Finset (Finset V)} (hB : IsConnectedBuildingSet B) (hmax : IsMaximalNestedSet B N)
    {f g : V → G} (hN : ∀ S ∈ N, ∑ v ∈ S, f v = ∑ v ∈ S, g v)
    (huniv : ∑ v : V, f v = ∑ v : V, g v) : f = g :=
  hmax.eq_of_sum_eq hB.isBuildingSet fun S hS ↦ by
    rw [Finset.mem_union, maxSubsetsOf_univ_of_isConnected hB, Finset.mem_singleton] at hS
    rcases hS with hSN | rfl
    · exact hN S hSN
    · simpa using huniv

end WitnessesAndResiduals

/-! ### 4. One-step insertion bridge -/

section OneStepInsertion

variable {V : Type*} [DecidableEq V]

private lemma eq_maxSubsetsOf_of_hasNoDisjointUnion {B₀ D : Finset (Finset V)} {S₁ : Finset V}
    (hB₀ : IsBuildingSet B₀) (hDB₀ : D ⊆ B₀) (hDpd : (D : Set (Finset V)).PairwiseDisjoint id)
    (hDbiU : D.biUnion id = S₁) (hno : HasNoDisjointUnionIn B₀ D) : D = maxSubsetsOf B₀ S₁ := by
  have hsub : D ⊆ maxSubsetsOf B₀ S₁ := by
    intro T hTD
    refine mem_maxSubsetsOf_iff.mpr ⟨hDB₀ hTD, hDbiU ▸ Finset.subset_biUnion_of_mem id hTD,
      fun U hUB₀ hUS₁ hTU ↦ ?_⟩
    let J := D.filter fun X ↦ ¬ Disjoint X U
    have hTJ : T ∈ J := Finset.mem_filter.mpr ⟨hTD, Finset.not_disjoint_iff.mpr
      ⟨(hB₀.nonempty_of_mem (hDB₀ hTD)).choose,
        (hB₀.nonempty_of_mem (hDB₀ hTD)).choose_spec,
        hTU (hB₀.nonempty_of_mem (hDB₀ hTD)).choose_spec⟩⟩
    have hUJ : U ⊆ J.biUnion id := fun x hxU ↦ by
      have hxS₁ : x ∈ D.biUnion id := hDbiU ▸ hUS₁ hxU
      obtain ⟨X, hXD, hxX⟩ := Finset.mem_biUnion.mp hxS₁
      exact Finset.mem_biUnion.mpr ⟨X, Finset.mem_filter.mpr
        ⟨hXD, Finset.not_disjoint_iff.mpr ⟨x, hxX, hxU⟩⟩, hxX⟩
    have hJbiU_mem : J.biUnion id ∈ B₀ := by
      rw [← Finset.union_eq_right.mpr hUJ]
      exact hB₀.union_biUnion_mem hUB₀ ((Finset.filter_subset _ _).trans hDB₀)
        fun M hM ↦ (Finset.mem_filter.mp hM).2
    have hJpos : 0 < J.card := Finset.card_pos.mpr ⟨T, hTJ⟩
    have hJlt : J.card < 2 := by
      by_contra! hge
      exact hno (Finset.filter_subset _ _) hge (hDpd.subset (Finset.filter_subset _ _)) hJbiU_mem
    obtain ⟨W, hW⟩ := Finset.card_eq_one.mp (by omega : J.card = 1)
    have hTW : T = W := Finset.mem_singleton.mp (hW ▸ hTJ)
    have hJeq : J = {T} := hTW ▸ hW
    have hUT : U ⊆ T := by simpa [hJeq] using hUJ
    exact Finset.Subset.antisymm hTU hUT
  refine Finset.Subset.antisymm hsub fun M hM ↦ ?_
  rcases mem_maxSubsetsOf_iff.mp hM with ⟨hMB₀, hMS₁, _⟩
  obtain ⟨x, hxM⟩ := hB₀.nonempty_of_mem hMB₀
  obtain ⟨T, hTD, hxT⟩ := Finset.mem_biUnion.mp (hDbiU ▸ hMS₁ hxM)
  have heq : M = T := by
    by_contra hne
    exact Finset.disjoint_left.mp
      (hB₀.pairwiseDisjoint_maxSubsetsOf S₁ hM (hsub hTD) hne) hxM hxT
  exact heq ▸ hTD

/-- If `S₁ ∉ B₀` is nonempty, its maximal decomposition `maxSubsetsOf B₀ S₁` has at least two
elements. -/
theorem two_le_card_maxSubsetsOf_of_notMem {B₀ : Finset (Finset V)} (hB₀ : IsBuildingSet B₀)
    {S₁ : Finset V} (hSne : S₁.Nonempty) (hS₁ : S₁ ∉ B₀) :
    2 ≤ (maxSubsetsOf B₀ S₁).card := by
  have hpos : 0 < (maxSubsetsOf B₀ S₁).card := Finset.card_pos.mpr (hB₀.maxSubsetsOf_nonempty hSne)
  by_contra! hlt
  obtain ⟨M, hM⟩ := Finset.card_eq_one.mp (by omega : (maxSubsetsOf B₀ S₁).card = 1)
  have hMS₁ : M = S₁ := by
    have := hB₀.biUnion_maxSubsetsOf S₁; simpa [hM] using this
  exact hS₁ (hMS₁ ▸ (maxSubsetsOf_subset B₀ S₁ (hM ▸ Finset.mem_singleton_self M)))

private lemma maxSubsetsOf_subset_erase_univ [Fintype V] {B₀ : Finset (Finset V)}
    (hB₀ : IsConnectedBuildingSet B₀) {S₁ : Finset V} (hS₁ : S₁ ∉ B₀) :
    maxSubsetsOf B₀ S₁ ⊆ B₀.erase Finset.univ := by
  intro M hM
  refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, maxSubsetsOf_subset B₀ S₁ hM⟩
  have huniv : Finset.univ ⊆ S₁ := heq ▸ (mem_maxSubsetsOf_iff.mp hM).2.1
  exact hS₁ (Finset.eq_univ_iff_forall.mpr (fun x ↦ huniv (Finset.mem_univ x)) ▸ hB₀.univ_mem)

/-- For a connected building set `B₀` and `S₁ ∉ B₀`, `maxSubsetsOf B₀ S₁` is nested in `B₀`. -/
theorem IsConnectedBuildingSet.isNestedSet_maxSubsetsOf [Fintype V] {B₀ : Finset (Finset V)}
    (hB₀ : IsConnectedBuildingSet B₀) {S₁ : Finset V} (hS₁ : S₁ ∉ B₀) :
    IsNestedSet B₀ (maxSubsetsOf B₀ S₁) := by
  rw [hB₀.isNestedSet_iff_erase_univ]
  refine ⟨maxSubsetsOf_subset_erase_univ hB₀ hS₁, ?_, ?_⟩
  · intro A C hA hC
    by_cases hAC : A = C
    · exact hAC ▸ AreCompatible.refl A
    · exact areCompatible_iff.mpr (Or.inr (Or.inr
        (hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁ hA hC hAC)))
  · intro A hA hcard hpd hU
    obtain ⟨M, hMA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hUS₁ : A.biUnion id ⊆ S₁ :=
      Finset.biUnion_subset.mpr fun T hT ↦ (mem_maxSubsetsOf_iff.mp (hA hT)).2.1
    have hMU : M ⊆ A.biUnion id := Finset.subset_biUnion_of_mem id hMA
    have heq := (mem_maxSubsetsOf_iff.mp (hA hMA)).2.2 (A.biUnion id) hU hUS₁ hMU
    obtain ⟨T, W, hTA, hWA, hne⟩ := Finset.one_lt_card_iff.mp hcard
    have hother : ∃ U ∈ A, U ≠ M :=
      if h : T = M then ⟨W, hWA, h ▸ hne.symm⟩ else ⟨T, hTA, h⟩
    obtain ⟨U, hUA, hUM⟩ := hother
    obtain ⟨x, hx⟩ := hB₀.isBuildingSet.nonempty_of_mem (maxSubsetsOf_subset B₀ S₁ (hA hUA))
    exact Finset.disjoint_left.mp (hpd hMA hUA hUM.symm)
      (heq ▸ Finset.mem_biUnion.mpr ⟨U, hUA, hx⟩) hx

private lemma isNestedSet_insert_notMem_iff [Fintype V] {B₀ : Finset (Finset V)} {S₁ : Finset V}
    (hB₀ : IsConnectedBuildingSet B₀) (hS₁_ne : S₁.Nonempty) (hS₁ : S₁ ∉ B₀)
    {N₀ : Finset (Finset V)} (hN₀ : N₀ ⊆ B₀.erase Finset.univ) :
    IsNestedSet (insert S₁ B₀) N₀ ↔ ¬ maxSubsetsOf B₀ S₁ ⊆ N₀ ∧ IsNestedSet B₀ N₀ := by
  have hmax_sub_univ : maxSubsetsOf (insert S₁ B₀) Finset.univ = {Finset.univ} := by
    ext M; rw [mem_maxSubsetsOf_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, hmax⟩ ↦ hmax Finset.univ (Finset.mem_insert_of_mem hB₀.univ_mem)
      Finset.Subset.rfl (Finset.subset_univ M), ?_⟩
    rintro rfl
    exact ⟨Finset.mem_insert_of_mem hB₀.univ_mem, Finset.Subset.rfl,
      fun U _ hUT hTU ↦ Finset.Subset.antisymm hTU hUT⟩
  have hN₀_sub : N₀ ⊆ insert S₁ B₀ \ maxSubsetsOf (insert S₁ B₀) Finset.univ := by
    rw [hmax_sub_univ, Finset.sdiff_singleton_eq_erase]
    exact fun T hT ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hN₀ hT)).1,
      Finset.mem_insert_of_mem (Finset.mem_erase.mp (hN₀ hT)).2⟩
  refine ⟨fun hnest ↦ ⟨fun hsub ↦ ?_, hB₀.isNestedSet_iff_erase_univ.mpr
      ⟨hN₀, hnest.pairwiseCompatible, fun A hA hcard hpd hU ↦
        hnest.hasNoDisjointUnionIn hA hcard hpd (Finset.mem_insert_of_mem hU)⟩⟩,
    fun ⟨hnotsub, hnest⟩ ↦ isNestedSet_iff.mpr
      ⟨hN₀_sub, hnest.pairwiseCompatible, fun A hA hcard hpd hU ↦ ?_⟩⟩
  · refine hnest.hasNoDisjointUnionIn hsub
      (two_le_card_maxSubsetsOf_of_notMem hB₀.isBuildingSet hS₁_ne hS₁)
      (hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁) ?_
    rw [hB₀.isBuildingSet.biUnion_maxSubsetsOf S₁]; exact Finset.mem_insert_self S₁ B₀
  · rcases Finset.mem_insert.mp hU with hUS₁ | hUB₀
    · have hAB₀ : A ⊆ B₀ := fun T hT ↦ (Finset.mem_erase.mp (hN₀ (hA hT))).2
      have hA_eq := eq_maxSubsetsOf_of_hasNoDisjointUnion hB₀.isBuildingSet hAB₀ hpd hUS₁
        (hnest.hasNoDisjointUnionIn.subset hA)
      exact hnotsub (hA_eq ▸ hA)
    · exact hnest.hasNoDisjointUnionIn hA hcard hpd hUB₀

private lemma isNestedSet_insert_self_iff [Fintype V] {B₀ : Finset (Finset V)} {S₁ : Finset V}
    (hB₀ : IsConnectedBuildingSet B₀) (hS₁_ne : S₁.Nonempty) (hS₁ : S₁ ∉ B₀)
    (hB₁ : IsBuildingSet (insert S₁ B₀)) {N₀ : Finset (Finset V)}
    (hN₀ : N₀ ⊆ B₀.erase Finset.univ) :
    IsNestedSet (insert S₁ B₀) (insert S₁ N₀) ↔
      ¬ maxSubsetsOf B₀ S₁ ⊆ N₀ ∧ IsNestedSet B₀ (N₀ ∪ maxSubsetsOf B₀ S₁) := by
  have hB₁_conn : IsConnectedBuildingSet (insert S₁ B₀) :=
    isConnectedBuildingSet_iff.mpr ⟨hB₁, Finset.mem_insert_of_mem hB₀.univ_mem⟩
  have hS₁_ne_univ : S₁ ≠ Finset.univ := fun heq ↦ hS₁ (heq ▸ hB₀.univ_mem)
  have h_ins_sub : insert S₁ N₀ ⊆ (insert S₁ B₀).erase Finset.univ :=
    Finset.insert_subset_iff.mpr
      ⟨Finset.mem_erase.mpr ⟨hS₁_ne_univ, Finset.mem_insert_self S₁ B₀⟩,
        fun T hT ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hN₀ hT)).1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mp (hN₀ hT)).2⟩⟩
  have hU_sub : N₀ ∪ maxSubsetsOf B₀ S₁ ⊆ B₀.erase Finset.univ :=
    Finset.union_subset hN₀ (maxSubsetsOf_subset_erase_univ hB₀ hS₁)
  refine ⟨fun hnest ↦ ?_, fun ⟨hnotsub, hnest⟩ ↦ ?_⟩
  · rw [hB₁_conn.isNestedSet_iff_erase_univ] at hnest
    rcases hnest with ⟨_, hcomp, hno⟩
    refine ⟨fun hsub ↦ hno (hsub.trans (Finset.subset_insert S₁ N₀))
        (two_le_card_maxSubsetsOf_of_notMem hB₀.isBuildingSet hS₁_ne hS₁)
        (hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁)
        (by rw [hB₀.isBuildingSet.biUnion_maxSubsetsOf S₁]; exact Finset.mem_insert_self S₁ B₀),
      hB₀.isNestedSet_iff_erase_univ.mpr ⟨hU_sub, ?_, ?_⟩⟩
    · have hMT_comp : ∀ M ∈ maxSubsetsOf B₀ S₁, ∀ T ∈ N₀, AreCompatible M T := by
        intro M hM T hT
        have hMS₁ : M ⊆ S₁ := (mem_maxSubsetsOf_iff.mp hM).2.1
        rcases hcomp (Finset.mem_insert_self S₁ N₀) (Finset.mem_insert_of_mem hT) with
          hS₁T | hTS₁ | hdisj
        · exact areCompatible_iff.mpr (Or.inl (hMS₁.trans hS₁T))
        · obtain ⟨M', hM', hTM'⟩ := exists_mem_maxSubsetsOf_superset
            (mem_restrictBuildingSet_iff.mpr ⟨(Finset.mem_erase.mp (hN₀ hT)).2, hTS₁⟩)
          by_cases heq : M = M'
          · exact areCompatible_iff.mpr (Or.inr (Or.inl (heq ▸ hTM')))
          · exact areCompatible_iff.mpr (Or.inr (Or.inr (Disjoint.mono_right hTM'
              (hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁ hM hM' heq))))
        · exact areCompatible_iff.mpr (Or.inr (Or.inr (Disjoint.mono_left hMS₁ hdisj)))
      intro A C hA hC
      rcases Finset.mem_union.mp hA with hAN₀ | hAM <;>
        rcases Finset.mem_union.mp hC with hCN₀ | hCM
      · exact hcomp (Finset.mem_insert_of_mem hAN₀) (Finset.mem_insert_of_mem hCN₀)
      · exact (hMT_comp C hCM A hAN₀).symm
      · exact hMT_comp A hAM C hCN₀
      · by_cases hAC : A = C
        · exact hAC ▸ AreCompatible.refl A
        · exact areCompatible_iff.mpr (Or.inr (Or.inr
            (hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁ hAM hCM hAC)))
    · intro A hA hcard hpd hUB₀
      have hAB₀ : ∀ T ∈ A, T ∈ B₀ := fun T hT ↦ by
        rcases Finset.mem_union.mp (hA hT) with hTN₀ | hTM
        · exact (Finset.mem_erase.mp (hN₀ hTN₀)).2
        · exact maxSubsetsOf_subset B₀ S₁ hTM
      let Aout := A.filter fun T ↦ ¬ T ⊆ S₁
      have hAout_sub : Aout ⊆ N₀ := fun T hT ↦ by
        rcases Finset.mem_filter.mp hT with ⟨hTA, hnot⟩
        rcases Finset.mem_union.mp (hA hTA) with hTN₀ | hTM
        · exact hTN₀
        · exact (hnot (mem_maxSubsetsOf_iff.mp hTM).2.1).elim
      by_cases hout : Aout.Nonempty
      · by_cases hin : (A.filter (· ⊆ S₁)).Nonempty
        · obtain ⟨Tin, hTin⟩ := hin
          rcases Finset.mem_filter.mp hTin with ⟨hTinA, hTinS₁⟩
          obtain ⟨x₀, hx₀⟩ := hB₀.isBuildingSet.nonempty_of_mem (hAB₀ Tin hTinA)
          have hdisj : ∀ T ∈ Aout, Disjoint S₁ T := fun T hT ↦ by
            rcases Finset.mem_filter.mp hT with ⟨hTA, hnot⟩
            rcases hcomp (Finset.mem_insert_self S₁ N₀)
              (Finset.mem_insert_of_mem (hAout_sub hT)) with hS₁T | hTS₁ | hd
            · have hne : Tin ≠ T := fun heq ↦ hnot (heq ▸ hTinS₁)
              exact (Finset.disjoint_left.mp (hpd hTinA hTA hne) hx₀ (hS₁T (hTinS₁ hx₀))).elim
            · exact (hnot hTS₁).elim
            · exact hd
          let E := insert S₁ Aout
          have hS₁_not_out : S₁ ∉ Aout := fun h ↦ (Finset.mem_filter.mp h).2 Finset.Subset.rfl
          have hEcard : 2 ≤ E.card := by
            rw [Finset.card_insert_of_notMem hS₁_not_out]
            have := Finset.card_pos.mpr hout; omega
          have hEpd : (E : Set (Finset V)).PairwiseDisjoint id := by
            rw [Finset.coe_insert]
            exact Set.pairwiseDisjoint_insert.mpr
              ⟨hpd.subset (Finset.filter_subset _ _), fun T hT _ ↦ hdisj T hT⟩
          have hEbiU : E.biUnion id = S₁ ∪ A.biUnion id := by
            ext x; simp only [E, Aout, Finset.biUnion_insert, id_eq, Finset.mem_union,
              Finset.mem_biUnion, Finset.mem_filter]
            refine ⟨?_, ?_⟩
            · rintro (hx | ⟨T, ⟨hTA, _⟩, hxT⟩)
              · exact Or.inl hx
              · exact Or.inr ⟨T, hTA, hxT⟩
            · rintro (hx | ⟨T, hTA, hxT⟩)
              · exact Or.inl hx
              · by_cases hTS₁ : T ⊆ S₁
                · exact Or.inl (hTS₁ hxT)
                · exact Or.inr ⟨T, ⟨hTA, hTS₁⟩, hxT⟩
          have hinter : ¬ Disjoint S₁ (A.biUnion id) := Finset.not_disjoint_iff.mpr
            ⟨x₀, hTinS₁ hx₀, Finset.mem_biUnion.mpr ⟨Tin, hTinA, hx₀⟩⟩
          exact hno (Finset.insert_subset_insert S₁ hAout_sub) hEcard hEpd
            (hEbiU ▸ hB₁.union_mem (Finset.mem_insert_self S₁ B₀) (Finset.mem_insert_of_mem hUB₀)
              hinter)
        · rw [Finset.not_nonempty_iff_eq_empty] at hin
          have hA_eq : A = Aout := Finset.Subset.antisymm (fun T hT ↦
            Finset.mem_filter.mpr ⟨hT, fun hTS₁ ↦
              Finset.notMem_empty T (hin ▸ Finset.mem_filter.mpr ⟨hT, hTS₁⟩)⟩)
            (Finset.filter_subset _ _)
          exact hno (hA_eq ▸ hAout_sub.trans (Finset.subset_insert S₁ N₀)) hcard hpd
            (Finset.mem_insert_of_mem hUB₀)
      · rw [Finset.not_nonempty_iff_eq_empty] at hout
        by_cases hAN₀ : A ⊆ N₀
        · exact hno (hAN₀.trans (Finset.subset_insert S₁ N₀)) hcard hpd
            (Finset.mem_insert_of_mem hUB₀)
        · obtain ⟨M, hMA, hMN₀⟩ := Finset.not_subset.mp hAN₀
          have hMmax : M ∈ maxSubsetsOf B₀ S₁ := (Finset.mem_union.mp (hA hMA)).resolve_left hMN₀
          have hU_sub : A.biUnion id ⊆ S₁ := Finset.biUnion_subset.mpr fun T hT ↦ by
            by_contra hnot
            exact Finset.notMem_empty T (hout ▸ Finset.mem_filter.mpr ⟨hT, hnot⟩)
          have hMeq := (mem_maxSubsetsOf_iff.mp hMmax).2.2 (A.biUnion id) hUB₀ hU_sub
            (Finset.subset_biUnion_of_mem id hMA)
          obtain ⟨T₁, T₂, h₁, h₂, hne⟩ := Finset.one_lt_card_iff.mp hcard
          have hother : ∃ T ∈ A, T ≠ M := if h : T₁ = M then ⟨T₂, h₂, h ▸ hne.symm⟩ else ⟨T₁, h₁, h⟩
          obtain ⟨T, hTA, hTM⟩ := hother
          obtain ⟨y, hy⟩ := hB₀.isBuildingSet.nonempty_of_mem (hAB₀ T hTA)
          exact Finset.disjoint_left.mp (hpd hMA hTA hTM.symm)
            (hMeq ▸ Finset.mem_biUnion.mpr ⟨T, hTA, hy⟩) hy
  · rw [hB₀.isNestedSet_iff_erase_univ] at hnest
    rcases hnest with ⟨_, hcomp, hno⟩
    rw [hB₁_conn.isNestedSet_iff_erase_univ]
    refine ⟨h_ins_sub, ?_, ?_⟩
    · have hS₁_comp : ∀ T ∈ N₀, AreCompatible S₁ T := fun T hT ↦ by
        have hTB₀ : T ∈ B₀ := (Finset.mem_erase.mp (hN₀ hT)).2
        by_cases hTS₁ : T ⊆ S₁
        · exact areCompatible_iff.mpr (Or.inr (Or.inl hTS₁))
        · by_cases hdisj : Disjoint S₁ T
          · exact areCompatible_iff.mpr (Or.inr (Or.inr hdisj))
          · have hnd : ¬ Disjoint S₁ T := hdisj
            rcases Finset.mem_insert.mp (hB₁.union_mem (Finset.mem_insert_self S₁ B₀)
              (Finset.mem_insert_of_mem hTB₀) hnd) with hueq | hUB₀
            · exact areCompatible_iff.mpr (Or.inr (Or.inl (Finset.union_eq_left.mp hueq)))
            · by_cases hS₁T : S₁ ⊆ T
              · exact areCompatible_iff.mpr (Or.inl hS₁T)
              · exfalso
                have hexM : ∃ M ∈ maxSubsetsOf B₀ S₁, ¬ M ⊆ T := by
                  by_contra hall; push Not at hall
                  exact hS₁T (hB₀.isBuildingSet.biUnion_maxSubsetsOf S₁ ▸
                    Finset.biUnion_subset.mpr hall)
                have hM_rel : ∀ M ∈ maxSubsetsOf B₀ S₁, M ⊆ T ∨ Disjoint M T := fun M hM ↦ by
                  rcases hcomp (Finset.mem_union_right _ hM) (Finset.mem_union_left _ hT) with
                    h | h | h
                  · exact Or.inl h
                  · exact (hTS₁ (h.trans (mem_maxSubsetsOf_iff.mp hM).2.1)).elim
                  · exact Or.inr h
                obtain ⟨M₁, hM₁, hM₁_not⟩ := hexM
                let Jout := (maxSubsetsOf B₀ S₁).filter (Disjoint · T)
                have hM₁_out : M₁ ∈ Jout := Finset.mem_filter.mpr
                  ⟨hM₁, (hM_rel M₁ hM₁).resolve_left hM₁_not⟩
                have hT_not_out : T ∉ Jout := fun h ↦ by
                  obtain ⟨x₀, _, hx₀T⟩ := Finset.not_disjoint_iff.mp hnd
                  exact Finset.disjoint_left.mp (Finset.mem_filter.mp h).2 hx₀T hx₀T
                let E := insert T Jout
                have hEsub : E ⊆ N₀ ∪ maxSubsetsOf B₀ S₁ := Finset.insert_subset_iff.mpr
                  ⟨Finset.mem_union_left _ hT, fun M hM ↦ Finset.mem_union_right _
                    (Finset.mem_filter.mp hM).1⟩
                have hEcard : 2 ≤ E.card := by
                  rw [Finset.card_insert_of_notMem hT_not_out]
                  have := Finset.card_pos.mpr ⟨M₁, hM₁_out⟩; omega
                have hEpd : (E : Set (Finset V)).PairwiseDisjoint id := by
                  rw [Finset.coe_insert]
                  exact Set.pairwiseDisjoint_insert.mpr
                    ⟨(hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁).subset
                      (Finset.filter_subset _ _), fun M hM _ ↦ (Finset.mem_filter.mp hM).2.symm⟩
                have hEbiU : E.biUnion id = S₁ ∪ T := by
                  ext x; simp only [E, Jout, Finset.biUnion_insert, id_eq, Finset.mem_union,
                    Finset.mem_biUnion, Finset.mem_filter]
                  refine ⟨?_, ?_⟩
                  · rintro (hx | ⟨M, ⟨hM, _⟩, hxM⟩)
                    · exact Or.inr hx
                    · exact Or.inl ((mem_maxSubsetsOf_iff.mp hM).2.1 hxM)
                  · rintro (hx | hx)
                    · obtain ⟨M, hM, hxM⟩ := Finset.mem_biUnion.mp
                        (hB₀.isBuildingSet.biUnion_maxSubsetsOf S₁ ▸ hx)
                      rcases hM_rel M hM with hMT | hd
                      · exact Or.inl (hMT hxM)
                      · exact Or.inr ⟨M, ⟨hM, hd⟩, hxM⟩
                    · exact Or.inl hx
                exact hno hEsub hEcard hEpd (hEbiU ▸ hUB₀)
      rw [isPairwiseCompatible_insert]
      exact ⟨hcomp.subset Finset.subset_union_left, hS₁_comp⟩
    · intro A hA hcard hpd hU
      by_cases hS₁A : S₁ ∈ A
      · let A' := A.erase S₁
        have hA'N₀ : A' ⊆ N₀ := fun T hT ↦
          (Finset.mem_insert.mp (hA (Finset.mem_of_mem_erase hT))).resolve_left
            (Finset.ne_of_mem_erase hT)
        obtain ⟨T₀, hT₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hS₁A]; omega)
        obtain ⟨y₀, hy₀⟩ := hB₀.isBuildingSet.nonempty_of_mem
          (Finset.mem_erase.mp (hN₀ (hA'N₀ hT₀))).2
        have hdisj : ∀ T ∈ A', Disjoint S₁ T := fun T hT ↦
          hpd hS₁A (Finset.mem_of_mem_erase hT) (Finset.ne_of_mem_erase hT).symm
        have hy₀_not : y₀ ∉ S₁ := Finset.disjoint_left.mp (hdisj T₀ hT₀).symm hy₀
        have hU_ne : A.biUnion id ≠ S₁ := fun heq ↦
          hy₀_not (heq ▸ Finset.mem_biUnion.mpr ⟨T₀, Finset.mem_of_mem_erase hT₀, hy₀⟩)
        have hUB₀ : A.biUnion id ∈ B₀ := (Finset.mem_insert.mp hU).resolve_left hU_ne
        let E := A' ∪ maxSubsetsOf B₀ S₁
        have hEsub : E ⊆ N₀ ∪ maxSubsetsOf B₀ S₁ := Finset.union_subset_union_left hA'N₀
        have hEcard : 2 ≤ E.card :=
          (two_le_card_maxSubsetsOf_of_notMem hB₀.isBuildingSet hS₁_ne hS₁).trans
            (Finset.card_le_card Finset.subset_union_right)
        have hEpd : (E : Set (Finset V)).PairwiseDisjoint id := fun X hX Y hY hne ↦ by
          rcases Finset.mem_union.mp hX with hXA' | hXM <;>
            rcases Finset.mem_union.mp hY with hYA' | hYM
          · exact hpd (Finset.mem_of_mem_erase hXA') (Finset.mem_of_mem_erase hYA') hne
          · exact (Disjoint.mono_left (mem_maxSubsetsOf_iff.mp hYM).2.1 (hdisj X hXA')).symm
          · exact Disjoint.mono_left (mem_maxSubsetsOf_iff.mp hXM).2.1 (hdisj Y hYA')
          · exact hB₀.isBuildingSet.pairwiseDisjoint_maxSubsetsOf S₁ hXM hYM hne
        have hEbiU : E.biUnion id = A.biUnion id := by
          rw [← Finset.insert_erase hS₁A, Finset.biUnion_insert, id_eq,
            Finset.union_biUnion, hB₀.isBuildingSet.biUnion_maxSubsetsOf S₁, Finset.union_comm]
        exact hno hEsub hEcard hEpd (hEbiU ▸ hUB₀)
      · have hAN₀ : A ⊆ N₀ := fun T hT ↦
          (Finset.mem_insert.mp (hA hT)).resolve_left fun heq ↦ hS₁A (heq ▸ hT)
        rcases Finset.mem_insert.mp hU with hUS₁ | hUB₀
        · have hAB₀ : A ⊆ B₀ := fun T hT ↦ (Finset.mem_erase.mp (hN₀ (hAN₀ hT))).2
          have hA_eq := eq_maxSubsetsOf_of_hasNoDisjointUnion hB₀.isBuildingSet hAB₀ hpd hUS₁
            (hno.subset (hAN₀.trans Finset.subset_union_left))
          exact hnotsub (hA_eq ▸ hAN₀)
        · exact hno (hAN₀.trans Finset.subset_union_left) hcard hpd hUB₀

/-- Complete one-step insertion characterization of nested sets in `insert S₁ B₀`. -/
theorem isNestedSet_insert_iff [Fintype V] {B₀ : Finset (Finset V)} {S₁ : Finset V}
    (hB₀ : IsConnectedBuildingSet B₀) (hS₁ : S₁ ∉ B₀) (hB₁ : IsBuildingSet (insert S₁ B₀))
    {N : Finset (Finset V)} :
    IsNestedSet (insert S₁ B₀) N ↔
      ¬ maxSubsetsOf B₀ S₁ ⊆ N.erase S₁ ∧
        if S₁ ∈ N then IsNestedSet B₀ (N.erase S₁ ∪ maxSubsetsOf B₀ S₁) else IsNestedSet B₀ N := by
  have hS₁_ne : S₁.Nonempty := hB₁.nonempty_of_mem (Finset.mem_insert_self S₁ B₀)
  have hB₁_conn : IsConnectedBuildingSet (insert S₁ B₀) :=
    isConnectedBuildingSet_iff.mpr ⟨hB₁, Finset.mem_insert_of_mem hB₀.univ_mem⟩
  by_cases hS₁N : S₁ ∈ N
  · simp only [hS₁N, ↓reduceIte]
    by_cases hsub : N.erase S₁ ⊆ B₀.erase Finset.univ
    · conv_lhs => rw [← Finset.insert_erase hS₁N]
      exact isNestedSet_insert_self_iff hB₀ hS₁_ne hS₁ hB₁ hsub
    · refine iff_of_false (fun hnest ↦ hsub fun T hT ↦ ?_) fun h ↦ hsub ?_
      · have hT_er := (hB₁_conn.isNestedSet_iff_erase_univ.mp hnest).1 (Finset.mem_of_mem_erase hT)
        rcases Finset.mem_erase.mp hT_er with ⟨hT_univ, hTB₁⟩
        exact Finset.mem_erase.mpr ⟨hT_univ,
          (Finset.mem_insert.mp hTB₁).resolve_left (Finset.ne_of_mem_erase hT)⟩
      · exact (hB₀.isNestedSet_iff_erase_univ.mp h.2).1.trans' Finset.subset_union_left
  · simp only [hS₁N, ↓reduceIte, Finset.erase_eq_of_notMem hS₁N]
    by_cases hsub : N ⊆ B₀.erase Finset.univ
    · exact isNestedSet_insert_notMem_iff hB₀ hS₁_ne hS₁ hsub
    · refine iff_of_false (fun hnest ↦ hsub fun T hT ↦ ?_) fun h ↦ hsub ?_
      · have hT_er := (hB₁_conn.isNestedSet_iff_erase_univ.mp hnest).1 hT
        rcases Finset.mem_erase.mp hT_er with ⟨hT_univ, hTB₁⟩
        exact Finset.mem_erase.mpr ⟨hT_univ,
          (Finset.mem_insert.mp hTB₁).resolve_left fun heq ↦ hS₁N (heq ▸ hT)⟩
      · exact (hB₀.isNestedSet_iff_erase_univ.mp h.2).1

end OneStepInsertion

end PaperLib.Nestohedron
