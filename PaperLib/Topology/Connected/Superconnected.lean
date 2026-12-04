module

public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Topology.Connected.PathConnected

/-!
# Superconnected Spaces, Superconnecting Filters, and Superconnecting Posets

This module develops the general topological theory of *superconnected spaces*, their
*superconnecting filter* $\mathcal{F}_\infty$, their *finite-subset superconnecting subfilters*
$\mathcal{F}_E$, and their *superconnecting poset* $\mathfrak{F}$ ordered by inclusion of filter
sets.

A topological space $X$ is *superconnected* if every nonempty finite family of nonempty open
subsets of $X$ has nonempty intersection of closures. Superconnectedness lies strictly between
irreducibility (hyperconnectedness) and connectedness: every preirreducible (in particular, every
irreducible, indiscrete, or infinite cofinite) space is superconnected, every superconnected space
is preconnected (and connected when nonempty), and superconnectedness is preserved under continuous
surjections, homeomorphisms, and passage from a dense subspace to the ambient space.

Canonically modeled on Mathlib's `Filter` and `OrderDual` without proxy structures, the
superconnecting filter $\mathcal{F}_\infty$ is
`⨅ (U : Set X) (_ : IsOpen U) (_ : U.Nonempty), Filter.principal (closure U)`, the finite-subset
superconnecting subfilter $\mathcal{F}_E$ for `E : Finset X` is
`⨅ x ∈ E, (𝓝 x).lift' closure`, and the superconnecting poset `SuperconnectingPoset X` is the
subposet of `(Filter X)ᵒᵈ` formed by `{superconnectingSubfilter E | E : Finset X}` together with
`superconnectingFilter X`, ordered by set inclusion of filter sets. Every homeomorphism
`h : X ≃ₜ Y` induces a functorial order isomorphism
`SuperconnectingPoset X ≃o SuperconnectingPoset Y` acting by pushforward `Filter.map h`.

## Main declarations

- `TopologicalSpace.IsSuperconnectedSpace`, `TopologicalSpace.isSuperconnectedSpace_def`,
  `TopologicalSpace.isSuperconnectedSpace_iff`,
  `TopologicalSpace.isSuperconnectedSpace_iff_finset`,
  `TopologicalSpace.IsSuperconnectedSpace.inter_closure_nonempty`,
  `TopologicalSpace.IsSuperconnectedSpace.biInter_closure_nonempty`:
  definition and finite-family characterizations of superconnected spaces.
- `TopologicalSpace.IsSuperconnectedSpace.preconnectedSpace`,
  `TopologicalSpace.IsSuperconnectedSpace.connectedSpace`,
  `TopologicalSpace.IsSuperconnectedSpace.of_continuous_surjective`,
  `Homeomorph.isSuperconnectedSpace_iff`, `TopologicalSpace.IsSuperconnectedSpace.of_dense`,
  `TopologicalSpace.isSuperconnectedSpace_of_preirreducibleSpace`,
  `TopologicalSpace.isSuperconnectedSpace_of_irreducibleSpace`,
  `TopologicalSpace.isSuperconnectedSpace_of_indiscreteTopology`,
  `TopologicalSpace.isSuperconnectedSpace_top`,
  `TopologicalSpace.isSuperconnectedSpace_cofinite`:
  connectedness, permanence under continuous surjections, homeomorphisms, and dense subspaces, and
  irreducible, indiscrete, and cofinite classes.
- `TopologicalSpace.superconnectingFilter`, `TopologicalSpace.superconnectingFilter_def`,
  `TopologicalSpace.mem_superconnectingFilter_iff'`,
  `TopologicalSpace.mem_superconnectingFilter_iff`,
  `TopologicalSpace.closure_mem_superconnectingFilter`,
  `TopologicalSpace.isSuperconnectedSpace_iff_neBot_superconnectingFilter`,
  `TopologicalSpace.IsSuperconnectedSpace.neBot_superconnectingFilter`,
  `TopologicalSpace.map_superconnectingFilter_homeomorph`:
  the superconnecting filter $\mathcal{F}_\infty$, its `NeBot` characterization of
  superconnectedness, and pushforward along homeomorphisms.
- `TopologicalSpace.superconnectingSubfilter`, `TopologicalSpace.superconnectingSubfilter_def`,
  `TopologicalSpace.superconnectingSubfilter_empty`,
  `TopologicalSpace.superconnectingSubfilter_singleton`,
  `TopologicalSpace.mem_superconnectingSubfilter_iff`,
  `TopologicalSpace.mem_superconnectingSubfilter_singleton_iff`,
  `TopologicalSpace.biInter_closure_mem_superconnectingSubfilter`,
  `TopologicalSpace.superconnectingSubfilter_antitone`,
  `TopologicalSpace.superconnectingFilter_le_superconnectingSubfilter`,
  `TopologicalSpace.IsSuperconnectedSpace.neBot_superconnectingSubfilter`,
  `TopologicalSpace.map_superconnectingSubfilter_homeomorph`:
  finite-subset superconnecting subfilters $\mathcal{F}_E$, order monotonicity, and homeomorphism
  equivariance.
- `TopologicalSpace.superconnectingPosetCarrier`, `TopologicalSpace.SuperconnectingPoset`,
  `TopologicalSpace.SuperconnectingPoset.toFilter`,
  `TopologicalSpace.SuperconnectingPoset.le_iff`,
  `TopologicalSpace.SuperconnectingPoset.le_iff_sets_subset`,
  `TopologicalSpace.SuperconnectingPoset.ext_iff`,
  `TopologicalSpace.SuperconnectingPoset.ofFinset`,
  `TopologicalSpace.SuperconnectingPoset.infty`,
  `TopologicalSpace.SuperconnectingPoset.ofFinset_le_ofFinset_iff`,
  `TopologicalSpace.SuperconnectingPoset.ofFinset_mono`,
  `TopologicalSpace.SuperconnectingPoset.ofFinset_empty_le`,
  `TopologicalSpace.SuperconnectingPoset.le_infty`,
  `TopologicalSpace.SuperconnectingPoset.orderIsoOfHomeomorph`:
  the superconnecting poset $\mathfrak{F}$ ordered by filter-set inclusion and its functorial
  homeomorphism invariance.
- `TopologicalSpace.isSuperconnectedSpace_top_bool`,
  `TopologicalSpace.isSuperconnectedSpace_cofinite_nat`,
  `TopologicalSpace.not_isSuperconnectedSpace_bool`,
  `TopologicalSpace.not_isSuperconnectedSpace_real`,
  `TopologicalSpace.exists_nontrivial_isSuperconnectedSpace`,
  `TopologicalSpace.exists_nontrivial_not_isSuperconnectedSpace`,
  `TopologicalSpace.exists_nontrivial_isSuperconnectedSpace_strict_poset_chain`:
  non-vacuity, non-tautology, strict separation from irreducibility and connectedness, and strict
  order chain witnesses on nontrivial spaces.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Set Topology

universe u

section SuperconnectedSpaces

/-- A topological space `X` is *superconnected* if every nonempty finite family of nonempty open
subsets of `X` has nonempty intersection of closures. -/
def IsSuperconnectedSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set (Set X), S.Finite → S.Nonempty → (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
    (⋂ U ∈ S, closure U).Nonempty

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
lemma isSuperconnectedSpace_def :
    IsSuperconnectedSpace X =
      (∀ S : Set (Set X), S.Finite → S.Nonempty → (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
        (⋂ U ∈ S, closure U).Nonempty) := rfl

@[simp, grind =]
lemma isSuperconnectedSpace_iff :
    IsSuperconnectedSpace X ↔
      ∀ S : Set (Set X), S.Finite → S.Nonempty → (∀ U ∈ S, IsOpen U ∧ U.Nonempty) →
        (⋂ U ∈ S, closure U).Nonempty := Iff.rfl

/-- In a superconnected space, any nonempty finite family of nonempty open sets has nonempty
intersection of closures. -/
theorem IsSuperconnectedSpace.inter_closure_nonempty (hX : IsSuperconnectedSpace X)
    {S : Set (Set X)} (hfin : S.Finite) (hne : S.Nonempty)
    (hS : ∀ U ∈ S, IsOpen U ∧ U.Nonempty) :
    (⋂ U ∈ S, closure U).Nonempty :=
  hX S hfin hne hS

/-- In a superconnected space, any nonempty `Finset`-indexed family of nonempty open sets has
nonempty intersection of closures. -/
theorem IsSuperconnectedSpace.biInter_closure_nonempty {ι : Type*} (hX : IsSuperconnectedSpace X)
    {s : Finset ι} (hs : s.Nonempty) {U : ι → Set X}
    (hU : ∀ i ∈ s, IsOpen (U i) ∧ (U i).Nonempty) :
    (⋂ i ∈ s, closure (U i)).Nonempty := by
  have hfin : (U '' (s : Set ι)).Finite := s.finite_toSet.image U
  have hne : (U '' (s : Set ι)).Nonempty := hs.to_set.image U
  have hS : ∀ V ∈ U '' (s : Set ι), IsOpen V ∧ V.Nonempty := by
    rintro _ ⟨i, hi, rfl⟩
    exact hU i hi
  simpa only [biInter_image, Finset.mem_coe] using hX _ hfin hne hS

end SuperconnectedSpaces

/-- A space `X : Type u` is superconnected if and only if every nonempty `Finset`-indexed family
(with index type in `Type u`) of nonempty open sets has nonempty intersection of closures. -/
theorem isSuperconnectedSpace_iff_finset {X : Type u} [TopologicalSpace X] :
    IsSuperconnectedSpace X ↔
      ∀ (ι : Type u) (s : Finset ι) (U : ι → Set X), s.Nonempty →
        (∀ i ∈ s, IsOpen (U i) ∧ (U i).Nonempty) → (⋂ i ∈ s, closure (U i)).Nonempty := by
  refine ⟨fun hX _ _ _ hs hU ↦ hX.biInter_closure_nonempty hs hU, fun h S hfin hne hS ↦ ?_⟩
  have hs : hfin.toFinset.Nonempty := by
    obtain ⟨U, hU⟩ := hne
    exact ⟨U, hfin.mem_toFinset.mpr hU⟩
  have hU : ∀ U ∈ hfin.toFinset, IsOpen U ∧ U.Nonempty := fun U hU ↦
    hS U (hfin.mem_toFinset.mp hU)
  simpa only [Set.Finite.mem_toFinset, id_eq] using h (Set X) hfin.toFinset id hs hU

section SuperconnectedProperties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Every superconnected space is preconnected. -/
theorem IsSuperconnectedSpace.preconnectedSpace (hX : IsSuperconnectedSpace X) :
    PreconnectedSpace X := by
  refine ⟨fun U V hU hV hUV hUne hVne ↦ ?_⟩
  have hfin : ({U, V} : Set (Set X)).Finite := (Set.finite_singleton V).insert U
  have hne : ({U, V} : Set (Set X)).Nonempty := Set.insert_nonempty U {V}
  have hS : ∀ W ∈ ({U, V} : Set (Set X)), IsOpen W ∧ W.Nonempty := by
    rintro W (rfl | rfl)
    · exact ⟨hU, by simpa using hUne⟩
    · exact ⟨hV, by simpa using hVne⟩
  obtain ⟨x, hx⟩ := hX _ hfin hne hS
  simp only [Set.mem_iInter] at hx
  have hxU : x ∈ closure U := hx U (Set.mem_insert U {V})
  have hxV : x ∈ closure V := hx V (Set.mem_insert_of_mem U rfl)
  rcases hUV (Set.mem_univ x) with hxU' | hxV'
  · obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.mp hxV U hU hxU'
    exact ⟨y, Set.mem_univ y, hyU, hyV⟩
  · obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxU V hV hxV'
    exact ⟨y, Set.mem_univ y, hyU, hyV⟩

/-- Every nonempty superconnected space is connected. -/
theorem IsSuperconnectedSpace.connectedSpace [Nonempty X] (hX : IsSuperconnectedSpace X) :
    ConnectedSpace X :=
  { toPreconnectedSpace := hX.preconnectedSpace, toNonempty := inferInstance }

/-- Continuous surjections preserve superconnectedness. -/
theorem IsSuperconnectedSpace.of_continuous_surjective {f : X → Y}
    (hX : IsSuperconnectedSpace X) (hf : Continuous f) (hsurj : Function.Surjective f) :
    IsSuperconnectedSpace Y := by
  intro S hfin hne hS
  have hfin' : ((fun V ↦ f ⁻¹' V) '' S).Finite := hfin.image _
  have hne' : ((fun V ↦ f ⁻¹' V) '' S).Nonempty := hne.image _
  have hS' : ∀ U ∈ (fun V ↦ f ⁻¹' V) '' S, IsOpen U ∧ U.Nonempty := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨hVopen, hVne⟩ := hS V hV
    exact ⟨hVopen.preimage hf, hVne.preimage hsurj⟩
  obtain ⟨x, hx⟩ := hX _ hfin' hne' hS'
  refine ⟨f x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro V hV
  have hxV : x ∈ closure (f ⁻¹' V) := hx (f ⁻¹' V) ⟨V, hV, rfl⟩
  have hfx : f x ∈ closure (f '' (f ⁻¹' V)) :=
    image_closure_subset_closure_image hf ⟨x, hxV, rfl⟩
  exact closure_mono (Set.image_preimage_subset f V) hfx

/-- Homeomorphisms preserve and reflect `TopologicalSpace.IsSuperconnectedSpace`. -/
theorem _root_.Homeomorph.isSuperconnectedSpace_iff (h : X ≃ₜ Y) :
    IsSuperconnectedSpace X ↔ IsSuperconnectedSpace Y :=
  ⟨fun hX ↦ hX.of_continuous_surjective h.continuous h.surjective,
   fun hY ↦ hY.of_continuous_surjective h.symm.continuous h.symm.surjective⟩

/-- If a dense subspace `D` of `X` is superconnected, then `X` is superconnected. -/
theorem IsSuperconnectedSpace.of_dense {D : Set X} (hdense : Dense D)
    (hD : IsSuperconnectedSpace D) : IsSuperconnectedSpace X := by
  intro S hfin hne hS
  let g : Set X → Set D := fun U ↦ ((↑) : D → X) ⁻¹' U
  have hfin' : (g '' S).Finite := hfin.image g
  have hne' : (g '' S).Nonempty := hne.image g
  have hS' : ∀ W ∈ g '' S, IsOpen W ∧ W.Nonempty := by
    rintro _ ⟨U, hU, rfl⟩
    obtain ⟨hUopen, hUne⟩ := hS U hU
    obtain ⟨x, hxU, hxD⟩ := hdense.inter_open_nonempty U hUopen hUne
    exact ⟨hUopen.preimage continuous_subtype_val, ⟨⟨x, hxD⟩, hxU⟩⟩
  obtain ⟨d, hd⟩ := hD _ hfin' hne' hS'
  refine ⟨(d : X), ?_⟩
  simp only [Set.mem_iInter] at hd ⊢
  intro U hU
  have hdU : d ∈ closure (g U) := hd (g U) ⟨U, hU, rfl⟩
  have hcoe : (d : X) ∈ closure (((↑) : D → X) '' (g U)) :=
    image_closure_subset_closure_image continuous_subtype_val ⟨d, hdU, rfl⟩
  exact closure_mono (Set.image_preimage_subset ((↑) : D → X) U) hcoe

/-- Every preirreducible topological space is superconnected. -/
theorem isSuperconnectedSpace_of_preirreducibleSpace [PreirreducibleSpace X] :
    IsSuperconnectedSpace X := by
  classical
  intro S hfin hne hS
  have hsne : hfin.toFinset.Nonempty := by
    obtain ⟨U, hU⟩ := hne
    exact ⟨U, hfin.mem_toFinset.mpr hU⟩
  have hopen_inter : ∀ t : Finset (Set X), t.Nonempty →
      (∀ U ∈ t, IsOpen U ∧ U.Nonempty) → (⋂ U ∈ t, U).Nonempty := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | insert U t hUt ih =>
      intro _ ht
      have hU : IsOpen U ∧ U.Nonempty := ht U (Finset.mem_insert_self U t)
      by_cases hte : t.Nonempty
      · have ht' : ∀ V ∈ t, IsOpen V ∧ V.Nonempty := fun V hV ↦
          ht V (Finset.mem_insert_of_mem hV)
        have hVt : (⋂ V ∈ t, V).Nonempty := ih hte ht'
        have hopen_t : IsOpen (⋂ V ∈ t, V) :=
          isOpen_biInter_finset fun V hV ↦ (ht' V hV).1
        obtain ⟨x, -, hxU, hxt⟩ :=
          PreirreducibleSpace.isPreirreducible_univ U (⋂ V ∈ t, V) hU.1 hopen_t
            (by simpa using hU.2) (by simpa using hVt)
        refine ⟨x, ?_⟩
        simp only [Set.mem_iInter, Finset.mem_insert] at hxt ⊢
        rintro V (rfl | hVt)
        · exact hxU
        · exact hxt V hVt
      · rw [Finset.not_nonempty_iff_eq_empty.mp hte]
        simpa using hU.2
  obtain ⟨x, hx⟩ := hopen_inter hfin.toFinset hsne fun U hU ↦ hS U (hfin.mem_toFinset.mp hU)
  refine ⟨x, ?_⟩
  simp only [Set.mem_iInter] at hx ⊢
  intro U hU
  exact subset_closure (hx U (hfin.mem_toFinset.mpr hU))

/-- Every irreducible (hyperconnected) topological space is superconnected. -/
theorem isSuperconnectedSpace_of_irreducibleSpace [IrreducibleSpace X] :
    IsSuperconnectedSpace X :=
  isSuperconnectedSpace_of_preirreducibleSpace

/-- Every indiscrete topological space is superconnected. -/
theorem isSuperconnectedSpace_of_indiscreteTopology [IndiscreteTopology X] :
    IsSuperconnectedSpace X :=
  isSuperconnectedSpace_of_preirreducibleSpace

/-- Any type endowed with the indiscrete topology `⊤` is superconnected. -/
theorem isSuperconnectedSpace_top (X : Type*) : @IsSuperconnectedSpace X ⊤ :=
  @isSuperconnectedSpace_of_indiscreteTopology X ⊤ inferInstance

/-- The cofinite topology on any infinite type is superconnected. -/
theorem isSuperconnectedSpace_cofinite (X : Type*) [Infinite X] :
    IsSuperconnectedSpace (CofiniteTopology X) :=
  isSuperconnectedSpace_of_irreducibleSpace

end SuperconnectedProperties

section SuperconnectingFilters

/-- The *superconnecting filter* of a topological space `X`, generated by the closures of all
nonempty open subsets of `X`. -/
def superconnectingFilter (X : Type*) [TopologicalSpace X] : Filter X :=
  ⨅ (U : Set X) (_ : IsOpen U) (_ : U.Nonempty), Filter.principal (closure U)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
lemma superconnectingFilter_def :
    superconnectingFilter X =
      ⨅ (U : Set X) (_ : IsOpen U) (_ : U.Nonempty), Filter.principal (closure U) := rfl

/-- Unconditional membership characterization for `superconnectingFilter X` (allowing an empty
indexing family `S`). -/
theorem mem_superconnectingFilter_iff' {s : Set X} :
    s ∈ superconnectingFilter X ↔
      ∃ S : Set (Set X), S.Finite ∧ (∀ U ∈ S, IsOpen U ∧ U.Nonempty) ∧
        (⋂ U ∈ S, closure U) ⊆ s := by
  have h : superconnectingFilter X =
      ⨅ (U : Set X) (_ : IsOpen U ∧ U.Nonempty), Filter.principal (closure U) := by
    simp only [superconnectingFilter, iInf_and]
  rw [h, Filter.mem_biInf_principal]

/-- On a nonempty space `X`, a set `s` belongs to `superconnectingFilter X` if and only if it
contains the intersection of closures of a nonempty finite family of nonempty open subsets. -/
theorem mem_superconnectingFilter_iff [Nonempty X] {s : Set X} :
    s ∈ superconnectingFilter X ↔
      ∃ S : Set (Set X), S.Finite ∧ S.Nonempty ∧ (∀ U ∈ S, IsOpen U ∧ U.Nonempty) ∧
        (⋂ U ∈ S, closure U) ⊆ s := by
  rw [mem_superconnectingFilter_iff']
  constructor
  · rintro ⟨S, hfin, hS, hsub⟩
    by_cases hne : S.Nonempty
    · exact ⟨S, hfin, hne, hS, hsub⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      refine ⟨{Set.univ}, Set.finite_singleton _, Set.singleton_nonempty _, ?_, ?_⟩
      · rintro _ rfl
        exact ⟨isOpen_univ, Set.univ_nonempty⟩
      · simpa using hsub
  · rintro ⟨S, hfin, _, hS, hsub⟩
    exact ⟨S, hfin, hS, hsub⟩

/-- The closure of every nonempty open subset belongs to `superconnectingFilter X`. -/
theorem closure_mem_superconnectingFilter {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    closure U ∈ superconnectingFilter X :=
  Filter.mem_iInf_of_mem U <| Filter.mem_iInf_of_mem hU <|
    Filter.mem_iInf_of_mem hne <| Filter.mem_principal_self _

/-- A nonempty topological space is superconnected if and only if its superconnecting filter is
proper (`NeBot`). -/
theorem isSuperconnectedSpace_iff_neBot_superconnectingFilter [Nonempty X] :
    IsSuperconnectedSpace X ↔ (superconnectingFilter X).NeBot := by
  rw [Filter.neBot_iff, ne_eq, ← Filter.empty_mem_iff_bot, mem_superconnectingFilter_iff,
    isSuperconnectedSpace_iff]
  push Not
  simp only [Set.subset_empty_iff, Set.nonempty_iff_ne_empty]

/-- In a nonempty superconnected space, the superconnecting filter is `NeBot`. -/
theorem IsSuperconnectedSpace.neBot_superconnectingFilter [Nonempty X]
    (hX : IsSuperconnectedSpace X) : (superconnectingFilter X).NeBot :=
  isSuperconnectedSpace_iff_neBot_superconnectingFilter.mp hX

/-- Pushing forward the superconnecting filter along a homeomorphism `h : X ≃ₜ Y` yields the
superconnecting filter of `Y`. -/
theorem map_superconnectingFilter_homeomorph (h : X ≃ₜ Y) :
    Filter.map h (superconnectingFilter X) = superconnectingFilter Y := by
  have hmap : Filter.map (h : X → Y) (superconnectingFilter X) =
      Filter.comap (h.symm : Y → X) (superconnectingFilter X) :=
    (Filter.comap_equiv_symm h.toEquiv (superconnectingFilter X)).symm
  rw [hmap, superconnectingFilter, superconnectingFilter]
  simp only [Filter.comap_iInf, Filter.comap_principal]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun V ↦ le_iInf fun hV ↦ le_iInf fun hVne ↦ ?_
    refine iInf_le_of_le (h ⁻¹' V) <| iInf_le_of_le (hV.preimage h.continuous) <|
      iInf_le_of_le (hVne.preimage h.surjective) ?_
    rw [h.symm.preimage_closure]
    have hpre : h.symm ⁻¹' (h ⁻¹' V) = V := by
      ext y
      simp
    rw [hpre]
  · refine le_iInf fun U ↦ le_iInf fun hU ↦ le_iInf fun hUne ↦ ?_
    refine iInf_le_of_le (h.symm ⁻¹' U) <| iInf_le_of_le (hU.preimage h.symm.continuous) <|
      iInf_le_of_le (hUne.preimage h.symm.surjective) ?_
    rw [← h.symm.preimage_closure]

/-- The *finite-subset superconnecting subfilter* associated with a finite subset `E : Finset X`,
defined canonically as `⨅ x ∈ E, (𝓝 x).lift' closure`. -/
def superconnectingSubfilter (E : Finset X) : Filter X :=
  ⨅ x ∈ E, (𝓝 x).lift' closure

lemma superconnectingSubfilter_def (E : Finset X) :
    superconnectingSubfilter E = ⨅ x ∈ E, (𝓝 x).lift' closure := rfl

@[simp]
theorem superconnectingSubfilter_empty :
    superconnectingSubfilter (∅ : Finset X) = ⊤ := by
  simp [superconnectingSubfilter]

@[simp]
theorem superconnectingSubfilter_singleton (x : X) :
    superconnectingSubfilter ({x} : Finset X) = (𝓝 x).lift' closure := by
  simp [superconnectingSubfilter]

private lemma mem_nhds_lift'_closure_iff {x : X} {s : Set X} :
    s ∈ (𝓝 x).lift' closure ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ s := by
  rw [Filter.mem_lift'_sets (monotone_closure X)]
  constructor
  · rintro ⟨t, ht, hts⟩
    obtain ⟨U, hUt, hUopen, hxU⟩ := mem_nhds_iff.mp ht
    exact ⟨U, hUopen, hxU, (closure_mono hUt).trans hts⟩
  · rintro ⟨U, hUopen, hxU, hUs⟩
    exact ⟨U, hUopen.mem_nhds hxU, hUs⟩

/-- A set `s` belongs to `superconnectingSubfilter E` if and only if there is an open neighborhood
`U x` of each `x ∈ E` such that `⋂ x ∈ E, closure (U x) ⊆ s`. -/
theorem mem_superconnectingSubfilter_iff {E : Finset X} {s : Set X} :
    s ∈ superconnectingSubfilter E ↔
      ∃ U : X → Set X, (∀ x ∈ E, IsOpen (U x) ∧ x ∈ U x) ∧ (⋂ x ∈ E, closure (U x)) ⊆ s := by
  classical
  rw [superconnectingSubfilter, Filter.mem_iInf_finset]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hchoose : ∀ x : X, ∃ U : Set X,
        x ∈ E → IsOpen U ∧ x ∈ U ∧ closure U ⊆ p x := by
      intro x
      by_cases hx : x ∈ E
      · obtain ⟨U, hUopen, hxU, hUp⟩ := mem_nhds_lift'_closure_iff.mp (hp x hx)
        exact ⟨U, fun _ ↦ ⟨hUopen, hxU, hUp⟩⟩
      · exact ⟨Set.univ, fun h ↦ (hx h).elim⟩
    choose U hU using hchoose
    refine ⟨U, fun x hx ↦ ⟨(hU x hx).1, (hU x hx).2.1⟩, ?_⟩
    exact Set.iInter₂_mono fun x hx ↦ (hU x hx).2.2
  · rintro ⟨U, hU, hsub⟩
    refine ⟨fun x ↦ s ∪ closure (U x), fun x hx ↦ ?_, ?_⟩
    · exact Filter.mem_of_superset
        (mem_nhds_lift'_closure_iff.mpr ⟨U x, (hU x hx).1, (hU x hx).2, Subset.rfl⟩)
        Set.subset_union_right
    · ext y
      simp only [Set.mem_iInter, Set.mem_union]
      constructor
      · intro hy _ _; exact Or.inl hy
      · intro hy
        by_cases hys : y ∈ s
        · exact hys
        · refine hsub ?_
          simp only [Set.mem_iInter]
          intro x hx
          exact (hy x hx).resolve_left hys

/-- Membership characterization of `superconnectingSubfilter {x}` for a singleton. -/
theorem mem_superconnectingSubfilter_singleton_iff {x : X} {s : Set X} :
    s ∈ superconnectingSubfilter ({x} : Finset X) ↔
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ closure U ⊆ s := by
  rw [superconnectingSubfilter_singleton, mem_nhds_lift'_closure_iff]

/-- For any choice of open neighborhoods `U x` of `x ∈ E`, the intersection
`⋂ x ∈ E, closure (U x)` belongs to `superconnectingSubfilter E`. -/
theorem biInter_closure_mem_superconnectingSubfilter {E : Finset X} {U : X → Set X}
    (hU : ∀ x ∈ E, IsOpen (U x) ∧ x ∈ U x) :
    (⋂ x ∈ E, closure (U x)) ∈ superconnectingSubfilter E :=
  mem_superconnectingSubfilter_iff.mpr ⟨U, hU, Subset.rfl⟩

/-- Larger finite subsets yield finer (smaller in `Filter X`) superconnecting subfilters. -/
theorem superconnectingSubfilter_antitone :
    Antitone (superconnectingSubfilter (X := X)) :=
  fun _ _ hEF ↦ biInf_mono hEF

/-- Every finite-subset superconnecting subfilter is coarsened by `superconnectingFilter X`
(i.e. `superconnectingFilter X ≤ superconnectingSubfilter E`). -/
theorem superconnectingFilter_le_superconnectingSubfilter (E : Finset X) :
    superconnectingFilter X ≤ superconnectingSubfilter E := by
  refine le_iInf₂ fun x _ ↦ Filter.le_lift'.mpr fun t ht ↦ ?_
  obtain ⟨U, hUt, hUopen, hxU⟩ := mem_nhds_iff.mp ht
  exact Filter.mem_of_superset
    (closure_mem_superconnectingFilter hUopen ⟨x, hxU⟩)
    (closure_mono hUt)

/-- In a nonempty superconnected space, every finite-subset superconnecting subfilter is `NeBot`. -/
theorem IsSuperconnectedSpace.neBot_superconnectingSubfilter [Nonempty X]
    (hX : IsSuperconnectedSpace X) (E : Finset X) :
    (superconnectingSubfilter E).NeBot :=
  hX.neBot_superconnectingFilter.mono (superconnectingFilter_le_superconnectingSubfilter E)

private lemma map_nhds_lift'_closure_homeomorph (h : X ≃ₜ Y) (x : X) :
    Filter.map h ((𝓝 x).lift' closure) = (𝓝 (h x)).lift' closure := by
  rw [Filter.map_lift'_eq (monotone_closure X)]
  have hcomp : (Set.image h ∘ closure) = (closure ∘ Set.image h) := by
    funext s
    exact h.image_closure s
  rw [hcomp, ← Filter.map_lift'_eq2 (monotone_closure Y), h.map_nhds_eq x]

/-- Pushing forward `superconnectingSubfilter E` along a homeomorphism `h : X ≃ₜ Y` yields
`superconnectingSubfilter (E.image h)`. -/
theorem map_superconnectingSubfilter_homeomorph (h : X ≃ₜ Y) (E : Finset X) [DecidableEq Y] :
    Filter.map h (superconnectingSubfilter E) = superconnectingSubfilter (E.image h) := by
  have hmap : ∀ f : Filter X, Filter.map (h : X → Y) f = Filter.comap (h.symm : Y → X) f :=
    fun f ↦ (Filter.comap_equiv_symm h.toEquiv f).symm
  rw [hmap, superconnectingSubfilter, superconnectingSubfilter]
  simp only [Filter.comap_iInf]
  simp only [← hmap, map_nhds_lift'_closure_homeomorph]
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact iInf₂_le x hx
  · refine le_iInf₂ fun x hx ↦ ?_
    exact iInf₂_le (h x) (Finset.mem_image_of_mem h hx)

end SuperconnectingFilters

section SuperconnectingPoset

/-- The carrier set of the superconnecting poset of `X` inside `(Filter X)ᵒᵈ`, consisting of the
finite-subset superconnecting subfilters together with the superconnecting filter. -/
def superconnectingPosetCarrier (X : Type*) [TopologicalSpace X] : Set (Filter X)ᵒᵈ :=
  (Set.range fun E : Finset X ↦ OrderDual.toDual (superconnectingSubfilter E)) ∪
    {OrderDual.toDual (superconnectingFilter X)}

/-- The *superconnecting poset* of a topological space `X`, inheriting its partial order from
`(Filter X)ᵒᵈ` (so `a ≤ b` means set inclusion of filter sets `a.toFilter.sets ⊆ b.toFilter.sets`,
equivalently `b.toFilter ≤ a.toFilter`). -/
abbrev SuperconnectingPoset (X : Type*) [TopologicalSpace X] : Type _ :=
  superconnectingPosetCarrier X

namespace SuperconnectingPoset

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The underlying `Filter X` of an element of `SuperconnectingPoset X`. -/
def toFilter (p : SuperconnectingPoset X) : Filter X :=
  OrderDual.ofDual p.1

lemma toFilter_def (p : SuperconnectingPoset X) :
    p.toFilter = OrderDual.ofDual p.1 := rfl

/-- Order in `SuperconnectingPoset X` is reverse filter order (`b.toFilter ≤ a.toFilter`). -/
theorem le_iff {a b : SuperconnectingPoset X} :
    a ≤ b ↔ b.toFilter ≤ a.toFilter :=
  Iff.rfl

/-- Order in `SuperconnectingPoset X` is inclusion of filter sets
(`a.toFilter.sets ⊆ b.toFilter.sets`). -/
theorem le_iff_sets_subset {a b : SuperconnectingPoset X} :
    a ≤ b ↔ a.toFilter.sets ⊆ b.toFilter.sets :=
  Filter.le_def

/-- Two elements of `SuperconnectingPoset X` are equal if and only if their underlying filters
coincide. -/
theorem ext_iff {a b : SuperconnectingPoset X} :
    a = b ↔ a.toFilter = b.toFilter := by
  constructor
  · intro h; subst h; rfl
  · intro h
    exact Subtype.ext (OrderDual.ofDual.injective h)

/-- Embed a finite subset `E : Finset X` into `SuperconnectingPoset X` via its finite-subset
superconnecting subfilter `superconnectingSubfilter E`. -/
def ofFinset (E : Finset X) : SuperconnectingPoset X :=
  ⟨OrderDual.toDual (superconnectingSubfilter E), Or.inl ⟨E, rfl⟩⟩

variable (X) in
/-- The top element of `SuperconnectingPoset X`, corresponding to `superconnectingFilter X`. -/
def infty : SuperconnectingPoset X :=
  ⟨OrderDual.toDual (superconnectingFilter X), Or.inr rfl⟩

@[simp]
theorem ofFinset_toFilter (E : Finset X) :
    (ofFinset E).toFilter = superconnectingSubfilter E := rfl

variable (X) in
@[simp]
theorem infty_toFilter :
    (infty X).toFilter = superconnectingFilter X := rfl

/-- Every element of `SuperconnectingPoset X` is either `ofFinset E` for some `E : Finset X` or
`infty X`. -/
theorem eq_ofFinset_or_eq_infty (p : SuperconnectingPoset X) :
    (∃ E : Finset X, p = ofFinset E) ∨ p = infty X := by
  rcases p.2 with ⟨E, hE⟩ | hinf
  · left
    exact ⟨E, ext_iff.mpr (congrArg OrderDual.ofDual hE.symm)⟩
  · right
    exact ext_iff.mpr (congrArg OrderDual.ofDual hinf)

theorem ofFinset_le_ofFinset_iff {E F : Finset X} :
    ofFinset E ≤ ofFinset F ↔ superconnectingSubfilter F ≤ superconnectingSubfilter E :=
  Iff.rfl

/-- `ofFinset` is monotone with respect to finset inclusion. -/
theorem ofFinset_mono : Monotone (ofFinset (X := X)) :=
  fun _ _ hEF ↦ superconnectingSubfilter_antitone hEF

/-- `ofFinset ∅` is the least element of `SuperconnectingPoset X`. -/
theorem ofFinset_empty_le (p : SuperconnectingPoset X) :
    ofFinset (∅ : Finset X) ≤ p := by
  rw [le_iff, ofFinset_toFilter, superconnectingSubfilter_empty]
  exact le_top

/-- `infty X` is the greatest element of `SuperconnectingPoset X`. -/
theorem le_infty (p : SuperconnectingPoset X) : p ≤ infty X := by
  rcases eq_ofFinset_or_eq_infty p with ⟨E, rfl⟩ | rfl
  · exact superconnectingFilter_le_superconnectingSubfilter E
  · exact le_rfl

/-- A homeomorphism `h : X ≃ₜ Y` induces an order isomorphism between the superconnecting posets
of `X` and `Y`, acting on underlying filters by pushforward `Filter.map h`. -/
def orderIsoOfHomeomorph (h : X ≃ₜ Y) :
    SuperconnectingPoset X ≃o SuperconnectingPoset Y where
  toFun p := ⟨OrderDual.toDual (Filter.map h p.toFilter), by
    classical
    rcases eq_ofFinset_or_eq_infty p with ⟨E, rfl⟩ | rfl
    · exact Or.inl ⟨E.image h, congrArg OrderDual.toDual
        (map_superconnectingSubfilter_homeomorph h E).symm⟩
    · exact Or.inr (congrArg OrderDual.toDual (map_superconnectingFilter_homeomorph h))⟩
  invFun q := ⟨OrderDual.toDual (Filter.map h.symm q.toFilter), by
    classical
    rcases eq_ofFinset_or_eq_infty q with ⟨E, rfl⟩ | rfl
    · exact Or.inl ⟨E.image h.symm, congrArg OrderDual.toDual
        (map_superconnectingSubfilter_homeomorph h.symm E).symm⟩
    · exact Or.inr (congrArg OrderDual.toDual (map_superconnectingFilter_homeomorph h.symm))⟩
  left_inv p := by
    rw [ext_iff]
    change Filter.map h.symm (Filter.map h p.toFilter) = p.toFilter
    rw [Filter.map_map]
    have hcomp : (h.symm : Y → X) ∘ (h : X → Y) = id := funext h.symm_apply_apply
    rw [hcomp, Filter.map_id]
  right_inv q := by
    rw [ext_iff]
    change Filter.map h (Filter.map h.symm q.toFilter) = q.toFilter
    rw [Filter.map_map]
    have hcomp : (h : X → Y) ∘ (h.symm : Y → X) = id := funext h.apply_symm_apply
    rw [hcomp, Filter.map_id]
  map_rel_iff' {a b} := by
    change Filter.map h b.toFilter ≤ Filter.map h a.toFilter ↔ b.toFilter ≤ a.toFilter
    exact Filter.map_le_map_iff h.injective

@[simp]
theorem orderIsoOfHomeomorph_toFilter (h : X ≃ₜ Y) (p : SuperconnectingPoset X) :
    (orderIsoOfHomeomorph h p).toFilter = Filter.map h p.toFilter := rfl

/-- On underlying families of sets, `orderIsoOfHomeomorph h` acts by direct image
`A ↦ h '' A`. -/
theorem orderIsoOfHomeomorph_sets (h : X ≃ₜ Y) (p : SuperconnectingPoset X) :
    (orderIsoOfHomeomorph h p).toFilter.sets = (Set.image h) '' p.toFilter.sets := by
  ext s
  simp only [orderIsoOfHomeomorph_toFilter, Filter.mem_sets, Filter.mem_map, Set.mem_image]
  constructor
  · intro hs
    exact ⟨h ⁻¹' s, hs, Set.image_preimage_eq s h.surjective⟩
  · rintro ⟨A, hA, rfl⟩
    rwa [Set.preimage_image_eq A h.injective]

@[simp]
theorem orderIsoOfHomeomorph_ofFinset (h : X ≃ₜ Y) (E : Finset X) [DecidableEq Y] :
    orderIsoOfHomeomorph h (ofFinset E) = ofFinset (E.image h) :=
  ext_iff.mpr (map_superconnectingSubfilter_homeomorph h E)

@[simp]
theorem orderIsoOfHomeomorph_infty (h : X ≃ₜ Y) :
    orderIsoOfHomeomorph h (infty X) = infty Y :=
  ext_iff.mpr (map_superconnectingFilter_homeomorph h)

variable (X) in
@[simp]
theorem orderIsoOfHomeomorph_refl :
    orderIsoOfHomeomorph (Homeomorph.refl X) = OrderIso.refl (SuperconnectingPoset X) :=
  OrderIso.ext <| funext fun _ ↦ ext_iff.mpr Filter.map_id

theorem orderIsoOfHomeomorph_trans (h₁ : X ≃ₜ Y) (h₂ : Y ≃ₜ Z) :
    orderIsoOfHomeomorph (h₁.trans h₂) =
      (orderIsoOfHomeomorph h₁).trans (orderIsoOfHomeomorph h₂) :=
  OrderIso.ext <| funext fun _ ↦ ext_iff.mpr Filter.map_map.symm

@[simp]
theorem orderIsoOfHomeomorph_symm (h : X ≃ₜ Y) :
    (orderIsoOfHomeomorph h).symm = orderIsoOfHomeomorph h.symm :=
  OrderIso.ext <| funext fun _ ↦ ext_iff.mpr rfl

end SuperconnectingPoset

end SuperconnectingPoset

section Witnesses

/-- The indiscrete topology on `Bool` is superconnected. -/
theorem isSuperconnectedSpace_top_bool : @IsSuperconnectedSpace Bool ⊤ :=
  isSuperconnectedSpace_top Bool

/-- The cofinite topology on `ℕ` is superconnected. -/
theorem isSuperconnectedSpace_cofinite_nat : IsSuperconnectedSpace (CofiniteTopology ℕ) :=
  isSuperconnectedSpace_cofinite ℕ

/-- The discrete two-point space `Bool` is not superconnected. -/
theorem not_isSuperconnectedSpace_bool : ¬ IsSuperconnectedSpace Bool := by
  intro h
  have hpre : PreconnectedSpace Bool := h.preconnectedSpace
  have hdisj : (Set.univ ∩ ({true} ∩ {false} : Set Bool)).Nonempty :=
    hpre.isPreconnected_univ {true} {false} (isOpen_discrete _) (isOpen_discrete _)
      (fun b _ ↦ by cases b <;> simp)
      ⟨true, Set.mem_univ _, rfl⟩ ⟨false, Set.mem_univ _, rfl⟩
  obtain ⟨b, -, h1, h2⟩ := hdisj
  simp only [Set.mem_singleton_iff] at h1 h2
  exact Bool.noConfusion (h1.symm.trans h2)

/-- The real line `ℝ` with its standard topology is not superconnected (despite being connected). -/
theorem not_isSuperconnectedSpace_real : ¬ IsSuperconnectedSpace ℝ := by
  intro h
  have hS : ∀ U ∈ ({Set.Iio (0 : ℝ), Set.Ioi (1 : ℝ)} : Set (Set ℝ)), IsOpen U ∧ U.Nonempty := by
    rintro U (rfl | rfl)
    · exact ⟨isOpen_Iio, ⟨-1, by norm_num⟩⟩
    · exact ⟨isOpen_Ioi, ⟨2, by norm_num⟩⟩
  obtain ⟨x, hx⟩ := h _ ((Set.finite_singleton _).insert _) (Set.insert_nonempty _ _) hS
  simp only [Set.mem_iInter] at hx
  have hx0 : x ∈ closure (Set.Iio (0 : ℝ)) := hx _ (Set.mem_insert _ _)
  have hx1 : x ∈ closure (Set.Ioi (1 : ℝ)) := hx _ (Set.mem_insert_of_mem _ rfl)
  have hle : x ≤ 0 :=
    isClosed_Iic.closure_subset_iff.mpr (fun _ hy ↦ le_of_lt hy) hx0
  have hge : 1 ≤ x :=
    isClosed_Ici.closure_subset_iff.mpr (fun _ hy ↦ le_of_lt hy) hx1
  linarith

/-- Non-vacuity witness: there exists a nontrivial superconnected topological space. -/
theorem exists_nontrivial_isSuperconnectedSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), Nontrivial X ∧ IsSuperconnectedSpace X :=
  ⟨CofiniteTopology ℕ, inferInstance,
    ⟨CofiniteTopology.of 0, CofiniteTopology.of 1, by simp⟩,
    isSuperconnectedSpace_cofinite_nat⟩

/-- Non-tautology witness: there exists a nontrivial connected space that is not superconnected. -/
theorem exists_nontrivial_not_isSuperconnectedSpace :
    ∃ (X : Type) (_ : TopologicalSpace X),
      Nontrivial X ∧ ConnectedSpace X ∧ ¬ IsSuperconnectedSpace X :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, not_isSuperconnectedSpace_real⟩

@[instance_reducible]
private def excludedOneTopology : TopologicalSpace (Fin 3) where
  IsOpen s := (1 : Fin 3) ∉ s ∨ s = Set.univ
  isOpen_univ := Or.inr rfl
  isOpen_inter s t hs ht := by
    rcases hs with hs | rfl
    · exact Or.inl fun h ↦ hs h.1
    · rcases ht with ht | rfl
      · exact Or.inl fun h ↦ ht h.2
      · exact Or.inr (Set.univ_inter _)
  isOpen_sUnion S hS := by
    by_cases h : ∃ s ∈ S, s = Set.univ
    · obtain ⟨s, hs, rfl⟩ := h
      exact Or.inr (Set.eq_univ_of_subset (Set.subset_sUnion_of_mem hs) rfl)
    · push Not at h
      exact Or.inl fun ⟨s, hs, h1s⟩ ↦ (hS s hs).resolve_right (h s hs) h1s

private lemma excludedOne_mem_closure {U : Set (Fin 3)} (hU : U.Nonempty) :
    (1 : Fin 3) ∈ @closure (Fin 3) excludedOneTopology U := by
  let _ : TopologicalSpace (Fin 3) := excludedOneTopology
  rw [mem_closure_iff]
  intro V hV h1V
  have hVuniv : V = Set.univ := hV.resolve_left (not_not.mpr h1V)
  subst hVuniv
  simpa using hU

private lemma excludedOne_closure_singleton (a : Fin 3) :
    @closure (Fin 3) excludedOneTopology {a} = {a, (1 : Fin 3)} := by
  let _ : TopologicalSpace (Fin 3) := excludedOneTopology
  refine Subset.antisymm ?_ ?_
  · have hclosed : IsClosed ({a, (1 : Fin 3)} : Set (Fin 3)) := by
      rw [← isOpen_compl_iff]
      exact Or.inl fun h ↦ h (Or.inr rfl)
    exact hclosed.closure_subset_iff.mpr (fun _ hx ↦ Or.inl hx)
  · rintro x (rfl | rfl)
    · exact subset_closure rfl
    · exact excludedOne_mem_closure (Set.singleton_nonempty a)

/-- Strict separation and nontrivial poset witness: the excluded-point topology on `Fin 3` is a
nontrivial superconnected space that is not preirreducible (hence not irreducible) and whose
superconnecting poset contains a strict three-element chain
`ofFinset ∅ < ofFinset {0} < infty`. -/
theorem exists_nontrivial_isSuperconnectedSpace_strict_poset_chain :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @IsSuperconnectedSpace X t ∧ ¬ @PreirreducibleSpace X t ∧
        ∃ E : Finset X,
          @LT.lt (@SuperconnectingPoset X t) _
            (@SuperconnectingPoset.ofFinset X t ∅) (@SuperconnectingPoset.ofFinset X t E) ∧
          @LT.lt (@SuperconnectingPoset X t) _
            (@SuperconnectingPoset.ofFinset X t E) (@SuperconnectingPoset.infty X t) := by
  let _ : TopologicalSpace (Fin 3) := excludedOneTopology
  refine ⟨Fin 3, excludedOneTopology, inferInstance, ?_, ?_, {(0 : Fin 3)}, ?_, ?_⟩
  · intro S _ _ hS
    refine ⟨1, ?_⟩
    simp only [Set.mem_iInter]
    intro U hU
    exact excludedOne_mem_closure (hS U hU).2
  · intro hpre
    have h0 : IsOpen ({(0 : Fin 3)} : Set (Fin 3)) := Or.inl (by decide)
    have h2 : IsOpen ({(2 : Fin 3)} : Set (Fin 3)) := Or.inl (by decide)
    obtain ⟨x, -, hx0, hx2⟩ :=
      hpre.isPreirreducible_univ {(0 : Fin 3)} {(2 : Fin 3)} h0 h2
        ⟨0, Set.mem_univ _, rfl⟩ ⟨2, Set.mem_univ _, rfl⟩
    simp only [Set.mem_singleton_iff] at hx0 hx2
    exact absurd (hx0.symm.trans hx2) (by decide)
  · refine lt_of_le_of_ne (SuperconnectingPoset.ofFinset_empty_le _) ?_
    intro heq
    have hmem : ({(0 : Fin 3), 1} : Set (Fin 3)) ∈
        superconnectingSubfilter ({(0 : Fin 3)} : Finset (Fin 3)) := by
      rw [mem_superconnectingSubfilter_singleton_iff]
      exact ⟨{0}, Or.inl (by decide), rfl, (excludedOne_closure_singleton 0).subset⟩
    have hfilt : superconnectingSubfilter (∅ : Finset (Fin 3)) =
        superconnectingSubfilter ({(0 : Fin 3)} : Finset (Fin 3)) :=
      SuperconnectingPoset.ext_iff.mp heq
    rw [← hfilt, superconnectingSubfilter_empty, Filter.mem_top] at hmem
    have h2 : (2 : Fin 3) ∈ ({(0 : Fin 3), 1} : Set (Fin 3)) := hmem.symm ▸ Set.mem_univ 2
    exact absurd h2 (by decide)
  · refine lt_of_le_of_ne (SuperconnectingPoset.le_infty _) ?_
    intro heq
    have hmem : ({(2 : Fin 3), 1} : Set (Fin 3)) ∈ superconnectingFilter (Fin 3) := by
      rw [← excludedOne_closure_singleton 2]
      exact closure_mem_superconnectingFilter (Or.inl (by decide)) (Set.singleton_nonempty 2)
    have hfilt : superconnectingSubfilter ({(0 : Fin 3)} : Finset (Fin 3)) =
        superconnectingFilter (Fin 3) :=
      SuperconnectingPoset.ext_iff.mp heq
    rw [← hfilt, mem_superconnectingSubfilter_singleton_iff] at hmem
    obtain ⟨U, _, h0U, hUsub⟩ := hmem
    have h0mem : (0 : Fin 3) ∈ ({(2 : Fin 3), 1} : Set (Fin 3)) :=
      hUsub (subset_closure h0U)
    exact absurd h0mem (by decide)

end Witnesses

end TopologicalSpace
