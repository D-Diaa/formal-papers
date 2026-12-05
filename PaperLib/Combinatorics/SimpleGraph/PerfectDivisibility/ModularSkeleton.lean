module

public import PaperLib.Combinatorics.GraphMinor.ObstructionSet
public import PaperLib.Combinatorics.SimpleGraph.BorodinKostochka

import PaperLib.Combinatorics.SimpleGraph.CliqueCover
import PaperLib.Combinatorics.SimpleGraph.GallaiTree

/-!
# Homogeneous Sets, Gallai's Modular Skeleton, and Critical Clique Skeletons

This module develops homogeneous sets, strong and maximal graph modules, Gallai's modular partition
theorem and prime skeleton for connected co-connected finite graphs, clique blowups, the critical
clique skeleton of a vertex-critical graph, the hereditary critical vertex-bound reduction to prime
skeletons, and the finiteness equivalence for `SimpleGraph.finGraphIsoClass`:

1. **Homogeneous sets**: `PaperLib.SimpleGraph.IsHomogeneousSet`, complement/isomorphism
   invariance, `Set.ncard` characterization, equivalence of `SimpleGraph.IsPrimeGraph` with absence
   of homogeneous sets, and existence of homogeneous sets in disconnected or co-disconnected graphs
   on at least `3` vertices.
2. **Strong modules, maximal modules, and Gallai's modular partition theorem (1967)**:
   `PaperLib.SimpleGraph.IsStrongModule`, `PaperLib.SimpleGraph.IsMaximalModule`, strongness and
   disjointness of maximal modules in connected co-connected graphs,
   `PaperLib.SimpleGraph.maximalModulePart`, `PaperLib.SimpleGraph.skeleton`, embeddings
   `PaperLib.SimpleGraph.skeleton G ↪g G`, and `PaperLib.SimpleGraph.isPrimeGraph_skeleton`.
3. **Clique blowups, critical clique skeletons, and `SimpleGraph.finGraphIsoClass` finiteness**:
   `PaperLib.SimpleGraph.cliqueBlowup`, `PaperLib.SimpleGraph.IsCliqueBlowup`, `⊥`-freeness
   preservation, criticality of induced modules, `PaperLib.SimpleGraph.cliqueSkeleton` and its
   criticality,
   `PaperLib.SimpleGraph.exists_natCard_le_of_isVertexCritical_of_isPrimeGraph_isCliqueBlowup`,
   `PaperLib.SimpleGraph.finite_finGraphIsoClass_iff_exists_natCard_le`, and benchmark witnesses.

## Main declarations

* `PaperLib.SimpleGraph.IsHomogeneousSet`,
  `PaperLib.SimpleGraph.isPrimeGraph_iff_not_exists_isHomogeneousSet`,
  `PaperLib.SimpleGraph.exists_isHomogeneousSet_of_not_connected`,
  `PaperLib.SimpleGraph.exists_isHomogeneousSet_of_not_connected_compl`
* `PaperLib.SimpleGraph.IsStrongModule`, `PaperLib.SimpleGraph.IsMaximalModule`,
  `PaperLib.SimpleGraph.IsMaximalModule.isStrongModule_of_connected_of_connected_compl`,
  `PaperLib.SimpleGraph.MaximalModuleSubtype`, `PaperLib.SimpleGraph.maximalModulePart`,
  `PaperLib.SimpleGraph.isModularPartition_maximalModulePart`, `PaperLib.SimpleGraph.skeleton`,
  `PaperLib.SimpleGraph.skeletonEmbedding`, `PaperLib.SimpleGraph.isPrimeGraph_skeleton`
* `PaperLib.SimpleGraph.cliqueBlowup`, `PaperLib.SimpleGraph.IsCliqueBlowup`,
  `PaperLib.SimpleGraph.IsInducedSubgraphFree.cliqueBlowup_bot`,
  `PaperLib.SimpleGraph.IsCliqueBlowup.isInducedSubgraphFree_bot`,
  `PaperLib.SimpleGraph.cliqueSkeleton`,
  `PaperLib.SimpleGraph.IsVertexCritical.induce_of_isModule`,
  `PaperLib.SimpleGraph.IsVertexCritical.cliqueSkeleton`,
  `PaperLib.SimpleGraph.isCliqueBlowup_skeleton_cliqueSkeleton`,
  `PaperLib.SimpleGraph.exists_natCard_le_of_isVertexCritical_of_isPrimeGraph_isCliqueBlowup`,
  `PaperLib.SimpleGraph.finite_finGraphIsoClass_iff_exists_natCard_le`

## References

- T. Gallai, *Transitiv orientierbare Graphen*, Acta Mathematica Academiae Scientiarum Hungaricae
  **18** (1967), 25–66.
-/

public section

open SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Homogeneous Sets and Connectivity of Prime Graphs -/

section HomogeneousSets

variable {V W : Type*}

/-- A vertex subset `H : Set V` is a **homogeneous set** of `G : SimpleGraph V` if `H` is a proper
nontrivial module (`G.IsModule H`, `H.Nontrivial`, and `H ≠ Set.univ`). -/
@[expose] def IsHomogeneousSet (G : SimpleGraph V) (H : Set V) : Prop :=
  G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ

/-- Definitional expansion of `PaperLib.SimpleGraph.IsHomogeneousSet`. -/
theorem isHomogeneousSet_def (G : SimpleGraph V) (H : Set V) :
    IsHomogeneousSet G H = (G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsHomogeneousSet`. -/
@[grind =] theorem isHomogeneousSet_iff {G : SimpleGraph V} {H : Set V} :
    IsHomogeneousSet G H ↔ G.IsModule H ∧ H.Nontrivial ∧ H ≠ Set.univ := Iff.rfl

/-- A vertex subset is a homogeneous set of `Gᶜ` if and only if it is a homogeneous set of `G`. -/
theorem isHomogeneousSet_compl {G : SimpleGraph V} {H : Set V} :
    IsHomogeneousSet Gᶜ H ↔ IsHomogeneousSet G H := by
  simp only [isHomogeneousSet_iff, isModule_compl]

/-- Graph isomorphisms preserve and reflect homogeneous sets under direct image. -/
theorem Iso.isHomogeneousSet_image_iff {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {H : Set V} : IsHomogeneousSet G' (e '' H) ↔ IsHomogeneousSet G H := by
  rw [isHomogeneousSet_iff, isHomogeneousSet_iff, e.isModule_image_iff]
  refine and_congr_right fun _ ↦ and_congr
    ⟨fun ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, hne⟩ ↦ ⟨u, hu, v, hv, fun h ↦ hne (congrArg e h)⟩,
      fun ⟨u, hu, v, hv, hne⟩ ↦ ⟨e u, ⟨u, hu, rfl⟩, e v, ⟨v, hv, rfl⟩, e.injective.ne hne⟩⟩
    (not_congr ?_)
  rw [← e.surjective.range_eq, ← Set.image_univ, Set.image_eq_image e.injective]

/-- On a finite vertex type `V`, `H` is a homogeneous set of `G` if and only if `H` is a module of
`G` with `1 < H.ncard` and `H.ncard < Nat.card V`. -/
theorem isHomogeneousSet_iff_ncard [Finite V] {G : SimpleGraph V} {H : Set V} :
    IsHomogeneousSet G H ↔ G.IsModule H ∧ 1 < H.ncard ∧ H.ncard < Nat.card V := by
  rw [isHomogeneousSet_iff, ← Set.one_lt_ncard_iff_nontrivial]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [← Set.ncard_univ V]
  exact ⟨fun hne ↦ lt_of_le_of_ne (Set.ncard_le_ncard (Set.subset_univ H) Set.univ.toFinite)
    fun heq ↦ hne (Set.eq_of_subset_of_ncard_le (Set.subset_univ H) heq.ge Set.univ.toFinite),
    fun hlt heq ↦ hlt.ne (congrArg Set.ncard heq)⟩

/-- A simple graph `G` is prime if and only if it has no homogeneous set. -/
theorem isPrimeGraph_iff_not_exists_isHomogeneousSet {G : SimpleGraph V} :
    G.IsPrimeGraph ↔ ¬ ∃ H, IsHomogeneousSet G H := by
  rw [← not_iff_not, not_not, not_isPrimeGraph_iff]
  exact exists_congr fun H ↦ by
    rw [isHomogeneousSet_iff, and_congr_right_iff]; exact fun _ ↦ and_comm

private lemma isModule_compl_connectedComponent_supp {G : SimpleGraph V}
    (c : G.ConnectedComponent) : G.IsModule c.suppᶜ := by
  rw [isModule_iff]; intro x hx u v hu hv
  have hxc : x ∈ c.supp := by_contra fun h ↦ hx h
  simp only [show ¬ G.Adj x u from fun h ↦ hu (c.mem_supp_of_adj_mem_supp hxc h),
    show ¬ G.Adj x v from fun h ↦ hv (c.mem_supp_of_adj_mem_supp hxc h)]

/-- Every disconnected finite graph on at least `3` vertices admits a homogeneous set. -/
theorem exists_isHomogeneousSet_of_not_connected [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hnc : ¬ G.Connected) : ∃ H, IsHomogeneousSet G H := by
  have : Nonempty V := (Nat.card_pos_iff.mp (Nat.lt_of_lt_of_le (by decide : 0 < 3) hcard)).1
  obtain ⟨v₀⟩ := ‹Nonempty V›; let c := G.connectedComponentMk v₀
  have hc_pos : 1 ≤ c.supp.ncard := (Set.ncard_pos c.supp.toFinite).mpr ⟨v₀, rfl⟩
  have hc_univ : c.supp ≠ Set.univ := fun huniv ↦ hnc <| Connected.mk fun u v ↦
    ConnectedComponent.eq.mp ((huniv ▸ Set.mem_univ u : u ∈ c.supp).trans
      (huniv ▸ Set.mem_univ v : v ∈ c.supp).symm)
  have hc_lt : c.supp.ncard < Nat.card V := Set.ncard_univ V ▸
    lt_of_le_of_ne (Set.ncard_le_ncard (Set.subset_univ _) Set.univ.toFinite)
      fun heq ↦ hc_univ (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) heq.ge Set.univ.toFinite)
  have hsum : c.supp.ncard + c.suppᶜ.ncard = Nat.card V := Set.ncard_add_ncard_compl c.supp
  exact if hgt : 1 < c.supp.ncard then
    ⟨c.supp, isHomogeneousSet_iff_ncard.mpr ⟨c.isModule_supp, hgt, hc_lt⟩⟩
  else ⟨c.suppᶜ, isHomogeneousSet_iff_ncard.mpr
    ⟨isModule_compl_connectedComponent_supp c, by omega, by omega⟩⟩

/-- Every finite graph on at least `3` vertices whose complement `Gᶜ` is disconnected admits a
homogeneous set. -/
theorem exists_isHomogeneousSet_of_not_connected_compl [Finite V] {G : SimpleGraph V}
    (hcard : 3 ≤ Nat.card V) (hnc : ¬ Gᶜ.Connected) : ∃ H, IsHomogeneousSet G H :=
  let ⟨H, hH⟩ := exists_isHomogeneousSet_of_not_connected hcard hnc
  ⟨H, isHomogeneousSet_compl.mp hH⟩

end HomogeneousSets

/-! ### 2. Strong Modules, Maximal Modules, and Gallai's Modular Partition Theorem (1967) -/

section GallaiModularPartition

variable {V : Type*}

/-- A subset `M : Set V` is a **strong module** of `G` if `M` is a module of `G` that does not
strictly overlap any module `N` of `G`. -/
@[expose] def IsStrongModule (G : SimpleGraph V) (M : Set V) : Prop :=
  G.IsModule M ∧ ∀ ⦃N : Set V⦄, G.IsModule N → Disjoint M N ∨ M ⊆ N ∨ N ⊆ M

/-- Definitional expansion of `PaperLib.SimpleGraph.IsStrongModule`. -/
theorem isStrongModule_def (G : SimpleGraph V) (M : Set V) :
    IsStrongModule G M =
      (G.IsModule M ∧ ∀ ⦃N : Set V⦄, G.IsModule N → Disjoint M N ∨ M ⊆ N ∨ N ⊆ M) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsStrongModule`. -/
@[grind =] theorem isStrongModule_iff {G : SimpleGraph V} {M : Set V} :
    IsStrongModule G M ↔
      G.IsModule M ∧ ∀ ⦃N : Set V⦄, G.IsModule N → Disjoint M N ∨ M ⊆ N ∨ N ⊆ M := Iff.rfl

/-- A subset is a strong module of `Gᶜ` if and only if it is a strong module of `G`. -/
theorem isStrongModule_compl {G : SimpleGraph V} {M : Set V} :
    IsStrongModule Gᶜ M ↔ IsStrongModule G M := by
  simp only [isStrongModule_iff, isModule_compl]

/-- A subset `M : Set V` is a **maximal module** of `G` if it is maximal under inclusion among
nonempty modules that are proper (`N ≠ Set.univ`) whenever `V` is nontrivial (allowing `Set.univ`
on subsingleton vertex types). -/
@[expose] def IsMaximalModule (G : SimpleGraph V) (M : Set V) : Prop :=
  Maximal (fun N : Set V ↦ N.Nonempty ∧ G.IsModule N ∧ (N ≠ Set.univ ∨ Subsingleton V)) M

/-- Definitional expansion of `PaperLib.SimpleGraph.IsMaximalModule`. -/
theorem isMaximalModule_def (G : SimpleGraph V) (M : Set V) :
    IsMaximalModule G M =
      Maximal (fun N : Set V ↦ N.Nonempty ∧ G.IsModule N ∧ (N ≠ Set.univ ∨ Subsingleton V)) M :=
  rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsMaximalModule`. -/
@[grind =] theorem isMaximalModule_iff {G : SimpleGraph V} {M : Set V} :
    IsMaximalModule G M ↔
      Maximal (fun N : Set V ↦ N.Nonempty ∧ G.IsModule N ∧ (N ≠ Set.univ ∨ Subsingleton V)) M :=
  Iff.rfl

/-- Maximal modules of `Gᶜ` coincide with maximal modules of `G`. -/
@[simp] theorem isMaximalModule_compl {G : SimpleGraph V} {M : Set V} :
    IsMaximalModule Gᶜ M ↔ IsMaximalModule G M := by
  simp only [isMaximalModule_iff, Maximal, isModule_compl]

/-- On a nontrivial vertex type `V`, `M` is a maximal module of `G` if and only if `M` is maximal
among proper modules `N ≠ Set.univ` of `G`. -/
theorem isMaximalModule_iff_of_nontrivial [Nontrivial V] {G : SimpleGraph V} {M : Set V} :
    IsMaximalModule G M ↔ Maximal (fun N : Set V ↦ G.IsModule N ∧ N ≠ Set.univ) M := by
  have hnsub : ¬ Subsingleton V := not_subsingleton V
  rw [isMaximalModule_iff, maximal_subset_iff', maximal_subset_iff']
  refine ⟨fun ⟨⟨hMne, hMmod, hMur⟩, hmax⟩ ↦
    ⟨⟨hMmod, hMur.resolve_right hnsub⟩, fun N ⟨hNmod, hNuniv⟩ hMN ↦
      hmax ⟨hMne.mono hMN, hNmod, Or.inl hNuniv⟩ hMN⟩, fun ⟨⟨hMmod, hMuniv⟩, hmax⟩ ↦ ?_⟩
  have hMne : M.Nonempty := by
    by_contra hMe; rw [Set.not_nonempty_iff_eq_empty] at hMe
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    have hsing_ne : ({u} : Set V) ≠ Set.univ := fun hu ↦
      huv ((Set.mem_singleton_iff.mp (hu ▸ Set.mem_univ v)).symm)
    exact Set.notMem_empty u (hMe ▸ hmax ⟨isModule_singleton G u, hsing_ne⟩
      (hMe ▸ Set.empty_subset {u}) (Set.mem_singleton u))
  exact ⟨⟨hMne, hMmod, Or.inl hMuniv⟩,
    fun N ⟨_, hNmod, hNur⟩ hMN ↦ hmax ⟨hNmod, hNur.resolve_right hnsub⟩ hMN⟩

private lemma not_reachable_of_isAntiCompleteBetween_compl {H : SimpleGraph V} {S : Set V}
    (hanti : H.IsAntiCompleteBetween Sᶜ S) {a b : V} (ha : a ∈ Sᶜ) (hb : b ∈ S) :
    ¬ H.Reachable a b := by
  rintro ⟨p⟩; induction p with
  | nil => exact ha hb
  | @cons _ v _ hadj _ ih =>
    by_cases hv : v ∈ S; · exact isAntiCompleteBetween_iff.mp hanti ha hv hadj
    · exact ih hv hb

/-- **Gallai's Strongness Lemma (1967)**: if `G` and `Gᶜ` are both connected, then every maximal
module of `G` is a strong module of `G`. -/
theorem IsMaximalModule.isStrongModule_of_connected_of_connected_compl {G : SimpleGraph V}
    {M : Set V} (hM : IsMaximalModule G M) (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) :
    IsStrongModule G M := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [isStrongModule_iff]
    have hMuniv : M = Set.univ := Set.eq_univ_of_forall fun v ↦
      let ⟨u, hu⟩ := (isMaximalModule_iff.mp hM).prop.1; hsub.elim u v ▸ hu
    exact ⟨(isMaximalModule_iff.mp hM).prop.2.1, fun N _ ↦ Or.inr (Or.inr (hMuniv ▸ N.subset_univ))⟩
  · have hM' := isMaximalModule_iff_of_nontrivial.mp hM
    refine isStrongModule_iff.mpr ⟨hM'.prop.1, fun N hN ↦ ?_⟩
    by_contra hnot; push Not at hnot; obtain ⟨hndisj, hnMN, hnNM⟩ := hnot
    have hunion_mod : G.IsModule (M ∪ N) :=
      hM'.prop.1.union_of_nonempty_inter hN (Set.not_disjoint_iff_nonempty_inter.mp hndisj)
    by_cases huniv : M ∪ N = Set.univ
    · obtain ⟨a₀, ha₀M, ha₀N⟩ := Set.not_subset.mp hnMN
      obtain ⟨b₀, hb₀N, hb₀M⟩ := Set.not_subset.mp hnNM
      have hNc_sub_M : Nᶜ ⊆ M := fun x hxN ↦
        (Set.eq_univ_iff_forall.mp huniv x).resolve_right hxN
      have hunif : ∀ a ∈ Nᶜ, ∀ y ∈ N, (G.Adj a y ↔ G.Adj a₀ b₀) := fun a haN y hyN ↦
        (hN.adj_iff haN hyN hb₀N).trans (hM'.prop.1.adj_iff_left hb₀M (hNc_sub_M haN) ha₀M)
      by_cases hadj₀ : G.Adj a₀ b₀
      · exact not_reachable_of_isAntiCompleteBetween_compl
          ((isAntiCompleteBetween_iff (G := Gᶜ)).mpr
            fun a ha y hy hc ↦ hc.2 ((hunif a ha y hy).mpr hadj₀)) ha₀N hb₀N (hconn_compl a₀ b₀)
      · exact not_reachable_of_isAntiCompleteBetween_compl
          ((isAntiCompleteBetween_iff (G := G)).mpr
            fun a ha y hy h ↦ hadj₀ ((hunif a ha y hy).mp h)) ha₀N hb₀N (hconn a₀ b₀)
    · exact hnNM (hM'.eq_of_subset ⟨hunion_mod, huniv⟩ Set.subset_union_left ▸
        Set.subset_union_right)

/-- When `G` and `Gᶜ` are connected, distinct maximal modules of `G` are disjoint. -/
theorem IsMaximalModule.disjoint_of_ne {G : SimpleGraph V} {M₁ M₂ : Set V}
    (h₁ : IsMaximalModule G M₁) (h₂ : IsMaximalModule G M₂) (hconn : G.Connected)
    (hconn_compl : Gᶜ.Connected) (hne : M₁ ≠ M₂) : Disjoint M₁ M₂ := by
  have hstr := h₁.isStrongModule_of_connected_of_connected_compl hconn hconn_compl
  rcases (isStrongModule_iff.mp hstr).2 (isMaximalModule_iff.mp h₂).prop.2.1 with hdisj | h12 | h21
  · exact hdisj
  · exact (hne ((isMaximalModule_iff.mp h₁).eq_of_subset (isMaximalModule_iff.mp h₂).prop h12)).elim
  · exact (hne
      ((isMaximalModule_iff.mp h₂).eq_of_subset (isMaximalModule_iff.mp h₁).prop h21).symm).elim

/-- When `G` and `Gᶜ` are connected, two maximal modules sharing a vertex are equal. -/
theorem IsMaximalModule.eq_of_mem {G : SimpleGraph V} {M₁ M₂ : Set V}
    (h₁ : IsMaximalModule G M₁) (h₂ : IsMaximalModule G M₂) (hconn : G.Connected)
    (hconn_compl : Gᶜ.Connected) {v : V} (hv₁ : v ∈ M₁) (hv₂ : v ∈ M₂) : M₁ = M₂ :=
  by_contra fun hne ↦ Set.disjoint_left.mp (h₁.disjoint_of_ne h₂ hconn hconn_compl hne) hv₁ hv₂

/-- On any finite vertex type `V`, every vertex `v : V` belongs to a maximal module of `G`. -/
theorem exists_isMaximalModule_mem [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ M : Set V, IsMaximalModule G M ∧ v ∈ M := by
  classical
  have := Fintype.ofFinite V
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · exact ⟨Set.univ, isMaximalModule_iff.mpr <| maximal_subset_iff'.mpr
      ⟨⟨⟨v, Set.mem_univ v⟩, isModule_univ G, Or.inr hsub⟩, fun N _ _ ↦ N.subset_univ⟩,
      Set.mem_univ v⟩
  · let ℱ : Finset (Finset V) := Finset.univ.filter fun S : Finset V ↦
      G.IsModule (S : Set V) ∧ (S : Set V) ≠ Set.univ ∧ v ∈ S
    have hsing_ne : (({v} : Finset V) : Set V) ≠ Set.univ := fun h ↦ by
      obtain ⟨u, w, huw⟩ := exists_pair_ne V
      have hu : u = v := by
        have : u ∈ (({v} : Finset V) : Set V) := h ▸ Set.mem_univ u; simpa using this
      have hw : w = v := by
        have : w ∈ (({v} : Finset V) : Set V) := h ▸ Set.mem_univ w; simpa using this
      exact huw (hu.trans hw.symm)
    obtain ⟨M₀, hM₀, hmax⟩ := Finset.exists_max_image ℱ Finset.card
      ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, hsing_ne,
        Finset.mem_singleton_self v⟩⟩
    obtain ⟨_, hMmod, hMuniv, hvM₀⟩ := Finset.mem_filter.mp hM₀
    refine ⟨(M₀ : Set V), isMaximalModule_iff_of_nontrivial.mpr <| maximal_subset_iff'.mpr
      ⟨⟨hMmod, hMuniv⟩, fun N ⟨hNmod, hNuniv⟩ hMN ↦ ?_⟩, hvM₀⟩
    have hN_mem : N.toFinset ∈ ℱ := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using hNmod, by simpa using hNuniv,
        Set.mem_toFinset.mpr (hMN hvM₀)⟩
    have heq := Finset.eq_of_subset_of_card_le
      (fun x hx ↦ Set.mem_toFinset.mpr (hMN hx)) (hmax N.toFinset hN_mem)
    exact fun x hx ↦ heq ▸ Set.mem_toFinset.mpr hx

/-- **Gallai's Unique Maximal Module Membership (1967)**: in a finite graph `G` with `G` and `Gᶜ`
connected, every vertex `v : V` belongs to a unique maximal module of `G`. -/
theorem existsUnique_isMaximalModule_mem [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) (v : V) :
    ∃! M : Set V, IsMaximalModule G M ∧ v ∈ M :=
  let ⟨M, hM, hvM⟩ := exists_isMaximalModule_mem G v
  ⟨M, ⟨hM, hvM⟩, fun _ ⟨hN, hvN⟩ ↦ hN.eq_of_mem hM hconn hconn_compl hvN hvM⟩

/-- Subtype of maximal modules of `G : SimpleGraph V`. -/
abbrev MaximalModuleSubtype (G : SimpleGraph V) : Type _ :=
  {M : Set V // IsMaximalModule G M}

/-- Underlying vertex set of a maximal module `m : PaperLib.SimpleGraph.MaximalModuleSubtype G`. -/
@[expose] def maximalModulePart (G : SimpleGraph V) (m : MaximalModuleSubtype G) : Set V := m.1

/-- Definitional expansion of `PaperLib.SimpleGraph.maximalModulePart`. -/
theorem maximalModulePart_def (G : SimpleGraph V) :
    maximalModulePart G = fun m : MaximalModuleSubtype G ↦ m.1 := rfl

/-- Evaluation of `PaperLib.SimpleGraph.maximalModulePart`. -/
@[simp, grind =] theorem maximalModulePart_apply (G : SimpleGraph V)
    (m : MaximalModuleSubtype G) : maximalModulePart G m = m.1 := rfl

/-- **Gallai's Modular Partition Theorem (1967)**: if `V` is finite and both `G` and `Gᶜ` are
connected, then the maximal modules `PaperLib.SimpleGraph.maximalModulePart G` form a modular
partition of `G`. -/
theorem isModularPartition_maximalModulePart [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) :
    G.IsModularPartition (maximalModulePart G) :=
  isModularPartition_iff.mpr ⟨fun m ↦ (isMaximalModule_iff.mp m.2).prop.1,
    fun m₁ m₂ hne ↦ m₁.2.disjoint_of_ne m₂.2 hconn hconn_compl (Subtype.coe_ne_coe.mpr hne),
    Set.eq_univ_of_forall fun v ↦ let ⟨M, hM, hvM⟩ := exists_isMaximalModule_mem G v
      Set.mem_iUnion.mpr ⟨⟨M, hM⟩, hvM⟩,
    fun m ↦ (isMaximalModule_iff.mp m.2).prop.2.1⟩

/-- The **modular skeleton** `PaperLib.SimpleGraph.skeleton G` of `G`, defined as the modular
quotient of `G` by its maximal modules `PaperLib.SimpleGraph.maximalModulePart G`. -/
@[expose] def skeleton (G : SimpleGraph V) : SimpleGraph (MaximalModuleSubtype G) :=
  G.modularQuotient (maximalModulePart G)

/-- Definitional expansion of `PaperLib.SimpleGraph.skeleton`. -/
theorem skeleton_def (G : SimpleGraph V) :
    skeleton G = G.modularQuotient (maximalModulePart G) := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.skeleton`. -/
@[simp, grind =] theorem skeleton_adj {G : SimpleGraph V} {m₁ m₂ : MaximalModuleSubtype G} :
    (skeleton G).Adj m₁ m₂ ↔ m₁ ≠ m₂ ∧ ∃ u ∈ m₁.1, ∃ v ∈ m₂.1, G.Adj u v := Iff.rfl

/-- Canonical induced graph embedding `PaperLib.SimpleGraph.skeleton G ↪g G` obtained by choosing a
representative vertex in each maximal module when `V` is finite and `G`, `Gᶜ` are connected. -/
@[expose] noncomputable def skeletonEmbedding [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) : skeleton G ↪g G :=
  (isModularPartition_maximalModulePart hconn hconn_compl).quotientEmbedding
    (fun m ↦ (isMaximalModule_iff.mp m.2).prop.1.some)
    (fun m ↦ (isMaximalModule_iff.mp m.2).prop.1.some_mem)

/-- When `V` is finite and `G`, `Gᶜ` are connected, `PaperLib.SimpleGraph.skeleton G` embeds as an
induced subgraph into `G`. -/
theorem nonempty_skeleton_embedding [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) : Nonempty (skeleton G ↪g G) :=
  ⟨skeletonEmbedding hconn hconn_compl⟩

/-- **Primality of Gallai's Modular Skeleton (1967)**: for any finite graph `G` with `G` and `Gᶜ`
connected, `PaperLib.SimpleGraph.skeleton G` is a prime graph. -/
theorem isPrimeGraph_skeleton [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) : (skeleton G).IsPrimeGraph := by
  have hP := isModularPartition_maximalModulePart hconn hconn_compl
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have : Subsingleton (MaximalModuleSubtype G) := ⟨fun m₁ m₂ ↦ Subtype.ext <| by
      have h1 : m₁.1 = Set.univ := Set.eq_univ_of_forall fun v ↦
        let ⟨u, hu⟩ := (isMaximalModule_iff.mp m₁.2).prop.1; hsub.elim u v ▸ hu
      have h2 : m₂.1 = Set.univ := Set.eq_univ_of_forall fun v ↦
        let ⟨u, hu⟩ := (isMaximalModule_iff.mp m₂.2).prop.1; hsub.elim u v ▸ hu
      exact h1.trans h2.symm⟩
    exact isPrimeGraph_of_subsingleton (skeleton G)
  · rw [isPrimeGraph_iff]; intro S hS; by_contra hntriv
    obtain ⟨hSuniv, m₁, hm₁, m₂, hm₂, hm₁₂⟩ := not_isTrivialModule_iff.mp hntriv
    have ⟨m₀, hm₀⟩ : ∃ m₀ : MaximalModuleSubtype G, m₀ ∉ S := by
      by_contra hall; push Not at hall; exact hSuniv (Set.eq_univ_of_forall hall)
    let U : Set V := ⋃ m ∈ S, m.1
    have hU_mod : G.IsModule U := by
      rw [isModule_iff]; intro x hxU u v huU hvU
      obtain ⟨mx, hmx⟩ := (hP.exists_unique_mem x).exists
      have hmx_notS : mx ∉ S := fun hs ↦ hxU (Set.mem_biUnion hs hmx)
      obtain ⟨mu, hmuS, hmu⟩ := Set.mem_iUnion₂.mp huU
      obtain ⟨mv, hmvS, hmv⟩ := Set.mem_iUnion₂.mp hvU
      have hne_u : mx ≠ mu := fun h ↦ hmx_notS (h ▸ hmuS)
      have hne_v : mx ≠ mv := fun h ↦ hmx_notS (h ▸ hmvS)
      have hadj_u : (skeleton G).Adj mx mu ↔ G.Adj x u :=
        ⟨fun hq ↦ (hP.modularQuotient_adj_iff_forall hne_u).mp hq x hmx u hmu,
          fun hadj ↦ ⟨hne_u, x, hmx, u, hmu, hadj⟩⟩
      have hadj_v : (skeleton G).Adj mx mv ↔ G.Adj x v :=
        ⟨fun hq ↦ (hP.modularQuotient_adj_iff_forall hne_v).mp hq x hmx v hmv,
          fun hadj ↦ ⟨hne_v, x, hmx, v, hmv, hadj⟩⟩
      exact hadj_u.symm.trans ((hS.adj_iff hmx_notS hmuS hmvS).trans hadj_v)
    have hU_univ : U ≠ Set.univ := by
      obtain ⟨w₀, hw₀⟩ := hP.nonempty m₀; refine fun huniv ↦ hm₀ ?_
      obtain ⟨m, hmS, hwm⟩ := Set.mem_iUnion₂.mp (huniv ▸ Set.mem_univ w₀ : w₀ ∈ U)
      exact hP.eq_of_mem hw₀ hwm ▸ hmS
    have hm₁_max := isMaximalModule_iff_of_nontrivial.mp m₁.2
    have hU_eq : m₁.1 = U := hm₁_max.eq_of_subset ⟨hU_mod, hU_univ⟩ (Set.subset_biUnion_of_mem hm₁)
    obtain ⟨w₂, hw₂⟩ := hP.nonempty m₂
    have hw₂_m₁ : w₂ ∈ maximalModulePart G m₁ :=
      maximalModulePart_apply G m₁ ▸ (hU_eq.symm ▸ Set.mem_biUnion hm₂ hw₂)
    exact hm₁₂ (hP.eq_of_mem hw₂_m₁ hw₂)

end GallaiModularPartition

/-! ### 3. Clique Blowups and Critical Clique Skeletons -/

section CliqueBlowupAndSkeleton

/-- The **clique blowup** `PaperLib.SimpleGraph.cliqueBlowup G w` of `G : SimpleGraph V` by vertex
weights `w : V → ℕ`, substituting the complete graph `⊤ : SimpleGraph (Fin (w v))` into each
vertex `v : V`. -/
@[expose] def cliqueBlowup {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    SimpleGraph (Σ v : V, Fin (w v)) := G.subst (fun v ↦ (⊤ : SimpleGraph (Fin (w v))))

/-- Definitional expansion of `PaperLib.SimpleGraph.cliqueBlowup`. -/
theorem cliqueBlowup_def {V : Type*} (G : SimpleGraph V) (w : V → ℕ) :
    cliqueBlowup G w = G.subst (fun v ↦ (⊤ : SimpleGraph (Fin (w v)))) := rfl

/-- Adjacency characterization in `PaperLib.SimpleGraph.cliqueBlowup`: distinct pairs `x ≠ y` are
adjacent if and only if they lie in the same fiber (`x.1 = y.1`) or their base vertices are adjacent
in `G`. -/
@[simp, grind =] theorem cliqueBlowup_adj {V : Type*} {G : SimpleGraph V} {w : V → ℕ}
    {x y : Σ v : V, Fin (w v)} :
    (cliqueBlowup G w).Adj x y ↔ x ≠ y ∧ (x.1 = y.1 ∨ G.Adj x.1 y.1) := by
  rcases x with ⟨u, i⟩; rcases y with ⟨v, j⟩
  rcases eq_or_ne u v with rfl | huv <;> simp [cliqueBlowup_def, *]

/-- `H` is a **clique blowup** of `G` (`PaperLib.SimpleGraph.IsCliqueBlowup G H`) if `H` is
isomorphic to `PaperLib.SimpleGraph.cliqueBlowup G w` for some everywhere-positive weight function
`w : V → ℕ` (`∀ v, 1 ≤ w v`). -/
@[expose] def IsCliqueBlowup {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ w : V → ℕ, (∀ v, 1 ≤ w v) ∧ Nonempty (cliqueBlowup G w ≃g H)

/-- Definitional expansion of `PaperLib.SimpleGraph.IsCliqueBlowup`. -/
theorem isCliqueBlowup_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) :
    IsCliqueBlowup G H = (∃ w : V → ℕ, (∀ v, 1 ≤ w v) ∧ Nonempty (cliqueBlowup G w ≃g H)) := rfl

/-- Logical characterization of `PaperLib.SimpleGraph.IsCliqueBlowup`. -/
@[grind =] theorem isCliqueBlowup_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} :
    IsCliqueBlowup G H ↔ ∃ w : V → ℕ, (∀ v, 1 ≤ w v) ∧ Nonempty (cliqueBlowup G w ≃g H) := Iff.rfl

private lemma isCliqueBlowup_cliqueBlowup {V : Type*} (G : SimpleGraph V) {w : V → ℕ}
    (hw : ∀ v, 1 ≤ w v) : IsCliqueBlowup G (cliqueBlowup G w) := ⟨w, hw, ⟨Iso.refl⟩⟩

/-- Every simple graph `G` is a clique blowup of itself (with unit weights `w = 1`). -/
theorem IsCliqueBlowup.refl {V : Type*} (G : SimpleGraph V) : IsCliqueBlowup G G :=
  ⟨fun _ ↦ 1, fun _ ↦ le_rfl, ⟨{
    toFun := fun x ↦ x.1, invFun := fun v ↦ ⟨v, 0⟩
    left_inv := fun ⟨_, i⟩ ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim 0 i))
    right_inv := fun _ ↦ rfl
    map_rel_iff' := fun {x y} ↦ by
      rcases x with ⟨u, i⟩; rcases y with ⟨v, j⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0; obtain rfl : j = 0 := Subsingleton.elim j 0
      change G.Adj u v ↔ (cliqueBlowup G (fun _ ↦ 1)).Adj ⟨u, 0⟩ ⟨v, 0⟩
      simp only [cliqueBlowup_adj, ne_eq, Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, Or.inr hadj⟩, fun h ↦ h.2.resolve_left h.1⟩ }⟩⟩

private lemma finCongr_heq {a b : ℕ} (hab : a = b) (x : Fin a) : finCongr hab x ≍ x := by
  subst hab; rfl

private def cliqueBlowupIsoLeft {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (w : V₂ → ℕ) : cliqueBlowup G₁ (w ∘ e) ≃g cliqueBlowup G₂ w where
  toFun x := ⟨e x.1, x.2⟩
  invFun y := ⟨e.symm y.1, finCongr (congrArg w (e.apply_symm_apply y.1)).symm y.2⟩
  left_inv := fun ⟨v, i⟩ ↦ Sigma.ext (e.symm_apply_apply v) (finCongr_heq _ i)
  right_inv := fun ⟨u, j⟩ ↦ Sigma.ext (e.apply_symm_apply u) (finCongr_heq _ j)
  map_rel_iff' {x y} := by
    rcases x with ⟨u, _⟩; rcases y with ⟨v, _⟩
    rcases eq_or_ne u v with rfl | huv; · simp
    · simp [huv, e.injective.ne huv, e.map_adj_iff]

/-- Left isomorphism invariance of `PaperLib.SimpleGraph.IsCliqueBlowup`. -/
theorem Iso.isCliqueBlowup_iff_left {V₁ V₂ W : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {H : SimpleGraph W} : IsCliqueBlowup G₁ H ↔ IsCliqueBlowup G₂ H :=
  ⟨fun ⟨w, hw, ⟨φ⟩⟩ ↦
      ⟨w ∘ e.symm, fun v ↦ hw (e.symm v), ⟨(cliqueBlowupIsoLeft e.symm w).trans φ⟩⟩,
    fun ⟨w, hw, ⟨φ⟩⟩ ↦ ⟨w ∘ e, fun v ↦ hw (e v), ⟨(cliqueBlowupIsoLeft e w).trans φ⟩⟩⟩

/-- Right isomorphism invariance of `PaperLib.SimpleGraph.IsCliqueBlowup`. -/
theorem Iso.isCliqueBlowup_iff_right {V W₁ W₂ : Type*} {G : SimpleGraph V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (e : H₁ ≃g H₂) : IsCliqueBlowup G H₁ ↔ IsCliqueBlowup G H₂ :=
  exists_congr fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ⟨φ⟩ ↦ ⟨φ.trans e⟩, fun ⟨φ⟩ ↦ ⟨φ.trans e.symm⟩⟩

/-- Blowing up vertices into cliques preserves induced-`⊥`-freeness (bounded independence
number). -/
theorem IsInducedSubgraphFree.cliqueBlowup_bot {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hG : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin n))) (w : V → ℕ) :
    (cliqueBlowup G w).IsInducedSubgraphFree (⊥ : SimpleGraph (Fin n)) := by
  rw [isInducedSubgraphFree_iff] at hG ⊢
  refine ⟨fun f ↦ hG.false {
    toFun := fun i ↦ (f i).1
    inj' := fun i j hij ↦ by_contra fun hne ↦ (bot_adj _ _).mp
      (f.map_rel_iff.mp (cliqueBlowup_adj.mpr ⟨f.injective.ne hne, Or.inl hij⟩))
    map_rel_iff' := fun {i j} ↦ by
      simp only [bot_adj, iff_false]; intro hadj
      have hne : f i ≠ f j := fun h ↦ G.ne_of_adj hadj (congrArg Sigma.fst h)
      exact (bot_adj _ _).mp (f.map_rel_iff.mp (cliqueBlowup_adj.mpr ⟨hne, Or.inr hadj⟩)) }⟩

/-- Any clique blowup `H` of an induced-`⊥`-free graph `G` is also induced-`⊥`-free. -/
theorem IsCliqueBlowup.isInducedSubgraphFree_bot {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {n : ℕ} (hGH : IsCliqueBlowup G H)
    (hG : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin n))) :
    H.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin n)) :=
  let ⟨w, _, ⟨e⟩⟩ := hGH
  (e.isInducedSubgraphFree_iff_left _).mp (IsInducedSubgraphFree.cliqueBlowup_bot hG w)

private lemma subst_colorable_iff_exists_finset {I : Type*} {W : I → Type*}
    (Q : SimpleGraph I) (F : ∀ i : I, SimpleGraph (W i)) (t : ℕ) :
    (Q.subst F).Colorable t ↔ ∃ C : I → Finset (Fin t),
      (∀ i, (F i).Colorable (C i).card) ∧ ∀ ⦃i j⦄, Q.Adj i j → Disjoint (C i) (C j) := by
  classical
  refine ⟨fun ⟨c⟩ ↦ ?_, fun ⟨C, hcol, hdisj⟩ ↦ ?_⟩
  · let C : I → Finset (Fin t) := fun i ↦ Finset.univ.filter fun col ↦ ∃ u : W i, c ⟨i, u⟩ = col
    refine ⟨C, fun i ↦ ?_, fun i j hij ↦ Finset.disjoint_left.mpr fun col hci hcj ↦ ?_⟩
    · let e := Fintype.equivFinOfCardEq (Fintype.card_coe (C i))
      exact ⟨Coloring.mk
        (fun u ↦ e ⟨c ⟨i, u⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, rfl⟩⟩) fun huv heq ↦
          c.valid (subst_adj_mk_same.mpr huv) (congrArg Subtype.val (e.injective heq))⟩
    · obtain ⟨u, rfl⟩ := (Finset.mem_filter.mp hci).2
      obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hcj).2
      exact c.valid ((subst_adj_mk_of_ne (Q.ne_of_adj hij)).mpr hij) hv.symm
  · let cf : ∀ i, (F i).Coloring (Fin (C i).card) := fun i ↦ (hcol i).some
    let emb : ∀ i, Fin (C i).card ≃ (C i : Set (Fin t)) :=
      fun i ↦ (Fintype.equivFinOfCardEq (Fintype.card_coe (C i))).symm
    refine ⟨Coloring.mk (fun x ↦ (emb x.1 (cf x.1 x.2)).1) ?_⟩
    rintro ⟨i, u⟩ ⟨j, v⟩ hadj heq
    rcases eq_or_ne i j with rfl | hij
    · exact (cf i).valid (subst_adj_mk_same.mp hadj) ((emb i).injective (Subtype.ext heq))
    · exact Finset.disjoint_left.mp (hdisj ((subst_adj_mk_of_ne hij).mp hadj))
        (emb i (cf i u)).2 (heq ▸ (emb j (cf j v)).2)

private lemma chromaticNumber_subst_congr {I : Type*} {W₁ W₂ : I → Type*}
    (Q : SimpleGraph I) (F₁ : ∀ i : I, SimpleGraph (W₁ i)) (F₂ : ∀ i : I, SimpleGraph (W₂ i))
    (hchi : ∀ i, (F₁ i).chromaticNumber = (F₂ i).chromaticNumber) :
    (Q.subst F₁).chromaticNumber = (Q.subst F₂).chromaticNumber := by
  have hcol_iff : ∀ t : ℕ, (Q.subst F₁).Colorable t ↔ (Q.subst F₂).Colorable t := fun t ↦ by
    rw [subst_colorable_iff_exists_finset, subst_colorable_iff_exists_finset]
    refine exists_congr fun C ↦ and_congr_left fun _ ↦ forall_congr' fun i ↦ ?_
    rw [← chromaticNumber_le_iff_colorable, ← chromaticNumber_le_iff_colorable, hchi i]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    exact hlt.not_ge
      (ht ▸ ((hcol_iff t).mp (chromaticNumber_le_iff_colorable.mp ht.symm.le)).chromaticNumber_le)
  · obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.mp hgt.ne_top
    exact hgt.not_ge
      (ht ▸ ((hcol_iff t).mpr (chromaticNumber_le_iff_colorable.mp ht.symm.le)).chromaticNumber_le)

private def substInduceComplSingletonIso {I : Type*} {W : I → Type*}
    (Q : SimpleGraph I) (F : ∀ i : I, SimpleGraph (W i)) (x₀ : Σ i : I, W i) :
    (Q.subst F).induce ({x₀}ᶜ : Set (Σ i : I, W i)) ≃g
      Q.subst (fun i ↦ (F i).induce {u : W i | (⟨i, u⟩ : Σ j : I, W j) ≠ x₀}) where
  toFun x := ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
  invFun y := ⟨⟨y.1, y.2.1⟩, y.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨⟨i, _⟩, _⟩; rcases y with ⟨⟨j, _⟩, _⟩
    rcases eq_or_ne i j with rfl | hij <;> simp [*]

private def isoInduceComplSingleton {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {v₁ : V₁} {v₂ : V₂} (hv : e v₁ = v₂) :
    G₁.induce ({v₁}ᶜ : Set V₁) ≃g G₂.induce ({v₂}ᶜ : Set V₂) where
  toFun x := ⟨e x.1, fun h ↦ x.2 (e.injective (h.trans hv.symm))⟩
  invFun y := ⟨e.symm y.1, fun h ↦ y.2 <|
    (e.apply_symm_apply y.1).symm.trans ((congrArg e h).trans hv)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff'

private lemma chromaticNumber_induce_compl_singleton_of_isVertexCritical {X : Type*}
    {H : SimpleGraph X} {r : ℕ} (hH : H.IsVertexCritical r) (u₀ : X) :
    (H.induce ({u₀}ᶜ : Set X)).chromaticNumber = ((r - 1 : ℕ) : ℕ∞) := by
  cases r with
  | zero => have := isVertexCritical_zero_iff.mp hH; exact isEmptyElim u₀
  | succ s =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨hnc, hc⟩ := isVertexCritical_succ_iff_colorable.mp hH
    refine le_antisymm (hc u₀).chromaticNumber_le (by_contra fun hlt ↦ ?_); push Not at hlt
    cases s with
    | zero => simp at hlt
    | succ d =>
      rw [Nat.cast_add_one, ENat.lt_natCast_add_one_iff, chromaticNumber_le_iff_colorable] at hlt
      exact hnc (colorable_succ_of_colorable_induce_compl_singleton hlt)

/-- On a finite vertex type `V`, any nonempty vertex subset `S` induces a subgraph of positive
integer chromatic number `1 ≤ (G.induce S).chromaticNumber.toNat`. -/
theorem one_le_toNat_chromaticNumber_induce {V : Type*} [Finite V] (G : SimpleGraph V)
    {S : Set V} (hSne : S.Nonempty) : 1 ≤ (G.induce S).chromaticNumber.toNat := by
  have := Fintype.ofFinite S
  exact ENat.toNat_pos
    (fun h0 ↦ (chromaticNumber_eq_zero_iff.mp h0).false hSne.to_subtype.some)
    (chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card S, (G.induce S).colorable_of_fintype⟩)

/-- Any proper induced subgraph `G.induce S` (`S ≠ Set.univ`) of a `k`-vertex-critical graph `G`
satisfies `(G.induce S).chromaticNumber.toNat ≤ k - 1`. -/
theorem IsVertexCritical.toNat_chromaticNumber_induce_le_sub_one {V : Type*} {G : SimpleGraph V}
    {k : ℕ} (hG : G.IsVertexCritical k) {S : Set V} (hSne : S ≠ Set.univ) :
    (G.induce S).chromaticNumber.toNat ≤ k - 1 := by
  cases k with
  | zero =>
    have : IsEmpty V := isVertexCritical_zero_iff.mp hG
    exact (hSne (Set.eq_univ_of_forall fun v ↦ isEmptyElim v)).elim
  | succ m =>
    simp only [Nat.add_sub_cancel]
    have ⟨v₀, hv₀⟩ : ∃ v₀ : V, v₀ ∉ S := by
      by_contra hall; push Not at hall; exact hSne (Set.eq_univ_of_forall hall)
    let f : G.induce S →g G.induce ({v₀}ᶜ : Set V) :=
      { toFun := fun x ↦ ⟨x.1, fun h ↦ hv₀ (h ▸ x.2)⟩, map_rel' := id }
    exact ENat.toNat_le_of_le_natCast <| (chromaticNumber_mono_of_hom f).trans
      ((isVertexCritical_succ_iff_colorable.mp hG).2 v₀).chromaticNumber_le

/-- Every module `S` of a finite `k`-vertex-critical graph `G` induces a vertex-critical subgraph
`(G.induce S).IsVertexCritical (G.induce S).chromaticNumber.toNat`. -/
theorem IsVertexCritical.induce_of_isModule {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) {S : Set V} (hS : G.IsModule S) :
    (G.induce S).IsVertexCritical (G.induce S).chromaticNumber.toNat := by
  classical
  have := Fintype.ofFinite S
  have hfin : (G.induce S).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card S, (G.induce S).colorable_of_fintype⟩
  have hchiS : (G.induce S).chromaticNumber = ((G.induce S).chromaticNumber.toNat : ℕ∞) :=
    (ENat.natCast_toNat hfin).symm
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · exact isVertexCritical_iff.mpr ⟨hchiS, fun v ↦ isEmptyElim v⟩
  · refine isVertexCritical_iff.mpr ⟨hchiS, fun u₀ ↦ ?_⟩
    rw [← hchiS]
    refine lt_of_le_of_ne
      (chromaticNumber_mono_of_hom (Embedding.induce ({u₀}ᶜ : Set S)).toHom) fun heq ↦ ?_
    let P : Unit ⊕ (Sᶜ : Set V) → Set V | .inl _ => S | .inr x => {x.1}
    have hP : G.IsModularPartition P := isModularPartition_iff.mpr
      ⟨Sum.rec (fun _ ↦ hSne) fun x ↦ Set.singleton_nonempty x.1,
       by rintro (_ | x) (_ | y) hne
          · exact (hne (congrArg Sum.inl (Subsingleton.elim _ _))).elim
          · exact Set.disjoint_singleton_right.mpr y.2
          · exact Set.disjoint_singleton_left.mpr x.2
          · exact Set.disjoint_singleton.mpr (Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg _ h)),
       Set.eq_univ_of_forall fun v ↦ if hv : v ∈ S then Set.mem_iUnion.mpr ⟨.inl (), hv⟩
         else Set.mem_iUnion.mpr ⟨.inr ⟨v, hv⟩, Set.mem_singleton v⟩,
       Sum.rec (fun _ ↦ hS) fun x ↦ isModule_singleton G x.1⟩
    let x₀ : Σ i : Unit ⊕ (Sᶜ : Set V), P i := ⟨.inl (), u₀⟩
    have hiso₁ : G.induce ({u₀.1}ᶜ : Set V) ≃g
        ((G.modularQuotient P).subst (fun i ↦ G.induce (P i))).induce ({x₀}ᶜ) :=
      (isoInduceComplSingleton hP.substIso (v₁ := x₀) (v₂ := u₀.1) rfl).symm
    let F' : ∀ i : Unit ⊕ (Sᶜ : Set V), SimpleGraph {u : P i | (⟨i, u⟩ : Σ j, P j) ≠ x₀} :=
      fun i ↦ (G.induce (P i)).induce {u : P i | (⟨i, u⟩ : Σ j, P j) ≠ x₀}
    have hchi_eq : ∀ i, (F' i).chromaticNumber = (G.induce (P i)).chromaticNumber := by
      rintro (u_unit | x)
      · obtain rfl : u_unit = () := Subsingleton.elim u_unit ()
        have hset : {u : S | (⟨.inl (), u⟩ : Σ j : Unit ⊕ (Sᶜ : Set V), P j) ≠ x₀} =
            ({u₀}ᶜ : Set S) := by ext u; simp [x₀]
        change ((G.induce S).induce _).chromaticNumber = (G.induce S).chromaticNumber
        rw [hset]; exact heq
      · have hset : {u : P (.inr x) | (⟨.inr x, u⟩ : Σ j, P j) ≠ x₀} = Set.univ :=
          Set.eq_univ_of_forall fun _ ↦ by simp [x₀]
        change ((G.induce (P (.inr x))).induce _).chromaticNumber =
          (G.induce (P (.inr x))).chromaticNumber
        rw [hset]; exact chromaticNumber_congr (induceUnivIso _)
    have hdel_eq : (G.induce ({u₀.1}ᶜ : Set V)).chromaticNumber = G.chromaticNumber := by
      rw [chromaticNumber_congr hiso₁, chromaticNumber_congr (substInduceComplSingletonIso _ _ x₀),
        chromaticNumber_subst_congr _ F' (fun i ↦ G.induce (P i)) hchi_eq,
        chromaticNumber_congr hP.substIso]
    exact (hG.chromaticNumber_induce_compl_singleton_lt u₀.1).ne
      (hdel_eq.trans hG.chromaticNumber_eq)

/-- The **clique skeleton** `PaperLib.SimpleGraph.cliqueSkeleton G` of `G : SimpleGraph V`,
obtained by blowing up each maximal module `m : PaperLib.SimpleGraph.MaximalModuleSubtype G` of
`PaperLib.SimpleGraph.skeleton G` into a clique of size `(G.induce m.1).chromaticNumber.toNat`. -/
@[expose] noncomputable def cliqueSkeleton {V : Type*} (G : SimpleGraph V) :
    SimpleGraph (Σ m : MaximalModuleSubtype G, Fin ((G.induce m.1).chromaticNumber.toNat)) :=
  cliqueBlowup (skeleton G) (fun m ↦ (G.induce m.1).chromaticNumber.toNat)

/-- Definitional expansion of `PaperLib.SimpleGraph.cliqueSkeleton`. -/
theorem cliqueSkeleton_def {V : Type*} (G : SimpleGraph V) :
    cliqueSkeleton G =
      cliqueBlowup (skeleton G) (fun m ↦ (G.induce m.1).chromaticNumber.toNat) :=
  rfl

/-- For any finite simple graph `G`, `PaperLib.SimpleGraph.cliqueSkeleton G` is a positive-weight
clique blowup of `PaperLib.SimpleGraph.skeleton G`. -/
theorem isCliqueBlowup_skeleton_cliqueSkeleton {V : Type*} [Finite V] (G : SimpleGraph V) :
    IsCliqueBlowup (skeleton G) (cliqueSkeleton G) := by
  rw [cliqueSkeleton_def]
  exact isCliqueBlowup_cliqueBlowup (skeleton G)
    fun m ↦ one_le_toNat_chromaticNumber_induce G (isMaximalModule_iff.mp m.2).prop.1

/-- When `V` is finite and both `G` and `Gᶜ` are connected, `PaperLib.SimpleGraph.cliqueSkeleton G`
has the same chromatic number as `G`. -/
theorem chromaticNumber_cliqueSkeleton {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hconn_compl : Gᶜ.Connected) :
    (cliqueSkeleton G).chromaticNumber = G.chromaticNumber := by
  have hP := isModularPartition_maximalModulePart hconn hconn_compl
  rw [cliqueSkeleton_def, cliqueBlowup_def, ← chromaticNumber_congr hP.substIso]
  refine chromaticNumber_subst_congr (skeleton G) _ _ fun m ↦ ?_
  have := Fintype.ofFinite m.1
  have hfin : (G.induce m.1).chromaticNumber ≠ ⊤ :=
    chromaticNumber_ne_top_iff_exists.mpr ⟨Fintype.card m.1, (G.induce m.1).colorable_of_fintype⟩
  rw [maximalModulePart_apply, chromaticNumber_top, Fintype.card_fin, ENat.natCast_toNat hfin]

/-- **Criticality of the Clique Skeleton**: if `V` is finite, `G` is `k`-vertex-critical, and `Gᶜ`
is connected, then `PaperLib.SimpleGraph.cliqueSkeleton G` is `k`-vertex-critical. -/
theorem IsVertexCritical.cliqueSkeleton {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ}
    (hG : G.IsVertexCritical k) (hconn_compl : Gᶜ.Connected) :
    (cliqueSkeleton G).IsVertexCritical k := by
  have : Nonempty V := hconn_compl.nonempty
  have hk : 1 ≤ k := by
    by_contra hk0; have hk_eq : k = 0 := by omega
    exact not_isEmpty_of_nonempty V (isVertexCritical_zero_iff.mp (hk_eq ▸ hG))
  have hconn : G.Connected := hG.connected hk
  have hP := isModularPartition_maximalModulePart hconn hconn_compl
  refine isVertexCritical_iff.mpr
    ⟨(chromaticNumber_cliqueSkeleton hconn hconn_compl).trans hG.chromaticNumber_eq, ?_⟩
  rintro ⟨m₀, j₀⟩; obtain ⟨w₀, hw₀⟩ := (isMaximalModule_iff.mp m₀.2).prop.1
  let u₀ : m₀.1 := ⟨w₀, hw₀⟩
  let r : MaximalModuleSubtype G → ℕ := fun m ↦ (G.induce m.1).chromaticNumber.toNat
  let x_cs : Σ m : MaximalModuleSubtype G, Fin (r m) := ⟨m₀, j₀⟩
  let x_g : Σ m : MaximalModuleSubtype G, m.1 := ⟨m₀, u₀⟩
  let F₁ : ∀ m : MaximalModuleSubtype G,
      SimpleGraph {j : Fin (r m) | (⟨m, j⟩ : Σ m', Fin (r m')) ≠ x_cs} :=
    fun m ↦ (⊤ : SimpleGraph (Fin (r m))).induce {j | (⟨m, j⟩ : Σ m', Fin (r m')) ≠ x_cs}
  let F₂ : ∀ m : MaximalModuleSubtype G,
      SimpleGraph {u : m.1 | (⟨m, u⟩ : Σ m', m'.1) ≠ x_g} :=
    fun m ↦ (G.induce m.1).induce {u | (⟨m, u⟩ : Σ m', m'.1) ≠ x_g}
  have hchi_fibers : ∀ m, (F₁ m).chromaticNumber = (F₂ m).chromaticNumber := fun m ↦ by
    rcases eq_or_ne m m₀ with rfl | hne
    · have hset₁ : {j : Fin (r m) | (⟨m, j⟩ : Σ m', Fin (r m')) ≠ x_cs} = ({j₀}ᶜ : Set _) := by
        ext j; simp [x_cs]
      have hset₂ : {u : m.1 | (⟨m, u⟩ : Σ m', m'.1) ≠ x_g} = ({u₀}ᶜ : Set _) := by
        ext u; simp [x_g]
      have hcrit_top : (⊤ : SimpleGraph (Fin (r m))).IsVertexCritical (r m) := by
        simpa [Fintype.card_fin] using (isVertexCritical_top (V := Fin (r m)))
      have hcrit_ind : (G.induce m.1).IsVertexCritical (r m) :=
        IsVertexCritical.induce_of_isModule hG (isMaximalModule_iff.mp m.2).prop.2.1
      change ((⊤ : SimpleGraph (Fin (r m))).induce _).chromaticNumber =
        ((G.induce m.1).induce _).chromaticNumber
      rw [hset₁, hset₂, chromaticNumber_induce_compl_singleton_of_isVertexCritical hcrit_top j₀,
        chromaticNumber_induce_compl_singleton_of_isVertexCritical hcrit_ind u₀]
    · have hset₁ : {j : Fin (r m) | (⟨m, j⟩ : Σ m', Fin (r m')) ≠ x_cs} = Set.univ :=
        Set.eq_univ_of_forall fun _ h ↦ hne (congrArg Sigma.fst h)
      have hset₂ : {u : m.1 | (⟨m, u⟩ : Σ m', m'.1) ≠ x_g} = Set.univ :=
        Set.eq_univ_of_forall fun _ h ↦ hne (congrArg Sigma.fst h)
      have := Fintype.ofFinite m.1
      have hfin : (G.induce m.1).chromaticNumber ≠ ⊤ := chromaticNumber_ne_top_iff_exists.mpr
        ⟨Fintype.card m.1, (G.induce m.1).colorable_of_fintype⟩
      change ((⊤ : SimpleGraph (Fin (r m))).induce _).chromaticNumber =
        ((G.induce m.1).induce _).chromaticNumber
      rw [hset₁, hset₂, chromaticNumber_congr (induceUnivIso _),
        chromaticNumber_congr (induceUnivIso _), chromaticNumber_top, Fintype.card_fin,
        ENat.natCast_toNat hfin]
  have hiso_g : (((skeleton G).subst (fun m ↦ G.induce m.1)).induce ({x_g}ᶜ)) ≃g
      G.induce ({w₀}ᶜ : Set V) := isoInduceComplSingleton hP.substIso (v₁ := x_g) (v₂ := w₀) rfl
  rw [cliqueSkeleton_def, cliqueBlowup_def,
    chromaticNumber_congr (substInduceComplSingletonIso (skeleton G) _ x_cs),
    chromaticNumber_subst_congr (skeleton G) F₁ F₂ hchi_fibers,
    ← chromaticNumber_congr (substInduceComplSingletonIso (skeleton G) _ x_g),
    chromaticNumber_congr hiso_g]
  exact hG.chromaticNumber_induce_compl_singleton_lt w₀

/-- For a finite `k`-vertex-critical graph `G` with connected complement `Gᶜ`,
`PaperLib.SimpleGraph.cliqueSkeleton G` has the same chromatic number as `G`. -/
theorem IsVertexCritical.chromaticNumber_cliqueSkeleton {V : Type*} [Finite V] {G : SimpleGraph V}
    {k : ℕ} (hG : G.IsVertexCritical k) (hconn_compl : Gᶜ.Connected) :
    (PaperLib.SimpleGraph.cliqueSkeleton G).chromaticNumber = G.chromaticNumber :=
  (IsVertexCritical.cliqueSkeleton hG hconn_compl).chromaticNumber_eq.trans
    hG.chromaticNumber_eq.symm

end CliqueBlowupAndSkeleton

/-! ### 4. Hereditary Critical Vertex-Bound Reduction and `finGraphIsoClass` Finiteness -/

section HereditaryCriticalBound

universe u

private lemma isModule_left_of_union_univ_isCompleteBetween {V : Type*} {G : SimpleGraph V}
    {A B : Set V} (huniv : A ∪ B = Set.univ) (hcomp : G.IsCompleteBetween A B) :
    G.IsModule A := by
  rw [isModule_iff]; intro x hxA u v huA hvA
  have hxB : x ∈ B := (Set.eq_univ_iff_forall.mp huniv x).resolve_left hxA
  exact ⟨fun _ ↦ (hcomp hvA hxB).symm, fun _ ↦ (hcomp huA hxB).symm⟩

private lemma natCard_le_sigma_pos {α : Type*} {w : α → ℕ} (hw : ∀ a, 1 ≤ w a)
    [Finite (Σ a : α, Fin (w a))] : Nat.card α ≤ Nat.card (Σ a : α, Fin (w a)) :=
  Nat.card_le_card_of_injective (fun a ↦ ⟨a, ⟨0, hw a⟩⟩) fun _ _ h ↦ congrArg Sigma.fst h

/-- **Hereditary Class Critical Vertex-Bound Reduction**: in a hereditary graph class `ℋ`, if for
every `k ≥ 1` there is an upper bound `B` on the order of every `k`-vertex-critical graph `H` that
is a clique blowup of a prime graph `P ∈ ℋ`, then for every `k ≥ 1` there is an upper bound `C` on
the order of every finite `k`-vertex-critical graph `G ∈ ℋ`. -/
theorem exists_natCard_le_of_isVertexCritical_of_isPrimeGraph_isCliqueBlowup
    {ℋ : ∀ {X : Type u}, SimpleGraph X → Prop} (hℋ : IsHereditaryClass ℋ)
    (hbound : ∀ k : ℕ, 1 ≤ k → ∃ B : ℕ, ∀ {W Z : Type u} [Finite W] [Finite Z]
      (P : SimpleGraph W) (H : SimpleGraph Z),
      ℋ P → P.IsPrimeGraph → IsCliqueBlowup P H → H.IsVertexCritical k → Nat.card Z ≤ B) :
    ∀ k : ℕ, 1 ≤ k → ∃ C : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      ℋ G → G.IsVertexCritical k → Nat.card V ≤ C := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk; by_cases hk1 : k = 1
    · subst hk1; refine ⟨1, fun {V} _ _ _ hG ↦ ?_⟩
      have : Subsingleton V := (isVertexCritical_one_iff.mp hG).2; have := Fintype.ofFinite V
      rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    · classical
      let prevBound : ℕ → ℕ := fun j ↦
        if hj : 1 ≤ j ∧ j < k then (ih j hj.2 hj.1).choose else 0
      let M_prev : ℕ := max 1 ((Finset.Ico 1 k).sup prevBound)
      have hle_M : ∀ {j : ℕ}, 1 ≤ j → j < k →
          ∀ {X : Type u} [Finite X] (G' : SimpleGraph X),
            ℋ G' → G'.IsVertexCritical j → Nat.card X ≤ M_prev := by
        intro j hj1 hjk X _ G' hG' hc; have hj : 1 ≤ j ∧ j < k := ⟨hj1, hjk⟩
        have hprev : Nat.card X ≤ prevBound j := by
          dsimp only [prevBound]; simp only [hj]; exact (ih j hjk hj1).choose_spec G' hG' hc
        exact hprev.trans ((Finset.le_sup (f := prevBound)
          (Finset.mem_Ico.mpr ⟨hj1, hjk⟩)).trans (le_max_right _ _))
      obtain ⟨B, hB⟩ := hbound k hk
      refine ⟨max (2 * M_prev) (B * M_prev), fun {V} _ G hG_ℋ hG_crit ↦ ?_⟩
      have hconn : G.Connected := hG_crit.connected hk; have : Nonempty V := hconn.nonempty
      by_cases hconn_compl : Gᶜ.Connected
      · have hnt : Nontrivial V := by
          by_contra hnot; have hsub : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnot
          have hcol1 : G.Colorable 1 := ⟨Coloring.mk (fun _ ↦ 0) fun {a b} hab ↦
            (G.ne_of_adj hab (hsub.elim a b)).elim⟩
          have : k ≤ 1 := Nat.cast_le.mp (hG_crit.chromaticNumber_eq ▸ hcol1.chromaticNumber_le)
          omega
        have hP_part := isModularPartition_maximalModulePart hconn hconn_compl
        have hZ_le := hB (skeleton G) (cliqueSkeleton G)
          (hℋ hG_ℋ ⟨skeletonEmbedding hconn hconn_compl⟩)
          (isPrimeGraph_skeleton hconn hconn_compl) (isCliqueBlowup_skeleton_cliqueSkeleton G)
          (IsVertexCritical.cliqueSkeleton hG_crit hconn_compl)
        have hW_le : Nat.card (MaximalModuleSubtype G) ≤ B :=
          (natCard_le_sigma_pos fun m : MaximalModuleSubtype G ↦
            one_le_toNat_chromaticNumber_induce G (isMaximalModule_iff.mp m.2).prop.1).trans hZ_le
        have hfiber_le : ∀ m : MaximalModuleSubtype G, Nat.card m.1 ≤ M_prev := fun m ↦ by
          have hm_max := isMaximalModule_iff_of_nontrivial.mp m.2
          have hle := IsVertexCritical.toNat_chromaticNumber_induce_le_sub_one hG_crit hm_max.prop.2
          exact hle_M (one_le_toNat_chromaticNumber_induce G (isMaximalModule_iff.mp m.2).prop.1)
            (by omega) (G.induce m.1) (hℋ.induce hG_ℋ m.1)
            (IsVertexCritical.induce_of_isModule hG_crit hm_max.prop.1)
        have := Fintype.ofFinite (MaximalModuleSubtype G); have := Fintype.ofFinite V
        refine (?_ : Nat.card V ≤ B * M_prev).trans (le_max_right _ _)
        rw [← Nat.card_congr hP_part.substIso.toEquiv,
          show Nat.card (Σ m : MaximalModuleSubtype G, maximalModulePart G m) =
            ∑ m : MaximalModuleSubtype G, Nat.card m.1 by simp [Nat.card_eq_fintype_card]]
        exact (Finset.sum_le_sum fun m _ ↦ hfiber_le m).trans <|
          (by simp [Nat.card_eq_fintype_card] :
            ∑ _m : MaximalModuleSubtype G, M_prev =
              Nat.card (MaximalModuleSubtype G) * M_prev).le.trans
            (Nat.mul_le_mul_right M_prev hW_le)
      · obtain ⟨A, Bset, hAne, hBne, hdisj, huniv, hcomp⟩ :=
          exists_disjoint_union_univ_isCompleteBetween_of_not_connected_compl hconn_compl
        have hpart_le : ∀ {S : Set V}, S.Nonempty → S ≠ Set.univ → G.IsModule S →
            Nat.card S ≤ M_prev := fun {S} hSne hSuniv hSmod ↦ by
          have hle := IsVertexCritical.toNat_chromaticNumber_induce_le_sub_one hG_crit hSuniv
          exact hle_M (one_le_toNat_chromaticNumber_induce G hSne) (by omega)
            (G.induce S) (hℋ.induce hG_ℋ S) (IsVertexCritical.induce_of_isModule hG_crit hSmod)
        have hA_le := hpart_le hAne
          (fun h ↦ let ⟨b, hb⟩ := hBne; Set.disjoint_left.mp hdisj (h ▸ Set.mem_univ b) hb)
          (isModule_left_of_union_univ_isCompleteBetween huniv hcomp)
        have hB_le := hpart_le hBne
          (fun h ↦ let ⟨a, ha⟩ := hAne; Set.disjoint_left.mp hdisj ha (h ▸ Set.mem_univ a))
          (isModule_left_of_union_univ_isCompleteBetween (Set.union_comm A Bset ▸ huniv) hcomp.symm)
        let eqv : A ⊕ Bset ≃ V :=
          { toFun := Sum.elim Subtype.val Subtype.val
            invFun := fun v ↦ if hv : v ∈ A then .inl ⟨v, hv⟩ else
              .inr ⟨v, (Set.eq_univ_iff_forall.mp huniv v).resolve_left hv⟩
            left_inv := fun x ↦ by
              rcases x with ⟨a, ha⟩ | ⟨b, hb⟩
              · simp [ha]
              · simp [Set.disjoint_right.mp hdisj hb]
            right_inv := fun v ↦ by by_cases hv : v ∈ A <;> simp [hv] }
        have hcard_eq : Nat.card V = Nat.card A + Nat.card Bset := by
          rw [← Nat.card_congr eqv, Nat.card_sum]
        exact (by omega : Nat.card V ≤ 2 * M_prev).trans (le_max_left _ _)

/-- **`finGraphIsoClass` Finiteness Equivalence**: for any isomorphism-invariant graph predicate
`P : ∀ {X : Type u}, SimpleGraph X → Prop`, the set of finite isomorphism classes
`finGraphIsoClass.{u} P` is finite if and only if there is a uniform upper bound `C : ℕ` on
`Nat.card V` for every finite simple graph `G : SimpleGraph V` satisfying `P G`. -/
theorem finite_finGraphIsoClass_iff_exists_natCard_le
    {P : ∀ {X : Type u}, SimpleGraph X → Prop}
    (hP : ∀ ⦃X Y : Type u⦄ {G : SimpleGraph X} {H : SimpleGraph Y}, (G ≃g H) → P G → P H) :
    (finGraphIsoClass.{u} P).Finite ↔
      ∃ C : ℕ, ∀ {V : Type u} [Finite V] (G : SimpleGraph V), P G → Nat.card V ≤ C := by
  refine ⟨fun hfin ↦ ⟨hfin.toFinset.sup (fun c : FinGraphIso ↦ c.out.1), fun {V} _ G hG ↦ ?_⟩,
    fun ⟨C, hC⟩ ↦ ?_⟩
  · obtain ⟨e₀⟩ := nonempty_iso_out_toFinGraphIso G
    let e : G ≃g liftFinGraph.{u} (toFinGraphIso G).out.2 :=
      e₀.symm.trans (liftFinGraphIso.{u} (toFinGraphIso G).out.2).symm
    have hmem : toFinGraphIso G ∈ finGraphIsoClass.{u} P := mem_finGraphIsoClass_iff.mpr (hP e hG)
    have hcard : Nat.card V = (toFinGraphIso G).out.1 := by
      simpa only [Nat.card_fin] using (Nat.card_congr e₀.toEquiv).symm
    rw [hcard]
    exact Finset.le_sup (f := fun c : FinGraphIso ↦ c.out.1) (hfin.mem_toFinset.mpr hmem)
  · have hfin_sg : ∀ m : ℕ, Finite (SimpleGraph (Fin m)) := fun m ↦
      Finite.of_injective SimpleGraph.Adj fun _ _ ↦ SimpleGraph.ext
    have : Finite (Σ n : Fin (C + 1), SimpleGraph (Fin n.1)) := inferInstance
    let f : (Σ n : Fin (C + 1), SimpleGraph (Fin n.1)) → FinGraphIso :=
      fun x ↦ FinGraphIso.mk ⟨x.1.1, x.2⟩
    refine (Set.finite_range f).subset fun c hc ↦ ?_
    have hle : c.out.1 ≤ C := by
      simpa only [Nat.card_ulift, Nat.card_fin] using
        hC (liftFinGraph.{u} c.out.2) (mem_finGraphIsoClass_iff.mp hc)
    exact ⟨⟨⟨c.out.1, Nat.lt_succ_of_le hle⟩, c.out.2⟩,
      (toFinGraphIso_liftFinGraph.{u} c.out.2).symm.trans (toFinGraphIso_liftFinGraph_out.{u} c)⟩

end HereditaryCriticalBound

/-! ### 5. Concrete Benchmark Witnesses -/

section Benchmarks

/-- Positive benchmark witness: `{0, 2}` is a homogeneous set of the `4`-cycle `cycleGraph 4`. -/
theorem isHomogeneousSet_cycleGraph_four_pair :
    IsHomogeneousSet (cycleGraph 4) ({0, 2} : Set (Fin 4)) :=
  isHomogeneousSet_iff.mpr ⟨isModule_cycleGraph_four_pair, ⟨0, by simp, 2, by simp, by decide⟩,
    fun huniv ↦ by
      have h1 : (1 : Fin 4) ∈ ({0, 2} : Set (Fin 4)) := huniv ▸ Set.mem_univ 1; simp at h1⟩

/-- The `4`-cycle `cycleGraph 4` admits a homogeneous set. -/
theorem exists_isHomogeneousSet_cycleGraph_four :
    ∃ H : Set (Fin 4), IsHomogeneousSet (cycleGraph 4) H :=
  ⟨{0, 2}, isHomogeneousSet_cycleGraph_four_pair⟩

/-- Negative benchmark witness: the `5`-cycle `cycleGraph 5` has no homogeneous set. -/
theorem not_exists_isHomogeneousSet_cycleGraph_five :
    ¬ ∃ H : Set (Fin 5), IsHomogeneousSet (cycleGraph 5) H :=
  isPrimeGraph_iff_not_exists_isHomogeneousSet.mp (isPrimeGraph_cycleGraph_of_five_le (by decide))

/-- Hypothesis-sharpness witness for
`PaperLib.SimpleGraph.IsMaximalModule.isStrongModule_of_connected_of_connected_compl`: in the
connected graph `⊤ : SimpleGraph (Fin 3)` (whose complement `⊥` is disconnected), `{0, 1}` is a
maximal module that fails to be a strong module because `{1, 2}` strictly overlaps it. -/
theorem not_isStrongModule_top_fin_three_pair :
    IsMaximalModule (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) ∧
      ¬ IsStrongModule (⊤ : SimpleGraph (Fin 3)) ({0, 1} : Set (Fin 3)) := by
  refine ⟨isMaximalModule_iff_of_nontrivial.mpr <| maximal_subset_iff'.mpr
    ⟨⟨isModule_top _, fun huniv ↦ ?_⟩, fun N ⟨_, hNuniv⟩ hsub ↦ ?_⟩, fun hstr ↦ ?_⟩
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := huniv ▸ Set.mem_univ 2; simp at h2
  · intro x hxN; fin_cases x
    · exact Set.mem_insert 0 {1}
    · exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    · exfalso; apply hNuniv; ext y; fin_cases y
      · exact iff_of_true (hsub (by simp)) trivial
      · exact iff_of_true (hsub (by simp)) trivial
      · exact iff_of_true hxN trivial
  · rcases (isStrongModule_iff.mp hstr).2 (isModule_top ({1, 2} : Set (Fin 3))) with
      hdisj | h12 | h21
    · exact Set.disjoint_left.mp hdisj (by simp : (1 : Fin 3) ∈ ({0, 1} : Set (Fin 3))) (by simp)
    · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h12 (by simp); simp at h0
    · have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h21 (by simp); simp at h2

end Benchmarks

end PaperLib.SimpleGraph
