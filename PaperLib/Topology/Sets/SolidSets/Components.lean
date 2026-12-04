module

public import PaperLib.Topology.Sets.SolidSets.Defs

import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Complementary Components, Neighborhoods, and Interpolations

This module establishes the foundational point-set topological lemmas used throughout the theory of
solid and semisolid sets on locally compact, Hausdorff, connected, locally connected spaces:
compactness extraction for directed nets of closed and open sets, connectedness of closure-meeting
unions and pairwise intersecting families, locally compact connected neighborhood bases and
interpolation between compact and open sets (including finite disjoint unions of compact connected
sets), separation and connectedness properties of complementary connected components of open or
closed sets, finiteness of complementary components exiting a bounded open neighborhood,
boundedness of the union of all bounded complementary components, persistence and finiteness of
unbounded complementary components, and compactness/openness properties of the compact-open
complementary component intersection set.

## Main results

- `PaperLib.TopologicalSpace.exists_ge_subset_isOpen_of_antitone_isClosed`,
  `PaperLib.TopologicalSpace.exists_ge_subset_of_monotone_isOpen`: directed-net compactness
  principles for downward-directed nets of closed sets and upward-directed nets of open sets.
- `PaperLib.TopologicalSpace.isPreconnected_union_of_nonempty_closure_inter`,
  `PaperLib.TopologicalSpace.isConnected_union_of_nonempty_closure_inter`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isConnected_mem_nhds`,
  `PaperLib.TopologicalSpace.disjoint_closure_of_pairwiseDisjoint_isOpen`,
  `PaperLib.TopologicalSpace.disjoint_closure_connectedComponentIn_of_isOpen`,
  `PaperLib.TopologicalSpace.isPreconnected_iUnion_of_pairwise_inter_nonempty`,
  `PaperLib.TopologicalSpace.isPreconnected_union_sUnion_of_inter_nonempty`: closure-meeting
  unions, bounded open connected local bases, closure disjointness of disjoint open families and
  open components, and union connectedness criteria.
- `PaperLib.TopologicalSpace.exists_isBoundedOpen_isConnected_pair_mem`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_between_isCompact_isOpen`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isCompact_connected_between`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isConnected_between`,
  `PaperLib.TopologicalSpace.exists_isFiniteCompactConnected_between`: pairwise bounded connected
  enclosures and interpolation by bounded open, compact connected, and finite compact-connected
  sets.
- `PaperLib.TopologicalSpace.isClosed_of_mem_complComponents_of_isOpen`,
  `PaperLib.TopologicalSpace.closure_inter_nonempty_of_mem_complComponents_of_isOpen`,
  `PaperLib.TopologicalSpace.isOpen_of_mem_complComponents_of_isClosed`,
  `PaperLib.TopologicalSpace.inter_closure_nonempty_of_mem_complComponents_of_isClosed`,
  `PaperLib.TopologicalSpace.isPreconnected_union_sUnion_complComponents`,
  `PaperLib.TopologicalSpace.isConnected_of_mem_complComponents`,
  `PaperLib.TopologicalSpace.isPreconnected_compl_of_mem_complComponents`: topological and
  connectedness properties of complementary components of open or closed sets.
- `PaperLib.TopologicalSpace.finite_complComponents_not_subset_of_isBoundedOpen`,
  `PaperLib.TopologicalSpace.isBoundedOpen_sUnion_boundedComplComponents`,
  `PaperLib.TopologicalSpace.exists_mem_unboundedComplComponents_superset`,
  `PaperLib.TopologicalSpace.exists_mem_unboundedComplComponents_subset`,
  `PaperLib.TopologicalSpace.finite_unboundedComplComponents`,
  `PaperLib.TopologicalSpace.isCompact_and_isOpen_union_sUnion_boundedComplComponents_inter`:
  finiteness of exiting complementary components, bounded openness of the bounded-component union,
  inclusion and finiteness of unbounded complementary components, and the compact-open component
  intersection set.
- Domain-authentic witnesses on $\mathbb{R}$:
  `PaperLib.TopologicalSpace.unboundedComplComponents_Icc_real`,
  `PaperLib.TopologicalSpace.natCard_unboundedComplComponents_Icc_real`,
  `PaperLib.TopologicalSpace.exists_nonempty_compact_open_component_inter_real`.

## References

- G. T. Whyburn, *Analytic Topology*, Amer. Math. Soc. Colloq. Publ. **28**, 1942,
  doi:10.1090/coll/028.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989,
  ISBN 3-88538-006-4.
- J. F. Aarnes, *Quasi-states and quasi-measures*, Adv. Math. **86** (1991), 41–67,
  doi:10.1016/0001-8708(91)90035-6.
-/

public section

open Filter Function Set Topology TopologicalSpace

namespace PaperLib.TopologicalSpace

/-! ### Directed nets of closed and open sets -/

section DirectedNets

variable {X ι : Type*} [TopologicalSpace X] [Preorder ι] [IsDirected ι (· ≤ ·)]

/-- A downward-directed net of closed subsets with at least one compact member whose total
intersection lies inside an open set $U$ is eventually contained in $U$. -/
theorem exists_ge_subset_isOpen_of_antitone_isClosed {K : ι → Set X} {U : Set X} {α₁ : ι}
    (hK_anti : Antitone K) (hK_closed : ∀ α, IsClosed (K α))
    (hK_compact : IsCompact (K α₁)) (hU_open : IsOpen U) (h_sub : (⋂ α, K α) ⊆ U) :
    ∃ α₀, ∀ α ≥ α₀, K α ⊆ U := by
  have : Nonempty ι := ⟨α₁⟩
  have hdisj : Disjoint (K α₁) (⋂ α, K α ∩ Uᶜ) := by
    rw [disjoint_left]
    intro x _ hx
    have hx_inter : x ∈ ⋂ α, K α := mem_iInter.mpr fun α ↦ (mem_iInter.mp hx α).1
    exact (mem_iInter.mp hx α₁).2 (h_sub hx_inter)
  have hdir : Directed (· ⊇ ·) fun α ↦ K α ∩ Uᶜ := fun α β ↦ by
    obtain ⟨γ, hαγ, hβγ⟩ := directed_of (· ≤ ·) α β
    exact ⟨γ, inter_subset_inter_left Uᶜ (hK_anti hαγ),
      inter_subset_inter_left Uᶜ (hK_anti hβγ)⟩
  obtain ⟨β, hβ⟩ := hK_compact.elim_directed_family_closed (fun α ↦ K α ∩ Uᶜ)
    (fun α ↦ (hK_closed α).inter hU_open.isClosed_compl) hdisj hdir
  obtain ⟨α₀, hα₁, hβ₀⟩ := directed_of (· ≤ ·) α₁ β
  refine ⟨α₀, fun α hα x hx ↦ ?_⟩
  by_contra hxU
  exact disjoint_left.mp hβ (hK_anti (hα₁.trans hα) hx) ⟨hK_anti (hβ₀.trans hα) hx, hxU⟩

/-- An upward-directed net of open subsets whose union contains a compact set $K$ eventually
contains $K$. -/
theorem exists_ge_subset_of_monotone_isOpen [Nonempty ι] {U : ι → Set X} {K : Set X}
    (hU_mono : Monotone U) (hU_open : ∀ α, IsOpen (U α)) (hK : IsCompact K)
    (h_sub : K ⊆ ⋃ α, U α) :
    ∃ α₀, ∀ α ≥ α₀, K ⊆ U α := by
  obtain ⟨α₀, hα₀⟩ := hK.elim_directed_cover U hU_open h_sub hU_mono.directed_le
  exact ⟨α₀, fun α hα ↦ hα₀.trans (hU_mono hα)⟩

end DirectedNets

/-! ### Closure-meeting unions, local bases, and disjoint open components -/

section ConnectedUnionsAndBases

variable {X : Type*} [TopologicalSpace X]

/-- If two preconnected subsets $U$ and $F$ satisfy $\overline{U} \cap F \neq \emptyset$, then
$U \cup F$ is preconnected. -/
theorem isPreconnected_union_of_nonempty_closure_inter {U F : Set X}
    (hU : IsPreconnected U) (hF : IsPreconnected F) (h_inter : (closure U ∩ F).Nonempty) :
    IsPreconnected (U ∪ F) := by
  obtain ⟨p, hpU, hpF⟩ := h_inter
  have hUp : IsPreconnected (insert p U) :=
    hU.subset_closure (subset_insert p U) (insert_subset_iff.mpr ⟨hpU, subset_closure⟩)
  have heq : insert p U ∪ F = U ∪ F := by
    rw [insert_union, insert_eq_of_mem (mem_union_right U hpF)]
  exact heq ▸ hUp.union' ⟨p, mem_insert p U, hpF⟩ hF

/-- If two preconnected subsets $U$ and $F$ satisfy $\overline{U} \cap F \neq \emptyset$, then
$U \cup F$ is connected. -/
theorem isConnected_union_of_nonempty_closure_inter {U F : Set X}
    (hU : IsPreconnected U) (hF : IsPreconnected F) (h_inter : (closure U ∩ F).Nonempty) :
    IsConnected (U ∪ F) :=
  ⟨⟨h_inter.some, mem_union_right U h_inter.some_mem.2⟩,
    isPreconnected_union_of_nonempty_closure_inter hU hF h_inter⟩

/-- In a locally compact Hausdorff locally connected space, every point in an open set $U$ has a
bounded open connected neighborhood $V$ whose closure is contained in $U$. -/
theorem exists_isBoundedOpen_isConnected_mem_nhds [T2Space X] [WeaklyLocallyCompactSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V, IsBoundedOpen V ∧ IsConnected V ∧ x ∈ V ∧ closure V ⊆ U := by
  obtain ⟨W, hWo, hxW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure isCompact_singleton hU (singleton_subset_iff.mpr hx)
  obtain ⟨V, hVW, hVo, hxV, hVc⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x W
      (hWo.mem_nhds (singleton_subset_iff.mp hxW))
  have hV_rc : IsRelCompact V :=
    isRelCompact_iff.mpr (hWc.of_isClosed_subset isClosed_closure (closure_mono hVW))
  exact ⟨V, ⟨hVo, hV_rc⟩, hVc, hxV, (closure_mono hVW).trans hWU⟩

/-- Distinct members of a pairwise disjoint family of open sets have closures disjoint from the
other members. -/
theorem disjoint_closure_of_pairwiseDisjoint_isOpen {ι : Type*} {V : ι → Set X}
    (hdisj : Pairwise (Disjoint on V)) (hopen : ∀ t, IsOpen (V t)) {t r : ι} (hne : t ≠ r) :
    Disjoint (closure (V t)) (V r) :=
  (hdisj hne).closure_left (hopen r)

/-- In a locally connected space, distinct connected components of an open set $V$ have closures
disjoint from the other components. -/
theorem disjoint_closure_connectedComponentIn_of_isOpen [LocallyConnectedSpace X]
    {V : Set X} (hV : IsOpen V) {x y : X}
    (hne : connectedComponentIn V x ≠ connectedComponentIn V y) :
    Disjoint (closure (connectedComponentIn V x)) (connectedComponentIn V y) := by
  refine Disjoint.closure_left ?_ hV.connectedComponentIn
  refine disjoint_left.mpr fun z hzx hzy ↦ hne ?_
  exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm

/-- The union of a family of preconnected sets any two distinct members of which intersect is
preconnected. -/
theorem isPreconnected_iUnion_of_pairwise_inter_nonempty {ι : Type*} {E : ι → Set X}
    (hE : ∀ t, IsPreconnected (E t)) (hinter : ∀ {t r}, t ≠ r → (E t ∩ E r).Nonempty) :
    IsPreconnected (⋃ t, E t) := by
  refine IsPreconnected.iUnion_of_reflTransGen hE fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (hinter hij)

private lemma isPreconnected_union_sUnion_of_forall
    {A : Set X} {S : Set (Set X)} {a : X} (ha : a ∈ A) (hS_ne : S.Nonempty)
    (hAB : ∀ B ∈ S, IsPreconnected (A ∪ B)) : IsPreconnected (A ∪ ⋃₀ S) := by
  obtain ⟨B₀, hB₀⟩ := hS_ne
  have heq : A ∪ ⋃₀ S = ⋃₀ ((fun B ↦ A ∪ B) '' S) := by
    ext x
    simp only [mem_union, mem_sUnion, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro (hxA | ⟨B, hBS, hxB⟩)
      · exact ⟨B₀, hB₀, Or.inl hxA⟩
      · exact ⟨B, hBS, Or.inr hxB⟩
    · rintro ⟨B, hBS, hxA | hxB⟩
      · exact Or.inl hxA
      · exact Or.inr ⟨B, hBS, hxB⟩
  rw [heq]
  refine isPreconnected_sUnion a _ ?_ ?_
  · rintro _ ⟨B, -, rfl⟩
    exact Or.inl ha
  · rintro _ ⟨B, hBS, rfl⟩
    exact hAB B hBS

/-- The union of a preconnected set $A$ with a family $S$ of preconnected sets each intersecting $A$
is preconnected. -/
theorem isPreconnected_union_sUnion_of_inter_nonempty {A : Set X} {S : Set (Set X)}
    (hA : IsPreconnected A) (hS : ∀ B ∈ S, IsPreconnected B ∧ (A ∩ B).Nonempty) :
    IsPreconnected (A ∪ ⋃₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simpa using hA
  obtain ⟨a, haA, -⟩ := (hS B₀ hB₀).2
  exact isPreconnected_union_sUnion_of_forall haA ⟨B₀, hB₀⟩
    fun B hBS ↦ hA.union' (hS B hBS).2 (hS B hBS).1

end ConnectedUnionsAndBases

/-! ### Pairwise bounded connected enclosures and interpolation -/

section Interpolation

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact Hausdorff locally connected space, any two points $x, y$ of a
preconnected open set $U$ lie in a bounded open connected subset $V$ with
$\overline{V} \subseteq U$. -/
theorem exists_isBoundedOpen_isConnected_pair_mem [T2Space X] [WeaklyLocallyCompactSpace X]
    [LocallyConnectedSpace X] {U : Set X} (hU : IsOpen U) (hU_pre : IsPreconnected U)
    {x y : X} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ V, IsBoundedOpen V ∧ IsConnected V ∧ x ∈ V ∧ y ∈ V ∧ closure V ⊆ U := by
  let A : Set X :=
    {z ∈ U | ∃ V, IsBoundedOpen V ∧ IsConnected V ∧ x ∈ V ∧ z ∈ V ∧ closure V ⊆ U}
  have hxA : x ∈ A := by
    obtain ⟨V, hV, hVc, hxV, hVU⟩ := exists_isBoundedOpen_isConnected_mem_nhds hU hx
    exact ⟨hx, V, hV, hVc, hxV, hxV, hVU⟩
  have hA_open : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨-, V, hV, hVc, hxV, hzV, hVU⟩
    refine mem_of_superset (hV.isOpen.mem_nhds hzV) fun w hwV ↦ ?_
    exact ⟨hVU (subset_closure hwV), V, hV, hVc, hxV, hwV, hVU⟩
  have hUA_open : IsOpen (U \ A) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzA⟩
    obtain ⟨W, hW, hWc, hzW, hWU⟩ := exists_isBoundedOpen_isConnected_mem_nhds hU hzU
    refine mem_of_superset (hW.isOpen.mem_nhds hzW) fun w hwW ↦ ⟨hWU (subset_closure hwW), ?_⟩
    rintro ⟨-, V, hV, hVc, hxV, hwV, hVU⟩
    refine hzA ⟨hzU, V ∪ W, hV.union hW, hVc.union ⟨w, hwV, hwW⟩ hWc,
      Or.inl hxV, Or.inr hzW, ?_⟩
    rw [closure_union]
    exact union_subset hVU hWU
  have hU_sub : U ⊆ A := by
    refine hU_pre.subset_left_of_subset_union hA_open hUA_open disjoint_sdiff_self_right
      (fun z hz ↦ ?_) ⟨x, hx, hxA⟩
    by_cases hzA : z ∈ A
    · exact Or.inl hzA
    · exact Or.inr ⟨hz, hzA⟩
  exact (hU_sub hy).2

/-- In a locally compact Hausdorff space, between a compact set $K$ and an open superset $U$ there
is a bounded open set $V$ with $K \subseteq V \subseteq \overline{V} \subseteq U$. -/
theorem exists_isBoundedOpen_between_isCompact_isOpen [T2Space X] [WeaklyLocallyCompactSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V, IsBoundedOpen V ∧ K ⊆ V ∧ closure V ⊆ U := by
  obtain ⟨V, hVo, hKV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  exact ⟨V, ⟨hVo, isRelCompact_iff.mpr hVc⟩, hKV, hVU⟩

/-- In a locally compact Hausdorff locally connected space, if $K \subseteq U$ with $K$ compact,
$U$ open, and either $K$ or $U$ preconnected, then there exists a bounded open preconnected set
$V$ with $K \subseteq V \subseteq \overline{V} \subseteq U$ such that $\overline{V}$ is compact and
preconnected. -/
theorem exists_isBoundedOpen_isCompact_connected_between [T2Space X]
    [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hconn : IsPreconnected K ∨ IsPreconnected U) :
    ∃ V, IsBoundedOpen V ∧ IsPreconnected V ∧ IsCompact (closure V) ∧
      IsPreconnected (closure V) ∧ K ⊆ V ∧ closure V ⊆ U := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · refine ⟨∅, isBoundedOpen_empty, isPreconnected_empty, ?_, ?_, Subset.rfl, ?_⟩ <;>
      simp [isPreconnected_empty]
  have hex : ∀ x ∈ K, ∃ V, IsBoundedOpen V ∧ IsConnected V ∧ x ∈ V ∧ closure V ⊆ U :=
    fun x hx ↦ exists_isBoundedOpen_isConnected_mem_nhds hU (hKU hx)
  choose V hV_bo hV_conn hxV hVU using hex
  have hK_cov : K ⊆ ⋃ x : K, V x.1 x.2 := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ V x.1 x.2)
    (fun x ↦ (hV_bo x.1 x.2).isOpen) hK_cov
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hKne
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (ht hx₀)
    exact ⟨y, hy⟩
  rcases hconn with hK_pre | hU_pre
  · let W := ⋃ x ∈ t, V x.1 x.2
    have hW_open : IsOpen W := isOpen_biUnion fun x _ ↦ (hV_bo x.1 x.2).isOpen
    have hW_cl : closure W = ⋃ x ∈ t, closure (V x.1 x.2) := t.finite_toSet.closure_biUnion _
    have hW_comp : IsCompact (closure W) := by
      rw [hW_cl]
      exact t.isCompact_biUnion fun x _ ↦ isRelCompact_iff.mp (hV_bo x.1 x.2).isRelCompact
    have hWU : closure W ⊆ U := by
      rw [hW_cl]
      exact iUnion₂_subset fun x _ ↦ hVU x.1 x.2
    have hW_pre : IsPreconnected W := by
      have hS_eq : ⋃₀ ((fun x : t ↦ V x.1.1 x.1.2) '' univ) = W := by
        rw [sUnion_image, biUnion_univ]
        ext z
        simp only [W, mem_iUnion, Subtype.exists]
      have hW_eq : W = K ∪ ⋃₀ ((fun x : t ↦ V x.1.1 x.1.2) '' univ) := by
        rw [hS_eq, union_eq_right.mpr ht]
      rw [hW_eq]
      refine isPreconnected_union_sUnion_of_inter_nonempty hK_pre ?_
      rintro _ ⟨x, -, rfl⟩
      exact ⟨(hV_conn x.1.1 x.1.2).isPreconnected, ⟨x.1.1, x.1.2, hxV x.1.1 x.1.2⟩⟩
    exact ⟨W, ⟨hW_open, isRelCompact_iff.mpr hW_comp⟩, hW_pre, hW_comp, hW_pre.closure, ht, hWU⟩
  · obtain ⟨x₀, _⟩ := ht_ne
    have hpair : ∀ x : K, ∃ W, IsBoundedOpen W ∧ IsConnected W ∧ x₀.1 ∈ W ∧ x.1 ∈ W ∧
        closure W ⊆ U :=
      fun x ↦ exists_isBoundedOpen_isConnected_pair_mem hU hU_pre (hKU x₀.2) (hKU x.2)
    choose P hP_bo hP_conn hx₀P hxP hPU using hpair
    let W := ⋃ x ∈ t, (V x.1 x.2 ∪ P x)
    have hW_open : IsOpen W :=
      isOpen_biUnion fun x _ ↦ (hV_bo x.1 x.2).isOpen.union (hP_bo x).isOpen
    have hW_cl : closure W = ⋃ x ∈ t, closure (V x.1 x.2 ∪ P x) :=
      t.finite_toSet.closure_biUnion _
    have hW_comp : IsCompact (closure W) := by
      rw [hW_cl]
      refine t.isCompact_biUnion fun x _ ↦ ?_
      rw [closure_union]
      exact (isRelCompact_iff.mp (hV_bo x.1 x.2).isRelCompact).union
        (isRelCompact_iff.mp (hP_bo x).isRelCompact)
    have hWU : closure W ⊆ U := by
      rw [hW_cl]
      refine iUnion₂_subset fun x _ ↦ ?_
      rw [closure_union]
      exact union_subset (hVU x.1 x.2) (hPU x)
    have hW_pre : IsPreconnected W := by
      have heq : W = ⋃₀ ((fun x : t ↦ V x.1.1 x.1.2 ∪ P x.1) '' univ) := by
        rw [sUnion_image, biUnion_univ]
        ext z
        simp only [W, mem_iUnion, Subtype.exists]
      rw [heq]
      refine isPreconnected_sUnion x₀.1 _ ?_ ?_
      · rintro _ ⟨x, -, rfl⟩
        exact Or.inr (hx₀P x.1)
      · rintro _ ⟨x, -, rfl⟩
        exact (hV_conn x.1.1 x.1.2).isPreconnected.union' ⟨x.1.1, hxV x.1.1 x.1.2, hxP x.1⟩
          (hP_conn x.1).isPreconnected
    have hKW : K ⊆ W := ht.trans (iUnion₂_mono fun _ _ ↦ subset_union_left)
    exact ⟨W, ⟨hW_open, isRelCompact_iff.mpr hW_comp⟩, hW_pre, hW_comp, hW_pre.closure, hKW, hWU⟩

/-- In a locally compact Hausdorff locally connected space, if $K \subseteq U$ with $K$ compact,
$U$ open, and either $K$ or $U$ connected, then there exists a bounded open connected set $V$ with
$K \subseteq V \subseteq \overline{V} \subseteq U$ such that $\overline{V}$ is compact and
connected. -/
theorem exists_isBoundedOpen_isConnected_between [T2Space X]
    [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hconn : IsConnected K ∨ IsConnected U) :
    ∃ V, IsBoundedOpen V ∧ IsConnected V ∧ IsCompact (closure V) ∧
      IsConnected (closure V) ∧ K ⊆ V ∧ closure V ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rcases hconn with hK_conn | hU_conn
    · exact False.elim (not_nonempty_empty hK_conn.nonempty)
    obtain ⟨x₀, hx₀⟩ := hU_conn.nonempty
    obtain ⟨V, hV_bo, hV_conn, -, hVU⟩ := exists_isBoundedOpen_isConnected_mem_nhds hU hx₀
    exact ⟨V, hV_bo, hV_conn, isRelCompact_iff.mp hV_bo.isRelCompact, hV_conn.closure,
      empty_subset V, hVU⟩
  · have hpre : IsPreconnected K ∨ IsPreconnected U :=
      hconn.elim (fun h ↦ Or.inl h.isPreconnected) (fun h ↦ Or.inr h.isPreconnected)
    obtain ⟨V, hV_bo, hV_pre, hVc_comp, hVc_pre, hKV, hVU⟩ :=
      exists_isBoundedOpen_isCompact_connected_between hK hU hKU hpre
    have hV_ne : V.Nonempty := hKne.mono hKV
    exact ⟨V, hV_bo, ⟨hV_ne, hV_pre⟩, hVc_comp, ⟨hV_ne.mono subset_closure, hVc_pre⟩, hKV, hVU⟩

/-- In a locally compact Hausdorff locally connected space, any compact set $K$ inside an open set
$U$ can be interpolated by a finite union of compact connected sets $C \in \mathscr{K}_0(X)$ with
$K \subseteq C \subseteq U$. -/
theorem exists_isFiniteCompactConnected_between [T2Space X]
    [WeaklyLocallyCompactSpace X] [LocallyConnectedSpace X] {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C, IsFiniteCompactConnected C ∧ K ⊆ C ∧ C ⊆ U := by
  classical
  have hK_cov : K ⊆ ⋃ x : K, connectedComponentIn U x.1 :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_connectedComponentIn (hKU hx)⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ connectedComponentIn U x.1)
    (fun _ ↦ hU.connectedComponentIn) hK_cov
  let F : Finset (Set X) := t.image fun x : K ↦ connectedComponentIn U x.1
  have hF_open : ∀ W ∈ F, IsOpen W := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨x, -, rfl⟩
    exact hU.connectedComponentIn
  have hF_conn : ∀ W ∈ F, IsConnected W := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨x, -, rfl⟩
    exact isConnected_connectedComponentIn_iff.mpr (hKU x.2)
  have hF_sub : ∀ W ∈ F, W ⊆ U := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨x, -, rfl⟩
    exact connectedComponentIn_subset U x.1
  have hF_disj : (F : Set (Set X)).PairwiseDisjoint id := by
    intro W₁ hW₁ W₂ hW₂ hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₁) with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hW₂) with ⟨x₂, -, rfl⟩
    exact disjoint_left.mpr fun z hz₁ hz₂ ↦
      hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hKF : K ⊆ ⋃ W ∈ F, W := by
    intro z hz
    obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.mp (ht hz)
    exact mem_biUnion (Finset.mem_image_of_mem _ hxt) hzx
  have hKW_comp : ∀ W ∈ F, IsCompact (K ∩ W) := by
    intro W hW
    have heq : K ∩ W = K \ ⋃ W' ∈ F.erase W, W' := by
      ext z
      constructor
      · rintro ⟨hzK, hzW⟩
        refine ⟨hzK, ?_⟩
        simp only [mem_iUnion, Finset.mem_erase, exists_prop, not_exists, not_and]
        intro W' ⟨hne, hW'⟩ hzW'
        exact disjoint_left.mp (hF_disj hW hW' (Ne.symm hne)) hzW hzW'
      · rintro ⟨hzK, hz_not⟩
        refine ⟨hzK, ?_⟩
        obtain ⟨W', hW', hzW'⟩ := mem_iUnion₂.mp (hKF hzK)
        by_cases hWW' : W' = W
        · exact hWW' ▸ hzW'
        · exfalso
          exact hz_not (mem_biUnion (Finset.mem_erase.mpr ⟨hWW', hW'⟩) hzW')
    rw [heq]
    exact hK.diff (isOpen_biUnion fun W' hW' ↦ hF_open W' (Finset.mem_of_mem_erase hW'))
  have hC : ∀ W : Set X,
      ∃ C', (W ∈ F → IsCompact C' ∧ IsPreconnected C' ∧ K ∩ W ⊆ C' ∧ C' ⊆ W) := by
    intro W
    by_cases hW : W ∈ F
    · obtain ⟨V, -, -, hVc_comp, hVc_pre, hKV, hVW⟩ :=
        exists_isBoundedOpen_isCompact_connected_between (hKW_comp W hW) (hF_open W hW)
          inter_subset_right (Or.inr (hF_conn W hW).isPreconnected)
      exact ⟨closure V, fun _ ↦ ⟨hVc_comp, hVc_pre, hKV.trans subset_closure, hVW⟩⟩
    · exact ⟨∅, fun h ↦ absurd h hW⟩
  choose C hC using hC
  refine ⟨⋃ W ∈ F, C W, IsFiniteCompactConnected.biUnion fun W hW ↦ ?_, ?_, ?_⟩
  · exact isFiniteCompactConnected_of_isCompact_of_isPreconnected (hC W hW).1 (hC W hW).2.1
  · intro z hzK
    obtain ⟨W, hWF, hzW⟩ := mem_iUnion₂.mp (hKF hzK)
    exact mem_biUnion hWF ((hC W hWF).2.2.1 ⟨hzK, hzW⟩)
  · exact iUnion₂_subset fun W hW ↦ (hC W hW).2.2.2.trans (hF_sub W hW)

end Interpolation

/-! ### Complementary components of open or closed sets -/

section ComplComponents

variable {X : Type*} [TopologicalSpace X]

/-- Every complementary component of an open set is closed. -/
theorem isClosed_of_mem_complComponents_of_isOpen {A B : Set X}
    (hA : IsOpen A) (hB : B ∈ complComponents A) : IsClosed B := by
  rcases mem_complComponents_iff.mp hB with ⟨x, -, rfl⟩
  exact hA.isClosed_compl.connectedComponentIn

/-- In a connected locally connected space, every complementary component of a nonempty open set
$A$ meets $\overline{A}$. -/
theorem closure_inter_nonempty_of_mem_complComponents_of_isOpen [PreconnectedSpace X]
    [LocallyConnectedSpace X] {A B : Set X} (hAne : A.Nonempty) (hA : IsOpen A)
    (hB : B ∈ complComponents A) : (closure A ∩ B).Nonempty := by
  rcases mem_complComponents_iff.mp hB with ⟨x, hx, rfl⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hB_sub : connectedComponentIn Aᶜ x ⊆ (closure A)ᶜ := fun y hy hycl ↦ by
    have : y ∈ closure A ∩ connectedComponentIn Aᶜ x := ⟨hycl, hy⟩
    rw [hdisj] at this
    exact this
  let V := connectedComponentIn (closure A)ᶜ x
  have hxcl : x ∈ (closure A)ᶜ := hB_sub (mem_connectedComponentIn hx)
  have hV_open : IsOpen V := isClosed_closure.isOpen_compl.connectedComponentIn
  have hBV : connectedComponentIn Aᶜ x ⊆ V :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) hB_sub
  have hVB : V ⊆ connectedComponentIn Aᶜ x :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxcl) ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.mpr subset_closure))
  have hclopen : IsClopen (connectedComponentIn Aᶜ x) :=
    ⟨hA.isClosed_compl.connectedComponentIn, (hBV.antisymm hVB) ▸ hV_open⟩
  have huniv := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨a, ha⟩ := hAne
  have ha_in : a ∈ connectedComponentIn Aᶜ x := huniv ▸ mem_univ a
  exact connectedComponentIn_subset Aᶜ x ha_in ha

/-- In a locally connected space, every complementary component of a closed set is open. -/
theorem isOpen_of_mem_complComponents_of_isClosed [LocallyConnectedSpace X] {A B : Set X}
    (hA : IsClosed A) (hB : B ∈ complComponents A) : IsOpen B := by
  rcases mem_complComponents_iff.mp hB with ⟨x, -, rfl⟩
  exact hA.isOpen_compl.connectedComponentIn

/-- In a connected locally connected space, the closure of every complementary component of a
nonempty closed set $A$ meets $A$. -/
theorem inter_closure_nonempty_of_mem_complComponents_of_isClosed [PreconnectedSpace X]
    [LocallyConnectedSpace X] {A B : Set X} (hAne : A.Nonempty) (hA : IsClosed A)
    (hB : B ∈ complComponents A) : (A ∩ closure B).Nonempty := by
  rcases mem_complComponents_iff.mp hB with ⟨x, hx, rfl⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hcl_sub : closure (connectedComponentIn Aᶜ x) ⊆ Aᶜ := fun y hy hyA ↦ by
    have : y ∈ A ∩ closure (connectedComponentIn Aᶜ x) := ⟨hyA, hy⟩
    rw [hdisj] at this
    exact this
  have hclosed : IsClosed (connectedComponentIn Aᶜ x) :=
    closure_subset_iff_isClosed.mp
      (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hx)) hcl_sub)
  have hclopen : IsClopen (connectedComponentIn Aᶜ x) :=
    ⟨hclosed, hA.isOpen_compl.connectedComponentIn⟩
  have huniv := hclopen.eq_univ ⟨x, mem_connectedComponentIn hx⟩
  obtain ⟨a, ha⟩ := hAne
  have ha_in : a ∈ connectedComponentIn Aᶜ x := huniv ▸ mem_univ a
  exact connectedComponentIn_subset Aᶜ x ha_in ha

/-- In a connected locally connected space, if $A$ is open or closed and preconnected, and $S$ is
any family of complementary components of $A$, then $A \cup \bigcup_0 S$ is preconnected. -/
theorem isPreconnected_union_sUnion_complComponents [PreconnectedSpace X]
    [LocallyConnectedSpace X] {A : Set X} {S : Set (Set X)}
    (hA : IsOpenOrClosed A) (hA_pre : IsPreconnected A) (hS : S ⊆ complComponents A) :
    IsPreconnected (A ∪ ⋃₀ S) := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · rw [empty_union]
    rcases S.eq_empty_or_nonempty with rfl | ⟨B, hBS⟩
    · simp [isPreconnected_empty]
    have hS_univ : ⋃₀ S = univ := by
      refine Subset.antisymm (subset_univ _) fun y _ ↦ ⟨B, hBS, ?_⟩
      rcases mem_complComponents_iff.mp (hS hBS) with ⟨x, -, rfl⟩
      rw [compl_empty, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact mem_univ y
    rw [hS_univ]
    exact isPreconnected_univ
  rcases S.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simpa using hA_pre
  obtain ⟨a, haA⟩ := hAne
  refine isPreconnected_union_sUnion_of_forall haA ⟨B₀, hB₀⟩ fun B hBS ↦ ?_
  have hB_pre := isPreconnected_of_mem_complComponents (hS hBS)
  rcases isOpenOrClosed_iff.mp hA with hAo | hAc
  · exact isPreconnected_union_of_nonempty_closure_inter hA_pre hB_pre
      (closure_inter_nonempty_of_mem_complComponents_of_isOpen ⟨a, haA⟩ hAo (hS hBS))
  · rw [union_comm]
    exact isPreconnected_union_of_nonempty_closure_inter hB_pre hA_pre
      (by
        rw [inter_comm]
        exact inter_closure_nonempty_of_mem_complComponents_of_isClosed ⟨a, haA⟩ hAc (hS hBS))

/-- Every complementary component of any subset $A \subseteq X$ is connected. -/
theorem isConnected_of_mem_complComponents {A B : Set X} (hB : B ∈ complComponents A) :
    IsConnected B :=
  ⟨nonempty_of_mem_complComponents hB, isPreconnected_of_mem_complComponents hB⟩

/-- In a connected locally connected space, every complementary component $B$ of an open or
closed preconnected set $A$ has preconnected complement $B^c$. -/
theorem isPreconnected_compl_of_mem_complComponents [PreconnectedSpace X]
    [LocallyConnectedSpace X] {A B : Set X} (hA : IsOpenOrClosed A)
    (hA_pre : IsPreconnected A) (hB : B ∈ complComponents A) :
    IsPreconnected Bᶜ := by
  have heq : Bᶜ = A ∪ ⋃₀ (complComponents A \ {B}) := by
    ext x
    constructor
    · intro hxB
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · have hxAc : x ∈ Aᶜ := hxA
        rw [← sUnion_complComponents A] at hxAc
        obtain ⟨B', hB', hxB'⟩ := mem_sUnion.mp hxAc
        refine Or.inr ⟨B', ⟨hB', fun hne ↦ hxB (hne ▸ hxB')⟩, hxB'⟩
    · rintro (hxA | ⟨B', ⟨hB', hne⟩, hxB'⟩)
      · exact fun hxB ↦ subset_compl_of_mem_complComponents hB hxB hxA
      · exact fun hxB ↦ disjoint_left.mp (disjoint_of_mem_complComponents hB hB'
          (Ne.symm hne)) hxB hxB'
  rw [heq]
  exact isPreconnected_union_sUnion_complComponents hA hA_pre sdiff_subset

end ComplComponents

/-! ### Finiteness of exiting components, bounded component union, and unbounded components -/

section BoundedAndUnboundedComponents

variable {X : Type*} [TopologicalSpace X]

/-- In a connected locally connected Hausdorff space, if $K$ is compact and $U$ is bounded open
with $K \subseteq U$, then only finitely many complementary components of $K$ fail to lie inside
$U$. -/
theorem finite_complComponents_not_subset_of_isBoundedOpen [T2Space X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsBoundedOpen U)
    (hKU : K ⊆ U) :
    {B ∈ complComponents K | ¬ B ⊆ U}.Finite := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · have hsub : {B ∈ complComponents (∅ : Set X) | ¬ B ⊆ U} ⊆ {univ} := by
      rintro B ⟨hB, -⟩
      rcases mem_complComponents_iff.mp hB with ⟨x, -, rfl⟩
      rw [mem_singleton_iff, compl_empty, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ]
    exact (finite_singleton _).subset hsub
  have hfr_comp : IsCompact (frontier U) :=
    (isRelCompact_iff.mp hU.isRelCompact).of_isClosed_subset isClosed_frontier
      frontier_subset_closure
  have hfr_cov : frontier U ⊆ ⋃ B ∈ complComponents K, B := by
    intro x hx
    have hxUc : x ∈ Uᶜ := fun hxU ↦ hx.2 (hU.isOpen.interior_eq.symm ▸ hxU)
    have hxKc : x ∈ Kᶜ := fun hxK ↦ hxUc (hKU hxK)
    rw [← sUnion_complComponents K, sUnion_eq_biUnion] at hxKc
    exact hxKc
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hfr_comp.elim_finite_subcover_image
    (fun B hB ↦ isOpen_of_mem_complComponents_of_isClosed hK.isClosed hB) hfr_cov
  refine hF_fin.subset fun B ⟨hBK, hBnU⟩ ↦ ?_
  have hB_pre : IsPreconnected B := isPreconnected_of_mem_complComponents hBK
  obtain ⟨k, hkK, hk_cl⟩ :=
    inter_closure_nonempty_of_mem_complComponents_of_isClosed hKne hK.isClosed hBK
  obtain ⟨u, huU, huB⟩ := mem_closure_iff.mp hk_cl U hU.isOpen (hKU hkK)
  obtain ⟨b, hbB, hbU⟩ := not_subset.mp hBnU
  obtain ⟨p, hpB, hp_fr⟩ := hB_pre.inter_frontier_nonempty ⟨u, huB, huU⟩ ⟨b, hbB, hbU⟩
  obtain ⟨B', hB'F, hpB'⟩ := mem_iUnion₂.mp (hF_cov hp_fr)
  have hBB' : B = B' := by
    by_contra hne
    exact disjoint_left.mp (disjoint_of_mem_complComponents hBK (hFK hB'F) hne) hpB hpB'
  exact hBB' ▸ hB'F

/-- In a locally compact Hausdorff connected locally connected space, the union of all bounded
complementary components of a compact set $K$ is bounded open. -/
theorem isBoundedOpen_sUnion_boundedComplComponents [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {K : Set X} (hK : IsCompact K) :
    IsBoundedOpen (⋃₀ boundedComplComponents K) := by
  have hW_open : IsOpen (⋃₀ boundedComplComponents K) :=
    isOpen_sUnion fun B hB ↦ isOpen_of_mem_complComponents_of_isClosed hK.isClosed hB.1
  obtain ⟨V, hV_bo, hKV, -⟩ :=
    exists_isBoundedOpen_between_isCompact_isOpen hK isOpen_univ (subset_univ K)
  let F : Set (Set X) := {B ∈ boundedComplComponents K | ¬ B ⊆ V}
  have hF_fin : F.Finite :=
    (finite_complComponents_not_subset_of_isBoundedOpen hK hV_bo hKV).subset
      fun B ⟨hB, hn⟩ ↦ ⟨hB.1, hn⟩
  have hW_sub : ⋃₀ boundedComplComponents K ⊆ V ∪ ⋃₀ F := by
    rintro x ⟨B, hB, hxB⟩
    by_cases hBV : B ⊆ V
    · exact Or.inl (hBV hxB)
    · exact Or.inr ⟨B, ⟨hB, hBV⟩, hxB⟩
  have hcl_sub : closure (⋃₀ boundedComplComponents K) ⊆ closure V ∪ ⋃ B ∈ F, closure B := by
    refine (closure_mono hW_sub).trans ?_
    rw [closure_union, sUnion_eq_biUnion, hF_fin.closure_biUnion]
  have h_comp : IsCompact (closure V ∪ ⋃ B ∈ F, closure B) :=
    (isRelCompact_iff.mp hV_bo.isRelCompact).union
      (hF_fin.isCompact_biUnion fun B hB ↦ isRelCompact_iff.mp hB.1.2)
  exact ⟨hW_open, isRelCompact_iff.mpr (h_comp.of_isClosed_subset isClosed_closure hcl_sub)⟩

/-- If $A \subseteq B$, then every unbounded complementary component of $B$ is contained in an
unbounded complementary component of $A$. -/
theorem exists_mem_unboundedComplComponents_superset {A B C : Set X}
    (hAB : A ⊆ B) (hC : C ∈ unboundedComplComponents B) :
    ∃ D ∈ unboundedComplComponents A, C ⊆ D := by
  rcases mem_unboundedComplComponents_iff.mp hC with ⟨hCB, hC_unb⟩
  rcases mem_complComponents_iff.mp hCB with ⟨x, hxB, rfl⟩
  have hxA : x ∈ Aᶜ := compl_subset_compl.mpr hAB hxB
  have hsub : connectedComponentIn Bᶜ x ⊆ connectedComponentIn Aᶜ x :=
    connectedComponentIn_mono x (compl_subset_compl.mpr hAB)
  refine ⟨connectedComponentIn Aᶜ x, ⟨⟨x, hxA, rfl⟩, fun hrc ↦ hC_unb (hrc.mono hsub)⟩, hsub⟩

/-- In a locally compact Hausdorff connected locally connected space, if $A \subseteq B$ with $B$
bounded open or compact, then every unbounded complementary component of $A$ contains an unbounded
complementary component of $B$. -/
theorem exists_mem_unboundedComplComponents_subset [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A B D : Set X}
    (hB : IsBoundedOpenOrCompact B) (hAB : A ⊆ B) (hD : D ∈ unboundedComplComponents A) :
    ∃ C ∈ unboundedComplComponents B, C ⊆ D := by
  have compact_case : ∀ {K : Set X}, IsCompact K → A ⊆ K →
      ∃ C ∈ unboundedComplComponents K, C ⊆ D := by
    intro K hK hAK
    by_contra hnone
    push Not at hnone
    have hD_sub : D ⊆ K ∪ ⋃₀ boundedComplComponents K := by
      intro y hyD
      by_cases hyK : y ∈ K
      · exact Or.inl hyK
      · have hyKc : y ∈ Kᶜ := hyK
        let C := connectedComponentIn Kᶜ y
        have hCK : C ∈ complComponents K := ⟨y, hyKc, rfl⟩
        rcases mem_unboundedComplComponents_iff.mp hD with ⟨hDA, -⟩
        rcases mem_complComponents_iff.mp hDA with ⟨x₀, -, rfl⟩
        have hCD : C ⊆ connectedComponentIn Aᶜ x₀ := by
          rw [connectedComponentIn_eq hyD]
          exact connectedComponentIn_mono y (compl_subset_compl.mpr hAK)
        have hC_rc : IsRelCompact C := by
          by_contra hC_unb
          exact hnone C ⟨hCK, hC_unb⟩ hCD
        exact Or.inr ⟨C, ⟨hCK, hC_rc⟩, mem_connectedComponentIn hyKc⟩
    have hbdd_bo := isBoundedOpen_sUnion_boundedComplComponents hK
    have hsup_closed : IsClosed (K ∪ closure (⋃₀ boundedComplComponents K)) :=
      hK.isClosed.union isClosed_closure
    have hsup_comp : IsCompact (K ∪ closure (⋃₀ boundedComplComponents K)) :=
      hK.union (isRelCompact_iff.mp hbdd_bo.isRelCompact)
    have hD_cl_sub : closure D ⊆ K ∪ closure (⋃₀ boundedComplComponents K) :=
      closure_minimal (hD_sub.trans (union_subset_union_right K subset_closure)) hsup_closed
    exact hD.2 (isRelCompact_iff.mpr (hsup_comp.of_isClosed_subset isClosed_closure hD_cl_sub))
  rcases isBoundedOpenOrCompact_iff.mp hB with hB_bo | hB_comp
  · have hK : IsCompact (closure B) := isRelCompact_iff.mp hB_bo.isRelCompact
    obtain ⟨Y, hYK, hYD⟩ := compact_case hK (hAB.trans subset_closure)
    obtain ⟨C, hCB, hYC⟩ := exists_mem_unboundedComplComponents_superset subset_closure hYK
    obtain ⟨D', hD'A, hCD'⟩ := exists_mem_unboundedComplComponents_superset hAB hCB
    obtain ⟨y, hyY⟩ := nonempty_of_mem_complComponents hYK.1
    have hDD' : D = D' := by
      by_contra hne
      exact disjoint_left.mp (disjoint_of_mem_complComponents hD.1 hD'A.1 hne)
        (hYD hyY) (hCD' (hYC hyY))
    exact ⟨C, hCB, hDD' ▸ hCD'⟩
  · exact compact_case hB_comp hAB

/-- In a locally compact Hausdorff connected locally connected space, every bounded open or
compact set has only finitely many unbounded complementary components. -/
theorem finite_unboundedComplComponents [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsBoundedOpenOrCompact A) :
    (unboundedComplComponents A).Finite := by
  have compact_case : ∀ {K : Set X}, IsCompact K → (unboundedComplComponents K).Finite := by
    intro K hK
    obtain ⟨U, hU, hKU, -⟩ :=
      exists_isBoundedOpen_between_isCompact_isOpen hK isOpen_univ (subset_univ K)
    refine (finite_complComponents_not_subset_of_isBoundedOpen hK hU hKU).subset ?_
    intro B hB
    exact ⟨hB.1, fun hBU ↦ hB.2 (hU.isRelCompact.mono hBU)⟩
  rcases isBoundedOpenOrCompact_iff.mp hA with hA_bo | hA_comp
  · have hK : IsCompact (closure A) := isRelCompact_iff.mp hA_bo.isRelCompact
    have hK_fin : Finite ↥(unboundedComplComponents (closure A)) := (compact_case hK).to_subtype
    have hex : ∀ D : ↥(unboundedComplComponents A),
        ∃ C : ↥(unboundedComplComponents (closure A)), C.1 ⊆ D.1 := by
      rintro ⟨D, hD⟩
      obtain ⟨C, hC, hCD⟩ :=
        exists_mem_unboundedComplComponents_subset (isBoundedOpenOrCompact_of_isCompact hK)
          subset_closure hD
      exact ⟨⟨C, hC⟩, hCD⟩
    choose g hg using hex
    have hg_inj : Injective g := by
      intro D₁ D₂ heq
      obtain ⟨y, hy⟩ := nonempty_of_mem_complComponents (g D₁).2.1
      have hy₁ : y ∈ D₁.1 := hg D₁ hy
      have hy₂ : y ∈ D₂.1 := hg D₂ (congrArg Subtype.val heq ▸ hy)
      apply Subtype.ext
      by_contra hne
      exact disjoint_left.mp (disjoint_of_mem_complComponents D₁.2.1 D₂.2.1 hne) hy₁ hy₂
    have : Finite ↥(unboundedComplComponents A) := Finite.of_injective g hg_inj
    exact Set.toFinite _
  · exact compact_case hA_comp

/-- In a locally compact Hausdorff connected locally connected space, if $D \subseteq U$ with $D$
compact and $U$ bounded open, then the intersection $C$ of the unions of the bounded complementary
components of $D$ and of $U$ is compact, disjoint from $U$, and makes $U \cup C$ open. -/
theorem isCompact_and_isOpen_union_sUnion_boundedComplComponents_inter [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {D U : Set X} (hD : IsCompact D) (hU : IsBoundedOpen U) (hDU : D ⊆ U) :
    IsCompact (⋃₀ boundedComplComponents D ∩ ⋃₀ boundedComplComponents U) ∧
      IsOpen (U ∪ (⋃₀ boundedComplComponents D ∩ ⋃₀ boundedComplComponents U)) ∧
      Disjoint U (⋃₀ boundedComplComponents D ∩ ⋃₀ boundedComplComponents U) := by
  let V := ⋃₀ boundedComplComponents D
  let W := ⋃₀ unboundedComplComponents D
  let B := ⋃₀ boundedComplComponents U
  let F := ⋃₀ unboundedComplComponents U
  let C := V ∩ B
  have hV_bo : IsBoundedOpen V := isBoundedOpen_sUnion_boundedComplComponents hD
  have hW_open : IsOpen W :=
    isOpen_sUnion fun s hs ↦ isOpen_of_mem_complComponents_of_isClosed hD.isClosed hs.1
  have hF_unb_fin : (unboundedComplComponents U).Finite :=
    finite_unboundedComplComponents hU.isBoundedOpenOrCompact
  have hF_closed : IsClosed F := by
    rw [show F = ⋃ s ∈ unboundedComplComponents U, s from sUnion_eq_biUnion]
    exact hF_unb_fin.isClosed_biUnion fun s hs ↦
      isClosed_of_mem_complComponents_of_isOpen hU.isOpen hs.1
  have hUB_eq : U ∪ B = Fᶜ := by
    ext x
    constructor
    · rintro (hxU | hxB) ⟨s, hs, hxs⟩
      · exact subset_compl_of_mem_complComponents hs.1 hxs hxU
      · exact disjoint_left.mp
          (disjoint_sUnion_boundedComplComponents_sUnion_unboundedComplComponents U) hxB
          ⟨s, hs, hxs⟩
    · intro hxF
      by_cases hxU : x ∈ U
      · exact Or.inl hxU
      · have hxUc : x ∈ Uᶜ := hxU
        rw [← sUnion_boundedComplComponents_union_sUnion_unboundedComplComponents U] at hxUc
        exact Or.inr (hxUc.resolve_right hxF)
  have hUB_open : IsOpen (U ∪ B) := hUB_eq ▸ hF_closed.isOpen_compl
  have hUC_open : IsOpen (U ∪ C) := by
    have heq : U ∪ C = (U ∪ V) ∩ (U ∪ B) := union_inter_distrib_left U V B
    rw [heq]
    exact (hU.isOpen.union hV_bo.isOpen).inter hUB_open
  have hFW : F ⊆ W := by
    rintro x ⟨s, hs, hxs⟩
    obtain ⟨t, ht, hst⟩ := exists_mem_unboundedComplComponents_superset hDU hs
    exact ⟨t, ht, hst hxs⟩
  have hC_compl_eq : Cᶜ = U ∪ W := by
    ext x
    constructor
    · intro hxC
      by_cases hxV : x ∈ V
      · have hxB : x ∉ B := fun hxB ↦ hxC ⟨hxV, hxB⟩
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · have hxUc : x ∈ Uᶜ := hxU
          rw [← sUnion_boundedComplComponents_union_sUnion_unboundedComplComponents U] at hxUc
          exact Or.inr (hFW (hxUc.resolve_left hxB))
      · by_cases hxD : x ∈ D
        · exact Or.inl (hDU hxD)
        · have hxDc : x ∈ Dᶜ := hxD
          rw [← sUnion_boundedComplComponents_union_sUnion_unboundedComplComponents D] at hxDc
          exact Or.inr (hxDc.resolve_left hxV)
    · rintro (hxU | hxW) ⟨hxV, hxB⟩
      · exact disjoint_left.mp (disjoint_self_sUnion_boundedComplComponents U) hxU hxB
      · exact disjoint_left.mp
          (disjoint_sUnion_boundedComplComponents_sUnion_unboundedComplComponents D) hxV hxW
  have hC_closed : IsClosed C := by
    rw [← isOpen_compl_iff, hC_compl_eq]
    exact hU.isOpen.union hW_open
  have hC_comp : IsCompact C :=
    (isRelCompact_iff.mp hV_bo.isRelCompact).of_isClosed_subset hC_closed
      (inter_subset_left.trans subset_closure)
  have hUC_disj : Disjoint U C :=
    disjoint_left.mpr fun x hxU hxC ↦
      disjoint_left.mp (disjoint_self_sUnion_boundedComplComponents U) hxU hxC.2
  exact ⟨hC_comp, hUC_open, hUC_disj⟩

end BoundedAndUnboundedComponents

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

private lemma not_isRelCompact_Iio_real (a : ℝ) : ¬ IsRelCompact (Iio a) := by
  rw [isRelCompact_iff, closure_Iio]
  intro hcomp
  rcases hcomp.bddBelow with ⟨m, hm⟩
  exact not_lt_of_ge (hm (mem_Iic.mpr (min_le_right (m - 1) a)))
    (lt_of_le_of_lt (min_le_left (m - 1) a) (sub_one_lt m))

private lemma not_isRelCompact_Ioi_real (b : ℝ) : ¬ IsRelCompact (Ioi b) := by
  rw [isRelCompact_iff, closure_Ioi]
  intro hcomp
  rcases hcomp.bddAbove with ⟨M, hM⟩
  exact not_lt_of_ge (hM (mem_Ici.mpr (le_max_right (M + 1) b)))
    (lt_of_lt_of_le (lt_add_one M) (le_max_left (M + 1) b))

/-- The unbounded complementary components of $[0, 1]$ in $\mathbb{R}$ are precisely $(-\infty, 0)$
and $(1, \infty)$. -/
theorem unboundedComplComponents_Icc_real :
    unboundedComplComponents (Icc (0 : ℝ) 1) = {Iio (0 : ℝ), Ioi (1 : ℝ)} := by
  ext B
  rw [mem_unboundedComplComponents_iff, mem_complComponents_iff]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, -⟩
    rw [mem_compl_iff, mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · left
      exact TauCeti.connectedComponentIn_compl_Icc_eq_Iio (zero_le_one' ℝ) hlt
    · right
      exact TauCeti.connectedComponentIn_compl_Icc_eq_Ioi (zero_le_one' ℝ) (not_le.mp hgt)
  · rintro (rfl | rfl)
    · refine ⟨⟨-1, ?_, ?_⟩, not_isRelCompact_Iio_real 0⟩
      · simp
      · exact TauCeti.connectedComponentIn_compl_Icc_eq_Iio (zero_le_one' ℝ) (by norm_num)
    · refine ⟨⟨2, ?_, ?_⟩, not_isRelCompact_Ioi_real 1⟩
      · simp
      · exact TauCeti.connectedComponentIn_compl_Icc_eq_Ioi (zero_le_one' ℝ) (by norm_num)

/-- The compact interval $[0, 1] \subseteq \mathbb{R}$ has exactly $2$ unbounded complementary
components. -/
theorem natCard_unboundedComplComponents_Icc_real :
    Nat.card ↥(unboundedComplComponents (Icc (0 : ℝ) 1)) = 2 := by
  rw [unboundedComplComponents_Icc_real]
  have hne : Iio (0 : ℝ) ≠ Ioi (1 : ℝ) := by
    intro h
    have hmem : (-1 : ℝ) ∈ Ioi (1 : ℝ) := h ▸ (by simp)
    norm_num at hmem
  rw [Nat.card_coe_set_eq]
  exact Set.ncard_pair hne

/-- On $\mathbb{R}$ with $D = \{0, 2\}$ and $U = (-1, 1) \cup (1, 3)$, the compact-open component
intersection $C = \bigcup_0 \mathrm{boundedComplComponents}(D) \cap
\bigcup_0 \mathrm{boundedComplComponents}(U)$ is nonempty (containing $1$), compact, disjoint
from $U$, and makes $U \cup C$ open. -/
theorem exists_nonempty_compact_open_component_inter_real :
    let D : Set ℝ := {0, 2}
    let U : Set ℝ := Ioo (-1 : ℝ) 1 ∪ Ioo 1 3
    let C : Set ℝ := ⋃₀ boundedComplComponents D ∩ ⋃₀ boundedComplComponents U
    IsCompact D ∧ IsBoundedOpen U ∧ D ⊆ U ∧ C.Nonempty ∧ IsCompact C ∧ IsOpen (U ∪ C) ∧
      Disjoint U C := by
  intro D U C
  have hD_comp : IsCompact D := (finite_singleton (2 : ℝ) |>.insert 0).isCompact
  have hU_open : IsOpen U := isOpen_Ioo.union isOpen_Ioo
  have hU_bo : IsBoundedOpen U := by
    refine ⟨hU_open, ?_⟩
    rw [isRelCompact_iff]
    have hsub : closure U ⊆ Icc (-1 : ℝ) 3 := closure_minimal
      (union_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num)))
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))) isClosed_Icc
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub
  have hDU : D ⊆ U := by
    rintro x (rfl | rfl)
    · exact Or.inl ⟨by norm_num, by norm_num⟩
    · exact Or.inr ⟨by norm_num, by norm_num⟩
  have h1D : (1 : ℝ) ∈ ⋃₀ boundedComplComponents D := by
    have hcomp_eq : connectedComponentIn Dᶜ (1 : ℝ) = Ioo 0 2 := by
      refine Subset.antisymm (fun y hy ↦ ?_)
        (isPreconnected_Ioo.subset_connectedComponentIn ⟨by norm_num, by norm_num⟩ ?_)
      · by_contra hy_not
        simp only [mem_Ioo, not_and_or, not_lt] at hy_not
        rcases hy_not with hy0 | hy2
        · have h0 : (0 : ℝ) ∈ connectedComponentIn Dᶜ 1 :=
            isPreconnected_connectedComponentIn.Icc_subset hy
              (mem_connectedComponentIn (by simp [D])) ⟨hy0, by norm_num⟩
          exact connectedComponentIn_subset Dᶜ 1 h0 (by simp [D])
        · have h2 : (2 : ℝ) ∈ connectedComponentIn Dᶜ 1 :=
            isPreconnected_connectedComponentIn.Icc_subset
              (mem_connectedComponentIn (by simp [D])) hy ⟨by norm_num, hy2⟩
          exact connectedComponentIn_subset Dᶜ 1 h2 (by simp [D])
      · rintro y hy (rfl | rfl) <;> linarith [hy.1, hy.2]
    refine ⟨Ioo 0 2, ⟨⟨1, by simp [D], hcomp_eq⟩, ?_⟩, ⟨by norm_num, by norm_num⟩⟩
    rw [isRelCompact_iff, closure_Ioo (by norm_num)]
    exact isCompact_Icc
  have h1U : (1 : ℝ) ∈ ⋃₀ boundedComplComponents U := by
    have h1Uc : (1 : ℝ) ∈ Uᶜ := by
      rintro (h | h) <;> linarith [h.1, h.2]
    have hcomp_eq : connectedComponentIn Uᶜ (1 : ℝ) = {1} := by
      refine TauCeti.connectedComponentIn_eq_singleton h1Uc ?_
      filter_upwards [isOpen_Ioo.mem_nhds ⟨zero_lt_one, one_lt_two⟩] with z hz hzc
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hzc (Or.inl ⟨by linarith [hz.1], hlt⟩)
      · exact hzc (Or.inr ⟨hgt, by linarith [hz.2]⟩)
    refine ⟨{1}, ⟨⟨1, h1Uc, hcomp_eq⟩, ?_⟩, mem_singleton 1⟩
    rw [isRelCompact_iff, closure_singleton]
    exact isCompact_singleton
  have : LocallyConnectedSpace ℝ := by
    rw [locallyConnectedSpace_iff_connected_subsets]
    intro x U' hxU'
    rcases Metric.mem_nhds_iff.mp hxU' with ⟨ε, hε, hball⟩
    refine ⟨Ioo (x - ε) (x + ε),
      isOpen_Ioo.mem_nhds ⟨sub_lt_self x hε, lt_add_of_pos_right x hε⟩,
      isPreconnected_Ioo, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨hC_comp, hUC_open, hUC_disj⟩ :=
    isCompact_and_isOpen_union_sUnion_boundedComplComponents_inter hD_comp hU_bo hDU
  exact ⟨hD_comp, hU_bo, hDU, ⟨1, h1D, h1U⟩, hC_comp, hUC_open, hUC_disj⟩

end Witnesses

end PaperLib.TopologicalSpace
