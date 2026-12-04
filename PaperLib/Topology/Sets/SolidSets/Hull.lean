module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import PaperLib.Topology.Sets.SolidSets.Components

/-!
# Solid Sets, Solid Hulls, Open Subspaces, and One-Point Compactifications

This module develops solid hulls, solid and semisolid approximation, open subspace solidity
transfer, and one-point compactification behavior for locally compact, Hausdorff, connected,
locally connected spaces.

## Main definitions

- `PaperLib.TopologicalSpace.instLocallyConnectedSpaceOnePoint`: scoped locally-connectedness
  instance on `OnePoint X` for locally compact, Hausdorff, connected, locally connected spaces.

## Main results

- Semisolid bounded-component criterion and bounded component solidity/openness/compactness:
  `PaperLib.TopologicalSpace.isSemisolid_iff_finite_boundedComplComponents`,
  `PaperLib.TopologicalSpace.isSolid_of_mem_boundedComplComponents`,
  `PaperLib.TopologicalSpace.isBoundedOpen_of_mem_boundedComplComponents_of_isClosed`,
  `PaperLib.TopologicalSpace.isCompact_of_mem_boundedComplComponents_of_isOpen`.
- Solid hull permanence, frontier bounds, and trichotomy:
  `PaperLib.TopologicalSpace.isPreconnected_solidHull`,
  `PaperLib.TopologicalSpace.isSolid_solidHull`,
  `PaperLib.TopologicalSpace.isCompact_solidHull_of_isCompact`,
  `PaperLib.TopologicalSpace.isOpen_solidHull_of_isBoundedOpen`,
  `PaperLib.TopologicalSpace.isRelCompact_solidHull`,
  `PaperLib.TopologicalSpace.frontier_solidHull_subset_closure`,
  `PaperLib.TopologicalSpace.solidHull_disjoint_or_ssubset`.
- Solid and semisolid approximation:
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isCompact_isSolid_between_noncompact`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isSolid_closure_subset`,
  `PaperLib.TopologicalSpace.exists_isOpen_isClosed_isSolid_between_compact`,
  `PaperLib.TopologicalSpace.exists_isBoundedOpen_isCompact_isSemisolid_between`.
- Open subspace boundedness/solidity transfer and one-point compactification:
  `PaperLib.TopologicalSpace.isRelCompact_subtype_iff_closure_subset`,
  `PaperLib.TopologicalSpace.closure_inter_compl_nonempty_of_mem_complComponents_subtype`,
  `PaperLib.TopologicalSpace.isSolid_subtype_of_isSolid`,
  `PaperLib.TopologicalSpace.isSolid_of_isSolid_subtype`,
  `PaperLib.TopologicalSpace.isSolid_image_coe_onePoint`,
  `PaperLib.TopologicalSpace.locallyConnectedSpace_onePoint`.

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

private lemma solidHull_eq_compl_sUnion_unboundedComplComponents {X : Type*} [TopologicalSpace X]
    (s : Set X) : solidHull s = (⋃₀ unboundedComplComponents s)ᶜ := by
  rw [solidHull_eq_union_sUnion_boundedComplComponents]; ext x
  simp only [mem_union, mem_compl_iff, mem_sUnion, mem_unboundedComplComponents_iff,
    mem_boundedComplComponents_iff, not_exists, not_and]
  refine ⟨?_, fun h ↦ (em (x ∈ s)).elim Or.inl fun hxs ↦ Or.inr ⟨connectedComponentIn sᶜ x,
    ⟨⟨x, hxs, rfl⟩, by_contra fun hrc ↦ h _ ⟨⟨x, hxs, rfl⟩, hrc⟩ (mem_connectedComponentIn hxs)⟩,
    mem_connectedComponentIn hxs⟩⟩
  rintro (hxs | ⟨B, ⟨hBs, hBrc⟩, hxB⟩) C ⟨hCs, hCrc⟩ hxC
  · exact subset_compl_of_mem_complComponents hCs hxC hxs
  · exact (em (B = C)).elim (fun h ↦ hCrc (h ▸ hBrc))
      fun h ↦ disjoint_left.mp (disjoint_of_mem_complComponents hBs hCs h) hxB hxC

private lemma compl_solidHull_eq_sUnion_unboundedComplComponents {X : Type*} [TopologicalSpace X]
    (s : Set X) : (solidHull s)ᶜ = ⋃₀ unboundedComplComponents s := by
  rw [solidHull_eq_compl_sUnion_unboundedComplComponents, compl_compl]

private lemma solidHull_sdiff_sUnion_eq {X : Type*} [TopologicalSpace X] (A : Set X)
    {S : Set (Set X)} (hS : S ⊆ boundedComplComponents A) :
    solidHull A \ ⋃₀ S = A ∪ ⋃₀ (boundedComplComponents A \ S) := by
  rw [solidHull_eq_union_sUnion_boundedComplComponents]; ext x
  simp only [Set.mem_sdiff, mem_union, mem_sUnion]
  refine ⟨fun ⟨hx, hnot⟩ ↦ hx.elim Or.inl fun ⟨B, hB, hxB⟩ ↦
      Or.inr ⟨B, ⟨hB, fun hBS ↦ hnot ⟨B, hBS, hxB⟩⟩, hxB⟩,
    fun hx ↦ hx.elim (fun hxA ↦ ⟨Or.inl hxA, fun ⟨_, hB, hxB⟩ ↦
      subset_compl_of_mem_complComponents (hS hB).1 hxB hxA⟩) fun ⟨B, ⟨hB, hBS⟩, hxB⟩ ↦
      ⟨Or.inr ⟨B, hB, hxB⟩, fun ⟨B', hB', hxB'⟩ ↦ (em (B = B')).elim (fun h ↦ hBS (h ▸ hB'))
        fun h ↦ disjoint_left.mp (disjoint_of_mem_complComponents hB.1 (hS hB').1 h) hxB hxB'⟩⟩

private lemma compl_solidHull_sdiff_sUnion_eq {X : Type*} [TopologicalSpace X] (A : Set X)
    (S : Set (Set X)) : (solidHull A \ ⋃₀ S)ᶜ = ⋃₀ (unboundedComplComponents A ∪ S) := by
  rw [sdiff_eq, compl_inter, compl_compl, compl_solidHull_eq_sUnion_unboundedComplComponents,
    sUnion_union]

/-! ### Semisolid criterion and bounded complementary components -/

section BoundedComponents

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact Hausdorff connected locally connected space, a bounded open or compact
subset is semisolid if and only if it is preconnected and has only finitely many bounded
complementary components. -/
theorem isSemisolid_iff_finite_boundedComplComponents [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {B : Set X}
    (hB : IsBoundedOpenOrCompact B) :
    IsSemisolid B ↔ IsPreconnected B ∧ (boundedComplComponents B).Finite := by
  rw [isSemisolid_iff_finite_complComponents]
  refine ⟨fun ⟨hp, hf⟩ ↦ ⟨hp, hf.subset fun _ h ↦ h.1⟩, fun ⟨hp, hf⟩ ↦ ⟨hp, ?_⟩⟩
  rw [← boundedComplComponents_union_unboundedComplComponents B]
  exact hf.union (finite_unboundedComplComponents hB)

/-- Every bounded complementary component of an open or closed preconnected set $A$ is solid in
$X$. -/
theorem isSolid_of_mem_boundedComplComponents [PreconnectedSpace X] [LocallyConnectedSpace X]
    {A B : Set X} (hA : IsOpenOrClosed A) (hA_pre : IsPreconnected A)
    (hB : B ∈ boundedComplComponents A) : IsSolid B := by
  have hB_pre : IsPreconnected B := isPreconnected_of_mem_complComponents hB.1
  have hBc_pre : IsPreconnected Bᶜ := isPreconnected_compl_of_mem_complComponents hA hA_pre hB.1
  by_cases hc : CompactSpace X
  · exact isSolid_iff_of_compactSpace.mpr ⟨hB_pre, hBc_pre⟩
  · have hnc : NoncompactSpace X := not_compactSpace_iff.mp hc
    refine isSolid_iff_of_noncompactSpace.mpr ⟨hB_pre, fun x hx hrc ↦ ?_⟩
    have hBc_eq : connectedComponentIn Bᶜ x = Bᶜ :=
      (connectedComponentIn_subset Bᶜ x).antisymm
        (hBc_pre.subset_connectedComponentIn hx Subset.rfl)
    have heq : (univ : Set X) = closure B ∪ closure Bᶜ := Subset.antisymm (fun _ _ ↦
      (em _).elim (fun h ↦ Or.inl (subset_closure h))
        (fun h ↦ Or.inr (subset_closure h))) (subset_univ _)
    exact noncompact_univ X
      (heq ▸ (isRelCompact_iff.mp hB.2).union (isRelCompact_iff.mp (hBc_eq ▸ hrc)))

/-- Every bounded complementary component of a closed set is bounded open. -/
theorem isBoundedOpen_of_mem_boundedComplComponents_of_isClosed [LocallyConnectedSpace X]
    {A B : Set X} (hA : IsClosed A) (hB : B ∈ boundedComplComponents A) : IsBoundedOpen B :=
  isBoundedOpen_iff.mpr ⟨isOpen_of_mem_complComponents_of_isClosed hA hB.1, hB.2⟩

/-- Every bounded complementary component of an open set is compact. -/
theorem isCompact_of_mem_boundedComplComponents_of_isOpen {A B : Set X} (hA : IsOpen A)
    (hB : B ∈ boundedComplComponents A) : IsCompact B :=
  hB.2.isCompact_of_isClosed (isClosed_of_mem_complComponents_of_isOpen hA hB.1)

end BoundedComponents

/-! ### Structural properties of solid hulls -/

section SolidHullProperties

variable {X : Type*} [TopologicalSpace X]

/-- In a connected locally connected space, the solid hull of an open or closed preconnected
subset is preconnected. -/
theorem isPreconnected_solidHull [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsOpenOrClosed A) (hA_pre : IsPreconnected A) : IsPreconnected (solidHull A) := by
  rw [solidHull_eq_union_sUnion_boundedComplComponents]
  exact isPreconnected_union_sUnion_complComponents hA hA_pre fun _ hB ↦ hB.1

/-- In a connected locally connected space, the solid hull of an open or closed preconnected
subset is solid. -/
theorem isSolid_solidHull [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsOpenOrClosed A) (hA_pre : IsPreconnected A) : IsSolid (solidHull A) := by
  by_cases hc : CompactSpace X
  · rw [solidHull_eq_univ_of_compactSpace]; exact isSolid_univ
  · have : NoncompactSpace X := not_compactSpace_iff.mp hc
    exact (solidHull_eq_self_iff_isSolid (isPreconnected_solidHull hA hA_pre)).mp
      (solidHull_idempotent A)

/-- In a locally connected space, the solid hull of a closed subset is closed. -/
theorem isClosed_solidHull_of_isClosed [LocallyConnectedSpace X] {A : Set X} (hA : IsClosed A) :
    IsClosed (solidHull A) := by
  rw [solidHull_eq_compl_sUnion_unboundedComplComponents, isClosed_compl_iff]
  exact isOpen_sUnion fun _ hB ↦ isOpen_of_mem_complComponents_of_isClosed hA hB.1

/-- In a locally compact Hausdorff connected locally connected space, the solid hull of a compact
subset is compact. -/
theorem isCompact_solidHull_of_isCompact [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X} (hA : IsCompact A) :
    IsCompact (solidHull A) :=
  (hA.union (isRelCompact_iff.mp (isBoundedOpen_sUnion_boundedComplComponents
    hA).isRelCompact)).of_isClosed_subset (isClosed_solidHull_of_isClosed hA.isClosed)
    (by rw [solidHull_eq_union_sUnion_boundedComplComponents]
        exact union_subset_union_right A subset_closure)

/-- In a locally compact Hausdorff connected locally connected space, the solid hull of a bounded
open subset is open. -/
theorem isOpen_solidHull_of_isBoundedOpen [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X} (hA : IsBoundedOpen A) :
    IsOpen (solidHull A) := by
  rw [solidHull_eq_compl_sUnion_unboundedComplComponents, isOpen_compl_iff, sUnion_eq_biUnion]
  exact (finite_unboundedComplComponents hA.isBoundedOpenOrCompact).isClosed_biUnion
    fun _ hB ↦ isClosed_of_mem_complComponents_of_isOpen hA.isOpen hB.1

/-- In a locally compact Hausdorff connected locally connected space, the solid hull of a bounded
open or compact subset is relatively compact. -/
theorem isRelCompact_solidHull [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsBoundedOpenOrCompact A) : IsRelCompact (solidHull A) :=
  (isBoundedOpenOrCompact_iff.mp hA).elim
    (fun h ↦ (isCompact_solidHull_of_isCompact
      (isRelCompact_iff.mp h.isRelCompact)).isRelCompact.mono (solidHull_mono subset_closure))
    fun h ↦ (isCompact_solidHull_of_isCompact h).isRelCompact

/-- In a locally compact Hausdorff connected locally connected space, the solid hull of a bounded
open or compact subset is bounded open or compact. -/
theorem isBoundedOpenOrCompact_solidHull [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsBoundedOpenOrCompact A) : IsBoundedOpenOrCompact (solidHull A) :=
  (isBoundedOpenOrCompact_iff.mp hA).elim
    (fun h ↦ (isBoundedOpen_iff.mpr
      ⟨isOpen_solidHull_of_isBoundedOpen h, isRelCompact_solidHull hA⟩).isBoundedOpenOrCompact)
    fun h ↦ isBoundedOpenOrCompact_of_isCompact (isCompact_solidHull_of_isCompact h)

/-- In a locally connected space, the frontier of the solid hull of a closed set $A$ is contained
in $A$. -/
theorem frontier_solidHull_subset_of_isClosed [LocallyConnectedSpace X] {A : Set X}
    (hA : IsClosed A) : frontier (solidHull A) ⊆ A := fun x hx ↦ by
  have hxH : x ∈ solidHull A := (isClosed_solidHull_of_isClosed hA).closure_eq ▸ hx.1
  by_contra hxA
  have hdiff_open : IsOpen (solidHull A \ A) := by
    have heq : solidHull A \ A = ⋃₀ boundedComplComponents A := by
      rw [solidHull_eq_union_sUnion_boundedComplComponents, union_sdiff_left,
        sdiff_eq_self_iff_disjoint]
      exact disjoint_self_sUnion_boundedComplComponents A
    exact heq ▸ isOpen_sUnion fun _ hB ↦ isOpen_of_mem_complComponents_of_isClosed hA hB.1
  have hx_diff : x ∈ solidHull A \ A := ⟨hxH, hxA⟩
  rw [← hdiff_open.interior_eq] at hx_diff
  exact hx.2 (interior_mono sdiff_subset hx_diff)

/-- In a locally compact Hausdorff connected locally connected space, the frontier of the solid
hull of a bounded open or compact set $A$ is contained in $\overline{A}$. -/
theorem frontier_solidHull_subset_closure [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X}
    (hA : IsBoundedOpenOrCompact A) : frontier (solidHull A) ⊆ closure A := by
  rcases isBoundedOpenOrCompact_iff.mp hA with hA_bo | hA_comp
  · intro x hx
    have hx_not : x ∉ solidHull A := fun hxH ↦
      hx.2 ((isOpen_solidHull_of_isBoundedOpen hA_bo).interior_eq.symm ▸ hxH)
    by_contra hx_cl
    obtain ⟨y, hyU, hyH⟩ := mem_closure_iff.mp hx.1 (connectedComponentIn (closure A)ᶜ x)
      isClosed_closure.isOpen_compl.connectedComponentIn (mem_connectedComponentIn hx_cl)
    exact hx_not (mem_solidHull_iff.mpr ((connectedComponentIn_eq
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn hyU
        ((connectedComponentIn_subset _ _).trans (compl_subset_compl.mpr subset_closure))
        (mem_connectedComponentIn hx_cl))) ▸ mem_solidHull_iff.mp hyH))
  · exact (frontier_solidHull_subset_of_isClosed hA_comp.isClosed).trans subset_closure

/-- Disjoint-or-nested trichotomy for solid hulls: in a noncompact Hausdorff connected locally
connected space, for disjoint bounded open or compact preconnected sets $A$ and $B$, their solid
hulls are either disjoint or strictly nested. -/
theorem solidHull_disjoint_or_ssubset [T2Space X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X] {A B : Set X}
    (hA : IsBoundedOpenOrCompact A) (hA_pre : IsPreconnected A)
    (hB : IsBoundedOpenOrCompact B) (hB_pre : IsPreconnected B) (hdisj : Disjoint A B) :
    Disjoint (solidHull A) (solidHull B) ∨
      solidHull A ⊂ solidHull B ∨ solidHull B ⊂ solidHull A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact Or.inl (by rw [solidHull_empty_of_noncompactSpace]; exact disjoint_bot_left)
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · exact Or.inl (by rw [solidHull_empty_of_noncompactSpace]; exact disjoint_bot_right)
  have nested : ∀ {U V : Set X}, IsBoundedOpenOrCompact V → IsPreconnected V →
      U.Nonempty → IsPreconnected U → V.Nonempty → Disjoint U V → U ⊆ solidHull V →
      solidHull U ⊂ solidHull V := fun {U V} hV hV_pre ⟨u₀, hu₀⟩ hU_pre ⟨v₀, hv₀⟩ hUV hsub ↦ by
    let E := connectedComponentIn Vᶜ u₀
    have hE : E ∈ boundedComplComponents V :=
      ⟨⟨u₀, disjoint_left.mp hUV hu₀, rfl⟩, mem_solidHull_iff.mp (hsub hu₀)⟩
    have hH_sub : solidHull U ⊆ E :=
      (solidHull_mono (hU_pre.subset_connectedComponentIn hu₀ hUV.subset_compl_right)).trans
        (isSolid_of_mem_boundedComplComponents hV.isOpenOrClosed hV_pre hE).solidHull_eq.le
    refine ⟨hH_sub.trans fun _ hy ↦
        (mem_solidHull_iff_of_mem_connectedComponentIn hy).mpr (mem_solidHull_iff.mpr hE.2),
      fun hVH ↦ subset_compl_of_mem_complComponents hE.1 (hH_sub (hVH (subset_solidHull hv₀))) hv₀⟩
  by_cases hAB : A ⊆ solidHull B
  · exact Or.inr (Or.inl (nested hB hB_pre ⟨a₀, ha₀⟩ hA_pre ⟨b₀, hb₀⟩ hdisj hAB))
  by_cases hBA : B ⊆ solidHull A
  · exact Or.inr (Or.inr (nested hA hA_pre ⟨b₀, hb₀⟩ hB_pre ⟨a₀, ha₀⟩ hdisj.symm hBA))
  left
  obtain ⟨a, haA, haHB⟩ := not_subset.mp hAB
  obtain ⟨b, hbB, hbHA⟩ := not_subset.mp hBA
  have hHB_sub_Ac : solidHull B ⊆ Aᶜ := fun _ hyHB hyA ↦ haHB
    ((mem_solidHull_iff_of_mem_connectedComponentIn
      (hA_pre.subset_connectedComponentIn haA hdisj.subset_compl_right hyA)).mp hyHB)
  have hHB_sub_E' : solidHull B ⊆ connectedComponentIn Aᶜ b :=
    (isPreconnected_solidHull hB.isOpenOrClosed hB_pre).subset_connectedComponentIn
      (subset_solidHull hbB) hHB_sub_Ac
  exact disjoint_left.mpr fun _ hyHA hyHB ↦
    hbHA ((mem_solidHull_iff_of_mem_connectedComponentIn (hHB_sub_E' hyHB)).mp hyHA)

end SolidHullProperties

/-! ### Solid and semisolid approximation -/

section Approximation

variable {X : Type*} [TopologicalSpace X]

/-- Inner and outer solid approximation in a noncompact space: between a compact set $K$ and a
bounded open solid superset $U$ there lie a bounded open solid set $W$ and a compact solid set $C$
with $K \subseteq W \subseteq C \subseteq U$. -/
theorem exists_isBoundedOpen_isCompact_isSolid_between_noncompact [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {K U : Set X} (hK : IsCompact K) (hU : IsBoundedOpen U)
    (hU_solid : IsSolid U) (hKU : K ⊆ U) :
    ∃ W C, IsBoundedOpen W ∧ IsCompact C ∧ IsSolid W ∧ IsSolid C ∧ K ⊆ W ∧ W ⊆ C ∧ C ⊆ U ∧
      (U.Nonempty → W.Nonempty ∧ C.Nonempty) := by
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · rw [subset_empty_iff] at hKU; subst hKU
    exact ⟨∅, ∅, isBoundedOpen_empty, isCompact_empty, isSolid_empty, isSolid_empty,
      Subset.rfl, Subset.rfl, Subset.rfl, fun h ↦ False.elim (not_nonempty_empty h)⟩
  obtain ⟨V, hV_bo, hV_conn, -, hVc_conn, hKV, hVU⟩ :=
    exists_isBoundedOpen_isConnected_between hK hU.isOpen hKU
      (Or.inr ⟨hUne, hU_solid.isPreconnected⟩)
  exact ⟨solidHull V, solidHull (closure V), ⟨isOpen_solidHull_of_isBoundedOpen hV_bo,
      isRelCompact_solidHull hV_bo.isBoundedOpenOrCompact⟩,
    isCompact_solidHull_of_isCompact (isRelCompact_iff.mp hV_bo.isRelCompact),
    isSolid_solidHull hV_bo.isOpenOrClosed hV_conn.isPreconnected,
    isSolid_solidHull (isOpenOrClosed_of_isClosed isClosed_closure) hVc_conn.isPreconnected,
    hKV.trans subset_solidHull, solidHull_mono subset_closure,
    (solidHull_mono hVU).trans hU_solid.solidHull_eq.le,
    fun _ ↦ ⟨hV_conn.nonempty.mono subset_solidHull, hVc_conn.nonempty.mono subset_solidHull⟩⟩

/-- Outer bounded open solid approximation of a compact solid set in a noncompact space: if
$K \subseteq V$ with $K$ compact solid and $V$ open, then there exists a bounded open solid set
$W$ with $K \subseteq W \subseteq \overline{W} \subseteq V$. -/
theorem exists_isBoundedOpen_isSolid_closure_subset [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X] {K V : Set X}
    (hK : IsCompact K) (hK_solid : IsSolid K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ W, IsBoundedOpen W ∧ IsSolid W ∧ K ⊆ W ∧ closure W ⊆ V := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact ⟨∅, isBoundedOpen_empty, isSolid_empty, Subset.rfl, by simp⟩
  obtain ⟨U, hU_bo, hU_conn, hUc_comp, -, hKU, hUV⟩ :=
    exists_isBoundedOpen_isConnected_between hK hV hKV
      (Or.inl ⟨⟨k₀, hk₀⟩, hK_solid.isPreconnected⟩)
  have hK_fin : (complComponents K).Finite :=
    (finite_unboundedComplComponents (isBoundedOpenOrCompact_of_isCompact hK)).subset fun _ hVj ↦
      ⟨hVj, by rcases mem_complComponents_iff.mp hVj with ⟨x, hx, rfl⟩
               exact hK_solid.not_isRelCompact_connectedComponentIn hx⟩
  have hpiece : ∀ Vj : Set X, ∃ Bj : Set X, Vj ∈ complComponents K →
      IsClosed Bj ∧ IsConnected Bj ∧ ¬ IsRelCompact Bj ∧ Disjoint Bj K ∧
        (∀ C ∈ complComponents U, C ⊆ Vj → C ⊆ Bj) := fun Vj ↦ by
    by_cases hVj : Vj ∈ complComponents K
    · have hVj_unb : Vj ∈ unboundedComplComponents K :=
        ⟨hVj, by rcases mem_complComponents_iff.mp hVj with ⟨x, hx, rfl⟩
                 exact hK_solid.not_isRelCompact_connectedComponentIn hx⟩
      let EJ := ⋃₀ {C ∈ boundedComplComponents U | C ⊆ Vj}
      let FJ := ⋃₀ {C ∈ unboundedComplComponents U | C ⊆ Vj}
      have hFJ_closed : IsClosed FJ := by
        rw [show FJ = ⋃ C ∈ {C ∈ unboundedComplComponents U | C ⊆ Vj}, C from sUnion_eq_biUnion]
        exact Set.Finite.isClosed_biUnion
          ((finite_unboundedComplComponents hU_bo.isBoundedOpenOrCompact).subset fun _ h ↦ h.1)
          fun _ h ↦ isClosed_of_mem_complComponents_of_isOpen hU_bo.isOpen h.1.1
      obtain ⟨C₀, hC₀_unb, hC₀_Vj⟩ :=
        exists_mem_unboundedComplComponents_subset hU_bo.isBoundedOpenOrCompact hKU hVj_unb
      obtain ⟨p₀, _, hp₀C₀⟩ := closure_inter_nonempty_of_mem_complComponents_of_isOpen
        hU_conn.nonempty hU_bo.isOpen hC₀_unb.1
      have hEJ_comp : IsCompact (closure EJ) := (isRelCompact_iff.mp (isRelCompact_solidHull
        hU_bo.isBoundedOpenOrCompact)).of_isClosed_subset isClosed_closure
        (closure_mono fun _ ⟨C, hC, hxC⟩ ↦
          (solidHull_eq_union_sUnion_boundedComplComponents U).symm ▸ Or.inr ⟨C, hC.1, hxC⟩)
      have hEJ_cl_sub : closure EJ ⊆ Vj := fun x hx ↦ by
        have hxK : x ∉ K := fun hxK ↦ by
          obtain ⟨_, hyU, C, hC, hyC⟩ := mem_closure_iff.mp hx U hU_bo.isOpen (hKU hxK)
          exact subset_compl_of_mem_complComponents hC.1.1 hyC hyU
        have hVi_eq : connectedComponentIn Kᶜ x = Vj := by
          by_contra hne
          obtain ⟨_, hyVi, C, hC, hyC⟩ := mem_closure_iff.mp hx (connectedComponentIn Kᶜ x)
            (isOpen_of_mem_complComponents_of_isClosed hK.isClosed ⟨x, hxK, rfl⟩)
            (mem_connectedComponentIn hxK)
          exact disjoint_left.mp (disjoint_of_mem_complComponents ⟨x, hxK, rfl⟩ hVj hne)
            hyVi (hC.2 hyC)
        exact hVi_eq ▸ mem_connectedComponentIn hxK
      obtain ⟨WJ, -, -, -, hWJ_conn, hMJ_WJ, hWJ_Vj⟩ :=
        exists_isBoundedOpen_isConnected_between ((hUc_comp.inter_left hFJ_closed).union hEJ_comp)
          (isOpen_of_mem_complComponents_of_isClosed hK.isClosed hVj)
          (union_subset (fun _ ⟨⟨_, hC, hxC⟩, _⟩ ↦ hC.2 hxC) hEJ_cl_sub)
          (Or.inr (isConnected_of_mem_complComponents hVj))
      have hMD := hMJ_WJ.trans subset_closure
      refine ⟨closure WJ ∪ FJ, fun _ ↦ ⟨isClosed_closure.union hFJ_closed,
        ⟨⟨p₀, Or.inr ⟨C₀, ⟨hC₀_unb, hC₀_Vj⟩, hp₀C₀⟩⟩,
          isPreconnected_union_sUnion_of_inter_nonempty hWJ_conn.isPreconnected fun C hC ↦ ?_⟩,
        fun hrc ↦ hC₀_unb.2 (hrc.mono fun _ hx ↦ Or.inr ⟨C₀, ⟨hC₀_unb, hC₀_Vj⟩, hx⟩),
        disjoint_left.mpr fun _ hxB hxK ↦ subset_compl_of_mem_complComponents hVj
          (hxB.elim (fun h ↦ hWJ_Vj h) fun ⟨_, hC, hxC⟩ ↦ hC.2 hxC) hxK,
        fun C hC hCVj ↦ ?_⟩⟩
      · obtain ⟨p, hpU, hpC⟩ := closure_inter_nonempty_of_mem_complComponents_of_isOpen
          hU_conn.nonempty hU_bo.isOpen hC.1.1
        exact ⟨isPreconnected_of_mem_complComponents hC.1.1,
          ⟨p, hMD (Or.inl ⟨⟨C, hC, hpC⟩, hpU⟩), hpC⟩⟩
      · by_cases hCrc : IsRelCompact C
        · exact fun _ hxC ↦ Or.inl (hMD (Or.inr (subset_closure ⟨C, ⟨⟨hC, hCrc⟩, hCVj⟩, hxC⟩)))
        · exact fun _ hxC ↦ Or.inr ⟨C, ⟨⟨hC, hCrc⟩, hCVj⟩, hxC⟩
    · exact ⟨∅, fun h ↦ absurd h hVj⟩
  choose Bj hBj using hpiece
  let B := ⋃ Vj ∈ complComponents K, Bj Vj
  have hBc_U : Bᶜ ⊆ U := compl_subset_comm.mp fun x hxU ↦ by
    have hxK : x ∉ K := fun hxK ↦ hxU (hKU hxK)
    exact mem_biUnion ⟨x, hxK, rfl⟩ ((hBj _ ⟨x, hxK, rfl⟩).2.2.2.2 _ ⟨x, hxU, rfl⟩
      (connectedComponentIn_mono x (compl_subset_compl.mpr hKU)) (mem_connectedComponentIn hxU))
  let O := connectedComponentIn Bᶜ k₀
  have hO_bo : IsBoundedOpen O := ⟨(hK_fin.isClosed_biUnion fun Vj hVj ↦
    (hBj Vj hVj).1).isOpen_compl.connectedComponentIn,
    hU_bo.isRelCompact.mono ((connectedComponentIn_subset Bᶜ k₀).trans hBc_U)⟩
  have hWBc : solidHull O ⊆ Bᶜ := fun _ hxW hxB ↦ by
    rcases mem_iUnion₂.mp hxB with ⟨Vj, hVj, hxBj⟩
    exact (hBj Vj hVj).2.2.1 ((mem_solidHull_iff.mp hxW).mono
      ((hBj Vj hVj).2.1.isPreconnected.subset_connectedComponentIn hxBj
        fun _ hyB hyO ↦ connectedComponentIn_subset Bᶜ k₀ hyO (mem_biUnion hVj hyB)))
  exact ⟨solidHull O,
    ⟨isOpen_solidHull_of_isBoundedOpen hO_bo, isRelCompact_solidHull hO_bo.isBoundedOpenOrCompact⟩,
    isSolid_solidHull hO_bo.isOpenOrClosed isPreconnected_connectedComponentIn,
    (hK_solid.isPreconnected.subset_connectedComponentIn hk₀ (disjoint_iUnion₂_left.mpr
      fun Vj hVj ↦ (hBj Vj hVj).2.2.2.1).symm.subset_compl_right).trans subset_solidHull,
    (closure_mono (hWBc.trans hBc_U)).trans hUV⟩

private lemma exists_isOpen_isSolid_closure_subset_compact [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {K U : Set X} (hK : IsClosed K)
    (hK_solid : IsSolid K) (hKne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V, IsOpen V ∧ IsSolid V ∧ V.Nonempty ∧ K ⊆ V ∧ closure V ⊆ U := by
  rcases eq_or_ne U univ with rfl | hUne
  · exact ⟨univ, isOpen_univ, isSolid_univ, hKne.mono (subset_univ _), subset_univ _, by simp⟩
  have hKc_conn : IsConnected Kᶜ :=
    ⟨(nonempty_compl.mpr hUne).mono (compl_subset_compl.mpr hKU), hK_solid.isPreconnected_compl⟩
  obtain ⟨W, hW_bo, -, -, hWc_conn, hUcW, hWKc⟩ :=
    exists_isBoundedOpen_isConnected_between hU.isClosed_compl.isCompact hK.isOpen_compl
      (compl_subset_compl.mpr hKU) (Or.inr hKc_conn)
  obtain ⟨k₀, hk₀⟩ := hKne
  let V := connectedComponentIn (closure W)ᶜ k₀
  have hV_mem : V ∈ complComponents (closure W) := ⟨k₀, fun hk ↦ hWKc hk hk₀, rfl⟩
  have hKV : K ⊆ V :=
    hK_solid.isPreconnected.subset_connectedComponentIn hk₀ (subset_compl_comm.mp hWKc)
  exact ⟨V, isOpen_of_mem_complComponents_of_isClosed isClosed_closure hV_mem,
    isSolid_iff_of_compactSpace.mpr ⟨isPreconnected_of_mem_complComponents hV_mem,
      isPreconnected_compl_of_mem_complComponents (isOpenOrClosed_of_isClosed isClosed_closure)
        hWc_conn.isPreconnected hV_mem⟩, ⟨k₀, hKV hk₀⟩, hKV,
    (closure_minimal ((connectedComponentIn_subset _ _).trans
      (compl_subset_compl.mpr subset_closure)) hW_bo.isOpen.isClosed_compl).trans
        (compl_subset_comm.mp hUcW)⟩

private lemma exists_isOpen_isClosed_isSolid_between_compact_of_isClosed [CompactSpace X]
    [T2Space X] [PreconnectedSpace X] [LocallyConnectedSpace X] {K U : Set X} (hK : IsClosed K)
    (hK_solid : IsSolid K) (hKne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ V C, IsOpen V ∧ IsClosed C ∧ IsSolid V ∧ IsSolid C ∧ V.Nonempty ∧ C.Nonempty ∧
      K ⊆ V ∧ V ⊆ C ∧ C ⊆ U := by
  rcases eq_or_ne U univ with rfl | hUne
  · exact ⟨univ, univ, isOpen_univ, isClosed_univ, isSolid_univ, isSolid_univ,
      hKne.mono (subset_univ _), hKne.mono (subset_univ _), subset_univ _, Subset.rfl, Subset.rfl⟩
  obtain ⟨V, hV_open, hV_solid, -, hKV, hV_cl⟩ :=
    exists_isOpen_isSolid_closure_subset_compact hK hK_solid hKne hU hKU
  obtain ⟨V₁, hV₁_open, hV₁_solid, hV₁_ne, hKV₁, hV₁_cl⟩ :=
    exists_isOpen_isSolid_closure_subset_compact hK hK_solid hKne hV_open hKV
  have hVc_ne : Vᶜ.Nonempty := nonempty_compl.mpr fun hV_univ ↦
    hUne (eq_univ_of_univ_subset (hV_univ ▸ subset_closure.trans hV_cl))
  obtain ⟨E, hE_open, hE_solid, -, hVcE, hE_cl⟩ := exists_isOpen_isSolid_closure_subset_compact
    hV_open.isClosed_compl hV_solid.compl_of_compactSpace hVc_ne isClosed_closure.isOpen_compl
    (compl_subset_compl.mpr hV₁_cl)
  have hV₁E : V₁ ⊆ Eᶜ := subset_closure.trans (subset_compl_comm.mp (subset_closure.trans hE_cl))
  exact ⟨V₁, Eᶜ, hV₁_open, hE_open.isClosed_compl, hV₁_solid, hE_solid.compl_of_compactSpace,
    hV₁_ne, hV₁_ne.mono hV₁E, hKV₁, hV₁E,
    (compl_subset_comm.mp hVcE).trans (subset_closure.trans hV_cl)⟩

/-- Inner and outer solid approximation in a compact space: between a closed set $K$ and an open
superset $U$, when either $K$ or $U$ is solid, there exist open solid $V$ and closed solid $C$ with
$K \subseteq V \subseteq C \subseteq U$. -/
theorem exists_isOpen_isClosed_isSolid_between_compact [CompactSpace X] [T2Space X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {K U : Set X}
    (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U) (hsolid : IsSolid K ∨ IsSolid U) :
    ∃ V C, IsOpen V ∧ IsClosed C ∧ IsSolid V ∧ IsSolid C ∧ K ⊆ V ∧ V ⊆ C ∧ C ⊆ U ∧
      ((K.Nonempty ∨ U.Nonempty ∧ IsSolid U) → V.Nonempty ∧ C.Nonempty) := by
  classical
  have dual_open : ∀ {K' U' : Set X}, IsClosed K' → IsOpen U' → K' ⊆ U' → U'.Nonempty →
      IsSolid U' → ∃ V C, IsOpen V ∧ IsClosed C ∧ IsSolid V ∧ IsSolid C ∧ V.Nonempty ∧
        C.Nonempty ∧ K' ⊆ V ∧ V ⊆ C ∧ C ⊆ U' := by
    intro K' U' hK' hU' hK'U' ⟨p, hpU'⟩ hU'_solid
    rcases eq_or_ne U' univ with rfl | hU'_univ
    · exact ⟨univ, univ, isOpen_univ, isClosed_univ, isSolid_univ, isSolid_univ,
        ⟨p, hpU'⟩, ⟨p, hpU'⟩, subset_univ _, Subset.rfl, Subset.rfl⟩
    let L : Set X := if K'.Nonempty then K' else {p}
    have hL : IsClosed L := by dsimp [L]; split_ifs <;> [exact hK'; exact isClosed_singleton]
    have hLne : L.Nonempty := by dsimp [L]; split_ifs with h <;> [exact h; exact ⟨p, rfl⟩]
    have hLU' : L ⊆ U' := by
      dsimp [L]; split_ifs <;> [exact hK'U'; exact singleton_subset_iff.mpr hpU']
    have hKL : K' ⊆ L := by
      dsimp [L]; split_ifs with h <;> [exact Subset.rfl; simp [not_nonempty_iff_eq_empty.mp h]]
    obtain ⟨E, D, hE_open, hD_closed, hE_solid, hD_solid, -, -, hUcE, hED, hDL⟩ :=
      exists_isOpen_isClosed_isSolid_between_compact_of_isClosed hU'.isClosed_compl
        hU'_solid.compl_of_compactSpace (nonempty_compl.mpr hU'_univ) hL.isOpen_compl
        (compl_subset_compl.mpr hLU')
    have hL_Dc : L ⊆ Dᶜ := subset_compl_comm.mp hDL
    exact ⟨Dᶜ, Eᶜ, hD_closed.isOpen_compl, hE_open.isClosed_compl, hD_solid.compl_of_compactSpace,
      hE_solid.compl_of_compactSpace, hLne.mono hL_Dc, hLne.mono (hL_Dc.trans
        (compl_subset_compl.mpr hED)), hKL.trans hL_Dc, compl_subset_compl.mpr hED,
      compl_subset_comm.mp hUcE⟩
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · rw [subset_empty_iff] at hKU; subst hKU
    exact ⟨∅, ∅, isOpen_empty, isClosed_empty, isSolid_empty, isSolid_empty,
      Subset.rfl, Subset.rfl, Subset.rfl, by simp⟩
  by_cases hU_solid : IsSolid U
  · obtain ⟨V, C, hVo, hCc, hVs, hCs, hVn, hCn, hKV, hVC, hCU⟩ :=
      dual_open hK hU hKU hUne hU_solid
    exact ⟨V, C, hVo, hCc, hVs, hCs, hKV, hVC, hCU, fun _ ↦ ⟨hVn, hCn⟩⟩
  · have hK_solid : IsSolid K := hsolid.resolve_right hU_solid
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · exact ⟨∅, ∅, isOpen_empty, isClosed_empty, isSolid_empty, isSolid_empty, Subset.rfl,
        Subset.rfl, empty_subset _, fun h ↦ False.elim (h.elim not_nonempty_empty
          fun h' ↦ hU_solid h'.2)⟩
    · obtain ⟨V, C, hVo, hCc, hVs, hCs, hVn, hCn, hKV, hVC, hCU⟩ :=
        exists_isOpen_isClosed_isSolid_between_compact_of_isClosed hK hK_solid hKne hU hKU
      exact ⟨V, C, hVo, hCc, hVs, hCs, hKV, hVC, hCU, fun _ ↦ ⟨hVn, hCn⟩⟩

private lemma finite_boundedComplComponents_containing {A : Set X} {ℱ : Set (Set X)}
    (hℱ : ℱ.Finite) (hℱ_ne : ∀ E ∈ ℱ, E.Nonempty) :
    {B ∈ boundedComplComponents A | ∃ E ∈ ℱ, E ⊆ B}.Finite := by
  classical
  have : Finite ↥ℱ := hℱ.to_subtype
  refine (finite_univ.image fun E : ↥ℱ ↦
    connectedComponentIn Aᶜ (hℱ_ne E.1 E.2).some).subset ?_
  rintro B ⟨hB_bdd, E, hEℱ, hEB⟩
  refine ⟨⟨E, hEℱ⟩, mem_univ _, ?_⟩
  rcases mem_complComponents_iff.mp hB_bdd.1 with ⟨y, -, rfl⟩
  exact (connectedComponentIn_eq (hEB (hℱ_ne E hEℱ).some_mem)).symm

private lemma finite_image_connectedComponentIn_sUnion {s : Set X} {𝒞 : Set (Set X)}
    (h𝒞 : 𝒞.Finite) (hpre : ∀ t ∈ 𝒞, IsPreconnected t) (hs : ⋃₀ 𝒞 ⊆ s) :
    (connectedComponentIn s '' ⋃₀ 𝒞).Finite := by
  classical
  have : Finite ↥𝒞 := h𝒞.to_subtype
  refine (finite_univ.image fun t : ↥𝒞 ↦
    if ht : t.1.Nonempty then connectedComponentIn s ht.some else ∅).subset ?_
  rintro _ ⟨x, ⟨t, ht𝒞, hxt⟩, rfl⟩
  have ht : t.Nonempty := ⟨x, hxt⟩
  refine ⟨⟨t, ht𝒞⟩, mem_univ _, ?_⟩
  dsimp only; split_ifs
  exact connectedComponentIn_eq
    ((hpre t ht𝒞).subset_connectedComponentIn ht.some_mem
      ((subset_sUnion_of_mem ht𝒞).trans hs) hxt)

private lemma isSemisolid_solidHull_sdiff [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {A : Set X} {S : Set (Set X)}
    (hA_booc : IsBoundedOpenOrCompact A) (hA_pre : IsPreconnected A)
    (hS : S ⊆ boundedComplComponents A) (hS_fin : S.Finite) :
    IsSemisolid (solidHull A \ ⋃₀ S) := by
  rw [isSemisolid_iff_finite_complComponents]
  refine ⟨(solidHull_sdiff_sUnion_eq A hS) ▸
    isPreconnected_union_sUnion_complComponents hA_booc.isOpenOrClosed hA_pre
      (sdiff_subset.trans fun _ h ↦ h.1), ?_⟩
  rw [complComponents_def, compl_solidHull_sdiff_sUnion_eq]
  exact finite_image_connectedComponentIn_sUnion
    ((finite_unboundedComplComponents hA_booc).union hS_fin)
    (fun _ hB ↦ hB.elim (fun h ↦ isPreconnected_of_mem_complComponents h.1)
      fun h ↦ isPreconnected_of_mem_complComponents (hS h).1) Subset.rfl

/-- Inner and outer semisolid approximation: between a compact set $K$ and an open semisolid
superset $W$ there lie a bounded open semisolid set $V$ and a compact semisolid set $D$ with
$K \subseteq V \subseteq D \subseteq W$. -/
theorem exists_isBoundedOpen_isCompact_isSemisolid_between [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {K W : Set X} (hK : IsCompact K) (hW : IsOpen W) (hW_ss : IsSemisolid W) (hKW : K ⊆ W) :
    ∃ V D, IsBoundedOpen V ∧ IsCompact D ∧ IsSemisolid V ∧ IsSemisolid D ∧
      K ⊆ V ∧ V ⊆ D ∧ D ⊆ W ∧ (W.Nonempty → V.Nonempty ∧ D.Nonempty) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · rw [subset_empty_iff] at hKW; subst hKW
    exact ⟨∅, ∅, isBoundedOpen_empty, isCompact_empty, isSemisolid_empty, isSemisolid_empty,
      Subset.rfl, Subset.rfl, Subset.rfl, fun h ↦ False.elim (not_nonempty_empty h)⟩
  obtain ⟨K', hK'_comp, hK_K', hK'W⟩ : ∃ K', IsCompact K' ∧ K ⊆ K' ∧ K' ⊆ W :=
    K.eq_empty_or_nonempty.elim (fun h ↦ h ▸ ⟨{hWne.some}, isCompact_singleton, empty_subset _,
      singleton_subset_iff.mpr hWne.some_mem⟩) fun _ ↦ ⟨K, hK, Subset.rfl, hKW⟩
  obtain ⟨U, hU_bo, hU_conn, hC_comp, hC_conn, hK'U, hCW⟩ :=
    exists_isBoundedOpen_isConnected_between hK'_comp hW hK'W (Or.inr ⟨hWne, hW_ss.isPreconnected⟩)
  let C := closure U
  let T' : Set (Set X) := {Vt ∈ boundedComplComponents C | ∃ E ∈ complComponents W, E ⊆ Vt}
  let S' : Set (Set X) := {Ds ∈ boundedComplComponents U | ∃ Vt ∈ T', Vt ⊆ Ds}
  have hT'_fin := finite_boundedComplComponents_containing hW_ss.finite_complComponents
    (fun _ ↦ nonempty_of_mem_complComponents) (A := C)
  have hS'_fin := finite_boundedComplComponents_containing hT'_fin
    (fun _ hVt ↦ nonempty_of_mem_complComponents hVt.1.1) (A := U)
  let V := solidHull U \ ⋃₀ S'; let D := solidHull C \ ⋃₀ T'
  have hS'_closed : IsClosed (⋃₀ S') := by
    rw [sUnion_eq_biUnion]
    exact hS'_fin.isClosed_biUnion fun _ h ↦
      isClosed_of_mem_complComponents_of_isOpen hU_bo.isOpen h.1.1
  have hUV : U ⊆ V := fun _ h ↦
    ⟨subset_solidHull h, fun ⟨_, hB, hxB⟩ ↦ subset_compl_of_mem_complComponents hB.1.1 hxB h⟩
  have hCD : C ⊆ D := fun _ h ↦
    ⟨subset_solidHull h, fun ⟨_, hB, hxB⟩ ↦ subset_compl_of_mem_complComponents hB.1.1 hxB h⟩
  have hVD : V ⊆ D := fun x hxV ↦ by
    by_contra hxD
    have hxDc : x ∈ (solidHull C \ ⋃₀ T')ᶜ := hxD
    rw [compl_solidHull_sdiff_sUnion_eq] at hxDc
    rcases hxDc with ⟨B, hB | hVt, hxB⟩
    · exact (compl_solidHull_eq_sUnion_unboundedComplComponents C ▸ ⟨B, hB, hxB⟩ :
        x ∈ (solidHull C)ᶜ) (solidHull_mono subset_closure hxV.1)
    · have hxU : x ∈ Uᶜ := fun h ↦
        subset_compl_of_mem_complComponents hVt.1.1 hxB (subset_closure h)
      by_cases hrc : IsRelCompact (connectedComponentIn Uᶜ x)
      · exact hxV.2 ⟨_, ⟨⟨⟨x, hxU, rfl⟩, hrc⟩, B, hVt,
          (isPreconnected_of_mem_complComponents hVt.1.1).subset_connectedComponentIn hxB
            fun _ hy h ↦ subset_compl_of_mem_complComponents hVt.1.1 hy (subset_closure h)⟩,
          mem_connectedComponentIn hxU⟩
      · exact (compl_solidHull_eq_sUnion_unboundedComplComponents U ▸
          ⟨_, ⟨⟨x, hxU, rfl⟩, hrc⟩, mem_connectedComponentIn hxU⟩ : x ∈ (solidHull U)ᶜ) hxV.1
  have hDW : D ⊆ W := fun x hxD ↦ by
    by_contra hxW
    have hxC : x ∈ Cᶜ := fun h ↦ hxW (hCW h)
    by_cases hrc : IsRelCompact (connectedComponentIn Cᶜ x)
    · exact hxD.2 ⟨_, ⟨⟨⟨x, hxC, rfl⟩, hrc⟩, _, ⟨x, hxW, rfl⟩,
        connectedComponentIn_mono x (compl_subset_compl.mpr hCW)⟩, mem_connectedComponentIn hxC⟩
    · exact (compl_solidHull_eq_sUnion_unboundedComplComponents C ▸
        ⟨_, ⟨⟨x, hxC, rfl⟩, hrc⟩, mem_connectedComponentIn hxC⟩ : x ∈ (solidHull C)ᶜ) hxD.1
  exact ⟨V, D, ⟨(isOpen_solidHull_of_isBoundedOpen hU_bo).sdiff hS'_closed,
      (isRelCompact_solidHull hU_bo.isBoundedOpenOrCompact).mono sdiff_subset⟩,
    (isCompact_solidHull_of_isCompact hC_comp).diff (isOpen_sUnion fun _ h ↦
      isOpen_of_mem_complComponents_of_isClosed hC_comp.isClosed h.1.1),
    isSemisolid_solidHull_sdiff hU_bo.isBoundedOpenOrCompact hU_conn.isPreconnected
      (fun _ h ↦ h.1) hS'_fin,
    isSemisolid_solidHull_sdiff (isBoundedOpenOrCompact_of_isCompact hC_comp) hC_conn.isPreconnected
      (fun _ h ↦ h.1) hT'_fin,
    hK_K'.trans (hK'U.trans hUV), hVD, hDW,
    fun _ ↦ ⟨hU_conn.nonempty.mono hUV, hC_conn.nonempty.mono hCD⟩⟩

end Approximation

/-! ### Relative boundedness and solidity in open subspaces -/

section OpenSubspace

variable {X : Type*} [TopologicalSpace X]

/-- In a Hausdorff space, if a subset $D \subseteq V$ is relatively compact in the subspace $V$,
then the image of its subspace closure equals its ambient closure $\overline{D}$. -/
theorem closure_subtype_eq_of_isRelCompact_subtype [T2Space X] {V D : Set X} (hDV : D ⊆ V)
    (hD : IsRelCompact (Subtype.val ⁻¹' D : Set V)) :
    Subtype.val '' closure (Subtype.val ⁻¹' D : Set V) = closure D := by
  have himg : Subtype.val '' (Subtype.val ⁻¹' D : Set V) = D := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hDV]
  refine Subset.antisymm ?_ (closure_minimal
    (fun x hxD ↦ ⟨⟨x, hDV hxD⟩, subset_closure hxD, rfl⟩)
    ((isRelCompact_iff.mp hD).image continuous_subtype_val).isClosed)
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y.1 ∈ closure (Subtype.val '' (Subtype.val ⁻¹' D : Set V)) := closure_subtype.mp hy
  rwa [himg] at hy'

/-- If a subset $D \subseteq V$ is relatively compact in $X$ and $\overline{D} \subseteq V$, then
$D$ is relatively compact in the subspace $V$. -/
theorem isRelCompact_subtype_of_isRelCompact {V D : Set X} (hDV : D ⊆ V)
    (hD : IsRelCompact D) (hcl : closure D ⊆ V) :
    IsRelCompact (Subtype.val ⁻¹' D : Set V) := by
  rw [isRelCompact_iff]
  have himg : Subtype.val '' (Subtype.val ⁻¹' D : Set V) = D := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hDV]
  refine ((Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr <| by
      rw [Subtype.image_preimage_coe, inter_eq_right.mpr hcl]; exact isRelCompact_iff.mp hD) :
    IsCompact (Subtype.val ⁻¹' closure D : Set V)).of_isClosed_subset isClosed_closure
    fun y hy ↦ ?_
  have hy' : y.1 ∈ closure (Subtype.val '' (Subtype.val ⁻¹' D : Set V)) := closure_subtype.mp hy
  rwa [himg] at hy'

/-- In a Hausdorff space, a subset $D \subseteq V$ is relatively compact in the subspace $V$ if
and only if $D$ is relatively compact in $X$ and $\overline{D} \subseteq V$. -/
theorem isRelCompact_subtype_iff [T2Space X] {V D : Set X} (hDV : D ⊆ V) :
    IsRelCompact (Subtype.val ⁻¹' D : Set V) ↔ IsRelCompact D ∧ closure D ⊆ V := by
  refine ⟨fun h ↦ ?_, fun ⟨hD, hcl⟩ ↦ isRelCompact_subtype_of_isRelCompact hDV hD hcl⟩
  have heq := closure_subtype_eq_of_isRelCompact_subtype hDV h
  exact ⟨isRelCompact_iff.mpr (heq ▸ (isRelCompact_iff.mp h).image continuous_subtype_val),
    heq ▸ Subtype.coe_image_subset V _⟩

/-- In a Hausdorff space, a subset $D \subseteq V$ that is relatively compact in $X$ is relatively
compact in the subspace $V$ if and only if $\overline{D} \subseteq V$. -/
theorem isRelCompact_subtype_iff_closure_subset [T2Space X] {V D : Set X} (hDV : D ⊆ V)
    (hD : IsRelCompact D) : IsRelCompact (Subtype.val ⁻¹' D : Set V) ↔ closure D ⊆ V :=
  (isRelCompact_subtype_iff hDV).trans (and_iff_right hD)

private lemma subspace_solidity_obstruction
    [LocallyConnectedSpace X] {V C : Set X} {W : Set V} (hV : IsOpen V) (hCV : C ⊆ V)
    (hC_closed : IsClosed C) (hC_solid : IsSolid C)
    (hW : W ∈ complComponents (Subtype.val ⁻¹' C : Set V))
    (hW_rc_amb : IsRelCompact (Subtype.val '' W : Set X))
    (hcl_sub : closure (Subtype.val '' W : Set X) ⊆ V) : CompactSpace X ∧ V = univ := by
  have : LocallyConnectedSpace V := hV.locallyConnectedSpace
  have hC_sub_closed : IsClosed (Subtype.val ⁻¹' C : Set V) :=
    hC_closed.preimage continuous_subtype_val
  have hW_conn := isConnected_of_mem_complComponents hW
  let U_X : Set X := Subtype.val '' W
  have hrest_open_V : IsOpen ((Subtype.val ⁻¹' C : Set V)ᶜ \ W) := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzC, hzW⟩
    refine mem_of_superset ((hC_sub_closed.isOpen_compl.connectedComponentIn
      (x := z)).mem_nhds (mem_connectedComponentIn hzC)) fun y hy ↦
        ⟨connectedComponentIn_subset _ _ hy, fun hyW ↦ hzW ?_⟩
    rcases mem_complComponents_iff.mp hW with ⟨w, -, rfl⟩
    rw [connectedComponentIn_eq hyW, ← connectedComponentIn_eq hy]
    exact mem_connectedComponentIn hzC
  have hUX_disj_rest : Disjoint U_X (Subtype.val '' ((Subtype.val ⁻¹' C : Set V)ᶜ \ W)) :=
    disjoint_left.mpr fun _ ⟨_, haW, h1⟩ ⟨_, ⟨_, hbW⟩, h2⟩ ↦
      hbW (Subtype.ext (h1.trans h2.symm) ▸ haW)
  have hcl_disj_rest := hUX_disj_rest.closure_left
    (hV.isOpenEmbedding_subtypeVal.isOpenMap _ hrest_open_V)
  have hcl_sub_CUX : closure U_X ⊆ C ∪ U_X := fun x hx ↦
    (em (x ∈ C)).elim Or.inl fun hxC ↦ Or.inr (by_contra fun hxUX ↦
      disjoint_left.mp hcl_disj_rest hx
        ⟨⟨x, hcl_sub hx⟩, ⟨hxC, fun hWmem ↦ hxUX ⟨⟨x, hcl_sub hx⟩, hWmem, rfl⟩⟩, rfl⟩)
  obtain ⟨x₀, hx₀UX⟩ := hW_conn.nonempty.image (Subtype.val : V → X)
  have hx₀C : x₀ ∈ Cᶜ := by
    rcases hx₀UX with ⟨_, hy₀W, rfl⟩; exact subset_compl_of_mem_complComponents hW hy₀W
  let U := connectedComponentIn Cᶜ x₀
  have hU_eq : U = U_X := (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset
    (hV.isOpenEmbedding_subtypeVal.isOpenMap W
      (isOpen_of_mem_complComponents_of_isClosed hC_sub_closed hW))
    ⟨x₀, mem_connectedComponentIn hx₀C, hx₀UX⟩ fun _ ⟨hy_cl, hyU⟩ ↦
      (hcl_sub_CUX hy_cl).resolve_left (connectedComponentIn_subset Cᶜ x₀ hyU)).antisymm
    ((hW_conn.isPreconnected.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
        hx₀UX fun _ ⟨_, hyW, hy_eq⟩ ↦ hy_eq ▸ subset_compl_of_mem_complComponents hW hyW)
  by_cases hc : CompactSpace X
  · have hU_univ : U = Cᶜ := (connectedComponentIn_subset Cᶜ x₀).antisymm
      (hC_solid.isPreconnected_compl.subset_connectedComponentIn hx₀C Subset.rfl)
    refine ⟨hc, eq_univ_of_univ_subset fun x _ ↦ (em (x ∈ C)).elim (fun h ↦ hCV h) fun hxC ↦ ?_⟩
    have hxU : x ∈ U := hU_univ ▸ hxC
    rw [hU_eq] at hxU
    exact (Subtype.coe_image_subset V W) hxU
  · have : NoncompactSpace X := not_compactSpace_iff.mp hc
    have hU_rc : IsRelCompact U := hU_eq.symm ▸ hW_rc_amb
    exact False.elim (hC_solid.not_isRelCompact_connectedComponentIn hx₀C hU_rc)

/-- If $V$ is a proper bounded open subset of a locally connected space $X$ and $C \subseteq V$
is closed and solid in $X$, then the closure in $X$ of every complementary component of $C$ in $V$
meets $X \setminus V$. -/
theorem closure_inter_compl_nonempty_of_mem_complComponents_subtype
    [LocallyConnectedSpace X] {V C : Set X} {W : Set V}
    (hV : IsBoundedOpen V) (hV_ne : V ≠ univ) (hCV : C ⊆ V) (hC_closed : IsClosed C)
    (hC_solid : IsSolid C) (hW : W ∈ complComponents (Subtype.val ⁻¹' C : Set V)) :
    (closure (Subtype.val '' W : Set X) ∩ Vᶜ).Nonempty := by
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right,
    compl_compl] at hempty
  exact hV_ne (subspace_solidity_obstruction hV.isOpen hCV hC_closed hC_solid hW
    (hV.isRelCompact.mono (Subtype.coe_image_subset V W)) hempty).2

/-- Subspace solidity: if $V$ is any open subset of a connected locally connected Hausdorff space
$X$ and $C \subseteq V$ is closed and solid in $X$, then $C$ is solid in $V$ with the subspace
topology. -/
theorem isSolid_subtype_of_isSolid [T2Space X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsOpen V) (hCV : C ⊆ V) (hC_closed : IsClosed C)
    (hC_solid : IsSolid C) : IsSolid (Subtype.val ⁻¹' C : Set V) := by
  have hC_sub_pre : IsPreconnected (Subtype.val ⁻¹' C : Set V) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hCV]
    exact hC_solid.isPreconnected
  by_cases hcV : CompactSpace V
  · have hV_comp : IsCompact V := isCompact_iff_compactSpace.mpr hcV
    rcases V.eq_empty_or_nonempty with rfl | hVne
    · rw [isSolid_iff_of_compactSpace, eq_empty_of_isEmpty (Subtype.val ⁻¹' C : Set (∅ : Set X))ᶜ]
      exact ⟨hC_sub_pre, isPreconnected_empty⟩
    · have hV_univ : V = univ := IsClopen.eq_univ ⟨hV_comp.isClosed, hV⟩ hVne
      subst hV_univ
      have : CompactSpace X := ⟨by simpa using hV_comp⟩
      rw [isSolid_iff_of_compactSpace]
      nth_rw 2 [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      rw [show Subtype.val '' (Subtype.val ⁻¹' C : Set (univ : Set X))ᶜ = Cᶜ by ext; simp]
      exact ⟨hC_sub_pre, hC_solid.isPreconnected_compl⟩
  · have : NoncompactSpace V := not_compactSpace_iff.mp hcV
    refine isSolid_iff_of_noncompactSpace.mpr ⟨hC_sub_pre, fun x hx hrc ↦ ?_⟩
    let W := connectedComponentIn (Subtype.val ⁻¹' C : Set V)ᶜ x
    have hD_iff := (isRelCompact_subtype_iff (Subtype.coe_image_subset V W)).mp
      (by rwa [Subtype.val_injective.preimage_image W])
    have hobs := subspace_solidity_obstruction hV hCV hC_closed hC_solid ⟨x, hx, rfl⟩
      hD_iff.1 hD_iff.2
    exact hcV (isCompact_iff_compactSpace.mp (hobs.2 ▸ hobs.1.isCompact_univ))

/-- Lifting solidity from a bounded open solid subspace: if $V$ is bounded open and solid in $X$,
$A \subseteq V$, and $A$ is bounded open or compact and solid in the subspace $V$, then $A$ is
bounded open or compact and solid in $X$. -/
theorem isSolid_of_isSolid_subtype [T2Space X] [PreconnectedSpace X] {V A : Set X}
    (hV_bo : IsBoundedOpen V) (hV_solid : IsSolid V) (hAV : A ⊆ V)
    (hA_booc : IsBoundedOpenOrCompact (Subtype.val ⁻¹' A : Set V))
    (hA_solid : IsSolid (Subtype.val ⁻¹' A : Set V)) :
    IsBoundedOpenOrCompact A ∧ IsSolid A := by
  have himg_A : Subtype.val '' (Subtype.val ⁻¹' A : Set V) = A := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hAV]
  refine ⟨(isBoundedOpenOrCompact_iff.mp hA_booc).elim
      (fun h ↦ (isBoundedOpen_iff.mpr ⟨himg_A ▸ hV_bo.isOpen.isOpenEmbedding_subtypeVal.isOpenMap
        _ h.isOpen, hV_bo.isRelCompact.mono hAV⟩).isBoundedOpenOrCompact)
      fun h ↦ isBoundedOpenOrCompact_of_isCompact
        (himg_A ▸ h.image continuous_subtype_val), ?_⟩
  have hA_pre : IsPreconnected A :=
    himg_A ▸ hA_solid.isPreconnected.image _ continuous_subtype_val.continuousOn
  rcases V.eq_empty_or_nonempty with rfl | hVne
  · rw [subset_empty_iff] at hAV; subst hAV; exact isSolid_empty
  rcases eq_or_ne V univ with rfl | hVne_univ
  · have : CompactSpace X := ⟨(isRelCompact_iff.mp hV_bo.isRelCompact).of_isClosed_subset
      isClosed_univ (by simp)⟩
    have : CompactSpace (univ : Set X) := isCompact_iff_compactSpace.mp isCompact_univ
    rw [isSolid_iff_of_compactSpace,
      show Aᶜ = Subtype.val '' (Subtype.val ⁻¹' A : Set (univ : Set X))ᶜ by ext; simp]
    exact ⟨hA_pre, hA_solid.isPreconnected_compl.image _ continuous_subtype_val.continuousOn⟩
  have : NoncompactSpace V := not_compactSpace_iff.mp fun hcV ↦ hVne_univ
    (IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.mpr hcV).isClosed, hV_bo.isOpen⟩ hVne)
  have hcomp_meets : ∀ E ∈ complComponents (Subtype.val ⁻¹' A : Set V),
      (closure (Subtype.val '' E : Set X) ∩ Vᶜ).Nonempty := fun E hE ↦ by
    rcases mem_complComponents_iff.mp hE with ⟨x, hx, rfl⟩
    by_contra hempty
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, ← subset_compl_iff_disjoint_right,
      compl_compl] at hempty
    exact hA_solid.not_isRelCompact_connectedComponentIn hx ((Subtype.val_injective.preimage_image
        (connectedComponentIn (Subtype.val ⁻¹' A : Set V)ᶜ x)) ▸
      isRelCompact_subtype_of_isRelCompact (Subtype.coe_image_subset V _)
        (hV_bo.isRelCompact.mono (Subtype.coe_image_subset V _)) hempty)
  by_cases hcX : CompactSpace X
  · refine isSolid_iff_of_compactSpace.mpr ⟨hA_pre, ?_⟩
    obtain ⟨v₀, hv₀⟩ := nonempty_compl.mpr hVne_univ
    let S : Set (Set X) :=
      (fun E : Set V ↦ Vᶜ ∪ Subtype.val '' E) '' complComponents (Subtype.val ⁻¹' A : Set V)
    have hAc_eq : Aᶜ = Vᶜ ∪ ⋃₀ S := by
      ext x
      refine ⟨fun hxA ↦ (em (x ∈ V)).elim (fun hxV ↦ Or.inr ⟨_, ⟨_, ⟨⟨x, hxV⟩, hxA, rfl⟩, rfl⟩,
        Or.inr ⟨⟨x, hxV⟩, mem_connectedComponentIn hxA, rfl⟩⟩) Or.inl, fun h hxA ↦ ?_⟩
      rcases h with hxV | ⟨_, ⟨E, hE, rfl⟩, hxV | ⟨_, hyE, rfl⟩⟩ <;>
        first | exact hxV (hAV hxA) | exact subset_compl_of_mem_complComponents hE hyE hxA
    rw [hAc_eq]
    rcases S.eq_empty_or_nonempty with hS_emp | ⟨_, E, hE, rfl⟩
    · simpa [hS_emp] using hV_solid.isPreconnected_compl
    have heq : Vᶜ ∪ ⋃₀ S = ⋃₀ S :=
      union_eq_right.mpr fun _ hxV ↦ ⟨Vᶜ ∪ Subtype.val '' E, ⟨E, hE, rfl⟩, Or.inl hxV⟩
    rw [heq]
    refine isPreconnected_sUnion v₀ S (fun _ ⟨_, _, h⟩ ↦ h ▸ Or.inl hv₀) ?_
    rintro _ ⟨E, hE, rfl⟩; dsimp only; rw [union_comm]
    exact isPreconnected_union_of_nonempty_closure_inter
      ((isPreconnected_of_mem_complComponents hE).image _ continuous_subtype_val.continuousOn)
      hV_solid.isPreconnected_compl (hcomp_meets E hE)
  · have : NoncompactSpace X := not_compactSpace_iff.mp hcX
    refine isSolid_iff_of_noncompactSpace.mpr ⟨hA_pre, fun x hx hrc ↦ ?_⟩
    by_cases hxV : x ∈ V
    · let E := connectedComponentIn (Subtype.val ⁻¹' A : Set V)ᶜ ⟨x, hxV⟩
      have hE : E ∈ complComponents (Subtype.val ⁻¹' A : Set V) := ⟨⟨x, hxV⟩, hx, rfl⟩
      obtain ⟨y, hy_cl, hyVc⟩ := hcomp_meets E hE
      exact hV_solid.not_isRelCompact_connectedComponentIn hyVc (hrc.mono <|
        subset_union_right.trans ((isPreconnected_union_of_nonempty_closure_inter
          ((isPreconnected_of_mem_complComponents hE).image _ continuous_subtype_val.continuousOn)
          (isPreconnected_connectedComponentIn (F := Vᶜ) (x := y))
          ⟨y, hy_cl, mem_connectedComponentIn hyVc⟩).subset_connectedComponentIn
          (Or.inl ⟨⟨x, hxV⟩, mem_connectedComponentIn hx, rfl⟩) (union_subset
            (fun _ ⟨_, hzE, hz⟩ ↦ hz ▸ subset_compl_of_mem_complComponents hE hzE)
            ((connectedComponentIn_subset Vᶜ y).trans (compl_subset_compl.mpr hAV)))))
    · exact hV_solid.not_isRelCompact_connectedComponentIn hxV
        (hrc.mono (connectedComponentIn_mono x (compl_subset_compl.mpr hAV)))

end OpenSubspace

/-! ### One-point compactification -/

section OnePoint

open scoped OnePoint

variable {X : Type*} [TopologicalSpace X]

/-- In a noncompact space, the image of a solid set $A \subseteq X$ under the canonical embedding
into the one-point compactification `OnePoint X` is solid in `OnePoint X`. -/
theorem isSolid_image_coe_onePoint [NoncompactSpace X] {A : Set X} (hA : IsSolid A) :
    IsSolid ((↑) '' A : Set (OnePoint X)) := by
  refine isSolid_iff_of_compactSpace.mpr
    ⟨hA.isPreconnected.image _ OnePoint.continuous_coe.continuousOn, ?_⟩
  rcases eq_or_ne A univ with rfl | hA_ne
  · rw [image_univ, OnePoint.compl_range_coe]; exact isPreconnected_singleton
  have hAc_ne : Aᶜ.Nonempty := nonempty_compl.mpr hA_ne
  have hinfty_cl : ∀ x ∈ Aᶜ,
      (∞ : OnePoint X) ∈ closure ((↑) '' connectedComponentIn Aᶜ x : Set (OnePoint X)) :=
    fun x hx ↦ mem_closure_iff_nhds.mpr fun U hU ↦ by
      obtain ⟨K, ⟨hK_closed, hK_comp⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
      by_contra hempty; rw [not_nonempty_iff_eq_empty] at hempty
      have hsub : connectedComponentIn Aᶜ x ⊆ K := fun y hy ↦ by
        by_contra hyK
        have hin : (y : OnePoint X) ∈ U ∩ ((↑) '' connectedComponentIn Aᶜ x) :=
          ⟨hKU (Or.inl ⟨y, hyK, rfl⟩), mem_image_of_mem _ hy⟩
        exact (hempty ▸ hin).elim
      exact hA.not_isRelCompact_connectedComponentIn hx (isRelCompact_iff.mpr
        (hK_comp.of_isClosed_subset isClosed_closure (closure_minimal hsub hK_closed)))
  have hcompl_eq : ((↑) '' A : Set (OnePoint X))ᶜ =
      ⋃ x ∈ Aᶜ, (((↑) '' connectedComponentIn Aᶜ x : Set (OnePoint X)) ∪ {∞}) := by
    rw [OnePoint.compl_image_coe]; ext z
    simp only [mem_union, mem_image, mem_compl_iff, mem_singleton_iff, mem_iUnion, exists_prop]
    constructor
    · rintro (⟨x, hx, rfl⟩ | rfl)
      exacts [⟨x, hx, .inl ⟨x, mem_connectedComponentIn hx, rfl⟩⟩,
        ⟨hAc_ne.some, hAc_ne.some_mem, .inr rfl⟩]
    · rintro ⟨x, _, ⟨y, hy, rfl⟩ | rfl⟩
      exacts [.inl ⟨y, connectedComponentIn_subset Aᶜ x hy, rfl⟩, .inr rfl]
  rw [hcompl_eq, ← sUnion_image]
  refine isPreconnected_sUnion (∞ : OnePoint X) _ (fun _ ⟨_, _, h⟩ ↦ h ▸ Or.inr rfl) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact isPreconnected_union_of_nonempty_closure_inter
    (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn)
    isPreconnected_singleton ⟨∞, hinfty_cl x hx, mem_singleton ∞⟩

/-- The one-point compactification of a locally compact, Hausdorff, connected, locally connected
space is locally connected. -/
theorem locallyConnectedSpace_onePoint [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] : LocallyConnectedSpace (OnePoint X) := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro z U hU
  induction z using OnePoint.rec with
  | infty =>
    by_cases hc : CompactSpace X
    · refine ⟨{∞}, singleton_subset_iff.mpr (mem_of_mem_nhds hU), ?_, rfl, isConnected_singleton⟩
      rw [← OnePoint.compl_range_coe, ← image_univ]
      exact OnePoint.isOpen_compl_image_coe.mpr ⟨isClosed_univ, isCompact_univ⟩
    · have : NoncompactSpace X := not_compactSpace_iff.mp hc
      have : ConnectedSpace X := ⟨by
        by_contra hempty; rw [not_nonempty_iff] at hempty; exact hc inferInstance⟩
      obtain ⟨K, ⟨-, hK_comp⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.mp hU
      obtain ⟨W, -, -, hWc_comp, hWc_conn, hKW, -⟩ := exists_isBoundedOpen_isConnected_between
        hK_comp isOpen_univ (subset_univ K) (Or.inr isConnected_univ)
      have hC_comp := isCompact_solidHull_of_isCompact hWc_comp
      exact ⟨((↑) '' solidHull (closure W) : Set (OnePoint X))ᶜ, Subset.trans (by
          rw [OnePoint.compl_image_coe]
          exact union_subset_union_left _ (image_mono (compl_subset_compl.mpr
            (hKW.trans (subset_closure.trans subset_solidHull))))) hKU,
        OnePoint.isOpen_compl_image_coe.mpr ⟨hC_comp.isClosed, hC_comp⟩,
        mem_compl OnePoint.infty_notMem_image_coe,
        ⟨⟨∞, mem_compl OnePoint.infty_notMem_image_coe⟩, (isSolid_image_coe_onePoint
          (isSolid_solidHull (isOpenOrClosed_of_isClosed isClosed_closure)
            hWc_conn.isPreconnected)).isPreconnected_compl⟩⟩
  | coe x =>
    rw [OnePoint.nhds_coe_eq] at hU
    obtain ⟨V, hVU, hV_open, hxV, hV_conn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance x
        (((↑) : X → OnePoint X) ⁻¹' U) hU
    exact ⟨(↑) '' V, image_subset_iff.mpr hVU, OnePoint.isOpen_image_coe.mpr hV_open,
      mem_image_of_mem _ hxV, hV_conn.image _ OnePoint.continuous_coe.continuousOn⟩

/-- Scoped instance form of `PaperLib.TopologicalSpace.locallyConnectedSpace_onePoint` (enabled via
`open scoped PaperLib.TopologicalSpace`). -/
scoped instance instLocallyConnectedSpaceOnePoint [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] : LocallyConnectedSpace (OnePoint X) :=
  locallyConnectedSpace_onePoint

end OnePoint

end PaperLib.TopologicalSpace
