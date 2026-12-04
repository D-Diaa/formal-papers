module

public import PaperLib.Topology.Sets.SolidSets.Hull

import TauCeti.Topology.Connected.Basic
import TauCeti.Topology.ConnectedComponents
import TauCeti.Topology.Frontier

/-!
# Component Decompositions of Solid and Semisolid Sets

Component decomposition and finiteness theorems for bounded open solid and semisolid sets after
removing compact solid or finitely many compact connected subsets, plus the
solid-or-hull-covering dichotomy in noncompact spaces.

## Main results

- `PaperLib.TopologicalSpace.IsSolid.isSemisolid`,
  `PaperLib.TopologicalSpace.isBoundedOpen_and_isSemisolid_sdiff_of_isPreconnected`,
  `PaperLib.TopologicalSpace.decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected`,
  `PaperLib.TopologicalSpace.exists_finset_decomp_open_solid_sdiff_of_not_isPreconnected`,
  `PaperLib.TopologicalSpace.decomp_open_semisolid_sdiff_compact_solid`,
  `PaperLib.TopologicalSpace.exists_finset_decomp_open_semisolid_sdiff`: bounded open
  solid/semisolid sets minus a compact solid subset.
- `PaperLib.TopologicalSpace.finite_nonempty_open_pieces_of_partition`,
  `PaperLib.TopologicalSpace.finite_open_pieces_of_partition`,
  `PaperLib.TopologicalSpace.finite_open_pieces_of_finset_partition`,
  `PaperLib.TopologicalSpace.finite_of_solid_partition_finite_compact`: finiteness of open
  connected pieces and solid partitions with finitely many compact pieces.
- `PaperLib.TopologicalSpace.decomp_open_solid_sdiff_compact_preconnected_components`,
  `PaperLib.TopologicalSpace.exists_decomp_open_solid_sdiff_of_not_isPreconnected_sdiff_solidHull`,
  `PaperLib.TopologicalSpace.exists_decomp_open_solid_sdiff_of_isPreconnected_sdiff_solidHull`,
  `PaperLib.TopologicalSpace.decomp_open_semisolid_sdiff_finset_compact_preconnected`: removing one
  or finitely many compact preconnected subsets.
- `PaperLib.TopologicalSpace.solid_or_hull_covering_dichotomy`,
  `PaperLib.TopologicalSpace.solid_or_hull_covering_exclusive`: dichotomy between a solid
  decomposition and a component whose solid hull covers the ambient bounded open solid set.
- Concrete witnesses on $\mathbb{R}$ and `OnePoint ℝ`:
  `PaperLib.TopologicalSpace.decomp_Ioo_sdiff_Icc_real`,
  `PaperLib.TopologicalSpace.isBoundedOpen_and_isSemisolid_onePoint_sdiff_Icc_real`,
  `PaperLib.TopologicalSpace.decomp_Ioo_sdiff_pair_Icc_real`.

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

/-! ### Private structural helpers -/

section Helpers

variable {X : Type*} [TopologicalSpace X]

private lemma isPreconnected_union_sUnion_of_closure_inter_nonempty
    {A : Set X} {S : Set (Set X)} (hAne : A.Nonempty) (hA : IsPreconnected A)
    (hS : ∀ B ∈ S, IsPreconnected B ∧ (closure A ∩ B).Nonempty) :
    IsPreconnected (A ∪ ⋃₀ S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨B₀, hB₀⟩
  · simpa using hA
  obtain ⟨a, haA⟩ := hAne
  have heq : A ∪ ⋃₀ S = ⋃₀ ((fun B ↦ A ∪ B) '' S) := by
    ext x; simp only [mem_union, mem_sUnion, mem_image, exists_exists_and_eq_and]
    exact ⟨fun | .inl hxA => ⟨B₀, hB₀, .inl hxA⟩ | .inr ⟨B, hBS, hxB⟩ => ⟨B, hBS, .inr hxB⟩,
      fun | ⟨_, _, .inl hxA⟩ => .inl hxA | ⟨B, hBS, .inr hxB⟩ => .inr ⟨B, hBS, hxB⟩⟩
  rw [heq]; refine isPreconnected_sUnion a _ (fun _ ⟨_, _, h⟩ ↦ h ▸ Or.inl haA) ?_
  rintro _ ⟨B, hBS, rfl⟩
  exact isPreconnected_union_of_nonempty_closure_inter hA (hS B hBS).1 (hS B hBS).2

private lemma finite_connectedComponents_of_finite_sUnion_preconnected
    {s : Set X} {S : Set (Set X)} (hS_fin : S.Finite)
    (hS_pre : ∀ B ∈ S, IsPreconnected B) (hs : sᶜ = ⋃₀ S) :
    Finite (ConnectedComponents ↥sᶜ) :=
  (finite_complComponents_iff s).mp
    (complComponents_def s ▸ hs ▸ hS_fin.image_connectedComponentIn_sUnion hS_pre Subset.rfl)

omit [TopologicalSpace X] in
private lemma subtype_image_compl {V : Set X} (W : Set V) :
    Subtype.val '' (Wᶜ : Set V) = V \ (Subtype.val '' W) := by
  ext x; simp only [mem_image, mem_compl_iff, Set.mem_sdiff, Subtype.exists]
  exact ⟨fun ⟨_, hy, hyW, rfl⟩ ↦ ⟨hy, fun ⟨_, _, hzW, hzy⟩ ↦ hyW (by subst hzy; exact hzW)⟩,
    fun ⟨hxV, hxW⟩ ↦ ⟨x, hxV, fun hmem ↦ hxW ⟨x, hxV, hmem, rfl⟩, rfl⟩⟩

private lemma subtype_image_connectedComponentIn_compl_preimage
    {V C : Set X} {y : V} (hy : y.1 ∈ V \ C) :
    Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' C : Set V)ᶜ y =
      connectedComponentIn (V \ C) y.1 := by
  have himg_sub : Subtype.val '' (Subtype.val ⁻¹' C : Set V)ᶜ = V \ C := by
    ext x; simp only [mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff, Subtype.exists]
    exact ⟨fun ⟨a, haV, haC, hax⟩ ↦ hax ▸ ⟨haV, haC⟩, fun ⟨hxV, hxC⟩ ↦ ⟨x, hxV, hxC, rfl⟩⟩
  refine Subset.antisymm
    ((isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨y, mem_connectedComponentIn (hy.2 : y ∈ (Subtype.val ⁻¹' C : Set V)ᶜ), rfl⟩
      ((image_mono (connectedComponentIn_subset _ _)).trans himg_sub.le)) ?_
  have hpre : IsPreconnected ((Subtype.val : V → X) ⁻¹' connectedComponentIn (V \ C) y.1) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr ((connectedComponentIn_subset _ _).trans sdiff_subset)]
    exact isPreconnected_connectedComponentIn
  exact fun x hx ↦ ⟨⟨x, (connectedComponentIn_subset _ _ hx).1⟩,
    hpre.subset_connectedComponentIn (mem_connectedComponentIn hy)
      (fun z hz ↦ (connectedComponentIn_subset (V \ C) y.1 hz).2) hx, rfl⟩

private lemma image_complComponents_subtype_eq (V C : Set X) :
    (fun W : Set V ↦ Subtype.val '' W) '' complComponents (Subtype.val ⁻¹' C : Set V) =
      connectedComponentIn (V \ C) '' (V \ C) := by
  ext A; simp only [mem_image, mem_complComponents_iff, mem_compl_iff, mem_preimage, Subtype.exists]
  constructor
  · rintro ⟨_, ⟨x, hxV, hxC, rfl⟩, rfl⟩
    exact ⟨x, ⟨hxV, hxC⟩,
      (subtype_image_connectedComponentIn_compl_preimage (y := ⟨x, hxV⟩) ⟨hxV, hxC⟩).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨connectedComponentIn (Subtype.val ⁻¹' C : Set V)ᶜ ⟨x, hx.1⟩, ⟨x, hx.1, hx.2, rfl⟩,
      subtype_image_connectedComponentIn_compl_preimage (y := ⟨x, hx.1⟩) hx⟩

private lemma subset_of_isPreconnected_of_subset_sUnion {A B : Set X} {S : Set (Set X)}
    (hA : IsPreconnected A) (hS_open : ∀ U ∈ S, IsOpen U) (hS_disj : S.PairwiseDisjoint id)
    (hAS : A ⊆ ⋃₀ S) (hB : B ∈ S) (hAB : (A ∩ B).Nonempty) : A ⊆ B :=
  hA.subset_of_subset_iUnion (fun (u : ↥S) ↦ hS_open u.1 u.2)
    (fun (a b : ↥S) hab ↦ hS_disj a.2 b.2 (Subtype.coe_injective.ne hab))
    (fun _ hy ↦ let ⟨U, hUS, hyU⟩ := mem_sUnion.mp (hAS hy); mem_iUnion.mpr ⟨⟨U, hUS⟩, hyU⟩)
    (i := ⟨B, hB⟩) hAB

private lemma isOpen_components_pairwiseDisjoint [LocallyConnectedSpace X] {s : Set X}
    (hs : IsOpen s) :
    (∀ U ∈ connectedComponentIn s '' s, IsOpen U) ∧
      (connectedComponentIn s '' s).PairwiseDisjoint id := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩; exact hs.connectedComponentIn
  · rintro _ ⟨x₁, -, rfl⟩ _ ⟨x₂, -, rfl⟩ hne
    exact disjoint_left.mpr fun y hy₁ hy₂ ↦
      hne ((connectedComponentIn_eq hy₁).trans (connectedComponentIn_eq hy₂).symm)

private lemma sUnion_connectedComponentIn_image (s : Set X) :
    ⋃₀ (connectedComponentIn s '' s) = s := by
  ext x; simp only [mem_sUnion, mem_image]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hx⟩ ↦ connectedComponentIn_subset _ _ hx,
    fun hx ↦ ⟨connectedComponentIn s x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩⟩

private lemma compactSpace_of_isBoundedOpen_univ {V : Set X} (hV : IsBoundedOpen V)
    (hVu : V = univ) : CompactSpace X := by
  subst hVu; exact ⟨by simpa [closure_univ] using isRelCompact_iff.mp hV.isRelCompact⟩

private lemma noncompactSpace_subtype_of_ne_univ [T2Space X] [PreconnectedSpace X]
    {V : Set X} (hV : IsBoundedOpen V) (hVne : V.Nonempty) (hV_univ : V ≠ univ) :
    NoncompactSpace ↥V :=
  ⟨fun h ↦ hV_univ
    (IsClopen.eq_univ ⟨(isCompact_iff_compactSpace.mpr ⟨h⟩).isClosed, hV.isOpen⟩ hVne)⟩

private lemma finset_partition_of_finite_components [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsOpen V) (hC : IsClosed C) (hCV : C ⊆ V)
    (hfin : (connectedComponentIn (V \ C) '' (V \ C)).Finite) :
    ∃ U : Finset (Set X), (U : Set (Set X)).PairwiseDisjoint id ∧
      Disjoint C (⋃₀ (U : Set (Set X))) ∧ V = C ∪ ⋃₀ (U : Set (Set X)) ∧
      (U : Set (Set X)) = connectedComponentIn (V \ C) '' (V \ C) := by
  classical
  have hU_sUnion : ⋃₀ (hfin.toFinset : Set (Set X)) = V \ C := by
    rw [hfin.coe_toFinset, sUnion_connectedComponentIn_image]
  refine ⟨hfin.toFinset, hfin.coe_toFinset.symm ▸
    (isOpen_components_pairwiseDisjoint (hV.sdiff hC)).2, ?_, ?_, hfin.coe_toFinset⟩
  · rw [hU_sUnion]; exact disjoint_sdiff_self_right
  · rw [hU_sUnion, union_sdiff_cancel hCV]

private lemma finite_complComponents_subtype_of_isSolid [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {V C : Set X}
    (hV : IsBoundedOpen V) (hV_pre : IsPreconnected V) (hVne : V.Nonempty) (hV_univ : V ≠ univ)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V) :
    (complComponents (Subtype.val ⁻¹' C : Set V)).Finite := by
  have : PreconnectedSpace ↥V := isPreconnected_iff_preconnectedSpace.mp hV_pre
  have : LocallyConnectedSpace ↥V := hV.isOpen.locallyConnectedSpace
  have : LocallyCompactSpace ↥V := hV.isOpen.locallyCompactSpace
  have : NoncompactSpace ↥V := noncompactSpace_subtype_of_ne_univ hV hVne hV_univ
  have hCV_comp : IsCompact (Subtype.val ⁻¹' C : Set V) := by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      inter_eq_right.mpr hCV]
    exact hC
  have hCV_solid := isSolid_subtype_of_isSolid hV.isOpen hCV hC.isClosed hC_solid
  refine (finite_unboundedComplComponents
    (isBoundedOpenOrCompact_of_isCompact hCV_comp)).subset fun W hW ↦ ?_
  rcases mem_complComponents_iff.mp hW with ⟨y, hy, rfl⟩
  exact ⟨hW, hCV_solid.not_isRelCompact_connectedComponentIn hy⟩

private lemma sdiff_single_compact_preconnected_components_semisolid [T2Space X]
    [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC : IsCompact C) (hC_pre : IsPreconnected C) (hCV : C ⊆ V) :
    ∀ U ∈ connectedComponentIn (V \ C) '' (V \ C),
      IsBoundedOpen U ∧ IsSemisolid U ∧ U.Nonempty := by
  classical
  rintro U ⟨x, hx, rfl⟩
  have : PreconnectedSpace ↥V := isPreconnected_iff_preconnectedSpace.mp hV_ss.isPreconnected
  have : LocallyConnectedSpace ↥V := hV.isOpen.locallyConnectedSpace
  have hC_V_pre : IsPreconnected (Subtype.val ⁻¹' C : Set V) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hCV]
    exact hC_pre
  have hVU_pre : IsPreconnected (V \ connectedComponentIn (V \ C) x) := by
    rw [← subtype_image_connectedComponentIn_compl_preimage (y := ⟨x, hx.1⟩) hx,
      ← subtype_image_compl]
    exact (isPreconnected_compl_of_mem_complComponents
      (isOpenOrClosed_of_isClosed (hC.isClosed.preimage continuous_subtype_val)) hC_V_pre
      ⟨⟨x, hx.1⟩, hx.2, rfl⟩).image _ continuous_subtype_val.continuousOn
  have hU_compl : (connectedComponentIn (V \ C) x)ᶜ =
      Vᶜ ∪ (V \ connectedComponentIn (V \ C) x) := by
    ext y; simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
    exact ⟨fun hy ↦ (em (y ∈ V)).elim (fun hyV ↦ Or.inr ⟨hyV, hy⟩) Or.inl,
      fun | .inl hyV => fun hy ↦ hyV ((connectedComponentIn_subset _ _ hy).1) | .inr ⟨_, hy⟩ => hy⟩
  refine ⟨⟨(hV.isOpen.sdiff hC.isClosed).connectedComponentIn,
      hV.isRelCompact.mono ((connectedComponentIn_subset _ _).trans sdiff_subset)⟩,
    ⟨isPreconnected_connectedComponentIn, finite_connectedComponents_of_finite_sUnion_preconnected
      (S := insert (V \ connectedComponentIn (V \ C) x) (complComponents V))
      (hV_ss.finite_complComponents.insert _)
      (fun B hB ↦ (mem_insert_iff.mp hB).elim (fun h ↦ h ▸ hVU_pre)
        isPreconnected_of_mem_complComponents) ?_⟩, ⟨x, mem_connectedComponentIn hx⟩⟩
  rw [sUnion_insert, sUnion_complComponents, union_comm, hU_compl]

private lemma solidHull_sdiff_self (s : Set X) :
    solidHull s \ s = ⋃₀ boundedComplComponents s := by
  rw [solidHull_eq_union_sUnion_boundedComplComponents, union_sdiff_left,
    sdiff_eq_self_iff_disjoint.mpr (disjoint_self_sUnion_boundedComplComponents s)]

end Helpers

/-! ### Decomposition of open solid and semisolid sets minus compact solid sets -/

section DecompCompactSolid

variable {X : Type*} [TopologicalSpace X]

/-- In a locally compact Hausdorff connected locally connected space, every bounded open or
compact solid subset is semisolid. -/
theorem IsSolid.isSemisolid [T2Space X] [WeaklyLocallyCompactSpace X] [PreconnectedSpace X]
    [LocallyConnectedSpace X] {s : Set X} (hs_booc : IsBoundedOpenOrCompact s)
    (hs : IsSolid s) : IsSemisolid s := by
  by_cases hc : CompactSpace X
  · exact hs.isSemisolid_of_compactSpace
  · have : NoncompactSpace X := not_compactSpace_iff.mp hc
    refine (isSemisolid_iff_finite_boundedComplComponents hs_booc).mpr ⟨hs.isPreconnected, ?_⟩
    have hemp : boundedComplComponents s = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨_, hx, rfl⟩, hrc⟩
      exact hs.not_isRelCompact_connectedComponentIn hx hrc
    simp [hemp]

/-- Removing a compact solid subset from a bounded open solid subset leaves a bounded open
semisolid set partitioning $V$ whenever the difference is preconnected. -/
theorem isBoundedOpen_and_isSemisolid_sdiff_of_isPreconnected [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_solid : IsSolid V)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V)
    (hpre : IsPreconnected (V \ C)) :
    IsBoundedOpen (V \ C) ∧ IsSemisolid (V \ C) ∧ Disjoint C (V \ C) ∧ V = C ∪ (V \ C) := by
  classical
  refine ⟨⟨hV.isOpen.sdiff hC.isClosed, hV.isRelCompact.mono sdiff_subset⟩, ⟨hpre, ?_⟩,
    disjoint_sdiff_self_right, (union_sdiff_cancel hCV).symm⟩
  have hcompl : (V \ C)ᶜ = Vᶜ ∪ C := by
    ext x; simp only [mem_compl_iff, Set.mem_sdiff, mem_union, not_and, not_not]
    exact ⟨fun h ↦ (em (x ∈ V)).elim (fun hxV ↦ Or.inr (h hxV)) Or.inl,
      fun | .inl hxV => fun hxV' ↦ False.elim (hxV hxV') | .inr hxC => fun _ ↦ hxC⟩
  have hV_ss : IsSemisolid V := hV_solid.isSemisolid hV.isBoundedOpenOrCompact
  refine finite_connectedComponents_of_finite_sUnion_preconnected
    (S := insert C (complComponents V)) (hV_ss.finite_complComponents.insert C)
    (fun B hB ↦ (mem_insert_iff.mp hB).elim (fun h ↦ h ▸ hC_solid.isPreconnected)
      isPreconnected_of_mem_complComponents) ?_
  rw [sUnion_insert, sUnion_complComponents, union_comm, hcompl]

/-- If removing a compact solid subset $C \subseteq V$ from a bounded open solid set $V$
disconnects $V \setminus C$, then the connected components of $V \setminus C$ form a finite
nonempty family of at least two pairwise disjoint nonempty bounded open solid sets partitioning
$V \setminus C$. -/
theorem decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_solid : IsSolid V)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V)
    (hdisc : ¬ IsPreconnected (V \ C)) :
    (complComponents (Subtype.val ⁻¹' C : Set V)).Finite ∧
      2 ≤ (complComponents (Subtype.val ⁻¹' C : Set V)).ncard ∧
      (∀ W ∈ complComponents (Subtype.val ⁻¹' C : Set V),
        IsBoundedOpen (Subtype.val '' W) ∧ IsSolid (Subtype.val '' W) ∧
          (Subtype.val '' W).Nonempty) ∧
      ((fun W : Set V ↦ Subtype.val '' W) ''
        complComponents (Subtype.val ⁻¹' C : Set V)).PairwiseDisjoint id ∧
      Disjoint C (⋃ W ∈ complComponents (Subtype.val ⁻¹' C : Set V), Subtype.val '' W) ∧
      V = C ∪ ⋃ W ∈ complComponents (Subtype.val ⁻¹' C : Set V), Subtype.val '' W := by
  classical
  have hV_ne : V.Nonempty := nonempty_iff_ne_empty.mpr fun h ↦
    hdisc (by simp [h, isPreconnected_empty])
  have hV_univ : V ≠ univ := fun hVu ↦ by
    have : CompactSpace X := compactSpace_of_isBoundedOpen_univ hV hVu
    exact hdisc ((hVu ▸ compl_eq_univ_sdiff C) ▸ hC_solid.isPreconnected_compl)
  have : PreconnectedSpace ↥V := isPreconnected_iff_preconnectedSpace.mp hV_solid.isPreconnected
  have : LocallyConnectedSpace ↥V := hV.isOpen.locallyConnectedSpace
  let C_V : Set V := Subtype.val ⁻¹' C
  have hCV_closed : IsClosed C_V := hC.isClosed.preimage continuous_subtype_val
  have hCV_pre : IsPreconnected C_V := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.mpr hCV]
    exact hC_solid.isPreconnected
  have hfin : (complComponents C_V).Finite :=
    finite_complComponents_subtype_of_isSolid hV hV_solid.isPreconnected hV_ne hV_univ
      hC hC_solid hCV
  have hparts : ∀ W ∈ complComponents C_V,
      IsBoundedOpen (Subtype.val '' W) ∧ IsSolid (Subtype.val '' W) ∧
        (Subtype.val '' W).Nonempty := fun W hW ↦ by
    let Vk : Set X := Subtype.val '' W
    have hW_conn := isConnected_of_mem_complComponents hW
    have hVk_bo : IsBoundedOpen Vk :=
      ⟨hV.isOpen.isOpenEmbedding_subtypeVal.isOpenMap W
        (isOpen_of_mem_complComponents_of_isClosed hCV_closed hW),
        hV.isRelCompact.mono (Subtype.coe_image_subset V W)⟩
    have hVk_pre : IsPreconnected Vk :=
      hW_conn.isPreconnected.image _ continuous_subtype_val.continuousOn
    have hV_sdiff_pre : IsPreconnected (V \ Vk) := by
      rw [← subtype_image_compl]
      exact (isPreconnected_compl_of_mem_complComponents (isOpenOrClosed_of_isClosed hCV_closed)
        hCV_pre hW).image _ continuous_subtype_val.continuousOn
    have hVC_sdiff_ne : ((V \ C) \ Vk).Nonempty := nonempty_iff_ne_empty.mpr fun hemp ↦ by
      have hVC_eq : V \ C = Vk := (sdiff_eq_empty.mp hemp).antisymm
        fun _ ⟨y, hyW, hyx⟩ ↦ hyx ▸ ⟨y.2, subset_compl_of_mem_complComponents hW hyW⟩
      exact hdisc (hVC_eq ▸ hVk_pre)
    obtain ⟨z, ⟨hzV, hzC⟩, hzVk⟩ := hVC_sdiff_ne
    let W' := connectedComponentIn C_Vᶜ ⟨z, hzV⟩
    have hW' : W' ∈ complComponents C_V := ⟨⟨z, hzV⟩, hzC, rfl⟩
    have hW'ne : W' ≠ W := fun heq ↦ hzVk ⟨⟨z, hzV⟩, heq ▸ mem_connectedComponentIn hzC, rfl⟩
    have hW'_sub : Subtype.val '' W' ⊆ V \ Vk := fun _ ⟨y, hyW', hyx⟩ ↦ hyx ▸
      ⟨y.2, fun ⟨w, hwW, hwy⟩ ↦ disjoint_left.mp
        (disjoint_of_mem_complComponents hW' hW hW'ne) hyW' (Subtype.ext hwy ▸ hwW)⟩
    obtain ⟨p, hp_cl, hp_Vc⟩ := closure_inter_compl_nonempty_of_mem_complComponents_subtype
      hV hV_univ hCV hC.isClosed hC_solid hW'
    have hVkc : Vkᶜ = (V \ Vk) ∪ Vᶜ := by
      ext x; simp only [mem_compl_iff, Set.mem_sdiff, mem_union]
      exact ⟨fun h ↦ (em (x ∈ V)).elim (fun hxV ↦ Or.inl ⟨hxV, h⟩) Or.inr,
        fun | .inl ⟨_, hx⟩ => hx | .inr hxV => fun hxVk ↦ hxV (Subtype.coe_image_subset V W hxVk)⟩
    refine ⟨hVk_bo, ?_, hW_conn.nonempty.image Subtype.val⟩
    by_cases hc : CompactSpace X
    · exact isSolid_iff_of_compactSpace.mpr ⟨hVk_pre, hVkc ▸
        isPreconnected_union_of_nonempty_closure_inter hV_sdiff_pre hV_solid.isPreconnected_compl
          ⟨p, closure_mono hW'_sub hp_cl, hp_Vc⟩⟩
    · have : NoncompactSpace X := not_compactSpace_iff.mp hc
      refine isSolid_iff_of_noncompactSpace.mpr ⟨hVk_pre, fun x hx hrc ↦ ?_⟩
      obtain ⟨F₀, hF₀, hpF₀⟩ := mem_sUnion.mp (sUnion_complComponents V ▸ hp_Vc : p ∈ ⋃₀ _)
      let S : Set (Set X) := {F ∈ complComponents V | (closure (V \ Vk) ∩ F).Nonempty}
      let Gk : Set X := (V \ Vk) ∪ ⋃₀ S
      have hGk_pre : IsPreconnected Gk :=
        isPreconnected_union_sUnion_of_closure_inter_nonempty
          ⟨z, hzV, hzVk⟩ hV_sdiff_pre
          fun F hF ↦ ⟨isPreconnected_of_mem_complComponents hF.1, hF.2⟩
      have hGk_sub : Gk ⊆ Vkᶜ := hVkc ▸ union_subset subset_union_left
        (sUnion_subset fun F hF ↦
          (subset_compl_of_mem_complComponents hF.1).trans subset_union_right)
      rcases hVkc ▸ hx with hx_sdiff | hx_Vc
      · have hGk_comp := hGk_pre.subset_connectedComponentIn (Or.inl hx_sdiff) hGk_sub
        have hF₀_eq : F₀ = connectedComponentIn Vᶜ p := by
          rcases mem_complComponents_iff.mp hF₀ with ⟨_, -, rfl⟩; exact connectedComponentIn_eq hpF₀
        have hF₀_mem : F₀ ∈ S := ⟨hF₀, p, closure_mono hW'_sub hp_cl, hpF₀⟩
        exact hV_solid.not_isRelCompact_connectedComponentIn hp_Vc (hrc.mono (hF₀_eq ▸
          ((subset_sUnion_of_mem hF₀_mem).trans subset_union_right).trans hGk_comp))
      · exact hV_solid.not_isRelCompact_connectedComponentIn hx_Vc (hrc.mono <|
          isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hx_Vc) ((connectedComponentIn_subset Vᶜ x).trans
              (compl_subset_compl.mpr (Subtype.coe_image_subset V W))))
  have hbi_eq : (⋃ W ∈ complComponents C_V, Subtype.val '' W) = V \ C := by
    rw [← sUnion_image, image_complComponents_subtype_eq V C, sUnion_connectedComponentIn_image]
  have htwo : 2 ≤ (complComponents C_V).ncard := by
    by_contra hlt
    have hle1 : hfin.toFinset.card ≤ 1 := by
      simpa [Set.ncard_eq_toFinset_card _ hfin] using Nat.lt_succ_iff.mp (not_le.mp hlt)
    have hsub : (complComponents C_V).Subsingleton := fun a ha b hb ↦
      Finset.card_le_one.mp hle1 a (hfin.mem_toFinset.mpr ha) b (hfin.mem_toFinset.mpr hb)
    rcases (complComponents C_V).eq_empty_or_nonempty with hemp | ⟨W₀, hW₀⟩
    · have hVC_emp : V \ C = ∅ := by rw [← hbi_eq, hemp]; simp
      exact hdisc (hVC_emp ▸ isPreconnected_empty)
    · have hW₀_eq : complComponents C_V = {W₀} :=
        Subset.antisymm (fun _ hW ↦ hsub hW hW₀) (singleton_subset_iff.mpr hW₀)
      have hVC_eq : V \ C = Subtype.val '' W₀ := by rw [← hbi_eq, hW₀_eq]; simp
      exact hdisc (hVC_eq ▸ (hparts W₀ hW₀).2.1.isPreconnected)
  refine ⟨hfin, htwo, hparts,
    image_complComponents_subtype_eq V C ▸
      (isOpen_components_pairwiseDisjoint (hV.isOpen.sdiff hC.isClosed)).2, ?_, ?_⟩
  · rw [hbi_eq]; exact disjoint_sdiff_self_right
  · rw [hbi_eq, union_sdiff_cancel hCV]

/-- `Finset` partition form of `decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected`:
if $V \setminus C$ is disconnected for $C \subseteq V$ compact solid inside $V$ bounded open
solid, then $V \setminus C$ is the disjoint union of a `Finset` of at least two nonempty bounded
open solid sets (its connected components). -/
theorem exists_finset_decomp_open_solid_sdiff_of_not_isPreconnected [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_solid : IsSolid V)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V)
    (hdisc : ¬ IsPreconnected (V \ C)) :
    ∃ U : Finset (Set X), 2 ≤ U.card ∧ (U : Set (Set X)).PairwiseDisjoint id ∧
      (∀ u ∈ U, IsBoundedOpen u ∧ IsSolid u ∧ u.Nonempty) ∧
      Disjoint C (⋃₀ (U : Set (Set X))) ∧ V = C ∪ ⋃₀ (U : Set (Set X)) ∧
      (U : Set (Set X)) = connectedComponentIn (V \ C) '' (V \ C) := by
  classical
  obtain ⟨hfin, htwo, hparts, -, -, -⟩ :=
    decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected
      hV hV_solid hC hC_solid hCV hdisc
  have hcomp_fin : (connectedComponentIn (V \ C) '' (V \ C)).Finite :=
    image_complComponents_subtype_eq V C ▸ hfin.image _
  obtain ⟨U, hU_disj, hCU_disj, hVU, hU_eq⟩ :=
    finset_partition_of_finite_components hV.isOpen hC.isClosed hCV hcomp_fin
  have hU_card : 2 ≤ U.card := by
    rw [← Set.ncard_coe_finset, hU_eq, ← image_complComponents_subtype_eq V C,
      Set.ncard_image_of_injective _ Subtype.val_injective.image_injective]
    exact htwo
  refine ⟨U, hU_card, hU_disj, fun u hu ↦ ?_, hCU_disj, hVU, hU_eq⟩
  rcases (image_complComponents_subtype_eq V C).symm ▸ (hU_eq ▸ Finset.mem_coe.mpr hu) with
    ⟨W, hW, rfl⟩
  exact hparts W hW

/-- Removing a compact solid subset $C \subseteq V$ from a bounded open semisolid subset $V$
yields finitely many connected components, each of which is nonempty, bounded open, and
semisolid. -/
theorem decomp_open_semisolid_sdiff_compact_solid [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V) :
    Finite (ConnectedComponents ↥(V \ C)) ∧
      (connectedComponentIn (V \ C) '' (V \ C)).Finite ∧
      ∀ W ∈ connectedComponentIn (V \ C) '' (V \ C),
        IsBoundedOpen W ∧ IsSemisolid W ∧ W.Nonempty := by
  have hfin : (connectedComponentIn (V \ C) '' (V \ C)).Finite := by
    rcases V.eq_empty_or_nonempty with rfl | hV_ne
    · simp
    by_cases hV_univ : V = univ
    · have : CompactSpace X := compactSpace_of_isBoundedOpen_univ hV hV_univ
      rw [hV_univ, ← compl_eq_univ_sdiff]
      refine (finite_singleton Cᶜ).subset ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (connectedComponentIn_subset Cᶜ x).antisymm
        (hC_solid.isPreconnected_compl.subset_connectedComponentIn hx Subset.rfl)
    · rw [← image_complComponents_subtype_eq V C]
      exact (finite_complComponents_subtype_of_isSolid hV hV_ss.isPreconnected hV_ne hV_univ
        hC hC_solid hCV).image _
  have hcc : Finite (ConnectedComponents ↥(V \ C)) := by
    have hcc' := (finite_complComponents_iff (V \ C)ᶜ).mp
      (by rwa [complComponents_def, compl_compl])
    rwa [compl_compl] at hcc'
  exact ⟨hcc, hfin,
    sdiff_single_compact_preconnected_components_semisolid
      hV hV_ss hC hC_solid.isPreconnected hCV⟩

/-- `Finset` partition form of `decomp_open_semisolid_sdiff_compact_solid`. -/
theorem exists_finset_decomp_open_semisolid_sdiff [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V C : Set X} (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC : IsCompact C) (hC_solid : IsSolid C) (hCV : C ⊆ V) :
    ∃ U : Finset (Set X), (U : Set (Set X)).PairwiseDisjoint id ∧
      (∀ u ∈ U, IsBoundedOpen u ∧ IsSemisolid u ∧ u.Nonempty) ∧
      Disjoint C (⋃₀ (U : Set (Set X))) ∧ V = C ∪ ⋃₀ (U : Set (Set X)) ∧
      (U : Set (Set X)) = connectedComponentIn (V \ C) '' (V \ C) := by
  obtain ⟨-, hfin, hprops⟩ := decomp_open_semisolid_sdiff_compact_solid hV hV_ss hC hC_solid hCV
  obtain ⟨U, hU_disj, hCU_disj, hVU, hU_eq⟩ :=
    finset_partition_of_finite_components hV.isOpen hC.isClosed hCV hfin
  exact ⟨U, hU_disj, fun u hu ↦ hprops u (hU_eq ▸ hu), hCU_disj, hVU, hU_eq⟩

end DecompCompactSolid

/-! ### Finiteness of open connected pieces and solid partitions -/

section Finiteness

variable {X : Type*} [TopologicalSpace X]

private lemma finite_nonempty_open_pieces_aux [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X] :
    ∀ (n : ℕ) {ι κ : Type*} [Fintype ι], Fintype.card ι = n →
      ∀ {V : Set X} {C : ι → Set X} {U : κ → Set X},
      IsBoundedOpen V → IsSemisolid V →
      Pairwise (Disjoint on C) → Pairwise (Disjoint on U) →
      (∀ i k, Disjoint (C i) (U k)) →
      (∀ i, IsCompact (C i) ∧ IsSolid (C i)) →
      (∀ k, IsBoundedOpen (U k) ∧ IsPreconnected (U k)) →
      (⋃ i, C i) ∪ (⋃ k, U k) = V →
      Finite {k | (U k).Nonempty} ∧ ∀ k, IsSemisolid (U k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι κ _ hn V C U hV hV_ss hC_disj hU_disj hCU_disj hC hU hcov
    classical
    have hfin_nonempty : Finite {k | (U k).Nonempty} := by
      cases n with
      | zero =>
        have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
        have hV_eq : ⋃ k, U k = V := by simpa using hcov
        have : Subsingleton {k | (U k).Nonempty} :=
          ⟨fun ⟨k₁, ⟨x₁, hx₁⟩⟩ ⟨k₂, ⟨x₂, hx₂⟩⟩ ↦ Subtype.ext <| by_contra fun hne ↦
            disjoint_left.mp (hU_disj hne)
              (hV_ss.isPreconnected.subset_of_subset_iUnion (fun k ↦ (hU k).1.isOpen) hU_disj
                (by rw [hV_eq]) ⟨x₁, hV_eq ▸ mem_iUnion.mpr ⟨k₁, hx₁⟩, hx₁⟩
                (hV_eq ▸ mem_iUnion.mpr ⟨k₂, hx₂⟩)) hx₂⟩
        infer_instance
      | succ m =>
        obtain ⟨i₀⟩ : Nonempty ι := Fintype.card_pos_iff.mp (hn ▸ Nat.succ_pos m)
        have hCi₀_V : C i₀ ⊆ V := (subset_iUnion C i₀).trans (subset_union_left.trans hcov.le)
        obtain ⟨𝒱, h𝒱_disj, h𝒱_props, hC𝒱_disj, hV_eq, -⟩ :=
          exists_finset_decomp_open_semisolid_sdiff hV hV_ss (hC i₀).1 (hC i₀).2 hCi₀_V
        have hsdiff_eq : V \ C i₀ = ⋃₀ (𝒱 : Set (Set X)) := by
          rw [hV_eq, union_sdiff_left, hC𝒱_disj.symm.sdiff_eq_left]
        have hpiece_in : ∀ {S : Set X}, IsPreconnected S → S.Nonempty → S ⊆ V \ C i₀ →
            ∃ v ∈ 𝒱, S ⊆ v := fun {S} hS_pre ⟨x, hxS⟩ hS_sub ↦ by
          obtain ⟨v, hv, hxv⟩ := mem_sUnion.mp (hsdiff_eq ▸ hS_sub hxS)
          exact ⟨v, hv, subset_of_isPreconnected_of_subset_sUnion hS_pre
            (fun v hv ↦ (h𝒱_props v hv).1.isOpen) h𝒱_disj
            (hsdiff_eq ▸ hS_sub) hv ⟨x, hxS, hxv⟩⟩
        have (v : ↥𝒱) : Finite {k : κ // (U k).Nonempty ∧ U k ⊆ v.1} := by
          let ι_v := {i : ι // i ≠ i₀ ∧ C i ⊆ v.1}
          let κ_v := {k : κ // (U k).Nonempty ∧ U k ⊆ v.1}
          have hcard_lt : Fintype.card ι_v < m + 1 := by
            have hle : Fintype.card ι_v ≤ Fintype.card {i : ι // i ≠ i₀} :=
              Fintype.card_le_of_injective (fun i : ι_v ↦ (⟨i.1, i.2.1⟩ : {i : ι // i ≠ i₀}))
                fun _ _ h ↦ Subtype.ext (by injection h)
            have hcard_ne : Fintype.card {i : ι // i ≠ i₀} = m := by
              have hcompl := Fintype.card_subtype_compl (fun i : ι ↦ i = i₀)
              rw [Fintype.card_subtype_eq i₀, hn] at hcompl
              exact hcompl.trans (by omega)
            exact lt_of_le_of_lt hle (hcard_ne ▸ Nat.lt_succ_self m)
          have hcov_v : (⋃ i : ι_v, C i.1) ∪ (⋃ k : κ_v, U k.1) = v.1 := by
            refine Subset.antisymm (union_subset (iUnion_subset fun i ↦ i.2.2)
              (iUnion_subset fun k ↦ k.2.2)) fun x hxv ↦ ?_
            have hxV : x ∈ V := hV_eq ▸ Or.inr (mem_sUnion_of_mem hxv v.2)
            have hxCi₀ : x ∉ C i₀ := disjoint_right.mp hC𝒱_disj (mem_sUnion_of_mem hxv v.2)
            rcases hcov ▸ hxV with ⟨_, ⟨i, rfl⟩, hxi⟩ | ⟨_, ⟨k, rfl⟩, hxk⟩
            · have hine : i ≠ i₀ := fun heq ↦ hxCi₀ (heq ▸ hxi)
              obtain ⟨v', hv', hCiv'⟩ := hpiece_in (hC i).2.isPreconnected ⟨x, hxi⟩ fun y hy ↦
                ⟨hcov ▸ Or.inl (mem_iUnion.mpr ⟨i, hy⟩), disjoint_left.mp (hC_disj hine) hy⟩
              have hv_eq : v' = v.1 := by_contra fun hne ↦
                disjoint_left.mp (h𝒱_disj hv' v.2 hne) (hCiv' hxi) hxv
              exact Or.inl (mem_iUnion.mpr ⟨⟨i, hine, hv_eq ▸ hCiv'⟩, hxi⟩)
            · obtain ⟨v', hv', hUkv'⟩ := hpiece_in (hU k).2 ⟨x, hxk⟩ fun y hy ↦
                ⟨hcov ▸ Or.inr (mem_iUnion.mpr ⟨k, hy⟩), disjoint_right.mp (hCU_disj i₀ k) hy⟩
              have hv_eq : v' = v.1 := by_contra fun hne ↦
                disjoint_left.mp (h𝒱_disj hv' v.2 hne) (hUkv' hxk) hxv
              exact Or.inr (mem_iUnion.mpr ⟨⟨k, ⟨x, hxk⟩, hv_eq ▸ hUkv'⟩, hxk⟩)
          have hih := (ih (Fintype.card ι_v) hcard_lt rfl (h𝒱_props v.1 v.2).1
            (h𝒱_props v.1 v.2).2.1 (fun (a b : ι_v) h ↦ hC_disj (Subtype.coe_injective.ne h))
            (fun (a b : κ_v) h ↦ hU_disj (Subtype.coe_injective.ne h))
            (fun (i : ι_v) (k : κ_v) ↦ hCU_disj i.1 k.1)
            (fun (i : ι_v) ↦ hC i.1) (fun (k : κ_v) ↦ hU k.1) hcov_v).1
          exact @Finite.of_injective _ {k' : κ_v | (U k'.1).Nonempty} hih
            (fun k' ↦ ⟨k', k'.2.1⟩) fun _ _ h ↦ by simpa using h
        refine Finite.of_surjective
          (f := fun p : Σ v : ↥𝒱, {k : κ // (U k).Nonempty ∧ U k ⊆ v.1} ↦
            (⟨p.2.1, p.2.2.1⟩ : {k | (U k).Nonempty})) fun ⟨k, hkne⟩ ↦ ?_
        obtain ⟨v, hv, hUkv⟩ := hpiece_in (hU k).2 hkne fun y hy ↦
          ⟨hcov ▸ Or.inr (mem_iUnion.mpr ⟨k, hy⟩), disjoint_right.mp (hCU_disj i₀ k) hy⟩
        exact ⟨⟨⟨v, hv⟩, ⟨k, hkne, hUkv⟩⟩, rfl⟩
    refine ⟨hfin_nonempty, fun k ↦ ?_⟩
    by_cases hkne : (U k).Nonempty
    · refine ⟨(hU k).2, ?_⟩
      let S_rem : Set (Set X) := complComponents V ∪ range C ∪
        (fun p : {k' : κ | (U k').Nonempty} ↦ U p.1) '' {p | p.1 ≠ k}
      have hS_fin : S_rem.Finite :=
        (hV_ss.finite_complComponents.union (finite_range C)).union
          (Set.Finite.image _ (finite_univ.subset (subset_univ _)))
      have hUc_eq : (U k)ᶜ = ⋃₀ S_rem := by
        ext x; constructor
        · intro hxU
          by_cases hxV : x ∈ V
          · rcases hcov ▸ hxV with ⟨_, ⟨i, rfl⟩, hxi⟩ | ⟨_, ⟨k', rfl⟩, hxk'⟩
            · exact mem_sUnion_of_mem hxi (Or.inl (Or.inr ⟨i, rfl⟩))
            · exact mem_sUnion_of_mem hxk'
                (Or.inr ⟨⟨k', ⟨x, hxk'⟩⟩, fun heq ↦ hxU (heq ▸ hxk'), rfl⟩)
          · have hxVc : x ∈ Vᶜ := hxV
            rw [← sUnion_complComponents V] at hxVc
            obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp hxVc
            exact mem_sUnion_of_mem hxB (Or.inl (Or.inl hB))
        · rintro ⟨B, (hBV | ⟨i, rfl⟩) | ⟨p, hpne, rfl⟩, hxB⟩ hxU
          · exact subset_compl_of_mem_complComponents hBV hxB
              (hcov ▸ Or.inr (mem_iUnion.mpr ⟨k, hxU⟩))
          · exact disjoint_left.mp (hCU_disj i k) hxB hxU
          · exact disjoint_left.mp (hU_disj hpne) hxB hxU
      refine finite_connectedComponents_of_finite_sUnion_preconnected hS_fin (fun B hB ↦ ?_) hUc_eq
      rcases hB with (hBV | ⟨i, rfl⟩) | ⟨p, -, rfl⟩
      · exact isPreconnected_of_mem_complComponents hBV
      · exact (hC i).2.isPreconnected
      · exact (hU p.1).2
    · exact not_nonempty_iff_eq_empty.mp hkne ▸ isSemisolid_empty

/-- Empty-eliminating finiteness of open connected pieces: if a bounded open semisolid set $V$
is partitioned by finitely many pairwise disjoint compact solid sets $C_i$ and an arbitrary
pairwise disjoint family of bounded open preconnected sets $U_k$, then only finitely many $U_k$
are nonempty, and every $U_k$ is semisolid. -/
theorem finite_nonempty_open_pieces_of_partition [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {ι κ : Type*} [Finite ι]
    {V : Set X} {C : ι → Set X} {U : κ → Set X}
    (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC_disj : Pairwise (Disjoint on C)) (hU_disj : Pairwise (Disjoint on U))
    (hCU_disj : ∀ i k, Disjoint (C i) (U k))
    (hC : ∀ i, IsCompact (C i) ∧ IsSolid (C i))
    (hU : ∀ k, IsBoundedOpen (U k) ∧ IsPreconnected (U k))
    (hcov : (⋃ i, C i) ∪ (⋃ k, U k) = V) :
    Finite {k | (U k).Nonempty} ∧ ∀ k, IsSemisolid (U k) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  exact finite_nonempty_open_pieces_aux (Fintype.card ι) rfl hV hV_ss
    hC_disj hU_disj hCU_disj hC hU hcov

/-- Finiteness of open connected pieces: if a bounded open semisolid set $V$ is partitioned by
finitely many pairwise disjoint compact solid sets $C_i$ and a pairwise disjoint family of nonempty
bounded open preconnected sets $U_k$, then the index type $\kappa$ is finite and every $U_k$ is
semisolid. -/
theorem finite_open_pieces_of_partition [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {ι κ : Type*} [Finite ι]
    {V : Set X} {C : ι → Set X} {U : κ → Set X}
    (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC_disj : Pairwise (Disjoint on C)) (hU_disj : Pairwise (Disjoint on U))
    (hCU_disj : ∀ i k, Disjoint (C i) (U k))
    (hC : ∀ i, IsCompact (C i) ∧ IsSolid (C i))
    (hU : ∀ k, IsBoundedOpen (U k) ∧ IsPreconnected (U k) ∧ (U k).Nonempty)
    (hcov : (⋃ i, C i) ∪ (⋃ k, U k) = V) :
    Finite κ ∧ ∀ k, IsSemisolid (U k) := by
  obtain ⟨hfin, hss⟩ := finite_nonempty_open_pieces_of_partition hV hV_ss
    hC_disj hU_disj hCU_disj hC (fun k ↦ ⟨(hU k).1, (hU k).2.1⟩) hcov
  have heq : {k | (U k).Nonempty} = univ := eq_univ_iff_forall.mpr fun k ↦ (hU k).2.2
  rw [heq] at hfin
  exact ⟨Finite.of_equiv _ (Equiv.Set.univ κ), hss⟩

/-- `Finset`/`Set` version of `finite_open_pieces_of_partition`. -/
theorem finite_open_pieces_of_finset_partition [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {V : Set X}
    {C : Finset (Set X)} {U : Set (Set X)}
    (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC_disj : (C : Set (Set X)).PairwiseDisjoint id) (hU_disj : U.PairwiseDisjoint id)
    (hCU_disj : Disjoint (⋃₀ (C : Set (Set X))) (⋃₀ U))
    (hC : ∀ c ∈ C, IsCompact c ∧ IsSolid c)
    (hU : ∀ u ∈ U, IsBoundedOpen u ∧ IsPreconnected u)
    (hcov : ⋃₀ (C : Set (Set X)) ∪ ⋃₀ U = V) :
    U.Finite ∧ ∀ u ∈ U, IsSemisolid u := by
  have hcov' : (⋃ c : ↥C, c.1) ∪ (⋃ u : ↥U, u.1) = V := by
    rw [← hcov]; ext x
    simp only [mem_union, mem_iUnion, mem_sUnion, SetLike.mem_coe, Subtype.exists, exists_prop]
  obtain ⟨hfin, hss⟩ := finite_nonempty_open_pieces_of_partition hV hV_ss
    (fun (a b : ↥C) hab ↦ hC_disj a.2 b.2 (Subtype.coe_injective.ne hab))
    (fun (a b : ↥U) hab ↦ hU_disj a.2 b.2 (Subtype.coe_injective.ne hab))
    (fun (c : ↥C) (u : ↥U) ↦ hCU_disj.mono (subset_sUnion_of_mem c.2) (subset_sUnion_of_mem u.2))
    (fun (c : ↥C) ↦ hC c.1 c.2) (fun (u : ↥U) ↦ hU u.1 u.2) hcov'
  have hU_ne_fin : {u ∈ U | u.Nonempty}.Finite := by
    have himg : Subtype.val '' {u : ↥U | u.1.Nonempty} = {u ∈ U | u.Nonempty} := by
      ext u; simp only [mem_image, Set.mem_ofPred_eq, Subtype.exists]
      exact ⟨fun ⟨v, hv, hvne, hvu⟩ ↦ hvu ▸ ⟨hv, hvne⟩, fun ⟨hu, hune⟩ ↦ ⟨u, hu, hune, rfl⟩⟩
    exact himg ▸ Set.Finite.image _ (Set.finite_coe_iff.mp hfin)
  exact ⟨(hU_ne_fin.insert ∅).subset fun u hu ↦
    u.eq_empty_or_nonempty.elim Or.inl fun hune ↦ Or.inr ⟨hu, hune⟩, fun u hu ↦ hss ⟨u, hu⟩⟩

/-- Finiteness of solid partitions with finitely many compact pieces: if a bounded open or compact
solid set $A$ is partitioned into pairwise disjoint nonempty bounded open or compact solid pieces
$F_i$ such that only finitely many $F_i$ are compact, then the index type is finite. -/
theorem finite_of_solid_partition_finite_compact [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] {ι : Type*}
    {A : Set X} {F : ι → Set X}
    (hA : IsBoundedOpenOrCompact A) (hA_solid : IsSolid A)
    (hF_disj : Pairwise (Disjoint on F)) (hF_ne : ∀ i, (F i).Nonempty)
    (hF : ∀ i, IsBoundedOpenOrCompact (F i) ∧ IsSolid (F i))
    (hF_fin : {i | IsCompact (F i)}.Finite) (hcov : ⋃ i, F i = A) :
    Finite ι := by
  classical
  let IK := {i : ι | IsCompact (F i)}
  let IO := {i : ι | ¬ IsCompact (F i)}
  have : Finite ↥IK := hF_fin.to_subtype
  have hIO_bo : ∀ k : ↥IO, IsBoundedOpen (F k.1) ∧ IsPreconnected (F k.1) ∧ (F k.1).Nonempty :=
    fun k ↦ ⟨(isBoundedOpenOrCompact_iff.mp (hF k.1).1).resolve_right k.2,
      (hF k.1).2.isPreconnected, hF_ne k.1⟩
  have hF_cov : (⋃ i : ↥IK, F i.1) ∪ (⋃ k : ↥IO, F k.1) = A := by
    rw [← hcov]; ext x; simp only [mem_union, mem_iUnion]
    exact ⟨fun | .inl ⟨i, hxi⟩ => ⟨i.1, hxi⟩ | .inr ⟨k, hxk⟩ => ⟨k.1, hxk⟩,
      fun ⟨i, hxi⟩ ↦ (em (IsCompact (F i))).elim (fun h ↦ Or.inl ⟨⟨i, h⟩, hxi⟩)
        fun h ↦ Or.inr ⟨⟨i, h⟩, hxi⟩⟩
  have hIO_fin : IO.Finite := Set.finite_coe_iff.mpr <| by
    rcases isBoundedOpenOrCompact_iff.mp hA with hA_bo | hA_comp
    · exact (finite_open_pieces_of_partition hA_bo (hA_solid.isSemisolid hA)
        (fun (a b : ↥IK) hab ↦ hF_disj (Subtype.coe_injective.ne hab))
        (fun (a b : ↥IO) hab ↦ hF_disj (Subtype.coe_injective.ne hab))
        (fun (i : ↥IK) (k : ↥IO) ↦ hF_disj (fun h ↦ k.2 (h ▸ i.2)))
        (fun (i : ↥IK) ↦ ⟨i.2, (hF i.1).2⟩) hIO_bo hF_cov).1
    · obtain ⟨V, hV_bo, hV_solid, hAV⟩ : ∃ V, IsBoundedOpen V ∧ IsSolid V ∧ A ⊆ V := by
        by_cases hc : CompactSpace X
        · exact ⟨univ, ⟨isOpen_univ, isCompact_univ.isRelCompact⟩, isSolid_univ, subset_univ A⟩
        · have : NoncompactSpace X := not_compactSpace_iff.mp hc
          obtain ⟨V, hV_bo, hV_solid, hAV, -⟩ :=
            exists_isBoundedOpen_isSolid_closure_subset hA_comp hA_solid isOpen_univ (subset_univ A)
          exact ⟨V, hV_bo, hV_solid, hAV⟩
      obtain ⟨𝒱, h𝒱_disj, h𝒱_props, hA𝒱_disj, hVA, -⟩ :=
        exists_finset_decomp_open_semisolid_sdiff hV_bo
          (hV_solid.isSemisolid hV_bo.isBoundedOpenOrCompact) hA_comp hA_solid hAV
      let U : ↥IO ⊕ ↥𝒱 → Set X := Sum.elim (fun k ↦ F k.1) (fun v ↦ v.1)
      have hU_disj : Pairwise (Disjoint on U) := by
        rintro (k₁ | v₁) (k₂ | v₂) hne
        · exact hF_disj (Subtype.coe_injective.ne fun h ↦ hne (congrArg Sum.inl h))
        · exact hA𝒱_disj.mono ((subset_iUnion F k₁.1).trans hcov.le) (subset_sUnion_of_mem v₂.2)
        · exact (hA𝒱_disj.mono ((subset_iUnion F k₂.1).trans hcov.le)
            (subset_sUnion_of_mem v₁.2)).symm
        · exact h𝒱_disj v₁.2 v₂.2 (Subtype.coe_injective.ne fun h ↦ hne (congrArg Sum.inr h))
      have hCU_disj : ∀ (i : ↥IK) (u : ↥IO ⊕ ↥𝒱), Disjoint (F i.1) (U u) := by
        rintro i (k | v)
        · exact hF_disj fun h ↦ k.2 (h ▸ i.2)
        · exact hA𝒱_disj.mono ((subset_iUnion F i.1).trans hcov.le) (subset_sUnion_of_mem v.2)
      have hU_props : ∀ u, IsBoundedOpen (U u) ∧ IsPreconnected (U u) ∧ (U u).Nonempty := by
        rintro (k | v)
        · exact hIO_bo k
        · exact ⟨(h𝒱_props v.1 v.2).1, (h𝒱_props v.1 v.2).2.1.isPreconnected,
            (h𝒱_props v.1 v.2).2.2⟩
      have hcov_V : (⋃ i : ↥IK, F i.1) ∪ (⋃ u : ↥IO ⊕ ↥𝒱, U u) = V := by
        rw [hVA, ← hF_cov]; ext x
        simp only [mem_union, mem_iUnion, mem_sUnion, SetLike.mem_coe, Subtype.exists, Sum.exists,
          U, Sum.elim_inl, Sum.elim_inr]
        constructor
        · rintro (h | h | ⟨b, hb, hxb⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr ⟨b, hb, hxb⟩
        · rintro ((h | h) | ⟨b, hb, hxb⟩)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr ⟨b, hb, hxb⟩)
      have hsum_fin := (finite_open_pieces_of_partition hV_bo
        (hV_solid.isSemisolid hV_bo.isBoundedOpenOrCompact)
        (fun (a b : ↥IK) hab ↦ hF_disj (Subtype.coe_injective.ne hab))
        hU_disj hCU_disj (fun (i : ↥IK) ↦ ⟨i.2, (hF i.1).2⟩) hU_props hcov_V).1
      exact @Finite.of_injective ↥IO (↥IO ⊕ ↥𝒱) hsum_fin Sum.inl Sum.inl_injective
  have huniv : IK ∪ IO = univ := eq_univ_of_forall fun i ↦ em (IsCompact (F i))
  exact Set.finite_univ_iff.mp (huniv ▸ hF_fin.union hIO_fin)

end Finiteness

/-! ### Decomposition of open solid minus compact connected and semisolid minus finite compact -/

section DecompCompactConnected

variable {X : Type*} [TopologicalSpace X]

/-- Componentwise decomposition of a bounded open solid set $U$ minus a compact preconnected
subset $C \subseteq U$ in a noncompact space: every connected component of $U \setminus C$ is
nonempty, bounded open, and semisolid, and every component other than $U \setminus \widetilde{C}$
is solid (in particular, all components are solid when $U \setminus \widetilde{C}$ is
disconnected). -/
theorem decomp_open_solid_sdiff_compact_preconnected_components [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {U C : Set X}
    (hU : IsBoundedOpen U) (hU_solid : IsSolid U)
    (hC : IsCompact C) (hC_pre : IsPreconnected C) (hCU : C ⊆ U) :
    (∀ V ∈ connectedComponentIn (U \ C) '' (U \ C),
        IsBoundedOpen V ∧ IsSemisolid V ∧ V.Nonempty) ∧
      (∀ V ∈ connectedComponentIn (U \ C) '' (U \ C), V ≠ U \ solidHull C → IsSolid V) ∧
      (¬ IsPreconnected (U \ solidHull C) →
        ∀ V ∈ connectedComponentIn (U \ C) '' (U \ C), IsSolid V) := by
  have hHC_comp : IsCompact (solidHull C) := isCompact_solidHull_of_isCompact hC
  have hHC_solid : IsSolid (solidHull C) :=
    isSolid_solidHull (isOpenOrClosed_of_isClosed hC.isClosed) hC_pre
  have hHC_U : solidHull C ⊆ U := (solidHull_mono hCU).trans hU_solid.solidHull_eq.le
  have hUC_split : ∀ x ∈ U \ C,
      (x ∈ solidHull C ∧ ∃ B ∈ boundedComplComponents C,
        connectedComponentIn (U \ C) x = B) ∨
      (x ∈ U \ solidHull C ∧
        connectedComponentIn (U \ C) x = connectedComponentIn (U \ solidHull C) x) := by
    intro x hx
    by_cases hxH : x ∈ solidHull C
    · obtain ⟨B, hB, hxB⟩ := mem_sUnion.mp ((solidHull_sdiff_self C).le ⟨hxH, hx.2⟩)
      have hB_sub : B ⊆ U \ C := fun y hyB ↦
        ⟨hHC_U (solidHull_eq_union_sUnion_boundedComplComponents C ▸
          Or.inr (mem_sUnion_of_mem hyB hB)), subset_compl_of_mem_complComponents hB.1 hyB⟩
      have heq_B : B = connectedComponentIn Cᶜ x := by
        rcases mem_complComponents_iff.mp hB.1 with ⟨_, -, rfl⟩; exact connectedComponentIn_eq hxB
      exact Or.inl ⟨hxH, B, hB, Subset.antisymm (heq_B ▸
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) fun _ hy ↦ (connectedComponentIn_subset _ _ hy).2)
        ((isPreconnected_of_mem_complComponents hB.1).subset_connectedComponentIn hxB hB_sub)⟩
    · have hcomp_sub : connectedComponentIn (U \ C) x ⊆ U \ solidHull C := fun y hy ↦
        ⟨(connectedComponentIn_subset _ _ hy).1, fun hyH ↦ hxH <|
          (mem_solidHull_iff_of_mem_connectedComponentIn <|
            isPreconnected_connectedComponentIn.subset_connectedComponentIn hy
              (fun _ hz ↦ (connectedComponentIn_subset _ _ hz).2)
              (mem_connectedComponentIn hx)).mpr hyH⟩
      exact Or.inr ⟨⟨hx.1, hxH⟩, Subset.antisymm
        (isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hx) hcomp_sub)
        (connectedComponentIn_mono x (sdiff_subset_sdiff_right subset_solidHull))⟩
  have hnon_pre_solid : ¬ IsPreconnected (U \ solidHull C) →
      ∀ x ∈ U \ solidHull C, IsSolid (connectedComponentIn (U \ solidHull C) x) := by
    intro hdisc x hx_sdiff
    obtain ⟨-, -, hparts, -, -, -⟩ := decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected
      hU hU_solid hHC_comp hHC_solid hHC_U hdisc
    have hmem : connectedComponentIn (U \ solidHull C) x ∈
        (fun W : Set U ↦ Subtype.val '' W) ''
          complComponents (Subtype.val ⁻¹' solidHull C : Set U) := by
      rw [image_complComponents_subtype_eq U (solidHull C)]
      exact ⟨x, hx_sdiff, rfl⟩
    rcases hmem with ⟨W, hW, hWeq⟩
    exact hWeq ▸ (hparts W hW).2.1
  have hall_solid_except : ∀ V ∈ connectedComponentIn (U \ C) '' (U \ C),
      V ≠ U \ solidHull C → IsSolid V := by
    rintro _ ⟨x, hx, rfl⟩ hne
    rcases hUC_split x hx with ⟨-, B, hB, heq⟩ | ⟨hx_sdiff, heq⟩
    · exact heq ▸ isSolid_of_mem_boundedComplComponents
        (isOpenOrClosed_of_isClosed hC.isClosed) hC_pre hB
    · refine heq ▸ hnon_pre_solid (fun hpre ↦ hne ?_) x hx_sdiff
      exact heq.trans ((connectedComponentIn_subset _ _).antisymm
        (hpre.subset_connectedComponentIn hx_sdiff Subset.rfl))
  refine ⟨?_, hall_solid_except, fun hdisc V hV ↦ hall_solid_except V hV fun hVeq ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases hUC_split x hx with ⟨-, B, hB, heq⟩ | ⟨hx_sdiff, heq⟩
    · rw [heq]
      have hB_bo := isBoundedOpen_of_mem_boundedComplComponents_of_isClosed hC.isClosed hB
      exact ⟨hB_bo,
        (isSolid_of_mem_boundedComplComponents (isOpenOrClosed_of_isClosed hC.isClosed) hC_pre
        hB).isSemisolid hB_bo.isBoundedOpenOrCompact, nonempty_of_mem_complComponents hB.1⟩
    · rw [heq]
      by_cases hpre : IsPreconnected (U \ solidHull C)
      · rw [(connectedComponentIn_subset _ _).antisymm
          (hpre.subset_connectedComponentIn hx_sdiff Subset.rfl)]
        have hbo_ss := isBoundedOpen_and_isSemisolid_sdiff_of_isPreconnected
          hU hU_solid hHC_comp hHC_solid hHC_U hpre
        exact ⟨hbo_ss.1, hbo_ss.2.1, ⟨x, hx_sdiff⟩⟩
      · have hbo : IsBoundedOpen (connectedComponentIn (U \ solidHull C) x) :=
          ⟨(hU.isOpen.sdiff hHC_comp.isClosed).connectedComponentIn,
            hU.isRelCompact.mono ((connectedComponentIn_subset _ _).trans sdiff_subset)⟩
        exact ⟨hbo, (hnon_pre_solid hpre x hx_sdiff).isSemisolid hbo.isBoundedOpenOrCompact,
          ⟨x, mem_connectedComponentIn hx_sdiff⟩⟩
  · rcases hV with ⟨x, -, rfl⟩
    exact hdisc (hVeq ▸ isPreconnected_connectedComponentIn)

/-- Decomposition of a bounded open solid set $U$ minus a compact preconnected subset $C \subseteq
U$ when $U \setminus \widetilde{C}$ is disconnected: $U$ is partitioned into $C$ and a family of
pairwise disjoint nonempty bounded open solid sets. -/
theorem exists_decomp_open_solid_sdiff_of_not_isPreconnected_sdiff_solidHull [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {U C : Set X}
    (hU : IsBoundedOpen U) (hU_solid : IsSolid U)
    (hC : IsCompact C) (hC_pre : IsPreconnected C) (hCU : C ⊆ U)
    (hdisc : ¬ IsPreconnected (U \ solidHull C)) :
    ∃ 𝒱 : Set (Set X), 𝒱.PairwiseDisjoint id ∧
      (∀ V ∈ 𝒱, IsBoundedOpen V ∧ IsSolid V ∧ V.Nonempty) ∧
      Disjoint C (⋃₀ 𝒱) ∧ U = C ∪ ⋃₀ 𝒱 := by
  have hcomp := decomp_open_solid_sdiff_compact_preconnected_components hU hU_solid hC hC_pre hCU
  refine ⟨connectedComponentIn (U \ C) '' (U \ C),
    (isOpen_components_pairwiseDisjoint (hU.isOpen.sdiff hC.isClosed)).2,
    fun V hV ↦ ⟨(hcomp.1 V hV).1, hcomp.2.2 hdisc V hV, (hcomp.1 V hV).2.2⟩, ?_, ?_⟩
  · rw [sUnion_connectedComponentIn_image]; exact disjoint_sdiff_self_right
  · rw [sUnion_connectedComponentIn_image, union_sdiff_cancel hCU]

/-- Decomposition of a bounded open solid set $U$ minus a compact preconnected subset $C \subseteq
U$ when $U \setminus \widetilde{C}$ is connected: $U$ is partitioned into $C$, a family of
pairwise disjoint nonempty bounded open solid sets, and $W = U \setminus \widetilde{C}$ (which
is bounded open and semisolid). -/
theorem exists_decomp_open_solid_sdiff_of_isPreconnected_sdiff_solidHull [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    [NoncompactSpace X] {U C : Set X}
    (hU : IsBoundedOpen U) (hU_solid : IsSolid U)
    (hC : IsCompact C) (hC_pre : IsPreconnected C) (hCU : C ⊆ U)
    (hpre : IsPreconnected (U \ solidHull C)) :
    ∃ (𝒱 : Set (Set X)) (W : Set X), 𝒱.PairwiseDisjoint id ∧
      (∀ V ∈ 𝒱, IsBoundedOpen V ∧ IsSolid V ∧ V.Nonempty) ∧
      IsBoundedOpen W ∧ IsSemisolid W ∧
      Disjoint C (⋃₀ 𝒱) ∧ Disjoint C W ∧ Disjoint (⋃₀ 𝒱) W ∧
      U = C ∪ ⋃₀ 𝒱 ∪ W := by
  have hHC_comp : IsCompact (solidHull C) := isCompact_solidHull_of_isCompact hC
  have hHC_solid : IsSolid (solidHull C) :=
    isSolid_solidHull (isOpenOrClosed_of_isClosed hC.isClosed) hC_pre
  have hHC_U : solidHull C ⊆ U := (solidHull_mono hCU).trans hU_solid.solidHull_eq.le
  obtain ⟨hW_bo, hW_ss, -, -⟩ := isBoundedOpen_and_isSemisolid_sdiff_of_isPreconnected
    hU hU_solid hHC_comp hHC_solid hHC_U hpre
  have hsU_eq : ⋃₀ boundedComplComponents C = solidHull C \ C := (solidHull_sdiff_self C).symm
  refine ⟨boundedComplComponents C, U \ solidHull C,
    (pairwiseDisjoint_complComponents C).subset fun _ h ↦ h.1, fun B hB ↦
      ⟨isBoundedOpen_of_mem_boundedComplComponents_of_isClosed hC.isClosed hB,
        isSolid_of_mem_boundedComplComponents (isOpenOrClosed_of_isClosed hC.isClosed) hC_pre hB,
        nonempty_of_mem_complComponents hB.1⟩,
    hW_bo, hW_ss, disjoint_self_sUnion_boundedComplComponents C,
    disjoint_left.mpr fun _ hxC hxW ↦ hxW.2 (subset_solidHull hxC),
    hsU_eq ▸ disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.1,
    by rw [hsU_eq, union_sdiff_cancel subset_solidHull, union_sdiff_cancel hHC_U]⟩

private lemma decomp_open_semisolid_sdiff_single_compact [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {W a : Set X} (hW : IsBoundedOpen W) (hW_ss : IsSemisolid W)
    (ha : IsCompact a) (ha_pre : IsPreconnected a) (haW : a ⊆ W) :
    (∀ U ∈ connectedComponentIn (W \ a) '' (W \ a),
        IsBoundedOpen U ∧ IsSemisolid U ∧ U.Nonempty) ∧
      {U ∈ connectedComponentIn (W \ a) '' (W \ a) | ¬ IsSolid U}.Finite := by
  refine ⟨sdiff_single_compact_preconnected_components_semisolid hW hW_ss ha ha_pre haW, ?_⟩
  rcases a.eq_empty_or_nonempty with rfl | hane
  · simp only [sdiff_empty]
    refine (finite_singleton W).subset ?_
    rintro _ ⟨⟨w, hw, rfl⟩, -⟩
    exact (connectedComponentIn_subset W w).antisymm
      (hW_ss.isPreconnected.subset_connectedComponentIn hw Subset.rfl)
  have hWne : W.Nonempty := hane.mono haW
  by_cases hW_univ : W = univ
  · have : CompactSpace X := compactSpace_of_isBoundedOpen_univ hW hW_univ
    have hWa : W \ a = aᶜ := by rw [hW_univ, compl_eq_univ_sdiff]
    have hemp : {U ∈ connectedComponentIn (W \ a) '' (W \ a) | ¬ IsSolid U} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨⟨x, hx, heq⟩, hns⟩ ↦ hns <| by
        subst heq; rw [hWa] at hx ⊢
        exact isSolid_iff_of_compactSpace.mpr ⟨isPreconnected_connectedComponentIn,
          isPreconnected_compl_of_mem_complComponents (isOpenOrClosed_of_isClosed ha.isClosed)
            ha_pre ⟨x, hx, rfl⟩⟩
    exact hemp ▸ finite_empty
  · have : PreconnectedSpace ↥W := isPreconnected_iff_preconnectedSpace.mp hW_ss.isPreconnected
    have : LocallyConnectedSpace ↥W := hW.isOpen.locallyConnectedSpace
    have : LocallyCompactSpace ↥W := hW.isOpen.locallyCompactSpace
    have : NoncompactSpace ↥W := noncompactSpace_subtype_of_ne_univ hW hWne hW_univ
    let a_W : Set W := Subtype.val ⁻¹' a
    have haW_comp : IsCompact a_W := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr haW]
      exact ha
    refine ((finite_unboundedComplComponents
      (isBoundedOpenOrCompact_of_isCompact haW_comp)).image
      (fun U : Set W ↦ Subtype.val '' U)).subset ?_
    rintro U ⟨⟨x, hx, rfl⟩, hnot_solid⟩
    have hmem : connectedComponentIn (W \ a) x ∈
        (fun U : Set W ↦ Subtype.val '' U) '' complComponents a_W := by
      rw [image_complComponents_subtype_eq W a]; exact ⟨x, hx, rfl⟩
    rcases hmem with ⟨B, hB, hBeq⟩
    refine ⟨B, ⟨hB, fun hB_rc ↦ hnot_solid ?_⟩, hBeq⟩
    have hB_bo_amb := sdiff_single_compact_preconnected_components_semisolid
      hW hW_ss ha ha_pre haW (connectedComponentIn (W \ a) x) ⟨x, hx, rfl⟩
    have hU_cl : closure (connectedComponentIn (W \ a) x) ⊆ W :=
      hBeq ▸ ((isRelCompact_subtype_iff (Subtype.coe_image_subset W B)).mp
        (by rwa [Subtype.val_injective.preimage_image B])).2
    have hU_fr : frontier (connectedComponentIn (W \ a) x) ⊆ a := fun y hy ↦
      by_contra fun hya ↦ TauCeti.frontier_connectedComponentIn_subset_compl
        (hW.isOpen.sdiff ha.isClosed) x hy ⟨hU_cl hy.1, hya⟩
    obtain ⟨k₀, hk₀⟩ := hane
    have ha_compl : a ⊆ (connectedComponentIn (W \ a) x)ᶜ := fun y hya hyU ↦
      (connectedComponentIn_subset (W \ a) x hyU).2 hya
    let D₀ := connectedComponentIn (connectedComponentIn (W \ a) x)ᶜ k₀
    have hUc_eq : (connectedComponentIn (W \ a) x)ᶜ = D₀ :=
      Subset.antisymm (fun y hy ↦ by
        obtain ⟨p, hp_cl, hp_D⟩ := closure_inter_nonempty_of_mem_complComponents_of_isOpen
          hB_bo_amb.2.2 hB_bo_amb.1.isOpen ⟨y, hy, rfl⟩
        have hp_fr : p ∈ frontier (connectedComponentIn (W \ a) x) :=
          ⟨hp_cl, fun hp_int ↦ connectedComponentIn_subset _ _ hp_D (interior_subset hp_int)⟩
        have hDD₀ := (connectedComponentIn_eq hp_D).trans
          (connectedComponentIn_eq (ha_pre.subset_connectedComponentIn hk₀ ha_compl
            (hU_fr hp_fr))).symm
        change y ∈ connectedComponentIn (connectedComponentIn (W \ a) x)ᶜ k₀
        exact hDD₀ ▸ mem_connectedComponentIn hy) (connectedComponentIn_subset _ _)
    by_cases hcX : CompactSpace X
    · exact isSolid_iff_of_compactSpace.mpr
        ⟨isPreconnected_connectedComponentIn, hUc_eq ▸ isPreconnected_connectedComponentIn⟩
    · have : NoncompactSpace X := not_compactSpace_iff.mp hcX
      refine isSolid_iff_of_noncompactSpace.mpr ⟨isPreconnected_connectedComponentIn,
        fun y hy hrc ↦ ?_⟩
      have hyD₀ : y ∈ D₀ := hUc_eq ▸ hy
      have hy_eq : connectedComponentIn (connectedComponentIn (W \ a) x)ᶜ y =
          (connectedComponentIn (W \ a) x)ᶜ :=
        (connectedComponentIn_eq (F := (connectedComponentIn (W \ a) x)ᶜ) hyD₀).symm.trans
          hUc_eq.symm
      have huniv : (univ : Set X) = closure (connectedComponentIn (W \ a) x) ∪
          closure (connectedComponentIn (W \ a) x)ᶜ :=
        Subset.antisymm (fun z _ ↦ (em _).elim (fun h ↦ Or.inl (subset_closure h))
          (fun h ↦ Or.inr (subset_closure h))) (subset_univ _)
      exact noncompact_univ X (huniv ▸ (isRelCompact_iff.mp hB_bo_amb.1.isRelCompact).union
        (isRelCompact_iff.mp (hy_eq ▸ hrc)))

/-- Removing finitely many pairwise disjoint compact preconnected subsets from a bounded open
semisolid subset yields connected components that are all nonempty, bounded open, and semisolid,
and all but finitely many of which are solid. -/
theorem decomp_open_semisolid_sdiff_finset_compact_preconnected [T2Space X]
    [WeaklyLocallyCompactSpace X] [PreconnectedSpace X] [LocallyConnectedSpace X]
    {V : Set X} {C : Finset (Set X)}
    (hV : IsBoundedOpen V) (hV_ss : IsSemisolid V)
    (hC_disj : (C : Set (Set X)).PairwiseDisjoint id)
    (hC : ∀ c ∈ C, IsCompact c ∧ IsPreconnected c)
    (hCV : ⋃₀ (C : Set (Set X)) ⊆ V) :
    (∀ U ∈ connectedComponentIn (V \ ⋃₀ (C : Set (Set X))) '' (V \ ⋃₀ (C : Set (Set X))),
        IsBoundedOpen U ∧ IsSemisolid U ∧ U.Nonempty) ∧
      {U ∈ connectedComponentIn (V \ ⋃₀ (C : Set (Set X))) '' (V \ ⋃₀ (C : Set (Set X))) |
        ¬ IsSolid U}.Finite := by
  classical
  induction C using Finset.strongInduction generalizing V with
  | H C ih =>
    rcases C.eq_empty_or_nonempty with rfl | ⟨c, hcC⟩
    · rw [Finset.coe_empty, sUnion_empty, sdiff_empty]
      rcases V.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
      · simp
      · have himg : connectedComponentIn V '' V = {V} := Subset.antisymm
          (fun _ ⟨x, hx, heq⟩ ↦ heq ▸ (connectedComponentIn_subset V x).antisymm
            (hV_ss.isPreconnected.subset_connectedComponentIn hx Subset.rfl))
          (singleton_subset_iff.mpr ⟨x₀, hx₀, (connectedComponentIn_subset V x₀).antisymm
            (hV_ss.isPreconnected.subset_connectedComponentIn hx₀ Subset.rfl)⟩)
        rw [himg]
        exact ⟨fun U hU ↦ hU ▸ ⟨hV, hV_ss, ⟨x₀, hx₀⟩⟩, (finite_singleton V).subset fun _ h ↦ h.1⟩
    · let C' := C.erase c
      have hC_eq : C = insert c C' := (Finset.insert_erase hcC).symm
      have h1 := decomp_open_semisolid_sdiff_single_compact hV hV_ss (hC c hcC).1 (hC c hcC).2
        ((subset_sUnion_of_mem hcC).trans hCV)
      let S := connectedComponentIn (V \ c) '' (V \ c)
      have hS_open : ∀ W ∈ S, IsOpen W := fun W hW ↦ (h1.1 W hW).1.isOpen
      have hS_disj : S.PairwiseDisjoint id :=
        (isOpen_components_pairwiseDisjoint (hV.isOpen.sdiff (hC c hcC).1.isClosed)).2
      have hC'_sub : ∀ c' ∈ C', c' ⊆ V \ c := fun c' hc' x hx ↦
        ⟨hCV (mem_sUnion_of_mem hx (Finset.mem_of_mem_erase hc')),
          disjoint_left.mp (hC_disj (Finset.mem_of_mem_erase hc') hcC
            (Finset.ne_of_mem_erase hc')) hx⟩
      let S₁ : Set (Set X) := {W ∈ S | (W ∩ ⋃₀ (C' : Set (Set X))).Nonempty}
      have hS₁_fin : S₁.Finite := by
        let P : Set (Set X) := {c' ∈ (C' : Set (Set X)) | c'.Nonempty}
        have : Finite ↥P := (Finset.finite_toSet C' |>.subset fun _ (h : _ ∈ P) ↦ h.1).to_subtype
        refine (Set.finite_univ.image fun c' : ↥P ↦
          connectedComponentIn (V \ c) c'.2.2.some).subset fun W ⟨hWS, ⟨x, hxW, ⟨c', hc', hxc'⟩⟩⟩ ↦
          ?_
        have hc'ne : c'.Nonempty := ⟨x, hxc'⟩
        refine ⟨⟨c', hc', hc'ne⟩, mem_univ _, ?_⟩
        have hsub : c' ⊆ W := subset_of_isPreconnected_of_subset_sUnion
          (hC c' (Finset.mem_of_mem_erase hc')).2 hS_open hS_disj
          ((sUnion_connectedComponentIn_image (V \ c)).symm ▸ hC'_sub c' hc') hWS ⟨x, hxc', hxW⟩
        rcases hWS with ⟨_, -, rfl⟩
        exact (connectedComponentIn_eq (hsub hc'ne.some_mem)).symm
      have hT_split : ∀ U ∈ connectedComponentIn (V \ ⋃₀ (C : Set (Set X))) ''
          (V \ ⋃₀ (C : Set (Set X))),
          U ∈ S \ S₁ ∨ ∃ W ∈ S₁,
            U ∈ connectedComponentIn (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))) ''
              (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))) := by
        rintro _ ⟨x, hx, rfl⟩
        have hx_c : x ∈ V \ c := ⟨hx.1, fun hxc ↦ hx.2 (mem_sUnion_of_mem hxc hcC)⟩
        let W := connectedComponentIn (V \ c) x
        have hWS : W ∈ S := ⟨x, hx_c, rfl⟩
        have hU_sub_W : connectedComponentIn (V \ ⋃₀ (C : Set (Set X))) x ⊆ W :=
          connectedComponentIn_mono x (sdiff_subset_sdiff_right (subset_sUnion_of_mem hcC))
        by_cases hW_mem : W ∈ S₁
        · right
          have hx_in : x ∈ W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X)) :=
            ⟨mem_connectedComponentIn hx_c, fun ⟨a, ha, hxa⟩ ↦
              hx.2 (mem_sUnion_of_mem hxa (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1))⟩
          refine ⟨W, hW_mem, x, hx_in, Subset.antisymm
            (connectedComponentIn_mono x fun y ⟨hyW, hyF⟩ ↦ ?_)
            (isPreconnected_connectedComponentIn.subset_connectedComponentIn
              (mem_connectedComponentIn hx) fun y hy ↦ ⟨hU_sub_W hy, fun ⟨a, ha, hya⟩ ↦
                (connectedComponentIn_subset _ _ hy).2
                  (mem_sUnion_of_mem hya (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1))⟩)⟩
          refine ⟨(connectedComponentIn_subset _ _ hyW).1, fun ⟨a, ha, hya⟩ ↦ ?_⟩
          rcases Finset.mem_insert.mp (hC_eq ▸ ha) with hac | haC'
          · subst hac; exact (connectedComponentIn_subset _ _ hyW).2 hya
          · exact hyF (mem_sUnion_of_mem hya (Finset.mem_filter.mpr ⟨haC',
              subset_of_isPreconnected_of_subset_sUnion
                (hC a (Finset.mem_of_mem_erase haC')).2 hS_open hS_disj
                ((sUnion_connectedComponentIn_image (V \ c)).symm ▸ hC'_sub a haC')
                hWS ⟨y, hya, hyW⟩⟩))
        · left
          have hW_disj : Disjoint W (⋃₀ (C' : Set (Set X))) :=
            disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp fun h ↦ hW_mem ⟨hWS, h⟩)
          have hW_sub : W ⊆ V \ ⋃₀ (C : Set (Set X)) := fun y hy ↦
            ⟨(connectedComponentIn_subset _ _ hy).1, fun ⟨a, ha, hya⟩ ↦
              (Finset.mem_insert.mp (hC_eq ▸ ha)).elim
                (fun hac ↦ by subst hac; exact (connectedComponentIn_subset _ _ hy).2 hya)
                (fun haC' ↦ disjoint_left.mp hW_disj hy (mem_sUnion_of_mem hya haC'))⟩
          exact (hU_sub_W.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn
            (mem_connectedComponentIn hx_c) hW_sub)) ▸ ⟨hWS, hW_mem⟩
      have hih_W : ∀ W ∈ S₁,
          (∀ U ∈ connectedComponentIn
            (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))) ''
              (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))),
              IsBoundedOpen U ∧ IsSemisolid U ∧ U.Nonempty) ∧
          {U ∈ connectedComponentIn
            (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))) ''
              (W \ ⋃₀ ((C'.filter (fun a ↦ a ⊆ W)) : Set (Set X))) | ¬ IsSolid U}.Finite :=
        fun W hWS₁ ↦ ih (C'.filter (fun a ↦ a ⊆ W))
          (lt_of_le_of_lt (Finset.filter_subset _ _) (Finset.erase_ssubset hcC))
          (h1.1 W hWS₁.1).1 (h1.1 W hWS₁.1).2.1
          (hC_disj.subset (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans
            (Finset.erase_subset _ _))))
          (fun a ha ↦ hC a (Finset.mem_of_mem_erase (Finset.mem_filter.mp ha).1))
          (sUnion_subset fun a ha ↦ (Finset.mem_filter.mp ha).2)
      exact ⟨fun U hU ↦ (hT_split U hU).elim (fun h ↦ h1.1 U h.1)
        fun ⟨W, hWS₁, hUW⟩ ↦ (hih_W W hWS₁).1 U hUW,
        (h1.2.union (hS₁_fin.biUnion fun W hWS₁ ↦ (hih_W W hWS₁).2)).subset
          fun U ⟨hU, hbad⟩ ↦ (hT_split U hU).elim (fun h ↦ Or.inl ⟨h.1, hbad⟩)
            fun ⟨W, hWS₁, hUW⟩ ↦ Or.inr (mem_iUnion₂.mpr ⟨W, hWS₁, hUW, hbad⟩)⟩

end DecompCompactConnected

/-! ### Solid-or-hull-covering dichotomy -/

section Dichotomy

variable {X : Type*} [TopologicalSpace X]

private lemma exists_maximal_solidHull_partition [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X]
    {W : Set X} {F : Finset (Set X)}
    (hW : IsBoundedOpen W) (hW_solid : IsSolid W)
    (hF_disj : (F : Set (Set X)).PairwiseDisjoint id)
    (hF : ∀ f ∈ F, IsCompact f ∧ IsSolid f) (hFW : ⋃₀ (F : Set (Set X)) ⊆ W)
    (hdisc : ¬ IsPreconnected (W \ ⋃₀ (F : Set (Set X)))) :
    let S := connectedComponentIn (W \ ⋃₀ (F : Set (Set X))) '' (W \ ⋃₀ (F : Set (Set X)))
    (∀ w ∈ S, IsBoundedOpen w ∧ IsSemisolid w ∧ w.Nonempty) ∧
      ∃ (I 𝒰 : Finset (Set X)), I ⊆ F ∧ (∀ f ∈ I, f.Nonempty) ∧ 𝒰.Nonempty ∧
        (𝒰 : Set (Set X)).PairwiseDisjoint id ∧
        (∀ u ∈ 𝒰, IsBoundedOpen u ∧ IsSolid u ∧ u.Nonempty ∧ u ⊆ W ∧
          ∃ w ∈ S, solidHull w = u) ∧
        Disjoint (⋃₀ (I : Set (Set X))) (⋃₀ (𝒰 : Set (Set X))) ∧
        W = ⋃₀ (I : Set (Set X)) ∪ ⋃₀ (𝒰 : Set (Set X)) := by
  classical
  intro S
  have hF_closed : IsClosed (⋃₀ (F : Set (Set X))) := by
    rw [sUnion_eq_biUnion]; exact F.finite_toSet.isClosed_biUnion fun f hf ↦ (hF f hf).1.isClosed
  have hS_open_disj := isOpen_components_pairwiseDisjoint (hW.isOpen.sdiff hF_closed)
  have hS_props : ∀ w ∈ S, IsBoundedOpen w ∧ IsPreconnected w ∧ w.Nonempty := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨(hW.isOpen.sdiff hF_closed).connectedComponentIn,
      hW.isRelCompact.mono ((connectedComponentIn_subset _ _).trans sdiff_subset)⟩,
      isPreconnected_connectedComponentIn, ⟨x, mem_connectedComponentIn hx⟩⟩
  have hFS_disj : Disjoint (⋃₀ (F : Set (Set X))) (⋃₀ S) := by
    rw [sUnion_connectedComponentIn_image]; exact disjoint_sdiff_self_right
  have hFS_cov : ⋃₀ (F : Set (Set X)) ∪ ⋃₀ S = W := by
    rw [sUnion_connectedComponentIn_image, union_sdiff_cancel hFW]
  obtain ⟨hS_fin, hS_ss⟩ := finite_open_pieces_of_finset_partition hW
    (hW_solid.isSemisolid hW.isBoundedOpenOrCompact) hF_disj hS_open_disj.2 hFS_disj hF
    (fun w hw ↦ ⟨(hS_props w hw).1, (hS_props w hw).2.1⟩) hFS_cov
  let ℳ : Finset (Set X) := hS_fin.toFinset
  have hℳ_eq : (ℳ : Set (Set X)) = S := hS_fin.coe_toFinset
  have hℳ_ne : ℳ.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hemp ↦ hdisc <| by
    have hS_emp : S = ∅ := by rw [← hℳ_eq, hemp, Finset.coe_empty]
    have hW_emp : W \ ⋃₀ (F : Set (Set X)) = ∅ := by
      rw [← sUnion_connectedComponentIn_image (W \ ⋃₀ (F : Set (Set X)))]
      change ⋃₀ S = ∅; rw [hS_emp, sUnion_empty]
    exact hW_emp ▸ isPreconnected_empty
  let ℳ_max : Finset (Set X) := ℳ.filter (fun w ↦ ∀ w' ∈ ℳ, ¬ solidHull w ⊂ solidHull w')
  have hmax_cover : ∀ w ∈ ℳ, ∃ w' ∈ ℳ_max, solidHull w ⊆ solidHull w' := fun w hw ↦ by
    let A := ℳ.filter (fun x ↦ solidHull w ⊆ solidHull x)
    obtain ⟨w', hw'A, hw'max⟩ := A.exists_max_image
      (fun x ↦ (ℳ.filter (fun y ↦ solidHull y ⊆ solidHull x)).card)
      ⟨w, Finset.mem_filter.mpr ⟨hw, Subset.rfl⟩⟩
    refine ⟨w', Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw'A).1, fun w'' hw'' hss ↦ ?_⟩,
      (Finset.mem_filter.mp hw'A).2⟩
    refine (hw'max w'' (Finset.mem_filter.mpr
      ⟨hw'', (Finset.mem_filter.mp hw'A).2.trans hss.le⟩)).not_gt <|
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun y hy ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,
          (Finset.mem_filter.mp hy).2.trans hss.le⟩, fun heq ↦ ?_⟩)
    have hw''_in : w'' ∈ ℳ.filter (fun y ↦ solidHull y ⊆ solidHull w'') :=
      Finset.mem_filter.mpr ⟨hw'', Subset.rfl⟩
    rw [← heq] at hw''_in
    exact hss.not_subset (Finset.mem_filter.mp hw''_in).2
  let 𝒰 : Finset (Set X) := ℳ_max.image solidHull
  obtain ⟨w_init, hw_init⟩ := hℳ_ne
  obtain ⟨w_m, hw_m, -⟩ := hmax_cover w_init hw_init
  have h𝒰_props : ∀ u ∈ 𝒰, IsBoundedOpen u ∧ IsSolid u ∧ u.Nonempty ∧ u ⊆ W ∧
      ∃ w ∈ S, solidHull w = u := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨w, hw, rfl⟩
    have hwS : w ∈ S := hℳ_eq ▸ (Finset.mem_filter.mp hw).1
    have hwp := hS_props w hwS
    exact ⟨⟨isOpen_solidHull_of_isBoundedOpen hwp.1,
        isRelCompact_solidHull hwp.1.isBoundedOpenOrCompact⟩,
      isSolid_solidHull hwp.1.isOpenOrClosed hwp.2.1, hwp.2.2.mono subset_solidHull,
      (solidHull_mono (hFS_cov ▸ (subset_sUnion_of_mem hwS).trans subset_union_right)).trans
        hW_solid.solidHull_eq.le, w, hwS, rfl⟩
  have h𝒰_disj : (𝒰 : Set (Set X)).PairwiseDisjoint id := fun u₁ hu₁ u₂ hu₂ hne ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₁) with ⟨w₁, hw₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hu₂) with ⟨w₂, hw₂, rfl⟩
    have hw₁S : w₁ ∈ S := hℳ_eq ▸ (Finset.mem_filter.mp hw₁).1
    have hw₂S : w₂ ∈ S := hℳ_eq ▸ (Finset.mem_filter.mp hw₂).1
    rcases solidHull_disjoint_or_ssubset (hS_props w₁ hw₁S).1.isBoundedOpenOrCompact
        (hS_props w₁ hw₁S).2.1 (hS_props w₂ hw₂S).1.isBoundedOpenOrCompact
        (hS_props w₂ hw₂S).2.1 (hS_open_disj.2 hw₁S hw₂S fun h ↦ hne (congrArg solidHull h)) with
      hdisj | hss | hss
    · exact hdisj
    · exact False.elim ((Finset.mem_filter.mp hw₁).2 w₂ (hS_fin.mem_toFinset.mpr hw₂S) hss)
    · exact False.elim ((Finset.mem_filter.mp hw₂).2 w₁ (hS_fin.mem_toFinset.mpr hw₁S) hss)
  let I : Finset (Set X) := F.filter (fun f ↦ ¬ f ⊆ ⋃₀ (𝒰 : Set (Set X)))
  have hI_sub : I ⊆ F := Finset.filter_subset _ _
  refine ⟨fun w hw ↦ ⟨(hS_props w hw).1, hS_ss w hw, (hS_props w hw).2.2⟩,
    I, 𝒰, hI_sub, fun f hf ↦ nonempty_iff_ne_empty.mpr fun hemp ↦
      (Finset.mem_filter.mp hf).2 (hemp ▸ empty_subset _),
    ⟨solidHull w_m, Finset.mem_image_of_mem _ hw_m⟩, h𝒰_disj, h𝒰_props, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    rintro x ⟨f, hfI, hxf⟩ ⟨u, hu𝒰, hxu⟩
    have hfF : f ∈ F := hI_sub hfI
    obtain ⟨w, hwS, rfl⟩ := (h𝒰_props u hu𝒰).2.2.2.2
    have hfw : Disjoint f w := hFS_disj.mono (subset_sUnion_of_mem hfF) (subset_sUnion_of_mem hwS)
    have hf_sub : f ⊆ solidHull w := fun y hyf ↦
      (mem_solidHull_iff_of_mem_connectedComponentIn <|
        (hF f hfF).2.isPreconnected.subset_connectedComponentIn hxf
          hfw.subset_compl_right hyf).mpr hxu
    exact (Finset.mem_filter.mp hfI).2 (hf_sub.trans (subset_sUnion_of_mem hu𝒰))
  · refine Subset.antisymm (fun x hxW ↦ ?_) (union_subset
      (sUnion_subset fun f hfI ↦ (subset_sUnion_of_mem (hI_sub hfI)).trans hFW)
      (sUnion_subset fun u hu𝒰 ↦ (h𝒰_props u hu𝒰).2.2.2.1))
    by_cases hxF : x ∈ ⋃₀ (F : Set (Set X))
    · obtain ⟨f, hfF, hxf⟩ := mem_sUnion.mp hxF
      exact (em (f ∈ I)).elim (fun hfI ↦ Or.inl (mem_sUnion_of_mem hxf hfI)) fun hfI ↦
        Or.inr ((by_contra fun hnot ↦ hfI (Finset.mem_filter.mpr ⟨hfF, hnot⟩) : f ⊆ _) hxf)
    · have hxS : x ∈ ⋃₀ S := by rw [sUnion_connectedComponentIn_image]; exact ⟨hxW, hxF⟩
      obtain ⟨w, hwS, hxw⟩ := mem_sUnion.mp hxS
      obtain ⟨w', hw', hsub⟩ := hmax_cover w (hS_fin.mem_toFinset.mpr hwS)
      exact Or.inr (mem_sUnion_of_mem (hsub (subset_solidHull hxw)) (Finset.mem_image_of_mem _ hw'))

/-- Solid-or-hull-covering dichotomy: in a noncompact locally compact Hausdorff connected locally
connected space, if $W$ is bounded open solid and $F$ is a finite pairwise-disjoint family of
compact solid subsets of $W$ such that $W \setminus \bigcup_0 F$ is disconnected, then either
(1) some nonempty subfamily $I \subseteq F$ of nonempty sets and a finite pairwise-disjoint family
$U$ of nonempty bounded open solid sets partition $W$, or
(2) there is a connected component $W_0$ of $W \setminus \bigcup_0 F$ whose solid hull equals
$W$, in which case every $f \in F$ and every other component of $W \setminus \bigcup_0 F$ lies
in the union of the bounded complementary components of $W_0$. -/
theorem solid_or_hull_covering_dichotomy [T2Space X] [WeaklyLocallyCompactSpace X]
    [PreconnectedSpace X] [LocallyConnectedSpace X] [NoncompactSpace X]
    {W : Set X} {F : Finset (Set X)}
    (hW : IsBoundedOpen W) (hW_solid : IsSolid W)
    (hF_disj : (F : Set (Set X)).PairwiseDisjoint id)
    (hF : ∀ f ∈ F, IsCompact f ∧ IsSolid f)
    (hFW : ⋃₀ (F : Set (Set X)) ⊆ W)
    (hdisc : ¬ IsPreconnected (W \ ⋃₀ (F : Set (Set X)))) :
    (∃ I ⊆ F, I.Nonempty ∧ (∀ f ∈ I, f.Nonempty) ∧
      ∃ U : Finset (Set X), (U : Set (Set X)).PairwiseDisjoint id ∧
        (∀ u ∈ U, IsBoundedOpen u ∧ IsSolid u ∧ u.Nonempty) ∧
        Disjoint (⋃₀ (I : Set (Set X))) (⋃₀ (U : Set (Set X))) ∧
        W = ⋃₀ (I : Set (Set X)) ∪ ⋃₀ (U : Set (Set X))) ∨
    (∃ W₀ ∈ connectedComponentIn (W \ ⋃₀ (F : Set (Set X))) '' (W \ ⋃₀ (F : Set (Set X))),
      IsBoundedOpen W₀ ∧ IsSemisolid W₀ ∧ W₀.Nonempty ∧ solidHull W₀ = W ∧
        (∀ f ∈ F, f ⊆ ⋃₀ boundedComplComponents W₀) ∧
        (∀ W' ∈ connectedComponentIn (W \ ⋃₀ (F : Set (Set X))) '' (W \ ⋃₀ (F : Set (Set X))),
          W' ≠ W₀ → W' ⊆ ⋃₀ boundedComplComponents W₀)) := by
  classical
  obtain ⟨hS_all, I, 𝒰, hI_sub, hI_ne_elem, h𝒰_ne, h𝒰_disj, h𝒰_props, hIU_disj, hW_cov⟩ :=
    exists_maximal_solidHull_partition hW hW_solid hF_disj hF hFW hdisc
  by_cases hI_ne : I.Nonempty
  · exact Or.inl ⟨I, hI_sub, hI_ne, hI_ne_elem, 𝒰, h𝒰_disj,
      fun u hu ↦ ⟨(h𝒰_props u hu).1, (h𝒰_props u hu).2.1, (h𝒰_props u hu).2.2.1⟩,
      hIU_disj, hW_cov⟩
  · right
    have hW_eq_𝒰 : W = ⋃₀ (𝒰 : Set (Set X)) :=
      by simpa [Finset.not_nonempty_iff_eq_empty.mp hI_ne] using hW_cov
    obtain ⟨u₀, hu₀⟩ := h𝒰_ne
    obtain ⟨x₀, hx₀⟩ := (h𝒰_props u₀ hu₀).2.2.1
    have hu₀_eq_W : u₀ = W := (h𝒰_props u₀ hu₀).2.2.2.1.antisymm <|
      subset_of_isPreconnected_of_subset_sUnion hW_solid.isPreconnected
        (fun u hu ↦ (h𝒰_props u hu).1.isOpen) h𝒰_disj hW_eq_𝒰.le hu₀
        ⟨x₀, hW_eq_𝒰 ▸ mem_sUnion_of_mem hx₀ hu₀, hx₀⟩
    obtain ⟨W₀, hW₀S, hW₀eq⟩ := (h𝒰_props u₀ hu₀).2.2.2.2
    have hW₀_hull : solidHull W₀ = W := hW₀eq.trans hu₀_eq_W
    have hW_sdiff_W₀ : W \ W₀ = ⋃₀ boundedComplComponents W₀ :=
      hW₀_hull ▸ solidHull_sdiff_self W₀
    have hF_closed : IsClosed (⋃₀ (F : Set (Set X))) := by
      rw [sUnion_eq_biUnion]; exact F.finite_toSet.isClosed_biUnion fun f hf ↦ (hF f hf).1.isClosed
    have hS_disj := (isOpen_components_pairwiseDisjoint (hW.isOpen.sdiff hF_closed)).2
    refine ⟨W₀, hW₀S, (hS_all W₀ hW₀S).1, (hS_all W₀ hW₀S).2.1, (hS_all W₀ hW₀S).2.2, hW₀_hull,
      fun f hf x hx ↦ hW_sdiff_W₀ ▸ ⟨hFW (mem_sUnion_of_mem hx hf), ?_⟩,
      fun W' hW' hW'ne x hx ↦ hW_sdiff_W₀ ▸ ⟨?_, disjoint_left.mp (hS_disj hW' hW₀S hW'ne) hx⟩⟩
    · rcases hW₀S with ⟨_, -, rfl⟩
      exact fun hxW₀ ↦ (connectedComponentIn_subset _ _ hxW₀).2 (mem_sUnion_of_mem hx hf)
    · rcases hW' with ⟨_, -, rfl⟩
      exact (connectedComponentIn_subset _ _ hx).1

/-- Mutual exclusivity of the two alternatives in `solid_or_hull_covering_dichotomy`: whenever
$W = \bigcup_0 I \sqcup \bigcup_0 U$ is a solid decomposition with $I \subseteq F$ nonempty
containing at least one nonempty set and $U$ pairwise disjoint bounded open solid sets, no
component $W_0$ of $W \setminus \bigcup_0 F$ can satisfy $\widetilde{W_0} = W$. -/
theorem solid_or_hull_covering_exclusive [NoncompactSpace X]
    {W : Set X} {F I U : Finset (Set X)} {W₀ : Set X}
    (hIF : I ⊆ F) (hI_ne : I.Nonempty) (hI_ne_elem : ∀ f ∈ I, f.Nonempty)
    (hU_disj : (U : Set (Set X)).PairwiseDisjoint id)
    (hU : ∀ u ∈ U, IsBoundedOpen u ∧ IsSolid u)
    (hIU_disj : Disjoint (⋃₀ (I : Set (Set X))) (⋃₀ (U : Set (Set X))))
    (hcov : W = ⋃₀ (I : Set (Set X)) ∪ ⋃₀ (U : Set (Set X)))
    (hW₀ : W₀ ∈ connectedComponentIn (W \ ⋃₀ (F : Set (Set X))) '' (W \ ⋃₀ (F : Set (Set X)))) :
    solidHull W₀ ≠ W := by
  intro heq
  rcases hW₀ with ⟨x₀, hx₀, rfl⟩
  have hW₀_sub : connectedComponentIn (W \ ⋃₀ (F : Set (Set X))) x₀ ⊆ ⋃₀ (U : Set (Set X)) :=
    fun y hy ↦ (hcov ▸ (connectedComponentIn_subset _ _ hy).1).resolve_left fun ⟨f, hfI, hyf⟩ ↦
      (connectedComponentIn_subset _ _ hy).2 (mem_sUnion_of_mem hyf (hIF hfI))
  obtain ⟨u₀, hu₀, hx₀u₀⟩ := mem_sUnion.mp (hW₀_sub (mem_connectedComponentIn hx₀))
  have hW_sub_u₀ : W ⊆ u₀ := heq ▸ (solidHull_mono <|
    subset_of_isPreconnected_of_subset_sUnion isPreconnected_connectedComponentIn
      (fun u hu ↦ (hU u hu).1.isOpen) hU_disj hW₀_sub hu₀
      ⟨x₀, mem_connectedComponentIn hx₀, hx₀u₀⟩).trans (hU u₀ hu₀).2.solidHull_eq.le
  obtain ⟨f₀, hf₀⟩ := hI_ne
  obtain ⟨z, hz⟩ := hI_ne_elem f₀ hf₀
  exact disjoint_left.mp hIU_disj (mem_sUnion_of_mem hz hf₀)
    (mem_sUnion_of_mem (hW_sub_u₀ (hcov ▸ Or.inl (mem_sUnion_of_mem hz hf₀))) hu₀)

end Dichotomy

/-! ### Domain-authentic nontrivial witnesses -/

section Witnesses

open scoped OnePoint

private lemma locallyConnectedSpace_real : LocallyConnectedSpace ℝ :=
  locallyConnectedSpace_iff_connected_subsets.mpr fun x _ hxU ↦ by
    rcases Metric.mem_nhds_iff.mp hxU with ⟨ε, hε, hball⟩
    refine ⟨Ioo (x - ε) (x + ε), isOpen_Ioo.mem_nhds ⟨sub_lt_self x hε, lt_add_of_pos_right x hε⟩,
      isPreconnected_Ioo, fun y hy ↦ hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩

private lemma isSolid_Icc_real_of_le {a b : ℝ} (hab : a ≤ b) : IsSolid (Icc a b) :=
  isSolid_iff_of_noncompactSpace.mpr ⟨isPreconnected_Icc, fun x hx hrc ↦ by
    rcases not_and_or.mp (mem_Icc.not.mp hx) with hlt | hgt
    · rcases (closure_Iio a ▸ isRelCompact_iff.mp
        (TauCeti.connectedComponentIn_compl_Icc_eq_Iio hab (not_le.mp hlt) ▸ hrc)).bddBelow with
          ⟨m, hm⟩
      exact not_lt_of_ge (hm (min_le_right (m - 1) a))
        (lt_of_le_of_lt (min_le_left (m - 1) a) (sub_one_lt m))
    · rcases (closure_Ioi b ▸ isRelCompact_iff.mp
        (TauCeti.connectedComponentIn_compl_Icc_eq_Ioi hab (not_le.mp hgt) ▸ hrc)).bddAbove with
          ⟨M, hM⟩
      exact not_lt_of_ge (hM (le_max_right (M + 1) b))
        (lt_of_lt_of_le (lt_add_one M) (le_max_left (M + 1) b))⟩

private lemma isBoundedOpen_and_isSolid_Ioo_real {a b : ℝ} (hab : a < b) :
    IsBoundedOpen (Ioo a b) ∧ IsSolid (Ioo a b) :=
  ⟨⟨isOpen_Ioo, by rw [isRelCompact_iff, closure_Ioo hab.ne]; exact isCompact_Icc⟩,
    isSolid_iff_of_noncompactSpace.mpr ⟨isPreconnected_Ioo, fun x hx hrc ↦ by
      rcases not_and_or.mp (mem_Ioo.not.mp hx) with hle | hge
      · rcases (isRelCompact_iff.mp (hrc.mono <| isPreconnected_Iic.subset_connectedComponentIn
          (not_lt.mp hle) fun _ hy h ↦ not_lt.mpr hy h.1)).bddBelow with ⟨m, hm⟩
        exact not_lt_of_ge (hm (subset_closure (min_le_right (m - 1) a)))
          (lt_of_le_of_lt (min_le_left (m - 1) a) (sub_one_lt m))
      · rcases (isRelCompact_iff.mp (hrc.mono <| isPreconnected_Ici.subset_connectedComponentIn
          (not_lt.mp hge) fun _ hy h ↦ not_lt.mpr hy h.2)).bddAbove with ⟨M, hM⟩
        exact not_lt_of_ge (hM (subset_closure (le_max_right (M + 1) b)))
          (lt_of_lt_of_le (lt_add_one M) (le_max_left (M + 1) b))⟩⟩

private lemma connectedComponentIn_union_two_Ioo {u₁ u₂ : Set ℝ}
    (hu₁ : IsOpen u₁) (hu₂ : IsOpen u₂) (hpre₁ : IsPreconnected u₁) (hpre₂ : IsPreconnected u₂)
    (hdisj : Disjoint u₁ u₂) {x : ℝ} :
    (x ∈ u₁ → connectedComponentIn (u₁ ∪ u₂) x = u₁) ∧
      (x ∈ u₂ → connectedComponentIn (u₁ ∪ u₂) x = u₂) :=
  ⟨fun hx ↦ Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_left_of_subset_union hu₁ hu₂ hdisj
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inl hx), hx⟩)
    (hpre₁.subset_connectedComponentIn hx subset_union_left),
   fun hx ↦ Subset.antisymm
    (isPreconnected_connectedComponentIn.subset_right_of_subset_union hu₁ hu₂ hdisj
      (connectedComponentIn_subset _ _) ⟨x, mem_connectedComponentIn (Or.inr hx), hx⟩)
    (hpre₂.subset_connectedComponentIn hx subset_union_right)⟩

/-- Concrete decomposition witness on $\mathbb{R}$: removing $[-1, 1]$ from $(-3, 3)$ disconnects
it into the two bounded open solid intervals $(-3, -1)$ and $(1, 3)$, witnessing both
`decomp_open_solid_sdiff_compact_solid_of_not_isPreconnected` and alternative (1) of
`solid_or_hull_covering_dichotomy`. -/
theorem decomp_Ioo_sdiff_Icc_real :
    let V : Set ℝ := Ioo (-3 : ℝ) 3
    let C : Set ℝ := Icc (-1 : ℝ) 1
    IsBoundedOpen V ∧ IsSolid V ∧ IsCompact C ∧ IsSolid C ∧ C ⊆ V ∧
      ¬ IsPreconnected (V \ C) ∧
      connectedComponentIn (V \ C) '' (V \ C) = {Ioo (-3 : ℝ) (-1), Ioo 1 3} ∧
      IsBoundedOpen (Ioo (-3 : ℝ) (-1)) ∧ IsSolid (Ioo (-3 : ℝ) (-1)) ∧
      IsBoundedOpen (Ioo (1 : ℝ) 3) ∧ IsSolid (Ioo (1 : ℝ) 3) := by
  intro V C
  have hV := isBoundedOpen_and_isSolid_Ioo_real (a := (-3 : ℝ)) (b := 3) (by norm_num)
  have hVC_eq : V \ C = Ioo (-3 : ℝ) (-1) ∪ Ioo 1 3 := by
    ext x; simp only [V, C, Set.mem_sdiff, mem_Ioo, mem_Icc, mem_union, not_and_or, not_le]
    exact ⟨fun | ⟨⟨h1, _⟩, .inl h3⟩ => .inl ⟨h1, h3⟩ | ⟨⟨_, h2⟩, .inr h4⟩ => .inr ⟨h4, h2⟩,
      fun | .inl ⟨h1, h2⟩ => ⟨⟨h1, by linarith⟩, .inl h2⟩
          | .inr ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, .inr h1⟩⟩
  have hdisj : Disjoint (Ioo (-3 : ℝ) (-1)) (Ioo (1 : ℝ) 3) :=
    disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
  have hdisc : ¬ IsPreconnected (V \ C) := fun hpre ↦ by
    obtain ⟨x, -, hx₁, hx₂⟩ := hpre (Iio 0) (Ioi 0) isOpen_Iio isOpen_Ioi
      (fun y hy ↦ (hVC_eq ▸ hy).elim (fun h ↦ Or.inl (mem_Iio.mpr (by linarith [h.2])))
        fun h ↦ Or.inr (mem_Ioi.mpr (by linarith [h.1])))
      ⟨-2, hVC_eq ▸ Or.inl ⟨by norm_num, by norm_num⟩, by norm_num⟩
      ⟨2, hVC_eq ▸ Or.inr ⟨by norm_num, by norm_num⟩, by norm_num⟩
    exact lt_asymm hx₁ hx₂
  have hpair := fun x ↦ connectedComponentIn_union_two_Ioo isOpen_Ioo isOpen_Ioo
    isPreconnected_Ioo isPreconnected_Ioo hdisj (x := x)
  have hcomp_eq : connectedComponentIn (V \ C) '' (V \ C) = {Ioo (-3 : ℝ) (-1), Ioo 1 3} := by
    rw [hVC_eq]; ext A; simp only [mem_image, mem_union, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl ((hpair x).1 hx)
      · exact Or.inr ((hpair x).2 hx)
    · rintro (rfl | rfl)
      · exact ⟨-2, Or.inl ⟨by norm_num, by norm_num⟩,
          (hpair (-2)).1 ⟨by norm_num, by norm_num⟩⟩
      · exact ⟨2, Or.inr ⟨by norm_num, by norm_num⟩,
          (hpair 2).2 ⟨by norm_num, by norm_num⟩⟩
  have h1 := isBoundedOpen_and_isSolid_Ioo_real (a := (-3 : ℝ)) (b := -1) (by norm_num)
  have h2 := isBoundedOpen_and_isSolid_Ioo_real (a := (1 : ℝ)) (b := 3) (by norm_num)
  exact ⟨hV.1, hV.2, isCompact_Icc, isSolid_Icc_real_of_le (by norm_num),
    fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, hdisc, hcomp_eq, h1.1, h1.2, h2.1, h2.2⟩

/-- Concrete connected-complement witness in `OnePoint ℝ`: removing the compact solid image of
$[0, 1]$ from `Set.univ` leaves a connected bounded open semisolid complement. -/
theorem isBoundedOpen_and_isSemisolid_onePoint_sdiff_Icc_real :
    let V : Set (OnePoint ℝ) := univ
    let C : Set (OnePoint ℝ) := (↑) '' Icc (0 : ℝ) 1
    IsBoundedOpen V ∧ IsSolid V ∧ IsCompact C ∧ IsSolid C ∧ C ⊆ V ∧
      IsPreconnected (V \ C) ∧ IsBoundedOpen (V \ C) ∧ IsSemisolid (V \ C) := by
  intro V C
  have : LocallyConnectedSpace ℝ := locallyConnectedSpace_real
  have : LocallyConnectedSpace (OnePoint ℝ) := locallyConnectedSpace_onePoint
  have hV_bo : IsBoundedOpen V := ⟨isOpen_univ, isCompact_univ.isRelCompact⟩
  have hC_comp : IsCompact C := isCompact_Icc.image OnePoint.continuous_coe
  have hC_sol : IsSolid C := isSolid_image_coe_onePoint isSolid_Icc_real
  have hpre : IsPreconnected (V \ C) :=
    (compl_eq_univ_sdiff C).symm ▸ hC_sol.isPreconnected_compl
  have hres := isBoundedOpen_and_isSemisolid_sdiff_of_isPreconnected
    hV_bo isSolid_univ hC_comp hC_sol (subset_univ C) hpre
  exact ⟨hV_bo, isSolid_univ, hC_comp, hC_sol, subset_univ C, hpre, hres.1, hres.2.1⟩

/-- Concrete multi-interval witness on $\mathbb{R}$ for
`decomp_open_semisolid_sdiff_finset_compact_preconnected`: removing $[-2, -1]$ and $[1, 2]$ from
$(-3, 3)$ produces bounded open semisolid (in fact solid) components. -/
theorem decomp_Ioo_sdiff_pair_Icc_real :
    let V : Set ℝ := Ioo (-3 : ℝ) 3
    let C : Finset (Set ℝ) := {Icc (-2 : ℝ) (-1), Icc (1 : ℝ) 2}
    IsBoundedOpen V ∧ IsSemisolid V ∧ (C : Set (Set ℝ)).PairwiseDisjoint id ∧
      (∀ c ∈ C, IsCompact c ∧ IsPreconnected c) ∧ ⋃₀ (C : Set (Set ℝ)) ⊆ V ∧
      (∀ U ∈ connectedComponentIn (V \ ⋃₀ (C : Set (Set ℝ))) '' (V \ ⋃₀ (C : Set (Set ℝ))),
        IsBoundedOpen U ∧ IsSemisolid U ∧ U.Nonempty) ∧
      {U ∈ connectedComponentIn (V \ ⋃₀ (C : Set (Set ℝ))) '' (V \ ⋃₀ (C : Set (Set ℝ))) |
        ¬ IsSolid U}.Finite := by
  intro V C
  have : LocallyConnectedSpace ℝ := locallyConnectedSpace_real
  have hV := isBoundedOpen_and_isSolid_Ioo_real (a := (-3 : ℝ)) (b := 3) (by norm_num)
  have hV_ss : IsSemisolid V := hV.2.isSemisolid hV.1.isBoundedOpenOrCompact
  have hC_disj : (C : Set (Set ℝ)).PairwiseDisjoint id := fun a ha b hb hne ↦ by
    simp only [C, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hne rfl)
    · exact disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.2, h₂.1]
    · exact disjoint_left.mpr fun _ h₁ h₂ ↦ by linarith [h₁.1, h₂.2]
    · exact False.elim (hne rfl)
  have hC_props : ∀ c ∈ C, IsCompact c ∧ IsPreconnected c := fun c hc ↦ by
    rcases Finset.mem_insert.mp hc with rfl | hc' <;>
      [skip; rw [Finset.mem_singleton.mp hc']] <;> exact ⟨isCompact_Icc, isPreconnected_Icc⟩
  have hCV : ⋃₀ (C : Set (Set ℝ)) ⊆ V := fun x ⟨c, hc, hxc⟩ ↦ by
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hc) with rfl | hc' <;>
      [skip; rw [Finset.mem_singleton.mp hc'] at hxc] <;>
      exact ⟨by linarith [hxc.1], by linarith [hxc.2]⟩
  have hdec := decomp_open_semisolid_sdiff_finset_compact_preconnected
    hV.1 hV_ss hC_disj hC_props hCV
  exact ⟨hV.1, hV_ss, hC_disj, hC_props, hCV, hdec.1, hdec.2⟩

end Witnesses

end PaperLib.TopologicalSpace
