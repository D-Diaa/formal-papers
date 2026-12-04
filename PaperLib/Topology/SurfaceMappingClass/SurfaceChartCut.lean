module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartShortcut

/-!
# Chart Jordan Curve Patch Subdivision

Given a `SurfaceDiskPatch` `P` on a Hausdorff space `S` and a coordinate chart
`φ : V ≃ₜ ball (0 : ℂ) 3`, this module refines `P` (without altering `P.carrier`) along the
shortcut Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` constructed in
`SurfaceChartShortcut.lean`.

The resulting refined patch `P'` has every cell interior disjoint from `J_S = φ⁻¹(J_ℂ)`, every
edge either contained in `J_S` or disjoint from `J_S` on its open interior, and
`J_S \ P'.graph.locus` decomposed cleanly into either all of `J_S`, `J_S \ {w}` for a single
or finitely many pairwise-disjoint simple open arcs outside `P'.carrier` connecting distinct
vertices of `P'.graph`.

## Main Result

- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_chart_jordan_subdivision`
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-- Given a `SurfaceDiskPatch` `P` and a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3`, there exists
a Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1` enclosing `closedBall (0 : ℂ) 1`
and a carrier-preserving refinement `P'` of `P` whose cells and edges align cleanly with
`J_S = φ⁻¹(J_ℂ)`. -/
theorem SurfaceDiskPatch.exists_chart_jordan_subdivision {S : Type*} [TopologicalSpace S]
    [T2Space S] (P : SurfaceDiskPatch S) {V : Set S} (hV_open : IsOpen V)
    (φ : V ≃ₜ ball (0 : ℂ) 3) :
    let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
    ∃ (J_ℂ : Set ℂ) (P' : SurfaceDiskPatch S),
      TauCeti.IsJordanCurve J_ℂ ∧
      closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ ∧
      TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 2 ∧
      P'.carrier = P.carrier ∧
      let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
      (∀ C ∈ P'.cells, Disjoint (interior C) J_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ J_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) J_S) ∧
      J_S ∩ P'.carrier ⊆ P'.graph.locus ∧
      (Disjoint J_S P'.carrier ∨
        J_S ⊆ P'.graph.locus ∨
        (∃ w ∈ P'.graph.verts, J_S ∩ P'.carrier = {w}) ∨
        (∃ (k : ℕ) (u v : Fin k → S) (γ : ∀ i : Fin k, Path (u i) (v i)),
          0 < k ∧
          (∀ i, u i ∈ P'.graph.verts ∧ v i ∈ P'.graph.verts ∧ u i ≠ v i) ∧
          (∀ i, Injective (γ i)) ∧
          (⋃ i : Fin k, γ i '' Ioo (0 : I) 1) = J_S \ P'.graph.locus ∧
          Pairwise fun i j ↦ Disjoint (γ i '' Ioo (0 : I) 1) (γ j '' Ioo (0 : I) 1))) := by
  classical
  intro ψ
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  obtain ⟨J_ℂ, M, src, dst, α, parentEdge, hJ, hcb1_in, hfill_ball2, hJ_ball3, hα_inj, hα_ball3,
      hα_disj, hparent_mem, hα_sub_edge, hJ_pre, hJ_inter_loc, hJS_not_sub⟩ :=
    P.exists_chart_shortcut_jordan hV_open φ
  let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
  -- Build a homeomorphism `eJS : Circle ≃ₜ J_S`.
  have hJS_homeo : Nonempty (Circle ≃ₜ J_S) := by
    obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
    let g : Circle → J_S := fun c ↦
      ⟨ψ ⟨(eJ.symm c : ℂ), hJ_ball3 (eJ.symm c).2⟩,
        ⟨⟨(eJ.symm c : ℂ), hJ_ball3 (eJ.symm c).2⟩, (eJ.symm c).2, rfl⟩⟩
    have hg_cont : Continuous g := Continuous.subtype_mk
      (hψ_cont.comp (Continuous.subtype_mk (continuous_subtype_val.comp eJ.symm.continuous) _)) _
    have hg_bij : Bijective g :=
      ⟨fun c₁ c₂ h ↦ by
         have h1 : ψ ⟨(eJ.symm c₁ : ℂ), hJ_ball3 (eJ.symm c₁).2⟩ =
             ψ ⟨(eJ.symm c₂ : ℂ), hJ_ball3 (eJ.symm c₂).2⟩ :=
           congrArg (Subtype.val : J_S → S) h
         have h2 : (eJ.symm c₁ : ℂ) = (eJ.symm c₂ : ℂ) :=
           congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj h1)
         exact eJ.symm.injective (Subtype.ext h2),
       fun ⟨_, z, hzJ, rfl⟩ ↦ ⟨eJ ⟨z.1, hzJ⟩, Subtype.ext (congrArg ψ (Subtype.ext (by
         change (eJ.symm (eJ ⟨z.1, hzJ⟩) : ℂ) = z.1; rw [eJ.symm_apply_apply])))⟩⟩
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont⟩
  obtain ⟨eJS⟩ := hJS_homeo
  let F : Fin M → Set S := fun i ↦ ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)}
  have hF_cl : ∀ i : Fin M, IsClosed (F i) := fun i ↦ by
    have hcomp_ℂ : IsCompact (J_ℂ ∩ range (α i)) :=
      hJ.isCompact.inter_right (isCompact_range (α i).continuous).isClosed
    have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α i)} = J_ℂ ∩ range (α i) := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩; exact hz
      · intro hw; exact ⟨⟨w, hJ_ball3 hw.1⟩, hw, rfl⟩
    exact ((Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (by rw [himg]; exact hcomp_ℂ)).image hψ_cont).isClosed
  by_cases htwo : ∃ p ∈ J_S ∩ P.graph.locus, ∃ q ∈ J_S ∩ P.graph.locus, p ≠ q
  · -- Case A: `J_S ∩ P.graph.locus` has at least two distinct points.
    let I_ne : Finset (Fin M) := Finset.univ.filter fun i ↦ (F i).Nonempty
    let N : ℕ := I_ne.card
    let eIdx : Fin N ≃ I_ne := I_ne.equivFin.symm
    have hN_pos : 0 < N := by
      obtain ⟨p, hp, -, -, -⟩ := htwo
      rw [hJ_inter_loc] at hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p, hi⟩⟩⟩
    let A : Fin N → Set Circle := fun k ↦ (fun c : Circle ↦ (eJS c : S)) ⁻¹' F (eIdx k).1
    have hA_un : (⋃ k : Fin N, A k) =
        (fun c : Circle ↦ (eJS c : S)) ⁻¹' (J_S ∩ P.graph.locus) := by
      ext c; simp only [mem_iUnion, mem_preimage, A]
      rw [hJ_inter_loc, mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨(eIdx k).1, hk⟩
      · rintro ⟨i, hi⟩
        have hmem : i ∈ I_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hi⟩⟩
        refine ⟨eIdx.symm ⟨i, hmem⟩, ?_⟩
        rw [eIdx.apply_symm_apply]; exact hi
    have hA_ne : ∀ k : Fin N, (A k).Nonempty := fun k ↦ by
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (eIdx k).2).2
      have hxJS : x ∈ J_S := by obtain ⟨z, hz, rfl⟩ := hx; exact ⟨z, hz.1, rfl⟩
      refine ⟨eJS.symm ⟨x, hxJS⟩, ?_⟩
      change (eJS (eJS.symm ⟨x, hxJS⟩) : S) ∈ F (eIdx k).1
      rw [eJS.apply_symm_apply]; exact hx
    have hA_cl : ∀ k : Fin N, IsClosed (A k) := fun k ↦
      (hF_cl (eIdx k).1).preimage (continuous_subtype_val.comp eJS.continuous)
    have hA_conn : ∀ k : Fin N, IsPreconnected (A k) := fun k ↦ by
      have hsub3 : J_ℂ ∩ range (α (eIdx k).1) ⊆ ball (0 : ℂ) 3 := fun _ h ↦ hJ_ball3 h.1
      have hpre_sub : IsPreconnected
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ ∩ range (α (eIdx k).1)} :=
        isPreconnected_subtype_preimage hsub3 (hJ_pre (eIdx k).1)
      have hFconn : IsPreconnected (F (eIdx k).1) := hpre_sub.image ψ hψ_cont.continuousOn
      have hEqA : A k = eJS.symm '' ((Subtype.val : J_S → S) ⁻¹' F (eIdx k).1) := by
        ext c; constructor
        · intro hc; exact ⟨eJS c, hc, eJS.symm_apply_apply c⟩
        · rintro ⟨y, hy, rfl⟩
          change (eJS (eJS.symm y) : S) ∈ F (eIdx k).1
          rw [eJS.apply_symm_apply]; exact hy
      rw [hEqA]
      have hFsub : F (eIdx k).1 ⊆ J_S := by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz.1, rfl⟩
      exact (isPreconnected_subtype_preimage hFsub hFconn).image
        eJS.symm eJS.symm.continuous.continuousOn
    have hA_disj : Pairwise fun k₁ k₂ ↦ Disjoint (A k₁) (A k₂) := fun k₁ k₂ hne ↦ by
      dsimp only; rw [disjoint_left]; rintro c ⟨z₁, hz₁, hEq₁⟩ ⟨z₂, hz₂, hEq₂⟩
      have h1 : (z₁ : ℂ) = (z₂ : ℂ) := congrArg Subtype.val (hψ_inj (hEq₁.trans hEq₂.symm))
      have hne' : (eIdx k₁).1 ≠ (eIdx k₂).1 := fun h ↦ hne (eIdx.injective (Subtype.ext h))
      exact disjoint_left.mp (hα_disj hne') hz₁.2 (h1 ▸ hz₂.2)
    obtain ⟨x_out, hx_outJS, hx_outNloc⟩ := not_subset.mp hJS_not_sub
    let c₀ : Circle := eJS.symm ⟨x_out, hx_outJS⟩
    have hc₀ : c₀ ∉ ⋃ k : Fin N, A k := by
      rw [hA_un]; intro hm
      have heq : (eJS c₀ : S) = x_out := congrArg Subtype.val (eJS.apply_symm_apply _)
      exact hx_outNloc (heq ▸ hm.2)
    have htwo_c : ∃ p ∈ ⋃ k : Fin N, A k, ∃ q ∈ ⋃ k : Fin N, A k, p ≠ q := by
      obtain ⟨p, hp, q, hq, hpq⟩ := htwo
      have hpJS : p ∈ J_S := hp.1
      have hqJS : q ∈ J_S := hq.1
      refine ⟨eJS.symm ⟨p, hpJS⟩, ?_, eJS.symm ⟨q, hqJS⟩, ?_, fun h ↦ hpq ?_⟩
      · rw [hA_un]; change (eJS (eJS.symm ⟨p, hpJS⟩) : S) ∈ J_S ∩ P.graph.locus
        rw [eJS.apply_symm_apply]; exact hp
      · rw [hA_un]; change (eJS (eJS.symm ⟨q, hqJS⟩) : S) ∈ J_S ∩ P.graph.locus
        rw [eJS.apply_symm_apply]; exact hq
      · exact congrArg (Subtype.val : J_S → S) (eJS.symm.injective h)
    obtain ⟨ac, bc, βc, hac, hbc, habc, hβc_inj, hβc_un, hβc_disj⟩ :=
      exists_circle_compl_arcs_of_disjoint_closed_connected hN_pos A hA_ne hA_cl hA_conn hA_disj
        hc₀ htwo_c
    let aS : Fin N → S := fun k ↦ (eJS (ac k) : S)
    let bS : Fin N → S := fun k ↦ (eJS (bc k) : S)
    let βS : ∀ k : Fin N, Path (aS k) (bS k) := fun k ↦
      { toFun := fun t ↦ (eJS (βc k t) : S)
        continuous_toFun := (continuous_subtype_val.comp eJS.continuous).comp (βc k).continuous
        source' := by simp [aS]
        target' := by simp [bS] }
    have haS_loc : ∀ k, aS k ∈ J_S ∩ P.graph.locus := fun k ↦ by
      have := hac k; rwa [hA_un] at this
    have hbS_loc : ∀ k, bS k ∈ J_S ∩ P.graph.locus := fun k ↦ by
      have := hbc k; rwa [hA_un] at this
    have habS : ∀ k, aS k ≠ bS k := fun k h ↦ habc k (eJS.injective (Subtype.ext h))
    have hβS_inj : ∀ k, Injective (βS k) := fun k s t h ↦
      hβc_inj k (eJS.injective (Subtype.ext h))
    have hβS_un : (⋃ k : Fin N, βS k '' Ioo (0 : I) 1) = J_S \ P.graph.locus := by
      ext x; simp only [mem_iUnion, mem_sdiff]
      constructor
      · rintro ⟨k, t, ht, rfl⟩
        have hmem : βc k t ∈ (⋃ j : Fin N, A j)ᶜ :=
          hβc_un.symm ▸ mem_iUnion.mpr ⟨k, ⟨t, ht, rfl⟩⟩
        rw [mem_compl_iff, hA_un] at hmem
        exact ⟨(eJS (βc k t)).2, fun hloc ↦ hmem ⟨(eJS (βc k t)).2, hloc⟩⟩
      · rintro ⟨hxJS, hxNloc⟩
        let c : Circle := eJS.symm ⟨x, hxJS⟩
        have hc_nmem : c ∈ (⋃ j : Fin N, A j)ᶜ := by
          rw [mem_compl_iff, hA_un]
          intro h; have heq : (eJS c : S) = x := congrArg Subtype.val (eJS.apply_symm_apply _)
          exact hxNloc (heq ▸ h.2)
        rw [hβc_un] at hc_nmem
        obtain ⟨k, t, ht, hEq⟩ := mem_iUnion.mp hc_nmem
        refine ⟨k, t, ht, ?_⟩
        change (eJS (βc k t) : S) = x
        rw [hEq]; exact congrArg Subtype.val (eJS.apply_symm_apply _)
    have hβS_disj : Pairwise fun k₁ k₂ ↦
        Disjoint (βS k₁ '' Ioo (0 : I) 1) (βS k₂ '' Ioo (0 : I) 1) := fun k₁ k₂ hne ↦ by
      dsimp only; rw [disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, hEq⟩
      exact disjoint_left.mp (hβc_disj hne) ⟨t₁, ht₁, rfl⟩
        ⟨t₂, ht₂, eJS.injective (Subtype.ext hEq)⟩
    have hpre_Icc : ∀ k : Fin N, ∃ s t : I, s ≤ t ∧
        (α (eIdx k).1) ⁻¹' J_ℂ = Icc s t := fun k ↦ by
      let i := (eIdx k).1
      have hne_pre : ((α i) ⁻¹' J_ℂ).Nonempty := by
        obtain ⟨_, z, ⟨hzJ, t, ht⟩, rfl⟩ := (Finset.mem_filter.mp (eIdx k).2).2
        exact ⟨t, show α i t ∈ J_ℂ from ht.symm ▸ hzJ⟩
      have hcomp_pre : IsCompact ((α i) ⁻¹' J_ℂ) :=
        isCompact_univ.of_isClosed_subset (hJ.isClosed.preimage (α i).continuous) (subset_univ _)
      have hconn_pre : IsPreconnected ((α i) ⁻¹' J_ℂ) := by
        let hhomeo : I ≃ₜ range (α i) :=
          Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
            (fun t ↦ ⟨α i t, mem_range_self t⟩)
            ⟨fun t₁ t₂ h ↦ hα_inj i (congrArg Subtype.val h),
             fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
            ((α i).continuous.subtype_mk _)
        have hEq : (α i) ⁻¹' J_ℂ =
            hhomeo.symm '' ((Subtype.val : range (α i) → ℂ) ⁻¹' (J_ℂ ∩ range (α i))) := by
          ext t; constructor
          · intro ht
            exact ⟨hhomeo t, ⟨ht, (hhomeo t).2⟩, hhomeo.symm_apply_apply t⟩
          · rintro ⟨y, hy, rfl⟩
            rw [mem_preimage]
            have heval : α i (hhomeo.symm y) = (hhomeo (hhomeo.symm y) : ℂ) := rfl
            rw [heval, hhomeo.apply_symm_apply]; exact hy.1
        rw [hEq]
        exact (isPreconnected_subtype_preimage inter_subset_right (hJ_pre i)).image
          hhomeo.symm hhomeo.symm.continuous.continuousOn
      obtain ⟨s, hs, hs_min⟩ := hcomp_pre.exists_isMinOn hne_pre continuous_id.continuousOn
      obtain ⟨t, ht, ht_max⟩ := hcomp_pre.exists_isMaxOn hne_pre continuous_id.continuousOn
      refine ⟨s, t, hs_min ht, Subset.antisymm (fun u hu ↦ ⟨hs_min hu, ht_max hu⟩) ?_⟩
      exact hconn_pre.Icc_subset hs ht
    choose sI tI hsI_le hpreI_eq using hpre_Icc
    let endL : Fin N → S := fun k ↦
      ψ ⟨α (eIdx k).1 (sI k), hα_ball3 (eIdx k).1 (mem_range_self _)⟩
    let endR : Fin N → S := fun k ↦
      ψ ⟨α (eIdx k).1 (tI k), hα_ball3 (eIdx k).1 (mem_range_self _)⟩
    have hendL_loc : ∀ k, endL k ∈ P.graph.locus := fun k ↦ by
      have hmem := (hα_sub_edge (eIdx k).1 ⟨⟨α (eIdx k).1 (sI k),
        hα_ball3 (eIdx k).1 (mem_range_self _)⟩, mem_range_self _, rfl⟩).1
      exact P.graph.locus_def.symm ▸
        mem_iUnion₂.mpr ⟨parentEdge (eIdx k).1, hparent_mem (eIdx k).1, hmem⟩
    have hendR_loc : ∀ k, endR k ∈ P.graph.locus := fun k ↦ by
      have hmem := (hα_sub_edge (eIdx k).1 ⟨⟨α (eIdx k).1 (tI k),
        hα_ball3 (eIdx k).1 (mem_range_self _)⟩, mem_range_self _, rfl⟩).1
      exact P.graph.locus_def.symm ▸
        mem_iUnion₂.mpr ⟨parentEdge (eIdx k).1, hparent_mem (eIdx k).1, hmem⟩
    let W_sub : Finset S :=
      (Finset.univ.image aS ∪ Finset.univ.image bS) ∪
      (Finset.univ.image endL ∪ Finset.univ.image endR)
    have hW_sub_loc : (W_sub : Set S) ⊆ P.graph.locus := by
      intro x hx
      simp only [W_sub, Finset.coe_union, Finset.coe_image, Finset.coe_univ, image_univ,
        mem_union, mem_range] at hx
      rcases hx with (⟨k, rfl⟩ | ⟨k, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩)
      exacts [(haS_loc k).2, (hbS_loc k).2, hendL_loc k, hendR_loc k]
    obtain ⟨P₁, hP₁_cells, hP₁_car, hP₁_verts, hP₁_loc, hP₁_edges_sub⟩ :=
      P.exists_subdivide_finset W_sub hW_sub_loc
    have hP₁_dich : ∀ e ∈ P₁.graph.edges,
        e ⊆ J_S ∨ Disjoint (e \ (P₁.graph.verts : Set S)) J_S := by
      intro e he
      by_cases hsub : e ⊆ J_S
      · exact Or.inl hsub
      · right; rw [disjoint_left]; intro x ⟨hxe, hxv⟩ hxJS
        have hxloc : x ∈ P.graph.locus :=
          hP₁_loc ▸ P₁.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩
        have hxF : x ∈ ⋃ i : Fin M, F i := hJ_inter_loc ▸ ⟨hxJS, hxloc⟩
        obtain ⟨i, hxi⟩ := mem_iUnion.mp hxF
        have hi_mem : i ∈ I_ne := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hxi⟩⟩
        let k : Fin N := eIdx.symm ⟨i, hi_mem⟩
        have hk_eq : (eIdx k).1 = i := congrArg Subtype.val (eIdx.apply_symm_apply _)
        obtain ⟨e₀, he₀, he_sub_e₀⟩ := hP₁_edges_sub e he
        have he₀_eq : e₀ = parentEdge i := by
          have h1 : x ∈ e₀ := he_sub_e₀ hxe
          have h2 := hα_sub_edge i (by obtain ⟨z, hz, hzEq⟩ := hxi; exact ⟨z, hz.2, hzEq⟩)
          by_contra hne
          exact h2.2 (P.graph.edge_disj e₀ he₀ _ (hparent_mem i) hne ⟨h1, h2.1⟩)
        subst he₀_eq
        have hFi_eq : F i = (fun u : I ↦ ψ ⟨α i u, hα_ball3 i (mem_range_self u)⟩) ''
            Icc (sI k) (tI k) := by
          ext y; constructor
          · rintro ⟨z, ⟨hzJ, u, hu⟩, rfl⟩
            have hu_pre : u ∈ (α (eIdx k).1) ⁻¹' J_ℂ := by
              rw [hk_eq, mem_preimage]; exact hu.symm ▸ hzJ
            rw [hpreI_eq k] at hu_pre
            exact ⟨u, hu_pre, congrArg ψ (Subtype.ext hu)⟩
          · rintro ⟨u, hu, rfl⟩
            have huJ : α i u ∈ J_ℂ := by
              have : u ∈ (α (eIdx k).1) ⁻¹' J_ℂ := hpreI_eq k ▸ hu
              rwa [hk_eq] at this
            exact ⟨⟨α i u, hα_ball3 i (mem_range_self u)⟩, ⟨huJ, mem_range_self u⟩, rfl⟩
        obtain ⟨_, _, _, _, _, γ₀, hγ₀_inj, hγ₀_r, _⟩ := P.graph.edge_arc _ (hparent_mem i)
        let hγ₀_homeo : I ≃ₜ range γ₀ := Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun t ↦ ⟨γ₀ t, mem_range_self t⟩)
            ⟨fun t₁ t₂ h ↦ hγ₀_inj (congrArg Subtype.val h),
             fun ⟨_, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩⟩)
          (γ₀.continuous.subtype_mk _)
        let fα : I → I := fun u ↦ hγ₀_homeo.symm
          ⟨ψ ⟨α i u, hα_ball3 i (mem_range_self u)⟩,
            hγ₀_r ▸ (hα_sub_edge i ⟨⟨α i u, hα_ball3 i (mem_range_self u)⟩,
              mem_range_self u, rfl⟩).1⟩
        have hfα_cont : Continuous fα := hγ₀_homeo.symm.continuous.comp
          (Continuous.subtype_mk (hψ_cont.comp ((α i).continuous.subtype_mk _)) _)
        have hfα_inj : Injective fα := fun u₁ u₂ h ↦ by
          have h1 : ψ ⟨α i u₁, hα_ball3 i (mem_range_self u₁)⟩ =
              ψ ⟨α i u₂, hα_ball3 i (mem_range_self u₂)⟩ :=
            congrArg (Subtype.val : range γ₀ → S) (hγ₀_homeo.symm.injective h)
          exact hα_inj i (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj h1))
        have hfα_img : ∀ u : I, γ₀ (fα u) = ψ ⟨α i u, hα_ball3 i (mem_range_self u)⟩ :=
          fun u ↦ congrArg Subtype.val (hγ₀_homeo.apply_symm_apply _)
        have hopen_pre : IsOpen (fα '' Ioo (sI k) (tI k)) := by
          rcases hfα_cont.strictMono_of_inj hfα_inj with hsm | hsa
          · have hEq : fα '' Ioo (sI k) (tI k) = Ioo (fα (sI k)) (fα (tI k)) := by
              ext w; constructor
              · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hsm hu1, hsm hu2⟩
              · rintro ⟨hw1, hw2⟩
                obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hsI_le k) hfα_cont.continuousOn
                  ⟨hw1.le, hw2.le⟩
                exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h ↦ hw1.ne (congrArg fα h),
                  lt_of_le_of_ne hu.2 fun h ↦ hw2.ne (congrArg fα h)⟩, rfl⟩
            rw [hEq]; exact isOpen_Ioo
          · have hEq : fα '' Ioo (sI k) (tI k) = Ioo (fα (tI k)) (fα (sI k)) := by
              ext w; constructor
              · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨hsa hu2, hsa hu1⟩
              · rintro ⟨hw1, hw2⟩
                obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' (hsI_le k) hfα_cont.continuousOn
                  ⟨hw1.le, hw2.le⟩
                exact ⟨u, ⟨lt_of_le_of_ne hu.1 fun h ↦ hw2.ne' (congrArg fα h),
                  lt_of_le_of_ne hu.2 fun h ↦ hw1.ne' (congrArg fα h)⟩, rfl⟩
            rw [hEq]; exact isOpen_Ioo
        let B₂ : Set S := γ₀ '' (fα '' Ioo (sI k) (tI k))ᶜ
        have hB₂_cl : IsClosed B₂ :=
          (isCompact_univ.of_isClosed_subset hopen_pre.isClosed_compl (subset_univ _)).image
            γ₀.continuous |>.isClosed
        have hFiB₂_inter : F i ∩ B₂ ⊆ {endL k, endR k} := by
          rintro y ⟨hyF, w, hw, rfl⟩
          rw [hFi_eq] at hyF
          obtain ⟨u, hu, huEq⟩ := hyF
          have hwu : w = fα u := hγ₀_inj (huEq.symm.trans (hfα_img u).symm)
          subst hwu
          have hu_not : u ∉ Ioo (sI k) (tI k) := fun h ↦ hw ⟨u, h, rfl⟩
          rcases eq_or_lt_of_le hu.1 with h1 | h1
          · left; rw [← huEq, ← h1]
            apply congrArg ψ; apply Subtype.ext
            change α i (sI k) = α (eIdx k).1 (sI k); rw [hk_eq]
          · have h2 : u = tI k := le_antisymm hu.2 (not_lt.mp fun hlt ↦ hu_not ⟨h1, hlt⟩)
            right; rw [← huEq, h2]
            apply congrArg ψ; apply Subtype.ext
            change α i (tI k) = α (eIdx k).1 (tI k); rw [hk_eq]
        have he_cov : e ⊆ F i ∪ B₂ := fun y hy ↦ by
          obtain ⟨w, rfl⟩ : y ∈ range γ₀ := hγ₀_r ▸ he_sub_e₀ hy
          by_cases hw : w ∈ fα '' Ioo (sI k) (tI k)
          · left; obtain ⟨u, hu, rfl⟩ := hw
            rw [hfα_img u, hFi_eq]; exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩
          · exact Or.inr ⟨w, hw, rfl⟩
        obtain ⟨a₁, ha₁, b₁, hb₁, _, γ₁, hγ₁_inj, hγ₁_r, hγ₁V⟩ := P₁.graph.edge_arc e he
        have hEq_int : e \ (P₁.graph.verts : Set S) = γ₁ '' Ioo (0 : I) 1 := by
          rw [← hγ₁_r]
          ext y; constructor
          · rintro ⟨⟨t, rfl⟩, hnv⟩
            refine ⟨t, ⟨show (0 : ℝ) < t.1 from lt_of_le_of_ne t.2.1 fun h0 ↦ hnv (by
              have : t = 0 := Subtype.ext h0.symm; rw [this, γ₁.source]; exact ha₁),
              show t.1 < 1 from lt_of_le_of_ne t.2.2 fun h1 ↦ hnv (by
              have : t = 1 := Subtype.ext h1; rw [this, γ₁.target]; exact hb₁)⟩, rfl⟩
          · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
            refine ⟨mem_range_self t, fun hv ↦ ?_⟩
            rcases (hγ₁V.subset ⟨hγ₁_r ▸ mem_range_self t, hv⟩ : γ₁ t ∈ ({a₁, b₁} : Set S)) with
              h | h
            · exact ht0.ne' (hγ₁_inj (h.trans γ₁.source.symm))
            · exact ht1.ne (hγ₁_inj (h.trans γ₁.target.symm))
        have hconn : IsConnected (e \ (P₁.graph.verts : Set S)) := by
          rw [hEq_int]
          exact ⟨⟨γ₁ ⟨1 / 2, by norm_num, by norm_num⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩,
            ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl⟩⟩,
            isPreconnected_Ioo.image γ₁ γ₁.continuous.continuousOn⟩
        have hdisj_int : Disjoint (e \ (P₁.graph.verts : Set S)) (F i ∩ B₂) := by
          rw [disjoint_left]; intro y hy hinter
          rcases hFiB₂_inter hinter with rfl | rfl
          · exact hy.2 (Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])))
          · exact hy.2 (Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])))
        have hsub_Fi : e \ (P₁.graph.verts : Set S) ⊆ F i := by
          rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
              (F i) B₂ (hF_cl i) hB₂_cl (sdiff_subset.trans he_cov) hdisj_int.inter_eq with
            h1 | h2
          · exact h1
          · exact (disjoint_left.mp hdisj_int ⟨hxe, hxv⟩ ⟨hxi, h2 ⟨hxe, hxv⟩⟩).elim
        have hcl_sub : closure (e \ (P₁.graph.verts : Set S)) ⊆ F i :=
          closure_minimal hsub_Fi (hF_cl i)
        have he_cl : e ⊆ closure (e \ (P₁.graph.verts : Set S)) := by
          rw [hEq_int, ← hγ₁_r]; rintro _ ⟨t, rfl⟩
          have ht_cl : t ∈ closure (Ioo (0 : I) 1) := by
            rw [Metric.mem_closure_iff]; intro ε hε
            let δ' := min (ε / 2) (1 / 4)
            have hδp : 0 < δ' := lt_min (half_pos hε) (by norm_num)
            have hδ1 : δ' ≤ ε / 2 := min_le_left _ _
            have hδ2 : δ' ≤ 1 / 4 := min_le_right _ _
            rcases le_or_gt t.1 (1 / 2) with hle | hgt
            · refine ⟨⟨t.1 + δ', by linarith [t.2.1], by linarith⟩,
                ⟨show (0 : ℝ) < t.1 + δ' by linarith [t.2.1],
                 show t.1 + δ' < 1 by linarith⟩, ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 + δ') = -δ' by ring,
                abs_neg, abs_of_pos hδp]; linarith
            · refine ⟨⟨t.1 - δ', by linarith, by linarith [t.2.2]⟩,
                ⟨show (0 : ℝ) < t.1 - δ' by linarith,
                 show t.1 - δ' < 1 by linarith [t.2.2]⟩, ?_⟩
              rw [Subtype.dist_eq, Real.dist_eq, show t.1 - (t.1 - δ') = δ' by ring,
                abs_of_pos hδp]; linarith
          exact image_closure_subset_closure_image γ₁.continuous ⟨t, ht_cl, rfl⟩
        exact hsub ((he_cl.trans hcl_sub).trans fun _ ⟨z, hz, h⟩ ↦ ⟨z, hz.1, h⟩)
    -- Classify each complementary arc `βS k` as interior or exterior.
    have hβ_class : ∀ k : Fin N,
        (βS k '' Ioo (0 : I) 1 ⊆ ⋃ C ∈ P₁.cells, interior C) ∨
        (βS k '' Ioo (0 : I) 1 ⊆ (P₁.carrier)ᶜ) := fun k ↦ by
      have hdisj_loc : Disjoint (βS k '' Ioo (0 : I) 1) P₁.graph.locus := by
        rw [hP₁_loc, disjoint_left]; intro x hx hloc
        have hm : x ∈ J_S \ P.graph.locus := hβS_un ▸ mem_iUnion.mpr ⟨k, hx⟩
        exact hm.2 hloc
      let U₁ : Set S := ⋃ C ∈ P₁.cells, interior C
      let U₂ : Set S := (P₁.carrier)ᶜ
      have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ ↦ isOpen_interior
      have hU₂_open : IsOpen U₂ := P₁.isClosed_carrier.isOpen_compl
      have hU_disj : Disjoint U₁ U₂ := by
        rw [disjoint_left]; intro x hx1 hx2
        obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx1
        exact hx2 (P₁.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, interior_subset hxC⟩)
      have hcov : βS k '' Ioo (0 : I) 1 ⊆ U₁ ∪ U₂ := fun x hx ↦ by
        by_cases hcar : x ∈ P₁.carrier
        · left
          rw [P₁.carrier_def] at hcar
          obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hcar
          obtain ⟨-, -, -, hfr_loc, -, -, -⟩ := P₁.cell_disk C hC
          have hx_int : x ∈ interior C := by
            by_contra hni
            exact disjoint_left.mp hdisj_loc hx
              (hfr_loc ⟨(P₁.isClosed_cell hC).closure_eq.symm ▸ hxC, hni⟩)
          exact mem_iUnion₂.mpr ⟨C, hC, hx_int⟩
        · exact Or.inr hcar
      have hconn : IsConnected (βS k '' Ioo (0 : I) 1) :=
        ⟨⟨βS k ⟨1 / 2, by norm_num, by norm_num⟩, ⟨⟨1 / 2, by norm_num, by norm_num⟩,
          ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩, rfl⟩⟩,
          isPreconnected_Ioo.image (βS k) (βS k).continuous.continuousOn⟩
      by_cases h1 : βS k '' Ioo (0 : I) 1 ⊆ U₁
      · exact Or.inl h1
      · right
        obtain ⟨y, hy, hy1⟩ := not_subset.mp h1
        have hy2 : y ∈ U₂ := (hcov hy).resolve_left hy1
        intro z hz; by_contra hzn2
        have hz1 : z ∈ U₁ := (hcov hz).resolve_right hzn2
        obtain ⟨w, -, hw1, hw2⟩ := hconn.isPreconnected U₁ U₂ hU₁_open hU₂_open hcov
          ⟨z, hz, hz1⟩ ⟨y, hy, hy2⟩
        exact disjoint_left.mp hU_disj hw1 hw2
    let I_int : Finset (Fin N) :=
      Finset.univ.filter fun k ↦ βS k '' Ioo (0 : I) 1 ⊆ ⋃ C ∈ P₁.cells, interior C
    let m_int : ℕ := I_int.card
    let eInt : Fin m_int ≃ I_int := I_int.equivFin.symm
    obtain ⟨P', hP'_car, hP'_verts, hP'_loc, hP'_edges, hP'_int⟩ :=
      P₁.exists_split_crosscut_list (fun j ↦ aS (eInt j).1) (fun j ↦ bS (eInt j).1)
        (fun j ↦ βS (eInt j).1)
        (fun j ↦ Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])))
        (fun j ↦ Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])))
        (fun j ↦ habS (eInt j).1) (fun j ↦ hβS_inj (eInt j).1)
        (fun j ↦ (Finset.mem_filter.mp (eInt j).2).2)
        (fun j₁ j₂ hne ↦ hβS_disj fun h ↦ hne (eInt.injective (Subtype.ext h)))
    have hdisj_cells' : ∀ C ∈ P'.cells, Disjoint (interior C) J_S := fun C hC ↦ by
      rw [disjoint_left]; intro x hxC hxJS
      have hx_in : x ∈ ⋃ D ∈ P'.cells, interior D := mem_iUnion₂.mpr ⟨C, hC, hxC⟩
      rw [hP'_int] at hx_in
      obtain ⟨hx_in1, hx_not_int⟩ := hx_in
      have hx_nloc1 : x ∉ P.graph.locus := fun hloc ↦ by
        obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx_in1
        obtain ⟨-, -, -, -, -, -, hdD⟩ := P₁.cell_disk D hD
        exact disjoint_left.mp hdD hxD (hP₁_loc.symm ▸ hloc)
      have hx_sdiff : x ∈ J_S \ P.graph.locus := ⟨hxJS, hx_nloc1⟩
      rw [← hβS_un] at hx_sdiff
      obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hx_sdiff
      rcases hβ_class k with hint_k | hext_k
      · have hk_mem : k ∈ I_int := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint_k⟩
        let j : Fin m_int := eInt.symm ⟨k, hk_mem⟩
        have hj_eq : (eInt j).1 = k := congrArg Subtype.val (eInt.apply_symm_apply _)
        refine hx_not_int (mem_iUnion.mpr ⟨j, ?_⟩)
        rw [hj_eq]; exact mem_range_self t
      · obtain ⟨D, hD, hxD⟩ := mem_iUnion₂.mp hx_in1
        exact hext_k ⟨t, ht, rfl⟩
          (P₁.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨D, hD, interior_subset hxD⟩)
    have hJS_car_loc : J_S ∩ P'.carrier ⊆ P'.graph.locus := by
      intro x ⟨hxJS, hxcar⟩
      rw [P'.carrier_def] at hxcar
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hxcar
      obtain ⟨-, -, -, hfr_loc, -, -, -⟩ := P'.cell_disk C hC
      have hx_nint : x ∉ interior C := fun hint ↦ disjoint_left.mp (hdisj_cells' C hC) hint hxJS
      exact hfr_loc ⟨(P'.isClosed_cell hC).closure_eq.symm ▸ hxC, hx_nint⟩
    have hP'_edge_dich : ∀ e ∈ P'.graph.edges,
        e ⊆ J_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) J_S := fun e he ↦ by
      rcases hP'_edges e he with he1 | ⟨j, rfl⟩
      · rw [hP'_verts]; exact hP₁_dich e he1
      · left; rintro _ ⟨t, rfl⟩; exact (eJS (βc (eInt j).1 t)).2
    let I_ext : Finset (Fin N) := Finset.univ \ I_int
    refine ⟨J_ℂ, P', hJ, hcb1_in, hfill_ball2, hP'_car.trans hP₁_car,
      hdisj_cells', hP'_edge_dich, hJS_car_loc, ?_⟩
    by_cases hext_ne : I_ext.Nonempty
    · right; right; right
      let k_ext : ℕ := I_ext.card
      let eExt : Fin k_ext ≃ I_ext := I_ext.equivFin.symm
      refine ⟨k_ext, fun j ↦ aS (eExt j).1, fun j ↦ bS (eExt j).1, fun j ↦ βS (eExt j).1,
        Finset.card_pos.mpr hext_ne,
        fun j ↦ ⟨hP'_verts.symm ▸ Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])),
                 hP'_verts.symm ▸ Finset.mem_coe.mp (hP₁_verts.symm ▸ Or.inl (by simp [W_sub])),
                 habS (eExt j).1⟩,
        fun j ↦ hβS_inj (eExt j).1, ?_,
        fun j₁ j₂ hne ↦ hβS_disj fun h ↦ hne (eExt.injective (Subtype.ext h))⟩
      ext x; simp only [mem_iUnion, mem_sdiff]
      constructor
      · rintro ⟨j, t, ht, rfl⟩
        have hk_nint : (eExt j).1 ∉ I_int := (Finset.mem_sdiff.mp (eExt j).2).2
        have hk_ext : βS (eExt j).1 '' Ioo (0 : I) 1 ⊆ (P₁.carrier)ᶜ :=
          (hβ_class (eExt j).1).resolve_left fun h ↦
            hk_nint (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        refine ⟨(eJS (βc (eExt j).1 t)).2, fun hloc ↦ ?_⟩
        exact hk_ext ⟨t, ht, rfl⟩ (hP'_car ▸ P'.locus_subset_carrier hloc)
      · rintro ⟨hxJS, hx_nloc⟩
        have hx_nloc0 : x ∉ P.graph.locus := fun h ↦
          hx_nloc (hP'_loc.symm ▸ Or.inl (hP₁_loc.symm ▸ h))
        have hm : x ∈ J_S \ P.graph.locus := ⟨hxJS, hx_nloc0⟩
        rw [← hβS_un] at hm
        obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hm
        have hk_nint : k ∉ I_int := fun hk_in ↦ by
          let j : Fin m_int := eInt.symm ⟨k, hk_in⟩
          have hj_eq : (eInt j).1 = k := congrArg Subtype.val (eInt.apply_symm_apply _)
          refine hx_nloc (hP'_loc.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, ?_⟩))
          rw [hj_eq]; exact mem_range_self t
        have hk_ext : k ∈ I_ext := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_nint⟩
        let j : Fin k_ext := eExt.symm ⟨k, hk_ext⟩
        have hj_eq : (eExt j).1 = k := congrArg Subtype.val (eExt.apply_symm_apply _)
        refine ⟨j, t, ht, ?_⟩
        change βS (eExt j).1 t = βS k t; rw [hj_eq]
    · right; left
      rw [Finset.not_nonempty_iff_eq_empty] at hext_ne
      intro x hxJS
      by_cases hxloc : x ∈ P.graph.locus
      · exact hP'_loc.symm ▸ Or.inl (hP₁_loc.symm ▸ hxloc)
      · have hm : x ∈ J_S \ P.graph.locus := ⟨hxJS, hxloc⟩
        rw [← hβS_un] at hm
        obtain ⟨k, t, _, rfl⟩ := mem_iUnion.mp hm
        have hk_in : k ∈ I_int := by
          by_contra hni
          have : k ∈ I_ext := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hni⟩
          rw [hext_ne] at this; exact Finset.notMem_empty k this
        let j : Fin m_int := eInt.symm ⟨k, hk_in⟩
        have hj_eq : (eInt j).1 = k := congrArg Subtype.val (eInt.apply_symm_apply _)
        refine hP'_loc.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, ?_⟩)
        rw [hj_eq]; exact mem_range_self t
  · -- Case B: `J_S ∩ P.graph.locus` has at most one point `w₀`.
    have hsub_sing : ∃ w₀ : S, J_S ∩ P.graph.locus ⊆ {w₀} := by
      by_cases hne : (J_S ∩ P.graph.locus).Nonempty
      · obtain ⟨w₀, hw₀⟩ := hne
        exact ⟨w₀, fun x hx ↦ by_contra fun hne' ↦ htwo ⟨x, hx, w₀, hw₀, hne'⟩⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨(eJS 1 : S), hne ▸ empty_subset _⟩
    obtain ⟨w₀, hw₀_sub⟩ := hsub_sing
    have hJS_sdiff_conn : IsConnected (J_S \ {w₀}) := by
      by_cases hw₀JS : w₀ ∈ J_S
      · let c₀ : Circle := eJS.symm ⟨w₀, hw₀JS⟩
        have hEq : J_S \ {w₀} = (fun c : Circle ↦ (eJS c : S)) '' ({c₀}ᶜ) := by
          ext x; constructor
          · rintro ⟨hxJS, hxw⟩
            refine ⟨eJS.symm ⟨x, hxJS⟩, fun hEq ↦ hxw ?_,
              congrArg Subtype.val (eJS.apply_symm_apply _)⟩
            exact congrArg Subtype.val (eJS.symm.injective hEq)
          · rintro ⟨c, hc, rfl⟩
            refine ⟨(eJS c).2, fun hEq ↦ hc ?_⟩
            have : eJS c = ⟨w₀, hw₀JS⟩ := Subtype.ext hEq
            exact (eJS.symm_apply_apply c).symm.trans (congrArg eJS.symm this)
        rw [hEq]
        exact (isConnected_circle_sdiff_singleton c₀).image (fun c : Circle ↦ (eJS c : S))
          (continuous_subtype_val.comp eJS.continuous).continuousOn
      · rw [sdiff_singleton_eq_self hw₀JS]
        have hEq2 : J_S = (fun c : Circle ↦ (eJS c : S)) '' univ := by
          ext x; constructor
          · intro hx
            exact ⟨eJS.symm ⟨x, hx⟩, mem_univ _, congrArg Subtype.val (eJS.apply_symm_apply _)⟩
          · rintro ⟨c, -, rfl⟩; exact (eJS c).2
        rw [hEq2]
        exact isConnected_univ.image (fun c : Circle ↦ (eJS c : S))
          (continuous_subtype_val.comp eJS.continuous).continuousOn
    by_cases hhit_car : ((J_S \ {w₀}) ∩ P.carrier).Nonempty
    · obtain ⟨x_in, hx_sdiff, hx_car⟩ := hhit_car
      rw [P.carrier_def] at hx_car
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx_car
      obtain ⟨eC, heC_int, heC_fr, hfr_loc, -, -, hdisjC⟩ := P.cell_disk C hC
      have hx_nloc : x_in ∉ P.graph.locus := fun hloc ↦
        hx_sdiff.2 (hw₀_sub ⟨hx_sdiff.1, hloc⟩)
      have hx_intC : x_in ∈ interior C := by
        by_contra hni; exact hx_nloc (hfr_loc ⟨(P.isClosed_cell hC).closure_eq.symm ▸ hxC, hni⟩)
      have hsub_intC : J_S \ {w₀} ⊆ interior C := by
        let U₂ : Set S := (P.carrier)ᶜ ∪ ⋃ D ∈ P.cells.erase C, interior D
        have hU₂_open : IsOpen U₂ :=
          P.isClosed_carrier.isOpen_compl.union (isOpen_biUnion fun _ _ ↦ isOpen_interior)
        have hU_disj : Disjoint (interior C) U₂ := by
          rw [disjoint_left]; intro y hyC hy2
          rcases hy2 with hy_ncar | hyD
          · exact hy_ncar (P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, interior_subset hyC⟩)
          · obtain ⟨D, hD_er, hyD'⟩ := mem_iUnion₂.mp hyD
            exact disjoint_left.mp hdisjC hyC
              (P.cell_disj C hC D (Finset.mem_erase.mp hD_er).2
                (Finset.mem_erase.mp hD_er).1.symm ⟨interior_subset hyC, interior_subset hyD'⟩)
        have hcov : J_S \ {w₀} ⊆ interior C ∪ U₂ := fun y hy ↦ by
          by_cases hycar : y ∈ P.carrier
          · rw [P.carrier_def] at hycar
            obtain ⟨D, hD, hyD⟩ := mem_iUnion₂.mp hycar
            obtain ⟨-, -, -, hfrD, -, -, -⟩ := P.cell_disk D hD
            have hy_intD : y ∈ interior D := by
              by_contra hni
              exact hy.2 (hw₀_sub ⟨hy.1, hfrD ⟨(P.isClosed_cell hD).closure_eq.symm ▸ hyD, hni⟩⟩)
            by_cases hDC : D = C
            · exact Or.inl (hDC ▸ hy_intD)
            · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨D, Finset.mem_erase.mpr ⟨hDC, hD⟩, hy_intD⟩))
          · exact Or.inr (Or.inl hycar)
        by_contra hnot
        obtain ⟨y, hy, hyC⟩ := not_subset.mp hnot
        have hy2 : y ∈ U₂ := (hcov hy).resolve_left hyC
        obtain ⟨z, -, hz1, hz2⟩ := hJS_sdiff_conn.isPreconnected (interior C) U₂
          isOpen_interior hU₂_open hcov ⟨x_in, hx_sdiff, hx_intC⟩ ⟨y, hy, hy2⟩
        exact disjoint_left.mp hU_disj hz1 hz2
      have hJS_sub_C : J_S ⊆ C := (subset_closure_circle_sdiff_singleton eJS w₀).trans
        (closure_minimal (hsub_intC.trans interior_subset) (P.isClosed_cell hC))
      let Γ : Set ℂ := (fun z : closedBall (0 : ℂ) 1 ↦ (z : ℂ)) ''
        (eC.symm '' {y : C | (y : S) ∈ J_S})
      have hΓ_cb : Γ ⊆ closedBall (0 : ℂ) 1 := by rintro _ ⟨z, -, rfl⟩; exact z.2
      have hΓ_img : (fun z : closedBall (0 : ℂ) 1 ↦ (eC z : S)) '' {z | (z : ℂ) ∈ Γ} = J_S := by
        ext x; constructor
        · rintro ⟨z, ⟨z', ⟨y, hyJS, hyEq⟩, hzEq⟩, rfl⟩
          have hz_eq : z = z' := Subtype.ext hzEq.symm
          have heq_y : (eC z : S) = (y : S) := by
            rw [hz_eq, ← hyEq, eC.apply_symm_apply]
          change (eC z : S) ∈ J_S
          exact heq_y.symm ▸ hyJS
        · intro hx
          refine ⟨eC.symm ⟨x, hJS_sub_C hx⟩,
            ⟨eC.symm ⟨x, hJS_sub_C hx⟩, ⟨⟨x, hJS_sub_C hx⟩, hx, rfl⟩, rfl⟩,
            congrArg Subtype.val (eC.apply_symm_apply _)⟩
      have hΓ_jordan : TauCeti.IsJordanCurve Γ := by
        rw [TauCeti.isJordanCurve_iff]
        let g : Circle → Γ := fun c ↦
          let z : closedBall (0 : ℂ) 1 := eC.symm ⟨(eJS c : S), hJS_sub_C (eJS c).2⟩
          ⟨z.1, ⟨z, ⟨⟨(eJS c : S), hJS_sub_C (eJS c).2⟩, (eJS c).2, rfl⟩, rfl⟩⟩
        have hg_cont : Continuous g := Continuous.subtype_mk
          (continuous_subtype_val.comp (eC.symm.continuous.comp
            (Continuous.subtype_mk (continuous_subtype_val.comp eJS.continuous) _))) _
        have hg_bij : Bijective g := by
          refine ⟨fun c₁ c₂ h ↦ ?_, fun ⟨_, z, ⟨y, hyJS, hyEq⟩, rfl⟩ ↦ ?_⟩
          · have h1 : eC.symm ⟨(eJS c₁ : S), hJS_sub_C (eJS c₁).2⟩ =
                eC.symm ⟨(eJS c₂ : S), hJS_sub_C (eJS c₂).2⟩ :=
              Subtype.ext (congrArg (Subtype.val : Γ → ℂ) h)
            have h2 : (eJS c₁ : S) = (eJS c₂ : S) :=
              congrArg (Subtype.val : C → S) (eC.symm.injective h1)
            exact eJS.injective (Subtype.ext h2)
          · refine ⟨eJS.symm ⟨y.1, hyJS⟩, Subtype.ext ?_⟩
            have h1 : (⟨(eJS (eJS.symm ⟨y.1, hyJS⟩) : S), hJS_sub_C (eJS _).2⟩ : C) = y :=
              Subtype.ext (congrArg (Subtype.val : J_S → S) (eJS.apply_symm_apply ⟨y.1, hyJS⟩))
            change (eC.symm _ : ℂ) = z.1
            rw [h1, hyEq]
        exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij) hg_cont).symm⟩
      have hΓ_sph : ∃ w : ℂ, Γ ∩ sphere (0 : ℂ) 1 ⊆ {w} := by
        by_cases hw₀C : w₀ ∈ C
        · refine ⟨(eC.symm ⟨w₀, hw₀C⟩ : ℂ), ?_⟩
          rintro z ⟨⟨z', ⟨y, hyJS, rfl⟩, rfl⟩, hzs⟩
          have hy_fr : (y : S) ∈ frontier C := heC_fr ▸ ⟨eC.symm y, hzs,
            congrArg Subtype.val (eC.apply_symm_apply y)⟩
          have hy_eq : (y : S) = w₀ := hw₀_sub ⟨hyJS, hfr_loc hy_fr⟩
          have : y = ⟨w₀, hw₀C⟩ := Subtype.ext hy_eq
          rw [this]; rfl
        · refine ⟨0, ?_⟩
          rintro z ⟨⟨z', ⟨y, hyJS, rfl⟩, rfl⟩, hzs⟩
          have hy_fr : (y : S) ∈ frontier C := heC_fr ▸ ⟨eC.symm y, hzs,
            congrArg Subtype.val (eC.apply_symm_apply y)⟩
          have hy_eq : (y : S) = w₀ := hw₀_sub ⟨hyJS, hfr_loc hy_fr⟩
          exact (hw₀C (hy_eq ▸ y.2)).elim
      obtain ⟨P', hP'_car, hK_loc, hdisj_D, hedge_dich⟩ :=
        P.exists_split_along_interior_jordan hC heC_int heC_fr hΓ_jordan hΓ_cb hΓ_sph
      rw [hΓ_img] at hK_loc hdisj_D hedge_dich
      exact ⟨J_ℂ, P', hJ, hcb1_in, hfill_ball2, hP'_car, hdisj_D, hedge_dich,
        inter_subset_left.trans hK_loc, Or.inr (Or.inl hK_loc)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hhit_car
      have hJS_sdiff_ncar : ∀ x ∈ J_S, x ≠ w₀ → x ∉ P.carrier := fun x hxJS hxw hxcar ↦ by
        have : x ∈ (J_S \ {w₀}) ∩ P.carrier := ⟨⟨hxJS, hxw⟩, hxcar⟩
        rw [hhit_car] at this; exact this
      by_cases hw₀_hit : w₀ ∈ J_S ∩ P.carrier
      · have hw₀_loc : w₀ ∈ P.graph.locus := by
          rw [P.carrier_def] at hw₀_hit
          obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.mp hw₀_hit.2
          obtain ⟨-, -, -, hfr_loc, -, -, -⟩ := P.cell_disk C hC
          by_contra hnl
          have hw_int : w₀ ∈ interior C := by
            by_contra hni; exact hnl (hfr_loc ⟨(P.isClosed_cell hC).closure_eq.symm ▸ hwC, hni⟩)
          have hmem_cl : w₀ ∈ closure (J_S \ {w₀}) :=
            subset_closure_circle_sdiff_singleton eJS w₀ hw₀_hit.1
          obtain ⟨y, hy_int, hy_sdiff⟩ :=
            _root_.mem_closure_iff.mp hmem_cl (interior C) isOpen_interior hw_int
          exact hJS_sdiff_ncar y hy_sdiff.1 hy_sdiff.2
            (P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, interior_subset hy_int⟩)
        obtain ⟨P', hP'_cells, hP'_car, hP'_verts, hP'_loc, -⟩ :=
          P.exists_subdivide_finset ({w₀} : Finset S)
            (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hw₀_loc)
        have hEq_inter : J_S ∩ P'.carrier = {w₀} := by
          rw [hP'_car]
          ext x; constructor
          · rintro ⟨hxJS, hxcar⟩
            by_contra hxw; exact hJS_sdiff_ncar x hxJS hxw hxcar
          · rintro rfl; exact hw₀_hit
        have hw₀V : w₀ ∈ P'.graph.verts :=
          Finset.mem_coe.mp (hP'_verts.symm ▸ Or.inl (by simp))
        refine ⟨J_ℂ, P', hJ, hcb1_in, hfill_ball2, hP'_car, ?_, ?_, ?_,
          Or.inr (Or.inr (Or.inl ⟨w₀, hw₀V, hEq_inter⟩))⟩
        · intro C hC; rw [disjoint_left]; intro x hxC hxJS
          have hxcar : x ∈ P'.carrier :=
            P'.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, interior_subset hxC⟩
          have hxw : x = w₀ := hEq_inter.subset ⟨hxJS, hxcar⟩
          obtain ⟨-, -, -, -, -, -, hdC⟩ := P'.cell_disk C hC
          exact disjoint_left.mp hdC hxC (hxw.symm ▸ P'.graph.verts_subset_locus hw₀V)
        · intro e he; right; rw [disjoint_left]; intro x ⟨hxe, hxv⟩ hxJS
          have hxcar : x ∈ P'.carrier :=
            P'.locus_subset_carrier (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩)
          have hxw : x = w₀ := hEq_inter.subset ⟨hxJS, hxcar⟩
          exact hxv (hxw.symm ▸ hw₀V)
        · rw [hEq_inter]; rintro _ rfl; exact P'.graph.verts_subset_locus hw₀V
      · have hdisj_JS : Disjoint J_S P.carrier := by
          rw [disjoint_left]; intro x hxJS hxcar
          by_cases hxw : x = w₀
          · exact hw₀_hit (hxw ▸ ⟨hxJS, hxcar⟩)
          · exact hJS_sdiff_ncar x hxJS hxw hxcar
        refine ⟨J_ℂ, P, hJ, hcb1_in, hfill_ball2, rfl, ?_, ?_, ?_, Or.inl hdisj_JS⟩
        · intro C hC; rw [disjoint_left]; intro x hxC hxJS
          exact disjoint_left.mp hdisj_JS hxJS
            (P.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hC, interior_subset hxC⟩)
        · intro e he; right; rw [disjoint_left]; intro x ⟨hxe, _⟩ hxJS
          exact disjoint_left.mp hdisj_JS hxJS
            (P.locus_subset_carrier (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩))
        · rw [hdisj_JS.inter_eq]; exact empty_subset _

end Homeomorph.MappingClassGroup
