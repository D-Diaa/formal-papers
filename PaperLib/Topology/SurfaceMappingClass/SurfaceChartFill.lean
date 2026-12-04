module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartGraph
public import PaperLib.Topology.SurfaceMappingClass.PlanarCornerChop

import PaperLib.Topology.SurfaceMappingClass.PlanarShortcut

/-!
# Chart Remainder Planar Domains and Disk Decompositions

Given the embedded planar graph `G_J` constructed in `SurfaceChartGraph.lean` for a
`SurfaceDiskPatch` `P` and a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3`, this module proves that
the uncovered open set `U_rem = TauCeti.jordanInside J_ℂ \ φ(P'.carrier ∩ D_S)` splits into
finitely many connected components `U₁, ..., U_m`, each a `PlanarDomain` whose boundary graph is a
subgraph of `G_J`.

Applying `PlanarDomain.exists_disk_decomp` to each `U_i` produces a finite family of
`PlanarDiskDecomp`s with pairwise edge-disjoint boundaries whose shared seam edges with `P'` each
lie in at most one cell of `P'`.

## Main Result

- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_chart_rem_decomp`
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-- Given a `SurfaceDiskPatch` `P` and a coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3`, refines `P`
(preserving `P.carrier`) along a Jordan curve `J_ℂ ⊆ ball (0 : ℂ) 2 \ closedBall (0 : ℂ) 1`
enclosing `closedBall (0 : ℂ) 1`, and decomposes the uncovered open set
`U_rem = TauCeti.jordanInside J_ℂ \ φ(P'.carrier ∩ D_S)` into finitely many pairwise-disjoint
`PlanarDomain`s with pairwise edge-disjoint boundaries, together with a `PlanarDiskDecomp` of each
component whose shared seam edges with `P'` each belong to at most one cell of `P'`. -/
theorem SurfaceDiskPatch.exists_chart_rem_decomp {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {V : Set S} (hV_open : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3) :
    let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
    let toC : Set S → Set ℂ := fun A ↦ {w : ℂ | ∃ h : w ∈ ball (0 : ℂ) 3, ψ ⟨w, h⟩ ∈ A}
    ∃ (J_ℂ : Set ℂ) (P' : SurfaceDiskPatch S) (G_J : PlanarGraph) (m : ℕ)
      (D : Fin m → PlanarDomain) (_ : ∀ i : Fin m, PlanarDiskDecomp (D i)),
      TauCeti.IsJordanCurve J_ℂ ∧
      closedBall (0 : ℂ) 1 ⊆ TauCeti.jordanInside J_ℂ ∧
      TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 2 ∧
      P'.carrier = P.carrier ∧
      G_J.locus ⊆ TauCeti.filledHull J_ℂ ∧
      let D_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ TauCeti.filledHull J_ℂ}
      (∀ C ∈ P'.cells, C ⊆ D_S ∨ Disjoint (interior C) D_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ D_S ∨ Disjoint (e \ (P'.graph.verts : Set S)) D_S) ∧
      (∀ e ∈ P'.graph.edges, e ⊆ D_S → toC e ∈ G_J.edges) ∧
      (∀ e ∈ G_J.edges,
        (∃ e_S ∈ P'.graph.edges, e_S ⊆ D_S ∧ e = toC e_S) ∨
        (e ⊆ J_ℂ ∧ Disjoint (e \ (G_J.verts : Set ℂ)) (toC P'.carrier))) ∧
      (G_J.verts : Set ℂ) ∩ toC P'.graph.locus = toC ((P'.graph.verts : Set S) ∩ D_S) ∧
      (⋃ i : Fin m, (D i).region) = TauCeti.jordanInside J_ℂ \ toC P'.carrier ∧
      (Pairwise fun i j ↦ Disjoint (D i).region (D j).region) ∧
      (∀ i : Fin m, (D i).graph.edges ⊆ G_J.edges ∧ (D i).graph.verts ⊆ G_J.verts) ∧
      (Pairwise fun i j ↦ Disjoint (D i).graph.edges (D j).graph.edges) ∧
      (∀ i : Fin m, ∀ e ∈ (D i).graph.edges, ∀ e_S ∈ P'.graph.edges, e = toC e_S →
        ∀ C₁ ∈ P'.cells, ∀ C₂ ∈ P'.cells, C₁ ≠ C₂ → e_S ⊆ C₁ → e_S ⊆ C₂ → False) := by
  classical
  intro ψ toC
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hψ_open : IsOpenMap ψ :=
    (hV_open.isOpenEmbedding_subtypeVal.isOpenMap).comp φ.symm.isOpenMap
  obtain ⟨J_ℂ, P', G_J, hJ, hcb1_in, hfill_ball2, hP'_car, hGJ_locus_sub, hJ_sub_GJ,
      hcells_disj, hedges_dich, hcell_dich, hedge_dich_D, hedge_in_GJ, hGJ_edge_dich,
      hloc_DS_sub_GJ, hGJ_verts_inter, hV_in_sub⟩ :=
    P.exists_chart_planar_graph hV_open φ
  have hfill_ball3 : TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦
    mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hfill_ball2 hz)])
  have hJ_ball3 : J_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦ hfill_ball3 (TauCeti.subset_filledHull hz)
  let D_ℂ : Set ℂ := TauCeti.filledHull J_ℂ
  let I_ℂ : Set ℂ := TauCeti.jordanInside J_ℂ
  let J_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ J_ℂ}
  let D_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ D_ℂ}
  let I_S : Set S := ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ I_ℂ}
  have hD_S_sub_V : D_S ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact (φ.symm z).2
  have htoC_fromC : ∀ B : Set ℂ, B ⊆ ball (0 : ℂ) 3 →
      toC (ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ B}) = B := fun B hB ↦ by
    ext w; constructor
    · rintro ⟨hw3, z, hzB, hzEq⟩
      have hz : (z : ℂ) = w := congrArg Subtype.val (hψ_inj hzEq)
      exact hz ▸ hzB
    · intro hwB; exact ⟨hB hwB, ⟨w, hB hwB⟩, hwB, rfl⟩
  have htoC_mono : ∀ {A B : Set S}, A ⊆ B → toC A ⊆ toC B := fun h _ ⟨hw, hA⟩ ↦ ⟨hw, h hA⟩
  have hIS_open : IsOpen I_S :=
    hψ_open _ (hJ.isOpen_jordanInside.preimage continuous_subtype_val)
  have hDS_eq : D_S = I_S ∪ J_S := by
    ext x; simp only [D_S, I_S, J_S, mem_union, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨z, hzD, rfl⟩
      by_cases hzJ : (z : ℂ) ∈ J_ℂ
      · exact Or.inr ⟨z, hzJ, rfl⟩
      · exact Or.inl ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hzD, hzJ⟩, rfl⟩
    · rintro (⟨z, hzI, rfl⟩ | ⟨z, hzJ, rfl⟩)
      · exact ⟨z, TauCeti.jordanInside_subset_filledHull J_ℂ hzI, rfl⟩
      · exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩
  have hIS_sub_DS : I_S ⊆ D_S := by
    rintro _ ⟨z, hzI, rfl⟩; exact ⟨z, TauCeti.jordanInside_subset_filledHull J_ℂ hzI, rfl⟩
  have hJS_sub_DS : J_S ⊆ D_S := by
    rintro _ ⟨z, hzJ, rfl⟩; exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩
  -- Step 1: Analyze `U_rem := I_ℂ \ toC P'.carrier` and its frontier.
  let cells_in : Finset (Set S) := P'.cells.filter (· ⊆ D_S)
  let U_rem : Set ℂ := I_ℂ \ toC P'.carrier
  have hU_rem_eq : U_rem = I_ℂ \ ⋃ C ∈ cells_in, toC C := by
    ext w; simp only [U_rem, mem_sdiff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨hwI, hncar⟩
      refine ⟨hwI, ?_⟩
      rintro ⟨C, hC_in, hwC⟩
      exact hncar ⟨hwC.1, P'.carrier_def.symm ▸
        mem_iUnion₂.mpr ⟨C, (Finset.mem_filter.mp hC_in).1, hwC.2⟩⟩
    · rintro ⟨hwI, hnC⟩
      refine ⟨hwI, fun ⟨hw3, hcar⟩ ↦ ?_⟩
      rw [P'.carrier_def] at hcar
      obtain ⟨C, hC, hwC⟩ := mem_iUnion₂.mp hcar
      have hC_D : C ⊆ D_S := (hcell_dich C hC).resolve_right fun hdisj ↦ by
        have hcl := P'.closure_interior_cell hC
        have hwIS : ψ ⟨w, hw3⟩ ∈ I_S := ⟨⟨w, hw3⟩, hwI, rfl⟩
        obtain ⟨y, hyI, hyint⟩ := _root_.mem_closure_iff.mp (hcl.symm ▸ hwC) I_S hIS_open hwIS
        exact disjoint_left.mp hdisj hyint (hIS_sub_DS hyI)
      exact hnC ⟨C, Finset.mem_filter.mpr ⟨hC, hC_D⟩, hw3, hwC⟩
  have htoC_cell_jordan : ∀ C ∈ cells_in,
      TauCeti.IsJordanCurve (toC (frontier C)) ∧
      toC (interior C) = TauCeti.jordanInside (toC (frontier C)) ∧
      toC C = TauCeti.filledHull (toC (frontier C)) ∧
      IsClosed (toC C) := fun C hCin ↦ by
    obtain ⟨hC, hCD⟩ := Finset.mem_filter.mp hCin
    obtain ⟨eC, heC_int, heC_fr, -, -, -, -⟩ := P'.cell_disk C hC
    let f : closedBall (0 : ℂ) 1 → ℂ := fun z ↦ (φ ⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩ : ℂ)
    have hf_cont : Continuous f := continuous_subtype_val.comp
      (φ.continuous.comp ((continuous_subtype_val.comp eC.continuous).subtype_mk _))
    have hf_inj : Injective f := fun z₁ z₂ h ↦
      eC.injective (Subtype.ext (congrArg (Subtype.val : V → S) (φ.injective (Subtype.ext h))))
    obtain ⟨hJf, hB_eq, hR_eq, -⟩ :=
      image_closedBall_eq_filledHull_of_continuous_injective hf_cont hf_inj
    have hfr_eq : f '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ sphere (0 : ℂ) 1} =
        toC (frontier C) := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        let p := φ ⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩
        have hψp : ψ p = (eC z : S) := congrArg Subtype.val (φ.symm_apply_apply _)
        exact ⟨p.2, hψp.symm ▸ (heC_fr ▸ ⟨z, hz, rfl⟩)⟩
      · rintro ⟨hw3, hwfr⟩
        obtain ⟨z, hz, hzEq⟩ := heC_fr.symm ▸ hwfr
        refine ⟨z, hz, ?_⟩
        have h1 : (⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩ : V) = φ.symm ⟨w, hw3⟩ :=
          Subtype.ext hzEq
        change (φ _ : ℂ) = w; rw [h1, φ.apply_symm_apply]
    have hint_eq : f '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ ball (0 : ℂ) 1} =
        toC (interior C) := by
      ext w; constructor
      · rintro ⟨z, hz, rfl⟩
        let p := φ ⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩
        have hψp : ψ p = (eC z : S) := congrArg Subtype.val (φ.symm_apply_apply _)
        exact ⟨p.2, hψp.symm ▸ (heC_int ▸ ⟨z, hz, rfl⟩)⟩
      · rintro ⟨hw3, hwint⟩
        obtain ⟨z, hz, hzEq⟩ := heC_int.symm ▸ hwint
        refine ⟨z, hz, ?_⟩
        have h1 : (⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩ : V) = φ.symm ⟨w, hw3⟩ :=
          Subtype.ext hzEq
        change (φ _ : ℂ) = w; rw [h1, φ.apply_symm_apply]
    have hC_eq : range f = toC C := by
      ext w; constructor
      · rintro ⟨z, rfl⟩
        let p := φ ⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩
        have hψp : ψ p = (eC z : S) := congrArg Subtype.val (φ.symm_apply_apply _)
        exact ⟨p.2, hψp.symm ▸ (eC z).2⟩
      · rintro ⟨hw3, hwC⟩
        let z := eC.symm ⟨ψ ⟨w, hw3⟩, hwC⟩
        refine ⟨z, ?_⟩
        have hzEq : (eC z : S) = ψ ⟨w, hw3⟩ := congrArg Subtype.val (eC.apply_symm_apply _)
        have h1 : (⟨(eC z : S), hD_S_sub_V (hCD (eC z).2)⟩ : V) = φ.symm ⟨w, hw3⟩ :=
          Subtype.ext hzEq
        change (φ _ : ℂ) = w; rw [h1, φ.apply_symm_apply]
    rw [hfr_eq] at hJf hB_eq hR_eq; rw [hint_eq] at hB_eq; rw [hC_eq] at hR_eq
    exact ⟨hJf, hB_eq, hR_eq, hR_eq.symm ▸ hJf.isClosed.isClosed_filledHull⟩
  have hU_rem_open : IsOpen U_rem := by
    rw [hU_rem_eq]
    exact hJ.isOpen_jordanInside.sdiff
      (isClosed_biUnion_finset fun C hC ↦ (htoC_cell_jordan C hC).2.2.2)
  have hU_rem_bdd : IsBounded U_rem :=
    (isBounded_ball (x := (0 : ℂ)) (r := 2)).subset
      (sdiff_subset.trans ((TauCeti.jordanInside_subset_filledHull J_ℂ).trans hfill_ball2))
  have hU_rem_disj_GJ : Disjoint U_rem G_J.locus := by
    rw [disjoint_left]; intro w ⟨hwI, hncar⟩ hloc
    rw [G_J.locus_def] at hloc
    obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hloc
    rcases hGJ_edge_dich e he with ⟨e_S, heS, _, rfl⟩ | ⟨heJ, _⟩
    · exact hncar ⟨hwe.1, P'.locus_subset_carrier (P'.graph.locus_def.symm ▸
        mem_iUnion₂.mpr ⟨e_S, heS, hwe.2⟩)⟩
    · exact (TauCeti.mem_jordanInside_iff.mp hwI).2 (heJ hwe)
  have hfr_U_rem : frontier U_rem ⊆ G_J.locus := by
    intro w ⟨hwcl, hwnint⟩
    have hwnU : w ∉ U_rem := hU_rem_open.interior_eq ▸ hwnint
    have hwD : w ∈ D_ℂ :=
      closure_minimal (sdiff_subset.trans (TauCeti.jordanInside_subset_filledHull J_ℂ))
        hJ.isClosed.isClosed_filledHull hwcl
    by_cases hwJ : w ∈ J_ℂ
    · exact hJ_sub_GJ hwJ
    · have hwI : w ∈ I_ℂ := TauCeti.mem_jordanInside_iff.mpr ⟨hwD, hwJ⟩
      rw [hU_rem_eq] at hwnU
      have hwCin : w ∈ ⋃ C ∈ cells_in, toC C := by_contra fun h ↦ hwnU ⟨hwI, h⟩
      obtain ⟨C, hCin, hwC⟩ := mem_iUnion₂.mp hwCin
      obtain ⟨hJC, hintC, -, -⟩ := htoC_cell_jordan C hCin
      have hwnintC : w ∉ toC (interior C) := fun hint ↦ by
        have hopenC : IsOpen (toC (interior C)) := hintC.symm ▸ hJC.isOpen_jordanInside
        obtain ⟨y, hyC, hyU⟩ := _root_.mem_closure_iff.mp hwcl _ hopenC hint
        exact hyU.2 ⟨hyC.1, P'.carrier_def.symm ▸
          mem_iUnion₂.mpr ⟨C, (Finset.mem_filter.mp hCin).1, interior_subset hyC.2⟩⟩
      have hwfrC : ψ ⟨w, hwC.1⟩ ∈ frontier C :=
        ⟨(P'.isClosed_cell (Finset.mem_filter.mp hCin).1).closure_eq.symm ▸ hwC.2,
          fun h ↦ hwnintC ⟨hwC.1, h⟩⟩
      obtain ⟨-, -, -, hfr_loc, -, -, -⟩ := P'.cell_disk C (Finset.mem_filter.mp hCin).1
      exact hloc_DS_sub_GJ ⟨hwC.1, hfr_loc hwfrC, (Finset.mem_filter.mp hCin).2 hwC.2⟩
  -- Step 2: Unified local one-sided split neighborhood at every interior point of every edge.
  have hlocal_edge : ∀ e ∈ G_J.edges, ∀ z ∈ e \ (G_J.verts : Set ℂ),
      ∃ N A_blk A_free : Set ℂ,
        IsOpen N ∧ z ∈ N ∧ N ∩ G_J.locus = N ∩ e ∧
        IsOpen A_blk ∧ IsConnected A_blk ∧ Disjoint A_blk U_rem ∧
        IsOpen A_free ∧ IsConnected A_free ∧ Disjoint A_free G_J.locus ∧ A_free ⊆ I_ℂ ∧
        Disjoint A_blk A_free ∧ N \ e = A_blk ∪ A_free ∧
        (∀ w ∈ N ∩ e, w ∈ closure A_blk ∧ w ∈ closure A_free) ∧
        (∀ e_S ∈ P'.graph.edges, e = toC e_S →
          ∀ C₁ ∈ P'.cells, ∀ C₂ ∈ P'.cells, C₁ ≠ C₂ → e_S ⊆ C₁ → e_S ⊆ C₂ →
            Disjoint A_free U_rem) := by
    intro e he z ⟨hze, hzv⟩
    by_cases heJ : e ⊆ J_ℂ
    · let F_GJ : Set ℂ := (G_J.verts : Set ℂ) ∪ (⋃ e' ∈ G_J.edges.erase e, e') ∪ (ball (0 : ℂ) 3)ᶜ
      have hF_GJ_cl : IsClosed F_GJ :=
        (G_J.verts.finite_toSet.isClosed.union (isClosed_biUnion_finset fun e' he' ↦
          G_J.isClosed_edge (Finset.mem_erase.mp he').2)).union isOpen_ball.isClosed_compl
      have hz_nFGJ : z ∉ F_GJ := by
        rintro ((h1 | h2) | h3)
        · exact hzv h1
        · obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp h2
          exact hzv (G_J.edge_disj e he e' (Finset.mem_erase.mp he').2
            (Finset.mem_erase.mp he').1.symm ⟨hze, hze'⟩)
        · exact h3 (hJ_ball3 (heJ hze))
      let F_S : Set ℂ := if h : ∃ e_S ∈ P'.graph.edges, e = toC e_S then
          (ball (0 : ℂ) 3)ᶜ ∪ toC ((P'.graph.verts : Set S) ∪
            ⋃ e' ∈ P'.graph.edges.erase h.choose, e')
        else ∅
      have hF_S_cl : IsClosed F_S := by
        dsimp only [F_S]; split_ifs with h
        · let K_S : Set S := (P'.graph.verts : Set S) ∪ ⋃ e' ∈ P'.graph.edges.erase h.choose, e'
          have hK_cl : IsClosed K_S := P'.graph.verts.finite_toSet.isClosed.union
            (isClosed_biUnion_finset fun e' he' ↦
              P'.graph.isClosed_edge (Finset.mem_erase.mp he').2)
          rw [← isOpen_compl_iff]
          have hEq : ((ball (0 : ℂ) 3)ᶜ ∪ toC K_S)ᶜ =
              (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' (ψ ⁻¹' K_Sᶜ) := by
            ext w; constructor
            · intro hw
              rw [mem_compl_iff, mem_union, not_or, mem_compl_iff, not_not] at hw
              exact ⟨⟨w, hw.1⟩, fun hk ↦ hw.2 ⟨hw.1, hk⟩, rfl⟩
            · rintro ⟨w, hw, rfl⟩
              rw [mem_compl_iff, mem_union, not_or]
              exact ⟨fun h3 ↦ h3 w.2, fun ⟨_, hk⟩ ↦ hw hk⟩
          rw [hEq]
          exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
            (hK_cl.isOpen_compl.preimage hψ_cont)
        · exact isClosed_empty
      have hz_nFS : z ∉ F_S := by
        dsimp only [F_S]; split_ifs with h
        · rintro (h3 | ⟨hz3, h1 | h2⟩)
          · exact h3 (hJ_ball3 (heJ hze))
          · have hzD : ψ ⟨z, hz3⟩ ∈ D_S := hDS_eq.symm ▸ Or.inr ⟨⟨z, hz3⟩, heJ hze, rfl⟩
            exact hzv (hV_in_sub ⟨hz3, h1, hzD⟩)
          · obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp h2
            have hzeS : ψ ⟨z, hz3⟩ ∈ h.choose := (h.choose_spec.2 ▸ hze).2
            have hvP := P'.graph.edge_disj h.choose h.choose_spec.1 e'
              (Finset.mem_erase.mp he').2 (Finset.mem_erase.mp he').1.symm ⟨hzeS, hze'⟩
            have hzD : ψ ⟨z, hz3⟩ ∈ D_S := hDS_eq.symm ▸ Or.inr ⟨⟨z, hz3⟩, heJ hze, rfl⟩
            exact hzv (hV_in_sub ⟨hz3, hvP, hzD⟩)
        · exact id
      obtain ⟨N, A_in, A_out, hN_open, hzN, hN_disj, hAin_open, hAin_conn, hAin_sub,
          hAout_open, hAout_conn, hAout_sub, hA_disj, hN_sdiff, hcl_both⟩ :=
        exists_schoenflies_split_ball hJ (heJ hze) (hF_GJ_cl.union hF_S_cl)
          (fun h ↦ h.elim hz_nFGJ hz_nFS)
      have hN_inter_GJ : N ∩ G_J.locus = N ∩ e := by
        ext w; constructor
        · rintro ⟨hwN, hwloc⟩
          rw [G_J.locus_def] at hwloc
          obtain ⟨e', he', hwe'⟩ := mem_iUnion₂.mp hwloc
          by_cases hEq : e' = e
          · exact ⟨hwN, hEq ▸ hwe'⟩
          · exact (disjoint_left.mp hN_disj hwN (Or.inl (Or.inl (Or.inr
              (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hwe'⟩))))).elim
        · rintro ⟨hwN, hwe⟩; exact ⟨hwN, G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hwe⟩⟩
      have hN_inter_J : N ∩ J_ℂ = N ∩ e := Subset.antisymm
        (fun w ⟨hwN, hwJ⟩ ↦ hN_inter_GJ ▸ ⟨hwN, hJ_sub_GJ hwJ⟩)
        (fun w ⟨hwN, hwe⟩ ↦ ⟨hwN, heJ hwe⟩)
      have hN_sdiff_e : N \ e = A_out ∪ A_in := by
        have hEq : N \ e = N \ J_ℂ := by
          ext w; simp only [mem_sdiff]; constructor
          · rintro ⟨hwN, hne⟩; exact ⟨hwN, fun hJ' ↦ hne (hN_inter_J.subset ⟨hwN, hJ'⟩).2⟩
          · rintro ⟨hwN, hnJ⟩; exact ⟨hwN, fun he' ↦ hnJ (heJ he')⟩
        rw [hEq, hN_sdiff, union_comm]
      have hAin_disj_GJ : Disjoint A_in G_J.locus := by
        rw [disjoint_left]; intro w hwA hwloc
        have hmem : w ∈ N \ e := hN_sdiff_e.symm ▸ Or.inr hwA
        exact hmem.2 (hN_inter_GJ.subset ⟨hmem.1, hwloc⟩).2
      refine ⟨N, A_out, A_in, hN_open, hzN, hN_inter_GJ, hAout_open, hAout_conn,
        disjoint_left.mpr fun w hwO hwU ↦
          (TauCeti.mem_jordanOutside_iff.mp (hAout_sub hwO))
            (TauCeti.jordanInside_subset_filledHull J_ℂ hwU.1),
        hAin_open, hAin_conn, hAin_disj_GJ, hAin_sub, hA_disj.symm, hN_sdiff_e,
        fun w hw ↦ (hcl_both w (hN_inter_J.symm ▸ hw)).symm, ?_⟩
      intro e_S heS he_eq C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂
      have hsub_toC_fr : ∀ C ∈ P'.cells, e_S ⊆ C → z ∈ closure (toC (interior C)) :=
        fun C hC heC ↦ by
          have hz3 : z ∈ ball (0 : ℂ) 3 := hJ_ball3 (heJ hze)
          have hzeS : ψ ⟨z, hz3⟩ ∈ e_S := (he_eq ▸ hze).2
          rw [_root_.mem_closure_iff]; intro U hU hzU
          let U_S : Set S := ψ '' {x : ball (0 : ℂ) 3 | (x : ℂ) ∈ U}
          have hUS_open : IsOpen U_S := hψ_open _ (hU.preimage continuous_subtype_val)
          have hcl := P'.closure_interior_cell hC
          obtain ⟨y, hyUS, hyint⟩ :=
            _root_.mem_closure_iff.mp (hcl.symm ▸ heC hzeS) U_S hUS_open ⟨⟨z, hz3⟩, hzU, rfl⟩
          obtain ⟨w, hwU, rfl⟩ := hyUS
          exact ⟨(w : ℂ), hwU, w.2, hyint⟩
      have hhex : ∃ e_S' ∈ P'.graph.edges, e = toC e_S' := ⟨e_S, heS, he_eq⟩
      have hch_eq : hhex.choose = e_S := by
        obtain ⟨x, hx⟩ := P'.graph.edge_sdiff_verts_nonempty heS
        have heS_D : e_S ⊆ D_S := fun y hy ↦ by
          have h1 : e_S ⊆ J_S := (hedges_dich e_S heS).resolve_right fun hdj ↦ by
            have hzm : ψ ⟨z, hJ_ball3 (heJ hze)⟩ ∈ e_S := (he_eq ▸ hze).2
            have hznv : ψ ⟨z, hJ_ball3 (heJ hze)⟩ ∉ (P'.graph.verts : Set S) := fun hv' ↦
              hzv (hV_in_sub ⟨hJ_ball3 (heJ hze), hv',
                hJS_sub_DS ⟨⟨z, hJ_ball3 (heJ hze)⟩, heJ hze, rfl⟩⟩)
            exact disjoint_left.mp hdj ⟨hzm, hznv⟩ ⟨⟨z, hJ_ball3 (heJ hze)⟩, heJ hze, rfl⟩
          exact hJS_sub_DS (h1 hy)
        let px := φ ⟨x, hD_S_sub_V (heS_D hx.1)⟩
        have hψpx : ψ px = x := congrArg Subtype.val (φ.symm_apply_apply _)
        have hx_in : (px : ℂ) ∈ toC hhex.choose := by
          rw [← hhex.choose_spec.2, he_eq]
          exact ⟨px.2, by change ψ px ∈ e_S; rw [hψpx]; exact hx.1⟩
        have hxeq : x ∈ hhex.choose := by
          have h1 : ψ ⟨(px : ℂ), hx_in.1⟩ = x := hψpx
          exact h1 ▸ hx_in.2
        by_contra hne'
        exact hx.2 (P'.graph.edge_disj _ hhex.choose_spec.1 e_S heS hne' ⟨hxeq, hx.1⟩)
      have hA_disj_Ploc : ∀ w ∈ A_in ∪ A_out, w ∉ toC P'.graph.locus := fun w hw ⟨hw3, hwloc⟩ ↦ by
        have hmem : w ∈ N \ e := hN_sdiff_e.symm ▸ hw.symm
        have hw_nFS : w ∉ F_S := fun h ↦ disjoint_left.mp hN_disj hmem.1 (Or.inr h)
        rw [P'.graph.locus_def] at hwloc
        obtain ⟨e', he', hwe'⟩ := mem_iUnion₂.mp hwloc
        by_cases heq : e' = e_S
        · exact hmem.2 (he_eq.symm ▸ ⟨hw3, heq ▸ hwe'⟩)
        · refine hw_nFS ?_
          dsimp only [F_S]; rw [dite_eq_left_of_eq_true (eq_true hhex)]; right
          exact ⟨hw3, Or.inr (mem_iUnion₂.mpr
            ⟨e', Finset.mem_erase.mpr ⟨hch_eq.symm ▸ heq, he'⟩, hwe'⟩)⟩
      -- Factored helper: any cell `C ⊆ D_S` containing `e_S` forces `Disjoint A_in U_rem`.
      have hAin_disj_of_in : ∀ C ∈ P'.cells, C ⊆ D_S → e_S ⊆ C → Disjoint A_in U_rem := by
        intro C hC hCD heC
        obtain ⟨y, hyN, hyC⟩ := _root_.mem_closure_iff.mp (hsub_toC_fr C hC heC) N hN_open hzN
        have hy_ne : y ∉ e := fun hye ↦ by
          obtain ⟨-, -, -, -, -, -, hdC⟩ := P'.cell_disk C hC
          exact disjoint_left.mp hdC hyC.2 (P'.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e_S, heS, (he_eq ▸ hye).2⟩)
        have hyI : y ∈ I_ℂ := by
          have hyD : y ∈ D_ℂ :=
            (htoC_fromC D_ℂ hfill_ball3).subset ⟨hyC.1, hCD (interior_subset hyC.2)⟩
          exact TauCeti.mem_jordanInside_iff.mpr ⟨hyD, fun hyJ ↦
            disjoint_left.mp (hcells_disj C hC) hyC.2 ⟨⟨y, hyC.1⟩, hyJ, rfl⟩⟩
        have hyAin : y ∈ A_in :=
          (show y ∈ A_out ∪ A_in from hN_sdiff_e ▸ ⟨hyN, hy_ne⟩).resolve_left fun hyO ↦
            (TauCeti.mem_jordanOutside_iff.mp (hAout_sub hyO))
              (TauCeti.jordanInside_subset_filledHull J_ℂ hyI)
        obtain ⟨hJC, hintC, -, hclC⟩ := htoC_cell_jordan C (Finset.mem_filter.mpr ⟨hC, hCD⟩)
        have hAin_sub_C : A_in ⊆ toC (interior C) := by
          have hcov : A_in ⊆ toC (interior C) ∪ (toC C)ᶜ := fun w hw ↦ by
            by_cases h1 : w ∈ toC C
            · left; by_contra hni
              obtain ⟨-, -, -, hfrC, -, -, -⟩ := P'.cell_disk C hC
              exact hA_disj_Ploc w (Or.inl hw) ⟨h1.1, hfrC
                ⟨(P'.isClosed_cell hC).closure_eq.symm ▸ h1.2, fun hi ↦ hni ⟨h1.1, hi⟩⟩⟩
            · exact Or.inr h1
          by_contra hnot
          obtain ⟨w, hwA, hwn⟩ := not_subset.mp hnot
          have hw2 : w ∈ (toC C)ᶜ := (hcov hwA).resolve_left hwn
          obtain ⟨u, -, hu1, hu2⟩ := hAin_conn.isPreconnected (toC (interior C)) (toC C)ᶜ
            (hintC.symm ▸ hJC.isOpen_jordanInside) hclC.isOpen_compl hcov
            ⟨y, hyAin, hyC⟩ ⟨w, hwA, hw2⟩
          exact hu2 ⟨hu1.1, interior_subset hu1.2⟩
        exact disjoint_left.mpr fun w hwA hwU ↦ hwU.2
          ⟨(hAin_sub_C hwA).1, P'.carrier_def.symm ▸
            mem_iUnion₂.mpr ⟨C, hC, interior_subset (hAin_sub_C hwA).2⟩⟩
      by_cases hC₁D : C₁ ⊆ D_S
      · exact hAin_disj_of_in C₁ hC₁ hC₁D he₁
      · by_cases hC₂D : C₂ ⊆ D_S
        · exact hAin_disj_of_in C₂ hC₂ hC₂D he₂
        · have hAout_sub_int : ∀ C ∈ P'.cells, ¬ C ⊆ D_S → e_S ⊆ C → A_out ⊆ toC (interior C) := by
            intro C hC hCD heC
            have hdisjD := (hcell_dich C hC).resolve_left hCD
            obtain ⟨y, hyN, hyC⟩ := _root_.mem_closure_iff.mp (hsub_toC_fr C hC heC) N hN_open hzN
            have hy_ne : y ∉ e := fun hye ↦ by
              obtain ⟨-, -, -, -, -, -, hdC⟩ := P'.cell_disk C hC
              exact disjoint_left.mp hdC hyC.2 (P'.graph.locus_def.symm ▸
                mem_iUnion₂.mpr ⟨e_S, heS, (he_eq ▸ hye).2⟩)
            have hyAout : y ∈ A_out :=
              (show y ∈ A_out ∪ A_in from hN_sdiff_e ▸ ⟨hyN, hy_ne⟩).resolve_right fun hyI ↦
                disjoint_left.mp hdisjD hyC.2
                  (hIS_sub_DS ⟨⟨y, hyC.1⟩, hAin_sub hyI, rfl⟩)
            have hopen_in : IsOpen (toC (interior C)) := by
              have hEq : toC (interior C) =
                  (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' (ψ ⁻¹' interior C) := by
                ext w; constructor
                · rintro ⟨hw3, hw⟩; exact ⟨⟨w, hw3⟩, hw, rfl⟩
                · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
              rw [hEq]
              exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
                (isOpen_interior.preimage hψ_cont)
            have hopen_out : IsOpen (toC Cᶜ) := by
              have hEq : toC Cᶜ = (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' (ψ ⁻¹' Cᶜ) := by
                ext w; constructor
                · rintro ⟨hw3, hw⟩; exact ⟨⟨w, hw3⟩, hw, rfl⟩
                · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
              rw [hEq]
              exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
                ((P'.isClosed_cell hC).isOpen_compl.preimage hψ_cont)
            have hAout_ball3 : A_out ⊆ ball (0 : ℂ) 3 := fun w hw ↦ by
              have hmem : w ∈ N \ e := hN_sdiff_e.symm ▸ Or.inl hw
              by_contra hn3
              exact disjoint_left.mp hN_disj hmem.1 (Or.inl (Or.inr hn3))
            have hcov : A_out ⊆ toC (interior C) ∪ toC Cᶜ := fun w hw ↦ by
              have hw3 := hAout_ball3 hw
              by_cases hwC : ψ ⟨w, hw3⟩ ∈ C
              · left; refine ⟨hw3, by_contra fun hni ↦ ?_⟩
                obtain ⟨-, -, -, hfrC, -, -, -⟩ := P'.cell_disk C hC
                exact hA_disj_Ploc w (Or.inr hw)
                  ⟨hw3, hfrC ⟨(P'.isClosed_cell hC).closure_eq.symm ▸ hwC, hni⟩⟩
              · exact Or.inr ⟨hw3, hwC⟩
            by_contra hnot
            obtain ⟨w, hwA, hwn⟩ := not_subset.mp hnot
            have hw2 : w ∈ toC Cᶜ := (hcov hwA).resolve_left hwn
            obtain ⟨u, -, hu1, hu2⟩ := hAout_conn.isPreconnected (toC (interior C)) (toC Cᶜ)
              hopen_in hopen_out hcov ⟨y, hyAout, hyC⟩ ⟨w, hwA, hw2⟩
            exact hu2.2 (interior_subset hu1.2)
          obtain ⟨w, hwO⟩ := hAout_conn.nonempty
          have hw1 := hAout_sub_int C₁ hC₁ hC₁D he₁ hwO
          have hw2 := hAout_sub_int C₂ hC₂ hC₂D he₂ hwO
          obtain ⟨-, -, -, -, -, -, hd1⟩ := P'.cell_disk C₁ hC₁
          exact (disjoint_left.mp hd1 hw1.2
            (P'.cell_disj C₁ hC₁ C₂ hC₂ hC₁₂ ⟨interior_subset hw1.2, interior_subset hw2.2⟩)).elim
    · rcases hGJ_edge_dich e he with ⟨e_S, heS, heS_D, rfl⟩ | ⟨heJ', _⟩
      swap; · exact (heJ heJ').elim
      have hzI : z ∈ I_ℂ := by
        have hzD : z ∈ D_ℂ := (htoC_fromC D_ℂ hfill_ball3).subset ⟨hze.1, heS_D hze.2⟩
        refine TauCeti.mem_jordanInside_iff.mpr ⟨hzD, fun hzJ ↦ heJ ?_⟩
        have heS_J : e_S ⊆ J_S := (hedges_dich e_S heS).resolve_right fun hdj ↦ by
          have hznv : ψ ⟨z, hze.1⟩ ∉ (P'.graph.verts : Set S) := fun hv' ↦
            hzv (hV_in_sub ⟨hze.1, hv', heS_D hze.2⟩)
          exact disjoint_left.mp hdj ⟨hze.2, hznv⟩ ⟨⟨z, hze.1⟩, hzJ, rfl⟩
        exact (htoC_mono heS_J).trans (htoC_fromC J_ℂ hJ_ball3).subset
      have hexC : ∃ C ∈ P'.cells, e_S ⊆ C := by
        rcases P'.edge_cells e_S heS with ⟨C, ⟨hC, heC⟩, _⟩ | ⟨C, hC, _, _, _, heC, _, _⟩
        · exact ⟨C, hC, heC⟩
        · exact ⟨C, hC, heC⟩
      obtain ⟨C, hC, heC⟩ := hexC
      have hC_D : C ⊆ D_S := (hcell_dich C hC).resolve_right fun hdisj ↦ by
        have hcl := P'.closure_interior_cell hC
        have hzIS : ψ ⟨z, hze.1⟩ ∈ I_S := ⟨⟨z, hze.1⟩, hzI, rfl⟩
        obtain ⟨y, hyI, hyint⟩ := _root_.mem_closure_iff.mp (hcl.symm ▸ heC hze.2) I_S hIS_open hzIS
        exact disjoint_left.mp hdisj hyint (hIS_sub_DS hyI)
      have hCin : C ∈ cells_in := Finset.mem_filter.mpr ⟨hC, hC_D⟩
      obtain ⟨hJC, hintC, -, -⟩ := htoC_cell_jordan C hCin
      have he_frC : toC e_S ⊆ toC (frontier C) :=
        htoC_mono (P'.edge_subset_frontier_of_subset_cell heS hC heC)
      let F : Set ℂ := (G_J.verts : Set ℂ) ∪ (⋃ e' ∈ G_J.edges.erase (toC e_S), e') ∪ I_ℂᶜ
      have hF_cl : IsClosed F :=
        (G_J.verts.finite_toSet.isClosed.union (isClosed_biUnion_finset fun e' he' ↦
          G_J.isClosed_edge (Finset.mem_erase.mp he').2)).union
          hJ.isOpen_jordanInside.isClosed_compl
      have hz_nF : z ∉ F := by
        rintro ((h1 | h2) | h3)
        · exact hzv h1
        · obtain ⟨e', he', hze'⟩ := mem_iUnion₂.mp h2
          exact hzv (G_J.edge_disj (toC e_S) he e' (Finset.mem_erase.mp he').2
            (Finset.mem_erase.mp he').1.symm ⟨hze, hze'⟩)
        · exact h3 hzI
      obtain ⟨N, A_in, A_out, hN_open, hzN, hN_disj, hAin_open, hAin_conn, hAin_sub,
          hAout_open, hAout_conn, _, hA_disj, hN_sdiff, hcl_both⟩ :=
        exists_schoenflies_split_ball hJC (he_frC hze) hF_cl hz_nF
      have hN_inter_GJ : N ∩ G_J.locus = N ∩ toC e_S := by
        ext w; constructor
        · rintro ⟨hwN, hwloc⟩
          rw [G_J.locus_def] at hwloc
          obtain ⟨e', he', hwe'⟩ := mem_iUnion₂.mp hwloc
          by_cases hEq : e' = toC e_S
          · exact ⟨hwN, hEq ▸ hwe'⟩
          · exact (disjoint_left.mp hN_disj hwN (Or.inl (Or.inr
              (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'⟩, hwe'⟩)))).elim
        · rintro ⟨hwN, hwe⟩
          exact ⟨hwN, G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨toC e_S, he, hwe⟩⟩
      have hfrC_sub_GJ : toC (frontier C) ⊆ G_J.locus := by
        obtain ⟨-, -, -, hfr_loc, -, -, -⟩ := P'.cell_disk C hC
        exact fun w ⟨hw3, hwfr⟩ ↦ hloc_DS_sub_GJ
          ⟨hw3, hfr_loc hwfr, hC_D ((P'.isClosed_cell hC).closure_eq ▸ hwfr.1)⟩
      have hN_inter_K : N ∩ toC (frontier C) = N ∩ toC e_S := Subset.antisymm
        (fun w ⟨hwN, hwK⟩ ↦ hN_inter_GJ ▸ ⟨hwN, hfrC_sub_GJ hwK⟩)
        (fun w ⟨hwN, hwe⟩ ↦ ⟨hwN, he_frC hwe⟩)
      have hN_sdiff_e : N \ toC e_S = A_in ∪ A_out := by
        have hEq : N \ toC e_S = N \ toC (frontier C) := by
          ext w; simp only [mem_sdiff]; constructor
          · rintro ⟨hwN, hne⟩; exact ⟨hwN, fun hK ↦ hne (hN_inter_K.subset ⟨hwN, hK⟩).2⟩
          · rintro ⟨hwN, hnK⟩; exact ⟨hwN, fun hwe ↦ hnK (he_frC hwe)⟩
        rw [hEq, hN_sdiff]
      have hAout_sub_I : A_out ⊆ I_ℂ := fun w hw ↦ by
        have hmem : w ∈ N \ toC e_S := hN_sdiff_e.symm ▸ Or.inr hw
        by_contra hni; exact disjoint_left.mp hN_disj hmem.1 (Or.inr hni)
      have hAout_disj_GJ : Disjoint A_out G_J.locus := by
        rw [disjoint_left]; intro w hwA hwloc
        have hmem : w ∈ N \ toC e_S := hN_sdiff_e.symm ▸ Or.inr hwA
        exact hmem.2 (hN_inter_GJ.subset ⟨hmem.1, hwloc⟩).2
      refine ⟨N, A_in, A_out, hN_open, hzN, hN_inter_GJ, hAin_open, hAin_conn,
        disjoint_left.mpr fun w hwI' hwU ↦ by
          have hwint : w ∈ toC (interior C) := hintC.symm ▸ hAin_sub hwI'
          exact hwU.2 ⟨hwint.1, P'.carrier_def.symm ▸
            mem_iUnion₂.mpr ⟨C, hC, interior_subset hwint.2⟩⟩,
        hAout_open, hAout_conn, hAout_disj_GJ, hAout_sub_I, hA_disj, hN_sdiff_e,
        fun w hw ↦ hcl_both w (hN_inter_K.symm ▸ hw), ?_⟩
      intro e_S' heS' he_eq' C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂
      have heS_eq : e_S = e_S' := by
        have hzeS' : ψ ⟨z, hze.1⟩ ∈ e_S' := (he_eq' ▸ hze).2
        have hznv : ψ ⟨z, hze.1⟩ ∉ (P'.graph.verts : Set S) := fun hv' ↦
          hzv (hV_in_sub ⟨hze.1, hv', heS_D hze.2⟩)
        by_contra hne'
        exact hznv (P'.graph.edge_disj e_S heS e_S' heS' hne' ⟨hze.2, hzeS'⟩)
      rcases heS_eq with rfl
      have hex_other : ∃ C' ∈ P'.cells, C' ≠ C ∧ e_S ⊆ C' := by
        by_cases h1 : C₁ = C
        · exact ⟨C₂, hC₂, h1 ▸ hC₁₂.symm, he₂⟩
        · exact ⟨C₁, hC₁, h1, he₁⟩
      obtain ⟨C', hC', hC'ne, heC'⟩ := hex_other
      have hC'D : C' ⊆ D_S := (hcell_dich C' hC').resolve_right fun hdisj ↦ by
        have hcl := P'.closure_interior_cell hC'
        have hzIS : ψ ⟨z, hze.1⟩ ∈ I_S := ⟨⟨z, hze.1⟩, hzI, rfl⟩
        obtain ⟨y, hyI, hyint⟩ :=
          _root_.mem_closure_iff.mp (hcl.symm ▸ heC' hze.2) I_S hIS_open hzIS
        exact disjoint_left.mp hdisj hyint (hIS_sub_DS hyI)
      have hC'in : C' ∈ cells_in := Finset.mem_filter.mpr ⟨hC', hC'D⟩
      obtain ⟨hJC', hintC', -, hclC'⟩ := htoC_cell_jordan C' hC'in
      have hz_cl_C' : z ∈ closure (toC (interior C')) := by
        rw [_root_.mem_closure_iff]; intro U hU hzU
        let U_S : Set S := ψ '' {x : ball (0 : ℂ) 3 | (x : ℂ) ∈ U}
        have hUS_open : IsOpen U_S := hψ_open _ (hU.preimage continuous_subtype_val)
        obtain ⟨y, hyUS, hyint⟩ := _root_.mem_closure_iff.mp
          ((P'.closure_interior_cell hC').symm ▸ heC' hze.2) U_S hUS_open ⟨⟨z, hze.1⟩, hzU, rfl⟩
        obtain ⟨w, hwU, rfl⟩ := hyUS; exact ⟨(w : ℂ), hwU, w.2, hyint⟩
      obtain ⟨y, hyN, hyC'⟩ := _root_.mem_closure_iff.mp hz_cl_C' N hN_open hzN
      have hy_ne : y ∉ toC e_S := fun hye ↦ by
        obtain ⟨-, -, -, -, -, -, hdC'⟩ := P'.cell_disk C' hC'
        exact disjoint_left.mp hdC' hyC'.2
          (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_S, heS, hye.2⟩)
      have hyAout : y ∈ A_out :=
        (show y ∈ A_in ∪ A_out from hN_sdiff_e ▸ ⟨hyN, hy_ne⟩).resolve_left fun hyAin ↦ by
          have hyC : y ∈ toC (interior C) := hintC.symm ▸ hAin_sub hyAin
          obtain ⟨-, -, -, -, -, -, hdC⟩ := P'.cell_disk C hC
          exact disjoint_left.mp hdC hyC.2
            (P'.cell_disj C hC C' hC' hC'ne.symm ⟨interior_subset hyC.2, interior_subset hyC'.2⟩)
      have hAout_sub_C' : A_out ⊆ toC (interior C') := by
        have hcov : A_out ⊆ toC (interior C') ∪ (toC C')ᶜ := fun w hw ↦ by
          by_cases h1 : w ∈ toC C'
          · left; by_contra hni
            obtain ⟨-, -, -, hfrC', -, -, -⟩ := P'.cell_disk C' hC'
            exact disjoint_left.mp hAout_disj_GJ hw (hloc_DS_sub_GJ
              ⟨h1.1, hfrC' ⟨(P'.isClosed_cell hC').closure_eq.symm ▸ h1.2, fun hi ↦ hni ⟨h1.1, hi⟩⟩,
               hC'D h1.2⟩)
          · exact Or.inr h1
        by_contra hnot
        obtain ⟨w, hwA, hwn⟩ := not_subset.mp hnot
        have hw2 : w ∈ (toC C')ᶜ := (hcov hwA).resolve_left hwn
        obtain ⟨u, -, hu1, hu2⟩ := hAout_conn.isPreconnected (toC (interior C')) (toC C')ᶜ
          (hintC'.symm ▸ hJC'.isOpen_jordanInside) hclC'.isOpen_compl hcov
          ⟨y, hyAout, hyC'⟩ ⟨w, hwA, hw2⟩
        exact hu2 ⟨hu1.1, interior_subset hu1.2⟩
      exact disjoint_left.mpr fun w hwA hwU ↦ hwU.2
        ⟨(hAout_sub_C' hwA).1, P'.carrier_def.symm ▸
          mem_iUnion₂.mpr ⟨C', hC', interior_subset (hAout_sub_C' hwA).2⟩⟩
  -- Step 3: Every connected component `U` of `U_rem` is a `PlanarDomain` with boundary a subgraph
  -- of `G_J`, and distinct components have disjoint boundary edge sets.
  have hcomp_props : ∀ x ∈ U_rem,
      let U := connectedComponentIn U_rem x
      IsOpen U ∧ IsBounded U ∧ IsConnected U ∧ frontier U ⊆ G_J.locus ∧
      (∀ e ∈ G_J.edges, e ⊆ frontier U ∨ Disjoint (e \ (G_J.verts : Set ℂ)) (frontier U)) ∧
      (∀ e ∈ G_J.edges, e ⊆ frontier U →
        ∀ y ∈ U_rem, e ⊆ frontier (connectedComponentIn U_rem y) →
          connectedComponentIn U_rem y = U) ∧
      (∀ e ∈ G_J.edges, ∀ z ∈ e \ (G_J.verts : Set ℂ), z ∉ interior (U ∪ e)) ∧
      (∀ v ∈ G_J.verts, v ∈ frontier U → ∃ e ∈ G_J.edges, e ⊆ frontier U ∧ v ∈ e) ∧
      (∀ e ∈ G_J.edges, e ⊆ frontier U → ∀ e_S ∈ P'.graph.edges, e = toC e_S →
        ∀ C₁ ∈ P'.cells, ∀ C₂ ∈ P'.cells, C₁ ≠ C₂ → e_S ⊆ C₁ → e_S ⊆ C₂ → False) := by
    intro x hx U
    have hU_sub : U ⊆ U_rem := connectedComponentIn_subset U_rem x
    have hU_open : IsOpen U := hU_rem_open.connectedComponentIn
    have hU_bdd : IsBounded U := hU_rem_bdd.subset hU_sub
    have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hx
    have hU_fr_sub : frontier U ⊆ G_J.locus := by
      intro w ⟨hwcl, hwnint⟩
      have hwnU : w ∉ U := hU_open.interior_eq ▸ hwnint
      have hwnUrem : w ∉ U_rem := fun hwR ↦ by
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_rem_open w hwR
        obtain ⟨y, hyB, hyU⟩ := _root_.mem_closure_iff.mp hwcl _ isOpen_ball (mem_ball_self hr_pos)
        have hB_sub_U : ball w r ⊆ U := by
          have hcc_eq : U = connectedComponentIn U_rem y := connectedComponentIn_eq hyU
          rw [hcc_eq]
          exact (convex_ball w r).isPreconnected.subset_connectedComponentIn hyB hr_sub
        exact hwnU (hB_sub_U (mem_ball_self hr_pos))
      exact hfr_U_rem ⟨closure_mono hU_sub hwcl, hU_rem_open.interior_eq.symm ▸ hwnUrem⟩
    have hAfree_of_fr : ∀ e ∈ G_J.edges, ∀ z ∈ e \ (G_J.verts : Set ℂ),
        ∀ N A_blk A_free : Set ℂ,
          IsOpen N → z ∈ N → IsConnected A_free → Disjoint A_free G_J.locus →
          Disjoint A_blk U_rem → N \ e = A_blk ∪ A_free → z ∈ closure A_free →
          (z ∈ frontier U → A_free ⊆ U) ∧ (z ∉ frontier U → Disjoint A_free U) := by
      intro e he z hz N A_blk A_free hN_open hzN hAf_conn hAf_disj hAb_disj hNsdiff hz_cl_Af
      have hAf_dich : A_free ⊆ U ∨ Disjoint A_free U := by
        by_cases hhit : (A_free ∩ U).Nonempty
        · left
          obtain ⟨y, hyAf, hyU⟩ := hhit
          have hAf_sub_U : A_free ⊆ U_rem := by
            have hcov : A_free ⊆ U_rem ∪ (closure U_rem)ᶜ := fun w hw ↦ by
              by_cases h1 : w ∈ U_rem
              · exact Or.inl h1
              · right; intro hcl; exact disjoint_left.mp hAf_disj hw
                  (hfr_U_rem ⟨hcl, hU_rem_open.interior_eq.symm ▸ h1⟩)
            by_contra hnot
            obtain ⟨w, hwAf, hwnR⟩ := not_subset.mp hnot
            have hw2 : w ∈ (closure U_rem)ᶜ := (hcov hwAf).resolve_left hwnR
            obtain ⟨u, -, hu1, hu2⟩ := hAf_conn.isPreconnected U_rem (closure U_rem)ᶜ
              hU_rem_open isClosed_closure.isOpen_compl hcov ⟨y, hyAf, hU_sub hyU⟩ ⟨w, hwAf, hw2⟩
            exact hu2 (subset_closure hu1)
          have hcc_eq : U = connectedComponentIn U_rem y := connectedComponentIn_eq hyU
          rw [hcc_eq]
          exact hAf_conn.isPreconnected.subset_connectedComponentIn hyAf hAf_sub_U
        · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit))
      refine ⟨fun hzfr ↦ hAf_dich.resolve_right fun hdj ↦ ?_,
        fun hznfr ↦ hAf_dich.resolve_left fun hsub ↦ hznfr ⟨closure_mono hsub hz_cl_Af, ?_⟩⟩
      · obtain ⟨y, hyN, hyU⟩ := _root_.mem_closure_iff.mp hzfr.1 N hN_open hzN
        have hye : y ∉ e := fun h ↦ disjoint_left.mp hU_rem_disj_GJ (hU_sub hyU)
          (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, h⟩)
        rcases (hNsdiff ▸ ⟨hyN, hye⟩ : y ∈ A_blk ∪ A_free) with hyB | hyF
        · exact disjoint_left.mp hAb_disj hyB (hU_sub hyU)
        · exact disjoint_left.mp hdj hyF hyU
      · rw [hU_open.interior_eq]; intro hzU
        exact disjoint_left.mp hU_rem_disj_GJ (hU_sub hzU)
          (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz.1⟩)
    have hedge_dich_U : ∀ e ∈ G_J.edges,
        e ⊆ frontier U ∨ Disjoint (e \ (G_J.verts : Set ℂ)) (frontier U) := fun e he ↦ by
      by_cases hhit : ((e \ (G_J.verts : Set ℂ)) ∩ frontier U).Nonempty
      · left
        have hopen1 : IsOpen {z : ℂ | ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
            N ∩ (e \ (G_J.verts : Set ℂ)) ⊆ frontier U} := by
          rw [isOpen_iff_forall_mem_open]
          rintro z ⟨N, hN, hzN, hsub⟩; exact ⟨N, fun w hwN ↦ ⟨N, hN, hwN, hsub⟩, hN, hzN⟩
        have hopen2 : IsOpen {z : ℂ | ∃ N : Set ℂ, IsOpen N ∧ z ∈ N ∧
            Disjoint (N ∩ (e \ (G_J.verts : Set ℂ))) (frontier U)} := by
          rw [isOpen_iff_forall_mem_open]
          rintro z ⟨N, hN, hzN, hdj⟩; exact ⟨N, fun w hwN ↦ ⟨N, hN, hwN, hdj⟩, hN, hzN⟩
        have hcov : e \ (G_J.verts : Set ℂ) ⊆
            {z | ∃ N, IsOpen N ∧ z ∈ N ∧ N ∩ (e \ (G_J.verts : Set ℂ)) ⊆ frontier U} ∪
            {z | ∃ N, IsOpen N ∧ z ∈ N ∧
              Disjoint (N ∩ (e \ (G_J.verts : Set ℂ))) (frontier U)} := by
          intro z hz
          obtain ⟨N, A_blk, A_free, hN_open, hzN, _, _, _, hAb_disj, _, hAf_conn, hAf_disj, _, _,
            hNsdiff, hcl_both, _⟩ := hlocal_edge e he z hz
          obtain ⟨h_in, h_out⟩ := hAfree_of_fr e he z hz N A_blk A_free hN_open hzN hAf_conn
            hAf_disj hAb_disj hNsdiff (hcl_both z ⟨hzN, hz.1⟩).2
          by_cases hzfr : z ∈ frontier U
          · left; refine ⟨N, hN_open, hzN, fun w ⟨hwN, hwe, _⟩ ↦ ?_⟩
            refine ⟨closure_mono (h_in hzfr) (hcl_both w ⟨hwN, hwe⟩).2, ?_⟩
            rw [hU_open.interior_eq]; intro hwU
            exact disjoint_left.mp hU_rem_disj_GJ (hU_sub hwU)
              (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hwe⟩)
          · right; refine ⟨N, hN_open, hzN, disjoint_left.mpr fun w ⟨hwN, hwe, _⟩ hwfr ↦ ?_⟩
            obtain ⟨y, hyN, hyU⟩ := _root_.mem_closure_iff.mp hwfr.1 N hN_open hwN
            have hye : y ∉ e := fun h ↦ disjoint_left.mp hU_rem_disj_GJ (hU_sub hyU)
              (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, h⟩)
            rcases (hNsdiff ▸ ⟨hyN, hye⟩ : y ∈ A_blk ∪ A_free) with hyB | hyF
            · exact disjoint_left.mp hAb_disj hyB (hU_sub hyU)
            · exact disjoint_left.mp (h_out hzfr) hyF hyU
        have hsub_open : e \ (G_J.verts : Set ℂ) ⊆ frontier U := by
          intro z hz; by_contra hznfr
          obtain ⟨z₁, hz₁e, hz₁fr⟩ := hhit
          have hz₁_1 : z₁ ∈ {w | ∃ N, IsOpen N ∧ w ∈ N ∧
              N ∩ (e \ (G_J.verts : Set ℂ)) ⊆ frontier U} :=
            (hcov hz₁e).resolve_right fun ⟨N, _, hz₁N, hdj⟩ ↦
              disjoint_left.mp hdj ⟨hz₁N, hz₁e⟩ hz₁fr
          have hz_2 : z ∈ {w | ∃ N, IsOpen N ∧ w ∈ N ∧
              Disjoint (N ∩ (e \ (G_J.verts : Set ℂ))) (frontier U)} :=
            (hcov hz).resolve_left fun ⟨N, _, hzN, hsub⟩ ↦ hznfr (hsub ⟨hzN, hz⟩)
          obtain ⟨w, hwe, ⟨N₁, _, hwN₁, hsub₁⟩, ⟨N₂, _, hwN₂, hdj₂⟩⟩ :=
            (planarGraph_isConnected_edge_sdiff_verts G_J he).isPreconnected _ _ hopen1 hopen2 hcov
              ⟨z₁, hz₁e, hz₁_1⟩ ⟨z, hz, hz_2⟩
          exact disjoint_left.mp hdj₂ ⟨hwN₂, hwe⟩ (hsub₁ ⟨hwN₁, hwe⟩)
        rw [← G_J.closure_edge_sdiff_verts he]
        exact closure_minimal hsub_open isClosed_frontier
      · exact Or.inr (disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hhit))
    refine ⟨hU_open, hU_bdd, hU_conn, hU_fr_sub, hedge_dich_U, ?_, ?_, ?_, ?_⟩
    · intro e he heU y hyR heY
      obtain ⟨z, hz⟩ := G_J.edge_sdiff_verts_nonempty he
      obtain ⟨N, A_blk, A_free, hN_open, hzN, _, _, _, hAb_disj, _, hAf_conn, hAf_disj, _, _,
        hNsdiff, hcl_both, _⟩ := hlocal_edge e he z hz
      have hAf_sub_U : A_free ⊆ U :=
        (hAfree_of_fr e he z hz N A_blk A_free hN_open hzN hAf_conn hAf_disj hAb_disj
          hNsdiff (hcl_both z ⟨hzN, hz.1⟩).2).1 (heU hz.1)
      have hUy_hit : (A_free ∩ connectedComponentIn U_rem y).Nonempty := by
        obtain ⟨w, hwN, hwY⟩ := _root_.mem_closure_iff.mp (heY hz.1).1 N hN_open hzN
        have hwe : w ∉ e := fun h ↦ disjoint_left.mp hU_rem_disj_GJ
          (connectedComponentIn_subset U_rem y hwY)
          (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, h⟩)
        rcases (hNsdiff ▸ ⟨hwN, hwe⟩ : w ∈ A_blk ∪ A_free) with hwB | hwF
        · exact (disjoint_left.mp hAb_disj hwB (connectedComponentIn_subset U_rem y hwY)).elim
        · exact ⟨w, hwF, hwY⟩
      obtain ⟨w, hwAf, hwY⟩ := hUy_hit
      exact (connectedComponentIn_eq hwY).trans (connectedComponentIn_eq (hAf_sub_U hwAf)).symm
    · intro e he z hz hz_int
      obtain ⟨N, A_blk, A_free, _, hzN, _, _, _, hAb_disj, _, _, _, _, _, hNsdiff,
        hcl_both, _⟩ := hlocal_edge e he z hz
      obtain ⟨w, hw_int, hwB⟩ := _root_.mem_closure_iff.mp (hcl_both z ⟨hzN, hz.1⟩).1
        (interior (U ∪ e)) isOpen_interior hz_int
      rcases interior_subset hw_int with hwU | hwe
      · exact disjoint_left.mp hAb_disj hwB (hU_sub hwU)
      · exact (show w ∈ N \ e from hNsdiff.symm ▸ Or.inl hwB).2 hwe
    · intro v hvV hvfr
      by_contra hno
      push Not at hno
      let F_v : Set ℂ := ((G_J.verts.erase v : Finset ℂ) : Set ℂ) ∪
        ⋃ e ∈ G_J.edges.filter (v ∉ ·), e
      have hFv_cl : IsClosed F_v :=
        (Finset.finite_toSet _).isClosed.union
          (isClosed_biUnion_finset fun e he ↦ G_J.isClosed_edge (Finset.mem_filter.mp he).1)
      have hv_nFv : v ∉ F_v := by
        rintro (h1 | h2)
        · exact (Finset.mem_erase.mp (Finset.mem_coe.mp h1)).1 rfl
        · obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp h2
          exact (Finset.mem_filter.mp he).2 hve
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hFv_cl.isOpen_compl v hv_nFv
      have hdisj_fr : Disjoint (ball v r \ {v}) (frontier U) := by
        rw [disjoint_left]; intro w ⟨hwB, hwv⟩ hwfr
        have hwloc : w ∈ G_J.locus := hU_fr_sub hwfr
        rw [G_J.locus_def] at hwloc
        obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hwloc
        have hw_nv : w ∉ (G_J.verts : Set ℂ) := fun hwV ↦
          hr_sub hwB (Or.inl (Finset.mem_coe.mpr
            (Finset.mem_erase.mpr ⟨hwv, Finset.mem_coe.mp hwV⟩)))
        have hve : v ∈ e := by_contra fun hnv ↦
          hr_sub hwB (Or.inr (mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hnv⟩, hwe⟩))
        have hed := (hedge_dich_U e he).resolve_left fun hsub ↦ hno e he hsub hve
        exact disjoint_left.mp hed ⟨hwe, hw_nv⟩ hwfr
      obtain ⟨y, hyB, hyU⟩ := _root_.mem_closure_iff.mp hvfr.1 (ball v r) isOpen_ball
        (mem_ball_self hr_pos)
      have hyv : y ≠ v := fun hEq ↦ disjoint_left.mp hU_rem_disj_GJ (hU_sub hyU)
        (hEq ▸ G_J.verts_subset_locus hvV)
      have hB_sub_U : ball v r \ {v} ⊆ U := by
        have hcov : ball v r \ {v} ⊆ U ∪ (closure U)ᶜ := fun w hw ↦ by
          by_cases h1 : w ∈ U
          · exact Or.inl h1
          · right; intro hcl
            exact disjoint_left.mp hdisj_fr hw ⟨hcl, hU_open.interior_eq.symm ▸ h1⟩
        by_contra hnot
        obtain ⟨w, hwB, hwnU⟩ := not_subset.mp hnot
        have hw2 : w ∈ (closure U)ᶜ := (hcov hwB).resolve_left hwnU
        obtain ⟨u, -, hu1, hu2⟩ := (isConnected_ball_sdiff_singleton_plane v hr_pos).isPreconnected
          U (closure U)ᶜ hU_open isClosed_closure.isOpen_compl hcov ⟨y, ⟨hyB, hyv⟩, hyU⟩
          ⟨w, hwB, hw2⟩
        exact hu2 (subset_closure hu1)
      obtain ⟨e, he, hve⟩ := G_J.vert_mem_edge v hvV
      obtain ⟨w, hwB, hwe, hwnv⟩ := _root_.mem_closure_iff.mp
        ((G_J.closure_edge_sdiff_verts he).symm ▸ hve) (ball v r) isOpen_ball (mem_ball_self hr_pos)
      have hwv : w ≠ v := fun hEq ↦ hwnv (hEq ▸ hvV)
      exact disjoint_left.mp hU_rem_disj_GJ (hU_sub (hB_sub_U ⟨hwB, hwv⟩))
        (G_J.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hwe⟩)
    · intro e he heU e_S heS he_eq C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂
      obtain ⟨z, hz⟩ := G_J.edge_sdiff_verts_nonempty he
      obtain ⟨N, A_blk, A_free, hN_open, hzN, _, _, _, hAb_disj, _, hAf_conn, hAf_disj, _, _,
        hNsdiff, hcl_both, htwo_ex⟩ := hlocal_edge e he z hz
      have hAf_sub_U : A_free ⊆ U :=
        (hAfree_of_fr e he z hz N A_blk A_free hN_open hzN hAf_conn hAf_disj hAb_disj
          hNsdiff (hcl_both z ⟨hzN, hz.1⟩).2).1 (heU hz.1)
      have hAf_disj_R : Disjoint A_free U_rem :=
        htwo_ex e_S heS he_eq C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂
      obtain ⟨w, hwAf⟩ := hAf_conn.nonempty
      exact disjoint_left.mp hAf_disj_R hwAf (hU_sub (hAf_sub_U hwAf))
  -- Step 4: Package each connected component `U` as a `PlanarDomain` and extract a finite list!
  let mkDomain : ∀ x : ℂ, x ∈ U_rem → PlanarDomain := fun x hx ↦
    let U := connectedComponentIn U_rem x
    have hp := hcomp_props x hx
    let E_U : Finset (Set ℂ) := G_J.edges.filter (· ⊆ frontier U)
    let V_U : Finset ℂ := G_J.verts.filter (· ∈ frontier U)
    let G_U : PlanarGraph :=
      { verts := V_U
        edges := E_U
        edge_arc := fun e he ↦ by
          obtain ⟨heGJ, hefr⟩ := Finset.mem_filter.mp he
          obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hγV⟩ := G_J.edge_arc e heGJ
          refine ⟨a, Finset.mem_filter.mpr ⟨haV, hefr γ.source_mem_range⟩,
            b, Finset.mem_filter.mpr ⟨hbV, hefr γ.target_mem_range⟩, hab, γ, hγ, rfl, ?_⟩
          ext w; simp only [mem_inter_iff, V_U, Finset.coe_filter, mem_ofPred_eq]
          exact ⟨fun ⟨hwγ, hwV, _⟩ ↦ hγV.subset ⟨hwγ, hwV⟩,
            fun hw ↦ ⟨(hγV.symm.subset hw).1, (hγV.symm.subset hw).2, hefr (hγV.symm.subset hw).1⟩⟩
        edge_disj := fun e₁ he₁ e₂ he₂ hne ↦ by
          obtain ⟨he₁GJ, he₁fr⟩ := Finset.mem_filter.mp he₁
          obtain ⟨he₂GJ, _⟩ := Finset.mem_filter.mp he₂
          intro w ⟨hw1, hw2⟩
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨G_J.edge_disj e₁ he₁GJ e₂ he₂GJ hne ⟨hw1, hw2⟩, he₁fr hw1⟩)
        vert_mem_edge := fun v hv ↦ by
          obtain ⟨hvV, hvfr⟩ := Finset.mem_filter.mp hv
          obtain ⟨e, heGJ, hefr, hve⟩ := hp.2.2.2.2.2.2.2.1 v hvV hvfr
          exact ⟨e, Finset.mem_filter.mpr ⟨heGJ, hefr⟩, hve⟩ }
    { graph := G_U
      region := U
      isOpen_region := hp.1
      isBounded_region := hp.2.1
      isConnected_region := hp.2.2.1
      frontier_eq := by
        ext w; constructor
        · intro hwfr
          have hwloc : w ∈ G_J.locus := hp.2.2.2.1 hwfr
          by_cases hwV : w ∈ (G_J.verts : Set ℂ)
          · exact G_U.verts_subset_locus (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hwV, hwfr⟩)
          · rw [G_J.locus_def] at hwloc
            obtain ⟨e, heGJ, hwe⟩ := mem_iUnion₂.mp hwloc
            have hefr : e ⊆ frontier U := (hp.2.2.2.2.1 e heGJ).resolve_right fun hdj ↦
              disjoint_left.mp hdj ⟨hwe, hwV⟩ hwfr
            exact G_U.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨heGJ, hefr⟩, hwe⟩
        · intro hwloc
          rw [G_U.locus_def] at hwloc
          obtain ⟨e, heU, hwe⟩ := mem_iUnion₂.mp hwloc
          exact (Finset.mem_filter.mp heU).2 hwe
      one_sided := fun e he z ⟨hze, hzv⟩ ↦ by
        obtain ⟨heGJ, hefr⟩ := Finset.mem_filter.mp he
        have hzvGJ : z ∉ (G_J.verts : Set ℂ) := fun h ↦
          hzv (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp h, hefr hze⟩))
        exact hp.2.2.2.2.2.2.1 e heGJ z ⟨hze, hzvGJ⟩ }
  let CompSet : Set (Set ℂ) := (fun x : U_rem ↦ connectedComponentIn U_rem x.1) '' univ
  have hComp_fin : CompSet.Finite := by
    have hex_edge : ∀ U ∈ CompSet, ∃ e ∈ G_J.edges, e ⊆ frontier U := by
      rintro U ⟨⟨x, hx⟩, -, rfl⟩
      have hp := hcomp_props x hx
      obtain ⟨w, hwfr⟩ := frontier_nonempty_of_isOpen_isBounded hp.1 hp.2.1 hp.2.2.1.nonempty
      have hwloc : w ∈ G_J.locus := hp.2.2.2.1 hwfr
      by_cases hwV : w ∈ (G_J.verts : Set ℂ)
      · obtain ⟨e, he, hefr, _⟩ := hp.2.2.2.2.2.2.2.1 w (Finset.mem_coe.mp hwV) hwfr
        exact ⟨e, he, hefr⟩
      · rw [G_J.locus_def] at hwloc
        obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hwloc
        exact ⟨e, he, (hp.2.2.2.2.1 e he).resolve_right fun hdj ↦
          disjoint_left.mp hdj ⟨hwe, hwV⟩ hwfr⟩
    choose f hf_mem hf_sub using hex_edge
    let g : Set ℂ → Set ℂ := fun U ↦ if h : U ∈ CompSet then f U h else ∅
    have hg_mem : ∀ U (hU : U ∈ CompSet), g U = f U hU := fun U hU ↦
      dite_eq_left_of_eq_true (eq_true hU)
    refine Set.Finite.of_finite_image (f := g)
      (G_J.edges.finite_toSet.subset (by
        rintro _ ⟨U, hU, rfl⟩; rw [hg_mem U hU]; exact hf_mem U hU)) ?_
    intro U₁ hU₁ U₂ hU₂ hEq
    have hEq' : f U₁ hU₁ = f U₂ hU₂ := by rwa [hg_mem U₁ hU₁, hg_mem U₂ hU₂] at hEq
    have hex1 : ∃ x₁ ∈ U_rem, connectedComponentIn U_rem x₁ = U₁ := by
      obtain ⟨⟨x₁, hx₁⟩, -, h⟩ := hU₁; exact ⟨x₁, hx₁, h⟩
    have hex2 : ∃ x₂ ∈ U_rem, connectedComponentIn U_rem x₂ = U₂ := by
      obtain ⟨⟨x₂, hx₂⟩, -, h⟩ := hU₂; exact ⟨x₂, hx₂, h⟩
    obtain ⟨x₁, hx₁, h1eq⟩ := hex1
    obtain ⟨x₂, hx₂, h2eq⟩ := hex2
    have he1s : f U₁ hU₁ ⊆ frontier (connectedComponentIn U_rem x₁) := h1eq.symm ▸ hf_sub U₁ hU₁
    have he2s : f U₁ hU₁ ⊆ frontier (connectedComponentIn U_rem x₂) := by
      rw [h2eq, hEq']; exact hf_sub U₂ hU₂
    rw [← h1eq, ← h2eq]
    exact ((hcomp_props x₁ hx₁).2.2.2.2.2.1 (f U₁ hU₁) (hf_mem U₁ hU₁) he1s x₂ hx₂ he2s).symm
  let CompFin : Finset (Set ℂ) := hComp_fin.toFinset
  let m : ℕ := CompFin.card
  let eComp : Fin m ≃ CompFin := CompFin.equivFin.symm
  have hrep : ∀ i : Fin m, ∃ x : ℂ, ∃ hx : x ∈ U_rem, connectedComponentIn U_rem x = (eComp i).1 :=
    fun i ↦ by
      have hmem : (eComp i).1 ∈ CompSet := hComp_fin.mem_toFinset.mp (eComp i).2
      obtain ⟨⟨x, hx⟩, -, hEq⟩ := hmem
      exact ⟨x, hx, hEq⟩
  choose repX hrepX hrepEq using hrep
  let D : Fin m → PlanarDomain := fun i ↦ mkDomain (repX i) (hrepX i)
  let Δ : ∀ i : Fin m, PlanarDiskDecomp (D i) := fun i ↦ Classical.choice (D i).exists_disk_decomp
  refine ⟨J_ℂ, P', G_J, m, D, Δ, hJ, hcb1_in, hfill_ball2, hP'_car, hGJ_locus_sub,
    hcell_dich, hedge_dich_D, hedge_in_GJ, hGJ_edge_dich, hGJ_verts_inter, ?_, ?_, ?_, ?_, ?_⟩
  · ext w; simp only [mem_iUnion]; constructor
    · rintro ⟨i, hw⟩; exact connectedComponentIn_subset U_rem (repX i) hw
    · intro hw
      have hmem : connectedComponentIn U_rem w ∈ CompFin :=
        hComp_fin.mem_toFinset.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩
      let i : Fin m := eComp.symm ⟨connectedComponentIn U_rem w, hmem⟩
      have hEq : connectedComponentIn U_rem (repX i) = connectedComponentIn U_rem w :=
        (hrepEq i).trans (congrArg Subtype.val (eComp.apply_symm_apply _))
      refine ⟨i, ?_⟩
      change w ∈ connectedComponentIn U_rem (repX i)
      rw [hEq]; exact mem_connectedComponentIn hw
  · intro i j hij
    rw [disjoint_left]; intro w hwi hwj
    have hEq : connectedComponentIn U_rem (repX i) = connectedComponentIn U_rem (repX j) :=
      (connectedComponentIn_eq hwi).trans (connectedComponentIn_eq hwj).symm
    exact hij (eComp.injective (Subtype.ext ((hrepEq i).symm.trans (hEq.trans (hrepEq j)))))
  · intro i
    exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
  · intro i j hij
    rw [Finset.disjoint_left]; intro e hei hej
    obtain ⟨heGJ, hefri⟩ := Finset.mem_filter.mp hei
    obtain ⟨_, hefrj⟩ := Finset.mem_filter.mp hej
    have hEq : connectedComponentIn U_rem (repX j) = connectedComponentIn U_rem (repX i) :=
      (hcomp_props (repX i) (hrepX i)).2.2.2.2.2.1 e heGJ hefri (repX j) (hrepX j) hefrj
    exact hij (eComp.injective (Subtype.ext ((hrepEq i).symm.trans (hEq.symm.trans (hrepEq j)))))
  · intro i e he e_S heS he_eq C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂
    obtain ⟨heGJ, hefr⟩ := Finset.mem_filter.mp he
    exact (hcomp_props (repX i) (hrepX i)).2.2.2.2.2.2.2.2 e heGJ hefr e_S heS he_eq
      C₁ hC₁ C₂ hC₂ hC₁₂ he₁ he₂

end Homeomorph.MappingClassGroup
