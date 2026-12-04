module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartFill
public import PaperLib.Topology.SurfaceMappingClass.SurfaceChartTools

import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies

/-!
# Closed Surface Topological Disk Decomposition

This module proves the single-chart inductive extension theorem and the global closed-surface
topological disk-decomposition theorem (the first half of Radó's triangulation theorem for compact
topological 2-manifolds, completely under standard Lean axioms without any megatheorems):

1. `pushPlanarGraph`: pushes any `PlanarGraph` lying inside `ball (0 : ℂ) 3` forward along a
   coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3` into a `SurfaceGraph S`.
2. `SurfaceDiskPatch.exists_extend_chart`: given any `SurfaceDiskPatch S` `P` and any coordinate
   chart `φ : V ≃ₜ ball (0 : ℂ) 3`, refines `P` and glues in the planar disk decompositions of
   the uncovered components of `TauCeti.jordanInside J_ℂ` (from `SurfaceChartFill.lean`), yielding
   a `SurfaceDiskPatch S` `P_ext` covering both `P.carrier` and `φ⁻¹(closedBall 0 1)`.
3. `exists_surfaceDiskPatch_univ`: every nonempty compact Hausdorff topological 2-manifold `S`
   admits a finite topological disk decomposition `P : SurfaceDiskPatch S` with
   `P.carrier = Set.univ` (in which every edge lies in exactly two distinct closed topological
   disk cells).

## Main Results

- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_extend_chart`
- `Homeomorph.MappingClassGroup.exists_surfaceDiskPatch_univ`
- `Homeomorph.MappingClassGroup.exists_surfaceDiskPatch_two_cells`
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Pushing a Planar Graph Forward Through a Coordinate Chart -/

/-- Pushes a `PlanarGraph` `G` whose locus lies inside `ball (0 : ℂ) 3` forward through a
coordinate chart `φ : V ≃ₜ ball (0 : ℂ) 3` to obtain a `SurfaceGraph S`. -/
noncomputable def pushPlanarGraph {S : Type*} [TopologicalSpace S] {V : Set S}
    (φ : V ≃ₜ ball (0 : ℂ) 3) (G : PlanarGraph) (hG : G.locus ⊆ ball (0 : ℂ) 3) :
    SurfaceGraph S := by
  classical
  let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
  let fromC : Set ℂ → Set S := fun B ↦ ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ B}
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  let verts_S : Finset S := G.verts.attach.image fun v ↦ ψ ⟨v.1, hG (G.verts_subset_locus v.2)⟩
  let edges_S : Finset (Set S) := G.edges.image fromC
  have hverts_eq : (verts_S : Set S) = fromC (G.verts : Set ℂ) := by
    ext x; simp only [verts_S, fromC, Finset.coe_image, Finset.coe_attach, mem_image,
      Subtype.exists, mem_univ, true_and, mem_ofPred_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, hG (G.verts_subset_locus hv), hv, rfl⟩
    · rintro ⟨w, _, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  refine
    { verts := verts_S
      edges := edges_S
      edge_arc := fun e he ↦ by
        obtain ⟨e_ℂ, heC, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨a, haV, b, hbV, hab, γ, hγ_inj, hγ_r, hγV⟩ := G.edge_arc e_ℂ heC
        have heC_ball : e_ℂ ⊆ ball (0 : ℂ) 3 := fun w hw ↦
          hG (G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hw⟩)
        let aS : S := ψ ⟨a, hG (G.verts_subset_locus haV)⟩
        let bS : S := ψ ⟨b, hG (G.verts_subset_locus hbV)⟩
        let γS : Path aS bS :=
          { toFun := fun t ↦ ψ ⟨γ t, heC_ball (hγ_r ▸ mem_range_self t)⟩
            continuous_toFun := hψ_cont.comp (γ.continuous.subtype_mk _)
            source' := by dsimp [aS]; congr 1; exact Subtype.ext γ.source
            target' := by dsimp [bS]; congr 1; exact Subtype.ext γ.target }
        have hγS_r : range γS = fromC e_ℂ := by
          ext x; constructor
          · rintro ⟨t, rfl⟩
            exact ⟨⟨γ t, heC_ball (hγ_r ▸ mem_range_self t)⟩, hγ_r ▸ mem_range_self t, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨t, ht⟩ : (z : ℂ) ∈ range γ := hγ_r.symm ▸ hz
            exact ⟨t, congrArg ψ (Subtype.ext ht)⟩
        refine ⟨aS, Finset.mem_image.mpr ⟨⟨a, haV⟩, Finset.mem_attach _ _, rfl⟩,
          bS, Finset.mem_image.mpr ⟨⟨b, hbV⟩, Finset.mem_attach _ _, rfl⟩,
          fun h ↦ hab (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj h)),
          γS, fun s t h ↦ hγ_inj (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj h)),
          hγS_r, ?_⟩
        rw [hverts_eq]; ext x; constructor
        · rintro ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
          have hz := hψ_inj hEq
          have hmem : (z₁ : ℂ) ∈ ({a, b} : Set ℂ) := hγV.subset ⟨hz₁, hz ▸ hz₂⟩
          rcases hmem with h1 | h2
          · left; exact congrArg ψ (Subtype.ext h1)
          · right; exact congrArg ψ (Subtype.ext h2)
        · rintro (rfl | rfl)
          · exact ⟨⟨⟨a, hG (G.verts_subset_locus haV)⟩, hγ_r ▸ γ.source_mem_range, rfl⟩,
              ⟨⟨a, hG (G.verts_subset_locus haV)⟩, haV, rfl⟩⟩
          · exact ⟨⟨⟨b, hG (G.verts_subset_locus hbV)⟩, hγ_r ▸ γ.target_mem_range, rfl⟩,
              ⟨⟨b, hG (G.verts_subset_locus hbV)⟩, hbV, rfl⟩⟩
      edge_disj := fun e₁ he₁ e₂ he₂ hne ↦ by
        obtain ⟨e₁C, h1, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨e₂C, h2, rfl⟩ := Finset.mem_image.mp he₂
        have hneC : e₁C ≠ e₂C := fun h ↦ hne (congrArg fromC h)
        rw [hverts_eq]
        rintro x ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
        have hz := hψ_inj hEq
        exact ⟨z₁, G.edge_disj e₁C h1 e₂C h2 hneC ⟨hz₁, hz ▸ hz₂⟩, rfl⟩
      vert_mem_edge := fun v hv ↦ by
        obtain ⟨⟨w, hwV⟩, -, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨e_ℂ, heC, hwe⟩ := G.vert_mem_edge w hwV
        exact ⟨fromC e_ℂ, Finset.mem_image_of_mem _ heC,
          ⟨⟨w, hG (G.verts_subset_locus hwV)⟩, hwe, rfl⟩⟩ }

/-- Vertex set of `pushPlanarGraph φ G hG`. -/
theorem pushPlanarGraph_verts {S : Type*} [TopologicalSpace S] {V : Set S}
    (φ : V ≃ₜ ball (0 : ℂ) 3) (G : PlanarGraph) (hG : G.locus ⊆ ball (0 : ℂ) 3) :
    ((pushPlanarGraph φ G hG).verts : Set S) =
      (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ (G.verts : Set ℂ)} := by
  classical
  ext x; simp only [pushPlanarGraph, Finset.coe_image, Finset.coe_attach, mem_image,
    Subtype.exists, mem_univ, true_and, mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩; exact ⟨v, hG (G.verts_subset_locus hv), hv, rfl⟩
  · rintro ⟨w, _, hw, rfl⟩; exact ⟨w, hw, rfl⟩

/-- Edge set of `pushPlanarGraph φ G hG`. -/
theorem pushPlanarGraph_edges {S : Type*} [TopologicalSpace S] {V : Set S}
    (φ : V ≃ₜ ball (0 : ℂ) 3) (G : PlanarGraph) (hG : G.locus ⊆ ball (0 : ℂ) 3) :
    (pushPlanarGraph φ G hG).edges =
      G.edges.image (fun B ↦ (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ B}) := by
  classical
  rfl

/-- Locus of `pushPlanarGraph φ G hG`. -/
theorem pushPlanarGraph_locus {S : Type*} [TopologicalSpace S] {V : Set S}
    (φ : V ≃ₜ ball (0 : ℂ) 3) (G : PlanarGraph) (hG : G.locus ⊆ ball (0 : ℂ) 3) :
    (pushPlanarGraph φ G hG).locus =
      (fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ G.locus} := by
  classical
  rw [SurfaceGraph.locus_def, pushPlanarGraph_edges, G.locus_def]
  ext x; simp only [mem_iUnion, Finset.mem_image, exists_prop, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨e_ℂ, heC, rfl⟩, z, hze, rfl⟩
    exact ⟨z, ⟨e_ℂ, heC, hze⟩, rfl⟩
  · rintro ⟨z, ⟨e_ℂ, heC, hze⟩, rfl⟩
    exact ⟨_, ⟨e_ℂ, heC, rfl⟩, z, hze, rfl⟩

/-! ### 2. Single-Chart Inductive Extension of a `SurfaceDiskPatch` -/

/-- Given any `SurfaceDiskPatch` `P` on a Hausdorff space `S` and any coordinate chart
`φ : V ≃ₜ ball (0 : ℂ) 3`, extends `P` (after refining `P` along the shortcut Jordan curve and
gluing in the planar disk decompositions of the uncovered remainder components) to a
`SurfaceDiskPatch` `P_ext` whose carrier contains both `P.carrier` and `φ⁻¹(closedBall 0 1)`. -/
theorem SurfaceDiskPatch.exists_extend_chart {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {V : Set S} (hV_open : IsOpen V) (φ : V ≃ₜ ball (0 : ℂ) 3) :
    ∃ P_ext : SurfaceDiskPatch S,
      P.carrier ⊆ P_ext.carrier ∧
      ((fun z : ball (0 : ℂ) 3 ↦ (φ.symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ closedBall (0 : ℂ) 1}) ⊆ P_ext.carrier := by
  classical
  let ψ : ball (0 : ℂ) 3 → S := fun z ↦ (φ.symm z : S)
  let toC : Set S → Set ℂ := fun A ↦ {w : ℂ | ∃ h : w ∈ ball (0 : ℂ) 3, ψ ⟨w, h⟩ ∈ A}
  let fromC : Set ℂ → Set S := fun B ↦ ψ '' {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ B}
  have hψ_cont : Continuous ψ := continuous_subtype_val.comp φ.symm.continuous
  have hψ_inj : Injective ψ := fun z₁ z₂ h ↦ φ.symm.injective (Subtype.ext h)
  have hψ_open : IsOpenMap ψ :=
    (hV_open.isOpenEmbedding_subtypeVal.isOpenMap).comp φ.symm.isOpenMap
  obtain ⟨J_ℂ, P', G_J, m, D, Δ, hJ, hcb1_in, hfill_ball2, hP'_car, hGJ_locus_sub,
      hcell_dich, hedge_dich_D, hedge_in_GJ, hGJ_edge_dich, hGJ_verts_inter,
      hU_rem_un, hD_reg_disj, hD_sub_GJ, hD_edges_disj, hseam_one_cell⟩ :=
    P.exists_chart_rem_decomp hV_open φ
  have hfill_ball3 : TauCeti.filledHull J_ℂ ⊆ ball (0 : ℂ) 3 := fun z hz ↦
    mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp (hfill_ball2 hz)])
  let D_ℂ : Set ℂ := TauCeti.filledHull J_ℂ
  let I_ℂ : Set ℂ := TauCeti.jordanInside J_ℂ
  let D_S : Set S := fromC D_ℂ
  have hD_S_sub_V : D_S ⊆ V := by rintro _ ⟨z, _, rfl⟩; exact (φ.symm z).2
  have htoC_fromC : ∀ B : Set ℂ, B ⊆ ball (0 : ℂ) 3 → toC (fromC B) = B := fun B hB ↦ by
    ext w; constructor
    · rintro ⟨hw3, z, hzB, hzEq⟩
      have hz : (z : ℂ) = w := congrArg Subtype.val (hψ_inj hzEq)
      exact hz ▸ hzB
    · intro hwB; exact ⟨hB hwB, ⟨w, hB hwB⟩, hwB, rfl⟩
  have hfromC_toC : ∀ A : Set S, A ⊆ V → fromC (toC A) = A := fun A hA ↦ by
    ext x; constructor
    · rintro ⟨z, ⟨_, hzA⟩, rfl⟩; exact hzA
    · intro hxA
      let z := φ ⟨x, hA hxA⟩
      have hψz : ψ z = x := congrArg Subtype.val (φ.symm_apply_apply _)
      exact ⟨z, ⟨z.2, hψz.symm ▸ hxA⟩, hψz⟩
  have hfromC_inj : ∀ {A B : Set ℂ}, A ⊆ ball (0 : ℂ) 3 → B ⊆ ball (0 : ℂ) 3 →
      fromC A = fromC B → A = B := by
    intro A B hA hB hEq
    rw [← htoC_fromC A hA, ← htoC_fromC B hB, hEq]
  have hfromC_mono : ∀ {A B : Set ℂ}, A ⊆ B → fromC A ⊆ fromC B := by
    intro A B h; rintro _ ⟨z, hz, rfl⟩; exact ⟨z, h hz, rfl⟩
  have hfromC_disj : ∀ {A B : Set ℂ}, Disjoint A B → Disjoint (fromC A) (fromC B) := fun h ↦ by
    rw [disjoint_left]; rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    exact disjoint_left.mp h hz₁ (congrArg Subtype.val (hψ_inj hEq) ▸ hz₂)
  -- Basic inclusions of every `(D i)` and `(Δ i)` inside `D_ℂ ⊆ ball (0 : ℂ) 3`.
  have hD_reg_sub : ∀ i : Fin m, (D i).region ⊆ I_ℂ \ toC P'.carrier := fun i ↦
    hU_rem_un ▸ subset_iUnion (fun j ↦ (D j).region) i
  have hD_cl_sub_DC : ∀ i : Fin m, closure (D i).region ⊆ D_ℂ := fun i ↦
    closure_minimal ((hD_reg_sub i).trans (sdiff_subset.trans
      (TauCeti.jordanInside_subset_filledHull J_ℂ))) hJ.isClosed.isClosed_filledHull
  have hD_cl_eq : ∀ i : Fin m, closure (D i).region = (D i).region ∪ (D i).graph.locus := fun i ↦ by
    rw [← (D i).frontier_eq, (D i).isOpen_region.frontier_eq, union_sdiff_cancel subset_closure]
  have hΔ_loc_sub_ball3 : ∀ i : Fin m, (Δ i).graph.locus ⊆ ball (0 : ℂ) 3 := fun i ↦
    (Δ i).locus_subset_closure.trans ((hD_cl_sub_DC i).trans hfill_ball3)
  have hD_loc_sub_GJ : ∀ i : Fin m, (D i).graph.locus ⊆ G_J.locus := fun i ↦ by
    rw [(D i).graph.locus_def, G_J.locus_def]
    intro w hw; obtain ⟨e, he, hwe⟩ := mem_iUnion₂.mp hw
    exact mem_iUnion₂.mpr ⟨e, (hD_sub_GJ i).1 he, hwe⟩
  -- Distinct `(D i)` closures intersect only in `G_J.verts`.
  have hD_cl_inter : ∀ i j : Fin m, i ≠ j →
      closure (D i).region ∩ closure (D j).region ⊆ (G_J.verts : Set ℂ) := fun i j hij ↦ by
    intro w ⟨hwi, hwj⟩
    rw [hD_cl_eq i] at hwi; rw [hD_cl_eq j] at hwj
    have hwni : w ∉ (D i).region := fun h ↦ by
      rcases hwj with h1 | h2
      · exact disjoint_left.mp (hD_reg_disj hij) h h1
      · obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp
          (((D j).frontier_eq.symm ▸ h2).1) _ (D i).isOpen_region h
        exact disjoint_left.mp (hD_reg_disj hij) hyi hyj
    have hwnj : w ∉ (D j).region := fun h ↦ by
      rcases hwi with h1 | h2
      · exact disjoint_left.mp (hD_reg_disj hij) h1 h
      · obtain ⟨y, hyj, hyi⟩ := _root_.mem_closure_iff.mp
          (((D i).frontier_eq.symm ▸ h2).1) _ (D j).isOpen_region h
        exact disjoint_left.mp (hD_reg_disj hij) hyi hyj
    have hli : w ∈ (D i).graph.locus := hwi.resolve_left hwni
    have hlj : w ∈ (D j).graph.locus := hwj.resolve_left hwnj
    rw [(D i).graph.locus_def] at hli; rw [(D j).graph.locus_def] at hlj
    obtain ⟨e₁, he₁, hw1⟩ := mem_iUnion₂.mp hli
    obtain ⟨e₂, he₂, hw2⟩ := mem_iUnion₂.mp hlj
    have hne : e₁ ≠ e₂ := fun h ↦ Finset.disjoint_left.mp (hD_edges_disj hij) he₁ (h ▸ he₂)
    exact G_J.edge_disj e₁ ((hD_sub_GJ i).1 he₁) e₂ ((hD_sub_GJ j).1 he₂) hne ⟨hw1, hw2⟩
  -- Push each `(Δ i).graph` forward to `S` as `G_i : SurfaceGraph S`.
  let G_i : Fin m → SurfaceGraph S := fun i ↦ pushPlanarGraph φ (Δ i).graph (hΔ_loc_sub_ball3 i)
  -- Step 1: Subdivide `P'` at all boundary vertices of all `Δ i` lying on `P'.graph.locus`.
  let W_all : Finset ℂ :=
    G_J.verts ∪ Finset.univ.biUnion fun i : Fin m ↦
      (Δ i).graph.verts.filter (· ∈ (D i).graph.locus)
  have hW_all_sub : (W_all : Set ℂ) ⊆ D_ℂ := by
    intro w hw
    simp only [W_all, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, mem_union, mem_iUnion,
      Finset.mem_coe, Finset.mem_filter, mem_univ] at hw
    rcases hw with hwV | ⟨i, _, _, hwD⟩
    · exact hGJ_locus_sub (G_J.verts_subset_locus hwV)
    · exact hGJ_locus_sub (hD_loc_sub_GJ i hwD)
  let W_P : Finset S :=
    (W_all.filter (· ∈ toC P'.graph.locus)).attach.image fun w ↦
      ψ ⟨w.1, hfill_ball3 (hW_all_sub (Finset.mem_filter.mp w.2).1)⟩
  have hW_P_eq : (W_P : Set S) = fromC ((W_all : Set ℂ) ∩ toC P'.graph.locus) := by
    ext x; simp only [W_P, fromC, Finset.coe_image, Finset.coe_attach, mem_image, Subtype.exists,
      Finset.mem_filter, mem_univ, true_and, mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨w, hfill_ball3 (hW_all_sub hw1), ⟨hw1, hw2⟩, rfl⟩
    · rintro ⟨w, _, ⟨hw1, hw2⟩, rfl⟩; exact ⟨w, ⟨hw1, hw2⟩, rfl⟩
  have hW_P_sub_loc : (W_P : Set S) ⊆ P'.graph.locus := by
    rw [hW_P_eq]; rintro _ ⟨z, ⟨_, _, hloc⟩, rfl⟩; exact hloc
  obtain ⟨P₂, hP₂_cells, hP₂_car, hP₂_verts, hP₂_loc, hP₂_edges_sub⟩ :=
    P'.exists_subdivide_finset W_P hW_P_sub_loc
  -- Helper: any vertex of `G_J` lying on `(D i).graph.locus` is in `(D i).graph.verts`.
  have hGJ_vert_in_D : ∀ i : Fin m, ∀ w ∈ (G_J.verts : Set ℂ), w ∈ (D i).graph.locus →
      w ∈ (D i).graph.verts := fun i w hwV hwD ↦ by
    rw [(D i).graph.locus_def] at hwD
    obtain ⟨e₀, he₀, hwe₀⟩ := mem_iUnion₂.mp hwD
    obtain ⟨a, ha, b, hb, hab, γ, _, hγr, hγV⟩ := (D i).graph.edge_arc e₀ he₀
    obtain ⟨a', _, b', _, _, γ', _, hγ'r, hγ'V⟩ := G_J.edge_arc e₀ ((hD_sub_GJ i).1 he₀)
    have hab_sub : ({a, b} : Set ℂ) ⊆ {a', b'} := by
      intro u hu
      have hu1 : u ∈ e₀ ∩ (D i).graph.verts := hγV.symm.subset hu
      exact hγ'V.subset ⟨hu1.1, (hD_sub_GJ i).2 hu1.2⟩
    have hcard_eq : ({a, b} : Set ℂ) = {a', b'} := by
      have ha' : a = a' ∨ a = b' := hab_sub (Or.inl rfl)
      have hb' : b = a' ∨ b = b' := hab_sub (Or.inr rfl)
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact (hab rfl).elim
      · rfl
      · exact pair_comm a b
      · exact (hab rfl).elim
    have hw_ab : w ∈ ({a, b} : Set ℂ) := hcard_eq.symm ▸ hγ'V.subset ⟨hwe₀, hwV⟩
    exact hw_ab.elim (· ▸ ha) (· ▸ hb)
  -- Step 2: Shared-Edge Matching between `G_i i` and `P₂.graph` on every shared edge `e_S`.
  have hseam_match : ∀ i : Fin m, ∀ e₀ ∈ (D i).graph.edges,
      ∀ e_S ∈ P'.graph.edges, e_S ⊆ D_S → e₀ = toC e_S →
      ∀ e : Set S, (e ∈ (G_i i).edges ∧ e ⊆ e_S) ↔ (e ∈ P₂.graph.edges ∧ e ⊆ e_S) := by
    intro i e₀ he₀ e_S heS heS_D he₀_eq
    have heS_eq_fromC : e_S = fromC e₀ := by
      rw [he₀_eq, hfromC_toC e_S (heS_D.trans hD_S_sub_V)]
    have he₀_sub_Di : e₀ ⊆ (D i).graph.locus := fun w hw ↦
      (D i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₀, he₀, hw⟩
    have heS_sub_Gi : e_S ⊆ (G_i i).locus := by
      rw [pushPlanarGraph_locus, heS_eq_fromC]
      exact hfromC_mono (he₀_sub_Di.trans (Δ i).locus_subset)
    have heS_sub_P₂ : e_S ⊆ P₂.graph.locus := by
      rw [hP₂_loc, P'.graph.locus_def]
      exact fun x hx ↦ mem_iUnion₂.mpr ⟨e_S, heS, hx⟩
    have hdich_Gi : ∀ e ∈ (G_i i).edges, e ⊆ e_S ∨ Disjoint (e \ ((G_i i).verts : Set S)) e_S := by
      intro e he
      rw [pushPlanarGraph_edges] at he
      obtain ⟨e_ℂ, heC, rfl⟩ := Finset.mem_image.mp he
      rcases (Δ i).edge_dichotomy e_ℂ heC with ⟨e₀', he₀', hsub⟩ | hint
      · by_cases hEq : e₀' = e₀
        · left; rw [heS_eq_fromC]; exact hfromC_mono (hEq ▸ hsub)
        · right; rw [pushPlanarGraph_verts, heS_eq_fromC, disjoint_left]
          rintro x ⟨⟨z₁, hz₁, rfl⟩, hnv⟩ ⟨z₂, hz₂, hEqz⟩
          have hz := hψ_inj hEqz
          have hmemV : (z₁ : ℂ) ∈ (D i).graph.verts :=
            (D i).graph.edge_disj e₀' he₀' e₀ he₀ hEq ⟨hsub hz₁, hz ▸ hz₂⟩
          exact hnv ⟨z₁, (Δ i).verts_subset hmemV, rfl⟩
      · right; rw [pushPlanarGraph_verts, heS_eq_fromC, disjoint_left]
        rintro x ⟨⟨z₁, hz₁, rfl⟩, hnv⟩ ⟨z₂, hz₂, hEqz⟩
        have hz := hψ_inj hEqz
        have hnvC : (z₁ : ℂ) ∉ ((Δ i).graph.verts : Set ℂ) := fun hv ↦ hnv ⟨z₁, hv, rfl⟩
        exact (hD_reg_sub i (hint ⟨hz₁, hnvC⟩)).2
          ⟨z₁.2, P'.locus_subset_carrier (P'.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e_S, heS, (he₀_eq ▸ (hz ▸ hz₂)).2⟩)⟩
    have hdich_P₂ : ∀ e ∈ P₂.graph.edges,
        e ⊆ e_S ∨ Disjoint (e \ (P₂.graph.verts : Set S)) e_S := by
      intro e he
      obtain ⟨e', he', he_sub⟩ := hP₂_edges_sub e he
      by_cases hEq : e' = e_S
      · exact Or.inl (hEq ▸ he_sub)
      · right; rw [disjoint_left]; rintro x ⟨hxe, hnv⟩ hxeS
        exact hnv (hP₂_verts.symm ▸ Or.inr (P'.graph.edge_disj e' he' e_S heS hEq
          ⟨he_sub hxe, hxeS⟩))
    have hverts_eq : ((G_i i).verts : Set S) ∩ e_S = (P₂.graph.verts : Set S) ∩ e_S := by
      rw [pushPlanarGraph_verts, hP₂_verts, hW_P_eq, heS_eq_fromC]
      ext x; constructor
      · rintro ⟨⟨z, hzV, rfl⟩, ⟨z', hz'e, hEq⟩⟩
        have hz : (z : ℂ) = z' := congrArg Subtype.val (hψ_inj hEq.symm)
        have hze : (z : ℂ) ∈ e₀ := hz.symm ▸ hz'e
        refine ⟨Or.inl ⟨z, ⟨Finset.mem_coe.mpr (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
            Finset.mem_filter.mpr ⟨hzV, he₀_sub_Di hze⟩⟩)),
          z.2, P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_S, heS, (he₀_eq ▸ hze).2⟩⟩, rfl⟩,
          ⟨z, hze, rfl⟩⟩
      · rintro ⟨hxV, ⟨z, hze, rfl⟩⟩
        refine ⟨⟨z, ?_, rfl⟩, ⟨z, hze, rfl⟩⟩
        rcases hxV with ⟨z', ⟨hz'W, _⟩, hEq⟩ | hxP'
        · have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
          have hzW : (z : ℂ) ∈ W_all := hz ▸ hz'W
          rcases Finset.mem_union.mp hzW with hzGJ | hzBi
          · exact (Δ i).verts_subset (hGJ_vert_in_D i z hzGJ (he₀_sub_Di hze))
          · obtain ⟨j, -, hjf⟩ := Finset.mem_biUnion.mp hzBi
            obtain ⟨hzVj, hzDj⟩ := Finset.mem_filter.mp hjf
            by_cases hji : j = i
            · exact hji ▸ hzVj
            · have hzGJ : (z : ℂ) ∈ G_J.verts := hD_cl_inter i j (Ne.symm hji)
                ⟨hD_cl_eq i ▸ Or.inr (he₀_sub_Di hze), hD_cl_eq j ▸ Or.inr hzDj⟩
              exact (Δ i).verts_subset (hGJ_vert_in_D i z hzGJ (he₀_sub_Di hze))
        · have hzGJ : (z : ℂ) ∈ (G_J.verts : Set ℂ) :=
            (hGJ_verts_inter.symm.subset ⟨z.2, hxP', heS_D (he₀_eq ▸ hze).2⟩).1
          exact (Δ i).verts_subset (hGJ_vert_in_D i z hzGJ (he₀_sub_Di hze))
    exact SurfaceGraph.edges_on_subset_eq_of_verts_eq heS_sub_Gi heS_sub_P₂
      hdich_Gi hdich_P₂ hverts_eq
  -- Helper: classify every edge `e_ℂ ∈ (Δ i).graph.edges` into seam vs non-seam.
  have hΔ_edge_class : ∀ i : Fin m, ∀ e_ℂ ∈ (Δ i).graph.edges,
      (fromC e_ℂ ∈ P₂.graph.edges ∧ ∃ e₀ ∈ (D i).graph.edges, ∃ e_S ∈ P'.graph.edges,
        e_S ⊆ D_S ∧ e₀ = toC e_S ∧ e_ℂ ⊆ e₀) ∨
      Disjoint (e_ℂ \ ((Δ i).graph.verts : Set ℂ)) (toC P'.carrier) := fun i e_ℂ heC ↦ by
    rcases (Δ i).edge_dichotomy e_ℂ heC with ⟨e₀, he₀, hsub⟩ | hint
    · rcases hGJ_edge_dich e₀ ((hD_sub_GJ i).1 he₀) with ⟨e_S, heS, heS_D, he₀_eq⟩ | ⟨_, hdisj⟩
      · left
        have hsubS : fromC e_ℂ ⊆ e_S := by
          have : e_S = fromC e₀ := by rw [he₀_eq, hfromC_toC e_S (heS_D.trans hD_S_sub_V)]
          rw [this]; exact hfromC_mono hsub
        have hmemP₂ : fromC e_ℂ ∈ P₂.graph.edges :=
          ((hseam_match i e₀ he₀ e_S heS heS_D he₀_eq (fromC e_ℂ)).mp
            ⟨pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸
              Finset.mem_image_of_mem _ heC, hsubS⟩).1
        exact ⟨hmemP₂, e₀, he₀, e_S, heS, heS_D, he₀_eq, hsub⟩
      · right; rw [disjoint_left]; intro w ⟨hwe, hwnv⟩ hwcar
        have hwnGJ : w ∉ (G_J.verts : Set ℂ) := fun h ↦
          hwnv ((Δ i).verts_subset (hGJ_vert_in_D i w h
            ((D i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₀, he₀, hsub hwe⟩)))
        exact disjoint_left.mp hdisj ⟨hsub hwe, hwnGJ⟩ hwcar
    · right; rw [disjoint_left]; intro w hw hwcar
      exact (hD_reg_sub i (hint hw)).2 hwcar
  -- Step 3: Build the glued `SurfaceGraph S` `G_ext`.
  let V_ext : Finset S := P₂.graph.verts ∪ Finset.univ.biUnion fun i : Fin m ↦ (G_i i).verts
  let E_ext : Finset (Set S) := P₂.graph.edges ∪ Finset.univ.biUnion fun i : Fin m ↦ (G_i i).edges
  have hV_ext_eq : (V_ext : Set S) =
      (P₂.graph.verts : Set S) ∪ ⋃ i : Fin m, fromC ((Δ i).graph.verts : Set ℂ) := by
    simp only [V_ext, G_i, Finset.coe_union, Finset.coe_biUnion, Finset.coe_univ, mem_univ,
      iUnion_true, pushPlanarGraph_verts]; rfl
  have hG_ext_edge_arc : ∀ e ∈ E_ext, ∃ a ∈ V_ext, ∃ b ∈ V_ext, a ≠ b ∧
      ∃ γ : Path a b, Injective γ ∧ range γ = e ∧ e ∩ (V_ext : Set S) = {a, b} := by
    intro e he
    rcases Finset.mem_union.mp he with heP₂ | heBi
    · obtain ⟨a, ha, b, hb, hab, γ, hγ, rfl, hγV⟩ := P₂.graph.edge_arc e heP₂
      refine ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hab, γ, hγ, rfl, ?_⟩
      ext x; constructor
      · rintro ⟨hxγ, hxV⟩
        rw [hV_ext_eq] at hxV
        rcases hxV with h1 | h2
        · exact hγV.subset ⟨hxγ, h1⟩
        · obtain ⟨i, z, hzV, rfl⟩ := mem_iUnion.mp h2
          have hzloc : (z : ℂ) ∈ toC P'.graph.locus :=
            ⟨z.2, hP₂_loc ▸ (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range γ, heP₂, hxγ⟩)⟩
          have hzD : (z : ℂ) ∈ (D i).graph.locus := by
            have hcl : (z : ℂ) ∈ closure (D i).region :=
              (Δ i).locus_subset_closure ((Δ i).graph.verts_subset_locus hzV)
            rw [hD_cl_eq i] at hcl
            exact hcl.resolve_left fun hreg ↦
              (hD_reg_sub i hreg).2 ⟨z.2, P'.locus_subset_carrier hzloc.2⟩
          have hzW : (z : ℂ) ∈ W_all := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hzV, hzD⟩⟩)
          have hxinP₂ : ψ z ∈ (P₂.graph.verts : Set S) :=
            hP₂_verts.symm ▸ Or.inl (hW_P_eq.symm ▸ ⟨z, ⟨hzW, hzloc⟩, rfl⟩)
          exact hγV.subset ⟨hxγ, hxinP₂⟩
      · rintro (rfl | rfl)
        · exact ⟨γ.source_mem_range, Finset.mem_coe.mpr (Finset.mem_union_left _ ha)⟩
        · exact ⟨γ.target_mem_range, Finset.mem_coe.mpr (Finset.mem_union_left _ hb)⟩
    · obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp heBi
      obtain ⟨e_ℂ, heC, rfl⟩ := (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hei |>
        Finset.mem_image.mp)
      rcases hΔ_edge_class i e_ℂ heC with ⟨heP₂, _⟩ | hdisj_car
      · -- Seam edge already in `P₂.graph.edges`! Reuse the `P₂` branch!
        obtain ⟨a, ha, b, hb, hab, γ, hγ, hγr, hγV⟩ := P₂.graph.edge_arc (fromC e_ℂ) heP₂
        refine ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, hab, γ, hγ, hγr, ?_⟩
        ext x; constructor
        · rintro ⟨hxe, hxV⟩
          rw [hV_ext_eq] at hxV
          rcases hxV with h1 | h2
          · exact hγV.subset ⟨hxe, h1⟩
          · obtain ⟨j, z, hzV, rfl⟩ := mem_iUnion.mp h2
            have hzloc : (z : ℂ) ∈ toC P'.graph.locus :=
              ⟨z.2, hP₂_loc ▸ (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨fromC e_ℂ, heP₂, hxe⟩)⟩
            have hzD : (z : ℂ) ∈ (D j).graph.locus := by
              have hcl : (z : ℂ) ∈ closure (D j).region :=
                (Δ j).locus_subset_closure ((Δ j).graph.verts_subset_locus hzV)
              rw [hD_cl_eq j] at hcl
              exact hcl.resolve_left fun hreg ↦
                (hD_reg_sub j hreg).2 ⟨z.2, P'.locus_subset_carrier hzloc.2⟩
            have hzW : (z : ℂ) ∈ W_all := Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hzV, hzD⟩⟩)
            exact hγV.subset ⟨hxe, hP₂_verts.symm ▸ Or.inl (hW_P_eq.symm ▸ ⟨z, ⟨hzW, hzloc⟩, rfl⟩)⟩
        · rintro (rfl | rfl)
          · exact ⟨by change _ ∈ fromC e_ℂ; rw [← hγr]; exact γ.source_mem_range,
              Finset.mem_coe.mpr (Finset.mem_union_left _ ha)⟩
          · exact ⟨by change _ ∈ fromC e_ℂ; rw [← hγr]; exact γ.target_mem_range,
              Finset.mem_coe.mpr (Finset.mem_union_left _ hb)⟩
      · obtain ⟨a, ha, b, hb, hab, γ, hγ, hγr, hγV⟩ := (G_i i).edge_arc (fromC e_ℂ) hei
        refine ⟨a, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩),
          b, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩),
          hab, γ, hγ, hγr, ?_⟩
        ext x; constructor
        · rintro ⟨⟨z, hze, rfl⟩, hxV⟩
          rw [hV_ext_eq] at hxV
          rcases hxV with h1 | h2
          · have hzcar : (z : ℂ) ∈ toC P'.carrier :=
              ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸ P₂.graph.verts_subset_locus h1)⟩
            have hzVi : (z : ℂ) ∈ ((Δ i).graph.verts : Set ℂ) := by_contra fun hnv ↦
              disjoint_left.mp hdisj_car ⟨hze, hnv⟩ hzcar
            exact hγV.subset ⟨⟨z, hze, rfl⟩,
              (pushPlanarGraph_verts φ (Δ i).graph (hΔ_loc_sub_ball3 i)).symm ▸ ⟨z, hzVi, rfl⟩⟩
          · obtain ⟨j, z', hz'V, hEq⟩ := mem_iUnion.mp h2
            have hz' : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
            by_cases hji : j = i
            · subst hji
              have hzV' : (z : ℂ) ∈ ((Δ j).graph.verts : Set ℂ) := hz' ▸ hz'V
              exact hγV.subset ⟨⟨z, hze, rfl⟩,
                (pushPlanarGraph_verts φ (Δ j).graph (hΔ_loc_sub_ball3 j)).symm ▸ ⟨z, hzV', rfl⟩⟩
            · have hz_cli : (z : ℂ) ∈ closure (D i).region :=
                (Δ i).locus_subset_closure ((Δ i).graph.locus_def.symm ▸
                  mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
              have hz_clj : (z : ℂ) ∈ closure (D j).region :=
                (Δ j).locus_subset_closure ((Δ j).graph.verts_subset_locus (hz' ▸ hz'V))
              have hzGJ : (z : ℂ) ∈ G_J.verts := hD_cl_inter i j (Ne.symm hji) ⟨hz_cli, hz_clj⟩
              have hzDi : (z : ℂ) ∈ (D i).graph.locus := (hD_cl_eq i ▸ hz_cli).resolve_left fun hr ↦
                by
                  obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp hz_clj _ (D i).isOpen_region hr
                  exact disjoint_left.mp (hD_reg_disj (Ne.symm hji)) hyi hyj
              exact hγV.subset ⟨⟨z, hze, rfl⟩,
                (pushPlanarGraph_verts φ (Δ i).graph (hΔ_loc_sub_ball3 i)).symm ▸
                ⟨z, (Δ i).verts_subset (hGJ_vert_in_D i z hzGJ hzDi), rfl⟩⟩
        · rintro (rfl | rfl)
          · exact ⟨by change _ ∈ fromC e_ℂ; rw [← hγr]; exact γ.source_mem_range, Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩))⟩
          · exact ⟨by change _ ∈ fromC e_ℂ; rw [← hγr]; exact γ.target_mem_range, Finset.mem_coe.mpr
              (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hb⟩))⟩
  have hG_ext_edge_disj : ∀ e₁ ∈ E_ext, ∀ e₂ ∈ E_ext, e₁ ≠ e₂ → e₁ ∩ e₂ ⊆ (V_ext : Set S) := by
    intro e₁ he₁ e₂ he₂ hne
    have hcase_Pi : ∀ eP ∈ P₂.graph.edges, ∀ i : Fin m, ∀ eI ∈ (G_i i).edges, eP ≠ eI →
        eP ∩ eI ⊆ (V_ext : Set S) := by
      intro eP heP i eI heI hne'
      obtain ⟨e_ℂ, heC, rfl⟩ := (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ heI |>
        Finset.mem_image.mp)
      rcases hΔ_edge_class i e_ℂ heC with ⟨heIP₂, _⟩ | hdisj_car
      · exact (P₂.graph.edge_disj eP heP (fromC e_ℂ) heIP₂ hne').trans
          (Finset.coe_subset.mpr Finset.subset_union_left)
      · rintro x ⟨hxP, ⟨z, hze, rfl⟩⟩
        have hzcar : (z : ℂ) ∈ toC P'.carrier :=
          ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸
            (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨eP, heP, hxP⟩))⟩
        have hzVi : (z : ℂ) ∈ ((Δ i).graph.verts : Set ℂ) := by_contra fun hnv ↦
          disjoint_left.mp hdisj_car ⟨hze, hnv⟩ hzcar
        rw [hV_ext_eq]; exact Or.inr (mem_iUnion.mpr ⟨i, z, hzVi, rfl⟩)
    rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
    rcases Finset.mem_union.mp he₂ with h2 | h2
    · exact (P₂.graph.edge_disj e₁ h1 e₂ h2 hne).trans
        (Finset.coe_subset.mpr Finset.subset_union_left)
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h2
      exact hcase_Pi e₁ h1 i e₂ hi hne
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h1
      rw [inter_comm]; exact hcase_Pi e₂ h2 i e₁ hi hne.symm
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h2
      by_cases hij : i = j
      · subst hij
        exact ((G_i i).edge_disj e₁ hi e₂ hj hne).trans (Finset.coe_subset.mpr
          ((Finset.subset_biUnion_of_mem (fun k ↦ (G_i k).verts) (Finset.mem_univ i)).trans
            Finset.subset_union_right))
      · obtain ⟨e₁C, he₁C, rfl⟩ := (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hi |>
          Finset.mem_image.mp)
        obtain ⟨e₂C, he₂C, rfl⟩ := (pushPlanarGraph_edges φ (Δ j).graph (hΔ_loc_sub_ball3 j) ▸ hj |>
          Finset.mem_image.mp)
        rintro x ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
        have hz : (z₂ : ℂ) = z₁ := congrArg Subtype.val (hψ_inj hEq)
        have hcli : (z₁ : ℂ) ∈ closure (D i).region := (Δ i).locus_subset_closure
          ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₁C, he₁C, hz₁⟩)
        have hclj : (z₁ : ℂ) ∈ closure (D j).region := (Δ j).locus_subset_closure
          ((Δ j).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₂C, he₂C, hz ▸ hz₂⟩)
        have hzGJ : (z₁ : ℂ) ∈ G_J.verts := hD_cl_inter i j hij ⟨hcli, hclj⟩
        have hzDi : (z₁ : ℂ) ∈ (D i).graph.locus := (hD_cl_eq i ▸ hcli).resolve_left fun hr ↦ by
          obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp hclj _ (D i).isOpen_region hr
          exact disjoint_left.mp (hD_reg_disj hij) hyi hyj
        rw [hV_ext_eq]
        exact Or.inr (mem_iUnion.mpr
          ⟨i, z₁, (Δ i).verts_subset (hGJ_vert_in_D i z₁ hzGJ hzDi), rfl⟩)
  have hG_ext_vert_mem : ∀ v ∈ V_ext, ∃ e ∈ E_ext, v ∈ e := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvP₂ | hvBi
    · obtain ⟨e, he, hve⟩ := P₂.graph.vert_mem_edge v hvP₂
      exact ⟨e, Finset.mem_union_left _ he, hve⟩
    · obtain ⟨i, -, hvi⟩ := Finset.mem_biUnion.mp hvBi
      obtain ⟨e, he, hve⟩ := (G_i i).vert_mem_edge v hvi
      exact ⟨e, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩), hve⟩
  let G_ext : SurfaceGraph S :=
    { verts := V_ext
      edges := E_ext
      edge_arc := hG_ext_edge_arc
      edge_disj := hG_ext_edge_disj
      vert_mem_edge := hG_ext_vert_mem }
  have hG_ext_locus : G_ext.locus = P₂.graph.locus ∪ ⋃ i : Fin m, fromC (Δ i).graph.locus := by
    rw [G_ext.locus_def, P₂.graph.locus_def]
    change (⋃ e ∈ E_ext, e) = _
    ext x; simp only [E_ext, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      mem_union, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, heP₂ | ⟨i, hei⟩, hxe⟩
      · exact Or.inl ⟨e, heP₂, hxe⟩
      · right; refine ⟨i, ?_⟩
        have hloc : x ∈ (G_i i).locus := (G_i i).locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, hei, hxe⟩
        rw [pushPlanarGraph_locus] at hloc; exact hloc
    · rintro (⟨e, heP₂, hxe⟩ | ⟨i, hxi⟩)
      · exact ⟨e, Or.inl heP₂, hxe⟩
      · have hloc : x ∈ (G_i i).locus := by rw [pushPlanarGraph_locus]; exact hxi
        rw [(G_i i).locus_def] at hloc
        obtain ⟨e, hei, hxe⟩ := mem_iUnion₂.mp hloc
        exact ⟨e, Or.inr ⟨i, hei⟩, hxe⟩
  -- Step 4: Build the glued `SurfaceDiskPatch S` `P_ext`.
  let C_ext : Finset (Set S) :=
    P₂.cells ∪ Finset.univ.biUnion fun i : Fin m ↦ (Δ i).cells.image fromC
  -- Topology of pushed-forward planar cells `fromC C_ℂ` (`C_ℂ ∈ (Δ i).cells`):
  have hcell_push_topo : ∀ i : Fin m, ∀ C_ℂ ∈ (Δ i).cells, ∀ J : Set ℂ,
      TauCeti.IsJordanCurve J → C_ℂ = TauCeti.filledHull J →
        C_ℂ ⊆ ball (0 : ℂ) 3 ∧
        interior (fromC C_ℂ) = fromC (TauCeti.jordanInside J) ∧
        frontier (fromC C_ℂ) = fromC J ∧
        ∃ e : closedBall (0 : ℂ) 1 ≃ₜ fromC C_ℂ,
          ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) ''
            {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) = interior (fromC C_ℂ) ∧
          ((fun z : closedBall (0 : ℂ) 1 ↦ (e z : S)) ''
            {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = frontier (fromC C_ℂ) := by
    intro i C_ℂ hCC J hJC hCC_eq
    have hCC_sub_cl : C_ℂ ⊆ closure (D i).region := by
      rw [← (Δ i).cells_cover]; exact fun w hw ↦ mem_iUnion₂.mpr ⟨C_ℂ, hCC, hw⟩
    have hCC_ball3 : C_ℂ ⊆ ball (0 : ℂ) 3 := hCC_sub_cl.trans ((hD_cl_sub_DC i).trans hfill_ball3)
    obtain ⟨h, hsph, hball, hcb⟩ := hJC.exists_homeomorph_image_sphere
    have hball_in : h '' ball (0 : ℂ) 1 = TauCeti.jordanInside J := by
      rw [hball]; ext w; exact TauCeti.mem_jordanInside_iff.symm
    have hcompl_out : h '' (closedBall (0 : ℂ) 1)ᶜ = TauCeti.jordanOutside J := by
      rw [h.image_compl, hcb]; ext w; exact TauCeti.mem_jordanOutside_iff.symm
    have hint_eq : interior (fromC C_ℂ) = fromC (TauCeti.jordanInside J) := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨z, hzC, rfl⟩ := interior_subset hx
        refine ⟨z, ?_, rfl⟩
        rw [hCC_eq] at hzC
        refine TauCeti.mem_jordanInside_iff.mpr ⟨hzC, fun hzJ ↦ ?_⟩
        let U_ℂ : Set ℂ := (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' (ψ ⁻¹' interior (fromC C_ℂ))
        have hU_open : IsOpen U_ℂ := isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
          (isOpen_interior.preimage hψ_cont)
        have hzU : (z : ℂ) ∈ U_ℂ := ⟨z, hx, rfl⟩
        obtain ⟨u, hu_sph, huz⟩ : (z : ℂ) ∈ h '' sphere (0 : ℂ) 1 := hsph.symm ▸ hzJ
        have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
        have hu_pre : u ∈ h ⁻¹' U_ℂ := by change h u ∈ U_ℂ; rw [huz]; exact hzU
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp (hU_open.preimage h.continuous) u hu_pre
        let u' : ℂ := ((1 + δ / 2 : ℝ) : ℂ) * u
        have hu'_B : u' ∈ ball u δ := by
          rw [mem_ball, dist_eq_norm, show u' - u = ((δ / 2 : ℝ) : ℂ) * u by
            dsimp [u']; push_cast; ring, norm_mul, hu_norm, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (half_pos hδ_pos).le]
          exact half_lt_self hδ_pos
        have hu'_out : h u' ∈ TauCeti.jordanOutside J := hcompl_out ▸ ⟨u', by
          rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, hu_norm, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith, rfl⟩
        obtain ⟨w, hw_int, hw_eq⟩ := hδ_sub hu'_B
        obtain ⟨w', hw'C, hw'Eq⟩ := interior_subset hw_int
        have hww' : (w' : ℂ) = h u' := (congrArg Subtype.val (hψ_inj hw'Eq)).trans hw_eq
        exact (TauCeti.mem_jordanOutside_iff.mp hu'_out) (hww' ▸ (hCC_eq ▸ hw'C))
      · refine interior_maximal (hfromC_mono (hCC_eq ▸ TauCeti.jordanInside_subset_filledHull J))
          (hψ_open _ (hJC.isOpen_jordanInside.preimage continuous_subtype_val))
    have hcl_fromC : IsClosed (fromC C_ℂ) := by
      have himg : (Subtype.val : ball (0 : ℂ) 3 → ℂ) ''
          {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ C_ℂ} = C_ℂ := by
        ext w; constructor
        · rintro ⟨z, hz, rfl⟩; exact hz
        · intro hw; exact ⟨⟨w, hCC_ball3 hw⟩, hw, rfl⟩
      exact ((Topology.IsInducing.subtypeVal.isCompact_iff.mpr
        (by rw [himg, hCC_eq]; exact hJC.isCompact_filledHull)).image hψ_cont).isClosed
    have hfr_eq : frontier (fromC C_ℂ) = fromC J := by
      rw [frontier, hcl_fromC.closure_eq, hint_eq]
      ext x; constructor
      · rintro ⟨⟨z, hzC, rfl⟩, hni⟩
        refine ⟨z, by_contra fun hnJ ↦ hni ⟨z, TauCeti.mem_jordanInside_iff.mpr
          ⟨hCC_eq ▸ hzC, hnJ⟩, rfl⟩, rfl⟩
      · rintro ⟨z, hzJ, rfl⟩
        refine ⟨⟨z, hCC_eq.symm ▸ TauCeti.subset_filledHull hzJ, rfl⟩, ?_⟩
        rintro ⟨z', hz'I, hEq⟩
        have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
        exact (TauCeti.mem_jordanInside_iff.mp (hz ▸ hz'I)).2 hzJ
    have hmemC : ∀ z : closedBall (0 : ℂ) 1, h z.1 ∈ C_ℂ := fun z ↦
      hCC_eq.symm ▸ (hcb ▸ ⟨z.1, z.2, rfl⟩)
    let f : closedBall (0 : ℂ) 1 → fromC C_ℂ := fun z ↦
      ⟨ψ ⟨h z.1, hCC_ball3 (hmemC z)⟩, ⟨⟨h z.1, hCC_ball3 (hmemC z)⟩, hmemC z, rfl⟩⟩
    have hf_cont : Continuous f := Continuous.subtype_mk
      (hψ_cont.comp (Continuous.subtype_mk (h.continuous.comp continuous_subtype_val) _)) _
    have hf_bij : Bijective f :=
      ⟨fun z₁ z₂ hEq ↦ Subtype.ext (h.injective (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ)
        (hψ_inj (congrArg (Subtype.val : fromC C_ℂ → S) hEq)))),
       fun ⟨_, z, hzC, rfl⟩ ↦ by
         obtain ⟨u, hu, huz⟩ : (z : ℂ) ∈ h '' closedBall (0 : ℂ) 1 := hcb.symm ▸ (hCC_eq ▸ hzC)
         exact ⟨⟨u, hu⟩, Subtype.ext (congrArg ψ (Subtype.ext huz))⟩⟩
    have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    let eC : closedBall (0 : ℂ) 1 ≃ₜ fromC C_ℂ :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont
    refine ⟨hCC_ball3, hint_eq, hfr_eq, eC, ?_, ?_⟩
    · rw [hint_eq]; ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨h z.1, hCC_ball3 (hmemC z)⟩, hball_in ▸ ⟨z.1, hz, rfl⟩, rfl⟩
      · rintro ⟨z, hzI, rfl⟩
        obtain ⟨u, hu, huz⟩ : (z : ℂ) ∈ h '' ball (0 : ℂ) 1 := hball_in.symm ▸ hzI
        exact ⟨⟨u, ball_subset_closedBall hu⟩, hu, congrArg ψ (Subtype.ext huz)⟩
    · rw [hfr_eq]; ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨h z.1, hCC_ball3 (hmemC z)⟩, hsph ▸ ⟨z.1, hz, rfl⟩, rfl⟩
      · rintro ⟨z, hzJ, rfl⟩
        obtain ⟨u, hu, huz⟩ : (z : ℂ) ∈ h '' sphere (0 : ℂ) 1 := hsph.symm ▸ hzJ
        exact ⟨⟨u, sphere_subset_closedBall hu⟩, hu, congrArg ψ (Subtype.ext huz)⟩
  -- Assemble `P_ext : SurfaceDiskPatch S`!
  let P_ext : SurfaceDiskPatch S :=
    { graph := G_ext
      cells := C_ext
      cell_disk := fun C hC ↦ by
        rcases Finset.mem_union.mp hC with hCP₂ | hCBi
        · obtain ⟨eC, heC_int, heC_fr, hfr_loc, hfr_dich, hv₂, hint_disj⟩ := P₂.cell_disk C hCP₂
          refine ⟨eC, heC_int, heC_fr,
            hfr_loc.trans (hG_ext_locus.symm ▸ subset_union_left), ?_, ?_, ?_⟩
          · intro e he
            rcases Finset.mem_union.mp he with heP₂ | heBi
            · rcases hfr_dich e heP₂ with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (h2.mono_left (sdiff_subset_sdiff_right
                  (Finset.coe_subset.mpr Finset.subset_union_left)))
            · obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp heBi
              obtain ⟨e_ℂ, heC, rfl⟩ :=
                (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hei |>
                  Finset.mem_image.mp)
              rcases hΔ_edge_class i e_ℂ heC with ⟨heP₂, _⟩ | hdisj_car
              · rcases hfr_dich (fromC e_ℂ) heP₂ with h1 | h2
                · exact Or.inl h1
                · exact Or.inr (h2.mono_left (sdiff_subset_sdiff_right
                    (Finset.coe_subset.mpr Finset.subset_union_left)))
              · right; rw [disjoint_left]; rintro x ⟨⟨z, hze, rfl⟩, hnv⟩ hxfr
                have hnvC : (z : ℂ) ∉ ((Δ i).graph.verts : Set ℂ) := fun h ↦
                  hnv (hV_ext_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨i, z, h, rfl⟩))
                exact disjoint_left.mp hdisj_car ⟨hze, hnvC⟩
                  ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸ hfr_loc hxfr)⟩
          · obtain ⟨v₁, hv₁, v₂, hv₂', hne, h1, h2⟩ := hv₂
            exact ⟨v₁, Finset.mem_union_left _ hv₁, v₂, Finset.mem_union_left _ hv₂', hne, h1, h2⟩
          · rw [hG_ext_locus, disjoint_union_right]
            refine ⟨hint_disj, disjoint_iUnion_right.mpr fun i ↦ ?_⟩
            rw [disjoint_left]; rintro x hxint ⟨z, hzloc, rfl⟩
            have hzcl : (z : ℂ) ∈ closure (D i).region := (Δ i).locus_subset_closure hzloc
            rw [hD_cl_eq i] at hzcl
            rcases hzcl with hzreg | hzDi
            · exact (hD_reg_sub i hzreg).2 ⟨z.2, hP₂_car ▸
                (P₂.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, hCP₂, interior_subset hxint⟩)⟩
            · rw [(D i).graph.locus_def] at hzDi
              obtain ⟨e₀, he₀, hze₀⟩ := mem_iUnion₂.mp hzDi
              rcases hGJ_edge_dich e₀ ((hD_sub_GJ i).1 he₀) with ⟨e_S, heS, _, he₀_eq⟩ | ⟨he₀J, _⟩
              · exact disjoint_left.mp hint_disj hxint
                  (hP₂_loc.symm ▸ (P'.graph.locus_def.symm ▸
                    mem_iUnion₂.mpr ⟨e_S, heS, (he₀_eq ▸ hze₀).2⟩))
              · have hCP' : C ∈ P'.cells := hP₂_cells ▸ hCP₂
                rcases hcell_dich C hCP' with hCD | hCdisj
                · obtain ⟨N, _, A_out, _, hzN, _, _, _, _, _, _, hAout_sub, _, _, hcl_both⟩ :=
                    exists_schoenflies_split_ball hJ (he₀J hze₀) isClosed_empty (notMem_empty _)
                  let U_ℂ : Set ℂ := (Subtype.val : ball (0 : ℂ) 3 → ℂ) '' (ψ ⁻¹' interior C)
                  have hU_open : IsOpen U_ℂ := isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
                    (isOpen_interior.preimage hψ_cont)
                  obtain ⟨w, hwU, hwO⟩ := _root_.mem_closure_iff.mp
                    (hcl_both z ⟨hzN, he₀J hze₀⟩).2 U_ℂ hU_open ⟨z, hxint, rfl⟩
                  obtain ⟨w', hw'int, rfl⟩ := hwU
                  exact (TauCeti.mem_jordanOutside_iff.mp (hAout_sub hwO))
                    ((htoC_fromC D_ℂ hfill_ball3).subset ⟨w'.2, hCD (interior_subset hw'int)⟩)
                · exact disjoint_left.mp hCdisj hxint
                    ⟨z, TauCeti.subset_filledHull (he₀J hze₀), rfl⟩
        · obtain ⟨i, -, hCi⟩ := Finset.mem_biUnion.mp hCBi
          obtain ⟨C_ℂ, hCC, rfl⟩ := Finset.mem_image.mp hCi
          obtain ⟨J, hJC, hCC_eq, hJ_loc, hJ_dich, hv₂, hJin_sub, hJin_disj⟩ :=
            (Δ i).cell_jordan C_ℂ hCC
          obtain ⟨_, hint_eq, hfr_eq, eC, heC_int, heC_fr⟩ :=
            hcell_push_topo i C_ℂ hCC J hJC hCC_eq
          refine ⟨eC, heC_int, heC_fr, ?_, ?_, ?_, ?_⟩
          · rw [hfr_eq, hG_ext_locus]
            exact (hfromC_mono hJ_loc).trans (subset_union_right.trans'
              (subset_iUnion (fun j ↦ fromC (Δ j).graph.locus) i))
          · intro e he
            rcases Finset.mem_union.mp he with heP₂ | heBi
            · by_cases hei : e ∈ (G_i i).edges
              · obtain ⟨e_ℂ, heC, rfl⟩ :=
                  (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hei |>
                    Finset.mem_image.mp)
                rcases hJ_dich e_ℂ heC with h1 | h2
                · exact Or.inl (hfr_eq.symm ▸ hfromC_mono h1)
                · right; rw [hfr_eq, disjoint_left]; rintro x ⟨⟨z, hze, rfl⟩, hnv⟩ ⟨z', hz'J, hEq⟩
                  have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
                  have hnvC : (z : ℂ) ∉ ((Δ i).graph.verts : Set ℂ) := fun h ↦
                    hnv (hV_ext_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨i, z, h, rfl⟩))
                  exact disjoint_left.mp h2 ⟨hze, hnvC⟩ (hz ▸ hz'J)
              · right; rw [hfr_eq, disjoint_left]; rintro x ⟨hxe, hnv⟩ ⟨z, hzJ, rfl⟩
                have hzcl : (z : ℂ) ∈ closure (D i).region :=
                  (Δ i).locus_subset_closure (hJ_loc hzJ)
                have hzcar : (z : ℂ) ∈ toC P'.carrier :=
                  ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸
                    (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, heP₂, hxe⟩))⟩
                have hzDi : (z : ℂ) ∈ (D i).graph.locus :=
                  (hD_cl_eq i ▸ hzcl).resolve_left fun hreg ↦ (hD_reg_sub i hreg).2 hzcar
                rw [(D i).graph.locus_def] at hzDi
                obtain ⟨e₀, he₀, hze₀⟩ := mem_iUnion₂.mp hzDi
                rcases hGJ_edge_dich e₀ ((hD_sub_GJ i).1 he₀) with
                    ⟨e_S, heS, heS_D, he₀_eq⟩ | ⟨_, hdisj⟩
                · obtain ⟨e', he', he_sub⟩ := hP₂_edges_sub e heP₂
                  have he'_eq : e' = e_S := by
                    by_contra hne'
                    exact hnv (Finset.mem_coe.mpr (Finset.mem_union_left _
                      (Finset.mem_coe.mp (hP₂_verts.symm ▸ Or.inr
                        (P'.graph.edge_disj e' he' e_S heS hne'
                          ⟨he_sub hxe, (he₀_eq ▸ hze₀).2⟩)))))
                  exact hei ((hseam_match i e₀ he₀ e_S heS heS_D he₀_eq e).mpr
                    ⟨heP₂, he'_eq ▸ he_sub⟩).1
                · have hznGJ : (z : ℂ) ∉ (G_J.verts : Set ℂ) := fun h ↦
                    hnv (hV_ext_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨i, z,
                      (Δ i).verts_subset (hGJ_vert_in_D i z h
                        ((D i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₀, he₀, hze₀⟩)), rfl⟩))
                  exact disjoint_left.mp hdisj ⟨hze₀, hznGJ⟩ hzcar
            · obtain ⟨j, -, hej⟩ := Finset.mem_biUnion.mp heBi
              obtain ⟨e_ℂ, heC, rfl⟩ :=
                (pushPlanarGraph_edges φ (Δ j).graph (hΔ_loc_sub_ball3 j) ▸ hej |>
                  Finset.mem_image.mp)
              by_cases hji : j = i
              · subst hji
                rcases hJ_dich e_ℂ heC with h1 | h2
                · exact Or.inl (hfr_eq.symm ▸ hfromC_mono h1)
                · right; rw [hfr_eq, disjoint_left]; rintro x ⟨⟨z, hze, rfl⟩, hnv⟩ ⟨z', hz'J, hEq⟩
                  have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
                  have hnvC : (z : ℂ) ∉ ((Δ j).graph.verts : Set ℂ) := fun h ↦
                    hnv (hV_ext_eq.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, z, h, rfl⟩))
                  exact disjoint_left.mp h2 ⟨hze, hnvC⟩ (hz ▸ hz'J)
              · right; rw [hfr_eq, disjoint_left]; rintro x ⟨⟨z, hze, rfl⟩, hnv⟩ ⟨z', hz'J, hEq⟩
                have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
                have hcli : (z : ℂ) ∈ closure (D i).region :=
                  (Δ i).locus_subset_closure (hJ_loc (hz ▸ hz'J))
                have hclj : (z : ℂ) ∈ closure (D j).region := (Δ j).locus_subset_closure
                  ((Δ j).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
                have hzGJ : (z : ℂ) ∈ G_J.verts := hD_cl_inter i j (Ne.symm hji) ⟨hcli, hclj⟩
                have hzDi : (z : ℂ) ∈ (D i).graph.locus := (hD_cl_eq i ▸ hcli).resolve_left fun hr ↦
                  by
                    obtain ⟨y, hyi, hyj⟩ :=
                      _root_.mem_closure_iff.mp hclj _ (D i).isOpen_region hr
                    exact disjoint_left.mp (hD_reg_disj (Ne.symm hji)) hyi hyj
                exact hnv (hV_ext_eq.symm ▸ Or.inr (mem_iUnion.mpr
                  ⟨i, z, (Δ i).verts_subset (hGJ_vert_in_D i z hzGJ hzDi), rfl⟩))
          · obtain ⟨v₁, hv₁, v₂, hv₂', hne, h1, h2⟩ := hv₂
            have h1b : v₁ ∈ ball (0 : ℂ) 3 :=
              hΔ_loc_sub_ball3 i ((Δ i).graph.verts_subset_locus hv₁)
            have h2b : v₂ ∈ ball (0 : ℂ) 3 :=
              hΔ_loc_sub_ball3 i ((Δ i).graph.verts_subset_locus hv₂')
            refine ⟨ψ ⟨v₁, h1b⟩, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_coe.mp
                ((pushPlanarGraph_verts φ (Δ i).graph (hΔ_loc_sub_ball3 i)).symm ▸
                  ⟨⟨v₁, h1b⟩, hv₁, rfl⟩)⟩),
              ψ ⟨v₂, h2b⟩, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_coe.mp
                ((pushPlanarGraph_verts φ (Δ i).graph (hΔ_loc_sub_ball3 i)).symm ▸
                  ⟨⟨v₂, h2b⟩, hv₂', rfl⟩)⟩),
              fun h ↦ hne (congrArg (Subtype.val : ball (0 : ℂ) 3 → ℂ) (hψ_inj h)),
              hfr_eq.symm ▸ ⟨⟨v₁, h1b⟩, h1, rfl⟩, hfr_eq.symm ▸ ⟨⟨v₂, h2b⟩, h2, rfl⟩⟩
          · rw [hint_eq, hG_ext_locus, disjoint_union_right]
            refine ⟨disjoint_left.mpr (by
              rintro x ⟨z, hzI, rfl⟩ hxP₂
              exact (hD_reg_sub i (hJin_sub hzI)).2
                ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸ hxP₂)⟩),
              disjoint_iUnion_right.mpr fun j ↦ ?_⟩
            by_cases hji : j = i
            · subst hji; exact hfromC_disj hJin_disj
            · rw [disjoint_left]; rintro x ⟨z, hzI, rfl⟩ ⟨z', hz'loc, hEq⟩
              have hz : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
              have hzreg : (z : ℂ) ∈ (D i).region := hJin_sub hzI
              have hzclj : (z : ℂ) ∈ closure (D j).region :=
                (Δ j).locus_subset_closure (hz ▸ hz'loc)
              obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp hzclj _ (D i).isOpen_region hzreg
              exact disjoint_left.mp (hD_reg_disj (Ne.symm hji)) hyi hyj
      cell_disj := fun C₁ hC₁ C₂ hC₂ hne ↦ by
        have hcase_Pi : ∀ CP ∈ P₂.cells, ∀ i : Fin m, ∀ C_ℂ ∈ (Δ i).cells,
            CP ∩ fromC C_ℂ ⊆ G_ext.locus := by
          intro CP hCP i C_ℂ hCC; rintro x ⟨hxP, ⟨z, hzC, rfl⟩⟩
          have hzcl : (z : ℂ) ∈ closure (D i).region :=
            (Δ i).cells_cover ▸ mem_iUnion₂.mpr ⟨C_ℂ, hCC, hzC⟩
          have hzcar : (z : ℂ) ∈ toC P'.carrier :=
            ⟨z.2, hP₂_car ▸ (P₂.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨CP, hCP, hxP⟩)⟩
          have hzDi : (z : ℂ) ∈ (D i).graph.locus :=
            (hD_cl_eq i ▸ hzcl).resolve_left fun hreg ↦ (hD_reg_sub i hreg).2 hzcar
          rw [hG_ext_locus]; exact Or.inr (mem_iUnion.mpr ⟨i, z, (Δ i).locus_subset hzDi, rfl⟩)
        rcases Finset.mem_union.mp hC₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hC₂ with h2 | h2
        · exact (P₂.cell_disj C₁ h1 C₂ h2 hne).trans (hG_ext_locus.symm ▸ subset_union_left)
        · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨C₂C, hC₂C, rfl⟩ := Finset.mem_image.mp hi
          exact hcase_Pi C₁ h1 i C₂C hC₂C
        · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨C₁C, hC₁C, rfl⟩ := Finset.mem_image.mp hi
          rw [inter_comm]; exact hcase_Pi C₂ h2 i C₁C hC₁C
        · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨C₁C, hC₁C, rfl⟩ := Finset.mem_image.mp hi
          obtain ⟨C₂C, hC₂C, rfl⟩ := Finset.mem_image.mp hj
          by_cases hij : i = j
          · subst hij
            have hneC : C₁C ≠ C₂C := fun h ↦ hne (congrArg fromC h)
            rintro x ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
            have hz : (z₂ : ℂ) = z₁ := congrArg Subtype.val (hψ_inj hEq)
            rw [hG_ext_locus]
            exact Or.inr (mem_iUnion.mpr ⟨i, z₁, (Δ i).cell_disj C₁C hC₁C C₂C hC₂C hneC
              ⟨hz₁, hz ▸ hz₂⟩, rfl⟩)
          · rintro x ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
            have hz : (z₂ : ℂ) = z₁ := congrArg Subtype.val (hψ_inj hEq)
            have hcli : (z₁ : ℂ) ∈ closure (D i).region :=
              (Δ i).cells_cover ▸ mem_iUnion₂.mpr ⟨C₁C, hC₁C, hz₁⟩
            have hclj : (z₁ : ℂ) ∈ closure (D j).region :=
              (Δ j).cells_cover ▸ mem_iUnion₂.mpr ⟨C₂C, hC₂C, hz ▸ hz₂⟩
            have hzDi : (z₁ : ℂ) ∈ (D i).graph.locus := (hD_cl_eq i ▸ hcli).resolve_left fun hr ↦ by
              obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp hclj _ (D i).isOpen_region hr
              exact disjoint_left.mp (hD_reg_disj hij) hyi hyj
            rw [hG_ext_locus]
            exact Or.inr (mem_iUnion.mpr ⟨i, z₁, (Δ i).locus_subset hzDi, rfl⟩)
      edge_cells := fun e he ↦ by
        have hC_ne_P : ∀ CP ∈ P₂.cells, ∀ j : Fin m, ∀ C_ℂ ∈ (Δ j).cells, CP ≠ fromC C_ℂ := by
          intro CP hCP j C_ℂ hCC hEq
          obtain ⟨J, hJC, hCC_eq, _, _, _, hJin_sub, _⟩ := (Δ j).cell_jordan C_ℂ hCC
          obtain ⟨w, hwI⟩ := hJC.isConnected_jordanInside.nonempty
          have hwC : w ∈ C_ℂ := hCC_eq.symm ▸ TauCeti.jordanInside_subset_filledHull J hwI
          have hw3 : w ∈ ball (0 : ℂ) 3 := (hD_cl_sub_DC j).trans hfill_ball3
            ((Δ j).cells_cover ▸ mem_iUnion₂.mpr ⟨C_ℂ, hCC, hwC⟩)
          exact (hD_reg_sub j (hJin_sub hwI)).2 ⟨hw3, hP₂_car ▸ (P₂.carrier_def.symm ▸
            mem_iUnion₂.mpr ⟨CP, hCP, hEq.symm ▸ ⟨⟨w, hw3⟩, hwC, rfl⟩⟩)⟩
        have hedge_only_own : ∀ i j : Fin m, i ≠ j → ∀ e_ℂ ∈ (Δ i).graph.edges,
            ∀ C_ℂ ∈ (Δ j).cells, ¬ fromC e_ℂ ⊆ fromC C_ℂ := by
          intro i j hij e_ℂ heC C_ℂ hCC hsub
          obtain ⟨z, hze, hznv⟩ := (Δ i).graph.edge_sdiff_verts_nonempty heC
          have hz3 : z ∈ ball (0 : ℂ) 3 := hΔ_loc_sub_ball3 i
            ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
          obtain ⟨z', hz'C, hEq⟩ := hsub ⟨⟨z, hz3⟩, hze, rfl⟩
          have hzEq : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
          have hzC : z ∈ C_ℂ := hzEq ▸ hz'C
          have hcli : z ∈ closure (D i).region := (Δ i).locus_subset_closure
            ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
          have hclj : z ∈ closure (D j).region :=
            (Δ j).cells_cover ▸ mem_iUnion₂.mpr ⟨C_ℂ, hCC, hzC⟩
          have hzGJ : z ∈ G_J.verts := hD_cl_inter i j hij ⟨hcli, hclj⟩
          have hzDi : z ∈ (D i).graph.locus := (hD_cl_eq i ▸ hcli).resolve_left fun hr ↦ by
            obtain ⟨y, hyi, hyj⟩ := _root_.mem_closure_iff.mp hclj _ (D i).isOpen_region hr
            exact disjoint_left.mp (hD_reg_disj hij) hyi hyj
          exact hznv ((Δ i).verts_subset (hGJ_vert_in_D i z hzGJ hzDi))
        have hseam_two_cells : ∀ i : Fin m, ∀ e_ℂ ∈ (Δ i).graph.edges,
            fromC e_ℂ ∈ P₂.graph.edges →
            ∀ e₀ ∈ (D i).graph.edges, ∀ e_S ∈ P'.graph.edges,
            e₀ = toC e_S → e_ℂ ⊆ e₀ →
            ∃ C₁ ∈ C_ext, ∃ C₂ ∈ C_ext, C₁ ≠ C₂ ∧ fromC e_ℂ ⊆ C₁ ∧ fromC e_ℂ ⊆ C₂ ∧
              ∀ C ∈ C_ext, fromC e_ℂ ⊆ C → C = C₁ ∨ C = C₂ := by
          intro i e_ℂ heC heP₂ e₀ he₀ e_S heS he₀_eq hsub₀
          have heC_loc : e_ℂ ⊆ (D i).graph.locus := hsub₀.trans fun w hw ↦
            (D i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₀, he₀, hw⟩
          obtain ⟨C_ℂ, ⟨hCC, heCC⟩, hCC_uniq⟩ := (Δ i).boundary_edge_unique_cell e_ℂ heC heC_loc
          have hCP_ex : ∃ C_P ∈ P₂.cells, fromC e_ℂ ⊆ C_P := by
            rcases P₂.edge_cells (fromC e_ℂ) heP₂ with ⟨C, ⟨hC, hsub⟩, _⟩ |
                ⟨C, hC, _, _, _, hsub, _, _⟩
            · exact ⟨C, hC, hsub⟩
            · exact ⟨C, hC, hsub⟩
          obtain ⟨C_P, hCP, hCP_sub⟩ := hCP_ex
          have hCP_uniq : ∀ C ∈ P₂.cells, fromC e_ℂ ⊆ C → C = C_P := fun C hC hsub ↦ by
            by_contra hneC
            have hsub_eS : ∀ Dc ∈ P₂.cells, fromC e_ℂ ⊆ Dc → e_S ⊆ Dc := by
              intro Dc hDc hsubD
              obtain ⟨x, hxe, hnv⟩ := P₂.graph.edge_sdiff_verts_nonempty heP₂
              have hxeS : x ∈ e_S := by
                obtain ⟨z, hz, rfl⟩ := hxe; exact (he₀_eq ▸ hsub₀ hz).2
              have hnvP' : x ∉ (P'.graph.verts : Set S) := fun h ↦
                hnv (hP₂_verts.symm ▸ Or.inr h)
              obtain ⟨_, _, _, _, hfd, _, hdj⟩ := P'.cell_disk Dc (hP₂_cells ▸ hDc)
              have hxfr : x ∈ frontier Dc :=
                ⟨(P'.isClosed_cell (hP₂_cells ▸ hDc)).closure_eq.symm ▸ hsubD hxe,
                  fun hi ↦ disjoint_left.mp hdj hi
                    (P'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_S, heS, hxeS⟩)⟩
              exact ((hfd e_S heS).resolve_right fun h ↦
                disjoint_left.mp h ⟨hxeS, hnvP'⟩ hxfr).trans
                (frontier_subset_closure.trans
                  (P'.isClosed_cell (hP₂_cells ▸ hDc)).closure_eq.subset)
            exact hseam_one_cell i e₀ he₀ e_S heS he₀_eq C (hP₂_cells ▸ hC) C_P (hP₂_cells ▸ hCP)
              hneC (hsub_eS C hC hsub) (hsub_eS C_P hCP hCP_sub)
          refine ⟨C_P, Finset.mem_union_left _ hCP,
            fromC C_ℂ, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hCC⟩),
            hC_ne_P C_P hCP i C_ℂ hCC, hCP_sub, hfromC_mono heCC, ?_⟩
          intro C hC hsubC
          rcases Finset.mem_union.mp hC with hCP' | hCBi
          · exact Or.inl (hCP_uniq C hCP' hsubC)
          · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hCBi
            obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hj
            by_cases hji : j = i
            · subst hji; right
              have hsubC' : e_ℂ ⊆ C' := by
                intro z hz
                have hz3 : z ∈ ball (0 : ℂ) 3 := hΔ_loc_sub_ball3 j
                  ((Δ j).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hz⟩)
                obtain ⟨z', hz', hEq⟩ := hsubC ⟨⟨z, hz3⟩, hz, rfl⟩
                have hzEq : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
                exact hzEq ▸ hz'
              exact congrArg fromC (hCC_uniq C' ⟨hC', hsubC'⟩)
            · exact (hedge_only_own i j (Ne.symm hji) e_ℂ heC C' hC' hsubC).elim
        rcases Finset.mem_union.mp he with heP₂ | heBi
        · by_cases hex : ∃ i : Fin m, e ∈ (G_i i).edges
          · obtain ⟨i, hei⟩ := hex
            obtain ⟨e_ℂ, heC, rfl⟩ :=
              (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hei |>
                Finset.mem_image.mp)
            have hcl := (hΔ_edge_class i e_ℂ heC).resolve_right fun hdisj ↦ by
              obtain ⟨z, hze, hznv⟩ := (Δ i).graph.edge_sdiff_verts_nonempty heC
              have hz3 : z ∈ ball (0 : ℂ) 3 := hΔ_loc_sub_ball3 i
                ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
              exact disjoint_left.mp hdisj ⟨hze, hznv⟩ ⟨hz3, P'.locus_subset_carrier (hP₂_loc ▸
                (P₂.graph.locus_def.symm ▸
                  mem_iUnion₂.mpr ⟨fromC e_ℂ, heP₂, ⟨⟨z, hz3⟩, hze, rfl⟩⟩))⟩
            obtain ⟨_, e₀, he₀, e_S, heS, _, he₀_eq, hsub₀⟩ := hcl
            exact Or.inr (hseam_two_cells i e_ℂ heC heP₂ e₀ he₀ e_S heS he₀_eq hsub₀)
          · have hno_Δ : ∀ i : Fin m, ∀ C_ℂ ∈ (Δ i).cells, ¬ e ⊆ fromC C_ℂ := by
              intro i C_ℂ hCC hsub
              obtain ⟨x, hxe, hnv⟩ := P₂.graph.edge_sdiff_verts_nonempty heP₂
              obtain ⟨z, hzC, rfl⟩ := hsub hxe
              have hzcl : (z : ℂ) ∈ closure (D i).region :=
                (Δ i).cells_cover ▸ mem_iUnion₂.mpr ⟨C_ℂ, hCC, hzC⟩
              have hzcar : (z : ℂ) ∈ toC P'.carrier :=
                ⟨z.2, P'.locus_subset_carrier (hP₂_loc ▸
                  (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, heP₂, hxe⟩))⟩
              have hzDi : (z : ℂ) ∈ (D i).graph.locus :=
                (hD_cl_eq i ▸ hzcl).resolve_left fun hreg ↦ (hD_reg_sub i hreg).2 hzcar
              rw [(D i).graph.locus_def] at hzDi
              obtain ⟨e₀, he₀, hze₀⟩ := mem_iUnion₂.mp hzDi
              rcases hGJ_edge_dich e₀ ((hD_sub_GJ i).1 he₀) with
                  ⟨e_S, heS, heS_D, he₀_eq⟩ | ⟨_, hdisj⟩
              · obtain ⟨e', he', he_sub⟩ := hP₂_edges_sub e heP₂
                have he'_eq : e' = e_S := by
                  by_contra hne'
                  exact hnv (hP₂_verts.symm ▸ Or.inr
                    (P'.graph.edge_disj e' he' e_S heS hne' ⟨he_sub hxe, (he₀_eq ▸ hze₀).2⟩))
                exact hex ⟨i, ((hseam_match i e₀ he₀ e_S heS heS_D he₀_eq e).mpr
                  ⟨heP₂, he'_eq ▸ he_sub⟩).1⟩
              · have hznGJ : (z : ℂ) ∉ (G_J.verts : Set ℂ) := fun h ↦ by
                  have hzloc : (z : ℂ) ∈ toC P'.graph.locus :=
                    ⟨z.2, hP₂_loc ▸ (P₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, heP₂, hxe⟩)⟩
                  exact hnv (hP₂_verts.symm ▸ Or.inl (hW_P_eq.symm ▸
                    ⟨z, ⟨Finset.mem_union_left _ h, hzloc⟩, rfl⟩))
                exact disjoint_left.mp hdisj ⟨hze₀, hznGJ⟩ hzcar
            rcases P₂.edge_cells e heP₂ with ⟨C, ⟨hC, hsub⟩, huniq⟩ |
                ⟨C₁, hC₁, C₂, hC₂, hne, h1, h2, hall⟩
            · left; refine ⟨C, ⟨Finset.mem_union_left _ hC, hsub⟩, fun D' ⟨hD', hsubD⟩ ↦ ?_⟩
              rcases Finset.mem_union.mp hD' with hDP₂ | hDBi
              · exact huniq D' ⟨hDP₂, hsubD⟩
              · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hDBi
                obtain ⟨C_ℂ, hCC, rfl⟩ := Finset.mem_image.mp hi
                exact (hno_Δ i C_ℂ hCC hsubD).elim
            · right
              refine ⟨C₁, Finset.mem_union_left _ hC₁, C₂, Finset.mem_union_left _ hC₂, hne, h1, h2,
                fun D' hD' hsubD ↦ ?_⟩
              rcases Finset.mem_union.mp hD' with hDP₂ | hDBi
              · exact hall D' hDP₂ hsubD
              · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hDBi
                obtain ⟨C_ℂ, hCC, rfl⟩ := Finset.mem_image.mp hi
                exact (hno_Δ i C_ℂ hCC hsubD).elim
        · obtain ⟨i, -, hei⟩ := Finset.mem_biUnion.mp heBi
          obtain ⟨e_ℂ, heC, rfl⟩ :=
            (pushPlanarGraph_edges φ (Δ i).graph (hΔ_loc_sub_ball3 i) ▸ hei |>
              Finset.mem_image.mp)
          rcases hΔ_edge_class i e_ℂ heC with ⟨heP₂, e₀, he₀, e_S, heS, _, he₀_eq, hsub₀⟩ |
              hdisj_car
          · exact Or.inr (hseam_two_cells i e_ℂ heC heP₂ e₀ he₀ e_S heS he₀_eq hsub₀)
          · have hno_P₂ : ∀ CP ∈ P₂.cells, ¬ fromC e_ℂ ⊆ CP := fun CP hCP hsub ↦ by
              obtain ⟨z, hze, hznv⟩ := (Δ i).graph.edge_sdiff_verts_nonempty heC
              have hz3 : z ∈ ball (0 : ℂ) 3 := hΔ_loc_sub_ball3 i
                ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hze⟩)
              exact disjoint_left.mp hdisj_car ⟨hze, hznv⟩ ⟨hz3, hP₂_car ▸
                (P₂.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨CP, hCP, hsub ⟨⟨z, hz3⟩, hze, rfl⟩⟩)⟩
            have hpull : ∀ e_ℂ ∈ (Δ i).graph.edges, ∀ C' : Set ℂ,
                fromC e_ℂ ⊆ fromC C' → e_ℂ ⊆ C' := fun e_ℂ heC C' hsub z hz ↦ by
              have hz3 : z ∈ ball (0 : ℂ) 3 := hΔ_loc_sub_ball3 i
                ((Δ i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e_ℂ, heC, hz⟩)
              obtain ⟨z', hz', hEq⟩ := hsub ⟨⟨z, hz3⟩, hz, rfl⟩
              have hzEq : (z' : ℂ) = z := congrArg Subtype.val (hψ_inj hEq)
              exact hzEq ▸ hz'
            rcases (Δ i).edge_dichotomy e_ℂ heC with ⟨e₀, he₀, hsub₀⟩ | hint
            · have heC_loc : e_ℂ ⊆ (D i).graph.locus := hsub₀.trans fun w hw ↦
                (D i).graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₀, he₀, hw⟩
              obtain ⟨C_ℂ, ⟨hCC, heCC⟩, hCC_uniq⟩ := (Δ i).boundary_edge_unique_cell e_ℂ heC heC_loc
              left
              refine ⟨fromC C_ℂ, ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hCC⟩), hfromC_mono heCC⟩,
                fun D' ⟨hD', hsubD⟩ ↦ ?_⟩
              rcases Finset.mem_union.mp hD' with hDP₂ | hDBi
              · exact (hno_P₂ D' hDP₂ hsubD).elim
              · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hDBi
                obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hj
                by_cases hji : j = i
                · subst hji; exact congrArg fromC (hCC_uniq C' ⟨hC', hpull e_ℂ heC C' hsubD⟩)
                · exact (hedge_only_own i j (Ne.symm hji) e_ℂ heC C' hC' hsubD).elim
            · obtain ⟨C₁, hC₁, C₂, hC₂, hne, h1, h2, hall⟩ :=
                (Δ i).interior_edge_two_cells e_ℂ heC hint
              have hC₁_b3 : C₁ ⊆ ball (0 : ℂ) 3 := fun w hw ↦
                hfill_ball3 (hD_cl_sub_DC i ((Δ i).cells_cover ▸ mem_iUnion₂.mpr ⟨C₁, hC₁, hw⟩))
              have hC₂_b3 : C₂ ⊆ ball (0 : ℂ) 3 := fun w hw ↦
                hfill_ball3 (hD_cl_sub_DC i ((Δ i).cells_cover ▸ mem_iUnion₂.mpr ⟨C₂, hC₂, hw⟩))
              right
              refine ⟨fromC C₁, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hC₁⟩),
                fromC C₂, Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hC₂⟩),
                fun hEq ↦ hne (hfromC_inj hC₁_b3 hC₂_b3 hEq),
                hfromC_mono h1, hfromC_mono h2, fun D' hD' hsubD ↦ ?_⟩
              rcases Finset.mem_union.mp hD' with hDP₂ | hDBi
              · exact (hno_P₂ D' hDP₂ hsubD).elim
              · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hDBi
                obtain ⟨C', hC', rfl⟩ := Finset.mem_image.mp hj
                by_cases hji : j = i
                · subst hji
                  exact (hall C' hC' (hpull e_ℂ heC C' hsubD)).imp
                    (congrArg fromC) (congrArg fromC)
                · exact (hedge_only_own i j (Ne.symm hji) e_ℂ heC C' hC' hsubD).elim }
  -- Step 5: Verify `P.carrier ⊆ P_ext.carrier` and `fromC (closedBall 0 1) ⊆ P_ext.carrier`!
  refine ⟨P_ext, ?_, ?_⟩
  · intro x hx
    rw [← hP'_car, ← hP₂_car, P₂.carrier_def] at hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
    exact P_ext.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, Finset.mem_union_left _ hC, hxC⟩
  · rintro _ ⟨z, hz_cb, rfl⟩
    have hzI : (z : ℂ) ∈ I_ℂ := hcb1_in hz_cb
    by_cases hzcar : (z : ℂ) ∈ toC P'.carrier
    · have hx : ψ z ∈ P₂.carrier := hP₂_car.symm ▸ hzcar.2
      rw [P₂.carrier_def] at hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      exact P_ext.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨C, Finset.mem_union_left _ hC, hxC⟩
    · have hzU : (z : ℂ) ∈ I_ℂ \ toC P'.carrier := ⟨hzI, hzcar⟩
      rw [← hU_rem_un] at hzU
      obtain ⟨i, hzi⟩ := mem_iUnion.mp hzU
      have hzcl : (z : ℂ) ∈ ⋃ C ∈ (Δ i).cells, C :=
        (Δ i).cells_cover.symm ▸ subset_closure hzi
      obtain ⟨C_ℂ, hCC, hzC⟩ := mem_iUnion₂.mp hzcl
      exact P_ext.carrier_def.symm ▸ mem_iUnion₂.mpr ⟨fromC C_ℂ, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem _ hCC⟩),
        ⟨z, hzC, rfl⟩⟩

/-! ### 3. Global Closed-Surface Disk Decomposition Theorem -/

/-- Every nonempty compact Hausdorff topological 2-manifold `S` admits a finite topological disk
decomposition `P : SurfaceDiskPatch S` covering the entire surface (`P.carrier = univ`). -/
theorem exists_surfaceDiskPatch_univ {S E : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ P : SurfaceDiskPatch S, P.carrier = univ := by
  classical
  have hchart_at : ∀ x : S, ∃ (V : Set S) (_ : IsOpen V) (hxV : x ∈ V)
      (φ : V ≃ₜ ball (0 : ℂ) 3), φ ⟨x, hxV⟩ = ⟨0, mem_ball_self (by norm_num)⟩ := fun x ↦ by
    obtain ⟨V, hV, -, hxV, φ, hφ0⟩ := exists_chart_ball_three hE isOpen_univ (mem_univ x)
    exact ⟨V, hV, hxV, φ, hφ0⟩
  choose V hV_open hxV φ hφ0 using hchart_at
  let U : S → Set S := fun x ↦
    (fun z : ball (0 : ℂ) 3 ↦ ((φ x).symm z : S)) ''
      {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ ball (0 : ℂ) 1}
  have hU_open : ∀ x : S, IsOpen (U x) := fun x ↦
    ((hV_open x).isOpenEmbedding_subtypeVal.isOpenMap.comp (φ x).symm.isOpenMap) _
      (isOpen_ball.preimage continuous_subtype_val)
  have hx_mem_U : ∀ x : S, x ∈ U x := fun x ↦ by
    refine ⟨⟨0, mem_ball_self (by norm_num)⟩, mem_ball_self one_pos, ?_⟩
    change ((φ x).symm ⟨0, _⟩ : S) = x
    rw [← hφ0 x, (φ x).symm_apply_apply]
  have hU_sub_cb : ∀ x : S, U x ⊆
      (fun z : ball (0 : ℂ) 3 ↦ ((φ x).symm z : S)) ''
        {z : ball (0 : ℂ) 3 | (z : ℂ) ∈ closedBall (0 : ℂ) 1} := fun x ↦
    image_mono fun _ hz ↦ ball_subset_closedBall hz
  obtain ⟨F, hF_cov⟩ := isCompact_univ.elim_finite_subcover U hU_open
    (fun x _ ↦ mem_iUnion.mpr ⟨x, hx_mem_U x⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty S›
    obtain ⟨x, hxF, _⟩ := mem_iUnion₂.mp (hF_cov (mem_univ x₀))
    exact ⟨x, hxF⟩
  have hind : ∀ (G : Finset S), G.Nonempty →
      ∃ P : SurfaceDiskPatch S, (⋃ x ∈ G, U x) ⊆ P.carrier := by
    intro G
    refine Finset.Nonempty.cons_induction (fun a ↦ ?_) (fun a s has hs ih ↦ ?_)
    · obtain ⟨P₀, hP₀⟩ := SurfaceDiskPatch.exists_init_chart (hV_open a) (φ a)
      refine ⟨P₀, ?_⟩
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact (hU_sub_cb a).trans hP₀.symm.subset
    · obtain ⟨P, hP⟩ := ih
      obtain ⟨P_ext, hP_sub, hcb_sub⟩ := P.exists_extend_chart (hV_open a) (φ a)
      refine ⟨P_ext, ?_⟩
      intro y hy
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp hy
      rcases Finset.mem_cons.mp hx with rfl | hxs
      · exact hcb_sub (hU_sub_cb x hyU)
      · exact hP_sub (hP (mem_iUnion₂.mpr ⟨x, hxs, hyU⟩))
  obtain ⟨P, hP⟩ := hind F hF_ne
  exact ⟨P, eq_univ_of_univ_subset (hF_cov.trans hP)⟩

/-- Corollary: every nonempty compact Hausdorff topological 2-manifold `S` admits a finite
topological disk decomposition `P : SurfaceDiskPatch S` covering `univ` in which every edge
belongs to **exactly two** distinct closed topological disk cells. -/
theorem exists_surfaceDiskPatch_two_cells {S E : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [Nonempty S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E S]
    (hE : Module.finrank ℝ E = 2) :
    ∃ P : SurfaceDiskPatch S, P.carrier = univ ∧
      ∀ e ∈ P.graph.edges, ∃ C₁ ∈ P.cells, ∃ C₂ ∈ P.cells, C₁ ≠ C₂ ∧ e ⊆ C₁ ∧ e ⊆ C₂ ∧
        ∀ C ∈ P.cells, e ⊆ C → C = C₁ ∨ C = C₂ := by
  obtain ⟨P, hP⟩ := exists_surfaceDiskPatch_univ (S := S) (E := E) hE
  refine ⟨P, hP, fun e he ↦ ?_⟩
  rcases P.edge_cells e he with ⟨C₁, ⟨hC₁, he₁⟩, huniq⟩ | h2
  · exfalso
    classical
    obtain ⟨x, hxe, hnv⟩ := P.graph.edge_sdiff_verts_nonempty he
    let W : Set S := (⋃ C ∈ P.cells.erase C₁, C)ᶜ
    have hW_open : IsOpen W :=
      (isClosed_biUnion_finset fun C hC ↦ P.isClosed_cell (Finset.mem_erase.mp hC).2).isOpen_compl
    have hxW : x ∈ W := by
      intro hxU
      obtain ⟨C, hCer, hxC⟩ := mem_iUnion₂.mp hxU
      obtain ⟨hCne, hC⟩ := Finset.mem_erase.mp hCer
      obtain ⟨_, _, _, _, hfd, _, hdj⟩ := P.cell_disk C hC
      have hxfr : x ∈ frontier C :=
        ⟨(P.isClosed_cell hC).closure_eq.symm ▸ hxC,
          fun hi ↦ disjoint_left.mp hdj hi
            (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩)⟩
      have heC : e ⊆ C := ((hfd e he).resolve_right fun hd ↦
        disjoint_left.mp hd ⟨hxe, hnv⟩ hxfr).trans
        (frontier_subset_closure.trans (P.isClosed_cell hC).closure_eq.subset)
      exact hCne (huniq C ⟨hC, heC⟩)
    have hW_sub : W ⊆ C₁ := fun y hyW ↦ by
      have hyU : y ∈ ⋃ C ∈ P.cells, C := P.carrier_def ▸ (hP.symm ▸ mem_univ y)
      obtain ⟨C, hC, hyC⟩ := mem_iUnion₂.mp hyU
      by_cases hEq : C = C₁
      · exact hEq ▸ hyC
      · exact (hyW (mem_iUnion₂.mpr ⟨C, Finset.mem_erase.mpr ⟨hEq, hC⟩, hyC⟩)).elim
    obtain ⟨_, _, _, _, _, _, hdj₁⟩ := P.cell_disk C₁ hC₁
    exact disjoint_left.mp hdj₁ (interior_maximal hW_sub hW_open hxW)
      (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩)
  · exact h2

end Homeomorph.MappingClassGroup
