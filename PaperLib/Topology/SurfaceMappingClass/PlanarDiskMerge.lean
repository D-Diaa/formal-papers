module

public import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit

import Mathlib.Topology.Connected.Basic

/-!
# Seam Merging for Planar Disk Decompositions

Given a `PlanarDomain D` partitioned along a shared boundary seam `S = closure D₁.region ∩ closure
D₂.region` into two subdomains `D₁, D₂` with disk decompositions `Δ₁, Δ₂`, this module builds a
common vertex refinement on `S` and glues `Δ₁, Δ₂` into a `PlanarDiskDecomp D`.

## Main results
- `Homeomorph.MappingClassGroup.PlanarDiskDecomp.merge_along_seam`: glues disk decompositions
  of two subdomains meeting along an interior seam `S` into a disk decomposition of the union.
-/

open Set Function Topology

namespace Homeomorph.MappingClassGroup

public section

/-- Glues disk decompositions `Δ₁` of `D₁` and `Δ₂` of `D₂` along a shared boundary seam `S`
whose open interior `S \ V_S` lies in `D.region`, producing a disk decomposition of `D`. -/
theorem PlanarDiskDecomp.merge_along_seam {D D₁ D₂ : PlanarDomain} {S : Set ℂ} {V_S : Finset ℂ}
    (hdisj_reg : Disjoint D₁.region D₂.region)
    (hreg_sub₁ : D₁.region ⊆ D.region) (hreg_sub₂ : D₂.region ⊆ D.region)
    (hcl_union : closure D.region = closure D₁.region ∪ closure D₂.region)
    (hcl_inter : closure D₁.region ∩ closure D₂.region = S)
    (hS_sub₁ : S ⊆ D₁.graph.locus) (hS_sub₂ : S ⊆ D₂.graph.locus)
    (hVS_sub₁ : V_S ⊆ D₁.graph.verts)
    (hS_int : S \ (V_S : Set ℂ) ⊆ D.region)
    (hV_orig : D.graph.verts ⊆ D₁.graph.verts ∪ D₂.graph.verts)
    (hG_loc_sub : D.graph.locus ⊆ D₁.graph.locus ∪ D₂.graph.locus)
    (hE₁_dich : ∀ e ∈ D₁.graph.edges,
      e ⊆ S ∨ (Disjoint (e \ (D₁.graph.verts : Set ℂ)) S ∧ ∃ e₀ ∈ D.graph.edges, e ⊆ e₀))
    (hE₂_dich : ∀ e ∈ D₂.graph.edges,
      e ⊆ S ∨ (Disjoint (e \ (D₂.graph.verts : Set ℂ)) S ∧ ∃ e₀ ∈ D.graph.edges, e ⊆ e₀))
    (Δ₁ : PlanarDiskDecomp D₁) (Δ₂ : PlanarDiskDecomp D₂) :
    Nonempty (PlanarDiskDecomp D) := by
  classical
  -- Step 1: Common vertex refinement of `Δ₁` and `Δ₂` on `S`.
  let W₁ : Finset ℂ := Δ₂.graph.verts.filter (fun v ↦ v ∈ S)
  obtain ⟨Δ₁', _, hV₁', _, _⟩ := Δ₁.exists_subdivide_finset W₁ fun v hv ↦
    Δ₁.locus_subset (hS_sub₁ (Finset.mem_filter.mp hv).2)
  let W₂ : Finset ℂ := Δ₁.graph.verts.filter (fun v ↦ v ∈ S)
  obtain ⟨Δ₂', _, hV₂', _, _⟩ := Δ₂.exists_subdivide_finset W₂ fun v hv ↦
    Δ₂.locus_subset (hS_sub₂ (Finset.mem_filter.mp hv).2)
  have hverts_S : (Δ₁'.graph.verts : Set ℂ) ∩ S = (Δ₂'.graph.verts : Set ℂ) ∩ S := by
    ext v; simp only [mem_inter_iff, Finset.mem_coe, hV₁', hV₂', W₁, W₂, Finset.mem_union,
      Finset.mem_filter]
    tauto
  have hedge_cl₁ : ∀ e ∈ Δ₁'.graph.edges, e ⊆ closure D₁.region := fun e he z hz ↦
    Δ₁'.locus_subset_closure (Δ₁'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩)
  have hedge_cl₂ : ∀ e ∈ Δ₂'.graph.edges, e ⊆ closure D₂.region := fun e he z hz ↦
    Δ₂'.locus_subset_closure (Δ₂'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩)
  have hcell_cl₁ : ∀ C ∈ Δ₁'.cells, C ⊆ closure D₁.region := fun C hC z hz ↦
    Δ₁'.cells_cover ▸ mem_iUnion₂.mpr ⟨C, hC, hz⟩
  have hcell_cl₂ : ∀ C ∈ Δ₂'.cells, C ⊆ closure D₂.region := fun C hC z hz ↦
    Δ₂'.cells_cover ▸ mem_iUnion₂.mpr ⟨C, hC, hz⟩
  have hdich₁ : ∀ e ∈ Δ₁'.graph.edges,
      e ⊆ S ∨ Disjoint (e \ (Δ₁'.graph.verts : Set ℂ)) S := by
    intro e he
    rcases Δ₁'.edge_dichotomy e he with ⟨e₁, he₁, hsub⟩ | hint
    · rcases hE₁_dich e₁ he₁ with he₁S | ⟨hdisj, -⟩
      · exact Or.inl (hsub.trans he₁S)
      · right; rw [disjoint_left]; rintro z ⟨hze, hzV⟩ hzS
        have hzV₁ : z ∉ (D₁.graph.verts : Set ℂ) := fun h ↦ hzV (Δ₁'.verts_subset h)
        exact disjoint_left.mp hdisj ⟨hsub hze, hzV₁⟩ hzS
    · right; rw [disjoint_left]; rintro z hz hzS
      have hzD₁ : z ∈ D₁.region := hint hz
      have hz_cl₂ : z ∈ closure D₂.region := (hcl_inter.symm.subset hzS).2
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz_cl₂ D₁.region D₁.isOpen_region hzD₁
      exact disjoint_left.mp hdisj_reg hw1 hw2
  have hdich₂ : ∀ e ∈ Δ₂'.graph.edges,
      e ⊆ S ∨ Disjoint (e \ (Δ₂'.graph.verts : Set ℂ)) S := by
    intro e he
    rcases Δ₂'.edge_dichotomy e he with ⟨e₂, he₂, hsub⟩ | hint
    · rcases hE₂_dich e₂ he₂ with he₂S | ⟨hdisj, -⟩
      · exact Or.inl (hsub.trans he₂S)
      · right; rw [disjoint_left]; rintro z ⟨hze, hzV⟩ hzS
        have hzV₂ : z ∉ (D₂.graph.verts : Set ℂ) := fun h ↦ hzV (Δ₂'.verts_subset h)
        exact disjoint_left.mp hdisj ⟨hsub hze, hzV₂⟩ hzS
    · right; rw [disjoint_left]; rintro z hz hzS
      have hzD₂ : z ∈ D₂.region := hint hz
      have hz_cl₁ : z ∈ closure D₁.region := (hcl_inter.symm.subset hzS).1
      obtain ⟨w, hw2, hw1⟩ := mem_closure_iff.mp hz_cl₁ D₂.region D₂.isOpen_region hzD₂
      exact disjoint_left.mp hdisj_reg hw1 hw2
  have hedges_S : ∀ e : Set ℂ,
      (e ∈ Δ₁'.graph.edges ∧ e ⊆ S) ↔ (e ∈ Δ₂'.graph.edges ∧ e ⊆ S) :=
    PlanarGraph.edges_on_subset_eq_of_verts_eq
      (hS_sub₁.trans Δ₁'.locus_subset) (hS_sub₂.trans Δ₂'.locus_subset)
      hdich₁ hdich₂ hverts_S
  -- Step 2: Assemble merged `PlanarGraph`.
  let G_m : PlanarGraph :=
    { verts := Δ₁'.graph.verts ∪ Δ₂'.graph.verts
      edges := Δ₁'.graph.edges ∪ Δ₂'.graph.edges
      edge_arc := fun e he ↦ by
        rcases Finset.mem_union.mp he with he1 | he2
        · obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := Δ₁'.graph.edge_arc e he1
          refine ⟨a, Finset.mem_union_left _ haV, b, Finset.mem_union_left _ hbV,
            hab, γ, hγ, rfl, ?_⟩
          ext z; simp only [mem_inter_iff, Finset.coe_union, mem_union, Finset.mem_coe]
          constructor
          · rintro ⟨hz, hv1 | hv2⟩
            · exact hinter.subset ⟨hz, hv1⟩
            · have hzS : z ∈ S := hcl_inter ▸ ⟨hedge_cl₁ _ he1 hz, by
                obtain ⟨e', he', hze'⟩ := Δ₂'.graph.vert_mem_edge z hv2
                exact hedge_cl₂ e' he' hze'⟩
              have hv1 : z ∈ (Δ₁'.graph.verts : Set ℂ) :=
                (hverts_S.symm.subset ⟨hv2, hzS⟩).1
              exact hinter.subset ⟨hz, hv1⟩
          · intro hzab
            have ⟨hz, hv1⟩ := hinter.symm.subset hzab
            exact ⟨hz, Or.inl hv1⟩
        · obtain ⟨a, haV, b, hbV, hab, γ, hγ, rfl, hinter⟩ := Δ₂'.graph.edge_arc e he2
          refine ⟨a, Finset.mem_union_right _ haV, b, Finset.mem_union_right _ hbV,
            hab, γ, hγ, rfl, ?_⟩
          ext z; simp only [mem_inter_iff, Finset.coe_union, mem_union, Finset.mem_coe]
          constructor
          · rintro ⟨hz, hv1 | hv2⟩
            · have hzS : z ∈ S := hcl_inter ▸ ⟨by
                obtain ⟨e', he', hze'⟩ := Δ₁'.graph.vert_mem_edge z hv1
                exact hedge_cl₁ e' he' hze', hedge_cl₂ _ he2 hz⟩
              have hv2 : z ∈ (Δ₂'.graph.verts : Set ℂ) := (hverts_S.subset ⟨hv1, hzS⟩).1
              exact hinter.subset ⟨hz, hv2⟩
            · exact hinter.subset ⟨hz, hv2⟩
          · intro hzab
            have ⟨hz, hv2⟩ := hinter.symm.subset hzab
            exact ⟨hz, Or.inr hv2⟩
      edge_disj := fun e₁ he₁ e₂ he₂ hne z ⟨hz1, hz2⟩ ↦ by
        simp only [Finset.coe_union, mem_union, Finset.mem_coe]
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
          rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact Or.inl (Δ₁'.graph.edge_disj e₁ h1 e₂ h2 hne ⟨hz1, hz2⟩)
        · have hzS : z ∈ S := hcl_inter ▸ ⟨hedge_cl₁ e₁ h1 hz1, hedge_cl₂ e₂ h2 hz2⟩
          rcases hdich₁ e₁ h1 with he₁S | hdisj
          · exact Or.inr (Δ₂'.graph.edge_disj e₁
              ((hedges_S e₁).mp ⟨h1, he₁S⟩).1 e₂ h2 hne ⟨hz1, hz2⟩)
          · by_contra hnot; push Not at hnot
            exact disjoint_left.mp hdisj ⟨hz1, hnot.1⟩ hzS
        · have hzS : z ∈ S := hcl_inter ▸ ⟨hedge_cl₁ e₂ h2 hz2, hedge_cl₂ e₁ h1 hz1⟩
          rcases hdich₂ e₁ h1 with he₁S | hdisj
          · exact Or.inl (Δ₁'.graph.edge_disj e₁
              ((hedges_S e₁).mpr ⟨h1, he₁S⟩).1 e₂ h2 hne ⟨hz1, hz2⟩)
          · by_contra hnot; push Not at hnot
            exact disjoint_left.mp hdisj ⟨hz1, hnot.2⟩ hzS
        · exact Or.inr (Δ₂'.graph.edge_disj e₁ h1 e₂ h2 hne ⟨hz1, hz2⟩)
      vert_mem_edge := fun v hv ↦ by
        rcases Finset.mem_union.mp hv with hv1 | hv2
        · obtain ⟨e, he, hve⟩ := Δ₁'.graph.vert_mem_edge v hv1
          exact ⟨e, Finset.mem_union_left _ he, hve⟩
        · obtain ⟨e, he, hve⟩ := Δ₂'.graph.vert_mem_edge v hv2
          exact ⟨e, Finset.mem_union_right _ he, hve⟩ }
  have hGm_loc : G_m.locus = Δ₁'.graph.locus ∪ Δ₂'.graph.locus := by
    simp only [PlanarGraph.locus_def, G_m]
    ext z; simp only [mem_iUnion, Finset.mem_union, mem_union, exists_prop]
    exact ⟨fun ⟨i, hi, hzi⟩ ↦
        hi.elim (fun h ↦ Or.inl ⟨i, h, hzi⟩) (fun h ↦ Or.inr ⟨i, h, hzi⟩),
      fun h ↦ h.elim (fun ⟨i, hi, hzi⟩ ↦ ⟨i, Or.inl hi, hzi⟩)
        (fun ⟨i, hi, hzi⟩ ↦ ⟨i, Or.inr hi, hzi⟩)⟩
  have hdisj_reg_cl₂ : Disjoint D₁.region (closure D₂.region) := by
    rw [disjoint_left]; intro z hz1 hz2
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.mp hz2 D₁.region D₁.isOpen_region hz1
    exact disjoint_left.mp hdisj_reg hw1 hw2
  have hdisj_reg_cl₁ : Disjoint D₂.region (closure D₁.region) := by
    rw [disjoint_left]; intro z hz2 hz1
    obtain ⟨w, hw2, hw1⟩ := mem_closure_iff.mp hz1 D₂.region D₂.isOpen_region hz2
    exact disjoint_left.mp hdisj_reg hw1 hw2
  have hcells_disj : Disjoint Δ₁'.cells Δ₂'.cells := by
    rw [Finset.disjoint_left]; intro C hC1 hC2
    obtain ⟨J, hJ, rfl, -, -, -, hJin₁, -⟩ := Δ₁'.cell_jordan C hC1
    obtain ⟨z, hz⟩ := hJ.isConnected_jordanInside.nonempty
    exact disjoint_left.mp hdisj_reg_cl₂ (hJin₁ hz)
      (hcell_cl₂ _ hC2 (TauCeti.jordanInside_subset_filledHull J hz))
  have hno_cross₁ : ∀ e ∈ Δ₁'.graph.edges, ¬(e ⊆ S) →
      ∀ C ∈ Δ₂'.cells, ¬(e ⊆ C) :=
    fun e he hnotS C hC heC ↦ hnotS fun z hze ↦
      hcl_inter ▸ ⟨hedge_cl₁ e he hze, hcell_cl₂ C hC (heC hze)⟩
  have hno_cross₂ : ∀ e ∈ Δ₂'.graph.edges, ¬(e ⊆ S) →
      ∀ C ∈ Δ₁'.cells, ¬(e ⊆ C) :=
    fun e he hnotS C hC heC ↦ hnotS fun z hze ↦
      hcl_inter ▸ ⟨hcell_cl₁ C hC (heC hze), hedge_cl₂ e he hze⟩
  refine ⟨{
    graph := G_m
    cells := Δ₁'.cells ∪ Δ₂'.cells
    verts_subset :=
      hV_orig.trans (Finset.union_subset_union Δ₁'.verts_subset Δ₂'.verts_subset)
    locus_subset := by
      rw [hGm_loc]
      exact hG_loc_sub.trans (union_subset_union Δ₁'.locus_subset Δ₂'.locus_subset)
    locus_subset_closure := by
      rw [hGm_loc, hcl_union]
      exact union_subset_union Δ₁'.locus_subset_closure Δ₂'.locus_subset_closure
    edge_dichotomy := fun e he ↦ by
      by_cases heS : e ⊆ S
      · right; intro z ⟨hze, hzV⟩
        exact hS_int ⟨heS hze, fun hzVS ↦
          hzV (Finset.mem_union_left _ (Δ₁'.verts_subset (hVS_sub₁ hzVS)))⟩
      · rcases Finset.mem_union.mp he with h1 | h2
        · rcases Δ₁'.edge_dichotomy e h1 with ⟨e₁, he₁, hsub⟩ | hint
          · rcases hE₁_dich e₁ he₁ with he₁S | ⟨-, e₀, he₀, he₁e₀⟩
            · exact (heS (hsub.trans he₁S)).elim
            · exact Or.inl ⟨e₀, he₀, hsub.trans he₁e₀⟩
          · right; intro z ⟨hze, hzV⟩
            exact hreg_sub₁ (hint ⟨hze, fun h ↦ hzV (Finset.mem_union_left _ h)⟩)
        · rcases Δ₂'.edge_dichotomy e h2 with ⟨e₂, he₂, hsub⟩ | hint
          · rcases hE₂_dich e₂ he₂ with he₂S | ⟨-, e₀, he₀, he₂e₀⟩
            · exact (heS (hsub.trans he₂S)).elim
            · exact Or.inl ⟨e₀, he₀, hsub.trans he₂e₀⟩
          · right; intro z ⟨hze, hzV⟩
            exact hreg_sub₂ (hint ⟨hze, fun h ↦ hzV (Finset.mem_union_right _ h)⟩)
    cells_cover := by
      rw [hcl_union, ← Δ₁'.cells_cover, ← Δ₂'.cells_cover]
      ext z; simp only [mem_iUnion, Finset.mem_union, mem_union, exists_prop]
      exact ⟨fun ⟨i, hi, hzi⟩ ↦
          hi.elim (fun h ↦ Or.inl ⟨i, h, hzi⟩) (fun h ↦ Or.inr ⟨i, h, hzi⟩),
        fun h ↦ h.elim (fun ⟨i, hi, hzi⟩ ↦ ⟨i, Or.inl hi, hzi⟩)
          (fun ⟨i, hi, hzi⟩ ↦ ⟨i, Or.inr hi, hzi⟩)⟩
    cell_jordan := fun C hC ↦ by
      rcases Finset.mem_union.mp hC with h1 | h2
      · obtain ⟨J, hJ, rfl, hJ_loc, hJ_dich,
            ⟨v₁, hv₁, v₂, hv₂, hne12, hv₁J, hv₂J⟩, hJ_in, hJ_disj⟩ :=
          Δ₁'.cell_jordan C h1
        refine ⟨J, hJ, rfl, hGm_loc ▸ hJ_loc.trans subset_union_left, ?_,
          ⟨v₁, Finset.mem_union_left _ hv₁, v₂, Finset.mem_union_left _ hv₂,
            hne12, hv₁J, hv₂J⟩,
          hJ_in.trans hreg_sub₁, ?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he1 | he2
          · rcases hJ_dich e he1 with hsub | hdisj
            · exact Or.inl hsub
            · exact Or.inr (hdisj.mono_left (by
                rintro z ⟨hze, hzV⟩
                exact ⟨hze, fun h ↦ hzV (Finset.mem_union_left _ h)⟩))
          · rcases hdich₂ e he2 with he2S | hdisjS
            · have he1 := ((hedges_S e).mpr ⟨he2, he2S⟩).1
              rcases hJ_dich e he1 with hsub | hdisj
              · exact Or.inl hsub
              · exact Or.inr (hdisj.mono_left (by
                  rintro z ⟨hze, hzV⟩
                  exact ⟨hze, fun h ↦ hzV (Finset.mem_union_left _ h)⟩))
            · right; rw [disjoint_left]; rintro z ⟨hze, hzV⟩ hzJ
              have hzS : z ∈ S :=
                hcl_inter ▸ ⟨Δ₁'.locus_subset_closure (hJ_loc hzJ), hedge_cl₂ e he2 hze⟩
              exact disjoint_left.mp hdisjS
                ⟨hze, fun h ↦ hzV (Finset.mem_union_right _ h)⟩ hzS
        · rw [hGm_loc, disjoint_union_right]
          exact ⟨hJ_disj, hdisj_reg_cl₂.mono hJ_in Δ₂'.locus_subset_closure⟩
      · obtain ⟨J, hJ, rfl, hJ_loc, hJ_dich,
            ⟨v₁, hv₁, v₂, hv₂, hne12, hv₁J, hv₂J⟩, hJ_in, hJ_disj⟩ :=
          Δ₂'.cell_jordan C h2
        refine ⟨J, hJ, rfl, hGm_loc ▸ hJ_loc.trans subset_union_right, ?_,
          ⟨v₁, Finset.mem_union_right _ hv₁, v₂, Finset.mem_union_right _ hv₂,
            hne12, hv₁J, hv₂J⟩,
          hJ_in.trans hreg_sub₂, ?_⟩
        · intro e he
          rcases Finset.mem_union.mp he with he1 | he2
          · rcases hdich₁ e he1 with he1S | hdisjS
            · have he2 := ((hedges_S e).mp ⟨he1, he1S⟩).1
              rcases hJ_dich e he2 with hsub | hdisj
              · exact Or.inl hsub
              · exact Or.inr (hdisj.mono_left (by
                  rintro z ⟨hze, hzV⟩
                  exact ⟨hze, fun h ↦ hzV (Finset.mem_union_right _ h)⟩))
            · right; rw [disjoint_left]; rintro z ⟨hze, hzV⟩ hzJ
              have hzS : z ∈ S :=
                hcl_inter ▸ ⟨hedge_cl₁ e he1 hze, Δ₂'.locus_subset_closure (hJ_loc hzJ)⟩
              exact disjoint_left.mp hdisjS
                ⟨hze, fun h ↦ hzV (Finset.mem_union_left _ h)⟩ hzS
          · rcases hJ_dich e he2 with hsub | hdisj
            · exact Or.inl hsub
            · exact Or.inr (hdisj.mono_left (by
                rintro z ⟨hze, hzV⟩
                exact ⟨hze, fun h ↦ hzV (Finset.mem_union_right _ h)⟩))
        · rw [hGm_loc, disjoint_union_right]
          exact ⟨hdisj_reg_cl₁.mono hJ_in Δ₁'.locus_subset_closure, hJ_disj⟩
    cell_disj := fun C₁ hC₁ C₂ hC₂ hne ↦ by
      rw [hGm_loc]
      rcases Finset.mem_union.mp hC₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp hC₂ with h2 | h2
      · exact (Δ₁'.cell_disj C₁ h1 C₂ h2 hne).trans subset_union_left
      · intro z ⟨hz1, hz2⟩
        exact Or.inl (Δ₁'.locus_subset (hS_sub₁ (hcl_inter ▸
          ⟨hcell_cl₁ C₁ h1 hz1, hcell_cl₂ C₂ h2 hz2⟩)))
      · intro z ⟨hz1, hz2⟩
        exact Or.inl (Δ₁'.locus_subset (hS_sub₁ (hcl_inter ▸
          ⟨hcell_cl₁ C₂ h2 hz2, hcell_cl₂ C₁ h1 hz1⟩)))
      · exact (Δ₂'.cell_disj C₁ h1 C₂ h2 hne).trans subset_union_right
    boundary_edge_unique_cell := fun e he he_loc ↦ by
      have hnotS : ¬(e ⊆ S) := fun heS ↦ by
        obtain ⟨z, hze, hzV⟩ := G_m.edge_sdiff_verts_nonempty he
        have hzD : z ∈ D.region := hS_int ⟨heS hze, fun h ↦
          hzV (Finset.mem_union_left _ (Δ₁'.verts_subset (hVS_sub₁ h)))⟩
        exact (D.isOpen_region.frontier_eq.subset (D.frontier_eq ▸ he_loc hze)).2 hzD
      rcases Finset.mem_union.mp he with h1 | h2
      · have he_loc₁ : e ⊆ D₁.graph.locus := by
          rcases Δ₁'.edge_dichotomy e h1 with ⟨e₁, he₁, hsub⟩ | hint
          · exact hsub.trans fun z hz ↦
              D₁.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₁, he₁, hz⟩
          · exfalso; obtain ⟨z, hze, hzV⟩ := Δ₁'.graph.edge_sdiff_verts_nonempty h1
            exact (D.isOpen_region.frontier_eq.subset (D.frontier_eq ▸ he_loc hze)).2
              (hreg_sub₁ (hint ⟨hze, hzV⟩))
        obtain ⟨C, ⟨hC1, heC⟩, huniq⟩ := Δ₁'.boundary_edge_unique_cell e h1 he_loc₁
        refine ⟨C, ⟨Finset.mem_union_left _ hC1, heC⟩, fun C' ⟨hC', heC'⟩ ↦ ?_⟩
        rcases Finset.mem_union.mp hC' with hC'1 | hC'2
        · exact huniq C' ⟨hC'1, heC'⟩
        · exact (hno_cross₁ e h1 hnotS C' hC'2 heC').elim
      · have he_loc₂ : e ⊆ D₂.graph.locus := by
          rcases Δ₂'.edge_dichotomy e h2 with ⟨e₂, he₂, hsub⟩ | hint
          · exact hsub.trans fun z hz ↦
              D₂.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e₂, he₂, hz⟩
          · exfalso; obtain ⟨z, hze, hzV⟩ := Δ₂'.graph.edge_sdiff_verts_nonempty h2
            exact (D.isOpen_region.frontier_eq.subset (D.frontier_eq ▸ he_loc hze)).2
              (hreg_sub₂ (hint ⟨hze, hzV⟩))
        obtain ⟨C, ⟨hC2, heC⟩, huniq⟩ := Δ₂'.boundary_edge_unique_cell e h2 he_loc₂
        refine ⟨C, ⟨Finset.mem_union_right _ hC2, heC⟩, fun C' ⟨hC', heC'⟩ ↦ ?_⟩
        rcases Finset.mem_union.mp hC' with hC'1 | hC'2
        · exact (hno_cross₂ e h2 hnotS C' hC'1 heC').elim
        · exact huniq C' ⟨hC'2, heC'⟩
    interior_edge_two_cells := fun e he he_int ↦ by
      by_cases heS : e ⊆ S
      · have he1 : e ∈ Δ₁'.graph.edges := by
          rcases Finset.mem_union.mp he with h1 | h2
          · exact h1
          · exact ((hedges_S e).mpr ⟨h2, heS⟩).1
        have he2 : e ∈ Δ₂'.graph.edges := ((hedges_S e).mp ⟨he1, heS⟩).1
        obtain ⟨C₁, ⟨hC1, heC1⟩, huniq1⟩ :=
          Δ₁'.boundary_edge_unique_cell e he1 (heS.trans hS_sub₁)
        obtain ⟨C₂, ⟨hC2, heC2⟩, huniq2⟩ :=
          Δ₂'.boundary_edge_unique_cell e he2 (heS.trans hS_sub₂)
        refine ⟨C₁, Finset.mem_union_left _ hC1, C₂, Finset.mem_union_right _ hC2,
          fun hEq ↦ Finset.disjoint_left.mp hcells_disj hC1 (hEq ▸ hC2), heC1, heC2, ?_⟩
        intro C hC heC
        rcases Finset.mem_union.mp hC with h1 | h2
        · exact Or.inl (huniq1 C ⟨h1, heC⟩)
        · exact Or.inr (huniq2 C ⟨h2, heC⟩)
      · rcases Finset.mem_union.mp he with h1 | h2
        · have hint1 : e \ (Δ₁'.graph.verts : Set ℂ) ⊆ D₁.region := by
            rcases Δ₁'.edge_dichotomy e h1 with ⟨e₁, he₁, hsub⟩ | hint
            · exfalso
              rcases hE₁_dich e₁ he₁ with he₁S | ⟨-, e₀, he₀, he₁e₀⟩
              · exact heS (hsub.trans he₁S)
              · obtain ⟨z, hze, hzV⟩ := G_m.edge_sdiff_verts_nonempty he
                exact (D.isOpen_region.frontier_eq.subset
                  (D.frontier_eq ▸ D.graph.locus_def.symm ▸
                    mem_iUnion₂.mpr ⟨e₀, he₀, he₁e₀ (hsub hze)⟩)).2
                  (he_int ⟨hze, hzV⟩)
            · exact hint
          obtain ⟨C₁, hC1, C₂, hC2, hne, heC1, heC2, hall⟩ :=
            Δ₁'.interior_edge_two_cells e h1 hint1
          refine ⟨C₁, Finset.mem_union_left _ hC1, C₂, Finset.mem_union_left _ hC2,
            hne, heC1, heC2, fun C hC heC ↦ ?_⟩
          rcases Finset.mem_union.mp hC with h1' | h2'
          · exact hall C h1' heC
          · exact (hno_cross₁ e h1 heS C h2' heC).elim
        · have hint2 : e \ (Δ₂'.graph.verts : Set ℂ) ⊆ D₂.region := by
            rcases Δ₂'.edge_dichotomy e h2 with ⟨e₂, he₂, hsub⟩ | hint
            · exfalso
              rcases hE₂_dich e₂ he₂ with he₂S | ⟨-, e₀, he₀, he₂e₀⟩
              · exact heS (hsub.trans he₂S)
              · obtain ⟨z, hze, hzV⟩ := G_m.edge_sdiff_verts_nonempty he
                exact (D.isOpen_region.frontier_eq.subset
                  (D.frontier_eq ▸ D.graph.locus_def.symm ▸
                    mem_iUnion₂.mpr ⟨e₀, he₀, he₂e₀ (hsub hze)⟩)).2
                  (he_int ⟨hze, hzV⟩)
            · exact hint
          obtain ⟨C₁, hC1, C₂, hC2, hne, heC1, heC2, hall⟩ :=
            Δ₂'.interior_edge_two_cells e h2 hint2
          refine ⟨C₁, Finset.mem_union_right _ hC1, C₂, Finset.mem_union_right _ hC2,
            hne, heC1, heC2, fun C hC heC ↦ ?_⟩
          rcases Finset.mem_union.mp hC with h1' | h2'
          · exact (hno_cross₂ e h2 heS C h1' heC).elim
          · exact hall C h2' heC }⟩

end

end Homeomorph.MappingClassGroup
