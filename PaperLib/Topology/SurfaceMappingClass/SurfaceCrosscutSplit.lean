module

public import PaperLib.Topology.SurfaceMappingClass.SurfaceDiskPatch
public import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies

import PaperLib.Topology.Path.Arc
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Crosscut Splitting for Surface Disk Patches

This module proves that splitting a cell of a `SurfaceDiskPatch` along a simple crosscut (or
finitely many crosscuts with pairwise disjoint open interiors) yields a refined `SurfaceDiskPatch`
with the same carrier.

## Main results
- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_split_crosscut`: splits a single cell along
  a simple crosscut between two vertices.
- `Homeomorph.MappingClassGroup.SurfaceDiskPatch.exists_split_crosscuts`: iterates crosscut
  splitting over finitely many crosscuts with pairwise disjoint interiors.
-/

public section

open Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 3. Crosscut Splitting of Surface Disk Patches -/

private lemma exists_closedBall_homeomorph_filledHull_jordan {J : Set ℂ}
    (hJ : TauCeti.IsJordanCurve J) :
    ∃ ψ : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull J,
      ((fun z : closedBall (0 : ℂ) 1 ↦ (ψ z : ℂ)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
        TauCeti.jordanInside J ∧
      ((fun z : closedBall (0 : ℂ) 1 ↦ (ψ z : ℂ)) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = J := by
  obtain ⟨eJ⟩ := TauCeti.isJordanCurve_iff.mp hJ
  let φ : sphere (0 : ℂ) 1 ≃ₜ J := Circle.homeomorphSphere.symm.trans eJ.symm
  obtain ⟨ψ, hψS, hψB⟩ := TauCeti.exists_homeomorph_closedBall_filledHull_of_boundary hJ φ
  refine ⟨ψ, ?_, ?_⟩
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      exact TauCeti.mem_jordanInside_iff.mpr ((hψB z).mp hz)
    · intro hw
      have hw' := TauCeti.mem_jordanInside_iff.mp hw
      let z : closedBall (0 : ℂ) 1 := ψ.symm ⟨w, hw'.1⟩
      have hz_eq : (ψ z : ℂ) = w := congrArg Subtype.val (ψ.apply_symm_apply ⟨w, hw'.1⟩)
      exact ⟨z, (hψB z).mpr (hz_eq.symm ▸ hw'), hz_eq⟩
  · ext w; constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : z = ⟨z.1, sphere_subset_closedBall hz⟩ := rfl
      change (ψ z : ℂ) ∈ J
      rw [hz', hψS ⟨z.1, hz⟩]; exact (φ ⟨z.1, hz⟩).2
    · intro hw
      let u : sphere (0 : ℂ) 1 := φ.symm ⟨w, hw⟩
      refine ⟨⟨u.1, sphere_subset_closedBall u.2⟩, u.2, ?_⟩
      change (ψ ⟨u.1, sphere_subset_closedBall u.2⟩ : ℂ) = w
      rw [hψS u]; exact congrArg Subtype.val (φ.apply_symm_apply ⟨w, hw⟩)

/-- Splitting a single cell `C ∈ P.cells` along an injective crosscut `δ : Path u v` between
distinct vertices `u, v ∈ P.graph.verts` with `δ '' Ioo 0 1 ⊆ interior C`. -/
theorem SurfaceDiskPatch.exists_split_crosscut {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {C : Set S} (hC : C ∈ P.cells)
    {u v : S} (huV : u ∈ P.graph.verts) (hvV : v ∈ P.graph.verts) (huv : u ≠ v)
    (δ : Path u v) (hδ_inj : Injective δ) (hδ_int : δ '' Ioo (0 : I) 1 ⊆ interior C) :
    ∃ (P' : SurfaceDiskPatch S) (C₁ C₂ : Set S),
      P'.graph.verts = P.graph.verts ∧
      (P'.graph.edges : Set (Set S)) = insert (range δ) (P.graph.edges : Set (Set S)) ∧
      (P'.cells : Set (Set S)) = insert C₁ (insert C₂ ((P.cells : Set (Set S)) \ {C})) ∧
      C₁ ≠ C₂ ∧ C₁ ∉ P.cells ∧ C₂ ∉ P.cells ∧
      C₁ ∪ C₂ = C ∧ C₁ ∩ C₂ = range δ ∧
      interior C₁ ∪ interior C₂ = interior C \ range δ ∧
      Disjoint (interior C₁) (interior C₂) ∧
      P'.carrier = P.carrier ∧ P'.graph.locus = P.graph.locus ∪ range δ := by
  classical
  obtain ⟨e, he_int, he_fr, hfr_loc, hfr_dich, _, hdisj_int⟩ := P.cell_disk C hC
  have hδ_sub_C : range δ ⊆ C := by
    rintro _ ⟨t, rfl⟩
    have hcl : δ t ∈ closure (δ '' Ioo (0 : I) 1) := by
      have h1 : closure (Ioo (0 : I) 1) = univ := by
        ext s; simp only [mem_univ, iff_true]
        rw [Metric.mem_closure_iff]; intro ε hε
        let η := min (ε / 2) (1 / 4)
        have hη : 0 < η := lt_min (half_pos hε) (by norm_num)
        have hη4 : η ≤ 1 / 4 := min_le_right _ _
        rcases le_total (s : ℝ) (1 / 2) with hs | hs
        · refine ⟨⟨s.1 + η, by linarith [s.2.1], by linarith⟩,
            ⟨show (0 : ℝ) < s.1 + η by linarith [s.2.1], show s.1 + η < 1 by linarith⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, show (s : ℝ) - (s.1 + η) = -η by ring,
            abs_neg, abs_of_pos hη]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
        · refine ⟨⟨s.1 - η, by linarith, by linarith [s.2.2]⟩,
            ⟨show (0 : ℝ) < s.1 - η by linarith, show s.1 - η < 1 by linarith [s.2.2]⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, show (s : ℝ) - (s.1 - η) = η by ring,
            abs_of_pos hη]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      exact image_closure_subset_closure_image δ.continuous (by rw [h1]; exact ⟨t, mem_univ t, rfl⟩)
    exact (P.isClosed_cell hC).closure_subset_iff.mpr (hδ_int.trans interior_subset) hcl
  have huC : u ∈ C := hδ_sub_C δ.source_mem_range
  have hvC : v ∈ C := hδ_sub_C δ.target_mem_range
  have hu_fr : u ∈ frontier C :=
    ((P.cell_eq_interior_union_frontier hC).subset huC).resolve_left fun h ↦
      disjoint_left.mp hdisj_int h (P.graph.verts_subset_locus huV)
  have hv_fr : v ∈ frontier C :=
    ((P.cell_eq_interior_union_frontier hC).subset hvC).resolve_left fun h ↦
      disjoint_left.mp hdisj_int h (P.graph.verts_subset_locus hvV)
  let p_cb : closedBall (0 : ℂ) 1 := e.symm ⟨u, huC⟩
  let q_cb : closedBall (0 : ℂ) 1 := e.symm ⟨v, hvC⟩
  have hp_sph : (p_cb : ℂ) ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, hze⟩ := he_fr.symm.subset hu_fr
    have hz_eq : z = p_cb := e.injective (Subtype.ext (hze.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨u, huC⟩)).symm))
    exact hz_eq ▸ hz
  have hq_sph : (q_cb : ℂ) ∈ sphere (0 : ℂ) 1 := by
    obtain ⟨z, hz, hze⟩ := he_fr.symm.subset hv_fr
    have hz_eq : z = q_cb := e.injective (Subtype.ext (hze.trans
      (congrArg Subtype.val (e.apply_symm_apply ⟨v, hvC⟩)).symm))
    exact hz_eq ▸ hz
  let α : Path (p_cb : ℂ) (q_cb : ℂ) :=
    { toFun := fun t ↦ (e.symm ⟨δ t, hδ_sub_C (mem_range_self t)⟩ : ℂ)
      continuous_toFun := continuous_subtype_val.comp
        (e.symm.continuous.comp (δ.continuous.subtype_mk _))
      source' := congrArg Subtype.val (congrArg e.symm (Subtype.ext δ.source))
      target' := congrArg Subtype.val (congrArg e.symm (Subtype.ext δ.target)) }
  have hα_inj : Injective α := fun s t h ↦
    hδ_inj (congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
  have hα_int : α '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hz, hze⟩ := he_int.symm.subset (hδ_int ⟨t, ht, rfl⟩)
    have hz_eq : z = e.symm ⟨δ t, hδ_sub_C (mem_range_self t)⟩ :=
      e.injective (Subtype.ext (hze.trans
        (congrArg Subtype.val (e.apply_symm_apply ⟨δ t, hδ_sub_C (mem_range_self t)⟩)).symm))
    change (e.symm ⟨δ t, hδ_sub_C (mem_range_self t)⟩ : ℂ) ∈ ball (0 : ℂ) 1
    exact hz_eq ▸ hz
  obtain ⟨α₁, α₂, htriad, hsph_un, hD_un, hD_inter, -, -⟩ :=
    TauCeti.exists_closedBall_crosscut_splitting hp_sph hq_sph α hα_inj hα_int
  let J₁ : Set ℂ := range α₁ ∪ range α
  let J₂ : Set ℂ := range α₂ ∪ range α
  let D₁ : Set ℂ := TauCeti.filledHull J₁
  let D₂ : Set ℂ := TauCeti.filledHull J₂
  have hJ₁ : TauCeti.IsJordanCurve J₁ := htriad.isJordanCurve_union_left
  have hJ₂ : TauCeti.IsJordanCurve J₂ := htriad.symm₂₃.isJordanCurve_union_mid
  have hcross : α '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hsph_un, TauCeti.filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere]; exact hα_int
  have hdisj_J : Disjoint (TauCeti.jordanInside J₁) (TauCeti.jordanInside J₂) := by
    have h := htriad.disjoint_inside_of_crosscut hcross
    have hj : ∀ s : Set ℂ, TauCeti.jordanInside s = TauCeti.filledHull s \ s :=
      fun s ↦ by ext z; exact TauCeti.mem_jordanInside_iff
    simpa only [← hj, J₁, J₂] using h
  have hsplit_ball : ball (0 : ℂ) 1 \ range α =
      TauCeti.jordanInside J₁ ∪ TauCeti.jordanInside J₂ := by
    have h := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
    have hj : ∀ s : Set ℂ, TauCeti.jordanInside s = TauCeti.filledHull s \ s :=
      fun s ↦ by ext z; exact TauCeti.mem_jordanInside_iff
    rw [hsph_un, TauCeti.filledHull_sphere 0 zero_le_one, closedBall_sdiff_sphere] at h
    simpa only [← hj, J₁, J₂] using h
  have hD₁_sub : D₁ ⊆ closedBall (0 : ℂ) 1 := hD_un ▸ subset_union_left
  have hD₂_sub : D₂ ⊆ closedBall (0 : ℂ) 1 := hD_un ▸ subset_union_right
  obtain ⟨ψ₁, hψ₁B, hψ₁S⟩ := exists_closedBall_homeomorph_filledHull_jordan hJ₁
  obtain ⟨ψ₂, hψ₂B, hψ₂S⟩ := exists_closedBall_homeomorph_filledHull_jordan hJ₂
  let emb : closedBall (0 : ℂ) 1 → S := fun z ↦ (e z : S)
  have hemb_inj : Injective emb := fun z₁ z₂ h ↦ e.injective (Subtype.ext h)
  have hemb_range_α : emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ range α} = range δ := by
    ext x; constructor
    · rintro ⟨z, ⟨t, ht⟩, rfl⟩
      have hz_eq : z = e.symm ⟨δ t, hδ_sub_C (mem_range_self t)⟩ := Subtype.ext ht.symm
      rw [hz_eq]
      exact ⟨t, (congrArg Subtype.val
        (e.apply_symm_apply ⟨δ t, hδ_sub_C (mem_range_self t)⟩)).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm ⟨δ t, hδ_sub_C (mem_range_self t)⟩, ⟨t, rfl⟩,
        congrArg Subtype.val (e.apply_symm_apply ⟨δ t, hδ_sub_C (mem_range_self t)⟩)⟩
  let C₁ : Set S := emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ D₁}
  let C₂ : Set S := emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ D₂}
  have hC₁C₂_un : C₁ ∪ C₂ = C := by
    ext x; constructor
    · rintro (⟨z, -, rfl⟩ | ⟨z, -, rfl⟩) <;> exact (e z).2
    · intro hx
      let z := e.symm ⟨x, hx⟩
      have hz : (z : ℂ) ∈ D₁ ∪ D₂ := hD_un.symm ▸ z.2
      have hzx : emb z = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      exact hz.imp (fun h ↦ ⟨z, h, hzx⟩) (fun h ↦ ⟨z, h, hzx⟩)
  have hC₁C₂_inter : C₁ ∩ C₂ = range δ := by
    rw [← hemb_range_α]; ext x; constructor
    · rintro ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
      have h12 := hemb_inj hEq
      exact ⟨z₂, hD_inter.subset ⟨h12.symm ▸ hz₁, hz₂⟩, hEq⟩
    · rintro ⟨z, hz, rfl⟩
      have ⟨h1, h2⟩ := hD_inter.symm.subset hz
      exact ⟨⟨z, h1, rfl⟩, ⟨z, h2, rfl⟩⟩
  have hδ_inter_V : range δ ∩ (P.graph.verts : Set S) = {u, v} := by
    refine Subset.antisymm ?_ (by
      rintro x (rfl | rfl); exacts [⟨δ.source_mem_range, huV⟩, ⟨δ.target_mem_range, hvV⟩])
    rintro x ⟨⟨t, rfl⟩, hxV⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
    · exact Or.inl δ.source
    · exact Or.inr δ.target
    · exact (disjoint_left.mp hdisj_int (hδ_int ⟨t, ht, rfl⟩)
        (P.graph.verts_subset_locus hxV)).elim
  have hδ_inter_loc : range δ ∩ P.graph.locus = {u, v} := by
    refine Subset.antisymm ?_ (by
      rintro x (rfl | rfl)
      exacts [⟨δ.source_mem_range, P.graph.verts_subset_locus huV⟩,
        ⟨δ.target_mem_range, P.graph.verts_subset_locus hvV⟩])
    rintro x ⟨⟨t, rfl⟩, hxL⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with rfl | rfl | ht
    · exact Or.inl δ.source
    · exact Or.inr δ.target
    · exact (disjoint_left.mp hdisj_int (hδ_int ⟨t, ht, rfl⟩) hxL).elim
  -- Build homeomorphisms `e_i : closedBall 0 1 ≃ₜ C_i` and compute `interior C_i`, `frontier C_i`.
  have mkCell : ∀ (Ji Di : Set ℂ) (hJi : TauCeti.IsJordanCurve Ji)
      (hDi_eq : Di = TauCeti.filledHull Ji) (hDi_sub : Di ⊆ closedBall (0 : ℂ) 1)
      (ψi : closedBall (0 : ℂ) 1 ≃ₜ TauCeti.filledHull Ji)
      (_hψB : ((fun z : closedBall (0 : ℂ) 1 ↦ (ψi z : ℂ)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
        TauCeti.jordanInside Ji)
      (_hψS : ((fun z : closedBall (0 : ℂ) 1 ↦ (ψi z : ℂ)) ''
        {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) = Ji)
      (hJin_ball : TauCeti.jordanInside Ji ⊆ ball (0 : ℂ) 1)
      (hJ_cl : ∀ w ∈ Ji, w ∈ sphere (0 : ℂ) 1 ∨ w ∈ closure (ball (0 : ℂ) 1 \ Di)),
      let Ci : Set S := emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Di}
      ∃ ei : closedBall (0 : ℂ) 1 ≃ₜ Ci,
        ((fun z : closedBall (0 : ℂ) 1 ↦ (ei z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
          interior Ci ∧
        ((fun z : closedBall (0 : ℂ) 1 ↦ (ei z : S)) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) =
          frontier Ci ∧
        interior Ci = emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} ∧
        frontier Ci = emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Ji} := by
    intro Ji Di hJi hDi_eq hDi_sub ψi hψB hψS hJin_ball hJ_cl Ci
    let f : closedBall (0 : ℂ) 1 → Ci := fun z ↦
      ⟨emb ⟨(ψi z : ℂ), hDi_sub (hDi_eq.symm ▸ (ψi z).2)⟩,
        ⟨⟨(ψi z : ℂ), hDi_sub (hDi_eq.symm ▸ (ψi z).2)⟩, hDi_eq.symm ▸ (ψi z).2, rfl⟩⟩
    have hf_cont : Continuous f := Continuous.subtype_mk
      ((continuous_subtype_val.comp e.continuous).comp
        (Continuous.subtype_mk (continuous_subtype_val.comp ψi.continuous) _)) _
    have hf_bij : Bijective f := by
      refine ⟨fun z₁ z₂ h ↦ ?_, fun ⟨x, ⟨w, hwD, hwx⟩⟩ ↦ ?_⟩
      · have hv : (f z₁ : S) = (f z₂ : S) := congrArg Subtype.val h
        have h0 := hemb_inj hv
        have h1 : (ψi z₁ : ℂ) = (ψi z₂ : ℂ) := congrArg (Subtype.val : closedBall (0 : ℂ) 1 → ℂ) h0
        exact ψi.injective (Subtype.ext h1)
      · refine ⟨ψi.symm ⟨w.1, hDi_eq ▸ hwD⟩, Subtype.ext ?_⟩
        change emb ⟨(ψi (ψi.symm ⟨w.1, hDi_eq ▸ hwD⟩) : ℂ), _⟩ = x
        have h1 : (ψi (ψi.symm ⟨w.1, hDi_eq ▸ hwD⟩) : ℂ) = w.1 :=
          congrArg Subtype.val (ψi.apply_symm_apply ⟨w.1, hDi_eq ▸ hwD⟩)
        simpa only [← hwx] using congrArg emb (Subtype.ext h1)
    have hcomp : CompactSpace (closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
    let ei : closedBall (0 : ℂ) 1 ≃ₜ Ci := Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective f hf_bij) hf_cont
    have hei_B : ((fun z : closedBall (0 : ℂ) 1 ↦ (ei z : S)) '' {z | (z : ℂ) ∈ ball (0 : ℂ) 1}) =
        emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨(ψi z : ℂ), hDi_sub (hDi_eq.symm ▸ (ψi z).2)⟩, hψB.subset ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, hz, hzw⟩ := hψB.symm.subset hw
        refine ⟨z, hz, ?_⟩
        change emb ⟨(ψi z : ℂ), _⟩ = emb w
        exact congrArg emb (Subtype.ext hzw)
    have hei_S : ((fun z : closedBall (0 : ℂ) 1 ↦ (ei z : S)) '' {z | (z : ℂ) ∈ sphere (0 : ℂ) 1}) =
        emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Ji} := by
      ext x; constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨(ψi z : ℂ), hDi_sub (hDi_eq.symm ▸ (ψi z).2)⟩, hψS.subset ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, hz, hzw⟩ := hψS.symm.subset hw
        refine ⟨z, hz, ?_⟩
        change emb ⟨(ψi z : ℂ), _⟩ = emb w
        exact congrArg emb (Subtype.ext hzw)
    have hCi_closed : IsClosed Ci := by
      have himg : (fun z : closedBall (0 : ℂ) 1 ↦ (ei z : S)) '' univ = Ci := by
        ext x; simp only [mem_image, mem_univ, true_and]
        exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ (ei z).2, fun hx ↦ ⟨ei.symm ⟨x, hx⟩, congrArg Subtype.val
          (ei.apply_symm_apply ⟨x, hx⟩)⟩⟩
      rw [← himg]
      exact (isCompact_univ.image (continuous_subtype_val.comp ei.continuous)).isClosed
    have hopen_U :
        IsOpen (emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji}) := by
      have hopen_sub : IsOpen ((Subtype.val : C → S) ⁻¹'
          (emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji})) := by
        have hpre : (Subtype.val : C → S) ⁻¹'
            (emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji}) =
            e.symm ⁻¹' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} := by
          ext ⟨x, hx⟩; simp only [mem_preimage, mem_image, mem_ofPred_eq]
          constructor
          · rintro ⟨z, hz, hzx⟩
            have hEq : e.symm ⟨x, hx⟩ = z := e.symm_apply_eq.mpr (Subtype.ext hzx.symm)
            exact hEq.symm ▸ hz
          · intro hz; exact ⟨e.symm ⟨x, hx⟩, hz, congrArg Subtype.val (e.apply_symm_apply _)⟩
        rw [hpre]
        exact (hJi.isOpen_jordanInside.preimage continuous_subtype_val).preimage e.symm.continuous
      obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hopen_sub
      have hsub_int : emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} ⊆
          interior C := fun x ⟨z, hz, hzx⟩ ↦ hzx ▸ he_int ▸ ⟨z, hJin_ball hz, rfl⟩
      have hEq : emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} =
          W ∩ interior C := by
        ext x; constructor
        · intro hx
          refine ⟨?_, hsub_int hx⟩
          have hxC : x ∈ C := interior_subset (hsub_int hx)
          have : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → S) ⁻¹' W := hW_eq ▸ hx
          exact this
        · rintro ⟨hxW, hxint⟩
          have hxC : x ∈ C := interior_subset hxint
          have : (⟨x, hxC⟩ : C) ∈ (Subtype.val : C → S) ⁻¹' W := hxW
          rw [hW_eq] at this; exact this
      rw [hEq]; exact hW_open.inter isOpen_interior
    have hint_eq : interior Ci =
        emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ TauCeti.jordanInside Ji} := by
      refine Subset.antisymm ?_ (interior_maximal (fun x ⟨z, hz, hzx⟩ ↦
        ⟨z, hDi_eq.symm ▸ TauCeti.jordanInside_subset_filledHull Ji hz, hzx⟩) hopen_U)
      intro x hxint
      obtain ⟨z, hzD, rfl⟩ := interior_subset hxint
      by_cases hzJ : (z : ℂ) ∈ Ji
      · exfalso
        rcases hJ_cl z.1 hzJ with hS | hcl
        · have hxfr : emb z ∈ frontier C := he_fr ▸ ⟨z, hS, rfl⟩
          have hCi_sub_C : Ci ⊆ C := fun _ ⟨w, _, h⟩ ↦ h ▸ (e w).2
          have hxclC : emb z ∈ closure Cᶜ := by rw [closure_compl]; exact hxfr.2
          have hxcl : emb z ∈ closure Ciᶜ :=
            closure_mono (compl_subset_compl.mpr hCi_sub_C) hxclC
          exact (mem_closure_iff.mp hxcl (interior Ci) isOpen_interior hxint).elim
            fun y ⟨hy1, hy2⟩ ↦ hy2 (interior_subset hy1)
        · have hpre_open : IsOpen (emb ⁻¹' interior Ci) :=
            isOpen_interior.preimage (continuous_subtype_val.comp e.continuous)
          have hz_open : z ∈ emb ⁻¹' interior Ci := hxint
          obtain ⟨η, hη, hη_sub⟩ := Metric.isOpen_iff.mp hpre_open z hz_open
          obtain ⟨w, hwB, hw_notD⟩ := Metric.mem_closure_iff.mp hcl η hη
          have hw_cb : w ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hwB.1
          have hw_in : emb ⟨w, hw_cb⟩ ∈ interior Ci :=
            hη_sub (by simpa [Subtype.dist_eq, dist_comm] using hw_notD)
          obtain ⟨z', hz'D, hEq⟩ := interior_subset hw_in
          have hz'w : (z' : ℂ) = w := congrArg Subtype.val (hemb_inj hEq)
          exact hwB.2 (hz'w ▸ hz'D)
      · exact ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hDi_eq ▸ hzD, hzJ⟩, rfl⟩
    have hfr_eq : frontier Ci = emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ Ji} := by
      rw [hCi_closed.frontier_eq, hint_eq]; ext x; constructor
      · rintro ⟨⟨z, hzD, rfl⟩, hnot⟩
        refine ⟨z, ?_, rfl⟩
        by_contra hzJ
        exact hnot ⟨z, TauCeti.mem_jordanInside_iff.mpr ⟨hDi_eq ▸ hzD, hzJ⟩, rfl⟩
      · rintro ⟨z, hzJ, rfl⟩
        refine ⟨⟨z, hDi_eq.symm ▸ TauCeti.subset_filledHull hzJ, rfl⟩, ?_⟩
        rintro ⟨w, hw, hEq⟩
        have := hemb_inj hEq; subst this
        exact (TauCeti.mem_jordanInside_iff.mp hw).2 hzJ
    exact ⟨ei, hei_B.trans hint_eq.symm, hei_S.trans hfr_eq.symm, hint_eq, hfr_eq⟩
  obtain ⟨e₁, he₁B, he₁S, hint₁, hfr₁⟩ := mkCell J₁ D₁ hJ₁ rfl hD₁_sub ψ₁ hψ₁B hψ₁S
    (fun w hw ↦ (hsplit_ball.symm.subset (Or.inl hw)).1)
    (fun w hw ↦ hw.imp (fun h ↦ hsph_un ▸ Or.inl h) fun h ↦ by
      have h1 := (hJ₂.frontier_jordanInside.symm.subset (Or.inr h)).1
      have hsub : TauCeti.jordanInside J₂ ⊆ ball (0 : ℂ) 1 \ D₁ := fun y hy ↦
        ⟨(hsplit_ball.symm.subset (Or.inr hy)).1, fun hyD₁ ↦ by
          by_cases hyJ₁ : y ∈ J₁
          · rcases hyJ₁ with hy1 | hyα
            · have := mem_sphere_zero_iff_norm.mp (hsph_un.subset (Or.inl hy1))
              have := mem_ball_zero_iff.mp (hsplit_ball.symm.subset (Or.inr hy)).1; linarith
            · exact (TauCeti.mem_jordanInside_iff.mp hy).2 (Or.inr hyα)
          · exact disjoint_left.mp hdisj_J (TauCeti.mem_jordanInside_iff.mpr ⟨hyD₁, hyJ₁⟩) hy⟩
      exact closure_mono hsub h1)
  obtain ⟨e₂, he₂B, he₂S, hint₂, hfr₂⟩ := mkCell J₂ D₂ hJ₂ rfl hD₂_sub ψ₂ hψ₂B hψ₂S
    (fun w hw ↦ (hsplit_ball.symm.subset (Or.inr hw)).1)
    (fun w hw ↦ hw.imp (fun h ↦ hsph_un ▸ Or.inr h) fun h ↦ by
      have h1 := (hJ₁.frontier_jordanInside.symm.subset (Or.inr h)).1
      have hsub : TauCeti.jordanInside J₁ ⊆ ball (0 : ℂ) 1 \ D₂ := fun y hy ↦
        ⟨(hsplit_ball.symm.subset (Or.inl hy)).1, fun hyD₂ ↦ by
          by_cases hyJ₂ : y ∈ J₂
          · rcases hyJ₂ with hy2 | hyα
            · have := mem_sphere_zero_iff_norm.mp (hsph_un.subset (Or.inr hy2))
              have := mem_ball_zero_iff.mp (hsplit_ball.symm.subset (Or.inl hy)).1; linarith
            · exact (TauCeti.mem_jordanInside_iff.mp hy).2 (Or.inr hyα)
          · exact disjoint_left.mp hdisj_J hy (TauCeti.mem_jordanInside_iff.mpr ⟨hyD₂, hyJ₂⟩)⟩
      exact closure_mono hsub h1)
  have hint_un : interior C₁ ∪ interior C₂ = interior C \ range δ := by
    rw [hint₁, hint₂, ← he_int, ← hemb_range_α]
    ext x; simp only [mem_union, mem_sdiff, mem_image, mem_ofPred_eq]
    constructor
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have h := hsplit_ball.symm.subset (Or.inl hz)
        exact ⟨⟨z, h.1, rfl⟩, fun ⟨w, hw, hEq⟩ ↦ h.2 (hemb_inj hEq ▸ hw)⟩
      · have h := hsplit_ball.symm.subset (Or.inr hz)
        exact ⟨⟨z, h.1, rfl⟩, fun ⟨w, hw, hEq⟩ ↦ h.2 (hemb_inj hEq ▸ hw)⟩
    · rintro ⟨⟨z, hzB, rfl⟩, hnot⟩
      have hz_notα : (z : ℂ) ∉ range α := fun hα ↦ hnot ⟨z, hα, rfl⟩
      exact (hsplit_ball.subset ⟨hzB, hz_notα⟩).imp (fun h ↦ ⟨z, h, rfl⟩) (fun h ↦ ⟨z, h, rfl⟩)
  have hint_disj : Disjoint (interior C₁) (interior C₂) := by
    rw [hint₁, hint₂, disjoint_left]
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hEq⟩
    exact disjoint_left.mp hdisj_J hz₁ (hemb_inj hEq ▸ hz₂)
  have hC₁_ne_C₂ : C₁ ≠ C₂ := fun hEq ↦ by
    obtain ⟨w, hw⟩ := hJ₁.isConnected_jordanInside.nonempty
    have hwB : w ∈ ball (0 : ℂ) 1 := (hsplit_ball.symm.subset (Or.inl hw)).1
    have hx : emb ⟨w, ball_subset_closedBall hwB⟩ ∈ interior C₁ := hint₁ ▸ ⟨_, hw, rfl⟩
    exact disjoint_left.mp hint_disj hx (hEq ▸ hx)
  have hC_not_mem : ∀ Ci ∈ ({C₁, C₂} : Set (Set S)), Ci ∉ P.cells := fun Ci hCi hmem ↦ by
    have hCi_int_ne : (interior Ci).Nonempty := by
      rcases hCi with rfl | rfl
      · obtain ⟨w, hw⟩ := hJ₁.isConnected_jordanInside.nonempty
        exact ⟨emb ⟨w, ball_subset_closedBall (hsplit_ball.symm.subset (Or.inl hw)).1⟩,
          hint₁ ▸ ⟨_, hw, rfl⟩⟩
      · obtain ⟨w, hw⟩ := hJ₂.isConnected_jordanInside.nonempty
        exact ⟨emb ⟨w, ball_subset_closedBall (hsplit_ball.symm.subset (Or.inr hw)).1⟩,
          hint₂ ▸ ⟨_, hw, rfl⟩⟩
    have hCi_ne_C : Ci ≠ C := fun hEq ↦ by
      rcases hCi with rfl | rfl
      · obtain ⟨w, hw⟩ := hJ₂.isConnected_jordanInside.nonempty
        have hwB := (hsplit_ball.symm.subset (Or.inr hw)).1
        have hx : emb ⟨w, ball_subset_closedBall hwB⟩ ∈ interior C₂ := hint₂ ▸ ⟨_, hw, rfl⟩
        have hxC : emb ⟨w, ball_subset_closedBall hwB⟩ ∈ C₁ := by
          rw [hEq]; exact hC₁C₂_un ▸ Or.inr (interior_subset hx)
        obtain ⟨z, hzD₁, hEqz⟩ := hxC
        have hzw : (z : ℂ) = w := congrArg Subtype.val (hemb_inj hEqz)
        exact (TauCeti.mem_jordanInside_iff.mp hw).2 (Or.inr (hD_inter.subset
          ⟨hzw ▸ hzD₁, TauCeti.jordanInside_subset_filledHull J₂ hw⟩))
      · obtain ⟨w, hw⟩ := hJ₁.isConnected_jordanInside.nonempty
        have hwB := (hsplit_ball.symm.subset (Or.inl hw)).1
        have hx : emb ⟨w, ball_subset_closedBall hwB⟩ ∈ interior C₁ := hint₁ ▸ ⟨_, hw, rfl⟩
        have hxC : emb ⟨w, ball_subset_closedBall hwB⟩ ∈ C₂ := by
          rw [hEq]; exact hC₁C₂_un ▸ Or.inl (interior_subset hx)
        obtain ⟨z, hzD₂, hEqz⟩ := hxC
        have hzw : (z : ℂ) = w := congrArg Subtype.val (hemb_inj hEqz)
        exact (TauCeti.mem_jordanInside_iff.mp hw).2 (Or.inr (hD_inter.subset
          ⟨TauCeti.jordanInside_subset_filledHull J₁ hw, hzw ▸ hzD₂⟩))
    obtain ⟨x, hxint⟩ := hCi_int_ne
    have hxC : x ∈ C := hC₁C₂_un ▸ (by
      rcases hCi with rfl | rfl
      · exact Or.inl (interior_subset hxint)
      · exact Or.inr (interior_subset hxint))
    have hxintC : x ∈ interior C := by
      have : x ∈ interior C₁ ∪ interior C₂ := by
        rcases hCi with rfl | rfl; exacts [Or.inl hxint, Or.inr hxint]
      exact (hint_un.subset this).1
    exact disjoint_left.mp hdisj_int hxintC
      (P.cell_disj Ci hmem C hC hCi_ne_C ⟨interior_subset hxint, hxC⟩)
  -- Check how existing edges split between `frontier C₁` and `frontier C₂`.
  have hedge_split : ∀ ed ∈ P.graph.edges, ed ⊆ C →
      (ed ⊆ frontier C₁ ∧ Disjoint (ed \ (P.graph.verts : Set S)) (frontier C₂)) ∨
      (ed ⊆ frontier C₂ ∧ Disjoint (ed \ (P.graph.verts : Set S)) (frontier C₁)) := by
    intro ed hed hedC
    have hed_fr : ed ⊆ frontier C := P.edge_subset_frontier_of_subset_cell hed hC hedC
    let F₁ : Set S := emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ range α₁}
    let F₂ : Set S := emb '' {z : closedBall (0 : ℂ) 1 | (z : ℂ) ∈ range α₂}
    have hF₁_cl : IsClosed F₁ := by
      have : F₁ = (fun t : I ↦ emb ⟨α₁ t,
          sphere_subset_closedBall (hsph_un ▸ Or.inl (mem_range_self t))⟩) '' univ := by
        ext x; simp only [F₁, mem_image, mem_ofPred_eq, mem_univ, true_and]
        exact ⟨fun ⟨z, ⟨t, ht⟩, hzx⟩ ↦ ⟨t, by simpa [← hzx] using congrArg emb (Subtype.ext ht)⟩,
          fun ⟨t, htx⟩ ↦ ⟨⟨α₁ t, sphere_subset_closedBall (hsph_un ▸ Or.inl (mem_range_self t))⟩,
            ⟨t, rfl⟩, htx⟩⟩
      rw [this]
      exact (isCompact_univ.image ((continuous_subtype_val.comp e.continuous).comp
        (α₁.continuous.subtype_mk _))).isClosed
    have hF₂_cl : IsClosed F₂ := by
      have : F₂ = (fun t : I ↦ emb ⟨α₂ t,
          sphere_subset_closedBall (hsph_un ▸ Or.inr (mem_range_self t))⟩) '' univ := by
        ext x; simp only [F₂, mem_image, mem_ofPred_eq, mem_univ, true_and]
        exact ⟨fun ⟨z, ⟨t, ht⟩, hzx⟩ ↦ ⟨t, by simpa [← hzx] using congrArg emb (Subtype.ext ht)⟩,
          fun ⟨t, htx⟩ ↦ ⟨⟨α₂ t, sphere_subset_closedBall (hsph_un ▸ Or.inr (mem_range_self t))⟩,
            ⟨t, rfl⟩, htx⟩⟩
      rw [this]
      exact (isCompact_univ.image ((continuous_subtype_val.comp e.continuous).comp
        (α₂.continuous.subtype_mk _))).isClosed
    have hF_cov : ed \ (P.graph.verts : Set S) ⊆ F₁ ∪ F₂ := fun x ⟨hxe, _⟩ ↦ by
      obtain ⟨z, hzS, rfl⟩ := he_fr.symm.subset (hed_fr hxe)
      exact (hsph_un.symm.subset hzS).imp (fun h ↦ ⟨z, h, rfl⟩) (fun h ↦ ⟨z, h, rfl⟩)
    have hF_disj : Disjoint (ed \ (P.graph.verts : Set S)) (F₁ ∩ F₂) := by
      have hα₁₂ : range α₁ ∩ range α₂ = {(p_cb : ℂ), (q_cb : ℂ)} :=
        (TauCeti.isThetaTriad_iff.mp htriad).2.2.2.2.2
      rw [disjoint_left]; rintro x ⟨_, hxV⟩ ⟨⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hEq⟩⟩
      have h12 : z₂ = z₁ := hemb_inj hEq
      have hmem : (z₁ : ℂ) ∈ ({(p_cb : ℂ), (q_cb : ℂ)} : Set ℂ) :=
        hα₁₂.subset ⟨hz₁, h12 ▸ hz₂⟩
      rcases hmem with hp | hq
      · have hz1p : z₁ = p_cb := Subtype.ext hp
        exact hxV (by rw [hz1p]; change (e (e.symm ⟨u, huC⟩) : S) ∈ _; simpa using huV)
      · have hz1q : z₁ = q_cb := Subtype.ext hq
        exact hxV (by rw [hz1q]; change (e (e.symm ⟨v, hvC⟩) : S) ∈ _; simpa using hvV)
    have hdisj_δ : Disjoint (ed \ (P.graph.verts : Set S)) (range δ) := by
      rw [disjoint_left]; rintro x ⟨hxe, hxV⟩ hxδ
      rcases hδ_inter_loc.subset ⟨hxδ, P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨ed, hed, hxe⟩⟩
        with rfl | rfl
      exacts [hxV huV, hxV hvV]
    have hsub_one : ed \ (P.graph.verts : Set S) ⊆ F₁ ∨ ed \ (P.graph.verts : Set S) ⊆ F₂ := by
      by_contra hnot; push Not at hnot
      obtain ⟨x₁, hx₁, hx₁n⟩ := not_subset.mp hnot.1
      obtain ⟨x₂, hx₂, hx₂n⟩ := not_subset.mp hnot.2
      have hcov2 : ed \ (P.graph.verts : Set S) ⊆ F₁ᶜ ∪ F₂ᶜ := fun w hw ↦ by
        by_contra hboth; simp only [mem_union, mem_compl_iff, not_or, not_not] at hboth
        exact disjoint_left.mp hF_disj hw hboth
      obtain ⟨w, hw, hwn1, hwn2⟩ := (P.graph.isConnected_edge_sdiff_verts hed).isPreconnected
        F₁ᶜ F₂ᶜ hF₁_cl.isOpen_compl hF₂_cl.isOpen_compl hcov2 ⟨x₁, hx₁, hx₁n⟩ ⟨x₂, hx₂, hx₂n⟩
      exact (hF_cov hw).elim hwn1 hwn2
    rcases hsub_one with h1 | h2
    · left
      refine ⟨(P.graph.closure_edge_sdiff_verts hed) ▸
          (hF₁_cl.closure_subset_iff.mpr h1).trans
            (fun x ⟨z, hz, hzx⟩ ↦ hfr₁ ▸ ⟨z, Or.inl hz, hzx⟩),
        disjoint_left.mpr fun x hx hxfr₂ ↦ ?_⟩
      obtain ⟨z, hzJ₂, rfl⟩ := hfr₂.subset hxfr₂
      rcases hzJ₂ with hz₂ | hzα
      · exact disjoint_left.mp hF_disj hx ⟨h1 hx, ⟨z, hz₂, rfl⟩⟩
      · exact disjoint_left.mp hdisj_δ hx (hemb_range_α ▸ ⟨z, hzα, rfl⟩)
    · right
      refine ⟨(P.graph.closure_edge_sdiff_verts hed) ▸
          (hF₂_cl.closure_subset_iff.mpr h2).trans
            (fun x ⟨z, hz, hzx⟩ ↦ hfr₂ ▸ ⟨z, Or.inl hz, hzx⟩),
        disjoint_left.mpr fun x hx hxfr₁ ↦ ?_⟩
      obtain ⟨z, hzJ₁, rfl⟩ := hfr₁.subset hxfr₁
      rcases hzJ₁ with hz₁ | hzα
      · exact disjoint_left.mp hF_disj hx ⟨⟨z, hz₁, rfl⟩, h2 hx⟩
      · exact disjoint_left.mp hdisj_δ hx (hemb_range_α ▸ ⟨z, hzα, rfl⟩)
  -- Assemble `G'` and `P'`.
  let G' : SurfaceGraph S :=
    { verts := P.graph.verts
      edges := insert (range δ) P.graph.edges
      edge_arc := fun ed hed ↦ by
        rcases Finset.mem_insert.mp hed with rfl | hedP
        · exact ⟨u, huV, v, hvV, huv, δ, hδ_inj, rfl, hδ_inter_V⟩
        · exact P.graph.edge_arc ed hedP
      edge_disj := fun d₁ hd₁ d₂ hd₂ hne x ⟨hx1, hx2⟩ ↦ by
        rcases Finset.mem_insert.mp hd₁ with rfl | h1
        · rcases Finset.mem_insert.mp hd₂ with rfl | h2
          · exact (hne rfl).elim
          · rcases hδ_inter_loc.subset ⟨hx1, P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨d₂, h2, hx2⟩⟩
              with rfl | rfl
            exacts [huV, hvV]
        · rcases Finset.mem_insert.mp hd₂ with rfl | h2
          · rcases hδ_inter_loc.subset ⟨hx2, P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨d₁, h1, hx1⟩⟩
              with rfl | rfl
            exacts [huV, hvV]
          · exact P.graph.edge_disj d₁ h1 d₂ h2 hne ⟨hx1, hx2⟩
      vert_mem_edge := fun w hw ↦ by
        obtain ⟨ed, hed, hwed⟩ := P.graph.vert_mem_edge w hw
        exact ⟨ed, Finset.mem_insert_of_mem hed, hwed⟩ }
  have hG'_loc : G'.locus = P.graph.locus ∪ range δ := by
    ext x; simp only [SurfaceGraph.locus_def, G', mem_iUnion, exists_prop, Finset.mem_insert,
      mem_union]
    exact ⟨fun ⟨e', he', hx⟩ ↦ he'.elim (fun h ↦ Or.inr (h ▸ hx)) (fun h ↦ Or.inl ⟨e', h, hx⟩),
      fun h ↦ h.elim (fun ⟨e', he', hx⟩ ↦ ⟨e', Or.inr he', hx⟩)
        (fun hx ↦ ⟨range δ, Or.inl rfl, hx⟩)⟩
  have hδ_not_P : range δ ∉ P.graph.edges := fun h ↦ by
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    exact disjoint_left.mp hdisj_int (hδ_int ⟨mid, hmid, rfl⟩)
      (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range δ, h, mem_range_self mid⟩)
  have hδ_not_other : ∀ C' ∈ P.cells.erase C, ¬ range δ ⊆ C' := fun C' hC' hsub ↦ by
    obtain ⟨hne, hC'P⟩ := Finset.mem_erase.mp hC'
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    have h1 := hδ_int ⟨mid, hmid, rfl⟩
    exact disjoint_left.mp hdisj_int h1
      (P.cell_disj C hC C' hC'P hne.symm ⟨interior_subset h1, hsub (mem_range_self mid)⟩)
  let P' : SurfaceDiskPatch S :=
    { graph := G'
      cells := insert C₁ (insert C₂ (P.cells.erase C))
      cell_disk := fun D hD ↦ by
        rcases Finset.mem_insert.mp hD with rfl | h1
        · refine ⟨e₁, he₁B, he₁S, ?_, ?_,
            ⟨u, huV, v, hvV, huv, hfr₁ ▸ ⟨p_cb, Or.inr α.source_mem_range,
              congrArg Subtype.val (e.apply_symm_apply _)⟩,
              hfr₁ ▸ ⟨q_cb, Or.inr α.target_mem_range,
                congrArg Subtype.val (e.apply_symm_apply _)⟩⟩, ?_⟩
          · rw [hfr₁, hG'_loc]; rintro _ ⟨z, hzJ₁, rfl⟩
            rcases hzJ₁ with hz1 | hzα
            · exact Or.inl (hfr_loc (he_fr ▸ ⟨z, hsph_un ▸ Or.inl hz1, rfl⟩))
            · exact Or.inr (hemb_range_α ▸ ⟨z, hzα, rfl⟩)
          · intro ed hed
            rcases Finset.mem_insert.mp hed with rfl | hedP
            · exact Or.inl (by
                rw [hfr₁, ← hemb_range_α]; rintro _ ⟨z, hzα, rfl⟩; exact ⟨z, Or.inr hzα, rfl⟩)
            · by_cases hedC : ed ⊆ C
              · rcases hedge_split ed hedP hedC with ⟨hsub, -⟩ | ⟨-, hdisj⟩
                exacts [Or.inl hsub, Or.inr hdisj]
              · exact Or.inr
                  ((P.disjoint_edge_sdiff_verts_cell_of_not_subset hedP hC hedC).mono_right
                    (fun x hx ↦ hC₁C₂_un ▸ Or.inl (by
                      obtain ⟨z, hzJ, rfl⟩ := hfr₁.subset hx
                      exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩)))
          · rw [hG'_loc, disjoint_union_right]
            exact ⟨hdisj_int.mono_left (fun x hx ↦ (hint_un.subset (Or.inl hx)).1),
              disjoint_left.mpr fun x hx hxδ ↦ (hint_un.subset (Or.inl hx)).2 hxδ⟩
        · rcases Finset.mem_insert.mp h1 with rfl | h2
          · refine ⟨e₂, he₂B, he₂S, ?_, ?_,
              ⟨u, huV, v, hvV, huv, hfr₂ ▸ ⟨p_cb, Or.inr α.source_mem_range,
                congrArg Subtype.val (e.apply_symm_apply _)⟩,
                hfr₂ ▸ ⟨q_cb, Or.inr α.target_mem_range,
                  congrArg Subtype.val (e.apply_symm_apply _)⟩⟩, ?_⟩
            · rw [hfr₂, hG'_loc]; rintro _ ⟨z, hzJ₂, rfl⟩
              rcases hzJ₂ with hz2 | hzα
              · exact Or.inl (hfr_loc (he_fr ▸ ⟨z, hsph_un ▸ Or.inr hz2, rfl⟩))
              · exact Or.inr (hemb_range_α ▸ ⟨z, hzα, rfl⟩)
            · intro ed hed
              rcases Finset.mem_insert.mp hed with rfl | hedP
              · exact Or.inl (by
                  rw [hfr₂, ← hemb_range_α]; rintro _ ⟨z, hzα, rfl⟩; exact ⟨z, Or.inr hzα, rfl⟩)
              · by_cases hedC : ed ⊆ C
                · rcases hedge_split ed hedP hedC with ⟨-, hdisj⟩ | ⟨hsub, -⟩
                  exacts [Or.inr hdisj, Or.inl hsub]
                · exact Or.inr
                    ((P.disjoint_edge_sdiff_verts_cell_of_not_subset hedP hC hedC).mono_right
                      (fun x hx ↦ hC₁C₂_un ▸ Or.inr (by
                        obtain ⟨z, hzJ, rfl⟩ := hfr₂.subset hx
                        exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩)))
            · rw [hG'_loc, disjoint_union_right]
              exact ⟨hdisj_int.mono_left (fun x hx ↦ (hint_un.subset (Or.inr hx)).1),
                disjoint_left.mpr fun x hx hxδ ↦ (hint_un.subset (Or.inr hx)).2 hxδ⟩
          · obtain ⟨hneC, hDP⟩ := Finset.mem_erase.mp h2
            obtain ⟨eD, heDB, heDS, hDfrl, hDfre, hDv, hDdisj⟩ := P.cell_disk D hDP
            refine ⟨eD, heDB, heDS, hDfrl.trans (hG'_loc.symm ▸ subset_union_left), fun ed hed ↦ ?_,
              hDv, ?_⟩
            · rcases Finset.mem_insert.mp hed with rfl | hedP
              · right; rw [disjoint_left]; rintro x ⟨hxδ, hxV⟩ hxfr
                rcases hδ_inter_loc.subset ⟨hxδ, hDfrl hxfr⟩ with rfl | rfl
                exacts [hxV huV, hxV hvV]
              · exact hDfre ed hedP
            · rw [hG'_loc, disjoint_union_right]
              refine ⟨hDdisj, disjoint_left.mpr fun x hxint hxδ ↦ ?_⟩
              exact disjoint_left.mp hDdisj hxint
                (P.cell_disj D hDP C hC hneC ⟨interior_subset hxint, hδ_sub_C hxδ⟩)
      cell_disj := fun D₁ hD₁ D₂ hD₂ hne x ⟨hx1, hx2⟩ ↦ by
        rw [hG'_loc]
        rcases Finset.mem_insert.mp hD₁ with rfl | h1
        · rcases Finset.mem_insert.mp hD₂ with rfl | h2
          · exact (hne rfl).elim
          · rcases Finset.mem_insert.mp h2 with rfl | h3
            · exact Or.inr (hC₁C₂_inter.subset ⟨hx1, hx2⟩)
            · obtain ⟨hneC, h3P⟩ := Finset.mem_erase.mp h3
              exact Or.inl (P.cell_disj C hC D₂ h3P hneC.symm
                ⟨hC₁C₂_un ▸ Or.inl hx1, hx2⟩)
        · rcases Finset.mem_insert.mp h1 with rfl | h1'
          · rcases Finset.mem_insert.mp hD₂ with rfl | h2
            · exact Or.inr (hC₁C₂_inter.subset ⟨hx2, hx1⟩)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact (hne rfl).elim
              · obtain ⟨hneC, h3P⟩ := Finset.mem_erase.mp h3
                exact Or.inl (P.cell_disj C hC D₂ h3P hneC.symm
                  ⟨hC₁C₂_un ▸ Or.inr hx1, hx2⟩)
          · obtain ⟨hneC₁, h1P⟩ := Finset.mem_erase.mp h1'
            rcases Finset.mem_insert.mp hD₂ with rfl | h2
            · exact Or.inl (P.cell_disj D₁ h1P C hC hneC₁ ⟨hx1, hC₁C₂_un ▸ Or.inl hx2⟩)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact Or.inl (P.cell_disj D₁ h1P C hC hneC₁ ⟨hx1, hC₁C₂_un ▸ Or.inr hx2⟩)
              · exact Or.inl (P.cell_disj D₁ h1P D₂ (Finset.mem_erase.mp h3).2 hne ⟨hx1, hx2⟩)
      edge_cells := fun ed hed ↦ by
        rcases Finset.mem_insert.mp hed with rfl | hedP
        · right
          refine ⟨C₁, Finset.mem_insert_self _ _, C₂,
            Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hC₁_ne_C₂,
            hC₁C₂_inter ▸ inter_subset_left, hC₁C₂_inter ▸ inter_subset_right, fun D hD hsub ↦ ?_⟩
          rcases Finset.mem_insert.mp hD with rfl | h1
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp h1 with rfl | h2
            · exact Or.inr rfl
            · exact (hδ_not_other D h2 hsub).elim
        · have hsub_C₁C₂ : ∀ Ci ∈ ({C₁, C₂} : Set (Set S)), ed ⊆ Ci → ed ⊆ C := fun Ci hCi h ↦
            h.trans (hC₁C₂_un ▸ (by
              rcases hCi with rfl | rfl; exacts [subset_union_left, subset_union_right]))
          by_cases hedC : ed ⊆ C
          · have hCi_sub : (ed ⊆ C₁ ∧ ¬ ed ⊆ C₂) ∨ (ed ⊆ C₂ ∧ ¬ ed ⊆ C₁) := by
              rcases hedge_split ed hedP hedC with ⟨hsub1, hdisj2⟩ | ⟨hsub2, hdisj1⟩
              · refine Or.inl ⟨hsub1.trans (fun x hx ↦ by
                    obtain ⟨z, hzJ, rfl⟩ := hfr₁.subset hx
                    exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩), fun h2 ↦ ?_⟩
                obtain ⟨x, hxe, hxV⟩ := P.graph.edge_sdiff_verts_nonempty hedP
                have hx2 : x ∈ C₂ := h2 hxe
                have hx_not_int2 : x ∉ interior C₂ := fun h ↦
                  disjoint_left.mp hdisj_int (hint_un.subset (Or.inr h)).1
                    (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨ed, hedP, hxe⟩)
                have hx_fr2 : x ∈ frontier C₂ := by
                  obtain ⟨z, hzD, rfl⟩ := hx2
                  by_contra hnot
                  exact hx_not_int2 (hint₂ ▸ ⟨z, TauCeti.mem_jordanInside_iff.mpr
                    ⟨hzD, fun hzJ ↦ hnot (hfr₂ ▸ ⟨z, hzJ, rfl⟩)⟩, rfl⟩)
                exact disjoint_left.mp hdisj2 ⟨hxe, hxV⟩ hx_fr2
              · refine Or.inr ⟨hsub2.trans (fun x hx ↦ by
                    obtain ⟨z, hzJ, rfl⟩ := hfr₂.subset hx
                    exact ⟨z, TauCeti.subset_filledHull hzJ, rfl⟩), fun h1 ↦ ?_⟩
                obtain ⟨x, hxe, hxV⟩ := P.graph.edge_sdiff_verts_nonempty hedP
                have hx1 : x ∈ C₁ := h1 hxe
                have hx_not_int1 : x ∉ interior C₁ := fun h ↦
                  disjoint_left.mp hdisj_int (hint_un.subset (Or.inl h)).1
                    (P.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨ed, hedP, hxe⟩)
                have hx_fr1 : x ∈ frontier C₁ := by
                  obtain ⟨z, hzD, rfl⟩ := hx1
                  by_contra hnot
                  exact hx_not_int1 (hint₁ ▸ ⟨z, TauCeti.mem_jordanInside_iff.mpr
                    ⟨hzD, fun hzJ ↦ hnot (hfr₁ ▸ ⟨z, hzJ, rfl⟩)⟩, rfl⟩)
                exact disjoint_left.mp hdisj1 ⟨hxe, hxV⟩ hx_fr1
            rcases P.edge_cells ed hedP with ⟨C₀, ⟨hC₀, hC₀e⟩, huniq⟩ |
              ⟨D₁, hD₁, D₂, hD₂, hneD, h1e, h2e, hall⟩
            · have hC₀eq : C₀ = C := (huniq C ⟨hC, hedC⟩).symm; subst hC₀eq
              left
              rcases hCi_sub with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
              · refine ⟨C₁, ⟨Finset.mem_insert_self _ _, h1⟩, fun D ⟨hD, hDe⟩ ↦ ?_⟩
                rcases Finset.mem_insert.mp hD with rfl | hD1
                · rfl
                · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                  · exact (hn2 hDe).elim
                  · exact ((Finset.mem_erase.mp hD2).1
                      (huniq D ⟨(Finset.mem_erase.mp hD2).2, hDe⟩)).elim
              · refine ⟨C₂, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), h2⟩,
                  fun D ⟨hD, hDe⟩ ↦ ?_⟩
                rcases Finset.mem_insert.mp hD with rfl | hD1
                · exact (hn1 hDe).elim
                · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                  · rfl
                  · exact ((Finset.mem_erase.mp hD2).1
                      (huniq D ⟨(Finset.mem_erase.mp hD2).2, hDe⟩)).elim
            · right
              have hC_one : C = D₁ ∨ C = D₂ := hall C hC hedC
              have hpick : ∃ D_other ∈ P.cells.erase C, ed ⊆ D_other ∧
                  ∀ D ∈ P.cells.erase C, ed ⊆ D → D = D_other := by
                rcases hC_one with rfl | rfl
                · exact ⟨D₂, Finset.mem_erase.mpr ⟨hneD.symm, hD₂⟩, h2e, fun D hD hDe ↦
                    (hall D (Finset.mem_erase.mp hD).2 hDe).resolve_left (Finset.mem_erase.mp hD).1⟩
                · exact ⟨D₁, Finset.mem_erase.mpr ⟨hneD, hD₁⟩, h1e, fun D hD hDe ↦
                    (hall D (Finset.mem_erase.mp hD).2 hDe).resolve_right
                      (Finset.mem_erase.mp hD).1⟩
              obtain ⟨D_oth, hD_oth, hD_othe, hD_oth_uniq⟩ := hpick
              rcases hCi_sub with ⟨h1, hn2⟩ | ⟨h2, hn1⟩
              · refine ⟨C₁, Finset.mem_insert_self _ _, D_oth,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hD_oth),
                  fun hEq ↦ hC_not_mem C₁ (Or.inl rfl) (hEq ▸ (Finset.mem_erase.mp hD_oth).2),
                  h1, hD_othe, fun D hD hDe ↦ ?_⟩
                rcases Finset.mem_insert.mp hD with rfl | hD1
                · exact Or.inl rfl
                · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                  · exact (hn2 hDe).elim
                  · exact Or.inr (hD_oth_uniq D hD2 hDe)
              · refine ⟨C₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), D_oth,
                  Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hD_oth),
                  fun hEq ↦ hC_not_mem C₂ (Or.inr rfl) (hEq ▸ (Finset.mem_erase.mp hD_oth).2),
                  h2, hD_othe, fun D hD hDe ↦ ?_⟩
                rcases Finset.mem_insert.mp hD with rfl | hD1
                · exact (hn1 hDe).elim
                · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                  · exact Or.inl rfl
                  · exact Or.inr (hD_oth_uniq D hD2 hDe)
          · rcases P.edge_cells ed hedP with ⟨C₀, ⟨hC₀, hC₀e⟩, huniq⟩ |
              ⟨D₁, hD₁, D₂, hD₂, hneD, h1e, h2e, hall⟩
            · have hC₀_ne : C₀ ≠ C := fun hEq ↦ hedC (hEq ▸ hC₀e)
              refine Or.inl ⟨C₀, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hC₀_ne, hC₀⟩)), hC₀e⟩, fun D ⟨hD, hDe⟩ ↦ ?_⟩
              rcases Finset.mem_insert.mp hD with rfl | hD1
              · exact (hedC (hsub_C₁C₂ C₁ (Or.inl rfl) hDe)).elim
              · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                · exact (hedC (hsub_C₁C₂ C₂ (Or.inr rfl) hDe)).elim
                · exact huniq D ⟨(Finset.mem_erase.mp hD2).2, hDe⟩
            · have hD₁_ne : D₁ ≠ C := fun hEq ↦ hedC (hEq ▸ h1e)
              have hD₂_ne : D₂ ≠ C := fun hEq ↦ hedC (hEq ▸ h2e)
              refine Or.inr ⟨D₁, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hD₁_ne, hD₁⟩)),
                D₂, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                  (Finset.mem_erase.mpr ⟨hD₂_ne, hD₂⟩)), hneD, h1e, h2e, fun D hD hDe ↦ ?_⟩
              rcases Finset.mem_insert.mp hD with rfl | hD1
              · exact (hedC (hsub_C₁C₂ C₁ (Or.inl rfl) hDe)).elim
              · rcases Finset.mem_insert.mp hD1 with rfl | hD2
                · exact (hedC (hsub_C₁C₂ C₂ (Or.inr rfl) hDe)).elim
                · exact hall D (Finset.mem_erase.mp hD2).2 hDe }
  have hcar : P'.carrier = P.carrier := by
    ext x; simp only [SurfaceDiskPatch.carrier_def, P', mem_iUnion, exists_prop, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨D, rfl | rfl | ⟨_, hDP⟩, hx⟩
      · exact ⟨C, hC, hC₁C₂_un ▸ Or.inl hx⟩
      · exact ⟨C, hC, hC₁C₂_un ▸ Or.inr hx⟩
      · exact ⟨D, hDP, hx⟩
    · rintro ⟨D, hDP, hx⟩
      by_cases hDC : D = C
      · rw [hDC, ← hC₁C₂_un] at hx
        rcases hx with h1 | h2
        · exact ⟨C₁, Or.inl rfl, h1⟩
        · exact ⟨C₂, Or.inr (Or.inl rfl), h2⟩
      · exact ⟨D, Or.inr (Or.inr ⟨hDC, hDP⟩), hx⟩
  exact ⟨P', C₁, C₂, rfl, Finset.coe_insert _ _,
    by simp only [P', Finset.coe_insert, Finset.coe_erase],
    hC₁_ne_C₂, hC_not_mem C₁ (Or.inl rfl),
    hC_not_mem C₂ (Or.inr rfl), hC₁C₂_un, hC₁C₂_inter, hint_un, hint_disj, hcar, hG'_loc⟩

/-- Iteratively splits cells of `P` along finitely many crosscuts `δ 0, ..., δ (k - 1)` whose
endpoints lie in `P.graph.verts` and whose open interiors are pairwise disjoint and lie inside
cell interiors of `P`. -/
theorem SurfaceDiskPatch.exists_split_crosscuts {S : Type*} [TopologicalSpace S] [T2Space S]
    (P : SurfaceDiskPatch S) {k : ℕ} (u v : Fin k → S) (δ : ∀ i : Fin k, Path (u i) (v i))
    (huV : ∀ i, u i ∈ P.graph.verts) (hvV : ∀ i, v i ∈ P.graph.verts)
    (hδ_inj : ∀ i, Injective (δ i))
    (hδ_int : ∀ i, ∃ C ∈ P.cells, δ i '' Ioo (0 : I) 1 ⊆ interior C)
    (hδ_disj : Pairwise fun i j ↦ Disjoint (δ i '' Ioo (0 : I) 1) (δ j '' Ioo (0 : I) 1)) :
    ∃ P' : SurfaceDiskPatch S,
      P'.carrier = P.carrier ∧
      P'.graph.verts = P.graph.verts ∧
      P'.graph.locus = P.graph.locus ∪ ⋃ i : Fin k, range (δ i) ∧
      (∀ i : Fin k, range (δ i) ∈ P'.graph.edges) ∧
      ∀ e ∈ P'.graph.edges, e ∈ P.graph.edges ∨ ∃ i : Fin k, e = range (δ i) := by
  classical
  have hstep : ∀ n : ℕ, n ≤ k →
      ∃ Pn : SurfaceDiskPatch S,
        Pn.carrier = P.carrier ∧
        Pn.graph.verts = P.graph.verts ∧
        Pn.graph.locus = P.graph.locus ∪ ⋃ (i : Fin k) (_ : i.1 < n), range (δ i) ∧
        (∀ i : Fin k, i.1 < n → range (δ i) ∈ Pn.graph.edges) ∧
        (∀ e ∈ Pn.graph.edges, e ∈ P.graph.edges ∨ ∃ i : Fin k, e = range (δ i)) ∧
        ∀ i : Fin k, n ≤ i.1 → ∃ C ∈ Pn.cells, δ i '' Ioo (0 : I) 1 ⊆ interior C := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨P, rfl, rfl, by simp, fun i hi ↦ (Nat.not_lt_zero _ hi).elim,
        fun e he ↦ Or.inl he, fun i _ ↦ hδ_int i⟩
    | succ m ih =>
      intro hm
      obtain ⟨Pm, hcar, hV, hloc, hedges, hedges_sub, hrem⟩ := ih (Nat.le_of_succ_le hm)
      let im : Fin k := ⟨m, hm⟩
      obtain ⟨C, hC, hδm_int⟩ := hrem im le_rfl
      have huv_m : u im ≠ v im := Path.source_ne_target_of_injective (hδ_inj im)
      obtain ⟨P', C₁, C₂, hV', hE', hcells', _, _, _, _, _, hint_un, hdisj_int, hcar', hloc'⟩ :=
        Pm.exists_split_crosscut hC (hV ▸ huV im) (hV ▸ hvV im) huv_m (δ im) (hδ_inj im) hδm_int
      refine ⟨P', hcar'.trans hcar, hV'.trans hV, ?_, fun i hi ↦ ?_, fun e he ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hloc', hloc]; ext x; simp only [mem_union, mem_iUnion]
        constructor
        · rintro ((hx | ⟨i, hi, hx⟩) | hx)
          · exact Or.inl hx
          · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, hx⟩
          · exact Or.inr ⟨im, Nat.lt_succ_self m, hx⟩
        · rintro (hx | ⟨i, hi, hx⟩)
          · exact Or.inl (Or.inl hx)
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
            · exact Or.inl (Or.inr ⟨i, hlt, hx⟩)
            · have hi_eq : i = im := Fin.ext heq
              exact Or.inr (hi_eq ▸ hx)
      · have hE'_mem : ∀ e : Set S, e ∈ P'.graph.edges ↔ e = range (δ im) ∨ e ∈ Pm.graph.edges :=
          fun e ↦ by simpa [Finset.mem_coe, mem_insert_iff] using Set.ext_iff.mp hE' e
        rw [hE'_mem]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact Or.inr (hedges i hlt)
        · have hi_eq : i = im := Fin.ext heq
          exact Or.inl (by rw [hi_eq])
      · have hE'_mem :
            ∀ e' : Set S, e' ∈ P'.graph.edges ↔ e' = range (δ im) ∨ e' ∈ Pm.graph.edges :=
          fun e' ↦ by simpa [Finset.mem_coe, mem_insert_iff] using Set.ext_iff.mp hE' e'
        rcases (hE'_mem e).mp he with rfl | hePm
        · exact Or.inr ⟨im, rfl⟩
        · exact hedges_sub e hePm
      · have hC'_mem : ∀ D : Set S,
            D ∈ P'.cells ↔ D = C₁ ∨ D = C₂ ∨ (D ∈ Pm.cells ∧ D ≠ C) := fun D ↦ by
          simpa [Finset.mem_coe, mem_insert_iff, mem_sdiff, mem_singleton_iff] using
            Set.ext_iff.mp hcells' D
        obtain ⟨D, hD, hδi_int⟩ := hrem i (Nat.le_of_succ_le hi)
        by_cases hDC : D = C
        · subst hDC
          have hne : i ≠ im := fun h ↦ by
            have := congrArg Fin.val h; dsimp [im] at this; omega
          have hdisj_r : Disjoint (δ i '' Ioo (0 : I) 1) (range (δ im)) := by
            rw [disjoint_left]; rintro x hx ⟨t, rfl⟩
            rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (a := (0 : I)) (b := 1) t.2 with
              rfl | rfl | ht
            · obtain ⟨-, -, -, -, -, -, hdisjC⟩ := Pm.cell_disk D hC
              exact disjoint_left.mp hdisjC (hδi_int hx)
                (Pm.graph.verts_subset_locus ((δ im).source.symm ▸ (hV ▸ huV im)))
            · obtain ⟨-, -, -, -, -, -, hdisjC⟩ := Pm.cell_disk D hC
              exact disjoint_left.mp hdisjC (hδi_int hx)
                (Pm.graph.verts_subset_locus ((δ im).target.symm ▸ (hV ▸ hvV im)))
            · exact disjoint_left.mp (hδ_disj hne) hx ⟨t, ht, rfl⟩
          have hsub_u : δ i '' Ioo (0 : I) 1 ⊆ interior C₁ ∪ interior C₂ := fun x hx ↦
            hint_un ▸ ⟨hδi_int hx, disjoint_left.mp hdisj_r hx⟩
          have hconn : IsConnected (δ i '' Ioo (0 : I) 1) :=
            (isConnected_Ioo zero_lt_one).image (δ i) (δ i).continuous.continuousOn
          have hside :
              δ i '' Ioo (0 : I) 1 ⊆ interior C₁ ∨ δ i '' Ioo (0 : I) 1 ⊆ interior C₂ := by
            by_contra hnot; push Not at hnot
            obtain ⟨x₁, hx₁, hx₁n⟩ := not_subset.mp hnot.1
            obtain ⟨x₂, hx₂, hx₂n⟩ := not_subset.mp hnot.2
            have hx₁_in2 : x₁ ∈ interior C₂ := (hsub_u hx₁).resolve_left hx₁n
            have hx₂_in1 : x₂ ∈ interior C₁ := (hsub_u hx₂).resolve_right hx₂n
            obtain ⟨w, -, hw1, hw2⟩ := hconn.isPreconnected (interior C₁) (interior C₂)
              isOpen_interior isOpen_interior hsub_u ⟨x₂, hx₂, hx₂_in1⟩ ⟨x₁, hx₁, hx₁_in2⟩
            exact disjoint_left.mp hdisj_int hw1 hw2
          rcases hside with h1 | h2
          · exact ⟨C₁, (hC'_mem C₁).mpr (Or.inl rfl), h1⟩
          · exact ⟨C₂, (hC'_mem C₂).mpr (Or.inr (Or.inl rfl)), h2⟩
        · exact ⟨D, (hC'_mem D).mpr (Or.inr (Or.inr ⟨hD, hDC⟩)), hδi_int⟩
  obtain ⟨P', hcar, hV, hloc, hedges, hedges_sub, -⟩ := hstep k le_rfl
  refine ⟨P', hcar, hV, ?_, fun i ↦ hedges i i.2, hedges_sub⟩
  rw [hloc]; congr 1; ext x; simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨i, _, hx⟩ ↦ ⟨i, hx⟩, fun ⟨i, hx⟩ ↦ ⟨i, i.2, hx⟩⟩

end Homeomorph.MappingClassGroup
