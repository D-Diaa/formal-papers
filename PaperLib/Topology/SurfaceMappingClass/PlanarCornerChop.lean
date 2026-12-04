module

public import PaperLib.Topology.SurfaceMappingClass.PlanarDomainSplit

import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.Path.Arc
import PaperLib.Topology.SurfaceMappingClass.PlanarDiskMerge
import PaperLib.Topology.SurfaceMappingClass.PlanarRegularDecomp
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import PaperLib.Topology.SurfaceMappingClass.PlanarVertexSectors
import PaperLib.Topology.SurfaceMappingClass.PlanarVertexSpokes
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Corner-Chopping Induction and Planar Domain Disk Decomposition

This module completes the proof that every `PlanarDomain D` admits a finite topological disk
decomposition `PlanarDiskDecomp D` refining `D.graph`.

Given any boundary vertex `v ∈ D.graph.verts` of degree `> 2`, we extract a corner sector `S_sec`
from `PlanarVertexSectors`, draw a simple crosscut `β` inside `jordanInside S_sec` joining
interior points `a, b` of its two bounding edges, chop off the single corner disk `D_corner`,
verify that the remaining domain `D'` is a valid `PlanarDomain` with `D'.graph.excess <
D.graph.excess`, and merge the inductive disk decomposition of `D'` with `D_corner` along the seam
`range β ∪ {v}` via `PlanarDiskDecomp.merge_along_seam`. When `D.graph.excess = 0`, every vertex
has degree `2` by `PlanarDomain.two_le_degree`, and `PlanarDomain.exists_disk_decomp_of_two_regular`
closes the base case.

## Main results
- `Homeomorph.MappingClassGroup.PlanarDomain.exists_disk_decomp`: every `PlanarDomain D` admits a
  `PlanarDiskDecomp D`.
-/

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Interior Crosscut Between Two Points on a Jordan Curve -/

private lemma exists_jordan_crosscut {C : Set ℂ} (hC : TauCeti.IsJordanCurve C)
    {a b : ℂ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) :
    ∃ β : Path a b, Injective β ∧ β '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C := by
  obtain ⟨eC⟩ := TauCeti.isJordanCurve_iff.mp hC
  let ψ : sphere (0 : ℂ) 1 ≃ₜ C := Circle.homeomorphSphere.symm.trans eC.symm
  obtain ⟨E, hEu, hEB⟩ := TauCeti.exists_homeomorph_closedBall_filledHull_of_boundary hC ψ
  let p : sphere (0 : ℂ) 1 := ψ.symm ⟨a, ha⟩
  let q : sphere (0 : ℂ) 1 := ψ.symm ⟨b, hb⟩
  have hpq : (p : ℂ) ≠ (q : ℂ) := fun hEq ↦ hab (by
    have h1 := congrArg (fun u ↦ (ψ u : ℂ)) (Subtype.ext hEq)
    simpa [p, q] using h1)
  have hp_norm : ‖(p : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq_norm : ‖(q : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  let seg : I → ℂ := fun t ↦ (1 - (t : ℝ)) • (p : ℂ) + (t : ℝ) • (q : ℂ)
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hseg_cb : ∀ t : I, seg t ∈ closedBall (0 : ℂ) 1 := fun t ↦ by
    rw [mem_closedBall_zero_iff]
    calc ‖seg t‖ ≤ ‖(1 - (t : ℝ)) • (p : ℂ)‖ + ‖(t : ℝ) • (q : ℂ)‖ := norm_add_le _ _
      _ = |1 - (t : ℝ)| * ‖(p : ℂ)‖ + |(t : ℝ)| * ‖(q : ℂ)‖ := by rw [norm_smul, norm_smul]; rfl
      _ = (1 - (t : ℝ)) * 1 + (t : ℝ) * 1 := by
        rw [hp_norm, hq_norm, abs_of_nonneg (sub_nonneg.mpr t.2.2), abs_of_nonneg t.2.1]
      _ = 1 := by ring
  have hseg_ball : ∀ t ∈ Ioo (0 : I) 1, seg t ∈ ball (0 : ℂ) 1 := fun t ⟨ht0, ht1⟩ ↦ by
    rw [mem_ball_zero_iff]
    have hns_p : Complex.normSq (p : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, hp_norm]; norm_num
    have hns_q : Complex.normSq (q : ℂ) = 1 := by rw [Complex.normSq_eq_norm_sq, hq_norm]; norm_num
    have hns_diff : 0 < Complex.normSq ((p : ℂ) - (q : ℂ)) :=
      Complex.normSq_pos.mpr (sub_ne_zero.mpr hpq)
    have hns_seg : Complex.normSq (seg t) =
        1 - (t : ℝ) * (1 - (t : ℝ)) * Complex.normSq ((p : ℂ) - (q : ℂ)) := by
      have hp' : (p : ℂ).re * (p : ℂ).re + (p : ℂ).im * (p : ℂ).im = 1 := by
        simpa [Complex.normSq_apply] using hns_p
      have hq' : (q : ℂ).re * (q : ℂ).re + (q : ℂ).im * (q : ℂ).im = 1 := by
        simpa [Complex.normSq_apply] using hns_q
      simp only [seg, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      linear_combination (1 - (t : ℝ)) * hp' + (t : ℝ) * hq'
    have hlt : Complex.normSq (seg t) < 1 := by
      rw [hns_seg]
      have h1 : (0 : ℝ) < (t : ℝ) := ht0
      have h2 : (0 : ℝ) < 1 - (t : ℝ) := sub_pos.mpr ht1
      nlinarith [mul_pos (mul_pos h1 h2) hns_diff]
    rw [Complex.normSq_eq_norm_sq] at hlt
    nlinarith [norm_nonneg (seg t)]
  have hseg_inj : Injective seg := fun s t hEq ↦ by
    have hsub : ((t : ℝ) - (s : ℝ)) • ((q : ℂ) - (p : ℂ)) = 0 := by
      have h1 : seg t - seg s = ((t : ℝ) - (s : ℝ)) • ((q : ℂ) - (p : ℂ)) := by
        simp only [seg, sub_smul, smul_sub]; abel
      rw [← h1, hEq, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | h0
    · exact Subtype.ext (by linarith)
    · exact (hpq (sub_eq_zero.mp h0).symm).elim
  let β : Path a b :=
    { toFun := fun t ↦ (E ⟨seg t, hseg_cb t⟩ : ℂ)
      continuous_toFun := continuous_subtype_val.comp
        (E.continuous.comp (hseg_cont.subtype_mk hseg_cb))
      source' := by
        have h0 : (⟨seg 0, hseg_cb 0⟩ : closedBall (0 : ℂ) 1) =
            ⟨p.1, sphere_subset_closedBall p.2⟩ := Subtype.ext (by simp [seg])
        rw [h0, hEu p]
        exact congrArg Subtype.val (ψ.apply_symm_apply ⟨a, ha⟩)
      target' := by
        have h1 : (⟨seg 1, hseg_cb 1⟩ : closedBall (0 : ℂ) 1) =
            ⟨q.1, sphere_subset_closedBall q.2⟩ := Subtype.ext (by simp [seg])
        rw [h1, hEu q]
        exact congrArg Subtype.val (ψ.apply_symm_apply ⟨b, hb⟩) }
  refine ⟨β, fun s t hEq ↦ hseg_inj (congrArg Subtype.val (E.injective (Subtype.ext hEq))), ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact TauCeti.mem_jordanInside_iff.mpr ((hEB ⟨seg t, hseg_cb t⟩).mp (hseg_ball t ht))

/-! ### 2. Single-Cell Disk Decomposition of a Triangle Jordan Domain -/

private lemma exists_single_cell_decomp (D : PlanarDomain) {J : Set ℂ}
    (hJ : TauCeti.IsJordanCurve J) (hreg : D.region = TauCeti.jordanInside J)
    (hloc : D.graph.locus = J)
    (hverts : ∃ v₁ ∈ D.graph.verts, ∃ v₂ ∈ D.graph.verts, v₁ ≠ v₂ ∧ v₁ ∈ J ∧ v₂ ∈ J) :
    Nonempty (PlanarDiskDecomp D) := by
  have hcl : closure D.region = TauCeti.filledHull J := by
    rw [hreg, hJ.closure_jordanInside]
  refine ⟨{
    graph := D.graph
    cells := {TauCeti.filledHull J}
    verts_subset := Subset.rfl
    locus_subset := Subset.rfl
    locus_subset_closure := hloc ▸ hcl ▸ TauCeti.subset_filledHull
    edge_dichotomy := fun e he ↦ Or.inl ⟨e, he, Subset.rfl⟩
    cells_cover := by simp [hcl]
    cell_jordan := fun C hC ↦ by
      rw [Finset.mem_singleton] at hC; subst hC
      refine ⟨J, hJ, rfl, hloc.symm.subset,
        fun e he ↦ Or.inl (hloc ▸ fun z hz ↦ D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩),
        hverts, hreg.symm.subset, ?_⟩
      rw [hloc, disjoint_left]; intro z hz hzJ
      exact (TauCeti.mem_jordanInside_iff.mp hz).2 hzJ
    cell_disj := fun C₁ h₁ C₂ h₂ hne ↦ by
      rw [Finset.mem_singleton] at h₁ h₂; exact (hne (h₁.trans h₂.symm)).elim
    boundary_edge_unique_cell := fun e he _ ↦
      ⟨TauCeti.filledHull J, ⟨Finset.mem_singleton_self _, fun z hz ↦
        TauCeti.subset_filledHull
          (hloc ▸ (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩))⟩,
        fun C ⟨hC, _⟩ ↦ Finset.mem_singleton.mp hC⟩
    interior_edge_two_cells := fun e he hint ↦ by
      obtain ⟨z, hz⟩ := D.graph.edge_sdiff_verts_nonempty he
      exact (disjoint_left.mp D.disjoint_region_locus (hint hz)
        (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz.1⟩)).elim }⟩

/-! ### 3. Corner-Chopping Step Reducing Degree Excess by 2 -/

private lemma exists_corner_chop (D : PlanarDomain) {v : ℂ} (hv : v ∈ D.graph.verts)
    (hd : 2 < D.graph.degree v) :
    ∃ D' : PlanarDomain, D'.graph.excess < D.graph.excess ∧
      (Nonempty (PlanarDiskDecomp D') → Nonempty (PlanarDiskDecomp D)) := by
  classical
  obtain ⟨hd4, dst₁, dst₂, γ₁, γ₂, u₁, u₂, arc, hγ₁, hγ₂, harc, he₁_mem, he₂_mem, he₁₂_ne,
    hdst₁_V, hdst₂_V, hdst₁_ne, hdst₂_ne, hγ₁_V, hγ₂_V, hu₁_pos, hu₁_lt, hu₂_pos, hu₂_lt,
    hsp₁_arc, hsp₂_arc, hsp₁₂_inter, hS_sec, hS_in, hv_cl_rem,
    ⟨N₁, hN₁_open, hN₁_sub, hN₁_reg⟩, ⟨N₂, hN₂_open, hN₂_sub, hN₂_reg⟩⟩ :=
    D.exists_corner_sector hv hd
  set S_sec := range (γ₁.subpath 0 u₁) ∪ range arc ∪ range (γ₂.subpath 0 u₂)
  -- Midpoints `m₁ := u₁ / 2`, `m₂ := u₂ / 2` and cut endpoints `a := γ₁ m₁`, `b := γ₂ m₂`.
  let m₁ : I := ⟨(u₁ : ℝ) / 2, by linarith [u₁.2.1], by linarith [u₁.2.2]⟩
  let m₂ : I := ⟨(u₂ : ℝ) / 2, by linarith [u₂.2.1], by linarith [u₂.2.2]⟩
  have hm₁_pos : (0 : I) < m₁ := Subtype.mk_lt_mk.mpr (half_pos hu₁_pos)
  have hm₁_lt : m₁ < u₁ := Subtype.mk_lt_mk.mpr (half_lt_self hu₁_pos)
  have hm₁_lt1 : m₁ < 1 := lt_trans hm₁_lt hu₁_lt
  have hm₂_pos : (0 : I) < m₂ := Subtype.mk_lt_mk.mpr (half_pos hu₂_pos)
  have hm₂_lt : m₂ < u₂ := Subtype.mk_lt_mk.mpr (half_lt_self hu₂_pos)
  have hm₂_lt1 : m₂ < 1 := lt_trans hm₂_lt hu₂_lt
  let a : ℂ := γ₁ m₁
  let b : ℂ := γ₂ m₂
  have ha_notV : a ∉ (D.graph.verts : Set ℂ) := fun h ↦ by
    rcases hγ₁_V.subset ⟨mem_range_self m₁, h⟩ with hEq | hEq
    · exact hm₁_pos.ne' (hγ₁ (hEq.trans γ₁.source.symm))
    · exact hm₁_lt1.ne (hγ₁ (hEq.trans γ₁.target.symm))
  have hb_notV : b ∉ (D.graph.verts : Set ℂ) := fun h ↦ by
    rcases hγ₂_V.subset ⟨mem_range_self m₂, h⟩ with hEq | hEq
    · exact hm₂_pos.ne' (hγ₂ (hEq.trans γ₂.source.symm))
    · exact hm₂_lt1.ne (hγ₂ (hEq.trans γ₂.target.symm))
  have hab : a ≠ b := fun hEq ↦ ha_notV (D.graph.edge_disj _ he₁_mem _ he₂_mem he₁₂_ne
    ⟨mem_range_self m₁, hEq ▸ mem_range_self m₂⟩)
  have ha_S : a ∈ S_sec := Or.inl (Or.inl (by
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₁ from u₁.2.1)]
    exact ⟨m₁, ⟨m₁.2.1, hm₁_lt.le⟩, rfl⟩))
  have hb_S : b ∈ S_sec := Or.inr (by
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₂ from u₂.2.1)]
    exact ⟨m₂, ⟨m₂.2.1, hm₂_lt.le⟩, rfl⟩)
  -- Interior crosscut `β : Path a b` inside `jordanInside S_sec`.
  obtain ⟨β, hβ_inj, hβ_in⟩ := exists_jordan_crosscut hS_sec ha_S hb_S hab
  have hβ_disj_S : range β ∩ S_sec = {a, b} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨β.source_mem_range, ha_S⟩
      · exact ⟨β.target_mem_range, hb_S⟩)
    rintro z ⟨⟨t, rfl⟩, hzS⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ β.source)
    · by_cases ht1 : t = 1
      · exact Or.inr (ht1 ▸ β.target)
      · exact ((TauCeti.mem_jordanInside_iff.mp
          (hβ_in ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
            lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)).2 hzS).elim
  -- Split `S_sec` at `{a, b}` into `cornerArc` and `outerArc`, and apply `IsThetaTriad`.
  let p₁_in : Path v a := (γ₁.subpath 0 m₁).cast γ₁.source.symm rfl
  let p₂_in : Path v b := (γ₂.subpath 0 m₂).cast γ₂.source.symm rfl
  let p₁_mid : Path a (γ₁ u₁) := γ₁.subpath m₁ u₁
  let p₂_mid : Path b (γ₂ u₂) := γ₂.subpath m₂ u₂
  let p₁_out : Path a dst₁ := (γ₁.subpath m₁ 1).cast rfl γ₁.target.symm
  let p₂_out : Path b dst₂ := (γ₂.subpath m₂ 1).cast rfl γ₂.target.symm
  have hp₁in_r : range p₁_in = γ₁ '' Icc 0 m₁ := by
    rw [show range p₁_in = range (γ₁.subpath 0 m₁) from rfl, Path.range_subpath,
      Set.uIcc_of_le (show (0 : I) ≤ m₁ from m₁.2.1)]
  have hp₂in_r : range p₂_in = γ₂ '' Icc 0 m₂ := by
    rw [show range p₂_in = range (γ₂.subpath 0 m₂) from rfl, Path.range_subpath,
      Set.uIcc_of_le (show (0 : I) ≤ m₂ from m₂.2.1)]
  have hp₁mid_r : range p₁_mid = γ₁ '' Icc m₁ u₁ := by
    rw [Path.range_subpath, Set.uIcc_of_le hm₁_lt.le]
  have hp₂mid_r : range p₂_mid = γ₂ '' Icc m₂ u₂ := by
    rw [Path.range_subpath, Set.uIcc_of_le hm₂_lt.le]
  have hp₁out_r : range p₁_out = γ₁ '' Icc m₁ 1 := by
    rw [show range p₁_out = range (γ₁.subpath m₁ 1) from rfl, Path.range_subpath,
      Set.uIcc_of_le (show m₁ ≤ (1 : I) from m₁.2.2)]
  have hp₂out_r : range p₂_out = γ₂ '' Icc m₂ 1 := by
    rw [show range p₂_out = range (γ₂.subpath m₂ 1) from rfl, Path.range_subpath,
      Set.uIcc_of_le (show m₂ ≤ (1 : I) from m₂.2.2)]
  have hp₁in_inj : Injective p₁_in := (Path.injective_subpath_iff hγ₁ 0 m₁).mpr hm₁_pos.ne
  have hp₂in_inj : Injective p₂_in := (Path.injective_subpath_iff hγ₂ 0 m₂).mpr hm₂_pos.ne
  have hp₁mid_inj : Injective p₁_mid := (Path.injective_subpath_iff hγ₁ m₁ u₁).mpr hm₁_lt.ne
  have hp₂mid_inj : Injective p₂_mid := (Path.injective_subpath_iff hγ₂ m₂ u₂).mpr hm₂_lt.ne
  have hp₁out_inj : Injective p₁_out := (Path.injective_subpath_iff hγ₁ m₁ 1).mpr hm₁_lt1.ne
  have hp₂out_inj : Injective p₂_out := (Path.injective_subpath_iff hγ₂ m₂ 1).mpr hm₂_lt1.ne
  have hsub_u : ∀ {x y : ℂ} (γ : Path x y) {a₁ b₁ u₀ : I}, a₁ ≤ b₁ → b₁ ≤ u₀ →
      γ '' Icc a₁ b₁ ⊆ range (γ.subpath 0 u₀) := by
    intro x y γ a₁ b₁ u₀ _ hbu
    rw [Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₀ from u₀.2.1)]
    rintro _ ⟨t, ⟨-, h1⟩, rfl⟩; exact ⟨t, ⟨t.2.1, le_trans h1 hbu⟩, rfl⟩
  have hp₁in_sub : range p₁_in ⊆ range (γ₁.subpath 0 u₁) :=
    hp₁in_r ▸ hsub_u γ₁ (show (0 : I) ≤ m₁ from m₁.2.1) hm₁_lt.le
  have hp₂in_sub : range p₂_in ⊆ range (γ₂.subpath 0 u₂) :=
    hp₂in_r ▸ hsub_u γ₂ (show (0 : I) ≤ m₂ from m₂.2.1) hm₂_lt.le
  have hp₁mid_sub : range p₁_mid ⊆ range (γ₁.subpath 0 u₁) := hp₁mid_r ▸ hsub_u γ₁ hm₁_lt.le le_rfl
  have hp₂mid_sub : range p₂_mid ⊆ range (γ₂.subpath 0 u₂) := hp₂mid_r ▸ hsub_u γ₂ hm₂_lt.le le_rfl
  have h12_in_inter : range p₁_in ∩ range p₂_in = {v} :=
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hsp₁₂_inter.subset ⟨hp₁in_sub h1, hp₂in_sub h2⟩)
      (singleton_subset_iff.mpr ⟨p₁_in.source_mem_range, p₂_in.source_mem_range⟩)
  let cornerArc : Path a b := p₁_in.symm.trans p₂_in
  let outerArc : Path a b := p₁_mid.trans (arc.trans p₂_mid.symm)
  have hcorner_r : range cornerArc = range p₁_in ∪ range p₂_in := by
    simp only [cornerArc, Path.trans_range, Path.symm_range]
  have houter_r : range outerArc = range p₁_mid ∪ (range arc ∪ range p₂_mid) := by
    simp only [outerArc, Path.trans_range, Path.symm_range]
  have hcorner_inj : Injective cornerArc :=
    injective_trans_of_inter_eq_singleton ((Path.injective_symm_iff _).mpr hp₁in_inj) hp₂in_inj
      (by rw [Path.symm_range]; exact h12_in_inter)
  have harc_p₂mid_inter : range arc ∩ range p₂_mid = {γ₂ u₂} :=
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hsp₂_arc.subset ⟨hp₂mid_sub h2, h1⟩)
      (singleton_subset_iff.mpr ⟨arc.target_mem_range, p₂_mid.target_mem_range⟩)
  have hmid_disj : Disjoint (range p₁_mid) (range p₂_mid) := by
    rw [disjoint_left]; intro z h1 h2
    have hEq : z = v := hsp₁₂_inter.subset ⟨hp₁mid_sub h1, hp₂mid_sub h2⟩
    rw [hp₁mid_r] at h1; rcases h1 with ⟨t, ⟨ht1, -⟩, rfl⟩
    exact hm₁_pos.not_ge (hγ₁ (hEq.trans γ₁.source.symm) ▸ ht1)
  have houter_inj : Injective outerArc := by
    have h2 : Injective (arc.trans p₂_mid.symm) :=
      injective_trans_of_inter_eq_singleton harc ((Path.injective_symm_iff _).mpr hp₂mid_inj)
        (by rw [Path.symm_range]; exact harc_p₂mid_inter)
    refine injective_trans_of_inter_eq_singleton hp₁mid_inj h2 ?_
    rw [Path.trans_range, Path.symm_range, inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp hmid_disj, union_empty]
    exact Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hsp₁_arc.subset ⟨hp₁mid_sub h1, h2⟩)
      (singleton_subset_iff.mpr ⟨p₁_mid.target_mem_range, arc.source_mem_range⟩)
  have hco_union : range cornerArc ∪ range outerArc = S_sec := by
    rw [hcorner_r, houter_r]
    have hu₁_eq : range p₁_in ∪ range p₁_mid = range (γ₁.subpath 0 u₁) := by
      rw [hp₁in_r, hp₁mid_r, Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₁ from u₁.2.1),
        ← image_union, Icc_union_Icc_eq_Icc (show (0 : I) ≤ m₁ from m₁.2.1) hm₁_lt.le]
    have hu₂_eq : range p₂_in ∪ range p₂_mid = range (γ₂.subpath 0 u₂) := by
      rw [hp₂in_r, hp₂mid_r, Path.range_subpath, Set.uIcc_of_le (show (0 : I) ≤ u₂ from u₂.2.1),
        ← image_union, Icc_union_Icc_eq_Icc (show (0 : I) ≤ m₂ from m₂.2.1) hm₂_lt.le]
    dsimp only [S_sec]; rw [← hu₁_eq, ← hu₂_eq]; ext z; simp only [mem_union]; tauto
  have hco_inter : range cornerArc ∩ range outerArc = {a, b} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨cornerArc.source_mem_range, outerArc.source_mem_range⟩
      · exact ⟨cornerArc.target_mem_range, outerArc.target_mem_range⟩)
    rw [hcorner_r, houter_r]
    rintro z ⟨h1 | h1, h2 | h2 | h2⟩
    · rw [hp₁in_r] at h1; rw [hp₁mid_r] at h2
      rcases h1 with ⟨t₁, ⟨-, hle⟩, rfl⟩; rcases h2 with ⟨t₂, ⟨hge, -⟩, hEq⟩
      have ht : t₁ = m₁ := le_antisymm hle (hγ₁ hEq ▸ hge)
      exact Or.inl (ht ▸ rfl)
    · exfalso
      have hEq : z = γ₁ u₁ := hsp₁_arc.subset ⟨hp₁in_sub h1, h2⟩
      rw [hp₁in_r] at h1; rcases h1 with ⟨t, ⟨-, hle⟩, rfl⟩
      exact hm₁_lt.not_ge (hγ₁ hEq ▸ hle)
    · exfalso
      have hEq : z = v := hsp₁₂_inter.subset ⟨hp₁in_sub h1, hp₂mid_sub h2⟩
      rw [hp₂mid_r] at h2; rcases h2 with ⟨t, ⟨hge, -⟩, rfl⟩
      exact hm₂_pos.not_ge (hγ₂ (hEq.trans γ₂.source.symm) ▸ hge)
    · exfalso
      have hEq : z = v := hsp₁₂_inter.subset ⟨hp₁mid_sub h2, hp₂in_sub h1⟩
      rw [hp₁mid_r] at h2; rcases h2 with ⟨t, ⟨hge, -⟩, rfl⟩
      exact hm₁_pos.not_ge (hγ₁ (hEq.trans γ₁.source.symm) ▸ hge)
    · exfalso
      have hEq : z = γ₂ u₂ := hsp₂_arc.subset ⟨hp₂in_sub h1, h2⟩
      rw [hp₂in_r] at h1; rcases h1 with ⟨t, ⟨-, hle⟩, rfl⟩
      exact hm₂_lt.not_ge (hγ₂ hEq ▸ hle)
    · rw [hp₂in_r] at h1; rw [hp₂mid_r] at h2
      rcases h1 with ⟨t₁, ⟨-, hle⟩, rfl⟩; rcases h2 with ⟨t₂, ⟨hge, -⟩, hEq⟩
      have ht : t₁ = m₂ := le_antisymm hle (hγ₂ hEq ▸ hge)
      exact Or.inr (ht ▸ rfl)
  have htriad : TauCeti.IsThetaTriad cornerArc β outerArc :=
    TauCeti.isThetaTriad_iff.mpr ⟨hcorner_inj, hβ_inj, houter_inj,
      Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hβ_disj_S.subset ⟨h2, hco_union ▸ Or.inl h1⟩)
        (by rintro z (rfl | rfl)
            · exact ⟨cornerArc.source_mem_range, β.source_mem_range⟩
            · exact ⟨cornerArc.target_mem_range, β.target_mem_range⟩),
      Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hβ_disj_S.subset ⟨h1, hco_union ▸ Or.inr h2⟩)
        (by rintro z (rfl | rfl)
            · exact ⟨β.source_mem_range, outerArc.source_mem_range⟩
            · exact ⟨β.target_mem_range, outerArc.target_mem_range⟩),
      hco_inter⟩
  have hjord_eq : ∀ s : Set ℂ, TauCeti.jordanInside s = TauCeti.filledHull s \ s :=
    fun s ↦ by ext z; exact TauCeti.mem_jordanInside_iff
  have hcross : β '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range cornerArc ∪ range outerArc) \
        (range cornerArc ∪ range outerArc) := by
    rw [hco_union, ← hjord_eq]; exact hβ_in
  let J_c : Set ℂ := range cornerArc ∪ range β
  let J_o : Set ℂ := range outerArc ∪ range β
  have hJc : TauCeti.IsJordanCurve J_c := htriad.isJordanCurve_union_left
  have hJo : TauCeti.IsJordanCurve J_o := htriad.symm₂₃.isJordanCurve_union_mid
  have hdisj_co : Disjoint (TauCeti.jordanInside J_c) (TauCeti.jordanInside J_o) := by
    simpa only [← hjord_eq, J_c, J_o] using htriad.disjoint_inside_of_crosscut hcross
  have hsplit_co : TauCeti.jordanInside S_sec \ range β =
      TauCeti.jordanInside J_c ∪ TauCeti.jordanInside J_o := by
    have h := htriad.inside_sdiff_range_eq_union_of_crosscut hcross
    rw [hco_union] at h; simpa only [← hjord_eq, J_c, J_o] using h
  have hfill_union :
      TauCeti.filledHull S_sec = TauCeti.filledHull J_c ∪ TauCeti.filledHull J_o := by
    have h := htriad.filledHull_eq_union_of_crosscut hcross
    rw [hco_union] at h; exact h
  have hUc_sub_S : TauCeti.jordanInside J_c ⊆ TauCeti.jordanInside S_sec :=
    fun z hz ↦ (hsplit_co.symm.subset (Or.inl hz)).1
  have hUo_sub_S : TauCeti.jordanInside J_o ⊆ TauCeti.jordanInside S_sec :=
    fun z hz ↦ (hsplit_co.symm.subset (Or.inr hz)).1
  have hfill_inter : TauCeti.filledHull J_c ∩ TauCeti.filledHull J_o = range β := by
    refine Subset.antisymm ?_ (subset_inter
      (fun z hz ↦ TauCeti.subset_filledHull (Or.inr hz))
      (fun z hz ↦ TauCeti.subset_filledHull (Or.inr hz)))
    rintro z ⟨hz1, hz2⟩
    by_contra hnotβ
    by_cases h1 : z ∈ J_c
    · have hc : z ∈ range cornerArc := h1.resolve_right hnotβ
      by_cases h2 : z ∈ J_o
      · have ho : z ∈ range outerArc := h2.resolve_right hnotβ
        rcases hco_inter.subset ⟨hc, ho⟩ with rfl | rfl
        · exact hnotβ β.source_mem_range
        · exact hnotβ β.target_mem_range
      · exact (TauCeti.mem_jordanInside_iff.mp
          (hUo_sub_S (TauCeti.mem_jordanInside_iff.mpr ⟨hz2, h2⟩))).2
          (hco_union.subset (Or.inl hc))
    · by_cases h2 : z ∈ J_o
      · have ho : z ∈ range outerArc := h2.resolve_right hnotβ
        exact (TauCeti.mem_jordanInside_iff.mp
          (hUc_sub_S (TauCeti.mem_jordanInside_iff.mpr ⟨hz1, h1⟩))).2
          (hco_union.subset (Or.inr ho))
      · exact disjoint_left.mp hdisj_co
          (TauCeti.mem_jordanInside_iff.mpr ⟨hz1, h1⟩)
          (TauCeti.mem_jordanInside_iff.mpr ⟨hz2, h2⟩)
  -- Check `D.region ∩ filledHull J_c = jordanInside J_c ∪ (β '' Ioo 0 1)`.
  have hcorner_sub_loc : range cornerArc ⊆ D.graph.locus := by
    rw [hcorner_r]; rintro z (h1 | h2)
    · rw [hp₁in_r] at h1; rcases h1 with ⟨t, -, rfl⟩
      exact D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range γ₁, he₁_mem, mem_range_self t⟩
    · rw [hp₂in_r] at h2; rcases h2 with ⟨t, -, rfl⟩
      exact D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range γ₂, he₂_mem, mem_range_self t⟩
  have hD_inter_fillc : D.region ∩ TauCeti.filledHull J_c =
      TauCeti.jordanInside J_c ∪ β '' Ioo (0 : I) 1 := by
    ext z; constructor
    · rintro ⟨hzD, hzf⟩
      by_cases hzJ : z ∈ J_c
      · rcases hzJ with hca | ⟨t, rfl⟩
        · exact (disjoint_left.mp D.disjoint_region_locus hzD (hcorner_sub_loc hca)).elim
        · by_cases ht0 : t = 0
          · subst ht0; rw [β.source] at hzD
            exact (disjoint_left.mp D.disjoint_region_locus hzD
              (hcorner_sub_loc cornerArc.source_mem_range)).elim
          · by_cases ht1 : t = 1
            · subst ht1; rw [β.target] at hzD
              exact (disjoint_left.mp D.disjoint_region_locus hzD
                (hcorner_sub_loc cornerArc.target_mem_range)).elim
            · exact Or.inr ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
                lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
      · exact Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hzJ⟩)
    · rintro (hzU | hzβ)
      · exact ⟨hS_in (hUc_sub_S hzU), TauCeti.jordanInside_subset_filledHull J_c hzU⟩
      · exact ⟨hS_in (hβ_in hzβ), TauCeti.subset_filledHull (Or.inr (image_subset_range _ _ hzβ))⟩
  -- Build the single-cell corner `PlanarDomain D_c` and its `PlanarDiskDecomp`.
  have hβ_not_v : v ∉ range β := fun h ↦ by
    rcases hβ_disj_S.subset ⟨h, hco_union ▸ Or.inl (hcorner_r ▸ Or.inl p₁_in.source_mem_range)⟩
      with hEq | hEq
    · exact ha_notV (hEq ▸ hv)
    · exact hb_notV (hEq ▸ hv)
  have hv_ne_a : v ≠ a := fun h ↦ ha_notV (h ▸ hv)
  have hv_ne_b : v ≠ b := fun h ↦ hb_notV (h ▸ hv)
  have hVc_p₁ : range p₁_in ∩ ({v, a, b} : Set ℂ) = {v, a} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl); · exact ⟨p₁_in.source_mem_range, Or.inl rfl⟩
      · exact ⟨p₁_in.target_mem_range, Or.inr (Or.inl rfl)⟩)
    rintro z ⟨hz, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; have hEq : b = v := h12_in_inter.subset ⟨hz, p₂_in.target_mem_range⟩
      exact hv_ne_b hEq.symm
  have hVc_p₂ : range p₂_in ∩ ({v, a, b} : Set ℂ) = {v, b} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl); · exact ⟨p₂_in.source_mem_range, Or.inl rfl⟩
      · exact ⟨p₂_in.target_mem_range, Or.inr (Or.inr rfl)⟩)
    rintro z ⟨hz, rfl | rfl | rfl⟩
    · exact Or.inl rfl
    · exfalso; have hEq : a = v := h12_in_inter.subset ⟨p₁_in.target_mem_range, hz⟩
      exact hv_ne_a hEq.symm
    · exact Or.inr rfl
  have hVc_β : range β ∩ ({v, a, b} : Set ℂ) = {a, b} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl); · exact ⟨β.source_mem_range, Or.inr (Or.inl rfl)⟩
      · exact ⟨β.target_mem_range, Or.inr (Or.inr rfl)⟩)
    rintro z ⟨hz, rfl | rfl | rfl⟩
    · exact (hβ_not_v hz).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hβ_inter_p₁ : range β ∩ range p₁_in = {a} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨β.source_mem_range, p₁_in.target_mem_range⟩)
    rintro z ⟨h1, h2⟩
    rcases hβ_disj_S.subset ⟨h1, Or.inl (Or.inl (hp₁in_sub h2))⟩ with rfl | rfl
    · rfl
    · exfalso; exact hv_ne_b (h12_in_inter.subset ⟨h2, p₂_in.target_mem_range⟩).symm
  have hβ_inter_p₂ : range β ∩ range p₂_in = {b} := by
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨β.target_mem_range, p₂_in.target_mem_range⟩)
    rintro z ⟨h1, h2⟩
    rcases hβ_disj_S.subset ⟨h1, Or.inr (hp₂in_sub h2)⟩ with rfl | rfl
    · exfalso; exact hv_ne_a (h12_in_inter.subset ⟨p₁_in.target_mem_range, h2⟩).symm
    · rfl
  let G_c : PlanarGraph :=
    { verts := {v, a, b}
      edges := {range p₁_in, range p₂_in, range β}
      edge_arc := fun e he ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl
        · exact ⟨v, by simp, a, by simp, hv_ne_a, p₁_in, hp₁in_inj, rfl, by simpa using hVc_p₁⟩
        · exact ⟨v, by simp, b, by simp, hv_ne_b, p₂_in, hp₂in_inj, rfl, by simpa using hVc_p₂⟩
        · exact ⟨a, by simp, b, by simp, hab, β, hβ_inj, rfl, by simpa using hVc_β⟩
      edge_disj := fun e₁ he₁ e₂ he₂ hne ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he₁ he₂
        have hs : ∀ s : Set ℂ, s ⊆ ({v, a, b} : Set ℂ) → s ⊆ (({v, a, b} : Finset ℂ) : Set ℂ) :=
          fun _ h ↦ by simpa using h
        have h12 : range p₁_in ∩ range p₂_in ⊆ ({v, a, b} : Set ℂ) :=
          h12_in_inter.subset.trans (by rintro z rfl; exact Or.inl rfl)
        have hβ1 : range β ∩ range p₁_in ⊆ ({v, a, b} : Set ℂ) :=
          hβ_inter_p₁.subset.trans (by rintro z rfl; exact Or.inr (Or.inl rfl))
        have hβ2 : range β ∩ range p₂_in ⊆ ({v, a, b} : Set ℂ) :=
          hβ_inter_p₂.subset.trans (by rintro z rfl; exact Or.inr (Or.inr rfl))
        rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl
        · exact (hne rfl).elim
        · exact hs _ h12
        · exact hs _ (inter_comm _ _ ▸ hβ1)
        · exact hs _ (inter_comm _ _ ▸ h12)
        · exact (hne rfl).elim
        · exact hs _ (inter_comm _ _ ▸ hβ2)
        · exact hs _ hβ1
        · exact hs _ hβ2
        · exact (hne rfl).elim
      vert_mem_edge := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact ⟨range p₁_in, by simp, p₁_in.source_mem_range⟩
        · exact ⟨range p₁_in, by simp, p₁_in.target_mem_range⟩
        · exact ⟨range p₂_in, by simp, p₂_in.target_mem_range⟩ }
  have hGc_loc : G_c.locus = J_c := by
    rw [G_c.locus_def]; simp only [G_c, J_c, hcorner_r, Finset.mem_insert, Finset.mem_singleton]
    ext z; simp only [mem_iUnion, mem_union, exists_prop]; constructor
    · rintro ⟨e, rfl | rfl | rfl, hz⟩
      · exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr hz)
      · exact Or.inr hz
    · rintro ((hz | hz) | hz)
      · exact ⟨range p₁_in, Or.inl rfl, hz⟩
      · exact ⟨range p₂_in, Or.inr (Or.inl rfl), hz⟩
      · exact ⟨range β, Or.inr (Or.inr rfl), hz⟩
  let D_c : PlanarDomain :=
    { region := TauCeti.jordanInside J_c
      graph := G_c
      isOpen_region := hJc.isOpen_jordanInside
      isBounded_region := hJc.isBounded_jordanInside
      isConnected_region := hJc.isConnected_jordanInside
      frontier_eq := by rw [hJc.frontier_jordanInside, hGc_loc]
      one_sided := fun e he x ⟨hxe, _⟩ hxint ↦ by
        obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
        have hsub : ball x δ ⊆ TauCeti.jordanInside J_c ∪ e := hb.trans interior_subset
        have he_sub : e ⊆ J_c :=
          hGc_loc ▸ fun z hz ↦ G_c.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩
        obtain ⟨w, hwb, hwout⟩ := mem_closure_iff.mp
          (hJc.frontier_jordanOutside.symm.subset (he_sub hxe)).1
          (ball x δ) isOpen_ball (mem_ball_self hδ)
        rcases hsub hwb with hwin | hwe
        · exact TauCeti.mem_jordanOutside_iff.mp hwout
            (TauCeti.jordanInside_subset_filledHull J_c hwin)
        · exact TauCeti.mem_jordanOutside_iff.mp hwout (TauCeti.subset_filledHull (he_sub hwe)) }
  obtain ⟨Δ_c⟩ := exists_single_cell_decomp D_c hJc rfl hGc_loc
    ⟨v, by simp [D_c, G_c], a, by simp [D_c, G_c], hv_ne_a,
      Or.inl (hcorner_r ▸ Or.inl p₁_in.source_mem_range), Or.inr β.source_mem_range⟩
  -- Build the chopped graph `G'` and domain `D'` with `region := D.region \ filledHull J_c`.
  have hβ_not_loc_int : ∀ t ∈ Ioo (0 : I) 1, β t ∉ D.graph.locus := fun t ht hloc ↦
    disjoint_left.mp D.disjoint_region_locus (hS_in (hβ_in ⟨t, ht, rfl⟩)) hloc
  have hβ_disj_V : Disjoint (range β) (D.graph.verts : Set ℂ) := by
    rw [disjoint_left]; rintro z ⟨t, rfl⟩ hzV
    by_cases ht0 : t = 0
    · subst ht0; rw [β.source] at hzV; exact ha_notV hzV
    · by_cases ht1 : t = 1
      · subst ht1; rw [β.target] at hzV; exact hb_notV hzV
      · exact hβ_not_loc_int t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩ (D.graph.verts_subset_locus hzV)
  have hβ_inter_loc : range β ∩ D.graph.locus = {a, b} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨β.source_mem_range, D.graph.locus_def.symm ▸
          mem_iUnion₂.mpr ⟨range γ₁, he₁_mem, mem_range_self m₁⟩⟩
      · exact ⟨β.target_mem_range, D.graph.locus_def.symm ▸
          mem_iUnion₂.mpr ⟨range γ₂, he₂_mem, mem_range_self m₂⟩⟩)
    rintro z ⟨⟨t, rfl⟩, hzloc⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ β.source)
    · by_cases ht1 : t = 1
      · exact Or.inr (ht1 ▸ β.target)
      · exact (hβ_not_loc_int t ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩ hzloc).elim
  have hp₁out_sub : range p₁_out ⊆ range γ₁ := by
    rw [hp₁out_r]; rintro _ ⟨t, -, rfl⟩; exact mem_range_self t
  have hp₂out_sub : range p₂_out ⊆ range γ₂ := by
    rw [hp₂out_r]; rintro _ ⟨t, -, rfl⟩; exact mem_range_self t
  have hp₁out_not_v : v ∉ range p₁_out := fun h ↦ by
    rw [hp₁out_r] at h; rcases h with ⟨t, ⟨ht, -⟩, hEq⟩
    exact hm₁_pos.not_ge (hγ₁ (hEq.trans γ₁.source.symm) ▸ ht)
  have hp₂out_not_v : v ∉ range p₂_out := fun h ↦ by
    rw [hp₂out_r] at h; rcases h with ⟨t, ⟨ht, -⟩, hEq⟩
    exact hm₂_pos.not_ge (hγ₂ (hEq.trans γ₂.source.symm) ▸ ht)
  have ha_not_e₂ : a ∉ range γ₂ := fun h ↦
    ha_notV (D.graph.edge_disj _ he₁_mem _ he₂_mem he₁₂_ne ⟨mem_range_self m₁, h⟩)
  have hb_not_e₁ : b ∉ range γ₁ := fun h ↦
    hb_notV (D.graph.edge_disj _ he₁_mem _ he₂_mem he₁₂_ne ⟨h, mem_range_self m₂⟩)
  have hnot_ab_other : ∀ e ∈ D.graph.edges, e ≠ range γ₁ → e ≠ range γ₂ → a ∉ e ∧ b ∉ e := by
    intro e he h1 h2; constructor
    · intro hae; exact ha_notV (D.graph.edge_disj _ he _ he₁_mem h1 ⟨hae, mem_range_self m₁⟩)
    · intro hbe; exact hb_notV (D.graph.edge_disj _ he _ he₂_mem h2 ⟨hbe, mem_range_self m₂⟩)
  let V' : Finset ℂ := D.graph.verts ∪ {a, b}
  let E_old : Finset (Set ℂ) := (D.graph.edges.erase (range γ₁)).erase (range γ₂)
  let E' : Finset (Set ℂ) := E_old ∪ {range p₁_out, range p₂_out, range β}
  have hV'_coe : (V' : Set ℂ) = (D.graph.verts : Set ℂ) ∪ {a, b} := by simp [V']
  have hp₁out_V' : range p₁_out ∩ (V' : Set ℂ) = {a, dst₁} := by
    rw [hV'_coe]; refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨p₁_out.source_mem_range, Or.inr (Or.inl rfl)⟩
      · exact ⟨p₁_out.target_mem_range, Or.inl hdst₁_V⟩)
    rintro z ⟨hz, hzV | rfl | rfl⟩
    · rcases hγ₁_V.subset ⟨hp₁out_sub hz, hzV⟩ with rfl | rfl
      · exact (hp₁out_not_v hz).elim
      · exact Or.inr rfl
    · exact Or.inl rfl
    · exact (hb_not_e₁ (hp₁out_sub hz)).elim
  have hp₂out_V' : range p₂_out ∩ (V' : Set ℂ) = {b, dst₂} := by
    rw [hV'_coe]; refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨p₂_out.source_mem_range, Or.inr (Or.inr rfl)⟩
      · exact ⟨p₂_out.target_mem_range, Or.inl hdst₂_V⟩)
    rintro z ⟨hz, hzV | rfl | rfl⟩
    · rcases hγ₂_V.subset ⟨hp₂out_sub hz, hzV⟩ with rfl | rfl
      · exact (hp₂out_not_v hz).elim
      · exact Or.inr rfl
    · exact (ha_not_e₂ (hp₂out_sub hz)).elim
    · exact Or.inl rfl
  have hβ_V' : range β ∩ (V' : Set ℂ) = {a, b} := by
    rw [hV'_coe]; refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨β.source_mem_range, Or.inr (Or.inl rfl)⟩
      · exact ⟨β.target_mem_range, Or.inr (Or.inr rfl)⟩)
    rintro z ⟨hz, hzV | rfl | rfl⟩
    · exact (disjoint_left.mp hβ_disj_V hz hzV).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hV_other_edge : ∀ w ∈ D.graph.verts, ∃ e ∈ E', w ∈ e := by
    intro w hw
    by_cases hwv : w = v
    · subst w
      have hne_rem : (((D.graph.incident v).erase (range γ₁)).erase (range γ₂)).Nonempty := by
        rw [← Finset.card_pos]
        have hc0 : 2 < (D.graph.incident v).card := by rw [← D.graph.degree_def v]; omega
        have hc1 := Finset.card_erase_add_one
          (D.graph.mem_incident_iff.mpr ⟨he₁_mem, γ₁.source_mem_range⟩)
        have hc2 := Finset.card_erase_add_one (Finset.mem_erase.mpr
          ⟨he₁₂_ne.symm, D.graph.mem_incident_iff.mpr ⟨he₂_mem, γ₂.source_mem_range⟩⟩)
        omega
      obtain ⟨e, he⟩ := hne_rem
      have ⟨hne2, he1⟩ := Finset.mem_erase.mp he
      have ⟨hne1, heinc⟩ := Finset.mem_erase.mp he1
      have ⟨heE, hve⟩ := D.graph.mem_incident_iff.mp heinc
      exact ⟨e, Finset.mem_union_left _
        (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, heE⟩⟩), hve⟩
    · obtain ⟨e, heE, hwe⟩ := D.graph.vert_mem_edge w hw
      by_cases h1 : e = range γ₁
      · rw [h1] at hwe
        have hwdst : w = dst₁ := (hγ₁_V.subset ⟨hwe, hw⟩).resolve_left hwv
        exact ⟨range p₁_out, Finset.mem_union_right _ (by simp), hwdst ▸ p₁_out.target_mem_range⟩
      · by_cases h2 : e = range γ₂
        · rw [h2] at hwe
          have hwdst : w = dst₂ := (hγ₂_V.subset ⟨hwe, hw⟩).resolve_left hwv
          exact ⟨range p₂_out, Finset.mem_union_right _ (by simp), hwdst ▸ p₂_out.target_mem_range⟩
        · exact ⟨e, Finset.mem_union_left _
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, heE⟩⟩), hwe⟩
  let G' : PlanarGraph :=
    { verts := V'
      edges := E'
      edge_arc := fun e he ↦ by
        rcases Finset.mem_union.mp he with heO | heN
        · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
          have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
          obtain ⟨x, hxV, y, hyV, hxy, γ, hγ, hrange, hinter⟩ := D.graph.edge_arc e heE
          refine ⟨x, Finset.mem_union_left _ hxV, y, Finset.mem_union_left _ hyV,
            hxy, γ, hγ, hrange, ?_⟩
          rw [hV'_coe, inter_union_distrib_left, hinter]
          have ⟨ha', hb'⟩ := hnot_ab_other e heE hne1 hne2
          have hdisj_ab : e ∩ ({a, b} : Set ℂ) = ∅ := by
            ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false,
              iff_false, not_and]; rintro hze (rfl | rfl); exacts [ha' hze, hb' hze]
          rw [hdisj_ab, union_empty]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
          rcases heN with rfl | rfl | rfl
          · exact ⟨a, Finset.mem_union_right _ (by simp), dst₁, Finset.mem_union_left _ hdst₁_V,
              fun h ↦ ha_notV (h ▸ hdst₁_V), p₁_out, hp₁out_inj, rfl, hp₁out_V'⟩
          · exact ⟨b, Finset.mem_union_right _ (by simp), dst₂, Finset.mem_union_left _ hdst₂_V,
              fun h ↦ hb_notV (h ▸ hdst₂_V), p₂_out, hp₂out_inj, rfl, hp₂out_V'⟩
          · exact ⟨a, Finset.mem_union_right _ (by simp), b, Finset.mem_union_right _ (by simp),
              hab, β, hβ_inj, rfl, hβ_V'⟩
      edge_disj := fun e₁ he₁ e₂ he₂ hne ↦ by
        have hVsub : (D.graph.verts : Set ℂ) ⊆ (V' : Set ℂ) := by
          rw [hV'_coe]; exact subset_union_left
        have hEold_sub : ∀ e ∈ E_old, e ∈ D.graph.edges ∧ e ≠ range γ₁ ∧ e ≠ range γ₂ := fun e he ↦
          let ⟨h2, h1'⟩ := Finset.mem_erase.mp he
          let ⟨h1, hE⟩ := Finset.mem_erase.mp h1'
          ⟨hE, h1, h2⟩
        have hβ_inter_any : ∀ e, e ⊆ D.graph.locus → range β ∩ e ⊆ (V' : Set ℂ) :=
          fun e he z ⟨h1, h2⟩ ↦ hV'_coe.symm.subset (Or.inr (hβ_inter_loc.subset ⟨h1, he h2⟩))
        have hloc_of : ∀ e ∈ D.graph.edges, e ⊆ D.graph.locus := fun e he z hz ↦
          D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩
        rcases Finset.mem_union.mp he₁ with h1 | h1 <;> rcases Finset.mem_union.mp he₂ with h2 | h2
        · exact (D.graph.edge_disj e₁ (hEold_sub e₁ h1).1 e₂ (hEold_sub e₂ h2).1 hne).trans hVsub
        · obtain ⟨h1E, h1n1, h1n2⟩ := hEold_sub e₁ h1
          simp only [Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl
          · exact (inter_subset_inter_right _ hp₁out_sub).trans
              ((D.graph.edge_disj e₁ h1E _ he₁_mem h1n1).trans hVsub)
          · exact (inter_subset_inter_right _ hp₂out_sub).trans
              ((D.graph.edge_disj e₁ h1E _ he₂_mem h1n2).trans hVsub)
          · rw [inter_comm]; exact hβ_inter_any e₁ (hloc_of e₁ h1E)
        · obtain ⟨h2E, h2n1, h2n2⟩ := hEold_sub e₂ h2
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with rfl | rfl | rfl
          · exact (inter_subset_inter_left _ hp₁out_sub).trans
              ((D.graph.edge_disj _ he₁_mem e₂ h2E h2n1.symm).trans hVsub)
          · exact (inter_subset_inter_left _ hp₂out_sub).trans
              ((D.graph.edge_disj _ he₂_mem e₂ h2E h2n2.symm).trans hVsub)
          · exact hβ_inter_any e₂ (hloc_of e₂ h2E)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
          rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact (inter_subset_inter hp₁out_sub hp₂out_sub).trans
              ((D.graph.edge_disj _ he₁_mem _ he₂_mem he₁₂_ne).trans hVsub)
          · rw [inter_comm]; exact hβ_inter_any _ (hp₁out_sub.trans (hloc_of _ he₁_mem))
          · exact (inter_subset_inter hp₂out_sub hp₁out_sub).trans
              ((D.graph.edge_disj _ he₂_mem _ he₁_mem he₁₂_ne.symm).trans hVsub)
          · exact (hne rfl).elim
          · rw [inter_comm]; exact hβ_inter_any _ (hp₂out_sub.trans (hloc_of _ he₂_mem))
          · exact hβ_inter_any _ (hp₁out_sub.trans (hloc_of _ he₁_mem))
          · exact hβ_inter_any _ (hp₂out_sub.trans (hloc_of _ he₂_mem))
          · exact (hne rfl).elim
      vert_mem_edge := fun w hw ↦ by
        rcases Finset.mem_union.mp hw with hwV | hwab
        · exact hV_other_edge w hwV
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hwab
          rcases hwab with rfl | rfl
          · exact ⟨range β, Finset.mem_union_right _ (by simp), β.source_mem_range⟩
          · exact ⟨range β, Finset.mem_union_right _ (by simp), β.target_mem_range⟩ }
  -- Prove `W := D.region \ filledHull J_c` is connected!
  let W : Set ℂ := D.region \ TauCeti.filledHull J_c
  have hUo_sub_W : TauCeti.jordanInside J_o ⊆ W := fun z hz ↦
    ⟨hS_in (hUo_sub_S hz), fun hfc ↦ by
      have hβz : z ∈ range β :=
        hfill_inter.subset ⟨hfc, TauCeti.jordanInside_subset_filledHull _ hz⟩
      exact (TauCeti.mem_jordanInside_iff.mp hz).2 (Or.inr hβz)⟩
  have hW_conn : IsConnected W := by
    have hW_step : ∀ U₁ U₂, IsOpen U₁ → IsOpen U₂ → W ⊆ U₁ ∪ U₂ →
        (W ∩ U₁).Nonempty → (W ∩ U₂).Nonempty → TauCeti.jordanInside J_o ⊆ U₁ →
        (W ∩ (U₁ ∩ U₂)).Nonempty := by
      intro U₁ U₂ hU₁ hU₂ hcov ⟨y₁, hy₁W, hy₁U₁⟩ ⟨y₂, hy₂W, hy₂U₂⟩ hsub₁
      let O₁ := U₁ ∪ TauCeti.jordanInside S_sec
      let O₂ := U₂ \ TauCeti.filledHull J_c
      have hD_cov : D.region ⊆ O₁ ∪ O₂ := fun z hzD ↦ by
        by_cases hzf : z ∈ TauCeti.filledHull J_c
        · rcases hD_inter_fillc.subset ⟨hzD, hzf⟩ with hzU | hzβ
          · exact Or.inl (Or.inr (hUc_sub_S hzU))
          · exact Or.inl (Or.inr (hβ_in hzβ))
        · rcases hcov ⟨hzD, hzf⟩ with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr ⟨h2, hzf⟩
      obtain ⟨w, hwD, hwO₁, hwU₂, hwnotfc⟩ := D.isConnected_region.isPreconnected O₁ O₂
        (hU₁.union hS_sec.isOpen_jordanInside) (hU₂.sdiff hJc.isCompact_filledHull.isClosed)
        hD_cov ⟨y₁, hy₁W.1, Or.inl hy₁U₁⟩ ⟨y₂, hy₂W.1, hy₂U₂, hy₂W.2⟩
      rcases hwO₁ with hwU₁ | hwS
      · exact ⟨w, ⟨hwD, hwnotfc⟩, hwU₁, hwU₂⟩
      · have hwUo : w ∈ TauCeti.jordanInside J_o := by
          have hnotβ : w ∉ range β := fun h ↦ hwnotfc (TauCeti.subset_filledHull (Or.inr h))
          rcases hsplit_co.subset ⟨hwS, hnotβ⟩ with h1 | h2
          · exact (hwnotfc (TauCeti.jordanInside_subset_filledHull J_c h1)).elim
          · exact h2
        exact ⟨w, ⟨hwD, hwnotfc⟩, hsub₁ hwUo, hwU₂⟩
    refine ⟨hJo.isConnected_jordanInside.nonempty.mono hUo_sub_W, ?_⟩
    intro V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂
    by_cases hmeet : (TauCeti.jordanInside J_o ∩ (V₁ ∩ V₂)).Nonempty
    · obtain ⟨w, hwUo, hw1, hw2⟩ := hmeet; exact ⟨w, hUo_sub_W hwUo, hw1, hw2⟩
    · have hUo_side : TauCeti.jordanInside J_o ⊆ V₁ ∨ TauCeti.jordanInside J_o ⊆ V₂ := by
        by_contra hnot; push Not at hnot
        obtain ⟨z₁, hz₁, hz₁n⟩ := not_subset.mp hnot.1
        obtain ⟨z₂, hz₂, hz₂n⟩ := not_subset.mp hnot.2
        obtain ⟨w, hwUo, hw1, hw2⟩ := hJo.isConnected_jordanInside.isPreconnected V₁ V₂ hV₁ hV₂
          (hUo_sub_W.trans hcov)
          ⟨z₂, hz₂, (hcov (hUo_sub_W hz₂)).resolve_right hz₂n⟩
          ⟨z₁, hz₁, (hcov (hUo_sub_W hz₁)).resolve_left hz₁n⟩
        exact hmeet ⟨w, hwUo, hw1, hw2⟩
      rcases hUo_side with hsub₁ | hsub₂
      · exact hW_step V₁ V₂ hV₁ hV₂ hcov hne₁ hne₂ hsub₁
      · obtain ⟨w, hw, h2, h1⟩ :=
          hW_step V₂ V₁ hV₂ hV₁ (by simpa [union_comm] using hcov) hne₂ hne₁ hsub₂
        exact ⟨w, hw, h1, h2⟩
  -- Compute `closure W`, `G'.locus`, `frontier W = G'.locus`, and `closure W ∩ filledHull J_c`.
  have hnot_clW_open : ∀ {N : Set ℂ} {z : ℂ}, IsOpen N → z ∈ N →
      N ∩ D.region ⊆ TauCeti.jordanInside S_sec → z ∉ TauCeti.filledHull J_o → z ∉ closure W := by
    intro N z hN hzN hNreg hnotJo hzcl
    obtain ⟨w, ⟨hwN, hwnotJo⟩, hwD, hwnotJc⟩ := mem_closure_iff.mp hzcl
      (N \ TauCeti.filledHull J_o) (hN.sdiff hJo.isCompact_filledHull.isClosed) ⟨hzN, hnotJo⟩
    rcases hfill_union.subset (TauCeti.jordanInside_subset_filledHull S_sec (hNreg ⟨hwN, hwD⟩))
      with h1 | h2
    · exact hwnotJc h1
    · exact hwnotJo h2
  have hclW : closure W = closure D.region \
      (TauCeti.jordanInside J_c ∪ (γ₁ '' Ioo (0 : I) m₁) ∪ (γ₂ '' Ioo (0 : I) m₂)) := by
    ext z; constructor
    · intro hz
      refine ⟨closure_mono sdiff_subset hz, ?_⟩
      rintro ((hzU | ⟨t, ⟨ht0, htm⟩, rfl⟩) | ⟨t, ⟨ht0, htm⟩, rfl⟩)
      · obtain ⟨w, hwU, -, hwfc⟩ := mem_closure_iff.mp hz _ hJc.isOpen_jordanInside hzU
        exact hwfc (TauCeti.jordanInside_subset_filledHull J_c hwU)
      · refine hnot_clW_open hN₁_open
          (hN₁_sub ⟨t, ⟨ht0, lt_trans htm hm₁_lt⟩, rfl⟩) hN₁_reg ?_ hz
        intro hf
        have hmem_in : γ₁ t ∈ range p₁_in := hp₁in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩
        have hβz : γ₁ t ∈ range β := hfill_inter.subset
          ⟨TauCeti.subset_filledHull (Or.inl (hcorner_r ▸ Or.inl hmem_in)), hf⟩
        exact htm.ne (hγ₁ (hβ_inter_p₁.subset ⟨hβz, hmem_in⟩))
      · refine hnot_clW_open hN₂_open
          (hN₂_sub ⟨t, ⟨ht0, lt_trans htm hm₂_lt⟩, rfl⟩) hN₂_reg ?_ hz
        intro hf
        have hmem_in : γ₂ t ∈ range p₂_in := hp₂in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩
        have hβz : γ₂ t ∈ range β := hfill_inter.subset
          ⟨TauCeti.subset_filledHull (Or.inl (hcorner_r ▸ Or.inr hmem_in)), hf⟩
        exact htm.ne (hγ₂ (hβ_inter_p₂.subset ⟨hβz, hmem_in⟩))
    · rintro ⟨hzcl, hznot⟩
      by_cases hzf : z ∈ TauCeti.filledHull J_c
      · by_cases hzJ : z ∈ J_c
        · rcases hzJ with hca | hzβ
          · rw [hcorner_r] at hca
            rcases hca with h1 | h2
            · rw [hp₁in_r] at h1; rcases h1 with ⟨t, ⟨ht0, htm⟩, rfl⟩
              rcases eq_or_lt_of_le ht0 with rfl | ht0'
              · rw [γ₁.source]
                exact closure_mono (s := D.region \ TauCeti.filledHull S_sec) (t := W)
                  (fun w ⟨hwD, hwnotS⟩ ↦ ⟨hwD, fun hfc ↦ hwnotS (hfill_union ▸ Or.inl hfc)⟩)
                  hv_cl_rem
              · rcases eq_or_lt_of_le htm with rfl | htm'
                · exact closure_mono hUo_sub_W
                    (hJo.frontier_jordanInside.symm.subset (Or.inr β.source_mem_range)).1
                · exact (hznot (Or.inl (Or.inr ⟨t, ⟨ht0', htm'⟩, rfl⟩))).elim
            · rw [hp₂in_r] at h2; rcases h2 with ⟨t, ⟨ht0, htm⟩, rfl⟩
              rcases eq_or_lt_of_le ht0 with rfl | ht0'
              · rw [γ₂.source]
                exact closure_mono (s := D.region \ TauCeti.filledHull S_sec) (t := W)
                  (fun w ⟨hwD, hwnotS⟩ ↦ ⟨hwD, fun hfc ↦ hwnotS (hfill_union ▸ Or.inl hfc)⟩)
                  hv_cl_rem
              · rcases eq_or_lt_of_le htm with rfl | htm'
                · exact closure_mono hUo_sub_W
                    (hJo.frontier_jordanInside.symm.subset (Or.inr β.target_mem_range)).1
                · exact (hznot (Or.inr ⟨t, ⟨ht0', htm'⟩, rfl⟩)).elim
          · exact closure_mono hUo_sub_W
              (hJo.frontier_jordanInside.symm.subset (Or.inr hzβ)).1
        · exact (hznot (Or.inl (Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hzJ⟩)))).elim
      · rw [_root_.mem_closure_iff]; intro V hV hzV
        obtain ⟨w, ⟨hwV, hwnotfc⟩, hwD⟩ := mem_closure_iff.mp hzcl
          (V \ TauCeti.filledHull J_c) (hV.sdiff hJc.isCompact_filledHull.isClosed) ⟨hzV, hzf⟩
        exact ⟨w, hwV, hwD, hwnotfc⟩
  have hG'_loc : G'.locus =
      (D.graph.locus \ ((γ₁ '' Ioo (0 : I) m₁) ∪ (γ₂ '' Ioo (0 : I) m₂))) ∪ range β := by
    have hnot_Ioo : ∀ {e : Set ℂ} {z : ℂ}, e ∈ D.graph.edges → z ∈ e →
        (e ≠ range γ₁ → z ∉ γ₁ '' Ioo (0 : I) m₁) ∧
        (e ≠ range γ₂ → z ∉ γ₂ '' Ioo (0 : I) m₂) := by
      intro e z heE hze; constructor
      · rintro hne ⟨t, ⟨ht0, htm⟩, rfl⟩
        rcases hγ₁_V.subset ⟨mem_range_self t,
          D.graph.edge_disj e heE _ he₁_mem hne ⟨hze, mem_range_self t⟩⟩ with hEq | hEq
        · exact ht0.ne' (hγ₁ (hEq.trans γ₁.source.symm))
        · exact (lt_trans htm hm₁_lt1).ne (hγ₁ (hEq.trans γ₁.target.symm))
      · rintro hne ⟨t, ⟨ht0, htm⟩, rfl⟩
        rcases hγ₂_V.subset ⟨mem_range_self t,
          D.graph.edge_disj e heE _ he₂_mem hne ⟨hze, mem_range_self t⟩⟩ with hEq | hEq
        · exact ht0.ne' (hγ₂ (hEq.trans γ₂.source.symm))
        · exact (lt_trans htm hm₂_lt1).ne (hγ₂ (hEq.trans γ₂.target.symm))
    rw [G'.locus_def]; ext z; constructor
    · intro hz; obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
      rcases Finset.mem_union.mp he with heO | heN
      · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
        have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
        refine Or.inl ⟨D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, heE, hze⟩, ?_⟩
        rintro (h1 | h2)
        · exact (hnot_Ioo heE hze).1 hne1 h1
        · exact (hnot_Ioo heE hze).2 hne2 h2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
        rcases heN with rfl | rfl | rfl
        · refine Or.inl ⟨D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨_, he₁_mem, hp₁out_sub hze⟩, ?_⟩
          rintro (⟨t, ⟨-, htm⟩, rfl⟩ | h2)
          · rw [hp₁out_r] at hze; rcases hze with ⟨s, ⟨hs, -⟩, hEq⟩
            exact htm.not_ge (hγ₁ hEq ▸ hs)
          · exact (hnot_Ioo he₁_mem (hp₁out_sub hze)).2 he₁₂_ne h2
        · refine Or.inl ⟨D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨_, he₂_mem, hp₂out_sub hze⟩, ?_⟩
          rintro (h1 | ⟨t, ⟨-, htm⟩, rfl⟩)
          · exact (hnot_Ioo he₂_mem (hp₂out_sub hze)).1 he₁₂_ne.symm h1
          · rw [hp₂out_r] at hze; rcases hze with ⟨s, ⟨hs, -⟩, hEq⟩
            exact htm.not_ge (hγ₂ hEq ▸ hs)
        · exact Or.inr hze
    · rintro (⟨hzloc, hznot⟩ | hzβ)
      · obtain ⟨e, heE, hze⟩ := mem_iUnion₂.mp (D.graph.locus_def ▸ hzloc)
        by_cases h1 : e = range γ₁
        · rw [h1] at hze; rcases hze with ⟨t, rfl⟩
          by_cases ht0 : t = 0
          · subst ht0; rw [γ₁.source]
            obtain ⟨e', he', hve'⟩ := hV_other_edge v hv
            exact mem_iUnion₂.mpr ⟨e', he', hve'⟩
          · by_cases htm : t < m₁
            · exact (hznot (Or.inl ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), htm⟩, rfl⟩)).elim
            · exact mem_iUnion₂.mpr ⟨range p₁_out, Finset.mem_union_right _ (by simp),
                hp₁out_r ▸ ⟨t, ⟨not_lt.mp htm, t.2.2⟩, rfl⟩⟩
        · by_cases h2 : e = range γ₂
          · rw [h2] at hze; rcases hze with ⟨t, rfl⟩
            by_cases ht0 : t = 0
            · subst ht0; rw [γ₂.source]
              obtain ⟨e', he', hve'⟩ := hV_other_edge v hv
              exact mem_iUnion₂.mpr ⟨e', he', hve'⟩
            · by_cases htm : t < m₂
              · exact (hznot (Or.inr ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), htm⟩, rfl⟩)).elim
              · exact mem_iUnion₂.mpr ⟨range p₂_out, Finset.mem_union_right _ (by simp),
                  hp₂out_r ▸ ⟨t, ⟨not_lt.mp htm, t.2.2⟩, rfl⟩⟩
          · exact mem_iUnion₂.mpr ⟨e, Finset.mem_union_left _
              (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, heE⟩⟩), hze⟩
      · exact mem_iUnion₂.mpr ⟨range β, Finset.mem_union_right _ (by simp), hzβ⟩
  have hW_open : IsOpen W := D.isOpen_region.sdiff hJc.isCompact_filledHull.isClosed
  have hfrW : frontier W = G'.locus := by
    rw [hW_open.frontier_eq, hclW, hG'_loc]
    ext z; constructor
    · rintro ⟨⟨hzcl, hznot⟩, hwnotW⟩
      by_cases hzD : z ∈ D.region
      · have hzf : z ∈ TauCeti.filledHull J_c := by
          by_contra hnf; exact hwnotW ⟨hzD, hnf⟩
        rcases hD_inter_fillc.subset ⟨hzD, hzf⟩ with hzU | hzβ
        · exact (hznot (Or.inl (Or.inl hzU))).elim
        · exact Or.inr (image_subset_range _ _ hzβ)
      · have hzloc : z ∈ D.graph.locus :=
          D.frontier_eq ▸ D.isOpen_region.frontier_eq.symm.subset ⟨hzcl, hzD⟩
        exact Or.inl ⟨hzloc, fun h ↦ h.elim (fun h1 ↦ hznot (Or.inl (Or.inr h1)))
          (fun h2 ↦ hznot (Or.inr h2))⟩
    · rintro (⟨hzloc, hznot⟩ | hzβ)
      · refine ⟨⟨(D.frontier_eq.symm.subset hzloc).1, ?_⟩,
          fun hw ↦ disjoint_left.mp D.disjoint_region_locus hw.1 hzloc⟩
        rintro ((hzU | h1) | h2)
        · exact disjoint_left.mp D.disjoint_region_locus (hS_in (hUc_sub_S hzU)) hzloc
        · exact hznot (Or.inl h1)
        · exact hznot (Or.inr h2)
      · refine ⟨⟨?_, ?_⟩, fun hw ↦ hw.2 (TauCeti.subset_filledHull (Or.inr hzβ))⟩
        · exact closure_mono sdiff_subset (closure_mono hUo_sub_W
            (hJo.frontier_jordanInside.symm.subset (Or.inr hzβ)).1)
        · rintro ((hzU | ⟨t, ⟨ht0, htm⟩, rfl⟩) | ⟨t, ⟨ht0, htm⟩, rfl⟩)
          · exact (TauCeti.mem_jordanInside_iff.mp hzU).2 (Or.inr hzβ)
          · have hEq : γ₁ t = a := hβ_inter_p₁.subset
              ⟨hzβ, hp₁in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩⟩
            exact htm.ne (hγ₁ hEq)
          · have hEq : γ₂ t = b := hβ_inter_p₂.subset
              ⟨hzβ, hp₂in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩⟩
            exact htm.ne (hγ₂ hEq)
  let D' : PlanarDomain :=
    { region := W
      graph := G'
      isOpen_region := hW_open
      isBounded_region := D.isBounded_region.subset sdiff_subset
      isConnected_region := hW_conn
      frontier_eq := hfrW
      one_sided := fun e he x ⟨hxe, hxnotV'⟩ hxint ↦ by
        rcases Finset.mem_union.mp he with heO | heN
        · obtain ⟨-, he1⟩ := Finset.mem_erase.mp heO
          obtain ⟨-, heE⟩ := Finset.mem_erase.mp he1
          have hxnotV : x ∉ (D.graph.verts : Set ℂ) := fun h ↦
            hxnotV' (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
          exact D.one_sided e heE x ⟨hxe, hxnotV⟩
            (interior_mono (union_subset_union_left e sdiff_subset) hxint)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
          rcases heN with rfl | rfl | rfl
          · have hxnotV : x ∉ (D.graph.verts : Set ℂ) := fun h ↦
              hxnotV' (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
            exact D.one_sided _ he₁_mem x ⟨hp₁out_sub hxe, hxnotV⟩
              (interior_mono (union_subset_union sdiff_subset hp₁out_sub) hxint)
          · have hxnotV : x ∉ (D.graph.verts : Set ℂ) := fun h ↦
              hxnotV' (Finset.mem_coe.mpr (Finset.mem_union_left _ h))
            exact D.one_sided _ he₂_mem x ⟨hp₂out_sub hxe, hxnotV⟩
              (interior_mono (union_subset_union sdiff_subset hp₂out_sub) hxint)
          · obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
            have hsub : ball x δ ⊆ W ∪ range β := hb.trans interior_subset
            obtain ⟨w, hwb, hwU⟩ := mem_closure_iff.mp
              (hJc.frontier_jordanInside.symm.subset (Or.inr hxe)).1
              (ball x δ) isOpen_ball (mem_ball_self hδ)
            rcases hsub hwb with ⟨-, hwnotfc⟩ | hwβ
            · exact hwnotfc (TauCeti.jordanInside_subset_filledHull J_c hwU)
            · exact (TauCeti.mem_jordanInside_iff.mp hwU).2 (Or.inr hwβ) }
  -- Compute `G'.excess < D.graph.excess`.
  have hβ_not_E : range β ∉ D.graph.edges := fun h ↦ by
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    exact hβ_not_loc_int mid hmid
      (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨range β, h, mem_range_self mid⟩)
  have hp₁out_not_E : range p₁_out ∉ D.graph.edges := fun h ↦ by
    have hEq : range p₁_out = range γ₁ := by
      by_contra hne
      exact ha_notV (D.graph.edge_disj _ h _ he₁_mem hne
        ⟨p₁_out.source_mem_range, mem_range_self m₁⟩)
    exact hp₁out_not_v (hEq ▸ γ₁.source_mem_range)
  have hp₂out_not_E : range p₂_out ∉ D.graph.edges := fun h ↦ by
    have hEq : range p₂_out = range γ₂ := by
      by_contra hne
      exact hb_notV (D.graph.edge_disj _ h _ he₂_mem hne
        ⟨p₂_out.source_mem_range, mem_range_self m₂⟩)
    exact hp₂out_not_v (hEq ▸ γ₂.source_mem_range)
  have hp₁₂out_ne : range p₁_out ≠ range p₂_out := fun hEq ↦
    ha_not_e₂ (hp₂out_sub (hEq ▸ p₁_out.source_mem_range))
  have hp₁out_ne_β : range p₁_out ≠ range β := fun hEq ↦ by
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    exact hβ_not_loc_int mid hmid
      (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr
        ⟨range γ₁, he₁_mem, hp₁out_sub (hEq.symm ▸ mem_range_self mid)⟩)
  have hp₂out_ne_β : range p₂_out ≠ range β := fun hEq ↦ by
    let mid : I := ⟨1 / 2, by norm_num, by norm_num⟩
    have hmid : mid ∈ Ioo (0 : I) 1 :=
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
    exact hβ_not_loc_int mid hmid
      (D.graph.locus_def.symm ▸ mem_iUnion₂.mpr
        ⟨range γ₂, he₂_mem, hp₂out_sub (hEq.symm ▸ mem_range_self mid)⟩)
  have hdeg_a : G'.degree a = 2 := by
    rw [G'.degree_def]
    have hinc : G'.incident a = {range p₁_out, range β} := by
      ext e; simp only [G'.mem_incident_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hae⟩
        rcases Finset.mem_union.mp he with heO | heN
        · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
          have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
          exact ((hnot_ab_other e heE hne1 hne2).1 hae).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
          rcases heN with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact (ha_not_e₂ (hp₂out_sub hae)).elim
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_union_right _ (by simp), p₁_out.source_mem_range⟩
        · exact ⟨Finset.mem_union_right _ (by simp), β.source_mem_range⟩
    rw [hinc, Finset.card_pair hp₁out_ne_β]
  have hdeg_b : G'.degree b = 2 := by
    rw [G'.degree_def]
    have hinc : G'.incident b = {range p₂_out, range β} := by
      ext e; simp only [G'.mem_incident_iff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨he, hbe⟩
        rcases Finset.mem_union.mp he with heO | heN
        · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
          have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
          exact ((hnot_ab_other e heE hne1 hne2).2 hbe).elim
        · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
          rcases heN with rfl | rfl | rfl
          · exact (hb_not_e₁ (hp₁out_sub hbe)).elim
          · exact Or.inl rfl
          · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Finset.mem_union_right _ (by simp), p₂_out.source_mem_range⟩
        · exact ⟨Finset.mem_union_right _ (by simp), β.target_mem_range⟩
    rw [hinc, Finset.card_pair hp₂out_ne_β]
  have hdeg_v : G'.degree v = D.graph.degree v - 2 := by
    rw [G'.degree_def, D.graph.degree_def]
    have hinc : G'.incident v = ((D.graph.incident v).erase (range γ₁)).erase (range γ₂) := by
      ext e; simp only [G'.mem_incident_iff, D.graph.mem_incident_iff, Finset.mem_erase]
      constructor
      · rintro ⟨he, hve⟩
        rcases Finset.mem_union.mp he with heO | heN
        · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
          have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
          exact ⟨hne2, hne1, heE, hve⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
          rcases heN with rfl | rfl | rfl
          · exact (hp₁out_not_v hve).elim
          · exact (hp₂out_not_v hve).elim
          · exact (hβ_not_v hve).elim
      · rintro ⟨hne2, hne1, heE, hve⟩
        exact ⟨Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨hne2, Finset.mem_erase.mpr ⟨hne1, heE⟩⟩), hve⟩
    rw [hinc]
    have h1 : range γ₁ ∈ D.graph.incident v :=
      D.graph.mem_incident_iff.mpr ⟨he₁_mem, γ₁.source_mem_range⟩
    have h2 : range γ₂ ∈ (D.graph.incident v).erase (range γ₁) :=
      Finset.mem_erase.mpr ⟨he₁₂_ne.symm,
        D.graph.mem_incident_iff.mpr ⟨he₂_mem, γ₂.source_mem_range⟩⟩
    have hc1 := Finset.card_erase_add_one h1
    have hc2 := Finset.card_erase_add_one h2
    omega
  have hdeg_other : ∀ w ∈ D.graph.verts, w ≠ v → G'.degree w = D.graph.degree w := by
    intro w hw hwv
    rw [G'.degree_def, D.graph.degree_def]
    let φ : Set ℂ → Set ℂ := fun e ↦
      if e = range γ₁ then range p₁_out else if e = range γ₂ then range p₂_out else e
    symm
    refine Finset.card_bij (fun e _ ↦ φ e) ?_ ?_ ?_
    · intro e he
      have ⟨heE, hwe⟩ := D.graph.mem_incident_iff.mp he
      rw [G'.mem_incident_iff]; dsimp only [φ]
      split_ifs with h1 h2
      · rw [h1] at hwe
        have hwdst : w = dst₁ := (hγ₁_V.subset ⟨hwe, hw⟩).resolve_left hwv
        exact ⟨Finset.mem_union_right _ (by simp), hwdst ▸ p₁_out.target_mem_range⟩
      · rw [h2] at hwe
        have hwdst : w = dst₂ := (hγ₂_V.subset ⟨hwe, hw⟩).resolve_left hwv
        exact ⟨Finset.mem_union_right _ (by simp), hwdst ▸ p₂_out.target_mem_range⟩
      · exact ⟨Finset.mem_union_left _
          (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, heE⟩⟩), hwe⟩
    · intro e₁ h₁ e₂ h₂ hEq
      have h₁E := (D.graph.mem_incident_iff.mp h₁).1
      have h₂E := (D.graph.mem_incident_iff.mp h₂).1
      dsimp only [φ] at hEq
      by_cases a1 : e₁ = range γ₁
      · simp only [a1, ↓reduceIte] at hEq
        by_cases b1 : e₂ = range γ₁
        · exact a1.trans b1.symm
        · simp only [b1, ↓reduceIte] at hEq
          by_cases b2 : e₂ = range γ₂
          · simp only [b2, ↓reduceIte] at hEq; exact (hp₁₂out_ne hEq).elim
          · simp only [b2, ↓reduceIte] at hEq; exact (hp₁out_not_E (hEq ▸ h₂E)).elim
      · simp only [a1, ↓reduceIte] at hEq
        by_cases a2 : e₁ = range γ₂
        · simp only [a2, ↓reduceIte] at hEq
          by_cases b1 : e₂ = range γ₁
          · simp only [b1, ↓reduceIte] at hEq; exact (hp₁₂out_ne hEq.symm).elim
          · simp only [b1, ↓reduceIte] at hEq
            by_cases b2 : e₂ = range γ₂
            · exact a2.trans b2.symm
            · simp only [b2, ↓reduceIte] at hEq; exact (hp₂out_not_E (hEq ▸ h₂E)).elim
        · simp only [a2, ↓reduceIte] at hEq
          by_cases b1 : e₂ = range γ₁
          · simp only [b1, ↓reduceIte] at hEq; exact (hp₁out_not_E (hEq.symm ▸ h₁E)).elim
          · simp only [b1, ↓reduceIte] at hEq
            by_cases b2 : e₂ = range γ₂
            · simp only [b2, ↓reduceIte] at hEq; exact (hp₂out_not_E (hEq.symm ▸ h₁E)).elim
            · simp only [b2, ↓reduceIte] at hEq; exact hEq
    · intro e' he'
      have ⟨he'E, hwe'⟩ := G'.mem_incident_iff.mp he'
      rcases Finset.mem_union.mp he'E with heO | heN
      · have ⟨hne2, he1⟩ := Finset.mem_erase.mp heO
        have ⟨hne1, heE⟩ := Finset.mem_erase.mp he1
        exact ⟨e', D.graph.mem_incident_iff.mpr ⟨heE, hwe'⟩, by simp [φ, hne1, hne2]⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
        rcases heN with rfl | rfl | rfl
        · exact ⟨range γ₁, D.graph.mem_incident_iff.mpr ⟨he₁_mem, hp₁out_sub hwe'⟩, by simp [φ]⟩
        · exact ⟨range γ₂, D.graph.mem_incident_iff.mpr ⟨he₂_mem, hp₂out_sub hwe'⟩,
            by simp [φ, he₁₂_ne.symm]⟩
        · exact (disjoint_left.mp hβ_disj_V hwe' hw).elim
  have hexcess_lt : G'.excess < D.graph.excess := by
    rw [G'.excess_def, D.graph.excess_def]
    have hdisj_ab : Disjoint D.graph.verts ({a, b} : Finset ℂ) := by
      rw [Finset.disjoint_right]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl; exacts [ha_notV, hb_notV]
    change (∑ w ∈ D.graph.verts ∪ {a, b}, (G'.degree w - 2)) < _
    rw [Finset.sum_union hdisj_ab]
    have hab_sum : ∑ w ∈ ({a, b} : Finset ℂ), (G'.degree w - 2) = 0 := by
      rw [Finset.sum_pair hab, hdeg_a, hdeg_b]
    rw [hab_sum, add_zero]
    rw [← Finset.add_sum_erase _ _ hv, ← Finset.add_sum_erase _ (fun w ↦ D.graph.degree w - 2) hv]
    have hrest : ∑ w ∈ D.graph.verts.erase v, (G'.degree w - 2) =
        ∑ w ∈ D.graph.verts.erase v, (D.graph.degree w - 2) :=
      Finset.sum_congr rfl fun w hw ↦ by
        rw [hdeg_other w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw)]
    rw [hrest, hdeg_v]; omega
  -- Merge `Δ'` and `Δ_c` along `S := range β ∪ {v}` with `V_S := {a, b, v}`!
  refine ⟨D', hexcess_lt, fun ⟨Δ'⟩ ↦ ?_⟩
  let S : Set ℂ := range β ∪ {v}
  let V_S : Finset ℂ := {a, b, v}
  have hcl_union : closure D.region = closure D'.region ∪ closure D_c.region := by
    change closure D.region = closure W ∪ closure (TauCeti.jordanInside J_c)
    rw [hclW, hJc.closure_jordanInside]
    ext z; constructor
    · intro hz
      by_cases hnot : z ∈ TauCeti.jordanInside J_c ∪ (γ₁ '' Ioo (0 : I) m₁) ∪ (γ₂ '' Ioo (0 : I) m₂)
      · right
        rcases hnot with (hzU | ⟨t, ⟨ht0, htm⟩, rfl⟩) | ⟨t, ⟨ht0, htm⟩, rfl⟩
        · exact TauCeti.jordanInside_subset_filledHull J_c hzU
        · exact TauCeti.subset_filledHull
            (Or.inl (hcorner_r ▸ Or.inl (hp₁in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩)))
        · exact TauCeti.subset_filledHull
            (Or.inl (hcorner_r ▸ Or.inr (hp₂in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩)))
      · exact Or.inl ⟨hz, hnot⟩
    · rintro (⟨hz, -⟩ | hzf)
      · exact hz
      · rw [← hJc.closure_jordanInside] at hzf
        exact closure_mono (hUc_sub_S.trans hS_in) hzf
  have hcl_inter : closure D'.region ∩ closure D_c.region = S := by
    change closure W ∩ closure (TauCeti.jordanInside J_c) = range β ∪ {v}
    rw [hclW, hJc.closure_jordanInside]
    ext z; constructor
    · rintro ⟨⟨-, hznot⟩, hzf⟩
      by_cases hzJ : z ∈ J_c
      · rcases hzJ with hca | hzβ
        · rw [hcorner_r] at hca
          rcases hca with h1 | h2
          · rw [hp₁in_r] at h1; rcases h1 with ⟨t, ⟨ht0, htm⟩, rfl⟩
            rcases eq_or_lt_of_le ht0 with rfl | ht0'
            · exact Or.inr γ₁.source
            · rcases eq_or_lt_of_le htm with rfl | htm'
              · exact Or.inl β.source_mem_range
              · exact (hznot (Or.inl (Or.inr ⟨t, ⟨ht0', htm'⟩, rfl⟩))).elim
          · rw [hp₂in_r] at h2; rcases h2 with ⟨t, ⟨ht0, htm⟩, rfl⟩
            rcases eq_or_lt_of_le ht0 with rfl | ht0'
            · exact Or.inr γ₂.source
            · rcases eq_or_lt_of_le htm with rfl | htm'
              · exact Or.inl β.target_mem_range
              · exact (hznot (Or.inr ⟨t, ⟨ht0', htm'⟩, rfl⟩)).elim
        · exact Or.inl hzβ
      · exact (hznot (Or.inl (Or.inl (TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hzJ⟩)))).elim
    · rintro (hzβ | hzv)
      · refine ⟨⟨?_, ?_⟩, TauCeti.subset_filledHull (Or.inr hzβ)⟩
        · exact closure_mono sdiff_subset (closure_mono hUo_sub_W
            (hJo.frontier_jordanInside.symm.subset (Or.inr hzβ)).1)
        · rintro ((hzU | ⟨t, ⟨ht0, htm⟩, rfl⟩) | ⟨t, ⟨ht0, htm⟩, rfl⟩)
          · exact (TauCeti.mem_jordanInside_iff.mp hzU).2 (Or.inr hzβ)
          · exact htm.ne (hγ₁ (hβ_inter_p₁.subset ⟨hzβ, hp₁in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩⟩))
          · exact htm.ne (hγ₂ (hβ_inter_p₂.subset ⟨hzβ, hp₂in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩⟩))
      · rw [mem_singleton_iff.mp hzv]
        refine ⟨⟨(D.frontier_eq.symm.subset (D.graph.verts_subset_locus hv)).1, ?_⟩,
          TauCeti.subset_filledHull (Or.inl (hcorner_r ▸ Or.inl p₁_in.source_mem_range))⟩
        rintro ((hzU | ⟨t, ⟨ht0, -⟩, hEq⟩) | ⟨t, ⟨ht0, -⟩, hEq⟩)
        · exact (TauCeti.mem_jordanInside_iff.mp hzU).2
            (Or.inl (hcorner_r ▸ Or.inl p₁_in.source_mem_range))
        · exact ht0.ne' (hγ₁ (hEq.trans γ₁.source.symm))
        · exact ht0.ne' (hγ₂ (hEq.trans γ₂.source.symm))
  exact PlanarDiskDecomp.merge_along_seam (D := D) (D₁ := D') (D₂ := D_c) (S := S) (V_S := V_S)
    (disjoint_left.mpr fun z hw hzU ↦ hw.2 (TauCeti.jordanInside_subset_filledHull J_c hzU))
    sdiff_subset (hUc_sub_S.trans hS_in)
    hcl_union hcl_inter
    (by
      rintro z (hzβ | hzv)
      · exact hG'_loc.symm.subset (Or.inr hzβ)
      · rw [mem_singleton_iff.mp hzv]
        obtain ⟨e', he', hve'⟩ := hV_other_edge v hv
        exact D'.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e', he', hve'⟩)
    (by
      rintro z (hzβ | hzv)
      · exact hGc_loc.symm.subset (Or.inr hzβ)
      · rw [mem_singleton_iff.mp hzv]
        exact hGc_loc.symm.subset (Or.inl (hcorner_r ▸ Or.inl p₁_in.source_mem_range)))
    (by
      intro w hw; simp only [V_S, Finset.mem_insert, Finset.mem_singleton] at hw
      change w ∈ V'
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_right _ (by simp)
      · exact Finset.mem_union_left _ hv)
    (by
      rintro z ⟨hzβ | hzv, hnot⟩
      · rcases hzβ with ⟨t, rfl⟩
        have ht0 : t ≠ 0 := fun h ↦ hnot (by simp [V_S, h, β.source])
        have ht1 : t ≠ 1 := fun h ↦ hnot (by simp [V_S, h, β.target])
        exact hS_in (hβ_in ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
      · rw [mem_singleton_iff.mp hzv] at hnot
        exact (hnot (by simp [V_S])).elim)
    (fun w hw ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hw))
    (by
      intro z hz
      by_cases hnot : z ∈ (γ₁ '' Ioo (0 : I) m₁) ∪ (γ₂ '' Ioo (0 : I) m₂)
      · right; refine hGc_loc.symm.subset (Or.inl (hcorner_r ▸ ?_))
        rcases hnot with ⟨t, ⟨ht0, htm⟩, rfl⟩ | ⟨t, ⟨ht0, htm⟩, rfl⟩
        · exact Or.inl (hp₁in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩)
        · exact Or.inr (hp₂in_r ▸ ⟨t, ⟨ht0.le, htm.le⟩, rfl⟩)
      · exact Or.inl (hG'_loc.symm.subset (Or.inl ⟨hz, hnot⟩)))
    (by
      have hdisj_sub : ∀ e e₀, e₀ ∈ D.graph.edges → e ⊆ e₀ →
          Disjoint (e \ (D'.graph.verts : Set ℂ)) S := fun e e₀ he₀ hsub ↦
        disjoint_left.mpr fun z ⟨hze, hnotV'⟩ hzS ↦ by
          rcases hzS with hzβ | hzv
          · exact hnotV' (show z ∈ (V' : Set ℂ) from hV'_coe.symm.subset (Or.inr
              (hβ_inter_loc.subset ⟨hzβ, D.graph.locus_def.symm ▸
                mem_iUnion₂.mpr ⟨e₀, he₀, hsub hze⟩⟩)))
          · rw [mem_singleton_iff.mp hzv] at hnotV'
            exact hnotV' (show v ∈ (V' : Set ℂ) from
              Finset.mem_coe.mpr (Finset.mem_union_left _ hv))
      intro e he
      rcases Finset.mem_union.mp he with heO | heN
      · obtain ⟨-, he1⟩ := Finset.mem_erase.mp heO
        obtain ⟨-, heE⟩ := Finset.mem_erase.mp he1
        exact Or.inr ⟨hdisj_sub e e heE Subset.rfl, e, heE, Subset.rfl⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at heN
        rcases heN with rfl | rfl | rfl
        · exact Or.inr ⟨hdisj_sub _ _ he₁_mem hp₁out_sub, range γ₁, he₁_mem, hp₁out_sub⟩
        · exact Or.inr ⟨hdisj_sub _ _ he₂_mem hp₂out_sub, range γ₂, he₂_mem, hp₂out_sub⟩
        · exact Or.inl subset_union_left)
    (by
      intro e he
      simp only [D_c, G_c, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine Or.inr ⟨disjoint_left.mpr fun z ⟨hze, hnotVc⟩ hzS ↦ ?_,
          range γ₁, he₁_mem, hp₁in_r ▸ fun z ⟨t, _, h⟩ ↦ ⟨t, h⟩⟩
        rcases hzS with hzβ | hzv
        · have hEq : z = a := hβ_inter_p₁.subset ⟨hzβ, hze⟩
          exact hnotVc (show z ∈ (({v, a, b} : Finset ℂ) : Set ℂ) by simp [hEq])
        · rw [mem_singleton_iff.mp hzv] at hnotVc
          exact hnotVc (show v ∈ (({v, a, b} : Finset ℂ) : Set ℂ) by simp)
      · refine Or.inr ⟨disjoint_left.mpr fun z ⟨hze, hnotVc⟩ hzS ↦ ?_,
          range γ₂, he₂_mem, hp₂in_r ▸ fun z ⟨t, _, h⟩ ↦ ⟨t, h⟩⟩
        rcases hzS with hzβ | hzv
        · have hEq : z = b := hβ_inter_p₂.subset ⟨hzβ, hze⟩
          exact hnotVc (show z ∈ (({v, a, b} : Finset ℂ) : Set ℂ) by simp [hEq])
        · rw [mem_singleton_iff.mp hzv] at hnotVc
          exact hnotVc (show v ∈ (({v, a, b} : Finset ℂ) : Set ℂ) by simp)
      · exact Or.inl subset_union_left)
    Δ' Δ_c

/-! ### 4. Main Disk-Splitting Theorem for Arbitrary Planar Domains -/

private theorem exists_disk_decomp_of_excess :
    ∀ n : ℕ, ∀ D : PlanarDomain, D.graph.excess = n → Nonempty (PlanarDiskDecomp D) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn
    by_cases h0 : n = 0
    · subst h0
      refine D.exists_disk_decomp_of_two_regular fun v hv ↦ ?_
      have hge : 2 ≤ D.graph.degree v := D.two_le_degree hv
      have hle : D.graph.degree v - 2 = 0 :=
        (Finset.sum_eq_zero_iff.mp (D.graph.excess_def.symm.trans hn)) v hv
      omega
    · have hex_v : ∃ v ∈ D.graph.verts, 2 < D.graph.degree v := by
        by_contra hall; push Not at hall
        have hzero : D.graph.excess = 0 := by
          rw [D.graph.excess_def]
          exact Finset.sum_eq_zero fun v hv ↦ by have := hall v hv; omega
        exact h0 (hn.symm.trans hzero)
      obtain ⟨v, hv, hd⟩ := hex_v
      obtain ⟨D', hlt, hmerge⟩ := exists_corner_chop D hv hd
      exact hmerge (ih D'.graph.excess (hn ▸ hlt) D' rfl)

public section

/-- **Planar Domain Disk-Splitting Theorem.** Every `PlanarDomain D` admits a finite topological
disk decomposition `PlanarDiskDecomp D` refining `D.graph`. -/
theorem PlanarDomain.exists_disk_decomp (D : PlanarDomain) : Nonempty (PlanarDiskDecomp D) :=
  exists_disk_decomp_of_excess D.graph.excess D rfl

end

end Homeomorph.MappingClassGroup
