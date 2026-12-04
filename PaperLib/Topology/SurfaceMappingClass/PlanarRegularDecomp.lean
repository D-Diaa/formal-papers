module

public import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulusGeometry
public import PaperLib.Topology.SurfaceMappingClass.PlanarDiskMerge

import PaperLib.Topology.JordanCurve.Enclosure
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.JordanCurve

/-!
# Disk Decomposition of 2-Regular Planar Domains

This module completes Phase 2 of the planar domain disk-splitting theorem: every 2-regular
`PlanarDomain` (one whose boundary graph has degree 2 at every vertex, so its frontier is a
finite disjoint union of Jordan curves) admits a `PlanarDiskDecomp`.

## Main results
- `Homeomorph.MappingClassGroup.PlanarDomain.exists_disk_decomp_of_two_regular`: proves
  `Nonempty (PlanarDiskDecomp D)` for any 2-regular `PlanarDomain D`, by strong induction on
  the number of Jordan-curve components of `D.graph`.
-/

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Connectedness of a Multi-Hole Region Minus a Crossing Arc -/

private lemma isConnected_region_sdiff_arc {r : ℕ} {U : Set ℂ}
    (hU_open : IsOpen U)
    {C : Fin r → Set ℂ} (hC : ∀ i, TauCeti.IsJordanCurve (C i))
    (hC_disj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hfr : frontier U = ⋃ i : Fin r, C i)
    {i₀ i₁ : Fin r} (hi₀₁ : i₁ ≠ i₀)
    (hU_in₀ : U ⊆ TauCeti.jordanInside (C i₀))
    (hU_out : ∀ j, j ≠ i₀ → U ⊆ TauCeti.jordanOutside (C j))
    {p₁ p₂ q₁ : ℂ} (hp₁ : p₁ ∈ C i₀) (hp₂ : p₂ ∈ C i₀) (hp₁₂ : p₁ ≠ p₂) (hq₁ : q₁ ∈ C i₁)
    {β₁ : Path p₁ q₁} (hβ₁ : Injective β₁)
    (hβ₁_int : β₁ '' Ioo (0 : I) 1 ⊆ U) :
    IsConnected (U \ range β₁) := by
  classical
  have hU_disj : ∀ i, Disjoint U (C i) := fun i ↦ by
    rw [disjoint_left]; intro z hzU hzC
    exact (hU_open.frontier_eq.subset (hfr ▸ mem_iUnion.mpr ⟨i, hzC⟩)).2 hzU
  have hβ₁_inter_C : ∀ i, range β₁ ∩ C i ⊆ ({p₁, q₁} : Set ℂ) := by
    rintro i z ⟨⟨t, rfl⟩, hzC⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ β₁.source)
    · by_cases ht1 : t = 1
      · exact Or.inr (ht1 ▸ β₁.target)
      · exfalso
        have ht : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact disjoint_left.mp (hU_disj i) (hβ₁_int ⟨t, ht, rfl⟩) hzC
  have hβ₁_C₀ : range β₁ ∩ C i₀ = {p₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨β₁.source_mem_range, hp₁⟩)
    intro z ⟨hzβ, hz0⟩
    rcases hβ₁_inter_C i₀ ⟨hzβ, hz0⟩ with rfl | rfl
    · exact mem_singleton_iff.mpr rfl
    · exact (disjoint_left.mp (hC_disj hi₀₁.symm) hz0 hq₁).elim
  have hβ₁_C₁ : range β₁ ∩ C i₁ = {q₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨β₁.target_mem_range, hq₁⟩)
    intro z ⟨hzβ, hz1⟩
    rcases hβ₁_inter_C i₁ ⟨hzβ, hz1⟩ with rfl | rfl
    · exact (disjoint_left.mp (hC_disj hi₀₁.symm) hp₁ hz1).elim
    · exact mem_singleton_iff.mpr rfl
  have hβ₁_disj_other : ∀ j : Fin r, j ≠ i₀ → j ≠ i₁ → Disjoint (range β₁) (C j) := by
    intro j hj0 hj1; rw [disjoint_left]; intro z hzβ hzC
    rcases hβ₁_inter_C j ⟨hzβ, hzC⟩ with rfl | rfl
    · exact disjoint_left.mp (hC_disj hj0.symm) hp₁ hzC
    · exact disjoint_left.mp (hC_disj hj1.symm) hq₁ hzC
  have hβ₁_comp : IsCompact (range β₁) := isCompact_range β₁.continuous
  -- Nonemptiness of `U \ range β₁`: `p₂ ∈ C i₀ \ range β₁ ⊆ closure U`.
  have hp₂_notβ : p₂ ∉ range β₁ := fun h ↦ hp₁₂.symm (hβ₁_C₀.subset ⟨h, hp₂⟩)
  have hne : (U \ range β₁).Nonempty := by
    have hp₂_cl : p₂ ∈ closure U := (hfr.symm.subset (mem_iUnion.mpr ⟨i₀, hp₂⟩)).1
    obtain ⟨w, hwnot, hwU⟩ :=
      mem_closure_iff.mp hp₂_cl (range β₁)ᶜ hβ₁_comp.isClosed.isOpen_compl hp₂_notβ
    exact ⟨w, hwU, hwnot⟩
  obtain ⟨a, ha⟩ := hne
  -- Form the compact family `K₀ := C i₀ ∪ (range β₁ ∪ C i₁)` plus all other `C j`.
  let K₀ : Set ℂ := C i₀ ∪ (range β₁ ∪ C i₁)
  let Rest := {j : Fin r // j ≠ i₀ ∧ j ≠ i₁}
  let eR : Fin (Fintype.card Rest) ≃ Rest := (Fintype.equivFin Rest).symm
  let K : Fin (Fintype.card Rest + 1) → Set ℂ := Fin.cons K₀ (fun m ↦ C (eR m).1)
  have hK_comp : ∀ m, IsCompact (K m) := Fin.cases
    ((hC i₀).isCompact.union (hβ₁_comp.union (hC i₁).isCompact))
    (fun m ↦ (hC (eR m).1).isCompact)
  have hK_disj : Pairwise fun m n ↦ Disjoint (K m) (K n) := by
    intro m n hmn
    refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun n' _ ↦ ?_) n)
      (fun m' ↦ Fin.cases (fun _ ↦ ?_) (fun n' hmn' ↦ ?_) n) m hmn
    · exact ((hC_disj (eR n').2.1.symm).union_left
        ((hβ₁_disj_other (eR n').1 (eR n').2.1 (eR n').2.2).union_left
          (hC_disj (eR n').2.2.symm)))
    · exact ((hC_disj (eR m').2.1.symm).union_left
        ((hβ₁_disj_other (eR m').1 (eR m').2.1 (eR m').2.2).union_left
          (hC_disj (eR m').2.2.symm))).symm
    · exact hC_disj fun hEq ↦
        hmn' (congrArg Fin.succ (eR.injective (Subtype.ext hEq)))
  have hK_union : (⋃ m, K m) = (⋃ i : Fin r, C i) ∪ range β₁ := by
    ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨m, hm⟩
      refine Fin.cases (fun hm0 ↦ ?_) (fun m' hm' ↦ Or.inl ⟨(eR m').1, hm'⟩) m hm
      rcases hm0 with h0 | hβ | h1
      · exact Or.inl ⟨i₀, h0⟩
      · exact Or.inr hβ
      · exact Or.inl ⟨i₁, h1⟩
    · rintro (⟨i, hi⟩ | hβ)
      · by_cases hi0 : i = i₀
        · exact ⟨0, Or.inl (hi0 ▸ hi)⟩
        · by_cases hi1 : i = i₁
          · exact ⟨0, Or.inr (Or.inr (hi1 ▸ hi))⟩
          · exact ⟨(eR.symm ⟨i, hi0, hi1⟩).succ, by simpa [K] using hi⟩
      · exact ⟨0, Or.inr (Or.inl hβ)⟩
  have hcomp_eq : (⋃ m, K m)ᶜ = (U \ range β₁) ∪ (closure U)ᶜ := by
    rw [hK_union, ← hfr, hU_open.frontier_eq]
    ext z; simp only [mem_compl_iff, mem_union, mem_sdiff]
    constructor
    · intro h
      by_cases hzU : z ∈ U
      · exact Or.inl ⟨hzU, fun hβ ↦ h (Or.inr hβ)⟩
      · exact Or.inr fun hcl ↦ h (Or.inl ⟨hcl, hzU⟩)
    · rintro (⟨hzU, hnotβ⟩ | hnotcl)
      · rintro (⟨-, hnotU⟩ | hβ)
        · exact hnotU hzU
        · exact hnotβ hβ
      · rintro (⟨hcl, -⟩ | hβ)
        · exact hnotcl hcl
        · exact hnotcl (by
            rcases hβ with ⟨t, rfl⟩
            by_cases ht0 : t = 0
            · subst ht0; rw [β₁.source]
              exact (hfr.symm.subset (mem_iUnion.mpr ⟨i₀, hp₁⟩)).1
            · by_cases ht1 : t = 1
              · subst ht1; rw [β₁.target]
                exact (hfr.symm.subset (mem_iUnion.mpr ⟨i₁, hq₁⟩)).1
              · exact subset_closure (hβ₁_int ⟨t,
                  ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩))
  have ha_compl : a ∈ (⋃ m, K m)ᶜ := hcomp_eq.symm.subset (Or.inl ha)
  -- Every `b ∈ U \ range β₁` lies in `connectedComponentIn (⋃ m, K m)ᶜ a` via Janiszewski.
  have hsub_cc : U \ range β₁ ⊆ connectedComponentIn (⋃ m, K m)ᶜ a := fun b hb ↦
    mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint hK_comp hK_disj fun m ↦ by
      refine Fin.cases ?_ (fun m' ↦ ?_) m
      · change b ∈ connectedComponentIn (C i₀ ∪ (range β₁ ∪ C i₁))ᶜ a
        have hb_β : b ∈ connectedComponentIn (range β₁)ᶜ a := by
          have hc := Path.isConnected_compl_range_of_injective β₁ hβ₁
          exact (hc.isPreconnected.connectedComponentIn ha.2).symm ▸ hb.2
        have hb_C₁ : b ∈ connectedComponentIn (C i₁)ᶜ a := by
          rw [(hC i₁).connectedComponentIn_compl_eq_jordanOutside (hU_out i₁ hi₀₁ ha.1)]
          exact hU_out i₁ hi₀₁ hb.1
        have hb_βC₁ : b ∈ connectedComponentIn (range β₁ ∪ C i₁)ᶜ a :=
          TauCeti.janiszewski hβ₁_comp.isClosed (hC i₁).isCompact.isClosed
            hβ₁_comp.isBounded (hC i₁).isCompact.isBounded
            (hβ₁_C₁ ▸ isPreconnected_singleton) hb_β hb_C₁
        have hb_C₀ : b ∈ connectedComponentIn (C i₀)ᶜ a := by
          rw [(hC i₀).connectedComponentIn_compl_eq_jordanInside (hU_in₀ ha.1)]
          exact hU_in₀ hb.1
        have hC₀_inter : C i₀ ∩ (range β₁ ∪ C i₁) = {p₁} := by
          rw [inter_union_distrib_left, inter_comm (C i₀) (range β₁), hβ₁_C₀,
            (hC_disj hi₀₁.symm).inter_eq, union_empty]
        exact TauCeti.janiszewski (hC i₀).isCompact.isClosed
          (hβ₁_comp.isClosed.union (hC i₁).isCompact.isClosed)
          (hC i₀).isCompact.isBounded
          (hβ₁_comp.isBounded.union (hC i₁).isCompact.isBounded)
          (hC₀_inter ▸ isPreconnected_singleton) hb_C₀ hb_βC₁
      · change b ∈ connectedComponentIn (C (eR m').1)ᶜ a
        rw [(hC (eR m').1).connectedComponentIn_compl_eq_jordanOutside
          (hU_out (eR m').1 (eR m').2.1 ha.1)]
        exact hU_out (eR m').1 (eR m').2.1 hb.1
  have hcc_sub : connectedComponentIn (⋃ m, K m)ᶜ a ⊆ U \ range β₁ := by
    have hcc_conn := isConnected_connectedComponentIn_iff.mpr ha_compl
    have hcov : connectedComponentIn (⋃ m, K m)ᶜ a ⊆ (U \ range β₁) ∪ (closure U)ᶜ :=
      (connectedComponentIn_subset _ _).trans hcomp_eq.subset
    by_contra hnot
    obtain ⟨b, hb_cc, hb_not⟩ := not_subset.mp hnot
    obtain ⟨w, _, hw1, hw2⟩ := hcc_conn.isPreconnected (U \ range β₁) (closure U)ᶜ
      (hU_open.sdiff hβ₁_comp.isClosed) isClosed_closure.isOpen_compl hcov
      ⟨a, mem_connectedComponentIn ha_compl, ha⟩
      ⟨b, hb_cc, (hcov hb_cc).resolve_left hb_not⟩
    exact hw2 (subset_closure hw1.1)
  rw [Subset.antisymm hsub_cc hcc_sub]
  exact isConnected_connectedComponentIn_iff.mpr ha_compl

/-! ### 2. Splitting a Cycle's Edges Along Two Jordan Arcs -/

private lemma closure_Ioo_unitInterval : closure (Ioo (0 : I) 1) = univ := by
  ext t; simp only [mem_univ, iff_true]
  rw [_root_.mem_closure_iff]; intro V hV htV
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV t htV
  let sv : ℝ := if (t : ℝ) < 1 / 2 then min (1 / 2) ((t : ℝ) + ε / 2)
    else max (1 / 2) ((t : ℝ) - ε / 2)
  have hsv : sv ∈ Icc (0 : ℝ) 1 := by
    dsimp only [sv]; split_ifs with ht
    · exact ⟨le_min (by norm_num) (by linarith [t.2.1]), le_trans (min_le_left _ _) (by norm_num)⟩
    · exact ⟨le_trans (by norm_num) (le_max_left _ _),
        max_le (by norm_num) (by linarith [t.2.2])⟩
  refine ⟨⟨sv, hsv⟩, hball ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    dsimp only [sv]; split_ifs with ht
    · rw [abs_lt]; constructor <;>
        linarith [min_le_left (1 / 2 : ℝ) ((t : ℝ) + ε / 2),
          min_le_right (1 / 2 : ℝ) ((t : ℝ) + ε / 2),
          le_min (le_of_lt ht) (by linarith : (t : ℝ) ≤ (t : ℝ) + ε / 2)]
    · rw [abs_lt]; constructor <;>
        linarith [le_max_left (1 / 2 : ℝ) ((t : ℝ) - ε / 2),
          le_max_right (1 / 2 : ℝ) ((t : ℝ) - ε / 2),
          max_le (not_lt.mp ht) (by linarith : (t : ℝ) - ε / 2 ≤ (t : ℝ))]
  · constructor
    · change (0 : ℝ) < sv; dsimp only [sv]; split_ifs with ht
      · exact lt_min (by norm_num) (by linarith [t.2.1])
      · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · change sv < (1 : ℝ); dsimp only [sv]; split_ifs with ht
      · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      · exact max_lt (by norm_num) (by linarith [t.2.2])

private lemma edge_partition_of_jordan_arcs (G : PlanarGraph) {E_c : Finset (Set ℂ)}
    (hE_sub : E_c ⊆ G.edges)
    {p q : ℂ} (hpV : p ∈ G.verts) (hqV : q ∈ G.verts)
    {α₁ α₂ : Path p q} (hα₁ : Injective α₁) (hα₂ : Injective α₂)
    (hα_union : range α₁ ∪ range α₂ = ⋃ e ∈ E_c, e)
    (hα_inter : range α₁ ∩ range α₂ = {p, q})
    (hdich : ∀ e ∈ E_c, e ⊆ range α₁ ∨ e ⊆ range α₂) :
    ∃ E₁ E₂ : Finset (Set ℂ),
      E₁ ⊆ E_c ∧ E₂ ⊆ E_c ∧ Disjoint E₁ E₂ ∧ E₁ ∪ E₂ = E_c ∧
      (⋃ e ∈ E₁, e) = range α₁ ∧ (⋃ e ∈ E₂, e) = range α₂ := by
  classical
  let E₁ : Finset (Set ℂ) := E_c.filter (· ⊆ range α₁)
  let E₂ : Finset (Set ℂ) := E_c.filter (· ⊆ range α₂)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e he1 he2
    obtain ⟨heE, h1⟩ := Finset.mem_filter.mp he1
    obtain ⟨-, h2⟩ := Finset.mem_filter.mp he2
    obtain ⟨z, hze, hzV⟩ := G.edge_sdiff_verts_nonempty (hE_sub heE)
    rcases hα_inter.subset ⟨h1 hze, h2 hze⟩ with rfl | rfl
    · exact hzV hpV
    · exact hzV hqV
  have hunion : E₁ ∪ E₂ = E_c := by
    ext e; simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun he ↦ (hdich e he).elim (fun h ↦ Or.inl ⟨he, h⟩) (fun h ↦ Or.inr ⟨he, h⟩)⟩
  have hcov₁ : (⋃ e ∈ E₁, e) = range α₁ := by
    refine Subset.antisymm (iUnion₂_subset fun e he ↦ (Finset.mem_filter.mp he).2) ?_
    have hclosed : IsClosed (⋃ e ∈ E₁, e) :=
      isClosed_biUnion_finset fun e he ↦ G.isClosed_edge (hE_sub (Finset.mem_filter.mp he).1)
    have hopen : α₁ '' Ioo (0 : I) 1 ⊆ ⋃ e ∈ E₁, e := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      obtain ⟨e, heE, hze⟩ := mem_iUnion₂.mp (hα_union.subset (Or.inl (mem_range_self t)))
      have he1 : e ⊆ range α₁ := (hdich e heE).resolve_right fun h2 ↦ by
        rcases hα_inter.subset ⟨mem_range_self t, h2 hze⟩ with hEq | hEq
        · exact ht0.ne' (hα₁ (hEq.trans α₁.source.symm))
        · exact ht1.ne (hα₁ (hEq.trans α₁.target.symm))
      exact mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, he1⟩, hze⟩
    rintro _ ⟨t, rfl⟩
    exact hclosed.closure_subset_iff.mpr hopen
      (image_closure_subset_closure_image α₁.continuous
        ⟨t, closure_Ioo_unitInterval ▸ mem_univ t, rfl⟩)
  have hcov₂ : (⋃ e ∈ E₂, e) = range α₂ := by
    refine Subset.antisymm (iUnion₂_subset fun e he ↦ (Finset.mem_filter.mp he).2) ?_
    have hclosed : IsClosed (⋃ e ∈ E₂, e) :=
      isClosed_biUnion_finset fun e he ↦ G.isClosed_edge (hE_sub (Finset.mem_filter.mp he).1)
    have hopen : α₂ '' Ioo (0 : I) 1 ⊆ ⋃ e ∈ E₂, e := by
      rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
      obtain ⟨e, heE, hze⟩ := mem_iUnion₂.mp (hα_union.subset (Or.inr (mem_range_self t)))
      have he2 : e ⊆ range α₂ := (hdich e heE).resolve_left fun h1 ↦ by
        rcases hα_inter.subset ⟨h1 hze, mem_range_self t⟩ with hEq | hEq
        · exact ht0.ne' (hα₂ (hEq.trans α₂.source.symm))
        · exact ht1.ne (hα₂ (hEq.trans α₂.target.symm))
      exact mem_iUnion₂.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, he2⟩, hze⟩
    rintro _ ⟨t, rfl⟩
    exact hclosed.closure_subset_iff.mpr hopen
      (image_closure_subset_closure_image α₂.continuous
        ⟨t, closure_Ioo_unitInterval ▸ mem_univ t, rfl⟩)
  exact ⟨E₁, E₂, Finset.filter_subset _ _, Finset.filter_subset _ _, hdisj, hunion, hcov₁, hcov₂⟩

/-! ### 3. Building Each Half-Subdomain in the Annulus Split -/

private lemma exists_half_domain_of_annulus_split {D : PlanarDomain} {r : ℕ}
    {E : Fin r → Finset (Set ℂ)}
    (hE_ne : ∀ i, (E i).Nonempty) (hE_sub : ∀ i, E i ⊆ D.graph.edges)
    (hC_disj : Pairwise fun i j ↦ Disjoint (⋃ e ∈ E i, e) (⋃ e ∈ E j, e))
    (hC_jord : ∀ i, TauCeti.IsJordanCurve (⋃ e ∈ E i, e))
    (hC_verts : ∀ i, ∃ v₁ ∈ D.graph.verts, ∃ v₂ ∈ D.graph.verts, v₁ ≠ v₂ ∧
      v₁ ∈ (⋃ e ∈ E i, e) ∧ v₂ ∈ (⋃ e ∈ E i, e))
    {i₀ i₁ : Fin r}
    (hholes_disj : ∀ j k, j ≠ i₀ → k ≠ i₀ → j ≠ k →
      Disjoint (TauCeti.filledHull (⋃ e ∈ E j, e)) (TauCeti.filledHull (⋃ e ∈ E k, e)))
    {p₁ p₂ q₁ q₂ : ℂ}
    (hp₁V : p₁ ∈ D.graph.verts) (hp₂V : p₂ ∈ D.graph.verts) (hp₁₂ : p₁ ≠ p₂)
    (hq₁V : q₁ ∈ D.graph.verts) (hq₂V : q₂ ∈ D.graph.verts)
    {β₁ : Path p₁ q₁} {β₂ : Path p₂ q₂} (hβ₁ : Injective β₁) (hβ₂ : Injective β₂)
    (hβ_disj : Disjoint (range β₁) (range β₂))
    (hβ₁_int : β₁ '' Ioo (0 : I) 1 ⊆ D.region)
    (hβ₂_int : β₂ '' Ioo (0 : I) 1 ⊆ D.region)
    (hpq₁ : p₁ ≠ q₁) (hpq₂ : p₂ ≠ q₂)
    {α : Path p₁ p₂} {γ : Path q₁ q₂}
    {E_α E_γ : Finset (Set ℂ)}
    (hEα_sub : E_α ⊆ E i₀) (hEγ_sub : E_γ ⊆ E i₁)
    (hEα_cov : (⋃ e ∈ E_α, e) = range α) (hEγ_cov : (⋃ e ∈ E_γ, e) = range γ)
    {J : Set ℂ} (hJ_eq : J = range α ∪ range β₁ ∪ range γ ∪ range β₂)
    (hJ_jord : TauCeti.IsJordanCurve J)
    {H : Finset (Fin r)}
    (hH_ne : ∀ j ∈ H, j ≠ i₀ ∧ j ≠ i₁)
    (hH_in : ∀ j ∈ H, (⋃ e ∈ E j, e) ⊆ TauCeti.jordanInside J) :
    ∃ (D_h : PlanarDomain) (E_h : Fin (H.card + 1) → Finset (Set ℂ)),
      D_h.region =
        TauCeti.jordanInside J \ ⋃ j ∈ H, TauCeti.filledHull (⋃ e ∈ E j, e) ∧
      closure D_h.region =
        TauCeti.filledHull J \ ⋃ j ∈ H, TauCeti.jordanInside (⋃ e ∈ E j, e) ∧
      D_h.graph.locus = J ∪ ⋃ j ∈ H, (⋃ e ∈ E j, e) ∧
      (∀ v, v ∈ D_h.graph.verts ↔
        v ∈ D.graph.verts ∧ v ∈ J ∪ ⋃ j ∈ H, (⋃ e ∈ E j, e)) ∧
      D_h.graph.edges = E_α ∪ E_γ ∪ {range β₁, range β₂} ∪ H.biUnion E ∧
      (∀ i, (E_h i).Nonempty) ∧
      (∀ i, E_h i ⊆ D_h.graph.edges) ∧
      (Pairwise fun i j ↦ Disjoint (⋃ e ∈ E_h i, e) (⋃ e ∈ E_h j, e)) ∧
      (∀ i, TauCeti.IsJordanCurve (⋃ e ∈ E_h i, e)) ∧
      (∀ i, ∃ v₁ ∈ D_h.graph.verts, ∃ v₂ ∈ D_h.graph.verts, v₁ ≠ v₂ ∧
        v₁ ∈ (⋃ e ∈ E_h i, e) ∧ v₂ ∈ (⋃ e ∈ E_h i, e)) ∧
      (∀ e ∈ D_h.graph.edges, ∃ i, e ∈ E_h i) ∧
      (D_h.graph.locus = ⋃ i : Fin (H.card + 1), ⋃ e ∈ E_h i, e) := by
  classical
  let L : Set ℂ := J ∪ ⋃ j ∈ H, (⋃ e ∈ E j, e)
  let V_h : Finset ℂ := D.graph.verts.filter (fun v ↦ v ∈ L)
  let E_orig : Finset (Set ℂ) := E_α ∪ E_γ ∪ H.biUnion E
  let E_all : Finset (Set ℂ) := E_α ∪ E_γ ∪ {range β₁, range β₂} ∪ H.biUnion E
  have hEorig_sub : E_orig ⊆ D.graph.edges := by
    intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hα | hγ
      · exact hE_sub i₀ (hEα_sub hα)
      · exact hE_sub i₁ (hEγ_sub hγ)
    · obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp h2
      exact hE_sub j hej
  have hEorig_L : ∀ e ∈ E_orig, e ⊆ L := by
    intro e he z hze
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_union.mp h1 with hα | hγ
      · exact Or.inl (hJ_eq ▸ Or.inl (Or.inl (Or.inl (hEα_cov ▸ mem_iUnion₂.mpr ⟨e, hα, hze⟩))))
      · exact Or.inl (hJ_eq ▸ Or.inl (Or.inr (hEγ_cov ▸ mem_iUnion₂.mpr ⟨e, hγ, hze⟩)))
    · obtain ⟨j, hjH, hej⟩ := Finset.mem_biUnion.mp h2
      exact Or.inr (mem_iUnion₂.mpr ⟨j, hjH, mem_iUnion₂.mpr ⟨e, hej, hze⟩⟩)
  have hβ₁_loc : range β₁ ∩ D.graph.locus = {p₁, q₁} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨β₁.source_mem_range, D.graph.verts_subset_locus hp₁V⟩
      · exact ⟨β₁.target_mem_range, D.graph.verts_subset_locus hq₁V⟩)
    rintro z ⟨⟨t, rfl⟩, hzloc⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ β₁.source)
    · by_cases ht1 : t = 1
      · exact Or.inr (ht1 ▸ β₁.target)
      · exfalso
        have ht : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (D.isOpen_region.frontier_eq.subset (D.frontier_eq ▸ hzloc)).2 (hβ₁_int ⟨t, ht, rfl⟩)
  have hβ₂_loc : range β₂ ∩ D.graph.locus = {p₂, q₂} := by
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨β₂.source_mem_range, D.graph.verts_subset_locus hp₂V⟩
      · exact ⟨β₂.target_mem_range, D.graph.verts_subset_locus hq₂V⟩)
    rintro z ⟨⟨t, rfl⟩, hzloc⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ β₂.source)
    · by_cases ht1 : t = 1
      · exact Or.inr (ht1 ▸ β₂.target)
      · exfalso
        have ht : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (D.isOpen_region.frontier_eq.subset (D.frontier_eq ▸ hzloc)).2 (hβ₂_int ⟨t, ht, rfl⟩)
  have hp₁Vh : p₁ ∈ V_h := Finset.mem_filter.mpr
    ⟨hp₁V, Or.inl (hJ_eq ▸ Or.inl (Or.inl (Or.inr β₁.source_mem_range)))⟩
  have hq₁Vh : q₁ ∈ V_h := Finset.mem_filter.mpr
    ⟨hq₁V, Or.inl (hJ_eq ▸ Or.inl (Or.inl (Or.inr β₁.target_mem_range)))⟩
  have hp₂Vh : p₂ ∈ V_h := Finset.mem_filter.mpr
    ⟨hp₂V, Or.inl (hJ_eq ▸ Or.inr β₂.source_mem_range)⟩
  have hq₂Vh : q₂ ∈ V_h := Finset.mem_filter.mpr
    ⟨hq₂V, Or.inl (hJ_eq ▸ Or.inr β₂.target_mem_range)⟩
  have hmem_Eall : ∀ e, e ∈ E_all ↔ e ∈ E_orig ∨ e = range β₁ ∨ e = range β₂ := by
    intro e; simp only [E_all, E_orig, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  -- Build the `PlanarGraph G_h`.
  let G_h : PlanarGraph :=
    { verts := V_h
      edges := E_all
      edge_arc := fun e he ↦ by
        rcases (hmem_Eall e).mp he with heO | rfl | rfl
        · obtain ⟨a, haV, b, hbV, hab, η, hη, rfl, hinter⟩ :=
            D.graph.edge_arc e (hEorig_sub heO)
          refine ⟨a, Finset.mem_filter.mpr ⟨haV, hEorig_L _ heO η.source_mem_range⟩,
            b, Finset.mem_filter.mpr ⟨hbV, hEorig_L _ heO η.target_mem_range⟩,
            hab, η, hη, rfl, ?_⟩
          ext z; simp only [mem_inter_iff, Finset.mem_coe, V_h, Finset.mem_filter]
          constructor
          · rintro ⟨hz, hv, -⟩; exact hinter.subset ⟨hz, hv⟩
          · intro hzab
            have ⟨hz, hv⟩ := hinter.symm.subset hzab
            exact ⟨hz, hv, hEorig_L _ heO hz⟩
        · refine ⟨p₁, hp₁Vh, q₁, hq₁Vh, hpq₁, β₁, hβ₁, rfl, ?_⟩
          refine Subset.antisymm (fun z ⟨hzβ, hzV⟩ ↦
            hβ₁_loc.subset ⟨hzβ, D.graph.verts_subset_locus (Finset.mem_filter.mp hzV).1⟩) ?_
          rintro z (rfl | rfl)
          · exact ⟨β₁.source_mem_range, hp₁Vh⟩
          · exact ⟨β₁.target_mem_range, hq₁Vh⟩
        · refine ⟨p₂, hp₂Vh, q₂, hq₂Vh, hpq₂, β₂, hβ₂, rfl, ?_⟩
          refine Subset.antisymm (fun z ⟨hzβ, hzV⟩ ↦
            hβ₂_loc.subset ⟨hzβ, D.graph.verts_subset_locus (Finset.mem_filter.mp hzV).1⟩) ?_
          rintro z (rfl | rfl)
          · exact ⟨β₂.source_mem_range, hp₂Vh⟩
          · exact ⟨β₂.target_mem_range, hq₂Vh⟩
      edge_disj := fun e₁ he₁ e₂ he₂ hne z ⟨hz1, hz2⟩ ↦ by
        rcases (hmem_Eall e₁).mp he₁ with h1 | rfl | rfl <;>
          rcases (hmem_Eall e₂).mp he₂ with h2 | rfl | rfl
        · exact Finset.mem_filter.mpr
            ⟨D.graph.edge_disj e₁ (hEorig_sub h1) e₂ (hEorig_sub h2) hne ⟨hz1, hz2⟩,
              hEorig_L e₁ h1 hz1⟩
        · rcases hβ₁_loc.subset ⟨hz2, D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e₁, hEorig_sub h1, hz1⟩⟩ with rfl | rfl
          · exact hp₁Vh
          · exact hq₁Vh
        · rcases hβ₂_loc.subset ⟨hz2, D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e₁, hEorig_sub h1, hz1⟩⟩ with rfl | rfl
          · exact hp₂Vh
          · exact hq₂Vh
        · rcases hβ₁_loc.subset ⟨hz1, D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e₂, hEorig_sub h2, hz2⟩⟩ with rfl | rfl
          · exact hp₁Vh
          · exact hq₁Vh
        · exact (hne rfl).elim
        · exact (disjoint_left.mp hβ_disj hz1 hz2).elim
        · rcases hβ₂_loc.subset ⟨hz1, D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e₂, hEorig_sub h2, hz2⟩⟩ with rfl | rfl
          · exact hp₂Vh
          · exact hq₂Vh
        · exact (disjoint_left.mp hβ_disj hz2 hz1).elim
        · exact (hne rfl).elim
      vert_mem_edge := fun v hv ↦ by
        obtain ⟨-, hvL⟩ := Finset.mem_filter.mp hv
        rcases hvL with hvJ | hvH
        · rw [hJ_eq] at hvJ
          rcases hvJ with ((hvα | hvβ₁) | hvγ) | hvβ₂
          · obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp (hEα_cov.symm.subset hvα)
            exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_left _
              (Finset.mem_union_left _ he))), hve⟩
          · exact ⟨range β₁, (hmem_Eall _).mpr (Or.inr (Or.inl rfl)), hvβ₁⟩
          · obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp (hEγ_cov.symm.subset hvγ)
            exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_left _
              (Finset.mem_union_right _ he))), hve⟩
          · exact ⟨range β₂, (hmem_Eall _).mpr (Or.inr (Or.inr rfl)), hvβ₂⟩
        · obtain ⟨j, hjH, hve'⟩ := mem_iUnion₂.mp hvH
          obtain ⟨e, he, hve⟩ := mem_iUnion₂.mp hve'
          exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨j, hjH, he⟩))), hve⟩ }
  have hGh_loc : G_h.locus = L := by
    rw [PlanarGraph.locus_def]
    ext z; simp only [G_h, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨e, he, hze⟩
      rcases (hmem_Eall e).mp he with heO | rfl | rfl
      · exact hEorig_L e heO hze
      · exact Or.inl (hJ_eq ▸ Or.inl (Or.inl (Or.inr hze)))
      · exact Or.inl (hJ_eq ▸ Or.inr hze)
    · rintro (hzJ | hzH)
      · rw [hJ_eq] at hzJ
        rcases hzJ with ((hzα | hzβ₁) | hzγ) | hzβ₂
        · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp (hEα_cov.symm.subset hzα)
          exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_left _
            (Finset.mem_union_left _ he))), hze⟩
        · exact ⟨range β₁, (hmem_Eall _).mpr (Or.inr (Or.inl rfl)), hzβ₁⟩
        · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp (hEγ_cov.symm.subset hzγ)
          exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_left _
            (Finset.mem_union_right _ he))), hze⟩
        · exact ⟨range β₂, (hmem_Eall _).mpr (Or.inr (Or.inr rfl)), hzβ₂⟩
      · obtain ⟨j, hjH, hze'⟩ := mem_iUnion₂.mp hzH
        obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hze'
        exact ⟨e, (hmem_Eall e).mpr (Or.inl (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, hjH, he⟩))), hze⟩
  -- Index `H` by `Fin H.card` to apply `jordanInside_sdiff_filledHulls_props`.
  let eH : Fin H.card ≃ {j : Fin r // j ∈ H} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe H)).symm
  let C_H : Fin H.card → Set ℂ := fun m ↦ ⋃ e ∈ E (eH m).1, e
  have hCH_jord : ∀ m, TauCeti.IsJordanCurve (C_H m) := fun m ↦ hC_jord (eH m).1
  have hCH_in : ∀ m, C_H m ⊆ TauCeti.jordanInside J := fun m ↦ hH_in (eH m).1 (eH m).2
  have hCH_disj : Pairwise fun m n ↦
      Disjoint (TauCeti.filledHull (C_H m)) (TauCeti.filledHull (C_H n)) := fun m n hmn ↦
    hholes_disj (eH m).1 (eH n).1 (hH_ne _ (eH m).2).1 (hH_ne _ (eH n).2).1
      fun hEq ↦ hmn (eH.injective (Subtype.ext hEq))
  have hU_eq_iUnion :
      (⋃ j ∈ H, TauCeti.filledHull (⋃ e ∈ E j, e)) =
        ⋃ m : Fin H.card, TauCeti.filledHull (C_H m) := by
    ext z; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hz⟩ ↦ ⟨eH.symm ⟨j, hj⟩, by simpa [C_H] using hz⟩,
      fun ⟨m, hz⟩ ↦ ⟨(eH m).1, (eH m).2, hz⟩⟩
  have hIn_eq_iUnion :
      (⋃ j ∈ H, TauCeti.jordanInside (⋃ e ∈ E j, e)) =
        ⋃ m : Fin H.card, TauCeti.jordanInside (C_H m) := by
    ext z; simp only [mem_iUnion, exists_prop]
    exact ⟨fun ⟨j, hj, hz⟩ ↦ ⟨eH.symm ⟨j, hj⟩, by simpa [C_H] using hz⟩,
      fun ⟨m, hz⟩ ↦ ⟨(eH m).1, (eH m).2, hz⟩⟩
  have hC_eq_iUnion :
      (⋃ j ∈ H, (⋃ e ∈ E j, e)) = ⋃ m : Fin H.card, C_H m := by
    ext z; constructor
    · intro hz; obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion.mpr ⟨eH.symm ⟨j, hj⟩, by simpa [C_H] using hzj⟩
    · intro hz; obtain ⟨m, hzm⟩ := mem_iUnion.mp hz
      exact mem_iUnion₂.mpr ⟨(eH m).1, (eH m).2, hzm⟩
  obtain ⟨hU_open, hU_bdd, hU_conn, hfr_eq, hcl_eq⟩ :=
    jordanInside_sdiff_filledHulls_props hJ_jord hCH_jord hCH_in hCH_disj
  have hGh_loc' : G_h.locus = J ∪ ⋃ m : Fin H.card, C_H m := by
    rw [hGh_loc, ← hC_eq_iUnion]
  have hCH_fill_in : ∀ m, TauCeti.filledHull (C_H m) ⊆ TauCeti.jordanInside J := fun m ↦
    TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hCH_jord m) hJ_jord
      (TauCeti.jordanStrictlyEncloses_iff.mpr (hCH_in m))
  have hone_sided : ∀ e ∈ G_h.edges, ∀ x ∈ e \ (G_h.verts : Set ℂ),
      x ∉ interior ((TauCeti.jordanInside J \
        ⋃ m : Fin H.card, TauCeti.filledHull (C_H m)) ∪ e) := by
    intro e he x ⟨hxe, _⟩ hx_int
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx_int
    have hsub : ball x δ ⊆ (TauCeti.jordanInside J \
        ⋃ m : Fin H.card, TauCeti.filledHull (C_H m)) ∪ e := hball.trans interior_subset
    have he_loc : e ⊆ J ∪ ⋃ m : Fin H.card, C_H m :=
      hGh_loc' ▸ fun z hz ↦ G_h.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩
    rcases he_loc hxe with hxJ | hxC
    · obtain ⟨w, hwb, hwout⟩ := mem_closure_iff.mp
        (hJ_jord.frontier_jordanOutside.symm.subset hxJ).1
        (ball x δ) isOpen_ball (mem_ball_self hδ)
      rcases hsub hwb with ⟨hwin, -⟩ | hwe
      · exact TauCeti.mem_jordanOutside_iff.mp hwout
          (TauCeti.jordanInside_subset_filledHull J hwin)
      · rcases he_loc hwe with hwJ | hwC
        · exact TauCeti.mem_jordanOutside_iff.mp hwout (TauCeti.subset_filledHull hwJ)
        · obtain ⟨m, hwm⟩ := mem_iUnion.mp hwC
          exact TauCeti.mem_jordanOutside_iff.mp hwout
            (TauCeti.jordanInside_subset_filledHull J (hCH_in m hwm))
    · obtain ⟨m₀, hxm₀⟩ := mem_iUnion.mp hxC
      obtain ⟨w, hwb, hwin⟩ := mem_closure_iff.mp
        ((hCH_jord m₀).frontier_jordanInside.symm.subset hxm₀).1
        (ball x δ) isOpen_ball (mem_ball_self hδ)
      rcases hsub hwb with ⟨-, hwnot⟩ | hwe
      · exact hwnot (mem_iUnion.mpr ⟨m₀, TauCeti.jordanInside_subset_filledHull (C_H m₀) hwin⟩)
      · rcases he_loc hwe with hwJ | hwC
        · exact (TauCeti.mem_jordanInside_iff.mp
            (hCH_fill_in m₀ (TauCeti.jordanInside_subset_filledHull (C_H m₀) hwin))).2 hwJ
        · obtain ⟨m, hwm⟩ := mem_iUnion.mp hwC
          by_cases hEq : m = m₀
          · exact (TauCeti.mem_jordanInside_iff.mp hwin).2 (hEq ▸ hwm)
          · exact disjoint_left.mp (hCH_disj hEq) (TauCeti.subset_filledHull hwm)
              (TauCeti.jordanInside_subset_filledHull (C_H m₀) hwin)
  let D_h : PlanarDomain :=
    { graph := G_h
      region := TauCeti.jordanInside J \ ⋃ m : Fin H.card, TauCeti.filledHull (C_H m)
      isOpen_region := hU_open
      isBounded_region := hU_bdd
      isConnected_region := hU_conn
      frontier_eq := by rw [hfr_eq, hGh_loc']
      one_sided := hone_sided }
  let E_h : Fin (H.card + 1) → Finset (Set ℂ) :=
    Fin.cons (E_α ∪ E_γ ∪ {range β₁, range β₂}) (fun m ↦ E (eH m).1)
  have hEh_0 : (⋃ e ∈ E_h 0, e) = J := by
    change (⋃ e ∈ E_α ∪ E_γ ∪ {range β₁, range β₂}, e) = J
    rw [hJ_eq, ← hEα_cov, ← hEγ_cov]
    ext z; simp only [mem_iUnion, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      mem_union, exists_prop]
    constructor
    · rintro ⟨e, (heα | heγ) | rfl | rfl, hze⟩
      · exact Or.inl (Or.inl (Or.inl ⟨e, heα, hze⟩))
      · exact Or.inl (Or.inr ⟨e, heγ, hze⟩)
      · exact Or.inl (Or.inl (Or.inr hze))
      · exact Or.inr hze
    · rintro (((⟨e, heα, hze⟩ | hzβ₁) | ⟨e, heγ, hze⟩) | hzβ₂)
      · exact ⟨e, Or.inl (Or.inl heα), hze⟩
      · exact ⟨range β₁, Or.inr (Or.inl rfl), hzβ₁⟩
      · exact ⟨e, Or.inl (Or.inr heγ), hze⟩
      · exact ⟨range β₂, Or.inr (Or.inr rfl), hzβ₂⟩
  refine ⟨D_h, E_h, by rw [hU_eq_iUnion], by rw [hcl_eq, hIn_eq_iUnion], hGh_loc,
    fun v ↦ Finset.mem_filter, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.cases ?_ (fun m ↦ hE_ne (eH m).1) i
    exact ⟨range β₁, Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩
  · intro i; refine Fin.cases (fun e he ↦ Finset.mem_union_left _ he)
      (fun m e he ↦ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(eH m).1, (eH m).2, he⟩)) i
  · intro i j hij
    refine Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) (fun m _ ↦ ?_) j)
      (fun m ↦ Fin.cases (fun _ ↦ ?_) (fun n hmn ↦ ?_) j) i hij
    · rw [hEh_0]; rw [disjoint_left]; intro z hzJ hzC
      exact (TauCeti.mem_jordanInside_iff.mp (hCH_in m hzC)).2 hzJ
    · rw [hEh_0]; rw [disjoint_left]; intro z hzC hzJ
      exact (TauCeti.mem_jordanInside_iff.mp (hCH_in m hzC)).2 hzJ
    · exact hC_disj fun hEq ↦ hmn (congrArg Fin.succ (eH.injective (Subtype.ext hEq)))
  · intro i; refine Fin.cases (by rw [hEh_0]; exact hJ_jord) (fun m ↦ hCH_jord m) i
  · intro i
    refine Fin.cases ?_ (fun m ↦ ?_) i
    · rw [hEh_0]
      exact ⟨p₁, hp₁Vh, p₂, hp₂Vh, hp₁₂,
        hJ_eq ▸ Or.inl (Or.inl (Or.inr β₁.source_mem_range)),
        hJ_eq ▸ Or.inr β₂.source_mem_range⟩
    · obtain ⟨v₁, hv₁, v₂, hv₂, hne12, hv₁C, hv₂C⟩ := hC_verts (eH m).1
      exact ⟨v₁, Finset.mem_filter.mpr
          ⟨hv₁, Or.inr (mem_iUnion₂.mpr ⟨(eH m).1, (eH m).2, hv₁C⟩)⟩,
        v₂, Finset.mem_filter.mpr
          ⟨hv₂, Or.inr (mem_iUnion₂.mpr ⟨(eH m).1, (eH m).2, hv₂C⟩)⟩,
        hne12, hv₁C, hv₂C⟩
  · intro e he
    rcases Finset.mem_union.mp he with h1 | h2
    · exact ⟨0, h1⟩
    · obtain ⟨j, hjH, hej⟩ := Finset.mem_biUnion.mp h2
      exact ⟨(eH.symm ⟨j, hjH⟩).succ, by simpa [E_h] using hej⟩
  · rw [hGh_loc']; ext z; constructor
    · rintro (hzJ | hzC)
      · exact mem_iUnion.mpr ⟨0, hEh_0.symm.subset hzJ⟩
      · obtain ⟨m, hzm⟩ := mem_iUnion.mp hzC
        exact mem_iUnion.mpr ⟨m.succ, hzm⟩
    · intro hz; obtain ⟨i, hi⟩ := mem_iUnion.mp hz
      exact Fin.cases (fun h0 ↦ Or.inl (hEh_0.subset h0))
        (fun m hm ↦ Or.inr (mem_iUnion.mpr ⟨m, hm⟩)) i hi

/-! ### 4. Strong Induction on the Number of Boundary Circles -/

private theorem exists_disk_decomp_of_cycle_decomp (r : ℕ) :
    ∀ (D : PlanarDomain) (E : Fin r → Finset (Set ℂ)),
      (∀ i, (E i).Nonempty) →
      (∀ i, E i ⊆ D.graph.edges) →
      (Pairwise fun i j ↦ Disjoint (⋃ e ∈ E i, e) (⋃ e ∈ E j, e)) →
      (∀ i, TauCeti.IsJordanCurve (⋃ e ∈ E i, e)) →
      (∀ i, ∃ v₁ ∈ D.graph.verts, ∃ v₂ ∈ D.graph.verts, v₁ ≠ v₂ ∧
        v₁ ∈ (⋃ e ∈ E i, e) ∧ v₂ ∈ (⋃ e ∈ E i, e)) →
      (∀ e ∈ D.graph.edges, ∃ i, e ∈ E i) →
      (D.graph.locus = ⋃ i : Fin r, ⋃ e ∈ E i, e) →
      Nonempty (PlanarDiskDecomp D) := by
  classical
  refine Nat.strongRecOn r fun r ih D E hE_ne hE_sub hC_disj hC_jord hC_verts _hE_cov hloc ↦ ?_
  let C : Fin r → Set ℂ := fun i ↦ ⋃ e ∈ E i, e
  have hfr : frontier D.region = ⋃ i : Fin r, C i := D.frontier_eq.trans hloc
  obtain ⟨i₀, hU_in₀, hU_out_in, hholes_disj, hU_eq, hcl_eq⟩ :=
    exists_outer_circle_of_domain_circles D.isOpen_region D.isBounded_region
      D.isConnected_region hC_jord hC_disj hfr
  by_cases hother : ∃ i₁ : Fin r, i₁ ≠ i₀
  · -- Inductive case (`r ≥ 2`): split along two disjoint arcs `β₁, β₂` from `C i₀` to `C i₁`.
    obtain ⟨i₁, hi₁_ne⟩ := hother
    obtain ⟨p₁, hp₁V, p₂, hp₂V, hp₁₂, hp₁C₀, hp₂C₀⟩ := hC_verts i₀
    obtain ⟨q₁, hq₁V, q₂, hq₂V, hq₁₂, hq₁C₁, hq₂C₁⟩ := hC_verts i₁
    have hball_circle : ∀ (i : Fin r) {x : ℂ}, x ∈ C i →
        ∃ δ > 0, ball x δ ∩ frontier D.region ⊆ C i := by
      intro i x hx
      let others : Set ℂ := ⋃ j : {j : Fin r // j ≠ i}, C j.1
      have ho_closed : IsClosed others :=
        isClosed_iUnion_of_finite fun j ↦ (hC_jord j.1).isCompact.isClosed
      have hx_not : x ∉ others := fun h ↦ by
        obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.mp h
        exact disjoint_left.mp (hC_disj hj) hxj hx
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp ho_closed.isOpen_compl x hx_not
      refine ⟨δ, hδ, fun z ⟨hzb, hzfr⟩ ↦ ?_⟩
      obtain ⟨j, hzj⟩ := mem_iUnion.mp (hfr ▸ hzfr)
      by_cases hEq : j = i
      · exact hEq ▸ hzj
      · exact (hball hzb (mem_iUnion.mpr ⟨⟨j, hEq⟩, hzj⟩)).elim
    -- Step 1: First crossing arc `β₁ : Path p₁ q₁` in `D.region`.
    obtain ⟨δp₁, hδp₁, hbp₁⟩ := hball_circle i₀ hp₁C₀
    obtain ⟨δq₁, hδq₁, hbq₁⟩ := hball_circle i₁ hq₁C₁
    obtain ⟨β₁, hβ₁, hβ₁_int⟩ := exists_connecting_arc_between_circles
      D.isOpen_region D.isConnected_region (hC_jord i₀) (hC_jord i₁) (hC_disj hi₁_ne.symm)
      hU_in₀ (hU_out_in i₁ hi₁_ne).1 hp₁C₀ hq₁C₁
      (hfr.symm ▸ mem_iUnion.mpr ⟨i₀, hp₁C₀⟩) (hfr.symm ▸ mem_iUnion.mpr ⟨i₁, hq₁C₁⟩)
      hδp₁ hδq₁ hbp₁ hbq₁
    -- Step 2: Second crossing arc `β₂ : Path p₂ q₂` in `W' := D.region \ range β₁`.
    let W' : Set ℂ := D.region \ range β₁
    have hβ₁_closed : IsClosed (range β₁) := (isCompact_range β₁.continuous).isClosed
    have hW'_open : IsOpen W' := D.isOpen_region.sdiff hβ₁_closed
    have hW'_conn : IsConnected W' :=
      isConnected_region_sdiff_arc D.isOpen_region hC_jord hC_disj hfr
        hi₁_ne hU_in₀ (fun j hj ↦ (hU_out_in j hj).1) hp₁C₀ hp₂C₀ hp₁₂ hq₁C₁ hβ₁ hβ₁_int
    have hβ₁_inter_fr : range β₁ ∩ frontier D.region ⊆ ({p₁, q₁} : Set ℂ) := by
      rintro z ⟨⟨t, rfl⟩, hzfr⟩
      by_cases ht0 : t = 0
      · exact Or.inl (ht0 ▸ β₁.source)
      · by_cases ht1 : t = 1
        · exact Or.inr (ht1 ▸ β₁.target)
        · exfalso
          exact (D.isOpen_region.frontier_eq.subset hzfr).2
            (hβ₁_int ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
              lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
    have hfr_W'_sub : frontier W' ⊆ frontier D.region ∪ range β₁ := by
      rw [hW'_open.frontier_eq]
      intro z ⟨hcl, hnot⟩
      have hclD : z ∈ closure D.region := closure_mono sdiff_subset hcl
      by_cases hzβ : z ∈ range β₁
      · exact Or.inr hzβ
      · exact Or.inl (D.isOpen_region.frontier_eq.symm.subset ⟨hclD, fun hD ↦ hnot ⟨hD, hzβ⟩⟩)
    have hball_W' : ∀ (i : Fin r) {x : ℂ}, x ∈ C i → x ∉ range β₁ →
        x ∈ frontier W' ∧ ∃ δ > 0, ball x δ ∩ frontier W' ⊆ C i := by
      intro i x hx hxnotβ
      obtain ⟨δ₁, hδ₁, hb₁⟩ := hball_circle i hx
      obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.isOpen_iff.mp hβ₁_closed.isOpen_compl x hxnotβ
      let δ := min δ₁ δ₂
      have hδ : 0 < δ := lt_min hδ₁ hδ₂
      have hxfrW : x ∈ frontier W' := by
        rw [hW'_open.frontier_eq]
        refine ⟨?_, fun hW ↦ (D.isOpen_region.frontier_eq.subset
          (hfr.symm ▸ mem_iUnion.mpr ⟨i, hx⟩)).2 hW.1⟩
        rw [_root_.mem_closure_iff]; intro V hV hxV
        have hxclD : x ∈ closure D.region := (hfr.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)).1
        obtain ⟨w, ⟨hwV, hwb⟩, hwD⟩ := mem_closure_iff.mp hxclD
          (V ∩ ball x δ₂) (hV.inter isOpen_ball) ⟨hxV, mem_ball_self hδ₂⟩
        exact ⟨w, hwV, hwD, hb₂ hwb⟩
      refine ⟨hxfrW, δ, hδ, fun z ⟨hzb, hzfr⟩ ↦ ?_⟩
      rcases hfr_W'_sub hzfr with hzD | hzβ
      · exact hb₁ ⟨ball_subset_ball (min_le_left _ _) hzb, hzD⟩
      · exact (hb₂ (ball_subset_ball (min_le_right _ _) hzb) hzβ).elim
    have hp₂_notβ : p₂ ∉ range β₁ := fun h ↦ by
      rcases hβ₁_inter_fr ⟨h, hfr.symm ▸ mem_iUnion.mpr ⟨i₀, hp₂C₀⟩⟩ with hEq | hEq
      · exact hp₁₂.symm hEq
      · exact disjoint_left.mp (hC_disj hi₁_ne.symm) hp₂C₀ (hEq ▸ hq₁C₁)
    have hq₂_notβ : q₂ ∉ range β₁ := fun h ↦ by
      rcases hβ₁_inter_fr ⟨h, hfr.symm ▸ mem_iUnion.mpr ⟨i₁, hq₂C₁⟩⟩ with hEq | hEq
      · exact disjoint_left.mp (hC_disj hi₁_ne.symm) (hEq ▸ hp₁C₀) hq₂C₁
      · exact hq₁₂.symm hEq
    obtain ⟨hp₂_frW, δp₂, hδp₂, hbp₂⟩ := hball_W' i₀ hp₂C₀ hp₂_notβ
    obtain ⟨hq₂_frW, δq₂, hδq₂, hbq₂⟩ := hball_W' i₁ hq₂C₁ hq₂_notβ
    obtain ⟨β₂, hβ₂, hβ₂_intW⟩ := exists_connecting_arc_between_circles
      hW'_open hW'_conn (hC_jord i₀) (hC_jord i₁) (hC_disj hi₁_ne.symm)
      (sdiff_subset.trans hU_in₀) (sdiff_subset.trans (hU_out_in i₁ hi₁_ne).1)
      hp₂C₀ hq₂C₁ hp₂_frW hq₂_frW hδp₂ hδq₂ hbp₂ hbq₂
    have hβ₂_int : β₂ '' Ioo (0 : I) 1 ⊆ D.region := fun z hz ↦ (hβ₂_intW hz).1
    have hβ_disj : Disjoint (range β₁) (range β₂) := by
      rw [disjoint_left]; rintro z hz1 ⟨t, rfl⟩
      by_cases ht0 : t = 0
      · rw [ht0, β₂.source] at hz1; exact hp₂_notβ hz1
      · by_cases ht1 : t = 1
        · rw [ht1, β₂.target] at hz1; exact hq₂_notβ hz1
        · exact (hβ₂_intW ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
            lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩).2 hz1
    -- Step 3: Split `C i₀` into `α₁, α₂` and `C i₁` into `γ₁, γ₂`, and apply annulus splitting.
    obtain ⟨α₁, α₂, hα₁, hα₂, hα_u, hα_i, hα_dich⟩ :=
      exists_two_arcs_of_cycle_verts D.graph (hE_sub i₀) (hC_jord i₀) hp₁V hp₂V hp₁₂ hp₁C₀ hp₂C₀
    obtain ⟨γ₁, γ₂, hγ₁, hγ₂, hγ_u, hγ_i, hγ_dich⟩ :=
      exists_two_arcs_of_cycle_verts D.graph (hE_sub i₁) (hC_jord i₁) hq₁V hq₂V hq₁₂ hq₁C₁ hq₂C₁
    have hU_sub_ann : D.region ⊆ TauCeti.jordanInside (C i₀) \ TauCeti.filledHull (C i₁) :=
      fun z hz ↦ ⟨hU_in₀ hz, TauCeti.mem_jordanOutside_iff.mp ((hU_out_in i₁ hi₁_ne).1 hz)⟩
    obtain ⟨γA, γB, hγ_case, hJA_jord, hJB_jord, hJAB_disj, hJAB_inter,
        hJA_sub, hJB_sub, hann_split, hcl_split⟩ :=
      exists_annulus_jordan_split (hC_jord i₀) (hC_jord i₁) (hU_out_in i₁ hi₁_ne).2
        hp₁₂ hq₁₂ hα₁ hα₂ hα_u hα_i hγ₁ hγ₂ hγ_u hγ_i hβ₁ hβ₂ hβ_disj
        (hβ₁_int.trans hU_sub_ann) (hβ₂_int.trans hU_sub_ann)
    set J_A : Set ℂ := range α₁ ∪ range β₁ ∪ range γA ∪ range β₂
    set J_B : Set ℂ := range α₂ ∪ range β₁ ∪ range γB ∪ range β₂
    obtain ⟨E_α₁, E_α₂, hEα₁_sub, hEα₂_sub, _, _, hEα₁_cov, hEα₂_cov⟩ :=
      edge_partition_of_jordan_arcs D.graph (hE_sub i₀) hp₁V hp₂V hα₁ hα₂ hα_u hα_i hα_dich
    obtain ⟨E_γ₁, E_γ₂, hEγ₁_sub, hEγ₂_sub, _, _, hEγ₁_cov, hEγ₂_cov⟩ :=
      edge_partition_of_jordan_arcs D.graph (hE_sub i₁) hq₁V hq₂V hγ₁ hγ₂ hγ_u hγ_i hγ_dich
    obtain ⟨E_γA, E_γB, hEγA_sub, hEγB_sub, hEγA_cov, hEγB_cov⟩ :
        ∃ E_γA E_γB : Finset (Set ℂ),
          E_γA ⊆ E i₁ ∧ E_γB ⊆ E i₁ ∧
          (⋃ e ∈ E_γA, e) = range γA ∧ (⋃ e ∈ E_γB, e) = range γB := by
      rcases hγ_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨E_γ₁, E_γ₂, hEγ₁_sub, hEγ₂_sub, hEγ₁_cov, hEγ₂_cov⟩
      · exact ⟨E_γ₂, E_γ₁, hEγ₂_sub, hEγ₁_sub, hEγ₂_cov, hEγ₁_cov⟩
    -- Step 4: Partition the remaining `r - 2` holes between `J_A` and `J_B`.
    let H_all : Finset (Fin r) := Finset.univ.filter (fun j ↦ j ≠ i₀ ∧ j ≠ i₁)
    have hhole_side : ∀ j ∈ H_all,
        C j ⊆ TauCeti.jordanInside J_A ∨ C j ⊆ TauCeti.jordanInside J_B := by
      intro j hj
      obtain ⟨hj0, hj1⟩ := (Finset.mem_filter.mp hj).2
      have hCj_sub : C j ⊆ TauCeti.jordanInside J_A ∪ TauCeti.jordanInside J_B := by
        rw [← hann_split]; intro z hz
        refine ⟨⟨(hU_out_in j hj0).2 hz, fun h1 ↦
          disjoint_left.mp (hholes_disj j i₁ hj0 hi₁_ne hj1)
            (TauCeti.subset_filledHull hz) h1⟩, ?_⟩
        rintro (hz1 | hz2)
        · rcases hβ₁_inter_fr ⟨hz1, hfr.symm ▸ mem_iUnion.mpr ⟨j, hz⟩⟩ with rfl | rfl
          · exact disjoint_left.mp (hC_disj hj0.symm) hp₁C₀ hz
          · exact disjoint_left.mp (hC_disj hj1.symm) hq₁C₁ hz
        · have hz_end : z ∈ ({p₂, q₂} : Set ℂ) := by
            rcases hz2 with ⟨t, rfl⟩
            by_cases ht0 : t = 0
            · exact Or.inl (ht0 ▸ β₂.source)
            · by_cases ht1 : t = 1
              · exact Or.inr (ht1 ▸ β₂.target)
              · exfalso
                exact (D.isOpen_region.frontier_eq.subset
                  (hfr.symm ▸ mem_iUnion.mpr ⟨j, hz⟩)).2
                    (hβ₂_int ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
                      lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
          rcases hz_end with rfl | rfl
          · exact disjoint_left.mp (hC_disj hj0.symm) hp₂C₀ hz
          · exact disjoint_left.mp (hC_disj hj1.symm) hq₂C₁ hz
      by_contra hnot; push Not at hnot
      obtain ⟨z₁, hz₁, hz₁not⟩ := not_subset.mp hnot.1
      obtain ⟨z₂, hz₂, hz₂not⟩ := not_subset.mp hnot.2
      obtain ⟨w, _, hwA, hwB⟩ := (hC_jord j).isConnected.isPreconnected
        (TauCeti.jordanInside J_A) (TauCeti.jordanInside J_B)
        hJA_jord.isOpen_jordanInside hJB_jord.isOpen_jordanInside hCj_sub
        ⟨z₂, hz₂, (hCj_sub hz₂).resolve_right hz₂not⟩
        ⟨z₁, hz₁, (hCj_sub hz₁).resolve_left hz₁not⟩
      exact disjoint_left.mp hJAB_disj hwA hwB
    let H_A : Finset (Fin r) := H_all.filter (fun j ↦ C j ⊆ TauCeti.jordanInside J_A)
    let H_B : Finset (Fin r) := H_all.filter (fun j ↦ C j ⊆ TauCeti.jordanInside J_B)
    have hHAB_union : H_A ∪ H_B = H_all := by
      ext j; simp only [H_A, H_B, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left,
        fun hj ↦ (hhole_side j hj).elim (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩)⟩
    have hHall_lt : H_all.card + 1 < r := by
      have hsub : H_all ⊆ (Finset.univ.erase i₀).erase i₁ := fun j hj ↦ by
        obtain ⟨hj0, hj1⟩ := (Finset.mem_filter.mp hj).2
        exact Finset.mem_erase.mpr ⟨hj1, Finset.mem_erase.mpr ⟨hj0, Finset.mem_univ j⟩⟩
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ i₁⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin] at hcard_le
      have hr2 : 2 ≤ r := by
        have hlt1 : i₀.1 < r := i₀.2; have hlt2 : i₁.1 < r := i₁.2
        have hne : i₀.1 ≠ i₁.1 := fun h ↦ hi₁_ne (Fin.ext h.symm)
        omega
      omega
    have hHA_lt : H_A.card + 1 < r := lt_of_le_of_lt
      (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) 1) hHall_lt
    have hHB_lt : H_B.card + 1 < r := lt_of_le_of_lt
      (Nat.add_le_add_right (Finset.card_le_card (Finset.filter_subset _ _)) 1) hHall_lt
    have hpq₁ : p₁ ≠ q₁ := fun h ↦ disjoint_left.mp (hC_disj hi₁_ne.symm) hp₁C₀ (h ▸ hq₁C₁)
    have hpq₂ : p₂ ≠ q₂ := fun h ↦ disjoint_left.mp (hC_disj hi₁_ne.symm) hp₂C₀ (h ▸ hq₂C₁)
    -- Step 5: Construct both sub-domains `D_A` and `D_B`, apply IH, and merge along `S`.
    obtain ⟨D_A, E_A, hDA_reg, hDA_cl, hDA_loc, hDA_verts, hDA_edges,
        hEA_ne, hEA_sub, hCA_disj, hCA_jord, hCA_verts, hEA_cov, hlocA⟩ :=
      exists_half_domain_of_annulus_split hE_ne hE_sub hC_disj hC_jord hC_verts hholes_disj
        hp₁V hp₂V hp₁₂ hq₁V hq₂V hβ₁ hβ₂ hβ_disj hβ₁_int hβ₂_int hpq₁ hpq₂
        hEα₁_sub hEγA_sub hEα₁_cov hEγA_cov rfl hJA_jord
        (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    obtain ⟨D_B, E_B, hDB_reg, hDB_cl, hDB_loc, hDB_verts, hDB_edges,
        hEB_ne, hEB_sub, hCB_disj, hCB_jord, hCB_verts, hEB_cov, hlocB⟩ :=
      exists_half_domain_of_annulus_split hE_ne hE_sub hC_disj hC_jord hC_verts hholes_disj
        hp₁V hp₂V hp₁₂ hq₁V hq₂V hβ₁ hβ₂ hβ_disj hβ₁_int hβ₂_int hpq₁ hpq₂
        hEα₂_sub hEγB_sub hEα₂_cov hEγB_cov rfl hJB_jord
        (fun j hj ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2)
        (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    obtain ⟨Δ_A⟩ := ih (H_A.card + 1) hHA_lt D_A E_A hEA_ne hEA_sub hCA_disj hCA_jord
      hCA_verts hEA_cov hlocA
    obtain ⟨Δ_B⟩ := ih (H_B.card + 1) hHB_lt D_B E_B hEB_ne hEB_sub hCB_disj hCB_jord
      hCB_verts hEB_cov hlocB
    -- Verify the seam-merging hypotheses for `S := range β₁ ∪ range β₂`, `V_S := {p₁, p₂, q₁, q₂}`.
    let S : Set ℂ := range β₁ ∪ range β₂
    let V_S : Finset ℂ := {p₁, p₂, q₁, q₂}
    have hfill_inA : ∀ j ∈ H_A, TauCeti.filledHull (C j) ⊆ TauCeti.jordanInside J_A := fun j hj ↦
      TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hC_jord j) hJA_jord
        (TauCeti.jordanStrictlyEncloses_iff.mpr (Finset.mem_filter.mp hj).2)
    have hfill_inB : ∀ j ∈ H_B, TauCeti.filledHull (C j) ⊆ TauCeti.jordanInside J_B := fun j hj ↦
      TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hC_jord j) hJB_jord
        (TauCeti.jordanStrictlyEncloses_iff.mpr (Finset.mem_filter.mp hj).2)
    have hDA_sub_D : D_A.region ⊆ D.region := by
      rw [hDA_reg, hU_eq]; rintro z ⟨hzA, hnotA⟩
      refine ⟨(hJA_sub hzA).1, fun hmem ↦ ?_⟩
      obtain ⟨⟨j, hj0⟩, hzj⟩ := mem_iUnion.mp hmem
      by_cases hj1 : j = i₁
      · exact (hJA_sub hzA).2 (hj1 ▸ hzj)
      · have hjAll : j ∈ H_all := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
        rcases Finset.mem_union.mp (hHAB_union.symm ▸ hjAll) with hjA | hjB
        · exact hnotA (mem_iUnion₂.mpr ⟨j, hjA, hzj⟩)
        · exact disjoint_left.mp hJAB_disj hzA (hfill_inB j hjB hzj)
    have hDB_sub_D : D_B.region ⊆ D.region := by
      rw [hDB_reg, hU_eq]; rintro z ⟨hzB, hnotB⟩
      refine ⟨(hJB_sub hzB).1, fun hmem ↦ ?_⟩
      obtain ⟨⟨j, hj0⟩, hzj⟩ := mem_iUnion.mp hmem
      by_cases hj1 : j = i₁
      · exact (hJB_sub hzB).2 (hj1 ▸ hzj)
      · have hjAll : j ∈ H_all := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
        rcases Finset.mem_union.mp (hHAB_union.symm ▸ hjAll) with hjA | hjB
        · exact disjoint_left.mp hJAB_disj (hfill_inA j hjA hzj) hzB
        · exact hnotB (mem_iUnion₂.mpr ⟨j, hjB, hzj⟩)
    have hfillA_disj_inB : Disjoint (TauCeti.filledHull J_A) (TauCeti.jordanInside J_B) := by
      rw [disjoint_left]; intro z hzA hzB
      have hzS : z ∈ S :=
        hJAB_inter.subset ⟨hzA, TauCeti.jordanInside_subset_filledHull J_B hzB⟩
      exact (TauCeti.mem_jordanInside_iff.mp hzB).2
        (hzS.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) Or.inr)
    have hfillB_disj_inA : Disjoint (TauCeti.filledHull J_B) (TauCeti.jordanInside J_A) := by
      rw [disjoint_left]; intro z hzB hzA
      have hzS : z ∈ S :=
        hJAB_inter.subset ⟨TauCeti.jordanInside_subset_filledHull J_A hzA, hzB⟩
      exact (TauCeti.mem_jordanInside_iff.mp hzA).2
        (hzS.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) Or.inr)
    have hcl_union : closure D.region = closure D_A.region ∪ closure D_B.region := by
      rw [hcl_eq, hDA_cl, hDB_cl]
      ext z; simp only [mem_sdiff, mem_union, mem_iUnion, Subtype.exists, exists_prop]
      constructor
      · rintro ⟨hz0, hnot⟩
        have hnot1 : z ∉ TauCeti.jordanInside (C i₁) := fun h ↦ hnot ⟨i₁, hi₁_ne, h⟩
        rcases hcl_split.subset ⟨hz0, hnot1⟩ with hzA | hzB
        · exact Or.inl ⟨hzA, fun ⟨j, hjA, hzj⟩ ↦
            hnot ⟨j, (Finset.mem_filter.mp (Finset.mem_filter.mp hjA).1).2.1, hzj⟩⟩
        · exact Or.inr ⟨hzB, fun ⟨j, hjB, hzj⟩ ↦
            hnot ⟨j, (Finset.mem_filter.mp (Finset.mem_filter.mp hjB).1).2.1, hzj⟩⟩
      · rintro (⟨hzA, hnotA⟩ | ⟨hzB, hnotB⟩)
        · have hz01 := hcl_split.symm.subset (Or.inl hzA)
          refine ⟨hz01.1, fun ⟨j, hj0, hzj⟩ ↦ ?_⟩
          by_cases hj1 : j = i₁
          · exact hz01.2 (hj1 ▸ hzj)
          · have hjAll : j ∈ H_all := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
            rcases Finset.mem_union.mp (hHAB_union.symm ▸ hjAll) with hjA | hjB
            · exact hnotA ⟨j, hjA, hzj⟩
            · exact disjoint_left.mp hfillA_disj_inB hzA
                (hfill_inB j hjB (TauCeti.jordanInside_subset_filledHull (C j) hzj))
        · have hz01 := hcl_split.symm.subset (Or.inr hzB)
          refine ⟨hz01.1, fun ⟨j, hj0, hzj⟩ ↦ ?_⟩
          by_cases hj1 : j = i₁
          · exact hz01.2 (hj1 ▸ hzj)
          · have hjAll : j ∈ H_all := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
            rcases Finset.mem_union.mp (hHAB_union.symm ▸ hjAll) with hjA | hjB
            · exact disjoint_left.mp hfillB_disj_inA hzB
                (hfill_inA j hjA (TauCeti.jordanInside_subset_filledHull (C j) hzj))
            · exact hnotB ⟨j, hjB, hzj⟩
    have hcl_inter : closure D_A.region ∩ closure D_B.region = S := by
      rw [hDA_cl, hDB_cl]
      refine Subset.antisymm (fun z ⟨⟨hzA, _⟩, ⟨hzB, _⟩⟩ ↦ hJAB_inter.subset ⟨hzA, hzB⟩) ?_
      intro z hzS
      have hzAB : z ∈ TauCeti.filledHull J_A ∩ TauCeti.filledHull J_B := hJAB_inter.symm.subset hzS
      refine ⟨⟨hzAB.1, fun hmem ↦ ?_⟩, ⟨hzAB.2, fun hmem ↦ ?_⟩⟩
      · obtain ⟨j, hjA, hzj⟩ := mem_iUnion₂.mp hmem
        exact disjoint_left.mp hfillB_disj_inA hzAB.2
          (hfill_inA j hjA (TauCeti.jordanInside_subset_filledHull (C j) hzj))
      · obtain ⟨j, hjB, hzj⟩ := mem_iUnion₂.mp hmem
        exact disjoint_left.mp hfillA_disj_inB hzAB.1
          (hfill_inB j hjB (TauCeti.jordanInside_subset_filledHull (C j) hzj))
    have hS_sub_A : S ⊆ D_A.graph.locus := fun z hzS ↦ hDA_loc.symm ▸
      Or.inl (hzS.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) Or.inr)
    have hS_sub_B : S ⊆ D_B.graph.locus := fun z hzS ↦ hDB_loc.symm ▸
      Or.inl (hzS.elim (fun h ↦ Or.inl (Or.inl (Or.inr h))) Or.inr)
    have hVS_sub_of : ∀ (D_h : PlanarDomain) (L_h : Set ℂ),
        D_h.graph.locus = L_h → S ⊆ D_h.graph.locus →
        (∀ v, v ∈ D_h.graph.verts ↔ v ∈ D.graph.verts ∧ v ∈ L_h) →
        V_S ⊆ D_h.graph.verts := by
      intro D_h L_h hloc_h hS_h hv_h v hv
      rw [hv_h]
      simp only [V_S, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨hp₁V, hloc_h ▸ hS_h (Or.inl β₁.source_mem_range)⟩
      · exact ⟨hp₂V, hloc_h ▸ hS_h (Or.inr β₂.source_mem_range)⟩
      · exact ⟨hq₁V, hloc_h ▸ hS_h (Or.inl β₁.target_mem_range)⟩
      · exact ⟨hq₂V, hloc_h ▸ hS_h (Or.inr β₂.target_mem_range)⟩
    have hVS_sub_A : V_S ⊆ D_A.graph.verts := hVS_sub_of D_A _ hDA_loc hS_sub_A hDA_verts
    have hVS_sub_B : V_S ⊆ D_B.graph.verts := hVS_sub_of D_B _ hDB_loc hS_sub_B hDB_verts
    have hS_int : S \ (V_S : Set ℂ) ⊆ D.region := by
      rintro z ⟨hzS, hznotV⟩
      simp only [V_S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
        mem_singleton_iff, not_or] at hznotV
      rcases hzS with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · have ht0 : t ≠ 0 := fun h ↦ hznotV.1 (h ▸ β₁.source)
        have ht1 : t ≠ 1 := fun h ↦ hznotV.2.2.1 (h ▸ β₁.target)
        exact hβ₁_int ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
      · have ht0 : t ≠ 0 := fun h ↦ hznotV.2.1 (h ▸ β₂.source)
        have ht1 : t ≠ 1 := fun h ↦ hznotV.2.2.2 (h ▸ β₂.target)
        exact hβ₂_int ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
    have hG_loc_sub : D.graph.locus ⊆ D_A.graph.locus ∪ D_B.graph.locus := by
      rw [hloc, hDA_loc, hDB_loc]; intro z hz
      obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
      by_cases hj0 : j = i₀
      · subst hj0
        rcases hα_u.symm.subset hzj with h1 | h2
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl h2))))
      · by_cases hj1 : j = i₁
        · subst hj1
          have hγAB_u : range γA ∪ range γB = C j := by
            rcases hγ_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hγ_u
            · rw [union_comm]; exact hγ_u
          rcases hγAB_u.symm.subset hzj with h1 | h2
          · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
          · exact Or.inr (Or.inl (Or.inl (Or.inr h2)))
        · have hjAll : j ∈ H_all := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0, hj1⟩
          rcases Finset.mem_union.mp (hHAB_union.symm ▸ hjAll) with hjA | hjB
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j, hjA, hzj⟩))
          · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨j, hjB, hzj⟩))
    have hV_orig : D.graph.verts ⊆ D_A.graph.verts ∪ D_B.graph.verts := by
      intro v hv
      rcases hG_loc_sub (D.graph.verts_subset_locus hv) with hvA | hvB
      · exact Finset.mem_union_left _ ((hDA_verts v).mpr ⟨hv, hDA_loc ▸ hvA⟩)
      · exact Finset.mem_union_right _ ((hDB_verts v).mpr ⟨hv, hDB_loc ▸ hvB⟩)
    have hS_inter_loc : S ∩ D.graph.locus ⊆ (V_S : Set ℂ) := by
      rintro z ⟨hzS, hzloc⟩
      have hzfr : z ∈ frontier D.region := D.frontier_eq.symm ▸ hzloc
      simp only [V_S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
      rcases hzS with hz1 | hz2
      · rcases hβ₁_inter_fr ⟨hz1, hzfr⟩ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (Or.inl rfl))
      · rcases hz2 with ⟨t, rfl⟩
        by_cases ht0 : t = 0
        · exact Or.inr (Or.inl (ht0 ▸ β₂.source))
        · by_cases ht1 : t = 1
          · exact Or.inr (Or.inr (Or.inr (ht1 ▸ β₂.target)))
          · exfalso
            exact (D.isOpen_region.frontier_eq.subset hzfr).2
              (hβ₂_int ⟨t, ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0),
                lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩)
    have hE_dich_of : ∀ (D_h : PlanarDomain) (E_αh E_γh : Finset (Set ℂ)) (H_h : Finset (Fin r)),
        D_h.graph.edges = E_αh ∪ E_γh ∪ {range β₁, range β₂} ∪ H_h.biUnion E →
        E_αh ⊆ E i₀ → E_γh ⊆ E i₁ → V_S ⊆ D_h.graph.verts →
        ∀ e ∈ D_h.graph.edges,
          e ⊆ S ∨ (Disjoint (e \ (D_h.graph.verts : Set ℂ)) S ∧ ∃ e₀ ∈ D.graph.edges, e ⊆ e₀) := by
      intro D_h E_αh E_γh H_h hE_h hα_h hγ_h hVS_h e he
      rw [hE_h] at he
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at he
      have horig : e ∈ D.graph.edges →
          Disjoint (e \ (D_h.graph.verts : Set ℂ)) S ∧ ∃ e₀ ∈ D.graph.edges, e ⊆ e₀ := by
        intro heD; refine ⟨?_, e, heD, Subset.rfl⟩
        rw [disjoint_left]; rintro z ⟨hze, hznotV⟩ hzS
        exact hznotV (hVS_h (hS_inter_loc ⟨hzS,
          D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, heD, hze⟩⟩))
      rcases he with ((heα | heγ) | rfl | rfl) | heH
      · exact Or.inr (horig (hE_sub i₀ (hα_h heα)))
      · exact Or.inr (horig (hE_sub i₁ (hγ_h heγ)))
      · exact Or.inl subset_union_left
      · exact Or.inl subset_union_right
      · obtain ⟨j, _, hej⟩ := Finset.mem_biUnion.mp heH
        exact Or.inr (horig (hE_sub j hej))
    exact PlanarDiskDecomp.merge_along_seam
      (hJAB_disj.mono (hDA_reg ▸ sdiff_subset) (hDB_reg ▸ sdiff_subset))
      hDA_sub_D hDB_sub_D hcl_union hcl_inter hS_sub_A hS_sub_B hVS_sub_A hS_int
      hV_orig hG_loc_sub
      (hE_dich_of D_A E_α₁ E_γA H_A hDA_edges hEα₁_sub hEγA_sub hVS_sub_A)
      (hE_dich_of D_B E_α₂ E_γB H_B hDB_edges hEα₂_sub hEγB_sub hVS_sub_B) Δ_A Δ_B
  · -- Base case (`r = 1`): `D.region = jordanInside (C i₀)`, single-cell disk decomposition!
    push Not at hother
    have hloc0 : D.graph.locus = C i₀ := by
      rw [hloc]; ext z
      exact ⟨fun hz ↦ by obtain ⟨i, hi⟩ := mem_iUnion.mp hz; exact hother i ▸ hi,
        fun hz ↦ mem_iUnion.mpr ⟨i₀, hz⟩⟩
    have hU0 : D.region = TauCeti.jordanInside (C i₀) := by
      rw [hU_eq]; ext z; simp only [mem_sdiff, mem_iUnion, Subtype.exists]
      exact ⟨And.left, fun hz ↦ ⟨hz, fun ⟨j, hj, _⟩ ↦ hj (hother j)⟩⟩
    have hcl0 : closure D.region = TauCeti.filledHull (C i₀) := by
      rw [hcl_eq]; ext z; simp only [mem_sdiff, mem_iUnion, Subtype.exists]
      exact ⟨And.left, fun hz ↦ ⟨hz, fun ⟨j, hj, _⟩ ↦ hj (hother j)⟩⟩
    refine ⟨{
      graph := D.graph
      cells := {TauCeti.filledHull (C i₀)}
      verts_subset := Subset.rfl
      locus_subset := Subset.rfl
      locus_subset_closure := D.frontier_eq ▸ frontier_subset_closure
      edge_dichotomy := fun e he ↦ Or.inl ⟨e, he, Subset.rfl⟩
      cells_cover := by simp [hcl0]
      cell_jordan := fun K hK ↦ by
        rw [Finset.mem_singleton.mp hK]
        refine ⟨C i₀, hC_jord i₀, rfl, hloc0.symm.subset,
          fun e he ↦ Or.inl (hloc0 ▸ fun z hz ↦
            D.graph.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hz⟩),
          hC_verts i₀, hU0.symm.subset, ?_⟩
        rw [hloc0, disjoint_left]
        intro z hz1 hz2; exact (TauCeti.mem_jordanInside_iff.mp hz1).2 hz2
      cell_disj := fun K₁ hK₁ K₂ hK₂ hne ↦
        (hne ((Finset.mem_singleton.mp hK₁).trans (Finset.mem_singleton.mp hK₂).symm)).elim
      boundary_edge_unique_cell := fun e he _ ↦
        ⟨TauCeti.filledHull (C i₀), ⟨Finset.mem_singleton_self _, fun z hz ↦
          TauCeti.subset_filledHull (hloc0 ▸ D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e, he, hz⟩)⟩,
          fun K' ⟨hK', _⟩ ↦ Finset.mem_singleton.mp hK'⟩
      interior_edge_two_cells := fun e he he_int ↦ by
        exfalso
        obtain ⟨z, hze, hzV⟩ := D.graph.edge_sdiff_verts_nonempty he
        exact (D.isOpen_region.frontier_eq.subset
          (D.frontier_eq ▸ D.graph.locus_def.symm ▸
            mem_iUnion₂.mpr ⟨e, he, hze⟩)).2 (he_int ⟨hze, hzV⟩) }⟩

public section

/-- Every 2-regular `PlanarDomain` (every boundary vertex has degree 2 in `D.graph`) admits a
`PlanarDiskDecomp`. -/
theorem PlanarDomain.exists_disk_decomp_of_two_regular (D : PlanarDomain)
    (hdeg : ∀ v ∈ D.graph.verts, D.graph.degree v = 2) :
    Nonempty (PlanarDiskDecomp D) := by
  obtain ⟨r, E, hE_ne, hE_sub, hC_disj, hC_jord, hC_verts, hE_cov, hloc⟩ :=
    exists_cycle_decomposition_of_deg_two D.graph hdeg
  exact exists_disk_decomp_of_cycle_decomp r D E hE_ne hE_sub hC_disj hC_jord hC_verts hE_cov hloc

end

end Homeomorph.MappingClassGroup
