module

public import PaperLib.Topology.SurfaceMappingClass.PlanarAnnulusSplit

import PaperLib.Topology.JordanCurve.Enclosure
import PaperLib.Topology.JordanCurve.ThetaCurve.Basic
import PaperLib.Topology.JordanCurve.ThetaCurve.Crosscut
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Basic
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.JordanCurve.Path

/-!
# Annulus Jordan Splitting and Multi-Hole Jordan Regions

This module provides the geometric building blocks shared by Phase 2 (2-regular annulus splitting)
and Phase 1 (corner-chopping):

1. `Homeomorph.MappingClassGroup.exists_annulus_jordan_split`: two disjoint connecting arcs
   `β₁, β₂` between an outer Jordan curve `C₀` and an inner Jordan curve `C₁` split the annulus
   `jordanInside C₀ \ filledHull C₁` into the disjoint insides of two Jordan curves `J_A, J_B`
   whose filled hulls meet solely along `range β₁ ∪ range β₂`.
2. `Homeomorph.MappingClassGroup.jordanInside_sdiff_filledHulls_props` and
   `Homeomorph.MappingClassGroup.one_sided_of_jordan_region`: openness, boundedness, connectivity,
   frontier, closure, and one-sidedness for a Jordan inside minus finitely many pairwise-disjoint
   inner filled hulls.
-/

public section

open Bornology Function Metric Set Topology
open scoped unitInterval

namespace Homeomorph.MappingClassGroup

/-! ### 1. Double-Arc Annulus Jordan Splitting -/

private lemma annulus_jordan_split_step {C₀ C₁ : Set ℂ}
    (hC₀_disj_C₁ : Disjoint C₀ C₁)
    {p₁ p₂ q₁ q₂ : ℂ}
    {α_out α_in : Path p₁ p₂} (hαi : Injective α_in)
    (hα_u : range α_out ∪ range α_in = C₀)
    {γ₁ γ₂ : Path q₁ q₂} (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂)
    (hγ_union : range γ₁ ∪ range γ₂ = C₁) (hγ_inter : range γ₁ ∩ range γ₂ = {q₁, q₂})
    {β₁ : Path p₁ q₁} {β₂ : Path p₂ q₂} (hβ₂ : Injective β₂)
    (hβ_disj : Disjoint (range β₁) (range β₂))
    (hβ₁_inter_C₀ : range β₁ ∩ C₀ = {p₁}) (hβ₂_inter_C₀ : range β₂ ∩ C₀ = {p₂})
    (hβ₁_inter_C₁ : range β₁ ∩ C₁ = {q₁}) (hβ₂_inter_C₁ : range β₂ ∩ C₁ = {q₂})
    (hβ₁_symm_inj : Injective β₁.symm) (hβ₁_symm_range : range β₁.symm = range β₁)
    {δ₁ : Path p₁ p₂} (hδ₁_range : range δ₁ = range β₁ ∪ range γ₁ ∪ range β₂)
    (hJKo : TauCeti.IsJordanCurve (range α_out ∪ range δ₁))
    (hdisj_oi : Disjoint (TauCeti.jordanInside (range α_out ∪ range δ₁))
      (TauCeti.jordanInside (range α_in ∪ range δ₁)))
    (hunion_oi : TauCeti.jordanInside C₀ \ range δ₁ =
      TauCeti.jordanInside (range α_out ∪ range δ₁) ∪
        TauCeti.jordanInside (range α_in ∪ range δ₁))
    (hfill_oi : TauCeti.filledHull C₀ =
      TauCeti.filledHull (range α_out ∪ range δ₁) ∪ TauCeti.filledHull (range α_in ∪ range δ₁))
    (hinter_oi : TauCeti.filledHull (range α_out ∪ range δ₁) ∩
      TauCeti.filledHull (range α_in ∪ range δ₁) = range δ₁)
    (hγ₂_in_Ki : γ₂ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside (range α_in ∪ range δ₁)) :
    let J_out := range α_out ∪ range β₁ ∪ range γ₁ ∪ range β₂
    let J_in := range α_in ∪ range β₁ ∪ range γ₂ ∪ range β₂
    TauCeti.IsJordanCurve J_out ∧ TauCeti.IsJordanCurve J_in ∧
    Disjoint (TauCeti.jordanInside J_out) (TauCeti.jordanInside J_in) ∧
    TauCeti.filledHull J_out ∩ TauCeti.filledHull J_in = range β₁ ∪ range β₂ ∧
    TauCeti.jordanInside J_out ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ ∧
    TauCeti.jordanInside J_in ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ ∧
    (TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁) \ (range β₁ ∪ range β₂) =
      TauCeti.jordanInside J_out ∪ TauCeti.jordanInside J_in ∧
    TauCeti.filledHull C₀ \ TauCeti.jordanInside C₁ =
      TauCeti.filledHull J_out ∪ TauCeti.filledHull J_in := by
  intro J_out J_in
  set Ko : Set ℂ := range α_out ∪ range δ₁
  set Ki : Set ℂ := range α_in ∪ range δ₁
  have hβ₁s_αi : range β₁.symm ∩ range α_in = {p₁} := by
    rw [hβ₁_symm_range]
    exact Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hβ₁_inter_C₀.subset ⟨h1, hα_u ▸ Or.inr h2⟩)
      (singleton_subset_iff.mpr ⟨β₁.source_mem_range, α_in.source_mem_range⟩)
  have hβ₁sαi_inj : Injective (β₁.symm.trans α_in) :=
    injective_trans_of_inter_eq_singleton hβ₁_symm_inj hαi hβ₁s_αi
  have hβ₁sαi_β₂ : range (β₁.symm.trans α_in) ∩ range β₂ = {p₂} := by
    rw [Path.trans_range, hβ₁_symm_range]
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨Or.inr α_in.target_mem_range, β₂.source_mem_range⟩)
    rintro z ⟨h1 | h2, h3⟩
    · exact (disjoint_left.mp hβ_disj h1 h3).elim
    · exact hβ₂_inter_C₀.subset ⟨h3, hα_u ▸ Or.inr h2⟩
  let η : Path q₁ q₂ := (β₁.symm.trans α_in).trans β₂
  have hη_inj : Injective η := injective_trans_of_inter_eq_singleton hβ₁sαi_inj hβ₂ hβ₁sαi_β₂
  have hη_range : range η = range β₁ ∪ range α_in ∪ range β₂ := by
    simp only [η, Path.trans_range, hβ₁_symm_range]
  have hη_inter_C₁ : range η ∩ C₁ = {q₁, q₂} := by
    rw [hη_range]
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨Or.inl (Or.inl β₁.target_mem_range), hγ_union ▸ Or.inl γ₁.source_mem_range⟩
      · exact ⟨Or.inr β₂.target_mem_range, hγ_union ▸ Or.inl γ₁.target_mem_range⟩)
    rintro z ⟨(h1 | h2) | h3, hz1⟩
    · exact Or.inl (mem_singleton_iff.mp (hβ₁_inter_C₁.subset ⟨h1, hz1⟩))
    · exact (disjoint_left.mp hC₀_disj_C₁ (hα_u ▸ Or.inr h2) hz1).elim
    · exact Or.inr (mem_singleton_iff.mp (hβ₂_inter_C₁.subset ⟨h3, hz1⟩))
  have htriad₂ : TauCeti.IsThetaTriad γ₁ γ₂ η :=
    TauCeti.isThetaTriad_iff.mpr ⟨hγ₁, hγ₂, hη_inj, hγ_inter,
      Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hη_inter_C₁.subset ⟨h2, hγ_union ▸ Or.inr h1⟩) (by
        rintro z (rfl | rfl)
        · exact ⟨γ₂.source_mem_range, η.source_mem_range⟩
        · exact ⟨γ₂.target_mem_range, η.target_mem_range⟩),
      Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hη_inter_C₁.subset ⟨h2, hγ_union ▸ Or.inl h1⟩) (by
        rintro z (rfl | rfl)
        · exact ⟨γ₁.source_mem_range, η.source_mem_range⟩
        · exact ⟨γ₁.target_mem_range, η.target_mem_range⟩)⟩
  have hKi_eq : range γ₁ ∪ range η = Ki := by
    simp only [Ki, hδ₁_range, hη_range]; ext z; simp only [mem_union]; tauto
  have hJo_eq : J_out = Ko := by
    simp only [J_out, Ko, hδ₁_range]; ext z; simp only [mem_union]; tauto
  have hJi_eq : J_in = range η ∪ range γ₂ := by
    simp only [J_in, hη_range]; ext z; simp only [mem_union]; tauto
  have hγ₂_cross : γ₂ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range γ₁ ∪ range η) \ (range γ₁ ∪ range η) := by
    rw [hKi_eq]; intro z hz
    exact TauCeti.mem_jordanInside_iff.mp (hγ₂_in_Ki hz)
  have hJJin : TauCeti.IsJordanCurve J_in := hJi_eq ▸ htriad₂.symm₂₃.isJordanCurve_union_mid
  have hC₁_Jin_disj : Disjoint (TauCeti.jordanInside C₁) (TauCeti.jordanInside J_in) := by
    have h := htriad₂.disjoint_inside_of_crosscut hγ₂_cross
    rw [hγ_union, ← hJi_eq] at h
    rw [disjoint_left] at h ⊢
    intro z h1 h2
    exact h (TauCeti.mem_jordanInside_iff.mp h1) (TauCeti.mem_jordanInside_iff.mp h2)
  have hKi_sdiff : TauCeti.jordanInside Ki \ range γ₂ =
      TauCeti.jordanInside C₁ ∪ TauCeti.jordanInside J_in := by
    have h := htriad₂.inside_sdiff_range_eq_union_of_crosscut hγ₂_cross
    rw [hKi_eq, hγ_union, ← hJi_eq] at h
    ext z
    have hz := eq_iff_iff.mp (congrArg (z ∈ ·) h)
    simp only [mem_sdiff, mem_union, TauCeti.mem_jordanInside_iff] at hz ⊢
    exact hz
  have hKi_fill : TauCeti.filledHull Ki = TauCeti.filledHull C₁ ∪ TauCeti.filledHull J_in := by
    have h := htriad₂.filledHull_eq_union_of_crosscut hγ₂_cross
    rw [hKi_eq, hγ_union, ← hJi_eq] at h; exact h
  have hC₁_Jin_inter : TauCeti.filledHull C₁ ∩ TauCeti.filledHull J_in = range γ₂ := by
    have h := htriad₂.filledHull_inter_filledHull_of_crosscut hγ₂_cross
    rw [hγ_union, ← hJi_eq] at h; exact h
  have hJin_sub_Ki : TauCeti.jordanInside J_in ⊆ TauCeti.jordanInside Ki := fun z hz ↦
    (hKi_sdiff.symm.subset (Or.inr hz)).1
  have hC₁_in_Ki : TauCeti.jordanInside C₁ ⊆ TauCeti.jordanInside Ki := fun z hz ↦
    (hKi_sdiff.symm.subset (Or.inl hz)).1
  have hJo_disj_Jin : Disjoint (TauCeti.jordanInside J_out) (TauCeti.jordanInside J_in) :=
    hJo_eq ▸ hdisj_oi.mono_right hJin_sub_Ki
  have hJo_sub : TauCeti.jordanInside J_out ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ := by
    rw [hJo_eq]; intro z hz
    have hz0 : z ∈ TauCeti.jordanInside C₀ := (hunion_oi.symm.subset (Or.inl hz)).1
    refine ⟨hz0, fun hfill ↦ ?_⟩
    by_cases hzC₁ : z ∈ C₁
    · rcases hγ_union.symm.subset hzC₁ with h1 | h2
      · exact (TauCeti.mem_jordanInside_iff.mp hz).2 (Or.inr (hδ₁_range ▸ Or.inl (Or.inr h1)))
      · rcases h2 with ⟨t, rfl⟩
        by_cases ht0 : t = 0
        · rw [ht0, γ₂.source] at hz
          exact (TauCeti.mem_jordanInside_iff.mp hz).2
            (Or.inr (hδ₁_range ▸ Or.inl (Or.inr γ₁.source_mem_range)))
        · by_cases ht1 : t = 1
          · rw [ht1, γ₂.target] at hz
            exact (TauCeti.mem_jordanInside_iff.mp hz).2
              (Or.inr (hδ₁_range ▸ Or.inl (Or.inr γ₁.target_mem_range)))
          · have ht_ioo : t ∈ Ioo (0 : I) 1 :=
              ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
            exact disjoint_left.mp hdisj_oi hz (hγ₂_in_Ki ⟨t, ht_ioo, rfl⟩)
    · exact disjoint_left.mp hdisj_oi hz
        (hC₁_in_Ki (TauCeti.mem_jordanInside_iff.mpr ⟨hfill, hzC₁⟩))
  have hJi_sub : TauCeti.jordanInside J_in ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ := by
    intro z hz
    have hzKi : z ∈ TauCeti.jordanInside Ki := hJin_sub_Ki hz
    have hz0 : z ∈ TauCeti.jordanInside C₀ := (hunion_oi.symm.subset (Or.inr hzKi)).1
    refine ⟨hz0, fun hfill ↦ ?_⟩
    by_cases hzC₁ : z ∈ C₁
    · rcases hγ_union.symm.subset hzC₁ with h1 | h2
      · exact (hunion_oi.symm.subset (Or.inr hzKi)).2 (hδ₁_range ▸ Or.inl (Or.inr h1))
      · exact (hKi_sdiff.symm.subset (Or.inr hz)).2 h2
    · exact disjoint_left.mp hC₁_Jin_disj (TauCeti.mem_jordanInside_iff.mpr ⟨hfill, hzC₁⟩) hz
  have hfill_inter : TauCeti.filledHull J_out ∩ TauCeti.filledHull J_in = range β₁ ∪ range β₂ := by
    refine Subset.antisymm ?_ (subset_inter
      (fun z hz ↦ TauCeti.subset_filledHull (by
        rcases hz with h1 | h2
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inr h2))
      (fun z hz ↦ TauCeti.subset_filledHull (by
        rcases hz with h1 | h2
        · exact Or.inl (Or.inl (Or.inr h1))
        · exact Or.inr h2)))
    intro z ⟨hzo, hzi⟩
    have hz_Ko : z ∈ TauCeti.filledHull Ko := hJo_eq ▸ hzo
    have hz_Ki : z ∈ TauCeti.filledHull Ki := hKi_fill ▸ Or.inr hzi
    have hz_δ : z ∈ range δ₁ := hinter_oi ▸ ⟨hz_Ko, hz_Ki⟩
    rw [hδ₁_range] at hz_δ
    rcases hz_δ with (h1 | h2) | h3
    · exact Or.inl h1
    · have hzγ₂ : z ∈ range γ₂ :=
        hC₁_Jin_inter ▸ ⟨TauCeti.subset_filledHull (hγ_union ▸ Or.inl h2), hzi⟩
      rcases hγ_inter.subset ⟨h2, hzγ₂⟩ with rfl | rfl
      · exact Or.inl β₁.target_mem_range
      · exact Or.inr β₂.target_mem_range
    · exact Or.inr h3
  have hann_split : (TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁) \ (range β₁ ∪ range β₂) =
      TauCeti.jordanInside J_out ∪ TauCeti.jordanInside J_in := by
    refine Subset.antisymm ?_ (union_subset
      (fun z hz ↦ ⟨hJo_sub hz, fun hβ ↦ (TauCeti.mem_jordanInside_iff.mp hz).2
        (hβ.elim (fun h1 ↦ Or.inl (Or.inl (Or.inr h1))) Or.inr)⟩)
      (fun z hz ↦ ⟨hJi_sub hz, fun hβ ↦ (TauCeti.mem_jordanInside_iff.mp hz).2
        (hβ.elim (fun h1 ↦ Or.inl (Or.inl (Or.inr h1))) Or.inr)⟩))
    intro z ⟨⟨hz0, hz_not_C₁⟩, hz_not_β⟩
    have hz_not_δ : z ∉ range δ₁ := by
      rw [hδ₁_range]; rintro ((h1 | h2) | h3)
      · exact hz_not_β (Or.inl h1)
      · exact hz_not_C₁ (TauCeti.subset_filledHull (hγ_union ▸ Or.inl h2))
      · exact hz_not_β (Or.inr h3)
    rcases hunion_oi.subset ⟨hz0, hz_not_δ⟩ with hKo | hKi
    · exact Or.inl (hJo_eq.symm ▸ hKo)
    · have hz_not_γ₂ : z ∉ range γ₂ := fun h2 ↦
        hz_not_C₁ (TauCeti.subset_filledHull (hγ_union ▸ Or.inr h2))
      rcases hKi_sdiff.subset ⟨hKi, hz_not_γ₂⟩ with hC₁_in' | hJin
      · exact (hz_not_C₁ (TauCeti.jordanInside_subset_filledHull C₁ hC₁_in')).elim
      · exact Or.inr hJin
  have hcl_split : TauCeti.filledHull C₀ \ TauCeti.jordanInside C₁ =
      TauCeti.filledHull J_out ∪ TauCeti.filledHull J_in := by
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · intro z ⟨hz0, hznot⟩
      rcases hfill_oi.subset hz0 with hKo | hKi
      · exact Or.inl (hJo_eq.symm ▸ hKo)
      · rcases hKi_fill.subset hKi with hC₁f | hJif
        · have hzC₁ : z ∈ C₁ := by
            by_contra hn; exact hznot (TauCeti.mem_jordanInside_iff.mpr ⟨hC₁f, hn⟩)
          rcases hγ_union.symm.subset hzC₁ with h1 | h2
          · exact Or.inl (TauCeti.subset_filledHull (Or.inl (Or.inr h1)))
          · exact Or.inr (TauCeti.subset_filledHull (Or.inl (Or.inr h2)))
        · exact Or.inr hJif
    · intro z hz
      have hKo : z ∈ TauCeti.filledHull Ko := hJo_eq ▸ hz
      refine ⟨hfill_oi.symm.subset (Or.inl hKo), fun hC₁z ↦ ?_⟩
      have hKi : z ∈ TauCeti.jordanInside Ki := hC₁_in_Ki hC₁z
      have hz_δ : z ∈ range δ₁ := hinter_oi ▸ ⟨hKo, TauCeti.jordanInside_subset_filledHull Ki hKi⟩
      exact (TauCeti.mem_jordanInside_iff.mp hKi).2 (Or.inr hz_δ)
    · intro z hz
      have hKi : z ∈ TauCeti.filledHull Ki := hKi_fill.symm.subset (Or.inr hz)
      refine ⟨hfill_oi.symm.subset (Or.inr hKi), fun hC₁z ↦ ?_⟩
      have hzγ₂ : z ∈ range γ₂ :=
        hC₁_Jin_inter ▸ ⟨TauCeti.jordanInside_subset_filledHull C₁ hC₁z, hz⟩
      exact (TauCeti.mem_jordanInside_iff.mp hC₁z).2 (hγ_union ▸ Or.inr hzγ₂)
  exact ⟨hJo_eq ▸ hJKo, hJJin, hJo_disj_Jin, hfill_inter, hJo_sub, hJi_sub, hann_split, hcl_split⟩

/-- Two disjoint simple arcs `β₁ : Path p₁ q₁` and `β₂ : Path p₂ q₂` crossing the annulus
between an outer Jordan curve `C₀` and an inner Jordan curve `C₁` (split at `{p₁, p₂}` into
`α₁, α₂` and at `{q₁, q₂}` into `γ₁, γ₂`) form two Jordan curves `J_A, J_B` splitting the open
annulus into `jordanInside J_A ∪ jordanInside J_B` with
`filledHull J_A ∩ filledHull J_B = range β₁ ∪ range β₂`. -/
theorem exists_annulus_jordan_split {C₀ C₁ : Set ℂ}
    (hC₀ : TauCeti.IsJordanCurve C₀) (hC₁ : TauCeti.IsJordanCurve C₁)
    (hC₁_in : C₁ ⊆ TauCeti.jordanInside C₀)
    {p₁ p₂ q₁ q₂ : ℂ} (_hp : p₁ ≠ p₂) (_hq : q₁ ≠ q₂)
    {α₁ α₂ : Path p₁ p₂} (hα₁ : Injective α₁) (hα₂ : Injective α₂)
    (hα_union : range α₁ ∪ range α₂ = C₀) (hα_inter : range α₁ ∩ range α₂ = {p₁, p₂})
    {γ₁ γ₂ : Path q₁ q₂} (hγ₁ : Injective γ₁) (hγ₂ : Injective γ₂)
    (hγ_union : range γ₁ ∪ range γ₂ = C₁) (hγ_inter : range γ₁ ∩ range γ₂ = {q₁, q₂})
    {β₁ : Path p₁ q₁} {β₂ : Path p₂ q₂} (hβ₁ : Injective β₁) (hβ₂ : Injective β₂)
    (hβ_disj : Disjoint (range β₁) (range β₂))
    (hβ₁_int : β₁ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁)
    (hβ₂_int : β₂ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁) :
    ∃ (γA γB : Path q₁ q₂),
      ((γA = γ₁ ∧ γB = γ₂) ∨ (γA = γ₂ ∧ γB = γ₁)) ∧
      let J_A := range α₁ ∪ range β₁ ∪ range γA ∪ range β₂
      let J_B := range α₂ ∪ range β₁ ∪ range γB ∪ range β₂
      TauCeti.IsJordanCurve J_A ∧ TauCeti.IsJordanCurve J_B ∧
      Disjoint (TauCeti.jordanInside J_A) (TauCeti.jordanInside J_B) ∧
      TauCeti.filledHull J_A ∩ TauCeti.filledHull J_B = range β₁ ∪ range β₂ ∧
      TauCeti.jordanInside J_A ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ ∧
      TauCeti.jordanInside J_B ⊆ TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁ ∧
      (TauCeti.jordanInside C₀ \ TauCeti.filledHull C₁) \ (range β₁ ∪ range β₂) =
        TauCeti.jordanInside J_A ∪ TauCeti.jordanInside J_B ∧
      TauCeti.filledHull C₀ \ TauCeti.jordanInside C₁ =
        TauCeti.filledHull J_A ∪ TauCeti.filledHull J_B := by
  have _ := hC₀; have _ := hC₁
  have hC₀_disj_C₁ : Disjoint C₀ C₁ := by
    rw [disjoint_left]; intro z hz0 hz1
    exact (TauCeti.mem_jordanInside_iff.mp (hC₁_in hz1)).2 hz0
  have hβ₁_inter_C₀ : range β₁ ∩ C₀ = {p₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨β₁.source_mem_range, hα_union ▸ Or.inl α₁.source_mem_range⟩)
    rintro z ⟨⟨t, rfl⟩, hz0⟩
    by_cases ht0 : t = 0
    · rw [ht0, β₁.source]; exact mem_singleton_iff.mpr rfl
    · by_cases ht1 : t = 1
      · exfalso; rw [ht1, β₁.target] at hz0
        exact disjoint_left.mp hC₀_disj_C₁ hz0 (hγ_union ▸ Or.inl γ₁.source_mem_range)
      · exfalso
        have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (TauCeti.mem_jordanInside_iff.mp (hβ₁_int ⟨t, ht_ioo, rfl⟩).1).2 hz0
  have hβ₂_inter_C₀ : range β₂ ∩ C₀ = {p₂} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨β₂.source_mem_range, hα_union ▸ Or.inl α₁.target_mem_range⟩)
    rintro z ⟨⟨t, rfl⟩, hz0⟩
    by_cases ht0 : t = 0
    · rw [ht0, β₂.source]; exact mem_singleton_iff.mpr rfl
    · by_cases ht1 : t = 1
      · exfalso; rw [ht1, β₂.target] at hz0
        exact disjoint_left.mp hC₀_disj_C₁ hz0 (hγ_union ▸ Or.inl γ₁.target_mem_range)
      · exfalso
        have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (TauCeti.mem_jordanInside_iff.mp (hβ₂_int ⟨t, ht_ioo, rfl⟩).1).2 hz0
  have hβ₁_inter_C₁ : range β₁ ∩ C₁ = {q₁} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨β₁.target_mem_range, hγ_union ▸ Or.inl γ₁.source_mem_range⟩)
    rintro z ⟨⟨t, rfl⟩, hz1⟩
    by_cases ht1 : t = 1
    · rw [ht1, β₁.target]; exact mem_singleton_iff.mpr rfl
    · by_cases ht0 : t = 0
      · exfalso; rw [ht0, β₁.source] at hz1
        exact disjoint_left.mp hC₀_disj_C₁ (hα_union ▸ Or.inl α₁.source_mem_range) hz1
      · exfalso
        have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (hβ₁_int ⟨t, ht_ioo, rfl⟩).2 (TauCeti.subset_filledHull hz1)
  have hβ₂_inter_C₁ : range β₂ ∩ C₁ = {q₂} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr
      ⟨β₂.target_mem_range, hγ_union ▸ Or.inl γ₁.target_mem_range⟩)
    rintro z ⟨⟨t, rfl⟩, hz1⟩
    by_cases ht1 : t = 1
    · rw [ht1, β₂.target]; exact mem_singleton_iff.mpr rfl
    · by_cases ht0 : t = 0
      · exfalso; rw [ht0, β₂.source] at hz1
        exact disjoint_left.mp hC₀_disj_C₁ (hα_union ▸ Or.inl α₁.target_mem_range) hz1
      · exfalso
        have ht_ioo : t ∈ Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t.2.1 (Ne.symm ht0), lt_of_le_of_ne t.2.2 ht1⟩
        exact (hβ₂_int ⟨t, ht_ioo, rfl⟩).2 (TauCeti.subset_filledHull hz1)
  have hβ₁_symm_inj : Injective β₁.symm := fun a b hEq ↦
    (unitInterval.symm_symm a).symm.trans ((congrArg σ (hβ₁ hEq)).trans (unitInterval.symm_symm b))
  have hβ₂_symm_inj : Injective β₂.symm := fun a b hEq ↦
    (unitInterval.symm_symm a).symm.trans ((congrArg σ (hβ₂ hEq)).trans (unitInterval.symm_symm b))
  have hβ₁_symm_range : range β₁.symm = range β₁ := by
    ext z; simp only [mem_range, Path.symm_apply]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simpa using ht⟩⟩
  have hβ₂_symm_range : range β₂.symm = range β₂ := by
    ext z; simp only [mem_range, Path.symm_apply]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨σ t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨σ t, by simpa using ht⟩⟩
  have hβ₁γ₁_meet : range β₁ ∩ range γ₁ = {q₁} :=
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hβ₁_inter_C₁.subset ⟨h1, hγ_union ▸ Or.inl h2⟩)
      (singleton_subset_iff.mpr ⟨β₁.target_mem_range, γ₁.source_mem_range⟩)
  have hβ₁γ₁_inj : Injective (β₁.trans γ₁) :=
    injective_trans_of_inter_eq_singleton hβ₁ hγ₁ hβ₁γ₁_meet
  have hβ₁γ₁_β₂_meet : range (β₁.trans γ₁) ∩ range β₂.symm = {q₂} := by
    rw [Path.trans_range, hβ₂_symm_range]
    refine Subset.antisymm ?_
      (singleton_subset_iff.mpr ⟨Or.inr γ₁.target_mem_range, β₂.target_mem_range⟩)
    rintro z ⟨h1 | h2, h3⟩
    · exact (disjoint_left.mp hβ_disj h1 h3).elim
    · exact hβ₂_inter_C₁.subset ⟨h3, hγ_union ▸ Or.inl h2⟩
  let δ₁ : Path p₁ p₂ := (β₁.trans γ₁).trans β₂.symm
  have hδ₁_inj : Injective δ₁ :=
    injective_trans_of_inter_eq_singleton hβ₁γ₁_inj hβ₂_symm_inj hβ₁γ₁_β₂_meet
  have hδ₁_range : range δ₁ = range β₁ ∪ range γ₁ ∪ range β₂ := by
    simp only [δ₁, Path.trans_range, hβ₂_symm_range]
  have hδ₁_inter_C₀ : range δ₁ ∩ C₀ = {p₁, p₂} := by
    rw [hδ₁_range]
    refine Subset.antisymm ?_ (by
      rintro z (rfl | rfl)
      · exact ⟨Or.inl (Or.inl β₁.source_mem_range), hα_union ▸ Or.inl α₁.source_mem_range⟩
      · exact ⟨Or.inr β₂.source_mem_range, hα_union ▸ Or.inl α₁.target_mem_range⟩)
    rintro z ⟨(h1 | h2) | h3, hz0⟩
    · exact Or.inl (mem_singleton_iff.mp (hβ₁_inter_C₀.subset ⟨h1, hz0⟩))
    · exact (disjoint_left.mp hC₀_disj_C₁ hz0 (hγ_union ▸ Or.inl h2)).elim
    · exact Or.inr (mem_singleton_iff.mp (hβ₂_inter_C₀.subset ⟨h3, hz0⟩))
  have hδ₁_inter_α₁ : range α₁ ∩ range δ₁ = {p₁, p₂} :=
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hδ₁_inter_C₀.subset ⟨h2, hα_union ▸ Or.inl h1⟩) (by
      rintro z (rfl | rfl)
      · exact ⟨α₁.source_mem_range, δ₁.source_mem_range⟩
      · exact ⟨α₁.target_mem_range, δ₁.target_mem_range⟩)
  have hδ₁_inter_α₂ : range δ₁ ∩ range α₂ = {p₁, p₂} :=
    Subset.antisymm (fun z ⟨h1, h2⟩ ↦ hδ₁_inter_C₀.subset ⟨h1, hα_union ▸ Or.inr h2⟩) (by
      rintro z (rfl | rfl)
      · exact ⟨δ₁.source_mem_range, α₂.source_mem_range⟩
      · exact ⟨δ₁.target_mem_range, α₂.target_mem_range⟩)
  have htriad₁ : TauCeti.IsThetaTriad α₁ δ₁ α₂ :=
    TauCeti.isThetaTriad_iff.mpr ⟨hα₁, hδ₁_inj, hα₂, hδ₁_inter_α₁, hδ₁_inter_α₂, hα_inter⟩
  have hδ₁_cross : δ₁ '' Ioo (0 : I) 1 ⊆
      TauCeti.filledHull (range α₁ ∪ range α₂) \ (range α₁ ∪ range α₂) := by
    rw [hα_union]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [mem_sdiff, ← TauCeti.mem_jordanInside_iff]
    have hnot_C₀ : δ₁ t ∉ C₀ := fun h0 ↦ by
      rcases hδ₁_inter_C₀.subset ⟨mem_range_self t, h0⟩ with hEq | hEq
      · exact ht0.ne' (hδ₁_inj (hEq.trans δ₁.source.symm))
      · exact ht1.ne (hδ₁_inj (hEq.trans δ₁.target.symm))
    have hmem : δ₁ t ∈ range β₁ ∪ range γ₁ ∪ range β₂ := hδ₁_range ▸ mem_range_self t
    rcases hmem with (⟨s, hs⟩ | hzγ) | ⟨s, hs⟩
    · have hs0 : (0 : I) < s := lt_of_le_of_ne s.2.1 fun h ↦
        hnot_C₀ (by rw [← hs, ← h, β₁.source]; exact hα_union ▸ Or.inl α₁.source_mem_range)
      by_cases hs1 : s = 1
      · exact hC₁_in (by rw [← hs, hs1, β₁.target]; exact hγ_union ▸ Or.inl γ₁.source_mem_range)
      · exact (hβ₁_int ⟨s, ⟨hs0, lt_of_le_of_ne s.2.2 hs1⟩, hs⟩).1
    · exact hC₁_in (hγ_union ▸ Or.inl hzγ)
    · have hs0 : (0 : I) < s := lt_of_le_of_ne s.2.1 fun h ↦
        hnot_C₀ (by rw [← hs, ← h, β₂.source]; exact hα_union ▸ Or.inl α₁.target_mem_range)
      by_cases hs1 : s = 1
      · exact hC₁_in (by rw [← hs, hs1, β₂.target]; exact hγ_union ▸ Or.inl γ₁.target_mem_range)
      · exact (hβ₂_int ⟨s, ⟨hs0, lt_of_le_of_ne s.2.2 hs1⟩, hs⟩).1
  set K₁ : Set ℂ := range α₁ ∪ range δ₁
  set K₂ : Set ℂ := range α₂ ∪ range δ₁
  have hJK₁ : TauCeti.IsJordanCurve K₁ := htriad₁.isJordanCurve_union_left
  have hJK₂ : TauCeti.IsJordanCurve K₂ := htriad₁.symm₂₃.isJordanCurve_union_mid
  have hK₁K₂_disj : Disjoint (TauCeti.jordanInside K₁) (TauCeti.jordanInside K₂) := by
    have h := htriad₁.disjoint_inside_of_crosscut hδ₁_cross
    rw [disjoint_left] at h ⊢
    intro z h1 h2
    exact h (TauCeti.mem_jordanInside_iff.mp h1) (TauCeti.mem_jordanInside_iff.mp h2)
  have hK₁K₂_union : TauCeti.jordanInside C₀ \ range δ₁ =
      TauCeti.jordanInside K₁ ∪ TauCeti.jordanInside K₂ := by
    have h := htriad₁.inside_sdiff_range_eq_union_of_crosscut hδ₁_cross
    rw [hα_union] at h
    ext z
    have hz := eq_iff_iff.mp (congrArg (z ∈ ·) h)
    simp only [mem_sdiff, mem_union, TauCeti.mem_jordanInside_iff] at hz ⊢
    exact hz
  have hK₁K₂_fill_union :
      TauCeti.filledHull C₀ = TauCeti.filledHull K₁ ∪ TauCeti.filledHull K₂ := by
    have h := htriad₁.filledHull_eq_union_of_crosscut hδ₁_cross
    rw [hα_union] at h; exact h
  have hK₁K₂_fill_inter : TauCeti.filledHull K₁ ∩ TauCeti.filledHull K₂ = range δ₁ :=
    htriad₁.filledHull_inter_filledHull_of_crosscut hδ₁_cross
  have hγ₂_open_sub : γ₂ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside K₁ ∪ TauCeti.jordanInside K₂ := by
    rw [← hK₁K₂_union]
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨hC₁_in (hγ_union ▸ Or.inr (mem_range_self t)), fun hδ ↦ ?_⟩
    rw [hδ₁_range] at hδ
    have hq_mem : γ₂ t ∈ ({q₁, q₂} : Set ℂ) := by
      rcases hδ with (h1 | h2) | h3
      · exact Or.inl (mem_singleton_iff.mp
          (hβ₁_inter_C₁.subset ⟨h1, hγ_union ▸ Or.inr (mem_range_self t)⟩))
      · exact hγ_inter.subset ⟨h2, mem_range_self t⟩
      · exact Or.inr (mem_singleton_iff.mp
          (hβ₂_inter_C₁.subset ⟨h3, hγ_union ▸ Or.inr (mem_range_self t)⟩))
    rcases hq_mem with hEq | hEq
    · exact ht0.ne' (hγ₂ (hEq.trans γ₂.source.symm))
    · exact ht1.ne (hγ₂ (hEq.trans γ₂.target.symm))
  have hγ₂_conn : IsConnected (γ₂ '' Ioo (0 : I) 1) :=
    (isConnected_Ioo zero_lt_one).image γ₂ γ₂.continuous.continuousOn
  have hγ₂_side : γ₂ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside K₂ ∨
      γ₂ '' Ioo (0 : I) 1 ⊆ TauCeti.jordanInside K₁ := by
    by_contra hnot; push Not at hnot
    obtain ⟨z₂, hz₂, hz₂not⟩ := not_subset.mp hnot.1
    obtain ⟨z₁, hz₁, hz₁not⟩ := not_subset.mp hnot.2
    obtain ⟨w, _, hw1, hw2⟩ := hγ₂_conn.isPreconnected (TauCeti.jordanInside K₁)
      (TauCeti.jordanInside K₂) hJK₁.isOpen_jordanInside hJK₂.isOpen_jordanInside hγ₂_open_sub
      ⟨z₂, hz₂, (hγ₂_open_sub hz₂).resolve_right hz₂not⟩
      ⟨z₁, hz₁, (hγ₂_open_sub hz₁).resolve_left hz₁not⟩
    exact disjoint_left.mp hK₁K₂_disj hw1 hw2
  rcases hγ₂_side with h2 | h1
  · exact ⟨γ₁, γ₂, Or.inl ⟨rfl, rfl⟩,
      annulus_jordan_split_step hC₀_disj_C₁ hα₂ hα_union hγ₁ hγ₂ hγ_union hγ_inter hβ₂ hβ_disj
        hβ₁_inter_C₀ hβ₂_inter_C₀ hβ₁_inter_C₁ hβ₂_inter_C₁ hβ₁_symm_inj hβ₁_symm_range
        hδ₁_range hJK₁ hK₁K₂_disj hK₁K₂_union hK₁K₂_fill_union hK₁K₂_fill_inter h2⟩
  · have hres := annulus_jordan_split_step hC₀_disj_C₁ hα₁ (by rw [union_comm, hα_union])
      hγ₁ hγ₂ hγ_union hγ_inter hβ₂ hβ_disj hβ₁_inter_C₀ hβ₂_inter_C₀ hβ₁_inter_C₁ hβ₂_inter_C₁
      hβ₁_symm_inj hβ₁_symm_range hδ₁_range hJK₂ hK₁K₂_disj.symm (by rw [hK₁K₂_union, union_comm])
      (by rw [hK₁K₂_fill_union, union_comm]) (by rw [inter_comm, hK₁K₂_fill_inter]) h1
    rcases hres with ⟨hJB, hJA, hdisj, hinter, hsubB, hsubA, hann, hcl⟩
    exact ⟨γ₂, γ₁, Or.inr ⟨rfl, rfl⟩, hJA, hJB, hdisj.symm, by rw [inter_comm, hinter],
      hsubA, hsubB, by rw [hann, union_comm], by rw [hcl, union_comm]⟩

/-! ### 2. Multi-Hole Jordan Regions -/

/-- A Jordan inside `jordanInside J` minus finitely many pairwise-disjoint inner filled hulls
`filledHull (C j) ⊆ jordanInside J` is open, bounded, and connected, with frontier
`J ∪ ⋃ j, C j` and closure `filledHull J \ ⋃ j, jordanInside (C j)`. -/
theorem jordanInside_sdiff_filledHulls_props {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    {k : ℕ} {C : Fin k → Set ℂ} (hC : ∀ j, TauCeti.IsJordanCurve (C j))
    (hC_in : ∀ j, C j ⊆ TauCeti.jordanInside J)
    (hC_disj : Pairwise fun i j ↦ Disjoint (TauCeti.filledHull (C i)) (TauCeti.filledHull (C j))) :
    let U := TauCeti.jordanInside J \ ⋃ j : Fin k, TauCeti.filledHull (C j)
    IsOpen U ∧ IsBounded U ∧ IsConnected U ∧
      frontier U = J ∪ ⋃ j : Fin k, C j ∧
      closure U = TauCeti.filledHull J \ ⋃ j : Fin k, TauCeti.jordanInside (C j) := by
  intro U
  have hfill_in : ∀ j, TauCeti.filledHull (C j) ⊆ TauCeti.jordanInside J := fun j ↦
    TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hC j) hJ
      (TauCeti.jordanStrictlyEncloses_iff.mpr (hC_in j))
  have hU_open : IsOpen U :=
    hJ.isOpen_jordanInside.sdiff
      (isClosed_iUnion_of_finite fun j ↦ (hC j).isCompact_filledHull.isClosed)
  have hU_bdd : IsBounded U :=
    hJ.isCompact_filledHull.isBounded.subset
      (sdiff_subset.trans (TauCeti.jordanInside_subset_filledHull J))
  -- Build a combined family `K : Fin (k + 1) → Set ℂ` with `K 0 = J` and `K j.succ = C j`.
  let K : Fin (k + 1) → Set ℂ := Fin.cons J C
  have hK_jord : ∀ i, TauCeti.IsJordanCurve (K i) := Fin.cases hJ hC
  have hK_disj : Pairwise fun i j ↦ Disjoint (K i) (K j) := by
    intro i j hij
    refine Fin.cases (fun j hij ↦ ?_) (fun i' j hij ↦ ?_) i j hij
    · refine Fin.cases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_) j hij
      rw [disjoint_left]; intro z hzJ hzC
      exact (TauCeti.mem_jordanInside_iff.mp (hC_in j' hzC)).2 hzJ
    · refine Fin.cases (fun _ ↦ ?_) (fun j' hij' ↦ ?_) j hij
      · rw [disjoint_left]; intro z hzC hzJ
        exact (TauCeti.mem_jordanInside_iff.mp (hC_in i' hzC)).2 hzJ
      · exact (hC_disj (fun h ↦ hij' (congrArg Fin.succ h))).mono
          TauCeti.subset_filledHull TauCeti.subset_filledHull
  have hK_union : (⋃ i : Fin (k + 1), K i) = J ∪ ⋃ j : Fin k, C j := by
    ext z; simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hi⟩
      refine Fin.cases (fun h ↦ Or.inl h) (fun j h ↦ Or.inr ⟨j, h⟩) i hi
    · rintro (h | ⟨j, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨j.succ, h⟩
  -- Nonemptiness of `U`: take any `x₀ ∈ J` and pick a ball around `x₀` avoiding the compact
  -- union `⋃ j, filledHull (C j)`; since `x₀ ∈ frontier (jordanInside J)`, it meets `U`.
  have hU_ne : U.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hJ.isConnected.nonempty
    have hcomp_holes : IsClosed (⋃ j : Fin k, TauCeti.filledHull (C j)) :=
      isClosed_iUnion_of_finite fun j ↦ (hC j).isCompact_filledHull.isClosed
    have hx₀_not : x₀ ∉ (⋃ j : Fin k, TauCeti.filledHull (C j)) := fun h ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact (TauCeti.mem_jordanInside_iff.mp (hfill_in j hj)).2 hx₀
    have hx₀_cl : x₀ ∈ closure (TauCeti.jordanInside J) :=
      (hJ.frontier_jordanInside.symm.subset hx₀).1
    obtain ⟨w, hw_not, hw_in⟩ :=
      mem_closure_iff.mp hx₀_cl _ hcomp_holes.isOpen_compl hx₀_not
    exact ⟨w, hw_in, hw_not⟩
  -- Connectedness of `U`: any `a, b ∈ U` lie in the same connected component of `(⋃ i, K i)ᶜ`,
  -- and that component stays inside `U`!
  have hU_conn : IsConnected U := by
    obtain ⟨a, haU⟩ := hU_ne
    have hcc_sub : connectedComponentIn (⋃ i : Fin (k + 1), K i)ᶜ a ⊆ U := by
      have ha_compl : a ∈ (⋃ i : Fin (k + 1), K i)ᶜ := by
        rw [hK_union]; rintro (haJ | haC)
        · exact (TauCeti.mem_jordanInside_iff.mp haU.1).2 haJ
        · obtain ⟨j, haj⟩ := mem_iUnion.mp haC
          exact haU.2 (mem_iUnion.mpr ⟨j, TauCeti.subset_filledHull haj⟩)
      have hcc_conn := isConnected_connectedComponentIn_iff.mpr ha_compl
      let W_out : Set ℂ := TauCeti.jordanOutside J ∪ ⋃ j : Fin k, TauCeti.jordanInside (C j)
      have hW_open : IsOpen W_out :=
        hJ.isOpen_jordanOutside.union (isOpen_iUnion fun j ↦ (hC j).isOpen_jordanInside)
      have hU_disj_W : Disjoint U W_out := by
        rw [disjoint_left]; rintro z ⟨hzJ, hznot⟩ (hzout | hzin)
        · exact (TauCeti.mem_jordanOutside_iff.mp hzout)
            (TauCeti.jordanInside_subset_filledHull J hzJ)
        · obtain ⟨j, hj⟩ := mem_iUnion.mp hzin
          exact hznot (mem_iUnion.mpr ⟨j, TauCeti.jordanInside_subset_filledHull (C j) hj⟩)
      have hcov : connectedComponentIn (⋃ i : Fin (k + 1), K i)ᶜ a ⊆ U ∪ W_out := fun z hz ↦ by
        have hz_notK : z ∉ J ∪ ⋃ j : Fin k, C j := hK_union ▸ connectedComponentIn_subset _ _ hz
        by_cases hzJ : z ∈ TauCeti.jordanInside J
        · by_cases hhole : ∃ j, z ∈ TauCeti.filledHull (C j)
          · obtain ⟨j, hj⟩ := hhole
            have hznotC : z ∉ C j := fun hc ↦ hz_notK (Or.inr (mem_iUnion.mpr ⟨j, hc⟩))
            exact Or.inr (Or.inr
              (mem_iUnion.mpr ⟨j, TauCeti.mem_jordanInside_iff.mpr ⟨hj, hznotC⟩⟩))
          · exact Or.inl ⟨hzJ, fun h ↦ hhole (mem_iUnion.mp h)⟩
        · have hznotf : z ∉ TauCeti.filledHull J := fun hf ↦
            hzJ (TauCeti.mem_jordanInside_iff.mpr ⟨hf, fun hJ' ↦ hz_notK (Or.inl hJ')⟩)
          exact Or.inr (Or.inl (TauCeti.mem_jordanOutside_iff.mpr hznotf))
      by_contra hnot
      obtain ⟨b, hb_cc, hb_notU⟩ := not_subset.mp hnot
      obtain ⟨w, _, hwU, hwW⟩ := hcc_conn.isPreconnected U W_out hU_open hW_open hcov
        ⟨a, mem_connectedComponentIn ha_compl, haU⟩ ⟨b, hb_cc, (hcov hb_cc).resolve_left hb_notU⟩
      exact disjoint_left.mp hU_disj_W hwU hwW
    have hsub_cc : U ⊆ connectedComponentIn (⋃ i : Fin (k + 1), K i)ᶜ a := fun b hbU ↦
      mem_connectedComponentIn_compl_iUnion_of_pairwise_disjoint
        (fun i ↦ (hK_jord i).isCompact) hK_disj fun i ↦ by
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · change b ∈ connectedComponentIn Jᶜ a
            rw [hJ.connectedComponentIn_compl_eq_jordanInside haU.1]; exact hbU.1
          · change b ∈ connectedComponentIn (C j)ᶜ a
            have ha_out : a ∈ TauCeti.jordanOutside (C j) :=
              TauCeti.mem_jordanOutside_iff.mpr fun h ↦ haU.2 (mem_iUnion.mpr ⟨j, h⟩)
            have hb_out : b ∈ TauCeti.jordanOutside (C j) :=
              TauCeti.mem_jordanOutside_iff.mpr fun h ↦ hbU.2 (mem_iUnion.mpr ⟨j, h⟩)
            rw [(hC j).connectedComponentIn_compl_eq_jordanOutside ha_out]; exact hb_out
    have hEq : U = connectedComponentIn (⋃ i : Fin (k + 1), K i)ᶜ a :=
      Subset.antisymm hsub_cc hcc_sub
    have ha_compl : a ∈ (⋃ i : Fin (k + 1), K i)ᶜ := by
      rw [hK_union]; rintro (haJ | haC)
      · exact (TauCeti.mem_jordanInside_iff.mp haU.1).2 haJ
      · obtain ⟨j, haj⟩ := mem_iUnion.mp haC
        exact haU.2 (mem_iUnion.mpr ⟨j, TauCeti.subset_filledHull haj⟩)
    rw [hEq]; exact isConnected_connectedComponentIn_iff.mpr ha_compl
  have hcl_eq : closure U = TauCeti.filledHull J \ ⋃ j : Fin k, TauCeti.jordanInside (C j) := by
    refine Subset.antisymm ?_ ?_
    · have hclosed : IsClosed (TauCeti.filledHull J \ ⋃ j : Fin k, TauCeti.jordanInside (C j)) :=
        hJ.isCompact_filledHull.isClosed.sdiff (isOpen_iUnion fun j ↦ (hC j).isOpen_jordanInside)
      exact hclosed.closure_subset_iff.mpr fun z ⟨hzJ, hznot⟩ ↦
        ⟨TauCeti.jordanInside_subset_filledHull J hzJ, fun h ↦ by
          obtain ⟨j, hj⟩ := mem_iUnion.mp h
          exact hznot (mem_iUnion.mpr ⟨j, TauCeti.jordanInside_subset_filledHull (C j) hj⟩)⟩
    · intro z ⟨hzJ, hznot⟩
      by_cases hzU : z ∈ U
      · exact subset_closure hzU
      · rw [_root_.mem_closure_iff]
        intro V hV hzV
        by_cases hz_on_J : z ∈ J
        · have hholes_closed : IsClosed (⋃ j : Fin k, TauCeti.filledHull (C j)) :=
            isClosed_iUnion_of_finite fun j ↦ (hC j).isCompact_filledHull.isClosed
          have hz_not_h : z ∉ ⋃ j : Fin k, TauCeti.filledHull (C j) := fun h ↦ by
            obtain ⟨j, hj⟩ := mem_iUnion.mp h
            exact (TauCeti.mem_jordanInside_iff.mp (hfill_in j hj)).2 hz_on_J
          have hz_cl : z ∈ closure (TauCeti.jordanInside J) :=
            (hJ.frontier_jordanInside.symm.subset hz_on_J).1
          obtain ⟨w, ⟨hwV, hwnoth⟩, hwJ⟩ := mem_closure_iff.mp hz_cl
            (V ∩ (⋃ j : Fin k, TauCeti.filledHull (C j))ᶜ)
            (hV.inter hholes_closed.isOpen_compl) ⟨hzV, hz_not_h⟩
          exact ⟨w, hwV, hwJ, hwnoth⟩
        · have hz_inJ : z ∈ TauCeti.jordanInside J :=
            TauCeti.mem_jordanInside_iff.mpr ⟨hzJ, hz_on_J⟩
          have hex_j : ∃ j, z ∈ TauCeti.filledHull (C j) := by
            by_contra hno; exact hzU ⟨hz_inJ, fun h ↦ hno (mem_iUnion.mp h)⟩
          obtain ⟨j₀, hj₀⟩ := hex_j
          have hz_on_C : z ∈ C j₀ := by
            by_contra hnotC
            exact hznot (mem_iUnion.mpr ⟨j₀, TauCeti.mem_jordanInside_iff.mpr ⟨hj₀, hnotC⟩⟩)
          let rest : Set ℂ := ⋃ j : {j : Fin k // j ≠ j₀}, TauCeti.filledHull (C j.1)
          have hrest_closed : IsClosed rest :=
            isClosed_iUnion_of_finite fun j ↦ (hC j.1).isCompact_filledHull.isClosed
          have hz_not_rest : z ∉ rest := fun h ↦ by
            obtain ⟨⟨j, hjne⟩, hj⟩ := mem_iUnion.mp h
            exact disjoint_left.mp (hC_disj hjne) hj (TauCeti.subset_filledHull hz_on_C)
          have hz_cl_out : z ∈ closure (TauCeti.jordanOutside (C j₀)) :=
            ((hC j₀).frontier_jordanOutside.symm.subset hz_on_C).1
          obtain ⟨w, ⟨⟨hwV, hwJ⟩, hwnotr⟩, hwout⟩ := mem_closure_iff.mp hz_cl_out
            ((V ∩ TauCeti.jordanInside J) ∩ restᶜ)
            ((hV.inter hJ.isOpen_jordanInside).inter hrest_closed.isOpen_compl)
            ⟨⟨hzV, hz_inJ⟩, hz_not_rest⟩
          refine ⟨w, hwV, hwJ, fun hmem ↦ ?_⟩
          obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
          by_cases hEq : j = j₀
          · exact (TauCeti.mem_jordanOutside_iff.mp hwout) (hEq ▸ hj)
          · exact hwnotr (mem_iUnion.mpr ⟨⟨j, hEq⟩, hj⟩)
  have hfr_eq : frontier U = J ∪ ⋃ j : Fin k, C j := by
    rw [hU_open.frontier_eq, hcl_eq]
    ext z; simp only [U, mem_sdiff, mem_union, mem_iUnion, not_and, not_not]
    constructor
    · rintro ⟨⟨hzJ, hnot_in⟩, hnot_U⟩
      by_cases hz_on_J : z ∈ J
      · exact Or.inl hz_on_J
      · have hz_inJ : z ∈ TauCeti.jordanInside J := TauCeti.mem_jordanInside_iff.mpr ⟨hzJ, hz_on_J⟩
        obtain ⟨j, hj⟩ := hnot_U hz_inJ
        refine Or.inr ⟨j, ?_⟩
        by_contra hnotC
        exact hnot_in ⟨j, TauCeti.mem_jordanInside_iff.mpr ⟨hj, hnotC⟩⟩
    · rintro (hzJ | ⟨j, hzj⟩)
      · refine ⟨⟨TauCeti.subset_filledHull hzJ, fun ⟨j, hj⟩ ↦
          (TauCeti.mem_jordanInside_iff.mp
            (hfill_in j (TauCeti.jordanInside_subset_filledHull (C j) hj))).2 hzJ⟩,
          fun hz_inJ ↦ ((TauCeti.mem_jordanInside_iff.mp hz_inJ).2 hzJ).elim⟩
      · refine ⟨⟨TauCeti.jordanInside_subset_filledHull J (hC_in j hzj), fun ⟨j', hj'⟩ ↦ ?_⟩,
          fun _ ↦ ⟨j, TauCeti.subset_filledHull hzj⟩⟩
        by_cases hEq : j' = j
        · exact (TauCeti.mem_jordanInside_iff.mp (hEq ▸ hj')).2 hzj
        · exact disjoint_left.mp (hC_disj hEq)
            (TauCeti.jordanInside_subset_filledHull (C j') hj') (TauCeti.subset_filledHull hzj)
  exact ⟨hU_open, hU_bdd, hU_conn, hfr_eq, hcl_eq⟩

/-- Any region `U = jordanInside J \ ⋃ j, filledHull (C j)` satisfies the `PlanarDomain.one_sided`
condition along every open edge of any `PlanarGraph G` with `G.locus = J ∪ ⋃ j, C j`. -/
theorem one_sided_of_jordan_region {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    {k : ℕ} {C : Fin k → Set ℂ} (hC : ∀ j, TauCeti.IsJordanCurve (C j))
    (hC_in : ∀ j, C j ⊆ TauCeti.jordanInside J)
    (hC_disj : Pairwise fun i j ↦ Disjoint (TauCeti.filledHull (C i)) (TauCeti.filledHull (C j)))
    (G : PlanarGraph) (hG_loc : G.locus = J ∪ ⋃ j : Fin k, C j) :
    let U := TauCeti.jordanInside J \ ⋃ j : Fin k, TauCeti.filledHull (C j)
    ∀ e ∈ G.edges, ∀ x ∈ e \ (G.verts : Set ℂ),
      ∃ r > 0, ∃ W₁ W₂ : Set ℂ, IsOpen W₁ ∧ IsOpen W₂ ∧ Disjoint W₁ W₂ ∧
        W₁.Nonempty ∧ W₂.Nonempty ∧
        ball x r \ e = W₁ ∪ W₂ ∧ W₁ ⊆ U ∧ Disjoint W₂ U := by
  intro U e he x ⟨hxe, hxV⟩
  -- `e \ G.verts` is connected, misses all other edges, and lies in `J ∪ ⋃ j, C j`.
  -- So `x` lies on either `J` or a unique `C j₀`, and a small ball around `x` meets `G.locus`
  -- solely inside `e` and meets `J ∪ ⋃ j, C j` solely on that single curve!
  have hfill_in : ∀ j, TauCeti.filledHull (C j) ⊆ TauCeti.jordanInside J := fun j ↦
    TauCeti.JordanStrictlyEncloses.filledHull_subset_jordanInside (hC j) hJ
      (TauCeti.jordanStrictlyEncloses_iff.mpr (hC_in j))
  -- Build a small ball `ball x r₀` disjoint from all other edges of `G` and all other curves.
  classical
  let other_edges : Set ℂ := ⋃ e' ∈ G.edges.erase e, e'
  have hother_closed : IsClosed other_edges :=
    isClosed_biUnion_finset fun _ he' ↦ G.isClosed_edge (Finset.mem_erase.mp he').2
  have hx_not_other : x ∉ other_edges := fun h ↦ by
    obtain ⟨e', he', hxe'⟩ := mem_iUnion₂.mp h
    obtain ⟨hne, he'G⟩ := Finset.mem_erase.mp he'
    exact hxV (G.edge_disj e' he'G e he hne ⟨hxe', hxe⟩)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hother_closed.isOpen_compl x hx_not_other
  have hball_e : ball x r₁ ∩ G.locus ⊆ e := fun z ⟨hzb, hzl⟩ ↦ by
    rw [PlanarGraph.locus_def] at hzl
    obtain ⟨e', he'G, hze'⟩ := mem_iUnion₂.mp hzl
    by_cases hEq : e' = e
    · exact hEq ▸ hze'
    · exfalso; exact hr₁ hzb (mem_iUnion₂.mpr ⟨e', Finset.mem_erase.mpr ⟨hEq, he'G⟩, hze'⟩)
  have hx_loc : x ∈ J ∪ ⋃ j : Fin k, C j := hG_loc ▸ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hxe⟩
  rcases hx_loc with hxJ | hxC
  · have hholes_closed : IsClosed (⋃ j : Fin k, TauCeti.filledHull (C j)) :=
      isClosed_iUnion_of_finite fun j ↦ (hC j).isCompact_filledHull.isClosed
    have hx_not_h : x ∉ ⋃ j : Fin k, TauCeti.filledHull (C j) := fun h ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact (TauCeti.mem_jordanInside_iff.mp (hfill_in j hj)).2 hxJ
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hholes_closed.isOpen_compl x hx_not_h
    let r := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    refine ⟨r, hr_pos, ball x r ∩ TauCeti.jordanInside J, ball x r ∩ TauCeti.jordanOutside J,
      isOpen_ball.inter hJ.isOpen_jordanInside, isOpen_ball.inter hJ.isOpen_jordanOutside,
      by
        rw [disjoint_left]; rintro z ⟨-, h1⟩ ⟨-, h2⟩
        exact TauCeti.mem_jordanOutside_iff.mp h2 (TauCeti.jordanInside_subset_filledHull J h1),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact mem_closure_iff.mp (hJ.frontier_jordanInside.symm.subset hxJ).1
        (ball x r) isOpen_ball (mem_ball_self hr_pos)
    · exact mem_closure_iff.mp (hJ.frontier_jordanOutside.symm.subset hxJ).1
        (ball x r) isOpen_ball (mem_ball_self hr_pos)
    · ext z; simp only [mem_sdiff, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hzb, hzne⟩
        have hz_notJ : z ∉ J := fun hzJ ↦ hzne (hball_e ⟨ball_subset_ball (min_le_left _ _) hzb,
          hG_loc.symm ▸ Or.inl hzJ⟩)
        by_cases hzf : z ∈ TauCeti.filledHull J
        · exact Or.inl ⟨hzb, TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hz_notJ⟩⟩
        · exact Or.inr ⟨hzb, TauCeti.mem_jordanOutside_iff.mpr hzf⟩
      · rintro (⟨hzb, hzin⟩ | ⟨hzb, hzout⟩)
        · refine ⟨hzb, fun hze ↦ ?_⟩
          have hz_loc : z ∈ J ∪ ⋃ j : Fin k, C j :=
            hG_loc ▸ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hze⟩
          rcases hz_loc with hzJ | hzC
          · exact (TauCeti.mem_jordanInside_iff.mp hzin).2 hzJ
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzC
            exact hr₂ (ball_subset_ball (min_le_right _ _) hzb)
              (mem_iUnion.mpr ⟨j, TauCeti.subset_filledHull hzj⟩)
        · refine ⟨hzb, fun hze ↦ ?_⟩
          have hz_loc : z ∈ J ∪ ⋃ j : Fin k, C j :=
            hG_loc ▸ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hze⟩
          rcases hz_loc with hzJ | hzC
          · exact (TauCeti.mem_jordanOutside_iff.mp hzout) (TauCeti.subset_filledHull hzJ)
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzC
            exact hr₂ (ball_subset_ball (min_le_right _ _) hzb)
              (mem_iUnion.mpr ⟨j, TauCeti.subset_filledHull hzj⟩)
    · rintro z ⟨hzb, hzin⟩
      exact ⟨hzin, hr₂ (ball_subset_ball (min_le_right _ _) hzb)⟩
    · rw [disjoint_left]; rintro z ⟨-, hzout⟩ ⟨hzin, -⟩
      exact (TauCeti.mem_jordanOutside_iff.mp hzout) (TauCeti.jordanInside_subset_filledHull J hzin)
  · obtain ⟨j₀, hxj₀⟩ := mem_iUnion.mp hxC
    let rest : Set ℂ := ⋃ j : {j : Fin k // j ≠ j₀}, TauCeti.filledHull (C j.1)
    have hrest_closed : IsClosed rest :=
      isClosed_iUnion_of_finite fun j ↦ (hC j.1).isCompact_filledHull.isClosed
    have hx_not_rest : x ∉ rest := fun h ↦ by
      obtain ⟨⟨j, hjne⟩, hj⟩ := mem_iUnion.mp h
      exact disjoint_left.mp (hC_disj hjne) hj (TauCeti.subset_filledHull hxj₀)
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp
      (hJ.isOpen_jordanInside.inter hrest_closed.isOpen_compl) x ⟨hC_in j₀ hxj₀, hx_not_rest⟩
    let r := min r₁ r₂
    have hr_pos : 0 < r := lt_min hr₁_pos hr₂_pos
    refine ⟨r, hr_pos, ball x r ∩ TauCeti.jordanOutside (C j₀),
      ball x r ∩ TauCeti.jordanInside (C j₀),
      isOpen_ball.inter (hC j₀).isOpen_jordanOutside, isOpen_ball.inter (hC j₀).isOpen_jordanInside,
      by
        rw [disjoint_left]; rintro z ⟨-, h1⟩ ⟨-, h2⟩
        exact TauCeti.mem_jordanOutside_iff.mp h1
          (TauCeti.jordanInside_subset_filledHull (C j₀) h2),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact mem_closure_iff.mp ((hC j₀).frontier_jordanOutside.symm.subset hxj₀).1
        (ball x r) isOpen_ball (mem_ball_self hr_pos)
    · exact mem_closure_iff.mp ((hC j₀).frontier_jordanInside.symm.subset hxj₀).1
        (ball x r) isOpen_ball (mem_ball_self hr_pos)
    · ext z; simp only [mem_sdiff, mem_union, mem_inter_iff]
      constructor
      · rintro ⟨hzb, hzne⟩
        have hz_notC : z ∉ C j₀ := fun hzC ↦ hzne (hball_e ⟨ball_subset_ball (min_le_left _ _) hzb,
          hG_loc.symm ▸ Or.inr (mem_iUnion.mpr ⟨j₀, hzC⟩)⟩)
        by_cases hzf : z ∈ TauCeti.filledHull (C j₀)
        · exact Or.inr ⟨hzb, TauCeti.mem_jordanInside_iff.mpr ⟨hzf, hz_notC⟩⟩
        · exact Or.inl ⟨hzb, TauCeti.mem_jordanOutside_iff.mpr hzf⟩
      · rintro (⟨hzb, hzout⟩ | ⟨hzb, hzin⟩)
        · refine ⟨hzb, fun hze ↦ ?_⟩
          have ⟨hzJ, hznotr⟩ := hr₂ (ball_subset_ball (min_le_right _ _) hzb)
          have hz_loc : z ∈ J ∪ ⋃ j : Fin k, C j :=
            hG_loc ▸ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hze⟩
          rcases hz_loc with hz_onJ | hzj
          · exact (TauCeti.mem_jordanInside_iff.mp hzJ).2 hz_onJ
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzj
            by_cases hEq : j = j₀
            · exact (TauCeti.mem_jordanOutside_iff.mp hzout)
                (TauCeti.subset_filledHull (hEq ▸ hzj))
            · exact hznotr (mem_iUnion.mpr ⟨⟨j, hEq⟩, TauCeti.subset_filledHull hzj⟩)
        · refine ⟨hzb, fun hze ↦ ?_⟩
          have ⟨hzJ, hznotr⟩ := hr₂ (ball_subset_ball (min_le_right _ _) hzb)
          have hz_loc : z ∈ J ∪ ⋃ j : Fin k, C j :=
            hG_loc ▸ G.locus_def.symm ▸ mem_iUnion₂.mpr ⟨e, he, hze⟩
          rcases hz_loc with hz_onJ | hzj
          · exact (TauCeti.mem_jordanInside_iff.mp hzJ).2 hz_onJ
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hzj
            by_cases hEq : j = j₀
            · exact (TauCeti.mem_jordanInside_iff.mp hzin).2 (hEq ▸ hzj)
            · exact hznotr (mem_iUnion.mpr ⟨⟨j, hEq⟩, TauCeti.subset_filledHull hzj⟩)
    · rintro z ⟨hzb, hzout⟩
      have ⟨hzJ, hznotr⟩ := hr₂ (ball_subset_ball (min_le_right _ _) hzb)
      refine ⟨hzJ, fun hmem ↦ ?_⟩
      obtain ⟨j, hj⟩ := mem_iUnion.mp hmem
      by_cases hEq : j = j₀
      · exact (TauCeti.mem_jordanOutside_iff.mp hzout) (hEq ▸ hj)
      · exact hznotr (mem_iUnion.mpr ⟨⟨j, hEq⟩, hj⟩)
    · rw [disjoint_left]; rintro z ⟨-, hzin⟩ ⟨-, hznot⟩
      exact hznot (mem_iUnion.mpr ⟨j₀, TauCeti.jordanInside_subset_filledHull (C j₀) hzin⟩)

end Homeomorph.MappingClassGroup
