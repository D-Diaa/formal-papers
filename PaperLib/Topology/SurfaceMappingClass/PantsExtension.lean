/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.SurfaceMappingClass.PantsOctagonDisk
public import PaperLib.Topology.SurfaceMappingClass.PantsBaer

/-!
# Pair-of-Pants Collar Extension and Equivariant Baer Theorem

This module constructs the complete geometric extension package for a pair-of-pants universal
cover `P.pantsCover p` and discharges all hypotheses of
`PantsBaer.exists_equivariant_isotopy_of_two_seams_and_fundamental_disk`:

1. **Orthogonal seam coordinates and extended seam arcs**:
   - `seam_ortho_coords` characterizes any orthogeodesic seam segment of `P.hex p` connecting two
     cuff axes in Fermi coordinates of both endpoint axes.
   - `exists_pos_infDist_other_cuffs_of_seam` shows each seam segment stays uniformly bounded away
     from every non-endpoint boundary cuff axis.
   - `finalHomeomorph_image_seamSegment` proves that `P.collarShiftIsotopy.finalHomeomorph` sends
     the seam segments `P.seamSegment p 1` and `P.seamSegment p 2` onto the extended geodesic
     arcs `seamArc m₁ (-w₀) (L₁ + w₀)` and `seamArc m₂ (-w₀) (L₂ + w₀)`, sending their open
     interiors into `interior P_ext`.
2. **Full assembly and Pair-of-Pants Equivariant Baer Theorem**:
   - `exists_pantsExtension_geometry` packages all geometric extension data (`P_ext`, `H`,
     `m₁, m₂`, `O_ext`, `e`) matching `PantsBaer`.
   - `exists_equivariant_isotopy_of_fix_compl_interior_pantsCover` applies
     `PantsBaer.exists_equivariant_isotopy_of_two_seams_and_fundamental_disk` to prove that every
     `P.pantsSubgroup p`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixing
     `(interior (P.pantsCover p))ᶜ` pointwise is `P.pantsSubgroup p`-equivariantly
     ambient-isotopic to `id` relative to `(interior (P.pantsCover p))ᶜ`.
-/

public section

noncomputable section

open scoped Real MatrixGroups Topology unitInterval Pointwise
open Set Metric Topology UpperHalfPlane Filter TauCeti.UpperHalfPlane
open Matrix.SpecialLinearGroup (dilation rotation)

namespace TauCeti.UpperHalfPlane

namespace PantsDecomposition

variable {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### 1. Orthogonal Seam Coordinates and Extended Seam Images -/

/-- Orthogonal Fermi-coordinate formulas for the seam segment between vertices `i` and `i + 1` of
`P.hex p` connecting cuff axes `P.axis p s₁` and `P.axis p s₂`. -/
private lemma seam_ortho_coords (P : PantsDecomposition Γ ι) (p : ι)
    {i : Fin 6} {s₁ s₂ : Fin 3} (hperp : PSL(2, ℝ))
    (hside : (P.hex p).side i ⊆ Set.range (geodesicLine hperp))
    (horth₁ : AreOrthogonal (P.axis p s₁) hperp)
    (horth₂ : AreOrthogonal (P.axis p s₂) hperp)
    (hv₁_ax : (P.hex p).vertex i ∈ Set.range (geodesicLine (P.axis p s₁)))
    (hv₂_ax : (P.hex p).vertex (i + 1) ∈ Set.range (geodesicLine (P.axis p s₂)))
    (hv₂_ne₁ : i + 1 ≠ cuffSide s₁ ∧ i + 1 ≠ cuffSide s₁ + 1)
    (hv₁_ne₂ : i ≠ cuffSide s₂ ∧ i ≠ cuffSide s₂ + 1) :
    let m := geodesicBetween ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))
    let L := dist ((P.hex p).vertex i) ((P.hex p).vertex (i + 1))
    0 < L ∧
    (P.hex p).side i = seamArc m 0 L ∧
    (∃ u₁ : ℝ, (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s₁) (u₁, t)) ∧
      ∀ t r : ℝ, fermiCoord m (t, r) ∈ leftHalfPlane (P.axis p s₁) ↔ 0 < t) ∧
    (∃ u₂ : ℝ, (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s₂) (u₂, L - t)) ∧
      ∀ t r : ℝ, fermiCoord m (t, r) ∈ leftHalfPlane (P.axis p s₂) ↔ t < L) := by
  intro m L
  have hne : (P.hex p).vertex i ≠ (P.hex p).vertex (i + 1) := (P.hex p).vertex_ne_vertex_add_one i
  have hL : 0 < L := dist_pos.2 hne
  have hrange : Set.range (geodesicLine m) = Set.range (geodesicLine hperp) :=
    range_geodesicLine_geodesicBetween_of_mem (hside (P.hex_vertex_mem_side_left p i))
      (hside (P.hex_vertex_mem_side_right p i)) hne
  have hm_orth₁ : AreOrthogonal (P.axis p s₁) m :=
    (areOrthogonal_of_range_eq rfl hrange).2 horth₁
  have hm_orth₂ : AreOrthogonal (P.axis p s₂) m :=
    (areOrthogonal_of_range_eq rfl hrange).2 horth₂
  have hm0 : geodesicLine m 0 = (P.hex p).vertex i := geodesicLine_geodesicBetween_zero _ _
  have hmL : geodesicLine m L = (P.hex p).vertex (i + 1) := geodesicLine_geodesicBetween_dist _ _
  obtain ⟨u₁, hu₁⟩ := hv₁_ax
  obtain ⟨u₂, hu₂⟩ := hv₂_ax
  have hv₂_L₁ : (P.hex p).vertex (i + 1) ∈ leftHalfPlane (P.axis p s₁) := by
    rw [← P.leftHalfPlane_sideGeodesic_cuffSide p s₁]
    exact P.hex_vertex_mem_leftHalfPlane p hv₂_ne₁.1 hv₂_ne₁.2
  have hv₁_L₂ : (P.hex p).vertex i ∈ leftHalfPlane (P.axis p s₂) := by
    rw [← P.leftHalfPlane_sideGeodesic_cuffSide p s₂]
    exact P.hex_vertex_mem_leftHalfPlane p hv₁_ne₂.1 hv₁_ne₂.2
  have hside_eq : (P.hex p).side i = seamArc m 0 L := by
    rw [CompactConvexPolygon.side_def, geodesicSegment_def, seamArc_def]
  refine ⟨hL, hside_eq,
    ⟨u₁, fun t ↦ by simpa [sub_zero] using
        ortho_geodesicLine_eq_fermiCoord_pos hm_orth₁ (hm0.trans hu₁.symm) hL (hmL.symm ▸ hv₂_L₁) t,
      fun t r ↦ ortho_fermiCoord_mem_leftHalfPlane_pos hm_orth₁ (hm0.trans hu₁.symm) hL
        (hmL.symm ▸ hv₂_L₁) t r⟩,
    ⟨u₂, fun t ↦ ortho_geodesicLine_eq_fermiCoord_neg hm_orth₂ (hmL.trans hu₂.symm) hL
        (hm0.symm ▸ hv₁_L₂) t,
      fun t r ↦ ortho_fermiCoord_mem_leftHalfPlane_neg hm_orth₂ (hmL.trans hu₂.symm) hL
        (hm0.symm ▸ hv₁_L₂) t r⟩⟩

/-- Every seam segment `P.seamSegment p k` stays uniformly bounded away from all boundary cuff
axes of `P.pantsCover p` other than its two endpoint cuff axes `⟨s₁, [1]⟩` and `⟨s₂, [1]⟩`. -/
private lemma exists_pos_infDist_other_cuffs_of_seam (P : PantsDecomposition Γ ι)
    [DiscreteTopology Γ] (p : ι) (k : Fin 3) {s₁ s₂ : Fin 3}
    (hs_end : ∀ z ∈ P.seamSegment p k, ∀ s : Fin 3,
      z ∈ (P.hex p).side (cuffSide s) → s = s₁ ∨ s = s₂)
    {δ : ℝ} (hδpos : 0 < δ) (hδ : P.IsCuffAxisSep δ) :
    ∃ η > 0, ∀ c : P.CuffCoset p,
      c ≠ ⟨s₁, QuotientGroup.mk 1⟩ → c ≠ ⟨s₂, QuotientGroup.mk 1⟩ →
      ∀ z ∈ P.seamSegment p k, η < Metric.infDist z (P.cuffCosetAxis p c) := by
  let K : Set ℍ := P.seamSegment p k
  have hK_cpt : IsCompact K := P.isCompact_seamSegment p k
  have hsub := P.hex_side_subset p
  have hdisj : ∀ c : P.CuffCoset p,
      c ≠ ⟨s₁, QuotientGroup.mk 1⟩ → c ≠ ⟨s₂, QuotientGroup.mk 1⟩ →
      Disjoint K (P.cuffCosetAxis p c) := by
    intro c hc₁ hc₂
    rcases c with ⟨s, q⟩
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    rw [Set.disjoint_left]
    intro z hz hax
    rw [cuffCosetAxis_mk] at hax
    have hz_hex : z ∈ (P.hex p).carrier :=
      (P.hex p).side_subset_carrier (seamSide k) (by simpa [K, seamSegment_def] using hz)
    have hz_fr : z ∈ frontier (P.pantsCover p) := by
      rw [P.frontier_pantsCover_eq_iUnion_axes p]
      exact Set.mem_iUnion₂.2 ⟨g, s, hax⟩
    have hz_cuff : ∃ s' : Fin 3, z ∈ (P.hex p).side (cuffSide s') := by
      by_contra hno
      let T : Set (Γ × ι × Bool) := {(1, p, false), (P.seamShift p k, p, true)}
      have hstar_sub : P.starTiles ⟨1, p, false, ⟨z, hz_hex⟩⟩ ⊆ T := by
        rw [(P.starTiles_seam_only 1 p false ⟨z, hz_hex⟩ k
          (by simpa [K, seamSegment_def] using hz) hno).1]
        simp [T]
      have hT_sub : (⋃ idx ∈ T, (idx.1 : PSL(2, ℝ)) • P.tileCarrier idx.2.1 idx.2.2) ⊆
          P.pantsCover p := by
        rintro y hy
        rcases Set.mem_iUnion₂.1 hy with ⟨_, rfl | rfl, hy'⟩
        · rw [pantsCover_def]; exact Set.mem_iUnion₂.2 ⟨1, false, hy'⟩
        · rw [pantsCover_def]
          exact Set.mem_iUnion₂.2 ⟨⟨P.seamShift p k, P.seamShift_mem_pantsSubgroup p k⟩, true, hy'⟩
      have hint : z ∈ interior (P.pantsCover p) := by
        have h := interior_mono hT_sub (P.mem_interior_tileUnion_of_starTiles_subset hstar_sub)
        simpa [P.sourceMap_false] using h
      exact hz_fr.2 hint
    obtain ⟨s', hs'⟩ := hz_cuff
    have hz_ax' : z ∈ (1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s')) := by
      rw [one_smul]
      fin_cases s'
      · exact hsub.1 (by simpa [cuffSide_def] using hs')
      · exact hsub.2.2.1 (by simpa [cuffSide_def] using hs')
      · exact hsub.2.2.2.2.1 (by simpa [cuffSide_def] using hs')
    have hinter : (((1 : P.pantsSubgroup p).1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s'))
        ∩ ((g.1 : PSL(2, ℝ)) • Set.range (geodesicLine (P.axis p s)))).Nonempty :=
      ⟨z, by simpa using hz_ax', hax⟩
    obtain ⟨rfl, hk⟩ := (P.cuffAxis_inter_iff_pantsSubgroup p).1 hinter
    have hq_eq : (QuotientGroup.mk g : P.pantsSubgroup p ⧸
        (Subgroup.zpowers (P.gen p s)).subgroupOf (P.pantsSubgroup p)) = QuotientGroup.mk 1 :=
      (QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 hk)).symm
    rcases hs_end z hz s hs' with rfl | rfl
    · exact hc₁ (congrArg (Sigma.mk s) hq_eq)
    · exact hc₂ (congrArg (Sigma.mk s) hq_eq)
  let w₁ : ℝ := δ / 7
  have hw₁ : 0 < w₁ := by positivity
  have h6 : 6 * w₁ < δ := by dsimp only [w₁]; linarith
  have hlf := P.locallyFinite_cuffCosetCollar p hw₁ h6 hδ
  have hfin : {c : P.CuffCoset p | (P.cuffCosetCollar p w₁ c ∩ K).Nonempty}.Finite :=
    hlf.finite_nonempty_inter_compact hK_cpt
  classical
  let S : Finset (P.CuffCoset p) :=
    hfin.toFinset.filter fun c ↦ c ≠ ⟨s₁, QuotientGroup.mk 1⟩ ∧ c ≠ ⟨s₂, QuotientGroup.mk 1⟩
  have hpos_c : ∀ c ∈ S, ∃ r > 0, ∀ z ∈ K, r < Metric.infDist z (P.cuffCosetAxis p c) := by
    intro c hc
    have hcs : c ≠ ⟨s₁, QuotientGroup.mk 1⟩ ∧ c ≠ ⟨s₂, QuotientGroup.mk 1⟩ :=
      (Finset.mem_filter.1 hc).2
    have hcl_ax : IsClosed (P.cuffCosetAxis p c) := by
      rcases c with ⟨s, q⟩; obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [cuffCosetAxis_mk, smul_range_geodesicLine]
      exact (isometry_geodesicLine _).isClosedEmbedding.isClosed_range
    obtain ⟨r, hr, hdist⟩ := exists_pos_le_dist_compact_closed hK_cpt hcl_ax
      (hdisj c hcs.1 hcs.2)
    refine ⟨r / 2, half_pos hr, fun z hz ↦ ?_⟩
    have hle : r ≤ Metric.infDist z (P.cuffCosetAxis p c) :=
      (Metric.le_infDist (P.nonempty_cuffCosetAxis p c)).2 fun y hy ↦ hdist z hz y hy
    linarith
  choose rf hrf_pos hrf_lt using fun c : {c // c ∈ S} ↦ hpos_c c.1 c.2
  by_cases hS : S.Nonempty
  · let η : ℝ := min w₁ (S.attach.inf' (Finset.attach_nonempty_iff.2 hS) rf)
    have hη_pos : 0 < η := lt_min hw₁ ((Finset.lt_inf'_iff _).2 fun c _ ↦ hrf_pos c)
    refine ⟨η, hη_pos, fun c hc₁ hc₂ z hz ↦ ?_⟩
    by_cases hcS : c ∈ S
    · have hle : η ≤ rf ⟨c, hcS⟩ :=
        (min_le_right _ _).trans (Finset.inf'_le rf (Finset.mem_attach S ⟨c, hcS⟩))
      exact lt_of_le_of_lt hle (hrf_lt ⟨c, hcS⟩ z hz)
    · have hnot : ¬ (P.cuffCosetCollar p w₁ c ∩ K).Nonempty := fun hne ↦
        hcS (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hne, hc₁, hc₂⟩)
      have hznot : z ∉ P.cuffCosetCollar p w₁ c := fun hcol ↦ hnot ⟨z, hcol, hz⟩
      rw [cuffCosetCollar_def, Set.mem_ofPred_eq, not_le] at hznot
      have hle : η ≤ w₁ := min_le_left _ _
      linarith
  · refine ⟨w₁, hw₁, fun c hc₁ hc₂ z hz ↦ ?_⟩
    have hnot : ¬ (P.cuffCosetCollar p w₁ c ∩ K).Nonempty := fun hne ↦
      hS ⟨c, Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hne, hc₁, hc₂⟩⟩
    have hznot : z ∉ P.cuffCosetCollar p w₁ c := fun hcol ↦ hnot ⟨z, hcol, hz⟩
    rw [cuffCosetCollar_def, Set.mem_ofPred_eq, not_le] at hznot
    linarith

/-- Image of a seam segment `K = geodesicLine m '' Icc 0 L` and its open interior under
`H.finalHomeomorph` when `H = P.collarShiftIsotopy p hw₀ h6 hδ`. -/
private lemma finalHomeomorph_image_seamSegment (P : PantsDecomposition Γ ι) [DiscreteTopology Γ]
    (p : ι) {w₀ δ : ℝ} (hw₀ : 0 < w₀) (h6 : 6 * w₀ < δ) (hδ : P.IsCuffAxisSep δ)
    {m : PSL(2, ℝ)} {L u₁ u₂ : ℝ} {s₁ s₂ : Fin 3} (hL : 4 * w₀ < L)
    (hm₁ : ∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s₁) (u₁, t))
    (hm₂ : ∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s₂) (u₂, L - t))
    (hother : ∀ c : P.CuffCoset p,
      c ≠ ⟨s₁, QuotientGroup.mk 1⟩ → c ≠ ⟨s₂, QuotientGroup.mk 1⟩ →
      ∀ t ∈ Icc 0 L, 2 * w₀ < Metric.infDist (geodesicLine m t) (P.cuffCosetAxis p c)) :
    let H := P.collarShiftIsotopy p hw₀ h6 hδ
    H.finalHomeomorph '' (seamArc m 0 L) = seamArc m (-w₀) (L + w₀) ∧
    H.finalHomeomorph '' (geodesicLine m '' Ioo 0 L) = geodesicLine m '' Ioo (-w₀) (L + w₀) := by
  intro H
  have hval : ∀ t ∈ Icc 0 L,
      H.finalHomeomorph (geodesicLine m t) =
        geodesicLine m
          (if t ≤ w₀ then 2 * t - w₀ else if t ≤ L - w₀ then t else 2 * t - L + w₀) := by
    intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    have hinf₁ : Metric.infDist (geodesicLine m t)
        (P.cuffCosetAxis p ⟨s₁, QuotientGroup.mk 1⟩) = |t| := by
      rw [cuffCosetAxis_mk, OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hm₁ t,
        infDist_fermiCoord_range_geodesicLine]
    have hinf₂ : Metric.infDist (geodesicLine m t)
        (P.cuffCosetAxis p ⟨s₂, QuotientGroup.mk 1⟩) = |L - t| := by
      rw [cuffCosetAxis_mk, OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hm₂ t,
        infDist_fermiCoord_range_geodesicLine]
    split_ifs with h1 h2
    · have hcol : geodesicLine m t ∈ P.cuffCosetCollar p w₀ ⟨s₁, QuotientGroup.mk 1⟩ := by
        rw [cuffCosetCollar_def, Set.mem_ofPred_eq, hinf₁, abs_of_nonneg ht.1]; linarith
      rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hcol, OneMemClass.coe_one,
        OneMemClass.coe_one, one_mul, hm₁ t, fermiRadialShiftIsotopy_apply_fermiCoord, hm₁]
      congr 2
      change radialShiftFun w₀ 1 t = 2 * t - w₀
      rw [radialShiftFun_of_mem_pos hw₀ 1 ht.1 h1]; ring
    · by_cases h1b : t ≤ 2 * w₀
      · have hcol : geodesicLine m t ∈ P.cuffCosetCollar p w₀ ⟨s₁, QuotientGroup.mk 1⟩ := by
          rw [cuffCosetCollar_def, Set.mem_ofPred_eq, hinf₁, abs_of_nonneg ht.1]; exact h1b
        rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hcol, OneMemClass.coe_one,
          OneMemClass.coe_one, one_mul, hm₁ t, fermiRadialShiftIsotopy_apply_fermiCoord]
        congr 2
        change radialShiftFun w₀ 1 t = t
        exact radialShiftFun_of_ge hw₀ 1 (le_of_not_ge h1)
      · by_cases h2b : L - t ≤ 2 * w₀
        · have hcol : geodesicLine m t ∈ P.cuffCosetCollar p w₀ ⟨s₂, QuotientGroup.mk 1⟩ := by
            rw [cuffCosetCollar_def, Set.mem_ofPred_eq, hinf₂, abs_of_nonneg (by linarith [ht.2])]
            exact h2b
          rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hcol, OneMemClass.coe_one,
            OneMemClass.coe_one, one_mul, hm₂ t, fermiRadialShiftIsotopy_apply_fermiCoord]
          congr 2
          change radialShiftFun w₀ 1 (L - t) = L - t
          exact radialShiftFun_of_ge hw₀ 1 (by linarith)
        · have hnot : geodesicLine m t ∉ ⋃ c : P.CuffCoset p, P.cuffCosetCollar p w₀ c := by
            rw [Set.mem_iUnion]; rintro ⟨c, hc⟩
            rw [cuffCosetCollar_def, Set.mem_ofPred_eq] at hc
            by_cases hc₁ : c = ⟨s₁, QuotientGroup.mk 1⟩
            · subst hc₁; rw [hinf₁, abs_of_nonneg ht.1] at hc; exact h1b hc
            · by_cases hc₂ : c = ⟨s₂, QuotientGroup.mk 1⟩
              · subst hc₂; rw [hinf₂, abs_of_nonneg (by linarith [ht.2])] at hc; exact h2b hc
              · linarith [hother c hc₁ hc₂ t ht]
          exact P.collarShiftIsotopy_apply_of_not_mem p hw₀ h6 hδ 1 hnot
    · have hcol : geodesicLine m t ∈ P.cuffCosetCollar p w₀ ⟨s₂, QuotientGroup.mk 1⟩ := by
        rw [cuffCosetCollar_def, Set.mem_ofPred_eq, hinf₂, abs_of_nonneg (by linarith [ht.2])]
        linarith
      rw [P.collarShiftIsotopy_apply_of_mem p hw₀ h6 hδ 1 hcol, OneMemClass.coe_one,
        OneMemClass.coe_one, one_mul, hm₂ t, fermiRadialShiftIsotopy_apply_fermiCoord, hm₂]
      congr 2
      change radialShiftFun w₀ 1 (L - t) = L - (2 * t - L + w₀)
      rw [radialShiftFun_of_mem_pos hw₀ 1 (by linarith [ht.2]) (by linarith)]; ring
  let φ : ℝ → ℝ := fun t ↦
    if t ≤ w₀ then 2 * t - w₀ else if t ≤ L - w₀ then t else 2 * t - L + w₀
  have hφ_Icc : φ '' Icc 0 L = Icc (-w₀) (L + w₀) := by
    ext y; simp only [Set.mem_image, Set.mem_Icc]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      dsimp only [φ]; split_ifs with h1 h2 <;> constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      by_cases h1 : y ≤ w₀
      · refine ⟨(y + w₀) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [φ]; split_ifs <;> linarith
      · by_cases h2 : y ≤ L - w₀
        · refine ⟨y, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [φ]; simp only [h1, h2, ↓reduceIte]
        · refine ⟨(y + L - w₀) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [φ]; split_ifs <;> linarith
  have hφ_Ioo : φ '' Ioo 0 L = Ioo (-w₀) (L + w₀) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioo]
    constructor
    · rintro ⟨t, ⟨ht0, htL⟩, rfl⟩
      dsimp only [φ]; split_ifs with h1 h2 <;> constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      by_cases h1 : y ≤ w₀
      · refine ⟨(y + w₀) / 2, ⟨by linarith, by linarith⟩, ?_⟩
        dsimp only [φ]; split_ifs <;> linarith
      · by_cases h2 : y ≤ L - w₀
        · refine ⟨y, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [φ]; simp only [h1, h2, ↓reduceIte]
        · refine ⟨(y + L - w₀) / 2, ⟨by linarith, by linarith⟩, ?_⟩
          dsimp only [φ]; split_ifs <;> linarith
  refine ⟨?_, ?_⟩
  · rw [seamArc_def, seamArc_def, ← hφ_Icc, Set.image_image, Set.image_image]
    exact Set.image_congr fun t ht ↦ hval t ht
  · rw [← hφ_Ioo, Set.image_image, Set.image_image]
    exact Set.image_congr fun t ht ↦ hval t ⟨ht.1.le, ht.2.le⟩

/-! ### 2. Complete Extension Assembly and Pair-of-Pants Equivariant Baer Theorem -/

/-- **Pair-of-Pants Geometric Extension Theorem**: for every discrete hyperbolic pants
decomposition `P` and pants piece `p : ι`, constructs the collar-shift extension `P_ext`, ambient
isotopy `H`, extended orthogeodesic seams `m₁, m₂`, and extended fundamental closed disk
`O_ext ≃ₜ closedBall 0 1` satisfying every geometric hypothesis of
`PantsBaer.exists_equivariant_isotopy_of_two_seams_and_fundamental_disk`. -/
theorem exists_pantsExtension_geometry (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι) :
    let G := P.pantsGroup p
    ∃ (P_ext : Set ℍ) (H : TauCeti.AmbientIsotopy ℍ)
      (m₁ m₂ : PSL(2, ℝ)) (L₁ L₂ w₀ η ε₀ : ℝ)
      (O_ext : Set ℍ) (e : closedBall (0 : ℂ) 1 ≃ₜ O_ext),
      interior (P.pantsCover p) ⊆ interior P_ext ∧
      (∀ g : G, g • P_ext = P_ext) ∧
      Convex ℝ (kleinVal '' interior P_ext) ∧
      IsEquivariantAmbientIsotopy G H ∧
      (∀ (s : I) (z : ℍ), z ∉ interior (P.pantsCover p) →
        H.toContinuousMap (s, z) ∉ interior (P.pantsCover p)) ∧
      (∀ z : ℍ, z ∉ interior (P.pantsCover p) → H.finalHomeomorph z ∉ interior P_ext) ∧
      0 < L₁ ∧ 0 < L₂ ∧ 0 < η ∧ η < w₀ ∧ 0 < ε₀ ∧
      geodesicLine m₁ '' Ioo (-w₀) (L₁ + w₀) ⊆ interior P_ext ∧
      (geodesicLine m₁ (-w₀) ∉ interior P_ext ∧ geodesicLine m₁ (L₁ + w₀) ∉ interior P_ext) ∧
      Set.range (geodesicLine m₁) ∩ interior P_ext ⊆ seamArc m₁ (-w₀) (L₁ + w₀) ∧
      (∀ g : G, g ≠ 1 → Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀))
        (seamArc m₁ (-w₀) (L₁ + w₀))) ∧
      fermiCoord m₁ '' ((Icc (-w₀) 0 ∪ Icc L₁ (L₁ + w₀)) ×ˢ Icc (-ε₀) ε₀) ⊆
        (interior (P.pantsCover p))ᶜ ∧
      geodesicLine m₂ '' Ioo (-w₀) (L₂ + w₀) ⊆ interior P_ext ∧
      (geodesicLine m₂ (-w₀) ∉ interior P_ext ∧ geodesicLine m₂ (L₂ + w₀) ∉ interior P_ext) ∧
      Set.range (geodesicLine m₂) ∩ interior P_ext ⊆ seamArc m₂ (-w₀) (L₂ + w₀) ∧
      (∀ g : G, g ≠ 1 → Disjoint (g • seamArc m₂ (-w₀) (L₂ + w₀))
        (seamArc m₂ (-w₀) (L₂ + w₀))) ∧
      fermiCoord m₂ '' ((Icc (-w₀) 0 ∪ Icc L₂ (L₂ + w₀)) ×ˢ Icc (-ε₀) ε₀) ⊆
        (interior (P.pantsCover p))ᶜ ∧
      (∀ g : G, Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀)) (seamArc m₂ (-w₀) (L₂ + w₀))) ∧
      (∀ u : closedBall (0 : ℂ) 1, (u : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (e u : ℍ) ∈ frontier O_ext) ∧
      kleinVal '' O_ext = TauCeti.filledHull (kleinVal '' frontier O_ext) ∧
      interior O_ext ⊆ interior P_ext ∧
      frontier O_ext ⊆ (interior P_ext)ᶜ ∪
        (⋃ g : G, g • seamArc m₁ (-w₀) (L₁ + w₀)) ∪
        (⋃ g : G, g • seamArc m₂ (-w₀) (L₂ + w₀)) ∧
      (∀ g : G, g ≠ 1 → Disjoint (g • interior O_ext) (interior O_ext)) ∧
      interior P_ext ⊆ ⋃ g : G, g • O_ext := by
  intro G
  obtain ⟨δ, hδpos, hδ⟩ := P.exists_pos_isCuffAxisSep
  have hsub := P.hex_side_subset p
  obtain ⟨hL₁, hside₁, ⟨u₁, hm₁_a, hm₁_La⟩, ⟨u₂, hm₁_b, hm₁_Lb⟩⟩ :=
    P.seam_ortho_coords p (i := 3) (s₁ := 1) (s₂ := 2)
      (commonPerpendicular (P.isCCW p).areUltraparallel_12)
      hsub.2.2.2.1 (by rw [P.axis_def]; exact areOrthogonal_left_commonPerpendicular _)
      (by rw [P.axis_def]; exact (areOrthogonal_commonPerpendicular_right _).symm)
      (hsub.2.2.1 (P.hex_vertex_mem_side_right p 2))
      (hsub.2.2.2.2.1 (P.hex_vertex_mem_side_left p 4))
      ⟨by simp [cuffSide_def], by simp [cuffSide_def]⟩
      ⟨by simp [cuffSide_def], by simp [cuffSide_def]⟩
  obtain ⟨hL₂, hside₂, ⟨v₁, hm₂_a, hm₂_La⟩, ⟨v₂, hm₂_b, hm₂_Lb⟩⟩ :=
    P.seam_ortho_coords p (i := 5) (s₁ := 2) (s₂ := 0)
      (commonPerpendicular (P.isCCW p).areUltraparallel_20)
      hsub.2.2.2.2.2 (by rw [P.axis_def]; exact areOrthogonal_left_commonPerpendicular _)
      (by rw [P.axis_def]; exact (areOrthogonal_commonPerpendicular_right _).symm)
      (hsub.2.2.2.2.1 (P.hex_vertex_mem_side_right p 4))
      (hsub.1 (P.hex_vertex_mem_side_left p 0))
      ⟨by simp [cuffSide_def], by simp [cuffSide_def]⟩
      ⟨by simp [cuffSide_def], by simp [cuffSide_def]⟩
  set m₁ := geodesicBetween ((P.hex p).vertex 3) ((P.hex p).vertex (3 + 1))
  set L₁ := dist ((P.hex p).vertex 3) ((P.hex p).vertex (3 + 1))
  set m₂ := geodesicBetween ((P.hex p).vertex 5) ((P.hex p).vertex (5 + 1))
  set L₂ := dist ((P.hex p).vertex 5) ((P.hex p).vertex (5 + 1))
  have hS1_eq : P.seamSegment p 1 = seamArc m₁ 0 L₁ := by
    rw [seamSegment_def, seamSide_def]; exact hside₁
  have hS2_eq : P.seamSegment p 2 = seamArc m₂ 0 L₂ := by
    rw [seamSegment_def, seamSide_def]; exact hside₂
  have h_end₁ : ∀ z ∈ P.seamSegment p 1, ∀ s : Fin 3,
      z ∈ (P.hex p).side (cuffSide s) → s = 1 ∨ s = 2 := by
    intro z hz s hs
    fin_cases s
    · exfalso
      exact Set.disjoint_left.1
        (P.hex_disjoint_side_of_nonadjacent p (i := 0) (j := 3) (by decide) (by decide) (by decide))
        (by simpa [cuffSide_def] using hs) (by simpa [seamSegment_def, seamSide_def] using hz)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h_end₂ : ∀ z ∈ P.seamSegment p 2, ∀ s : Fin 3,
      z ∈ (P.hex p).side (cuffSide s) → s = 2 ∨ s = 0 := by
    intro z hz s hs
    fin_cases s
    · exact Or.inr rfl
    · exfalso
      exact Set.disjoint_left.1
        (P.hex_disjoint_side_of_nonadjacent p (i := 2) (j := 5) (by decide) (by decide) (by decide))
        (by simpa [cuffSide_def] using hs) (by simpa [seamSegment_def, seamSide_def] using hz)
    · exact Or.inl rfl
  obtain ⟨η₁, hη₁, hdist₁⟩ := P.exists_pos_infDist_other_cuffs_of_seam p 1 h_end₁ hδpos hδ
  obtain ⟨η₂, hη₂, hdist₂⟩ := P.exists_pos_infDist_other_cuffs_of_seam p 2 h_end₂ hδpos hδ
  let w₀ : ℝ := min (δ / 7) (min (L₁ / 5) (min (L₂ / 5) (min (η₁ / 3) (η₂ / 3))))
  have hw₀ : 0 < w₀ :=
    lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by positivity) (by positivity))))
  have h6 : 6 * w₀ < δ := by have : w₀ ≤ δ / 7 := min_le_left _ _; linarith
  have h4L₁ : 4 * w₀ < L₁ := by
    have : w₀ ≤ L₁ / 5 := (min_le_right _ _).trans (min_le_left _ _); linarith
  have h4L₂ : 4 * w₀ < L₂ := by
    have : w₀ ≤ L₂ / 5 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have h2η₁ : 2 * w₀ < η₁ := by
    have : w₀ ≤ η₁ / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have h2η₂ : 2 * w₀ < η₂ := by
    have : w₀ ≤ η₂ / 3 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  let H := P.collarShiftIsotopy p hw₀ h6 hδ
  let P_ext := P.pantsExtCover p hw₀ h6 hδ
  have hH_smul : ∀ (g : G) (z : ℍ), H.finalHomeomorph (g • z) = g • H.finalHomeomorph z :=
    P.collarShiftIsotopy_finalHomeomorph_smul p hw₀ h6 hδ
  obtain ⟨hS1_img, hS1_int_img⟩ := P.finalHomeomorph_image_seamSegment p hw₀ h6 hδ h4L₁
    hm₁_a hm₁_b fun c hc₁ hc₂ t ht ↦ lt_trans h2η₁
      (hdist₁ c hc₁ hc₂ (geodesicLine m₁ t) (by rw [hS1_eq, seamArc_def]; exact ⟨t, ht, rfl⟩))
  obtain ⟨hS2_img, hS2_int_img⟩ := P.finalHomeomorph_image_seamSegment p hw₀ h6 hδ h4L₂
    hm₂_a hm₂_b fun c hc₁ hc₂ t ht ↦ lt_trans h2η₂
      (hdist₂ c hc₁ hc₂ (geodesicLine m₂ t) (by rw [hS2_eq, seamArc_def]; exact ⟨t, ht, rfl⟩))
  have hIoo_sub_int : ∀ (k : Fin 3) (m : PSL(2, ℝ)) (L u_a u_b : ℝ) (s_a s_b : Fin 3),
      P.seamSegment p k = seamArc m 0 L →
      (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s_a) (u_a, t)) →
      (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s_b) (u_b, L - t)) →
      (∀ c : P.CuffCoset p, c ≠ ⟨s_a, QuotientGroup.mk 1⟩ → c ≠ ⟨s_b, QuotientGroup.mk 1⟩ →
        ∀ z ∈ P.seamSegment p k, 0 < Metric.infDist z (P.cuffCosetAxis p c)) →
      geodesicLine m '' Ioo 0 L ⊆ interior (P.pantsCover p) := by
    intro k m L u_a u_b s_a s_b hSk hm_a hm_b hoth
    rintro _ ⟨t, ht, rfl⟩
    have hmem_sk : geodesicLine m t ∈ P.seamSegment p k := by
      rw [hSk, seamArc_def]; exact ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    have hmem_cov : geodesicLine m t ∈ P.pantsCover p :=
      P.seamSegment_subset_pantsCover p k hmem_sk
    have hnot_fr : geodesicLine m t ∉ frontier (P.pantsCover p) := by
      rw [P.frontier_pantsCover_eq_iUnion_axes p, Set.mem_iUnion]
      rintro ⟨g, hg⟩
      rw [Set.mem_iUnion] at hg
      obtain ⟨s, hs⟩ := hg
      have h0 : Metric.infDist (geodesicLine m t)
          (P.cuffCosetAxis p ⟨s, QuotientGroup.mk g⟩) = 0 :=
        Metric.infDist_zero_of_mem (by rw [cuffCosetAxis_mk]; exact hs)
      by_cases hca : (⟨s, QuotientGroup.mk g⟩ : P.CuffCoset p) = ⟨s_a, QuotientGroup.mk 1⟩
      · rw [hca, cuffCosetAxis_mk, OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hm_a t,
          infDist_fermiCoord_range_geodesicLine, abs_of_pos ht.1] at h0
        linarith [ht.1]
      · by_cases hcb : (⟨s, QuotientGroup.mk g⟩ : P.CuffCoset p) = ⟨s_b, QuotientGroup.mk 1⟩
        · rw [hcb, cuffCosetAxis_mk, OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hm_b t,
            infDist_fermiCoord_range_geodesicLine, abs_of_pos (by linarith [ht.2])] at h0
          linarith [ht.2]
        · linarith [hoth ⟨s, QuotientGroup.mk g⟩ hca hcb (geodesicLine m t) hmem_sk]
    have hfr_eq : frontier (P.pantsCover p) = P.pantsCover p \ interior (P.pantsCover p) := by
      rw [frontier, (P.isClosed_pantsCover p).closure_eq]
    rw [hfr_eq] at hnot_fr
    exact not_not.mp fun hi ↦ hnot_fr ⟨hmem_cov, hi⟩
  have hm₁_in : geodesicLine m₁ '' Ioo (-w₀) (L₁ + w₀) ⊆ interior P_ext := by
    change geodesicLine m₁ '' Ioo (-w₀) (L₁ + w₀) ⊆ interior (P.pantsExtCover p hw₀ h6 hδ)
    rw [← hS1_int_img, P.interior_pantsExtCover_eq_image p hw₀ h6 hδ]
    exact Set.image_mono (hIoo_sub_int 1 m₁ L₁ u₁ u₂ 1 2 hS1_eq hm₁_a hm₁_b
      fun c hc₁ hc₂ z hz ↦ lt_trans hη₁ (hdist₁ c hc₁ hc₂ z hz))
  have hm₂_in : geodesicLine m₂ '' Ioo (-w₀) (L₂ + w₀) ⊆ interior P_ext := by
    change geodesicLine m₂ '' Ioo (-w₀) (L₂ + w₀) ⊆ interior (P.pantsExtCover p hw₀ h6 hδ)
    rw [← hS2_int_img, P.interior_pantsExtCover_eq_image p hw₀ h6 hδ]
    exact Set.image_mono (hIoo_sub_int 2 m₂ L₂ v₁ v₂ 2 0 hS2_eq hm₂_a hm₂_b
      fun c hc₁ hc₂ z hz ↦ lt_trans hη₂ (hdist₂ c hc₁ hc₂ z hz))
  have hline_bounds : ∀ (m : PSL(2, ℝ)) (L u_a u_b : ℝ) (s_a s_b : Fin 3),
      (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s_a) (u_a, t)) →
      (∀ t : ℝ, geodesicLine m t = fermiCoord (P.axis p s_b) (u_b, L - t)) →
      ∀ t : ℝ, geodesicLine m t ∈ interior P_ext → -w₀ < t ∧ t < L + w₀ := by
    intro m L u_a u_b s_a s_b hm_a hm_b t ht
    rw [P.interior_pantsExtCover_eq_iInter_shiftedLeftHalfPlane p hw₀ h6 hδ] at ht
    have ha := Set.mem_iInter₂.1 ht 1 s_a
    have hb := Set.mem_iInter₂.1 ht 1 s_b
    rw [OneMemClass.coe_one, one_mul, hm_a t, mem_shiftedLeftHalfPlane_iff_fermiCoord] at ha
    rw [OneMemClass.coe_one, one_mul, hm_b t, mem_shiftedLeftHalfPlane_iff_fermiCoord] at hb
    exact ⟨ha, by linarith⟩
  have hm₁_ends : geodesicLine m₁ (-w₀) ∉ interior P_ext ∧
      geodesicLine m₁ (L₁ + w₀) ∉ interior P_ext :=
    ⟨fun h ↦ by linarith [(hline_bounds m₁ L₁ u₁ u₂ 1 2 hm₁_a hm₁_b (-w₀) h).1],
     fun h ↦ by linarith [(hline_bounds m₁ L₁ u₁ u₂ 1 2 hm₁_a hm₁_b (L₁ + w₀) h).2]⟩
  have hm₁_line : Set.range (geodesicLine m₁) ∩ interior P_ext ⊆ seamArc m₁ (-w₀) (L₁ + w₀) := by
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    have hb := hline_bounds m₁ L₁ u₁ u₂ 1 2 hm₁_a hm₁_b t ht
    rw [seamArc_def]; exact ⟨t, ⟨hb.1.le, hb.2.le⟩, rfl⟩
  have hm₂_ends : geodesicLine m₂ (-w₀) ∉ interior P_ext ∧
      geodesicLine m₂ (L₂ + w₀) ∉ interior P_ext :=
    ⟨fun h ↦ by linarith [(hline_bounds m₂ L₂ v₁ v₂ 2 0 hm₂_a hm₂_b (-w₀) h).1],
     fun h ↦ by linarith [(hline_bounds m₂ L₂ v₁ v₂ 2 0 hm₂_a hm₂_b (L₂ + w₀) h).2]⟩
  have hm₂_line : Set.range (geodesicLine m₂) ∩ interior P_ext ⊆ seamArc m₂ (-w₀) (L₂ + w₀) := by
    rintro _ ⟨⟨t, rfl⟩, ht⟩
    have hb := hline_bounds m₂ L₂ v₁ v₂ 2 0 hm₂_a hm₂_b t ht
    rw [seamArc_def]; exact ⟨t, ⟨hb.1.le, hb.2.le⟩, rfl⟩
  have hsmul_img_seam : ∀ (g : G) (k : Fin 3) (m : PSL(2, ℝ)) (L : ℝ),
      H.finalHomeomorph '' P.seamSegment p k = seamArc m (-w₀) (L + w₀) →
      g • seamArc m (-w₀) (L + w₀) = H.finalHomeomorph '' (g • P.seamSegment p k) := by
    intro g k m L himg
    ext w; simp only [Set.mem_smul_set, Set.mem_image]
    constructor
    · rintro ⟨_, hm, rfl⟩
      rw [← himg] at hm; obtain ⟨x, hx, rfl⟩ := hm
      exact ⟨g • x, ⟨x, hx, rfl⟩, hH_smul g x⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨H.finalHomeomorph x, himg ▸ ⟨x, hx, rfl⟩, (hH_smul g x).symm⟩
  have hS1_H : H.finalHomeomorph '' P.seamSegment p 1 = seamArc m₁ (-w₀) (L₁ + w₀) := by
    rw [hS1_eq]; exact hS1_img
  have hS2_H : H.finalHomeomorph '' P.seamSegment p 2 = seamArc m₂ (-w₀) (L₂ + w₀) := by
    rw [hS2_eq]; exact hS2_img
  have hm₁_disj : ∀ g : G, g ≠ 1 →
      Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀)) (seamArc m₁ (-w₀) (L₁ + w₀)) := by
    intro g hg
    obtain ⟨γ, hγ, hγx⟩ := (P.mem_pantsGroup_iff p g.1).1 g.2
    have hγne : (⟨γ, hγ⟩ : P.pantsSubgroup p) ≠ 1 := fun h ↦
      hg (Subtype.ext (by
        rw [← hγx]; exact congrArg (fun a : P.pantsSubgroup p ↦ (a.1 : PSL(2, ℝ))) h))
    rw [hsmul_img_seam g 1 m₁ L₁ hS1_H, ← hS1_H,
      Set.disjoint_image_iff H.finalHomeomorph.injective]
    have h := P.disjoint_smul_seamSegment p 1 hγne
    simpa [Subgroup.smul_def, ← hγx] using h
  have hm₂_disj : ∀ g : G, g ≠ 1 →
      Disjoint (g • seamArc m₂ (-w₀) (L₂ + w₀)) (seamArc m₂ (-w₀) (L₂ + w₀)) := by
    intro g hg
    obtain ⟨γ, hγ, hγx⟩ := (P.mem_pantsGroup_iff p g.1).1 g.2
    have hγne : (⟨γ, hγ⟩ : P.pantsSubgroup p) ≠ 1 := fun h ↦
      hg (Subtype.ext (by
        rw [← hγx]; exact congrArg (fun a : P.pantsSubgroup p ↦ (a.1 : PSL(2, ℝ))) h))
    rw [hsmul_img_seam g 2 m₂ L₂ hS2_H, ← hS2_H,
      Set.disjoint_image_iff H.finalHomeomorph.injective]
    have h := P.disjoint_smul_seamSegment p 2 hγne
    simpa [Subgroup.smul_def, ← hγx] using h
  have hm₁₂_disj : ∀ g : G,
      Disjoint (g • seamArc m₁ (-w₀) (L₁ + w₀)) (seamArc m₂ (-w₀) (L₂ + w₀)) := by
    intro g
    obtain ⟨γ, hγ, hγx⟩ := (P.mem_pantsGroup_iff p g.1).1 g.2
    rw [hsmul_img_seam g 1 m₁ L₁ hS1_H, ← hS2_H,
      Set.disjoint_image_iff H.finalHomeomorph.injective]
    have h := P.disjoint_smul_seamSegment_of_ne p (by decide : (1 : Fin 3) ≠ 2) ⟨γ, hγ⟩ 1
    simpa [Subgroup.smul_def, ← hγx] using h
  have hstubs_out : ∀ (m : PSL(2, ℝ)) (L : ℝ) (s_a s_b : Fin 3),
      (∀ t r : ℝ, fermiCoord m (t, r) ∈ leftHalfPlane (P.axis p s_a) ↔ 0 < t) →
      (∀ t r : ℝ, fermiCoord m (t, r) ∈ leftHalfPlane (P.axis p s_b) ↔ t < L) →
      fermiCoord m '' ((Icc (-w₀) 0 ∪ Icc L (L + w₀)) ×ˢ Icc (-1 : ℝ) 1) ⊆
        (interior (P.pantsCover p))ᶜ := by
    intro m L s_a s_b hLa hLb
    rintro _ ⟨⟨t, r⟩, ⟨ht, _⟩, rfl⟩ hin
    rw [P.interior_pantsCover_eq_iInter_leftHalfPlane p] at hin
    rcases ht with ⟨_, ht0⟩ | ⟨htL, _⟩
    · have hL := Set.mem_iInter₂.1 hin 1 s_a
      rw [OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hLa] at hL; linarith
    · have hL := Set.mem_iInter₂.1 hin 1 s_b
      rw [OneMemClass.coe_one, OneMemClass.coe_one, one_smul, hLb] at hL; linarith
  let O_ext : Set ℍ := H.finalHomeomorph '' P.pantsOctagon p
  obtain ⟨e₀, he₀_fr⟩ := P.exists_homeomorph_closedBall_pantsOctagon p
  let eH : P.pantsOctagon p ≃ₜ O_ext := H.finalHomeomorph.image (P.pantsOctagon p)
  let e : closedBall (0 : ℂ) 1 ≃ₜ O_ext := e₀.trans eH
  have he_fr : ∀ u : closedBall (0 : ℂ) 1,
      (u : ℂ) ∈ sphere (0 : ℂ) 1 ↔ (e u : ℍ) ∈ frontier O_ext := by
    intro u
    rw [he₀_fr u]
    change (e₀ u : ℍ) ∈ frontier (P.pantsOctagon p) ↔
      H.finalHomeomorph (e₀ u : ℍ) ∈ frontier (H.finalHomeomorph '' P.pantsOctagon p)
    rw [← H.finalHomeomorph.image_frontier, H.finalHomeomorph.injective.mem_set_image]
  have hO_hull : kleinVal '' O_ext = TauCeti.filledHull (kleinVal '' frontier O_ext) := by
    have hK_cpt : IsCompact (kleinVal '' O_ext) :=
      ((P.isCompact_pantsOctagon p).image H.finalHomeomorph.continuous).image
        (continuous_subtype_val.comp kleinHomeomorph.continuous)
    have hklein_oe : IsOpenEmbedding kleinVal :=
      (isOpen_ball.isOpenEmbedding_subtypeVal).comp kleinHomeomorph.isOpenEmbedding
    have hfr_eq : frontier (kleinVal '' O_ext) = kleinVal '' frontier O_ext := by
      have h1 : kleinVal ⁻¹' frontier (kleinVal '' O_ext) = frontier O_ext := by
        rw [hklein_oe.isOpenMap.preimage_frontier_eq_frontier_preimage hklein_oe.continuous,
          hklein_oe.injective.preimage_image]
      have hsub_ball : frontier (kleinVal '' O_ext) ⊆ Set.range kleinVal := by
        have hcl : frontier (kleinVal '' O_ext) ⊆ kleinVal '' O_ext := by
          rw [frontier, hK_cpt.isClosed.closure_eq]; exact Set.sdiff_subset
        exact hcl.trans (Set.image_subset_range _ _)
      ext w
      constructor
      · intro hw
        obtain ⟨z, rfl⟩ := hsub_ball hw
        exact ⟨z, (Set.ext_iff.1 h1 z).1 hw, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact (Set.ext_iff.1 h1 z).2 hz
    let eK : closedBall (0 : ℂ) 1 ≃ₜ kleinVal '' O_ext :=
      e.trans (hklein_oe.isEmbedding.homeomorphImage O_ext)
    rw [← hfr_eq]
    refine eq_filledHull_frontier_of_homeomorph_closedBall hK_cpt eK fun u ↦ ?_
    rw [he_fr u, hfr_eq]
    exact (hklein_oe.injective.mem_set_image).symm
  have hO_intP : interior O_ext ⊆ interior P_ext := by
    change interior (H.finalHomeomorph '' P.pantsOctagon p) ⊆
      interior (P.pantsExtCover p hw₀ h6 hδ)
    rw [P.interior_pantsExtCover_eq_image p hw₀ h6 hδ, ← H.finalHomeomorph.image_interior]
    refine Set.image_mono (interior_mono fun z hz ↦ ?_)
    rw [P.pantsCover_eq_iUnion_pantsOctagon p]
    exact Set.mem_iUnion.2 ⟨1, by simpa using hz⟩
  have hO_fr : frontier O_ext ⊆ (interior P_ext)ᶜ ∪
      (⋃ g : G, g • seamArc m₁ (-w₀) (L₁ + w₀)) ∪
      (⋃ g : G, g • seamArc m₂ (-w₀) (L₂ + w₀)) := by
    dsimp only [O_ext]
    rw [← H.finalHomeomorph.image_frontier]
    rintro _ ⟨z, hz, rfl⟩
    rcases P.frontier_pantsOctagon_subset p hz with (hout | hm1) | hm2
    · exact Or.inl (Or.inl (P.collarShiftIsotopy_final_out p hw₀ h6 hδ z hout))
    · obtain ⟨g, u, hu, rfl⟩ := Set.mem_iUnion.1 hm1
      refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨g, ?_⟩))
      rw [hsmul_img_seam g 1 m₁ L₁ hS1_H]
      exact ⟨g • u, ⟨u, hu, rfl⟩, rfl⟩
    · obtain ⟨g, u, hu, rfl⟩ := Set.mem_iUnion.1 hm2
      refine Or.inr (Set.mem_iUnion.2 ⟨g, ?_⟩)
      rw [hsmul_img_seam g 2 m₂ L₂ hS2_H]
      exact ⟨g • u, ⟨u, hu, rfl⟩, rfl⟩
  have hO_disj : ∀ g : G, g ≠ 1 → Disjoint (g • interior O_ext) (interior O_ext) := by
    intro g hg
    obtain ⟨γ, hγ, hγx⟩ := (P.mem_pantsGroup_iff p g.1).1 g.2
    have hγne : (⟨γ, hγ⟩ : P.pantsSubgroup p) ≠ 1 := fun h ↦
      hg (Subtype.ext (by
        rw [← hγx]; exact congrArg (fun a : P.pantsSubgroup p ↦ (a.1 : PSL(2, ℝ))) h))
    have hsm : g • interior O_ext = H.finalHomeomorph '' (g • interior (P.pantsOctagon p)) := by
      dsimp only [O_ext]
      rw [← H.finalHomeomorph.image_interior]
      ext w; simp only [Set.mem_smul_set, Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨g • x, ⟨x, hx, rfl⟩, hH_smul g x⟩,
        by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
           exact ⟨H.finalHomeomorph x, ⟨x, hx, rfl⟩, (hH_smul g x).symm⟩⟩
    rw [hsm, show interior O_ext = H.finalHomeomorph '' interior (P.pantsOctagon p) from
      (H.finalHomeomorph.image_interior _).symm,
      Set.disjoint_image_iff H.finalHomeomorph.injective]
    have h := P.disjoint_smul_interior_pantsOctagon p hγne
    simpa [Subgroup.smul_def, ← hγx] using h
  have hO_tile : interior P_ext ⊆ ⋃ g : G, g • O_ext := by
    intro w hw
    have hwP : w ∈ P.pantsExtCover p hw₀ h6 hδ := interior_subset hw
    rw [pantsExtCover_def] at hwP
    obtain ⟨z, hz, rfl⟩ := hwP
    rw [P.pantsCover_eq_iUnion_pantsOctagon p, Set.mem_iUnion] at hz
    obtain ⟨⟨γ, hγ⟩, u, hu, rfl⟩ := hz
    let g : G := ⟨(γ : PSL(2, ℝ)), (P.mem_pantsGroup_iff p _).2 ⟨γ, hγ, rfl⟩⟩
    refine Set.mem_iUnion.2 ⟨g, H.finalHomeomorph u, ⟨u, hu, rfl⟩, (hH_smul g u).symm⟩
  exact ⟨P_ext, H, m₁, m₂, L₁, L₂, w₀, w₀ / 2, 1, O_ext, e,
    P.interior_pantsCover_subset_interior_pantsExtCover p hw₀ h6 hδ,
    P.smul_pantsExtCover p hw₀ h6 hδ,
    P.convex_kleinVal_interior_pantsExtCover p hw₀ h6 hδ,
    P.isEquivariantAmbientIsotopy_collarShiftIsotopy p hw₀ h6 hδ,
    P.collarShiftIsotopy_out p hw₀ h6 hδ,
    P.collarShiftIsotopy_final_out p hw₀ h6 hδ,
    hL₁, hL₂, half_pos hw₀, half_lt_self hw₀, one_pos,
    hm₁_in, hm₁_ends, hm₁_line, hm₁_disj, hstubs_out m₁ L₁ 1 2 hm₁_La hm₁_Lb,
    hm₂_in, hm₂_ends, hm₂_line, hm₂_disj, hstubs_out m₂ L₂ 2 0 hm₂_La hm₂_Lb,
    hm₁₂_disj, he_fr, hO_hull, hO_intP, hO_fr, hO_disj, hO_tile⟩

/-- **Pair-of-Pants Equivariant Baer Theorem for `P.pantsCover p`**:
every `P.pantsSubgroup p`-equivariant homeomorphism `f : ℍ ≃ₜ ℍ` fixing
`(interior (P.pantsCover p))ᶜ` pointwise is `P.pantsSubgroup p`-equivariantly ambient-isotopic
to `id` relative to `(interior (P.pantsCover p))ᶜ`. -/
theorem exists_equivariant_isotopy_of_fix_compl_interior_pantsCover
    (P : PantsDecomposition Γ ι) [DiscreteTopology Γ] (p : ι)
    (f : ℍ ≃ₜ ℍ)
    (hf_eq : ∀ (g : P.pantsSubgroup p) (z : ℍ),
      f ((g.1 : PSL(2, ℝ)) • z) = (g.1 : PSL(2, ℝ)) • f z)
    (hf_out : ∀ z : ℍ, z ∉ interior (P.pantsCover p) → f z = z) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      (∀ (s : I) (g : P.pantsSubgroup p) (z : ℍ),
        Φ.toContinuousMap (s, (g.1 : PSL(2, ℝ)) • z) =
          (g.1 : PSL(2, ℝ)) • Φ.toContinuousMap (s, z)) ∧
      (∀ (s : I) (z : ℍ), z ∉ interior (P.pantsCover p) → Φ.toContinuousMap (s, z) = z) ∧
      Φ.finalHomeomorph = f := by
  let G := P.pantsGroup p
  obtain ⟨P_ext, H, m₁, m₂, L₁, L₂, w₀, η, ε₀, O_ext, e,
    hP_cov_sub, hP_ext_inv, hP_convex, hH_eq, hH_out, hH_final,
    hL₁, hL₂, hη, hηw, hε₀,
    hm₁_in, hm₁_ends, hm₁_line, hm₁_disj, hm₁_stubs,
    hm₂_in, hm₂_ends, hm₂_line, hm₂_disj, hm₂_stubs,
    hm₁₂_disj, he_fr, hO_hull, hO_intP, hO_fr, hO_disj, hO_tile⟩ :=
    P.exists_pantsExtension_geometry p
  have hf_eq' : ∀ (g : G) (z : ℍ), f (g • z) = g • f z := by
    intro ⟨x, hx⟩ z
    obtain ⟨γ, hγ, rfl⟩ := (P.mem_pantsGroup_iff p x).1 hx
    exact hf_eq ⟨γ, hγ⟩ z
  obtain ⟨Φ, hΦ_eq, hΦ_out, hΦ_fin⟩ :=
    @exists_equivariant_isotopy_of_two_seams_and_fundamental_disk G
      (P.discreteTopology_pantsGroup p) _ _
      hP_cov_sub hP_ext_inv hP_convex H hH_eq hH_out hH_final
      m₁ m₂ _ _ _ _ _ hL₁ hL₂ hη hηw hε₀
      hm₁_in hm₁_ends hm₁_line hm₁_disj hm₁_stubs
      hm₂_in hm₂_ends hm₂_line hm₂_disj hm₂_stubs
      hm₁₂_disj _ e he_fr hO_hull hO_intP hO_fr hO_disj hO_tile f hf_eq' hf_out
  exact ⟨Φ, (P.isEquivariantAmbientIsotopy_pantsGroup_iff p Φ).1 hΦ_eq, hΦ_out, hΦ_fin⟩

end PantsDecomposition

end TauCeti.UpperHalfPlane
