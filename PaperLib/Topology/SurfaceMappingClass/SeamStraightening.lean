module

public import PaperLib.Topology.SurfaceMappingClass.SeamBigon
public import PaperLib.Topology.SurfaceMappingClass.SeamApproximation

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.FilledHull

/-!
# Equivariant Straightening of Transverse Orthogeodesic Seams

This module completes Step C of the equivariant orthogeodesic seam-straightening pipeline and
assembles the full single-seam straightening theorem used by `PantsBaer`:

1. **Step C (`exists_equivariant_isotopy_fixing_seam_of_no_crossings`)**:
   Given a transverse seam map `f : ℍ ≃ₜ ℍ` with `seamCrossings G m L_m w₀ η f = ∅`, the curve
   `α(t) = f (seamParam m (-η) (L_m + η) t)` and `β(t) = seamParam m (-η) (L_m + η) t` meet only
   at their shared endpoints `m(-η)` and `m(L_m + η)`, bounding a single bigon disk `D₀` disjoint
   from `M`, all non-identity translates `h • m̂`, and all non-identity translates `h • D₀`.
   - **Part 1**: Using `TauCeti.exists_ambientIsotopy_bigon_push` in `chordToVertical m false`
     coordinates on a shrunk open neighborhood `U'`, we push `α` strictly into the interior of a
     thin `G`-disjoint Fermi rectangle `R_ext` around `m '' [-η', L_m + η']` (`η < η' < w₀`)
     while keeping `(interior P_ext)ᶜ`, `M`, and `m̂` fixed pointwise.
   - **Part 2**: Inside `R_ext` (identified with `closedBall (0 : ℂ) 1` via
     `TauCeti.unitSquareHomeomorphClosedBall`), closed-ball crosscut isotopy straightens the
     pushed crosscut pointwise onto `seamParam m (-η') (L_m + η')` rel `∂ R_ext`.
     Extending by identity and equivariantizing yields a `G`-equivariant isotopy fixing
     `(interior P_ext)ᶜ ∪ M` pointwise such that `f.trans Φ.finalHomeomorph` fixes the entire
     seam `seamArc m (-w₀) (L_m + w₀)` pointwise.

2. **Full Single-Seam Straightening (`exists_equivariant_isotopy_fixing_seam`)**:
   Composes Step A (`exists_equivariant_isotopy_transverse_seam`), Step B
   (`exists_equivariant_isotopy_no_seamCrossings`), and Step C
   (`exists_equivariant_isotopy_fixing_seam_of_no_crossings`).
-/

public section

open scoped UpperHalfPlane MatrixGroups unitInterval Topology Pointwise
open Function Set Filter Metric

namespace TauCeti.UpperHalfPlane

section SeamStraightening

/-! ### 1. Disjointness and Safe Neighborhood of the Crossing-Free Seam Bigon -/

/-- When `seamCrossings = ∅`, the closed bigon disk `D₀ = seamBigonDiskH m L_m η f 0 1` lies
inside `interior P_ext`, is disjoint from `M`, all non-identity translates `h • m̂`, and all
non-identity translates `h • D₀`, and its interior curve lies strictly in `{re > 0}` under
`chordToVertical m false`. -/
private lemma no_crossings_bigon_props {G : Subgroup PSL(2, ℝ)}
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hno : seamCrossings G m L_m w₀ η f = ∅) :
    let α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
    let J₀ : Set ℂ := seamBigonBoundary m L_m η f 0 1
    let D₀ : Set ℂ := seamBigonDisk m L_m η f 0 1
    let D₀_H : Set ℍ := seamBigonDiskH m L_m η f 0 1
    TauCeti.IsJordanCurve J₀ ∧
    D₀ ⊆ ball (0 : ℂ) 1 ∧
    IsCompact D₀_H ∧
    D₀_H ⊆ interior P_ext ∧
    Disjoint D₀_H M ∧
    (∀ h : G, h ≠ 1 → Disjoint D₀_H (h • seamArc m (-w₀) (L_m + w₀))) ∧
    (∀ h : G, h ≠ 1 → Disjoint (h • D₀_H) D₀_H) ∧
    (∀ t ∈ Ioo (0 : I) 1, 0 < (chordToVertical m false (kleinVal (α t))).re) := by
  classical
  intro α J₀ D₀ D₀_H
  rcases (isTransverseSeamMap_def ..).mp hf with
    ⟨hf_eq, hf_out, hf_M, hf_stubs, ⟨u₀, -, r₀, hr₀, hcru₀, hst₀⟩, -, -, -⟩
  have hα_cont : Continuous (fun t : I ↦ kleinVal (α t)) :=
    continuous_kleinVal_seamArc m L_m η f
  have hα_inj : Injective (fun t : I ↦ kleinVal (α t)) :=
    injective_kleinVal_seamArc m hL hη f
  have hα0 : α 0 = geodesicLine m (-η) := by
    simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
    exact hf_stubs (-η) (Or.inl ⟨by linarith, le_rfl⟩)
  have hα1 : α 1 = geodesicLine m (L_m + η) := by
    simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith⟩)
  have hno_cross : ∀ t ∈ Ioo (0 : I) 1, ∀ g : G, α t ∉ g • seamArc m (-w₀) (L_m + w₀) :=
    fun t ht g hmem ↦ by
      have htX : t ∈ seamCrossings G m L_m w₀ η f := ⟨ht, g, hmem⟩
      rw [hno] at htX; exact htX
  have hseg_eq : segment ℝ (kleinVal (α 0)) (kleinVal (α 1)) =
      kleinVal '' seamArc m (-η) (L_m + η) := by
    rw [hα0, hα1, image_kleinVal_seamArc m (by linarith)]
  have hdisj_int : Disjoint ((fun t : I ↦ kleinVal (α t)) '' Ioo (0 : I) 1)
      (segment ℝ (kleinVal (α 0)) (kleinVal (α 1))) := by
    rw [Set.disjoint_left, hseg_eq]
    rintro _ ⟨t, ht, rfl⟩ ⟨z, hz, hzEq⟩
    have h1 : α t = z := kleinHomeomorph.injective (Subtype.ext hzEq.symm)
    have hm_sub : seamArc m (-η) (L_m + η) ⊆ (1 : G) • seamArc m (-w₀) (L_m + w₀) := by
      rw [one_smul, seamArc_def, seamArc_def]
      exact Set.image_mono (Icc_subset_Icc (by linarith) (by linarith))
    exact hno_cross t ht 1 (h1 ▸ hm_sub hz)
  have hJ₀ : TauCeti.IsJordanCurve J₀ := by
    let γ₁ : Path (kleinVal (α 0)) (kleinVal (α 1)) := ⟨⟨fun t ↦ kleinVal (α t), hα_cont⟩, rfl, rfl⟩
    let γ₂ : Path (kleinVal (α 0)) (kleinVal (α 1)) :=
      TauCeti.complexSegmentPath (kleinVal (α 0)) (kleinVal (α 1))
    have hp01 : kleinVal (α 0) ≠ kleinVal (α 1) := fun h ↦ zero_ne_one (hα_inj h)
    have hIcc : Icc (0 : I) 1 = Set.univ := Set.eq_univ_of_forall fun t ↦ ⟨t.2.1, t.2.2⟩
    have hEq : J₀ = Set.range γ₁ ∪ Set.range γ₂ := by
      rw [TauCeti.range_segmentPath]; simp only [J₀, seamBigonBoundary_def, hIcc, Set.image_univ]
      rfl
    have hinter : Set.range γ₁ ∩ Set.range γ₂ = {kleinVal (α 0), kleinVal (α 1)} := by
      rw [TauCeti.range_segmentPath]; refine Subset.antisymm ?_ ?_
      · rintro w ⟨⟨t, rfl⟩, hwS⟩
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · left; exact congrArg γ₁ (Subtype.ext ht0.symm)
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
          · right; exact congrArg γ₁ (Subtype.ext ht1)
          · exact False.elim (Set.disjoint_left.mp hdisj_int ⟨t, ⟨ht0, ht1⟩, rfl⟩ hwS)
      · rintro w (rfl | rfl)
        · exact ⟨⟨0, rfl⟩, left_mem_segment ℝ _ _⟩
        · exact ⟨⟨1, rfl⟩, right_mem_segment ℝ _ _⟩
    rw [hEq]
    exact (TauCeti.exists_homeomorph_complex_filledHull_of_two_paths γ₁ γ₂ hα_inj
      (TauCeti.injective_segmentPath hp01) hinter).1
  have hint_inv : ∀ g : G, g • interior P_ext = interior P_ext := fun g ↦ by
    simpa [Set.image_smul, hP_inv g] using (Homeomorph.smul g).image_interior P_ext
  have hV_open : IsOpen (kleinVal '' interior P_ext) := by
    have : kleinVal '' interior P_ext =
        (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' interior P_ext) := by
      ext w; simp [kleinVal_def]
    rw [this]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ isOpen_interior)
  have hJ₀_sub_V : J₀ ⊆ kleinVal '' interior P_ext := by
    rintro w (⟨t, -, rfl⟩ | hwS)
    · exact ⟨α t, mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t, rfl⟩
    · rw [hseg_eq] at hwS; obtain ⟨z, hz, rfl⟩ := hwS
      rw [seamArc_def] at hz; obtain ⟨s, hs, rfl⟩ := hz
      exact ⟨geodesicLine m s, hm_in ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩, rfl⟩
  have hD₀_sub_V : D₀ ⊆ kleinVal '' interior P_ext :=
    filledHull_subset_of_convex_isOpen hV_open hP_convex hJ₀.isCompact hJ₀_sub_V
  have hD₀_ball : D₀ ⊆ ball (0 : ℂ) 1 :=
    hD₀_sub_V.trans (by rintro _ ⟨z, -, rfl⟩; exact (kleinHomeomorph z).2)
  have hD₀_intP : D₀_H ⊆ interior P_ext := fun z hz ↦ by
    obtain ⟨y, hy, hyEq⟩ := hD₀_sub_V hz
    exact (kleinHomeomorph.injective (Subtype.ext hyEq)) ▸ hy
  have hD₀_cpt : IsCompact D₀_H := by
    have hD_cpt : IsCompact D₀ := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ₀.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ₀.isCompact.isBounded⟩
    have hEq : D₀_H = kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D₀) := by
      ext z; simp only [D₀_H, mem_seamBigonDiskH, mem_image, mem_preimage]
      exact ⟨fun hz ↦ ⟨kleinHomeomorph z, hz, kleinHomeomorph.symm_apply_apply z⟩,
        fun ⟨u, hu, huEq⟩ ↦ by rw [← huEq]; simpa [kleinVal_def] using hu⟩
    rw [hEq]
    have hpre_cpt : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' D₀) :=
      (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
        (by rwa [Subtype.range_coe_subtype])).mpr hD_cpt
    exact hpre_cpt.image kleinHomeomorph.symm.continuous
  have hdisj_of_out (S : Set ℍ) (hS_conn : IsConnected S) (w : ℍ) (hwS : w ∈ S)
      (hw_out : w ∉ D₀_H) (hS_disj_J : Disjoint (kleinVal '' S) J₀) : Disjoint D₀_H S := by
    rw [Set.disjoint_left]; intro z hzD hzS
    have hconn_im : IsPreconnected (kleinVal '' S) :=
      hS_conn.isPreconnected.image kleinVal
        (continuous_subtype_val.comp kleinHomeomorph.continuous).continuousOn
    have hcc := hconn_im.subset_connectedComponentIn (⟨w, hwS, rfl⟩ : kleinVal w ∈ kleinVal '' S)
      (Set.subset_compl_iff_disjoint_right.mpr hS_disj_J)
    have hmem_ext : kleinVal z ∈ connectedComponentIn J₀ᶜ (kleinVal w) := hcc ⟨z, hzS, rfl⟩
    have hw_unb : ¬ Bornology.IsBounded (connectedComponentIn J₀ᶜ (kleinVal w)) := fun hbd ↦
      hw_out (TauCeti.mem_filledHull_iff.mpr hbd)
    have hbd_z : Bornology.IsBounded (connectedComponentIn J₀ᶜ (kleinVal z)) :=
      TauCeti.mem_filledHull_iff.mp hzD
    rw [← connectedComponentIn_eq hmem_ext] at hbd_z; exact hw_unb hbd_z
  have hD₀_M : Disjoint D₀_H M := by
    rw [Set.disjoint_left]; intro z hzD hzM
    obtain ⟨C, hC_conn, hC_M, hzC, w, hwC, hwOut⟩ := hM_escape z hzM
    have hC_disj_J : Disjoint (kleinVal '' C) J₀ := by
      rw [Set.disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ (⟨t, -, htEq⟩ | hwS)
      · have hyt : y = α t := kleinHomeomorph.injective (Subtype.ext htEq.symm)
        have hst : seamParam m (-η) (L_m + η) t = y := by
          apply f.injective; rw [hf_M y (hC_M hyC)]; exact hyt.symm
        have hm_y : y ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [← hst, seamParam_def, seamArc_def]
          exact ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
        exact Set.disjoint_left.mp hM_disj (hC_M hyC) hm_y
      · rw [hseg_eq] at hwS; obtain ⟨u, hu, huEq⟩ := hwS
        have hyu : y = u := kleinHomeomorph.injective (Subtype.ext huEq.symm)
        have hu_mhat : u ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamArc_def] at hu ⊢; obtain ⟨s, hs, rfl⟩ := hu
          exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        exact Set.disjoint_left.mp hM_disj (hC_M hyC) (hyu ▸ hu_mhat)
    exact Set.disjoint_left.mp
      (hdisj_of_out C hC_conn w hwC (fun h ↦ hwOut (hD₀_intP h)) hC_disj_J) hzD hzC
  have hD₀_other_m : ∀ h : G, h ≠ 1 → Disjoint D₀_H (h • seamArc m (-w₀) (L_m + w₀)) := by
    intro h hh
    have hIc : IsConnected (Icc (-w₀) (L_m + w₀)) :=
      ⟨⟨-w₀, left_mem_Icc.mpr (by linarith)⟩, isPreconnected_Icc⟩
    have hS_conn : IsConnected (h • seamArc m (-w₀) (L_m + w₀)) := by
      rw [seamArc_def, ← Set.image_smul, ← Set.image_comp]
      exact hIc.image _
        ((continuous_const_smul h).comp (isometry_geodesicLine m).continuous).continuousOn
    have hpt_in : h • geodesicLine m (-w₀) ∈ h • seamArc m (-w₀) (L_m + w₀) :=
      ⟨geodesicLine m (-w₀),
        by rw [seamArc_def]; exact ⟨-w₀, left_mem_Icc.mpr (by linarith), rfl⟩, rfl⟩
    have hpt_out : h • geodesicLine m (-w₀) ∉ D₀_H := fun hmem ↦ by
      have h1 := hD₀_intP hmem; rw [← hint_inv h] at h1
      obtain ⟨y, hy, hyEq⟩ := h1; exact hm_ends.1 (MulAction.injective h hyEq ▸ hy)
    have hS_disj_J : Disjoint (kleinVal '' (h • seamArc m (-w₀) (L_m + w₀))) J₀ := by
      rw [Set.disjoint_left]; rintro _ ⟨y, hy, rfl⟩ (⟨t, -, htEq⟩ | hwS)
      · have hyt : α t = y := kleinHomeomorph.injective (Subtype.ext htEq)
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · rw [show t = 0 from Subtype.ext ht0.symm, hα0] at hyt
          exact Set.disjoint_left.mp (hm_disj h hh) (hyt ▸ hy)
            (by rw [seamArc_def]; exact ⟨-η, ⟨by linarith, by linarith⟩, rfl⟩)
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
          · rw [show t = 1 from Subtype.ext ht1, hα1] at hyt
            exact Set.disjoint_left.mp (hm_disj h hh) (hyt ▸ hy)
              (by rw [seamArc_def]; exact ⟨L_m + η, ⟨by linarith, by linarith⟩, rfl⟩)
          · exact hno_cross t ⟨ht0, ht1⟩ h (hyt.symm ▸ hy)
      · rw [hseg_eq] at hwS; obtain ⟨u, hu, huEq⟩ := hwS
        have hyu : y = u := kleinHomeomorph.injective (Subtype.ext huEq.symm)
        have hu_mhat : u ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamArc_def] at hu ⊢; obtain ⟨s, hs, rfl⟩ := hu
          exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        exact Set.disjoint_left.mp (hm_disj h hh) (hyu ▸ hy) hu_mhat
    exact hdisj_of_out _ hS_conn _ hpt_in hpt_out hS_disj_J
  have hD₀_other_α : ∀ h : G, h ≠ 1 → Disjoint D₀_H (h • Set.range α) := by
    intro h hh
    have hIu : IsConnected (Set.univ : Set I) := ⟨⟨(0 : I), trivial⟩, isPreconnected_univ⟩
    have hα_conn : IsConnected (h • Set.range α) := by
      rw [← Set.image_smul, ← image_univ, ← Set.image_comp]
      exact hIu.image _ ((continuous_const_smul h).comp (f.continuous.comp
        (continuous_seamParam m (-η) (L_m + η)))).continuousOn
    have hdisj_J : Disjoint (kleinVal '' (h • Set.range α)) J₀ := by
      rw [Set.disjoint_left]; rintro _ ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, rfl⟩ (⟨s, -, hsEq⟩ | hwS)
      · have h1 : f (h • seamParam m (-η) (L_m + η) t) = f (seamParam m (-η) (L_m + η) s) := by
          rw [hf_eq]; exact kleinHomeomorph.injective (Subtype.ext hsEq.symm)
        have ht_m : seamParam m (-η) (L_m + η) t ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamParam_def, seamArc_def]
          exact ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
        have hs_m : seamParam m (-η) (L_m + η) s ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamParam_def, seamArc_def]
          exact ⟨_, ⟨by nlinarith [s.2.1], by nlinarith [s.2.2]⟩, rfl⟩
        exact Set.disjoint_left.mp (hm_disj h hh) ⟨_, ht_m, f.injective h1⟩ hs_m
      · rw [hseg_eq] at hwS; obtain ⟨u, hu, huEq⟩ := hwS
        have h1 : h • α t = u := kleinHomeomorph.injective (Subtype.ext huEq.symm)
        have hu_mhat : u ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamArc_def] at hu ⊢; obtain ⟨r, hr, rfl⟩ := hu
          exact ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
        have hmem_inv : α t ∈ h⁻¹ • seamArc m (-w₀) (L_m + w₀) :=
          ⟨u, hu_mhat, by dsimp only; rw [← h1, inv_smul_smul]⟩
        rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
        · rw [show t = 0 from Subtype.ext ht0.symm, hα0] at hmem_inv
          exact Set.disjoint_left.mp (hm_disj h⁻¹ (inv_ne_one.mpr hh)) hmem_inv
            (by rw [seamArc_def]; exact ⟨-η, ⟨by linarith, by linarith⟩, rfl⟩)
        · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
          · rw [show t = 1 from Subtype.ext ht1, hα1] at hmem_inv
            exact Set.disjoint_left.mp (hm_disj h⁻¹ (inv_ne_one.mpr hh)) hmem_inv
              (by rw [seamArc_def]; exact ⟨L_m + η, ⟨by linarith, by linarith⟩, rfl⟩)
          · exact hno_cross t ⟨ht0, ht1⟩ h⁻¹ hmem_inv
    have hpt_out : h • α 0 ∉ D₀_H := fun hmem ↦
      Set.disjoint_left.mp (hD₀_other_m h hh) hmem
        ⟨α 0, by rw [hα0, seamArc_def]; exact ⟨-η, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    exact hdisj_of_out _ hα_conn (h • α 0) ⟨α 0, ⟨0, rfl⟩, rfl⟩ hpt_out hdisj_J
  have hD₀_trans : ∀ h : G, h ≠ 1 → Disjoint (h • D₀_H) D₀_H := by
    intro h hh
    have hJ₀_ball : J₀ ⊆ ball (0 : ℂ) 1 := TauCeti.subset_filledHull.trans hD₀_ball
    obtain ⟨hJh, hDh_iff, -⟩ := klein_smul_filledHull (h : PSL(2, ℝ)) hJ₀ hJ₀_ball
    set Jh : Set ℂ := (fun z : ℍ ↦ kleinVal ((h : PSL(2, ℝ)) • z)) ''
      (kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' J₀))
    have hJh_sub_compl : Jh ⊆ D₀ᶜ := by
      rintro w ⟨z, ⟨u, huJ, rfl⟩, rfl⟩ hwD
      have huz : kleinVal (kleinHomeomorph.symm u) = (u : ℂ) := by simp [kleinVal_def]
      rcases huJ with ⟨t, -, htEq⟩ | huS
      · have hzt : kleinHomeomorph.symm u = α t :=
          kleinHomeomorph.injective (Subtype.ext (huz.trans htEq.symm))
        exact Set.disjoint_left.mp (hD₀_other_α h hh) hwD ⟨α t, ⟨t, rfl⟩, by rw [hzt]; rfl⟩
      · rw [hseg_eq] at huS; obtain ⟨q, hq, hqEq⟩ := huS
        have hzq : kleinHomeomorph.symm u = q :=
          kleinHomeomorph.injective (Subtype.ext (huz.trans hqEq.symm))
        have hq_m : q ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamArc_def] at hq ⊢; obtain ⟨s, hs, rfl⟩ := hq
          exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        exact Set.disjoint_left.mp (hD₀_other_m h hh) hwD ⟨q, hq_m, by rw [hzq]; rfl⟩
    have hJ₀_sub_compl : J₀ ⊆ (TauCeti.filledHull Jh)ᶜ := by
      intro w hwJ hwDh
      have hwB : w ∈ ball (0 : ℂ) 1 := hJ₀_ball hwJ
      let z : ℍ := kleinHomeomorph.symm ⟨w, hwB⟩
      have hkz : kleinVal z = w := by simp [z, kleinVal_def]
      have hz_Dh : kleinVal (h • (h⁻¹ • z)) ∈ TauCeti.filledHull Jh := by
        simpa [hkz] using hwDh
      have hz_inv : h⁻¹ • z ∈ D₀_H := (hDh_iff (h⁻¹ • z)).mpr hz_Dh
      rcases hwJ with ⟨t, -, htEq⟩ | hwS
      · have hzt : z = α t := kleinHomeomorph.injective (Subtype.ext (hkz.trans htEq.symm))
        exact Set.disjoint_left.mp (hD₀_other_α h⁻¹ (inv_ne_one.mpr hh)) hz_inv
          ⟨α t, ⟨t, rfl⟩, by rw [hzt]⟩
      · rw [hseg_eq] at hwS; obtain ⟨q, hq, hqEq⟩ := hwS
        have hzq : z = q := kleinHomeomorph.injective (Subtype.ext (hkz.trans hqEq.symm))
        have hq_m : q ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamArc_def] at hq ⊢; obtain ⟨s, hs, rfl⟩ := hq
          exact ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
        exact Set.disjoint_left.mp (hD₀_other_m h⁻¹ (inv_ne_one.mpr hh)) hz_inv
          ⟨q, hq_m, by rw [hzq]⟩
    rw [Set.disjoint_left]; rintro z ⟨y, hyD, rfl⟩ hzD
    have hz_Dh : kleinVal (h • y) ∈ TauCeti.filledHull Jh := (hDh_iff y).mp hyD
    have hz_not_J₀ : kleinVal (h • y) ∉ J₀ := fun hJ ↦ hJ₀_sub_compl hJ hz_Dh
    have hz_not_Jh : kleinVal (h • y) ∉ Jh := fun hJ ↦ hJh_sub_compl hJ hzD
    have hdisj_int_Jh : Disjoint (D₀ \ J₀) Jh :=
      Set.disjoint_left.mpr fun w hw hJ ↦ hJh_sub_compl hJ hw.1
    have hsub : D₀ \ J₀ ⊆ TauCeti.filledHull Jh \ Jh := by
      have hcc := hJ₀.isConnected_filledHull_sdiff.isPreconnected.subset_connectedComponentIn
        ⟨hzD, hz_not_J₀⟩ (Set.subset_compl_iff_disjoint_right.mpr hdisj_int_Jh)
      rwa [← hJh.filledHull_sdiff_eq_connectedComponentIn ⟨hz_Dh, hz_not_Jh⟩] at hcc
    have hcl_sub : D₀ ⊆ TauCeti.filledHull Jh := by
      change TauCeti.filledHull J₀ ⊆ TauCeti.filledHull Jh
      rw [← hJ₀.closure_filledHull_sdiff]
      exact closure_minimal (hsub.trans Set.sdiff_subset) hJh.isClosed.isClosed_filledHull
    exact hJ₀_sub_compl (Or.inr (left_mem_segment ℝ _ _))
      (hcl_sub (TauCeti.subset_filledHull (Or.inr (left_mem_segment ℝ _ _))))
  have hRe_pos : ∀ t ∈ Ioo (0 : I) 1, 0 < (chordToVertical m false (kleinVal (α t))).re := by
    let T := chordToVertical m false
    have hsfn_nz : ∀ t ∈ Ioo (0 : I) 1, (T (kleinVal (α t))).re ≠ 0 := fun t ht h0 ↦ by
      have hcr :
          TauCeti.cross2 (chordEnd m - chordStart m) (kleinVal (α t) - chordStart m) = 0 := by
        rw [chordToVertical_re] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
        have hhd : ‖chordEnd m - chordStart m‖⁻¹ ≠ 0 :=
          inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd m).symm))
        exact (mul_eq_zero.mp h0).resolve_left hhd
      have hmemL : α t ∈ Set.range (geodesicLine m) :=
        (mem_range_geodesicLine_iff_cross2_kleinVal m (α t)).mpr hcr
      have hmemP : α t ∈ interior P_ext := mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t
      exact hno_cross t ht 1 (by rw [one_smul]; exact hm_line ⟨hmemL, hmemP⟩)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.mp
      (hα_cont.continuousAt (x := 0)) r₀ hr₀
    let t₀ : I := ⟨min (δ / 2) (1 / 2),
      ⟨le_min (half_pos hδ_pos).le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
    have ht₀_Ioo : t₀ ∈ Ioo (0 : I) 1 :=
      ⟨Subtype.mk_lt_mk.mpr (lt_min (half_pos hδ_pos) (by norm_num)),
       Subtype.mk_lt_mk.mpr ((min_le_right _ _).trans_lt (by norm_num))⟩
    have ht₀_ball : kleinVal (α t₀) ∈ ball (kleinVal (geodesicLine m (-η))) r₀ := by
      rw [← hα0]; exact hδ_ball <| by
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t₀.2.1]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have ht₀_seg : kleinVal (α t₀) ∈ segment ℝ (kleinVal (geodesicLine m (-η))) u₀ :=
      ((Set.ext_iff.mp hst₀ (kleinVal (α t₀))).mp ⟨ht₀_ball, ⟨t₀, rfl⟩⟩).2
    have ht₀_pos : 0 < (T (kleinVal (α t₀))).re := by
      have hp0_re : (T (kleinVal (geodesicLine m (-η)))).re = 0 := by
        rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(mem_range_geodesicLine_iff_cross2_kleinVal m _).mp ⟨-η, rfl⟩, mul_zero]
      have hu0_re : 0 < (T u₀).re := by
        rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr
          (sub_ne_zero.mpr (chordStart_ne_chordEnd m).symm))) hcru₀
      have hT_seg : T (kleinVal (α t₀)) ∈ segment ℝ (T (kleinVal (geodesicLine m (-η)))) (T u₀) :=
        chordToVertical_image_segment m false _ _ ▸ ⟨kleinVal (α t₀), ht₀_seg, rfl⟩
      obtain ⟨a, b, ha, hb, hab, habEq⟩ := hT_seg
      have hb0 : 0 < b := lt_of_le_of_ne hb fun h0 ↦ by
        rw [← h0, add_zero] at hab; rw [← h0, hab, one_smul, zero_smul, add_zero] at habEq
        exact hsfn_nz t₀ ht₀_Ioo (by rw [← habEq, hp0_re])
      rw [← habEq]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hp0_re, mul_zero, zero_add]
      exact mul_pos hb0 hu0_re
    intro t ht; by_contra hle; push Not at hle
    have ht_neg : (T (kleinVal (α t))).re < 0 := lt_of_le_of_ne hle (hsfn_nz t ht)
    let g : ℝ → ℝ := fun r ↦ (T (kleinVal (α (clampUnit r)))).re
    have hg_cont : Continuous g := Complex.continuous_re.comp
      (T.continuous.comp (hα_cont.comp continuous_clampUnit))
    rcases le_total (t : ℝ) (t₀ : ℝ) with h1 | h1
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc h1 hg_cont.continuousOn
        ⟨by simpa [g, clampUnit_coe] using ht_neg.le,
         by simpa [g, clampUnit_coe] using ht₀_pos.le⟩
      have hrI : r ∈ I := ⟨t.2.1.trans hr.1, hr.2.trans t₀.2.2⟩
      exact hsfn_nz ⟨r, hrI⟩ ⟨ht.1.trans_le hr.1, hr.2.trans_lt ht₀_Ioo.2⟩ (by
        simpa [g, show clampUnit r = ⟨r, hrI⟩ from Subtype.ext (clampUnit_of_mem hrI)] using hr0)
    · obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc' h1 hg_cont.continuousOn
        ⟨by simpa [g, clampUnit_coe] using ht_neg.le,
         by simpa [g, clampUnit_coe] using ht₀_pos.le⟩
      have hrI : r ∈ I := ⟨t₀.2.1.trans hr.1, hr.2.trans t.2.2⟩
      exact hsfn_nz ⟨r, hrI⟩ ⟨ht₀_Ioo.1.trans_le hr.1, hr.2.trans_lt ht.2⟩ (by
        simpa [g, show clampUnit r = ⟨r, hrI⟩ from Subtype.ext (clampUnit_of_mem hrI)] using hr0)
  exact ⟨hJ₀, hD₀_ball, hD₀_cpt, hD₀_intP, hD₀_M, hD₀_other_m, hD₀_trans, hRe_pos⟩

/-- Safe open neighborhood `W` around `D₀_H` inside `interior P_ext`, disjoint from `M`,
all non-identity translates `h • m̂`, and all non-identity translates `h • W`. -/
private lemma exists_safe_nbhd_no_crossings {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hM_closed : IsClosed M)
    {m : PSL(2, ℝ)} {L_m w₀ : ℝ} {B : Set ℍ}
    (hB_cpt : IsCompact B) (hB_intP : B ⊆ interior P_ext) (hB_M : Disjoint B M)
    (hB_other_m : ∀ h : G, h ≠ 1 → Disjoint B (h • seamArc m (-w₀) (L_m + w₀)))
    (hB_trans : ∀ h : G, h ≠ 1 → Disjoint (h • B) B) :
    ∃ W : Set ℍ, IsOpen W ∧ B ⊆ W ∧ W ⊆ interior P_ext ∧ Disjoint W M ∧
      (∀ h : G, h ≠ 1 → Disjoint W (h • seamArc m (-w₀) (L_m + w₀))) ∧
      (∀ h : G, h ≠ 1 → Disjoint (h • W) W) := by
  have hmhat_cpt : IsCompact (seamArc m (-w₀) (L_m + w₀)) :=
    seamArc_def m (-w₀) (L_m + w₀) ▸ isCompact_Icc.image (isometry_geodesicLine m).continuous
  set F_trans : Set ℍ := ⋃ (h : G) (_ : h ≠ 1), h • B
  have hF_trans_cl : IsClosed F_trans := isClosed_iUnion_ne_one G hB_cpt
  have hF_trans_disj : Disjoint B F_trans := by
    rw [Set.disjoint_iUnion_right]; intro h; rw [Set.disjoint_iUnion_right]; intro hh
    exact (hB_trans h hh).symm
  obtain ⟨r_tr, hr_tr, hr_tr_le⟩ :=
    exists_pos_le_dist_compact_closed hB_cpt hF_trans_cl hF_trans_disj
  set F_mhat : Set ℍ := ⋃ (h : G) (_ : h ≠ 1), h • seamArc m (-w₀) (L_m + w₀)
  have hF_mhat_cl : IsClosed F_mhat := isClosed_iUnion_ne_one G hmhat_cpt
  set F_bad : Set ℍ := (interior P_ext)ᶜ ∪ M ∪ F_mhat
  have hF_bad_cl : IsClosed F_bad :=
    (isOpen_interior.isClosed_compl.union hM_closed).union hF_mhat_cl
  have hF_bad_disj : Disjoint B F_bad := by
    refine ((Set.disjoint_compl_right_iff_subset.mpr hB_intP).union_right hB_M).union_right ?_
    rw [Set.disjoint_iUnion_right]; intro h; rw [Set.disjoint_iUnion_right]; exact hB_other_m h
  obtain ⟨r_b, hr_b, hr_b_le⟩ := exists_pos_le_dist_compact_closed hB_cpt hF_bad_cl hF_bad_disj
  set r := min (r_tr / 3) r_b
  have hr : 0 < r := lt_min (by linarith) hr_b
  set W : Set ℍ := Metric.thickening r B
  have hW_disj_bad : Disjoint W F_bad := by
    rw [Set.disjoint_left]; intro z hzW hzF
    obtain ⟨x, hxB, hdx⟩ := Metric.mem_thickening_iff.mp hzW
    have h1 := hr_b_le x hxB z hzF
    rw [dist_comm] at hdx; linarith [min_le_right (r_tr / 3) r_b]
  refine ⟨W, Metric.isOpen_thickening, Metric.self_subset_thickening hr B, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_compl_right_iff_subset.mp
      (hW_disj_bad.mono_right fun _ h ↦ Or.inl (Or.inl h))
  · exact hW_disj_bad.mono_right fun _ h ↦ Or.inl (Or.inr h)
  · exact fun h hh ↦ hW_disj_bad.mono_right fun _ hz ↦ Or.inr (mem_iUnion₂.mpr ⟨h, hh, hz⟩)
  · intro h hh; rw [Set.disjoint_left]; rintro z ⟨y, hyW, rfl⟩ hhzW
    obtain ⟨x₁, hx₁, hd₁⟩ := Metric.mem_thickening_iff.mp hyW
    obtain ⟨x₂, hx₂, hd₂⟩ := Metric.mem_thickening_iff.mp hhzW
    have h1 : dist (h • y) (h • x₁) < r := by
      have : dist ((h : PSL(2, ℝ)) • y) ((h : PSL(2, ℝ)) • x₁) = dist y x₁ :=
        (isometry_smul (X := ℍ) (h : PSL(2, ℝ))).dist_eq y x₁
      simpa [Subgroup.smul_def, this] using hd₁
    have h2 : r_tr ≤ dist x₂ (h • x₁) :=
      hr_tr_le x₂ hx₂ (h • x₁) (mem_iUnion₂.mpr ⟨h, hh, ⟨x₁, hx₁, rfl⟩⟩)
    have htri := dist_triangle x₂ (h • y) (h • x₁)
    rw [dist_comm x₂ (h • y)] at htri
    linarith [min_le_left (r_tr / 3) r_b]

/-! ### 2. Step C Part 1: Pushing the Disjoint Seam Arc into a Thin Fermi Rectangle -/

/-- **Step C Part 1**: pushes the crossing-free seam arc `f '' seamArc m (-η) (L_m + η)` strictly
into the open Fermi rectangle `R_open := fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)`
while keeping `(interior P_ext)ᶜ`, `M`, and `seamArc m (-w₀) (L_m + w₀)` fixed pointwise. -/
private lemma exists_equivariant_isotopy_push_into_fermiRect
    {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η η' ε_F : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηη' : η < η')
    (hη'w : η' < w₀) (hε_F : 0 < ε_F)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hno : seamCrossings G m L_m w₀ η f = ∅) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z) ∧
      (∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z) ∧
      (∀ (s : I) (t : ℝ), t ∈ Icc (-w₀) (L_m + w₀) →
        Φ.toContinuousMap (s, geodesicLine m t) = geodesicLine m t) ∧
      (∀ t : I, Φ.finalHomeomorph (f (seamParam m (-η) (L_m + η) t)) ∈
        fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)) := by
  classical
  have hηw : η < w₀ := hηη'.trans hη'w
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  set T : ℂ ≃ₜ ℂ := chordToVertical m false
  rcases (isTransverseSeamMap_def ..).mp hf with
    ⟨-, -, -, hf_stubs, ⟨u₀, -, r₀, hr₀, hcru₀, hst₀⟩, ⟨u₁, -, r₁, hr₁, hcru₁, hst₁⟩, -, -⟩
  obtain ⟨hJ₀, hD₀_ball, hD₀_cpt, hD₀_intP, hD₀_M, hD₀_other_m, hD₀_trans, hRe_pos⟩ :=
    no_crossings_bigon_props hP_inv hP_convex hM_escape hL hη hηw hm_in hm_ends hm_line
      hm_disj hM_disj hf hno
  obtain ⟨W, hW_open, hD₀_W, hW_intP, hW_M, hW_other_m, hW_trans⟩ :=
    exists_safe_nbhd_no_crossings hM_closed hD₀_cpt hD₀_intP hD₀_M hD₀_other_m hD₀_trans
  have hα_cont : Continuous (fun t : I ↦ kleinVal (α t)) := continuous_kleinVal_seamArc m L_m η f
  have hα_inj : Injective (fun t : I ↦ kleinVal (α t)) := injective_kleinVal_seamArc m hL hη f
  have hα0 : α 0 = geodesicLine m (-η) := by
    simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
    exact hf_stubs (-η) (Or.inl ⟨by linarith, le_rfl⟩)
  have hα1 : α 1 = geodesicLine m (L_m + η) := by
    simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith⟩)
  -- Local segments in `T`-coordinates at `p₀ = m(-η)` and `p₁ = m(L_m + η)`.
  have hT_re_m (s : ℝ) : (T (kleinVal (geodesicLine m s))).re = 0 := by
    rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [(mem_range_geodesicLine_iff_cross2_kleinVal m _).mp ⟨s, rfl⟩, mul_zero]
  have hT_seg (p u : ℂ) (r : ℝ) (hr : 0 < r)
      (hcr : 0 < TauCeti.cross2 (chordEnd m - chordStart m) (u - chordStart m))
      (hloc : ball p r ∩ Set.range (kleinVal ∘ α) = ball p r ∩ segment ℝ p u) :
      ∃ r' > (0 : ℝ), 0 < (T u).re ∧
        ball (T p) r' ∩ Set.range (fun t : I ↦ T (kleinVal (α t))) =
          ball (T p) r' ∩ segment ℝ (T p) (T u) := by
    obtain ⟨r', hr', hball'⟩ := Metric.isOpen_iff.mp (T.isOpenMap _ isOpen_ball) (T p)
      ⟨p, mem_ball_self hr, rfl⟩
    refine ⟨r', hr', ?_, ?_⟩
    · rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr
        (sub_ne_zero.mpr (chordStart_ne_chordEnd m).symm))) hcr
    · ext w; simp only [mem_inter_iff]; constructor
      · rintro ⟨hwB, ⟨t, rfl⟩⟩
        obtain ⟨q, hqB, hqEq⟩ := hball' hwB
        have hqp : kleinVal (α t) = q := T.injective hqEq.symm
        have hS := ((Set.ext_iff.mp hloc q).mp ⟨hqB, ⟨t, hqp⟩⟩).2
        exact ⟨hwB, chordToVertical_image_segment m false p u ▸ ⟨q, hS, hqEq⟩⟩
      · rintro ⟨hwB, hwS⟩
        obtain ⟨q, hqB, hqEq⟩ := hball' hwB
        rw [← chordToVertical_image_segment m false p u] at hwS
        obtain ⟨q', hq'S, hq'Eq⟩ := hwS
        have hqq' : q = q' := T.injective (hqEq.trans hq'Eq.symm)
        obtain ⟨t, htEq⟩ := ((Set.ext_iff.mp hloc q).mpr ⟨hqB, hqq' ▸ hq'S⟩).2
        exact ⟨hwB, ⟨t, by
          change T (kleinVal (α t)) = w; rw [show kleinVal (α t) = q from htEq, hqEq]⟩⟩
  obtain ⟨r₀', hr₀', hu₀_re, hloc₀'⟩ := hT_seg _ u₀ r₀ hr₀ hcru₀ hst₀
  obtain ⟨r₁', hr₁', hu₁_re, hloc₁'⟩ := hT_seg _ u₁ r₁ hr₁ hcru₁ (by rwa [segment_symm] at hst₁)
  -- Open sets `U = T '' kleinVal '' W` and `U_R = T '' kleinVal '' R_open`.
  set R_open : Set ℍ := fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)
  have hR_open : IsOpen R_open := (fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  set U : Set ℂ := T '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' W))
  have hU_open : IsOpen U := T.isOpenMap _
    (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (kleinHomeomorph.isOpenMap _ hW_open))
  have hU_mem_iff (z : ℍ) : T (kleinVal z) ∈ U ↔ z ∈ W := by
    simp only [U, mem_image, kleinVal_def]; constructor
    · rintro ⟨_, ⟨_, ⟨y, hyW, rfl⟩, rfl⟩, hEq⟩
      exact (kleinHomeomorph.injective (Subtype.ext (T.injective hEq))) ▸ hyW
    · exact fun hzW ↦ ⟨kleinVal z, ⟨kleinHomeomorph z, ⟨z, hzW, rfl⟩, rfl⟩, rfl⟩
  set U_R : Set ℂ := T '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' R_open))
  have hU_R_open : IsOpen U_R := T.isOpenMap _
    (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ (kleinHomeomorph.isOpenMap _ hR_open))
  have hU_R_mem_iff (z : ℍ) : T (kleinVal z) ∈ U_R ↔ z ∈ R_open := by
    simp only [U_R, mem_image, kleinVal_def]; constructor
    · rintro ⟨_, ⟨_, ⟨y, hyR, rfl⟩, rfl⟩, hEq⟩
      exact (kleinHomeomorph.injective (Subtype.ext (T.injective hEq))) ▸ hyR
    · exact fun hzR ↦ ⟨kleinVal z, ⟨kleinHomeomorph z, ⟨z, hzR, rfl⟩, rfl⟩, rfl⟩
  -- Identify `B_T = T '' seamBigonDisk m L_m η f 0 1 ⊆ U` and construct `ε_push > 0` for `U'`.
  set B_T : Set ℂ := T '' seamBigonDisk m L_m η f 0 1
  have hB_T_eq : B_T = TauCeti.filledHull (T '' seamBigonBoundary m L_m η f 0 1) :=
    TauCeti.homeomorph_image_filledHull_of_jordanCurve T hJ₀
  have hB_T_sub_U : B_T ⊆ U := by
    rintro _ ⟨w, hwD, rfl⟩
    let z : ℍ := kleinHomeomorph.symm ⟨w, hD₀_ball hwD⟩
    have hkz : kleinVal z = w := by simp [z, kleinVal_def]
    exact hkz ▸ (hU_mem_iff z).mpr (hD₀_W (by simpa [hkz] using hwD))
  have hB_T_cpt : IsCompact B_T :=
    (Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ₀.isClosed.isClosed_filledHull,
       TauCeti.isBounded_filledHull.mpr hJ₀.isCompact.isBounded⟩).image T.continuous
  have hJT_ge : ∀ w ∈ T '' seamBigonBoundary m L_m η f 0 1, 0 ≤ w.re := by
    rintro _ ⟨w, ⟨t, -, rfl⟩ | hwS, rfl⟩
    · dsimp only; rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [show t = 0 from Subtype.ext ht0.symm]
        change 0 ≤ (T (kleinVal (α 0))).re; rw [hα0, hT_re_m]
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · rw [show t = 1 from Subtype.ext ht1]
          change 0 ≤ (T (kleinVal (α 1))).re; rw [hα1, hT_re_m]
        · exact (hRe_pos t ⟨ht0, ht1⟩).le
    · change w ∈ segment ℝ (kleinVal (α 0)) (kleinVal (α 1)) at hwS
      rw [hα0, hα1, ← image_kleinVal_seamArc m (by linarith), seamArc_def] at hwS
      obtain ⟨_, ⟨s, -, rfl⟩, rfl⟩ := hwS; rw [hT_re_m]
  have hB_T_ge : ∀ w ∈ B_T, 0 ≤ w.re := by
    rw [hB_T_eq]; exact TauCeti.filledHull_subset_re_ge (hJ₀.image_homeomorph T).isCompact hJT_ge
  have hB_T_re0_sub_UR : ∀ w ∈ B_T, w.re = 0 → w ∈ U_R := by
    intro w hwB hw0
    have hJT : TauCeti.IsJordanCurve (T '' seamBigonBoundary m L_m η f 0 1) :=
      hJ₀.image_homeomorph T
    have hwJ : w ∈ T '' seamBigonBoundary m L_m η f 0 1 := by
      by_contra hnJ
      obtain ⟨r_o, hr_o, hball_o⟩ := Metric.isOpen_iff.mp hJT.isClosed.isOpen_filledHull_sdiff w
        ⟨hB_T_eq ▸ hwB, hnJ⟩
      have hleft : (⟨-(r_o / 2), w.im⟩ : ℂ) ∈ B_T := by
        rw [hB_T_eq]; refine (hball_o ?_).1
        rw [mem_ball, Complex.dist_eq, show (⟨-(r_o / 2), w.im⟩ : ℂ) - w = ⟨-(r_o / 2), 0⟩ from
          Complex.ext (by simp [hw0]) (by simp), Complex.norm_def, Complex.normSq_apply]
        simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hr_o)]; linarith
      have := hB_T_ge _ hleft; simp at this; linarith
    obtain ⟨v, hvJ, rfl⟩ := hwJ
    rcases hvJ with ⟨t, -, rfl⟩ | hvS
    · dsimp only; rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
      · rw [show t = 0 from Subtype.ext ht0.symm]
        change T (kleinVal (α 0)) ∈ U_R; rw [hα0, hU_R_mem_iff]
        exact ⟨(-η, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hε_F⟩⟩, fermiCoord_zero_snd m _⟩
      · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
        · rw [show t = 1 from Subtype.ext ht1]
          change T (kleinVal (α 1)) ∈ U_R; rw [hα1, hU_R_mem_iff]
          exact ⟨(L_m + η, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hε_F⟩⟩,
            fermiCoord_zero_snd m _⟩
        · linarith [hRe_pos t ⟨ht0, ht1⟩]
    · change v ∈ segment ℝ (kleinVal (α 0)) (kleinVal (α 1)) at hvS
      rw [hα0, hα1, ← image_kleinVal_seamArc m (by linarith), seamArc_def] at hvS
      obtain ⟨_, ⟨s, hs, rfl⟩, rfl⟩ := hvS; rw [hU_R_mem_iff]
      exact ⟨(s, 0), ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith, hε_F⟩⟩,
        fermiCoord_zero_snd m _⟩
  have hex_eps : ∃ ε_push > (0 : ℝ), ∀ w ∈ B_T, w.re < ε_push → w ∈ U_R := by
    by_cases hne : (B_T \ U_R).Nonempty
    · have hcl : IsCompact (B_T \ U_R) := hB_T_cpt.diff hU_R_open
      obtain ⟨w₀, hw₀, hmin⟩ := hcl.exists_isMinOn hne Complex.continuous_re.continuousOn
      have hw₀_pos : 0 < w₀.re := lt_of_le_of_ne (hB_T_ge w₀ hw₀.1) fun h0 ↦
        hw₀.2 (hB_T_re0_sub_UR w₀ hw₀.1 h0.symm)
      refine ⟨w₀.re, hw₀_pos, fun w hwB hlt ↦ by_contra fun hnR ↦ ?_⟩
      have h1 : w₀.re ≤ w.re := hmin ⟨hwB, hnR⟩; linarith
    · refine ⟨1, zero_lt_one, fun w hwB _ ↦ by_contra fun hnR ↦ hne ⟨w, hwB, hnR⟩⟩
  obtain ⟨ε_push, hε_push, hε_sub⟩ := hex_eps
  set U' : Set ℂ := U ∩ (U_R ∪ {w : ℂ | ε_push / 2 < w.re})
  have hU'_open : IsOpen U' :=
    hU_open.inter (hU_R_open.union (isOpen_lt continuous_const Complex.continuous_re))
  have hB_T_sub_U' : B_T ⊆ U' := fun w hwB ↦ ⟨hB_T_sub_U hwB, by
    by_cases hlt : w.re < ε_push
    · exact Or.inl (hε_sub w hwB hlt)
    · push Not at hlt; right; change ε_push / 2 < w.re; linarith [hε_push]⟩
  set y₀ : ℝ := (T (kleinVal (geodesicLine m (-η)))).im
  set y₁ : ℝ := (T (kleinVal (geodesicLine m (L_m + η)))).im
  have hy_ne : y₀ ≠ y₁ := fun h ↦ by
    have hEq : T (kleinVal (geodesicLine m (-η))) = T (kleinVal (geodesicLine m (L_m + η))) :=
      Complex.ext (by rw [hT_re_m, hT_re_m]) h
    have := geodesicLine_injective m (kleinHomeomorph.injective (Subtype.ext (T.injective hEq)))
    linarith
  have hpush_from_oriented {y_a y_b : ℝ} (hyab : y_a < y_b)
      (βp : Path (⟨0, y_a⟩ : ℂ) ⟨0, y_b⟩) (hβi : Injective βp)
      (hβ_rng : Set.range βp = Set.range (fun t : I ↦ T (kleinVal (α t))))
      (hβ_right : ∀ t ∈ Ioo (0 : I) 1, 0 < (βp t).re)
      {q_a q_b : ℂ} {r_a r_b : ℝ} (hra : 0 < r_a) (hrb : 0 < r_b)
      (hqa : 0 < q_a.re) (hqb : 0 < q_b.re)
      (hloc_a : ball (⟨0, y_a⟩ : ℂ) r_a ∩ Set.range βp =
        ball (⟨0, y_a⟩ : ℂ) r_a ∩ segment ℝ (⟨0, y_a⟩ : ℂ) q_a)
      (hloc_b : ball (⟨0, y_b⟩ : ℂ) r_b ∩ Set.range βp =
        ball (⟨0, y_b⟩ : ℂ) r_b ∩ segment ℝ (⟨0, y_b⟩ : ℂ) q_b)
      (hBU' : TauCeti.filledHull (Set.range βp ∪ segment ℝ (⟨0, y_a⟩ : ℂ) ⟨0, y_b⟩) ⊆ U') :
      ∃ Φ : TauCeti.AmbientIsotopy ℍ,
        IsEquivariantAmbientIsotopy G Φ ∧
        (∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z) ∧
        (∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z) ∧
        (∀ (s : I) (t : ℝ), t ∈ Icc (-w₀) (L_m + w₀) →
          Φ.toContinuousMap (s, geodesicLine m t) = geodesicLine m t) ∧
        (∀ t : I, Φ.finalHomeomorph (α t) ∈ R_open) := by
    set δ : ℝ := ε_push / 2
    have hδ : 0 < δ := half_pos hε_push
    have hsub0 : δ - δ = 0 := sub_self δ
    let βp' : Path (⟨δ - δ, y_a⟩ : ℂ) ⟨δ - δ, y_b⟩ :=
      ⟨βp.toContinuousMap, βp.source.trans (by simp), βp.target.trans (by simp)⟩
    obtain ⟨J, hJ, γ, Φ_J, hJU', hJ_ge, -, -, hβ_in_J, -, -, hΦ_J_fix, hΦ_J_map, hγ_lt⟩ :=
      TauCeti.exists_ambientIsotopy_bigon_push (x₀ := δ) (ε := δ) (q₁ := q_a) (q₂ := q_b)
        hδ hyab βp' hβi (by simpa [hsub0, βp'] using hβ_right) hra hrb
        (by linarith [hqa]) (by linarith [hqb])
        (by simpa [hsub0, βp'] using hloc_a) (by simpa [hsub0, βp'] using hloc_b)
        hU'_open (by simpa [hsub0, βp'] using hBU')
    have hJ_U : TauCeti.filledHull J ⊆ U := hJU'.trans Set.inter_subset_left
    have hJ_ball : ∀ u : TauCeti.filledHull J, T.symm (u : ℂ) ∈ ball (0 : ℂ) 1 := fun u ↦ by
      obtain ⟨_, ⟨v, -, rfl⟩, hEq⟩ := hJ_U u.2
      rw [← hEq, T.symm_apply_apply]; exact v.2
    let ι : TauCeti.filledHull J → ℍ := fun u ↦ kleinHomeomorph.symm ⟨T.symm (u : ℂ), hJ_ball u⟩
    have hι_cont : Continuous ι := kleinHomeomorph.symm.continuous.comp
      ((T.symm.continuous.comp continuous_subtype_val).subtype_mk _)
    have hι_inj : Injective ι := fun u₁ u₂ h ↦ Subtype.ext (T.symm.injective
      (congrArg (Subtype.val : ball (0 : ℂ) 1 → ℂ) (kleinHomeomorph.symm.injective h)))
    have hT_ι (u : TauCeti.filledHull J) : T (kleinVal (ι u)) = (u : ℂ) := by
      simp [ι, kleinVal_def]
    have hJ_cpt : IsCompact (TauCeti.filledHull J) := Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
    have : CompactSpace (TauCeti.filledHull J) := isCompact_iff_compactSpace.mp hJ_cpt
    have hι_open : IsOpen (ι '' ((Subtype.val ⁻¹' J : Set (TauCeti.filledHull J))ᶜ)) := by
      have h1 : ι '' ((Subtype.val ⁻¹' J : Set (TauCeti.filledHull J))ᶜ) =
          (fun z : ℍ ↦ T (kleinVal z)) ⁻¹' (TauCeti.filledHull J \ J) := by
        ext z; simp only [mem_image, mem_compl_iff, mem_preimage, Set.mem_sdiff]; constructor
        · rintro ⟨u, hu, rfl⟩; rw [hT_ι]; exact ⟨u.2, hu⟩
        · intro hz; refine ⟨⟨T (kleinVal z), hz.1⟩, hz.2, ?_⟩
          exact kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))
      rw [h1]
      exact hJ.isClosed.isOpen_filledHull_sdiff.preimage
        (T.continuous.comp (continuous_subtype_val.comp kleinHomeomorph.continuous))
    set Φ_H : TauCeti.AmbientIsotopy ℍ :=
      extendAmbientIsotopyFromCompact ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix
    set K : Set ℍ := Set.range ι
    have hK_cpt : IsCompact K := isCompact_range hι_cont
    have hK_iff (z : ℍ) : z ∈ K ↔ T (kleinVal z) ∈ TauCeti.filledHull J := by
      constructor
      · rintro ⟨u, rfl⟩; rw [hT_ι]; exact u.2
      · intro hz; exact ⟨⟨T (kleinVal z), hz⟩,
          kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))⟩
    have hK_sub_W : K ⊆ W := fun z hz ↦ (hU_mem_iff z).mp (hJ_U ((hK_iff z).mp hz))
    have hK_disj_trans : ∀ h : G, h ≠ 1 → Disjoint (h • K) K := fun h hh ↦
      (hW_trans h hh).mono (smul_set_mono hK_sub_W) hK_sub_W
    have hΦ_H_out : ∀ (s : I) (z : ℍ), z ∉ K → Φ_H.toContinuousMap (s, z) = z := fun s z hz ↦
      extendAmbientIsotopyFromCompact_apply_out ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix s hz
    set Φ_eq : TauCeti.AmbientIsotopy ℍ :=
      disjointTranslatesEquivariantIsotopy G hK_cpt hK_disj_trans Φ_H hΦ_H_out
    have hΦ_eq_notMem : ∀ (s : I) (z : ℍ), z ∉ ⋃ h : G, h • K →
        Φ_eq.toContinuousMap (s, z) = z := fun s z hz ↦
      disjointTranslatesEquivariantIsotopy_apply_not_mem G hK_cpt hK_disj_trans Φ_H hΦ_H_out s hz
    have hint_inv : ∀ h : G, h • interior P_ext = interior P_ext := fun h ↦ by
      simpa [Set.image_smul, hP_inv h] using (Homeomorph.smul h).image_interior P_ext
    refine ⟨Φ_eq,
      disjointTranslatesEquivariantIsotopy_isEquivariant G hK_cpt hK_disj_trans Φ_H hΦ_H_out,
      ?_, ?_, ?_, ?_⟩
    · intro s z hz; refine hΦ_eq_notMem s z ?_
      rw [mem_iUnion]; rintro ⟨h, w, hwK, rfl⟩
      exact hz (hint_inv h ▸ ⟨w, hW_intP (hK_sub_W hwK), rfl⟩)
    · intro s z hzM; refine hΦ_eq_notMem s z ?_
      rw [mem_iUnion]; rintro ⟨h, w, hwK, rfl⟩
      have hwM : w ∈ M := by
        have : h⁻¹ • (h • w) ∈ h⁻¹ • M := ⟨_, hzM, rfl⟩
        rwa [inv_smul_smul, hM_inv h⁻¹] at this
      exact Set.disjoint_left.mp hW_M (hK_sub_W hwK) hwM
    · intro s r hr
      by_cases hmem : geodesicLine m r ∈ K
      · rw [disjointTranslatesEquivariantIsotopy_apply_mem G hK_cpt hK_disj_trans Φ_H hΦ_H_out s
          hmem]
        have hJ_mem : T (kleinVal (geodesicLine m r)) ∈ J := by
          by_contra hnJ
          obtain ⟨r_o, hr_o, hball_o⟩ := Metric.isOpen_iff.mp hJ.isClosed.isOpen_filledHull_sdiff
            _ ⟨(hK_iff _).mp hmem, hnJ⟩
          have hleft : (⟨-(r_o / 2), (T (kleinVal (geodesicLine m r))).im⟩ : ℂ) ∈
              TauCeti.filledHull J := (hball_o (by
            rw [mem_ball, Complex.dist_eq, show (⟨-(r_o / 2), (T (kleinVal (geodesicLine m r))).im⟩
              : ℂ) - T (kleinVal (geodesicLine m r)) = ⟨-(r_o / 2), 0⟩ from
                Complex.ext (by simp [hT_re_m r]) (by simp), Complex.norm_def, Complex.normSq_apply]
            simp [Real.sqrt_mul_self_eq_abs, abs_of_pos (half_pos hr_o)]; linarith)).1
          have := hJ_ge _ hleft; rw [hsub0] at this; simp at this; linarith
        have hι_pt : ι ⟨T (kleinVal (geodesicLine m r)), (hK_iff _).mp hmem⟩ = geodesicLine m r :=
          kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))
        conv_lhs => rw [← hι_pt]
        rw [extendAmbientIsotopyFromCompact_apply_in ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix s _,
          hΦ_J_fix s _ hJ_mem, hι_pt]
      · refine hΦ_eq_notMem s _ ?_
        rw [mem_iUnion]; rintro ⟨h, w, hwK, hwEq⟩
        by_cases hh1 : h = 1
        · subst hh1; dsimp only at hwEq; rw [one_smul] at hwEq; exact hmem (hwEq ▸ hwK)
        · exact Set.disjoint_left.mp (hW_other_m h⁻¹ (inv_ne_one.mpr hh1)) (hK_sub_W hwK)
            ⟨geodesicLine m r, by rw [seamArc_def]; exact ⟨r, hr, rfl⟩,
              by dsimp only at hwEq ⊢; rw [← hwEq, inv_smul_smul]⟩
    · intro t
      have ht_rng : T (kleinVal (α t)) ∈ Set.range βp := hβ_rng.symm ▸ ⟨t, rfl⟩
      obtain ⟨s, hsEq⟩ := ht_rng
      have hαt_K : α t ∈ K := (hK_iff (α t)).mpr (hsEq ▸ hβ_in_J ⟨s, rfl⟩)
      have hι_pt : ι ⟨T (kleinVal (α t)), (hK_iff (α t)).mp hαt_K⟩ = α t :=
        kleinHomeomorph.injective (Subtype.ext (by simp [ι, kleinVal_def]))
      have himg : Φ_eq.finalHomeomorph (α t) =
          ι (Φ_J.finalHomeomorph ⟨T (kleinVal (α t)), (hK_iff (α t)).mp hαt_K⟩) := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
          disjointTranslatesEquivariantIsotopy_apply_mem G hK_cpt hK_disj_trans Φ_H hΦ_H_out
            1 hαt_K]
        conv_lhs => rw [← hι_pt]
        exact extendAmbientIsotopyFromCompact_apply_in ι hι_cont hι_inj hι_open Φ_J hΦ_J_fix 1 _
      have hT_img : T (kleinVal (Φ_eq.finalHomeomorph (α t))) = γ s := by
        rw [himg, hT_ι]
        have h1 : (⟨T (kleinVal (α t)), (hK_iff (α t)).mp hαt_K⟩ : TauCeti.filledHull J) =
            ⟨βp s, hβ_in_J ⟨s, rfl⟩⟩ := Subtype.ext hsEq.symm
        rw [h1]; exact hΦ_J_map s (hβ_in_J ⟨s, rfl⟩)
      rw [← hU_R_mem_iff, hT_img]
      have hγ_U' : γ s ∈ U' := hJU' (by
        rw [← hT_img, himg, hT_ι]; exact (Φ_J.finalHomeomorph _).2)
      exact hγ_U'.2.resolve_right (not_lt.mpr (hγ_lt s).2.le)
  have hp₀_eq : T (kleinVal (geodesicLine m (-η))) = ⟨0, y₀⟩ :=
    Complex.ext (hT_re_m (-η)) rfl
  have hp₁_eq : T (kleinVal (geodesicLine m (L_m + η))) = ⟨0, y₁⟩ :=
    Complex.ext (hT_re_m (L_m + η)) rfl
  have hIcc : Icc (0 : I) 1 = Set.univ := Set.eq_univ_of_forall fun t ↦ ⟨t.2.1, t.2.2⟩
  rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
  · let βp : Path (⟨0, y₀⟩ : ℂ) ⟨0, y₁⟩ :=
      ⟨⟨fun t ↦ T (kleinVal (α t)), T.continuous.comp hα_cont⟩,
       by dsimp only; rw [hα0, hp₀_eq], by dsimp only; rw [hα1, hp₁_eq]⟩
    have hC_eq : Set.range βp ∪ segment ℝ (⟨0, y₀⟩ : ℂ) ⟨0, y₁⟩ =
        T '' seamBigonBoundary m L_m η f 0 1 := by
      rw [seamBigonBoundary_def, hIcc, Set.image_univ, Set.image_union,
        chordToVertical_image_segment m false]
      congr 1
      · ext w; simp [βp, α]
      · rw [show f (seamParam m (-η) (L_m + η) 0) = _ from hα0,
          show f (seamParam m (-η) (L_m + η) 1) = _ from hα1, hp₀_eq, hp₁_eq]
    exact hpush_from_oriented hy_lt βp (T.injective.comp hα_inj) rfl hRe_pos hr₀' hr₁'
      hu₀_re hu₁_re (by simpa [βp, hp₀_eq] using hloc₀') (by simpa [βp, hp₁_eq] using hloc₁')
      (by rw [hC_eq, ← hB_T_eq]; exact hB_T_sub_U')
  · let rev : I → I := fun t ↦ ⟨1 - (t : ℝ), ⟨sub_nonneg.mpr t.2.2, by linarith [t.2.1]⟩⟩
    have hrev_cont : Continuous rev := (continuous_const.sub continuous_subtype_val).subtype_mk _
    have hrev_inj : Injective rev := fun a b h ↦ Subtype.ext (by linarith [congrArg Subtype.val h])
    have hrev_rng : Set.range (fun t : I ↦ T (kleinVal (α (rev t)))) =
        Set.range (fun t : I ↦ T (kleinVal (α t))) := by
      ext w; simp only [mem_range]; constructor
      · rintro ⟨t, rfl⟩; exact ⟨rev t, rfl⟩
      · rintro ⟨t, rfl⟩; exact ⟨rev t, by congr 2; ext; simp [rev]⟩
    let βp : Path (⟨0, y₁⟩ : ℂ) ⟨0, y₀⟩ :=
      ⟨⟨fun t ↦ T (kleinVal (α (rev t))), T.continuous.comp (hα_cont.comp hrev_cont)⟩,
       by dsimp only; rw [show rev 0 = 1 from Subtype.ext (by simp [rev]), hα1, hp₁_eq],
       by dsimp only; rw [show rev 1 = 0 from Subtype.ext (by simp [rev]), hα0, hp₀_eq]⟩
    have hC_eq : Set.range βp ∪ segment ℝ (⟨0, y₁⟩ : ℂ) ⟨0, y₀⟩ =
        T '' seamBigonBoundary m L_m η f 0 1 := by
      rw [seamBigonBoundary_def, hIcc, Set.image_univ, Set.image_union,
        chordToVertical_image_segment m false]
      congr 1
      · change Set.range (fun t : I ↦ T (kleinVal (α (rev t)))) = _
        rw [hrev_rng]; ext w; simp [α]
      · rw [show f (seamParam m (-η) (L_m + η) 0) = _ from hα0,
          show f (seamParam m (-η) (L_m + η) 1) = _ from hα1, hp₀_eq, hp₁_eq, segment_symm]
    exact hpush_from_oriented hy_gt βp ((T.injective.comp hα_inj).comp hrev_inj) hrev_rng
      (fun t ht ↦ hRe_pos (rev t) ⟨Subtype.mk_lt_mk.mpr (by
          change 0 < 1 - (t : ℝ); linarith [show (t : ℝ) < 1 from ht.2]),
        Subtype.mk_lt_mk.mpr (by change 1 - (t : ℝ) < 1; linarith [show (0 : ℝ) < t from ht.1])⟩)
      hr₁' hr₀' hu₁_re hu₀_re
      (by change ball (⟨0, y₁⟩ : ℂ) r₁' ∩ Set.range (fun t : I ↦ T (kleinVal (α (rev t)))) = _
          rw [hrev_rng, ← hp₁_eq]; exact hloc₁')
      (by change ball (⟨0, y₀⟩ : ℂ) r₀' ∩ Set.range (fun t : I ↦ T (kleinVal (α (rev t)))) = _
          rw [hrev_rng, ← hp₀_eq]; exact hloc₀')
      (by rw [hC_eq, ← hB_T_eq]; exact hB_T_sub_U')

/-! ### 3. Step C Part 2: Crosscut Straightening Inside the Fermi Rectangle -/

/-- **Step C Part 2**: given `f₁` fixing the outer stubs `[-w₀, -η] ∪ [L_m + η, L_m + w₀]`
pointwise and mapping `seamArc m (-η) (L_m + η)` into the open Fermi rectangle
`R_open = fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)` whose closure `R_ext` is
`G`-disjoint and avoids `(interior P_ext)ᶜ ∪ M ∪ ⋃_{g ≠ 1} g • m̂`, straightens `f₁` onto
`geodesicLine m` pointwise on `Icc (-w₀) (L_m + w₀)` via a single closed-ball crosscut isotopy. -/
private lemma exists_equivariant_isotopy_straighten_in_fermiRect
    {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext) (hM_inv : ∀ g : G, g • M = M)
    {m : PSL(2, ℝ)} {L_m w₀ η η' ε_F : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηη' : η < η')
    (hη'w : η' < w₀) (hε_F : 0 < ε_F)
    (hR_int : fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F) ⊆ interior P_ext)
    (hR_M : Disjoint (fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F)) M)
    (hR_disj : ∀ g : G, g ≠ 1 →
      Disjoint (g • (fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F)))
        (fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F)))
    (hR_other : ∀ g : G, g ≠ 1 →
      Disjoint (fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F))
        (g • seamArc m (-w₀) (L_m + w₀)))
    {f₁ : ℍ ≃ₜ ℍ}
    (hf₁_stubs : ∀ t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
      f₁ (geodesicLine m t) = geodesicLine m t)
    (hf₁_in : ∀ t : I, f₁ (seamParam m (-η) (L_m + η) t) ∈
      fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z) ∧
      (∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t ∈ Icc (-w₀) (L_m + w₀),
        Φ.finalHomeomorph (f₁ (geodesicLine m t)) = geodesicLine m t) := by
  classical
  set R_ext : Set ℍ := fermiCoord m '' (Icc (-η') (L_m + η') ×ˢ Icc (-ε_F) ε_F)
  set R_open : Set ℍ := fermiCoord m '' (Ioo (-η') (L_m + η') ×ˢ Ioo (-ε_F) ε_F)
  have hden : 0 < L_m + 2 * η' := by linarith
  have h2ε : 0 < 2 * ε_F := by positivity
  let eS : (I × I) ≃ₜ closedBall (0 : ℂ) 1 := TauCeti.unitSquareHomeomorphClosedBall
  let rectMap : I × I → ℍ := fun p ↦
    fermiCoord m (-η' + (p.1 : ℝ) * (L_m + 2 * η'), -ε_F + 2 * ε_F * (p.2 : ℝ))
  have hrect_cont : Continuous rectMap := (fermiCoord m).continuous.comp
    ((continuous_const.add
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).prodMk
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd))))
  have hrect_inj : Injective rectMap := fun p₁ p₂ h ↦ by
    have h1 := (fermiCoord m).injective h
    exact Prod.ext (Subtype.ext (by nlinarith [congrArg Prod.fst h1]))
      (Subtype.ext (by nlinarith [congrArg Prod.snd h1]))
  let ι : closedBall (0 : ℂ) 1 → ℍ := rectMap ∘ eS.symm
  have hι_cont : Continuous ι := hrect_cont.comp eS.symm.continuous
  have hι_inj : Injective ι := hrect_inj.comp eS.symm.injective
  have hrect_rng : Set.range rectMap = R_ext := by
    ext z; simp only [mem_range, R_ext, mem_image, mem_prod, mem_Icc, rectMap]; constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩,
        ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩⟩, rfl⟩
    · rintro ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩
      refine ⟨(⟨(t + η') / (L_m + 2 * η'), div_nonneg (by linarith) hden.le,
          (div_le_one hden).mpr (by linarith)⟩,
        ⟨(r + ε_F) / (2 * ε_F), div_nonneg (by linarith) h2ε.le,
          (div_le_one h2ε).mpr (by linarith)⟩), ?_⟩
      congr 1; ext <;> dsimp only
      · rw [div_mul_cancel₀ _ hden.ne']; ring
      · rw [mul_div_cancel₀ _ h2ε.ne']; ring
  have hι_rng : Set.range ι = R_ext := by
    rw [← hrect_rng]; ext z; simp [ι, eS.symm.surjective.exists]
  have hR_cpt : IsCompact R_ext :=
    (isCompact_Icc.prod isCompact_Icc).image (fermiCoord m).continuous
  let B_sph : Set (closedBall (0 : ℂ) 1) := Subtype.val ⁻¹' sphere (0 : ℂ) 1
  have hι_open_eq : ι '' B_sphᶜ = R_open := by
    have hpre : eS.symm '' B_sphᶜ = Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1 := by
      ext p; simp only [mem_image, mem_compl_iff, B_sph, mem_preimage, mem_prod, mem_Ioo]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hnot : eS.symm u ∉ TauCeti.unitSquareBoundary := fun hbd ↦
          hu ((TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff (eS.symm u)).mpr hbd |>
            fun h ↦ by simpa [eS] using h)
        rw [TauCeti.mem_unitSquareBoundary_iff] at hnot; push Not at hnot
        exact ⟨⟨lt_of_le_of_ne (eS.symm u).1.2.1 (Ne.symm hnot.1),
          lt_of_le_of_ne (eS.symm u).1.2.2 hnot.2.1⟩,
          ⟨lt_of_le_of_ne (eS.symm u).2.2.1 (Ne.symm hnot.2.2.1),
           lt_of_le_of_ne (eS.symm u).2.2.2 hnot.2.2.2⟩⟩
      · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        refine ⟨eS p, fun hsph ↦ ?_, eS.symm_apply_apply p⟩
        have hbd := (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff p).mp hsph
        rw [TauCeti.mem_unitSquareBoundary_iff] at hbd
        rcases hbd with h | h | h | h
        · exact h1a.ne' h
        · exact h1b.ne h
        · exact h2a.ne' h
        · exact h2b.ne h
    rw [show ι '' B_sphᶜ = rectMap '' (eS.symm '' B_sphᶜ) from
      Set.image_comp rectMap eS.symm B_sphᶜ, hpre]
    ext z; simp only [R_open, mem_image, mem_prod, mem_Ioo, rectMap]; constructor
    · rintro ⟨p, ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩
      have ha : (0 : ℝ) < p.1 := h1a; have hb : (p.1 : ℝ) < 1 := h1b
      have hc : (0 : ℝ) < p.2 := h2a; have hd : (p.2 : ℝ) < 1 := h2b
      exact ⟨_, ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, rfl⟩
    · rintro ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩
      refine ⟨(⟨(t + η') / (L_m + 2 * η'), div_nonneg (by linarith) hden.le,
          (div_le_one hden).mpr (by linarith)⟩,
        ⟨(r + ε_F) / (2 * ε_F), div_nonneg (by linarith) h2ε.le,
          (div_le_one h2ε).mpr (by linarith)⟩),
        ⟨⟨Subtype.mk_lt_mk.mpr (div_pos (by linarith) hden),
          Subtype.mk_lt_mk.mpr ((div_lt_one hden).mpr (by linarith))⟩,
         ⟨Subtype.mk_lt_mk.mpr (div_pos (by linarith) h2ε),
          Subtype.mk_lt_mk.mpr ((div_lt_one h2ε).mpr (by linarith))⟩⟩, ?_⟩
      congr 1; ext <;> dsimp only
      · rw [div_mul_cancel₀ _ hden.ne']; ring
      · rw [mul_div_cancel₀ _ h2ε.ne']; ring
  have hι_open : IsOpen (ι '' B_sphᶜ) := by
    rw [hι_open_eq]; exact (fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)
  -- Construct the two crosscuts `α_ball` and `β_ball` in `closedBall (0 : ℂ) 1`.
  have hα_ext_open : ∀ t ∈ Ioo (0 : I) 1, f₁ (seamParam m (-η') (L_m + η') t) ∈ R_open := by
    intro t ht
    set s : ℝ := -η' + (t : ℝ) * (L_m + η' - -η')
    have hs_lo : -η' < s := by dsimp only [s]; nlinarith [show (0 : ℝ) < t from ht.1]
    have hs_hi : s < L_m + η' := by dsimp only [s]; nlinarith [show (t : ℝ) < 1 from ht.2]
    rw [seamParam_def]
    by_cases h1 : s ≤ -η
    · rw [hf₁_stubs s (Or.inl ⟨by linarith, h1⟩)]
      exact ⟨(s, 0), ⟨⟨hs_lo, hs_hi⟩, ⟨by linarith, hε_F⟩⟩, fermiCoord_zero_snd m s⟩
    · by_cases h2 : L_m + η ≤ s
      · rw [hf₁_stubs s (Or.inr ⟨h2, by linarith⟩)]
        exact ⟨(s, 0), ⟨⟨hs_lo, hs_hi⟩, ⟨by linarith, hε_F⟩⟩, fermiCoord_zero_snd m s⟩
      · have hden0 : 0 < L_m + 2 * η := by linarith
        let t' : I := ⟨(s + η) / (L_m + 2 * η),
          div_nonneg (by linarith) hden0.le, (div_le_one hden0).mpr (by linarith)⟩
        have hs_eq : geodesicLine m s = seamParam m (-η) (L_m + η) t' := by
          rw [seamParam_def]; congr 1; dsimp only [t']
          rw [show L_m + η - -η = L_m + 2 * η by ring, div_mul_cancel₀ _ hden0.ne']; ring
        rw [hs_eq]; exact hf₁_in t'
  have hα_ext_in : ∀ t : I, f₁ (seamParam m (-η') (L_m + η') t) ∈ R_ext := fun t ↦ by
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · have ht_eq : t = 0 := Subtype.ext ht0.symm; rw [ht_eq, seamParam_def]
      simp only [Set.Icc.coe_zero, zero_mul, add_zero]
      rw [hf₁_stubs (-η') (Or.inl ⟨by linarith, by linarith⟩)]
      exact ⟨(-η', 0), ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, hε_F.le⟩⟩, fermiCoord_zero_snd m _⟩
    · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · have ht_eq : t = 1 := Subtype.ext ht1; rw [ht_eq, seamParam_def]
        simp only [Set.Icc.coe_one, one_mul, add_sub_cancel]
        rw [hf₁_stubs (L_m + η') (Or.inr ⟨by linarith, by linarith⟩)]
        exact ⟨(L_m + η', 0), ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, hε_F.le⟩⟩,
          fermiCoord_zero_snd m _⟩
      · obtain ⟨q, hq, hqEq⟩ := hα_ext_open t ⟨ht0, ht1⟩
        exact ⟨q, ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩, hqEq⟩
  let e_ι : closedBall (0 : ℂ) 1 ≃ₜ R_ext :=
    Continuous.homeoOfEquivCompactToT2
      (f := (Equiv.ofInjective ι hι_inj).trans (Homeomorph.setCongr hι_rng).toEquiv)
      (hι_cont.subtype_mk fun u ↦ hι_rng ▸ mem_range_self u)
  have he_ι_coe (u : closedBall (0 : ℂ) 1) : (e_ι u : ℍ) = ι u := rfl
  let α_ball : I → ℂ := fun t ↦ (e_ι.symm ⟨f₁ (seamParam m (-η') (L_m + η') t), hα_ext_in t⟩ : ℂ)
  let β_ball : I → ℂ := fun t ↦ (eS (t, ⟨1 / 2, by norm_num, by norm_num⟩) : ℂ)
  have hβ_ι (t : I) : ι (eS (t, ⟨1 / 2, by norm_num, by norm_num⟩)) =
      seamParam m (-η') (L_m + η') t := by
    simp only [ι, Function.comp, eS.symm_apply_apply, rectMap, seamParam_def]
    have h1 : -η' + (t : ℝ) * (L_m + 2 * η') = -η' + (t : ℝ) * (L_m + η' - -η') := by ring
    have h2 : -ε_F + 2 * ε_F * (1 / 2 : ℝ) = 0 := by ring
    rw [h1, h2, fermiCoord_zero_snd]
  have hα_ball_cont : Continuous α_ball := continuous_subtype_val.comp (e_ι.symm.continuous.comp
    ((f₁.continuous.comp (continuous_seamParam m (-η') (L_m + η'))).subtype_mk hα_ext_in))
  have hα_ball_inj : Injective α_ball := fun t₁ t₂ h ↦
    injective_seamParam m (by linarith) (f₁.injective
      (congrArg Subtype.val (e_ι.symm.injective (Subtype.ext h))))
  have hβ_ball_cont : Continuous β_ball := continuous_subtype_val.comp
    (eS.continuous.comp (continuous_id.prodMk continuous_const))
  have hβ_ball_inj : Injective β_ball := fun t₁ t₂ h ↦
    congrArg Prod.fst (eS.injective (Subtype.ext h))
  have hα0_eq : α_ball 0 = β_ball 0 := by
    dsimp only [α_ball, β_ball]; congr 1
    apply e_ι.injective; apply Subtype.ext; rw [e_ι.apply_symm_apply, he_ι_coe, hβ_ι 0]
    simp only [seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
    exact hf₁_stubs (-η') (Or.inl ⟨hη'w.le |> fun h ↦ by linarith, by linarith⟩)
  have hα1_eq : α_ball 1 = β_ball 1 := by
    dsimp only [α_ball, β_ball]; congr 1
    apply e_ι.injective; apply Subtype.ext; rw [e_ι.apply_symm_apply, he_ι_coe, hβ_ι 1]
    simp only [seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hf₁_stubs (L_m + η') (Or.inr ⟨by linarith, by linarith⟩)
  have hp_sph : α_ball 0 ∈ sphere (0 : ℂ) 1 := by
    rw [hα0_eq]; exact (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff _).mpr
      (by rw [TauCeti.mem_unitSquareBoundary_iff]; exact Or.inl rfl)
  have hq_sph : α_ball 1 ∈ sphere (0 : ℂ) 1 := by
    rw [hα1_eq]; exact (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff _).mpr
      (by rw [TauCeti.mem_unitSquareBoundary_iff]; exact Or.inr (Or.inl rfl))
  have hα_int_ball : α_ball '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have hmem : f₁ (seamParam m (-η') (L_m + η') t) ∈ ι '' B_sphᶜ :=
      hι_open_eq.symm ▸ hα_ext_open t ht
    obtain ⟨u, hu, huEq⟩ := hmem
    have hu_eq : e_ι.symm ⟨f₁ (seamParam m (-η') (L_m + η') t), hα_ext_in t⟩ = u :=
      e_ι.injective (Subtype.ext (by rw [e_ι.apply_symm_apply, he_ι_coe]; exact huEq.symm))
    rw [show α_ball t = (u : ℂ) from congrArg Subtype.val hu_eq]
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_ne (mem_closedBall_zero_iff.mp u.2)
      (fun h1 ↦ hu (mem_sphere_zero_iff_norm.mpr h1))
  have hβ_int_ball : β_ball '' Ioo (0 : I) 1 ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨t, ht, rfl⟩
    rw [mem_ball_zero_iff]
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp (eS _).2) fun h1 ↦ ?_
    have hbd := (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff _).mp
      (mem_sphere_zero_iff_norm.mpr h1)
    rw [TauCeti.mem_unitSquareBoundary_iff] at hbd
    rcases hbd with h | h | h | h
    · exact ht.1.ne' h
    · exact ht.2.ne h
    · have := congrArg Subtype.val h; norm_num at this
    · have := congrArg Subtype.val h; norm_num at this
  obtain ⟨Φ_B, hΦ_B_fix, hΦ_B_map⟩ := TauCeti.exists_ambientIsotopy_closedBall_crosscut_rel_boundary
    hα_ball_cont hα_ball_inj hβ_ball_cont hβ_ball_inj hα0_eq hα1_eq hp_sph hq_sph
    hα_int_ball hβ_int_ball
  set Φ_H : TauCeti.AmbientIsotopy ℍ :=
    extendAmbientIsotopyFromCompact ι hι_cont hι_inj hι_open Φ_B hΦ_B_fix
  have hΦ_H_out : ∀ (s : I) (z : ℍ), z ∉ R_ext → Φ_H.toContinuousMap (s, z) = z := fun s z hz ↦
    extendAmbientIsotopyFromCompact_apply_out ι hι_cont hι_inj hι_open Φ_B hΦ_B_fix s
      (hι_rng.symm ▸ hz)
  set Φ_eq : TauCeti.AmbientIsotopy ℍ :=
    disjointTranslatesEquivariantIsotopy G hR_cpt hR_disj Φ_H hΦ_H_out
  have hΦ_eq_notMem : ∀ (s : I) (z : ℍ), z ∉ ⋃ h : G, h • R_ext →
      Φ_eq.toContinuousMap (s, z) = z := fun s z hz ↦
    disjointTranslatesEquivariantIsotopy_apply_not_mem G hR_cpt hR_disj Φ_H hΦ_H_out s hz
  have hint_inv : ∀ h : G, h • interior P_ext = interior P_ext := fun h ↦ by
    simpa [Set.image_smul, hP_inv h] using (Homeomorph.smul h).image_interior P_ext
  refine ⟨Φ_eq,
    disjointTranslatesEquivariantIsotopy_isEquivariant G hR_cpt hR_disj Φ_H hΦ_H_out,
    ?_, ?_, ?_⟩
  · intro s z hz; refine hΦ_eq_notMem s z ?_
    rw [mem_iUnion]; rintro ⟨h, w, hwR, rfl⟩
    exact hz (hint_inv h ▸ ⟨w, hR_int hwR, rfl⟩)
  · intro s z hzM; refine hΦ_eq_notMem s z ?_
    rw [mem_iUnion]; rintro ⟨h, w, hwR, rfl⟩
    have hwM : w ∈ M := by
      have : h⁻¹ • (h • w) ∈ h⁻¹ • M := ⟨_, hzM, rfl⟩
      rwa [inv_smul_smul, hM_inv h⁻¹] at this
    exact Set.disjoint_left.mp hR_M hwR hwM
  · intro s hs
    by_cases hs_in : s ∈ Icc (-η') (L_m + η')
    · let t : I := ⟨(s + η') / (L_m + 2 * η'),
        div_nonneg (by linarith [hs_in.1]) hden.le, (div_le_one hden).mpr (by linarith [hs_in.2])⟩
      have hs_param : seamParam m (-η') (L_m + η') t = geodesicLine m s := by
        rw [seamParam_def]; congr 1; dsimp only [t]
        rw [show L_m + η' - -η' = L_m + 2 * η' by ring, div_mul_cancel₀ _ hden.ne']; ring
      rw [← hs_param, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply,
        disjointTranslatesEquivariantIsotopy_apply_mem G hR_cpt hR_disj Φ_H hΦ_H_out 1
          (hα_ext_in t)]
      set u : closedBall (0 : ℂ) 1 := e_ι.symm ⟨f₁ (seamParam m (-η') (L_m + η') t), hα_ext_in t⟩
      have hu_ι : ι u = f₁ (seamParam m (-η') (L_m + η') t) := by
        have := congrArg Subtype.val (e_ι.apply_symm_apply
          ⟨f₁ (seamParam m (-η') (L_m + η') t), hα_ext_in t⟩)
        exact this
      conv_lhs => rw [← hu_ι]
      rw [extendAmbientIsotopyFromCompact_apply_in ι hι_cont hι_inj hι_open Φ_B hΦ_B_fix 1 u,
        ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
      have hmap : Φ_B.finalHomeomorph u = eS (t, ⟨1 / 2, by norm_num, by norm_num⟩) :=
        Subtype.ext (hΦ_B_map t u.2)
      rw [hmap, hβ_ι t]
    · have hs_stub : s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) := by
        rw [mem_Icc] at hs_in; push Not at hs_in
        by_cases h1 : s < -η'
        · exact Or.inl ⟨hs.1, by linarith⟩
        · exact Or.inr ⟨by linarith [hs_in (not_lt.mp h1)], hs.2⟩
      rw [hf₁_stubs s hs_stub, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply]
      refine hΦ_eq_notMem 1 _ ?_
      rw [mem_iUnion]; rintro ⟨h, w, hwR, hwEq⟩
      by_cases hh1 : h = 1
      · subst hh1; dsimp only at hwEq; rw [one_smul] at hwEq
        obtain ⟨⟨u, v⟩, ⟨hu, -⟩, huv⟩ := hwEq ▸ hwR
        have h1 : u = s := congrArg Prod.fst
          ((fermiCoord m).injective (huv.trans (fermiCoord_zero_snd m s).symm))
        exact hs_in (h1 ▸ hu)
      · exact Set.disjoint_left.mp (hR_other h⁻¹ (inv_ne_one.mpr hh1)) hwR
          ⟨geodesicLine m s, by rw [seamArc_def]; exact ⟨s, hs, rfl⟩,
            by dsimp only at hwEq ⊢; rw [← hwEq, inv_smul_smul]⟩

/-! ### 4. Step C and the Full Single-Seam Straightening Theorem -/

/-- **Step C (Crossing-Free Seam Straightening)**: given a transverse seam map `f : ℍ ≃ₜ ℍ` with
`seamCrossings G m L_m w₀ η f = ∅`, produces a `G`-equivariant ambient isotopy `Φ` fixing
`(interior P_ext)ᶜ` and `M` pointwise at all times such that
`Φ.finalHomeomorph (f (geodesicLine m t)) = geodesicLine m t` for all `t ∈ Icc (-w₀) (L_m + w₀)`. -/
theorem exists_equivariant_isotopy_fixing_seam_of_no_crossings
    {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hno : seamCrossings G m L_m w₀ η f = ∅) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z) ∧
      (∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t ∈ Icc (-w₀) (L_m + w₀),
        Φ.finalHomeomorph (f (geodesicLine m t)) = geodesicLine m t) := by
  set η' : ℝ := (η + w₀) / 2
  have hηη' : η < η' := by dsimp only [η']; linarith
  have hη'w : η' < w₀ := by dsimp only [η']; linarith
  obtain ⟨ε_F, hε_F, -, hR_int, hR_M, hR_disj, hR_other⟩ :=
    exists_fermiRect_disjoint G hM_closed m (hη.trans hηη') hη'w zero_lt_one hm_in hm_disj hM_disj
  obtain ⟨Φ₁, hΦ₁_eq, hΦ₁_out, hΦ₁_M, hΦ₁_m, hΦ₁_in⟩ :=
    exists_equivariant_isotopy_push_into_fermiRect hP_inv hP_convex hM_closed hM_inv hM_escape
      hL hη hηη' hη'w hε_F hm_in hm_ends hm_line hm_disj hM_disj hf hno
  set f₁ : ℍ ≃ₜ ℍ := f.trans Φ₁.finalHomeomorph
  have hf₁_stubs : ∀ t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀),
      f₁ (geodesicLine m t) = geodesicLine m t := fun t ht ↦ by
    have hft := ((isTransverseSeamMap_def ..).mp hf).2.2.2.1 t ht
    have ht_m : t ∈ Icc (-w₀) (L_m + w₀) := ht.elim
      (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩)
    change Φ₁.finalHomeomorph (f (geodesicLine m t)) = geodesicLine m t
    rw [hft, TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact hΦ₁_m 1 t ht_m
  obtain ⟨Φ₂, hΦ₂_eq, hΦ₂_out, hΦ₂_M, hΦ₂_fix⟩ :=
    exists_equivariant_isotopy_straighten_in_fermiRect hP_inv hM_inv hL hη hηη' hη'w hε_F
      hR_int hR_M hR_disj hR_other hf₁_stubs hΦ₁_in
  refine ⟨Φ₁.trans Φ₂, hΦ₁_eq.trans hΦ₂_eq, ?_, ?_, ?_⟩
  · intro s z hz; rw [TauCeti.AmbientIsotopy.trans_apply, hΦ₁_out s z hz, hΦ₂_out s z hz]
  · intro s z hz; rw [TauCeti.AmbientIsotopy.trans_apply, hΦ₁_M s z hz, hΦ₂_M s z hz]
  · intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    exact hΦ₂_fix t ht

/-- **Full Single-Seam Equivariant Straightening Theorem**: combines polygonal transverse
approximation (Step A), innermost-bigon elimination (Step B), and crossing-free straightening
(Step C). Given a `G`-equivariant `f : ℍ ≃ₜ ℍ` fixing `(interior P_ext)ᶜ`, `M`, and both stub
boxes of `m`, produces a `G`-equivariant ambient isotopy `Φ` fixing `(interior P_ext)ᶜ ∪ M`
pointwise at all times such that `Φ.finalHomeomorph ∘ f` fixes `seamArc m (-w₀) (L_m + w₀)`
pointwise. -/
theorem exists_equivariant_isotopy_fixing_seam
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    (m : PSL(2, ℝ)) {L_m w₀ η ε₀ : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀) (hε₀ : 0 < ε₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_ends : geodesicLine m (-w₀) ∉ interior P_ext ∧ geodesicLine m (L_m + w₀) ∉ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (g : G) (z : ℍ), f (g • z) = g • f z)
    (hf_out : ∀ z : ℍ, z ∉ interior P_ext → f z = z)
    (hf_M : ∀ z ∈ M, f z = z)
    (hf_stubs : ∀ t ∈ Icc (-w₀) 0 ∪ Icc L_m (L_m + w₀), ∀ r ∈ Icc (-ε₀) ε₀,
      f (fermiCoord m (t, r)) = fermiCoord m (t, r)) :
    ∃ Φ : TauCeti.AmbientIsotopy ℍ,
      IsEquivariantAmbientIsotopy G Φ ∧
      (∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z) ∧
      (∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z) ∧
      (∀ t ∈ Icc (-w₀) (L_m + w₀),
        Φ.finalHomeomorph (f (geodesicLine m t)) = geodesicLine m t) := by
  obtain ⟨Φ_A, hA_eq, hA_out, hA_M, -, hf_A⟩ :=
    exists_equivariant_isotopy_transverse_seam G hP_inv hM_closed hM_inv m hL hη hηw hε₀
      hm_in hm_disj hM_disj f hf_eq hf_out hf_M hf_stubs
  obtain ⟨Φ_B, hB_eq, hB_out, hB_M, -, hf_B, hno_B⟩ :=
    exists_equivariant_isotopy_no_seamCrossings hP_inv hP_convex hM_closed hM_inv hM_escape
      hL hη hηw hm_in hm_ends hm_line hm_disj hM_disj hf_A
  obtain ⟨Φ_C, hC_eq, hC_out, hC_M, hC_fix⟩ :=
    exists_equivariant_isotopy_fixing_seam_of_no_crossings hP_inv hP_convex hM_closed hM_inv
      hM_escape hL hη hηw hm_in hm_ends hm_line hm_disj hM_disj hf_B hno_B
  refine ⟨(Φ_A.trans Φ_B).trans Φ_C, (hA_eq.trans hB_eq).trans hC_eq, ?_, ?_, ?_⟩
  · intro s z hz
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
      hA_out s z hz, hB_out s z hz, hC_out s z hz]
  · intro s z hz
    rw [TauCeti.AmbientIsotopy.trans_apply, TauCeti.AmbientIsotopy.trans_apply,
      hA_M s z hz, hB_M s z hz, hC_M s z hz]
  · intro t ht
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_trans, TauCeti.AmbientIsotopy.finalHomeomorph_trans]
    exact hC_fix t ht

end SeamStraightening

end TauCeti.UpperHalfPlane

end
