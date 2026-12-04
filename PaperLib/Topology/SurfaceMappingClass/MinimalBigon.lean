module

public import PaperLib.Topology.SurfaceMappingClass.WeakBigon

import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Complex.PlaneSeparation.LocalSeparation
import TauCeti.Topology.FilledHull

/-!
# Minimal Bigons Free of Interior Geodesic and Curve Arcs

This module extracts a minimal-crossing-count weak bigon `(1, γ₀, a, b)` in the Beltrami–Klein
disk and proves its interior emptiness properties:

- `TauCeti.UpperHalfPlane.exists_minimal_bigon`: minimizes the crossing count inside
  `bigonDiskH h₀ τ₀ f γ₁ a b`, normalizes `γ₁ = 1`, and proves that no `Γ`-translate of `L₀`
  or `f '' L₀` enters the open interior `bigonDisk \ bigonBoundary`, no `Γ`-translate of `L₀`
  meets the open curve boundary `c '' Ioo a b`, and the bigon lies in `{T.re ≥ 0}` with open
  interior in `{T.re > 0}`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation)

private lemma not_mem_subDisk_of_mem_boundary {J J' : Set ℂ}
    (hJ : TauCeti.IsJordanCurve J) (hJ' : TauCeti.IsJordanCurve J')
    (hsub : TauCeti.filledHull J' ⊆ TauCeti.filledHull J)
    {w : ℂ} (hwJ : w ∈ J) (hw_not : w ∉ J') : w ∉ TauCeti.filledHull J' := fun hwD' ↦ by
  have hw_int : w ∈ interior (TauCeti.filledHull J) :=
    interior_maximal (sdiff_subset.trans hsub)
      hJ'.isClosed.isOpen_filledHull_sdiff ⟨hwD', hw_not⟩
  rw [hJ.interior_filledHull] at hw_int; exact hw_int.2 hwJ

private lemma minimal_no_line_int {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀),
        ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    {f : ℍ ≃ₜ ℍ} (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    {γ₀ : Γ} {a b : ℝ} (hB : IsWeakBigon h₀ τ₀ f 1 γ₀ a b)
    (hmin : ∀ (δ₁ δ₂ : Γ) (a' b' : ℝ), IsWeakBigon h₀ τ₀ f δ₁ δ₂ a' b' →
      (bigonDiskH h₀ τ₀ f (1 : Γ) a b ∩ {z : ℍ | ∃ η₁ η₂ : Γ,
        z ∈ η₁ • (f '' Set.range (geodesicLine h₀)) ∧
        z ∈ η₂ • Set.range (geodesicLine h₀)}).ncard ≤
      (bigonDiskH h₀ τ₀ f δ₁ a' b' ∩ {z : ℍ | ∃ η₁ η₂ : Γ,
        z ∈ η₁ • (f '' Set.range (geodesicLine h₀)) ∧
        z ∈ η₂ • Set.range (geodesicLine h₀)}).ncard) :
    ∀ (γ : Γ) (z : ℍ), z ∈ γ • Set.range (geodesicLine h₀) →
      kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  set allCross : Set ℍ :=
    {z : ℍ | ∃ η₁ η₂ : Γ, z ∈ η₁ • C ∧ z ∈ η₂ • Set.range (geodesicLine h₀)}
  obtain ⟨hJ, hD_ball, hH_cpt⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set DH := bigonDiskH h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a)
  set q := kleinVal (c b)
  have hpq : p ≠ q := fun h ↦ hab.ne (hc_inj (kleinHomeomorph.injective (Subtype.ext h)))
  have hD_eq : D = TauCeti.filledHull J := bigonDisk_def ..
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  have hp_cross : c a ∈ DH ∩ allCross :=
    ⟨TauCeti.subset_filledHull (show p ∈ J from hJ_eq ▸ Or.inr (left_mem_segment ℝ p q)),
      1, γ₀, by simpa using hc_mem a, haL⟩
  have hq_cross : c b ∈ DH ∩ allCross :=
    ⟨TauCeti.subset_filledHull (show q ∈ J from hJ_eq ▸ Or.inr (right_mem_segment ℝ p q)),
      1, γ₀, by simpa using hc_mem b, hbL⟩
  have hfin_D : (DH ∩ allCross).Finite :=
    finite_allCrossings_compact hτ₀ hg₀ f hf_eq hf_trans.finite_orbits hH_cpt
  intro γ z hzL hzInt
  have hz_eq : z ∈ Set.range (geodesicLine ((γ : PSL(2, ℝ)) * h₀)) := by
    rw [← smul_geodesicLine_range]; exact hzL
  obtain ⟨s₀, hs₀⟩ := hz_eq
  set k : PSL(2, ℝ) := (γ : PSL(2, ℝ)) * h₀
  set g : ℝ → ℂ := fun s ↦ kleinVal (geodesicLine k s)
  have hg_cont : Continuous g := continuous_subtype_val.comp
    (kleinHomeomorph.continuous.comp (isometry_geodesicLine k).continuous)
  have hD_not_sp : ∀ w : ℂ, ‖w‖ = 1 → w ∉ D := fun w hw hwD ↦ by
    have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hD_ball hwD); linarith
  obtain ⟨sL, hsL_out, hsL_lt⟩ :=
    ((tendsto_kleinHomeomorph_geodesicLine_atBot k).eventually
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.mem_nhds
        (hD_not_sp _ (mem_sphere_zero_iff_norm.mp (cayleyBoundary _).2)))).and
      (eventually_lt_atBot s₀) |>.exists
  obtain ⟨sR, hsR_out, hsR_gt⟩ :=
    ((tendsto_kleinHomeomorph_geodesicLine_atTop k).eventually
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.mem_nhds
        (hD_not_sp _ (mem_sphere_zero_iff_norm.mp (cayleyBoundary _).2)))).and
      (eventually_gt_atTop s₀) |>.exists
  obtain ⟨sa, sb, -, hsa_lt, hsb_gt, -, hopen_in, hsa_fr, hsb_fr⟩ :=
    exists_exit_interval hg_cont hJ.isClosed.isOpen_filledHull_sdiff hsL_lt hsR_gt
      (by simpa only [D, bigonDisk_def, g, hs₀] using hzInt)
      (fun h ↦ hsL_out h.1) (fun h ↦ hsR_out h.1)
  rw [hJ.frontier_filledHull_sdiff] at hsa_fr hsb_fr
  have hgs_seg : segment ℝ (g sa) (g sb) = g '' Icc sa sb := by
    have h1 := image_kleinHomeomorph_geodesicSegment (geodesicLine k sa) (geodesicLine k sb)
    rw [geodesicSegment_geodesicLine, Set.uIcc_of_le (hsa_lt.trans hsb_gt).le,
      image_image] at h1
    exact h1.symm
  have hgs_open : openSegment ℝ (g sa) (g sb) = g '' Ioo sa sb := by
    have hne_ab : g sa ≠ g sb := fun h ↦ (hsa_lt.trans hsb_gt).ne
      (geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext h)))
    ext w; constructor
    · intro hw
      obtain ⟨s, hs, rfl⟩ := hgs_seg ▸ openSegment_subset_segment ℝ _ _ hw
      obtain ⟨t, ht, htw⟩ := openSegment_eq_image' ℝ (g sa) (g sb) ▸ hw
      refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h ↦ ?_, lt_of_le_of_ne hs.2 fun h ↦ ?_⟩, rfl⟩
      · have : t • (g sb - g sa) = 0 := by simpa [h] using htw
        exact ht.1.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hne_ab.symm))
      · have h1 : (1 - t) • (g sb - g sa) = 0 := by
          have : g sa + t • (g sb - g sa) = g sb := by simpa [h] using htw
          simp only [Complex.real_smul] at this ⊢; push_cast; linear_combination -this
        linarith [ht.2, (smul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne_ab.symm)]
    · rintro ⟨s, hs, rfl⟩
      have hmem_seg : g s ∈ segment ℝ (g sa) (g sb) :=
        hgs_seg ▸ ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
      obtain ⟨t, ht, htw⟩ := segment_eq_image' ℝ (g sa) (g sb) ▸ hmem_seg
      refine openSegment_eq_image' ℝ (g sa) (g sb) ▸ ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦
          hs.1.ne' (geodesicLine_injective k (kleinHomeomorph.injective
            (Subtype.ext (by simpa [← h0, g, kleinVal_def] using htw.symm)))),
        lt_of_le_of_ne ht.2 fun h1 ↦
          hs.2.ne (geodesicLine_injective k (kleinHomeomorph.injective
            (Subtype.ext (by simpa [h1, g, kleinVal_def] using htw.symm))))⟩, htw⟩
  have hseg_sub_D : segment ℝ (g sa) (g sb) ⊆ D := by
    rw [hgs_seg]; rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact TauCeti.subset_filledHull hsa_fr
    · rcases eq_or_lt_of_le hs.2 with rfl | h2
      · exact TauCeti.subset_filledHull hsb_fr
      · exact (hopen_in s ⟨h1, h2⟩).1
  have hnot_open_β (s : ℝ) (hfr : g s ∈ J) (hnot : g s ∉ openSegment ℝ p q) :
      ∃ t ∈ Icc a b, g s = kleinVal (c t) := by
    rcases hJ_eq ▸ hfr with ⟨t, ht, hEq⟩ | hseg
    · exact ⟨t, ht, hEq.symm⟩
    · obtain ⟨u, hu, huEq⟩ := segment_eq_image' ℝ p q ▸ hseg
      by_cases hu0 : u = 0
      · exact ⟨a, left_mem_Icc.mpr hab.le, by simpa [hu0] using huEq.symm⟩
      · by_cases hu1 : u = 1
        · exact ⟨b, right_mem_Icc.mpr hab.le, by simpa [hu1] using huEq.symm⟩
        · exact (hnot (openSegment_eq_image' ℝ p q ▸
            ⟨u, ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩, huEq⟩)).elim
  have hnot_open_of_eq_ep {w : ℂ} (hw : w = p ∨ w = q) : w ∉ openSegment ℝ p q := by
    intro hmem; obtain ⟨u, hu, huEq⟩ := openSegment_eq_image' ℝ p q ▸ hmem
    rcases hw with rfl | rfl
    · have : u • (q - p) = 0 := by simpa using huEq
      exact hu.1.ne' ((smul_eq_zero.mp this).resolve_right (sub_ne_zero.mpr hpq.symm))
    · have h2 : (1 - u) • (q - p) = 0 := by
        have : p + u • (q - p) = q := by simpa using huEq
        simp only [Complex.real_smul] at this ⊢; push_cast; linear_combination -this
      linarith [hu.2, (smul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr hpq.symm)]
  have hgs_L (s : ℝ) : geodesicLine k s ∈ γ • Set.range (geodesicLine h₀) := by
    change geodesicLine ((γ : PSL(2, ℝ)) * h₀) s ∈
      (γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)
    rw [smul_geodesicLine_range]; exact ⟨s, rfl⟩
  obtain ⟨ta, tb, hta, htb, hne_ab, htaEq, htbEq, hmiss_ep⟩ : ∃ ta tb : ℝ,
      ta ∈ Icc a b ∧ tb ∈ Icc a b ∧ ta ≠ tb ∧
      g sa = kleinVal (c ta) ∧ g sb = kleinVal (c tb) ∧
      (p ∉ ({g sa, g sb} : Set ℂ) ∨ q ∉ ({g sa, g sb} : Set ℂ)) := by
    by_cases hsame : γ₀⁻¹ * γ ∈ Subgroup.zpowers g₀
    · have hLeq : γ • Set.range (geodesicLine h₀) = γ₀ • Set.range (geodesicLine h₀) := by
        obtain ⟨m, hm⟩ := hsame
        dsimp only at hm
        have h1 : γ = γ₀ * g₀ ^ m := by rw [hm]; group
        rw [h1, mul_smul, zpow_smul_range_geodesicLine hg₀ m]
      obtain ⟨sp, hsp⟩ : ∃ sp : ℝ, g sp = p := by
        have : c a ∈ Set.range (geodesicLine k) := by
          rw [← smul_geodesicLine_range, ← Subgroup.smul_def, hLeq]; exact haL
        obtain ⟨sp, hsp⟩ := this; exact ⟨sp, congrArg kleinVal hsp⟩
      obtain ⟨sq, hsq⟩ : ∃ sq : ℝ, g sq = q := by
        have : c b ∈ Set.range (geodesicLine k) := by
          rw [← smul_geodesicLine_range, ← Subgroup.smul_def, hLeq]; exact hbL
        obtain ⟨sq, hsq⟩ := this; exact ⟨sq, congrArg kleinVal hsq⟩
      have hβ_eq : segment ℝ p q = g '' Icc (min sp sq) (max sp sq) := by
        rw [← hsp, ← hsq]
        have h1 := image_kleinHomeomorph_geodesicSegment (geodesicLine k sp) (geodesicLine k sq)
        rw [geodesicSegment_geodesicLine, image_image] at h1; exact h1.symm
      have hsp_ne_sq : sp ≠ sq := fun h ↦ hpq (hsp ▸ hsq ▸ congrArg g h)
      have hminmax : min sp sq < max sp sq := lt_of_le_of_ne min_le_max
        (by rcases le_total sp sq with h1 | h1 <;> simp [h1, hsp_ne_sq, hsp_ne_sq.symm])
      have hs0_out : s₀ < min sp sq ∨ max sp sq < s₀ := by
        by_contra hmid; push Not at hmid
        exact (hs₀.symm ▸ hzInt).2 (hJ_eq ▸ Or.inr (hβ_eq ▸ ⟨s₀, hmid, rfl⟩))
      rcases hs0_out with hlt | hgt
      · have hsb_le : sb ≤ min sp sq := by
          by_contra hgt'; push Not at hgt'
          exact (hopen_in (min sp sq) ⟨hsa_lt.trans hlt, hgt'⟩).2
            (hJ_eq ▸ Or.inr (hβ_eq ▸ ⟨min sp sq, ⟨le_rfl, min_le_max⟩, rfl⟩))
        have hsa_not : g sa ∉ openSegment ℝ p q := fun hs' ↦ by
          obtain ⟨s, hs, hEq⟩ := hβ_eq ▸ openSegment_subset_segment ℝ p q hs'
          have := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext hEq))
          linarith [hs.1, hsa_lt, hlt]
        have hsb_not : g sb ∉ openSegment ℝ p q := fun hs' ↦ by
          obtain ⟨s, hs, hEq⟩ := hβ_eq ▸ openSegment_subset_segment ℝ p q hs'
          have heq := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext hEq))
          have hmin_eq : s = min sp sq := le_antisymm (heq ▸ hsb_le) hs.1
          exact hnot_open_of_eq_ep (by
            rw [← heq, hmin_eq]
            rcases min_choice sp sq with h | h <;> simp [h, hsp, hsq]) hs'
        obtain ⟨ta, hta, htaEq⟩ := hnot_open_β sa hsa_fr hsa_not
        obtain ⟨tb, htb, htbEq⟩ := hnot_open_β sb hsb_fr hsb_not
        have hne_ab : ta ≠ tb := fun h ↦ (hsa_lt.trans hsb_gt).ne
          (geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext
            (htaEq.trans ((congrArg (fun x ↦ kleinVal (c x)) h).trans htbEq.symm)))))
        have hmiss_max : g (max sp sq) ∉ ({g sa, g sb} : Set ℂ) := by
          rintro (h | h) <;>
            have := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext h)) <;>
            linarith
        refine ⟨ta, tb, hta, htb, hne_ab, htaEq, htbEq, ?_⟩
        rcases max_choice sp sq with hm | hm
        · left; rwa [← hsp, ← hm]
        · right; rwa [← hsq, ← hm]
      · have hsa_ge : max sp sq ≤ sa := by
          by_contra hlt'; push Not at hlt'
          exact (hopen_in (max sp sq) ⟨hlt', hgt.trans hsb_gt⟩).2
            (hJ_eq ▸ Or.inr (hβ_eq ▸ ⟨max sp sq, ⟨min_le_max, le_rfl⟩, rfl⟩))
        have hsb_not : g sb ∉ openSegment ℝ p q := fun hs' ↦ by
          obtain ⟨s, hs, hEq⟩ := hβ_eq ▸ openSegment_subset_segment ℝ p q hs'
          have := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext hEq))
          linarith [hs.2, hsb_gt, hgt]
        have hsa_not : g sa ∉ openSegment ℝ p q := fun hs' ↦ by
          obtain ⟨s, hs, hEq⟩ := hβ_eq ▸ openSegment_subset_segment ℝ p q hs'
          have heq := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext hEq))
          have hmax_eq : s = max sp sq := le_antisymm hs.2 (heq ▸ hsa_ge)
          exact hnot_open_of_eq_ep (by
            rw [← heq, hmax_eq]
            rcases max_choice sp sq with h | h <;> simp [h, hsp, hsq]) hs'
        obtain ⟨ta, hta, htaEq⟩ := hnot_open_β sa hsa_fr hsa_not
        obtain ⟨tb, htb, htbEq⟩ := hnot_open_β sb hsb_fr hsb_not
        have hne_ab : ta ≠ tb := fun h ↦ (hsa_lt.trans hsb_gt).ne
          (geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext
            (htaEq.trans ((congrArg (fun x ↦ kleinVal (c x)) h).trans htbEq.symm)))))
        have hmiss_min : g (min sp sq) ∉ ({g sa, g sb} : Set ℂ) := by
          rintro (h | h) <;>
            have := geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext h)) <;>
            linarith
        refine ⟨ta, tb, hta, htb, hne_ab, htaEq, htbEq, ?_⟩
        rcases min_choice sp sq with hm | hm
        · left; rwa [← hsp, ← hm]
        · right; rwa [← hsq, ← hm]
    · have hdisj_L : Disjoint (γ • Set.range (geodesicLine h₀))
          (γ₀ • Set.range (geodesicLine h₀)) := by
        rw [Set.disjoint_left]; intro w hw1 hw2
        have h1 : γ₀⁻¹ • w ∈ Set.range (geodesicLine h₀) := by
          obtain ⟨x, hx, rfl⟩ := hw2; simpa using hx
        have h2 : γ₀⁻¹ • w ∈ (γ₀⁻¹ * γ) • Set.range (geodesicLine h₀) := by
          obtain ⟨x, hx, rfl⟩ := hw1; exact ⟨x, hx, by dsimp only; rw [mul_smul]⟩
        exact hsame (mem_zpowers_of_inter_axis hδ hsep ⟨γ₀⁻¹ • w, h1, h2⟩)
      have hnot_seg (s : ℝ) : g s ∉ segment ℝ p q := fun hs' ↦ by
        have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
          change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
            ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
          rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
          exact convex_openSegment _ _
        obtain ⟨w, hw, hwEq⟩ := hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩ hs'
        exact Set.disjoint_left.mp hdisj_L (hgs_L s)
          ((kleinHomeomorph.injective (Subtype.ext hwEq.symm)) ▸ hw)
      obtain ⟨ta, hta, htaEq⟩ := hnot_open_β sa hsa_fr
        (fun h ↦ hnot_seg sa (openSegment_subset_segment ℝ p q h))
      obtain ⟨tb, htb, htbEq⟩ := hnot_open_β sb hsb_fr
        (fun h ↦ hnot_seg sb (openSegment_subset_segment ℝ p q h))
      have hne_ab : ta ≠ tb := fun h ↦ (hsa_lt.trans hsb_gt).ne
        (geodesicLine_injective k (kleinHomeomorph.injective (Subtype.ext
          (htaEq.trans ((congrArg (fun x ↦ kleinVal (c x)) h).trans htbEq.symm)))))
      refine ⟨ta, tb, hta, htb, hne_ab, htaEq, htbEq, Or.inl ?_⟩
      rintro (h | h)
      · exact hnot_seg sa (h.symm ▸ left_mem_segment ℝ p q)
      · exact hnot_seg sb (h.symm ▸ left_mem_segment ℝ p q)
  set a' := min ta tb; set b' := max ta tb
  have hab' : a' < b' := lt_of_le_of_ne min_le_max
    (by rcases le_total ta tb with h | h <;> simp [a', b', h, hne_ab, hne_ab.symm])
  have hseg_eq' : segment ℝ (kleinVal (c a')) (kleinVal (c b')) = segment ℝ (g sa) (g sb) := by
    rcases le_total ta tb with h | h
    · rw [show a' = ta from min_eq_left h, show b' = tb from max_eq_right h, htaEq, htbEq]
    · rw [show a' = tb from min_eq_right h, show b' = ta from max_eq_left h, htaEq, htbEq,
        segment_symm]
  have hopen_eq' : openSegment ℝ (kleinVal (c a')) (kleinVal (c b')) =
      openSegment ℝ (g sa) (g sb) := by
    rcases le_total ta tb with h | h
    · rw [show a' = ta from min_eq_left h, show b' = tb from max_eq_right h, htaEq, htbEq]
    · rw [show a' = tb from min_eq_right h, show b' = ta from max_eq_left h, htaEq, htbEq,
        openSegment_symm]
  have hB' : IsWeakBigon h₀ τ₀ f 1 γ a' b' := by
    have ha'L : c a' ∈ γ • Set.range (geodesicLine h₀) := by
      obtain ⟨s, -, hsEq⟩ := hgs_seg ▸ hseg_eq' ▸ left_mem_segment ℝ _ _
      exact (kleinHomeomorph.injective (Subtype.ext hsEq.symm)) ▸ hgs_L s
    have hb'L : c b' ∈ γ • Set.range (geodesicLine h₀) := by
      obtain ⟨s, -, hsEq⟩ := hgs_seg ▸ hseg_eq' ▸ right_mem_segment ℝ _ _
      exact (kleinHomeomorph.injective (Subtype.ext hsEq.symm)) ▸ hgs_L s
    refine (isWeakBigon_def ..).mpr ⟨hab', by simpa using ha'L, by simpa using hb'L,
      fun t ht hseg ↦ ?_⟩
    simp only [one_smul] at hseg
    obtain ⟨u, hu, huEq⟩ :=
      segment_eq_image' ℝ (kleinVal (c a')) (kleinVal (c b')) ▸ hseg
    have ht_open :
        kleinVal (c t) ∈ openSegment ℝ (kleinVal (c a')) (kleinVal (c b')) :=
      openSegment_eq_image' ℝ (kleinVal (c a')) (kleinVal (c b')) ▸
        ⟨u, ⟨lt_of_le_of_ne hu.1 fun h0 ↦ ht.1.ne'
          (hc_inj (kleinHomeomorph.injective
            (Subtype.ext (by simpa [← h0, kleinVal_def] using huEq.symm)))),
        lt_of_le_of_ne hu.2 fun h1 ↦ ht.2.ne
          (hc_inj (kleinHomeomorph.injective
            (Subtype.ext (by simpa [h1, kleinVal_def] using huEq.symm))))⟩,
        huEq⟩
    obtain ⟨s, hs, hsEq⟩ := hgs_open ▸ hopen_eq' ▸ ht_open
    exact (hopen_in s hs).2 (hJ_eq ▸ Or.inl ⟨t,
      ⟨(le_min hta.1 htb.1).trans ht.1.le, ht.2.le.trans (max_le hta.2 htb.2)⟩, hsEq.symm⟩)
  have hD'_sub : bigonDisk h₀ τ₀ f (1 : Γ) a' b' ⊆ D := by
    have hJ'_sub : bigonBoundary h₀ τ₀ f (1 : Γ) a' b' ⊆ D := by
      rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab']
      refine union_subset ?_ (by simpa only [one_smul] using hseg_eq'.symm ▸ hseg_sub_D)
      rintro _ ⟨t, ht, rfl⟩
      exact TauCeti.subset_filledHull (show kleinVal (1 • c t) ∈ J from hJ_eq ▸ Or.inl ⟨t,
        ⟨(le_min hta.1 htb.1).trans ht.1, ht.2.trans (max_le hta.2 htb.2)⟩, by simp [c]⟩)
    have hsub1 : TauCeti.filledHull (bigonBoundary h₀ τ₀ f (1 : Γ) a' b') ⊆
        TauCeti.filledHull J :=
      TauCeti.filledHull_filledHull J ▸ TauCeti.filledHull_mono hJ'_sub
    exact hsub1
  have hJ'_jc := (bigon_jordan_and_compact hτ₀ f hB').1
  have hmiss_D' :
      c a ∉ bigonDiskH h₀ τ₀ f (1 : Γ) a' b' ∨ c b ∉ bigonDiskH h₀ τ₀ f (1 : Γ) a' b' := by
    rcases hmiss_ep with hmp | hmq
    · left
      refine not_mem_subDisk_of_mem_boundary hJ hJ'_jc hD'_sub
        (hJ_eq ▸ Or.inr (left_mem_segment ℝ p q)) ?_
      rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab']
      simp only [one_smul, mem_union, mem_image]
      rintro (⟨t, ht, hEq⟩ | hseg)
      · have hta_eq : t = a := hc_inj (kleinHomeomorph.injective (Subtype.ext hEq))
        have ha_eq : min ta tb = a := le_antisymm (hta_eq ▸ ht.1) (le_min hta.1 htb.1)
        rcases min_choice ta tb with h | h
        · exact hmp (Or.inl (by dsimp only [p]; rw [htaEq, ← h, ha_eq]))
        · exact hmp (Or.inr (by dsimp only [p]; rw [htbEq, ← h, ha_eq]; rfl))
      · have hseg' : p ∈ segment ℝ (g sa) (g sb) := hseg_eq' ▸ hseg
        obtain ⟨s, hs, hsEq⟩ := hgs_seg ▸ hseg'
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · exact hmp (Or.inl hsEq.symm)
        · rcases eq_or_lt_of_le hs.2 with rfl | h2
          · exact hmp (Or.inr hsEq.symm)
          · exact (hopen_in s ⟨h1, h2⟩).2 (hsEq ▸ hJ_eq ▸ Or.inr (left_mem_segment ℝ p q))
    · right
      refine not_mem_subDisk_of_mem_boundary hJ hJ'_jc hD'_sub
        (hJ_eq ▸ Or.inr (right_mem_segment ℝ p q)) ?_
      rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab']
      simp only [one_smul, mem_union, mem_image]
      rintro (⟨t, ht, hEq⟩ | hseg)
      · have htb_eq : t = b := hc_inj (kleinHomeomorph.injective (Subtype.ext hEq))
        have hb_eq : max ta tb = b := le_antisymm (max_le hta.2 htb.2) (htb_eq ▸ ht.2)
        rcases max_choice ta tb with h | h
        · exact hmq (Or.inl (by dsimp only [q]; rw [htaEq, ← h, hb_eq]))
        · exact hmq (Or.inr (by dsimp only [q]; rw [htbEq, ← h, hb_eq]; rfl))
      · have hseg' : q ∈ segment ℝ (g sa) (g sb) := hseg_eq' ▸ hseg
        obtain ⟨s, hs, hsEq⟩ := hgs_seg ▸ hseg'
        rcases eq_or_lt_of_le hs.1 with rfl | h1
        · exact hmq (Or.inl hsEq.symm)
        · rcases eq_or_lt_of_le hs.2 with rfl | h2
          · exact hmq (Or.inr hsEq.symm)
          · exact (hopen_in s ⟨h1, h2⟩).2 (hsEq ▸ hJ_eq ▸ Or.inr (right_mem_segment ℝ p q))
  have hss : bigonDiskH h₀ τ₀ f (1 : Γ) a' b' ∩ allCross ⊂ DH ∩ allCross := by
    refine ssubset_iff_subset_ne.mpr
      ⟨inter_subset_inter_left _ (fun w hw ↦ hD'_sub hw), fun hEq ↦ ?_⟩
    rcases hmiss_D' with hma | hmb
    · exact hma (hEq ▸ hp_cross).1
    · exact hmb (hEq ▸ hq_cross).1
  exact (Set.ncard_lt_ncard hss hfin_D).not_ge (hmin 1 γ a' b' hB')

private lemma minimal_no_line_open_and_halfPlane {Γ : Subgroup PSL(2, ℝ)}
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ} {f : ℍ ≃ₜ ℍ}
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    {γ₀ : Γ} {a b : ℝ} (hB : IsWeakBigon h₀ τ₀ f 1 γ₀ a b)
    (hno_line_int : ∀ (γ : Γ) (z : ℍ), z ∈ γ • Set.range (geodesicLine h₀) →
      kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b) :
    (∀ (γ : Γ) (t : ℝ), t ∈ Ioo a b →
      f (geodesicLine h₀ (t * τ₀)) ∉ γ • Set.range (geodesicLine h₀)) ∧
    ∃ flip : Bool,
      (∀ t ∈ Ioo a b, 0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b,
        0 ≤ (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b,
        0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  have hrange_c : Set.range c = C := by
    ext z; simp only [mem_range, C, mem_image]
    exact ⟨by rintro ⟨t, rfl⟩; exact ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩,
      by rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨s / τ₀, by simp [c, div_mul_cancel₀ _ hτ₀.ne']⟩⟩
  obtain ⟨hJ, -, -⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  have hopen1 : ∀ t ∈ Ioo a b,
      kleinVal (c t) ∉ segment ℝ (kleinVal (c a)) (kleinVal (c b)) := by
    simpa only [one_smul] using hopen
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a); set q := kleinVal (c b)
  have hD_eq : D = TauCeti.filledHull J := bigonDisk_def ..
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  have hno_line_open_α : ∀ (γ : Γ) (t : ℝ), t ∈ Ioo a b →
      c t ∉ γ • Set.range (geodesicLine h₀) := by
    intro γ t ht htL
    obtain ⟨r₀, hr₀, u, v, -, -, hcr_u, hcr_v, hloc⟩ :=
      hf_trans.local_segment γ (c t) (hc_mem t) htL
    set w := kleinVal (c t)
    have hseg_cl : IsClosed (segment ℝ p q) := by
      rw [← TauCeti.range_segmentPath]
      exact (isCompact_range (TauCeti.complexSegmentPath p q).continuous).isClosed
    have hdist_β : 0 < Metric.infDist w (segment ℝ p q) :=
      (hseg_cl.notMem_iff_infDist_pos ⟨p, left_mem_segment ℝ p q⟩).mp (hopen1 t ht)
    have hc_close : ∃ r₁ > 0, ∀ s : ℝ, s ∉ Ioo a b → r₁ ≤ dist w (kleinVal (c s)) := by
      have hc_emb : IsClosedEmbedding c :=
        f.isClosedEmbedding.comp ((isometry_geodesicLine h₀).isClosedEmbedding.comp
          (Homeomorph.mulRight₀ τ₀ hτ₀.ne').isClosedEmbedding)
      have hC_out_cl : IsClosed (c '' (Ioo a b)ᶜ) :=
        hc_emb.isClosedMap _ isOpen_Ioo.isClosed_compl
      have hnot_in : c t ∉ c '' (Ioo a b)ᶜ := fun ⟨s, hs, hEq⟩ ↦ hs (hc_inj hEq ▸ ht)
      have hopen_C : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
          (kleinHomeomorph '' (c '' (Ioo a b)ᶜ)ᶜ)) :=
        isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
          (kleinHomeomorph.isOpenMap _ hC_out_cl.isOpen_compl)
      obtain ⟨r₁, hr₁, hbr₁⟩ := Metric.isOpen_iff.mp hopen_C w
        ⟨kleinHomeomorph (c t), ⟨c t, hnot_in, rfl⟩, rfl⟩
      refine ⟨r₁, hr₁, fun s hs ↦ by_contra fun hlt ↦ ?_⟩
      push Not at hlt
      rcases hbr₁ (mem_ball.mpr (by rwa [dist_comm])) with ⟨_, ⟨x, hx, rfl⟩, hEq⟩
      exact hx ⟨s, hs, (kleinHomeomorph.injective (Subtype.ext hEq)).symm⟩
    obtain ⟨r₁, hr₁, hr₁_out⟩ := hc_close
    set r := min (min r₀ r₁) (Metric.infDist w (segment ℝ p q))
    have hr : 0 < r := lt_min (lt_min hr₀ hr₁) hdist_β
    have hloc_J : ball w r ∩ J = ball w r ∩ segment ℝ u v := by
      ext z; simp only [mem_inter_iff]
      have hzr₀ : z ∈ ball w r → z ∈ ball w r₀ := fun hz ↦
        ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz
      have hzr₁ : z ∈ ball w r → z ∈ ball w r₁ := fun hz ↦
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hz
      have hz_not_β : z ∈ ball w r → z ∉ segment ℝ p q := fun hzB hzS ↦ by
        have h1 := Metric.infDist_le_dist_of_mem (x := w) hzS
        have h2 : dist z w < Metric.infDist w (segment ℝ p q) :=
          lt_of_lt_of_le (mem_ball.mp hzB) (min_le_right _ _)
        rw [dist_comm] at h2; linarith
      constructor
      · rintro ⟨hzB, hzJ⟩
        rcases hJ_eq ▸ hzJ with ⟨s, -, rfl⟩ | hzS
        · exact ⟨hzB, ((Set.ext_iff.mp hloc _).mp ⟨hzr₀ hzB, ⟨c s, hc_mem s, rfl⟩⟩).2⟩
        · exact (hz_not_β hzB hzS).elim
      · rintro ⟨hzB, hzS⟩
        obtain ⟨x, hxC, rfl⟩ := ((Set.ext_iff.mp hloc z).mpr ⟨hzr₀ hzB, hzS⟩).2
        obtain ⟨s', rfl⟩ := hrange_c ▸ hxC
        have hs_in : s' ∈ Ioo a b := by
          by_contra hnot
          have h1 := hr₁_out s' hnot
          have h2 : dist (kleinVal (c s')) w < r₁ := mem_ball.mp (hzr₁ hzB)
          rw [dist_comm] at h2; linarith
        exact ⟨hzB, hJ_eq ▸ Or.inl ⟨s', ⟨hs_in.1.le, hs_in.2.le⟩, rfl⟩⟩
    have hw_open_uv : w ∈ openSegment ℝ u v := by
      have hw_seg : w ∈ segment ℝ u v :=
        ((Set.ext_iff.mp hloc_J w).mp
          ⟨mem_ball_self hr, hJ_eq ▸ Or.inl ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩⟩).2
      have hw0 : TauCeti.cross2
          (chordEnd ((γ : PSL(2, ℝ)) * h₀) - chordStart ((γ : PSL(2, ℝ)) * h₀))
          (w - chordStart ((γ : PSL(2, ℝ)) * h₀)) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero _ _).mp
          (by rw [← smul_geodesicLine_range]; exact htL)
      exact mem_openSegment_of_cross2_opp hw_seg hw0 hcr_u hcr_v
    have hL_open : kleinVal '' (γ • Set.range (geodesicLine h₀)) =
        openSegment ℝ (chordStart ((γ : PSL(2, ℝ)) * h₀))
          (chordEnd ((γ : PSL(2, ℝ)) * h₀)) := by
      rw [chordStart_def, chordEnd_def]
      change (fun x : ℍ ↦ (kleinHomeomorph x : ℂ)) ''
        ((γ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)) = _
      rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
    obtain ⟨w', hw'_seg, hw'_int⟩ :=
      exists_mem_filledHull_sdiff_of_transverse_segment hJ hr hloc_J
        hw_open_uv (hL_open ▸ ⟨c t, htL, rfl⟩) (cross2_nonzero_of_local_segment hcr_u hcr_v)
    obtain ⟨z', hz'L, rfl⟩ := hL_open.symm ▸ hw'_seg
    exact hno_line_int γ z' hz'L (hD_eq.symm ▸ hw'_int)
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  have hre_ne : ∀ t ∈ Ioo a b, (chordToVertical k₀ false (kleinVal (c t))).re ≠ 0 :=
    fun t ht h0 ↦ by
      rw [chordToVertical_re] at h0
      have hd : 0 < ‖chordEnd k₀ - chordStart k₀‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm)
      have hcr0 : TauCeti.cross2 (chordEnd k₀ - chordStart k₀)
          (kleinVal (c t) - chordStart k₀) = 0 := by simpa [inv_ne_zero hd.ne'] using h0
      exact hno_line_open_α γ₀ t ht
        (by change c t ∈ (γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)
            rw [smul_geodesicLine_range]
            exact (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ _).mpr hcr0)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  set flip : Bool := decide ((chordToVertical k₀ false (kleinVal (c ((a + b) / 2)))).re < 0)
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  have hT_open : ∀ t ∈ Ioo a b, 0 < (T (kleinVal (c t))).re := by
    have hcont_re : Continuous (fun t : ℝ ↦ (T (kleinVal (c t))).re) :=
      Complex.continuous_re.comp (T.continuous.comp
        (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont)))
    have hT_ne : ∀ t ∈ Ioo a b, (T (kleinVal (c t))).re ≠ 0 := fun t ht h0 ↦ by
      apply hre_ne t ht
      dsimp only [T] at h0
      rw [chordToVertical_re] at h0 ⊢
      cases hfl : flip
      · rw [hfl] at h0; simpa using h0
      · rw [hfl] at h0; simpa using h0
    have hmid_pos : 0 < (T (kleinVal (c ((a + b) / 2)))).re := by
      by_cases hlt : (chordToVertical k₀ false (kleinVal (c ((a + b) / 2)))).re < 0
      · have hf : flip = true := decide_eq_true hlt
        simp only [T, hf, chordToVertical_re, ↓reduceIte, neg_mul]
        simp only [chordToVertical_re, Bool.false_eq_true, ↓reduceIte] at hlt; linarith
      · have hf : flip = false := decide_eq_false hlt
        simp only [T, hf]; exact lt_of_le_of_ne (not_lt.mp hlt) (hre_ne _ hmid).symm
    intro t ht; by_contra hle; push Not at hle
    rcases le_total t ((a + b) / 2) with h1 | h1
    · obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc h1 hcont_re.continuousOn ⟨hle, hmid_pos.le⟩
      exact hT_ne s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmid.2⟩ hs0
    · obtain ⟨s, hs, hs0⟩ :=
        intermediate_value_Icc' h1 hcont_re.continuousOn ⟨hle, hmid_pos.le⟩
      exact hT_ne s ⟨hmid.1.trans_le hs.1, hs.2.trans_lt ht.2⟩ hs0
  have hT_line_zero : ∀ z ∈ γ₀ • Set.range (geodesicLine h₀), (T (kleinVal z)).re = 0 :=
    fun z hz ↦ by
      rw [chordToVertical_re]
      have hcr0 :
          TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (kleinVal z - chordStart k₀) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
          (by rw [← smul_geodesicLine_range]; exact hz)
      rw [hcr0, mul_zero]
  have hT_J_ge : ∀ w ∈ T '' J, 0 ≤ w.re := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hJ_eq ▸ hw with ⟨t, ht, rfl⟩ | hseg
    · rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact (hT_line_zero _ haL).ge
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact (hT_line_zero _ hbL).ge
        · exact (hT_open t ⟨h1, h2⟩).le
    · have h1 : T w ∈ segment ℝ (T p) (T q) :=
        chordToVertical_image_segment k₀ flip p q ▸ ⟨w, hseg, rfl⟩
      obtain ⟨s, -, hs⟩ := segment_eq_image ℝ (T p) (T q) ▸ h1
      rw [← hs]
      have hp0 : (T p).re = 0 := hT_line_zero _ haL
      have hq0 : (T q).re = 0 := hT_line_zero _ hbL
      simp [Complex.real_smul, hp0, hq0]
  have hT_D_ge : ∀ w ∈ D, 0 ≤ (T w).re := fun w hw ↦
    TauCeti.filledHull_subset_re_ge (hJ.isCompact.image T.continuous) hT_J_ge (T w)
      ((TauCeti.homeomorph_image_filledHull_of_jordanCurve T hJ) ▸ ⟨w, hD_eq ▸ hw, rfl⟩)
  have hT_int_pos : ∀ w ∈ D \ J, 0 < (T w).re := fun w hw ↦ by
    have hopen : IsOpen (T '' (D \ J)) :=
      T.isOpenMap _ (hD_eq ▸ hJ.isClosed.isOpen_filledHull_sdiff)
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp hopen (T w) ⟨w, hw, rfl⟩
    have hpt : T w - ((r / 2 : ℝ) : ℂ) ∈ T '' (D \ J) := hbr <| by
      rw [mem_ball, Complex.dist_eq,
        show T w - ((r / 2 : ℝ) : ℂ) - T w = -((r / 2 : ℝ) : ℂ) by ring,
        norm_neg, Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]; linarith
    obtain ⟨u, hu, huEq⟩ := hpt
    have hge := hT_D_ge u hu.1
    have hre : (T u).re = (T w).re - r / 2 := by rw [huEq]; simp
    linarith
  exact ⟨hno_line_open_α, flip, hT_open, hT_D_ge, hT_int_pos⟩

private lemma minimal_no_curve_int {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {f : ℍ ≃ₜ ℍ} (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    {γ₀ : Γ} {a b : ℝ} {flip : Bool} (hB : IsWeakBigon h₀ τ₀ f 1 γ₀ a b)
    (hT_open : ∀ t ∈ Ioo a b, 0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
      (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re)
    (hT_int_pos : ∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b,
      0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re)
    (hmin : ∀ (δ₁ δ₂ : Γ) (a' b' : ℝ), IsWeakBigon h₀ τ₀ f δ₁ δ₂ a' b' →
      (bigonDiskH h₀ τ₀ f (1 : Γ) a b ∩ {z : ℍ | ∃ η₁ η₂ : Γ,
        z ∈ η₁ • (f '' Set.range (geodesicLine h₀)) ∧
        z ∈ η₂ • Set.range (geodesicLine h₀)}).ncard ≤
      (bigonDiskH h₀ τ₀ f δ₁ a' b' ∩ {z : ℍ | ∃ η₁ η₂ : Γ,
        z ∈ η₁ • (f '' Set.range (geodesicLine h₀)) ∧
        z ∈ η₂ • Set.range (geodesicLine h₀)}).ncard) :
    ∀ (γ : Γ) (z : ℍ), z ∈ γ • (f '' Set.range (geodesicLine h₀)) →
      kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  have hc_cont : Continuous c :=
    f.continuous.comp ((isometry_geodesicLine h₀).continuous.comp
      (continuous_id.mul continuous_const))
  have hc_inj : Injective c := fun s t hst ↦
    mul_right_cancel₀ hτ₀.ne' (geodesicLine_injective h₀ (f.injective hst))
  have hc_mem (t : ℝ) : c t ∈ C := ⟨geodesicLine h₀ (t * τ₀), ⟨t * τ₀, rfl⟩, rfl⟩
  set allCross : Set ℍ :=
    {z : ℍ | ∃ η₁ η₂ : Γ, z ∈ η₁ • C ∧ z ∈ η₂ • Set.range (geodesicLine h₀)}
  obtain ⟨hJ, hD_ball, hH_cpt⟩ := bigon_jordan_and_compact hτ₀ f hB
  rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, hopen⟩
  rw [one_smul] at haL hbL
  set J := bigonBoundary h₀ τ₀ f (1 : Γ) a b
  set D := bigonDisk h₀ τ₀ f (1 : Γ) a b
  set DH := bigonDiskH h₀ τ₀ f (1 : Γ) a b
  set p := kleinVal (c a); set q := kleinVal (c b)
  set k₀ : PSL(2, ℝ) := (γ₀ : PSL(2, ℝ)) * h₀
  set T : ℂ ≃ₜ ℂ := chordToVertical k₀ flip
  have hpq : p ≠ q := fun h ↦ hab.ne (hc_inj (kleinHomeomorph.injective (Subtype.ext h)))
  have hD_eq : D = TauCeti.filledHull J := bigonDisk_def ..
  have hJ_eq : J = ((fun t ↦ kleinVal (c t)) '' Icc a b) ∪ segment ℝ p q := by
    dsimp only [J]
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab]; simp [p, q, c]
  have hT_line_zero : ∀ z ∈ γ₀ • Set.range (geodesicLine h₀), (T (kleinVal z)).re = 0 :=
    fun z hz ↦ by
      rw [chordToVertical_re]
      have hcr0 :
          TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (kleinVal z - chordStart k₀) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k₀ z).mp
          (by rw [← smul_geodesicLine_range]; exact hz)
      rw [hcr0, mul_zero]
  have hp_cross : c a ∈ DH ∩ allCross :=
    ⟨TauCeti.subset_filledHull (show p ∈ J from hJ_eq ▸ Or.inr (left_mem_segment ℝ p q)),
      1, γ₀, by simpa using hc_mem a, haL⟩
  have hfin_D : (DH ∩ allCross).Finite :=
    finite_allCrossings_compact hτ₀ hg₀ f hf_eq hf_trans.finite_orbits hH_cpt
  intro γ z hzC hzInt
  obtain ⟨_, ⟨_, ⟨s₀, rfl⟩, rfl⟩, rfl⟩ := hzC
  set t₀ := s₀ / τ₀
  set g : ℝ → ℂ := fun t ↦ kleinVal (γ • c t)
  have hg_eq (t : ℝ) :
      g t = kleinVal (f (geodesicLine ((γ : PSL(2, ℝ)) * h₀) (t * τ₀))) := by
    dsimp only [g, c]; rw [← hf_eq, Subgroup.smul_def, smul_geodesicLine]
  have hg_cont : Continuous g := continuous_subtype_val.comp
    (kleinHomeomorph.continuous.comp ((continuous_const_smul γ).comp hc_cont))
  have hlim_g := tendsto_kleinVal_param (h₀ := (γ : PSL(2, ℝ)) * h₀) hτ₀
    (exists_bound_dist_of_equivariant_cocompact Γ f hf_eq)
  have hD_not_sp : ∀ w : ℂ, ‖w‖ = 1 → w ∉ D := fun w hw hwD ↦ by
    have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hD_ball hwD); linarith
  obtain ⟨tL, htL_out, htL_lt⟩ :=
    ((hlim_g.2.congr fun t ↦ (hg_eq t).symm).eventually
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.mem_nhds
        (hD_not_sp (chordStart ((γ : PSL(2, ℝ)) * h₀)) (by
          rw [chordStart_def]; exact mem_sphere_zero_iff_norm.mp (cayleyBoundary _).2)))).and
      (eventually_lt_atBot t₀) |>.exists
  obtain ⟨tR, htR_out, htR_gt⟩ :=
    ((hlim_g.1.congr fun t ↦ (hg_eq t).symm).eventually
      (hJ.isClosed.isClosed_filledHull.isOpen_compl.mem_nhds
        (hD_not_sp (chordEnd ((γ : PSL(2, ℝ)) * h₀)) (by
          rw [chordEnd_def]; exact mem_sphere_zero_iff_norm.mp (cayleyBoundary _).2)))).and
      (eventually_gt_atTop t₀) |>.exists
  have hgt₀ : g t₀ ∈ D \ J := by simpa [g, c, t₀, div_mul_cancel₀ _ hτ₀.ne'] using hzInt
  obtain ⟨ta, tb, -, hta_lt, htb_gt, -, hopen_in, hta_fr, htb_fr⟩ :=
    exists_exit_interval hg_cont hJ.isClosed.isOpen_filledHull_sdiff htL_lt htR_gt
      hgt₀ (fun h ↦ htL_out h.1) (fun h ↦ htR_out h.1)
  rw [hJ.frontier_filledHull_sdiff] at hta_fr htb_fr
  have hnot_α : g ta ∉ ((fun t ↦ kleinVal (c t)) '' Icc a b) ∧
      g tb ∉ ((fun t ↦ kleinVal (c t)) '' Icc a b) := by
    by_cases hmem : γ ∈ Subgroup.zpowers g₀
    · obtain ⟨m, rfl⟩ := hmem
      have hgm (t : ℝ) : g t = kleinVal (c (t + m)) := by
        dsimp only [g, c]; rw [add_mul, ← zpow_smul_geodesicLine hg₀ m (t * τ₀), hf_eq]
      have hcont_re : Continuous (fun t : ℝ ↦ (T (kleinVal (c t))).re) :=
        Complex.continuous_re.comp (T.continuous.comp
          (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hc_cont)))
      constructor
      · rintro ⟨s, hs, hsEq⟩
        have hsm : ta + m = s := hc_inj (kleinHomeomorph.injective
          (Subtype.ext ((hgm ta).symm.trans hsEq.symm)))
        rcases lt_or_eq_of_le hs.2 with hlt_b | hs_b
        · set t' := min tb (b - m)
          have ht'_gt : ta < t' := lt_min (hta_lt.trans htb_gt) (by linarith)
          have hmid' : (ta + t') / 2 ∈ Ioo ta tb :=
            ⟨by linarith, (by linarith : (ta + t') / 2 < t').trans_le (min_le_left _ _)⟩
          have hmid_Icc : (ta + t') / 2 + m ∈ Icc a b :=
            ⟨by linarith [hs.1], by linarith [min_le_right tb (b - m)]⟩
          exact (hopen_in _ hmid').2 (hJ_eq ▸ Or.inl ⟨_, hmid_Icc, (hgm _).symm⟩)
        · obtain ⟨η₀, hη₀, hinj⟩ := local_re_injOn_of_transverse hτ₀ f hf_trans 1 γ₀ flip
            (by simpa using hbL)
          set η := min (min η₀ ((b - a) / 2)) ((tb - ta) / 2)
          have hη : 0 < η := lt_min (lt_min hη₀ (half_pos (sub_pos.mpr hab)))
            (half_pos (sub_pos.mpr (hta_lt.trans htb_gt)))
          have hinj' :
              Set.InjOn (fun t : ℝ ↦ (T (kleinVal (c t))).re) (Icc (b - η) (b + η)) :=
            fun x hx y hy hxy ↦ by
              have hη_le : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
              exact hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩
                ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by simpa only [one_smul] using hxy)
          have hη_ba : η ≤ (b - a) / 2 := (min_le_left _ _).trans (min_le_right _ _)
          have hL_pos : 0 < (T (kleinVal (c (b - η)))).re := hT_open (b - η)
            ⟨by linarith, by linarith⟩
          have hR_pos : 0 < (T (kleinVal (c (b + η)))).re := by
            have h1 : ta + η ∈ Ioo ta tb := ⟨by linarith,
              by linarith [min_le_right (min η₀ ((b - a) / 2)) ((tb - ta) / 2)]⟩
            have h2 := hT_int_pos (g (ta + η)) (hopen_in _ h1)
            rw [hgm, show ta + η + m = b + η by linarith [hsm, hs_b]] at h2; exact h2
          exact not_both_pos_of_injOn_Icc hη hcont_re hinj'
            (hT_line_zero _ hbL) hL_pos hR_pos
      · rintro ⟨s, hs, hsEq⟩
        have hsm : tb + m = s := hc_inj (kleinHomeomorph.injective
          (Subtype.ext ((hgm tb).symm.trans hsEq.symm)))
        rcases lt_or_eq_of_le hs.1 with hgt_a | hs_a
        · set t' := max ta (a - m)
          have ht'_lt : t' < tb := max_lt (hta_lt.trans htb_gt) (by linarith [hsm, hgt_a])
          have hmid' : (t' + tb) / 2 ∈ Ioo ta tb :=
            ⟨(le_max_left ta (a - m)).trans_lt (by linarith), by linarith⟩
          have hmid_Icc : (t' + tb) / 2 + m ∈ Icc a b :=
            ⟨by linarith [le_max_right ta (a - m)], by linarith [hs.2, hsm]⟩
          exact (hopen_in _ hmid').2 (hJ_eq ▸ Or.inl ⟨_, hmid_Icc, (hgm _).symm⟩)
        · obtain ⟨η₀, hη₀, hinj⟩ := local_re_injOn_of_transverse hτ₀ f hf_trans 1 γ₀ flip
            (by simpa using haL)
          set η := min (min η₀ ((b - a) / 2)) ((tb - ta) / 2)
          have hη : 0 < η := lt_min (lt_min hη₀ (half_pos (sub_pos.mpr hab)))
            (half_pos (sub_pos.mpr (hta_lt.trans htb_gt)))
          have hinj' :
              Set.InjOn (fun t : ℝ ↦ (T (kleinVal (c t))).re) (Icc (a - η) (a + η)) :=
            fun x hx y hy hxy ↦ by
              have hη_le : η ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
              exact hinj ⟨by linarith [hx.1], by linarith [hx.2]⟩
                ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by simpa only [one_smul] using hxy)
          have hη_ba : η ≤ (b - a) / 2 := (min_le_left _ _).trans (min_le_right _ _)
          have hR_pos : 0 < (T (kleinVal (c (a + η)))).re := hT_open (a + η)
            ⟨by linarith, by linarith⟩
          have hL_pos : 0 < (T (kleinVal (c (a - η)))).re := by
            have hη_le' : η ≤ (tb - ta) / 2 :=
              min_le_right (min η₀ ((b - a) / 2)) ((tb - ta) / 2)
            have h1 : tb - η ∈ Ioo ta tb := ⟨by linarith, by linarith⟩
            have h2 := hT_int_pos (g (tb - η)) (hopen_in _ h1)
            rw [hgm, show tb - η + m = a - η by linarith [hsm, hs_a]] at h2; exact h2
          exact not_both_pos_of_injOn_Icc hη hcont_re hinj'
            (hT_line_zero _ haL) hL_pos hR_pos
    · have hdisjC := hf_trans.disjoint_coset γ hmem
      constructor
      · rintro ⟨s, -, hsEq⟩
        have hEqH : c s = γ • c ta := kleinHomeomorph.injective (Subtype.ext hsEq)
        exact Set.disjoint_left.mp hdisjC ⟨c ta, hc_mem ta, rfl⟩
          (by change γ • c ta ∈ C; rw [← hEqH]; exact hc_mem s)
      · rintro ⟨s, -, hsEq⟩
        have hEqH : c s = γ • c tb := kleinHomeomorph.injective (Subtype.ext hsEq)
        exact Set.disjoint_left.mp hdisjC ⟨c tb, hc_mem tb, rfl⟩
          (by change γ • c tb ∈ C; rw [← hEqH]; exact hc_mem s)
  have hta_seg : g ta ∈ segment ℝ p q := (hJ_eq ▸ hta_fr).resolve_left hnot_α.1
  have htb_seg : g tb ∈ segment ℝ p q := (hJ_eq ▸ htb_fr).resolve_left hnot_α.2
  have hβ_L : segment ℝ p q ⊆ kleinVal '' (γ₀ • Set.range (geodesicLine h₀)) := by
    have hconv : Convex ℝ (kleinVal '' (γ₀ • Set.range (geodesicLine h₀))) := by
      change Convex ℝ ((fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
        ((γ₀ : PSL(2, ℝ)) • Set.range (geodesicLine h₀)))
      rw [smul_geodesicLine_range, image_kleinHomeomorph_range_geodesicLine]
      exact convex_openSegment _ _
    exact hconv.segment_subset ⟨c a, haL, rfl⟩ ⟨c b, hbL, rfl⟩
  have hB' : IsWeakBigon h₀ τ₀ f γ γ₀ ta tb := by
    refine (isWeakBigon_def ..).mpr ⟨hta_lt.trans htb_gt, ?_, ?_, fun t ht hseg ↦ ?_⟩
    · obtain ⟨w, hw, hwEq⟩ := hβ_L hta_seg
      exact (kleinHomeomorph.injective (Subtype.ext hwEq)) ▸ hw
    · obtain ⟨w, hw, hwEq⟩ := hβ_L htb_seg
      exact (kleinHomeomorph.injective (Subtype.ext hwEq)) ▸ hw
    · exact (hopen_in t ht).2 (hJ_eq ▸ Or.inr
        ((convex_segment p q).segment_subset hta_seg htb_seg hseg))
  have hD'_sub : bigonDisk h₀ τ₀ f γ ta tb ⊆ D := by
    have hJ'_sub : bigonBoundary h₀ τ₀ f γ ta tb ⊆ D := by
      rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f γ (hta_lt.trans htb_gt)]
      refine union_subset ?_ (((convex_segment p q).segment_subset hta_seg htb_seg).trans
        (fun w hw ↦ TauCeti.subset_filledHull (show w ∈ J from hJ_eq ▸ Or.inr hw)))
      rintro _ ⟨t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact TauCeti.subset_filledHull hta_fr
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact TauCeti.subset_filledHull htb_fr
        · exact (hopen_in t ⟨h1, h2⟩).1
    have hsub1 : TauCeti.filledHull (bigonBoundary h₀ τ₀ f γ ta tb) ⊆ TauCeti.filledHull J :=
      TauCeti.filledHull_filledHull J ▸ TauCeti.filledHull_mono hJ'_sub
    exact hsub1
  have hmiss_p : c a ∉ bigonDiskH h₀ τ₀ f γ ta tb := by
    refine not_mem_subDisk_of_mem_boundary hJ (bigon_jordan_and_compact hτ₀ f hB').1 hD'_sub
      (hJ_eq ▸ Or.inr (left_mem_segment ℝ p q)) ?_
    rw [bigonBoundary_def, bigonArcPath_range h₀ τ₀ f γ (hta_lt.trans htb_gt)]
    rintro (⟨t, ht, hEq⟩ | hseg)
    · rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact hnot_α.1 ⟨a, left_mem_Icc.mpr hab.le, hEq.symm⟩
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact hnot_α.2 ⟨a, left_mem_Icc.mpr hab.le, hEq.symm⟩
        · exact (hopen_in t ⟨h1, h2⟩).2 (by
            rw [show g t = p from hEq, hJ_eq]
            exact Or.inr (left_mem_segment ℝ p q))
    · obtain ⟨u, hu, huEq⟩ := segment_eq_image' ℝ (g ta) (g tb) ▸ hseg
      obtain ⟨va, hva, hvaEq⟩ := segment_eq_image' ℝ p q ▸ hta_seg
      obtain ⟨vb, hvb, hvbEq⟩ := segment_eq_image' ℝ p q ▸ htb_seg
      dsimp only at huEq hvaEq hvbEq
      have hva_pos : 0 < va := lt_of_le_of_ne hva.1 fun h0 ↦
        hnot_α.1 ⟨a, left_mem_Icc.mpr hab.le, by simpa [← h0] using hvaEq⟩
      have hvb_pos : 0 < vb := lt_of_le_of_ne hvb.1 fun h0 ↦
        hnot_α.2 ⟨a, left_mem_Icc.mpr hab.le, by simpa [← h0] using hvbEq⟩
      have hcomb : ((1 - u) * va + u * vb) • (q - p) = 0 := by
        have h1 : (p + va • (q - p)) +
            u • ((p + vb • (q - p)) - (p + va • (q - p))) = p := by
          rw [hvaEq, hvbEq]; exact huEq
        simp only [Complex.real_smul] at h1 ⊢; push_cast; linear_combination h1
      have hzero := (smul_eq_zero.mp hcomb).resolve_right (sub_ne_zero.mpr hpq.symm)
      have hpos : 0 < (1 - u) * va + u * vb := by
        rcases eq_or_lt_of_le hu.1 with rfl | hu0
        · linarith
        · nlinarith [hu.2]
      linarith
  have hss : bigonDiskH h₀ τ₀ f γ ta tb ∩ allCross ⊂ DH ∩ allCross :=
    ssubset_iff_subset_ne.mpr
      ⟨inter_subset_inter_left _ (fun w hw ↦ hD'_sub hw),
       fun hEq ↦ hmiss_p (hEq ▸ hp_cross).1⟩
  exact (Set.ncard_lt_ncard hss hfin_D).not_ge (hmin γ γ₀ ta tb hB')

/-- **Minimal Bigon Theorem**: given a transverse periodic curve `f '' L₀` with at least one
crossing with `⋃ γ : Γ, γ • L₀`, there exists a weak bigon `(1, γ₀, a, b)` and orientation
`flip : Bool` whose open interior `D \ J` meets neither any `γ • L₀` nor any `γ • (f '' L₀)`,
whose open curve arc meets no `γ • L₀`, and which lies in `{T.re ≥ 0}` with interior in
`{T.re > 0}`. -/
theorem exists_minimal_bigon {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] [CompactSpace (MulAction.orbitRel.Quotient Γ ℍ)]
    {h₀ : PSL(2, ℝ)} {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {g₀ : Γ}
    (hg₀ : (g₀ : PSL(2, ℝ)) = h₀ * ↑(dilation τ₀) * h₀⁻¹)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ γ : Γ, γ ∉ Subgroup.zpowers g₀ →
      ∀ x ∈ Set.range (geodesicLine h₀),
        ∀ y ∈ γ • Set.range (geodesicLine h₀), δ ≤ dist x y)
    (f : ℍ ≃ₜ ℍ) (hf_eq : ∀ (γ : Γ) (z : ℍ), f (γ • z) = γ • f z)
    (hf_trans : IsTransversePeriodicCurve Γ g₀ h₀ (f '' Set.range (geodesicLine h₀)))
    (hne : (curveCrossings Γ h₀ (f '' Set.range (geodesicLine h₀))).Nonempty) :
    ∃ (γ₀ : Γ) (a b : ℝ) (flip : Bool),
      IsWeakBigon h₀ τ₀ f (1 : Γ) γ₀ a b ∧
      (∀ (γ : Γ) (z : ℍ), z ∈ γ • Set.range (geodesicLine h₀) →
        kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b) ∧
      (∀ (γ : Γ) (t : ℝ), t ∈ Ioo a b →
        f (geodesicLine h₀ (t * τ₀)) ∉ γ • Set.range (geodesicLine h₀)) ∧
      (∀ t ∈ Ioo a b, 0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip
        (kleinVal (f (geodesicLine h₀ (t * τ₀))))).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b,
        0 ≤ (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) ∧
      (∀ w ∈ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b,
        0 < (chordToVertical ((γ₀ : PSL(2, ℝ)) * h₀) flip w).re) ∧
      (∀ (γ : Γ) (z : ℍ), z ∈ γ • (f '' Set.range (geodesicLine h₀)) →
        kleinVal z ∉ bigonDisk h₀ τ₀ f (1 : Γ) a b \ bigonBoundary h₀ τ₀ f (1 : Γ) a b) := by
  classical
  set C := f '' Set.range (geodesicLine h₀)
  set c : ℝ → ℍ := fun t ↦ f (geodesicLine h₀ (t * τ₀))
  set allCross : Set ℍ :=
    {z : ℍ | ∃ η₁ η₂ : Γ, z ∈ η₁ • C ∧ z ∈ η₂ • Set.range (geodesicLine h₀)}
  let bigonMeas (γ₁ : Γ) (a b : ℝ) : ℕ := (bigonDiskH h₀ τ₀ f γ₁ a b ∩ allCross).ncard
  have hex_nat : ∃ n : ℕ, ∃ (γ₁ γ₂ : Γ) (a b : ℝ),
      IsWeakBigon h₀ τ₀ f γ₁ γ₂ a b ∧ bigonMeas γ₁ a b = n := by
    obtain ⟨γ₀, a, b, hB⟩ := exists_bigon_of_crossing hτ₀ hg₀ hδ hsep f hf_eq hf_trans hne
    exact ⟨bigonMeas 1 a b, 1, γ₀, a, b, hB, rfl⟩
  obtain ⟨γ₁, γ₂, a, b, hB, hmeas_eq⟩ := Nat.find_spec hex_nat
  have hmin : ∀ (δ₁ δ₂ : Γ) (a' b' : ℝ), IsWeakBigon h₀ τ₀ f δ₁ δ₂ a' b' →
      bigonMeas γ₁ a b ≤ bigonMeas δ₁ a' b' := fun δ₁ δ₂ a' b' hB' ↦
    hmeas_eq.symm ▸ Nat.find_min' hex_nat ⟨δ₁, δ₂, a', b', hB', rfl⟩
  set γ₀ : Γ := γ₁⁻¹ * γ₂
  have hB0 : IsWeakBigon h₀ τ₀ f 1 γ₀ a b := by
    rcases (isWeakBigon_def ..).mp hB with ⟨hab, haL, hbL, hopen⟩
    refine (isWeakBigon_def ..).mpr ⟨hab, ?_, ?_, ?_⟩
    · rw [one_smul]; obtain ⟨w, hw, hwEq⟩ := haL
      dsimp only at hwEq
      exact ⟨w, hw, by dsimp only [γ₀]; rw [mul_smul, hwEq, inv_smul_smul]⟩
    · rw [one_smul]; obtain ⟨w, hw, hwEq⟩ := hbL
      dsimp only at hwEq
      exact ⟨w, hw, by dsimp only [γ₀]; rw [mul_smul, hwEq, inv_smul_smul]⟩
    · intro t ht hseg
      have hseg' : segment ℝ (kleinVal (c a)) (kleinVal (c b)) =
          kleinVal '' geodesicSegment (c a) (c b) :=
        (image_kleinHomeomorph_geodesicSegment _ _).symm
      simp only [one_smul] at hseg
      rw [show segment ℝ (kleinVal (f (geodesicLine h₀ (a * τ₀))))
          (kleinVal (f (geodesicLine h₀ (b * τ₀)))) =
          kleinVal '' geodesicSegment (c a) (c b) from hseg'] at hseg
      obtain ⟨w, hw, hwEq⟩ := hseg
      have hw_eq : w = c t := kleinHomeomorph.injective (Subtype.ext hwEq)
      have hsm : γ₁ • c t ∈ γ₁ • geodesicSegment (c a) (c b) := ⟨c t, hw_eq ▸ hw, rfl⟩
      rw [Subgroup.smul_def, smul_geodesicSegment] at hsm
      exact hopen t ht (image_kleinHomeomorph_geodesicSegment (γ₁ • c a) (γ₁ • c b) ▸
        ⟨γ₁ • c t, hsm, rfl⟩)
  have hmeas_eq0 : bigonMeas 1 a b = bigonMeas γ₁ a b := by
    obtain ⟨hJ0, -, -⟩ := bigon_jordan_and_compact hτ₀ f hB0
    have hJ0_ball : bigonBoundary h₀ τ₀ f (1 : Γ) a b ⊆ ball (0 : ℂ) 1 := by
      rw [bigonBoundary_def]
      refine union_subset (by rintro _ ⟨s, rfl⟩; exact (kleinHomeomorph _).2)
        ((convex_ball (0 : ℂ) 1).segment_subset (kleinHomeomorph _).2 (kleinHomeomorph _).2)
    have hsm := klein_smul_filledHull (γ₁ : PSL(2, ℝ)) hJ0 hJ0_ball
    have hJ'_eq : ((fun z : ℍ ↦ kleinVal ((γ₁ : PSL(2, ℝ)) • z)) ''
        (kleinHomeomorph.symm '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
          bigonBoundary h₀ τ₀ f (1 : Γ) a b))) = bigonBoundary h₀ τ₀ f γ₁ a b := by
      have hab0 : a < b := ((isWeakBigon_def ..).mp hB0).1
      rw [bigonBoundary_def, bigonBoundary_def, bigonArcPath_range h₀ τ₀ f (1 : Γ) hab0,
        bigonArcPath_range h₀ τ₀ f γ₁ hab0]
      have hseg1 : segment ℝ (kleinVal (γ₁ • c a)) (kleinVal (γ₁ • c b)) =
          kleinVal '' (γ₁ • geodesicSegment (c a) (c b)) := by
        have h1 := image_kleinHomeomorph_geodesicSegment (γ₁ • c a) (γ₁ • c b)
        change _ = (fun w : ℍ ↦ (kleinHomeomorph w : ℂ)) ''
          ((γ₁ : PSL(2, ℝ)) • geodesicSegment (c a) (c b))
        rw [smul_geodesicSegment]; exact h1.symm
      have hseg0 : segment ℝ (kleinVal (c a)) (kleinVal (c b)) =
          kleinVal '' geodesicSegment (c a) (c b) :=
        (image_kleinHomeomorph_geodesicSegment _ _).symm
      ext w; simp only [mem_image, mem_preimage, mem_union, one_smul]
      constructor
      · rintro ⟨z, ⟨u, hu, rfl⟩, rfl⟩
        rcases hu with ⟨t, ht, htEq⟩ | hseg
        · have hz_eq : kleinHomeomorph.symm u = c t := kleinHomeomorph.injective
            (by rw [kleinHomeomorph.apply_symm_apply]; exact Subtype.ext htEq.symm)
          exact Or.inl ⟨t, ht, by rw [hz_eq]; rfl⟩
        · obtain ⟨x, hx, hxEq⟩ := hseg0 ▸ hseg
          have hz_eq : kleinHomeomorph.symm u = x := kleinHomeomorph.injective
            (by rw [kleinHomeomorph.apply_symm_apply]; exact Subtype.ext hxEq.symm)
          exact Or.inr (hseg1 ▸ ⟨γ₁ • x, ⟨x, hx, rfl⟩, by rw [hz_eq]; rfl⟩)
      · rintro (⟨t, ht, rfl⟩ | hseg)
        · exact ⟨c t, ⟨kleinHomeomorph (c t), Or.inl ⟨t, ht, rfl⟩,
            kleinHomeomorph.symm_apply_apply _⟩, rfl⟩
        · obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hseg1 ▸ hseg
          exact ⟨x, ⟨kleinHomeomorph x, Or.inr (hseg0 ▸ ⟨x, hx, rfl⟩),
            kleinHomeomorph.symm_apply_apply _⟩, rfl⟩
    have hsm_mem (z : ℍ) :
        z ∈ bigonDiskH h₀ τ₀ f (1 : Γ) a b ↔ γ₁ • z ∈ bigonDiskH h₀ τ₀ f γ₁ a b := by
      simpa [mem_bigonDiskH, bigonDisk_def, hJ'_eq, Subgroup.smul_def] using hsm.2.1 z
    have hall_inv (z : ℍ) : z ∈ allCross ↔ γ₁ • z ∈ allCross := by
      constructor
      · rintro ⟨δ₁, δ₂, ⟨x, hx, rfl⟩, ⟨y, hy, hyEq⟩⟩
        dsimp only at hyEq
        exact ⟨γ₁ * δ₁, γ₁ * δ₂, ⟨x, hx, by dsimp only; rw [mul_smul]⟩,
          ⟨y, hy, by dsimp only; rw [mul_smul, hyEq]⟩⟩
      · rintro ⟨δ₁, δ₂, ⟨x, hx, hxEq⟩, ⟨y, hy, hyEq⟩⟩
        dsimp only at hxEq hyEq
        refine ⟨γ₁⁻¹ * δ₁, γ₁⁻¹ * δ₂, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
        · dsimp only; rw [mul_smul, hxEq, inv_smul_smul]
        · dsimp only; rw [mul_smul, hyEq, inv_smul_smul]
    have him : (fun z : ℍ ↦ γ₁ • z) '' (bigonDiskH h₀ τ₀ f (1 : Γ) a b ∩ allCross) =
        bigonDiskH h₀ τ₀ f γ₁ a b ∩ allCross := by
      ext z; simp only [mem_image, mem_inter_iff]
      exact ⟨by rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩; exact ⟨(hsm_mem x).mp hx1, (hall_inv x).mp hx2⟩,
        fun ⟨hz1, hz2⟩ ↦ ⟨γ₁⁻¹ • z, ⟨(hsm_mem _).mpr (by simpa using hz1),
          (hall_inv _).mpr (by simpa using hz2)⟩, smul_inv_smul _ _⟩⟩
    dsimp only [bigonMeas]
    rw [← him, Set.ncard_image_of_injective _ (MulAction.injective γ₁)]
  have hmin0 : ∀ (δ₁ δ₂ : Γ) (a' b' : ℝ), IsWeakBigon h₀ τ₀ f δ₁ δ₂ a' b' →
      bigonMeas 1 a b ≤ bigonMeas δ₁ a' b' := fun δ₁ δ₂ a' b' hB' ↦
    hmeas_eq0.symm ▸ hmin δ₁ δ₂ a' b' hB'
  have hno_line_int := minimal_no_line_int hτ₀ hg₀ hδ hsep hf_eq hf_trans hB0 hmin0
  obtain ⟨hno_line_open_α, flip, hT_open, hT_D_ge, hT_int_pos⟩ :=
    minimal_no_line_open_and_halfPlane hτ₀ hf_trans hB0 hno_line_int
  have hno_curve_int :=
    minimal_no_curve_int hτ₀ hg₀ hf_eq hf_trans hB0 hT_open hT_int_pos hmin0
  exact ⟨γ₀, a, b, flip, hB0, hno_line_int, hno_line_open_α, hT_open, hT_D_ge,
    hT_int_pos, hno_curve_int⟩

end TauCeti.UpperHalfPlane

end
