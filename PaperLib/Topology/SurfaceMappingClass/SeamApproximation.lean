module

public import PaperLib.Topology.SurfaceMappingClass.SeamCollar

import PaperLib.Topology.SurfaceMappingClass.KleinBigon
import PaperLib.Topology.SurfaceMappingClass.PlanarBigon
import PaperLib.Topology.SurfaceMappingClass.PlanarSchoenflies
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Step A: Disk-Bicollar Polygonal Approximation of Orthogeodesic Seams

This module proves **Step A** of the orthogeodesic seam straightening pipeline:
- `TauCeti.UpperHalfPlane.exists_equivariant_isotopy_transverse_seam`: given a `G`-equivariant
  homeomorphism `f : ℍ ≃ₜ ℍ` fixing `(interior P_ext)ᶜ ∪ M` and thin collars around the outer
  stubs of an extended orthogeodesic seam `m̂`, constructs a `G`-equivariant ambient isotopy
  supported in the `G`-orbit of a thin compact Fermi bicollar around `f '' m_mid` such that
  `f.trans Φ.finalHomeomorph` satisfies `IsTransverseSeamMap`.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

open Matrix.SpecialLinearGroup (dilation rotation)

section SeamPolygonalization

private lemma cross2_sub_chord_eq {e₀ e₁ p q : ℂ} (hp : p ∈ openSegment ℝ e₀ e₁)
    (hq : q ∈ openSegment ℝ e₀ e₁) (hpq : p ≠ q) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ z : ℂ,
      TauCeti.cross2 (q - p) (z - p) = c * TauCeti.cross2 (e₁ - e₀) (z - e₀) := by
  obtain ⟨a₁, -, hp_eq⟩ := openSegment_eq_image' ℝ e₀ e₁ ▸ hp
  obtain ⟨a₂, -, hq_eq⟩ := openSegment_eq_image' ℝ e₀ e₁ ▸ hq
  refine ⟨a₂ - a₁, fun h0 ↦ hpq ?_, fun z ↦ ?_⟩
  · have ha : a₁ = a₂ := by linarith
    rw [← hp_eq, ← hq_eq, ha]
  · rw [← hp_eq, ← hq_eq]
    simp only [TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    ring

private lemma mem_openSegment_of_mem_segment_ne {a b z : ℂ} (hz : z ∈ segment ℝ a b)
    (ha : z ≠ a) (hb : z ≠ b) : z ∈ openSegment ℝ a b := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hz
  refine ⟨u, v, lt_of_le_of_ne hu fun hu0 ↦ hb ?_, lt_of_le_of_ne hv fun hv0 ↦ ha ?_, huv, rfl⟩
  · have hv1 : v = 1 := by linarith
    simp [← hu0, hv1]
  · have hu1 : u = 1 := by linarith
    simp [hu1, ← hv0]

/-- Given a simple polygonal path `P` in `U_int` from `b₀` to `b₁` transverse to `L` with no
vertices on `L`, and two disjoint straight stubs `segment p₀ b₀` and `segment b₁ p₁` whose
half-open interiors lie in `U_int` and avoid all segments of `L`, shortcuts `P` onto the stubs to
produce an injective path `α : Path p₀ p₁` lying in `U_int` on `Ioo 0 1`, agreeing locally with
straight stubs at `p₀` and `p₁`, and crossing every segment of `L` in finitely many
locally-straight transverse points. -/
private lemma exists_shortcut_polygonalPath {U_int : Set ℂ}
    {p₀ p₁ b₀ b₁ : ℂ} (hp₀ : p₀ ∉ U_int) (hp₁ : p₁ ∉ U_int)
    (hb₀ : b₀ ∈ U_int) (hb₁ : b₁ ∈ U_int)
    (hseg₀_in : openSegment ℝ p₀ b₀ ∪ {b₀} ⊆ U_int)
    (hseg₁_in : openSegment ℝ b₁ p₁ ∪ {b₁} ⊆ U_int)
    (hseg_disj : Disjoint (segment ℝ p₀ b₀) (segment ℝ b₁ p₁))
    (L : Finset (ℂ × ℂ))
    (hseg₀_L : ∀ s ∈ L, Disjoint (openSegment ℝ p₀ b₀ ∪ {b₀}) (segment ℝ s.1 s.2))
    (hseg₁_L : ∀ s ∈ L, Disjoint (openSegment ℝ b₁ p₁ ∪ {b₁}) (segment ℝ s.1 s.2))
    (P : TauCeti.PolygonalPath) (hPs : P.IsSimple) (hP0 : P.start = b₀) (hP1 : P.finish = b₁)
    (hPtr : P.trace ⊆ U_int)
    (hP_cr : ∀ s ∈ L, ∀ i : Fin P.numSegments,
      TauCeti.cross2
        (P.pts[i.1 + 1]'(P.lt_pts_length_succ i) -
         P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i)))
        (s.2 - s.1) ≠ 0)
    (hP_fin : ∀ s ∈ L, (P.trace ∩ segment ℝ s.1 s.2).Finite)
    (hP_vert : ∀ s ∈ L, ∀ k : Fin P.pts.length, P.pts[k] ∉ segment ℝ s.1 s.2) :
    ∃ α : Path p₀ p₁, Injective α ∧ α '' Ioo (0 : I) 1 ⊆ U_int ∧
      (∃ r₀ > (0 : ℝ), ball p₀ r₀ ∩ Set.range α = ball p₀ r₀ ∩ segment ℝ p₀ b₀) ∧
      (∃ r₁ > (0 : ℝ), ball p₁ r₁ ∩ Set.range α = ball p₁ r₁ ∩ segment ℝ b₁ p₁) ∧
      (∀ s ∈ L, (α '' Ioo (0 : I) 1 ∩ segment ℝ s.1 s.2).Finite) ∧
      (∀ s ∈ L, ∀ t ∈ Ioo (0 : I) 1, α t ∈ segment ℝ s.1 s.2 →
        ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ U_int ∧ v ∈ U_int ∧
          TauCeti.cross2 (s.2 - s.1) (u - s.1) < 0 ∧
          0 < TauCeti.cross2 (s.2 - s.1) (v - s.1) ∧
          ball (α t) r ∩ Set.range α = ball (α t) r ∩ segment ℝ u v) := by
  classical
  obtain ⟨-, hPs_adj, hPs_non⟩ := P.isSimple_iff.mp hPs
  let γP : Path b₀ b₁ := P.toPath.cast hP0.symm hP1.symm
  have hγP_inj : Injective γP := hPs.injective_toPath
  have hγP_rng : Set.range γP = P.trace := P.range_toPath
  have hS0_cl : IsClosed {t : I | γP t ∈ segment ℝ p₀ b₀} :=
    (TauCeti.range_segmentPath p₀ b₀ ▸
      isCompact_range (TauCeti.complexSegmentPath p₀ b₀).continuous).isClosed.preimage γP.continuous
  have hS0_ne : {t : I | γP t ∈ segment ℝ p₀ b₀}.Nonempty :=
    ⟨0, by simp only [Set.mem_ofPred_eq, γP.source]; exact right_mem_segment ℝ p₀ b₀⟩
  obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
    hS0_cl.isCompact.exists_isMaxOn hS0_ne continuous_id.continuousOn
  have hx₀_ne : γP t₀ ≠ p₀ := fun h ↦ hp₀ (h ▸ hPtr (hγP_rng ▸ mem_range_self t₀))
  have hx₀_in : γP t₀ ∈ openSegment ℝ p₀ b₀ ∪ {b₀} := by
    rcases eq_or_ne (γP t₀) b₀ with h | h
    · exact Or.inr h
    · exact Or.inl (mem_openSegment_of_mem_segment_ne ht₀_mem hx₀_ne h)
  have hS1_cl : IsClosed {t : I | t₀ ≤ t ∧ γP t ∈ segment ℝ b₁ p₁} :=
    isClosed_Ici.inter ((TauCeti.range_segmentPath b₁ p₁ ▸
      isCompact_range (TauCeti.complexSegmentPath b₁ p₁).continuous).isClosed.preimage
      γP.continuous)
  have hS1_ne : {t : I | t₀ ≤ t ∧ γP t ∈ segment ℝ b₁ p₁}.Nonempty :=
    ⟨1, t₀.2.2, by simp only [γP.target]; exact left_mem_segment ℝ b₁ p₁⟩
  obtain ⟨t₁, ht₁_mem, ht₁_min⟩ :=
    hS1_cl.isCompact.exists_isMinOn hS1_ne continuous_id.continuousOn
  have ht₀_lt_t₁ : t₀ < t₁ := lt_of_le_of_ne ht₁_mem.1 fun h ↦
    Set.disjoint_left.mp hseg_disj (h ▸ ht₀_mem) ht₁_mem.2
  have hx₁_ne : γP t₁ ≠ p₁ := fun h ↦ hp₁ (h ▸ hPtr (hγP_rng ▸ mem_range_self t₁))
  have hx₁_in : γP t₁ ∈ openSegment ℝ b₁ p₁ ∪ {b₁} := by
    rcases eq_or_ne (γP t₁) b₁ with h | h
    · exact Or.inr h
    · exact Or.inl (mem_openSegment_of_mem_segment_ne ht₁_mem.2 h hx₁_ne)
  set x₀ := γP t₀
  set x₁ := γP t₁
  have hseg_x₀_sub : segment ℝ p₀ x₀ ⊆ segment ℝ p₀ b₀ :=
    (convex_segment p₀ b₀).segment_subset (left_mem_segment ℝ p₀ b₀) ht₀_mem
  have hseg_x₁_sub : segment ℝ x₁ p₁ ⊆ segment ℝ b₁ p₁ :=
    (convex_segment b₁ p₁).segment_subset ht₁_mem.2 (right_mem_segment ℝ b₁ p₁)
  have hopen_x₀_sub : openSegment ℝ p₀ x₀ ∪ {x₀} ⊆ openSegment ℝ p₀ b₀ ∪ {b₀} := by
    rintro z (hz | rfl)
    · have hzs : z ∈ segment ℝ p₀ b₀ := hseg_x₀_sub (openSegment_subset_segment ℝ p₀ x₀ hz)
      have hz_ne_p₀ : z ≠ p₀ := fun h ↦ by
        obtain ⟨a, b, -, hb, hab, rfl⟩ := hz
        have h1 : b • (x₀ - p₀) = 0 := by
          simp only [Complex.real_smul] at h ⊢
          have hsum : ((a : ℂ) + b) * p₀ = p₀ := by
            rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
          linear_combination h - hsum
        exact hx₀_ne (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hb.ne'))
      rcases eq_or_ne z b₀ with rfl | hne
      · exact Or.inr rfl
      · exact Or.inl (mem_openSegment_of_mem_segment_ne hzs hz_ne_p₀ hne)
    · exact hx₀_in
  have hopen_x₁_sub : openSegment ℝ x₁ p₁ ∪ {x₁} ⊆ openSegment ℝ b₁ p₁ ∪ {b₁} := by
    rintro z (hz | rfl)
    · have hzs : z ∈ segment ℝ b₁ p₁ := hseg_x₁_sub (openSegment_subset_segment ℝ x₁ p₁ hz)
      have hz_ne_p₁ : z ≠ p₁ := fun h ↦ by
        obtain ⟨a, b, ha, -, hab, rfl⟩ := hz
        have h1 : a • (x₁ - p₁) = 0 := by
          simp only [Complex.real_smul] at h ⊢
          have hsum : ((a : ℂ) + b) * p₁ = p₁ := by
            rw [← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]
          linear_combination h - hsum
        exact hx₁_ne (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left ha.ne'))
      rcases eq_or_ne z b₁ with rfl | hne
      · exact Or.inr rfl
      · exact Or.inl (mem_openSegment_of_mem_segment_ne hzs hne hz_ne_p₁)
    · exact hx₁_in
  let segL : Path p₀ x₀ := TauCeti.complexSegmentPath p₀ x₀
  let segR : Path x₁ p₁ := TauCeti.complexSegmentPath x₁ p₁
  have hmid_mem (s : I) : (t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)) ∈ I :=
    ⟨by nlinarith [t₀.2.1, s.2.1, show (t₀ : ℝ) < t₁ from ht₀_lt_t₁],
     by nlinarith [t₁.2.2, s.2.2, show (t₀ : ℝ) < t₁ from ht₀_lt_t₁]⟩
  let mid : Path x₀ x₁ :=
    { toFun := fun s ↦ γP ⟨(t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)), hmid_mem s⟩
      continuous_toFun := γP.continuous.comp ((continuous_const.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk hmid_mem)
      source' := by simp [x₀]
      target' := by simp [x₁] }
  have hmid_inj : Injective mid := fun s₁ s₂ h ↦ by
    have h1 := congrArg Subtype.val (hγP_inj h)
    have hpos : (0 : ℝ) < (t₁ : ℝ) - (t₀ : ℝ) := sub_pos.mpr ht₀_lt_t₁
    exact Subtype.ext (by nlinarith)
  have hmid_rng : Set.range mid = γP '' Icc t₀ t₁ := by
    have hpos : (0 : ℝ) < (t₁ : ℝ) - (t₀ : ℝ) := sub_pos.mpr ht₀_lt_t₁
    ext z; simp only [mem_range, mem_image, mem_Icc]; constructor
    · rintro ⟨s, rfl⟩
      exact ⟨⟨(t₀ : ℝ) + (s : ℝ) * ((t₁ : ℝ) - (t₀ : ℝ)), hmid_mem s⟩,
        ⟨by change (t₀ : ℝ) ≤ _; nlinarith [s.2.1],
         by change _ ≤ (t₁ : ℝ); nlinarith [s.2.2]⟩, rfl⟩
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨⟨((t : ℝ) - (t₀ : ℝ)) / ((t₁ : ℝ) - (t₀ : ℝ)),
        div_nonneg (sub_nonneg.mpr (show (t₀ : ℝ) ≤ t from ht1)) hpos.le,
        (div_le_one hpos).mpr (sub_le_sub_right (show (t : ℝ) ≤ t₁ from ht2) _)⟩, ?_⟩
      exact congrArg γP (Subtype.ext (by
        change (t₀ : ℝ) + ((t : ℝ) - (t₀ : ℝ)) / ((t₁ : ℝ) - (t₀ : ℝ)) * ((t₁ : ℝ) - (t₀ : ℝ)) = t
        rw [div_mul_cancel₀ _ hpos.ne', add_sub_cancel]))
  let α : Path p₀ p₁ := (segL.trans mid).trans segR
  have hsegL_mid : Set.range segL ∩ Set.range mid = {x₀} := by
    rw [TauCeti.range_segmentPath, hmid_rng]
    refine Subset.antisymm ?_ (by
      rintro z rfl; exact ⟨right_mem_segment ℝ p₀ x₀, ⟨t₀, ⟨le_rfl, ht₀_lt_t₁.le⟩, rfl⟩⟩)
    rintro z ⟨hzS, ⟨t, ⟨ht1, _⟩, rfl⟩⟩
    have : t = t₀ := le_antisymm (ht₀_max (hseg_x₀_sub hzS)) ht1
    simp [this, x₀]
  have hmid_segR : Set.range mid ∩ Set.range segR = {x₁} := by
    rw [TauCeti.range_segmentPath, hmid_rng]
    refine Subset.antisymm ?_ (by
      rintro z rfl; exact ⟨⟨t₁, ⟨ht₀_lt_t₁.le, le_rfl⟩, rfl⟩, left_mem_segment ℝ x₁ p₁⟩)
    rintro z ⟨⟨t, ⟨ht1, ht2⟩, rfl⟩, hzS⟩
    have : t = t₁ := le_antisymm ht2 (ht₁_min ⟨ht1, hseg_x₁_sub hzS⟩)
    simp [this, x₁]
  have hsegL_segR : Disjoint (Set.range segL) (Set.range segR) := by
    rw [TauCeti.range_segmentPath, TauCeti.range_segmentPath]
    exact hseg_disj.mono hseg_x₀_sub hseg_x₁_sub
  have hα_inj : Injective α := by
    have h1 : Injective (segL.trans mid) :=
      TauCeti.injective_path_trans_of_inter_singleton
        (TauCeti.injective_segmentPath hx₀_ne.symm) hmid_inj hsegL_mid
    have h2 : Set.range (segL.trans mid) ∩ Set.range segR = {x₁} := by
      rw [Path.trans_range, Set.union_inter_distrib_right, hsegL_segR.inter_eq, empty_union,
        hmid_segR]
    exact TauCeti.injective_path_trans_of_inter_singleton h1
      (TauCeti.injective_segmentPath hx₁_ne) h2
  have hα_rng : Set.range α = segment ℝ p₀ x₀ ∪ γP '' Icc t₀ t₁ ∪ segment ℝ x₁ p₁ := by
    rw [Path.trans_range, Path.trans_range, TauCeti.range_segmentPath, TauCeti.range_segmentPath,
      hmid_rng]
  have hα_int : α '' Ioo (0 : I) 1 ⊆ U_int := by
    rintro z ⟨t, ht, rfl⟩
    have hne0 : α t ≠ p₀ := fun h ↦ ht.1.ne' (hα_inj (h.trans α.source.symm))
    have hne1 : α t ≠ p₁ := fun h ↦ ht.2.ne (hα_inj (h.trans α.target.symm))
    rcases (hα_rng ▸ mem_range_self t) with (hL | hM) | hR
    · refine hseg₀_in (hopen_x₀_sub ?_)
      rcases eq_or_ne (α t) x₀ with h | h
      · exact Or.inr h
      · exact Or.inl (mem_openSegment_of_mem_segment_ne hL hne0 h)
    · obtain ⟨s, -, hs⟩ := hM; exact hPtr (hγP_rng ▸ ⟨s, hs⟩)
    · refine hseg₁_in (hopen_x₁_sub ?_)
      rcases eq_or_ne (α t) x₁ with h | h
      · exact Or.inr h
      · exact Or.inl (mem_openSegment_of_mem_segment_ne hR h hne1)
  have hstub₀ : ∃ r₀ > (0 : ℝ), ball p₀ r₀ ∩ Set.range α = ball p₀ r₀ ∩ segment ℝ p₀ b₀ := by
    have hcl : IsClosed (γP '' Icc t₀ t₁ ∪ segment ℝ x₁ p₁) :=
      (isCompact_Icc.image γP.continuous).isClosed.union
        (TauCeti.range_segmentPath x₁ p₁ ▸
          isCompact_range (TauCeti.complexSegmentPath x₁ p₁).continuous).isClosed
    have hp₀_not : p₀ ∉ γP '' Icc t₀ t₁ ∪ segment ℝ x₁ p₁ := fun h ↦ h.elim
      (fun ⟨s, _, hs⟩ ↦ hp₀ (hs ▸ hPtr (hγP_rng ▸ mem_range_self s)))
      (fun hR ↦ Set.disjoint_left.mp hseg_disj (left_mem_segment ℝ p₀ b₀) (hseg_x₁_sub hR))
    obtain ⟨r_a, hr_a, hba⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p₀ hp₀_not
    set r₀ := min r_a (dist p₀ x₀)
    have hr₀ : 0 < r₀ := lt_min hr_a (dist_pos.mpr hx₀_ne.symm)
    refine ⟨r₀, hr₀, ?_⟩
    ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, hwα⟩
      rw [hα_rng] at hwα
      rcases hwα with (hL | hM) | hR
      · exact ⟨hwB, hseg_x₀_sub hL⟩
      · exact absurd (Or.inl hM) (hba (ball_subset_ball (min_le_left _ _) hwB))
      · exact absurd (Or.inr hR) (hba (ball_subset_ball (min_le_left _ _) hwB))
    · rintro ⟨hwB, hwS⟩
      refine ⟨hwB, hα_rng ▸ Or.inl (Or.inl ?_)⟩
      obtain ⟨s_w, hs_w, rfl⟩ := segment_eq_image' ℝ p₀ b₀ ▸ hwS
      obtain ⟨s_x, hs_x, hx_eq⟩ := segment_eq_image' ℝ p₀ b₀ ▸ ht₀_mem
      have hnb : 0 < ‖b₀ - p₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp₀ (h ▸ hb₀))
      have hdw : dist (p₀ + s_w • (b₀ - p₀)) p₀ = s_w * ‖b₀ - p₀‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_w.1]
      have hx_eq' : p₀ + s_x • (b₀ - p₀) = x₀ := hx_eq
      have hdx : dist p₀ x₀ = s_x * ‖b₀ - p₀‖ := by
        rw [← hx_eq', dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs_x.1]
      have hsw_lt : s_w < s_x := by
        have hlt : dist (p₀ + s_w • (b₀ - p₀)) p₀ < dist p₀ x₀ :=
          lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
        rw [hdw, hdx] at hlt; exact lt_of_mul_lt_mul_right hlt hnb.le
      have hsx_pos : 0 < s_x := lt_of_le_of_lt hs_w.1 hsw_lt
      refine segment_eq_image' ℝ p₀ x₀ ▸ ⟨s_w / s_x, ⟨div_nonneg hs_w.1 hsx_pos.le,
        (div_le_one hsx_pos).mpr hsw_lt.le⟩, ?_⟩
      dsimp only; rw [← hx_eq', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hsx_pos.ne']
  have hstub₁ : ∃ r₁ > (0 : ℝ), ball p₁ r₁ ∩ Set.range α = ball p₁ r₁ ∩ segment ℝ b₁ p₁ := by
    have hcl : IsClosed (segment ℝ p₀ x₀ ∪ γP '' Icc t₀ t₁) :=
      (TauCeti.range_segmentPath p₀ x₀ ▸
        isCompact_range (TauCeti.complexSegmentPath p₀ x₀).continuous).isClosed.union
        (isCompact_Icc.image γP.continuous).isClosed
    have hp₁_not : p₁ ∉ segment ℝ p₀ x₀ ∪ γP '' Icc t₀ t₁ := fun h ↦ h.elim
      (fun hL ↦ Set.disjoint_left.mp hseg_disj (hseg_x₀_sub hL) (right_mem_segment ℝ b₁ p₁))
      (fun ⟨s, _, hs⟩ ↦ hp₁ (hs ▸ hPtr (hγP_rng ▸ mem_range_self s)))
    obtain ⟨r_a, hr_a, hba⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl p₁ hp₁_not
    set r₁ := min r_a (dist p₁ x₁)
    have hr₁ : 0 < r₁ := lt_min hr_a (dist_pos.mpr hx₁_ne.symm)
    refine ⟨r₁, hr₁, ?_⟩
    ext w; simp only [mem_inter_iff]; constructor
    · rintro ⟨hwB, hwα⟩
      rw [hα_rng] at hwα
      rcases hwα with (hL | hM) | hR
      · exact absurd (Or.inl hL) (hba (ball_subset_ball (min_le_left _ _) hwB))
      · exact absurd (Or.inr hM) (hba (ball_subset_ball (min_le_left _ _) hwB))
      · exact ⟨hwB, hseg_x₁_sub hR⟩
    · rintro ⟨hwB, hwS⟩
      refine ⟨hwB, hα_rng ▸ Or.inr ?_⟩
      rw [segment_symm] at hwS ⊢
      have ht₁_mem' : x₁ ∈ segment ℝ p₁ b₁ := segment_symm ℝ b₁ p₁ ▸ ht₁_mem.2
      obtain ⟨s_w, hs_w, rfl⟩ := segment_eq_image' ℝ p₁ b₁ ▸ hwS
      obtain ⟨s_x, hs_x, hx_eq⟩ := segment_eq_image' ℝ p₁ b₁ ▸ ht₁_mem'
      have hnb : 0 < ‖b₁ - p₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hp₁ (h ▸ hb₁))
      have hdw : dist (p₁ + s_w • (b₁ - p₁)) p₁ = s_w * ‖b₁ - p₁‖ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs_w.1]
      have hx_eq' : p₁ + s_x • (b₁ - p₁) = x₁ := hx_eq
      have hdx : dist p₁ x₁ = s_x * ‖b₁ - p₁‖ := by
        rw [← hx_eq', dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hs_x.1]
      have hsw_lt : s_w < s_x := by
        have hlt : dist (p₁ + s_w • (b₁ - p₁)) p₁ < dist p₁ x₁ :=
          lt_of_lt_of_le (mem_ball.mp hwB) (min_le_right _ _)
        rw [hdw, hdx] at hlt; exact lt_of_mul_lt_mul_right hlt hnb.le
      have hsx_pos : 0 < s_x := lt_of_le_of_lt hs_w.1 hsw_lt
      refine segment_eq_image' ℝ p₁ x₁ ▸ ⟨s_w / s_x, ⟨div_nonneg hs_w.1 hsx_pos.le,
        (div_le_one hsx_pos).mpr hsw_lt.le⟩, ?_⟩
      dsimp only; rw [← hx_eq', add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ hsx_pos.ne']
  have hinter_sub : ∀ s ∈ L, α '' Ioo (0 : I) 1 ∩ segment ℝ s.1 s.2 ⊆
      P.trace ∩ segment ℝ s.1 s.2 := by
    intro s hs; rintro z ⟨⟨t, ht, rfl⟩, hzS⟩
    refine ⟨?_, hzS⟩
    have hne0 : α t ≠ p₀ := fun h ↦ ht.1.ne' (hα_inj (h.trans α.source.symm))
    have hne1 : α t ≠ p₁ := fun h ↦ ht.2.ne (hα_inj (h.trans α.target.symm))
    rcases (hα_rng ▸ mem_range_self t) with (hL | hM) | hR
    · exfalso
      have hin : α t ∈ openSegment ℝ p₀ x₀ ∪ {x₀} := by
        rcases eq_or_ne (α t) x₀ with h | h
        · exact Or.inr h
        · exact Or.inl (mem_openSegment_of_mem_segment_ne hL hne0 h)
      exact Set.disjoint_left.mp (hseg₀_L s hs) (hopen_x₀_sub hin) hzS
    · obtain ⟨u, -, hu⟩ := hM; exact hγP_rng ▸ ⟨u, hu⟩
    · exfalso
      have hin : α t ∈ openSegment ℝ x₁ p₁ ∪ {x₁} := by
        rcases eq_or_ne (α t) x₁ with h | h
        · exact Or.inr h
        · exact Or.inl (mem_openSegment_of_mem_segment_ne hR h hne1)
      exact Set.disjoint_left.mp (hseg₁_L s hs) (hopen_x₁_sub hin) hzS
  refine ⟨α, hα_inj, hα_int, hstub₀, hstub₁, fun s hs ↦ (hP_fin s hs).subset (hinter_sub s hs),
    fun s hs t ht htS ↦ ?_⟩
  set w := α t
  have hwP : w ∈ P.trace := (hinter_sub s hs ⟨⟨t, ht, rfl⟩, htS⟩).1
  rw [P.trace_def, Set.mem_iUnion] at hwP
  obtain ⟨i, hwi⟩ := hwP
  set a_i := P.pts[i.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ i))
  set b_i := P.pts[i.1 + 1]'(P.lt_pts_length_succ i)
  have hwa : w ≠ a_i := fun h ↦
    hP_vert s hs ⟨i.1, Nat.lt_of_succ_lt (P.lt_pts_length_succ i)⟩
      (show a_i ∈ segment ℝ s.1 s.2 from h ▸ htS)
  have hwb : w ≠ b_i := fun h ↦
    hP_vert s hs ⟨i.1 + 1, P.lt_pts_length_succ i⟩ (by change b_i ∈ _; exact h ▸ htS)
  have hseg_i_in : segment ℝ a_i b_i ⊆ U_int := by
    rw [← P.seg_def i]; exact (Set.subset_iUnion P.seg i).trans (P.trace_def ▸ hPtr)
  have hw_open_i : w ∈ openSegment ℝ a_i b_i :=
    mem_openSegment_of_mem_segment_ne (P.seg_def i ▸ hwi) hwa hwb
  have hw_not_stubs : w ∉ segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁ := by
    rintro (hL | hR)
    · have hne0 : w ≠ p₀ := fun h ↦ ht.1.ne' (hα_inj (h.trans α.source.symm))
      have hin : w ∈ openSegment ℝ p₀ x₀ ∪ {x₀} := by
        rcases eq_or_ne w x₀ with h | h
        · exact Or.inr h
        · exact Or.inl (mem_openSegment_of_mem_segment_ne hL hne0 h)
      exact Set.disjoint_left.mp (hseg₀_L s hs) (hopen_x₀_sub hin) htS
    · have hne1 : w ≠ p₁ := fun h ↦ ht.2.ne (hα_inj (h.trans α.target.symm))
      have hin : w ∈ openSegment ℝ x₁ p₁ ∪ {x₁} := by
        rcases eq_or_ne w x₁ with h | h
        · exact Or.inr h
        · exact Or.inl (mem_openSegment_of_mem_segment_ne hR h hne1)
      exact Set.disjoint_left.mp (hseg₁_L s hs) (hopen_x₁_sub hin) htS
  have hrest_cl : IsClosed ((segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁) ∪
      ⋃ (j : Fin P.numSegments) (_ : j ≠ i), P.seg j) :=
    ((TauCeti.range_segmentPath p₀ x₀ ▸
      isCompact_range (TauCeti.complexSegmentPath p₀ x₀).continuous).isClosed.union
      (TauCeti.range_segmentPath x₁ p₁ ▸
        isCompact_range (TauCeti.complexSegmentPath x₁ p₁).continuous).isClosed).union
      (isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦ by
        rw [P.seg_def, ← TauCeti.range_segmentPath]
        exact (isCompact_range (TauCeti.complexSegmentPath _ _).continuous).isClosed)
  have hw_not_rest : w ∉ (segment ℝ p₀ x₀ ∪ segment ℝ x₁ p₁) ∪
      ⋃ (j : Fin P.numSegments) (_ : j ≠ i), P.seg j := by
    rintro (hS | hJ)
    · exact hw_not_stubs hS
    · simp only [mem_iUnion] at hJ
      obtain ⟨j, hji, hwj⟩ := hJ
      rcases lt_trichotomy j.1 i.1 with hlt | heq | hgt
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with hsucc | hgap
        · have hcap := hPs_adj j i hsucc
          have hmem : w ∈ P.seg j ∩ P.seg i := ⟨hwj, hwi⟩
          rw [hcap] at hmem; exact hwa hmem
        · exact Set.disjoint_left.mp (hPs_non j i hgap) hwj hwi
      · exact hji (Fin.ext heq)
      · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with hsucc | hgap
        · have hcap := hPs_adj i j hsucc
          have hmem : w ∈ P.seg i ∩ P.seg j := ⟨hwi, hwj⟩
          rw [hcap] at hmem
          have hbj : P.pts[j.1]'(Nat.lt_of_succ_lt (P.lt_pts_length_succ j)) = b_i := by
            dsimp [b_i]; congr 1; omega
          exact hwb (hmem.trans hbj)
        · exact Set.disjoint_left.mp (hPs_non i j hgap) hwi hwj
  obtain ⟨r_rest, hr_rest, hb_rest⟩ := Metric.isOpen_iff.mp hrest_cl.isOpen_compl w hw_not_rest
  have hpre_not : w ∉ γP '' (Icc (0 : I) t₀ ∪ Icc t₁ 1) := by
    rintro ⟨u, hu, huw⟩
    have ht_eq : w ∈ γP '' Icc t₀ t₁ := by
      rcases (hα_rng ▸ mem_range_self t) with (hL | hM) | hR
      · exact (hw_not_stubs (Or.inl hL)).elim
      · exact hM
      · exact (hw_not_stubs (Or.inr hR)).elim
    obtain ⟨v, hv, hvw⟩ := ht_eq
    have huv : u = v := hγP_inj (huw.trans hvw.symm)
    subst huv
    rcases hu with hle | hge
    · have : u = t₀ := le_antisymm hle.2 hv.1
      subst this; exact hw_not_stubs (Or.inl (huw ▸ right_mem_segment ℝ p₀ x₀))
    · have : u = t₁ := le_antisymm hv.2 hge.1
      subst this; exact hw_not_stubs (Or.inr (huw ▸ left_mem_segment ℝ x₁ p₁))
  have hout_cl : IsClosed (γP '' (Icc (0 : I) t₀ ∪ Icc t₁ 1)) :=
    ((isCompact_Icc.union isCompact_Icc).image γP.continuous).isClosed
  obtain ⟨r_out, hr_out, hb_out⟩ := Metric.isOpen_iff.mp hout_cl.isOpen_compl w hpre_not
  set r := min r_rest r_out
  have hr_pos : 0 < r := lt_min hr_rest hr_out
  have hcr_ne : TauCeti.cross2 (b_i - a_i) (s.2 - s.1) ≠ 0 := hP_cr s hs i
  have hw_cr0 : TauCeti.cross2 (s.2 - s.1) (w - s.1) = 0 := by
    obtain ⟨q, -, hq⟩ := segment_eq_image' ℝ s.1 s.2 ▸ htS
    rw [← hq, add_sub_cancel_left]; simp [TauCeti.cross2_apply]; ring
  obtain ⟨θ, hθ, hw_eq⟩ := openSegment_eq_image' ℝ a_i b_i ▸ hw_open_i
  have hcr_diff : TauCeti.cross2 (s.2 - s.1) (b_i - s.1) -
      TauCeti.cross2 (s.2 - s.1) (a_i - s.1) = -TauCeti.cross2 (b_i - a_i) (s.2 - s.1) := by
    simp [TauCeti.cross2_apply]; ring
  have hcr_comb : (1 - θ) * TauCeti.cross2 (s.2 - s.1) (a_i - s.1) +
      θ * TauCeti.cross2 (s.2 - s.1) (b_i - s.1) = 0 := by
    have h1 : w - s.1 = (1 - θ) • (a_i - s.1) + θ • (b_i - s.1) := by
      rw [← hw_eq]; simp only [Complex.real_smul]; push_cast; ring
    have h2 : TauCeti.cross2 (s.2 - s.1) ((1 - θ) • (a_i - s.1) + θ • (b_i - s.1)) =
        (1 - θ) * TauCeti.cross2 (s.2 - s.1) (a_i - s.1) +
        θ * TauCeti.cross2 (s.2 - s.1) (b_i - s.1) := by
      simp [TauCeti.cross2_apply]; ring
    rw [← h2, ← h1, hw_cr0]
  have hloc_eq : ball w r ∩ Set.range α = ball w r ∩ segment ℝ a_i b_i := by
    ext z; simp only [mem_inter_iff]; constructor
    · rintro ⟨hzB, hzα⟩
      rw [hα_rng] at hzα
      rcases hzα with (hL | hM) | hR
      · exact absurd (Or.inl (Or.inl hL)) (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
      · obtain ⟨u, _, rfl⟩ := hM
        have huP : γP u ∈ P.trace := hγP_rng ▸ mem_range_self u
        rw [P.trace_def, Set.mem_iUnion] at huP; obtain ⟨j, hj⟩ := huP
        by_cases hji : j = i
        · subst hji; exact ⟨hzB, P.seg_def j ▸ hj⟩
        · exact absurd (Or.inr (Set.mem_iUnion₂.mpr ⟨j, hji, hj⟩))
            (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
      · exact absurd (Or.inl (Or.inr hR)) (hb_rest (ball_subset_ball (min_le_left _ _) hzB))
    · rintro ⟨hzB, hzS⟩
      have hzP : z ∈ P.trace := P.trace_def ▸ Set.mem_iUnion.mpr ⟨i, P.seg_def i ▸ hzS⟩
      obtain ⟨u, rfl⟩ := hγP_rng ▸ hzP
      have hu_in : u ∈ Icc t₀ t₁ := by
        have hnot := hb_out (ball_subset_ball (min_le_right _ _) hzB)
        refine ⟨le_of_not_gt fun hlt ↦ hnot ⟨u, Or.inl ⟨u.2.1, hlt.le⟩, rfl⟩,
          le_of_not_gt fun hgt ↦ hnot ⟨u, Or.inr ⟨hgt.le, u.2.2⟩, rfl⟩⟩
      exact ⟨hzB, hα_rng ▸ Or.inl (Or.inr ⟨u, hu_in, rfl⟩)⟩
  rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
  · exact ⟨r, hr_pos, a_i, b_i, hseg_i_in (left_mem_segment ℝ a_i b_i),
      hseg_i_in (right_mem_segment ℝ a_i b_i), by nlinarith [hθ.1, hθ.2],
      by nlinarith [hθ.1, hθ.2], hloc_eq⟩
  · exact ⟨r, hr_pos, b_i, a_i, hseg_i_in (right_mem_segment ℝ a_i b_i),
      hseg_i_in (left_mem_segment ℝ a_i b_i), by nlinarith [hθ.1, hθ.2],
      by nlinarith [hθ.1, hθ.2], by rwa [segment_symm]⟩

/-- **Step A (Disk-Bicollar Polygonal Approximation)**: isotopes `f` inside a thin `G`-disjoint
bicollar of `f '' m_mid` (fixing `(interior P_ext)ᶜ ∪ M` and both outer stubs of `m̂` pointwise)
so that the resulting equivariant homeomorphism satisfies `IsTransverseSeamMap`. -/
theorem exists_equivariant_isotopy_transverse_seam
    (G : Subgroup PSL(2, ℝ)) [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hM_closed : IsClosed M) (hM_inv : ∀ g : G, g • M = M)
    (m : PSL(2, ℝ)) {L_m w₀ η ε₀ : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀) (hε₀ : 0 < ε₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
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
      (∀ (s : I) (t : ℝ), t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) →
        Φ.toContinuousMap (s, geodesicLine m t) = geodesicLine m t) ∧
      IsTransverseSeamMap G P_ext M m L_m w₀ η (f.trans Φ.finalHomeomorph) := by
  classical
  set mhat := seamArc m (-w₀) (L_m + w₀)
  have hmhat_cpt : IsCompact mhat := by
    change IsCompact (seamArc m (-w₀) (L_m + w₀))
    rw [seamArc_def]; exact isCompact_Icc.image (isometry_geodesicLine m).continuous
  obtain ⟨ε, hε_pos, hε_lt, hR_int, hR_M, hR_disj, hR_other⟩ :=
    exists_fermiRect_disjoint G hM_closed m hη hηw hε₀ hm_in hm_disj hM_disj
  have hε_ε₀ : ε < ε₀ := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_η : ε < η / 2 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  set R : Set ℍ := fermiCoord m '' (Icc (-η) (L_m + η) ×ˢ Icc (-ε) ε)
  set fR : Set ℍ := f '' R
  have hR_cpt : IsCompact R :=
    (isCompact_Icc.prod isCompact_Icc).image (fermiCoord m).continuous
  have hfR_cpt : IsCompact fR := hR_cpt.image f.continuous
  have hint_inv : ∀ g : G, g • interior P_ext = interior P_ext := fun g ↦ by
    have h1 := (Homeomorph.smul g).image_interior P_ext
    simpa [Set.image_smul, hP_inv g] using h1
  have hf_pres_int : ∀ z, z ∈ interior P_ext → f z ∈ interior P_ext := fun z hz ↦ by
    by_contra hnot; exact hnot ((f.injective (hf_out (f z) hnot)).symm ▸ hz)
  have hfR_int : fR ⊆ interior P_ext := by rintro _ ⟨z, hz, rfl⟩; exact hf_pres_int z (hR_int hz)
  have hfR_M : Disjoint fR M := by
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hfzM
    exact Set.disjoint_left.mp hR_M hz ((f.injective (hf_M (f z) hfzM)).symm ▸ hfzM)
  have hfR_disj : ∀ g : G, g ≠ 1 → Disjoint (g • fR) fR := fun g hg ↦ by
    rw [Set.disjoint_left]; rintro _ ⟨_, ⟨z₁, hz₁, rfl⟩, rfl⟩ ⟨z₂, hz₂, hEq⟩
    have h1 : f (g • z₁) = f z₂ := by rw [hf_eq]; exact hEq.symm
    have hgz : g • z₁ = z₂ := f.injective h1
    exact Set.disjoint_left.mp (hR_disj g hg) ⟨z₁, hz₁, rfl⟩ (by change g • z₁ ∈ R; rwa [hgz])
  -- Parametrize `fR` by `I × I` and identify `D_R = kleinVal '' fR = filledHull J_R`
  let rectMap : I × I → ℍ := fun p ↦
    f (fermiCoord m (-η + (p.1 : ℝ) * (L_m + 2 * η), -ε + 2 * ε * (p.2 : ℝ)))
  have hrect_cont : Continuous rectMap :=
    f.continuous.comp ((fermiCoord m).continuous.comp
      ((continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const)).prodMk
      (continuous_const.add (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))))
  have hrect_inj : Injective rectMap := fun p₁ p₂ h ↦ by
    have h1 := (fermiCoord m).injective (f.injective h)
    exact Prod.ext (Subtype.ext (by nlinarith [congrArg Prod.fst h1]))
      (Subtype.ext (by nlinarith [congrArg Prod.snd h1]))
  have hrect_rng : Set.range rectMap = fR := by
    ext z; simp only [mem_range, fR, R, mem_image, mem_prod, mem_Icc, rectMap]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨fermiCoord m _, ⟨_, ⟨⟨by nlinarith [p.1.2.1], by nlinarith [p.1.2.2]⟩,
        ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩, rfl⟩
      have hden : 0 < L_m + 2 * η := by linarith
      refine ⟨(⟨(t + η) / (L_m + 2 * η), div_nonneg (by linarith) hden.le,
          (div_le_one hden).mpr (by linarith)⟩,
        ⟨(r + ε) / (2 * ε), div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith)⟩), ?_⟩
      congr 2; ext <;> dsimp only <;> field_simp [hden.ne', hε_pos.ne'] <;> ring
  let φ_R : I × I → ℂ := fun p ↦ kleinVal (rectMap p)
  have hφ_cont : Continuous φ_R :=
    continuous_subtype_val.comp (kleinHomeomorph.continuous.comp hrect_cont)
  have hφ_inj : Injective φ_R := fun p₁ p₂ h ↦ hrect_inj (kleinHomeomorph.injective (Subtype.ext h))
  let D_R : Set ℂ := Set.range φ_R
  have hD_R_eq : D_R = kleinVal '' fR := by rw [← hrect_rng]; exact Set.range_comp kleinVal rectMap
  let J_R : Set ℂ := φ_R '' TauCeti.unitSquareBoundary
  let U_int : Set ℂ := φ_R '' (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1)
  have hU_int_eq : U_int =
      kleinVal '' (f '' (fermiCoord m '' (Ioo (-η) (L_m + η) ×ˢ Ioo (-ε) ε))) := by
    ext w; simp only [U_int, φ_R, rectMap, mem_image, mem_prod, mem_Ioo]
    constructor
    · rintro ⟨p, ⟨⟨hp1a, hp1b⟩, ⟨hp2a, hp2b⟩⟩, rfl⟩
      have h1a : (0 : ℝ) < p.1 := hp1a
      have h1b : (p.1 : ℝ) < 1 := hp1b
      have h2a : (0 : ℝ) < p.2 := hp2a
      have h2b : (p.2 : ℝ) < 1 := hp2b
      exact ⟨_, ⟨_, ⟨_, ⟨⟨by dsimp; nlinarith, by dsimp; nlinarith⟩,
        ⟨by dsimp; nlinarith, by dsimp; nlinarith⟩⟩, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩, rfl⟩, rfl⟩
      have hden : 0 < L_m + 2 * η := by linarith
      refine ⟨(⟨(t + η) / (L_m + 2 * η), div_nonneg (by linarith) hden.le,
          (div_le_one hden).mpr (by linarith)⟩,
        ⟨(r + ε) / (2 * ε), div_nonneg (by linarith) (by positivity),
          (div_le_one (by positivity)).mpr (by linarith)⟩),
        ⟨⟨div_pos (by linarith) hden, (div_lt_one hden).mpr (by linarith)⟩,
         ⟨div_pos (by linarith) (by positivity),
          (div_lt_one (by positivity)).mpr (by linarith)⟩⟩, ?_⟩
      congr 3; ext <;> dsimp only <;> field_simp [hden.ne', hε_pos.ne'] <;> ring
  have hU_open : IsOpen U_int := by
    rw [hU_int_eq]
    have hkv : kleinVal = Subtype.val ∘ kleinHomeomorph := rfl
    rw [hkv, Set.image_comp]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ (f.isOpenMap _
        ((fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))))
  have hU_conn : IsConnected U_int :=
    ((isConnected_Ioo (a := (0 : I)) (b := 1) zero_lt_one).prod
      (isConnected_Ioo (a := (0 : I)) (b := 1) zero_lt_one)).image φ_R hφ_cont.continuousOn
  have hJ_R_jc : TauCeti.IsJordanCurve J_R := by
    let eS := TauCeti.unitSquareHomeomorphClosedBall
    have hpre : eS.symm '' ((Subtype.val : closedBall (0 : ℂ) 1 → ℂ) ⁻¹' sphere (0 : ℂ) 1) =
        TauCeti.unitSquareBoundary := by
      ext p; simp only [mem_image, mem_preimage]
      exact ⟨by
          rintro ⟨q, hq, rfl⟩
          rw [← TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff]
          simpa [eS] using hq,
        fun hp ↦ ⟨eS p, (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff p).mpr hp,
          eS.symm_apply_apply p⟩⟩
    have hψ_cont : ContinuousOn (fun w : ℂ ↦
        if hw : w ∈ closedBall (0 : ℂ) 1 then φ_R (eS.symm ⟨w, hw⟩) else 0) (sphere (0 : ℂ) 1) := by
      refine ContinuousOn.mono ?_ sphere_subset_closedBall
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hφ_cont.comp eS.symm.continuous).congr fun w ↦ by
        change φ_R (eS.symm w) = if hw : (w : ℂ) ∈ closedBall (0 : ℂ) 1 then
          φ_R (eS.symm ⟨(w : ℂ), hw⟩) else 0
        simp [w.2]
    have hψ_inj : Set.InjOn (fun w : ℂ ↦
        if hw : w ∈ closedBall (0 : ℂ) 1 then φ_R (eS.symm ⟨w, hw⟩) else 0) (sphere (0 : ℂ) 1) := by
      intro x hx y hy hxy
      simp only [sphere_subset_closedBall hx, sphere_subset_closedBall hy, ↓reduceDIte] at hxy
      exact congrArg Subtype.val (eS.symm.injective (hφ_inj hxy))
    have hψ_im : (fun w : ℂ ↦
        if hw : w ∈ closedBall (0 : ℂ) 1 then φ_R (eS.symm ⟨w, hw⟩) else 0) '' sphere (0 : ℂ) 1 =
        J_R := by
      ext z; simp only [mem_image, J_R]
      exact ⟨by
          rintro ⟨w, hw, rfl⟩; simp only [sphere_subset_closedBall hw, ↓reduceDIte]
          exact ⟨eS.symm ⟨w, sphere_subset_closedBall hw⟩,
            hpre ▸ ⟨⟨w, sphere_subset_closedBall hw⟩, hw, rfl⟩, rfl⟩,
        by
          rintro ⟨p, hp, rfl⟩
          exact ⟨(eS p : ℂ), (TauCeti.unitSquareHomeomorphClosedBall_mem_sphere_iff p).mpr hp,
            by simp [(eS p).2]⟩⟩
    exact hψ_im ▸ (TauCeti.isJordanCurve_sphere (0 : ℂ) zero_lt_one).image hψ_cont hψ_inj
  have hpart : U_int ∪ J_R = D_R ∧ Disjoint U_int J_R := by
    have hu : (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) ∪ TauCeti.unitSquareBoundary = univ := by
      ext p; simp only [mem_union, mem_prod, mem_Ioo, TauCeti.mem_unitSquareBoundary_iff, mem_univ,
        iff_true]
      by_cases h1 : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1
      · exact Or.inr h1
      · push Not at h1
        exact Or.inl ⟨⟨lt_of_le_of_ne p.1.2.1 (Ne.symm h1.1), lt_of_le_of_ne p.1.2.2 h1.2.1⟩,
          ⟨lt_of_le_of_ne p.2.2.1 (Ne.symm h1.2.2.1), lt_of_le_of_ne p.2.2.2 h1.2.2.2⟩⟩
    have hd : Disjoint (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) TauCeti.unitSquareBoundary := by
      rw [Set.disjoint_left]; rintro p ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ hb
      rw [TauCeti.mem_unitSquareBoundary_iff] at hb
      rcases hb with h | h | h | h
      · exact h1a.ne' h
      · exact h1b.ne h
      · exact h2a.ne' h
      · exact h2b.ne h
    exact ⟨by rw [← Set.image_union, hu, Set.image_univ], Set.disjoint_image_of_injective hφ_inj hd⟩
  have hU_eq_filled : U_int = TauCeti.filledHull J_R \ J_R := by
    have hU_bdd : Bornology.IsBounded U_int :=
      isBounded_ball.subset (by rintro _ ⟨p, -, rfl⟩; exact (kleinHomeomorph _).2)
    have hcl : closure U_int = D_R := by
      refine Subset.antisymm
        (closure_minimal (hpart.1 ▸ subset_union_left) (isCompact_range hφ_cont).isClosed) ?_
      have hcl_sq : closure (Ioo (0 : I) 1 ×ˢ Ioo (0 : I) 1) = (univ : Set (I × I)) := by
        rw [closure_prod_eq]
        have hI : closure (Ioo (0 : I) 1) = (univ : Set I) := by
          ext x; simp only [mem_univ, iff_true, Metric.mem_closure_iff]; intro δ hδ
          set e := min (δ / 2) (1 / 2)
          have he0 : 0 < e := lt_min (half_pos hδ) (by norm_num)
          have he1 : e ≤ δ / 2 := min_le_left _ _
          have he2 : e ≤ 1 / 2 := min_le_right _ _
          let y : I := ⟨min (max (x : ℝ) e) (1 - e),
            ⟨le_min (le_trans he0.le (le_max_right _ _)) (by linarith),
             le_trans (min_le_right _ _) (by linarith)⟩⟩
          refine ⟨y, ⟨Subtype.mk_lt_mk.mpr (lt_min (lt_of_lt_of_le he0 (le_max_right _ _))
              (by linarith)),
            Subtype.mk_lt_mk.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
          have h1 : (y : ℝ) ≤ max (x : ℝ) e := min_le_left _ _
          have h2 : min (x : ℝ) (1 - e) ≤ (y : ℝ) :=
            le_min (le_trans (min_le_left _ _) (le_max_left _ _)) (min_le_right _ _)
          have h3 : max (x : ℝ) e ≤ (x : ℝ) + δ / 2 := max_le (by linarith) (by linarith [x.2.1])
          have h4 : (x : ℝ) - δ / 2 ≤ min (x : ℝ) (1 - e) :=
            le_min (by linarith) (by linarith [x.2.2])
          constructor <;> linarith
        rw [hI, univ_prod_univ]
      change Set.range φ_R ⊆ closure U_int
      rw [← Set.image_univ, ← hcl_sq]
      exact image_closure_subset_closure_image hφ_cont
    have hfront : frontier U_int = J_R := by
      rw [frontier, hcl, hU_open.interior_eq, ← hpart.1]
      ext z; simp only [Set.mem_sdiff, mem_union]
      exact ⟨fun ⟨hz, hn⟩ ↦ hz.resolve_left hn,
        fun hzJ ↦ ⟨Or.inr hzJ, fun hzU ↦ Set.disjoint_left.mp hpart.2 hzU hzJ⟩⟩
    have h1 := (hfront.symm ▸ hJ_R_jc).eq_filledHull_sdiff_of_isOpen_of_isBounded hU_open hU_bdd
    rwa [hfront] at h1
  have hD_eq_filled : D_R = TauCeti.filledHull J_R := by
    rw [← hpart.1, hU_eq_filled, Set.sdiff_union_of_subset TauCeti.subset_filledHull]
  -- Pick stub targets `b₀, b₁ ∈ U_int ∩ leftHalfPlane m` near `p₀, p₁`
  set p₀ : ℍ := geodesicLine m (-η)
  set p₁ : ℍ := geodesicLine m (L_m + η)
  have hfp₀ : f p₀ = p₀ := by
    simpa [p₀, fermiCoord_zero_snd] using
      hf_stubs (-η) (Or.inl ⟨by linarith, by linarith⟩) 0 ⟨by linarith, by linarith⟩
  have hfp₁ : f p₁ = p₁ := by
    simpa [p₁, fermiCoord_zero_snd] using
      hf_stubs (L_m + η) (Or.inr ⟨by linarith, by linarith⟩) 0 ⟨by linarith, by linarith⟩
  let kL : PSL(2, ℝ) := m * ((dilation (-η) : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ))
  let kR0 : PSL(2, ℝ) := m * ((dilation (L_m + η) : SL(2, ℝ)) : PSL(2, ℝ)) *
    ((rotation (-Real.pi / 4) : SL(2, ℝ)) : PSL(2, ℝ))
  let kR : PSL(2, ℝ) := kR0 * pslS
  have hkL_p₀ : p₀ ∈ Set.range (geodesicLine kL) := by
    have hnot : p₀ ∉ leftHalfPlane kL := by
      change geodesicLine m (-η) ∉ leftHalfPlane kL
      rw [← fermiCoord_zero_snd m (-η), ← fermiCoord_fst_gt_iff_mem_leftHalfPlane]
      exact lt_irrefl _
    have hcl : p₀ ∈ closure (leftHalfPlane kL) := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      refine ⟨fermiCoord m (-η + δ / 2, 0),
        (fermiCoord_fst_gt_iff_mem_leftHalfPlane m (-η) _ 0).mp (by linarith), ?_⟩
      rw [fermiCoord_zero_snd, (isometry_geodesicLine m).dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ)]; linarith
    exact (closure_leftHalfPlane kL ▸ hcl).resolve_left hnot
  have hkR_p₁ : p₁ ∈ Set.range (geodesicLine kR) := by
    have hnot : p₁ ∉ leftHalfPlane kR0 := by
      change geodesicLine m (L_m + η) ∉ leftHalfPlane kR0
      rw [← fermiCoord_zero_snd m (L_m + η), ← fermiCoord_fst_gt_iff_mem_leftHalfPlane]
      exact lt_irrefl _
    have hcl : p₁ ∈ closure (leftHalfPlane kR0) := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      refine ⟨fermiCoord m (L_m + η + δ / 2, 0),
        (fermiCoord_fst_gt_iff_mem_leftHalfPlane m (L_m + η) _ 0).mp (by linarith), ?_⟩
      rw [fermiCoord_zero_snd, (isometry_geodesicLine m).dist_eq, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ)]; linarith
    simpa [kR, range_geodesicLine_mul_pslS] using
      (closure_leftHalfPlane kR0 ▸ hcl).resolve_left hnot
  have hkR_iff : ∀ t r : ℝ, t < L_m + η ↔ fermiCoord m (t, r) ∈ leftHalfPlane kR := by
    intro t r
    rw [show leftHalfPlane kR = rightHalfPlane kR0 from leftHalfPlane_mul_pslS kR0]
    have hgt := fermiCoord_fst_gt_iff_mem_leftHalfPlane m (L_m + η) t r
    constructor
    · intro hlt
      have hnot_l : fermiCoord m (t, r) ∉ leftHalfPlane kR0 := fun h ↦ by linarith [hgt.mpr h]
      have hnot_on : fermiCoord m (t, r) ∉ Set.range (geodesicLine kR0) := fun hmem ↦ by
        have hcl : fermiCoord m (t, r) ∈ closure (leftHalfPlane kR0) := by
          rw [closure_leftHalfPlane kR0]; exact Or.inr hmem
        have hopen_lt : IsOpen {z : ℍ | ((fermiCoord m).symm z).1 < L_m + η} :=
          isOpen_Iio.preimage (continuous_fst.comp (fermiCoord m).symm.continuous)
        obtain ⟨w, hw_lt, hw_lh⟩ := mem_closure_iff.mp hcl _ hopen_lt (by simpa using hlt)
        rcases hp : (fermiCoord m).symm w with ⟨tw, rw'⟩
        have hweq : fermiCoord m (tw, rw') = w := by rw [← hp, Homeomorph.apply_symm_apply]
        rw [← hweq, ← fermiCoord_fst_gt_iff_mem_leftHalfPlane] at hw_lh
        simp [hp] at hw_lt; linarith
      rcases lt_trichotomy (sideForm kR0 (fermiCoord m (t, r) : ℂ)) 0 with h1 | h2 | h3
      · exact (hnot_l ((mem_leftHalfPlane_iff_sideForm_neg kR0 _).mpr h1)).elim
      · exact (hnot_on ((mem_range_geodesicLine_iff_sideForm_eq_zero kR0 _).mpr h2)).elim
      · exact (mem_rightHalfPlane_iff_sideForm_pos kR0 _).mpr h3
    · intro hrh
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt'
      · have hpre : IsOpen {s : ℝ | fermiCoord m (s, r) ∈ rightHalfPlane kR0} :=
          (isOpen_rightHalfPlane kR0).preimage
            ((fermiCoord m).continuous.comp (continuous_id.prodMk continuous_const))
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpre (L_m + η) hrh
        exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane kR0)
          (hball (by rw [mem_ball, Real.dist_eq]; simp [abs_of_pos (half_pos hδ)]; linarith))
          ((fermiCoord_fst_gt_iff_mem_leftHalfPlane m (L_m + η) (L_m + η + δ / 2) r).mp
            (by linarith))
      · exact Set.disjoint_left.mp (disjoint_rightHalfPlane_leftHalfPlane kR0) hrh (hgt.mp hgt')
  have hopen_zone₀ : IsOpen (kleinVal '' (fermiCoord m '' (Ioo (-w₀) 0 ×ˢ Ioo (-ε) ε))) := by
    have hkv : kleinVal = Subtype.val ∘ kleinHomeomorph := rfl
    rw [hkv, Set.image_comp]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ ((fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)))
  have hopen_zone₁ : IsOpen (kleinVal '' (fermiCoord m '' (Ioo L_m (L_m + w₀) ×ˢ Ioo (-ε) ε))) := by
    have hkv : kleinVal = Subtype.val ∘ kleinHomeomorph := rfl
    rw [hkv, Set.image_comp]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ ((fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)))
  obtain ⟨ρ₀', hρ₀', hbρ₀'⟩ := Metric.isOpen_iff.mp hopen_zone₀ (kleinVal p₀)
    ⟨p₀, ⟨(-η, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hε_pos⟩⟩,
      fermiCoord_zero_snd m (-η)⟩, rfl⟩
  obtain ⟨ρ₁', hρ₁', hbρ₁'⟩ := Metric.isOpen_iff.mp hopen_zone₁ (kleinVal p₁)
    ⟨p₁, ⟨(L_m + η, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, hε_pos⟩⟩,
      fermiCoord_zero_snd m (L_m + η)⟩, rfl⟩
  have hfin_G : {g : G | (g • mhat ∩ fR).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hmhat_cpt hfR_cpt).subset
      fun g hg ↦ by simpa [Set.not_disjoint_iff_nonempty_inter, Set.image_smul] using hg
  let G_fin : Finset G := hfin_G.toFinset
  let L_fin : Finset (ℂ × ℂ) := G_fin.image fun g ↦
    (kleinVal (g • geodesicLine m (-w₀)), kleinVal (g • geodesicLine m (L_m + w₀)))
  have hL_seg : ∀ g : G, segment ℝ (kleinVal (g • geodesicLine m (-w₀)))
      (kleinVal (g • geodesicLine m (L_m + w₀))) = kleinVal '' (g • mhat) := fun g ↦ by
    have h1 := image_kleinHomeomorph_geodesicSegment (g • geodesicLine m (-w₀))
      (g • geodesicLine m (L_m + w₀))
    change _ = (fun x : ℍ ↦ (kleinHomeomorph x : ℂ)) ''
      ((g : PSL(2, ℝ)) • seamArc m (-w₀) (L_m + w₀))
    rw [seamArc_eq_geodesicSegment m (by linarith), smul_geodesicSegment]; exact h1.symm
  have hL_nondeg : ∀ s ∈ L_fin, s.1 ≠ s.2 := by
    intro s hs; obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hs; intro hEq
    have := geodesicLine_injective m (MulAction.injective g
      (kleinHomeomorph.injective (Subtype.ext hEq)))
    linarith
  have hp_ne : kleinVal p₀ ≠ kleinVal p₁ := fun h ↦ by
    have := geodesicLine_injective m (kleinHomeomorph.injective (Subtype.ext h)); linarith
  have hother_cl_fin : IsClosed (⋃ g ∈ G_fin.erase 1, kleinVal '' (g • mhat)) :=
    (G_fin.erase 1).finite_toSet.isClosed_biUnion fun g _ ↦
      ((hmhat_cpt.image (continuous_const_smul g)).image
        (continuous_subtype_val.comp kleinHomeomorph.continuous)).isClosed
  have hmhat_eq : mhat = geodesicLine m '' Icc (-w₀) (L_m + w₀) := seamArc_def m (-w₀) (L_m + w₀)
  obtain ⟨r_o0, hr_o0, hbo0⟩ := Metric.isOpen_iff.mp hother_cl_fin.isOpen_compl (kleinVal p₀) (by
    intro h; simp only [mem_iUnion, Finset.mem_erase] at h
    rcases h with ⟨g, ⟨hg1, _⟩, z, hzg, hzEq⟩
    have hzp : z = p₀ := kleinHomeomorph.injective (Subtype.ext hzEq)
    exact Set.disjoint_left.mp (hm_disj g hg1) (hzp ▸ hzg)
      (hmhat_eq.symm ▸ ⟨-η, ⟨by linarith, by linarith⟩, rfl⟩))
  obtain ⟨r_o1, hr_o1, hbo1⟩ := Metric.isOpen_iff.mp hother_cl_fin.isOpen_compl (kleinVal p₁) (by
    intro h; simp only [mem_iUnion, Finset.mem_erase] at h
    rcases h with ⟨g, ⟨hg1, _⟩, z, hzg, hzEq⟩
    have hzp : z = p₁ := kleinHomeomorph.injective (Subtype.ext hzEq)
    exact Set.disjoint_left.mp (hm_disj g hg1) (hzp ▸ hzg)
      (hmhat_eq.symm ▸ ⟨L_m + η, ⟨by linarith, by linarith⟩, rfl⟩))
  set ρ₀ := min (min ρ₀' r_o0) (dist (kleinVal p₀) (kleinVal p₁) / 3)
  set ρ₁ := min (min ρ₁' r_o1) (dist (kleinVal p₀) (kleinVal p₁) / 3)
  have hρ₀ : 0 < ρ₀ := lt_min (lt_min hρ₀' hr_o0) (by positivity [dist_pos.mpr hp_ne])
  have hρ₁ : 0 < ρ₁ := lt_min (lt_min hρ₁' hr_o1) (by positivity [dist_pos.mpr hp_ne])
  have hcont_f0 : Continuous (fun δ : ℝ ↦ kleinVal (fermiCoord m (-η + δ, δ))) :=
    continuous_subtype_val.comp (kleinHomeomorph.continuous.comp ((fermiCoord m).continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_id)))
  obtain ⟨δ₀', hδ₀', hδ₀_ball⟩ := Metric.continuousAt_iff.mp (hcont_f0.continuousAt (x := 0)) ρ₀ hρ₀
  set δ₀ := min (min (δ₀' / 2) (η / 2)) (ε / 2)
  have hδ₀ : 0 < δ₀ := lt_min (lt_min (half_pos hδ₀') (half_pos hη)) (half_pos hε_pos)
  set b₀ : ℂ := kleinVal (fermiCoord m (-η + δ₀, δ₀))
  have hb₀_ball : b₀ ∈ ball (kleinVal p₀) ρ₀ := by
    have h0 : kleinVal (fermiCoord m (-η + 0, 0)) = kleinVal p₀ := by
      simp [p₀, fermiCoord_zero_snd]
    rw [mem_ball, ← h0]; refine hδ₀_ball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₀]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₀')
  have hb₀_lh : b₀ ∈ kleinVal '' leftHalfPlane m :=
    ⟨fermiCoord m (-η + δ₀, δ₀), (fermiCoord_mem_leftHalfPlane_iff m _ _).mpr hδ₀, rfl⟩
  have hb₀_kL : b₀ ∈ kleinVal '' leftHalfPlane kL :=
    ⟨fermiCoord m (-η + δ₀, δ₀),
      (fermiCoord_fst_gt_iff_mem_leftHalfPlane m (-η) _ _).mp (by linarith), rfl⟩
  have hseg₀_in : openSegment ℝ (kleinVal p₀) b₀ ∪ {b₀} ⊆ U_int := by
    have hsub_kL := openSegment_subset_kleinVal_leftHalfPlane (kleinHomeomorph p₀).2
      ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero kL p₀).mp hkL_p₀) hb₀_kL
    intro w hw
    have hwB : w ∈ ball (kleinVal p₀) ρ₀' :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) <|
        hw.elim (fun h ↦ (convex_ball (kleinVal p₀) ρ₀).segment_subset
          (mem_ball_self hρ₀) hb₀_ball (openSegment_subset_segment ℝ _ _ h))
          (fun h ↦ h ▸ hb₀_ball)
    obtain ⟨z, ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩, rfl⟩ := hbρ₀' hwB
    obtain ⟨z', hz', hz'Eq⟩ := hw.elim (fun h ↦ hsub_kL h) (fun h ↦ h ▸ hb₀_kL)
    have ht_gt : -η < t := (fermiCoord_fst_gt_iff_mem_leftHalfPlane m (-η) t r).mpr
      ((kleinHomeomorph.injective (Subtype.ext hz'Eq)) ▸ hz')
    rw [hU_int_eq]
    have hfz : f (fermiCoord m (t, r)) = fermiCoord m (t, r) :=
      hf_stubs t (Or.inl ⟨ht1.le, ht2.le⟩) r ⟨by linarith, by linarith⟩
    exact ⟨fermiCoord m (t, r), ⟨fermiCoord m (t, r),
      ⟨(t, r), ⟨⟨ht_gt, by linarith⟩, ⟨hr1, hr2⟩⟩, rfl⟩, hfz⟩, rfl⟩
  have hcont_f1 : Continuous (fun δ : ℝ ↦ kleinVal (fermiCoord m (L_m + η - δ, δ))) :=
    continuous_subtype_val.comp (kleinHomeomorph.continuous.comp ((fermiCoord m).continuous.comp
      ((continuous_const.sub continuous_id).prodMk continuous_id)))
  obtain ⟨δ₁', hδ₁', hδ₁_ball⟩ := Metric.continuousAt_iff.mp (hcont_f1.continuousAt (x := 0)) ρ₁ hρ₁
  set δ₁ := min (min (δ₁' / 2) (η / 2)) (ε / 2)
  have hδ₁ : 0 < δ₁ := lt_min (lt_min (half_pos hδ₁') (half_pos hη)) (half_pos hε_pos)
  set b₁ : ℂ := kleinVal (fermiCoord m (L_m + η - δ₁, δ₁))
  have hb₁_ball : b₁ ∈ ball (kleinVal p₁) ρ₁ := by
    have h0 : kleinVal (fermiCoord m (L_m + η - 0, 0)) = kleinVal p₁ := by
      simp [p₁, fermiCoord_zero_snd]
    rw [mem_ball, ← h0]; refine hδ₁_ball ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ₁]
    exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (half_lt_self hδ₁')
  have hb₁_lh : b₁ ∈ kleinVal '' leftHalfPlane m :=
    ⟨fermiCoord m (L_m + η - δ₁, δ₁), (fermiCoord_mem_leftHalfPlane_iff m _ _).mpr hδ₁, rfl⟩
  have hb₁_kR : b₁ ∈ kleinVal '' leftHalfPlane kR :=
    ⟨fermiCoord m (L_m + η - δ₁, δ₁), (hkR_iff _ _).mp (by linarith), rfl⟩
  have hseg₁_in : openSegment ℝ b₁ (kleinVal p₁) ∪ {b₁} ⊆ U_int := by
    have hsub_kR := openSegment_subset_kleinVal_leftHalfPlane (kleinHomeomorph p₁).2
      ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero kR p₁).mp hkR_p₁) hb₁_kR
    intro w hw
    have hwB : w ∈ ball (kleinVal p₁) ρ₁' :=
      ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) <|
        hw.elim (fun h ↦ (convex_ball (kleinVal p₁) ρ₁).segment_subset
          hb₁_ball (mem_ball_self hρ₁) (openSegment_subset_segment ℝ _ _ h))
          (fun h ↦ h ▸ hb₁_ball)
    obtain ⟨z, ⟨⟨t, r⟩, ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩, rfl⟩, rfl⟩ := hbρ₁' hwB
    obtain ⟨z', hz', hz'Eq⟩ :=
      hw.elim (fun h ↦ hsub_kR (openSegment_symm ℝ b₁ (kleinVal p₁) ▸ h)) (fun h ↦ h ▸ hb₁_kR)
    have ht_lt : t < L_m + η := (hkR_iff t r).mpr
      ((kleinHomeomorph.injective (Subtype.ext hz'Eq)) ▸ hz')
    rw [hU_int_eq]
    have hfz : f (fermiCoord m (t, r)) = fermiCoord m (t, r) :=
      hf_stubs t (Or.inr ⟨ht1.le, ht2.le⟩) r ⟨by linarith, by linarith⟩
    exact ⟨fermiCoord m (t, r), ⟨fermiCoord m (t, r),
      ⟨(t, r), ⟨⟨by linarith, ht_lt⟩, ⟨hr1, hr2⟩⟩, rfl⟩, hfz⟩, rfl⟩
  have hseg_disj : Disjoint (segment ℝ (kleinVal p₀) b₀) (segment ℝ b₁ (kleinVal p₁)) := by
    rw [Set.disjoint_left]; intro w h0 h1
    have hd0 : dist w (kleinVal p₀) < dist (kleinVal p₀) (kleinVal p₁) / 3 :=
      lt_of_lt_of_le (mem_ball.mp ((convex_ball (kleinVal p₀) ρ₀).segment_subset
        (mem_ball_self hρ₀) hb₀_ball h0)) (min_le_right _ _)
    have hd1 : dist w (kleinVal p₁) < dist (kleinVal p₀) (kleinVal p₁) / 3 :=
      lt_of_lt_of_le (mem_ball.mp ((convex_ball (kleinVal p₁) ρ₁).segment_subset
        hb₁_ball (mem_ball_self hρ₁) h1)) (min_le_right _ _)
    have htri := dist_triangle (kleinVal p₀) w (kleinVal p₁)
    rw [dist_comm (kleinVal p₀) w] at htri; linarith [dist_pos.mpr hp_ne]
  have hseg₀_L : ∀ s ∈ L_fin,
      Disjoint (openSegment ℝ (kleinVal p₀) b₀ ∪ {b₀}) (segment ℝ s.1 s.2) := by
    intro s hs; obtain ⟨g, hgG, rfl⟩ := Finset.mem_image.mp hs
    rw [hL_seg g, Set.disjoint_left]; intro w hw hwg
    by_cases hg1 : g = 1
    · subst hg1
      have hsub_lh := openSegment_subset_kleinVal_leftHalfPlane (kleinHomeomorph p₀).2
        ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero m p₀).mp ⟨-η, rfl⟩) hb₀_lh
      obtain ⟨z₁, hz₁, hz₁Eq⟩ := hw.elim (fun h ↦ hsub_lh h) (fun h ↦ h ▸ hb₀_lh)
      rw [one_smul, hmhat_eq] at hwg
      obtain ⟨z₂, ⟨t, -, rfl⟩, hz₂Eq⟩ := hwg
      exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine m)
        ((kleinHomeomorph.injective (Subtype.ext (hz₁Eq.trans hz₂Eq.symm))) ▸ hz₁) ⟨t, rfl⟩
    · have hwB : w ∈ ball (kleinVal p₀) r_o0 :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) <|
          hw.elim (fun h ↦ (convex_ball (kleinVal p₀) ρ₀).segment_subset
            (mem_ball_self hρ₀) hb₀_ball (openSegment_subset_segment ℝ _ _ h))
            (fun h ↦ h ▸ hb₀_ball)
      exact hbo0 hwB (Set.mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hg1, hgG⟩, hwg⟩)
  have hseg₁_L : ∀ s ∈ L_fin,
      Disjoint (openSegment ℝ b₁ (kleinVal p₁) ∪ {b₁}) (segment ℝ s.1 s.2) := by
    intro s hs; obtain ⟨g, hgG, rfl⟩ := Finset.mem_image.mp hs
    rw [hL_seg g, Set.disjoint_left]; intro w hw hwg
    by_cases hg1 : g = 1
    · subst hg1
      have hsub_lh := openSegment_subset_kleinVal_leftHalfPlane (kleinHomeomorph p₁).2
        ((mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero m p₁).mp ⟨L_m + η, rfl⟩) hb₁_lh
      obtain ⟨z₁, hz₁, hz₁Eq⟩ :=
        hw.elim (fun h ↦ hsub_lh (openSegment_symm ℝ b₁ (kleinVal p₁) ▸ h)) (fun h ↦ h ▸ hb₁_lh)
      rw [one_smul, hmhat_eq] at hwg
      obtain ⟨z₂, ⟨t, -, rfl⟩, hz₂Eq⟩ := hwg
      exact Set.disjoint_left.mp (disjoint_leftHalfPlane_range_geodesicLine m)
        ((kleinHomeomorph.injective (Subtype.ext (hz₁Eq.trans hz₂Eq.symm))) ▸ hz₁) ⟨t, rfl⟩
    · have hwB : w ∈ ball (kleinVal p₁) r_o1 :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) <|
          hw.elim (fun h ↦ (convex_ball (kleinVal p₁) ρ₁).segment_subset
            hb₁_ball (mem_ball_self hρ₁) (openSegment_subset_segment ℝ _ _ h))
            (fun h ↦ h ▸ hb₁_ball)
      exact hbo1 hwB (Set.mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hg1, hgG⟩, hwg⟩)
  have hb₀_in : b₀ ∈ U_int := hseg₀_in (Or.inr rfl)
  have hb₁_in : b₁ ∈ U_int := hseg₁_in (Or.inr rfl)
  have hb₀₁_ne : b₀ ≠ b₁ := fun h ↦
    Set.disjoint_left.mp hseg_disj (right_mem_segment ℝ (kleinVal p₀) b₀)
      (h ▸ left_mem_segment ℝ b₁ (kleinVal p₁))
  obtain ⟨P, hPs, hP0, hP1, hPtr, -, hP_cr, hP_fin, hP_vert⟩ :=
    exists_simple_polygonalPath_transverse_vertices hU_open hU_conn hb₀_in hb₁_in hb₀₁_ne
      L_fin hL_nondeg
      (fun s hs hmem ↦ Set.disjoint_left.mp (hseg₀_L s hs) (Or.inr rfl) hmem)
      (fun s hs hmem ↦ Set.disjoint_left.mp (hseg₁_L s hs) (Or.inr rfl) hmem)
  have hp₀_J : kleinVal p₀ ∈ J_R := ⟨(0, ⟨1/2, by norm_num, by norm_num⟩),
    by rw [TauCeti.mem_unitSquareBoundary_iff]; exact Or.inl rfl, by
      simp only [φ_R, rectMap, Set.Icc.coe_zero, zero_mul, add_zero]
      have : -ε + 2 * ε * (1 / 2 : ℝ) = 0 := by ring
      rw [this, fermiCoord_zero_snd, hfp₀]⟩
  have hp₁_J : kleinVal p₁ ∈ J_R := ⟨(1, ⟨1/2, by norm_num, by norm_num⟩),
    by rw [TauCeti.mem_unitSquareBoundary_iff]; exact Or.inr (Or.inl rfl), by
      simp only [φ_R, rectMap, Set.Icc.coe_one, one_mul]
      have h1 : -η + (L_m + 2 * η) = L_m + η := by ring
      have h2 : -ε + 2 * ε * (1 / 2 : ℝ) = 0 := by ring
      rw [h1, h2, fermiCoord_zero_snd, hfp₁]⟩
  obtain ⟨α_poly, hα_inj, hα_int, ⟨r₀, hr₀, hstub₀⟩, ⟨r₁, hr₁, hstub₁⟩, hα_fin, hα_loc⟩ :=
    exists_shortcut_polygonalPath
      (fun h ↦ Set.disjoint_left.mp hpart.2 h hp₀_J)
      (fun h ↦ Set.disjoint_left.mp hpart.2 h hp₁_J)
      hb₀_in hb₁_in hseg₀_in hseg₁_in hseg_disj L_fin hseg₀_L hseg₁_L
      P hPs hP0 hP1 hPtr hP_cr hP_fin hP_vert
  -- Apply Jordan-disk crosscut isotopy on `D_R = filledHull J_R`
  let α_orig : I → ℂ := fun t ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))
  have hα_orig_cont : Continuous α_orig :=
    continuous_subtype_val.comp (kleinHomeomorph.continuous.comp
      (f.continuous.comp (continuous_seamParam m (-η) (L_m + η))))
  have hα_orig_inj : Injective α_orig := fun t₁ t₂ h ↦
    injective_seamParam m (by linarith) (f.injective (kleinHomeomorph.injective (Subtype.ext h)))
  have hα_orig0 : α_orig 0 = kleinVal p₀ := by
    simp only [α_orig, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero, p₀, hfp₀]
  have hα_orig1 : α_orig 1 = kleinVal p₁ := by
    simp only [α_orig, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel, p₁, hfp₁]
  have hα_orig_int : α_orig '' Ioo (0 : I) 1 ⊆ TauCeti.filledHull J_R \ J_R := by
    rw [← hU_eq_filled, hU_int_eq]
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : (0 : ℝ) < t := ht.1
    have ht2 : (t : ℝ) < 1 := ht.2
    refine ⟨f (seamParam m (-η) (L_m + η) t), ⟨seamParam m (-η) (L_m + η) t,
      ⟨(-η + (t : ℝ) * (L_m + η - -η), 0), ⟨⟨by nlinarith, by nlinarith⟩,
        ⟨by linarith, hε_pos⟩⟩, (seamParam_def m (-η) (L_m + η) t).symm ▸ fermiCoord_zero_snd m _⟩,
      rfl⟩, rfl⟩
  obtain ⟨Φ_D, hΦ_D_fix, hΦ_D_map⟩ :=
    TauCeti.exists_ambientIsotopy_filledHull_crosscut_rel_boundary hJ_R_jc
      hα_orig_cont hα_orig_inj α_poly.continuous hα_inj
      (hα_orig0.trans α_poly.source.symm) (hα_orig1.trans α_poly.target.symm)
      (hα_orig0.symm ▸ hp₀_J) (hα_orig1.symm ▸ hp₁_J) hα_orig_int (hU_eq_filled ▸ hα_int)
  -- Pull back to `fR ⊆ ℍ` from `filledHull J_R`, extend to `ℍ`, and extend `G`-equivariantly
  have hD_R_sub_ball : TauCeti.filledHull J_R ⊆ ball (0 : ℂ) 1 := by
    rw [← hD_eq_filled, hD_R_eq]; rintro _ ⟨z, -, rfl⟩; exact (kleinHomeomorph z).2
  let ι : TauCeti.filledHull J_R → ℍ := fun w ↦ kleinHomeomorph.symm ⟨w.1, hD_R_sub_ball w.2⟩
  have hι_cont : Continuous ι :=
    kleinHomeomorph.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hι_inj : Injective ι := fun w₁ w₂ h ↦
    Subtype.ext (congrArg (Subtype.val : ball (0 : ℂ) 1 → ℂ) (kleinHomeomorph.symm.injective h))
  have hι_rng : Set.range ι = fR := by
    ext z; simp only [mem_range, ι]; constructor
    · rintro ⟨w, rfl⟩
      have hw : w.1 ∈ kleinVal '' fR := hD_R_eq ▸ (hD_eq_filled.symm ▸ w.2)
      obtain ⟨y, hy, hyEq⟩ := hw
      have : kleinHomeomorph.symm ⟨w.1, hD_R_sub_ball w.2⟩ = y :=
        kleinHomeomorph.injective (Subtype.ext (by simp [← hyEq, kleinVal_def]))
      exact this ▸ hy
    · intro hz
      refine ⟨⟨kleinVal z, hD_eq_filled ▸ hD_R_eq ▸ ⟨z, hz, rfl⟩⟩, ?_⟩
      exact kleinHomeomorph.injective (Subtype.ext (by simp [kleinVal_def]))
  let B_D : Set (TauCeti.filledHull J_R) := {w | (w : ℂ) ∈ J_R}
  have hι_open : IsOpen (ι '' B_Dᶜ) := by
    have heq : ι '' B_Dᶜ = f '' (fermiCoord m '' (Ioo (-η) (L_m + η) ×ˢ Ioo (-ε) ε)) := by
      ext z; simp only [mem_image, mem_compl_iff, B_D, Set.mem_ofPred_eq, ι]; constructor
      · rintro ⟨w, hwJ, rfl⟩
        have hwU : w.1 ∈ U_int := hU_eq_filled ▸ ⟨w.2, hwJ⟩
        rw [hU_int_eq] at hwU; obtain ⟨y, hy, hyEq⟩ := hwU
        have : kleinHomeomorph.symm ⟨w.1, hD_R_sub_ball w.2⟩ = y :=
          kleinHomeomorph.injective (Subtype.ext (by simp [← hyEq, kleinVal_def]))
        exact this ▸ hy
      · intro hz
        have hzU : kleinVal z ∈ U_int := hU_int_eq ▸ ⟨z, hz, rfl⟩
        have hzF : kleinVal z ∈ TauCeti.filledHull J_R := (hU_eq_filled ▸ hzU).1
        refine ⟨⟨kleinVal z, hzF⟩, (hU_eq_filled ▸ hzU).2,
          kleinHomeomorph.injective (Subtype.ext (by simp [kleinVal_def]))⟩
    rw [heq]; exact f.isOpenMap _ ((fermiCoord m).isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo))
  let _ : CompactSpace (TauCeti.filledHull J_R) :=
    isCompact_iff_compactSpace.mp hJ_R_jc.isCompact_filledHull
  let Φ_H : TauCeti.AmbientIsotopy ℍ :=
    extendAmbientIsotopyFromCompact (B := B_D) ι hι_cont hι_inj hι_open Φ_D hΦ_D_fix
  have hΦ_H_fix : ∀ (s : I) (z : ℍ), z ∉ fR → Φ_H.toContinuousMap (s, z) = z := fun s z hz ↦
    extendAmbientIsotopyFromCompact_apply_out (B := B_D) ι hι_cont hι_inj hι_open Φ_D hΦ_D_fix s
      (by rwa [hι_rng])
  let Φ : TauCeti.AmbientIsotopy ℍ :=
    disjointTranslatesEquivariantIsotopy G hfR_cpt hfR_disj Φ_H hΦ_H_fix
  have hΦ_eq : IsEquivariantAmbientIsotopy G Φ :=
    disjointTranslatesEquivariantIsotopy_isEquivariant G hfR_cpt hfR_disj Φ_H hΦ_H_fix
  have hΦ_out : ∀ (s : I) (z : ℍ), z ∉ interior P_ext → Φ.toContinuousMap (s, z) = z := by
    intro s z hz
    refine disjointTranslatesEquivariantIsotopy_apply_not_mem G hfR_cpt hfR_disj Φ_H hΦ_H_fix s ?_
    rw [Set.mem_iUnion]; rintro ⟨g, w, hw, rfl⟩
    exact hz (hint_inv g ▸ ⟨w, hfR_int hw, rfl⟩)
  have hΦ_M : ∀ (s : I) (z : ℍ), z ∈ M → Φ.toContinuousMap (s, z) = z := by
    intro s z hz
    refine disjointTranslatesEquivariantIsotopy_apply_not_mem G hfR_cpt hfR_disj Φ_H hΦ_H_fix s ?_
    rw [Set.mem_iUnion]; rintro ⟨g, w, hw, rfl⟩
    have hwM : w ∈ M := by
      have : g⁻¹ • (g • w) ∈ g⁻¹ • M := ⟨g • w, hz, rfl⟩
      rwa [inv_smul_smul, hM_inv g⁻¹] at this
    exact Set.disjoint_left.mp hfR_M hw hwM
  have hΦ_stubs : ∀ (s : I) (t : ℝ), t ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) →
      Φ.toContinuousMap (s, geodesicLine m t) = geodesicLine m t := by
    intro s t ht
    have hft : f (geodesicLine m t) = geodesicLine m t := by
      rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simpa [fermiCoord_zero_snd] using
          hf_stubs t (Or.inl ⟨h1, by linarith⟩) 0 ⟨by linarith, by linarith⟩
      · simpa [fermiCoord_zero_snd] using
          hf_stubs t (Or.inr ⟨by linarith, h2⟩) 0 ⟨by linarith, by linarith⟩
    by_cases hmem : geodesicLine m t ∈ ⋃ g : G, g • fR
    · rw [Set.mem_iUnion] at hmem; obtain ⟨g, w, ⟨x, hxR, rfl⟩, hEq⟩ := hmem
      have hg1 : g = 1 := by
        by_contra hne
        have hfx : f (g • x) = geodesicLine m t := by rw [hf_eq]; exact hEq
        have hgx : g • x = geodesicLine m t := f.injective (hfx.trans hft.symm)
        have hx_in : x ∈ g⁻¹ • mhat := ⟨geodesicLine m t,
          hmhat_eq.symm ▸
            ⟨t, ht.elim (fun h ↦ ⟨h.1, by linarith [h.2]⟩) (fun h ↦ ⟨by linarith [h.1], h.2⟩), rfl⟩,
          by dsimp only; rw [← hgx, inv_smul_smul]⟩
        exact Set.disjoint_left.mp (hR_other g⁻¹ (inv_ne_one.mpr hne)) hxR hx_in
      subst hg1
      have hgt_in : geodesicLine m t ∈ fR := ⟨x, hxR, by simpa using hEq⟩
      have hx_eq : x = geodesicLine m t := f.injective (by simpa [hft] using hEq)
      have ht_end : t = -η ∨ t = L_m + η := by
        obtain ⟨⟨t', r'⟩, ⟨⟨ht1, ht2⟩, _⟩, hfx'⟩ := hx_eq ▸ hxR
        have hpair := (fermiCoord m).injective (hfx'.trans (fermiCoord_zero_snd m t).symm)
        have htt : t' = t := congrArg Prod.fst hpair
        rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Or.inl (le_antisymm h2 (htt ▸ ht1))
        · exact Or.inr (le_antisymm (htt ▸ ht2) h1)
      rw [disjointTranslatesEquivariantIsotopy_apply_mem G hfR_cpt hfR_disj Φ_H hΦ_H_fix s hgt_in]
      let u_t : TauCeti.filledHull J_R :=
        ⟨kleinVal (geodesicLine m t), hD_eq_filled ▸ hD_R_eq ▸ ⟨geodesicLine m t, hgt_in, rfl⟩⟩
      have hu_val : ι u_t = geodesicLine m t :=
        kleinHomeomorph.injective (Subtype.ext (by simp [ι, u_t, kleinVal_def]))
      have hu_B : u_t ∈ B_D := by
        change kleinVal (geodesicLine m t) ∈ J_R
        rcases ht_end with rfl | rfl
        · exact hp₀_J
        · exact hp₁_J
      rw [← hu_val, extendAmbientIsotopyFromCompact_apply_in (B := B_D) ι hι_cont hι_inj hι_open
        Φ_D hΦ_D_fix s u_t, hΦ_D_fix s u_t hu_B]
    · exact disjointTranslatesEquivariantIsotopy_apply_not_mem G hfR_cpt hfR_disj Φ_H
        hΦ_H_fix s hmem
  -- Verify `IsTransverseSeamMap` for `f' := f.trans Φ.finalHomeomorph`
  let f' : ℍ ≃ₜ ℍ := f.trans Φ.finalHomeomorph
  have hΦ1_eq : ∀ (g : G) (z : ℍ), Φ.finalHomeomorph (g • z) = g • Φ.finalHomeomorph z := by
    intro g z
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      (isEquivariantAmbientIsotopy_def G Φ).mp hΦ_eq 1 g z,
      ← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
  have hf'_α : ∀ t : I, kleinVal (f' (seamParam m (-η) (L_m + η) t)) = α_poly t := by
    intro t
    have hmem : f (seamParam m (-η) (L_m + η) t) ∈ fR :=
      ⟨seamParam m (-η) (L_m + η) t, ⟨(-η + (t : ℝ) * (L_m + η - -η), 0),
        ⟨⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, ⟨by linarith, hε_pos.le⟩⟩,
        (seamParam_def m (-η) (L_m + η) t).symm ▸ fermiCoord_zero_snd m _⟩, rfl⟩
    let u_t : TauCeti.filledHull J_R :=
      ⟨α_orig t, hD_eq_filled ▸ hD_R_eq ▸ ⟨_, hmem, rfl⟩⟩
    have hu_val : ι u_t = f (seamParam m (-η) (L_m + η) t) :=
      kleinHomeomorph.injective (Subtype.ext (by simp [ι, u_t, α_orig, kleinVal_def]))
    change kleinVal (Φ.finalHomeomorph (f (seamParam m (-η) (L_m + η) t))) = α_poly t
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      disjointTranslatesEquivariantIsotopy_apply_mem G hfR_cpt hfR_disj Φ_H hΦ_H_fix 1 hmem,
      ← hu_val, extendAmbientIsotopyFromCompact_apply_in (B := B_D) ι hι_cont hι_inj hι_open
        Φ_D hΦ_D_fix 1 u_t]
    have hkv : kleinVal (ι (Φ_D.toContinuousMap (1, u_t))) =
        (Φ_D.finalHomeomorph u_t : ℂ) := by
      simp [ι, kleinVal_def, TauCeti.AmbientIsotopy.finalHomeomorph_apply,
        TauCeti.AmbientIsotopy.final_apply]
    rw [hkv]
    exact hΦ_D_map t u_t.2
  have hrng_eq : Set.range (kleinVal ∘ fun t : I ↦ f' (seamParam m (-η) (L_m + η) t)) =
      Set.range α_poly := by
    ext w; simp only [mem_range, Function.comp_apply, hf'_α]
  refine ⟨Φ, hΦ_eq, hΦ_out, hΦ_M, hΦ_stubs, ?_⟩
  rw [isTransverseSeamMap_def]
  refine ⟨fun g z ↦ by simp [hf_eq, hΦ1_eq],
    fun z hz ↦ by
      simp only [Homeomorph.trans_apply, hf_out z hz]
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact hΦ_out 1 z hz,
    fun z hz ↦ by
      simp only [Homeomorph.trans_apply, hf_M z hz]
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact hΦ_M 1 z hz,
    fun t ht ↦ by
      have hft : f (geodesicLine m t) = geodesicLine m t := by
        rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simpa [fermiCoord_zero_snd] using
            hf_stubs t (Or.inl ⟨h1, by linarith⟩) 0 ⟨by linarith, by linarith⟩
        · simpa [fermiCoord_zero_snd] using
            hf_stubs t (Or.inr ⟨by linarith, h2⟩) 0 ⟨by linarith, by linarith⟩
      simp only [Homeomorph.trans_apply, hft]
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      exact hΦ_stubs 1 t ht,
    ⟨b₀, (kleinHomeomorph _).2, r₀, hr₀,
      (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos m _).mp
        ((fermiCoord_mem_leftHalfPlane_iff m _ _).mpr hδ₀), by rwa [hrng_eq]⟩,
    ⟨b₁, (kleinHomeomorph _).2, r₁, hr₁,
      (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos m _).mp
        ((fermiCoord_mem_leftHalfPlane_iff m _ _).mpr hδ₁), by rwa [hrng_eq]⟩,
    ?_, ?_⟩
  · -- Finite crossings on `Ioo 0 1`
    have hsub_fin : {t : I | t ∈ Ioo (0 : I) 1 ∧
        ∃ g : G, f' (seamParam m (-η) (L_m + η) t) ∈ g • mhat} ⊆
        ⋃ s ∈ L_fin, α_poly ⁻¹' (α_poly '' Ioo (0 : I) 1 ∩ segment ℝ s.1 s.2) := by
      intro t ⟨ht, g, hgm⟩
      have hmem_fR : f' (seamParam m (-η) (L_m + η) t) ∈ fR := by
        have hw : α_poly t ∈ D_R := hpart.1 ▸ Or.inl (hα_int ⟨t, ht, rfl⟩)
        rw [hD_R_eq] at hw; obtain ⟨z, hz, hzEq⟩ := hw
        have : z = f' (seamParam m (-η) (L_m + η) t) :=
          kleinHomeomorph.injective (Subtype.ext (hzEq.trans (hf'_α t).symm))
        exact this ▸ hz
      have hgG : g ∈ G_fin := hfin_G.mem_toFinset.mpr ⟨_, hgm, hmem_fR⟩
      refine Set.mem_iUnion₂.mpr ⟨(kleinVal (g • geodesicLine m (-w₀)),
        kleinVal (g • geodesicLine m (L_m + w₀))), Finset.mem_image.mpr ⟨g, hgG, rfl⟩, ?_⟩
      refine ⟨⟨t, ht, rfl⟩, ?_⟩
      rw [hL_seg g, ← hf'_α t]; exact ⟨_, hgm, rfl⟩
    exact (L_fin.finite_toSet.biUnion fun s hs ↦
      (hα_fin s hs).preimage hα_inj.injOn).subset hsub_fin
  · -- Local transverse straight segment at every interior crossing
    intro t ht g hgm
    have hmem_fR : f' (seamParam m (-η) (L_m + η) t) ∈ fR := by
      have hw : α_poly t ∈ D_R := hpart.1 ▸ Or.inl (hα_int ⟨t, ht, rfl⟩)
      rw [hD_R_eq] at hw; obtain ⟨z, hz, hzEq⟩ := hw
      exact (kleinHomeomorph.injective (Subtype.ext (hzEq.trans (hf'_α t).symm))) ▸ hz
    have hgG : g ∈ G_fin := hfin_G.mem_toFinset.mpr ⟨_, hgm, hmem_fR⟩
    set s_g : ℂ × ℂ :=
      (kleinVal (g • geodesicLine m (-w₀)), kleinVal (g • geodesicLine m (L_m + w₀)))
    have hs_mem : s_g ∈ L_fin := Finset.mem_image.mpr ⟨g, hgG, rfl⟩
    have htS : α_poly t ∈ segment ℝ s_g.1 s_g.2 := by
      rw [hL_seg g, ← hf'_α t]; exact ⟨_, hgm, rfl⟩
    obtain ⟨r, hr, u, v, huU, hvU, hcru, hcrv, hloc⟩ := hα_loc s_g hs_mem t ht htS
    have hU_ball : U_int ⊆ ball (0 : ℂ) 1 := by
      rintro _ ⟨p, -, rfl⟩; exact (kleinHomeomorph _).2
    have hchord_eq : kleinVal '' ((g : PSL(2, ℝ)) • Set.range (geodesicLine m)) =
        openSegment ℝ (chordStart ((g : PSL(2, ℝ)) * m)) (chordEnd ((g : PSL(2, ℝ)) * m)) := by
      change (fun x : ℍ ↦ (kleinHomeomorph x : ℂ)) ''
        ((g : PSL(2, ℝ)) • Set.range (geodesicLine m)) = _
      rw [smul_geodesicLine_range]; exact image_kleinHomeomorph_range_geodesicLine _
    have hs1_open : s_g.1 ∈ openSegment ℝ (chordStart ((g : PSL(2, ℝ)) * m))
        (chordEnd ((g : PSL(2, ℝ)) * m)) :=
      hchord_eq ▸ ⟨(g : PSL(2, ℝ)) • geodesicLine m (-w₀),
        ⟨geodesicLine m (-w₀), ⟨-w₀, rfl⟩, rfl⟩, rfl⟩
    have hs2_open : s_g.2 ∈ openSegment ℝ (chordStart ((g : PSL(2, ℝ)) * m))
        (chordEnd ((g : PSL(2, ℝ)) * m)) :=
      hchord_eq ▸ ⟨(g : PSL(2, ℝ)) • geodesicLine m (L_m + w₀),
        ⟨geodesicLine m (L_m + w₀), ⟨L_m + w₀, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨c, hc0, hc_eq⟩ := cross2_sub_chord_eq hs1_open hs2_open (hL_nondeg s_g hs_mem)
    rw [hf'_α t, hrng_eq]
    rcases lt_or_gt_of_ne hc0 with hc_neg | hc_pos
    · refine ⟨r, hr, v, u, hU_ball hvU, hU_ball huU, ?_, ?_, by rwa [segment_symm]⟩
      · exact lt_of_not_ge fun hge ↦
          not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hc_neg.le hge) (hc_eq v ▸ hcrv)
      · exact lt_of_not_ge fun hle ↦
          not_lt_of_ge (mul_nonneg_of_nonpos_of_nonpos hc_neg.le hle) (hc_eq u ▸ hcru)
    · refine ⟨r, hr, u, v, hU_ball huU, hU_ball hvU, ?_, ?_, hloc⟩
      · exact lt_of_not_ge fun hge ↦
          not_lt_of_ge (mul_nonneg hc_pos.le hge) (hc_eq u ▸ hcru)
      · exact lt_of_not_ge fun hle ↦
          not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hc_pos.le hle) (hc_eq v ▸ hcrv)

end SeamPolygonalization

end TauCeti.UpperHalfPlane

end
