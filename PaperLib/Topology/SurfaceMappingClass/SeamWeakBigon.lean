module

public import PaperLib.Topology.SurfaceMappingClass.SeamCollar
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.LocallyConvex.Separation
import PaperLib.Topology.SurfaceMappingClass.PlanarBigon
import PaperLib.Topology.SurfaceMappingClass.WeakBigon
import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Weak Seam Bigons and Minimal Bigon Existence

This module defines weak bigons for a transverse orthogeodesic seam map
`IsTransverseSeamMap G P_ext M m L_m w₀ η f` and proves the existence of a `≺`-minimal weak
seam bigon whenever interior seam crossings exist:

- `TauCeti.UpperHalfPlane.seamCrossings`: interior crossing parameters `t ∈ Ioo (0 : I) 1`.
- `TauCeti.UpperHalfPlane.filledHull_subset_of_convex_isOpen`: planar filled hull stays inside
  any open convex superset.
- `TauCeti.UpperHalfPlane.seamBigonBoundary`, `seamBigonDisk`, `seamBigonDiskH`,
  `IsSeamWeakBigon`: planar and hyperbolic weak seam bigons.
- `TauCeti.UpperHalfPlane.seamBigon_jordan_and_compact`: every weak seam bigon bounds a compact
  Jordan disk inside `interior P_ext \ M`.
- `TauCeti.UpperHalfPlane.exists_minimal_seamWeakBigon`: extracts a `≺`-minimal weak seam bigon.
-/

public section

noncomputable section

open Filter Function Metric Set Topology UpperHalfPlane
open scoped MatrixGroups OnePoint Pointwise Real unitInterval

namespace TauCeti.UpperHalfPlane

/-! ### 1. Seam Crossings, Convex Filled Hull, and Weak Seam Bigons -/

section SeamWeakBigonSetup

/-- The set of interior parameters `t ∈ Ioo (0 : I) 1` at which `f (seamParam m (-η) (L_m + η) t)`
crosses some `G`-translate of `seamArc m (-w₀) (L_m + w₀)`. -/
@[expose] def seamCrossings (G : Subgroup PSL(2, ℝ)) (m : PSL(2, ℝ)) (L_m w₀ η : ℝ)
    (f : ℍ ≃ₜ ℍ) : Set I :=
  {t : I | t ∈ Ioo (0 : I) 1 ∧
    ∃ g : G, f (seamParam m (-η) (L_m + η) t) ∈ g • seamArc m (-w₀) (L_m + w₀)}

/-- Unfolding lemma for `seamCrossings`. -/
theorem seamCrossings_def (G : Subgroup PSL(2, ℝ)) (m : PSL(2, ℝ)) (L_m w₀ η : ℝ) (f : ℍ ≃ₜ ℍ) :
    seamCrossings G m L_m w₀ η f = {t : I | t ∈ Ioo (0 : I) 1 ∧
      ∃ g : G, f (seamParam m (-η) (L_m + η) t) ∈ g • seamArc m (-w₀) (L_m + w₀)} := by rfl

/-- The planar filled hull of a compact subset of an open convex set `V ⊆ ℂ` lies inside `V`. -/
theorem filledHull_subset_of_convex_isOpen {V K : Set ℂ} (hV_open : IsOpen V)
    (hV_conv : Convex ℝ V) (hK_cpt : IsCompact K) (hKV : K ⊆ V) :
    TauCeti.filledHull K ⊆ V := by
  intro z hz
  by_contra hzV
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀K⟩
  · rw [TauCeti.filledHull_empty] at hz; exact hz
  have hx₀V : x₀ ∈ V := hKV hx₀K
  obtain ⟨L, hL⟩ := _root_.geometric_hahn_banach_open_point hV_conv hV_open hzV
  let H : Set ℂ := {w : ℂ | L z ≤ L w}
  have hH_conv : Convex ℝ H := fun a ha b hb u v hu hv huv ↦ by
    change L z ≤ L (u • a + v • b)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have ha' : L z ≤ L a := ha; have hb' : L z ≤ L b := hb
    calc L z = (u + v) * L z := by rw [huv, one_mul]
      _ = u * L z + v * L z := add_mul u v (L z)
      _ ≤ u * L a + v * L b :=
        add_le_add (mul_le_mul_of_nonneg_left ha' hu) (mul_le_mul_of_nonneg_left hb' hv)
  have hH_cc : H ⊆ connectedComponentIn Kᶜ z :=
    hH_conv.isPreconnected.subset_connectedComponentIn (show L z ≤ L z from le_rfl)
      fun w hw hwK ↦ not_lt_of_ge (show L z ≤ L w from hw) (hL w (hKV hwK))
  have hLx_lt : L x₀ < L z := hL x₀ hx₀V
  have hdx_ne : z - x₀ ≠ 0 := fun h ↦ hLx_lt.ne (congrArg L (sub_eq_zero.mp h)).symm
  have hH_unbdd : ¬ Bornology.IsBounded H := fun hbdd ↦ by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hnd : 0 < ‖z - x₀‖ := norm_pos_iff.mpr hdx_ne
    set t : ℝ := (|C| + ‖z‖ + 1) / ‖z - x₀‖
    have ht_pos : 0 < t := div_pos (by positivity) hnd
    let w : ℂ := z + t • (z - x₀)
    have hwH : w ∈ H := by
      change L z ≤ L (z + t • (z - x₀))
      rw [map_add, map_smul, map_sub, smul_eq_mul]
      nlinarith
    have hwn : ‖w‖ ≤ C := hC w hwH
    have htri : t * ‖z - x₀‖ ≤ ‖w‖ + ‖z‖ := by
      have h1 : t • (z - x₀) = w - z := by simp [w]
      have h2 := norm_sub_le w z
      rw [← h1, norm_smul, Real.norm_of_nonneg ht_pos.le] at h2; exact h2
    have htmul : t * ‖z - x₀‖ = |C| + ‖z‖ + 1 := div_mul_cancel₀ _ hnd.ne'
    linarith [le_abs_self C]
  exact hH_unbdd ((TauCeti.isBounded_filledHull.mpr hK_cpt.isBounded).subset
    (hH_cc.trans fun _ hw ↦ (TauCeti.mem_filledHull_iff_of_mem_connectedComponentIn hw).mpr hz))

/-- Clamp a real number into the unit interval `I`. -/
@[expose] def clampUnit (t : ℝ) : I :=
  ⟨max 0 (min 1 t), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- Unfolding lemma for `clampUnit`. -/
theorem clampUnit_val (t : ℝ) : (clampUnit t : ℝ) = max 0 (min 1 t) := by rfl

/-- `clampUnit` is continuous. -/
theorem continuous_clampUnit : Continuous clampUnit :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- `clampUnit` acts as the identity on `Icc (0 : ℝ) 1`. -/
theorem clampUnit_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (clampUnit t : ℝ) = t := by
  rw [clampUnit_val, min_eq_right ht.2, max_eq_right ht.1]

/-- `clampUnit` is left-inverse to the subtype coercion `I → ℝ`. -/
@[simp]
theorem clampUnit_coe (t : I) : clampUnit (t : ℝ) = t :=
  Subtype.ext (clampUnit_of_mem t.2)

/-- Continuity of the Klein-disk trace of a seam arc. -/
theorem continuous_kleinVal_seamArc (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) :
    Continuous (fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) :=
  continuous_subtype_val.comp (kleinHomeomorph.continuous.comp
    (f.continuous.comp (continuous_seamParam m (-η) (L_m + η))))

/-- Injectivity of the Klein-disk trace of a seam arc. -/
theorem injective_kleinVal_seamArc (m : PSL(2, ℝ)) {L_m η : ℝ} (hL : 0 < L_m) (hη : 0 < η)
    (f : ℍ ≃ₜ ℍ) :
    Injective (fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) := fun _ _ hst ↦
  injective_seamParam m (by linarith) (f.injective (kleinHomeomorph.injective (Subtype.ext hst)))

/-- A point of `segment ℝ p q` distinct from both endpoints lies in `openSegment ℝ p q`. -/
theorem mem_openSegment_of_ne_ends {p q w : ℂ} (hw : w ∈ segment ℝ p q) (hwp : w ≠ p)
    (hwq : w ≠ q) : w ∈ openSegment ℝ p q := by
  obtain ⟨a, b, ha, hb, hab, hEq⟩ := hw
  refine ⟨a, b, lt_of_le_of_ne ha fun h0 ↦ hwq ?_, lt_of_le_of_ne hb fun h0 ↦ hwp ?_, hab, hEq⟩
  · have hb1 : b = 1 := by linarith
    rw [← hEq, ← h0, hb1, zero_smul, one_smul, zero_add]
  · have ha1 : a = 1 := by linarith
    rw [← hEq, ha1, ← h0, one_smul, zero_smul, add_zero]

/-- The Klein-disk image of a hyperbolic geodesic segment is the Euclidean segment. -/
theorem image_kleinVal_geodesicSegment (z₁ z₂ : ℍ) :
    kleinVal '' geodesicSegment z₁ z₂ = segment ℝ (kleinVal z₁) (kleinVal z₂) :=
  image_kleinHomeomorph_geodesicSegment z₁ z₂

/-- A point `z : ℍ` lies on `geodesicLine k` iff its Klein `cross2` vanishes. -/
theorem mem_range_geodesicLine_iff_cross2_kleinVal (k : PSL(2, ℝ)) (z : ℍ) :
    z ∈ Set.range (geodesicLine k) ↔
      TauCeti.cross2 (chordEnd k - chordStart k) (kleinVal z - chordStart k) = 0 := by
  simpa [chordStart_def, chordEnd_def, kleinVal_def] using
    mem_range_geodesicLine_iff_cross2_kleinHomeomorph_eq_zero k z

/-- Any hyperbolic geodesic segment with endpoints in `g • seamArc m a b` stays inside it. -/
theorem geodesicSegment_subset_smul_seamArc {G : Subgroup PSL(2, ℝ)} {m : PSL(2, ℝ)} {a b : ℝ}
    {g : G} {z₁ z₂ : ℍ} (h₁ : z₁ ∈ g • seamArc m a b) (h₂ : z₂ ∈ g • seamArc m a b) :
    geodesicSegment z₁ z₂ ⊆ g • seamArc m a b := by
  obtain ⟨_, h₁', rfl⟩ := h₁; rw [seamArc_def] at h₁'; obtain ⟨s₁, hs₁, rfl⟩ := h₁'
  obtain ⟨_, h₂', rfl⟩ := h₂; rw [seamArc_def] at h₂'; obtain ⟨s₂, hs₂, rfl⟩ := h₂'
  change geodesicSegment ((g : PSL(2, ℝ)) • _) ((g : PSL(2, ℝ)) • _) ⊆ (g : PSL(2, ℝ)) • _
  rw [← smul_geodesicSegment]; refine smul_set_mono ?_
  rcases le_total s₁ s₂ with hle | hle
  · rw [← seamArc_eq_geodesicSegment m hle, seamArc_def, seamArc_def]
    exact Set.image_mono (Icc_subset_Icc hs₁.1 hs₂.2)
  · rw [geodesicSegment_comm, ← seamArc_eq_geodesicSegment m hle, seamArc_def, seamArc_def]
    exact Set.image_mono (Icc_subset_Icc hs₂.1 hs₁.2)

/-- Every interior seam crossing lies strictly inside the middle arc `Ioo (-η) (L_m + η)`. -/
theorem crossing_mem_open_mid {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    {t : I} (ht : t ∈ Ioo (0 : I) 1) {g : G}
    (hmem : f (seamParam m (-η) (L_m + η) t) ∈ g • seamArc m (-w₀) (L_m + w₀)) :
    f (seamParam m (-η) (L_m + η) t) ∈ g • (geodesicLine m '' Ioo (-η) (L_m + η)) := by
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨hf_eq, -, -, hf_stubs, -⟩
  obtain ⟨y, hy, hyEq⟩ := hmem
  rw [seamArc_def] at hy; obtain ⟨s, hs, rfl⟩ := hy
  refine ⟨geodesicLine m s, ⟨s, ?_, rfl⟩, hyEq⟩
  by_contra hnot
  have hstub : s ∈ Icc (-w₀) (-η) ∪ Icc (L_m + η) (L_m + w₀) := by
    by_cases h1 : s ≤ -η
    · exact Or.inl ⟨hs.1, h1⟩
    · exact Or.inr ⟨le_of_not_gt fun h2 ↦ hnot ⟨lt_of_not_ge h1, h2⟩, hs.2⟩
  have hfs : f (geodesicLine m s) = geodesicLine m s := hf_stubs s hstub
  have hfgs : f (g • geodesicLine m s) = f (seamParam m (-η) (L_m + η) t) := by
    rw [hf_eq, hfs]; exact hyEq
  have hgs_eq : g • geodesicLine m s = seamParam m (-η) (L_m + η) t := f.injective hfgs
  have hpt_mhat : seamParam m (-η) (L_m + η) t ∈ seamArc m (-w₀) (L_m + w₀) := by
    rw [seamParam_def, seamArc_def]
    exact ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
  have hg1 : g = 1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hm_disj g hne)
      ⟨geodesicLine m s, seamArc_def m (-w₀) (L_m + w₀) ▸ ⟨s, hs, rfl⟩, hgs_eq⟩ hpt_mhat
  subst hg1; rw [one_smul, seamParam_def] at hgs_eq
  have hs_eq := geodesicLine_injective m hgs_eq
  have ht1 : (0 : ℝ) < t := ht.1; have ht2 : (t : ℝ) < 1 := ht.2
  exact hnot ⟨by nlinarith, by nlinarith⟩

/-- Points of `g • range (geodesicLine m)` inside `interior P_ext` lie on `g • m̂`. -/
theorem mem_smul_mhat_of_mem_smul_geodesicLine {G : Subgroup PSL(2, ℝ)} {P_ext : Set ℍ}
    (hP_inv : ∀ g : G, g • P_ext = P_ext) {m : PSL(2, ℝ)} {L_m w₀ : ℝ}
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    {g : G} {z : ℍ} (hz_int : z ∈ interior P_ext) (hz_L : z ∈ g • Set.range (geodesicLine m)) :
    z ∈ g • seamArc m (-w₀) (L_m + w₀) := by
  have hint_inv : ∀ h : G, h • interior P_ext = interior P_ext := fun h ↦ by
    simpa [Set.image_smul, hP_inv h] using (Homeomorph.smul h).image_interior P_ext
  obtain ⟨y, hy, rfl⟩ := hz_L
  have hy_int : y ∈ interior P_ext := by
    have : g⁻¹ • (g • y) ∈ g⁻¹ • interior P_ext := ⟨g • y, hz_int, rfl⟩
    rwa [inv_smul_smul, hint_inv g⁻¹] at this
  exact ⟨y, hm_line ⟨hy, hy_int⟩, rfl⟩

/-- Every image point `f (seamParam m (-η) (L_m + η) t)` lies in `interior P_ext`. -/
theorem mem_interior_P_ext_of_seamParam {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) (t : I) :
    f (seamParam m (-η) (L_m + η) t) ∈ interior P_ext := by
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨-, hf_out, -⟩
  have hparam : seamParam m (-η) (L_m + η) t ∈ interior P_ext := by
    rw [seamParam_def]
    exact hm_in ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
  by_contra hnot
  exact hnot ((f.injective (hf_out _ hnot)).symm ▸ hparam)

private def seamArcPath (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ)
    {t₁ t₂ : I} (_ : t₁ < t₂) :
    Path (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
      (kleinVal (f (seamParam m (-η) (L_m + η) t₂))) where
  toFun s := kleinVal (f (seamParam m (-η) (L_m + η)
    ⟨(1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ),
      ⟨by nlinarith [t₁.2.1, t₂.2.1, s.2.1, s.2.2],
       by nlinarith [t₁.2.2, t₂.2.2, s.2.1, s.2.2]⟩⟩))
  continuous_toFun :=
    (continuous_kleinVal_seamArc m L_m η f).comp
      (((continuous_const.sub continuous_subtype_val).mul continuous_const |>.add
        (continuous_subtype_val.mul continuous_const)).subtype_mk fun s ↦ by
          simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
          exact ⟨by nlinarith [t₁.2.1, t₂.2.1, s.2.1, s.2.2],
            by nlinarith [t₁.2.2, t₂.2.2, s.2.1, s.2.2]⟩)
  source' := by congr 3; exact Subtype.ext (by simp)
  target' := by congr 3; exact Subtype.ext (by simp)

private lemma seamArcPath_range (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ)
    {t₁ t₂ : I} (ht : t₁ < t₂) :
    Set.range (seamArcPath m L_m η f ht) =
      (fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Icc t₁ t₂ := by
  have hpos : (0 : ℝ) < (t₂ : ℝ) - (t₁ : ℝ) := sub_pos.mpr ht
  ext w; simp only [mem_range, mem_image, mem_Icc]; constructor
  · rintro ⟨s, rfl⟩
    exact ⟨⟨(1 - (s : ℝ)) * (t₁ : ℝ) + (s : ℝ) * (t₂ : ℝ),
      ⟨by nlinarith [t₁.2.1, t₂.2.1, s.2.1, s.2.2],
       by nlinarith [t₁.2.2, t₂.2.2, s.2.1, s.2.2]⟩⟩,
      ⟨by change (t₁ : ℝ) ≤ _; nlinarith [s.2.1, s.2.2],
       by change _ ≤ (t₂ : ℝ); nlinarith [s.2.1, s.2.2]⟩, rfl⟩
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨⟨((t : ℝ) - (t₁ : ℝ)) / ((t₂ : ℝ) - (t₁ : ℝ)),
      div_nonneg (sub_nonneg.mpr (show (t₁ : ℝ) ≤ t from ht1)) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right (show (t : ℝ) ≤ t₂ from ht2) _)⟩, ?_⟩
    exact congrArg (fun x : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) x)))
      (Subtype.ext (by
        change (1 - ((t : ℝ) - (t₁ : ℝ)) / ((t₂ : ℝ) - (t₁ : ℝ))) * (t₁ : ℝ) +
          ((t : ℝ) - (t₁ : ℝ)) / ((t₂ : ℝ) - (t₁ : ℝ)) * (t₂ : ℝ) = t
        field_simp [hpos.ne']; ring))

private lemma seamArcPath_injective (m : PSL(2, ℝ)) {L_m η : ℝ} (hL : 0 < L_m) (hη : 0 < η)
    (f : ℍ ≃ₜ ℍ) {t₁ t₂ : I} (ht : t₁ < t₂) :
    Injective (seamArcPath m L_m η f ht) := fun _ _ h ↦ by
  have h1 := congrArg Subtype.val (injective_kleinVal_seamArc m hL hη f h)
  exact Subtype.ext (by nlinarith [show (t₁ : ℝ) < t₂ from ht])

/-- Boundary Jordan curve in the Klein disk formed by `α '' Icc t₁ t₂` and its Klein chord. -/
@[expose] def seamBigonBoundary (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) : Set ℂ :=
  ((fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Icc t₁ t₂) ∪
    segment ℝ (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
      (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))

/-- Unfolding lemma for `seamBigonBoundary`. -/
theorem seamBigonBoundary_def (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) :
    seamBigonBoundary m L_m η f t₁ t₂ =
      ((fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Icc t₁ t₂) ∪
        segment ℝ (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
          (kleinVal (f (seamParam m (-η) (L_m + η) t₂))) := by rfl

/-- Filled planar disk bounded by `seamBigonBoundary m L_m η f t₁ t₂`. -/
@[expose] def seamBigonDisk (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) : Set ℂ :=
  TauCeti.filledHull (seamBigonBoundary m L_m η f t₁ t₂)

/-- Unfolding lemma for `seamBigonDisk`. -/
theorem seamBigonDisk_def (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) :
    seamBigonDisk m L_m η f t₁ t₂ =
      TauCeti.filledHull (seamBigonBoundary m L_m η f t₁ t₂) := by rfl

/-- Hyperbolic pullback of `seamBigonDisk m L_m η f t₁ t₂` into `ℍ`. -/
@[expose] def seamBigonDiskH (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) : Set ℍ :=
  {z : ℍ | kleinVal z ∈ seamBigonDisk m L_m η f t₁ t₂}

/-- Unfolding lemma for `seamBigonDiskH`. -/
@[simp]
theorem mem_seamBigonDiskH (m : PSL(2, ℝ)) (L_m η : ℝ) (f : ℍ ≃ₜ ℍ) (t₁ t₂ : I) (z : ℍ) :
    z ∈ seamBigonDiskH m L_m η f t₁ t₂ ↔ kleinVal z ∈ seamBigonDisk m L_m η f t₁ t₂ := Iff.rfl

/-- A weak seam bigon `(g₀, t₁, t₂)` consists of interior parameters `0 < t₁ < t₂ < 1` whose
images under `α` both lie on `g₀ • m̂` and whose open subarc `α '' Ioo t₁ t₂` avoids the
geodesic chord between `α t₁` and `α t₂`. -/
@[expose] def IsSeamWeakBigon (G : Subgroup PSL(2, ℝ)) (m : PSL(2, ℝ)) (L_m w₀ η : ℝ)
    (f : ℍ ≃ₜ ℍ) (g₀ : G) (t₁ t₂ : I) : Prop :=
  (0 : I) < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
  f (seamParam m (-η) (L_m + η) t₁) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) ∧
  f (seamParam m (-η) (L_m + η) t₂) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) ∧
  Disjoint ((fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Ioo t₁ t₂)
    (segment ℝ (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
      (kleinVal (f (seamParam m (-η) (L_m + η) t₂))))

/-- Unfolding lemma for `IsSeamWeakBigon`. -/
theorem isSeamWeakBigon_def (G : Subgroup PSL(2, ℝ)) (m : PSL(2, ℝ)) (L_m w₀ η : ℝ)
    (f : ℍ ≃ₜ ℍ) (g₀ : G) (t₁ t₂ : I) :
    IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂ ↔
      (0 : I) < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
      f (seamParam m (-η) (L_m + η) t₁) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) ∧
      f (seamParam m (-η) (L_m + η) t₂) ∈ g₀ • seamArc m (-w₀) (L_m + w₀) ∧
      Disjoint ((fun t : I ↦ kleinVal (f (seamParam m (-η) (L_m + η) t))) '' Ioo t₁ t₂)
        (segment ℝ (kleinVal (f (seamParam m (-η) (L_m + η) t₁)))
          (kleinVal (f (seamParam m (-η) (L_m + η) t₂)))) := Iff.rfl

/-- Basic topology and ambient separation for any weak seam bigon: its boundary is a Jordan curve,
its disk lies in `ball 0 1`, and its hyperbolic pullback is compact, lies in `interior P_ext`,
and is disjoint from `M`. -/
theorem seamBigon_jordan_and_compact {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    {g₀ : G} {t₁ t₂ : I} (hB : IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂) :
    TauCeti.IsJordanCurve (seamBigonBoundary m L_m η f t₁ t₂) ∧
    seamBigonDisk m L_m η f t₁ t₂ ⊆ ball (0 : ℂ) 1 ∧
    IsCompact (seamBigonDiskH m L_m η f t₁ t₂) ∧
    seamBigonDiskH m L_m η f t₁ t₂ ⊆ interior P_ext ∧
    Disjoint (seamBigonDiskH m L_m η f t₁ t₂) M := by
  rcases (isSeamWeakBigon_def ..).mp hB with ⟨_, ht12, _, ht1m, ht2m, hdisj⟩
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hα_inj := injective_kleinVal_seamArc m hL hη f
  set p₁ := kleinVal (α t₁); set p₂ := kleinVal (α t₂)
  have hp12 : p₁ ≠ p₂ := hα_inj.ne ht12.ne
  let γ₁ := seamArcPath m L_m η f ht12
  let γ₂ := TauCeti.complexSegmentPath p₁ p₂
  have hinter : Set.range γ₁ ∩ Set.range γ₂ = {p₁, p₂} := by
    rw [seamArcPath_range, TauCeti.range_segmentPath]
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨⟨t, ht, rfl⟩, hwS⟩
      rcases eq_or_lt_of_le ht.1 with rfl | hlt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · exact Or.inr rfl
        · exact (Set.disjoint_left.mp hdisj ⟨t, ⟨hlt1, hlt2⟩, rfl⟩ hwS).elim
    · rintro w (rfl | rfl)
      · exact ⟨⟨t₁, left_mem_Icc.mpr ht12.le, rfl⟩, left_mem_segment ℝ p₁ p₂⟩
      · exact ⟨⟨t₂, right_mem_Icc.mpr ht12.le, rfl⟩, right_mem_segment ℝ p₁ p₂⟩
  have hJ_eq : seamBigonBoundary m L_m η f t₁ t₂ = Set.range γ₁ ∪ Set.range γ₂ := by
    rw [seamBigonBoundary_def, seamArcPath_range, TauCeti.range_segmentPath]
  have hJ : TauCeti.IsJordanCurve (seamBigonBoundary m L_m η f t₁ t₂) := by
    rw [hJ_eq]
    exact (TauCeti.exists_homeomorph_complex_filledHull_of_two_paths γ₁ γ₂
      (seamArcPath_injective m hL hη f ht12) (TauCeti.injective_segmentPath hp12) hinter).1
  have hJ_intP : seamBigonBoundary m L_m η f t₁ t₂ ⊆ kleinVal '' interior P_ext := by
    rintro w (⟨t, -, rfl⟩ | hwS)
    · exact ⟨α t, mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t, rfl⟩
    · exact hP_convex.segment_subset
        ⟨α t₁, mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t₁, rfl⟩
        ⟨α t₂, mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t₂, rfl⟩ hwS
  have hV_open : IsOpen (kleinVal '' interior P_ext) := by
    have hkv : kleinVal = Subtype.val ∘ kleinHomeomorph := rfl
    rw [hkv, Set.image_comp]
    exact isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (kleinHomeomorph.isOpenMap _ isOpen_interior)
  have hD_intP : seamBigonDisk m L_m η f t₁ t₂ ⊆ kleinVal '' interior P_ext :=
    filledHull_subset_of_convex_isOpen hV_open hP_convex hJ.isCompact hJ_intP
  have hD_ball : seamBigonDisk m L_m η f t₁ t₂ ⊆ ball (0 : ℂ) 1 :=
    hD_intP.trans (by rintro _ ⟨z, -, rfl⟩; exact (kleinHomeomorph z).2)
  have hD_cpt : IsCompact (seamBigonDisk m L_m η f t₁ t₂) :=
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
  have hH_cpt : IsCompact (seamBigonDiskH m L_m η f t₁ t₂) := by
    have hpre : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹'
        seamBigonDisk m L_m η f t₁ t₂) :=
      (isOpen_ball.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage_iff
        (by rwa [Subtype.range_coe])).mpr hD_cpt
    exact kleinHomeomorph.isCompact_preimage.mpr hpre
  have hH_intP : seamBigonDiskH m L_m η f t₁ t₂ ⊆ interior P_ext := fun z hz ↦ by
    obtain ⟨y, hy, hyEq⟩ := hD_intP hz
    exact (kleinHomeomorph.injective (Subtype.ext hyEq)) ▸ hy
  have hH_M : Disjoint (seamBigonDiskH m L_m η f t₁ t₂) M := by
    rcases (isTransverseSeamMap_def ..).mp hf with ⟨-, -, hf_M, -⟩
    have hJ_M : Disjoint (seamBigonBoundary m L_m η f t₁ t₂) (kleinVal '' M) := by
      rw [Set.disjoint_left]; rintro w hwJ ⟨z, hzM, rfl⟩
      rcases hwJ with ⟨t, -, hEq⟩ | hwS
      · have hzt : z = α t := kleinHomeomorph.injective (Subtype.ext hEq.symm)
        have hparam_M : seamParam m (-η) (L_m + η) t ∈ M :=
          (f.injective (show f (seamParam m (-η) (L_m + η) t) = f z by
            rw [hf_M z hzM, hzt])).symm ▸ hzM
        have hparam_mhat : seamParam m (-η) (L_m + η) t ∈ seamArc m (-w₀) (L_m + w₀) := by
          rw [seamParam_def, seamArc_def]
          exact ⟨_, ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩, rfl⟩
        exact Set.disjoint_left.mp hM_disj hparam_M hparam_mhat
      · rw [← image_kleinVal_geodesicSegment] at hwS
        obtain ⟨y, hySeg, hyEq⟩ := hwS
        have hyz : y = z := kleinHomeomorph.injective (Subtype.ext hyEq)
        have hseg_mhat : geodesicSegment (α t₁) (α t₂) ⊆ g₀ • seamArc m (-w₀) (L_m + w₀) :=
          geodesicSegment_subset_smul_seamArc ht1m ht2m
        obtain ⟨u, hu, huEq⟩ := hseg_mhat (hyz ▸ hySeg)
        have huM : u ∈ M := by
          have : g₀⁻¹ • z ∈ g₀⁻¹ • M := ⟨z, hzM, rfl⟩
          rwa [← huEq, inv_smul_smul, hM_inv g₀⁻¹] at this
        exact Set.disjoint_left.mp hM_disj huM hu
    rw [Set.disjoint_left]; intro z hzH hzM
    have hzJ : kleinVal z ∉ seamBigonBoundary m L_m η f t₁ t₂ :=
      fun h ↦ Set.disjoint_left.mp hJ_M h ⟨z, hzM, rfl⟩
    obtain ⟨C, hC_conn, hCM, hzC, w, hwC, hwOut⟩ := hM_escape z hzM
    have hkv_cont : Continuous kleinVal := continuous_subtype_val.comp kleinHomeomorph.continuous
    have hCC : kleinVal '' C ⊆ connectedComponentIn (seamBigonBoundary m L_m η f t₁ t₂)ᶜ
        (kleinVal z) :=
      (hC_conn.image kleinVal hkv_cont.continuousOn).isPreconnected.subset_connectedComponentIn
        ⟨z, hzC, rfl⟩ fun _ ⟨u, huC, huEq⟩ huJ ↦
          Set.disjoint_left.mp hJ_M huJ ⟨u, hCM huC, huEq⟩
    rw [← hJ.filledHull_sdiff_eq_connectedComponentIn ⟨hzH, hzJ⟩] at hCC
    exact hwOut (hH_intP (hCC ⟨w, hwC, rfl⟩).1)
  exact ⟨hJ, hD_ball, hH_cpt, hH_intP, hH_M⟩

/-- A boundary point of `J` that misses a sub-Jordan curve `J'` cannot lie in `filledHull J'`. -/
theorem not_mem_subDisk_of_mem_boundary_seam {J J' : Set ℂ}
    (hJ : TauCeti.IsJordanCurve J) (hJ' : TauCeti.IsJordanCurve J')
    (hsub : TauCeti.filledHull J' ⊆ TauCeti.filledHull J)
    {w : ℂ} (hwJ : w ∈ J) (hw_not : w ∉ J') : w ∉ TauCeti.filledHull J' := fun hwD' ↦ by
  have hw_int : w ∈ interior (TauCeti.filledHull J) :=
    interior_maximal (sdiff_subset.trans hsub)
      hJ'.isClosed.isOpen_filledHull_sdiff ⟨hwD', hw_not⟩
  rw [hJ.interior_filledHull] at hw_int; exact hw_int.2 hwJ

/-- Transporting the local transverse straight-segment property of `α` by `h₁ : G`. -/
theorem local_segment_smul_seam {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} {f : ℍ ≃ₜ ℍ}
    (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f) (h₁ h₂ : G) {t : I}
    (ht : t ∈ Ioo (0 : I) 1)
    (hmem : h₁ • f (seamParam m (-η) (L_m + η) t) ∈ h₂ • seamArc m (-w₀) (L_m + w₀)) :
    let α : I → ℍ := fun s ↦ f (seamParam m (-η) (L_m + η) s)
    ∃ r > (0 : ℝ), ∃ u v : ℂ, u ∈ ball (0 : ℂ) 1 ∧ v ∈ ball (0 : ℂ) 1 ∧
      TauCeti.cross2 (chordEnd ((h₂ : PSL(2, ℝ)) * m) - chordStart ((h₂ : PSL(2, ℝ)) * m))
        (u - chordStart ((h₂ : PSL(2, ℝ)) * m)) < 0 ∧
      0 < TauCeti.cross2 (chordEnd ((h₂ : PSL(2, ℝ)) * m) - chordStart ((h₂ : PSL(2, ℝ)) * m))
        (v - chordStart ((h₂ : PSL(2, ℝ)) * m)) ∧
      ball (kleinVal (h₁ • α t)) r ∩ (kleinVal '' (h₁ • Set.range α)) =
        ball (kleinVal (h₁ • α t)) r ∩ segment ℝ u v := by
  intro α
  rcases (isTransverseSeamMap_def ..).mp hf with ⟨-, -, -, -, -, -, -, hf_loc⟩
  have hmem' : α t ∈ (h₁⁻¹ * h₂) • seamArc m (-w₀) (L_m + w₀) := by
    obtain ⟨y, hy, hyEq⟩ := hmem; dsimp only at hyEq
    exact ⟨y, hy, by dsimp only; rw [mul_smul, hyEq, inv_smul_smul]⟩
  obtain ⟨r₀, hr₀, u₀, v₀, hu₀, hv₀, hcru₀, hcrv₀, hloc₀⟩ := hf_loc t ht (h₁⁻¹ * h₂) hmem'
  set z_u : ℍ := kleinHomeomorph.symm ⟨u₀, hu₀⟩
  set z_v : ℍ := kleinHomeomorph.symm ⟨v₀, hv₀⟩
  let φ : ball (0 : ℂ) 1 ≃ₜ ball (0 : ℂ) 1 :=
    (kleinHomeomorph.symm.trans (Homeomorph.smul (h₁ : PSL(2, ℝ)))).trans kleinHomeomorph
  have hφ_eq (w : ℍ) : (φ (kleinHomeomorph w) : ℂ) = kleinVal (h₁ • w) := by
    simp [φ, kleinVal_def, Subgroup.smul_def]
  have hU_open : IsOpen ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ''
      (φ '' ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' ball (kleinVal (α t)) r₀))) :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _
      (φ.isOpenMap _ (isOpen_ball.preimage continuous_subtype_val))
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.mp hU_open (kleinVal (h₁ • α t))
    ⟨φ (kleinHomeomorph (α t)), ⟨kleinHomeomorph (α t), mem_ball_self hr₀, rfl⟩, hφ_eq (α t)⟩
  have hzu_r : h₁ • z_u ∈ rightHalfPlane ((h₂ : PSL(2, ℝ)) * m) := by
    have h1 : z_u ∈ rightHalfPlane (((h₁⁻¹ * h₂ : G) : PSL(2, ℝ)) * m) :=
      (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ z_u).mpr
        (by simpa [z_u, chordStart_def, chordEnd_def] using hcru₀)
    have h2 : (h₁ : PSL(2, ℝ)) • z_u ∈
        (h₁ : PSL(2, ℝ)) • rightHalfPlane (((h₁⁻¹ * h₂ : G) : PSL(2, ℝ)) * m) := ⟨z_u, h1, rfl⟩
    rw [smul_rightHalfPlane, ← mul_assoc, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
      at h2
    exact h2
  have hzv_l : h₁ • z_v ∈ leftHalfPlane ((h₂ : PSL(2, ℝ)) * m) := by
    have h1 : z_v ∈ leftHalfPlane (((h₁⁻¹ * h₂ : G) : PSL(2, ℝ)) * m) :=
      (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ z_v).mpr
        (by simpa [z_v, chordStart_def, chordEnd_def] using hcrv₀)
    have h2 : (h₁ : PSL(2, ℝ)) • z_v ∈
        (h₁ : PSL(2, ℝ)) • leftHalfPlane (((h₁⁻¹ * h₂ : G) : PSL(2, ℝ)) * m) := ⟨z_v, h1, rfl⟩
    rw [smul_leftHalfPlane, ← mul_assoc, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_cancel_left]
      at h2
    exact h2
  have hseg0 : segment ℝ u₀ v₀ = kleinVal '' geodesicSegment z_u z_v := by
    simpa [z_u, z_v, kleinVal_def] using (image_kleinHomeomorph_geodesicSegment z_u z_v).symm
  have hseg : segment ℝ (kleinVal (h₁ • z_u)) (kleinVal (h₁ • z_v)) =
      kleinVal '' (h₁ • geodesicSegment z_u z_v) := by
    rw [show h₁ • geodesicSegment z_u z_v = geodesicSegment (h₁ • z_u) (h₁ • z_v) from
      smul_geodesicSegment (h₁ : PSL(2, ℝ)) z_u z_v]
    exact (image_kleinHomeomorph_geodesicSegment (h₁ • z_u) (h₁ • z_v)).symm
  have hwx_ball {w : ℂ} (hw : w ∈ ball (kleinVal (h₁ • α t)) r) :
      ∃ x : ℍ, kleinVal x = w ∧ kleinVal (h₁⁻¹ • x) ∈ ball (kleinVal (α t)) r₀ := by
    obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hball_sub hw
    refine ⟨h₁ • kleinHomeomorph.symm v, by simp [φ, kleinVal_def, Subgroup.smul_def], ?_⟩
    rw [inv_smul_smul]; simpa [kleinVal_def, Subtype.dist_eq] using hv
  refine ⟨r, hr, kleinVal (h₁ • z_u), kleinVal (h₁ • z_v),
    (kleinHomeomorph _).2, (kleinHomeomorph _).2,
    by simpa [chordStart_def, chordEnd_def, kleinVal_def] using
      (mem_rightHalfPlane_iff_cross2_kleinHomeomorph_neg _ _).mp hzu_r,
    by simpa [chordStart_def, chordEnd_def, kleinVal_def] using
      (mem_leftHalfPlane_iff_cross2_kleinHomeomorph_pos _ _).mp hzv_l, ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨x, ⟨y, ⟨s, rfl⟩, rfl⟩, rfl⟩⟩
    obtain ⟨x', hx', hx'B⟩ := hwx_ball hwB
    have hxeq : x' = h₁ • α s := kleinHomeomorph.injective (Subtype.ext hx')
    rw [hxeq, inv_smul_smul] at hx'B
    have hmemS := ((Set.ext_iff.mp hloc₀ (kleinVal (α s))).mp ⟨hx'B, ⟨s, rfl⟩⟩).2
    rw [hseg0] at hmemS; obtain ⟨q, hq, hqEq⟩ := hmemS
    have hqa : q = α s := kleinHomeomorph.injective (Subtype.ext hqEq)
    exact ⟨hwB, hseg ▸ ⟨h₁ • α s, ⟨α s, hqa ▸ hq, rfl⟩, rfl⟩⟩
  · rintro ⟨hwB, hwS⟩
    obtain ⟨x, rfl, hxB⟩ := hwx_ball hwB
    rw [hseg] at hwS; obtain ⟨y, ⟨q, hq, rfl⟩, hyEq⟩ := hwS
    have hyx : h₁ • q = x := kleinHomeomorph.injective (Subtype.ext hyEq)
    have hq_seg : kleinVal (h₁⁻¹ • x) ∈ segment ℝ u₀ v₀ := by
      rw [← hyx, inv_smul_smul, hseg0]; exact ⟨q, hq, rfl⟩
    obtain ⟨s, hsEq⟩ := ((Set.ext_iff.mp hloc₀ (kleinVal (h₁⁻¹ • x))).mpr ⟨hxB, hq_seg⟩).2
    have hxs : α s = h₁⁻¹ • x := kleinHomeomorph.injective (Subtype.ext hsEq)
    exact ⟨hwB, ⟨x, ⟨α s, ⟨s, rfl⟩, by dsimp only; rw [hxs, smul_inv_smul]⟩, rfl⟩⟩

end SeamWeakBigonSetup

/-! ### 2. Existence of a Minimal Weak Seam Bigon -/

section MinimalSeamWeakBigon

private lemma exists_seamWeakBigon_of_crossing {G : Subgroup PSL(2, ℝ)} {P_ext M : Set ℍ}
    (hP_inv : ∀ g : G, g • P_ext = P_ext)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hne : (seamCrossings G m L_m w₀ η f).Nonempty) :
    ∃ (g₀ : G) (t₁ t₂ : I), IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂ := by
  classical
  rcases (isTransverseSeamMap_def ..).mp hf with
    ⟨-, -, -, hf_stubs, ⟨u₀, -, r₀, hr₀, hcru₀, hst₀⟩, ⟨u₁, -, r₁, hr₁, hcru₁, hst₁⟩, -, hf_loc⟩
  set α : I → ℍ := fun t ↦ f (seamParam m (-η) (L_m + η) t)
  have hα_cont := continuous_kleinVal_seamArc m L_m η f
  have hα_inj := injective_kleinVal_seamArc m hL hη f
  have hα0 : α 0 = geodesicLine m (-η) := by
    simp only [α, seamParam_def, Set.Icc.coe_zero, zero_mul, add_zero]
    exact hf_stubs (-η) (Or.inl ⟨by linarith, le_rfl⟩)
  have hα1 : α 1 = geodesicLine m (L_m + η) := by
    simp only [α, seamParam_def, Set.Icc.coe_one, one_mul, add_sub_cancel]
    exact hf_stubs (L_m + η) (Or.inr ⟨le_rfl, by linarith⟩)
  obtain ⟨t₀, ht₀, g₀, hgt₀⟩ := hne
  set k₀ : PSL(2, ℝ) := (g₀ : PSL(2, ℝ)) * m
  have hvis : ∀ flip : Bool, ∃ t_v ∈ Ioo (0 : I) 1,
      0 < (chordToVertical k₀ flip (kleinVal (α t_v))).re := by
    intro flip
    obtain ⟨r, hr, u, v, -, -, hcru, hcrv, hloc⟩ := hf_loc t₀ ht₀ g₀ hgt₀
    set T := chordToVertical k₀ flip
    have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    set r' := min r (min (dist (kleinVal (α t₀)) (kleinVal (α 0)))
      (dist (kleinVal (α t₀)) (kleinVal (α 1))))
    have hr' : 0 < r' := lt_min hr (lt_min (dist_pos.mpr (hα_inj.ne ht₀.1.ne'))
      (dist_pos.mpr (hα_inj.ne ht₀.2.ne)))
    have hp_re : (T (kleinVal (α t₀))).re = 0 := by
      rw [chordToVertical_re]
      have h0 := (mem_range_geodesicLine_iff_cross2_kleinVal k₀ (α t₀)).mp (by
        rw [← smul_geodesicLine_range]; obtain ⟨y, hy, hyEq⟩ := hgt₀; dsimp only at hyEq
        rw [seamArc_def] at hy; obtain ⟨s, -, rfl⟩ := hy
        exact ⟨geodesicLine m s, ⟨s, rfl⟩, hyEq⟩)
      rw [h0, mul_zero]
    have hTarget : ∃ w ∈ ({u, v} : Set ℂ), 0 < (T w).re := by
      cases flip
      · refine ⟨v, Or.inr rfl, ?_⟩
        rw [chordToVertical_re]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_pos hhd hcrv
      · refine ⟨u, Or.inl rfl, ?_⟩
        rw [chordToVertical_re]; simp only [↓reduceIte, neg_mul, neg_pos]
        exact mul_neg_of_pos_of_neg hhd hcru
    obtain ⟨w, hw_mem, hw_pos⟩ := hTarget
    have hw_seg : w ∈ segment ℝ u v := hw_mem.elim (fun h ↦ h ▸ left_mem_segment ℝ u v)
      (fun h ↦ h ▸ right_mem_segment ℝ u v)
    have hp_seg : kleinVal (α t₀) ∈ segment ℝ u v :=
      ((Set.ext_iff.mp hloc (kleinVal (α t₀))).mp ⟨mem_ball_self hr, ⟨t₀, rfl⟩⟩).2
    have hne_pw : w ≠ kleinVal (α t₀) := fun h ↦ by linarith [h ▸ hw_pos]
    set θ : ℝ := min (1 / 2) (r' / (2 * dist w (kleinVal (α t₀))))
    have h2d_pos : 0 < 2 * dist w (kleinVal (α t₀)) := mul_pos two_pos (dist_pos.mpr hne_pw)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hr' h2d_pos)
    have hθ_le : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    set q : ℂ := (1 - θ) • kleinVal (α t₀) + θ • w
    have hq_seg : q ∈ segment ℝ u v :=
      (convex_segment u v).segment_subset hp_seg hw_seg
        (segment_eq_image ℝ (kleinVal (α t₀)) w ▸ ⟨θ, ⟨hθ_pos.le, hθ_le⟩, rfl⟩)
    have hq_ball' : q ∈ ball (kleinVal (α t₀)) r' := by
      rw [mem_ball, Complex.dist_eq, show q - kleinVal (α t₀) = θ • (w - kleinVal (α t₀)) by
          simp only [q, Complex.real_smul]; push_cast; ring,
        norm_smul, Real.norm_of_nonneg hθ_pos.le, ← Complex.dist_eq]
      have h2 := (le_div_iff₀ h2d_pos).mp
        (min_le_right (1 / 2 : ℝ) (r' / (2 * dist w (kleinVal (α t₀)))))
      linarith
    have hq_pos : 0 < (T q).re := by
      have h1 : ∀ z : ℂ, (T z).re = (if flip then -1 else 1) *
          ‖chordEnd k₀ - chordStart k₀‖⁻¹ *
          TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (z - chordStart k₀) := fun z ↦ by
        rw [chordToVertical_re]; cases flip <;> simp
      have hcr : TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (q - chordStart k₀) =
          (1 - θ) * TauCeti.cross2 (chordEnd k₀ - chordStart k₀)
            (kleinVal (α t₀) - chordStart k₀) +
          θ * TauCeti.cross2 (chordEnd k₀ - chordStart k₀) (w - chordStart k₀) := by
        simp only [q, TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
          Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
      have h2 : (T q).re = (1 - θ) * (T (kleinVal (α t₀))).re + θ * (T w).re := by
        rw [h1 q, h1 (kleinVal (α t₀)), h1 w, hcr]; ring
      rw [h2, hp_re]; nlinarith
    obtain ⟨t_v, htv_eq⟩ :=
      ((Set.ext_iff.mp hloc q).mpr ⟨ball_subset_ball (min_le_left _ _) hq_ball', hq_seg⟩).2
    have htv0 : t_v ≠ 0 := fun h0 ↦ by
      have hlt := mem_ball.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))
        hq_ball')
      rw [← htv_eq, h0, dist_comm] at hlt; exact lt_irrefl _ hlt
    have htv1 : t_v ≠ 1 := fun h1 ↦ by
      have hlt := mem_ball.mp (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))
        hq_ball')
      rw [← htv_eq, h1, dist_comm] at hlt; exact lt_irrefl _ hlt
    exact ⟨t_v, ⟨lt_of_le_of_ne t_v.2.1 (Ne.symm htv0), lt_of_le_of_ne t_v.2.2 htv1⟩,
      by change 0 < (T ((kleinVal ∘ α) t_v)).re; rw [htv_eq]; exact hq_pos⟩
  have hbuild : ∀ (flip : Bool) (tL t_v tR : I),
      tL < t_v → t_v < tR →
      (chordToVertical k₀ flip (kleinVal (α tL))).re < 0 →
      0 < (chordToVertical k₀ flip (kleinVal (α t_v))).re →
      (chordToVertical k₀ flip (kleinVal (α tR))).re < 0 →
      ∃ (t₁ t₂ : I), IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂ := by
    intro flip tL t_v tR htLv htvR hreL hrev hreR
    set T := chordToVertical k₀ flip
    let φ : ℝ → ℂ := fun s ↦ T (kleinVal (α (clampUnit s)))
    have hφ_cont : Continuous φ := T.continuous.comp (hα_cont.comp continuous_clampUnit)
    have hU_open : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    obtain ⟨a, b, haL, ha_lt, hb_gt, hbR, hopen, ha_fr, hb_fr⟩ :=
      exists_exit_interval hφ_cont hU_open (show (tL : ℝ) < t_v from htLv)
        (show (t_v : ℝ) < tR from htvR)
        (by simpa [φ] using hrev)
        (by simpa [φ] using not_lt_of_ge hreL.le)
        (by simpa [φ] using not_lt_of_ge hreR.le)
    have hfr_zero : ∀ z ∈ frontier {w : ℂ | (0 : ℝ) < w.re}, z.re = 0 := fun z hz ↦ by
      have hle : z.re ≤ 0 := not_lt.mp fun hlt ↦ hz.2 (hU_open.interior_eq.symm ▸ hlt)
      have hge : 0 ≤ z.re := by
        have hsub : {w : ℂ | (0 : ℝ) < w.re} ⊆ {w : ℂ | (0 : ℝ) ≤ w.re} :=
          fun _ (hw : (0 : ℝ) < _) ↦ hw.le
        exact (isClosed_le continuous_const Complex.continuous_re).closure_subset_iff.mpr hsub hz.1
      linarith
    have ha_re : (φ a).re = 0 := hfr_zero _ ha_fr
    have hb_re : (φ b).re = 0 := hfr_zero _ hb_fr
    have ha_I : a ∈ I := ⟨tL.2.1.trans haL, (ha_lt.le.trans hb_gt.le).trans (hbR.trans tR.2.2)⟩
    have hb_I : b ∈ I := ⟨(tL.2.1.trans haL).trans (ha_lt.le.trans hb_gt.le), hbR.trans tR.2.2⟩
    let t₁ : I := ⟨a, ha_I⟩; let t₂ : I := ⟨b, hb_I⟩
    have ha_gt0 : (0 : I) < t₁ := lt_of_le_of_ne t₁.2.1 fun h0 ↦ by
      have h1 : tL = 0 := le_antisymm (le_trans (show tL ≤ t₁ from haL) h0.symm.le) tL.2.1
      have h2 : a = (tL : ℝ) :=
        le_antisymm (by rw [h1]; exact (congrArg Subtype.val h0.symm).le) haL
      have h3 : (φ a).re = (T (kleinVal (α tL))).re := by simp [φ, h2]
      linarith
    have hb_lt1 : t₂ < 1 := lt_of_le_of_ne t₂.2.2 fun h1 ↦ by
      have h2 : tR = 1 := le_antisymm tR.2.2 (le_trans h1.ge (show t₂ ≤ tR from hbR))
      have h3 : b = (tR : ℝ) :=
        le_antisymm hbR (by rw [h2]; exact (congrArg Subtype.val h1).ge)
      have h4 : (φ b).re = (T (kleinVal (α tR))).re := by simp [φ, h3]
      linarith
    have hmem_mhat (t : I) (hre0 : (T (kleinVal (α t))).re = 0) :
        α t ∈ g₀ • seamArc m (-w₀) (L_m + w₀) := by
      rw [chordToVertical_re] at hre0
      have hhd : ‖chordEnd k₀ - chordStart k₀‖⁻¹ ≠ 0 :=
        inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
      have hcr0 : TauCeti.cross2 (chordEnd k₀ - chordStart k₀)
          (kleinVal (α t) - chordStart k₀) = 0 := by
        cases flip <;> simp only [Bool.false_eq_true, ↓reduceIte] at hre0
        · exact (mul_eq_zero.mp hre0).resolve_left hhd
        · exact (mul_eq_zero.mp hre0).resolve_left (neg_ne_zero.mpr hhd)
      have hLt : α t ∈ g₀ • Set.range (geodesicLine m) := by
        change α t ∈ (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine m)
        rw [smul_geodesicLine_range]
        exact (mem_range_geodesicLine_iff_cross2_kleinVal k₀ (α t)).mpr hcr0
      exact mem_smul_mhat_of_mem_smul_geodesicLine hP_inv hm_line
        (mem_interior_P_ext_of_seamParam hL hη hηw hm_in hf t) hLt
    have ht1_re : (T (kleinVal (α t₁))).re = 0 := by
      have hca : clampUnit a = t₁ := Subtype.ext (clampUnit_of_mem ha_I)
      simpa [φ, hca] using ha_re
    have ht2_re : (T (kleinVal (α t₂))).re = 0 := by
      have hcb : clampUnit b = t₂ := Subtype.ext (clampUnit_of_mem hb_I)
      simpa [φ, hcb] using hb_re
    refine ⟨t₁, t₂, ha_gt0, ha_lt.trans hb_gt, hb_lt1, hmem_mhat t₁ ht1_re, hmem_mhat t₂ ht2_re, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ hwS
    have hpos : 0 < (T (kleinVal (α t))).re := by
      have := hopen (t : ℝ) ⟨ht.1, ht.2⟩
      simpa [φ] using this
    have hTseg : T (kleinVal (α t)) ∈ segment ℝ (T (kleinVal (α t₁))) (T (kleinVal (α t₂))) := by
      rw [← chordToVertical_image_segment]; exact ⟨_, hwS, rfl⟩
    obtain ⟨u, v, -, -, -, hEq⟩ := hTseg
    have hre0 : (T (kleinVal (α t))).re = 0 := by
      rw [← hEq]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ht1_re, ht2_re, mul_zero, add_zero]
    linarith
  by_cases hg1 : g₀ = 1
  · subst hg1
    obtain ⟨t_v, htv, htv_pos⟩ := hvis true
    obtain ⟨δ₀, hδ₀, hδ₀_b⟩ := Metric.continuousAt_iff.mp (hα_cont.continuousAt (x := 0)) r₀ hr₀
    obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.continuousAt_iff.mp (hα_cont.continuousAt (x := 1)) r₁ hr₁
    let tL : I := ⟨min (δ₀ / 2) ((t_v : ℝ) / 2),
      ⟨le_min (half_pos hδ₀).le (half_pos htv.1).le,
       (min_le_right _ _).trans (by linarith [t_v.2.2])⟩⟩
    let tR : I := ⟨max (1 - δ₁ / 2) (((t_v : ℝ) + 1) / 2),
      ⟨(le_max_right _ _).trans' (by linarith [t_v.2.1]),
       max_le (by linarith) (by linarith [t_v.2.2])⟩⟩
    have htL_pos : (0 : I) < tL := lt_min (half_pos hδ₀) (half_pos htv.1)
    have htL_lt : tL < t_v := Subtype.mk_lt_mk.mpr
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self (show (0 : ℝ) < t_v from htv.1)))
    have htR_lt1 : tR < 1 := Subtype.mk_lt_mk.mpr
      (max_lt (by linarith) (by linarith [show (t_v : ℝ) < 1 from htv.2]))
    have htR_gt : t_v < tR := Subtype.mk_lt_mk.mpr
      (lt_of_lt_of_le (by linarith [show (t_v : ℝ) < 1 from htv.2]) (le_max_right _ _))
    have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    have hreL : (chordToVertical k₀ true (kleinVal (α tL))).re < 0 := by
      have hB : kleinVal (α tL) ∈ ball (kleinVal (geodesicLine m (-η))) r₀ := by
        rw [← hα0]; apply hδ₀_b
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg tL.2.1]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀)
      have hS := ((Set.ext_iff.mp hst₀ (kleinVal (α tL))).mp ⟨hB, ⟨tL, rfl⟩⟩).2
      obtain ⟨s, hs, hsEq⟩ := segment_eq_image' ℝ (kleinVal (geodesicLine m (-η))) u₀ ▸ hS
      have hs_pos : 0 < s := lt_of_le_of_ne hs.1 fun h0 ↦ htL_pos.ne' <|
        hα_inj (by change kleinVal (α tL) = kleinVal (α 0); simp [← hsEq, ← h0, hα0])
      have hcr0 : TauCeti.cross2 (chordEnd m - chordStart m)
          (kleinVal (geodesicLine m (-η)) - chordStart m) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinVal m _).mp ⟨-η, rfl⟩
      have hcrL : 0 < TauCeti.cross2 (chordEnd m - chordStart m)
          (kleinVal (α tL) - chordStart m) := by
        have hlin : TauCeti.cross2 (chordEnd m - chordStart m) (kleinVal (α tL) - chordStart m) =
            (1 - s) * TauCeti.cross2 (chordEnd m - chordStart m)
              (kleinVal (geodesicLine m (-η)) - chordStart m) +
            s * TauCeti.cross2 (chordEnd m - chordStart m) (u₀ - chordStart m) := by
          rw [← hsEq]; simp only [TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im,
            Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [hlin, hcr0]; nlinarith
      rw [chordToVertical_re]
      simp only [↓reduceIte, neg_mul, neg_lt_zero, k₀, Subgroup.coe_one, one_mul]
      exact mul_pos (by simpa [k₀] using hhd) hcrL
    have hreR : (chordToVertical k₀ true (kleinVal (α tR))).re < 0 := by
      have hB : kleinVal (α tR) ∈ ball (kleinVal (geodesicLine m (L_m + η))) r₁ := by
        rw [← hα1]; apply hδ₁_b
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr tR.2.2)]
        have : 1 - δ₁ / 2 ≤ (tR : ℝ) := le_max_left _ _
        linarith
      have hS := ((Set.ext_iff.mp hst₁ (kleinVal (α tR))).mp ⟨hB, ⟨tR, rfl⟩⟩).2
      obtain ⟨s, hs, hsEq⟩ := segment_eq_image' ℝ u₁ (kleinVal (geodesicLine m (L_m + η))) ▸ hS
      have hs_lt : s < 1 := lt_of_le_of_ne hs.2 fun h1 ↦ htR_lt1.ne <|
        hα_inj (by change kleinVal (α tR) = kleinVal (α 1); simp [← hsEq, h1, hα1])
      have hcr1 : TauCeti.cross2 (chordEnd m - chordStart m)
          (kleinVal (geodesicLine m (L_m + η)) - chordStart m) = 0 :=
        (mem_range_geodesicLine_iff_cross2_kleinVal m _).mp ⟨L_m + η, rfl⟩
      have hcrR : 0 < TauCeti.cross2 (chordEnd m - chordStart m)
          (kleinVal (α tR) - chordStart m) := by
        have hlin : TauCeti.cross2 (chordEnd m - chordStart m) (kleinVal (α tR) - chordStart m) =
            (1 - s) * TauCeti.cross2 (chordEnd m - chordStart m) (u₁ - chordStart m) +
            s * TauCeti.cross2 (chordEnd m - chordStart m)
              (kleinVal (geodesicLine m (L_m + η)) - chordStart m) := by
          rw [← hsEq]; simp only [TauCeti.cross2_apply, Complex.sub_re, Complex.sub_im,
            Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring
        rw [hlin, hcr1]; nlinarith
      rw [chordToVertical_re]
      simp only [↓reduceIte, neg_mul, neg_lt_zero, k₀, Subgroup.coe_one, one_mul]
      exact mul_pos (by simpa [k₀] using hhd) hcrR
    obtain ⟨t₁, t₂, hB⟩ := hbuild true tL t_v tR htL_lt htR_gt hreL htv_pos hreR
    exact ⟨1, t₁, t₂, hB⟩
  · have hseg_disj : ∀ s ∈ Icc (-η) (L_m + η),
        geodesicLine m s ∉ g₀ • Set.range (geodesicLine m) := fun s hs hL ↦ by
      have hint : geodesicLine m s ∈ interior P_ext :=
        hm_in ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      have hgm : geodesicLine m s ∈ g₀ • seamArc m (-w₀) (L_m + w₀) :=
        mem_smul_mhat_of_mem_smul_geodesicLine hP_inv hm_line hint hL
      have hm1 : geodesicLine m s ∈ seamArc m (-w₀) (L_m + w₀) :=
        seamArc_def m (-w₀) (L_m + w₀) ▸ ⟨s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      exact Set.disjoint_left.mp (hm_disj g₀ hg1) hgm hm1
    let sfn : ℝ → ℝ := fun s ↦ TauCeti.cross2 (chordEnd k₀ - chordStart k₀)
      (kleinVal (geodesicLine m s) - chordStart k₀)
    have hsfn_cont : Continuous sfn := by
      have hk : Continuous (fun s : ℝ ↦ kleinVal (geodesicLine m s) - chordStart k₀) :=
        (continuous_subtype_val.comp (kleinHomeomorph.continuous.comp
          (isometry_geodesicLine m).continuous)).sub continuous_const
      simp_rw [sfn, TauCeti.cross2_apply]
      exact (continuous_const.mul (Complex.continuous_im.comp hk)).sub
        (continuous_const.mul (Complex.continuous_re.comp hk))
    have hsfn_nz : ∀ s ∈ Icc (-η) (L_m + η), sfn s ≠ 0 := fun s hs h0 ↦
      hseg_disj s hs (by
        change geodesicLine m s ∈ (g₀ : PSL(2, ℝ)) • Set.range (geodesicLine m)
        rw [smul_geodesicLine_range]
        exact (mem_range_geodesicLine_iff_cross2_kleinVal k₀ _).mpr h0)
    have hsame_sign : (0 < sfn (-η) ∧ 0 < sfn (L_m + η)) ∨ (sfn (-η) < 0 ∧ sfn (L_m + η) < 0) := by
      rcases lt_or_gt_of_ne (hsfn_nz (-η) (left_mem_Icc.mpr (by linarith))) with hneg | hpos
      · refine Or.inr ⟨hneg, lt_of_le_of_ne (le_of_not_gt fun hpos1 ↦ ?_)
          (hsfn_nz (L_m + η) (right_mem_Icc.mpr (by linarith)))⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (show -η ≤ L_m + η by linarith)
          hsfn_cont.continuousOn ⟨hneg.le, hpos1.le⟩
        exact hsfn_nz s hs hs0
      · refine Or.inl ⟨hpos, lt_of_le_of_ne (le_of_not_gt fun hneg1 ↦ ?_)
          (hsfn_nz (L_m + η) (right_mem_Icc.mpr (by linarith))).symm⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' (show -η ≤ L_m + η by linarith)
          hsfn_cont.continuousOn ⟨hneg1.le, hpos.le⟩
        exact hsfn_nz s hs hs0
    have hhd : 0 < ‖chordEnd k₀ - chordStart k₀‖⁻¹ :=
      inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr (chordStart_ne_chordEnd k₀).symm))
    rcases hsame_sign with ⟨hp0, hp1⟩ | ⟨hn0, hn1⟩
    · obtain ⟨t_v, htv, htv_pos⟩ := hvis true
      have hre0 : (chordToVertical k₀ true (kleinVal (α 0))).re < 0 := by
        rw [chordToVertical_re, hα0]; simp only [↓reduceIte, neg_mul, neg_lt_zero]
        exact mul_pos hhd hp0
      have hre1 : (chordToVertical k₀ true (kleinVal (α 1))).re < 0 := by
        rw [chordToVertical_re, hα1]; simp only [↓reduceIte, neg_mul, neg_lt_zero]
        exact mul_pos hhd hp1
      obtain ⟨t₁, t₂, hB⟩ := hbuild true 0 t_v 1 htv.1 htv.2 hre0 htv_pos hre1
      exact ⟨g₀, t₁, t₂, hB⟩
    · obtain ⟨t_v, htv, htv_pos⟩ := hvis false
      have hre0 : (chordToVertical k₀ false (kleinVal (α 0))).re < 0 := by
        rw [chordToVertical_re, hα0]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_neg_of_pos_of_neg hhd hn0
      have hre1 : (chordToVertical k₀ false (kleinVal (α 1))).re < 0 := by
        rw [chordToVertical_re, hα1]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact mul_neg_of_pos_of_neg hhd hn1
      obtain ⟨t₁, t₂, hB⟩ := hbuild false 0 t_v 1 htv.1 htv.2 hre0 htv_pos hre1
      exact ⟨g₀, t₁, t₂, hB⟩

private lemma no_smul_ssubset_compact {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {K : Set ℍ} (hK_cpt : IsCompact K) (hK_ne : K.Nonempty) (g : G) : ¬ (g • K ⊂ K) := by
  intro hss
  have hpow : ∀ n : ℕ, (g ^ (n + 1)) • K ⊆ g • K := by
    intro n; induction n with
    | zero => rw [pow_one]
    | succ k ih =>
      rw [pow_succ', mul_smul]
      exact (smul_set_mono ih).trans (smul_set_mono hss.subset)
  have hfin : {h : G | (h • K ∩ K).Nonempty}.Finite :=
    (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := G) hK_cpt hK_cpt).subset
      fun h hh ↦ by
        simpa only [Set.mem_ofPred_eq, Set.not_disjoint_iff_nonempty_inter, Set.image_smul] using hh
  have hmem : ∀ n : ℕ, g ^ (n + 1) ∈ {h : G | (h • K ∩ K).Nonempty} := fun n ↦ by
    obtain ⟨x, hx⟩ := hK_ne
    exact ⟨(g ^ (n + 1)) • x, ⟨x, hx, rfl⟩, hss.subset (hpow n ⟨x, hx, rfl⟩)⟩
  obtain ⟨n₁, _, n₂, _, hne, hEq⟩ :=
    Set.Infinite.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ ↦ g ^ (n + 1))
      Set.infinite_univ (fun n _ ↦ hmem n) hfin
  have hord : ∃ k : ℕ, 0 < k ∧ g ^ k = 1 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨n₂ - n₁, Nat.sub_pos_of_lt hlt, ?_⟩
      have h1 : g ^ (n₁ + 1) * g ^ (n₂ - n₁) = g ^ (n₁ + 1) * 1 := by
        rw [← pow_add, mul_one, show n₁ + 1 + (n₂ - n₁) = n₂ + 1 by omega]; exact hEq.symm
      exact mul_left_cancel h1
    · refine ⟨n₁ - n₂, Nat.sub_pos_of_lt hgt, ?_⟩
      have h1 : g ^ (n₂ + 1) * g ^ (n₁ - n₂) = g ^ (n₂ + 1) * 1 := by
        rw [← pow_add, mul_one, show n₂ + 1 + (n₁ - n₂) = n₁ + 1 by omega]; exact hEq
      exact mul_left_cancel h1
  obtain ⟨k, hk_pos, hgk⟩ := hord
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hK_sub : K ⊆ g • K := by simpa [hgk] using hpow m
  exact hss.2 hK_sub

/-- **Existence of a minimal weak seam bigon**: whenever `seamCrossings` is nonempty, there exists
a weak seam bigon `(g₀, t₁, t₂)` that is minimal under the strict partial order
`b₁ ≺ b₂ :↔ ∃ h : G, h • B_H(b₁) ⊂ B_H(b₂)`. -/
theorem exists_minimal_seamWeakBigon {G : Subgroup PSL(2, ℝ)} [DiscreteTopology G]
    {P_ext M : Set ℍ} (hP_inv : ∀ g : G, g • P_ext = P_ext)
    (hP_convex : Convex ℝ (kleinVal '' interior P_ext))
    (hM_inv : ∀ g : G, g • M = M)
    (hM_escape : ∀ z ∈ M, ∃ C : Set ℍ, IsConnected C ∧ C ⊆ M ∧ z ∈ C ∧
      (C ∩ (interior P_ext)ᶜ).Nonempty)
    {m : PSL(2, ℝ)} {L_m w₀ η : ℝ} (hL : 0 < L_m) (hη : 0 < η) (hηw : η < w₀)
    (hm_in : geodesicLine m '' Ioo (-w₀) (L_m + w₀) ⊆ interior P_ext)
    (hm_line : Set.range (geodesicLine m) ∩ interior P_ext ⊆ seamArc m (-w₀) (L_m + w₀))
    (hm_disj : ∀ g : G, g ≠ 1 → Disjoint (g • seamArc m (-w₀) (L_m + w₀))
      (seamArc m (-w₀) (L_m + w₀)))
    (hM_disj : Disjoint M (seamArc m (-w₀) (L_m + w₀)))
    {f : ℍ ≃ₜ ℍ} (hf : IsTransverseSeamMap G P_ext M m L_m w₀ η f)
    (hne : (seamCrossings G m L_m w₀ η f).Nonempty) :
    ∃ (g₀ : G) (t₁ t₂ : I), IsSeamWeakBigon G m L_m w₀ η f g₀ t₁ t₂ ∧
      ∀ (g' : G) (s₁ s₂ : I), IsSeamWeakBigon G m L_m w₀ η f g' s₁ s₂ →
        ∀ h : G, ¬ (h • seamBigonDiskH m L_m η f s₁ s₂ ⊂ seamBigonDiskH m L_m η f t₁ t₂) := by
  classical
  set X := seamCrossings G m L_m w₀ η f
  have hX_fin : X.Finite := ((isTransverseSeamMap_def ..).mp hf).2.2.2.2.2.2.1
  let BSet : Set (I × I) := {p : I × I | ∃ g : G, IsSeamWeakBigon G m L_m w₀ η f g p.1 p.2}
  have hB_sub : BSet ⊆ X ×ˢ X := by
    rintro ⟨t₁, t₂⟩ ⟨g, h0, h12, h21, h1m, h2m, -⟩
    exact ⟨⟨⟨h0, h12.trans h21⟩, g, h1m⟩, ⟨⟨h0.trans h12, h21⟩, g, h2m⟩⟩
  have hB_fin : BSet.Finite := (hX_fin.prod hX_fin).subset hB_sub
  obtain ⟨g_init, t₁_init, t₂_init, hB_init⟩ :=
    exists_seamWeakBigon_of_crossing hP_inv hL hη hηw hm_in hm_line hm_disj hf hne
  have hB_ne : BSet.Nonempty := ⟨(t₁_init, t₂_init), g_init, hB_init⟩
  let rel : I × I → I × I → Prop := fun p q ↦
    ∃ h : G, h • seamBigonDiskH m L_m η f p.1 p.2 ⊂ seamBigonDiskH m L_m η f q.1 q.2
  have hrel_trans : ∀ p q r, rel p q → rel q r → rel p r := by
    rintro p q r ⟨h₁, h1⟩ ⟨h₂, h2⟩
    refine ⟨h₂ * h₁, ?_⟩
    rw [mul_smul]
    exact ssubset_of_ssubset_of_subset
      (ssubset_iff_subset_ne.mpr ⟨smul_set_mono h1.subset, fun hEq ↦ h1.ne <| by
        have := congrArg (h₂⁻¹ • ·) hEq; simpa [inv_smul_smul] using this⟩) h2.subset
  have hrel_irrefl : ∀ p ∈ BSet, ¬ rel p p := by
    rintro ⟨t₁, t₂⟩ ⟨g, hB⟩ ⟨h, hss⟩
    have hH_cpt := (seamBigon_jordan_and_compact hP_convex hM_inv hM_escape hL hη hηw hm_in
      hM_disj hf hB).2.2.1
    have hH_ne : (seamBigonDiskH m L_m η f t₁ t₂).Nonempty :=
      ⟨f (seamParam m (-η) (L_m + η) t₁), TauCeti.subset_filledHull
        (Or.inl ⟨t₁, left_mem_Icc.mpr ((isSeamWeakBigon_def ..).mp hB).2.1.le, rfl⟩)⟩
    exact no_smul_ssubset_compact hH_cpt hH_ne h hss
  have hfin_min : ∀ (S : Finset (I × I)), S.Nonempty → (∀ p ∈ S, p ∈ BSet) →
      ∃ p ∈ S, ∀ q ∈ S, ¬ rel q p := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro hne; exact absurd hne Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _ hsub
      rcases s.eq_empty_or_nonempty with rfl | hs_ne
      · exact ⟨a, Finset.mem_singleton_self a, fun q hq ↦ by
          rw [Finset.mem_singleton.mp hq]
          exact hrel_irrefl a (hsub a (Finset.mem_singleton_self a))⟩
      · obtain ⟨p, hp, hp_min⟩ := ih hs_ne fun q hq ↦ hsub q (Finset.mem_insert_of_mem hq)
        by_cases hap : rel a p
        · refine ⟨a, Finset.mem_insert_self a s, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hrel_irrefl q (hsub q (Finset.mem_insert_self q s))
          · exact fun hqa ↦ hp_min q hqs (hrel_trans q a p hqa hap)
        · refine ⟨p, Finset.mem_insert_of_mem hp, fun q hq ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hqs
          · exact hap
          · exact hp_min q hqs
  obtain ⟨⟨t₁, t₂⟩, hmem, hmin⟩ := hfin_min hB_fin.toFinset
    (hB_fin.toFinset_nonempty.mpr hB_ne) (fun _ hp ↦ hB_fin.mem_toFinset.mp hp)
  obtain ⟨g₀, hB₀⟩ := hB_fin.mem_toFinset.mp hmem
  exact ⟨g₀, t₁, t₂, hB₀, fun g' s₁ s₂ hB' h hss ↦
    hmin (s₁, s₂) (hB_fin.mem_toFinset.mpr ⟨g', hB'⟩) ⟨h, hss⟩⟩

end MinimalSeamWeakBigon

end TauCeti.UpperHalfPlane

end
