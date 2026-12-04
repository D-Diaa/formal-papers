module

public import PaperLib.Geometry.MeanCurvatureBernstein.FlatConeRigidity

import PaperLib.Geometry.MeanCurvatureBernstein.CylinderSlicing
import PaperLib.Geometry.MeanCurvatureBernstein.MinimizerVarifold
import PaperLib.Geometry.MeanCurvatureBernstein.TiltExcess
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.BoundedVariation.Ball

/-!
# Planar Perimeter-Minimizing Cone Rigidity (`ℝ²`)

This module proves the two-dimensional base case (`cone_ae_eq_halfSpace_fin_two`) for Simons's
cone classification: every measurable global perimeter-minimizing cone `C ⊂ ℝ²` with
`0 ∈ perimeterSupport ⊤ C` agrees a.e. with a half-plane `{z | ⟪z, ν⟫ < 0}` (`‖ν‖ = 1`).

## Proof outline
1. **Smoothness away from `0`**: `isSmoothMinimalCone_of_lower_dim_cone_rigidity` (`m = 1`) paired
   with `cone_ae_eq_halfSpace_fin_one` yields `IsSmoothMinimalCone C`.
2. **Finiteness of unit-circle intersection**: near any
   `z ∈ S := perimeterSupport ⊤ C ∩ sphere 0 1`,
   a 1D `SmoothMinimalChart` has affine coordinate map `t ↦ c.coord (t • z)` surjecting onto a ball
   around `c.coord z`, isolating `z` in `S`; compactness of `sphere 0 1` makes `S` finite.
3. **At most three rays**: each ray `(fun t ↦ t • p) '' Ioo 0 1` has `μHE[1]`-measure `1`, so
   `two_mul_perimeter_ball_le` at radius `1` gives `2 * S.ncard ≤ 2 * π < 8`, hence `S.ncard ≤ 3`.
4. **Exclusion of `0, 1, 3` rays**: the complement of `0`, `1`, or `3` rays decomposes into
   connected open regions disjoint from `perimeterSupport ⊤ C` (`empty_or_full_of_isConnected_...`),
   each a.e. empty or full. For `0` or `1` ray this contradicts `0 ∈ perimeterSupport ⊤ C`; for `3`
   rays the three alternating sectors adjacent across `p₁, p₂, p₃` cannot be 2-colored.
5. **Collinearity of two rays**: for `S = {p₁, p₂}`, testing the first variation of
   `perimeterVarifold ⊤ C` against `X(z) = smoothStepDown (1/16) (9/16) (‖z‖²) • (p₁ + p₂)` yields
   `0 = -‖p₁ + p₂‖²`, forcing `p₂ = -p₁` and `C =ᵐ[volume] {z | ⟪z, ν⟫ < 0}`.
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section PlanarGeometry

/-- Counterclockwise 90-degree rotation `(x₀, x₁) ↦ (-x₁, x₀)` on `ℝ²`. -/
private noncomputable def rot90 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]

private lemma rot90_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 0 = -v 1 := rfl

private lemma rot90_apply_one (v : EuclideanSpace ℝ (Fin 2)) : rot90 v 1 = v 0 := rfl

private lemma inner_rot90_self (v : EuclideanSpace ℝ (Fin 2)) : ⟪v, rot90 v⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one]
  ring

private lemma inner_rot90_skew (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, rot90 v⟫ = -⟪v, rot90 u⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one]
  ring

private lemma norm_rot90 (v : EuclideanSpace ℝ (Fin 2)) : ‖rot90 v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, rot90_apply_zero, rot90_apply_one]
  ring

private lemma inner_rot90_eq_zero_iff {u v : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, rot90 v⟫ = 0 ↔ u = v ∨ u = -v := by
  constructor
  · intro h0
    rw [PiLp.inner_apply, Fin.sum_univ_two] at h0
    simp only [RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one] at h0
    have hu2 : (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hu
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using this
    have hv2 : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by
      have := congrArg (· ^ 2) hv
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa only [Real.norm_eq_abs, sq_abs, one_pow] using this
    have hdot_sq : (⟪u, v⟫) ^ 2 = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u 0 * (-v 1) + u 1 * v 0)]
    rcases sq_eq_one_iff.mp hdot_sq with h1 | hm1
    · left
      have hsub : ‖u - v‖ ^ 2 = 0 := by
        rw [norm_sub_sq_real, hu, hv, h1]; ring
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub))
    · right
      have hadd : ‖u + v‖ ^ 2 = 0 := by
        rw [norm_add_sq_real, hu, hv, hm1]; ring
      exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp hadd))
  · rintro (rfl | rfl)
    · exact inner_rot90_self _
    · rw [inner_neg_left, inner_rot90_self, neg_zero]

/-- Any three distinct unit vectors in `ℝ²` can be ordered as `(p₁, p₂, p₃)` with
`⟪p₂, rot90 p₁⟫ > 0` and `⟪p₃, rot90 p₂⟫ > 0`. -/
private lemma exists_ordered_triple_of_three_unit {a b c : EuclideanSpace ℝ (Fin 2)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2),
      ({p₁, p₂, p₃} : Set _) = {a, b, c} ∧ 0 < ⟪p₂, rot90 p₁⟫ ∧ 0 < ⟪p₃, rot90 p₂⟫ := by
  have hneg_of_zero {u v : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : u ≠ v)
      (h0 : ⟪v, rot90 u⟫ = 0) : v = -u :=
    ((inner_rot90_eq_zero_iff hv hu).mp h0).resolve_left huv.symm
  have hne_of_neg {u v w : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
      (hv : v = -u) (hvu : w ≠ u) (hvw : w ≠ v) : ⟪w, rot90 u⟫ ≠ 0 := by
    intro h0
    rcases (inner_rot90_eq_zero_iff hw hu).mp h0 with rfl | rfl
    · exact hvu rfl
    · exact hvw hv.symm
  have hrot_neg (x : EuclideanSpace ℝ (Fin 2)) : rot90 (-x) = -rot90 x := by
    ext i; fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]
  rcases lt_trichotomy ⟪b, rot90 a⟫ 0 with hab_lt | hab_eq | hab_gt
  · rcases lt_trichotomy ⟪c, rot90 b⟫ 0 with hbc_lt | hbc_eq | hbc_gt
    · refine ⟨c, b, a, by ext x; simp; tauto, ?_, ?_⟩
      · rw [inner_rot90_skew]; linarith
      · rw [inner_rot90_skew]; linarith
    · have hcb : c = -b := hneg_of_zero hb hc hbc hbc_eq
      refine ⟨b, a, c, by ext x; simp; tauto, ?_, ?_⟩
      · rw [inner_rot90_skew]; linarith
      · rw [hcb, inner_neg_left]; linarith
    · rcases lt_trichotomy ⟪a, rot90 c⟫ 0 with hca_lt | hca_eq | hca_gt
      · refine ⟨b, a, c, by ext x; simp; tauto, ?_, ?_⟩
        · rw [inner_rot90_skew]; linarith
        · rw [inner_rot90_skew]; linarith
      · exfalso
        have hac : a = -c := hneg_of_zero hc ha hca hca_eq
        rw [hac, hrot_neg, inner_neg_right, inner_rot90_skew, neg_neg] at hab_lt
        linarith
      · exact ⟨b, c, a, by ext x; simp; tauto, hbc_gt, hca_gt⟩
  · have hba : b = -a := hneg_of_zero ha hb hab hab_eq
    have hca_ne : ⟪c, rot90 a⟫ ≠ 0 := hne_of_neg ha hc hba hca hbc.symm
    have hcb_eq : ⟪c, rot90 b⟫ = -⟪c, rot90 a⟫ := by
      rw [hba, hrot_neg, inner_neg_right]
    rcases lt_or_gt_of_ne hca_ne with hca_lt | hca_gt
    · refine ⟨b, c, a, by ext x; simp; tauto, ?_, ?_⟩
      · linarith
      · rw [inner_rot90_skew]; linarith
    · refine ⟨a, c, b, by ext x; simp; tauto, hca_gt, ?_⟩
      rw [inner_rot90_skew]; linarith
  · rcases lt_trichotomy ⟪c, rot90 b⟫ 0 with hbc_lt | hbc_eq | hbc_gt
    · rcases lt_trichotomy ⟪a, rot90 c⟫ 0 with hca_lt | hca_eq | hca_gt
      · refine ⟨a, c, b, by ext x; simp; tauto, ?_, ?_⟩
        · rw [inner_rot90_skew]; linarith
        · rw [inner_rot90_skew]; linarith
      · exfalso
        have hac : a = -c := hneg_of_zero hc ha hca hca_eq
        rw [hac, hrot_neg, inner_neg_right, inner_rot90_skew, neg_neg] at hab_gt
        linarith
      · exact ⟨c, a, b, by ext x; simp; tauto, hca_gt, hab_gt⟩
    · have hcb : c = -b := hneg_of_zero hb hc hbc hbc_eq
      refine ⟨c, a, b, by ext x; simp; tauto, ?_, hab_gt⟩
      rw [hcb, hrot_neg, inner_neg_right, inner_rot90_skew, neg_neg]
      exact hab_gt
    · exact ⟨a, b, c, rfl, hab_gt, hbc_gt⟩

/-- Open half-plane `{z | 0 < ⟪z, w⟫}` is convex, hence preconnected. -/
private lemma isPreconnected_openHalfPlane_pos (w : EuclideanSpace ℝ (Fin 2)) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | 0 < ⟪z, w⟫} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  change 0 < ⟪a • x + b • y, w⟫
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hy
  · nlinarith [show 0 < ⟪x, w⟫ from hx, show 0 < ⟪y, w⟫ from hy]

/-- Open wedge `{z | 0 < ⟪z, w₁⟫ ∧ ⟪z, w₂⟫ < 0}` is convex, hence preconnected. -/
private lemma isPreconnected_openWedge (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    IsPreconnected {z : EuclideanSpace ℝ (Fin 2) | 0 < ⟪z, w₁⟫ ∧ ⟪z, w₂⟫ < 0} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  refine ⟨?_, ?_⟩
  · change 0 < ⟪a • x + b • y, w₁⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hy.1
    · nlinarith [show 0 < ⟪x, w₁⟫ from hx.1, show 0 < ⟪y, w₁⟫ from hy.1]
  · change ⟪a • x + b • y, w₂⟫ < 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp only [zero_mul, one_mul, zero_add]; exact hy.2
    · nlinarith [show ⟪x, w₂⟫ < 0 from hx.2, show ⟪y, w₂⟫ < 0 from hy.2]

/-- A line `{z | ⟪z, w⟫ = 0}` with `‖w‖ = 1` has zero 2D Lebesgue measure. -/
private lemma volume_line_eq_zero {w : EuclideanSpace ℝ (Fin 2)} (hw : ‖w‖ = 1) :
    volume {z : EuclideanSpace ℝ (Fin 2) | ⟪z, w⟫ = 0} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := (ℝ ∙ w)ᗮ
  have hS_eq : {z : EuclideanSpace ℝ (Fin 2) | ⟪z, w⟫ = 0} = (S : Set _) := by
    ext z
    simp only [S, SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    rfl
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hw_mem : w ∈ S := by rw [htop]; exact Submodule.mem_top
    have h0 : ⟪w, w⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_mem
    rw [real_inner_self_eq_norm_sq, hw] at h0
    norm_num at h0
  rw [hS_eq]
  exact Measure.addHaar_submodule volume S hS_ne

/-- If a punctured ball around `p ∈ perimeterSupport ⊤ C` (minus the line `ℝ ∙ p`) is covered by
`V₁ ∪ V₂`, then `V₁` and `V₂` cannot both be a.e. empty in `C` nor both a.e. full in `C`. -/
private lemma not_same_side_of_mem_perimeterSupport
    {C V₁ V₂ : Set (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ perimeterSupport (⊤ : Opens _) C) (hp_norm : ‖p‖ = 1)
    {δ : ℝ} (hδ : 0 < δ)
    (hcov : ball p δ \ {z | ⟪z, rot90 p⟫ = 0} ⊆ V₁ ∪ V₂) :
    ¬ (volume (C ∩ V₁) = 0 ∧ volume (C ∩ V₂) = 0) ∧
      ¬ (volume (V₁ \ C) = 0 ∧ volume (V₂ \ C) = 0) := by
  have hline : volume {z : EuclideanSpace ℝ (Fin 2) | ⟪z, rot90 p⟫ = 0} = 0 :=
    volume_line_eq_zero (by rw [norm_rot90, hp_norm])
  obtain ⟨hpos1, hpos2⟩ := hp.2 δ hδ
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hsub : C ∩ ball p δ ⊆ (C ∩ V₁) ∪ (C ∩ V₂) ∪ {z | ⟪z, rot90 p⟫ = 0} := fun z ⟨hzC, hzb⟩ ↦ by
      by_cases hzL : ⟪z, rot90 p⟫ = 0
      · exact Or.inr hzL
      · rcases hcov ⟨hzb, hzL⟩ with hz1 | hz2
        · exact Or.inl (Or.inl ⟨hzC, hz1⟩)
        · exact Or.inl (Or.inr ⟨hzC, hz2⟩)
    exact hpos1.ne' (measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) hline))
  · have hsub : ball p δ \ C ⊆ (V₁ \ C) ∪ (V₂ \ C) ∪ {z | ⟪z, rot90 p⟫ = 0} := fun z ⟨hzb, hzC⟩ ↦ by
      by_cases hzL : ⟪z, rot90 p⟫ = 0
      · exact Or.inr hzL
      · rcases hcov ⟨hzb, hzL⟩ with hz1 | hz2
        · exact Or.inl (Or.inl ⟨hz1, hzC⟩)
        · exact Or.inl (Or.inr ⟨hz2, hzC⟩)
    exact hpos2.ne' (measure_mono_null hsub (measure_union_null (measure_union_null h1 h2) hline))

/-- Exclusion of three rays: a set `C ⊂ ℝ²` cannot have `perimeterSupport ⊤ C` consisting of `0`
and exactly three open rays from `0`. -/
private lemma not_three_rays_perimeterSupport {C : Set (EuclideanSpace ℝ (Fin 2))}
    {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hp₁_norm : ‖p₁‖ = 1) (hp₂_norm : ‖p₂‖ = 1) (hp₃_norm : ‖p₃‖ = 1)
    (h12 : 0 < ⟪p₂, rot90 p₁⟫) (h23 : 0 < ⟪p₃, rot90 p₂⟫)
    (hp₁ : p₁ ∈ perimeterSupport (⊤ : Opens _) C)
    (hp₂ : p₂ ∈ perimeterSupport (⊤ : Opens _) C)
    (hp₃ : p₃ ∈ perimeterSupport (⊤ : Opens _) C)
    (hsupp : perimeterSupport (⊤ : Opens _) C ⊆
      {0} ∪ {z | ∃ t : ℝ, 0 < t ∧ (z = t • p₁ ∨ z = t • p₂ ∨ z = t • p₃)}) : False := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hopen_pos (w : E) : IsOpen {z : E | 0 < ⟪z, w⟫} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hopen_neg (w : E) : IsOpen {z : E | ⟪z, w⟫ < 0} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  let U₁₂ : Opens E := ⟨{z | 0 < ⟪z, rot90 p₁⟫ ∧ ⟪z, rot90 p₂⟫ < 0},
    (hopen_pos _).inter (hopen_neg _)⟩
  let U₂₃ : Opens E := ⟨{z | 0 < ⟪z, rot90 p₂⟫ ∧ ⟪z, rot90 p₃⟫ < 0},
    (hopen_pos _).inter (hopen_neg _)⟩
  have hU₁₂_conn : IsConnected (U₁₂ : Set E) := by
    refine ⟨⟨p₁ + p₂, ?_, ?_⟩, isPreconnected_openWedge (rot90 p₁) (rot90 p₂)⟩
    · rw [inner_add_left, inner_rot90_self, zero_add]; exact h12
    · rw [inner_add_left, inner_rot90_self, add_zero, inner_rot90_skew]; linarith
  have hU₂₃_conn : IsConnected (U₂₃ : Set E) := by
    refine ⟨⟨p₂ + p₃, ?_, ?_⟩, isPreconnected_openWedge (rot90 p₂) (rot90 p₃)⟩
    · rw [inner_add_left, inner_rot90_self, zero_add]; exact h23
    · rw [inner_add_left, inner_rot90_self, add_zero, inner_rot90_skew]; linarith
  have hU₁₂_disj : Disjoint (U₁₂ : Set E) (perimeterSupport (⊤ : Opens _) C) := by
    refine Set.disjoint_left.mpr fun z ⟨hz1, hz2⟩ hzs ↦ ?_
    rcases hsupp hzs with rfl | ⟨t, ht, rfl | rfl | rfl⟩
    · rw [inner_zero_left] at hz1; exact hz1.false
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz1; exact hz1.false
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz2; exact hz2.false
    · rw [real_inner_smul_left] at hz2
      have : 0 < t * ⟪p₃, rot90 p₂⟫ := mul_pos ht h23
      linarith
  have hU₂₃_disj : Disjoint (U₂₃ : Set E) (perimeterSupport (⊤ : Opens _) C) := by
    refine Set.disjoint_left.mpr fun z ⟨hz1, hz2⟩ hzs ↦ ?_
    rcases hsupp hzs with rfl | ⟨t, ht, rfl | rfl | rfl⟩
    · rw [inner_zero_left] at hz1; exact hz1.false
    · rw [real_inner_smul_left, inner_rot90_skew] at hz1
      have : t * -⟪p₂, rot90 p₁⟫ < 0 := mul_neg_of_pos_of_neg ht (by linarith)
      linarith
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz1; exact hz1.false
    · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz2; exact hz2.false
  have hcase12 := empty_or_full_of_isConnected_disjoint_perimeterSupport hU₁₂_conn hU₁₂_disj
  have hcase23 := empty_or_full_of_isConnected_disjoint_perimeterSupport hU₂₃_conn hU₂₃_disj
  -- Neighborhood around `p₂` shows `U₁₂` and `U₂₃` lie on opposite sides of `C`.
  have hsep2 : ¬ (volume (C ∩ U₁₂) = 0 ∧ volume (C ∩ U₂₃) = 0) ∧
      ¬ (volume ((U₁₂ : Set E) \ C) = 0 ∧ volume ((U₂₃ : Set E) \ C) = 0) := by
    have hopen : IsOpen ({z : E | 0 < ⟪z, rot90 p₁⟫} ∩ {z : E | ⟪z, rot90 p₃⟫ < 0}) :=
      (hopen_pos _).inter (hopen_neg _)
    have hp₂_mem : p₂ ∈ {z : E | 0 < ⟪z, rot90 p₁⟫} ∩ {z : E | ⟪z, rot90 p₃⟫ < 0} :=
      ⟨h12, show ⟪p₂, rot90 p₃⟫ < 0 by rw [inner_rot90_skew]; linarith⟩
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p₂ hp₂_mem
    refine not_same_side_of_mem_perimeterSupport hp₂ hp₂_norm hδ fun z ⟨hzb, hzL⟩ ↦ ?_
    obtain ⟨hz1, hz3⟩ := hball hzb
    rcases lt_or_gt_of_ne hzL with hlt | hgt
    · exact Or.inl ⟨hz1, hlt⟩
    · exact Or.inr ⟨hgt, hz3⟩
  -- Construct `U₃₁` depending on whether `⟪p₁, rot90 p₃⟫ > 0` or `≤ 0`.
  have hex_U₃₁ : ∃ U₃₁ : Opens E, IsConnected (U₃₁ : Set E) ∧
      Disjoint (U₃₁ : Set E) (perimeterSupport (⊤ : Opens _) C) ∧
      (¬ (volume (C ∩ U₁₂) = 0 ∧ volume (C ∩ U₃₁) = 0) ∧
        ¬ (volume ((U₁₂ : Set E) \ C) = 0 ∧ volume ((U₃₁ : Set E) \ C) = 0)) ∧
      (¬ (volume (C ∩ U₂₃) = 0 ∧ volume (C ∩ U₃₁) = 0) ∧
        ¬ (volume ((U₂₃ : Set E) \ C) = 0 ∧ volume ((U₃₁ : Set E) \ C) = 0)) := by
    by_cases h31 : 0 < ⟪p₁, rot90 p₃⟫
    · let U₃₁ : Opens E := ⟨{z | 0 < ⟪z, rot90 p₃⟫ ∧ ⟪z, rot90 p₁⟫ < 0},
        (hopen_pos _).inter (hopen_neg _)⟩
      refine ⟨U₃₁, ?_, ?_, ?_, ?_⟩
      · refine ⟨⟨p₃ + p₁, ?_, ?_⟩, isPreconnected_openWedge (rot90 p₃) (rot90 p₁)⟩
        · rw [inner_add_left, inner_rot90_self, zero_add]; exact h31
        · rw [inner_add_left, inner_rot90_self, add_zero, inner_rot90_skew]; linarith
      · refine Set.disjoint_left.mpr fun z ⟨hz1, hz2⟩ hzs ↦ ?_
        rcases hsupp hzs with rfl | ⟨t, ht, rfl | rfl | rfl⟩
        · rw [inner_zero_left] at hz1; exact hz1.false
        · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz2; exact hz2.false
        · rw [real_inner_smul_left] at hz2; linarith [mul_pos ht h12]
        · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at hz1; exact hz1.false
      · have hopen := (hopen_neg (rot90 p₂)).inter (hopen_pos (rot90 p₃))
        have hmem : p₁ ∈ {z : E | ⟪z, rot90 p₂⟫ < 0} ∩ {z : E | 0 < ⟪z, rot90 p₃⟫} :=
          ⟨show ⟪p₁, rot90 p₂⟫ < 0 by rw [inner_rot90_skew]; linarith, h31⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p₁ hmem
        refine not_same_side_of_mem_perimeterSupport hp₁ hp₁_norm hδ fun z ⟨hzb, hzL⟩ ↦ ?_
        obtain ⟨hz2, hz3⟩ := hball hzb
        rcases lt_or_gt_of_ne hzL with hlt | hgt
        · exact Or.inr ⟨hz3, hlt⟩
        · exact Or.inl ⟨hgt, hz2⟩
      · have hopen := (hopen_pos (rot90 p₂)).inter (hopen_neg (rot90 p₁))
        have hmem : p₃ ∈ {z : E | 0 < ⟪z, rot90 p₂⟫} ∩ {z : E | ⟪z, rot90 p₁⟫ < 0} :=
          ⟨h23, show ⟪p₃, rot90 p₁⟫ < 0 by rw [inner_rot90_skew]; linarith⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen p₃ hmem
        refine not_same_side_of_mem_perimeterSupport hp₃ hp₃_norm hδ fun z ⟨hzb, hzL⟩ ↦ ?_
        obtain ⟨hz2, hz1⟩ := hball hzb
        rcases lt_or_gt_of_ne hzL with hlt | hgt
        · exact Or.inl ⟨hz2, hlt⟩
        · exact Or.inr ⟨hgt, hz1⟩
    · push Not at h31
      let U₃₁ : Opens E := ⟨{z | 0 < ⟪z, rot90 p₃⟫ ∨ ⟪z, rot90 p₁⟫ < 0},
        (hopen_pos _).union (hopen_neg _)⟩
      refine ⟨U₃₁, ?_, ?_, ?_, ?_⟩
      · have hmem_l : -p₂ ∈ {z : E | 0 < ⟪z, rot90 p₃⟫} := by
          change 0 < ⟪-p₂, rot90 p₃⟫; rw [inner_neg_left, inner_rot90_skew, neg_neg]; exact h23
        have hmem_r : -p₂ ∈ {z : E | ⟪z, rot90 p₁⟫ < 0} := by
          change ⟪-p₂, rot90 p₁⟫ < 0; rw [inner_neg_left]; linarith
        refine ⟨⟨-p₂, Or.inl hmem_l⟩, ?_⟩
        have hpr2 : IsPreconnected {z : E | ⟪z, rot90 p₁⟫ < 0} := by
          have heq : {z : E | ⟪z, rot90 p₁⟫ < 0} = {z : E | 0 < ⟪z, -rot90 p₁⟫} := by
            ext z; simp [inner_neg_right]
          rw [heq]; exact isPreconnected_openHalfPlane_pos (-rot90 p₁)
        exact (isPreconnected_openHalfPlane_pos (rot90 p₃)).union (-p₂) hmem_l hmem_r hpr2
      · refine Set.disjoint_left.mpr fun z hzU hzs ↦ ?_
        rcases hsupp hzs with rfl | ⟨t, ht, rfl | rfl | rfl⟩
        · rcases hzU with h | h <;> (rw [inner_zero_left] at h; exact h.false)
        · rcases hzU with h | h
          · rw [real_inner_smul_left] at h; nlinarith
          · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at h; exact h.false
        · rcases hzU with h | h
          · rw [real_inner_smul_left, inner_rot90_skew] at h; nlinarith
          · rw [real_inner_smul_left] at h; nlinarith
        · rcases hzU with h | h
          · rw [real_inner_smul_left, inner_rot90_self, mul_zero] at h; exact h.false
          · rw [real_inner_smul_left, inner_rot90_skew] at h; nlinarith
      · have hmem : p₁ ∈ {z : E | ⟪z, rot90 p₂⟫ < 0} :=
          show ⟪p₁, rot90 p₂⟫ < 0 by rw [inner_rot90_skew]; linarith
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hopen_neg (rot90 p₂)) p₁ hmem
        refine not_same_side_of_mem_perimeterSupport hp₁ hp₁_norm hδ fun z ⟨hzb, hzL⟩ ↦ ?_
        rcases lt_or_gt_of_ne hzL with hlt | hgt
        · exact Or.inr (Or.inr hlt)
        · exact Or.inl ⟨hgt, hball hzb⟩
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (hopen_pos (rot90 p₂)) p₃ h23
        refine not_same_side_of_mem_perimeterSupport hp₃ hp₃_norm hδ fun z ⟨hzb, hzL⟩ ↦ ?_
        rcases lt_or_gt_of_ne hzL with hlt | hgt
        · exact Or.inl ⟨hball hzb, hlt⟩
        · exact Or.inr (Or.inl hgt)
  obtain ⟨U₃₁, hU₃₁_conn, hU₃₁_disj, hsep1, hsep3⟩ := hex_U₃₁
  have hcase31 := empty_or_full_of_isConnected_disjoint_perimeterSupport hU₃₁_conn hU₃₁_disj
  rcases hcase12 with h12e | h12f <;> rcases hcase23 with h23e | h23f <;>
    rcases hcase31 with h31e | h31f
  · exact hsep2.1 ⟨h12e, h23e⟩
  · exact hsep2.1 ⟨h12e, h23e⟩
  · exact hsep1.1 ⟨h12e, h31e⟩
  · exact hsep3.2 ⟨h23f, h31f⟩
  · exact hsep3.1 ⟨h23e, h31e⟩
  · exact hsep1.2 ⟨h12f, h31f⟩
  · exact hsep2.2 ⟨h12f, h23f⟩
  · exact hsep2.2 ⟨h12f, h23f⟩

end PlanarGeometry

section RayMeasure

/-- Scaling a unit vector `p : ℝ²` is an isometry `ℝ → ℝ²`. -/
private lemma isometry_smul_unit {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    Isometry (fun t : ℝ ↦ t • p) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [dist_eq_norm, ← sub_smul, norm_smul, hp, mul_one, Real.dist_eq, Real.norm_eq_abs]

/-- Pushforward of 1D Lebesgue measure along `t ↦ t • p` (`‖p‖ = 1`) equals `μHE[1]` restricted to
the line `range (fun t ↦ t • p)`. -/
private lemma hausdorffMeasureE_one_map_smul_unit {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    volume.map (fun t : ℝ ↦ t • p) = μHE[1].restrict (range (fun t : ℝ ↦ t • p)) := by
  have hmap := (isometry_smul_unit hp).map_euclideanHausdorffMeasure (d := 1)
  have hreal : (μHE[1] : Measure ℝ) = volume := by
    rw [← Module.finrank_self ℝ, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  rwa [hreal] at hmap

/-- Restriction of `μHE[1]` to an open unit ray equals the pushforward of `volume.restrict (0, 1)`.
-/
private lemma hausdorffMeasureE_one_restrict_rayUnit {p : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖p‖ = 1) :
    μHE[1].restrict ((fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1) =
      (volume.restrict (Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ t • p) := by
  have hiso := isometry_smul_unit hp
  have himg_meas : MeasurableSet ((fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1) :=
    hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr measurableSet_Ioo
  rw [← Measure.restrict_restrict_of_subset (image_subset_range _ _),
    ← hausdorffMeasureE_one_map_smul_unit hp,
    Measure.restrict_map hiso.continuous.measurable himg_meas,
    preimage_image_eq _ hiso.injective]

/-- The 1D Euclidean Hausdorff measure of the open unit ray `{t • p | 0 < t < 1}` is `1`. -/
private lemma hausdorffMeasureE_one_rayUnit {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1) :
    μHE[1] ((fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1) = 1 := by
  have hiso := isometry_smul_unit hp
  have himg_meas : MeasurableSet ((fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1) :=
    hiso.isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr measurableSet_Ioo
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦
    μ ((fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1)) (hausdorffMeasureE_one_map_smul_unit hp)
  rw [Measure.map_apply hiso.continuous.measurable himg_meas,
    preimage_image_eq _ hiso.injective, Measure.restrict_apply himg_meas,
    inter_eq_left.mpr (image_subset_range _ _), Real.volume_Ioo, sub_zero, ENNReal.ofReal_one] at h1
  exact h1.symm

/-- Integrating a function over an open unit ray against `μHE[1]` equals the 1D Lebesgue integral
over `(0, 1)`. -/
private lemma setIntegral_rayUnit {p : EuclideanSpace ℝ (Fin 2)} (hp : ‖p‖ = 1)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ z in (fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1, g z ∂μHE[1] =
      ∫ t in Ioo (0 : ℝ) 1, g (t • p) := by
  rw [hausdorffMeasureE_one_restrict_rayUnit hp,
    (isometry_smul_unit hp).isClosedEmbedding.measurableEmbedding.integral_map]

/-- A singleton `{0}` in `ℝ²` has zero 1D Euclidean Hausdorff measure. -/
private lemma hausdorffMeasureE_one_singleton_zero :
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))) {(0 : EuclideanSpace ℝ (Fin 2))} = 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hp : ‖p‖ = 1 := by simp [p]
  have hiso := isometry_smul_unit hp
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ range (fun t : ℝ ↦ t • p) := ⟨0, zero_smul ℝ p⟩
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 2)) ↦ μ {0})
    (hausdorffMeasureE_one_map_smul_unit hp)
  rw [Measure.map_apply hiso.continuous.measurable (measurableSet_singleton 0),
    Measure.restrict_apply (measurableSet_singleton 0),
    inter_eq_left.mpr (singleton_subset_iff.mpr h0_mem)] at h1
  have hpre : (fun t : ℝ ↦ t • p) ⁻¹' {0} = {0} := by
    ext t
    simp only [mem_preimage, mem_singleton_iff, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_right (fun h0 ↦ by simp [h0] at hp), Or.inl⟩
  rw [hpre, Real.volume_singleton] at h1
  exact h1.symm

end RayMeasure

section PlanarClassification

/-- For a smooth minimal cone `C ⊂ ℝ²`, the intersection `perimeterSupport ⊤ C ∩ sphere 0 1` is
finite. -/
private lemma finite_perimeterSupport_inter_sphere_fin_two
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsSmoothMinimalCone C) :
    (perimeterSupport (⊤ : Opens _) C ∩ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Finite := by
  let E := EuclideanSpace ℝ (Fin 2)
  let S : Set E := perimeterSupport (⊤ : Opens _) C ∩ sphere (0 : E) 1
  have hS_cpt : IsCompact S :=
    isCompact_sphere (0 : E) 1 |>.of_isClosed_subset
      ((isClosed_perimeterSupport_top C).inter isClosed_sphere) inter_subset_right
  -- Every `z ∈ S` is isolated in `S` via a 1D smooth chart whose ray covers an interval.
  have hisol : ∀ z : E, ∃ U : Set E, IsOpen U ∧ (z ∈ S → z ∈ U ∧ U ∩ S ⊆ {z}) := by
    intro z
    by_cases hzS : z ∈ S
    · obtain ⟨hz_supp, hz_sph⟩ := hzS
      have hz_norm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz_sph
      have hz0 : z ≠ 0 := fun h0 ↦ by simp [h0] at hz_norm
      obtain ⟨c, hdom⟩ := hC.smooth_off_zero z hz_supp hz0
      obtain ⟨hy₀, hmap₀⟩ := c.map_coord_eq ⟨hz_supp, hdom⟩
      set y₀ : EuclideanSpace ℝ (Fin 1) := c.coord z with hy₀_def
      have hcont_ray : Continuous (fun t : ℝ ↦ t • z) := continuous_id.smul continuous_const
      have hopen_ray : IsOpen ((fun t : ℝ ↦ t • z) ⁻¹' c.openDom) :=
        c.isOpen_openDom.preimage hcont_ray
      obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp hopen_ray 1 (by simpa using hdom)
      let δ₀ : ℝ := min δ (1 / 2)
      have hδ₀_pos : 0 < δ₀ := lt_min hδ (by norm_num)
      have hray_in (t : ℝ) (ht : |t - 1| < δ₀) : t • z ∈ c.openDom ∧ 0 < t := by
        have ht_δ : t ∈ ball (1 : ℝ) δ := by
          rw [Metric.mem_ball, Real.dist_eq]; exact ht.trans_le (min_le_left _ _)
        have ht_pos : 0 < t := by
          have := (abs_lt.mp (ht.trans_le (min_le_right _ _))).1; linarith
        exact ⟨hδ_sub ht_δ, ht_pos⟩
      let v : EuclideanSpace ℝ (Fin 1) := projInit 1 (c.scale⁻¹ • c.rot.symm z)
      have hcoord_ray (t : ℝ) : c.coord (t • z) = y₀ + (t - 1) • v := by
        rw [hy₀_def, SmoothMinimalChart.coord_eq, SmoothMinimalChart.simInv_eq,
          SmoothMinimalChart.coord_eq, SmoothMinimalChart.simInv_eq]
        dsimp only [v]
        have hsub : t • z - c.base = (z - c.base) + (t - 1) • z := by
          rw [sub_smul, one_smul]; abel
        rw [hsub, smul_add, map_add, map_add, smul_comm c.scale⁻¹ (t - 1),
          map_smul, map_smul, map_smul, map_smul, map_smul]
      have hv_ne : v ≠ 0 := by
        intro hv0
        let t₁ : ℝ := 1 + δ₀ / 2
        have ht₁_abs : |t₁ - 1| < δ₀ := by
          rw [show t₁ - 1 = δ₀ / 2 by ring, abs_of_pos (half_pos hδ₀_pos)]; linarith
        obtain ⟨hdom1, ht₁_pos⟩ := hray_in t₁ ht₁_abs
        have hsupp1 : t₁ • z ∈ perimeterSupport (⊤ : Opens _) C :=
          (hC.smul_mem_perimeterSupport ht₁_pos).mpr hz_supp
        have hmap1 : c.map (c.coord (t₁ • z)) = t₁ • z := (c.map_coord_eq ⟨hsupp1, hdom1⟩).2
        have hc1 : c.coord (t₁ • z) = y₀ := by rw [hcoord_ray, hv0, smul_zero, add_zero]
        rw [hc1, hmap₀] at hmap1
        have hnorm := congrArg norm hmap1
        rw [norm_smul, Real.norm_of_nonneg ht₁_pos.le, hz_norm, mul_one] at hnorm
        linarith [show t₁ = 1 + δ₀ / 2 from rfl]
      have hv0_ne : v 0 ≠ 0 := by
        intro h0
        apply hv_ne
        ext i
        fin_cases i
        exact h0
      have hvn_pos : 0 < |v 0| := abs_pos.mpr hv0_ne
      let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := ball y₀ (δ₀ * |v 0|)
      let U : Set E := c.openDom ∩ c.coord ⁻¹' B₁
      have hU_open : IsOpen U :=
        c.isOpen_openDom.inter ((isOpen_ball : IsOpen B₁).preimage c.contDiff_coord.continuous)
      have hzU : z ∈ U := ⟨hdom, show c.coord z ∈ ball y₀ (δ₀ * |v 0|) from by
        rw [← hy₀_def]; exact mem_ball_self (mul_pos hδ₀_pos hvn_pos)⟩
      refine ⟨U, hU_open, fun _ ↦ ⟨hzU, ?_⟩⟩
      rintro w ⟨⟨hdomw, hyw⟩, hw_supp, hw_sph⟩
      have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sph
      let t : ℝ := 1 + (c.coord w 0 - y₀ 0) / v 0
      have hdist0 : |c.coord w 0 - y₀ 0| < δ₀ * |v 0| := by
        change c.coord w ∈ ball y₀ (δ₀ * |v 0|) at hyw
        have hlt : ‖c.coord w - y₀‖ < δ₀ * |v 0| := by rwa [mem_ball, dist_eq_norm] at hyw
        have hle : |c.coord w 0 - y₀ 0| ≤ ‖c.coord w - y₀‖ := by
          have := PiLp.norm_apply_le (c.coord w - y₀) (0 : Fin 1)
          simpa [Real.norm_eq_abs] using this
        exact hle.trans_lt hlt
      have ht_abs : |t - 1| < δ₀ := by
        rw [show t - 1 = (c.coord w 0 - y₀ 0) / v 0 by ring, abs_div]
        exact (div_lt_iff₀ hvn_pos).mpr hdist0
      obtain ⟨hdomt, ht_pos⟩ := hray_in t ht_abs
      have hcoord_eq : c.coord (t • z) = c.coord w := by
        rw [hcoord_ray]
        ext i
        fin_cases i
        change y₀ 0 + (t - 1) * v 0 = c.coord w 0
        dsimp only [t]
        field_simp [hv0_ne]
        ring
      have hmapt : c.map (c.coord (t • z)) = t • z :=
        (c.map_coord_eq ⟨(hC.smul_mem_perimeterSupport ht_pos).mpr hz_supp, hdomt⟩).2
      have hmapw : c.map (c.coord w) = w := (c.map_coord_eq ⟨hw_supp, hdomw⟩).2
      have hw_eq : w = t • z := by rw [← hmapw, ← hcoord_eq, hmapt]
      have ht_eq : t = 1 := by
        have := congrArg norm hw_eq
        rw [hw_norm, norm_smul, Real.norm_of_nonneg ht_pos.le, hz_norm, mul_one] at this
        exact this.symm
      rw [hw_eq, ht_eq, one_smul]; rfl
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hzS⟩
  choose U hU_open hU_prop using hisol
  obtain ⟨t, htS, ht_fin, ht_sub⟩ := hS_cpt.elim_finite_subcover_image (fun z _ ↦ hU_open z)
    (fun z hz ↦ mem_biUnion hz (hU_prop z hz).1)
  refine ht_fin.subset fun w hw ↦ ?_
  obtain ⟨z, hzt, hwUz⟩ := mem_iUnion₂.mp (ht_sub hw)
  have : w = z := mem_singleton_iff.mp ((hU_prop z (htS hzt)).2 ⟨hwUz, hw⟩)
  rwa [this]

/-- First-variation balancing for a 2-ray smooth minimal cone in `ℝ²`: if
`perimeterSupport ⊤ C ∩ sphere 0 1 = {p₁, p₂}` with `p₁ ≠ p₂`, then `p₁ + p₂ = 0`. -/
private lemma add_eq_zero_of_two_rays {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC : IsSmoothMinimalCone C) {p₁ p₂ : EuclideanSpace ℝ (Fin 2)}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1) (hne : p₁ ≠ p₂)
    (hred : reducedBoundary volume (⊤ : Opens _) C \ {0} =
      ((fun t : ℝ ↦ t • p₁) '' Ioi 0) ∪ ((fun t : ℝ ↦ t • p₂) '' Ioi 0)) :
    p₁ + p₂ = 0 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let v : E := p₁ + p₂
  let a : ℝ := (1 / 4 : ℝ) ^ 2
  let b : ℝ := (3 / 4 : ℝ) ^ 2
  have hab : a < b := by dsimp only [a, b]; norm_num
  let φ : E → ℝ := fun z ↦ smoothStepDown a b (‖z‖ ^ 2)
  let X : E → E := fun z ↦ φ z • v
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := (contDiff_smoothStepDown a b).comp (contDiff_norm_sq ℝ)
  have hX_cd : ContDiff ℝ 1 X := (hφ_cd.smul contDiff_const).of_le (by simp)
  have hφ_tsupp : tsupport φ ⊆ ball (0 : E) (3 / 4) :=
    tsupport_smoothStepDown_norm_sq_subset (by norm_num) (by norm_num)
  have hX_tsupp : tsupport X ⊆ ball (0 : E) (3 / 4) :=
    (closure_mono (fun z hz ↦ by
      simp only [Function.mem_support, X] at hz ⊢
      exact fun h0 ↦ hz (by simp [h0]))).trans hφ_tsupp
  have hX_supp : HasCompactSupport X :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) (3 / 4))
      (subset_closure.trans (hX_tsupp.trans ball_subset_closedBall))
  have hstat :=
    hC.isMinimizer.isStationaryVarifoldOn_perimeterVarifold (by simp [E] : 1 ≤ finrank ℝ E)
  have hfv0 : varifoldFirstVariation (perimeterVarifold (⊤ : Opens _) C) X = 0 :=
    hstat.2 ⟨hX_cd, hX_supp, subset_univ _⟩
  rw [varifoldFirstVariation_perimeterVarifold hX_cd] at hfv0
  -- Restrict the integral to the two open unit rays `(0, 1) • p₁` and `(0, 1) • p₂`.
  let R₁ : Set E := (fun t : ℝ ↦ t • p₁) '' Ioo 0 1
  let R₂ : Set E := (fun t : ℝ ↦ t • p₂) '' Ioo 0 1
  let g : E → ℝ := fun z ↦
    tangentialDivergence (tangentProj (outerNormal volume (⊤ : Opens _) C z)) X z
  have hR₁_meas : MeasurableSet R₁ :=
    (isometry_smul_unit hp₁).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      measurableSet_Ioo
  have hR₂_meas : MeasurableSet R₂ :=
    (isometry_smul_unit hp₂).isClosedEmbedding.measurableEmbedding.measurableSet_image.mpr
      measurableSet_Ioo
  have hdisj_R : Disjoint R₁ R₂ := by
    refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
    have heq : t₁ • p₁ = t₂ • p₂ := hz₁.trans hz₂.symm
    have hnt := congrArg norm heq
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁.1.le, Real.norm_of_nonneg ht₂.1.le,
      hp₁, hp₂, mul_one, mul_one] at hnt
    subst hnt
    exact hne (smul_right_injective E ht₁.1.ne' heq)
  have hsub_R : R₁ ∪ R₂ ⊆ reducedBoundary volume (⊤ : Opens _) C := by
    rintro z (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact (hred.symm.subset (Or.inl ⟨t, ht.1, rfl⟩)).1
    · exact (hred.symm.subset (Or.inr ⟨t, ht.1, rfl⟩)).1
  have hzero_out : ∀ z ∈ reducedBoundary volume (⊤ : Opens _) C \ (R₁ ∪ R₂), z ≠ 0 → g z = 0 := by
    intro z ⟨hzR, hznot⟩ hz0
    have hnorm_ge : 1 ≤ ‖z‖ := by
      by_contra hlt
      push Not at hlt
      rcases hred.subset ⟨hzR, hz0⟩ with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      · rw [norm_smul, Real.norm_of_nonneg ht.le, hp₁, mul_one] at hlt
        exact hznot (Or.inl ⟨t, ⟨ht, hlt⟩, rfl⟩)
      · rw [norm_smul, Real.norm_of_nonneg ht.le, hp₂, mul_one] at hlt
        exact hznot (Or.inr ⟨t, ⟨ht, hlt⟩, rfl⟩)
    have hnot_tsupp : z ∉ tsupport X := fun h ↦ by
      have := mem_ball_zero_iff.mp (hX_tsupp h)
      linarith
    have hX0 : X =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot_tsupp
    simp [g, tangentialDivergence_tangentProj, hX0.fderiv_eq]
  have hfin_dim : finrank ℝ E - 1 = 1 := by simp [E]
  rw [hfin_dim] at hfv0
  have hae_eq : ∫ z in reducedBoundary volume (⊤ : Opens _) C, g z ∂μHE[1] =
      ∫ z in R₁ ∪ R₂, g z ∂μHE[1] := by
    have h1 := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := μHE[1]) (f := g)
      measurableSet_reducedBoundary_measurability
      (s := R₁ ∪ R₂ ∪ ({0} ∩ reducedBoundary volume (⊤ : Opens _) C))
      (union_subset hsub_R inter_subset_right) (fun z ⟨hzR, hznot⟩ ↦ by
        have hz0 : z ≠ 0 := fun h0 ↦ hznot (Or.inr ⟨h0, hzR⟩)
        exact hzero_out z ⟨hzR, fun h ↦ hznot (Or.inl h)⟩ hz0)
    have hnull : μHE[1] ({0} ∩ reducedBoundary volume (⊤ : Opens _) C) = 0 :=
      measure_mono_null inter_subset_left hausdorffMeasureE_one_singleton_zero
    have hset : (R₁ ∪ R₂ ∪ ({0} ∩ reducedBoundary volume (⊤ : Opens _) C)) =ᵐ[μHE[1]]
        (R₁ ∪ R₂) :=
      union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.mpr hnull)
    rw [h1, setIntegral_congr_set hset]
  rw [hae_eq] at hfv0
  -- Evaluate `∫_{R_i} g dμHE[1] = -⟪v, p_i⟫` for each unit ray `p ∈ {p₁, p₂}`.
  have hray_eval {p : E} (hp : ‖p‖ = 1)
      (hp_red : ∀ t ∈ Ioo (0 : ℝ) 1, t • p ∈ reducedBoundary volume (⊤ : Opens _) C) :
      IntegrableOn g ((fun t : ℝ ↦ t • p) '' Ioo 0 1) μHE[1] ∧
        ∫ z in (fun t : ℝ ↦ t • p) '' Ioo 0 1, g z ∂μHE[1] = -⟪v, p⟫ := by
    let ψ : ℝ → ℝ := fun t ↦ smoothStepDown a b (t ^ 2)
    have hψ_cd : ContDiff ℝ 1 ψ :=
      ((contDiff_smoothStepDown a b).comp (contDiff_id.pow 2)).of_le (by simp)
    have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : g (t • p) = deriv ψ t * ⟪v, p⟫ := by
      let ν : E := outerNormal volume (⊤ : Opens _) C (t • p)
      have hz_red : t • p ∈ reducedBoundary volume (⊤ : Opens _) C := hp_red t ht
      have hν_norm : ‖ν‖ = 1 := norm_outerNormal hz_red
      have hν_perp : ⟪p, ν⟫ = 0 := by
        have h0 := hC.inner_self_outerNormal_eq_zero
          (reducedBoundary_subset_perimeterSupport hz_red)
          (smul_ne_zero ht.1.ne' (fun h ↦ by simp [h] at hp))
        rw [real_inner_smul_left] at h0
        exact (mul_eq_zero.mp h0).resolve_left ht.1.ne'
      have hortho : Orthonormal ℝ ![p, ν] := by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [hp, hν_norm, hν_perp, real_inner_comm]
      let ob : OrthonormalBasis (Fin 2) ℝ E :=
        OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
          have hfin : finrank ℝ (Submodule.span ℝ (range ![p, ν])) = 2 := by
            rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fin]
          have hE2 : finrank ℝ E = 2 := finrank_euclideanSpace_fin
          have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (range ![p, ν]))
          rw [hfin, hE2] at hsum
          exact Submodule.finrank_eq_zero.mp (by omega))
      have hob0 : ob 0 = p := by simp [ob]
      have hob1 : ob 1 = ν := by simp [ob]
      have htr : LinearMap.trace ℝ E (fderiv ℝ X (t • p) : E →ₗ[ℝ] E) =
          ⟪fderiv ℝ X (t • p) p, p⟫ + ⟪fderiv ℝ X (t • p) ν, ν⟫ := by
        rw [LinearMap.trace_eq_matrix_trace ℝ ob.toBasis, Matrix.trace, Fin.sum_univ_two]
        simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ob.coe_toBasis,
          ob.coe_toBasis_repr_apply, ob.repr_apply_apply, hob0, hob1,
          ContinuousLinearMap.coe_coe, real_inner_comm]
      have hg_eq : g (t • p) = ⟪fderiv ℝ X (t • p) p, p⟫ := by
        dsimp only [g]
        rw [tangentialDivergence_tangentProj, htr]
        ring
      have hX_fd : HasFDerivAt X ((fderiv ℝ φ (t • p)).smulRight v) (t • p) :=
        ((hφ_cd.differentiable (by simp) (t • p)).hasFDerivAt).smul_const v
      have hray_fd : HasDerivAt (fun s : ℝ ↦ φ (s • p)) (fderiv ℝ φ (t • p) p) t := by
        have h1 := ((hφ_cd.differentiable (by simp) (t • p)).hasFDerivAt).comp_hasDerivAt t
          (by simpa using (hasDerivAt_id t).smul_const p)
        exact h1
      have hray_eq : (fun s : ℝ ↦ φ (s • p)) = ψ := by
        funext s
        simp only [φ, ψ, norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs]
      have hderiv_eq : fderiv ℝ φ (t • p) p = deriv ψ t := by
        rw [hray_eq] at hray_fd
        exact hray_fd.deriv.symm
      rw [hg_eq, hX_fd.fderiv, ContinuousLinearMap.smulRight_apply, hderiv_eq,
        real_inner_smul_left]
    have hint_1d : IntegrableOn (fun t : ℝ ↦ deriv ψ t * ⟪v, p⟫) (Ioo (0 : ℝ) 1) volume :=
      ((hψ_cd.continuous_deriv le_rfl).mul
        continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hint_ray : IntegrableOn g ((fun t : ℝ ↦ t • p) '' Ioo 0 1) μHE[1] := by
      rw [IntegrableOn, hausdorffMeasureE_one_restrict_rayUnit hp,
        (isometry_smul_unit hp).isClosedEmbedding.measurableEmbedding.integrable_map_iff]
      exact hint_1d.congr_fun (fun t ht ↦ (hpt t ht).symm) measurableSet_Ioo
    refine ⟨hint_ray, ?_⟩
    rw [setIntegral_rayUnit hp, setIntegral_congr_fun measurableSet_Ioo hpt,
      integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ ↦ hψ_cd.differentiable one_ne_zero t)
        ((hψ_cd.continuous_deriv le_rfl).intervalIntegrable 0 1)]
    have hψ1 : ψ 1 = 0 := smoothStepDown_eq_zero hab (by dsimp only [b]; norm_num)
    have hψ0 : ψ 0 = 1 := smoothStepDown_eq_one hab (by dsimp only [a]; norm_num)
    rw [hψ1, hψ0]
    ring
  obtain ⟨hint1, hev1⟩ := hray_eval hp₁ (fun t ht ↦ (hred.symm.subset (Or.inl ⟨t, ht.1, rfl⟩)).1)
  obtain ⟨hint2, hev2⟩ := hray_eval hp₂ (fun t ht ↦ (hred.symm.subset (Or.inr ⟨t, ht.1, rfl⟩)).1)
  rw [setIntegral_union hdisj_R hR₂_meas hint1 hint2, hev1, hev2] at hfv0
  have hnorm_sq : ‖p₁ + p₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_add_right]
    dsimp only [v] at hfv0
    linarith
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

/-- **Two-dimensional cone rigidity (`m = 1`)**: every global perimeter-minimizing cone
`C ⊂ ℝ²` with `0 ∈ perimeterSupport ⊤ C` agrees a.e. with a half-plane `{z | ⟪z, ν⟫ < 0}`
(`‖ν‖ = 1`). -/
theorem cone_ae_eq_halfSpace_fin_two
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    (hC_min : IsPerimeterMinimizerOn (⊤ : Opens _) C)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ perimeterSupport (⊤ : Opens _) C)
    (hcone : ∀ t : ℝ, 0 < t → ((t • ·) ⁻¹' C : Set _) =ᵐ[volume] C) :
    ∃ ν : EuclideanSpace ℝ (Fin 2), ‖ν‖ = 1 ∧
      C =ᵐ[volume] {z : EuclideanSpace ℝ (Fin 2) | ⟪z, ν⟫ < 0} := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hSmooth : IsSmoothMinimalCone C :=
    isSmoothMinimalCone_of_lower_dim_cone_rigidity (m := 1) le_rfl
      (fun _ hDm _ hD0 hDc ↦ cone_ae_eq_halfSpace_fin_one hDm hD0 hDc) hC_min h0 hcone
  let S : Set E := perimeterSupport (⊤ : Opens _) C ∩ sphere (0 : E) 1
  have hS_fin : S.Finite := finite_perimeterSupport_inter_sphere_fin_two hSmooth
  let Sfin : Finset E := hS_fin.toFinset
  have hmem_Sfin {p : E} : p ∈ Sfin ↔ p ∈ perimeterSupport (⊤ : Opens _) C ∧ ‖p‖ = 1 := by
    simp [Sfin, S]
  -- Describe `reducedBoundary ⊤ C \ {0}` and `perimeterSupport ⊤ C \ {0}` as finite ray unions.
  have hsupp_eq : perimeterSupport (⊤ : Opens _) C \ {0} =
      ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioi 0 := by
    ext z
    simp only [Set.mem_sdiff, mem_singleton_iff, mem_iUnion, mem_image, mem_Ioi]
    constructor
    · rintro ⟨hz, hz0⟩
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      refine ⟨‖z‖⁻¹ • z, hmem_Sfin.mpr
        ⟨(hSmooth.smul_mem_perimeterSupport (inv_pos.mpr hzn)).mpr hz,
        by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hzn.le),
          inv_mul_cancel₀ hzn.ne']⟩, ‖z‖, hzn, smul_inv_smul₀ hzn.ne' z⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      obtain ⟨hp_s, hp_n⟩ := hmem_Sfin.mp hp
      exact ⟨(hSmooth.smul_mem_perimeterSupport ht).mpr hp_s,
        smul_ne_zero ht.ne' (fun h ↦ by simp [h] at hp_n)⟩
  have hred_eq : reducedBoundary volume (⊤ : Opens _) C \ {0} =
      ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioi 0 := by
    rw [← hsupp_eq]
    refine Subset.antisymm (sdiff_subset_sdiff_left reducedBoundary_subset_perimeterSupport) ?_
    rintro z ⟨hz_s, hz0⟩
    obtain ⟨c, hdom⟩ := hSmooth.smooth_off_zero z hz_s hz0
    obtain ⟨hy, hmap⟩ := c.map_coord_eq ⟨hz_s, hdom⟩
    exact ⟨hmap ▸ (c.mem_reducedBoundary_and_outerNormal hC_min.1 hy).1, hz0⟩
  -- Upper bound `Sfin.card ≤ 3` via `two_mul_perimeter_ball_le` on the unit disk.
  have hcard_le : Sfin.card ≤ 3 := by
    let B : Opens E := ⟨ball 0 1, isOpen_ball⟩
    have hper_eq : perimeter volume B C = (Sfin.card : ℝ≥0∞) := by
      have h1 := varifoldWeight_perimeterVarifold_open (by simp [E] : 1 ≤ finrank ℝ E) hC_min.1
        (le_top : B ≤ ⊤)
      rw [varifoldWeight_perimeterVarifold (by simp [E] : 1 ≤ finrank ℝ E)] at h1
      have hdim : finrank ℝ E - 1 = 1 := by simp [E]
      rw [hdim] at h1
      change (μHE[1].restrict (reducedBoundary volume (⊤ : Opens _) C)) (ball 0 1) =
        perimeter volume B C at h1
      rw [Measure.restrict_apply isOpen_ball.measurableSet] at h1
      rw [← h1]
      have hunion_ball : (reducedBoundary volume (⊤ : Opens _) C ∩ ball 0 1) \ {0} =
          ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1 := by
        ext z
        simp only [Set.mem_sdiff, mem_inter_iff, mem_ball_zero_iff, mem_singleton_iff, mem_iUnion,
          mem_image, mem_Ioo]
        constructor
        · rintro ⟨⟨hzR, hzn⟩, hz0⟩
          have hzU : z ∈ ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioi 0 := hred_eq ▸ ⟨hzR, hz0⟩
          simp only [mem_iUnion, mem_image, mem_Ioi] at hzU
          obtain ⟨p, hp, t, ht, rfl⟩ := hzU
          rw [norm_smul, Real.norm_of_nonneg ht.le, (hmem_Sfin.mp hp).2, mul_one] at hzn
          exact ⟨p, hp, t, ⟨ht, hzn⟩, rfl⟩
        · rintro ⟨p, hp, t, ht, rfl⟩
          have hp_n := (hmem_Sfin.mp hp).2
          have hzR : t • p ∈ reducedBoundary volume (⊤ : Opens _) C \ {0} :=
            hred_eq.symm ▸ mem_biUnion hp ⟨t, ht.1, rfl⟩
          exact ⟨⟨hzR.1, by rw [norm_smul, Real.norm_of_nonneg ht.1.le, hp_n, mul_one]; exact ht.2⟩,
            hzR.2⟩
      have hdiff_zero : μHE[1] (reducedBoundary volume (⊤ : Opens _) C ∩ ball 0 1) =
          μHE[1] (⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioo (0 : ℝ) 1) := by
        rw [← hunion_ball]
        exact (measure_sdiff_null hausdorffMeasureE_one_singleton_zero).symm
      rw [inter_comm, hdiff_zero, measure_biUnion_finset]
      · rw [Finset.sum_congr rfl fun p hp ↦ hausdorffMeasureE_one_rayUnit (hmem_Sfin.mp hp).2]
        simp
      · intro p hp q hq hpq
        refine Set.disjoint_left.mpr fun z ⟨t₁, ht₁, hz₁⟩ ⟨t₂, ht₂, hz₂⟩ ↦ ?_
        have heq : t₁ • p = t₂ • q := hz₁.trans hz₂.symm
        have hnt := congrArg norm heq
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ht₁.1.le, Real.norm_of_nonneg ht₂.1.le,
          (hmem_Sfin.mp hp).2, (hmem_Sfin.mp hq).2, mul_one, mul_one] at hnt
        subst hnt
        exact hpq (smul_right_injective E ht₁.1.ne' heq)
      · intro p hp
        exact (isometry_smul_unit (hmem_Sfin.mp hp).2).isClosedEmbedding.measurableEmbedding
          |>.measurableSet_image.mpr measurableSet_Ioo
    have h2per := hC_min.two_mul_perimeter_ball_le (x₀ := (0 : E)) (r := 1) one_pos (subset_univ _)
    rw [show (⟨ball 0 1, isOpen_ball⟩ : Opens E) = B from rfl, hper_eq,
      perimeter_ball one_pos] at h2per
    have hvol_ball : volume (ball (0 : E) 1) = ENNReal.ofReal Real.pi := by
      rw [EuclideanSpace.volume_ball_fin_two]
      simp
    rw [finrank_euclideanSpace_fin, hvol_ball] at h2per
    simp only [Nat.cast_ofNat, one_pow, ENNReal.ofReal_one, mul_one] at h2per
    have hlt8 : (2 : ℝ≥0∞) * (Sfin.card : ℝ≥0∞) < 8 := by
      calc (2 : ℝ≥0∞) * (Sfin.card : ℝ≥0∞) ≤ 2 * ENNReal.ofReal Real.pi := h2per
        _ < 2 * ENNReal.ofReal 4 := by
            rw [mul_comm (2 : ℝ≥0∞), mul_comm (2 : ℝ≥0∞)]
            exact ENNReal.mul_lt_mul_left (show (2 : ℝ≥0∞) ≠ 0 by norm_num) ENNReal.ofNat_ne_top
              ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr Real.pi_lt_four)
        _ = 8 := by rw [ENNReal.ofReal_ofNat]; norm_num
    have hnat : 2 * Sfin.card < 8 := by
      exact_mod_cast (show ((2 * Sfin.card : ℕ) : ℝ≥0∞) < ((8 : ℕ) : ℝ≥0∞) by
        simpa [Nat.cast_mul] using hlt8)
    omega
  -- Dispatch on `Sfin.card ∈ {0, 1, 2, 3}`.
  rcases Nat.le_succ_iff.mp (show Sfin.card ≤ 3 from hcard_le) with hcard_le2 | hcard3
  · rcases Nat.le_succ_iff.mp hcard_le2 with hcard_le1 | hcard2
    · rcases Nat.le_succ_iff.mp hcard_le1 with hcard0 | hcard1
      · -- Case `card = 0`: `ℝ² \ {0}` is connected and disjoint from `perimeterSupport ⊤ C`.
        exfalso
        have hS_emp : Sfin = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard0)
        have hsupp0 : perimeterSupport (⊤ : Opens _) C ⊆ {0} := fun z hz ↦ by
          by_contra hz0
          have : z ∈ ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioi 0 := hsupp_eq ▸ ⟨hz, hz0⟩
          simp [hS_emp] at this
        let U : Opens E := ⟨({(0 : E)}ᶜ), isOpen_compl_singleton⟩
        have hrank : 1 < Module.rank ℝ E := by
          rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
        have hU_conn : IsConnected (U : Set E) := isConnected_compl_singleton_of_one_lt_rank hrank 0
        have hU_disj : Disjoint (U : Set E) (perimeterSupport (⊤ : Opens _) C) :=
          Set.disjoint_left.mpr fun z hzU hzs ↦ hzU (hsupp0 hzs)
        have hvol0 : volume ({(0 : E)} : Set E) = 0 := by simp
        obtain ⟨hpos1, hpos2⟩ := h0.2 1 one_pos
        rcases empty_or_full_of_isConnected_disjoint_perimeterSupport hU_conn hU_disj with hE | hF
        · have hsub : C ∩ ball 0 1 ⊆ (C ∩ U) ∪ {0} := fun z ⟨hzC, _⟩ ↦
            if hz0 : z = 0 then Or.inr hz0 else Or.inl ⟨hzC, hz0⟩
          exact hpos1.ne' (measure_mono_null hsub (measure_union_null hE hvol0))
        · have hsub : ball 0 1 \ C ⊆ ((U : Set E) \ C) ∪ {0} := fun z ⟨_, hzC⟩ ↦
            if hz0 : z = 0 then Or.inr hz0 else Or.inl ⟨hz0, hzC⟩
          exact hpos2.ne' (measure_mono_null hsub (measure_union_null hF hvol0))
      · -- Case `card = 1`: complement of one closed ray is star-shaped around `-p`,
        -- hence connected.
        exfalso
        obtain ⟨p, hSfin_eq⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨hp_s, hp_n⟩ := hmem_Sfin.mp (hSfin_eq.symm ▸ Finset.mem_singleton_self p)
        let R : Set E := {z | ∃ t ≥ (0 : ℝ), z = t • p}
        have hR_closed : IsClosed R := by
          have heq : R = {z : E | ⟪z, rot90 p⟫ = 0} ∩ {z : E | 0 ≤ ⟪z, p⟫} := by
            ext z
            constructor
            · rintro ⟨t, ht, rfl⟩
              exact ⟨by change ⟪t • p, rot90 p⟫ = 0; rw [real_inner_smul_left, inner_rot90_self,
                mul_zero],
                by change 0 ≤ ⟪t • p, p⟫; rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
                hp_n]; linarith⟩
            · rintro ⟨hperp, hnn⟩
              refine ⟨⟪z, p⟫, hnn, ?_⟩
              have hrot_norm : ‖rot90 p‖ = 1 := by rw [norm_rot90, hp_n]
              have hrot_perp : ⟪p, rot90 p⟫ = 0 := inner_rot90_self p
              have hortho : Orthonormal ℝ ![p, rot90 p] := by
                rw [orthonormal_iff_ite]
                intro i j; fin_cases i <;> fin_cases j <;>
                  simp [hp_n, hrot_norm, hrot_perp, real_inner_comm]
              let ob : OrthonormalBasis (Fin 2) ℝ E :=
                OrthonormalBasis.mkOfOrthogonalEqBot hortho (by
                  have hfin : finrank ℝ (Submodule.span ℝ (range ![p, rot90 p])) = 2 := by
                    rw [finrank_span_eq_card hortho.linearIndependent, Fintype.card_fin]
                  have hE2 : finrank ℝ E = 2 := finrank_euclideanSpace_fin
                  have hsum := Submodule.finrank_add_finrank_orthogonal
                    (Submodule.span ℝ (range ![p, rot90 p]))
                  rw [hfin, hE2] at hsum
                  exact Submodule.finrank_eq_zero.mp (by omega))
              have hsum := ob.sum_repr' z
              rw [Fin.sum_univ_two] at hsum
              have hob0 : ob 0 = p := by simp [ob]
              have hob1 : ob 1 = rot90 p := by simp [ob]
              have h1 : ⟪p, z⟫ = ⟪z, p⟫ := real_inner_comm _ _
              have h2 : ⟪rot90 p, z⟫ = ⟪z, rot90 p⟫ := real_inner_comm _ _
              rw [hob0, hob1, h1, h2, hperp, zero_smul, add_zero] at hsum
              exact hsum.symm
          rw [heq]
          exact (isClosed_eq (continuous_id.inner continuous_const) continuous_const).inter
            (isClosed_le continuous_const (continuous_id.inner continuous_const))
        let U : Opens E := ⟨Rᶜ, hR_closed.isOpen_compl⟩
        have hU_conn : IsConnected (U : Set E) := by
          have hmp_mem : -p ∈ (U : Set E) := by
            rintro ⟨t, ht, hEq⟩
            have := congrArg (⟪·, p⟫) hEq
            rw [inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hp_n] at this
            linarith
          have hstar : StarConvex ℝ (-p) (U : Set E) := by
            intro x hx a b ha hb hab
            rintro ⟨t, ht, hEq⟩
            rcases hb.eq_or_lt with rfl | hb'
            · rw [add_zero] at hab; subst hab; simp only [one_smul, zero_smul, add_zero] at hEq
              exact hmp_mem ⟨t, ht, hEq⟩
            · have hEq' : b • x = (t + a) • p := by
                rw [add_smul]; rw [smul_neg] at hEq
                calc b • x = a • p + (-(a • p) + b • x) := by abel
                  _ = a • p + t • p := by rw [hEq]
                  _ = t • p + a • p := add_comm _ _
              have hx_eq : x = (b⁻¹ * (t + a)) • p := by
                rw [mul_smul, ← hEq', inv_smul_smul₀ hb'.ne']
              exact hx ⟨b⁻¹ * (t + a), mul_nonneg (inv_nonneg.mpr hb'.le) (by linarith), hx_eq⟩
          exact (hstar.isPathConnected hmp_mem).isConnected
        have hU_disj : Disjoint (U : Set E) (perimeterSupport (⊤ : Opens _) C) := by
          refine Set.disjoint_left.mpr fun z hzU hzs ↦ hzU ?_
          by_cases hz0 : z = 0
          · exact ⟨0, le_rfl, by simp [hz0]⟩
          · have hzU' : z ∈ ⋃ q ∈ Sfin, (fun t : ℝ ↦ t • q) '' Ioi 0 := hsupp_eq ▸ ⟨hzs, hz0⟩
            simp only [hSfin_eq, Finset.mem_singleton, iUnion_iUnion_eq_left, mem_image,
              mem_Ioi] at hzU'
            obtain ⟨t, ht, rfl⟩ := hzU'
            exact ⟨t, ht.le, rfl⟩
        have hR_vol : volume R = 0 :=
          measure_mono_null (fun z ⟨t, _, hz⟩ ↦ by
            change ⟪z, rot90 p⟫ = 0
            rw [hz, real_inner_smul_left, inner_rot90_self, mul_zero])
            (volume_line_eq_zero (by rw [norm_rot90, hp_n]))
        obtain ⟨hpos1, hpos2⟩ := h0.2 1 one_pos
        rcases empty_or_full_of_isConnected_disjoint_perimeterSupport hU_conn hU_disj with hE | hF
        · have hsub : C ∩ ball 0 1 ⊆ (C ∩ U) ∪ R := fun z ⟨hzC, _⟩ ↦ by
            by_cases hzR : z ∈ R
            · exact Or.inr hzR
            · exact Or.inl ⟨hzC, hzR⟩
          exact hpos1.ne' (measure_mono_null hsub (measure_union_null hE hR_vol))
        · have hsub : ball 0 1 \ C ⊆ ((U : Set E) \ C) ∪ R := fun z ⟨_, hzC⟩ ↦ by
            by_cases hzR : z ∈ R
            · exact Or.inr hzR
            · exact Or.inl ⟨hzR, hzC⟩
          exact hpos2.ne' (measure_mono_null hsub (measure_union_null hF hR_vol))
    · -- Case `card = 2`: first variation forces `p₁ + p₂ = 0`, so `perimeterSupport ⊤ C` is a line.
      obtain ⟨p₁, p₂, hne, hSfin_eq⟩ := Finset.card_eq_two.mp hcard2
      obtain ⟨_, hp₁_n⟩ := hmem_Sfin.mp (hSfin_eq.symm ▸ Finset.mem_insert_self p₁ {p₂})
      obtain ⟨_, hp₂_n⟩ := hmem_Sfin.mp
        (hSfin_eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p₂))
      have hred2 : reducedBoundary volume (⊤ : Opens _) C \ {0} =
          ((fun t : ℝ ↦ t • p₁) '' Ioi 0) ∪ ((fun t : ℝ ↦ t • p₂) '' Ioi 0) := by
        rw [hred_eq, hSfin_eq]
        ext z; simp
      have hadd0 : p₁ + p₂ = 0 := add_eq_zero_of_two_rays hSmooth hp₁_n hp₂_n hne hred2
      have hp₂_eq : p₂ = -p₁ := eq_neg_of_add_eq_zero_right hadd0
      have hsub_line : perimeterSupport (⊤ : Opens _) C ⊆ {z : E | ⟪z, rot90 p₁⟫ = 0} := by
        intro z hz
        change ⟪z, rot90 p₁⟫ = 0
        by_cases hz0 : z = 0
        · rw [hz0, inner_zero_left]
        · have hzU : z ∈ ⋃ p ∈ Sfin, (fun t : ℝ ↦ t • p) '' Ioi 0 := hsupp_eq ▸ ⟨hz, hz0⟩
          rw [hSfin_eq] at hzU
          simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
            iUnion_iUnion_eq_left, mem_union, mem_image, mem_Ioi] at hzU
          rcases hzU with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
          · rw [real_inner_smul_left, inner_rot90_self, mul_zero]
          · rw [hp₂_eq, smul_neg, inner_neg_left, real_inner_smul_left, inner_rot90_self,
              mul_zero, neg_zero]
      exact ae_eq_halfSpace_of_perimeterSupport_subset_hyperplane h0
        (by rw [norm_rot90, hp₁_n]) hsub_line
  · -- Case `card = 3`: ruled out by 2-coloring the three complementary sectors.
    exfalso
    obtain ⟨a, b, c, hab, hac, hbc, hSfin_eq⟩ := Finset.card_eq_three.mp hcard3
    obtain ⟨ha_s, ha_n⟩ := hmem_Sfin.mp (show a ∈ Sfin by rw [hSfin_eq]; simp)
    obtain ⟨hb_s, hb_n⟩ := hmem_Sfin.mp (show b ∈ Sfin by rw [hSfin_eq]; simp)
    obtain ⟨hc_s, hc_n⟩ := hmem_Sfin.mp (show c ∈ Sfin by rw [hSfin_eq]; simp)
    obtain ⟨p₁, p₂, p₃, hset_eq, h12, h23⟩ :=
      exists_ordered_triple_of_three_unit ha_n hb_n hc_n hab hbc hac.symm
    have hmem_p (q : E) (hq : q ∈ ({p₁, p₂, p₃} : Set E)) :
        q ∈ perimeterSupport (⊤ : Opens _) C ∧ ‖q‖ = 1 := by
      rw [hset_eq] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨ha_s, ha_n⟩
      · exact ⟨hb_s, hb_n⟩
      · exact ⟨hc_s, hc_n⟩
    obtain ⟨hp₁_s, hp₁_n⟩ := hmem_p p₁ (by simp)
    obtain ⟨hp₂_s, hp₂_n⟩ := hmem_p p₂ (by simp)
    obtain ⟨hp₃_s, hp₃_n⟩ := hmem_p p₃ (by simp)
    have hsupp3 : perimeterSupport (⊤ : Opens _) C ⊆
        {0} ∪ {z | ∃ t : ℝ, 0 < t ∧ (z = t • p₁ ∨ z = t • p₂ ∨ z = t • p₃)} := by
      intro z hz
      by_cases hz0 : z = 0
      · exact Or.inl hz0
      · right
        have hzU : z ∈ ⋃ q ∈ Sfin, (fun t : ℝ ↦ t • q) '' Ioi 0 := hsupp_eq ▸ ⟨hz, hz0⟩
        simp only [mem_iUnion, mem_image, mem_Ioi] at hzU
        obtain ⟨q, hq, t, ht, rfl⟩ := hzU
        have hq_mem : q ∈ ({a, b, c} : Set E) := by
          rw [hSfin_eq] at hq
          simpa [Finset.mem_insert, Finset.mem_singleton] using hq
        rw [← hset_eq] at hq_mem
        rcases hq_mem with rfl | rfl | rfl
        · exact ⟨t, ht, Or.inl rfl⟩
        · exact ⟨t, ht, Or.inr (Or.inl rfl)⟩
        · exact ⟨t, ht, Or.inr (Or.inr rfl)⟩
    exact not_three_rays_perimeterSupport hp₁_n hp₂_n hp₃_n h12 h23 hp₁_s hp₂_s hp₃_s hsupp3

end PlanarClassification

end TauCeti
