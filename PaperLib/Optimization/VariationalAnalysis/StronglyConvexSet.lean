module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

import Mathlib.Topology.Order.Compact

/-!
# Strongly Convex Sets, Relative Strong Convexity, and Normal-Cone Lipschitz Bounds

Geometric theory of strongly convex sets and relatively strongly convex sets in real inner product
spaces following Vial (*J. Math. Econom.* 9 (1982), 187–205), together with normalized-vector
Lipschitz bounds, normal-cone hypomonotonicity and Lipschitz inverse-mapping inequalities, unique
attainment and Lipschitz stability of linear support-function maximizers, and exact ball/slice
sharpness witnesses.

## Main declarations

- **Normalized vector Lipschitz bound**:
  `Optimization.norm_normalize_sub_normalize_le`,
  `Optimization.norm_normalize_sub_normalize_le_of_norm_ge`.
- **Strongly convex sets and Vial's normal-cone inequality**:
  `Optimization.IsRadiusStronglyConvexSet`, `Optimization.IsRadiusStronglyConvexSet.convex`,
  `Optimization.IsRadiusStronglyConvexSet.mono`,
  `Optimization.IsRadiusStronglyConvexSet.norm_sub_sq_div_le_inner_of_mem_normalCone`,
  `Optimization.IsRadiusStronglyConvexSet.norm_sub_le_of_mem_normalCone`,
  `Optimization.IsRadiusStronglyConvexSet.norm_sub_le_of_isMaxOn_inner`,
  `Optimization.IsRadiusStronglyConvexSet.existsUnique_isMaxOn_inner`.
- **Relatively strongly convex sets and relative normal cone**:
  `Optimization.IsRelStronglyConvexSet`, `Optimization.IsRelStronglyConvexSet.convex`,
  `Optimization.IsRadiusStronglyConvexSet.isRelStronglyConvexSet`,
  `Optimization.isRadiusStronglyConvexSet_iff_isRelStronglyConvexSet_of_affineSpan_eq_top`,
  `Optimization.relNormalCone`,
  `Optimization.IsRelStronglyConvexSet.norm_sub_sq_div_le_inner_of_mem_relNormalCone`,
  `Optimization.IsRelStronglyConvexSet.norm_sub_le_of_mem_relNormalCone`,
  `Optimization.IsRelStronglyConvexSet.norm_sub_le_of_isMaxOn_inner`,
  `Optimization.IsRelStronglyConvexSet.eq_of_isMaxOn_inner`,
  `Optimization.IsRelStronglyConvexSet.existsUnique_isMaxOn_inner`.
- **Closed-ball witnesses, affine slices, and sharpness**:
  `Optimization.isRadiusStronglyConvexSet_closedBall`,
  `Optimization.not_isRadiusStronglyConvexSet_closedBall_of_lt`,
  `Optimization.closedBall_vial_equality_of_norm_eq_one`,
  `Optimization.IsRelStronglyConvexSet.inter_affineSubspace`,
  `Optimization.isRelStronglyConvexSet_inter_affineSubspace`,
  `Optimization.exists_isRelStronglyConvexSet_not_isRadiusStronglyConvexSet_euclideanSpace`.
-/

public section

open scoped InnerProductSpace

namespace Optimization

section NormalizedLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_normalize_sub_normalize_le_of_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : ‖x‖ ≤ ‖y‖) : ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ ‖x - y‖ / ‖x‖ := by
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  rw [le_div_iff₀' hx_pos, ← norm_smul_of_nonneg hx_pos.le]
  have hsmul : ‖x‖ • ((‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)) = x - (‖x‖ / ‖y‖) • y := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul, smul_smul, div_eq_mul_inv]
  rw [hsmul]
  have hsq : ‖x - (‖x‖ / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have ht_nonneg : 0 ≤ ‖x‖ / ‖y‖ := div_nonneg hx_pos.le hy_pos.le
    have hnorm_ty : ‖(‖x‖ / ‖y‖) • y‖ = ‖x‖ := by
      rw [norm_smul_of_nonneg ht_nonneg, div_mul_cancel₀ _ hy_pos.ne']
    have hlhs : ‖x - (‖x‖ / ‖y‖) • y‖ ^ 2 = 2 * ‖x‖ ^ 2 - 2 * (‖x‖ / ‖y‖) * ⟪x, y⟫_ℝ := by
      rw [norm_sub_sq_real, hnorm_ty, real_inner_smul_right]
      ring
    have hrhs : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
    have hcs : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    have hmul : 0 ≤ ‖y‖ * (‖x - y‖ ^ 2 - ‖x - (‖x‖ / ‖y‖) • y‖ ^ 2) := by
      have hid : ‖y‖ * (‖x - y‖ ^ 2 - ‖x - (‖x‖ / ‖y‖) • y‖ ^ 2) =
          (‖y‖ - ‖x‖) * (‖y‖ * (‖y‖ + ‖x‖) - 2 * ⟪x, y⟫_ℝ) := by
        rw [hlhs, hrhs]
        field_simp [hy_pos.ne']
        ring
      rw [hid]
      exact mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith)
    have hdiff : 0 ≤ ‖x - y‖ ^ 2 - ‖x - (‖x‖ / ‖y‖) • y‖ ^ 2 :=
      nonneg_of_mul_nonneg_right hmul hy_pos
    linarith
  nlinarith [norm_nonneg (x - (‖x‖ / ‖y‖) • y), norm_nonneg (x - y)]

/-- For any two nonzero vectors `x, y` in a real inner product space, the Euclidean distance
between their unit normalizations `‖x‖⁻¹ • x` and `‖y‖⁻¹ • y` is bounded above by
`‖x - y‖ / min ‖x‖ ‖y‖`. -/
theorem norm_normalize_sub_normalize_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ ‖x - y‖ / min ‖x‖ ‖y‖ := by
  rcases le_total ‖x‖ ‖y‖ with hxy | hyx
  · rw [min_eq_left hxy]
    exact norm_normalize_sub_normalize_le_of_le hx hy hxy
  · rw [min_eq_right hyx, norm_sub_rev, norm_sub_rev x y]
    exact norm_normalize_sub_normalize_le_of_le hy hx hyx

/-- On the complement of an open ball `{z : E | r ≤ ‖z‖}` with `0 < r`, unit normalization
`z ↦ ‖z‖⁻¹ • z` is `(1 / r)`-Lipschitz. -/
theorem norm_normalize_sub_normalize_le_of_norm_ge {x y : E} {r : ℝ} (hr : 0 < r)
    (hx : r ≤ ‖x‖) (hy : r ≤ ‖y‖) :
    ‖(‖x‖⁻¹ • x) - (‖y‖⁻¹ • y)‖ ≤ ‖x - y‖ / r := by
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hx)
  have hy0 : y ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hy)
  exact (norm_normalize_sub_normalize_le hx0 hy0).trans
    (div_le_div_of_nonneg_left (norm_nonneg _) hr (le_min hx hy))

end NormalizedLipschitz

section StronglyConvexSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma le_of_forall_Ioo_mul_le {A B : ℝ} (hA : 0 ≤ A)
    (h : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t * A ≤ B) : A ≤ B := by
  by_contra! hlt
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
    linarith
  · rcases le_or_gt 0 B with hB | hB
    · have ht : (A + B) / (2 * A) ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
      have h1 := h _ ht
      have h2 : (A + B) / (2 * A) * A = (A + B) / 2 := by
        field_simp [hA_pos.ne']
      linarith
    · have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
      linarith

private lemma norm_sub_sq_div_le_inner_aux {R : ℝ} (hR : 0 < R) {x₁ x₂ p₁ : E} (h1 : ‖p₁‖ = 1)
    (hball : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ⟪p₁, (t • x₁ + (1 - t) • x₂ +
        (t * (1 - t) / (2 * R) * ‖x₁ - x₂‖ ^ 2) • p₁) - x₁⟫_ℝ ≤ 0) :
    ‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ := by
  refine le_of_forall_Ioo_mul_le (by positivity) fun t ht ↦ ?_
  set δ : ℝ := t * (1 - t) / (2 * R) * ‖x₁ - x₂‖ ^ 2
  have hsub : (t • x₁ + (1 - t) • x₂ + δ • p₁) - x₁ = (1 - t) • (x₂ - x₁) + δ • p₁ := by
    have hx₁_eq : t • x₁ - x₁ = -((1 - t) • x₁) := by
      rw [sub_smul, one_smul]; abel
    calc
      (t • x₁ + (1 - t) • x₂ + δ • p₁) - x₁
          = (t • x₁ - x₁) + (1 - t) • x₂ + δ • p₁ := by abel
      _ = (1 - t) • (x₂ - x₁) + δ • p₁ := by
          rw [hx₁_eq, smul_sub]; abel
  have hle := hball t ht
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h1, one_pow, mul_one,
    show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at hle
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hprod : (1 - t) * (t * (‖x₁ - x₂‖ ^ 2 / (2 * R)) - ⟪p₁, x₁ - x₂⟫_ℝ) ≤ 0 := by
    have hδ : δ = (1 - t) * (t * (‖x₁ - x₂‖ ^ 2 / (2 * R))) := by
      dsimp [δ]; ring
    linarith
  have hnonpos : t * (‖x₁ - x₂‖ ^ 2 / (2 * R)) - ⟪p₁, x₁ - x₂⟫_ℝ ≤ 0 :=
    nonpos_of_mul_nonpos_right hprod h1t
  linarith

private lemma norm_sub_le_of_hypomonotone {R : ℝ} (hR : 0 < R) {x₁ x₂ p₁ p₂ : E}
    (h1 : ‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ)
    (h2 : ‖x₂ - x₁‖ ^ 2 / (2 * R) ≤ ⟪p₂, x₂ - x₁⟫_ℝ) :
    ‖x₁ - x₂‖ ≤ R * ‖p₁ - p₂‖ := by
  rw [norm_sub_rev x₂ x₁, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h2
  have hsum : ‖x₁ - x₂‖ ^ 2 / R ≤ ⟪p₁ - p₂, x₁ - x₂⟫_ℝ := by
    rw [inner_sub_left]
    have hhalves : ‖x₁ - x₂‖ ^ 2 / R = ‖x₁ - x₂‖ ^ 2 / (2 * R) + ‖x₁ - x₂‖ ^ 2 / (2 * R) := by
      ring
    linarith
  have hcs : ⟪p₁ - p₂, x₁ - x₂⟫_ℝ ≤ ‖p₁ - p₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
  have hmul : ‖x₁ - x₂‖ ^ 2 ≤ R * ‖p₁ - p₂‖ * ‖x₁ - x₂‖ := by
    have hle : ‖x₁ - x₂‖ ^ 2 / R ≤ ‖p₁ - p₂‖ * ‖x₁ - x₂‖ := hsum.trans hcs
    have hmul' := mul_le_mul_of_nonneg_left hle hR.le
    rwa [mul_div_cancel₀ _ hR.ne', ← mul_assoc] at hmul'
  rcases eq_or_lt_of_le (norm_nonneg (x₁ - x₂)) with h0 | hpos
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right (by simpa [sq] using hmul) hpos

/-- A subset `C` of a real inner product space `E` is *`R`-strongly convex* (Vial 1982) if
`0 < R`, `C` is bounded, and for all `x, y ∈ C` and `t ∈ [0, 1]`, `C` contains the closed ball
centered at `t • x + (1 - t) • y` of radius `t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2`. -/
def IsRadiusStronglyConvexSet (R : ℝ) (C : Set E) : Prop :=
  0 < R ∧ Bornology.IsBounded C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆ C

/-- Definitional unfolding of `Optimization.IsRadiusStronglyConvexSet`. -/
theorem isRadiusStronglyConvexSet_def (R : ℝ) (C : Set E) :
    IsRadiusStronglyConvexSet R C =
      (0 < R ∧ Bornology.IsBounded C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆ C) :=
  propext Iff.rfl

theorem isRadiusStronglyConvexSet_iff {R : ℝ} {C : Set E} :
    IsRadiusStronglyConvexSet R C ↔
      0 < R ∧ Bornology.IsBounded C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆ C :=
  Iff.rfl

/-- The strong-convexity radius parameter `R` of an `R`-strongly convex set is strictly
positive. -/
theorem IsRadiusStronglyConvexSet.pos {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) : 0 < R :=
  hC.1

/-- Every `R`-strongly convex set is bounded. -/
theorem IsRadiusStronglyConvexSet.isBounded {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) :
    Bornology.IsBounded C :=
  hC.2.1

/-- Closed-ball inclusion along convex combinations in an `R`-strongly convex set. -/
theorem IsRadiusStronglyConvexSet.closedBall_subset {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ⊆ C :=
  hC.2.2 hx hy ht

/-- Every `R`-strongly convex set is convex over `ℝ`. -/
theorem IsRadiusStronglyConvexSet.convex {R : ℝ} {C : Set E} (hC : IsRadiusStronglyConvexSet R C) :
    Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hrad : 0 ≤ a * (1 - a) / (2 * R) * ‖x - y‖ ^ 2 := by
    have hR := hC.pos
    positivity
  exact hC.closedBall_subset hx hy ha_mem (Metric.mem_closedBall_self hrad)

/-- Monotonicity of set strong convexity in the radius parameter: if `C` is `R₁`-strongly convex
and `R₁ ≤ R₂`, then `C` is `R₂`-strongly convex. -/
theorem IsRadiusStronglyConvexSet.mono {R₁ R₂ : ℝ} {C : Set E} (hC : IsRadiusStronglyConvexSet R₁ C)
    (hR : R₁ ≤ R₂) : IsRadiusStronglyConvexSet R₂ C := by
  refine ⟨lt_of_lt_of_le hC.pos hR, hC.isBounded, fun x hx y hy t ht ↦ ?_⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hrad : t * (1 - t) / (2 * R₂) * ‖x - y‖ ^ 2 ≤ t * (1 - t) / (2 * R₁) * ‖x - y‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (mul_nonneg ht.1 h1t) (by linarith [hC.pos]) (by linarith)
  exact (Metric.closedBall_subset_closedBall hrad).trans (hC.closedBall_subset hx hy ht)

/-- Quadratic supporting-hyperplane inequality on an `R`-strongly convex set: any unit outward
normal `p₁ ∈ normalCone C x₁` at `x₁ ∈ C` satisfies
`‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ` for all `x₂ ∈ C`. -/
theorem IsRadiusStronglyConvexSet.norm_sub_sq_div_le_inner_of_mem_normalCone {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) {x₁ x₂ p₁ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hp₁ : p₁ ∈ normalCone C x₁) (h1 : ‖p₁‖ = 1) :
    ‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ := by
  refine norm_sub_sq_div_le_inner_aux hC.pos h1 fun t ht ↦ ?_
  set δ : ℝ := t * (1 - t) / (2 * R) * ‖x₁ - x₂‖ ^ 2
  have hδ : 0 ≤ δ := by
    have hR := hC.pos
    have ht0 : 0 ≤ t := ht.1.le
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
    positivity
  have hz_ball : t • x₁ + (1 - t) • x₂ + δ • p₁ ∈
      Metric.closedBall (t • x₁ + (1 - t) • x₂) δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hδ, h1,
      mul_one]
  exact (mem_normalCone_iff.mp hp₁).2 _ (hC.closedBall_subset hx₁ hx₂ ⟨ht.1.le, ht.2.le⟩ hz_ball)

/-- Vial's normal-cone Lipschitz inequality: if `C` is `R`-strongly convex and
`p₁ ∈ normalCone C x₁` and `p₂ ∈ normalCone C x₂` are unit outward normals at `x₁, x₂ ∈ C`, then
`‖x₁ - x₂‖ ≤ R * ‖p₁ - p₂‖`. -/
theorem IsRadiusStronglyConvexSet.norm_sub_le_of_mem_normalCone {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) {x₁ x₂ p₁ p₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hp₁ : p₁ ∈ normalCone C x₁) (hp₂ : p₂ ∈ normalCone C x₂) (h1 : ‖p₁‖ = 1) (h2 : ‖p₂‖ = 1) :
    ‖x₁ - x₂‖ ≤ R * ‖p₁ - p₂‖ :=
  norm_sub_le_of_hypomonotone hC.pos
    (hC.norm_sub_sq_div_le_inner_of_mem_normalCone hx₁ hx₂ hp₁ h1)
    (hC.norm_sub_sq_div_le_inner_of_mem_normalCone hx₂ hx₁ hp₂ h2)

/-- Lipschitz dependence of linear support-function maximizers on an `R`-strongly convex set:
if `x₁, x₂ ∈ C` maximize `⟪·, v₁⟫_ℝ` and `⟪·, v₂⟫_ℝ` on `C` for nonzero `v₁, v₂ : E`, then
`‖x₁ - x₂‖ ≤ (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖`. -/
theorem IsRadiusStronglyConvexSet.norm_sub_le_of_isMaxOn_inner {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) {x₁ x₂ v₁ v₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hm₁ : IsMaxOn (fun y ↦ ⟪y, v₁⟫_ℝ) C x₁) (hm₂ : IsMaxOn (fun y ↦ ⟪y, v₂⟫_ℝ) C x₂) :
    ‖x₁ - x₂‖ ≤ (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖ := by
  have hp₁ : ‖v₁‖⁻¹ • v₁ ∈ normalCone C x₁ := by
    refine smul_mem_normalCone (inv_nonneg.mpr (norm_nonneg v₁)) ⟨hx₁, fun y hy ↦ ?_⟩
    have hle : ⟪y, v₁⟫_ℝ ≤ ⟪x₁, v₁⟫_ℝ := isMaxOn_iff.mp hm₁ y hy
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hp₂ : ‖v₂‖⁻¹ • v₂ ∈ normalCone C x₂ := by
    refine smul_mem_normalCone (inv_nonneg.mpr (norm_nonneg v₂)) ⟨hx₂, fun y hy ↦ ?_⟩
    have hle : ⟪y, v₂⟫_ℝ ≤ ⟪x₂, v₂⟫_ℝ := isMaxOn_iff.mp hm₂ y hy
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hn₁ : ‖‖v₁‖⁻¹ • v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
  have hn₂ : ‖‖v₂‖⁻¹ • v₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₂)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₂)]
  calc
    ‖x₁ - x₂‖ ≤ R * ‖(‖v₁‖⁻¹ • v₁) - (‖v₂‖⁻¹ • v₂)‖ :=
      hC.norm_sub_le_of_mem_normalCone hx₁ hx₂ hp₁ hp₂ hn₁ hn₂
    _ ≤ R * (‖v₁ - v₂‖ / min ‖v₁‖ ‖v₂‖) :=
      mul_le_mul_of_nonneg_left (norm_normalize_sub_normalize_le hv₁ hv₂) hC.pos.le
    _ = (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖ := by ring

/-- On a nonempty compact `R`-strongly convex set `C`, every nonzero linear functional
`y ↦ ⟪y, v⟫_ℝ` attains its maximum on `C` at a unique point. -/
theorem IsRadiusStronglyConvexSet.existsUnique_isMaxOn_inner {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {v : E} (hv_ne : v ≠ 0) :
    ∃! x, x ∈ C ∧ IsMaxOn (fun y ↦ ⟪y, v⟫_ℝ) C x := by
  obtain ⟨x, hx, hm⟩ :=
    hC_comp.exists_isMaxOn hC_ne
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  refine ⟨x, ⟨hx, hm⟩, fun y hy ↦ ?_⟩
  have hle := hC.norm_sub_le_of_isMaxOn_inner hy.1 hx hv_ne hv_ne hy.2 hm
  rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

end StronglyConvexSets

section RelativeStronglyConvexSets

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A subset `C` of a real inner product space `E` is *relatively `R`-strongly convex* if
`0 < R`, `C` is bounded, and for all `x, y ∈ C` and `t ∈ [0, 1]`, `C` contains the intersection of
`affineSpan ℝ C` with the closed ball centered at `t • x + (1 - t) • y` of radius
`t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2`. -/
def IsRelStronglyConvexSet (R : ℝ) (C : Set E) : Prop :=
  0 < R ∧ Bornology.IsBounded C ∧
    ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ∩
        (affineSpan ℝ C : Set E) ⊆ C

/-- Definitional unfolding of `Optimization.IsRelStronglyConvexSet`. -/
theorem isRelStronglyConvexSet_def (R : ℝ) (C : Set E) :
    IsRelStronglyConvexSet R C =
      (0 < R ∧ Bornology.IsBounded C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ∩
            (affineSpan ℝ C : Set E) ⊆ C) :=
  propext Iff.rfl

theorem isRelStronglyConvexSet_iff {R : ℝ} {C : Set E} :
    IsRelStronglyConvexSet R C ↔
      0 < R ∧ Bornology.IsBounded C ∧
        ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ∩
            (affineSpan ℝ C : Set E) ⊆ C :=
  Iff.rfl

/-- Positivity of the radius parameter `R` for a relatively `R`-strongly convex set. -/
theorem IsRelStronglyConvexSet.pos {R : ℝ} {C : Set E} (hC : IsRelStronglyConvexSet R C) :
    0 < R :=
  hC.1

/-- Boundedness of a relatively `R`-strongly convex set. -/
theorem IsRelStronglyConvexSet.isBounded {R : ℝ} {C : Set E} (hC : IsRelStronglyConvexSet R C) :
    Bornology.IsBounded C :=
  hC.2.1

/-- Relative closed-ball inclusion along convex combinations in a relatively `R`-strongly convex
set. -/
theorem IsRelStronglyConvexSet.closedBall_inter_affineSpan_subset {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) {x y : E} (hx : x ∈ C) (hy : y ∈ C)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Metric.closedBall (t • x + (1 - t) • y) (t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2) ∩
      (affineSpan ℝ C : Set E) ⊆ C :=
  hC.2.2 hx hy ht

/-- Every relatively `R`-strongly convex set is convex over `ℝ`. -/
theorem IsRelStronglyConvexSet.convex {R : ℝ} {C : Set E} (hC : IsRelStronglyConvexSet R C) :
    Convex ℝ C := by
  intro x hx y hy a b ha hb hab
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  have hrad : 0 ≤ a * (1 - a) / (2 * R) * ‖x - y‖ ^ 2 := by
    have hR := hC.pos
    positivity
  have haff : a • x + (1 - a) • y ∈ (affineSpan ℝ C : Set E) :=
    (affineSpan ℝ C).convex (subset_affineSpan ℝ C hx) (subset_affineSpan ℝ C hy) ha hb hab
  exact hC.closedBall_inter_affineSpan_subset hx hy ha_mem ⟨Metric.mem_closedBall_self hrad, haff⟩

/-- Monotonicity of relative strong convexity in the radius parameter `R`. -/
theorem IsRelStronglyConvexSet.mono {R₁ R₂ : ℝ} {C : Set E} (hC : IsRelStronglyConvexSet R₁ C)
    (hR : R₁ ≤ R₂) : IsRelStronglyConvexSet R₂ C := by
  refine ⟨lt_of_lt_of_le hC.pos hR, hC.isBounded, fun x hx y hy t ht ↦ ?_⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hrad : t * (1 - t) / (2 * R₂) * ‖x - y‖ ^ 2 ≤ t * (1 - t) / (2 * R₁) * ‖x - y‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (mul_nonneg ht.1 h1t) (by linarith [hC.pos]) (by linarith)
  exact (Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall hrad)).trans
    (hC.closedBall_inter_affineSpan_subset hx hy ht)

/-- Every `R`-strongly convex set is relatively `R`-strongly convex. -/
theorem IsRadiusStronglyConvexSet.isRelStronglyConvexSet {R : ℝ} {C : Set E}
    (hC : IsRadiusStronglyConvexSet R C) : IsRelStronglyConvexSet R C :=
  ⟨hC.pos, hC.isBounded, fun _ hx _ hy _ ht ↦
    Set.inter_subset_left.trans (hC.closedBall_subset hx hy ht)⟩

/-- When `affineSpan ℝ C = ⊤`, `R`-strong convexity and relative `R`-strong convexity coincide. -/
theorem isRadiusStronglyConvexSet_iff_isRelStronglyConvexSet_of_affineSpan_eq_top
    {R : ℝ} {C : Set E} (hspan : affineSpan ℝ C = ⊤) :
    IsRadiusStronglyConvexSet R C ↔ IsRelStronglyConvexSet R C := by
  refine ⟨IsRadiusStronglyConvexSet.isRelStronglyConvexSet, fun hC ↦ ⟨hC.pos, hC.isBounded, ?_⟩⟩
  intro x hx y hy t ht z hz
  exact hC.closedBall_inter_affineSpan_subset hx hy ht ⟨hz, by simp [hspan]⟩

/-- The *relative normal cone* to `C` at `x`, consisting of vectors in the direction submodule
`(affineSpan ℝ C).direction` making nonpositive inner product with `y - x` for every `y ∈ C`.
Unlike `Optimization.normalCone`, this definition does not require `x ∈ C`, so `0` always belongs
to `relNormalCone C x`; at points `x ∈ C` the two cones agree inside `(affineSpan ℝ C).direction`
(see `relNormalCone_eq_direction_inter_normalCone`). -/
def relNormalCone (C : Set E) (x : E) : Set E :=
  {z ∈ ((affineSpan ℝ C).direction : Set E) | ∀ y ∈ C, ⟪z, y - x⟫_ℝ ≤ 0}

/-- Definitional unfolding of `Optimization.relNormalCone`. -/
theorem relNormalCone_def (C : Set E) (x : E) :
    relNormalCone C x =
      {z ∈ ((affineSpan ℝ C).direction : Set E) | ∀ y ∈ C, ⟪z, y - x⟫_ℝ ≤ 0} := by
  ext z
  rfl

theorem mem_relNormalCone_iff {C : Set E} {x z : E} :
    z ∈ relNormalCone C x ↔ z ∈ (affineSpan ℝ C).direction ∧ ∀ y ∈ C, ⟪z, y - x⟫_ℝ ≤ 0 :=
  Iff.rfl

/-- `0` always belongs to `Optimization.relNormalCone C x`. -/
theorem zero_mem_relNormalCone (C : Set E) (x : E) : (0 : E) ∈ relNormalCone C x :=
  ⟨(affineSpan ℝ C).direction.zero_mem, fun _ _ ↦ by simp⟩

/-- `Optimization.relNormalCone C x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_relNormalCone {C : Set E} {x z : E} {c : ℝ} (hc : 0 ≤ c)
    (hz : z ∈ relNormalCone C x) : c • z ∈ relNormalCone C x :=
  ⟨(affineSpan ℝ C).direction.smul_mem c hz.1, fun y hy ↦ by
    rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hz.2 y hy)⟩

/-- `Optimization.relNormalCone C x` is closed under addition. -/
theorem add_mem_relNormalCone {C : Set E} {x u v : E}
    (hu : u ∈ relNormalCone C x) (hv : v ∈ relNormalCone C x) :
    u + v ∈ relNormalCone C x :=
  ⟨(affineSpan ℝ C).direction.add_mem hu.1 hv.1, fun y hy ↦ by
    rw [inner_add_left]; exact add_nonpos (hu.2 y hy) (hv.2 y hy)⟩

/-- `Optimization.relNormalCone C x` is convex over `ℝ`. -/
theorem convex_relNormalCone (C : Set E) (x : E) : Convex ℝ (relNormalCone C x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_relNormalCone (smul_mem_relNormalCone ha hu) (smul_mem_relNormalCone hb hv)

/-- At any `x ∈ C`, every relative normal vector belongs to `Optimization.normalCone`. -/
theorem mem_normalCone_of_mem_relNormalCone {C : Set E} {x z : E} (hx : x ∈ C)
    (hz : z ∈ relNormalCone C x) : z ∈ normalCone C x :=
  ⟨hx, hz.2⟩

/-- At any `x ∈ C`, `relNormalCone C x` equals `(affineSpan ℝ C).direction ∩ normalCone C x`. -/
theorem relNormalCone_eq_direction_inter_normalCone {C : Set E} {x : E} (hx : x ∈ C) :
    relNormalCone C x = ((affineSpan ℝ C).direction : Set E) ∩ normalCone C x := by
  ext z
  rw [Set.mem_inter_iff, SetLike.mem_coe, mem_relNormalCone_iff, mem_normalCone_iff]
  exact ⟨fun ⟨hdir, hle⟩ ↦ ⟨hdir, hx, hle⟩, fun ⟨hdir, _, hle⟩ ↦ ⟨hdir, hle⟩⟩

/-- Quadratic supporting-hyperplane inequality on a relatively `R`-strongly convex set: any unit
relative outward normal `p₁ ∈ relNormalCone C x₁` at `x₁ ∈ C` satisfies
`‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ` for all `x₂ ∈ C`. -/
theorem IsRelStronglyConvexSet.norm_sub_sq_div_le_inner_of_mem_relNormalCone {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) {x₁ x₂ p₁ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hp₁ : p₁ ∈ relNormalCone C x₁) (h1 : ‖p₁‖ = 1) :
    ‖x₁ - x₂‖ ^ 2 / (2 * R) ≤ ⟪p₁, x₁ - x₂⟫_ℝ := by
  refine norm_sub_sq_div_le_inner_aux hC.pos h1 fun t ht ↦ ?_
  set m : E := t • x₁ + (1 - t) • x₂
  set δ : ℝ := t * (1 - t) / (2 * R) * ‖x₁ - x₂‖ ^ 2
  have ht0 : 0 ≤ t := ht.1.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2.le
  have hδ : 0 ≤ δ := by
    have hR := hC.pos
    positivity
  have hm_aff : m ∈ affineSpan ℝ C :=
    (affineSpan ℝ C).convex (subset_affineSpan ℝ C hx₁) (subset_affineSpan ℝ C hx₂)
      ht0 h1t (by ring)
  have hz_aff : m + δ • p₁ ∈ (affineSpan ℝ C : Set E) := by
    have hvadd := AffineSubspace.vadd_mem_of_mem_direction
      ((affineSpan ℝ C).direction.smul_mem δ hp₁.1) hm_aff
    rwa [vadd_eq_add, add_comm] at hvadd
  have hz_ball : m + δ • p₁ ∈ Metric.closedBall m δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hδ, h1,
      mul_one]
  exact hp₁.2 _
    (hC.closedBall_inter_affineSpan_subset hx₁ hx₂ ⟨ht0, ht.2.le⟩ ⟨hz_ball, hz_aff⟩)

/-- Relative Vial normal-cone Lipschitz inequality: if `C` is relatively `R`-strongly convex and
`p₁ ∈ relNormalCone C x₁` and `p₂ ∈ relNormalCone C x₂` are unit relative normals at `x₁, x₂ ∈ C`,
then `‖x₁ - x₂‖ ≤ R * ‖p₁ - p₂‖`. -/
theorem IsRelStronglyConvexSet.norm_sub_le_of_mem_relNormalCone {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) {x₁ x₂ p₁ p₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hp₁ : p₁ ∈ relNormalCone C x₁) (hp₂ : p₂ ∈ relNormalCone C x₂)
    (h1 : ‖p₁‖ = 1) (h2 : ‖p₂‖ = 1) :
    ‖x₁ - x₂‖ ≤ R * ‖p₁ - p₂‖ :=
  norm_sub_le_of_hypomonotone hC.pos
    (hC.norm_sub_sq_div_le_inner_of_mem_relNormalCone hx₁ hx₂ hp₁ h1)
    (hC.norm_sub_sq_div_le_inner_of_mem_relNormalCone hx₂ hx₁ hp₂ h2)

/-- Lipschitz dependence of linear support-function maximizers on a relatively `R`-strongly convex
set along nonzero directions `v₁, v₂ ∈ (affineSpan ℝ C).direction`:
`‖x₁ - x₂‖ ≤ (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖`. -/
theorem IsRelStronglyConvexSet.norm_sub_le_of_isMaxOn_inner {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) {x₁ x₂ v₁ v₂ : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hv₁_dir : v₁ ∈ (affineSpan ℝ C).direction) (hv₂_dir : v₂ ∈ (affineSpan ℝ C).direction)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (hm₁ : IsMaxOn (fun y ↦ ⟪y, v₁⟫_ℝ) C x₁) (hm₂ : IsMaxOn (fun y ↦ ⟪y, v₂⟫_ℝ) C x₂) :
    ‖x₁ - x₂‖ ≤ (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖ := by
  have hp₁ : ‖v₁‖⁻¹ • v₁ ∈ relNormalCone C x₁ := by
    refine smul_mem_relNormalCone (inv_nonneg.mpr (norm_nonneg v₁)) ⟨hv₁_dir, fun y hy ↦ ?_⟩
    have hle : ⟪y, v₁⟫_ℝ ≤ ⟪x₁, v₁⟫_ℝ := isMaxOn_iff.mp hm₁ y hy
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hp₂ : ‖v₂‖⁻¹ • v₂ ∈ relNormalCone C x₂ := by
    refine smul_mem_relNormalCone (inv_nonneg.mpr (norm_nonneg v₂)) ⟨hv₂_dir, fun y hy ↦ ?_⟩
    have hle : ⟪y, v₂⟫_ℝ ≤ ⟪x₂, v₂⟫_ℝ := isMaxOn_iff.mp hm₂ y hy
    rw [real_inner_comm, inner_sub_left]
    linarith
  have hn₁ : ‖‖v₁‖⁻¹ • v₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₁)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁)]
  have hn₂ : ‖‖v₂‖⁻¹ • v₂‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v₂)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₂)]
  calc
    ‖x₁ - x₂‖ ≤ R * ‖(‖v₁‖⁻¹ • v₁) - (‖v₂‖⁻¹ • v₂)‖ :=
      hC.norm_sub_le_of_mem_relNormalCone hx₁ hx₂ hp₁ hp₂ hn₁ hn₂
    _ ≤ R * (‖v₁ - v₂‖ / min ‖v₁‖ ‖v₂‖) :=
      mul_le_mul_of_nonneg_left (norm_normalize_sub_normalize_le hv₁ hv₂) hC.pos.le
    _ = (R / min ‖v₁‖ ‖v₂‖) * ‖v₁ - v₂‖ := by ring

/-- Uniqueness of maximizers of `y ↦ ⟪y, v⟫_ℝ` on a relatively `R`-strongly convex set `C` along
any nonzero direction `v ∈ (affineSpan ℝ C).direction`. -/
theorem IsRelStronglyConvexSet.eq_of_isMaxOn_inner {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) {x₁ x₂ v : E} (hx₁ : x₁ ∈ C) (hx₂ : x₂ ∈ C)
    (hv_dir : v ∈ (affineSpan ℝ C).direction) (hv_ne : v ≠ 0)
    (hm₁ : IsMaxOn (fun y ↦ ⟪y, v⟫_ℝ) C x₁) (hm₂ : IsMaxOn (fun y ↦ ⟪y, v⟫_ℝ) C x₂) :
    x₁ = x₂ := by
  have hle := hC.norm_sub_le_of_isMaxOn_inner hx₁ hx₂ hv_dir hv_dir hv_ne hv_ne hm₁ hm₂
  rw [sub_self, norm_zero, mul_zero] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- On a nonempty compact relatively `R`-strongly convex set `C`, every nonzero direction
`v ∈ (affineSpan ℝ C).direction` admits a unique maximizer of `y ↦ ⟪y, v⟫_ℝ` on `C`. -/
theorem IsRelStronglyConvexSet.existsUnique_isMaxOn_inner {R : ℝ} {C : Set E}
    (hC : IsRelStronglyConvexSet R C) (hC_ne : C.Nonempty) (hC_comp : IsCompact C)
    {v : E} (hv_dir : v ∈ (affineSpan ℝ C).direction) (hv_ne : v ≠ 0) :
    ∃! x, x ∈ C ∧ IsMaxOn (fun y ↦ ⟪y, v⟫_ℝ) C x := by
  obtain ⟨x, hx, hm⟩ :=
    hC_comp.exists_isMaxOn hC_ne
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).continuousOn
  exact ⟨x, ⟨hx, hm⟩, fun y hy ↦ hC.eq_of_isMaxOn_inner hy.1 hx hv_dir hv_ne hy.2 hm⟩

end RelativeStronglyConvexSets

section BallsSlicesAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_combo_sq (u v : E) (t : ℝ) :
    ‖t • u + (1 - t) • v‖ ^ 2 = t * ‖u‖ ^ 2 + (1 - t) * ‖v‖ ^ 2 - t * (1 - t) * ‖u - v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Every closed ball `Metric.closedBall c R` of strictly positive radius `R > 0` in a real inner
product space is `R`-strongly convex. -/
theorem isRadiusStronglyConvexSet_closedBall (c : E) {R : ℝ} (hR : 0 < R) :
    IsRadiusStronglyConvexSet R (Metric.closedBall c R) := by
  refine ⟨hR, Metric.isBounded_closedBall, fun x hx y hy t ht z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hx hy hz ⊢
  set m : E := t • x + (1 - t) • y
  set δ : ℝ := t * (1 - t) / (2 * R) * ‖x - y‖ ^ 2
  have ht0 : 0 ≤ t := ht.1
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hδ : 0 ≤ δ := by positivity
  have hm_sub : m - c = t • (x - c) + (1 - t) • (y - c) := by
    calc
      t • x + (1 - t) • y - c = t • x + (1 - t) • y - (t + (1 - t)) • c := by
        rw [add_sub_cancel, one_smul]
      _ = t • (x - c) + (1 - t) • (y - c) := by
        rw [add_smul, smul_sub, smul_sub]; abel
  have huv : (x - c) - (y - c) = x - y := by abel
  have hux : ‖x - c‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR])
  have huy : ‖y - c‖ ^ 2 ≤ R ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR])
  have hm_sq : ‖m - c‖ ^ 2 ≤ R ^ 2 - 2 * R * δ := by
    rw [hm_sub, norm_combo_sq, huv]
    have htx : t * ‖x - c‖ ^ 2 ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left hux ht0
    have hty : (1 - t) * ‖y - c‖ ^ 2 ≤ (1 - t) * R ^ 2 := mul_le_mul_of_nonneg_left huy h1t
    have htR2 : t * R ^ 2 + (1 - t) * R ^ 2 = R ^ 2 := by ring
    have h2Rδ : 2 * R * δ = t * (1 - t) * ‖x - y‖ ^ 2 := by
      dsimp [δ]
      field_simp [hR.ne']
    linarith
  have hRδ_nonneg : 0 ≤ R - δ := by
    have h0 : 0 ≤ ‖m - c‖ ^ 2 := sq_nonneg _
    nlinarith
  have hm_le : ‖m - c‖ ≤ R - δ := by
    have hsq : ‖m - c‖ ^ 2 ≤ (R - δ) ^ 2 := by nlinarith [sq_nonneg δ]
    nlinarith [norm_nonneg (m - c)]
  have htri : ‖z - c‖ ≤ ‖z - m‖ + ‖m - c‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (z - m) (m - c)
  linarith

/-- Sharpness of the radius modulus for Euclidean balls: in any nontrivial real inner product
space, `Metric.closedBall c R` (`0 < R`) is not `R'`-strongly convex for any `R' < R`. -/
theorem not_isRadiusStronglyConvexSet_closedBall_of_lt [Nontrivial E] (c : E) {R R' : ℝ}
    (hR : 0 < R) (hR' : R' < R) :
    ¬ IsRadiusStronglyConvexSet R' (Metric.closedBall c R) := by
  intro hsc
  have hR'_pos : 0 < R' := hsc.pos
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_norm : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hv_norm.le), inv_mul_cancel₀ hv_norm.ne']
  set x : E := c + R • u
  set y : E := c - R • u
  have hx : x ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, show x - c = R • u by dsimp [x]; abel,
      norm_smul_of_nonneg hR.le, hu, mul_one]
  have hy : y ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, show y - c = -(R • u) by dsimp [y]; abel,
      norm_neg, norm_smul_of_nonneg hR.le, hu, mul_one]
  set t : ℝ := (1 + R' / R) / 2
  have hratio_lt : R' / R < 1 := (div_lt_one hR).mpr hR'
  have hratio_pos : 0 < R' / R := div_pos hR'_pos hR
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩
  set δ : ℝ := t * (1 - t) / (2 * R') * ‖x - y‖ ^ 2
  have hxy_norm : ‖x - y‖ = 2 * R := by
    have hxy : x - y = (2 * R) • u := by
      dsimp [x, y]
      calc
        (c + R • u) - (c - R • u) = R • u + R • u := by abel
        _ = (2 * R) • u := by rw [← add_smul]; ring_nf
    rw [hxy, norm_smul_of_nonneg (by positivity), hu, mul_one]
  have hδ_pos : 0 < δ := by
    have ht0 : 0 < t := by dsimp [t]; linarith
    have ht1 : 0 < 1 - t := by dsimp [t]; linarith
    dsimp [δ]
    rw [hxy_norm]
    positivity
  set m : E := t • x + (1 - t) • y
  have hz_ball : m + δ • u ∈ Metric.closedBall m δ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul_of_nonneg hδ_pos.le, hu, mul_one]
  have hz_in : m + δ • u ∈ Metric.closedBall c R := hsc.closedBall_subset hx hy ht_mem hz_ball
  rw [Metric.mem_closedBall, dist_eq_norm] at hz_in
  have hm_sub : (m + δ • u) - c = ((2 * t - 1) * R + δ) • u := by
    have hm_eq : m - c = ((2 * t - 1) * R) • u := by
      change t • (c + R • u) + (1 - t) • (c - R • u) - c = ((2 * t - 1) * R) • u
      have hc_eq : t • c + (1 - t) • c - c = 0 := by
        rw [← add_smul, add_sub_cancel, one_smul, sub_self]
      have hu_eq : t • (R • u) - (1 - t) • (R • u) = ((2 * t - 1) * R) • u := by
        rw [smul_smul t R u, smul_smul (1 - t) R u, ← sub_smul]
        congr 1
        ring
      calc
        t • (c + R • u) + (1 - t) • (c - R • u) - c
            = (t • c + (1 - t) • c - c) + (t • (R • u) - (1 - t) • (R • u)) := by
              rw [smul_add, smul_sub]; abel
        _ = ((2 * t - 1) * R) • u := by rw [hc_eq, zero_add, hu_eq]
    calc
      (m + δ • u) - c = (m - c) + δ • u := by abel
      _ = ((2 * t - 1) * R + δ) • u := by rw [hm_eq, add_smul]
  have hcoef_pos : 0 ≤ (2 * t - 1) * R + δ := by
    have h2t : 0 < 2 * t - 1 := by dsimp [t]; linarith
    positivity
  rw [hm_sub, norm_smul_of_nonneg hcoef_pos, hu, mul_one] at hz_in
  have hgt : R < (2 * t - 1) * R + δ := by
    have hδ_eq : δ = 2 * t * (1 - t) * R ^ 2 / R' := by
      dsimp [δ]
      rw [hxy_norm]
      field_simp [hR'_pos.ne']
    have hexcess : (2 * t - 1) * R + δ - R = 2 * (1 - t) * R * (t * R - R') / R' := by
      rw [hδ_eq]
      field_simp [hR'_pos.ne']
      ring
    have htR : 0 < t * R - R' := by
      have ht_gt : R' / R < t := by dsimp [t]; linarith
      have hmul := mul_lt_mul_of_pos_right ht_gt hR
      rw [div_mul_cancel₀ _ hR.ne'] at hmul
      linarith
    have h1t_pos : 0 < 1 - t := by dsimp [t]; linarith
    have hpos : 0 < (2 * t - 1) * R + δ - R := by
      rw [hexcess]
      positivity
    linarith
  linarith

/-- Antipodal boundary attainment for Vial's normal-cone Lipschitz inequality on
`Metric.closedBall c R`: for any unit vector `u`, the antipodal points `c + R • u` and `c - R • u`
have unit outward normals `u` and `-u` and satisfy `‖(c + R • u) - (c - R • u)‖ = R * ‖u - (-u)‖`
with equality. -/
theorem closedBall_vial_equality_of_norm_eq_one (c : E) {R : ℝ} (hR : 0 < R) {u : E}
    (hu : ‖u‖ = 1) :
    c + R • u ∈ Metric.closedBall c R ∧
      c - R • u ∈ Metric.closedBall c R ∧
      u ∈ normalCone (Metric.closedBall c R) (c + R • u) ∧
      -u ∈ normalCone (Metric.closedBall c R) (c - R • u) ∧
      ‖(c + R • u) - (c - R • u)‖ = R * ‖u - (-u)‖ := by
  have hx₁ : c + R • u ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left,
      norm_smul_of_nonneg hR.le, hu, mul_one]
  have hx₂ : c - R • u ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg,
      norm_smul_of_nonneg hR.le, hu, mul_one]
  refine ⟨hx₁, hx₂, ⟨hx₁, fun y hy ↦ ?_⟩, ⟨hx₂, fun y hy ↦ ?_⟩, ?_⟩
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hsub : y - (c + R • u) = (y - c) - R • u := by abel
    rw [hsub, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one]
    have hcs : ⟪u, y - c⟫_ℝ ≤ ‖u‖ * ‖y - c‖ := real_inner_le_norm _ _
    rw [hu, one_mul] at hcs
    linarith
  · rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hsub : y - (c - R • u) = (y - c) + R • u := by abel
    rw [hsub, inner_neg_left, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu, one_pow, mul_one]
    have hcs : ⟪u, c - y⟫_ℝ ≤ ‖u‖ * ‖c - y‖ := real_inner_le_norm _ _
    rw [hu, one_mul, norm_sub_rev, show c - y = -(y - c) by abel, inner_neg_right] at hcs
    linarith
  · have hxy : (c + R • u) - (c - R • u) = (2 * R) • u := by
      calc
        (c + R • u) - (c - R • u) = R • u + R • u := by abel
        _ = (2 * R) • u := by rw [← add_smul]; ring_nf
    have hu2 : u - (-u) = (2 : ℝ) • u := by
      rw [sub_neg_eq_add, two_smul]
    rw [hxy, hu2, norm_smul_of_nonneg (by positivity), norm_smul_of_nonneg (by positivity),
      hu, mul_one, mul_one]
    ring

/-- Intersecting any relatively `R`-strongly convex set with an affine subspace preserves relative
`R`-strong convexity with the same modulus `R`. -/
theorem IsRelStronglyConvexSet.inter_affineSubspace {R : ℝ} {K : Set E}
    (hK : IsRelStronglyConvexSet R K) (A : AffineSubspace ℝ E) :
    IsRelStronglyConvexSet R (K ∩ (A : Set E)) := by
  refine ⟨hK.pos, hK.isBounded.subset Set.inter_subset_left, fun x hx y hy t ht z hz ↦ ?_⟩
  have hspanK : affineSpan ℝ (K ∩ (A : Set E)) ≤ affineSpan ℝ K :=
    affineSpan_mono ℝ Set.inter_subset_left
  have hspanA : affineSpan ℝ (K ∩ (A : Set E)) ≤ A :=
    affineSpan_le.mpr Set.inter_subset_right
  exact ⟨hK.closedBall_inter_affineSpan_subset hx.1 hy.1 ht ⟨hz.1, hspanK hz.2⟩, hspanA hz.2⟩

/-- Intersecting any `R`-strongly convex set `K` with an affine subspace `A` yields a relatively
`R`-strongly convex set `K ∩ A`. -/
theorem isRelStronglyConvexSet_inter_affineSubspace {R : ℝ} {K : Set E}
    (hK : IsRadiusStronglyConvexSet R K) (A : AffineSubspace ℝ E) :
    IsRelStronglyConvexSet R (K ∩ (A : Set E)) :=
  hK.isRelStronglyConvexSet.inter_affineSubspace A

/-- Concrete separation witness in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): intersecting the closed unit
disk with the horizontal coordinate line produces a nonempty compact set that is relatively
`1`-strongly convex yet fails `R`-strong convexity in `ℝ²` for every `R : ℝ`. -/
theorem exists_isRelStronglyConvexSet_not_isRadiusStronglyConvexSet_euclideanSpace :
    ∃ C : Set (EuclideanSpace ℝ (Fin 2)),
      C.Nonempty ∧ IsCompact C ∧ IsRelStronglyConvexSet 1 C ∧
        ∀ R : ℝ, ¬ IsRadiusStronglyConvexSet R C := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ e₀
  let C : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall 0 1 ∩ (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2)))
  have horth : Orthonormal ℝ (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  have he₀_norm : ‖e₀‖ = 1 := horth.1 0
  have he₁_norm : ‖e₁‖ = 1 := horth.1 1
  have he₀₁_inner : ⟪e₀, e₁⟫_ℝ = 0 := horth.2 (by decide)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ C :=
    ⟨Metric.mem_closedBall_self zero_le_one, L.zero_mem⟩
  have hL_closed : IsClosed (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) :=
    L.isClosed_of_finiteDimensional
  have hC_comp : IsCompact C :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).inter_right hL_closed
  have hC_rel : IsRelStronglyConvexSet 1 C :=
    isRelStronglyConvexSet_inter_affineSubspace
      (isRadiusStronglyConvexSet_closedBall 0 zero_lt_one) L.toAffineSubspace
  refine ⟨C, ⟨0, h0_mem⟩, hC_comp, hC_rel, fun R hsc ↦ ?_⟩
  have hR : 0 < R := hsc.pos
  have he₀_in : e₀ ∈ C := by
    refine ⟨?_, Submodule.mem_span_singleton_self e₀⟩
    rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
  have hne₀_in : -e₀ ∈ C := by
    refine ⟨?_, L.neg_mem (Submodule.mem_span_singleton_self e₀)⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀_norm]
  set δ : ℝ := (1 / 2 : ℝ) * (1 - 1 / 2) / (2 * R) * ‖e₀ - (-e₀)‖ ^ 2
  have hnorm2 : ‖e₀ - (-e₀)‖ = 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ e₀, norm_smul_of_nonneg (by positivity), he₀_norm, mul_one]
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    rw [hnorm2]
    positivity
  have hmid : (1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • (-e₀) = 0 := by
    rw [smul_neg]
    norm_num
  have hz_ball : δ • e₁ ∈
      Metric.closedBall ((1 / 2 : ℝ) • e₀ + (1 - 1 / 2 : ℝ) • (-e₀)) δ := by
    rw [hmid, Metric.mem_closedBall, dist_zero_right, norm_smul_of_nonneg hδ_pos.le, he₁_norm,
      mul_one]
  have hz_C : δ • e₁ ∈ C :=
    hsc.closedBall_subset he₀_in hne₀_in ⟨by norm_num, by norm_num⟩ hz_ball
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hz_C.2
  have hinner := congr_arg (fun w ↦ ⟪w, e₁⟫_ℝ) hc
  rw [real_inner_smul_left, he₀₁_inner, mul_zero, real_inner_smul_left,
    real_inner_self_eq_norm_sq, he₁_norm, one_pow, mul_one] at hinner
  linarith

end BallsSlicesAndSharpness

end Optimization
