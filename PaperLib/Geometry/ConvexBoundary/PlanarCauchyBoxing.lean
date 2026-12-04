module

public import PaperLib.Geometry.Convex.ConvexJoin
public import PaperLib.Geometry.Convex.Plank.TarskiBang
public import PaperLib.Geometry.ConvexBoundary.ConvexPerimeter

import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Planar Cauchy Width--Perimeter Bounds and Orientation-Preserving Rigid Boxing

This module establishes planar width--perimeter and diameter--perimeter inequalities for convex
bodies and bounded open convex sets in `EuclideanSpace ℝ (Fin 2)`, together with an
orientation-preserving Euclidean rigid-motion boxing theorem:

1. **Planar Cauchy minimal-width bound** (`ConvexBody.pi_mul_minimalWidth_le_perimeter`):
   combining Cauchy's surface area formula (`ConvexBody.cauchySurfaceAreaFormula`) with planar
   projection--width duality (`ConvexBody.projArea_eq_innerWidth_planarRot90`), we prove
   `π * K.minimalWidth ≤ (TauCeti.perimeter volume ⊤ (K : Set _)).toReal` for every planar convex
   body `K` (including degenerate bodies with empty interior, for which `K.minimalWidth = 0`).
2. **Planar chord, directional-width, and diameter bounds** (`ConvexBody.two_mul_dist_le_perimeter`,
   `ConvexBody.two_mul_innerWidth_le_perimeter`, `ConvexBody.two_mul_diam_le_perimeter`,
   `ConvexBoundary.two_mul_diam_le_perimeter_of_isOpen`): for every planar convex body `K` with
   nonempty interior (and every bounded nonempty open convex set `Ω ⊆ ℝ²`),
   `2 * dist a b ≤ P(K).toReal`, `2 * K.innerWidth v ≤ P(K).toReal` (`‖v‖ = 1`), and
   `2 * Metric.diam Ω ≤ P(Ω).toReal`.
3. **Orientation-preserving rigid boxing**
   (`ConvexBoundary.exists_affineIsometry_boxing_perimeter_minimalWidth`): every bounded nonempty
   open convex set `Ω ⊆ EuclideanSpace ℝ (Fin 2)` can be mapped by an orientation-preserving
   affine isometry `x ↦ R x + c` (`LinearMap.det R.toLinearMap = 1`) into the centered box
   `[-diam(Ω)/2, diam(Ω)/2] × [-w_K/2, w_K/2] ⊆ [-P(Ω)/4, P(Ω)/4] × [-w_K/2, w_K/2]`.

## Main declarations

- `ConvexBody.minimalWidth_le_innerWidth`: `K.minimalWidth ≤ K.innerWidth u` for unit `u`.
- `ConvexBody.pi_mul_minimalWidth_le_perimeter`: `π * K.minimalWidth ≤ P(K).toReal`.
- `ConvexBody.two_mul_dist_le_perimeter`, `ConvexBody.two_mul_innerWidth_le_perimeter`,
  `ConvexBody.two_mul_diam_le_perimeter`: planar chord, directional-width, and diameter bounds.
- `ConvexBoundary.two_mul_diam_le_perimeter_of_isOpen`,
  `ConvexBoundary.pi_mul_minimalWidth_closure_le_perimeter_of_isOpen`: open bounded convex
  corollaries.
- `ConvexBoundary.exists_affineIsometry_boxing_perimeter_minimalWidth`: orientation-preserving
  rigid boxing in `ℝ²`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace ConvexBody

section PlanarCauchy

private lemma inner_finTwo_eq (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_finTwo_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_finTwo_eq]
  ring

private lemma volume_real_unitBall_fin_one :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) = 2 := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((1 : ℕ) : ℝ) / 2 = 1 / 2 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq,
    show Real.pi ^ ((1 : ℝ) / 2) = √Real.pi from (Real.sqrt_eq_rpow Real.pi).symm]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp

private lemma volume_real_unitBall_fin_two :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [TauCeti.volume_real_unitBall, finrank_euclideanSpace_fin,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
  simp

private lemma toSphere_real_univ_fin_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ = 2 * Real.pi := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin, volume_real_unitBall_fin_two]
  norm_num

private lemma continuous_innerWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ConvexBody E) : Continuous K.innerWidth := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩
      K.supportFun :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]
      exact K.abs_supportFun_sub_le f g
  have hcont : Continuous K.innerSupportFun := by
    rw [show K.innerSupportFun = fun u ↦ K.supportFun (InnerProductSpace.toDual ℝ E u) from
      funext K.innerSupportFun_eq_supportFun_toDual]
    exact hlip.continuous.comp (InnerProductSpace.toDual ℝ E).continuous
  rw [show K.innerWidth = fun u ↦ K.innerSupportFun u + K.innerSupportFun (-u) from
    funext K.innerWidth_def]
  exact hcont.add (hcont.comp continuous_neg)

/-- For any convex body `K` in a complete real inner product space `E` and any unit vector `u`,
the minimal width `K.minimalWidth` is bounded above by the inner-product directional width
`K.innerWidth u`. -/
theorem minimalWidth_le_innerWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    K.minimalWidth ≤ K.innerWidth u := by
  rw [K.innerWidth_eq_width_toDual]
  exact K.minimalWidth_le_width (by simpa using hu)

private lemma minimalWidth_eq_zero_of_interior_eq_empty {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (K : ConvexBody E)
    (hK : interior (K : Set E) = ∅) : K.minimalWidth = 0 := by
  refine le_antisymm ?_ K.minimalWidth_nonneg
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  set V := (affineSpan ℝ (K : Set E)).direction
  have hV_ne_top : V ≠ ⊤ := fun htop ↦
    (K.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨x₀, subset_affineSpan ℝ _ hx₀⟩).mp htop)).ne_empty hK
  obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := Vᗮ) fun hbot ↦
    hV_ne_top (by simpa [hbot] using (Submodule.orthogonal_orthogonal V).symm)
  set u : E := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv_ne
  have hu_mem : u ∈ Vᗮ := Vᗮ.smul_mem _ hv_mem
  have hconst : ∀ x ∈ K, ⟪x, u⟫ = ⟪x₀, u⟫ := fun x hx ↦ by
    have hsub : x - x₀ ∈ V :=
      AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx) (subset_affineSpan ℝ _ hx₀)
    have horth : ⟪x - x₀, u⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hsub hu_mem
    rw [inner_sub_left] at horth
    linarith
  have hwidth0 : K.innerWidth u = 0 := by
    obtain ⟨x₁, hx₁, h1⟩ := K.exists_mem_inner_eq_innerSupportFun u
    obtain ⟨x₂, hx₂, h2⟩ := K.exists_mem_inner_eq_innerSupportFun (-u)
    rw [innerWidth_def, ← h1, ← h2, inner_neg_right, hconst x₁ hx₁, hconst x₂ hx₂, add_neg_cancel]
  exact (K.minimalWidth_le_innerWidth hu_norm).trans_eq hwidth0

/-- **Planar Cauchy minimal-width perimeter bound**: for every convex body `K` in
`EuclideanSpace ℝ (Fin 2)`, `π * K.minimalWidth ≤ (TauCeti.perimeter volume ⊤ (K : Set _)).toReal`.
No nonempty-interior hypothesis is required, since empty interior forces `K.minimalWidth = 0`. -/
theorem pi_mul_minimalWidth_le_perimeter (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    Real.pi * K.minimalWidth ≤
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  rcases (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).eq_empty_or_nonempty with hKe | hKi
  · rw [minimalWidth_eq_zero_of_interior_eq_empty K hKe, mul_zero]
    exact ENNReal.toReal_nonneg
  · have hcauchy := K.cauchySurfaceAreaFormula hKi
    rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl,
      volume_real_unitBall_fin_one] at hcauchy
    have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        K.projArea (u : EuclideanSpace ℝ (Fin 2)) := by
      simp_rw [K.projArea_eq_innerWidth_planarRot90]
      exact K.continuous_innerWidth.comp (planarRot90.continuous.comp continuous_subtype_val)
    have hint_proj : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        K.projArea (u : EuclideanSpace ℝ (Fin 2)))
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hconst_int : ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, K.minimalWidth
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ≤
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          K.projArea (u : EuclideanSpace ℝ (Fin 2))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
      refine integral_mono (integrable_const _) hint_proj fun u ↦ ?_
      rw [K.projArea_eq_innerWidth_planarRot90]
      have hnorm : ‖planarRot90 (u : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
        rw [norm_planarRot90, norm_eq_of_mem_sphere u]
      exact K.minimalWidth_le_innerWidth hnorm
    rw [integral_const, smul_eq_mul, toSphere_real_univ_fin_two] at hconst_int
    rw [hcauchy]
    linarith

private lemma abs_inner_sub_le_innerWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {a b : E} (ha : a ∈ K) (hb : b ∈ K) (w : E) :
    |⟪w, b - a⟫| ≤ K.innerWidth w := by
  have h1 : ⟪b - a, w⟫ ≤ K.innerWidth w := by
    rw [inner_sub_left, innerWidth_def]
    have hbw := K.inner_le_innerSupportFun w hb
    have haw := K.inner_le_innerSupportFun (-w) ha
    rw [inner_neg_right] at haw
    linarith
  have h2 : ⟪a - b, w⟫ ≤ K.innerWidth w := by
    rw [inner_sub_left, innerWidth_def]
    have haw := K.inner_le_innerSupportFun w ha
    have hbw := K.inner_le_innerSupportFun (-w) hb
    rw [inner_neg_right] at hbw
    linarith
  rw [show ⟪w, b - a⟫ = ⟪b - a, w⟫ from real_inner_comm _ _, abs_le]
  refine ⟨?_, h1⟩
  have hneg : -⟪b - a, w⟫ = ⟪a - b, w⟫ := by rw [← inner_neg_left, neg_sub]
  linarith

/-- **Planar chord-perimeter bound**: for any convex body `K` in `EuclideanSpace ℝ (Fin 2)` with
nonempty interior and any points `a, b ∈ K`, `2 * dist a b ≤ P(K).toReal`. -/
theorem two_mul_dist_le_perimeter (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ∈ K) (hb : b ∈ K) :
    2 * dist a b ≤
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  rcases eq_or_ne a b with rfl | hab
  · simp [ENNReal.toReal_nonneg]
  have hcauchy := K.cauchySurfaceAreaFormula hK
  rw [finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl,
    volume_real_unitBall_fin_one] at hcauchy
  have hcont : Continuous fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      K.projArea (u : EuclideanSpace ℝ (Fin 2)) := by
    simp_rw [K.projArea_eq_innerWidth_planarRot90]
    exact K.continuous_innerWidth.comp (planarRot90.continuous.comp continuous_subtype_val)
  have hint_proj : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      K.projArea (u : EuclideanSpace ℝ (Fin 2)))
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_abs : Integrable (fun u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      |⟪planarRot90 (u : EuclideanSpace ℝ (Fin 2)), b - a⟫|)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    (continuous_abs.comp ((continuous_inner.comp
      ((planarRot90.continuous.comp continuous_subtype_val).prodMk continuous_const)))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hle_int :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |⟪planarRot90 (u : EuclideanSpace ℝ (Fin 2)), b - a⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere ≤
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, K.projArea (u : EuclideanSpace ℝ (Fin 2))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    refine integral_mono hint_abs hint_proj fun u ↦ ?_
    rw [K.projArea_eq_innerWidth_planarRot90]
    exact abs_inner_sub_le_innerWidth ha hb _
  -- Push forward `volume.toSphere` along `planarRot90`.
  let g : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Subtype.map planarRot90 fun _ hx ↦ by simpa using hx
  have hg_mp : MeasurePreserving g (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    ⟨planarRot90.continuous.measurable.subtype_map _,
      by rw [planarRot90.map_toSphere volume, planarRot90.measurePreserving.map_eq]⟩
  let gH : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨⟨g, Subtype.map planarRot90.symm fun _ hx ↦ by simpa using hx,
      fun u ↦ Subtype.ext (planarRot90.symm_apply_apply u.1),
      fun u ↦ Subtype.ext (planarRot90.apply_symm_apply u.1)⟩,
      (planarRot90.continuous.comp continuous_subtype_val).subtype_mk _,
      (planarRot90.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hrot_eq :
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |⟪planarRot90 (u : EuclideanSpace ℝ (Fin 2)), b - a⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
      ∫ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |⟪(w : EuclideanSpace ℝ (Fin 2)), b - a⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
    change ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |⟪(g u : EuclideanSpace ℝ (Fin 2)), b - a⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = _
    exact hg_mp.integral_comp gH.measurableEmbedding
      (fun w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
        |⟪(w : EuclideanSpace ℝ (Fin 2)), b - a⟫|)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm_pos : 0 < ‖b - a‖ := norm_pos_iff.mpr hne
  set v₀ : EuclideanSpace ℝ (Fin 2) := ‖b - a‖⁻¹ • (b - a)
  have hv₀_norm : ‖v₀‖ = 1 := norm_smul_inv_norm hne
  have hba_eq : b - a = ‖b - a‖ • v₀ := by
    simp [v₀, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
  have hval :
      ∫ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        |⟪(w : EuclideanSpace ℝ (Fin 2)), b - a⟫|
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 4 * dist a b := by
    have hint1 :
        ∫ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |⟪(w : EuclideanSpace ℝ (Fin 2)), b - a⟫|
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere =
        ‖b - a‖ * ∫ w : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          |⟪(w : EuclideanSpace ℝ (Fin 2)), v₀⟫|
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere := by
      rw [← integral_const_mul]
      congr 1
      ext w
      conv_lhs => rw [hba_eq, inner_smul_right, abs_mul, abs_of_nonneg hnorm_pos.le]
    have hgamma :
        Real.pi ^ (((1 : ℕ) : ℝ) / 2) / Real.Gamma (((1 : ℕ) : ℝ) / 2 + 1) = 2 := by
      rw [Nat.cast_one, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
        show Real.pi ^ ((1 : ℝ) / 2) = √Real.pi from (Real.sqrt_eq_rpow Real.pi).symm]
      have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp
    rw [hint1, integral_sphere_abs_inner_eq_two_mul_unitBall_volume hv₀_norm,
      finrank_euclideanSpace_fin, show (2 : ℕ) - 1 = 1 by rfl, hgamma, dist_comm, dist_eq_norm]
    ring
  rw [hrot_eq, hval] at hle_int
  rw [hcauchy]
  linarith

/-- **Planar directional-width perimeter bound**: for any convex body `K` in
`EuclideanSpace ℝ (Fin 2)` with nonempty interior and any unit direction `v` (`‖v‖ = 1`),
`2 * K.innerWidth v ≤ P(K).toReal`. -/
theorem two_mul_innerWidth_le_perimeter (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1) :
    2 * K.innerWidth v ≤
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  obtain ⟨a, ha, ha_eq⟩ := K.exists_mem_inner_eq_innerSupportFun v
  obtain ⟨b, hb, hb_eq⟩ := K.exists_mem_inner_eq_innerSupportFun (-v)
  have hw_le : K.innerWidth v ≤ dist a b := by
    rw [innerWidth_def, ← ha_eq, ← hb_eq, inner_neg_right, ← sub_eq_add_neg, ← inner_sub_left]
    calc ⟪a - b, v⟫ ≤ |⟪a - b, v⟫| := le_abs_self _
      _ ≤ ‖a - b‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = dist a b := by rw [hv, mul_one, dist_eq_norm]
  linarith [K.two_mul_dist_le_perimeter hK ha hb]

/-- **Planar diameter--perimeter bound**: for any convex body `K` in `EuclideanSpace ℝ (Fin 2)`
with nonempty interior, `2 * Metric.diam (K : Set _) ≤ P(K).toReal`. -/
theorem two_mul_diam_le_perimeter (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    2 * Metric.diam (K : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal := by
  have hdiam : Metric.diam (K : Set (EuclideanSpace ℝ (Fin 2))) ≤
      (TauCeti.perimeter volume ⊤ (K : Set (EuclideanSpace ℝ (Fin 2)))).toReal / 2 := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    linarith [K.two_mul_dist_le_perimeter hK hx hy]
  linarith

end PlanarCauchy

end ConvexBody

namespace ConvexBoundary

section PlanarOpenAndBoxing

private lemma perimeter_closure_eq_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) (_hΩ_open : IsOpen Ω) :
    TauCeti.perimeter volume ⊤ (closure Ω) = TauCeti.perimeter volume ⊤ Ω := by
  have hae : closure Ω =ᵐ[volume] Ω := by
    refine ae_eq_set.2 ⟨?_, ?_⟩
    · refine measure_mono_null (fun x hx ↦ ?_) (Convex.addHaar_frontier volume hΩ)
      exact ⟨hx.1, fun hint ↦ hx.2 (interior_subset hint)⟩
    · rw [sdiff_eq_empty.2 subset_closure, measure_empty]
  exact TauCeti.perimeter_congr_ae (ae_restrict_of_ae hae)

/-- **Planar open-convex diameter--perimeter bound**: for any bounded nonempty open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin 2)`, `2 * Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal`. -/
theorem two_mul_diam_le_perimeter_of_isOpen {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    2 * Metric.diam Ω ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
    ⟨closure Ω, hΩ.closure, hΩ_bdd.isCompact_closure, hΩ_ne.closure⟩
  have hKi : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    hΩ_ne.mono (interior_maximal subset_closure hΩ_open)
  have hP : TauCeti.perimeter volume ⊤ (closure Ω) = TauCeti.perimeter volume ⊤ Ω :=
    perimeter_closure_eq_of_isOpen hΩ hΩ_open
  have h := K.two_mul_diam_le_perimeter hKi
  change 2 * Metric.diam (closure Ω) ≤ (TauCeti.perimeter volume ⊤ (closure Ω)).toReal at h
  simpa only [Metric.diam_closure, hP] using h

/-- **Planar open-convex minimal-width--perimeter bound**: for any bounded nonempty open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin 2)`, `π * K.minimalWidth ≤ (TauCeti.perimeter volume ⊤ Ω).toReal` where
`K` is the closure convex body `closure Ω`. -/
theorem pi_mul_minimalWidth_closure_le_perimeter_of_isOpen {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ⟨closure Ω, hΩ.closure, hΩ_bdd.isCompact_closure, hΩ_ne.closure⟩
    Real.pi * K.minimalWidth ≤ (TauCeti.perimeter volume ⊤ Ω).toReal := by
  intro K
  have hP : TauCeti.perimeter volume ⊤ (closure Ω) = TauCeti.perimeter volume ⊤ Ω :=
    perimeter_closure_eq_of_isOpen hΩ hΩ_open
  have h := K.pi_mul_minimalWidth_le_perimeter
  change Real.pi * K.minimalWidth ≤ (TauCeti.perimeter volume ⊤ (closure Ω)).toReal at h
  rwa [hP] at h

private lemma exists_unit_attaining_minimalWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ K.innerWidth u = K.minimalWidth := by
  have hS_ne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).Nonempty :=
    ⟨EuclideanSpace.single 1 1, by simp [PiLp.norm_single]⟩
  obtain ⟨u, hu_mem, hu_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 2)) 1).exists_isMinOn hS_ne
      K.continuous_innerWidth.continuousOn
  have hmin_eq : K.innerWidth u =
      sInf (K.innerWidth '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    le_antisymm (le_csInf (hS_ne.image _) fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hu_min hv)
      (csInf_le ((isCompact_sphere 0 1).image K.continuous_innerWidth).bddBelow ⟨u, hu_mem, rfl⟩)
  have hmw : K.minimalWidth =
      sInf (K.innerWidth '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [K.minimalWidth_eq_sInf_innerSupportFun]
    congr 1
    ext y
    simp [K.innerWidth_def]
  exact ⟨u, mem_sphere_zero_iff_norm.mp hu_mem, hmin_eq.trans hmw.symm⟩

private noncomputable def planarAlignRotation (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 ![u 1 * x 0 - u 0 * x 1, u 0 * x 0 + u 1 * x 1]
  invFun y := WithLp.toLp 2 ![u 1 * y 0 + u 0 * y 1, -u 0 * y 0 + u 1 * y 1]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv x := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ConvexBody.norm_sq_finTwo_eq, hu, one_pow]
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination (x 0) * hsq
    · linear_combination (x 1) * hsq
  right_inv y := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ConvexBody.norm_sq_finTwo_eq, hu, one_pow]
    ext i
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    · linear_combination (y 0) * hsq
    · linear_combination (y 1) * hsq
  norm_map' x := by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ConvexBody.norm_sq_finTwo_eq, hu, one_pow]
    have hnorm :
        ‖WithLp.toLp 2 ![u 1 * x 0 - u 0 * x 1, u 0 * x 0 + u 1 * x 1]‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [ConvexBody.norm_sq_finTwo_eq, ConvexBody.norm_sq_finTwo_eq]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (x 0 ^ 2 + x 1 ^ 2) * hsq
    dsimp
    nlinarith [norm_nonneg (WithLp.toLp 2 ![u 1 * x 0 - u 0 * x 1, u 0 * x 0 + u 1 * x 1]),
      norm_nonneg x]

private lemma det_planarAlignRotation (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    LinearMap.det (planarAlignRotation u hu).toLinearMap = 1 := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← ConvexBody.norm_sq_finTwo_eq, hu, one_pow]
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix b b (planarAlignRotation u hu).toLinearMap 0 0 = u 1 := by
    simp [b, LinearMap.toMatrix_apply, planarAlignRotation]
  have h01 : LinearMap.toMatrix b b (planarAlignRotation u hu).toLinearMap 0 1 = -u 0 := by
    simp [b, LinearMap.toMatrix_apply, planarAlignRotation]
  have h10 : LinearMap.toMatrix b b (planarAlignRotation u hu).toLinearMap 1 0 = u 0 := by
    simp [b, LinearMap.toMatrix_apply, planarAlignRotation]
  have h11 : LinearMap.toMatrix b b (planarAlignRotation u hu).toLinearMap 1 1 = u 1 := by
    simp [b, LinearMap.toMatrix_apply, planarAlignRotation]
  rw [h00, h01, h10, h11]
  nlinarith

/-- **Orientation-preserving rigid boxing in `ℝ²`**: every bounded nonempty open convex set
`Ω ⊆ EuclideanSpace ℝ (Fin 2)` can be mapped by an orientation-preserving affine isometry
`x ↦ R x + c` (`LinearMap.det R.toLinearMap = 1`) into the centered coordinate box
`[-diam(Ω)/2, diam(Ω)/2] × [-w_K/2, w_K/2] ⊆ [-P(Ω)/4, P(Ω)/4] × [-w_K/2, w_K/2]`, where `w_K`
is the minimal width of the closure convex body `K = closure Ω`. -/
theorem exists_affineIsometry_boxing_perimeter_minimalWidth
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) :
    let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
      ⟨closure Ω, hΩ.closure, hΩ_bdd.isCompact_closure, hΩ_ne.closure⟩
    ∃ (R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      (c : EuclideanSpace ℝ (Fin 2)),
      LinearMap.det R.toLinearMap = 1 ∧
      ∀ y ∈ (fun x ↦ R x + c) '' Ω,
        |y 0| ≤ Metric.diam Ω / 2 ∧
        |y 0| ≤ (TauCeti.perimeter volume ⊤ Ω).toReal / 4 ∧
        |y 1| ≤ K.minimalWidth / 2 := by
  intro K
  obtain ⟨u, hu_norm, hu_min⟩ := exists_unit_attaining_minimalWidth K
  let R : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    planarAlignRotation u hu_norm
  have hdet : LinearMap.det R.toLinearMap = 1 := det_planarAlignRotation u hu_norm
  have hK_ne : (R '' (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := K.nonempty.image R
  have hK_cpt : IsCompact (R '' (K : Set (EuclideanSpace ℝ (Fin 2)))) :=
    K.isCompact.image R.continuous
  let p₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
  have hp₀_cont : Continuous p₀ := (EuclideanSpace.proj (0 : Fin 2)).continuous
  obtain ⟨zmin, hzmin_mem, hzmin_le⟩ :=
    hK_cpt.exists_isMinOn hK_ne hp₀_cont.continuousOn
  obtain ⟨zmax, hzmax_mem, hzmax_ge⟩ :=
    hK_cpt.exists_isMaxOn hK_ne hp₀_cont.continuousOn
  let a₀ : ℝ := zmin 0
  let b₀ : ℝ := zmax 0
  have hba_diam : b₀ - a₀ ≤ Metric.diam Ω := by
    obtain ⟨xmin, hxmin, rfl⟩ := hzmin_mem
    obtain ⟨xmax, hxmax, rfl⟩ := hzmax_mem
    have hdiff : (R xmax) 0 - (R xmin) 0 ≤ dist (R xmax) (R xmin) := by
      have h1 : |(R xmax - R xmin) 0| ≤ ‖R xmax - R xmin‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (R xmax - R xmin) 0
      exact (le_abs_self _).trans (h1.trans_eq (dist_eq_norm _ _).symm)
    have hdist_eq : dist (R xmax) (R xmin) = dist xmax xmin := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub, R.norm_map]
    have hle_K : dist xmax xmin ≤ Metric.diam (closure Ω) :=
      Metric.dist_le_diam_of_mem K.isBounded hxmax hxmin
    have hdiam_eq : Metric.diam (closure Ω) = Metric.diam Ω := by
      simp only [Metric.diam_closure]
    linarith
  have hper_diam : Metric.diam Ω / 2 ≤ (TauCeti.perimeter volume ⊤ Ω).toReal / 4 := by
    linarith [two_mul_diam_le_perimeter_of_isOpen hΩ hΩ_open hΩ_ne hΩ_bdd]
  let a₁ : ℝ := -K.innerSupportFun (-u)
  let b₁ : ℝ := K.innerSupportFun u
  have hba_width : b₁ - a₁ = K.minimalWidth := by
    rw [← hu_min, K.innerWidth_def]
    dsimp [a₁, b₁]
    ring
  let c : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![-(a₀ + b₀) / 2, -(a₁ + b₁) / 2]
  refine ⟨R, c, hdet, ?_⟩
  rintro _ ⟨x, hxΩ, rfl⟩
  have hxK : x ∈ K := subset_closure hxΩ
  have hRx_mem : R x ∈ R '' (K : Set (EuclideanSpace ℝ (Fin 2))) := ⟨x, hxK, rfl⟩
  have h0_lo : a₀ ≤ (R x) 0 := hzmin_le hRx_mem
  have h0_hi : (R x) 0 ≤ b₀ := hzmax_ge hRx_mem
  have h0_abs : |(R x + c) 0| ≤ (b₀ - a₀) / 2 := by
    have hc0 : c 0 = -(a₀ + b₀) / 2 := rfl
    rw [PiLp.add_apply, hc0, abs_le]
    constructor <;> linarith
  have h1_val : (R x) 1 = ⟪x, u⟫ := by
    change u 0 * x 0 + u 1 * x 1 = ⟪x, u⟫
    rw [ConvexBody.inner_finTwo_eq]
    ring
  have h1_lo : a₁ ≤ (R x) 1 := by
    have hneg := K.inner_le_innerSupportFun (-u) hxK
    rw [inner_neg_right] at hneg
    dsimp [a₁]
    linarith
  have h1_hi : (R x) 1 ≤ b₁ := by
    rw [h1_val]
    exact K.inner_le_innerSupportFun u hxK
  have h1_abs : |(R x + c) 1| ≤ K.minimalWidth / 2 := by
    have hc1 : c 1 = -(a₁ + b₁) / 2 := rfl
    rw [PiLp.add_apply, hc1, abs_le]
    constructor <;> linarith
  exact ⟨h0_abs.trans (by linarith), h0_abs.trans (by linarith), h1_abs⟩

end PlanarOpenAndBoxing

end ConvexBoundary

end
