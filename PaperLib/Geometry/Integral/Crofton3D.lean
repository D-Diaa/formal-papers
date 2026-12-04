module

public import PaperLib.Geometry.Convex.Quermassintegral
public import PaperLib.Geometry.Convex.Tomography.CauchySurfaceArea
public import PaperLib.Geometry.Integral.KinematicMeasure3D

import PaperLib.Geometry.Sphere.Girard
import PaperLib.Geometry.Sphere.VoronoiComparison
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Three-Dimensional Surface Area, Mean Curvature Integral, and Crofton Formulas

Working on three-dimensional convex bodies `K : ConvexBody E3` (`E3 = EuclideanSpace ℝ (Fin 3)`),
this module defines three-dimensional surface area `ConvexBody.surfaceArea3D` (`3 * W_1(K)`) and
total mean curvature integral `ConvexBody.meanCurvatureIntegral3D` (`3 * W_2(K)`), bridges them to
Cauchy projection area, De Giorgi perimeter, and mean radius, and proves the classical
three-dimensional line-hitting, chord-length, plane-hitting, and plane-area Crofton formulas.

## Main declarations

- `ConvexBody.surfaceArea3D`, `ConvexBody.meanCurvatureIntegral3D`: three-dimensional surface area
  and total mean curvature integral of a convex body in `E3`.
- `ConvexBody.meanCurvatureIntegral3D_eq_four_pi_mul_meanRadius`,
  `ConvexBody.surfaceArea3D_eq_inv_pi_mul_integral_projArea`,
  `ConvexBody.surfaceArea3D_eq_perimeter_toReal`: bridges to mean radius, Cauchy directional
  projection areas, and perimeter.
- `ConvexBody.crofton_line_hit`, `ConvexBody.crofton_line_length`,
  `ConvexBody.crofton_plane_hit`, `ConvexBody.crofton_plane_area`: three-dimensional Crofton
  formulas for unoriented lines and planes.
- `ConvexBody.surfaceArea3D_closedBall`, `ConvexBody.meanCurvatureIntegral3D_closedBall`,
  `ConvexBody.crofton_line_hit_closedBall`, `ConvexBody.crofton_plane_hit_closedBall`: exact
  evaluations on closed balls.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace Topology

namespace ConvexBody

open IntegralGeometry PaperLib.ConvexBody

private lemma unitBallVolume_three :
    EuclideanSpace.unitBallVolume 3 = 4 / 3 * Real.pi := by
  rw [EuclideanSpace.unitBallVolume_def, Nat.cast_ofNat]
  have hG1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
    Real.Gamma_add_one (by norm_num)
  have hG2 : Real.Gamma ((3 : ℝ) / 2) = (1 / 2 : ℝ) * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hp : Real.pi ^ ((3 : ℝ) / 2) = Real.pi * √Real.pi := by
    rw [show (3 : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hG1, hG2, hp]
  field_simp
  ring

private lemma volume_real_unitBall_finTwo :
    volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) = Real.pi := by
  rw [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal Real.pi_pos.le]

private lemma sphereHomeomorph_eq_sphereEquiv (U : E3 ≃ₗᵢ[ℝ] E3) :
    (U.sphereHomeomorph 1 : S2 → S2) = U.sphereEquiv 1 :=
  funext fun x ↦ Subtype.ext (by simp)

section SurfaceAndCurvature

/-- Surface area `S(K) = 3 * W_1(K) = 3 * quermassintegral 2 K` of a convex body
`K : ConvexBody E3` in `ℝ³`. -/
def surfaceArea3D (K : ConvexBody E3) : ℝ :=
  3 * quermassintegral 2 (by decide) K

/-- Definitional unfolding of `ConvexBody.surfaceArea3D`. -/
theorem surfaceArea3D_def (K : ConvexBody E3) :
    K.surfaceArea3D = 3 * quermassintegral 2 (by decide) K := by
  unfold surfaceArea3D; rfl

/-- Total mean curvature integral `M(K) = 3 * W_2(K) = 3 * quermassintegral 1 K` of a convex body
`K : ConvexBody E3` in `ℝ³`. -/
def meanCurvatureIntegral3D (K : ConvexBody E3) : ℝ :=
  3 * quermassintegral 1 (by decide) K

/-- Definitional unfolding of `ConvexBody.meanCurvatureIntegral3D`. -/
theorem meanCurvatureIntegral3D_def (K : ConvexBody E3) :
    K.meanCurvatureIntegral3D = 3 * quermassintegral 1 (by decide) K := by
  unfold meanCurvatureIntegral3D; rfl

/-- Nonnegativity of `surfaceArea3D`. -/
theorem surfaceArea3D_nonneg (K : ConvexBody E3) : 0 ≤ K.surfaceArea3D := by
  rw [surfaceArea3D_def]
  exact mul_nonneg (by norm_num) (quermassintegral_nonneg (by decide) K)

/-- Inclusion monotonicity of `surfaceArea3D`. -/
theorem surfaceArea3D_mono {K L : ConvexBody E3} (hKL : K ≤ L) :
    K.surfaceArea3D ≤ L.surfaceArea3D := by
  rw [surfaceArea3D_def, surfaceArea3D_def]
  exact mul_le_mul_of_nonneg_left (quermassintegral_mono (by decide) hKL) (by norm_num)

/-- Degree-2 homogeneity of `surfaceArea3D` under nonnegative scaling. -/
theorem surfaceArea3D_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E3) :
    (c • K).surfaceArea3D = c ^ 2 * K.surfaceArea3D := by
  rw [surfaceArea3D_def, quermassintegral_smul_of_nonneg (by decide) (by decide) hc K,
    surfaceArea3D_def]
  ring

/-- Translation invariance of `surfaceArea3D`. -/
theorem surfaceArea3D_translate (z : E3) (K : ConvexBody E3) :
    (singleton z + K).surfaceArea3D = K.surfaceArea3D := by
  rw [surfaceArea3D_def, quermassintegral_translate (by decide) z K, surfaceArea3D_def]

/-- Orthogonal invariance of `surfaceArea3D`. -/
theorem surfaceArea3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (K : ConvexBody E3) :
    (mapCLM U.toContinuousLinearMap K).surfaceArea3D = K.surfaceArea3D := by
  rw [surfaceArea3D_def, quermassintegral_map_linearIsometryEquiv (by decide) U K,
    surfaceArea3D_def]

@[simp]
theorem surfaceArea3D_singleton (x : E3) : (singleton x).surfaceArea3D = 0 := by
  rw [surfaceArea3D_def, quermassintegral_singleton (by decide) (by decide) x, mul_zero]

/-- Nonnegativity of `meanCurvatureIntegral3D`. -/
theorem meanCurvatureIntegral3D_nonneg (K : ConvexBody E3) : 0 ≤ K.meanCurvatureIntegral3D := by
  rw [meanCurvatureIntegral3D_def]
  exact mul_nonneg (by norm_num) (quermassintegral_nonneg (by decide) K)

/-- Inclusion monotonicity of `meanCurvatureIntegral3D`. -/
theorem meanCurvatureIntegral3D_mono {K L : ConvexBody E3} (hKL : K ≤ L) :
    K.meanCurvatureIntegral3D ≤ L.meanCurvatureIntegral3D := by
  rw [meanCurvatureIntegral3D_def, meanCurvatureIntegral3D_def]
  exact mul_le_mul_of_nonneg_left (quermassintegral_mono (by decide) hKL) (by norm_num)

/-- Degree-1 homogeneity of `meanCurvatureIntegral3D` under nonnegative scaling. -/
theorem meanCurvatureIntegral3D_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E3) :
    (c • K).meanCurvatureIntegral3D = c * K.meanCurvatureIntegral3D := by
  rw [meanCurvatureIntegral3D_def, quermassintegral_smul_of_nonneg (by decide) (by decide) hc K,
    pow_one, meanCurvatureIntegral3D_def]
  ring

/-- Translation invariance of `meanCurvatureIntegral3D`. -/
theorem meanCurvatureIntegral3D_translate (z : E3) (K : ConvexBody E3) :
    (singleton z + K).meanCurvatureIntegral3D = K.meanCurvatureIntegral3D := by
  rw [meanCurvatureIntegral3D_def, quermassintegral_translate (by decide) z K,
    meanCurvatureIntegral3D_def]

/-- Orthogonal invariance of `meanCurvatureIntegral3D`. -/
theorem meanCurvatureIntegral3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (K : ConvexBody E3) :
    (mapCLM U.toContinuousLinearMap K).meanCurvatureIntegral3D = K.meanCurvatureIntegral3D := by
  rw [meanCurvatureIntegral3D_def, quermassintegral_map_linearIsometryEquiv (by decide) U K,
    meanCurvatureIntegral3D_def]

@[simp]
theorem meanCurvatureIntegral3D_singleton (x : E3) :
    (singleton x).meanCurvatureIntegral3D = 0 := by
  rw [meanCurvatureIntegral3D_def, quermassintegral_singleton (by decide) (by decide) x, mul_zero]

private lemma singleton_add_closedBall_zero (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    singleton x + ConvexBody.closedBall (0 : E3) _ hr = ConvexBody.closedBall x _ hr := by
  apply SetLike.ext'
  rw [ConvexBody.coe_add, ConvexBody.coe_singleton, ConvexBody.closedBall_def,
    ConvexBody.closedBall_def]
  change ({x} : Set E3) + Metric.closedBall (0 : E3) r = Metric.closedBall x r
  rw [Set.singleton_add]
  ext y
  simp [dist_eq_norm, sub_eq_neg_add, add_comm]

/-- Surface area of a closed ball of radius `r ≥ 0` in `ℝ³` equals `4 * π * r ^ 2`. -/
theorem surfaceArea3D_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall x _ hr).surfaceArea3D = 4 * Real.pi * r ^ 2 := by
  rw [← singleton_add_closedBall_zero x hr, surfaceArea3D_translate, surfaceArea3D_def,
    quermassintegral_closedBall (by decide) hr, unitBallVolume_three]
  ring

/-- Total mean curvature integral of a closed ball of radius `r ≥ 0` in `ℝ³` equals `4 * π * r`. -/
theorem meanCurvatureIntegral3D_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    (ConvexBody.closedBall x _ hr).meanCurvatureIntegral3D = 4 * Real.pi * r := by
  rw [← singleton_add_closedBall_zero x hr, meanCurvatureIntegral3D_translate,
    meanCurvatureIntegral3D_def, quermassintegral_closedBall (by decide) hr, unitBallVolume_three]
  ring

/-- Identification `K.meanCurvatureIntegral3D = 4 * π * K.meanRadius`. -/
theorem meanCurvatureIntegral3D_eq_four_pi_mul_meanRadius (K : ConvexBody E3) :
    K.meanCurvatureIntegral3D = 4 * Real.pi * K.meanRadius := by
  rw [meanCurvatureIntegral3D_def, quermassintegral_one_eq_mul_meanRadius (by decide) K,
    unitBallVolume_three]
  ring

/-- Cauchy's projection-average representation of `surfaceArea3D`:
`S(K) = (1 / π) * ∫ u : S2, K.projArea u ∂σ`. -/
theorem surfaceArea3D_eq_inv_pi_mul_integral_projArea (K : ConvexBody E3) :
    K.surfaceArea3D =
      (1 / Real.pi) * ∫ u : S2, K.projArea (u : E3) ∂(volume : Measure E3).toSphere := by
  have hfin_orth (u : S2) : finrank ℝ (ℝ ∙ (u : E3))ᗮ = 2 := by
    have h := finrank_direction_planeSubspace3D u 0
    rwa [direction_planeSubspace3D] at h
  let orthProj : S2 → projectionGrassmannian E3 2 := fun u ↦
    ⟨(ℝ ∙ (u : E3))ᗮ.starProjection,
      starProjection_mem_projectionGrassmannian_iff.mpr (hfin_orth u)⟩
  have horthProj_apply : ∀ (u : S2) (x : E3),
      (orthProj u).1 x = x - ⟪(u : E3), x⟫_ℝ • (u : E3) := fun u x ↦ by
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hmem : x - ⟪(u : E3), x⟫_ℝ • (u : E3) ∈ (ℝ ∙ (u : E3))ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        real_inner_comm]
      ring
    exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem fun y hy ↦ by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hy
      rw [sub_sub_cancel, real_inner_smul_left, hy, mul_zero]
  have hcont_orthProj : Continuous orthProj := by
    refine Continuous.subtype_mk ?_ _
    have heq : (fun u : S2 ↦ (orthProj u).1) = fun u : S2 ↦
        ContinuousLinearMap.id ℝ E3 -
          ContinuousLinearMap.smulRight (innerSL ℝ (u : E3)) (u : E3) := by
      funext u; ext x; simp [horthProj_apply]
    rw [heq]
    have hbil : Continuous (fun p : StrongDual ℝ E3 × E3 ↦
        ContinuousLinearMap.smulRight p.1 p.2) :=
      (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E3) (F := E3)).continuous
    exact continuous_const.sub
      (hbil.comp (((innerSL ℝ).continuous.comp continuous_subtype_val).prodMk
        continuous_subtype_val))
  set σ₀ := TauCeti.Probability.uniformSphereMeasure E3
  have hmap_eq : σ₀.map orthProj = grassmannianMeasure 3 2 (by decide) := by
    have : IsProbabilityMeasure (σ₀.map orthProj) :=
      (Measure.isProbabilityMeasure_map_iff hcont_orthProj.measurable.aemeasurable).mpr
        inferInstance
    refine eq_grassmannianMeasure_of_orthInvariant 3 2 (by decide) (σ₀.map orthProj) fun Q ↦ ?_
    set U := orthToLinearIsometryEquiv Q
    let fU : S2 → S2 := Subtype.map U fun x hx ↦ by simpa using hx
    have hfU_meas : Measurable fU := U.continuous.measurable.subtype_map _
    have hcomm : orthConjProj Q ∘ orthProj = orthProj ∘ fU := by
      funext u; apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
      rw [Function.comp_apply, Function.comp_apply, orthConjProj_apply]
      change U ((orthProj u).1 (U.symm x)) = (orthProj (fU u)).1 x
      rw [horthProj_apply, horthProj_apply, map_sub, map_smul, U.apply_symm_apply]
      change x - ⟪(u : E3), U.symm x⟫_ℝ • U (u : E3) = x - ⟪U (u : E3), x⟫_ℝ • U (u : E3)
      rw [U.inner_map_eq_flip]
    rw [Measure.map_map (continuous_orthConjProj_right Q).measurable hcont_orthProj.measurable,
      hcomm, ← Measure.map_map hcont_orthProj.measurable hfU_meas]
    congr 1; exact U.map_uniformSphereMeasure
  have hproj_eq : ∀ u : S2, projVolumeReal 2 (orthProj u).1 K = K.projArea (u : E3) := fun u ↦ by
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hfin : finrank ℝ (ℝ ∙ (u : E3))ᗮ = 2 := hfin_orth u
    let ι : (ℝ ∙ (u : E3))ᗮ → E3 := Subtype.val
    have himg : ((orthProj u).1 '' (K : Set E3)) =
        ι '' (ι ⁻¹' ((ℝ ∙ (u : E3))ᗮ.starProjection '' (K : Set E3))) := by
      ext y; simp only [Set.mem_image, Set.mem_preimage, ι]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨⟨y, hxy ▸ Submodule.starProjection_apply_mem _ x⟩,
          ⟨x, hx, hxy⟩, rfl⟩,
        fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ ↦ ⟨x, hx, hxz.trans hzy⟩⟩
    rw [projVolumeReal_def, K.projArea_def, hu, one_mul]
    conv_lhs => rw [himg]
    rw [isometry_subtype_coe.euclideanHausdorffMeasure_image, ← hfin,
      InnerProductSpace.euclideanHausdorffMeasure_eq_volume, measureReal_def]
  rw [surfaceArea3D_def, quermassintegral_def, unitBallVolume_three,
    EuclideanSpace.unitBallVolume_two, ← hmap_eq,
    integral_map hcont_orthProj.measurable.aemeasurable
      (measurable_projVolumeReal K).aestronglyMeasurable]
  simp_rw [hproj_eq]
  rw [show σ₀ = ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure E3).toSphere by
    dsimp only [σ₀]
    rw [TauCeti.Probability.uniformSphereMeasure_def,
      InnerProductGeometry.toSphere_volume_univ_fin3, ← ENNReal.ofReal_inv_of_pos (by positivity)]]
  rw [integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))]
  field_simp [Real.pi_ne_zero]

/-- For any convex body `K : ConvexBody E3` with nonempty interior, `K.surfaceArea3D` equals
the perimeter `(TauCeti.perimeter volume ⊤ (K : Set E3)).toReal`. -/
theorem surfaceArea3D_eq_perimeter_toReal (K : ConvexBody E3)
    (hK : (interior (K : Set E3)).Nonempty) :
    K.surfaceArea3D = (TauCeti.perimeter volume ⊤ (K : Set E3)).toReal := by
  have hsub : finrank ℝ E3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
  rw [cauchySurfaceAreaFormula K hK, hsub,
    volume_real_unitBall_finTwo, surfaceArea3D_eq_inv_pi_mul_integral_projArea, one_div]

end SurfaceAndCurvature

section CroftonFormulas

/-- **3D Crofton line-hitting formula**: the unoriented line kinematic integral of the hit
indicator of a convex body `K : ConvexBody E3` equals `(π / 2) * S(K)`. -/
theorem crofton_line_hit (K : ConvexBody E3) :
    IntegralGeometry.lineIntegral3D
        (Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1) =
      (Real.pi / 2) * K.surfaceArea3D := by
  rw [lineIntegral3D_def, surfaceArea3D_eq_inv_pi_mul_integral_projArea]
  have hinner (u : S2) :
      ∫ y : (ℝ ∙ (u : E3))ᗮ,
          (Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1)
            (lineSubspace3D u (y : E3)) =
        K.projArea (u : E3) := by
    let S_u : Set (ℝ ∙ (u : E3))ᗮ :=
      Subtype.val ⁻¹' ((ℝ ∙ (u : E3))ᗮ.starProjection '' (K : Set E3))
    have hset : {y : (ℝ ∙ (u : E3))ᗮ | ((lineSubspace3D u (y : E3) : Set E3) ∩ K).Nonempty} =
        S_u := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe,
        mem_lineSubspace3D_iff, S_u, Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨x, ⟨t, rfl⟩, hxK⟩
        refine ⟨(y : E3) + t • (u : E3), hxK, ?_⟩
        rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
          Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
      · rintro ⟨x, hxK, hxy⟩
        have hsub := (ℝ ∙ (u : E3))ᗮ.sub_starProjection_mem_orthogonal x
        rw [hxy, Submodule.orthogonal_orthogonal] at hsub
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hsub
        exact ⟨x, ⟨t, by rw [ht]; abel⟩, hxK⟩
    have hfun : (fun y : (ℝ ∙ (u : E3))ᗮ ↦
        (Set.indicator {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} 1)
          (lineSubspace3D u (y : E3))) = S_u.indicator (fun _ ↦ (1 : ℝ)) := by
      funext y
      by_cases hy : y ∈ S_u
      · have hy' : lineSubspace3D u (y : E3) ∈
            {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} := by
          change y ∈ {y : (ℝ ∙ (u : E3))ᗮ | ((lineSubspace3D u (y : E3) : Set E3) ∩ K).Nonempty}
          rwa [hset]
        rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy]; rfl
      · have hy' : lineSubspace3D u (y : E3) ∉
            {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ K).Nonempty} := by
          change y ∉ {y : (ℝ ∙ (u : E3))ᗮ | ((lineSubspace3D u (y : E3) : Set E3) ∩ K).Nonempty}
          rwa [hset]
        rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]
    have hcomp : IsCompact S_u := by
      have heq : S_u = (fun x : E3 ↦ (⟨(ℝ ∙ (u : E3))ᗮ.starProjection x,
          Submodule.starProjection_apply_mem _ x⟩ : (ℝ ∙ (u : E3))ᗮ)) '' (K : Set E3) := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
          fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
      rw [heq]
      exact K.isCompact.image ((ℝ ∙ (u : E3))ᗮ.starProjection.continuous.subtype_mk _)
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    rw [hfun, integral_indicator hcomp.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      K.projArea_def, hu, one_mul]
  simp_rw [hinner]
  field_simp [Real.pi_ne_zero]

/-- **3D Crofton line-length formula**: the unoriented line kinematic integral of the
`1`-dimensional chord length `μHE[1] (G ∩ K)` equals `2 * π * Vol(K)`. -/
theorem crofton_line_length (K : ConvexBody E3) :
    IntegralGeometry.lineIntegral3D
        (fun G ↦ (μHE[1] ((G : Set E3) ∩ K)).toReal) =
      2 * Real.pi * volume.real (K : Set E3) := by
  rw [lineIntegral3D_def]
  have hinner (u : S2) :
      ∫ y : (ℝ ∙ (u : E3))ᗮ, (μHE[1] ((lineSubspace3D u (y : E3) : Set E3) ∩ K)).toReal =
        volume.real (K : Set E3) := by
    have hu : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hsec (y : (ℝ ∙ (u : E3))ᗮ) :
        μHE[1] ((lineSubspace3D u (y : E3) : Set E3) ∩ K) =
          volume {t : ℝ | (y : E3) + t • (u : E3) ∈ (K : Set E3)} := by
      let φ : ℝ → E3 := fun t ↦ (y : E3) + t • (u : E3)
      have hiso : Isometry φ := Isometry.of_dist_eq fun s t ↦ by
        rw [dist_eq_norm, show φ s - φ t = (s - t) • (u : E3) by dsimp [φ]; rw [sub_smul]; abel,
          norm_smul, hu, mul_one, Real.norm_eq_abs, Real.dist_eq]
      have himg : (lineSubspace3D u (y : E3) : Set E3) ∩ K =
          φ '' {t : ℝ | (y : E3) + t • (u : E3) ∈ (K : Set E3)} := by
        ext x
        simp only [Set.mem_inter_iff, SetLike.mem_coe, mem_lineSubspace3D_iff, Set.mem_image,
          Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨t, ht⟩, hx⟩ ↦ ⟨t, ht ▸ hx, ht.symm⟩,
          fun ⟨t, ht, htx⟩ ↦ ⟨⟨t, htx.symm⟩, htx ▸ ht⟩⟩
      rw [himg, hiso.euclideanHausdorffMeasure_image, Measure.euclideanHausdorffMeasure_one,
        hausdorffMeasure_real]
    simp_rw [hsec]
    have hae := TauCeti.aemeasurable_volume_lineSection (u : E3) hu
      K.isClosed.measurableSet.nullMeasurableSet
    have hlt : ∀ᵐ y : (ℝ ∙ (u : E3))ᗮ ∂volume,
        volume {t : ℝ | (y : E3) + t • (u : E3) ∈ (K : Set E3)} < ∞ :=
      TauCeti.ae_volume_lineSection_lt_top (u : E3) hu
        K.isClosed.measurableSet.nullMeasurableSet K.isCompact.measure_lt_top.ne
    rw [integral_toReal hae hlt, ← TauCeti.volume_eq_lintegral_volume_lineSection (u : E3) hu
      K.isClosed.measurableSet.nullMeasurableSet, measureReal_def]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, Measure.real,
    InnerProductGeometry.toSphere_volume_univ_fin3_toReal]
  ring

/-- **3D Crofton plane-hitting formula**: the unoriented plane kinematic integral of the hit
indicator of a convex body `K : ConvexBody E3` equals `M(K) = 4 * π * K.meanRadius`. -/
theorem crofton_plane_hit (K : ConvexBody E3) :
    IntegralGeometry.planeIntegral3D
        (Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ K).Nonempty} 1) =
      K.meanCurvatureIntegral3D := by
  rw [planeIntegral3D_def, meanCurvatureIntegral3D_eq_four_pi_mul_meanRadius]
  have hinner (v : S2) :
      ∫ t : ℝ, (Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ K).Nonempty} 1)
          (planeSubspace3D v t) =
        K.innerSupportFun (v : E3) + K.innerSupportFun (-(v : E3)) := by
    let a : ℝ := -K.innerSupportFun (-(v : E3))
    let b : ℝ := K.innerSupportFun (v : E3)
    have hab : a ≤ b := by
      obtain ⟨x, hx⟩ := K.nonempty
      have h1 := K.inner_le_innerSupportFun (v : E3) hx
      have h2 := K.inner_le_innerSupportFun (-(v : E3)) hx
      rw [inner_neg_right] at h2
      linarith
    have hset : {t : ℝ | ((planeSubspace3D v t : Set E3) ∩ K).Nonempty} = Set.Icc a b := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, SetLike.mem_coe,
        mem_planeSubspace3D_iff, Set.mem_Icc]
      constructor
      · rintro ⟨x, hvx, hxK⟩
        have h1 := K.inner_le_innerSupportFun (v : E3) hxK
        have h2 := K.inner_le_innerSupportFun (-(v : E3)) hxK
        rw [inner_neg_right, real_inner_comm] at h2
        rw [real_inner_comm] at h1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨ha_le, hb_le⟩
        have hcont : Continuous (fun x : E3 ↦ ⟪(v : E3), x⟫_ℝ) :=
          continuous_const.inner continuous_id
        obtain ⟨xMax, hxMax, hmax_eq⟩ := K.isCompact.exists_isMaxOn K.nonempty hcont.continuousOn
        obtain ⟨xMin, hxMin, hmin_eq⟩ := K.isCompact.exists_isMinOn K.nonempty hcont.continuousOn
        have hb_eq : ⟪(v : E3), xMax⟫_ℝ = b := by
          apply le_antisymm (by rw [real_inner_comm]; exact K.inner_le_innerSupportFun _ hxMax)
          dsimp only [b]
          rw [innerSupportFun_def]
          refine csSup_le (K.nonempty.image _) ?_
          rintro _ ⟨x, hx, rfl⟩
          change ⟪x, (v : E3)⟫_ℝ ≤ ⟪(v : E3), xMax⟫_ℝ
          rw [real_inner_comm]
          exact hmax_eq hx
        have ha_eq : ⟪(v : E3), xMin⟫_ℝ = a := by
          apply le_antisymm ?_ (by
            have h2 := K.inner_le_innerSupportFun (-(v : E3)) hxMin
            rw [inner_neg_right, real_inner_comm] at h2
            linarith)
          have hneg : K.innerSupportFun (-(v : E3)) ≤ -⟪(v : E3), xMin⟫_ℝ := by
            rw [innerSupportFun_def]
            refine csSup_le (K.nonempty.image _) ?_
            rintro _ ⟨x, hx, rfl⟩
            change ⟪x, -(v : E3)⟫_ℝ ≤ -⟪(v : E3), xMin⟫_ℝ
            rw [inner_neg_right, real_inner_comm]
            exact neg_le_neg (hmin_eq hx)
          linarith
        rcases eq_or_lt_of_le hab with h_eq | h_lt
        · exact ⟨xMin, by linarith, hxMin⟩
        · set s : ℝ := (t - a) / (b - a)
          have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr ha_le) (sub_pos.mpr h_lt).le
          have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr h_lt)).mpr (sub_le_sub_right hb_le a)
          refine ⟨(1 - s) • xMin + s • xMax, ?_,
            K.convex hxMin hxMax (sub_nonneg.mpr hs1) hs0 (by ring)⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right, ha_eq, hb_eq]
          have hba_ne : b - a ≠ 0 := (sub_pos.mpr h_lt).ne'
          dsimp only [s]
          field_simp [hba_ne]
          ring
    have hfun : (fun t : ℝ ↦
        (Set.indicator {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ K).Nonempty} 1)
          (planeSubspace3D v t)) = (Set.Icc a b).indicator (fun _ ↦ (1 : ℝ)) := by
      funext t
      by_cases ht : t ∈ Set.Icc a b
      · have ht' : planeSubspace3D v t ∈
            {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ K).Nonempty} := by
          change t ∈ {t : ℝ | ((planeSubspace3D v t : Set E3) ∩ K).Nonempty}
          rwa [hset]
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]; rfl
      · have ht' : planeSubspace3D v t ∉
            {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ K).Nonempty} := by
          change t ∉ {t : ℝ | ((planeSubspace3D v t : Set E3) ∩ K).Nonempty}
          rwa [hset]
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hfun, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    dsimp only [a, b]
    ring
  simp_rw [hinner]
  have hint_pos : Integrable (fun v : S2 ↦ K.innerSupportFun (v : E3))
      (volume : Measure E3).toSphere :=
    K.continuous_innerSupportFun_on_sphere.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun v : S2 ↦ K.innerSupportFun (-(v : E3)))
      (volume : Measure E3).toSphere :=
    (K.continuous_innerSupportFun.comp continuous_subtype_val.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hneg_eq : ∫ v : S2, K.innerSupportFun (-(v : E3)) ∂(volume : Measure E3).toSphere =
      ∫ v : S2, K.innerSupportFun (v : E3) ∂(volume : Measure E3).toSphere := by
    let U : E3 ≃ₗᵢ[ℝ] E3 := LinearIsometryEquiv.neg ℝ
    let eS : S2 ≃ᵐ S2 := (U.sphereHomeomorph 1).toMeasurableEquiv
    have heS_eq : (eS : S2 → S2) = U.sphereEquiv 1 := sphereHomeomorph_eq_sphereEquiv U
    have hS : MeasurePreserving eS (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
      heS_eq ▸ InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume U
    have hcomp := hS.integral_comp' (g := fun v : S2 ↦ K.innerSupportFun (v : E3))
    rw [← hcomp]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    dsimp only
    have hev : (eS v : E3) = -(v : E3) := by
      rw [congrFun heS_eq v, LinearIsometryEquiv.coe_sphereEquiv_apply]; rfl
    rw [hev]
  rw [integral_add hint_pos hint_neg, hneg_eq]
  have hσ₀ : TauCeti.Probability.uniformSphereMeasure E3 =
      ENNReal.ofReal (4 * Real.pi)⁻¹ • (volume : Measure E3).toSphere := by
    rw [TauCeti.Probability.uniformSphereMeasure_def,
      InnerProductGeometry.toSphere_volume_univ_fin3, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  have hm := K.meanRadius_def
  rw [hσ₀, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity))] at hm
  rw [hm]
  field_simp [Real.pi_ne_zero]
  ring

/-- **3D Crofton plane-area formula**: the unoriented plane kinematic integral of the
`2`-dimensional section area `μHE[2] (E ∩ K)` equals `2 * π * Vol(K)`. -/
theorem crofton_plane_area (K : ConvexBody E3) :
    IntegralGeometry.planeIntegral3D
        (fun E ↦ (μHE[2] ((E : Set E3) ∩ K)).toReal) =
      2 * Real.pi * volume.real (K : Set E3) := by
  rw [planeIntegral3D_def]
  have hinner (v : S2) :
      ∫ t : ℝ, (μHE[2] ((planeSubspace3D v t : Set E3) ∩ K)).toReal =
        volume.real (K : Set E3) := by
    have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
    have hsec (t : ℝ) :
        μHE[2] ((planeSubspace3D v t : Set E3) ∩ K) =
          volume {y : (ℝ ∙ (v : E3))ᗮ | (y : E3) + t • (v : E3) ∈ (K : Set E3)} := by
      have hplane : (planeSubspace3D v t : Set E3) = {x : E3 | ⟪x, (v : E3)⟫_ℝ = t} := by
        ext x; simp [SetLike.mem_coe, mem_planeSubspace3D_iff, real_inner_comm]
      have hfin : finrank ℝ E3 - 1 = 2 := by rw [finrank_euclideanSpace_fin]
      have hres := TauCeti.euclideanHausdorffMeasure_restrict_setOf_inner_eq hv t
      rw [hfin] at hres
      rw [hplane, Set.inter_comm, ← Measure.restrict_apply K.isClosed.measurableSet, hres,
        Measure.map_apply (TauCeti.isometry_smul_add_coe t).continuous.measurable
          K.isClosed.measurableSet]
      congr 1; ext y; simp [add_comm]
    simp_rw [hsec]
    have hm : Measurable
        (fun t : ℝ ↦ volume {y : (ℝ ∙ (v : E3))ᗮ | (y : E3) + t • (v : E3) ∈ (K : Set E3)}) :=
      TauCeti.measurable_volume_hyperplaneSection (v : E3) hv K.isClosed.measurableSet
    have hlt : ∀ᵐ t : ℝ ∂volume,
        volume {y : (ℝ ∙ (v : E3))ᗮ | (y : E3) + t • (v : E3) ∈ (K : Set E3)} < ∞ := by
      refine ae_of_all _ fun t ↦ ?_
      obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E3)
      have hsub : {y : (ℝ ∙ (v : E3))ᗮ | (y : E3) + t • (v : E3) ∈ (K : Set E3)} ⊆
          Metric.closedBall (0 : (ℝ ∙ (v : E3))ᗮ) (max R 0) := by
        intro y hy
        rw [mem_closedBall_zero_iff]
        have hnorm := mem_closedBall_zero_iff.mp (hR hy)
        have hpy : (ℝ ∙ (v : E3))ᗮ.starProjection ((y : E3) + t • (v : E3)) = (y : E3) := by
          rw [map_add, map_smul, Submodule.starProjection_eq_self_iff.mpr y.2,
            Submodule.starProjection_orthogonalComplement_singleton_eq_zero, smul_zero, add_zero]
        have hle : ‖y‖ ≤ ‖(y : E3) + t • (v : E3)‖ := by
          calc ‖y‖ = ‖(y : E3)‖ := rfl
            _ = ‖(ℝ ∙ (v : E3))ᗮ.starProjection ((y : E3) + t • (v : E3))‖ := by rw [hpy]
            _ ≤ ‖(y : E3) + t • (v : E3)‖ := Submodule.norm_starProjection_apply_le _ _
        exact hle.trans (hnorm.trans (le_max_left R 0))
      exact (measure_mono hsub).trans_lt (isCompact_closedBall _ _).measure_lt_top
    rw [integral_toReal hm.aemeasurable hlt,
      ← TauCeti.volume_eq_lintegral_volume_hyperplaneSection (v : E3) hv
        K.isClosed.measurableSet.nullMeasurableSet, measureReal_def]
  simp_rw [hinner]
  rw [integral_const, smul_eq_mul, Measure.real,
    InnerProductGeometry.toSphere_volume_univ_fin3_toReal]
  ring

/-- Line-hitting Crofton evaluation on a closed ball of radius `r ≥ 0` in `ℝ³`:
`lineIntegral3D (1_{G ∩ B(x, r) ≠ ∅}) = 2 * π ^ 2 * r ^ 2`. -/
theorem crofton_line_hit_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    IntegralGeometry.lineIntegral3D
        (Set.indicator
          {G : AffineSubspace ℝ E3 | ((G : Set E3) ∩ ConvexBody.closedBall x _ hr).Nonempty} 1) =
      2 * Real.pi ^ 2 * r ^ 2 := by
  rw [crofton_line_hit, surfaceArea3D_closedBall]
  ring

/-- Plane-hitting Crofton evaluation on a closed ball of radius `r ≥ 0` in `ℝ³`:
`planeIntegral3D (1_{E ∩ B(x, r) ≠ ∅}) = 4 * π * r`. -/
theorem crofton_plane_hit_closedBall (x : E3) {r : ℝ} (hr : 0 ≤ r) :
    IntegralGeometry.planeIntegral3D
        (Set.indicator
          {E : AffineSubspace ℝ E3 | ((E : Set E3) ∩ ConvexBody.closedBall x _ hr).Nonempty} 1) =
      4 * Real.pi * r := by
  rw [crofton_plane_hit, meanCurvatureIntegral3D_closedBall]

end CroftonFormulas

end ConvexBody

end
