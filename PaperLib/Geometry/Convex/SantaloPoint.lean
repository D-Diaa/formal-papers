module

public import PaperLib.Geometry.Convex.OrthogonalGroup
public import PaperLib.Geometry.Convex.PolarSection
public import PaperLib.Geometry.Convex.SmoothBody
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Polar Radial Integrals, Boundary Blow-Up, and the Classical Santaló Point

This module develops polar radial volume and first-moment integral representations, boundary
blow-up of polar volume, strict convexity and directional derivatives of the Santaló volume
functional $x \mapsto \mathrm{vol}_n((K - x)^\circ)$, and existence, uniqueness, zero-barycenter
characterization, origin-symmetric specialization, and full affine equivariance of the classical
Santaló point $s(K) \in \mathrm{int}(K)$ on finite-dimensional real inner product spaces $E$.

## Main declarations

- **Polar radial volume and first-moment integrals**:
  `ConvexBody.volume_real_oneSidedPolar_eq_toSphere`,
  `ConvexBody.volume_real_oneSidedPolar_eq_uniformSphereMeasure`,
  `ConvexBody.volume_real_oneSidedPolar_eq_euclideanHausdorffMeasure`,
  `ConvexBody.volume_real_polarBody_eq_uniformSphereMeasure`,
  `ConvexBody.volume_real_polarBody_eq_euclideanHausdorffMeasure`,
  `ConvexBody.integrableOn_id_oneSidedPolar`, `ConvexBody.setIntegral_id_oneSidedPolar_eq_toSphere`,
  `ConvexBody.setIntegral_id_oneSidedPolar_eq_uniformSphereMeasure`,
  `ConvexBody.setIntegral_id_oneSidedPolar_eq_euclideanHausdorffMeasure`.
- **Infinite polar volume outside the interior and boundary blow-up**:
  `ConvexBody.volume_oneSidedPolar_eq_top_of_zero_notMem_interior`,
  `ConvexBody.volume_oneSidedPolar_lt_top_iff`,
  `ConvexBody.volume_oneSidedPolar_neg_vadd_eq_top_of_notMem_interior`,
  `ConvexBody.volume_oneSidedPolar_neg_vadd_lt_top_iff`,
  `ConvexBody.tendsto_volume_real_oneSidedPolar_atTop_of_zero_mem_frontier`,
  `ConvexBody.tendsto_volume_oneSidedPolar_top_of_zero_mem_frontier`.
- **Santaló volume functional and classical Santaló point**:
  `ConvexBody.santaloExtendedVolume`, `ConvexBody.santaloExtendedVolume_def`,
  `ConvexBody.santaloVolume`, `ConvexBody.santaloVolume_def`,
  `ConvexBody.continuousOn_santaloVolume`, `ConvexBody.strictConvexOn_santaloVolume`,
  `ConvexBody.convexOn_santaloVolume`, `ConvexBody.tendsto_santaloVolume_atTop_of_mem_frontier`,
  `ConvexBody.existsUnique_santaloPoint`, `ConvexBody.santaloPoint`, `ConvexBody.santaloPoint_def`,
  `ConvexBody.santaloPoint_mem_interior`, `ConvexBody.santaloVolume_santaloPoint_le`,
  `ConvexBody.santaloVolume_santaloPoint_lt`,
  `ConvexBody.eq_santaloPoint_iff_forall_santaloVolume_le`.
- **Directional derivative, barycenter criterion, symmetry, and affine equivariance**:
  `ConvexBody.hasDerivAt_santaloVolume`, `ConvexBody.eq_santaloPoint_iff_setIntegral_eq_zero`,
  `ConvexBody.eq_santaloPoint_iff_centroid_eq_zero`,
  `ConvexBody.setIntegral_oneSidedPolar_santaloPoint`,
  `ConvexBody.centroid_oneSidedPolar_santaloPoint`,
  `ConvexBody.IsOriginSymmetric.santaloPoint_eq_zero`,
  `ConvexBody.IsOriginSymmetric.santaloVolume_santaloPoint`,
  `ConvexBody.santaloPoint_vadd`, `ConvexBody.santaloPoint_neg`,
  `ConvexBody.santaloExtendedVolume_map_continuousLinearEquiv`,
  `ConvexBody.santaloVolume_map_continuousLinearEquiv`,
  `ConvexBody.santaloPoint_map_continuousLinearEquiv`,
  `ConvexBody.santaloPoint_map_linearIsometryEquiv`,
  `ConvexBody.santaloExtendedVolume_vadd_map_continuousLinearEquiv`,
  `ConvexBody.santaloVolume_vadd_map_continuousLinearEquiv`,
  `ConvexBody.santaloPoint_vadd_map_continuousLinearEquiv`,
  `ConvexBody.volume_mul_santaloVolume_santaloPoint_vadd_map_continuousLinearEquiv`.
- **Explicit positive and sharpness witnesses**:
  `ConvexBody.santaloPoint_closedBall_zero`, `ConvexBody.santaloPoint_closedBall`,
  `ConvexBody.IccBody`, `ConvexBody.santaloVolume_IccBody`, `ConvexBody.santaloPoint_IccBody`,
  `ConvexBody.santaloPoint_IccBody_zero_two`,
  `ConvexBody.santaloExtendedVolume_IccBody_left_eq_top`,
  `ConvexBody.trapezoidEuclideanFinTwo`, `ConvexBody.centroid_trapezoidEuclideanFinTwo`,
  `ConvexBody.santaloPoint_trapezoidEuclideanFinTwo_ne_centroid`,
  `ConvexBody.santaloPoint_trapezoidEuclideanFinTwo_ne_zero`.
-/

noncomputable section
open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise RealInnerProductSpace

namespace ConvexBody
section TopologicalGroupHelpers
variable {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
private lemma vadd_set_eq_image_addLeft (v : G) (s : Set G) :
    v +ᵥ s = ⇑(Homeomorph.addLeft v) '' s := by ext x; simp [mem_vadd_set_iff_neg_vadd_mem]
private lemma interior_vadd_set (v : G) (s : Set G) : interior (v +ᵥ s) = v +ᵥ interior s := by
  rw [vadd_set_eq_image_addLeft, vadd_set_eq_image_addLeft, (Homeomorph.addLeft v).image_interior]
private lemma frontier_vadd_set (v : G) (s : Set G) : frontier (v +ᵥ s) = v +ᵥ frontier s := by
  rw [vadd_set_eq_image_addLeft, vadd_set_eq_image_addLeft, (Homeomorph.addLeft v).image_frontier]
private lemma interior_neg_set (s : Set G) : interior (-s) = -interior s := by
  have hneg (t : Set G) : -t = ⇑(Homeomorph.neg G) '' t := by ext x; simp
  rw [hneg s, hneg (interior s), (Homeomorph.neg G).image_interior]
end TopologicalGroupHelpers
section AlgebraicAndLinearHelpers
private lemma neg_apply_vadd_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B] (f : F) (x : A) (s : Set A) :
    -(f x) +ᵥ (f '' s) = f '' ((-x) +ᵥ s) := by
  ext z; simp only [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg, mem_image]
  constructor
  · rintro ⟨w, hw, hwz⟩; exact ⟨-x + w, by simp [hw], by rw [map_add, map_neg, hwz]; abel⟩
  · rintro ⟨u, hu, rfl⟩; exact ⟨x + u, hu, map_add f x u⟩
private lemma det_mul_det_symm_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) : LinearMap.det (T : E →ₗ[ℝ] E) * LinearMap.det (T.symm : E →ₗ[ℝ] E) = 1 := by
  rw [← LinearMap.det_comp,
    show (T : E →ₗ[ℝ] E).comp (T.symm : E →ₗ[ℝ] E) = LinearMap.id from by ext u; simp,
    LinearMap.det_id]
private lemma det_ne_zero_of_equiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (det_mul_det_symm_eq_one T)
private lemma interior_map_equiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃L[ℝ] F) (K : ConvexBody E) :
    interior ((K.map T.toContinuousLinearMap : ConvexBody F) : Set F) =
      T '' interior (K : Set E) := by
  rw [coe_map]; exact (T.toHomeomorph.image_interior (K : Set E)).symm
end AlgebraicAndLinearHelpers
/-! ### Section 1: Polar Radial Volume and Barycenter Integrals -/
section PolarRadialHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private lemma smul_mem_oneSidedPolar_iff {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) (u : sphere (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    r • (u : E) ∈ oneSidedPolar (K : Set E) ↔ r ≤ (K.innerSupportFun (u : E))⁻¹ := by
  have hpos : 0 < K.innerSupportFun (u : E) :=
    (K.innerSupportFun_pos_iff h0).mpr (ne_zero_of_mem_sphere one_ne_zero u)
  have h1 : (∀ x ∈ (K : Set E), ⟪x, r • (u : E)⟫ ≤ 1) ↔ ∀ x ∈ K, ⟪x, (u : E)⟫ ≤ r⁻¹ :=
    forall₂_congr fun x _ ↦ by rw [real_inner_smul_right, mul_comm, ← le_div_iff₀ hr, one_div]
  rw [mem_oneSidedPolar, h1, ← K.innerSupportFun_le_iff, le_inv_comm₀ hpos hr]
private lemma exists_closedBall_subset_and_lower_bound {K : ConvexBody E} {x₀ : E}
    (hx₀ : x₀ ∈ interior (K : Set E)) :
    ∃ δ > 0, Metric.closedBall x₀ (2 * δ) ⊆ interior (K : Set E) ∧
      ∀ x ∈ ball x₀ δ, ∀ u : sphere (0 : E) 1, δ ≤ K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx₀)
  refine ⟨ε / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub,
    fun x hx u ↦ ?_⟩
  have hmem : x + (ε / 3) • (u : E) ∈ (K : Set E) := interior_subset <| hsub <| by
    rw [mem_ball, dist_eq_norm, show x + (ε / 3) • (u : E) - x₀ =
      (x - x₀) + (ε / 3) • (u : E) by abel]
    have hdx : ‖x - x₀‖ < ε / 3 := by simpa [mem_ball, dist_eq_norm] using hx
    have hdu : ‖(ε / 3) • (u : E)‖ = ε / 3 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere u, mul_one]
    linarith [norm_add_le (x - x₀) ((ε / 3) • (u : E))]
  have hin := K.inner_le_innerSupportFun (u : E) hmem
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere u, one_pow, mul_one] at hin
  linarith
private lemma zero_mem_interior_neg_vadd {K : ConvexBody E} {x : E}
    (hx : x ∈ interior (K : Set E)) :
    (0 : E) ∈ interior (((-x) +ᵥ K : ConvexBody E) : Set E) := by
  rw [coe_vadd, interior_vadd_set, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero]
  exact hx
private lemma continuous_innerSupportFun [CompleteSpace E] (K : ConvexBody E) :
    Continuous K.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E)), K.sSup_norm_image_nonneg⟩ K.supportFun :=
    LipschitzWith.of_dist_le_mul fun f g ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact K.abs_supportFun_sub_le f g
  have heq : K.innerSupportFun = K.supportFun ∘ toDual ℝ E :=
    funext fun u ↦ K.innerSupportFun_eq_supportFun_toDual u
  rw [heq]; exact hlip.continuous.comp (toDual ℝ E).continuous
end PolarRadialHelpers
section PolarRadialIntegrals
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma volume_real_closedBall_one_eq_ball_one :
    volume.real (Metric.closedBall (0 : E) 1) = volume.real (ball (0 : E) 1) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hc : Metric.closedBall (0 : E) 1 = univ :=
      eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    have hb : ball (0 : E) 1 = univ := eq_univ_of_forall fun x ↦ by simp [Subsingleton.elim x 0]
    rw [hc, hb]
  · rw [measureReal_def, measureReal_def, Measure.addHaar_closedBall volume (0 : E) zero_le_one,
      one_pow, ENNReal.ofReal_one, one_mul]
private lemma setIntegral_sphere_euclideanHausdorffMeasure_eq_toSphere {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : E → G) :
    ∫ u in sphere (0 : E) 1, f u ∂μHE[finrank ℝ E - 1] =
      ∫ u : sphere (0 : E) 1, f (u : E) ∂(volume : Measure E).toSphere := by
  rw [TauCeti.euclideanHausdorffMeasure_restrict_sphere,
    (MeasurableEmbedding.subtype_coe isClosed_sphere.measurableSet).integral_map]
private lemma integral_toSphere_eq_mul_uniformSphereMeasure [Nontrivial E] {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (f : sphere (0 : E) 1 → G) :
    ∫ u : sphere (0 : E) 1, f u ∂(volume : Measure E).toSphere =
      ((finrank ℝ E : ℝ) * volume.real (Metric.closedBall (0 : E) 1)) •
        ∫ u : sphere (0 : E) 1, f u ∂TauCeti.Probability.uniformSphereMeasure E := by
  have hpos : 0 < (volume : Measure E).toSphere.real univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)
  rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, Measure.toSphere_real_apply_univ,
    ← volume_real_closedBall_one_eq_ball_one, smul_smul,
    mul_inv_cancel₀ (by simpa [Measure.toSphere_real_apply_univ,
      ← volume_real_closedBall_one_eq_ball_one] using hpos.ne'), one_smul]
/-- For $K \subseteq E$ with $0 \in \mathrm{int}(K)$, the identity map is Bochner integrable on
$K^\circ$. -/
public theorem integrableOn_id_oneSidedPolar {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    IntegrableOn (fun y : E ↦ y) (oneSidedPolar (K : Set E)) volume :=
  continuous_id.continuousOn.integrableOn_compact (K.isCompact_oneSidedPolar h0)
/-- **Polar radial volume formula** against `(volume : Measure E).toSphere`. -/
public theorem volume_real_oneSidedPolar_eq_toSphere [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (oneSidedPolar (K : Set E)) = (finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
        (K.innerSupportFun (u : E))⁻¹ ^ finrank ℝ E ∂(volume : Measure E).toSphere := by
  set L := oneSidedPolar (K : Set E); set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hL_comp : IsCompact L := K.isCompact_oneSidedPolar h0
  rw [← integral_indicator_one hL_comp.isClosed.measurableSet]
  change ∫ x : E, L.indicator (fun _ ↦ (1 : ℝ)) x = _
  rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi _
      ((integrableOn_const hL_comp.measure_lt_top.ne).integrable_indicator
        hL_comp.isClosed.measurableSet), ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  set b := (K.innerSupportFun (u : E))⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr
    ((K.innerSupportFun_pos_iff h0).mpr (ne_zero_of_mem_sphere one_ne_zero u)).le
  have hray (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (n - 1) • L.indicator (fun _ ↦ (1 : ℝ)) (r • (u : E)) =
        (Iic b).indicator (fun r : ℝ ↦ r ^ (n - 1)) r := by
    have hiff := smul_mem_oneSidedPolar_iff h0 u hr; rw [smul_eq_mul]
    by_cases hm : r • (u : E) ∈ L
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic b), mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)), mul_zero]
  change (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • L.indicator (fun _ ↦ (1 : ℝ)) (r • (u : E))) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hray, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic, ← intervalIntegral.integral_of_le hb, integral_pow, hn_sub,
    show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by exact_mod_cast hn_sub, zero_pow hn.ne', sub_zero,
    div_eq_inv_mul]
/-- **Polar radial volume formula** against `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem volume_real_oneSidedPolar_eq_uniformSphereMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (oneSidedPolar (K : Set E)) =
      volume.real (Metric.closedBall (0 : E) 1) * ∫ u : sphere (0 : E) 1,
        (K.innerSupportFun (u : E))⁻¹ ^ finrank ℝ E ∂TauCeti.Probability.uniformSphereMeasure E :=
          by
  have hn : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [volume_real_oneSidedPolar_eq_toSphere h0, integral_toSphere_eq_mul_uniformSphereMeasure,
    smul_eq_mul]; field_simp [hn]
/-- **Polar radial volume formula** against $\mathcal{H}^{n - 1}\mathbin{\llcorner}\mathbb{S}(E)$.
-/
theorem volume_real_oneSidedPolar_eq_euclideanHausdorffMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (oneSidedPolar (K : Set E)) =
      (finrank ℝ E : ℝ)⁻¹ * ∫ u in sphere (0 : E) 1, (K.innerSupportFun u)⁻¹ ^ finrank ℝ E
        ∂μHE[finrank ℝ E - 1] := by
  rw [volume_real_oneSidedPolar_eq_toSphere h0,
    setIntegral_sphere_euclideanHausdorffMeasure_eq_toSphere]
/-- Bundled `ConvexBody.polarBody` form of `volume_real_oneSidedPolar_eq_uniformSphereMeasure`. -/
theorem volume_real_polarBody_eq_uniformSphereMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K.polarBody h0 : Set E) = volume.real (Metric.closedBall (0 : E) 1) *
      ∫ u : sphere (0 : E) 1, (K.innerSupportFun (u : E))⁻¹ ^ finrank ℝ E
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [coe_polarBody, volume_real_oneSidedPolar_eq_uniformSphereMeasure h0]
/-- Bundled `ConvexBody.polarBody` form of
`volume_real_oneSidedPolar_eq_euclideanHausdorffMeasure`. -/
theorem volume_real_polarBody_eq_euclideanHausdorffMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    volume.real (K.polarBody h0 : Set E) = (finrank ℝ E : ℝ)⁻¹ *
      ∫ u in sphere (0 : E) 1, (K.innerSupportFun u)⁻¹ ^ finrank ℝ E ∂μHE[finrank ℝ E - 1] := by
  rw [coe_polarBody, volume_real_oneSidedPolar_eq_euclideanHausdorffMeasure h0]
/-- **Polar radial first-moment identity** against `(volume : Measure E).toSphere`. -/
theorem setIntegral_id_oneSidedPolar_eq_toSphere [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∫ y in oneSidedPolar (K : Set E), y = ((finrank ℝ E : ℝ) + 1)⁻¹ • ∫ u : sphere (0 : E) 1,
        (K.innerSupportFun (u : E))⁻¹ ^ (finrank ℝ E + 1) • (u : E)
        ∂(volume : Measure E).toSphere := by
  set L := oneSidedPolar (K : Set E); set n := finrank ℝ E
  have hn : 0 < n := finrank_pos
  have hL_comp : IsCompact L := K.isCompact_oneSidedPolar h0
  have hint : Integrable (L.indicator fun y : E ↦ y) volume :=
    (integrableOn_id_oneSidedPolar h0).integrable_indicator hL_comp.isClosed.measurableSet
  rw [← integral_indicator hL_comp.isClosed.measurableSet,
    TauCeti.integral_eq_integral_toSphere_integral_Ioi _ hint, ← integral_smul]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  set b := (K.innerSupportFun (u : E))⁻¹
  have hb : 0 ≤ b := inv_nonneg.mpr
    ((K.innerSupportFun_pos_iff h0).mpr (ne_zero_of_mem_sphere one_ne_zero u)).le
  have hray (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      r ^ (n - 1) • L.indicator (fun y : E ↦ y) (r • (u : E)) =
        ((Iic b).indicator (fun r : ℝ ↦ r ^ n) r) • (u : E) := by
    have hiff := smul_mem_oneSidedPolar_iff h0 u hr
    have hpow : r ^ (n - 1) * r = r ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    by_cases hm : r • (u : E) ∈ L
    · rw [indicator_of_mem hm, indicator_of_mem (hiff.mp hm : r ∈ Iic b), smul_smul, hpow]
    · rw [indicator_of_notMem hm, indicator_of_notMem (fun h ↦ hm (hiff.mpr h)),
        smul_zero, zero_smul]
  change (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • L.indicator (fun y : E ↦ y) (r • (u : E))) = _
  rw [setIntegral_congr_fun measurableSet_Ioi hray, integral_smul_const,
    setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hb,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_eq_inv_mul, smul_smul]
/-- **Polar radial first-moment identity** against `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem setIntegral_id_oneSidedPolar_eq_uniformSphereMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∫ y in oneSidedPolar (K : Set E), y =
      ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) + 1) * volume.real (Metric.closedBall (0 : E) 1)) •
        ∫ u : sphere (0 : E) 1, (K.innerSupportFun (u : E))⁻¹ ^ (finrank ℝ E + 1) • (u : E)
          ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [setIntegral_id_oneSidedPolar_eq_toSphere h0, integral_toSphere_eq_mul_uniformSphereMeasure,
    smul_smul]; congr 1; ring
/-- **Polar radial first-moment identity** against $\mathcal{H}^{n - 1}\mathbin{\llcorner}
\mathbb{S}(E)$. -/
theorem setIntegral_id_oneSidedPolar_eq_euclideanHausdorffMeasure [Nontrivial E] {K : ConvexBody E}
    (h0 : (0 : E) ∈ interior (K : Set E)) :
    ∫ y in oneSidedPolar (K : Set E), y = ((finrank ℝ E : ℝ) + 1)⁻¹ • ∫ u in sphere (0 : E) 1,
        (K.innerSupportFun u)⁻¹ ^ (finrank ℝ E + 1) • u ∂μHE[finrank ℝ E - 1] := by
  rw [setIntegral_id_oneSidedPolar_eq_toSphere h0,
    setIntegral_sphere_euclideanHausdorffMeasure_eq_toSphere
      (fun u : E ↦ (K.innerSupportFun u)⁻¹ ^ (finrank ℝ E + 1) • u)]
end PolarRadialIntegrals
/-! ### Section 2: Infinite Polar Volume Outside the Interior and Boundary Blow-Up -/
section PolarBlowUp
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private lemma exists_norm_eq_one_innerSupportFun_nonpos {B : ConvexBody E}
    (h0 : (0 : E) ∉ interior (B : Set E)) : ∃ u₀ : E, ‖u₀‖ = 1 ∧ B.innerSupportFun u₀ ≤ 0 := by
  have fromDual {f : StrongDual ℝ E} (hf_ne : f ≠ 0) (hf_le : ∀ z ∈ (B : Set E), f z ≤ 0) :
      ∃ u₀ : E, ‖u₀‖ = 1 ∧ B.innerSupportFun u₀ ≤ 0 := by
    let v : E := (toDual ℝ E).symm f
    have hv_ne : v ≠ 0 := fun h0v ↦ hf_ne <| (toDual ℝ E).symm.injective (by simpa [v] using h0v)
    refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv_ne, B.innerSupportFun_le_iff.mpr fun z hz ↦ ?_⟩
    rw [real_inner_smul_right, real_inner_comm]
    have hfz : ⟪v, z⟫ ≤ 0 := by simpa [v, toDual_symm_apply] using hf_le z hz
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (norm_nonneg v)) hfz
  by_cases hInt : (interior (B : Set E)).Nonempty
  · obtain ⟨f, hf_ne, hf_le⟩ := geometric_hahn_banach_of_nonempty_interior_point B.convex h0 hInt
    exact fromDual hf_ne fun z hz ↦ (hf_le z hz).trans_eq (map_zero f)
  · by_cases h0B : (0 : E) ∈ (B : Set E)
    · have hAff_ne : affineSpan ℝ (B : Set E) ≠ ⊤ :=
        mt B.convex.interior_nonempty_iff_affineSpan_eq_top.mpr hInt
      have hDir_ne : vectorSpan ℝ (B : Set E) ≠ ⊤ := by
        rw [← direction_affineSpan]
        exact fun htop ↦ hAff_ne ((AffineSubspace.direction_eq_top_iff_of_nonempty
          ⟨0, subset_affineSpan ℝ _ h0B⟩).mp htop)
      have horth_ne : (vectorSpan ℝ (B : Set E))ᗮ ≠ ⊥ := fun hbot ↦ hDir_ne <| by
        have hfr := (vectorSpan ℝ (B : Set E)).finrank_add_finrank_orthogonal
        rw [hbot, finrank_bot, add_zero] at hfr; exact Submodule.eq_top_of_finrank_eq hfr
      obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
      refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm hv_ne, B.innerSupportFun_le_iff.mpr fun z hz ↦ ?_⟩
      have hz_mem : z ∈ vectorSpan ℝ (B : Set E) := by simpa using vsub_mem_vectorSpan ℝ hz h0B
      have hzv : ⟪z, v⟫ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal' _ _).mp hv_mem z hz_mem
      rw [real_inner_smul_right, hzv, mul_zero]
    · obtain ⟨f, c, hf_lt, hc_lt⟩ := geometric_hahn_banach_closed_point B.convex B.isClosed h0B
      rw [map_zero] at hc_lt; obtain ⟨z₀, hz₀⟩ := B.nonempty
      have hf_ne : f ≠ 0 := fun h0f ↦ by have hlt := (hf_lt z₀ hz₀).trans hc_lt; simp [h0f] at hlt
      exact fromDual hf_ne fun z hz ↦ ((hf_lt z hz).trans hc_lt).le
private lemma exists_norm_eq_one_innerSupportFun_eq_zero_of_zero_mem_frontier
    {B : ConvexBody E} (h0 : (0 : E) ∈ frontier (B : Set E)) :
    ∃ u₀ : E, ‖u₀‖ = 1 ∧ B.innerSupportFun u₀ = 0 := by
  have h0_mem : (0 : E) ∈ (B : Set E) := by have hcl := h0.1; rwa [B.isClosed.closure_eq] at hcl
  obtain ⟨u₀, hu₀, hle⟩ := exists_norm_eq_one_innerSupportFun_nonpos h0.2
  exact ⟨u₀, hu₀, le_antisymm hle (by simpa using B.inner_le_innerSupportFun u₀ h0_mem)⟩
private lemma abs_innerSupportFun_sub_le_dist (A B : ConvexBody E) {w : E} (hw : ‖w‖ ≤ 1) :
    |A.innerSupportFun w - B.innerSupportFun w| ≤ dist A B := by
  let fw : Metric.closedBall (0 : StrongDual ℝ E) 1 :=
    ⟨toDual ℝ E w, mem_closedBall_zero_iff.mpr (by simpa using hw)⟩
  calc |A.innerSupportFun w - B.innerSupportFun w|
      = dist (A.radstromEmbedding fw) (B.radstromEmbedding fw) := by
        rw [Real.dist_eq, radstromEmbedding_apply, radstromEmbedding_apply,
          ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
    _ ≤ dist A.radstromEmbedding B.radstromEmbedding := BoundedContinuousFunction.dist_coe_le_dist
      fw
    _ = dist A B := isometry_radstromEmbedding.dist_eq A B
variable [MeasurableSpace E] [BorelSpace E]
/-- If $0 \notin \mathrm{int}(K)$, then the polar set $K^\circ$ has infinite Lebesgue measure. -/
theorem volume_oneSidedPolar_eq_top_of_zero_notMem_interior {K : ConvexBody E}
    (h0 : (0 : E) ∉ interior (K : Set E)) :
    volume (oneSidedPolar (K : Set E)) = ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨z₀, hz₀⟩ := K.nonempty
    have hK_univ : (K : Set E) = univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x z₀]
    exact False.elim (h0 (by simp [hK_univ]))
  obtain ⟨u₀, hu₀, hsupp⟩ := exists_norm_eq_one_innerSupportFun_nonpos h0
  obtain ⟨R, hR_pos, hR_le⟩ := K.isBounded.exists_pos_norm_le
  set e := TauCeti.orthogonalLineEquiv u₀ hu₀
  set C : Set ((ℝ ∙ u₀)ᗮ × ℝ) := Metric.closedBall 0 R⁻¹ ×ˢ Ici (0 : ℝ)
  have hsub : e '' C ⊆ oneSidedPolar (K : Set E) := by
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩; rw [mem_oneSidedPolar]; intro z hz
    rw [TauCeti.orthogonalLineEquiv_apply, inner_add_right, real_inner_smul_right]
    have hzw : ⟪z, (w : E)⟫ ≤ 1 := (real_inner_le_norm z (w : E)).trans ((mul_le_mul (hR_le z hz)
      (mem_closedBall_zero_iff.mp hw) (norm_nonneg _) hR_pos.le).trans_eq (mul_inv_cancel₀
        hR_pos.ne'))
    linarith [mul_nonpos_of_nonneg_of_nonpos hs ((K.inner_le_innerSupportFun u₀ hz).trans hsupp)]
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u₀ hu₀
  have hball_pos : 0 < volume (Metric.closedBall (0 : (ℝ ∙ u₀)ᗮ) R⁻¹) :=
    (measure_ball_pos volume 0 (inv_pos.mpr hR_pos)).trans_le (measure_mono ball_subset_closedBall)
  have hclosed : IsClosed (e '' C) :=
    e.toHomeomorph.isClosedEmbedding.isClosedMap C (isClosed_closedBall.prod isClosed_Ici)
  have hvol_eC : volume (e '' C) = (volume.prod volume) C := by
    rw [← hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet, e.injective.preimage_image]
  rw [Measure.prod_prod, Real.volume_Ici, ENNReal.mul_top hball_pos.ne'] at hvol_eC
  exact top_unique (hvol_eC ▸ measure_mono hsub)
/-- The polar set $K^\circ$ has finite Lebesgue measure if and only if $0 \in \mathrm{int}(K)$. -/
theorem volume_oneSidedPolar_lt_top_iff {K : ConvexBody E} :
    volume (oneSidedPolar (K : Set E)) < ⊤ ↔ (0 : E) ∈ interior (K : Set E) :=
  ⟨fun hlt ↦ by_contra fun hnot ↦ hlt.ne (volume_oneSidedPolar_eq_top_of_zero_notMem_interior hnot),
    fun h0 ↦ (K.isCompact_oneSidedPolar h0).measure_lt_top⟩
/-- If $x \notin \mathrm{int}(K)$, then $((K - x))^\circ$ has infinite Lebesgue measure. -/
theorem volume_oneSidedPolar_neg_vadd_eq_top_of_notMem_interior {K : ConvexBody E} {x : E}
    (hx : x ∉ interior (K : Set E)) :
    volume (oneSidedPolar ((-x) +ᵥ (K : Set E))) = ⊤ := by
  have h0 : (0 : E) ∉ interior (((-x) +ᵥ K : ConvexBody E) : Set E) := by
    rw [coe_vadd, interior_vadd_set, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero]
    exact hx
  simpa only [coe_vadd] using volume_oneSidedPolar_eq_top_of_zero_notMem_interior (K := (-x) +ᵥ K)
    h0
/-- The translated polar $((K - x))^\circ$ has finite Lebesgue measure iff $x \in \mathrm{int}(K)$.
-/
theorem volume_oneSidedPolar_neg_vadd_lt_top_iff {K : ConvexBody E} {x : E} :
    volume (oneSidedPolar ((-x) +ᵥ (K : Set E))) < ⊤ ↔ x ∈ interior (K : Set E) := by
  rw [← coe_vadd, volume_oneSidedPolar_lt_top_iff, coe_vadd, interior_vadd_set,
    mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero]
/-- **Polar volume blow-up in `ℝ≥0∞`**: if $B_k \to B_0$ in `ConvexBody E` and $0 \in \partial B_0$,
then $\mathrm{vol}(B_k^\circ) \to \infty$. -/
theorem tendsto_volume_oneSidedPolar_top_of_zero_mem_frontier {B : ℕ → ConvexBody E}
    {B₀ : ConvexBody E} (hlim : Tendsto B atTop (𝓝 B₀)) (h0 : (0 : E) ∈ frontier (B₀ : Set E)) :
    Tendsto (fun k ↦ volume (oneSidedPolar (B k : Set E))) atTop (𝓝 ⊤) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨z₀, hz₀⟩ := B₀.nonempty
    have hB_univ : (B₀ : Set E) = univ := eq_univ_of_forall fun x ↦ by rwa [Subsingleton.elim x z₀]
    simp [hB_univ] at h0
  obtain ⟨u₀, hu₀, hsupp₀⟩ := exists_norm_eq_one_innerSupportFun_eq_zero_of_zero_mem_frontier h0
  obtain ⟨R, hR_pos, hR_le⟩ := B₀.isBounded.exists_pos_norm_le
  have hdist_tendsto : Tendsto (fun k ↦ dist (B k) B₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hlim
  have hsupp_tendsto : Tendsto (fun k ↦ (B k).innerSupportFun u₀) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun k ↦ (B k).innerSupportFun u₀ - B₀.innerSupportFun u₀) atTop (𝓝 0) :=
      squeeze_zero_norm' (Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_innerSupportFun_sub_le_dist (B k) B₀ hu₀.le) hdist_tendsto
    simpa [hsupp₀] using hdiff
  set r₀ : ℝ := (2 * (R + 1))⁻¹
  have hr₀_pos : 0 < r₀ := by positivity
  set v₀ : ℝ≥0∞ := volume (Metric.closedBall (0 : (ℝ ∙ u₀)ᗮ) r₀)
  have hv₀_pos : 0 < v₀ :=
    (measure_ball_pos volume 0 hr₀_pos).trans_le (measure_mono ball_subset_closedBall)
  have hv₀_ne_top : v₀ ≠ ⊤ := (isCompact_closedBall (0 : (ℝ ∙ u₀)ᗮ) r₀).measure_lt_top.ne
  set e := TauCeti.orthogonalLineEquiv u₀ hu₀
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv u₀ hu₀
  rw [ENNReal.tendsto_nhds_top_iff_nnreal]; intro M
  have hv₀_real_pos : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_ne_top
  set L : ℝ := ((M : ℝ) + 1) / v₀.toReal + 1
  have hL_pos : 0 < L := by positivity
  set ε : ℝ := (2 * L)⁻¹
  have hε_pos : 0 < ε := by positivity
  filter_upwards [hdist_tendsto.eventually (gt_mem_nhds zero_lt_one),
    hsupp_tendsto.eventually (gt_mem_nhds hε_pos)] with k hdist_k hsupp_k
  have hnorm_k : ∀ z ∈ (B k : Set E), ‖z‖ ≤ R + 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp; linarith
    have hnorm1 : ‖‖z‖⁻¹ • z‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr
        hz0)]
    have hle := abs_le.mp (abs_innerSupportFun_sub_le_dist (B k) B₀ hnorm1.le)
    have hzk : ‖z‖ ≤ (B k).innerSupportFun (‖z‖⁻¹ • z) := by
      have hin := (B k).inner_le_innerSupportFun (‖z‖⁻¹ • z) hz
      rwa [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr hz0)] at hin
    have hB0_le : B₀.innerSupportFun (‖z‖⁻¹ • z) ≤ R := B₀.innerSupportFun_le_iff.mpr fun w hw ↦
      (real_inner_le_norm _ _).trans (by rw [hnorm1, mul_one]; exact hR_le w hw)
    linarith
  set C : Set ((ℝ ∙ u₀)ᗮ × ℝ) := Metric.closedBall 0 r₀ ×ˢ Icc (0 : ℝ) L
  have hsub : e '' C ⊆ oneSidedPolar (B k : Set E) := by
    rintro _ ⟨⟨w, s⟩, ⟨hw, hs⟩, rfl⟩; rw [mem_oneSidedPolar]; intro z hz
    rw [TauCeti.orthogonalLineEquiv_apply, inner_add_right, real_inner_smul_right]
    have hzw : ⟪z, (w : E)⟫ ≤ 1 / 2 := (real_inner_le_norm z (w : E)).trans
      ((mul_le_mul (hnorm_k z hz) (mem_closedBall_zero_iff.mp hw) (norm_nonneg _)
        (by positivity)).trans_eq (by simp only [r₀]; field_simp))
    have hzu : s * ⟪z, u₀⟫ ≤ 1 / 2 := by
      by_cases hzu_pos : 0 ≤ ⟪z, u₀⟫
      · exact (mul_le_mul hs.2 (((B k).inner_le_innerSupportFun u₀ hz).trans hsupp_k.le)
          hzu_pos hL_pos.le).trans_eq (by simp only [ε]; field_simp)
      · exact (mul_nonpos_of_nonneg_of_nonpos hs.1 (not_le.mp hzu_pos).le).trans (by norm_num)
    linarith
  have hclosed : IsClosed (e '' C) :=
    e.toHomeomorph.isClosedEmbedding.isClosedMap C (isClosed_closedBall.prod isClosed_Icc)
  have hvol_eC : volume (e '' C) = v₀ * ENNReal.ofReal L := by
    rw [← hmp.measure_preimage hclosed.measurableSet.nullMeasurableSet,
      e.injective.preimage_image, Measure.prod_prod, Real.volume_Icc, sub_zero]
  have hgt : (M : ℝ≥0∞) < v₀ * ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_toReal hv₀_ne_top, ← ENNReal.ofReal_mul hv₀_real_pos.le,
      ← ENNReal.ofReal_coe_nnreal]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    have hmul : v₀.toReal * L = (M : ℝ) + 1 + v₀.toReal := by
      simp only [L]; field_simp [hv₀_real_pos.ne']
    linarith
  exact hgt.trans_le (hvol_eC ▸ measure_mono hsub)
/-- **Polar volume blow-up in `ℝ`**: if $0 \in \mathrm{int}(B_k)$ for all $k$, $B_k \to B_0$ in
`ConvexBody E`, and $0 \in \partial B_0$, then $\mathrm{vol}_n(B_k^\circ) \to +\infty$. -/
theorem tendsto_volume_real_oneSidedPolar_atTop_of_zero_mem_frontier {B : ℕ → ConvexBody E}
    {B₀ : ConvexBody E} (hInt : ∀ k, (0 : E) ∈ interior (B k : Set E))
    (hlim : Tendsto B atTop (𝓝 B₀)) (h0 : (0 : E) ∈ frontier (B₀ : Set E)) :
    Tendsto (fun k ↦ volume.real (oneSidedPolar (B k : Set E))) atTop atTop := by
  have htop := tendsto_volume_oneSidedPolar_top_of_zero_mem_frontier hlim h0
  rw [Filter.tendsto_atTop]; intro b; set m : ℝ≥0 := ⟨max b 0, le_max_right b 0⟩
  filter_upwards [(ENNReal.tendsto_nhds_top_iff_nnreal.mp htop) m] with k hk
  have hfin : volume (oneSidedPolar (B k : Set E)) ≠ ⊤ :=
    ((B k).isCompact_oneSidedPolar (hInt k)).measure_lt_top.ne
  refine (le_max_left b 0).trans ?_
  rw [measureReal_def, ← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin, show max b 0 = (m : ℝ) from rfl, ENNReal.ofReal_coe_nnreal]
  exact hk.le
end PolarBlowUp
/-! ### Section 3: Santaló Volume Functional and the Classical Santaló Point -/
section SantaloDefsAndConvexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- The extended-real **Santaló polar volume functional** $\Phi_K(x) = \mathrm{vol}((K -
x)^\circ)$. -/
def santaloExtendedVolume (K : ConvexBody E) (x : E) : ℝ≥0∞ :=
  volume (oneSidedPolar ((-x) +ᵥ (K : Set E)))
/-- Definitional unfolding of `ConvexBody.santaloExtendedVolume`. -/
theorem santaloExtendedVolume_def (K : ConvexBody E) (x : E) :
    K.santaloExtendedVolume x = volume (oneSidedPolar ((-x) +ᵥ (K : Set E))) := rfl
/-- Evaluating `santaloExtendedVolume` at `0` recovers `volume (oneSidedPolar K)`. -/
@[simp, grind =] theorem santaloExtendedVolume_zero (K : ConvexBody E) :
    K.santaloExtendedVolume 0 = volume (oneSidedPolar (K : Set E)) := by
  simp [santaloExtendedVolume_def]
/-- `K.santaloExtendedVolume x` is finite if and only if $x \in \mathrm{int}(K)$. -/
@[simp, grind =] theorem santaloExtendedVolume_lt_top_iff {K : ConvexBody E} {x : E} :
    K.santaloExtendedVolume x < ⊤ ↔ x ∈ interior (K : Set E) :=
  volume_oneSidedPolar_neg_vadd_lt_top_iff
/-- `K.santaloExtendedVolume x` is infinite if and only if $x \notin \mathrm{int}(K)$. -/
@[simp, grind =] theorem santaloExtendedVolume_eq_top_iff {K : ConvexBody E} {x : E} :
    K.santaloExtendedVolume x = ⊤ ↔ x ∉ interior (K : Set E) := by
  rw [← not_lt_top_iff, santaloExtendedVolume_lt_top_iff]
/-- Translation invariance of `santaloExtendedVolume`: $\Phi_{v + K}(v + x) = \Phi_K(x)$. -/
@[simp, grind =] theorem santaloExtendedVolume_vadd (v : E) (K : ConvexBody E) (x : E) :
    (v +ᵥ K).santaloExtendedVolume (v + x) = K.santaloExtendedVolume x := by
  rw [santaloExtendedVolume_def, santaloExtendedVolume_def, coe_vadd, vadd_vadd]; simp
/-- Reflection symmetry of `santaloExtendedVolume`: $\Phi_{-K}(x) = \Phi_K(-x)$. -/
@[simp, grind =] theorem santaloExtendedVolume_neg (K : ConvexBody E) (x : E) :
    (-K).santaloExtendedVolume x = K.santaloExtendedVolume (-x) := by
  rw [santaloExtendedVolume_def, santaloExtendedVolume_def, coe_neg]
  have hset : (-x) +ᵥ -(K : Set E) = -(x +ᵥ (K : Set E)) := by
    ext y; rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, Set.mem_neg, Set.mem_neg,
      mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
    exact ⟨fun h ↦ by convert h using 1; abel, fun h ↦ by convert h using 1; abel⟩
  rw [hset, neg_neg, oneSidedPolar_neg, Measure.measure_neg]
/-- The real-valued **Santaló polar volume functional**
$\varphi_K(x) = \mathrm{vol}_n((K - x)^\circ)$. -/
def santaloVolume (K : ConvexBody E) (x : E) : ℝ :=
  volume.real (oneSidedPolar ((-x) +ᵥ (K : Set E)))
/-- Definitional unfolding of `ConvexBody.santaloVolume`. -/
theorem santaloVolume_def (K : ConvexBody E) (x : E) :
    K.santaloVolume x = volume.real (oneSidedPolar ((-x) +ᵥ (K : Set E))) := rfl
/-- `K.santaloVolume x` equals `(K.santaloExtendedVolume x).toReal`. -/
theorem santaloVolume_eq_toReal (K : ConvexBody E) (x : E) :
    K.santaloVolume x = (K.santaloExtendedVolume x).toReal := rfl
/-- Evaluating `santaloVolume` at `0` recovers `volume.real (oneSidedPolar K)`. -/
@[simp, grind =] theorem santaloVolume_zero (K : ConvexBody E) :
    K.santaloVolume 0 = volume.real (oneSidedPolar (K : Set E)) := by simp [santaloVolume_def]
/-- Translation invariance of `santaloVolume`: $\varphi_{v + K}(v + x) = \varphi_K(x)$. -/
@[simp, grind =] theorem santaloVolume_vadd (v : E) (K : ConvexBody E) (x : E) :
    (v +ᵥ K).santaloVolume (v + x) = K.santaloVolume x := by
  rw [santaloVolume_eq_toReal, santaloVolume_eq_toReal, santaloExtendedVolume_vadd]
/-- Reflection symmetry of `santaloVolume`: $\varphi_{-K}(x) = \varphi_K(-x)$. -/
@[simp, grind =] theorem santaloVolume_neg (K : ConvexBody E) (x : E) :
    (-K).santaloVolume x = K.santaloVolume (-x) := by
  rw [santaloVolume_eq_toReal, santaloVolume_eq_toReal, santaloExtendedVolume_neg]
/-- For $x \in \mathrm{int}(K)$,
`ENNReal.ofReal (K.santaloVolume x) = K.santaloExtendedVolume x`. -/
theorem ofReal_santaloVolume {K : ConvexBody E} {x : E} (hx : x ∈ interior (K : Set E)) :
    ENNReal.ofReal (K.santaloVolume x) = K.santaloExtendedVolume x :=
  ENNReal.ofReal_toReal (santaloExtendedVolume_lt_top_iff.mpr hx).ne
/-- For $x \in \mathrm{int}(K)$, `K.santaloVolume x > 0`. -/
theorem santaloVolume_pos {K : ConvexBody E} {x : E} (hx : x ∈ interior (K : Set E)) :
    0 < K.santaloVolume x := by
  have h0 := zero_mem_interior_neg_vadd hx
  have hpos : 0 < volume (interior (((-x) +ᵥ K).polarBody h0 : Set E)) :=
    isOpen_interior.measure_pos volume ⟨0, ((-x) +ᵥ K).zero_mem_interior_polarBody h0⟩
  rw [santaloVolume_def, ← coe_vadd, ← ((-x) +ᵥ K).coe_polarBody h0]
  exact ENNReal.toReal_pos (hpos.trans_le (measure_mono interior_subset)).ne'
    (((-x) +ᵥ K).polarBody h0).isCompact.measure_lt_top.ne
private lemma santaloVolume_eq_toSphere [Nontrivial E] {K : ConvexBody E} {x : E}
    (hx : x ∈ interior (K : Set E)) :
    K.santaloVolume x = (finrank ℝ E : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1,
      (K.innerSupportFun (u : E) - ⟪x, (u : E)⟫)⁻¹ ^ finrank ℝ E ∂(volume : Measure E).toSphere :=
        by
  rw [santaloVolume_def, ← coe_vadd,
    volume_real_oneSidedPolar_eq_toSphere (zero_mem_interior_neg_vadd hx)]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [innerSupportFun_vadd, inner_neg_left, neg_add_eq_sub]
/-- **Continuity of the Santaló volume functional** on $\mathrm{int}(K)$. -/
theorem continuousOn_santaloVolume (K : ConvexBody E) :
    ContinuousOn K.santaloVolume (interior (K : Set E)) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact continuous_of_discreteTopology.continuousOn
  intro x₀ hx₀
  obtain ⟨δ, hδ, hball_sub, hgap⟩ := exists_closedBall_subset_and_lower_bound hx₀
  set n := finrank ℝ E; set μ := (volume : Measure E).toSphere
  let F : E → sphere (0 : E) 1 → ℝ := fun x u ↦ (K.innerSupportFun (u : E) - ⟪x, (u : E)⟫)⁻¹ ^ n
  have hcont_ball : ContinuousOn (fun x : E ↦ (n : ℝ)⁻¹ * ∫ u : sphere (0 : E) 1, F x u ∂μ)
      (ball x₀ δ) := by
    refine continuousOn_const.mul (continuousOn_of_dominated (bound := fun _ ↦ δ⁻¹ ^ n)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (integrable_const _) (ae_of_all _ fun u ↦ ?_))
    · exact ((((K.continuous_innerSupportFun.comp continuous_subtype_val).sub
        (continuous_const.inner continuous_subtype_val)).inv₀ fun u ↦
          (lt_of_lt_of_le hδ (hgap x hx u)).ne').pow n).aestronglyMeasurable
    · refine ae_of_all _ fun u ↦ ?_
      have hg := hgap x hx u
      rw [Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (hδ.trans_le hg).le) n)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hδ.trans_le hg).le) (inv_anti₀ hδ hg) n
    · exact (((continuousOn_const.sub (continuous_id.inner continuous_const).continuousOn).inv₀
        fun x hx ↦ (lt_of_lt_of_le hδ (hgap x hx u)).ne').pow n)
  have heq : EqOn K.santaloVolume (fun x ↦ (n : ℝ)⁻¹ * ∫ u, F x u ∂μ) (ball x₀ δ) :=
    fun x hx ↦ santaloVolume_eq_toSphere (hball_sub
      (Metric.closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx)))
  exact ((hcont_ball.congr heq).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ)))
    |>.continuousWithinAt
/-- **Strict convexity of the Santaló volume functional** on $\mathrm{int}(K)$. -/
theorem strictConvexOn_santaloVolume (K : ConvexBody E) :
    StrictConvexOn ℝ (interior (K : Set E)) K.santaloVolume := by
  refine ⟨K.convex.interior, fun x₁ hx₁ x₂ hx₂ hne a b ha hb hab ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact absurd (Subsingleton.elim x₁ x₂) hne
  set n := finrank ℝ E; set μ := (volume : Measure E).toSphere
  have hn_pos : 0 < n := finrank_pos
  have hx_comb : a • x₁ + b • x₂ ∈ interior (K : Set E) :=
    K.convex.interior hx₁ hx₂ ha.le hb.le hab
  rw [santaloVolume_eq_toSphere hx_comb, santaloVolume_eq_toSphere hx₁,
    santaloVolume_eq_toSphere hx₂, smul_eq_mul, smul_eq_mul]
  have hsc : StrictConvexOn ℝ (Ioi (0 : ℝ)) (fun t : ℝ ↦ t ^ (-(n : ℤ))) :=
    strictConvexOn_zpow (by omega) (by omega)
  have hzpow (t : ℝ) : t⁻¹ ^ n = t ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
  let g₁ : sphere (0 : E) 1 → ℝ := fun u ↦ (K.innerSupportFun (u : E) - ⟪x₁, (u : E)⟫)⁻¹ ^ n
  let g₂ : sphere (0 : E) 1 → ℝ := fun u ↦ (K.innerSupportFun (u : E) - ⟪x₂, (u : E)⟫)⁻¹ ^ n
  let g : sphere (0 : E) 1 → ℝ := fun u ↦
    (K.innerSupportFun (u : E) - ⟪a • x₁ + b • x₂, (u : E)⟫)⁻¹ ^ n
  have hpos_gap {z : E} (hz : z ∈ interior (K : Set E)) (u : sphere (0 : E) 1) :
      0 < K.innerSupportFun (u : E) - ⟪z, (u : E)⟫ := by
    have h := ((-z +ᵥ K).innerSupportFun_pos_iff (zero_mem_interior_neg_vadd hz)).mpr
      (ne_zero_of_mem_sphere one_ne_zero u)
    rwa [innerSupportFun_vadd, inner_neg_left, neg_add_eq_sub] at h
  have hg_cont {z : E} (hz : z ∈ interior (K : Set E)) :
      Continuous fun u : sphere (0 : E) 1 ↦ (K.innerSupportFun (u : E) - ⟪z, (u : E)⟫)⁻¹ ^ n :=
    (((K.continuous_innerSupportFun.comp continuous_subtype_val).sub
      (continuous_const.inner continuous_subtype_val)).inv₀ fun u ↦ (hpos_gap hz u).ne').pow n
  have hcomb_gap (u : sphere (0 : E) 1) : K.innerSupportFun (u : E) - ⟪a • x₁ + b • x₂, (u : E)⟫ =
        a * (K.innerSupportFun (u : E) - ⟪x₁, (u : E)⟫) +
          b * (K.innerSupportFun (u : E) - ⟪x₂, (u : E)⟫) := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    calc K.innerSupportFun (u : E) - (a * ⟪x₁, (u : E)⟫ + b * ⟪x₂, (u : E)⟫)
        = (a + b) * K.innerSupportFun (u : E) - (a * ⟪x₁, (u : E)⟫ + b * ⟪x₂, (u : E)⟫) := by
          rw [hab, one_mul]
      _ = _ := by ring
  have hg_le (u : sphere (0 : E) 1) : g u ≤ a * g₁ u + b * g₂ u := by
    dsimp only [g, g₁, g₂]; rw [hcomb_gap u, hzpow, hzpow, hzpow]
    exact hsc.convexOn.2 (hpos_gap hx₁ u) (hpos_gap hx₂ u) ha.le hb.le hab
  let u₀ : sphere (0 : E) 1 := ⟨‖x₁ - x₂‖⁻¹ • (x₁ - x₂),
    mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (sub_ne_zero.mpr hne))⟩
  have hg_lt : g u₀ < a * g₁ u₀ + b * g₂ u₀ := by
    have ht_ne : K.innerSupportFun (u₀ : E) - ⟪x₁, (u₀ : E)⟫ ≠
        K.innerSupportFun (u₀ : E) - ⟪x₂, (u₀ : E)⟫ := fun heq ↦ by
      have hsub0 : ⟪x₁ - x₂, (u₀ : E)⟫ = 0 := by rw [inner_sub_left]; linarith
      have hn0 : ‖x₁ - x₂‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
      rw [show (u₀ : E) = ‖x₁ - x₂‖⁻¹ • (x₁ - x₂) from rfl, real_inner_smul_right,
        real_inner_self_eq_norm_sq, sq, inv_mul_cancel_left₀ hn0] at hsub0
      exact hn0 hsub0
    dsimp only [g, g₁, g₂]; rw [hcomb_gap u₀, hzpow, hzpow, hzpow]
    exact hsc.2 (hpos_gap hx₁ u₀) (hpos_gap hx₂ u₀) ht_ne ha hb hab
  have hcont_g : Continuous g := hg_cont hx_comb
  have hcont_rhs : Continuous (fun u ↦ a * g₁ u + b * g₂ u) :=
    (continuous_const.mul (hg_cont hx₁)).add (continuous_const.mul (hg_cont hx₂))
  have hint_g : Integrable g μ :=
    hcont_g.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g₁ : Integrable g₁ μ :=
    (hg_cont hx₁).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_g₂ : Integrable g₂ μ :=
    (hg_cont hx₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun u ↦ a * g₁ u + b * g₂ u) μ :=
    (hint_g₁.const_mul a).add (hint_g₂.const_mul b)
  set δ := (a * g₁ u₀ + b * g₂ u₀ - g u₀) / 2
  set U := {u : sphere (0 : E) 1 | δ < a * g₁ u + b * g₂ u - g u}
  have hUo : IsOpen U := isOpen_lt continuous_const (hcont_rhs.sub hcont_g)
  have hU_pos : 0 < μ.real U := ENNReal.toReal_pos
    (hUo.measure_pos μ ⟨u₀, by dsimp [U, δ]; linarith⟩).ne' (measure_ne_top _ _)
  have h1 : δ * μ.real U ≤ ∫ u in U, (a * g₁ u + b * g₂ u - g u) ∂μ := by
    simpa [smul_eq_mul, mul_comm] using setIntegral_mono_on
      (integrableOn_const (measure_ne_top _ _)) (hint_rhs.sub hint_g).integrableOn
      hUo.measurableSet fun _ (hu : δ < _) ↦ hu.le
  have hdiff_pos : 0 < ∫ u, (a * g₁ u + b * g₂ u - g u) ∂μ :=
    (mul_pos (half_pos (sub_pos.mpr hg_lt)) hU_pos).trans_le
      (h1.trans (setIntegral_le_integral (hint_rhs.sub hint_g)
        (ae_of_all _ fun u ↦ sub_nonneg.mpr (hg_le u))))
  rw [integral_sub hint_rhs hint_g, integral_add (hint_g₁.const_mul a) (hint_g₂.const_mul b),
    integral_const_mul, integral_const_mul] at hdiff_pos
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hn_pos)
  calc (n : ℝ)⁻¹ * ∫ u, g u ∂μ
      < (n : ℝ)⁻¹ * (a * ∫ u, g₁ u ∂μ + b * ∫ u, g₂ u ∂μ) :=
        mul_lt_mul_of_pos_left (by linarith) hinv_pos
    _ = a * ((n : ℝ)⁻¹ * ∫ u, g₁ u ∂μ) + b * ((n : ℝ)⁻¹ * ∫ u, g₂ u ∂μ) := by ring
/-- Convexity of `ConvexBody.santaloVolume` on $\mathrm{int}(K)$. -/
theorem convexOn_santaloVolume (K : ConvexBody E) :
    ConvexOn ℝ (interior (K : Set E)) K.santaloVolume := (strictConvexOn_santaloVolume K).convexOn
/-- **Boundary blow-up of the Santaló volume functional**: if $x_k \in \mathrm{int}(K)$ converges
to $x_0 \in \partial K$, then $\varphi_K(x_k) \to +\infty$. -/
theorem tendsto_santaloVolume_atTop_of_mem_frontier {K : ConvexBody E} {x : ℕ → E} {x₀ : E}
    (hx : ∀ k, x k ∈ interior (K : Set E)) (hlim : Tendsto x atTop (𝓝 x₀))
    (hx₀ : x₀ ∈ frontier (K : Set E)) :
    Tendsto (fun k ↦ K.santaloVolume (x k)) atTop atTop := by
  have hB_lim : Tendsto (fun k ↦ ((-x k) +ᵥ K : ConvexBody E)) atTop
      (𝓝 ((-x₀) +ᵥ K : ConvexBody E)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero_norm' (Eventually.of_forall fun k ↦ ?_)
      (tendsto_iff_dist_tendsto_zero.mp hlim)
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, dist_eq_sSup_closedBall_abs_supportFun_sub]
    refine csSup_le ((nonempty_closedBall.mpr zero_le_one).image _) ?_
    rintro _ ⟨f, hf, rfl⟩; dsimp only
    have hsup (z : E) : (z +ᵥ K).supportFun f = f z + K.supportFun f := by
      let u := (toDual ℝ E).symm f
      have hfu : toDual ℝ E u = f := (toDual ℝ E).apply_symm_apply f
      rw [← hfu, ← innerSupportFun_eq_supportFun_toDual,
        ← innerSupportFun_eq_supportFun_toDual, innerSupportFun_vadd, real_inner_comm]; rfl
    rw [hsup, hsup, add_sub_add_right_eq_sub, ← map_sub, neg_sub_neg]
    exact (f.le_opNorm _).trans ((mul_le_mul (mem_closedBall_zero_iff.mp hf)
      (by rw [dist_comm, dist_eq_norm]) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  have h0_front : (0 : E) ∈ frontier (((-x₀) +ᵥ K : ConvexBody E) : Set E) := by
    rw [coe_vadd, frontier_vadd_set, mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, add_zero]
    exact hx₀
  exact tendsto_volume_real_oneSidedPolar_atTop_of_zero_mem_frontier
    (fun k ↦ zero_mem_interior_neg_vadd (hx k)) hB_lim h0_front
/-- **Existence and uniqueness of the Santaló point**: there exists a unique $s \in \mathrm{int}(K)$
minimizing `K.santaloVolume` over $\mathrm{int}(K)$. -/
theorem existsUnique_santaloPoint (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    ∃! s : E, s ∈ interior (K : Set E) ∧
      ∀ x ∈ interior (K : Set E), K.santaloVolume s ≤ K.santaloVolume x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · obtain ⟨x₀, hx₀⟩ := hK
    exact ⟨x₀, ⟨hx₀, fun x _ ↦ by rw [Subsingleton.elim x x₀]⟩, fun y _ ↦ Subsingleton.elim y x₀⟩
  obtain ⟨x₀, hx₀⟩ := hK
  set S : Set E := {x ∈ interior (K : Set E) | K.santaloVolume x ≤ K.santaloVolume x₀}
  have hx₀_S : x₀ ∈ S := ⟨hx₀, le_rfl⟩
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]; intro x hx_cl
    obtain ⟨y, hy_S, hy_lim⟩ := mem_closure_iff_seq_limit.mp hx_cl
    have hx_K : x ∈ (K : Set E) :=
      K.isClosed.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ interior_subset (hy_S k).1)
    have hx_int : x ∈ interior (K : Set E) := by
      by_contra hnot
      have hblow := tendsto_santaloVolume_atTop_of_mem_frontier
        (fun k ↦ (hy_S k).1) hy_lim ⟨subset_closure hx_K, hnot⟩
      obtain ⟨k, hk⟩ := (Filter.tendsto_atTop.mp hblow (K.santaloVolume x₀ + 1)).exists
      linarith [(hy_S k).2]
    have hval_lim := (K.continuousOn_santaloVolume.continuousAt
      (isOpen_interior.mem_nhds hx_int)).tendsto.comp hy_lim
    exact ⟨hx_int, le_of_tendsto hval_lim (Eventually.of_forall fun k ↦ (hy_S k).2)⟩
  have hS_comp : IsCompact S := K.isCompact.of_isClosed_subset hS_closed fun _ hx ↦ interior_subset
    hx.1
  obtain ⟨s, hs_S, hs_min⟩ :=
    hS_comp.exists_isMinOn ⟨x₀, hx₀_S⟩ (K.continuousOn_santaloVolume.mono fun _ hx ↦ hx.1)
  have hs_all : ∀ x ∈ interior (K : Set E), K.santaloVolume s ≤ K.santaloVolume x := fun x hx ↦
    if hxS : K.santaloVolume x ≤ K.santaloVolume x₀ then hs_min ⟨hx, hxS⟩
    else (hs_min hx₀_S).trans (not_le.mp hxS).le
  refine ⟨s, ⟨hs_S.1, hs_all⟩, fun s' ⟨hs'_int, hs'_all⟩ ↦ ?_⟩
  by_contra hne
  have hmid := (K.strictConvexOn_santaloVolume).2 hs'_int hs_S.1 hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have hmid_int : (1 / 2 : ℝ) • s' + (1 / 2 : ℝ) • s ∈ interior (K : Set E) :=
    K.convex.interior hs'_int hs_S.1 (by norm_num) (by norm_num) (by norm_num)
  have heq_val : K.santaloVolume s' = K.santaloVolume s :=
    le_antisymm (hs'_all s hs_S.1) (hs_all s' hs'_int)
  simp only [smul_eq_mul] at hmid; linarith [hs_all _ hmid_int]
/-- The **classical Santaló point** $s(K) \in \mathrm{int}(K)$ of a convex body $K \subseteq E$
with nonempty interior. -/
def santaloPoint (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) : E :=
  (K.existsUnique_santaloPoint hK).choose
/-- Definitional unfolding of `ConvexBody.santaloPoint`. -/
theorem santaloPoint_def (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    K.santaloPoint hK = (K.existsUnique_santaloPoint hK).choose := rfl
/-- The Santaló point lies in $\mathrm{int}(K)$. -/
theorem santaloPoint_mem_interior (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    K.santaloPoint hK ∈ interior (K : Set E) := (K.existsUnique_santaloPoint hK).choose_spec.1.1
/-- `K.santaloPoint hK` minimizes `K.santaloVolume` over all $x \in \mathrm{int}(K)$. -/
theorem santaloVolume_santaloPoint_le (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {x : E} (hx : x ∈ interior (K : Set E)) :
    K.santaloVolume (K.santaloPoint hK) ≤ K.santaloVolume x :=
  (K.existsUnique_santaloPoint hK).choose_spec.1.2 x hx
/-- Strict optimality of `K.santaloPoint hK` on $\mathrm{int}(K)$. -/
theorem santaloVolume_santaloPoint_lt (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty)
    {x : E} (hx : x ∈ interior (K : Set E)) (hne : x ≠ K.santaloPoint hK) :
    K.santaloVolume (K.santaloPoint hK) < K.santaloVolume x :=
  lt_of_le_of_ne (K.santaloVolume_santaloPoint_le hK hx) fun heq ↦ hne <|
    (K.existsUnique_santaloPoint hK).choose_spec.2 x
      ⟨hx, fun _ hy ↦ heq.symm.le.trans (K.santaloVolume_santaloPoint_le hK hy)⟩
/-- Characterization of `K.santaloPoint hK` as the unique interior minimizer of `santaloVolume`. -/
theorem eq_santaloPoint_iff_forall_santaloVolume_le (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) {x : E} (hx : x ∈ interior (K : Set E)) :
    x = K.santaloPoint hK ↔ ∀ y ∈ interior (K : Set E), K.santaloVolume x ≤ K.santaloVolume y :=
  ⟨by rintro rfl; exact fun _ hy ↦ K.santaloVolume_santaloPoint_le hK hy,
    fun hall ↦ (K.existsUnique_santaloPoint hK).choose_spec.2 x ⟨hx, hall⟩⟩
end SantaloDefsAndConvexity
/-! ### Section 4: Directional Derivative, Barycenter Criterion, Symmetry, and Equivariance -/
section SantaloCalculusAndEquivariance
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- **Directional derivative of the Santaló volume functional** at $x \in \mathrm{int}(K)$ along
$v \in E$. -/
theorem hasDerivAt_santaloVolume (K : ConvexBody E) {x : E} (hx : x ∈ interior (K : Set E))
    (v : E) : HasDerivAt (fun t : ℝ ↦ K.santaloVolume (x + t • v)) (((finrank ℝ E : ℝ) + 1) *
        ⟪v, ∫ y in oneSidedPolar ((-x) +ᵥ (K : Set E)), y⟫) 0 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hconst : (fun t : ℝ ↦ K.santaloVolume (x + t • v)) = fun _ ↦ K.santaloVolume x :=
      funext fun t ↦ by rw [Subsingleton.elim (x + t • v) x]
    rw [hconst, Subsingleton.elim v 0, inner_zero_left, mul_zero]; exact hasDerivAt_const 0 _
  set n := finrank ℝ E; set μ := (volume : Measure E).toSphere
  have hn_pos : 0 < n := finrank_pos
  obtain ⟨δ, hδ, hball_sub, _⟩ := exists_closedBall_subset_and_lower_bound hx
  have h2δ (u : sphere (0 : E) 1) : 2 * δ ≤ K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ := by
    have hmem : x + (2 * δ) • (u : E) ∈ (K : Set E) := interior_subset <| hball_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), norm_eq_of_mem_sphere u, mul_one]
    have hin := K.inner_le_innerSupportFun (u : E) hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, mul_one] at hin; linarith
  set ε : ℝ := δ / (‖v‖ + 1)
  have hε : 0 < ε := by positivity
  have htv_lt {t : ℝ} (ht : t ∈ ball (0 : ℝ) ε) : |t| * ‖v‖ < δ := by
    have ht' : |t| < ε := by simpa [mem_ball, Real.dist_eq] using ht
    exact (mul_le_mul_of_nonneg_right ht'.le (norm_nonneg v)).trans_lt
      (by simp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; linarith)
  let F : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦
    (K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ - t * ⟪v, (u : E)⟫)⁻¹ ^ n
  let F' : ℝ → sphere (0 : E) 1 → ℝ := fun t u ↦
    (n : ℝ) * (K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ - t * ⟪v, (u : E)⟫)⁻¹ ^ (n + 1) * ⟪v, (u :
      E)⟫
  have hden_ge {t : ℝ} (ht : t ∈ ball (0 : ℝ) ε) (u : sphere (0 : E) 1) :
      δ ≤ K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ - t * ⟪v, (u : E)⟫ := by
    have htv : |t * ⟪v, (u : E)⟫| ≤ |t| * ‖v‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((abs_real_inner_le_norm v (u : E)).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one]))
        (abs_nonneg t)
    linarith [h2δ u, le_abs_self (t * ⟪v, (u : E)⟫), (htv_lt ht).le]
  have hbase_cont (t : ℝ) : Continuous fun u : sphere (0 : E) 1 ↦
      K.innerSupportFun (u : E) - ⟪x, (u : E)⟫ - t * ⟪v, (u : E)⟫ :=
    ((K.continuous_innerSupportFun.comp continuous_subtype_val).sub
      (continuous_const.inner continuous_subtype_val)).sub
      (continuous_const.mul (continuous_const.inner continuous_subtype_val))
  have hF_cont {t : ℝ} (ht : t ∈ ball (0 : ℝ) ε) : Continuous (F t) :=
    ((hbase_cont t).inv₀ fun u ↦ (lt_of_lt_of_le hδ (hden_ge ht u)).ne').pow n
  have hF'0_cont : Continuous (F' 0) := (continuous_const.mul (((hbase_cont 0).inv₀ fun u ↦
      (lt_of_lt_of_le hδ (hden_ge (mem_ball_self hε) u)).ne').pow (n + 1))).mul
      (continuous_const.inner continuous_subtype_val)
  have hpt_deriv (u : sphere (0 : E) 1) (t : ℝ) (ht : t ∈ ball (0 : ℝ) ε) :
      HasDerivAt (fun s ↦ F s u) (F' t u) t := by
    set a₀ := K.innerSupportFun (u : E) - ⟪x, (u : E)⟫; set b := ⟪v, (u : E)⟫
    have hpos : 0 < a₀ - t * b := lt_of_lt_of_le hδ (hden_ge ht u)
    have hd1 : HasDerivAt (fun s : ℝ ↦ a₀ - s * b) (-b) t := by
      simpa using ((hasDerivAt_id t).mul_const b).const_sub a₀
    refine ((hd1.inv hpos.ne').pow n).congr_deriv ?_; dsimp only [F']
    have hsq : -(-b) / (a₀ - t * b) ^ 2 = ((a₀ - t * b)⁻¹) ^ 2 * b := by
      rw [neg_neg, inv_pow, div_eq_inv_mul]
    change (n : ℝ) * (a₀ - t * b)⁻¹ ^ (n - 1) * (-(-b) / (a₀ - t * b) ^ 2) =
      (n : ℝ) * (a₀ - t * b)⁻¹ ^ (n + 1) * b
    rw [hsq, mul_assoc ((n : ℝ)), ← mul_assoc ((a₀ - t * b)⁻¹ ^ (n - 1)), ← pow_add,
      show n - 1 + 2 = n + 1 by omega, ← mul_assoc]
  have hnhds : ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := isOpen_ball.mem_nhds (mem_ball_self hε)
  have hdom := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := F) (F' := F') (bound := fun _ ↦ (n : ℝ) * δ⁻¹ ^ (n + 1) * ‖v‖) hnhds
    (eventually_of_mem hnhds fun t ht ↦ (hF_cont ht).aestronglyMeasurable)
    ((hF_cont (mem_ball_self hε)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    hF'0_cont.aestronglyMeasurable
    (ae_of_all _ fun u t ht ↦ by
      dsimp only [F']
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n),
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr (hδ.trans_le (hden_ge ht u)).le) (n + 1)),
        Real.norm_eq_abs]
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr (hδ.trans_le (hden_ge ht u)).le)
          (inv_anti₀ hδ (hden_ge ht u)) (n + 1)) (Nat.cast_nonneg n))
        ((abs_real_inner_le_norm v (u : E)).trans_eq (by rw [norm_eq_of_mem_sphere u, mul_one]))
        (abs_nonneg _) (by positivity))
    (integrable_const _) (ae_of_all _ hpt_deriv)).2
  have heq_loc : (fun t : ℝ ↦ (n : ℝ)⁻¹ * ∫ u, F t u ∂μ) =ᶠ[𝓝 0]
      fun t : ℝ ↦ K.santaloVolume (x + t • v) := by
    filter_upwards [hnhds] with t ht
    have hxtv_int : x + t • v ∈ interior (K : Set E) := hball_sub <| by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      linarith [htv_lt ht]
    rw [santaloVolume_eq_toSphere hxtv_int]; congr 1
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only [F]; rw [inner_add_left, real_inner_smul_left, sub_sub]
  have hval : (n : ℝ)⁻¹ * ∫ u, F' 0 u ∂μ =
      ((n : ℝ) + 1) * ⟪v, ∫ y in oneSidedPolar ((-x) +ᵥ (K : Set E)), y⟫ := by
    have h0_int := zero_mem_interior_neg_vadd hx
    have hmom := setIntegral_id_oneSidedPolar_eq_toSphere h0_int; rw [coe_vadd] at hmom
    have hF'0 : (fun u : sphere (0 : E) 1 ↦ F' 0 u) = fun u : sphere (0 : E) 1 ↦
        (n : ℝ) * ⟪v, (((-x +ᵥ K).innerSupportFun (u : E))⁻¹ ^ (n + 1)) • (u : E)⟫ := by
      ext u; dsimp only [F']
      rw [zero_mul, sub_zero, innerSupportFun_vadd, inner_neg_left, neg_add_eq_sub,
        real_inner_smul_right, mul_assoc]
    rw [hF'0, integral_const_mul, ← mul_assoc,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), one_mul]
    have hcont_vec : Continuous fun u : sphere (0 : E) 1 ↦
        (((-x +ᵥ K).innerSupportFun (u : E))⁻¹ ^ (n + 1)) • (u : E) :=
      (((((-x +ᵥ K).continuous_innerSupportFun.comp continuous_subtype_val).inv₀ fun u ↦
        (((-x +ᵥ K).innerSupportFun_pos_iff h0_int).mpr
          (ne_zero_of_mem_sphere one_ne_zero u)).ne').pow (n + 1)).smul continuous_subtype_val)
    have hcomm := (innerSL ℝ v).integral_comp_comm (μ := μ)
      (hcont_vec.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp only [innerSL_apply_apply] at hcomm; rw [hmom, inner_smul_right, ← mul_assoc,
      mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0), one_mul,
      show finrank ℝ E = n from rfl, show (volume : Measure E).toSphere = μ from rfl]
    exact hcomm
  exact ((hdom.const_mul (n : ℝ)⁻¹).congr_of_eventuallyEq heq_loc.symm).congr_deriv hval
/-- **Barycenter criterion for the Santaló point**: $x \in \mathrm{int}(K)$ equals
`K.santaloPoint hK` iff $\int_{(K - x)^\circ} y\,dy = 0$. -/
theorem eq_santaloPoint_iff_setIntegral_eq_zero (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) {x : E} (hx : x ∈ interior (K : Set E)) :
    x = K.santaloPoint hK ↔ ∫ y in oneSidedPolar ((-x) +ᵥ (K : Set E)), y = 0 := by
  constructor
  · rintro rfl
    set m : E := ∫ y in oneSidedPolar ((-(K.santaloPoint hK)) +ᵥ (K : Set E)), y
    have hmin : IsLocalMin (fun t : ℝ ↦ K.santaloVolume (K.santaloPoint hK + t • m)) 0 := by
      have hopen : IsOpen ((fun t : ℝ ↦ K.santaloPoint hK + t • m) ⁻¹' interior (K : Set E)) :=
        isOpen_interior.preimage (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [hopen.mem_nhds (by simpa using K.santaloPoint_mem_interior hK)] with t ht
      simpa using K.santaloVolume_santaloPoint_le hK ht
    have hderiv0 := hmin.hasDerivAt_eq_zero (K.hasDerivAt_santaloVolume
      (K.santaloPoint_mem_interior hK) m)
    exact inner_self_eq_zero.mp
      ((mul_eq_zero.mp hderiv0).resolve_left (by positivity : (finrank ℝ E : ℝ) + 1 ≠ 0))
  · intro hzero
    rw [K.eq_santaloPoint_iff_forall_santaloVolume_le hK hx]; intro y hy
    let φ : ℝ → ℝ := fun t ↦ K.santaloVolume (x + t • (y - x))
    have hd0 : HasDerivAt φ 0 0 := by simpa [φ, hzero] using K.hasDerivAt_santaloVolume hx (y - x)
    have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ • (φ (0 + t) - φ 0) ≤ φ 1 - φ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by module
      have hconv := K.convexOn_santaloVolume.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have hφt : φ t ≤ (1 - t) * φ 0 + t * φ 1 := by simpa [φ, hcomb] using hconv
      rw [zero_add, smul_eq_mul, inv_mul_le_iff₀ ht.1]; linarith
    have hge0 : 0 ≤ φ 1 - φ 0 := le_of_tendsto hd0.tendsto_slope_zero_right hslope_le
    have hφ0 : φ 0 = K.santaloVolume x := by simp [φ]
    have hφ1 : φ 1 = K.santaloVolume y := by simp [φ]
    linarith
/-- **Centroid criterion for the Santaló point**: $x \in \mathrm{int}(K)$ equals `K.santaloPoint hK`
iff `Convex.centroid ((K - x)°) = 0`. -/
theorem eq_santaloPoint_iff_centroid_eq_zero (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) {x : E} (hx : x ∈ interior (K : Set E)) :
    x = K.santaloPoint hK ↔ Convex.centroid (oneSidedPolar ((-x) +ᵥ (K : Set E))) = 0 := by
  rw [K.eq_santaloPoint_iff_setIntegral_eq_zero hK hx, Convex.centroid_def, ← santaloVolume_def,
    smul_eq_zero_iff_right (inv_ne_zero (K.santaloVolume_pos hx).ne')]
/-- The first moment of $(K - s(K))^\circ$ vanishes. -/
@[simp] theorem setIntegral_oneSidedPolar_santaloPoint (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    ∫ y in oneSidedPolar ((-(K.santaloPoint hK)) +ᵥ (K : Set E)), y = 0 :=
  (K.eq_santaloPoint_iff_setIntegral_eq_zero hK (K.santaloPoint_mem_interior hK)).mp rfl
/-- The Euclidean centroid of $(K - s(K))^\circ$ vanishes. -/
@[simp] theorem centroid_oneSidedPolar_santaloPoint (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    Convex.centroid (oneSidedPolar ((-(K.santaloPoint hK)) +ᵥ (K : Set E))) = 0 :=
  (K.eq_santaloPoint_iff_centroid_eq_zero hK (K.santaloPoint_mem_interior hK)).mp rfl
/-- **Origin-symmetric Santaló point**: if $K = -K$ has nonempty interior, then $s(K) = 0$. -/
theorem IsOriginSymmetric.santaloPoint_eq_zero {K : ConvexBody E}
    (hSym : K.IsOriginSymmetric) (hK : (interior (K : Set E)).Nonempty) :
    K.santaloPoint hK = 0 := by
  symm
  rw [K.eq_santaloPoint_iff_setIntegral_eq_zero hK (hSym.zero_mem_interior hK), neg_zero, zero_vadd]
  set S := oneSidedPolar (K : Set E)
  have hS_sym : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' S = S := by
    have himg : (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) '' S = -S := by ext y; simp
    rw [himg, ← oneSidedPolar_neg, hSym.neg_coe]
  have hneg := Convex.setIntegral_image_linearIsometryEquiv
    (LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E) S
  rw [hS_sym, LinearIsometryEquiv.coe_neg] at hneg; dsimp only [Pi.neg_apply] at hneg
  exact (smul_eq_zero.mp (show (2 : ℝ) • ∫ x in S, x = 0 by
    rw [two_smul]; nth_rw 1 [hneg]; exact neg_add_cancel _)).resolve_left two_ne_zero
/-- For an origin-symmetric body $K$ with nonempty interior,
$\varphi_K(s(K)) = \mathrm{vol}_n(K^\circ)$. -/
theorem IsOriginSymmetric.santaloVolume_santaloPoint {K : ConvexBody E}
    (hSym : K.IsOriginSymmetric) (hK : (interior (K : Set E)).Nonempty) :
    K.santaloVolume (K.santaloPoint hK) = volume.real (oneSidedPolar (K : Set E)) := by
  rw [hSym.santaloPoint_eq_zero hK, santaloVolume_zero]
/-- Translation equivariance of `ConvexBody.santaloPoint`: $s(v + K) = v + s(K)$. -/
@[simp, grind =] theorem santaloPoint_vadd (v : E) (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (v +ᵥ K).santaloPoint (by rw [coe_vadd, interior_vadd_set]; exact hK.image _) =
      v + K.santaloPoint hK := by
  symm
  have hs_int : v + K.santaloPoint hK ∈ interior ((v +ᵥ K : ConvexBody E) : Set E) := by
    rw [coe_vadd, interior_vadd_set]; exact ⟨K.santaloPoint hK, K.santaloPoint_mem_interior hK, rfl⟩
  rw [(v +ᵥ K).eq_santaloPoint_iff_forall_santaloVolume_le _ hs_int]
  intro y hy; rw [coe_vadd, interior_vadd_set] at hy; obtain ⟨x, hx, rfl⟩ := hy
  change (v +ᵥ K).santaloVolume (v + K.santaloPoint hK) ≤ (v +ᵥ K).santaloVolume (v + x)
  rw [santaloVolume_vadd, santaloVolume_vadd]; exact K.santaloVolume_santaloPoint_le hK hx
/-- Negation equivariance of `ConvexBody.santaloPoint`: $s(-K) = -s(K)$. -/
@[simp, grind =] theorem santaloPoint_neg (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (-K).santaloPoint (by rw [coe_neg, interior_neg_set]; exact hK.neg) = -K.santaloPoint hK := by
  symm
  have hs_int : -K.santaloPoint hK ∈ interior ((-K : ConvexBody E) : Set E) := by
    rw [coe_neg, interior_neg_set]; exact neg_mem_neg.mpr (K.santaloPoint_mem_interior hK)
  rw [(-K).eq_santaloPoint_iff_forall_santaloVolume_le _ hs_int]
  intro y hy; rw [coe_neg, interior_neg_set] at hy
  rw [santaloVolume_neg, santaloVolume_neg, neg_neg]
  exact K.santaloVolume_santaloPoint_le hK (Set.mem_neg.mp hy)
/-- `GL(E)` transformation law for `ConvexBody.santaloExtendedVolume`. -/
theorem santaloExtendedVolume_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (x : E) : (K.map T.toContinuousLinearMap).santaloExtendedVolume (T x) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ * K.santaloExtendedVolume x := by
  let T_adj : E ≃L[ℝ] E :=
    { toFun := T.toContinuousLinearMap.adjoint, invFun := T.symm.toContinuousLinearMap.adjoint
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun u ↦ ext_inner_right ℝ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
      right_inv := fun u ↦ ext_inner_right ℝ fun w ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]; simp
      continuous_toFun := T.toContinuousLinearMap.adjoint.continuous
      continuous_invFun := T.symm.toContinuousLinearMap.adjoint.continuous }
  have hshift : -(T x) +ᵥ ((K.map T.toContinuousLinearMap : ConvexBody E) : Set E) =
      T '' ((-x) +ᵥ (K : Set E)) := by
    rw [coe_map]; exact neg_apply_vadd_image T.toContinuousLinearMap x (K : Set E)
  have hpolar : oneSidedPolar (T '' ((-x) +ᵥ (K : Set E))) =
      T_adj ⁻¹' oneSidedPolar ((-x) +ᵥ (K : Set E)) := by
    ext y; simp only [mem_oneSidedPolar, mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, mem_preimage]
    refine forall₂_congr fun w _ ↦ ?_
    change ⟪T.toContinuousLinearMap w, y⟫ ≤ 1 ↔ ⟪w, T.toContinuousLinearMap.adjoint y⟫ ≤ 1
    rw [ContinuousLinearMap.adjoint_inner_right]
  have hdet_adj : LinearMap.det (T_adj.symm : E →ₗ[ℝ] E) = (LinearMap.det (T : E →ₗ[ℝ] E))⁻¹ := by
    let b := stdOrthonormalBasis ℝ E
    have hadj : (T_adj.symm : E →ₗ[ℝ] E) = LinearMap.adjoint (T.symm : E →ₗ[ℝ] E) :=
      (LinearMap.eq_adjoint_iff _ _).mpr fun u w ↦
        ContinuousLinearMap.adjoint_inner_left T.symm.toContinuousLinearMap w u
    rw [← LinearMap.det_toMatrix b.toBasis, hadj, LinearMap.toMatrix_adjoint b b,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix b.toBasis]
    exact eq_inv_of_mul_eq_one_right (det_mul_det_symm_eq_one T)
  rw [santaloExtendedVolume_def, santaloExtendedVolume_def, hshift, hpolar,
    Measure.addHaar_preimage_continuousLinearEquiv volume T_adj, hdet_adj, abs_inv]
/-- `GL(E)` transformation law for `ConvexBody.santaloVolume`. -/
theorem santaloVolume_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (K : ConvexBody E) (x : E) :
    (K.map T.toContinuousLinearMap).santaloVolume (T x) =
      |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ * K.santaloVolume x := by
  rw [santaloVolume_eq_toReal, santaloVolume_eq_toReal,
    santaloExtendedVolume_map_continuousLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (abs_nonneg _))]
/-- `GL(E)` equivariance of `ConvexBody.santaloPoint`: $s(T(K)) = T(s(K))$. -/
theorem santaloPoint_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (K.map T.toContinuousLinearMap).santaloPoint (by
      rw [interior_map_equiv]; exact hK.image _) = T (K.santaloPoint hK) := by
  symm
  have hs_int : T (K.santaloPoint hK) ∈
      interior ((K.map T.toContinuousLinearMap : ConvexBody E) : Set E) := by
    rw [interior_map_equiv]; exact ⟨K.santaloPoint hK, K.santaloPoint_mem_interior hK, rfl⟩
  rw [(K.map T.toContinuousLinearMap).eq_santaloPoint_iff_forall_santaloVolume_le _ hs_int]
  intro y hy; rw [interior_map_equiv] at hy; obtain ⟨x, hx, rfl⟩ := hy
  rw [santaloVolume_map_continuousLinearEquiv, santaloVolume_map_continuousLinearEquiv]
  exact mul_le_mul_of_nonneg_left (K.santaloVolume_santaloPoint_le hK hx)
    (inv_nonneg.mpr (abs_nonneg _))
/-- Cross-space orthogonal equivariance of `ConvexBody.santaloPoint` under
$U \colon E \simeq_{\ell i} F$: $s(U(K)) = U(s(K))$. -/
theorem santaloPoint_map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (U : E ≃ₗᵢ[ℝ] F) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).santaloPoint (by
      rw [interior_map_equiv]; exact hK.image _) = U (K.santaloPoint hK) := by
  symm
  have hs_int : U (K.santaloPoint hK) ∈
      interior ((K.map U.toContinuousLinearEquiv.toContinuousLinearMap : ConvexBody F) : Set F) :=
        by
    rw [interior_map_equiv]; exact ⟨K.santaloPoint hK, K.santaloPoint_mem_interior hK, rfl⟩
  rw [(K.map U.toContinuousLinearEquiv.toContinuousLinearMap
    ).eq_santaloPoint_iff_forall_santaloVolume_le _ hs_int]
  intro y hy; rw [interior_map_equiv] at hy; obtain ⟨x, hx, rfl⟩ := hy
  have hiso {z : E} (hz : z ∈ interior (K : Set E)) :
      (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).santaloVolume (U z) =
        K.santaloVolume z := by
    rw [santaloVolume_def, santaloVolume_def, coe_map]
    have hshift : -(U z) +ᵥ ((U.toContinuousLinearEquiv.toContinuousLinearMap : E → F) ''
        (K : Set E)) = U '' ((-z) +ᵥ (K : Set E)) := neg_apply_vadd_image U z (K : Set E)
    set S := oneSidedPolar ((-z) +ᵥ (K : Set E))
    have hpre : U '' S = U.symm ⁻¹' S := by
      ext w; simp only [mem_image, mem_preimage]
      exact ⟨by rintro ⟨a, ha, rfl⟩; simpa using ha, fun hw ↦ ⟨U.symm w, hw, U.apply_symm_apply w⟩⟩
    have hcomp : IsCompact S := by
      simpa only [S, coe_vadd] using ((-z) +ᵥ K).isCompact_oneSidedPolar
        (zero_mem_interior_neg_vadd hz)
    rw [hshift, oneSidedPolar_image_linearIsometryEquiv, hpre, measureReal_def,
      measureReal_def, U.symm.measurePreserving.measure_preimage
        hcomp.isClosed.measurableSet.nullMeasurableSet]
  change (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).santaloVolume
      (U (K.santaloPoint hK)) ≤
    (K.map U.toContinuousLinearEquiv.toContinuousLinearMap).santaloVolume (U x)
  rw [hiso (K.santaloPoint_mem_interior hK), hiso hx]; exact K.santaloVolume_santaloPoint_le hK hx
/-- **Full affine transformation law** for `ConvexBody.santaloExtendedVolume`. -/
theorem santaloExtendedVolume_vadd_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (v : E)
    (K : ConvexBody E) (x : E) :
    (v +ᵥ K.map T.toContinuousLinearMap).santaloExtendedVolume (v + T x) =
      ENNReal.ofReal |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ * K.santaloExtendedVolume x := by
  rw [santaloExtendedVolume_vadd, santaloExtendedVolume_map_continuousLinearEquiv]
/-- **Full affine transformation law** for `ConvexBody.santaloVolume`. -/
theorem santaloVolume_vadd_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (v : E)
    (K : ConvexBody E) (x : E) :
    (v +ᵥ K.map T.toContinuousLinearMap).santaloVolume (v + T x) =
      |LinearMap.det (T : E →ₗ[ℝ] E)|⁻¹ * K.santaloVolume x := by
  rw [santaloVolume_vadd, santaloVolume_map_continuousLinearEquiv]
/-- **Full affine equivariance of the Santaló point**: $s(v + T(K)) = v + T(s(K))$. -/
theorem santaloPoint_vadd_map_continuousLinearEquiv (T : E ≃L[ℝ] E) (v : E) (K : ConvexBody E)
    (hK : (interior (K : Set E)).Nonempty) :
    (v +ᵥ K.map T.toContinuousLinearMap).santaloPoint (by
      rw [coe_vadd, interior_vadd_set, interior_map_equiv]; exact (hK.image _).image _) =
      v + T (K.santaloPoint hK) := by
  have hTK : (interior ((K.map T.toContinuousLinearMap : ConvexBody E) : Set E)).Nonempty := by
    rw [interior_map_equiv]; exact hK.image _
  rw [santaloPoint_vadd v _ hTK, santaloPoint_map_continuousLinearEquiv T K hK]
/-- **Affine invariance of the Santaló volume product**: setting $L = v + T(K)$,
$\mathrm{vol}_n(L)\,\varphi_L(s(L)) = \mathrm{vol}_n(K)\,\varphi_K(s(K))$. -/
theorem volume_mul_santaloVolume_santaloPoint_vadd_map_continuousLinearEquiv
    (T : E ≃L[ℝ] E) (v : E) (K : ConvexBody E) (hK : (interior (K : Set E)).Nonempty) :
    volume.real ((v +ᵥ K.map T.toContinuousLinearMap : ConvexBody E) : Set E) *
        (v +ᵥ K.map T.toContinuousLinearMap).santaloVolume
          ((v +ᵥ K.map T.toContinuousLinearMap).santaloPoint (by
            rw [coe_vadd, interior_vadd_set, interior_map_equiv]; exact (hK.image _).image _)) =
      volume.real (K : Set E) * K.santaloVolume (K.santaloPoint hK) := by
  have hdet_ne : |LinearMap.det (T : E →ₗ[ℝ] E)| ≠ 0 := abs_ne_zero.mpr (det_ne_zero_of_equiv T)
  have hvol : volume.real ((v +ᵥ K.map T.toContinuousLinearMap : ConvexBody E) : Set E) =
      |LinearMap.det (T : E →ₗ[ℝ] E)| * volume.real (K : Set E) := by
    rw [coe_vadd, coe_map, measureReal_def, measureReal_def, measure_vadd]
    change (volume (T '' (K : Set E))).toReal = _
    rw [Measure.addHaar_image_continuousLinearEquiv volume T,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [hvol, santaloPoint_vadd_map_continuousLinearEquiv T v K hK,
    santaloVolume_vadd_map_continuousLinearEquiv]
  field_simp [hdet_ne]
end SantaloCalculusAndEquivariance
/-! ### Section 5: Explicit Positive and Sharpness Witnesses -/
section Witnesses
private lemma santaloPoint_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {A B : ConvexBody E} (h : A = B) (hA : (interior (A : Set E)).Nonempty)
    (hB : (interior (B : Set E)).Nonempty) : A.santaloPoint hA = B.santaloPoint hB := by
  subst h; rfl
/-- Positive witness: `ConvexBody.closedBall (0 : E) hR.le` ($R > 0$) has Santaló point $0$. -/
theorem santaloPoint_closedBall_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {R : ℝ}
    (hR : 0 < R) :
    (ConvexBody.closedBall (0 : E) _ hR.le).santaloPoint ⟨0, zero_mem_interior_closedBall hR⟩ = 0 :=
  (isOriginSymmetric_closedBall_zero hR.le).santaloPoint_eq_zero _
/-- Positive translated witness: `ConvexBody.closedBall c hR.le` ($R > 0$) has Santaló point $c$. -/
@[simp] theorem santaloPoint_closedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : E) {R : ℝ} (hR : 0 < R) :
    (ConvexBody.closedBall c _ hR.le).santaloPoint (by
      rw [coe_closedBall]; refine ⟨c, interior_mono Metric.ball_subset_closedBall ?_⟩
      rw [isOpen_ball.interior_eq]; exact mem_ball_self hR) = c := by
  have hv : ConvexBody.closedBall c _ hR.le = c +ᵥ ConvexBody.closedBall (0 : E) _ hR.le := by
    ext x; simp only [coe_vadd, coe_closedBall, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      Metric.mem_closedBall, dist_eq_norm, sub_zero]
    rw [show -c + x = x - c by abel]
  have hInt0 :
      (interior ((ConvexBody.closedBall (0 : E) _ hR.le : ConvexBody E) : Set E)).Nonempty :=
    ⟨0, zero_mem_interior_closedBall hR⟩
  rw [santaloPoint_congr hv _ (by rw [coe_vadd, interior_vadd_set]; exact hInt0.image _),
    santaloPoint_vadd c _ hInt0, santaloPoint_closedBall_zero hR, add_zero]
/-- The compact interval $[a, b] \subset \mathbb{R}$ ($a \le b$) bundled as a `ConvexBody ℝ`. -/
def IccBody (a b : ℝ) (hab : a ≤ b) : ConvexBody ℝ :=
  ⟨Icc a b, convex_Icc a b, isCompact_Icc, nonempty_Icc.mpr hab⟩
/-- Definitional unfolding of `ConvexBody.IccBody`. -/
theorem IccBody_def (a b : ℝ) (hab : a ≤ b) : (IccBody a b hab : Set ℝ) = Icc a b := rfl
/-- Carrier coercion for `ConvexBody.IccBody`. -/
@[simp, grind =] theorem coe_IccBody (a b : ℝ) (hab : a ≤ b) :
    (IccBody a b hab : Set ℝ) = Icc a b := rfl
/-- Membership criterion for `ConvexBody.IccBody`. -/
@[simp, grind =] theorem mem_IccBody {a b : ℝ} (hab : a ≤ b) {x : ℝ} :
    x ∈ IccBody a b hab ↔ a ≤ x ∧ x ≤ b := Iff.rfl
/-- Exact 1D Santaló volume formula on $(a, b)$:
$\varphi_{[a, b]}(x) = (b - x)^{-1} + (x - a)^{-1}$. -/
theorem santaloVolume_IccBody {a b : ℝ} (hab : a < b) {x : ℝ} (hx : x ∈ Ioo a b) :
    (IccBody a b hab.le).santaloVolume x = (b - x)⁻¹ + (x - a)⁻¹ := by
  have hxa : 0 < x - a := sub_pos.mpr hx.1
  have hbx : 0 < b - x := sub_pos.mpr hx.2
  have hpol : oneSidedPolar ((-x) +ᵥ Icc a b) = Icc (-(x - a)⁻¹) ((b - x)⁻¹) := by
    ext y; simp only [mem_oneSidedPolar, mem_vadd_set_iff_neg_vadd_mem, neg_neg,
      vadd_eq_add, mem_Icc, RCLike.inner_apply, conj_trivial]
    constructor
    · intro hy
      have ha : y * (a - x) ≤ 1 := hy (a - x) ⟨by linarith, by linarith⟩
      have hb : y * (b - x) ≤ 1 := hy (b - x) ⟨by linarith, by linarith⟩
      refine ⟨le_of_mul_le_mul_right ?_ hxa,
        ((le_inv_mul_iff₀ hbx).mpr (by linarith)).trans_eq (mul_one _)⟩
      rw [neg_mul, inv_mul_cancel₀ hxa.ne']; linarith
    · rintro ⟨hy1, hy2⟩ z ⟨hz1, hz2⟩
      by_cases hy0 : 0 ≤ y
      · exact (mul_le_mul_of_nonneg_left (by linarith) hy0).trans
          ((mul_le_mul_of_nonneg_right hy2 hbx.le).trans_eq (inv_mul_cancel₀ hbx.ne'))
      · calc y * z ≤ y * (a - x) := mul_le_mul_of_nonpos_left (by linarith) (not_le.mp hy0).le
          _ = (-y) * (x - a) := by ring
          _ ≤ (x - a)⁻¹ * (x - a) := mul_le_mul_of_nonneg_right (neg_le.mp hy1) hxa.le
          _ = 1 := inv_mul_cancel₀ hxa.ne'
  rw [santaloVolume_def, coe_IccBody, hpol, measureReal_def, Real.volume_Icc, sub_neg_eq_add,
    ENNReal.toReal_ofReal (by positivity)]
/-- For every nondegenerate interval $[a, b] \subset \mathbb{R}$ ($a < b$),
$s([a, b]) = (a + b) / 2$. -/
@[simp] theorem santaloPoint_IccBody {a b : ℝ} (hab : a < b) :
    (IccBody a b hab.le).santaloPoint (by
      rw [coe_IccBody, interior_Icc]; exact nonempty_Ioo.mpr hab) = (a + b) / 2 := by
  have hR : 0 < (b - a) / 2 := by linarith
  have heq : IccBody a b hab.le = ConvexBody.closedBall ((a + b) / 2) _ hR.le := by
    ext x; simp only [coe_IccBody, coe_closedBall, Real.closedBall_eq_Icc, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  rw [santaloPoint_congr heq _ (by
    rw [coe_closedBall]; refine ⟨(a + b) / 2, interior_mono Metric.ball_subset_closedBall ?_⟩
    rw [isOpen_ball.interior_eq]; exact mem_ball_self hR), santaloPoint_closedBall _ hR]
/-- Explicit nonzero Santaló point witness: $s([0, 2]) = 1 \neq 0$. -/
theorem santaloPoint_IccBody_zero_two : (IccBody 0 2 zero_le_two).santaloPoint (by
      rw [coe_IccBody, interior_Icc]; exact nonempty_Ioo.mpr zero_lt_two) = 1 := by
  rw [santaloPoint_IccBody zero_lt_two]; norm_num
/-- Sharpness witness: at the boundary endpoint $a \in \partial [a, b]$,
$\Phi_{[a, b]}(a) = \infty$. -/
theorem santaloExtendedVolume_IccBody_left_eq_top {a b : ℝ} (hab : a ≤ b) :
    (IccBody a b hab).santaloExtendedVolume a = ⊤ := by
  rw [santaloExtendedVolume_eq_top_iff, coe_IccBody, interior_Icc, mem_Ioo]
  exact fun h ↦ h.1.ne rfl
/-- Compactness of a planar $y$-symmetric band
$\{z \in \mathbb{R}^2 \mid a \le z_0 \le b,\; |z_1| \le h(z_0)\}$ for continuous $h$. -/
theorem isCompact_ySymmBand (a b : ℝ) {h : ℝ → ℝ} (hh_cont : Continuous h) :
    IsCompact {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)} := by
  have hcl : IsClosed {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)} :=
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isClosed_le (PiLp.continuous_apply 2 _ 0) continuous_const).inter
        (isClosed_le (PiLp.continuous_apply 2 _ 1).abs
          (hh_cont.comp (PiLp.continuous_apply 2 _ 0))))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh_cont.continuousOn
  refine Metric.isCompact_of_isClosed_isBounded hcl
    (isBounded_iff_forall_norm_le.mpr ⟨max |a| |b| + max M 0 + 1, fun z hz ↦ ?_⟩)
  have hz0 : |z 0| ≤ max |a| |b| := abs_le.mpr
    ⟨by linarith [le_abs_self (-a), abs_neg a, le_max_left |a| |b|, hz.1],
     by linarith [le_abs_self b, le_max_right |a| |b|, hz.2.1]⟩
  have hz1 : |z 1| ≤ max M 0 := by
    have hm := hM (z 0) ⟨hz.1, hz.2.1⟩; rw [Real.norm_eq_abs] at hm
    linarith [hz.2.2, le_abs_self (h (z 0)), le_max_left M 0]
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq0 : (z 0) ^ 2 ≤ (max |a| |b|) ^ 2 := by nlinarith [sq_abs (z 0), abs_nonneg (z 0)]
  have hsq1 : (z 1) ^ 2 ≤ (max M 0) ^ 2 := by
    nlinarith [sq_abs (z 1), abs_nonneg (z 1), le_max_right M 0]
  have hprod_nn : 0 ≤ max |a| |b| * max M 0 :=
    mul_nonneg ((abs_nonneg a).trans (le_max_left _ _)) (le_max_right M 0)
  nlinarith [abs_nonneg a, le_max_left |a| |b|, le_max_right M 0]
/-- The planar asymmetric trapezoid
$Q = \{(x_0, x_1) \in \mathbb{R}^2 \mid 0 \le x_0 \le 1,\; |x_1| \le 1 + x_0\}$. -/
def trapezoidEuclideanFinTwo : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1 + x 0}
  convex' := fun x hx y hy u v hu hv huv ↦ by
    simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, (abs_add_le _ _).trans ?_⟩
    rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]; nlinarith [hx.2.2, hy.2.2]
  isCompact' := isCompact_ySymmBand 0 1 (h := fun p ↦ 1 + p) (by fun_prop)
  nonempty' := ⟨0, by simp⟩
/-- Definitional unfolding of `ConvexBody.trapezoidEuclideanFinTwo`. -/
theorem trapezoidEuclideanFinTwo_def :
    (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1 + x 0} := rfl
/-- Carrier coercion for `ConvexBody.trapezoidEuclideanFinTwo`. -/
@[simp, grind =] theorem coe_trapezoidEuclideanFinTwo :
    (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1 + x 0} := rfl
/-- Membership criterion for `ConvexBody.trapezoidEuclideanFinTwo`. -/
@[simp, grind =] theorem mem_trapezoidEuclideanFinTwo {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ trapezoidEuclideanFinTwo ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ |x 1| ≤ 1 + x 0 := Iff.rfl
private lemma centroid_mem_interior_trapezoid :
    !₂[(5 / 9 : ℝ), 0] ∈ interior (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine mem_interior.mpr ⟨Metric.ball !₂[(5 / 9 : ℝ), 0] (1 / 10), fun x hx ↦ ?_,
    isOpen_ball, mem_ball_self (by norm_num)⟩
  have hd (i : Fin 2) : |(x - !₂[(5 / 9 : ℝ), 0]) i| < 1 / 10 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans_lt (by simpa [mem_ball, dist_eq_norm] using hx)
  have hd0 : |x 0 - 5 / 9| < 1 / 10 := by simpa using hd 0
  have hd1 : |x 1| < 1 / 10 := by simpa using hd 1
  rw [SetLike.mem_coe, mem_trapezoidEuclideanFinTwo]
  exact ⟨by linarith [abs_lt.mp hd0], by linarith [abs_lt.mp hd0], by linarith [abs_lt.mp hd0, hd1]⟩
/-- Nonempty interior of `ConvexBody.trapezoidEuclideanFinTwo`. -/
theorem interior_trapezoidEuclideanFinTwo_nonempty :
    (interior (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
  ⟨!₂[(5 / 9 : ℝ), 0], centroid_mem_interior_trapezoid⟩
private lemma ySymmBand_integrals {a b : ℝ} (hab : a ≤ b) (h : ℝ → ℝ)
    (hh_cont : Continuous h) (hh_nn : ∀ p ∈ Icc a b, 0 ≤ h p) :
    volume.real {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)} =
        (∫ p in a..b, 2 * h p) ∧
      (∫ z in {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)}, z) 0 =
        (∫ p in a..b, p * (2 * h p)) ∧
      (∫ z in {z : EuclideanSpace ℝ (Fin 2) | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)}, z) 1 = 0 := by
  set S : Set (EuclideanSpace ℝ (Fin 2)) := {z | a ≤ z 0 ∧ z 0 ≤ b ∧ |z 1| ≤ h (z 0)}
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm (volume.prod volume) volume :=
    ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)).symm
  have he (p : ℝ × ℝ) : (e.symm p) 0 = p.1 ∧ (e.symm p) 1 = p.2 := by
    simp [e, MeasurableEquiv.finTwoArrow]
  have hS_comp : IsCompact S := isCompact_ySymmBand a b hh_cont
  have hS_closed : IsClosed S := hS_comp.isClosed
  set P : Set (ℝ × ℝ) := {p | a ≤ p.1 ∧ p.1 ≤ b ∧ |p.2| ≤ h p.1}
  have hpre : e.symm ⁻¹' S = P := by ext ⟨p, q⟩; simp [S, P, (he (p, q)).1, (he (p, q)).2]
  have hslice {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) :
      ∫ z in S, g (z 0, z 1) = ∫ p in a..b, ∫ q in -h p..h p, g (p, q) := by
    have hint_z : Integrable (S.indicator fun w : EuclideanSpace ℝ (Fin 2) ↦ g (w 0, w 1)) volume :=
      ((hg_cont.comp ((PiLp.continuous_apply 2 _ 0).prodMk
        (PiLp.continuous_apply 2 _ 1))).continuousOn.integrableOn_compact
        hS_comp).integrable_indicator hS_closed.measurableSet
    rw [← integral_indicator hS_closed.measurableSet, ← hmp.integral_comp
      e.symm.measurableEmbedding]
    have hind_eq : (fun p : ℝ × ℝ ↦ S.indicator (fun w : EuclideanSpace ℝ (Fin 2) ↦
        g (w 0, w 1)) (e.symm p)) = P.indicator g := by
      ext p; by_cases hp : p ∈ P
      · have hs : e.symm p ∈ S := by rwa [← mem_preimage, hpre]
        rw [indicator_of_mem hs, indicator_of_mem hp, (he p).1, (he p).2, Prod.mk.eta]
      · have hs : e.symm p ∉ S := by rwa [← mem_preimage, hpre]
        rw [indicator_of_notMem hs, indicator_of_notMem hp]
    rw [hind_eq, integral_prod _ (hind_eq ▸ hmp.integrable_comp_of_integrable hint_z)]
    have houter : (fun p : ℝ ↦ ∫ q : ℝ, P.indicator g (p, q)) =
        (Icc a b).indicator fun p ↦ ∫ q in -h p..h p, g (p, q) := by
      ext p; by_cases hp : p ∈ Icc a b
      · have hnn := hh_nn p hp
        rw [indicator_of_mem hp, intervalIntegral.integral_of_le (by linarith),
          ← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]
        refine integral_congr_ae (ae_of_all _ fun q ↦ ?_); dsimp only
        have hiff : (p, q) ∈ P ↔ q ∈ Icc (-h p) (h p) := by simp [P, hp.1, hp.2, abs_le]
        by_cases hq : q ∈ Icc (-h p) (h p)
        · rw [indicator_of_mem (hiff.mpr hq), indicator_of_mem hq]
        · rw [indicator_of_notMem (mt hiff.mp hq), indicator_of_notMem hq]
      · rw [indicator_of_notMem hp]
        have hzero : (fun q : ℝ ↦ P.indicator g (p, q)) = 0 := by
          ext q; exact indicator_of_notMem (fun hpq : (p, q) ∈ P ↦ hp ⟨hpq.1, hpq.2.1⟩) _
        simp [hzero]
    rw [houter, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have hint_id : IntegrableOn (fun z : EuclideanSpace ℝ (Fin 2) ↦ z) S volume :=
    continuous_id.continuousOn.integrableOn_compact hS_comp
  have hcoord (i : Fin 2) : (∫ z in S, z) i = ∫ z in S, z i :=
    ((EuclideanSpace.proj i).integral_comp_comm hint_id).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [← setIntegral_one_eq_measureReal,
      show (∫ z in S, (1 : ℝ)) = ∫ z in S, (fun _ : ℝ × ℝ ↦ (1 : ℝ)) (z 0, z 1) from rfl,
      hslice continuous_const]
    exact intervalIntegral.integral_congr fun p _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [hcoord 0,
      show (∫ z in S, z 0) = ∫ z in S, Prod.fst (z 0, z 1) from rfl, hslice continuous_fst]
    exact intervalIntegral.integral_congr fun p _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  · rw [hcoord 1,
      show (∫ z in S, z 1) = ∫ z in S, Prod.snd (z 0, z 1) from rfl, hslice continuous_snd]
    have h0 : ∀ p ∈ uIcc a b, (∫ q in -h p..h p, q) = 0 := fun p _ ↦ by rw [integral_id]; ring
    rw [intervalIntegral.integral_congr h0, intervalIntegral.integral_zero]
/-- The Euclidean centroid of `ConvexBody.trapezoidEuclideanFinTwo` is $(5 / 9, 0)$. -/
theorem centroid_trapezoidEuclideanFinTwo :
    Convex.centroid (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) =
      !₂[(5 / 9 : ℝ), 0] := by
  obtain ⟨hvol, hc0, hc1⟩ := ySymmBand_integrals zero_le_one (fun p ↦ 1 + p)
    (by fun_prop) (fun p hp ↦ by linarith [hp.1])
  have hv3 : volume.real (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) = 3 := by
    rw [coe_trapezoidEuclideanFinTwo, hvol, show (fun p : ℝ ↦ 2 * (1 + p)) = fun p ↦ 2 + 2 * p
      from funext fun _ ↦ by ring, intervalIntegral.integral_add intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_id.const_mul 2), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_id]; norm_num
  have hm0 : (∫ z in (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))), z) 0 = 5 / 3 := by
    rw [coe_trapezoidEuclideanFinTwo, hc0, show (fun p : ℝ ↦ p * (2 * (1 + p))) =
      fun p ↦ 2 * p + 2 * p ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul 2)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  ext i; fin_cases i
  · change (Convex.centroid (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) 0 =
      (!₂[(5 / 9 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0
    rw [Convex.centroid_def, PiLp.smul_apply, smul_eq_mul, hv3, hm0]; simp; norm_num
  · change (Convex.centroid (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) 1 =
      (!₂[(5 / 9 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 1
    rw [Convex.centroid_def, PiLp.smul_apply, smul_eq_mul, coe_trapezoidEuclideanFinTwo, hc1,
      mul_zero]; simp
/-- **Sharpness witness (`santaloPoint ≠ centroid`)**: on the planar trapezoid
`trapezoidEuclideanFinTwo`, the Santaló point differs from the Euclidean centroid $(5 / 9, 0)$. -/
theorem santaloPoint_trapezoidEuclideanFinTwo_ne_centroid :
    trapezoidEuclideanFinTwo.santaloPoint interior_trapezoidEuclideanFinTwo_nonempty ≠
      Convex.centroid (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [centroid_trapezoidEuclideanFinTwo]; intro heq
  set c : EuclideanSpace ℝ (Fin 2) := !₂[(5 / 9 : ℝ), 0]
  have hzero := (trapezoidEuclideanFinTwo.eq_santaloPoint_iff_setIntegral_eq_zero
    interior_trapezoidEuclideanFinTwo_nonempty centroid_mem_interior_trapezoid).mp heq.symm
  set h : ℝ → ℝ := fun p ↦ min (1 + (5 / 9 : ℝ) * p) ((1 - (4 / 9 : ℝ) * p) / 2)
  have hh_cont : Continuous h := by fun_prop
  have hpol : oneSidedPolar ((-c) +ᵥ (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2)))) =
      {y : EuclideanSpace ℝ (Fin 2) | -(9 / 5 : ℝ) ≤ y 0 ∧ y 0 ≤ 9 / 4 ∧ |y 1| ≤ h (y 0)} := by
    ext y; simp only [mem_oneSidedPolar, mem_vadd_set_iff_neg_vadd_mem, neg_neg,
      vadd_eq_add, coe_trapezoidEuclideanFinTwo, mem_ofPred_eq]
    have hin (z : EuclideanSpace ℝ (Fin 2)) : ⟪z, y⟫ = z 0 * y 0 + z 1 * y 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
        conj_trivial, conj_trivial]; ring
    constructor
    · intro hy
      have hv1 := hy !₂[(-5 / 9 : ℝ), 1] (by simp [c]; norm_num)
      have hv2 := hy !₂[(-5 / 9 : ℝ), -1] (by simp [c]; norm_num)
      have hv3 := hy !₂[(4 / 9 : ℝ), 2] (by simp [c]; norm_num)
      have hv4 := hy !₂[(4 / 9 : ℝ), -2] (by simp [c]; norm_num)
      rw [hin] at hv1 hv2 hv3 hv4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at hv1 hv2 hv3 hv4
      exact ⟨by linarith [abs_nonneg (y 1)], by linarith [abs_nonneg (y 1)],
        le_min (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)⟩
    · rintro ⟨_, _, hy_abs⟩ z ⟨hz0_lo, hz0_hi, hz1_abs⟩
      rw [hin]; simp only [PiLp.add_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_add] at hz0_lo hz0_hi hz1_abs
      have hb := le_min_iff.mp hy_abs
      have hprod : z 1 * y 1 ≤ (1 + (5 / 9 + z 0)) * |y 1| := (le_abs_self _).trans
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hz1_abs (abs_nonneg _)))
      set t : ℝ := 5 / 9 + z 0
      have hcomb : (1 - t) * (-(5 / 9) * y 0 + |y 1|) + t * ((4 / 9) * y 0 + 2 * |y 1|) ≤
          (1 - t) * 1 + t * 1 := add_le_add
        (mul_le_mul_of_nonneg_left (by linarith [hb.1]) (by linarith [hz0_hi]))
        (mul_le_mul_of_nonneg_left (by linarith [hb.2]) hz0_lo)
      have hlin : (t - 5 / 9) * y 0 + (1 + t) * |y 1| =
          (1 - t) * (-(5 / 9) * y 0 + |y 1|) + t * ((4 / 9) * y 0 + 2 * |y 1|) := by ring
      rw [show z 0 = t - 5 / 9 by simp [t]]; linarith
  obtain ⟨_, hm0, _⟩ := ySymmBand_integrals (show -(9 / 5 : ℝ) ≤ 9 / 4 by norm_num) h hh_cont
    (fun p hp ↦ le_min (by linarith [hp.1]) (by linarith [hp.2]))
  rw [← hpol, hzero, PiLp.zero_apply] at hm0
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := -(9 / 5 : ℝ)) (b := -(9 / 14 : ℝ)) (c := (9 / 4 : ℝ)) (f := fun p ↦ p * (2 * h p))
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
    (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
  have hleft : (∫ p in -(9 / 5 : ℝ)..-(9 / 14 : ℝ), p * (2 * h p)) = -6561 / 8575 := by
    have heq_l : ∀ p ∈ uIcc (-(9 / 5 : ℝ)) (-(9 / 14 : ℝ)),
        p * (2 * h p) = 2 * p + (10 / 9 : ℝ) * p ^ 2 := fun p hp ↦ by
      rw [uIcc_of_le (by norm_num)] at hp
      rw [show h p = 1 + (5 / 9 : ℝ) * p from min_eq_left (by linarith [hp.2])]; ring
    rw [intervalIntegral.integral_congr heq_l,
      intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_id.const_mul 2)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  have hright : (∫ p in -(9 / 14 : ℝ)..(9 / 4 : ℝ), p * (2 * h p)) = 6561 / 10976 := by
    have heq_r : ∀ p ∈ uIcc (-(9 / 14 : ℝ)) (9 / 4 : ℝ),
        p * (2 * h p) = p - (4 / 9 : ℝ) * p ^ 2 := fun p hp ↦ by
      rw [uIcc_of_le (by norm_num)] at hp
      rw [show h p = (1 - (4 / 9 : ℝ) * p) / 2 from min_eq_right (by linarith [hp.1])]; ring
    rw [intervalIntegral.integral_congr heq_r,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, integral_id, integral_pow]; norm_num
  rw [← hsplit, hleft, hright] at hm0; norm_num at hm0
/-- The Santaló point of `ConvexBody.trapezoidEuclideanFinTwo` is nonzero. -/
theorem santaloPoint_trapezoidEuclideanFinTwo_ne_zero :
    trapezoidEuclideanFinTwo.santaloPoint interior_trapezoidEuclideanFinTwo_nonempty ≠ 0 := by
  intro h0
  have hmem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    h0 ▸ trapezoidEuclideanFinTwo.santaloPoint_mem_interior
      interior_trapezoidEuclideanFinTwo_nonempty
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hmem)
  have hneg : !₂[-(ε / 2), 0] ∈ (trapezoidEuclideanFinTwo : Set (EuclideanSpace ℝ (Fin 2))) :=
    interior_subset <| hball <| by
      rw [mem_ball, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have hsq : ‖(!₂[-(ε / 2), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 0‖ ^ 2 +
          ‖(!₂[-(ε / 2), (0 : ℝ)] : EuclideanSpace ℝ (Fin 2)) 1‖ ^ 2 = (ε / 2) ^ 2 := by
        simp [Real.norm_eq_abs, abs_of_pos hε]
      rw [hsq, Real.sqrt_sq (half_pos hε).le]; linarith
  rw [coe_trapezoidEuclideanFinTwo, mem_ofPred_eq] at hneg
  have hx0 : 0 ≤ -(ε / 2) := by simpa using hneg.1
  linarith
end Witnesses
end ConvexBody
