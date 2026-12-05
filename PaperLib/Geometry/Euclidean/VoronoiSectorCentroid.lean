module

public import PaperLib.Geometry.Euclidean.VoronoiSector

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Planar Voronoi Angle-Ratio Bounds, Scaled-Bump Integrals, and Centroid Contraction

Uniform trigonometric and sensor-to-source sector angle-ratio bounds, polar-scaling full and inner
sub-radius bump integral lower bounds, and additive, multiplicative, and exact-`r'` contraction
bounds for `Metric.cellCentroid` under density-weighted Lebesgue measure on
`Metric.domainVoronoiCell Ω s i`, with a concrete two-site planar disk witness.

## Main declarations

* `EuclideanGeometry.arctan_mul_tan_div_le`,
  `EuclideanGeometry.sensorSectorAngle_div_sourceSectorAngle_le`
* `EuclideanGeometry.setIntegral_scaledBump_ge`,
  `EuclideanGeometry.setIntegral_scaledBump_inner_ge`
* `EuclideanGeometry.norm_cellCentroid_withDensity_sub_le`,
  `EuclideanGeometry.norm_cellCentroid_withDensity_sub_le_mul`,
  `EuclideanGeometry.norm_cellCentroid_withDensity_sub_le_mul_of_bdd`
* `EuclideanGeometry.diskWitness_angle_ratio_bound`,
  `EuclideanGeometry.diskWitness_centroid_contraction`
-/

public section

open MeasureTheory Metric Set
open scoped EuclideanGeometry InnerProductSpace Pointwise Real

namespace EuclideanGeometry

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  rcases hy.eq_or_lt with rfl | hy_pos
  · simp
  have hd : ∀ t ∈ Ioo 0 y, HasDerivAt (fun t ↦ t - Real.arctan t) (1 - 1 / (1 + t ^ 2)) t :=
    fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun t ↦ t - Real.arctan t) _ hy_pos
    (continuous_id.sub Real.continuous_arctan).continuousOn hd
  have hnn : 0 ≤ 1 - 1 / (1 + c ^ 2) :=
    sub_nonneg.mpr (one_div (1 + c ^ 2) ▸ inv_le_one_of_one_le₀ (by nlinarith))
  have hm := mul_nonneg (hc ▸ hnn) (sub_pos.mpr hy_pos).le
  rw [div_mul_cancel₀ _ (sub_pos.mpr hy_pos).ne'] at hm
  simp only [sub_zero, Real.arctan_zero] at hm; linarith

/-- **Uniform trigonometric angle-ratio bound**: for all `c > 0` and `α ∈ (0, π / 2)`,
`Real.arctan (c * Real.tan α) / α ≤ max (3 / 2) (2 * c)`. -/
theorem arctan_mul_tan_div_le {c α : ℝ} (hc : 0 < c) (hα : α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) :
    Real.arctan (c * Real.tan α) / α ≤ max (3 / 2 : ℝ) (2 * c) := by
  rw [div_le_iff₀ hα.1]
  by_cases hc1 : c ≤ 1
  · have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
    have harctan_le : Real.arctan (c * Real.tan α) ≤ α :=
      (Real.arctan_mono (by nlinarith)).trans_eq
        (Real.arctan_tan (by linarith [hα.1, Real.pi_pos]) hα.2)
    have hmax_ge : (1 : ℝ) ≤ max (3 / 2 : ℝ) (2 * c) := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [hα.1]
  push Not at hc1
  by_cases hα_q : Real.pi / 4 ≤ α
  · exact (Real.arctan_lt_pi_div_two _).le.trans
      ((show Real.pi / 2 ≤ 2 * c * α by nlinarith [Real.pi_pos]).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.1.le))
  push Not at hα_q
  have htan_pos : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα.1 hα.2
  have harctan_le := arctan_le_self_of_nonneg (mul_nonneg hc.le htan_pos.le)
  have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos α :=
    Real.strictAntiOn_cos.antitoneOn ⟨hα.1.le, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hα_q.le
  have hcos_gt_half : (1 / 2 : ℝ) < Real.cos α := by
    rw [Real.cos_pi_div_four] at hcos_ge
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
    linarith
  have htan_le : Real.tan α ≤ 2 * α := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    nlinarith [Real.sin_le hα.1.le, hcos_gt_half, hα.1]
  exact harctan_le.trans ((show c * Real.tan α ≤ 2 * c * α by nlinarith).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hα.1.le))

private noncomputable def weightedCentroid (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (s₀ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if ∫ q in A, w q ∂volume = 0 then s₀
  else (∫ q in A, w q ∂volume)⁻¹ • ∫ q in A, w q • q ∂volume

private lemma weightedCentroid_def (w : EuclideanSpace ℝ (Fin 2) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin 2))) (s₀ : EuclideanSpace ℝ (Fin 2)) :
    weightedCentroid w A s₀ =
      if ∫ q in A, w q ∂volume = 0 then s₀
      else (∫ q in A, w q ∂volume)⁻¹ • ∫ q in A, w q • q ∂volume := by rfl

private lemma weightedCentroid_of_integral_eq_zero {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : ∫ q in A, w q ∂volume = 0)
    (s₀ : EuclideanSpace ℝ (Fin 2)) : weightedCentroid w A s₀ = s₀ := by
  simp [weightedCentroid_def, hA]

private lemma weightedCentroid_of_integral_ne_zero {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : ∫ q in A, w q ∂volume ≠ 0)
    (s₀ : EuclideanSpace ℝ (Fin 2)) :
    weightedCentroid w A s₀ = (∫ q in A, w q ∂volume)⁻¹ • ∫ q in A, w q • q ∂volume := by
  simp [weightedCentroid_def, hA]

private lemma weightedCentroid_eq_cellCentroid_withDensity
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_meas : Measurable w)
    (hw_nn : ∀ q, 0 ≤ w q) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA_meas : MeasurableSet A)
    (hw_int : IntegrableOn w A volume) (hpos : 0 < ∫ q in A, w q ∂volume)
    (s₀ : EuclideanSpace ℝ (Fin 2)) :
    weightedCentroid w A s₀ =
      Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q))) A s₀ := by
  set μ := volume.withDensity (fun q ↦ ENNReal.ofReal (w q))
  have hμA_eq : μ A = ENNReal.ofReal (∫ q in A, w q ∂volume) := by
    rw [withDensity_apply _ hA_meas,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (Filter.Eventually.of_forall hw_nn)]
  have hμA_ne : μ A ≠ 0 := hμA_eq ▸ (ENNReal.ofReal_pos.mpr hpos).ne'
  have hint_eq : ∫ q in A, q ∂μ = ∫ q in A, w q • q ∂volume := by
    have hcoe : (fun q ↦ ENNReal.ofReal (w q)) = fun q ↦ (Real.toNNReal (w q) : ENNReal) := rfl
    rw [restrict_withDensity hA_meas, hcoe,
      integral_withDensity_eq_integral_smul hw_meas.real_toNNReal]
    exact setIntegral_congr_fun hA_meas fun q _ ↦ by
      rw [NNReal.smul_def, Real.coe_toNNReal _ (hw_nn q)]
  rw [weightedCentroid_of_integral_ne_zero hpos.ne',
    Metric.cellCentroid_of_measure_ne_zero hμA_ne, measureReal_def, hμA_eq,
    ENNReal.toReal_ofReal hpos.le, hint_eq]

private noncomputable def affineHomothety (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) : E₂ ≃ₜ E₂ where
  toFun w := x₀ + ρ • w
  invFun q := ρ⁻¹ • (q - x₀)
  left_inv w := by simp [smul_smul, hρ.ne']
  right_inv q := by simp [smul_smul, hρ.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma affineHomothety_apply (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) (w : E₂) :
    affineHomothety x₀ hρ w = x₀ + ρ • w := rfl

private lemma volume_eq_smul_map_affineHomothety (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure E₂) =
      ENNReal.ofReal (ρ ^ 2) • Measure.map (affineHomothety x₀ hρ) volume := by
  ext U hU
  rw [smul_apply, smul_eq_mul, Measure.map_apply (affineHomothety x₀ hρ).continuous.measurable hU]
  have hpre : (affineHomothety x₀ hρ) ⁻¹' U = ρ⁻¹ • ((fun y ↦ x₀ + y) ⁻¹' U) := by
    ext w; simp [affineHomothety_apply, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hρ.ne')]
  rw [hpre, Measure.addHaar_smul volume ρ⁻¹, finrank_euclideanSpace_fin,
    abs_of_nonneg (by positivity : 0 ≤ (ρ⁻¹) ^ 2),
    (measurePreserving_add_left volume x₀).measure_preimage hU.nullMeasurableSet, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg ρ), show ρ ^ 2 * (ρ⁻¹) ^ 2 = 1 by field_simp [hρ.ne'],
    ENNReal.ofReal_one, one_mul]

private lemma annularSector_eq_image_affineHomothety (x₀ : E₂) {r_u ρ o θ : ℝ} (hρ : 0 < ρ) :
    annularSector x₀ 0 (r_u * ρ) o θ =
      (affineHomothety x₀ hρ) '' annularSector 0 0 r_u o θ := by
  ext q
  simp only [Set.mem_image, mem_annularSector_iff, dist_zero_right, sub_zero,
    affineHomothety_apply]
  refine ⟨fun ⟨_, hqR, hang⟩ ↦ ⟨ρ⁻¹ • (q - x₀), ⟨norm_nonneg _, ?_, ?_⟩, ?_⟩,
    fun ⟨w, ⟨_, hw1, hang⟩, h⟩ ↦ ?_⟩
  · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ, mul_comm,
      ← dist_eq_norm]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inner_smul_right, mul_assoc]
    exact mul_le_mul_of_nonneg_left hang (inv_nonneg.mpr hρ.le)
  · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  · subst h; refine ⟨dist_nonneg, ?_, ?_⟩
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      nlinarith [hρ.le]
    · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, inner_smul_right, mul_assoc]
      exact mul_le_mul_of_nonneg_left hang hρ.le

private lemma closedBall_eq_image_affineHomothety (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) :
    Metric.closedBall x₀ ρ = (affineHomothety x₀ hρ) '' Metric.closedBall 0 1 := by
  ext q
  simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right, affineHomothety_apply]
  refine ⟨fun hq ↦ ⟨ρ⁻¹ • (q - x₀), ?_, ?_⟩, fun ⟨w, hw, h⟩ ↦ ?_⟩
  · rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), inv_mul_le_iff₀ hρ, mul_one,
      ← dist_eq_norm]
  · rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  · subst h; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
    nlinarith [hρ.le]

private lemma setIntegral_affineHomothety (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) (A : Set E₂)
    (φ : E₂ → ℝ) :
    ∫ q in (affineHomothety x₀ hρ) '' A, ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x₀)) ∂volume =
      ∫ w in A, φ w ∂volume := by
  conv_lhs => rw [volume_eq_smul_map_affineHomothety x₀ hρ]
  rw [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg ρ),
    smul_eq_mul, (affineHomothety x₀ hρ).measurableEmbedding.setIntegral_map,
    (affineHomothety x₀ hρ).injective.preimage_image A]
  have hcomp : (fun w ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (affineHomothety x₀ hρ w - x₀))) =
      fun w ↦ ρ⁻¹ ^ 2 * φ w := by ext w; simp [affineHomothety_apply, smul_smul, hρ.ne']
  rw [hcomp, integral_const_mul, ← mul_assoc,
    show ρ ^ 2 * ρ⁻¹ ^ 2 = 1 by field_simp [hρ.ne'], one_mul]

private lemma integrableOn_affineHomothety (x₀ : E₂) {ρ : ℝ} (hρ : 0 < ρ) {A : Set E₂}
    {φ : E₂ → ℝ} (hφ : IntegrableOn φ A volume) :
    IntegrableOn (fun q ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x₀)))
      ((affineHomothety x₀ hρ) '' A) volume := by
  rw [IntegrableOn, volume_eq_smul_map_affineHomothety x₀ hρ, Measure.restrict_smul,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hρ)).ne' ENNReal.ofReal_ne_top,
    ← IntegrableOn, (affineHomothety x₀ hρ).measurableEmbedding.integrableOn_map_iff,
    (affineHomothety x₀ hρ).injective.preimage_image A]
  have hcomp : ((fun q ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x₀))) ∘ affineHomothety x₀ hρ) =
      fun w ↦ ρ⁻¹ ^ 2 * φ w := by
    ext w; simp [Function.comp_apply, affineHomothety_apply, smul_smul, hρ.ne']
  exact hcomp ▸ hφ.const_mul (ρ⁻¹ ^ 2)

private lemma integrableOn_closedBall_of_sector {φ : E₂ → ℝ} {α : ℝ} (hα : 0 < α)
    (hφ_sector : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume) :
    IntegrableOn φ (Metric.closedBall (0 : E₂) 1) volume := by
  have hint (o : ℝ) : IntegrableOn φ (annularSector 0 0 1 o Real.pi) volume := by
    by_contra hnot
    have hle := hφ_sector o Real.pi Real.pi_pos.le le_rfl
    rw [integral_undef hnot] at hle; nlinarith [Real.pi_pos]
  refine ((hint 0).union (hint Real.pi)).mono_set fun w hw ↦ ?_
  have hdist1 : dist w 0 ≤ 1 := Metric.mem_closedBall.mp hw
  have hunit_pi : unitDir Real.pi = -unitDir 0 := by
    rw [unitDir_pi, unitDir_zero]; ext j; fin_cases j <;> simp
  by_cases hinn : 0 ≤ ⟪unitDir 0, w - 0⟫_ℝ
  · exact Or.inl (mem_annularSector_iff.mpr ⟨dist_nonneg, hdist1, by simpa using hinn⟩)
  · refine Or.inr (mem_annularSector_iff.mpr ⟨dist_nonneg, hdist1, ?_⟩)
    rw [Real.cos_pi_div_two, mul_zero, hunit_pi, inner_neg_left]; linarith

private lemma setIntegral_subset_add_sdiff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {A B : Set E₂} (hAB : A ⊆ B) (hA : MeasurableSet A) (hB : MeasurableSet B) {F : E₂ → E'}
    (hF : IntegrableOn F B volume) :
    ∫ q in B, F q ∂volume = (∫ q in A, F q ∂volume) + (∫ q in B \ A, F q ∂volume) := by
  rw [← setIntegral_union disjoint_sdiff_self_right (hB.diff hA) (hF.mono_set hAB)
    (hF.mono_set Set.sdiff_subset), Set.union_sdiff_cancel hAB]

private lemma setIntegral_inter_add_sdiff {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {C : Set E₂} (hC : MeasurableSet C) (B : Set E₂) (hB : MeasurableSet B) {F : E₂ → E'}
    (hF : IntegrableOn F C volume) :
    ∫ q in C, F q ∂volume = (∫ q in B ∩ C, F q ∂volume) + (∫ q in C \ B, F q ∂volume) := by
  rw [Set.inter_comm B C, ← setIntegral_union
    (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hC.diff hB)
    (hF.mono_set Set.inter_subset_left) (hF.mono_set Set.sdiff_subset), Set.inter_union_sdiff]

private lemma unitSector_inner_integral_ge {φ : E₂ → ℝ} (hφ_nn : ∀ w, 0 ≤ φ w) {α : ℝ}
    (hα : 0 < α) (hφ_sector : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume)
    {M_φ : ℝ} (hM_φ : 0 < M_φ) (hφ_bdd : ∀ w, φ w ≤ M_φ) (o : ℝ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (3 * α / 4) * θ ≤
      ∫ w in annularSector 0 0 (1 - min (1 / 2 : ℝ) (α / (4 * M_φ))) o θ, φ w ∂volume := by
  set δ := min (1 / 2 : ℝ) (α / (4 * M_φ))
  have h1mδ : 0 ≤ 1 - δ := sub_nonneg.mpr ((min_le_left _ _).trans (by norm_num))
  have h1mδ_le : 1 - δ ≤ 1 := sub_le_self _ (lt_min (by norm_num) (div_pos hα (by positivity))).le
  set S := annularSector (0 : E₂) 0 1 o θ; set S_in := annularSector (0 : E₂) 0 (1 - δ) o θ
  set S_ann := annularSector (0 : E₂) (1 - δ) 1 o θ
  have hSin_sub : S_in ⊆ S := annularSector_mono_outerRadius 0 0 o θ h1mδ_le
  have hdiff_sub : S \ S_in ⊆ S_ann := fun w ⟨hwS, hw_not⟩ ↦ by
    obtain ⟨_, hw1, hang⟩ := mem_annularSector_iff.mp hwS
    refine mem_annularSector_iff.mpr ⟨?_, hw1, hang⟩
    by_contra hlt; push Not at hlt
    exact hw_not (mem_annularSector_iff.mpr ⟨dist_nonneg, hlt.le, hang⟩)
  have hint_ball := integrableOn_closedBall_of_sector hα hφ_sector
  have hint_ann : IntegrableOn φ S_ann volume :=
    hint_ball.mono_set (annularSector_subset_closedBall ..)
  have hsplit := setIntegral_subset_add_sdiff hSin_sub (measurableSet_annularSector ..)
    (measurableSet_annularSector ..) (hint_ball.mono_set (annularSector_subset_closedBall ..))
  have hann_le : ∫ w in S \ S_in, φ w ∂volume ≤ (α / 4) * θ := by
    have h1 := setIntegral_mono_set hint_ann (Filter.Eventually.of_forall hφ_nn)
      (Filter.Eventually.of_forall hdiff_sub)
    have h2 : ∫ w in S_ann, φ w ∂volume ≤ ∫ _ in S_ann, M_φ ∂volume :=
      setIntegral_mono_on hint_ann
        (integrableOn_const (hs := (isCompact_annularSector ..).measure_lt_top.ne))
        (measurableSet_annularSector ..) fun w _ ↦ hφ_bdd w
    rw [setIntegral_const, smul_eq_mul, mul_comm (volume.real S_ann) M_φ,
      measureReal_annularSector 0 h1mδ h1mδ_le hθ0 (by linarith [Real.pi_pos])] at h2
    have harea : M_φ * ((θ / 2) * (1 ^ 2 - (1 - δ) ^ 2)) ≤ (α / 4) * θ := by
      have heq : M_φ * (α / (4 * M_φ) * θ) = (α / 4) * θ := by field_simp [hM_φ.ne']
      nlinarith [mul_nonneg hθ0 (sq_nonneg δ), mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (α / (4 * M_φ))) hθ0) hM_φ.le]
    exact h1.trans (h2.trans harea)
  linarith [hφ_sector o θ hθ0 hθπ]

private lemma norm_setIntegral_smul_sub_le {S : Set E₂} (hS : MeasurableSet S) {w : E₂ → ℝ}
    (hw_int : IntegrableOn w S volume) (hw_nn : ∀ q ∈ S, 0 ≤ w q) {x₀ : E₂} {D : ℝ}
    (hdist : ∀ q ∈ S, ‖q - x₀‖ ≤ D) :
    IntegrableOn (fun q ↦ w q • (q - x₀)) S volume ∧
      ‖∫ q in S, w q • (q - x₀) ∂volume‖ ≤ D * ∫ q in S, w q ∂volume := by
  have hint : IntegrableOn (fun q ↦ w q • (q - x₀)) S volume := by
    refine (hw_int.norm.const_mul (max D 0)).mono'
      (hw_int.aestronglyMeasurable.smul (continuous_id.sub continuous_const).aestronglyMeasurable)
      ?_
    rw [ae_restrict_iff' hS]
    refine Filter.Eventually.of_forall fun q hq ↦ ?_
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hdist q hq).trans (le_max_left D 0)) (norm_nonneg _)
  refine ⟨hint, (norm_integral_le_integral_norm _).trans ?_⟩
  rw [← integral_const_mul]
  refine setIntegral_mono_on hint.norm (hw_int.const_mul D) hS fun q hq ↦ ?_
  rw [norm_smul, Real.norm_of_nonneg (hw_nn q hq), mul_comm]
  exact mul_le_mul_of_nonneg_right (hdist q hq) (hw_nn q hq)

private lemma norm_weightedCentroid_sub_le_of_moment {C : Set E₂} (hC_meas : MeasurableSet C)
    {w : E₂ → ℝ} (hw_int : IntegrableOn w C volume) (hw_nn : ∀ q ∈ C, 0 ≤ w q)
    (hMC_pos : 0 < ∫ q in C, w q ∂volume) {x x_star : E₂} {R L : ℝ}
    (hC_diam : ∀ q ∈ C, ‖q - x_star‖ ≤ R)
    (hmom : ‖∫ q in C, w q • (q - x_star) ∂volume‖ ≤ L * ∫ q in C, w q ∂volume) :
    ‖weightedCentroid w C x - x_star‖ ≤ L := by
  have hint_wq : IntegrableOn (fun q ↦ w q • q) C volume := by
    simpa [Pi.add_def, smul_sub, sub_add_cancel] using
      (norm_setIntegral_smul_sub_le hC_meas hw_int hw_nn hC_diam).1.add (hw_int.smul_const x_star)
  have heq : (fun q ↦ w q • (q - x_star)) = fun q ↦ w q • q - w q • x_star := by
    ext q; simp [smul_sub]
  have hsub : weightedCentroid w C x - x_star =
      (∫ q in C, w q ∂volume)⁻¹ • ∫ q in C, w q • (q - x_star) ∂volume := by
    rw [weightedCentroid_of_integral_ne_zero hMC_pos.ne', heq,
      integral_sub hint_wq (hw_int.smul_const x_star), integral_smul_const, smul_sub, smul_smul,
      inv_mul_cancel₀ hMC_pos.ne', one_smul]
  rwa [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hMC_pos.le), ← div_eq_inv_mul,
    div_le_iff₀ hMC_pos]

private lemma bump_dominated_setIntegral_ge {S : Set E₂} (hS : MeasurableSet S) {ρ : ℝ}
    {x_star : E₂} {φ w : E₂ → ℝ} (hφ_meas : Measurable φ) (hφ_nn : ∀ z, 0 ≤ φ z)
    (hw_int : IntegrableOn w S volume)
    (hw_le : ∀ q ∈ S, ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x_star)) ≤ w q) :
    (∫ q in S, ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x_star)) ∂volume) ≤ ∫ q in S, w q ∂volume := by
  have hmeas_b : Measurable (fun q : E₂ ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x_star))) :=
    measurable_const.mul (hφ_meas.comp ((measurable_id.sub_const x_star).const_smul ρ⁻¹))
  have hint_b : IntegrableOn (fun q ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x_star))) S volume := by
    refine hw_int.mono' hmeas_b.aestronglyMeasurable ?_
    rw [ae_restrict_iff' hS]
    exact Filter.Eventually.of_forall fun q hq ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hφ_nn _))]; exact hw_le q hq
  exact setIntegral_mono_on hint_b hw_int hS hw_le

section VoronoiCentroidBounds

variable {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ_open : IsOpen Ω) (hΩ_conv : Convex ℝ Ω)
  (hΩ_bdd : Bornology.IsBounded Ω) {x x_star : EuclideanSpace ℝ (Fin 2)}
  (hx : x ∈ Ω) (hx_star : x_star ∈ Ω)
  {N : ℕ} {s : Fin N → EuclideanSpace ℝ (Fin 2)} {i : Fin N} (hsi : s i = x)
  (hdist : 0 < dist x x_star) (hle : ∀ j : Fin N, dist x_star x ≤ dist x_star (s j))
  (hlt : ∀ j : Fin N, j < i → dist x_star x < dist x_star (s j))
  {r' : ℝ} (hr' : r' ∈ Set.Ioo (0 : ℝ) 1)
include hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'

/-- **Sensor-to-source sector angle ratio bound**:
`sensorSectorAngle Ω x x_star s i r' / sourceSectorAngle Ω x x_star s i r' ≤
max (3 / 2) (2 * r' / (1 - r'))`. -/
theorem sensorSectorAngle_div_sourceSectorAngle_le :
    sensorSectorAngle Ω x x_star s i r' / sourceSectorAngle Ω x x_star s i r' ≤
      max (3 / 2 : ℝ) (2 * r' / (1 - r')) := by
  have hα_u := sourceUpperAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hα_l := sourceLowerAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hhalf (h : ℝ) (hh : Real.arctan (h / (dist x x_star * r')) ∈ Ioo 0 (Real.pi / 2)) :
      Real.arctan (h / (dist x x_star * (1 - r'))) ≤
        max (3 / 2 : ℝ) (2 * r' / (1 - r')) * Real.arctan (h / (dist x x_star * r')) := by
    have heq : Real.arctan (h / (dist x x_star * (1 - r'))) =
        Real.arctan ((r' / (1 - r')) *
          Real.tan (Real.arctan (h / (dist x x_star * r')))) := by
      rw [Real.tan_arctan]; congr 1
      field_simp [hdist.ne', hr'.1.ne', (by linarith [hr'.2] : 1 - r' ≠ 0)]
    rw [heq, show 2 * r' / (1 - r') = 2 * (r' / (1 - r')) by ring, ← div_le_iff₀ hh.1]
    exact arctan_mul_tan_div_le (div_pos hr'.1 (by linarith [hr'.2])) hh
  rw [div_le_iff₀ hθ_src.1, sensorSectorAngle_def, sourceSectorAngle_def, sensorUpperAngle_def,
    sensorLowerAngle_def, sourceUpperAngle_def, sourceLowerAngle_def]
  linarith [hhalf _ (sourceUpperAngle_def Ω x x_star s i r' ▸ hα_u),
    hhalf _ (sourceLowerAngle_def Ω x x_star s i r' ▸ hα_l)]

private lemma setIntegral_scaledBump_subradius_ge {r_u : ℝ} (hr_u1 : r_u ≤ 1) {φ : E₂ → ℝ}
    (hφ_nn : ∀ w, 0 ≤ φ w) (hint_unit : IntegrableOn φ (Metric.closedBall 0 1) volume)
    {c_low : ℝ} (hsec : c_low ≤ ∫ w in annularSector 0 0 r_u
      (Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) +
        (sourceLowerAngle Ω x x_star s i r' - sourceUpperAngle Ω x x_star s i r') / 2)
      (sourceSectorAngle Ω x x_star s i r'), φ w ∂volume) :
    c_low ≤ ∫ q in Metric.closedBall x_star (r_u * (dist x x_star * r')) ∩
        Metric.domainVoronoiCell Ω s i,
      (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ∂volume := by
  set ρ := dist x x_star * r'
  set o_s := Real.arctan2 (x 1 - x_star 1) (x 0 - x_star 0) +
    (sourceLowerAngle Ω x x_star s i r' - sourceUpperAngle Ω x x_star s i r') / 2
  set θ_s := sourceSectorAngle Ω x x_star s i r'
  have hρ_pos : 0 < ρ := mul_pos hdist hr'.1
  have hρ_sub : r_u * ρ ≤ ρ := by nlinarith
  set g : E₂ → ℝ := fun q ↦ ρ⁻¹ ^ 2 * φ (ρ⁻¹ • (q - x_star))
  have hint_sub : IntegrableOn g (Metric.closedBall x_star (r_u * ρ)) volume :=
    (closedBall_eq_image_affineHomothety x_star hρ_pos ▸
      integrableOn_affineHomothety x_star hρ_pos hint_unit).mono_set
        (Metric.closedBall_subset_closedBall hρ_sub)
  have hscale : ∫ q in annularSector x_star 0 (r_u * ρ) o_s θ_s, g q ∂volume =
      ∫ w in annularSector 0 0 r_u o_s θ_s, φ w ∂volume := by
    rw [annularSector_eq_image_affineHomothety x_star hρ_pos]
    exact setIntegral_affineHomothety x_star hρ_pos _ φ
  have hsub := annularSector_subradius_subset_closedBall_inter_closure_domainVoronoiCell
    hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr' hρ_sub
  have hmono := setIntegral_mono_set (hint_sub.mono_set Set.inter_subset_left)
    (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (hφ_nn _))
    (Filter.Eventually.of_forall hsub)
  have hae : (Metric.closedBall x_star (r_u * ρ) ∩ closure (Metric.domainVoronoiCell Ω s i) :
      Set E₂) =ᵐ[volume]
      (Metric.closedBall x_star (r_u * ρ) ∩ Metric.domainVoronoiCell Ω s i : Set E₂) := by
    refine ae_eq_set.2 ⟨measure_mono_null ?_
      ((Metric.convex_domainVoronoiCell hΩ_conv s i).addHaar_frontier volume), ?_⟩
    · exact fun q ⟨⟨hqB, hqK⟩, hq_not⟩ ↦ ⟨hqK, fun hqint ↦ hq_not ⟨hqB, interior_subset hqint⟩⟩
    · simp [Set.sdiff_eq_empty.mpr (Set.inter_subset_inter_right _ subset_closure)]
  linarith [setIntegral_congr_set (f := g) hae]

/-- **Polar-scaling sector integral lower bound**: for nonnegative `φ : ℝ² → ℝ` integrating to
`≥ α * θ` on every unit-disk sector of aperture `θ ∈ [0, π]`, the scaled bump on
`closedBall x_star (dist x x_star * r') ∩ domainVoronoiCell Ω s i` integrates to at least
`α * sourceSectorAngle`. -/
theorem setIntegral_scaledBump_ge
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_nonneg : ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ φ w)
    {α : ℝ} (hφ_sector : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume) :
    α * sourceSectorAngle Ω x x_star s i r' ≤
      ∫ q in Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
        (dist x x_star * r')⁻¹ ^ 2 *
          φ ((dist x x_star * r')⁻¹ • (q - x_star)) ∂volume := by
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  by_cases hα : α ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hα hθ_src.1.le).trans
      (integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (hφ_nonneg _))
  push Not at hα
  simpa only [one_mul] using setIntegral_scaledBump_subradius_ge hΩ_open hΩ_conv hΩ_bdd hx hx_star
    hsi hdist hle hlt hr' le_rfl hφ_nonneg (integrableOn_closedBall_of_sector hα hφ_sector)
    (hφ_sector _ _ hθ_src.1.le hθ_src.2.le)

/-- **Inner sub-radius scaled-bump integral lower bound**: when `φ ≤ M_φ` (`0 < M_φ`) and `0 < α`,
for `δ = min (1 / 2) (α / (4 * M_φ))`, the scaled bump on the shrunk ball
`closedBall x_star ((1 - δ) * (dist x x_star * r')) ∩ domainVoronoiCell Ω s i` integrates to at
least `(3 * α / 4) * sourceSectorAngle`. -/
theorem setIntegral_scaledBump_inner_ge
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_nonneg : ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ φ w)
    {α : ℝ} (hα : 0 < α)
    (hφ_sector : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume)
    {M_φ : ℝ} (hM_φ : 0 < M_φ) (hφ_bdd : ∀ w : EuclideanSpace ℝ (Fin 2), φ w ≤ M_φ) :
    (3 * α / 4) * sourceSectorAngle Ω x x_star s i r' ≤
      ∫ q in Metric.closedBall x_star
          ((1 - min (1 / 2 : ℝ) (α / (4 * M_φ))) * (dist x x_star * r')) ∩
          Metric.domainVoronoiCell Ω s i,
        (dist x x_star * r')⁻¹ ^ 2 *
          φ ((dist x x_star * r')⁻¹ • (q - x_star)) ∂volume := by
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hδ_pos : 0 < min (1 / 2 : ℝ) (α / (4 * M_φ)) :=
    lt_min (by norm_num) (div_pos hα (by positivity))
  exact setIntegral_scaledBump_subradius_ge hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt
    hr' (by linarith) hφ_nonneg (integrableOn_closedBall_of_sector hα hφ_sector)
    (unitSector_inner_integral_ge hφ_nonneg hα hφ_sector hM_φ hφ_bdd _ hθ_src.1.le hθ_src.2.le)

section CentroidWithBump

variable {R : ℝ} (hR0 : 0 ≤ R) (hΩ_diam : Metric.diam Ω ≤ R)
  {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ_meas : Measurable φ)
  (hφ_nonneg : ∀ w : EuclideanSpace ℝ (Fin 2), 0 ≤ φ w) {α : ℝ} (hα : 0 < α)
  (hφ_sector : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
    α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume)

private lemma integral_in_and_total_pos
    (hφ_m : Measurable φ) (hφ_nn : ∀ w, 0 ≤ φ w) (hα' : 0 < α)
    (hφ_sec : ∀ o θ : ℝ, 0 ≤ θ → θ ≤ Real.pi →
      α * θ ≤ ∫ w in annularSector 0 0 1 o θ, φ w ∂volume)
    {w : E₂ → ℝ} (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume)
    (hw_nn : ∀ q ∈ Metric.domainVoronoiCell Ω s i, 0 ≤ w q)
    (hw_in : ∀ q ∈ Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
      (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ≤ w q) :
    α * sourceSectorAngle Ω x x_star s i r' ≤
        ∫ q in Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
          w q ∂volume ∧
      0 < ∫ q in Metric.domainVoronoiCell Ω s i, w q ∂volume := by
  set C := Metric.domainVoronoiCell Ω s i
  set B := Metric.closedBall x_star (dist x x_star * r')
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hMin_ge : α * sourceSectorAngle Ω x x_star s i r' ≤ ∫ q in B ∩ C, w q ∂volume :=
    (setIntegral_scaledBump_ge hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
      hφ_nn hφ_sec).trans
      (bump_dominated_setIntegral_ge (isClosed_closedBall.measurableSet.inter hC_meas) hφ_m
        hφ_nn (hw_int.mono_set Set.inter_subset_right) hw_in)
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hMin_pos : 0 < ∫ q in B ∩ C, w q ∂volume := lt_of_lt_of_le (mul_pos hα' hθ_src.1) hMin_ge
  have hMout_nn : 0 ≤ ∫ q in C \ B, w q ∂volume :=
    setIntegral_nonneg (hC_meas.diff isClosed_closedBall.measurableSet) fun q hq ↦ hw_nn q hq.1
  have hsplit := setIntegral_inter_add_sdiff hC_meas B isClosed_closedBall.measurableSet hw_int
  exact ⟨hMin_ge, by linarith⟩

include hR0 hΩ_diam

private lemma setIntegral_out_domainVoronoiCell_le {w : E₂ → ℝ}
    (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume) {β : ℝ} (hβ : 0 ≤ β)
    (hw_out : ∀ q ∈ Metric.domainVoronoiCell Ω s i \
      Metric.closedBall x_star (dist x x_star * r'), w q ≤ β) :
    ∫ q in Metric.domainVoronoiCell Ω s i \ Metric.closedBall x_star (dist x x_star * r'),
        w q ∂volume ≤
      β * (R ^ 2 / 2) * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) *
        sourceSectorAngle Ω x x_star s i r' := by
  set C := Metric.domainVoronoiCell Ω s i; set B := Metric.closedBall x_star (dist x x_star * r')
  have hCdiff_meas : MeasurableSet (C \ B) :=
    (Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i).diff
      isClosed_closedBall.measurableSet
  obtain ⟨M₀, hM₀⟩ := hΩ_bdd.subset_closedBall x_star
  have hC_fin : volume C ≠ ⊤ := ne_top_of_le_ne_top
    (isCompact_closedBall x_star M₀).measure_lt_top.ne
    (measure_mono ((Metric.domainVoronoiCell_subset_domain Ω s i).trans hM₀))
  have h1 : ∫ q in C \ B, w q ∂volume ≤ β * volume.real (C \ B) := by
    simpa [mul_comm] using setIntegral_mono_on (hw_int.mono_set Set.sdiff_subset)
      (integrableOn_const (hs := ne_top_of_le_ne_top hC_fin (measure_mono Set.sdiff_subset)))
      hCdiff_meas hw_out
  have hvol_diff := measureReal_mono (s₁ := C \ B) (s₂ := C) Set.sdiff_subset hC_fin
  have hvol_C := measureReal_domainVoronoiCell_le hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist
    hle hlt hr' hR0 hΩ_diam
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hsens_le := (div_le_iff₀ hθ_src.1).mp (sensorSectorAngle_div_sourceSectorAngle_le hΩ_open
    hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr')
  have hvol_bound : volume.real C ≤ (R ^ 2 / 2) * ((max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) *
      sourceSectorAngle Ω x x_star s i r') :=
    hvol_C.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  linarith [mul_le_mul_of_nonneg_left (hvol_diff.trans hvol_bound) hβ,
    show β * ((R ^ 2 / 2) * ((max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) *
      sourceSectorAngle Ω x x_star s i r')) = β * (R ^ 2 / 2) *
      (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) * sourceSectorAngle Ω x x_star s i r' by ring]

include hφ_meas hφ_nonneg hα hφ_sector

section CentroidFixedWeight

variable {w : EuclideanSpace ℝ (Fin 2) → ℝ}
  (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume)
  (hw_nn : ∀ q ∈ Metric.domainVoronoiCell Ω s i, 0 ≤ w q)
  (hw_in : ∀ q ∈ Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
    (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ≤ w q)
  {β : ℝ} (hβ : 0 ≤ β)
  (hw_out : ∀ q ∈ Metric.domainVoronoiCell Ω s i \
    Metric.closedBall x_star (dist x x_star * r'), w q ≤ β)
include hw_int hw_nn hw_in hβ hw_out

private lemma norm_weightedCentroid_sub_le_of_inner_moment {L : ℝ}
    (hinner : ‖∫ q in Metric.closedBall x_star (dist x x_star * r') ∩
        Metric.domainVoronoiCell Ω s i, w q • (q - x_star) ∂volume‖ +
      R * (β * (R ^ 2 / 2) * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) *
        sourceSectorAngle Ω x x_star s i r') ≤
      L * ∫ q in Metric.domainVoronoiCell Ω s i, w q ∂volume) :
    ‖weightedCentroid w (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤ L := by
  set C := Metric.domainVoronoiCell Ω s i; set B := Metric.closedBall x_star (dist x x_star * r')
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hMC_pos := (integral_in_and_total_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt
    hr' hφ_meas hφ_nonneg hα hφ_sector hw_int hw_nn hw_in).2
  have hC_diam : ∀ q ∈ C, ‖q - x_star‖ ≤ R := fun q hq ↦
    (dist_eq_norm q x_star ▸ Metric.dist_le_diam_of_mem hΩ_bdd
      (Metric.mem_domainVoronoiCell_iff.mp hq).1 hx_star).trans hΩ_diam
  obtain ⟨hint_d, _⟩ := norm_setIntegral_smul_sub_le hC_meas hw_int hw_nn hC_diam
  obtain ⟨_, hnorm_out⟩ := norm_setIntegral_smul_sub_le (S := C \ B)
    (hC_meas.diff isClosed_closedBall.measurableSet) (hw_int.mono_set Set.sdiff_subset)
    (fun q hq ↦ hw_nn q hq.1) (fun q hq ↦ hC_diam q hq.1)
  have hdiff := setIntegral_inter_add_sdiff hC_meas B isClosed_closedBall.measurableSet hint_d
  have hMout := mul_le_mul_of_nonneg_left (setIntegral_out_domainVoronoiCell_le hΩ_open hΩ_conv
    hΩ_bdd hx hx_star hsi hdist hle hlt hr' hR0 hΩ_diam hw_int hβ hw_out) hR0
  refine norm_weightedCentroid_sub_le_of_moment hC_meas hw_int hw_nn hMC_pos hC_diam ?_
  have htri : ‖∫ q in C, w q • (q - x_star) ∂volume‖ ≤
      ‖∫ q in B ∩ C, w q • (q - x_star) ∂volume‖ + R * ∫ q in C \ B, w q ∂volume := by
    rw [hdiff]; exact (norm_add_le _ _).trans (add_le_add le_rfl hnorm_out)
  linarith

private lemma norm_weightedCentroid_sub_le :
    ‖weightedCentroid w (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤
      dist x x_star * r' +
        β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) / (2 * α) := by
  set C := Metric.domainVoronoiCell Ω s i; set ρ := dist x x_star * r'
  set B := Metric.closedBall x_star ρ; set K := max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  obtain ⟨hMin_ge, _⟩ := integral_in_and_total_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist
    hle hlt hr' hφ_meas hφ_nonneg hα hφ_sector hw_int hw_nn hw_in
  have hBC_le : ∫ q in B ∩ C, w q ∂volume ≤ ∫ q in C, w q ∂volume :=
    setIntegral_mono_set hw_int (ae_restrict_of_forall_mem hC_meas hw_nn)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  obtain ⟨_, hnorm_in⟩ := norm_setIntegral_smul_sub_le (S := B ∩ C)
    (isClosed_closedBall.measurableSet.inter hC_meas) (hw_int.mono_set Set.inter_subset_right)
    (fun q hq ↦ hw_nn q hq.2) (fun q hq ↦ dist_eq_norm q x_star ▸ Metric.mem_closedBall.mp hq.1)
  have hterm1 : ρ * (∫ q in B ∩ C, w q ∂volume) ≤ ρ * (∫ q in C, w q ∂volume) :=
    mul_le_mul_of_nonneg_left hBC_le (mul_nonneg dist_nonneg hr'.1.le)
  have hcoeff_nn : 0 ≤ β * R ^ 3 * K / (2 * α) :=
    div_nonneg (mul_nonneg (mul_nonneg hβ (pow_nonneg hR0 3)) (by positivity)) (by linarith)
  have hterm2 : R * (β * (R ^ 2 / 2) * K * sourceSectorAngle Ω x x_star s i r') ≤
      (β * R ^ 3 * K / (2 * α)) * (∫ q in C, w q ∂volume) := by
    rw [show R * (β * (R ^ 2 / 2) * K * sourceSectorAngle Ω x x_star s i r') =
      (β * R ^ 3 * K / (2 * α)) * (α * sourceSectorAngle Ω x x_star s i r') by
        field_simp [hα.ne']]
    exact mul_le_mul_of_nonneg_left (hMin_ge.trans hBC_le) hcoeff_nn
  refine norm_weightedCentroid_sub_le_of_inner_moment hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist
    hle hlt hr' hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int hw_nn hw_in hβ hw_out ?_
  linarith

private lemma norm_weightedCentroid_sub_le_mul {r : ℝ}
    (hr : r' + β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) /
      (2 * α * dist x x_star) ≤ r) :
    ‖weightedCentroid w (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤ r * dist x x_star := by
  refine (norm_weightedCentroid_sub_le hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
    hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int hw_nn hw_in hβ hw_out).trans ?_
  have h1 := mul_le_mul_of_nonneg_right hr hdist.le
  have h2 : (r' + β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) /
      (2 * α * dist x x_star)) * dist x x_star =
      dist x x_star * r' +
        β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) / (2 * α) := by
    field_simp [hdist.ne']
  linarith

private lemma norm_weightedCentroid_sub_le_mul_of_bdd
    {M_φ : ℝ} (hM_φ : 0 < M_φ) (hφ_bdd : ∀ w : EuclideanSpace ℝ (Fin 2), φ w ≤ M_φ)
    (hβ_le : β ≤ 3 * α * min (1 / 2 : ℝ) (α / (4 * M_φ)) * (dist x x_star * r') /
      (2 * (R + 1) ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1))) :
    ‖weightedCentroid w (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤
      r' * dist x x_star := by
  set C := Metric.domainVoronoiCell Ω s i; set ρ := dist x x_star * r'
  set δ := min (1 / 2 : ℝ) (α / (4 * M_φ)); set K := max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1
  have hρ_pos : 0 < ρ := mul_pos hdist hr'.1
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hα (by positivity))
  have hρ_sub_le : (1 - δ) * ρ ≤ ρ := by nlinarith
  set C₁ := Metric.closedBall x_star ((1 - δ) * ρ) ∩ C; set BC := Metric.closedBall x_star ρ ∩ C
  have hC₁_BC : C₁ ⊆ BC := Set.inter_subset_inter_left C (closedBall_subset_closedBall hρ_sub_le)
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hC₁_meas : MeasurableSet C₁ := isClosed_closedBall.measurableSet.inter hC_meas
  have hBC_meas : MeasurableSet BC := isClosed_closedBall.measurableSet.inter hC_meas
  have hM_BC := setIntegral_subset_add_sdiff hC₁_BC hC₁_meas hBC_meas
    (hw_int.mono_set Set.inter_subset_right)
  have hBC_le : ∫ q in BC, w q ∂volume ≤ ∫ q in C, w q ∂volume :=
    setIntegral_mono_set hw_int (ae_restrict_of_forall_mem hC_meas hw_nn)
      (Filter.Eventually.of_forall Set.inter_subset_right)
  have hM₁_ge : (3 * α / 4) * sourceSectorAngle Ω x x_star s i r' ≤ ∫ q in C₁, w q ∂volume :=
    (setIntegral_scaledBump_inner_ge hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
      hφ_nonneg hα hφ_sector hM_φ hφ_bdd).trans
      (bump_dominated_setIntegral_ge hC₁_meas hφ_meas hφ_nonneg
        (hw_int.mono_set (hC₁_BC.trans Set.inter_subset_right)) fun q hq ↦ hw_in q (hC₁_BC hq))
  obtain ⟨hint_BC, _⟩ := norm_setIntegral_smul_sub_le hBC_meas
    (hw_int.mono_set Set.inter_subset_right) (fun q hq ↦ hw_nn q hq.2)
    (fun q hq ↦ dist_eq_norm q x_star ▸ Metric.mem_closedBall.mp hq.1)
  obtain ⟨_, hnorm₁⟩ := norm_setIntegral_smul_sub_le hC₁_meas (hw_int.mono_set
    (hC₁_BC.trans Set.inter_subset_right)) (fun q hq ↦ hw_nn q hq.2)
    (fun q hq ↦ dist_eq_norm q x_star ▸ Metric.mem_closedBall.mp hq.1)
  obtain ⟨_, hnorm₂⟩ := norm_setIntegral_smul_sub_le (hBC_meas.diff hC₁_meas)
    (hw_int.mono_set (Set.sdiff_subset.trans Set.inter_subset_right)) (fun q hq ↦ hw_nn q hq.1.2)
    (fun q hq ↦ dist_eq_norm q x_star ▸ Metric.mem_closedBall.mp hq.1.1)
  have htri_BC : ‖∫ q in BC, w q • (q - x_star) ∂volume‖ ≤
      ((1 - δ) * ρ) * (∫ q in C₁, w q ∂volume) + ρ * (∫ q in BC \ C₁, w q ∂volume) := by
    rw [setIntegral_subset_add_sdiff hC₁_BC hC₁_meas hBC_meas hint_BC]
    exact (norm_add_le _ _).trans (add_le_add hnorm₁ hnorm₂)
  have hθ_src := sourceSectorAngle_mem_Ioo hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
  have hβ_mul : β * (2 * (R + 1) ^ 3 * K) ≤ 3 * α * δ * ρ :=
    (le_div_iff₀ (by positivity)).mp hβ_le
  have htail : R * (β * (R ^ 2 / 2) * K * sourceSectorAngle Ω x x_star s i r') ≤
      δ * ρ * (∫ q in C₁, w q ∂volume) := by
    have hfactor : 0 ≤ β * K * (sourceSectorAngle Ω x x_star s i r' / 2) :=
      mul_nonneg (mul_nonneg hβ (by positivity)) (by linarith [hθ_src.1])
    have h2 : R * (β * (R ^ 2 / 2) * K * sourceSectorAngle Ω x x_star s i r') ≤
        (β * (2 * (R + 1) ^ 3 * K)) * (sourceSectorAngle Ω x x_star s i r' / 4) := by
      nlinarith [mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hR0 (le_add_of_nonneg_right zero_le_one) 3) hfactor]
    linarith [mul_le_mul_of_nonneg_right hβ_mul
      (by linarith [hθ_src.1] : 0 ≤ sourceSectorAngle Ω x x_star s i r' / 4),
      mul_le_mul_of_nonneg_left hM₁_ge (mul_pos hδ_pos hρ_pos).le]
  refine norm_weightedCentroid_sub_le_of_inner_moment hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist
    hle hlt hr' hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int hw_nn hw_in hβ hw_out ?_
  nlinarith [hρ_pos.le, hM_BC, hBC_le, mul_comm r' (dist x x_star)]

end CentroidFixedWeight

/-- **Additive Voronoi cell centroid error bound**: for any globally nonnegative measurable
density `w` dominating the scaled bump on
`closedBall x_star (dist x x_star * r') ∩ domainVoronoiCell` and bounded by `β` outside
`closedBall x_star (dist x x_star * r')`, the metric cell centroid of
`domainVoronoiCell Ω s i` under `volume.withDensity (fun q ↦ ENNReal.ofReal (w q))` satisfies
`‖Metric.cellCentroid ... - x_star‖ ≤ dist x x_star * r' + β * R^3 * K(r') / (2 * α)`. -/
theorem norm_cellCentroid_withDensity_sub_le
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_meas : Measurable w)
    (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume)
    (hw_nn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ w q)
    (hw_in : ∀ q ∈ Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
      (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ≤ w q)
    {β : ℝ} (hβ : 0 ≤ β)
    (hw_out : ∀ q ∈ Metric.domainVoronoiCell Ω s i \
      Metric.closedBall x_star (dist x x_star * r'), w q ≤ β) :
    ‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
        (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤
      dist x x_star * r' +
        β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) / (2 * α) := by
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hMC_pos := (integral_in_and_total_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt
    hr' hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in).2
  rw [← weightedCentroid_eq_cellCentroid_withDensity hw_meas hw_nn hC_meas hw_int hMC_pos x]
  exact norm_weightedCentroid_sub_le hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
    hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in hβ hw_out

/-- **Centroid contraction bound for `Metric.cellCentroid`**: under the hypotheses of
`norm_cellCentroid_withDensity_sub_le`, if
`r' + β * R ^ 3 * (max (3 / 2) (2 * r' / (1 - r')) + 1) / (2 * α * dist x x_star) ≤ r`, then
`‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
(domainVoronoiCell Ω s i) x - x_star‖ ≤ r * dist x x_star`. -/
theorem norm_cellCentroid_withDensity_sub_le_mul
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_meas : Measurable w)
    (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume)
    (hw_nn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ w q)
    (hw_in : ∀ q ∈ Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
      (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ≤ w q)
    {β : ℝ} (hβ : 0 ≤ β)
    (hw_out : ∀ q ∈ Metric.domainVoronoiCell Ω s i \
      Metric.closedBall x_star (dist x x_star * r'), w q ≤ β)
    {r : ℝ}
    (hr : r' + β * R ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1) /
      (2 * α * dist x x_star) ≤ r) :
    ‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
        (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤ r * dist x x_star := by
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hMC_pos := (integral_in_and_total_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt
    hr' hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in).2
  rw [← weightedCentroid_eq_cellCentroid_withDensity hw_meas hw_nn hC_meas hw_int hMC_pos x]
  exact norm_weightedCentroid_sub_le_mul hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt hr'
    hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in hβ hw_out hr

/-- **Exact-`r'` centroid contraction bound for bounded bumps**: when `φ ≤ M_φ` (`0 < M_φ`) and
`β ≤ 3 * α * δ * (dist x x_star * r') / (2 * (R + 1) ^ 3 * (max (3 / 2) (2 * r' / (1 - r')) + 1))`
for `δ = min (1 / 2) (α / (4 * M_φ))`, the inner-ball slack absorbs the outer tail so
`‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
(domainVoronoiCell Ω s i) x - x_star‖ ≤ r' * dist x x_star`. -/
theorem norm_cellCentroid_withDensity_sub_le_mul_of_bdd
    {w : EuclideanSpace ℝ (Fin 2) → ℝ} (hw_meas : Measurable w)
    (hw_int : IntegrableOn w (Metric.domainVoronoiCell Ω s i) volume)
    (hw_nn : ∀ q : EuclideanSpace ℝ (Fin 2), 0 ≤ w q)
    (hw_in : ∀ q ∈ Metric.closedBall x_star (dist x x_star * r') ∩ Metric.domainVoronoiCell Ω s i,
      (dist x x_star * r')⁻¹ ^ 2 * φ ((dist x x_star * r')⁻¹ • (q - x_star)) ≤ w q)
    {β : ℝ} (hβ : 0 ≤ β)
    (hw_out : ∀ q ∈ Metric.domainVoronoiCell Ω s i \
      Metric.closedBall x_star (dist x x_star * r'), w q ≤ β)
    {M_φ : ℝ} (hM_φ : 0 < M_φ) (hφ_bdd : ∀ w : EuclideanSpace ℝ (Fin 2), φ w ≤ M_φ)
    (hβ_le : β ≤ 3 * α * min (1 / 2 : ℝ) (α / (4 * M_φ)) * (dist x x_star * r') /
      (2 * (R + 1) ^ 3 * (max (3 / 2 : ℝ) (2 * r' / (1 - r')) + 1))) :
    ‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
        (Metric.domainVoronoiCell Ω s i) x - x_star‖ ≤ r' * dist x x_star := by
  have hC_meas := Metric.measurableSet_domainVoronoiCell hΩ_open.measurableSet s i
  have hMC_pos := (integral_in_and_total_pos hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist hle hlt
    hr' hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in).2
  rw [← weightedCentroid_eq_cellCentroid_withDensity hw_meas hw_nn hC_meas hw_int hMC_pos x]
  exact norm_weightedCentroid_sub_le_mul_of_bdd hΩ_open hΩ_conv hΩ_bdd hx hx_star hsi hdist
    hle hlt hr' hR0 hΩ_diam hφ_meas hφ_nonneg hα hφ_sector hw_int (fun q _ ↦ hw_nn q) hw_in hβ
    hw_out hM_φ hφ_bdd hβ_le

end CentroidWithBump
end VoronoiCentroidBounds

private lemma dist_planarPoint_sq_c (a b c d : ℝ) :
    dist (planarPoint a b) (planarPoint c d) ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  simp [dist_sq_eq]

private lemma diskWitness_dist_one : dist (planarPoint 0 0) (planarPoint 1 0) = 1 := by
  rw [← Real.sqrt_sq dist_nonneg, dist_planarPoint_sq_c]; norm_num

/-- Concrete 2D disk witness verifying `sensorSectorAngle / sourceSectorAngle ≤ 2`. -/
theorem diskWitness_angle_ratio_bound :
    sensorSectorAngle diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
        diskWitnessSites 1 (1 / 2) /
      sourceSectorAngle diskWitnessDomain (planarPoint 0 0) (planarPoint 1 0)
        diskWitnessSites 1 (1 / 2) ≤ 2 := by
  rw [diskWitness_sensorSectorAngle, diskWitness_sourceSectorAngle,
    div_self (mul_ne_zero two_ne_zero
      (Real.arctan_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).ne')]; norm_num

/-- Concrete 2D disk witness verifying strict centroid contraction
`‖Metric.cellCentroid (volume.withDensity ...) C (0, 0) - (1, 0)‖ ≤`
`(692 / 1000) * dist (0, 0) (1, 0)`. -/
theorem diskWitness_centroid_contraction :
    let φ : EuclideanSpace ℝ (Fin 2) → ℝ := Set.indicator (Metric.closedBall 0 1) (fun _ ↦ 1)
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun q ↦
      (1 / 1000 : ℝ) + 4 * φ ((2 : ℝ) • (q - planarPoint 1 0))
    ‖Metric.cellCentroid (volume.withDensity (fun q ↦ ENNReal.ofReal (w q)))
        (Metric.domainVoronoiCell diskWitnessDomain diskWitnessSites 1)
        (planarPoint 0 0) - planarPoint 1 0‖ ≤
      (692 / 1000 : ℝ) * dist (planarPoint 0 0) (planarPoint 1 0) := by
  intro φ w
  have hzero : (0 : E₂) = planarPoint 0 0 := by ext j; fin_cases j <;> simp
  have hφ_meas : Measurable φ := measurable_const.indicator isClosed_closedBall.measurableSet
  have hφ_nn : ∀ z, 0 ≤ φ z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) z
  have hw_meas : Measurable w := measurable_const.add
    (measurable_const.mul (hφ_meas.comp ((measurable_id.sub_const _).const_smul (2 : ℝ))))
  refine norm_cellCentroid_withDensity_sub_le_mul (diskWitnessDomain_def ▸ isOpen_ball)
    (diskWitnessDomain_def ▸ convex_ball 0 2) (diskWitnessDomain_def ▸ isBounded_ball) ?_ ?_
    (by simp [diskWitnessSites_def]) (by rw [diskWitness_dist_one]; exact zero_lt_one) ?_ ?_
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) (by norm_num : (0 : ℝ) ≤ 4)
    (diskWitnessDomain_def ▸ (diam_ball (x := (0 : E₂)) (by norm_num)).trans (by norm_num))
    hφ_meas hφ_nn (by norm_num : (0 : ℝ) < 1 / 2) ?_ hw_meas ?_
    (fun _ ↦ add_nonneg (by norm_num) (mul_nonneg (by norm_num) (hφ_nn _)))
    ?_ (by norm_num : (0 : ℝ) ≤ 1 / 1000) ?_ ?_
  · rw [diskWitnessDomain_def, mem_ball, hzero, dist_self]; norm_num
  · rw [diskWitnessDomain_def, mem_ball, hzero, dist_comm, diskWitness_dist_one]; norm_num
  · rw [Fin.forall_fin_two]; simp only [diskWitnessSites_def, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨by rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_planarPoint_sq_c,
      dist_planarPoint_sq_c]; norm_num, le_rfl⟩
  · intro j hj; obtain rfl : j = 0 := by omega
    rw [← sq_lt_sq₀ dist_nonneg dist_nonneg]
    simp only [diskWitnessSites_def, Matrix.cons_val_zero, dist_planarPoint_sq_c]; norm_num
  · intro o θ hθ0 _
    rw [setIntegral_congr_fun (measurableSet_annularSector ..) fun z hz ↦
      Set.indicator_of_mem (annularSector_subset_closedBall _ _ _ _ _ hz) _, setIntegral_const,
      smul_eq_mul, mul_one, measureReal_annularSector_zero 0 zero_le_one hθ0
        (by linarith [Real.pi_pos])]
    linarith
  · have hC_fin : volume (Metric.domainVoronoiCell diskWitnessDomain diskWitnessSites 1) < ⊤ :=
      lt_of_le_of_lt (measure_mono ((Metric.domainVoronoiCell_subset_domain _ _ _).trans
        (diskWitnessDomain_def ▸ Metric.ball_subset_closedBall)))
        (isCompact_closedBall (0 : E₂) 2).measure_lt_top
    refine (integrableOn_const (C := (5 : ℝ)) (hs := hC_fin.ne)).mono'
      hw_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun q ↦ ?_)
    have hφ_le : φ ((2 : ℝ) • (q - planarPoint 1 0)) ≤ 1 := by
      by_cases hmem : (2 : ℝ) • (q - planarPoint 1 0) ∈ Metric.closedBall 0 1 <;> simp [φ, hmem]
    have hφ_nn' := hφ_nn ((2 : ℝ) • (q - planarPoint 1 0))
    dsimp only [w]; rw [Real.norm_of_nonneg (by positivity)]; linarith
  · intro q _
    dsimp only [w]
    rw [diskWitness_dist_one, show (1 * (1 / 2 : ℝ))⁻¹ ^ 2 = 4 by norm_num,
      show (1 * (1 / 2 : ℝ))⁻¹ = 2 by norm_num]; linarith
  · rintro q ⟨_, hq_notB⟩
    rw [diskWitness_dist_one] at hq_notB
    have hnot : (2 : ℝ) • (q - planarPoint 1 0) ∉ Metric.closedBall (0 : E₂) 1 := fun hmem ↦
      hq_notB (by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by norm_num)] at hmem
        rw [Metric.mem_closedBall, dist_eq_norm]; linarith)
    dsimp only [w, φ]; rw [Set.indicator_of_notMem hnot, mul_zero, add_zero]
  · rw [diskWitness_dist_one]; norm_num

end EuclideanGeometry

end
