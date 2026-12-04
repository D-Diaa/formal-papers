module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.BoundaryDiffeo

import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Surface-to-Plane Area Formula and Quantitative $H^{1/2}$ Localization

This module establishes the surface-to-plane integration formula for the flattening diffeomorphism
`MeasureTheory.chartFlattenMap` and proves the quantitative
$H^{1/2}(\partial U_1) \to H^{1/2}(\mathbb{R}^2)$ localization bound for boundary flux jumps.

## Main declarations

* `MeasureTheory.hausdorff2Scale`, `MeasureTheory.chartSurfaceWeight`: surface-measure Jacobian
  weight on $\mathbb{R}^2$.
* `MeasureTheory.integral_interface_comp_chartUnflattenMap_eq`: exact surface-to-plane flux jump
  integral identity.
* `MeasureTheory.exists_localized_boundary_gagliardo_bound`: quantitative $H^{1/2}(\mathbb{R}^2)$
  localization estimate for boundary flux jumps.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace MeasureTheory

private abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

private lemma verticalCoord_euclid3 (x : Euclid3) : verticalCoord x = x 2 := by
  simp

/-! ### Surface-to-plane area formula and quantitative $H^{1/2}$ localization -/

/-- The positive Euclidean-to-Hausdorff scaling factor $c_2 > 0$ such that
$\mu_{HE}^2 = c_2 \cdot \mathcal{H}^2$. -/
def hausdorff2Scale : ℝ :=
  (Measure.addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin 2))) μH[(2 : ℕ)] : ℝ)

theorem hausdorff2Scale_pos : 0 < hausdorff2Scale := by
  have hne : Measure.addHaarScalarFactor (volume : Measure Euclid2) μH[(2 : ℕ)] ≠ 0 :=
    Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2
  exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hne)

/-- Localized surface Jacobian weight $w_{C,\theta}(y') = c_2^{-1} \theta(y')
\sqrt{1 + \|D\psi(y')\|^2}$ pulling $\mathcal{H}^2$-integrals on a graph chart back to
$\mathbb{R}^2$. -/
def chartSurfaceWeight (C : BoundaryGraphChart 3) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  hausdorff2Scale⁻¹ * θ y' * Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)

@[simp] theorem chartSurfaceWeight_zero (C : BoundaryGraphChart 3)
    (y' : EuclideanSpace ℝ (Fin 2)) :
    chartSurfaceWeight C 0 y' = 0 := by
  simp [chartSurfaceWeight]

/-- Rigid isometry between `WithLp 2 (ℝ × Euclid2)` and `Euclid3` adapted to a graph chart `C`. -/
private def chartGraphIso (C : BoundaryGraphChart 3) : WithLp 2 (ℝ × Euclid2) ≃ᵢ Euclid3 where
  toFun p := C.fromCoord (@euclideanSplitJoin 3 (WithLp.snd p) (WithLp.fst p))
  invFun x := WithLp.toLp 2 (verticalCoord (C.toCoord x), tangentialCoord (C.toCoord x))
  left_inv p := by
    apply WithLp.ofLp_injective
    ext <;> simp [BoundaryGraphChart.toCoord_fromCoord, tangentialCoord_euclideanSplitJoin]
  right_inv x := by
    change C.fromCoord (euclideanSplitJoin (tangentialCoord (C.toCoord x))
      (verticalCoord (C.toCoord x))) = x
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord, BoundaryGraphChart.fromCoord_toCoord]
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [dist_eq_norm, dist_eq_norm, BoundaryGraphChart.fromCoord_apply,
      BoundaryGraphChart.fromCoord_apply, add_sub_add_left_eq_sub, ← map_sub,
      C.rotation.symm.norm_map]
    have hsub : @euclideanSplitJoin 3 (WithLp.snd p) (WithLp.fst p) -
        @euclideanSplitJoin 3 (WithLp.snd q) (WithLp.fst q) =
        @euclideanSplitJoin 3 (WithLp.snd p - WithLp.snd q) (WithLp.fst p - WithLp.fst q) := by
      ext i; fin_cases i <;> simp
    rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sq_euclideanSplitJoin (by omega : 0 < 3), WithLp.prod_norm_sq_eq_of_L2]
    change ‖p.snd - q.snd‖ ^ 2 + (p.fst - q.fst) ^ 2 =
      ‖p.fst - q.fst‖ ^ 2 + ‖p.snd - q.snd‖ ^ 2
    simp only [Real.norm_eq_abs, sq_abs]
    ring

private lemma chartGraphIso_normalGraph (C : BoundaryGraphChart 3) (y' : Euclid2) :
    chartGraphIso C (TauCeti.normalGraphEmbedding C.profile y') =
      chartFlattenMap C (@euclideanSplitJoin 3 y' 0) := by
  rw [chartFlattenMap_splitJoin_zero]
  simp only [chartGraphIso, IsometryEquiv.coe_mk, Equiv.coe_fn_mk,
    TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd]

private lemma lintegral_chartGraph_image_eq {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) {s : Set Euclid2} (hs : MeasurableSet s)
    (f : Euclid3 → ℝ≥0∞) :
    ∫⁻ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
        f x ∂μH[(2 : ℕ)] =
      ENNReal.ofReal hausdorff2Scale⁻¹ *
        ∫⁻ y' in s, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
          f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
  set c2nn : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure Euclid2) μH[(2 : ℕ)]
  have hc2_pos : 0 < hausdorff2Scale := hausdorff2Scale_pos
  have hc2_ne : (c2nn : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero 2)
  have hc2_top : (c2nn : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hHE : (μHE[2] : Measure Euclid3) = (c2nn : ℝ≥0∞) • μH[(2 : ℕ)] := by
    rw [Measure.euclideanHausdorffMeasure_def, ENNReal.smul_def]
  have himg : (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s =
      chartGraphIso C '' (TauCeti.normalGraphEmbedding C.profile '' s) := by
    rw [image_image]; exact image_congr fun y' _ ↦ (chartGraphIso_normalGraph C y').symm
  have h1 : ∫⁻ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
        f x ∂μHE[2] =
      ∫⁻ y' in s, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
    rw [himg]
    have hmp := (chartGraphIso C).measurePreserving_euclideanHausdorffMeasure 2
    have hemb := (chartGraphIso C).toHomeomorph.measurableEmbedding
    have hpull := hmp.setLIntegral_comp_preimage_emb hemb f
      (chartGraphIso C '' (TauCeti.normalGraphEmbedding C.profile '' s))
    rw [preimage_image_eq _ (chartGraphIso C).injective] at hpull
    rw [← hpull]
    have hfin : Module.finrank ℝ Euclid2 = 2 := finrank_euclideanSpace_fin
    have harea :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        hs (fun y' _ ↦ hcd.differentiable one_ne_zero y') (f ∘ chartGraphIso C)
    rw [hfin] at harea
    simp only [Function.comp_apply] at harea
    rw [harea]
    refine setLIntegral_congr_fun hs fun y' _ ↦ ?_
    simp only [chartGraphIso_normalGraph]
  rw [hHE, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul] at h1
  have hinv : ENNReal.ofReal hausdorff2Scale⁻¹ = (c2nn : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hc2_pos]
    change (ENNReal.ofReal (c2nn : ℝ))⁻¹ = (c2nn : ℝ≥0∞)⁻¹
    rw [ENNReal.ofReal_coe_nnreal]
  rw [hinv, ← h1, ← mul_assoc, ENNReal.inv_mul_cancel hc2_ne hc2_top, one_mul]

private lemma integral_chartGraph_image_eq {C : BoundaryGraphChart 3}
    (hcd : ContDiff ℝ 1 C.profile) {s : Set Euclid2} (hs : MeasurableSet s)
    (f : Euclid3 → ℝ) :
    ∫ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
        f x ∂μH[(2 : ℕ)] =
      ∫ y' in s, hausdorff2Scale⁻¹ * Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
  set c2nn : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure Euclid2) μH[(2 : ℕ)]
  have hc2_pos : 0 < hausdorff2Scale := hausdorff2Scale_pos
  have hHE : (μHE[2] : Measure Euclid3) = c2nn • μH[(2 : ℕ)] :=
    Measure.euclideanHausdorffMeasure_def 2
  have himg : (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s =
      chartGraphIso C '' (TauCeti.normalGraphEmbedding C.profile '' s) := by
    rw [image_image]; exact image_congr fun y' _ ↦ (chartGraphIso_normalGraph C y').symm
  have h1 : ∫ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
        f x ∂μHE[2] =
      ∫ y' in s, Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
    rw [himg]
    have hmp := (chartGraphIso C).measurePreserving_euclideanHausdorffMeasure 2
    have hemb := (chartGraphIso C).toHomeomorph.measurableEmbedding
    have hpull := hmp.setIntegral_image_emb hemb f
      (TauCeti.normalGraphEmbedding C.profile '' s)
    rw [hpull]
    have hfin : Module.finrank ℝ Euclid2 = 2 := finrank_euclideanSpace_fin
    have harea :=
      TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
        hs (fun y' _ ↦ hcd.differentiable one_ne_zero y') (f ∘ chartGraphIso C)
    rw [hfin] at harea
    simp only [Function.comp_apply] at harea
    rw [harea]
    refine setIntegral_congr_fun hs fun y' _ ↦ ?_
    simp only [smul_eq_mul, chartGraphIso_normalGraph]
  rw [hHE, Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at h1
  have hc2_eq : (c2nn : ℝ) = hausdorff2Scale := rfl
  rw [hc2_eq] at h1
  have hmul : ∫ y' in s, hausdorff2Scale⁻¹ * Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) =
      hausdorff2Scale⁻¹ * ∫ y' in s, Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hs fun y' _ ↦ by ring
  rw [hmul, ← h1, ← mul_assoc, inv_mul_cancel₀ hc2_pos.ne', one_mul]

/-- Exact surface-to-plane boundary jump identity: for a cutoff $\theta \equiv 1$ on $B(0, R)$ and
any test function $\varphi$ supported in $B(0, R) \subset \mathbb{R}^3$, integrating $g \cdot
(\varphi \circ \Psi_C)$ over $\Gamma_D = D \cap \partial U_1$ equals integrating
$(w_{C,\theta} \cdot (g \circ \Phi_C(\cdot, 0))) \cdot \varphi(\cdot, 0)$ over $\mathbb{R}^2$. -/
theorem integral_interface_comp_chartUnflattenMap_eq {C : BoundaryGraphChart 3}
    {r₀ M rD R : ℝ} {D U₁ : Set Euclid3} (hD : IsOpen D) (hD_ball : ball C.center rD ⊆ D)
    (hr₀ : 0 < r₀) (hM : 0 < M) (hR₁ : R ≤ r₀ / 2) (hR₂ : R ≤ rD / (2 * (M + 1)))
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁)
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hθ_one : ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R, θ y' = 1)
    {g : Euclid3 → ℝ} {φ : Euclid3 → ℝ} (hφ_ts : tsupport φ ⊆ ball (0 : Euclid3) R) :
    ∫ x in D ∩ frontier U₁, g x * φ (chartUnflattenMap C x) ∂μH[(2 : ℕ)] =
      ∫ y' : EuclideanSpace ℝ (Fin 2),
        (chartSurfaceWeight C θ y' * g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) *
          φ (@euclideanSplitJoin 3 y' 0) := by
  let γ : Euclid2 → Euclid3 := fun y' ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)
  have hsub : γ '' ball (0 : Euclid2) R ⊆ D ∩ frontier U₁ := by
    rintro _ ⟨y', hy', rfl⟩
    have hw : @euclideanSplitJoin 3 y' 0 ∈ ball (0 : Euclid3) R := by
      rw [mem_ball_zero_iff] at hy' ⊢
      have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) y' 0
      nlinarith [norm_nonneg (@euclideanSplitJoin 3 y' 0), norm_nonneg y']
    exact ⟨hD_ball (chartFlattenMap_mem_ball_of_mem_ball hM hR₂ h0 hlip hw),
      (chartFlattenMap_mem_frontier_iff hr₀ hM hR₁ h0 hlip hmatch hw).mpr (by simp)⟩
  have hvanish : ∀ x ∈ D ∩ frontier U₁, x ∉ γ '' ball (0 : Euclid2) R →
      g x * φ (chartUnflattenMap C x) = 0 := by
    intro x hx hnot
    by_cases hmem : chartUnflattenMap C x ∈ ball (0 : Euclid3) R
    · exfalso
      have hx2 : (chartUnflattenMap C x) 2 = 0 :=
        (chartFlattenMap_mem_frontier_iff hr₀ hM hR₁ h0 hlip hmatch hmem).mp
          (by rw [chartFlattenMap_chartUnflattenMap]; exact hx.2)
      have hy'_ball : tangentialCoord (chartUnflattenMap C x) ∈ ball (0 : Euclid2) R := by
        rw [mem_ball_zero_iff] at hmem ⊢
        exact (norm_tangentialCoord_le _).trans_lt hmem
      refine hnot ⟨tangentialCoord (chartUnflattenMap C x), hy'_ball, ?_⟩
      have hjoin : @euclideanSplitJoin 3 (tangentialCoord (chartUnflattenMap C x)) 0 =
          chartUnflattenMap C x := by
        rw [← hx2, ← verticalCoord_euclid3, euclideanSplitJoin_tangentialCoord_verticalCoord]
      simp only [γ, hjoin, chartFlattenMap_chartUnflattenMap]
    · have hnot_ts : chartUnflattenMap C x ∉ tsupport φ := fun h ↦ hmem (hφ_ts h)
      rw [image_eq_zero_of_notMem_tsupport hnot_ts, mul_zero]
  have hrestrict_eq : ∫ x in D ∩ frontier U₁, g x * φ (chartUnflattenMap C x) ∂μH[(2 : ℕ)] =
      ∫ x in γ '' ball (0 : Euclid2) R, g x * φ (chartUnflattenMap C x) ∂μH[(2 : ℕ)] := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (hD.measurableSet.inter isClosed_frontier.measurableSet).nullMeasurableSet hsub ?_
    filter_upwards with x hx
    exact hvanish x hx.1 hx.2
  rw [hrestrict_eq, integral_chartGraph_image_eq hcd measurableSet_ball]
  have hvanish_plane : ∀ y' : Euclid2, y' ∉ ball (0 : Euclid2) R →
      (chartSurfaceWeight C θ y' * g (γ y')) * φ (@euclideanSplitJoin 3 y' 0) = 0 := by
    intro y' hy'
    have hnot_ball : @euclideanSplitJoin 3 y' 0 ∉ ball (0 : Euclid3) R := fun hb ↦ by
      apply hy'
      rw [mem_ball_zero_iff] at hb ⊢
      have hsq := norm_sq_euclideanSplitJoin (by omega : 0 < 3) y' 0
      nlinarith [norm_nonneg (@euclideanSplitJoin 3 y' 0), norm_nonneg y']
    have hnot_ts : @euclideanSplitJoin 3 y' 0 ∉ tsupport φ := fun h ↦ hnot_ball (hφ_ts h)
    rw [image_eq_zero_of_notMem_tsupport hnot_ts, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvanish_plane]
  refine setIntegral_congr_fun measurableSet_ball fun y' hy' ↦ ?_
  simp only [chartSurfaceWeight, hθ_one y' hy', mul_one, chartUnflattenMap_chartFlattenMap, γ]
  ring

private lemma lintegral_comp_chartGraph_le {C : BoundaryGraphChart 3} {r₀ M : ℝ}
    {U₁ : Set Euclid3} (hr₀ : 0 < r₀) (hM : 0 < M)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hlip : ∀ a b : Euclid2, |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁) {s : Set Euclid2} (hs : MeasurableSet s)
    (hs_sub : s ⊆ ball (0 : Euclid2) r₀) (f : Euclid3 → ℝ≥0∞) :
    ∫⁻ y' in s, f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) ≤
      ENNReal.ofReal hausdorff2Scale * ∫⁻ x, f x ∂frontierSurfaceMeasure U₁ := by
  have hc2_pos : 0 < hausdorff2Scale := hausdorff2Scale_pos
  have h1 : ∫⁻ y' in s, f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) ≤
      ∫⁻ y' in s, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
    refine setLIntegral_mono_ae' hs (Eventually.of_forall fun y' _ ↦ ?_)
    have hge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) := by
      rw [← ENNReal.ofReal_one]
      have hsq : 1 ≤ 1 + ‖fderiv ℝ C.profile y'‖ ^ 2 := by
        linarith [sq_nonneg ‖fderiv ℝ C.profile y'‖]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr hsq)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 zero_le
  have h2 := lintegral_chartGraph_image_eq hcd hs f
  have himg_sub : (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s ⊆
      frontier U₁ := by
    rintro _ ⟨y', hy', rfl⟩
    dsimp only
    rw [chartFlattenMap_splitJoin_zero]
    exact C.graphPoint_mem_frontier (by omega) hr₀ hM.le h0 hlip hmatch
      (mem_ball_zero_iff.mp (hs_sub hy'))
  have hmul : ENNReal.ofReal hausdorff2Scale *
      ∫⁻ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
        f x ∂μH[(2 : ℕ)] =
      ∫⁻ y' in s, ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)) *
        f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) := by
    rw [h2, ← mul_assoc, ← ENNReal.ofReal_mul hc2_pos.le, mul_inv_cancel₀ hc2_pos.ne',
      ENNReal.ofReal_one, one_mul]
  calc ∫⁻ y' in s, f (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))
      ≤ ENNReal.ofReal hausdorff2Scale *
          ∫⁻ x in (fun y' : Euclid2 ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)) '' s,
            f x ∂μH[(2 : ℕ)] := h1.trans_eq hmul.symm
    _ ≤ ENNReal.ofReal hausdorff2Scale * ∫⁻ x, f x ∂frontierSurfaceMeasure U₁ := by
        rw [frontierSurfaceMeasure_def, show (3 - 1 : ℕ) = 2 by omega]
        exact mul_le_mul_of_nonneg_left (lintegral_mono_set himg_sub) zero_le

private lemma abs_sqrt_one_add_sq_sub_le (s t : ℝ) :
    |Real.sqrt (1 + s ^ 2) - Real.sqrt (1 + t ^ 2)| ≤ |s - t| := by
  rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
  have hs0 : 0 ≤ 1 + s ^ 2 := by positivity
  have ht0 : 0 ≤ 1 + t ^ 2 := by positivity
  have hprod : 1 + s * t ≤ Real.sqrt ((1 + s ^ 2) * (1 + t ^ 2)) := by
    refine le_trans ?_ (Real.le_sqrt_of_sq_le (show (1 + s * t) ^ 2 ≤ (1 + s ^ 2) * (1 + t ^ 2) by
      nlinarith [sq_nonneg (s - t)]))
    exact le_rfl
  rw [Real.sqrt_mul hs0] at hprod
  have hsq1 : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt hs0
  have hsq2 : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt ht0
  nlinarith

private lemma eLpNorm_sq_eq_lintegral {E : Type*} [MeasurableSpace E]
    (μ : Measure E) {f : E → ℝ} (hf : AEStronglyMeasurable f μ) :
    (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hf, eLpNorm']
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

private lemma gagliardoSeminorm_sq_eq_lintegral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] (μ : Measure E) (f : E → ℝ) :
    (gagliardoSeminorm 2 (1 / 2) 2 univ μ f) ^ (2 : ℝ) =
      ∫⁻ p : E × E, ‖gagliardoDiffQuotient 2 (1 / 2) 2 f p‖ₑ ^ (2 : ℝ) ∂(μ.prod μ) := by
  rw [gagliardoSeminorm_apply, Measure.restrict_univ, eLpNorm']
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]

private lemma enorm_gagliardoDiffQuotient_sq (a b : ℝ) (d : ℝ) (hd : 0 ≤ d) :
    ‖(a - b) / d ^ ((((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2)‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((a - b) ^ 2 * d ^ (-3 : ℝ)) := by
  have hexp : (((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2 = 3 / 2 := by norm_num
  rw [hexp, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  congr 1
  rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, div_pow,
    ← Real.rpow_natCast (d ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hd]
  have h32 : (3 / 2 : ℝ) * (2 : ℕ) = 3 := by norm_num
  rw [h32, Real.rpow_neg hd, div_eq_mul_inv]

/-- Quantitative $H^{1/2}(\partial U_1) \to H^{1/2}(\mathbb{R}^2)$ localization bound: for a fixed
$C^{1,1}$ chart $C$ and smooth cutoff $\theta \in C_c^\infty(B(0, \frac{3}{4} r_0))$, pulling
$g \in H^{1/2}(\partial U_1)$ back with the surface Jacobian weight `chartSurfaceWeight C θ`
produces a function $\tilde{g} \in H^{1/2}(\mathbb{R}^2)$ bounded uniformly by
$C_{\mathrm{loc}} \|g\|_{H^{1/2}(\partial U_1)}$. -/
theorem exists_localized_boundary_gagliardo_bound {C : BoundaryGraphChart 3} {r₀ M : ℝ}
    {U₁ : Set Euclid3} (hU₁ : HasCkHolderBoundary 1 1 r₀ M U₁) (hr₀ : 0 < r₀) (hM : 0 < M)
    (h0 : C.profile 0 = 0) (hcd : ContDiff ℝ 1 C.profile)
    (hfd : ∀ y' : EuclideanSpace ℝ (Fin 2), ‖fderiv ℝ C.profile y'‖ ≤ M)
    (hfd_lip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖fderiv ℝ C.profile a - fderiv ℝ C.profile b‖ ≤ M * ‖a - b‖)
    (hlip : ∀ a b : EuclideanSpace ℝ (Fin 2), |C.profile a - C.profile b| ≤ M * ‖a - b‖)
    (hmatch : C.MatchesCylinder r₀ M U₁)
    {θ : EuclideanSpace ℝ (Fin 2) → ℝ} (hθ_cd : ContDiff ℝ ∞ θ)
    (hθ_bd : ∀ y' : EuclideanSpace ℝ (Fin 2), |θ y'| ≤ 1)
    (hθ_cs : HasCompactSupport θ)
    (hθ_ts : tsupport θ ⊆ ball (0 : EuclideanSpace ℝ (Fin 2)) (3 * r₀ / 4)) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ g : Euclid3 → ℝ, MemBoundarySlobodeckij (1 / 2) 2 U₁ g →
        MemLp (fun y' ↦ chartSurfaceWeight C θ y' *
            g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) 2 volume ∧
        gagliardoSeminorm 2 (1 / 2) 2 univ volume
          (fun y' ↦ chartSurfaceWeight C θ y' *
            g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) ≠ ⊤ ∧
        (eLpNorm (fun y' ↦ chartSurfaceWeight C θ y' *
            g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0))) 2 volume).toReal +
          (gagliardoSeminorm 2 (1 / 2) 2 univ volume
            (fun y' ↦ chartSurfaceWeight C θ y' *
              g (chartFlattenMap C (@euclideanSplitJoin 3 y' 0)))).toReal ≤
          C_loc * boundarySlobodeckijNorm (1 / 2) 2 U₁ g := by
  let γ : Euclid2 → Euclid3 := fun y' ↦ chartFlattenMap C (@euclideanSplitJoin 3 y' 0)
  let w : Euclid2 → ℝ := chartSurfaceWeight C θ
  let B₁ : Set Euclid2 := ball 0 r₀
  let B₀ : Set Euclid2 := ball 0 (3 * r₀ / 4)
  let σ : Measure Euclid3 := frontierSurfaceMeasure U₁
  have hσ_sf : SigmaFinite σ :=
    sigmaFinite_frontierSurfaceMeasure_of_hasLipschitzBoundary hU₁.hasLipschitzBoundary
  have hc2_pos : 0 < hausdorff2Scale := hausdorff2Scale_pos
  -- Lipschitz and uniform bounds for the weight `w`.
  obtain ⟨Lθ', hLθ'⟩ := hθ_cs.isCompact.exists_bound_of_continuousOn
    (hθ_cd.continuous_fderiv (by simp)).continuousOn
  let Lθ : ℝ := max Lθ' 0
  have hLθ_nn : 0 ≤ Lθ := le_max_right _ _
  have hθ_fd : ∀ y' : Euclid2, ‖fderiv ℝ θ y'‖ ≤ Lθ := fun y' ↦ by
    by_cases hy' : y' ∈ tsupport θ
    · exact (hLθ' y' hy').trans (le_max_left _ _)
    · rw [fderiv_of_notMem_tsupport ℝ hy', norm_zero]; exact hLθ_nn
  have hθ_lip : ∀ a b : Euclid2, |θ a - θ b| ≤ Lθ * ‖a - b‖ := fun a b ↦ by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun x _ ↦ hθ_cd.differentiable (by simp) x) (fun x _ ↦ hθ_fd x) (mem_univ b) (mem_univ a)
  let J : Euclid2 → ℝ := fun y' ↦ Real.sqrt (1 + ‖fderiv ℝ C.profile y'‖ ^ 2)
  have hJ_bd : ∀ y' : Euclid2, |J y'| ≤ Real.sqrt (1 + M ^ 2) := fun y' ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (by nlinarith [hfd y', norm_nonneg (fderiv ℝ C.profile y')])
  have hJ_lip : ∀ a b : Euclid2, |J a - J b| ≤ M * ‖a - b‖ := fun a b ↦
    (abs_sqrt_one_add_sq_sub_le _ _).trans
      ((abs_norm_sub_norm_le _ _).trans (hfd_lip a b))
  let Cw : ℝ := hausdorff2Scale⁻¹ * Real.sqrt (1 + M ^ 2)
  let Lw : ℝ := hausdorff2Scale⁻¹ * (Lθ * Real.sqrt (1 + M ^ 2) + M)
  have hCw_nn : 0 ≤ Cw := by positivity
  have hLw_nn : 0 ≤ Lw := by positivity
  have hw_bd : ∀ y' : Euclid2, |w y'| ≤ Cw := fun y' ↦ by
    change |hausdorff2Scale⁻¹ * θ y' * J y'| ≤ Cw
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hc2_pos)]
    calc hausdorff2Scale⁻¹ * |θ y'| * |J y'|
        ≤ hausdorff2Scale⁻¹ * 1 * Real.sqrt (1 + M ^ 2) := by
          gcongr
          · exact hθ_bd y'
          · exact hJ_bd y'
      _ = Cw := by simp [Cw]
  have hw_lip : ∀ a b : Euclid2, |w a - w b| ≤ Lw * ‖a - b‖ := fun a b ↦ by
    have hsplit : w a - w b = hausdorff2Scale⁻¹ * ((θ a - θ b) * J a + θ b * (J a - J b)) := by
      simp only [w, chartSurfaceWeight, J]; ring
    rw [hsplit, abs_mul, abs_of_pos (inv_pos.mpr hc2_pos)]
    have h1 : |(θ a - θ b) * J a + θ b * (J a - J b)| ≤
        (Lθ * Real.sqrt (1 + M ^ 2) + M) * ‖a - b‖ := by
      calc |(θ a - θ b) * J a + θ b * (J a - J b)|
          ≤ |(θ a - θ b) * J a| + |θ b * (J a - J b)| := abs_add_le _ _
        _ = |θ a - θ b| * |J a| + |θ b| * |J a - J b| := by rw [abs_mul, abs_mul]
        _ ≤ (Lθ * ‖a - b‖) * Real.sqrt (1 + M ^ 2) + 1 * (M * ‖a - b‖) := by
            gcongr
            · exact hθ_lip a b
            · exact hJ_bd a
            · exact hθ_bd b
            · exact hJ_lip a b
        _ = (Lθ * Real.sqrt (1 + M ^ 2) + M) * ‖a - b‖ := by ring
    calc hausdorff2Scale⁻¹ * |(θ a - θ b) * J a + θ b * (J a - J b)|
        ≤ hausdorff2Scale⁻¹ * ((Lθ * Real.sqrt (1 + M ^ 2) + M) * ‖a - b‖) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc2_pos.le)
      _ = Lw * ‖a - b‖ := by simp only [Lw]; ring
  have hw_zero : ∀ y' : Euclid2, y' ∉ B₀ → w y' = 0 := fun y' hy' ↦ by
    have hnot : y' ∉ tsupport θ := fun h ↦ hy' (hθ_ts h)
    simp only [w, chartSurfaceWeight, image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
  have hw_cont : Continuous w := by
    have hJ_cont : Continuous J :=
      Real.continuous_sqrt.comp (continuous_const.add
        ((hcd.continuous_fderiv one_ne_zero).norm.pow 2))
    exact (continuous_const.mul hθ_cd.continuous).mul hJ_cont
  -- Lipschitz and injectivity properties of `γ`.
  have hγ_cont : Continuous γ :=
    (contDiff_chartFlattenMap hcd).continuous.comp
      (isometry_euclideanSplitJoin_zero (n := 3)).continuous
  have hγ_inj : Function.Injective γ :=
    (chartFlattenMap_injective C).comp (isometry_euclideanSplitJoin_zero (n := 3)).injective
  have hγ_lip : ∀ a b : Euclid2, ‖γ a - γ b‖ ≤ (1 + M) * ‖a - b‖ := fun a b ↦ by
    have h1 : ‖γ a - γ b‖ = ‖@euclideanSplitJoin 3 (a - b) (C.profile a - C.profile b)‖ := by
      simp only [γ, chartFlattenMap_splitJoin_zero, BoundaryGraphChart.fromCoord_apply,
        add_sub_add_left_eq_sub, ← map_sub, C.rotation.symm.norm_map]
      congr 1; ext i; fin_cases i <;> simp
    rw [h1, ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) (norm_nonneg _)),
      norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
    have hp : (C.profile a - C.profile b) ^ 2 ≤ (M * ‖a - b‖) ^ 2 := by
      rw [← sq_abs (C.profile a - C.profile b)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hlip a b) 2
    nlinarith [sq_nonneg ‖a - b‖]
  -- Quasi-measure-preservation of `γ` from `(B₁, volume)` to `(Euclid3, σ)`.
  have hγ_qmp : QuasiMeasurePreserving γ (volume.restrict B₁) σ := by
    refine ⟨hγ_cont.measurable.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hAm hA0 ↦ ?_⟩
    rw [Measure.map_apply hγ_cont.measurable hAm, Measure.restrict_apply (hγ_cont.measurable hAm)]
    have hle := lintegral_comp_chartGraph_le hr₀ hM h0 hcd hlip hmatch measurableSet_ball
      Subset.rfl (A.indicator 1)
    have hA_int : ∫⁻ x, A.indicator (1 : Euclid3 → ℝ≥0∞) x ∂σ = 0 := by
      rw [lintegral_indicator_one hAm, hA0]
    rw [hA_int, mul_zero, nonpos_iff_eq_zero] at hle
    have hpre : ∫⁻ y' in B₁, A.indicator (1 : Euclid3 → ℝ≥0∞) (γ y') = volume (γ ⁻¹' A ∩ B₁) := by
      have hind : (fun y' ↦ A.indicator (1 : Euclid3 → ℝ≥0∞) (γ y')) = (γ ⁻¹' A).indicator 1 := by
        ext y'; by_cases hy : γ y' ∈ A <;> simp [hy]
      rw [hind, lintegral_indicator_one (hγ_cont.measurable hAm),
        Measure.restrict_apply (hγ_cont.measurable hAm)]
    exact hpre.symm.trans hle
  -- Near-field and far-field radial kernel integrals on `ℝ²` (independent of `g`).
  have hnear_int : IntegrableOn (fun h : Euclid2 ↦ ‖h‖ ^ (-1 : ℝ)) (ball 0 (2 * r₀)) volume :=
    TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hfar_int : IntegrableOn (fun h : Euclid2 ↦ ‖h‖ ^ (-3 : ℝ))
      (closedBall 0 (r₀ / 4))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by positivity : 0 < r₀ / 4)).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num)
  let Inear : ℝ := (∫⁻ h in ball (0 : Euclid2) (2 * r₀), ENNReal.ofReal (‖h‖ ^ (-1 : ℝ))).toReal
  let Ifar : ℝ :=
    (∫⁻ h in (closedBall (0 : Euclid2) (r₀ / 4))ᶜ, ENNReal.ofReal (‖h‖ ^ (-3 : ℝ))).toReal
  have hInear_ne : (∫⁻ h in ball (0 : Euclid2) (2 * r₀), ENNReal.ofReal (‖h‖ ^ (-1 : ℝ))) ≠ ⊤ := by
    have hlt := hnear_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine ne_top_of_le_ne_top hlt.ne (setLIntegral_mono_ae' measurableSet_ball
      (Eventually.of_forall fun h _ ↦ ?_))
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  have hIfar_ne :
      (∫⁻ h in (closedBall (0 : Euclid2) (r₀ / 4))ᶜ, ENNReal.ofReal (‖h‖ ^ (-3 : ℝ))) ≠ ⊤ := by
    have hlt := hfar_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine ne_top_of_le_ne_top hlt.ne (setLIntegral_mono_ae' isClosed_closedBall.measurableSet.compl
      (Eventually.of_forall fun h _ ↦ ?_))
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg h) _)]
  have hInear_nn : 0 ≤ Inear := ENNReal.toReal_nonneg
  have hIfar_nn : 0 ≤ Ifar := ENNReal.toReal_nonneg
  -- Explicit global localization constant `C_loc`.
  let K0 : ℝ := Cw * Real.sqrt hausdorff2Scale
  let K1 : ℝ := Real.sqrt (2 * Lw ^ 2 * Inear * hausdorff2Scale +
    2 * Ifar * Cw ^ 2 * hausdorff2Scale)
  let K2 : ℝ := Real.sqrt (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2)
  let C_loc : ℝ := K0 + K1 + K2
  refine ⟨C_loc, by positivity, fun g hg ↦ ?_⟩
  rcases memSlobodeckij_iff.mp (memBoundarySlobodeckij_iff.mp hg) with ⟨hg_lp, hg_semi⟩
  rw [Measure.restrict_univ, show ENNReal.ofReal 2 = 2 by norm_num] at hg_lp
  let gFlat : Euclid2 → ℝ := fun y' ↦ w y' * g (γ y')
  -- Step 1: `gFlat` is `AEStronglyMeasurable` on `Euclid2`.
  have hgFlat_aesm : AEStronglyMeasurable gFlat volume := by
    have hB₁_aesm : AEStronglyMeasurable gFlat (volume.restrict B₁) :=
      (hw_cont.aestronglyMeasurable.restrict).mul
        (hg_lp.aestronglyMeasurable.comp_quasiMeasurePreserving hγ_qmp)
    have hB₁c_aesm : AEStronglyMeasurable gFlat (volume.restrict B₁ᶜ) :=
      aestronglyMeasurable_zero.congr ((ae_restrict_mem measurableSet_ball.compl).mono
        fun y' hy' ↦ by
          have hnot : y' ∉ B₀ := fun h ↦ hy' (ball_subset_ball (by linarith) h)
          simp [gFlat, hw_zero y' hnot])
    rw [← Measure.restrict_add_restrict_compl (μ := volume) measurableSet_ball]
    exact aestronglyMeasurable_add_measure_iff.mpr ⟨hB₁_aesm, hB₁c_aesm⟩
  -- Step 2: `L²` norm bound `eLpNorm gFlat 2 volume ≤ ofReal K0 * eLpNorm g 2 σ`.
  have hgFlat_l2_sq : ∫⁻ y' : Euclid2, ‖gFlat y'‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (Cw ^ 2 * hausdorff2Scale) * ∫⁻ x : Euclid3, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
    have hsupp : ∫⁻ y' : Euclid2, ‖gFlat y'‖ₑ ^ (2 : ℝ) = ∫⁻ y' in B₁, ‖gFlat y'‖ₑ ^ (2 : ℝ) := by
      have hB₁ : MeasurableSet B₁ := measurableSet_ball
      rw [← lintegral_indicator hB₁]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy' : y' ∈ B₁
      · rw [indicator_of_mem hy']
      · have hnot : y' ∉ B₀ := fun h ↦ hy' (ball_subset_ball (by linarith) h)
        rw [indicator_of_notMem hy']
        simp [gFlat, hw_zero y' hnot]
    rw [hsupp]
    have hpt : ∫⁻ y' in B₁, ‖gFlat y'‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (Cw ^ 2) * ∫⁻ y' in B₁, ‖g (γ y')‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' _ ↦ ?_)
      simp only [gFlat, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ofReal_norm, Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hw_bd y') 2)
    calc ∫⁻ y' in B₁, ‖gFlat y'‖ₑ ^ (2 : ℝ)
        ≤ ENNReal.ofReal (Cw ^ 2) * ∫⁻ y' in B₁, ‖g (γ y')‖ₑ ^ (2 : ℝ) := hpt
      _ ≤ ENNReal.ofReal (Cw ^ 2) *
            (ENNReal.ofReal hausdorff2Scale * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ) :=
          mul_le_mul_of_nonneg_left
            (lintegral_comp_chartGraph_le hr₀ hM h0 hcd hlip hmatch measurableSet_ball Subset.rfl
              fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) zero_le
      _ = ENNReal.ofReal (Cw ^ 2 * hausdorff2Scale) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
          rw [← mul_assoc, ENNReal.ofReal_mul (sq_nonneg Cw)]
  have hgFlat_eLp : eLpNorm gFlat 2 volume ≤ ENNReal.ofReal K0 * eLpNorm g 2 σ := by
    have h1 := ENNReal.rpow_le_rpow hgFlat_l2_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← eLpNorm_sq_eq_lintegral volume hgFlat_aesm, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← eLpNorm_sq_eq_lintegral σ hg_lp.aestronglyMeasurable, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul (sq_nonneg Cw), Real.sqrt_sq hCw_nn]
  have hgFlat_lp : MemLp gFlat 2 volume :=
    hgFlat_eLp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg_lp.eLpNorm_lt_top)
  -- Step 3: Gagliardo `H^{1/2}(ℝ²)` squared seminorm bound via three-region split.
  let Φ : Euclid2 × Euclid2 → ℝ≥0∞ :=
    fun p ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 gFlat p‖ₑ ^ (2 : ℝ)
  have hΦ_aem : AEMeasurable Φ (volume.prod volume) := by
    simp only [Φ, gagliardoDiffQuotient_apply]
    have hsub : AEMeasurable (fun p : Euclid2 × Euclid2 ↦ gFlat p.1 - gFlat p.2)
        (volume.prod volume) :=
      (hgFlat_aesm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
        (hgFlat_aesm.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hden : Measurable fun p : Euclid2 × Euclid2 ↦
        ‖p.1 - p.2‖ ^ ((((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2) :=
      (measurable_fst.sub measurable_snd).norm.pow_const _
    exact (hsub.div hden.aemeasurable).eNorm.pow_const 2
  have hsplit : ∫⁻ p : Euclid2 × Euclid2, Φ p ∂(volume.prod volume) ≤
      (∫⁻ y' in B₁, ∫⁻ z' in B₁, Φ (y', z')) +
      (∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z')) +
      (∫⁻ z' in B₀, ∫⁻ y' in B₁ᶜ, Φ (y', z')) := by
    rw [MeasureTheory.lintegral_prod _ hΦ_aem]
    let f1 : Euclid2 × Euclid2 → ℝ≥0∞ :=
      fun p ↦ B₁.indicator (fun y' ↦ B₁.indicator (fun z' ↦ Φ (y', z')) p.2) p.1
    let f2 : Euclid2 × Euclid2 → ℝ≥0∞ :=
      fun p ↦ B₀.indicator (fun y' ↦ B₁ᶜ.indicator (fun z' ↦ Φ (y', z')) p.2) p.1
    let f3 : Euclid2 × Euclid2 → ℝ≥0∞ :=
      fun p ↦ B₁ᶜ.indicator (fun y' ↦ B₀.indicator (fun z' ↦ Φ (y', z')) p.2) p.1
    have hpt : ∀ y' z' : Euclid2,
        Φ (y', z') ≤ f1 (y', z') + f2 (y', z') + f3 (y', z') := fun y' z' ↦ by
      by_cases hy1 : y' ∈ B₁
      · by_cases hz1 : z' ∈ B₁
        · simp only [f1, indicator_of_mem hy1, indicator_of_mem hz1]
          exact le_add_right (le_add_right le_rfl)
        · by_cases hy0 : y' ∈ B₀
          · simp only [f2, indicator_of_mem hy0, indicator_of_mem (mem_compl hz1)]
            exact le_add_right le_add_self
          · have hnotz : z' ∉ B₀ := fun h ↦ hz1 (ball_subset_ball (by linarith) h)
            simp [Φ, gagliardoDiffQuotient_apply, gFlat, hw_zero y' hy0, hw_zero z' hnotz]
      · by_cases hz0 : z' ∈ B₀
        · simp only [f3, indicator_of_mem (mem_compl hy1), indicator_of_mem hz0]
          exact le_add_self
        · have hnoty : y' ∉ B₀ := fun h ↦ hy1 (ball_subset_ball (by linarith) h)
          simp [Φ, gagliardoDiffQuotient_apply, gFlat, hw_zero y' hnoty, hw_zero z' hz0]
    have hle1 : ∫⁻ y', ∫⁻ z', Φ (y', z') ≤
        (∫⁻ y', ∫⁻ z', f1 (y', z')) + (∫⁻ y', ∫⁻ z', f2 (y', z')) +
          ∫⁻ y', ∫⁻ z', f3 (y', z') := by
      have hm1 : AEMeasurable f1 (volume.prod volume) := by
        have heq : f1 = (B₁ ×ˢ B₁).indicator Φ := by
          ext ⟨y', z'⟩; by_cases hy : y' ∈ B₁ <;> by_cases hz : z' ∈ B₁ <;> simp [f1, hy, hz]
        rw [heq]; exact hΦ_aem.indicator (measurableSet_ball.prod measurableSet_ball)
      have hm2 : AEMeasurable f2 (volume.prod volume) := by
        have heq : f2 = (B₀ ×ˢ B₁ᶜ).indicator Φ := by
          ext ⟨y', z'⟩; by_cases hy : y' ∈ B₀ <;> by_cases hz : z' ∈ B₁ᶜ <;> simp [f2, hy, hz]
        rw [heq]; exact hΦ_aem.indicator (measurableSet_ball.prod measurableSet_ball.compl)
      have hm3 : AEMeasurable f3 (volume.prod volume) := by
        have heq : f3 = (B₁ᶜ ×ˢ B₀).indicator Φ := by
          ext ⟨y', z'⟩; by_cases hy : y' ∈ B₁ᶜ <;> by_cases hz : z' ∈ B₀ <;> simp [f3, hy, hz]
        rw [heq]; exact hΦ_aem.indicator (measurableSet_ball.compl.prod measurableSet_ball)
      calc ∫⁻ y', ∫⁻ z', Φ (y', z')
          = ∫⁻ p, Φ p ∂(volume.prod volume) := (MeasureTheory.lintegral_prod _ hΦ_aem).symm
        _ ≤ ∫⁻ p, (f1 p + f2 p + f3 p) ∂(volume.prod volume) :=
            lintegral_mono fun ⟨y', z'⟩ ↦ hpt y' z'
        _ = (∫⁻ p, f1 p ∂(volume.prod volume)) + (∫⁻ p, f2 p ∂(volume.prod volume)) +
              ∫⁻ p, f3 p ∂(volume.prod volume) := by
            rw [lintegral_add_right' _ hm3, lintegral_add_right' _ hm2]
        _ = (∫⁻ y', ∫⁻ z', f1 (y', z')) + (∫⁻ y', ∫⁻ z', f2 (y', z')) +
              ∫⁻ y', ∫⁻ z', f3 (y', z') := by
            rw [MeasureTheory.lintegral_prod _ hm1, MeasureTheory.lintegral_prod _ hm2,
              MeasureTheory.lintegral_prod _ hm3]
    refine hle1.trans_eq ?_
    have hB₁ : MeasurableSet B₁ := measurableSet_ball
    have hB₀ : MeasurableSet B₀ := measurableSet_ball
    have hi1 : ∫⁻ y', ∫⁻ z', f1 (y', z') = ∫⁻ y' in B₁, ∫⁻ z' in B₁, Φ (y', z') := by
      rw [← lintegral_indicator hB₁]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy : y' ∈ B₁
      · simp only [f1, indicator_of_mem hy, lintegral_indicator hB₁]
      · simp only [f1, indicator_of_notMem hy, lintegral_zero]
    have hi2 : ∫⁻ y', ∫⁻ z', f2 (y', z') = ∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z') := by
      rw [← lintegral_indicator hB₀]
      refine lintegral_congr fun y' ↦ ?_
      by_cases hy : y' ∈ B₀
      · simp only [f2, indicator_of_mem hy, lintegral_indicator hB₁.compl]
      · simp only [f2, indicator_of_notMem hy, lintegral_zero]
    have hi3 : ∫⁻ y', ∫⁻ z', f3 (y', z') = ∫⁻ z' in B₀, ∫⁻ y' in B₁ᶜ, Φ (y', z') := by
      have hm3 : AEMeasurable f3 (volume.prod volume) := by
        have heq : f3 = (B₁ᶜ ×ˢ B₀).indicator Φ := by
          ext ⟨y', z'⟩; by_cases hy : y' ∈ B₁ᶜ <;> by_cases hz : z' ∈ B₀ <;> simp [f3, hy, hz]
        rw [heq]; exact hΦ_aem.indicator (hB₁.compl.prod hB₀)
      rw [MeasureTheory.lintegral_lintegral_swap hm3, ← lintegral_indicator hB₀]
      refine lintegral_congr fun z' ↦ ?_
      by_cases hz : z' ∈ B₀
      · simp only [f3, indicator_of_mem hz, lintegral_indicator hB₁.compl]
      · rw [indicator_of_notMem hz]
        have h0 : ∀ y' : Euclid2, f3 (y', z') = 0 := fun y' ↦ by
          by_cases hy : y' ∈ B₁ᶜ <;> simp [f3, hy, hz]
        simp_rw [h0, lintegral_zero]
    rw [hi1, hi2, hi3]
  -- Bound on far-field regions (Region B and Region C).
  have hfar_tail : ∀ y' ∈ B₀,
      ∫⁻ z' in B₁ᶜ, ENNReal.ofReal (‖y' - z'‖ ^ (-3 : ℝ)) ≤ ENNReal.ofReal Ifar := by
    intro y' hy'
    rw [ENNReal.ofReal_toReal hIfar_ne]
    have hshift : ∫⁻ z' in B₁ᶜ, ENNReal.ofReal (‖y' - z'‖ ^ (-3 : ℝ)) =
        ∫⁻ h : Euclid2, (B₁ᶜ.indicator (fun z' ↦ ENNReal.ofReal (‖z' - y'‖ ^ (-3 : ℝ)))) h := by
      rw [lintegral_indicator measurableSet_ball.compl]
      refine setLIntegral_congr_fun measurableSet_ball.compl fun z' _ ↦ by
        rw [norm_sub_rev]
    rw [hshift, ← lintegral_add_right_eq_self _ y']
    rw [← lintegral_indicator isClosed_closedBall.measurableSet.compl]
    refine lintegral_mono fun h ↦ ?_
    by_cases hmem : h + y' ∈ B₁ᶜ
    · rw [indicator_of_mem hmem, add_sub_cancel_right]
      have hge : r₀ / 4 < ‖h‖ := by
        rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hmem
        rw [mem_ball_zero_iff] at hy'
        have := norm_add_le h y'
        linarith
      have hnot_cb : h ∈ (closedBall (0 : Euclid2) (r₀ / 4))ᶜ := by
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]; exact hge
      rw [indicator_of_mem hnot_cb]
    · rw [indicator_of_notMem hmem]; exact zero_le
  have hRegionB : ∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z') ≤
      ENNReal.ofReal (Ifar * Cw ^ 2 * hausdorff2Scale) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
    have h1 : ∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z') ≤
        ENNReal.ofReal Ifar * ∫⁻ y' in B₀, ‖gFlat y'‖ₑ ^ (2 : ℝ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' hy' ↦ ?_)
      have hinner : ∫⁻ z' in B₁ᶜ, Φ (y', z') =
          ‖gFlat y'‖ₑ ^ (2 : ℝ) * ∫⁻ z' in B₁ᶜ, ENNReal.ofReal (‖y' - z'‖ ^ (-3 : ℝ)) := by
        rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
        refine setLIntegral_congr_fun measurableSet_ball.compl fun z' hz' ↦ ?_
        have hnotz : z' ∉ B₀ := fun h ↦ hz' (ball_subset_ball (by linarith) h)
        simp only [Φ, gagliardoDiffQuotient_apply, gFlat, hw_zero z' hnotz, zero_mul]
        rw [enorm_gagliardoDiffQuotient_sq _ 0 ‖y' - z'‖ (norm_nonneg _), sub_zero,
          ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1
        rw [← ofReal_norm, Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
      rw [hinner, mul_comm]
      exact mul_le_mul_of_nonneg_right (hfar_tail y' hy') zero_le
    calc ∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z')
        ≤ ENNReal.ofReal Ifar * ∫⁻ y' in B₀, ‖gFlat y'‖ₑ ^ (2 : ℝ) := h1
      _ ≤ ENNReal.ofReal Ifar * ∫⁻ y' : Euclid2, ‖gFlat y'‖ₑ ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral B₀ _) zero_le
      _ ≤ ENNReal.ofReal Ifar *
            (ENNReal.ofReal (Cw ^ 2 * hausdorff2Scale) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ) :=
          mul_le_mul_of_nonneg_left hgFlat_l2_sq zero_le
      _ = ENNReal.ofReal (Ifar * Cw ^ 2 * hausdorff2Scale) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hIfar_nn, mul_assoc]
  have hRegionC : ∫⁻ z' in B₀, ∫⁻ y' in B₁ᶜ, Φ (y', z') ≤
      ENNReal.ofReal (Ifar * Cw ^ 2 * hausdorff2Scale) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
    have hsymm : ∀ y' z' : Euclid2, Φ (y', z') = Φ (z', y') := fun y' z' ↦ by
      simp only [Φ, gagliardoDiffQuotient_apply]
      rw [enorm_gagliardoDiffQuotient_sq _ _ _ (norm_nonneg _),
        enorm_gagliardoDiffQuotient_sq _ _ _ (norm_nonneg _), norm_sub_rev]
      congr 1; ring
    have heq : ∫⁻ z' in B₀, ∫⁻ y' in B₁ᶜ, Φ (y', z') = ∫⁻ y' in B₀, ∫⁻ z' in B₁ᶜ, Φ (y', z') := by
      refine setLIntegral_congr_fun measurableSet_ball fun z' _ ↦
        setLIntegral_congr_fun measurableSet_ball.compl fun y' _ ↦ hsymm y' z'
    rw [heq]; exact hRegionB
  -- Bound on near-field region A (`B₁ × B₁`).
  have hnear_tail : ∀ y' ∈ B₁,
      ∫⁻ z' in B₁, ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ)) ≤ ENNReal.ofReal Inear := by
    intro y' hy'
    rw [ENNReal.ofReal_toReal hInear_ne]
    have hshift : ∫⁻ z' in B₁, ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ)) =
        ∫⁻ h : Euclid2, (B₁.indicator (fun z' ↦ ENNReal.ofReal (‖z' - y'‖ ^ (-1 : ℝ)))) h := by
      rw [lintegral_indicator measurableSet_ball]
      refine setLIntegral_congr_fun measurableSet_ball fun z' _ ↦ by rw [norm_sub_rev]
    rw [hshift, ← lintegral_add_right_eq_self _ y', ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun h ↦ ?_
    by_cases hmem : h + y' ∈ B₁
    · rw [indicator_of_mem hmem, add_sub_cancel_right]
      have hlt : ‖h‖ < 2 * r₀ := by
        rw [mem_ball_zero_iff] at hmem hy'
        have := norm_sub_le (h + y') y'
        rw [add_sub_cancel_right] at this
        linarith
      rw [indicator_of_mem (mem_ball_zero_iff.mpr hlt)]
    · rw [indicator_of_notMem hmem]; exact zero_le
  have hRegionA : ∫⁻ y' in B₁, ∫⁻ z' in B₁, Φ (y', z') ≤
      ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) *
        (∫⁻ p, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) ∂(σ.prod σ)) +
      ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale) *
        ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
    have hpt_A : ∀ y' z' : Euclid2,
        Φ (y', z') ≤
          ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ) +
          ENNReal.ofReal (2 * Lw ^ 2) * (‖g (γ y')‖ₑ ^ (2 : ℝ) *
            ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ))) := by
      intro y' z'
      by_cases hyz : y' = z'
      · subst hyz; simp [Φ, gagliardoDiffQuotient_apply]
      have hpos : 0 < ‖y' - z'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hyz)
      have hγpos : 0 < ‖γ y' - γ z'‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hyz (hγ_inj h))
      have hdiff : gFlat y' - gFlat z' =
          w z' * (g (γ y') - g (γ z')) + (w y' - w z') * g (γ y') := by
        simp only [gFlat]; ring
      have hsq_le : (gFlat y' - gFlat z') ^ 2 ≤
          2 * Cw ^ 2 * (g (γ y') - g (γ z')) ^ 2 +
          2 * Lw ^ 2 * ‖y' - z'‖ ^ 2 * g (γ y') ^ 2 := by
        have h1 : (gFlat y' - gFlat z') ^ 2 ≤
            2 * (w z' * (g (γ y') - g (γ z'))) ^ 2 + 2 * ((w y' - w z') * g (γ y')) ^ 2 := by
          rw [hdiff]; nlinarith [sq_nonneg (w z' * (g (γ y') - g (γ z')) -
            (w y' - w z') * g (γ y'))]
        have h2 : (w z') ^ 2 ≤ Cw ^ 2 := by
          rw [← sq_abs (w z')]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_bd z') 2
        have h3 : (w y' - w z') ^ 2 ≤ Lw ^ 2 * ‖y' - z'‖ ^ 2 := by
          rw [← sq_abs (w y' - w z'), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hw_lip y' z') 2
        nlinarith [sq_nonneg (g (γ y') - g (γ z')), sq_nonneg (g (γ y'))]
      have hrpow_cmp : ‖y' - z'‖ ^ (-3 : ℝ) ≤ (1 + M) ^ 3 * ‖γ y' - γ z'‖ ^ (-3 : ℝ) := by
        have h1 : ‖γ y' - γ z'‖ ^ (3 : ℝ) ≤ ((1 + M) * ‖y' - z'‖) ^ (3 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (hγ_lip y' z') (by norm_num)
        rw [Real.mul_rpow (by linarith) (norm_nonneg _)] at h1
        rw [Real.rpow_neg (norm_nonneg _), Real.rpow_neg (norm_nonneg _)]
        have h3 : (1 + M) ^ (3 : ℝ) = (1 + M) ^ 3 := by norm_cast
        rw [h3] at h1
        have hp1 : 0 < ‖y' - z'‖ ^ (3 : ℝ) := Real.rpow_pos_of_pos hpos 3
        have hp2 : 0 < ‖γ y' - γ z'‖ ^ (3 : ℝ) := Real.rpow_pos_of_pos hγpos 3
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hp1 hp2]
        linarith
      have hrpow_cancel : ‖y' - z'‖ ^ 2 * ‖y' - z'‖ ^ (-3 : ℝ) = ‖y' - z'‖ ^ (-1 : ℝ) := by
        rw [← Real.rpow_natCast ‖y' - z'‖ 2, ← Real.rpow_add hpos]
        norm_num
      have hreal : (gFlat y' - gFlat z') ^ 2 * ‖y' - z'‖ ^ (-3 : ℝ) ≤
          (2 * Cw ^ 2 * (1 + M) ^ 3) * ((g (γ y') - g (γ z')) ^ 2 * ‖γ y' - γ z'‖ ^ (-3 : ℝ)) +
          (2 * Lw ^ 2) * (g (γ y') ^ 2 * ‖y' - z'‖ ^ (-1 : ℝ)) := by
        have hpos_r : 0 ≤ ‖y' - z'‖ ^ (-3 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
        calc (gFlat y' - gFlat z') ^ 2 * ‖y' - z'‖ ^ (-3 : ℝ)
            ≤ (2 * Cw ^ 2 * (g (γ y') - g (γ z')) ^ 2 +
                2 * Lw ^ 2 * ‖y' - z'‖ ^ 2 * g (γ y') ^ 2) * ‖y' - z'‖ ^ (-3 : ℝ) :=
              mul_le_mul_of_nonneg_right hsq_le hpos_r
          _ = 2 * Cw ^ 2 * (g (γ y') - g (γ z')) ^ 2 * ‖y' - z'‖ ^ (-3 : ℝ) +
              2 * Lw ^ 2 * (g (γ y') ^ 2 * (‖y' - z'‖ ^ 2 * ‖y' - z'‖ ^ (-3 : ℝ))) := by ring
          _ ≤ 2 * Cw ^ 2 * (g (γ y') - g (γ z')) ^ 2 *
                ((1 + M) ^ 3 * ‖γ y' - γ z'‖ ^ (-3 : ℝ)) +
              2 * Lw ^ 2 * (g (γ y') ^ 2 * ‖y' - z'‖ ^ (-1 : ℝ)) := by
              rw [hrpow_cancel]
              gcongr
          _ = (2 * Cw ^ 2 * (1 + M) ^ 3) *
                ((g (γ y') - g (γ z')) ^ 2 * ‖γ y' - γ z'‖ ^ (-3 : ℝ)) +
              (2 * Lw ^ 2) * (g (γ y') ^ 2 * ‖y' - z'‖ ^ (-1 : ℝ)) := by ring
      simp only [Φ, gagliardoDiffQuotient_apply]
      rw [enorm_gagliardoDiffQuotient_sq _ _ _ (norm_nonneg _),
        enorm_gagliardoDiffQuotient_sq _ _ _ (norm_nonneg _)]
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Cw ^ 2 * (1 + M) ^ 3),
        ENNReal.ofReal_mul (sq_nonneg (g (γ y') - g (γ z'))),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Lw ^ 2),
        ENNReal.ofReal_mul (sq_nonneg (g (γ y'))),
        ← ofReal_norm (g (γ y')), Real.norm_eq_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    -- Integrate both terms over `B₁ × B₁`.
    have hgγ_aem : AEMeasurable (fun y' ↦ g (γ y')) (volume.restrict B₁) :=
      (hg_lp.aestronglyMeasurable.comp_quasiMeasurePreserving hγ_qmp).aemeasurable
    have hA1_aem : ∀ y' : Euclid2, AEMeasurable
        (fun z' ↦ ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ))
        (volume.restrict B₁) := fun y' ↦ by
      simp_rw [gagliardoDiffQuotient_apply]
      have hsub : AEMeasurable (fun z' ↦ g (γ y') - g (γ z')) (volume.restrict B₁) :=
        aemeasurable_const.sub hgγ_aem
      have hden : Measurable fun z' : Euclid2 ↦
          ‖γ y' - γ z'‖ ^ ((((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2) :=
        (continuous_const.sub hγ_cont).norm.measurable.pow_const _
      exact aemeasurable_const.mul ((hsub.div hden.aemeasurable).eNorm.pow_const 2)
    have hA1_outer_aem : AEMeasurable
        (fun y' ↦ ∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ))
        (volume.restrict B₁) := by
      have hprod_aem : AEMeasurable (fun p : Euclid2 × Euclid2 ↦
          ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ p.1, γ p.2)‖ₑ ^ (2 : ℝ))
          ((volume.restrict B₁).prod (volume.restrict B₁)) := by
        simp_rw [gagliardoDiffQuotient_apply]
        have hsub : AEMeasurable (fun p : Euclid2 × Euclid2 ↦ g (γ p.1) - g (γ p.2))
            ((volume.restrict B₁).prod (volume.restrict B₁)) :=
          (hgγ_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
            (hgγ_aem.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        have hden : Measurable fun p : Euclid2 × Euclid2 ↦
            ‖γ p.1 - γ p.2‖ ^ ((((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2) :=
          ((hγ_cont.comp continuous_fst).sub
            (hγ_cont.comp continuous_snd)).norm.measurable.pow_const _
        exact aemeasurable_const.mul ((hsub.div hden.aemeasurable).eNorm.pow_const 2)
      exact hprod_aem.lintegral_prod_right'
    have hsplitA : ∫⁻ y' in B₁, ∫⁻ z' in B₁, Φ (y', z') ≤
        (∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ)) +
        (∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Lw ^ 2) *
          (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ)))) := by
      calc ∫⁻ y' in B₁, ∫⁻ z' in B₁, Φ (y', z')
          ≤ ∫⁻ y' in B₁, ∫⁻ z' in B₁,
              (ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
                ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ) +
               ENNReal.ofReal (2 * Lw ^ 2) *
                (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ)))) :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' _ ↦
              setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun z' _ ↦
                hpt_A y' z'))
        _ = ∫⁻ y' in B₁,
              ((∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
                ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ)) +
               (∫⁻ z' in B₁, ENNReal.ofReal (2 * Lw ^ 2) *
                (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ))))) :=
            setLIntegral_congr_fun measurableSet_ball fun y' _ ↦ lintegral_add_left' (hA1_aem y') _
        _ = _ := lintegral_add_left' hA1_outer_aem _
    -- Term A1 via double `lintegral_comp_chartGraph_le` + Tonelli on `σ × σ`.
    have hTermA1 : ∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
          ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ) ≤
        ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) *
          ∫⁻ p, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) ∂(σ.prod σ) := by
      have hgdq_aem : AEMeasurable
          (fun p : Euclid3 × Euclid3 ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ))
          (σ.prod σ) := by
        simp_rw [gagliardoDiffQuotient_apply]
        have hsub : AEMeasurable (fun p : Euclid3 × Euclid3 ↦ g p.1 - g p.2) (σ.prod σ) :=
          (hg_lp.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_fst).sub
            (hg_lp.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
        have hden : Measurable fun p : Euclid3 × Euclid3 ↦
            ‖p.1 - p.2‖ ^ ((((2 : ℕ) : ℝ) + (1 / 2) * 2) / 2) :=
          (measurable_fst.sub measurable_snd).norm.pow_const _
        exact (hsub.div hden.aemeasurable).eNorm.pow_const 2
      have hinner : ∀ y' : Euclid2,
          ∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
            ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
            (ENNReal.ofReal hausdorff2Scale *
              ∫⁻ y, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', y)‖ₑ ^ (2 : ℝ) ∂σ) := fun y' ↦ by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_of_nonneg_left
          (lintegral_comp_chartGraph_le hr₀ hM h0 hcd hlip hmatch measurableSet_ball Subset.rfl
            fun y ↦ ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', y)‖ₑ ^ (2 : ℝ)) zero_le
      calc ∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
              ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', γ z')‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ y' in B₁, ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) *
              (ENNReal.ofReal hausdorff2Scale *
                ∫⁻ y, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', y)‖ₑ ^ (2 : ℝ) ∂σ) :=
            setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' _ ↦ hinner y')
        _ = ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) * ENNReal.ofReal hausdorff2Scale *
              ∫⁻ y' in B₁, ∫⁻ y,
                ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (γ y', y)‖ₑ ^ (2 : ℝ) ∂σ := by
            simp_rw [← mul_assoc]
            rw [lintegral_const_mul' _ _
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        _ ≤ ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3) * ENNReal.ofReal hausdorff2Scale *
              (ENNReal.ofReal hausdorff2Scale *
                ∫⁻ x, ∫⁻ y, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (x, y)‖ₑ ^ (2 : ℝ) ∂σ ∂σ) :=
            mul_le_mul_of_nonneg_left
              (lintegral_comp_chartGraph_le hr₀ hM h0 hcd hlip hmatch measurableSet_ball Subset.rfl
                fun x ↦ ∫⁻ y, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g (x, y)‖ₑ ^ (2 : ℝ) ∂σ) zero_le
        _ = ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) *
              ∫⁻ p, ‖gagliardoDiffQuotient 2 (1 / 2) 2 g p‖ₑ ^ (2 : ℝ) ∂(σ.prod σ) := by
            rw [← MeasureTheory.lintegral_prod _ hgdq_aem, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 2; ring
    -- Term A2 via `hnear_tail` + `lintegral_comp_chartGraph_le`.
    have hTermA2 : ∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Lw ^ 2) *
          (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ))) ≤
        ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale) *
          ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
      calc ∫⁻ y' in B₁, ∫⁻ z' in B₁, ENNReal.ofReal (2 * Lw ^ 2) *
              (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal (‖y' - z'‖ ^ (-1 : ℝ)))
          ≤ ∫⁻ y' in B₁, ENNReal.ofReal (2 * Lw ^ 2) *
              (‖g (γ y')‖ₑ ^ (2 : ℝ) * ENNReal.ofReal Inear) := by
            refine setLIntegral_mono_ae' measurableSet_ball (Eventually.of_forall fun y' hy' ↦ ?_)
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              lintegral_const_mul' _ _
                (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hnear_tail y' hy') zero_le) zero_le
        _ = ENNReal.ofReal (2 * Lw ^ 2 * Inear) * ∫⁻ y' in B₁, ‖g (γ y')‖ₑ ^ (2 : ℝ) := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine setLIntegral_congr_fun measurableSet_ball fun y' _ ↦ ?_
            rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Lw ^ 2)]
            ring
        _ ≤ ENNReal.ofReal (2 * Lw ^ 2 * Inear) *
              (ENNReal.ofReal hausdorff2Scale * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ) :=
            mul_le_mul_of_nonneg_left
              (lintegral_comp_chartGraph_le hr₀ hM h0 hcd hlip hmatch measurableSet_ball Subset.rfl
                fun x ↦ ‖g x‖ₑ ^ (2 : ℝ)) zero_le
        _ = ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale) *
              ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂σ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    exact hsplitA.trans (add_le_add hTermA1 hTermA2)
  -- Combine all 3 regions and take square roots.
  have hgFlat_semi_sq : (gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat) ^ (2 : ℝ) ≤
      ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale +
          2 * Ifar * Cw ^ 2 * hausdorff2Scale) * (eLpNorm g 2 σ) ^ (2 : ℝ) +
      ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) *
        (gagliardoSeminorm 2 (1 / 2) 2 univ σ g) ^ (2 : ℝ) := by
    rw [gagliardoSeminorm_sq_eq_lintegral, eLpNorm_sq_eq_lintegral σ hg_lp.aestronglyMeasurable,
      gagliardoSeminorm_sq_eq_lintegral]
    have h1 := hsplit.trans (add_le_add (add_le_add hRegionA hRegionB) hRegionC)
    refine h1.trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      show 2 * Ifar * Cw ^ 2 * hausdorff2Scale =
        Ifar * Cw ^ 2 * hausdorff2Scale + Ifar * Cw ^ 2 * hausdorff2Scale by ring,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    ring
  have hgFlat_semi_le : gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat ≤
      ENNReal.ofReal K1 * eLpNorm g 2 σ +
        ENNReal.ofReal K2 * gagliardoSeminorm 2 (1 / 2) 2 univ σ g := by
    have hsq_rhs : ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale +
            2 * Ifar * Cw ^ 2 * hausdorff2Scale) * (eLpNorm g 2 σ) ^ (2 : ℝ) +
          ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) *
            (gagliardoSeminorm 2 (1 / 2) 2 univ σ g) ^ (2 : ℝ) ≤
        (ENNReal.ofReal K1 * eLpNorm g 2 σ +
          ENNReal.ofReal K2 * gagliardoSeminorm 2 (1 / 2) 2 univ σ g) ^ (2 : ℝ) := by
      have hK1_sq : ENNReal.ofReal K1 ^ (2 : ℝ) =
          ENNReal.ofReal (2 * Lw ^ 2 * Inear * hausdorff2Scale +
            2 * Ifar * Cw ^ 2 * hausdorff2Scale) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt (by positivity)]
      have hK2_sq : ENNReal.ofReal K2 ^ (2 : ℝ) =
          ENNReal.ofReal (2 * Cw ^ 2 * (1 + M) ^ 3 * hausdorff2Scale ^ 2) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
          Real.sq_sqrt (by positivity)]
      rw [← hK1_sq, ← hK2_sq,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      set X := ENNReal.ofReal K1 * eLpNorm g 2 σ
      set Y := ENNReal.ofReal K2 * gagliardoSeminorm 2 (1 / 2) 2 univ σ g
      rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two]
      calc X ^ 2 + Y ^ 2 ≤ X ^ 2 + 2 * X * Y + Y ^ 2 := by
            rw [add_assoc]; exact add_le_add le_rfl le_add_self
        _ = (X + Y) ^ 2 := by ring
    have hpow := ENNReal.rpow_le_rpow (hgFlat_semi_sq.trans hsq_rhs)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one,
      ← ENNReal.rpow_mul, mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one] at hpow
  have hgFlat_semi_ne : gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hgFlat_semi_le
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp.eLpNorm_ne_top,
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_semi.ne⟩
  refine ⟨hgFlat_lp, hgFlat_semi_ne, ?_⟩
  -- Convert ENNReal bounds to ℝ and compare with `boundarySlobodeckijNorm`.
  have hl2_le_norm : (eLpNorm g 2 σ).toReal ≤ boundarySlobodeckijNorm (1 / 2) 2 U₁ g := by
    rw [boundarySlobodeckijNorm_apply, show ENNReal.ofReal 2 = 2 by norm_num]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hsemi_le_norm : (gagliardoSeminorm 2 (1 / 2) 2 univ σ g).toReal ≤
      boundarySlobodeckijNorm (1 / 2) 2 U₁ g := by
    rw [boundarySlobodeckijNorm_apply]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have h1_real : (eLpNorm gFlat 2 volume).toReal ≤ K0 * (eLpNorm g 2 σ).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp.eLpNorm_ne_top) hgFlat_eLp
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h
  have h2_real : (gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat).toReal ≤
      K1 * (eLpNorm g 2 σ).toReal + K2 * (gagliardoSeminorm 2 (1 / 2) 2 univ σ g).toReal := by
    have h := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp.eLpNorm_ne_top,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_semi.ne⟩) hgFlat_semi_le
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp.eLpNorm_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_semi.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
    exact h
  have hK0_nn : 0 ≤ K0 := by positivity
  have hK1_nn : 0 ≤ K1 := Real.sqrt_nonneg _
  have hK2_nn : 0 ≤ K2 := Real.sqrt_nonneg _
  calc (eLpNorm gFlat 2 volume).toReal +
        (gagliardoSeminorm 2 (1 / 2) 2 univ volume gFlat).toReal
      ≤ K0 * (eLpNorm g 2 σ).toReal +
          (K1 * (eLpNorm g 2 σ).toReal + K2 * (gagliardoSeminorm 2 (1 / 2) 2 univ σ g).toReal) :=
        add_le_add h1_real h2_real
    _ ≤ K0 * boundarySlobodeckijNorm (1 / 2) 2 U₁ g +
          (K1 * boundarySlobodeckijNorm (1 / 2) 2 U₁ g +
            K2 * boundarySlobodeckijNorm (1 / 2) 2 U₁ g) := by
        gcongr
    _ = C_loc * boundarySlobodeckijNorm (1 / 2) 2 U₁ g := by simp only [C_loc]; ring

end MeasureTheory

end
