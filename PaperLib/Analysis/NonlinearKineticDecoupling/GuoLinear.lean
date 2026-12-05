module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoOps

/-!
# Weighted $L^2_\nu$ Bounds for Linearized Boltzmann Operators

Weighted $L^2_\nu$-to-$L^2_{\nu^{-1}}$ (equivalently $\nu^{-1/2} K \nu^{-1/2}$ on
$L^2(\mathbb{R}^d)$) operator bounds for the linearized Boltzmann integral operators:
the gain operators $K_{2,1}^{(\varphi)}$ (for even measurable angular profiles $\varphi$) and
$K_{2,2}^{(\varphi)}$ (for measurable angular profiles $\varphi$), the integral operator $K_1$,
and the combined operator $K = K_{2,1} + K_{2,2} - K_1$.

## Main results

- `MeasureTheory.integrable_inv_nu_sq_guoLinearK2GainProf_le`: weighted
  $L^2_\nu$-to-$L^2_{\nu^{-1}}$ bound for $K_{2,1}^{(\varphi)}$ with an even measurable
  weighted-$L^1$ angular profile $\varphi$.
- `MeasureTheory.integrable_inv_nu_sq_guoLinearK2StarProf_le`: weighted
  $L^2_\nu$-to-$L^2_{\nu^{-1}}$ bound for $K_{2,2}^{(\varphi)}$ with a measurable
  weighted-$L^1$ angular profile $\varphi$.
- `MeasureTheory.integrable_inv_nu_sq_guoLinearK1_le`: weighted
  $L^2_\nu$-to-$L^2_{\nu^{-1}}$ bound for $K_1$.
- `MeasureTheory.integrable_inv_nu_sq_guoLinearK_le`: weighted
  $L^2_\nu$-to-$L^2_{\nu^{-1}}$ bound for $K = K_{2,1} + K_{2,2} - K_1$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MeasureTheory

section WeightedL2BoundsAndSymmetry

private lemma ae_norm_eq_one_triple {d : ℕ} :
    ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 := by
  rw [ae_iff]
  have hs : MeasurableSet
      {q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) |
        ¬ ‖q.2‖ = 1} :=
    ((measurableSet_singleton (1 : ℝ)).preimage
      (continuous_norm.comp continuous_snd).measurable).compl
  rw [Measure.prod_apply_symm hs]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := d)] with uω huω
  simp [huω]

private lemma integrable_kernel_inner_mul_maxwellian {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        standardMaxwellian d p.1) (volume.prod (sphereSurfaceMeasure d)) := by
  have hbase := integrable_kernel_inner_mul_const hd hγ₀ hφ_meas hφ_int v
  have hm_fun : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d p.1) (volume.prod (sphereSurfaceMeasure d)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
            standardMaxwellian d p.1) =
        fun p ↦ (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1)) *
          Real.sqrt (standardMaxwellian d p.1) := by
      ext p
      have hM0 : 0 ≤ standardMaxwellian d p.1 :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      rw [mul_assoc, mul_assoc, Real.mul_self_sqrt hM0]
      ring
    rw [heq]
    exact hbase.aestronglyMeasurable.mul
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp continuous_fst).aestronglyMeasurable
  refine hbase.mono' hm_fun (.of_forall fun p ↦ ?_)
  have hMnn : 0 ≤ standardMaxwellian d p.1 :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
  have hsq : standardMaxwellian d p.1 =
      Real.sqrt (standardMaxwellian d p.1) * Real.sqrt (standardMaxwellian d p.1) :=
    (Real.mul_self_sqrt hMnn).symm
  have hnn1 : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)
  rw [Real.norm_of_nonneg (mul_nonneg hnn1 hMnn)]
  calc ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1
      = (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1)) * Real.sqrt (standardMaxwellian d p.1) := by
          conv_lhs => rw [hsq]
          ring
    _ ≤ (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          Real.sqrt (standardMaxwellian d p.1)) * 1 :=
        mul_le_mul_of_nonneg_left (sqrt_standardMaxwellian_le_one p.1)
          (mul_nonneg hnn1 (sqrt_standardMaxwellian_pos p.1).le)
    _ = _ := mul_one _

private lemma integral_sphere_kernel_mul_maxwellian {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    (v : EuclideanSpace ℝ (Fin d)) :
    (fun vStar ↦ ∫ uω, ‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
        standardMaxwellian d vStar ∂sphereSurfaceMeasure d) =ᵐ[volume]
      fun vStar ↦ gradProfileL1Norm d φ * (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
  filter_upwards [ae_ne_volume hd v] with vStar hv
  let e : EuclideanSpace ℝ (Fin d) := ‖v - vStar‖⁻¹ • (v - vStar)
  have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
  have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  have hinn : ∀ uω, inner ℝ (v - vStar) uω / ‖v - vStar‖ = inner ℝ e uω := fun uω ↦ by
    simp [e, real_inner_smul_left]; ring
  have heq1 : (fun uω ↦ ‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
        standardMaxwellian d vStar) =
      fun uω ↦ (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) *
        (abs ∘ φ) (inner ℝ e uω) := by
    ext uω; simp only [hinn, Function.comp_apply]; ring
  have hhint : IntegrableOn (fun s ↦ (abs ∘ φ) s * (1 - s ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Icc (-1) 1) volume :=
    hφ_int.congr ((ae_restrict_iff' measurableSet_Icc).mpr
      (.of_forall fun s _ ↦ by simp only [Function.comp_apply, gradProfileWeight_def]))
  have hsphere := (integrable_comp_inner_sphereSurfaceMeasure_of_integrableOn hd he
    (continuous_abs.measurable.comp hφ_meas) hhint).2
  rw [heq1, integral_const_mul, hsphere, gradProfileL1Norm_def]
  simp only [Function.comp_apply, gradProfileWeight_def]
  ring

lemma integrable_triple_nu_kernel_base {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
          standardMaxwellian d q.1.2 * (h q.1.1) ^ 2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
  let F := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h q.1.1) ^ 2
  have hF_aem : AEStronglyMeasurable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hm1 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ ‖q.1.1 - q.1.2‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable.pow_const γ
    have hm2 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)|) :=
      (continuous_abs.measurable.comp hφ_meas).comp (continuous_inner.measurable.comp
        ((continuous_fst.fst.sub (continuous_snd.comp continuous_fst)).measurable.prodMk
          measurable_snd) |>.div
        (continuous_norm.comp
          (continuous_fst.fst.sub (continuous_snd.comp continuous_fst))).measurable)
    have hm3 : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d q.1.2) :=
      ((contDiff_standardMaxwellian d).continuous.comp
        (continuous_snd.comp continuous_fst)).measurable
    have hm4 : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ (h q.1.1) ^ 2)
        ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
      ((hh.1.pow 2).comp_fst).comp_fst
    exact (((hm1.mul hm2).mul hm3).aestronglyMeasurable).mul hm4
  have hF_assoc : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    hF_aem.comp_quasiMeasurePreserving
      (measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving
  change Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d))
  rw [← ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F))]
  have hcomp : F ∘ MeasurableEquiv.prodAssoc.symm =
      fun r : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2) := rfl
  rw [hcomp, integrable_prod_iff hF_assoc]
  have h_inner : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v * (h v) ^ 2 := by
    intro v
    have hM := integrable_kernel_inner_mul_maxwellian hd hγ₀ hφ_meas hφ_int v
    have hM_mul : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      (hM.mul_const ((h v) ^ 2)).congr (.of_forall fun _ ↦ rfl)
    refine ⟨hM_mul, ?_⟩
    have hnn : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        0 ≤ F ((v, p.1), p.2) := fun p ↦
      mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
        (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le) (sq_nonneg _)
    simp_rw [Real.norm_of_nonneg (hnn _), integral_prod _ hM_mul]
    have hae : (fun vStar ↦ ∫ uω, F ((v, vStar), uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ (gradProfileL1Norm d φ * (h v) ^ 2) *
          (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
      have hae0 := integral_sphere_kernel_mul_maxwellian hd hφ_meas hφ_int v (γ := γ)
      filter_upwards [hae0] with vStar hvStar
      have heq : (fun uω ↦ F ((v, vStar), uω)) =
          fun uω ↦ (‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
            standardMaxwellian d vStar) * (h v) ^ 2 := rfl
      rw [heq, integral_mul_const, hvStar]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
    have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
    rw [guoCollisionFreq_def]
    field_simp [hcb.ne']
  refine ⟨.of_forall fun v ↦ (h_inner v).1, ?_⟩
  have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖F ((v, p.1), p.2)‖ ∂(volume.prod (sphereSurfaceMeasure d))) =
      fun v ↦ (gradProfileL1Norm d φ / gradCutoffConst d b) *
        (guoCollisionFreq d γ b v * (h v) ^ 2) := by
    ext v; rw [(h_inner v).2]; ring
  rw [heq]
  exact hh.2.const_mul _

lemma integral_triple_nu_kernel_base {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d),
      ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
        standardMaxwellian d q.1.2 * (h q.1.1) ^ 2
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      (gradProfileL1Norm d φ / gradCutoffConst d b) * guoNuNormSq d γ b h := by
  let F := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h q.1.1) ^ 2
  have hF_int := integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int hh
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F
  have hF_assoc_int : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F)).mpr hF_int
  change (∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = _
  rw [← hassoc]
  change (∫ r, F ((r.1, r.2.1), r.2.2) ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
  rw [integral_prod _ hF_assoc_int]
  have h_v : ∀ v : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * (guoCollisionFreq d γ b v * (h v) ^ 2) := by
    intro v
    have hM := integrable_kernel_inner_mul_maxwellian hd hγ₀ hφ_meas hφ_int v
    have hF_v : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F ((v, p.1), p.2)) (volume.prod (sphereSurfaceMeasure d)) :=
      (hM.mul_const ((h v) ^ 2)).congr (.of_forall fun _ ↦ rfl)
    rw [integral_prod _ hF_v]
    have hae : (fun vStar ↦ ∫ uω, F ((v, vStar), uω) ∂sphereSurfaceMeasure d) =ᵐ[volume]
        fun vStar ↦ (gradProfileL1Norm d φ * (h v) ^ 2) *
          (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
      have hae0 := integral_sphere_kernel_mul_maxwellian hd hφ_meas hφ_int v (γ := γ)
      filter_upwards [hae0] with vStar hvStar
      have heq : (fun uω ↦ F ((v, vStar), uω)) =
          fun uω ↦ (‖v - vStar‖ ^ γ * |φ (inner ℝ (v - vStar) uω / ‖v - vStar‖)| *
            standardMaxwellian d vStar) * (h v) ^ 2 := rfl
      rw [heq, integral_mul_const, hvStar]
      ring
    rw [integral_congr_ae hae, integral_const_mul]
    have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
    rw [guoCollisionFreq_def]
    field_simp [hcb.ne']
  simp_rw [h_v, integral_const_mul, guoNuNormSq_def]

/-- Weighted $L^2_\nu$-to-$L^2_{\nu^{-1}}$ operator bound for the first gain operator
$K_{2,1}^{(\varphi)}$ with an even measurable angular profile $\varphi$ satisfying weighted
$L^1$ integrability on $[-1, 1]$. -/
theorem integrable_inv_nu_sq_guoLinearK2GainProf_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ_even : ∀ s, φ (-s) = φ s)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    (∀ᵐ v ∂volume,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            h (elasticPostVel v p.1 p.2))
        (volume.prod (sphereSurfaceMeasure d))) ∧
    AEStronglyMeasurable (guoLinearK2GainProf d γ φ h) volume ∧
    Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK2GainProf d γ φ h v) ^ 2) volume ∧
    (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2GainProf d γ φ h v) ^ 2) ≤
      (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 * guoNuNormSq d γ b h := by
  let h0 := hh.1.mk h
  have hh0_meas : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  have hh_ae : h =ᵐ[volume] h0 := hh.1.ae_eq_mk
  have hh0_nu : guoNuMem d γ b h0 := by
    refine ⟨hh0_meas.aestronglyMeasurable, hh.2.congr ?_⟩
    filter_upwards [hh_ae] with v hv
    rw [hv]
  have hh0_sq_eq : guoNuNormSq d γ b h0 = guoNuNormSq d γ b h := by
    refine integral_congr_ae ?_
    filter_upwards [hh_ae] with v hv
    rw [hv]
  let F_post := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d (elasticPostVelStar q.1.1 q.1.2 q.2) *
      (h0 (elasticPostVel q.1.1 q.1.2 q.2)) ^ 2
  let F_base := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2
  have hF_base_int := integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int hh0_nu
  have hF_post_ae : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base (elasticTripleMap d q) := by
    have hae_w : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
      ae_norm_eq_one_triple
    filter_upwards [hae_w] with q hq
    simp only [F_post, F_base, elasticTripleMap_def, norm_elasticPostVel_sub_eq _ _ hq,
      inner_elasticPostVel_sub_eq_neg _ _ hq, neg_div]
    rw [hφ_even]
  have hF_post_int : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_elasticTripleMap d).integrable_comp_of_integrable hF_base_int).congr
      hF_post_ae.symm
  have hF_post_int_eq : (∫ q, F_post q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      (gradProfileL1Norm d φ / gradCutoffConst d b) * guoNuNormSq d γ b h := by
    have hcomp : (∫ q, F_base (elasticTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
        ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
      have hm := hF_base_int.aestronglyMeasurable
      have hmp := (measurePreserving_elasticTripleMap d).map_eq
      calc (∫ q, F_base (elasticTripleMap d q)
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
          = ∫ y, F_base y ∂Measure.map (elasticTripleMap d)
              ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
            (integral_map (measurePreserving_elasticTripleMap d).measurable.aemeasurable
              (by rw [hmp]; exact hm)).symm
        _ = ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
    rw [integral_congr_ae hF_post_ae, hcomp,
      integral_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int hh0_nu, hh0_sq_eq]
  have hF_post_assoc : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F_post ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F_post)).mpr hF_post_int
  have hB2_ae_int : ∀ᵐ v ∂volume, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F_post ((v, p.1), p.2))
      (volume.prod (sphereSurfaceMeasure d)) :=
    hF_post_assoc.prod_right_ae
  have hh_post_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ h (elasticPostVel q.1.1 q.1.2 q.2)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ h0 (elasticPostVel q.1.1 q.1.2 q.2) := by
    have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ h q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ h0 q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hh_ae)
    exact (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp h1
  have hh_post_assoc_ae : ∀ᵐ v ∂volume, ∀ᵐ p ∂(volume.prod (sphereSurfaceMeasure d)),
      h (elasticPostVel v p.1 p.2) = h0 (elasticPostVel v p.1 p.2) := by
    have hae := ((measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving.ae hh_post_ae)
    exact Measure.ae_ae_of_ae_prod hae
  have hA2_all : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v := by
    intro v
    have hM := integrable_kernel_inner_mul_maxwellian hd hγ₀ hφ_meas hφ_int v
    refine ⟨hM, ?_⟩
    rw [integral_prod _ hM,
      integral_congr_ae (integral_sphere_kernel_mul_maxwellian hd hφ_meas hφ_int v (γ := γ)),
      integral_const_mul]
    have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
    rw [guoCollisionFreq_def]
    field_simp [hcb.ne']
  let G0 := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      h0 (elasticPostVel v p.1 p.2)
  let G := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
      h (elasticPostVel v p.1 p.2)
  have hG0_meas : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G0 r.1 r.2) := by
    have hm1 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ‖r.1 - r.2.1‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable.pow_const γ
    have hm2 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        φ (inner ℝ (r.1 - r.2.1) r.2.2 / ‖r.1 - r.2.1‖)) :=
      hφ_meas.comp (continuous_inner.measurable.comp
        ((continuous_fst.sub (continuous_fst.comp continuous_snd)).measurable.prodMk
          (measurable_snd.comp measurable_snd)) |>.div
        (continuous_norm.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable)
    have hm3 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.sqrt (standardMaxwellian d r.2.1)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_fst.comp continuous_snd)).measurable
    have hm4 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.sqrt (standardMaxwellian d (elasticPostVelStar r.1 r.2.1 r.2.2))) := by
      have hc : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          elasticPostVelStar r.1 r.2.1 r.2.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hc.measurable
    have hm5 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h0 (elasticPostVel r.1 r.2.1 r.2.2)) := by
      have hc : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          elasticPostVel r.1 r.2.1 r.2.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact hh0_meas.comp hc.measurable
    exact (((hm1.mul hm2).mul hm3).mul hm4).mul hm5
  have hG_ae_int : ∀ᵐ v ∂volume, Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) ∧
      (guoCollisionFreq d γ b v)⁻¹ * (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (gradProfileL1Norm d φ / gradCutoffConst d b) *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hB2_ae_int] with v hvB2
    let A := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        standardMaxwellian d p.1)
    let B := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
        |h0 (elasticPostVel v p.1 p.2)|
    have hA2 : Integrable (fun p ↦ (A p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine (hA2_all v).1.congr (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d p.1 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      exact (Real.sq_sqrt hnn).symm
    have hB2 : Integrable (fun p ↦ (B p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hvB2.congr (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d (elasticPostVelStar v p.1 p.2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    have hmG0 : AEStronglyMeasurable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      (hG0_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hAB_bnd : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖G0 v p‖ = A p * B p := fun p ↦ by
      have h1 : 0 ≤ ‖v - p.1‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have h2 : 0 ≤ |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| := abs_nonneg _
      have h3 : 0 ≤ standardMaxwellian d p.1 :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      have h4 : 0 ≤ standardMaxwellian d (elasticPostVelStar v p.1 p.2) :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
      simp only [G0, A, B, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1,
        abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
      rw [Real.sqrt_mul (mul_nonneg h1 h2), Real.sqrt_mul (mul_nonneg h1 h2)]
      have hsq : Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
          Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) =
          ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| :=
        Real.mul_self_sqrt (mul_nonneg h1 h2)
      calc ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
            |h0 (elasticPostVel v p.1 p.2)|
          = (Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
              Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|)) *
              Real.sqrt (standardMaxwellian d p.1) *
              Real.sqrt (standardMaxwellian d (elasticPostVelStar v p.1 p.2)) *
              |h0 (elasticPostVel v p.1 p.2)| := by rw [hsq]
        _ = _ := by ring
    have hAB_int : Integrable (fun p ↦ A p * B p) (volume.prod (sphereSurfaceMeasure d)) := by
      have hmAB : AEStronglyMeasurable (fun p ↦ A p * B p)
          (volume.prod (sphereSurfaceMeasure d)) := by
        refine hmG0.norm.congr (.of_forall fun p ↦ hAB_bnd p)
      refine (hA2.add hB2).mono' hmAB (.of_forall fun p ↦ ?_)
      have hAnn : 0 ≤ A p := Real.sqrt_nonneg _
      have hBnn : 0 ≤ B p := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hAnn hBnn)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (A p - B p)]
    have hG0_int : Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      hAB_int.mono' hmG0 (.of_forall fun p ↦ le_of_eq (hAB_bnd p))
    refine ⟨hG0_int, ?_⟩
    have hCS := integral_sq_mul_le hA2 hB2 hAB_int
    have hA2_eq : (∫ p, (A p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v := by
      have hid : (fun p ↦ (A p) ^ 2) = fun p ↦ ‖v - p.1‖ ^ γ *
          |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1 := by
        ext p
        exact Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (abs_nonneg _)) (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le)
      rw [hid, (hA2_all v).2]
    have hB2_eq : (∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d (elasticPostVelStar v p.1 p.2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    have hle_abs : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 := by
      have hnorm : |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) := by
        calc |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))|
            = ‖∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖G0 v p‖ ∂(volume.prod (sphereSurfaceMeasure d)) :=
              norm_integral_le_integral_norm _
          _ = ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) := by
              simp_rw [hAB_bnd]
      rw [← sq_abs (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d)))]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [hA2_eq, hB2_eq] at hCS
    have hsq_le : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) :=
      hle_abs.trans hCS
    rw [← div_eq_inv_mul, div_le_iff₀ hν_pos]
    calc (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2
        ≤ (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := hsq_le
      _ = ((gradProfileL1Norm d φ / gradCutoffConst d b) *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) *
            guoCollisionFreq d γ b v := by ring
  have hG_int_ae : ∀ᵐ v ∂volume, Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hh_post_assoc_ae] with v hv1 hv2
    refine hv1.1.congr ?_
    filter_upwards [hv2] with p hp
    simp only [G, G0, hp]
  have hK_eq_ae : guoLinearK2GainProf d γ φ h =ᵐ[volume]
      fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hh_post_assoc_ae] with v hv1 hv2
    have hGv : Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hv1.1.congr ?_
      filter_upwards [hv2] with p hp
      simp only [G, G0, hp]
    have hG_eq : (fun p ↦ G v p) =ᵐ[volume.prod (sphereSurfaceMeasure d)] G0 v := by
      filter_upwards [hv2] with p hp
      simp only [G, G0, hp]
    rw [guoLinearK2GainProf_def, ← integral_prod _ hGv]
    exact integral_congr_ae hG_eq
  have hm_K0 : AEStronglyMeasurable
      (fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hG0_meas.aestronglyMeasurable.integral_prod_right'
  have hm_K : AEStronglyMeasurable (guoLinearK2GainProf d γ φ h) volume :=
    hm_K0.congr hK_eq_ae.symm
  have hm_nu : AEStronglyMeasurable
      (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2GainProf d γ φ h v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
      |>.aestronglyMeasurable).mul (hm_K.pow 2)
  have h_rhs_int : Integrable (fun v ↦ (gradProfileL1Norm d φ / gradCutoffConst d b) *
      ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hF_post_assoc.integral_prod_left.const_mul _
  have h_inv_int : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK2GainProf d γ φ h v) ^ 2) volume := by
    refine h_rhs_int.mono' hm_nu ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _)), hv_eq]
    exact hv_int.2
  refine ⟨hG_int_ae, hm_K, h_inv_int, ?_⟩
  have h_mono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2GainProf d γ φ h v) ^ 2) ≤
      ∫ v, (gradProfileL1Norm d φ / gradCutoffConst d b) *
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    refine integral_mono_ae h_inv_int h_rhs_int ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    rw [hv_eq]
    exact hv_int.2
  refine h_mono.trans_eq ?_
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F_post
  rw [integral_const_mul, ← integral_prod _ hF_post_assoc]
  change (gradProfileL1Norm d φ / gradCutoffConst d b) *
      (∫ r, F_post (MeasurableEquiv.prodAssoc.symm r)
        ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
  rw [hassoc, hF_post_int_eq]
  ring

/-- Weighted $L^2_\nu$-to-$L^2_{\nu^{-1}}$ operator bound for the second gain operator
$K_{2,2}^{(\varphi)}$ with an arbitrary measurable angular profile $\varphi$. -/
theorem integrable_inv_nu_sq_guoLinearK2StarProf_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : IntegrableOn (fun s ↦ |φ s| * gradProfileWeight d s) (Set.Icc (-1) 1) volume)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : guoNuMem d γ b h) :
    (∀ᵐ v ∂volume,
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            h (elasticPostVelStar v p.1 p.2))
        (volume.prod (sphereSurfaceMeasure d))) ∧
    AEStronglyMeasurable (guoLinearK2StarProf d γ φ h) volume ∧
    Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK2StarProf d γ φ h v) ^ 2) volume ∧
    (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2StarProf d γ φ h v) ^ 2) ≤
      (gradProfileL1Norm d φ / gradCutoffConst d b) ^ 2 * guoNuNormSq d γ b h := by
  let h0 := hh.1.mk h
  have hh0_meas : Measurable h0 := hh.1.stronglyMeasurable_mk.measurable
  have hh_ae : h =ᵐ[volume] h0 := hh.1.ae_eq_mk
  have hh0_nu : guoNuMem d γ b h0 := by
    refine ⟨hh0_meas.aestronglyMeasurable, hh.2.congr ?_⟩
    filter_upwards [hh_ae] with v hv
    rw [hv]
  have hh0_sq_eq : guoNuNormSq d γ b h0 = guoNuNormSq d γ b h := by
    refine integral_congr_ae ?_
    filter_upwards [hh_ae] with v hv
    rw [hv]
  let F_post := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d (elasticPostVel q.1.1 q.1.2 q.2) *
      (h0 (elasticPostVelStar q.1.1 q.1.2 q.2)) ^ 2
  let F_base := fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦
    ‖q.1.1 - q.1.2‖ ^ γ * |φ (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)| *
      standardMaxwellian d q.1.2 * (h0 q.1.1) ^ 2
  have hF_base_int := integrable_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int hh0_nu
  have hF_post_ae : F_post =ᵐ[(volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ F_base (elasticSwapTripleMap d q) := by
    have hae_w : ∀ᵐ q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
      ae_norm_eq_one_triple
    filter_upwards [hae_w] with q hq
    simp only [F_post, F_base, elasticSwapTripleMap_def, norm_elasticPostVelStar_sub_eq _ _ hq,
      inner_elasticPostVelStar_sub_eq _ _ hq]
  have hF_post_int : Integrable F_post ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
    ((measurePreserving_elasticSwapTripleMap d).integrable_comp_of_integrable hF_base_int).congr
      hF_post_ae.symm
  have hF_post_int_eq : (∫ q, F_post q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      (gradProfileL1Norm d φ / gradCutoffConst d b) * guoNuNormSq d γ b h := by
    have hcomp : (∫ q, F_base (elasticSwapTripleMap d q)
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
        ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
      have hm := hF_base_int.aestronglyMeasurable
      have hmp := (measurePreserving_elasticSwapTripleMap d).map_eq
      calc (∫ q, F_base (elasticSwapTripleMap d q)
            ∂((volume.prod volume).prod (sphereSurfaceMeasure d)))
          = ∫ y, F_base y ∂Measure.map (elasticSwapTripleMap d)
              ((volume.prod volume).prod (sphereSurfaceMeasure d)) :=
            (integral_map (measurePreserving_elasticSwapTripleMap d).measurable.aemeasurable
              (by rw [hmp]; exact hm)).symm
        _ = ∫ q, F_base q ∂((volume.prod volume).prod (sphereSurfaceMeasure d)) := by rw [hmp]
    rw [integral_congr_ae hF_post_ae, hcomp,
      integral_triple_nu_kernel_base hd hγ₀ hb hφ_meas hφ_int hh0_nu, hh0_sq_eq]
  have hF_post_assoc : Integrable
      (fun r : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        F_post ((r.1, r.2.1), r.2.2))
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding (g := F_post)).mpr hF_post_int
  have hB2_ae_int : ∀ᵐ v ∂volume, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ F_post ((v, p.1), p.2))
      (volume.prod (sphereSurfaceMeasure d)) :=
    hF_post_assoc.prod_right_ae
  have hh_post_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ h (elasticPostVelStar q.1.1 q.1.2 q.2)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ h0 (elasticPostVelStar q.1.1 q.1.2 q.2) := by
    have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ h q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)]
        fun q ↦ h0 q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hh_ae)
    exact (measurePreserving_elasticSwapTripleMap d).quasiMeasurePreserving.ae_eq_comp h1
  have hh_post_assoc_ae : ∀ᵐ v ∂volume, ∀ᵐ p ∂(volume.prod (sphereSurfaceMeasure d)),
      h (elasticPostVelStar v p.1 p.2) = h0 (elasticPostVelStar v p.1 p.2) :=
    Measure.ae_ae_of_ae_prod
      ((measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving.ae hh_post_ae)
  have hA2_all : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1
        ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v := by
    intro v
    have hM := integrable_kernel_inner_mul_maxwellian hd hγ₀ hφ_meas hφ_int v
    refine ⟨hM, ?_⟩
    rw [integral_prod _ hM,
      integral_congr_ae (integral_sphere_kernel_mul_maxwellian hd hφ_meas hφ_int v (γ := γ)),
      integral_const_mul]
    have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
    rw [guoCollisionFreq_def]
    field_simp [hcb.ne']
  let G0 := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      h0 (elasticPostVelStar v p.1 p.2)
  let G := fun (v : EuclideanSpace ℝ (Fin d))
      (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
    ‖v - p.1‖ ^ γ * φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      Real.sqrt (standardMaxwellian d p.1) *
      Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
      h (elasticPostVelStar v p.1 p.2)
  have hG0_meas : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ G0 r.1 r.2) := by
    have hm1 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ ‖r.1 - r.2.1‖ ^ γ) :=
      (continuous_norm.comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable.pow_const γ
    have hm2 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        φ (inner ℝ (r.1 - r.2.1) r.2.2 / ‖r.1 - r.2.1‖)) :=
      hφ_meas.comp (continuous_inner.measurable.comp
        ((continuous_fst.sub (continuous_fst.comp continuous_snd)).measurable.prodMk
          (measurable_snd.comp measurable_snd)) |>.div
        (continuous_norm.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).measurable)
    have hm3 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.sqrt (standardMaxwellian d r.2.1)) :=
      ((contDiff_sqrt_standardMaxwellian d).continuous.comp
        (continuous_fst.comp continuous_snd)).measurable
    have hm4 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        Real.sqrt (standardMaxwellian d (elasticPostVel r.1 r.2.1 r.2.2))) := by
      have hc : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          elasticPostVel r.1 r.2.1 r.2.2) := by
        simp only [elasticPostVel_apply]; fun_prop
      exact (contDiff_sqrt_standardMaxwellian d).continuous.measurable.comp hc.measurable
    have hm5 : Measurable (fun r : EuclideanSpace ℝ (Fin d) ×
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
        h0 (elasticPostVelStar r.1 r.2.1 r.2.2)) := by
      have hc : Continuous (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
          elasticPostVelStar r.1 r.2.1 r.2.2) := by
        simp only [elasticPostVelStar_apply]; fun_prop
      exact hh0_meas.comp hc.measurable
    exact (((hm1.mul hm2).mul hm3).mul hm4).mul hm5
  have hG_ae_int : ∀ᵐ v ∂volume, Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) ∧
      (guoCollisionFreq d γ b v)⁻¹ * (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (gradProfileL1Norm d φ / gradCutoffConst d b) *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hB2_ae_int] with v hvB2
    let A := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        standardMaxwellian d p.1)
    let B := fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
        standardMaxwellian d (elasticPostVel v p.1 p.2)) *
        |h0 (elasticPostVelStar v p.1 p.2)|
    have hA2 : Integrable (fun p ↦ (A p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine (hA2_all v).1.congr (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d p.1 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le
      exact (Real.sq_sqrt hnn).symm
    have hB2 : Integrable (fun p ↦ (B p) ^ 2) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hvB2.congr (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d (elasticPostVel v p.1 p.2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    have hmG0 : AEStronglyMeasurable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      (hG0_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hAB_bnd : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        ‖G0 v p‖ = A p * B p := fun p ↦ by
      have h1 : 0 ≤ ‖v - p.1‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) γ
      have h2 : 0 ≤ |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| := abs_nonneg _
      simp only [G0, A, B, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1,
        abs_of_nonneg (sqrt_standardMaxwellian_pos _).le]
      rw [Real.sqrt_mul (mul_nonneg h1 h2), Real.sqrt_mul (mul_nonneg h1 h2)]
      have hsq : Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
          Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) =
          ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| :=
        Real.mul_self_sqrt (mul_nonneg h1 h2)
      calc ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
            Real.sqrt (standardMaxwellian d p.1) *
            Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
            |h0 (elasticPostVelStar v p.1 p.2)|
          = (Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|) *
              Real.sqrt (‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)|)) *
              Real.sqrt (standardMaxwellian d p.1) *
              Real.sqrt (standardMaxwellian d (elasticPostVel v p.1 p.2)) *
              |h0 (elasticPostVelStar v p.1 p.2)| := by rw [hsq]
        _ = _ := by ring
    have hAB_int : Integrable (fun p ↦ A p * B p) (volume.prod (sphereSurfaceMeasure d)) := by
      have hmAB : AEStronglyMeasurable (fun p ↦ A p * B p)
          (volume.prod (sphereSurfaceMeasure d)) :=
        hmG0.norm.congr (.of_forall fun p ↦ hAB_bnd p)
      refine (hA2.add hB2).mono' hmAB (.of_forall fun p ↦ ?_)
      have hAnn : 0 ≤ A p := Real.sqrt_nonneg _
      have hBnn : 0 ≤ B p := mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
      rw [Real.norm_of_nonneg (mul_nonneg hAnn hBnn)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (A p - B p)]
    have hG0_int : Integrable (G0 v) (volume.prod (sphereSurfaceMeasure d)) :=
      hAB_int.mono' hmG0 (.of_forall fun p ↦ le_of_eq (hAB_bnd p))
    refine ⟨hG0_int, ?_⟩
    have hCS := integral_sq_mul_le hA2 hB2 hAB_int
    have hA2_eq : (∫ p, (A p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) =
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v := by
      have hid : (fun p ↦ (A p) ^ 2) = fun p ↦ ‖v - p.1‖ ^ γ *
          |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| * standardMaxwellian d p.1 := by
        ext p
        exact Real.sq_sqrt (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (abs_nonneg _)) (globalMaxwellian_pos (u := 0) one_pos one_pos p.1).le)
      rw [hid, (hA2_all v).2]
    have hB2_eq : (∫ p, (B p) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) =
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
      refine integral_congr_ae (.of_forall fun p ↦ ?_)
      have hnn : 0 ≤ ‖v - p.1‖ ^ γ * |φ (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)| *
          standardMaxwellian d (elasticPostVel v p.1 p.2) :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))
          (globalMaxwellian_pos (u := 0) one_pos one_pos _).le
      dsimp only [B, F_post]
      rw [mul_pow, Real.sq_sqrt hnn, sq_abs]
    have hle_abs : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 := by
      have hnorm : |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))| ≤
          ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) := by
        calc |∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))|
            = ‖∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ ∫ p, ‖G0 v p‖ ∂(volume.prod (sphereSurfaceMeasure d)) :=
              norm_integral_le_integral_norm _
          _ = ∫ p, A p * B p ∂(volume.prod (sphereSurfaceMeasure d)) := by
              simp_rw [hAB_bnd]
      rw [← sq_abs (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d)))]
      exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [hA2_eq, hB2_eq] at hCS
    have hsq_le : (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v *
          ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) :=
      hle_abs.trans hCS
    rw [← div_eq_inv_mul, div_le_iff₀ hν_pos]
    calc (∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2
        ≤ (gradProfileL1Norm d φ / gradCutoffConst d b) * guoCollisionFreq d γ b v *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := hsq_le
      _ = ((gradProfileL1Norm d φ / gradCutoffConst d b) *
            ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) *
            guoCollisionFreq d γ b v := by ring
  have hG_int_ae : ∀ᵐ v ∂volume, Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hh_post_assoc_ae] with v hv1 hv2
    refine hv1.1.congr ?_
    filter_upwards [hv2] with p hp
    simp only [G, G0, hp]
  have hK_eq_ae : guoLinearK2StarProf d γ φ h =ᵐ[volume]
      fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hG_ae_int, hh_post_assoc_ae] with v hv1 hv2
    have hGv : Integrable (G v) (volume.prod (sphereSurfaceMeasure d)) := by
      refine hv1.1.congr ?_
      filter_upwards [hv2] with p hp
      simp only [G, G0, hp]
    have hG_eq : (fun p ↦ G v p) =ᵐ[volume.prod (sphereSurfaceMeasure d)] G0 v := by
      filter_upwards [hv2] with p hp
      simp only [G, G0, hp]
    rw [guoLinearK2StarProf_def, ← integral_prod _ hGv]
    exact integral_congr_ae hG_eq
  have hm_K0 : AEStronglyMeasurable
      (fun v ↦ ∫ p, G0 v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hG0_meas.aestronglyMeasurable.integral_prod_right'
  have hm_K : AEStronglyMeasurable (guoLinearK2StarProf d γ φ h) volume :=
    hm_K0.congr hK_eq_ae.symm
  have hm_nu : AEStronglyMeasurable
      (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2StarProf d γ φ h v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
      |>.aestronglyMeasurable).mul (hm_K.pow 2)
  have h_rhs_int : Integrable (fun v ↦ (gradProfileL1Norm d φ / gradCutoffConst d b) *
      ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hF_post_assoc.integral_prod_left.const_mul _
  have h_inv_int : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK2StarProf d γ φ h v) ^ 2) volume := by
    refine h_rhs_int.mono' hm_nu ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _)), hv_eq]
    exact hv_int.2
  refine ⟨hG_int_ae, hm_K, h_inv_int, ?_⟩
  have h_mono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2StarProf d γ φ h v) ^ 2) ≤
      ∫ v, (gradProfileL1Norm d φ / gradCutoffConst d b) *
        ∫ p, F_post ((v, p.1), p.2) ∂(volume.prod (sphereSurfaceMeasure d)) := by
    refine integral_mono_ae h_inv_int h_rhs_int ?_
    filter_upwards [hG_ae_int, hK_eq_ae] with v hv_int hv_eq
    rw [hv_eq]
    exact hv_int.2
  refine h_mono.trans_eq ?_
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding F_post
  rw [integral_const_mul, ← integral_prod _ hF_post_assoc]
  change (gradProfileL1Norm d φ / gradCutoffConst d b) *
      (∫ r, F_post (MeasurableEquiv.prodAssoc.symm r)
        ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = _
  rw [hassoc, hF_post_int_eq]
  ring

theorem integrable_inv_nu_sq_guoLinearK1_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (guoLinearK1 d γ b h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) ≤
        C ^ 2 * guoNuNormSq d γ b h := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_lb : ∀ v : EuclideanSpace ℝ (Fin d), ν₀ ≤ guoCollisionFreq d γ b v := fun v ↦ by
    have hpow : (1 : ℝ) ≤ (1 + ‖v‖) ^ γ := Real.one_le_rpow (by linarith [norm_nonneg v]) hγ₀
    calc ν₀ = ν₀ * 1 := (mul_one ν₀).symm
      _ ≤ ν₀ * (1 + ‖v‖) ^ γ := mul_le_mul_of_nonneg_left hpow hν₀.le
      _ ≤ guoCollisionFreq d γ b v := (hbd v).1
  have hwt_sq : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ((1 + ‖u‖) ^ γ * Real.sqrt (standardMaxwellian d u)) ^ 2) volume := by
    have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
          ((1 + ‖u‖) ^ γ * Real.sqrt (standardMaxwellian d u)) ^ 2) =
        fun u ↦ (1 + ‖u‖) ^ (2 * γ) * standardMaxwellian d u := by
      ext u
      have hpow : ((1 + ‖u‖) ^ γ) ^ (2 : ℕ) = (1 + ‖u‖) ^ (2 * γ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
      have hMnn : 0 ≤ standardMaxwellian d u :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos u).le
      rw [mul_pow, Real.sq_sqrt hMnn, hpow]
    rw [heq]
    have hdom : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (2 ^ (2 : ℝ) * (1 + ‖u‖ ^ 2) ^ (2 : ℝ)) * standardMaxwellian d u) volume :=
      ((integrable_rpow_norm_standardMaxwellian d 2).const_mul (2 ^ (2 : ℝ))).congr
        (.of_forall fun u ↦ by dsimp; ring)
    have hc : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖u‖) ^ (2 * γ) * standardMaxwellian d u) :=
      ((continuous_const.add continuous_norm).rpow_const fun u ↦
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg u)))).mul
        (contDiff_standardMaxwellian d).continuous
    refine hdom.mono' hc.aestronglyMeasurable (.of_forall fun u ↦ ?_)
    have hMnn : 0 ≤ standardMaxwellian d u :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos u).le
    have hu1 : 0 ≤ 1 + ‖u‖ := add_nonneg zero_le_one (norm_nonneg u)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu1 _) hMnn)]
    have h1 : (1 + ‖u‖) ^ (2 * γ) ≤ (1 + ‖u‖) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) (by linarith)
    have h2 : (1 + ‖u‖) ^ (2 : ℝ) ≤ 2 ^ (2 : ℝ) * (1 + ‖u‖ ^ 2) ^ (2 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      nlinarith [sq_nonneg (‖u‖ - 1)]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hMnn
  let I : ℝ := ∫ u : EuclideanSpace ℝ (Fin d),
    ((1 + ‖u‖) ^ γ * Real.sqrt (standardMaxwellian d u)) ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  let C : ℝ := gradCutoffConst d b * ν₀⁻¹ * I
  have hC_nn : 0 ≤ C :=
    mul_nonneg (mul_nonneg (gradCutoffConst_pos hd hb).le (inv_nonneg.mpr hν₀.le)) hI_nn
  refine ⟨C, hC_nn, fun {h} hh ↦ ?_⟩
  have hh_l2 : Integrable (fun vStar ↦ (h vStar) ^ 2) volume := hh.mem_l2 hd hγ₀ hγ₁ hb
  have h_prod_int : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun vStar ↦ ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar)
        volume := by
    intro v
    have hm : AEStronglyMeasurable (fun vStar ↦
        ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) volume :=
      ((((continuous_norm.comp (continuous_const.sub continuous_id)).rpow_const
        (fun _ ↦ Or.inr hγ₀)).mul
          (contDiff_sqrt_standardMaxwellian d).continuous).aestronglyMeasurable).mul
        hh.1
    have hdom : Integrable (fun vStar ↦
        (1 + ‖v‖) ^ γ * (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) ^ 2 +
          (h vStar) ^ 2)) volume :=
      (hwt_sq.add hh_l2).const_mul _
    refine hdom.mono' hm (.of_forall fun vStar ↦ ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (sqrt_standardMaxwellian_pos vStar).le, Real.norm_eq_abs]
    have h1 : ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * |h vStar| ≤
        (1 + ‖v‖) ^ γ * (((1 + ‖vStar‖) ^ γ *
          Real.sqrt (standardMaxwellian d vStar)) * |h vStar|) := by
      have hsub := norm_sub_rpow_le_one_add hγ₀ v vStar
      calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * |h vStar|
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * Real.sqrt (standardMaxwellian d vStar) *
              |h vStar| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsub (sqrt_standardMaxwellian_pos vStar).le)
              (abs_nonneg _)
        _ = _ := by ring
    have h2 : ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |h vStar| ≤
        ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) ^ 2 + (h vStar) ^ 2 := by
      nlinarith [sq_nonneg ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar) -
        |h vStar|),
        sq_abs (h vStar)]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (by positivity) _))
  have hK1_meas : AEStronglyMeasurable (guoLinearK1 d γ b h) volume := by
    have hm_prod : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - p.2‖ ^ γ * Real.sqrt (standardMaxwellian d p.2) * h p.2) (volume.prod volume) :=
      (((continuous_norm.comp (continuous_fst.sub continuous_snd)).rpow_const
        (fun _ ↦ Or.inr hγ₀)).mul
        ((contDiff_sqrt_standardMaxwellian d).continuous.comp
          continuous_snd)).aestronglyMeasurable.mul
        hh.1.comp_snd
    exact ((continuous_const.mul
      (contDiff_sqrt_standardMaxwellian d).continuous).aestronglyMeasurable).mul
      hm_prod.integral_prod_right'
  have hpt : ∀ v : EuclideanSpace ℝ (Fin d),
      (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2 ≤
        (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * (1 + ‖v‖) ^ (2 * γ) *
          standardMaxwellian d v * I * (∫ vStar, (h vStar) ^ 2) := by
    intro v
    have hint_abs : Integrable (fun vStar ↦
        ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |h vStar|) volume := by
      have hm : AEStronglyMeasurable (fun vStar ↦
          ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |h vStar|) volume :=
        ((((continuous_const.add continuous_norm).rpow_const fun u ↦
          Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg u)))).mul
          (contDiff_sqrt_standardMaxwellian d).continuous).aestronglyMeasurable).mul hh.1.norm
      refine (hwt_sq.add hh_l2).mono' hm (.of_forall fun vStar ↦ ?_)
      have hv1 : 0 ≤ 1 + ‖vStar‖ := add_nonneg zero_le_one (norm_nonneg vStar)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv1 _)
        (sqrt_standardMaxwellian_pos vStar).le) (abs_nonneg _))]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) -
        |h vStar|), sq_abs (h vStar)]
    have h_abs : |∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar| ≤
        (1 + ‖v‖) ^ γ * ∫ vStar, ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) *
          |h vStar| := by
      calc |∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar|
          = ‖∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ vStar, ‖‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ vStar, (1 + ‖v‖) ^ γ *
              (((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) * |h vStar|) := by
            refine integral_mono (h_prod_int v).norm (hint_abs.const_mul _) fun vStar ↦ ?_
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
              Real.norm_of_nonneg (sqrt_standardMaxwellian_pos vStar).le, Real.norm_eq_abs]
            have hsub := norm_sub_rpow_le_one_add hγ₀ v vStar
            calc ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * |h vStar|
                ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) *
                    Real.sqrt (standardMaxwellian d vStar) * |h vStar| :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hsub (sqrt_standardMaxwellian_pos vStar).le)
                    (abs_nonneg _)
              _ = _ := by ring
        _ = (1 + ‖v‖) ^ γ * ∫ vStar, ((1 + ‖vStar‖) ^ γ *
              Real.sqrt (standardMaxwellian d vStar)) * |h vStar| := integral_const_mul _ _
    have hcs : (∫ vStar, ((1 + ‖vStar‖) ^ γ *
        Real.sqrt (standardMaxwellian d vStar)) * |h vStar|) ^ 2 ≤
        I * ∫ vStar, (h vStar) ^ 2 := by
      have hh_abs_sq : Integrable (fun vStar ↦ (|h vStar|) ^ 2) volume :=
        hh_l2.congr (.of_forall fun vStar ↦ (sq_abs (h vStar)).symm)
      have h1 := integral_sq_mul_le hwt_sq hh_abs_sq hint_abs
      simp_rw [sq_abs] at h1
      exact h1
    have hK1_sq : (guoLinearK1 d γ b h v) ^ 2 ≤
        (gradCutoffConst d b) ^ 2 * standardMaxwellian d v *
          (1 + ‖v‖) ^ (2 * γ) * (I * ∫ vStar, (h vStar) ^ 2) := by
      simp only [guoLinearK1_def, mul_pow]
      have hMnn : 0 ≤ standardMaxwellian d v :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
      rw [Real.sq_sqrt hMnn]
      have hsq_abs : (∫ vStar,
          ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) ^ 2 ≤
          ((1 + ‖v‖) ^ γ) ^ 2 * (I * ∫ vStar, (h vStar) ^ 2) := by
        have h1 : (∫ vStar,
            ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) ^ 2 ≤
            ((1 + ‖v‖) ^ γ * ∫ vStar, ((1 + ‖vStar‖) ^ γ * Real.sqrt (standardMaxwellian d vStar)) *
              |h vStar|) ^ 2 := by
          rw [← sq_abs (∫ vStar, _)]
          exact pow_le_pow_left₀ (abs_nonneg _) h_abs 2
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
      have h2γ : ((1 + ‖v‖) ^ γ) ^ 2 = (1 + ‖v‖) ^ (2 * γ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
      rw [h2γ] at hsq_abs
      have hcb_M : 0 ≤ (gradCutoffConst d b) ^ 2 * standardMaxwellian d v :=
        mul_nonneg (sq_nonneg _) hMnn
      calc (gradCutoffConst d b) ^ 2 * standardMaxwellian d v *
            (∫ vStar, ‖v - vStar‖ ^ γ * Real.sqrt (standardMaxwellian d vStar) * h vStar) ^ 2
          ≤ (gradCutoffConst d b) ^ 2 * standardMaxwellian d v *
              ((1 + ‖v‖) ^ (2 * γ) * (I * ∫ vStar, (h vStar) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_abs hcb_M
        _ = (gradCutoffConst d b) ^ 2 * standardMaxwellian d v *
              (1 + ‖v‖) ^ (2 * γ) * (I * ∫ vStar, (h vStar) ^ 2) := by ring
    have hinv_le : (guoCollisionFreq d γ b v)⁻¹ ≤ ν₀⁻¹ :=
      inv_anti₀ hν₀ (hν_lb v)
    calc (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2
        ≤ ν₀⁻¹ * (guoLinearK1 d γ b h v) ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      _ ≤ ν₀⁻¹ * ((gradCutoffConst d b) ^ 2 * standardMaxwellian d v *
            (1 + ‖v‖) ^ (2 * γ) * (I * ∫ vStar, (h vStar) ^ 2)) :=
          mul_le_mul_of_nonneg_left hK1_sq (inv_nonneg.mpr hν₀.le)
      _ = _ := by ring
  have h_dom_int : Integrable (fun v ↦ (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * (1 + ‖v‖) ^ (2 * γ) *
      standardMaxwellian d v * I * (∫ vStar, (h vStar) ^ 2)) volume := by
    refine (hwt_sq.const_mul ((gradCutoffConst d b) ^ 2 * ν₀⁻¹ * I *
      ∫ vStar, (h vStar) ^ 2)).congr (.of_forall fun v ↦ ?_)
    have hpow : ((1 + ‖v‖) ^ γ) ^ (2 : ℕ) = (1 + ‖v‖) ^ (2 * γ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
    have hMnn : 0 ≤ standardMaxwellian d v :=
      (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
    dsimp only
    rw [mul_pow, Real.sq_sqrt hMnn, hpow]
    ring
  have hm_nu : AEStronglyMeasurable
      (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv.aestronglyMeasurable).mul
      (hK1_meas.pow 2)
  have h_inv_int : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK1 d γ b h v) ^ 2) volume := by
    refine h_dom_int.mono' hm_nu (.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hν₀.trans_le (hν_lb v)).le) (sq_nonneg _))]
    exact hpt v
  refine ⟨hK1_meas, h_inv_int, ?_⟩
  have h_int_le : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) ≤
      (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * I ^ 2 * ∫ vStar, (h vStar) ^ 2 := by
    refine (integral_mono h_inv_int h_dom_int hpt).trans_eq ?_
    have heq : (fun v ↦ (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * (1 + ‖v‖) ^ (2 * γ) *
          standardMaxwellian d v * I * ∫ vStar, (h vStar) ^ 2) =
        fun v ↦ ((gradCutoffConst d b) ^ 2 * ν₀⁻¹ * I * ∫ vStar, (h vStar) ^ 2) *
          ((1 + ‖v‖) ^ γ * Real.sqrt (standardMaxwellian d v)) ^ 2 := by
      ext v
      have hpow : ((1 + ‖v‖) ^ γ) ^ (2 : ℕ) = (1 + ‖v‖) ^ (2 * γ) := by
        rw [← Real.rpow_two, ← Real.rpow_mul (by positivity), mul_comm]
      have hMnn : 0 ≤ standardMaxwellian d v :=
        (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
      rw [mul_pow, Real.sq_sqrt hMnn, hpow]
      ring
    rw [heq, integral_const_mul]
    simp only [I]; ring
  obtain ⟨ν₀', hν₀', hν_lb', hl2_le⟩ := integral_sq_le_inv_nu₀_mul_guoNuNormSq hd hγ₀ hγ₁ hb hh
  have hI_eq_l2 : (∫ vStar, (h vStar) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b h := by
    rw [guoNuNormSq_def, ← integral_const_mul]
    refine integral_mono hh_l2 (hh.2.const_mul _) fun v ↦ ?_
    calc (h v) ^ 2 = ν₀⁻¹ * (ν₀ * (h v) ^ 2) := by field_simp [hν₀.ne']
      _ ≤ ν₀⁻¹ * (guoCollisionFreq d γ b v * (h v) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hν_lb v) (sq_nonneg _))
            (inv_nonneg.mpr hν₀.le)
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2)
      ≤ (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * I ^ 2 * ∫ vStar, (h vStar) ^ 2 := h_int_le
    _ ≤ (gradCutoffConst d b) ^ 2 * ν₀⁻¹ * I ^ 2 * (ν₀⁻¹ * guoNuNormSq d γ b h) :=
        mul_le_mul_of_nonneg_left hI_eq_l2 (by positivity)
    _ = C ^ 2 * guoNuNormSq d γ b h := by simp only [C]; ring

lemma integrable_mul_of_inv_nu_sq_integrable {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_inv : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (f v) ^ 2) volume)
    (hg : guoNuMem d γ b g) :
    Integrable (fun v ↦ f v * g v) volume ∧
      (∫ v, f v * g v) ^ 2 ≤
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (f v) ^ 2) * guoNuNormSq d γ b g := by
  obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν_pos : ∀ v, 0 < guoCollisionFreq d γ b v := fun v ↦
    lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
  let f1 := fun v ↦ (guoCollisionFreq d γ b v) ^ (-(1 / 2 : ℝ)) * f v
  let g1 := fun v ↦ Real.sqrt (guoCollisionFreq d γ b v) * g v
  have hf1_sq : Integrable (fun v ↦ (f1 v) ^ 2) volume := by
    refine hf_inv.congr (.of_forall fun v ↦ ?_)
    dsimp only [f1]; symm
    rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (hν_pos v).le,
      show (-(1 / 2 : ℝ) * (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have hg1_sq : Integrable (fun v ↦ (g1 v) ^ 2) volume := by
    refine hg.2.congr (.of_forall fun v ↦ ?_)
    dsimp only [g1]
    rw [mul_pow, Real.sq_sqrt (hν_pos v).le]
  have hm_fg : AEStronglyMeasurable (fun v ↦ f v * g v) volume := hf_meas.mul hg.1
  have hfg_eq : (fun v ↦ f v * g v) = fun v ↦ f1 v * g1 v := by
    ext v
    dsimp only [f1, g1]
    have hpos := hν_pos v
    have hr : (guoCollisionFreq d γ b v) ^ (-(1 / 2 : ℝ)) * Real.sqrt (guoCollisionFreq d γ b v) =
        1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero]
    calc f v * g v = 1 * (f v * g v) := (one_mul _).symm
      _ = ((guoCollisionFreq d γ b v) ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (guoCollisionFreq d γ b v)) * (f v * g v) := by rw [hr]
      _ = _ := by ring
  have h_prod_int : Integrable (fun v ↦ f v * g v) volume := by
    refine (hf1_sq.add hg1_sq).mono' hm_fg (.of_forall fun v ↦ ?_)
    rw [congrFun hfg_eq v, Real.norm_eq_abs]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (|f1 v| - |g1 v|), abs_mul (f1 v) (g1 v), sq_abs (f1 v), sq_abs (g1 v)]
  have hf1g1_int : Integrable (fun v ↦ f1 v * g1 v) volume := hfg_eq ▸ h_prod_int
  refine ⟨h_prod_int, ?_⟩
  have hcs := integral_sq_mul_le hf1_sq hg1_sq hf1g1_int
  have h1 : (∫ v, (f1 v) ^ 2) = ∫ v, (guoCollisionFreq d γ b v)⁻¹ * (f v) ^ 2 :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only [f1]
      rw [mul_pow, ← Real.rpow_two, ← Real.rpow_mul (hν_pos v).le,
        show (-(1 / 2 : ℝ) * (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one])
  have h2 : (∫ v, (g1 v) ^ 2) = guoNuNormSq d γ b g :=
    integral_congr_ae (.of_forall fun v ↦ by
      dsimp only [g1]; rw [mul_pow, Real.sq_sqrt (hν_pos v).le])
  rw [← hfg_eq, h1, h2] at hcs
  exact hcs

theorem integrable_inv_nu_sq_guoLinearK_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : EuclideanSpace ℝ (Fin d) → ℝ}, guoNuMem d γ b h →
      AEStronglyMeasurable (guoLinearK d γ b h) volume ∧
      Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v) ^ 2) volume ∧
      (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v) ^ 2) ≤
        C ^ 2 * guoNuNormSq d γ b h := by
  obtain ⟨C1, hC1_nn, hK1⟩ := integrable_inv_nu_sq_guoLinearK1_le hd hγ₀ hγ₁ hb
  have hbs := isGradCutoffProfile_symCutoffProfile hb
  have hφ_int : IntegrableOn (fun s ↦ |symCutoffProfile b s| * gradProfileWeight d s)
      (Set.Icc (-1) 1) volume := by
    refine hbs.1.congr ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun s _ ↦ ?_))
    dsimp only
    rw [gradProfileWeight_def, abs_of_nonneg (symCutoffProfile_nonneg b s)]
  refine ⟨3 + 2 * C1, by linarith, fun {h} hh ↦ ?_⟩
  obtain ⟨_, hm21, hint21, hle21⟩ := integrable_inv_nu_sq_guoLinearK2GainProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) (fun s ↦ symCutoffProfile_neg b s) hφ_int hh
  obtain ⟨_, hm22, hint22, hle22⟩ := integrable_inv_nu_sq_guoLinearK2StarProf_le hd hγ₀ hγ₁ hb
    (measurable_symCutoffProfile b) hφ_int hh
  obtain ⟨hm1, hint1, hle1⟩ := hK1 hh
  have hmK : AEStronglyMeasurable (guoLinearK d γ b h) volume := (hm21.add hm22).sub hm1
  have hratio : gradProfileL1Norm d (symCutoffProfile b) / gradCutoffConst d b = 1 := by
    rw [gradProfileL1Norm_symCutoffProfile, div_self (gradCutoffConst_pos hd hb).ne']
  rw [hratio, one_pow, one_mul] at hle21 hle22
  have hintK : Integrable (fun v ↦ (guoCollisionFreq d γ b v)⁻¹ *
      (guoLinearK d γ b h v) ^ 2) volume := by
    refine ((hint21.add hint22).add hint1).const_mul 3 |>.mono' ?_ (.of_forall fun v ↦ ?_)
    · exact ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.measurable.inv
        |>.aestronglyMeasurable).mul (hmK.pow 2)
    · obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
      have hν_pos : 0 < guoCollisionFreq d γ b v :=
        lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hν_pos.le) (sq_nonneg _))]
      have hsq3 : (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v -
          guoLinearK1 d γ b h v) ^ 2 ≤
          3 * ((guoLinearK2Gain d γ b h v) ^ 2 + (guoLinearK2Star d γ b h v) ^ 2 +
            (guoLinearK1 d γ b h v) ^ 2) := by
        nlinarith [sq_nonneg (guoLinearK2Gain d γ b h v - guoLinearK2Star d γ b h v),
          sq_nonneg (guoLinearK2Gain d γ b h v + guoLinearK1 d γ b h v),
          sq_nonneg (guoLinearK2Star d γ b h v + guoLinearK1 d γ b h v)]
      dsimp only [Pi.add_apply]
      rw [guoLinearK_def]
      calc (guoCollisionFreq d γ b v)⁻¹ *
            (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v - guoLinearK1 d γ b h v) ^ 2
          ≤ (guoCollisionFreq d γ b v)⁻¹ *
              (3 * ((guoLinearK2Gain d γ b h v) ^ 2 + (guoLinearK2Star d γ b h v) ^ 2 +
                (guoLinearK1 d γ b h v) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq3 (inv_nonneg.mpr hν_pos.le)
        _ = 3 * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Gain d γ b h v) ^ 2 +
              (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Star d γ b h v) ^ 2 +
              (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) := by ring
  refine ⟨hmK, hintK, ?_⟩
  have h_sum_int : Integrable (fun v ↦
      3 * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Gain d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Star d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2)) volume :=
    ((hint21.add hint22).add hint1).const_mul 3
  have hmono : (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v) ^ 2) ≤
      ∫ v, 3 * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Gain d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Star d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2) := by
    refine integral_mono hintK h_sum_int fun v ↦ ?_
    obtain ⟨ν₀, _, hν₀, _, hbd⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
    have hν_pos : 0 < guoCollisionFreq d γ b v :=
      lt_of_lt_of_le (mul_pos hν₀ (Real.rpow_pos_of_pos (by positivity) γ)) (hbd v).1
    have hsq3 : (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v -
        guoLinearK1 d γ b h v) ^ 2 ≤
        3 * ((guoLinearK2Gain d γ b h v) ^ 2 + (guoLinearK2Star d γ b h v) ^ 2 +
          (guoLinearK1 d γ b h v) ^ 2) := by
      nlinarith [sq_nonneg (guoLinearK2Gain d γ b h v - guoLinearK2Star d γ b h v),
        sq_nonneg (guoLinearK2Gain d γ b h v + guoLinearK1 d γ b h v),
        sq_nonneg (guoLinearK2Star d γ b h v + guoLinearK1 d γ b h v)]
    rw [guoLinearK_def]
    calc (guoCollisionFreq d γ b v)⁻¹ *
          (guoLinearK2Gain d γ b h v + guoLinearK2Star d γ b h v - guoLinearK1 d γ b h v) ^ 2
        ≤ (guoCollisionFreq d γ b v)⁻¹ *
            (3 * ((guoLinearK2Gain d γ b h v) ^ 2 + (guoLinearK2Star d γ b h v) ^ 2 +
              (guoLinearK1 d γ b h v) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq3 (inv_nonneg.mpr hν_pos.le)
      _ = _ := by ring
  have hrhs : (∫ v, 3 * ((guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Gain d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Star d γ b h v) ^ 2 +
        (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2)) =
      3 * ((∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Gain d γ b h v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK2Star d γ b h v) ^ 2) +
        (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2)) := by
    rw [integral_const_mul]
    congr 1
    exact (integral_add (hint21.add hint22) hint1).trans
      (congrArg (· + _) (integral_add hint21 hint22))
  have hnu_nn : 0 ≤ guoNuNormSq d γ b h := guoNuNormSq_nonneg hd hγ₀ hγ₁ hb h
  simp only [guoLinearK2Gain_def, guoLinearK2Star_def] at hmono hrhs ⊢
  calc (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK d γ b h v) ^ 2)
      ≤ 3 * ((∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoLinearK2GainProf d γ (symCutoffProfile b) h v) ^ 2) +
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ *
            (guoLinearK2StarProf d γ (symCutoffProfile b) h v) ^ 2) +
          (∫ v, (guoCollisionFreq d γ b v)⁻¹ * (guoLinearK1 d γ b h v) ^ 2)) :=
        hmono.trans_eq hrhs
    _ ≤ 3 * (guoNuNormSq d γ b h + guoNuNormSq d γ b h + C1 ^ 2 * guoNuNormSq d γ b h) := by
        gcongr
    _ = (3 * (2 + C1 ^ 2)) * guoNuNormSq d γ b h := by ring
    _ ≤ (3 + 2 * C1) ^ 2 * guoNuNormSq d γ b h := by
        refine mul_le_mul_of_nonneg_right ?_ hnu_nn
        nlinarith [sq_nonneg C1, hC1_nn]

end WeightedL2BoundsAndSymmetry

end MeasureTheory
