module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoVelEst

/-!
# Unweighted $L^2_v$ Bilinear Estimates for Regularized (`thetaR`) Collision Operators

1. Fixed-$v$ product integral `integral_prod_symCutoff_mul` for `symCutoffProfile b`.
2. Unweighted $L^2_v$ bounds (`O(R^γ)`) for `velGainIntegrand`, `velLossIntegrand`,
   `guoGammaPhaseShiftOp` (gain and loss shifts), `guoGammaRawWith`, and `guoGammaWith`
   with cutoff weight `thetaR γ R` (`R > 0`).
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section VelREstimates

private lemma measurable_elasticPostVel_triple (d : ℕ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel q.1.1 q.1.2 q.2) :=
  (by
    simp only [elasticPostVel_apply]
    fun_prop : Continuous (fun q :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel q.1.1 q.1.2 q.2)).measurable

private lemma measurable_elasticPostVelStar_triple (d : ℕ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar q.1.1 q.1.2 q.2) :=
  (by
    simp only [elasticPostVelStar_apply]
    fun_prop : Continuous (fun q :
        (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar q.1.1 q.1.2 q.2)).measurable

private lemma measurable_elasticPostVel_fixed {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2) :=
  (by
    simp only [elasticPostVel_apply]
    fun_prop : Continuous (fun p :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVel v p.1 p.2)).measurable

private lemma measurable_elasticPostVelStar_fixed {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2) :=
  (by
    simp only [elasticPostVelStar_apply]
    fun_prop : Continuous (fun p :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      elasticPostVelStar v p.1 p.2)).measurable

private lemma measurable_symCutoff_fixed {d : ℕ} (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) :=
  (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
    ((continuous_const.sub continuous_fst).measurable.prodMk measurable_snd) |>.div
    (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable)

private lemma measurable_symCutoff_triple' {d : ℕ} (b : ℝ → ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) := by
  have hsub : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
    (continuous_fst.comp continuous_fst |>.sub (continuous_snd.comp continuous_fst)).measurable
  exact (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
    (hsub.prodMk measurable_snd) |>.div (continuous_norm.measurable.comp hsub))

private lemma integral_prod_symCutoff_mul {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_m : Measurable g)
    (hg_nn : ∀ v, 0 ≤ g v) (hg : Integrable g volume)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g p.1)
      (volume.prod (sphereSurfaceMeasure d)) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g p.1
      ∂(volume.prod (sphereSurfaceMeasure d))) =
      gradCutoffConst d b * ∫ vStar, g vStar := by
  let P : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * g p.1
  have hP_meas : AEStronglyMeasurable P (volume.prod (sphereSurfaceMeasure d)) :=
    ((measurable_symCutoff_fixed b v).mul (hg_m.comp measurable_fst)).aestronglyMeasurable
  have h_ae : ∀ᵐ vStar ∂volume,
      Integrable (fun uω ↦ P (vStar, uω)) (sphereSurfaceMeasure d) ∧
      (∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) = gradCutoffConst d b * g vStar ∧
      (∫ uω, P (vStar, uω) ∂sphereSurfaceMeasure d) = gradCutoffConst d b * g vStar := by
    filter_upwards [ae_ne_volume hd v] with vStar hv
    have hne : v - vStar ≠ 0 := sub_ne_zero.mpr (Ne.symm hv)
    obtain ⟨hs_int, hs_eq⟩ :=
      boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (γ := 0) hne
    have hfun : (fun uω ↦ P (vStar, uω)) =
        fun uω ↦ gradCutoffKernel (0 : ℝ) (symCutoffProfile b) (v - vStar) uω * g vStar := by
      ext uω; simp [P, gradCutoffKernel_apply]
    have hint_uω : Integrable (fun uω ↦ P (vStar, uω)) (sphereSurfaceMeasure d) := by
      rw [hfun]; exact hs_int.mul_const (g vStar)
    have heq_uω : (∫ uω, P (vStar, uω) ∂sphereSurfaceMeasure d) =
        gradCutoffConst d b * g vStar := by
      rw [hfun, integral_mul_const]
      have hbol : (∫ uω, gradCutoffKernel (0 : ℝ) (symCutoffProfile b) (v - vStar) uω
          ∂sphereSurfaceMeasure d) =
          boltzmannAngularIntegral (gradCutoffKernel (0 : ℝ) (symCutoffProfile b))
            (v - vStar) := rfl
      rw [hbol, hs_eq, Real.rpow_zero, one_mul, mul_comm]
    have hnorm_uω : (∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) =
        gradCutoffConst d b * g vStar := by
      rw [← heq_uω]
      refine integral_congr_ae (.of_forall fun uω ↦ Real.norm_of_nonneg ?_)
      exact mul_nonneg (symCutoffProfile_nonneg b _) (hg_nn vStar)
    exact ⟨hint_uω, hnorm_uω, heq_uω⟩
  have h_outer : Integrable
      (fun vStar ↦ ∫ uω, ‖P (vStar, uω)‖ ∂sphereSurfaceMeasure d) volume :=
    (hg.const_mul (gradCutoffConst d b)).congr (h_ae.mono fun _ h ↦ h.2.1.symm)
  have hP_int : Integrable P (volume.prod (sphereSurfaceMeasure d)) :=
    (integrable_prod_iff hP_meas).mpr ⟨h_ae.mono fun _ h ↦ h.1, h_outer⟩
  refine ⟨hP_int, ?_⟩
  rw [integral_prod _ hP_int, integral_congr_ae (h_ae.mono fun _ h ↦ h.2.2), integral_const_mul]

private lemma integrable_triple_assoc {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hM_int : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ M q.1.1 (q.1.2, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d))) :
    Integrable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ M r.1 r.2)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
  ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
    MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hM_int

private lemma sq_integral_l2_of_triple_majorant {d : ℕ}
    {F M : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {K₁ K₂ Mval : ℝ} (_hK₁ : 0 ≤ K₁) (_hK₂ : 0 ≤ K₂)
    (hF_aem : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ F q.1.1 (q.1.2, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hM_int : Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ M q.1.1 (q.1.2, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hM_eq : (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d),
        M q.1.1 (q.1.2, q.2) ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) = Mval)
    (h_ae_bd : ∀ᵐ v ∂volume,
      Integrable (M v) (volume.prod (sphereSurfaceMeasure d)) →
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
          K₁ * (K₂ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            M v p ∂(volume.prod (sphereSurfaceMeasure d)))) :
    AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) ≤
      K₁ * K₂ * Mval := by
  have hF_assoc : AEStronglyMeasurable
      (fun r : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F r.1 r.2)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    hF_aem.comp_quasiMeasurePreserving (measurePreserving_tripleAssoc d).symm.quasiMeasurePreserving
  have hM_assoc := integrable_triple_assoc hM_int
  have hI1_aem : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          F v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hF_assoc.integral_prod_right'
  have hI_aem : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) volume :=
    hI1_aem.pow 2
  have hM_outer : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          M v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hM_assoc.integral_prod_left
  have hMaj : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        K₁ * K₂ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          M v p ∂(volume.prod (sphereSurfaceMeasure d))) volume :=
    hM_outer.const_mul (K₁ * K₂)
  have hle_ae : ∀ᵐ v ∂volume,
      ‖(∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2‖ ≤
        K₁ * K₂ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          M v p ∂(volume.prod (sphereSurfaceMeasure d)) := by
    filter_upwards [hM_assoc.prod_right_ae, h_ae_bd] with v hMv hbd
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hbd hMv).trans_eq (by ring)
  have hSq_int := hMaj.mono' hI_aem hle_ae
  refine ⟨hI1_aem, hSq_int, ?_⟩
  have hmono : (∫ v, (∫ p, F v p ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) ≤
      ∫ v, K₁ * K₂ * ∫ p, M v p ∂(volume.prod (sphereSurfaceMeasure d)) :=
    integral_mono_ae hSq_int hMaj (hle_ae.mono fun v hv ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hv)
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp'
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ M q.1.1 (q.1.2, q.2))
  have hassoc' :
      (∫ z : EuclideanSpace ℝ (Fin d) ×
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        M z.1 z.2 ∂(volume.prod (volume.prod (sphereSurfaceMeasure d)))) = Mval :=
    (integral_congr_ae (.of_forall fun ⟨_, _, _⟩ ↦ rfl)).trans (hassoc.trans hM_eq)
  have hMaj_eq : (∫ v, K₁ * K₂ * ∫ p, M v p ∂(volume.prod (sphereSurfaceMeasure d))) =
      K₁ * K₂ * Mval := by
    rw [integral_const_mul, ← integral_prod _ hM_assoc, hassoc']
  exact hmono.trans_eq hMaj_eq

private lemma fixed_kw_bounds {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {R : ℝ} (hR : 0 < R)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁_m : Measurable f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    (v : EuclideanSpace ℝ (Fin d)) :
    let C₀ := max C₁ 0
    let Iq : ℝ := ∫ w : EuclideanSpace ℝ (Fin d), qM d w
    let K₁ : ℝ := R ^ γ * C₀ * gradCutoffConst d b * Iq
    let kw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        (‖v - p.1‖ ^ γ * thetaR γ R (v - p.1) * |f₁ p.1|)
    (∀ p, 0 ≤ kw p) ∧ Measurable kw ∧
    (∀ p, kw p ≤ R ^ γ * C₀ *
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)) ∧
    Integrable (fun p ↦ (Real.sqrt (kw p)) ^ 2) (volume.prod (sphereSurfaceMeasure d)) ∧
    (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (Real.sqrt (kw p)) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) ≤ K₁ := by
  intro C₀ Iq K₁ kw
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hRγ : 0 ≤ R ^ γ := Real.rpow_nonneg hR.le γ
  have hq_m : Measurable (qM d) := (contDiff_qM d).continuous.measurable
  have hq_int : Integrable (qM d) volume :=
    (integrable_poly_mul_qM d 0).congr (.of_forall fun w ↦ by simp)
  have hkw_nn : ∀ p, 0 ≤ kw p := fun p ↦
    mul_nonneg (symCutoffProfile_nonneg b _)
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (thetaR_nonneg _ _ _))
        (abs_nonneg _))
  have hkw_m : Measurable kw := by
    have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        v - p.1) := (continuous_const.sub continuous_fst).measurable
    have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖v - p.1‖ ^ γ * thetaR γ R (v - p.1) * |f₁ p.1|) :=
      (((continuous_norm.measurable.comp hsub).pow_const γ).mul
        ((measurable_thetaR γ R).comp hsub)).mul
        ((continuous_abs.measurable.comp hf₁_m).comp measurable_fst)
    exact (measurable_symCutoff_fixed b v).mul hm2
  have hf₁_bd' : ∀ w, |f₁ w| ≤ C₀ * qM d w := fun w ↦
    (hf₁_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qM_pos w).le)
  have hkw_bd1 : ∀ p, kw p ≤ R ^ γ * C₀ *
      (symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1) := fun p ↦ by
    have hth := norm_rpow_mul_thetaR_le hγ₀ hR (v - p.1)
    have hf := hf₁_bd' p.1
    have hs := symCutoffProfile_nonneg b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)
    have hw : ‖v - p.1‖ ^ γ * thetaR γ R (v - p.1) * |f₁ p.1| ≤
        R ^ γ * (C₀ * qM d p.1) := mul_le_mul hth hf (abs_nonneg _) hRγ
    exact (mul_le_mul_of_nonneg_left hw hs).trans_eq (by ring)
  have hkw_bd2 : ∀ p, kw p ≤ R ^ γ * C₀ *
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) := fun p ↦ by
    have hs := symCutoffProfile_nonneg b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖)
    have hqm : symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1 ≤
        symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (qM_le_one p.1) hs
    exact (hkw_bd1 p).trans (mul_le_mul_of_nonneg_left hqm (mul_nonneg hRγ hC₀))
  obtain ⟨hPq_int, hPq_eq⟩ :=
    integral_prod_symCutoff_mul hd hb hq_m (fun w ↦ (qM_pos w).le) hq_int v
  have hsq : (fun p ↦ (Real.sqrt (kw p)) ^ 2) = kw := funext fun p ↦ Real.sq_sqrt (hkw_nn p)
  have hLp2_int : Integrable (fun p ↦ (Real.sqrt (kw p)) ^ 2)
      (volume.prod (sphereSurfaceMeasure d)) := by
    rw [hsq]
    refine (hPq_int.const_mul (R ^ γ * C₀)).mono' hkw_m.aestronglyMeasurable
      (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (hkw_nn p)]
    exact hkw_bd1 p
  have hLp_le : (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      (Real.sqrt (kw p)) ^ 2 ∂(volume.prod (sphereSurfaceMeasure d))) ≤ K₁ := by
    rw [hsq]
    calc (∫ p, kw p ∂(volume.prod (sphereSurfaceMeasure d)))
        ≤ ∫ p, (R ^ γ * C₀) *
            (symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) * qM d p.1)
            ∂(volume.prod (sphereSurfaceMeasure d)) :=
          integral_mono (by rwa [← hsq]) (hPq_int.const_mul _) hkw_bd1
      _ = K₁ := by rw [integral_const_mul, hPq_eq]; dsimp only [K₁, Iq]; ring
  exact ⟨hkw_nn, hkw_m, hkw_bd2, hLp2_int, hLp_le⟩

private lemma velGain_thetaR_l2_measurable {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {R : ℝ} (hR : 0 < R)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁_m : Measurable f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_m : Measurable A) (hB_m : Measurable B)
    (hA_l2 : Integrable (fun v ↦ (A v) ^ 2) volume)
    (hB_l2 : Integrable (fun v ↦ (B v) ^ 2) volume) :
    let K := (gradCutoffConst d b) ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), qM d w
    AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) ≤
      K * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
        (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) ∧
    (∀ᵐ v ∂volume, Integrable (velGainIntegrand d γ b (thetaR γ R) f₁ A B v)
      (volume.prod (sphereSurfaceMeasure d))) := by
  intro K
  let C₀ := max C₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hRγ : 0 ≤ R ^ γ := Real.rpow_nonneg hR.le γ
  let Iq : ℝ := ∫ w : EuclideanSpace ℝ (Fin d), qM d w
  have hIq_nn : 0 ≤ Iq := integral_nonneg fun w ↦ (qM_pos w).le
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  let M : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun v p ↦
    symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      (A (elasticPostVel v p.1 p.2)) ^ 2 * (B (elasticPostVelStar v p.1 p.2)) ^ 2
  have hM_triple := integral_triple_symCutoff_elastic_mul hd hb
    (hA_m.pow_const 2) (hB_m.pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hA_l2 hB_l2
  have hF_aem : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        velGainIntegrand d γ b (thetaR γ R) f₁ A B q.1.1 (q.1.2, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hsub : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
      (continuous_fst.comp continuous_fst |>.sub (continuous_snd.comp continuous_fst)).measurable
    have hm_ker : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          thetaR γ R (q.1.1 - q.1.2) * f₁ q.1.2) :=
      ((((continuous_norm.measurable.pow_const γ).comp hsub).mul
        (measurable_symCutoff_triple' b)).mul ((measurable_thetaR γ R).comp hsub)).mul
        (hf₁_m.comp (measurable_snd.comp measurable_fst))
    have hm_A := hA_m.comp (measurable_elasticPostVel_triple d)
    have hm_B := hB_m.comp (measurable_elasticPostVelStar_triple d)
    exact (((hm_ker.mul hm_A).mul hm_B).aestronglyMeasurable).congr
      (.of_forall fun q ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, velGainIntegrand_def])
  let K₁ : ℝ := R ^ γ * C₀ * gradCutoffConst d b * Iq
  let K₂ : ℝ := R ^ γ * C₀
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (mul_nonneg hRγ hC₀) hcb_nn) hIq_nn
  have hK₂ : 0 ≤ K₂ := mul_nonneg hRγ hC₀
  have h_ae_int : ∀ v, Integrable (M v) (volume.prod (sphereSurfaceMeasure d)) →
      Integrable (velGainIntegrand d γ b (thetaR γ R) f₁ A B v)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        K₁ * (K₂ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          M v p ∂(volume.prod (sphereSurfaceMeasure d))) := fun v hMv ↦ by
    let μp : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      volume.prod (sphereSurfaceMeasure d)
    let kw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        (‖v - p.1‖ ^ γ * thetaR γ R (v - p.1) * |f₁ p.1|)
    obtain ⟨hkw_nn, hkw_m, hkw_bd2, hLp2_int, hLp_le⟩ :=
      fixed_kw_bounds hd hγ₀ hR hb hf₁_m hf₁_bd v
    let Lp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ Real.sqrt (kw p)
    let Rp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      Real.sqrt (kw p) * |A (elasticPostVel v p.1 p.2)| * |B (elasticPostVelStar v p.1 p.2)|
    have hRp_m : AEStronglyMeasurable Rp μp := by
      have hmA := (continuous_abs.measurable.comp hA_m).comp (measurable_elasticPostVel_fixed v)
      have hmB := (continuous_abs.measurable.comp hB_m).comp
        (measurable_elasticPostVelStar_fixed v)
      exact (((Real.continuous_sqrt.measurable.comp hkw_m).mul hmA).mul hmB).aestronglyMeasurable
    have hRp2_eq : ∀ p, (Rp p) ^ 2 =
        kw p * (A (elasticPostVel v p.1 p.2)) ^ 2 * (B (elasticPostVelStar v p.1 p.2)) ^ 2 :=
      fun p ↦ by
        dsimp only [Rp]
        rw [mul_pow, mul_pow, Real.sq_sqrt (hkw_nn p), sq_abs, sq_abs]
    have hRp2_int : Integrable (fun p ↦ (Rp p) ^ 2) μp := by
      refine (hMv.const_mul K₂).mono' (hRp_m.pow 2) (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hRp2_eq p]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hkw_bd2 p)
          (sq_nonneg (A (elasticPostVel v p.1 p.2))))
        (sq_nonneg (B (elasticPostVelStar v p.1 p.2)))
      exact h1.trans_eq (by dsimp only [M, K₂]; ring)
    have hLp_m : AEStronglyMeasurable Lp μp :=
      (Real.continuous_sqrt.measurable.comp hkw_m).aestronglyMeasurable
    have hLR_int : Integrable (fun p ↦ Lp p * Rp p) μp :=
      integrable_mul_of_sq_integrable hLp_m hRp_m hLp2_int hRp2_int
    have hLR_eq : ∀ p, Lp p * Rp p = |velGainIntegrand d γ b (thetaR γ R) f₁ A B v p| :=
      fun p ↦ by
        have hmul : Lp p * Rp p = (Real.sqrt (kw p) * Real.sqrt (kw p)) *
            |A (elasticPostVel v p.1 p.2)| * |B (elasticPostVelStar v p.1 p.2)| := by
          dsimp only [Lp, Rp]; ring
        rw [hmul, Real.mul_self_sqrt (hkw_nn p)]
        dsimp only [kw]
        rw [velGainIntegrand_def,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (symCutoffProfile_nonneg b _),
          abs_of_nonneg (thetaR_nonneg _ _ _)]
        ring
    have hF_m : AEStronglyMeasurable (velGainIntegrand d γ b (thetaR γ R) f₁ A B v) μp := by
      have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v - p.1) := (continuous_const.sub continuous_fst).measurable
      have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            thetaR γ R (v - p.1) * f₁ p.1) :=
        ((((continuous_norm.measurable.comp hsub).pow_const γ).mul
          (measurable_symCutoff_fixed b v)).mul ((measurable_thetaR γ R).comp hsub)).mul
          (hf₁_m.comp measurable_fst)
      have hmA := hA_m.comp (measurable_elasticPostVel_fixed v)
      have hmB := hB_m.comp (measurable_elasticPostVelStar_fixed v)
      exact ((hm1.mul hmA).mul hmB).aestronglyMeasurable
    have hF_int : Integrable (velGainIntegrand d γ b (thetaR γ R) f₁ A B v) μp := by
      refine hLR_int.mono' hF_m (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, hLR_eq p]
    refine ⟨hF_int, ?_⟩
    have hcs := abs_integral_mul_le_sqrt hLp2_int hRp2_int hLR_int
    have habs_int : |∫ p, velGainIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ≤
        ∫ p, Lp p * Rp p ∂μp := by
      refine (abs_integral_le_integral_abs).trans_eq ?_
      exact integral_congr_ae (.of_forall fun p ↦ (hLR_eq p).symm)
    have hbound_prod : |∫ p, velGainIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ≤
        Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp) :=
      habs_int.trans ((le_abs_self _).trans hcs)
    have hRp_le : (∫ p, (Rp p) ^ 2 ∂μp) ≤ K₂ * ∫ p, M v p ∂μp := by
      calc (∫ p, (Rp p) ^ 2 ∂μp) ≤ ∫ p, K₂ * M v p ∂μp :=
            integral_mono hRp2_int (hMv.const_mul K₂) fun p ↦ by
              rw [hRp2_eq p]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hkw_bd2 p)
                (sq_nonneg (A (elasticPostVel v p.1 p.2))))
                (sq_nonneg (B (elasticPostVelStar v p.1 p.2)))).trans_eq
                (by dsimp only [M, K₂]; ring)
        _ = K₂ * ∫ p, M v p ∂μp := integral_const_mul _ _
    have hsq_le : (∫ p, velGainIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp) ^ 2 ≤
        (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := by
      have hrhs :
          (Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp)) ^ 2 =
          (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc (∫ p, velGainIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp) ^ 2
          = |∫ p, velGainIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ^ 2 :=
              (sq_abs _).symm
        _ ≤ (Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound_prod 2
        _ = (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := hrhs
    exact hsq_le.trans (mul_le_mul hLp_le hRp_le (integral_nonneg fun _ ↦ sq_nonneg _) hK₁)
  have hM_assoc := integrable_triple_assoc (M := M) hM_triple.1
  obtain ⟨hAem, hInt, hBd⟩ := sq_integral_l2_of_triple_majorant hK₁ hK₂ hF_aem (M := M)
    hM_triple.1 hM_triple.2 (.of_forall fun v hMv ↦ (h_ae_int v hMv).2)
  refine ⟨hAem, hInt, hBd.trans_eq ?_,
    (hM_assoc.prod_right_ae).mono fun v hMv ↦ (h_ae_int v hMv).1⟩
  have h2g : R ^ γ * R ^ γ = R ^ (2 * γ) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  dsimp only [K, K₁, K₂, Iq, C₀]
  calc R ^ γ * max C₁ 0 * gradCutoffConst d b * (∫ w, qM d w) * (R ^ γ * max C₁ 0) *
        (gradCutoffConst d b * (∫ v, (A v) ^ 2) * (∫ vStar, (B vStar) ^ 2))
      = ((gradCutoffConst d b) ^ 2 * ∫ w, qM d w) * (R ^ γ * R ^ γ) * (max C₁ 0) ^ 2 *
          (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by ring
    _ = _ := by rw [h2g]

private lemma velLoss_thetaR_l2_measurable {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {R : ℝ} (hR : 0 < R)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁_m : Measurable f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_m : Measurable A) (hB_m : Measurable B)
    (hA_l2 : Integrable (fun v ↦ (A v) ^ 2) volume)
    (hB_l2 : Integrable (fun v ↦ (B v) ^ 2) volume) :
    let K := (gradCutoffConst d b) ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), qM d w
    AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) volume ∧
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) volume ∧
    (∫ v : EuclideanSpace ℝ (Fin d),
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2) ≤
      K * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
        (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) ∧
    (∀ᵐ v ∂volume, Integrable (velLossIntegrand d γ b (thetaR γ R) f₁ A B v)
      (volume.prod (sphereSurfaceMeasure d))) := by
  intro K
  let C₀ := max C₁ 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hRγ : 0 ≤ R ^ γ := Real.rpow_nonneg hR.le γ
  let Iq : ℝ := ∫ w : EuclideanSpace ℝ (Fin d), qM d w
  have hIq_nn : 0 ≤ Iq := integral_nonneg fun w ↦ (qM_pos w).le
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  let M : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun v p ↦
    symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
      (A v) ^ 2 * (B p.1) ^ 2
  have hM_triple := integral_triple_symCutoff_mul hd hb
    (hA_m.pow_const 2) (hB_m.pow_const 2)
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hA_l2 hB_l2
  have hF_aem : AEStronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        velLossIntegrand d γ b (thetaR γ R) f₁ A B q.1.1 (q.1.2, q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) := by
    have hsub : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
      (continuous_fst.comp continuous_fst |>.sub (continuous_snd.comp continuous_fst)).measurable
    have hm_ker : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          thetaR γ R (q.1.1 - q.1.2) * f₁ q.1.2) :=
      ((((continuous_norm.measurable.pow_const γ).comp hsub).mul
        (measurable_symCutoff_triple' b)).mul ((measurable_thetaR γ R).comp hsub)).mul
        (hf₁_m.comp (measurable_snd.comp measurable_fst))
    have hm_A : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ A q.1.1) :=
      hA_m.comp (measurable_fst.comp measurable_fst)
    have hm_B : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ B q.1.2) :=
      hB_m.comp (measurable_snd.comp measurable_fst)
    exact (((hm_ker.mul hm_A).mul hm_B).aestronglyMeasurable).congr
      (.of_forall fun q ↦ by simp only [Pi.mul_apply, velLossIntegrand_def])
  let K₁ : ℝ := R ^ γ * C₀ * gradCutoffConst d b * Iq
  let K₂ : ℝ := R ^ γ * C₀
  have hK₁ : 0 ≤ K₁ := mul_nonneg (mul_nonneg (mul_nonneg hRγ hC₀) hcb_nn) hIq_nn
  have hK₂ : 0 ≤ K₂ := mul_nonneg hRγ hC₀
  have h_ae_int : ∀ v, Integrable (M v) (volume.prod (sphereSurfaceMeasure d)) →
      Integrable (velLossIntegrand d γ b (thetaR γ R) f₁ A B v)
        (volume.prod (sphereSurfaceMeasure d)) ∧
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b (thetaR γ R) f₁ A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 ≤
        K₁ * (K₂ * ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          M v p ∂(volume.prod (sphereSurfaceMeasure d))) := fun v hMv ↦ by
    let μp : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      volume.prod (sphereSurfaceMeasure d)
    let kw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        (‖v - p.1‖ ^ γ * thetaR γ R (v - p.1) * |f₁ p.1|)
    obtain ⟨hkw_nn, hkw_m, hkw_bd2, hLp2_int, hLp_le⟩ :=
      fixed_kw_bounds hd hγ₀ hR hb hf₁_m hf₁_bd v
    let Lp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
      fun p ↦ Real.sqrt (kw p)
    let Rp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
      Real.sqrt (kw p) * |A v| * |B p.1|
    have hRp_m : AEStronglyMeasurable Rp μp := by
      have hmB : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          |B p.1|) := (continuous_abs.measurable.comp hB_m).comp measurable_fst
      exact (((Real.continuous_sqrt.measurable.comp hkw_m).mul measurable_const).mul
        hmB).aestronglyMeasurable
    have hRp2_eq : ∀ p, (Rp p) ^ 2 = kw p * (A v) ^ 2 * (B p.1) ^ 2 := fun p ↦ by
      dsimp only [Rp]; rw [mul_pow, mul_pow, Real.sq_sqrt (hkw_nn p), sq_abs, sq_abs]
    have hRp2_int : Integrable (fun p ↦ (Rp p) ^ 2) μp := by
      refine (hMv.const_mul K₂).mono' (hRp_m.pow 2) (.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), hRp2_eq p]
      have h1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hkw_bd2 p) (sq_nonneg (A v))) (sq_nonneg (B p.1))
      exact h1.trans_eq (by dsimp only [M, K₂]; ring)
    have hLp_m : AEStronglyMeasurable Lp μp :=
      (Real.continuous_sqrt.measurable.comp hkw_m).aestronglyMeasurable
    have hLR_int : Integrable (fun p ↦ Lp p * Rp p) μp :=
      integrable_mul_of_sq_integrable hLp_m hRp_m hLp2_int hRp2_int
    have hLR_eq : ∀ p, Lp p * Rp p = |velLossIntegrand d γ b (thetaR γ R) f₁ A B v p| :=
      fun p ↦ by
        have hmul : Lp p * Rp p =
            (Real.sqrt (kw p) * Real.sqrt (kw p)) * |A v| * |B p.1| := by
          dsimp only [Lp, Rp]; ring
        rw [hmul, Real.mul_self_sqrt (hkw_nn p)]
        dsimp only [kw]
        rw [velLossIntegrand_def,
          abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
          abs_of_nonneg (symCutoffProfile_nonneg b _),
          abs_of_nonneg (thetaR_nonneg _ _ _)]
        ring
    have hF_m : AEStronglyMeasurable (velLossIntegrand d γ b (thetaR γ R) f₁ A B v) μp := by
      have hsub : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          v - p.1) := (continuous_const.sub continuous_fst).measurable
      have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
            thetaR γ R (v - p.1) * f₁ p.1) :=
        ((((continuous_norm.measurable.comp hsub).pow_const γ).mul
          (measurable_symCutoff_fixed b v)).mul ((measurable_thetaR γ R).comp hsub)).mul
          (hf₁_m.comp measurable_fst)
      have hmB : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          B p.1) := hB_m.comp measurable_fst
      exact ((hm1.mul measurable_const).mul hmB).aestronglyMeasurable
    have hF_int : Integrable (velLossIntegrand d γ b (thetaR γ R) f₁ A B v) μp := by
      refine hLR_int.mono' hF_m (.of_forall fun p ↦ ?_)
      rw [Real.norm_eq_abs, hLR_eq p]
    refine ⟨hF_int, ?_⟩
    have hcs := abs_integral_mul_le_sqrt hLp2_int hRp2_int hLR_int
    have habs_int : |∫ p, velLossIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ≤
        ∫ p, Lp p * Rp p ∂μp := by
      refine (abs_integral_le_integral_abs).trans_eq ?_
      exact integral_congr_ae (.of_forall fun p ↦ (hLR_eq p).symm)
    have hbound_prod : |∫ p, velLossIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ≤
        Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp) :=
      habs_int.trans ((le_abs_self _).trans hcs)
    have hRp_le : (∫ p, (Rp p) ^ 2 ∂μp) ≤ K₂ * ∫ p, M v p ∂μp := by
      calc (∫ p, (Rp p) ^ 2 ∂μp) ≤ ∫ p, K₂ * M v p ∂μp :=
            integral_mono hRp2_int (hMv.const_mul K₂) fun p ↦ by
              rw [hRp2_eq p]
              exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hkw_bd2 p)
                (sq_nonneg _)) (sq_nonneg _)).trans_eq (by dsimp only [M, K₂]; ring)
        _ = K₂ * ∫ p, M v p ∂μp := integral_const_mul _ _
    have hsq_le : (∫ p, velLossIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp) ^ 2 ≤
        (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := by
      have hrhs :
          (Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp)) ^ 2 =
          (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := by
        rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
          Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
      calc (∫ p, velLossIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp) ^ 2
          = |∫ p, velLossIntegrand d γ b (thetaR γ R) f₁ A B v p ∂μp| ^ 2 :=
              (sq_abs _).symm
        _ ≤ (Real.sqrt (∫ p, (Lp p) ^ 2 ∂μp) * Real.sqrt (∫ p, (Rp p) ^ 2 ∂μp)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbound_prod 2
        _ = (∫ p, (Lp p) ^ 2 ∂μp) * (∫ p, (Rp p) ^ 2 ∂μp) := hrhs
    exact hsq_le.trans (mul_le_mul hLp_le hRp_le (integral_nonneg fun _ ↦ sq_nonneg _) hK₁)
  have hM_assoc := integrable_triple_assoc (M := M) hM_triple.1
  obtain ⟨hAem, hInt, hBd⟩ := sq_integral_l2_of_triple_majorant hK₁ hK₂ hF_aem (M := M)
    hM_triple.1 hM_triple.2 (.of_forall fun v hMv ↦ (h_ae_int v hMv).2)
  refine ⟨hAem, hInt, hBd.trans_eq ?_,
    (hM_assoc.prod_right_ae).mono fun v hMv ↦ (h_ae_int v hMv).1⟩
  have h2g : R ^ γ * R ^ γ = R ^ (2 * γ) := by
    rw [← Real.rpow_add hR]; congr 1; ring
  dsimp only [K, K₁, K₂, Iq, C₀]
  calc R ^ γ * max C₁ 0 * gradCutoffConst d b * (∫ w, qM d w) * (R ^ γ * max C₁ 0) *
        (gradCutoffConst d b * (∫ v, (A v) ^ 2) * (∫ vStar, (B vStar) ^ 2))
      = ((gradCutoffConst d b) ^ 2 * ∫ w, qM d w) * (R ^ γ * R ^ γ) * (max C₁ 0) ^ 2 *
          (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by ring
    _ = _ := by rw [h2g]

lemma exists_vel_gain_thetaR_l2_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          (x : UnitAddTorus (Fin d)),
          Measurable (A x) → Measurable (B x) →
          Integrable (fun v ↦ (A x v) ^ 2) volume →
          Integrable (fun v ↦ (B x v) ^ 2) volume →
          Integrable (fun v ↦
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) volume ∧
          (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) ≤
            K * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
              (∫ v, (A x v) ^ 2) * (∫ v, (B x v) ^ 2) := by
  let K : ℝ := (gradCutoffConst d b) ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), qM d w
  have hK_nn : 0 ≤ K :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun w ↦ (qM_pos w).le)
  refine ⟨K, hK_nn, fun {R} hR {f₁} hf₁_m {C₁} hf₁_bd {A B} x hAm hBm hAl2 hBl2 ↦ ?_⟩
  obtain ⟨_, hInt, hBd, _⟩ :=
    velGain_thetaR_l2_measurable hd hγ₀ hR hb hf₁_m hf₁_bd hAm hBm hAl2 hBl2
  have heq : (fun v ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (gainShiftA d) (gainShiftB d) f₁ A B x v) ^ 2) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b (thetaR γ R) f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_gain_eq_velGain x v]
  rw [heq]
  exact ⟨hInt, hBd⟩

lemma exists_vel_loss_thetaR_l2_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          (x : UnitAddTorus (Fin d)),
          Measurable (A x) → Measurable (B x) →
          Integrable (fun v ↦ (A x v) ^ 2) volume →
          Integrable (fun v ↦ (B x v) ^ 2) volume →
          Integrable (fun v ↦
            (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) volume ∧
          (∫ v, (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
              (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) ≤
            K * R ^ (2 * γ) * (max C₁ 0) ^ 2 *
              (∫ v, (A x v) ^ 2) * (∫ v, (B x v) ^ 2) := by
  let K : ℝ := (gradCutoffConst d b) ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), qM d w
  have hK_nn : 0 ≤ K :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun w ↦ (qM_pos w).le)
  refine ⟨K, hK_nn, fun {R} hR {f₁} hf₁_m {C₁} hf₁_bd {A B} x hAm hBm hAl2 hBl2 ↦ ?_⟩
  obtain ⟨_, hInt, hBd, _⟩ :=
    velLoss_thetaR_l2_measurable hd hγ₀ hR hb hf₁_m hf₁_bd hAm hBm hAl2 hBl2
  have heq : (fun v ↦ (guoGammaPhaseShiftOp d γ (symCutoffProfile b) (thetaR γ R)
      (lossShiftA d) (lossShiftB d) f₁ A B x v) ^ 2) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b (thetaR γ R) f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d))) ^ 2 :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_loss_eq_velLoss x v]
  rw [heq]
  exact ⟨hInt, hBd⟩

private lemma vel_guoGammaRaw_thetaR_l2_aem {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {A B : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable A → Measurable B →
          Integrable (fun v ↦ (A v) ^ 2) volume →
          Integrable (fun v ↦ (B v) ^ 2) volume →
          AEStronglyMeasurable (guoGammaRawWith d γ b (thetaR γ R) A B) volume ∧
          Integrable (fun v ↦ (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2) volume ∧
          (∫ v, (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2) ≤
            K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by
  have hf1_qm := hasQMDecay_sqrt_standardMaxwellian d
  have hf1_m : Measurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
    hf1_qm.1.continuous.measurable
  obtain ⟨C₁, _, hf1_bd0⟩ := hf1_qm.2 0
  have hf1_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ C₁ * qM d w :=
    fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hf1_bd0 w
  let K₀ : ℝ := (gradCutoffConst d b) ^ 2 * ∫ w : EuclideanSpace ℝ (Fin d), qM d w
  let K : ℝ := 4 * K₀ * (max C₁ 0) ^ 2
  have hK₀_nn : 0 ≤ K₀ := mul_nonneg (sq_nonneg _) (integral_nonneg fun w ↦ (qM_pos w).le)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) hK₀_nn) (sq_nonneg _)
  refine ⟨K, hK_nn, fun {R} hR {A B} hAm hBm hAl2 hBl2 ↦ ?_⟩
  obtain ⟨hAem1, hInt1, hBd1, hae1⟩ :=
    velGain_thetaR_l2_measurable hd hγ₀ hR hb hf1_m hf1_bd hAm hBm hAl2 hBl2
  obtain ⟨hAem2, hInt2, hBd2, hae2⟩ :=
    velLoss_thetaR_l2_measurable hd hγ₀ hR hb hf1_m hf1_bd hAm hBm hAl2 hBl2
  let fG : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      velGainIntegrand d γ b (thetaR γ R) (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
      ∂(volume.prod (sphereSurfaceMeasure d))
  let fL : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      velLossIntegrand d γ b (thetaR γ R) (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
      ∂(volume.prod (sphereSurfaceMeasure d))
  have hae_raw : guoGammaRawWith d γ b (thetaR γ R) A B =ᵐ[volume] fun v ↦ fG v - fL v := by
    filter_upwards [hae1, hae2] with v hv1 hv2
    rw [guoGammaRawWith_def]
    have hsub_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        velGainIntegrand d γ b (thetaR γ R)
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p -
        velLossIntegrand d γ b (thetaR γ R)
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p)
        (volume.prod (sphereSurfaceMeasure d)) := hv1.sub hv2
    change _ = fG v - fL v
    dsimp only [fG, fL]
    conv_rhs => rw [← integral_sub hv1 hv2, integral_prod _ hsub_i]
    congr 1; ext vStar; congr 1; ext uω
    simp only [velGainIntegrand_def, velLossIntegrand_def, gradCutoffKernel_apply]
    ring
  have hae_eq : (fun v ↦ (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2) =ᵐ[volume]
      fun v ↦ (fG v - fL v) ^ 2 := hae_raw.mono fun v hv ↦ by simp only [hv]
  have hraw_aem : AEStronglyMeasurable (guoGammaRawWith d γ b (thetaR γ R) A B) volume :=
    (hAem1.sub hAem2).congr hae_raw.symm
  have hsq_aem : AEStronglyMeasurable (fun v ↦ (fG v - fL v) ^ 2) volume :=
    (hAem1.sub hAem2).pow 2
  have hMaj : Integrable (fun v ↦ 2 * ((fG v) ^ 2 + (fL v) ^ 2)) volume :=
    (hInt1.add hInt2).const_mul 2
  have hle : ∀ v, (fG v - fL v) ^ 2 ≤ 2 * ((fG v) ^ 2 + (fL v) ^ 2) := fun v ↦ by
    nlinarith [sq_nonneg (fG v + fL v)]
  have hdiff_int : Integrable (fun v ↦ (fG v - fL v) ^ 2) volume :=
    hMaj.mono' hsq_aem (.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle v)
  refine ⟨hraw_aem, hdiff_int.congr hae_eq.symm, ?_⟩
  calc (∫ v, (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2)
      = ∫ v, (fG v - fL v) ^ 2 := integral_congr_ae hae_eq
    _ ≤ ∫ v, 2 * ((fG v) ^ 2 + (fL v) ^ 2) := integral_mono hdiff_int hMaj hle
    _ = 2 * ((∫ v, (fG v) ^ 2) + (∫ v, (fL v) ^ 2)) := by
        rw [integral_const_mul, integral_add hInt1 hInt2]
    _ ≤ 2 * (K₀ * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) +
          K₀ * R ^ (2 * γ) * (max C₁ 0) ^ 2 * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2)) := by
        gcongr
    _ = K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by
        dsimp only [K]; ring

lemma exists_vel_guoGammaRaw_thetaR_l2_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {A B : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable A → Measurable B →
          Integrable (fun v ↦ (A v) ^ 2) volume →
          Integrable (fun v ↦ (B v) ^ 2) volume →
          Integrable (fun v ↦ (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2) volume ∧
          (∫ v, (guoGammaRawWith d γ b (thetaR γ R) A B v) ^ 2) ≤
            K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by
  obtain ⟨K, hK_nn, hbd⟩ := vel_guoGammaRaw_thetaR_l2_aem hd hγ₀ hb
  refine ⟨K, hK_nn, fun {R} hR {A B} hAm hBm hAl2 hBl2 ↦ ?_⟩
  obtain ⟨_, hInt, hBd⟩ := hbd hR hAm hBm hAl2 hBl2
  exact ⟨hInt, hBd⟩

lemma exists_vel_guoGamma_thetaR_l2_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {R : ℝ}, 0 < R →
        ∀ {A B : EuclideanSpace ℝ (Fin d) → ℝ},
          Measurable A → Measurable B →
          Integrable (fun v ↦ (A v) ^ 2) volume →
          Integrable (fun v ↦ (B v) ^ 2) volume →
          Integrable (fun v ↦ (guoGammaWith d γ b (thetaR γ R) A B v) ^ 2) volume ∧
          (∫ v, (guoGammaWith d γ b (thetaR γ R) A B v) ^ 2) ≤
            K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by
  obtain ⟨K, hK_nn, hbd⟩ := vel_guoGammaRaw_thetaR_l2_aem hd hγ₀ hb
  refine ⟨K, hK_nn, fun {R} hR {A B} hAm hBm hAl2 hBl2 ↦ ?_⟩
  obtain ⟨hAem1, hInt1, hBd1⟩ := hbd hR hAm hBm hAl2 hBl2
  obtain ⟨hAem2, hInt2, hBd2⟩ := hbd hR hBm hAm hBl2 hAl2
  let R1 := guoGammaRawWith d γ b (thetaR γ R) A B
  let R2 := guoGammaRawWith d γ b (thetaR γ R) B A
  have heq : (fun v ↦ (guoGammaWith d γ b (thetaR γ R) A B v) ^ 2) =
      fun v ↦ ((1 / 2 : ℝ) * (R1 v + R2 v)) ^ 2 := by
    ext v; simp only [guoGammaWith_def, R1, R2]; ring
  have hsq_aem : AEStronglyMeasurable (fun v ↦ ((1 / 2 : ℝ) * (R1 v + R2 v)) ^ 2) volume :=
    ((hAem1.add hAem2).const_mul (1 / 2 : ℝ)).pow 2
  have hMaj : Integrable (fun v ↦ (1 / 2 : ℝ) * ((R1 v) ^ 2 + (R2 v) ^ 2)) volume :=
    (hInt1.add hInt2).const_mul (1 / 2 : ℝ)
  have hle : ∀ v, ((1 / 2 : ℝ) * (R1 v + R2 v)) ^ 2 ≤
      (1 / 2 : ℝ) * ((R1 v) ^ 2 + (R2 v) ^ 2) := fun v ↦ by
    nlinarith [sq_nonneg (R1 v - R2 v)]
  have hGam_int : Integrable (fun v ↦ ((1 / 2 : ℝ) * (R1 v + R2 v)) ^ 2) volume :=
    hMaj.mono' hsq_aem (.of_forall fun v ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle v)
  rw [heq]
  refine ⟨hGam_int, ?_⟩
  calc (∫ v, ((1 / 2 : ℝ) * (R1 v + R2 v)) ^ 2)
      ≤ ∫ v, (1 / 2 : ℝ) * ((R1 v) ^ 2 + (R2 v) ^ 2) := integral_mono hGam_int hMaj hle
    _ = (1 / 2 : ℝ) * ((∫ v, (R1 v) ^ 2) + (∫ v, (R2 v) ^ 2)) := by
        rw [integral_const_mul, integral_add hInt1 hInt2]
    _ ≤ (1 / 2 : ℝ) * (K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) +
          K * R ^ (2 * γ) * (∫ v, (B v) ^ 2) * (∫ v, (A v) ^ 2)) := by
        gcongr
    _ = K * R ^ (2 * γ) * (∫ v, (A v) ^ 2) * (∫ v, (B v) ^ 2) := by ring

end VelREstimates

end MeasureTheory
