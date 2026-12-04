module

public import PaperLib.Analysis.NonlinearKineticDecoupling.GuoNonlinEst

/-!
# Velocity-Space Bilinear Estimates for Regularized Boltzmann Collision Operators

1. Cauchy–Schwarz integrability helpers and $L^2_\nu$-membership of `qM d`.
2. Factored triple-integral Cauchy–Schwarz bounds (`triple_symCutoff_elastic_cs`,
   `triple_symCutoff_direct_cs`) and resulting velocity-space weighted $L^2_\nu$ bilinear bounds
   for gain, loss, `guoGammaRawWith`, `guoGammaWith`, `guoGamma`, and `guoGammaPhaseShiftOp`.
3. Unweighted $L^2_v$ bilinear bounds (`O(R^γ)`) for `thetaR γ R` kernels.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace Topology

namespace MeasureTheory

section VelEstHelpers

lemma integrable_mul_of_sq_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_m : AEStronglyMeasurable f μ) (hg_m : AEStronglyMeasurable g μ)
    (hf : Integrable (fun x ↦ (f x) ^ 2) μ) (hg : Integrable (fun x ↦ (g x) ^ 2) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine (hf.add hg).mono' (hf_m.mul hg_m) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f x| - |g x|), abs_mul (f x) (g x), sq_abs (f x), sq_abs (g x)]

lemma abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable (fun x ↦ (f x) ^ 2) μ)
    (hg : Integrable (fun x ↦ (g x) ^ 2) μ) (hfg : Integrable (fun x ↦ f x * g x) μ) :
    |∫ x, f x * g x ∂μ| ≤
      Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ) := by
  have hcs := integral_sq_mul_le hf hg hfg
  have h1 : 0 ≤ ∫ x, (f x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x, (g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hr : (Real.sqrt (∫ x, (f x) ^ 2 ∂μ) * Real.sqrt (∫ x, (g x) ^ 2 ∂μ)) ^ 2 =
      (∫ x, (f x) ^ 2 ∂μ) * (∫ x, (g x) ^ 2 ∂μ) := by
    rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt h2]
  rw [← hr] at hcs
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

lemma guoNuMem_qM {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    guoNuMem d γ b (qM d) := by
  obtain ⟨ν₀, ν₁, hν₀, hν₀₁, hbd⟩ :=
    exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hν₁ : 0 ≤ ν₁ := (hν₀.trans_le hν₀₁).le
  have hm : AEStronglyMeasurable (qM d) volume := (contDiff_qM d).continuous.aestronglyMeasurable
  refine ⟨hm, ?_⟩
  have hbase : Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦
      ν₁ * ((1 + ‖v‖) ^ 1 * qM d v)) volume :=
    (integrable_poly_mul_qM d 1).const_mul ν₁
  have hm2 : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) ↦
      guoCollisionFreq d γ b v * (qM d v) ^ 2) volume :=
    ((contDiff_guoCollisionFreq hγ₀ hγ₁ b).continuous.aestronglyMeasurable).mul
      ((contDiff_qM d).continuous.aestronglyMeasurable.pow 2)
  refine hbase.mono' hm2 (.of_forall fun v ↦ ?_)
  have hnu_nn : 0 ≤ guoCollisionFreq d γ b v :=
    le_trans (mul_nonneg hν₀.le (Real.rpow_nonneg (by positivity) γ)) (hbd v).1
  rw [Real.norm_of_nonneg (mul_nonneg hnu_nn (sq_nonneg _))]
  have h1 : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
  have h2 : (qM d v) ^ 2 ≤ qM d v := by
    nlinarith [qM_pos v, qM_le_one v]
  calc guoCollisionFreq d γ b v * (qM d v) ^ 2
      ≤ (ν₁ * (1 + ‖v‖) ^ γ) * qM d v :=
        mul_le_mul (hbd v).2 h2 (sq_nonneg _) (mul_nonneg hν₁ (by positivity))
    _ ≤ (ν₁ * (1 + ‖v‖) ^ (1 : ℝ)) * qM d v := by
        gcongr
        exact (qM_pos v).le
    _ = ν₁ * ((1 + ‖v‖) ^ 1 * qM d v) := by rw [Real.rpow_one, pow_one]; ring

lemma integrable_rpow_norm_mul_qM {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) volume := by
  have hbase := integrable_poly_mul_qM d 1
  have hm : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) volume :=
    ((continuous_norm.measurable.pow_const γ).aestronglyMeasurable).mul
      (contDiff_qM d).continuous.aestronglyMeasurable
  refine hbase.mono' hm (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (qM_pos v).le)]
  have h1 : ‖v‖ ^ γ ≤ (1 + ‖v‖) ^ γ :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith) hγ₀
  have h2 : (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
  calc ‖v‖ ^ γ * qM d v ≤ (1 + ‖v‖) ^ (1 : ℝ) * qM d v :=
        mul_le_mul_of_nonneg_right (h1.trans h2) (qM_pos v).le
    _ = (1 + ‖v‖) ^ 1 * qM d v := by rw [Real.rpow_one, pow_one]

lemma integrable_sq_qM (d : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ (qM d v) ^ 2) volume := by
  refine (integrable_poly_mul_qM d 0).mono'
    ((contDiff_qM d).continuous.aestronglyMeasurable.pow 2) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul]
  nlinarith [qM_pos v, qM_le_one v]

lemma integrable_rpow_norm_mul_sq_qM {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * (qM d v) ^ 2) volume := by
  refine (integrable_rpow_norm_mul_qM hγ₀ hγ₁).mono'
    (((continuous_norm.measurable.pow_const γ).aestronglyMeasurable).mul
      ((contDiff_qM d).continuous.aestronglyMeasurable.pow 2)) (.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _))]
  have h2 : (qM d v) ^ 2 ≤ qM d v := by nlinarith [qM_pos v, qM_le_one v]
  exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (norm_nonneg _) _)

end VelEstHelpers

section TripleCSBilinear

/-- Velocity-space gain integrand at fixed `v` for weight `θ`, Maxwellian factor `f₁`, and
arguments `A, B`. -/
noncomputable def velGainIntegrand (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ f₁ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
    θ (v - p.1) * f₁ p.1 * A (elasticPostVel v p.1 p.2) * B (elasticPostVelStar v p.1 p.2)

/-- Velocity-space loss integrand at fixed `v` for weight `θ`, Maxwellian factor `f₁`, and
arguments `A, B`. -/
noncomputable def velLossIntegrand (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ f₁ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
    θ (v - p.1) * f₁ p.1 * A v * B p.1

@[simp]
lemma velGainIntegrand_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ f₁ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    velGainIntegrand d γ b θ f₁ A B v p =
      ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        θ (v - p.1) * f₁ p.1 * A (elasticPostVel v p.1 p.2) *
        B (elasticPostVelStar v p.1 p.2) := rfl

@[simp]
lemma velLossIntegrand_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (θ f₁ A B : EuclideanSpace ℝ (Fin d) → ℝ)
    (v : EuclideanSpace ℝ (Fin d))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    velLossIntegrand d γ b θ f₁ A B v p =
      ‖v - p.1‖ ^ γ * symCutoffProfile b (inner ℝ (v - p.1) p.2 / ‖v - p.1‖) *
        θ (v - p.1) * f₁ p.1 * A v * B p.1 := rfl

private lemma measurable_symCutoff_triple {d : ℕ} (b : ℝ → ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) :=
  (measurable_symCutoffProfile b).comp (continuous_inner.measurable.comp
    ((continuous_fst.comp continuous_fst |>.sub
      (continuous_snd.comp continuous_fst)).measurable.prodMk measurable_snd) |>.div
    (continuous_norm.comp (continuous_fst.comp continuous_fst |>.sub
      (continuous_snd.comp continuous_fst))).measurable)

private lemma ae_norm_eq_one_triple_vel {d : ℕ} :
    ∀ᵐ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d)), ‖q.2‖ = 1 :=
  Measure.quasiMeasurePreserving_snd.ae (ae_norm_eq_one_sphereSurfaceMeasure (d := d))

private lemma elasticPostVel_ae_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[volume] g) :
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      f (elasticPostVel q.1.1 q.1.2 q.2)) =ᵐ[
      (volume.prod volume).prod (sphereSurfaceMeasure d)]
    fun q ↦ g (elasticPostVel q.1.1 q.1.2 q.2) := by
  have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ f q.1.1) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ g q.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hfg)
  exact (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp h1

private lemma elasticPostVelStar_ae_eq {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : f =ᵐ[volume] g) :
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      f (elasticPostVelStar q.1.1 q.1.2 q.2)) =ᵐ[
      (volume.prod volume).prod (sphereSurfaceMeasure d)]
    fun q ↦ g (elasticPostVelStar q.1.1 q.1.2 q.2) := by
  have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ f q.1.2) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ g q.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hfg)
  exact (measurePreserving_elasticTripleMap d).quasiMeasurePreserving.ae_eq_comp h1

private lemma integral_triple_symCutoff_elastic_mul_ae {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_m : AEStronglyMeasurable g₁ volume) (hg₂_m : AEStronglyMeasurable g₂ volume)
    (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
          g₂ (elasticPostVelStar q.1.1 q.1.2 q.2))
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
        g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      gradCutoffConst d b * (∫ v, g₁ v) * (∫ vStar, g₂ vStar) := by
  let g₁₀ := fun v ↦ max 0 (hg₁_m.mk g₁ v)
  let g₂₀ := fun v ↦ max 0 (hg₂_m.mk g₂ v)
  have hg₁₀_m : Measurable g₁₀ :=
    measurable_const.max hg₁_m.stronglyMeasurable_mk.measurable
  have hg₂₀_m : Measurable g₂₀ :=
    measurable_const.max hg₂_m.stronglyMeasurable_mk.measurable
  have hg₁_ae : g₁ =ᵐ[volume] g₁₀ := hg₁_m.ae_eq_mk.mono fun v hv ↦ by
    dsimp only [g₁₀]; rw [← hv, max_eq_right (hg₁_nn v)]
  have hg₂_ae : g₂ =ᵐ[volume] g₂₀ := hg₂_m.ae_eq_mk.mono fun v hv ↦ by
    dsimp only [g₂₀]; rw [← hv, max_eq_right (hg₂_nn v)]
  have hg₁₀_int : Integrable g₁₀ volume := hg₁.congr hg₁_ae
  have hg₂₀_int : Integrable g₂₀ volume := hg₂.congr hg₂_ae
  obtain ⟨h0_int, h0_eq⟩ := integral_triple_symCutoff_elastic_mul hd hb hg₁₀_m hg₂₀_m
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) hg₁₀_int hg₂₀_int
  have htriple_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ (elasticPostVel q.1.1 q.1.2 q.2) *
        g₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁₀ (elasticPostVel q.1.1 q.1.2 q.2) *
        g₂₀ (elasticPostVelStar q.1.1 q.1.2 q.2) := by
    filter_upwards [elasticPostVel_ae_eq hg₁_ae, elasticPostVelStar_ae_eq hg₂_ae] with q h1 h2
    rw [h1, h2]
  refine ⟨h0_int.congr htriple_ae.symm, ?_⟩
  rw [integral_congr_ae htriple_ae, h0_eq, integral_congr_ae hg₁_ae, integral_congr_ae hg₂_ae]

private lemma integral_triple_symCutoff_mul_ae {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {g₁ g₂ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg₁_m : AEStronglyMeasurable g₁ volume) (hg₂_m : AEStronglyMeasurable g₂ volume)
    (hg₁_nn : ∀ v, 0 ≤ g₁ v) (hg₂_nn : ∀ v, 0 ≤ g₂ v)
    (hg₁ : Integrable g₁ volume) (hg₂ : Integrable g₂ volume) :
    Integrable
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          g₁ q.1.1 * g₂ q.1.2)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ q.1.1 * g₂ q.1.2
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) =
      gradCutoffConst d b * (∫ v, g₁ v) * (∫ vStar, g₂ vStar) := by
  let g₁₀ := fun v ↦ max 0 (hg₁_m.mk g₁ v)
  let g₂₀ := fun v ↦ max 0 (hg₂_m.mk g₂ v)
  have hg₁₀_m : Measurable g₁₀ :=
    measurable_const.max hg₁_m.stronglyMeasurable_mk.measurable
  have hg₂₀_m : Measurable g₂₀ :=
    measurable_const.max hg₂_m.stronglyMeasurable_mk.measurable
  have hg₁_ae : g₁ =ᵐ[volume] g₁₀ := hg₁_m.ae_eq_mk.mono fun v hv ↦ by
    dsimp only [g₁₀]; rw [← hv, max_eq_right (hg₁_nn v)]
  have hg₂_ae : g₂ =ᵐ[volume] g₂₀ := hg₂_m.ae_eq_mk.mono fun v hv ↦ by
    dsimp only [g₂₀]; rw [← hv, max_eq_right (hg₂_nn v)]
  have hg₁₀_int : Integrable g₁₀ volume := hg₁.congr hg₁_ae
  have hg₂₀_int : Integrable g₂₀ volume := hg₂.congr hg₂_ae
  obtain ⟨h0_int, h0_eq⟩ := integral_triple_symCutoff_mul hd hb hg₁₀_m hg₂₀_m
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _) hg₁₀_int hg₂₀_int
  have htriple_ae : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁ q.1.1 * g₂ q.1.2) =ᵐ[
        (volume.prod volume).prod (sphereSurfaceMeasure d)]
      fun q ↦ symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        g₁₀ q.1.1 * g₂₀ q.1.2 := by
    have h1 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ g₁ q.1.1) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)] fun q ↦ g₁₀ q.1.1 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae hg₁_ae)
    have h2 : (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ g₂ q.1.2) =ᵐ[
          (volume.prod volume).prod (sphereSurfaceMeasure d)] fun q ↦ g₂₀ q.1.2 :=
      Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae hg₂_ae)
    filter_upwards [h1, h2] with q ha hb'
    rw [ha, hb']
  refine ⟨h0_int.congr htriple_ae.symm, ?_⟩
  rw [integral_congr_ae htriple_ae, h0_eq, integral_congr_ae hg₁_ae, integral_congr_ae hg₂_ae]

private lemma triple_symCutoff_elastic_cs {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {P₁ P₂ Q₁ Q₂ A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP₁_m : Measurable P₁) (hP₂_m : Measurable P₂)
    (hQ₁_m : Measurable Q₁) (hQ₂_m : Measurable Q₂)
    (hP₁_nn : ∀ v, 0 ≤ P₁ v) (hP₂_nn : ∀ v, 0 ≤ P₂ v)
    (hQ₁_nn : ∀ v, 0 ≤ Q₁ v) (hQ₂_nn : ∀ v, 0 ≤ Q₂ v)
    (hA_m : AEStronglyMeasurable A volume) (hB_m : AEStronglyMeasurable B volume)
    (hC_m : AEStronglyMeasurable C volume)
    (hPA : Integrable (fun v ↦ P₁ v * (A v) ^ 2) volume)
    (hPB : Integrable (fun v ↦ P₂ v * (B v) ^ 2) volume)
    (hQC : Integrable (fun v ↦ Q₁ v * (C v) ^ 2) volume)
    (hQ₂ : Integrable Q₂ volume) :
    let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
          |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
        (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
          |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
        (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
    Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      gradCutoffConst d b *
        Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
        Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
  intro F
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let Lf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
        |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
      (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
        |B (elasticPostVelStar q.1.1 q.1.2 q.2)|)
  let Rf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
  have hLf_sq : (fun q ↦ (Lf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (P₁ (elasticPostVel q.1.1 q.1.2 q.2) *
          (A (elasticPostVel q.1.1 q.1.2 q.2)) ^ 2) *
        (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2) *
          (B (elasticPostVelStar q.1.1 q.1.2 q.2)) ^ 2) := by
    ext q
    dsimp only [Lf]
    rw [mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hP₁_nn _), Real.sq_sqrt (hP₂_nn _), sq_abs, sq_abs]
  have hRf_sq : (fun q ↦ (Rf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Q₁ q.1.1 * (C q.1.1) ^ 2) * Q₂ q.1.2 := by
    ext q
    dsimp only [Rf]
    rw [mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hQ₁_nn _), Real.sq_sqrt (hQ₂_nn _), sq_abs]
    ring
  obtain ⟨hL_int, hL_eq⟩ := integral_triple_symCutoff_elastic_mul_ae hd hb
    (g₁ := fun v ↦ P₁ v * (A v) ^ 2) (g₂ := fun v ↦ P₂ v * (B v) ^ 2)
    (hP₁_m.aestronglyMeasurable.mul (hA_m.pow 2))
    (hP₂_m.aestronglyMeasurable.mul (hB_m.pow 2))
    (fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _))
    (fun v ↦ mul_nonneg (hP₂_nn v) (sq_nonneg _)) hPA hPB
  obtain ⟨hR_int, hR_eq⟩ := integral_triple_symCutoff_mul_ae hd hb
    (g₁ := fun v ↦ Q₁ v * (C v) ^ 2) (g₂ := Q₂)
    (hQ₁_m.aestronglyMeasurable.mul (hC_m.pow 2)) hQ₂_m.aestronglyMeasurable
    (fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)) hQ₂_nn hQC hQ₂
  have hLf2_int : Integrable (fun q ↦ (Lf q) ^ 2) μ := by rw [hLf_sq]; exact hL_int
  have hRf2_int : Integrable (fun q ↦ (Rf q) ^ 2) μ := by rw [hRf_sq]; exact hR_int
  have hLf_m : AEStronglyMeasurable Lf μ := by
    have hm_k := (Real.continuous_sqrt.measurable.comp
      (measurable_symCutoff_triple (d := d) b)).aestronglyMeasurable (μ := μ)
    have hm_A := aestronglyMeasurable_elasticPostVel_triple
      ((Real.continuous_sqrt.measurable.comp hP₁_m).aestronglyMeasurable.mul hA_m.norm)
    have hm_B := aestronglyMeasurable_elasticPostVelStar_triple
      ((Real.continuous_sqrt.measurable.comp hP₂_m).aestronglyMeasurable.mul hB_m.norm)
    exact (hm_k.mul hm_A).mul hm_B
  have hRf_m : AEStronglyMeasurable Rf μ := by
    have hm_k := (Real.continuous_sqrt.measurable.comp
      (measurable_symCutoff_triple (d := d) b)).aestronglyMeasurable (μ := μ)
    have hm_C : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (Q₁ q.1.1) * |C q.1.1|) μ :=
      (((Real.continuous_sqrt.measurable.comp hQ₁_m).aestronglyMeasurable.mul
        hC_m.norm).comp_fst).comp_fst
    have hm_Q2 : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (Q₂ q.1.2)) μ :=
      ((Real.continuous_sqrt.measurable.comp
        hQ₂_m).aestronglyMeasurable.comp_snd).comp_fst
    exact hm_k.mul (hm_C.mul hm_Q2)
  have hF_eq : F = fun q ↦ Lf q * Rf q := by
    ext q
    dsimp only [F, Lf, Rf]
    have hmul :
        Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
          Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) :=
      Real.mul_self_sqrt (symCutoffProfile_nonneg b _)
    calc symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          (Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
            |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
          (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
            |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
          (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
        = (Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
            Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) *
          ((Real.sqrt (P₁ (elasticPostVel q.1.1 q.1.2 q.2)) *
              |A (elasticPostVel q.1.1 q.1.2 q.2)|) *
            (Real.sqrt (P₂ (elasticPostVelStar q.1.1 q.1.2 q.2)) *
              |B (elasticPostVelStar q.1.1 q.1.2 q.2)|) *
            (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))) := by
          rw [hmul]; ring
      _ = Lf q * Rf q := by dsimp only [Lf, Rf]; ring
  have hF_int : Integrable F μ := by
    rw [hF_eq]
    exact integrable_mul_of_sq_integrable hLf_m hRf_m hLf2_int hRf2_int
  refine ⟨hF_int, ?_⟩
  have hcs := abs_integral_mul_le_sqrt hLf2_int hRf2_int (hF_eq ▸ hF_int)
  rw [← hF_eq] at hcs
  have hcs' : (∫ q, F q ∂μ) ≤
      Real.sqrt (∫ q, (Lf q) ^ 2 ∂μ) * Real.sqrt (∫ q, (Rf q) ^ 2 ∂μ) :=
    (le_abs_self _).trans hcs
  rw [hLf_sq, hL_eq, hRf_sq, hR_eq] at hcs'
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have h1_nn : 0 ≤ ∫ v, P₁ v * (A v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _)
  have h2_nn : 0 ≤ ∫ v, P₂ v * (B v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hP₂_nn v) (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ v, Q₁ v * (C v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)
  have h4_nn : 0 ≤ ∫ v, Q₂ v := integral_nonneg fun v ↦ hQ₂_nn v
  have hL_sqrt : Real.sqrt (gradCutoffConst d b * (∫ v, P₁ v * (A v) ^ 2) *
      (∫ v, P₂ v * (B v) ^ 2)) =
      Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hcb_nn h1_nn), Real.sqrt_mul hcb_nn]
  have hR_sqrt : Real.sqrt (gradCutoffConst d b * (∫ v, Q₁ v * (C v) ^ 2) * (∫ v, Q₂ v)) =
      Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
    rw [Real.sqrt_mul (mul_nonneg hcb_nn h3_nn), Real.sqrt_mul hcb_nn]
  rw [hL_sqrt, hR_sqrt] at hcs'
  refine hcs'.trans_eq ?_
  calc (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2)) *
        (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v))
      = (Real.sqrt (gradCutoffConst d b) * Real.sqrt (gradCutoffConst d b)) *
          Real.sqrt (∫ v, P₁ v * (A v) ^ 2) * Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
          Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) * Real.sqrt (∫ v, Q₂ v) := by ring
    _ = gradCutoffConst d b * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v) := by rw [Real.mul_self_sqrt hcb_nn]

private lemma triple_symCutoff_direct_cs {d : ℕ} (hd : 2 ≤ d)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {P₁ P₂ Q₁ Q₂ A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hP₁_m : Measurable P₁) (hP₂_m : Measurable P₂)
    (hQ₁_m : Measurable Q₁) (hQ₂_m : Measurable Q₂)
    (hP₁_nn : ∀ v, 0 ≤ P₁ v) (hP₂_nn : ∀ v, 0 ≤ P₂ v)
    (hQ₁_nn : ∀ v, 0 ≤ Q₁ v) (hQ₂_nn : ∀ v, 0 ≤ Q₂ v)
    (hA_m : AEStronglyMeasurable A volume) (hB_m : AEStronglyMeasurable B volume)
    (hC_m : AEStronglyMeasurable C volume)
    (hPA : Integrable (fun v ↦ P₁ v * (A v) ^ 2) volume)
    (hPB : Integrable (fun v ↦ P₂ v * (B v) ^ 2) volume)
    (hQC : Integrable (fun v ↦ Q₁ v * (C v) ^ 2) volume)
    (hQ₂ : Integrable Q₂ volume) :
    let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Real.sqrt (P₁ q.1.1) * |A q.1.1|) *
        (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
        (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
    Integrable F ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
    (∫ q, F q ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
      gradCutoffConst d b *
        Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
        Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
  intro F
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let Lf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (P₁ q.1.1) * |A q.1.1|) *
      (Real.sqrt (P₂ q.1.2) * |B q.1.2|)
  let Rf : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
      (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
  have hLf_sq : (fun q ↦ (Lf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (P₁ q.1.1 * (A q.1.1) ^ 2) * (P₂ q.1.2 * (B q.1.2) ^ 2) := by
    ext q; dsimp only [Lf]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hP₁_nn _), Real.sq_sqrt (hP₂_nn _), sq_abs, sq_abs]
  have hRf_sq : (fun q ↦ (Rf q) ^ 2) = fun q ↦
      symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
        (Q₁ q.1.1 * (C q.1.1) ^ 2) * Q₂ q.1.2 := by
    ext q; dsimp only [Rf]
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (symCutoffProfile_nonneg b _),
      Real.sq_sqrt (hQ₁_nn _), Real.sq_sqrt (hQ₂_nn _), sq_abs]
    ring
  obtain ⟨hL_int, hL_eq⟩ := integral_triple_symCutoff_mul_ae hd hb
    (g₁ := fun v ↦ P₁ v * (A v) ^ 2) (g₂ := fun v ↦ P₂ v * (B v) ^ 2)
    (hP₁_m.aestronglyMeasurable.mul (hA_m.pow 2))
    (hP₂_m.aestronglyMeasurable.mul (hB_m.pow 2))
    (fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _))
    (fun v ↦ mul_nonneg (hP₂_nn v) (sq_nonneg _)) hPA hPB
  obtain ⟨hR_int, hR_eq⟩ := integral_triple_symCutoff_mul_ae hd hb
    (g₁ := fun v ↦ Q₁ v * (C v) ^ 2) (g₂ := Q₂)
    (hQ₁_m.aestronglyMeasurable.mul (hC_m.pow 2)) hQ₂_m.aestronglyMeasurable
    (fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)) hQ₂_nn hQC hQ₂
  have hLf2_int : Integrable (fun q ↦ (Lf q) ^ 2) μ := by rw [hLf_sq]; exact hL_int
  have hRf2_int : Integrable (fun q ↦ (Rf q) ^ 2) μ := by rw [hRf_sq]; exact hR_int
  have hLf_m : AEStronglyMeasurable Lf μ := by
    have hm_k := (Real.continuous_sqrt.measurable.comp
      (measurable_symCutoff_triple (d := d) b)).aestronglyMeasurable (μ := μ)
    have hm_A : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (P₁ q.1.1) * |A q.1.1|) μ :=
      (((Real.continuous_sqrt.measurable.comp hP₁_m).aestronglyMeasurable.mul
        hA_m.norm).comp_fst).comp_fst
    have hm_B : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (P₂ q.1.2) * |B q.1.2|) μ :=
      (((Real.continuous_sqrt.measurable.comp hP₂_m).aestronglyMeasurable.mul
        hB_m.norm).comp_snd).comp_fst
    exact (hm_k.mul hm_A).mul hm_B
  have hRf_m : AEStronglyMeasurable Rf μ := by
    have hm_k := (Real.continuous_sqrt.measurable.comp
      (measurable_symCutoff_triple (d := d) b)).aestronglyMeasurable (μ := μ)
    have hm_C : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (Q₁ q.1.1) * |C q.1.1|) μ :=
      (((Real.continuous_sqrt.measurable.comp hQ₁_m).aestronglyMeasurable.mul
        hC_m.norm).comp_fst).comp_fst
    have hm_Q2 : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
        Real.sqrt (Q₂ q.1.2)) μ :=
      ((Real.continuous_sqrt.measurable.comp
        hQ₂_m).aestronglyMeasurable.comp_snd).comp_fst
    exact hm_k.mul (hm_C.mul hm_Q2)
  have hF_eq : F = fun q ↦ Lf q * Rf q := by
    ext q
    have hmul :
        Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
          Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) :=
      Real.mul_self_sqrt (symCutoffProfile_nonneg b _)
    calc symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          (Real.sqrt (P₁ q.1.1) * |A q.1.1|) *
          (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
          (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))
        = (Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)) *
            Real.sqrt (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖))) *
          ((Real.sqrt (P₁ q.1.1) * |A q.1.1|) * (Real.sqrt (P₂ q.1.2) * |B q.1.2|) *
            (Real.sqrt (Q₁ q.1.1) * |C q.1.1| * Real.sqrt (Q₂ q.1.2))) := by rw [hmul]; ring
      _ = Lf q * Rf q := by dsimp only [Lf, Rf]; ring
  have hF_int : Integrable F μ := by
    rw [hF_eq]
    exact integrable_mul_of_sq_integrable hLf_m hRf_m hLf2_int hRf2_int
  refine ⟨hF_int, ?_⟩
  have hcs := abs_integral_mul_le_sqrt hLf2_int hRf2_int (hF_eq ▸ hF_int)
  rw [← hF_eq] at hcs
  have hcs' : (∫ q, F q ∂μ) ≤
      Real.sqrt (∫ q, (Lf q) ^ 2 ∂μ) * Real.sqrt (∫ q, (Rf q) ^ 2 ∂μ) :=
    (le_abs_self _).trans hcs
  rw [hLf_sq, hL_eq, hRf_sq, hR_eq] at hcs'
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  have h1_nn : 0 ≤ ∫ v, P₁ v * (A v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hP₁_nn v) (sq_nonneg _)
  have h3_nn : 0 ≤ ∫ v, Q₁ v * (C v) ^ 2 :=
    integral_nonneg fun v ↦ mul_nonneg (hQ₁_nn v) (sq_nonneg _)
  have hL_sqrt : Real.sqrt (gradCutoffConst d b * (∫ v, P₁ v * (A v) ^ 2) *
      (∫ v, P₂ v * (B v) ^ 2)) =
      Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
        Real.sqrt (∫ v, P₂ v * (B v) ^ 2) := by
    rw [Real.sqrt_mul (mul_nonneg hcb_nn h1_nn), Real.sqrt_mul hcb_nn]
  have hR_sqrt : Real.sqrt (gradCutoffConst d b * (∫ v, Q₁ v * (C v) ^ 2) * (∫ v, Q₂ v)) =
      Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
        Real.sqrt (∫ v, Q₂ v) := by
    rw [Real.sqrt_mul (mul_nonneg hcb_nn h3_nn), Real.sqrt_mul hcb_nn]
  rw [hL_sqrt, hR_sqrt] at hcs'
  refine hcs'.trans_eq ?_
  calc (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2)) *
        (Real.sqrt (gradCutoffConst d b) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v))
      = (Real.sqrt (gradCutoffConst d b) * Real.sqrt (gradCutoffConst d b)) *
          Real.sqrt (∫ v, P₁ v * (A v) ^ 2) * Real.sqrt (∫ v, P₂ v * (B v) ^ 2) *
          Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) * Real.sqrt (∫ v, Q₂ v) := by ring
    _ = gradCutoffConst d b * Real.sqrt (∫ v, P₁ v * (A v) ^ 2) *
          Real.sqrt (∫ v, P₂ v * (B v) ^ 2) * Real.sqrt (∫ v, Q₁ v * (C v) ^ 2) *
          Real.sqrt (∫ v, Q₂ v) := by rw [Real.mul_self_sqrt hcb_nn]

end TripleCSBilinear

section VelocityBilinearBounds

private lemma vel_nu_cs_combine {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (_hγ₀ : 0 ≤ γ) (_hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    {A B C : EuclideanSpace ℝ (Fin d) → ℝ}
    (hAg_le : (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A)
    (hA0_le : (∫ v, (A v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b A)
    (hBg_le : (∫ v, ‖v‖ ^ γ * (B v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b B)
    (hB0_le : (∫ v, (B v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b B)
    (hCg_le : (∫ v, ‖v‖ ^ γ * (C v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b C)
    (hC0_le : (∫ v, (C v) ^ 2) ≤ ν₀⁻¹ * guoNuNormSq d γ b C)
    {T₁ T₂ T₃ T₄ : ℝ}
    (hT1 : T₁ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt (∫ v, qM d v))
    (hT2 : T₂ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) * Real.sqrt (∫ v, qM d v))
    (hT3 : T₃ ≤ gradCutoffConst d b * Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v))
    (hT4 : T₄ ≤ gradCutoffConst d b * Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) *
      Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) *
      Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) * Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v)) :
    T₁ + T₂ + T₃ + T₄ ≤
      (2 * gradCutoffConst d b * (ν₀⁻¹) ^ (3 / 2 : ℝ) *
        (Real.sqrt (∫ v, qM d v) + Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v))) *
      Real.sqrt (guoNuNormSq d γ b A) *
      Real.sqrt (guoNuNormSq d γ b B) *
      Real.sqrt (guoNuNormSq d γ b C) := by
  have hsqA : Real.sqrt (∫ v, ‖v‖ ^ γ * (A v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) := Real.sqrt_le_sqrt hAg_le
  have hsqA0 : Real.sqrt (∫ v, (1 : ℝ) * (A v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) := by
    simpa only [one_mul] using Real.sqrt_le_sqrt hA0_le
  have hsqB : Real.sqrt (∫ v, ‖v‖ ^ γ * (B v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) := Real.sqrt_le_sqrt hBg_le
  have hsqB0 : Real.sqrt (∫ v, (1 : ℝ) * (B v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) := by
    simpa only [one_mul] using Real.sqrt_le_sqrt hB0_le
  have hsqC : Real.sqrt (∫ v, ‖v‖ ^ γ * (C v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) := Real.sqrt_le_sqrt hCg_le
  have hsqC0 : Real.sqrt (∫ v, (1 : ℝ) * (C v) ^ 2) ≤
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) := by
    simpa only [one_mul] using Real.sqrt_le_sqrt hC0_le
  have hprod_nu : Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) *
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) *
      Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) =
      (ν₀⁻¹) ^ (3 / 2 : ℝ) * Real.sqrt (guoNuNormSq d γ b A) *
        Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) := by
    have hp : 0 ≤ ν₀⁻¹ := inv_nonneg.mpr hν₀.le
    have hnu_inv : Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹ =
        (ν₀⁻¹) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num),
        ← Real.rpow_add_of_nonneg hp (by norm_num) (by norm_num)]
      congr 1; norm_num
    rw [Real.sqrt_mul hp, Real.sqrt_mul hp, Real.sqrt_mul hp]
    calc (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b A)) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b B)) *
          (Real.sqrt ν₀⁻¹ * Real.sqrt (guoNuNormSq d γ b C))
        = (Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹ * Real.sqrt ν₀⁻¹) *
            Real.sqrt (guoNuNormSq d γ b A) *
            Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by ring
      _ = _ := by rw [hnu_inv]
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  let M_q := gradCutoffConst d b * (ν₀⁻¹) ^ (3 / 2 : ℝ) *
    Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (guoNuNormSq d γ b B) *
    Real.sqrt (guoNuNormSq d γ b C) * Real.sqrt (∫ v, qM d v)
  let M_qg := gradCutoffConst d b * (ν₀⁻¹) ^ (3 / 2 : ℝ) *
    Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (guoNuNormSq d γ b B) *
    Real.sqrt (guoNuNormSq d γ b C) * Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v)
  have h1' : T₁ ≤ M_q := hT1.trans (by
    calc _ ≤ gradCutoffConst d b * Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) * Real.sqrt (∫ v, qM d v) := by
          gcongr
      _ = M_q := by
          dsimp only [M_q]
          rw [mul_assoc (gradCutoffConst d b), mul_assoc (gradCutoffConst d b),
            hprod_nu]
          ring)
  have h2' : T₂ ≤ M_q := hT2.trans (by
    calc _ ≤ gradCutoffConst d b * Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) * Real.sqrt (∫ v, qM d v) := by
          gcongr
      _ = M_q := by
          dsimp only [M_q]
          rw [mul_assoc (gradCutoffConst d b), mul_assoc (gradCutoffConst d b),
            hprod_nu]
          ring)
  have h3' : T₃ ≤ M_qg := hT3.trans (by
    calc _ ≤ gradCutoffConst d b * Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v) := by
          gcongr
      _ = M_qg := by
          dsimp only [M_qg]
          rw [mul_assoc (gradCutoffConst d b), mul_assoc (gradCutoffConst d b),
            hprod_nu]
          ring)
  have h4' : T₄ ≤ M_qg := hT4.trans (by
    calc _ ≤ gradCutoffConst d b * Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b A) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b B) *
          Real.sqrt (ν₀⁻¹ * guoNuNormSq d γ b C) *
          Real.sqrt (∫ v, ‖v‖ ^ γ * qM d v) := by
          gcongr
      _ = M_qg := by
          dsimp only [M_qg]
          rw [mul_assoc (gradCutoffConst d b), mul_assoc (gradCutoffConst d b),
            hprod_nu]
          ring)
  calc T₁ + T₂ + T₃ + T₄ ≤ M_q + M_q + M_qg + M_qg :=
        add_le_add (add_le_add (add_le_add h1' h2') h3') h4'
    _ = _ := by dsimp only [M_q, M_qg]; ring

private lemma rpow_half_sq_eq {d : ℕ} {γ : ℝ} (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ ^ γ = Real.sqrt (‖z‖ ^ γ) * Real.sqrt (‖z‖ ^ γ) :=
  (Real.mul_self_sqrt (Real.rpow_nonneg (norm_nonneg z) γ)).symm

private lemma rpow_half_eq_sqrt {d : ℕ} {γ : ℝ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ (γ / 2) = Real.sqrt (‖u‖ ^ γ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _), mul_comm γ (1 / 2),
    one_div, div_eq_mul_inv, mul_comm]

private lemma integrable_abs_le_const_mul_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {G : α → ℝ} (hG : AEStronglyMeasurable G μ) {c : ℝ} {f₁ f₂ f₃ f₄ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (hle : ∀ᵐ x ∂μ, |G x| ≤ c * (f₁ x + f₂ x + f₃ x + f₄ x)) :
    Integrable G μ ∧
      (∫ x, |G x| ∂μ) ≤
        c * ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) +
          (∫ x, f₃ x ∂μ) + ∫ x, f₄ x ∂μ) := by
  have h12 : Integrable (fun x ↦ f₁ x + f₂ x) μ := h₁.add h₂
  have h123 : Integrable (fun x ↦ f₁ x + f₂ x + f₃ x) μ := h12.add h₃
  have hMaj : Integrable (fun x ↦ c * (f₁ x + f₂ x + f₃ x + f₄ x)) μ :=
    (h123.add h₄).const_mul c
  have hG_int : Integrable G μ :=
    hMaj.mono' hG (hle.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  refine ⟨hG_int, (integral_mono_ae hG_int.abs hMaj hle).trans_eq ?_⟩
  rw [integral_const_mul, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

lemma exists_velGain_triple_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
          guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
        Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦
          velGainIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1)
          ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
        (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d),
          |velGainIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
          K * max Mθ 0 * max C₁ 0 *
            Real.sqrt (guoNuNormSq d γ b A) *
            Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨ν₀, hν₀, hnu_int⟩ :=
    guoNuMem.integral_one_add_norm_rpow_mul_sq_le hd hγ₀ hγ₁ hb
  let Iq : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), qM d v
  let Iqg : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ γ * qM d v
  let K : ℝ := 2 * gradCutoffConst d b * (ν₀⁻¹) ^ (3 / 2 : ℝ) *
    (Real.sqrt Iq + Real.sqrt Iqg)
  have hK_nn : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gradCutoffConst_pos hd hb).le)
      (Real.rpow_nonneg (inv_nonneg.mpr hν₀.le) _))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨K, hK_nn,
    fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd {A B C} hA hB hC ↦ ?_⟩
  let M₀ := max Mθ 0
  let C₀ := max C₁ 0
  have hθ_bd' : ∀ w, |θ w| ≤ M₀ := fun w ↦ (hθ_bd w).trans (le_max_left _ _)
  have hf₁_bd' : ∀ w, |f₁ w| ≤ C₀ * qM d w := fun w ↦
    (hf₁_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qM_pos w).le)
  obtain ⟨_, _, hAg_int, hAg_le, hA0_int, hA0_le⟩ := hnu_int hA
  obtain ⟨_, _, hBg_int, hBg_le, hB0_int, hB0_le⟩ := hnu_int hB
  obtain ⟨_, _, hCg_int, hCg_le, hC0_int, hC0_le⟩ := hnu_int hC
  have hng_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ) :=
    continuous_norm.measurable.pow_const γ
  have hng_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ :=
    fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ
  have hqm_m : Measurable (qM d) := (contDiff_qM d).continuous.measurable
  have hqm_nn : ∀ v, 0 ≤ qM d v := fun v ↦ (qM_pos v).le
  have hngqm_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) :=
    hng_m.mul hqm_m
  have hngqm_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ * qM d v :=
    fun v ↦ mul_nonneg (hng_nn v) (hqm_nn v)
  have hq0_int : Integrable (qM d) volume :=
    (integrable_poly_mul_qM d 0).congr (.of_forall fun v ↦ by simp)
  have hqg_int : Integrable (fun v ↦ ‖v‖ ^ γ * qM d v) volume :=
    integrable_rpow_norm_mul_qM hγ₀ hγ₁
  have hA0_int' : Integrable (fun v ↦ (1 : ℝ) * (A v) ^ 2) volume := by simpa using hA0_int
  have hB0_int' : Integrable (fun v ↦ (1 : ℝ) * (B v) ^ 2) volume := by simpa using hB0_int
  have hC0_int' : Integrable (fun v ↦ (1 : ℝ) * (C v) ^ 2) volume := by simpa using hC0_int
  obtain ⟨hT1_int, hT1_le⟩ := triple_symCutoff_elastic_cs hd hb hng_m measurable_const
    hng_m hqm_m hng_nn (fun _ ↦ zero_le_one) hng_nn hqm_nn hA.1 hB.1 hC.1
    hAg_int hB0_int' hCg_int hq0_int
  obtain ⟨hT2_int, hT2_le⟩ := triple_symCutoff_elastic_cs hd hb measurable_const hng_m
    hng_m hqm_m (fun _ ↦ zero_le_one) hng_nn hng_nn hqm_nn hA.1 hB.1 hC.1
    hA0_int' hBg_int hCg_int hq0_int
  obtain ⟨hT3_int, hT3_le⟩ := triple_symCutoff_elastic_cs hd hb hng_m measurable_const
    measurable_const hngqm_m hng_nn (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hAg_int hB0_int' hC0_int' hqg_int
  obtain ⟨hT4_int, hT4_le⟩ := triple_symCutoff_elastic_cs hd hb measurable_const hng_m
    measurable_const hngqm_m (fun _ ↦ zero_le_one) hng_nn (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hA0_int' hBg_int hC0_int' hqg_int
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let G : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    velGainIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1
  have hG_aem : AEStronglyMeasurable G μ := by
    have hm_ker : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          θ (q.1.1 - q.1.2) * f₁ q.1.2) := by
      have hsub : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
        (continuous_fst.comp continuous_fst |>.sub (continuous_snd.comp continuous_fst)).measurable
      exact (((hng_m.comp hsub).mul (measurable_symCutoff_triple b)).mul
        (hθ_m.comp hsub)).mul (hf₁_m.comp (measurable_snd.comp measurable_fst))
    have hm_A := aestronglyMeasurable_elasticPostVel_triple hA.1
    have hm_B := aestronglyMeasurable_elasticPostVelStar_triple hB.1
    have hm_C : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ C q.1.1) μ :=
      (hC.1.comp_fst).comp_fst
    exact (((hm_ker.aestronglyMeasurable.mul hm_A).mul hm_B).mul hm_C).congr
      (.of_forall fun q ↦ by simp only [Pi.mul_apply, G, velGainIntegrand_def])
  obtain ⟨hG_int, hG_abs_le⟩ := integrable_abs_le_const_mul_add4 hG_aem (c := M₀ * C₀)
    hT1_int hT2_int hT3_int hT4_int (by
      filter_upwards [ae_norm_eq_one_triple_vel] with q hq
      have hgam1 :
          ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤ ‖q.1.1‖ ^ (γ / 2) + ‖q.1.2‖ ^ (γ / 2) :=
        norm_sub_rpow_le (by linarith) (by linarith) q.1.1 q.1.2
      have hgam2 : ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤
          ‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ (γ / 2) +
            ‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ (γ / 2) := by
        rw [← norm_elasticPostVel_sub_eq q.1.1 q.1.2 hq]
        exact norm_sub_rpow_le (by linarith) (by linarith) _ _
      have hgam_prod : ‖q.1.1 - q.1.2‖ ^ γ ≤
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
          (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
            Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ)) := by
        rw [rpow_half_sq_eq]
        have h1' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt] using hgam1
        have h2' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt] using hgam2
        exact mul_le_mul h1' h2' (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hG_abs : |G q| =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A (elasticPostVel q.1.1 q.1.2 q.2)| * |B (elasticPostVelStar q.1.1 q.1.2 q.2)| *
            |C q.1.1| := by
        dsimp only [G, velGainIntegrand_def]
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ),
          abs_of_nonneg (symCutoffProfile_nonneg b _)]
        ring
      rw [hG_abs]
      have hs := symCutoffProfile_nonneg b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)
      have hM₀ : 0 ≤ M₀ := le_max_right _ _
      have hC₀ : 0 ≤ C₀ := le_max_right _ _
      have hqm_sqrt : qM d q.1.2 ≤ Real.sqrt (qM d q.1.2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [qM_pos q.1.2, qM_le_one q.1.2])
      have hf₁_sqrt : |f₁ q.1.2| ≤ C₀ * Real.sqrt (qM d q.1.2) :=
        (hf₁_bd' _).trans (mul_le_mul_of_nonneg_left hqm_sqrt hC₀)
      have h1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| ≤
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
            (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ))) *
            M₀ * (C₀ * Real.sqrt (qM d q.1.2)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgam_prod hs) (hθ_bd' _) (abs_nonneg _)
          (mul_nonneg hs (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
          hf₁_sqrt (abs_nonneg _) (mul_nonneg (mul_nonneg hs (by positivity)) hM₀)
      have hstep1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A (elasticPostVel q.1.1 q.1.2 q.2)| * |B (elasticPostVelStar q.1.1 q.1.2 q.2)| *
            |C q.1.1| ≤
          M₀ * C₀ * (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
            (Real.sqrt (‖elasticPostVel q.1.1 q.1.2 q.2‖ ^ γ) +
              Real.sqrt (‖elasticPostVelStar q.1.1 q.1.2 q.2‖ ^ γ))) *
            Real.sqrt (qM d q.1.2) * |A (elasticPostVel q.1.1 q.1.2 q.2)| *
            |B (elasticPostVelStar q.1.1 q.1.2 q.2)| * |C q.1.1|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h1 (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
      refine hstep1.trans_eq ?_
      simp only [Real.sqrt_one, one_mul, Real.sqrt_mul (hng_nn _)]
      ring)
  have hcomb := vel_nu_cs_combine hd hγ₀ hγ₁ hb hν₀
    hAg_le hA0_le hBg_le hB0_le hCg_le hC0_le hT1_le hT2_le hT3_le hT4_le
  refine ⟨hG_int, hG_abs_le.trans ((mul_le_mul_of_nonneg_left hcomb
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))).trans_eq ?_)⟩
  dsimp only [K, Iq, Iqg]; ring

lemma exists_velLoss_triple_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
          guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
        Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d) ↦
          velLossIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1)
          ((volume.prod volume).prod (sphereSurfaceMeasure d)) ∧
        (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
            EuclideanSpace ℝ (Fin d),
          |velLossIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1|
          ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤
          K * max Mθ 0 * max C₁ 0 *
            Real.sqrt (guoNuNormSq d γ b A) *
            Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨ν₀, hν₀, hnu_int⟩ :=
    guoNuMem.integral_one_add_norm_rpow_mul_sq_le hd hγ₀ hγ₁ hb
  let Iq : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), qM d v
  let Iqg : ℝ := ∫ v : EuclideanSpace ℝ (Fin d), ‖v‖ ^ γ * qM d v
  let K : ℝ := 2 * gradCutoffConst d b * (ν₀⁻¹) ^ (3 / 2 : ℝ) *
    (Real.sqrt Iq + Real.sqrt Iqg)
  have hK_nn : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (gradCutoffConst_pos hd hb).le)
      (Real.rpow_nonneg (inv_nonneg.mpr hν₀.le) _))
      (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  refine ⟨K, hK_nn,
    fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd {A B C} hA hB hC ↦ ?_⟩
  let M₀ := max Mθ 0
  let C₀ := max C₁ 0
  have hθ_bd' : ∀ w, |θ w| ≤ M₀ := fun w ↦ (hθ_bd w).trans (le_max_left _ _)
  have hf₁_bd' : ∀ w, |f₁ w| ≤ C₀ * qM d w := fun w ↦
    (hf₁_bd w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (qM_pos w).le)
  obtain ⟨_, _, hAg_int, hAg_le, hA0_int, hA0_le⟩ := hnu_int hA
  obtain ⟨_, _, hBg_int, hBg_le, hB0_int, hB0_le⟩ := hnu_int hB
  obtain ⟨_, _, hCg_int, hCg_le, hC0_int, hC0_le⟩ := hnu_int hC
  have hng_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ) :=
    continuous_norm.measurable.pow_const γ
  have hng_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ :=
    fun _ ↦ Real.rpow_nonneg (norm_nonneg _) γ
  have hqm_m : Measurable (qM d) := (contDiff_qM d).continuous.measurable
  have hqm_nn : ∀ v, 0 ≤ qM d v := fun v ↦ (qM_pos v).le
  have hngqm_m : Measurable (fun v : EuclideanSpace ℝ (Fin d) ↦ ‖v‖ ^ γ * qM d v) :=
    hng_m.mul hqm_m
  have hngqm_nn : ∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ ‖v‖ ^ γ * qM d v :=
    fun v ↦ mul_nonneg (hng_nn v) (hqm_nn v)
  have hq0_int : Integrable (qM d) volume :=
    (integrable_poly_mul_qM d 0).congr (.of_forall fun v ↦ by simp)
  have hqg_int : Integrable (fun v ↦ ‖v‖ ^ γ * qM d v) volume :=
    integrable_rpow_norm_mul_qM hγ₀ hγ₁
  have hA0_int' : Integrable (fun v ↦ (1 : ℝ) * (A v) ^ 2) volume := by simpa using hA0_int
  have hB0_int' : Integrable (fun v ↦ (1 : ℝ) * (B v) ^ 2) volume := by simpa using hB0_int
  have hC0_int' : Integrable (fun v ↦ (1 : ℝ) * (C v) ^ 2) volume := by simpa using hC0_int
  obtain ⟨hT1_int, hT1_le⟩ := triple_symCutoff_direct_cs hd hb hng_m measurable_const
    hng_m hqm_m hng_nn (fun _ ↦ zero_le_one) hng_nn hqm_nn hA.1 hB.1 hC.1
    hAg_int hB0_int' hCg_int hq0_int
  obtain ⟨hT2_int, hT2_le⟩ := triple_symCutoff_direct_cs hd hb measurable_const hng_m
    hng_m hqm_m (fun _ ↦ zero_le_one) hng_nn hng_nn hqm_nn hA.1 hB.1 hC.1
    hA0_int' hBg_int hCg_int hq0_int
  obtain ⟨hT3_int, hT3_le⟩ := triple_symCutoff_direct_cs hd hb hng_m measurable_const
    measurable_const hngqm_m hng_nn (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hAg_int hB0_int' hC0_int' hqg_int
  obtain ⟨hT4_int, hT4_le⟩ := triple_symCutoff_direct_cs hd hb measurable_const hng_m
    measurable_const hngqm_m (fun _ ↦ zero_le_one) hng_nn (fun _ ↦ zero_le_one) hngqm_nn
    hA.1 hB.1 hC.1 hA0_int' hBg_int hC0_int' hqg_int
  let μ : Measure ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d)) :=
    (volume.prod volume).prod (sphereSurfaceMeasure d)
  let G : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    velLossIntegrand d γ b θ f₁ A B q.1.1 (q.1.2, q.2) * C q.1.1
  have hG_aem : AEStronglyMeasurable G μ := by
    have hsub : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ q.1.1 - q.1.2) :=
      (continuous_fst.comp continuous_fst |>.sub (continuous_snd.comp continuous_fst)).measurable
    have hm_ker : Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        ‖q.1.1 - q.1.2‖ ^ γ *
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
          θ (q.1.1 - q.1.2) * f₁ q.1.2) :=
      (((hng_m.comp hsub).mul (measurable_symCutoff_triple b)).mul
        (hθ_m.comp hsub)).mul (hf₁_m.comp (measurable_snd.comp measurable_fst))
    have hm_A : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ A q.1.1) μ :=
      (hA.1.comp_fst).comp_fst
    have hm_B : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ B q.1.2) μ :=
      (hB.1.comp_snd).comp_fst
    have hm_C : AEStronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦ C q.1.1) μ :=
      (hC.1.comp_fst).comp_fst
    exact (((hm_ker.aestronglyMeasurable.mul hm_A).mul hm_B).mul hm_C).congr
      (.of_forall fun q ↦ by simp only [Pi.mul_apply, G, velLossIntegrand_def])
  obtain ⟨hG_int, hG_abs_le⟩ := integrable_abs_le_const_mul_add4 hG_aem (c := M₀ * C₀)
    hT1_int hT2_int hT3_int hT4_int (by
      refine .of_forall fun q ↦ ?_
      have hgam1 :
          ‖q.1.1 - q.1.2‖ ^ (γ / 2) ≤ ‖q.1.1‖ ^ (γ / 2) + ‖q.1.2‖ ^ (γ / 2) :=
        norm_sub_rpow_le (by linarith) (by linarith) q.1.1 q.1.2
      have hgam_prod : ‖q.1.1 - q.1.2‖ ^ γ ≤
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
          (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) := by
        rw [rpow_half_sq_eq]
        have h1' : Real.sqrt (‖q.1.1 - q.1.2‖ ^ γ) ≤
            Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ) := by
          simpa only [← rpow_half_eq_sqrt] using hgam1
        exact mul_le_mul h1' h1' (Real.sqrt_nonneg _)
          (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hG_abs : |G q| =
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A q.1.1| * |B q.1.2| * |C q.1.1| := by
        dsimp only [G, velLossIntegrand_def]
        simp only [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) γ),
          abs_of_nonneg (symCutoffProfile_nonneg b _)]
        ring
      rw [hG_abs]
      have hs := symCutoffProfile_nonneg b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖)
      have hM₀ : 0 ≤ M₀ := le_max_right _ _
      have hC₀ : 0 ≤ C₀ := le_max_right _ _
      have hqm_sqrt : qM d q.1.2 ≤ Real.sqrt (qM d q.1.2) :=
        Real.le_sqrt_of_sq_le (by nlinarith [qM_pos q.1.2, qM_le_one q.1.2])
      have hf₁_sqrt : |f₁ q.1.2| ≤ C₀ * Real.sqrt (qM d q.1.2) :=
        (hf₁_bd' _).trans (mul_le_mul_of_nonneg_left hqm_sqrt hC₀)
      have h1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| ≤
          symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
              (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ))) *
            M₀ * (C₀ * Real.sqrt (qM d q.1.2)) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hgam_prod hs) (hθ_bd' _) (abs_nonneg _)
          (mul_nonneg hs (mul_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))))
          hf₁_sqrt (abs_nonneg _) (mul_nonneg (mul_nonneg hs (by positivity)) hM₀)
      have hstep1 : symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ‖q.1.1 - q.1.2‖ ^ γ * |θ (q.1.1 - q.1.2)| * |f₁ q.1.2| *
            |A q.1.1| * |B q.1.2| * |C q.1.1| ≤
          M₀ * C₀ * (symCutoffProfile b (inner ℝ (q.1.1 - q.1.2) q.2 / ‖q.1.1 - q.1.2‖) *
            ((Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ)) *
              (Real.sqrt (‖q.1.1‖ ^ γ) + Real.sqrt (‖q.1.2‖ ^ γ))) *
            Real.sqrt (qM d q.1.2) * |A q.1.1| * |B q.1.2| * |C q.1.1|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          h1 (abs_nonneg _)) (abs_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
      refine hstep1.trans_eq ?_
      simp only [Real.sqrt_one, one_mul, Real.sqrt_mul (hng_nn _)]
      ring)
  have hcomb := vel_nu_cs_combine hd hγ₀ hγ₁ hb hν₀
    hAg_le hA0_le hBg_le hB0_le hCg_le hC0_le hT1_le hT2_le hT3_le hT4_le
  refine ⟨hG_int, hG_abs_le.trans ((mul_le_mul_of_nonneg_left hcomb
    (mul_nonneg (le_max_right _ _) (le_max_right _ _))).trans_eq ?_)⟩
  dsimp only [K, Iq, Iqg]; ring

private lemma triple_abs_to_bilinear {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    {C : EuclideanSpace ℝ (Fin d) → ℝ} {M : ℝ}
    (hInt : Integrable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ F q.1.1 (q.1.2, q.2) * C q.1.1)
      ((volume.prod volume).prod (sphereSurfaceMeasure d)))
    (hBd : (∫ q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d),
      |F q.1.1 (q.1.2, q.2) * C q.1.1|
      ∂((volume.prod volume).prod (sphereSurfaceMeasure d))) ≤ M) :
    Integrable (fun v ↦
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v) volume ∧
    |∫ v, (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v| ≤ M := by
  have hInt' : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F r.1 r.2 * C r.1)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hInt
  have houter := hInt'.integral_prod_left
  have heq : (fun v ↦ ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      F v p * C v ∂(volume.prod (sphereSurfaceMeasure d))) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        F v p ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ integral_mul_const (C v) (F v)
  refine ⟨heq ▸ houter, ?_⟩
  rw [← heq, ← integral_prod _ hInt']
  have habs := abs_integral_le_integral_abs
    (f := fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦ F r.1 r.2 * C r.1)
    (μ := volume.prod (volume.prod (sphereSurfaceMeasure d)))
  have hassoc := (measurePreserving_tripleAssoc d).symm.integral_comp'
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦ |F q.1.1 (q.1.2, q.2) * C q.1.1|)
  exact habs.trans (le_trans (le_of_eq hassoc) hBd)

lemma ae_integrable_velGainIntegrand {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁_m : Measurable f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : guoNuMem d γ b A) (hB : guoNuMem d γ b B) :
    ∀ᵐ v ∂volume, Integrable (velGainIntegrand d γ b θ f₁ A B v)
      (volume.prod (sphereSurfaceMeasure d)) := by
  obtain ⟨K, _, hbd⟩ := exists_velGain_triple_const hd hγ₀ hγ₁ hb
  obtain ⟨hInt, _⟩ := hbd hθ_m hθ_bd hf₁_m hf₁_bd hA hB (guoNuMem_qM hd hγ₀ hγ₁ hb)
  have hInt' : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      velGainIntegrand d γ b θ f₁ A B r.1 r.2 * qM d r.1)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hInt
  filter_upwards [hInt'.prod_right_ae] with v hv
  have hmul := hv.mul_const (qM d v)⁻¹
  have hne : qM d v ≠ 0 := (qM_pos v).ne'
  refine hmul.congr (.of_forall fun p ↦ ?_)
  dsimp only; rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

lemma ae_integrable_velLossIntegrand {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} (hθ_m : Measurable θ)
    {Mθ : ℝ} (hθ_bd : ∀ w, |θ w| ≤ Mθ)
    {f₁ : EuclideanSpace ℝ (Fin d) → ℝ} (hf₁_m : Measurable f₁)
    {C₁ : ℝ} (hf₁_bd : ∀ w, |f₁ w| ≤ C₁ * qM d w)
    {A B : EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : guoNuMem d γ b A) (hB : guoNuMem d γ b B) :
    ∀ᵐ v ∂volume, Integrable (velLossIntegrand d γ b θ f₁ A B v)
      (volume.prod (sphereSurfaceMeasure d)) := by
  obtain ⟨K, _, hbd⟩ := exists_velLoss_triple_const hd hγ₀ hγ₁ hb
  obtain ⟨hInt, _⟩ := hbd hθ_m hθ_bd hf₁_m hf₁_bd hA hB (guoNuMem_qM hd hγ₀ hγ₁ hb)
  have hInt' : Integrable (fun r : EuclideanSpace ℝ (Fin d) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      velLossIntegrand d γ b θ f₁ A B r.1 r.2 * qM d r.1)
      (volume.prod (volume.prod (sphereSurfaceMeasure d))) :=
    ((measurePreserving_tripleAssoc d).symm.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hInt
  filter_upwards [hInt'.prod_right_ae] with v hv
  have hmul := hv.mul_const (qM d v)⁻¹
  have hne : qM d v ≠ 0 := (qM_pos v).ne'
  refine hmul.congr (.of_forall fun p ↦ ?_)
  dsimp only; rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]

private def velSubLeftEquiv (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃ᵐ
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) where
  toFun q := (v - q.1, q.2)
  invFun q := (v - q.1, q.2)
  left_inv q := by ext <;> simp
  right_inv q := by ext <;> simp
  measurable_toFun := (continuous_const.sub continuous_fst).measurable.prodMk measurable_snd
  measurable_invFun := (continuous_const.sub continuous_fst).measurable.prodMk measurable_snd

private lemma measurePreserving_velSubLeftEquiv (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (velSubLeftEquiv d v)
      (volume.prod (sphereSurfaceMeasure d)) (volume.prod (sphereSurfaceMeasure d)) :=
  (Measure.measurePreserving_sub_left volume v).prod (MeasurePreserving.id _)

lemma guoGammaPhaseShiftOp_gain_eq_velGain {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d) f₁ A B x v =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      velGainIntegrand d γ b θ f₁ (A x) (B x) v (velSubLeftEquiv d v p)) = fun p ↦
        ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * A x (v - gainShiftA d p.1 p.2) * B x (v - gainShiftB d p.1 p.2)) := by
    ext p
    change velGainIntegrand d γ b θ f₁ (A x) (B x) v (v - p.1, p.2) = _
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    have hp1 : elasticPostVel v (v - p.1) p.2 = v - gainShiftA d p.1 p.2 := by
      simp [elasticPostVel_apply, hsub, gainShiftA_def]
    have hp2 : elasticPostVelStar v (v - p.1) p.2 = v - gainShiftB d p.1 p.2 := by
      simp only [elasticPostVelStar_apply, hsub, gainShiftB_def]; abel
    dsimp only [velGainIntegrand]
    rw [hsub, hp1, hp2]
    ring
  rw [guoGammaPhaseShiftOp_def, ← heq]
  exact (measurePreserving_velSubLeftEquiv d v).integral_comp'
    (velGainIntegrand d γ b θ f₁ (A x) (B x) v)

lemma guoGammaPhaseShiftOp_loss_eq_velLoss {d : ℕ}
    {γ : ℝ} {b : ℝ → ℝ}
    {θ : EuclideanSpace ℝ (Fin d) → ℝ} {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d) f₁ A B x v =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b θ f₁ (A x) (B x) v p
        ∂(volume.prod (sphereSurfaceMeasure d)) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      velLossIntegrand d γ b θ f₁ (A x) (B x) v (velSubLeftEquiv d v p)) = fun p ↦
        ‖p.1‖ ^ γ * symCutoffProfile b (inner ℝ p.1 p.2 / ‖p.1‖) * θ p.1 *
          (f₁ (v - p.1) * A x (v - lossShiftA d p.1 p.2) * B x (v - lossShiftB d p.1 p.2)) := by
    ext p
    change velLossIntegrand d γ b θ f₁ (A x) (B x) v (v - p.1, p.2) = _
    have hsub : v - (v - p.1) = p.1 := sub_sub_cancel v p.1
    dsimp only [velLossIntegrand]
    rw [hsub, lossShiftA_def, lossShiftB_def, sub_zero]
    ring
  rw [guoGammaPhaseShiftOp_def, ← heq]
  exact (measurePreserving_velSubLeftEquiv d v).integral_comp'
    (velLossIntegrand d γ b θ f₁ (A x) (B x) v)

lemma exists_vel_gain_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          {C : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
          guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C →
          Integrable (fun v ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              f₁ A B x v * C v) volume ∧
          |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
              f₁ A B x v * C v| ≤
            K * max Mθ 0 * max C₁ 0 *
              Real.sqrt (guoNuNormSq d γ b (A x)) *
              Real.sqrt (guoNuNormSq d γ b (B x)) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_velGain_triple_const hd hγ₀ hγ₁ hb
  refine ⟨K, hK_nn,
    fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd {A B C} x hA hB hC ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd hθ_m hθ_bd hf₁_m hf₁_bd hA hB hC
  obtain ⟨hInt', hBd'⟩ := triple_abs_to_bilinear hInt hBd
  have heq : (fun v ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (gainShiftA d) (gainShiftB d)
          f₁ A B x v * C v) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ f₁ (A x) (B x) v p
          ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_gain_eq_velGain x v]
  rw [heq]
  exact ⟨hInt', hBd'⟩

lemma exists_vel_loss_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {f₁ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable f₁ →
        ∀ {C₁ : ℝ}, (∀ w, |f₁ w| ≤ C₁ * qM d w) →
        ∀ {A B : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
          {C : EuclideanSpace ℝ (Fin d) → ℝ} (x : UnitAddTorus (Fin d)),
          guoNuMem d γ b (A x) → guoNuMem d γ b (B x) → guoNuMem d γ b C →
          Integrable (fun v ↦
            guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              f₁ A B x v * C v) volume ∧
          |∫ v, guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
              f₁ A B x v * C v| ≤
            K * max Mθ 0 * max C₁ 0 *
              Real.sqrt (guoNuNormSq d γ b (A x)) *
              Real.sqrt (guoNuNormSq d γ b (B x)) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_velLoss_triple_const hd hγ₀ hγ₁ hb
  refine ⟨K, hK_nn,
    fun {θ} hθ_m {Mθ} hθ_bd {f₁} hf₁_m {C₁} hf₁_bd {A B C} x hA hB hC ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd hθ_m hθ_bd hf₁_m hf₁_bd hA hB hC
  obtain ⟨hInt', hBd'⟩ := triple_abs_to_bilinear hInt hBd
  have heq : (fun v ↦
        guoGammaPhaseShiftOp d γ (symCutoffProfile b) θ (lossShiftA d) (lossShiftB d)
          f₁ A B x v * C v) =
      fun v ↦ (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b θ f₁ (A x) (B x) v p
          ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
    funext fun v ↦ by rw [guoGammaPhaseShiftOp_loss_eq_velLoss x v]
  rw [heq]
  exact ⟨hInt', hBd'⟩

lemma exists_vel_guoGammaRawWith_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
          guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
          Integrable (fun v ↦ guoGammaRawWith d γ b θ A B v * C v) volume ∧
          |∫ v, guoGammaRawWith d γ b θ A B v * C v| ≤
            K * max Mθ 0 *
              Real.sqrt (guoNuNormSq d γ b A) *
              Real.sqrt (guoNuNormSq d γ b B) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K₁, hK₁_nn, hbd1⟩ := exists_velGain_triple_const hd hγ₀ hγ₁ hb
  obtain ⟨K₂, hK₂_nn, hbd2⟩ := exists_velLoss_triple_const hd hγ₀ hγ₁ hb
  have hf1_qm := hasQMDecay_sqrt_standardMaxwellian d
  have hf1_m : Measurable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt (standardMaxwellian d w)) :=
    hf1_qm.1.continuous.measurable
  obtain ⟨C₁, _, hf1_bd0⟩ := hf1_qm.2 0
  have hf1_bd : ∀ w : EuclideanSpace ℝ (Fin d),
      |Real.sqrt (standardMaxwellian d w)| ≤ C₁ * qM d w :=
    fun w ↦ by simpa [velOnlyMultiDeriv_zero] using hf1_bd0 w
  let C₀ := max C₁ 0
  refine ⟨(K₁ + K₂) * C₀, mul_nonneg (add_nonneg hK₁_nn hK₂_nn) (le_max_right _ _),
    fun {θ} hθ_m {Mθ} hθ_bd {A B C} hA hB hC ↦ ?_⟩
  obtain ⟨hInt1, hBd1⟩ := hbd1 hθ_m hθ_bd hf1_m hf1_bd hA hB hC
  obtain ⟨hInt2, hBd2⟩ := hbd2 hθ_m hθ_bd hf1_m hf1_bd hA hB hC
  obtain ⟨hInt1', hBd1'⟩ := triple_abs_to_bilinear hInt1 hBd1
  obtain ⟨hInt2', hBd2'⟩ := triple_abs_to_bilinear hInt2 hBd2
  have hae_gain :=
    ae_integrable_velGainIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hA hB
  have hae_loss :=
    ae_integrable_velLossIntegrand hd hγ₀ hγ₁ hb hθ_m hθ_bd hf1_m hf1_bd hA hB
  have hae_eq : (fun v ↦ guoGammaRawWith d γ b θ A B v * C v) =ᵐ[volume]
      fun v ↦ ((∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) -
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d)))) * C v := by
    filter_upwards [hae_gain, hae_loss] with v hv1 hv2
    have hdiff : guoGammaRawWith d γ b θ A B v =
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) -
        (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) := by
      rw [guoGammaRawWith_def]
      have hsub_i : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p -
          velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p)
          (volume.prod (sphereSurfaceMeasure d)) := hv1.sub hv2
      conv_rhs =>
        rw [← integral_sub hv1 hv2, integral_prod _ hsub_i]
      congr 1; ext vStar; congr 1; ext uω
      simp only [velGainIntegrand_def, velLossIntegrand_def, gradCutoffKernel_apply]
      ring
    rw [hdiff]
  have hsub_int : Integrable (fun v ↦
      ((∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velGainIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) -
      (∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        velLossIntegrand d γ b θ (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d)))) * C v) volume := by
    have heq2 : (fun v ↦ ((∫ p, velGainIntegrand d γ b θ
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) -
        (∫ p, velLossIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d)))) * C v) =
        fun v ↦ (∫ p, velGainIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) * C v -
          (∫ p, velLossIntegrand d γ b θ
            (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
              ∂(volume.prod (sphereSurfaceMeasure d))) * C v :=
      funext fun v ↦ sub_mul _ _ _
    rw [heq2]
    exact hInt1'.sub hInt2'
  refine ⟨hsub_int.congr hae_eq.symm, ?_⟩
  rw [integral_congr_ae hae_eq]
  have heq2 : (∫ v, ((∫ p, velGainIntegrand d γ b θ
      (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
        ∂(volume.prod (sphereSurfaceMeasure d))) -
      (∫ p, velLossIntegrand d γ b θ
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d)))) * C v) =
      (∫ v, (∫ p, velGainIntegrand d γ b θ
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) * C v) -
      (∫ v, (∫ p, velLossIntegrand d γ b θ
        (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
          ∂(volume.prod (sphereSurfaceMeasure d))) * C v) := by
    simp_rw [sub_mul]
    exact integral_sub hInt1' hInt2'
  rw [heq2]
  calc |(∫ v, (∫ p, velGainIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) * C v) -
        (∫ v, (∫ p, velLossIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) * C v)|
      ≤ |∫ v, (∫ p, velGainIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) * C v| +
        |∫ v, (∫ p, velLossIntegrand d γ b θ
          (fun w ↦ Real.sqrt (standardMaxwellian d w)) A B v p
            ∂(volume.prod (sphereSurfaceMeasure d))) * C v| := abs_sub _ _
    _ ≤ K₁ * max Mθ 0 * C₀ * Real.sqrt (guoNuNormSq d γ b A) *
          Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) +
        K₂ * max Mθ 0 * C₀ * Real.sqrt (guoNuNormSq d γ b A) *
          Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) :=
        add_le_add hBd1' hBd2'
    _ = (K₁ + K₂) * C₀ * max Mθ 0 * Real.sqrt (guoNuNormSq d γ b A) *
          Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) := by ring

lemma exists_vel_guoGammaWith_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {θ : EuclideanSpace ℝ (Fin d) → ℝ}, Measurable θ →
        ∀ {Mθ : ℝ}, (∀ w, |θ w| ≤ Mθ) →
        ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
          guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
          Integrable (fun v ↦ guoGammaWith d γ b θ A B v * C v) volume ∧
          |∫ v, guoGammaWith d γ b θ A B v * C v| ≤
            K * max Mθ 0 *
              Real.sqrt (guoNuNormSq d γ b A) *
              Real.sqrt (guoNuNormSq d γ b B) *
              Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_vel_guoGammaRawWith_bilinear_const hd hγ₀ hγ₁ hb
  refine ⟨K, hK_nn, fun {θ} hθ_m {Mθ} hθ_bd {A B C} hA hB hC ↦ ?_⟩
  obtain ⟨hInt1, hBd1⟩ := hbd hθ_m hθ_bd hA hB hC
  obtain ⟨hInt2, hBd2⟩ := hbd hθ_m hθ_bd hB hA hC
  have heq : (fun v ↦ guoGammaWith d γ b θ A B v * C v) =
      fun v ↦ (1 / 2 : ℝ) * (guoGammaRawWith d γ b θ A B v * C v +
        guoGammaRawWith d γ b θ B A v * C v) := by
    ext v; simp only [guoGammaWith_def]; ring
  rw [heq]
  refine ⟨(hInt1.add hInt2).const_mul (1 / 2 : ℝ), ?_⟩
  rw [integral_const_mul, integral_add hInt1 hInt2, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have htri : |(∫ v, guoGammaRawWith d γ b θ A B v * C v) +
      (∫ v, guoGammaRawWith d γ b θ B A v * C v)| ≤
      |∫ v, guoGammaRawWith d γ b θ A B v * C v| +
      |∫ v, guoGammaRawWith d γ b θ B A v * C v| := abs_add_le _ _
  calc (1 / 2 : ℝ) * |(∫ v, guoGammaRawWith d γ b θ A B v * C v) +
        (∫ v, guoGammaRawWith d γ b θ B A v * C v)|
      ≤ (1 / 2 : ℝ) * (K * max Mθ 0 * Real.sqrt (guoNuNormSq d γ b A) *
          Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) +
          K * max Mθ 0 * Real.sqrt (guoNuNormSq d γ b B) *
          Real.sqrt (guoNuNormSq d γ b A) * Real.sqrt (guoNuNormSq d γ b C)) := by
        gcongr
        exact htri.trans (add_le_add hBd1 hBd2)
    _ = K * max Mθ 0 * Real.sqrt (guoNuNormSq d γ b A) *
          Real.sqrt (guoNuNormSq d γ b B) * Real.sqrt (guoNuNormSq d γ b C) := by ring

lemma exists_vel_guoGamma_bilinear_const {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {A B C : EuclideanSpace ℝ (Fin d) → ℝ},
        guoNuMem d γ b A → guoNuMem d γ b B → guoNuMem d γ b C →
        Integrable (fun v ↦ guoGamma d γ b A B v * C v) volume ∧
        |∫ v, guoGamma d γ b A B v * C v| ≤
          K * Real.sqrt (guoNuNormSq d γ b A) *
            Real.sqrt (guoNuNormSq d γ b B) *
            Real.sqrt (guoNuNormSq d γ b C) := by
  obtain ⟨K, hK_nn, hbd⟩ := exists_vel_guoGammaWith_bilinear_const hd hγ₀ hγ₁ hb
  refine ⟨K, hK_nn, fun {A B C} hA hB hC ↦ ?_⟩
  obtain ⟨hInt, hBd⟩ := hbd (θ := fun _ ↦ (1 : ℝ)) measurable_const (Mθ := 1)
    (fun _ ↦ by norm_num) hA hB hC
  have heq : (fun v ↦ guoGamma d γ b A B v * C v) =
      fun v ↦ guoGammaWith d γ b (fun _ ↦ 1) A B v * C v := by
    ext v; rw [guoGammaWith_one]
  rw [heq]
  refine ⟨hInt, ?_⟩
  simpa [max_eq_left zero_le_one] using hBd

end VelocityBilinearBounds

end MeasureTheory
