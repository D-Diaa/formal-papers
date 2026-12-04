module

public import PaperLib.Probability.ParabolicSPDE.KrylovBesselPairing

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# Gradient Bessel Pairing for Krylov Weak SPDE Testing

Proves `pairing_besselGradPotential`: for `1 < β < 2`, smooth radial `φ` around `x` supported in
`closedBall x (1 / 2)`, locally integrable `f` with a.e. integrable `D G_β (z - ·) (f ·)` and
integrable pairing `besselInvTest β φ * besselGradPotentialOp β f`,
`∫ y, fderiv ℝ φ y (f y) = - ∫ z, besselInvTest β φ z * besselGradPotentialOp β f z`.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TauCeti Topology
open scoped Convolution ENNReal InnerProductSpace Laplacian NNReal

namespace ProbabilityTheory

namespace KrylovBessel

section GradientPairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- From an affine frame `z₀, z_i ∈ ball x 1` where `y ↦ D G_β(z - y)(f y)` is integrable,
`y ↦ besselGradCoeff β (z₀ - y) * ‖f y‖` is integrable outside `ball x 2`. -/
private lemma integrableOn_besselGradCoeff_mul_norm_compl {β : ℝ} (hβ₀ : 0 < β)
    {x z₀ : E} {z : Fin (Module.finrank ℝ E) → E} {C_f : ℝ} {f : E → E}
    (hC_f : 0 ≤ C_f) (hz₀_ball : z₀ ∈ ball x 1)
    (hz_ball : ∀ i, z i ∈ ball x 1)
    (hframe : ∀ u : E, ‖u‖ ≤ C_f * ∑ i, |⟪z i - z₀, u⟫_ℝ|)
    (hf_meas : AEStronglyMeasurable f volume)
    (hz₀_int : Integrable (fun y ↦ fderiv ℝ (besselKernel β) (z₀ - y) (f y)) volume)
    (hz_int : ∀ i, Integrable (fun y ↦ fderiv ℝ (besselKernel β) (z i - y) (f y)) volume) :
    IntegrableOn (fun y : E ↦ besselGradCoeff β (z₀ - y) * ‖f y‖) (ball x 2)ᶜ volume := by
  obtain ⟨C_h, hC_h0, hC_h⟩ :=
    exists_besselGradCoeff_harnack (E := E) hβ₀ (by norm_num : (0 : ℝ) ≤ 2)
  let term : Fin (Module.finrank ℝ E) → E → ℝ := fun i y ↦
    C_h * |fderiv ℝ (besselKernel β) (z i - y) (f y)| +
      |fderiv ℝ (besselKernel β) (z₀ - y) (f y)|
  let dom : E → ℝ := fun y ↦ C_f * ∑ i : Fin (Module.finrank ℝ E), term i y
  have hdom_int : Integrable dom volume := by
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Integrable (fun y : E ↦ ∑ i ∈ s, term i y) volume := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have heq : (fun y : E ↦ ∑ i ∈ insert a s, term i y) =
            fun y : E ↦ term a y + ∑ i ∈ s, term i y := funext fun y ↦ Finset.sum_insert ha
        rw [heq]
        exact (((hz_int a).norm.const_mul C_h).add hz₀_int.norm).add ih
    exact (hsum Finset.univ).const_mul C_f
  have hmeas : AEStronglyMeasurable (fun y : E ↦ besselGradCoeff β (z₀ - y) * ‖f y‖)
      (volume.restrict (ball x 2)ᶜ) := by
    have hcoeff_m : AEStronglyMeasurable (fun y : E ↦ besselGradCoeff β (z₀ - y))
        (volume.restrict (ball x 2)ᶜ) := by
      have hfd_m : AEStronglyMeasurable
          (fun y : E ↦ ‖fderiv ℝ (besselKernel β) (z₀ - y)‖ / ‖z₀ - y‖)
          (volume.restrict (ball x 2)ᶜ) :=
        (((measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp
          (measurable_const.sub measurable_id)).norm.div
          (continuous_const.sub continuous_id).norm.measurable).aestronglyMeasurable
      refine hfd_m.congr ((ae_restrict_mem measurableSet_ball.compl).mono fun y hy ↦ ?_)
      dsimp only
      have hyx : 2 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
      have hz₀x : ‖z₀ - x‖ < 1 := mem_ball_iff_norm.mp hz₀_ball
      have hz₀y : 1 ≤ ‖z₀ - y‖ := by
        have htri : ‖y - x‖ ≤ ‖z₀ - y‖ + ‖z₀ - x‖ := by
          have h1 : ‖y - x‖ = ‖(y - z₀) + (z₀ - x)‖ := by congr 1; abel
          rw [h1, norm_sub_rev z₀ y]
          exact norm_add_le (y - z₀) (z₀ - x)
        linarith
      have hne : z₀ - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      rw [norm_fderiv_besselKernel hβ₀ hne, mul_div_cancel_right₀ _ (by linarith)]
    exact hcoeff_m.mul hf_meas.norm.restrict
  refine hdom_int.integrableOn.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
  have hyx : 2 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
  have hz₀x : ‖z₀ - x‖ < 1 := mem_ball_iff_norm.mp hz₀_ball
  have hz₀y : 1 ≤ ‖z₀ - y‖ := by
    have htri : ‖y - x‖ ≤ ‖z₀ - y‖ + ‖z₀ - x‖ := by
      have h1 : ‖y - x‖ = ‖(y - z₀) + (z₀ - x)‖ := by congr 1; abel
      rw [h1, norm_sub_rev z₀ y]
      exact norm_add_le (y - z₀) (z₀ - x)
    linarith
  have hz₀_ne : z₀ - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  rw [Real.norm_of_nonneg (mul_nonneg (besselGradCoeff_nonneg hβ₀ _) (norm_nonneg _))]
  calc besselGradCoeff β (z₀ - y) * ‖f y‖
      ≤ besselGradCoeff β (z₀ - y) * (C_f * ∑ i, |⟪z i - z₀, f y⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left (hframe (f y)) (besselGradCoeff_nonneg hβ₀ _)
    _ = C_f * ∑ i, besselGradCoeff β (z₀ - y) * |⟪z i - z₀, f y⟫_ℝ| := by
        rw [← mul_assoc, mul_comm _ C_f, mul_assoc, Finset.mul_sum]
    _ ≤ dom y := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hC_f
        have hzx : ‖z i - x‖ < 1 := mem_ball_iff_norm.mp (hz_ball i)
        have hzy : 1 ≤ ‖z i - y‖ := by
          have htri : ‖y - x‖ ≤ ‖z i - y‖ + ‖z i - x‖ := by
            have h1 : ‖y - x‖ = ‖(y - z i) + (z i - x)‖ := by congr 1; abel
            rw [h1, norm_sub_rev (z i) y]
            exact norm_add_le (y - z i) (z i - x)
          linarith
        have hzi_ne : z i - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hdiff : ‖(z₀ - y) - (z i - y)‖ ≤ 2 := by
          have h1 : (z₀ - y) - (z i - y) = (z₀ - x) - (z i - x) := by abel
          rw [h1]
          exact (norm_sub_le (z₀ - x) (z i - x)).trans (by linarith)
        have hharn := hC_h (z₀ - y) (z i - y) hz₀y hzy hdiff
        have htri_in : |⟪z i - z₀, f y⟫_ℝ| ≤ |⟪z i - y, f y⟫_ℝ| + |⟪z₀ - y, f y⟫_ℝ| := by
          rw [show z i - z₀ = (z i - y) - (z₀ - y) by abel, inner_sub_left]
          exact abs_sub _ _
        calc besselGradCoeff β (z₀ - y) * |⟪z i - z₀, f y⟫_ℝ|
            ≤ besselGradCoeff β (z₀ - y) * |⟪z i - y, f y⟫_ℝ| +
                besselGradCoeff β (z₀ - y) * |⟪z₀ - y, f y⟫_ℝ| := by
              rw [← mul_add]
              exact mul_le_mul_of_nonneg_left htri_in (besselGradCoeff_nonneg hβ₀ _)
          _ ≤ (C_h * besselGradCoeff β (z i - y)) * |⟪z i - y, f y⟫_ℝ| +
                besselGradCoeff β (z₀ - y) * |⟪z₀ - y, f y⟫_ℝ| :=
              add_le_add (mul_le_mul_of_nonneg_right hharn (abs_nonneg _)) le_rfl
          _ = term i y := by
              simp only [term, fderiv_besselKernel_apply β hzi_ne,
                fderiv_besselKernel_apply β hz₀_ne, abs_mul, abs_neg,
                abs_of_nonneg (besselGradCoeff_nonneg hβ₀ _)]
              ring

/-- Key far-field bound: for `β ∈ (1, 2)` and `φ ∈ C²` supported in `closedBall x (1 / 2)`,
`∫ z, |besselInvTest β φ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ ≤ C * besselKernel β (x - y)`
for all `y` with `3 ≤ ‖y - x‖`. -/
private lemma exists_integral_abs_besselInvTest_mul_norm_fderiv_le {β : ℝ}
    (hβ₁ : 1 < β) (hβ₂ : β < 2) {x : E} {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hsupp : tsupport φ ⊆ closedBall x (1 / 2)) :
    ∃ C ≥ 0, ∀ y : E, 3 ≤ ‖y - x‖ →
      ∫ z : E, |besselInvTest β φ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ ≤
        C * besselKernel β (x - y) := by
  have hβ₀ : 0 < β := lt_trans zero_lt_one hβ₁
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  obtain ⟨C_df, hC_df0, hC_df⟩ := exists_norm_fderiv_besselKernel_le_mul (E := E) hβ₀
  obtain ⟨C_tail, hC_tail0, hC_tail⟩ :=
    exists_integral_abs_besselInvTest_mul_besselKernel_le hβ₀ hβ₂ hφ hsupp
  obtain ⟨C_abs, hC_abs0, hC_abs⟩ :=
    exists_abs_besselInvTest_le_besselPotential_abs hβ₀ hβ₂ hφ hsupp
  obtain ⟨C_h1, hC_h10, hC_h1⟩ := exists_besselKernel_harnack (E := E) hβ₀ zero_le_one
  obtain ⟨C_h2, hC_h20, hC_h2⟩ :=
    exists_besselKernel_harnack (E := E) hβ₀ (by norm_num : (0 : ℝ) ≤ 3 / 2)
  let V : ℝ := (volume (ball x 1)).toReal
  let Iφ : ℝ := ∫ w : E, |φ w|
  let Idf : ℝ := ∫ u : E, ‖fderiv ℝ (besselKernel β) u‖
  have hIφ0 : 0 ≤ Iφ := integral_nonneg fun _ ↦ abs_nonneg _
  have hIdf0 : 0 ≤ Idf := integral_nonneg fun _ ↦ norm_nonneg _
  have hφ_int : Integrable (fun w : E ↦ |φ w|) volume :=
    hφ.continuous.abs.integrable_of_hasCompactSupport hc.norm
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ := hφ.continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  let ψ : E → ℝ := besselInvTest β φ
  have hψ_int : Integrable ψ volume := integrable_besselInvTest hβ₂ hφ hc
  have hψ_bd : ∀ z : E, |ψ z| ≤ M₁ + M₂ := fun z ↦
    abs_besselInvTest_le hβ₂ (fun y ↦ (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))) z
  refine ⟨C_df * C_tail * C_h1 * V + C_abs * C_h2 * Iφ * Idf, by positivity, fun y hyx ↦ ?_⟩
  have hint_full : Integrable (fun z : E ↦ |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖) volume := by
    refine (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul (M₁ + M₂)).mono'
      (hψ_int.norm.aestronglyMeasurable.mul
        ((measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp
          (measurable_id.sub measurable_const)).norm.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hψ_bd z) (norm_nonneg _)
  have hsplit : ∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ =
      (∫ z in (ball y 1)ᶜ, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖) +
      (∫ z in ball y 1, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖) := by
    rw [add_comm]
    exact (integral_add_compl measurableSet_ball hint_full).symm
  rw [hsplit]
  have hp1 : ∫ z in (ball y 1)ᶜ, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ ≤
      (C_df * C_tail * C_h1 * V) * besselKernel β (x - y) := by
    have hint_k : Integrable (fun z : E ↦ |ψ z| * besselKernel β (z - y)) volume := by
      refine (((integrable_besselKernel hβ₀).comp_sub_right y).const_mul (M₁ + M₂)).mono'
        (hψ_int.norm.aestronglyMeasurable.mul
          ((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
            (measurePreserving_sub_right volume y).quasiMeasurePreserving))
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (besselKernel_nonneg hβ₀ _))]
      exact mul_le_mul_of_nonneg_right (hψ_bd z) (besselKernel_nonneg hβ₀ _)
    calc ∫ z in (ball y 1)ᶜ, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖
        ≤ ∫ z in (ball y 1)ᶜ, C_df * (|ψ z| * besselKernel β (z - y)) := by
          refine setIntegral_mono_on hint_full.integrableOn (hint_k.const_mul C_df).integrableOn
            measurableSet_ball.compl fun z hz ↦ ?_
          have hzy : 1 ≤ ‖z - y‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hz
          calc |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖
              ≤ |ψ z| * (C_df * besselKernel β (z - y)) :=
                mul_le_mul_of_nonneg_left (hC_df (z - y) hzy) (abs_nonneg _)
            _ = C_df * (|ψ z| * besselKernel β (z - y)) := by ring
      _ ≤ ∫ z : E, C_df * (|ψ z| * besselKernel β (z - y)) :=
          setIntegral_le_integral (hint_k.const_mul C_df) (.of_forall fun _ ↦
            mul_nonneg hC_df0 (mul_nonneg (abs_nonneg _) (besselKernel_nonneg hβ₀ _)))
      _ = C_df * ∫ z : E, |ψ z| * besselKernel β (z - y) := integral_const_mul _ _
      _ ≤ C_df * (C_tail * ∫ z in ball x 1, besselKernel β (z - y)) :=
          mul_le_mul_of_nonneg_left (hC_tail y) hC_df0
      _ ≤ C_df * (C_tail * (C_h1 * V * besselKernel β (x - y))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC_tail0) hC_df0
          calc ∫ z in ball x 1, besselKernel β (z - y)
              ≤ ∫ _ in ball x 1, C_h1 * besselKernel β (x - y) := by
                refine setIntegral_mono_on
                  ((integrable_besselKernel hβ₀).comp_sub_right y).integrableOn
                  (integrableOn_const (hs := measure_ball_lt_top.ne)) measurableSet_ball
                  fun z hz ↦ ?_
                have hzx : ‖z - x‖ < 1 := mem_ball_iff_norm.mp hz
                have hxy : 1 ≤ ‖x - y‖ := by rw [norm_sub_rev]; linarith
                have hzy : 1 ≤ ‖z - y‖ := by
                  have htri : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by
                    have h1 : ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
                    rw [h1, norm_sub_rev z y]
                    exact norm_add_le (y - z) (z - x)
                  linarith
                have hdiff : ‖(z - y) - (x - y)‖ ≤ 1 := by
                  simpa only [sub_sub_sub_cancel_right] using hzx.le
                exact hC_h1 (z - y) (x - y) hzy hxy hdiff
            _ = C_h1 * V * besselKernel β (x - y) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]; simp only [V]; ring
      _ = (C_df * C_tail * C_h1 * V) * besselKernel β (x - y) := by ring
  have hp2 : ∫ z in ball y 1, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ ≤
      (C_abs * C_h2 * Iφ * Idf) * besselKernel β (x - y) := by
    have hψ_near : ∀ z ∈ ball y 1, |ψ z| ≤ C_abs * C_h2 * Iφ * besselKernel β (x - y) := by
      intro z hz
      have hzy : ‖z - y‖ < 1 := mem_ball_iff_norm.mp hz
      have hzx : 2 ≤ ‖z - x‖ := by
        have htri : ‖y - x‖ ≤ ‖z - x‖ + ‖z - y‖ := by
          have h1 : ‖y - x‖ = ‖(z - x) - (z - y)‖ := by congr 1; abel
          rw [h1]
          exact norm_sub_le (z - x) (z - y)
        linarith
      have hpot_le : besselPotentialOp β (fun w ↦ |φ w|) z ≤
          C_h2 * besselKernel β (x - y) * Iφ := by
        rw [besselPotentialOp_def, ← integral_const_mul]
        refine integral_mono_of_nonneg
          (.of_forall fun _ ↦ mul_nonneg (besselKernel_nonneg hβ₀ _) (abs_nonneg _))
          (hφ_int.const_mul _) (.of_forall fun w ↦ ?_)
        dsimp only
        by_cases hw : w ∈ closedBall x (1 / 2)
        · have hwx : ‖w - x‖ ≤ 1 / 2 := mem_closedBall_iff_norm.mp hw
          have hzw : 1 ≤ ‖z - w‖ := by
            have htri : ‖z - x‖ ≤ ‖z - w‖ + ‖w - x‖ := by
              simpa only [sub_add_sub_cancel] using norm_add_le (z - w) (w - x)
            linarith
          have hxy : 1 ≤ ‖y - x‖ := by linarith
          have hdiff : ‖(z - w) - (y - x)‖ ≤ 3 / 2 := by
            have h1 : (z - w) - (y - x) = (z - y) - (w - x) := by abel
            rw [h1]
            exact (norm_sub_le (z - y) (w - x)).trans (by linarith)
          have hh := hC_h2 (z - w) (y - x) hzw hxy hdiff
          rw [show y - x = -(x - y) by abel, besselKernel_neg] at hh
          exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
        · have hφ0 : φ w = 0 := by
            by_contra hne
            exact hw (hsupp (subset_tsupport φ hne))
          simp [hφ0]
      calc |ψ z| ≤ C_abs * besselPotentialOp β (fun w ↦ |φ w|) z := hC_abs z (by linarith)
        _ ≤ C_abs * (C_h2 * besselKernel β (x - y) * Iφ) :=
            mul_le_mul_of_nonneg_left hpot_le hC_abs0
        _ = C_abs * C_h2 * Iφ * besselKernel β (x - y) := by ring
    calc ∫ z in ball y 1, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖
        ≤ ∫ z in ball y 1, (C_abs * C_h2 * Iφ * besselKernel β (x - y)) *
            ‖fderiv ℝ (besselKernel β) (z - y)‖ := by
          refine setIntegral_mono_on hint_full.integrableOn
            (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul _).integrableOn
            measurableSet_ball fun z hz ↦
              mul_le_mul_of_nonneg_right (hψ_near z hz) (norm_nonneg _)
      _ ≤ ∫ z : E, (C_abs * C_h2 * Iφ * besselKernel β (x - y)) *
            ‖fderiv ℝ (besselKernel β) (z - y)‖ :=
          setIntegral_le_integral
            (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul _)
            (.of_forall fun _ ↦ mul_nonneg (mul_nonneg (by positivity) (besselKernel_nonneg hβ₀ _))
              (norm_nonneg _))
      _ = (C_abs * C_h2 * Iφ * besselKernel β (x - y)) * Idf := by
          rw [integral_const_mul,
            integral_sub_right_eq_self (fun u : E ↦ ‖fderiv ℝ (besselKernel β) u‖) y]
      _ = (C_abs * C_h2 * Iφ * Idf) * besselKernel β (x - y) := by ring
  calc (∫ z in (ball y 1)ᶜ, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖) +
        (∫ z in ball y 1, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖)
      ≤ (C_df * C_tail * C_h1 * V) * besselKernel β (x - y) +
        (C_abs * C_h2 * Iφ * Idf) * besselKernel β (x - y) := add_le_add hp1 hp2
    _ = (C_df * C_tail * C_h1 * V + C_abs * C_h2 * Iφ * Idf) * besselKernel β (x - y) := by ring

/-- **Pairing 3 (Divergence/gradient pairing)**: for `1 < β < 2`, smooth radial `φ` around `x`
supported in `closedBall x (1 / 2)`, locally integrable `f` with a.e. integrable Bessel gradient
potential and integrable pairing against `besselInvTest β φ`,
`∫ y, fderiv ℝ φ y (f y) = - ∫ z, besselInvTest β φ z * besselGradPotentialOp β f z`. -/
theorem pairing_besselGradPotential {β : ℝ} (hβ₁ : 1 < β) (hβ₂ : β < 2)
    {x : E} {φ : E → ℝ} {f : E → E}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : tsupport φ ⊆ closedBall x (1 / 2))
    (hrad : ∀ u v : E, ‖u - x‖ = ‖v - x‖ → φ u = φ v)
    (hf_loc : LocallyIntegrable f volume)
    (hf_ae : ∀ᵐ z : E ∂volume,
      Integrable (fun y ↦ fderiv ℝ (besselKernel β) (z - y) (f y)) volume)
    (hpair_int : Integrable (fun z ↦ besselInvTest β φ z * besselGradPotentialOp β f z) volume) :
    ∫ y : E, fderiv ℝ φ y (f y) =
      - ∫ z : E, besselInvTest β φ z * besselGradPotentialOp β f z := by
  by_cases hsub : Subsingleton E
  · have hf0 : ∀ y : E, f y = 0 := fun y ↦ Subsingleton.elim (f y) 0
    simp [hf0, besselGradPotentialOp_def]
  have hβ₀ : 0 < β := lt_trans zero_lt_one hβ₁
  have hc : HasCompactSupport φ :=
    (isCompact_closedBall x (1 / 2)).of_isClosed_subset isClosed_closure hsupp
  let ψ : E → ℝ := besselInvTest β φ
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_besselInvTest hβ₂ hφ hc
  have hψ_int : Integrable ψ volume := integrable_besselInvTest hβ₂ (hφ.of_le (by simp)) hc
  obtain ⟨M₁, hM₁⟩ := hφ.continuous.bounded_above_of_compact_support hc
  obtain ⟨M₂, hM₂⟩ :=
    (hφ.of_le (by simp)).continuous_laplacian.bounded_above_of_compact_support hc.laplacian
  let M_ψ : ℝ := M₁ + M₂
  have hψ_bd : ∀ z : E, |ψ z| ≤ M_ψ := fun z ↦
    abs_besselInvTest_le hβ₂ (fun y ↦ (abs_sub _ _).trans (add_le_add (hM₁ y) (hM₂ y))) z
  have hM_ψ0 : 0 ≤ M_ψ := (abs_nonneg _).trans (hψ_bd 0)
  obtain ⟨M_dψ, hM_dψ0, hM_dψ⟩ := exists_bound_fderiv_besselInvTest hβ₂ hφ hc
  have hψ_rad : ∀ u v : E, ‖u - x‖ = ‖v - x‖ → ψ u = ψ v := by
    let η : E → ℝ := fun w ↦ φ (x - w)
    have hη_rad : ∀ a b : E, ‖a‖ = ‖b‖ → η a = η b := fun a b hab ↦
      hrad (x - a) (x - b) (by simpa only [sub_sub_cancel_left, norm_neg] using hab)
    have hη_even : ∀ w : E, η (-w) = η w := fun w ↦ hη_rad (-w) w (norm_neg w)
    have hφ_eq : φ = fun y ↦ η (x - y) := funext fun y ↦ by simp [η]
    intro u v huv
    have h1 : ψ u = besselInvTest β η (x - u) := by
      change besselInvTest β φ u = _; rw [hφ_eq]; exact besselInvTest_translate hη_even x u
    have h2 : ψ v = besselInvTest β η (x - v) := by
      change besselInvTest β φ v = _; rw [hφ_eq]; exact besselInvTest_translate hη_even x v
    rw [h1, h2]
    exact besselInvTest_radial_of_radial hη_rad (x - u) (x - v)
      (by rwa [norm_sub_rev x u, norm_sub_rev x v])
  obtain ⟨z₀, zf, C_f, hC_f0, hz₀_ball, hz₀_int, hzf_all, hframe⟩ :=
    exists_affine_frame_in_ball
      (S := {z : E | Integrable (fun y ↦ fderiv ℝ (besselKernel β) (z - y) (f y)) volume}) hf_ae x
  have hnorm_out : IntegrableOn (fun y : E ↦ besselGradCoeff β (z₀ - y) * ‖f y‖)
      (ball x 2)ᶜ volume :=
    integrableOn_besselGradCoeff_mul_norm_compl hβ₀ hC_f0 hz₀_ball (fun i ↦ (hzf_all i).1) hframe
      hf_loc.aestronglyMeasurable hz₀_int (fun i ↦ (hzf_all i).2)
  let χ : ℕ → E → ℝ := fun n z ↦ rawRadialBump E (((4 * ((n : ℝ) + 3))⁻¹) • (z - x))
  have hχ_nonneg : ∀ n z, 0 ≤ χ n z := fun _ _ ↦ rawRadialBump_nonneg E _
  have hχ_le_one : ∀ n z, χ n z ≤ 1 := fun _ _ ↦ smoothTransition.le_one _
  have hχ_one : ∀ (n : ℕ) (z : E), ‖z - x‖ ≤ (n : ℝ) + 3 → χ n z = 1 := fun n z hz ↦ by
    refine rawRadialBump_eq_one_of_norm_le E ?_
    have hR : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  have hχ_zero : ∀ (n : ℕ) (z : E), 2 * ((n : ℝ) + 3) ≤ ‖z - x‖ → χ n z = 0 := fun n z hz ↦ by
    refine rawRadialBump_eq_zero_of_norm_ge E ?_
    have hR : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    rw [le_inv_mul_iff₀ (by positivity)]
    linarith
  have hχ_cd : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (χ n) := fun n ↦
    (contDiff_rawRadialBump E).comp (contDiff_const.smul (contDiff_id.sub contDiff_const))
  have hχ_cs : ∀ n, HasCompactSupport (χ n) := fun n ↦ by
    refine (isCompact_closedBall x (2 * ((n : ℝ) + 3))).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    rw [mem_closedBall_iff_norm]
    by_contra hgt; push Not at hgt
    exact hz (hχ_zero n z hgt.le)
  have hχ_rad : ∀ n u v, ‖u - x‖ = ‖v - x‖ → χ n u = χ n v := fun n u v huv ↦
    rawRadialBump_radial E (by simp only [norm_smul, huv])
  let g₁ : ℕ → E → ℝ := fun n z ↦ χ n z * ψ z
  let g₂ : ℕ → E → ℝ := fun n z ↦ (1 - χ n z) * ψ z
  let H₁ : ℕ → E → ℝ := fun n ↦ besselPotentialOp β (g₁ n)
  let H₂ : ℕ → E → ℝ := fun n ↦ besselPotentialOp β (g₂ n)
  have hg₁_props : ∀ n, ContDiff ℝ 1 (g₁ n) ∧ (∀ z, |g₁ n z| ≤ M_ψ) ∧
      ∃ B, ∀ z, ‖fderiv ℝ (g₁ n) z‖ ≤ B := fun n ↦ by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (g₁ n) := (hχ_cd n).mul hψ_cd
    have hbd : ∀ z, |g₁ n z| ≤ M_ψ := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (hχ_nonneg n z)]
      exact (mul_le_mul_of_nonneg_right (hχ_le_one n z) (abs_nonneg _)).trans
        ((one_mul _).le.trans (hψ_bd z))
    obtain ⟨B, hB⟩ := ((hχ_cs n).mul_right.fderiv ℝ).exists_bound_of_continuous
      (hcd.continuous_fderiv (by simp))
    exact ⟨hcd.of_le (by simp), hbd, B, hB⟩
  have hg₂_props : ∀ n, ContDiff ℝ 1 (g₂ n) ∧ (∀ z, |g₂ n z| ≤ M_ψ) ∧
      ∃ B, ∀ z, ‖fderiv ℝ (g₂ n) z‖ ≤ B := fun n ↦ by
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (g₂ n) := (contDiff_const.sub (hχ_cd n)).mul hψ_cd
    have hbd : ∀ z, |g₂ n z| ≤ M_ψ := fun z ↦ by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le_one n z))]
      exact (mul_le_mul_of_nonneg_right (sub_le_self 1 (hχ_nonneg n z)) (abs_nonneg _)).trans
        ((one_mul _).le.trans (hψ_bd z))
    obtain ⟨_, _, B₁, hB₁⟩ := hg₁_props n
    refine ⟨hcd.of_le (by simp), hbd, M_dψ + B₁, fun z ↦ ?_⟩
    have hsub_eq : g₂ n = fun w ↦ ψ w - g₁ n w := funext fun w ↦ by simp only [g₁, g₂]; ring
    rw [hsub_eq, fderiv_fun_sub (hψ_cd.differentiable (by simp) z)
      (((hχ_cd n).mul hψ_cd).differentiable (by simp) z)]
    exact (norm_sub_le _ _).trans (add_le_add (hM_dψ z) (hB₁ z))
  have hsplit_fd : ∀ n y,
      fderiv ℝ φ y (f y) = fderiv ℝ (H₁ n) y (f y) + fderiv ℝ (H₂ n) y (f y) := by
    intro n y
    obtain ⟨hcd₁, hbd₁, B₁, hB₁⟩ := hg₁_props n
    obtain ⟨hcd₂, hbd₂, B₂, hB₂⟩ := hg₂_props n
    have hφ_sum : φ = fun w ↦ H₁ n w + H₂ n w := by
      ext w
      rw [← besselPotentialOp_besselInvTest hβ₀ hβ₂ (hφ.of_le (by simp)) hc w]
      simp only [H₁, H₂, besselPotentialOp_def]
      have hi1 : Integrable (fun z : E ↦ besselKernel β (w - z) * g₁ n z) volume := by
        refine (((integrable_besselKernel hβ₀).comp_sub_left w).mul_const M_ψ).mono'
          (((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_left_of_right_invariant volume w)).mul
            hcd₁.continuous.aestronglyMeasurable)
          (.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg hβ₀ _)]
            exact mul_le_mul_of_nonneg_left (hbd₁ z) (besselKernel_nonneg hβ₀ _))
      have hi2 : Integrable (fun z : E ↦ besselKernel β (w - z) * g₂ n z) volume := by
        refine (((integrable_besselKernel hβ₀).comp_sub_left w).mul_const M_ψ).mono'
          (((integrable_besselKernel hβ₀).aestronglyMeasurable.comp_quasiMeasurePreserving
            (quasiMeasurePreserving_sub_left_of_right_invariant volume w)).mul
            hcd₂.continuous.aestronglyMeasurable)
          (.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (besselKernel_nonneg hβ₀ _)]
            exact mul_le_mul_of_nonneg_left (hbd₂ z) (besselKernel_nonneg hβ₀ _))
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [g₁, g₂, ψ]; ring
    have hd1 : DifferentiableAt ℝ (H₁ n) y :=
      (hasFDerivAt_besselPotentialOp hβ₀ hcd₁ hbd₁ hB₁ y).differentiableAt
    have hd2 : DifferentiableAt ℝ (H₂ n) y :=
      (hasFDerivAt_besselPotentialOp hβ₀ hcd₂ hbd₂ hB₂ y).differentiableAt
    rw [hφ_sum, fderiv_fun_add hd1 hd2, add_apply]
  -- Step A: Compactly cut-off part `H₁ n`
  have hStepA : ∀ n, Integrable (fun y ↦ fderiv ℝ (H₁ n) y (f y)) volume ∧
      ∫ y : E, fderiv ℝ (H₁ n) y (f y) = - ∫ z : E, g₁ n z * besselGradPotentialOp β f z := by
    intro n
    obtain ⟨hcd₁, hbd₁, B₁, hB₁⟩ := hg₁_props n
    let R : ℝ := (n : ℝ) + 3
    have hR0 : 0 ≤ R := by positivity
    let F : E × E → ℝ := fun q ↦ g₁ n q.1 * fderiv ℝ (besselKernel β) (q.1 - q.2) (f q.2)
    have hF_meas : AEStronglyMeasurable F (volume.prod volume) := by
      have hfd_m : Measurable (fun q : E × E ↦ fderiv ℝ (besselKernel β) (q.1 - q.2)) :=
        (measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp (measurable_fst.sub measurable_snd)
      exact hcd₁.continuous.aestronglyMeasurable.comp_fst.mul
        (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
          (hfd_m.aestronglyMeasurable.prodMk hf_loc.aestronglyMeasurable.comp_snd))
    have hFy_meas : ∀ y : E, AEStronglyMeasurable (fun z : E ↦ F (z, y)) volume := fun y ↦
      hcd₁.continuous.aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ (f y)).continuous.measurable.comp
          ((measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp
            (measurable_id.sub (measurable_const (a := y))))).aestronglyMeasurable)
    have hF_int : Integrable F (volume.prod volume) := by
      rw [integrable_prod_iff' hF_meas]
      refine ⟨.of_forall fun y ↦ ?_, ?_⟩
      · refine (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul
            (M_ψ * ‖f y‖)).mono' (hFy_meas y) (.of_forall fun z ↦ ?_)
        simp only [F, Real.norm_eq_abs, abs_mul]
        calc |g₁ n z| * |fderiv ℝ (besselKernel β) (z - y) (f y)|
            ≤ M_ψ * (‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖f y‖) :=
              mul_le_mul (hbd₁ z) ((Real.norm_eq_abs _).symm.trans_le
                ((fderiv ℝ (besselKernel β) (z - y)).le_opNorm (f y))) (abs_nonneg _) hM_ψ0
          _ = M_ψ * ‖f y‖ * ‖fderiv ℝ (besselKernel β) (z - y)‖ := by ring
      · obtain ⟨C_R, hC_R0, hC_R⟩ :=
          exists_besselGradCoeff_harnack (E := E) hβ₀ (by positivity : (0 : ℝ) ≤ 2 * R + 1)
        let Idf : ℝ := ∫ u : E, ‖fderiv ℝ (besselKernel β) u‖
        let V_R : ℝ := (volume (closedBall x (2 * R))).toReal
        have hdom_in : IntegrableOn (fun y : E ↦ (M_ψ * Idf) * ‖f y‖)
            (ball x (2 * R + 2)) volume :=
          ((hf_loc.integrableOn_isCompact (isCompact_closedBall x (2 * R + 2))).mono_set
            ball_subset_closedBall).norm.const_mul (M_ψ * Idf)
        have hsub_compl : (ball x (2 * R + 2))ᶜ ⊆ (ball x 2)ᶜ :=
          Set.compl_subset_compl.mpr (Metric.ball_subset_ball (by linarith))
        have hdom_out : IntegrableOn (fun y : E ↦
            (M_ψ * V_R * C_R) * ((2 * R + 1) * (besselGradCoeff β (z₀ - y) * ‖f y‖) +
              |fderiv ℝ (besselKernel β) (z₀ - y) (f y)|)) (ball x (2 * R + 2))ᶜ volume :=
          (((hnorm_out.mono_set hsub_compl).const_mul (2 * R + 1)).add
            hz₀_int.norm.integrableOn).const_mul (M_ψ * V_R * C_R)
        have hdom_full : Integrable (fun y : E ↦
            (ball x (2 * R + 2)).indicator (fun y ↦ (M_ψ * Idf) * ‖f y‖) y +
            (ball x (2 * R + 2))ᶜ.indicator (fun y ↦
              (M_ψ * V_R * C_R) * ((2 * R + 1) * (besselGradCoeff β (z₀ - y) * ‖f y‖) +
                |fderiv ℝ (besselKernel β) (z₀ - y) (f y)|)) y) volume :=
          ((integrable_indicator_iff measurableSet_ball).mpr hdom_in).add
            ((integrable_indicator_iff measurableSet_ball.compl).mpr hdom_out)
        have hleft_meas : AEStronglyMeasurable (fun y : E ↦ ∫ z : E, ‖F (z, y)‖) volume :=
          (hF_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
        refine hdom_full.mono' hleft_meas (.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        by_cases hy : y ∈ ball x (2 * R + 2)
        · rw [Set.indicator_of_mem hy, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy),
            add_zero]
          calc ∫ z : E, ‖F (z, y)‖
              ≤ ∫ z : E, (M_ψ * ‖f y‖) * ‖fderiv ℝ (besselKernel β) (z - y)‖ := by
                refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
                  (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul _)
                  (.of_forall fun z ↦ ?_)
                dsimp only [F]
                rw [Real.norm_eq_abs, abs_mul]
                calc |g₁ n z| * |fderiv ℝ (besselKernel β) (z - y) (f y)|
                    ≤ M_ψ * (‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖f y‖) :=
                      mul_le_mul (hbd₁ z) ((Real.norm_eq_abs _).symm.trans_le
                        ((fderiv ℝ (besselKernel β) (z - y)).le_opNorm (f y))) (abs_nonneg _) hM_ψ0
                  _ = M_ψ * ‖f y‖ * ‖fderiv ℝ (besselKernel β) (z - y)‖ := by ring
            _ = (M_ψ * Idf) * ‖f y‖ := by
                rw [integral_const_mul,
                  integral_sub_right_eq_self (fun u : E ↦ ‖fderiv ℝ (besselKernel β) u‖) y]
                simp only [Idf]; ring
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_mem (Set.mem_compl hy), zero_add]
          have hyx : 2 * R + 2 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
          have hz₀x : ‖z₀ - x‖ < 1 := mem_ball_iff_norm.mp hz₀_ball
          have hz₀y : 1 ≤ ‖z₀ - y‖ := by
            have htri : ‖y - x‖ ≤ ‖z₀ - y‖ + ‖z₀ - x‖ := by
              have h1 : ‖y - x‖ = ‖(y - z₀) + (z₀ - x)‖ := by congr 1; abel
              rw [h1, norm_sub_rev z₀ y]
              exact norm_add_le (y - z₀) (z₀ - x)
            linarith
          have hz₀_ne : z₀ - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
          have heq_cb : ∫ z : E, ‖F (z, y)‖ = ∫ z in closedBall x (2 * R), ‖F (z, y)‖ := by
            rw [← integral_indicator measurableSet_closedBall]
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only
            by_cases hz : z ∈ closedBall x (2 * R)
            · rw [Set.indicator_of_mem hz]
            · rw [Set.indicator_of_notMem hz]
              have hzx : 2 * R < ‖z - x‖ := by
                simpa [mem_closedBall, dist_eq_norm, not_le] using hz
              simp [F, g₁, hχ_zero n z hzx.le]
          rw [heq_cb]
          calc ∫ z in closedBall x (2 * R), ‖F (z, y)‖
              ≤ ∫ _ in closedBall x (2 * R),
                  (M_ψ * C_R) * ((2 * R + 1) * (besselGradCoeff β (z₀ - y) * ‖f y‖) +
                    |fderiv ℝ (besselKernel β) (z₀ - y) (f y)|) := by
                refine setIntegral_mono_on ?_
                  (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                  measurableSet_closedBall fun z hz ↦ ?_
                · refine (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul
                      (M_ψ * ‖f y‖)).integrableOn.mono' (hFy_meas y).norm.restrict
                    (.of_forall fun z ↦ ?_)
                  rw [norm_norm, Real.norm_eq_abs, abs_mul]
                  calc |g₁ n z| * |fderiv ℝ (besselKernel β) (z - y) (f y)|
                      ≤ M_ψ * (‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖f y‖) :=
                        mul_le_mul (hbd₁ z) ((Real.norm_eq_abs _).symm.trans_le
                          ((fderiv ℝ (besselKernel β) (z - y)).le_opNorm (f y)))
                          (abs_nonneg _) hM_ψ0
                    _ = M_ψ * ‖f y‖ * ‖fderiv ℝ (besselKernel β) (z - y)‖ := by ring
                · have hzx : ‖z - x‖ ≤ 2 * R := mem_closedBall_iff_norm.mp hz
                  have hzy : 1 ≤ ‖z - y‖ := by
                    have htri : ‖y - x‖ ≤ ‖z - y‖ + ‖z - x‖ := by
                      have h1 : ‖y - x‖ = ‖(y - z) + (z - x)‖ := by congr 1; abel
                      rw [h1, norm_sub_rev z y]
                      exact norm_add_le (y - z) (z - x)
                    linarith
                  have hzy_ne : z - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
                  have hzz₀ : ‖z - z₀‖ ≤ 2 * R + 1 := by
                    have h1 : z - z₀ = (z - x) - (z₀ - x) := by abel
                    rw [h1]
                    exact (norm_sub_le (z - x) (z₀ - x)).trans (by linarith)
                  have hharn := hC_R (z - y) (z₀ - y) hzy hz₀y
                    (by simpa only [sub_sub_sub_cancel_right] using hzz₀)
                  have hin : |⟪z - y, f y⟫_ℝ| ≤ (2 * R + 1) * ‖f y‖ + |⟪z₀ - y, f y⟫_ℝ| := by
                    rw [show z - y = (z - z₀) + (z₀ - y) by abel, inner_add_left]
                    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
                    exact (abs_real_inner_le_norm _ _).trans
                      (mul_le_mul_of_nonneg_right hzz₀ (norm_nonneg _))
                  simp only [F, Real.norm_eq_abs, abs_mul, fderiv_besselKernel_apply β hzy_ne,
                    fderiv_besselKernel_apply β hz₀_ne, abs_neg,
                    abs_of_nonneg (besselGradCoeff_nonneg hβ₀ _)]
                  calc |g₁ n z| * (besselGradCoeff β (z - y) * |⟪z - y, f y⟫_ℝ|)
                      ≤ M_ψ * ((C_R * besselGradCoeff β (z₀ - y)) *
                          ((2 * R + 1) * ‖f y‖ + |⟪z₀ - y, f y⟫_ℝ|)) :=
                        mul_le_mul (hbd₁ z) (mul_le_mul hharn hin (abs_nonneg _)
                          (mul_nonneg hC_R0 (besselGradCoeff_nonneg hβ₀ _)))
                          (mul_nonneg (besselGradCoeff_nonneg hβ₀ _) (abs_nonneg _)) hM_ψ0
                    _ = (M_ψ * C_R) * ((2 * R + 1) * (besselGradCoeff β (z₀ - y) * ‖f y‖) +
                          besselGradCoeff β (z₀ - y) * |⟪z₀ - y, f y⟫_ℝ|) := by ring
            _ = (M_ψ * V_R * C_R) * ((2 * R + 1) * (besselGradCoeff β (z₀ - y) * ‖f y‖) +
                  |fderiv ℝ (besselKernel β) (z₀ - y) (f y)|) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real]; simp only [V_R]; ring
    have hfd_eq : ∀ y : E, fderiv ℝ (H₁ n) y (f y) = - ∫ z : E, F (z, y) := fun y ↦
      fderiv_besselPotentialOp_eq hβ₁ hcd₁ hbd₁ hB₁ y (f y)
    refine ⟨?_, ?_⟩
    · exact hF_int.integral_prod_right.neg.congr (.of_forall fun y ↦ (hfd_eq y).symm)
    · calc ∫ y : E, fderiv ℝ (H₁ n) y (f y)
          = - ∫ y : E, ∫ z : E, F (z, y) := by
            rw [← integral_neg]
            exact integral_congr_ae (.of_forall fun y ↦ hfd_eq y)
        _ = - ∫ z : E, ∫ y : E, F (z, y) := by
            rw [integral_integral_swap (hF_int.swap.congr (.of_forall fun _ ↦ rfl))]
        _ = - ∫ z : E, g₁ n z * besselGradPotentialOp β f z := by
            congr 1
            refine integral_congr_ae (.of_forall fun z ↦ ?_)
            dsimp only [F]
            rw [besselGradPotentialOp_def, integral_const_mul]
  -- Step B: Far-field tail part `H₂ n` vanishes in `L¹` by radial domination
  obtain ⟨C_far, hC_far0, hC_far⟩ :=
    exists_integral_abs_besselInvTest_mul_norm_fderiv_le hβ₁ hβ₂ (hφ.of_le (by simp)) hsupp
  obtain ⟨C_bd, hC_bd0, hC_bd⟩ := exists_besselKernel_le_mul_norm_fderiv (E := E) hβ₀
  obtain ⟨C_h3, hC_h30, hC_h3⟩ := exists_besselGradCoeff_harnack (E := E) hβ₀ zero_le_one
  let Idf : ℝ := ∫ u : E, ‖fderiv ℝ (besselKernel β) u‖
  let dom₂ : E → ℝ := fun y ↦
    (ball x 3).indicator (fun y ↦ (M_ψ * Idf) * ‖f y‖) y +
    (ball x 3)ᶜ.indicator (fun y ↦ (C_far * C_bd * C_h3) *
      (|fderiv ℝ (besselKernel β) (z₀ - y) (f y)| + besselGradCoeff β (z₀ - y) * ‖f y‖)) y
  have hdom₂_int : Integrable dom₂ volume := by
    have hin : IntegrableOn (fun y : E ↦ (M_ψ * Idf) * ‖f y‖) (ball x 3) volume :=
      ((hf_loc.integrableOn_isCompact (isCompact_closedBall x 3)).mono_set
        ball_subset_closedBall).norm.const_mul (M_ψ * Idf)
    have hout : IntegrableOn (fun y : E ↦ (C_far * C_bd * C_h3) *
        (|fderiv ℝ (besselKernel β) (z₀ - y) (f y)| + besselGradCoeff β (z₀ - y) * ‖f y‖))
        (ball x 3)ᶜ volume :=
      (hz₀_int.norm.integrableOn.add (hnorm_out.mono_set
        (Set.compl_subset_compl.mpr (Metric.ball_subset_ball (by norm_num))))).const_mul _
    exact ((integrable_indicator_iff measurableSet_ball).mpr hin).add
      ((integrable_indicator_iff measurableSet_ball.compl).mpr hout)
  have hH₂_bound : ∀ n y, ‖fderiv ℝ (H₂ n) y (f y)‖ ≤ dom₂ y := by
    intro n y
    obtain ⟨hcd₂, hbd₂, B₂, hB₂⟩ := hg₂_props n
    have hfd_op : ∀ v : E, |fderiv ℝ (H₂ n) y v| ≤
        (∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖) * ‖v‖ := fun v ↦ by
      rw [fderiv_besselPotentialOp_eq hβ₁ hcd₂ hbd₂ hB₂ y v, abs_neg, ← integral_mul_const]
      have hdom_z : Integrable (fun z : E ↦
          |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖v‖) volume := by
        refine ((((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul
          M_ψ).mul_const ‖v‖).mono' ((hψ_int.norm.aestronglyMeasurable.mul
            ((measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp
              (measurable_id.sub measurable_const)).norm.aestronglyMeasurable).mul_const ‖v‖)
          (.of_forall fun z ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hψ_bd z) (norm_nonneg _))
          (norm_nonneg _)
      calc |∫ z : E, g₂ n z * fderiv ℝ (besselKernel β) (z - y) v|
          ≤ ∫ z : E, |g₂ n z * fderiv ℝ (besselKernel β) (z - y) v| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
              (f := fun z : E ↦ g₂ n z * fderiv ℝ (besselKernel β) (z - y) v)
        _ ≤ ∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖v‖ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) hdom_z
              (.of_forall fun z ↦ ?_)
            dsimp only [g₂]
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hχ_le_one n z))]
            have h1 : 1 - χ n z ≤ 1 := sub_le_self 1 (hχ_nonneg n z)
            have h2 := (Real.norm_eq_abs _).symm.trans_le
              ((fderiv ℝ (besselKernel β) (z - y)).le_opNorm v)
            calc (1 - χ n z) * |ψ z| * |fderiv ℝ (besselKernel β) (z - y) v|
                ≤ 1 * |ψ z| * (‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖v‖) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) h2 (abs_nonneg _)
                    (by positivity)
              _ = |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖v‖ := by ring
    have hop : ‖fderiv ℝ (H₂ n) y‖ ≤ ∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ :=
      ContinuousLinearMap.opNorm_le_bound _
        (integral_nonneg fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
        (fun v ↦ (Real.norm_eq_abs _).trans_le (hfd_op v))
    rw [Real.norm_eq_abs]
    by_cases hy : y ∈ ball x 3
    · simp only [dom₂, Set.indicator_of_mem hy,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
      have hint_le : ∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖ ≤ M_ψ * Idf := by
        calc ∫ z : E, |ψ z| * ‖fderiv ℝ (besselKernel β) (z - y)‖
            ≤ ∫ z : E, M_ψ * ‖fderiv ℝ (besselKernel β) (z - y)‖ :=
              integral_mono_of_nonneg (.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _))
                (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul M_ψ)
                (.of_forall fun z ↦ mul_le_mul_of_nonneg_right (hψ_bd z) (norm_nonneg _))
          _ = M_ψ * Idf := by
              rw [integral_const_mul,
                integral_sub_right_eq_self (fun u : E ↦ ‖fderiv ℝ (besselKernel β) u‖) y]
      exact (hfd_op (f y)).trans (mul_le_mul_of_nonneg_right hint_le (norm_nonneg _))
    · simp only [dom₂, Set.indicator_of_notMem hy,
        Set.indicator_of_mem (Set.mem_compl hy), zero_add]
      have hyx : 3 ≤ ‖y - x‖ := by simpa [mem_ball, dist_eq_norm, not_lt] using hy
      have hy_ne : y ≠ x := fun h ↦ by subst h; simp at hyx; linarith
      have hH₂_rad : ∀ u v : E, ‖u - x‖ = ‖v - x‖ → H₂ n u = H₂ n v := by
        intro u v huv
        have hshift : ∀ w : E, H₂ n w =
            ∫ a : E, besselKernel β ((w - x) - a) * g₂ n (x + a) := fun w ↦ by
          simp only [H₂, besselPotentialOp_def]
          rw [← integral_add_left_eq_self (fun a : E ↦ besselKernel β (w - a) * g₂ n a) x]
          refine integral_congr_ae (.of_forall fun a ↦ ?_)
          dsimp only; rw [show w - (x + a) = (w - x) - a by abel]
        rw [hshift u, hshift v]
        refine radial_convolution_of_radial (fun _ _ h ↦ besselKernel_radial β h)
          (fun a b hab ↦ ?_) (u - x) (v - x) huv
        have hab' : ‖(x + a) - x‖ = ‖(x + b) - x‖ := by simpa only [add_sub_cancel_left] using hab
        simp only [g₂, hχ_rad n _ _ hab', hψ_rad _ _ hab']
      have hH₂_diff : DifferentiableAt ℝ (H₂ n) y :=
        (hasFDerivAt_besselPotentialOp hβ₀ hcd₂ hbd₂ hB₂ y).differentiableAt
      have hrad_est := fderiv_eq_of_radial hy_ne hH₂_diff hH₂_rad (f y)
      have hop_far : ‖fderiv ℝ (H₂ n) y‖ ≤ C_far * besselKernel β (x - y) :=
        hop.trans (hC_far y hyx)
      have hxy_norm : 1 ≤ ‖x - y‖ := by rw [norm_sub_rev]; linarith
      have hxy_ne : x - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hz₀x : ‖z₀ - x‖ < 1 := mem_ball_iff_norm.mp hz₀_ball
      have hz₀y : 1 ≤ ‖z₀ - y‖ := by
        have htri : ‖y - x‖ ≤ ‖z₀ - y‖ + ‖z₀ - x‖ := by
          have h1 : ‖y - x‖ = ‖(y - z₀) + (z₀ - x)‖ := by congr 1; abel
          rw [h1, norm_sub_rev z₀ y]
          exact norm_add_le (y - z₀) (z₀ - x)
        linarith
      have hz₀_ne : z₀ - y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hker_div : besselKernel β (x - y) / ‖y - x‖ ≤ C_bd * besselGradCoeff β (x - y) := by
        rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy_ne)), norm_sub_rev y x]
        simpa only [norm_fderiv_besselKernel hβ₀ hxy_ne, mul_assoc] using hC_bd (x - y) hxy_norm
      have hharn := hC_h3 (x - y) (z₀ - y) hxy_norm hz₀y
        (by simpa only [sub_sub_sub_cancel_right, norm_sub_rev x z₀] using hz₀x.le)
      have hin : |⟪y - x, f y⟫_ℝ| ≤ |⟪z₀ - y, f y⟫_ℝ| + ‖f y‖ := by
        rw [show y - x = -(z₀ - y) + (z₀ - x) by abel, inner_add_left, inner_neg_left]
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]
        exact add_le_add le_rfl ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_right hz₀x.le (norm_nonneg _)).trans_eq (one_mul _)))
      calc |fderiv ℝ (H₂ n) y (f y)|
          ≤ ‖fderiv ℝ (H₂ n) y‖ * |⟪y - x, f y⟫_ℝ| / ‖y - x‖ := hrad_est
        _ ≤ (C_far * besselKernel β (x - y)) * |⟪y - x, f y⟫_ℝ| / ‖y - x‖ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hop_far (abs_nonneg _))
              (norm_nonneg _)
        _ = C_far * (besselKernel β (x - y) / ‖y - x‖) * |⟪y - x, f y⟫_ℝ| := by ring
        _ ≤ C_far * (C_bd * besselGradCoeff β (x - y)) * |⟪y - x, f y⟫_ℝ| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hker_div hC_far0) (abs_nonneg _)
        _ ≤ C_far * (C_bd * (C_h3 * besselGradCoeff β (z₀ - y))) *
              (|⟪z₀ - y, f y⟫_ℝ| + ‖f y‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hharn hC_bd0) hC_far0) hin (abs_nonneg _)
              (mul_nonneg hC_far0 (mul_nonneg hC_bd0
                (mul_nonneg hC_h30 (besselGradCoeff_nonneg hβ₀ _))))
        _ = (C_far * C_bd * C_h3) *
              (|fderiv ℝ (besselKernel β) (z₀ - y) (f y)| +
                besselGradCoeff β (z₀ - y) * ‖f y‖) := by
            rw [fderiv_besselKernel_apply β hz₀_ne, abs_mul, abs_neg,
              abs_of_nonneg (besselGradCoeff_nonneg hβ₀ _)]
            ring
  have hH₂_meas : ∀ n, AEStronglyMeasurable (fun y ↦ fderiv ℝ (H₂ n) y (f y)) volume := fun n ↦ by
    have hfd_cont : Continuous (fderiv ℝ (H₂ n)) := by
      obtain ⟨hcd₂, hbd₂, B₂, hB₂⟩ := hg₂_props n
      have hfd_eq : fderiv ℝ (H₂ n) = fun y ↦
          ∫ u : E, besselKernel β u • fderiv ℝ (g₂ n) (y - u) :=
        funext fun y ↦ (hasFDerivAt_besselPotentialOp hβ₀ hcd₂ hbd₂ hB₂ y).fderiv
      rw [hfd_eq]
      refine continuous_of_dominated
        (fun y ↦ (integrable_besselKernel hβ₀).aestronglyMeasurable.smul
          ((hcd₂.continuous_fderiv one_ne_zero).comp
            (continuous_const.sub continuous_id)).aestronglyMeasurable)
        (fun y ↦ .of_forall fun u ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (besselKernel_nonneg hβ₀ u)]
          exact mul_le_mul_of_nonneg_left ((hB₂ _).trans (le_max_left B₂ 0))
            (besselKernel_nonneg hβ₀ u))
        ((integrable_besselKernel hβ₀).mul_const (max B₂ 0))
        (.of_forall fun u ↦ (continuous_const (y := besselKernel β u)).smul
          ((hcd₂.continuous_fderiv one_ne_zero).comp
            (continuous_id.sub (continuous_const (y := u)))))
    exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hfd_cont.aestronglyMeasurable.prodMk hf_loc.aestronglyMeasurable)
  have hH₂_pt : ∀ y : E, Tendsto (fun n ↦ fderiv ℝ (H₂ n) y (f y)) atTop (𝓝 0) := fun y ↦ by
    have hrew : (fun n ↦ fderiv ℝ (H₂ n) y (f y)) =
        fun n ↦ - ∫ z : E, g₂ n z * fderiv ℝ (besselKernel β) (z - y) (f y) := by
      ext n
      obtain ⟨hcd₂, hbd₂, B₂, hB₂⟩ := hg₂_props n
      exact fderiv_besselPotentialOp_eq hβ₁ hcd₂ hbd₂ hB₂ y (f y)
    rw [hrew, show (0 : ℝ) = - ∫ _ : E, (0 : ℝ) by simp]
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ M_ψ * ‖f y‖ * ‖fderiv ℝ (besselKernel β) (z - y)‖)
      (fun n ↦ (hg₂_props n).1.continuous.aestronglyMeasurable.mul
        (((ContinuousLinearMap.apply ℝ ℝ (f y)).continuous.measurable.comp
          ((measurable_fderiv (𝕜 := ℝ) (f := besselKernel β)).comp
            (measurable_id.sub (measurable_const (a := y))))).aestronglyMeasurable))
      (((integrable_norm_fderiv_besselKernel hβ₁).comp_sub_right y).const_mul (M_ψ * ‖f y‖))
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        calc |g₂ n z| * |fderiv ℝ (besselKernel β) (z - y) (f y)|
            ≤ M_ψ * (‖fderiv ℝ (besselKernel β) (z - y)‖ * ‖f y‖) :=
              mul_le_mul ((hg₂_props n).2.1 z) ((Real.norm_eq_abs _).symm.trans_le
                ((fderiv ℝ (besselKernel β) (z - y)).le_opNorm (f y))) (abs_nonneg _) hM_ψ0
          _ = M_ψ * ‖f y‖ * ‖fderiv ℝ (besselKernel β) (z - y)‖ := by ring)
      (.of_forall fun z ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖z - x‖)] with n hn
    have hle : ‖z - x‖ ≤ (n : ℝ) + 3 :=
      (Nat.le_ceil ‖z - x‖).trans (by exact_mod_cast (Nat.le_add_right _ 3).trans' hn)
    simp [g₂, hχ_one n z hle]
  have hStepB : Tendsto (fun n ↦ ∫ y : E, fderiv ℝ (H₂ n) y (f y)) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : E, (0 : ℝ) by simp]
    exact tendsto_integral_of_dominated_convergence dom₂ hH₂_meas hdom₂_int
      (fun n ↦ .of_forall fun y ↦ hH₂_bound n y) (.of_forall hH₂_pt)
  have hLimA : Tendsto (fun n ↦ - ∫ z : E, g₁ n z * besselGradPotentialOp β f z) atTop
      (𝓝 (- ∫ z : E, ψ z * besselGradPotentialOp β f z)) := by
    refine Filter.Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence
      (fun z ↦ |ψ z * besselGradPotentialOp β f z|)
      (fun n ↦ by
        have heq : (fun z ↦ g₁ n z * besselGradPotentialOp β f z) =
            fun z ↦ χ n z * (ψ z * besselGradPotentialOp β f z) :=
          funext fun z ↦ by simp only [g₁]; ring
        rw [heq]
        exact (hχ_cd n).continuous.aestronglyMeasurable.mul hpair_int.aestronglyMeasurable)
      hpair_int.norm
      (fun n ↦ .of_forall fun z ↦ by
        rw [Real.norm_eq_abs, show g₁ n z * besselGradPotentialOp β f z =
          χ n z * (ψ z * besselGradPotentialOp β f z) by simp only [g₁]; ring,
          abs_mul, abs_of_nonneg (hχ_nonneg n z)]
        exact (mul_le_mul_of_nonneg_right (hχ_le_one n z) (abs_nonneg _)).trans_eq (one_mul _))
      (.of_forall fun z ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (Nat.ceil ‖z - x‖)] with n hn
    have hle : ‖z - x‖ ≤ (n : ℝ) + 3 :=
      (Nat.le_ceil ‖z - x‖).trans (by exact_mod_cast (Nat.le_add_right _ 3).trans' hn)
    simp [g₁, hχ_one n z hle]
  have hconst : ∀ n : ℕ, ∫ y : E, fderiv ℝ φ y (f y) =
      (- ∫ z : E, g₁ n z * besselGradPotentialOp β f z) +
        ∫ y : E, fderiv ℝ (H₂ n) y (f y) := fun n ↦ by
    have hH₂_int : Integrable (fun y ↦ fderiv ℝ (H₂ n) y (f y)) volume :=
      hdom₂_int.mono' (hH₂_meas n) (.of_forall fun y ↦ hH₂_bound n y)
    rw [← (hStepA n).2, ← integral_add (hStepA n).1 hH₂_int]
    exact integral_congr_ae (.of_forall fun y ↦ hsplit_fd n y)
  have hLimTot : Tendsto (fun _ : ℕ ↦ ∫ y : E, fderiv ℝ φ y (f y)) atTop
      (𝓝 (- ∫ z : E, ψ z * besselGradPotentialOp β f z)) := by
    simpa only [add_zero] using (hLimA.add hStepB).congr fun n ↦ (hconst n).symm
  exact tendsto_nhds_unique tendsto_const_nhds hLimTot

end GradientPairing

end KrylovBessel

end ProbabilityTheory
