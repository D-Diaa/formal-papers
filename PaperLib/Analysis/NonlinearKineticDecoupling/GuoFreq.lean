module

public import PaperLib.Analysis.NonlinearKineticDecoupling.VillaniGuoEquiv

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Collision Frequency Estimates for Hard-Potential Grad Cutoff Kernels

Bounds and smoothness estimates for the linearized Boltzmann collision frequency
$\nu(v) = c_b \int_{\mathbb{R}^d} \lVert v - v_* \rVert^\gamma \mathcal{M}(v_*) \, dv_*$
with $d \ge 2$, $\gamma \in [0, 1]$, and `IsGradCutoffProfile d b`:
1. Equivalence with the loss integral against `standardMaxwellian d`.
2. Two-sided growth bounds $\nu_0 (1 + \lVert v \rVert)^\gamma \le \nu(v) \le
   \nu_1 (1 + \lVert v \rVert)^\gamma$ with $0 < \nu_0 \le \nu_1$.
3. Smoothness $C^\infty(\mathbb{R}^d)$ and derivative bounds
   $\lVert D^k \nu(v) \rVert \le C_k (1 + \lVert v \rVert)^\gamma \le C_k' \nu(v)$.
-/

@[expose] public section

open Real Filter Set
open scoped ENNReal ContDiff RealInnerProductSpace SchwartzMap

namespace MeasureTheory

section CollisionFreq

/-- Linearized Boltzmann collision frequency
$\nu(v) = c_b \int_{\mathbb{R}^d} \lVert v - v_* \rVert^\gamma \mathcal{M}(v_*) \, dv_*$. -/
noncomputable def guoCollisionFreq (d : ℕ) (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  gradCutoffConst d b *
    ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * standardMaxwellian d vStar

lemma guoCollisionFreq_def (d : ℕ) (γ : ℝ) (b : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    guoCollisionFreq d γ b v =
      gradCutoffConst d b *
        ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * standardMaxwellian d vStar := rfl

private lemma norm_sub_rpow_le_prod {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (v vStar : EuclideanSpace ℝ (Fin d)) :
    ‖v - vStar‖ ^ γ ≤ (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ := by
  have hle : ‖v - vStar‖ ≤ (1 + ‖v‖) * (1 + ‖vStar‖) := by
    calc ‖v - vStar‖ ≤ ‖v‖ + ‖vStar‖ := norm_sub_le v vStar
      _ ≤ 1 + ‖v‖ + ‖vStar‖ + ‖v‖ * ‖vStar‖ := by
        nlinarith [norm_nonneg v, norm_nonneg vStar]
      _ = (1 + ‖v‖) * (1 + ‖vStar‖) := by ring
  calc ‖v - vStar‖ ^ γ ≤ ((1 + ‖v‖) * (1 + ‖vStar‖)) ^ γ :=
        Real.rpow_le_rpow (norm_nonneg _) hle hγ₀
    _ = (1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ :=
        Real.mul_rpow (by positivity) (by positivity)

private lemma integrable_one_add_norm_rpow_mul_maxwellian {d : ℕ} {γ : ℝ}
    (hγ₁ : γ ≤ 1) :
    Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar) volume := by
  have h1 : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖vStar‖ ^ 2) ^ (1 : ℝ) * standardMaxwellian d vStar) volume :=
    integrable_rpow_norm_standardMaxwellian d 1
  have h2 : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      2 * ((1 + ‖vStar‖ ^ 2) ^ (1 : ℝ) * standardMaxwellian d vStar)) volume := h1.const_mul 2
  have hmeas : Continuous (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar) :=
    ((continuous_const.add continuous_norm).rpow_const (fun vStar ↦
      Or.inl (by dsimp; positivity))).mul (contDiff_standardMaxwellian d).continuous
  refine h2.mono' hmeas.aestronglyMeasurable (.of_forall fun vStar ↦ ?_)
  have hMnn : 0 ≤ standardMaxwellian d vStar :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) hMnn)]
  have hr1 : (1 + ‖vStar‖) ^ γ ≤ 1 + ‖vStar‖ := by
    calc (1 + ‖vStar‖) ^ γ ≤ (1 + ‖vStar‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg vStar]) hγ₁
      _ = 1 + ‖vStar‖ := Real.rpow_one _
  have hr2 : 1 + ‖vStar‖ ≤ 2 * (1 + ‖vStar‖ ^ 2) ^ (1 : ℝ) := by
    rw [Real.rpow_one]
    nlinarith [sq_nonneg (‖vStar‖ - 1)]
  exact (mul_le_mul_of_nonneg_right (hr1.trans hr2) hMnn).trans_eq (by ring)

lemma integrable_norm_sub_rpow_mul_maxwellian {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * standardMaxwellian d vStar) volume := by
  have hdom : Integrable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar)) volume :=
    (integrable_one_add_norm_rpow_mul_maxwellian hγ₁).const_mul ((1 + ‖v‖) ^ γ)
  have hmeas : Measurable (fun vStar : EuclideanSpace ℝ (Fin d) ↦
      ‖v - vStar‖ ^ γ * standardMaxwellian d vStar) :=
    ((continuous_const.sub continuous_id).norm.measurable.pow_const γ).mul
      (contDiff_standardMaxwellian d).continuous.measurable
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun vStar ↦ ?_)
  have hMnn : 0 ≤ standardMaxwellian d vStar :=
    (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hMnn)]
  calc ‖v - vStar‖ ^ γ * standardMaxwellian d vStar
      ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * standardMaxwellian d vStar :=
        mul_le_mul_of_nonneg_right (norm_sub_rpow_le_prod hγ₀ v vStar) hMnn
    _ = (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar) := by ring

lemma boltzmannLossInnerIntegrand_standardMaxwellian_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (boltzmannLossInnerIntegrand
        (gradCutoffKernel γ (symCutoffProfile b)) (standardMaxwellian d) v) volume ∧
      (∫ vStar, boltzmannLossInnerIntegrand
        (gradCutoffKernel γ (symCutoffProfile b)) (standardMaxwellian d) v vStar) =
        guoCollisionFreq d γ b v := by
  have hae : boltzmannLossInnerIntegrand
        (gradCutoffKernel γ (symCutoffProfile b)) (standardMaxwellian d) v =ᵐ[volume]
      fun vStar ↦ gradCutoffConst d b * (‖v - vStar‖ ^ γ * standardMaxwellian d vStar) := by
    filter_upwards [ae_ne_volume hd v] with vStar hv
    simp only [boltzmannLossInnerIntegrand_apply]
    rw [(boltzmannAngularIntegral_gradCutoffKernel_sym hd hb (sub_ne_zero.mpr (Ne.symm hv))).2]
    ring
  have hint0 := (integrable_norm_sub_rpow_mul_maxwellian hγ₀ hγ₁ v).const_mul (gradCutoffConst d b)
  refine ⟨hint0.congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_const_mul, guoCollisionFreq_def]

lemma boltzmannLossOp_standardMaxwellian_eq {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b)
    (v : EuclideanSpace ℝ (Fin d)) :
    boltzmannLossOp (gradCutoffKernel γ (symCutoffProfile b)) (standardMaxwellian d) v =
      standardMaxwellian d v * guoCollisionFreq d γ b v := by
  rw [boltzmannLossOp_apply]
  congr 1
  simpa only [boltzmannLossInnerIntegrand_apply] using
    (boltzmannLossInnerIntegrand_standardMaxwellian_eq hd hγ₀ hγ₁ hb v).2

lemma guoCollisionFreq_eq_translation {d : ℕ} (γ : ℝ) (b : ℝ → ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    guoCollisionFreq d γ b v =
      gradCutoffConst d b *
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w) := by
  rw [guoCollisionFreq_def]
  congr 1
  rw [← integral_sub_left_eq_self (fun vStar ↦ ‖v - vStar‖ ^ γ * standardMaxwellian d vStar)
    volume v]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  simp [sub_sub_cancel]

private lemma setIntegral_maxwellian_pos_of_isOpen_nonempty {d : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsOpen s) (hne : s.Nonempty) :
    0 < ∫ vStar in s, standardMaxwellian d vStar := by
  have hint : IntegrableOn (standardMaxwellian d) s volume :=
    (integrable_standardMaxwellian d).integrableOn
  have hnn : ∀ᵐ v ∂volume.restrict s, 0 ≤ standardMaxwellian d v :=
    .of_forall fun v ↦ (globalMaxwellian_pos (u := 0) one_pos one_pos v).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (standardMaxwellian d) = Set.univ := by
    ext v
    exact iff_of_true (globalMaxwellian_pos (u := 0) one_pos one_pos v).ne' trivial
  rw [hsupp, Set.univ_inter]
  exact hs.measure_pos volume hne

theorem exists_guoCollisionFreq_bounds {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) :
    ∃ ν₀ ν₁ : ℝ, 0 < ν₀ ∧ ν₀ ≤ ν₁ ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      ν₀ * (1 + ‖v‖) ^ γ ≤ guoCollisionFreq d γ b v ∧
        guoCollisionFreq d γ b v ≤ ν₁ * (1 + ‖v‖) ^ γ := by
  have hcb : 0 < gradCutoffConst d b := gradCutoffConst_pos hd hb
  let I₁ : ℝ := ∫ vStar in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
    standardMaxwellian d vStar
  let S₂ : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4 \ Metric.closedBall 0 3
  let I₂ : ℝ := ∫ vStar in S₂, standardMaxwellian d vStar
  have hI₁ : 0 < I₁ :=
    setIntegral_maxwellian_pos_of_isOpen_nonempty Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self one_pos⟩
  have hS₂_open : IsOpen S₂ := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hS₂_ne : S₂.Nonempty := by
    let x₀ : EuclideanSpace ℝ (Fin d) := (7 / 2 : ℝ) • EuclideanSpace.single ⟨0, by omega⟩ 1
    refine ⟨x₀, ?_⟩
    have hx : ‖x₀‖ = 7 / 2 := by simp [x₀, norm_smul]
    simp only [S₂, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, hx]
    norm_num
  have hI₂ : 0 < I₂ := setIntegral_maxwellian_pos_of_isOpen_nonempty hS₂_open hS₂_ne
  let ν₀ : ℝ := gradCutoffConst d b * ((1 / 3 : ℝ) * min I₁ I₂)
  let ν₁_raw : ℝ := gradCutoffConst d b *
    ∫ vStar : EuclideanSpace ℝ (Fin d), (1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar
  let ν₁ : ℝ := max ν₀ ν₁_raw
  have hν₀ : 0 < ν₀ := mul_pos hcb (mul_pos (by norm_num) (lt_min hI₁ hI₂))
  refine ⟨ν₀, ν₁, hν₀, le_max_left _ _, fun v ↦ ⟨?_, ?_⟩⟩
  · have h_int_lb : (1 / 3 : ℝ) * min I₁ I₂ * (1 + ‖v‖) ^ γ ≤
        ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * standardMaxwellian d vStar := by
      have hint_full := integrable_norm_sub_rpow_mul_maxwellian hγ₀ hγ₁ v
      have hnn_full : ∀ vStar, 0 ≤ ‖v - vStar‖ ^ γ * standardMaxwellian d vStar := fun vStar ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
      rcases le_or_gt ‖v‖ 2 with hv2 | hv2
      · have hle3 : (1 + ‖v‖) ^ γ ≤ 3 := by
          calc (1 + ‖v‖) ^ γ ≤ (1 + ‖v‖) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg v]) hγ₁
            _ = 1 + ‖v‖ := Real.rpow_one _
            _ ≤ 3 := by linarith
        have hpt : ∀ vStar ∈ S₂,
            ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * standardMaxwellian d vStar ≤
              ‖v - vStar‖ ^ γ * standardMaxwellian d vStar := by
          intro vStar hvStar
          have hvStar3 : 3 < ‖vStar‖ := by
            simpa [S₂, Metric.mem_closedBall, dist_zero_right] using hvStar.2
          have hsub : 1 ≤ ‖v - vStar‖ := by
            have := norm_sub_norm_le vStar v
            rw [norm_sub_rev] at this
            linarith
          have hpow : 1 ≤ ‖v - vStar‖ ^ γ := Real.one_le_rpow hsub hγ₀
          have hMnn := (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
          refine mul_le_mul_of_nonneg_right ?_ hMnn
          linarith
        calc (1 / 3 : ℝ) * min I₁ I₂ * (1 + ‖v‖) ^ γ
            ≤ ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * I₂ := by
              have : min I₁ I₂ ≤ I₂ := min_le_right _ _
              nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖) γ]
          _ = ∫ vStar in S₂, ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * standardMaxwellian d vStar := by
              rw [integral_const_mul]
          _ ≤ ∫ vStar in S₂, ‖v - vStar‖ ^ γ * standardMaxwellian d vStar :=
              setIntegral_mono_on ((integrable_standardMaxwellian d).integrableOn.const_mul _)
                hint_full.integrableOn hS₂_open.measurableSet hpt
          _ ≤ ∫ vStar, ‖v - vStar‖ ^ γ * standardMaxwellian d vStar :=
              setIntegral_le_integral hint_full (.of_forall hnn_full)
      · have hpt : ∀ vStar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
            ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * standardMaxwellian d vStar ≤
              ‖v - vStar‖ ^ γ * standardMaxwellian d vStar := by
          intro vStar hvStar
          have hvStar1 : ‖vStar‖ < 1 := by
            simpa [Metric.mem_ball, dist_zero_right] using hvStar
          have hsub : (1 / 3 : ℝ) * (1 + ‖v‖) ≤ ‖v - vStar‖ := by
            have := norm_sub_norm_le v vStar
            linarith
          have hpow : ((1 / 3 : ℝ) * (1 + ‖v‖)) ^ γ ≤ ‖v - vStar‖ ^ γ :=
            Real.rpow_le_rpow (by positivity) hsub hγ₀
          have hpow2 : (1 / 3 : ℝ) * (1 + ‖v‖) ^ γ ≤ ((1 / 3 : ℝ) * (1 + ‖v‖)) ^ γ := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by positivity) γ)
            simpa [Real.rpow_one] using
              Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 3)
                (by norm_num) hγ₁
          exact mul_le_mul_of_nonneg_right (hpow2.trans hpow)
            (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
        calc (1 / 3 : ℝ) * min I₁ I₂ * (1 + ‖v‖) ^ γ
            ≤ ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * I₁ := by
              have : min I₁ I₂ ≤ I₁ := min_le_left _ _
              nlinarith [Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖v‖) γ]
          _ = ∫ vStar in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                ((1 / 3 : ℝ) * (1 + ‖v‖) ^ γ) * standardMaxwellian d vStar := by
              rw [integral_const_mul]
          _ ≤ ∫ vStar in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
                ‖v - vStar‖ ^ γ * standardMaxwellian d vStar :=
              setIntegral_mono_on ((integrable_standardMaxwellian d).integrableOn.const_mul _)
                hint_full.integrableOn measurableSet_ball hpt
          _ ≤ ∫ vStar, ‖v - vStar‖ ^ γ * standardMaxwellian d vStar :=
              setIntegral_le_integral hint_full (.of_forall hnn_full)
    rw [guoCollisionFreq_def]
    calc ν₀ * (1 + ‖v‖) ^ γ
        = gradCutoffConst d b * ((1 / 3 : ℝ) * min I₁ I₂ * (1 + ‖v‖) ^ γ) := by
          simp only [ν₀]; ring
      _ ≤ gradCutoffConst d b *
            ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * standardMaxwellian d vStar :=
          mul_le_mul_of_nonneg_left h_int_lb hcb.le
  · have hle_raw : guoCollisionFreq d γ b v ≤ ν₁_raw * (1 + ‖v‖) ^ γ := by
      rw [guoCollisionFreq_def]
      have h_int_ub : (∫ vStar : EuclideanSpace ℝ (Fin d),
            ‖v - vStar‖ ^ γ * standardMaxwellian d vStar) ≤
          (1 + ‖v‖) ^ γ * ∫ vStar : EuclideanSpace ℝ (Fin d),
            (1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar := by
        rw [← integral_const_mul]
        refine integral_mono (integrable_norm_sub_rpow_mul_maxwellian hγ₀ hγ₁ v)
          ((integrable_one_add_norm_rpow_mul_maxwellian hγ₁).const_mul _) fun vStar ↦ ?_
        have hMnn := (globalMaxwellian_pos (u := 0) one_pos one_pos vStar).le
        calc ‖v - vStar‖ ^ γ * standardMaxwellian d vStar
            ≤ ((1 + ‖v‖) ^ γ * (1 + ‖vStar‖) ^ γ) * standardMaxwellian d vStar :=
              mul_le_mul_of_nonneg_right (norm_sub_rpow_le_prod hγ₀ v vStar) hMnn
          _ = (1 + ‖v‖) ^ γ * ((1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar) := by ring
      calc gradCutoffConst d b *
            ∫ vStar : EuclideanSpace ℝ (Fin d), ‖v - vStar‖ ^ γ * standardMaxwellian d vStar
          ≤ gradCutoffConst d b * ((1 + ‖v‖) ^ γ * ∫ vStar : EuclideanSpace ℝ (Fin d),
              (1 + ‖vStar‖) ^ γ * standardMaxwellian d vStar) :=
            mul_le_mul_of_nonneg_left h_int_ub hcb.le
        _ = ν₁_raw * (1 + ‖v‖) ^ γ := by simp only [ν₁_raw]; ring
    exact hle_raw.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (by positivity) _))

private lemma exists_poly_decay_standardMaxwellian (d m k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d),
      (1 + ‖u‖) ^ m * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ ≤ C := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (1 / 2 : ℂ)) (by norm_num)
  obtain ⟨C₀, hC₀⟩ := g.decay' 0 k
  obtain ⟨Cm, hCm⟩ := g.decay' m k
  let c : ℝ := (2 * Real.pi) ^ (-(d : ℝ) / 2)
  have hc : 0 ≤ c := by positivity
  have heq : standardMaxwellian d =
      fun u ↦ c * Complex.reCLM (g u) := by
    ext u
    simp only [standardMaxwellian_apply, globalMaxwellian_apply, sub_zero, one_mul, mul_one,
      g, SchwartzMap.gaussian_apply, Complex.reCLM_apply, c]
    have hre : (-(1 / 2 : ℂ) * (‖u‖ : ℂ) ^ 2) = (((-‖u‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hre, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hcomp_deriv : ∀ u : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ ≤
        c * ‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖ := by
    intro u
    rw [heq]
    have hg_cd : ContDiff ℝ ∞ (g : EuclideanSpace ℝ (Fin d) → ℂ) := g.smooth'
    have hsm : (fun u ↦ c * Complex.reCLM (g u)) =
        (c • Complex.reCLM) ∘ (g : EuclideanSpace ℝ (Fin d) → ℂ) := rfl
    rw [hsm, (c • Complex.reCLM).iteratedFDeriv_comp_left hg_cd.contDiffAt (by simp)]
    refine ((c • Complex.reCLM).norm_compContinuousMultilinearMap_le _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖c • Complex.reCLM‖ = ‖c‖ * ‖Complex.reCLM‖ := norm_smul c Complex.reCLM
      _ ≤ c * 1 := by
        rw [Real.norm_of_nonneg hc]
        refine mul_le_mul_of_nonneg_left ?_ hc
        exact ContinuousLinearMap.opNorm_le_bound Complex.reCLM zero_le_one fun z ↦ by
          simpa using Complex.abs_re_le_norm z
      _ = c := mul_one c
  let C : ℝ := c * (2 ^ m * (max C₀ 0 + max Cm 0))
  refine ⟨C, by positivity, fun u ↦ ?_⟩
  have hpow : (1 + ‖u‖) ^ m ≤ 2 ^ m * (1 + ‖u‖ ^ m) := by
    have h1 : (1 + ‖u‖) ^ m ≤ (2 * max 1 ‖u‖) ^ m := by
      refine pow_le_pow_left₀ (by positivity) ?_ m
      linarith [le_max_left (1 : ℝ) ‖u‖, le_max_right (1 : ℝ) ‖u‖]
    rw [mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases le_total 1 ‖u‖ with hu | hu
    · rw [max_eq_right hu]; linarith [one_pow (M := ℝ) m]
    · rw [max_eq_left hu, one_pow]; linarith [pow_nonneg (norm_nonneg u) m]
  have hb0 : ‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ≤ max C₀ 0 := by
    have := hC₀ u
    simp only [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  have hbm : ‖u‖ ^ m * ‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖ ≤ max Cm 0 :=
    (hCm u).trans (le_max_left _ _)
  calc (1 + ‖u‖) ^ m * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖
      ≤ (2 ^ m * (1 + ‖u‖ ^ m)) *
          (c * ‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖) :=
        mul_le_mul hpow (hcomp_deriv u) (norm_nonneg _) (by positivity)
    _ = c * (2 ^ m * (‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖ +
          ‖u‖ ^ m * ‖iteratedFDeriv ℝ k (g : EuclideanSpace ℝ (Fin d) → ℂ) u‖)) := by ring
    _ ≤ c * (2 ^ m * (max C₀ 0 + max Cm 0)) := by gcongr

private lemma hasFTaylorSeriesUpToOn_maxwellian_sub {d : ℕ}
    (w : EuclideanSpace ℝ (Fin d)) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) ↦ standardMaxwellian d (v - w))
      (fun v i ↦ iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)) Set.univ := by
  let aff : EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ v - w
      linear := LinearMap.id
      map_vadd' := fun p v ↦ by simp [sub_eq_add_neg]; abel
      cont := by fun_prop }
  have h0 : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (standardMaxwellian d)
      (ftaylorSeries ℝ (standardMaxwellian d)) Set.univ :=
    ((contDiff_standardMaxwellian d).ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ)
  have h1 := h0.comp_continuousAffineMap aff
  have h2 : (fun v i ↦ (ftaylorSeries ℝ (standardMaxwellian d) (v - w) i).compContinuousLinearMap
      fun _ ↦ aff.contLinear) = fun v i ↦ iteratedFDeriv ℝ i (standardMaxwellian d) (v - w) := by
    ext v i x
    have haff : aff.contLinear = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      ext y; rfl
    simp [haff, ContinuousMultilinearMap.compContinuousLinearMap_apply, ftaylorSeries]
  change HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (fun v ↦ standardMaxwellian d (v - w))
    (fun v i ↦ (ftaylorSeries ℝ (standardMaxwellian d) (v - w) i).compContinuousLinearMap
      fun _ ↦ aff.contLinear) Set.univ at h1
  rw [h2] at h1
  exact h1

private lemma integrable_one_add_norm_inv_pow (d : ℕ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖u‖) ^ (-((d : ℝ) + 1))) volume := by
  have hlt : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (d : ℝ) + 1 := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact integrable_one_add_norm hlt

private lemma integrable_norm_rpow_one_add_inv_pow {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    Integrable
      (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ γ * (1 + ‖w‖) ^ (-(d + 2 : ℝ))) volume := by
  have h1 := integrable_one_add_norm_inv_pow d
  have hm : Measurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ‖w‖ ^ γ * (1 + ‖w‖) ^ (-(d + 2 : ℝ))) :=
    (continuous_norm.measurable.pow_const γ).mul
      ((continuous_const.add continuous_norm).measurable.pow_const _)
  refine h1.mono' hm.aestronglyMeasurable (.of_forall fun w ↦ ?_)
  have hrnn : 0 ≤ ‖w‖ ^ γ * (1 + ‖w‖) ^ (-(d + 2 : ℝ)) :=
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
  rw [Real.norm_of_nonneg hrnn]
  have hγ_le : ‖w‖ ^ γ ≤ 1 + ‖w‖ := by
    calc ‖w‖ ^ γ ≤ (1 + ‖w‖) ^ γ :=
          Real.rpow_le_rpow (norm_nonneg _) (by linarith) hγ₀
      _ ≤ (1 + ‖w‖) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg w]) hγ₁
      _ = 1 + ‖w‖ := Real.rpow_one _
  have hpow1 : (1 + ‖w‖) ^ (1 : ℝ) * (1 + ‖w‖) ^ (-(d + 2 : ℝ)) =
      (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1; ring
  calc ‖w‖ ^ γ * (1 + ‖w‖) ^ (-(d + 2 : ℝ))
      ≤ (1 + ‖w‖) ^ (1 : ℝ) * (1 + ‖w‖) ^ (-(d + 2 : ℝ)) := by
        rw [Real.rpow_one]
        exact mul_le_mul_of_nonneg_right hγ_le (Real.rpow_nonneg (by positivity) _)
    _ = (1 + ‖w‖) ^ (-((d : ℝ) + 1)) := hpow1

private lemma hasFTaylorSeriesUpToOn_rawFreq_ball {d : ℕ} {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {R : ℝ} (hR : 0 < R) :
    HasFTaylorSeriesUpToOn (⊤ : ℕ∞)
      (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w))
      (fun v i ↦ ∫ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ γ • iteratedFDeriv ℝ i (standardMaxwellian d) (v - w))
      (Metric.ball 0 R) := by
  let p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      FormalMultilinearSeries ℝ (EuclideanSpace ℝ (Fin d)) ℝ :=
    fun v w i ↦ ‖w‖ ^ γ • iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)
  have hC : ∀ i : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclideanSpace ℝ (Fin d),
      (1 + ‖u‖) ^ (d + 2) * ‖iteratedFDeriv ℝ i (standardMaxwellian d) u‖ ≤ C :=
    fun i ↦ exists_poly_decay_standardMaxwellian d (d + 2) i
  choose C hC_nn hC_le using hC
  let bound : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i w ↦ C i * (1 + R) ^ (d + 2) * (‖w‖ ^ γ * (1 + ‖w‖) ^ (-(d + 2 : ℝ)))
  refine hasFTaylorSeriesUpToOn_integral_of_le_bound (n := (⊤ : ℕ∞)) (bound := bound)
    Metric.isOpen_ball ?_ ?_ ?_ ?_
  · intro v _ i _
    have hc : Continuous (fun w : EuclideanSpace ℝ (Fin d) ↦
        ‖w‖ ^ γ • iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)) :=
      (continuous_norm.rpow_const (fun _ ↦ Or.inr hγ₀)).smul
        (((contDiff_standardMaxwellian d).continuous_iteratedFDeriv (by simp)).comp
          (continuous_const.sub continuous_id))
    exact hc.aestronglyMeasurable
  · refine .of_forall fun w v hv i _ ↦ ?_
    have hvR : ‖v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hv
    have htri : 1 + ‖w‖ ≤ (1 + R) * (1 + ‖v - w‖) := by
      calc 1 + ‖w‖ ≤ 1 + (‖v‖ + ‖v - w‖) := by
            have := norm_sub_le v (v - w)
            simpa [sub_sub_cancel] using this
        _ ≤ 1 + R + ‖v - w‖ := by linarith
        _ ≤ (1 + R) * (1 + ‖v - w‖) := by
            nlinarith [hR.le, norm_nonneg (v - w)]
    have hpow : (1 + ‖w‖) ^ (d + 2) ≤ (1 + R) ^ (d + 2) * (1 + ‖v - w‖) ^ (d + 2) := by
      calc (1 + ‖w‖) ^ (d + 2) ≤ ((1 + R) * (1 + ‖v - w‖)) ^ (d + 2) :=
            pow_le_pow_left₀ (by positivity) htri (d + 2)
        _ = (1 + R) ^ (d + 2) * (1 + ‖v - w‖) ^ (d + 2) := mul_pow _ _ _
    have hdiv : ‖iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)‖ ≤
        C i * (1 + R) ^ (d + 2) * (1 + ‖w‖) ^ (-(d + 2 : ℝ)) := by
      have hpos1 : (0 : ℝ) < (1 + ‖w‖) ^ (d + 2) := by positivity
      have hpos2 : (0 : ℝ) < (1 + ‖v - w‖) ^ (d + 2) := by positivity
      have hCi := hC_le i (v - w)
      have hinv : ((1 + ‖v - w‖) ^ (d + 2))⁻¹ ≤
          (1 + R) ^ (d + 2) * ((1 + ‖w‖) ^ (d + 2))⁻¹ := by
        rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hpos2]
        calc (1 : ℝ) = (1 + ‖w‖) ^ (d + 2) * ((1 + ‖w‖) ^ (d + 2))⁻¹ :=
              (mul_inv_cancel₀ hpos1.ne').symm
          _ ≤ ((1 + R) ^ (d + 2) * (1 + ‖v - w‖) ^ (d + 2)) * ((1 + ‖w‖) ^ (d + 2))⁻¹ :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = ((1 + R) ^ (d + 2) / (1 + ‖w‖) ^ (d + 2)) * (1 + ‖v - w‖) ^ (d + 2) := by ring
      have hrp : (1 + ‖w‖) ^ (-(d + 2 : ℝ)) = ((1 + ‖w‖) ^ (d + 2))⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]; norm_cast
      rw [hrp]
      calc ‖iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)‖
          ≤ C i * ((1 + ‖v - w‖) ^ (d + 2))⁻¹ := by
            rwa [le_mul_inv_iff₀ hpos2, mul_comm]
        _ ≤ C i * ((1 + R) ^ (d + 2) * ((1 + ‖w‖) ^ (d + 2))⁻¹) :=
            mul_le_mul_of_nonneg_left hinv (hC_nn i)
        _ = C i * (1 + R) ^ (d + 2) * ((1 + ‖w‖) ^ (d + 2))⁻¹ := by ring
    simp only [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) γ)]
    calc ‖w‖ ^ γ * ‖iteratedFDeriv ℝ i (standardMaxwellian d) (v - w)‖
        ≤ ‖w‖ ^ γ * (C i * (1 + R) ^ (d + 2) * (1 + ‖w‖) ^ (-(d + 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg (norm_nonneg w) γ)
      _ = bound i w := by simp only [bound]; ring
  · intro i _
    exact (integrable_norm_rpow_one_add_inv_pow hγ₀ hγ₁).const_mul _
  · refine .of_forall fun w ↦ ?_
    have hsm : (fun v ↦ ‖w‖ ^ γ * standardMaxwellian d (v - w)) =
        ((ContinuousLinearMap.mul ℝ ℝ) (‖w‖ ^ γ)) ∘
          (fun v ↦ standardMaxwellian d (v - w)) := rfl
    have hts := (hasFTaylorSeriesUpToOn_maxwellian_sub w).continuousLinearMap_comp
      ((ContinuousLinearMap.mul ℝ ℝ) (‖w‖ ^ γ))
    have hser : (fun v i ↦ ((ContinuousLinearMap.mul ℝ ℝ) (‖w‖ ^ γ)).compContinuousMultilinearMap
          (iteratedFDeriv ℝ i (standardMaxwellian d) (v - w))) =
        fun v i ↦ ‖w‖ ^ γ • iteratedFDeriv ℝ i (standardMaxwellian d) (v - w) := by
      ext v i x; simp [smul_eq_mul]
    rw [← hsm, hser] at hts
    exact hts.mono (Set.subset_univ _)

private lemma contDiff_rawFreq {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ContDiff ℝ ∞ (fun v : EuclideanSpace ℝ (Fin d) ↦
      ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w)) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  let R : ℝ := ‖v‖ + 1
  have hR : 0 < R := by positivity
  have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    simp [R, Metric.mem_ball, dist_zero_right]
  exact (hasFTaylorSeriesUpToOn_rawFreq_ball hγ₀ hγ₁ hR).contDiffOn.contDiffAt
    (Metric.isOpen_ball.mem_nhds hv)

theorem contDiff_guoCollisionFreq {d : ℕ} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (b : ℝ → ℝ) :
    ContDiff ℝ ∞ (guoCollisionFreq d γ b) := by
  have heq : guoCollisionFreq d γ b = fun v ↦
      gradCutoffConst d b *
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w) := by
    ext v; exact guoCollisionFreq_eq_translation γ b v
  rw [heq]
  exact contDiff_const.mul (contDiff_rawFreq hγ₀ hγ₁)

theorem norm_iteratedFDeriv_guoCollisionFreq_le {d : ℕ} (hd : 2 ≤ d)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {b : ℝ → ℝ} (hb : IsGradCutoffProfile d b) (k : ℕ) :
    ∃ C C' : ℝ, 0 ≤ C ∧ 0 ≤ C' ∧ ∀ v : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k (guoCollisionFreq d γ b) v‖ ≤ C * (1 + ‖v‖) ^ γ ∧
      ‖iteratedFDeriv ℝ k (guoCollisionFreq d γ b) v‖ ≤ C' * guoCollisionFreq d γ b v := by
  obtain ⟨Ck, hCk_nn, hCk_le⟩ := exists_poly_decay_standardMaxwellian d (d + 2) k
  obtain ⟨ν₀, _, hν₀_pos, _, hν_bounds⟩ := exists_guoCollisionFreq_bounds hd hγ₀ hγ₁ hb
  have hcb_nn : 0 ≤ gradCutoffConst d b := (gradCutoffConst_pos hd hb).le
  let I : ℝ := ∫ u : EuclideanSpace ℝ (Fin d),
    (1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖
  let C : ℝ := gradCutoffConst d b * max I 0
  let C' : ℝ := C / ν₀
  have hC_nn : 0 ≤ C := mul_nonneg hcb_nn (le_max_right _ _)
  have hC'_nn : 0 ≤ C' := div_nonneg hC_nn hν₀_pos.le
  refine ⟨C, C', hC_nn, hC'_nn, fun v ↦ ?_⟩
  let R : ℝ := ‖v‖ + 1
  have hR : 0 < R := by positivity
  have hv : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R := by
    simp [R, Metric.mem_ball, dist_zero_right]
  have ht := hasFTaylorSeriesUpToOn_rawFreq_ball (d := d) hγ₀ hγ₁ hR
  have heq_raw : iteratedFDeriv ℝ k (fun v : EuclideanSpace ℝ (Fin d) ↦
        ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w)) v =
      ∫ w : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w) := by
    rw [← iteratedFDerivWithin_of_isOpen k Metric.isOpen_ball hv]
    exact (ht.eq_iteratedFDerivWithin_of_uniqueDiffOn (by simp)
      Metric.isOpen_ball.uniqueDiffOn hv).symm
  have heq : iteratedFDeriv ℝ k (guoCollisionFreq d γ b) v =
      ((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b)).compContinuousMultilinearMap
        (∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)) := by
    have hfun : guoCollisionFreq d γ b =
        ((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b)) ∘
          (fun v : EuclideanSpace ℝ (Fin d) ↦
            ∫ w : EuclideanSpace ℝ (Fin d), ‖w‖ ^ γ * standardMaxwellian d (v - w)) := by
      ext y; exact guoCollisionFreq_eq_translation γ b y
    rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_left _
      ((contDiff_rawFreq hγ₀ hγ₁).contDiffAt) (by simp), heq_raw]
  have hint_prod : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) volume := by
    have hc : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) :=
      ((continuous_const.add continuous_norm).rpow_const (fun u ↦
        Or.inl (by dsimp; positivity))).mul
        ((contDiff_standardMaxwellian d).continuous_iteratedFDeriv (by simp)).norm
    refine ((integrable_one_add_norm_inv_pow d).const_mul Ck).mono' hc.aestronglyMeasurable
      (.of_forall fun u ↦ ?_)
    have hrnn : 0 ≤ (1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)
    rw [Real.norm_of_nonneg hrnn]
    have hγu : (1 + ‖u‖) ^ γ ≤ 1 + ‖u‖ := by
      calc (1 + ‖u‖) ^ γ ≤ (1 + ‖u‖) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg u]) hγ₁
        _ = 1 + ‖u‖ := Real.rpow_one _
    have hpos : (0 : ℝ) < (1 + ‖u‖) ^ (d + 2) := by positivity
    have hdec : ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ ≤
        Ck * (1 + ‖u‖) ^ (-(d + 2 : ℝ)) := by
      have hrp : (1 + ‖u‖) ^ (-(d + 2 : ℝ)) = ((1 + ‖u‖) ^ (d + 2))⁻¹ := by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_natCast]; norm_cast
      rw [hrp, le_mul_inv_iff₀ hpos, mul_comm]
      exact hCk_le u
    have hpow : (1 + ‖u‖) * (1 + ‖u‖) ^ (-(d + 2 : ℝ)) =
        (1 + ‖u‖) ^ (-((d : ℝ) + 1)) := by
      have h1u : 1 + ‖u‖ = (1 + ‖u‖) ^ (1 : ℝ) := (Real.rpow_one _).symm
      calc (1 + ‖u‖) * (1 + ‖u‖) ^ (-(d + 2 : ℝ))
          = (1 + ‖u‖) ^ (1 : ℝ) * (1 + ‖u‖) ^ (-(d + 2 : ℝ)) := by rw [← h1u]
        _ = (1 + ‖u‖) ^ (1 + -(d + 2 : ℝ)) :=
            (Real.rpow_add (by positivity : (0 : ℝ) < 1 + ‖u‖) 1 (-(d + 2 : ℝ))).symm
        _ = (1 + ‖u‖) ^ (-((d : ℝ) + 1)) := by congr 1; ring
    calc (1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖
        ≤ (1 + ‖u‖) * (Ck * (1 + ‖u‖) ^ (-(d + 2 : ℝ))) :=
          mul_le_mul hγu hdec (norm_nonneg _) (by positivity)
      _ = Ck * ((1 + ‖u‖) * (1 + ‖u‖) ^ (-(d + 2 : ℝ))) := by ring
      _ = Ck * (1 + ‖u‖) ^ (-((d : ℝ) + 1)) := by rw [hpow]
  have hnorm_le : ‖iteratedFDeriv ℝ k (guoCollisionFreq d γ b) v‖ ≤ C * (1 + ‖v‖) ^ γ := by
    rw [heq]
    have hclm : ‖((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b))‖ ≤ gradCutoffConst d b := by
      refine ContinuousLinearMap.opNorm_le_bound _ hcb_nn fun x ↦ ?_
      simp [abs_of_nonneg hcb_nn]
    have h0 : ‖((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b)).compContinuousMultilinearMap
          (∫ w : EuclideanSpace ℝ (Fin d),
            ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w))‖ ≤
        gradCutoffConst d b * ‖∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)‖ :=
      ((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b)).norm_compContinuousMultilinearMap_le _
        |>.trans (mul_le_mul_of_nonneg_right hclm (norm_nonneg _))
    have h1 : ‖∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)‖ ≤
        ∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      dsimp only
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg w) γ)]
    have h2 : (∫ w : EuclideanSpace ℝ (Fin d),
          ‖w‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)‖) =
        ∫ u : EuclideanSpace ℝ (Fin d),
          ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ := by
      rw [← integral_sub_left_eq_self
        (fun u ↦ ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) volume v]
      refine integral_congr_ae (.of_forall fun w ↦ ?_)
      simp [sub_sub_cancel]
    have hint_sub : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) volume := by
      have hc : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦
          ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) :=
        ((continuous_const.sub continuous_id).norm.rpow_const (fun _ ↦ Or.inr hγ₀)).mul
          ((contDiff_standardMaxwellian d).continuous_iteratedFDeriv (by simp)).norm
      refine (hint_prod.const_mul ((1 + ‖v‖) ^ γ)).mono' hc.aestronglyMeasurable
        (.of_forall fun u ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
      calc ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖u‖) ^ γ) * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_rpow_le_prod hγ₀ v u) (norm_nonneg _)
        _ = (1 + ‖v‖) ^ γ * ((1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) := by
            ring
    have h3 : (∫ u : EuclideanSpace ℝ (Fin d),
          ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) ≤
        (1 + ‖v‖) ^ γ * I := by
      rw [← integral_const_mul]
      refine integral_mono hint_sub (hint_prod.const_mul _) fun u ↦ ?_
      calc ‖v - u‖ ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖
          ≤ ((1 + ‖v‖) ^ γ * (1 + ‖u‖) ^ γ) * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_rpow_le_prod hγ₀ v u) (norm_nonneg _)
        _ = (1 + ‖v‖) ^ γ * ((1 + ‖u‖) ^ γ * ‖iteratedFDeriv ℝ k (standardMaxwellian d) u‖) := by
            ring
    calc ‖((ContinuousLinearMap.mul ℝ ℝ) (gradCutoffConst d b)).compContinuousMultilinearMap
            (∫ w : EuclideanSpace ℝ (Fin d),
              ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w))‖
        ≤ gradCutoffConst d b * ‖∫ w : EuclideanSpace ℝ (Fin d),
            ‖w‖ ^ γ • iteratedFDeriv ℝ k (standardMaxwellian d) (v - w)‖ := h0
      _ ≤ gradCutoffConst d b * ((1 + ‖v‖) ^ γ * I) :=
          mul_le_mul_of_nonneg_left (h1.trans (h2.symm ▸ h3)) hcb_nn
      _ ≤ gradCutoffConst d b * ((1 + ‖v‖) ^ γ * max I 0) := by
          gcongr; exact le_max_left _ _
      _ = C * (1 + ‖v‖) ^ γ := by simp only [C]; ring
  refine ⟨hnorm_le, ?_⟩
  have hlb := (hν_bounds v).1
  calc ‖iteratedFDeriv ℝ k (guoCollisionFreq d γ b) v‖
      ≤ C * (1 + ‖v‖) ^ γ := hnorm_le
    _ = C' * (ν₀ * (1 + ‖v‖) ^ γ) := by
        simp only [C']; field_simp [hν₀_pos.ne']
    _ ≤ C' * guoCollisionFreq d γ b v :=
        mul_le_mul_of_nonneg_left hlb hC'_nn

end CollisionFreq

end MeasureTheory
