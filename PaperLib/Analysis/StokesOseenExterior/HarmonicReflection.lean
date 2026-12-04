/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.StokesOseenExterior.HalfSpaceHarmonic
public import PaperLib.Analysis.StokesOseenExterior.WholeSpaceStokes
public import TauCeti.Analysis.Sobolev.Trace.Extension
public import TauCeti.Analysis.Sobolev.Trace.OddReflection
public import TauCeti.Analysis.Sobolev.Wkp.CompactSupport

import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.W1p.Mollification

/-!
# Harmonic Odd-Reflection Formula and Half-Space Sobolev Reflection Helpers

This module establishes:
1. The exact tangential Fourier formula for the odd-reflected Hessian multiplier
   $(\partial_a \partial_b \Delta^{-1}(E_{\mathrm{odd}} h))|_H$ acting on a harmonic
   $L^2(H)$ function $h$ with exponential tangential Fourier decay.
2. Half-space reflection, odd-symmetrization, and Sobolev mollification helpers
   (`lpOfNormalHalfSpaceL`, `oddTestFunHalf3`, `oddRefl_hess_sym`,
   `tendsto_gradient_mollify_half3`, `tendsto_hessian_mollify_half3`,
   `restr_extendByReflection_grad`, `restr_oddRefl_hess`) used by `HalfSpaceStokes`.

Main results:
- `harmonicLambda`, `norm_harmonicLambda_le_one`, `sum_sq_harmonicLambda`,
- `tangentialFourierL2_restrictH_hessianMultL2_extOddH`,
- `lpOfNormalHalfSpaceL`, `oddTestFunHalf3`, `oddRefl_hess_sym`.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module PaperLib.Analysis.Sobolev Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Laplacian LineDeriv
  NNReal Real SchwartzMap Topology

namespace TauCeti.PDE

section HarmonicOddReflection

/-- Algebraic tangential multiplier $\lambda_0(\xi') = 1$,
$\lambda_1(\xi') = -i\xi'_0/\|\xi'\|$, $\lambda_2(\xi') = -i\xi'_1/\|\xi'\|$. -/
def harmonicLambda (a : Fin 3) (ξ' : Euclid2) : ℂ :=
  match a with
  | 0 => 1
  | 1 => -(Complex.I * (ξ' 0 : ℂ) / (‖ξ'‖ : ℂ))
  | 2 => -(Complex.I * (ξ' 1 : ℂ) / (‖ξ'‖ : ℂ))

@[simp]
theorem harmonicLambda_zero (ξ' : Euclid2) : harmonicLambda 0 ξ' = 1 := by
  unfold harmonicLambda; rfl

theorem harmonicLambda_succ (m : Fin 2) (ξ' : Euclid2) :
    harmonicLambda m.succ ξ' = -(Complex.I * (ξ' m : ℂ) / (‖ξ'‖ : ℂ)) := by
  fin_cases m <;> simp [harmonicLambda]

theorem norm_harmonicLambda_le_one (a : Fin 3) (ξ' : Euclid2) :
    ‖harmonicLambda a ξ'‖ ≤ 1 := by
  match a with
  | 0 => simp [harmonicLambda]
  | 1 =>
    by_cases h0 : ξ' = 0
    · simp [harmonicLambda, h0]
    · simp only [harmonicLambda, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ξ')]
      exact (div_le_one (norm_pos_iff.2 h0)).2 (PiLp.norm_apply_le ξ' 0)
  | 2 =>
    by_cases h0 : ξ' = 0
    · simp [harmonicLambda, h0]
    · simp only [harmonicLambda, norm_neg, norm_div, norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg ξ')]
      exact (div_le_one (norm_pos_iff.2 h0)).2 (PiLp.norm_apply_le ξ' 1)

theorem sum_sq_harmonicLambda {ξ' : Euclid2} (hξ' : ξ' ≠ 0) :
    ∑ i : Fin 3, (harmonicLambda i ξ') ^ 2 = 0 := by
  have hnorm : (‖ξ'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ')
  have hsq : ((ξ' 0 : ℂ) ^ 2 + (ξ' 1 : ℂ) ^ 2) = (‖ξ'‖ : ℂ) ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (EuclideanSpace.norm_sq_eq ξ').symm
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Complex.ofReal_add,
      Complex.ofReal_pow] at h
    exact h
  simp only [Fin.sum_univ_three, harmonicLambda]
  field_simp [hnorm]
  linear_combination -hsq + ((ξ' 0 : ℂ) ^ 2 + (ξ' 1 : ℂ) ^ 2) * Complex.I_sq

private lemma fourier_const_mul (c : ℂ) (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ c * f t) ξ = c * 𝓕 f ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private lemma fourier_sub_of_integrable {f g : ℝ → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : ℝ) :
    𝓕 (fun t : ℝ ↦ f t - g t) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  have hchar : Continuous (fun t : ℝ ↦ (Real.fourierChar (-⟪t, ξ⟫_ℝ) : ℂ)) :=
    continuous_subtype_val.comp
      (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hf' : Integrable (fun t : ℝ ↦ Real.fourierChar (-⟪t, ξ⟫_ℝ) • f t) volume :=
    hf.norm.mono' (hchar.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  have hg' : Integrable (fun t : ℝ ↦ Real.fourierChar (-⟪t, ξ⟫_ℝ) • g t) volume :=
    hg.norm.mono' (hchar.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ by
        rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul])
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub hf' hg']
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

private lemma fourier_extOddH_of_exponential
    {h : Lp ℂ 2 (volume.restrict halfSpaceSet)} {c : Euclid2 → ℂ}
    (hc_meas : AEStronglyMeasurable c volume)
    (hc_eq : (tangentialFourierL2 (extZeroH 2 h) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) :
    (Lp.fourierTransformₗᵢ Half3 ℂ (extOddH 2 h) : Half3 → ℂ) =ᵐ[volume]
      fun ξ ↦ c ξ.snd *
        ((-4 * π * Complex.I * (ξ.fst : ℂ)) /
          ((2 * π * (‖ξ.snd‖ : ℂ)) ^ 2 + (2 * π * (ξ.fst : ℂ)) ^ 2)) := by
  let U : Half3 → ℂ := fun y ↦ c y.snd *
    ((if 0 < y.fst then (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) -
      (if 0 < -y.fst then (Real.exp (-(2 * π * ‖y.snd‖ * (-y.fst))) : ℂ) else 0))
  have hU_eq : (tangentialFourierL2 (extOddH 2 h) : Half3 → ℂ) =ᵐ[volume] U := by
    have hR_c :=
      (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp hc_eq
    filter_upwards [tangentialFourierL2_extOddH h, hc_eq, hR_c] with y hodd h1 h3
    rw [hodd, h1]
    simp only [Function.comp_apply] at h3
    rw [h3]
    have hrf1 : (normalReflection Euclid2 0 y).fst = -y.fst := by
      simp [normalReflection_apply]
    have hrf2 : (normalReflection Euclid2 0 y).snd = y.snd := by
      simp [normalReflection_apply]
    simp only [U, hrf1, hrf2]
    by_cases hp : 0 < y.fst <;> by_cases hn : 0 < -y.fst <;> simp [hp, hn]; ring
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ξ' ≠ 0 := ae_iff.2 (by simp)
  have hU_int : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      Integrable (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ'))) volume := by
    filter_upwards [hne0] with ξ' hξ'
    have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
    refine ((integrable_odd_exp_neg_mul_abs hk).const_mul (c ξ')).congr
      (Eventually.of_forall fun t ↦ ?_)
    simp only [U, WithLp.toLp_fst, WithLp.toLp_snd]
    rfl
  have hq₂ : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  have hF_slice : ∀ᵐ ξ ∂(volume : Measure Half3),
      𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst =
        c ξ.snd * ((-4 * π * Complex.I * (ξ.fst : ℂ)) /
          ((2 * π * (‖ξ.snd‖ : ℂ)) ^ 2 + (2 * π * (ξ.fst : ℂ)) ^ 2)) := by
    filter_upwards [hq₂.ae hne0] with ξ hξ'
    have hk : 0 < 2 * π * ‖ξ.snd‖ := by positivity
    have hfun : (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) =
        fun t ↦ c ξ.snd * ((if 0 < t then (Real.exp (-(2 * π * ‖ξ.snd‖ * t)) : ℂ) else 0) -
          (if 0 < -t then (Real.exp (-(2 * π * ‖ξ.snd‖ * (-t))) : ℂ) else 0)) := by
      ext t; simp only [U, WithLp.toLp_fst, WithLp.toLp_snd]
      rfl
    rw [hfun, fourier_const_mul, fourier_odd_exp_neg_abs hk]
    push_cast; rfl
  have hH2 : MemLp
      (fun ξ : Half3 ↦ 𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst) 2 volume := by
    have hbd_c := integrable_norm_sq_div_of_exponential
      (Lp.memLp (tangentialFourierL2 (extZeroH 2 h))) hc_eq
    have hmeas : AEStronglyMeasurable
        (fun ξ : Half3 ↦ c ξ.snd * ((-4 * π * Complex.I * (ξ.fst : ℂ)) /
          ((2 * π * (‖ξ.snd‖ : ℂ)) ^ 2 + (2 * π * (ξ.fst : ℂ)) ^ 2))) volume := by
      have hm_rat : Measurable (fun ξ : Half3 ↦
          (-4 * π * Complex.I * (ξ.fst : ℂ)) /
            ((2 * π * (‖ξ.snd‖ : ℂ)) ^ 2 + (2 * π * (ξ.fst : ℂ)) ^ 2)) := by
        have h1 : Measurable (fun ξ : Half3 ↦ ξ.fst) :=
          measurable_fst.comp measurableEmbedding_half3_ofLp.measurable
        have h2 : Measurable (fun ξ : Half3 ↦ ξ.snd) :=
          measurable_snd.comp measurableEmbedding_half3_ofLp.measurable
        fun_prop
      exact (hc_meas.comp_quasiMeasurePreserving hq₂).mul hm_rat.aestronglyMeasurable
    refine MemLp.ae_eq (EventuallyEq.symm hF_slice) ?_
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp).1 ?_
    have hcomp_eq : (fun z : ℝ × Euclid2 ↦
          ‖c (WithLp.toLp 2 z).snd * ((-4 * π * Complex.I * ((WithLp.toLp 2 z).fst : ℂ)) /
            ((2 * π * (‖(WithLp.toLp 2 z).snd‖ : ℂ)) ^ 2 +
              (2 * π * ((WithLp.toLp 2 z).fst : ℂ)) ^ 2))‖ ^ 2) =
        fun z ↦ ‖c z.2‖ ^ 2 *
          ((4 * π * z.1) ^ 2 / ((2 * π * ‖z.2‖) ^ 2 + (2 * π * z.1) ^ 2) ^ 2) := by
      ext ⟨t, ξ'⟩
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      have hden : ((2 * π * (‖ξ'‖ : ℂ)) ^ 2 + (2 * π * (t : ℂ)) ^ 2) =
          (((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      have hnum : ‖-4 * (π : ℂ) * Complex.I * (t : ℂ)‖ ^ 2 = (4 * π * t) ^ 2 := by
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
          Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos Real.pi_pos, mul_one, mul_pow, mul_pow, sq_abs]
        ring
      rw [norm_mul, norm_div, hden, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        mul_pow, div_pow, hnum]
    change Integrable (fun z : ℝ × Euclid2 ↦
        ‖c (WithLp.toLp 2 z).snd * ((-4 * π * Complex.I * ((WithLp.toLp 2 z).fst : ℂ)) /
          ((2 * π * (‖(WithLp.toLp 2 z).snd‖ : ℂ)) ^ 2 +
            (2 * π * ((WithLp.toLp 2 z).fst : ℂ)) ^ 2))‖ ^ 2) (volume.prod volume)
    rw [hcomp_eq]
    have hmeas_p : AEStronglyMeasurable (fun z : ℝ × Euclid2 ↦ ‖c z.2‖ ^ 2 *
        ((4 * π * z.1) ^ 2 / ((2 * π * ‖z.2‖) ^ 2 + (2 * π * z.1) ^ 2) ^ 2))
        (volume.prod volume) :=
      ((hmeas.norm.pow 2).comp_measurePreserving volume_preserving_half3_toLp).congr
        (Eventually.of_forall fun z ↦ congrFun hcomp_eq z)
    rw [integrable_prod_iff' hmeas_p]
    have hslice_int : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
        Integrable (fun t : ℝ ↦ ‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2)) volume ∧
        ∫ t : ℝ, ‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2) ≤
          4 * (‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) := by
      filter_upwards [hne0] with ξ' hξ'
      have hne : ‖ξ'‖ ≠ 0 := norm_ne_zero_iff.2 hξ'
      have hpi : π ≠ 0 := Real.pi_ne_zero
      have hdom : Integrable (fun t : ℝ ↦
          ‖c ξ'‖ ^ 2 * (4 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2))) volume := by
        have h1 : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
        have h2 := h1.comp_mul_left' (by positivity : (1 / ‖ξ'‖) ≠ 0)
        refine (h2.const_mul (‖c ξ'‖ ^ 2 / (π ^ 2 * ‖ξ'‖ ^ 2))).congr
          (Eventually.of_forall fun t ↦ ?_)
        field_simp [hne, hpi]; ring
      have hpt : ∀ t : ℝ, ‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2) ≤
          ‖c ξ'‖ ^ 2 * (4 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2)) := fun t ↦ by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have hd : 0 < (2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2 := by positivity
        rw [div_le_div_iff₀ (pow_pos hd 2) hd]
        nlinarith [sq_nonneg (2 * π * ‖ξ'‖)]
      have hc1 : Continuous (fun t : ℝ ↦ (4 * π * t) ^ 2) := by fun_prop
      have hc2 : Continuous (fun t : ℝ ↦ ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2) := by fun_prop
      have hc_t : Continuous (fun t : ℝ ↦ ‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2)) :=
        continuous_const.mul (hc1.div hc2 (fun t ↦ by positivity))
      have hint_t : Integrable (fun t : ℝ ↦ ‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2)) volume :=
        hdom.mono' hc_t.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (by positivity)]; exact hpt t)
      refine ⟨hint_t, ?_⟩
      have hdom_val : ∫ t : ℝ, ‖c ξ'‖ ^ 2 * (4 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2)) =
          4 * (‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) := by
        have hrew : (fun t : ℝ ↦ ‖c ξ'‖ ^ 2 * (4 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2))) =
            fun t ↦ (‖c ξ'‖ ^ 2 / (π ^ 2 * ‖ξ'‖ ^ 2)) * (1 + ((1 / ‖ξ'‖) * t) ^ 2)⁻¹ := by
          ext t; field_simp [hne, hpi]; ring
        rw [hrew, integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ (1 + u ^ 2)⁻¹)
          (1 / ‖ξ'‖), integral_univ_inv_one_add_sq,
          abs_of_pos (by positivity : 0 < (1 / ‖ξ'‖)⁻¹), smul_eq_mul]
        field_simp [hne, hpi]
      rw [← hdom_val]
      exact integral_mono hint_t hdom hpt
    refine ⟨hslice_int.mono fun ξ' h ↦ h.1, ?_⟩
    have hm_int : AEStronglyMeasurable
        (fun ξ' : Euclid2 ↦ ∫ t : ℝ, ‖‖c ξ'‖ ^ 2 *
          ((4 * π * t) ^ 2 / ((2 * π * ‖ξ'‖) ^ 2 + (2 * π * t) ^ 2) ^ 2)‖) volume :=
      (hmeas_p.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
    exact (hbd_c.const_mul 4).mono' hm_int
      (hslice_int.mono fun ξ' ⟨_, hle⟩ ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        refine (integral_congr_ae (Eventually.of_forall fun t ↦
          Real.norm_of_nonneg (by positivity))).le.trans hle)
  exact (fourier_eq_sliceNormalFourier_tangentialFourierL2 (extOddH 2 h) hU_eq hU_int hH2).trans
    hF_slice

private lemma integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-(a * |t|)) = 2 / a := by
  have hF := fourier_exp_neg_abs ha 0
  rw [Real.fourier_eq] at hF
  have hlhs : ∫ t : ℝ, Real.fourierChar (-⟪t, (0 : ℝ)⟫_ℝ) • (Real.exp (-(a * |t|)) : ℂ) =
      ((∫ t : ℝ, Real.exp (-(a * |t|)) : ℝ) : ℂ) := by
    simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul]
    exact Complex.ofRealCLM.integral_comp_comm (TauCeti.integrable_exp_neg_mul_abs ha)
  rw [hlhs] at hF
  have hrhs : (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (2 * (π : ℂ) * ((0 : ℝ) : ℂ)) ^ 2) =
      ((2 / a : ℝ) : ℂ) := by
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    push_cast
    field_simp [ha']
    ring
  rw [hrhs] at hF
  exact Complex.ofReal_injective hF

private lemma memLp_two_of_exp_bound {c : Euclid2 → ℂ} {U : Half3 → ℂ}
    (hc_meas : AEStronglyMeasurable c volume)
    (hc_int : Integrable (fun ξ' : Euclid2 ↦ ‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) volume)
    (hU_meas : AEStronglyMeasurable U volume)
    {C : ℝ}
    (hU_bd : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ∀ t : ℝ,
      ‖U (WithLp.toLp 2 (t, ξ'))‖ ≤
        C * ‖c ξ'‖ * (1 + 2 * π * ‖ξ'‖ * |t|) * Real.exp (-(2 * π * ‖ξ'‖ * |t|))) :
    MemLp U 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hU_meas]
  refine (volume_preserving_half3_toLp.integrable_comp_emb measurableEmbedding_half3_toLp).1 ?_
  have hmeas_p : AEStronglyMeasurable (fun z : ℝ × Euclid2 ↦ ‖U (WithLp.toLp 2 z)‖ ^ 2)
      (volume.prod volume) :=
    (hU_meas.norm.pow 2).comp_measurePreserving volume_preserving_half3_toLp
  let D : ℝ × Euclid2 → ℝ :=
    fun z ↦ 4 * C ^ 2 * ‖c z.2‖ ^ 2 * Real.exp (-(2 * π * ‖z.2‖ * |z.1|))
  have hD_meas : AEStronglyMeasurable D (volume.prod volume) := by
    have hc2 : AEStronglyMeasurable (fun z : ℝ × Euclid2 ↦ ‖c z.2‖ ^ 2) (volume.prod volume) :=
      (hc_meas.norm.pow 2).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have hexp : Measurable (fun z : ℝ × Euclid2 ↦ Real.exp (-(2 * π * ‖z.2‖ * |z.1|))) := by
      fun_prop
    exact (aestronglyMeasurable_const.mul hc2).mul hexp.aestronglyMeasurable
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ξ' ≠ 0 := ae_iff.2 (by simp)
  have hD_int : Integrable D (volume.prod volume) := by
    rw [integrable_prod_iff' hD_meas]
    have hslice : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
        Integrable (fun t : ℝ ↦ D (t, ξ')) volume ∧
        ∫ t : ℝ, ‖D (t, ξ')‖ = (16 * C ^ 2) * (‖c ξ'‖ ^ 2 / (4 * π * ‖ξ'‖)) := by
      filter_upwards [hne0] with ξ' hξ'
      have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
      have hint : Integrable (fun t : ℝ ↦ D (t, ξ')) volume :=
        (TauCeti.integrable_exp_neg_mul_abs hk).const_mul (4 * C ^ 2 * ‖c ξ'‖ ^ 2)
      refine ⟨hint, ?_⟩
      have hnorm_eq : (fun t : ℝ ↦ ‖D (t, ξ')‖) = fun t ↦ D (t, ξ') :=
        funext fun t ↦ Real.norm_of_nonneg (by positivity)
      rw [hnorm_eq]
      dsimp only [D]
      rw [integral_const_mul, integral_exp_neg_mul_abs hk]
      have hne : ‖ξ'‖ ≠ 0 := norm_ne_zero_iff.2 hξ'
      have hpi : π ≠ 0 := Real.pi_ne_zero
      field_simp [hne, hpi]
      ring
    refine ⟨hslice.mono fun _ h ↦ h.1, ?_⟩
    exact (hc_int.const_mul (16 * C ^ 2)).congr (hslice.mono fun _ h ↦ h.2.symm)
  refine hD_int.mono' hmeas_p ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hU_bd] with ⟨t, ξ'⟩ hbd
  change ‖‖U (WithLp.toLp 2 (t, ξ'))‖ ^ 2‖ ≤ D (t, ξ')
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set u : ℝ := 2 * π * ‖ξ'‖ * |t|
  have hu0 : 0 ≤ u := by positivity
  have hstep1 : 1 + u ≤ 2 * Real.exp (u / 2) := by
    have h1 := Real.add_one_le_exp (u / 2)
    linarith
  have hstep2 : ((1 + u) * Real.exp (-u)) ^ 2 ≤ 4 * Real.exp (-u) := by
    have hmul : (1 + u) * Real.exp (-u) ≤ 2 * Real.exp (-(u / 2)) := by
      calc (1 + u) * Real.exp (-u)
          ≤ (2 * Real.exp (u / 2)) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hstep1 (Real.exp_pos _).le
        _ = 2 * (Real.exp (u / 2) * Real.exp (-u)) := by ring
        _ = 2 * Real.exp (-(u / 2)) := by rw [← Real.exp_add]; congr 2; ring
    have hsq : ((1 + u) * Real.exp (-u)) ^ 2 ≤ (2 * Real.exp (-(u / 2))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    calc ((1 + u) * Real.exp (-u)) ^ 2
        ≤ (2 * Real.exp (-(u / 2))) ^ 2 := hsq
      _ = 4 * (Real.exp (-(u / 2)) * Real.exp (-(u / 2))) := by ring
      _ = 4 * Real.exp (-u) := by rw [← Real.exp_add]; congr 2; ring
  have hbd' := hbd t
  have hsqU : ‖U (WithLp.toLp 2 (t, ξ'))‖ ^ 2 ≤
      (C * ‖c ξ'‖) ^ 2 * ((1 + u) * Real.exp (-u)) ^ 2 := by
    calc ‖U (WithLp.toLp 2 (t, ξ'))‖ ^ 2
        ≤ (C * ‖c ξ'‖ * (1 + u) * Real.exp (-u)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hbd' 2
      _ = (C * ‖c ξ'‖) ^ 2 * ((1 + u) * Real.exp (-u)) ^ 2 := by ring
  calc ‖U (WithLp.toLp 2 (t, ξ'))‖ ^ 2
      ≤ (C * ‖c ξ'‖) ^ 2 * ((1 + u) * Real.exp (-u)) ^ 2 := hsqU
    _ ≤ (C * ‖c ξ'‖) ^ 2 * (4 * Real.exp (-u)) :=
        mul_le_mul_of_nonneg_left hstep2 (sq_nonneg _)
    _ = D (t, ξ') := by dsimp only [D, u]; ring

/-- Two-sided tangential Fourier profile of
`hessianMultL2 (half3Basis a) (half3Basis b) (extOddH h)` for a harmonic field $h$. -/
private def oddHessTangentialFun (c : Euclid2 → ℂ) (a b : Fin 3) (y : Half3) : ℂ :=
  let k : ℝ := 2 * π * ‖y.snd‖
  let t : ℝ := y.fst
  match a, b with
  | 0, 0 => c y.snd *
      (((if 0 < t then (Real.exp (-(k * t)) : ℂ) else 0) -
          (if 0 < -t then (Real.exp (-(k * (-t))) : ℂ) else 0)) -
        ((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 0, 1 => harmonicLambda 1 y.snd * c y.snd *
      ((2 : ℂ)⁻¹ * (Real.exp (-(k * |t|)) : ℂ) -
        ((k / 2 : ℝ) : ℂ) * ((|t| * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 0, 2 => harmonicLambda 2 y.snd * c y.snd *
      ((2 : ℂ)⁻¹ * (Real.exp (-(k * |t|)) : ℂ) -
        ((k / 2 : ℝ) : ℂ) * ((|t| * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 1, 0 => harmonicLambda 1 y.snd * c y.snd *
      ((2 : ℂ)⁻¹ * (Real.exp (-(k * |t|)) : ℂ) -
        ((k / 2 : ℝ) : ℂ) * ((|t| * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 2, 0 => harmonicLambda 2 y.snd * c y.snd *
      ((2 : ℂ)⁻¹ * (Real.exp (-(k * |t|)) : ℂ) -
        ((k / 2 : ℝ) : ℂ) * ((|t| * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 1, 1 => harmonicLambda 1 y.snd * harmonicLambda 1 y.snd * c y.snd *
      (-((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 1, 2 => harmonicLambda 1 y.snd * harmonicLambda 2 y.snd * c y.snd *
      (-((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 2, 1 => harmonicLambda 2 y.snd * harmonicLambda 1 y.snd * c y.snd *
      (-((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ))
  | 2, 2 => harmonicLambda 2 y.snd * harmonicLambda 2 y.snd * c y.snd *
      (-((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ))

private lemma oddHessTangentialFun_pos (c : Euclid2 → ℂ) (a b : Fin 3) {y : Half3}
    (hy : 0 < y.fst) :
    oddHessTangentialFun c a b y =
      ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda b y.snd else 0) +
        (if b = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
        (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
          harmonicLambda a y.snd * harmonicLambda b y.snd) *
        c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) := by
  have hnt : ¬(0 < -y.fst) := by linarith
  match a, b with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 =>
    simp only [oddHessTangentialFun, hy, hnt, ite_true, ite_false, sub_zero, abs_of_pos hy,
      harmonicLambda_zero, Fin.reduceEq]
    push_cast
    ring

private lemma fourier_oddHessTangentialFun (c : Euclid2 → ℂ) (a b : Fin 3)
    {ξ' : Euclid2} (hξ' : ξ' ≠ 0) (ξ₀ : ℝ) :
    𝓕 (fun t : ℝ ↦ oddHessTangentialFun c a b (WithLp.toLp 2 (t, ξ'))) ξ₀ =
      hessianSymbol (half3Basis a) (half3Basis b) (WithLp.toLp 2 (ξ₀, ξ')) *
        (c ξ' * ((-4 * π * Complex.I * (ξ₀ : ℂ)) /
          ((2 * π * (‖ξ'‖ : ℂ)) ^ 2 + (2 * π * (ξ₀ : ℂ)) ^ 2))) := by
  have hk_pos : 0 < 2 * π * ‖ξ'‖ := by positivity
  have hnorm_ne : (‖ξ'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ')
  have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hnorm3_sq : (‖WithLp.toLp 2 (ξ₀, ξ')‖ : ℝ) ^ 2 = ξ₀ ^ 2 + ‖ξ'‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hnorm3_ne : ((‖WithLp.toLp 2 (ξ₀, ξ')‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [hnorm3_sq]; exact Complex.ofReal_ne_zero.2 (by positivity)
  have hnorm3_ne' : ((ξ₀ : ℂ) ^ 2 + (‖ξ'‖ : ℂ) ^ 2) ≠ 0 := by
    simpa only [hnorm3_sq, Complex.ofReal_add, Complex.ofReal_pow] using hnorm3_ne
  have hD_eq : (2 * (π : ℂ) * (‖ξ'‖ : ℂ)) ^ 2 + (2 * (π : ℂ) * (ξ₀ : ℂ)) ^ 2 =
      4 * (π : ℂ) ^ 2 * ((ξ₀ : ℂ) ^ 2 + (‖ξ'‖ : ℂ) ^ 2) := by ring
  have hsym : ∀ d e : Fin 3,
      hessianSymbol (half3Basis d) (half3Basis e) (WithLp.toLp 2 (ξ₀, ξ')) =
        ((⟪WithLp.toLp 2 (ξ₀, ξ'), half3Basis d⟫_ℝ *
          ⟪WithLp.toLp 2 (ξ₀, ξ'), half3Basis e⟫_ℝ : ℝ) : ℂ) /
        (((ξ₀ ^ 2 + ‖ξ'‖ ^ 2 : ℝ) : ℂ)) := fun d e ↦ by
    rw [hessianSymbol_apply, hnorm3_sq]; push_cast; rfl
  have hint_e : Integrable (fun t : ℝ ↦ (Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp (TauCeti.integrable_exp_neg_mul_abs hk_pos)
  have hint_o := integrable_odd_exp_neg_mul_abs hk_pos
  have hint_a := integrable_abs_mul_exp_neg_mul_abs hk_pos
  have hint_m := integrable_mul_exp_neg_mul_abs hk_pos
  match a, b with
  | 0, 0 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 0 0 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ c ξ' * (((if 0 < t then (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) else 0) -
          (if 0 < -t then (Real.exp (-(2 * π * ‖ξ'‖ * (-t))) : ℂ) else 0)) -
          (((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ) *
            ((t * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ)) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]; rfl
    rw [hfun, fourier_const_mul, fourier_sub_of_integrable hint_o (hint_m.const_mul _),
      fourier_const_mul, fourier_odd_exp_neg_abs hk_pos, fourier_mul_exp_neg_abs hk_pos,
      hsym, inner_half3Basis_zero]
    simp only [WithLp.toLp_fst]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne]
    ring
  | 0, 1 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 0 1 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 1 ξ' * c ξ') *
          ((2 : ℂ)⁻¹ * (Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℂ) -
            (((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ) *
              ((|t| * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ)) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfun, fourier_const_mul,
      fourier_sub_of_integrable (hint_e.const_mul _) (hint_a.const_mul _),
      fourier_const_mul, fourier_const_mul, fourier_exp_neg_abs hk_pos,
      fourier_abs_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_zero, inner_half3Basis_one]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    ring
  | 0, 2 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 0 2 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 2 ξ' * c ξ') *
          ((2 : ℂ)⁻¹ * (Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℂ) -
            (((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ) *
              ((|t| * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ)) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfun, fourier_const_mul,
      fourier_sub_of_integrable (hint_e.const_mul _) (hint_a.const_mul _),
      fourier_const_mul, fourier_const_mul, fourier_exp_neg_abs hk_pos,
      fourier_abs_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_zero, inner_half3Basis_two]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    ring
  | 1, 0 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 1 0 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 1 ξ' * c ξ') *
          ((2 : ℂ)⁻¹ * (Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℂ) -
            (((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ) *
              ((|t| * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ)) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfun, fourier_const_mul,
      fourier_sub_of_integrable (hint_e.const_mul _) (hint_a.const_mul _),
      fourier_const_mul, fourier_const_mul, fourier_exp_neg_abs hk_pos,
      fourier_abs_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_one, inner_half3Basis_zero]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    ring
  | 1, 1 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 1 1 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 1 ξ' * harmonicLambda 1 ξ' * c ξ' *
          (-(((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ))) *
            ((t * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]; ring
    rw [hfun, fourier_const_mul, fourier_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_one]
    simp only [WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    rw [← sub_eq_zero]; ring_nf; simp only [Complex.I_sq]; ring
  | 1, 2 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 1 2 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 1 ξ' * harmonicLambda 2 ξ' * c ξ' *
          (-(((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ))) *
            ((t * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]; ring
    rw [hfun, fourier_const_mul, fourier_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_one,
      inner_half3Basis_two]
    simp only [WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    rw [← sub_eq_zero]; ring_nf; simp only [Complex.I_sq]; ring
  | 2, 0 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 2 0 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 2 ξ' * c ξ') *
          ((2 : ℂ)⁻¹ * (Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℂ) -
            (((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ) *
              ((|t| * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ)) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [hfun, fourier_const_mul,
      fourier_sub_of_integrable (hint_e.const_mul _) (hint_a.const_mul _),
      fourier_const_mul, fourier_const_mul, fourier_exp_neg_abs hk_pos,
      fourier_abs_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_two, inner_half3Basis_zero]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    ring
  | 2, 1 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 2 1 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 2 ξ' * harmonicLambda 1 ξ' * c ξ' *
          (-(((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ))) *
            ((t * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]; ring
    rw [hfun, fourier_const_mul, fourier_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_two,
      inner_half3Basis_one]
    simp only [WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    rw [← sub_eq_zero]; ring_nf; simp only [Complex.I_sq]; ring
  | 2, 2 =>
    have hfun : (fun t : ℝ ↦ oddHessTangentialFun c 2 2 (WithLp.toLp 2 (t, ξ'))) =
        fun t ↦ (harmonicLambda 2 ξ' * harmonicLambda 2 ξ' * c ξ' *
          (-(((2 * π * ‖ξ'‖) / 2 : ℝ) : ℂ))) *
            ((t * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) : ℝ) : ℂ) := by
      ext t; simp only [oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd]; ring
    rw [hfun, fourier_const_mul, fourier_mul_exp_neg_abs hk_pos, hsym, inner_half3Basis_two]
    simp only [WithLp.toLp_snd, harmonicLambda]
    push_cast
    rw [hD_eq]
    field_simp [hnorm3_ne', hpi_ne, hnorm_ne]
    rw [← sub_eq_zero]; ring_nf; simp only [Complex.I_sq]; ring

/-- Exact tangential Fourier transform of $(\partial_a \partial_b \Delta^{-1}
(E_{\mathrm{odd}} h))|_H$ for any harmonic $L^2(H)$ field $h$ with tangential exponential
profile $c(\xi') e^{-2\pi\|\xi'\|t}$. -/
theorem tangentialFourierL2_restrictH_hessianMultL2_extOddH
    {h : Lp ℂ 2 (volume.restrict halfSpaceSet)} {c : Euclid2 → ℂ}
    (hc_meas : AEStronglyMeasurable c volume)
    (hc_eq : (tangentialFourierL2 (extZeroH 2 h) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (a b : Fin 3) :
    (tangentialFourierL2 (extZeroH 2 (restrictH 2
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)))) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda b y.snd else 0) +
          (if b = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
          (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
            harmonicLambda a y.snd * harmonicLambda b y.snd) *
          c y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ)
      else 0 := by
  let U : Half3 → ℂ := oddHessTangentialFun c a b
  have hc_int := integrable_norm_sq_div_of_exponential
    (Lp.memLp (tangentialFourierL2 (extZeroH 2 h))) hc_eq
  have hq₂ : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  have hlam_m : ∀ d : Fin 3, Measurable (fun y : Half3 ↦ harmonicLambda d y.snd) := fun d ↦ by
    have h2 : Measurable (fun y : Half3 ↦ y.snd) :=
      measurable_snd.comp measurableEmbedding_half3_ofLp.measurable
    fin_cases d <;> dsimp only [harmonicLambda] <;> fun_prop
  have hU_meas : AEStronglyMeasurable U volume := by
    have h1 : Measurable (fun y : Half3 ↦ y.fst) :=
      measurable_fst.comp measurableEmbedding_half3_ofLp.measurable
    have h2 : Measurable (fun y : Half3 ↦ y.snd) :=
      measurable_snd.comp measurableEmbedding_half3_ofLp.measurable
    have hc_h : AEStronglyMeasurable (fun y : Half3 ↦ c y.snd) volume :=
      hc_meas.comp_quasiMeasurePreserving hq₂
    have hpos : Measurable (fun y : Half3 ↦
        if 0 < y.fst then (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage h1) (by fun_prop) measurable_const
    have hneg : Measurable (fun y : Half3 ↦
        if 0 < -y.fst then (Real.exp (-(2 * π * ‖y.snd‖ * (-y.fst))) : ℂ) else 0) :=
      Measurable.ite (measurableSet_Ioi.preimage h1.neg) (by fun_prop) measurable_const
    fin_cases a <;> fin_cases b <;> dsimp only [U, oddHessTangentialFun]
    · exact hc_h.mul ((hpos.sub hneg).sub (by fun_prop)).aestronglyMeasurable
    · exact ((hlam_m 1).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact ((hlam_m 2).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact ((hlam_m 1).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact (((hlam_m 1).mul (hlam_m 1)).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact (((hlam_m 1).mul (hlam_m 2)).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact ((hlam_m 2).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact (((hlam_m 2).mul (hlam_m 1)).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
    · exact (((hlam_m 2).mul (hlam_m 2)).aestronglyMeasurable.mul hc_h).mul
        (by fun_prop : Measurable _).aestronglyMeasurable
  have hU_bd : ∀ ξ' : Euclid2, ∀ t : ℝ,
      ‖U (WithLp.toLp 2 (t, ξ'))‖ ≤
        ‖c ξ'‖ * (1 + 2 * π * ‖ξ'‖ * |t|) * Real.exp (-(2 * π * ‖ξ'‖ * |t|)) := by
    intro ξ' t
    set k : ℝ := 2 * π * ‖ξ'‖
    have hk0 : 0 ≤ k := by positivity
    have hexp_nn : 0 ≤ Real.exp (-(k * |t|)) := (Real.exp_pos _).le
    have hkt_nn : 0 ≤ k * |t| := mul_nonneg hk0 (abs_nonneg t)
    have hodd_bd : ‖(if 0 < t then (Real.exp (-(k * t)) : ℂ) else 0) -
        (if 0 < -t then (Real.exp (-(k * (-t))) : ℂ) else 0)‖ ≤ Real.exp (-(k * |t|)) := by
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · have h1 : ¬0 < t := not_lt.2 ht.le
        have h2 : 0 < -t := neg_pos.2 ht
        simp only [h1, h2, ite_true, ite_false, zero_sub, norm_neg, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_neg ht, le_rfl]
      · simp [Real.exp_zero]
      · have h2 : ¬0 < -t := by linarith
        simp only [ht, h2, ite_true, ite_false, sub_zero, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, abs_of_pos ht, le_rfl]
    have htm_bd : ‖((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖ ≤
        (k * |t|) * Real.exp (-(k * |t|)) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ k / 2), abs_of_pos (Real.exp_pos _)]
      nlinarith
    have hta_bd : ‖((k / 2 : ℝ) : ℂ) * ((|t| * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖ ≤
        (k * |t|) * Real.exp (-(k * |t|)) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_abs, abs_of_nonneg (by positivity : 0 ≤ k / 2), abs_of_pos (Real.exp_pos _)]
      nlinarith
    have he_bd : ‖(2 : ℂ)⁻¹ * (Real.exp (-(k * |t|)) : ℂ)‖ ≤ Real.exp (-(k * |t|)) := by
      simp only [norm_mul, norm_inv, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hexp_nn]
      linarith
    have hlam_bd : ∀ d : Fin 3, ‖harmonicLambda d ξ'‖ ≤ 1 := fun d ↦ norm_harmonicLambda_le_one d ξ'
    fin_cases a <;> fin_cases b <;>
      simp only [U, oddHessTangentialFun, WithLp.toLp_fst, WithLp.toLp_snd, norm_mul, norm_neg]
    · calc ‖c ξ'‖ * ‖_‖
          ≤ ‖c ξ'‖ * (Real.exp (-(k * |t|)) + (k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr; exact (norm_sub_le _ _).trans (add_le_add hodd_bd htm_bd)
        _ = ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by ring
    · calc ‖harmonicLambda 1 ξ'‖ * ‖c ξ'‖ * ‖_‖
          ≤ 1 * ‖c ξ'‖ * (Real.exp (-(k * |t|)) + (k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr
            · exact hlam_bd 1
            · exact (norm_sub_le _ _).trans (add_le_add he_bd hta_bd)
        _ = ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by ring
    · calc ‖harmonicLambda 2 ξ'‖ * ‖c ξ'‖ * ‖_‖
          ≤ 1 * ‖c ξ'‖ * (Real.exp (-(k * |t|)) + (k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr
            · exact hlam_bd 2
            · exact (norm_sub_le _ _).trans (add_le_add he_bd hta_bd)
        _ = ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by ring
    · calc ‖harmonicLambda 1 ξ'‖ * ‖c ξ'‖ * ‖_‖
          ≤ 1 * ‖c ξ'‖ * (Real.exp (-(k * |t|)) + (k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr
            · exact hlam_bd 1
            · exact (norm_sub_le _ _).trans (add_le_add he_bd hta_bd)
        _ = ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by ring
    · rw [← norm_mul ((k / 2 : ℝ) : ℂ)]
      calc ‖harmonicLambda 1 ξ'‖ * ‖harmonicLambda 1 ξ'‖ * ‖c ξ'‖ *
            ‖((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖
          ≤ 1 * 1 * ‖c ξ'‖ * ((k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr <;> exact hlam_bd 1
        _ ≤ ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by
            nlinarith [norm_nonneg (c ξ')]
    · rw [← norm_mul ((k / 2 : ℝ) : ℂ)]
      calc ‖harmonicLambda 1 ξ'‖ * ‖harmonicLambda 2 ξ'‖ * ‖c ξ'‖ *
            ‖((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖
          ≤ 1 * 1 * ‖c ξ'‖ * ((k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr <;> first | exact hlam_bd 1 | exact hlam_bd 2
        _ ≤ ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by
            nlinarith [norm_nonneg (c ξ')]
    · calc ‖harmonicLambda 2 ξ'‖ * ‖c ξ'‖ * ‖_‖
          ≤ 1 * ‖c ξ'‖ * (Real.exp (-(k * |t|)) + (k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr
            · exact hlam_bd 2
            · exact (norm_sub_le _ _).trans (add_le_add he_bd hta_bd)
        _ = ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by ring
    · rw [← norm_mul ((k / 2 : ℝ) : ℂ)]
      calc ‖harmonicLambda 2 ξ'‖ * ‖harmonicLambda 1 ξ'‖ * ‖c ξ'‖ *
            ‖((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖
          ≤ 1 * 1 * ‖c ξ'‖ * ((k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr <;> first | exact hlam_bd 2 | exact hlam_bd 1
        _ ≤ ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by
            nlinarith [norm_nonneg (c ξ')]
    · rw [← norm_mul ((k / 2 : ℝ) : ℂ)]
      calc ‖harmonicLambda 2 ξ'‖ * ‖harmonicLambda 2 ξ'‖ * ‖c ξ'‖ *
            ‖((k / 2 : ℝ) : ℂ) * ((t * Real.exp (-(k * |t|)) : ℝ) : ℂ)‖
          ≤ 1 * 1 * ‖c ξ'‖ * ((k * |t|) * Real.exp (-(k * |t|))) := by
            gcongr <;> exact hlam_bd 2
        _ ≤ ‖c ξ'‖ * (1 + k * |t|) * Real.exp (-(k * |t|)) := by
            nlinarith [norm_nonneg (c ξ')]
  have hU2 : MemLp U 2 volume :=
    memLp_two_of_exp_bound (C := 1) hc_meas hc_int hU_meas
      (Eventually.of_forall fun ξ' t ↦ by simpa only [one_mul] using hU_bd ξ' t)
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ξ' ≠ 0 := ae_iff.2 (by simp)
  have hU_int : ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      Integrable (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ'))) volume := by
    filter_upwards [hne0] with ξ' hξ'
    have hk : 0 < 2 * π * ‖ξ'‖ := by positivity
    have h1 := Complex.ofRealCLM.integrable_comp (TauCeti.integrable_exp_neg_mul_abs hk)
    have h2 := integrable_odd_exp_neg_mul_abs hk
    have h3 := integrable_abs_mul_exp_neg_mul_abs hk
    have h4 := integrable_mul_exp_neg_mul_abs hk
    fin_cases a <;> fin_cases b <;> dsimp only [U, oddHessTangentialFun, WithLp.toLp_fst,
      WithLp.toLp_snd]
    · exact (h2.sub (h4.const_mul _)).const_mul _
    · exact ((h1.const_mul _).sub (h3.const_mul _)).const_mul _
    · exact ((h1.const_mul _).sub (h3.const_mul _)).const_mul _
    · exact ((h1.const_mul _).sub (h3.const_mul _)).const_mul _
    · exact (h4.const_mul _).const_mul _
    · exact (h4.const_mul _).const_mul _
    · exact ((h1.const_mul _).sub (h3.const_mul _)).const_mul _
    · exact (h4.const_mul _).const_mul _
    · exact (h4.const_mul _).const_mul _
  have hF_eq : (Lp.fourierTransformₗᵢ Half3 ℂ
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)) : Half3 → ℂ) =ᵐ[volume]
      fun ξ ↦ 𝓕 (fun t : ℝ ↦ U (WithLp.toLp 2 (t, ξ.snd))) ξ.fst := by
    have hmult : Lp.fourierTransformₗᵢ Half3 ℂ
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)) =
        hessianSymbolLp (half3Basis a) (half3Basis b) •
          Lp.fourierTransformₗᵢ Half3 ℂ (extOddH 2 h) := by
      rw [hessianMultL2_eq]
      exact Lp.fourier_fourierMultiplierCLM
        (hessianSymbolLp (half3Basis a) (half3Basis b)) (extOddH 2 h)
    have hF1 : (Lp.fourierTransformₗᵢ Half3 ℂ
          (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)) : Half3 → ℂ) =ᵐ[volume]
        ((hessianSymbolLp (half3Basis a) (half3Basis b) •
          Lp.fourierTransformₗᵢ Half3 ℂ (extOddH 2 h) :
            Lp ℂ 2 (volume : Measure Half3)) : Half3 → ℂ) :=
      EventuallyEq.of_eq (congrArg (fun g : Lp ℂ 2 volume ↦ (g : Half3 → ℂ)) hmult)
    filter_upwards [hF1, Lp.coeFn_lpSMul (r := 2)
        (hessianSymbolLp (half3Basis a) (half3Basis b))
        (Lp.fourierTransformₗᵢ Half3 ℂ (extOddH 2 h)),
      coeFn_hessianSymbolLp (half3Basis a) (half3Basis b),
      fourier_extOddH_of_exponential hc_meas hc_eq,
      hq₂.ae hne0]
      with ξ h1 h2 h3 h4 hξ'
    rw [h1, h2, Pi.smul_apply', h3, smul_eq_mul]
    have h4' : (Lp.fourierTransformₗᵢ Half3 ℂ (extOddH 2 h) : Half3 → ℂ) ξ =
        c ξ.snd * ((-4 * π * Complex.I * (ξ.fst : ℂ)) /
          ((2 * π * (‖ξ.snd‖ : ℂ)) ^ 2 + (2 * π * (ξ.fst : ℂ)) ^ 2)) := h4
    have hξeq : WithLp.toLp 2 (ξ.fst, ξ.snd) = ξ := rfl
    rw [h4', fourier_oddHessTangentialFun c a b hξ' ξ.fst, hξeq]
  have hTF := tangentialFourierL2_ae_eq_of_fourier_eq_sliceNormalFourier
    (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)) hU2 hU_int hF_eq
  filter_upwards [tangentialFourierL2_extZeroH_restrictH
      (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 h)), hTF] with y h1 h2
  rw [h1, h2]
  by_cases hy : 0 < y.fst
  · simp only [hy, ite_true, U, oddHessTangentialFun_pos c a b hy]
  · simp [hy]

end HarmonicOddReflection

/-! ### Half-Space Reflection, Odd Symmetrization, and Sobolev Mollification Helpers -/

section HalfSpaceReflectionSobolev

theorem halfSpaceSet_eq_normalHalfSpace :
    halfSpaceSet = (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
  ext y
  rw [mem_halfSpaceSet, SetLike.mem_coe, mem_normalHalfSpace]

theorem reflSign_apply_basis (a : Fin 3) :
    normalLinearReflection Euclid2 (half3Basis a) =
      (if a = 0 then (-1 : ℝ) else 1) • half3Basis a := by
  fin_cases a
  · apply (WithLp.ext_iff 2).2; apply Prod.ext <;>
      simp [half3Basis_zero, normalLinearReflection_apply]
  · apply (WithLp.ext_iff 2).2; apply Prod.ext <;>
      simp [half3Basis_one, normalLinearReflection_apply]
  · apply (WithLp.ext_iff 2).2; apply Prod.ext <;>
      simp [half3Basis_two, normalLinearReflection_apply]

theorem normalReflection_zero_eq (y : Half3) :
    normalReflection Euclid2 0 y = normalLinearReflection Euclid2 y := by
  apply (WithLp.ext_iff 2).2
  apply Prod.ext <;> simp [normalReflection_apply, normalLinearReflection_apply]

theorem reflCLM_apply (y : Half3) :
    (normalLinearReflection Euclid2).toContinuousLinearMap y = normalReflection Euclid2 0 y :=
  (normalReflection_zero_eq y).symm

private lemma notMem_normalHalfSpace_refl_of_mem_halfSpaceSet {y : Half3}
    (hy : y ∈ halfSpaceSet) :
    normalReflection Euclid2 0 y ∉ (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
  rw [← halfSpaceSet_eq_normalHalfSpace, mem_halfSpaceSet, normalReflection_apply]
  simp only [WithLp.toLp_fst]
  linarith [(mem_halfSpaceSet y).1 hy]

private def lpOfNormalHalfSpaceLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) :
    Lp F p (volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)) →ₗ[ℝ]
      Lp F p (volume.restrict halfSpaceSet) where
  toFun u := ((Lp.memLp u).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpace])).toLp u
  map_add' u v := by
    apply Lp.ext
    have hμ : (volume : Measure Half3).restrict halfSpaceSet ≤
        volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
      rw [halfSpaceSet_eq_normalHalfSpace]
    filter_upwards [((Lp.memLp (u + v)).mono_measure hμ).coeFn_toLp,
      ((Lp.memLp u).mono_measure hμ).coeFn_toLp, ((Lp.memLp v).mono_measure hμ).coeFn_toLp,
      Lp.coeFn_add (((Lp.memLp u).mono_measure hμ).toLp u)
        (((Lp.memLp v).mono_measure hμ).toLp v),
      (Lp.coeFn_add u v).filter_mono (ae_mono hμ)] with y h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' c u := by
    apply Lp.ext
    have hμ : (volume : Measure Half3).restrict halfSpaceSet ≤
        volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3) := by
      rw [halfSpaceSet_eq_normalHalfSpace]
    filter_upwards [((Lp.memLp (c • u)).mono_measure hμ).coeFn_toLp,
      ((Lp.memLp u).mono_measure hμ).coeFn_toLp,
      Lp.coeFn_smul c (((Lp.memLp u).mono_measure hμ).toLp u),
      (Lp.coeFn_smul c u).filter_mono (ae_mono hμ)] with y h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]

/-- Continuous linear conversion from $L^p(\mathrm{volume}|_{\mathrm{normalHalfSpace}\, 0})$ to
$L^p(\mathrm{volume}|_H)$ on `Half3`. -/
def lpOfNormalHalfSpaceL (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp F p (volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3)) →L[ℝ]
      Lp F p (volume.restrict halfSpaceSet) :=
  LinearMap.mkContinuous (lpOfNormalHalfSpaceLM F p) 1 fun u ↦ by
    have hu : MemLp (u : Half3 → F) p (volume.restrict halfSpaceSet) :=
      (Lp.memLp u).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpace])
    change ‖hu.toLp u‖ ≤ 1 * ‖u‖
    rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hu.coeFn_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top u)
      (eLpNorm_mono_measure _ (by rw [halfSpaceSet_eq_normalHalfSpace]))

@[simp]
theorem lpOfNormalHalfSpaceL_zero (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    lpOfNormalHalfSpaceL F p 0 = 0 :=
  map_zero _

theorem coeFn_lpOfNormalHalfSpaceL {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Lp F p (volume.restrict (normalHalfSpace (E := Euclid2) 0 : Set Half3))) :
    (lpOfNormalHalfSpaceL F p u : Half3 → F) =ᵐ[volume.restrict halfSpaceSet]
      (u : Half3 → F) := by
  change (((Lp.memLp u).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpace])).toLp u :
    Half3 → F) =ᵐ[volume.restrict halfSpaceSet] (u : Half3 → F)
  exact ((Lp.memLp u).mono_measure (by rw [halfSpaceSet_eq_normalHalfSpace])).coeFn_toLp

private def reflEquivHalf3 : Half3 ≃L[ℝ] Half3 :=
  (normalLinearReflection Euclid2).toContinuousLinearEquiv

/-- Odd symmetrization $\frac{1}{2}(\varphi(y) - \varphi(\rho(y)))$ of a test function on
`Half3` with respect to the normal reflection $\rho(y_0, y') = (-y_0, y')$. -/
def oddTestFunHalf3 (φ : 𝓓((⊤ : Opens Half3), ℝ)) : 𝓓((⊤ : Opens Half3), ℝ) :=
  (1 / 2 : ℝ) •
    (φ - ContinuousLinearEquiv.transportTestFunction reflEquivHalf3 (Set.mapsTo_univ _ _) φ)

@[simp]
theorem oddTestFunHalf3_apply (φ : 𝓓((⊤ : Opens Half3), ℝ)) (y : Half3) :
    oddTestFunHalf3 φ y = (1 / 2 : ℝ) * (φ y - φ (normalReflection Euclid2 0 y)) := by
  change (1 / 2 : ℝ) •
      (φ y - ContinuousLinearEquiv.transportTestFunction reflEquivHalf3
        (Set.mapsTo_univ _ _) φ y) = _
  rw [ContinuousLinearEquiv.transportTestFunction_apply, smul_eq_mul]
  have hsym : reflEquivHalf3.symm y = normalReflection Euclid2 0 y := by
    change (normalLinearReflection Euclid2).symm y = _
    rw [normalLinearReflection_symm, ← normalReflection_zero_eq]
  rw [hsym]

theorem testFunToSchwartzC_oddTestFunHalf3_odd (φ : 𝓓((⊤ : Opens Half3), ℝ)) (y : Half3) :
    testFunToSchwartzC (oddTestFunHalf3 φ) (normalReflection Euclid2 0 y) =
      -testFunToSchwartzC (oddTestFunHalf3 φ) y := by
  rw [testFunToSchwartzC_apply, testFunToSchwartzC_apply, oddTestFunHalf3_apply,
    oddTestFunHalf3_apply, normalReflection_normalReflection]
  push_cast
  ring

theorem secondLineDerivOp_oddTestFunHalf3 (φ : 𝓓((⊤ : Opens Half3), ℝ)) (a b : Fin 3)
    (y : Half3) :
    (∂_{half3Basis a} (∂_{half3Basis b} (testFunToSchwartzC (oddTestFunHalf3 φ)))) y =
      (2 : ℂ)⁻¹ *
        ((∂_{half3Basis a} (∂_{half3Basis b} (testFunToSchwartzC φ))) y -
          (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) *
            (∂_{half3Basis a} (∂_{half3Basis b} (testFunToSchwartzC φ)))
              (normalReflection Euclid2 0 y)) := by
  let ψ : 𝓢(Half3, ℂ) := testFunToSchwartzC φ
  let R : Half3 →L[ℝ] Half3 := (normalLinearReflection Euclid2).toContinuousLinearMap
  let sa : ℝ := if a = 0 then (-1 : ℝ) else 1
  let sb : ℝ := if b = 0 then (-1 : ℝ) else 1
  have hfun0 : (testFunToSchwartzC (oddTestFunHalf3 φ) : Half3 → ℂ) =
      fun x ↦ (2 : ℂ)⁻¹ * (ψ x - ψ (R x)) := by
    ext x
    rw [testFunToSchwartzC_apply, oddTestFunHalf3_apply, reflCLM_apply]
    simp only [ψ, testFunToSchwartzC_apply]
    push_cast
    ring
  have h1 : ∀ x : Half3,
      (∂_{half3Basis b} (testFunToSchwartzC (oddTestFunHalf3 φ))) x =
        (2 : ℂ)⁻¹ * ((∂_{half3Basis b} ψ) x - (sb : ℂ) * (∂_{half3Basis b} ψ) (R x)) := by
    intro x
    have hd : HasFDerivAt (fun z : Half3 ↦ (2 : ℂ)⁻¹ * (ψ z - ψ (R z)))
        ((2 : ℂ)⁻¹ • (fderiv ℝ (ψ : Half3 → ℂ) x -
          (fderiv ℝ (ψ : Half3 → ℂ) (R x)).comp R)) x := by
      have hd1 := ψ.differentiableAt (x := x) |>.hasFDerivAt
      have hd2 := (ψ.differentiableAt (x := R x)).hasFDerivAt.comp x R.hasFDerivAt
      exact (hd1.sub hd2).const_smul (2 : ℂ)⁻¹
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun0, hd.fderiv]
    simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    have hRb : R (half3Basis b) = sb • half3Basis b := reflSign_apply_basis b
    rw [hRb, map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
      ← SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul]
  have hfun1 : ((∂_{half3Basis b} (testFunToSchwartzC (oddTestFunHalf3 φ)) : 𝓢(Half3, ℂ)) :
      Half3 → ℂ) =
      fun x ↦ (2 : ℂ)⁻¹ * ((∂_{half3Basis b} ψ) x - (sb : ℂ) * (∂_{half3Basis b} ψ) (R x)) :=
    funext h1
  let dbψ : Half3 → ℂ := (∂_{half3Basis b} ψ : 𝓢(Half3, ℂ))
  have hd2 : HasFDerivAt
      (fun z : Half3 ↦ (2 : ℂ)⁻¹ * (dbψ z - (sb : ℂ) * dbψ (R z)))
      ((2 : ℂ)⁻¹ • (fderiv ℝ dbψ y - (sb : ℂ) • ((fderiv ℝ dbψ (R y)).comp R))) y := by
    have ha1 := (∂_{half3Basis b} ψ).differentiableAt (x := y) |>.hasFDerivAt
    have ha2 :=
      ((∂_{half3Basis b} ψ).differentiableAt (x := R y)).hasFDerivAt.comp y R.hasFDerivAt
    exact (ha1.sub (ha2.const_smul (sb : ℂ))).const_smul (2 : ℂ)⁻¹
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun1, hd2.fderiv]
  simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hRa : R (half3Basis a) = sa • half3Basis a := reflSign_apply_basis a
  rw [hRa, map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, Complex.real_smul, reflCLM_apply]
  push_cast
  ring

private lemma oddRefl_sym_lp {p : ℝ≥0∞} [Fact (1 ≤ p)] {s : ℂ} (hs : s * s = 1)
    (f : Lp ℂ p (volume : Measure Half3)) {g : Half3 → ℂ}
    (hf : (f : Half3 → ℂ) =ᵐ[volume] fun y ↦ g y - s * g (normalReflection Euclid2 0 y)) :
    (2 : ℂ)⁻¹ • (f - s • (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap f) = f := by
  let R_Lp : Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap
  have hcomp : (R_Lp f : Half3 → ℂ) =ᵐ[volume] (f : Half3 → ℂ) ∘ (normalReflection Euclid2 0) :=
    Lp.coeFn_compMeasurePreserving f (measurePreserving_normalReflection (E := Euclid2) 0)
  have hfρ :=
    (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp hf
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (f - s • R_Lp f),
    Lp.coeFn_sub f (s • R_Lp f), Lp.coeFn_smul s (R_Lp f), hcomp, hf, hfρ]
    with y h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Function.comp_apply]
  simp only [Function.comp_apply, normalReflection_normalReflection] at h6
  rw [h5, h6, smul_eq_mul, smul_eq_mul]
  have hkey : g y - s * g (normalReflection Euclid2 0 y) -
      s * (g (normalReflection Euclid2 0 y) - s * g y) =
      2 * (g y - s * g (normalReflection Euclid2 0 y)) := by
    linear_combination g y * hs
  rw [hkey]
  ring

theorem oddRefl_hess_sym {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp (volume : Measure Half3) (normalHalfSpace 0) p 2)
    (W : Wkp (volume : Measure Half3) ⊤ p 2)
    (hW_hess : Wkp.iteratedGradient 1 W =ᵐ[volume] fun y ↦
      (normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator (Wkp.iteratedGradient 1 u) y -
        (normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3) ∘L
          (normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator (Wkp.iteratedGradient 1 u)
            (normalReflection Euclid2 0 y) ∘L
          (normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3))
    (a b : Fin 3) :
    (2 : ℂ)⁻¹ •
      ((hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
          (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W)) -
        (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) •
          (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
            (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap
            ((hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
              (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W)))) =
      (hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W)) := by
  let sa : ℝ := if a = 0 then (-1 : ℝ) else 1
  let sb : ℝ := if b = 0 then (-1 : ℝ) else 1
  let s : ℂ := ((sa * sb : ℝ) : ℂ)
  have hs_sq : s * s = 1 := by
    have h1 : sa * sa = 1 := by fin_cases a <;> simp [sa]
    have h2 : sb * sb = 1 := by fin_cases b <;> simp [sb]
    simp only [s, ← Complex.ofReal_mul]
    have h3 : sa * sb * (sa * sb) = 1 := by linear_combination (sb * sb) * h1 + h2
    rw [h3, Complex.ofReal_one]
  have hconj : ∀ A : Half3 →L[ℝ] Half3,
      hessEntryC (half3Basis a) (half3Basis b)
        ((normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3) ∘L A ∘L
          (normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3)) =
      s * hessEntryC (half3Basis a) (half3Basis b) A := fun A ↦ by
    rw [hessEntryC_apply, hessEntryC_apply]
    change (⟪half3Basis b, normalLinearReflection Euclid2
        (A (normalLinearReflection Euclid2 (half3Basis a)))⟫_ℝ : ℂ) = _
    rw [← inner_normalLinearReflection_left_eq_right, reflSign_apply_basis a,
      reflSign_apply_basis b, map_smul, inner_smul_left, inner_smul_right]
    simp only [conj_trivial, Complex.ofReal_mul, s]
    ring
  let g : Half3 → ℂ := fun y ↦ hessEntryC (half3Basis a) (half3Basis b)
    ((normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator (Wkp.iteratedGradient 1 u) y)
  have hentry : (((hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W)) :
        Lp ℂ p (volume : Measure Half3)) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ g y - s * g (normalReflection Euclid2 0 y) := by
    filter_upwards [(hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W)),
      coeFn_lpOfTopL (Wkp.iteratedGradient 1 W), hW_hess] with y h1 h2 h3
    exact h1.trans ((congrArg (hessEntryC (half3Basis a) (half3Basis b)) (h2.trans h3)).trans
      (((hessEntryC (half3Basis a) (half3Basis b)).map_sub _ _).trans
        (congrArg (g y - ·) (hconj _))))
  exact oddRefl_sym_lp hs_sq _ hentry

theorem tendsto_gradient_mollify_half3 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {phi : ℕ → ContDiffBump (0 : Half3)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0))
    (P : W1p (volume : Measure Half3) ⊤ p) (χ : ℕ → 𝓓((⊤ : Opens Half3), ℝ))
    (hχ : ∀ n, W1p.ofTestFunctionₗ volume ⊤ p (χ n) = W1p.normedBumpL hpt (phi n) P) :
    Tendsto (fun n ↦ W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n)))
      atTop (𝓝 (W1p.gradient P)) := by
  have h1 := ((W1p.gradientL (mu := volume) (Omega := (⊤ : Opens Half3))
    (p := p)).continuous.tendsto P).comp (W1p.tendsto_normedBumpL hpt hphi P)
  have h2 : Tendsto (fun n ↦ W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n)))
      atTop (𝓝 (W1p.gradientL P)) :=
    h1.congr fun n ↦ by
      change W1p.gradientL (W1p.normedBumpL hpt (phi n) P) = _
      rw [W1p.gradientL_apply, ← hχ n]
  exact W1p.gradientL_apply P ▸ h2

theorem tendsto_hessian_mollify_half3 {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ∞)
    {phi : ℕ → ContDiffBump (0 : Half3)}
    (hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0))
    (W : Wkp (volume : Measure Half3) ⊤ p 2) (ψ : ℕ → 𝓓((⊤ : Opens Half3), ℝ))
    (hψ : ∀ n, Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n) =
      Wkp.normedBumpL hpt (phi n) 2 W) :
    Tendsto (fun n ↦ Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n)))
      atTop (𝓝 (Wkp.iteratedGradient 1 W)) := by
  have h1 := ((Wkp.iteratedGradientL (mu := volume) (Omega := (⊤ : Opens Half3))
    (p := p) 1).continuous.tendsto W).comp (Wkp.tendsto_normedBumpL hpt hphi 2 W)
  have h2 : Tendsto (fun n ↦ Wkp.iteratedGradient 1
      (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n)))
      atTop (𝓝 (Wkp.iteratedGradientL 1 W)) :=
    h1.congr fun n ↦ by
      change Wkp.iteratedGradientL 1 (Wkp.normedBumpL hpt (phi n) 2 W) = _
      rw [Wkp.iteratedGradientL_apply, ← hψ n]
  exact Wkp.iteratedGradientL_apply 1 W ▸ h2

theorem restr_extendByReflection_grad {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (pr : W1p (volume : Measure Half3) (normalHalfSpace 0) p) (a : Fin 3) :
    restrictH p ((gradEntryC (half3Basis a)).compLpL p volume
        (lpOfTopL Half3 Half3 p (W1p.gradient (W1p.extendByReflectionL 0 pr)))) =
      (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL Half3 p (W1p.gradient pr)) := by
  apply Lp.ext
  filter_upwards [coeFn_restrictH (p := p) _,
    ae_restrict_of_ae ((gradEntryC (half3Basis a)).coeFn_compLpL
      (lpOfTopL Half3 Half3 p (W1p.gradient (W1p.extendByReflectionL 0 pr)))),
    ae_restrict_of_ae (coeFn_lpOfTopL (W1p.gradient (W1p.extendByReflectionL 0 pr))),
    ae_restrict_of_ae (W1p.gradient_extendByReflectionL_ae 0 pr),
    (gradEntryC (half3Basis a)).coeFn_compLpL (lpOfNormalHalfSpaceL Half3 p (W1p.gradient pr)),
    coeFn_lpOfNormalHalfSpaceL (W1p.gradient pr),
    ae_restrict_mem measurableSet_halfSpaceSet] with y h1 h2 h3 h4 h5 h6 hy
  have h4' : (W1p.gradient (W1p.extendByReflectionL 0 pr) : Half3 → Half3) y =
      (W1p.gradient pr : Half3 → Half3) y := by
    rw [h4, indicator_of_mem (halfSpaceSet_eq_normalHalfSpace ▸ hy),
      indicator_of_notMem (notMem_normalHalfSpace_refl_of_mem_halfSpaceSet hy),
      map_zero, add_zero]
  exact h1.trans (h2.trans
    ((congrArg (gradEntryC (half3Basis a)) (h3.trans (h4'.trans h6.symm))).trans h5.symm))

theorem restr_oddRefl_hess {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : Wkp (volume : Measure Half3) (normalHalfSpace 0) p 2)
    (W : Wkp (volume : Measure Half3) ⊤ p 2)
    (hW_hess : Wkp.iteratedGradient 1 W =ᵐ[volume] fun y ↦
      (normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator (Wkp.iteratedGradient 1 u) y -
        (normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3) ∘L
          (normalHalfSpace (E := Euclid2) 0 : Set Half3).indicator (Wkp.iteratedGradient 1 u)
            (normalReflection Euclid2 0 y) ∘L
          (normalLinearReflection Euclid2 : Half3 →L[ℝ] Half3)) (a b : Fin 3) :
    restrictH p ((hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W))) =
      (hessEntryC (half3Basis a) (half3Basis b)).compLpL p (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 u)) := by
  apply Lp.ext
  filter_upwards [coeFn_restrictH (p := p) _,
    ae_restrict_of_ae ((hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL
      (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 W))),
    ae_restrict_of_ae (coeFn_lpOfTopL (Wkp.iteratedGradient 1 W)),
    ae_restrict_of_ae hW_hess,
    (hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL
      (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 u)),
    coeFn_lpOfNormalHalfSpaceL (Wkp.iteratedGradient 1 u),
    ae_restrict_mem measurableSet_halfSpaceSet] with y h1 h2 h3 h4 h5 h6 hy
  have h4' : (Wkp.iteratedGradient 1 W : Half3 → (Half3 →L[ℝ] Half3)) y =
      (Wkp.iteratedGradient 1 u : Half3 → (Half3 →L[ℝ] Half3)) y := by
    rw [h4, indicator_of_mem (halfSpaceSet_eq_normalHalfSpace ▸ hy),
      indicator_of_notMem (notMem_normalHalfSpace_refl_of_mem_halfSpaceSet hy)]
    ext v; simp
  exact h1.trans (h2.trans ((congrArg (hessEntryC (half3Basis a) (half3Basis b))
    (h3.trans (h4'.trans h6.symm))).trans h5.symm))

end HalfSpaceReflectionSobolev

end TauCeti.PDE
