module

public import PaperLib.Probability.Diffusion.FeynmanKacGenerator

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.Martingale.MaximalInequality.Basic

/-!
# Shift-Scale Semigroup Propagation, Singular Feynman–Kac Identity, and Hard-Set Non-Exponentiality

This module develops the semigroup propagation, singular occupation-penalty approximation,
extremum sign constraints, hard-set `δ₀` reduction, and 1D Brownian non-exponentiality theorems
on `Euc(d) = EuclideanSpace ℝ (Fin d)`:

1. **Right-differentiability and exponential eigenfunction / affine propagation**:
   `PaperLib.ProbabilityTheory.hasDerivWithinAt_killedFeynmanKac`,
   `PaperLib.ProbabilityTheory.killedFeynmanKac_eq_exp_mul_of_eigen`,
   `PaperLib.ProbabilityTheory.killedFeynmanKac_shiftScale_of_pos`, and
   `PaperLib.ProbabilityTheory.kolmogorovExpectationSolution_of_shiftScale` (exact
   transfer-semigroup propagation `Q_t^0 χ = exp (-α t) χ + (β / α) (exp (-α t) - 1)`).
2. **Singular occupation-penalty Feynman–Kac identity**:
   `PaperLib.ProbabilityTheory.killedFeynmanKacExt_occupationPenalty_of_shiftScale` proves
   `Q_t^{∞, occupationPenalty ε₂ χ} χ x = exp (-ε₁ t) χ x` whenever `0 ≤ χ ≤ 1` is `C²` with
   bounded derivatives, `-(L₀ χ) = α χ + β`, `β ≤ 0`, `ε₁ = α + β`, and `ε₂ = -β`, via
   shifted positive regularizations `ψ_δ = χ + δ`, `q_δ = (ε₂ (1 - χ) + ε₁ δ) / (χ + δ)`.
3. **Automatic extremum sign bounds**:
   `PaperLib.ProbabilityTheory.kolmogorovOperator_nonneg_of_isLocalMin`,
   `PaperLib.ProbabilityTheory.kolmogorovOperator_nonpos_of_isLocalMax`,
   `PaperLib.ProbabilityTheory.shiftScale_signs_of_zero_one`, and
   `PaperLib.ProbabilityTheory.killedFeynmanKacExt_occupationPenalty_of_shiftScale_extrema` infer
   `β ≤ 0` and `0 ≤ α + β` automatically when `0 ≤ χ ≤ 1` attains `0` and `1`.
4. **Hard-set `δ₀` reduction, staying-probability sandwich, and 1D Brownian non-exponentiality**:
   `PaperLib.ProbabilityTheory.hardSetHoldingProb` (`_def`, `_apply`, `_zero`, `_nonneg`,
   `_le_one`), `PaperLib.ProbabilityTheory.killedFeynmanKacExt_occupationPenalty_indicator`,
   `PaperLib.ProbabilityTheory.hardSetHoldingProb_eq_measure`,
   `PaperLib.ProbabilityTheory.measure_stay_le_hardSetHoldingProb`,
   `PaperLib.ProbabilityTheory.hardSetHoldingProb_le_measure_stay_closure`, and
   `PaperLib.ProbabilityTheory.not_hardSetHoldingProb_eq_exp_1d`.
-/

public section

noncomputable section

open Filter MeasureTheory Matrix Metric ProbabilityTheory Set Topology WithLp
open scoped ENNReal Gradient NNReal Real MatrixOrder

namespace PaperLib.ProbabilityTheory

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### Section 1: Right-differentiability and finite-potential shift-scale propagation -/

section FiniteShiftScale

private lemma l2_flow_integrable_sq {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    Integrable (fun a ↦ ‖pathwiseFlow φ₁
      (fun r ↦ Matrix.toEuclideanLin (diffSqrt A) (W r a)) x t‖ ^ 2) P := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → Ω → Euc(d) := fun r a ↦
    pathwiseFlow φ₁ (fun u ↦ Matrix.toEuclideanLin B (W u a)) x r
  have hgrowth : ∀ z, ‖φ₁ z‖ ≤ ‖φ₁ 0‖ + K * ‖z‖ := fun z ↦ by
    have h1 := hφ₁.norm_sub_le z 0
    have h2 := norm_sub_norm_le (φ₁ z) (φ₁ 0)
    simp only [sub_zero] at h1
    linarith
  have hΦ_proc : IsAdditiveNoiseProcess t (fun _ ↦ x) φ₁ id B W (fun r a ↦ Φ (max 0 r) a) := by
    rw [isAdditiveNoiseProcess_iff]
    refine ⟨fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).continuousOn.comp
        (continuous_const.max continuous_id).continuousOn (mapsTo_univ _ _), fun r hr a ↦ ?_⟩
    have hBw : Continuous (fun u ↦ Matrix.toEuclideanLin B (W u a)) :=
      (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
    rw [max_eq_right hr.1]
    have heq := pathwiseFlow_eq_integral hφ₁ hBw x r
    simp only [hW.init_zero, map_zero, sub_zero] at heq
    refine heq.trans ?_
    congr 2
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hr.1] at hu
      exact congrArg φ₁ (congrArg (Φ · a) (max_eq_right hu.1)).symm
  have hΦ_meas : Measurable (Function.uncurry fun r a ↦ Φ (max 0 r) a) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun a ↦ (continuous_pathwiseFlow φ₁
        ((Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp
          (hW.continuous_path a)) x).comp (continuous_const.max continuous_id))
      (fun r ↦ IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x (le_max_left 0 r))
  have hm2 : MemLp (fun a ↦ ‖Φ t a‖) (ENNReal.ofReal 2) P := by
    simpa [max_eq_right ht] using memLp_norm_of_isAdditiveNoiseProcess ht (norm_nonneg _)
      K.coe_nonneg (by norm_num : (1 : ℝ) ≤ 2) (memLp_const ‖x‖) hφ₁.continuous.measurable
      hgrowth measurable_id (fun r hr ↦ ⟨hr.1, le_rfl⟩) hW hΦ_proc hΦ_meas ⟨ht, le_rfl⟩
  have h1 := hm2.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal zero_le_two] at h1
  simpa only [norm_norm, Real.rpow_two] using h1

private lemma continuous_spatialHessianMatrix_of_c2 {d : ℕ} {f : Euc(d) → ℝ}
    (hf_c2 : ContDiff ℝ 2 f) :
    Continuous (fun y ↦ TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf_c2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hcont_d2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hfd.continuous_fderiv one_ne_zero
  have heq : (fun y ↦ TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) =
      fun y i j ↦ fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    ext y i j
    exact TauCeti.PDE.spatialHessianMatrix_apply (fun _ ↦ f) 0 y i j
  rw [heq]
  exact continuous_pi fun i ↦ continuous_pi fun j ↦
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
      ((ContinuousLinearMap.apply ℝ (Euc(d) →L[ℝ] ℝ)
        (EuclideanSpace.single i 1)).continuous.comp hcont_d2))

private lemma measurable_intervalIntegral_flow_at_loc {d : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ → Ω → Euc(d)}
    (hW : IsStandardBrownianVec W P) (B : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {q : Euc(d) → ℝ} (hq : Measurable q) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    Measurable (fun a : Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x r)) := by
  have heq : ((fun p : Euc(d) × Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s p.2)) p.1 r)) ∘
      fun a : Ω ↦ (x, a)) = fun a : Ω ↦ ∫ r in (0 : ℝ)..t,
      q (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (W s a)) x r) := rfl
  rw [← heq]
  exact (measurable_intervalIntegral_pathwiseFlow hW B hφ₁ hq ht).comp
    (measurable_const.prodMk measurable_id)

private lemma hasDerivWithinAt_Ici_of_tendsto_add_right {g : ℝ → ℝ} {t L : ℝ}
    (h : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[>] 0) (𝓝 L)) :
    HasDerivWithinAt g L (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hsdiff : Ici t \ {t} = Ioi t := by
    ext u
    simp [lt_iff_le_and_ne]
  rw [hsdiff]
  have hmap : Tendsto (fun u : ℝ ↦ u - t) (𝓝[>] t) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun u : ℝ ↦ u - t) := continuous_id.sub continuous_const
      have hlim : Tendsto (fun u : ℝ ↦ u - t) (𝓝 t) (𝓝 (t - t)) := hcont.tendsto t
      rw [sub_self] at hlim
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact sub_pos.mpr hu
  exact (h.comp hmap).congr fun u ↦ by
    simp [Function.comp_apply, slope_def_field, div_eq_inv_mul]

/-- **Right-differentiability of the killed Feynman–Kac semigroup**: for `A.PosSemidef`,
`K`-Lipschitz drift `φ₁`, `C²` observable `f` with uniformly bounded `f`, `Df`, and `D²f`,
bounded continuous killing rate `q`, `t ≥ 0`, and `x : Euc(d)`, `s ↦ Q_s^q f x` is
right-differentiable at `t` with right derivative `Q_t^q (L₀ f - q f) x`. -/
theorem hasDerivWithinAt_killedFeynmanKac {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    HasDerivWithinAt (fun s ↦ killedFeynmanKac A φ₁ q f s x)
      (killedFeynmanKac A φ₁ q (fun y ↦
        kolmogorovOperator A φ₁ 0 y (f y) (∇ f y)
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) - q y * f y) t x)
      (Ici t) t := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let P := canonicalBrownianMeasure d
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → canonicalBrownianSpace d → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) x s
  let Iq : canonicalBrownianSpace d → ℝ := fun a ↦ ∫ r in (0 : ℝ)..t, q (Φ r a)
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (f 0)).trans (hf_bd 0)
  obtain ⟨C_bd, hC_nn, hC_bd⟩ := exists_bound_killedFeynmanKac_sub_div_le hA hφ₁ hf_c2
    hf_bd hM₁ hM₂ hf_d1 hf_d2 hq_cont hq_bd
  have hPhi_l2 : Integrable (fun a ↦ ‖Φ t a‖ ^ 2) P :=
    l2_flow_integrable_sq hW A hφ₁ ht x
  have hPhi_one : Integrable (fun a ↦ 1 + ‖Φ t a‖ ^ 2) P :=
    (integrable_const 1).add hPhi_l2
  have hexp_Iq_le : ∀ a, Real.exp (-Iq a) ≤ Real.exp (M_q * t) := fun a ↦ by
    have h1 : ‖∫ r in (0 : ℝ)..t, q (Φ r a)‖ ≤ ∫ _ in (0 : ℝ)..t, M_q :=
      intervalIntegral.norm_integral_le_of_norm_le ht
        (.of_forall fun _ _ ↦ (Real.norm_eq_abs _).trans_le (hq_bd _)) intervalIntegrable_const
    rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    exact Real.exp_le_exp.mpr ((neg_le_abs (Iq a)).trans (h1.trans_eq (mul_comm t M_q)))
  let g : Euc(d) → ℝ := fun y ↦
    kolmogorovOperator A φ₁ 0 y (f y) (∇ f y)
      (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) - q y * f y
  have hm_Iq : Measurable (fun a ↦ Real.exp (-Iq a)) :=
    Real.continuous_exp.measurable.comp
      (measurable_intervalIntegral_flow_at_loc hW B hφ₁ hq_cont.measurable ht x).neg
  have hm_Phi : Measurable (fun a ↦ Φ t a) :=
    IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x ht
  have hint_Qtf : Integrable (fun a ↦ f (Φ t a) * Real.exp (-Iq a)) P :=
    Integrable.of_bound
      ((hf_c2.continuous.measurable.comp hm_Phi).mul hm_Iq).aestronglyMeasurable
      (M₀ * Real.exp (M_q * t)) (.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul (hf_bd _) (hexp_Iq_le a) (Real.exp_pos _).le hM₀_nn)
  have hnhds : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)
  have hdom : Tendsto (fun h ↦ ∫ a, (h⁻¹ * (killedFeynmanKac A φ₁ q f h (Φ t a) - f (Φ t a))) *
      Real.exp (-Iq a) ∂P) (𝓝[>] 0) (𝓝 (∫ a, g (Φ t a) * Real.exp (-Iq a) ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun a ↦ (C_bd * Real.exp (M_q * t)) * (1 + ‖Φ t a‖ ^ 2)) ?_ ?_
      (hPhi_one.const_mul _) (.of_forall fun a ↦ ?_)
    · filter_upwards [hnhds] with h hh
      have hcont_q : Continuous (killedFeynmanKac A φ₁ q f h) := continuousOn_univ.mp
        ((continuous_uncurry_killedFeynmanKac A hφ₁ hq_cont hf_c2.continuous
          hq_bd hf_bd).comp (continuousOn_const.prodMk continuousOn_id)
          fun _ _ ↦ ⟨hh.1.le, mem_univ _⟩)
      have hm_dq : Measurable (fun a ↦ h⁻¹ * (killedFeynmanKac A φ₁ q f h (Φ t a) - f (Φ t a))) :=
        measurable_const.mul ((hcont_q.measurable.comp hm_Phi).sub
          (hf_c2.continuous.measurable.comp hm_Phi))
      exact (hm_dq.mul hm_Iq).aestronglyMeasurable
    · filter_upwards [hnhds] with h hh
      refine .of_forall fun a ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |h⁻¹ * (killedFeynmanKac A φ₁ q f h (Φ t a) - f (Φ t a))| * Real.exp (-Iq a)
          ≤ (C_bd * (1 + ‖Φ t a‖ ^ 2)) * Real.exp (M_q * t) :=
            mul_le_mul (hC_bd (Φ t a) h ⟨hh.1, hh.2.le⟩) (hexp_Iq_le a)
              (Real.exp_pos _).le (mul_nonneg hC_nn (by positivity))
        _ = (C_bd * Real.exp (M_q * t)) * (1 + ‖Φ t a‖ ^ 2) := by ring
    · have hlim := tendsto_generator_killedFeynmanKac hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2
        hq_cont hq_bd (Φ t a)
      exact hlim.mul_const (Real.exp (-Iq a))
  refine hasDerivWithinAt_Ici_of_tendsto_add_right ?_
  change Tendsto (fun h ↦ h⁻¹ * (killedFeynmanKac A φ₁ q f (t + h) x -
      killedFeynmanKac A φ₁ q f t x)) (𝓝[>] 0)
      (𝓝 (killedFeynmanKac A φ₁ q g t x))
  have hgoal_lim : Tendsto (fun h ↦ h⁻¹ * (killedFeynmanKac A φ₁ q f (t + h) x -
      killedFeynmanKac A φ₁ q f t x)) (𝓝[>] 0)
      (𝓝 (killedFeynmanKac A φ₁ q g t x)) := by
    rw [killedFeynmanKac_apply A φ₁ q g t x]
    refine hdom.congr' ?_
    filter_upwards [hnhds] with h hh
    rw [killedFeynmanKac_add A hφ₁ hq_cont hf_c2.continuous hq_bd hf_bd ht hh.1.le x]
    have hcont_q : Continuous (killedFeynmanKac A φ₁ q f h) := continuousOn_univ.mp
      ((continuous_uncurry_killedFeynmanKac A hφ₁ hq_cont hf_c2.continuous
        hq_bd hf_bd).comp (continuousOn_const.prodMk continuousOn_id)
        fun _ _ ↦ ⟨hh.1.le, mem_univ _⟩)
    have hbd_q : ∀ y, |killedFeynmanKac A φ₁ q f h y| ≤ M₀ * Real.exp (M_q * h) := fun y ↦
      abs_killedFeynmanKac_le_exp A φ₁ hf_bd hq_cont
        (fun z ↦ by linarith [neg_le_abs (q z), hq_bd z]) hh.1.le y
    have hint_Qq : Integrable (fun a ↦ killedFeynmanKac A φ₁ q f h (Φ t a) * Real.exp (-Iq a)) P :=
      Integrable.of_bound
        ((hcont_q.measurable.comp hm_Phi).mul hm_Iq).aestronglyMeasurable
        ((M₀ * Real.exp (M_q * h)) * Real.exp (M_q * t)) (.of_forall fun a ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (hbd_q _) (hexp_Iq_le a) (Real.exp_pos _).le
            (mul_nonneg hM₀_nn (Real.exp_pos _).le))
    rw [killedFeynmanKac_apply, killedFeynmanKac_apply, ← integral_sub hint_Qq hint_Qtf,
      ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun a ↦ ?_)
    dsimp only [Φ, Iq]
    ring
  exact hgoal_lim

/-- **Killed Feynman–Kac eigenfunction propagation (`Q_t^q f = exp (-ε t) f`)**:
if `-kolmogorovOperator A φ₁ 0 y (f y) (∇ f y) (spatialHessianMatrix (fun _ ↦ f) 0 y) + q y * f y`
equals `ε * f y` everywhere for a bounded `C²` observable `f` with bounded `Df, D²f` and
bounded continuous `q`, then `killedFeynmanKac A φ₁ q f t x = Real.exp (-ε * t) * f x` for
all `t ≥ 0` and `x : Euc(d)`. -/
theorem killedFeynmanKac_eq_exp_mul_of_eigen {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {f : Euc(d) → ℝ} (hf_c2 : ContDiff ℝ 2 f) {M₀ M₁ M₂ : ℝ}
    (hf_bd : ∀ y, |f y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁) (hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂)
    {q : Euc(d) → ℝ} (hq_cont : Continuous q) {M_q : ℝ} (hq_bd : ∀ y, |q y| ≤ M_q)
    (ε : ℝ)
    (heig : ∀ y, -kolmogorovOperator A φ₁ 0 y (f y) (∇ f y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) + q y * f y = ε * f y)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKac A φ₁ q f t x = Real.exp (-ε * t) * f x := by
  let g : ℝ → ℝ := fun s ↦ killedFeynmanKac A φ₁ q f s x
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuousOn_killedFeynmanKac_time A hφ₁ hq_cont hf_c2.continuous
      hq_bd hf_bd x).mono Icc_subset_Ici_self
  have hg_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (-ε * g s) (Ici s) s := fun s hs ↦ by
    have hd := hasDerivWithinAt_killedFeynmanKac hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2
      hq_cont hq_bd hs.1 x
    have hfun : (fun y ↦ kolmogorovOperator A φ₁ 0 y (f y) (∇ f y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y) - q y * f y) =
        fun y ↦ (-ε) * f y := funext fun y ↦ by linarith [heig y]
    rw [hfun] at hd
    have hlin : killedFeynmanKac A φ₁ q (fun y ↦ (-ε) * f y) s x = (-ε) * g s := by
      dsimp only [g]
      rw [killedFeynmanKac_apply, killedFeynmanKac_apply, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun a ↦ ?_)
      ring
    rwa [hlin] at hd
  let u : ℝ → ℝ := fun r ↦ Real.exp (ε * r) * g r
  have hu_cont : ContinuousOn u (Icc 0 t) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul hg_cont
  have hu_ode : ∀ s ∈ Ico 0 t, HasDerivWithinAt u 0 (Ici s) s := fun s hs ↦ by
    have hd_exp : HasDerivAt (fun r : ℝ ↦ Real.exp (ε * r)) (ε * Real.exp (ε * s)) s := by
      have hd1 := ((hasDerivAt_id s).const_mul ε).exp
      exact hd1.congr_deriv (by simp [mul_comm])
    have hd_prod := hd_exp.hasDerivWithinAt.mul (hg_deriv s hs)
    exact hd_prod.congr_deriv (by ring)
  have hconst := constant_of_has_deriv_right_zero hu_cont hu_ode t ⟨ht, le_rfl⟩
  have hu0 : u 0 = f x := by
    dsimp only [u, g]
    rw [mul_zero, Real.exp_zero, one_mul, killedFeynmanKac_zero]
  rw [hu0] at hconst
  calc g t = Real.exp (-ε * t) * u t := by
        dsimp only [u]
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ = Real.exp (-ε * t) * f x := by rw [hconst]

/-- **Regular shift-scale Feynman–Kac propagation (`0 < c ≤ χ`)**: if `χ` is `C²` with bounded
derivatives, bounded away from zero by `c ≤ χ y ≤ M₀`, and `-(L₀ χ y) = α χ y + β`, then with
`q y = (-β) * (1 - χ y) / χ y` and `ε₁ = α + β`, `killedFeynmanKac A φ₁ q χ t x = exp (-ε₁ t) χ x`
for all `t ≥ 0` and `x : Euc(d)`. -/
theorem killedFeynmanKac_shiftScale_of_pos {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ) {c M₀ M₁ M₂ : ℝ} (hc : 0 < c)
    (hχ_lb : ∀ y, c ≤ χ y) (hχ_bd : ∀ y, |χ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ M₁) (hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ M₂)
    {α β : ℝ}
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKac A φ₁ (fun y ↦ (-β) * (1 - χ y) / χ y) χ t x =
      Real.exp (-(α + β) * t) * χ x := by
  let q : Euc(d) → ℝ := fun y ↦ (-β) * (1 - χ y) / χ y
  have hχ_ne : ∀ y, χ y ≠ 0 := fun y ↦ (hc.trans_le (hχ_lb y)).ne'
  have hq_cont : Continuous q :=
    (continuous_const.mul (continuous_const.sub hχ_c2.continuous)).div
      hχ_c2.continuous hχ_ne
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg (χ 0)).trans (hχ_bd 0)
  have hq_bd : ∀ y, |q y| ≤ |β| * (1 + M₀) / c := fun y ↦ by
    dsimp only [q]
    rw [abs_div, abs_mul, abs_neg, abs_of_pos (hc.trans_le (hχ_lb y))]
    have h11 : |(1 : ℝ)| = 1 := abs_one
    refine div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left ((abs_sub (1 : ℝ) (χ y)).trans (by linarith [h11, hχ_bd y]))
        (abs_nonneg β)) hc (hχ_lb y)
  refine killedFeynmanKac_eq_exp_mul_of_eigen hA hφ₁ hχ_c2 hχ_bd hM₁ hM₂ hχ_d1 hχ_d2
    hq_cont hq_bd (α + β) (fun y ↦ ?_) ht x
  rw [hshift y]
  dsimp only [q]
  have hy := hχ_ne y
  field_simp [hy]
  ring

/-- **Continuous affine shift-scale transfer identity (`q = 0`)**: if `χ` is `C²` with bounded
`χ`, `Dχ`, `D²χ` and satisfies `-(L₀ χ y) = α χ y + β`, then the unkilled semigroup
`kolmogorovExpectationSolution A χ φ₁ t x` propagates by
`exp (-α t) χ x + (β / α) (exp (-α t) - 1)` for `α ≠ 0`, and by `χ x - t β` for `α = 0`. -/
theorem kolmogorovExpectationSolution_of_shiftScale {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ) {M₀ M₁ M₂ : ℝ}
    (hχ_bd : ∀ y, |χ y| ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ M₁) (hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ M₂)
    {α β : ℝ}
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    kolmogorovExpectationSolution A χ φ₁ t x =
      if α = 0 then χ x - t * β
      else Real.exp (-α * t) * χ x + (β / α) * (Real.exp (-α * t) - 1) := by
  rw [← killedFeynmanKac_q_zero]
  by_cases hα : α = 0
  · subst hα
    simp only [↓reduceIte]
    let g : ℝ → ℝ := fun s ↦ killedFeynmanKac A φ₁ 0 χ s x
    let h : ℝ → ℝ := fun s ↦ χ x - s * β
    have hg_cont : ContinuousOn g (Icc 0 t) :=
      (continuousOn_killedFeynmanKac_time A hφ₁ continuous_const hχ_c2.continuous
        (q := 0) (M_q := 0) (fun _ ↦ by simp) hχ_bd x).mono Icc_subset_Ici_self
    have hh_cont : ContinuousOn h (Icc 0 t) :=
      (continuous_const.sub (continuous_id.mul continuous_const)).continuousOn
    have hg_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt g (-β) (Ici s) s := fun s hs ↦ by
      have hd := hasDerivWithinAt_killedFeynmanKac hA hφ₁ hχ_c2 hχ_bd hM₁ hM₂ hχ_d1 hχ_d2
        continuous_const (q := 0) (M_q := 0) (fun _ ↦ by simp) hs.1 x
      have hfun : (fun y ↦ kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) - (0 : Euc(d) → ℝ) y * χ y) =
          fun _ ↦ -β := funext fun y ↦ by
        have hy := hshift y
        simp only [zero_mul] at hy
        simp only [Pi.zero_apply, zero_mul, sub_zero]
        linarith
      rw [hfun] at hd
      have hW := isStandardBrownianVec_canonical d
      have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
      have hconst_q : killedFeynmanKac A φ₁ 0 (fun _ ↦ -β) s x = -β := by
        simp [killedFeynmanKac_apply]
      rwa [hconst_q] at hd
    have hh_deriv : ∀ s ∈ Ico 0 t, HasDerivWithinAt h (-β) (Ici s) s := fun s _ ↦ by
      have hd := (hasDerivAt_const s (χ x)).sub ((hasDerivAt_id s).mul_const β)
      exact (hd.congr_deriv (by simp)).hasDerivWithinAt
    have hinit : g 0 = h 0 := by
      dsimp only [g, h]
      rw [killedFeynmanKac_zero]
      ring
    exact eq_of_has_deriv_right_eq hg_deriv hh_deriv hg_cont hh_cont hinit t ⟨ht, le_rfl⟩
  · simp only [hα, ↓reduceIte]
    let f : Euc(d) → ℝ := fun y ↦ χ y + β / α
    have hf_c2 : ContDiff ℝ 2 f := hχ_c2.add contDiff_const
    have hf_bd : ∀ y, |f y| ≤ M₀ + |β / α| := fun y ↦
      (abs_add_le (χ y) (β / α)).trans (by linarith [hχ_bd y])
    have hfd : ∀ y, fderiv ℝ f y = fderiv ℝ χ y := fun y ↦ fderiv_add_const (β / α)
    have hf_d1 : ∀ y, ‖fderiv ℝ f y‖ ≤ M₁ := fun y ↦ by rw [hfd y]; exact hχ_d1 y
    have hf_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M₂ := fun y ↦ by
      rw [show fderiv ℝ f = fderiv ℝ χ from funext hfd]; exact hχ_d2 y
    have hgrad_f : ∀ y, ∇ f y = ∇ χ y := fun y ↦ by simp [gradient, hfd y]
    have hhess_f : ∀ y, TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 y =
        TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y := fun y ↦ by
      ext i j
      simp [TauCeti.PDE.spatialHessianMatrix_apply, show fderiv ℝ f = fderiv ℝ χ from funext hfd]
    have heig := killedFeynmanKac_eq_exp_mul_of_eigen hA hφ₁ hf_c2 hf_bd hM₁ hM₂ hf_d1 hf_d2
      continuous_const (q := 0) (M_q := 0) (fun _ ↦ by simp) α (fun y ↦ by
        simp only [Pi.zero_apply, zero_mul, add_zero, kolmogorovOperator_apply, hgrad_f y,
          hhess_f y]
        have hy := hshift y
        simp only [kolmogorovOperator_apply] at hy
        rw [hy]
        dsimp only [f]
        field_simp [hα]) ht x
    have hW := isStandardBrownianVec_canonical d
    have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
    have hsub_eq : killedFeynmanKac A φ₁ 0 χ t x = killedFeynmanKac A φ₁ 0 f t x - β / α := by
      rw [killedFeynmanKac_apply, killedFeynmanKac_apply]
      simp only [Pi.zero_apply, intervalIntegral.integral_zero, neg_zero, Real.exp_zero, mul_one]
      have hsplit : (fun a ↦ f (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A)
          (canonicalBrownianProcess d s a)) x t)) =
          fun a ↦ χ (pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin (diffSqrt A)
            (canonicalBrownianProcess d s a)) x t) + β / α := rfl
      have hint_χ : Integrable (fun a ↦ χ (pathwiseFlow φ₁ (fun s ↦
          Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t))
          (canonicalBrownianMeasure d) :=
        Integrable.of_bound
          (hχ_c2.continuous.measurable.comp
            (IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ (diffSqrt A) x
              ht)).aestronglyMeasurable M₀ (.of_forall fun a ↦ hχ_bd _)
      rw [hsplit, integral_add hint_χ (integrable_const _), integral_const, probReal_univ,
        one_smul, add_sub_cancel_right]
    rw [hsub_eq, heig]
    dsimp only [f]
    ring

end FiniteShiftScale

/-! ### Section 2: Singular occupation-penalty Feynman–Kac identity -/

section SingularShiftScale

private lemma killedFeynmanKacExt_occupationPenalty_of_shiftScale_pos_beta {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ)
    (hχ_nonneg : ∀ y, 0 ≤ χ y) (hχ_le_one : ∀ y, χ y ≤ 1)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ M₁) (hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ M₂)
    {α β : ℝ} (hβ_neg : β < 0)
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ (occupationPenalty ⟨-β, neg_nonneg.mpr hβ_neg.le⟩ χ) χ t x =
      Real.exp (-(α + β) * t) * χ x := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  let B : Matrix (Fin d) (Fin d) ℝ := diffSqrt A
  let Φ : ℝ → canonicalBrownianSpace d → Euc(d) := fun s a ↦
    pathwiseFlow φ₁ (fun r ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d r a)) x s
  let ε₁ : ℝ := α + β
  let ε₂ : ℝ≥0 := ⟨-β, neg_nonneg.mpr hβ_neg.le⟩
  have hε₂_pos : (0 : ℝ) < ε₂ := neg_pos.mpr hβ_neg
  let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_le_one : ∀ n, δ n ≤ 1 := fun n ↦ by
    dsimp only [δ]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let ψ : ℕ → Euc(d) → ℝ := fun n y ↦ χ y + δ n
  let q : ℕ → Euc(d) → ℝ := fun n y ↦ ((ε₂ : ℝ) * (1 - χ y) + ε₁ * δ n) / (χ y + δ n)
  let u : ℕ → Euc(d) → ℝ := fun n y ↦ (ε₂ : ℝ) * (1 - χ y) / (χ y + δ n)
  let v : ℕ → Euc(d) → ℝ := fun n y ↦ ε₁ * (δ n / (χ y + δ n))
  have hχ_bd : ∀ y, |χ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [hχ_nonneg y], hχ_le_one y⟩
  have hfk_n : ∀ n : ℕ, killedFeynmanKac A φ₁ (q n) (ψ n) t x =
      Real.exp (-ε₁ * t) * (χ x + δ n) := fun n ↦ by
    have hψ_c2 : ContDiff ℝ 2 (ψ n) := hχ_c2.add contDiff_const
    have hψ_bd : ∀ y, |ψ n y| ≤ 2 := fun y ↦ by
      have h1 := abs_add_le (χ y) (δ n)
      have h2 := abs_of_pos (hδ_pos n)
      linarith [hχ_bd y, hδ_le_one n]
    have hfd_eq : ∀ y, fderiv ℝ (ψ n) y = fderiv ℝ χ y := fun y ↦ fderiv_add_const (δ n)
    have hψ_d1 : ∀ y, ‖fderiv ℝ (ψ n) y‖ ≤ M₁ := fun y ↦ by rw [hfd_eq y]; exact hχ_d1 y
    have hψ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ (ψ n)) y‖ ≤ M₂ := fun y ↦ by
      rw [show fderiv ℝ (ψ n) = fderiv ℝ χ from funext hfd_eq]; exact hχ_d2 y
    have hq_cont : Continuous (q n) :=
      ((continuous_const.mul (continuous_const.sub hχ_c2.continuous)).add continuous_const).div
        (hχ_c2.continuous.add continuous_const) fun y ↦
        by linarith [hχ_nonneg y, hδ_pos n]
    have hq_bd : ∀ y, |q n y| ≤ ((ε₂ : ℝ) + |ε₁|) / δ n := fun y ↦ by
      have hden_pos : 0 < χ y + δ n := by linarith [hχ_nonneg y, hδ_pos n]
      have h1χ_bd : |1 - χ y| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hχ_le_one y], by linarith [hχ_nonneg y]⟩
      dsimp only [q]
      rw [abs_div, abs_of_pos hden_pos]
      have hbd1 : |(ε₂ : ℝ) * (1 - χ y)| ≤ (ε₂ : ℝ) := by
        rw [abs_mul, abs_of_pos hε₂_pos]
        exact mul_le_of_le_one_right hε₂_pos.le h1χ_bd
      have hbd2 : |ε₁ * δ n| ≤ |ε₁| := by
        rw [abs_mul, abs_of_pos (hδ_pos n)]
        exact mul_le_of_le_one_right (abs_nonneg _) (hδ_le_one n)
      exact div_le_div₀ (by positivity) ((abs_add_le _ _).trans (add_le_add hbd1 hbd2))
        (hδ_pos n) (by linarith [hχ_nonneg y])
    have heig : ∀ y, -kolmogorovOperator A φ₁ 0 y (ψ n y) (∇ (ψ n) y)
          (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ ψ n) 0 y) + q n y * ψ n y =
        ε₁ * ψ n y := fun y ↦ by
      have hg : ∇ (ψ n) y = ∇ χ y := by simp [gradient, hfd_eq y]
      have hh : TauCeti.PDE.spatialHessianMatrix (fun _ ↦ ψ n) 0 y =
          TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y := by
        ext i j
        simp [TauCeti.PDE.spatialHessianMatrix_apply,
          show fderiv ℝ (ψ n) = fderiv ℝ χ from funext hfd_eq]
      simp only [kolmogorovOperator_apply, hg, hh]
      have hy := hshift y
      simp only [kolmogorovOperator_apply] at hy
      rw [hy]
      have hden_ne : χ y + δ n ≠ 0 := by linarith [hχ_nonneg y, hδ_pos n]
      have hε₂_val : (ε₂ : ℝ) = -β := rfl
      dsimp only [q, ψ, ε₁]
      rw [hε₂_val]
      field_simp [hden_ne]
      ring
    exact killedFeynmanKac_eq_exp_mul_of_eigen hA hφ₁ hψ_c2 hψ_bd hM₁ hM₂ hψ_d1 hψ_d2
      hq_cont hq_bd ε₁ heig ht x
  have hrhs_lim : Tendsto (fun n : ℕ ↦ Real.exp (-ε₁ * t) * (χ x + δ n)) atTop
      (𝓝 (Real.exp (-ε₁ * t) * χ x)) := by
    have hδ_lim : Tendsto δ atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.add hδ_lim))
  have hlhs_lim : Tendsto (fun n : ℕ ↦ killedFeynmanKac A φ₁ (q n) (ψ n) t x) atTop
      (𝓝 (killedFeynmanKacExt A φ₁ (occupationPenalty ε₂ χ) χ t x)) := by
    rw [killedFeynmanKacExt_apply]
    simp_rw [killedFeynmanKac_apply]
    have hm_Phi : Measurable (fun a ↦ Φ t a) :=
      IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x ht
    have hu_cont : ∀ n, Continuous (u n) := fun n ↦
      (continuous_const.mul (continuous_const.sub hχ_c2.continuous)).div
        (hχ_c2.continuous.add continuous_const) fun y ↦ by linarith [hχ_nonneg y, hδ_pos n]
    have hv_cont : ∀ n, Continuous (v n) := fun n ↦
      continuous_const.mul (continuous_const.div (hχ_c2.continuous.add continuous_const)
        fun y ↦ by linarith [hχ_nonneg y, hδ_pos n])
    have hq_cont_all : ∀ n, Continuous (q n) := fun n ↦ by
      have heq : q n = fun y ↦ u n y + v n y := funext fun y ↦ by
        dsimp only [q, u, v]; ring
      rw [heq]; exact (hu_cont n).add (hv_cont n)
    have hq_lb : ∀ n y, -|ε₁| ≤ q n y := fun n y ↦ by
      have hden_pos : 0 < χ y + δ n := by linarith [hχ_nonneg y, hδ_pos n]
      have hu_nn : 0 ≤ u n y :=
        div_nonneg (mul_nonneg hε₂_pos.le (sub_nonneg.mpr (hχ_le_one y))) hden_pos.le
      have hv_bd : -|ε₁| ≤ v n y := by
        have hfrac_le : δ n / (χ y + δ n) ≤ 1 :=
          (div_le_one hden_pos).mpr (by linarith [hχ_nonneg y])
        have hfrac_nn : 0 ≤ δ n / (χ y + δ n) := div_nonneg (hδ_pos n).le hden_pos.le
        dsimp only [v]
        nlinarith [neg_abs_le ε₁, mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg ε₁)]
      calc -|ε₁| ≤ v n y := hv_bd
        _ ≤ u n y + v n y := le_add_of_nonneg_left hu_nn
        _ = q n y := by dsimp only [q, u, v]; ring
    refine tendsto_integral_of_dominated_convergence
      (bound := fun _ ↦ 2 * Real.exp (|ε₁| * t)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hψ_cont : Continuous (ψ n) := hχ_c2.continuous.add continuous_const
      have hm_iq := measurable_intervalIntegral_flow_at_loc hW B hφ₁ (hq_cont_all n).measurable ht x
      exact ((hψ_cont.measurable.comp hm_Phi).mul
        (Real.continuous_exp.measurable.comp hm_iq.neg)).aestronglyMeasurable
    · intro n
      refine .of_forall fun a ↦ ?_
      have hBw : Continuous (fun s ↦
          Matrix.toEuclideanLin B (canonicalBrownianProcess d s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht intervalIntegrable_const
        (((hq_cont_all n).comp (continuous_pathwiseFlow φ₁ hBw x)).intervalIntegrable 0 t)
        (fun _ _ ↦ hq_lb n _)
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        Function.comp_apply] at hmono
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hψ_bd : |ψ n (Φ t a)| ≤ 2 := by
        have h1 := abs_add_le (χ (Φ t a)) (δ n)
        have h2 := abs_of_pos (hδ_pos n)
        linarith [hχ_bd (Φ t a), hδ_le_one n]
      exact mul_le_mul hψ_bd (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le zero_le_two
    · filter_upwards with a
      have hBw : Continuous (fun s ↦
          Matrix.toEuclideanLin B (canonicalBrownianProcess d s a)) :=
        (Matrix.toEuclideanLin B).continuous_of_finiteDimensional.comp (hW.continuous_path a)
      have hΦ_cont : Continuous (fun r ↦ Φ r a) := continuous_pathwiseFlow φ₁ hBw x
      let Z : ℝ≥0∞ := ∫⁻ r in Ioc 0 t, occupationPenalty ε₂ χ (Φ r a)
      have hδ_anti : Antitone δ := fun m n hmn ↦ by
        dsimp only [δ]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 1)
      have hu_mono : Monotone (fun n r ↦ ENNReal.ofReal (u n (Φ r a))) := fun m n hmn r ↦ by
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [u]
        refine div_le_div_of_nonneg_left
          (mul_nonneg hε₂_pos.le (sub_nonneg.mpr (hχ_le_one _)))
          (by linarith [hχ_nonneg (Φ r a), hδ_pos n]) ?_
        linarith [hδ_anti hmn]
      have hu_sup : ∀ r, (⨆ n : ℕ, ENNReal.ofReal (u n (Φ r a))) =
          occupationPenalty ε₂ χ (Φ r a) := fun r ↦ by
        by_cases hpos : 0 < χ (Φ r a)
        · rw [occupationPenalty_of_pos ε₂ hpos]
          have hlim_u : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (u n (Φ r a))) atTop
              (𝓝 (ENNReal.ofReal ((ε₂ : ℝ) * (1 - χ (Φ r a)) / χ (Φ r a)))) := by
            refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
            have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            have hden_lim : Tendsto (fun n : ℕ ↦ χ (Φ r a) + δ n) atTop (𝓝 (χ (Φ r a) + 0)) :=
              tendsto_const_nhds.add hδ_lim
            have hden_ne0 : χ (Φ r a) + 0 ≠ 0 := by linarith
            have hnum : Tendsto (fun _ : ℕ ↦ (ε₂ : ℝ) * (1 - χ (Φ r a))) atTop
                (𝓝 ((ε₂ : ℝ) * (1 - χ (Φ r a)))) := tendsto_const_nhds
            have hdiv : Tendsto (fun n : ℕ ↦ (ε₂ : ℝ) * (1 - χ (Φ r a)) / (χ (Φ r a) + δ n))
                atTop (𝓝 ((ε₂ : ℝ) * (1 - χ (Φ r a)) / (χ (Φ r a) + 0))) :=
              hnum.div hden_lim hden_ne0
            simpa [u] using hdiv
          exact tendsto_nhds_unique (tendsto_atTop_iSup (fun m n hmn ↦ hu_mono hmn r)) hlim_u
        · push Not at hpos
          have hχ0 : χ (Φ r a) = 0 := le_antisymm hpos (hχ_nonneg _)
          rw [occupationPenalty_of_le_zero hε₂_pos hpos]
          refine eq_top_iff.mpr (le_of_forall_lt fun b hb ↦ ?_)
          obtain ⟨N, hN⟩ := exists_nat_gt (b.toReal / (ε₂ : ℝ))
          have hu_gt : b.toReal < u N (Φ r a) := by
            have heq : u N (Φ r a) = (ε₂ : ℝ) * ((N : ℝ) + 1) := by
              dsimp only [u, δ]; rw [hχ0]; field_simp; ring
            rw [heq]
            have h1 := (div_lt_iff₀' hε₂_pos).mp (hN.trans (lt_add_one (N : ℝ)))
            simpa [mul_comm] using h1
          have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb.ne).symm
          have hu_pos : 0 < u N (Φ r a) := by
            dsimp only [u]
            exact div_pos (mul_pos hε₂_pos (by linarith [hχ_le_one (Φ r a)]))
              (by linarith [hχ_nonneg (Φ r a), hδ_pos N])
          calc b = ENNReal.ofReal b.toReal := hb_eq
            _ < ENNReal.ofReal (u N (Φ r a)) := (ENNReal.ofReal_lt_ofReal_iff hu_pos).mpr hu_gt
            _ ≤ ⨆ n : ℕ, ENNReal.ofReal (u n (Φ r a)) :=
                le_iSup (fun n : ℕ ↦ ENNReal.ofReal (u n (Φ r a))) N
      have hm_u : ∀ n, Measurable (fun r ↦ ENNReal.ofReal (u n (Φ r a))) := fun n ↦
        ((hu_cont n).measurable.comp hΦ_cont.measurable).ennreal_ofReal
      have hlint_sup : (⨆ n : ℕ, ENNReal.ofReal (∫ r in (0 : ℝ)..t, u n (Φ r a))) = Z := by
        have hstep : ∀ n : ℕ, ENNReal.ofReal (∫ r in (0 : ℝ)..t, u n (Φ r a)) =
            ∫⁻ r in Ioc 0 t, ENNReal.ofReal (u n (Φ r a)) := fun n ↦ by
          rw [intervalIntegral.integral_of_le ht]
          exact ofReal_integral_eq_lintegral_ofReal
            (((hu_cont n).comp hΦ_cont).integrableOn_Ioc)
            (.of_forall fun r ↦ div_nonneg (mul_nonneg hε₂_pos.le (sub_nonneg.mpr (hχ_le_one _)))
              (by linarith [hχ_nonneg (Φ r a), hδ_pos n]))
        simp_rw [hstep]
        rw [← lintegral_iSup hm_u hu_mono]
        exact lintegral_congr fun r ↦ hu_sup r
      have hexp_u_lim : Tendsto (fun n ↦ Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a))) atTop
          (𝓝 (expExt Z)) := by
        refine tendsto_expExt_of_tendsto ?_ (.of_forall fun n ↦
          intervalIntegral.integral_nonneg ht fun r _ ↦
            div_nonneg (mul_nonneg hε₂_pos.le (sub_nonneg.mpr (hχ_le_one _)))
              (by linarith [hχ_nonneg (Φ r a), hδ_pos n]))
        rw [← hlint_sup]
        refine tendsto_atTop_iSup fun m n hmn ↦ ENNReal.ofReal_le_ofReal ?_
        exact intervalIntegral.integral_mono_on ht
          (((hu_cont m).comp hΦ_cont).intervalIntegrable 0 t)
          (((hu_cont n).comp hΦ_cont).intervalIntegrable 0 t) fun r _ ↦
            div_le_div_of_nonneg_left (mul_nonneg hε₂_pos.le (sub_nonneg.mpr (hχ_le_one _)))
              (by linarith [hχ_nonneg (Φ r a), hδ_pos n]) (by linarith [hδ_anti hmn])
      have hψ_lim : Tendsto (fun n ↦ ψ n (Φ t a)) atTop (𝓝 (χ (Φ t a))) := by
        have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [ψ] using (tendsto_const_nhds (x := χ (Φ t a))).add hδ_lim
      have hsplit_n : (fun n : ℕ ↦ ψ n (Φ t a) * Real.exp (-∫ r in (0 : ℝ)..t, q n (Φ r a))) =
          fun n : ℕ ↦ ψ n (Φ t a) * (Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a)) *
            Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a))) := funext fun n ↦ by
        have heq_q : (fun r ↦ q n (Φ r a)) = fun r ↦ u n (Φ r a) + v n (Φ r a) :=
          funext fun r ↦ by dsimp only [q, u, v]; ring
        have hadd_int : (∫ r in (0 : ℝ)..t, q n (Φ r a)) =
            (∫ r in (0 : ℝ)..t, u n (Φ r a)) + (∫ r in (0 : ℝ)..t, v n (Φ r a)) := by
          rw [heq_q]
          exact intervalIntegral.integral_add
            (((hu_cont n).comp hΦ_cont).intervalIntegrable 0 t)
            (((hv_cont n).comp hΦ_cont).intervalIntegrable 0 t)
        rw [hadd_int, neg_add, Real.exp_add]
      rw [hsplit_n]
      by_cases hZ_top : Z = ⊤
      · have hzero_u : Tendsto (fun n ↦ Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a))) atTop
            (𝓝 0) := by rwa [hZ_top, expExt_top] at hexp_u_lim
        have hzero_uv : Tendsto (fun n ↦ Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a)) *
            Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a))) atTop (𝓝 0) := by
          rw [Metric.tendsto_atTop] at hzero_u ⊢
          intro ε hε
          obtain ⟨N, hN⟩ := hzero_u (ε / Real.exp (|ε₁| * t)) (by positivity)
          refine ⟨N, fun n hn ↦ ?_⟩
          have hv_bd : Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a)) ≤ Real.exp (|ε₁| * t) := by
            have hnorm : ‖∫ r in (0 : ℝ)..t, v n (Φ r a)‖ ≤ ∫ _ in (0 : ℝ)..t, |ε₁| :=
              intervalIntegral.norm_integral_le_of_norm_le ht (.of_forall fun r _ ↦ by
                rw [Real.norm_eq_abs]; dsimp only [v]
                rw [abs_mul, abs_div, abs_of_pos (hδ_pos n),
                  abs_of_pos (by linarith [hχ_nonneg (Φ r a), hδ_pos n] : 0 < χ (Φ r a) + δ n)]
                exact mul_le_of_le_one_right (abs_nonneg _)
                  ((div_le_one (by linarith [hχ_nonneg (Φ r a), hδ_pos n])).mpr
                    (by linarith [hχ_nonneg (Φ r a)]))) intervalIntegrable_const
            rw [Real.norm_eq_abs, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hnorm
            exact Real.exp_le_exp.mpr
              (by linarith [(neg_le_abs _).trans (hnorm.trans_eq (mul_comm t |ε₁|))])
          have h1 := hN n hn
          rw [Real.dist_eq, sub_zero, abs_of_pos (Real.exp_pos _)] at h1
          rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a)) *
                Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a))
              ≤ Real.exp (-∫ r in (0 : ℝ)..t, u n (Φ r a)) * Real.exp (|ε₁| * t) :=
                mul_le_mul_of_nonneg_left hv_bd (Real.exp_pos _).le
            _ < (ε / Real.exp (|ε₁| * t)) * Real.exp (|ε₁| * t) :=
                mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
            _ = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'
        have hlim0 := hψ_lim.mul hzero_uv
        rw [mul_zero] at hlim0
        change Tendsto _ atTop (𝓝 (χ (Φ t a) * expExt Z))
        rw [hZ_top, expExt_top, mul_zero]
        exact hlim0
      · have hae_fin : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)),
            occupationPenalty ε₂ χ (Φ r a) ≠ ⊤ :=
          (ae_lt_top (measurable_occupationPenalty ε₂ hχ_c2.continuous.measurable
            |>.comp hΦ_cont.measurable) hZ_top).mono fun _ h ↦ h.ne
        have hae_pos : ∀ᵐ r ∂(volume.restrict (Ioc 0 t)), 0 < χ (Φ r a) :=
          hae_fin.mono fun r hr ↦ by
            by_contra! hle
            exact hr (occupationPenalty_of_le_zero hε₂_pos hle)
        have hv_int_lim : Tendsto (fun n ↦ ∫ r in (0 : ℝ)..t, v n (Φ r a)) atTop (𝓝 0) := by
          simp_rw [intervalIntegral.integral_of_le ht]
          have hzero_int : (∫ _ in Ioc 0 t, (0 : ℝ)) = 0 := by simp
          conv_rhs => rw [← hzero_int]
          refine tendsto_integral_of_dominated_convergence (bound := fun _ ↦ |ε₁|)
            (fun n ↦ ((hv_cont n).measurable.comp hΦ_cont.measurable).aestronglyMeasurable)
            (integrableOn_const (C := |ε₁|)
              (hs := (measure_Ioc_lt_top (μ := volume) (a := (0 : ℝ)) (b := t)).ne)
              (hC := by simp))
            (fun n ↦ .of_forall fun r ↦ ?_) ?_
          · rw [Real.norm_eq_abs]; dsimp only [v]
            rw [abs_mul, abs_div, abs_of_pos (hδ_pos n),
              abs_of_pos (by linarith [hχ_nonneg (Φ r a), hδ_pos n] : 0 < χ (Φ r a) + δ n)]
            exact mul_le_of_le_one_right (abs_nonneg _)
              ((div_le_one (by linarith [hχ_nonneg (Φ r a), hδ_pos n])).mpr
                (by linarith [hχ_nonneg (Φ r a)]))
          · filter_upwards [hae_pos] with r hr
            have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
            simpa [v] using tendsto_const_nhds.mul
              (hδ_lim.div (tendsto_const_nhds.add hδ_lim) (by linarith : χ (Φ r a) + 0 ≠ 0))
        have hexp_v_lim : Tendsto (fun n ↦ Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a))) atTop
            (𝓝 1) := by
          have h1 : Tendsto (fun n ↦ Real.exp (-∫ r in (0 : ℝ)..t, v n (Φ r a))) atTop
              (𝓝 (Real.exp (-0))) := Real.continuous_exp.continuousAt.tendsto.comp hv_int_lim.neg
          simpa using h1
        simpa [Z] using hψ_lim.mul (hexp_u_lim.mul hexp_v_lim)
  exact tendsto_nhds_unique (hlhs_lim.congr fun n ↦ hfk_n n) hrhs_lim

/-- **Singular occupation-penalty Feynman–Kac propagation**: if `0 ≤ χ ≤ 1` is `C²` with
bounded derivatives `Dχ, D²χ`, `-(L₀ χ y) = α χ y + β`, and `β ≤ 0` (`ε₂ = -β ≥ 0`), then for
all `t ≥ 0` and `x : Euc(d)`,
`killedFeynmanKacExt A φ₁ (occupationPenalty ⟨-β, _⟩ χ) χ t x = Real.exp (-(α + β) * t) * χ x`. -/
theorem killedFeynmanKacExt_occupationPenalty_of_shiftScale {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ)
    (hχ_nonneg : ∀ y, 0 ≤ χ y) (hχ_le_one : ∀ y, χ y ≤ 1)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ M₁) (hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ M₂)
    {α β : ℝ} (hβ : β ≤ 0)
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ (occupationPenalty ⟨-β, neg_nonneg.mpr hβ⟩ χ) χ t x =
      Real.exp (-(α + β) * t) * χ x := by
  rcases eq_or_lt_of_le hβ with hβ0 | hβ_neg
  · have hq0 : occupationPenalty ⟨-β, neg_nonneg.mpr hβ⟩ χ = 0 := by
      have h0 : (⟨-β, neg_nonneg.mpr hβ⟩ : ℝ≥0) = 0 := Subtype.ext (by simp [hβ0])
      ext y
      change occupationPenalty ⟨-β, neg_nonneg.mpr hβ⟩ χ y = 0
      rw [h0]
      exact occupationPenalty_zero_left χ y
    rw [hq0, killedFeynmanKacExt_q_zero, ← killedFeynmanKac_q_zero]
    have hχ_bd : ∀ y, |χ y| ≤ 1 := fun y ↦ abs_le.mpr ⟨by linarith [hχ_nonneg y], hχ_le_one y⟩
    have heq := killedFeynmanKac_eq_exp_mul_of_eigen hA hφ₁ hχ_c2 hχ_bd hM₁ hM₂ hχ_d1 hχ_d2
      continuous_const (q := 0) (M_q := 0) (fun _ ↦ by simp) α (fun y ↦ by
        have hy := hshift y
        simp only [Pi.zero_apply, zero_mul, add_zero, hβ0] at hy ⊢
        exact hy) ht x
    simpa [hβ0] using heq
  · exact killedFeynmanKacExt_occupationPenalty_of_shiftScale_pos_beta hA hφ₁ hχ_c2 hχ_nonneg
      hχ_le_one hM₁ hM₂ hχ_d1 hχ_d2 hβ_neg hshift ht x

end SingularShiftScale

/-! ### Section 3: Automatic sign bounds from local extrema -/

section ExtremumSigns

/-- At any local minimum `x₀` of a `C²` function `f : Euc(d) → ℝ`, the gradient vanishes and
`kolmogorovOperator A φ₁ 0 x₀ (f x₀) (∇ f x₀) (spatialHessianMatrix (fun _ ↦ f) 0 x₀) ≥ 0`
for any `A.PosSemidef`. -/
theorem kolmogorovOperator_nonneg_of_isLocalMin {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (φ₁ : Euc(d) → Euc(d)) {f : Euc(d) → ℝ} {x₀ : Euc(d)}
    (hf_c2 : ContDiff ℝ 2 f) (hmin : IsLocalMin f x₀) :
    ∇ f x₀ = 0 ∧
      0 ≤ kolmogorovOperator A φ₁ 0 x₀ (f x₀) (∇ f x₀)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₀) := by
  have hmax : IsLocalMax (fun x ↦ (0 : ℝ) - f x) x₀ := by
    simpa [IsLocalMax, IsMaxFilter, IsMinFilter, IsLocalMin] using hmin.neg
  have hres := TauCeti.PDE.grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub
    (u := fun _ _ ↦ (0 : ℝ)) (φ := fun _ ↦ f) (t₀ := (0 : ℝ)) contDiffAt_const hf_c2.contDiffAt
    hmax
  have hgrad : ∇ f x₀ = 0 := by
    simpa [gradient] using hres.1.symm
  have hhess : (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₀).PosSemidef := by
    have h0 : TauCeti.PDE.spatialHessianMatrix (fun (_ : ℝ) (_ : Euc(d)) ↦ (0 : ℝ)) 0 x₀ = 0 := by
      ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
    have hle := hres.2
    rw [h0, Matrix.le_iff, sub_zero] at hle
    exact hle
  refine ⟨hgrad, ?_⟩
  rw [kolmogorovOperator_apply, hgrad, inner_zero_left, zero_add]
  exact sum_mul_nonneg_of_posSemidef hA hhess

/-- At any local maximum `x₁` of a `C²` function `f : Euc(d) → ℝ`, the gradient vanishes and
`kolmogorovOperator A φ₁ 0 x₁ (f x₁) (∇ f x₁) (spatialHessianMatrix (fun _ ↦ f) 0 x₁) ≤ 0`
for any `A.PosSemidef`. -/
theorem kolmogorovOperator_nonpos_of_isLocalMax {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (φ₁ : Euc(d) → Euc(d)) {f : Euc(d) → ℝ} {x₁ : Euc(d)}
    (hf_c2 : ContDiff ℝ 2 f) (hmax : IsLocalMax f x₁) :
    ∇ f x₁ = 0 ∧
      kolmogorovOperator A φ₁ 0 x₁ (f x₁) (∇ f x₁)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₁) ≤ 0 := by
  have hres := TauCeti.PDE.grad_eq_and_spatialHessianMatrix_le_of_isLocalMax_sub
    (u := fun _ ↦ f) (φ := fun _ _ ↦ (0 : ℝ)) (t₀ := (0 : ℝ)) hf_c2.contDiffAt contDiffAt_const
    (by simpa using hmax)
  have hgrad : ∇ f x₁ = 0 := by simpa [gradient] using hres.1
  have hhess : (-TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₁).PosSemidef := by
    have h0 : TauCeti.PDE.spatialHessianMatrix (fun (_ : ℝ) (_ : Euc(d)) ↦ (0 : ℝ)) 0 x₁ = 0 := by
      ext i j; simp [TauCeti.PDE.spatialHessianMatrix_apply]
    have hle := hres.2
    rw [h0, Matrix.le_iff, zero_sub] at hle
    exact hle
  refine ⟨hgrad, ?_⟩
  have hneg_sum : 0 ≤ ∑ i : Fin d, ∑ j : Fin d,
      A i j * (-TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₁) i j :=
    sum_mul_nonneg_of_posSemidef hA hhess
  rw [kolmogorovOperator_apply, hgrad, inner_zero_left, zero_add]
  have hsum_neg : ∑ i : Fin d, ∑ j : Fin d,
      A i j * (-TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₁) i j =
      -(∑ i : Fin d, ∑ j : Fin d,
        A i j * TauCeti.PDE.spatialHessianMatrix (fun _ ↦ f) 0 x₁ i j) := by
    simp_rw [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  linarith

/-- **Automatic sign bounds for shift-scale membership functions**: if `0 ≤ χ ≤ 1` is `C²`,
attains `0` at `x₀` and `1` at `x₁`, and satisfies `-(L₀ χ y) = α χ y + β`, then `β ≤ 0` and
`0 ≤ α + β`. -/
theorem shiftScale_signs_of_zero_one {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosSemidef) (φ₁ : Euc(d) → Euc(d)) {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ)
    (hχ_nonneg : ∀ y, 0 ≤ χ y) (hχ_le_one : ∀ y, χ y ≤ 1)
    {x₀ x₁ : Euc(d)} (hx₀ : χ x₀ = 0) (hx₁ : χ x₁ = 1) {α β : ℝ}
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β) :
    β ≤ 0 ∧ 0 ≤ α + β := by
  have hmin : IsLocalMin χ x₀ :=
    Filter.Eventually.of_forall fun y ↦ hx₀.symm ▸ hχ_nonneg y
  have hmax : IsLocalMax χ x₁ :=
    Filter.Eventually.of_forall fun y ↦ hx₁.symm ▸ hχ_le_one y
  have h0 := (kolmogorovOperator_nonneg_of_isLocalMin hA φ₁ hχ_c2 hmin).2
  have h1 := (kolmogorovOperator_nonpos_of_isLocalMax hA φ₁ hχ_c2 hmax).2
  rw [hx₀] at h0
  rw [hx₁] at h1
  have hs0 := hshift x₀
  have hs1 := hshift x₁
  rw [hx₀, mul_zero, zero_add] at hs0
  rw [hx₁, mul_one] at hs1
  exact ⟨by linarith, by linarith⟩

/-- **Singular occupation-penalty identity with automatically inferred signs**: if `0 ≤ χ ≤ 1`
is `C²` with bounded `Dχ, D²χ`, attains `0` and `1`, and `-(L₀ χ y) = α χ y + β`, then
`β ≤ 0`, `0 ≤ α + β`, and `killedFeynmanKacExt` with `occupationPenalty ⟨-β, _⟩ χ` propagates
`χ` by `Real.exp (-(α + β) * t) * χ x` for all `t ≥ 0` and `x : Euc(d)`. -/
theorem killedFeynmanKacExt_occupationPenalty_of_shiftScale_extrema {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosSemidef)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {χ : Euc(d) → ℝ} (hχ_c2 : ContDiff ℝ 2 χ)
    (hχ_nonneg : ∀ y, 0 ≤ χ y) (hχ_le_one : ∀ y, χ y ≤ 1)
    {x₀ x₁ : Euc(d)} (hx₀ : χ x₀ = 0) (hx₁ : χ x₁ = 1)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hχ_d1 : ∀ y, ‖fderiv ℝ χ y‖ ≤ M₁) (hχ_d2 : ∀ y, ‖fderiv ℝ (fderiv ℝ χ) y‖ ≤ M₂)
    {α β : ℝ}
    (hshift : ∀ y, -kolmogorovOperator A φ₁ 0 y (χ y) (∇ χ y)
        (TauCeti.PDE.spatialHessianMatrix (fun _ ↦ χ) 0 y) = α * χ y + β)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    let signs := shiftScale_signs_of_zero_one hA φ₁ hχ_c2 hχ_nonneg hχ_le_one hx₀ hx₁ hshift
    β ≤ 0 ∧ 0 ≤ α + β ∧
      killedFeynmanKacExt A φ₁ (occupationPenalty ⟨-β, neg_nonneg.mpr signs.1⟩ χ) χ t x =
        Real.exp (-(α + β) * t) * χ x := by
  have hsigns := shiftScale_signs_of_zero_one hA φ₁ hχ_c2 hχ_nonneg hχ_le_one hx₀ hx₁ hshift
  refine ⟨hsigns.1, hsigns.2, killedFeynmanKacExt_occupationPenalty_of_shiftScale hA hφ₁ hχ_c2
    hχ_nonneg hχ_le_one hM₁ hM₂ hχ_d1 hχ_d2 hsigns.1 hshift ht x⟩

end ExtremumSigns

/-! ### Section 4: Hard-set `δ₀` reduction, topological sandwich, and 1D non-exponentiality -/

section HardSetHoldingProbability

/-- Classical hard-set holding probability
`p_{1_S}(x, t) = E[1_S(Φ_t(x)) * δ_0(∫_0^t (1 - 1_S(Φ_r(x))) dr)]`. -/
def hardSetHoldingProb {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (t : ℝ) (x : Euc(d)) : ℝ :=
  ∫ a, S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
    deltaZeroIndicator (∫ r in (0 : ℝ)..t,
      1 - S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
    ∂(canonicalBrownianMeasure d)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.hardSetHoldingProb`. -/
theorem hardSetHoldingProb_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (t : ℝ) :
    hardSetHoldingProb A φ₁ S t = fun x ↦
      ∫ a, S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        deltaZeroIndicator (∫ r in (0 : ℝ)..t,
          1 - S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by ext x; rw [hardSetHoldingProb]

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.hardSetHoldingProb`. -/
@[grind =]
theorem hardSetHoldingProb_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (t : ℝ) (x : Euc(d)) :
    hardSetHoldingProb A φ₁ S t x =
      ∫ a, S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
          (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t) *
        deltaZeroIndicator (∫ r in (0 : ℝ)..t,
          1 - S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
            (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r))
        ∂(canonicalBrownianMeasure d) := by rw [hardSetHoldingProb]

/-- At `t = 0`, `hardSetHoldingProb A φ₁ S 0 x = S.indicator 1 x`. -/
theorem hardSetHoldingProb_zero {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (x : Euc(d)) :
    hardSetHoldingProb A φ₁ S 0 x = S.indicator (fun _ ↦ (1 : ℝ)) x := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  simp [hardSetHoldingProb_apply]

/-- Nonnegativity of `hardSetHoldingProb`. -/
theorem hardSetHoldingProb_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (t : ℝ) (x : Euc(d)) :
    0 ≤ hardSetHoldingProb A φ₁ S t x :=
  integral_nonneg fun _ ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (deltaZeroIndicator_nonneg _)

/-- Upper bound `hardSetHoldingProb A φ₁ S t x ≤ 1`. -/
theorem hardSetHoldingProb_le_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (φ₁ : Euc(d) → Euc(d))
    (S : Set (Euc(d))) (t : ℝ) (x : Euc(d)) :
    hardSetHoldingProb A φ₁ S t x ≤ 1 := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rw [hardSetHoldingProb_apply]
  have hind_le : ∀ y : Euc(d), S.indicator (fun _ ↦ (1 : ℝ)) y ≤ 1 := fun y ↦ by
    by_cases h : y ∈ S <;> simp [h]
  refine (integral_mono_of_nonneg (.of_forall fun _ ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _) (deltaZeroIndicator_nonneg _))
    (integrable_const (1 : ℝ)) (.of_forall fun a ↦
      (mul_le_mul_of_nonneg_right (hind_le _) (deltaZeroIndicator_nonneg _)).trans
        (by simpa using deltaZeroIndicator_le_one _))).trans_eq (by simp)

/-- **Hard-set `δ₀` reduction**: for `0 < ε₂`, measurable `S`, and `t ≥ 0`,
`killedFeynmanKacExt` with `occupationPenalty ε₂ (S.indicator 1)` equals `hardSetHoldingProb`. -/
theorem killedFeynmanKacExt_occupationPenalty_indicator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (φ₁ : Euc(d) → Euc(d)) {ε₂ : ℝ≥0} (hε₂ : 0 < ε₂) {S : Set (Euc(d))} (hS : MeasurableSet S)
    {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    killedFeynmanKacExt A φ₁ (occupationPenalty ε₂ (S.indicator fun _ ↦ 1))
      (S.indicator fun _ ↦ 1) t x = hardSetHoldingProb A φ₁ S t x := by
  have hW := isStandardBrownianVec_canonical d
  rw [killedFeynmanKacExt_apply, hardSetHoldingProb_apply]
  refine integral_congr_ae (.of_forall fun a ↦ ?_)
  dsimp only
  congr 1
  have hBw : Continuous (fun s ↦
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  let γ : ℝ → Euc(d) := fun r ↦ pathwiseFlow φ₁
    (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r
  have hγ_cont : Continuous γ := continuous_pathwiseFlow φ₁ hBw x
  have hγ_meas : MeasurableSet (γ ⁻¹' Sᶜ) := (MeasurableSet.compl hS).preimage hγ_cont.measurable
  let m : ℝ≥0∞ := (volume.restrict (Ioc 0 t)) (γ ⁻¹' Sᶜ)
  have hm_lt_top : m < ⊤ := by
    refine lt_of_le_of_lt (measure_mono (subset_univ _)) ?_
    simp [Real.volume_Ioc]
  have heq_pen : (fun r ↦ occupationPenalty ε₂ (S.indicator fun _ ↦ 1) (γ r)) =
      (γ ⁻¹' Sᶜ).indicator (fun _ ↦ (⊤ : ℝ≥0∞)) := by
    funext r
    rw [occupationPenalty_indicator hε₂ S (γ r)]
    by_cases hr : γ r ∈ S <;> simp [hr]
  have hlhs : ∫⁻ r in Ioc 0 t, occupationPenalty ε₂ (S.indicator fun _ ↦ 1) (γ r) = ⊤ * m := by
    change ∫⁻ r in Ioc 0 t, occupationPenalty ε₂ (S.indicator fun _ ↦ 1) (γ r) ∂volume = ⊤ * m
    rw [heq_pen, lintegral_indicator_const hγ_meas]
  have heq_sub : (fun r ↦ 1 - S.indicator (fun _ ↦ (1 : ℝ)) (γ r)) =
      (γ ⁻¹' Sᶜ).indicator (fun _ ↦ (1 : ℝ)) := by
    funext r
    by_cases hr : γ r ∈ S <;> simp [hr]
  have hrhs : ∫ r in (0 : ℝ)..t, (1 - S.indicator (fun _ ↦ (1 : ℝ)) (γ r)) = m.toReal := by
    rw [intervalIntegral.integral_of_le ht, heq_sub, integral_indicator hγ_meas,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [hlhs, hrhs]
  by_cases hm0 : m = 0
  · simp [hm0]
  · have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hm_lt_top.ne
    rw [ENNReal.top_mul hm0, expExt_top, deltaZeroIndicator_of_ne_zero hm_pos.ne']

/-- **Measure representation of `hardSetHoldingProb`**: for measurable `S` and `t ≥ 0`,
`hardSetHoldingProb A φ₁ S t x` equals the probability of trajectories ending in `S` whose
occupation time outside `S` on `[0, t]` vanishes. -/
theorem hardSetHoldingProb_eq_measure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {S : Set (Euc(d))} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    hardSetHoldingProb A φ₁ S t x =
      (canonicalBrownianMeasure d).real {a | pathwiseFlow φ₁ (fun s ↦
          Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x t ∈ S ∧
        (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁ (fun s ↦
          Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)) = 0} := by
  have hW := isStandardBrownianVec_canonical d
  let B := diffSqrt A
  let Φ : ℝ → canonicalBrownianSpace d → Euc(d) := fun r a ↦
    pathwiseFlow φ₁ (fun s ↦ Matrix.toEuclideanLin B (canonicalBrownianProcess d s a)) x r
  let E : Set (canonicalBrownianSpace d) :=
    {a | Φ t a ∈ S ∧ (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (Φ r a)) = 0}
  have hm_Phi : Measurable (fun a ↦ Φ t a) :=
    IsStandardBrownianVec.measurable_pathwiseFlow hW hφ₁ B x ht
  have hm_int : Measurable (fun a ↦ ∫ r in (0 : ℝ)..t,
      1 - S.indicator (fun _ ↦ (1 : ℝ)) (Φ r a)) :=
    measurable_intervalIntegral_flow_at_loc hW B hφ₁
      (measurable_const.sub (measurable_const.indicator hS)) ht x
  have hE_meas : MeasurableSet E :=
    (hS.preimage hm_Phi).inter (hm_int (measurableSet_singleton 0))
  have heq : (fun a ↦ S.indicator (fun _ ↦ (1 : ℝ)) (Φ t a) *
      deltaZeroIndicator (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (Φ r a))) =
      E.indicator (1 : canonicalBrownianSpace d → ℝ) := by
    funext a
    by_cases ha1 : Φ t a ∈ S <;> by_cases ha2 :
        (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (Φ r a)) = 0 <;>
      simp [E, ha1, ha2, deltaZeroIndicator_def]
  rw [hardSetHoldingProb_apply]
  change ∫ a, S.indicator (fun _ ↦ (1 : ℝ)) (Φ t a) *
      deltaZeroIndicator (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (Φ r a))
      ∂(canonicalBrownianMeasure d) = (canonicalBrownianMeasure d).real E
  rw [heq, MeasureTheory.integral_indicator_one hE_meas]

/-- Lower bound of the topological staying-probability sandwich: for open `S` and `t ≥ 0`, the
probability of remaining in `S` on `[0, t]` is at most `hardSetHoldingProb A φ₁ S t x`. -/
theorem measure_stay_le_hardSetHoldingProb {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {S : Set (Euc(d))} (hS : IsOpen S) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    (canonicalBrownianMeasure d).real {a | ∀ r ∈ Icc 0 t, pathwiseFlow φ₁ (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r ∈ S} ≤
      hardSetHoldingProb A φ₁ S t x := by
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  rw [hardSetHoldingProb_eq_measure A hφ₁ hS.measurableSet ht x]
  refine measureReal_mono ?_
  intro a ha
  refine ⟨ha t ⟨ht, le_rfl⟩, ?_⟩
  have hcongr : (∫ r in (0 : ℝ)..t, 1 - S.indicator (fun _ ↦ (1 : ℝ)) (pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r)) =
      ∫ _ in (0 : ℝ)..t, (0 : ℝ) :=
    intervalIntegral.integral_congr fun r hr ↦ by
      rw [uIcc_of_le ht] at hr
      simp [ha r hr]
  rw [hcongr, intervalIntegral.integral_zero]

/-- Upper bound of the topological staying-probability sandwich: for open `S` and `t ≥ 0`,
`hardSetHoldingProb A φ₁ S t x` is at most the probability of remaining in `closure S` on
`[0, t]`. -/
theorem hardSetHoldingProb_le_measure_stay_closure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {φ₁ : Euc(d) → Euc(d)} {K : ℝ≥0} (hφ₁ : LipschitzWith K φ₁)
    {S : Set (Euc(d))} (hS : IsOpen S) {t : ℝ} (ht : 0 ≤ t) (x : Euc(d)) :
    hardSetHoldingProb A φ₁ S t x ≤
      (canonicalBrownianMeasure d).real {a | ∀ r ∈ Icc 0 t, pathwiseFlow φ₁ (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x r ∈ closure S} := by
  have hW := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) := hW.isProbabilityMeasure
  rw [hardSetHoldingProb_eq_measure A hφ₁ hS.measurableSet ht x]
  refine measureReal_mono ?_
  rintro a ⟨ha_t, ha_int⟩ r₀ hr₀
  by_contra hnot
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hr0 : r₀ = 0 := le_antisymm hr₀.2 hr₀.1
    subst hr0
    exact hnot (subset_closure ha_t)
  · have hBw : Continuous (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) :=
      (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp
        (hW.continuous_path a)
    let γ := pathwiseFlow φ₁
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) x
    have hγ_cont : Continuous γ := continuous_pathwiseFlow φ₁ hBw x
    have hU_open : IsOpen {r : ℝ | γ r ∉ closure S} :=
      isClosed_closure.isOpen_compl.preimage hγ_cont
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hU_open r₀ hnot
    let a₀ : ℝ := max 0 (r₀ - δ / 2)
    let b₀ : ℝ := min t (r₀ + δ / 2)
    have ha₀_nn : 0 ≤ a₀ := le_max_left _ _
    have hb₀_le : b₀ ≤ t := min_le_left _ _
    have hab_lt : a₀ < b₀ := by
      refine max_lt (lt_min ht_pos (by linarith [hr₀.1])) (lt_min (by linarith [hr₀.2]) ?_)
      linarith
    have hsub_u : Icc a₀ b₀ ⊆ {r : ℝ | γ r ∉ closure S} := fun r hr ↦
      hδ_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have h1 := (le_max_right 0 (r₀ - δ / 2)).trans hr.1
        have h2 := hr.2.trans (min_le_right t (r₀ + δ / 2))
        constructor <;> linarith)
    let g : ℝ → ℝ := fun r ↦ 1 - S.indicator (fun _ ↦ (1 : ℝ)) (γ r)
    have hg_nonneg : ∀ r, 0 ≤ g r := fun r ↦ by
      dsimp only [g]; by_cases h : γ r ∈ S <;> simp [h]
    have hg_one : ∀ r ∈ Icc a₀ b₀, g r = 1 := fun r hr ↦ by
      have hnotS : γ r ∉ S := fun hmem ↦ (hsub_u hr) (subset_closure hmem)
      simp [g, hnotS]
    have hgi : IntervalIntegrable g volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      refine IntegrableOn.of_bound measure_Ioc_lt_top ?_ 1 (.of_forall fun r ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_nonneg r)]
        dsimp only [g]; by_cases h : γ r ∈ S <;> simp [h])
      exact (measurable_const.sub ((measurable_const.indicator hS.measurableSet).comp
        hγ_cont.measurable)).aestronglyMeasurable
    have hpos_int : 0 < ∫ r in (0 : ℝ)..t, g r := by
      have h0b : uIcc 0 a₀ ⊆ uIcc 0 b₀ := by
        rw [uIcc_of_le ha₀_nn, uIcc_of_le (ha₀_nn.trans hab_lt.le)]
        exact Icc_subset_Icc_right hab_lt.le
      have hab_t : uIcc a₀ b₀ ⊆ uIcc 0 b₀ := by
        rw [uIcc_of_le hab_lt.le, uIcc_of_le (ha₀_nn.trans hab_lt.le)]
        exact Icc_subset_Icc_left ha₀_nn
      have h0b_t : uIcc 0 b₀ ⊆ uIcc 0 t := by
        rw [uIcc_of_le (ha₀_nn.trans hab_lt.le), uIcc_of_le ht]
        exact Icc_subset_Icc_right hb₀_le
      have hbt_t : uIcc b₀ t ⊆ uIcc 0 t := by
        rw [uIcc_of_le hb₀_le, uIcc_of_le ht]
        exact Icc_subset_Icc_left (ha₀_nn.trans hab_lt.le)
      have hsub1 : (∫ r in (0 : ℝ)..a₀, g r) + (∫ r in a₀..b₀, g r) = ∫ r in (0 : ℝ)..b₀, g r :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgi.mono_set (h0b.trans h0b_t)) (hgi.mono_set (hab_t.trans h0b_t))
      have hsub2 : (∫ r in (0 : ℝ)..b₀, g r) + (∫ r in b₀..t, g r) = ∫ r in (0 : ℝ)..t, g r :=
        intervalIntegral.integral_add_adjacent_intervals
          (hgi.mono_set h0b_t) (hgi.mono_set hbt_t)
      have hp1 : 0 ≤ ∫ r in (0 : ℝ)..a₀, g r :=
        intervalIntegral.integral_nonneg ha₀_nn fun r _ ↦ hg_nonneg r
      have hp3 : 0 ≤ ∫ r in b₀..t, g r :=
        intervalIntegral.integral_nonneg hb₀_le fun r _ ↦ hg_nonneg r
      have hp2 : ∫ r in a₀..b₀, g r = b₀ - a₀ := by
        have hcongr : ∫ r in a₀..b₀, g r = ∫ _ in a₀..b₀, (1 : ℝ) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le hab_lt.le] at hr; exact hg_one r hr
        rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith
    exact hpos_int.ne' ha_int

private lemma diffSqrt_half_one (d : ℕ) :
    diffSqrt ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
  rw [diffSqrt_def]
  have h1 : (2 : ℝ) • ((1 / 2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) = 1 := by
    rw [smul_smul]; norm_num
  rw [h1]
  exact CFC.sqrt_unique (a := (1 : Matrix (Fin d) (Fin d) ℝ))
    (b := (1 : Matrix (Fin d) (Fin d) ℝ)) (mul_one _) Matrix.PosSemidef.one.nonneg

private lemma pathwiseFlow_zero_drift_canonical {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (a : canonicalBrownianSpace d) (r : ℝ) :
    pathwiseFlow (0 : Euc(d) → Euc(d))
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) 0 r =
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d r a) := by
  have hW := isStandardBrownianVec_canonical d
  have hBw : Continuous (fun s ↦
      Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess d s a)) :=
    (Matrix.toEuclideanLin (diffSqrt A)).continuous_of_finiteDimensional.comp (hW.continuous_path a)
  have hlip0 : LipschitzWith 0 (0 : Euc(d) → Euc(d)) :=
    LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
  have heq := pathwiseFlow_eq_integral hlip0 hBw 0 r
  simpa [hW.init_zero] using heq

/-- **1D Brownian hard-set non-exponentiality (refuting equality in Eq. `approx`)**:
for any `L > 0` and open ball `S = {y : Euc(1) | |y 0| < L}` around `0` under 1D standard
Brownian motion (`A = (1 / 2) • 1`, `φ₁ = 0`):
1. For every `t > 0`,
   `1 - 2 * Real.exp (-9 * L ^ 2 / (32 * t)) ≤ hardSetHoldingProb ((1/2)•1) 0 S t 0`.
2. For every `ε : ℝ`,
   `¬ (∀ t ≥ 0, hardSetHoldingProb ((1/2)•1) 0 S t 0 = S.indicator 1 0 * Real.exp (-ε * t))`. -/
theorem not_hardSetHoldingProb_eq_exp_1d {L : ℝ} (hL : 0 < L) :
    let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let S : Set (Euc(1)) := {y | |y 0| < L}
    (∀ t > 0, 1 - 2 * Real.exp (-9 * L ^ 2 / (32 * t)) ≤ hardSetHoldingProb A 0 S t 0) ∧
    (∀ ε : ℝ, ¬ (∀ t ≥ 0,
      hardSetHoldingProb A 0 S t 0 = S.indicator (fun _ ↦ (1 : ℝ)) 0 * Real.exp (-ε * t))) := by
  dsimp only
  let A : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let S : Set (Euc(1)) := {y | |y 0| < L}
  have hW := isStandardBrownianVec_canonical 1
  have : IsProbabilityMeasure (canonicalBrownianMeasure 1) := hW.isProbabilityMeasure
  let P := canonicalBrownianMeasure 1
  let B : ℝ≥0 → canonicalBrownianSpace 1 → ℝ := fun r a ↦ canonicalBrownianProcess 1 r a 0
  have hB : IsPreBrownianReal B P := hW.coord_preBrownian 0
  have hB_meas : ∀ t : ℝ≥0, StronglyMeasurable (B t) := fun t ↦
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp
      (hW.measurable_eval t)).stronglyMeasurable
  have hB_filt : TauCeti.Probability.IsFilteredPreBrownianReal
      (Filtration.natural B hB_meas) B P := hB.isFilteredPreBrownianReal_natural hB_meas
  have hB_cont : ∀ a, Continuous (fun t : ℝ≥0 ↦ B t a) := fun a ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      ((hW.continuous_path a).comp continuous_subtype_val)
  have hS_open : IsOpen S := isOpen_lt
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)) continuous_const
  have hflow_eval : ∀ r a, pathwiseFlow (0 : Euc(1) → Euc(1))
      (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess 1 s a)) 0 r =
      canonicalBrownianProcess 1 r a := fun r a ↦ by
    rw [pathwiseFlow_zero_drift_canonical A a r]
    dsimp only [A]
    rw [diffSqrt_half_one 1]
    ext i
    simp
  have hlb : ∀ t > 0, 1 - 2 * Real.exp (-9 * L ^ 2 / (32 * t)) ≤
      hardSetHoldingProb A 0 S t 0 := fun t ht ↦ by
    let T : ℝ≥0 := ⟨t, ht.le⟩
    let L₀ : ℝ := (3 / 4 : ℝ) * L
    have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
    have hL₀_lt : L₀ < L := by dsimp only [L₀]; linarith
    let θ : ℝ := L₀ / t
    let ε : ℝ≥0 := ⟨Real.exp (L₀ ^ 2 / (2 * t)), (Real.exp_pos _).le⟩
    have hε_pos : (0 : ℝ) < ε := Real.exp_pos _
    have hM_bound : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        P {a | ∃ r ≤ T, L₀ < σ * B r a} ≤ ENNReal.ofReal (Real.exp (-L₀ ^ 2 / (2 * t))) :=
      fun σ hσ ↦ by
        let M := TauCeti.Probability.exponentialMartingale (σ * θ) B
        have hM_mart : Martingale M (Filtration.natural B hB_meas) P :=
          hB_filt.martingale_exponentialMartingale (σ * θ)
        have hM_cont : ∀ᵐ a ∂P, ∀ r < T,
            ContinuousWithinAt (fun u ↦ M u a) (Ioi r) r :=
          .of_forall fun a r _ ↦ by
            have hc : Continuous (fun u : ℝ≥0 ↦ M u a) := by
              simp_rw [M, TauCeti.Probability.exponentialMartingale_def]
              exact Real.continuous_exp.comp
                ((continuous_const.mul (hB_cont a)).sub
                  ((continuous_const.mul NNReal.continuous_coe).div_const 2))
            exact hc.continuousAt.continuousWithinAt
        have hdoob := hM_mart.submartingale.mul_measure_exists_le_lt_le
          (fun r a ↦ (TauCeti.Probability.exponentialMartingale_pos (σ * θ) B r a).le)
          hM_cont ε
        rw [hB.integral_exponentialMartingale (σ * θ) T, ENNReal.ofReal_one] at hdoob
        have hsub : {a | ∃ r ≤ T, L₀ < σ * B r a} ⊆ {a | ∃ r ≤ T, (ε : ℝ) < M r a} := by
          rintro a ⟨r, hrT, hBr⟩
          refine ⟨r, hrT, ?_⟩
          have hr_le : (r : ℝ) ≤ t := NNReal.coe_le_coe.mpr hrT
          have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
          have hexp_arg : L₀ ^ 2 / (2 * t) < (σ * θ) * B r a - (σ * θ) ^ 2 * (r : ℝ) / 2 := by
            have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
            have heq1 : (σ * θ) * B r a = θ * (σ * B r a) := by ring
            have heq2 : (σ * θ) ^ 2 * (r : ℝ) / 2 = θ ^ 2 * (r : ℝ) / 2 := by
              rw [mul_pow, hσ2, one_mul]
            rw [heq1, heq2]
            have hlt1 : θ * L₀ < θ * (σ * B r a) := mul_lt_mul_of_pos_left hBr hθ_pos
            have hle2 : θ ^ 2 * (r : ℝ) / 2 ≤ θ ^ 2 * t / 2 := by
              gcongr
            have heq3 : θ * L₀ - θ ^ 2 * t / 2 = L₀ ^ 2 / (2 * t) := by
              dsimp only [θ]; field_simp [ht.ne']; ring
            linarith
          simp only [M, TauCeti.Probability.exponentialMartingale_def, ε]
          exact Real.exp_lt_exp.mpr hexp_arg
        have hmul_le : P {a | ∃ r ≤ T, L₀ < σ * B r a} * (ε : ℝ≥0∞) ≤ 1 := by
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)).trans hdoob
        have hε_nn_pos : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) := ENNReal.coe_pos.mpr hε_pos
        have hε_ne_top : (ε : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
        have hdiv : P {a | ∃ r ≤ T, L₀ < σ * B r a} ≤ (ε : ℝ≥0∞)⁻¹ := by
          rw [← one_div]
          exact (ENNReal.le_div_iff_mul_le (Or.inl hε_nn_pos.ne') (Or.inl hε_ne_top)).mpr hmul_le
        refine hdiv.trans_eq ?_
        have hε_eq : (ε : ℝ≥0∞) = ENNReal.ofReal (Real.exp (L₀ ^ 2 / (2 * t))) :=
          (ENNReal.ofReal_coe_nnreal).symm
        rw [hε_eq, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
        congr 2
        ring
    let E_stay := {a : canonicalBrownianSpace 1 | ∀ r ∈ Icc 0 t,
      pathwiseFlow (0 : Euc(1) → Euc(1)) (fun s ↦
        Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess 1 s a)) 0 r ∈ S}
    let E_exit := {a : canonicalBrownianSpace 1 | ∃ r ≤ T, L₀ < B r a} ∪
      {a : canonicalBrownianSpace 1 | ∃ r ≤ T, L₀ < (-1 : ℝ) * B r a}
    have hcomp_sub : E_stayᶜ ⊆ E_exit := fun a ha ↦ by
      simp only [E_stay, mem_compl_iff, mem_ofPred_eq, not_forall] at ha
      obtain ⟨r, hr, hnotS⟩ := ha
      rw [hflow_eval r a] at hnotS
      simp only [S, mem_ofPred_eq, not_lt] at hnotS
      let r' : ℝ≥0 := ⟨r, hr.1⟩
      have hr'T : r' ≤ T := NNReal.coe_le_coe.mp hr.2
      have hBr : L ≤ |B r' a| := hnotS
      rcases le_abs.mp hBr with hpos | hneg
      · exact Or.inl ⟨r', hr'T, hL₀_lt.trans_le hpos⟩
      · exact Or.inr ⟨r', hr'T, hL₀_lt.trans_le (by linarith)⟩
    have hE_exit_le : P E_exit ≤ 2 * ENNReal.ofReal (Real.exp (-L₀ ^ 2 / (2 * t))) :=
      (measure_union_le _ _).trans (by
        rw [two_mul]
        exact add_le_add (by simpa using hM_bound 1 (Or.inl rfl)) (hM_bound (-1) (Or.inr rfl)))
    have hE_exit_real : P.real E_exit ≤ 2 * Real.exp (-L₀ ^ 2 / (2 * t)) := by
      have hne_top : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-L₀ ^ 2 / (2 * t))) ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
      have h := ENNReal.toReal_mono hne_top hE_exit_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    have hE_stay_real : 1 - 2 * Real.exp (-L₀ ^ 2 / (2 * t)) ≤ P.real E_stay := by
      have hstay_compl : P.real E_stayᶜ ≤ P.real E_exit := measureReal_mono hcomp_sub
      have hunion_eq : E_stay ∪ E_stayᶜ = univ := union_compl_self E_stay
      have hsubadd : 1 ≤ P.real E_stay + P.real E_stayᶜ := by
        have h1 : P.real univ = 1 := probReal_univ
        rw [← h1, ← hunion_eq]
        exact measureReal_union_le E_stay E_stayᶜ
      linarith
    have hconst_eq : -L₀ ^ 2 / (2 * t) = -9 * L ^ 2 / (32 * t) := by
      dsimp only [L₀]; ring
    rw [hconst_eq] at hE_stay_real
    have hlip0 : LipschitzWith 0 (0 : Euc(1) → Euc(1)) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
    exact hE_stay_real.trans (measure_stay_le_hardSetHoldingProb A hlip0 hS_open ht.le 0)
  refine ⟨hlb, fun ε heq ↦ ?_⟩
  by_cases hε_pos : 0 < ε
  · let c : ℝ := 9 * L ^ 2 / 32
    have hc_pos : 0 < c := by dsimp only [c]; positivity
    let t : ℝ := min (1 / ε) (c ^ 2 * ε / 16)
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have hεt_le : ε * t ≤ 1 := by
      calc ε * t ≤ ε * (1 / ε) := mul_le_mul_of_nonneg_left (min_le_left _ _) hε_pos.le
        _ = 1 := mul_one_div_cancel hε_pos.ne'
    have hexp_upper : Real.exp (-ε * t) ≤ 1 - ε * t / 2 := by
      have h1 : 1 + ε * t ≤ Real.exp (ε * t) := by linarith [Real.add_one_le_exp (ε * t)]
      have h2 : Real.exp (-ε * t) ≤ (1 + ε * t)⁻¹ := by
        rw [show -ε * t = -(ε * t) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) h1
      have h3 : (1 + ε * t)⁻¹ ≤ 1 - ε * t / 2 := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        nlinarith [mul_nonneg hε_pos.le ht_pos.le]
      exact h2.trans h3
    have hexp_tail : 2 * Real.exp (-9 * L ^ 2 / (32 * t)) < ε * t / 2 := by
      let u : ℝ := c / t
      have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
      have hsum := Real.sum_le_exp_of_nonneg hu_nn 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one,
        Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
      have hu2 : u ^ 2 / 2 ≤ Real.exp u := by linarith
      have hexp_neg_u : Real.exp (-u) ≤ 2 / u ^ 2 := by
        rw [Real.exp_neg]
        have hu_pos : 0 < u := by dsimp only [u]; positivity
        calc (Real.exp u)⁻¹ ≤ (u ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hu2
          _ = 2 / u ^ 2 := by field_simp
      have heq_u : -u = -9 * L ^ 2 / (32 * t) := by dsimp only [u, c]; ring
      rw [← heq_u]
      have ht_le2 : t ≤ c ^ 2 * ε / 16 := min_le_right _ _
      have h2div : 2 * (2 / u ^ 2) = 4 * t ^ 2 / c ^ 2 := by
        dsimp only [u]; field_simp [hc_pos.ne']; norm_num
      calc 2 * Real.exp (-u) ≤ 2 * (2 / u ^ 2) := mul_le_mul_of_nonneg_left hexp_neg_u zero_le_two
        _ = 4 * t ^ 2 / c ^ 2 := h2div
        _ = t * (4 * t / c ^ 2) := by ring
        _ ≤ t * (ε / 4) := by
            refine mul_le_mul_of_nonneg_left ?_ ht_pos.le
            rw [div_le_iff₀ (sq_pos_of_pos hc_pos)]
            linarith
        _ < ε * t / 2 := by nlinarith
    have hprob_eq := heq t ht_pos.le
    have h0mem : (0 : Euc(1)) ∈ S := by simp [S, hL]
    rw [Set.indicator_of_mem h0mem] at hprob_eq
    have hcontra := (hlb t ht_pos).trans_eq hprob_eq
    linarith
  · push Not at hε_pos
    have hprob_eq := heq 1 zero_le_one
    have h0mem : (0 : Euc(1)) ∈ S := by simp [S, hL]
    rw [Set.indicator_of_mem h0mem] at hprob_eq
    have h1_le_exp : (1 : ℝ) ≤ Real.exp (-ε * 1) :=
      Real.one_le_exp (by linarith)
    have hlip0 : LipschitzWith 0 (0 : Euc(1) → Euc(1)) :=
      LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp
    have hup := hardSetHoldingProb_le_measure_stay_closure A hlip0 hS_open zero_le_one 0
    let F_closed : Set (canonicalBrownianSpace 1) := {a | |B 1 a| ≤ L}
    have hsub_cl : {a : canonicalBrownianSpace 1 | ∀ r ∈ Icc 0 1, pathwiseFlow (0 : Euc(1) → Euc(1))
        (fun s ↦ Matrix.toEuclideanLin (diffSqrt A) (canonicalBrownianProcess 1 s a)) 0 r ∈
        closure S} ⊆ F_closed := fun a ha ↦ by
      have h1mem := ha 1 ⟨zero_le_one, le_rfl⟩
      rw [hflow_eval 1 a] at h1mem
      have hcl_sub : closure S ⊆ {y : Euc(1) | |y 0| ≤ L} :=
        closure_minimal (fun y (hy : y ∈ S) ↦ (le_of_lt hy : |y 0| ≤ L))
          (isClosed_le (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
            continuous_const)
      simpa [F_closed, B] using hcl_sub h1mem
    have hB1_law : HasLaw (fun a ↦ B 1 a) (gaussianReal 0 1) P := by
      have hl := hW.hasLaw_coord_eval zero_le_one 0
      rwa [show (⟨(1 : ℝ), zero_le_one⟩ : ℝ≥0) = 1 from Subtype.ext rfl] at hl
    have hIcc_pos : 0 < P.real {a | B 1 a ∈ Icc (L + 1) (L + 2)} := by
      have hm_set : MeasurableSet (Icc (L + 1) (L + 2)) := measurableSet_Icc
      have hmeas_eq : P {a | B 1 a ∈ Icc (L + 1) (L + 2)} =
          gaussianReal 0 1 (Icc (L + 1) (L + 2)) := by
        change P ((fun a ↦ B 1 a) ⁻¹' Icc (L + 1) (L + 2)) = _
        rw [← Measure.map_apply (hB_meas 1).measurable hm_set, hB1_law.map_eq]
      have hpos_m : 0 < gaussianReal 0 1 (Icc (L + 1) (L + 2)) := by
        rw [gaussianReal_apply 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
          setLIntegral_pos_iff (Continuous.measurable (by
            rw [gaussianPDF_def]
            exact ENNReal.continuous_ofReal.comp (by
              simp_rw [gaussianPDFReal_def]; fun_prop)))]
        have hsupp : Function.support (gaussianPDF 0 1) = univ := by
          ext x
          simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
          exact (gaussianPDF_pos 0 one_ne_zero x).ne'
        rw [hsupp, univ_inter, Real.volume_Icc]
        simp
      have hne_top : P {a | B 1 a ∈ Icc (L + 1) (L + 2)} ≠ ⊤ := measure_ne_top _ _
      rw [Measure.real_def]
      exact ENNReal.toReal_pos (hmeas_eq ▸ hpos_m).ne' hne_top
    have hF_lt_one : P.real F_closed < 1 := by
      have hdisj : Disjoint F_closed {a | B 1 a ∈ Icc (L + 1) (L + 2)} :=
        Set.disjoint_left.mpr fun a ha1 ha2 ↦ by
          have ha_abs : |B 1 a| ≤ L := ha1
          have ha_ge : L + 1 ≤ B 1 a := ha2.1
          linarith [le_abs_self (B 1 a)]
      have hG_meas : MeasurableSet {a | B 1 a ∈ Icc (L + 1) (L + 2)} :=
        measurableSet_Icc.preimage (hB_meas 1).measurable
      have hadd := measureReal_union hdisj hG_meas (measure_ne_top P _) (measure_ne_top P _)
      have hunion_le : P.real (F_closed ∪ {a | B 1 a ∈ Icc (L + 1) (L + 2)}) ≤ 1 := by
        simp
      linarith
    have hprob_lt_one : hardSetHoldingProb A 0 S 1 0 < 1 :=
      (hup.trans (measureReal_mono hsub_cl)).trans_lt hF_lt_one
    linarith

end HardSetHoldingProbability

end PaperLib.ProbabilityTheory

end
