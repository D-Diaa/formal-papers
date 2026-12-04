/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedBessel
public import PaperLib.Analysis.Sobolev.WeightedBesselKernel
public import PaperLib.Analysis.Sobolev.WeightedBesselInclusion
public import TauCeti.MeasureTheory.Function.Lp.Multiplication
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TemperateGrowth
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Peetre
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rellich Compact Embedding for General Weighted Bessel Sobolev Spaces

This module extends `PaperLib.Analysis.Sobolev.WeightedBessel` and
`PaperLib.Analysis.Sobolev.WeightedBesselInclusion` by proving the general Rellich-type compact
embedding `WeightedBessel.isCompactOperator_inclusion`: for any finite-dimensional real inner
product space `E`, finite-dimensional complex Hilbert space `F`, and strictly decreasing orders
`k₂ < k₁` and weights `s₂ < s₁`, the continuous inclusion
`WeightedBessel.weightedSobolevInclusion hk.le hs.le : H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)`
is a compact operator.

The proof decomposes the conjugated operator `B_{s₂, δ} ∘ M_{w}` (`δ = k₁ - k₂ > 0`,
`w(x) = ⟨x⟩^{s₂ - s₁}`) using spatial ball projections `P_R = 1_{B(0, R)}` and complementary
projections `Q_R = 1 - P_R`:
* `P_L B_{s₂, δ} M_w P_R` factors through the known compact embedding `H^δ_1 ↪ H^0_0`;
* `‖B_{s₂, δ} M_w Q_R‖ → 0` as `R → ∞` since `s₁ > s₂`;
* `‖Q_L B_{s₂, δ} M_w P_R‖ → 0` as `L → ∞` (`L ≥ 2R`) via the off-diagonal Peetre-Bessel kernel
  estimate and Young's convolution inequality.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory FourierTransform TemperedDistribution Filter Function Set
open scoped ENNReal NNReal Real SchwartzMap BesselPotentialSpace Laplacian ContDiff Topology

namespace WeightedBessel

section GeneralRellich

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℂ F]
  [CompleteSpace F] in
private theorem hasTemperateGrowth_weightSymbolRellich (s : ℝ) :
    (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
  fun_prop

private theorem memLp_chiBall (R : ℝ) :
    MemLp (Set.indicator (Metric.ball (0 : E) R) (fun _ ↦ (1 : ℂ))) ∞ (volume : Measure E) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator measurableSet_ball) 1
    (.of_forall fun x ↦ by by_cases hx : x ∈ Metric.ball (0 : E) R <;> simp [hx])

private theorem memLp_chiBallCompl (R : ℝ) :
    MemLp (Set.indicator (Metric.ball (0 : E) R)ᶜ (fun _ ↦ (1 : ℂ))) ∞ (volume : Measure E) :=
  memLp_top_of_bound (aestronglyMeasurable_const.indicator measurableSet_ball.compl) 1
    (.of_forall fun x ↦ by by_cases hx : x ∈ Metric.ball (0 : E) R <;> simp [hx])

private noncomputable def chiBallLp (R : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_chiBall R).toLp _

private noncomputable def chiBallComplLp (R : ℝ) : Lp ℂ ∞ (volume : Measure E) :=
  (memLp_chiBallCompl R).toLp _

private theorem chiBallLp_add_chiBallComplLp (R : ℝ) :
    chiBallLp (E := E) R + chiBallComplLp (E := E) R =
      (memLp_top_const (1 : ℂ)).toLp _ := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (chiBallLp (E := E) R) (chiBallComplLp (E := E) R),
    (memLp_chiBall (E := E) R).coeFn_toLp,
    (memLp_chiBallCompl (E := E) R).coeFn_toLp,
    (memLp_top_const (1 : ℂ) (α := E) (μ := volume)).coeFn_toLp] with x hadd h1 h2 hc
  change (chiBallLp (E := E) R + chiBallComplLp (E := E) R) x = _ at hadd
  change chiBallLp (E := E) R x = _ at h1
  change chiBallComplLp (E := E) R x = _ at h2
  rw [hadd, Pi.add_apply, h1, h2, hc]
  by_cases hx : x ∈ Metric.ball (0 : E) R
  · simp [hx]
  · simp [hx]

private theorem memLp_ballWeight (R s : ℝ) :
    MemLp
      (Set.indicator (Metric.ball (0 : E) R)
        (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)))
      ∞ (volume : Measure E) := by
  have hm : AEStronglyMeasurable
      (Set.indicator (Metric.ball (0 : E) R)
        (fun x ↦ (((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)))
      (volume : Measure E) :=
    (hasTemperateGrowth_weightSymbolRellich s).1.continuous.aestronglyMeasurable.indicator
      measurableSet_ball
  refine memLp_top_of_bound hm (max 1 ((1 + R ^ 2) ^ (s / 2))) (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ Metric.ball (0 : E) R
  · rw [Set.indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hxR : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
    have hsq : 1 + ‖x‖ ^ 2 ≤ 1 + R ^ 2 := by
      have : ‖x‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg x]
      linarith
    by_cases hs0 : 0 ≤ s
    · refine le_trans ?_ (le_max_right _ _)
      exact Real.rpow_le_rpow (by positivity) hsq (div_nonneg hs0 zero_le_two)
    · refine le_trans ?_ (le_max_left _ _)
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖x‖])
        (div_nonpos_of_nonpos_of_nonneg (by linarith) zero_le_two)
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact le_trans zero_le_one (le_max_left _ _)

private theorem isCompactOperator_laplacianNeg_comp_weightOne [FiniteDimensional ℂ F]
    {δ : ℝ} (hδ : 0 < δ) :
    IsCompactOperator
      (Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _) ∘L
        Lp.multiplicationOperator (E := F)
          ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _)) := by
  let J : WeightedSobolevSpace E F δ 1 →L[ℂ] WeightedSobolevSpace E F 0 0 :=
    orderInclusionZero (E := E) (F := F) hδ.le ∘L
      weightInclusion (E := E) (F := F) (k := δ) zero_le_one
  have hJ : IsCompactOperator J :=
    WeightedBessel.isCompactOperator_toZero_of_lt (E := E) (F := F) hδ zero_lt_one
  let U₁ : Lp F 2 (volume : Measure E) →L[ℂ] WeightedSobolevSpace E F δ 1 :=
    (WeightedSobolevSpace.toLpₗᵢ E F δ 1).symm.toLinearIsometry.toContinuousLinearMap
  let U₂ : WeightedSobolevSpace E F 0 0 →L[ℂ] Lp F 2 (volume : Measure E) :=
    (WeightedSobolevSpace.toLpₗᵢ E F 0 0).toLinearIsometry.toContinuousLinearMap
  have heq :
      Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _) ∘L
          Lp.multiplicationOperator (E := F)
            ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _) =
        U₂ ∘L J ∘L U₁ := by
    ext1 v
    let u₀ : WeightedSobolevSpace E F δ 0 :=
      weightInclusion zero_le_one (WeightedSobolevSpace.ofLp δ 1 v)
    have hu₀_lp : u₀.toLp =
        Lp.multiplicationOperator (E := F)
          ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _) v := by
      apply Lp.ext
      rw [Lp.multiplicationOperator_apply]
      filter_upwards [toLp_weightInclusion_ae_eq zero_le_one (WeightedSobolevSpace.ofLp δ 1 v),
        Lp.coeFn_lpSMul (r := 2)
          ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _) v,
        (memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).coeFn_toLp]
        with x hx hsmul hm
      rw [hx, WeightedSobolevSpace.toLp_ofLp, hsmul, Pi.smul_apply', hm]
    have hord_lp : (orderInclusionZero (E := E) (F := F) hδ.le u₀).toLp =
        Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _) u₀.toLp := by
      refine LinearMap.ker_eq_bot.mp MeasureTheory.Lp.ker_toTemperedDistributionCLM_eq_bot ?_
      simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
      have hw : ((orderInclusionZero (E := E) (F := F) hδ.le u₀).toLp : 𝓢'(E, F)) =
          laplacianPowerOp E F 0 (orderInclusionZero (E := E) (F := F) hδ.le u₀).toDistr := by
        have h := (orderInclusionZero (E := E) (F := F) hδ.le u₀).weight_laplacian_eq
        simp [h.symm]
      have h0 : laplacianPowerOp E F 0 u₀.toDistr =
          laplacianPowerOp E F (-δ) (laplacianPowerOp E F δ u₀.toDistr) := by
        rw [laplacianPowerOp_apply_laplacianPowerOp]
        congr 1; ring_nf
      have hu₀_distr : laplacianPowerOp E F δ u₀.toDistr = (u₀.toLp : 𝓢'(E, F)) := by
        simpa using u₀.weight_laplacian_eq
      have hsym : (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)) =
          fun ξ : E ↦ (((1 + ‖(2 * π) • ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ) := by
        ext ξ
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact congrArg (fun t : ℝ ↦ ((t ^ (-δ / 2) : ℝ) : ℂ)) (by ring)
      have htg :
          (fun ξ : E ↦ (((1 + (2 * π) ^ 2 * ‖ξ‖ ^ 2) ^ (-δ / 2) : ℝ) : ℂ)).HasTemperateGrowth := by
        rw [hsym]
        exact Complex.ofRealCLM.hasTemperateGrowth.comp
          (Function.hasTemperateGrowth_one_add_norm_smul_sq_rpow (H := E) (2 * π) (-δ / 2))
      have hfm := (Lp.fourierMultiplierCLM_toTemperedDistribution_eq u₀.toLp htg
        (memLp_laplacianNeg (E := E) hδ.le)).symm
      rw [hw, toDistr_orderInclusionZero, h0, hu₀_distr, laplacianPowerOp_def, hfm]
    have hrhs : (U₂ ∘L J ∘L U₁) v = (orderInclusionZero (E := E) (F := F) hδ.le u₀).toLp := by
      simp only [U₁, U₂, J, u₀, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        WeightedSobolevSpace.toLpₗᵢ_apply, WeightedSobolevSpace.toLpₗᵢ_symm_apply]
    rw [ContinuousLinearMap.comp_apply, hrhs, hord_lp, hu₀_lp]
  rw [heq]
  have h1 : IsCompactOperator (J ∘L U₁) := hJ.comp_clm U₁
  exact h1.clm_comp U₂

private theorem isCompactOperator_ballProj_comp [FiniteDimensional ℂ F]
    {s₁ s₂ δ : ℝ} (hδ : 0 < δ) (hs : s₂ ≤ s₁) (L R : ℝ) :
    IsCompactOperator
      (Lp.multiplicationOperator (E := F) (chiBallLp (E := E) L) ∘L
        (conjBesselOp s₂ δ hδ ∘L
          Lp.multiplicationOperator (E := F)
            ((memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs).toLp _)) ∘L
        Lp.multiplicationOperator (E := F) (chiBallLp (E := E) R)) := by
  let wDiff : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs).toLp _
  let leftLp : Lp ℂ ∞ (volume : Measure E) := (memLp_ballWeight L s₂).toLp _
  let rightLp : Lp ℂ ∞ (volume : Measure E) := (memLp_ballWeight R (1 - s₁)).toLp _
  let M_δ : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    Lp.fourierMultiplierCLM F ((memLp_laplacianNeg (E := E) hδ.le).toLp _)
  let W_1 : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    Lp.multiplicationOperator (E := F)
      ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _)
  have hMW1 : IsCompactOperator (M_δ ∘L W_1) :=
    isCompactOperator_laplacianNeg_comp_weightOne hδ
  have hfac :
      Lp.multiplicationOperator (E := F) (chiBallLp (E := E) L) ∘L
        (conjBesselOp s₂ δ hδ ∘L Lp.multiplicationOperator (E := F) wDiff) ∘L
        Lp.multiplicationOperator (E := F) (chiBallLp (E := E) R) =
        Lp.multiplicationOperator (E := F) leftLp ∘L
          (M_δ ∘L W_1) ∘L
          Lp.multiplicationOperator (E := F) rightLp := by
    ext1 v
    simp only [ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    let vL : Lp F 2 (volume : Measure E) := wDiff • (chiBallLp (E := E) R • v)
    let vR : Lp F 2 (volume : Measure E) :=
      ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _ :
        Lp ℂ ∞ (volume : Measure E)) • (rightLp • v)
    have hM_conv : M_δ vR =
        TauCeti.convolutionLp (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (exactBesselKernel δ)
          (volume : Measure E) vR :=
      fourierMultiplierCLM_laplacianNeg_eq_convolutionLp hδ vR
    have hM_ae : M_δ vR =ᵐ[volume]
        MeasureTheory.convolution (exactBesselKernel δ) (vR : E → F)
          (ContinuousLinearMap.lsmul ℝ ℝ) (volume : Measure E) := by
      rw [hM_conv]
      have h := TauCeti.convolutionLp_ae_eq_convolution (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
        (integrable_exactBesselKernel hδ) (Lp.memLp vR)
      have hvR_eq : (Lp.memLp vR).toLp (vR : E → F) = vR := Lp.toLp_coeFn vR _
      rwa [hvR_eq] at h
    have hv_ae :
        (fun y : E ↦ ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2)) • vL y) =ᵐ[volume] vR := by
      filter_upwards [Lp.coeFn_lpSMul (r := 2) wDiff (chiBallLp (E := E) R • v),
        Lp.coeFn_lpSMul (r := 2) (chiBallLp (E := E) R) v,
        (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs).coeFn_toLp,
        (memLp_chiBall (E := E) R).coeFn_toLp,
        Lp.coeFn_lpSMul (r := 2)
          ((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _)
          (rightLp • v),
        Lp.coeFn_lpSMul (r := 2) rightLp v,
        (memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).coeFn_toLp,
        (memLp_ballWeight (E := E) R (1 - s₁)).coeFn_toLp]
        with y hL1 hL2 hwD hcR hR1 hR2 hw1 hrW
      change (wDiff • (chiBallLp (E := E) R • v)) y = _ at hL1
      change (chiBallLp (E := E) R • v) y = _ at hL2
      change wDiff y = _ at hwD
      change chiBallLp (E := E) R y = _ at hcR
      change (((memLp_japWeightDiff (E := E) (s₁ := 1) (s₂ := 0) zero_le_one).toLp _) •
        (rightLp • v)) y = _ at hR1
      change (rightLp • v) y = _ at hR2
      change rightLp y = _ at hrW
      dsimp only [vL, vR]
      rw [hL1, Pi.smul_apply', hL2, Pi.smul_apply', hwD, hcR,
        hR1, Pi.smul_apply', hR2, Pi.smul_apply', hw1, hrW]
      by_cases hy : y ∈ Metric.ball (0 : E) R
      · simp only [Set.indicator_of_mem hy, one_smul]
        rw [← Complex.coe_smul ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2)), smul_smul, smul_smul,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Real.rpow_add (by positivity : 0 < 1 + ‖y‖ ^ 2),
          ← Real.rpow_add (by positivity : 0 < 1 + ‖y‖ ^ 2)]
        congr 1
        exact congrArg Complex.ofReal (by ring_nf)
      · simp [Set.indicator_of_notMem hy]
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (chiBallLp (E := E) L) (conjBesselOp s₂ δ hδ vL),
      (memLp_chiBall (E := E) L).coeFn_toLp,
      conjBesselOp_ae_eq (E := E) (F := F) hδ vL,
      Lp.coeFn_lpSMul (r := 2) leftLp (M_δ vR),
      (memLp_ballWeight (E := E) L s₂).coeFn_toLp,
      hM_ae] with x hL1 hcL hB hR1 hlW hM
    change (chiBallLp (E := E) L • conjBesselOp s₂ δ hδ vL) x = _ at hL1
    change chiBallLp (E := E) L x = _ at hcL
    change (leftLp • M_δ vR) x = _ at hR1
    change leftLp x = _ at hlW
    change (M_δ vR) x = _ at hM
    have hvR_def : W_1 (rightLp • v) = vR := Lp.multiplicationOperator_apply _ _
    rw [hvR_def]
    change (chiBallLp (E := E) L • conjBesselOp s₂ δ hδ vL) x = (leftLp • M_δ vR) x
    rw [hL1, Pi.smul_apply', hcL, hB, hR1, Pi.smul_apply', hlW, hM,
      MeasureTheory.convolution_lsmul_swap, conjBesselFun_def]
    by_cases hx : x ∈ Metric.ball (0 : E) L
    · simp only [Set.indicator_of_mem hx, one_smul]
      rw [Complex.coe_smul]
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [hv_ae] with y hy
      dsimp only [vR] at hy
      rw [hy]
    · simp [Set.indicator_of_notMem hx]
  rw [hfac]
  have h1 : IsCompactOperator
      ((M_δ ∘L W_1) ∘L Lp.multiplicationOperator (E := F) rightLp) :=
    hMW1.comp_clm (Lp.multiplicationOperator (E := F) rightLp)
  exact h1.clm_comp (Lp.multiplicationOperator (E := F) leftLp)

omit [CompleteSpace F] in
private theorem norm_complProj_comp_le {s₁ s₂ δ : ℝ} (hδ : 0 < δ) (hs : s₂ < s₁)
    {R L : ℝ} (hL2R : 2 * R ≤ L) :
    ‖Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L) ∘L
        (conjBesselOp s₂ δ hδ ∘L
          Lp.multiplicationOperator (E := F)
            ((memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).toLp _)) ∘L
        Lp.multiplicationOperator (E := F) (chiBallLp (E := E) R)‖ ≤
      (∫ z : E, peetreBesselMajorant (E := E) (|s₂| + 1) δ z) *
        (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) := by
  let wDiff : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).toLp _
  let K' : E → ℝ := peetreBesselMajorant (E := E) (|s₂| + 1) δ
  have hK' : Integrable K' := integrable_peetreBesselMajorant hδ (|s₂| + 1)
  let C' : ℝ := ∫ z : E, K' z
  have hC' : 0 ≤ C' := integral_nonneg (peetreBesselMajorant_nonneg hδ (|s₂| + 1))
  refine ContinuousLinearMap.opNorm_le_iff (mul_nonneg hC' (by positivity)) |>.2 fun v ↦ ?_
  let convK'g : E → ℝ :=
    MeasureTheory.convolution K' (fun y ↦ ‖v y‖) (ContinuousLinearMap.mul ℝ ℝ) (volume : Measure E)
  have hconv_bound := eLpNorm_conv_majorant_le K' hK' (peetreBesselMajorant_nonneg hδ (|s₂| + 1)) v
  let vL : Lp F 2 (volume : Measure E) := wDiff • (chiBallLp (E := E) R • v)
  have hpt : ∀ᵐ x : E ∂volume,
      ‖(Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
          (conjBesselOp s₂ δ hδ vL)) x‖ ≤
        (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * convK'g x := by
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (chiBallComplLp (E := E) L) (conjBesselOp s₂ δ hδ vL),
      (memLp_chiBallCompl (E := E) L).coeFn_toLp,
      conjBesselOp_ae_eq (E := E) (F := F) hδ vL,
      ae_integrable_majorant_conv K' hK' v] with x hQ hcL hB hx
    change (chiBallComplLp (E := E) L • conjBesselOp s₂ δ hδ vL) x = _ at hQ
    change chiBallComplLp (E := E) L x = _ at hcL
    dsimp only [convK'g]
    rw [Lp.multiplicationOperator_apply, hQ, Pi.smul_apply', hcL, hB, conjBesselFun_def,
      MeasureTheory.convolution_mul_swap]
    by_cases hxL : x ∈ (Metric.ball (0 : E) L)ᶜ
    · rw [Set.indicator_of_mem hxL, one_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hLx : L ≤ ‖x‖ := by
        have hxL' : x ∉ Metric.ball (0 : E) L := hxL
        simpa [Metric.mem_ball, dist_zero_right] using hxL'
      have hdom : ∀ᵐ y : E ∂volume,
          ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2) • vL y)‖ ≤
            ((1 + ‖x‖ ^ 2) ^ (s₂ / 2))⁻¹ *
              ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖)) := by
        filter_upwards [Lp.coeFn_lpSMul (r := 2) wDiff (chiBallLp (E := E) R • v),
          Lp.coeFn_lpSMul (r := 2) (chiBallLp (E := E) R) v,
          (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).coeFn_toLp,
          (memLp_chiBall (E := E) R).coeFn_toLp] with y h1 h2 hw hcR
        change (wDiff • (chiBallLp (E := E) R • v)) y = _ at h1
        change (chiBallLp (E := E) R • v) y = _ at h2
        change wDiff y = _ at hw
        change chiBallLp (E := E) R y = _ at hcR
        dsimp only [vL]
        rw [h1, Pi.smul_apply', h2, Pi.smul_apply', hw, hcR]
        by_cases hyR : y ∈ Metric.ball (0 : E) R
        · simp only [Set.indicator_of_mem hyR, one_smul]
          rw [← Complex.coe_smul ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2)), smul_smul, ← Complex.ofReal_mul,
            ← Real.rpow_add (by positivity : 0 < 1 + ‖y‖ ^ 2)]
          have hexp : -s₂ / 2 + (s₂ - s₁) / 2 = -s₁ / 2 := by ring
          rw [hexp, Complex.coe_smul, norm_smul, norm_smul,
            Real.norm_of_nonneg (exactBesselKernel_nonneg hδ _),
            Real.norm_of_nonneg (by positivity)]
          have hyR' : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hyR
          have hxy : L / 2 ≤ ‖x - y‖ := by
            have htri : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
            linarith
          have hxy_sq : 1 + (L / 2) ^ 2 ≤ 1 + ‖x - y‖ ^ 2 := by
            have hLnn : 0 ≤ L / 2 := by
              have hRnn : 0 ≤ R := (norm_nonneg y).trans_lt hyR' |>.le
              linarith
            have : (L / 2) ^ 2 ≤ ‖x - y‖ ^ 2 := by nlinarith
            linarith
          have hLpos : (0 : ℝ) < 1 + (L / 2) ^ 2 := by positivity
          have hL_one : 1 ≤ (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) *
              (1 + ‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2) := by
            have hrp : (1 + (L / 2) ^ 2) ^ ((1 : ℝ) / 2) ≤
                (1 + ‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2) :=
              Real.rpow_le_rpow hLpos.le hxy_sq (by norm_num)
            have hinv : (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) *
                (1 + (L / 2) ^ 2) ^ ((1 : ℝ) / 2) = 1 := by
              rw [← Real.rpow_add hLpos]
              have hexp0 : -(1 : ℝ) / 2 + (1 : ℝ) / 2 = 0 := by ring
              rw [hexp0, Real.rpow_zero]
            calc (1 : ℝ)
                = (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (1 + (L / 2) ^ 2) ^ ((1 : ℝ) / 2) :=
                  hinv.symm
              _ ≤ (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (1 + ‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2) :=
                  mul_le_mul_of_nonneg_left hrp (by positivity)
          have hpeetre := TauCeti.one_add_norm_sq_rpow_le_mul_sub s₂ x y
          have hxpos : (0 : ℝ) < (1 + ‖x‖ ^ 2) ^ (s₂ / 2) := by positivity
          have hypos : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by positivity
          have hKnn := exactBesselKernel_nonneg hδ (x - y)
          have hysig : (1 + ‖y‖ ^ 2) ^ (-s₁ / 2) ≤ (1 + ‖y‖ ^ 2) ^ (-s₂ / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖y‖]) (by linarith)
          have hycancel : (1 + ‖y‖ ^ 2) ^ (s₂ / 2) * (1 + ‖y‖ ^ 2) ^ (-s₂ / 2) = 1 := by
            rw [← Real.rpow_add hypos, neg_div, add_neg_cancel, Real.rpow_zero]
          have hK'_eq : K' (x - y) =
              2 ^ ((|s₂| + 1) / 2) * (1 + ‖x - y‖ ^ 2) ^ ((|s₂| + 1) / 2) *
                exactBesselKernel δ (x - y) := by
            simp only [K', peetreBesselMajorant_def,
              abs_of_nonneg (by positivity : 0 ≤ |s₂| + 1)]
          have h2le : (2 : ℝ) ^ (|s₂| / 2) ≤ 2 ^ ((|s₂| + 1) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have hstep1 : (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
              (exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s₁ / 2) * ‖v y‖)) ≤
              (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖) := by
            calc (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
                  (exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s₁ / 2) * ‖v y‖))
                ≤ (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
                    (exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2) * ‖v y‖)) := by
                  gcongr
              _ = ((1 + ‖x‖ ^ 2) ^ (s₂ / 2) * (1 + ‖y‖ ^ 2) ^ (-s₂ / 2)) *
                    exactBesselKernel δ (x - y) * ‖v y‖ := by ring
              _ ≤ ((2 ^ (|s₂| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s₂| / 2) *
                      (1 + ‖y‖ ^ 2) ^ (s₂ / 2)) * (1 + ‖y‖ ^ 2) ^ (-s₂ / 2)) *
                    exactBesselKernel δ (x - y) * ‖v y‖ := by
                  gcongr
              _ = 1 * (2 ^ (|s₂| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s₂| / 2) *
                    exactBesselKernel δ (x - y) * ‖v y‖) := by
                  rw [mul_assoc (2 ^ (|s₂| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s₂| / 2)),
                    hycancel, mul_one, one_mul]
              _ ≤ ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (1 + ‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                    (2 ^ ((|s₂| + 1) / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s₂| / 2) *
                      exactBesselKernel δ (x - y) * ‖v y‖) := by
                  gcongr
              _ = (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) *
                    (2 ^ ((|s₂| + 1) / 2) *
                      ((1 + ‖x - y‖ ^ 2) ^ (|s₂| / 2) * (1 + ‖x - y‖ ^ 2) ^ ((1 : ℝ) / 2)) *
                      exactBesselKernel δ (x - y) * ‖v y‖) := by ring
              _ = (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖) := by
                  rw [← Real.rpow_add (by positivity : 0 < 1 + ‖x - y‖ ^ 2)]
                  have hexp2 : |s₂| / 2 + (1 : ℝ) / 2 = (|s₂| + 1) / 2 := by ring
                  rw [hexp2, hK'_eq]
          calc exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s₁ / 2) * ‖v y‖)
              = ((1 + ‖x‖ ^ 2) ^ (s₂ / 2))⁻¹ *
                  ((1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
                    (exactBesselKernel δ (x - y) * ((1 + ‖y‖ ^ 2) ^ (-s₁ / 2) * ‖v y‖))) := by
                field_simp [hxpos.ne']
            _ ≤ ((1 + ‖x‖ ^ 2) ^ (s₂ / 2))⁻¹ *
                  ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖)) :=
                mul_le_mul_of_nonneg_left hstep1 (inv_nonneg.mpr hxpos.le)
        · rw [Set.indicator_of_notMem hyR, zero_smul, smul_zero, smul_zero, smul_zero, norm_zero]
          have hK'nn := peetreBesselMajorant_nonneg hδ (|s₂| + 1) (x - y)
          positivity
      have hint_major : Integrable
          (fun y : E ↦ ((1 + ‖x‖ ^ 2) ^ (s₂ / 2))⁻¹ *
            ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖))) :=
        (hx.const_mul _).const_mul _
      calc (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
            ‖∫ y : E, exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2) • vL y)‖
          ≤ (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
              ∫ y : E, ‖exactBesselKernel δ (x - y) • ((1 + ‖y‖ ^ 2) ^ (-s₂ / 2) • vL y)‖ :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
        _ ≤ (1 + ‖x‖ ^ 2) ^ (s₂ / 2) *
              ∫ y : E, ((1 + ‖x‖ ^ 2) ^ (s₂ / 2))⁻¹ *
                ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * (K' (x - y) * ‖v y‖)) := by
            refine mul_le_mul_of_nonneg_left
              (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hint_major hdom)
              (by positivity)
        _ = (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * ∫ y : E, K' (x - y) * ‖v y‖ := by
            rw [integral_const_mul, integral_const_mul, ← mul_assoc,
              mul_inv_cancel₀ (by positivity : (1 + ‖x‖ ^ 2) ^ (s₂ / 2) ≠ 0), one_mul]
    · rw [Set.indicator_of_notMem hxL, zero_smul, norm_zero]
      have hconv_nn : 0 ≤ ∫ y : E, K' (x - y) * ‖v y‖ :=
        MeasureTheory.integral_nonneg fun y ↦
          mul_nonneg (peetreBesselMajorant_nonneg hδ (|s₂| + 1) (x - y)) (norm_nonneg (v y))
      exact mul_nonneg (by positivity) hconv_nn
  have hel_le :
      eLpNorm (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
        (conjBesselOp s₂ δ hδ vL)) 2 (volume : Measure E) ≤
        ENNReal.ofReal ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) *
          eLpNorm convK'g 2 (volume : Measure E) := by
    have hmeas : AEStronglyMeasurable
        (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
          (conjBesselOp s₂ δ hδ vL) : E → F) (volume : Measure E) :=
      Lp.aestronglyMeasurable _
    have h1 :
        eLpNorm (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
          (conjBesselOp s₂ δ hδ vL)) 2 (volume : Measure E) ≤
          eLpNorm (fun x : E ↦ (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * convK'g x) 2
            (volume : Measure E) :=
      eLpNorm_mono_ae hmeas (hpt.mono fun x hx ↦ by
        have hconv_nn : 0 ≤ convK'g x :=
          MeasureTheory.integral_nonneg fun y ↦
            mul_nonneg (peetreBesselMajorant_nonneg hδ (|s₂| + 1) y) (norm_nonneg (v (x - y)))
        exact hx.trans (le_abs_self _))
    refine h1.trans ?_
    have hsm : (fun x : E ↦ (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) * convK'g x) =
        ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) • convK'g := rfl
    rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal (by positivity)]
  have hel_bound :
      eLpNorm (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
        (conjBesselOp s₂ δ hδ vL)) 2 (volume : Measure E) ≤
        ENNReal.ofReal (C' * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) *
          eLpNorm v 2 (volume : Measure E) := by
    calc eLpNorm (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
            (conjBesselOp s₂ δ hδ vL)) 2 volume
        ≤ ENNReal.ofReal ((1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) *
            (ENNReal.ofReal C' * eLpNorm v 2 volume) :=
          hel_le.trans (mul_le_mul_of_nonneg_left hconv_bound zero_le)
      _ = ENNReal.ofReal (C' * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) * eLpNorm v 2 volume := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm C']
  have hnorm_eq :
      ‖(Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L) ∘L
          (conjBesselOp s₂ δ hδ ∘L
            Lp.multiplicationOperator (E := F) wDiff) ∘L
          Lp.multiplicationOperator (E := F) (chiBallLp (E := E) R)) v‖ =
        (eLpNorm (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
          (conjBesselOp s₂ δ hδ vL)) 2 (volume : Measure E)).toReal := by
    simp only [ContinuousLinearMap.comp_apply, Lp.multiplicationOperator_apply]
    exact Lp.norm_def _
  have hnorm_v : ‖v‖ = (eLpNorm v 2 (volume : Measure E)).toReal := Lp.norm_def _
  rw [hnorm_eq, hnorm_v]
  rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top
      (Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
        (conjBesselOp s₂ δ hδ vL))).ne,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top v).ne,
    ← ENNReal.ofReal_mul (mul_nonneg hC' (by positivity))] at hel_bound
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hC' (by positivity)) ENNReal.toReal_nonneg)).mp hel_bound

/-- **General Rellich-type compact embedding for weighted Bessel Sobolev spaces.** For
finite-dimensional fiber `F` and strictly decreasing order `k₂ < k₁` and weight `s₂ < s₁`, the
canonical inclusion `H^{k₁}_{s₁}(E; F) →L[ℂ] H^{k₂}_{s₂}(E; F)` is a compact operator. -/
theorem isCompactOperator_inclusion [FiniteDimensional ℂ F] {k₁ k₂ s₁ s₂ : ℝ}
    (hk : k₂ < k₁) (hs : s₂ < s₁) :
    IsCompactOperator (weightedSobolevInclusion (E := E) (F := F) hk.le hs.le) := by
  set δ : ℝ := k₁ - k₂
  have hδ : 0 < δ := sub_pos.mpr hk
  set σ : ℝ := s₁ - s₂
  have hσ : 0 < σ := sub_pos.mpr hs
  let wDiff : Lp ℂ ∞ (volume : Measure E) :=
    (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).toLp _
  let B : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    conjBesselOp s₂ δ hδ
  let A : Lp F 2 (volume : Measure E) →L[ℂ] Lp F 2 (volume : Measure E) :=
    B ∘L Lp.multiplicationOperator (E := F) wDiff
  have hA : IsCompactOperator A := by
    refine isClosed_setOfPred_isCompactOperator.closure_subset
      (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    have hε2 : 0 < ε / 2 := half_pos hε
    have htendR : Tendsto (fun R : ℝ ↦ (‖B‖ + 1) * (1 + R ^ 2) ^ (-σ / 2)) atTop (𝓝 0) := by
      have h := (tendsto_rpow_neg_atTop (y := σ / 2) (by linarith)).comp
        (tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero))
      have hmul : Tendsto (fun R : ℝ ↦ (‖B‖ + 1) * (1 + R ^ 2) ^ (-σ / 2))
          atTop (𝓝 ((‖B‖ + 1) * 0)) :=
        tendsto_const_nhds.mul (h.congr fun R ↦ by simp [neg_div])
      simpa using hmul
    obtain ⟨R, hRε, hR⟩ :=
      ((htendR.eventually (gt_mem_nhds hε2)).and (eventually_gt_atTop 0)).exists
    let C' : ℝ := ∫ z : E, peetreBesselMajorant (E := E) (|s₂| + 1) δ z
    have htendL : Tendsto
        (fun L : ℝ ↦ (C' + 1) * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2)) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun L : ℝ ↦ L / 2) atTop atTop :=
        Tendsto.atTop_div_const zero_lt_two tendsto_id
      have h := (tendsto_rpow_neg_atTop (y := (1 : ℝ) / 2) (by norm_num)).comp
        ((tendsto_atTop_add_const_left atTop 1 (tendsto_pow_atTop two_ne_zero)).comp hdiv)
      have hmul : Tendsto
          (fun L : ℝ ↦ (C' + 1) * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2))
          atTop (𝓝 ((C' + 1) * 0)) :=
        tendsto_const_nhds.mul (h.congr fun L ↦ by simp [neg_div])
      simpa using hmul
    obtain ⟨L, hLε, hL2R⟩ :=
      ((htendL.eventually (gt_mem_nhds hε2)).and (eventually_ge_atTop (2 * R))).exists
    let P_L := Lp.multiplicationOperator (E := F) (chiBallLp (E := E) L)
    let Q_L := Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) L)
    let P_R := Lp.multiplicationOperator (E := F) (chiBallLp (E := E) R)
    let Q_R := Lp.multiplicationOperator (E := F) (chiBallComplLp (E := E) R)
    have hPQ_L : P_L + Q_L = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure E)) := by
      rw [← Lp.multiplicationOperator_add, chiBallLp_add_chiBallComplLp,
        Lp.multiplicationOperator_of_ae_eq_const
          (memLp_top_const (1 : ℂ) (α := E) (μ := volume)).coeFn_toLp,
        one_smul]
    have hPQ_R : P_R + Q_R = ContinuousLinearMap.id ℂ (Lp F 2 (volume : Measure E)) := by
      rw [← Lp.multiplicationOperator_add, chiBallLp_add_chiBallComplLp,
        Lp.multiplicationOperator_of_ae_eq_const
          (memLp_top_const (1 : ℂ) (α := E) (μ := volume)).coeFn_toLp,
        one_smul]
    have hAQR : ‖A ∘L Q_R‖ < ε / 2 := by
      have hAQ : A ∘L Q_R =
          B ∘L Lp.multiplicationOperator (E := F) (wDiff * chiBallComplLp (E := E) R) := by
        rw [ContinuousLinearMap.comp_assoc, Lp.multiplicationOperator_comp_multiplicationOperator]
      rw [hAQ]
      have hmul_norm : ‖wDiff * chiBallComplLp (E := E) R‖ ≤ (1 + R ^ 2) ^ (-σ / 2) := by
        refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
        filter_upwards [Lp.coeFn_mul wDiff (chiBallComplLp (E := E) R),
          (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).coeFn_toLp,
          (memLp_chiBallCompl (E := E) R).coeFn_toLp] with x hmul hw hc
        change (wDiff * chiBallComplLp (E := E) R) x = _ at hmul
        change wDiff x = _ at hw
        change chiBallComplLp (E := E) R x = _ at hc
        rw [hmul, Pi.mul_apply, hw, hc]
        by_cases hx : x ∈ (Metric.ball (0 : E) R)ᶜ
        · rw [Set.indicator_of_mem hx, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          have hx' : x ∉ Metric.ball (0 : E) R := hx
          have hRx : R ≤ ‖x‖ := by simpa [Metric.mem_ball, dist_zero_right] using hx'
          have hsq : 1 + R ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
            have : R ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith
            linarith
          have hexp : (s₂ - s₁) / 2 = -σ / 2 := by simp only [σ]; ring
          rw [hexp]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]
          positivity
      have h1 :
          ‖B ∘L Lp.multiplicationOperator (E := F) (wDiff * chiBallComplLp (E := E) R)‖ ≤
            ‖B‖ * (1 + R ^ 2) ^ (-σ / 2) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left ((Lp.norm_multiplicationOperator_le _).trans hmul_norm)
            (ContinuousLinearMap.opNorm_nonneg _))
      have h2 : ‖B‖ * (1 + R ^ 2) ^ (-σ / 2) ≤ (‖B‖ + 1) * (1 + R ^ 2) ^ (-σ / 2) := by
        gcongr; linarith
      exact (h1.trans h2).trans_lt hRε
    have hQLAP : ‖Q_L ∘L A ∘L P_R‖ < ε / 2 := by
      have hbound := norm_complProj_comp_le (E := E) (F := F) hδ hs hL2R
      have h2 : C' * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) ≤
          (C' + 1) * (1 + (L / 2) ^ 2) ^ (-(1 : ℝ) / 2) := by
        gcongr; linarith
      exact (hbound.trans h2).trans_lt hLε
    refine ⟨P_L ∘L A ∘L P_R, isCompactOperator_ballProj_comp hδ hs.le L R, ?_⟩
    rw [dist_eq_norm]
    have hdiff : A - P_L ∘L A ∘L P_R = Q_L ∘L A ∘L P_R + A ∘L Q_R := by
      ext1 v
      have h1 : A v = A (P_R v) + A (Q_R v) := by
        rw [← map_add]
        congr 1
        rw [← add_apply, hPQ_R, ContinuousLinearMap.id_apply]
      have h2 : A (P_R v) = P_L (A (P_R v)) + Q_L (A (P_R v)) := by
        rw [← add_apply, hPQ_L, ContinuousLinearMap.id_apply]
      simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
      conv_lhs =>
        lhs
        rw [h1]
        lhs
        rw [h2]
      abel
    rw [hdiff]
    have htri : ‖Q_L ∘L A ∘L P_R + A ∘L Q_R‖ ≤ ‖Q_L ∘L A ∘L P_R‖ + ‖A ∘L Q_R‖ :=
      norm_add_le (Q_L ∘L A ∘L P_R) (A ∘L Q_R)
    exact htri.trans_lt ((add_lt_add hQLAP hAQR).trans_eq (add_halves ε))
  let I₁ : WeightedSobolevSpace E F k₁ s₁ →L[ℂ] Lp F 2 (volume : Measure E) :=
    (WeightedSobolevSpace.toLpₗᵢ E F k₁ s₁).toLinearIsometry.toContinuousLinearMap
  let I₂ : Lp F 2 (volume : Measure E) →L[ℂ] WeightedSobolevSpace E F k₂ s₂ :=
    (WeightedSobolevSpace.toLpₗᵢ E F k₂ s₂).symm.toLinearIsometry.toContinuousLinearMap
  have hfac : weightedSobolevInclusion (E := E) (F := F) hk.le hs.le = I₂ ∘L A ∘L I₁ := by
    ext1 u
    apply WeightedSobolevSpace.injective_toLp E F k₂ s₂
    simp only [I₁, I₂, A, B, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      WeightedSobolevSpace.toLpₗᵢ_apply, WeightedSobolevSpace.toLpₗᵢ_symm_apply,
      WeightedSobolevSpace.toLp_ofLp, Lp.multiplicationOperator_apply,
      toLp_weightedSobolevInclusion_of_lt hk hs.le]
    congr 1
    apply Lp.ext
    filter_upwards [toLp_weightInclusion_ae_eq hs.le u,
      Lp.coeFn_lpSMul (r := 2) wDiff u.toLp,
      (memLp_japWeightDiff (E := E) (s₁ := s₁) (s₂ := s₂) hs.le).coeFn_toLp]
      with x hx hsmul hm
    change (wDiff • u.toLp) x = _ at hsmul
    change wDiff x = _ at hm
    rw [hx, hsmul, Pi.smul_apply', hm]
  rw [hfac]
  have h1 : IsCompactOperator (A ∘L I₁) := hA.comp_clm I₁
  exact h1.clm_comp I₂

end GeneralRellich

end WeightedBessel
