/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.WeightedConvolution

/-!
# Symmetry Maps, Lifting, Weight Interpolation, and Coupled State Spaces on $W_m$

This module extends the weighted Fourier $L^1$ spaces `WaterWave.WeightedFourier`
(`W_m(E) := L^1(ℝ, E; (1 + |k|)^m dk)`) and convolution Banach algebras `wfMul` with:

1. **Symmetry compatibility and continuity**: commutation of `wfReflect` and `wfConjReflect` with
   `wfEmbed`, `wfMulFreq`, and `wfMapCLM`, continuity of `wfConjReflect` and pointwise inverse
   Fourier evaluation `f ↦ wfInv f X`, and the bilinear Lipschitz bound for `wfMul`.
2. **Scalar-to-Banach-space lifting**: `wfLiftScalar m v` lifting scalar weighted Fourier
   functions `W_m(ℂ)` to `W_m(E)` via Mathlib's `ContinuousLinearMap.toSpanSingleton ℂ v`.
3. **Generalized weighted hyperbolic secant elements and exponential-weight interpolation**:
   `wfWeightedSech` in `W_m(R)` and `wfWeightInterp` interpolating between weighted Fourier
   representations of exponentially weighted functions `e^{σ₀ X} g(X)` and `e^{σ₁ X} g(X)` at
   any intermediate exponent `σ₀ < σ < σ₁`.
4. **Affine multiplication**: `wfMulAff c q f` modeling `(c + wfInv q) * wfInv f` in `W_m(R)`.
5. **Parameterized coupled state space**: `WeightedCoupledState`, its sup-norm
   `NormedAddCommGroup` and `CompleteSpace` instances, the 12-condition symmetry predicate
   `WeightedCoupledState.IsSymm`, and the closed symmetric ball `WeightedCoupledState.symmBall`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.Analysis.RotationalWaterWaves.wfLiftScalar`: rank-one scalar-to-Banach lifting on
  `W_m`.
- `PaperLib.Analysis.RotationalWaterWaves.wfWeightedSech`: algebra-valued weighted hyperbolic
  secant element in `W_m(R)`.
- `PaperLib.Analysis.RotationalWaterWaves.wfWeightInterp`: exponential-weight interpolation map on
  `W_m(R)` for `σ₀ < σ < σ₁`.
- `PaperLib.Analysis.RotationalWaterWaves.wfMulAff`: affine convolution multiplication on `W_m(R)`.
- `PaperLib.Analysis.RotationalWaterWaves.WeightedCoupledState`: six-component coupled weighted
  Fourier state space with sup-norm.
- `PaperLib.Analysis.RotationalWaterWaves.WeightedCoupledState.IsSymm`: conjugate-reflection,
  parity, and exponential weight consistency predicate.
- `PaperLib.Analysis.RotationalWaterWaves.WeightedCoupledState.symmBall`: symmetric ball in
  `WeightedCoupledState`.

## Main results

- `PaperLib.Analysis.RotationalWaterWaves.wfReflect_wfEmbed`,
  `PaperLib.Analysis.RotationalWaterWaves.wfConjReflect_wfEmbed`,
  `PaperLib.Analysis.RotationalWaterWaves.wfReflect_wfMulFreq`,
  `PaperLib.Analysis.RotationalWaterWaves.wfConjReflect_wfMulFreq`,
  `PaperLib.Analysis.RotationalWaterWaves.wfConjReflect_wfMapCLM`,
  `PaperLib.Analysis.RotationalWaterWaves.continuous_wfConjReflect`,
  `PaperLib.Analysis.RotationalWaterWaves.continuous_wfInv_at`,
  `PaperLib.Analysis.RotationalWaterWaves.norm_wfMul_sub_le`.
- `PaperLib.Analysis.RotationalWaterWaves.wfInv_wfLiftScalar`,
  `PaperLib.Analysis.RotationalWaterWaves.wfInv_wfWeightInterp`,
  `PaperLib.Analysis.RotationalWaterWaves.wfInv_wfMulAff`,
  `PaperLib.Analysis.RotationalWaterWaves.norm_wfMulAff_sub_le`.
- `PaperLib.Analysis.RotationalWaterWaves.WeightedCoupledState.isClosed_symmBall`,
  `PaperLib.Analysis.RotationalWaterWaves.WeightedCoupledState.zero_mem_symmBall`.

## References

- M. E. Taylor, *Partial Differential Equations I: Basic Theory*, 2nd ed., Springer, 2010,
  DOI `10.1007/978-1-4419-7055-8`.
- A. Constantin, *Nonlinear Water Waves with Applications to Wave-Current Interactions and
  Tsunamis*, SIAM, 2011, DOI `10.1137/1.9781611971873`.
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS, 2013,
  DOI `10.1090/surv/188`.
- M. D. Groves and E. Wahlén, *Spatial dynamics methods for solitary gravity-capillary water waves
  with an arbitrary distribution of vorticity*, SIAM J. Math. Anal. **39** (2007), no. 3, 932–964,
  DOI `10.1137/060676040`.
- M. D. Groves and E. Wahlén, *Small-amplitude Stokes and solitary gravity water waves with an
  arbitrary distribution of vorticity*, Phys. D **237** (2008), no. 10–12, 1530–1538,
  DOI `10.1016/j.physd.2008.03.015`.
-/

namespace PaperLib.Analysis.RotationalWaterWaves

open MeasureTheory Set Filter Topology
open WaterWave

/-! ### Weighted Fourier Symmetry and Continuity Helpers -/

section SymmetryAndContinuity

variable {E E₁ E₂ : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Reflection commutes with the weighted Fourier embedding `wfEmbed`. -/
public lemma wfReflect_wfEmbed {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (f : WeightedFourier E m₂) :
    wfReflect (wfEmbed h f) = wfEmbed h (wfReflect f) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfEmbed h f (-k)) =ᵐ[volume] fun k ↦ f (-k) :=
    (wfEmbed_ae_eq h f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfEmbed h f), href, wfEmbed_ae_eq h (wfReflect f),
    wfReflect_ae_eq f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Conjugate reflection commutes with the weighted Fourier embedding `wfEmbed`. -/
public lemma wfConjReflect_wfEmbed {m₁ m₂ : ℕ} (h : m₁ ≤ m₂)
    (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖) (f : WeightedFourier E m₂) :
    wfConjReflect J hJ (wfEmbed h f) = wfEmbed h (wfConjReflect J hJ f) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfEmbed h f (-k)) =ᵐ[volume] fun k ↦ f (-k) :=
    (wfEmbed_ae_eq h f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (wfEmbed h f), href,
    wfEmbed_ae_eq h (wfConjReflect J hJ f), wfConjReflect_ae_eq J hJ f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Reflection anticommutes with the frequency-differentiation multiplier `wfMulFreq`. -/
public lemma wfReflect_wfMulFreq (m : ℕ) (f : WeightedFourier E (m + 1)) :
    wfReflect (wfMulFreq m f) = -wfMulFreq m (wfReflect f) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfMulFreq m f (-k)) =ᵐ[volume]
      fun k ↦ (2 * Real.pi * Complex.I * ((-k : ℝ) : ℂ)) • f (-k) :=
    (wfMulFreq_ae_eq f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfReflect_ae_eq (wfMulFreq m f), href, wf_neg_ae (wfMulFreq m (wfReflect f)),
    wfMulFreq_ae_eq (wfReflect f), wfReflect_ae_eq f] with k h1 h2 h3 h4 h5
  rw [h1, h2, h3, h4, h5, Complex.ofReal_neg, mul_neg, neg_smul]

/-- Conjugate reflection commutes with the frequency-differentiation multiplier `wfMulFreq`. -/
public lemma wfConjReflect_wfMulFreq (m : ℕ)
    (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖) (f : WeightedFourier E (m + 1)) :
    wfConjReflect J hJ (wfMulFreq m f) = wfMulFreq m (wfConjReflect J hJ f) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfMulFreq m f (-k)) =ᵐ[volume]
      fun k ↦ (2 * Real.pi * Complex.I * ((-k : ℝ) : ℂ)) • f (-k) :=
    (wfMulFreq_ae_eq f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J hJ (wfMulFreq m f), href,
    wfMulFreq_ae_eq (wfConjReflect J hJ f), wfConjReflect_ae_eq J hJ f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, map_smulₛₗ]
  congr 1
  simp only [Complex.ofReal_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_neg]
  ring

/-- Conjugate reflection intertwines with pointwise application of a continuous linear map
satisfying `J₂ (L v) = L (J₁ v)`. -/
public lemma wfConjReflect_wfMapCLM {m : ℕ} (L : E₁ →L[ℂ] E₂)
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (hLJ : ∀ v, J₂ (L v) = L (J₁ v)) (f : WeightedFourier E₁ m) :
    wfConjReflect J₂ hJ₂ (wfMapCLM L f) = wfMapCLM L (wfConjReflect J₁ hJ₁ f) := by
  refine wf_ext_ae ?_
  have href : (fun k : ℝ ↦ wfMapCLM L f (-k)) =ᵐ[volume] fun k ↦ L (f (-k)) :=
    (wfMapCLM_ae_eq L f).comp_tendsto
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.tendsto_ae
  filter_upwards [wfConjReflect_ae_eq J₂ hJ₂ (wfMapCLM L f), href,
    wfMapCLM_ae_eq L (wfConjReflect J₁ hJ₁ f), wfConjReflect_ae_eq J₁ hJ₁ f] with k h1 h2 h3 h4
  rw [h1, h2, h3, h4, hLJ]

/-- Conjugate reflection `wfConjReflect J hJ` is continuous on `WeightedFourier E m`. -/
public lemma continuous_wfConjReflect {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    Continuous (wfConjReflect (m := m) J hJ) := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← wfConjReflect_sub, norm_wfConjReflect, ← dist_eq_norm]
  exact hg

/-- Pointwise evaluation of the inverse Fourier transform `f ↦ wfInv f X` is continuous on
`WeightedFourier E m`. -/
public lemma continuous_wfInv_at {m : ℕ} (X : ℝ) :
    Continuous (fun f : WeightedFourier E m ↦ wfInv f X) := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ⟨ε, hε, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← wfInv_sub]
  exact (norm_wfInv_le (g - f) X).trans_lt (by simpa only [dist_eq_norm] using hg)

/-- Bilinear Lipschitz bound for convolution multiplication `wfMul`. -/
public lemma norm_wfMul_sub_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] {m : ℕ}
    (f₁ f₂ g₁ g₂ : WeightedFourier R m) :
    ‖wfMul f₁ g₁ - wfMul f₂ g₂‖ ≤ ‖f₁‖ * ‖g₁ - g₂‖ + ‖f₁ - f₂‖ * ‖g₂‖ := by
  have hsplit : wfMul f₁ g₁ - wfMul f₂ g₂ = wfMul f₁ (g₁ - g₂) + wfMul (f₁ - f₂) g₂ := by
    rw [wfMul_sub_right, wfMul_sub_left]
    abel
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add (norm_wfMul_le f₁ (g₁ - g₂))
    (norm_wfMul_le (f₁ - f₂) g₂))

end SymmetryAndContinuity

/-! ### Scalar-to-Banach-Space Lifting -/

section LiftScalar

/-- Lift scalar weighted Fourier functions `WeightedFourier ℂ m` into `WeightedFourier E m`
via `ContinuousLinearMap.toSpanSingleton ℂ v`. -/
@[expose] public noncomputable def wfLiftScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (v : E) : WeightedFourier ℂ m →L[ℂ] WeightedFourier E m :=
  wfMapCLM (ContinuousLinearMap.toSpanSingleton ℂ v)

/-- Inverse Fourier transform commutes with scalar lifting `wfLiftScalar`. -/
public lemma wfInv_wfLiftScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {m : ℕ} (v : E) (f : WeightedFourier ℂ m) (X : ℝ) :
    wfInv (wfLiftScalar m v f) X = wfInv f X • v := by
  rw [wfLiftScalar, wfInv_mapCLM, ContinuousLinearMap.toSpanSingleton_apply]

/-- Norm bound for scalar lifting `wfLiftScalar`. -/
public lemma norm_wfLiftScalar_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (v : E) (f : WeightedFourier ℂ m) :
    ‖wfLiftScalar m v f‖ ≤ ‖v‖ * ‖f‖ := by
  have hspan : ‖ContinuousLinearMap.toSpanSingleton ℂ v‖ ≤ ‖v‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun z ↦ ?_
    rw [ContinuousLinearMap.toSpanSingleton_apply, norm_smul, mul_comm]
  exact (norm_wfMapCLM_le (ContinuousLinearMap.toSpanSingleton ℂ v) f).trans
    (mul_le_mul_of_nonneg_right hspan (norm_nonneg f))

/-- Reflection commutes with scalar lifting `wfLiftScalar`. -/
public lemma wfReflect_wfLiftScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (v : E) (f : WeightedFourier ℂ m) :
    wfReflect (wfLiftScalar m v f) = wfLiftScalar m v (wfReflect f) :=
  wfReflect_wfMapCLM (ContinuousLinearMap.toSpanSingleton ℂ v) f

/-- Conjugate reflection intertwines with scalar lifting onto a `J`-fixed vector `v`. -/
public lemma wfConjReflect_wfLiftScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} (J : E →L⋆[ℂ] E) (hJ : ∀ w, ‖J w‖ = ‖w‖) {v : E} (hv : J v = v)
    (f : WeightedFourier ℂ m) :
    wfConjReflect J hJ (wfLiftScalar m v f) =
      wfLiftScalar m v (wfConjReflect complexConjSLM norm_complexConjSLM f) := by
  refine wfConjReflect_wfMapCLM (ContinuousLinearMap.toSpanSingleton ℂ v)
    complexConjSLM norm_complexConjSLM J hJ (fun z ↦ ?_) f
  rw [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.toSpanSingleton_apply,
    complexConjSLM_apply, map_smulₛₗ, hv]

end LiftScalar

/-! ### Generalized Weighted Hyperbolic Secant Elements and Exponential-Weight Interpolation -/

section WeightedSechAndInterp

/-- Generalized weighted hyperbolic secant element `X ↦ weightedSech α β X • (1 : R)` in
`WeightedFourier R m` whenever `|α| < β`. -/
@[expose] public noncomputable def wfWeightedSech (R : Type*) [NormedCommRing R] [NormedAlgebra ℂ R]
    {α β : ℝ} (hαβ : |α| < β) (m : ℕ) : WeightedFourier R m :=
  wfLiftScalar m (1 : R) (weightedSechW hαβ m)

/-- Inverse Fourier evaluation of `wfWeightedSech`. -/
public lemma wfInv_wfWeightedSech {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {α β : ℝ} (hαβ : |α| < β) (m : ℕ) (X : ℝ) :
    wfInv (wfWeightedSech R hαβ m) X = weightedSech α β X • (1 : R) := by
  rw [wfWeightedSech, wfInv_wfLiftScalar, wfInv_weightedSechW]

/-- General norm bound for `wfWeightedSech` in terms of `‖(1 : R)‖` and `‖weightedSechW hαβ m‖`. -/
public lemma norm_wfWeightedSech_le (R : Type*) [NormedCommRing R] [NormedAlgebra ℂ R]
    {α β : ℝ} (hαβ : |α| < β) (m : ℕ) :
    ‖wfWeightedSech R hαβ m‖ ≤ ‖(1 : R)‖ * ‖weightedSechW hαβ m‖ :=
  norm_wfLiftScalar_le (1 : R) (weightedSechW hαβ m)

/-- Norm bound for `wfWeightedSech` when `‖(1 : R)‖ ≤ 1`. -/
public lemma norm_wfWeightedSech_le_of_norm_one_le {R : Type*}
    [NormedCommRing R] [NormedAlgebra ℂ R] (h1 : ‖(1 : R)‖ ≤ 1)
    {α β : ℝ} (hαβ : |α| < β) (m : ℕ) :
    ‖wfWeightedSech R hαβ m‖ ≤ ‖weightedSechW hαβ m‖ :=
  (norm_wfWeightedSech_le R hαβ m).trans (mul_le_of_le_one_left (norm_nonneg _) h1)

/-- Conjugate reflection invariance of `wfWeightedSech` when `J 1 = 1`. -/
public lemma wfConjReflect_wfWeightedSech {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJ1 : J 1 = 1)
    {α β : ℝ} (hαβ : |α| < β) (m : ℕ) :
    wfConjReflect J hJ (wfWeightedSech R hαβ m) = wfWeightedSech R hαβ m := by
  rw [wfWeightedSech, wfConjReflect_wfLiftScalar J hJ hJ1, wfConjReflect_weightedSechW]

/-- Evenness reflection invariance of `wfWeightedSech` at `α = 0`. -/
public lemma wfReflect_wfWeightedSech_zero (R : Type*) [NormedCommRing R] [NormedAlgebra ℂ R]
    {β : ℝ} (hβ : |(0 : ℝ)| < β) (m : ℕ) :
    wfReflect (wfWeightedSech R hβ m) = wfWeightedSech R hβ m := by
  rw [wfWeightedSech, wfReflect_wfLiftScalar, wfReflect_weightedSechW_zero]

/-- An intermediate weight `σ₀ < σ < σ₁` satisfies `|σ - (σ₀ + σ₁) / 2| < (σ₁ - σ₀) / 2`. -/
public lemma abs_sub_mid_lt_half_sub {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁) :
    |σ - (σ₀ + σ₁) / 2| < (σ₁ - σ₀) / 2 :=
  abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Exponential-weight interpolation operator in `WeightedFourier R m` for `σ₀ < σ < σ₁`. -/
@[expose] public noncomputable def wfWeightInterp {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    (f₀ f₁ : WeightedFourier R m) : WeightedFourier R m :=
  wfMul (wfWeightedSech R (abs_sub_mid_lt_half_sub h₀ h₁) m) (f₀ + f₁)

/-- Pointwise inverse Fourier formula for `wfWeightInterp` under exponential consistency between
`f₀` and `f₁`. -/
public lemma wfInv_wfWeightInterp {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    {f₀ f₁ : WeightedFourier R m}
    (hcons : ∀ X, wfInv f₁ X = ((Real.exp ((σ₁ - σ₀) * X) : ℝ) : ℂ) • wfInv f₀ X) (X : ℝ) :
    wfInv (wfWeightInterp h₀ h₁ f₀ f₁) X =
      ((Real.exp ((σ - σ₀) * X) : ℝ) : ℂ) • wfInv f₀ X := by
  rw [wfWeightInterp, wfInv_wfMul, wfInv_wfWeightedSech, wfInv_add, hcons X]
  have hsum :
      wfInv f₀ X + ((Real.exp ((σ₁ - σ₀) * X) : ℝ) : ℂ) • wfInv f₀ X =
        ((1 + Real.exp ((σ₁ - σ₀) * X) : ℝ) : ℂ) • wfInv f₀ X := by
    push_cast
    rw [add_smul, one_smul]
  rw [hsum, smul_mul_smul_comm, one_mul]
  congr 1
  rw [weightedSech_def, weightedSechR_def]
  norm_cast
  have hden : Real.exp ((σ₁ - σ₀) / 2 * X) + Real.exp (-((σ₁ - σ₀) / 2) * X) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  rw [div_mul_eq_mul_div, div_eq_iff hden]
  have h1 : (σ - (σ₀ + σ₁) / 2) * X = (σ - σ₀) * X + -((σ₁ - σ₀) / 2) * X := by ring
  have h2 : (σ₁ - σ₀) / 2 * X = -((σ₁ - σ₀) / 2) * X + (σ₁ - σ₀) * X := by ring
  calc Real.exp ((σ - (σ₀ + σ₁) / 2) * X) * (1 + Real.exp ((σ₁ - σ₀) * X))
      = Real.exp ((σ - σ₀) * X + -((σ₁ - σ₀) / 2) * X) * (1 + Real.exp ((σ₁ - σ₀) * X)) := by
          rw [h1]
    _ = Real.exp ((σ - σ₀) * X) * Real.exp (-((σ₁ - σ₀) / 2) * X) *
          (1 + Real.exp ((σ₁ - σ₀) * X)) := by rw [Real.exp_add]
    _ = Real.exp ((σ - σ₀) * X) *
          (Real.exp (-((σ₁ - σ₀) / 2) * X) +
            Real.exp (-((σ₁ - σ₀) / 2) * X + (σ₁ - σ₀) * X)) := by
          rw [Real.exp_add]; ring
    _ = Real.exp ((σ - σ₀) * X) *
          (Real.exp ((σ₁ - σ₀) / 2 * X) + Real.exp (-((σ₁ - σ₀) / 2) * X)) := by
          rw [← h2]; ring

/-- Pointwise inverse Fourier formula for `wfWeightInterp` from a common base profile `g`. -/
public lemma wfInv_wfWeightInterp_of_base {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    {g : ℝ → R} {f₀ f₁ : WeightedFourier R m}
    (hf₀ : ∀ X, wfInv f₀ X = ((Real.exp (σ₀ * X) : ℝ) : ℂ) • g X)
    (hf₁ : ∀ X, wfInv f₁ X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • g X) (X : ℝ) :
    wfInv (wfWeightInterp h₀ h₁ f₀ f₁) X = ((Real.exp (σ * X) : ℝ) : ℂ) • g X := by
  have hcons : ∀ Y, wfInv f₁ Y = ((Real.exp ((σ₁ - σ₀) * Y) : ℝ) : ℂ) • wfInv f₀ Y := by
    intro Y
    rw [hf₁ Y, hf₀ Y, smul_smul]
    congr 1
    norm_cast
    rw [← Real.exp_add]
    congr 1
    ring
  rw [wfInv_wfWeightInterp h₀ h₁ hcons X, hf₀ X, smul_smul]
  congr 1
  norm_cast
  rw [← Real.exp_add]
  congr 1
  ring

/-- Norm bound for `wfWeightInterp`. -/
public lemma norm_wfWeightInterp_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁) (f₀ f₁ : WeightedFourier R m) :
    ‖wfWeightInterp h₀ h₁ f₀ f₁‖ ≤
      ‖(1 : R)‖ * ‖weightedSechW (abs_sub_mid_lt_half_sub h₀ h₁) m‖ * (‖f₀‖ + ‖f₁‖) := by
  refine (norm_wfMul_le _ _).trans ?_
  exact mul_le_mul (norm_wfWeightedSech_le R (abs_sub_mid_lt_half_sub h₀ h₁) m)
    (norm_add_le f₀ f₁) (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Norm bound for `wfWeightInterp` when `‖(1 : R)‖ ≤ 1`. -/
public lemma norm_wfWeightInterp_le_of_norm_one_le {R : Type*}
    [NormedCommRing R] [NormedAlgebra ℂ R] (h1 : ‖(1 : R)‖ ≤ 1)
    {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    (f₀ f₁ : WeightedFourier R m) :
    ‖wfWeightInterp h₀ h₁ f₀ f₁‖ ≤
      ‖weightedSechW (abs_sub_mid_lt_half_sub h₀ h₁) m‖ * (‖f₀‖ + ‖f₁‖) := by
  refine (norm_wfMul_le _ _).trans ?_
  exact mul_le_mul (norm_wfWeightedSech_le_of_norm_one_le h1 (abs_sub_mid_lt_half_sub h₀ h₁) m)
    (norm_add_le f₀ f₁) (norm_nonneg _) (norm_nonneg _)

/-- Linearity of `wfWeightInterp` under subtraction. -/
public lemma wfWeightInterp_sub {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    (f₀ f₁ g₀ g₁ : WeightedFourier R m) :
    wfWeightInterp h₀ h₁ f₀ f₁ - wfWeightInterp h₀ h₁ g₀ g₁ =
      wfWeightInterp h₀ h₁ (f₀ - g₀) (f₁ - g₁) := by
  rw [wfWeightInterp, wfWeightInterp, wfWeightInterp, ← wfMul_sub_right]
  congr 1
  abel

/-- Conjugate reflection invariance of `wfWeightInterp`. -/
public lemma wfConjReflect_wfWeightInterp {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {m : ℕ} {σ₀ σ σ₁ : ℝ} (h₀ : σ₀ < σ) (h₁ : σ < σ₁)
    (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJmul : ∀ a b, J (a * b) = J a * J b)
    (hJ1 : J 1 = 1) {f₀ f₁ : WeightedFourier R m}
    (hf₀ : wfConjReflect J hJ f₀ = f₀) (hf₁ : wfConjReflect J hJ f₁ = f₁) :
    wfConjReflect J hJ (wfWeightInterp h₀ h₁ f₀ f₁) = wfWeightInterp h₀ h₁ f₀ f₁ := by
  rw [wfWeightInterp, wfConjReflect_wfMul J hJ hJmul,
    wfConjReflect_wfWeightedSech J hJ hJ1, wfConjReflect_add, hf₀, hf₁]

end WeightedSechAndInterp

/-! ### General Affine Multiplication on `WeightedFourier R m` -/

section AffineMul

/-- Affine convolution multiplication `wfMulAff c q f = wfMapCLM (mul ℂ R c) f + wfMul q f`. -/
@[expose] public noncomputable def wfMulAff {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} (c : R) (q f : WeightedFourier R m) : WeightedFourier R m :=
  wfMapCLM (ContinuousLinearMap.mul ℂ R c) f + wfMul q f

/-- Pointwise inverse Fourier evaluation of `wfMulAff`. -/
public lemma wfInv_wfMulAff {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {m : ℕ} (c : R) (q f : WeightedFourier R m) (X : ℝ) :
    wfInv (wfMulAff c q f) X = (c + wfInv q X) * wfInv f X := by
  rw [wfMulAff, wfInv_add, wfInv_mapCLM, wfInv_wfMul, ContinuousLinearMap.mul_apply', add_mul]

/-- Norm bound for `wfMulAff`. -/
public lemma norm_wfMulAff_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} (c : R) (q f : WeightedFourier R m) :
    ‖wfMulAff c q f‖ ≤ (‖c‖ + ‖q‖) * ‖f‖ := by
  rw [wfMulAff, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_wfMul_le q f))
  exact (norm_wfMapCLM_le (ContinuousLinearMap.mul ℂ R c) f).trans
    (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℂ R c) (norm_nonneg f))

/-- Bilinear Lipschitz bound for `wfMulAff`. -/
public lemma norm_wfMulAff_sub_le {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} (c : R) (q₁ q₂ f₁ f₂ : WeightedFourier R m) :
    ‖wfMulAff c q₁ f₁ - wfMulAff c q₂ f₂‖ ≤
      (‖c‖ + ‖q₁‖) * ‖f₁ - f₂‖ + ‖q₁ - q₂‖ * ‖f₂‖ := by
  have hsplit : wfMulAff c q₁ f₁ - wfMulAff c q₂ f₂ =
      wfMapCLM (ContinuousLinearMap.mul ℂ R c) (f₁ - f₂) + (wfMul q₁ f₁ - wfMul q₂ f₂) := by
    rw [wfMulAff, wfMulAff, map_sub]
    abel
  rw [hsplit]
  have hlin : ‖wfMapCLM (ContinuousLinearMap.mul ℂ R c) (f₁ - f₂)‖ ≤ ‖c‖ * ‖f₁ - f₂‖ :=
    (norm_wfMapCLM_le (ContinuousLinearMap.mul ℂ R c) (f₁ - f₂)).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_apply_le ℂ R c) (norm_nonneg _))
  calc ‖wfMapCLM (ContinuousLinearMap.mul ℂ R c) (f₁ - f₂) + (wfMul q₁ f₁ - wfMul q₂ f₂)‖
      ≤ ‖wfMapCLM (ContinuousLinearMap.mul ℂ R c) (f₁ - f₂)‖ + ‖wfMul q₁ f₁ - wfMul q₂ f₂‖ :=
          norm_add_le _ _
    _ ≤ ‖c‖ * ‖f₁ - f₂‖ + (‖q₁‖ * ‖f₁ - f₂‖ + ‖q₁ - q₂‖ * ‖f₂‖) :=
          add_le_add hlin (norm_wfMul_sub_le q₁ q₂ f₁ f₂)
    _ = (‖c‖ + ‖q₁‖) * ‖f₁ - f₂‖ + ‖q₁ - q₂‖ * ‖f₂‖ := by ring

/-- Reflection commutes with `wfMulAff`. -/
public lemma wfReflect_wfMulAff {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    {m : ℕ} (c : R) (q f : WeightedFourier R m) :
    wfReflect (wfMulAff c q f) = wfMulAff c (wfReflect q) (wfReflect f) := by
  rw [wfMulAff, wfMulAff, map_add, wfReflect_wfMapCLM, wfReflect_wfMul]

/-- Conjugate reflection intertwines with `wfMulAff` when `J c = c`. -/
public lemma wfConjReflect_wfMulAff {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R]
    [CompleteSpace R] {m : ℕ} (J : R →L⋆[ℂ] R) (hJ : ∀ v, ‖J v‖ = ‖v‖)
    (hJmul : ∀ a b, J (a * b) = J a * J b) {c : R} (hc : J c = c)
    (q f : WeightedFourier R m) :
    wfConjReflect J hJ (wfMulAff c q f) =
      wfMulAff c (wfConjReflect J hJ q) (wfConjReflect J hJ f) := by
  rw [wfMulAff, wfMulAff, wfConjReflect_add, wfConjReflect_wfMapCLM_mulLeft J hJ hJmul, hc,
    wfConjReflect_wfMul J hJ hJmul]

end AffineMul

/-! ### Parameterized Coupled Weighted-Fourier State Space and Closed Invariant Symmetry Ball -/

/-- Six-component coupled weighted-Fourier state space
`W_{m₁}(E₁)² × W_{m₂}(E₂)⁴`. -/
@[ext] public structure WeightedCoupledState (E₁ E₂ : Type*)
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] (m₁ m₂ : ℕ) where
  /-- Unweighted amplitude component in `WeightedFourier E₁ m₁`. -/
  amp0 : WeightedFourier E₁ m₁
  /-- Exponentially weighted amplitude component in `WeightedFourier E₁ m₁`. -/
  ampW : WeightedFourier E₁ m₁
  /-- Unweighted first flux component in `WeightedFourier E₂ m₂`. -/
  fluxP0 : WeightedFourier E₂ m₂
  /-- Exponentially weighted first flux component in `WeightedFourier E₂ m₂`. -/
  fluxPW : WeightedFourier E₂ m₂
  /-- Unweighted second flux component in `WeightedFourier E₂ m₂`. -/
  fluxX0 : WeightedFourier E₂ m₂
  /-- Exponentially weighted second flux component in `WeightedFourier E₂ m₂`. -/
  fluxXW : WeightedFourier E₂ m₂

namespace WeightedCoupledState

section NormedGroup

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {m₁ m₂ : ℕ}

private noncomputable def toProd (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (WeightedFourier E₁ m₁ × WeightedFourier E₁ m₁) ×
      ((WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂) ×
        (WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂)) :=
  ((x.amp0, x.ampW), ((x.fluxP0, x.fluxPW), (x.fluxX0, x.fluxXW)))

private noncomputable def ofProd
    (p : (WeightedFourier E₁ m₁ × WeightedFourier E₁ m₁) ×
      ((WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂) ×
        (WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂))) :
    WeightedCoupledState E₁ E₂ m₁ m₂ :=
  let ((a0, aW), ((p0, pW), (x0, xW))) := p
  ⟨a0, aW, p0, pW, x0, xW⟩

/-- Sup-norm `NormedAddCommGroup` structure on `WeightedCoupledState`. -/
public noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedCoupledState E₁ E₂ m₁ m₂) where
  zero := ⟨0, 0, 0, 0, 0, 0⟩
  add x y := ⟨x.amp0 + y.amp0, x.ampW + y.ampW, x.fluxP0 + y.fluxP0,
    x.fluxPW + y.fluxPW, x.fluxX0 + y.fluxX0, x.fluxXW + y.fluxXW⟩
  neg x := ⟨-x.amp0, -x.ampW, -x.fluxP0, -x.fluxPW, -x.fluxX0, -x.fluxXW⟩
  sub x y := ⟨x.amp0 - y.amp0, x.ampW - y.ampW, x.fluxP0 - y.fluxP0,
    x.fluxPW - y.fluxPW, x.fluxX0 - y.fluxX0, x.fluxXW - y.fluxXW⟩
  nsmul n x := ⟨n • x.amp0, n • x.ampW, n • x.fluxP0,
    n • x.fluxPW, n • x.fluxX0, n • x.fluxXW⟩
  zsmul z x := ⟨z • x.amp0, z • x.ampW, z • x.fluxP0,
    z • x.fluxPW, z • x.fluxX0, z • x.fluxXW⟩
  norm x := max (max ‖x.amp0‖ ‖x.ampW‖)
    (max (max ‖x.fluxP0‖ ‖x.fluxPW‖) (max ‖x.fluxX0‖ ‖x.fluxXW‖))
  dist x y := max (max ‖x.amp0 - y.amp0‖ ‖x.ampW - y.ampW‖)
    (max (max ‖x.fluxP0 - y.fluxP0‖ ‖x.fluxPW - y.fluxPW‖)
      (max ‖x.fluxX0 - y.fluxX0‖ ‖x.fluxXW - y.fluxXW‖))
  add_assoc a b c := by apply WeightedCoupledState.ext <;> exact add_assoc _ _ _
  zero_add a := by apply WeightedCoupledState.ext <;> exact zero_add _
  add_zero a := by apply WeightedCoupledState.ext <;> exact add_zero _
  nsmul_zero x := by apply WeightedCoupledState.ext <;> exact AddMonoid.nsmul_zero _
  nsmul_succ n x := by apply WeightedCoupledState.ext <;> exact AddMonoid.nsmul_succ n _
  sub_eq_add_neg a b := by apply WeightedCoupledState.ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' a := by apply WeightedCoupledState.ext <;> exact SubNegMonoid.zsmul_zero' _
  zsmul_succ' n a := by apply WeightedCoupledState.ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by apply WeightedCoupledState.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by apply WeightedCoupledState.ext <;> exact neg_add_cancel _
  add_comm a b := by apply WeightedCoupledState.ext <;> exact add_comm _ _
  dist_self x := by
    simp only [sub_self, norm_zero, max_self]
  dist_comm x y := by
    simp only [norm_sub_rev]
  dist_triangle x y z := by
    refine max_le (max_le ?_ ?_) (max_le (max_le ?_ ?_) (max_le ?_ ?_))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.amp0 y.amp0 z.amp0).trans
        (add_le_add ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_left _ _).trans (le_max_left _ _)))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.ampW y.ampW z.ampW).trans
        (add_le_add ((le_max_right _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.fluxP0 y.fluxP0 z.fluxP0).trans
        (add_le_add (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.fluxPW y.fluxPW z.fluxPW).trans
        (add_le_add (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
          (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.fluxX0 y.fluxX0 z.fluxX0).trans
        (add_le_add (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
    · exact (norm_sub_le_norm_sub_add_norm_sub x.fluxXW y.fluxXW z.fluxXW).trans
        (add_le_add (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)))
  eq_of_dist_eq_zero {x y} h := by
    have h0 : max (max ‖x.amp0 - y.amp0‖ ‖x.ampW - y.ampW‖)
        (max (max ‖x.fluxP0 - y.fluxP0‖ ‖x.fluxPW - y.fluxPW‖)
          (max ‖x.fluxX0 - y.fluxX0‖ ‖x.fluxXW - y.fluxXW‖)) ≤ 0 := h.le
    apply WeightedCoupledState.ext
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        (((le_max_left _ _).trans (le_max_left _ _)).trans h0))
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        (((le_max_right _ _).trans (le_max_left _ _)).trans h0))
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h0))
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h0))
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h0))
    · exact sub_eq_zero.mp (norm_le_zero_iff.mp
        ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans h0))
  dist_eq x y := by
    have hneg : ∀ u v : WeightedFourier E₁ m₁, ‖u - v‖ = ‖-u + v‖ := fun u v ↦ by
      rw [← norm_neg (u - v), neg_sub, sub_eq_add_neg, add_comm]
    have hneg₂ : ∀ u v : WeightedFourier E₂ m₂, ‖u - v‖ = ‖-u + v‖ := fun u v ↦ by
      rw [← norm_neg (u - v), neg_sub, sub_eq_add_neg, add_comm]
    rw [hneg x.amp0 y.amp0, hneg x.ampW y.ampW, hneg₂ x.fluxP0 y.fluxP0,
      hneg₂ x.fluxPW y.fluxPW, hneg₂ x.fluxX0 y.fluxX0, hneg₂ x.fluxXW y.fluxXW]
    rfl

@[simp] public lemma zero_amp0 : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).amp0 = 0 := rfl

@[simp] public lemma zero_ampW : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).ampW = 0 := rfl

@[simp] public lemma zero_fluxP0 : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).fluxP0 = 0 := rfl

@[simp] public lemma zero_fluxPW : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).fluxPW = 0 := rfl

@[simp] public lemma zero_fluxX0 : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).fluxX0 = 0 := rfl

@[simp] public lemma zero_fluxXW : (0 : WeightedCoupledState E₁ E₂ m₁ m₂).fluxXW = 0 := rfl

@[simp] public lemma add_amp0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).amp0 = x.amp0 + y.amp0 := rfl

@[simp] public lemma add_ampW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).ampW = x.ampW + y.ampW := rfl

@[simp] public lemma add_fluxP0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).fluxP0 = x.fluxP0 + y.fluxP0 := rfl

@[simp] public lemma add_fluxPW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).fluxPW = x.fluxPW + y.fluxPW := rfl

@[simp] public lemma add_fluxX0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).fluxX0 = x.fluxX0 + y.fluxX0 := rfl

@[simp] public lemma add_fluxXW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x + y).fluxXW = x.fluxXW + y.fluxXW := rfl

@[simp] public lemma neg_amp0 (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).amp0 = -x.amp0 := rfl

@[simp] public lemma neg_ampW (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).ampW = -x.ampW := rfl

@[simp] public lemma neg_fluxP0 (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).fluxP0 = -x.fluxP0 := rfl

@[simp] public lemma neg_fluxPW (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).fluxPW = -x.fluxPW := rfl

@[simp] public lemma neg_fluxX0 (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).fluxX0 = -x.fluxX0 := rfl

@[simp] public lemma neg_fluxXW (x : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (-x).fluxXW = -x.fluxXW := rfl

@[simp] public lemma sub_amp0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).amp0 = x.amp0 - y.amp0 := rfl

@[simp] public lemma sub_ampW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).ampW = x.ampW - y.ampW := rfl

@[simp] public lemma sub_fluxP0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).fluxP0 = x.fluxP0 - y.fluxP0 := rfl

@[simp] public lemma sub_fluxPW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).fluxPW = x.fluxPW - y.fluxPW := rfl

@[simp] public lemma sub_fluxX0 (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).fluxX0 = x.fluxX0 - y.fluxX0 := rfl

@[simp] public lemma sub_fluxXW (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    (x - y).fluxXW = x.fluxXW - y.fluxXW := rfl

private lemma dist_eq_toProd (x y : WeightedCoupledState E₁ E₂ m₁ m₂) :
    dist (toProd x) (toProd y) = dist x y := by
  rw [toProd, toProd, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
  simp only [dist_eq_norm]
  rfl

/-- Completeness of `WeightedCoupledState` when `E₁` and `E₂` are complete. -/
public instance instCompleteSpace [CompleteSpace E₁] [CompleteSpace E₂] :
    CompleteSpace (WeightedCoupledState E₁ E₂ m₁ m₂) := by
  let e : WeightedCoupledState E₁ E₂ m₁ m₂ ≃ᵢ
      (WeightedFourier E₁ m₁ × WeightedFourier E₁ m₁) ×
        ((WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂) ×
          (WeightedFourier E₂ m₂ × WeightedFourier E₂ m₂)) :=
    { toFun := toProd
      invFun := ofProd
      left_inv := fun x ↦ by cases x; rfl
      right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩; rfl
      isometry_toFun := Isometry.of_dist_eq dist_eq_toProd }
  exact e.completeSpace_iff.mpr inferInstance

/-- Bound on `‖x.amp0‖` by `‖x‖`. -/
public lemma norm_amp0_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.amp0‖ ≤ ‖x‖ :=
  (le_max_left ‖x.amp0‖ ‖x.ampW‖).trans (le_max_left _ _)

/-- Bound on `‖x.ampW‖` by `‖x‖`. -/
public lemma norm_ampW_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.ampW‖ ≤ ‖x‖ :=
  (le_max_right ‖x.amp0‖ ‖x.ampW‖).trans (le_max_left _ _)

/-- Bound on `‖x.fluxP0‖` by `‖x‖`. -/
public lemma norm_fluxP0_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.fluxP0‖ ≤ ‖x‖ :=
  ((le_max_left ‖x.fluxP0‖ ‖x.fluxPW‖).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- Bound on `‖x.fluxPW‖` by `‖x‖`. -/
public lemma norm_fluxPW_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.fluxPW‖ ≤ ‖x‖ :=
  ((le_max_right ‖x.fluxP0‖ ‖x.fluxPW‖).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- Bound on `‖x.fluxX0‖` by `‖x‖`. -/
public lemma norm_fluxX0_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.fluxX0‖ ≤ ‖x‖ :=
  ((le_max_left ‖x.fluxX0‖ ‖x.fluxXW‖).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Bound on `‖x.fluxXW‖` by `‖x‖`. -/
public lemma norm_fluxXW_le (x : WeightedCoupledState E₁ E₂ m₁ m₂) : ‖x.fluxXW‖ ≤ ‖x‖ :=
  ((le_max_right ‖x.fluxX0‖ ‖x.fluxXW‖).trans (le_max_right _ _)).trans (le_max_right _ _)

/-- Bound on `‖x‖` from bounds on all six components. -/
public lemma norm_le_of_components {x : WeightedCoupledState E₁ E₂ m₁ m₂} {r : ℝ}
    (h1 : ‖x.amp0‖ ≤ r) (h2 : ‖x.ampW‖ ≤ r)
    (h3 : ‖x.fluxP0‖ ≤ r) (h4 : ‖x.fluxPW‖ ≤ r)
    (h5 : ‖x.fluxX0‖ ≤ r) (h6 : ‖x.fluxXW‖ ≤ r) :
    ‖x‖ ≤ r :=
  max_le (max_le h1 h2) (max_le (max_le h3 h4) (max_le h5 h6))

/-- Continuity of the `amp0` coordinate projection. -/
public lemma continuous_amp0 :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.amp0) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_amp0]
    exact (norm_amp0_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

/-- Continuity of the `ampW` coordinate projection. -/
public lemma continuous_ampW :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.ampW) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_ampW]
    exact (norm_ampW_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

/-- Continuity of the `fluxP0` coordinate projection. -/
public lemma continuous_fluxP0 :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.fluxP0) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_fluxP0]
    exact (norm_fluxP0_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

/-- Continuity of the `fluxPW` coordinate projection. -/
public lemma continuous_fluxPW :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.fluxPW) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_fluxPW]
    exact (norm_fluxPW_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

/-- Continuity of the `fluxX0` coordinate projection. -/
public lemma continuous_fluxX0 :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.fluxX0) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_fluxX0]
    exact (norm_fluxX0_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

/-- Continuity of the `fluxXW` coordinate projection. -/
public lemma continuous_fluxXW :
    Continuous (fun x : WeightedCoupledState E₁ E₂ m₁ m₂ ↦ x.fluxXW) :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [dist_eq_norm, ← sub_fluxXW]
    exact (norm_fluxXW_le (y - x)).trans_lt (by simpa only [dist_eq_norm] using hy)⟩

end NormedGroup

section SymmetryBall

/-- Conjugate-reflection, parity, and exponential-weight consistency predicate on
`WeightedCoupledState`. -/
public structure IsSymm
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {m₁ m₂ : ℕ}
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (σ₁ σ₂ : ℝ) (x : WeightedCoupledState E₁ E₂ m₁ m₂) : Prop where
  /-- Conjugate-reflection invariance of `amp0`. -/
  conj_amp0 : wfConjReflect J₁ hJ₁ x.amp0 = x.amp0
  /-- Conjugate-reflection invariance of `ampW`. -/
  conj_ampW : wfConjReflect J₁ hJ₁ x.ampW = x.ampW
  /-- Conjugate-reflection invariance of `fluxP0`. -/
  conj_fluxP0 : wfConjReflect J₂ hJ₂ x.fluxP0 = x.fluxP0
  /-- Conjugate-reflection invariance of `fluxPW`. -/
  conj_fluxPW : wfConjReflect J₂ hJ₂ x.fluxPW = x.fluxPW
  /-- Conjugate-reflection invariance of `fluxX0`. -/
  conj_fluxX0 : wfConjReflect J₂ hJ₂ x.fluxX0 = x.fluxX0
  /-- Conjugate-reflection invariance of `fluxXW`. -/
  conj_fluxXW : wfConjReflect J₂ hJ₂ x.fluxXW = x.fluxXW
  /-- Evenness of `amp0`. -/
  even_amp0 : wfReflect x.amp0 = x.amp0
  /-- Evenness of `fluxP0`. -/
  even_fluxP0 : wfReflect x.fluxP0 = x.fluxP0
  /-- Oddness of `fluxX0`. -/
  odd_fluxX0 : wfReflect x.fluxX0 = -x.fluxX0
  /-- Exponential weight relation between `ampW` and `amp0`. -/
  weight_amp : ∀ X : ℝ, wfInv x.ampW X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • wfInv x.amp0 X
  /-- Exponential weight relation between `fluxPW` and `fluxP0`. -/
  weight_fluxP : ∀ X : ℝ, wfInv x.fluxPW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxP0 X
  /-- Exponential weight relation between `fluxXW` and `fluxX0`. -/
  weight_fluxX : ∀ X : ℝ, wfInv x.fluxXW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxX0 X

/-- Symmetric closed ball of radii `R₁, R₂` in `WeightedCoupledState`. -/
@[expose] public def symmBall
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {m₁ m₂ : ℕ}
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (σ₁ σ₂ R₁ R₂ : ℝ) : Set (WeightedCoupledState E₁ E₂ m₁ m₂) :=
  {x | ‖x.amp0‖ ≤ R₁ ∧ ‖x.ampW‖ ≤ R₁ ∧
    ‖x.fluxP0‖ ≤ R₂ ∧ ‖x.fluxPW‖ ≤ R₂ ∧ ‖x.fluxX0‖ ≤ R₂ ∧ ‖x.fluxXW‖ ≤ R₂ ∧
    x.IsSymm J₁ hJ₁ J₂ hJ₂ σ₁ σ₂}

/-- The symmetric ball `symmBall` is closed in `WeightedCoupledState`. -/
public lemma isClosed_symmBall
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {m₁ m₂ : ℕ}
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (σ₁ σ₂ R₁ R₂ : ℝ) :
    IsClosed (symmBall (m₁ := m₁) (m₂ := m₂) J₁ hJ₁ J₂ hJ₂ σ₁ σ₂ R₁ R₂) := by
  have hnorm_amp0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.amp0‖ ≤ R₁} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_amp0)
  have hnorm_ampW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.ampW‖ ≤ R₁} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_ampW)
  have hnorm_fluxP0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.fluxP0‖ ≤ R₂} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_fluxP0)
  have hnorm_fluxPW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.fluxPW‖ ≤ R₂} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_fluxPW)
  have hnorm_fluxX0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.fluxX0‖ ≤ R₂} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_fluxX0)
  have hnorm_fluxXW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ | ‖x.fluxXW‖ ≤ R₂} :=
    isClosed_Iic.preimage (continuous_norm.comp continuous_fluxXW)
  have hconj_amp0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₁ hJ₁ x.amp0 = x.amp0} :=
    isClosed_eq ((continuous_wfConjReflect J₁ hJ₁).comp continuous_amp0) continuous_amp0
  have hconj_ampW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₁ hJ₁ x.ampW = x.ampW} :=
    isClosed_eq ((continuous_wfConjReflect J₁ hJ₁).comp continuous_ampW) continuous_ampW
  have hconj_fluxP0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₂ hJ₂ x.fluxP0 = x.fluxP0} :=
    isClosed_eq ((continuous_wfConjReflect J₂ hJ₂).comp continuous_fluxP0) continuous_fluxP0
  have hconj_fluxPW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₂ hJ₂ x.fluxPW = x.fluxPW} :=
    isClosed_eq ((continuous_wfConjReflect J₂ hJ₂).comp continuous_fluxPW) continuous_fluxPW
  have hconj_fluxX0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₂ hJ₂ x.fluxX0 = x.fluxX0} :=
    isClosed_eq ((continuous_wfConjReflect J₂ hJ₂).comp continuous_fluxX0) continuous_fluxX0
  have hconj_fluxXW : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfConjReflect J₂ hJ₂ x.fluxXW = x.fluxXW} :=
    isClosed_eq ((continuous_wfConjReflect J₂ hJ₂).comp continuous_fluxXW) continuous_fluxXW
  have heven_amp0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfReflect x.amp0 = x.amp0} :=
    isClosed_eq (wfReflect.continuous.comp continuous_amp0) continuous_amp0
  have heven_fluxP0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfReflect x.fluxP0 = x.fluxP0} :=
    isClosed_eq (wfReflect.continuous.comp continuous_fluxP0) continuous_fluxP0
  have hodd_fluxX0 : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      wfReflect x.fluxX0 = -x.fluxX0} :=
    isClosed_eq (wfReflect.continuous.comp continuous_fluxX0) continuous_fluxX0.neg
  have hw_amp : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      ∀ X : ℝ, wfInv x.ampW X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • wfInv x.amp0 X} := by
    rw [show {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
        ∀ X : ℝ, wfInv x.ampW X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • wfInv x.amp0 X} =
        ⋂ X : ℝ, {x | wfInv x.ampW X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • wfInv x.amp0 X} by
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]]
    exact isClosed_iInter fun X ↦ isClosed_eq ((continuous_wfInv_at X).comp continuous_ampW)
      (continuous_const.smul ((continuous_wfInv_at X).comp continuous_amp0))
  have hw_fluxP : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      ∀ X : ℝ, wfInv x.fluxPW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxP0 X} := by
    rw [show {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
        ∀ X : ℝ, wfInv x.fluxPW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxP0 X} =
        ⋂ X : ℝ, {x | wfInv x.fluxPW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxP0 X} by
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]]
    exact isClosed_iInter fun X ↦ isClosed_eq ((continuous_wfInv_at X).comp continuous_fluxPW)
      (continuous_const.smul ((continuous_wfInv_at X).comp continuous_fluxP0))
  have hw_fluxX : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      ∀ X : ℝ, wfInv x.fluxXW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxX0 X} := by
    rw [show {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
        ∀ X : ℝ, wfInv x.fluxXW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxX0 X} =
        ⋂ X : ℝ, {x | wfInv x.fluxXW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxX0 X} by
      ext x; simp only [Set.mem_iInter, Set.mem_ofPred_eq]]
    exact isClosed_iInter fun X ↦ isClosed_eq ((continuous_wfInv_at X).comp continuous_fluxXW)
      (continuous_const.smul ((continuous_wfInv_at X).comp continuous_fluxX0))
  have hsymm : IsClosed {x : WeightedCoupledState E₁ E₂ m₁ m₂ |
      x.IsSymm J₁ hJ₁ J₂ hJ₂ σ₁ σ₂} := by
    have heq : {x : WeightedCoupledState E₁ E₂ m₁ m₂ | x.IsSymm J₁ hJ₁ J₂ hJ₂ σ₁ σ₂} =
        {x | wfConjReflect J₁ hJ₁ x.amp0 = x.amp0} ∩
        ({x | wfConjReflect J₁ hJ₁ x.ampW = x.ampW} ∩
        ({x | wfConjReflect J₂ hJ₂ x.fluxP0 = x.fluxP0} ∩
        ({x | wfConjReflect J₂ hJ₂ x.fluxPW = x.fluxPW} ∩
        ({x | wfConjReflect J₂ hJ₂ x.fluxX0 = x.fluxX0} ∩
        ({x | wfConjReflect J₂ hJ₂ x.fluxXW = x.fluxXW} ∩
        ({x | wfReflect x.amp0 = x.amp0} ∩
        ({x | wfReflect x.fluxP0 = x.fluxP0} ∩
        ({x | wfReflect x.fluxX0 = -x.fluxX0} ∩
        ({x | ∀ X : ℝ, wfInv x.ampW X = ((Real.exp (σ₁ * X) : ℝ) : ℂ) • wfInv x.amp0 X} ∩
        ({x | ∀ X : ℝ, wfInv x.fluxPW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxP0 X} ∩
        {x | ∀ X : ℝ, wfInv x.fluxXW X = ((Real.exp (σ₂ * X) : ℝ) : ℂ) • wfInv x.fluxX0 X}
          )))))))))) := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ ⟨h.conj_amp0, h.conj_ampW, h.conj_fluxP0, h.conj_fluxPW, h.conj_fluxX0,
        h.conj_fluxXW, h.even_amp0, h.even_fluxP0, h.odd_fluxX0, h.weight_amp,
        h.weight_fluxP, h.weight_fluxX⟩,
        fun ⟨c1, c2, c3, c4, c5, c6, e1, e2, o1, w1, w2, w3⟩ ↦
          ⟨c1, c2, c3, c4, c5, c6, e1, e2, o1, w1, w2, w3⟩⟩
    rw [heq]
    exact hconj_amp0.inter (hconj_ampW.inter (hconj_fluxP0.inter (hconj_fluxPW.inter
      (hconj_fluxX0.inter (hconj_fluxXW.inter (heven_amp0.inter (heven_fluxP0.inter
        (hodd_fluxX0.inter (hw_amp.inter (hw_fluxP.inter hw_fluxX))))))))))
  have hball : symmBall (m₁ := m₁) (m₂ := m₂) J₁ hJ₁ J₂ hJ₂ σ₁ σ₂ R₁ R₂ =
      {x | ‖x.amp0‖ ≤ R₁} ∩ ({x | ‖x.ampW‖ ≤ R₁} ∩ ({x | ‖x.fluxP0‖ ≤ R₂} ∩
        ({x | ‖x.fluxPW‖ ≤ R₂} ∩ ({x | ‖x.fluxX0‖ ≤ R₂} ∩ ({x | ‖x.fluxXW‖ ≤ R₂} ∩
          {x | x.IsSymm J₁ hJ₁ J₂ hJ₂ σ₁ σ₂}))))) := by
    ext x
    simp only [symmBall, Set.mem_inter_iff, Set.mem_ofPred_eq]
  rw [hball]
  exact hnorm_amp0.inter (hnorm_ampW.inter (hnorm_fluxP0.inter (hnorm_fluxPW.inter
    (hnorm_fluxX0.inter (hnorm_fluxXW.inter hsymm)))))

/-- Zero lies in `symmBall` whenever both radii `R₁, R₂` are nonnegative. -/
public lemma zero_mem_symmBall
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {m₁ m₂ : ℕ}
    (J₁ : E₁ →L⋆[ℂ] E₁) (hJ₁ : ∀ v, ‖J₁ v‖ = ‖v‖)
    (J₂ : E₂ →L⋆[ℂ] E₂) (hJ₂ : ∀ v, ‖J₂ v‖ = ‖v‖)
    (σ₁ σ₂ : ℝ) {R₁ R₂ : ℝ} (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂) :
    (0 : WeightedCoupledState E₁ E₂ m₁ m₂) ∈ symmBall J₁ hJ₁ J₂ hJ₂ σ₁ σ₂ R₁ R₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [zero_amp0, norm_zero] using hR₁
  · simpa only [zero_ampW, norm_zero] using hR₁
  · simpa only [zero_fluxP0, norm_zero] using hR₂
  · simpa only [zero_fluxPW, norm_zero] using hR₂
  · simpa only [zero_fluxX0, norm_zero] using hR₂
  · simpa only [zero_fluxXW, norm_zero] using hR₂
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [zero_amp0, zero_ampW, zero_fluxP0, zero_fluxPW, zero_fluxX0, zero_fluxXW,
        wfConjReflect_zero, map_zero, neg_zero, wfInv_zero, smul_zero, implies_true]

end SymmetryBall

end WeightedCoupledState

/-! ### Non-Vacuity Witness -/

/-- Non-zero witness showing `WeightedCoupledState.symmBall` is non-degenerate on `ℂ`. -/
example (m₁ m₂ : ℕ) :
    ∃ x : WeightedCoupledState ℂ ℂ m₁ m₂, x ≠ 0 ∧
      x ∈ WeightedCoupledState.symmBall complexConjSLM norm_complexConjSLM
        complexConjSLM norm_complexConjSLM (1 / 2) 0
        (max ‖weightedSechW (by norm_num : |(0 : ℝ)| < 2) m₁‖
          ‖weightedSechW (by norm_num : |(1 / 2 : ℝ)| < 2) m₁‖) 0 := by
  let a₀ : WeightedFourier ℂ m₁ := weightedSechW (by norm_num : |(0 : ℝ)| < 2) m₁
  let a₁ : WeightedFourier ℂ m₁ := weightedSechW (by norm_num : |(1 / 2 : ℝ)| < 2) m₁
  refine ⟨⟨a₀, a₁, 0, 0, 0, 0⟩, ?_, ?_⟩
  · intro h0
    have hamp : a₀ = 0 := congrArg WeightedCoupledState.amp0 h0
    have heval := congrArg (fun f ↦ wfInv f 0) hamp
    rw [wfInv_weightedSechW, wfInv_zero, weightedSech_def, weightedSechR_def] at heval
    norm_num at heval
  · refine ⟨le_max_left _ _, le_max_right _ _, by simp only [norm_zero, le_refl],
      by simp only [norm_zero, le_refl], by simp only [norm_zero, le_refl],
      by simp only [norm_zero, le_refl], ?_⟩
    refine ⟨wfConjReflect_weightedSechW _ _, wfConjReflect_weightedSechW _ _,
      wfConjReflect_zero _ _ _, wfConjReflect_zero _ _ _, wfConjReflect_zero _ _ _,
      wfConjReflect_zero _ _ _, wfReflect_weightedSechW_zero _ _,
      by simp only [map_zero], by simp only [map_zero, neg_zero], ?_, ?_, ?_⟩
    · intro X
      rw [wfInv_weightedSechW, wfInv_weightedSechW, weightedSech_def, weightedSech_def,
        weightedSechR_def, weightedSechR_def, smul_eq_mul]
      norm_cast
      rw [zero_mul, Real.exp_zero, one_div, mul_div_assoc', mul_one]
    · intro X; simp only [wfInv_zero, smul_zero]
    · intro X; simp only [wfInv_zero, smul_zero]

end PaperLib.Analysis.RotationalWaterWaves
