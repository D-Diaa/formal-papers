/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.RotationalWaterWaves.WeightedFourierMaps
public import PaperLib.Analysis.RotationalWaterWaves.KdVGreen
public import PaperLib.Analysis.RotationalWaterWaves.SolitaryPhysics

/-!
# Solitary Water-Wave Nonlinear Maps, Symmetries, and Algebraic Cancellations

This module constructs the balanced Banach state space `SolitaryState`, the closed invariant
symmetry ball `solitaryBall`, the leading KdV profile and vertical-slice lifting operators, and
the nonlinear forcing maps `(n₁, m₂, R_KdV)` for the small-amplitude rotational solitary-wave
fixed-point formulation on a near-critical laminar background `StripBackground`, under standard
Lean axioms.

## Main definitions

- `SolitaryState`, `IsSolitarySymm`, `solitaryBall`: balanced weighted-Fourier Banach state space
  and its closed real-symmetric, parity-constrained, weight-consistent invariant ball.
- `A0W0`, `A0W34`, `A0DerivW0`, `A0DerivW34`: leading KdV solitary-wave profile and derivative in
  $W_3(\mathbb{C})$ at exponential weights $\sigma = 0$ and $\sigma = 3/4$.
- `amp0`, `amp34`, `ampDeriv0`, `ampDeriv34`, `up0`, `up34`, `uX0`, `uX34`: coupled KdV amplitude
  and vertical/horizontal strip derivative fields.
- `denomPert`, `divDenom`, `divDenomSq`, `nlNtilde0`, `nlNtilde32`, `nlNOne0`, `nlNOne32`,
  `nlMtilde0`, `nlMtilde32`, `nlMTwo0`, `nlMTwo32`, `nlNrem0`, `nlNrem32`, `nlQuadRem0`,
  `nlQuadRem32`, `nlRKdVScaled0`, `nlRKdVScaled32`: Neumann-series denominator inversion,
  Bernoulli and flux nonlinearities, and the $O(\lambda^2)$-factored KdV residual.

## Main results

- `isClosed_solitaryBall`, `zero_mem_solitaryBall`, `zero_lt_three_fourths`,
  `three_fourths_lt_three_halves`: closure and nonemptiness of `solitaryBall` and weight bounds.
- `amp_weight_consistent`, `ampDeriv_weight_consistent`, `up_weight_consistent`,
  `uX_weight_consistent`, `nlNtilde_weight_consistent`, `nlN1_weight_consistent`,
  `nlMtilde_weight_consistent`, `nlM2_weight_consistent`, `nlNrem_weight_consistent`,
  `nlQuadRem_weight_consistent`, `nlRKdVScaled_weight_consistent`: exponential weight consistency
  between $\sigma = 0$, $\sigma = 3/4$, and $\sigma = 3/2$.
- `wfReflect_nlNOne0`, `wfReflect_nlMTwo0`, `wfReflect_nlRKdVScaled0`, and `wfConjReflect_*`:
  even/odd parity at $\sigma = 0$ and Hermitian reality for all nonlinear forcing components.
- `evalClamped_divDenom`, `evalClamped_nlNtilde0`, `evalClamped_nlMtilde0`,
  `wfInv_nlRKdVScaled0_eq`: exact physical-space algebraic identities and $O(\lambda^2)$ KdV
  residual cancellation.

## References

- M. D. Groves and E. Wahlén, *Spatial Dynamics Methods for Solitary Gravity-Capillary Water
  Waves with an Arbitrary Distribution of Vorticity*, SIAM J. Math. Anal. 39 (2007), 932–964,
  DOI `10.1137/060676040`.
- M. D. Groves and E. Wahlén, *Small-amplitude Stokes and solitary gravity water waves with an
  arbitrary distribution of vorticity*, Phys. D 237 (2008), 1530–1538,
  DOI `10.1016/j.physd.2008.03.015`.
- A. Constantin, *Nonlinear Water Waves with Applications to Wave-Current Interactions and
  Tsunamis*, CBMS-NSF Reg. Conf. Ser. Appl. Math. 81, SIAM, 2011,
  DOI `10.1137/1.9781611971873`.
- D. Lannes, *The Water Waves Problem*, Math. Surveys Monogr. 188, AMS, 2013,
  DOI `10.1090/surv/188`.
-/

open MeasureTheory Set Filter Topology
open WaterWave

namespace PaperLib.Analysis.RotationalWaterWaves

/-! ### `StripSlice` Unit Identities -/

/-- Complex conjugation fixes the constant slice `1 : StripSlice`. -/
public lemma conjSliceSLM_one : conjSliceSLM (1 : StripSlice) = 1 := by
  ext p
  simp only [conjSliceSLM_apply, conjSlice_apply, ContinuousMap.one_apply, star_one]

/-- The supremum norm of `1 : StripSlice` is at most `1`. -/
public lemma norm_one_stripSlice_le : ‖(1 : StripSlice)‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro p
  simp only [ContinuousMap.one_apply, norm_one, le_refl]

/-! ### Solitary-Wave State Space and Invariant Symmetry Ball -/

/-- Balanced Banach state space `(amp0, ampW, fluxP0, fluxPW, fluxX0, fluxXW)` for small-amplitude
solitary water waves, pairing KdV amplitudes in `W_4(ℂ)` with strip flux fields in
`W_3(StripSlice)`. -/
public abbrev SolitaryState := WeightedCoupledState ℂ StripSlice 4 3

/-- Reality, even/odd parity at `σ = 0`, and exponential weight consistency predicate on
`SolitaryState` at weights `3/4` (KdV amplitude) and `3/2` (strip fluxes). -/
public abbrev IsSolitarySymm (x : SolitaryState) : Prop :=
  x.IsSymm complexConjSLM norm_complexConjSLM conjSliceSLM norm_conjSliceSLM (3 / 4) (3 / 2)

/-- Closed invariant symmetry ball of radii `(Rb, Rv)` in `SolitaryState`. -/
public noncomputable abbrev solitaryBall (Rb Rv : ℝ) : Set SolitaryState :=
  WeightedCoupledState.symmBall complexConjSLM norm_complexConjSLM conjSliceSLM norm_conjSliceSLM
    (3 / 4) (3 / 2) Rb Rv

/-- The invariant symmetry ball `solitaryBall Rb Rv` is closed in `SolitaryState`. -/
public lemma isClosed_solitaryBall (Rb Rv : ℝ) : IsClosed (solitaryBall Rb Rv) :=
  WeightedCoupledState.isClosed_symmBall complexConjSLM norm_complexConjSLM conjSliceSLM
    norm_conjSliceSLM (3 / 4) (3 / 2) Rb Rv

/-- The origin belongs to `solitaryBall Rb Rv` whenever `0 ≤ Rb` and `0 ≤ Rv`. -/
public lemma zero_mem_solitaryBall {Rb Rv : ℝ} (hRb : 0 ≤ Rb) (hRv : 0 ≤ Rv) :
    (0 : SolitaryState) ∈ solitaryBall Rb Rv :=
  WeightedCoupledState.zero_mem_symmBall complexConjSLM norm_complexConjSLM conjSliceSLM
    norm_conjSliceSLM (3 / 4) (3 / 2) hRb hRv

/-- Strict positivity of the intermediate KdV exponential weight `3 / 4`. -/
public lemma zero_lt_three_fourths : (0 : ℝ) < 3 / 4 := by norm_num

/-- Strict ordering `3 / 4 < 3 / 2` between the KdV and strip exponential weights. -/
public lemma three_fourths_lt_three_halves : (3 / 4 : ℝ) < 3 / 2 := by norm_num

/-! ### Private Symmetry and Calculus Helpers -/

private lemma hasDerivAt_ofReal_exp_mul (c X : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ((Real.exp (c * t) : ℝ) : ℂ))
      ((c : ℂ) * ((Real.exp (c * X) : ℝ) : ℂ)) X := by
  have hr : HasDerivAt (fun t : ℝ ↦ Real.exp (c * t)) (c * Real.exp (c * X)) X := by
    simpa [mul_comm] using ((hasDerivAt_id X).const_mul c).exp
  refine hr.ofReal_comp.congr_deriv ?_
  simp only [Complex.ofReal_mul]

private lemma complexConjSLM_mul_eq (a b : ℂ) :
    complexConjSLM (a * b) = complexConjSLM a * complexConjSLM b := by
  simp only [complexConjSLM_apply, map_mul]

private lemma conj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
  simp only [map_div₀, map_one, map_ofNat]

private lemma conj_three_fourths : starRingEnd ℂ (3 / 4 : ℂ) = 3 / 4 := by
  simp only [map_div₀, map_ofNat]

private lemma conj_three_halves : starRingEnd ℂ (3 / 2 : ℂ) = 3 / 2 := by
  simp only [map_div₀, map_ofNat]

private lemma wfConjReflect_wfLiftScalar_strip {m : ℕ} {s : StripSlice}
    (hs : conjSliceSLM s = s) (f : WeightedFourier ℂ m) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (wfLiftScalar m s f) =
      wfLiftScalar m s (wfConjReflect complexConjSLM norm_complexConjSLM f) :=
  wfConjReflect_wfLiftScalar conjSliceSLM norm_conjSliceSLM hs f

private lemma wfConjReflect_wfWeightInterp_strip {m : ℕ} {σ₀ σ σ₁ : ℝ}
    (h₀ : σ₀ < σ) (h₁ : σ < σ₁) {f₀ f₁ : WeightedFourier StripSlice m}
    (hf₀ : wfConjReflect conjSliceSLM norm_conjSliceSLM f₀ = f₀)
    (hf₁ : wfConjReflect conjSliceSLM norm_conjSliceSLM f₁ = f₁) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (wfWeightInterp h₀ h₁ f₀ f₁) =
      wfWeightInterp h₀ h₁ f₀ f₁ :=
  wfConjReflect_wfWeightInterp h₀ h₁ conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul
    conjSliceSLM_one hf₀ hf₁

private lemma wfConjReflect_wfMulAff_strip {m : ℕ} {c : StripSlice}
    (hc : conjSliceSLM c = c) (q f : WeightedFourier StripSlice m) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (wfMulAff c q f) =
      wfMulAff c (wfConjReflect conjSliceSLM norm_conjSliceSLM q)
        (wfConjReflect conjSliceSLM norm_conjSliceSLM f) :=
  wfConjReflect_wfMulAff conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul hc q f

private lemma wfConjReflect_mulLeft_strip {m : ℕ} {a : StripSlice} (ha : conjSliceSLM a = a)
    (f : WeightedFourier StripSlice m) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM
        (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice a) f) =
      wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice a)
        (wfConjReflect conjSliceSLM norm_conjSliceSLM f) := by
  rw [wfConjReflect_wfMapCLM_mulLeft conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul, ha]

private lemma wfConjReflect_wfMul_strip {m : ℕ} (f g : WeightedFourier StripSlice m) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (wfMul f g) =
      wfMul (wfConjReflect conjSliceSLM norm_conjSliceSLM f)
        (wfConjReflect conjSliceSLM norm_conjSliceSLM g) :=
  wfConjReflect_wfMul conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul f g

private lemma wfConjReflect_intPhiCLM (S : StripBackground) {m : ℕ}
    (f : WeightedFourier StripSlice m) :
    wfConjReflect complexConjSLM norm_complexConjSLM (wfMapCLM S.intPhiCLM f) =
      wfMapCLM S.intPhiCLM (wfConjReflect conjSliceSLM norm_conjSliceSLM f) :=
  wfConjReflect_wfMapCLM S.intPhiCLM conjSliceSLM norm_conjSliceSLM
    complexConjSLM norm_complexConjSLM (fun v ↦ by
      rw [complexConjSLM_apply, conjSliceSLM_apply, S.intPhiCLM_conj]) f

private lemma wfConjReflect_intPhiDerivCLM (S : StripBackground) {m : ℕ}
    (f : WeightedFourier StripSlice m) :
    wfConjReflect complexConjSLM norm_complexConjSLM (wfMapCLM S.intPhiDerivCLM f) =
      wfMapCLM S.intPhiDerivCLM (wfConjReflect conjSliceSLM norm_conjSliceSLM f) :=
  wfConjReflect_wfMapCLM S.intPhiDerivCLM conjSliceSLM norm_conjSliceSLM
    complexConjSLM norm_complexConjSLM (fun v ↦ by
      rw [complexConjSLM_apply, conjSliceSLM_apply, S.intPhiDerivCLM_conj]) f

private lemma wfMulAff_neg_strip {m : ℕ} (c : StripSlice) (q f : WeightedFourier StripSlice m) :
    wfMulAff c q (-f) = -wfMulAff c q f := by
  change wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice c) (-f) + wfMul q (-f) =
    -(wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice c) f + wfMul q f)
  have hmul_neg : wfMul q (-f) = -wfMul q f := by
    have h1 : -f = (-1 : ℂ) • f := by simp only [neg_smul, one_smul]
    rw [h1, wfMul_smul_right]
    simp only [neg_smul, one_smul]
  rw [map_neg, hmul_neg, ← neg_add]

/-! ### Leading KdV Profile and Nonlinear Forcing Maps on `StripBackground` -/

/-- Vertical slice `a(p)⁻²` in `StripSlice`. -/
@[expose] public noncomputable def aInv2Slice (S : StripBackground) : StripSlice :=
  S.aInvSlice * S.aInvSlice

/-- Pointwise evaluation of `aInv2Slice S` at `p ∈ [0, 1]`. -/
@[simp] public lemma aInv2Slice_apply (S : StripBackground) (p : Icc (0 : ℝ) 1) :
    aInv2Slice S p = ((S.a p.1 : ℂ)⁻¹) * ((S.a p.1 : ℂ)⁻¹) := by
  unfold aInv2Slice
  simp only [ContinuousMap.mul_apply, S.aInvSlice_apply]

/-- Uniform supremum norm bound `‖aInv2Slice S‖ ≤ (S.m₀ ^ 2)⁻¹`. -/
public lemma norm_aInv2Slice_le (S : StripBackground) : ‖aInv2Slice S‖ ≤ (S.m₀ ^ 2)⁻¹ := by
  unfold aInv2Slice
  have h := (norm_mul_le S.aInvSlice S.aInvSlice).trans
    (mul_le_mul S.norm_aInvSlice_le S.norm_aInvSlice_le (norm_nonneg _)
      (inv_nonneg.mpr S.hm₀.le))
  simpa only [sq, mul_inv] using h

/-- Complex conjugation fixes `aInv2Slice S`. -/
public lemma conjSliceSLM_aInv2Slice (S : StripBackground) :
    conjSliceSLM (aInv2Slice S) = aInv2Slice S := by
  unfold aInv2Slice
  rw [conjSliceSLM_mul, S.conjSliceSLM_aInvSlice]

/-- Leading KdV amplitude `A₀(X) = (M₁ / K₁) sech²(X/2)` in `W_3(ℂ)` at `σ = 0`. -/
@[expose] public noncomputable def A0W0 (S : StripBackground) : WeightedFourier ℂ 3 :=
  ((S.M1Val / S.K1Val : ℝ) : ℂ) • kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3

/-- Shifted leading KdV amplitude `e^{(3/4) X} A₀(X)` in `W_3(ℂ)`. -/
@[expose] public noncomputable def A0W34 (S : StripBackground) : WeightedFourier ℂ 3 :=
  ((S.M1Val / S.K1Val : ℝ) : ℂ) • kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3

/-- Leading KdV derivative `A₀'(X)` in `W_3(ℂ)` at `σ = 0`. -/
@[expose] public noncomputable def A0DerivW0 (S : StripBackground) : WeightedFourier ℂ 3 :=
  ((S.M1Val / S.K1Val : ℝ) : ℂ) •
    wfMulFreq 3 (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4)

/-- Shifted leading KdV derivative `e^{(3/4) X} A₀'(X)` in `W_3(ℂ)`. -/
@[expose] public noncomputable def A0DerivW34 (S : StripBackground) : WeightedFourier ℂ 3 :=
  ((S.M1Val / S.K1Val : ℝ) : ℂ) •
    (wfMulFreq 3 (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4) -
      (3 / 4 : ℂ) • kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3)

/-- Physical-space evaluation of `A0W0 S`. -/
public lemma wfInv_A0W0 (S : StripBackground) (X : ℝ) :
    wfInv (A0W0 S) X = (((S.M1Val / S.K1Val) * kdvSechSq X : ℝ) : ℂ) := by
  unfold A0W0
  rw [wfInv_smul, wfInv_kdvSechSqW, smul_eq_mul]
  simp only [zero_mul, Real.exp_zero, one_mul, Complex.ofReal_mul]

/-- Weight consistency `wfInv (A0W34 S) X = e^{(3/4) X} wfInv (A0W0 S) X`. -/
public lemma wfInv_A0W34 (S : StripBackground) (X : ℝ) :
    wfInv (A0W34 S) X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv (A0W0 S) X := by
  unfold A0W34
  rw [wfInv_smul, wfInv_kdvSechSqW, wfInv_A0W0 S, smul_eq_mul]
  push_cast
  ring

/-- Physical-space evaluation of `A0DerivW0 S`. -/
public lemma wfInv_A0DerivW0 (S : StripBackground) (X : ℝ) :
    wfInv (A0DerivW0 S) X =
      (-((S.M1Val / S.K1Val) * (kdvSechSq X * kdvTanh X) : ℝ) : ℂ) := by
  unfold A0DerivW0
  rw [wfInv_smul, smul_eq_mul]
  have hd1 := hasDerivAt_wfInv (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4) X
  have hd2 : HasDerivAt (fun t ↦ (kdvSechSq t : ℂ))
      ((-(kdvSechSq X * kdvTanh X) : ℝ) : ℂ) X := (hasDerivAt_kdvSechSq X).ofReal_comp
  have hfun : wfInv (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4) =
      fun t ↦ (kdvSechSq t : ℂ) := funext fun t ↦ by
    rw [wfInv_kdvSechSqW]
    simp only [zero_mul, Real.exp_zero, one_mul]
  rw [hfun] at hd1
  rw [hd1.unique hd2]
  push_cast
  ring

/-- Weight consistency `wfInv (A0DerivW34 S) X = e^{(3/4) X} wfInv (A0DerivW0 S) X`. -/
public lemma wfInv_A0DerivW34 (S : StripBackground) (X : ℝ) :
    wfInv (A0DerivW34 S) X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv (A0DerivW0 S) X := by
  unfold A0DerivW34
  rw [wfInv_smul, wfInv_sub, wfInv_smul, wfInv_kdvSechSqW, wfInv_A0DerivW0 S, smul_eq_mul,
    smul_eq_mul]
  have hd1 := hasDerivAt_wfInv (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4) X
  have hfun : wfInv (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4) =
      fun t ↦ ((Real.exp ((3 / 4) * t) * kdvSechSq t : ℝ) : ℂ) := funext fun t ↦ by
    rw [wfInv_kdvSechSqW, Complex.ofReal_mul]
  have hexp : HasDerivAt (fun t ↦ Real.exp ((3 / 4) * t)) ((3 / 4) * Real.exp ((3 / 4) * X)) X := by
    simpa [mul_comm] using ((hasDerivAt_id X).const_mul (3 / 4 : ℝ)).exp
  have hd2 : HasDerivAt (fun t ↦ ((Real.exp ((3 / 4) * t) * kdvSechSq t : ℝ) : ℂ))
      ((((3 / 4) * Real.exp ((3 / 4) * X) * kdvSechSq X +
        Real.exp ((3 / 4) * X) * (-(kdvSechSq X * kdvTanh X)) : ℝ) : ℂ)) X :=
    (hexp.mul (hasDerivAt_kdvSechSq X)).ofReal_comp
  rw [hfun] at hd1
  rw [hd1.unique hd2]
  push_cast
  ring

/-- Evenness of `A0W0 S`. -/
public lemma wfReflect_A0W0 (S : StripBackground) : wfReflect (A0W0 S) = A0W0 S := by
  unfold A0W0
  rw [map_smul, wfReflect_kdvSechSqW_zero]

/-- Oddness of `A0DerivW0 S`. -/
public lemma wfReflect_A0DerivW0 (S : StripBackground) :
    wfReflect (A0DerivW0 S) = -A0DerivW0 S := by
  unfold A0DerivW0
  rw [map_smul, wfReflect_wfMulFreq, wfReflect_kdvSechSqW_zero, smul_neg]

/-- Hermitian reality of `A0W0 S`. -/
public lemma wfConjReflect_A0W0 (S : StripBackground) :
    wfConjReflect complexConjSLM norm_complexConjSLM (A0W0 S) = A0W0 S := by
  unfold A0W0
  rw [wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_kdvSechSqW]

/-- Hermitian reality of `A0W34 S`. -/
public lemma wfConjReflect_A0W34 (S : StripBackground) :
    wfConjReflect complexConjSLM norm_complexConjSLM (A0W34 S) = A0W34 S := by
  unfold A0W34
  rw [wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_kdvSechSqW]

/-- Hermitian reality of `A0DerivW0 S`. -/
public lemma wfConjReflect_A0DerivW0 (S : StripBackground) :
    wfConjReflect complexConjSLM norm_complexConjSLM (A0DerivW0 S) = A0DerivW0 S := by
  unfold A0DerivW0
  rw [wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_wfMulFreq, wfConjReflect_kdvSechSqW]

/-- Hermitian reality of `A0DerivW34 S`. -/
public lemma wfConjReflect_A0DerivW34 (S : StripBackground) :
    wfConjReflect complexConjSLM norm_complexConjSLM (A0DerivW34 S) = A0DerivW34 S := by
  unfold A0DerivW34
  rw [wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_sub, wfConjReflect_wfMulFreq,
    wfConjReflect_smul, conj_three_fourths, wfConjReflect_kdvSechSqW, wfConjReflect_kdvSechSqW]

/-- Total KdV amplitude `A = A₀ + λ b` at `σ = 0` in `W_3(ℂ)`. -/
@[expose] public noncomputable def amp0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.amp0

/-- Shifted total KdV amplitude `e^{(3/4) X} A` in `W_3(ℂ)`. -/
@[expose] public noncomputable def amp34 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  A0W34 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW

/-- Total KdV amplitude derivative `A' = A₀' + λ b'` at `σ = 0` in `W_3(ℂ)`. -/
@[expose] public noncomputable def ampDeriv0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  A0DerivW0 S + (S.lam : ℂ) • wfMulFreq 3 x.amp0

/-- Shifted total KdV amplitude derivative `e^{(3/4) X} A'` in `W_3(ℂ)`. -/
@[expose] public noncomputable def ampDeriv34 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  A0DerivW34 S +
    (S.lam : ℂ) • (wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW)

/-- Vertical derivative `U_p = A φ' + λ² V_p` at `σ = 0` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def up0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  wfLiftScalar 3 S.phiDerivSlice (amp0 S x) + ((S.lam ^ 2 : ℝ) : ℂ) • x.fluxP0

/-- Shifted vertical derivative `e^{(3/4) X} U_p` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def up34 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  wfLiftScalar 3 S.phiDerivSlice (amp34 S x) +
    ((S.lam ^ 2 : ℝ) : ℂ) •
      wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxP0 x.fluxPW

/-- Horizontal derivative `U_X = A' φ + λ (λ V_X)` at `σ = 0` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def uX0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  wfLiftScalar 3 S.phiSlice (ampDeriv0 S x) + (S.lam : ℂ) • x.fluxX0

/-- Shifted horizontal derivative `e^{(3/4) X} U_X` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def uX34 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  wfLiftScalar 3 S.phiSlice (ampDeriv34 S x) +
    (S.lam : ℂ) •
      wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxX0 x.fluxXW

/-- Neumann-series perturbation `(a + λ² U_p)⁻¹ - a⁻¹` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def denomPert (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S x)

/-- Division by `a + λ² U_p` on `W_3(StripSlice)`. -/
@[expose] public noncomputable def divDenom (S : StripBackground) (x : SolitaryState)
    (f : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  wfMulAff S.aInvSlice (denomPert S x) f

/-- Division by `(a + λ² U_p)²` on `W_3(StripSlice)`. -/
@[expose] public noncomputable def divDenomSq (S : StripBackground) (x : SolitaryState)
    (f : WeightedFourier StripSlice 3) : WeightedFourier StripSlice 3 :=
  divDenom S x (divDenom S x f)

/-- Bernoulli nonlinearity `Ñ` at `σ = 0` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def nlNtilde0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  let u2 := wfMul (up0 S x) (up0 S x)
  let u3 := wfMul (up0 S x) u2
  let ux2 := wfMul (uX0 S x) (uX0 S x)
  (1 / 2 : ℂ) • divDenomSq S x
    ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) u2 +
      ((2 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) u3 +
      ((S.lam ^ 2 : ℝ) : ℂ) • ux2)

/-- Shifted Bernoulli nonlinearity `e^{(3/2) X} Ñ` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def nlNtilde32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  let u2 := wfMul (up34 S x) (up34 S x)
  let u3 := wfMul (up0 S x) u2
  let ux2 := wfMul (uX34 S x) (uX34 S x)
  (1 / 2 : ℂ) • divDenomSq S x
    ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S)) u2 +
      ((2 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) u3 +
      ((S.lam ^ 2 : ℝ) : ℂ) • ux2)

/-- First strip forcing `n₁ = -Ñ` at `σ = 0`. -/
@[expose] public noncomputable def nlNOne0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  -nlNtilde0 S x

/-- Shifted first strip forcing `e^{(3/2) X} n₁ = -e^{(3/2) X} Ñ`. -/
@[expose] public noncomputable def nlNOne32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  -nlNtilde32 S x

/-- Flux nonlinearity `M̃ = U_p U_X / (a (a + λ² U_p))` at `σ = 0` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def nlMtilde0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
    (wfMul (up0 S x) (uX0 S x)))

/-- Shifted flux nonlinearity `e^{(3/2) X} M̃` in `W_3(StripSlice)`. -/
@[expose] public noncomputable def nlMtilde32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
    (wfMul (up34 S x) (uX34 S x)))

/-- Second strip forcing `m₂ = -λ M̃` at `σ = 0`. -/
@[expose] public noncomputable def nlMTwo0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  -(S.lam : ℂ) • nlMtilde0 S x

/-- Shifted second strip forcing `e^{(3/2) X} m₂ = -λ e^{(3/2) X} M̃`. -/
@[expose] public noncomputable def nlMTwo32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  -(S.lam : ℂ) • nlMtilde32 S x

/-- Factored remainder `Ñ_rem = λ⁻² (Ñ - (3 / (2 a⁴)) U_p²)` at `σ = 0`. -/
@[expose] public noncomputable def nlNrem0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  let u2 := wfMul (up0 S x) (up0 S x)
  let u3 := wfMul (up0 S x) u2
  let u4 := wfMul u2 u2
  let ux2 := wfMul (uX0 S x) (uX0 S x)
  (1 / 2 : ℂ) • divDenomSq S x
    (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) u3 -
      ((3 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice) u4 +
      ux2)

/-- Shifted factored remainder `e^{(3/2) X} Ñ_rem`. -/
@[expose] public noncomputable def nlNrem32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier StripSlice 3 :=
  let u2 := wfMul (up0 S x) (up0 S x)
  let u2s := wfMul (up34 S x) (up34 S x)
  let u3s := wfMul (up0 S x) u2s
  let u4s := wfMul u2 u2s
  let ux2s := wfMul (uX34 S x) (uX34 S x)
  (1 / 2 : ℂ) • divDenomSq S x
    (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice) u3s -
      ((3 * S.lam ^ 2 : ℝ) : ℂ) •
        wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice) u4s +
      ux2s)

/-- Quadratic cross-term `∫₀¹ (φ' / a⁴) (2 A φ' V_p + λ² V_p²) dp` at `σ = 0`. -/
@[expose] public noncomputable def nlQuadRem0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  wfMapCLM S.intPhiDerivCLM
    (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
      ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) x.fluxP0 +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul x.fluxP0 x.fluxP0))

/-- Shifted quadratic cross-term `e^{(3/2) X} ∫₀¹ (φ' / a⁴) (2 A φ' V_p + λ² V_p²) dp`. -/
@[expose] public noncomputable def nlQuadRem32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 3 :=
  wfMapCLM S.intPhiDerivCLM
    (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
      ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) x.fluxPW +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul x.fluxP0 x.fluxPW))

/-- Rescaled KdV residual `R_scaled = λ⁻² R_KdV` at `σ = 0` in `W_2(ℂ)`. -/
@[expose] public noncomputable def nlRKdVScaled0 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 2 :=
  let b2 := wfEmbed (by omega : 2 ≤ 4) x.amp0;
  -((3 / 2 * S.K1Val : ℝ) : ℂ) • wfMul b2 b2 -
    wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x)) -
    (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x) +
    wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))

/-- Shifted rescaled KdV residual `e^{(3/2) X} R_scaled` in `W_2(ℂ)`. -/
@[expose] public noncomputable def nlRKdVScaled32 (S : StripBackground) (x : SolitaryState) :
    WeightedFourier ℂ 2 :=
  let b2s := wfEmbed (by omega : 2 ≤ 4) x.ampW;
  let gMs := wfMapCLM S.intPhiCLM (nlMtilde32 S x);
  -((3 / 2 * S.K1Val : ℝ) : ℂ) • wfMul b2s b2s -
    wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x)) -
    (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x) +
    (wfMulFreq 2 gMs - (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) gMs)

/-! ### Weight Consistency of `amp`, `up`, `uX`, and All Nonlinearities -/

/-- Exponential weight consistency for `amp0`/`amp34` at `σ = 3/4`. -/
public lemma amp_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (amp34 S x) X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv (amp0 S x) X := by
  unfold amp34 amp0
  have hwa : wfInv x.ampW X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv x.amp0 X := by
    simpa only [smul_eq_mul] using hx.weight_amp X
  rw [wfInv_add, wfInv_add, wfInv_smul, wfInv_smul, wfInv_embed, wfInv_embed,
    wfInv_A0W34 S, hwa, smul_eq_mul, smul_eq_mul]
  ring

/-- Exponential weight consistency for `ampDeriv0`/`ampDeriv34` at `σ = 3/4`. -/
public lemma ampDeriv_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (ampDeriv34 S x) X =
      ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv (ampDeriv0 S x) X := by
  unfold ampDeriv34 ampDeriv0
  rw [wfInv_add, wfInv_add, wfInv_smul, wfInv_smul, wfInv_sub, wfInv_smul, wfInv_embed,
    wfInv_A0DerivW34 S, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hwa : ∀ t : ℝ, wfInv x.ampW t =
      ((Real.exp ((3 / 4) * t) : ℝ) : ℂ) * wfInv x.amp0 t := fun t ↦ by
    simpa only [smul_eq_mul] using hx.weight_amp t
  have hd34 := hasDerivAt_wfInv x.ampW X
  have hd0 := hasDerivAt_wfInv x.amp0 X
  have hexp : HasDerivAt (fun t : ℝ ↦ ((Real.exp ((3 / 4) * t) : ℝ) : ℂ))
      ((3 / 4 : ℂ) * ((Real.exp ((3 / 4) * X) : ℝ) : ℂ)) X := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      hasDerivAt_ofReal_exp_mul (3 / 4) X
  have hprod := hexp.mul hd0
  have hfun : wfInv x.ampW = fun t ↦ ((Real.exp ((3 / 4) * t) : ℝ) : ℂ) * wfInv x.amp0 t :=
    funext hwa
  rw [hfun] at hd34
  rw [hd34.unique hprod, hwa X]
  ring

/-- Exponential weight consistency for `up0`/`up34` at `σ = 3/4`. -/
public lemma up_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (up34 S x) X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) • wfInv (up0 S x) X := by
  have hInterp : wfInv (wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
      x.fluxP0 x.fluxPW) X =
      ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) • wfInv x.fluxP0 X := by
    rw [wfInv_wfWeightInterp]
    · simp only [sub_zero]
    · intro t
      simpa only [sub_zero] using hx.weight_fluxP t
  unfold up34 up0
  rw [wfInv_add, wfInv_add, wfInv_wfLiftScalar, wfInv_wfLiftScalar, wfInv_smul, wfInv_smul,
    amp_weight_consistent S hx X, hInterp]
  ext p
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Exponential weight consistency for `uX0`/`uX34` at `σ = 3/4`. -/
public lemma uX_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (uX34 S x) X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) • wfInv (uX0 S x) X := by
  have hInterp : wfInv (wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves
      x.fluxX0 x.fluxXW) X =
      ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) • wfInv x.fluxX0 X := by
    rw [wfInv_wfWeightInterp]
    · simp only [sub_zero]
    · intro t
      simpa only [sub_zero] using hx.weight_fluxX t
  unfold uX34 uX0
  rw [wfInv_add, wfInv_add, wfInv_wfLiftScalar, wfInv_wfLiftScalar, wfInv_smul, wfInv_smul,
    ampDeriv_weight_consistent S hx X, hInterp]
  ext p
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

private lemma exp34_sq (X : ℝ) :
    ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

private lemma divDenom_smul (S : StripBackground) (x : SolitaryState) (c : ℂ)
    (f g : WeightedFourier StripSlice 3) (X : ℝ)
    (h : wfInv f X = c • wfInv g X) :
    wfInv (divDenom S x f) X = c • wfInv (divDenom S x g) X := by
  unfold divDenom
  rw [wfInv_wfMulAff, wfInv_wfMulAff, h, mul_smul_comm]

private lemma divDenomSq_smul (S : StripBackground) (x : SolitaryState) (c : ℂ)
    (f g : WeightedFourier StripSlice 3) (X : ℝ)
    (h : wfInv f X = c • wfInv g X) :
    wfInv (divDenomSq S x f) X = c • wfInv (divDenomSq S x g) X :=
  divDenom_smul S x c _ _ X (divDenom_smul S x c f g X h)

/-- Exponential weight consistency for `nlNtilde0`/`nlNtilde32` at `σ = 3/2`. -/
public lemma nlNtilde_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlNtilde32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (nlNtilde0 S x) X := by
  unfold nlNtilde32 nlNtilde0
  rw [wfInv_smul, wfInv_smul, smul_comm]
  congr 1
  refine divDenomSq_smul S x _ _ _ X ?_
  rw [wfInv_add, wfInv_add, wfInv_add, wfInv_add, wfInv_smul, wfInv_smul, wfInv_smul, wfInv_smul,
    wfInv_smul, wfInv_smul, wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM]
  simp only [wfInv_wfMul, up_weight_consistent S hx X, uX_weight_consistent S hx X,
    smul_mul_assoc, mul_smul_comm, smul_smul, exp34_sq, map_smul]
  ext p
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Exponential weight consistency for `nlNOne0`/`nlNOne32` at `σ = 3/2`. -/
public lemma nlN1_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlNOne32 S x) X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (nlNOne0 S x) X := by
  unfold nlNOne32 nlNOne0
  rw [wfInv_neg, wfInv_neg, nlNtilde_weight_consistent S hx X, smul_neg]

/-- Exponential weight consistency for `nlMtilde0`/`nlMtilde32` at `σ = 3/2`. -/
public lemma nlMtilde_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlMtilde32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (nlMtilde0 S x) X := by
  unfold nlMtilde32 nlMtilde0
  refine divDenom_smul S x _ _ _ X ?_
  rw [wfInv_mapCLM, wfInv_mapCLM, wfInv_wfMul, wfInv_wfMul,
    up_weight_consistent S hx X, uX_weight_consistent S hx X,
    smul_mul_assoc, mul_smul_comm, smul_smul, exp34_sq, map_smul]

/-- Exponential weight consistency for `nlMTwo0`/`nlMTwo32` at `σ = 3/2`. -/
public lemma nlM2_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlMTwo32 S x) X = ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (nlMTwo0 S x) X := by
  unfold nlMTwo32 nlMTwo0
  rw [wfInv_smul, wfInv_smul, nlMtilde_weight_consistent S hx X, smul_comm]

/-- Exponential weight consistency for `nlNrem0`/`nlNrem32` at `σ = 3/2`. -/
public lemma nlNrem_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlNrem32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv (nlNrem0 S x) X := by
  unfold nlNrem32 nlNrem0
  rw [wfInv_smul, wfInv_smul, smul_comm]
  congr 1
  refine divDenomSq_smul S x _ _ _ X ?_
  rw [wfInv_add, wfInv_add, wfInv_sub, wfInv_sub, wfInv_smul, wfInv_smul, wfInv_smul, wfInv_smul,
    wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM]
  simp only [wfInv_wfMul, up_weight_consistent S hx X, uX_weight_consistent S hx X,
    smul_mul_assoc, mul_smul_comm, smul_smul, exp34_sq, map_smul]
  ext p
  simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  ring

/-- Exponential weight consistency for `nlQuadRem0`/`nlQuadRem32` at `σ = 3/2`. -/
public lemma nlQuadRem_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlQuadRem32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) * wfInv (nlQuadRem0 S x) X := by
  unfold nlQuadRem32 nlQuadRem0
  rw [wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM, wfInv_mapCLM, wfInv_add, wfInv_add,
    wfInv_smul, wfInv_smul, wfInv_smul, wfInv_smul, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul,
    wfInv_wfMul, hx.weight_fluxP X]
  have hinner :
      (2 : ℂ) • (wfInv (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) X *
          (((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv x.fluxP0 X)) +
        ((S.lam ^ 2 : ℝ) : ℂ) • (wfInv x.fluxP0 X *
          (((Real.exp ((3 / 2) * X) : ℝ) : ℂ) • wfInv x.fluxP0 X)) =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) •
        ((2 : ℂ) • (wfInv (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) X * wfInv x.fluxP0 X) +
          ((S.lam ^ 2 : ℝ) : ℂ) • (wfInv x.fluxP0 X * wfInv x.fluxP0 X)) := by
    ext p
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      smul_eq_mul]
    ring
  rw [hinner, map_smul, map_smul, smul_eq_mul]

/-- Exponential weight consistency for `nlRKdVScaled0`/`nlRKdVScaled32` at `σ = 3/2`. -/
public lemma nlRKdVScaled_weight_consistent (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) (X : ℝ) :
    wfInv (nlRKdVScaled32 S x) X =
      ((Real.exp ((3 / 2) * X) : ℝ) : ℂ) * wfInv (nlRKdVScaled0 S x) X := by
  have hwa : wfInv x.ampW X = ((Real.exp ((3 / 4) * X) : ℝ) : ℂ) * wfInv x.amp0 X := by
    simpa only [smul_eq_mul] using hx.weight_amp X
  unfold nlRKdVScaled32 nlRKdVScaled0
  simp only [wfInv_add, wfInv_sub, wfInv_smul, wfInv_wfMul, wfInv_embed, wfInv_mapCLM,
    hwa, nlNrem_weight_consistent S hx X, nlQuadRem_weight_consistent S hx X,
    map_smul, smul_eq_mul]
  have hd32 := hasDerivAt_wfInv (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) X
  have hd0 := hasDerivAt_wfInv (wfMapCLM S.intPhiCLM (nlMtilde0 S x)) X
  have hconsM : ∀ t, wfInv (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) t =
      ((Real.exp ((3 / 2) * t) : ℝ) : ℂ) * wfInv (wfMapCLM S.intPhiCLM (nlMtilde0 S x)) t :=
    fun t ↦ by
      rw [wfInv_mapCLM, wfInv_mapCLM, nlMtilde_weight_consistent S hx t, map_smul, smul_eq_mul]
  have hexp : HasDerivAt (fun t : ℝ ↦ ((Real.exp ((3 / 2) * t) : ℝ) : ℂ))
      ((3 / 2 : ℂ) * ((Real.exp ((3 / 2) * X) : ℝ) : ℂ)) X := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using
      hasDerivAt_ofReal_exp_mul (3 / 2) X
  have hprod := hexp.mul hd0
  have hfun : wfInv (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) =
      fun t ↦ ((Real.exp ((3 / 2) * t) : ℝ) : ℂ) *
        wfInv (wfMapCLM S.intPhiCLM (nlMtilde0 S x)) t := funext hconsM
  rw [hfun] at hd32
  rw [hd32.unique hprod, wfInv_mapCLM, nlMtilde_weight_consistent S hx X, map_smul, smul_eq_mul]
  have he2 := exp34_sq X
  linear_combination
    -(((3 / 2 * S.K1Val : ℝ) : ℂ) * wfInv x.amp0 X * wfInv x.amp0 X) * he2

/-! ### Even/Odd Parity at `σ = 0` and Hermitian Reality -/

/-- Evenness of `amp0 S x` under `wfReflect`. -/
public lemma wfReflect_amp0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfReflect (amp0 S x) = amp0 S x := by
  unfold amp0
  rw [map_add, wfReflect_A0W0 S, map_smul, wfReflect_wfEmbed, hx.even_amp0]

/-- Evenness of `up0 S x` under `wfReflect`. -/
public lemma wfReflect_up0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfReflect (up0 S x) = up0 S x := by
  unfold up0
  rw [map_add, wfReflect_wfLiftScalar, wfReflect_amp0 S hx, map_smul, hx.even_fluxP0]

/-- Oddness of `uX0 S x` under `wfReflect`. -/
public lemma wfReflect_uX0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfReflect (uX0 S x) = -uX0 S x := by
  unfold uX0 ampDeriv0
  rw [map_add, wfReflect_wfLiftScalar, map_add, wfReflect_A0DerivW0 S, map_smul,
    wfReflect_wfMulFreq, hx.even_amp0, smul_neg, ← neg_add, map_neg, map_smul,
    hx.odd_fluxX0, smul_neg, ← neg_add]

/-- Evenness of `denomPert S x` under `wfReflect`. -/
public lemma wfReflect_denomPert (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfReflect (denomPert S x) = denomPert S x := by
  unfold denomPert
  rw [wfReflect_wfNeumannInv hsmall, map_smul, wfReflect_up0 S hx]

/-- Evenness of `nlNOne0 S x` under `wfReflect`. -/
public lemma wfReflect_nlNOne0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfReflect (nlNOne0 S x) = nlNOne0 S x := by
  unfold nlNOne0 nlNtilde0 divDenomSq divDenom
  rw [map_neg, map_smul, wfReflect_wfMulAff, wfReflect_wfMulAff, wfReflect_denomPert S hx hsmall]
  rw [map_add, map_add, map_smul, map_smul, map_smul, wfReflect_wfMapCLM, wfReflect_wfMapCLM,
    wfReflect_wfMul, wfReflect_wfMul, wfReflect_wfMul, wfReflect_wfMul,
    wfReflect_up0 S hx, wfReflect_uX0 S hx]
  have hneg : wfMul (-uX0 S x) (-uX0 S x) = wfMul (uX0 S x) (uX0 S x) := by
    have h1 : -uX0 S x = (-1 : ℂ) • uX0 S x := by simp only [neg_smul, one_smul]
    rw [h1, wfMul_smul_left, wfMul_smul_right, smul_smul]
    simp only [mul_neg, mul_one, neg_neg, one_smul]
  rw [hneg]

/-- Oddness of `nlMTwo0 S x` under `wfReflect`. -/
public lemma wfReflect_nlMTwo0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfReflect (nlMTwo0 S x) = -nlMTwo0 S x := by
  unfold nlMTwo0 nlMtilde0 divDenom
  rw [map_smul, wfReflect_wfMulAff, wfReflect_denomPert S hx hsmall, wfReflect_wfMapCLM,
    wfReflect_wfMul, wfReflect_up0 S hx, wfReflect_uX0 S hx]
  have hneg : wfMul (up0 S x) (-uX0 S x) = -wfMul (up0 S x) (uX0 S x) := by
    have h1 : -uX0 S x = (-1 : ℂ) • uX0 S x := by simp only [neg_smul, one_smul]
    rw [h1, wfMul_smul_right]
    simp only [neg_smul, one_smul]
  rw [hneg, map_neg, wfMulAff_neg_strip, smul_neg]

/-- Evenness of `nlRKdVScaled0 S x` under `wfReflect`. -/
public lemma wfReflect_nlRKdVScaled0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfReflect (nlRKdVScaled0 S x) = nlRKdVScaled0 S x := by
  have hneg_uX : wfMul (-uX0 S x) (-uX0 S x) = wfMul (uX0 S x) (uX0 S x) := by
    have h1 : -uX0 S x = (-1 : ℂ) • uX0 S x := by simp only [neg_smul, one_smul]
    rw [h1, wfMul_smul_left, wfMul_smul_right, smul_smul]
    simp only [mul_neg, mul_one, neg_neg, one_smul]
  have hNrem : wfReflect (nlNrem0 S x) = nlNrem0 S x := by
    unfold nlNrem0 divDenomSq divDenom
    rw [map_smul, wfReflect_wfMulAff, wfReflect_wfMulAff, wfReflect_denomPert S hx hsmall,
      map_add, map_sub, map_smul, map_smul, wfReflect_wfMapCLM, wfReflect_wfMapCLM,
      wfReflect_wfMul, wfReflect_wfMul, wfReflect_wfMul, wfReflect_wfMul, wfReflect_wfMul,
      wfReflect_up0 S hx, wfReflect_uX0 S hx, hneg_uX]
  have hQuad : wfReflect (nlQuadRem0 S x) = nlQuadRem0 S x := by
    unfold nlQuadRem0
    rw [wfReflect_wfMapCLM, wfReflect_wfMapCLM, map_add, map_smul, map_smul, wfReflect_wfMul,
      wfReflect_wfMul, wfReflect_wfLiftScalar, wfReflect_amp0 S hx, hx.even_fluxP0]
  have hMtilde : wfReflect (nlMtilde0 S x) = -nlMtilde0 S x := by
    have h := wfReflect_nlMTwo0 S hx hsmall
    unfold nlMTwo0 at h
    rw [map_smul, ← smul_neg] at h
    have hne : -(S.lam : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr S.hlam_pos.ne')
    exact smul_right_injective _ hne h
  unfold nlRKdVScaled0
  rw [map_add, map_sub, map_sub, map_smul, map_smul, wfReflect_wfMul, wfReflect_wfEmbed,
    hx.even_amp0, wfReflect_wfEmbed, wfReflect_wfMapCLM, hNrem, wfReflect_wfEmbed, hQuad,
    wfReflect_wfMulFreq, wfReflect_wfMapCLM, hMtilde, map_neg, map_neg, neg_neg]

/-- Hermitian reality of `amp0 S x`. -/
public lemma wfConjReflect_amp0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfConjReflect complexConjSLM norm_complexConjSLM (amp0 S x) = amp0 S x := by
  unfold amp0
  rw [wfConjReflect_add, wfConjReflect_A0W0 S, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_wfEmbed, hx.conj_amp0]

/-- Hermitian reality of `amp34 S x`. -/
public lemma wfConjReflect_amp34 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) :
    wfConjReflect complexConjSLM norm_complexConjSLM (amp34 S x) = amp34 S x := by
  unfold amp34
  rw [wfConjReflect_add, wfConjReflect_A0W34 S, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_wfEmbed, hx.conj_ampW]

/-- Hermitian reality of `ampDeriv0 S x`. -/
public lemma wfConjReflect_ampDeriv0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) :
    wfConjReflect complexConjSLM norm_complexConjSLM (ampDeriv0 S x) = ampDeriv0 S x := by
  unfold ampDeriv0
  rw [wfConjReflect_add, wfConjReflect_A0DerivW0 S, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_wfMulFreq, hx.conj_amp0]

/-- Hermitian reality of `ampDeriv34 S x`. -/
public lemma wfConjReflect_ampDeriv34 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x) :
    wfConjReflect complexConjSLM norm_complexConjSLM (ampDeriv34 S x) = ampDeriv34 S x := by
  unfold ampDeriv34
  rw [wfConjReflect_add, wfConjReflect_A0DerivW34 S, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_sub, wfConjReflect_wfMulFreq, wfConjReflect_smul, conj_three_fourths,
    wfConjReflect_wfEmbed, hx.conj_ampW]

/-- Hermitian reality of `up0 S x`. -/
public lemma wfConjReflect_up0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (up0 S x) = up0 S x := by
  unfold up0
  rw [wfConjReflect_add, wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiDerivSlice,
    wfConjReflect_amp0 S hx, wfConjReflect_smul, Complex.conj_ofReal, hx.conj_fluxP0]

/-- Hermitian reality of `up34 S x`. -/
public lemma wfConjReflect_up34 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (up34 S x) = up34 S x := by
  unfold up34
  rw [wfConjReflect_add, wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiDerivSlice,
    wfConjReflect_amp34 S hx, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_wfWeightInterp_strip zero_lt_three_fourths three_fourths_lt_three_halves
      hx.conj_fluxP0 hx.conj_fluxPW]

/-- Hermitian reality of `uX0 S x`. -/
public lemma wfConjReflect_uX0 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (uX0 S x) = uX0 S x := by
  unfold uX0
  rw [wfConjReflect_add, wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiSlice,
    wfConjReflect_ampDeriv0 S hx, wfConjReflect_smul, Complex.conj_ofReal, hx.conj_fluxX0]

/-- Hermitian reality of `uX34 S x`. -/
public lemma wfConjReflect_uX34 (S : StripBackground) {x : SolitaryState} (hx : IsSolitarySymm x) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (uX34 S x) = uX34 S x := by
  unfold uX34
  rw [wfConjReflect_add, wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiSlice,
    wfConjReflect_ampDeriv34 S hx, wfConjReflect_smul, Complex.conj_ofReal,
    wfConjReflect_wfWeightInterp_strip zero_lt_three_fourths three_fourths_lt_three_halves
      hx.conj_fluxX0 hx.conj_fluxXW]

/-- Hermitian reality of `denomPert S x`. -/
public lemma wfConjReflect_denomPert (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (denomPert S x) = denomPert S x := by
  unfold denomPert
  rw [wfConjReflect_wfNeumannInv conjSliceSLM norm_conjSliceSLM conjSliceSLM_mul hsmall,
    S.conjSliceSLM_aInvSlice, wfConjReflect_smul, Complex.conj_ofReal, wfConjReflect_up0 S hx]

private lemma wfConjReflect_divDenom (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    {f : WeightedFourier StripSlice 3}
    (hf : wfConjReflect conjSliceSLM norm_conjSliceSLM f = f) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (divDenom S x f) = divDenom S x f := by
  unfold divDenom
  rw [wfConjReflect_wfMulAff_strip S.conjSliceSLM_aInvSlice,
    wfConjReflect_denomPert S hx hsmall, hf]

private lemma wfConjReflect_divDenomSq (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    {f : WeightedFourier StripSlice 3}
    (hf : wfConjReflect conjSliceSLM norm_conjSliceSLM f = f) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (divDenomSq S x f) = divDenomSq S x f :=
  wfConjReflect_divDenom S hx hsmall (wfConjReflect_divDenom S hx hsmall hf)

/-- Hermitian reality of `nlNOne0 S x`. -/
public lemma wfConjReflect_nlNOne0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlNOne0 S x) = nlNOne0 S x := by
  unfold nlNOne0 nlNtilde0
  rw [wfConjReflect_neg, wfConjReflect_smul, conj_half]
  congr 2
  refine wfConjReflect_divDenomSq S hx hsmall ?_
  rw [wfConjReflect_add, wfConjReflect_add, wfConjReflect_smul, wfConjReflect_smul,
    wfConjReflect_smul, map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal,
    wfConjReflect_mulLeft_strip (conjSliceSLM_aInv2Slice S),
    wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv3Slice,
    wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_up0 S hx, wfConjReflect_uX0 S hx]

/-- Hermitian reality of `nlNOne32 S x`. -/
public lemma wfConjReflect_nlNOne32 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlNOne32 S x) = nlNOne32 S x := by
  unfold nlNOne32 nlNtilde32
  rw [wfConjReflect_neg, wfConjReflect_smul, conj_half]
  congr 2
  refine wfConjReflect_divDenomSq S hx hsmall ?_
  rw [wfConjReflect_add, wfConjReflect_add, wfConjReflect_smul, wfConjReflect_smul,
    wfConjReflect_smul, map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal,
    wfConjReflect_mulLeft_strip (conjSliceSLM_aInv2Slice S),
    wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv3Slice,
    wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_up0 S hx, wfConjReflect_up34 S hx,
    wfConjReflect_uX34 S hx]

/-- Hermitian reality of `nlMtilde0 S x`. -/
public lemma wfConjReflect_nlMtilde0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlMtilde0 S x) = nlMtilde0 S x := by
  unfold nlMtilde0
  refine wfConjReflect_divDenom S hx hsmall ?_
  rw [wfConjReflect_mulLeft_strip S.conjSliceSLM_aInvSlice, wfConjReflect_wfMul_strip,
    wfConjReflect_up0 S hx, wfConjReflect_uX0 S hx]

/-- Hermitian reality of `nlMtilde32 S x`. -/
public lemma wfConjReflect_nlMtilde32 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlMtilde32 S x) = nlMtilde32 S x := by
  unfold nlMtilde32
  refine wfConjReflect_divDenom S hx hsmall ?_
  rw [wfConjReflect_mulLeft_strip S.conjSliceSLM_aInvSlice, wfConjReflect_wfMul_strip,
    wfConjReflect_up34 S hx, wfConjReflect_uX34 S hx]

/-- Hermitian reality of `nlMTwo0 S x`. -/
public lemma wfConjReflect_nlMTwo0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlMTwo0 S x) = nlMTwo0 S x := by
  unfold nlMTwo0
  rw [wfConjReflect_smul, map_neg, Complex.conj_ofReal, wfConjReflect_nlMtilde0 S hx hsmall]

/-- Hermitian reality of `nlMTwo32 S x`. -/
public lemma wfConjReflect_nlMTwo32 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlMTwo32 S x) = nlMTwo32 S x := by
  unfold nlMTwo32
  rw [wfConjReflect_smul, map_neg, Complex.conj_ofReal, wfConjReflect_nlMtilde32 S hx hsmall]

private lemma wfConjReflect_nlNrem0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlNrem0 S x) = nlNrem0 S x := by
  unfold nlNrem0
  rw [wfConjReflect_smul, conj_half]
  congr 1
  refine wfConjReflect_divDenomSq S hx hsmall ?_
  rw [wfConjReflect_add, wfConjReflect_sub, wfConjReflect_smul, wfConjReflect_smul, map_neg,
    map_ofNat, Complex.conj_ofReal, wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv3Slice,
    wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv4Slice, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_up0 S hx, wfConjReflect_uX0 S hx]

private lemma wfConjReflect_nlNrem32 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (nlNrem32 S x) = nlNrem32 S x := by
  unfold nlNrem32
  rw [wfConjReflect_smul, conj_half]
  congr 1
  refine wfConjReflect_divDenomSq S hx hsmall ?_
  rw [wfConjReflect_add, wfConjReflect_sub, wfConjReflect_smul, wfConjReflect_smul, map_neg,
    map_ofNat, Complex.conj_ofReal, wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv3Slice,
    wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv4Slice, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
    wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip, wfConjReflect_up0 S hx,
    wfConjReflect_up34 S hx, wfConjReflect_uX34 S hx]

/-- Hermitian reality of `nlRKdVScaled0 S x`. -/
public lemma wfConjReflect_nlRKdVScaled0 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect complexConjSLM norm_complexConjSLM (nlRKdVScaled0 S x) = nlRKdVScaled0 S x := by
  have hQuad : wfConjReflect complexConjSLM norm_complexConjSLM (nlQuadRem0 S x) =
      nlQuadRem0 S x := by
    unfold nlQuadRem0
    rw [wfConjReflect_intPhiDerivCLM S, wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv4Slice,
      wfConjReflect_add, wfConjReflect_smul, wfConjReflect_smul, map_ofNat, Complex.conj_ofReal,
      wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
      wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiDerivSlice, wfConjReflect_amp0 S hx,
      hx.conj_fluxP0]
  unfold nlRKdVScaled0
  rw [wfConjReflect_add, wfConjReflect_sub, wfConjReflect_sub, wfConjReflect_smul,
    wfConjReflect_smul, map_neg, Complex.conj_ofReal, conj_three_halves,
    wfConjReflect_wfMul complexConjSLM norm_complexConjSLM complexConjSLM_mul_eq,
    wfConjReflect_wfEmbed, hx.conj_amp0, wfConjReflect_wfEmbed, wfConjReflect_intPhiDerivCLM S,
    wfConjReflect_nlNrem0 S hx hsmall, wfConjReflect_wfEmbed, hQuad, wfConjReflect_wfMulFreq,
    wfConjReflect_intPhiCLM S, wfConjReflect_nlMtilde0 S hx hsmall]

/-- Hermitian reality of `nlRKdVScaled32 S x`. -/
public lemma wfConjReflect_nlRKdVScaled32 (S : StripBackground) {x : SolitaryState}
    (hx : IsSolitarySymm x)
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) :
    wfConjReflect complexConjSLM norm_complexConjSLM (nlRKdVScaled32 S x) =
      nlRKdVScaled32 S x := by
  have hQuad : wfConjReflect complexConjSLM norm_complexConjSLM (nlQuadRem32 S x) =
      nlQuadRem32 S x := by
    unfold nlQuadRem32
    rw [wfConjReflect_intPhiDerivCLM S, wfConjReflect_mulLeft_strip S.conjSliceSLM_aInv4Slice,
      wfConjReflect_add, wfConjReflect_smul, wfConjReflect_smul, map_ofNat, Complex.conj_ofReal,
      wfConjReflect_wfMul_strip, wfConjReflect_wfMul_strip,
      wfConjReflect_wfLiftScalar_strip S.conjSliceSLM_phiDerivSlice, wfConjReflect_amp0 S hx,
      hx.conj_fluxP0, hx.conj_fluxPW]
  unfold nlRKdVScaled32
  rw [wfConjReflect_add, wfConjReflect_sub, wfConjReflect_sub, wfConjReflect_smul,
    wfConjReflect_smul, map_neg, Complex.conj_ofReal, conj_three_halves,
    wfConjReflect_wfMul complexConjSLM norm_complexConjSLM complexConjSLM_mul_eq,
    wfConjReflect_wfEmbed, hx.conj_ampW, wfConjReflect_wfEmbed, wfConjReflect_intPhiDerivCLM S,
    wfConjReflect_nlNrem32 S hx hsmall, wfConjReflect_wfEmbed, hQuad, wfConjReflect_sub,
    wfConjReflect_wfMulFreq, wfConjReflect_smul, conj_three_halves, wfConjReflect_wfEmbed,
    wfConjReflect_intPhiCLM S, wfConjReflect_nlMtilde32 S hx hsmall]

/-! ### Exact Physical-Space Algebraic Identities -/

private lemma evalClamped_wfInv_smul {m : ℕ} (c : ℂ) (f : WeightedFourier StripSlice m)
    (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped (wfInv (c • f) X) p = c * evalClamped (wfInv f X) p := by
  rw [wfInv_smul]
  simp only [evalClamped_of_mem _ hp, ContinuousMap.smul_apply, smul_eq_mul]

private lemma denom_ne_zero (S : StripBackground) {x : SolitaryState}
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (S.a p : ℂ) + ((S.lam ^ 2 : ℝ) : ℂ) * evalClamped (wfInv (up0 S x) X) p ≠ 0 := by
  have hinv := wfInv_wfNeumannInv_mul S.aSlice_mul_aInvSlice hsmall X
  have hpt := congrArg (fun s : StripSlice ↦ evalClamped s p) hinv
  simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, S.aSlice_apply, wfInv_smul, ContinuousMap.smul_apply, smul_eq_mul]
    at hpt
  intro h0
  rw [evalClamped_of_mem _ hp] at h0
  rw [h0, zero_mul] at hpt
  exact zero_ne_one hpt

/-- Physical-space vertical evaluation of `divDenom S x f` as division by `a(p) + λ² U_p`. -/
public lemma evalClamped_divDenom (S : StripBackground) {x : SolitaryState}
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    (f : WeightedFourier StripSlice 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped (wfInv (divDenom S x f) X) p =
      evalClamped (wfInv f X) p /
        ((S.a p : ℂ) + ((S.lam ^ 2 : ℝ) : ℂ) * evalClamped (wfInv (up0 S x) X) p) := by
  have hinv := wfInv_wfNeumannInv_mul S.aSlice_mul_aInvSlice hsmall X
  have hpt := congrArg (fun s : StripSlice ↦ evalClamped s p) hinv
  simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, S.aSlice_apply, wfInv_smul, ContinuousMap.smul_apply, smul_eq_mul]
    at hpt
  unfold divDenom denomPert
  rw [wfInv_wfMulAff]
  simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.add_apply]
  have hinv_eq : S.aInvSlice ⟨p, hp⟩ +
      (wfInv (wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S x)) X) ⟨p, hp⟩ =
      ((S.a p : ℂ) + ((S.lam ^ 2 : ℝ) : ℂ) * (wfInv (up0 S x) X) ⟨p, hp⟩)⁻¹ :=
    eq_inv_of_mul_eq_one_right hpt
  rw [hinv_eq, div_eq_inv_mul]

/-- Exact physical-space evaluation of the Bernoulli nonlinearity `nlNtilde0 S x`. -/
public lemma evalClamped_nlNtilde0 (S : StripBackground) {x : SolitaryState}
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let ap := (S.a p : ℂ)
    let up := evalClamped (wfInv (up0 S x) X) p
    let ux := evalClamped (wfInv (uX0 S x) X) p
    let l2 := ((S.lam ^ 2 : ℝ) : ℂ)
    evalClamped (wfInv (nlNtilde0 S x) X) p =
      (3 * ap * up ^ 2 + 2 * l2 * up ^ 3 + l2 * ap ^ 3 * ux ^ 2) /
        (2 * ap ^ 3 * (ap + l2 * up) ^ 2) := by
  intro ap up ux l2
  have ha_ne : ap ≠ 0 := Complex.ofReal_ne_zero.mpr (S.ha_ne hp)
  have hden_ne : ap + l2 * up ≠ 0 := denom_ne_zero S hsmall X hp
  unfold nlNtilde0 divDenomSq
  rw [evalClamped_wfInv_smul _ _ X hp, evalClamped_divDenom S hsmall _ X hp,
    evalClamped_divDenom S hsmall _ X hp, wfInv_add, wfInv_add, wfInv_smul, wfInv_smul,
    wfInv_smul, wfInv_mapCLM, wfInv_mapCLM, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul]
  dsimp only [ap, up, ux, l2] at ha_ne hden_ne ⊢
  simp only [evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    ContinuousMap.mul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul,
    aInv2Slice_apply, S.aInv3Slice_apply, Complex.ofReal_inv, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_ofNat] at ha_ne hden_ne ⊢
  field_simp [ha_ne, hden_ne]

/-- Exact physical-space evaluation of the flux nonlinearity `nlMtilde0 S x`. -/
public lemma evalClamped_nlMtilde0 (S : StripBackground) {x : SolitaryState}
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1)
    (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let ap := (S.a p : ℂ)
    let up := evalClamped (wfInv (up0 S x) X) p
    let ux := evalClamped (wfInv (uX0 S x) X) p
    let l2 := ((S.lam ^ 2 : ℝ) : ℂ)
    evalClamped (wfInv (nlMtilde0 S x) X) p = up * ux / (ap * (ap + l2 * up)) := by
  intro ap up ux l2
  have ha_ne : ap ≠ 0 := Complex.ofReal_ne_zero.mpr (S.ha_ne hp)
  have hden_ne : ap + l2 * up ≠ 0 := denom_ne_zero S hsmall X hp
  unfold nlMtilde0
  rw [evalClamped_divDenom S hsmall _ X hp, wfInv_mapCLM, wfInv_wfMul]
  dsimp only [ap, up, ux, l2] at ha_ne hden_ne ⊢
  simp only [evalClamped_of_mem _ hp, ContinuousLinearMap.mul_apply', ContinuousMap.mul_apply,
    S.aInvSlice_apply] at ha_ne hden_ne ⊢
  field_simp [ha_ne, hden_ne]

/-- Exact `O(λ²)` algebraic cancellation identity connecting `nlRKdVScaled0 S x` to the full
KdV residual `R_KdV = -(3/2) K₁ ã² - (∫ φ' Ñ - (3/2) K₁ A²) + λ² ∂_X ∫ φ M̃`. -/
public theorem wfInv_nlRKdVScaled0_eq (S : StripBackground) {x : SolitaryState}
    (hsmall : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S x‖ < 1) (X : ℝ) :
    ((S.lam ^ 2 : ℝ) : ℂ) * wfInv (nlRKdVScaled0 S x) X =
      -(3 / 2 : ℂ) * (S.K1Val : ℂ) * ((S.lam : ℂ) * wfInv x.amp0 X) ^ 2 -
        (S.intPhiDerivCLM (wfInv (nlNtilde0 S x) X) -
          (3 / 2 : ℂ) * (S.K1Val : ℂ) * wfInv (amp0 S x) X ^ 2) +
        ((S.lam ^ 2 : ℝ) : ℂ) * S.intPhiCLM (wfInv (wfMulFreq 2 (nlMtilde0 S x)) X) := by
  set l2 : ℂ := ((S.lam ^ 2 : ℝ) : ℂ)
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1,
      evalClamped (wfInv (nlNtilde0 S x) X) p -
        (3 / 2 : ℂ) * (((S.a p ^ 4)⁻¹ : ℝ) : ℂ) * evalClamped (wfInv (up0 S x) X) p ^ 2 =
      l2 * evalClamped (wfInv (nlNrem0 S x) X) p := fun p hp ↦ by
    have ha_ne : (S.a p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.ha_ne hp)
    have hden_ne : (S.a p : ℂ) + l2 * evalClamped (wfInv (up0 S x) X) p ≠ 0 :=
      denom_ne_zero S hsmall X hp
    rw [evalClamped_nlNtilde0 S hsmall X hp]
    unfold nlNrem0 divDenomSq
    rw [evalClamped_wfInv_smul _ _ X hp, evalClamped_divDenom S hsmall _ X hp,
      evalClamped_divDenom S hsmall _ X hp, wfInv_add, wfInv_sub, wfInv_smul, wfInv_smul,
      wfInv_mapCLM, wfInv_mapCLM, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul, wfInv_wfMul]
    dsimp only [l2] at hden_ne ⊢
    simp only [evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.sub_apply,
      ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousLinearMap.mul_apply',
      smul_eq_mul, S.aInv3Slice_apply, S.aInv4Slice_apply, Complex.ofReal_inv, Complex.ofReal_pow,
      Complex.ofReal_mul, Complex.ofReal_ofNat] at hden_ne ⊢
    generalize hD :
        (S.a p : ℂ) + (S.lam : ℂ) ^ 2 * (wfInv (up0 S x) X) ⟨p, hp⟩ = D at hden_ne ⊢
    field_simp [ha_ne, hden_ne]
    rw [← hD]
    ring
  have hint_eq : S.intPhiDerivCLM (wfInv (nlNtilde0 S x) X) =
      (3 / 2 : ℂ) * (S.K1Val : ℂ) * wfInv (amp0 S x) X ^ 2 +
        (3 / 2 : ℂ) * l2 * wfInv (nlQuadRem0 S x) X +
        l2 * S.intPhiDerivCLM (wfInv (nlNrem0 S x) X) := by
    have hK1 : (S.K1Val : ℂ) = ∫ p in (0 : ℝ)..1,
        ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) ^ 3 * (((S.a p ^ 4)⁻¹ : ℝ) : ℂ) := by
      rw [S.K1Val_eq, ← Complex.ofRealCLM_apply]
      have hi : IntervalIntegrable
          (fun p ↦ derivWithin S.φ (Icc (0 : ℝ) 1) p ^ 3 / S.a p ^ 4) volume 0 1 :=
        ((S.hprinc.robin.continuousOn_derivWithin.pow 3).div (S.ha_cont.pow 4)
          fun _ hp ↦ pow_ne_zero 4 (S.ha_ne hp)).intervalIntegrable_of_Icc zero_le_one
      rw [← Complex.ofRealCLM.intervalIntegral_comp_comm hi]
      refine intervalIntegral.integral_congr fun p _ ↦ ?_
      simp only [Complex.ofRealCLM_apply, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_pow]
    have hQuad_val : wfInv (nlQuadRem0 S x) X = ∫ p in (0 : ℝ)..1,
        ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * (((S.a p ^ 4)⁻¹ : ℝ) : ℂ) *
          (2 * wfInv (amp0 S x) X * ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) *
              evalClamped (wfInv x.fluxP0 X) p +
            l2 * evalClamped (wfInv x.fluxP0 X) p ^ 2) := by
      unfold nlQuadRem0
      rw [wfInv_mapCLM, wfInv_mapCLM, wfInv_add, wfInv_smul, wfInv_smul, wfInv_wfMul, wfInv_wfMul,
        wfInv_wfLiftScalar, S.intPhiDerivCLM_apply]
      refine intervalIntegral.integral_congr fun p hp ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hp
      simp only [evalClamped_of_mem _ hp, ContinuousLinearMap.mul_apply', ContinuousMap.mul_apply,
        ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, S.aInv4Slice_apply,
        S.phiDerivSlice_apply]
      ring
    have hcont_c : ∀ f : StripSlice, IntervalIntegrable
        (fun p ↦ ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * evalClamped f p) volume 0 1 :=
      fun f ↦ ((Complex.continuous_ofReal.comp_continuousOn
        S.hprinc.robin.continuousOn_derivWithin).mul
        (continuous_evalClamped f).continuousOn).intervalIntegrable_of_Icc zero_le_one
    have hi1 : IntervalIntegrable
        (fun p ↦ ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) ^ 3 *
          (((S.a p ^ 4)⁻¹ : ℝ) : ℂ)) volume 0 1 :=
      (((Complex.continuous_ofReal.comp_continuousOn
          S.hprinc.robin.continuousOn_derivWithin).pow 3).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((S.ha_cont.pow 4).inv₀ fun _ hp ↦ pow_ne_zero 4 (S.ha_ne hp)))).intervalIntegrable_of_Icc
        zero_le_one
    have hi2 : IntervalIntegrable (fun p ↦
        ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * (((S.a p ^ 4)⁻¹ : ℝ) : ℂ) *
          (2 * wfInv (amp0 S x) X * ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) *
              evalClamped (wfInv x.fluxP0 X) p +
            l2 * evalClamped (wfInv x.fluxP0 X) p ^ 2)) volume 0 1 := by
      have hc1 :=
        Complex.continuous_ofReal.comp_continuousOn S.hprinc.robin.continuousOn_derivWithin
      have hc2 := Complex.continuous_ofReal.comp_continuousOn
        ((S.ha_cont.pow 4).inv₀ fun _ hp ↦ pow_ne_zero 4 (S.ha_ne hp))
      have hc3 : ContinuousOn (evalClamped (wfInv x.fluxP0 X)) (Icc (0 : ℝ) 1) :=
        (continuous_evalClamped (wfInv x.fluxP0 X)).continuousOn
      exact ((hc1.mul hc2).mul ((((continuousOn_const.mul hc1).mul hc3).add
        (continuousOn_const.mul (hc3.pow 2))))).intervalIntegrable_of_Icc zero_le_one
    rw [S.intPhiDerivCLM_apply, S.intPhiDerivCLM_apply, hK1, hQuad_val,
      mul_comm ((3 / 2 : ℂ) * _) _, ← mul_assoc, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      ← intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _))
        ((hcont_c _).const_mul _)]
    refine intervalIntegral.integral_congr fun p hp ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hp
    have hptp := hpt p hp
    have hup : evalClamped (wfInv (up0 S x) X) p =
        wfInv (amp0 S x) X * ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) +
          l2 * evalClamped (wfInv x.fluxP0 X) p := by
      unfold up0
      rw [wfInv_add, wfInv_wfLiftScalar, wfInv_smul]
      simp only [evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, S.phiDerivSlice_apply, l2]
    linear_combination
      ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * hptp +
      ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) * (3 / 2 : ℂ) * (((S.a p ^ 4)⁻¹ : ℝ) : ℂ) *
        (evalClamped (wfInv (up0 S x) X) p +
          (wfInv (amp0 S x) X * ((derivWithin S.φ (Icc (0 : ℝ) 1) p : ℝ) : ℂ) +
            l2 * evalClamped (wfInv x.fluxP0 X) p)) * hup
  have hfreq : wfInv (wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x))) X =
      S.intPhiCLM (wfInv (wfMulFreq 2 (nlMtilde0 S x)) X) := by
    have hcomm : wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x)) =
        wfMapCLM S.intPhiCLM (wfMulFreq 2 (nlMtilde0 S x)) := by
      refine wf_ext_ae ?_
      filter_upwards [wfMulFreq_ae_eq (wfMapCLM S.intPhiCLM (nlMtilde0 S x)),
        wfMapCLM_ae_eq S.intPhiCLM (nlMtilde0 S x),
        wfMapCLM_ae_eq S.intPhiCLM (wfMulFreq 2 (nlMtilde0 S x)),
        wfMulFreq_ae_eq (nlMtilde0 S x)] with k h1 h2 h3 h4
      rw [h1, h2, h3, h4, map_smul]
    rw [hcomm, wfInv_mapCLM]
  unfold nlRKdVScaled0
  rw [wfInv_add, wfInv_sub, wfInv_sub, wfInv_smul, wfInv_smul, wfInv_wfMul,
    wfInv_embed, wfInv_embed, wfInv_embed, wfInv_mapCLM, hfreq, hint_eq, smul_eq_mul, smul_eq_mul]
  have hl2_eq : l2 = (S.lam : ℂ) ^ 2 := by dsimp only [l2]; push_cast; rfl
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  linear_combination
    (-(3 / 2 : ℂ) * (S.K1Val : ℂ) * wfInv x.amp0 X ^ 2) * hl2_eq

/-! ### Definitional Equation Lemmas -/

/-- Definitional equation for `A0W0 S`. -/
public lemma A0W0_eq (S : StripBackground) : A0W0 S =
    ((S.M1Val / S.K1Val : ℝ) : ℂ) • kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 3 := rfl

/-- Definitional equation for `A0W34 S`. -/
public lemma A0W34_eq (S : StripBackground) : A0W34 S =
    ((S.M1Val / S.K1Val : ℝ) : ℂ) • kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3 := rfl

/-- Definitional equation for `A0DerivW0 S`. -/
public lemma A0DerivW0_eq (S : StripBackground) : A0DerivW0 S =
    ((S.M1Val / S.K1Val : ℝ) : ℂ) •
      wfMulFreq 3 (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4) := rfl

/-- Definitional equation for `A0DerivW34 S`. -/
public lemma A0DerivW34_eq (S : StripBackground) : A0DerivW34 S =
    ((S.M1Val / S.K1Val : ℝ) : ℂ) •
      (wfMulFreq 3 (kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 4) -
        (3 / 4 : ℂ) • kdvSechSqW (by norm_num : |(3 / 4 : ℝ)| < 1) 3) := rfl

/-- Definitional equation for `amp0 S x`. -/
public lemma amp0_eq (S : StripBackground) (x : SolitaryState) :
    amp0 S x = A0W0 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.amp0 := rfl

/-- Definitional equation for `amp34 S x`. -/
public lemma amp34_eq (S : StripBackground) (x : SolitaryState) :
    amp34 S x = A0W34 S + (S.lam : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW := rfl

/-- Definitional equation for `ampDeriv0 S x`. -/
public lemma ampDeriv0_eq (S : StripBackground) (x : SolitaryState) :
    ampDeriv0 S x = A0DerivW0 S + (S.lam : ℂ) • wfMulFreq 3 x.amp0 := rfl

/-- Definitional equation for `ampDeriv34 S x`. -/
public lemma ampDeriv34_eq (S : StripBackground) (x : SolitaryState) :
    ampDeriv34 S x = A0DerivW34 S +
      (S.lam : ℂ) • (wfMulFreq 3 x.ampW - (3 / 4 : ℂ) • wfEmbed (by omega : 3 ≤ 4) x.ampW) := rfl

/-- Definitional equation for `up0 S x`. -/
public lemma up0_eq (S : StripBackground) (x : SolitaryState) :
    up0 S x = wfLiftScalar 3 S.phiDerivSlice (amp0 S x) +
      ((S.lam ^ 2 : ℝ) : ℂ) • x.fluxP0 := rfl

/-- Definitional equation for `up34 S x`. -/
public lemma up34_eq (S : StripBackground) (x : SolitaryState) :
    up34 S x = wfLiftScalar 3 S.phiDerivSlice (amp34 S x) +
      ((S.lam ^ 2 : ℝ) : ℂ) •
        wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxP0 x.fluxPW := rfl

/-- Definitional equation for `uX0 S x`. -/
public lemma uX0_eq (S : StripBackground) (x : SolitaryState) :
    uX0 S x = wfLiftScalar 3 S.phiSlice (ampDeriv0 S x) + (S.lam : ℂ) • x.fluxX0 := rfl

/-- Definitional equation for `uX34 S x`. -/
public lemma uX34_eq (S : StripBackground) (x : SolitaryState) :
    uX34 S x = wfLiftScalar 3 S.phiSlice (ampDeriv34 S x) +
      (S.lam : ℂ) •
        wfWeightInterp zero_lt_three_fourths three_fourths_lt_three_halves x.fluxX0 x.fluxXW := rfl

/-- Definitional equation for `denomPert S x`. -/
public lemma denomPert_eq (S : StripBackground) (x : SolitaryState) :
    denomPert S x = wfNeumannInv S.aInvSlice (((S.lam ^ 2 : ℝ) : ℂ) • up0 S x) := rfl

/-- Definitional equation for `divDenom S x f`. -/
public lemma divDenom_eq (S : StripBackground) (x : SolitaryState)
    (f : WeightedFourier StripSlice 3) :
    divDenom S x f = wfMulAff S.aInvSlice (denomPert S x) f := rfl

/-- Definitional equation for `divDenomSq S x f`. -/
public lemma divDenomSq_eq (S : StripBackground) (x : SolitaryState)
    (f : WeightedFourier StripSlice 3) :
    divDenomSq S x f = divDenom S x (divDenom S x f) := rfl

/-- Definitional equation for `nlNtilde0 S x`. -/
public lemma nlNtilde0_eq (S : StripBackground) (x : SolitaryState) :
    nlNtilde0 S x = (1 / 2 : ℂ) • divDenomSq S x
      ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
          (wfMul (up0 S x) (up0 S x)) +
        ((2 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul (up0 S x) (wfMul (up0 S x) (up0 S x))) +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul (uX0 S x) (uX0 S x)) := rfl

/-- Definitional equation for `nlNtilde32 S x`. -/
public lemma nlNtilde32_eq (S : StripBackground) (x : SolitaryState) :
    nlNtilde32 S x = (1 / 2 : ℂ) • divDenomSq S x
      ((3 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice (aInv2Slice S))
          (wfMul (up34 S x) (up34 S x)) +
        ((2 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul (up0 S x) (wfMul (up34 S x) (up34 S x))) +
        ((S.lam ^ 2 : ℝ) : ℂ) • wfMul (uX34 S x) (uX34 S x)) := rfl

/-- Definitional equation for `nlNOne0 S x`. -/
public lemma nlNOne0_eq (S : StripBackground) (x : SolitaryState) :
    nlNOne0 S x = -nlNtilde0 S x := rfl

/-- Definitional equation for `nlNOne32 S x`. -/
public lemma nlNOne32_eq (S : StripBackground) (x : SolitaryState) :
    nlNOne32 S x = -nlNtilde32 S x := rfl

/-- Definitional equation for `nlMtilde0 S x`. -/
public lemma nlMtilde0_eq (S : StripBackground) (x : SolitaryState) :
    nlMtilde0 S x = divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (wfMul (up0 S x) (uX0 S x))) := rfl

/-- Definitional equation for `nlMtilde32 S x`. -/
public lemma nlMtilde32_eq (S : StripBackground) (x : SolitaryState) :
    nlMtilde32 S x = divDenom S x (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (wfMul (up34 S x) (uX34 S x))) := rfl

/-- Definitional equation for `nlMTwo0 S x`. -/
public lemma nlMTwo0_eq (S : StripBackground) (x : SolitaryState) :
    nlMTwo0 S x = -(S.lam : ℂ) • nlMtilde0 S x := rfl

/-- Definitional equation for `nlMTwo32 S x`. -/
public lemma nlMTwo32_eq (S : StripBackground) (x : SolitaryState) :
    nlMTwo32 S x = -(S.lam : ℂ) • nlMtilde32 S x := rfl

/-- Definitional equation for `nlNrem0 S x`. -/
public lemma nlNrem0_eq (S : StripBackground) (x : SolitaryState) :
    nlNrem0 S x = (1 / 2 : ℂ) • divDenomSq S x
      (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul (up0 S x) (wfMul (up0 S x) (up0 S x))) -
        ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul (up0 S x) (up0 S x)) (wfMul (up0 S x) (up0 S x))) +
        wfMul (uX0 S x) (uX0 S x)) := rfl

/-- Definitional equation for `nlNrem32 S x`. -/
public lemma nlNrem32_eq (S : StripBackground) (x : SolitaryState) :
    nlNrem32 S x = (1 / 2 : ℂ) • divDenomSq S x
      (-(4 : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv3Slice)
          (wfMul (up0 S x) (wfMul (up34 S x) (up34 S x))) -
        ((3 * S.lam ^ 2 : ℝ) : ℂ) • wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
          (wfMul (wfMul (up0 S x) (up0 S x)) (wfMul (up34 S x) (up34 S x))) +
        wfMul (uX34 S x) (uX34 S x)) := rfl

/-- Definitional equation for `nlQuadRem0 S x`. -/
public lemma nlQuadRem0_eq (S : StripBackground) (x : SolitaryState) :
    nlQuadRem0 S x = wfMapCLM S.intPhiDerivCLM
      (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) x.fluxP0 +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul x.fluxP0 x.fluxP0)) := rfl

/-- Definitional equation for `nlQuadRem32 S x`. -/
public lemma nlQuadRem32_eq (S : StripBackground) (x : SolitaryState) :
    nlQuadRem32 S x = wfMapCLM S.intPhiDerivCLM
      (wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInv4Slice)
        ((2 : ℂ) • wfMul (wfLiftScalar 3 S.phiDerivSlice (amp0 S x)) x.fluxPW +
          ((S.lam ^ 2 : ℝ) : ℂ) • wfMul x.fluxP0 x.fluxPW)) := rfl

/-- Definitional equation for `nlRKdVScaled0 S x`. -/
public lemma nlRKdVScaled0_eq (S : StripBackground) (x : SolitaryState) :
    nlRKdVScaled0 S x =
      -((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.amp0) (wfEmbed (by omega : 2 ≤ 4) x.amp0) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem0 S x)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem0 S x) +
        wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde0 S x)) := rfl

/-- Definitional equation for `nlRKdVScaled32 S x`. -/
public lemma nlRKdVScaled32_eq (S : StripBackground) (x : SolitaryState) :
    nlRKdVScaled32 S x =
      -((3 / 2 * S.K1Val : ℝ) : ℂ) •
          wfMul (wfEmbed (by omega : 2 ≤ 4) x.ampW) (wfEmbed (by omega : 2 ≤ 4) x.ampW) -
        wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiDerivCLM (nlNrem32 S x)) -
        (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (nlQuadRem32 S x) +
        (wfMulFreq 2 (wfMapCLM S.intPhiCLM (nlMtilde32 S x)) -
          (3 / 2 : ℂ) • wfEmbed (by omega : 2 ≤ 3) (wfMapCLM S.intPhiCLM (nlMtilde32 S x))) := rfl

end PaperLib.Analysis.RotationalWaterWaves
