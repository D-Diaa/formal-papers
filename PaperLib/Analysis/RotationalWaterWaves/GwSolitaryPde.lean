/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.RotationalWaterWaves.GwSolitaryContraction
public import PaperLib.Analysis.RotationalWaterWaves.HeightProblem
public import PaperLib.Analysis.RotationalWaterWaves.SolitaryProfile

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Physical-Space PDE, Boundary Conditions, and Derivatives of the Solitary-Wave Fixed Point

Given a Banach fixed point `fp : WaterWave.GwFixedPoint S` of the coupled KdV--strip operator on
a near-critical background `S : WaterWave.StripBackground`, this module:
- Develops arbitrary-order weighted-Fourier differentiation `wfDeriv` on `WeightedFourier E m`
  and `σ`-parameterized physical-space strip resolvent boundary/derivative extraction for any
  admissible exponential weight `σ ∈ [0, 3/2] \ {1}`;
- Unpacks the physical-space wave height function
  `h(q, p) = H(p; s) + λ² (A(λ q) φ(p) + λ² V(λ q, p))`
  and establishes its horizontal reflection symmetry `h (-q) p = h q p`;
- Establishes the exact KdV amplitude ODE `A'' - A + c = 0`, the exact strip PDE and boundary
  conditions for `(V, W, V_p, V_X)`, the uniform lower bound `h_p ≥ m₀ / 2`, flat-bed condition
  `h(q, 0) = 0`, top Bernoulli boundary condition at `p = 1`, exact algebraic identities for
  `h_q`, `h_p`, `h_{qq}`, `h_{qp}`, and `h_{pp}`, and the classical Dubreil--Jacotin PDE
  `dubreilJacotinOp S.ω (GwFixedPoint.h fp) q p = 0` across the entire closed unit strip
  `ℝ × [0, 1]`.

All proofs compile without `sorry` under standard Lean axioms.

## Main definitions

- `PaperLib.WaterWave.wfDeriv`: `k`-th frequency-space differentiation operator
  `WeightedFourier E (m + k) →L[ℂ] WeightedFourier E m`.
- `PaperLib.WaterWave.GwFixedPoint.aTilde`, `PaperLib.WaterWave.GwFixedPoint.A`,
  `PaperLib.WaterWave.GwFixedPoint.A'`, `PaperLib.WaterWave.GwFixedPoint.A''`:
  total KdV solitary-wave amplitude and its perturbation and derivatives.
- `PaperLib.WaterWave.GwFixedPoint.Vre`, `PaperLib.WaterWave.GwFixedPoint.Wre`,
  `PaperLib.WaterWave.GwFixedPoint.Vpre`, `PaperLib.WaterWave.GwFixedPoint.VXre`,
  `PaperLib.WaterWave.GwFixedPoint.cRe`:
  real physical-space strip components and KdV projection coefficient.
- `PaperLib.WaterWave.GwFixedPoint.h`, `PaperLib.WaterWave.GwFixedPoint.D`:
  physical-space wave height function and solved-for Bernoulli denominator.

## Main results

- `PaperLib.WaterWave.GwFixedPoint.h_neg`, `PaperLib.WaterWave.GwFixedPoint.A_neg`:
  even horizontal symmetry of `h` and `A`.
- `PaperLib.WaterWave.GwFixedPoint.A''_eq_A_sub_cRe`: exact KdV amplitude ODE `A'' - A + c = 0`.
- `PaperLib.WaterWave.GwFixedPoint.Vre_zero`, `PaperLib.WaterWave.GwFixedPoint.Wre_one`,
  `PaperLib.WaterWave.GwFixedPoint.hasDerivWithinAt_Vre_p`:
  exact strip boundary conditions and vertical derivative identity.
- `PaperLib.WaterWave.GwFixedPoint.stripDerivP_h_ge`,
  `PaperLib.WaterWave.GwFixedPoint.h_zero`,
  `PaperLib.WaterWave.GwFixedPoint.top_bernoulli`,
  `PaperLib.WaterWave.GwFixedPoint.dubreilJacotinOp_h_eq_zero`:
  positivity of `h_p`, flat-bed and top Bernoulli boundary conditions, and the classical
  Dubreil--Jacotin elliptic PDE across `ℝ × [0, 1]`.

## References

- A. Constantin, *Nonlinear Water Waves with Applications to Wave-Current Interactions and
  Tsunamis*, SIAM, 2011.
- D. Lannes, *The Water Waves Problem*, AMS, 2013.
- M. D. Groves and E. Wahlén, *Small-amplitude Stokes and solitary gravity water waves with an
  arbitrary distribution of vorticity*, Physica D 237 (2008), 1530–1538.
- A. Constantin and W. Strauss, *Exact steady periodic water waves with vorticity*,
  Comm. Pure Appl. Math. 57 (2004), 481–527.
-/

public section

open Set MeasureTheory Filter Topology ContinuousLinearMap WaterWave
open scoped ComplexConjugate Real
open PaperLib.Analysis.RotationalWaterWaves

namespace PaperLib.WaterWave

/-! ### Parameterized Weighted-Fourier Differentiation and Reality Calculus -/

section WeightedDeriv

/-- `k`-th frequency-space differentiation operator `W_{m + k}(E) →L[ℂ] W_m(E)`, acting
pointwise as multiplication by `(2π i ξ)^k`. -/
@[expose] noncomputable def wfDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (k m : ℕ) → WeightedFourier E (m + k) →L[ℂ] WeightedFourier E m
  | 0, _ => ContinuousLinearMap.id ℂ _
  | k + 1, m => (wfDeriv k m).comp (wfMulFreq (m + k))

@[simp] lemma wfDeriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : ℕ) (f : WeightedFourier E m) : wfDeriv 0 m f = f := rfl

@[simp] lemma wfDeriv_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k m : ℕ) (f : WeightedFourier E (m + (k + 1))) :
    wfDeriv (k + 1) m f = wfDeriv k m (wfMulFreq (m + k) f) := rfl

theorem wfDeriv_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (k m : ℕ) → (f : WeightedFourier E (m + k)) →
      (fun ξ ↦ wfDeriv k m f ξ) =ᵐ[volume]
        fun ξ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k • f ξ
  | 0, _, f => EventuallyEq.of_eq (funext fun ξ ↦ by simp)
  | k + 1, m, f => by
      have hmul : (fun ξ ↦ wfMulFreq (m + k) f ξ) =ᵐ[volume]
          fun ξ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) • f ξ := wfMulFreq_ae_eq f
      filter_upwards [wfDeriv_ae_eq k m (wfMulFreq (m + k) f), hmul] with ξ h1 h2
      rw [wfDeriv_succ, h1, h2, smul_smul, pow_succ]

theorem norm_wfDeriv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (k m : ℕ) → (f : WeightedFourier E (m + k)) → ‖wfDeriv k m f‖ ≤ (2 * Real.pi) ^ k * ‖f‖
  | 0, _, f => by simp
  | k + 1, m, f =>
      (norm_wfDeriv_le k m (wfMulFreq (m + k) f)).trans <|
        (mul_le_mul_of_nonneg_left (norm_wfMulFreq_le f) (by positivity)).trans_eq
          (by rw [pow_succ]; ring)

theorem wfReflect_wfDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    (k m : ℕ) → (f : WeightedFourier E (m + k)) →
      wfReflect (wfDeriv k m f) = (-1 : ℂ) ^ k • wfDeriv k m (wfReflect f)
  | 0, _, f => by simp
  | k + 1, m, f => by
      rw [wfDeriv_succ, wfReflect_wfDeriv k m (wfMulFreq (m + k) f), wfReflect_wfMulFreq,
        map_neg, smul_neg, pow_succ, mul_neg_one, neg_smul, wfDeriv_succ]

theorem wfConjReflect_wfDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (J : E →L⋆[ℂ] E) (hJ : ∀ v, ‖J v‖ = ‖v‖) :
    (k m : ℕ) → (f : WeightedFourier E (m + k)) →
      wfConjReflect J hJ (wfDeriv k m f) = wfDeriv k m (wfConjReflect J hJ f)
  | 0, _, _ => rfl
  | k + 1, m, f => by
      rw [wfDeriv_succ, wfConjReflect_wfDeriv J hJ k m (wfMulFreq (m + k) f),
        wfConjReflect_wfMulFreq, wfDeriv_succ]

private lemma wfInv_congr_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m₁ m₂ : ℕ} {f₁ : WeightedFourier E m₁} {f₂ : WeightedFourier E m₂}
    (h : (fun ξ ↦ f₁ ξ) =ᵐ[volume] fun ξ ↦ f₂ ξ) (X : ℝ) : wfInv f₁ X = wfInv f₂ X := by
  rw [wfInv_eq_integral, wfInv_eq_integral]
  exact integral_congr_ae (by filter_upwards [h] with ξ hξ; rw [hξ])

private lemma wfInv_wfDeriv_eq_wfDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (k m₁ m₂ : ℕ) (h₁ : m₁ + k ≤ n) (h₂ : m₂ + k ≤ n)
    (f : WeightedFourier E n) (X : ℝ) :
    wfInv (wfDeriv k m₁ (wfEmbed h₁ f)) X = wfInv (wfDeriv k m₂ (wfEmbed h₂ f)) X := by
  refine wfInv_congr_ae ?_ X
  filter_upwards [wfDeriv_ae_eq k m₁ (wfEmbed h₁ f), wfDeriv_ae_eq k m₂ (wfEmbed h₂ f),
    wfEmbed_ae_eq h₁ f, wfEmbed_ae_eq h₂ f] with ξ ha hb hc hd
  rw [ha, hb, hc, hd]

theorem hasDerivAt_wfInv_wfDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} (f : WeightedFourier E n) (k : ℕ) (hk : k + 1 ≤ n) (X : ℝ) :
    HasDerivAt (fun t ↦ wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ n) f)) t)
      (wfInv (wfDeriv (k + 1) 0 (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X) X := by
  have hfun : (fun t ↦ wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ n) f)) t) =
      wfInv (wfDeriv k 1 (wfEmbed (by omega : 1 + k ≤ n) f)) :=
    funext fun t ↦ wfInv_wfDeriv_eq_wfDeriv k 0 1 (by omega) (by omega) f t
  have hd := hasDerivAt_wfInv (wfDeriv k 1 (wfEmbed (by omega : 1 + k ≤ n) f)) X
  have hval : wfInv (wfMulFreq 0 (wfDeriv k 1 (wfEmbed (by omega : 1 + k ≤ n) f))) X =
      wfInv (wfDeriv (k + 1) 0 (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X := by
    refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq (wfDeriv k 1 (wfEmbed (by omega : 1 + k ≤ n) f)),
      wfDeriv_ae_eq k 1 (wfEmbed (by omega : 1 + k ≤ n) f),
      wfDeriv_ae_eq (k + 1) 0 (wfEmbed (by omega : 0 + (k + 1) ≤ n) f),
      wfEmbed_ae_eq (by omega : 1 + k ≤ n) f,
      wfEmbed_ae_eq (by omega : 0 + (k + 1) ≤ n) f] with ξ h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5, smul_smul, pow_succ']
  rw [← hfun, hval] at hd; exact hd

end WeightedDeriv

/-! ### Reality and Complex-to-Real Calculus Helpers -/

section RealHelpers

private lemma wfInv_im_zero_of_conj {m : ℕ} {f : WeightedFourier ℂ m}
    (hf : wfConjReflect complexConjSLM norm_complexConjSLM f = f) (X : ℝ) :
    (wfInv f X).im = 0 := by
  have h := wfInv_wfConjReflect complexConjSLM norm_complexConjSLM f X
  rw [hf, complexConjSLM_apply] at h; exact Complex.conj_eq_iff_im.mp h.symm
private lemma wfInv_ofReal_re_of_conj {m : ℕ} {f : WeightedFourier ℂ m}
    (hf : wfConjReflect complexConjSLM norm_complexConjSLM f = f) (X : ℝ) :
    ((wfInv f X).re : ℂ) = wfInv f X := Complex.ext rfl (wfInv_im_zero_of_conj hf X).symm
private lemma evalClamped_wfInv_im_zero_of_conj {m : ℕ} {f : WeightedFourier StripSlice m}
    (hf : wfConjReflect conjSliceSLM norm_conjSliceSLM f = f) (X p : ℝ) :
    (evalClamped (wfInv f X) p).im = 0 := by
  have h := congrArg (fun s : StripSlice ↦ evalClamped s p)
    (wfInv_wfConjReflect conjSliceSLM norm_conjSliceSLM f X)
  rw [hf, conjSliceSLM_apply, evalClamped_def, evalClamped_def, conjSlice_apply, Complex.star_def,
    ← evalClamped_def] at h
  exact Complex.conj_eq_iff_im.mp h.symm
private lemma evalClamped_wfInv_ofReal_re_of_conj {m : ℕ} {f : WeightedFourier StripSlice m}
    (hf : wfConjReflect conjSliceSLM norm_conjSliceSLM f = f) (X p : ℝ) :
    ((evalClamped (wfInv f X) p).re : ℂ) = evalClamped (wfInv f X) p :=
  Complex.ext rfl (evalClamped_wfInv_im_zero_of_conj hf X p).symm
private lemma hasDerivAt_wfInv_re_wfDeriv {n : ℕ} (f : WeightedFourier ℂ n) (k : ℕ)
    (hk : k + 1 ≤ n) (X : ℝ) :
    HasDerivAt (fun t ↦ (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ n) f)) t).re)
      (wfInv (wfDeriv (k + 1) 0 (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X).re X :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt X (hasDerivAt_wfInv_wfDeriv f k hk X)
private lemma hasDerivAt_evalClamped_wfInv_re_wfDeriv {n : ℕ} (f : WeightedFourier StripSlice n)
    (k : ℕ) (hk : k + 1 ≤ n) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ n) f)) t) p).re)
      (evalClamped (wfInv (wfDeriv (k + 1) 0 (wfEmbed (by omega : 0 + (k + 1) ≤ n) f)) X) p).re
      X := by
  have h1 := ((evalPtCLM ⟨p, hp⟩).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt X
    (hasDerivAt_wfInv_wfDeriv f k hk X)
  simpa [Function.comp_def, Complex.reCLM_apply, evalPtCLM_apply, evalClamped_of_mem _ hp] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt X h1
private lemma hasDerivWithinAt_re_comp {f : ℝ → ℂ} {d : ℂ} {s : Set ℝ} {p : ℝ}
    (hd : HasDerivWithinAt f d s p) : HasDerivWithinAt (fun t ↦ (f t).re) d.re s p :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt p hd

end RealHelpers

/-! ### Weight-Parameterized Strip Resolvent Physical-Space Extraction -/

namespace StripBackground

/-- Bed boundary condition `V(X, 0) = 0` for the lifted strip resolvent at any admissible
exponential weight `σ ∈ [0, 3/2] \ {1}`. -/
theorem evalClamped_resV_zero_re (S : StripBackground) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) :
    (evalClamped (wfInv (S.resV hσ hσ1 n₁ m₂) X) 0).re = 0 := by
  obtain ⟨_, _, _, _, _, hv0, _, _⟩ := S.res_phys_pde hσ hσ1 n₁ m₂ X
  have hre : (evalClamped (((Real.exp (-(σ * X)) : ℝ) : ℂ) •
      wfInv (S.resV hσ hσ1 n₁ m₂) X) 0).re = 0 := by
    simpa only [Complex.zero_re] using congrArg Complex.re hv0
  rw [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def,
    Complex.re_ofReal_mul, mul_eq_zero] at hre
  exact hre.resolve_left (Real.exp_pos _).ne'

/-- Top matching condition `W(X, 1) = V(X, 1)` for the lifted strip resolvent at any admissible
exponential weight `σ ∈ [0, 3/2] \ {1}`. -/
theorem evalClamped_resW2_one_re (S : StripBackground) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) :
    (evalClamped (wfInv (S.resW2 hσ hσ1 n₁ m₂) X) 1).re =
      (evalClamped (wfInv (S.resV hσ hσ1 n₁ m₂) X) 1).re := by
  obtain ⟨_, _, _, _, _, _, hw1, _⟩ := S.res_phys_pde hσ hσ1 n₁ m₂ X
  have hre := congrArg Complex.re hw1
  simp only [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at hre ⊢
  exact mul_left_cancel₀ (Real.exp_pos _).ne' hre

/-- Vertical derivative identity `V_p = a(p)^3 (W - N₁)` for the lifted strip resolvent at any
admissible exponential weight `σ ∈ [0, 3/2] \ {1}`. -/
theorem hasDerivWithinAt_evalClamped_resV_re (S : StripBackground) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ (evalClamped (wfInv (S.resV hσ hσ1 n₁ m₂) X) p').re)
      (S.a p ^ 3 * ((evalClamped (wfInv (S.resW2 hσ hσ1 n₁ m₂) X) p).re -
        (evalClamped (wfInv n₁ X) p).re))
      (Icc (0 : ℝ) 1) p := by
  obtain ⟨_, _, _, hdv, _, _, _, _⟩ := S.res_phys_pde hσ hσ1 n₁ m₂ X
  have hd := (hasDerivWithinAt_re_comp (hdv p hp)).const_mul (Real.exp (σ * X))
  have hfun : (fun p' ↦ Real.exp (σ * X) *
      (evalClamped (((Real.exp (-(σ * X)) : ℝ) : ℂ) •
        wfInv (S.resV hσ hσ1 n₁ m₂) X) p').re) =
      fun p' ↦ (evalClamped (wfInv (S.resV hσ hσ1 n₁ m₂) X) p').re := by
    ext p'; rw [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def,
      Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hfun] at hd; refine hd.congr_deriv ?_
  simp only [evalClamped_of_mem _ hp, ContinuousMap.smul_apply, smul_eq_mul, Complex.sub_re,
    Complex.re_ofReal_mul]
  have hexp : Real.exp (σ * X) * Real.exp (-(σ * X)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (S.a p ^ 3 * (((wfInv (S.resW2 hσ hσ1 n₁ m₂) X) ⟨p, hp⟩).re -
    ((wfInv n₁ X) ⟨p, hp⟩).re)) * hexp

/-- Vertical derivative identity for `W` from the lifted strip resolvent at any admissible
exponential weight `σ ∈ [0, 3/2] \ {1}`. -/
theorem hasDerivWithinAt_evalClamped_resW2_re (S : StripBackground) {σ : ℝ}
    (hσ : σ ∈ Icc (0 : ℝ) (3 / 2)) (hσ1 : σ ≠ 1)
    (n₁ m₂ : WeightedFourier StripSlice 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let V := S.resV hσ hσ1 n₁ m₂
    let d₁V := (evalClamped (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) V)) X) p).re
    let d₂V := (evalClamped (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) V)) X) p).re
    let v₀ := (evalClamped (wfInv V X) p).re
    let d₁m₂ := (evalClamped (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂)) X) p).re
    let m₂₀ := (evalClamped (wfInv m₂ X) p).re
    let c₀ : ℂ := ((S.M1Val : ℝ) : ℂ)⁻¹ *
      (-S.intPhiDerivCLM (wfInv n₁ X) + (S.lam : ℂ) * S.intPhiCLM
        (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂)) X - (σ : ℂ) • wfInv m₂ X))
    HasDerivWithinAt (fun p' ↦ (evalClamped (wfInv (S.resW2 hσ hσ1 n₁ m₂) X) p').re)
      (-(S.lam ^ 2 / S.a p) * (d₂V - 2 * σ * d₁V + σ ^ 2 * v₀) -
        S.lam * (d₁m₂ - σ * m₂₀) + c₀.re * (S.φ p / S.a p))
      (Icc (0 : ℝ) 1) p := by
  intro V d₁V d₂V v₀ d₁m₂ m₂₀ c₀
  obtain ⟨_, _, _, _, hdw, _, _, _⟩ := S.res_phys_pde hσ hσ1 n₁ m₂ X
  have hd := (hasDerivWithinAt_re_comp (hdw p hp)).const_mul (Real.exp (σ * X))
  have hfun : (fun p' ↦ Real.exp (σ * X) *
      (evalClamped (((Real.exp (-(σ * X)) : ℝ) : ℂ) •
        wfInv (S.resW2 hσ hσ1 n₁ m₂) X) p').re) =
      fun p' ↦ (evalClamped (wfInv (S.resW2 hσ hσ1 n₁ m₂) X) p').re := by
    ext p'; rw [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def,
      Complex.re_ofReal_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hfun] at hd; refine hd.congr_deriv ?_
  have hd1V : wfInv (wfMulFreq 2 V) X =
      wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) V)) X := by
    refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq V, wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) V),
      wfEmbed_ae_eq (by omega : 0 + 1 ≤ 3) V] with ξ h1 h2 h3; rw [h1, h2, h3, pow_one]
  have hd2V : wfInv (wfMulFreq 1 (wfMulFreq 2 V)) X =
      wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) V)) X := by
    refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq (wfMulFreq 2 V), wfMulFreq_ae_eq V,
      wfDeriv_ae_eq 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) V),
      wfEmbed_ae_eq (by omega : 0 + 2 ≤ 3) V] with ξ h1 h2 h3 h4; rw [h1, h2, h3, h4, smul_smul, sq]
  have hd1m₂ : wfInv (wfMulFreq 2 m₂) X =
      wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂)) X := by
    refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq m₂, wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂),
      wfEmbed_ae_eq (by omega : 0 + 1 ≤ 3) m₂] with ξ h1 h2 h3; rw [h1, h2, h3, pow_one]
  dsimp only; rw [hd1V, hd2V, hd1m₂]
  set e : ℝ := Real.exp (-(σ * X))
  have hexp : Real.exp (σ * X) * e = 1 := by
    dsimp only [e]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : (evalClamped ((e : ℂ) •
      (wfInv (wfDeriv 2 0 (wfEmbed (by omega : 0 + 2 ≤ 3) V)) X -
        (2 * σ : ℂ) • wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) V)) X +
        (σ ^ 2 : ℂ) • wfInv V X)) p).re = e * (d₂V - 2 * σ * d₁V + σ ^ 2 * v₀) := by
    simp only [evalClamped_def, ContinuousMap.smul_apply, ContinuousMap.add_apply,
      ContinuousMap.sub_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.add_re, Complex.sub_re,
      show (2 * σ : ℂ) = ((2 * σ : ℝ) : ℂ) from by push_cast; rfl,
      show (σ ^ 2 : ℂ) = ((σ ^ 2 : ℝ) : ℂ) from by push_cast; rfl]; rfl
  have h2 : (evalClamped ((e : ℂ) •
      (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂)) X -
        (σ : ℂ) • wfInv m₂ X)) p).re = e * (d₁m₂ - σ * m₂₀) := by
    simp only [evalClamped_def, ContinuousMap.smul_apply, ContinuousMap.sub_apply, smul_eq_mul,
      Complex.re_ofReal_mul, Complex.sub_re]; rfl
  have h3 : (((S.M1Val : ℝ) : ℂ)⁻¹ * (-S.intPhiDerivCLM ((e : ℂ) • wfInv n₁ X) +
      (S.lam : ℂ) * S.intPhiCLM ((e : ℂ) •
        (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) m₂)) X -
          (σ : ℂ) • wfInv m₂ X)))).re = e * c₀.re := by
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, neg_mul_eq_mul_neg,
      mul_left_comm (S.lam : ℂ) (e : ℂ), ← mul_add, ← mul_assoc,
      mul_comm ((S.M1Val : ℝ) : ℂ)⁻¹ (e : ℂ), mul_assoc, Complex.re_ofReal_mul]
  rw [Complex.add_re, Complex.sub_re,
    show -(((S.lam ^ 2 : ℝ) : ℂ) / (S.a p : ℂ)) = ((-(S.lam ^ 2 / S.a p) : ℝ) : ℂ) by
      push_cast; ring,
    Complex.re_ofReal_mul, h1, Complex.re_ofReal_mul, h2,
    mul_comm _ (((S.φ p / S.a p : ℝ) : ℂ)), Complex.re_ofReal_mul, h3]
  linear_combination (-(S.lam ^ 2 / S.a p) * (d₂V - 2 * σ * d₁V + σ ^ 2 * v₀) -
    S.lam * (d₁m₂ - σ * m₂₀) + c₀.re * (S.φ p / S.a p)) * hexp

end StripBackground

/-! ### Internal Fixed-Point Unpacking and Named Accessors -/

namespace GwFixedPoint

namespace Internal

/-- Named accessor for the `b₀` KdV amplitude component of `x : SolitaryState`. -/
@[expose] def stateB0 (x : SolitaryState) : WeightedFourier ℂ 4 := x.amp0

/-- Named accessor for the `V_{p,0}` vertical-flux component of `x : SolitaryState`. -/
@[expose] def stateVp0 (x : SolitaryState) : WeightedFourier StripSlice 3 := x.fluxP0

/-- Named accessor for the `λ V_{X,0}` horizontal-flux component of `x : SolitaryState`. -/
@[expose] def stateLamVX0 (x : SolitaryState) : WeightedFourier StripSlice 3 := x.fluxX0

section Accessors

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

lemma hsym : IsSolitarySymm fp.x := fp.hx_mem.2.2.2.2.2.2

lemma b0_conj :
    wfConjReflect complexConjSLM norm_complexConjSLM (stateB0 fp.x) = stateB0 fp.x :=
  (hsym fp).conj_amp0

lemma b0_reflect : wfReflect (stateB0 fp.x) = stateB0 fp.x := (hsym fp).even_amp0

lemma vp0_conj :
    wfConjReflect conjSliceSLM norm_conjSliceSLM (stateVp0 fp.x) = stateVp0 fp.x :=
  (hsym fp).conj_fluxP0

lemma hsmall_lt : ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S fp.x‖ < 1 :=
  fp.hsmall.trans_lt (by norm_num)

/-- Strip resolvent height component `V ∈ W_3(StripSlice)` at `σ = 0`. -/
noncomputable def V0 : WeightedFourier StripSlice 3 :=
  S.resV ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x)

/-- Strip resolvent Bernoulli-flux component `W ∈ W_3(StripSlice)` at `σ = 0`. -/
noncomputable def W0 : WeightedFourier StripSlice 3 :=
  S.resW2 ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x)

/-- Fourier-space vertical derivative `gW ∈ W_1(StripSlice)` of `V0`/`W0` at `σ = 0`. -/
noncomputable def gW0 : WeightedFourier StripSlice 1 :=
  let Lphi : ℂ →L[ℂ] StripSlice :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S.phiDivASlice
  wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (-((S.lam ^ 2 : ℝ) : ℂ) • wfDeriv 2 1 (V0 fp)) -
    (S.lam : ℂ) • wfEmbed (by omega : 1 ≤ 2) (wfDeriv 1 2 (nlMTwo0 S fp.x)) +
    ((S.M1Val : ℝ) : ℂ)⁻¹ • wfMapCLM Lphi
      (-wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) (nlNOne0 S fp.x)) +
        (S.lam : ℂ) • wfMapCLM S.intPhiCLM
          (wfEmbed (by omega : 1 ≤ 2) (wfDeriv 1 2 (nlMTwo0 S fp.x))))

lemma V0_conj : wfConjReflect conjSliceSLM norm_conjSliceSLM (V0 fp) = V0 fp :=
  S.wfConjReflect_resV ⟨le_rfl, by norm_num⟩ zero_ne_one
    (wfConjReflect_nlNOne0 S (hsym fp) (hsmall_lt fp))
    (wfConjReflect_nlMTwo0 S (hsym fp) (hsmall_lt fp))

lemma V0_reflect : wfReflect (V0 fp) = V0 fp :=
  S.wfReflect_resV_zero (wfReflect_nlNOne0 S (hsym fp) (hsmall_lt fp))
    (wfReflect_nlMTwo0 S (hsym fp) (hsmall_lt fp))

/-- Real `k`-th derivative of `ã` for `k ≤ 4`. -/
noncomputable def aTildeDeriv (k : ℕ) (hk : k ≤ 4 := by omega) (X : ℝ) : ℝ :=
  S.lam * (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 4) (stateB0 fp.x))) X).re

/-- Real `k`-th horizontal derivative of `V` for `k ≤ 3`. -/
noncomputable def VDeriv (k : ℕ) (hk : k ≤ 3 := by omega) (X p : ℝ) : ℝ :=
  (evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (V0 fp))) X) p).re

/-- Real `k`-th horizontal derivative of `W` for `k ≤ 3`. -/
noncomputable def WDeriv (k : ℕ) (hk : k ≤ 3 := by omega) (X p : ℝ) : ℝ :=
  (evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (W0 fp))) X) p).re

/-- Real `k`-th horizontal derivative of `V_p` for `k ≤ 3`. -/
noncomputable def VpDeriv (k : ℕ) (hk : k ≤ 3 := by omega) (X p : ℝ) : ℝ :=
  (evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (stateVp0 fp.x))) X) p).re

/-- Third derivative `ã'''(X)`. -/
noncomputable def aTilde''' (X : ℝ) : ℝ := aTildeDeriv fp 3 (by omega) X

/-- Third derivative `A'''(X)` of the total KdV amplitude. -/
noncomputable def A''' (X : ℝ) : ℝ :=
  (S.M1Val / S.K1Val) * (-(kdvSechSq X * kdvTanh X) * (1 - 3 * kdvSechSq X)) + aTilde''' fp X

/-- Real third horizontal derivative `V_{XXX}(X, p)`. -/
noncomputable def VXXXre (X p : ℝ) : ℝ := VDeriv fp 3 (by omega) X p

/-- Real third mixed derivative `V_{pXX}(X, p)`. -/
noncomputable def VpXXre (X p : ℝ) : ℝ := VpDeriv fp 2 (by omega) X p

/-- Real second horizontal derivative `W_{XX}(X, p)`. -/
noncomputable def WXXre (X p : ℝ) : ℝ := WDeriv fp 2 (by omega) X p

/-- Real vertical derivative `W_{Xp}(X, p)` of `W_X`. -/
noncomputable def WXpRe (X p : ℝ) : ℝ :=
  (evalClamped (wfInv (wfDeriv 1 0 (gW0 fp)) X) p).re

lemma abs_aTildeDeriv_le (k : ℕ) (hk : k ≤ 4) (X : ℝ) :
    |aTildeDeriv fp k hk X| ≤ S.lam * ((2 * Real.pi) ^ k * ‖stateB0 fp.x‖) := by
  rw [aTildeDeriv, abs_mul, abs_of_pos S.hlam_pos]
  exact mul_le_mul_of_nonneg_left
    (((Complex.abs_re_le_norm _).trans (norm_wfInv_le _ X)).trans
      ((norm_wfDeriv_le k 0 _).trans
        (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity)))) S.hlam_pos.le

private lemma abs_evalClamped_wfInv_wfDeriv_le {n : ℕ} (f : WeightedFourier StripSlice n)
    (k : ℕ) (hk : k ≤ n) (X p : ℝ) :
    |(evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ n) f)) X) p).re| ≤
      (2 * Real.pi) ^ k * ‖f‖ :=
  (Complex.abs_re_le_norm _).trans <| (norm_evalClamped_le _ p).trans <|
    (norm_wfInv_le _ X).trans <| (norm_wfDeriv_le k 0 _).trans
      (mul_le_mul_of_nonneg_left (norm_wfEmbed_le _ _) (by positivity))
lemma abs_VDeriv_le (k : ℕ) (hk : k ≤ 3) (X p : ℝ) :
    |VDeriv fp k hk X p| ≤ (2 * Real.pi) ^ k * ‖V0 fp‖ :=
  abs_evalClamped_wfInv_wfDeriv_le (V0 fp) k hk X p
lemma abs_WDeriv_le (k : ℕ) (hk : k ≤ 3) (X p : ℝ) :
    |WDeriv fp k hk X p| ≤ (2 * Real.pi) ^ k * ‖W0 fp‖ :=
  abs_evalClamped_wfInv_wfDeriv_le (W0 fp) k hk X p
lemma abs_VpDeriv_le (k : ℕ) (hk : k ≤ 3) (X p : ℝ) :
    |VpDeriv fp k hk X p| ≤ (2 * Real.pi) ^ k * ‖stateVp0 fp.x‖ :=
  abs_evalClamped_wfInv_wfDeriv_le (stateVp0 fp.x) k hk X p
lemma abs_WXpRe_le (X p : ℝ) : |WXpRe fp X p| ≤ ‖wfDeriv 1 0 (gW0 fp)‖ :=
  (Complex.abs_re_le_norm _).trans ((norm_evalClamped_le _ p).trans (norm_wfInv_le _ X))
lemma norm_stateB0_le : ‖stateB0 fp.x‖ ≤ S.bounds.Cb * S.lam := fp.hx_mem.1
lemma norm_stateVp0_le : ‖stateVp0 fp.x‖ ≤ S.bounds.Rv := fp.hx_mem.2.2.1
lemma hasDerivAt_aTildeDeriv (k : ℕ) (hk : k + 1 ≤ 4) (X : ℝ) :
    HasDerivAt (aTildeDeriv fp k (by omega)) (aTildeDeriv fp (k + 1) hk X) X :=
  (hasDerivAt_wfInv_re_wfDeriv (stateB0 fp.x) k hk X).const_mul S.lam
lemma hasDerivAt_VDeriv_X (k : ℕ) (hk : k + 1 ≤ 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VDeriv fp k (by omega) t p) (VDeriv fp (k + 1) hk X p) X :=
  hasDerivAt_evalClamped_wfInv_re_wfDeriv (V0 fp) k hk X hp
lemma hasDerivAt_WDeriv_X (k : ℕ) (hk : k + 1 ≤ 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ WDeriv fp k (by omega) t p) (WDeriv fp (k + 1) hk X p) X :=
  hasDerivAt_evalClamped_wfInv_re_wfDeriv (W0 fp) k hk X hp
lemma hasDerivAt_VpDeriv_X (k : ℕ) (hk : k + 1 ≤ 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VpDeriv fp k (by omega) t p) (VpDeriv fp (k + 1) hk X p) X :=
  hasDerivAt_evalClamped_wfInv_re_wfDeriv (stateVp0 fp.x) k hk X hp

private lemma isStripBvpSol_V0_W0 :
    ∀ᵐ k ∂volume,
      IsStripBvpSol (vorticityPrimitive S.ω) S.s S.lam S.φ 0 k
        (nlNOne0 S fp.x k) (nlMTwo0 S fp.x k) (evalClamped (V0 fp k)) (evalClamped (W0 fp k)) := by
  filter_upwards [S.resV_ae_eq ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x),
    S.resW2_ae_eq ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x)] with
    k hV hW
  change IsStripBvpSol _ _ _ _ _ _ _ _ (evalClamped (S.resV _ _ _ _ k))
    (evalClamped (S.resW2 _ _ _ _ k))
  rw [hV, hW]; exact S.isStripBvpSol_resCLM ⟨le_rfl, by norm_num⟩ zero_ne_one k _ _

private lemma V0_deriv_ae :
    ∀ᵐ k ∂volume, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (V0 fp k)) (evalClamped (stateVp0 fp.x k) p)
        (Icc (0 : ℝ) 1) p := by
  filter_upwards [isStripBvpSol_V0_W0 fp,
    S.fluxVp_ae_eq ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x),
    S.resW2_ae_eq ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x)] with
    k hs hfp hW p hp
  refine (hs.1 p hp).congr_deriv ?_
  have hvp : stateVp0 fp.x =
      S.fluxVp ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x) := fp.hVp0_eq
  rw [hvp, hfp, S.fluxCLM_apply, ← hW]
  simp only [evalClamped_of_mem _ hp, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
    S.aCubeSlice_apply, S.a_eq]; rfl

lemma hasDerivWithinAt_VDeriv_p (k : ℕ) (hk : k ≤ 3) (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (VDeriv fp k hk X) (VpDeriv fp k hk X p) (Icc (0 : ℝ) 1) p := by
  have hae : ∀ᵐ ξ ∂volume, ∀ q ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (V0 fp)) ξ))
        (evalClamped (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (stateVp0 fp.x)) ξ) q)
        (Icc (0 : ℝ) 1) q := by
    filter_upwards [V0_deriv_ae fp, wfDeriv_ae_eq k 0 (wfEmbed (by omega : 0 + k ≤ 3) (V0 fp)),
      wfDeriv_ae_eq k 0 (wfEmbed (by omega : 0 + k ≤ 3) (stateVp0 fp.x)),
      wfEmbed_ae_eq (by omega : 0 + k ≤ 3) (V0 fp),
      wfEmbed_ae_eq (by omega : 0 + k ≤ 3) (stateVp0 fp.x)] with ξ hd h1 h2 h3 h4 q hq
    rw [h1, h2, h3, h4]; exact (hd q hq).const_mul ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k)
  exact hasDerivWithinAt_re_comp (wfInv_hasDerivWithinAt_of_ae hae X p hp)

private lemma W0_deriv_ae :
    ∀ᵐ k ∂volume, ∀ p ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (W0 fp k)) (evalClamped (gW0 fp k) p) (Icc (0 : ℝ) 1) p := by
  set Lphi : ℂ →L[ℂ] StripSlice :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) S.phiDivASlice
  set termV := wfDeriv 2 1 (V0 fp)
  set termM := wfEmbed (by omega : 1 ≤ 2) (wfDeriv 1 2 (nlMTwo0 S fp.x))
  set termC := -wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) (nlNOne0 S fp.x)) +
    (S.lam : ℂ) • wfMapCLM S.intPhiCLM termM
  set part1 := wfMapCLM (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
    (-((S.lam ^ 2 : ℝ) : ℂ) • termV)
  set part2 := (S.lam : ℂ) • termM
  set part3 := ((S.M1Val : ℝ) : ℂ)⁻¹ • wfMapCLM Lphi termC
  have hsol := isStripBvpSol_V0_W0 fp
  have hV_t : (fun k ↦ termV k) =ᵐ[volume]
      fun k ↦ ((2 * Real.pi * Complex.I * (k : ℂ)) ^ 2) • V0 fp k := wfDeriv_ae_eq 2 1 (V0 fp)
  have hM_t : (fun k ↦ termM k) =ᵐ[volume]
      fun k ↦ (2 * Real.pi * Complex.I * (k : ℂ)) • nlMTwo0 S fp.x k := by
    filter_upwards [wfEmbed_ae_eq (by omega : 1 ≤ 2) (wfDeriv 1 2 (nlMTwo0 S fp.x)),
      wfDeriv_ae_eq 1 2 (nlMTwo0 S fp.x)] with k h1 h2
    dsimp only [termM]; rw [h1, h2, pow_one]
  have hC_t : (fun k ↦ termC k) =ᵐ[volume]
      fun k ↦ -S.intPhiDerivCLM (nlNOne0 S fp.x k) +
        (Complex.I * stripFreq S.lam 0 k) * S.intPhiCLM (nlMTwo0 S fp.x k) := by
    filter_upwards [wf_add_ae
        (-wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) (nlNOne0 S fp.x)))
        ((S.lam : ℂ) • wfMapCLM S.intPhiCLM termM),
      wf_neg_ae (wfMapCLM S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) (nlNOne0 S fp.x))),
      wf_smul_ae (S.lam : ℂ) (wfMapCLM S.intPhiCLM termM),
      wfMapCLM_ae_eq S.intPhiDerivCLM (wfEmbed (by omega : 1 ≤ 3) (nlNOne0 S fp.x)),
      wfEmbed_ae_eq (by omega : 1 ≤ 3) (nlNOne0 S fp.x),
      wfMapCLM_ae_eq S.intPhiCLM termM, hM_t] with k ha hn hsm h1 he1 h2 hmt
    dsimp only [termC]; rw [ha, hn, hsm, h1, he1, h2, hmt, map_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc]
    congr 2; apply Complex.ext <;> simp; ring
  filter_upwards [hsol, wf_add_ae (part1 - part2) part3, wf_sub_ae part1 part2,
    wfMapCLM_ae_eq (ContinuousLinearMap.mul ℂ StripSlice S.aInvSlice)
      (-((S.lam ^ 2 : ℝ) : ℂ) • termV),
    wf_smul_ae (-((S.lam ^ 2 : ℝ) : ℂ)) termV, wf_smul_ae (S.lam : ℂ) termM,
    wf_smul_ae ((S.M1Val : ℝ) : ℂ)⁻¹ (wfMapCLM Lphi termC), wfMapCLM_ae_eq Lphi termC,
    hV_t, hM_t, hC_t] with k hs ha hs2 hm1 hsmv hsmm hsmc hm2 hvt hmt hct p hp
  refine (hs.2.1 p hp).congr_deriv ?_
  change _ = evalClamped ((part1 - part2 + part3) k) p
  rw [ha, hs2]; dsimp only [part1, part2, part3]; rw [hm1, hsmv, hsmm, hsmc, hm2, hvt, hmt, hct]
  have hζ1 : (S.lam : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ)) =
      Complex.I * stripFreq S.lam 0 k := by apply Complex.ext <;> simp; ring
  have hζ2 : -(((S.lam ^ 2 : ℝ) : ℂ)) * (2 * Real.pi * Complex.I * (k : ℂ)) ^ 2 =
      stripFreq S.lam 0 k ^ 2 := by
    have hsq := congrArg (fun z : ℂ ↦ -(z ^ 2)) hζ1
    have hi2 : -((Complex.I * stripFreq S.lam 0 k) ^ 2) = stripFreq S.lam 0 k ^ 2 := by
      linear_combination -(stripFreq S.lam 0 k ^ 2) * Complex.I_sq
    rw [hi2] at hsq; rw [← hsq]; push_cast; ring
  have hproj : stripProjCoeff (vorticityPrimitive S.ω) S.s S.lam S.φ 0 k
      (nlNOne0 S fp.x k) (nlMTwo0 S fp.x k) =
      ((S.M1Val : ℝ) : ℂ)⁻¹ * (-S.intPhiDerivCLM (nlNOne0 S fp.x k) +
        (Complex.I * stripFreq S.lam 0 k) * S.intPhiCLM (nlMTwo0 S fp.x k)) := by
    rw [stripProjCoeff_def, S.M1Val_eq, S.a_eq, S.intPhiDerivCLM_apply, S.intPhiCLM_apply]
  rw [hproj, ← S.a_eq]
  simp only [Lphi, evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.sub_apply,
    ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_apply',
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    S.aInvSlice_apply, S.phiDivASlice_apply, div_eq_mul_inv]
  linear_combination
    -((V0 fp k) ⟨p, hp⟩ * (S.a p : ℂ)⁻¹) * hζ2 + (nlMTwo0 S fp.x k) ⟨p, hp⟩ * hζ1

lemma hasDerivWithinAt_WXre_p (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (WDeriv fp 1 (by omega) X) (WXpRe fp X p) (Icc (0 : ℝ) 1) p := by
  have hae : ∀ᵐ k ∂volume, ∀ q ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (evalClamped (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (W0 fp)) k))
        (evalClamped (wfDeriv 1 0 (gW0 fp) k) q) (Icc (0 : ℝ) 1) q := by
    filter_upwards [W0_deriv_ae fp, wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (W0 fp)),
      wfEmbed_ae_eq (by omega : 0 + 1 ≤ 3) (W0 fp), wfDeriv_ae_eq 1 0 (gW0 fp)] with
      k hd h1 h2 h3 q hq
    rw [h1, h2, h3, pow_one]; exact (hd q hq).const_mul (2 * Real.pi * Complex.I * (k : ℂ))
  exact hasDerivWithinAt_re_comp (wfInv_hasDerivWithinAt_of_ae hae X p hp)

end Accessors

end Internal

/-! ### Physical-Space Fields of a Solitary-Wave Fixed Point -/

section Fields

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

/-- Real KdV amplitude correction `ã(X) = λ Re(wfInv b₀ X)`. -/
noncomputable def aTilde (X : ℝ) : ℝ := Internal.aTildeDeriv fp 0 (by omega) X
/-- First derivative `ã'(X) = λ Re(wfInv (∂_X b₀) X)`. -/
noncomputable def aTilde' (X : ℝ) : ℝ := Internal.aTildeDeriv fp 1 (by omega) X
/-- Second derivative `ã''(X) = λ Re(wfInv (∂_X² b₀) X)`. -/
noncomputable def aTilde'' (X : ℝ) : ℝ := Internal.aTildeDeriv fp 2 (by omega) X
/-- Total KdV solitary amplitude `A(X) = (M₁ / K₁) sech²(X / 2) + ã(X)`. -/
noncomputable def A (X : ℝ) : ℝ := (S.M1Val / S.K1Val) * kdvSechSq X + aTilde fp X
/-- First derivative `A'(X) = -(M₁ / K₁) sech²(X / 2) tanh(X / 2) + ã'(X)`. -/
noncomputable def A' (X : ℝ) : ℝ :=
  -(S.M1Val / S.K1Val) * (kdvSechSq X * kdvTanh X) + aTilde' fp X
/-- Second derivative `A''(X)` of the total KdV amplitude. -/
noncomputable def A'' (X : ℝ) : ℝ :=
  (S.M1Val / S.K1Val) * (kdvSechSq X - (3 / 2) * kdvSechSq X ^ 2) + aTilde'' fp X
/-- Real vertical strip correction `V(X, p)`. -/
noncomputable def Vre (X p : ℝ) : ℝ := Internal.VDeriv fp 0 (by omega) X p
/-- Real Bernoulli-flux strip correction `W(X, p)`. -/
noncomputable def Wre (X p : ℝ) : ℝ := Internal.WDeriv fp 0 (by omega) X p
/-- Real vertical derivative `V_p(X, p)`. -/
noncomputable def Vpre (X p : ℝ) : ℝ := Internal.VpDeriv fp 0 (by omega) X p
/-- Real horizontal derivative `V_X(X, p)`. -/
noncomputable def VXre (X p : ℝ) : ℝ := Internal.VDeriv fp 1 (by omega) X p
/-- Real second horizontal derivative `V_{XX}(X, p)`. -/
noncomputable def VXXre (X p : ℝ) : ℝ := Internal.VDeriv fp 2 (by omega) X p
/-- Real mixed derivative `V_{pX}(X, p)`. -/
noncomputable def VpXre (X p : ℝ) : ℝ := Internal.VpDeriv fp 1 (by omega) X p
/-- Real horizontal derivative `W_X(X, p)`. -/
noncomputable def WXre (X p : ℝ) : ℝ := Internal.WDeriv fp 1 (by omega) X p
/-- Real nonlinear remainder `Ñ(X, p)`. -/
noncomputable def Nre (X p : ℝ) : ℝ := (evalClamped (wfInv (nlNtilde0 S fp.x) X) p).re
/-- Real nonlinear remainder `M̃(X, p)`. -/
noncomputable def Mre (X p : ℝ) : ℝ := (evalClamped (wfInv (nlMtilde0 S fp.x) X) p).re
/-- Real horizontal derivative `M̃_X(X, p)`. -/
noncomputable def MXre (X p : ℝ) : ℝ :=
  (evalClamped (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x))) X) p).re
/-- Real projection coefficient `c(X) = M₁⁻¹ (∫ φ' Ñ - λ² ∫ φ M̃_X)`. -/
noncomputable def cRe (X : ℝ) : ℝ :=
  S.M1Val⁻¹ * ((S.intPhiDerivCLM (wfInv (nlNtilde0 S fp.x) X)).re -
    S.lam ^ 2 *
      (S.intPhiCLM (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x))) X)).re)
/-- Physical-space wave height function `h(q, p) = H(p; s) + λ² (A(λ q) φ(p) + λ² V(λ q, p))`. -/
noncomputable def h (q p : ℝ) : ℝ :=
  S.H p + S.lam ^ 2 * (A fp (S.lam * q) * S.φ p + S.lam ^ 2 * Vre fp (S.lam * q) p)
/-- Solved-for denominator `D(q, p) = (1 + h_q²) / h_p² = a⁻² - 2 λ² A (φ'/a³) - 2 λ⁴ W`. -/
noncomputable def D (q p : ℝ) : ℝ :=
  1 / S.a p ^ 2 -
    2 * S.lam ^ 2 * A fp (S.lam * q) * (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) -
    2 * S.lam ^ 4 * Wre fp (S.lam * q) p
/-- Horizontal derivative `D_q(q, p)` of `D fp`. -/
noncomputable def Dq (q p : ℝ) : ℝ :=
  -2 * S.lam ^ 3 * A' fp (S.lam * q) * (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) -
    2 * S.lam ^ 5 * WXre fp (S.lam * q) p

@[simp] lemma h_apply (q p : ℝ) :
    h fp q p = S.H p + S.lam ^ 2 * (A fp (S.lam * q) * S.φ p + S.lam ^ 2 * Vre fp (S.lam * q) p) :=
  by unfold h; rfl

end Fields

namespace Internal

section Unpack

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

lemma abs_aTilde_le_norm (X : ℝ) : |aTilde fp X| ≤ S.lam * ‖stateB0 fp.x‖ := by
  simpa only [aTilde, pow_zero, one_mul] using abs_aTildeDeriv_le fp 0 (by omega) X
lemma abs_aTilde'_le_norm (X : ℝ) : |aTilde' fp X| ≤ S.lam * (2 * Real.pi * ‖stateB0 fp.x‖) := by
  simpa only [aTilde', pow_one] using abs_aTildeDeriv_le fp 1 (by omega) X
lemma abs_aTilde''_le_norm (X : ℝ) :
    |aTilde'' fp X| ≤ S.lam * ((2 * Real.pi) ^ 2 * ‖stateB0 fp.x‖) :=
  abs_aTildeDeriv_le fp 2 (by omega) X
lemma abs_aTilde'''_le_norm (X : ℝ) :
    |aTilde''' fp X| ≤ S.lam * ((2 * Real.pi) ^ 3 * ‖stateB0 fp.x‖) :=
  abs_aTildeDeriv_le fp 3 (by omega) X
lemma A_eq (X : ℝ) : A fp X = (S.M1Val / S.K1Val) * kdvSechSq X + aTilde fp X := by unfold A; rfl
lemma A'_eq (X : ℝ) :
    A' fp X = -(S.M1Val / S.K1Val) * (kdvSechSq X * kdvTanh X) + aTilde' fp X := by unfold A'; rfl
lemma A''_eq_val (X : ℝ) :
    A'' fp X = (S.M1Val / S.K1Val) * (kdvSechSq X - (3 / 2) * kdvSechSq X ^ 2) + aTilde'' fp X :=
  by unfold A''; rfl
lemma A'''_eq (X : ℝ) :
    A''' fp X = (S.M1Val / S.K1Val) * (-(kdvSechSq X * kdvTanh X) * (1 - 3 * kdvSechSq X)) +
      aTilde''' fp X := by unfold A'''; rfl
lemma abs_Vre_le_norm (X p : ℝ) : |Vre fp X p| ≤ ‖V0 fp‖ := by
  simpa only [Vre, pow_zero, one_mul] using abs_VDeriv_le fp 0 (by omega) X p
lemma abs_VXre_le_norm (X p : ℝ) : |VXre fp X p| ≤ 2 * Real.pi * ‖V0 fp‖ := by
  simpa only [VXre, pow_one] using abs_VDeriv_le fp 1 (by omega) X p
lemma abs_VXXre_le_norm (X p : ℝ) : |VXXre fp X p| ≤ (2 * Real.pi) ^ 2 * ‖V0 fp‖ :=
  abs_VDeriv_le fp 2 (by omega) X p
lemma abs_Vpre_le_norm (X p : ℝ) : |Vpre fp X p| ≤ ‖stateVp0 fp.x‖ := by
  simpa only [Vpre, pow_zero, one_mul] using abs_VpDeriv_le fp 0 (by omega) X p
lemma abs_VpXre_le_norm (X p : ℝ) : |VpXre fp X p| ≤ 2 * Real.pi * ‖stateVp0 fp.x‖ := by
  simpa only [VpXre, pow_one] using abs_VpDeriv_le fp 1 (by omega) X p
lemma abs_WXre_le_norm (X p : ℝ) : |WXre fp X p| ≤ 2 * Real.pi * ‖W0 fp‖ := by
  simpa only [WXre, pow_one] using abs_WDeriv_le fp 1 (by omega) X p
lemma Dq_eq (q p : ℝ) :
    Dq fp q p =
      -2 * S.lam ^ 3 * A' fp (S.lam * q) * (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) -
        2 * S.lam ^ 5 * WXre fp (S.lam * q) p := by unfold Dq; rfl
lemma Vpre_eq (X p : ℝ) : Vpre fp X p = (evalClamped (wfInv (stateVp0 fp.x) X) p).re := by
  unfold Vpre VpDeriv; rw [wfDeriv_zero, wfInv_embed]
lemma hasDerivAt_A'' (X : ℝ) : HasDerivAt (A'' fp) (A''' fp X) X := by
  have hsq : HasDerivAt (fun t ↦ kdvSechSq t - (3 / 2) * kdvSechSq t ^ 2)
      (-(kdvSechSq X * kdvTanh X) * (1 - 3 * kdvSechSq X)) X := by
    have h1 := hasDerivAt_kdvSechSq X
    exact (h1.sub ((h1.pow 2).const_mul (3 / 2 : ℝ))).congr_deriv (by ring)
  exact (hsq.const_mul (S.M1Val / S.K1Val)).add (hasDerivAt_aTildeDeriv fp 2 (by omega) X)
lemma hasDerivAt_VXXre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VXXre fp t p) (VXXXre fp X p) X := hasDerivAt_VDeriv_X fp 2 (by omega) X hp
lemma hasDerivWithinAt_VXXre_p (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (VXXre fp X) (VpXXre fp X p) (Icc (0 : ℝ) 1) p :=
  hasDerivWithinAt_VDeriv_p fp 2 (by omega) X hp
lemma hasDerivAt_WXre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ WXre fp t p) (WXXre fp X p) X := hasDerivAt_WDeriv_X fp 1 (by omega) X hp
lemma hasDerivWithinAt_WXre_p_re (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (WXre fp X) (WXpRe fp X p) (Icc (0 : ℝ) 1) p := hasDerivWithinAt_WXre_p fp X hp

end Unpack

end Internal

/-! ### Symmetries, Reality, and Complex-to-Real Identities -/

section Symmetries

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

private lemma aTildeDeriv_neg (k : ℕ) (hk : k ≤ 4) (X : ℝ) :
    Internal.aTildeDeriv fp k hk (-X) = (-1 : ℝ) ^ k * Internal.aTildeDeriv fp k hk X := by
  have h1 : wfReflect (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 4) (Internal.stateB0 fp.x))) =
      (-1 : ℂ) ^ k • wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 4) (Internal.stateB0 fp.x)) := by
    rw [wfReflect_wfDeriv, wfReflect_wfEmbed, Internal.b0_reflect fp]
  rw [Internal.aTildeDeriv, Internal.aTildeDeriv, ← wfInv_wfReflect, h1, wfInv_smul, smul_eq_mul,
    show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) from by push_cast; rfl,
    Complex.re_ofReal_mul]; ring

lemma aTilde_neg (X : ℝ) : aTilde fp (-X) = aTilde fp X := by
  simpa only [aTilde, pow_zero, one_mul] using aTildeDeriv_neg fp 0 (by omega) X
lemma aTilde'_neg (X : ℝ) : aTilde' fp (-X) = -aTilde' fp X := by
  simpa only [aTilde', pow_one, neg_one_mul] using aTildeDeriv_neg fp 1 (by omega) X
lemma A_neg (X : ℝ) : A fp (-X) = A fp X := by rw [A, A, kdvSechSq_neg, aTilde_neg]
lemma A'_neg (X : ℝ) : A' fp (-X) = -A' fp X := by
  rw [A', A', kdvSechSq_neg, kdvTanh_neg, aTilde'_neg]; ring
lemma A'_zero : A' fp 0 = 0 := by have h0 := A'_neg fp 0; rw [neg_zero] at h0; linarith
lemma aTilde'_zero : aTilde' fp 0 = 0 := by
  have h0 := aTilde'_neg fp 0; rw [neg_zero] at h0; linarith

private lemma VDeriv_neg (k : ℕ) (hk : k ≤ 3) (X p : ℝ) :
    Internal.VDeriv fp k hk (-X) p = (-1 : ℝ) ^ k * Internal.VDeriv fp k hk X p := by
  have h1 : wfReflect (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (Internal.V0 fp))) =
      (-1 : ℂ) ^ k • wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (Internal.V0 fp)) := by
    rw [wfReflect_wfDeriv, wfReflect_wfEmbed, Internal.V0_reflect fp]
  rw [Internal.VDeriv, Internal.VDeriv, ← wfInv_wfReflect, h1, wfInv_smul, evalClamped_def,
    ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def,
    show (-1 : ℂ) ^ k = (((-1 : ℝ) ^ k : ℝ) : ℂ) from by push_cast; rfl,
    Complex.re_ofReal_mul]

lemma Vre_neg (X p : ℝ) : Vre fp (-X) p = Vre fp X p := by
  simpa only [Vre, pow_zero, one_mul] using VDeriv_neg fp 0 (by omega) X p
lemma VXre_neg (X p : ℝ) : VXre fp (-X) p = -VXre fp X p := by
  simpa only [VXre, pow_one, neg_one_mul] using VDeriv_neg fp 1 (by omega) X p
lemma VXre_zero_X (p : ℝ) : VXre fp 0 p = 0 := by
  have h0 := VXre_neg fp 0 p; rw [neg_zero] at h0; linarith
theorem h_neg (q p : ℝ) : h fp (-q) p = h fp q p := by
  rw [h_apply, h_apply, mul_neg, A_neg, Vre_neg]

private lemma wfInv_b0_eq (X : ℝ) :
    wfInv (Internal.stateB0 fp.x) X = ((wfInv (Internal.stateB0 fp.x) X).re : ℂ) :=
  (wfInv_ofReal_re_of_conj (Internal.b0_conj fp) X).symm

private lemma wfInv_amp0_eq (X : ℝ) : wfInv (amp0 S fp.x) X = (A fp X : ℂ) := by
  rw [amp0_eq, A0W0_eq, wfInv_add, wfInv_smul, wfInv_smul, wfInv_embed, wfInv_kdvSechSqW]
  simp only [zero_mul, Real.exp_zero, one_mul, smul_eq_mul]
  change ((S.M1Val / S.K1Val : ℝ) : ℂ) * (kdvSechSq X : ℂ) +
      (S.lam : ℂ) * wfInv (Internal.stateB0 fp.x) X = _
  rw [wfInv_b0_eq fp X, A, aTilde, Internal.aTildeDeriv, wfDeriv_zero, wfInv_embed]
  push_cast; rfl

private lemma wfInv_ampDeriv0_eq (X : ℝ) : wfInv (ampDeriv0 S fp.x) X = (A' fp X : ℂ) := by
  have h1 : wfInv (wfMulFreq 3 (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4)) X =
      (-(kdvSechSq X * kdvTanh X) : ℂ) := by
    have hd1 := hasDerivAt_wfInv (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4) X
    rw [show wfInv (kdvSechSqW (by norm_num : |(0 : ℝ)| < 1) 4) = fun t ↦ (kdvSechSq t : ℂ) from
      funext fun t ↦ by rw [wfInv_kdvSechSqW]; simp] at hd1
    exact hd1.unique <| by simpa only [Complex.ofReal_neg, Complex.ofReal_mul] using
      (hasDerivAt_kdvSechSq X).ofReal_comp
  have hconj : wfConjReflect complexConjSLM norm_complexConjSLM
      (wfMulFreq 3 (Internal.stateB0 fp.x)) = wfMulFreq 3 (Internal.stateB0 fp.x) := by
    rw [wfConjReflect_wfMulFreq, Internal.b0_conj fp]
  rw [ampDeriv0_eq, A0DerivW0_eq, wfInv_add, wfInv_smul, wfInv_smul, h1]
  change ((S.M1Val / S.K1Val : ℝ) : ℂ) * (-(kdvSechSq X * kdvTanh X) : ℂ) +
      (S.lam : ℂ) * wfInv (wfMulFreq 3 (Internal.stateB0 fp.x)) X = _
  rw [← wfInv_ofReal_re_of_conj hconj X]
  have ha' : (wfInv (wfMulFreq 3 (Internal.stateB0 fp.x)) X).re =
      (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 4) (Internal.stateB0 fp.x))) X).re := by
    congr 1; refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq (Internal.stateB0 fp.x),
      wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 4) (Internal.stateB0 fp.x)),
      wfEmbed_ae_eq (by omega : 0 + 1 ≤ 4) (Internal.stateB0 fp.x)] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, pow_one]
  rw [ha', A', aTilde', Internal.aTildeDeriv]; push_cast; ring

private lemma evalClamped_VDeriv_eq (k : ℕ) (hk : k ≤ 3) (X p : ℝ) :
    evalClamped (wfInv (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (Internal.V0 fp))) X) p =
      (Internal.VDeriv fp k hk X p : ℂ) := by
  have hc : wfConjReflect conjSliceSLM norm_conjSliceSLM
      (wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (Internal.V0 fp))) =
      wfDeriv k 0 (wfEmbed (by omega : 0 + k ≤ 3) (Internal.V0 fp)) := by
    rw [wfConjReflect_wfDeriv, wfConjReflect_wfEmbed, Internal.V0_conj fp]
  exact (evalClamped_wfInv_ofReal_re_of_conj hc X p).symm

private lemma evalClamped_Vp0_eq (X p : ℝ) :
    evalClamped (wfInv (Internal.stateVp0 fp.x) X) p = (Vpre fp X p : ℂ) := by
  simpa only [Vpre, Internal.VpDeriv, wfDeriv_zero, wfInv_embed] using
    (evalClamped_wfInv_ofReal_re_of_conj (Internal.vp0_conj fp) X p).symm

private lemma wfInv_fluxLamVX0_eq (X : ℝ) :
    wfInv (Internal.stateLamVX0 fp.x) X =
      (S.lam : ℂ) • wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (Internal.V0 fp))) X := by
  have h1 := congrArg (fun f ↦ wfInv f X)
    (S.fluxLamVX_embed_eq ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x))
  have hVX0 : Internal.stateLamVX0 fp.x =
      S.fluxLamVX ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x) := fp.hVX0_eq
  rw [← hVX0, wfInv_embed, wfInv_smul, wfInv_sub, wfInv_smul, wfInv_embed] at h1
  simp only [Complex.ofReal_zero, zero_smul, sub_zero] at h1
  rw [h1]; congr 1; refine wfInv_congr_ae ?_ X
  filter_upwards [wfMulFreq_ae_eq (Internal.V0 fp),
    wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (Internal.V0 fp)),
    wfEmbed_ae_eq (by omega : 0 + 1 ≤ 3) (Internal.V0 fp)] with ξ h₁ h₂ h₃
  exact h₁.trans (by rw [h₂, h₃, pow_one])

private lemma evalClamped_up0_eq (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped (wfInv (up0 S fp.x) X) p =
      ((A fp X * derivWithin S.φ (Icc (0 : ℝ) 1) p + S.lam ^ 2 * Vpre fp X p : ℝ) : ℂ) := by
  rw [up0_eq, wfInv_add, wfInv_wfLiftScalar, wfInv_smul, wfInv_amp0_eq fp X]
  change evalClamped ((A fp X : ℂ) • S.phiDerivSlice +
      ((S.lam ^ 2 : ℝ) : ℂ) • wfInv (Internal.stateVp0 fp.x) X) p = _
  simp only [evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, S.phiDerivSlice_apply]
  have hvp := evalClamped_Vp0_eq fp X p
  rw [evalClamped_of_mem _ hp] at hvp; rw [hvp]; push_cast; ring

private lemma evalClamped_uX0_eq (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    evalClamped (wfInv (uX0 S fp.x) X) p =
      ((A' fp X * S.φ p + S.lam ^ 2 * VXre fp X p : ℝ) : ℂ) := by
  rw [uX0_eq, wfInv_add, wfInv_wfLiftScalar, wfInv_smul, wfInv_ampDeriv0_eq fp X]
  change evalClamped ((A' fp X : ℂ) • S.phiSlice +
      (S.lam : ℂ) • wfInv (Internal.stateLamVX0 fp.x) X) p = _
  rw [wfInv_fluxLamVX0_eq fp X]
  simp only [evalClamped_of_mem _ hp, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, S.phiSlice_apply]
  have hvx := evalClamped_VDeriv_eq fp 1 (by omega) X p
  rw [evalClamped_of_mem _ hp] at hvx; rw [hvx, ← VXre]; push_cast; ring

end Symmetries

/-! ### Exact KdV Amplitude ODE `A'' - A + c = 0` -/

section KdVOde

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

lemma aTilde_eq_kdvGreenPhys (X : ℝ) :
    (aTilde fp X : ℂ) = ((S.lam ^ 2 : ℝ) : ℂ) *
      kdvGreenPhys (wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x)) X := by
  have h1 := congrArg (fun f ↦ wfInv f X) fp.hb0_eq
  rw [wfInv_smul, wfInv_kdvGreenW0 fp.hevenR fp.hconsR] at h1
  change wfInv (Internal.stateB0 fp.x) X = _ at h1
  rw [wfInv_b0_eq fp X, smul_eq_mul] at h1
  rw [aTilde, Internal.aTildeDeriv, wfDeriv_zero, wfInv_embed, Complex.ofReal_mul, h1]
  push_cast; ring

lemma hasDerivAt_aTilde (X : ℝ) : HasDerivAt (aTilde fp) (aTilde' fp X) X :=
  Internal.hasDerivAt_aTildeDeriv fp 0 (by omega) X

private lemma hasDerivAt_aTilde' (X : ℝ) : HasDerivAt (aTilde' fp) (aTilde'' fp X) X :=
  Internal.hasDerivAt_aTildeDeriv fp 1 (by omega) X

lemma aTilde''_eq (X : ℝ) :
    aTilde'' fp X = (1 - 3 * kdvSechSq X) * aTilde fp X +
      S.lam ^ 2 * S.M1Val⁻¹ * (wfInv (nlRKdVScaled0 S fp.x) X).re := by
  set R := wfInv (((S.M1Val : ℝ) : ℂ)⁻¹ • nlRKdVScaled0 S fp.x)
  have hR_cont : Continuous R := (contDiff_wfInv _).continuous
  have ha'_eq : ∀ t, (aTilde' fp t : ℂ) =
      ((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhysDeriv R t := fun t ↦ by
    have h1 := (hasDerivAt_aTilde fp t).ofReal_comp
    have h2 : HasDerivAt (fun τ ↦ (aTilde fp τ : ℂ))
        (((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhysDeriv R t) t := by
      rw [show (fun τ ↦ (aTilde fp τ : ℂ)) =
          fun τ ↦ ((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhys R τ from funext (aTilde_eq_kdvGreenPhys fp)]
      exact (hasDerivAt_kdvGreenPhys hR_cont t).const_mul _
    exact h1.unique h2
  have hd2 := (hasDerivAt_aTilde' fp X).ofReal_comp
  have hd2g : HasDerivAt (fun t ↦ (aTilde' fp t : ℂ))
      (((S.lam ^ 2 : ℝ) : ℂ) * (((1 - 3 * kdvSechSq X : ℝ) : ℂ) * kdvGreenPhys R X + R X)) X := by
    rw [show (fun t ↦ (aTilde' fp t : ℂ)) =
        fun t ↦ ((S.lam ^ 2 : ℝ) : ℂ) * kdvGreenPhysDeriv R t from funext ha'_eq]
    exact (hasDerivAt_kdvGreenPhysDeriv hR_cont X).const_mul _
  have hre := congrArg Complex.re (hd2.unique hd2g)
  rw [Complex.ofReal_re, mul_add, mul_left_comm, ← aTilde_eq_kdvGreenPhys fp X] at hre
  have hR_val : R X = ((S.M1Val : ℝ) : ℂ)⁻¹ * wfInv (nlRKdVScaled0 S fp.x) X := by
    dsimp only [R]; rw [wfInv_smul, smul_eq_mul]
  rw [hR_val, ← mul_assoc,
    show ((S.lam ^ 2 : ℝ) : ℂ) * ((S.M1Val : ℝ) : ℂ)⁻¹ =
      ((S.lam ^ 2 * S.M1Val⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.re_ofReal_mul] at hre
  exact hre

lemma hasDerivAt_A (X : ℝ) : HasDerivAt (A fp) (A' fp X) X := by
  refine (((hasDerivAt_kdvSechSq X).const_mul (S.M1Val / S.K1Val)).add
    (hasDerivAt_aTilde fp X)).congr_deriv ?_; rw [A']; ring

lemma hasDerivAt_A'_to_A'' (X : ℝ) : HasDerivAt (A' fp) (A'' fp X) X := by
  have h0 : HasDerivAt (fun t ↦ -(S.M1Val / S.K1Val) * (kdvSechSq t * kdvTanh t))
      ((S.M1Val / S.K1Val) * (kdvSechSq X - (3 / 2) * kdvSechSq X ^ 2)) X :=
    ((hasDerivAt_kdvSechSq_deriv X).const_mul (S.M1Val / S.K1Val)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ by ring)
  exact h0.add (hasDerivAt_aTilde' fp X)

/-- **Exact KdV amplitude ODE**: `A''(X) = A(X) - c(X)` on all of `ℝ`. -/
theorem A''_eq_A_sub_cRe (X : ℝ) : A'' fp X = A fp X - cRe fp X := by
  have hR := congrArg Complex.re (wfInv_nlRKdVScaled0_eq S (Internal.hsmall_lt fp) X)
  rw [Complex.re_ofReal_mul] at hR
  change _ = (-(3 / 2 : ℂ) * (S.K1Val : ℂ) *
      ((S.lam : ℂ) * wfInv (Internal.stateB0 fp.x) X) ^ 2 -
      (S.intPhiDerivCLM (wfInv (nlNtilde0 S fp.x) X) -
        3 / 2 * (S.K1Val : ℂ) * wfInv (amp0 S fp.x) X ^ 2) +
      ((S.lam ^ 2 : ℝ) : ℂ) * S.intPhiCLM (wfInv (wfMulFreq 2 (nlMtilde0 S fp.x)) X)).re at hR
  rw [wfInv_b0_eq fp X, wfInv_amp0_eq fp X] at hR
  have h1 : (-(3 / 2 : ℂ) * (S.K1Val : ℂ) *
      ((S.lam : ℂ) * ((wfInv (Internal.stateB0 fp.x) X).re : ℂ)) ^ 2).re =
      -(3 / 2) * S.K1Val * aTilde fp X ^ 2 := by
    rw [show -(3 / 2 : ℂ) * (S.K1Val : ℂ) *
        ((S.lam : ℂ) * ((wfInv (Internal.stateB0 fp.x) X).re : ℂ)) ^ 2 =
        ((-(3 / 2) * S.K1Val * (S.lam * (wfInv (Internal.stateB0 fp.x) X).re) ^ 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.ofReal_re, aTilde, Internal.aTildeDeriv, wfDeriv_zero, wfInv_embed]
  have h2 : ((3 / 2 : ℂ) * (S.K1Val : ℂ) * (A fp X : ℂ) ^ 2).re =
      (3 / 2) * S.K1Val * A fp X ^ 2 := by
    rw [show (3 / 2 : ℂ) * (S.K1Val : ℂ) * (A fp X : ℂ) ^ 2 =
        (((3 / 2) * S.K1Val * A fp X ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
  have hmx_eq : wfInv (wfMulFreq 2 (nlMtilde0 S fp.x)) X =
      wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x))) X := by
    refine wfInv_congr_ae ?_ X
    filter_upwards [wfMulFreq_ae_eq (nlMtilde0 S fp.x),
      wfDeriv_ae_eq 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x)),
      wfEmbed_ae_eq (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x)] with ξ h₁ h₂ h₃
    rw [h₁, h₂, h₃, pow_one]
  rw [Complex.add_re, Complex.sub_re, Complex.sub_re, h1, h2, Complex.re_ofReal_mul, hmx_eq] at hR
  have hM1 : S.M1Val ≠ 0 := S.hM1Val_pos.ne'; have hK1 : S.K1Val ≠ 0 := S.hK1Val_pos.ne'
  rw [A'', aTilde''_eq fp X, A, cRe]
  have hR' : S.lam ^ 2 * S.M1Val⁻¹ * (wfInv (nlRKdVScaled0 S fp.x) X).re =
      S.M1Val⁻¹ * (-(3 / 2) * S.K1Val * aTilde fp X ^ 2 -
        ((S.intPhiDerivCLM (wfInv (nlNtilde0 S fp.x) X)).re - (3 / 2) * S.K1Val * A fp X ^ 2) +
        S.lam ^ 2 * (S.intPhiCLM (wfInv (wfDeriv 1 0
          (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x))) X)).re) := by
    calc S.lam ^ 2 * S.M1Val⁻¹ * (wfInv (nlRKdVScaled0 S fp.x) X).re
        = S.M1Val⁻¹ * (S.lam ^ 2 * (wfInv (nlRKdVScaled0 S fp.x) X).re) := by ring
      _ = _ := by rw [hR]
  rw [hR', A]; field_simp [hM1, hK1]; ring

lemma hasDerivAt_A' (X : ℝ) : HasDerivAt (A' fp) (A fp X - cRe fp X) X := by
  rw [← A''_eq_A_sub_cRe fp X]; exact hasDerivAt_A'_to_A'' fp X

end KdVOde

/-! ### Exact Strip PDE, Boundary Conditions, and Vertical-Horizontal Calculus -/

section StripPde

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

theorem Vre_zero (X : ℝ) : Vre fp X 0 = 0 := by
  simpa only [Vre, Internal.VDeriv, Internal.V0, wfDeriv_zero, wfInv_embed] using
    PaperLib.WaterWave.StripBackground.evalClamped_resV_zero_re S ⟨le_rfl, by norm_num⟩ zero_ne_one
      (nlNOne0 S fp.x) (nlMTwo0 S fp.x) X

theorem Wre_one (X : ℝ) : Wre fp X 1 = Vre fp X 1 := by
  simpa only [Wre, Vre, Internal.WDeriv, Internal.VDeriv, Internal.W0, Internal.V0,
    wfDeriv_zero, wfInv_embed] using
    PaperLib.WaterWave.StripBackground.evalClamped_resW2_one_re S ⟨le_rfl, by norm_num⟩
      zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x) X

lemma Vpre_eq_aCube (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Vpre fp X p = S.a p ^ 3 * (Wre fp X p + Nre fp X p) := by
  have hfl := congrArg (fun f ↦ (evalClamped (wfInv f X) p).re)
    (fp.hVp0_eq.trans (S.fluxVp_eq_aCube_mul ⟨le_rfl, by norm_num⟩ zero_ne_one _ _))
  rw [wfInv_mapCLM, wfInv_sub, nlNOne0_eq, wfInv_neg, sub_neg_eq_add] at hfl
  simp only [evalClamped_of_mem _ hp, ContinuousLinearMap.mul_apply', ContinuousMap.mul_apply,
    ContinuousMap.add_apply, S.aCubeSlice_apply] at hfl
  rw [Vpre, Internal.VpDeriv, Internal.stateVp0, wfDeriv_zero, wfInv_embed,
    evalClamped_of_mem _ hp, hfl, Complex.re_ofReal_mul, Complex.add_re]
  simp only [Wre, Internal.WDeriv, Internal.W0, Nre, nlNOne0_eq, wfDeriv_zero, wfInv_embed,
    evalClamped_of_mem _ hp]

theorem hasDerivWithinAt_Vre_p (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (Vre fp X) (Vpre fp X p) (Icc (0 : ℝ) 1) p := by
  have hd := PaperLib.WaterWave.StripBackground.hasDerivWithinAt_evalClamped_resV_re S
    ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x) X hp
  have hV : Vre fp X = fun p' ↦ (evalClamped (wfInv (Internal.V0 fp) X) p').re := by
    ext p'; simp [Vre, Internal.VDeriv, Internal.V0, wfDeriv_zero, wfInv_embed]
  have hN : (evalClamped (wfInv (nlNOne0 S fp.x) X) p).re = -Nre fp X p := by
    rw [nlNOne0_eq, wfInv_neg]; rfl
  have hW : (evalClamped (wfInv (S.resW2 ⟨le_rfl, by norm_num⟩ zero_ne_one
      (nlNOne0 S fp.x) (nlMTwo0 S fp.x)) X) p).re = Wre fp X p := by
    simp [Wre, Internal.WDeriv, Internal.W0, wfDeriv_zero, wfInv_embed]
  rw [hV]; refine hd.congr_deriv ?_
  rw [hW, hN, sub_neg_eq_add, Vpre_eq_aCube fp X hp]

lemma Vre_eq_intSlice (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    Vre fp X p = (intSliceCLM p (wfInv (Internal.stateVp0 fp.x) X)).re := by
  have hV_eq : Vre fp X = fun q ↦ (evalClamped (wfInv (Internal.V0 fp) X) q).re := by
    ext q; simp [Vre, Internal.VDeriv, Internal.V0, wfDeriv_zero, wfInv_embed]
  have hVp_eq : Vpre fp X = fun q ↦ (evalClamped (wfInv (Internal.stateVp0 fp.x) X) q).re := by
    ext q; simp [Vpre, Internal.VpDeriv, wfDeriv_zero, wfInv_embed]
  have hcont : ContinuousOn (Vre fp X) (Icc (0 : ℝ) p) := by
    rw [hV_eq]; exact (Complex.continuous_re.comp (continuous_evalClamped _)).continuousOn
  have hdo : ∀ q ∈ Ioo (0 : ℝ) p, HasDerivAt (Vre fp X) (Vpre fp X q) q := fun q hq ↦
    (hasDerivWithinAt_Vre_p fp X ⟨hq.1.le, hq.2.le.trans hp.2⟩).hasDerivAt
      (Icc_mem_nhds hq.1 (hq.2.trans_le hp.2))
  have hi : IntervalIntegrable (Vpre fp X) volume 0 p := by
    rw [hVp_eq]
    exact (Complex.continuous_re.comp (continuous_evalClamped _)).intervalIntegrable 0 p
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hcont hdo hi
  rw [Vre_zero fp X, sub_zero] at hftc
  rw [← hftc, hVp_eq, intSliceCLM_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_evalClamped (wfInv (Internal.stateVp0 fp.x) X)).intervalIntegrable 0 p)]
  rfl

lemma hasDerivAt_Vre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Vre fp t p) (VXre fp X p) X :=
  Internal.hasDerivAt_VDeriv_X fp 0 (by omega) X hp
lemma hasDerivAt_VXre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VXre fp t p) (VXXre fp X p) X :=
  Internal.hasDerivAt_VDeriv_X fp 1 (by omega) X hp
lemma hasDerivAt_Vpre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Vpre fp t p) (VpXre fp X p) X :=
  Internal.hasDerivAt_VpDeriv_X fp 0 (by omega) X hp
lemma hasDerivAt_VpXre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ VpXre fp t p) (Internal.VpXXre fp X p) X :=
  Internal.hasDerivAt_VpDeriv_X fp 1 (by omega) X hp
lemma hasDerivAt_Wre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Wre fp t p) (WXre fp X p) X :=
  Internal.hasDerivAt_WDeriv_X fp 0 (by omega) X hp

lemma hasDerivAt_Mre_X (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ Mre fp t p) (MXre fp X p) X := by
  unfold Mre MXre
  simpa only [wfDeriv_zero, wfInv_embed] using
    hasDerivAt_evalClamped_wfInv_re_wfDeriv (nlMtilde0 S fp.x) 0 (by omega) X hp

lemma hasDerivWithinAt_VXre_p (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (VXre fp X) (VpXre fp X p) (Icc (0 : ℝ) 1) p :=
  Internal.hasDerivWithinAt_VDeriv_p fp 1 (by omega) X hp

lemma VXre_zero_p (X : ℝ) : VXre fp X 0 = 0 := by
  have h1 := hasDerivAt_Vre_X fp X (left_mem_Icc.mpr zero_le_one)
  have h2 : HasDerivAt (fun t ↦ Vre fp t 0) 0 X := by
    rw [show (fun t ↦ Vre fp t 0) = fun _ ↦ (0 : ℝ) from funext (Vre_zero fp)]
    exact hasDerivAt_const X 0
  exact h1.unique h2

lemma VXre_eq_intSlice (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    VXre fp X p =
      (intSliceCLM p (wfInv (wfDeriv 1 0
        (wfEmbed (by omega : 0 + 1 ≤ 3) (Internal.stateVp0 fp.x))) X)).re := by
  have hcont : ContinuousOn (VXre fp X) (Icc (0 : ℝ) p) := by
    change ContinuousOn (fun q ↦ (evalClamped _ q).re) (Icc (0 : ℝ) p)
    exact (Complex.continuous_re.comp (continuous_evalClamped _)).continuousOn
  have hdo : ∀ q ∈ Ioo (0 : ℝ) p, HasDerivAt (VXre fp X) (VpXre fp X q) q := fun q hq ↦
    (hasDerivWithinAt_VXre_p fp X ⟨hq.1.le, hq.2.le.trans hp.2⟩).hasDerivAt
      (Icc_mem_nhds hq.1 (hq.2.trans_le hp.2))
  have hi : IntervalIntegrable (VpXre fp X) volume 0 p := by
    change IntervalIntegrable (fun q ↦ (evalClamped _ q).re) volume 0 p
    exact (Complex.continuous_re.comp (continuous_evalClamped _)).intervalIntegrable 0 p
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp.1 hcont hdo hi
  rw [VXre_zero_p fp X, sub_zero] at hftc
  rw [← hftc, intSliceCLM_apply, ← Complex.reCLM_apply,
    ← Complex.reCLM.intervalIntegral_comp_comm ((continuous_evalClamped _).intervalIntegrable 0 p)]
  rfl

theorem hasDerivWithinAt_Wre_p (X : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (Wre fp X)
      (-(S.lam ^ 2 / S.a p) * VXXre fp X p + S.lam ^ 2 * MXre fp X p +
        cRe fp X * (S.φ p / S.a p)) (Icc (0 : ℝ) 1) p := by
  have hd := PaperLib.WaterWave.StripBackground.hasDerivWithinAt_evalClamped_resW2_re S
    ⟨le_rfl, by norm_num⟩ zero_ne_one (nlNOne0 S fp.x) (nlMTwo0 S fp.x) X hp
  have hW : Wre fp X = fun p' ↦ (evalClamped (wfInv (Internal.W0 fp) X) p').re := by
    ext p'; simp [Wre, Internal.WDeriv, Internal.W0, wfDeriv_zero, wfInv_embed]
  rw [hW]; refine hd.congr_deriv ?_
  have hm2 : wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMTwo0 S fp.x)) =
      -(S.lam : ℂ) • wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMtilde0 S fp.x)) := by
    rw [nlMTwo0_eq, map_smul, map_smul]
  have hc_eq : (((S.M1Val : ℝ) : ℂ)⁻¹ *
      (-S.intPhiDerivCLM (wfInv (nlNOne0 S fp.x) X) +
        (S.lam : ℂ) * S.intPhiCLM
          (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMTwo0 S fp.x))) X))).re =
      cRe fp X := by
    rw [nlNOne0_eq, wfInv_neg, map_neg, neg_neg, hm2, wfInv_smul,
      map_smul, smul_eq_mul, ← mul_assoc,
      show (S.lam : ℂ) * -(S.lam : ℂ) = ((-(S.lam ^ 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofReal_mul, cRe]
    ring
  have hm2x_eq : (evalClamped
      (wfInv (wfDeriv 1 0 (wfEmbed (by omega : 0 + 1 ≤ 3) (nlMTwo0 S fp.x))) X) p).re =
      -S.lam * MXre fp X p := by
    rw [hm2, wfInv_smul, evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def,
      show -(S.lam : ℂ) = ((-S.lam : ℝ) : ℂ) from by push_cast; rfl,
      Complex.re_ofReal_mul, MXre]
  simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, Complex.ofReal_zero, zero_smul]
  rw [hc_eq, hm2x_eq]
  unfold VXXre Internal.VDeriv Internal.V0; ring

end StripPde

/-! ### Height Function Derivatives, Boundary Conditions, and Dubreil--Jacotin PDE -/

section DubreilJacotinPde

variable {S : StripBackground} (fp : WaterWave.GwFixedPoint S)

theorem h_zero (q : ℝ) : h fp q 0 = 0 := by
  rw [h_apply, S.H_eq, laminarHeightProfile_zero, S.hprinc.robin.2.2.1, Vre_zero]; ring

lemma hasDerivAt_h_q (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ h fp q' p)
      (S.lam ^ 3 * (A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p)) q := by
  have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
    simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
  have hA := ((hasDerivAt_A fp (S.lam * q)).comp q hlin).mul_const (S.φ p)
  have hV := ((hasDerivAt_Vre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 2)
  have hfn : (fun q' ↦ h fp q' p) = fun q' ↦
      S.H p + S.lam ^ 2 * (((A fp ∘ (S.lam * ·)) q' * S.φ p) +
        S.lam ^ 2 * ((fun t ↦ Vre fp t p) ∘ (S.lam * ·)) q') :=
    funext fun q' ↦ h_apply fp q' p
  rw [hfn]; exact ((hA.add hV).const_mul (S.lam ^ 2)).const_add (S.H p) |>.congr_deriv (by ring)

lemma stripDerivQ_h (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ (h fp) q p =
      S.lam ^ 3 * (A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p) :=
  (hasDerivAt_h_q fp q hp).deriv

lemma hasDerivWithinAt_h_p (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ h fp q p')
      (S.a p + S.lam ^ 2 * (A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * Vpre fp (S.lam * q) p)) (Icc (0 : ℝ) 1) p := by
  have hH : HasDerivWithinAt S.H (S.a p) (Icc (0 : ℝ) 1) p := by
    rw [S.H_eq, S.a_eq]
    exact hasDerivWithinAt_laminarHeightProfile (S.Ω_eq ▸ S.hΩ_cont) S.hs hp
  exact hH.add (((S.hprinc.robin.hasDerivWithinAt_phi hp |>.const_mul (A fp (S.lam * q))).add
    ((hasDerivWithinAt_Vre_p fp (S.lam * q) hp).const_mul (S.lam ^ 2))).const_mul (S.lam ^ 2))

lemma stripDerivP_h (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP (h fp) q p =
      S.a p + S.lam ^ 2 * (A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * Vpre fp (S.lam * q) p) :=
  (hasDerivWithinAt_h_p fp q hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

/-- Uniform positivity margin `h_p ≥ m₀ / 2` on `ℝ × [0, 1]`. -/
theorem stripDerivP_h_ge (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    S.m₀ / 2 ≤ stripDerivP (h fp) q p := by
  rw [stripDerivP_h fp q hp]
  set up := A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
    S.lam ^ 2 * Vpre fp (S.lam * q) p
  have hup_eq : evalClamped (wfInv (up0 S fp.x) (S.lam * q)) p = (up : ℂ) :=
    evalClamped_up0_eq fp (S.lam * q) hp
  have habs : |S.lam ^ 2 * up| / S.a p ≤ 1 / 2 := by
    have hnorm_a : (S.a p)⁻¹ ≤ ‖S.aInvSlice‖ := by
      have h1 := S.aInvSlice.norm_coe_le_norm ⟨p, hp⟩
      rw [S.aInvSlice_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (S.ha_pos hp)] at h1; exact h1
    have hnorm_u : |S.lam ^ 2 * up| ≤ ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S fp.x‖ := by
      have h1 : ‖evalClamped (wfInv (((S.lam ^ 2 : ℝ) : ℂ) • up0 S fp.x) (S.lam * q)) p‖ ≤
          ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S fp.x‖ :=
        (norm_evalClamped_le _ p).trans (norm_wfInv_le _ _)
      rw [wfInv_smul, show evalClamped (((S.lam ^ 2 : ℝ) : ℂ) • wfInv (up0 S fp.x) (S.lam * q)) p =
          ((S.lam ^ 2 * up : ℝ) : ℂ) by
        rw [evalClamped_def, ContinuousMap.smul_apply, smul_eq_mul, ← evalClamped_def, hup_eq]
        push_cast; rfl, Complex.norm_real, Real.norm_eq_abs] at h1
      exact h1
    calc |S.lam ^ 2 * up| / S.a p = (S.a p)⁻¹ * |S.lam ^ 2 * up| := by rw [div_eq_inv_mul]
      _ ≤ ‖S.aInvSlice‖ * ‖((S.lam ^ 2 : ℝ) : ℂ) • up0 S fp.x‖ :=
          mul_le_mul hnorm_a hnorm_u (abs_nonneg _) (norm_nonneg _)
      _ ≤ 1 / 2 := fp.hsmall
  have hle : |S.lam ^ 2 * up| ≤ S.a p / 2 :=
    ((div_le_iff₀ (S.ha_pos hp)).mp habs).trans_eq (by ring)
  linarith [(abs_le.mp hle).1, S.ha_lo hp]

lemma stripDerivP_h_pos (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    0 < stripDerivP (h fp) q p := lt_of_lt_of_le (half_pos S.hm₀) (stripDerivP_h_ge fp q hp)

lemma hasDerivAt_stripDerivQ_h_q (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ stripDerivQ (h fp) q' p)
      (S.lam ^ 4 * (A'' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXXre fp (S.lam * q) p)) q := by
  rw [show (fun q' ↦ stripDerivQ (h fp) q' p) =
      fun q' ↦ S.lam ^ 3 * (A' fp (S.lam * q') * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q') p) from
    funext fun q' ↦ stripDerivQ_h fp q' hp]
  have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
    simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
  refine (((((hasDerivAt_A'_to_A'' fp (S.lam * q)).comp q hlin).mul_const (S.φ p)).add
    (((hasDerivAt_VXre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 2))).const_mul
    (S.lam ^ 3)).congr_deriv ?_; ring

lemma stripDerivQQ_h (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQQ (h fp) q p =
      S.lam ^ 4 * (A'' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXXre fp (S.lam * q) p) :=
  (hasDerivAt_stripDerivQ_h_q fp q hp).deriv

lemma hasDerivAt_stripDerivP_h_q (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ stripDerivP (h fp) q' p)
      (S.lam ^ 3 * (A' fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * VpXre fp (S.lam * q) p)) q := by
  rw [show (fun q' ↦ stripDerivP (h fp) q' p) =
      fun q' ↦ S.a p + S.lam ^ 2 * (A fp (S.lam * q') * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * Vpre fp (S.lam * q') p) from funext fun q' ↦ stripDerivP_h fp q' hp]
  have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
    simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
  refine ((((((hasDerivAt_A fp (S.lam * q)).comp q hlin).mul_const
    (derivWithin S.φ (Icc (0 : ℝ) 1) p)).add
    (((hasDerivAt_Vpre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 2))).const_mul
    (S.lam ^ 2)).const_add (S.a p)).congr_deriv ?_; ring

lemma stripDerivQP_h (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQP (h fp) q p =
      S.lam ^ 3 * (A' fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
        S.lam ^ 2 * VpXre fp (S.lam * q) p) := (hasDerivAt_stripDerivP_h_q fp q hp).deriv

lemma hasDerivWithinAt_stripDerivQ_h_p (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ stripDerivQ (h fp) q p') (stripDerivQP (h fp) q p)
      (Icc (0 : ℝ) 1) p := by
  rw [stripDerivQP_h fp q hp]
  exact ((((S.hprinc.robin.hasDerivWithinAt_phi hp).const_mul (A' fp (S.lam * q))).add
    ((hasDerivWithinAt_VXre_p fp (S.lam * q) hp).const_mul (S.lam ^ 2))).const_mul
      (S.lam ^ 3)).congr (fun p' hp' ↦ stripDerivQ_h fp q hp') (stripDerivQ_h fp q hp)

/-- Exact real nonlinear identity for `Ñ(X, p)`. -/
lemma Nre_eq (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let up := A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
      S.lam ^ 2 * Vpre fp (S.lam * q) p
    let ux := A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p
    Nre fp (S.lam * q) p =
      (3 * S.a p * up ^ 2 + 2 * S.lam ^ 2 * up ^ 3 + S.lam ^ 2 * S.a p ^ 3 * ux ^ 2) /
        (2 * S.a p ^ 3 * (S.a p + S.lam ^ 2 * up) ^ 2) := by
  intro up ux
  have hc := congrArg Complex.re (evalClamped_nlNtilde0 S (Internal.hsmall_lt fp) (S.lam * q) hp)
  rw [evalClamped_up0_eq fp (S.lam * q) hp, evalClamped_uX0_eq fp (S.lam * q) hp] at hc
  dsimp only [Nre]; rw [hc]
  set num := 3 * S.a p * up ^ 2 + 2 * S.lam ^ 2 * up ^ 3 + S.lam ^ 2 * S.a p ^ 3 * ux ^ 2
  set den := 2 * S.a p ^ 3 * (S.a p + S.lam ^ 2 * up) ^ 2
  rw [show (3 * (S.a p : ℂ) * (up : ℂ) ^ 2 + 2 * ((S.lam ^ 2 : ℝ) : ℂ) * (up : ℂ) ^ 3 +
        ((S.lam ^ 2 : ℝ) : ℂ) * (S.a p : ℂ) ^ 3 * (ux : ℂ) ^ 2) /
      (2 * (S.a p : ℂ) ^ 3 * ((S.a p : ℂ) + ((S.lam ^ 2 : ℝ) : ℂ) * (up : ℂ)) ^ 2) =
      ((num / den : ℝ) : ℂ) from by dsimp only [num, den]; push_cast; rfl, Complex.ofReal_re]

/-- Exact real nonlinear identity for `M̃(X, p)`. -/
lemma Mre_eq (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    let up := A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
      S.lam ^ 2 * Vpre fp (S.lam * q) p
    let ux := A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p
    Mre fp (S.lam * q) p = up * ux / (S.a p * (S.a p + S.lam ^ 2 * up)) := by
  intro up ux
  have hc := congrArg Complex.re (evalClamped_nlMtilde0 S (Internal.hsmall_lt fp) (S.lam * q) hp)
  rw [evalClamped_up0_eq fp (S.lam * q) hp, evalClamped_uX0_eq fp (S.lam * q) hp] at hc
  dsimp only [Mre]; rw [hc, show (up : ℂ) * (ux : ℂ) /
      ((S.a p : ℂ) * ((S.a p : ℂ) + ((S.lam ^ 2 : ℝ) : ℂ) * (up : ℂ))) =
      ((up * ux / (S.a p * (S.a p + S.lam ^ 2 * up)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Exact algebraic Bernoulli-flux identity:
`(1 + h_q²) / (2 h_p²) - 1 / (2 a²) = -λ² A (φ' / a³) - λ⁴ W`. -/
lemma bernoulli_flux_eq (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    (1 + stripDerivQ (h fp) q p ^ 2) / (2 * stripDerivP (h fp) q p ^ 2) - 1 / (2 * S.a p ^ 2) =
      -S.lam ^ 2 * A fp (S.lam * q) * (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) -
        S.lam ^ 4 * Wre fp (S.lam * q) p := by
  set up := A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
    S.lam ^ 2 * Vpre fp (S.lam * q) p
  set ux := A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p
  have ha_ne : S.a p ≠ 0 := S.ha_ne hp
  have hden_ne : S.a p + S.lam ^ 2 * up ≠ 0 := by
    rw [← stripDerivP_h fp q hp]; exact (stripDerivP_h_pos fp q hp).ne'
  have hW : S.lam ^ 4 * Wre fp (S.lam * q) p =
      S.lam ^ 4 * (Vpre fp (S.lam * q) p / S.a p ^ 3 - Nre fp (S.lam * q) p) := by
    rw [Vpre_eq_aCube fp (S.lam * q) hp]; field_simp [ha_ne]; ring
  rw [stripDerivQ_h fp q hp, stripDerivP_h fp q hp, hW, Nre_eq fp q hp]
  have hsplit : S.lam ^ 2 * A fp (S.lam * q) * (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3) +
      S.lam ^ 4 * (Vpre fp (S.lam * q) p / S.a p ^ 3) = S.lam ^ 2 * up / S.a p ^ 3 := by
    dsimp only [up]; field_simp [ha_ne]
  have hgoal : (1 + (S.lam ^ 3 * ux) ^ 2) / (2 * (S.a p + S.lam ^ 2 * up) ^ 2) -
      1 / (2 * S.a p ^ 2) =
      -(S.lam ^ 2 * up / S.a p ^ 3) + S.lam ^ 4 *
        ((3 * S.a p * up ^ 2 + 2 * S.lam ^ 2 * up ^ 3 + S.lam ^ 2 * S.a p ^ 3 * ux ^ 2) /
          (2 * S.a p ^ 3 * (S.a p + S.lam ^ 2 * up) ^ 2)) := by
    field_simp [ha_ne, hden_ne]; ring
  linarith

lemma D_eq_ratio (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    D fp q p = (1 + stripDerivQ (h fp) q p ^ 2) / stripDerivP (h fp) q p ^ 2 := by
  have hb := congrArg (2 * ·) (bernoulli_flux_eq fp q hp)
  have hhp2 : stripDerivP (h fp) q p ^ 2 ≠ 0 := pow_ne_zero 2 (stripDerivP_h_pos fp q hp).ne'
  have ha2 : S.a p ^ 2 ≠ 0 := pow_ne_zero 2 (S.ha_ne hp)
  have h1 : 2 * ((1 + stripDerivQ (h fp) q p ^ 2) / (2 * stripDerivP (h fp) q p ^ 2)) =
      (1 + stripDerivQ (h fp) q p ^ 2) / stripDerivP (h fp) q p ^ 2 := by field_simp [hhp2]
  have h2 : 2 * (1 / (2 * S.a p ^ 2)) = 1 / S.a p ^ 2 := by field_simp [ha2]
  rw [D]; linarith

lemma D_pos (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) : 0 < D fp q p := by
  rw [D_eq_ratio fp q hp]; exact div_pos (by positivity) (sq_pos_of_pos (stripDerivP_h_pos fp q hp))

lemma stripDerivP_h_eq_sqrt (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivP (h fp) q p = Real.sqrt ((1 + stripDerivQ (h fp) q p ^ 2) / D fp q p) := by
  have hnum : 0 < 1 + stripDerivQ (h fp) q p ^ 2 := by positivity
  have hhp : 0 < stripDerivP (h fp) q p := stripDerivP_h_pos fp q hp
  rw [D_eq_ratio fp q hp, show (1 + stripDerivQ (h fp) q p ^ 2) /
      ((1 + stripDerivQ (h fp) q p ^ 2) / stripDerivP (h fp) q p ^ 2) =
      stripDerivP (h fp) q p ^ 2 from by field_simp [hnum.ne', hhp.ne'], Real.sqrt_sq hhp.le]

/-- Exact top Bernoulli boundary condition at `p = 1`. -/
theorem top_bernoulli (q : ℝ) :
    (1 + stripDerivQ (h fp) q 1 ^ 2) / (2 * stripDerivP (h fp) q 1 ^ 2) + h fp q 1 =
      laminarBernoulli (vorticityPrimitive S.ω) S.s := by
  have hp1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hb := bernoulli_flux_eq fp q hp1
  have hrob : derivWithin S.φ (Icc (0 : ℝ) 1) 1 / S.a 1 ^ 3 = S.φ 1 := by
    rw [S.a_eq, S.hprinc.robin.2.2.2.1]
    have ha1 : laminarDerivProfile (vorticityPrimitive S.ω) S.s 1 ≠ 0 := S.a_eq ▸ S.ha_ne hp1
    field_simp [ha1]
  rw [hrob, Wre_one fp (S.lam * q)] at hb
  have hbern : 1 / (2 * S.a 1 ^ 2) + S.H 1 = laminarBernoulli (vorticityPrimitive S.ω) S.s := by
    rw [S.a_eq, S.H_eq, interior_bernoulli_laminarDerivProfile (S.hs.radicand_pos hp1),
      laminarBernoulli_apply, laminarDepth_apply]
  rw [h_apply]; linarith

/-- Exact horizontal-momentum identity `h_q / h_p = λ³ U_X / a - λ⁵ M̃`. -/
lemma ratio_hq_hp_eq (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQ (h fp) q p / stripDerivP (h fp) q p =
      S.lam ^ 3 * (A' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXre fp (S.lam * q) p) / S.a p -
        S.lam ^ 5 * Mre fp (S.lam * q) p := by
  set up := A fp (S.lam * q) * derivWithin S.φ (Icc (0 : ℝ) 1) p +
    S.lam ^ 2 * Vpre fp (S.lam * q) p
  have ha_ne : S.a p ≠ 0 := S.ha_ne hp
  have hden_ne : S.a p + S.lam ^ 2 * up ≠ 0 := by
    rw [← stripDerivP_h fp q hp]; exact (stripDerivP_h_pos fp q hp).ne'
  rw [stripDerivQ_h fp q hp, stripDerivP_h fp q hp, Mre_eq fp q hp]
  dsimp only [up] at hden_ne ⊢; field_simp [ha_ne, hden_ne]; ring

/-- Vertical derivative of `D(q, p)` equals `2 (h_{qq} / h_p - (h_q / h_p²) h_{qp} - ω)`. -/
lemma hasDerivWithinAt_D_p (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ D fp q p')
      (2 * (stripDerivQQ (h fp) q p / stripDerivP (h fp) q p -
        stripDerivQ (h fp) q p / stripDerivP (h fp) q p ^ 2 * stripDerivQP (h fp) q p - S.ω p))
      (Icc (0 : ℝ) 1) p := by
  have hd_a2 : HasDerivWithinAt (fun p' ↦ 1 / S.a p' ^ 2) (-2 * S.ω p) (Icc (0 : ℝ) 1) p := by
    have hΩ := hasDerivWithinAt_vorticityPrimitive_Icc S.hω_cont hp
    have hd_rhs : HasDerivWithinAt (fun p' ↦ S.s ^ 2 - 2 * vorticityPrimitive S.ω p')
        (-2 * S.ω p) (Icc (0 : ℝ) 1) p := by
      simpa using ((hΩ.const_mul 2).const_sub (S.s ^ 2)).congr_deriv (by ring)
    have heq : ∀ p' ∈ Icc (0 : ℝ) 1,
        1 / S.a p' ^ 2 = S.s ^ 2 - 2 * vorticityPrimitive S.ω p' := fun p' hp' ↦ by
      have h1 := interior_bernoulli_laminarDerivProfile (S.hs.radicand_pos hp')
      rw [← S.a_eq] at h1
      have ha2 : S.a p' ^ 2 ≠ 0 := pow_ne_zero 2 (S.ha_ne hp')
      have : 2 * (1 / (2 * S.a p' ^ 2)) = 1 / S.a p' ^ 2 := by field_simp [ha2]
      linarith
    exact hd_rhs.congr heq (heq p hp)
  have hd_rob : HasDerivWithinAt (fun p' ↦ derivWithin S.φ (Icc (0 : ℝ) 1) p' / S.a p' ^ 3)
      (-(S.lam ^ 2) * (S.φ p / S.a p)) (Icc (0 : ℝ) 1) p := by
    rw [S.a_eq]; exact S.hprinc.robin.2.2.2.2 p hp
  have hd_D := (hd_a2.sub (hd_rob.const_mul (2 * S.lam ^ 2 * A fp (S.lam * q)))).sub
    ((hasDerivWithinAt_Wre_p fp (S.lam * q) hp).const_mul (2 * S.lam ^ 4))
  have hq_div_1 : HasDerivAt (fun q' ↦ stripDerivQ (h fp) q' p / stripDerivP (h fp) q' p)
      ((stripDerivQQ (h fp) q p * stripDerivP (h fp) q p -
        stripDerivQ (h fp) q p * stripDerivQP (h fp) q p) / stripDerivP (h fp) q p ^ 2) q := by
    refine ((hasDerivAt_stripDerivQ_h_q fp q hp).div (hasDerivAt_stripDerivP_h_q fp q hp)
      (stripDerivP_h_pos fp q hp).ne').congr_deriv ?_
    rw [stripDerivQQ_h fp q hp, stripDerivQP_h fp q hp]
  have hq_div_2 : HasDerivAt (fun q' ↦ stripDerivQ (h fp) q' p / stripDerivP (h fp) q' p)
      (S.lam ^ 4 * (A'' fp (S.lam * q) * S.φ p + S.lam ^ 2 * VXXre fp (S.lam * q) p) / S.a p -
        S.lam ^ 6 * MXre fp (S.lam * q) p) q := by
    rw [show (fun q' ↦ stripDerivQ (h fp) q' p / stripDerivP (h fp) q' p) =
        fun q' ↦ S.lam ^ 3 * (A' fp (S.lam * q') * S.φ p +
          S.lam ^ 2 * VXre fp (S.lam * q') p) / S.a p - S.lam ^ 5 * Mre fp (S.lam * q') p from
      funext fun q' ↦ ratio_hq_hp_eq fp q' hp]
    have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
      simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
    have h1 := (((hasDerivAt_A'_to_A'' fp (S.lam * q)).comp q hlin).mul_const (S.φ p)).add
      (((hasDerivAt_VXre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 2))
    have h2 := ((hasDerivAt_Mre_X fp (S.lam * q) hp).comp q hlin).const_mul (S.lam ^ 5)
    refine (((h1.const_mul (S.lam ^ 3)).div_const (S.a p)).sub h2).congr_deriv ?_; ring
  refine hd_D.congr_deriv ?_
  have hhp : stripDerivP (h fp) q p ≠ 0 := (stripDerivP_h_pos fp q hp).ne'
  have ha : S.a p ≠ 0 := S.ha_ne hp
  have hdiv_simp : (stripDerivQQ (h fp) q p * stripDerivP (h fp) q p -
      stripDerivQ (h fp) q p * stripDerivQP (h fp) q p) / stripDerivP (h fp) q p ^ 2 =
      stripDerivQQ (h fp) q p / stripDerivP (h fp) q p -
        stripDerivQ (h fp) q p / stripDerivP (h fp) q p ^ 2 * stripDerivQP (h fp) q p := by
    field_simp [hhp]
  rw [← hdiv_simp, hq_div_1.unique hq_div_2, A''_eq_A_sub_cRe fp (S.lam * q)]
  field_simp [ha]; ring

lemma hasDerivAt_D_q (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q' ↦ D fp q' p) (Dq fp q p) q := by
  have hlin : HasDerivAt (fun q' : ℝ ↦ S.lam * q') S.lam q := by
    simpa [mul_one] using (hasDerivAt_id q).const_mul S.lam
  have hd := ((((hasDerivAt_A fp (S.lam * q)).comp q hlin).const_mul (2 * S.lam ^ 2)).mul_const
      (derivWithin S.φ (Icc (0 : ℝ) 1) p / S.a p ^ 3)).const_sub (1 / S.a p ^ 2) |>.sub
    (((hasDerivAt_Wre_X fp (S.lam * q) hp).comp q hlin).const_mul (2 * S.lam ^ 4))
  refine hd.congr_deriv ?_; rw [Dq]; ring

/-- Solved-for algebraic identity for `h_{qp}` obtained by differentiating `h_p² D = 1 + h_q²`
in `q`. -/
lemma stripDerivQP_h_eq_alg (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivQP (h fp) q p =
      (2 * stripDerivQ (h fp) q p * stripDerivQQ (h fp) q p -
        stripDerivP (h fp) q p ^ 2 * Dq fp q p) / (2 * stripDerivP (h fp) q p * D fp q p) := by
  have hfun : (fun q' ↦ stripDerivP (h fp) q' p ^ 2 * D fp q' p) =
      fun q' ↦ 1 + stripDerivQ (h fp) q' p ^ 2 := by
    ext q'; rw [D_eq_ratio fp q' hp]; field_simp [(stripDerivP_h_pos fp q' hp).ne']
  have hd1 : HasDerivAt (fun q' ↦ stripDerivP (h fp) q' p ^ 2 * D fp q' p)
      (2 * stripDerivP (h fp) q p * stripDerivQP (h fp) q p * D fp q p +
        stripDerivP (h fp) q p ^ 2 * Dq fp q p) q := by
    refine (((hasDerivAt_stripDerivP_h_q fp q hp).pow 2).mul
      (hasDerivAt_D_q fp q hp)).congr_deriv ?_
    rw [stripDerivQP_h fp q hp]; simp only [Pi.pow_apply]; ring
  have hd2 : HasDerivAt (fun q' ↦ 1 + stripDerivQ (h fp) q' p ^ 2)
      (2 * stripDerivQ (h fp) q p * stripDerivQQ (h fp) q p) q := by
    refine (((hasDerivAt_stripDerivQ_h_q fp q hp).pow 2).const_add (1 : ℝ)).congr_deriv ?_
    rw [stripDerivQQ_h fp q hp]; ring
  rw [hfun] at hd1
  have heq := hd1.unique hd2
  field_simp [(stripDerivP_h_pos fp q hp).ne', (D_pos fp q hp).ne']; linarith

/-- Exact vertical within-`[0, 1]` derivative of `stripDerivP (h fp)`, yielding
`stripDerivPP (h fp)` explicitly from `(h_p, h_q, h_{qq}, h_{qp}, ω)`. -/
lemma hasDerivWithinAt_stripDerivP_h_p (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun p' ↦ stripDerivP (h fp) q p')
      (stripDerivP (h fp) q p ^ 2 / (1 + stripDerivQ (h fp) q p ^ 2) *
        (2 * (stripDerivQ (h fp) q p / stripDerivP (h fp) q p) * stripDerivQP (h fp) q p -
          stripDerivQQ (h fp) q p + S.ω p * stripDerivP (h fp) q p))
      (Icc (0 : ℝ) 1) p := by
  have hdN : HasDerivWithinAt (fun p' ↦ 1 + stripDerivQ (h fp) q p' ^ 2)
      (2 * stripDerivQ (h fp) q p * stripDerivQP (h fp) q p) (Icc (0 : ℝ) 1) p :=
    (((hasDerivWithinAt_stripDerivQ_h_p fp q hp).pow 2).const_add 1).congr_deriv (by ring)
  have hD_pos : 0 < D fp q p := D_pos fp q hp
  have hratio_pos : 0 < (1 + stripDerivQ (h fp) q p ^ 2) / D fp q p :=
    div_pos (by positivity) hD_pos
  have hd_hp := ((hdN.div (hasDerivWithinAt_D_p fp q hp) hD_pos.ne').sqrt hratio_pos.ne').congr
    (fun p' hp' ↦ stripDerivP_h_eq_sqrt fp q hp') (stripDerivP_h_eq_sqrt fp q hp)
  refine hd_hp.congr_deriv ?_
  have hhp : stripDerivP (h fp) q p ≠ 0 := (stripDerivP_h_pos fp q hp).ne'
  have hN : 1 + stripDerivQ (h fp) q p ^ 2 ≠ 0 := by positivity
  dsimp only [Pi.div_apply]; rw [← stripDerivP_h_eq_sqrt fp q hp, D_eq_ratio fp q hp]
  field_simp [hhp, hN]; ring

lemma stripDerivPP_h (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    stripDerivPP (h fp) q p =
      stripDerivP (h fp) q p ^ 2 / (1 + stripDerivQ (h fp) q p ^ 2) *
        (2 * (stripDerivQ (h fp) q p / stripDerivP (h fp) q p) * stripDerivQP (h fp) q p -
          stripDerivQQ (h fp) q p + S.ω p * stripDerivP (h fp) q p) :=
  (hasDerivWithinAt_stripDerivP_h_p fp q hp).derivWithin (uniqueDiffOn_Icc zero_lt_one p hp)

/-- **Classical Dubreil--Jacotin PDE**: `dubreilJacotinOp S.ω (h fp) q p = 0` on all of
`ℝ × [0, 1]`. -/
theorem dubreilJacotinOp_h_eq_zero (q : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    dubreilJacotinOp S.ω (h fp) q p = 0 := by
  rw [dubreilJacotinOp_apply, stripDerivPP_h fp q hp]
  have hhp : stripDerivP (h fp) q p ≠ 0 := (stripDerivP_h_pos fp q hp).ne'
  have hN : 1 + stripDerivQ (h fp) q p ^ 2 ≠ 0 := by positivity
  field_simp [hhp, hN]; ring

end DubreilJacotinPde

end GwFixedPoint

end PaperLib.WaterWave
