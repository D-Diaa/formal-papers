/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.DualAnnihilator
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.ExponentialBasis
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.Periodization
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.QuotientGroup
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.SmoothPeriodic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Exponential System on $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and Periodization

This module provides the unified entry point for the locally convex harmonic analysis of the
monogenic quotient $\mathbb{R}_{>0}/\gamma^{\mathbb{Z}}$ ($\gamma > 1$), the exponentially
decaying Schwartz space $\mathcal{S}_E(\mathbb{R}_{>0})$, the exponential Schauder basis on
$\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and its strong dual, the monogenic
periodization operator $\Phi_\gamma$, and the annihilator $(\ker \Phi_\gamma)^\perp$.

## Architecture

- `Sec4_2_1P1.QuotientGroup`: multiplicative group `ℝ≥0ˣ`, monogenic subgroup
  `gammaSubgroup γ hγ`, topological group isomorphism
  `posRealQuotEquivAddCircle : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ ≃ₜ+ AddCircle (Real.log γ)`,
  Haar measure `posRealQuotHaar γ hγ`, characters `posRealQuotCharFun γ hγ m`, and the Euler
  differential operator `eulerHomogOp`.
- `Sec4_2_1P1.ExpSchwartz`: the Fréchet space `ExpSchwartzPosReal`
  ($\mathcal{S}_E(\mathbb{R}_{>0})$), generating seminorms `seminorm k N`, Euler operator
  `eulerDerivCLM`, multiplicative dilation `dilateCLM`, smooth compactly supported constructor
  `ofLogCompactSupport`, bounded-derivative multiplication `mulLogBounded`, point evaluation
  `evalCLM`, the concrete log-Gaussian `logGaussian`, and the entire Mellin transform functional
  `mellinCLM s`.
- `Sec4_2_1P1.SmoothPeriodic`: general Schauder-basis predicates (`IsBiorthogonalSystem`,
  `IsTopologicallyFree`, `IsUnconditionalSchauderBasis`, `IsAbsoluteSchauderBasis`) and the
  Fréchet space `SmoothPosRealQuot γ hγ` ($\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$).
- `Sec4_2_1P1.ExponentialBasis`: the exponential system `SmoothPosRealQuot.expBasis γ hγ`,
  Fourier coefficient functionals `SmoothPosRealQuot.fourierCoeffCLM γ hγ`, exact interval
  integral over $[1, \gamma]$, absolute Schauder basis theorem
  (`isAbsoluteSchauderBasis_expBasis`), Köthe isomorphism `fourierSeqEquiv`, nuclearity and
  Montel property, and unconditional Schauder basis of the strong dual
  (`isUnconditionalSchauderBasis_strongDual`).
- `Sec4_2_1P1.Periodization`: uniform exponential-series and geometric tail bounds, monogenic
  periodization `periodizationCLM γ hγ`, commutation with $(t \partial_t)^k$, $\gamma$-dilation
  invariance, smooth $\gamma^{\mathbb{Z}}$-partition of unity `smoothPartitionOfUnity γ hγ`,
  continuous linear right inverse `periodizationSectionCLM γ hγ`, surjectivity and openness of
  `periodizationCLM γ hγ`, Mellin–Fourier intertwining (`fourierCoeffCLM_periodizationCLM`),
  Weil Haar disintegration (`integral_posRealQuotHaar_periodization`), and pointwise Poisson
  summation (`hasSum_poissonSummation_posReal`).
- `Sec4_2_1P1.DualAnnihilator`: strong-dual transpose `periodizationDualCLM γ hγ`, annihilator
  `kerAnnihilator γ hγ`, topological linear isomorphism `periodizationDualEquivAnnihilator`
  (`StrongDual ℂ (SmoothPosRealQuot γ hγ) ≃L[ℂ] kerAnnihilator γ hγ`),
  characterization `mem_kerAnnihilator_iff_dilate_invariant`, and unconditional Schauder basis
  `isUnconditionalSchauderBasis_kerAnnihilator`.

## Main declarations

- `LocallyConvex.exponentialSystem_summary` (Lemma 4.2.1.2 (1)–(3))
- `LocallyConvex.monogenicPeriodization_summary` (Definition 4.2.1.1 & Lemma 4.2.1.5)
- `LocallyConvex.re_periodization_two_logGaussian_one_ge_one`,
  `LocallyConvex.periodizationCLM_two_logGaussian_ne_zero`,
  `LocallyConvex.mellinEvalBasis_two_zero_logGaussian_ne_zero`,
  `LocallyConvex.evalCLM_one_not_mem_kerAnnihilator_two` (concrete non-vacuity and sharpness
  witnesses at $\gamma = 2$)

## Source correspondence

Complete, self-contained formalization of the exponential basis on
$\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$, its strong dual, the monogenic
periodization operator $\Phi_\gamma$ on $\mathcal{S}_E(\mathbb{R}_{>0})$, and the annihilator
$(\ker \Phi_\gamma)^\perp$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace LocallyConvex

open PaperLib.LocallyConvex

/-! ### 1. Consolidated headline theorems -/

/-- **Exponential system on `𝒮(ℝ_{>0}/γ^ℤ)` (Lemma 4.2.1.2 (1)–(3))**:
for every `γ > 1`,
1. `{e_m}_{m : ℤ}` with `e_m([t]) = t^{2πim / log γ}` is an absolute Schauder basis of
   `SmoothPosRealQuot γ hγ` with biorthogonal Fourier coefficient functionals `{a_m}_{m : ℤ}`;
2. `{a_m}_{m : ℤ}` is an unconditional Schauder basis of `StrongDual ℂ (SmoothPosRealQuot γ hγ)`
   with biorthogonal evaluation functionals `{T ↦ T e_m}_{m : ℤ}`;
3. for every `m : ℤ` and `φ : SmoothPosRealQuot γ hγ`,
   `a_m(φ) = (log γ)⁻¹ * ∫ t in 1..γ, φ([t]) * t^{-2πim / log γ} * t⁻¹`. -/
theorem exponentialSystem_summary (γ : ℝ) (hγ : 1 < γ) :
    IsAbsoluteSchauderBasis (SmoothPosRealQuot.expBasis γ hγ)
        (SmoothPosRealQuot.fourierCoeffCLM γ hγ) ∧
      IsUnconditionalSchauderBasis (SmoothPosRealQuot.fourierCoeffCLM γ hγ)
        (SmoothPosRealQuot.evalExpBasisDualCLM γ hγ) ∧
      ∀ (m : ℤ) (φ : SmoothPosRealQuot γ hγ),
        SmoothPosRealQuot.fourierCoeffCLM γ hγ m φ =
          ((Real.log γ)⁻¹ : ℂ) *
            ∫ t in (1 : ℝ)..γ,
              φ.posRealLift t * (t : ℂ) ^ (-(2 * Real.pi * Complex.I * m / Real.log γ)) *
                (t : ℂ)⁻¹ :=
  ⟨SmoothPosRealQuot.isAbsoluteSchauderBasis_expBasis γ hγ,
    SmoothPosRealQuot.isUnconditionalSchauderBasis_strongDual γ hγ,
    fun m φ ↦ SmoothPosRealQuot.fourierCoeffCLM_eq_intervalIntegral γ hγ m φ⟩

/-- **Monogenic periodization `Φ_γ` and its strong-dual annihilator `(ker Φ_γ)^⊥`
(Definition 4.2.1.1 & Lemma 4.2.1.5)**:
for every `γ > 1`,
1. `periodizationCLM γ hγ` is a surjective open continuous linear operator
   `ExpSchwartzPosReal →L[ℂ] SmoothPosRealQuot γ hγ` commuting with `(t ∂_t)^k` and satisfying
   `Φ_γ(f)([t]) = ∑' k : ℤ, f (γ^k * t)`;
2. for every `m : ℤ` and `f : ExpSchwartzPosReal`,
   `a_m(Φ_γ(f)) = (log γ)⁻¹ * mellinCLM (-2πim / log γ) f`;
3. `kerAnnihilator γ hγ` coincides with the `γ`-dilation-invariant continuous functionals on
   `ExpSchwartzPosReal`, is topologically linearly isomorphic to
   `StrongDual ℂ (SmoothPosRealQuot γ hγ)`, and admits the Mellin-evaluation functionals
   `mellinEvalBasis γ hγ` as an unconditional Schauder basis. -/
theorem monogenicPeriodization_summary (γ : ℝ) (hγ : 1 < γ) :
    Function.Surjective (periodizationCLM γ hγ) ∧
      IsOpenMap (periodizationCLM γ hγ) ∧
      (∀ (f : ExpSchwartzPosReal) (t : ℝ≥0ˣ),
        periodizationCLM γ hγ f (QuotientGroup.mk t) =
          ∑' k : ℤ, f (posRealUnit γ (zero_lt_one.trans hγ) ^ k * t)) ∧
      (∀ (f : ExpSchwartzPosReal) (k : ℕ),
        (SmoothPosRealQuot.eulerDeriv^[k]) (periodizationCLM γ hγ f) =
          periodizationCLM γ hγ ((ExpSchwartzPosReal.eulerDeriv^[k]) f)) ∧
      (∀ (m : ℤ) (f : ExpSchwartzPosReal),
        SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizationCLM γ hγ f) =
          ((Real.log γ)⁻¹ : ℂ) *
            ExpSchwartzPosReal.mellinCLM (-(2 * Real.pi * Complex.I * m / Real.log γ)) f) ∧
      (∀ U : StrongDual ℂ ExpSchwartzPosReal,
        U ∈ kerAnnihilator γ hγ ↔
          U.comp (ExpSchwartzPosReal.dilateCLM (posRealUnit γ (zero_lt_one.trans hγ))) = U) ∧
      IsUnconditionalSchauderBasis (mellinEvalBasis γ hγ) (evalPeriodizedExpBasisCLM γ hγ) :=
  ⟨surjective_periodizationCLM γ hγ,
    isOpenMap_periodizationCLM γ hγ,
    fun f t ↦ periodization_mk γ hγ f t,
    fun f k ↦ eulerDeriv_iterate_periodization γ hγ f k,
    fun m f ↦ fourierCoeffCLM_periodizationCLM γ hγ m f,
    fun U ↦ mem_kerAnnihilator_iff_dilate_invariant γ hγ U,
    isUnconditionalSchauderBasis_kerAnnihilator γ hγ⟩

/-! ### 2. Concrete non-vacuity and sharpness witnesses at $\gamma = 2$ -/

section ConcreteWitnesses

/-- Non-vacuity witness: at `γ = 2`, the real part of the periodized log-Gaussian at `[1]` is at
least `1`. -/
theorem re_periodization_two_logGaussian_one_ge_one :
    1 ≤ (periodizationCLM 2 (by norm_num) ExpSchwartzPosReal.logGaussian 1).re := by
  have h1 : (1 : ℝ≥0ˣ ⧸ gammaSubgroup 2 (by norm_num)) = QuotientGroup.mk (1 : ℝ≥0ˣ) := rfl
  rw [h1, periodizationCLM_apply, periodization_mk]
  have hsum := summable_iteratedDeriv_logPullback_shift 2 (by norm_num)
    ExpSchwartzPosReal.logGaussian 0 0
  simp only [iteratedDeriv_zero, zero_add] at hsum
  have hsum_mk : Summable fun k : ℤ ↦
      ExpSchwartzPosReal.logGaussian (posRealUnit 2 (by norm_num) ^ k * 1) := by
    refine hsum.congr fun k ↦ ?_
    rw [ExpSchwartzPosReal.logPullback_def, mul_one]
    congr 1
    apply Units.ext
    apply NNReal.eq
    simp only [coe_expPosReal, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow, coe_posRealUnit]
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  have hre : (∑' k : ℤ,
      ExpSchwartzPosReal.logGaussian (posRealUnit 2 (by norm_num) ^ k * 1)).re =
      ∑' k : ℤ,
        (ExpSchwartzPosReal.logGaussian (posRealUnit 2 (by norm_num) ^ k * 1)).re :=
    Complex.reCLM.map_tsum hsum_mk
  rw [hre]
  have hsum_re : Summable fun k : ℤ ↦
      (ExpSchwartzPosReal.logGaussian (posRealUnit 2 (by norm_num) ^ k * 1)).re :=
    (Complex.reCLM.hasSum hsum_mk.hasSum).summable
  have hge := hsum_re.le_tsum (0 : ℤ)
    (fun k _ ↦ (ExpSchwartzPosReal.re_logGaussian_pos _).le)
  have hzero : (ExpSchwartzPosReal.logGaussian (posRealUnit 2 (by norm_num) ^ (0 : ℤ) * 1)).re =
      1 := by
    rw [zpow_zero, one_mul, ExpSchwartzPosReal.logGaussian_one, Complex.one_re]
  linarith

/-- Non-vacuity witness: `periodizationCLM 2 _ ExpSchwartzPosReal.logGaussian ≠ 0`. -/
theorem periodizationCLM_two_logGaussian_ne_zero :
    periodizationCLM 2 (by norm_num) ExpSchwartzPosReal.logGaussian ≠ 0 := fun h ↦ by
  have hge := re_periodization_two_logGaussian_one_ge_one
  have h0 : periodizationCLM 2 (by norm_num) ExpSchwartzPosReal.logGaussian 1 = 0 := by
    rw [h, SmoothPosRealQuot.zero_apply]
  rw [h0, Complex.zero_re] at hge
  linarith

/-- Non-vacuity witness: the `0`-th basis distribution `mellinEvalBasis 2 _ 0` evaluates strictly
non-trivially on `ExpSchwartzPosReal.logGaussian` (its value is `√π / log 2`). -/
theorem mellinEvalBasis_two_zero_logGaussian_ne_zero :
    (mellinEvalBasis 2 (by norm_num) 0 : StrongDual ℂ ExpSchwartzPosReal)
      ExpSchwartzPosReal.logGaussian ≠ 0 := by
  rw [mellinEvalBasis_apply]
  simp only [Int.cast_zero, mul_zero, zero_div, neg_zero, ExpSchwartzPosReal.mellinCLM_apply,
    ExpSchwartzPosReal.mellin_eq_integral_logPullback]
  have hlog_ne : ((Real.log (2 : ℝ))⁻¹ : ℂ) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne')
  have hint_eq : (∫ u : ℝ, Complex.exp (0 * (u : ℂ)) *
      ExpSchwartzPosReal.logGaussian.logPullback u) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hfun : (fun u : ℝ ↦ Complex.exp (0 * (u : ℂ)) *
        ExpSchwartzPosReal.logGaussian.logPullback u) =
        fun u : ℝ ↦ Complex.ofRealCLM (Real.exp (-(1 : ℝ) * u ^ 2)) := funext fun u ↦ by
      rw [zero_mul, Complex.exp_zero, one_mul, ExpSchwartzPosReal.logPullback_def,
        ExpSchwartzPosReal.logGaussian_eq_ofReal_exp, logPosReal_expPosReal, neg_one_mul]
      rfl
    rw [hfun]
    have hint_real : Integrable (fun u : ℝ ↦ Real.exp (-(1 : ℝ) * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    rw [Complex.ofRealCLM.integral_comp_comm hint_real, integral_gaussian 1, div_one]
    rfl
  rw [hint_eq]
  have hsqrt_ne : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact mul_ne_zero hlog_ne hsqrt_ne

/-- Sharpness counterexample: point evaluation `ExpSchwartzPosReal.evalCLM 1` does not belong to
`kerAnnihilator 2 _`, demonstrating that `kerAnnihilator 2 _` is a proper closed subspace of
`StrongDual ℂ ExpSchwartzPosReal`. -/
theorem evalCLM_one_not_mem_kerAnnihilator_two :
    ExpSchwartzPosReal.evalCLM 1 ∉ kerAnnihilator 2 (by norm_num) := by
  intro hmem
  let f : ExpSchwartzPosReal :=
    ExpSchwartzPosReal.dilateCLM (posRealUnit 2 (by norm_num)) ExpSchwartzPosReal.logGaussian -
      ExpSchwartzPosReal.logGaussian
  have hker : periodizationCLM 2 (by norm_num) f = 0 := by
    dsimp only [f]
    rw [map_sub, periodizationCLM_dilateCLM_gamma, sub_self]
  have hzero := hmem f hker
  rw [ExpSchwartzPosReal.evalCLM_apply] at hzero
  have hval : f 1 = (Real.exp (-(Real.log 2) ^ 2) : ℂ) - 1 := by
    change ExpSchwartzPosReal.dilateCLM (posRealUnit 2 (by norm_num))
        ExpSchwartzPosReal.logGaussian 1 - ExpSchwartzPosReal.logGaussian 1 = _
    rw [ExpSchwartzPosReal.dilateCLM_apply, mul_one, ExpSchwartzPosReal.logGaussian_one,
      ExpSchwartzPosReal.logGaussian_eq_ofReal_exp, logPosReal_def, coe_posRealUnit]
  rw [hval] at hzero
  have hre := congrArg Complex.re hzero
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.zero_re] at hre
  have hlt : Real.exp (-(Real.log 2) ^ 2) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  linarith

end ConcreteWitnesses

end LocallyConvex
