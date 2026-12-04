/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_1P1.SmoothPeriodic
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.FrechetBasis
public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.LocallyConvex.Montel
public import Mathlib.Analysis.LocallyConvex.StrongTopology

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.LocallyConvex.WithSeminorms

/-!
# Exponential Basis and Strong Dual of $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$

This module establishes the spectral and functional-analytic properties of the exponential system
$\{e_m\}_{m \in \mathbb{Z}}$ on $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$:

- `SmoothPosRealQuot.expBasis γ hγ m` ($e_m([t]) = t^{2\pi i m / \log \gamma}$) and Fourier
  coefficient functionals `SmoothPosRealQuot.fourierCoeffCLM γ hγ m` defined against
  `posRealQuotHaar γ hγ`.
- Exact interval-integral formula over $[1, \gamma]$ against $dt/t$
  (`fourierCoeffCLM_eq_intervalIntegral`).
- Biorthogonality, topological freeness, integration by parts, rapid decay, explicit
  uniform partial-sum estimates, and the absolute Schauder basis theorem
  (`isAbsoluteSchauderBasis_expBasis`).
- Canonical topological linear isomorphism with rapidly decreasing bilateral sequences
  `fourierSeqEquiv : SmoothPosRealQuot γ hγ ≃L[ℂ] KotheSeqSpace ℂ rapidlyDecreasingMatrix 1`,
  nuclearity (`isNuclearSpace`), Montel property (`instMontelSpace`), and the unconditional
  Schauder basis of the strong dual `StrongDual ℂ (SmoothPosRealQuot γ hγ)`
  (`isUnconditionalSchauderBasis_strongDual`).

## Main declarations

- `LocallyConvex.SmoothPosRealQuot.expBasis`,
  `LocallyConvex.SmoothPosRealQuot.fourierCoeffCLM`,
  `LocallyConvex.SmoothPosRealQuot.fourierCoeffCLM_eq_intervalIntegral`,
  `LocallyConvex.SmoothPosRealQuot.biorthogonal_expBasis_fourierCoeff`,
  `LocallyConvex.SmoothPosRealQuot.isTopologicallyFree_expBasis`,
  `LocallyConvex.SmoothPosRealQuot.pow_mul_norm_fourierCoeffCLM_le`,
  `LocallyConvex.SmoothPosRealQuot.norm_sum_fourierCoeff_eulerDeriv_expBasis_le`,
  `LocallyConvex.SmoothPosRealQuot.isAbsoluteSchauderBasis_expBasis`,
  `LocallyConvex.SmoothPosRealQuot.fourierSeqEquiv`,
  `LocallyConvex.SmoothPosRealQuot.isNuclearSpace`,
  `LocallyConvex.SmoothPosRealQuot.instMontelSpace`,
  `LocallyConvex.SmoothPosRealQuot.evalExpBasisDualCLM`,
  `LocallyConvex.SmoothPosRealQuot.isUnconditionalSchauderBasis_strongDual`

## Source correspondence

Formalizes the exponential system $\{e_m\}_{m \in \mathbb{Z}}$ on
$\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$ and its biorthogonal strong-dual basis
$\{a_m\}_{m \in \mathbb{Z}}$, including absolute Schauder convergence, interval integration over
$[1, \gamma]$, rapid decay / identification with $s(\mathbb{Z})$, nuclearity, and unconditional
convergence in $\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})'_\beta$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology UniformSpace
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace LocallyConvex

open PaperLib.LocallyConvex

namespace SmoothPosRealQuot

open PaperLib.LocallyConvex.SmoothPosRealQuot

/-! ### 1. The exponential system $\{e_m\}$ and Fourier functionals $\{a_m\}$ -/

section ExponentialSystem

variable (γ : ℝ) (hγ : 1 < γ)

/-- The `m`-th exponential basis function `e_m([t]) = t^{2πim / log γ}` in
`SmoothPosRealQuot γ hγ`. -/
noncomputable def expBasis (m : ℤ) : SmoothPosRealQuot γ hγ where
  toFun g := posRealQuotCharFun γ hγ m g
  smooth' := by
    have h : (fun u : ℝ ↦ posRealQuotCharFun γ hγ m (QuotientGroup.mk (expPosReal u))) =
        fun u : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * m / Real.log γ) * u) := by
      funext u
      rw [posRealQuotCharFun_mk_expPosReal]
      congr 1
      ring
    rw [h]
    exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

@[simp]
theorem expBasis_apply (m : ℤ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    expBasis γ hγ m g = posRealQuotCharFun γ hγ m g := rfl

theorem expBasis_mk (m : ℤ) (t : ℝ≥0ˣ) :
    expBasis γ hγ m (QuotientGroup.mk t) =
      (((t : ℝ≥0) : ℝ) : ℂ) ^ (2 * Real.pi * Complex.I * m / Real.log γ) :=
  posRealQuotCharFun_mk γ hγ m t

theorem logPullback_expBasis (m : ℤ) (u : ℝ) :
    (expBasis γ hγ m).logPullback u =
      Complex.exp ((2 * Real.pi * Complex.I * m / Real.log γ) * u) := by
  rw [logPullback_def, expBasis_apply, posRealQuotCharFun_mk_expPosReal]
  congr 1
  ring

theorem eulerDeriv_expBasis (m : ℤ) :
    eulerDeriv (expBasis γ hγ m) =
      (2 * Real.pi * Complex.I * m / Real.log γ) • expBasis γ hγ m := by
  apply ext_logPullback
  rw [logPullback_eulerDeriv]
  funext u
  rw [logPullback_smul]
  have hfun : (expBasis γ hγ m).logPullback =
      fun v : ℝ ↦ Complex.exp ((2 * Real.pi * Complex.I * m / Real.log γ) * (v : ℂ)) :=
    funext fun v ↦ logPullback_expBasis γ hγ m v
  rw [hfun]
  have hlin : HasDerivAt (fun v : ℝ ↦ (2 * Real.pi * Complex.I * m / Real.log γ) * (v : ℂ))
      (2 * Real.pi * Complex.I * m / Real.log γ) u := by
    have h1 : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
    simpa using h1.const_mul (2 * Real.pi * Complex.I * m / Real.log γ)
  have hexp := hlin.cexp
  rw [hexp.deriv, mul_comm]

theorem eulerDeriv_iterate_expBasis (m : ℤ) (k : ℕ) :
    (eulerDeriv^[k]) (expBasis γ hγ m) =
      (2 * Real.pi * Complex.I * m / Real.log γ) ^ k • expBasis γ hγ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    have hsmul := map_smul (eulerDerivCLM γ hγ)
      ((2 * Real.pi * Complex.I * m / Real.log γ) ^ k) (expBasis γ hγ m)
    simp only [eulerDerivCLM_apply] at hsmul
    rw [hsmul, eulerDeriv_expBasis, smul_smul, pow_succ]

/-- Exact formula for the `k`-th seminorm of `expBasis γ hγ m`:
`q_k(e_m) = (2π |m| / log γ)^k`. -/
theorem seminorm_expBasis (m : ℤ) (k : ℕ) :
    seminorm γ hγ k (expBasis γ hγ m) = (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hnorm_c : ‖(2 * Real.pi * Complex.I * m / Real.log γ : ℂ)‖ =
      2 * Real.pi * (|m| : ℝ) / Real.log γ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg hlog.le]
  have hiter : ∀ u : ℝ, ‖iteratedDeriv k (expBasis γ hγ m).logPullback u‖ =
      (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k := fun u ↦ by
    rw [← logPullback_eulerDeriv_iterate, eulerDeriv_iterate_expBasis, logPullback_smul,
      norm_mul, norm_pow, hnorm_c]
    have h1 : ‖(expBasis γ hγ m).logPullback u‖ = 1 := by
      rw [logPullback_def, expBasis_apply]
      exact norm_posRealQuotCharFun γ hγ m _
    rw [h1, mul_one]
  refine le_antisymm
    (seminorm_le_bound k (expBasis γ hγ m) (by positivity) fun u ↦ (hiter u).le) ?_
  have h0 := norm_iteratedDeriv_logPullback_le_seminorm k (expBasis γ hγ m) 0
  rwa [hiter 0] at h0

/-- The `m`-th Fourier coefficient functional `a_m(φ) = (log γ)⁻¹ ∫ φ(g) conj(χ_m(g)) dμ_γ(g)`
as an element of the strong dual `StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
noncomputable def fourierCoeffCLM (m : ℤ) : StrongDual ℂ (SmoothPosRealQuot γ hγ) :=
  let L : SmoothPosRealQuot γ hγ →ₗ[ℂ] ℂ :=
    { toFun := fun φ ↦
        ((Real.log γ)⁻¹ : ℂ) *
          ∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaar γ hγ
      map_add' := fun φ ψ ↦ by
        have hφ : Integrable (fun g ↦ φ g * star (posRealQuotCharFun γ hγ m g))
            (posRealQuotHaar γ hγ) :=
          (φ.continuous.mul
            (continuous_star.comp (continuous_posRealQuotCharFun γ hγ m)))
              |>.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hψ : Integrable (fun g ↦ ψ g * star (posRealQuotCharFun γ hγ m g))
            (posRealQuotHaar γ hγ) :=
          (ψ.continuous.mul
            (continuous_star.comp (continuous_posRealQuotCharFun γ hγ m)))
              |>.integrable_of_hasCompactSupport (.of_compactSpace _)
        simp only [add_apply, add_mul, integral_add hφ hψ, mul_add]
      map_smul' := fun c φ ↦ by
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
        ring }
  { toLinearMap := L
    cont := WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms γ hγ) L <| by
      refine ⟨{0}, 1, fun φ ↦ ?_⟩
      change ‖L φ‖ ≤ (1 : ℝ≥0) * (Finset.sup {0} (seminorm γ hγ)) φ
      rw [Finset.sup_singleton, NNReal.coe_one, one_mul]
      have hprob : L φ =
          ∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaarProb γ hγ := by
        dsimp only [L]
        rw [integral_posRealQuotHaarProb_eq_inv_log_smul, Complex.real_smul, Complex.ofReal_inv]
        rfl
      rw [hprob]
      calc ‖∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaarProb γ hγ‖
          ≤ ∫ g, ‖φ g * star (posRealQuotCharFun γ hγ m g)‖ ∂posRealQuotHaarProb γ hγ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _g, seminorm γ hγ 0 φ ∂posRealQuotHaarProb γ hγ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (.of_forall fun g ↦ ?_)
            dsimp only
            rw [norm_mul, norm_star, norm_posRealQuotCharFun, mul_one]
            exact norm_apply_le_seminorm_zero φ g
        _ = seminorm γ hγ 0 φ := by simp }

theorem fourierCoeffCLM_apply (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m φ =
      ((Real.log γ)⁻¹ : ℂ) *
        ∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaar γ hγ := rfl

theorem norm_fourierCoeffCLM_le (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    ‖fourierCoeffCLM γ hγ m φ‖ ≤ seminorm γ hγ 0 φ := by
  have hprob : fourierCoeffCLM γ hγ m φ =
      ∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaarProb γ hγ := by
    rw [fourierCoeffCLM_apply, integral_posRealQuotHaarProb_eq_inv_log_smul, Complex.real_smul,
      Complex.ofReal_inv]
  rw [hprob]
  calc ‖∫ g, φ g * star (posRealQuotCharFun γ hγ m g) ∂posRealQuotHaarProb γ hγ‖
      ≤ ∫ g, ‖φ g * star (posRealQuotCharFun γ hγ m g)‖ ∂posRealQuotHaarProb γ hγ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _g, seminorm γ hγ 0 φ ∂posRealQuotHaarProb γ hγ := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (.of_forall fun g ↦ ?_)
        dsimp only
        rw [norm_mul, norm_star, norm_posRealQuotCharFun, mul_one]
        exact norm_apply_le_seminorm_zero φ g
    _ = seminorm γ hγ 0 φ := by simp

/-- Identification of `fourierCoeffCLM γ hγ m φ` with Mathlib's `fourierCoeff φ.toAddCircle m`. -/
theorem fourierCoeffCLM_eq_fourierCoeff (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    let _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
    fourierCoeffCLM γ hγ m φ = fourierCoeff (T := Real.log γ) (⇑φ.toAddCircle) m := by
  dsimp only
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  rw [fourierCoeffCLM_apply, ← Complex.ofReal_inv, ← Complex.real_smul,
    ← integral_posRealQuotHaarProb_eq_inv_log_smul,
    integral_posRealQuotHaarProb_eq_haarAddCircle, fourierCoeff]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [star_posRealQuotCharFun, posRealQuotCharFun_eq_fourier, Homeomorph.apply_symm_apply,
    posRealQuotHomeomorphAddCircle_symm_mk, ← logPullback_def, ← toAddCircle_coe,
    smul_eq_mul, mul_comm]

/-- **Interval-integral formula (Lemma 4.2.1.2 (3))**: for every `m : ℤ` and
`φ : SmoothPosRealQuot γ hγ`,
`a_m(φ) = (log γ)⁻¹ ∫_1^γ φ(t) t^{-2πim / log γ} dt / t`. -/
theorem fourierCoeffCLM_eq_intervalIntegral (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m φ =
      ((Real.log γ)⁻¹ : ℂ) *
        ∫ t in (1 : ℝ)..γ,
          φ.posRealLift t * (t : ℂ) ^ (-(2 * Real.pi * Complex.I * m / Real.log γ)) *
            (t : ℂ)⁻¹ := by
  rw [fourierCoeffCLM_apply]
  congr 1
  have hint := integral_posRealQuotHaar_eq_intervalIntegral_Icc γ hγ
    (f := fun g ↦ φ g * star (posRealQuotCharFun γ hγ m g))
    (F := fun t ↦ φ.posRealLift t * (t : ℂ) ^ (-(2 * Real.pi * Complex.I * m / Real.log γ)))
    (fun t ht _ ↦ by
      rw [posRealLift_of_pos φ ht, star_posRealQuotCharFun, posRealQuotCharFun_mk,
        coe_posRealUnit]
      congr 2
      push_cast
      ring)
  rw [hint]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_inv]
  ring

/-- Biorthogonality of `{expBasis γ hγ m}` and `{fourierCoeffCLM γ hγ m}`. -/
theorem biorthogonal_expBasis_fourierCoeff :
    IsBiorthogonalSystem (expBasis γ hγ) (fourierCoeffCLM γ hγ) := by
  intro m k
  have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
  rw [fourierCoeffCLM_eq_fourierCoeff]
  have hfun : (⇑(expBasis γ hγ k).toAddCircle) = ⇑(fourier (T := Real.log γ) k) := by
    funext x
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [toAddCircle_coe, logPullback_expBasis, fourier_coe_apply]
    congr 1
    ring
  rw [hfun, fourierCoeff_fourier]
  by_cases hmk : m = k
  · subst hmk; simp
  · simp [hmk]

/-- `{expBasis γ hγ m}` is topologically free in `SmoothPosRealQuot γ hγ`. -/
theorem isTopologicallyFree_expBasis : IsTopologicallyFree ℂ (expBasis γ hγ) :=
  (biorthogonal_expBasis_fourierCoeff γ hγ).isTopologicallyFree

/-- Integration by parts for Fourier coefficients under `eulerDeriv`:
`a_m(t ∂_t φ) = (2πim / log γ) a_m(φ)`. -/
theorem fourierCoeffCLM_eulerDeriv (m : ℤ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m (eulerDeriv φ) =
      (2 * Real.pi * Complex.I * m / Real.log γ) * fourierCoeffCLM γ hγ m φ := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have _ : Fact (0 < Real.log γ) := ⟨hlog⟩
  have hcoeff_eq : ∀ ψ : SmoothPosRealQuot γ hγ,
      fourierCoeffCLM γ hγ m ψ = fourierCoeffOn hlog ψ.logPullback m := fun ψ ↦ by
    rw [fourierCoeffCLM_eq_fourierCoeff, fourierCoeff_eq_intervalIntegral _ _ 0,
      fourierCoeffOn_eq_integral]
    simp only [zero_add, sub_zero]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp [toAddCircle_coe]
  rw [hcoeff_eq (eulerDeriv φ), hcoeff_eq φ]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul]
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, neg_zero, fourier_zero, one_smul, logPullback_eulerDeriv]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ ↦ (φ.contDiff_logPullback.differentiable (by simp) u).hasDerivAt)
      ((φ.contDiff_logPullback.continuous_deriv (by simp)).intervalIntegrable 0 (Real.log γ))
    rw [hftc, show φ.logPullback (Real.log γ) = φ.logPullback 0 by
      simpa using φ.logPullback_periodic 0, sub_self, smul_zero]
  · have hibp := fourierCoeffOn_of_hasDerivAt hlog hm
      (f := φ.logPullback) (f' := deriv φ.logPullback)
      (fun u _ ↦ (φ.contDiff_logPullback.differentiable (by simp) u).hasDerivAt)
      ((φ.contDiff_logPullback.continuous_deriv (by simp)).intervalIntegrable 0 (Real.log γ))
    rw [show φ.logPullback (Real.log γ) = φ.logPullback 0 by
      simpa using φ.logPullback_periodic 0, sub_self, mul_zero, zero_sub, Complex.ofReal_zero,
      sub_zero] at hibp
    rw [logPullback_eulerDeriv]
    have hden : (-2 * Real.pi * Complex.I * (m : ℂ)) ≠ 0 := by
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      simp [hm', hpi, Complex.I_ne_zero]
    have hlogC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog.ne'
    calc fourierCoeffOn hlog (deriv φ.logPullback) m
        = (2 * Real.pi * Complex.I * m / Real.log γ) *
            (1 / (-2 * Real.pi * Complex.I * m) *
              (-(Real.log γ * fourierCoeffOn hlog (deriv φ.logPullback) m))) := by
            field_simp [hden, hlogC]
      _ = (2 * Real.pi * Complex.I * m / Real.log γ) * fourierCoeffOn hlog φ.logPullback m := by
            rw [← hibp]

theorem fourierCoeffCLM_eulerDeriv_iterate (m : ℤ) (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    fourierCoeffCLM γ hγ m (eulerDeriv^[k] φ) =
      (2 * Real.pi * Complex.I * m / Real.log γ) ^ k * fourierCoeffCLM γ hγ m φ := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (eulerDeriv φ), fourierCoeffCLM_eulerDeriv, pow_succ]
    ring

/-- Rapid-decay seminorm inequality for Fourier coefficients:
`(2π |m| / log γ)^k * ‖a_m(φ)‖ ≤ q_k(φ)`. -/
theorem pow_mul_norm_fourierCoeffCLM_le (m : ℤ) (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k * ‖fourierCoeffCLM γ hγ m φ‖ ≤
      seminorm γ hγ k φ := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  have hnorm_c : ‖(2 * Real.pi * Complex.I * m / Real.log γ : ℂ)‖ =
      2 * Real.pi * (|m| : ℝ) / Real.log γ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg hlog.le]
  have hsem : seminorm γ hγ 0 (eulerDeriv^[k] φ) = seminorm γ hγ k φ := by
    induction k generalizing φ with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, ih (eulerDeriv φ), seminorm_eulerDeriv]
  calc (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k * ‖fourierCoeffCLM γ hγ m φ‖
      = ‖(2 * Real.pi * Complex.I * m / Real.log γ) ^ k * fourierCoeffCLM γ hγ m φ‖ := by
        rw [norm_mul, norm_pow, hnorm_c]
    _ = ‖fourierCoeffCLM γ hγ m (eulerDeriv^[k] φ)‖ := by
        rw [fourierCoeffCLM_eulerDeriv_iterate]
    _ ≤ seminorm γ hγ 0 (eulerDeriv^[k] φ) := norm_fourierCoeffCLM_le γ hγ m _
    _ = seminorm γ hγ k φ := hsem

/-- Explicit partial-sum estimate `(4.2.1.7)`:
`‖∑_{|m| ≤ M} a_m(φ) (t ∂_t)^k e_m(g)‖ ≤ (2π / log γ)^k ∑_{|m| ≤ M} ‖a_m(φ)‖ |m|^k`. -/
theorem norm_sum_fourierCoeff_eulerDeriv_expBasis_le (φ : SmoothPosRealQuot γ hγ)
    (k M : ℕ) (g : ℝ≥0ˣ ⧸ gammaSubgroup γ hγ) :
    ‖∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        fourierCoeffCLM γ hγ m φ * (eulerDeriv^[k] (expBasis γ hγ m)) g‖ ≤
      (2 * Real.pi / Real.log γ) ^ k *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖fourierCoeffCLM γ hγ m φ‖ * (|m| : ℝ) ^ k := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  calc ‖∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          fourierCoeffCLM γ hγ m φ * (eulerDeriv^[k] (expBasis γ hγ m)) g‖
      ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
          ‖fourierCoeffCLM γ hγ m φ * (eulerDeriv^[k] (expBasis γ hγ m)) g‖ :=
        norm_sum_le _ _
    _ = (2 * Real.pi / Real.log γ) ^ k *
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖fourierCoeffCLM γ hγ m φ‖ * (|m| : ℝ) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [eulerDeriv_iterate_expBasis, smul_apply, norm_mul, norm_mul, norm_pow,
          expBasis_apply, norm_posRealQuotCharFun, mul_one]
        have hnorm_c : ‖(2 * Real.pi * Complex.I * m / Real.log γ : ℂ)‖ =
            (2 * Real.pi / Real.log γ) * (|m| : ℝ) := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
            Complex.norm_real, Real.norm_of_nonneg hlog.le]
          ring
        rw [hnorm_c, mul_pow]
        ring

private theorem summable_inv_one_add_abs_sq :
    Summable fun m : ℤ ↦ (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
  have hnat : Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
    have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    exact ((summable_nat_add_iff 1).mpr h).congr fun n ↦ by push_cast; rfl
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · exact hnat.congr fun n ↦ by simp
  · exact hnat.congr fun n ↦ by simp

/-- Weighted rapid-decay bound on `((|m| + 1)^K) * ‖a_m(φ)‖` in terms of `q_0(φ)` and `q_K(φ)`. -/
theorem one_add_abs_pow_mul_norm_fourierCoeffCLM_le (K : ℕ) (φ : SmoothPosRealQuot γ hγ) (m : ℤ) :
    ((|m| : ℝ) + 1) ^ K * ‖fourierCoeffCLM γ hγ m φ‖ ≤
      (2 : ℝ) ^ K * (seminorm γ hγ 0 φ + (Real.log γ / (2 * Real.pi)) ^ K * seminorm γ hγ K φ) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  by_cases hm : m = 0
  · subst hm
    simp only [abs_zero, Int.cast_zero, zero_add, one_pow, one_mul]
    have h0 := norm_fourierCoeffCLM_le γ hγ 0 φ
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
    have hnn : 0 ≤ (Real.log γ / (2 * Real.pi)) ^ K * seminorm γ hγ K φ :=
      mul_nonneg (by positivity) (apply_nonneg _ _)
    nlinarith [apply_nonneg (seminorm γ hγ 0) φ]
  · have hm1 : (1 : ℝ) ≤ (|m| : ℝ) := by
      exact_mod_cast Int.one_le_abs hm
    have hbase : ((|m| : ℝ) + 1) ^ K ≤ (2 : ℝ) ^ K * (|m| : ℝ) ^ K := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) K
    have hdec := pow_mul_norm_fourierCoeffCLM_le γ hγ m K φ
    have hmul_eq : (|m| : ℝ) ^ K * ‖fourierCoeffCLM γ hγ m φ‖ =
        (Real.log γ / (2 * Real.pi)) ^ K *
          ((2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ K * ‖fourierCoeffCLM γ hγ m φ‖) := by
      have hfac : (Real.log γ / (2 * Real.pi)) * (2 * Real.pi * (|m| : ℝ) / Real.log γ) =
          (|m| : ℝ) := by field_simp [hlog.ne', Real.pi_pos.ne']
      rw [← mul_assoc, ← mul_pow, hfac]
    have h2 : (|m| : ℝ) ^ K * ‖fourierCoeffCLM γ hγ m φ‖ ≤
        (Real.log γ / (2 * Real.pi)) ^ K * seminorm γ hγ K φ := by
      rw [hmul_eq]
      exact mul_le_mul_of_nonneg_left hdec (by positivity)
    calc ((|m| : ℝ) + 1) ^ K * ‖fourierCoeffCLM γ hγ m φ‖
        ≤ ((2 : ℝ) ^ K * (|m| : ℝ) ^ K) * ‖fourierCoeffCLM γ hγ m φ‖ := by gcongr
      _ = (2 : ℝ) ^ K * ((|m| : ℝ) ^ K * ‖fourierCoeffCLM γ hγ m φ‖) := by ring
      _ ≤ (2 : ℝ) ^ K * ((Real.log γ / (2 * Real.pi)) ^ K * seminorm γ hγ K φ) := by gcongr
      _ ≤ (2 : ℝ) ^ K *
            (seminorm γ hγ 0 φ + (Real.log γ / (2 * Real.pi)) ^ K * seminorm γ hγ K φ) := by
          gcongr
          linarith [apply_nonneg (seminorm γ hγ 0) φ]

/-- Absolute summability of the Fourier series `∑' m, a_m(φ) • e_m` in every seminorm `q_k`. -/
theorem summable_seminorm_fourierCoeff_smul_expBasis (k : ℕ) (φ : SmoothPosRealQuot γ hγ) :
    Summable fun m : ℤ ↦ seminorm γ hγ k (fourierCoeffCLM γ hγ m φ • expBasis γ hγ m) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  set C : ℝ := (2 * Real.pi / Real.log γ) ^ k *
    ((2 : ℝ) ^ (k + 2) *
      (seminorm γ hγ 0 φ + (Real.log γ / (2 * Real.pi)) ^ (k + 2) * seminorm γ hγ (k + 2) φ))
  refine (summable_inv_one_add_abs_sq.mul_left C).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) fun m ↦ ?_
  rw [map_smul_eq_mul, seminorm_expBasis]
  have hbase : (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k ≤
      (2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ k := by
    rw [show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
      (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
    gcongr
    linarith [abs_nonneg m]
  have hW : 0 < (|m| : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
    linarith
  have hdec := one_add_abs_pow_mul_norm_fourierCoeffCLM_le γ hγ (k + 2) φ m
  calc ‖fourierCoeffCLM γ hγ m φ‖ * (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k
      ≤ ‖fourierCoeffCLM γ hγ m φ‖ *
          ((2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ k) := by gcongr
    _ = (2 * Real.pi / Real.log γ) ^ k *
          (((|m| : ℝ) + 1) ^ (k + 2) * ‖fourierCoeffCLM γ hγ m φ‖) *
          (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
        rw [pow_add]
        have hW2 : ((|m| : ℝ) + 1) ^ 2 ≠ 0 := (pow_pos hW 2).ne'
        field_simp [hW2]
    _ ≤ C * (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
        dsimp only [C]
        gcongr

/-- **Fourier expansion in `SmoothPosRealQuot γ hγ`**: every `φ : SmoothPosRealQuot γ hγ` equals
the unconditionally convergent series `∑' m : ℤ, fourierCoeffCLM γ hγ m φ • expBasis γ hγ m`. -/
theorem hasSum_expBasis (φ : SmoothPosRealQuot γ hγ) :
    HasSum (fun m : ℤ ↦ fourierCoeffCLM γ hγ m φ • expBasis γ hγ m) φ := by
  obtain ⟨ψ, hψ⟩ : Summable fun m : ℤ ↦ fourierCoeffCLM γ hγ m φ • expBasis γ hγ m :=
    WithSeminorms.summable_of_summable_seminorm (withSeminorms γ hγ) fun k ↦
      summable_seminorm_fourierCoeff_smul_expBasis γ hγ k φ
  have hcoeff : ∀ n : ℤ, fourierCoeffCLM γ hγ n ψ = fourierCoeffCLM γ hγ n φ := fun n ↦
    ((biorthogonal_expBasis_fourierCoeff γ hγ).coeff_eq_of_hasSum hψ n).symm
  have heq : ψ = φ := by
    have _ : Fact (0 < Real.log γ) := ⟨Real.log_pos hγ⟩
    have hsub : (ψ - φ).toAddCircle = 0 := by
      refine ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero (ψ - φ).toAddCircle fun n ↦ ?_
      rw [← fourierCoeffCLM_eq_fourierCoeff, map_sub, hcoeff n, sub_self]
    ext g
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective g
    have hg := DFunLike.congr_fun hsub (posRealQuotHomeomorphAddCircle γ hγ (QuotientGroup.mk t))
    rw [posRealQuotHomeomorphAddCircle_mk, toAddCircle_coe, ContinuousMap.zero_apply,
      logPullback_def, expPosReal_logPosReal] at hg
    have h1 : (ψ - φ) (QuotientGroup.mk t) = 0 := hg
    rw [sub_apply] at h1
    exact sub_eq_zero.mp h1
  exact heq ▸ hψ

/-- **Lemma 4.2.1.2 (1)**: The exponential system `{expBasis γ hγ m}` with biorthogonal
functionals `{fourierCoeffCLM γ hγ m}` is an **absolute Schauder basis** of
`SmoothPosRealQuot γ hγ`. -/
theorem isAbsoluteSchauderBasis_expBasis :
    IsAbsoluteSchauderBasis (expBasis γ hγ) (fourierCoeffCLM γ hγ) :=
  IsAbsoluteSchauderBasis.of_withSeminorms (withSeminorms γ hγ)
    ⟨biorthogonal_expBasis_fourierCoeff γ hγ, hasSum_expBasis γ hγ⟩
    (summable_seminorm_fourierCoeff_smul_expBasis γ hγ)

/-! ### 2. Identification with $s(\mathbb{Z})$, nuclearity, Montel, and strong-dual basis -/

/-- Canonical topological linear isomorphism between `SmoothPosRealQuot γ hγ` and the nuclear
Köthe sequence space `s(ℤ) = KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1` given by
Fourier coefficients. -/
noncomputable def fourierSeqEquiv :
    SmoothPosRealQuot γ hγ ≃L[ℂ] KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  let toSeqLM : SmoothPosRealQuot γ hγ →ₗ[ℂ]
      KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 :=
    { toFun := fun φ ↦
        ⟨fun m ↦ fourierCoeffCLM γ hγ m φ, by
          rw [KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl]
          intro k
          simp only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
          set C : ℝ := (2 : ℝ) ^ (k + 3) *
            (seminorm γ hγ 0 φ +
              (Real.log γ / (2 * Real.pi)) ^ (k + 3) * seminorm γ hγ (k + 3) φ)
          refine (summable_inv_one_add_abs_sq.mul_left C).of_nonneg_of_le
            (fun m ↦ by positivity) fun m ↦ ?_
          have hW : 0 < (|m| : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
            linarith
          have hdec := one_add_abs_pow_mul_norm_fourierCoeffCLM_le γ hγ (k + 3) φ m
          calc ‖fourierCoeffCLM γ hγ m φ‖ * ((|m| : ℝ) + 1) ^ (k + 1)
              = (((|m| : ℝ) + 1) ^ (k + 3) * ‖fourierCoeffCLM γ hγ m φ‖) *
                  (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
                have hW2 : ((|m| : ℝ) + 1) ^ 2 ≠ 0 := (pow_pos hW 2).ne'
                have hpow : ((|m| : ℝ) + 1) ^ (k + 3) =
                    ((|m| : ℝ) + 1) ^ (k + 1) * ((|m| : ℝ) + 1) ^ 2 := by
                  rw [← pow_add]
                rw [hpow]
                field_simp [hW2]
            _ ≤ C * (((|m| : ℝ) + 1) ^ 2)⁻¹ := by gcongr⟩
      map_add' := fun φ ψ ↦ KotheSeqSpace.ext (funext fun m ↦ map_add (fourierCoeffCLM γ hγ m) φ ψ)
      map_smul' := fun c φ ↦
        KotheSeqSpace.ext (funext fun m ↦ map_smul (fourierCoeffCLM γ hγ m) c φ) }
  have hto_cont : Continuous toSeqLM :=
    WithSeminorms.continuous_of_isBounded (withSeminorms γ hγ)
      (KotheSeqSpace.withSeminorms ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1) toSeqLM fun k ↦ by
        set S : ℝ := ∑' m : ℤ, (((|m| : ℝ) + 1) ^ 2)⁻¹
        have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
        set D : ℝ := S * (2 : ℝ) ^ (k + 3) * (1 + (Real.log γ / (2 * Real.pi)) ^ (k + 3))
        have hD0 : 0 ≤ D := by positivity
        refine ⟨{0, k + 3}, ⟨D, hD0⟩, fun φ ↦ ?_⟩
        change KotheSeqSpace.seminorm ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 k (toSeqLM φ) ≤
          D * (({0, k + 3} : Finset ℕ).sup (seminorm γ hγ)) φ
        rw [KotheSeqSpace.seminorm_eq_tsum le_rfl]
        simp only [div_one, Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
        set M : ℝ := (({0, k + 3} : Finset ℕ).sup (seminorm γ hγ)) φ
        have h0M : seminorm γ hγ 0 φ ≤ M :=
          (Finset.le_sup (f := seminorm γ hγ) (by simp : (0 : ℕ) ∈ ({0, k + 3} : Finset ℕ))) φ
        have hkM : seminorm γ hγ (k + 3) φ ≤ M :=
          (Finset.le_sup (f := seminorm γ hγ) (by simp : k + 3 ∈ ({0, k + 3} : Finset ℕ))) φ
        set C : ℝ := (2 : ℝ) ^ (k + 3) * (1 + (Real.log γ / (2 * Real.pi)) ^ (k + 3)) * M
        have hterm : ∀ m : ℤ,
            ‖toSeqLM φ m‖ * ((|m| : ℝ) + 1) ^ (k + 1) ≤ C * (((|m| : ℝ) + 1) ^ 2)⁻¹ := fun m ↦ by
          have hW : 0 < (|m| : ℝ) + 1 := by
            have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
            linarith
          have hdec := one_add_abs_pow_mul_norm_fourierCoeffCLM_le γ hγ (k + 3) φ m
          have hbound : (2 : ℝ) ^ (k + 3) *
              (seminorm γ hγ 0 φ +
                (Real.log γ / (2 * Real.pi)) ^ (k + 3) * seminorm γ hγ (k + 3) φ) ≤ C := by
            dsimp only [C]
            have h1 : seminorm γ hγ 0 φ +
                (Real.log γ / (2 * Real.pi)) ^ (k + 3) * seminorm γ hγ (k + 3) φ ≤
                (1 + (Real.log γ / (2 * Real.pi)) ^ (k + 3)) * M := by
              have hnn : 0 ≤ (Real.log γ / (2 * Real.pi)) ^ (k + 3) := by positivity
              nlinarith
            have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by positivity
            nlinarith
          calc ‖fourierCoeffCLM γ hγ m φ‖ * ((|m| : ℝ) + 1) ^ (k + 1)
              = (((|m| : ℝ) + 1) ^ (k + 3) * ‖fourierCoeffCLM γ hγ m φ‖) *
                  (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
                have hW2 : ((|m| : ℝ) + 1) ^ 2 ≠ 0 := (pow_pos hW 2).ne'
                have hpow : ((|m| : ℝ) + 1) ^ (k + 3) =
                    ((|m| : ℝ) + 1) ^ (k + 1) * ((|m| : ℝ) + 1) ^ 2 := by
                  rw [← pow_add]
                rw [hpow]
                field_simp [hW2]
            _ ≤ C * (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
                gcongr
                exact hdec.trans hbound
        have hsum_lhs : Summable fun m : ℤ ↦ ‖toSeqLM φ m‖ * ((|m| : ℝ) + 1) ^ (k + 1) := by
          have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp (toSeqLM φ).mem k
          simpa only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply] using hmem
        calc ∑' m : ℤ, ‖toSeqLM φ m‖ * ((|m| : ℝ) + 1) ^ (k + 1)
            ≤ ∑' m : ℤ, C * (((|m| : ℝ) + 1) ^ 2)⁻¹ :=
              hsum_lhs.tsum_le_tsum hterm (summable_inv_one_add_abs_sq.mul_left C)
          _ = C * S := tsum_mul_left
          _ = D * M := by dsimp only [C, D]; ring
  have hsum_inv : ∀ c : KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1,
      Summable fun m : ℤ ↦ c m • expBasis γ hγ m := fun c ↦ by
    refine WithSeminorms.summable_of_summable_seminorm (withSeminorms γ hγ) fun k ↦ ?_
    have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem k
    simp only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply] at hmem
    refine (hmem.mul_left ((2 * Real.pi / Real.log γ) ^ k)).of_nonneg_of_le
      (fun _ ↦ apply_nonneg _ _) fun m ↦ ?_
    rw [map_smul_eq_mul, seminorm_expBasis]
    have hpow : (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k ≤
        (2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ (k + 1) := by
      rw [show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
        (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
      gcongr
      have habs : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
      exact (pow_le_pow_left₀ habs (by linarith) k).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
    calc ‖c m‖ * (2 * Real.pi * (|m| : ℝ) / Real.log γ) ^ k
        ≤ ‖c m‖ * ((2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ (k + 1)) := by gcongr
      _ = (2 * Real.pi / Real.log γ) ^ k * (‖c m‖ * ((|m| : ℝ) + 1) ^ (k + 1)) := by ring
  let invLM : KotheSeqSpace ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1 →ₗ[ℂ]
      SmoothPosRealQuot γ hγ :=
    { toFun := fun c ↦ ∑' m : ℤ, c m • expBasis γ hγ m
      map_add' := fun c d ↦ by
        simp only [KotheSeqSpace.coe_add, add_smul]
        exact (hsum_inv c).tsum_add (hsum_inv d)
      map_smul' := fun a c ↦ by
        simp only [RingHom.id_apply, KotheSeqSpace.coe_smul, smul_assoc]
        exact ((hsum_inv c).hasSum.const_smul a).tsum_eq }
  have hinv_cont : Continuous invLM :=
    WithSeminorms.continuous_of_isBounded
      (KotheSeqSpace.withSeminorms ℂ KotheSeqSpace.rapidlyDecreasingMatrix 1)
      (withSeminorms γ hγ) invLM fun k ↦ by
        refine ⟨{k}, ⟨(2 * Real.pi / Real.log γ) ^ k, by positivity⟩, fun c ↦ ?_⟩
        change seminorm γ hγ k (invLM c) ≤
          (2 * Real.pi / Real.log γ) ^ k *
            (({k} : Finset ℕ).sup (KotheSeqSpace.seminorm ℂ
              KotheSeqSpace.rapidlyDecreasingMatrix 1)) c
        rw [Finset.sup_singleton]
        have hq_cont : Continuous (seminorm γ hγ k) := (withSeminorms γ hγ).continuous_seminorm k
        have hsum_q : Summable fun m : ℤ ↦ seminorm γ hγ k (c m • expBasis γ hγ m) := by
          have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem k
          simp only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply] at hmem
          refine (hmem.mul_left ((2 * Real.pi / Real.log γ) ^ k)).of_nonneg_of_le
            (fun _ ↦ apply_nonneg _ _) fun m ↦ ?_
          rw [map_smul_eq_mul, seminorm_expBasis,
            show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
              (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
          have habs : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
          have hpow : (|m| : ℝ) ^ k ≤ ((|m| : ℝ) + 1) ^ (k + 1) :=
            (pow_le_pow_left₀ habs (by linarith) k).trans
              (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
          calc ‖c m‖ * ((2 * Real.pi / Real.log γ) ^ k * (|m| : ℝ) ^ k)
              ≤ ‖c m‖ * ((2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ (k + 1)) := by gcongr
            _ = (2 * Real.pi / Real.log γ) ^ k * (‖c m‖ * ((|m| : ℝ) + 1) ^ (k + 1)) := by ring
        have hle_tsum : seminorm γ hγ k (invLM c) ≤
            ∑' m : ℤ, seminorm γ hγ k (c m • expBasis γ hγ m) :=
          le_of_tendsto ((hq_cont.tendsto _).comp (hsum_inv c).hasSum)
            (Eventually.of_forall fun s ↦
              (Finset.le_sum_of_subadditive (seminorm γ hγ k) (map_zero _).le
                (map_add_le_add _) s _).trans (hsum_q.sum_le_tsum s fun _ _ ↦ apply_nonneg _ _))
        have hmem := (KotheSeqSpace.isKotheSeq_of_one_le_iff le_rfl).mp c.mem k
        simp only [Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply] at hmem
        refine hle_tsum.trans ?_
        rw [KotheSeqSpace.seminorm_eq_tsum le_rfl]
        simp only [div_one, Real.rpow_one, KotheSeqSpace.rapidlyDecreasingMatrix_apply]
        rw [← tsum_mul_left]
        refine hsum_q.tsum_le_tsum (fun m ↦ ?_) (hmem.mul_left _)
        rw [map_smul_eq_mul, seminorm_expBasis,
          show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
            (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
        have habs : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
        have hpow : (|m| : ℝ) ^ k ≤ ((|m| : ℝ) + 1) ^ (k + 1) :=
          (pow_le_pow_left₀ habs (by linarith) k).trans
            (pow_le_pow_right₀ (by linarith) (Nat.le_succ k))
        calc ‖c m‖ * ((2 * Real.pi / Real.log γ) ^ k * (|m| : ℝ) ^ k)
            ≤ ‖c m‖ * ((2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ (k + 1)) := by gcongr
          _ = (2 * Real.pi / Real.log γ) ^ k * (‖c m‖ * ((|m| : ℝ) + 1) ^ (k + 1)) := by ring
  exact ContinuousLinearEquiv.equivOfInverse ⟨toSeqLM, hto_cont⟩ ⟨invLM, hinv_cont⟩
    (fun φ ↦ (hasSum_expBasis γ hγ φ).tsum_eq)
    (fun c ↦ KotheSeqSpace.ext (funext fun m ↦
      ((biorthogonal_expBasis_fourierCoeff γ hγ).coeff_eq_of_hasSum (hsum_inv c).hasSum m).symm))

@[simp]
theorem fourierSeqEquiv_apply (φ : SmoothPosRealQuot γ hγ) (m : ℤ) :
    fourierSeqEquiv γ hγ φ m = fourierCoeffCLM γ hγ m φ := rfl

private noncomputable def monotoneSeminorm (N : ℕ) : Seminorm ℂ (SmoothPosRealQuot γ hγ) :=
  (Finset.Iic N).sup (seminorm γ hγ)

private theorem monotone_monotoneSeminorm : Monotone (monotoneSeminorm γ hγ) :=
  fun _ _ h ↦ Finset.sup_mono (Finset.Iic_subset_Iic.mpr h)

private theorem withSeminorms_monotoneSeminorm : WithSeminorms (monotoneSeminorm γ hγ) :=
  (withSeminorms γ hγ).congr
    (fun N ↦ ⟨Finset.Iic N, 1, fun _ ↦ by rw [one_smul]; exact le_rfl⟩)
    (fun k ↦ ⟨{k}, 1, fun φ ↦ by
      rw [Finset.sup_singleton, one_smul]
      exact (Finset.le_sup (f := seminorm γ hγ) (Finset.mem_Iic.mpr le_rfl)) φ⟩)

/-- **Nuclearity**: `SmoothPosRealQuot γ hγ` is a nuclear Fréchet space over `ℂ`. -/
theorem isNuclearSpace : IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  let q := monotoneSeminorm γ hγ
  refine IsNuclearSpace.of_withSeminorms (withSeminorms_monotoneSeminorm γ hγ)
    (monotone_monotoneSeminorm γ hγ).directed_le fun N ↦ ?_
  let M : ℕ := N + 2
  have hle_NM : q N ≤ (1 : ℝ≥0) • q M := by
    rw [one_smul]
    exact monotone_monotoneSeminorm γ hγ (Nat.le_add_right N 2)
  refine ⟨M, 1, hle_NM, ?_⟩
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℤ) := ⟨(Denumerable.ofEncodableOfInfinite ℤ).eqv.symm⟩
  set C₁ : ℝ := ∑ k ∈ Finset.Iic N, (2 * Real.pi / Real.log γ) ^ k
  have hC₁0 : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hqN_exp : ∀ m : ℤ, q N (expBasis γ hγ m) ≤ C₁ * ((|m| : ℝ) + 1) ^ N := fun m ↦ by
    have hW1 : (1 : ℝ) ≤ (|m| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
      linarith
    refine Seminorm.finset_sup_apply_le (mul_nonneg hC₁0 (by positivity)) fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.mem_Iic.mp hk
    rw [seminorm_expBasis,
      show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
        (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
    have habs : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
    have hpow : (|m| : ℝ) ^ k ≤ ((|m| : ℝ) + 1) ^ N :=
      (pow_le_pow_left₀ habs (by linarith) k).trans (pow_le_pow_right₀ hW1 hkN)
    calc (2 * Real.pi / Real.log γ) ^ k * (|m| : ℝ) ^ k
        ≤ (2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ N := by gcongr
      _ ≤ C₁ * ((|m| : ℝ) + 1) ^ N := by
          gcongr
          exact Finset.single_le_sum (fun j _ ↦ by positivity) hk
  set C₂ : ℝ := (2 : ℝ) ^ M * (1 + (Real.log γ / (2 * Real.pi)) ^ M)
  have hC₂0 : 0 ≤ C₂ := by positivity
  have hbound_m : ∀ m : ℤ, ∀ φ : SmoothPosRealQuot γ hγ,
      ‖fourierCoeffCLM γ hγ m φ‖ ≤ (C₂ * (((|m| : ℝ) + 1) ^ M)⁻¹) * q M φ := fun m φ ↦ by
    have hW : 0 < (|m| : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
      linarith
    have hdec := one_add_abs_pow_mul_norm_fourierCoeffCLM_le γ hγ M φ m
    have h0M : seminorm γ hγ 0 φ ≤ q M φ :=
      (Finset.le_sup (f := seminorm γ hγ) (Finset.mem_Iic.mpr (Nat.zero_le M))) φ
    have hMM : seminorm γ hγ M φ ≤ q M φ :=
      (Finset.le_sup (f := seminorm γ hγ) (Finset.mem_Iic.mpr le_rfl)) φ
    have hrhs : (2 : ℝ) ^ M *
        (seminorm γ hγ 0 φ + (Real.log γ / (2 * Real.pi)) ^ M * seminorm γ hγ M φ) ≤
        C₂ * q M φ := by
      dsimp only [C₂]
      have h1 : seminorm γ hγ 0 φ + (Real.log γ / (2 * Real.pi)) ^ M * seminorm γ hγ M φ ≤
          (1 + (Real.log γ / (2 * Real.pi)) ^ M) * q M φ := by
        have hnn : 0 ≤ (Real.log γ / (2 * Real.pi)) ^ M := by positivity
        nlinarith
      have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ M := by positivity
      nlinarith
    have hdiv : ‖fourierCoeffCLM γ hγ m φ‖ ≤ (C₂ * q M φ) / ((|m| : ℝ) + 1) ^ M :=
      (le_div_iff₀ (pow_pos hW M)).mpr (by rw [mul_comm]; exact hdec.trans hrhs)
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv
  let φ_func : ℕ → StrongDual ℂ (q M).LocalCompletion := fun n ↦
    (q M).localCompletionLift (fourierCoeffCLM γ hγ (e n)).toLinearMap
      (C₂ * (((|e n| : ℝ) + 1) ^ M)⁻¹) (hbound_m (e n))
  let y_vec : ℕ → (q N).LocalCompletion := fun n ↦
    (q N).toLocalCompletion (expBasis γ hγ (e n))
  have hsum_φy : Summable fun n : ℕ ↦ ‖φ_func n‖ * ‖y_vec n‖ := by
    refine ((summable_inv_one_add_abs_sq.mul_left (C₁ * C₂)).comp_injective
      e.injective).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    set W : ℝ := (|e n| : ℝ) + 1
    have hWpos : 0 < W := by
      have : (0 : ℝ) ≤ (|e n| : ℝ) := by exact_mod_cast abs_nonneg (e n)
      linarith
    have hφn := (q M).norm_localCompletionLift_le (fourierCoeffCLM γ hγ (e n)).toLinearMap
      (C₂ * (W ^ M)⁻¹) (by positivity) (hbound_m (e n))
    have hyn : ‖y_vec n‖ ≤ C₁ * W ^ N := by
      simpa only [y_vec, Seminorm.norm_toLocalCompletion] using hqN_exp (e n)
    calc ‖φ_func n‖ * ‖y_vec n‖ ≤ (C₂ * (W ^ M)⁻¹) * (C₁ * W ^ N) :=
          mul_le_mul hφn hyn (norm_nonneg _) (by positivity)
      _ = (C₁ * C₂) * (W ^ 2)⁻¹ := by
          dsimp only [M]
          rw [pow_add, mul_inv]
          have hWN : W ^ N ≠ 0 := (pow_pos hWpos N).ne'
          field_simp [hWN]
  rw [TauCeti.mem_nuclearOperators_iff_exists_hasSum]
  refine ⟨φ_func, y_vec, hsum_φy, fun u ↦ ?_⟩
  let op : ℕ → (q M).LocalCompletion →L[ℂ] (q N).LocalCompletion := fun n ↦
    (φ_func n).smulRight (y_vec n)
  have hop_sum : Summable fun n ↦ ‖op n‖ :=
    hsum_φy.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ by
      simp [op, ContinuousLinearMap.norm_smulRight_apply]
  have hhas : ∀ v, HasSum (fun n ↦ φ_func n v • y_vec n) ((∑' n, op n) v) := fun v ↦ by
    simpa only [ContinuousLinearMap.apply_apply, op, ContinuousLinearMap.smulRight_apply] using
      (ContinuousLinearMap.apply ℂ (q N).LocalCompletion v).hasSum hop_sum.of_norm.hasSum
  have hT_eq : ∑' n, op n = Seminorm.localLinking hle_NM := by
    ext v
    induction v using (q M).localCompletionInduction with
    | hclosed =>
      exact isClosed_eq (∑' n, op n).continuous (Seminorm.localLinking hle_NM).continuous
    | ih f =>
      let toLocN : SmoothPosRealQuot γ hγ →L[ℂ] (q N).LocalCompletion :=
        ⟨(q N).toLocalCompletion, Seminorm.continuous_toLocalCompletion
          ((withSeminorms_monotoneSeminorm γ hγ).continuous_seminorm N)⟩
      have hhas_f : HasSum (fun n ↦ φ_func n ((q M).toLocalCompletion f) • y_vec n)
          ((q N).toLocalCompletion f) :=
        ((e.hasSum_iff).2 (toLocN.hasSum (hasSum_expBasis γ hγ f))).congr_fun fun n ↦ by
          simp only [Function.comp_apply, toLocN, ContinuousLinearMap.coe_mk', map_smul, φ_func,
            y_vec, Seminorm.localCompletionLift_apply_toLocalCompletion,
            ContinuousLinearMap.coe_coe]
      rw [Seminorm.localLinking_apply_toLocalCompletion]
      exact (hhas ((q M).toLocalCompletion f)).unique hhas_f
  exact hT_eq ▸ hhas u

/-- `SmoothPosRealQuot γ hγ` is a Montel space (every closed von Neumann bounded set is compact),
since it is a complete nuclear Fréchet space. -/
instance instMontelSpace {γ : ℝ} {hγ : 1 < γ} : MontelSpace ℂ (SmoothPosRealQuot γ hγ) where
  heine_borel s hs_closed hs_bdd := by
    have _ : IsNuclearSpace ℂ (SmoothPosRealQuot γ hγ) := isNuclearSpace γ hγ
    have _ : IsSchwartzSpace ℂ (SmoothPosRealQuot γ hγ) := IsNuclearSpace.toIsSchwartzSpace
    exact IsSchwartzSpace.isCompact_of_isClosed_isVonNBounded hs_closed hs_bdd

/-- Evaluation of a strong-dual functional `T ∈ StrongDual ℂ (SmoothPosRealQuot γ hγ)` at the
`m`-th exponential basis vector `expBasis γ hγ m`. -/
noncomputable def evalExpBasisDualCLM (m : ℤ) :
    StrongDual ℂ (SmoothPosRealQuot γ hγ) →L[ℂ] ℂ where
  toFun T := T (expBasis γ hγ m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const (expBasis γ hγ m)

@[simp]
theorem evalExpBasisDualCLM_apply (m : ℤ) (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    evalExpBasisDualCLM γ hγ m T = T (expBasis γ hγ m) := rfl

/-- Polynomial growth of `T (expBasis γ hγ m)` for any continuous functional
`T : StrongDual ℂ (SmoothPosRealQuot γ hγ)`. -/
theorem exists_poly_bound_strongDual_expBasis (T : StrongDual ℂ (SmoothPosRealQuot γ hγ)) :
    ∃ (K : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ m : ℤ, ‖T (expBasis γ hγ m)‖ ≤ C * ((|m| : ℝ) + 1) ^ K := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  obtain ⟨s, C₀, -, hC₀⟩ := (Seminorm.bound_of_continuous (withSeminorms γ hγ)
    (normSeminorm ℂ ℂ |>.comp T.toLinearMap) (continuous_norm.comp T.continuous))
  let K : ℕ := s.sup id
  set C : ℝ := (C₀ : ℝ) * ∑ k ∈ s, (2 * Real.pi / Real.log γ) ^ k
  refine ⟨K, C, by positivity, fun m ↦ ?_⟩
  have hTle : ‖T (expBasis γ hγ m)‖ ≤ (C₀ : ℝ) * (s.sup (seminorm γ hγ)) (expBasis γ hγ m) :=
    hC₀ (expBasis γ hγ m)
  refine hTle.trans ?_
  dsimp only [C]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ C₀.coe_nonneg
  have hW1 : (1 : ℝ) ≤ (|m| : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
    linarith
  refine Seminorm.finset_sup_apply_le (by positivity) fun k hk ↦ ?_
  have hkK : k ≤ K := Finset.le_sup (f := id) hk
  rw [seminorm_expBasis,
    show 2 * Real.pi * (|m| : ℝ) / Real.log γ =
      (2 * Real.pi / Real.log γ) * (|m| : ℝ) by ring, mul_pow]
  have habs : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
  have hpow : (|m| : ℝ) ^ k ≤ ((|m| : ℝ) + 1) ^ K :=
    (pow_le_pow_left₀ habs (by linarith) k).trans (pow_le_pow_right₀ hW1 hkK)
  calc (2 * Real.pi / Real.log γ) ^ k * (|m| : ℝ) ^ k
      ≤ (2 * Real.pi / Real.log γ) ^ k * ((|m| : ℝ) + 1) ^ K := by gcongr
    _ ≤ (∑ j ∈ s, (2 * Real.pi / Real.log γ) ^ j) * ((|m| : ℝ) + 1) ^ K := by
        gcongr
        exact Finset.single_le_sum (fun j _ ↦ by positivity) hk

/-- **Lemma 4.2.1.2 (2)**: The biorthogonal sequence `{fourierCoeffCLM γ hγ m}` of Fourier
coefficient functionals is an **unconditional Schauder basis** of the strong dual
`StrongDual ℂ (SmoothPosRealQuot γ hγ)` with coefficient functionals
`evalExpBasisDualCLM γ hγ m`. -/
theorem isUnconditionalSchauderBasis_strongDual :
    IsUnconditionalSchauderBasis (fourierCoeffCLM γ hγ) (evalExpBasisDualCLM γ hγ) := by
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  refine ⟨fun i j ↦ ?_, fun T ↦ ?_⟩
  · simp only [evalExpBasisDualCLM_apply]
    have h := biorthogonal_expBasis_fourierCoeff γ hγ j i
    by_cases hij : i = j
    · subst hij; simpa using h
    · rw [ite_eq_right hij, h, ite_eq_right (Ne.symm hij)]
  · rw [HasSum, ← tendsto_sub_nhds_zero_iff]
    rw [(ContinuousLinearMap.hasBasis_nhds_zero (𝕜₁ := ℂ) (E := SmoothPosRealQuot γ hγ)
      (F := ℂ)).tendsto_right_iff]
    rintro ⟨B, V⟩ ⟨hB_bdd, hV_nhds⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
    obtain ⟨K, C, hC0, hT_bound⟩ := exists_poly_bound_strongDual_expBasis γ hγ T
    have hB_bound : ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ φ ∈ B, seminorm γ hγ k φ ≤ M := fun k ↦ by
      obtain ⟨M, hMpos, hM⟩ := (withSeminorms γ hγ).isVonNBounded_iff_seminorm_bounded.mp hB_bdd k
      exact ⟨M, hMpos.le, fun φ hφ ↦ (hM φ hφ).le⟩
    obtain ⟨M₀, hM₀_nn, hM₀⟩ := hB_bound 0
    obtain ⟨MK, hMK_nn, hMK⟩ := hB_bound (K + 2)
    set R : ℝ := C * ((2 : ℝ) ^ (K + 2) *
      (M₀ + (Real.log γ / (2 * Real.pi)) ^ (K + 2) * MK))
    have hR0 : 0 ≤ R := by positivity
    have htail_sum : Summable fun m : ℤ ↦ R * (((|m| : ℝ) + 1) ^ 2)⁻¹ :=
      summable_inv_one_add_abs_sq.mul_left R
    have htail_lim : Tendsto (fun s : Finset ℤ ↦ ∑' m : ↑((s : Set ℤ)ᶜ),
        R * (((|m.1| : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : Finset ℤ ↦
          (∑' m : ℤ, R * (((|m| : ℝ) + 1) ^ 2)⁻¹) -
            ∑ m ∈ s, R * (((|m| : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
        have hsub :=
          (tendsto_const_nhds (x := ∑' m : ℤ, R * (((|m| : ℝ) + 1) ^ 2)⁻¹)).sub htail_sum.hasSum
        rwa [sub_self] at hsub
      refine h1.congr fun s ↦ ?_
      have hsplit := htail_sum.sum_add_tsum_compl (s := s)
      linarith
    have hev : ∀ᶠ s : Finset ℤ in atTop,
        ∑' m : ↑((s : Set ℤ)ᶜ), R * (((|m.1| : ℝ) + 1) ^ 2)⁻¹ < ε :=
      htail_lim.eventually (Iio_mem_nhds hε)
    filter_upwards [hev] with s hs
    intro φ hφ
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have hT_exp : HasSum (fun m : ℤ ↦ T (expBasis γ hγ m) * fourierCoeffCLM γ hγ m φ) (T φ) := by
      have h := T.hasSum (hasSum_expBasis γ hγ φ)
      refine h.congr_fun fun m ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hdiff : ((∑ m ∈ s, evalExpBasisDualCLM γ hγ m T • fourierCoeffCLM γ hγ m) - T) φ =
        -(∑' m : ↑((s : Set ℤ)ᶜ), T (expBasis γ hγ m.1) * fourierCoeffCLM γ hγ m.1 φ) := by
      simp only [_root_.sub_apply, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, evalExpBasisDualCLM_apply]
      have hsplit := hT_exp.summable.sum_add_tsum_compl (s := s)
      rw [hT_exp.tsum_eq] at hsplit
      exact eq_neg_of_add_eq_zero_left (by linear_combination hsplit)
    rw [hdiff, norm_neg]
    have hterm_le : ∀ m : ℤ,
        ‖T (expBasis γ hγ m) * fourierCoeffCLM γ hγ m φ‖ ≤ R * (((|m| : ℝ) + 1) ^ 2)⁻¹ := fun m ↦ by
      rw [norm_mul]
      have hW : 0 < (|m| : ℝ) + 1 := by
        have : (0 : ℝ) ≤ (|m| : ℝ) := by exact_mod_cast abs_nonneg m
        linarith
      have hdec := one_add_abs_pow_mul_norm_fourierCoeffCLM_le γ hγ (K + 2) φ m
      have hdecB : ((|m| : ℝ) + 1) ^ (K + 2) * ‖fourierCoeffCLM γ hγ m φ‖ ≤
          (2 : ℝ) ^ (K + 2) * (M₀ + (Real.log γ / (2 * Real.pi)) ^ (K + 2) * MK) := by
        refine hdec.trans ?_
        gcongr
        · exact hM₀ φ hφ
        · exact hMK φ hφ
      calc ‖T (expBasis γ hγ m)‖ * ‖fourierCoeffCLM γ hγ m φ‖
          ≤ (C * ((|m| : ℝ) + 1) ^ K) * ‖fourierCoeffCLM γ hγ m φ‖ := by
            gcongr; exact hT_bound m
        _ = C * (((|m| : ℝ) + 1) ^ (K + 2) * ‖fourierCoeffCLM γ hγ m φ‖) *
              (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
            rw [pow_add]
            have hW2 : ((|m| : ℝ) + 1) ^ 2 ≠ 0 := (pow_pos hW 2).ne'
            field_simp [hW2]
        _ ≤ R * (((|m| : ℝ) + 1) ^ 2)⁻¹ := by
            dsimp only [R]
            gcongr
    have hsum_compl_norm : Summable fun m : ↑((s : Set ℤ)ᶜ) ↦
        ‖T (expBasis γ hγ m.1) * fourierCoeffCLM γ hγ m.1 φ‖ :=
      (htail_sum.subtype _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ hterm_le m.1
    have hnorm_le :
        ‖∑' m : ↑((s : Set ℤ)ᶜ), T (expBasis γ hγ m.1) * fourierCoeffCLM γ hγ m.1 φ‖ ≤
          ∑' m : ↑((s : Set ℤ)ᶜ), R * (((|m.1| : ℝ) + 1) ^ 2)⁻¹ :=
      (norm_tsum_le_tsum_norm hsum_compl_norm).trans
        (hsum_compl_norm.tsum_le_tsum (fun m ↦ hterm_le m.1) (htail_sum.subtype _))
    exact lt_of_le_of_lt hnorm_le hs

end ExponentialSystem

end SmoothPosRealQuot

end LocallyConvex
