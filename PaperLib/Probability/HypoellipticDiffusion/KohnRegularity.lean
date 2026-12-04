/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.HypoellipticDiffusion.KohnAdjoint

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Hypoelliptic Smoothness of Stationary Measures via Kohn Bootstrap

This module proves that every generator-stationary probability measure $\nu$ of a linear
hypoelliptic boundary-driven Langevin diffusion admits a globally smooth nonnegative probability
density $\rho \in C^\infty(\iota \to \mathbb{R})$ with respect to Lebesgue measure that solves the
stationary Fokker–Planck PDE $L_0^* \rho = 0$ pointwise everywhere.

## Proof outline

1. Multiply $\psi = \mathcal{F}\nu_E$ (which satisfies the exact Fourier-space PDE from
   `KohnAdjoint`) by a radial frequency cutoff $g_R(\zeta) = \varphi_0(\|\zeta\|^2 / R^2)$ to get
   $u_R = \mathcal{F}^{-1}(g_R \psi) \in \mathcal{S}$ with
   $\|(\mathcal{F}(P u_R))(\zeta)\| \le K \|\psi(\zeta)\|$ uniformly in $R \ge 1$.
2. Bootstrap `BoundaryLangevinDiffusion.exists_kohn_sobolev_gain` from $s_0 = -(d+1)/2$ via
   monotone convergence to deduce $\int \|\zeta\|^k \|\psi(\zeta)\|\, d\zeta < \infty$ for all $k$.
3. Apply Fourier inversion to obtain $\rho_C = \mathcal{F}^{-1}\psi \in C^\infty$, identify
   $\nu = \rho\, dx$ with $\rho \ge 0$ via Fubini duality and `Measure.ext_of_charFun`, and test
   `fpOp` against localized cutoffs to deduce pointwise $L_0^* \rho = 0$ everywhere.

## Main declarations

* `BoundaryLangevinDiffusion.exists_ness_sm_density_of_isGeneratorStationaryMeasur`:
  every generator-stationary probability measure has a smooth nonnegative probability density
  solving `B.unscaledAdjointAt0 ρ x = 0` everywhere.
-/

@[expose] public section

open Set Filter Topology MeasureTheory SchwartzMap FourierTransform LineDeriv
open scoped ContDiff NNReal ENNReal RealInnerProductSpace ComplexConjugate

namespace ProbabilityTheory

section KohnBootstrap

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private def freqUnitBump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def freqCutoff (R : ℝ) (ζ : EuclideanSpace ℝ ι) : ℝ :=
  freqUnitBump (‖ζ‖ ^ 2 / R ^ 2)

private lemma contDiff_freqCutoff (R : ℝ) : ContDiff ℝ ∞ (freqCutoff (ι := ι) R) :=
  freqUnitBump.contDiff.comp ((contDiff_norm_sq ℝ).div_const (R ^ 2))

private lemma hasCompactSupport_freqCutoff {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (freqCutoff (ι := ι) R) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ ι) (2 * R)) fun ζ hζ ↦ ?_
  rw [Function.mem_support] at hζ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  have hge : 2 ≤ dist (‖ζ‖ ^ 2 / R ^ 2) (0 : ℝ) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    have h1 : 4 * R ^ 2 ≤ ‖ζ‖ ^ 2 := by nlinarith
    have h2 : (4 : ℝ) ≤ ‖ζ‖ ^ 2 / R ^ 2 := (le_div_iff₀ (by positivity)).mpr h1
    linarith
  exact hζ (freqUnitBump.zero_of_le_dist hge)

private lemma freqCutoff_nonneg (R : ℝ) (ζ : EuclideanSpace ℝ ι) :
    0 ≤ freqCutoff R ζ := freqUnitBump.nonneg

private lemma freqCutoff_le_one (R : ℝ) (ζ : EuclideanSpace ℝ ι) :
    freqCutoff R ζ ≤ 1 := freqUnitBump.le_one

private lemma freqCutoff_eq_one_of_norm_le {R : ℝ} (hR : 0 < R) {ζ : EuclideanSpace ℝ ι}
    (hζ : ‖ζ‖ ≤ R) : freqCutoff R ζ = 1 := by
  apply freqUnitBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (norm_nonneg _) hζ 2)

private lemma hasFDerivAt_freqCutoff (R : ℝ) (ζ : EuclideanSpace ℝ ι) :
    HasFDerivAt (freqCutoff R)
      ((deriv freqUnitBump (‖ζ‖ ^ 2 / R ^ 2) * (2 / R ^ 2)) • innerSL ℝ ζ) ζ := by
  have h1 : HasFDerivAt (fun ξ : EuclideanSpace ℝ ι ↦ ‖ξ‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ ζ) ζ := by
    have h := (hasFDerivAt_id ζ).inner ℝ (hasFDerivAt_id ζ)
    convert h using 1
    · ext ξ; exact (real_inner_self_eq_norm_sq ξ).symm
    · ext v; simp [real_inner_comm, two_smul]
  have h2 : HasFDerivAt (fun ξ : EuclideanSpace ℝ ι ↦ ‖ξ‖ ^ 2 / R ^ 2)
      ((2 / R ^ 2) • innerSL ℝ ζ) ζ := by
    have h := h1.mul_const (R ^ 2)⁻¹
    convert h using 1
    · ext ξ; exact div_eq_mul_inv _ _
    · ext v; simp [div_eq_mul_inv]; ring
  have h3 :=
    (((freqUnitBump.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt).comp_hasFDerivAt
      ζ h2
  refine h3.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  ring

private lemma fderiv_freqCutoff_skew (R : ℝ)
    {A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    (hsk : LinearMap.adjoint A = -A) (ζ : EuclideanSpace ℝ ι) :
    fderiv ℝ (freqCutoff R) ζ (A ζ) = 0 := by
  rw [(hasFDerivAt_freqCutoff R ζ).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  have h0 : inner ℝ ζ (A ζ) = 0 := by
    have h1 := LinearMap.adjoint_inner_right A ζ ζ
    rw [hsk, LinearMap.neg_apply, inner_neg_right] at h1
    linarith [real_inner_comm ζ (A ζ)]
  rw [h0, mul_zero]

private lemma exists_freqCutoff_bdry_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ']
      (B : BoundaryLangevinDiffusion ι' κ') {R : ℝ}, 1 ≤ R →
      ∀ ζ : EuclideanSpace ℝ ι', |fderiv ℝ (freqCutoff R) ζ (bdryProjOp B ζ)| ≤ M := by
  have hsupp : HasCompactSupport (deriv freqUnitBump) := freqUnitBump.hasCompactSupport.deriv
  have hcont : Continuous (fun t : ℝ ↦ |deriv freqUnitBump t|) :=
    ((freqUnitBump.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨t₀, ht₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hsupp.abs
  refine ⟨4 * |deriv freqUnitBump t₀|, by positivity, fun {ι' κ'} _ _ _ B {R} hR ζ ↦ ?_⟩
  rw [(hasFDerivAt_freqCutoff R ζ).fderiv]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  by_cases hgt : 2 < ‖ζ‖ ^ 2 / R ^ 2
  · have hzero : deriv freqUnitBump (‖ζ‖ ^ 2 / R ^ 2) = 0 := by
      have hev : (freqUnitBump : ℝ → ℝ) =ᶠ[𝓝 (‖ζ‖ ^ 2 / R ^ 2)] 0 := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
        have ht2 : 2 < t := ht
        exact freqUnitBump.zero_of_le_dist (by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact le_of_lt ht2)
      simpa using hev.deriv_eq
    rw [hzero, zero_mul, zero_mul, abs_zero]
    positivity
  · push Not at hgt
    have hRpos : 0 < R := by linarith
    have hζsq : ‖ζ‖ ^ 2 ≤ 2 * R ^ 2 := (div_le_iff₀ (by positivity)).mp hgt
    have hbd_eq : inner ℝ ζ (bdryProjOp B ζ) = (ζ B.iMinus) ^ 2 + (ζ B.iPlus) ^ 2 := by
      rw [bdryProjOp_apply, inner_add_right, inner_smul_right, inner_smul_right,
        EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
      simp [sq]
    have hbd_nn : 0 ≤ inner ℝ ζ (bdryProjOp B ζ) := by rw [hbd_eq]; positivity
    have hbd_le : inner ℝ ζ (bdryProjOp B ζ) ≤ ‖ζ‖ ^ 2 := by
      rw [hbd_eq, euc_norm_sq_eq_sum]
      have hsub : ({B.iMinus, B.iPlus} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ sq_nonneg (ζ i)
      rwa [Finset.sum_pair B.iMinus_ne_iPlus] at hsum
    have h2R_nn : (0 : ℝ) ≤ 2 / R ^ 2 := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg h2R_nn, abs_of_nonneg hbd_nn]
    have hfrac : (2 / R ^ 2) * inner ℝ ζ (bdryProjOp B ζ) ≤ 4 := by
      calc (2 / R ^ 2) * inner ℝ ζ (bdryProjOp B ζ)
          ≤ (2 / R ^ 2) * (2 * R ^ 2) :=
            mul_le_mul_of_nonneg_left (hbd_le.trans hζsq) h2R_nn
        _ = 4 := by field_simp; ring
    calc |deriv freqUnitBump (‖ζ‖ ^ 2 / R ^ 2)| * (2 / R ^ 2) * inner ℝ ζ (bdryProjOp B ζ)
        = |deriv freqUnitBump (‖ζ‖ ^ 2 / R ^ 2)| *
            ((2 / R ^ 2) * inner ℝ ζ (bdryProjOp B ζ)) := by ring
      _ ≤ |deriv freqUnitBump t₀| * 4 :=
          mul_le_mul (ht₀ _) hfrac (by positivity) (abs_nonneg _)
      _ = 4 * |deriv freqUnitBump t₀| := mul_comm _ _

private lemma norm_fourier_fpOp_cutoff_le [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {R : ℝ}, 1 ≤ R →
      ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
        (∀ ζ, (𝓕 u) ζ = (freqCutoff R ζ : ℂ) *
          measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ) →
        ∀ ζ : EuclideanSpace ℝ ι,
          ‖(𝓕 (fpOp B hA₀ hX u)) ζ‖ ≤
            K * ‖measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ‖ := by
  obtain ⟨M, hM_nn, hM⟩ := exists_freqCutoff_bdry_bound
  refine ⟨B.γTilde * M, mul_nonneg B.γTilde_pos.le hM_nn, fun {R} hR u hu ζ ↦ ?_⟩
  set ν_E := ν.map (@WithLp.toLp 2 (ι → ℝ))
  set ψ := measFourier ν_E
  have hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E :=
    fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_measFourier ν_E hmom
  have hψ_diff : Differentiable ℝ ψ := hψ_smooth.differentiable (by simp)
  have hg_smooth : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ ι ↦ (freqCutoff R ξ : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_freqCutoff R)
  have hg_diff : Differentiable ℝ (fun ξ : EuclideanSpace ℝ ι ↦ (freqCutoff R ξ : ℂ)) :=
    hg_smooth.differentiable (by simp)
  have hfu_eq : ((𝓕 u : 𝓢(EuclideanSpace ℝ ι, ℂ)) : EuclideanSpace ℝ ι → ℂ) =
      fun ξ ↦ (freqCutoff R ξ : ℂ) * ψ ξ := funext hu
  have hfd_g : ∀ (ξ v : EuclideanSpace ℝ ι),
      fderiv ℝ (fun η : EuclideanSpace ℝ ι ↦ (freqCutoff R η : ℂ)) ξ v =
        (fderiv ℝ (freqCutoff R) ξ v : ℂ) := fun ξ v ↦ by
    have h := Complex.ofRealCLM.hasFDerivAt.comp ξ
      ((contDiff_freqCutoff R).differentiable (by simp) ξ).hasFDerivAt
    exact congrArg (fun L ↦ L v) h.fderiv
  have hlin_mul : ∀ (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
      (ξ : EuclideanSpace ℝ ι),
      linVecFieldOp A (𝓕 u) ξ =
        (freqCutoff R ξ : ℂ) * fderiv ℝ ψ ξ (A ξ) +
          (fderiv ℝ (freqCutoff R) ξ (A ξ) : ℂ) * ψ ξ := fun A ξ ↦ by
    rw [linVecFieldOp_apply, hfu_eq]
    have hmul := (hg_diff ξ).hasFDerivAt.fun_mul (hψ_diff ξ).hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hfd_g]
    ring
  have hlin_skew : ∀ {A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
      (hsk : LinearMap.adjoint A = -A) (ξ : EuclideanSpace ℝ ι),
      linVecFieldOp A (𝓕 u) ξ =
        (freqCutoff R ξ : ℂ) * fderiv ℝ ψ ξ (A ξ) := fun hsk ξ ↦ by
    rw [hlin_mul, fderiv_freqCutoff_skew R hsk ξ]
    simp
  have hlin_skew2 : ∀ {A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
      (hsk : LinearMap.adjoint A = -A),
      linVecFieldOp A (linVecFieldOp A (𝓕 u)) ζ =
        (freqCutoff R ζ : ℂ) *
          fderiv ℝ (fun ξ ↦ fderiv ℝ ψ ξ (A ξ)) ζ (A ζ) := fun {A} hsk ↦ by
    rw [linVecFieldOp_apply, show (linVecFieldOp A (𝓕 u) : EuclideanSpace ℝ ι → ℂ) =
      fun ξ ↦ (freqCutoff R ξ : ℂ) * fderiv ℝ ψ ξ (A ξ) from funext (hlin_skew hsk)]
    let Ac : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := A.toContinuousLinearMap
    have hfd_ψ_c1 : ContDiff ℝ 1 (fderiv ℝ ψ) :=
      hψ_smooth.fderiv_right (m := 1) (by simp)
    have hd2 : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ ψ ξ (A ξ)) ζ :=
      (hfd_ψ_c1.clm_apply (Ac.contDiff (n := 1))).differentiable one_ne_zero ζ
    have hmul := (hg_diff ζ).hasFDerivAt.fun_mul hd2.hasFDerivAt
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, hfd_g,
      fderiv_freqCutoff_skew R hsk ζ, Complex.ofReal_zero, mul_zero, add_zero]
  have hFp : (𝓕 (fpOp B hA₀ hX u)) ζ =
      (B.γTilde : ℂ) * (fderiv ℝ (freqCutoff R) ζ (bdryProjOp B ζ) : ℂ) * ψ ζ := by
    rw [fourier_fpOp_apply]
    have hX2 : ∀ k : κ,
        linVecFieldOp (eucLinOf (hX k)) (linVecFieldOp (eucLinOf (hX k)) (𝓕 u)) ζ =
        (freqCutoff R ζ : ℂ) * fderiv ℝ (fun ξ ↦ fderiv ℝ ψ ξ (eucLinOf (hX k) ξ)) ζ
          (eucLinOf (hX k) ζ) := fun k ↦
      hlin_skew2 (eucLinOf_skew (hX k) (B.sum_mul_X_eq_zero k))
    have hA0 : linVecFieldOp (eucLinOf hA₀) (𝓕 u) ζ =
        (freqCutoff R ζ : ℂ) * fderiv ℝ ψ ζ (eucLinOf hA₀ ζ) :=
      hlin_skew (eucLinOf_skew hA₀ B.sum_mul_A₀_eq_zero) ζ
    have hbd := hlin_mul (bdryProjOp B) ζ
    simp_rw [hX2]
    rw [hA0, hbd, hu ζ, ← Finset.mul_sum]
    have hpde := fourier_pde_measFourier B hA₀ hX hν ζ
    linear_combination (freqCutoff R ζ : ℂ) * hpde
  rw [hFp, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg B.γTilde_pos.le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hM B hR ζ) B.γTilde_pos.le) (norm_nonneg _)

private lemma bessel_norm_sq_bound_of_mul {ψ : EuclideanSpace ℝ ι → ℂ} {s K : ℝ}
    (w : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hK_w : ∀ ζ : EuclideanSpace ℝ ι, ‖(𝓕 w) ζ‖ ≤ K * ‖ψ ζ‖)
    (hs : Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) volume) :
    ‖(nessBsOp s w).toLp 2 volume‖ ^ 2 ≤
      K ^ 2 * ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 := by
  rw [norm_nessBsOp_toLp_sq, ← integral_const_mul]
  refine integral_mono_of_nonneg
    (ae_of_all _ fun ζ ↦ mul_nonneg (Real.rpow_nonneg (by positivity) s) (sq_nonneg _))
    (hs.const_mul (K ^ 2)) (ae_of_all _ fun ζ ↦ ?_)
  have hb := hK_w ζ
  calc (1 + ‖ζ‖ ^ 2) ^ s * ‖(𝓕 w) ζ‖ ^ 2
      ≤ (1 + ‖ζ‖ ^ 2) ^ s * (K * ‖ψ ζ‖) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
          (Real.rpow_nonneg (by positivity) s)
    _ = K ^ 2 * ((1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) := by ring

private lemma sq_le_of_le_mul_add {C K a b c I : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hI : 0 ≤ I)
    (habc : a ≤ C * (b + c)) (hb2 : b ^ 2 ≤ K ^ 2 * I) (hc2 : c ^ 2 ≤ I) :
    a ^ 2 ≤ (C * (K + 1)) ^ 2 * I := by
  have hb' : b ≤ K * Real.sqrt I := by
    have h1 : b ^ 2 ≤ (K * Real.sqrt I) ^ 2 := by rwa [mul_pow, Real.sq_sqrt hI]
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb).symm
      _ ≤ Real.sqrt ((K * Real.sqrt I) ^ 2) := Real.sqrt_le_sqrt h1
      _ = K * Real.sqrt I := Real.sqrt_sq (mul_nonneg hK (Real.sqrt_nonneg I))
  have hc' : c ≤ Real.sqrt I := (Real.sqrt_sq hc).symm.trans_le (Real.sqrt_le_sqrt hc2)
  have ha' : a ≤ C * (K + 1) * Real.sqrt I := by
    calc a ≤ C * (b + c) := habc
      _ ≤ C * (K * Real.sqrt I + Real.sqrt I) :=
          mul_le_mul_of_nonneg_left (add_le_add hb' hc') hC
      _ = C * (K + 1) * Real.sqrt I := by ring
  calc a ^ 2 ≤ (C * (K + 1) * Real.sqrt I) ^ 2 := pow_le_pow_left₀ ha ha' 2
    _ = (C * (K + 1)) ^ 2 * (Real.sqrt I) ^ 2 := mul_pow _ _ _
    _ = (C * (K + 1)) ^ 2 * I := by rw [Real.sq_sqrt hI]

private lemma integrable_bessel_fourier_sq (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s * ‖(𝓕 u) ζ‖ ^ 2) volume := by
  refine (schwartz_integrable_norm_sq (𝓕 (nessBsOp s u))).congr (ae_of_all _ fun ζ ↦ ?_)
  dsimp only
  have h1 : (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := add_nonneg zero_le_one (sq_nonneg _)
  rw [fourier_nessBsOp_apply, norm_mul, mul_pow, nessBsWeight_apply, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg h1 _), ← Real.rpow_natCast,
    ← Real.rpow_mul h1]
  have hexp : s / 2 * ((2 : ℕ) : ℝ) = s := by norm_num
  rw [hexp]

private lemma lintegral_ofReal_bessel_eq (s : ℝ) (u : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∫⁻ ζ : EuclideanSpace ℝ ι, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ s * ‖(𝓕 u) ζ‖ ^ 2) =
      ENNReal.ofReal (‖(nessBsOp s u).toLp 2 volume‖ ^ 2) := by
  have hnn : ∀ᵐ ζ : EuclideanSpace ℝ ι ∂volume,
      0 ≤ (1 + ‖ζ‖ ^ 2) ^ s * ‖(𝓕 u) ζ‖ ^ 2 :=
    ae_of_all _ fun ζ ↦
      mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _) (sq_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_bessel_fourier_sq s u) hnn,
    norm_nessBsOp_toLp_sq]

private lemma lintegral_indicator_bessel_le_of_schwartz
    {ψ : EuclideanSpace ℝ ι → ℂ} {ε s C K R : ℝ}
    (hC : 0 ≤ C) (hK_nn : 0 ≤ K) (hRpos : 0 < R)
    (u w : 𝓢(EuclideanSpace ℝ ι, ℂ))
    (hFu : ∀ ζ, (𝓕 u) ζ = (freqCutoff R ζ : ℂ) * ψ ζ)
    (hgain_u : ‖(nessBsOp (s + ε) u).toLp 2 volume‖ ≤
      C * (‖(nessBsOp s w).toLp 2 volume‖ + ‖(nessBsOp s u).toLp 2 volume‖))
    (hK_w : ∀ ζ : EuclideanSpace ℝ ι, ‖(𝓕 w) ζ‖ ≤ K * ‖ψ ζ‖)
    (hs : Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) volume) :
    ∫⁻ ζ : EuclideanSpace ℝ ι,
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) R).indicator
        (fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s + ε) * ‖ψ ζ‖ ^ 2)) ζ ≤
      ENNReal.ofReal ((C * (K + 1)) ^ 2 *
        ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) := by
  have hI_nn : 0 ≤ ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 :=
    integral_nonneg fun ζ ↦
      mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) s) (sq_nonneg _)
  have hPu_sq := bessel_norm_sq_bound_of_mul w hK_w hs
  have hu_sq : ‖(nessBsOp s u).toLp 2 volume‖ ^ 2 ≤
      ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 := by
    have h1 := bessel_norm_sq_bound_of_mul (K := 1) u (fun ζ ↦ by
      rw [hFu ζ, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (freqCutoff_nonneg R ζ), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (freqCutoff_le_one R ζ)) hs
    rw [one_pow, one_mul] at h1
    exact h1
  have hgain_sq : ‖(nessBsOp (s + ε) u).toLp 2 volume‖ ^ 2 ≤
      (C * (K + 1)) ^ 2 *
        ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 :=
    sq_le_of_le_mul_add hC hK_nn (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hI_nn
      hgain_u hPu_sq hu_sq
  have hpt_ind : ∀ ζ : EuclideanSpace ℝ ι,
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) R).indicator
        (fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s + ε) * ‖ψ ζ‖ ^ 2)) ζ ≤
      ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s + ε) * ‖(𝓕 u) ζ‖ ^ 2) := fun ζ ↦ by
    by_cases hmem : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) R
    · have hnorm : ‖ζ‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hmem
      rw [Set.indicator_of_mem hmem, hFu ζ, freqCutoff_eq_one_of_norm_le hRpos hnorm,
        Complex.ofReal_one, one_mul]
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  exact ((lintegral_mono hpt_ind).trans_eq (lintegral_ofReal_bessel_eq (s + ε) u)).trans
    (ENNReal.ofReal_le_ofReal hgain_sq)

private lemma lintegral_indicator_bessel_le [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ)
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ψ : EuclideanSpace ℝ ι → ℂ} (hψ_smooth : ContDiff ℝ ∞ ψ)
    {ε s C K R : ℝ} (hC : 0 ≤ C) (hK_nn : 0 ≤ K) (hR1 : 1 ≤ R)
    (hgain : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (s + ε) u).toLp 2 volume‖ ≤
        C * (‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
          ‖(nessBsOp s u).toLp 2 volume‖))
    (hK : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      (∀ ζ, (𝓕 u) ζ = (freqCutoff R ζ : ℂ) * ψ ζ) →
      ∀ ζ : EuclideanSpace ℝ ι, ‖(𝓕 (fpOp B hA₀ hX u)) ζ‖ ≤ K * ‖ψ ζ‖)
    (hs : Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) volume) :
    ∫⁻ ζ : EuclideanSpace ℝ ι,
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) R).indicator
        (fun ζ ↦ ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (s + ε) * ‖ψ ζ‖ ^ 2)) ζ ≤
      ENNReal.ofReal ((C * (K + 1)) ^ 2 *
        ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) := by
  have hRpos : 0 < R := by linarith
  have hsupp_v : HasCompactSupport
      (fun ζ : EuclideanSpace ℝ ι ↦ (freqCutoff R ζ : ℂ) * ψ ζ) :=
    ((hasCompactSupport_freqCutoff hRpos).comp_left Complex.ofReal_zero).mul_right
  have hsmooth_v : ContDiff ℝ ∞
      (fun ζ : EuclideanSpace ℝ ι ↦ (freqCutoff R ζ : ℂ) * ψ ζ) :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_freqCutoff R)).mul hψ_smooth
  let v : 𝓢(EuclideanSpace ℝ ι, ℂ) := hsupp_v.toSchwartzMap hsmooth_v
  let u : 𝓢(EuclideanSpace ℝ ι, ℂ) := 𝓕⁻ v
  have hFu : ∀ ζ, (𝓕 u) ζ = (freqCutoff R ζ : ℂ) * ψ ζ := fun ζ ↦ by
    change (𝓕 (𝓕⁻ v)) ζ = _
    rw [fourier_fourierInv_eq]
    rfl
  exact lintegral_indicator_bessel_le_of_schwartz hC hK_nn hRpos u (fpOp B hA₀ hX u) hFu
    (hgain u) (hK u hFu) hs

private lemma integrable_bessel_measFourier_step [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) {ε s C : ℝ} (hC : 0 ≤ C)
    (hgain : ∀ u : 𝓢(EuclideanSpace ℝ ι, ℂ),
      ‖(nessBsOp (s + ε) u).toLp 2 volume‖ ≤
        C * (‖(nessBsOp s (fpOp B hA₀ hX u)).toLp 2 volume‖ +
          ‖(nessBsOp s u).toLp 2 volume‖))
    (hs : Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s *
        ‖measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ‖ ^ 2) volume) :
    Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ (s + ε) *
        ‖measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ‖ ^ 2) volume := by
  set ν_E := ν.map (@WithLp.toLp 2 (ι → ℝ))
  set ψ := measFourier ν_E
  have hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E :=
    fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
  have hψ_smooth : ContDiff ℝ ∞ ψ := contDiff_measFourier ν_E hmom
  obtain ⟨K, hK_nn, hK⟩ := norm_fourier_fpOp_cutoff_le B hA₀ hX hν
  set Bnd := (C * (K + 1)) ^ 2 *
    ∫ ζ : EuclideanSpace ℝ ι, (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2
  let f : EuclideanSpace ℝ ι → ℝ :=
    fun ζ ↦ (1 + ‖ζ‖ ^ 2) ^ (s + ε) * ‖ψ ζ‖ ^ 2
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun ζ : EuclideanSpace ℝ ι ↦ (1 + ‖ζ‖ ^ 2) ^ (s + ε)) :=
      Continuous.rpow_const (by fun_prop) fun ζ ↦ Or.inl (by positivity)
    exact h1.mul (hψ_smooth.continuous.norm.pow 2)
  have hball_le : ∀ n : ℕ,
      ∫⁻ ζ : EuclideanSpace ℝ ι,
        (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
          (fun ζ ↦ ENNReal.ofReal (f ζ)) ζ ≤ ENNReal.ofReal Bnd := fun n ↦
    lintegral_indicator_bessel_le B hA₀ hX hψ_smooth hC hK_nn
      (by linarith [Nat.cast_nonneg (α := ℝ) n]) hgain
      (fun u hu ↦ hK (by linarith [Nat.cast_nonneg (α := ℝ) n]) u hu) hs
  have hmono : Monotone (fun (n : ℕ) (ζ : EuclideanSpace ℝ ι) ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
        (fun ζ ↦ ENNReal.ofReal (f ζ)) ζ) := fun m n hmn ζ ↦ by
    dsimp only
    by_cases hmem : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((m : ℝ) + 1)
    · have hmem' : ζ ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1) :=
        Metric.closedBall_subset_closedBall
          (by exact_mod_cast Nat.add_le_add_right hmn 1) hmem
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem']
    · rw [Set.indicator_of_notMem hmem]
      exact bot_le
  have hmeas_n : ∀ n : ℕ, Measurable (fun ζ : EuclideanSpace ℝ ι ↦
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
        (fun ζ ↦ ENNReal.ofReal (f ζ)) ζ) := fun n ↦
    (ENNReal.continuous_ofReal.comp hf_cont).measurable.indicator measurableSet_closedBall
  have hsup : (fun ζ : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (f ζ)) =
      fun ζ ↦ ⨆ n : ℕ,
        (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
          (fun ζ ↦ ENNReal.ofReal (f ζ)) ζ := by
    ext ζ
    refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ ζ)
    obtain ⟨n, hn⟩ := exists_nat_ge ‖ζ‖
    refine le_iSup_of_le n ?_
    rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)]
  have hlint_lt : ∫⁻ ζ, ‖f ζ‖ₑ < ⊤ := by
    have heq : (fun ζ : EuclideanSpace ℝ ι ↦ ‖f ζ‖ₑ) =
        fun ζ ↦ ENNReal.ofReal (f ζ) := by
      ext ζ
      rw [Real.eNorm_eq_ofReal (by dsimp only [f]; positivity)]
    rw [heq, hsup, lintegral_iSup hmeas_n hmono]
    exact lt_of_le_of_lt (iSup_le hball_le) ENNReal.ofReal_lt_top
  exact ⟨hf_cont.aestronglyMeasurable, hlint_lt⟩

private lemma integrable_norm_pow_mul_measFourier [DecidableEq ι]
    (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) :
    ∀ k : ℕ, Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      ‖ζ‖ ^ k * ‖measFourier (ν.map (@WithLp.toLp 2 (ι → ℝ))) ζ‖) volume := by
  set ν_E := ν.map (@WithLp.toLp 2 (ι → ℝ))
  set ψ := measFourier ν_E
  have hmom : ∀ n : ℕ, Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ n) ν_E :=
    fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
  have hψ_cont : Continuous ψ := (contDiff_measFourier ν_E hmom).continuous
  set r : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) + 1
  have hr : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < r := lt_add_one _
  have hbase_rpow :
      Integrable (fun ζ : EuclideanSpace ℝ ι ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq hr
  obtain ⟨ε, hε_pos, hsobolev⟩ := B.exists_kohn_sobolev_gain hA₀ hX
  have hstep_n : ∀ n : ℕ, Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ (-r / 2 + (n : ℝ) * ε) * ‖ψ ζ‖ ^ 2) volume := fun n ↦ by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Integrable.mono' hbase_rpow (by
        have h1 : Continuous (fun ζ : EuclideanSpace ℝ ι ↦ (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) :=
          Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
        exact (h1.mul (hψ_cont.norm.pow 2)).aestronglyMeasurable) (ae_of_all _ fun ζ ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hψ1 : ‖ψ ζ‖ ^ 2 ≤ 1 := by
        have h1 := norm_measFourier_le_one ν_E ζ
        nlinarith [norm_nonneg (ψ ζ)]
      nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 by positivity) (-r / 2)]
    | succ n ih =>
      obtain ⟨C, hC_nn, hgain⟩ := hsobolev (-r / 2 + (n : ℝ) * ε)
      have hnext := integrable_bessel_measFourier_step B hA₀ hX hν hC_nn hgain ih
      refine hnext.congr (ae_of_all _ fun ζ ↦ ?_)
      dsimp only [ψ, ν_E]
      congr 2
      push_cast
      ring
  have hall_s : ∀ s : ℝ, Integrable (fun ζ : EuclideanSpace ℝ ι ↦
      (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2) volume := fun s ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt ((s - (-r / 2)) / ε)
    have hle : s ≤ -r / 2 + (n : ℝ) * ε := by
      have h1 := (div_lt_iff₀ hε_pos).mp hn
      linarith
    refine Integrable.mono' (hstep_n n) (by
      have h1 : Continuous (fun ζ : EuclideanSpace ℝ ι ↦ (1 + ‖ζ‖ ^ 2) ^ s) :=
        Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
      exact (h1.mul (hψ_cont.norm.pow 2)).aestronglyMeasurable) (ae_of_all _ fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ζ‖]) hle) (sq_nonneg _)
  intro k
  set s : ℝ := (k : ℝ) + r / 2
  refine Integrable.mono' (((hall_s s).add hbase_rpow).const_mul (1 / 2 : ℝ))
    (by fun_prop) (ae_of_all _ fun ζ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  set a : ℝ := (1 + ‖ζ‖ ^ 2) ^ (s / 2) * ‖ψ ζ‖
  set b : ℝ := (1 + ‖ζ‖ ^ 2) ^ (-r / 4)
  have hab : a * b = (1 + ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖ψ ζ‖ := by
    dsimp only [a, b]
    rw [mul_right_comm, ← Real.rpow_add (by positivity)]
    congr 2
    dsimp only [s]; ring
  have hnorm_le : ‖ζ‖ ^ k ≤ (1 + ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) := by
    have h1 : ‖ζ‖ ^ k = (‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast ‖ζ‖ k, ← Real.rpow_natCast ‖ζ‖ 2,
        ← Real.rpow_mul (norm_nonneg ζ)]
      congr 1; push_cast; ring
    rw [h1]
    exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
  have ha2 : a ^ 2 = (1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 := by
    dsimp only [a]
    rw [mul_pow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 2; push_cast; ring
  have hb2 : b ^ 2 = (1 + ‖ζ‖ ^ 2) ^ (-r / 2) := by
    dsimp only [b]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  have h2ab : a * b ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
  calc ‖ζ‖ ^ k * ‖ψ ζ‖ ≤ (1 + ‖ζ‖ ^ 2) ^ ((k : ℝ) / 2) * ‖ψ ζ‖ :=
        mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _)
    _ = a * b := hab.symm
    _ ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := h2ab
    _ = (1 / 2 : ℝ) * ((1 + ‖ζ‖ ^ 2) ^ s * ‖ψ ζ‖ ^ 2 +
          (1 + ‖ζ‖ ^ 2) ^ (-r / 2)) := by
        rw [ha2, hb2]

end KohnBootstrap

section FourierInversionAndDensity

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma fubini_fourierInv_schwartz (ν_E : Measure (EuclideanSpace ℝ ι))
    [IsProbabilityMeasure ν_E]
    (hψ_int : Integrable (measFourier ν_E) volume)
    (φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) :
    ∫ x : EuclideanSpace ℝ ι, (𝓕⁻ (measFourier ν_E) x) * φ x = ∫ y, φ y ∂ν_E := by
  set ψ := measFourier ν_E
  have hφ_int : Integrable (φ : EuclideanSpace ℝ ι → ℂ) volume := φ.integrable
  have hFφ_int : Integrable
      ((𝓕⁻ φ : 𝓢(EuclideanSpace ℝ ι, ℂ)) : EuclideanSpace ℝ ι → ℂ) volume :=
    (𝓕⁻ φ).integrable
  have hswap1 : ∫ x : EuclideanSpace ℝ ι, (𝓕⁻ ψ x) * φ x =
      ∫ ζ : EuclideanSpace ℝ ι, ψ ζ * (𝓕⁻ φ) ζ := by
    have hprod : Integrable (Function.uncurry fun x ζ : EuclideanSpace ℝ ι ↦
        (Real.fourierChar (inner ℝ x ζ) : ℂ) * ψ ζ * φ x) (volume.prod volume) := by
      have hdom : Integrable (Function.uncurry fun x ζ : EuclideanSpace ℝ ι ↦
          ‖φ x‖ * ‖ψ ζ‖) (volume.prod volume) := hφ_int.norm.mul_prod hψ_int.norm
      refine Integrable.mono' hdom ?_ (ae_of_all _ fun ⟨x, ζ⟩ ↦ ?_)
      · have hchar : Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
            (Real.fourierChar (inner ℝ p.1 p.2) : ℂ)) :=
          continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_inner.comp (continuous_fst.prodMk continuous_snd)))
        exact (hchar.aestronglyMeasurable.mul hψ_int.1.comp_snd).mul hφ_int.1.comp_fst
      · simp only [Function.uncurry_apply_pair, norm_mul, Circle.norm_coe, one_mul]
        exact le_of_eq (mul_comm _ _)
    have hlhs : ∫ x : EuclideanSpace ℝ ι, (𝓕⁻ ψ x) * φ x =
        ∫ x : EuclideanSpace ℝ ι, ∫ ζ : EuclideanSpace ℝ ι,
          (Real.fourierChar (inner ℝ x ζ) : ℂ) * ψ ζ * φ x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Real.fourierInv_eq, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp [Circle.smul_def, real_inner_comm]
    have hrhs : ∫ ζ : EuclideanSpace ℝ ι, ψ ζ * (𝓕⁻ φ) ζ =
        ∫ ζ : EuclideanSpace ℝ ι, ∫ x : EuclideanSpace ℝ ι,
          (Real.fourierChar (inner ℝ x ζ) : ℂ) * ψ ζ * φ x := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      dsimp only
      rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      ring
    rw [hlhs, hrhs]
    exact integral_integral_swap hprod
  have hswap2 : ∫ ζ : EuclideanSpace ℝ ι, ψ ζ * (𝓕⁻ φ) ζ = ∫ y, φ y ∂ν_E := by
    have hprod : Integrable (Function.uncurry fun ζ y : EuclideanSpace ℝ ι ↦
        (Real.fourierChar (-inner ℝ y ζ) : ℂ) * (𝓕⁻ φ) ζ) (volume.prod ν_E) := by
      have hdom : Integrable (Function.uncurry fun ζ y : EuclideanSpace ℝ ι ↦
          ‖(𝓕⁻ φ) ζ‖ * (1 : ℝ)) (volume.prod ν_E) :=
        hFφ_int.norm.mul_prod (integrable_const (1 : ℝ))
      refine Integrable.mono' hdom ?_ (ae_of_all _ fun ⟨ζ, y⟩ ↦ ?_)
      · exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp
            (continuous_neg.comp
              (continuous_inner.comp
                (continuous_snd.prodMk continuous_fst))))).aestronglyMeasurable.mul
            hFφ_int.1.comp_fst
      · simp
    have hlhs : ∫ ζ : EuclideanSpace ℝ ι, ψ ζ * (𝓕⁻ φ) ζ =
        ∫ ζ : EuclideanSpace ℝ ι, (∫ y : EuclideanSpace ℝ ι,
          (Real.fourierChar (-inner ℝ y ζ) : ℂ) * (𝓕⁻ φ) ζ ∂ν_E) := by
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      dsimp only [ψ]
      rw [measFourier_apply, ← integral_mul_const]
    have hrhs : ∫ y : EuclideanSpace ℝ ι, φ y ∂ν_E =
        ∫ y : EuclideanSpace ℝ ι, (∫ ζ : EuclideanSpace ℝ ι,
          (Real.fourierChar (-inner ℝ y ζ) : ℂ) * (𝓕⁻ φ) ζ) ∂ν_E := by
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      dsimp only
      have hinv : φ y = (𝓕 (𝓕⁻ φ)) y := by rw [fourier_fourierInv_eq]
      rw [hinv, SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
      simp [Circle.smul_def, real_inner_comm]
    rw [hlhs, hrhs]
    exact integral_integral_swap hprod
  exact hswap1.trans hswap2

private lemma continuous_nonneg_of_integral_bump_nonneg {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f)
    (h : ∀ b : ContDiffBump (0 : EuclideanSpace ℝ ι), ∀ x₀ : EuclideanSpace ℝ ι,
      0 ≤ ∫ x, f x * b (x - x₀)) : ∀ x₀, 0 ≤ f x₀ := fun x₀ ↦ by
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {x : EuclideanSpace ℝ ι | f x < 0} := isOpen_lt hf continuous_const
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hlt
  let b : ContDiffBump (0 : EuclideanSpace ℝ ι) := ⟨r / 2, r, by positivity, by linarith⟩
  have hneg_int : ∫ x, f x * b (x - x₀) < 0 := by
    have hsupp : HasCompactSupport (fun x ↦ f x * b (x - x₀)) :=
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)).mul_left
    have hint : Integrable (fun x ↦ f x * b (x - x₀)) volume :=
      (hf.mul (b.continuous.comp (continuous_sub_right x₀))).integrable_of_hasCompactSupport hsupp
    have hle0 : ∀ x, f x * b (x - x₀) ≤ 0 := fun x ↦ by
      by_cases hmem : x ∈ Metric.ball x₀ r
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (hball hmem)) b.nonneg
      · have hdist : r ≤ dist (x - x₀) 0 := by
          rw [dist_zero_right, ← dist_eq_norm]
          exact not_lt.mp hmem
        rw [b.zero_of_le_dist hdist, mul_zero]
    have hpos_neg : 0 < ∫ x, -(f x * b (x - x₀)) := by
      refine integral_pos_of_integrable_nonneg_ne_zero (x := x₀)
        ((hf.mul (b.continuous.comp (continuous_sub_right x₀))).neg)
        hint.neg (fun x ↦ neg_nonneg.mpr (hle0 x)) ?_
      simp only [sub_self, ne_eq, neg_eq_zero, mul_eq_zero, not_or]
      have hb0 : (b 0 : ℝ) = 1 :=
        b.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
      exact ⟨ne_of_lt hlt, by linarith⟩
    rw [integral_neg] at hpos_neg
    linarith
  linarith [h b x₀]

private lemma continuous_eq_zero_of_integral_bump_eq_zero {f : EuclideanSpace ℝ ι → ℝ}
    (hf : Continuous f)
    (h : ∀ b : ContDiffBump (0 : EuclideanSpace ℝ ι), ∀ x₀ : EuclideanSpace ℝ ι,
      ∫ x, f x * b (x - x₀) = 0) : ∀ x₀, f x₀ = 0 := fun x₀ ↦ by
  have hge := continuous_nonneg_of_integral_bump_nonneg hf fun b x₀ ↦ le_of_eq (h b x₀).symm
  have hle := continuous_nonneg_of_integral_bump_nonneg hf.neg fun b x₀ ↦ by
    have : (fun x ↦ (-f) x * b (x - x₀)) = fun x ↦ -(f x * b (x - x₀)) := by
      ext x; simp [Pi.neg_apply]
    rw [this, integral_neg, h b x₀, neg_zero]
  have hle' : 0 ≤ -f x₀ := hle x₀
  linarith [hge x₀, hle']

private lemma exists_smooth_density_aux [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ)
    [B.IsHypoelliptic] (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} [IsProbabilityMeasure ν]
    (hν : IsGeneratorStationaryMeasure B ν) :
    ∃ ρ : (ι → ℝ) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume ∧
      ∫ x, ρ x ∂volume = 1 ∧
      ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      ∀ x, B.unscaledAdjointAt0 ρ x = 0 := by
  set ν_E := ν.map (@WithLp.toLp 2 (ι → ℝ))
  set ψ := measFourier ν_E
  have hψ_mom : ∀ k : ℕ,
      Integrable (fun ζ : EuclideanSpace ℝ ι ↦ ‖ζ‖ ^ k * ‖ψ ζ‖) volume :=
    integrable_norm_pow_mul_measFourier B hA₀ hX hν
  have hψ_int : Integrable ψ volume := by
    have h0 := hψ_mom 0
    simp only [pow_zero, one_mul] at h0
    have hmom_ν := fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
    exact (integrable_norm_iff
      (contDiff_measFourier ν_E hmom_ν).continuous.aestronglyMeasurable).mp h0
  set ρ_C : EuclideanSpace ℝ ι → ℂ := 𝓕⁻ ψ
  have hρC_smooth : ContDiff ℝ ∞ ρ_C := by
    have hF : ContDiff ℝ ∞ (𝓕 ψ) :=
      VectorFourier.contDiff_fourierIntegral (innerSL ℝ) fun n _ ↦ hψ_mom n
    have heq : ρ_C = fun x ↦ (𝓕 ψ) (-x) := by
      ext x; exact Real.fourierInv_eq_fourier_neg ψ x
    rw [heq]
    exact hF.comp contDiff_neg
  have hduality_real : ∀ φ_r : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ ∞ φ_r → HasCompactSupport φ_r →
      ∫ x, ρ_C x * (φ_r x : ℂ) =
        ((∫ y, φ_r y ∂ν_E : ℝ) : ℂ) := fun φ_r hsm hsupp ↦ by
    let φ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
      (hsupp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsm)
    have hfub := fubini_fourierInv_schwartz ν_E hψ_int φ
    have hφ_int : Integrable φ_r ν_E := hsm.continuous.integrable_of_hasCompactSupport hsupp
    have h1 : ∫ y, φ y ∂ν_E = ((∫ y, φ_r y ∂ν_E : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm hφ_int
    exact hfub.trans h1
  have him_zero : ∀ x, (ρ_C x).im = 0 := by
    apply continuous_eq_zero_of_integral_bump_eq_zero
      (Complex.continuous_im.comp hρC_smooth.continuous)
    intro b x₀
    let φ_r : EuclideanSpace ℝ ι → ℝ := fun x ↦ b (x - x₀)
    have hsm : ContDiff ℝ ∞ φ_r := b.contDiff.comp (contDiff_id.sub contDiff_const)
    have hsupp : HasCompactSupport φ_r :=
      b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)
    have h1 := congrArg Complex.im (hduality_real φ_r hsm hsupp)
    have hint : Integrable (fun x ↦ ρ_C x * (φ_r x : ℂ)) volume :=
      (hρC_smooth.continuous.mul
        (Complex.continuous_ofReal.comp hsm.continuous)).integrable_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero).mul_left
    rw [Complex.ofReal_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint] at h1
    simpa [φ_r] using h1
  set ρ_E : EuclideanSpace ℝ ι → ℝ := fun x ↦ (ρ_C x).re
  have hρE_smooth : ContDiff ℝ ∞ ρ_E := Complex.reCLM.contDiff.comp hρC_smooth
  have hρC_eq : ∀ x, ρ_C x = (ρ_E x : ℂ) := fun x ↦
    Complex.ext rfl (by simp [him_zero x])
  have hduality_E : ∀ φ_r : EuclideanSpace ℝ ι → ℝ,
      ContDiff ℝ ∞ φ_r → HasCompactSupport φ_r →
      ∫ x, ρ_E x * φ_r x = ∫ y, φ_r y ∂ν_E := fun φ_r hsm hsupp ↦ by
    have h1 := congrArg Complex.re (hduality_real φ_r hsm hsupp)
    have hint : Integrable (fun x ↦ ρ_C x * (φ_r x : ℂ)) volume :=
      (hρC_smooth.continuous.mul
        (Complex.continuous_ofReal.comp hsm.continuous)).integrable_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero).mul_left
    rw [Complex.ofReal_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint] at h1
    simpa [ρ_E] using h1
  have hρE_nonneg : ∀ x, 0 ≤ ρ_E x := by
    apply continuous_nonneg_of_integral_bump_nonneg hρE_smooth.continuous
    intro b x₀
    rw [hduality_E (fun x ↦ b (x - x₀)) (b.contDiff.comp (contDiff_id.sub contDiff_const))
      (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀))]
    exact integral_nonneg fun _ ↦ b.nonneg
  have hρE_int : Integrable ρ_E volume := by
    have hball_le : ∀ n : ℕ,
        ∫⁻ x : EuclideanSpace ℝ ι,
          (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
            (fun x ↦ ENNReal.ofReal (ρ_E x)) x ≤ 1 := fun n ↦ by
      let b : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
        ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
      have hint_b : Integrable (fun x ↦ ρ_E x * b x) volume :=
        (hρE_smooth.continuous.mul b.continuous).integrable_of_hasCompactSupport
          b.hasCompactSupport.mul_left
      have hle_ind : ∀ x : EuclideanSpace ℝ ι,
          (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
            (fun x ↦ ENNReal.ofReal (ρ_E x)) x ≤ ENNReal.ofReal (ρ_E x * b x) := fun x ↦ by
        by_cases hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)
        · rw [Set.indicator_of_mem hmem, b.one_of_mem_closedBall hmem, mul_one]
        · rw [Set.indicator_of_notMem hmem]; exact bot_le
      have hint_ν : ∫ y, b y ∂ν_E ≤ 1 := by
        have hle1 : ∫ y, b y ∂ν_E ≤ ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂ν_E :=
          integral_mono (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport)
            (integrable_const (1 : ℝ)) fun y ↦ b.le_one
        simpa using hle1
      calc ∫⁻ x, (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
              (fun x ↦ ENNReal.ofReal (ρ_E x)) x
          ≤ ∫⁻ x, ENNReal.ofReal (ρ_E x * b x) := lintegral_mono hle_ind
        _ = ENNReal.ofReal (∫ x, ρ_E x * b x) :=
            (ofReal_integral_eq_lintegral_ofReal hint_b
              (ae_of_all _ fun x ↦ mul_nonneg (hρE_nonneg x) b.nonneg)).symm
        _ = ENNReal.ofReal (∫ y, b y ∂ν_E) := by
            rw [hduality_E b b.contDiff b.hasCompactSupport]
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal hint_ν
        _ = 1 := ENNReal.ofReal_one
    have hmono : Monotone (fun (n : ℕ) (x : EuclideanSpace ℝ ι) ↦
        (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
          (fun x ↦ ENNReal.ofReal (ρ_E x)) x) := fun m n hmn x ↦ by
      dsimp only
      by_cases hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((m : ℝ) + 1)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem
          (Metric.closedBall_subset_closedBall
            (by exact_mod_cast Nat.add_le_add_right hmn 1) hmem)]
      · rw [Set.indicator_of_notMem hmem]; exact bot_le
    have hmeas_n : ∀ n : ℕ, Measurable (fun x : EuclideanSpace ℝ ι ↦
        (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
          (fun x ↦ ENNReal.ofReal (ρ_E x)) x) := fun n ↦
      (ENNReal.continuous_ofReal.comp hρE_smooth.continuous).measurable.indicator
        measurableSet_closedBall
    have hsup : (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (ρ_E x)) =
        fun x ↦ ⨆ n : ℕ,
          (Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1)).indicator
            (fun x ↦ ENNReal.ofReal (ρ_E x)) x := by
      ext x
      refine le_antisymm ?_ (iSup_le fun n ↦ Set.indicator_le_self _ _ x)
      obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
      refine le_iSup_of_le n ?_
      rw [Set.indicator_of_mem (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)]
    refine ⟨hρE_smooth.continuous.aestronglyMeasurable, ?_⟩
    change ∫⁻ x, ‖ρ_E x‖ₑ < ⊤
    have heq : (fun x : EuclideanSpace ℝ ι ↦ ‖ρ_E x‖ₑ) =
        fun x ↦ ENNReal.ofReal (ρ_E x) := by
      ext x; exact Real.eNorm_eq_ofReal (hρE_nonneg x)
    rw [heq, hsup, lintegral_iSup hmeas_n hmono]
    exact lt_of_le_of_lt (iSup_le hball_le) ENNReal.one_lt_top
  have hρE_int_eq_one : ∫ x, ρ_E x = 1 := by
    let bn : ℕ → ContDiffBump (0 : EuclideanSpace ℝ ι) :=
      fun n ↦ ⟨(n : ℝ) + 1, (n : ℝ) + 2, by positivity, by linarith⟩
    have ht_lhs : Tendsto (fun n : ℕ ↦ ∫ x, ρ_E x * bn n x) atTop
        (𝓝 (∫ x, ρ_E x)) := by
      refine tendsto_integral_of_dominated_convergence ρ_E
        (fun n ↦ (hρE_smooth.continuous.mul (bn n).continuous).aestronglyMeasurable) hρE_int
        (fun n ↦ ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (hρE_nonneg x) (bn n).nonneg)]
          exact mul_le_of_le_one_right (hρE_nonneg x) (bn n).le_one)
        (ae_of_all _ fun x ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      rw [(bn n).one_of_mem_closedBall hmem, mul_one]
    have ht_rhs : Tendsto (fun n : ℕ ↦ ∫ y, bn n y ∂ν_E) atTop (𝓝 (1 : ℝ)) := by
      have h1 : (1 : ℝ) = ∫ _ : EuclideanSpace ℝ ι, (1 : ℝ) ∂ν_E := by simp
      rw [h1]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (bn n).continuous.aestronglyMeasurable) (integrable_const (1 : ℝ))
        (fun n ↦ ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (bn n).nonneg]; exact (bn n).le_one)
        (ae_of_all _ fun y ↦ ?_)
      obtain ⟨N, hN⟩ := exists_nat_ge ‖y‖
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hmem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ((n : ℝ) + 1) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
      exact (bn n).one_of_mem_closedBall hmem
    have heq : (fun n : ℕ ↦ ∫ x, ρ_E x * bn n x) = fun n ↦ ∫ y, bn n y ∂ν_E :=
      funext fun n ↦ hduality_E (bn n) (bn n).contDiff (bn n).hasCompactSupport
    rw [heq] at ht_lhs
    exact tendsto_nhds_unique ht_lhs ht_rhs
  have hν_E_eq : ν_E = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_E x)) := by
    set μ_ρ : Measure (EuclideanSpace ℝ ι) :=
      volume.withDensity (fun x ↦ ENNReal.ofReal (ρ_E x))
    have hfin_ρ : IsFiniteMeasure μ_ρ := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hρE_int (ae_of_all _ hρE_nonneg), hρE_int_eq_one,
        ENNReal.ofReal_one]
      exact ENNReal.one_lt_top
    have hFψ_int : Integrable (𝓕 ψ) volume := by
      have hρC_int : Integrable ρ_C volume := by
        have h := Complex.ofRealCLM.integrable_comp hρE_int
        exact h.congr (ae_of_all _ fun x ↦ (hρC_eq x).symm)
      have heq : 𝓕 ψ = fun x ↦ ρ_C (-x) := by
        ext x
        rw [show ρ_C (-x) = 𝓕⁻ ψ (-x) from rfl, Real.fourierInv_eq_fourier_neg, neg_neg]
      rw [heq]
      exact hρC_int.comp_neg
    have hmom_ν := fun n ↦ integrable_norm_pow_pushforward B hA₀ hX hν n
    have hinv_ψ : 𝓕 ρ_C = ψ :=
      (contDiff_measFourier ν_E hmom_ν).continuous.fourier_fourierInv_eq hψ_int hFψ_int
    refine @Measure.ext_of_charFun (EuclideanSpace ℝ ι) _ ν_E μ_ρ _ _ _ _ _
      inferInstance hfin_ρ ?_
    ext t
    rw [charFun_eq_fourierIntegral', charFun_eq_fourierIntegral']
    have h1 : VectorFourier.fourierIntegral Real.fourierChar ν_E
        (innerₗ (EuclideanSpace ℝ ι)) (1 : EuclideanSpace ℝ ι → ℂ)
        (-(2 * Real.pi)⁻¹ • t) = ψ (-(2 * Real.pi)⁻¹ • t) := by
      dsimp only [ψ]
      rw [measFourier_apply]
      simp [VectorFourier.fourierIntegral, Circle.smul_def]
    have h2 : VectorFourier.fourierIntegral Real.fourierChar μ_ρ
        (innerₗ (EuclideanSpace ℝ ι)) (1 : EuclideanSpace ℝ ι → ℂ)
        (-(2 * Real.pi)⁻¹ • t) = (𝓕 ρ_C) (-(2 * Real.pi)⁻¹ • t) := by
      rw [VectorFourier.fourierIntegral]
      dsimp only [μ_ρ]
      have hm : Measurable (fun x : EuclideanSpace ℝ ι ↦ ENNReal.ofReal (ρ_E x)) :=
        ENNReal.continuous_ofReal.measurable.comp hρE_smooth.continuous.measurable
      rw [integral_withDensity_eq_integral_toReal_smul hm
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), Real.fourier_eq]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      simp only [Pi.one_apply, innerₗ_apply_apply, ENNReal.toReal_ofReal (hρE_nonneg x),
        hρC_eq x, Complex.real_smul, Circle.smul_def, smul_eq_mul, mul_one]
      ring
    rw [h1, h2, hinv_ψ]
  let ρ : (ι → ℝ) → ℝ := fun x ↦ ρ_E (WithLp.toLp 2 x)
  have hρ_smooth : ContDiff ℝ ∞ ρ :=
    hρE_smooth.comp (EuclideanSpace.equiv ι ℝ).symm.contDiff
  have hρ_nonneg : ∀ x, 0 ≤ ρ x := fun x ↦ hρE_nonneg (WithLp.toLp 2 x)
  have hρ_int : Integrable ρ volume :=
    (PiLp.volume_preserving_toLp ι).integrable_comp_of_integrable hρE_int
  have hρ_int_eq_one : ∫ x, ρ x ∂volume = 1 := by
    have hmp := PiLp.volume_preserving_toLp ι
    rw [show (fun x ↦ ρ x) = fun x ↦ ρ_E ((MeasurableEquiv.toLp 2 (ι → ℝ)) x) from rfl,
      hmp.integral_comp' (g := ρ_E)]
    exact hρE_int_eq_one
  have hm_to : Measurable (@WithLp.toLp 2 (ι → ℝ)) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurable
  have hm_of : Measurable (@WithLp.ofLp 2 (ι → ℝ)) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurable
  have hν_eq : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) := by
    have hmap_back : ν = ν_E.map (@WithLp.ofLp 2 (ι → ℝ)) := by
      dsimp only [ν_E]
      rw [Measure.map_map hm_of hm_to]
      have hid : (@WithLp.ofLp 2 (ι → ℝ)) ∘ (@WithLp.toLp 2 (ι → ℝ)) = id :=
        funext fun _ ↦ rfl
      rw [hid, Measure.map_id]
    rw [hmap_back, hν_E_eq]
    ext s hs
    rw [Measure.map_apply hm_of hs, withDensity_apply _ (hm_of hs), withDensity_apply _ hs]
    have hcomp : ∀ x : EuclideanSpace ℝ ι,
        ENNReal.ofReal (ρ_E x) = ENNReal.ofReal (ρ (WithLp.ofLp x)) := fun _ ↦ rfl
    simp_rw [hcomp]
    exact (PiLp.volume_preserving_ofLp ι).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding
      (fun x ↦ ENNReal.ofReal (ρ x)) s
  have hpde_pt : ∀ x : ι → ℝ, B.unscaledAdjointAt0 ρ x = 0 := by
    have hE : ∀ x₀ : EuclideanSpace ℝ ι, B.unscaledAdjointAt0 ρ (WithLp.ofLp x₀) = 0 := by
      apply continuous_eq_zero_of_integral_bump_eq_zero
        ((B.contDiff_unscaledAdjointAt0 hρ_smooth).continuous.comp
          (EuclideanSpace.equiv ι ℝ).continuous)
      intro b x₀
      let φ_e : EuclideanSpace ℝ ι → ℝ := fun x ↦ b (x - x₀)
      let φ_r : (ι → ℝ) → ℝ := fun x ↦ φ_e (WithLp.toLp 2 x)
      have hφe_sm : ContDiff ℝ ∞ φ_e := b.contDiff.comp (contDiff_id.sub contDiff_const)
      have hφe_supp : HasCompactSupport φ_e :=
        b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)
      have hφr_sm : ContDiff ℝ ∞ φ_r :=
        hφe_sm.comp (EuclideanSpace.equiv ι ℝ).symm.contDiff
      have hφr_supp : HasCompactSupport φ_r :=
        hφe_supp.comp_homeomorph (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph
      let φ : 𝓢(EuclideanSpace ℝ ι, ℂ) :=
        (hφe_supp.comp_left Complex.ofReal_zero).toSchwartzMap
          (Complex.ofRealCLM.contDiff.comp hφe_sm)
      set R : ℝ := ‖x₀‖ + b.rOut + 1
      let η : ContDiffBump (0 : EuclideanSpace ℝ ι) :=
        ⟨R, R + 1, by dsimp only [R]; linarith [norm_nonneg x₀, b.rOut_pos], by linarith⟩
      let ρ_loc : (ι → ℝ) → ℝ := fun y ↦ η (WithLp.toLp 2 y) * ρ y
      have hρloc_sm : ContDiff ℝ ∞ ρ_loc :=
        (η.contDiff.comp (EuclideanSpace.equiv ι ℝ).symm.contDiff).mul hρ_smooth
      have hv_supp : HasCompactSupport
          (fun x : EuclideanSpace ℝ ι ↦ (ρ_loc (WithLp.ofLp x) : ℂ)) :=
        ((η.hasCompactSupport.mul_right (f' := ρ_E)).comp_left Complex.ofReal_zero)
      have hv_sm : ContDiff ℝ ∞
          (fun x : EuclideanSpace ℝ ι ↦ (ρ_loc (WithLp.ofLp x) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hρloc_sm.comp (EuclideanSpace.equiv ι ℝ).contDiff)
      let v : 𝓢(EuclideanSpace ℝ ι, ℂ) := hv_supp.toSchwartzMap hv_sm
      have hη_one : ∀ x : EuclideanSpace ℝ ι,
          x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R → η x = 1 :=
        fun x hx ↦ η.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
      have hφ_in_ball : ∀ x : EuclideanSpace ℝ ι, φ_e x ≠ 0 →
          x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R := fun x hx ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        have hlt : dist (x - x₀) 0 < b.rOut := by
          by_contra hge
          push Not at hge
          exact hx (b.zero_of_le_dist hge)
        rw [dist_zero_right] at hlt
        have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        dsimp only [R]
        linarith
      have hloc_eq : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R,
          B.unscaledAdjointAt0 ρ_loc (WithLp.ofLp x) =
            B.unscaledAdjointAt0 ρ (WithLp.ofLp x) := by
        intro x hx
        have hev : ρ_loc =ᶠ[𝓝 (WithLp.ofLp x)] ρ := by
          have hop : IsOpen
              ((@WithLp.toLp 2 (ι → ℝ)) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ ι) R) :=
            Metric.isOpen_ball.preimage (EuclideanSpace.equiv ι ℝ).symm.continuous
          filter_upwards [hop.mem_nhds hx] with y hy
          simp only [ρ_loc, hη_one (WithLp.toLp 2 y) hy, one_mul]
        have hfd : ∀ (f₁ f₂ : (ι → ℝ) → ℝ) (y : ι → ℝ),
            f₁ =ᶠ[𝓝 y] f₂ → ∀ (M : (ι → ℝ) → (ι → ℝ)),
              vecFieldAct M f₁ =ᶠ[𝓝 y] vecFieldAct M f₂ :=
          fun f₁ f₂ y hf M ↦ by
            filter_upwards [hf.eventually_nhds] with z hz
            have hz' : f₁ =ᶠ[𝓝 z] f₂ := hz
            simp only [vecFieldAct_apply, hz'.lineDeriv_eq]
        have hc : ∀ (f₁ f₂ : (ι → ℝ) → ℝ) (y : ι → ℝ),
            f₁ =ᶠ[𝓝 y] f₂ → ∀ i : ι, coordPartial i f₁ =ᶠ[𝓝 y] coordPartial i f₂ :=
          fun f₁ f₂ y hf i ↦ hfd f₁ f₂ y hf _
        have hA := (hfd _ _ _ hev (B.driftAt 0)).self_of_nhds
        have hXk : ∀ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ_loc) (WithLp.ofLp x) =
            vecFieldAct (B.X k) (vecFieldAct (B.X k) ρ) (WithLp.ofLp x) := fun k ↦
          (hfd _ _ _ (hfd _ _ _ hev (B.X k)) (B.X k)).self_of_nhds
        have hm1 := (hc _ _ _ hev B.iMinus).self_of_nhds
        have hm2 := (hc _ _ _ (hc _ _ _ hev B.iMinus) B.iMinus).self_of_nhds
        have hp1 := (hc _ _ _ hev B.iPlus).self_of_nhds
        have hp2 := (hc _ _ _ (hc _ _ _ hev B.iPlus) B.iPlus).self_of_nhds
        have h0 := hev.self_of_nhds
        simp only [B.unscaledAdjointAt0_apply, hA, hm1, hm2, hp1, hp2, h0]
        congr 3
        exact Finset.sum_congr rfl fun k _ ↦ hXk k
      have hlhs : inner ℂ (φ.toLp 2 volume) ((fpOp B hA₀ hX v).toLp 2 volume) =
          ((-2 * ∫ x, B.unscaledAdjointAt0 ρ (WithLp.ofLp x) * b (x - x₀) : ℝ) : ℂ) := by
        rw [SchwartzMap.inner_toL2_toL2_eq φ (fpOp B hA₀ hX v) volume]
        have hcongr : ∀ x : EuclideanSpace ℝ ι,
            inner ℂ (φ x) (fpOp B hA₀ hX v x) =
            ((-2 * (B.unscaledAdjointAt0 ρ (WithLp.ofLp x) *
              b (x - x₀)) : ℝ) : ℂ) := fun x ↦ by
          rw [fpOp_real_lift B hA₀ hX hρloc_sm (fun _ ↦ rfl) x, RCLike.inner_apply]
          change _ * conj (φ_e x : ℂ) = _
          rw [Complex.conj_ofReal]
          by_cases hφ0 : φ_e x = 0
          · simp [φ_e] at hφ0
            simp [φ_e, hφ0]
          · rw [hloc_eq x (hφ_in_ball x hφ0)]
            push_cast
            simp only [φ_e]
            ring
        simp_rw [hcongr]
        have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦
            B.unscaledAdjointAt0 ρ (WithLp.ofLp x) * b (x - x₀)) volume :=
          (((B.contDiff_unscaledAdjointAt0 hρ_smooth).continuous.comp
              (EuclideanSpace.equiv ι ℝ).continuous).mul
            (b.continuous.comp (continuous_sub_right x₀))).integrable_of_hasCompactSupport
            (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x₀)).mul_left
        rw [show (fun x ↦ ((-2 * (B.unscaledAdjointAt0 ρ (WithLp.ofLp x) *
              b (x - x₀)) : ℝ) : ℂ)) =
            fun x ↦ Complex.ofRealCLM (-2 * (B.unscaledAdjointAt0 ρ (WithLp.ofLp x) *
              b (x - x₀))) from rfl,
          Complex.ofRealCLM.integral_comp_comm (hint.const_mul (-2)), integral_const_mul]
        rfl
      have hrhs : inner ℂ (φ.toLp 2 volume) ((fpOp B hA₀ hX v).toLp 2 volume) = 0 := by
        rw [inner_fpOp_eq_inner_neg_two_gen B hA₀ hX hφr_sm (fun _ ↦ rfl)]
        have hgen_eq : ∀ x : EuclideanSpace ℝ ι,
            ((-2 * B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) : ℝ) : ℂ) * v x =
            Complex.ofRealCLM (-2 * (B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) * ρ_E x)) :=
          fun x ↦ by
            by_cases hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ ι) R
            · change _ * ((η x * ρ_E x : ℝ) : ℂ) = _
              rw [hη_one x hmem, one_mul, Complex.ofRealCLM_apply]
              push_cast; ring
            · have hzero_gen : B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) = 0 := by
                have hnot_in : x ∉ Metric.closedBall x₀ b.rOut := by
                  intro hcl
                  rw [Metric.mem_closedBall, dist_eq_norm] at hcl
                  apply hmem
                  rw [Metric.mem_ball, dist_zero_right]
                  have htri : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
                    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
                      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
                  dsimp only [R]
                  linarith
                have hzero_nbhd : φ_r =ᶠ[𝓝 (WithLp.ofLp x)] 0 := by
                  have hop : IsOpen ((@WithLp.toLp 2 (ι → ℝ)) ⁻¹'
                      (Metric.closedBall x₀ b.rOut)ᶜ) :=
                    Metric.isClosed_closedBall.isOpen_compl.preimage
                      (EuclideanSpace.equiv ι ℝ).symm.continuous
                  filter_upwards [hop.mem_nhds hnot_in] with y hy
                  have hge : b.rOut ≤ dist (WithLp.toLp 2 y - x₀) 0 := by
                    rw [dist_zero_right, ← dist_eq_norm]
                    exact le_of_lt (not_le.mp hy)
                  exact b.zero_of_le_dist hge
                have hfd0 : ∀ (f₁ : (ι → ℝ) → ℝ) (y : ι → ℝ),
                    f₁ =ᶠ[𝓝 y] 0 → ∀ (M : (ι → ℝ) → (ι → ℝ)),
                      vecFieldAct M f₁ =ᶠ[𝓝 y] 0 :=
                  fun f₁ y hf M ↦ by
                    filter_upwards [hf.eventually_nhds] with z hz
                    have hz' : f₁ =ᶠ[𝓝 z] 0 := hz
                    have h0 : lineDeriv ℝ (0 : (ι → ℝ) → ℝ) z (M z) = 0 := by
                      change lineDeriv ℝ (fun _ : ι → ℝ ↦ (0 : ℝ)) z (M z) = 0
                      rw [(differentiableAt_const (0 : ℝ)).lineDeriv_eq_fderiv,
                        (hasFDerivAt_const (0 : ℝ) z).fderiv]
                      rfl
                    rw [vecFieldAct_apply, hz'.lineDeriv_eq, h0]
                    rfl
                have hc0 : ∀ (f₁ : (ι → ℝ) → ℝ) (y : ι → ℝ),
                    f₁ =ᶠ[𝓝 y] 0 → ∀ i : ι, coordPartial i f₁ =ᶠ[𝓝 y] 0 :=
                  fun f₁ y hf i ↦ hfd0 f₁ y hf _
                have hA0 : vecFieldAct (B.driftAt 0) φ_r (WithLp.ofLp x) = 0 :=
                  (hfd0 _ _ hzero_nbhd (B.driftAt 0)).self_of_nhds
                have hXk0 : ∀ k : κ, vecFieldAct (B.X k) (vecFieldAct (B.X k) φ_r)
                    (WithLp.ofLp x) = 0 := fun k ↦
                  (hfd0 _ _ (hfd0 _ _ hzero_nbhd (B.X k)) (B.X k)).self_of_nhds
                have hm1 : coordPartial B.iMinus φ_r (WithLp.ofLp x) = 0 :=
                  (hc0 _ _ hzero_nbhd B.iMinus).self_of_nhds
                have hm2 : coordPartial B.iMinus (coordPartial B.iMinus φ_r)
                    (WithLp.ofLp x) = 0 :=
                  (hc0 _ _ (hc0 _ _ hzero_nbhd B.iMinus) B.iMinus).self_of_nhds
                have hp1 : coordPartial B.iPlus φ_r (WithLp.ofLp x) = 0 :=
                  (hc0 _ _ hzero_nbhd B.iPlus).self_of_nhds
                have hp2 : coordPartial B.iPlus (coordPartial B.iPlus φ_r)
                    (WithLp.ofLp x) = 0 :=
                  (hc0 _ _ (hc0 _ _ hzero_nbhd B.iPlus) B.iPlus).self_of_nhds
                rw [B.unscaledGeneratorAt_apply, coordOrnsteinUhlenbeck_apply,
                  coordOrnsteinUhlenbeck_apply, hA0, hm1, hm2, hp1, hp2]
                simp [hXk0]
              rw [hzero_gen]
              simp
        simp_rw [hgen_eq]
        have hgen_supp : HasCompactSupport (B.unscaledGeneratorAt 0 φ_r) :=
          B.hasCompactSupport_unscaledGeneratorAt hφr_supp
        have hgen_sm : ContDiff ℝ ∞ (B.unscaledGeneratorAt 0 φ_r) :=
          B.contDiff_unscaledGeneratorAt 0 hφr_sm
        have hgen_E_supp : HasCompactSupport (fun x : EuclideanSpace ℝ ι ↦
            B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x)) :=
          hgen_supp.comp_homeomorph (EuclideanSpace.equiv ι ℝ).toHomeomorph
        have hgen_E_sm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ ι ↦
            B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x)) :=
          hgen_sm.comp (EuclideanSpace.equiv ι ℝ).contDiff
        have hint : Integrable (fun x : EuclideanSpace ℝ ι ↦
            -2 * (B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) * ρ_E x)) volume :=
          ((hgen_E_sm.continuous.mul hρE_smooth.continuous).integrable_of_hasCompactSupport
            hgen_E_supp.mul_right).const_mul (-2)
        rw [Complex.ofRealCLM.integral_comp_comm hint, integral_const_mul]
        have hint_zero : ∫ x : EuclideanSpace ℝ ι,
            B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) * ρ_E x = 0 := by
          have hcomm : (fun x : EuclideanSpace ℝ ι ↦
              B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) * ρ_E x) =
              fun x ↦ ρ_E x * B.unscaledGeneratorAt 0 φ_r (WithLp.ofLp x) :=
            funext fun _ ↦ mul_comm _ _
          rw [hcomm, hduality_E _ hgen_E_sm hgen_E_supp]
          dsimp only [ν_E]
          rw [integral_map hm_to.aemeasurable hgen_E_sm.continuous.aestronglyMeasurable]
          exact integral_unscaledGeneratorAt_eq_zero_of_stationary B hν
            (IsAdmissibleObservable.of_hasCompactSupport hφr_sm hφr_supp)
        rw [hint_zero, mul_zero, map_zero]
      have heq := hlhs.symm.trans hrhs
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.zero_re] at hre
      change ∫ x, B.unscaledAdjointAt0 ρ (WithLp.ofLp x) * b (x - x₀) = 0
      linarith
    intro x
    exact hE (WithLp.toLp 2 x)
  exact ⟨ρ, hρ_smooth, hρ_nonneg, hρ_int, hρ_int_eq_one, hν_eq, hpde_pt⟩

/-- Every generator-stationary probability measure of a linear hypoelliptic boundary-driven
Langevin diffusion admits a globally smooth nonnegative probability density `ρ` with respect to
Lebesgue measure solving the stationary Fokker–Planck PDE `B.unscaledAdjointAt0 ρ x = 0`
pointwise everywhere. -/
theorem BoundaryLangevinDiffusion.exists_ness_sm_density_of_isGeneratorStationaryMeasur
    [DecidableEq ι] (B : BoundaryLangevinDiffusion ι κ) [B.IsHypoelliptic]
    (hA₀ : IsLinearMap ℝ B.A₀) (hX : ∀ k : κ, IsLinearMap ℝ (B.X k))
    {ν : Measure (ι → ℝ)} (hν : IsGeneratorStationaryMeasure B ν) :
    ∃ ρ : (ι → ℝ) → ℝ,
      ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ Integrable ρ volume ∧
      ∫ x, ρ x ∂volume = 1 ∧
      ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) ∧
      ∀ x, B.unscaledAdjointAt0 ρ x = 0 :=
  @exists_smooth_density_aux ι κ _ _ _ B _ hA₀ hX ν hν.1 hν

end FourierInversionAndDensity

end ProbabilityTheory
