/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Mixture.Basic

/-!
# Discrete-Time Denoising Diffusion Probabilistic Models: Schedules and Posteriors

This module develops the discrete-time Gaussian Markov chain, multi-step marginal convolution,
noise reparameterization, and exact Bayesian reverse disintegration underlying Denoising Diffusion
Probabilistic Models (DDPM; Sohl-Dickstein et al., 2015; Ho, Jain, and Abbeel, 2020) on finite-
dimensional Euclidean space `EuclideanSpace ℝ ι`:

- **Variance schedules and cumulative retention**: `PaperLib.ProbabilityTheory.IsDiffusionSchedule`,
  `PaperLib.ProbabilityTheory.constDiffusionSchedule`, single-step retention
  `PaperLib.ProbabilityTheory.ddpmAlpha`, cumulative signal retention
  `PaperLib.ProbabilityTheory.ddpmAlphaBar`, positivity and contraction bounds, and the one-step
  variance recurrence `PaperLib.ProbabilityTheory.ddpmAlpha_mul_one_sub_add_beta`.
- **Forward Markov kernels and multi-step marginals**: single-step Gaussian Markov kernel
  `PaperLib.ProbabilityTheory.ddpmForwardStepKernel`, recursive `k`-step chain kernel
  `PaperLib.ProbabilityTheory.ddpmForwardChainKernel`, exact `k`-step marginal identity
  `PaperLib.ProbabilityTheory.ddpmForwardChainKernel_apply`, isotropic Gaussian prior propagation
  `PaperLib.ProbabilityTheory.bind_multivariateGaussian_ddpmForwardStepKernel` and
  `PaperLib.ProbabilityTheory.bind_multivariateGaussian_ddpmForwardChainKernel`, and unit-covariance
  preservation `PaperLib.ProbabilityTheory.bind_multivariateGaussian_one_ddpmForwardChainKernel`.
- **Exact Bayesian reverse posterior and disintegration**: reverse posterior variance
  `PaperLib.ProbabilityTheory.ddpmPosteriorVar`, reverse posterior mean
  `PaperLib.ProbabilityTheory.ddpmPosteriorMean`, forward noise reparameterization
  `PaperLib.ProbabilityTheory.ddpmNoisyState`, noise-parameterized mean
  `PaperLib.ProbabilityTheory.ddpmEpsMean` with
  `PaperLib.ProbabilityTheory.ddpmPosteriorMean_ddpmNoisyState_eq_ddpmEpsMean`, reverse posterior
  Markov kernel `PaperLib.ProbabilityTheory.ddpmPosteriorKernel`, pointwise Bayes density
  factorization `PaperLib.ProbabilityTheory.ddpm_bayes_pdf_eq`, measure-level bridge disintegration
  `PaperLib.ProbabilityTheory.compProd_ddpmForwardStepKernel_eq_swap_posterior`, and the
  unit-covariance Gaussian reverse kernel
  `PaperLib.ProbabilityTheory.ddpmUnitGaussianReverseKernel` with
  `PaperLib.ProbabilityTheory.compProd_gaussian_one_ddpmForwardStepKernel_eq_swap`.

## Main declarations

- `PaperLib.ProbabilityTheory.IsDiffusionSchedule`,
  `PaperLib.ProbabilityTheory.constDiffusionSchedule`,
  `PaperLib.ProbabilityTheory.ddpmAlpha`, `PaperLib.ProbabilityTheory.ddpmAlphaBar`,
  `PaperLib.ProbabilityTheory.ddpmAlpha_mul_one_sub_add_beta`.
- `PaperLib.ProbabilityTheory.ddpmForwardStepKernel`,
  `PaperLib.ProbabilityTheory.ddpmForwardChainKernel`,
  `PaperLib.ProbabilityTheory.ddpmForwardChainKernel_apply`,
  `PaperLib.ProbabilityTheory.bind_multivariateGaussian_ddpmForwardStepKernel`,
  `PaperLib.ProbabilityTheory.bind_multivariateGaussian_ddpmForwardChainKernel`,
  `PaperLib.ProbabilityTheory.bind_multivariateGaussian_one_ddpmForwardChainKernel`,
  `PaperLib.ProbabilityTheory.covMatrix_bind_multivariateGaussian_one_ddpmForwardChainKernel`.
- `PaperLib.ProbabilityTheory.ddpmPosteriorVar`, `PaperLib.ProbabilityTheory.ddpmPosteriorMean`,
  `PaperLib.ProbabilityTheory.ddpmNoisyState`, `PaperLib.ProbabilityTheory.ddpmEpsMean`,
  `PaperLib.ProbabilityTheory.ddpmPosteriorMean_ddpmNoisyState_eq_ddpmEpsMean`,
  `PaperLib.ProbabilityTheory.sub_ddpmEpsMean_ddpmNoisyState_one`,
  `PaperLib.ProbabilityTheory.ddpmPosteriorKernel`, `PaperLib.ProbabilityTheory.ddpm_bayes_pdf_eq`,
  `PaperLib.ProbabilityTheory.compProd_ddpmForwardStepKernel_eq_swap_posterior`,
  `PaperLib.ProbabilityTheory.ddpmUnitGaussianReverseKernel`,
  `PaperLib.ProbabilityTheory.ddpm_unit_gaussian_bayes_pdf_eq`,
  `PaperLib.ProbabilityTheory.compProd_gaussian_one_ddpmForwardStepKernel_eq_swap`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability Matrix
open scoped ENNReal MatrixOrder RealInnerProductSpace ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### 1. Variance Schedules and Cumulative Retention Algebra -/

section Schedules

/-- A discrete-time diffusion variance schedule `β : Fin T → ℝ` has every step variance strictly
between `0` and `1`. -/
def IsDiffusionSchedule (T : ℕ) (β : Fin T → ℝ) : Prop :=
  ∀ t, 0 < β t ∧ β t < 1

/-- Defining characterization of `PaperLib.ProbabilityTheory.IsDiffusionSchedule`. -/
theorem isDiffusionSchedule_def (T : ℕ) (β : Fin T → ℝ) :
    IsDiffusionSchedule T β ↔ ∀ t, 0 < β t ∧ β t < 1 := by
  rfl

@[grind =]
theorem isDiffusionSchedule_iff {T : ℕ} {β : Fin T → ℝ} :
    IsDiffusionSchedule T β ↔ ∀ t, 0 < β t ∧ β t < 1 := by
  rfl

/-- Every step variance in a diffusion schedule is strictly positive. -/
theorem IsDiffusionSchedule.pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (t : Fin T) : 0 < β t :=
  (hβ t).1

/-- Every step variance in a diffusion schedule is strictly less than `1`. -/
theorem IsDiffusionSchedule.lt_one {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (t : Fin T) : β t < 1 :=
  (hβ t).2

/-- Every step variance in a diffusion schedule is nonnegative. -/
theorem IsDiffusionSchedule.nonneg {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (t : Fin T) : 0 ≤ β t :=
  (hβ.pos t).le

/-- Constant variance schedule on `Fin T` taking the value `c` at every step. -/
def constDiffusionSchedule (T : ℕ) (c : ℝ) : Fin T → ℝ :=
  fun _ ↦ c

/-- Defining formula for `PaperLib.ProbabilityTheory.constDiffusionSchedule`. -/
theorem constDiffusionSchedule_def (T : ℕ) (c : ℝ) :
    constDiffusionSchedule T c = fun _ ↦ c := by
  rfl

@[simp, grind =]
theorem constDiffusionSchedule_apply (T : ℕ) (c : ℝ) (t : Fin T) :
    constDiffusionSchedule T c t = c := by
  rfl

/-- A constant schedule `t ↦ c` is a valid diffusion schedule whenever `0 < c` and `c < 1`. -/
theorem isDiffusionSchedule_constDiffusionSchedule (T : ℕ) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsDiffusionSchedule T (constDiffusionSchedule T c) :=
  fun _ ↦ ⟨hc0, hc1⟩

/-- On any positive horizon `0 < T`, the identically zero schedule fails
`PaperLib.ProbabilityTheory.IsDiffusionSchedule`. -/
theorem not_isDiffusionSchedule_const_zero {T : ℕ} (hT : 0 < T) :
    ¬ IsDiffusionSchedule T (fun _ ↦ 0) := by
  intro h
  exact lt_irrefl (0 : ℝ) (h.pos ⟨0, hT⟩)

/-- On any positive horizon `0 < T`, the identically unit schedule fails
`PaperLib.ProbabilityTheory.IsDiffusionSchedule`. -/
theorem not_isDiffusionSchedule_const_one {T : ℕ} (hT : 0 < T) :
    ¬ IsDiffusionSchedule T (fun _ ↦ 1) := by
  intro h
  exact lt_irrefl (1 : ℝ) (h.lt_one ⟨0, hT⟩)

/-- Single-step DDPM signal retention factor `α_k = 1 - β_k`. -/
def ddpmAlpha {T : ℕ} (β : Fin T → ℝ) (k : Fin T) : ℝ :=
  1 - β k

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmAlpha`. -/
theorem ddpmAlpha_def {T : ℕ} (β : Fin T → ℝ) :
    ddpmAlpha β = fun k ↦ 1 - β k := by
  rfl

@[simp, grind =]
theorem ddpmAlpha_apply {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    ddpmAlpha β k = 1 - β k := by
  rfl

/-- Under `IsDiffusionSchedule T β`, every retention factor `ddpmAlpha β k` is strictly positive. -/
theorem ddpmAlpha_pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : Fin T) :
    0 < ddpmAlpha β k :=
  sub_pos.mpr (hβ.lt_one k)

/-- Under `IsDiffusionSchedule T β`, `ddpmAlpha β k` is strictly below `1`. -/
theorem ddpmAlpha_lt_one {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : Fin T) :
    ddpmAlpha β k < 1 :=
  sub_lt_self 1 (hβ.pos k)

/-- Under `IsDiffusionSchedule T β`, every retention factor `ddpmAlpha β k` is nonnegative. -/
theorem ddpmAlpha_nonneg {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : Fin T) :
    0 ≤ ddpmAlpha β k :=
  (ddpmAlpha_pos hβ k).le

/-- Cumulative DDPM signal retention factor `ᾱ_k = ∏_{s < k} α_s` over steps `s : Fin T` with
`(s : ℕ) < k`. -/
def ddpmAlphaBar {T : ℕ} (β : Fin T → ℝ) (k : ℕ) : ℝ :=
  ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k), ddpmAlpha β s

/-- Defining product formula for `PaperLib.ProbabilityTheory.ddpmAlphaBar`. -/
theorem ddpmAlphaBar_def {T : ℕ} (β : Fin T → ℝ) (k : ℕ) :
    ddpmAlphaBar β k = ∏ s ∈ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k), ddpmAlpha β s := by
  rfl

@[simp, grind =]
theorem ddpmAlphaBar_zero {T : ℕ} (β : Fin T → ℝ) :
    ddpmAlphaBar β 0 = 1 := by
  simp [ddpmAlphaBar_def]

/-- Multiplicative one-step recurrence `ᾱ_{k+1} = ᾱ_k * α_k` for `k < T`. -/
theorem ddpmAlphaBar_succ_of_lt {T : ℕ} (β : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    ddpmAlphaBar β (k + 1) = ddpmAlphaBar β k * ddpmAlpha β ⟨k, hk⟩ := by
  rw [ddpmAlphaBar_def, ddpmAlphaBar_def]
  have hset : Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hmem : (⟨k, hk⟩ : Fin T) ∉ Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k) := by
    simp
  rw [hset, Finset.prod_insert hmem, mul_comm]

/-- Multiplicative one-step recurrence for a `Fin T` index: `ᾱ_{k+1} = ᾱ_k * α_k`. -/
theorem ddpmAlphaBar_coe_succ {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    ddpmAlphaBar β ((k : ℕ) + 1) = ddpmAlphaBar β k * ddpmAlpha β k :=
  ddpmAlphaBar_succ_of_lt β k.isLt

/-- Beyond the horizon `T ≤ k`, `ddpmAlphaBar β` is stationary. -/
theorem ddpmAlphaBar_succ_of_ge {T : ℕ} (β : Fin T → ℝ) {k : ℕ} (hk : T ≤ k) :
    ddpmAlphaBar β (k + 1) = ddpmAlphaBar β k := by
  rw [ddpmAlphaBar_def, ddpmAlphaBar_def]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hs := s.isLt
  omega

/-- At step `1` on a positive horizon `0 < T`, `ddpmAlphaBar β 1 = ddpmAlpha β ⟨0, hT⟩`. -/
theorem ddpmAlphaBar_one {T : ℕ} (β : Fin T → ℝ) (hT : 0 < T) :
    ddpmAlphaBar β 1 = ddpmAlpha β ⟨0, hT⟩ := by
  simpa using ddpmAlphaBar_succ_of_lt β hT

/-- At step `1` on a positive horizon `0 < T`, `1 - ddpmAlphaBar β 1 = β ⟨0, hT⟩`. -/
theorem one_sub_ddpmAlphaBar_one {T : ℕ} (β : Fin T → ℝ) (hT : 0 < T) :
    1 - ddpmAlphaBar β 1 = β ⟨0, hT⟩ := by
  rw [ddpmAlphaBar_one β hT, ddpmAlpha_apply]
  ring

/-- Under `IsDiffusionSchedule T β`, every cumulative retention factor `ddpmAlphaBar β k` is
strictly positive. -/
theorem ddpmAlphaBar_pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : ℕ) :
    0 < ddpmAlphaBar β k :=
  Finset.prod_pos fun s _ ↦ ddpmAlpha_pos hβ s

/-- Under `IsDiffusionSchedule T β`, every cumulative retention factor `ddpmAlphaBar β k` is
nonnegative. -/
theorem ddpmAlphaBar_nonneg {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : ℕ) :
    0 ≤ ddpmAlphaBar β k :=
  (ddpmAlphaBar_pos hβ k).le

/-- Under `IsDiffusionSchedule T β`, every cumulative retention factor `ddpmAlphaBar β k` is at
most `1`. -/
theorem ddpmAlphaBar_le_one {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : ℕ) :
    ddpmAlphaBar β k ≤ 1 :=
  Finset.prod_le_one₀ (fun s _ ↦ ddpmAlpha_nonneg hβ s) (fun s _ ↦ (ddpmAlpha_lt_one hβ s).le)

/-- Under `IsDiffusionSchedule T β`, the cumulative noise variance `1 - ddpmAlphaBar β k` is
nonnegative for all `k : ℕ`. -/
theorem sub_ddpmAlphaBar_nonneg {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β) (k : ℕ) :
    0 ≤ 1 - ddpmAlphaBar β k :=
  sub_nonneg.mpr (ddpmAlphaBar_le_one hβ k)

/-- Under `IsDiffusionSchedule T β`, for `0 < k` and `0 < T`, `ddpmAlphaBar β k < 1`. -/
theorem ddpmAlphaBar_lt_one {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : ℕ} (hk0 : 0 < k) (hT : 0 < T) :
    ddpmAlphaBar β k < 1 := by
  rw [ddpmAlphaBar_def]
  let s₀ : Fin T := ⟨0, hT⟩
  let S : Finset (Fin T) := Finset.univ.filter (fun s : Fin T ↦ (s : ℕ) < k)
  have hs₀ : s₀ ∈ S := by
    simp [S, s₀, hk0]
  rw [← Finset.mul_prod_erase S _ hs₀]
  have hrest : ∏ s ∈ S.erase s₀, ddpmAlpha β s ≤ 1 :=
    Finset.prod_le_one₀ (fun s _ ↦ ddpmAlpha_nonneg hβ s) (fun s _ ↦ (ddpmAlpha_lt_one hβ s).le)
  have hα₀_pos : 0 < ddpmAlpha β s₀ := ddpmAlpha_pos hβ s₀
  have hα₀_lt : ddpmAlpha β s₀ < 1 := ddpmAlpha_lt_one hβ s₀
  calc
    ddpmAlpha β s₀ * ∏ s ∈ S.erase s₀, ddpmAlpha β s ≤ ddpmAlpha β s₀ * 1 :=
      mul_le_mul_of_nonneg_left hrest hα₀_pos.le
    _ = ddpmAlpha β s₀ := mul_one _
    _ < 1 := hα₀_lt

/-- Under `IsDiffusionSchedule T β`, for `0 < k` and `0 < T`, the cumulative noise variance
`1 - ddpmAlphaBar β k` is strictly positive. -/
theorem sub_ddpmAlphaBar_pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : ℕ} (hk0 : 0 < k) (hT : 0 < T) :
    0 < 1 - ddpmAlphaBar β k :=
  sub_pos.mpr (ddpmAlphaBar_lt_one hβ hk0 hT)

/-- For any step `k : Fin T` under `IsDiffusionSchedule T β`, `0 < 1 - ddpmAlphaBar β (k + 1)`. -/
theorem sub_ddpmAlphaBar_coe_succ_pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (k : Fin T) :
    0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) :=
  sub_ddpmAlphaBar_pos hβ (Nat.succ_pos _) (Nat.zero_lt_of_lt k.isLt)

/-- Fundamental DDPM variance recurrence:
`α_k * (1 - ᾱ_k) + β_k = 1 - ᾱ_{k+1}` for every `k : Fin T`. -/
theorem ddpmAlpha_mul_one_sub_add_beta {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    ddpmAlpha β k * (1 - ddpmAlphaBar β k) + β k = 1 - ddpmAlphaBar β ((k : ℕ) + 1) := by
  rw [ddpmAlphaBar_coe_succ, ddpmAlpha_apply]
  ring

end Schedules

/-! ### 2. Isotropic Multivariate Gaussian Convolution, Density, and Reversal Engines -/

section IsotropicGaussianEngines

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma measurable_affine_multivariateGaussian (a s : ℝ) (b : EuclideanSpace ℝ ι) :
    Measurable fun x : EuclideanSpace ℝ ι ↦
      multivariateGaussian (a • x + b) (s • (1 : Matrix ι ι ℝ)) := by
  have hm : Measurable fun x : EuclideanSpace ℝ ι ↦ a • x + b :=
    (measurable_id.const_smul a).add_const b
  exact measurable_multivariateGaussian.comp (hm.prodMk measurable_const)

private lemma charFun_multivariateGaussian_smul_one (m : EuclideanSpace ℝ ι) {s : ℝ}
    (hs : 0 ≤ s) (t : EuclideanSpace ℝ ι) :
    charFun (multivariateGaussian m (s • (1 : Matrix ι ι ℝ))) t =
      Complex.exp ((⟪t, m⟫ : ℂ) * Complex.I - ((s * ‖t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  have hS : (s • (1 : Matrix ι ι ℝ)).PosSemidef := Matrix.PosSemidef.one.smul hs
  rw [charFun_multivariateGaussian hS t]
  have hquad : (t : ι → ℝ) ⬝ᵥ ((s • (1 : Matrix ι ι ℝ)) *ᵥ (t : ι → ℝ)) = s * ‖t‖ ^ 2 := by
    have hdot : (t : ι → ℝ) ⬝ᵥ ((s • (1 : Matrix ι ι ℝ)) *ᵥ (t : ι → ℝ)) =
        ∑ i, s * (t i * t i) := by
      simp [dotProduct, Matrix.mulVec, Matrix.one_apply, mul_left_comm]
    rw [hdot, ← Finset.mul_sum, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [sq]
  rw [hquad]
  push_cast
  rfl

/-- Integrating an affine isotropic Gaussian kernel `x ↦ N(a • x + b, s₂ • 1)` against an isotropic
Gaussian prior `N(m₁, s₁ • 1)` with `0 ≤ s₁` and `0 ≤ s₂` produces
`N(a • m₁ + b, (a ^ 2 * s₁ + s₂) • 1)`. -/
theorem bind_multivariateGaussian_smul_one (m₁ b : EuclideanSpace ℝ ι) (a : ℝ)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) :
    (multivariateGaussian m₁ (s₁ • (1 : Matrix ι ι ℝ))).bind
        (fun x ↦ multivariateGaussian (a • x + b) (s₂ • (1 : Matrix ι ι ℝ))) =
      multivariateGaussian (a • m₁ + b) ((a ^ 2 * s₁ + s₂) • (1 : Matrix ι ι ℝ)) := by
  let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun x ↦ multivariateGaussian (a • x + b) (s₂ • (1 : Matrix ι ι ℝ)),
      measurable_affine_multivariateGaussian a s₂ b⟩
  have : IsMarkovKernel κ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  change (multivariateGaussian m₁ (s₁ • (1 : Matrix ι ι ℝ))).bind κ = _
  have hs_out : 0 ≤ a ^ 2 * s₁ + s₂ := by positivity
  apply Measure.ext_of_charFun
  funext t
  rw [Measure.charFun_bind _ κ.aemeasurable]
  simp_rw [κ, Kernel.coe_mk, charFun_multivariateGaussian_smul_one _ hs₂ t]
  have hfactor : (fun x : EuclideanSpace ℝ ι ↦
      Complex.exp ((⟪t, a • x + b⟫ : ℂ) * Complex.I - ((s₂ * ‖t‖ ^ 2 / 2 : ℝ) : ℂ))) =
      fun x ↦ Complex.exp ((⟪x, a • t⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪t, b⟫ : ℂ) * Complex.I - ((s₂ * ‖t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    funext x
    rw [← Complex.exp_add]
    congr 1
    rw [inner_add_right, inner_smul_right, real_inner_smul_right, real_inner_comm t x]
    push_cast
    ring
  simp_rw [hfactor, integral_mul_const, ← charFun_apply,
    charFun_multivariateGaussian_smul_one m₁ hs₁ (a • t), ← Complex.exp_add,
    charFun_multivariateGaussian_smul_one _ hs_out t]
  congr 1
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left, inner_add_right,
    inner_smul_right]
  push_cast
  ring

private lemma multivariateGaussianPDFReal_smul_one (m : EuclideanSpace ℝ ι) {s : ℝ} (hs : 0 < s)
    (x : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal m (s • (1 : Matrix ι ι ℝ)) x =
      (2 * π * s) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x - m‖ ^ 2 / (2 * s)) := by
  rw [multivariateGaussianPDFReal_def]
  have hdet : (s • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) =
      s ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Real.rpow_natCast s (Fintype.card ι),
      ← Real.rpow_mul hs.le]
    congr 1
    ring
  have hinv : (s • (1 : Matrix ι ι ℝ))⁻¹ = s⁻¹ • (1 : Matrix ι ι ℝ) :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul, mul_inv_cancel₀ hs.ne', one_smul])
  have hquad : -⟪x - m, (s • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫ / 2 =
      -‖x - m‖ ^ 2 / (2 * s) := by
    rw [hinv]
    simp [inner_smul_right]
    ring
  change (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * (s • (1 : Matrix ι ι ℝ)).det ^ (-(1 : ℝ) / 2) *
      exp (-⟪x - m, (s • (1 : Matrix ι ι ℝ))⁻¹.toEuclideanLin (x - m)⟫ / 2) = _
  rw [hdet, hquad, Real.mul_rpow (by positivity) hs.le]

private lemma charFun_compProd_multivariateGaussian_smul_one
    (m₁ b : EuclideanSpace ℝ ι) (a : ℝ) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    (t : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)) :
    let κ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
      ⟨fun x ↦ multivariateGaussian (a • x + b) (s₂ • (1 : Matrix ι ι ℝ)),
        measurable_affine_multivariateGaussian a s₂ b⟩
    charFun (((multivariateGaussian m₁ (s₁ • (1 : Matrix ι ι ℝ))) ⊗ₘ κ).map (WithLp.toLp 2)) t =
      Complex.exp
        (((⟪(WithLp.ofLp t).1, m₁⟫ + ⟪(WithLp.ofLp t).2, a • m₁ + b⟫ : ℝ) : ℂ) * Complex.I -
          (((s₁ * ‖(WithLp.ofLp t).1‖ ^ 2 +
              2 * s₁ * a * ⟪(WithLp.ofLp t).1, (WithLp.ofLp t).2⟫ +
              (s₁ * a ^ 2 + s₂) * ‖(WithLp.ofLp t).2‖ ^ 2) / 2 : ℝ) : ℂ)) := by
  intro κ
  have : IsMarkovKernel κ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  let t₁ := (WithLp.ofLp t).1
  let t₂ := (WithLp.ofLp t).2
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hInt : Integrable
      (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
        Complex.exp (↑⟪WithLp.toLp 2 z, t⟫ * Complex.I))
      ((multivariateGaussian m₁ (s₁ • (1 : Matrix ι ι ℝ))) ⊗ₘ κ) :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun z ↦ by rw [Complex.norm_exp_ofReal_mul_I])
  rw [Measure.integral_compProd hInt]
  have hinner (x y : EuclideanSpace ℝ ι) :
      Complex.exp (↑⟪WithLp.toLp 2 (x, y), t⟫ * Complex.I) =
        Complex.exp (↑⟪x, t₁⟫ * Complex.I) * Complex.exp (↑⟪y, t₂⟫ * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    change ↑(⟪x, t₁⟫ + ⟪y, t₂⟫) * Complex.I = _
    push_cast
    ring
  simp_rw [hinner, integral_const_mul, ← charFun_apply, κ, Kernel.coe_mk,
    charFun_multivariateGaussian_smul_one _ hs₂ t₂]
  have hfactor : (fun x : EuclideanSpace ℝ ι ↦
      Complex.exp ((⟪x, t₁⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪t₂, a • x + b⟫ : ℂ) * Complex.I - ((s₂ * ‖t₂‖ ^ 2 / 2 : ℝ) : ℂ))) =
      fun x ↦ Complex.exp ((⟪x, t₁ + a • t₂⟫ : ℂ) * Complex.I) *
        Complex.exp ((⟪t₂, b⟫ : ℂ) * Complex.I - ((s₂ * ‖t₂‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    funext x
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [inner_add_right, inner_smul_right, inner_add_right, inner_smul_right,
      real_inner_comm t₂ x]
    push_cast
    ring
  simp_rw [hfactor, integral_mul_const, ← charFun_apply,
    charFun_multivariateGaussian_smul_one m₁ hs₁ (t₁ + a • t₂), ← Complex.exp_add]
  congr 1
  have hnorm : ‖t₁ + a • t₂‖ ^ 2 = ‖t₁‖ ^ 2 + 2 * a * ⟪t₁, t₂⟫ + a ^ 2 * ‖t₂‖ ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm, inner_add_left, real_inner_smul_left, inner_add_right, inner_smul_right]
  push_cast
  ring

omit [DecidableEq ι] in
private lemma norm_sub_smul_sq (v u : EuclideanSpace ℝ ι) (a : ℝ) :
    ‖v - a • u‖ ^ 2 = ‖v‖ ^ 2 - 2 * a * ⟪v, u⟫ + a ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

private lemma isotropic_gaussian_bayes_pdf_eq
    {m₁ b m₁' b' : EuclideanSpace ℝ ι} {a a' s₁ s₂ s₁' s₂' : ℝ}
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hs₁' : 0 < s₁') (hs₂' : 0 < s₂')
    (hm₁ : m₁ = a' • m₁' + b') (hm₁' : a • m₁ + b = m₁')
    (hvar₁ : s₁ = s₁' * a' ^ 2 + s₂') (hcov : s₁ * a = s₁' * a')
    (hvar₂ : s₁ * a ^ 2 + s₂ = s₁')
    (x y : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (a • x + b) (s₂ • (1 : Matrix ι ι ℝ)) y *
        multivariateGaussianPDFReal m₁ (s₁ • (1 : Matrix ι ι ℝ)) x =
      multivariateGaussianPDFReal m₁' (s₁' • (1 : Matrix ι ι ℝ)) y *
        multivariateGaussianPDFReal (a' • y + b') (s₂' • (1 : Matrix ι ι ℝ)) x := by
  rw [multivariateGaussianPDFReal_smul_one _ hs₂, multivariateGaussianPDFReal_smul_one _ hs₁,
    multivariateGaussianPDFReal_smul_one _ hs₁', multivariateGaussianPDFReal_smul_one _ hs₂']
  have hprod : s₁ * s₂ = s₁' * s₂' := by
    calc
      s₁ * s₂ = s₁ * (s₁' - s₁ * a ^ 2) := by rw [← hvar₂]; ring
      _ = s₁ * s₁' - (s₁ * a) ^ 2 := by ring
      _ = s₁ * s₁' - (s₁' * a') ^ 2 := by rw [hcov]
      _ = s₁' * (s₁ - s₁' * a' ^ 2) := by ring
      _ = s₁' * s₂' := by rw [hvar₁]; ring
  have hpref : (2 * π * s₂) ^ (-(Fintype.card ι : ℝ) / 2) *
        (2 * π * s₁) ^ (-(Fintype.card ι : ℝ) / 2) =
      (2 * π * s₁') ^ (-(Fintype.card ι : ℝ) / 2) *
        (2 * π * s₂') ^ (-(Fintype.card ι : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity),
      ← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    calc
      2 * π * s₂ * (2 * π * s₁) = 4 * π ^ 2 * (s₁ * s₂) := by ring
      _ = 4 * π ^ 2 * (s₁' * s₂') := by rw [hprod]
      _ = 2 * π * s₁' * (2 * π * s₂') := by ring
  let u := x - m₁
  let v := y - m₁'
  have hy_sub : y - (a • x + b) = v - a • u := by
    simp only [u, v, ← hm₁', smul_sub]
    abel
  have hx_sub : x - (a' • y + b') = u - a' • v := by
    simp only [u, v, hm₁, smul_sub]
    abel
  have hquad_num :
      s₁ * ‖v - a • u‖ ^ 2 + s₂ * ‖u‖ ^ 2 = s₂' * ‖v‖ ^ 2 + s₁' * ‖u - a' • v‖ ^ 2 := by
    rw [norm_sub_smul_sq v u a, norm_sub_smul_sq u v a']
    have hc : ⟪u, v⟫ = ⟪v, u⟫ := real_inner_comm v u
    calc
      s₁ * (‖v‖ ^ 2 - 2 * a * ⟪v, u⟫ + a ^ 2 * ‖u‖ ^ 2) + s₂ * ‖u‖ ^ 2
        = s₁ * ‖v‖ ^ 2 - 2 * (s₁ * a) * ⟪v, u⟫ + (s₁ * a ^ 2 + s₂) * ‖u‖ ^ 2 := by ring
      _ = (s₁' * a' ^ 2 + s₂') * ‖v‖ ^ 2 - 2 * (s₁' * a') * ⟪v, u⟫ + s₁' * ‖u‖ ^ 2 := by
        rw [← hvar₁, hcov, hvar₂]
      _ = s₂' * ‖v‖ ^ 2 + s₁' * (‖u‖ ^ 2 - 2 * a' * ⟪v, u⟫ + a' ^ 2 * ‖v‖ ^ 2) := by ring
      _ = s₂' * ‖v‖ ^ 2 + s₁' * (‖u‖ ^ 2 - 2 * a' * ⟪u, v⟫ + a' ^ 2 * ‖v‖ ^ 2) := by rw [hc]
  have hquad : -‖y - (a • x + b)‖ ^ 2 / (2 * s₂) + -‖x - m₁‖ ^ 2 / (2 * s₁) =
      -‖y - m₁'‖ ^ 2 / (2 * s₁') + -‖x - (a' • y + b')‖ ^ 2 / (2 * s₂') := by
    change -‖y - (a • x + b)‖ ^ 2 / (2 * s₂) + -‖u‖ ^ 2 / (2 * s₁) =
      -‖v‖ ^ 2 / (2 * s₁') + -‖x - (a' • y + b')‖ ^ 2 / (2 * s₂')
    rw [hy_sub, hx_sub]
    have hs₁_ne : s₁ ≠ 0 := hs₁.ne'
    have hs₂_ne : s₂ ≠ 0 := hs₂.ne'
    have hs₁'_ne : s₁' ≠ 0 := hs₁'.ne'
    have hs₂'_ne : s₂' ≠ 0 := hs₂'.ne'
    calc
      -‖v - a • u‖ ^ 2 / (2 * s₂) + -‖u‖ ^ 2 / (2 * s₁)
        = -(s₁ * ‖v - a • u‖ ^ 2 + s₂ * ‖u‖ ^ 2) / (2 * (s₁ * s₂)) := by
          field_simp; ring
      _ = -(s₂' * ‖v‖ ^ 2 + s₁' * ‖u - a' • v‖ ^ 2) / (2 * (s₁' * s₂')) := by
          rw [hquad_num, hprod]
      _ = -‖v‖ ^ 2 / (2 * s₁') + -‖u - a' • v‖ ^ 2 / (2 * s₂') := by
          field_simp; ring
  calc
    (2 * π * s₂) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖y - (a • x + b)‖ ^ 2 / (2 * s₂)) *
        ((2 * π * s₁) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x - m₁‖ ^ 2 / (2 * s₁))) =
      ((2 * π * s₂) ^ (-(Fintype.card ι : ℝ) / 2) *
          (2 * π * s₁) ^ (-(Fintype.card ι : ℝ) / 2)) *
        exp (-‖y - (a • x + b)‖ ^ 2 / (2 * s₂) + -‖x - m₁‖ ^ 2 / (2 * s₁)) := by
      rw [exp_add]
      ring
    _ = ((2 * π * s₁') ^ (-(Fintype.card ι : ℝ) / 2) *
          (2 * π * s₂') ^ (-(Fintype.card ι : ℝ) / 2)) *
        exp (-‖y - m₁'‖ ^ 2 / (2 * s₁') + -‖x - (a' • y + b')‖ ^ 2 / (2 * s₂')) := by
      rw [hpref, hquad]
    _ = (2 * π * s₁') ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖y - m₁'‖ ^ 2 / (2 * s₁')) *
        ((2 * π * s₂') ^ (-(Fintype.card ι : ℝ) / 2) *
          exp (-‖x - (a' • y + b')‖ ^ 2 / (2 * s₂'))) := by
      rw [exp_add]
      ring

private lemma isotropic_gaussian_compProd_eq_swap
    {m₁ b m₁' b' : EuclideanSpace ℝ ι} {a a' s₁ s₂ s₁' s₂' : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hs₁' : 0 ≤ s₁') (hs₂' : 0 ≤ s₂')
    (hm₁ : m₁ = a' • m₁' + b') (hm₁' : a • m₁ + b = m₁')
    (hvar₁ : s₁ = s₁' * a' ^ 2 + s₂') (hcov : s₁ * a = s₁' * a')
    (hvar₂ : s₁ * a ^ 2 + s₂ = s₁')
    {κ κ' : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)}
    (hκ : ∀ x, κ x = multivariateGaussian (a • x + b) (s₂ • (1 : Matrix ι ι ℝ)))
    (hκ' : ∀ y, κ' y = multivariateGaussian (a' • y + b') (s₂' • (1 : Matrix ι ι ℝ))) :
    (multivariateGaussian m₁ (s₁ • (1 : Matrix ι ι ℝ))) ⊗ₘ κ =
      ((multivariateGaussian m₁' (s₁' • (1 : Matrix ι ι ℝ))) ⊗ₘ κ').map Prod.swap := by
  let κ₀ : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun x ↦ multivariateGaussian (a • x + b) (s₂ • (1 : Matrix ι ι ℝ)),
      measurable_affine_multivariateGaussian a s₂ b⟩
  let κ₀' : Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) :=
    ⟨fun y ↦ multivariateGaussian (a' • y + b') (s₂' • (1 : Matrix ι ι ℝ)),
      measurable_affine_multivariateGaussian a' s₂' b'⟩
  have hκ_eq : κ = κ₀ := by ext x : 1; exact hκ x
  have hκ'_eq : κ' = κ₀' := by ext y : 1; exact hκ' y
  rw [hκ_eq, hκ'_eq]
  have : IsMarkovKernel κ₀ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  have : IsMarkovKernel κ₀' :=
    ⟨fun y ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩
  refine (MeasurableEquiv.toLp 2
      (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)).map_measurableEquiv_injective ?_
  apply Measure.ext_of_charFun
  funext t
  rw [MeasurableEquiv.coe_toLp,
    charFun_compProd_multivariateGaussian_smul_one m₁ b a hs₁ hs₂ t]
  have hswap : (((multivariateGaussian m₁' (s₁' • (1 : Matrix ι ι ℝ))) ⊗ₘ κ₀').map Prod.swap).map
      (WithLp.toLp 2) =
      (((multivariateGaussian m₁' (s₁' • (1 : Matrix ι ι ℝ))) ⊗ₘ κ₀').map (WithLp.toLp 2)).map
        (fun z : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) ↦
          WithLp.toLp 2 (WithLp.ofLp z).swap) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hchar_swap : charFun
      ((((multivariateGaussian m₁' (s₁' • (1 : Matrix ι ι ℝ))) ⊗ₘ κ₀').map Prod.swap).map
        (WithLp.toLp 2)) t =
      charFun (((multivariateGaussian m₁' (s₁' • (1 : Matrix ι ι ℝ))) ⊗ₘ κ₀').map (WithLp.toLp 2))
        (WithLp.toLp 2 (WithLp.ofLp t).swap) := by
    rw [hswap, charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext z
    congr 2
    simp only [WithLp.prod_inner_apply, Prod.fst_swap, Prod.snd_swap, add_comm]
  rw [hchar_swap, charFun_compProd_multivariateGaussian_smul_one m₁' b' a' hs₁' hs₂']
  congr 1
  change (((⟪(WithLp.ofLp t).1, m₁⟫ + ⟪(WithLp.ofLp t).2, a • m₁ + b⟫ : ℝ) : ℂ) * Complex.I -
      (((s₁ * ‖(WithLp.ofLp t).1‖ ^ 2 +
          2 * s₁ * a * ⟪(WithLp.ofLp t).1, (WithLp.ofLp t).2⟫ +
          (s₁ * a ^ 2 + s₂) * ‖(WithLp.ofLp t).2‖ ^ 2) / 2 : ℝ) : ℂ)) =
    (((⟪(WithLp.ofLp t).2, m₁'⟫ + ⟪(WithLp.ofLp t).1, a' • m₁' + b'⟫ : ℝ) : ℂ) * Complex.I -
      (((s₁' * ‖(WithLp.ofLp t).2‖ ^ 2 +
          2 * s₁' * a' * ⟪(WithLp.ofLp t).2, (WithLp.ofLp t).1⟫ +
          (s₁' * a' ^ 2 + s₂') * ‖(WithLp.ofLp t).1‖ ^ 2) / 2 : ℝ) : ℂ))
  rw [← hm₁, hm₁', real_inner_comm (WithLp.ofLp t).2 (WithLp.ofLp t).1,
    mul_assoc 2 s₁' a', ← hcov, ← mul_assoc 2 s₁ a, ← hvar₁, ← hvar₂]
  push_cast
  ring

end IsotropicGaussianEngines

/-! ### 3. Forward DDPM Transition Kernels and Exact Multi-Step Marginals -/

section ForwardKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-step forward DDPM Gaussian transition kernel at step `k : Fin T`, mapping `u` to
`multivariateGaussian (√(ddpmAlpha β k) • u) (β k • 1)`. -/
def ddpmForwardStepKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun u := multivariateGaussian (√(ddpmAlpha β k) • u) (β k • (1 : Matrix ι ι ℝ))
  measurable' := by
    have h := measurable_affine_multivariateGaussian (ι := ι) (√(ddpmAlpha β k)) (β k) 0
    simpa only [add_zero] using h

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmForwardStepKernel`. -/
theorem ddpmForwardStepKernel_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    ⇑(ddpmForwardStepKernel (ι := ι) β k) =
      fun u ↦ multivariateGaussian (√(ddpmAlpha β k) • u) (β k • (1 : Matrix ι ι ℝ)) := by
  rfl

@[simp, grind =]
theorem ddpmForwardStepKernel_apply {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u : EuclideanSpace ℝ ι) :
    ddpmForwardStepKernel (ι := ι) β k u =
      multivariateGaussian (√(ddpmAlpha β k) • u) (β k • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- `ddpmForwardStepKernel β k` is a Markov kernel on `EuclideanSpace ℝ ι`. -/
instance instIsMarkovKernelDdpmForwardStepKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    IsMarkovKernel (ddpmForwardStepKernel (ι := ι) β k) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩

/-- Multi-step forward DDPM transition kernel from step `0` to step `k : ℕ`, defined recursively
by `0 ↦ Kernel.id` and `k + 1 ↦ ddpmForwardStepKernel β ⟨k, hk⟩ ∘ₖ ddpmForwardChainKernel β k`
when `k < T` (and stationary for `T ≤ k`). -/
def ddpmForwardChainKernel {T : ℕ} (β : Fin T → ℝ) :
    ℕ → Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι)
  | 0 => Kernel.id
  | k + 1 =>
      if hk : k < T then
        (ddpmForwardStepKernel β ⟨k, hk⟩) ∘ₖ (ddpmForwardChainKernel β k)
      else
        ddpmForwardChainKernel β k

@[simp, grind =]
theorem ddpmForwardChainKernel_zero {T : ℕ} (β : Fin T → ℝ) :
    ddpmForwardChainKernel (ι := ι) β 0 = Kernel.id := by
  rfl

/-- One-step unfolding of `ddpmForwardChainKernel` for `k < T`. -/
theorem ddpmForwardChainKernel_succ_of_lt {T : ℕ} (β : Fin T → ℝ) {k : ℕ} (hk : k < T) :
    ddpmForwardChainKernel (ι := ι) β (k + 1) =
      (ddpmForwardStepKernel β ⟨k, hk⟩) ∘ₖ (ddpmForwardChainKernel β k) := by
  rw [ddpmForwardChainKernel]
  split_ifs
  rfl

/-- Stationarity of `ddpmForwardChainKernel` beyond `T ≤ k`. -/
theorem ddpmForwardChainKernel_succ_of_ge {T : ℕ} (β : Fin T → ℝ) {k : ℕ} (hk : T ≤ k) :
    ddpmForwardChainKernel (ι := ι) β (k + 1) = ddpmForwardChainKernel (ι := ι) β k := by
  rw [ddpmForwardChainKernel]
  split_ifs with h
  · exact absurd (Nat.lt_of_lt_of_le h hk) (lt_irrefl _)
  · rfl

/-- `ddpmForwardChainKernel β k` is a Markov kernel for every `k : ℕ`. -/
instance instIsMarkovKernelDdpmForwardChainKernel {T : ℕ} (β : Fin T → ℝ) (k : ℕ) :
    IsMarkovKernel (ddpmForwardChainKernel (ι := ι) β k) := by
  induction k with
  | zero => exact inferInstanceAs (IsMarkovKernel Kernel.id)
  | succ k ih =>
    rw [ddpmForwardChainKernel]
    split_ifs with hk <;> infer_instance

/-- Exact `k`-step forward Gaussian marginal law: for `hβ : IsDiffusionSchedule T β`, `k ≤ T`, and
every `u₀`, `ddpmForwardChainKernel β k u₀ = N(√(ᾱ_k) • u₀, (1 - ᾱ_k) • 1)`. -/
theorem ddpmForwardChainKernel_apply {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : ℕ} (hk : k ≤ T) (u₀ : EuclideanSpace ℝ ι) :
    ddpmForwardChainKernel (ι := ι) β k u₀ =
      multivariateGaussian (√(ddpmAlphaBar β k) • u₀)
        ((1 - ddpmAlphaBar β k) • (1 : Matrix ι ι ℝ)) := by
  induction k with
  | zero =>
    rw [ddpmForwardChainKernel_zero, Kernel.id_apply, ddpmAlphaBar_zero, Real.sqrt_one, one_smul,
      sub_self, zero_smul, multivariateGaussian_zero_right]
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    rw [ddpmForwardChainKernel_succ_of_lt β hk_lt, Kernel.comp_apply,
      ih (Nat.le_of_succ_le hk), ddpmForwardStepKernel_def]
    have hbind := bind_multivariateGaussian_smul_one
      (√(ddpmAlphaBar β k) • u₀) (0 : EuclideanSpace ℝ ι) (√(ddpmAlpha β ⟨k, hk_lt⟩))
      (sub_ddpmAlphaBar_nonneg hβ k) (hβ.nonneg ⟨k, hk_lt⟩)
    simp only [add_zero] at hbind
    rw [hbind, smul_smul, mul_comm (√(ddpmAlpha β ⟨k, hk_lt⟩)),
      ← Real.sqrt_mul (ddpmAlphaBar_nonneg hβ k), ← ddpmAlphaBar_succ_of_lt β hk_lt,
      Real.sq_sqrt (ddpmAlpha_nonneg hβ ⟨k, hk_lt⟩),
      ddpmAlpha_mul_one_sub_add_beta β ⟨k, hk_lt⟩]

/-- Pushing an isotropic Gaussian prior `N(m, σ₀Sq • 1)` (`0 ≤ σ₀Sq`) through one forward step
`ddpmForwardStepKernel β k` yields `N(√(α_k) • m, (α_k * σ₀Sq + β_k) • 1)`. -/
theorem bind_multivariateGaussian_ddpmForwardStepKernel {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (m : EuclideanSpace ℝ ι)
    {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    (multivariateGaussian m (σ₀Sq • (1 : Matrix ι ι ℝ))).bind (ddpmForwardStepKernel β k) =
      multivariateGaussian (√(ddpmAlpha β k) • m)
        ((ddpmAlpha β k * σ₀Sq + β k) • (1 : Matrix ι ι ℝ)) := by
  rw [ddpmForwardStepKernel_def]
  have h := bind_multivariateGaussian_smul_one m (0 : EuclideanSpace ℝ ι) (√(ddpmAlpha β k))
    hσ (hβ.nonneg k)
  simpa only [add_zero, Real.sq_sqrt (ddpmAlpha_nonneg hβ k)] using h

/-- Pushing an isotropic Gaussian prior `N(m, σ₀Sq • 1)` (`0 ≤ σ₀Sq`) through `k ≤ T` forward steps
`ddpmForwardChainKernel β k` yields `N(√(ᾱ_k) • m, (ᾱ_k * σ₀Sq + (1 - ᾱ_k)) • 1)`. -/
theorem bind_multivariateGaussian_ddpmForwardChainKernel {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) {k : ℕ} (hk : k ≤ T) (m : EuclideanSpace ℝ ι)
    {σ₀Sq : ℝ} (hσ : 0 ≤ σ₀Sq) :
    (multivariateGaussian m (σ₀Sq • (1 : Matrix ι ι ℝ))).bind (ddpmForwardChainKernel β k) =
      multivariateGaussian (√(ddpmAlphaBar β k) • m)
        ((ddpmAlphaBar β k * σ₀Sq + (1 - ddpmAlphaBar β k)) • (1 : Matrix ι ι ℝ)) := by
  have hfun : ⇑(ddpmForwardChainKernel (ι := ι) β k) =
      fun u₀ ↦ multivariateGaussian (√(ddpmAlphaBar β k) • u₀)
        ((1 - ddpmAlphaBar β k) • (1 : Matrix ι ι ℝ)) :=
    funext (ddpmForwardChainKernel_apply hβ hk)
  rw [hfun]
  have h := bind_multivariateGaussian_smul_one m (0 : EuclideanSpace ℝ ι) (√(ddpmAlphaBar β k))
    hσ (sub_ddpmAlphaBar_nonneg hβ k)
  simpa only [add_zero, Real.sq_sqrt (ddpmAlphaBar_nonneg hβ k)] using h

/-- Identity-covariance preservation: when `u₀ ~ N(m, 1)`, the `k`-step forward marginal (`k ≤ T`)
is `N(√(ᾱ_k) • m, 1)`. -/
theorem bind_multivariateGaussian_one_ddpmForwardChainKernel {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) {k : ℕ} (hk : k ≤ T) (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian m (1 : Matrix ι ι ℝ)).bind (ddpmForwardChainKernel β k) =
      multivariateGaussian (√(ddpmAlphaBar β k) • m) (1 : Matrix ι ι ℝ) := by
  have h := bind_multivariateGaussian_ddpmForwardChainKernel hβ hk m zero_le_one
  have hcov : ddpmAlphaBar β k * 1 + (1 - ddpmAlphaBar β k) = 1 := by ring
  simpa only [one_smul, hcov] using h

/-- For `u₀ ~ N(m, 1)` and `k ≤ T`, the covariance matrix of the `k`-step forward marginal is
identically `1`. -/
theorem covMatrix_bind_multivariateGaussian_one_ddpmForwardChainKernel {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) {k : ℕ} (hk : k ≤ T) (m : EuclideanSpace ℝ ι) :
    covMatrix ((multivariateGaussian m (1 : Matrix ι ι ℝ)).bind (ddpmForwardChainKernel β k)) =
      (1 : Matrix ι ι ℝ) := by
  rw [bind_multivariateGaussian_one_ddpmForwardChainKernel hβ hk m,
    covMatrix_multivariateGaussian _ Matrix.PosSemidef.one]

end ForwardKernels

/-! ### 4. Reverse Posterior Parameters, Reparameterization, and `ε`-Mean -/

section PosteriorAlgebra

/-- Exact DDPM reverse bridge posterior variance `β̃_k = ((1 - ᾱ_k) / (1 - ᾱ_{k+1})) * β_k`. -/
def ddpmPosteriorVar {T : ℕ} (β : Fin T → ℝ) (k : Fin T) : ℝ :=
  (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) * β k

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmPosteriorVar`. -/
theorem ddpmPosteriorVar_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T) :
    ddpmPosteriorVar β k = (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) * β k := by
  rfl

/-- At step `k = 0`, the reverse bridge posterior variance vanishes (`ddpmPosteriorVar β k = 0`). -/
theorem ddpmPosteriorVar_zero_step {T : ℕ} (β : Fin T → ℝ) {k : Fin T} (hk : (k : ℕ) = 0) :
    ddpmPosteriorVar β k = 0 := by
  rw [ddpmPosteriorVar_def, hk, ddpmAlphaBar_zero]
  simp

/-- Under `IsDiffusionSchedule T β`, for every step `1 ≤ k`, `0 < ddpmPosteriorVar β k`. -/
theorem ddpmPosteriorVar_pos {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : Fin T} (hk : 1 ≤ (k : ℕ)) :
    0 < ddpmPosteriorVar β k := by
  rw [ddpmPosteriorVar_def]
  have hnum : 0 < 1 - ddpmAlphaBar β k :=
    sub_ddpmAlphaBar_pos hβ hk (Nat.zero_lt_of_lt k.isLt)
  have hden : 0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) :=
    sub_ddpmAlphaBar_coe_succ_pos hβ k
  have hβk : 0 < β k := hβ.pos k
  positivity

/-- Under `IsDiffusionSchedule T β`, `ddpmPosteriorVar β k < β k` for every `k : Fin T`. -/
theorem ddpmPosteriorVar_lt_beta {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (k : Fin T) :
    ddpmPosteriorVar β k < β k := by
  rw [ddpmPosteriorVar_def]
  have hden : 0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) := sub_ddpmAlphaBar_coe_succ_pos hβ k
  have hβk : 0 < β k := hβ.pos k
  have hᾱ : 0 < ddpmAlphaBar β k := ddpmAlphaBar_pos hβ k
  have hdiff : 1 - ddpmAlphaBar β k < 1 - ddpmAlphaBar β ((k : ℕ) + 1) := by
    rw [ddpmAlphaBar_coe_succ, ddpmAlpha_apply]
    nlinarith
  have hdiv : (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) < 1 :=
    (div_lt_one hden).mpr hdiff
  nlinarith

/-- Under `IsDiffusionSchedule T β`, `0 ≤ ddpmPosteriorVar β k` for every `k : Fin T`. -/
theorem ddpmPosteriorVar_nonneg {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (k : Fin T) :
    0 ≤ ddpmPosteriorVar β k := by
  rw [ddpmPosteriorVar_def]
  have hnum : 0 ≤ 1 - ddpmAlphaBar β k := sub_ddpmAlphaBar_nonneg hβ k
  have hden : 0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) := sub_ddpmAlphaBar_coe_succ_pos hβ k
  have hβk : 0 ≤ β k := hβ.nonneg k
  positivity

variable {ι : Type*}

/-- Exact DDPM reverse bridge posterior mean `μ̃_k(u_t, u₀)` conditioning `u_k` on
`(u_{k+1}, u₀)`. -/
def ddpmPosteriorMean {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u_t u₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (√(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u_t +
    (√(ddpmAlphaBar β k) * β k / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u₀

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmPosteriorMean`. -/
theorem ddpmPosteriorMean_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u_t u₀ : EuclideanSpace ℝ ι) :
    ddpmPosteriorMean β k u_t u₀ =
      (√(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u_t +
        (√(ddpmAlphaBar β k) * β k / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u₀ := by
  rfl

/-- At step `k = 0` under `IsDiffusionSchedule T β`, `ddpmPosteriorMean β k u_t u₀ = u₀`. -/
theorem ddpmPosteriorMean_zero_step {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : Fin T} (hk : (k : ℕ) = 0) (u_t u₀ : EuclideanSpace ℝ ι) :
    ddpmPosteriorMean β k u_t u₀ = u₀ := by
  have hT : 0 < T := Nat.zero_lt_of_lt k.isLt
  have hk_eq : k = ⟨0, hT⟩ := Fin.ext hk
  rw [ddpmPosteriorMean_def, hk, ddpmAlphaBar_zero, sub_self, mul_zero, zero_div, zero_smul,
    zero_add, Real.sqrt_one, one_mul, zero_add, one_sub_ddpmAlphaBar_one β hT, ← hk_eq,
    div_self (hβ.pos k).ne', one_smul]

/-- Forward DDPM noise reparameterization `u_k = √(ᾱ_k) • u₀ + √(1 - ᾱ_k) • ε`. -/
def ddpmNoisyState {T : ℕ} (β : Fin T → ℝ) (k : ℕ)
    (u₀ ε : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  √(ddpmAlphaBar β k) • u₀ + √(1 - ddpmAlphaBar β k) • ε

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmNoisyState`. -/
theorem ddpmNoisyState_def {T : ℕ} (β : Fin T → ℝ) (k : ℕ)
    (u₀ ε : EuclideanSpace ℝ ι) :
    ddpmNoisyState β k u₀ ε = √(ddpmAlphaBar β k) • u₀ + √(1 - ddpmAlphaBar β k) • ε := by
  rfl

@[simp, grind =]
theorem ddpmNoisyState_zero {T : ℕ} (β : Fin T → ℝ) (u₀ ε : EuclideanSpace ℝ ι) :
    ddpmNoisyState β 0 u₀ ε = u₀ := by
  simp [ddpmNoisyState_def]

/-- Noise-parameterized (`ε`-parameterized) DDPM posterior mean
`(√(α_k))⁻¹ • (u_t - ((1 - α_k) / √(1 - ᾱ_{k+1})) • ε)`. -/
def ddpmEpsMean {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u_t ε : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (√(ddpmAlpha β k))⁻¹ •
    (u_t - ((1 - ddpmAlpha β k) / √(1 - ddpmAlphaBar β ((k : ℕ) + 1))) • ε)

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmEpsMean`. -/
theorem ddpmEpsMean_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u_t ε : EuclideanSpace ℝ ι) :
    ddpmEpsMean β k u_t ε =
      (√(ddpmAlpha β k))⁻¹ •
        (u_t - ((1 - ddpmAlpha β k) / √(1 - ddpmAlphaBar β ((k : ℕ) + 1))) • ε) := by
  rfl

/-- Difference of two `ddpmEpsMean` evaluations at the same state `u_t`. -/
theorem ddpmEpsMean_sub_ddpmEpsMean {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u_t ε₁ ε₂ : EuclideanSpace ℝ ι) :
    ddpmEpsMean β k u_t ε₁ - ddpmEpsMean β k u_t ε₂ =
      (β k / (√(ddpmAlpha β k) * √(1 - ddpmAlphaBar β ((k : ℕ) + 1)))) • (ε₂ - ε₁) := by
  rw [ddpmEpsMean_def, ddpmEpsMean_def, ddpmAlpha_apply, ← smul_sub, sub_sub_sub_cancel_left,
    ← smul_sub, smul_smul]
  congr 1
  ring

/-- Exact algebraic equivalence between the `(u_t, u₀)`-parameterized posterior mean and the
`(u_t, ε)`-parameterized posterior mean along `u_t = ddpmNoisyState β (k + 1) u₀ ε`. -/
theorem ddpmPosteriorMean_ddpmNoisyState_eq_ddpmEpsMean {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (u₀ ε : EuclideanSpace ℝ ι) :
    ddpmPosteriorMean β k (ddpmNoisyState β ((k : ℕ) + 1) u₀ ε) u₀ =
      ddpmEpsMean β k (ddpmNoisyState β ((k : ℕ) + 1) u₀ ε) ε := by
  rw [ddpmPosteriorMean_def, ddpmEpsMean_def, ddpmNoisyState_def]
  have hα_pos : 0 < ddpmAlpha β k := ddpmAlpha_pos hβ k
  have hᾱ_nonneg : 0 ≤ ddpmAlphaBar β k := ddpmAlphaBar_nonneg hβ k
  have hden_pos : 0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) := sub_ddpmAlphaBar_coe_succ_pos hβ k
  have hsqrtα_ne : √(ddpmAlpha β k) ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
  have hsqrt_den_ne : √(1 - ddpmAlphaBar β ((k : ℕ) + 1)) ≠ 0 := (Real.sqrt_pos.mpr hden_pos).ne'
  have hden_ne : 1 - ddpmAlphaBar β ((k : ℕ) + 1) ≠ 0 := hden_pos.ne'
  have hsqrt_succ : √(ddpmAlphaBar β ((k : ℕ) + 1)) = √(ddpmAlphaBar β k) * √(ddpmAlpha β k) := by
    rw [ddpmAlphaBar_coe_succ, Real.sqrt_mul hᾱ_nonneg]
  have hsqα : √(ddpmAlpha β k) ^ 2 = ddpmAlpha β k := Real.sq_sqrt hα_pos.le
  have hsq_den :
      √(1 - ddpmAlphaBar β ((k : ℕ) + 1)) ^ 2 = 1 - ddpmAlphaBar β ((k : ℕ) + 1) :=
    Real.sq_sqrt hden_pos.le
  have hrec := ddpmAlpha_mul_one_sub_add_beta β k
  have hcoeff_u₀ :
      √(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) *
          √(ddpmAlphaBar β ((k : ℕ) + 1)) +
        √(ddpmAlphaBar β k) * β k / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) =
      (√(ddpmAlpha β k))⁻¹ * √(ddpmAlphaBar β ((k : ℕ) + 1)) := by
    rw [hsqrt_succ]
    field_simp
    rw [← hrec]
    ring_nf
    rw [hsqα]
    ring
  have hcoeff_ε :
      √(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) *
          √(1 - ddpmAlphaBar β ((k : ℕ) + 1)) =
      (√(ddpmAlpha β k))⁻¹ *
        (√(1 - ddpmAlphaBar β ((k : ℕ) + 1)) -
          (1 - ddpmAlpha β k) / √(1 - ddpmAlphaBar β ((k : ℕ) + 1))) := by
    field_simp
    rw [hsqα, hsq_den]
    have hsub :
        ddpmAlpha β k * (1 - ddpmAlphaBar β k) =
          1 - ddpmAlphaBar β ((k : ℕ) + 1) - (1 - ddpmAlpha β k) := by
      rw [ddpmAlpha_apply] at hrec ⊢
      linarith [hrec]
    rw [hsub]
    ring
  rw [smul_add, smul_smul, smul_smul, add_right_comm, ← add_smul, hcoeff_u₀,
    smul_sub, smul_add, smul_smul, smul_smul, smul_smul]
  have hε_smul :
      ((√(ddpmAlpha β k))⁻¹ * √(1 - ddpmAlphaBar β ((k : ℕ) + 1))) • ε -
        ((√(ddpmAlpha β k))⁻¹ *
          ((1 - ddpmAlpha β k) / √(1 - ddpmAlphaBar β ((k : ℕ) + 1)))) • ε =
      (√(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1)) *
          √(1 - ddpmAlphaBar β ((k : ℕ) + 1))) • ε := by
    rw [← sub_smul, ← mul_sub, ← hcoeff_ε]
  rw [add_sub_assoc, hε_smul]

/-- At step `k = 0`, the reconstruction residual `u₀ - ddpmEpsMean β k (ddpmNoisyState β 1 u₀ ε) ε'`
reduces to `(√(β_k) / √(α_k)) • (ε' - ε)`. -/
theorem sub_ddpmEpsMean_ddpmNoisyState_one {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) {k : Fin T} (hk : (k : ℕ) = 0)
    (u₀ ε ε' : EuclideanSpace ℝ ι) :
    u₀ - ddpmEpsMean β k (ddpmNoisyState β 1 u₀ ε) ε' =
      (√(β k) / √(ddpmAlpha β k)) • (ε' - ε) := by
  have hk1 : (k : ℕ) + 1 = 1 := by omega
  have hu₀ : u₀ = ddpmEpsMean β k (ddpmNoisyState β 1 u₀ ε) ε := by
    calc
      u₀ = ddpmPosteriorMean β k (ddpmNoisyState β 1 u₀ ε) u₀ :=
        (ddpmPosteriorMean_zero_step hβ hk _ u₀).symm
      _ = ddpmPosteriorMean β k (ddpmNoisyState β ((k : ℕ) + 1) u₀ ε) u₀ := by rw [hk1]
      _ = ddpmEpsMean β k (ddpmNoisyState β ((k : ℕ) + 1) u₀ ε) ε :=
        ddpmPosteriorMean_ddpmNoisyState_eq_ddpmEpsMean hβ k u₀ ε
      _ = ddpmEpsMean β k (ddpmNoisyState β 1 u₀ ε) ε := by rw [hk1]
  conv_lhs => arg 1; rw [hu₀]
  rw [ddpmEpsMean_sub_ddpmEpsMean, hk1]
  have hT : 0 < T := Nat.zero_lt_of_lt k.isLt
  have hk_eq : k = ⟨0, hT⟩ := Fin.ext hk
  rw [one_sub_ddpmAlphaBar_one β hT, ← hk_eq]
  have hβk : 0 < β k := hβ.pos k
  have hαk : 0 < ddpmAlpha β k := ddpmAlpha_pos hβ k
  have hsqrtβ_ne : √(β k) ≠ 0 := (Real.sqrt_pos.mpr hβk).ne'
  have hsqrtα_ne : √(ddpmAlpha β k) ≠ 0 := (Real.sqrt_pos.mpr hαk).ne'
  congr 1
  field_simp
  exact (Real.sq_sqrt hβk.le).symm

end PosteriorAlgebra

/-! ### 5. Pushforward Law, Reverse Posterior Kernel, and Measure Disintegration -/

section ReverseDisintegration

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pushing standard Gaussian noise `ε ~ N(0, 1)` forward along `ddpmNoisyState β k u₀` produces
`N(√(ᾱ_k) • u₀, (1 - ᾱ_k) • 1)`. -/
theorem map_ddpmNoisyState {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    (k : ℕ) (u₀ : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (ddpmNoisyState β k u₀) =
      multivariateGaussian (√(ddpmAlphaBar β k) • u₀)
        ((1 - ddpmAlphaBar β k) • (1 : Matrix ι ι ℝ)) := by
  have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι) Matrix.PosSemidef.one
    (√(ddpmAlphaBar β k) • u₀) (√(1 - ddpmAlphaBar β k))
  have hfun : ddpmNoisyState (ι := ι) β k u₀ =
      fun ε ↦ √(ddpmAlphaBar β k) • u₀ + √(1 - ddpmAlphaBar β k) • ε := rfl
  rw [hfun]
  simpa only [smul_zero, add_zero, Real.sq_sqrt (sub_ddpmAlphaBar_nonneg hβ k)] using h

/-- For `k ≤ T` under `IsDiffusionSchedule T β`, pushing `N(0, 1)` forward along
`ddpmNoisyState β k u₀` recovers `ddpmForwardChainKernel β k u₀`. -/
theorem map_ddpmNoisyState_eq_ddpmForwardChainKernel {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) {k : ℕ} (hk : k ≤ T) (u₀ : EuclideanSpace ℝ ι) :
    (multivariateGaussian 0 (1 : Matrix ι ι ℝ)).map (ddpmNoisyState β k u₀) =
      ddpmForwardChainKernel (ι := ι) β k u₀ := by
  rw [map_ddpmNoisyState hβ k u₀, ddpmForwardChainKernel_apply hβ hk u₀]

/-- Reverse DDPM bridge posterior Markov kernel
`u_t ↦ N(ddpmPosteriorMean β k u_t u₀, β̃_k • 1)`. -/
def ddpmPosteriorKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T) (u₀ : EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun u_t :=
    multivariateGaussian (ddpmPosteriorMean β k u_t u₀)
      (ddpmPosteriorVar β k • (1 : Matrix ι ι ℝ))
  measurable' := by
    let a := √(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1))
    let b := (√(ddpmAlphaBar β k) * β k / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u₀
    have h := measurable_affine_multivariateGaussian a (ddpmPosteriorVar β k) b
    simpa only [ddpmPosteriorMean_def, a, b] using h

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmPosteriorKernel`. -/
theorem ddpmPosteriorKernel_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u₀ u_t : EuclideanSpace ℝ ι) :
    ddpmPosteriorKernel β k u₀ u_t =
      multivariateGaussian (ddpmPosteriorMean β k u_t u₀)
        (ddpmPosteriorVar β k • (1 : Matrix ι ι ℝ)) := by
  rfl

@[simp, grind =]
theorem ddpmPosteriorKernel_apply {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u₀ u_t : EuclideanSpace ℝ ι) :
    ddpmPosteriorKernel β k u₀ u_t =
      multivariateGaussian (ddpmPosteriorMean β k u_t u₀)
        (ddpmPosteriorVar β k • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- `ddpmPosteriorKernel β k u₀` is a Markov kernel on `EuclideanSpace ℝ ι`. -/
instance instIsMarkovKernelDdpmPosteriorKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (u₀ : EuclideanSpace ℝ ι) :
    IsMarkovKernel (ddpmPosteriorKernel β k u₀) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma ddpm_bridge_moment_relations {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (u₀ : EuclideanSpace ℝ ι) :
    let s₁ := 1 - ddpmAlphaBar β k
    let s₂ := β k
    let s₁' := 1 - ddpmAlphaBar β ((k : ℕ) + 1)
    let s₂' := ddpmPosteriorVar β k
    let a := √(ddpmAlpha β k)
    let a' := √(ddpmAlpha β k) * (1 - ddpmAlphaBar β k) / (1 - ddpmAlphaBar β ((k : ℕ) + 1))
    let m₁ := √(ddpmAlphaBar β k) • u₀
    let m₁' := √(ddpmAlphaBar β ((k : ℕ) + 1)) • u₀
    let b' := (√(ddpmAlphaBar β k) * β k / (1 - ddpmAlphaBar β ((k : ℕ) + 1))) • u₀
    m₁ = a' • m₁' + b' ∧
      a • m₁ + (0 : EuclideanSpace ℝ ι) = m₁' ∧
      s₁ = s₁' * a' ^ 2 + s₂' ∧
      s₁ * a = s₁' * a' ∧
      s₁ * a ^ 2 + s₂ = s₁' := by
  have hα_nonneg : 0 ≤ ddpmAlpha β k := ddpmAlpha_nonneg hβ k
  have hᾱ_nonneg : 0 ≤ ddpmAlphaBar β k := ddpmAlphaBar_nonneg hβ k
  have hden_ne : 1 - ddpmAlphaBar β ((k : ℕ) + 1) ≠ 0 :=
    (sub_ddpmAlphaBar_coe_succ_pos hβ k).ne'
  have hsqrt_succ : √(ddpmAlphaBar β ((k : ℕ) + 1)) = √(ddpmAlphaBar β k) * √(ddpmAlpha β k) := by
    rw [ddpmAlphaBar_coe_succ, Real.sqrt_mul hᾱ_nonneg]
  have hsqα : √(ddpmAlpha β k) ^ 2 = ddpmAlpha β k := Real.sq_sqrt hα_nonneg
  have hrec := ddpmAlpha_mul_one_sub_add_beta β k
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [smul_smul, ← add_smul, hsqrt_succ]
    congr 1
    field_simp
    rw [← hrec]
    ring_nf
    rw [hsqα]
    ring
  · simp only [add_zero, smul_smul, hsqrt_succ]
    congr 1
    ring
  · simp only [ddpmPosteriorVar_def]
    field_simp
    rw [← hrec, hsqα]
    ring
  · field_simp
  · rw [hsqα, mul_comm, hrec]

/-- Pointwise Bayes Gaussian density identity for DDPM at every intermediate step `1 ≤ k`:
`p(u_{k+1} | u_k) * p(u_k | u₀) = p(u_{k+1} | u₀) * p(u_k | u_{k+1}, u₀)`. -/
theorem ddpm_bayes_pdf_eq {T : ℕ} {β : Fin T → ℝ} (hβ : IsDiffusionSchedule T β)
    {k : Fin T} (hk : 1 ≤ (k : ℕ)) (u₀ u_prev u_curr : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (√(ddpmAlpha β k) • u_prev) (β k • (1 : Matrix ι ι ℝ)) u_curr *
        multivariateGaussianPDFReal (√(ddpmAlphaBar β k) • u₀)
          ((1 - ddpmAlphaBar β k) • (1 : Matrix ι ι ℝ)) u_prev =
      multivariateGaussianPDFReal (√(ddpmAlphaBar β ((k : ℕ) + 1)) • u₀)
          ((1 - ddpmAlphaBar β ((k : ℕ) + 1)) • (1 : Matrix ι ι ℝ)) u_curr *
        multivariateGaussianPDFReal (ddpmPosteriorMean β k u_curr u₀)
          (ddpmPosteriorVar β k • (1 : Matrix ι ι ℝ)) u_prev := by
  obtain ⟨hm₁, hm₁', hvar₁, hcov, hvar₂⟩ := ddpm_bridge_moment_relations hβ k u₀
  have hs₁ : 0 < 1 - ddpmAlphaBar β k :=
    sub_ddpmAlphaBar_pos hβ hk (Nat.zero_lt_of_lt k.isLt)
  have hs₂ : 0 < β k := hβ.pos k
  have hs₁' : 0 < 1 - ddpmAlphaBar β ((k : ℕ) + 1) := sub_ddpmAlphaBar_coe_succ_pos hβ k
  have hs₂' : 0 < ddpmPosteriorVar β k := ddpmPosteriorVar_pos hβ hk
  simpa only [add_zero, ddpmPosteriorMean_def] using
    isotropic_gaussian_bayes_pdf_eq hs₁ hs₂ hs₁' hs₂' hm₁ hm₁' hvar₁ hcov hvar₂ u_prev u_curr

/-- Measure-level joint bridge disintegration for ALL steps `k : Fin T` (both `k = 0` and `1 ≤ k`):
the joint law of `(u_k, u_{k+1})` given `u₀` equals the swapped composition-product of the `(k + 1)`
marginal with `ddpmPosteriorKernel β k u₀`. -/
theorem compProd_ddpmForwardStepKernel_eq_swap_posterior {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (u₀ : EuclideanSpace ℝ ι) :
    (ddpmForwardChainKernel (ι := ι) β k u₀).compProd (ddpmForwardStepKernel β k) =
      ((ddpmForwardChainKernel (ι := ι) β ((k : ℕ) + 1) u₀).compProd
        (ddpmPosteriorKernel β k u₀)).map Prod.swap := by
  rw [ddpmForwardChainKernel_apply hβ k.isLt.le u₀,
    ddpmForwardChainKernel_apply hβ k.isLt u₀]
  obtain ⟨hm₁, hm₁', hvar₁, hcov, hvar₂⟩ := ddpm_bridge_moment_relations hβ k u₀
  exact isotropic_gaussian_compProd_eq_swap
    (sub_ddpmAlphaBar_nonneg hβ k) (hβ.nonneg k)
    (sub_ddpmAlphaBar_coe_succ_pos hβ k).le (ddpmPosteriorVar_nonneg hβ k)
    hm₁ hm₁' hvar₁ hcov hvar₂
    (fun x ↦ by simp [ddpmForwardStepKernel_apply])
    (fun y ↦ by simp [ddpmPosteriorKernel_apply, ddpmPosteriorMean_def])

/-- Unit-covariance Gaussian reverse Markov kernel for initial prior `u₀ ~ N(m, 1)`, mapping
`u_t ↦ N(√(α_k) • u_t + (β_k * √(ᾱ_k)) • m, β_k • 1)`. -/
def ddpmUnitGaussianReverseKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (m : EuclideanSpace ℝ ι) :
    Kernel (EuclideanSpace ℝ ι) (EuclideanSpace ℝ ι) where
  toFun u_t :=
    multivariateGaussian (√(ddpmAlpha β k) • u_t + (β k * √(ddpmAlphaBar β k)) • m)
      (β k • (1 : Matrix ι ι ℝ))
  measurable' := measurable_multivariateGaussian.comp
    ((((measurable_id.const_smul (√(ddpmAlpha β k))).add_const
      ((β k * √(ddpmAlphaBar β k)) • m))).prodMk measurable_const)

/-- Defining formula for `PaperLib.ProbabilityTheory.ddpmUnitGaussianReverseKernel`. -/
theorem ddpmUnitGaussianReverseKernel_def {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (m u_t : EuclideanSpace ℝ ι) :
    ddpmUnitGaussianReverseKernel β k m u_t =
      multivariateGaussian (√(ddpmAlpha β k) • u_t + (β k * √(ddpmAlphaBar β k)) • m)
        (β k • (1 : Matrix ι ι ℝ)) := by
  rfl

@[simp, grind =]
theorem ddpmUnitGaussianReverseKernel_apply {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (m u_t : EuclideanSpace ℝ ι) :
    ddpmUnitGaussianReverseKernel β k m u_t =
      multivariateGaussian (√(ddpmAlpha β k) • u_t + (β k * √(ddpmAlphaBar β k)) • m)
        (β k • (1 : Matrix ι ι ℝ)) := by
  rfl

/-- `ddpmUnitGaussianReverseKernel β k m` is a Markov kernel on `EuclideanSpace ℝ ι`. -/
instance instIsMarkovKernelDdpmUnitGaussianReverseKernel {T : ℕ} (β : Fin T → ℝ) (k : Fin T)
    (m : EuclideanSpace ℝ ι) :
    IsMarkovKernel (ddpmUnitGaussianReverseKernel β k m) :=
  ⟨fun _ ↦ inferInstanceAs (IsProbabilityMeasure (multivariateGaussian _ _))⟩

omit [Fintype ι] [DecidableEq ι] in
private lemma ddpm_unit_gaussian_moment_relations {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (m : EuclideanSpace ℝ ι) :
    let m₁ := √(ddpmAlphaBar β k) • m
    let m₁' := √(ddpmAlphaBar β ((k : ℕ) + 1)) • m
    let a := √(ddpmAlpha β k)
    let b' := (β k * √(ddpmAlphaBar β k)) • m
    m₁ = a • m₁' + b' ∧
      a • m₁ + (0 : EuclideanSpace ℝ ι) = m₁' ∧
      (1 : ℝ) = 1 * a ^ 2 + β k ∧
      (1 : ℝ) * a = 1 * a ∧
      (1 : ℝ) * a ^ 2 + β k = 1 := by
  have hα_nonneg : 0 ≤ ddpmAlpha β k := ddpmAlpha_nonneg hβ k
  have hᾱ_nonneg : 0 ≤ ddpmAlphaBar β k := ddpmAlphaBar_nonneg hβ k
  have hsqrt_succ : √(ddpmAlphaBar β ((k : ℕ) + 1)) = √(ddpmAlphaBar β k) * √(ddpmAlpha β k) := by
    rw [ddpmAlphaBar_coe_succ, Real.sqrt_mul hᾱ_nonneg]
  have hsqα : √(ddpmAlpha β k) ^ 2 = ddpmAlpha β k := Real.sq_sqrt hα_nonneg
  have hsqα' : √(ddpmAlpha β k) * √(ddpmAlpha β k) = ddpmAlpha β k := Real.mul_self_sqrt hα_nonneg
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · simp only [smul_smul, ← add_smul, hsqrt_succ]
    congr 1
    calc
      √(ddpmAlphaBar β k) = √(ddpmAlphaBar β k) * (ddpmAlpha β k + β k) := by
        rw [ddpmAlpha_apply]; ring
      _ = √(ddpmAlphaBar β k) * (√(ddpmAlpha β k) * √(ddpmAlpha β k) + β k) := by rw [hsqα']
      _ = √(ddpmAlpha β k) * (√(ddpmAlphaBar β k) * √(ddpmAlpha β k)) +
            β k * √(ddpmAlphaBar β k) := by ring
  · simp only [add_zero, smul_smul, hsqrt_succ]
    congr 1
    ring
  · rw [one_mul, hsqα, ddpmAlpha_apply]
    ring
  · rw [one_mul, hsqα, ddpmAlpha_apply]
    ring

/-- Pointwise Bayes Gaussian density identity for the unit-covariance Gaussian regime
`u₀ ~ N(m, 1)` at every step `k : Fin T`. -/
theorem ddpm_unit_gaussian_bayes_pdf_eq {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (m u_prev u_curr : EuclideanSpace ℝ ι) :
    multivariateGaussianPDFReal (√(ddpmAlpha β k) • u_prev) (β k • (1 : Matrix ι ι ℝ)) u_curr *
        multivariateGaussianPDFReal (√(ddpmAlphaBar β k) • m) (1 : Matrix ι ι ℝ) u_prev =
      multivariateGaussianPDFReal (√(ddpmAlphaBar β ((k : ℕ) + 1)) • m) (1 : Matrix ι ι ℝ) u_curr *
        multivariateGaussianPDFReal
          (√(ddpmAlpha β k) • u_curr + (β k * √(ddpmAlphaBar β k)) • m)
          (β k • (1 : Matrix ι ι ℝ)) u_prev := by
  obtain ⟨hm₁, hm₁', hvar₁, hcov, hvar₂⟩ := ddpm_unit_gaussian_moment_relations hβ k m
  have h := isotropic_gaussian_bayes_pdf_eq zero_lt_one (hβ.pos k) zero_lt_one (hβ.pos k)
    hm₁ hm₁' hvar₁ hcov hvar₂ u_prev u_curr
  simpa only [add_zero, one_smul] using h

/-- Measure-level joint reversal for the unit-covariance Gaussian regime `u₀ ~ N(m, 1)` at every
step `k : Fin T`: setting `μ_prev = N(√(ᾱ_k) • m, 1)` and `μ_curr = N(√(ᾱ_{k+1}) • m, 1)`,
`μ_prev ⊗ₘ ddpmForwardStepKernel β k = (μ_curr ⊗ₘ ddpmUnitGaussianReverseKernel β k m).map swap`. -/
theorem compProd_gaussian_one_ddpmForwardStepKernel_eq_swap {T : ℕ} {β : Fin T → ℝ}
    (hβ : IsDiffusionSchedule T β) (k : Fin T) (m : EuclideanSpace ℝ ι) :
    (multivariateGaussian (√(ddpmAlphaBar β k) • m) (1 : Matrix ι ι ℝ)).compProd
        (ddpmForwardStepKernel β k) =
      ((multivariateGaussian (√(ddpmAlphaBar β ((k : ℕ) + 1)) • m)
          (1 : Matrix ι ι ℝ)).compProd
        (ddpmUnitGaussianReverseKernel β k m)).map Prod.swap := by
  obtain ⟨hm₁, hm₁', hvar₁, hcov, hvar₂⟩ := ddpm_unit_gaussian_moment_relations hβ k m
  have h := isotropic_gaussian_compProd_eq_swap
    zero_le_one (hβ.nonneg k) zero_le_one (hβ.nonneg k)
    hm₁ hm₁' hvar₁ hcov hvar₂
    (κ := ddpmForwardStepKernel β k)
    (κ' := ddpmUnitGaussianReverseKernel β k m)
    (fun x ↦ by simp [ddpmForwardStepKernel_apply])
    (fun y ↦ rfl)
  simpa only [one_smul] using h

end ReverseDisintegration

end PaperLib.ProbabilityTheory
