/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import PaperLib.Probability.Moments.Isserlis
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Random Matrix Moments (Degrees 1, 2, 3, and 4)

For a real random matrix `E : Ω → Matrix (Fin m) (Fin n) ℝ` on a probability space `(Ω, μ)` whose
entries are independent centered Gaussians `gaussianReal 0 v` with `(v : ℝ) = σ ^ 2`, this module
establishes the following moment identities:

1. **Entrywise Isserlis–Wick moments**: vanishing of 1-entry, 3-entry, and arbitrary odd-degree
   entry expectations, pairwise covariance
   `∫ ω, E ω i₁ j₁ * E ω i₂ j₂ ∂μ = if i₁ = i₂ ∧ j₁ = j₂ then σ ^ 2 else 0`, and the four-entry
   Isserlis pairing formula.
2. **Odd-degree matrix expectations**: vanishing of `∫ ω, E ω ∂μ`, `∫ ω, A * E ω * B ∂μ`, and
   `∫ ω, E ω * A * E ω * B * E ω ∂μ`.
3. **Degree-2 matrix expectations**:
   - `∫ ω, E ω * A * E ω ∂μ = σ ^ 2 • Aᵀ`
   - `∫ ω, E ω * A * (E ω)ᵀ ∂μ = (σ ^ 2 * A.trace) • 1`
   - `∫ ω, (E ω)ᵀ * A * E ω ∂μ = (σ ^ 2 * A.trace) • 1`
   - `∫ ω, (E ω * A).trace • E ω ∂μ = σ ^ 2 • Aᵀ`
4. **Degree-4 matrix expectations (`integral_gaussianMatrix_fourth_1` .. `fourth_8`)**: the eight
   quartic matrix expectations `∫ ω, E₁ * A * E₂ * B * E₃ * C * E₄ ∂μ` with `E_k ∈ {E, Eᵀ}` up to
   swapping `E` and `Eᵀ`.

## Main results

* `ProbabilityTheory.integrable_prod_gaussianMatrix_entry`,
  `ProbabilityTheory.integral_gaussianMatrix_entry_eq_zero`,
  `ProbabilityTheory.integral_two_entry_gaussianMatrix`,
  `ProbabilityTheory.integral_three_entry_gaussianMatrix`,
  `ProbabilityTheory.integral_four_entry_gaussianMatrix`: entrywise moments.
* `ProbabilityTheory.integral_gaussianMatrix_eq_zero`,
  `ProbabilityTheory.integral_gaussianMatrix_degree_one_eq_zero`,
  `ProbabilityTheory.integral_gaussianMatrix_degree_three_eq_zero`: odd-degree vanishing.
* `ProbabilityTheory.integral_gaussianMatrix_mul_const_mul`,
  `ProbabilityTheory.integral_gaussianMatrix_mul_const_mul_transpose`,
  `ProbabilityTheory.integral_gaussianMatrix_transpose_mul_const_mul`,
  `ProbabilityTheory.integral_trace_gaussianMatrix_mul_smul`: degree-2 expectations.
* `ProbabilityTheory.integral_gaussianMatrix_fourth_1`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_2`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_3`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_4`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_5`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_6`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_7`,
  `ProbabilityTheory.integral_gaussianMatrix_fourth_8`: degree-4 expectations.

## References

* G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  Studies in Advanced Mathematics **118**, Cambridge University Press, 2010,
  doi:10.1017/cbo9780511801334, ISBN 978-0-521-19452-5.
* L. Isserlis, *On a formula for the product-moment coefficient of any order of a normal
  frequency distribution in any number of variables*, Biometrika **12** (1918), 134–139,
  doi:10.1093/biomet/12.1-2.134.
* S. Janson, *Gaussian Hilbert Spaces*, Cambridge University Press, 1997,
  doi:10.1017/cbo9780511526169, ISBN 978-0-521-56128-0.
* R. Vershynin, *High-Dimensional Probability: An Introduction with Applications in Data
  Science*, Cambridge Series in Statistical and Probabilistic Mathematics **47**, Cambridge
  University Press, 2018, doi:10.1017/9781108231596, ISBN 978-1-108-41519-4.

## Tags

random matrix, Gaussian matrix, Isserlis theorem, Wick formula, matrix moments
-/

public section

open Finset MeasureTheory Matrix WithLp
open scoped BigOperators Matrix Matrix.Norms.Frobenius NNReal Real

namespace ProbabilityTheory

/-! ### 1. Multivariate Gaussian Embedding and Entrywise Moments -/

section EntrywiseMoments

private lemma hasLaw_toLp_gaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) :
    HasLaw (fun ω ↦ toLp 2 (fun p : Fin m × Fin n ↦ E ω p.1 p.2))
      (multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ))) μ := by
  let X : (Fin m × Fin n) → Ω → ℝ := fun p ω ↦ E ω p.1 p.2
  have hX_meas : ∀ p, AEMeasurable (X p) μ := fun p ↦ (hLaw p.1 p.2).aemeasurable
  have hX_gauss : ∀ p, HasGaussianLaw (X p) μ := fun p ↦ (hLaw p.1 p.2).hasGaussianLaw
  have hPi_gauss : HasGaussianLaw (fun ω p ↦ X p ω) μ :=
    iIndepFun.hasGaussianLaw hX_gauss hIndep
  let Y : Ω → EuclideanSpace ℝ (Fin m × Fin n) := fun ω ↦ toLp 2 (fun p ↦ X p ω)
  have hY_meas : AEMeasurable Y μ :=
    (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin n ↦ ℝ)).measurable.comp_aemeasurable
      (aemeasurable_pi_iff.mpr hX_meas)
  have hY_gauss : IsGaussian (μ.map Y) := by
    let eCLM : ((Fin m × Fin n) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin m × Fin n) :=
      (EuclideanSpace.equiv (Fin m × Fin n) ℝ).symm.toContinuousLinearMap
    exact (hPi_gauss.map eCLM).isGaussian_map
  have hY_mean : ∫ y, y ∂(μ.map Y) = 0 := by
    ext p
    rw [eval_integral_piLp (fun q ↦ IsGaussian.integrable_dual (μ.map Y)
        (EuclideanSpace.proj q)),
      integral_map hY_meas (by fun_prop),
      show (fun ω ↦ Y ω p) = X p from rfl,
      (hLaw p.1 p.2).integral_eq, integral_id_gaussianReal]
    simp
  let S : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ := σ ^ 2 • 1
  have hS_psd : S.PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmap_eq : μ.map Y = multivariateGaussian 0 S := by
    apply IsGaussian.ext (by simp [hY_mean])
    ext x y
    rw [TauCeti.covarianceBilin_eq_covMatrix (μ.map Y) IsGaussian.memLp_two_id x y,
      covarianceBilin_multivariateGaussian hS_psd x y]
    have hcov : TauCeti.covMatrix (μ.map Y) = S := by
      ext p q
      rw [TauCeti.covMatrix_apply,
        covariance_map (by fun_prop) (by fun_prop) hY_meas]
      change cov[X p, X q; μ] = S p q
      rcases eq_or_ne p q with rfl | hpq
      · rw [covariance_self (hX_gauss p).memLp_two.aemeasurable,
          (hLaw p.1 p.2).variance_eq, variance_id_gaussianReal, hv]
        simp [S]
      · rw [(hIndep.indepFun hpq).covariance_eq_zero (hX_gauss p).memLp_two
          (hX_gauss q).memLp_two]
        simp [S, hpq]
    rw [hcov]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact ⟨hY_meas, hmap_eq⟩

/-- Any finite product of entries of an independent centered Gaussian random matrix is
integrable. -/
theorem integrable_prod_gaussianMatrix_entry {Ω α : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (s : Finset α) (idx : α → Fin m × Fin n) :
    Integrable (fun ω ↦ ∏ u ∈ s, E ω (idx u).1 (idx u).2) μ := by
  have hY :=
    hasLaw_toLp_gaussianMatrix hIndep hLaw (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  simpa using integrable_prod_of_hasLaw_multivariateGaussian_zero hY s idx

/-- Every entry of a centered Gaussian random matrix has expectation zero. -/
theorem integral_gaussianMatrix_entry_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ) (i : Fin m) (j : Fin n) :
    ∫ ω, E ω i j ∂μ = 0 := by
  rw [(hLaw i j).integral_eq, integral_id_gaussianReal]

/-- Two-entry covariance of an independent centered Gaussian random matrix:
`∫ ω, E ω i₁ j₁ * E ω i₂ j₂ ∂μ = if i₁ = i₂ ∧ j₁ = j₂ then σ ^ 2 else 0`. -/
theorem integral_two_entry_gaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) :
    ∫ ω, E ω i₁ j₁ * E ω i₂ j₂ ∂μ = if i₁ = i₂ ∧ j₁ = j₂ then σ ^ 2 else 0 := by
  have hY := hasLaw_toLp_gaussianMatrix hIndep hLaw hv
  have hS : (σ ^ 2 • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmul := integral_mul_of_hasLaw_multivariateGaussian_zero hY hS (i₁, j₁) (i₂, j₂)
  simpa [Matrix.one_apply, Prod.mk.injEq] using hmul

/-- Three-entry expectation of an independent centered Gaussian random matrix vanishes. -/
theorem integral_three_entry_gaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) (i₃ : Fin m) (j₃ : Fin n) :
    ∫ ω, E ω i₁ j₁ * E ω i₂ j₂ * E ω i₃ j₃ ∂μ = 0 := by
  have hY := hasLaw_toLp_gaussianMatrix hIndep hLaw (Real.sq_sqrt (NNReal.coe_nonneg v)).symm
  have hS : ((Real.sqrt v) ^ 2 • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  let idx : Fin 3 → Fin m × Fin n := ![(i₁, j₁), (i₂, j₂), (i₃, j₃)]
  have hodd : Odd (Finset.univ : Finset (Fin 3)).card := by decide
  have h0 := integral_prod_of_hasLaw_multivariateGaussian_zero_of_odd hY hS hodd idx
  simpa [idx, Fin.prod_univ_three, mul_assoc] using h0

/-- Four-entry Isserlis pairing formula for an independent centered Gaussian random matrix:
`∫ ω, E ω i₁ j₁ * E ω i₂ j₂ * E ω i₃ j₃ * E ω i₄ j₄ ∂μ = σ ^ 4 * (δ₁₂ δ₃₄ + δ₁₃ δ₂₄ + δ₁₄ δ₂₃)`.
-/
theorem integral_four_entry_gaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n)
    (i₃ : Fin m) (j₃ : Fin n) (i₄ : Fin m) (j₄ : Fin n) :
    ∫ ω, E ω i₁ j₁ * E ω i₂ j₂ * E ω i₃ j₃ * E ω i₄ j₄ ∂μ =
      σ ^ 4 *
        ((if i₁ = i₂ ∧ j₁ = j₂ then (1 : ℝ) else 0) *
            (if i₃ = i₄ ∧ j₃ = j₄ then 1 else 0) +
          (if i₁ = i₃ ∧ j₁ = j₃ then 1 else 0) *
            (if i₂ = i₄ ∧ j₂ = j₄ then 1 else 0) +
          (if i₁ = i₄ ∧ j₁ = j₄ then 1 else 0) *
            (if i₂ = i₃ ∧ j₂ = j₃ then 1 else 0)) := by
  have hY := hasLaw_toLp_gaussianMatrix hIndep hLaw hv
  have hS : (σ ^ 2 • (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hcomp : ∫ ω, E ω i₁ j₁ * E ω i₂ j₂ * E ω i₃ j₃ * E ω i₄ j₄ ∂μ =
      ∫ x : EuclideanSpace ℝ (Fin m × Fin n),
        x (i₁, j₁) * x (i₂, j₂) * x (i₃, j₃) * x (i₄, j₄)
          ∂(multivariateGaussian 0 (σ ^ 2 • 1)) := by
    simpa [Function.comp_def] using hY.integral_comp
      (f := fun x : EuclideanSpace ℝ (Fin m × Fin n) ↦
        x (i₁, j₁) * x (i₂, j₂) * x (i₃, j₃) * x (i₄, j₄)) (by fun_prop)
  rw [hcomp, TauCeti.Probability.integral_mul_mul_mul_multivariateGaussian hS
    (i₁, j₁) (i₂, j₂) (i₃, j₃) (i₄, j₄)]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Prod.mk.injEq]
  ring

end EntrywiseMoments

/-! ### 2. Matrix Bochner Integration Helpers -/

section MatrixIntegralHelpers

private lemma integral_matrix_eq_of_entries {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p q : ℕ} {F : Ω → Matrix (Fin p) (Fin q) ℝ} {M : Matrix (Fin p) (Fin q) ℝ}
    (hF : ∀ i j, Integrable (fun ω ↦ F ω i j) μ)
    (hM : ∀ i j, ∫ ω, F ω i j ∂μ = M i j) :
    ∫ ω, F ω ∂μ = M := by
  let LLin : Matrix (Fin p) (Fin q) ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p × Fin q) :=
    { toFun := fun A ↦ toLp 2 (fun k : Fin p × Fin q ↦ A k.1 k.2)
      invFun := fun x ↦ Matrix.of fun i j ↦ x.ofLp (i, j)
      left_inv := fun A ↦ by ext i j; rfl
      right_inv := fun x ↦ by ext k; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let L : Matrix (Fin p) (Fin q) ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin p × Fin q) :=
    { toLinearEquiv := LLin
      continuous_toFun := LinearMap.continuous_of_finiteDimensional LLin.toLinearMap
      continuous_invFun := LinearMap.continuous_of_finiteDimensional LLin.symm.toLinearMap }
  have hL : ∫ ω, L (F ω) ∂μ = L (∫ ω, F ω ∂μ) := L.integral_comp_comm F
  have hLM : ∫ ω, L (F ω) ∂μ = L M := by
    ext k
    rw [eval_integral_piLp (fun q' : Fin p × Fin q ↦ hF q'.1 q'.2)]
    exact hM k.1 k.2
  exact L.injective (hL.symm.trans hLM)

private lemma integrable_sum2_prod2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n k₁ k₂ : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (w : Fin k₁ → Fin k₂ → ℝ) (p₁ p₂ : Fin k₁ → Fin k₂ → Fin m × Fin n) :
    Integrable (fun ω ↦ ∑ a : Fin k₁, ∑ b : Fin k₂,
      w a b * (E ω (p₁ a b).1 (p₁ a b).2 * E ω (p₂ a b).1 (p₂ a b).2)) μ := by
  refine integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ ?_
  have hp := integrable_prod_gaussianMatrix_entry hIndep hLaw Finset.univ ![p₁ a b, p₂ a b]
  simpa [Fin.prod_univ_two] using hp.const_mul (w a b)

private lemma integral_sum2_prod2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n k₁ k₂ : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (w : Fin k₁ → Fin k₂ → ℝ) (p₁ p₂ : Fin k₁ → Fin k₂ → Fin m × Fin n) :
    (∫ ω, ∑ a : Fin k₁, ∑ b : Fin k₂,
      w a b * (E ω (p₁ a b).1 (p₁ a b).2 * E ω (p₂ a b).1 (p₂ a b).2) ∂μ) =
      ∑ a : Fin k₁, ∑ b : Fin k₂, w a b *
        (if (p₁ a b).1 = (p₂ a b).1 ∧ (p₁ a b).2 = (p₂ a b).2 then σ ^ 2 else 0) := by
  have hint : ∀ a b, Integrable (fun ω ↦ w a b *
      (E ω (p₁ a b).1 (p₁ a b).2 * E ω (p₂ a b).1 (p₂ a b).2)) μ := fun a b ↦ by
    have hp := integrable_prod_gaussianMatrix_entry hIndep hLaw Finset.univ ![p₁ a b, p₂ a b]
    simpa [Fin.prod_univ_two] using hp.const_mul (w a b)
  rw [integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_finsetSum _ fun b _ ↦ hint a b]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_const_mul, integral_two_entry_gaussianMatrix hIndep hLaw hv]

private lemma integrable_sum6_prod4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n k₁ k₂ k₃ k₄ k₅ k₆ : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (w : Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → ℝ)
    (p₁ p₂ p₃ p₄ : Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → Fin m × Fin n) :
    Integrable (fun ω ↦ ∑ c₁ : Fin k₁, ∑ c₂ : Fin k₂, ∑ c₃ : Fin k₃, ∑ c₄ : Fin k₄,
      ∑ c₅ : Fin k₅, ∑ c₆ : Fin k₆, w c₁ c₂ c₃ c₄ c₅ c₆ *
        (E ω (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2)) μ := by
  refine integrable_finsetSum _ fun c₁ _ ↦ integrable_finsetSum _ fun c₂ _ ↦
    integrable_finsetSum _ fun c₃ _ ↦ integrable_finsetSum _ fun c₄ _ ↦
    integrable_finsetSum _ fun c₅ _ ↦ integrable_finsetSum _ fun c₆ _ ↦ ?_
  have hp := integrable_prod_gaussianMatrix_entry hIndep hLaw Finset.univ
    ![p₁ c₁ c₂ c₃ c₄ c₅ c₆, p₂ c₁ c₂ c₃ c₄ c₅ c₆, p₃ c₁ c₂ c₃ c₄ c₅ c₆, p₄ c₁ c₂ c₃ c₄ c₅ c₆]
  simpa [Fin.prod_univ_four, mul_assoc] using hp.const_mul (w c₁ c₂ c₃ c₄ c₅ c₆)

private lemma integral_sum6_prod4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n k₁ k₂ k₃ k₄ k₅ k₆ : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (w : Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → ℝ)
    (p₁ p₂ p₃ p₄ : Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → Fin m × Fin n) :
    (∫ ω, ∑ c₁ : Fin k₁, ∑ c₂ : Fin k₂, ∑ c₃ : Fin k₃, ∑ c₄ : Fin k₄,
      ∑ c₅ : Fin k₅, ∑ c₆ : Fin k₆, w c₁ c₂ c₃ c₄ c₅ c₆ *
        (E ω (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 *
         E ω (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2) ∂μ) =
      σ ^ 4 * ∑ c₁ : Fin k₁, ∑ c₂ : Fin k₂, ∑ c₃ : Fin k₃, ∑ c₄ : Fin k₄,
        ∑ c₅ : Fin k₅, ∑ c₆ : Fin k₆, w c₁ c₂ c₃ c₄ c₅ c₆ *
          ((if (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 then (1 : ℝ) else 0) *
            (if (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2 then 1 else 0) +
          (if (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 then 1 else 0) *
            (if (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2 then 1 else 0) +
          (if (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2 then 1 else 0) *
            (if (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 = (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 ∧
              (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 = (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 then 1 else 0)) := by
  have hint : ∀ c₁ c₂ c₃ c₄ c₅ c₆, Integrable (fun ω ↦ w c₁ c₂ c₃ c₄ c₅ c₆ *
      (E ω (p₁ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₁ c₁ c₂ c₃ c₄ c₅ c₆).2 *
       E ω (p₂ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₂ c₁ c₂ c₃ c₄ c₅ c₆).2 *
       E ω (p₃ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₃ c₁ c₂ c₃ c₄ c₅ c₆).2 *
       E ω (p₄ c₁ c₂ c₃ c₄ c₅ c₆).1 (p₄ c₁ c₂ c₃ c₄ c₅ c₆).2)) μ := fun c₁ c₂ c₃ c₄ c₅ c₆ ↦ by
    have hp := integrable_prod_gaussianMatrix_entry hIndep hLaw Finset.univ
      ![p₁ c₁ c₂ c₃ c₄ c₅ c₆, p₂ c₁ c₂ c₃ c₄ c₅ c₆, p₃ c₁ c₂ c₃ c₄ c₅ c₆, p₄ c₁ c₂ c₃ c₄ c₅ c₆]
    simpa [Fin.prod_univ_four, mul_assoc] using hp.const_mul (w c₁ c₂ c₃ c₄ c₅ c₆)
  rw [integral_finsetSum _ fun c₁ _ ↦ integrable_finsetSum _ fun c₂ _ ↦
    integrable_finsetSum _ fun c₃ _ ↦ integrable_finsetSum _ fun c₄ _ ↦
    integrable_finsetSum _ fun c₅ _ ↦ integrable_finsetSum _ fun c₆ _ ↦
      hint c₁ c₂ c₃ c₄ c₅ c₆]
  simp_rw [integral_finsetSum _ fun c₂ _ ↦ integrable_finsetSum _ fun c₃ _ ↦
    integrable_finsetSum _ fun c₄ _ ↦ integrable_finsetSum _ fun c₅ _ ↦
    integrable_finsetSum _ fun c₆ _ ↦ hint _ c₂ c₃ c₄ c₅ c₆]
  simp_rw [integral_finsetSum _ fun c₃ _ ↦ integrable_finsetSum _ fun c₄ _ ↦
    integrable_finsetSum _ fun c₅ _ ↦ integrable_finsetSum _ fun c₆ _ ↦ hint _ _ c₃ c₄ c₅ c₆]
  simp_rw [integral_finsetSum _ fun c₄ _ ↦ integrable_finsetSum _ fun c₅ _ ↦
    integrable_finsetSum _ fun c₆ _ ↦ hint _ _ _ c₄ c₅ c₆]
  simp_rw [integral_finsetSum _ fun c₅ _ ↦ integrable_finsetSum _ fun c₆ _ ↦
    hint _ _ _ _ c₅ c₆]
  simp_rw [integral_finsetSum _ fun c₆ _ ↦ hint _ _ _ _ _ c₆]
  simp_rw [integral_const_mul, integral_four_entry_gaussianMatrix hIndep hLaw hv]
  simp_rw [← mul_assoc, mul_comm _ (σ ^ 4), mul_assoc, ← Finset.mul_sum]

end MatrixIntegralHelpers

/-! ### 3. Odd-Degree Matrix Expectations (Degrees 1 and 3) -/

section OddDegreeMoments

/-- A centered Gaussian random matrix has expectation zero: `∫ ω, E ω ∂μ = 0`. -/
theorem integral_gaussianMatrix_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ) :
    ∫ ω, E ω ∂μ = 0 :=
  integral_matrix_eq_of_entries (fun i j ↦ (hLaw i j).hasGaussianLaw.integrable)
    (fun i j ↦ integral_gaussianMatrix_entry_eq_zero hLaw i j)

/-- Any degree-1 deterministic matrix sandwich `A * E ω * B` has expectation zero. -/
theorem integral_gaussianMatrix_degree_one_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n p q : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (A : Matrix (Fin p) (Fin m) ℝ) (B : Matrix (Fin n) (Fin q) ℝ) :
    ∫ ω, A * E ω * B ∂μ = 0 := by
  have hint_term : ∀ (i : Fin p) (j : Fin q) (k : Fin n) (l : Fin m),
      Integrable (fun ω ↦ (A i l * B k j) * E ω l k) μ := fun i j k l ↦
    (hLaw l k).hasGaussianLaw.integrable.const_mul (A i l * B k j)
  have hrew : ∀ (ω : Ω) (i : Fin p) (j : Fin q),
      (A * E ω * B) i j = ∑ k : Fin n, ∑ l : Fin m, (A i l * B k j) * E ω l k := fun ω i j ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hint : ∀ i j, Integrable (fun ω ↦ (A * E ω * B) i j) μ := fun i j ↦ by
    simp_rw [hrew _ i j]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term i j k l
  refine integral_matrix_eq_of_entries hint fun i j ↦ ?_
  simp_rw [hrew _ i j, Matrix.zero_apply]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ hint_term i j k l]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [integral_finsetSum _ fun l _ ↦ hint_term i j k l]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  rw [integral_const_mul, integral_gaussianMatrix_entry_eq_zero hLaw l k, mul_zero]

/-- Any degree-3 Gaussian matrix product `E ω * A * E ω * B * E ω` has expectation zero. -/
theorem integral_gaussianMatrix_degree_three_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, E ω * A * E ω * B * E ω ∂μ = 0 := by
  have hint_term : ∀ (i : Fin m) (j : Fin n) (c₄ : Fin m) (c₃ : Fin n) (c₂ : Fin m) (c₁ : Fin n),
      Integrable (fun ω ↦ (A c₁ c₂ * B c₃ c₄) * (E ω i c₁ * E ω c₂ c₃ * E ω c₄ j)) μ :=
    fun i j c₄ c₃ c₂ c₁ ↦ by
      have hp := integrable_prod_gaussianMatrix_entry hIndep hLaw Finset.univ
        ![(i, c₁), (c₂, c₃), (c₄, j)]
      simpa [Fin.prod_univ_three, mul_assoc] using hp.const_mul (A c₁ c₂ * B c₃ c₄)
  have hrew : ∀ (ω : Ω) (i : Fin m) (j : Fin n),
      (E ω * A * E ω * B * E ω) i j =
        ∑ c₄ : Fin m, ∑ c₃ : Fin n, ∑ c₂ : Fin m, ∑ c₁ : Fin n,
          (A c₁ c₂ * B c₃ c₄) * (E ω i c₁ * E ω c₂ c₃ * E ω c₄ j) := fun ω i j ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₄ _ ↦ Finset.sum_congr rfl fun c₃ _ ↦
      Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ by ring
  have hint : ∀ i j, Integrable (fun ω ↦ (E ω * A * E ω * B * E ω) i j) μ := fun i j ↦ by
    simp_rw [hrew _ i j]
    exact integrable_finsetSum _ fun c₄ _ ↦ integrable_finsetSum _ fun c₃ _ ↦
      integrable_finsetSum _ fun c₂ _ ↦ integrable_finsetSum _ fun c₁ _ ↦
        hint_term i j c₄ c₃ c₂ c₁
  refine integral_matrix_eq_of_entries hint fun i j ↦ ?_
  simp_rw [hrew _ i j]
  rw [integral_finsetSum _ fun c₄ _ ↦ integrable_finsetSum _ fun c₃ _ ↦
    integrable_finsetSum _ fun c₂ _ ↦ integrable_finsetSum _ fun c₁ _ ↦
      hint_term i j c₄ c₃ c₂ c₁]
  simp only [Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c₄ _ ↦ ?_
  rw [integral_finsetSum _ fun c₃ _ ↦ integrable_finsetSum _ fun c₂ _ ↦
    integrable_finsetSum _ fun c₁ _ ↦ hint_term i j c₄ c₃ c₂ c₁]
  refine Finset.sum_eq_zero fun c₃ _ ↦ ?_
  rw [integral_finsetSum _ fun c₂ _ ↦ integrable_finsetSum _ fun c₁ _ ↦
    hint_term i j c₄ c₃ c₂ c₁]
  refine Finset.sum_eq_zero fun c₂ _ ↦ ?_
  rw [integral_finsetSum _ fun c₁ _ ↦ hint_term i j c₄ c₃ c₂ c₁]
  refine Finset.sum_eq_zero fun c₁ _ ↦ ?_
  rw [integral_const_mul, integral_three_entry_gaussianMatrix hIndep hLaw, mul_zero]

end OddDegreeMoments

/-! ### 4. Degree-2 Gaussian Matrix Expectations -/

section DegreeTwoMoments

private lemma integral_gaussianMatrix_second_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n r s k₁ k₂ : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (F : Ω → Matrix (Fin r) (Fin s) ℝ) (M : Matrix (Fin r) (Fin s) ℝ)
    (w : Fin k₁ → Fin k₂ → ℝ)
    (p₁ p₂ : Fin r → Fin s → Fin k₁ → Fin k₂ → Fin m × Fin n)
    (hrew : ∀ (ω : Ω) (i : Fin r) (j : Fin s),
      F ω i j =
        ∑ l : Fin k₁, ∑ k : Fin k₂, w l k *
          (E ω (p₁ i j l k).1 (p₁ i j l k).2 * E ω (p₂ i j l k).1 (p₂ i j l k).2))
    (hM : ∀ (i : Fin r) (j : Fin s),
      (∑ l : Fin k₁, ∑ k : Fin k₂, w l k *
        if (p₁ i j l k).1 = (p₂ i j l k).1 ∧ (p₁ i j l k).2 = (p₂ i j l k).2
        then σ ^ 2 else 0) = M i j) :
    ∫ ω, F ω ∂μ = M := by
  have hint : ∀ i j, Integrable (fun ω ↦ F ω i j) μ := fun i j ↦ by
    simp_rw [hrew _ i j]
    exact integrable_sum2_prod2 hIndep hLaw w (p₁ i j) (p₂ i j)
  refine integral_matrix_eq_of_entries hint fun i j ↦ ?_
  simp_rw [hrew _ i j]
  rw [integral_sum2_prod2 hIndep hLaw hv w (p₁ i j) (p₂ i j)]
  exact hM i j

/-- Degree-2 Gaussian matrix expectation: `∫ ω, E ω * A * E ω ∂μ = σ ^ 2 • Aᵀ`. -/
theorem integral_gaussianMatrix_mul_const_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, E ω * A * E ω ∂μ = σ ^ 2 • Aᵀ := by
  refine integral_gaussianMatrix_second_aux hIndep hLaw hv _ _
    (fun l k ↦ A k l) (fun i _ _ k ↦ (i, k)) (fun _ j l _ ↦ (l, j))
    (fun ω i j ↦ by
      simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun i j ↦ by
      simp [ite_and, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, mul_comm])

/-- Degree-2 Gaussian matrix expectation:
`∫ ω, E ω * A * (E ω)ᵀ ∂μ = (σ ^ 2 * A.trace) • 1`. -/
theorem integral_gaussianMatrix_mul_const_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) (A : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, E ω * A * (E ω)ᵀ ∂μ = (σ ^ 2 * A.trace) • 1 := by
  refine integral_gaussianMatrix_second_aux hIndep hLaw hv _ _
    (fun l k ↦ A k l) (fun i _ _ k ↦ (i, k)) (fun _ j l _ ↦ (j, l))
    (fun ω i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp [Matrix.trace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_comm]
      · simp [hij, Matrix.smul_apply])

/-- Degree-2 Gaussian matrix expectation:
`∫ ω, (E ω)ᵀ * A * E ω ∂μ = (σ ^ 2 * A.trace) • 1`. -/
theorem integral_gaussianMatrix_transpose_mul_const_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) (A : Matrix (Fin m) (Fin m) ℝ) :
    ∫ ω, (E ω)ᵀ * A * E ω ∂μ = (σ ^ 2 * A.trace) • 1 := by
  refine integral_gaussianMatrix_second_aux hIndep hLaw hv _ _
    (fun l k ↦ A k l) (fun i _ _ k ↦ (k, i)) (fun _ j l _ ↦ (l, j))
    (fun ω i j ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring)
    (fun i j ↦ by
      by_cases hij : i = j
      · subst hij
        simp [Matrix.trace, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_comm]
      · simp [hij, Matrix.smul_apply])

/-- Degree-2 trace-weighted Gaussian matrix expectation:
`∫ ω, (E ω * A).trace • E ω ∂μ = σ ^ 2 • Aᵀ`. -/
theorem integral_trace_gaussianMatrix_mul_smul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2) (A : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, (E ω * A).trace • E ω ∂μ = σ ^ 2 • Aᵀ := by
  refine integral_gaussianMatrix_second_aux hIndep hLaw hv _ _
    (fun k l ↦ A l k) (fun _ _ k l ↦ (k, l)) (fun i j _ _ ↦ (i, j))
    (fun ω i j ↦ by
      simp only [Matrix.smul_apply, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring)
    (fun i j ↦ by
      simp [ite_and, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, mul_comm])

end DegreeTwoMoments

/-! ### 5. Degree-4 Gaussian Matrix Expectations -/

section DegreeFourMoments

private lemma sum_ite_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P] (f : α → ℝ) :
    (∑ x ∈ s, if P then f x else 0) = if P then ∑ x ∈ s, f x else 0 := by
  split_ifs <;> simp

private lemma sum2_eq {α β : Type*} [Fintype α] [Fintype β] (f g : α → β → ℝ)
    (h : ∀ x y, f x y = g x y) : (∑ x, ∑ y, f x y) = ∑ x, ∑ y, g x y :=
  Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ h x y

private lemma sum2_swap {α β : Type*} [Fintype α] [Fintype β] (f : α → β → ℝ) (g : β → α → ℝ)
    (h : ∀ x y, f x y = g y x) : (∑ x, ∑ y, f x y) = ∑ y, ∑ x, g y x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ h x y

private lemma sum3_eq {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f g : α → β → γ → ℝ) (h : ∀ x y z, f x y z = g x y z) :
    (∑ x, ∑ y, ∑ z, f x y z) = ∑ x, ∑ y, ∑ z, g x y z :=
  Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    Finset.sum_congr rfl fun z _ ↦ h x y z

private lemma mul7_apply {n₀ n₁ n₂ n₃ n₄ n₅ n₆ n₇ : ℕ}
    (E₁ : Matrix (Fin n₀) (Fin n₁) ℝ) (A : Matrix (Fin n₁) (Fin n₂) ℝ)
    (E₂ : Matrix (Fin n₂) (Fin n₃) ℝ) (B : Matrix (Fin n₃) (Fin n₄) ℝ)
    (E₃ : Matrix (Fin n₄) (Fin n₅) ℝ) (C : Matrix (Fin n₅) (Fin n₆) ℝ)
    (E₄ : Matrix (Fin n₆) (Fin n₇) ℝ) (i : Fin n₀) (j : Fin n₇) :
    (E₁ * A * E₂ * B * E₃ * C * E₄) i j =
      ∑ c₆ : Fin n₆, ∑ c₅ : Fin n₅, ∑ c₄ : Fin n₄, ∑ c₃ : Fin n₃,
        ∑ c₂ : Fin n₂, ∑ c₁ : Fin n₁, A c₁ c₂ * B c₃ c₄ * C c₅ c₆ *
          (E₁ i c₁ * E₂ c₂ c₃ * E₃ c₄ c₅ * E₄ c₆ j) := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₆ _ ↦ Finset.sum_congr rfl fun c₅ _ ↦
    Finset.sum_congr rfl fun c₄ _ ↦ Finset.sum_congr rfl fun c₃ _ ↦
    Finset.sum_congr rfl fun c₂ _ ↦ Finset.sum_congr rfl fun c₁ _ ↦ by ring

private lemma integral_gaussianMatrix_fourth_aux {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n r s k₁ k₂ k₃ k₄ k₅ k₆ : ℕ}
    {E : Ω → Matrix (Fin m) (Fin n) ℝ} {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (F : Ω → Matrix (Fin r) (Fin s) ℝ) (M : Matrix (Fin r) (Fin s) ℝ)
    (w : Fin r → Fin s → Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → ℝ)
    (p₁ p₂ p₃ p₄ :
      Fin r → Fin s → Fin k₁ → Fin k₂ → Fin k₃ → Fin k₄ → Fin k₅ → Fin k₆ → Fin m × Fin n)
    (hrew : ∀ (ω : Ω) (i : Fin r) (j : Fin s),
      F ω i j =
        ∑ c₆ : Fin k₁, ∑ c₅ : Fin k₂, ∑ c₄ : Fin k₃, ∑ c₃ : Fin k₄,
          ∑ c₂ : Fin k₅, ∑ c₁ : Fin k₆, w i j c₆ c₅ c₄ c₃ c₂ c₁ *
            (E ω (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).1 (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).2 *
             E ω (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).1 (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).2 *
             E ω (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).1 (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).2 *
             E ω (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).1 (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).2))
    (hM : ∀ (i : Fin r) (j : Fin s),
      (σ ^ 4 * ∑ c₆ : Fin k₁, ∑ c₅ : Fin k₂, ∑ c₄ : Fin k₃, ∑ c₃ : Fin k₄,
        ∑ c₂ : Fin k₅, ∑ c₁ : Fin k₆, w i j c₆ c₅ c₄ c₃ c₂ c₁ *
          ((if (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then (1 : ℝ) else 0) *
            (if (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then 1 else 0) +
          (if (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then 1 else 0) *
            (if (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then 1 else 0) +
          (if (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₁ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₄ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then 1 else 0) *
            (if (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).1 = (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).1 ∧
              (p₂ i j c₆ c₅ c₄ c₃ c₂ c₁).2 = (p₃ i j c₆ c₅ c₄ c₃ c₂ c₁).2 then 1 else 0))) =
        M i j) :
    ∫ ω, F ω ∂μ = M := by
  have hint : ∀ i j, Integrable (fun ω ↦ F ω i j) μ := fun i j ↦ by
    simp_rw [hrew _ i j]
    exact integrable_sum6_prod4 hIndep hLaw (w i j) (p₁ i j) (p₂ i j) (p₃ i j) (p₄ i j)
  refine integral_matrix_eq_of_entries hint fun i j ↦ ?_
  simp_rw [hrew _ i j]
  rw [integral_sum6_prod4 hIndep hLaw hv (w i j) (p₁ i j) (p₂ i j) (p₃ i j) (p₄ i j)]
  exact hM i j

@[local simp]
private lemma add_one_smul_apply {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (i j : Fin d) :
    (X + Y + c • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
      X i j + Y i j + if i = j then c else 0 := by
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]

private lemma sum3_eq_if {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : Prop) [Decidable P] (f g : α → β → γ → ℝ) (h : ∀ x y z, f x y z = g x y z) :
    (if P then ∑ x, ∑ y, ∑ z, f x y z else 0) = if P then ∑ x, ∑ y, ∑ z, g x y z else 0 := by
  split_ifs
  · exact sum3_eq f g h
  · rfl

private lemma add3_eq {a₁ a₂ b₁ b₂ c₁ c₂ : ℝ} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂) :
    a₁ + b₁ + c₁ = a₂ + b₂ + c₂ := by
  rw [ha, hb, hc]

/-- Degree-4 Gaussian matrix expectation (1):
`∫ ω, E ω * A * (E ω)ᵀ * B * E ω * C * (E ω)ᵀ ∂μ =
  (σ ^ 4 * C.trace * A.trace) • B + (σ ^ 4 * (A * Cᵀ).trace) • Bᵀ +
  (σ ^ 4 * B.trace * (A * C).trace) • 1`. -/
theorem integral_gaussianMatrix_fourth_1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, E ω * A * (E ω)ᵀ * B * E ω * C * (E ω)ᵀ ∂μ =
      (σ ^ 4 * C.trace * A.trace) • B +
        (σ ^ 4 * (A * Cᵀ).trace) • Bᵀ +
        (σ ^ 4 * B.trace * (A * C).trace) • 1 := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₃, c₂))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (j, c₆))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω)ᵀ B (E ω) C (E ω)ᵀ i j) fun i j ↦ ?_
  simp only [add_one_smul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_swap _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum3_eq_if _ _ _ fun _ _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (2):
`∫ ω, E ω * A * E ω * B * (E ω)ᵀ * C * (E ω)ᵀ ∂μ =
  σ ^ 4 • (Aᵀ * B * Cᵀ) + σ ^ 4 • (C * B * A) + (σ ^ 4 * B.trace * (A * C).trace) • 1`. -/
theorem integral_gaussianMatrix_fourth_2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    ∫ ω, E ω * A * E ω * B * (E ω)ᵀ * C * (E ω)ᵀ ∂μ =
      σ ^ 4 • (Aᵀ * B * Cᵀ) + σ ^ 4 • (C * B * A) +
        (σ ^ 4 * B.trace * (A * C).trace) • 1 := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₅, c₄)) (fun _ j c₆ _ _ _ _ _ ↦ (j, c₆))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω) B (E ω)ᵀ C (E ω)ᵀ i j) fun i j ↦ ?_
  simp only [add_one_smul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_eq _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum3_eq_if _ _ _ fun _ _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (3):
`∫ ω, (E ω)ᵀ * A * E ω * B * E ω * C * (E ω)ᵀ ∂μ =
  (σ ^ 4 * C.trace * A.trace) • B + σ ^ 4 • (C * B * A) + σ ^ 4 • (Cᵀ * B * Aᵀ)`. -/
theorem integral_gaussianMatrix_fourth_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, (E ω)ᵀ * A * E ω * B * E ω * C * (E ω)ᵀ ∂μ =
      (σ ^ 4 * C.trace * A.trace) • B + σ ^ 4 • (C * B * A) + σ ^ 4 • (Cᵀ * B * Aᵀ) := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (c₁, i)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (j, c₆))
    (fun ω i j ↦ mul7_apply (E ω)ᵀ A (E ω) B (E ω) C (E ω)ᵀ i j) fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_swap _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum2_swap _ _ fun _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (4):
`∫ ω, (E ω)ᵀ * A * E ω * B * E ω * C * E ω ∂μ =
  (σ ^ 4 * A.trace) • (B * Cᵀ) + σ ^ 4 • (C * Aᵀ * Bᵀ) + (σ ^ 4 * (A * Bᵀ * C).trace) • 1`. -/
theorem integral_gaussianMatrix_fourth_4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin m) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, (E ω)ᵀ * A * E ω * B * E ω * C * E ω ∂μ =
      (σ ^ 4 * A.trace) • (B * Cᵀ) + σ ^ 4 • (C * Aᵀ * Bᵀ) +
        (σ ^ 4 * (A * Bᵀ * C).trace) • 1 := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (c₁, i)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (c₆, j))
    (fun ω i j ↦ mul7_apply (E ω)ᵀ A (E ω) B (E ω) C (E ω) i j) fun i j ↦ ?_
  simp only [add_one_smul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_eq _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum3_eq_if _ _ _ fun _ _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (5):
`∫ ω, E ω * A * (E ω)ᵀ * B * E ω * C * E ω ∂μ =
  (σ ^ 4 * A.trace) • (B * Cᵀ) + σ ^ 4 • (Bᵀ * Cᵀ * A) + (σ ^ 4 * B.trace) • (Cᵀ * Aᵀ)`. -/
theorem integral_gaussianMatrix_fourth_5 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, E ω * A * (E ω)ᵀ * B * E ω * C * E ω ∂μ =
      (σ ^ 4 * A.trace) • (B * Cᵀ) + σ ^ 4 • (Bᵀ * Cᵀ * A) +
        (σ ^ 4 * B.trace) • (Cᵀ * Aᵀ) := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₃, c₂))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (c₆, j))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω)ᵀ B (E ω) C (E ω) i j) fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_eq _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum2_eq _ _ fun _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (6):
`∫ ω, E ω * A * E ω * B * (E ω)ᵀ * C * E ω ∂μ =
  (σ ^ 4 * C.trace) • (Aᵀ * B) + σ ^ 4 • (C * Aᵀ * Bᵀ) + (σ ^ 4 * B.trace) • (Cᵀ * Aᵀ)`. -/
theorem integral_gaussianMatrix_fourth_6 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) :
    ∫ ω, E ω * A * E ω * B * (E ω)ᵀ * C * E ω ∂μ =
      (σ ^ 4 * C.trace) • (Aᵀ * B) + σ ^ 4 • (C * Aᵀ * Bᵀ) +
        (σ ^ 4 * B.trace) • (Cᵀ * Aᵀ) := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₅, c₄)) (fun _ j c₆ _ _ _ _ _ ↦ (c₆, j))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω) B (E ω)ᵀ C (E ω) i j) fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_swap _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum2_eq _ _ fun _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (7):
`∫ ω, E ω * A * E ω * B * E ω * C * (E ω)ᵀ ∂μ =
  (σ ^ 4 * C.trace) • (Aᵀ * B) + σ ^ 4 • (Bᵀ * Cᵀ * A) + (σ ^ 4 * (A * Bᵀ * C).trace) • 1`. -/
theorem integral_gaussianMatrix_fourth_7 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) :
    ∫ ω, E ω * A * E ω * B * E ω * C * (E ω)ᵀ ∂μ =
      (σ ^ 4 * C.trace) • (Aᵀ * B) + σ ^ 4 • (Bᵀ * Cᵀ * A) +
        (σ ^ 4 * (A * Bᵀ * C).trace) • 1 := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (j, c₆))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω) B (E ω) C (E ω)ᵀ i j) fun i j ↦ ?_
  simp only [add_one_smul_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_swap _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum3_eq_if _ _ _ fun _ _ _ ↦ by ring)

/-- Degree-4 Gaussian matrix expectation (8):
`∫ ω, E ω * A * E ω * B * E ω * C * E ω ∂μ =
  σ ^ 4 • (Aᵀ * B * Cᵀ) + (σ ^ 4 * (A * Cᵀ).trace) • Bᵀ + σ ^ 4 • (Cᵀ * B * Aᵀ)`. -/
theorem integral_gaussianMatrix_fourth_8 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {E : Ω → Matrix (Fin m) (Fin n) ℝ}
    {v : ℝ≥0} {σ : ℝ}
    (hIndep : iIndepFun (fun p : Fin m × Fin n ↦ fun ω ↦ E ω p.1 p.2) μ)
    (hLaw : ∀ i j, HasLaw (fun ω ↦ E ω i j) (gaussianReal 0 v) μ)
    (hv : (v : ℝ) = σ ^ 2)
    (A : Matrix (Fin n) (Fin m) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) :
    ∫ ω, E ω * A * E ω * B * E ω * C * E ω ∂μ =
      σ ^ 4 • (Aᵀ * B * Cᵀ) + (σ ^ 4 * (A * Cᵀ).trace) • Bᵀ +
        σ ^ 4 • (Cᵀ * B * Aᵀ) := by
  refine integral_gaussianMatrix_fourth_aux hIndep hLaw hv _ _
    (fun _ _ c₆ c₅ c₄ c₃ c₂ c₁ ↦ A c₁ c₂ * B c₃ c₄ * C c₅ c₆)
    (fun i _ _ _ _ _ _ c₁ ↦ (i, c₁)) (fun _ _ _ _ _ c₃ c₂ _ ↦ (c₂, c₃))
    (fun _ _ _ c₅ c₄ _ _ _ ↦ (c₄, c₅)) (fun _ j c₆ _ _ _ _ _ ↦ (c₆, j))
    (fun ω i j ↦ mul7_apply (E ω) A (E ω) B (E ω) C (E ω) i j) fun i j ↦ ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, smul_eq_mul, ite_and, mul_ite, mul_one, mul_zero, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, sum_ite_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
  exact add3_eq (sum2_eq _ _ fun _ _ ↦ by ring) (sum2_swap _ _ fun _ _ ↦ by ring)
    (sum2_swap _ _ fun _ _ ↦ by ring)

end DegreeFourMoments

end ProbabilityTheory
