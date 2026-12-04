/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.ThetaMethod

import PaperLib.NumericalAnalysis.TimeIntegration.MemoryLocalization

/-!
# Two-Level $\sigma$-Weighted Memory Discretizations, Stability, and Schur Elimination

Reusable vector-space, normed-space, Hilbert-space, and symmetric-bilinear infrastructure for
Samarskii $\sigma$-weighted two-level time discretizations `sigmaWeight σ a b = σ • b + (1 - σ) • a`
applied to localized exponential-memory systems: algebraic/convexity APIs, exact bridge to
`thetaWeight`, bilinear difference-quotient identities, single-step and multi-step unconditional
energy stability for `1 / 2 ≤ σ`, sharpness witnesses for `σ < 1 / 2`, and decoupled
Schur-complement elimination in both bilinear-form and Hilbert inner-product settings. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `NumericalAnalysis.sigmaWeight`: Samarskii's two-level $\sigma$-weighted state
  `σ • b + (1 - σ) • a`.

## Main results

- Algebraic, convexity, and `thetaWeight` bridge API: `NumericalAnalysis.sigmaWeight_zero`,
  `NumericalAnalysis.sigmaWeight_one`, `NumericalAnalysis.sigmaWeight_half`,
  `NumericalAnalysis.sigmaWeight_self`, `NumericalAnalysis.sigmaWeight_add`,
  `NumericalAnalysis.sigmaWeight_smul`, `NumericalAnalysis.map_sigmaWeight`,
  `NumericalAnalysis.sigmaWeight_sub`, `NumericalAnalysis.sigmaWeight_eq_sub_add_midpoint`,
  `NumericalAnalysis.eq_of_sigmaWeight`, `NumericalAnalysis.sigmaWeight_eq_thetaWeight`,
  `NumericalAnalysis.thetaWeight_eq_sigmaWeight`, `NumericalAnalysis.norm_sigmaWeight_le`.
- Bilinear difference-quotient identity, lower bound, and sharpness:
  `NumericalAnalysis.bilinear_sigmaWeight_sub`,
  `NumericalAnalysis.bilinear_sigmaWeight_diffQuot`,
  `NumericalAnalysis.half_sub_div_le_bilinear_sigmaWeight_diffQuot`,
  `NumericalAnalysis.bilinear_sigmaWeight_diffQuot_lt_of_lt_half`,
  `NumericalAnalysis.exists_bilinear_sigmaWeight_diffQuot_lt_of_lt_half`.
- Two-level localized memory energy identity, unconditional stability, and sharpness:
  `NumericalAnalysis.twoLevel_step_energy_eq`, `NumericalAnalysis.twoLevel_step_energy_le`,
  `NumericalAnalysis.twoLevel_memory_energy_le`,
  `NumericalAnalysis.exists_sigmaWeight_scalar_blowup_of_lt_half`,
  `NumericalAnalysis.exists_twoLevel_memory_energy_lt_of_lt_half`.
- Decoupled Schur-complement elimination in bilinear and inner-product settings:
  `NumericalAnalysis.schur_aux_next_eq`, `NumericalAnalysis.schur_sigmaWeight_aux_eq`,
  `NumericalAnalysis.schur_reduced_primal_eq`,
  `NumericalAnalysis.schur_aux_next_backwardEuler_eq`,
  `NumericalAnalysis.schur_reduced_primal_backwardEuler_eq`,
  `NumericalAnalysis.inner_schur_aux_next_eq`,
  `NumericalAnalysis.inner_schur_sigmaWeight_aux_eq`,
  `NumericalAnalysis.eq_schur_aux_next_of_forall_inner`.

## References

- A. A. Samarskii, *The Theory of Difference Schemes*, Pure and Applied Mathematics **240**,
  Marcel Dekker, New York, 2001.
- V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer Series in
  Computational Mathematics **25**, Springer-Verlag, Berlin, 2006.

## Tags

two-level scheme, sigma-weighted method, theta-method, energy stability, Schur complement,
exponential memory
-/

public section

open scoped InnerProductSpace

namespace NumericalAnalysis

/-! ### Samarskii $\sigma$-Weighted Two-Level State and Bridge to $\theta$-Method -/

section SigmaWeightMonoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Samarskii's two-level $\sigma$-weighted state `σ • b + (1 - σ) • a` interpolating between the
current state `a` (`σ = 0`, Forward Euler), midpoint (`σ = 1 / 2`, Crank–Nicolson), and next state
`b` (`σ = 1`, Backward Euler). -/
@[expose] noncomputable def sigmaWeight (σ : ℝ) (a b : E) : E :=
  σ • b + (1 - σ) • a

/-- Definitional unfolding of `sigmaWeight`. -/
lemma sigmaWeight_def (σ : ℝ) (a b : E) : sigmaWeight σ a b = σ • b + (1 - σ) • a := rfl

/-- Forward-Euler (`σ = 0`) specialization `sigmaWeight 0 a b = a`. -/
@[simp, grind =] lemma sigmaWeight_zero (a b : E) : sigmaWeight 0 a b = a := by
  rw [sigmaWeight_def, zero_smul, sub_zero, one_smul, zero_add]

/-- Backward-Euler (`σ = 1`) specialization `sigmaWeight 1 a b = b`. -/
@[simp, grind =] lemma sigmaWeight_one (a b : E) : sigmaWeight 1 a b = b := by
  rw [sigmaWeight_def, one_smul, sub_self, zero_smul, add_zero]

/-- Crank–Nicolson (`σ = 1 / 2`) specialization `sigmaWeight (1 / 2) a b = (1 / 2) • (a + b)`. -/
lemma sigmaWeight_half (a b : E) : sigmaWeight (1 / 2) a b = (1 / 2 : ℝ) • (a + b) := by
  rw [sigmaWeight_def, smul_add, add_comm]
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  rw [h]

/-- Idempotence of `sigmaWeight` on equal arguments: `sigmaWeight σ a a = a`. -/
@[simp, grind =] lemma sigmaWeight_self (σ : ℝ) (a : E) : sigmaWeight σ a a = a := by
  rw [sigmaWeight_def, ← add_smul]
  have h : σ + (1 - σ) = 1 := by ring
  rw [h, one_smul]

/-- Additivity of `sigmaWeight` in the pair `(a, b)`. -/
lemma sigmaWeight_add (σ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    sigmaWeight σ (a₁ + a₂) (b₁ + b₂) = sigmaWeight σ a₁ b₁ + sigmaWeight σ a₂ b₂ := by
  simp only [sigmaWeight_def, smul_add]; abel

/-- Scalar homogeneity of `sigmaWeight` in `(a, b)`. -/
lemma sigmaWeight_smul (σ c : ℝ) (a b : E) :
    sigmaWeight σ (c • a) (c • b) = c • sigmaWeight σ a b := by
  simp only [sigmaWeight_def, smul_add, smul_comm _ c]

/-- Any `ℝ`-linear map (including `LinearMap` and `ContinuousLinearMap`) commutes with
`sigmaWeight`. -/
lemma map_sigmaWeight {E' F : Type*} [AddCommMonoid E'] [Module ℝ E']
    [FunLike F E E'] [LinearMapClass F ℝ E E'] (f : F) (σ : ℝ) (a b : E) :
    f (sigmaWeight σ a b) = sigmaWeight σ (f a) (f b) := by
  simp only [sigmaWeight_def, map_add, map_smul]

end SigmaWeightMonoid

section SigmaWeightGroup
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Subtraction linearity of `sigmaWeight` in `(a, b)`. -/
lemma sigmaWeight_sub (σ : ℝ) (a₁ a₂ b₁ b₂ : E) :
    sigmaWeight σ (a₁ - a₂) (b₁ - b₂) = sigmaWeight σ a₁ b₁ - sigmaWeight σ a₂ b₂ := by
  simp only [sigmaWeight_def, smul_sub]; abel

/-- Decomposition of `sigmaWeight σ a b` into the centered average `(1 / 2) • (a + b)` plus the
numerical dissipation shift `(σ - 1 / 2) • (b - a)`. -/
theorem sigmaWeight_eq_sub_add_midpoint (σ : ℝ) (a b : E) :
    sigmaWeight σ a b = (σ - 1 / 2) • (b - a) + (1 / 2 : ℝ) • (a + b) := by
  have h1 : σ = (σ - 1 / 2) + 1 / 2 := by ring
  have h2 : 1 - σ = -(σ - 1 / 2) + 1 / 2 := by ring
  rw [sigmaWeight_def, smul_sub, smul_add]; nth_rw 1 [h1]
  rw [h2, add_smul, add_smul, neg_smul]; abel

/-- Recovery of the next-level state `b` from the $\sigma$-weighted state `sigmaWeight σ a b` and
previous state `a` when `σ ≠ 0`. -/
theorem eq_of_sigmaWeight {σ : ℝ} (hσ : σ ≠ 0) (a b : E) :
    b = (1 / σ) • (sigmaWeight σ a b - (1 - σ) • a) := by
  rw [sigmaWeight_def, add_sub_cancel_right, smul_smul, one_div_mul_cancel hσ, one_smul]

/-- Exact bridge between Samarskii's `sigmaWeight` and `thetaWeight`:
`sigmaWeight σ a b = thetaWeight (2 * σ - 1) a b`. -/
theorem sigmaWeight_eq_thetaWeight (σ : ℝ) (a b : E) :
    sigmaWeight σ a b = thetaWeight (2 * σ - 1) a b := by
  have h1 : (1 + (2 * σ - 1)) / 2 = σ := by ring
  have h2 : (1 - (2 * σ - 1)) / 2 = 1 - σ := by ring
  rw [sigmaWeight_def, thetaWeight_def, h1, h2]

/-- Inverse bridge expressing `thetaWeight θ a b` as `sigmaWeight ((1 + θ) / 2) a b`. -/
theorem thetaWeight_eq_sigmaWeight (θ : ℝ) (a b : E) :
    thetaWeight θ a b = sigmaWeight ((1 + θ) / 2) a b := by
  have h : 1 - (1 + θ) / 2 = (1 - θ) / 2 := by ring
  rw [thetaWeight_def, sigmaWeight_def, h]

end SigmaWeightGroup

section SigmaWeightNormed
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex norm triangle inequality for `sigmaWeight` when `σ ∈ [0, 1]`. -/
theorem norm_sigmaWeight_le {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (a b : E) :
    ‖sigmaWeight σ a b‖ ≤ σ * ‖b‖ + (1 - σ) * ‖a‖ := by
  have hθ : 2 * σ - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have h := norm_thetaWeight_le hθ a b
  have h1 : (1 + (2 * σ - 1)) / 2 = σ := by ring
  have h2 : (1 - (2 * σ - 1)) / 2 = 1 - σ := by ring
  rw [sigmaWeight_eq_thetaWeight]
  rwa [h1, h2] at h

end SigmaWeightNormed

/-! ### Bilinear $\sigma$-Weighted Difference Identities and Stability -/

section BilinearSigmaWeight
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact unscaled symmetric-bilinear identity for `sigmaWeight`:
`B (sigmaWeight σ a b) (b - a) = (σ - 1 / 2) * B (b - a) (b - a) + (1 / 2) * (B b b - B a a)`. -/
theorem bilinear_sigmaWeight_sub {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) (σ : ℝ) (a b : V) :
    B (sigmaWeight σ a b) (b - a) =
      (σ - 1 / 2) * B (b - a) (b - a) + (1 / 2) * (B b b - B a a) := by
  rw [sigmaWeight_def]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hB_symm b a]; ring

/-- Exact symmetric-bilinear difference-quotient identity for `sigmaWeight` and nonzero step size
`τ ≠ 0`. -/
theorem bilinear_sigmaWeight_diffQuot {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0) (a b : V) :
    B (sigmaWeight σ a b) ((1 / τ) • (b - a)) =
      (σ - 1 / 2) * τ * B ((1 / τ) • (b - a)) ((1 / τ) • (b - a)) +
        (1 / (2 * τ)) * (B b b - B a a) := by
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [bilinear_sigmaWeight_sub hB_symm σ a b]; field_simp [hτ]

/-- Numerical dissipation lower bound for `1 / 2 ≤ σ` and `0 < τ` under a symmetric positive
semidefinite bilinear form `B`. -/
theorem half_sub_div_le_bilinear_sigmaWeight_diffQuot {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) (hB_nonneg : ∀ x, 0 ≤ B x x)
    {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ) (a b : V) :
    (1 / (2 * τ)) * (B b b - B a a) ≤ B (sigmaWeight σ a b) ((1 / τ) • (b - a)) := by
  rw [bilinear_sigmaWeight_diffQuot hB_symm σ hτ.ne' a b]
  linarith [mul_nonneg (mul_nonneg (by linarith : 0 ≤ σ - 1 / 2) hτ.le)
    (hB_nonneg ((1 / τ) • (b - a)))]

/-- Sharpness of `1 / 2 ≤ σ` on any symmetric bilinear form `B`: whenever `σ < 1 / 2`, `0 < τ`, and
`0 < B (b - a) (b - a)`, the $\sigma$-weighted difference pairing falls strictly below
`(1 / (2 * τ)) * (B b b - B a a)`. -/
theorem bilinear_sigmaWeight_diffQuot_lt_of_lt_half {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ}
    (hB_symm : ∀ x y, B x y = B y x) {σ τ : ℝ} (hσ : σ < 1 / 2) (hτ : 0 < τ)
    {a b : V} (hab : 0 < B (b - a) (b - a)) :
    B (sigmaWeight σ a b) ((1 / τ) • (b - a)) < (1 / (2 * τ)) * (B b b - B a a) := by
  rw [bilinear_sigmaWeight_diffQuot hB_symm σ hτ.ne' a b]
  have hq : 0 < B ((1 / τ) • (b - a)) ((1 / τ) • (b - a)) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]; positivity
  linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith : σ - 1 / 2 < 0) hτ) hq]

/-- Explicit sharpness witness on `EuclideanSpace ℝ (Fin 2)` showing that for every `σ < 1 / 2` and
`0 < τ`, the unconditional dissipation lower bound fails on a symmetric positive definite bilinear
form even between states of equal norm. -/
theorem exists_bilinear_sigmaWeight_diffQuot_lt_of_lt_half {σ τ : ℝ}
    (hσ : σ < 1 / 2) (hτ : 0 < τ) :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (a b : EuclideanSpace ℝ (Fin 2)),
      (∀ x y, B x y = B y x) ∧ (∀ x, 0 ≤ B x x) ∧
      B (sigmaWeight σ a b) ((1 / τ) • (b - a)) < (1 / (2 * τ)) * (B b b - B a a) := by
  let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, y⟫_ℝ) (fun x₁ x₂ y ↦ inner_add_left x₁ x₂ y)
      (fun c x y ↦ real_inner_smul_left x y c) (fun x y₁ y₂ ↦ inner_add_right x y₁ y₂)
      (fun c x y ↦ real_inner_smul_right x y c)
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hsymm : ∀ x y, B x y = B y x := fun x y ↦ real_inner_comm y x
  have hnn : ∀ x, 0 ≤ B x x := fun x ↦ real_inner_self_nonneg (x := x)
  have hab : 0 < B (b - a) (b - a) := by
    change 0 < ⟪b - a, b - a⟫_ℝ
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]; simp [a, b, Fin.sum_univ_two]
  exact ⟨B, a, b, hsymm, hnn, bilinear_sigmaWeight_diffQuot_lt_of_lt_half hsymm hσ hτ hab⟩

end BilinearSigmaWeight

section TwoLevelMemoryStability
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Exact single-step algebraic energy identity for the two-level $\sigma$-weighted localized
memory scheme, retaining both the modal `Btilde`-dissipation and the temporal `(σ - 1 / 2) * τ`
numerical dissipation terms. -/
theorem twoLevel_step_energy_eq (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lam : ℕ → ℝ) (m : ℕ) (σ : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    {v_curr v_next : V} {vk_curr vk_next : ℕ → V} {rhs : ℝ}
    (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    (hBtilde_symm : ∀ k ∈ Finset.range m, ∀ x y : V, Btilde k x y = Btilde k y x)
    (hprimal : B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m,
        B k (sigmaWeight σ (vk_curr k) (vk_next k)) (sigmaWeight σ v_curr v_next) = rhs)
    (haux : ∀ k ∈ Finset.range m, ∀ z : V,
      Btilde k ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * Btilde k (sigmaWeight σ (vk_curr k) (vk_next k)) z -
        Btilde k (sigmaWeight σ v_curr v_next) z = 0) :
    B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m,
        Btilde k (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
          (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) +
      ∑ k ∈ Finset.range m,
        (σ - 1 / 2) * τ *
          B k ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) +
      (1 / (2 * τ)) * ∑ k ∈ Finset.range m,
        (B k (vk_next k) (vk_next k) - B k (vk_curr k) (vk_curr k)) = rhs := by
  have haux' : ∀ k ∈ Finset.range m, ∀ z : V,
      B k (sigmaWeight σ (vk_curr k) (vk_next k)) z =
        Btilde k (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k)) z :=
    fun k hk z ↦ bilinear_aux_eq_sub_of_ode (hB_eq k hk) (haux k hk z)
  have hid := memory_pointwise_energy_eq B₀ B Btilde m hprimal haux'
  have hdiff : ∀ k ∈ Finset.range m,
      B k (sigmaWeight σ (vk_curr k) (vk_next k)) ((1 / τ) • (vk_next k - vk_curr k)) =
        (σ - 1 / 2) * τ *
          B k ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) +
        (1 / (2 * τ)) * (B k (vk_next k) (vk_next k) - B k (vk_curr k) (vk_curr k)) := by
    intro k hk
    have hBk_symm : ∀ x y : V, B k x y = B k y x := fun x y ↦ by
      rw [hB_eq k hk, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, hBtilde_symm k hk x y]
    exact bilinear_sigmaWeight_diffQuot hBk_symm σ hτ (vk_curr k) (vk_next k)
  rw [Finset.sum_congr rfl hdiff, Finset.sum_add_distrib] at hid
  rw [Finset.mul_sum]; linarith

/-- Single-step unconditional energy-dissipation inequality for the two-level $\sigma$-weighted
localized memory scheme when `1 / 2 ≤ σ` and `0 < τ`. -/
theorem twoLevel_step_energy_le (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (lam : ℕ → ℝ) (m : ℕ) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    {v_curr v_next : V} {vk_curr vk_next : ℕ → V} {rhs G : ℝ}
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    (hBtilde_symm : ∀ k ∈ Finset.range m, ∀ x y : V, Btilde k x y = Btilde k y x)
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      ∑ k ∈ Finset.range m,
        B k (sigmaWeight σ (vk_curr k) (vk_next k)) (sigmaWeight σ v_curr v_next) = rhs)
    (haux : ∀ k ∈ Finset.range m, ∀ z : V,
      Btilde k ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * Btilde k (sigmaWeight σ (vk_curr k) (vk_next k)) z -
        Btilde k (sigmaWeight σ v_curr v_next) z = 0)
    (hYoung : rhs ≤
      (1 / 2) * B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) + (1 / 2) * G) :
    τ * B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next) +
      (∑ k ∈ Finset.range m, B k (vk_next k) (vk_next k) -
        ∑ k ∈ Finset.range m, B k (vk_curr k) (vk_curr k)) ≤ τ * G := by
  have hid := twoLevel_step_energy_eq B₀ B Btilde lam m σ hτ.ne' hB_eq hBtilde_symm hprimal haux
  have hdiss1 := Finset.sum_nonneg fun k hk ↦
    hBtilde_nonneg k hk (sigmaWeight σ v_curr v_next - (1 / τ) • (vk_next k - vk_curr k))
  have hdiss2 : 0 ≤ ∑ k ∈ Finset.range m,
      (σ - 1 / 2) * τ *
        B k ((1 / τ) • (vk_next k - vk_curr k)) ((1 / τ) • (vk_next k - vk_curr k)) := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    rw [hB_eq k hk, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg (mul_nonneg (by linarith) hτ.le)
      (mul_nonneg (hlam k hk).le (hBtilde_nonneg k hk _))
  rw [Finset.sum_sub_distrib] at hid
  set b0 := B₀ (sigmaWeight σ v_curr v_next) (sigmaWeight σ v_curr v_next)
  set dE := ∑ k ∈ Finset.range m, B k (vk_next k) (vk_next k) -
    ∑ k ∈ Finset.range m, B k (vk_curr k) (vk_curr k)
  have hstep : b0 + (1 / (2 * τ)) * dE ≤ (1 / 2) * b0 + (1 / 2) * G := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ 2 * τ)
  have h2τ : (2 * τ) * (1 / (2 * τ)) = 1 := mul_one_div_cancel (by positivity)
  have hL : 2 * τ * (b0 + (1 / (2 * τ)) * dE) = 2 * τ * b0 + dE := by linear_combination dE * h2τ
  have hR : 2 * τ * ((1 / 2) * b0 + (1 / 2) * G) = τ * b0 + τ * G := by ring
  rw [hL, hR] at hmul; linarith

/-- Unconditional multi-step energy stability theorem for the two-level $\sigma$-weighted localized
memory scheme over `N` steps (`1 / 2 ≤ σ`, `0 < τ`) with zero initial auxiliary memory energy. -/
theorem twoLevel_memory_energy_le (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (lam : ℕ → ℝ) (m N : ℕ) {σ τ : ℝ} (hσ : 1 / 2 ≤ σ) (hτ : 0 < τ)
    {v : ℕ → V} {vk : ℕ → ℕ → V} {rhs G : ℕ → ℝ}
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    (hBtilde_symm : ∀ k ∈ Finset.range m, ∀ x y : V, Btilde k x y = Btilde k y x)
    (hBtilde_nonneg : ∀ k ∈ Finset.range m, ∀ x : V, 0 ≤ Btilde k x x)
    (hprimal : ∀ n < N,
      B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        ∑ k ∈ Finset.range m,
          B k (sigmaWeight σ (vk k n) (vk k (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) = rhs n)
    (haux : ∀ k ∈ Finset.range m, ∀ n < N, ∀ z : V,
      Btilde k ((1 / τ) • (vk k (n + 1) - vk k n)) z +
        lam k * Btilde k (sigmaWeight σ (vk k n) (vk k (n + 1))) z -
        Btilde k (sigmaWeight σ (v n) (v (n + 1))) z = 0)
    (hYoung : ∀ n < N, rhs n ≤
      (1 / 2) * B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        (1 / 2) * G n)
    (hvk0 : ∀ k ∈ Finset.range m, B k (vk k 0) (vk k 0) = 0) :
    τ * ∑ n ∈ Finset.range N,
        B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
      ∑ k ∈ Finset.range m, B k (vk k N) (vk k N) ≤ τ * ∑ n ∈ Finset.range N, G n := by
  have hsum : ∑ n ∈ Finset.range N,
      (τ * B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        (∑ k ∈ Finset.range m, B k (vk k (n + 1)) (vk k (n + 1)) -
          ∑ k ∈ Finset.range m, B k (vk k n) (vk k n))) ≤ ∑ n ∈ Finset.range N, τ * G n := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn' : n < N := Finset.mem_range.1 hn
    exact twoLevel_step_energy_le B₀ B Btilde lam m hσ hτ hlam hB_eq hBtilde_symm hBtilde_nonneg
      (hprimal n hn') (fun k hk z ↦ haux k hk n hn' z) (hYoung n hn')
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub (fun n ↦ ∑ k ∈ Finset.range m, B k (vk k n) (vk k n))] at hsum
  linarith [Finset.sum_eq_zero hvk0]

/-- Sharpness of `1 / 2 ≤ σ` for homogeneous scalar relaxation: for every `σ < 1 / 2` and
`0 < lam`, there exist `τ > 0` and a trajectory `w : ℕ → ℝ` solving
`(1 / τ) * (w (n + 1) - w n) + lam * sigmaWeight σ (w n) (w (n + 1)) = 0` with `w 0 = 1`,
`|w n| < |w (n + 1)|` for all `n`, and `(w n) ^ 2 → ∞`. -/
theorem exists_sigmaWeight_scalar_blowup_of_lt_half {σ lam : ℝ}
    (hσ : σ < 1 / 2) (hlam : 0 < lam) :
    ∃ (τ : ℝ) (w : ℕ → ℝ), 0 < τ ∧ w 0 = 1 ∧
      (∀ n, (1 / τ) * (w (n + 1) - w n) + lam * sigmaWeight σ (w n) (w (n + 1)) = 0) ∧
      (∀ n, |w n| < |w (n + 1)|) ∧
      Filter.Tendsto (fun n ↦ (w n) ^ 2) Filter.atTop Filter.atTop := by
  let τ : ℝ := if 0 ≤ σ then 3 / ((1 - 2 * σ) * lam)
    else max (3 / ((1 - 2 * σ) * lam)) (2 / ((-σ) * lam))
  have h12 : 0 < 1 - 2 * σ := by linarith
  have hτ : 0 < τ := by
    dsimp only [τ]
    split_ifs
    · positivity
    · exact lt_max_of_lt_left (by positivity)
  have hlt : 2 < (1 - 2 * σ) * lam * τ := by
    have hge : 3 / ((1 - 2 * σ) * lam) ≤ τ := by
      dsimp only [τ]; split_ifs <;> [exact le_rfl; exact le_max_left _ _]
    have hpos : 0 < (1 - 2 * σ) * lam := by positivity
    have h3 : 3 ≤ (1 - 2 * σ) * lam * τ := by
      calc (3 : ℝ) = (1 - 2 * σ) * lam * (3 / ((1 - 2 * σ) * lam)) :=
            (mul_div_cancel₀ 3 hpos.ne').symm
        _ ≤ (1 - 2 * σ) * lam * τ := mul_le_mul_of_nonneg_left hge hpos.le
    linarith
  have hden : 1 + σ * lam * τ ≠ 0 := by
    dsimp only [τ]
    split_ifs with h
    · exact (by positivity : 0 < 1 + σ * lam * (3 / ((1 - 2 * σ) * lam))).ne'
    · have hσneg : 0 < -σ := by linarith
      have hpos : 0 < (-σ) * lam := by positivity
      have hge2 : 2 / ((-σ) * lam) ≤
          max (3 / ((1 - 2 * σ) * lam)) (2 / ((-σ) * lam)) := le_max_right _ _
      have h2 : 2 ≤ (-σ) * lam * max (3 / ((1 - 2 * σ) * lam)) (2 / ((-σ) * lam)) := by
        calc (2 : ℝ) = (-σ) * lam * (2 / ((-σ) * lam)) := (mul_div_cancel₀ 2 hpos.ne').symm
          _ ≤ (-σ) * lam * max (3 / ((1 - 2 * σ) * lam)) (2 / ((-σ) * lam)) :=
              mul_le_mul_of_nonneg_left hge2 hpos.le
      linarith
  let ρ : ℝ := (1 - (1 - σ) * lam * τ) / (1 + σ * lam * τ)
  have hnum_gt : (1 + σ * lam * τ) ^ 2 < (1 - (1 - σ) * lam * τ) ^ 2 := by
    have hdiff : (1 - (1 - σ) * lam * τ) ^ 2 - (1 + σ * lam * τ) ^ 2 =
        lam * τ * ((1 - 2 * σ) * lam * τ - 2) := by ring
    have hpos : 0 < lam * τ * ((1 - 2 * σ) * lam * τ - 2) :=
      mul_pos (mul_pos hlam hτ) (by linarith)
    linarith
  have hρ_sq : 1 < ρ ^ 2 := by
    dsimp only [ρ]; rw [div_pow, one_lt_div (sq_pos_of_ne_zero hden)]; exact hnum_gt
  have hρ_abs : 1 < |ρ| := by
    have hsq : (1 : ℝ) ^ 2 < |ρ| ^ 2 := by rwa [one_pow, sq_abs]
    exact lt_of_pow_lt_pow_left₀ 2 (abs_nonneg ρ) hsq
  have hρ_ne : ρ ≠ 0 := fun h ↦ by rw [h, abs_zero] at hρ_abs; linarith
  refine ⟨τ, fun n ↦ ρ ^ n, hτ, rfl, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only
    rw [sigmaWeight_def, smul_eq_mul, smul_eq_mul, pow_succ]
    have hρ_eq : (1 + σ * lam * τ) * ρ = 1 - (1 - σ) * lam * τ := by
      dsimp only [ρ]; field_simp [hden]
    have hstep : (1 / τ) * (ρ ^ n * ρ - ρ ^ n) + lam * (σ * (ρ ^ n * ρ) + (1 - σ) * ρ ^ n) =
        ρ ^ n * ((1 / τ) * ((1 + σ * lam * τ) * ρ - (1 - (1 - σ) * lam * τ))) := by
      field_simp [hτ.ne']; ring
    rw [hstep, hρ_eq, sub_self, mul_zero, mul_zero]
  · dsimp only
    rw [pow_succ, abs_mul]
    have hpos : 0 < |ρ ^ n| := abs_pos.2 (pow_ne_zero n hρ_ne)
    nlinarith
  · exact (tendsto_pow_atTop_atTop_of_one_lt hρ_sq).congr fun n ↦ by
      rw [← pow_mul, mul_comm 2 n, pow_mul]

/-- Sharpness of `1 / 2 ≤ σ` in `twoLevel_memory_energy_le`: even with `m = 1`, `N = 1`,
`B₀ = B₁ = LinearMap.mul ℝ ℝ` on `ℝ`, and zero initial internal state `vk 0 0 = 0`, for every
`σ < 1 / 2` and `0 < lam` there exist `τ > 0`, states `v, vk`, `rhs`, and `G ≥ 0` satisfying all
hypotheses of `twoLevel_memory_energy_le` (with `B 0 = lam • Btilde 0`) yet violating the
energy estimate at `N = 1`. -/
theorem exists_twoLevel_memory_energy_lt_of_lt_half {σ lam : ℝ}
    (hσ : σ < 1 / 2) (hlam : 0 < lam) :
    let B₀ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := LinearMap.mul ℝ ℝ
    let B : ℕ → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
    let Btilde : ℕ → ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ := fun _ ↦ (1 / lam) • LinearMap.mul ℝ ℝ
    ∃ (τ : ℝ) (v : ℕ → ℝ) (vk : ℕ → ℕ → ℝ) (rhs G : ℕ → ℝ),
      0 < τ ∧
      (∀ k ∈ Finset.range 1, B k = lam • Btilde k) ∧
      (∀ k ∈ Finset.range 1, ∀ x y : ℝ, Btilde k x y = Btilde k y x) ∧
      (∀ k ∈ Finset.range 1, ∀ x : ℝ, 0 ≤ Btilde k x x) ∧
      (∀ n < 1,
        B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
          ∑ k ∈ Finset.range 1,
            B k (sigmaWeight σ (vk k n) (vk k (n + 1)))
              (sigmaWeight σ (v n) (v (n + 1))) = rhs n) ∧
      (∀ k ∈ Finset.range 1, ∀ n < 1, ∀ z : ℝ,
        Btilde k ((1 / τ) • (vk k (n + 1) - vk k n)) z +
          lam * Btilde k (sigmaWeight σ (vk k n) (vk k (n + 1))) z -
          Btilde k (sigmaWeight σ (v n) (v (n + 1))) z = 0) ∧
      (∀ n < 1, rhs n ≤
        (1 / 2) * B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
          (1 / 2) * G n) ∧
      (∀ k ∈ Finset.range 1, B k (vk k 0) (vk k 0) = 0) ∧
      (∀ n < 1, 0 ≤ G n) ∧
      τ * ∑ n ∈ Finset.range 1,
          B₀ (sigmaWeight σ (v n) (v (n + 1))) (sigmaWeight σ (v n) (v (n + 1))) +
        ∑ k ∈ Finset.range 1, B k (vk k 1) (vk k 1) >
        τ * ∑ n ∈ Finset.range 1, G n := by
  dsimp only
  let denom : ℝ := 2 * (|σ| * lam + σ ^ 2 * (2 * lam + 1) + 1)
  have hdenom : 0 < denom := by positivity
  let τ : ℝ := (1 - 2 * σ) / denom
  have h12 : 0 < 1 - 2 * σ := by linarith
  have hτ : 0 < τ := div_pos h12 hdenom
  let u : ℝ := 1 + σ * lam * τ
  let v : ℕ → ℝ := fun _ ↦ u
  let vk : ℕ → ℕ → ℝ := fun _ n ↦ if n = 0 then 0 else τ
  let g : ℝ := u + σ * τ
  let rhs : ℕ → ℝ := fun _ ↦ u * u + (σ * τ) * u
  let G : ℕ → ℝ := fun _ ↦ g ^ 2
  refine ⟨τ, v, vk, rhs, G, hτ, fun k _ ↦ ?_, fun k _ x y ↦ ?_, fun k _ x ↦ ?_,
    fun n hn ↦ ?_, fun k _ n hn z ↦ ?_, fun n _ ↦ ?_, fun k _ ↦ ?_, fun n _ ↦ sq_nonneg g, ?_⟩
  · rw [smul_smul, mul_one_div_cancel hlam.ne', one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul, mul_comm x y]
  · simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    exact mul_nonneg (one_div_nonneg.2 hlam.le) (mul_self_nonneg x)
  · rcases Nat.lt_one_iff.1 hn with rfl
    simp only [Finset.sum_range_one, LinearMap.mul_apply']
    change sigmaWeight σ u u * sigmaWeight σ u u + sigmaWeight σ 0 τ * sigmaWeight σ u u =
      u * u + σ * τ * u
    rw [sigmaWeight_self, sigmaWeight_def, smul_eq_mul, smul_eq_mul]; ring
  · rcases Nat.lt_one_iff.1 hn with rfl
    simp only [LinearMap.smul_apply, LinearMap.mul_apply', smul_eq_mul]
    change (1 / lam) * ((1 / τ) * (τ - 0) * z) +
        lam * ((1 / lam) * (sigmaWeight σ 0 τ * z)) -
        (1 / lam) * (sigmaWeight σ u u * z) = 0
    rw [sigmaWeight_self, sigmaWeight_def, smul_eq_mul, smul_eq_mul, sub_zero, mul_zero,
      add_zero, one_div_mul_cancel hτ.ne', one_mul]
    have hu : 1 + lam * (σ * τ) - u = 0 := by dsimp only [u]; ring
    linear_combination (1 / lam) * z * hu
  · simp only [LinearMap.mul_apply']
    change u * u + σ * τ * u ≤
      (1 / 2) * (sigmaWeight σ u u * sigmaWeight σ u u) + (1 / 2) * g ^ 2
    rw [sigmaWeight_self]
    have hsq : 0 ≤ (u - g) ^ 2 := sq_nonneg (u - g)
    have hgu : g * u = u * u + σ * τ * u := by dsimp only [g]; ring
    linarith
  · simp only [LinearMap.mul_apply', vk, ↓reduceIte, mul_zero]
  · simp only [Finset.sum_range_one, LinearMap.mul_apply']
    change τ * (sigmaWeight σ u u * sigmaWeight σ u u) + τ * τ > τ * g ^ 2
    rw [sigmaWeight_self]
    have hsmall : σ ^ 2 * (2 * lam + 1) * τ < 1 - 2 * σ := by
      have hle : σ ^ 2 * (2 * lam + 1) ≤ denom / 2 := by
        dsimp only [denom]; linarith [mul_nonneg (abs_nonneg σ) hlam.le]
      have hdiv : σ ^ 2 * (2 * lam + 1) / denom ≤ 1 / 2 :=
        (div_le_iff₀ hdenom).2 (by linarith)
      calc σ ^ 2 * (2 * lam + 1) * τ
          = (1 - 2 * σ) * (σ ^ 2 * (2 * lam + 1) / denom) := by dsimp only [τ]; ring
        _ ≤ (1 - 2 * σ) * (1 / 2) := mul_le_mul_of_nonneg_left hdiv h12.le
        _ < 1 - 2 * σ := by linarith
    have hid : τ * (u * u) + τ * τ - τ * g ^ 2 =
        τ ^ 2 * ((1 - 2 * σ) - σ ^ 2 * (2 * lam + 1) * τ) := by
      dsimp only [u, g]; ring
    have hpos : 0 < τ ^ 2 * ((1 - 2 * σ) - σ ^ 2 * (2 * lam + 1) * τ) :=
      mul_pos (sq_pos_of_ne_zero hτ.ne') (by linarith)
    linarith

end TwoLevelMemoryStability

/-! ### Decoupled Schur Elimination for Two-Level Memory Discretizations -/

section SchurElimination
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private lemma one_add_mul_pos {lam τ : ℝ} (hlam : 0 < lam) (hτ : 0 < τ) :
    0 < 1 + lam * τ := by positivity

private lemma schur_linear_eq {σ τ lamk d_next d_curr d_sig : ℝ} (hτ : τ ≠ 0)
    (h : (1 / τ) * (d_next - d_curr) + lamk * (σ * d_next + (1 - σ) * d_curr) - d_sig = 0) :
    (1 + σ * lamk * τ) * d_next = τ * d_sig + (1 - (1 - σ) * lamk * τ) * d_curr := by
  have hτ' : τ * (1 / τ) = 1 := mul_one_div_cancel hτ
  linear_combination τ * h - (d_next - d_curr) * hτ'

private lemma schur_scalar_next_eq {σ τ lamk d_next d_curr d_sig : ℝ}
    (hden : 1 + σ * lamk * τ ≠ 0)
    (hlin : (1 + σ * lamk * τ) * d_next = τ * d_sig + (1 - (1 - σ) * lamk * τ) * d_curr) :
    d_next = (τ / (1 + σ * lamk * τ)) * d_sig +
      ((1 - (1 - σ) * lamk * τ) / (1 + σ * lamk * τ)) * d_curr := by
  have hrhs : (τ / (1 + σ * lamk * τ)) * d_sig +
      ((1 - (1 - σ) * lamk * τ) / (1 + σ * lamk * τ)) * d_curr =
      (τ * d_sig + (1 - (1 - σ) * lamk * τ) * d_curr) / (1 + σ * lamk * τ) := by ring
  rw [hrhs, eq_div_iff hden]; linarith

private lemma schur_scalar_sigmaWeight_eq {σ τ lamk d_next d_curr d_sig : ℝ}
    (hden : 1 + σ * lamk * τ ≠ 0)
    (hlin : (1 + σ * lamk * τ) * d_next = τ * d_sig + (1 - (1 - σ) * lamk * τ) * d_curr) :
    σ * d_next + (1 - σ) * d_curr =
      (σ * τ / (1 + σ * lamk * τ)) * d_sig + (1 / (1 + σ * lamk * τ)) * d_curr := by
  have hrhs : (σ * τ / (1 + σ * lamk * τ)) * d_sig + (1 / (1 + σ * lamk * τ)) * d_curr =
      (σ * τ * d_sig + d_curr) / (1 + σ * lamk * τ) := by ring
  rw [hrhs, eq_div_iff hden]; linear_combination σ * hlin

private lemma schur_bilinear_linear_eq {B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {lam : ℕ → ℝ} {k : ℕ}
    {σ τ : ℝ} (hτ : τ ≠ 0) (hB_eq : B k = lam k • Btilde k) {vk_curr vk_next v_sig z : V}
    (haux : Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k (sigmaWeight σ vk_curr vk_next) z - Btilde k v_sig z = 0) :
    (1 + σ * lam k * τ) * B k vk_next z =
      τ * B k v_sig z + (1 - (1 - σ) * lam k * τ) * B k vk_curr z := by
  have hmul : lam k * (Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k (sigmaWeight σ vk_curr vk_next) z - Btilde k v_sig z) = 0 := by
    rw [haux, mul_zero]
  rw [sigmaWeight_def] at hmul
  simp only [hB_eq, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul] at hmul ⊢
  exact schur_linear_eq hτ (by linarith)

/-- Exact bilinear auxiliary update formula expressing `B k vk_next z` in terms of `B k v_sig z`
and `B k vk_curr z` whenever `τ ≠ 0`, `B k = lam k • Btilde k`, and `1 + σ * lam k * τ ≠ 0`. -/
theorem schur_aux_next_eq {B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {lam : ℕ → ℝ} {k : ℕ}
    {σ τ : ℝ} (hτ : τ ≠ 0) (hB_eq : B k = lam k • Btilde k) (hden : 1 + σ * lam k * τ ≠ 0)
    {vk_curr vk_next v_sig z : V}
    (haux : Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k (sigmaWeight σ vk_curr vk_next) z - Btilde k v_sig z = 0) :
    B k vk_next z =
      (τ / (1 + σ * lam k * τ)) * B k v_sig z +
        ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) * B k vk_curr z :=
  schur_scalar_next_eq hden (schur_bilinear_linear_eq hτ hB_eq haux)

/-- Exact $\sigma$-weighted auxiliary state formula for `B k (sigmaWeight σ vk_curr vk_next) z`
at arbitrary `σ : ℝ` (`1 + σ * lam k * τ ≠ 0`), retaining `σ * τ` on `B k v_sig z` and cancelling
`(1 - σ) * lam k * τ` in the history coefficient `1 / (1 + σ * lam k * τ)`. -/
theorem schur_sigmaWeight_aux_eq {B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {lam : ℕ → ℝ} {k : ℕ}
    {σ τ : ℝ} (hτ : τ ≠ 0) (hB_eq : B k = lam k • Btilde k) (hden : 1 + σ * lam k * τ ≠ 0)
    {vk_curr vk_next v_sig z : V}
    (haux : Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k (sigmaWeight σ vk_curr vk_next) z - Btilde k v_sig z = 0) :
    B k (sigmaWeight σ vk_curr vk_next) z =
      (σ * τ / (1 + σ * lam k * τ)) * B k v_sig z +
        (1 / (1 + σ * lam k * τ)) * B k vk_curr z := by
  rw [sigmaWeight_def, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  exact schur_scalar_sigmaWeight_eq hden (schur_bilinear_linear_eq hτ hB_eq haux)

/-- Exact Schur-complement reduced primal equation at a single time step for arbitrary `σ : ℝ`
with `1 + σ * lam k * τ ≠ 0`: eliminates all `m` auxiliary variables `vk_next k` in favor of
`v_sig` and the known previous-step states `vk_curr k`. -/
theorem schur_reduced_primal_eq (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (lam : ℕ → ℝ) (m : ℕ) {σ τ : ℝ} (hτ : τ ≠ 0)
    (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    (hden : ∀ k ∈ Finset.range m, 1 + σ * lam k * τ ≠ 0)
    {v_sig z : V} {vk_curr vk_next : ℕ → V} {ell : V → ℝ}
    (hprimal : B₀ v_sig z +
      ∑ k ∈ Finset.range m, B k (sigmaWeight σ (vk_curr k) (vk_next k)) z = ell z)
    (haux : ∀ k ∈ Finset.range m,
      Btilde k ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * Btilde k (sigmaWeight σ (vk_curr k) (vk_next k)) z - Btilde k v_sig z = 0) :
    B₀ v_sig z + ∑ k ∈ Finset.range m, (σ * τ / (1 + σ * lam k * τ)) * B k v_sig z =
      ell z - ∑ k ∈ Finset.range m, (1 / (1 + σ * lam k * τ)) * B k (vk_curr k) z := by
  have hmode : ∀ k ∈ Finset.range m,
      B k (sigmaWeight σ (vk_curr k) (vk_next k)) z =
        (σ * τ / (1 + σ * lam k * τ)) * B k v_sig z +
          (1 / (1 + σ * lam k * τ)) * B k (vk_curr k) z :=
    fun k hk ↦ schur_sigmaWeight_aux_eq hτ (hB_eq k hk) (hden k hk) (haux k hk)
  rw [Finset.sum_congr rfl hmode, Finset.sum_add_distrib] at hprimal; linarith

/-- Backward-Euler (`σ = 1`) specialization of the auxiliary update formula under `0 < τ` and
`0 < lam k`. -/
theorem schur_aux_next_backwardEuler_eq {B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {lam : ℕ → ℝ} {k : ℕ}
    {τ : ℝ} (hτ : 0 < τ) (hlam : 0 < lam k) (hB_eq : B k = lam k • Btilde k)
    {vk_curr vk_next v_next z : V}
    (haux : Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k vk_next z - Btilde k v_next z = 0) :
    B k vk_next z =
      (τ / (1 + lam k * τ)) * B k v_next z + (1 / (1 + lam k * τ)) * B k vk_curr z := by
  have hden : 1 + (1 : ℝ) * lam k * τ ≠ 0 := by rw [one_mul]; exact (one_add_mul_pos hlam hτ).ne'
  have haux1 : Btilde k ((1 / τ) • (vk_next - vk_curr)) z +
      lam k * Btilde k (sigmaWeight 1 vk_curr vk_next) z - Btilde k v_next z = 0 := by
    rwa [sigmaWeight_one]
  simpa only [one_mul, sub_self, zero_mul, sub_zero] using
    schur_aux_next_eq hτ.ne' hB_eq hden haux1

/-- Backward-Euler (`σ = 1`) specialization of the reduced primal Schur equation under `0 < τ` and
`0 < lam k`. -/
theorem schur_reduced_primal_backwardEuler_eq (B₀ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (B Btilde : ℕ → V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (lam : ℕ → ℝ) (m : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hlam : ∀ k ∈ Finset.range m, 0 < lam k) (hB_eq : ∀ k ∈ Finset.range m, B k = lam k • Btilde k)
    {v_next z : V} {vk_curr vk_next : ℕ → V} {ell : V → ℝ}
    (hprimal : B₀ v_next z + ∑ k ∈ Finset.range m, B k (vk_next k) z = ell z)
    (haux : ∀ k ∈ Finset.range m,
      Btilde k ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * Btilde k (vk_next k) z - Btilde k v_next z = 0) :
    B₀ v_next z + ∑ k ∈ Finset.range m, (τ / (1 + lam k * τ)) * B k v_next z =
      ell z - ∑ k ∈ Finset.range m, (1 / (1 + lam k * τ)) * B k (vk_curr k) z := by
  have hden : ∀ k ∈ Finset.range m, 1 + (1 : ℝ) * lam k * τ ≠ 0 := fun k hk ↦ by
    rw [one_mul]; exact (one_add_mul_pos (hlam k hk) hτ).ne'
  have hprimal1 : B₀ v_next z +
      ∑ k ∈ Finset.range m, B k (sigmaWeight 1 (vk_curr k) (vk_next k)) z = ell z := by
    simpa only [sigmaWeight_one] using hprimal
  have haux1 : ∀ k ∈ Finset.range m,
      Btilde k ((1 / τ) • (vk_next k - vk_curr k)) z +
        lam k * Btilde k (sigmaWeight 1 (vk_curr k) (vk_next k)) z -
        Btilde k v_next z = 0 := fun k hk ↦ by simpa only [sigmaWeight_one] using haux k hk
  simpa only [one_mul] using
    schur_reduced_primal_eq B₀ B Btilde lam m hτ.ne' hB_eq hden hprimal1 haux1

end SchurElimination

section InnerSchurElimination

section SeminormedInner
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma schur_inner_linear_eq {lam : ℕ → ℝ} {k : ℕ} {σ τ : ℝ} (hτ : τ ≠ 0)
    {vk_curr vk_next v_sig z : H}
    (haux : (1 / τ) * ⟪vk_next - vk_curr, z⟫_ℝ +
      lam k * ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ - ⟪v_sig, z⟫_ℝ = 0) :
    (1 + σ * lam k * τ) * ⟪vk_next, z⟫_ℝ =
      τ * ⟪v_sig, z⟫_ℝ + (1 - (1 - σ) * lam k * τ) * ⟪vk_curr, z⟫_ℝ := by
  have haux' := haux
  rw [sigmaWeight_def, inner_sub_left, inner_add_left, real_inner_smul_left,
    real_inner_smul_left] at haux'
  exact schur_linear_eq hτ haux'

/-- Explicit `L²`/inner-product auxiliary update formula solving the variational auxiliary step
`(1 / τ) * ⟪vk_next - vk_curr, z⟫_ℝ + lam k * ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ -`
`⟪v_sig, z⟫_ℝ = 0` for `⟪vk_next, z⟫_ℝ` whenever `τ ≠ 0` and `1 + σ * lam k * τ ≠ 0`. -/
theorem inner_schur_aux_next_eq {lam : ℕ → ℝ} {k : ℕ} {σ τ : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + σ * lam k * τ ≠ 0) {vk_curr vk_next v_sig z : H}
    (haux : (1 / τ) * ⟪vk_next - vk_curr, z⟫_ℝ +
      lam k * ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ - ⟪v_sig, z⟫_ℝ = 0) :
    ⟪vk_next, z⟫_ℝ =
      (τ / (1 + σ * lam k * τ)) * ⟪v_sig, z⟫_ℝ +
        ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) * ⟪vk_curr, z⟫_ℝ :=
  schur_scalar_next_eq hden (schur_inner_linear_eq hτ haux)

/-- Explicit `L²`/inner-product formula for the $\sigma$-weighted auxiliary state
`⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ` whenever `τ ≠ 0` and `1 + σ * lam k * τ ≠ 0`. -/
theorem inner_schur_sigmaWeight_aux_eq {lam : ℕ → ℝ} {k : ℕ} {σ τ : ℝ}
    (hτ : τ ≠ 0) (hden : 1 + σ * lam k * τ ≠ 0) {vk_curr vk_next v_sig z : H}
    (haux : (1 / τ) * ⟪vk_next - vk_curr, z⟫_ℝ +
      lam k * ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ - ⟪v_sig, z⟫_ℝ = 0) :
    ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ =
      (σ * τ / (1 + σ * lam k * τ)) * ⟪v_sig, z⟫_ℝ +
        (1 / (1 + σ * lam k * τ)) * ⟪vk_curr, z⟫_ℝ := by
  rw [sigmaWeight_def, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  exact schur_scalar_sigmaWeight_eq hden (schur_inner_linear_eq hτ haux)

end SeminormedInner

section NormedInner
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong vector-level explicit update formula on any submodule `W : Submodule ℝ H` (such as a
finite element space `V^h`): if `vk_curr, vk_next, v_sig ∈ W` satisfy the variational auxiliary
step against every test vector `z ∈ W`, then `vk_next` is uniquely given by the explicit linear
combination of `v_sig` and `vk_curr`. -/
theorem eq_schur_aux_next_of_forall_inner (W : Submodule ℝ H) {lam : ℕ → ℝ} {k : ℕ}
    {σ τ : ℝ} (hτ : τ ≠ 0) (hden : 1 + σ * lam k * τ ≠ 0) {vk_curr vk_next v_sig : H}
    (hcurr : vk_curr ∈ W) (hnext : vk_next ∈ W) (hsig : v_sig ∈ W)
    (haux : ∀ z ∈ W, (1 / τ) * ⟪vk_next - vk_curr, z⟫_ℝ +
      lam k * ⟪sigmaWeight σ vk_curr vk_next, z⟫_ℝ - ⟪v_sig, z⟫_ℝ = 0) :
    vk_next = (τ / (1 + σ * lam k * τ)) • v_sig +
      ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) • vk_curr := by
  let rhs := (τ / (1 + σ * lam k * τ)) • v_sig +
    ((1 - (1 - σ) * lam k * τ) / (1 + σ * lam k * τ)) • vk_curr
  have hdiff_mem : vk_next - rhs ∈ W :=
    W.sub_mem hnext (W.add_mem (W.smul_mem _ hsig) (W.smul_mem _ hcurr))
  have horth : ⟪vk_next - rhs, vk_next - rhs⟫_ℝ = 0 := by
    have hz := inner_schur_aux_next_eq hτ hden (haux (vk_next - rhs) hdiff_mem)
    rw [inner_sub_left, hz]
    simp only [rhs, inner_add_left, real_inner_smul_left]; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 horth)

end NormedInner
end InnerSchurElimination

end NumericalAnalysis
