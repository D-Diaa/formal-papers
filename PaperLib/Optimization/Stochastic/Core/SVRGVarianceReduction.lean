/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.Katyusha
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Variance-Reduced Finite-Sum Optimization: SVRG Variance Bounds and Linear Convergence

Stochastic Variance Reduced Gradient (SVRG, Johnson–Zhang Option I) for minimizing a finite-sum
objective `F(x) = n⁻¹ ∑_{i < n} f_i(x)` on a real inner product space `H`, where every component
`f_i` is convex and `L`-smooth (`TauCeti.HasLipschitzGrad L (f i) (g i)`) and `F` is `μ`-strongly
convex with global minimizer `xStar`.

All proofs use standard Lean axioms only (zero `sorry`, zero custom axioms).

## Main declarations

* `Optimization.Stochastic.Core.svrgGradEst`, `svrgGradEst_def`, `svrgGradEst_eq_katyushaGradEst`,
  `svrgGradEst_self`, `svrgGradEst_avg_eq`: SVRG variance-reduced gradient estimator, exact
  identification with `TauCeti.katyushaGradEst`, vanishing snapshot difference, and unbiasedness.
* `Optimization.Stochastic.Core.svrg_avg_norm_grad_sub_sq_le`,
  `Optimization.Stochastic.Core.svrg_secondMoment_bounded_by_suboptimality`,
  `Optimization.Stochastic.Core.svrg_variance_bounded_by_suboptimality`: Johnson–Zhang
  component-wise cocoercivity at the optimum, second-moment bound, and suboptimality-controlled
  variance reduction.
* `Optimization.Stochastic.Core.svrgInnerIter`, `svrgEpochUpdate`, `svrgSnapshot`,
  `svrgContractionFactor`, `svrgMeasure`, `svrgOracleCalls`, `svrgEpochsForTol`: Option I
  multi-epoch SVRG dynamics, explicit contraction factor, uniform finite product measure, and
  oracle-complexity parameters.
* `Optimization.Stochastic.Core.svrg_one_step_expected_dist_sq_le`,
  `Optimization.Stochastic.Core.svrg_one_epoch_expected_suboptimality_le`,
  `Optimization.Stochastic.Core.svrg_geometric_epoch_convergence`,
  `Optimization.Stochastic.Core.svrg_linear_rate_three_quarters`,
  `Optimization.Stochastic.Core.svrg_oracle_complexity_bound`: one-step distance recursion,
  one-epoch contraction, `S`-epoch geometric convergence, canonical `3 / 4` tuning, and explicit
  `O((n + L / μ) (1 + log(Δ₀ / ε)))` gradient oracle complexity.
* `Optimization.Stochastic.Core.exists_nontrivial_svrg_witness`,
  `Optimization.Stochastic.Core.svrg_single_step_diverges_of_large_stepsize`,
  `Optimization.Stochastic.Core.svrg_epoch_diverges_of_large_stepsize`: non-degenerate positive
  non-interpolating quadratic witness and large-stepsize divergence sharpness witnesses.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace Optimization.Stochastic.Core

/-! ### Section 1: SVRG gradient estimator and basic API -/

section GradEst

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Variance-reduced SVRG gradient estimator
`v_i(x, xTilde) = g_i(x) - g_i(xTilde) + ∇F(xTilde)` at snapshot `xTilde`, iterate `x`, and
sampled component index `i : Fin n`. -/
def svrgGradEst {n : ℕ} (g : Fin n → H → H) (xTilde x : H) (i : Fin n) : H :=
  g i x - g i xTilde + TauCeti.finiteSumGrad g xTilde

/-- Defining formula for `svrgGradEst`. -/
theorem svrgGradEst_def {n : ℕ} (g : Fin n → H → H) (xTilde x : H) (i : Fin n) :
    svrgGradEst g xTilde x i = g i x - g i xTilde + TauCeti.finiteSumGrad g xTilde := by rfl

/-- Exact equality between `svrgGradEst` and `TauCeti.katyushaGradEst`. -/
theorem svrgGradEst_eq_katyushaGradEst {n : ℕ} (g : Fin n → H → H) (xTilde x : H) (i : Fin n) :
    svrgGradEst g xTilde x i = TauCeti.katyushaGradEst g xTilde x i := by
  rw [svrgGradEst_def, TauCeti.katyushaGradEst_def]
  abel

/-- At `x = xTilde`, every component estimator collapses to the exact full gradient `∇F(x)`. -/
@[simp, grind =]
theorem svrgGradEst_self {n : ℕ} (g : Fin n → H → H) (x : H) (i : Fin n) :
    svrgGradEst g x x i = TauCeti.finiteSumGrad g x := by
  rw [svrgGradEst_def, sub_self, zero_add]

/-- **Unbiasedness of `svrgGradEst`:** for `0 < n`, the uniform average over `i : Fin n` equals
the full finite-sum gradient `TauCeti.finiteSumGrad g x`. -/
theorem svrgGradEst_avg_eq {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (xTilde x : H) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, svrgGradEst g xTilde x i = TauCeti.finiteSumGrad g x := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  simp only [svrgGradEst_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [smul_add, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hnR, one_smul]
  simp only [TauCeti.finiteSumGrad_def]
  abel

end GradEst

/-! ### Section 2: Johnson–Zhang cocoercivity, second-moment, and variance bounds -/

section VarianceBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma sum_norm_sub_avg_sq_le {n : ℕ} (hn : 0 < n) (v : Fin n → H) :
    ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 ≤ ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  set μ : H := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
  have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • μ := by
    dsimp only [μ]
    rw [smul_smul, mul_inv_cancel₀ hnR, one_smul]
  have hexp : ∑ i : Fin n, ‖v i - μ‖ ^ 2 = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖μ‖ ^ 2 := by
    have hpt : ∀ i : Fin n, ‖v i - μ‖ ^ 2 = ‖v i‖ ^ 2 - 2 * ⟪v i, μ⟫ + ‖μ‖ ^ 2 := fun i ↦
      norm_sub_sq_real (v i) μ
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  linarith [mul_nonneg (Nat.cast_nonneg n) (sq_nonneg ‖μ‖)]

private lemma norm_sub_sq_le_two_mul_add_two_mul (a b : H) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 := norm_sub_sq_real a b
  have h2 := norm_add_sq_real a b
  linarith [sq_nonneg ‖a + b‖]

/-- **Component-wise cocoercivity at a global minimizer:** when every component `f i` is convex
and `L`-smooth (`HasLipschitzGrad L (f i) (g i)`) and `xStar` minimizes `F = finiteSumObj f`,
`n⁻¹ ∑ i, ‖g i x - g i xStar‖ ^ 2 ≤ 2 * L * (F x - F xStar)`. -/
theorem svrg_avg_norm_grad_sub_sq_le {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (x : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 ≤
      2 * L * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hcomp : ∀ i : Fin n,
      ‖g i x - g i xStar‖ ^ 2 ≤ 2 * L * (f i x - f i xStar - ⟪g i xStar, x - xStar⟫) := by
    intro i
    let φ : H → ℝ := fun u ↦ f i u - f i xStar - ⟪g i xStar, u - xStar⟫
    let dφ : H → H := fun u ↦ g i u - g i xStar
    have hφ_smooth : TauCeti.HasLipschitzGrad L φ dφ := by
      refine ⟨(hsmooth i).nonneg, fun u ↦ ?_, fun u w ↦ by
        dsimp only [dφ]
        rw [sub_sub_sub_cancel_right]
        exact (hsmooth i).lipschitz u w⟩
      have hlin : HasFDerivAt (fun z : H ↦ ⟪g i xStar, z - xStar⟫) (innerSL ℝ (g i xStar)) u := by
        simpa [Function.comp_def] using
          (innerSL ℝ (g i xStar)).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const xStar)
      refine ((((hsmooth i).hasFDerivAt u).sub_const (f i xStar)).sub hlin).congr_fderiv ?_
      ext w
      simp [dφ]
    have hφ_min : IsMinOn φ univ xStar := fun u _ ↦ by
      change φ xStar ≤ φ u
      have htan := (hconv i).add_inner_le_of_hasFDerivAt ((hsmooth i).hasFDerivAt xStar) u
      dsimp only [φ]
      rw [sub_self, sub_self, inner_zero_right, sub_zero]
      linarith
    simpa [φ, dφ] using hφ_smooth.norm_grad_sq_le_two_mul_sub_of_isMin hφ_min x
  have hgrad0 : TauCeti.finiteSumGrad g xStar = 0 :=
    (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).grad_eq_zero_of_isMin hxStar
  have hsum : ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 ≤
      2 * L * ∑ i : Fin n, (f i x - f i xStar - ⟪g i xStar, x - xStar⟫) :=
    (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq (Finset.mul_sum ..).symm
  refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← sum_inner]
  have hinner0 : (n : ℝ)⁻¹ * ⟪∑ i : Fin n, g i xStar, x - xStar⟫ = 0 := by
    rw [← real_inner_smul_left, ← TauCeti.finiteSumGrad_def, hgrad0, inner_zero_left]
  rw [TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def]
  have hrhs : (n : ℝ)⁻¹ * (2 * L * (∑ i : Fin n, f i x - ∑ i : Fin n, f i xStar -
      ⟪∑ i : Fin n, g i xStar, x - xStar⟫)) =
      2 * L * ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x - (n : ℝ)⁻¹ * ∑ i : Fin n, f i xStar) -
        2 * L * ((n : ℝ)⁻¹ * ⟪∑ i : Fin n, g i xStar, x - xStar⟫) := by ring
  rw [hrhs, hinner0, mul_zero, sub_zero]

/-- **SVRG second-moment bound (Johnson–Zhang):** under component convexity and `L`-smoothness
at a global minimizer `xStar` of `F = finiteSumObj f`,
`n⁻¹ ∑ i, ‖svrgGradEst g xTilde x i‖ ^ 2 ≤ 4 * L * ((F x - F xStar) + (F xTilde - F xStar))`. -/
theorem svrg_secondMoment_bounded_by_suboptimality {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (xTilde x : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2 ≤
      4 * L * ((TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        (TauCeti.finiteSumObj f xTilde - TauCeti.finiteSumObj f xStar)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hgrad0 : TauCeti.finiteSumGrad g xStar = 0 :=
    (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).grad_eq_zero_of_isMin hxStar
  have hpt : ∀ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2 ≤
      2 * ‖g i x - g i xStar‖ ^ 2 +
        2 * ‖g i xTilde - g i xStar - TauCeti.finiteSumGrad g xTilde‖ ^ 2 := fun i ↦ by
    have hdecomp : svrgGradEst g xTilde x i =
        (g i x - g i xStar) - (g i xTilde - g i xStar - TauCeti.finiteSumGrad g xTilde) := by
      rw [svrgGradEst_def]; abel
    rw [hdecomp]
    exact norm_sub_sq_le_two_mul_add_two_mul _ _
  have hvar_tilde : ∑ i : Fin n, ‖g i xTilde - g i xStar - TauCeti.finiteSumGrad g xTilde‖ ^ 2 ≤
      ∑ i : Fin n, ‖g i xTilde - g i xStar‖ ^ 2 := by
    let z : Fin n → H := fun i ↦ g i xTilde - g i xStar
    have hz_avg : (n : ℝ)⁻¹ • ∑ j : Fin n, z j = TauCeti.finiteSumGrad g xTilde := by
      dsimp only [z]
      rw [Finset.sum_sub_distrib, smul_sub, ← TauCeti.finiteSumGrad_def,
        ← TauCeti.finiteSumGrad_def, hgrad0, sub_zero]
    simpa only [z, hz_avg] using sum_norm_sub_avg_sq_le hn z
  have hsum : ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2 ≤
      2 * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 + 2 * ∑ i : Fin n, ‖g i xTilde - g i xStar‖ ^ 2 := by
    calc ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2
        ≤ ∑ i : Fin n, (2 * ‖g i x - g i xStar‖ ^ 2 +
            2 * ‖g i xTilde - g i xStar - TauCeti.finiteSumGrad g xTilde‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hpt i
      _ = 2 * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 +
            2 * ∑ i : Fin n, ‖g i xTilde - g i xStar - TauCeti.finiteSumGrad g xTilde‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 +
            2 * ∑ i : Fin n, ‖g i xTilde - g i xStar‖ ^ 2 := by linarith
  have h1 := svrg_avg_norm_grad_sub_sq_le hn hconv hsmooth hxStar x
  have h2 := svrg_avg_norm_grad_sub_sq_le hn hconv hsmooth hxStar xTilde
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hn_pos.le)
  linarith

/-- **SVRG variance bound controlled by suboptimality (Johnson–Zhang):** under component
convexity and `L`-smoothness at a global minimizer `xStar` of `F = finiteSumObj f`, the centered
gradient-estimator variance satisfies
`n⁻¹ ∑ i, ‖g i x - g i xTilde + ∇F(xTilde) - ∇F(x)‖ ^ 2 ≤
4 * L * ((F x - F xStar) + (F xTilde - F xStar))`. -/
theorem svrg_variance_bounded_by_suboptimality {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (xTilde x : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖g i x - g i xTilde + TauCeti.finiteSumGrad g xTilde - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      4 * L * ((TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        (TauCeti.finiteSumObj f xTilde - TauCeti.finiteSumObj f xStar)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hvar : ∑ i : Fin n,
      ‖g i x - g i xTilde + TauCeti.finiteSumGrad g xTilde - TauCeti.finiteSumGrad g x‖ ^ 2 ≤
      ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2 := by
    have hsum := sum_norm_sub_avg_sq_le hn (fun i ↦ svrgGradEst g xTilde x i)
    rw [svrgGradEst_avg_eq hn g xTilde x] at hsum
    simpa only [svrgGradEst_def] using hsum
  exact (mul_le_mul_of_nonneg_left hvar (inv_nonneg.2 hn_pos.le)).trans
    (svrg_secondMoment_bounded_by_suboptimality hn hconv hsmooth hxStar xTilde x)

end VarianceBounds

/-! ### Section 3: SVRG multi-epoch dynamics, contraction factor, and finite product measure -/

section Dynamics

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Inner-epoch SVRG trajectory `k ↦ x_k` starting from snapshot `xTilde` with step size `η`
and sampled index tape `σ : Fin m → Fin n` (active for `0 ≤ k < m`, stationary thereafter). -/
def svrgInnerIter {n m : ℕ} (g : Fin n → H → H) (η : ℝ) (xTilde : H)
    (σ : Fin m → Fin n) : ℕ → H
  | 0 => xTilde
  | k + 1 =>
    let prev := svrgInnerIter g η xTilde σ k
    if h : k < m then prev - η • svrgGradEst g xTilde prev (σ ⟨k, h⟩) else prev

/-- At `k = 0`, the inner SVRG iterate equals the snapshot `xTilde`. -/
@[simp, grind =]
theorem svrgInnerIter_zero {n m : ℕ} (g : Fin n → H → H) (η : ℝ) (xTilde : H)
    (σ : Fin m → Fin n) : svrgInnerIter g η xTilde σ 0 = xTilde := by rfl

/-- Inner SVRG recurrence at step `k + 1` for `hk : k < m`. -/
@[simp, grind =]
theorem svrgInnerIter_succ_of_lt {n m : ℕ} (g : Fin n → H → H) (η : ℝ) (xTilde : H)
    (σ : Fin m → Fin n) {k : ℕ} (hk : k < m) :
    svrgInnerIter g η xTilde σ (k + 1) =
      svrgInnerIter g η xTilde σ k -
        η • svrgGradEst g xTilde (svrgInnerIter g η xTilde σ k) (σ ⟨k, hk⟩) := by
  simp [svrgInnerIter, hk]

/-- Option I SVRG epoch snapshot update: uniform average `m⁻¹ • ∑ t : Fin m, x_t` of the `m`
inner iterates `x_0, …, x_{m-1}`. -/
def svrgEpochUpdate {n : ℕ} (g : Fin n → H → H) (η : ℝ) (m : ℕ) (xTilde : H)
    (σ : Fin m → Fin n) : H :=
  (m : ℝ)⁻¹ • ∑ t : Fin m, svrgInnerIter g η xTilde σ t

/-- Defining formula for `svrgEpochUpdate`. -/
theorem svrgEpochUpdate_def {n : ℕ} (g : Fin n → H → H) (η : ℝ) (m : ℕ) (xTilde : H)
    (σ : Fin m → Fin n) :
    svrgEpochUpdate g η m xTilde σ = (m : ℝ)⁻¹ • ∑ t : Fin m, svrgInnerIter g η xTilde σ t := by
  rfl

/-- Multi-epoch SVRG outer snapshot `x̃_S(ω)` after `S` epochs of length `m` driven by tape
`ω : Fin S → Fin m → Fin n` from initial point `xInit`. -/
def svrgSnapshot {n : ℕ} (g : Fin n → H → H) (η : ℝ) (m : ℕ) (xInit : H) :
    (S : ℕ) → (Fin S → Fin m → Fin n) → H
  | 0, _ => xInit
  | S + 1, ω =>
    svrgEpochUpdate g η m (svrgSnapshot g η m xInit S (fun s ↦ ω s.castSucc)) (ω (Fin.last S))

/-- At `S = 0`, the SVRG snapshot equals the initial point `xInit`. -/
@[simp, grind =]
theorem svrgSnapshot_zero {n : ℕ} (g : Fin n → H → H) (η : ℝ) (m : ℕ) (xInit : H)
    (ω : Fin 0 → Fin m → Fin n) : svrgSnapshot g η m xInit 0 ω = xInit := by rfl

/-- Outer SVRG snapshot transition from epoch `S` to `S + 1`. -/
@[simp, grind =]
theorem svrgSnapshot_succ {n : ℕ} (g : Fin n → H → H) (η : ℝ) (m : ℕ) (xInit : H)
    (S : ℕ) (ω : Fin (S + 1) → Fin m → Fin n) :
    svrgSnapshot g η m xInit (S + 1) ω =
      svrgEpochUpdate g η m (svrgSnapshot g η m xInit S (fun s ↦ ω s.castSucc))
        (ω (Fin.last S)) := by rfl

end Dynamics

section ParametersAndMeasure

/-- Johnson–Zhang single-epoch contraction factor
`ρ(L, μ, η, m) = (μ * η * (1 - 2 * L * η) * m)⁻¹ + 2 * L * η / (1 - 2 * L * η)`. -/
def svrgContractionFactor (L μ η : ℝ) (m : ℕ) : ℝ :=
  (μ * η * (1 - 2 * L * η) * m)⁻¹ + 2 * L * η / (1 - 2 * L * η)

/-- Defining formula for `svrgContractionFactor`. -/
theorem svrgContractionFactor_def (L μ η : ℝ) (m : ℕ) :
    svrgContractionFactor L μ η m =
      (μ * η * (1 - 2 * L * η) * m)⁻¹ + 2 * L * η / (1 - 2 * L * η) := by rfl

/-- Positivity of `svrgContractionFactor` whenever `0 ≤ L`, `0 < μ`, `0 < η`, `2 * L * η < 1`,
and `0 < m`. -/
theorem svrgContractionFactor_pos {L μ η : ℝ} {m : ℕ} (hL : 0 ≤ L) (hμ : 0 < μ) (hη : 0 < η)
    (hηL : 2 * L * η < 1) (hm : 0 < m) : 0 < svrgContractionFactor L μ η m := by
  rw [svrgContractionFactor_def]
  have h1 : 0 < 1 - 2 * L * η := sub_pos.2 hηL
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have ht1 : 0 < (μ * η * (1 - 2 * L * η) * m)⁻¹ := by positivity
  have ht2 : 0 ≤ 2 * L * η / (1 - 2 * L * η) := by positivity
  linarith

/-- Canonical SVRG parameter tuning: for `η = (10 * L)⁻¹` and `25 * L / μ ≤ m`, the single-epoch
contraction factor satisfies `svrgContractionFactor L μ η m ≤ 3 / 4`. -/
theorem svrgContractionFactor_le_three_quarters {L μ : ℝ} {m : ℕ}
    (hL : 0 < L) (hμ : 0 < μ) (hm : 25 * L / μ ≤ (m : ℝ)) :
    svrgContractionFactor L μ (10 * L)⁻¹ m ≤ 3 / 4 := by
  rw [svrgContractionFactor_def]
  have h2Lη : 2 * L * (10 * L)⁻¹ = 1 / 5 := by field_simp [hL.ne']; norm_num
  rw [h2Lη]
  have hterm2 : (1 / 5 : ℝ) / (1 - 1 / 5) = 1 / 4 := by norm_num
  have hdenom : 2 ≤ μ * (10 * L)⁻¹ * (1 - 1 / 5) * (m : ℝ) := by
    have hcoeff : 0 < μ * (10 * L)⁻¹ * (1 - 1 / 5) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hm hcoeff.le
    have h2 : μ * (10 * L)⁻¹ * (1 - 1 / 5) * (25 * L / μ) = 2 := by
      field_simp [hL.ne', hμ.ne']; norm_num
    linarith
  have hterm1 : (μ * (10 * L)⁻¹ * (1 - 1 / 5) * (m : ℝ))⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ (by norm_num) hdenom
  linarith

/-- Uniform product probability measure on the SVRG index tape space `Fin S → Fin m → Fin n`,
matching `TauCeti.katyushaMeasure S m n`. -/
def svrgMeasure (S m n : ℕ) : Measure (Fin S → Fin m → Fin n) :=
  TauCeti.katyushaMeasure S m n

/-- Defining formula for `svrgMeasure`. -/
theorem svrgMeasure_def (S m n : ℕ) :
    svrgMeasure S m n = TauCeti.katyushaMeasure S m n := by rfl

/-- Point-mass weight of `svrgMeasure S m n` at every tape `ω`. -/
@[simp, grind =]
theorem svrgMeasure_singleton (S m n : ℕ) (ω : Fin S → Fin m → Fin n) :
    svrgMeasure S m n {ω} = ((Fintype.card (Fin S → Fin m → Fin n) : ℝ≥0∞))⁻¹ := by
  rw [svrgMeasure_def]
  exact TauCeti.katyushaMeasure_singleton S m n ω

/-- Whenever `0 < n`, `svrgMeasure S m n` is a probability measure. -/
theorem isProbabilityMeasure_svrgMeasure (S m : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (svrgMeasure S m n) := by
  rw [svrgMeasure_def]
  exact TauCeti.isProbabilityMeasure_katyushaMeasure S m hn

/-- Bochner integral against `svrgMeasure S m n` equals the uniform finite average. -/
theorem integral_svrgMeasure_eq_avg (S m n : ℕ) (φ : (Fin S → Fin m → Fin n) → ℝ) :
    ∫ ω, φ ω ∂svrgMeasure S m n =
      ((Fintype.card (Fin S → Fin m → Fin n) : ℝ))⁻¹ * ∑ ω : Fin S → Fin m → Fin n, φ ω := by
  rw [svrgMeasure_def]
  exact TauCeti.integral_katyushaMeasure_eq_avg S m n φ

/-- Exact component-gradient oracle evaluations `(n + 2 * m) * S` over `S` SVRG epochs of length
`m` (one full gradient of cost `n` plus `m` pairs of component gradients per epoch). -/
def svrgOracleCalls (n m S : ℕ) : ℕ := (n + 2 * m) * S

/-- Defining formula for `svrgOracleCalls`. -/
theorem svrgOracleCalls_def (n m S : ℕ) : svrgOracleCalls n m S = (n + 2 * m) * S := by rfl

/-- Explicit epoch count `⌈log(max 1 (Δ₀ / ε)) / log(4 / 3)⌉₊` sufficient for `3 / 4`-contractive
SVRG to reach expected suboptimality `≤ ε` from initial gap `Δ₀`. -/
def svrgEpochsForTol (Δ₀ ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (max 1 (Δ₀ / ε)) / Real.log (4 / 3))

/-- Defining formula for `svrgEpochsForTol`. -/
theorem svrgEpochsForTol_def (Δ₀ ε : ℝ) :
    svrgEpochsForTol Δ₀ ε = Nat.ceil (Real.log (max 1 (Δ₀ / ε)) / Real.log (4 / 3)) := by rfl

end ParametersAndMeasure

/-! ### Section 4: One-step, one-epoch, geometric multi-epoch convergence, and oracle complexity -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-inner-step expected squared-distance inequality:** for `0 < n` and `0 ≤ η`, taking one
SVRG step from `x` with snapshot `xTilde` satisfies
`n⁻¹ ∑ i, ‖(x - η • v_i) - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - 2 * η * (1 - 2 * L * η) * (F x - F xStar)
+ 4 * L * η ^ 2 * (F xTilde - F xStar)`. -/
theorem svrg_one_step_expected_dist_sq_le {n : ℕ} (hn : 0 < n) {L η : ℝ} (hη : 0 ≤ η)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (xTilde x : H) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(x - η • svrgGradEst g xTilde x i) - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 -
        2 * η * (1 - 2 * L * η) * (TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f xStar) +
        4 * L * η ^ 2 * (TauCeti.finiteSumObj f xTilde - TauCeti.finiteSumObj f xStar) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F := TauCeti.finiteSumObj f
  set G := TauCeti.finiteSumGrad g
  have hexp : ∀ i : Fin n, ‖(x - η • svrgGradEst g xTilde x i) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪svrgGradEst g xTilde x i, x - xStar⟫ +
        η ^ 2 * ‖svrgGradEst g xTilde x i‖ ^ 2 := fun i ↦ by
    have hrew : (x - η • svrgGradEst g xTilde x i) - xStar =
        (x - xStar) - η • svrgGradEst g xTilde x i := by abel
    rw [hrew, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hη, mul_pow]
    ring
  have havg_eq : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(x - η • svrgGradEst g xTilde x i) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * η * ⟪G x, x - xStar⟫ +
        η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2) := by
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmean : (n : ℝ)⁻¹ * ⟪∑ i : Fin n, svrgGradEst g xTilde x i, x - xStar⟫ =
        ⟪G x, x - xStar⟫ := by
      rw [← real_inner_smul_left, svrgGradEst_avg_eq hn g xTilde x]
    have halg : (n : ℝ)⁻¹ * ((n : ℝ) * ‖x - xStar‖ ^ 2 -
        2 * η * ⟪∑ i : Fin n, svrgGradEst g xTilde x i, x - xStar⟫ +
        η ^ 2 * ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2) =
        ‖x - xStar‖ ^ 2 -
          2 * η * ((n : ℝ)⁻¹ * ⟪∑ i : Fin n, svrgGradEst g xTilde x i, x - xStar⟫) +
          η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2) := by
      field_simp [hn_pos.ne']
    rw [halg, hmean]
  have htan : F x - F xStar ≤ ⟪G x, x - xStar⟫ := by
    have h := (TauCeti.convexOn_finiteSumObj hconv).add_inner_le_of_hasFDerivAt
      ((TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth).hasFDerivAt x) xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at h
    linarith
  have hsm := svrg_secondMoment_bounded_by_suboptimality hn hconv hsmooth hxStar xTilde x
  have hterm1 : 2 * η * (F x - F xStar) ≤ 2 * η * ⟪G x, x - xStar⟫ :=
    mul_le_mul_of_nonneg_left htan (by positivity)
  have hterm2 : η ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖svrgGradEst g xTilde x i‖ ^ 2) ≤
      η ^ 2 * (4 * L * ((F x - F xStar) + (F xTilde - F xStar))) :=
    mul_le_mul_of_nonneg_left hsm (sq_nonneg η)
  rw [havg_eq]
  linarith

private lemma svrgInnerIter_update_of_le {n m : ℕ} (g : Fin n → H → H) (η : ℝ) (xTilde : H)
    (σ : Fin m → Fin n) (j : Fin m) (i : Fin n) :
    ∀ k : ℕ, k ≤ j.1 →
      svrgInnerIter g η xTilde (Function.update σ j i) k = svrgInnerIter g η xTilde σ k
  | 0, _ => rfl
  | k + 1, hk => by
    have hk_lt_j : k < j.1 := Nat.lt_of_succ_le hk
    have hk_lt_m : k < m := hk_lt_j.trans j.2
    have hne : (⟨k, hk_lt_m⟩ : Fin m) ≠ j := fun h ↦ hk_lt_j.ne (congrArg Fin.val h)
    rw [svrgInnerIter_succ_of_lt g η xTilde _ hk_lt_m,
      svrgInnerIter_succ_of_lt g η xTilde _ hk_lt_m,
      svrgInnerIter_update_of_le g η xTilde σ j i k hk_lt_j.le,
      Function.update_of_ne hne]

private lemma avg_svrgInnerIter_step_eq {n m : ℕ} (hn : 0 < n) (g : Fin n → H → H) (η : ℝ)
    (xTilde : H) (j : Fin m) (ψ : H → ℝ) :
    ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, ψ (svrgInnerIter g η xTilde σ ((j : ℕ) + 1)) =
      ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        ((n : ℝ)⁻¹ * ∑ i : Fin n,
          ψ (svrgInnerIter g η xTilde σ j.1 -
            η • svrgGradEst g xTilde (svrgInnerIter g η xTilde σ j.1) i)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set inn := fun σ ↦ svrgInnerIter g η xTilde σ
  set st : Fin n → H → H := fun i x ↦ x - η • svrgGradEst g xTilde x i
  have hinv : ∀ p : (Fin m → Fin n) × Fin n,
      (Function.update (Function.update p.1 j p.2) j (p.1 j), Function.update p.1 j p.2 j) = p :=
    fun ⟨σ, i⟩ ↦ Prod.ext (by ext k; by_cases hk : k = j <;> simp [hk]) (by simp)
  let e : (Fin m → Fin n) × Fin n ≃ (Fin m → Fin n) × Fin n :=
    ⟨fun p ↦ (Function.update p.1 j p.2, p.1 j), fun p ↦ (Function.update p.1 j p.2, p.1 j),
      hinv, hinv⟩
  have hsum_eq : ∑ σ : Fin m → Fin n, ∑ i : Fin n, ψ (st i (inn σ j.1)) =
      (n : ℝ) * ∑ σ : Fin m → Fin n, ψ (inn σ ((j : ℕ) + 1)) := calc
    ∑ σ, ∑ i, ψ (st i (inn σ j.1))
      = ∑ p : (Fin m → Fin n) × Fin n, ψ (st p.2 (inn p.1 j.1)) := by
          rw [Fintype.sum_prod_type]
    _ = ∑ p : (Fin m → Fin n) × Fin n, ψ (st ((e p).1 j) (inn (e p).1 j.1)) := by
          refine Finset.sum_congr rfl fun ⟨σ, i⟩ _ ↦ ?_
          have hupd : inn (Function.update σ j i) j.1 = inn σ j.1 :=
            svrgInnerIter_update_of_le g η xTilde σ j i j.1 le_rfl
          change ψ (st i (inn σ j.1)) =
            ψ (st (Function.update σ j i j) (inn (Function.update σ j i) j.1))
          rw [Function.update_self, hupd]
    _ = ∑ p : (Fin m → Fin n) × Fin n, ψ (st (p.1 j) (inn p.1 j.1)) :=
          Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ σ : Fin m → Fin n, ∑ _i : Fin n, ψ (inn σ ((j : ℕ) + 1)) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [show inn σ ((j : ℕ) + 1) = st (σ j) (inn σ j.1) from
            svrgInnerIter_succ_of_lt g η xTilde σ j.2]
    _ = (n : ℝ) * ∑ σ : Fin m → Fin n, ψ (inn σ ((j : ℕ) + 1)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
  change ((n ^ m : ℝ))⁻¹ * ∑ σ, ψ (inn σ ((j : ℕ) + 1)) =
    ((n ^ m : ℝ))⁻¹ * ∑ σ, ((n : ℝ)⁻¹ * ∑ i, ψ (st i (inn σ j.1)))
  rw [← Finset.mul_sum, hsum_eq]
  field_simp [hn_pos.ne']

private lemma svrg_jensen_epochUpdate_le {n m : ℕ} (hm : 0 < m)
    {f : Fin n → H → ℝ} (g : Fin n → H → H) (η : ℝ)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i)) (xTilde xStar : H) (σ : Fin m → Fin n) :
    TauCeti.finiteSumObj f (svrgEpochUpdate g η m xTilde σ) - TauCeti.finiteSumObj f xStar ≤
      (m : ℝ)⁻¹ * ∑ t : Fin m,
        (TauCeti.finiteSumObj f (svrgInnerIter g η xTilde σ t) - TauCeti.finiteSumObj f xStar) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  set F := TauCeti.finiteSumObj f
  have hw_sum : ∑ _t : Fin m, (m : ℝ)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm_pos.ne'
  have hconv_sum := (TauCeti.convexOn_finiteSumObj hconv).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin m ↦ (m : ℝ)⁻¹) (p := fun t : Fin m ↦ svrgInnerIter g η xTilde σ t)
    (fun _ _ ↦ inv_nonneg.2 hm_pos.le) hw_sum (fun _ _ ↦ mem_univ _)
  have hsnap_eq : ∑ t : Fin m, (m : ℝ)⁻¹ • svrgInnerIter g η xTilde σ t =
      svrgEpochUpdate g η m xTilde σ := by
    rw [svrgEpochUpdate_def, Finset.smul_sum]
  rw [hsnap_eq] at hconv_sum
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv_sum
  have hrhs : (m : ℝ)⁻¹ * ∑ t : Fin m, (F (svrgInnerIter g η xTilde σ t) - F xStar) =
      (m : ℝ)⁻¹ * ∑ t : Fin m, F (svrgInnerIter g η xTilde σ t) - F xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  linarith

private lemma integral_svrgMeasure_succ (S m n : ℕ) (hn : 0 < n)
    (φ : (Fin (S + 1) → Fin m → Fin n) → ℝ) :
    ∫ ω, φ ω ∂svrgMeasure (S + 1) m n =
      ∫ ω₀, (((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, φ (Fin.snoc ω₀ σ))
        ∂svrgMeasure S m n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  let e : (Fin S → Fin m → Fin n) × (Fin m → Fin n) ≃ (Fin (S + 1) → Fin m → Fin n) :=
    { toFun := fun p ↦ Fin.snoc p.1 p.2
      invFun := fun ω ↦ (fun s ↦ ω s.castSucc, ω (Fin.last S))
      left_inv := fun ⟨_, _⟩ ↦ by ext s j <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
      right_inv := fun _ ↦ by
        ext s j
        exact Fin.lastCases (by simp [Fin.snoc_last]) (fun _ ↦ by simp [Fin.snoc_castSucc]) s }
  rw [integral_svrgMeasure_eq_avg, integral_svrgMeasure_eq_avg]
  have hsum : ∑ ω : Fin (S + 1) → Fin m → Fin n, φ ω =
      ∑ ω₀ : Fin S → Fin m → Fin n, ∑ σ : Fin m → Fin n, φ (Fin.snoc ω₀ σ) := by
    rw [← Fintype.sum_equiv e (fun p ↦ φ (e p)) φ (fun _ ↦ rfl), Fintype.sum_prod_type]
    rfl
  rw [hsum, ← Finset.mul_sum]
  simp only [Fintype.card_fun, Fintype.card_fin, pow_succ]
  push_cast
  field_simp [hn_pos.ne']

/-- **One-epoch SVRG contraction:** under component convexity and `L`-smoothness, `μ`-strong
convexity of `F = finiteSumObj f`, and step size `0 < η` with `2 * L * η < 1`, the expected
suboptimality after one Option I epoch of length `m > 0` contracts by at most
`svrgContractionFactor L μ η m`. -/
theorem svrg_one_epoch_expected_suboptimality_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hηL : 2 * L * η < 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (xTilde : H) :
    ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
        (TauCeti.finiteSumObj f (svrgEpochUpdate g η m xTilde σ) - TauCeti.finiteSumObj f xStar) ≤
      svrgContractionFactor L μ η m *
        (TauCeti.finiteSumObj f xTilde - TauCeti.finiteSumObj f xStar) := by
  have hnm_pos : (0 : ℝ) < (n ^ m : ℝ) := pow_pos (Nat.cast_pos.2 hn) m
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1_pos : 0 < 1 - 2 * L * η := sub_pos.2 hηL
  set F := TauCeti.finiteSumObj f
  set inn := fun σ ↦ svrgInnerIter g η xTilde σ
  let D : ℕ → ℝ := fun k ↦ ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, ‖inn σ k - xStar‖ ^ 2
  let Δ : ℕ → ℝ := fun k ↦ ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n, (F (inn σ k) - F xStar)
  have havg_const : ∀ c : ℝ, ((n ^ m : ℝ))⁻¹ * ∑ _σ : Fin m → Fin n, c = c := fun c ↦ by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp [hnm_pos.ne']
  have hD0 : D 0 = ‖xTilde - xStar‖ ^ 2 := by
    dsimp only [D, inn]
    simp only [svrgInnerIter_zero]
    exact havg_const _
  have hDm_nn : 0 ≤ D m := mul_nonneg (inv_nonneg.2 hnm_pos.le)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hstep : ∀ j : Fin m,
      2 * η * (1 - 2 * L * η) * Δ j.1 ≤
        (D j.1 - D (j.1 + 1)) + 4 * L * η ^ 2 * (F xTilde - F xStar) := by
    intro j
    have hD_next : D (j.1 + 1) ≤
        D j.1 - 2 * η * (1 - 2 * L * η) * Δ j.1 + 4 * L * η ^ 2 * (F xTilde - F xStar) := by
      dsimp only [D, Δ, inn]
      rw [avg_svrgInnerIter_step_eq hn g η xTilde j (fun z ↦ ‖z - xStar‖ ^ 2)]
      have hsum_le := Finset.sum_le_sum (s := Finset.univ) fun (σ : Fin m → Fin n) _ ↦
        svrg_one_step_expected_dist_sq_le hn hη.le hconv hsmooth hxStar xTilde
          (svrgInnerIter g η xTilde σ j.1)
      have hmul := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.2 hnm_pos.le)
      refine hmul.trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub, ← Finset.mul_sum,
        havg_const]
      dsimp only [F]
      ring
    linarith
  have htele : 2 * η * (1 - 2 * L * η) * ∑ j ∈ Finset.range m, Δ j ≤
      D 0 - D m + (m : ℝ) * (4 * L * η ^ 2 * (F xTilde - F xStar)) := by
    have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hstep j
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.sum_univ_eq_sum_range Δ m,
      Fin.sum_univ_eq_sum_range (fun k ↦ D k - D (k + 1)) m] at hsum
    have hsub : ∑ k ∈ Finset.range m, (D k - D (k + 1)) = D 0 - D m := by
      have h := Finset.sum_range_sub D m
      have hneg : ∑ k ∈ Finset.range m, (D k - D (k + 1)) =
          -∑ k ∈ Finset.range m, (D (k + 1) - D k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    linarith
  have hsc : ‖xTilde - xStar‖ ^ 2 ≤ 2 / μ * (F xTilde - F xStar) := by
    have h := hstrong.half_mul_norm_sub_sq_le_of_isMin hxStar xTilde
    have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / μ)
    have hlhs : 2 / μ * (μ / 2 * ‖xTilde - xStar‖ ^ 2) = ‖xTilde - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith
  have hcomb : 2 * η * (1 - 2 * L * η) * ∑ j ∈ Finset.range m, Δ j ≤
      (2 / μ + (m : ℝ) * (4 * L * η ^ 2)) * (F xTilde - F xStar) := by
    rw [hD0] at htele
    linarith
  have hdenom_pos : 0 < 2 * η * (1 - 2 * L * η) * (m : ℝ) := by positivity
  have havg_Δ : (m : ℝ)⁻¹ * ∑ t : Fin m, Δ t.1 ≤
      svrgContractionFactor L μ η m * (F xTilde - F xStar) := by
    rw [Fin.sum_univ_eq_sum_range Δ m]
    have hmul := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hdenom_pos.le)
    have h1_ne' : 1 - 2 * η * L ≠ 0 := by linarith
    have hlhs : (2 * η * (1 - 2 * L * η) * (m : ℝ))⁻¹ *
        (2 * η * (1 - 2 * L * η) * ∑ j ∈ Finset.range m, Δ j) =
        (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m, Δ j := by
      field_simp [hη.ne', h1_pos.ne', h1_ne', hm_pos.ne']
    have hrhs : (2 * η * (1 - 2 * L * η) * (m : ℝ))⁻¹ *
        ((2 / μ + (m : ℝ) * (4 * L * η ^ 2)) * (F xTilde - F xStar)) =
        svrgContractionFactor L μ η m * (F xTilde - F xStar) := by
      rw [svrgContractionFactor_def]
      field_simp [hμ.ne', hη.ne', h1_pos.ne', h1_ne', hm_pos.ne']
      ring
    linarith
  have hjensen : ((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
      (F (svrgEpochUpdate g η m xTilde σ) - F xStar) ≤ (m : ℝ)⁻¹ * ∑ t : Fin m, Δ t.1 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun σ _ ↦
      svrg_jensen_epochUpdate_le hm g η hconv xTilde xStar σ
    refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hnm_pos.le)).trans_eq ?_
    dsimp only [Δ, inn, F]
    rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
    ring
  exact hjensen.trans havg_Δ

/-- **Multi-epoch SVRG geometric convergence (Johnson–Zhang):** under component convexity and
`L`-smoothness, `μ`-strong convexity of `F = finiteSumObj f`, `0 < n`, `0 < m`, `0 < μ`, `0 < η`,
and `2 * L * η < 1`, the expected suboptimality after `S` epochs decays geometrically:
`∫ ω, (F (svrgSnapshot g η m xInit S ω) - F xStar) ∂(svrgMeasure S m n) ≤
svrgContractionFactor L μ η m ^ S * (F xInit - F xStar)`. -/
theorem svrg_geometric_epoch_convergence {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {L μ η : ℝ} (hμ : 0 < μ) (hη : 0 < η) (hηL : 2 * L * η < 1)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (xInit : H) (S : ℕ) :
    ∫ ω, (TauCeti.finiteSumObj f (svrgSnapshot g η m xInit S ω) -
        TauCeti.finiteSumObj f xStar) ∂(svrgMeasure S m n) ≤
      svrgContractionFactor L μ η m ^ S *
        (TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar) := by
  have hL_nn : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  have hρ_nn : 0 ≤ svrgContractionFactor L μ η m :=
    (svrgContractionFactor_pos hL_nn hμ hη hηL hm).le
  induction S with
  | zero =>
    rw [integral_svrgMeasure_eq_avg]
    simp only [svrgSnapshot_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, pow_zero, one_smul, Nat.cast_one, inv_one, one_mul, le_refl]
  | succ s ih =>
    rw [integral_svrgMeasure_succ s m n hn]
    have hsnoc : ∀ (ω₀ : Fin s → Fin m → Fin n) (σ : Fin m → Fin n),
        svrgSnapshot g η m xInit (s + 1) (Fin.snoc ω₀ σ) =
          svrgEpochUpdate g η m (svrgSnapshot g η m xInit s ω₀) σ := fun _ _ ↦ by
      simp only [svrgSnapshot_succ, Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hsnoc]
    have hstep_int :
        ∫ ω₀, (((n ^ m : ℝ))⁻¹ * ∑ σ : Fin m → Fin n,
            (TauCeti.finiteSumObj f (svrgEpochUpdate g η m (svrgSnapshot g η m xInit s ω₀) σ) -
              TauCeti.finiteSumObj f xStar)) ∂(svrgMeasure s m n) ≤
          svrgContractionFactor L μ η m *
            ∫ ω₀, (TauCeti.finiteSumObj f (svrgSnapshot g η m xInit s ω₀) -
              TauCeti.finiteSumObj f xStar) ∂(svrgMeasure s m n) := by
      rw [integral_svrgMeasure_eq_avg, integral_svrgMeasure_eq_avg]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun ω₀ _ ↦
        svrg_one_epoch_expected_suboptimality_le hn hm hμ hη hηL hconv hsmooth hstrong hxStar
          (svrgSnapshot g η m xInit s ω₀)
      refine (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
      rw [← Finset.mul_sum]
      ring
    exact (hstep_int.trans (mul_le_mul_of_nonneg_left ih hρ_nn)).trans_eq (by rw [pow_succ']; ring)

/-- **Canonical `3 / 4` linear convergence rate:** with `η = (10 * L)⁻¹` and
`m = ⌈25 * L / μ⌉₊`, SVRG contracts expected suboptimality by at most `3 / 4` per epoch. -/
theorem svrg_linear_rate_three_quarters {n : ℕ} (hn : 0 < n)
    {L μ : ℝ} (hL : 0 < L) (hμ : 0 < μ)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar)
    (xInit : H) (S : ℕ) :
    let m := Nat.ceil (25 * L / μ)
    ∫ ω, (TauCeti.finiteSumObj f (svrgSnapshot g (10 * L)⁻¹ m xInit S ω) -
        TauCeti.finiteSumObj f xStar) ∂(svrgMeasure S m n) ≤
      (3 / 4 : ℝ) ^ S * (TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar) := by
  intro m
  have hm_pos : 0 < m := Nat.ceil_pos.2 (by positivity)
  have hη_pos : 0 < (10 * L)⁻¹ := by positivity
  have hηL : 2 * L * (10 * L)⁻¹ < 1 := by
    rw [show 2 * L * (10 * L)⁻¹ = 1 / 5 by field_simp [hL.ne']; norm_num]
    norm_num
  have hρ_nn : 0 ≤ svrgContractionFactor L μ (10 * L)⁻¹ m :=
    (svrgContractionFactor_pos hL.le hμ hη_pos hηL hm_pos).le
  have hρ_le : svrgContractionFactor L μ (10 * L)⁻¹ m ≤ 3 / 4 :=
    svrgContractionFactor_le_three_quarters hL hμ (Nat.le_ceil _)
  have hgap_nn : 0 ≤ TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar :=
    sub_nonneg.2 (hxStar (mem_univ xInit))
  exact (svrg_geometric_epoch_convergence hn hm_pos hμ hη_pos hηL hconv hsmooth hstrong hxStar
    xInit S).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ_nn hρ_le S) hgap_nn)

private lemma quarter_le_log_four_thirds : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := by
  have hexp : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hinv : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by
    rw [show Real.exp (1 / 4 : ℝ) = (Real.exp (-(1 / 4 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv],
      show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hexp
  have hlog := Real.log_le_log (Real.exp_pos _) hinv
  rwa [Real.log_exp] at hlog

private lemma three_quarters_pow_mul_le_of_epochs {Δ₀ ε : ℝ} (hε : 0 < ε) {S : ℕ}
    (hS : svrgEpochsForTol Δ₀ ε ≤ S) : (3 / 4 : ℝ) ^ S * Δ₀ ≤ ε := by
  by_cases hΔ : Δ₀ ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hΔ).trans hε.le
  · push Not at hΔ
    set R : ℝ := max 1 (Δ₀ / ε)
    have hR_ge1 : 1 ≤ R := le_max_left _ _
    have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
    have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hS_real : Real.log R / Real.log (4 / 3) ≤ (S : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hS)
    have hlog_le : Real.log R ≤ Real.log ((4 / 3 : ℝ) ^ S) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog43_pos).1 hS_real
    have hR_le_pow : R ≤ (4 / 3 : ℝ) ^ S :=
      (Real.log_le_log_iff hR_pos (by positivity)).1 hlog_le
    have hpow_inv : (3 / 4 : ℝ) ^ S ≤ R⁻¹ := by
      rw [show (3 / 4 : ℝ) ^ S = ((4 / 3 : ℝ) ^ S)⁻¹ by
        rw [← inv_pow]; congr 1; norm_num]
      exact inv_anti₀ hR_pos hR_le_pow
    have hΔ_le : Δ₀ ≤ R * ε := (div_le_iff₀ hε).1 (le_max_right _ _)
    calc (3 / 4 : ℝ) ^ S * Δ₀
        ≤ R⁻¹ * Δ₀ := mul_le_mul_of_nonneg_right hpow_inv hΔ.le
      _ ≤ R⁻¹ * (R * ε) := mul_le_mul_of_nonneg_left hΔ_le (inv_nonneg.2 hR_pos.le)
      _ = ε := by field_simp [hR_pos.ne']

/-- Explicit gradient oracle complexity arithmetic bound for canonical SVRG tuning
`m = ⌈25 * L / μ⌉₊` and `S = svrgEpochsForTol Δ₀ ε`:
`svrgOracleCalls n m S ≤ 200 * (n + L / μ) * (1 + log(max 1 (Δ₀ / ε)))`. -/
theorem svrgOracleCalls_canonical_le {n : ℕ} (hn : 0 < n) {L μ Δ₀ ε : ℝ}
    (hL : 0 < L) (hμ : 0 < μ) :
    (svrgOracleCalls n (Nat.ceil (25 * L / μ)) (svrgEpochsForTol Δ₀ ε) : ℝ) ≤
      200 * ((n : ℝ) + L / μ) * (1 + Real.log (max 1 (Δ₀ / ε))) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hm_lt : (Nat.ceil (25 * L / μ) : ℝ) < 25 * L / μ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hper_epoch : (n : ℝ) + 2 * (Nat.ceil (25 * L / μ) : ℝ) ≤ 50 * ((n : ℝ) + L / μ) := by
    have hratio : 25 * L / μ = 25 * (L / μ) := by ring
    linarith [div_pos hL hμ]
  have hlogR_nn : 0 ≤ Real.log (max 1 (Δ₀ / ε)) := Real.log_nonneg (le_max_left _ _)
  have hlog43_ge : (1 / 4 : ℝ) ≤ Real.log (4 / 3) := quarter_le_log_four_thirds
  have hdiv_le : Real.log (max 1 (Δ₀ / ε)) / Real.log (4 / 3) ≤
      4 * Real.log (max 1 (Δ₀ / ε)) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hS_lt : (svrgEpochsForTol Δ₀ ε : ℝ) <
      Real.log (max 1 (Δ₀ / ε)) / Real.log (4 / 3) + 1 := by
    rw [svrgEpochsForTol_def]
    exact Nat.ceil_lt_add_one (div_nonneg hlogR_nn (by linarith))
  have hS_le : (svrgEpochsForTol Δ₀ ε : ℝ) ≤ 4 * (1 + Real.log (max 1 (Δ₀ / ε))) := by linarith
  rw [svrgOracleCalls_def]
  push_cast
  have hprod := mul_le_mul hper_epoch hS_le (Nat.cast_nonneg _) (by positivity)
  linarith

/-- **SVRG explicit oracle complexity bound:** with canonical tuning `η = (10 * L)⁻¹`,
`m = ⌈25 * L / μ⌉₊`, and `S = svrgEpochsForTol (F xInit - F xStar) ε` for any `ε > 0`, SVRG
achieves expected suboptimality `≤ ε` using at most
`200 * (n + L / μ) * (1 + log(max 1 ((F xInit - F xStar) / ε)))` component-gradient evaluations. -/
theorem svrg_oracle_complexity_bound {n : ℕ} (hn : 0 < n)
    {L μ ε : ℝ} (hL : 0 < L) (hμ : 0 < μ) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn univ μ (TauCeti.finiteSumObj f))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) univ xStar) (xInit : H) :
    let m := Nat.ceil (25 * L / μ)
    let S := svrgEpochsForTol (TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar) ε
    (∫ ω, (TauCeti.finiteSumObj f (svrgSnapshot g (10 * L)⁻¹ m xInit S ω) -
        TauCeti.finiteSumObj f xStar) ∂(svrgMeasure S m n) ≤ ε) ∧
      ((svrgOracleCalls n m S : ℝ) ≤
        200 * ((n : ℝ) + L / μ) *
          (1 + Real.log (max 1
            ((TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar) / ε)))) := by
  intro m S
  refine ⟨?_, svrgOracleCalls_canonical_le hn hL hμ⟩
  exact (svrg_linear_rate_three_quarters hn hL hμ hconv hsmooth hstrong hxStar xInit S).trans
    (three_quarters_pow_mul_le_of_epochs hε le_rfl)

end Convergence

/-! ### Section 5: Non-degenerate positive and negative sharpness witnesses -/

section Witnesses

private lemma quad_convex_smooth (a c L : ℝ) (ha : 0 ≤ a) (haL : 2 * a ≤ L) :
    ConvexOn ℝ univ (fun x : ℝ ↦ a * (x - c) ^ 2) ∧
      TauCeti.HasLipschitzGrad L (fun x : ℝ ↦ a * (x - c) ^ 2) (fun x : ℝ ↦ 2 * a * (x - c)) := by
  refine ⟨⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩,
    ⟨by linarith, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · simp only [smul_eq_mul]
    have hdiff : s * (a * (x - c) ^ 2) + t * (a * (y - c) ^ 2) - a * (s * x + t * y - c) ^ 2 =
        a * s * t * (x - y) ^ 2 := by
      rw [show s = 1 - t by linarith]
      ring
    linarith [show 0 ≤ a * s * t * (x - y) ^ 2 by positivity]
  · have h0 : HasDerivAt (fun u : ℝ ↦ u - c) 1 x := (hasDerivAt_id x).sub_const c
    have hd : HasDerivAt (fun u : ℝ ↦ a * (u - c) ^ 2) (2 * a * (x - c)) x := by
      convert (h0.mul h0).const_mul a using 1
      · ext u; simp only [Pi.mul_apply]; ring
      · ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp
  · rw [show 2 * a * (x - c) - 2 * a * (y - c) = (2 * a) * (x - y) by ring, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_right haL (abs_nonneg _)

/-- **Non-degenerate positive SVRG witness on `ℝ`:** with `n = 2`, `f 0 x = (x - 1) ^ 2`,
`f 1 x = (x + 1) ^ 2`, `L = μ = 2`, `η = (20 : ℝ)⁻¹`, `m = 25`, `xInit = 1`, and `xStar = 0`, all
SVRG hypotheses hold jointly, component gradients at `xStar` are strictly nonzero
(non-interpolating), initial suboptimality is strictly positive, SVRG achieves exact zero variance
at the optimum (`svrgGradEst g xStar xStar i = 0`), `svrgContractionFactor 2 2 (20 : ℝ)⁻¹ 25 < 1`,
and multi-epoch expected suboptimality decays geometrically at rate `3 / 4`. -/
theorem exists_nontrivial_svrg_witness :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (xInit xStar : ℝ),
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (g i)) ∧
      StrongConvexOn univ 2 (TauCeti.finiteSumObj f) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ xStar ∧
      0 < TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar ∧
      (∀ i : Fin 2, g i xStar ≠ 0) ∧
      (∀ i : Fin 2, svrgGradEst g xStar xStar i = 0) ∧
      svrgContractionFactor 2 2 (20 : ℝ)⁻¹ 25 < 1 ∧
      (∀ S : ℕ,
        ∫ ω, (TauCeti.finiteSumObj f (svrgSnapshot g (20 : ℝ)⁻¹ 25 xInit S ω) -
            TauCeti.finiteSumObj f xStar) ∂(svrgMeasure S 25 2) ≤
          (3 / 4 : ℝ) ^ S * (TauCeti.finiteSumObj f xInit - TauCeti.finiteSumObj f xStar)) := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then (x - 1) ^ 2 else (x - (-1)) ^ 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then 2 * (x - 1) else 2 * (x - (-1))
  have hq0 : ConvexOn ℝ univ (fun x : ℝ ↦ (x - 1) ^ 2) ∧
      TauCeti.HasLipschitzGrad 2 (fun x : ℝ ↦ (x - 1) ^ 2) (fun x : ℝ ↦ 2 * (x - 1)) := by
    simpa using quad_convex_smooth 1 1 2 (by norm_num) (by norm_num)
  have hq1 : ConvexOn ℝ univ (fun x : ℝ ↦ (x - (-1)) ^ 2) ∧
      TauCeti.HasLipschitzGrad 2 (fun x : ℝ ↦ (x - (-1)) ^ 2) (fun x : ℝ ↦ 2 * (x - (-1))) := by
    simpa using quad_convex_smooth 1 (-1) 2 (by norm_num) (by norm_num)
  have hf_val : ∀ x : ℝ, TauCeti.finiteSumObj f x = x ^ 2 + 1 := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]
    norm_num
    ring
  have hg_val : ∀ x : ℝ, TauCeti.finiteSumGrad g x = 2 * x := fun x ↦ by
    simp only [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, g, smul_eq_mul]
    norm_num
    ring
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := fun i ↦ by
    fin_cases i
    · exact hq0.1
    · exact hq1.1
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 2 (f i) (g i) := fun i ↦ by
    fin_cases i
    · exact hq0.2
    · exact hq1.2
  have hstrong : StrongConvexOn univ 2 (TauCeti.finiteSumObj f) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hf_val, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have halg : a * (x ^ 2 + 1) + b * (y ^ 2 + 1) - ((a * x + b * y) ^ 2 + 1) =
        a * b * (x - y) ^ 2 := by
      rw [show a = 1 - b by linarith]
      ring
    linarith
  have hmin : IsMinOn (TauCeti.finiteSumObj f) univ (0 : ℝ) := fun x _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hf_val, hf_val]
    linarith [sq_nonneg x]
  have hgap_pos : 0 < TauCeti.finiteSumObj f 1 - TauCeti.finiteSumObj f 0 := by
    rw [hf_val, hf_val]
    norm_num
  have hnonzero : ∀ i : Fin 2, g i 0 ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [g]
  have hzero_var : ∀ i : Fin 2, svrgGradEst g 0 0 i = 0 := fun i ↦ by
    rw [svrgGradEst_self, hg_val]
    norm_num
  have hrho_eq : svrgContractionFactor 2 2 (20 : ℝ)⁻¹ 25 = 3 / 4 := by
    rw [svrgContractionFactor_def]
    norm_num
  have hrho_lt : svrgContractionFactor 2 2 (20 : ℝ)⁻¹ 25 < 1 := by linarith
  refine ⟨f, g, 1, 0, hconv, hsmooth, hstrong, hmin, hgap_pos, hnonzero, hzero_var, hrho_lt,
    fun S ↦ ?_⟩
  have hconv_S := svrg_geometric_epoch_convergence (n := 2) (m := 25) (by norm_num) (by norm_num)
    (L := 2) (μ := 2) (η := (20 : ℝ)⁻¹) (by norm_num) (by norm_num) (by norm_num)
    hconv hsmooth hstrong hmin 1 S
  rwa [hrho_eq] at hconv_S

/-- **Negative sharpness witness (single-step divergence for oversized step size):** on the
`1`-smooth, `1`-strongly convex quadratic `f 0 x = x ^ 2 / 2` (`n = 1`, `L = μ = 1`, `xStar = 0`),
whenever `2 < η` and `x ≠ 0`, a single SVRG step strictly increases both squared distance to
`xStar` and objective suboptimality. -/
theorem svrg_single_step_diverges_of_large_stepsize {η x : ℝ} (hη : 2 < η) (hx : x ≠ 0) :
    let f : Fin 1 → ℝ → ℝ := fun _ u ↦ 1 / 2 * u ^ 2
    let g : Fin 1 → ℝ → ℝ := fun _ u ↦ u
    let xNext := x - η • svrgGradEst g x x 0
    (∀ i : Fin 1, ConvexOn ℝ univ (f i)) ∧
    (∀ i : Fin 1, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
    StrongConvexOn univ 1 (TauCeti.finiteSumObj f) ∧
    IsMinOn (TauCeti.finiteSumObj f) univ (0 : ℝ) ∧
    ‖x - 0‖ ^ 2 < ‖xNext - 0‖ ^ 2 ∧
    TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f 0 <
      TauCeti.finiteSumObj f xNext - TauCeti.finiteSumObj f 0 := by
  intro f g xNext
  have hq : ConvexOn ℝ univ (fun u : ℝ ↦ 1 / 2 * u ^ 2) ∧
      TauCeti.HasLipschitzGrad 1 (fun u : ℝ ↦ 1 / 2 * u ^ 2) (fun u : ℝ ↦ u) := by
    simpa [sub_zero, one_mul] using quad_convex_smooth (1 / 2) 0 1 (by norm_num) (by norm_num)
  have hf_val : ∀ u : ℝ, TauCeti.finiteSumObj f u = 1 / 2 * u ^ 2 := fun u ↦ by
    simp [TauCeti.finiteSumObj_def, f]
  have hg_val : ∀ u : ℝ, TauCeti.finiteSumGrad g u = u := fun u ↦ by
    simp [TauCeti.finiteSumGrad_def, g]
  have hxNext : xNext = (1 - η) * x := by
    dsimp only [xNext]
    rw [svrgGradEst_self, hg_val, smul_eq_mul]
    ring
  have hstrong : StrongConvexOn univ 1 (TauCeti.finiteSumObj f) := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    simp only [hf_val, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have halg : a * (1 / 2 * u ^ 2) + b * (1 / 2 * v ^ 2) - 1 / 2 * (a * u + b * v) ^ 2 =
        1 / 2 * a * b * (u - v) ^ 2 := by
      rw [show a = 1 - b by linarith]
      ring
    linarith
  have hmin : IsMinOn (TauCeti.finiteSumObj f) univ (0 : ℝ) := fun u _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f u
    rw [hf_val, hf_val]
    nlinarith [sq_nonneg u]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hfac : 1 < (1 - η) ^ 2 := by nlinarith
  refine ⟨fun _ ↦ hq.1, fun _ ↦ hq.2, hstrong, hmin, ?_, ?_⟩
  · rw [hxNext, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    nlinarith
  · rw [hf_val, hf_val, hf_val, hxNext, mul_pow]
    nlinarith

/-- **Negative sharpness witness (averaged-epoch divergence for oversized step size):** on the same
`1`-smooth `1`-strongly convex quadratic `f 0 x = x ^ 2 / 2` with epoch length `m = 2`, whenever
`4 < η` and `x ≠ 0`, the Option I averaged epoch snapshot strictly increases suboptimality. -/
theorem svrg_epoch_diverges_of_large_stepsize {η x : ℝ} (hη : 4 < η) (hx : x ≠ 0) :
    let f : Fin 1 → ℝ → ℝ := fun _ u ↦ 1 / 2 * u ^ 2
    let g : Fin 1 → ℝ → ℝ := fun _ u ↦ u
    let σ : Fin 2 → Fin 1 := fun _ ↦ 0
    TauCeti.finiteSumObj f x - TauCeti.finiteSumObj f 0 <
      TauCeti.finiteSumObj f (svrgEpochUpdate g η 2 x σ) - TauCeti.finiteSumObj f 0 := by
  intro f g σ
  have hf_val : ∀ u : ℝ, TauCeti.finiteSumObj f u = 1 / 2 * u ^ 2 := fun u ↦ by
    simp [TauCeti.finiteSumObj_def, f]
  have hg_val : ∀ u : ℝ, TauCeti.finiteSumGrad g u = u := fun u ↦ by
    simp [TauCeti.finiteSumGrad_def, g]
  have hiter1 : svrgInnerIter g η x σ 1 = (1 - η) * x := by
    rw [svrgInnerIter_succ_of_lt g η x σ (by norm_num : 0 < 2), svrgInnerIter_zero,
      svrgGradEst_self, hg_val, smul_eq_mul]
    ring
  have hupd : svrgEpochUpdate g η 2 x σ = (1 - η / 2) * x := by
    rw [svrgEpochUpdate_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, svrgInnerIter_zero, hiter1, smul_eq_mul]
    norm_num
    ring
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hfac : 1 < (1 - η / 2) ^ 2 := by nlinarith
  rw [hf_val, hf_val, hf_val, hupd, mul_pow]
  nlinarith

end Witnesses

end Optimization.Stochastic.Core

end
