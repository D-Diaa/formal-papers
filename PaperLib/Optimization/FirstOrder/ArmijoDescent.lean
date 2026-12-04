/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic

import PaperLib.Optimization.NonlinearProgramming.MeritFunction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Finite-Budget Armijo Backtracking and Normalized Gradient Descent

Finite-budget geometric Armijo backtracking and normalized steepest gradient descent on real Hilbert
spaces `E` (reusing `Optimization.SatisfiesArmijo` and
`Optimization.descent_lemma_of_gradient_lipschitzOn_segment`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Finite-budget geometric Armijo backtracking**: `PaperLib.Optimization.armijoBacktrackIndex`
   and `PaperLib.Optimization.armijoBacktrack` model `while l < N` starting from `lam₀`, testing
   `f (x + lam • q) - f x < lam * α * g_dot_q`, and shrinking `lam := β * lam` otherwise.
2. **Normalized steepest descent with Armijo backtracking**:
   `PaperLib.Optimization.normalizedArmijoGDStep` and
   `PaperLib.Optimization.normalizedArmijoGDIter` implement normalized gradient descent with
   stopping tolerance `eps` and Armijo budget `N_armijo`, establishing
   `norm_neg_inv_smul_gradient_eq_one`, `inner_gradient_neg_inv_smul_gradient_neg`, finite-budget
   Armijo acceptance under $L$-smoothness, monotone decrease, and telescoping stationarity bounds.
3. **Concrete `EuclideanSpace ℝ (Fin 2)` examples**: non-vacuity and sharpness examples on
   `f x = (1 / 2) * ‖x‖ ^ 2` with `α = 1 / 2`, `β = 5 / 6`, `lam₀ = 1 / 2`, `N_armijo = 30`, plus
   sharpness counterexamples for ascent directions, `N_armijo = 0`, and `N_armijo = 1`.

## Main definitions

* `PaperLib.Optimization.armijoBacktrackIndex`: smallest index `l < N` where the strict Armijo test
  succeeds, or `N` if none exists.
* `PaperLib.Optimization.armijoBacktrack`: geometric backtracking step length
  `β ^ (armijoBacktrackIndex ...) * lam₀`.
* `PaperLib.Optimization.normalizedArmijoGDStep`: single step of normalized steepest gradient
  descent with stopping tolerance `eps` and finite-budget Armijo backtracking.
* `PaperLib.Optimization.normalizedArmijoGDIter`: iterated normalized Armijo gradient descent
  trajectory.

## Main results

* `PaperLib.Optimization.armijoBacktrack_pos`, `PaperLib.Optimization.armijoBacktrack_le_init`,
  `PaperLib.Optimization.armijoBacktrack_ge_pow_budget`,
  `PaperLib.Optimization.armijoBacktrack_lt_of_index_lt`,
  `PaperLib.Optimization.armijoBacktrack_le_of_lt_index`,
  `PaperLib.Optimization.armijoBacktrackIndex_lt_iff`,
  `PaperLib.Optimization.armijoBacktrackIndex_succ_of_not_lt`,
  `PaperLib.Optimization.armijoBacktrack_succ_of_not_lt`: budget bounds, minimality, acceptance, and
  one-step loop recurrence for finite-budget Armijo backtracking.
* `PaperLib.Optimization.satisfiesArmijo_armijoBacktrack_of_hasFDerivAt`,
  `PaperLib.Optimization.satisfiesArmijo_armijoBacktrack_of_differentiableAt`: bridges from
  finite-budget acceptance to `Optimization.SatisfiesArmijo`.
* `PaperLib.Optimization.norm_neg_inv_smul_gradient_eq_one`,
  `PaperLib.Optimization.inner_gradient_neg_inv_smul_gradient`,
  `PaperLib.Optimization.inner_gradient_neg_inv_smul_gradient_neg`,
  `PaperLib.Optimization.norm_normalizedArmijoGDStep_sub_le`,
  `PaperLib.Optimization.normalizedArmijoGDIter_eq_iterate`,
  `PaperLib.Optimization.normalizedArmijoGDIter_eq_of_norm_gradient_le`: normalized descent
  direction identities, step-norm bounds, and stopping absorption.
* `PaperLib.Optimization.armijoBacktrack_accept_of_gradient_lipschitzOn_closedBall`,
  `PaperLib.Optimization.armijoBacktrack_accept_of_gradient_lipschitz`,
  `PaperLib.Optimization.armijoBacktrack_accept_of_pow_budget_lt`,
  `PaperLib.Optimization.normalizedArmijoGDStep_lt_of_gradient_lipschitz`: finite-budget Armijo
  acceptance and quantitative decrease under local and global $L$-smoothness.
* `PaperLib.Optimization.antitone_normalizedArmijoGDIter`,
  `PaperLib.Optimization.sum_normalizedArmijoGDIter_decrease_le`,
  `PaperLib.Optimization.normalizedArmijoGDIter_stationarity_bound`,
  `PaperLib.Optimization.normalizedArmijoGDIter_norm_gradient_le_of_lt_mul`,
  `PaperLib.Optimization.normalizedArmijoGDIter_stationarity_bound_of_bddBelow`: monotone decrease
  and telescoping $O(1/\sqrt{K})$ stationarity bounds.

## References

* L. Armijo, *Minimization of functions having Lipschitz continuous first partial derivatives*,
  Pacific J. Math. **16** (1966), no. 1, 1–3, `doi:10.2140/pjm.1966.16.1`.
* J. Nocedal and S. J. Wright, *Numerical Optimization*, 2nd ed., Springer, 2006, Chapter 3,
  `doi:10.1007/978-0-387-40065-5`.
* Y. E. Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course*, Springer, 2014.

## Tags

Armijo line search, backtracking, normalized gradient descent, Lipschitz gradient,
first-order optimization
-/

public section

open Metric _root_.Optimization Set
open scoped Gradient RealInnerProductSpace

namespace PaperLib.Optimization

section ArmijoBacktracking

/-! ### 1. Finite-budget geometric Armijo backtracking -/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Smallest index `l < N` where `f (x + (β ^ l * lam₀) • q) - f x < (β ^ l * lam₀) * α * g_dot_q`,
or `N` if none exists. Models `while l < N` starting from `lam₀` with `lam := β * lam`. -/
noncomputable def armijoBacktrackIndex (f : E → ℝ) (x q : E)
    (g_dot_q lam₀ α β : ℝ) (N : ℕ) : ℕ := by
  classical
  exact Nat.find
    (p := fun l ↦ l = N ∨ f (x + (β ^ l * lam₀) • q) - f x < (β ^ l * lam₀) * α * g_dot_q)
    ⟨N, Or.inl rfl⟩

private lemma armijoBacktrackIndex_def (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ) (N : ℕ) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N = by classical
      exact Nat.find (p := fun l ↦ l = N ∨ f (x + (β ^ l * lam₀) • q) - f x <
        (β ^ l * lam₀) * α * g_dot_q) ⟨N, Or.inl rfl⟩ := rfl

/-- Step length `β ^ (armijoBacktrackIndex ...) * lam₀` returned by backtracking with budget `N`. -/
noncomputable def armijoBacktrack (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ)
    (N : ℕ) : ℝ :=
  β ^ armijoBacktrackIndex f x q g_dot_q lam₀ α β N * lam₀

/-- Expresses `PaperLib.Optimization.armijoBacktrack` in terms of
`PaperLib.Optimization.armijoBacktrackIndex`. -/
theorem armijoBacktrack_def (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ) (N : ℕ) :
    armijoBacktrack f x q g_dot_q lam₀ α β N =
      β ^ armijoBacktrackIndex f x q g_dot_q lam₀ α β N * lam₀ := by
  unfold armijoBacktrack; rfl

@[simp, grind =] theorem armijoBacktrackIndex_zero (f : E → ℝ) (x q : E)
    (g_dot_q lam₀ α β : ℝ) : armijoBacktrackIndex f x q g_dot_q lam₀ α β 0 = 0 := by
  classical rw [armijoBacktrackIndex_def, Nat.find_eq_zero]; exact Or.inl rfl

@[simp, grind =] theorem armijoBacktrack_zero (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ) :
    armijoBacktrack f x q g_dot_q lam₀ α β 0 = lam₀ := by
  rw [armijoBacktrack_def, armijoBacktrackIndex_zero, pow_zero, one_mul]

/-- The Armijo backtracking index never exceeds `N`. -/
theorem armijoBacktrackIndex_le (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ) (N : ℕ) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N ≤ N := by
  classical rw [armijoBacktrackIndex_def]; exact Nat.find_min' _ (Or.inl rfl)

/-- Finite-budget Armijo backtracking returns a positive step size when `lam₀, β > 0`. -/
theorem armijoBacktrack_pos {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hlam₀ : 0 < lam₀) (hβ : 0 < β) : 0 < armijoBacktrack f x q g_dot_q lam₀ α β N :=
  mul_pos (pow_pos hβ _) hlam₀

/-- Finite-budget Armijo backtracking returns a nonnegative step size when `0 ≤ lam₀, β`. -/
theorem armijoBacktrack_nonneg {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hlam₀ : 0 ≤ lam₀) (hβ : 0 ≤ β) : 0 ≤ armijoBacktrack f x q g_dot_q lam₀ α β N :=
  mul_nonneg (pow_nonneg hβ _) hlam₀

/-- Finite-budget Armijo backtracking never exceeds `lam₀` when `0 ≤ lam₀` and `0 ≤ β ≤ 1`. -/
theorem armijoBacktrack_le_init {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hlam₀ : 0 ≤ lam₀) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    armijoBacktrack f x q g_dot_q lam₀ α β N ≤ lam₀ :=
  mul_le_of_le_one_left hlam₀ (pow_le_one₀ hβ₀ hβ₁)

/-- Lower bound `β ^ N * lam₀ ≤ armijoBacktrack ... N` when `0 ≤ lam₀` and `0 ≤ β ≤ 1`. -/
theorem armijoBacktrack_ge_pow_budget {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hlam₀ : 0 ≤ lam₀) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) :
    β ^ N * lam₀ ≤ armijoBacktrack f x q g_dot_q lam₀ α β N :=
  mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hβ₀ hβ₁ (armijoBacktrackIndex_le ..)) hlam₀

/-- **Armijo acceptance theorem**: `armijoBacktrackIndex < N` implies strict Armijo decrease. -/
theorem armijoBacktrack_lt_of_index_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hlt : armijoBacktrackIndex f x q g_dot_q lam₀ α β N < N) :
    f (x + armijoBacktrack f x q g_dot_q lam₀ α β N • q) - f x <
      armijoBacktrack f x q g_dot_q lam₀ α β N * α * g_dot_q := by
  classical
  have hspec := Nat.find_spec (p := fun l ↦
    l = N ∨ f (x + (β ^ l * lam₀) • q) - f x < (β ^ l * lam₀) * α * g_dot_q) ⟨N, Or.inl rfl⟩
  rw [← armijoBacktrackIndex_def] at hspec
  rcases hspec with heq | hacc
  · exact absurd heq hlt.ne
  · simpa [armijoBacktrack_def] using hacc

/-- **Minimality of `armijoBacktrackIndex`**: indices below `armijoBacktrackIndex` fail Armijo. -/
theorem armijoBacktrack_le_of_lt_index {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N k : ℕ}
    (hk : k < armijoBacktrackIndex f x q g_dot_q lam₀ α β N) :
    (β ^ k * lam₀) * α * g_dot_q ≤ f (x + (β ^ k * lam₀) • q) - f x := by
  classical rw [armijoBacktrackIndex_def] at hk
  have hnot := Nat.find_min (p := fun l ↦
    l = N ∨ f (x + (β ^ l * lam₀) • q) - f x < (β ^ l * lam₀) * α * g_dot_q) ⟨N, Or.inl rfl⟩ hk
  push Not at hnot; exact hnot.2

/-- If the Armijo test succeeds at exponent `k`, then `armijoBacktrackIndex ≤ k`. -/
theorem armijoBacktrackIndex_le_of_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N k : ℕ}
    (hk : f (x + (β ^ k * lam₀) • q) - f x < (β ^ k * lam₀) * α * g_dot_q) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N ≤ k := by
  classical rw [armijoBacktrackIndex_def]; exact Nat.find_min' _ (Or.inr hk)

/-- Exact characterization of finite-budget Armijo acceptance (`armijoBacktrackIndex < N`). -/
theorem armijoBacktrackIndex_lt_iff (f : E → ℝ) (x q : E) (g_dot_q lam₀ α β : ℝ) (N : ℕ) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N < N ↔
      ∃ k < N, f (x + (β ^ k * lam₀) • q) - f x < (β ^ k * lam₀) * α * g_dot_q :=
  ⟨fun hlt ↦ ⟨_, hlt, by simpa [armijoBacktrack_def] using armijoBacktrack_lt_of_index_lt hlt⟩,
    fun ⟨_, hkN, hk⟩ ↦ (armijoBacktrackIndex_le_of_lt hk).trans_lt hkN⟩

/-- If `lam₀` passes the strict Armijo test, then `armijoBacktrackIndex = 0`. -/
theorem armijoBacktrackIndex_eq_zero_of_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} (N : ℕ)
    (h0 : f (x + lam₀ • q) - f x < lam₀ * α * g_dot_q) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N = 0 := by
  classical rw [armijoBacktrackIndex_def, Nat.find_eq_zero]; exact Or.inr (by simpa using h0)

/-- If `lam₀` passes the strict Armijo test, then `armijoBacktrack = lam₀`. -/
theorem armijoBacktrack_eq_init_of_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} (N : ℕ)
    (h0 : f (x + lam₀ • q) - f x < lam₀ * α * g_dot_q) :
    armijoBacktrack f x q g_dot_q lam₀ α β N = lam₀ := by
  rw [armijoBacktrack_def, armijoBacktrackIndex_eq_zero_of_lt N h0, pow_zero, one_mul]

/-- One-step loop recurrence for `armijoBacktrackIndex` when `lam₀` fails strict Armijo. -/
theorem armijoBacktrackIndex_succ_of_not_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} (N : ℕ)
    (hfail : ¬ f (x + lam₀ • q) - f x < lam₀ * α * g_dot_q) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β (N + 1) =
      armijoBacktrackIndex f x q g_dot_q (β * lam₀) α β N + 1 := by
  let idx₁ := armijoBacktrackIndex f x q g_dot_q lam₀ α β (N + 1)
  let idx₂ := armijoBacktrackIndex f x q g_dot_q (β * lam₀) α β N
  have hle_succ : idx₂ + 1 ≤ idx₁ := by
    by_contra hlt; push Not at hlt
    have hacc := armijoBacktrack_lt_of_index_lt (lt_of_le_of_lt ((Nat.lt_succ_iff.mp hlt).trans
      (armijoBacktrackIndex_le ..)) (Nat.lt_succ_self N))
    rw [armijoBacktrack_def] at hacc
    rcases Nat.eq_zero_or_pos idx₁ with h0 | hpos
    · change f (x + (β ^ idx₁ * lam₀) • q) - f x < (β ^ idx₁ * lam₀) * α * g_dot_q at hacc
      rw [h0, pow_zero, one_mul] at hacc; exact hfail hacc
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have hm_fail := armijoBacktrack_le_of_lt_index (show m < idx₂ by omega)
      change f (x + (β ^ idx₁ * lam₀) • q) - f x < (β ^ idx₁ * lam₀) * α * g_dot_q at hacc
      rw [hm, pow_succ, mul_assoc] at hacc; linarith
  have hle_idx₁ : idx₁ ≤ idx₂ + 1 := by
    by_cases hlt2 : idx₂ < N
    · have hacc2 := armijoBacktrack_lt_of_index_lt hlt2; rw [armijoBacktrack_def] at hacc2
      change f (x + (β ^ idx₂ * (β * lam₀)) • q) - f x <
        (β ^ idx₂ * (β * lam₀)) * α * g_dot_q at hacc2
      rw [← mul_assoc, ← pow_succ] at hacc2; exact armijoBacktrackIndex_le_of_lt hacc2
    · have heq2 : idx₂ = N := le_antisymm (armijoBacktrackIndex_le ..) (not_lt.mp hlt2)
      rw [heq2]; exact armijoBacktrackIndex_le ..
  exact le_antisymm hle_idx₁ hle_succ

/-- One-step loop recurrence for `armijoBacktrack` when `lam₀` fails strict Armijo. -/
theorem armijoBacktrack_succ_of_not_lt {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} (N : ℕ)
    (hfail : ¬ f (x + lam₀ • q) - f x < lam₀ * α * g_dot_q) :
    armijoBacktrack f x q g_dot_q lam₀ α β (N + 1) =
      armijoBacktrack f x q g_dot_q (β * lam₀) α β N := by
  rw [armijoBacktrack_def, armijoBacktrackIndex_succ_of_not_lt N hfail, pow_succ, mul_assoc]; rfl

/-- If every `β ^ k * lam₀` (`k < N`) fails strict Armijo, `armijoBacktrackIndex = N`. -/
theorem armijoBacktrackIndex_eq_of_forall_le {f : E → ℝ} {x q : E} {g_dot_q lam₀ α β : ℝ} {N : ℕ}
    (hfail : ∀ k < N, (β ^ k * lam₀) * α * g_dot_q ≤ f (x + (β ^ k * lam₀) • q) - f x) :
    armijoBacktrackIndex f x q g_dot_q lam₀ α β N = N := by
  refine le_antisymm (armijoBacktrackIndex_le ..) ?_
  by_contra hlt; push Not at hlt
  have hacc := armijoBacktrack_lt_of_index_lt hlt; rw [armijoBacktrack_def] at hacc
  linarith [hfail _ hlt]

end ArmijoBacktracking

section ArmijoWolfeBridge

/-! ### 2. Bridges to `Optimization.SatisfiesArmijo` -/

/-- Bridge from `armijoBacktrackIndex < N` with `HasFDerivAt` to `Optimization.SatisfiesArmijo`. -/
theorem satisfiesArmijo_armijoBacktrack_of_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : StrongDual ℝ E} {x q : E} {lam₀ α β : ℝ} {N : ℕ}
    (hf : HasFDerivAt f f' x) (hlam₀ : 0 < lam₀) (hβ : 0 < β)
    (hlt : armijoBacktrackIndex f x q (f' q) lam₀ α β N < N) :
    SatisfiesArmijo (fun t : ℝ ↦ f (x + t • q)) α (armijoBacktrack f x q (f' q) lam₀ α β N) := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ f (x + t • q)) (f' q) 0 :=
    (by simpa using hf : HasFDerivAt f f' (x + (0 : ℝ) • q)).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).const_add x)
  rw [satisfiesArmijo_iff_of_hasDerivAt hd0]
  have hacc := armijoBacktrack_lt_of_index_lt hlt
  simp only [zero_smul, add_zero]; exact ⟨armijoBacktrack_pos hlam₀ hβ, by linarith⟩

/-- Hilbert-space gradient specialization of `satisfiesArmijo_armijoBacktrack_of_hasFDerivAt`. -/
theorem satisfiesArmijo_armijoBacktrack_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x q : E} {lam₀ α β : ℝ} {N : ℕ}
    (hf : DifferentiableAt ℝ f x) (hlam₀ : 0 < lam₀) (hβ : 0 < β)
    (hlt : armijoBacktrackIndex f x q ⟪∇ f x, q⟫ lam₀ α β N < N) :
    SatisfiesArmijo (fun t : ℝ ↦ f (x + t • q)) α
      (armijoBacktrack f x q ⟪∇ f x, q⟫ lam₀ α β N) := by
  have hinner : InnerProductSpace.toDual ℝ E (∇ f x) q = ⟪∇ f x, q⟫ :=
    InnerProductSpace.toDual_apply_apply
  rw [← hinner]
  exact satisfiesArmijo_armijoBacktrack_of_hasFDerivAt hf.hasGradientAt.hasFDerivAt hlam₀ hβ
    (by simpa [hinner] using hlt)

end ArmijoWolfeBridge

section NormalizedDirection

/-! ### 3. Normalized gradient direction and step definitions -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- When `∇ f x ≠ 0`, `(-‖∇ f x‖⁻¹) • ∇ f x` has unit norm. -/
theorem norm_neg_inv_smul_gradient_eq_one {f : E → ℝ} {x : E} (h : ∇ f x ≠ 0) :
    ‖(-‖∇ f x‖⁻¹) • ∇ f x‖ = 1 := by
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Inner product of `∇ f x` with `(-‖∇ f x‖⁻¹) • ∇ f x` equals `-‖∇ f x‖`. -/
theorem inner_gradient_neg_inv_smul_gradient (f : E → ℝ) (x : E) :
    ⟪∇ f x, (-‖∇ f x‖⁻¹) • ∇ f x⟫ = -‖∇ f x‖ := by
  by_cases h : ∇ f x = 0
  · simp [h]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]; field_simp [norm_ne_zero_iff.mpr h]

/-- When `∇ f x ≠ 0`, `(-‖∇ f x‖⁻¹) • ∇ f x` is a strict descent direction. -/
theorem inner_gradient_neg_inv_smul_gradient_neg {f : E → ℝ} {x : E} (h : ∇ f x ≠ 0) :
    ⟪∇ f x, (-‖∇ f x‖⁻¹) • ∇ f x⟫ < 0 := by
  rw [inner_gradient_neg_inv_smul_gradient]; exact neg_lt_zero.mpr (norm_pos_iff.mpr h)

/-- One step of normalized gradient descent with stopping tolerance `eps` and Armijo parameters
`(lam₀, α, β, N_armijo)`. Returns `x` if `‖∇ f x‖ ≤ eps`; else steps along `-‖∇ f x‖⁻¹ • ∇ f x`. -/
noncomputable def normalizedArmijoGDStep (f : E → ℝ) (eps lam₀ α β : ℝ)
    (N_armijo : ℕ) (x : E) : E :=
  if ‖∇ f x‖ ≤ eps then x
  else let q : E := (-‖∇ f x‖⁻¹) • ∇ f x
    x + armijoBacktrack f x q (-‖∇ f x‖) lam₀ α β N_armijo • q

private lemma normalizedArmijoGDStep_def (f : E → ℝ) (eps lam₀ α β : ℝ) (N_armijo : ℕ) (x : E) :
    normalizedArmijoGDStep f eps lam₀ α β N_armijo x =
      if ‖∇ f x‖ ≤ eps then x
      else let q : E := (-‖∇ f x‖⁻¹) • ∇ f x
        x + armijoBacktrack f x q (-‖∇ f x‖) lam₀ α β N_armijo • q := rfl

@[simp, grind =] theorem normalizedArmijoGDStep_of_norm_gradient_le (f : E → ℝ) {eps : ℝ}
    (lam₀ α β : ℝ) (N_armijo : ℕ) {x : E} (h : ‖∇ f x‖ ≤ eps) :
    normalizedArmijoGDStep f eps lam₀ α β N_armijo x = x := by
  rw [normalizedArmijoGDStep_def]; split_ifs; rfl

/-- Active-step unfolding of `normalizedArmijoGDStep` when `eps < ‖∇ f x‖`. -/
theorem normalizedArmijoGDStep_of_lt_norm_gradient (f : E → ℝ) {eps : ℝ}
    (lam₀ α β : ℝ) (N_armijo : ℕ) {x : E} (h : eps < ‖∇ f x‖) :
    normalizedArmijoGDStep f eps lam₀ α β N_armijo x =
      x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x) := by
  rw [normalizedArmijoGDStep_def]
  split_ifs with hle
  · exact absurd h (not_lt.mpr hle)
  · rfl

/-- At any stationary point `∇ f x = 0`, `normalizedArmijoGDStep` fixes `x` regardless of `eps`. -/
theorem normalizedArmijoGDStep_of_gradient_eq_zero (f : E → ℝ) (eps lam₀ α β : ℝ)
    (N_armijo : ℕ) {x : E} (h : ∇ f x = 0) :
    normalizedArmijoGDStep f eps lam₀ α β N_armijo x = x := by
  rw [normalizedArmijoGDStep_def]; split_ifs <;> simp [h]

/-- Every step of `normalizedArmijoGDStep` moves by at most `lam₀` (`0 ≤ lam₀`, `0 ≤ β ≤ 1`). -/
theorem norm_normalizedArmijoGDStep_sub_le (f : E → ℝ) (eps : ℝ)
    {lam₀ α β : ℝ} (hlam₀ : 0 ≤ lam₀) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (N_armijo : ℕ) (x : E) :
    ‖normalizedArmijoGDStep f eps lam₀ α β N_armijo x - x‖ ≤ lam₀ := by
  rw [normalizedArmijoGDStep_def]; split_ifs
  · simpa using hlam₀
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (armijoBacktrack_nonneg hlam₀ hβ₀)]
    by_cases hg : ∇ f x = 0
    · simpa [hg] using hlam₀
    · rw [norm_neg_inv_smul_gradient_eq_one hg, mul_one]
      exact armijoBacktrack_le_init hlam₀ hβ₀ hβ₁

/-- Multi-step normalized gradient descent trajectory (`k = 0 ↦ x₀`,
`k + 1 ↦ normalizedArmijoGDStep ... (iter k)`). Running for budget `N_GD` evaluates at `N_GD`. -/
noncomputable def normalizedArmijoGDIter (f : E → ℝ) (eps lam₀ α β : ℝ)
    (N_armijo : ℕ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => normalizedArmijoGDStep f eps lam₀ α β N_armijo
      (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)

@[simp, grind =] theorem normalizedArmijoGDIter_zero (f : E → ℝ) (eps lam₀ α β : ℝ)
    (N_armijo : ℕ) (x₀ : E) : normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ 0 = x₀ := by
  unfold normalizedArmijoGDIter; rfl

@[simp, grind =] theorem normalizedArmijoGDIter_succ (f : E → ℝ) (eps lam₀ α β : ℝ)
    (N_armijo : ℕ) (x₀ : E) (k : ℕ) :
    normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ (k + 1) =
      normalizedArmijoGDStep f eps lam₀ α β N_armijo
        (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k) := by
  unfold normalizedArmijoGDIter; cases k <;> rfl

/-- Equivalence of `normalizedArmijoGDIter` with `Nat.iterate`. -/
theorem normalizedArmijoGDIter_eq_iterate (f : E → ℝ) (eps lam₀ α β : ℝ) (N_armijo : ℕ) (x₀ : E)
    (k : ℕ) : normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k =
      (normalizedArmijoGDStep f eps lam₀ α β N_armijo)^[k] x₀ := by
  induction k with | zero => rfl | succ k ih =>
    rw [normalizedArmijoGDIter_succ, Function.iterate_succ_apply', ih]

/-- Once an iterate satisfies `‖∇ f (iter k)‖ ≤ eps`, all later iterates equal `iter k`. -/
theorem normalizedArmijoGDIter_eq_of_norm_gradient_le (f : E → ℝ) {eps : ℝ}
    (lam₀ α β : ℝ) (N_armijo : ℕ) (x₀ : E) {k m : ℕ} (hkm : k ≤ m)
    (hk : ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)‖ ≤ eps) :
    normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ m =
      normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with | zero => rfl | succ d ih =>
    rw [← Nat.add_assoc, normalizedArmijoGDIter_succ, ih (Nat.le_add_right k d),
      normalizedArmijoGDStep_of_norm_gradient_le f lam₀ α β N_armijo hk]

end NormalizedDirection

section SmoothConvergence

/-! ### 4. Smoothness acceptance, quantitative decrease, and telescoping bounds -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma quad_descent_normalized_closedBall {f : E → ℝ} {x : E} {lam₀ lam L : ℝ}
    (hlam_nonneg : 0 ≤ lam) (hlam_le : lam ≤ lam₀)
    (hdiff : ∀ z ∈ closedBall x lam₀, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ closedBall x lam₀, ∀ z ∈ closedBall x lam₀, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hg : ∇ f x ≠ 0) :
    f (x + lam • ((-‖∇ f x‖⁻¹) • ∇ f x)) ≤ f x - lam * ‖∇ f x‖ + (L / 2) * lam ^ 2 := by
  set q := (-‖∇ f x‖⁻¹) • ∇ f x
  have hq_norm := norm_neg_inv_smul_gradient_eq_one hg
  have hseg : ∀ t ∈ Icc 0 lam, x + t • q ∈ closedBall x lam₀ := fun t ht ↦ by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1,
      hq_norm, mul_one]; exact ht.2.trans hlam_le
  have hd := descent_lemma_of_gradient_lipschitzOn_segment hlam_nonneg hseg hdiff hlip
  rw [inner_gradient_neg_inv_smul_gradient, hq_norm, one_pow, mul_one] at hd; linarith

private lemma armijo_lt_of_quad_bound_normalized {f : E → ℝ} {x : E} {lam₀ lam α L : ℝ}
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ lam₀)
    (hdiff : ∀ z ∈ closedBall x lam₀, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ closedBall x lam₀, ∀ z ∈ closedBall x lam₀, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hg : ∇ f x ≠ 0) (hstep : L * lam < 2 * (1 - α) * ‖∇ f x‖) :
    f (x + lam • ((-‖∇ f x‖⁻¹) • ∇ f x)) - f x < lam * α * (-‖∇ f x‖) := by
  have hquad := quad_descent_normalized_closedBall hlam_pos.le hlam_le hdiff hlip hg
  have hprod := mul_neg_of_pos_of_neg (half_pos hlam_pos) (sub_neg.mpr hstep)
  have hring : lam * α * (-‖∇ f x‖) - (-lam * ‖∇ f x‖ + (L / 2) * lam ^ 2) =
      -(lam / 2 * (L * lam - 2 * (1 - α) * ‖∇ f x‖)) := by ring
  linarith [hquad, hprod, hring]

/-- **Local $L$-smoothness finite-budget Armijo acceptance** on `closedBall x lam₀`. -/
theorem armijoBacktrack_accept_of_gradient_lipschitzOn_closedBall
    {f : E → ℝ} {x : E} {lam₀ α β L : ℝ} {N_armijo : ℕ}
    (hdiff : ∀ z ∈ closedBall x lam₀, DifferentiableAt ℝ f z)
    (hlip : ∀ y ∈ closedBall x lam₀, ∀ z ∈ closedBall x lam₀, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * ‖∇ f x‖ / L) :
    armijoBacktrackIndex f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo < N_armijo ∧
      SatisfiesArmijo (fun t : ℝ ↦ f (x + t • ((-‖∇ f x‖⁻¹) • ∇ f x))) α
        (armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo) ∧
      min lam₀ (2 * (1 - α) * β * ‖∇ f x‖ / L) ≤
        armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) < f x ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) ≤
        f x - min (α * lam₀ * ‖∇ f x‖) (2 * α * (1 - α) * β * ‖∇ f x‖ ^ 2 / L) := by
  set q := (-‖∇ f x‖⁻¹) • ∇ f x
  set idx := armijoBacktrackIndex f x q (-‖∇ f x‖) lam₀ α β N_armijo
  set lam := armijoBacktrack f x q (-‖∇ f x‖) lam₀ α β N_armijo
  -- Step 1: Verify `∇ f x ≠ 0` and finite-budget acceptance (`idx < N_armijo`).
  have hpow_pos : 0 < β ^ (N_armijo - 1) * lam₀ := mul_pos (pow_pos hβ0 _) hlam₀
  have hgrad_pos : 0 < ‖∇ f x‖ := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hL).mp
    (hpow_pos.trans hbudget)) (mul_pos two_pos (sub_pos.mpr hα1)).le
  have hg : ∇ f x ≠ 0 := norm_pos_iff.mp hgrad_pos
  have hidx_lt : idx < N_armijo := (armijoBacktrackIndex_lt_iff f x q (-‖∇ f x‖) lam₀ α β
    N_armijo).mpr ⟨N_armijo - 1, Nat.sub_lt hN Nat.one_pos, armijo_lt_of_quad_bound_normalized
      hpow_pos (mul_le_of_le_one_left hlam₀.le (pow_le_one₀ hβ0.le hβ1.le)) hdiff hlip hg
      (by rwa [mul_comm, ← lt_div_iff₀ hL])⟩
  have hacc := armijoBacktrack_lt_of_index_lt hidx_lt
  -- Step 2: Bridge accepted step size to `Optimization.SatisfiesArmijo`.
  have hq_inner : ⟪∇ f x, q⟫ = -‖∇ f x‖ := inner_gradient_neg_inv_smul_gradient f x
  have harm : SatisfiesArmijo (fun t : ℝ ↦ f (x + t • q)) α lam := by
    have h := satisfiesArmijo_armijoBacktrack_of_differentiableAt (E := E) (lam₀ := lam₀)
      (α := α) (β := β) (N := N_armijo) (hdiff x (mem_closedBall_self hlam₀.le)) hlam₀ hβ0
      (by rw [hq_inner]; exact hidx_lt)
    dsimp only [lam]; rwa [hq_inner] at h
  -- Step 3: Establish the lower bound on the accepted step length `lam`.
  have hlam_lb : min lam₀ (2 * (1 - α) * β * ‖∇ f x‖ / L) ≤ lam := by
    cases hidx : idx with
    | zero =>
      rw [show lam = lam₀ by dsimp only [lam]; rw [armijoBacktrack_def,
        show armijoBacktrackIndex f x q (-‖∇ f x‖) lam₀ α β N_armijo = 0 from hidx,
        pow_zero, one_mul]]; exact min_le_left _ _
    | succ m =>
      have hfail := armijoBacktrack_le_of_lt_index (show m < idx by omega)
      have hm_pos : 0 < β ^ m * lam₀ := mul_pos (pow_pos hβ0 m) hlam₀
      have hquad := quad_descent_normalized_closedBall hm_pos.le
        (mul_le_of_le_one_left hlam₀.le (pow_le_one₀ hβ0.le hβ1.le)) hdiff hlip hg
      have hnonneg := nonneg_of_mul_nonneg_right (show 0 ≤ (β ^ m * lam₀) *
        ((L / 2) * (β ^ m * lam₀) - (1 - α) * ‖∇ f x‖) by linarith) hm_pos
      have hlam_m_lb : 2 * (1 - α) * ‖∇ f x‖ / L ≤ β ^ m * lam₀ := by rw [div_le_iff₀ hL]; linarith
      have hlam_eq : lam = β * (β ^ m * lam₀) := by dsimp only [lam]; rw [armijoBacktrack_def,
        show armijoBacktrackIndex f x q (-‖∇ f x‖) lam₀ α β N_armijo = m + 1 from hidx,
        pow_succ', mul_assoc]
      exact (min_le_right _ _).trans (by
        rw [hlam_eq, show 2 * (1 - α) * β * ‖∇ f x‖ / L = β * (2 * (1 - α) * ‖∇ f x‖ / L) by ring]
        exact mul_le_mul_of_nonneg_left hlam_m_lb hβ0.le)
  -- Step 4: Combine Armijo decrease with the step-length lower bound.
  have hneg : lam * α * (-‖∇ f x‖) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (armijoBacktrack_pos hlam₀ hβ0) hα0) (neg_lt_zero.mpr hgrad_pos)
  have hcoeff : 0 ≤ α * ‖∇ f x‖ := mul_nonneg hα0.le (norm_nonneg _)
  have hmul := mul_le_mul_of_nonneg_left hlam_lb hcoeff
  have hmin_eq : α * ‖∇ f x‖ * min lam₀ (2 * (1 - α) * β * ‖∇ f x‖ / L) =
      min (α * lam₀ * ‖∇ f x‖) (2 * α * (1 - α) * β * ‖∇ f x‖ ^ 2 / L) := by
    rw [mul_min_of_nonneg _ _ hcoeff]; congr 1 <;> ring
  exact ⟨hidx_lt, harm, hlam_lb, by linarith, by linarith⟩

/-- **Global $L$-smoothness finite-budget Armijo acceptance**. -/
theorem armijoBacktrack_accept_of_gradient_lipschitz {f : E → ℝ} {x : E} {lam₀ α β L : ℝ}
    {N_armijo : ℕ} (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀) (hN : 0 < N_armijo)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * ‖∇ f x‖ / L) :
    armijoBacktrackIndex f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo < N_armijo ∧
      SatisfiesArmijo (fun t : ℝ ↦ f (x + t • ((-‖∇ f x‖⁻¹) • ∇ f x))) α
        (armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo) ∧
      min lam₀ (2 * (1 - α) * β * ‖∇ f x‖ / L) ≤
        armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) < f x ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) ≤
        f x - min (α * lam₀ * ‖∇ f x‖) (2 * α * (1 - α) * β * ‖∇ f x‖ ^ 2 / L) :=
  armijoBacktrack_accept_of_gradient_lipschitzOn_closedBall
    (fun z _ ↦ hdiff z) (fun y _ z _ ↦ hlip y z) hL hα0 hα1 hβ0 hβ1 hlam₀ hN hbudget

/-- Equivalent `β ^ N_armijo * lam₀ < 2 * (1 - α) * β * ‖∇ f x‖ / L` acceptance theorem. -/
theorem armijoBacktrack_accept_of_pow_budget_lt
    {f : E → ℝ} {x : E} {lam₀ α β L : ℝ} {N_armijo : ℕ}
    (hdiff : Differentiable ℝ f) (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ N_armijo * lam₀ < 2 * (1 - α) * β * ‖∇ f x‖ / L) :
    armijoBacktrackIndex f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo < N_armijo ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) < f x ∧
      f (x + armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) lam₀ α β N_armijo •
        ((-‖∇ f x‖⁻¹) • ∇ f x)) ≤
        f x - min (α * lam₀ * ‖∇ f x‖) (2 * α * (1 - α) * β * ‖∇ f x‖ ^ 2 / L) := by
  have hbud' : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * ‖∇ f x‖ / L := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [show β ^ (m + 1) * lam₀ = β * (β ^ m * lam₀) by rw [pow_succ', mul_assoc],
      show 2 * (1 - α) * β * ‖∇ f x‖ / L = β * (2 * (1 - α) * ‖∇ f x‖ / L) by ring] at hbudget
    simpa using lt_of_mul_lt_mul_left hbudget hβ0.le
  have h := armijoBacktrack_accept_of_gradient_lipschitz hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN
    hbud'
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Active-step strict and quantitative decrease of `normalizedArmijoGDStep`. -/
theorem normalizedArmijoGDStep_lt_of_gradient_lipschitz {f : E → ℝ} {eps lam₀ α β L : ℝ}
    {N_armijo : ℕ} {x : E} (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀) (hN : 0 < N_armijo) (hx : eps < ‖∇ f x‖)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * ‖∇ f x‖ / L) :
    f (normalizedArmijoGDStep f eps lam₀ α β N_armijo x) < f x ∧
      f (normalizedArmijoGDStep f eps lam₀ α β N_armijo x) ≤
        f x - min (α * lam₀ * ‖∇ f x‖) (2 * α * (1 - α) * β * ‖∇ f x‖ ^ 2 / L) := by
  have h := armijoBacktrack_accept_of_gradient_lipschitz hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN
    hbudget
  rw [normalizedArmijoGDStep_of_lt_norm_gradient f lam₀ α β N_armijo hx]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Global one-step non-increase `f (step x) ≤ f x` under uniform budget coverage above `eps`. -/
theorem normalizedArmijoGDStep_le_of_gradient_lipschitz {f : E → ℝ} {eps lam₀ α β L : ℝ}
    {N_armijo : ℕ} (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀) (hN : 0 < N_armijo)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) (x : E) :
    f (normalizedArmijoGDStep f eps lam₀ α β N_armijo x) ≤ f x := by
  by_cases hx : ‖∇ f x‖ ≤ eps
  · rw [normalizedArmijoGDStep_of_norm_gradient_le f lam₀ α β N_armijo hx]
  · have hx_lt := not_le.mp hx
    exact (normalizedArmijoGDStep_lt_of_gradient_lipschitz hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN
      hx_lt (hbudget.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx_lt
        (mul_pos two_pos (sub_pos.mpr hα1))) hL))).1.le

/-- **Monotone decrease** along `normalizedArmijoGDIter`: `k ↦ f (iter k)` is antitone. -/
theorem antitone_normalizedArmijoGDIter {f : E → ℝ} {eps lam₀ α β L : ℝ} {N_armijo : ℕ} {x₀ : E}
    (hdiff : Differentiable ℝ f) (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) :
    Antitone (fun k ↦ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    rw [normalizedArmijoGDIter_succ]
    exact normalizedArmijoGDStep_le_of_gradient_lipschitz hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN
      hbudget _

/-- Every iterate of `normalizedArmijoGDIter` has objective value at most `f x₀`. -/
theorem normalizedArmijoGDIter_le_init {f : E → ℝ} {eps lam₀ α β L : ℝ} {N_armijo : ℕ} {x₀ : E}
    (hdiff : Differentiable ℝ f) (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L)
    (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) (k : ℕ) :
    f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k) ≤ f x₀ :=
  antitone_normalizedArmijoGDIter hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN hbudget (Nat.zero_le k)

/-- **Telescoping sum bound** for `normalizedArmijoGDIter` over `N_GD` steps. -/
theorem sum_normalizedArmijoGDIter_decrease_le {f : E → ℝ} {eps lam₀ α β L : ℝ} {N_armijo : ℕ}
    (x₀ : E) (N_GD : ℕ) (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀) (hN : 0 < N_armijo)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) :
    let x := normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀
    ∑ k ∈ Finset.range N_GD, (if eps < ‖∇ f (x k)‖ then
        min (α * lam₀ * ‖∇ f (x k)‖) (2 * α * (1 - α) * β * ‖∇ f (x k)‖ ^ 2 / L) else 0) ≤
      f x₀ - f (x N_GD) := by
  intro x; induction N_GD with | zero => simp [x] | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (if eps < ‖∇ f (x n)‖ then min (α * lam₀ * ‖∇ f (x n)‖)
        (2 * α * (1 - α) * β * ‖∇ f (x n)‖ ^ 2 / L) else 0) ≤ f (x n) - f (x (n + 1)) := by
      split_ifs with hx
      · have hdec := (normalizedArmijoGDStep_lt_of_gradient_lipschitz hdiff hlip hL hα0 hα1 hβ0 hβ1
          hlam₀ hN hx (hbudget.trans (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hx
            (mul_pos two_pos (sub_pos.mpr hα1))) hL))).2
        rw [← normalizedArmijoGDIter_succ] at hdec; linarith
      · linarith [antitone_normalizedArmijoGDIter (x₀ := x₀) hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀
          hN hbudget (Nat.le_succ n)]
    linarith

private lemma exists_mem_range_le_div {n : ℕ} (hn : 0 < n) {g : ℕ → ℝ} {S : ℝ}
    (hsum : ∑ k ∈ Finset.range n, g k ≤ S) : ∃ k < n, g k ≤ S / (n : ℝ) := by
  by_contra h; push Not at h
  have hlt : S < ∑ k ∈ Finset.range n, g k := calc
    S = ∑ _ ∈ Finset.range n, (S / (n : ℝ)) := by rw [Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
    _ < ∑ k ∈ Finset.range n, g k := Finset.sum_lt_sum
          (fun k hk ↦ (h k (Finset.mem_range.mp hk)).le) ⟨0, Finset.mem_range.mpr hn, h 0 hn⟩
  linarith

private lemma sum_active_of_lt_last {f : E → ℝ} {eps lam₀ α β L : ℝ} {N_armijo : ℕ} {x₀ : E}
    {N_GD : ℕ} (hdiff : Differentiable ℝ f) (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖)
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L)
    (hlast : eps < ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ N_GD)‖) :
    let x := normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀
    (∀ k < N_GD, eps < ‖∇ f (x k)‖) ∧ ∑ k ∈ Finset.range N_GD,
      min (α * lam₀ * ‖∇ f (x k)‖) (2 * α * (1 - α) * β * ‖∇ f (x k)‖ ^ 2 / L) ≤
        f x₀ - f (x N_GD) := by
  intro x
  have hact : ∀ k < N_GD, eps < ‖∇ f (x k)‖ := fun k hk ↦ by
    by_contra hle; push Not at hle
    rw [normalizedArmijoGDIter_eq_of_norm_gradient_le f lam₀ α β N_armijo x₀ hk.le hle] at hlast
    exact (not_le.mpr hlast) hle
  have hsum_eq : ∑ k ∈ Finset.range N_GD, min (α * lam₀ * ‖∇ f (x k)‖)
      (2 * α * (1 - α) * β * ‖∇ f (x k)‖ ^ 2 / L) = ∑ k ∈ Finset.range N_GD,
      (if eps < ‖∇ f (x k)‖ then min (α * lam₀ * ‖∇ f (x k)‖)
        (2 * α * (1 - α) * β * ‖∇ f (x k)‖ ^ 2 / L) else 0) :=
    Finset.sum_congr rfl fun k hk ↦ by
      split_ifs with hlt
      · rfl
      · exact absurd (hact k (Finset.mem_range.mp hk)) hlt
  exact ⟨hact, by
    rw [hsum_eq]
    exact sum_normalizedArmijoGDIter_decrease_le x₀ N_GD hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀
      hN hbudget⟩

private lemma min_branch_bound {u a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmin : min (a * u) (b * u ^ 2) ≤ c) : u ≤ max (c / a) (Real.sqrt (c / b)) := by
  rcases le_total (a * u) (b * u ^ 2) with hle | hle
  · rw [min_eq_left hle] at hmin; exact ((le_div_iff₀ ha).mpr (by linarith)).trans (le_max_left _ _)
  · rw [min_eq_right hle] at hmin
    exact (Real.le_sqrt_of_sq_le ((le_div_iff₀ hb).mpr (by linarith))).trans (le_max_right _ _)

/-- **Telescoping stationarity bound** for `normalizedArmijoGDIter` over `N_GD > 0` steps. -/
theorem normalizedArmijoGDIter_stationarity_bound {f : E → ℝ} {eps lam₀ α β L : ℝ} {N_armijo : ℕ}
    (x₀ : E) {N_GD : ℕ} (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀) (hN : 0 < N_armijo) (hNGD : 0 < N_GD)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) :
    let x := normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀
    ‖∇ f (x N_GD)‖ ≤ eps ∨ ∃ k < N_GD, ‖∇ f (x k)‖ ≤
      max ((f x₀ - f (x N_GD)) / (α * lam₀ * (N_GD : ℝ)))
        (Real.sqrt (L * (f x₀ - f (x N_GD)) / (2 * α * (1 - α) * β * (N_GD : ℝ)))) := by
  intro x; by_cases hlast : ‖∇ f (x N_GD)‖ ≤ eps
  · exact Or.inl hlast
  · right
    obtain ⟨_, hsum⟩ := sum_active_of_lt_last hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN hbudget
      (not_le.mp hlast)
    obtain ⟨k, hkN, hgk⟩ := exists_mem_range_le_div hNGD hsum
    have hmin_le : min ((α * lam₀) * ‖∇ f (x k)‖)
        ((2 * α * (1 - α) * β / L) * ‖∇ f (x k)‖ ^ 2) ≤ (f x₀ - f (x N_GD)) / (N_GD : ℝ) := by
      rw [show (α * lam₀) * ‖∇ f (x k)‖ = α * lam₀ * ‖∇ f (x k)‖ by ring,
        show (2 * α * (1 - α) * β / L) * ‖∇ f (x k)‖ ^ 2 =
          2 * α * (1 - α) * β * ‖∇ f (x k)‖ ^ 2 / L by ring]
      exact hgk
    have hbound := min_branch_bound (mul_pos hα0 hlam₀) (div_pos (mul_pos (mul_pos
      (mul_pos two_pos hα0) (sub_pos.mpr hα1)) hβ0) hL) hmin_le
    rw [show (f x₀ - f (x N_GD)) / (N_GD : ℝ) / (α * lam₀) = (f x₀ - f (x N_GD)) /
        (α * lam₀ * (N_GD : ℝ)) by ring, show (f x₀ - f (x N_GD)) / (N_GD : ℝ) /
        (2 * α * (1 - α) * β / L) = L * (f x₀ - f (x N_GD)) /
        (2 * α * (1 - α) * β * (N_GD : ℝ)) by field_simp [hL.ne', (Nat.cast_pos.mpr hNGD).ne']]
      at hbound
    exact ⟨k, hkN, hbound⟩

/-- Finite-iteration `eps`-stationarity when `f x₀ - f_min < N_GD * δ`. -/
theorem normalizedArmijoGDIter_norm_gradient_le_of_lt_mul {f : E → ℝ} {eps lam₀ α β L f_min : ℝ}
    {N_armijo : ℕ} (x₀ : E) (N_GD : ℕ) (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hbdd : ∀ y : E, f_min ≤ f y)
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L)
    (hNGD : f x₀ - f_min <
      (N_GD : ℝ) * min (α * lam₀ * eps) (2 * α * (1 - α) * β * eps ^ 2 / L)) :
    ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ N_GD)‖ ≤ eps := by
  have heps : 0 < eps := pos_of_mul_pos_right ((div_pos_iff_of_pos_right hL).mp
    ((mul_pos (pow_pos hβ0 _) hlam₀).trans hbudget)) (mul_pos two_pos (sub_pos.mpr hα1)).le
  by_contra hnot
  obtain ⟨hact, hsum⟩ := sum_active_of_lt_last hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀ hN hbudget
    (not_le.mp hnot)
  have hterm : ∀ k ∈ Finset.range N_GD, min (α * lam₀ * eps) (2 * α * (1 - α) * β * eps ^ 2 / L) ≤
      min (α * lam₀ * ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)‖)
        (2 * α * (1 - α) * β * ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)‖ ^ 2 /
          L) := fun k hk ↦ by
    have hk_gt := hact k (Finset.mem_range.mp hk)
    exact le_min ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hk_gt.le
      (mul_nonneg hα0.le hlam₀.le))) ((min_le_right _ _).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hk_gt.le) (mul_nonneg (mul_nonneg
          (mul_nonneg two_pos.le hα0.le) (sub_pos.mpr hα1).le) hβ0.le)) hL.le))
  have hsum_lb := (le_of_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans
    ((Finset.sum_le_sum hterm).trans hsum)
  linarith [sub_le_sub_left (hbdd (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ N_GD)) (f x₀)]

/-- Uniform `f_min`-based stationarity bound for `normalizedArmijoGDIter` when `0 < N_GD`. -/
theorem normalizedArmijoGDIter_stationarity_bound_of_bddBelow {f : E → ℝ}
    {eps lam₀ α β L f_min : ℝ} {N_armijo : ℕ} (x₀ : E) {N_GD : ℕ} (hdiff : Differentiable ℝ f)
    (hlip : ∀ y z : E, ‖∇ f y - ∇ f z‖ ≤ L * ‖y - z‖) (hbdd : ∀ y : E, f_min ≤ f y)
    (hL : 0 < L) (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) (hlam₀ : 0 < lam₀)
    (hN : 0 < N_armijo) (hNGD : 0 < N_GD)
    (hbudget : β ^ (N_armijo - 1) * lam₀ < 2 * (1 - α) * eps / L) :
    ∃ k ≤ N_GD, ‖∇ f (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ k)‖ ≤
      max eps (max ((f x₀ - f_min) / (α * lam₀ * (N_GD : ℝ)))
        (Real.sqrt (L * (f x₀ - f_min) / (2 * α * (1 - α) * β * (N_GD : ℝ))))) := by
  rcases normalizedArmijoGDIter_stationarity_bound x₀ hdiff hlip hL hα0 hα1 hβ0 hβ1 hlam₀
    hN hNGD hbudget with hlast | ⟨k, hkN, hk⟩
  · exact ⟨N_GD, le_rfl, hlast.trans (le_max_left _ _)⟩
  · have hgap := sub_le_sub_left (hbdd (normalizedArmijoGDIter f eps lam₀ α β N_armijo x₀ N_GD))
      (f x₀)
    have hlin := div_le_div_of_nonneg_right hgap (mul_nonneg (mul_nonneg hα0.le hlam₀.le)
      (Nat.cast_nonneg N_GD))
    have hsq := Real.sqrt_le_sqrt <| div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgap
      hL.le) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hα0.le)
        (sub_pos.mpr hα1).le) hβ0.le) (Nat.cast_nonneg N_GD))
    exact ⟨k, hkN.le, hk.trans ((max_le_max hlin hsq).trans (le_max_right _ _))⟩

end SmoothConvergence

end PaperLib.Optimization

end

section Witnesses

/-! ### 5. Concrete `EuclideanSpace ℝ (Fin 2)` positive and sharpness examples -/

open Metric PaperLib.Optimization _root_.Optimization Set
open scoped Gradient RealInnerProductSpace

private noncomputable def halfNormSqFin2 (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

private lemma hasGradientAt_halfNormSqFin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt halfNormSqFin2 x x := by
  have heq : (1 / 2 : ℝ) • (2 • innerSL ℝ x) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
    ext v; simp [InnerProductSpace.toDual_apply_apply]
  rw [hasGradientAt_iff_hasFDerivAt]
  exact heq ▸ (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)

private lemma gradient_halfNormSqFin2 (x : EuclideanSpace ℝ (Fin 2)) : ∇ halfNormSqFin2 x = x :=
  (hasGradientAt_halfNormSqFin2 x).gradient

private lemma differentiable_halfNormSqFin2 : Differentiable ℝ halfNormSqFin2 :=
  fun x ↦ (hasGradientAt_halfNormSqFin2 x).differentiableAt

private lemma lipschitz_gradient_halfNormSqFin2 (y z : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ halfNormSqFin2 y - ∇ halfNormSqFin2 z‖ ≤ 1 * ‖y - z‖ := by simp [gradient_halfNormSqFin2]

private noncomputable def e0Fin2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)

private lemma norm_e0Fin2 : ‖e0Fin2‖ = 1 := by
  have hsq : ‖e0Fin2‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e0Fin2]
  nlinarith [norm_nonneg e0Fin2]

private lemma halfNormSqFin2_smul_e0 (c : ℝ) :
    halfNormSqFin2 (c • e0Fin2) = (1 / 2 : ℝ) * c ^ 2 := by
  rw [halfNormSqFin2, norm_smul, norm_e0Fin2, mul_one, Real.norm_eq_abs, sq_abs]

private lemma neg_inv_grad_smul_e0 {c : ℝ} (hc : 0 < c) :
    (-‖∇ halfNormSqFin2 (c • e0Fin2)‖⁻¹) • ∇ halfNormSqFin2 (c • e0Fin2) = (-1 : ℝ) • e0Fin2 := by
  rw [gradient_halfNormSqFin2, norm_smul, norm_e0Fin2, mul_one, Real.norm_of_nonneg hc.le,
    smul_smul]; congr 1; field_simp [hc.ne']

private lemma halfNormSqFin2_test_sub {c t : ℝ} (hc : 0 < c) :
    halfNormSqFin2 ((c • e0Fin2) + t • ((-‖∇ halfNormSqFin2 (c • e0Fin2)‖⁻¹) •
      ∇ halfNormSqFin2 (c • e0Fin2))) - halfNormSqFin2 (c • e0Fin2) =
      (1 / 2 : ℝ) * (c - t) ^ 2 - (1 / 2 : ℝ) * c ^ 2 ∧
    t * (1 / 2 : ℝ) * (-‖∇ halfNormSqFin2 (c • e0Fin2)‖) = -(t * c / 2) := by
  rw [neg_inv_grad_smul_e0 hc, show c • e0Fin2 + t • ((-1 : ℝ) • e0Fin2) = (c - t) • e0Fin2 by
    module, halfNormSqFin2_smul_e0, halfNormSqFin2_smul_e0, gradient_halfNormSqFin2, norm_smul,
    norm_e0Fin2, mul_one, Real.norm_of_nonneg hc.le]; exact ⟨rfl, by ring⟩

private lemma e0Fin2_armijo_idx0 :
    armijoBacktrackIndex halfNormSqFin2 e0Fin2 ((-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) •
      ∇ halfNormSqFin2 e0Fin2) (-‖∇ halfNormSqFin2 e0Fin2‖) (1 / 2) (1 / 2) (5 / 6) 30 = 0 := by
  have h := halfNormSqFin2_test_sub (c := 1) (t := 1 / 2) one_pos
  rw [one_smul] at h; exact armijoBacktrackIndex_eq_zero_of_lt 30 (by rw [h.1, h.2]; norm_num)

private lemma e0Fin2_step0 :
    normalizedArmijoGDStep halfNormSqFin2 (1 / 4) (1 / 2) (1 / 2) (5 / 6) 30 e0Fin2 =
      (1 / 2 : ℝ) • e0Fin2 := by
  rw [normalizedArmijoGDStep_of_lt_norm_gradient _ _ _ _ _ (by
      rw [gradient_halfNormSqFin2, norm_e0Fin2]; norm_num),
    show armijoBacktrack halfNormSqFin2 e0Fin2 ((-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) •
        ∇ halfNormSqFin2 e0Fin2) (-‖∇ halfNormSqFin2 e0Fin2‖) (1 / 2) (1 / 2) (5 / 6) 30 = 1 / 2
      by rw [armijoBacktrack_def, e0Fin2_armijo_idx0, pow_zero, one_mul],
    show (-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) • ∇ halfNormSqFin2 e0Fin2 = (-1 : ℝ) • e0Fin2 by
      simpa using neg_inv_grad_smul_e0 (c := 1) one_pos]; module

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` with parameters `α = 1 / 2`, `β = 5 / 6`,
`lam₀ = 1 / 2`, `N_armijo = 30`: immediate acceptance at `e₀ = (1, 0)` and two-step termination
`‖∇ f x₂‖ ≤ 1 / 4`. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      f = (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧ x₀ ≠ 0 ∧
      armijoBacktrackIndex f x₀ ((-‖∇ f x₀‖⁻¹) • ∇ f x₀) (-‖∇ f x₀‖)
        (1 / 2) (1 / 2) (5 / 6) 30 = 0 ∧
      armijoBacktrack f x₀ ((-‖∇ f x₀‖⁻¹) • ∇ f x₀) (-‖∇ f x₀‖)
        (1 / 2) (1 / 2) (5 / 6) 30 = 1 / 2 ∧
      SatisfiesArmijo (fun t : ℝ ↦ f (x₀ + t • ((-‖∇ f x₀‖⁻¹) • ∇ f x₀))) (1 / 2) (1 / 2) ∧
      f (normalizedArmijoGDStep f (1 / 4) (1 / 2) (1 / 2) (5 / 6) 30 x₀) = 1 / 8 ∧
      f (normalizedArmijoGDStep f (1 / 4) (1 / 2) (1 / 2) (5 / 6) 30 x₀) < f x₀ ∧
      ‖∇ f (normalizedArmijoGDIter f (1 / 4) (1 / 2) (1 / 2) (5 / 6) 30 x₀ 2)‖ ≤ 1 / 4 := by
  have hlam0 : armijoBacktrack halfNormSqFin2 e0Fin2 ((-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) •
      ∇ halfNormSqFin2 e0Fin2) (-‖∇ halfNormSqFin2 e0Fin2‖) (1 / 2) (1 / 2) (5 / 6) 30 =
      1 / 2 := by rw [armijoBacktrack_def, e0Fin2_armijo_idx0, pow_zero, one_mul]
  refine ⟨halfNormSqFin2, e0Fin2, rfl, fun h0 ↦ by
      have := norm_e0Fin2; rw [h0, norm_zero] at this; norm_num at this,
    e0Fin2_armijo_idx0, hlam0, ?_, by rw [e0Fin2_step0, halfNormSqFin2_smul_e0]; norm_num,
    by rw [e0Fin2_step0, halfNormSqFin2_smul_e0,
      show halfNormSqFin2 e0Fin2 = 1 / 2 by simpa using halfNormSqFin2_smul_e0 1]; norm_num, ?_⟩
  · have hinner := inner_gradient_neg_inv_smul_gradient halfNormSqFin2 e0Fin2
    have harm := satisfiesArmijo_armijoBacktrack_of_differentiableAt (lam₀ := 1 / 2) (α := 1 / 2)
      (β := 5 / 6) (N := 30) (differentiable_halfNormSqFin2 e0Fin2) (by norm_num) (by norm_num)
      (by rw [hinner, e0Fin2_armijo_idx0]; norm_num)
    rwa [hinner, hlam0] at harm
  · rw [normalizedArmijoGDIter_succ, normalizedArmijoGDIter_succ, normalizedArmijoGDIter_zero,
      e0Fin2_step0]
    have hfail := halfNormSqFin2_test_sub (c := 1 / 2) (t := 1 / 2) (by norm_num)
    have hsucc := halfNormSqFin2_test_sub (c := 1 / 2) (t := 5 / 6 * (1 / 2)) (by norm_num)
    have hidx1 : armijoBacktrackIndex halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2)
        ((-‖∇ halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2)‖⁻¹) • ∇ halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2))
        (-‖∇ halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2)‖) (1 / 2) (1 / 2) (5 / 6) 30 = 1 := by
      rw [show (30 : ℕ) = 29 + 1 from rfl,
        armijoBacktrackIndex_succ_of_not_lt 29 (by rw [hfail.1, hfail.2]; norm_num),
        armijoBacktrackIndex_eq_zero_of_lt 29 (by rw [hsucc.1, hsucc.2]; norm_num)]
    rw [normalizedArmijoGDStep_of_lt_norm_gradient _ _ _ _ _ (by
        rw [gradient_halfNormSqFin2, norm_smul, norm_e0Fin2]; norm_num),
      show armijoBacktrack halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2) ((-‖∇ halfNormSqFin2
          ((1 / 2 : ℝ) • e0Fin2)‖⁻¹) • ∇ halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2))
          (-‖∇ halfNormSqFin2 ((1 / 2 : ℝ) • e0Fin2)‖) (1 / 2) (1 / 2) (5 / 6) 30 = 5 / 12 by
        rw [armijoBacktrack_def, hidx1]; norm_num,
      neg_inv_grad_smul_e0 (c := 1 / 2) (by norm_num),
      show (1 / 2 : ℝ) • e0Fin2 + (5 / 12 : ℝ) • ((-1 : ℝ) • e0Fin2) = (1 / 12 : ℝ) • e0Fin2 by
        module, gradient_halfNormSqFin2, norm_smul, norm_e0Fin2]; norm_num

/-- Multi-step backtracking positive witness on `EuclideanSpace ℝ (Fin 2)` with parameters
`α = 1 / 2`, `β = 5 / 6`, `lam₀ = 1 / 2`, `N_armijo = 30`. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      f = (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧ 1 ≤ armijoBacktrackIndex f x₀
        ((-‖∇ f x₀‖⁻¹) • ∇ f x₀) (-‖∇ f x₀‖) (1 / 2) (1 / 2) (5 / 6) 30 ∧
      armijoBacktrackIndex f x₀ ((-‖∇ f x₀‖⁻¹) • ∇ f x₀) (-‖∇ f x₀‖)
        (1 / 2) (1 / 2) (5 / 6) 30 < 30 ∧ SatisfiesArmijo (fun t : ℝ ↦ f (x₀ + t •
        ((-‖∇ f x₀‖⁻¹) • ∇ f x₀))) (1 / 2) (armijoBacktrack f x₀ ((-‖∇ f x₀‖⁻¹) • ∇ f x₀)
        (-‖∇ f x₀‖) (1 / 2) (1 / 2) (5 / 6) 30) ∧
      f (normalizedArmijoGDStep f (1 / 100) (1 / 2) (1 / 2) (5 / 6) 30 x₀) < f x₀ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 10 : ℝ) • e0Fin2
  have hnorm_x0 : ‖∇ halfNormSqFin2 x₀‖ = 1 / 10 := by
    dsimp [x₀]; rw [gradient_halfNormSqFin2, norm_smul, norm_e0Fin2]; norm_num
  have hpow29 : (5 / 6 : ℝ) ^ 29 * (1 / 2) < 2 * (1 - 1 / 2) * ‖∇ halfNormSqFin2 x₀‖ / 1 := by
    rw [hnorm_x0]
    have h9 : (5 / 6 : ℝ) ^ 9 < 1 / 5 := by norm_num
    linarith [h9, pow_le_pow_of_le_one (a := (5 / 6 : ℝ)) (by norm_num) (by norm_num)
      (show 9 ≤ 29 by norm_num)]
  have hacc := armijoBacktrack_accept_of_gradient_lipschitz (L := 1) (α := 1 / 2) (β := 5 / 6)
    (lam₀ := 1 / 2) (N_armijo := 30) differentiable_halfNormSqFin2 lipschitz_gradient_halfNormSqFin2
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hpow29
  refine ⟨halfNormSqFin2, x₀, rfl, ?_, hacc.1, hacc.2.1,
    (normalizedArmijoGDStep_lt_of_gradient_lipschitz (L := 1) (α := 1 / 2) (β := 5 / 6)
      (lam₀ := 1 / 2) (N_armijo := 30) differentiable_halfNormSqFin2
      lipschitz_gradient_halfNormSqFin2 one_pos (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by rw [hnorm_x0]; norm_num) hpow29).1⟩
  have h := halfNormSqFin2_test_sub (c := 1 / 10) (t := 1 / 2) (by norm_num)
  rw [show (30 : ℕ) = 29 + 1 from rfl, armijoBacktrackIndex_succ_of_not_lt 29
    (by dsimp [x₀]; rw [h.1, h.2]; norm_num)]; exact Nat.le_add_left 1 _

/-- Sharpness counterexample (ascent direction): on `(1 / 2) * ‖y‖ ^ 2` along `q = e₀`
(`⟪∇ f x, q⟫ = 1 > 0`), Armijo exhausts every budget `N` and strictly increases `f`. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x q : EuclideanSpace ℝ (Fin 2)),
      f = (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧ Differentiable ℝ f ∧
      (∀ y z : EuclideanSpace ℝ (Fin 2), ‖∇ f y - ∇ f z‖ ≤ 1 * ‖y - z‖) ∧
      0 < ⟪∇ f x, q⟫ ∧ ∀ (lam₀ α β : ℝ) (N : ℕ), 0 < lam₀ → 0 < α → α ≤ 1 → 0 < β → β ≤ 1 →
        armijoBacktrackIndex f x q ⟪∇ f x, q⟫ lam₀ α β N = N ∧
        f x < f (x + armijoBacktrack f x q ⟪∇ f x, q⟫ lam₀ α β N • q) := by
  refine ⟨halfNormSqFin2, e0Fin2, e0Fin2, rfl, differentiable_halfNormSqFin2,
    lipschitz_gradient_halfNormSqFin2, by
      rw [gradient_halfNormSqFin2, real_inner_self_eq_norm_sq, norm_e0Fin2]; norm_num,
    fun lam₀ α β N hlam₀ _ hα1 hβ0 _ ↦ ?_⟩
  rw [show ⟪∇ halfNormSqFin2 e0Fin2, e0Fin2⟫ = 1 by
    rw [gradient_halfNormSqFin2, real_inner_self_eq_norm_sq, norm_e0Fin2]; norm_num]
  have hinc : ∀ t : ℝ, 0 < t → t * α * 1 ≤ halfNormSqFin2 (e0Fin2 + t • e0Fin2) -
      halfNormSqFin2 e0Fin2 ∧ halfNormSqFin2 e0Fin2 < halfNormSqFin2 (e0Fin2 + t • e0Fin2) :=
    fun t ht ↦ by
      rw [show e0Fin2 + t • e0Fin2 = (1 + t) • e0Fin2 by module, halfNormSqFin2_smul_e0,
        show halfNormSqFin2 e0Fin2 = 1 / 2 by simpa using halfNormSqFin2_smul_e0 1]
      exact ⟨by nlinarith [sq_pos_of_pos ht], by nlinarith [sq_pos_of_pos ht]⟩
  exact ⟨armijoBacktrackIndex_eq_of_forall_le fun k _ ↦ (hinc _ (mul_pos (pow_pos hβ0 k) hlam₀)).1,
    (hinc _ (armijoBacktrack_pos hlam₀ hβ0)).2⟩

/-- Sharpness counterexample (zero budget `N_armijo = 0`): on `(1 / 2) * ‖y‖ ^ 2`, even along
`-e₀`, `armijoBacktrackIndex = 0`, `SatisfiesArmijo` fails at `lam₀ = 3`, and `f` increases. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      f = (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧ Differentiable ℝ f ∧
      (∀ y z : EuclideanSpace ℝ (Fin 2), ‖∇ f y - ∇ f z‖ ≤ 1 * ‖y - z‖) ∧
      (1 / 4 : ℝ) < ‖∇ f x‖ ∧
      (∀ lam₀ α β : ℝ, armijoBacktrackIndex f x ((-‖∇ f x‖⁻¹) • ∇ f x)
        (-‖∇ f x‖) lam₀ α β 0 = 0) ∧
      ¬ SatisfiesArmijo (fun t : ℝ ↦ f (x + t • ((-‖∇ f x‖⁻¹) • ∇ f x))) (1 / 2)
        (armijoBacktrack f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖) 3 (1 / 2) (5 / 6) 0) ∧
      f x < f (normalizedArmijoGDStep f (1 / 4) 3 (1 / 2) (5 / 6) 0 x) := by
  refine ⟨halfNormSqFin2, e0Fin2, rfl, differentiable_halfNormSqFin2,
    lipschitz_gradient_halfNormSqFin2,
    by rw [gradient_halfNormSqFin2, norm_e0Fin2]; norm_num,
    fun lam₀ α β ↦ armijoBacktrackIndex_zero .., ?_, ?_⟩
  · intro harm
    have hq : (-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) • ∇ halfNormSqFin2 e0Fin2 = (-1 : ℝ) • e0Fin2 := by
      simpa using neg_inv_grad_smul_e0 (c := 1) one_pos
    have h0 : HasDerivAt (fun t : ℝ ↦ halfNormSqFin2 (e0Fin2 + t • ((-1 : ℝ) • e0Fin2)))
        (-1 : ℝ) 0 := by
      have hfd : HasFDerivAt halfNormSqFin2
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0Fin2)
          (e0Fin2 + (0 : ℝ) • ((-1 : ℝ) • e0Fin2)) := by
        simpa using (hasGradientAt_halfNormSqFin2 e0Fin2).hasFDerivAt
      have hc : HasDerivAt (fun t : ℝ ↦ e0Fin2 + t • ((-1 : ℝ) • e0Fin2))
          ((-1 : ℝ) • e0Fin2) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((-1 : ℝ) • e0Fin2)).const_add e0Fin2
      have hcomp := hfd.comp_hasDerivAt 0 hc
      simpa [Function.comp_def, norm_e0Fin2] using hcomp
    rw [hq, armijoBacktrack_zero, satisfiesArmijo_iff_of_hasDerivAt h0] at harm
    have harm2 := harm.2
    simp only [zero_smul, add_zero] at harm2
    have heval : halfNormSqFin2 (e0Fin2 + (3 : ℝ) • ((-1 : ℝ) • e0Fin2)) = 2 := by
      rw [show e0Fin2 + (3 : ℝ) • ((-1 : ℝ) • e0Fin2) = (-2 : ℝ) • e0Fin2 by module,
        halfNormSqFin2_smul_e0]; norm_num
    have hzero : halfNormSqFin2 e0Fin2 = 1 / 2 := by simpa using halfNormSqFin2_smul_e0 1
    linarith [harm2, heval, hzero]
  · rw [normalizedArmijoGDStep_of_lt_norm_gradient _ _ _ _ _ (by
        rw [gradient_halfNormSqFin2, norm_e0Fin2]; norm_num), armijoBacktrack_zero,
      show (-‖∇ halfNormSqFin2 e0Fin2‖⁻¹) • ∇ halfNormSqFin2 e0Fin2 = (-1 : ℝ) • e0Fin2 by
        simpa using neg_inv_grad_smul_e0 (c := 1) one_pos,
      show e0Fin2 + (3 : ℝ) • ((-1 : ℝ) • e0Fin2) = (-2 : ℝ) • e0Fin2 by module,
      halfNormSqFin2_smul_e0,
      show halfNormSqFin2 e0Fin2 = 1 / 2 by simpa using halfNormSqFin2_smul_e0 1]; norm_num

/-- Sharpness counterexample (unadjusted exponent `β ^ N_armijo`) on `(1 / 2) * ‖y‖ ^ 2` at
`N_armijo = 1`. -/
example :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      f = (fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) ∧ Differentiable ℝ f ∧
      (∀ y z : EuclideanSpace ℝ (Fin 2), ‖∇ f y - ∇ f z‖ ≤ 1 * ‖y - z‖) ∧
      (1 / 2 : ℝ) ^ 1 * (3 / 2) < 2 * (1 - (1 / 2 : ℝ)) * ‖∇ f x‖ / 1 ∧
      armijoBacktrackIndex f x ((-‖∇ f x‖⁻¹) • ∇ f x) (-‖∇ f x‖)
        (3 / 2) (1 / 2) (1 / 2) 1 = 1 := by
  refine ⟨halfNormSqFin2, e0Fin2, rfl, differentiable_halfNormSqFin2,
    lipschitz_gradient_halfNormSqFin2,
    by rw [gradient_halfNormSqFin2, norm_e0Fin2]; norm_num, ?_⟩
  have h := halfNormSqFin2_test_sub (c := 1) (t := 3 / 2) one_pos; rw [one_smul] at h
  refine armijoBacktrackIndex_eq_of_forall_le fun k hk ↦ ?_
  obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simp only [pow_zero, one_mul, h.1, h.2]; norm_num

end Witnesses
