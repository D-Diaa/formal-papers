/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.ODE.DiscreteGronwall

/-!
# Variable-Step Non-Autonomous Time Integration and WRMS Norms

This module develops variable-step non-autonomous one-step rollouts, discrete Grönwall global
stability bounds over arbitrary non-uniform meshes, unconditional increment Lipschitz regularity
for non-autonomous explicit Runge–Kutta schemes, and weighted root-mean-square (WRMS) norms with
componentwise adaptive tolerance weights. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `NumericalAnalysis.nonautoVariableRollout`: variable-step non-autonomous one-step rollout
  `y_{m+1} = Φ (θ m) (θ (m + 1) - θ m) y_m` along a time mesh `θ : ℕ → ℝ`.
- `NumericalAnalysis.nonautoLocalError`: non-autonomous one-step local truncation error
  `Φ t₀ h (v t₀) - v (t₀ + h)` along a reference trajectory `v : ℝ → E`.
- `NumericalAnalysis.HasNonautoLipschitzIncrement`: non-autonomous increment Lipschitz regularity
  `‖(Φ t h u - u) - (Φ t h v - v)‖ ≤ h * Λ * ‖u - v‖` on `[t₀, tF]`.
- `NumericalAnalysis.wrmsNorm`: weighted root-mean-square (WRMS) norm
  `√(N⁻¹ * ∑ j, (x j / w j) ^ 2)` on `Fin N → ℝ`.
- `NumericalAnalysis.wrmsWeights`: standard adaptive ODE/DAE tolerance weights
  `w_j = reltol * |y_j| + abstol_j`.

## Main results

- `NumericalAnalysis.nonautoVariableRollout_uniform_grid_succ`,
  `NumericalAnalysis.nonautoVariableRollout_const_grid`: uniform-grid and autonomous `iterate`
  specializations of `nonautoVariableRollout`.
- `NumericalAnalysis.HasNonautoLipschitzIncrement.norm_sub_le`,
  `NumericalAnalysis.HasNonautoLipschitzIncrement.mono_interval`: one-step Lipschitz continuity
  and interval monotonicity for increment-Lipschitz propagators.
- `NumericalAnalysis.norm_nonautoVariableRollout_sub_le_exp`,
  `NumericalAnalysis.norm_nonautoVariableRollout_sub_le_of_local_bound`,
  `NumericalAnalysis.norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz`,
  `NumericalAnalysis.norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz_of_zero_step`:
  variable-step discrete Grönwall global stability and uniform-horizon convergence bounds.
- `ButcherTableau.norm_explicitStagesNonauto_sub_le`,
  `ButcherTableau.norm_explicitStepNonauto_increment_sub_le`,
  `ButcherTableau.norm_explicitStepNonauto_sub_le`,
  `ButcherTableau.hasNonautoLipschitzIncrement_explicitStepNonauto`,
  `ButcherTableau.norm_nonautoVariableRollout_explicitStepNonauto_sub_le`: stage stability,
  increment Lipschitz regularity, and variable-step convergence for non-autonomous explicit
  Runge–Kutta methods.
- `ButcherTableau.forwardEulerTableau_explicitStepNonauto_eq`,
  `ButcherTableau.hasNonautoLipschitzIncrement_forwardEuler_explicitStepNonauto`,
  `ButcherTableau.heunTableau_explicitStepNonauto_eq`,
  `ButcherTableau.heunTableau_explicitStepNonauto_linear_apply`,
  `ButcherTableau.heunTableau_explicitStepNonauto_lipschitz_gt`: Forward Euler and Heun
  specializations and quadratic Lipschitz separation on scalar linear test ODEs.
- `NumericalAnalysis.wrmsNorm_nonneg`, `NumericalAnalysis.wrmsNorm_zero`,
  `NumericalAnalysis.wrmsNorm_smul`, `NumericalAnalysis.wrmsNorm_neg`,
  `NumericalAnalysis.wrmsNorm_eq_zero_iff`, `NumericalAnalysis.wrmsNorm_add_le`,
  `NumericalAnalysis.wrmsNorm_sub_le`, `NumericalAnalysis.abs_wrmsNorm_sub_wrmsNorm_le`,
  `NumericalAnalysis.wrmsNorm_le_of_forall_abs_div_le`,
  `NumericalAnalysis.abs_div_le_sqrt_mul_wrmsNorm`, `NumericalAnalysis.wrmsWeights_pos`,
  `NumericalAnalysis.wrmsNorm_wrmsWeights_le_one_of_le`: WRMS norm axioms, Cauchy–Schwarz triangle
  inequality, componentwise equivalence bounds, and adaptive tolerance-weight criteria.

## References

- E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd rev. ed., Springer Series in Computational Mathematics **8**, Springer-Verlag,
  Berlin, 1993, Chapter II (§II.1–II.4), doi:10.1007/978-3-540-78862-1, ISBN 978-3-540-56670-0.
- E. Hairer and G. Wanner, *Solving Ordinary Differential Equations II: Stiff and
  Differential-Algebraic Problems*, 2nd rev. ed., Springer Series in Computational Mathematics
  **14**, Springer-Verlag, Berlin, 1996, Chapter IV (§IV.8), doi:10.1007/978-3-642-05221-7,
  ISBN 978-3-540-60452-5.
- A. C. Hindmarsh, P. N. Brown, K. E. Grant, S. L. Lee, R. Serban, D. E. Shumaker, and
  C. S. Woodward, *SUNDIALS: Suite of Nonlinear and Differential/Algebraic Equation Solvers*,
  ACM Trans. Math. Software **31** (2005), no. 3, 363–396, doi:10.1145/1089014.1089020.
- J. C. Butcher, *Numerical Methods for Ordinary Differential Equations*, 3rd ed., Wiley,
  Chichester, 2016, Chapters 2–3, doi:10.1002/9781119121534, ISBN 978-1-119-12150-3.

## Tags

variable-step time integration, discrete Gronwall inequality, Runge-Kutta methods,
Butcher tableau, WRMS norm, adaptive tolerance weights
-/

public section

/-! ### Variable-Step Non-Autonomous One-Step Rollout and Discrete Grönwall Stability -/

namespace NumericalAnalysis

section VariableRollout
variable {E : Type*}

/-- Variable-step non-autonomous one-step rollout `y_0 = y₀`,
`y_{m+1} = Φ (θ m) (θ (m + 1) - θ m) y_m` along a time grid `θ : ℕ → ℝ`. -/
@[expose] def nonautoVariableRollout (Φ : ℝ → ℝ → E → E) (θ : ℕ → ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | m + 1 => Φ (θ m) (θ (m + 1) - θ m) (nonautoVariableRollout Φ θ y₀ m)

/-- Definitional unfolding of `nonautoVariableRollout`. -/
lemma nonautoVariableRollout_def (Φ : ℝ → ℝ → E → E) (θ : ℕ → ℝ) (y₀ : E) :
    nonautoVariableRollout Φ θ y₀ = fun m ↦ match m with
      | 0 => y₀
      | k + 1 => Φ (θ k) (θ (k + 1) - θ k) (nonautoVariableRollout Φ θ y₀ k) := by
  ext m
  cases m <;> rfl

/-- Base step `m = 0` of `nonautoVariableRollout` equals `y₀`. -/
@[simp, grind =] lemma nonautoVariableRollout_zero (Φ : ℝ → ℝ → E → E) (θ : ℕ → ℝ) (y₀ : E) :
    nonautoVariableRollout Φ θ y₀ 0 = y₀ := rfl

/-- Recursive step `m + 1` of `nonautoVariableRollout`. -/
@[simp, grind =] lemma nonautoVariableRollout_succ (Φ : ℝ → ℝ → E → E) (θ : ℕ → ℝ) (y₀ : E)
    (m : ℕ) :
    nonautoVariableRollout Φ θ y₀ (m + 1) =
      Φ (θ m) (θ (m + 1) - θ m) (nonautoVariableRollout Φ θ y₀ m) := rfl

/-- On a uniform grid `θ k = t₀ + k * h`, each step of `nonautoVariableRollout` advances by the
constant step size `h`. -/
theorem nonautoVariableRollout_uniform_grid_succ (Φ : ℝ → ℝ → E → E) (t₀ h : ℝ) (y₀ : E)
    (m : ℕ) :
    nonautoVariableRollout Φ (fun k ↦ t₀ + (k : ℝ) * h) y₀ (m + 1) =
      Φ (t₀ + (m : ℝ) * h) h (nonautoVariableRollout Φ (fun k ↦ t₀ + (k : ℝ) * h) y₀ m) := by
  rw [nonautoVariableRollout_succ]
  congr 1
  push_cast
  ring

/-- For an autonomous one-step method `fun _ ↦ Ψ` on a uniform grid `k ↦ t₀ + k * h`,
`nonautoVariableRollout` reduces to `Function.iterate` of `Ψ h`. -/
theorem nonautoVariableRollout_const_grid (Ψ : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) (m : ℕ) :
    nonautoVariableRollout (fun _ ↦ Ψ) (fun k ↦ t₀ + (k : ℝ) * h) y₀ m = (Ψ h)^[m] y₀ := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [nonautoVariableRollout_uniform_grid_succ, ih, Function.iterate_succ_apply']

end VariableRollout

section NonautoLocalError
variable {E : Type*} [AddCommGroup E]

/-- Non-autonomous one-step local truncation error `Φ t₀ h (v t₀) - v (t₀ + h)` along a
reference trajectory `v : ℝ → E`. -/
@[expose] def nonautoLocalError (Φ : ℝ → ℝ → E → E) (v : ℝ → E) (t₀ h : ℝ) : E :=
  Φ t₀ h (v t₀) - v (t₀ + h)

/-- Definitional unfolding of `nonautoLocalError`. -/
lemma nonautoLocalError_def (Φ : ℝ → ℝ → E → E) (v : ℝ → E) :
    nonautoLocalError Φ v = fun t₀ h ↦ Φ t₀ h (v t₀) - v (t₀ + h) := rfl

/-- Evaluation formula for `nonautoLocalError`. -/
@[simp, grind =] lemma nonautoLocalError_apply (Φ : ℝ → ℝ → E → E) (v : ℝ → E) (t₀ h : ℝ) :
    nonautoLocalError Φ v t₀ h = Φ t₀ h (v t₀) - v (t₀ + h) := rfl

end NonautoLocalError

section NonautoLipschitz
variable {E : Type*} [NormedAddCommGroup E]

/-- Non-autonomous one-step increment Lipschitz regularity on `[t₀, tF]` with constant `Λ`:
for all `t ∈ [t₀, tF]` and `h > 0` with `t + h ≤ tF`,
`‖(Φ t h u - u) - (Φ t h v - v)‖ ≤ h * Λ * ‖u - v‖`. -/
@[expose] def HasNonautoLipschitzIncrement (Φ : ℝ → ℝ → E → E) (t₀ tF Λ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc t₀ tF, ∀ h : ℝ, 0 < h → t + h ≤ tF →
    ∀ u v : E, ‖(Φ t h u - u) - (Φ t h v - v)‖ ≤ h * Λ * ‖u - v‖

/-- Definitional equality unfolding `HasNonautoLipschitzIncrement`. -/
lemma hasNonautoLipschitzIncrement_def (Φ : ℝ → ℝ → E → E) (t₀ tF Λ : ℝ) :
    HasNonautoLipschitzIncrement Φ t₀ tF Λ =
      (∀ t ∈ Set.Icc t₀ tF, ∀ h : ℝ, 0 < h → t + h ≤ tF →
        ∀ u v : E, ‖(Φ t h u - u) - (Φ t h v - v)‖ ≤ h * Λ * ‖u - v‖) := rfl

/-- Characterization of `HasNonautoLipschitzIncrement`. -/
lemma hasNonautoLipschitzIncrement_iff {Φ : ℝ → ℝ → E → E} {t₀ tF Λ : ℝ} :
    HasNonautoLipschitzIncrement Φ t₀ tF Λ ↔
      ∀ t ∈ Set.Icc t₀ tF, ∀ h : ℝ, 0 < h → t + h ≤ tF →
        ∀ u v : E, ‖(Φ t h u - u) - (Φ t h v - v)‖ ≤ h * Λ * ‖u - v‖ := Iff.rfl

/-- Increment Lipschitz regularity `HasNonautoLipschitzIncrement Φ t₀ tF Λ` implies one-step
Lipschitz continuity `‖Φ t h u - Φ t h v‖ ≤ (1 + h * Λ) * ‖u - v‖` for `t ∈ [t₀, tF]`,
`0 < h`, `t + h ≤ tF`. -/
theorem HasNonautoLipschitzIncrement.norm_sub_le {Φ : ℝ → ℝ → E → E} {t₀ tF Λ : ℝ}
    (hΦ : HasNonautoLipschitzIncrement Φ t₀ tF Λ) {t h : ℝ} (ht : t ∈ Set.Icc t₀ tF)
    (hh : 0 < h) (htF : t + h ≤ tF) (u v : E) :
    ‖Φ t h u - Φ t h v‖ ≤ (1 + h * Λ) * ‖u - v‖ := by
  have hsplit : Φ t h u - Φ t h v = (u - v) + ((Φ t h u - u) - (Φ t h v - v)) := by abel
  have htri : ‖Φ t h u - Φ t h v‖ ≤ ‖u - v‖ + ‖(Φ t h u - u) - (Φ t h v - v)‖ :=
    hsplit ▸ norm_add_le (u - v) ((Φ t h u - u) - (Φ t h v - v))
  have hinc := hΦ t ht h hh htF u v
  linarith

/-- Monotonicity of `HasNonautoLipschitzIncrement` under shrinking `[t₀', tF'] ⊆ [t₀, tF]`. -/
theorem HasNonautoLipschitzIncrement.mono_interval {Φ : ℝ → ℝ → E → E} {t₀ tF t₀' tF' Λ : ℝ}
    (hΦ : HasNonautoLipschitzIncrement Φ t₀ tF Λ) (ht₀ : t₀ ≤ t₀') (htF : tF' ≤ tF) :
    HasNonautoLipschitzIncrement Φ t₀' tF' Λ :=
  fun t ht h hh htF' u v ↦ hΦ t ⟨ht₀.trans ht.1, ht.2.trans htF⟩ h hh (htF'.trans htF) u v

end NonautoLipschitz

section VariableGronwall
variable {E : Type*} [NormedAddCommGroup E]

private lemma grid_mono_of_succ_le {θ : ℕ → ℝ} {M : ℕ} (hmono : ∀ m < M, θ m ≤ θ (m + 1)) :
    ∀ {a b : ℕ}, a ≤ b → b ≤ M → θ a ≤ θ b := by
  intro a b hab hbM
  induction b with
  | zero => have ha0 : a = 0 := Nat.le_zero.mp hab; subst ha0; exact le_rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hak
    · exact le_rfl
    · have hkM : k < M := hbM
      exact (ih (Nat.lt_succ_iff.mp hak) hkM.le).trans (hmono k hkM)

/-- Discrete Grönwall global stability bound for variable-step non-autonomous one-step rollouts:
on any monotone grid `θ 0 ≤ θ 1 ≤ ... ≤ θ M` with `(1 + (θ (m + 1) - θ m) * Λ)`-Lipschitz
steps (`0 ≤ Λ`),
`‖y_m - v(θ_m)‖ ≤ (‖y₀ - v(θ₀)‖ + ∑ k < m, ‖e_k‖) * exp(Λ * (θ_m - θ₀))`. -/
theorem norm_nonautoVariableRollout_sub_le_exp {Φ : ℝ → ℝ → E → E} {v : ℝ → E} {θ : ℕ → ℝ}
    {M : ℕ} {Λ : ℝ} (y₀ : E) (hΛ : 0 ≤ Λ) (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hstab : ∀ m < M, ∀ u w : E,
      ‖Φ (θ m) (θ (m + 1) - θ m) u - Φ (θ m) (θ (m + 1) - θ m) w‖ ≤
        (1 + (θ (m + 1) - θ m) * Λ) * ‖u - w‖)
    {m : ℕ} (hm : m ≤ M) :
    ‖nonautoVariableRollout Φ θ y₀ m - v (θ m)‖ ≤
      (‖y₀ - v (θ 0)‖ +
          ∑ k ∈ Finset.range m, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖) *
        Real.exp (Λ * (θ m - θ 0)) := by
  -- Step 1: Extend the error sequence, Lipschitz weights, and local errors by zero past `M`.
  let u : ℕ → ℝ := fun k ↦ if k ≤ M then ‖nonautoVariableRollout Φ θ y₀ k - v (θ k)‖ else 0
  let c : ℕ → ℝ := fun k ↦ if k < M then (θ (k + 1) - θ k) * Λ else 0
  let b : ℕ → ℝ := fun k ↦
    if k < M then ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖ else 0
  have hu0 : 0 ≤ u 0 := by simp [u]
  have hc : ∀ k ≥ 0, 0 ≤ c k := fun k _ ↦ by
    by_cases hk : k < M
    · simp only [c, ite_eq_left hk]; exact mul_nonneg (sub_nonneg.mpr (hmono k hk)) hΛ
    · simp [c, hk]
  have hb : ∀ k ≥ 0, 0 ≤ b k := fun k _ ↦ by
    by_cases hk : k < M <;> simp [b, hk]
  -- Step 2: Verify the one-step discrete Grönwall recurrence `u (k + 1) ≤ (1 + c k) * u k + b k`.
  have hu : ∀ k ≥ 0, u (k + 1) ≤ (1 + c k) * u k + b k := fun k _ ↦ by
    by_cases hk : k < M
    · have hkM : k ≤ M := hk.le
      have hk1M : k + 1 ≤ M := hk
      have hsplit : nonautoVariableRollout Φ θ y₀ (k + 1) - v (θ (k + 1)) =
          (Φ (θ k) (θ (k + 1) - θ k) (nonautoVariableRollout Φ θ y₀ k) -
            Φ (θ k) (θ (k + 1) - θ k) (v (θ k))) +
            nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k) := by
        rw [nonautoVariableRollout_succ, nonautoLocalError_apply, add_sub_cancel]; abel
      have htri := hsplit ▸ norm_add_le
        (Φ (θ k) (θ (k + 1) - θ k) (nonautoVariableRollout Φ θ y₀ k) -
          Φ (θ k) (θ (k + 1) - θ k) (v (θ k)))
        (nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k))
      simp only [u, c, b, hkM, hk1M, hk, ↓reduceIte]
      exact htri.trans (add_le_add (hstab k hk _ _) le_rfl)
    · have hk1M : ¬ k + 1 ≤ M := by omega
      have huk : 0 ≤ u k := by dsimp only [u]; split_ifs <;> simp
      simp only [u, c, b, hk1M, hk, ↓reduceIte, add_zero, one_mul]; exact huk
  -- Step 3: Apply Mathlib's discrete Grönwall bound and collapse the telescoping mesh sum.
  have hgron := discrete_gronwall hu0 hu hc hb (Nat.zero_le m)
  have hum : u m = ‖nonautoVariableRollout Φ θ y₀ m - v (θ m)‖ := by simp [u, hm]
  have hu0_eq : u 0 = ‖y₀ - v (θ 0)‖ := by simp [u]
  have hsum_b : (∑ k ∈ Finset.Ico 0 m, b k) =
      ∑ k ∈ Finset.range m, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖ := by
    rw [Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [b, (Finset.mem_range.mp hk).trans_le hm]
  have hsum_c : (∑ k ∈ Finset.Ico 0 m, c k) = Λ * (θ m - θ 0) := by
    rw [Nat.Ico_zero_eq_range]
    calc
      (∑ k ∈ Finset.range m, c k) = ∑ k ∈ Finset.range m, (θ (k + 1) - θ k) * Λ :=
        Finset.sum_congr rfl fun k hk ↦ by simp [c, (Finset.mem_range.mp hk).trans_le hm]
      _ = (∑ k ∈ Finset.range m, (θ (k + 1) - θ k)) * Λ := (Finset.sum_mul ..).symm
      _ = Λ * (θ m - θ 0) := by rw [Finset.sum_range_sub θ m, mul_comm]
  rw [hum, hu0_eq, hsum_b, hsum_c] at hgron; exact hgron

/-- Uniform-horizon global convergence bound for variable-step one-step rollouts starting at
`y₀ = v (θ 0)` when each local truncation error satisfies `‖e_k‖ ≤ (θ (k + 1) - θ k) * τ`. -/
theorem norm_nonautoVariableRollout_sub_le_of_local_bound {Φ : ℝ → ℝ → E → E} {v : ℝ → E}
    {θ : ℕ → ℝ} {M : ℕ} {Λ τ : ℝ} (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hstab : ∀ m < M, ∀ u w : E,
      ‖Φ (θ m) (θ (m + 1) - θ m) u - Φ (θ m) (θ (m + 1) - θ m) w‖ ≤
        (1 + (θ (m + 1) - θ m) * Λ) * ‖u - w‖)
    (hloc : ∀ k < M, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * τ)
    {m : ℕ} (hm : m ≤ M) :
    ‖nonautoVariableRollout Φ θ (v (θ 0)) m - v (θ m)‖ ≤
      Real.exp (Λ * (θ M - θ 0)) * (θ M - θ 0) * τ := by
  have hgron := norm_nonautoVariableRollout_sub_le_exp (v := v) (v (θ 0)) hΛ hmono hstab hm
  have hsum_loc :
      (∑ k ∈ Finset.range m, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖) ≤
        (θ m - θ 0) * τ := by
    calc
      (∑ k ∈ Finset.range m, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖)
          ≤ ∑ k ∈ Finset.range m, (θ (k + 1) - θ k) * τ :=
            Finset.sum_le_sum fun k hk ↦ hloc k ((Finset.mem_range.mp hk).trans_le hm)
      _ = (θ m - θ 0) * τ := by rw [← Finset.sum_mul, Finset.sum_range_sub θ m]
  have hm_le_M : θ m - θ 0 ≤ θ M - θ 0 :=
    sub_le_sub_right (grid_mono_of_succ_le hmono hm le_rfl) (θ 0)
  have hM_nn : 0 ≤ θ M - θ 0 :=
    sub_nonneg.mpr (grid_mono_of_succ_le hmono (Nat.zero_le M) le_rfl)
  calc
    ‖nonautoVariableRollout Φ θ (v (θ 0)) m - v (θ m)‖
        ≤ (0 + ∑ k ∈ Finset.range m, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖) *
          Real.exp (Λ * (θ m - θ 0)) := by simpa using hgron
    _ ≤ ((θ M - θ 0) * τ) * Real.exp (Λ * (θ M - θ 0)) := by
          rw [zero_add]
          exact mul_le_mul (hsum_loc.trans (mul_le_mul_of_nonneg_right hm_le_M hτ))
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm_le_M hΛ))
            (Real.exp_pos _).le (mul_nonneg hM_nn hτ)
    _ = Real.exp (Λ * (θ M - θ 0)) * (θ M - θ 0) * τ := by ring

/-- Variable-step convergence corollary driven directly by `HasNonautoLipschitzIncrement` on a
strictly increasing time grid `t₀ ≤ θ 0 < θ 1 < ... < θ M ≤ tF`. -/
theorem norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz {Φ : ℝ → ℝ → E → E}
    {v : ℝ → E} {θ : ℕ → ℝ} {M : ℕ} {t₀ tF Λ τ : ℝ}
    (hΦ : HasNonautoLipschitzIncrement Φ t₀ tF Λ) (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ)
    (ht₀ : t₀ ≤ θ 0) (htF : θ M ≤ tF) (hstrict : ∀ m < M, θ m < θ (m + 1))
    (hloc : ∀ k < M, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * τ)
    {m : ℕ} (hm : m ≤ M) :
    ‖nonautoVariableRollout Φ θ (v (θ 0)) m - v (θ m)‖ ≤
      Real.exp (Λ * (θ M - θ 0)) * (θ M - θ 0) * τ := by
  have hmono : ∀ k < M, θ k ≤ θ (k + 1) := fun k hk ↦ (hstrict k hk).le
  refine norm_nonautoVariableRollout_sub_le_of_local_bound hΛ hτ hmono (fun k hk u w ↦ ?_) hloc hm
  exact hΦ.norm_sub_le
    ⟨ht₀.trans (grid_mono_of_succ_le hmono (Nat.zero_le k) hk.le),
      (grid_mono_of_succ_le hmono hk.le le_rfl).trans htF⟩
    (sub_pos.mpr (hstrict k hk))
    (by rw [add_sub_cancel]; exact (grid_mono_of_succ_le hmono hk le_rfl).trans htF) u w

/-- Variable-step convergence corollary driven by `HasNonautoLipschitzIncrement` on a monotone
grid `t₀ ≤ θ 0 ≤ θ 1 ≤ ... ≤ θ M ≤ tF` when zero-step evaluations satisfy `Φ t 0 u = u`. -/
theorem norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz_of_zero_step {Φ : ℝ → ℝ → E → E}
    {v : ℝ → E} {θ : ℕ → ℝ} {M : ℕ} {t₀ tF Λ τ : ℝ}
    (hΦ : HasNonautoLipschitzIncrement Φ t₀ tF Λ)
    (hzero : ∀ t ∈ Set.Icc t₀ tF, ∀ u : E, Φ t 0 u = u)
    (hΛ : 0 ≤ Λ) (hτ : 0 ≤ τ) (ht₀ : t₀ ≤ θ 0) (htF : θ M ≤ tF)
    (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hloc : ∀ k < M, ‖nonautoLocalError Φ v (θ k) (θ (k + 1) - θ k)‖ ≤ (θ (k + 1) - θ k) * τ)
    {m : ℕ} (hm : m ≤ M) :
    ‖nonautoVariableRollout Φ θ (v (θ 0)) m - v (θ m)‖ ≤
      Real.exp (Λ * (θ M - θ 0)) * (θ M - θ 0) * τ := by
  refine norm_nonautoVariableRollout_sub_le_of_local_bound hΛ hτ hmono (fun k hk u w ↦ ?_) hloc hm
  have htk : θ k ∈ Set.Icc t₀ tF :=
    ⟨ht₀.trans (grid_mono_of_succ_le hmono (Nat.zero_le k) hk.le),
      (grid_mono_of_succ_le hmono hk.le le_rfl).trans htF⟩
  rcases (hmono k hk).eq_or_lt with heq | hlt
  · rw [sub_eq_zero.mpr heq.symm, hzero (θ k) htk u, hzero (θ k) htk w]; simp
  · exact hΦ.norm_sub_le htk (sub_pos.mpr hlt)
      (by rw [add_sub_cancel]; exact (grid_mono_of_succ_le hmono hk le_rfl).trans htF) u w

end VariableGronwall

end NumericalAnalysis

/-! ### Non-Autonomous Explicit Runge–Kutta Lipschitz Increment -/

namespace ButcherTableau

open NumericalAnalysis

section NonautoExplicitNormed
variable {s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional stage Lipschitz stability of `ButcherTableau.explicitStagesNonauto` at any
`(t₀, h)` when `f (t₀ + h * c_j)` is `L`-Lipschitz (`0 ≤ L`) for every stage `j : Fin s`. -/
theorem norm_explicitStagesNonauto_sub_le (T : ButcherTableau s) {f : ℝ → E → E} {L t₀ h : ℝ}
    (hL : 0 ≤ L)
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (u v : E) (i : Fin s) :
    ‖T.explicitStagesNonauto f t₀ h u i - T.explicitStagesNonauto f t₀ h v i‖ ≤
      (1 + |h| * T.rowSumNorm * L) ^ i.1 * ‖u - v‖ := by
  let α : ℝ := |h| * T.rowSumNorm * L
  have hα : 0 ≤ α := mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      ‖T.explicitStagesNonauto f t₀ h u m - T.explicitStagesNonauto f t₀ h v m‖ ≤
        (1 + α) ^ m.1 * ‖u - v‖ from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rcases Nat.eq_zero_or_pos m.1 with hm0 | hm_pos
    · rw [explicitStagesNonauto_apply, explicitStagesNonauto_apply, hm0, pow_zero, one_mul]; simp
    · -- Step 1: Write the stage difference as `(u - v)` plus `h` times a strict lower sum.
      let g : Fin s → E := fun j ↦
        if j.1 < m.1 then T.matrix m j •
          (f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h u j) -
           f (t₀ + h * T.nodes j) (T.explicitStagesNonauto f t₀ h v j))
        else 0
      have hsub_eq :
          T.explicitStagesNonauto f t₀ h u m - T.explicitStagesNonauto f t₀ h v m =
            (u - v) + h • ∑ j : Fin s, g j := by
        rw [explicitStagesNonauto_apply, explicitStagesNonauto_apply, add_sub_add_comm, ← smul_sub,
          ← Finset.sum_sub_distrib]
        congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g]
        by_cases hj : j.1 < m.1
        · simp [hj, smul_sub]
        · simp [hj]
      -- Step 2: Bound each strict lower-triangular stage summand via the induction hypothesis.
      have hterm_le : ∀ j : Fin s, ‖g j‖ ≤ |T.matrix m j| * (L * ((1 + α) ^ (m.1 - 1) * ‖u - v‖)) :=
        fun j ↦ by
          by_cases hj : j.1 < m.1
          · simp only [g, ite_eq_left hj, norm_smul, Real.norm_eq_abs]
            refine mul_le_mul_of_nonneg_left ((hf j _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
              (abs_nonneg _)
            exact (ih j.1 (hm ▸ hj) j rfl).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt hj)) (norm_nonneg _))
          · simp only [g, ite_eq_right hj, norm_zero]
            exact mul_nonneg (abs_nonneg _)
              (mul_nonneg hL (mul_nonneg (by positivity) (norm_nonneg _)))
      -- Step 3: Sum over `j < m` using `rowSumNorm` and absorb into `(1 + α) ^ m.1`.
      have hsum_le : ‖∑ j : Fin s, g j‖ ≤ T.rowSumNorm * (L * ((1 + α) ^ (m.1 - 1) * ‖u - v‖)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hterm_le j).trans ?_)
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (T.sum_abs_matrix_le_rowSumNorm m)
          (mul_nonneg hL (mul_nonneg (by positivity) (norm_nonneg _)))
      have htri := hsub_eq ▸ norm_add_le (u - v) (h • ∑ j : Fin s, g j)
      rw [norm_smul, Real.norm_eq_abs] at htri
      have hm_succ : (1 + α) ^ m.1 = (1 + α) ^ (m.1 - 1) * (1 + α) := by
        rw [← pow_succ, Nat.sub_add_cancel hm_pos]
      have hbound : ‖u - v‖ + |h| * (T.rowSumNorm * (L * ((1 + α) ^ (m.1 - 1) * ‖u - v‖))) ≤
          (1 + α) ^ m.1 * ‖u - v‖ := by
        have h1 : ‖u - v‖ ≤ (1 + α) ^ (m.1 - 1) * ‖u - v‖ :=
          le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith))
        have hmul : |h| * (T.rowSumNorm * (L * ((1 + α) ^ (m.1 - 1) * ‖u - v‖))) =
            α * ((1 + α) ^ (m.1 - 1) * ‖u - v‖) := by dsimp only [α]; ring
        rw [hm_succ, hmul]; linarith
      exact htri.trans
        ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le (abs_nonneg h))).trans hbound)

/-- Non-autonomous explicit Runge–Kutta increment Lipschitz bound for `0 < h ≤ h₀`:
`‖(Φ u - u) - (Φ v - v)‖ ≤ h * L_Ψ * ‖u - v‖`, where
`L_Ψ = T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)`. -/
theorem norm_explicitStepNonauto_increment_sub_le (T : ButcherTableau s) {f : ℝ → E → E}
    {L t₀ h h₀ : ℝ} (hL : 0 ≤ L) (hh_pos : 0 < h) (hh_le : h ≤ h₀)
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (u v : E) :
    ‖(T.explicitStepNonauto f t₀ h u - u) - (T.explicitStepNonauto f t₀ h v - v)‖ ≤
      h * (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)) * ‖u - v‖ := by
  have hdiff :
      (T.explicitStepNonauto f t₀ h u - u) - (T.explicitStepNonauto f t₀ h v - v) =
        h • ∑ i : Fin s, T.weights i •
          (f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h u i) -
           f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h v i)) := by
    rw [explicitStepNonauto_eq_add_smul, explicitStepNonauto_eq_add_smul, add_sub_cancel_left,
      add_sub_cancel_left, ← smul_sub, ← Finset.sum_sub_distrib]
    exact congrArg (h • ·) (Finset.sum_congr rfl fun i _ ↦ (smul_sub ..).symm)
  have hα_prod_nn : 0 ≤ |h| * T.rowSumNorm * L :=
    mul_nonneg (mul_nonneg (abs_nonneg h) T.rowSumNorm_nonneg) hL
  have hα_le : 1 + |h| * T.rowSumNorm * L ≤ 1 + h₀ * T.rowSumNorm * L := by
    rw [abs_of_pos hh_pos, mul_assoc h, mul_assoc h₀]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hh_le (mul_nonneg T.rowSumNorm_nonneg hL))
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
  calc
    h * ‖∑ i : Fin s, T.weights i •
        (f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h u i) -
         f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h v i))‖
        ≤ h * ∑ i : Fin s, |T.weights i| *
            ‖f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h u i) -
             f (t₀ + h * T.nodes i) (T.explicitStagesNonauto f t₀ h v i)‖ := by
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans_eq ?_) hh_pos.le
          simp [norm_smul]
    _ ≤ h * ∑ i : Fin s, |T.weights i| *
          (L * ((1 + h₀ * T.rowSumNorm * L) ^ (s - 1) * ‖u - v‖)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hh_pos.le
          refine mul_le_mul_of_nonneg_left ((hf i _ _).trans (mul_le_mul_of_nonneg_left ?_ hL))
            (abs_nonneg _)
          refine (T.norm_explicitStagesNonauto_sub_le hL hf u v i).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          exact (pow_le_pow_left₀ (by linarith) hα_le i.1).trans
            (pow_le_pow_right₀ (by linarith) (Nat.le_pred_of_lt i.2))
    _ = h * (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1)) * ‖u - v‖ := by
          rw [← Finset.sum_mul, weightNorm_def]; ring

/-- Non-autonomous explicit Runge–Kutta one-step Lipschitz bound for `0 < h ≤ h₀`:
`‖T.explicitStepNonauto f t₀ h u - T.explicitStepNonauto f t₀ h v‖ ≤ (1 + h * L_Ψ) * ‖u - v‖`.
-/
theorem norm_explicitStepNonauto_sub_le (T : ButcherTableau s) {f : ℝ → E → E} {L t₀ h h₀ : ℝ}
    (hL : 0 ≤ L) (hh_pos : 0 < h) (hh_le : h ≤ h₀)
    (hf : ∀ j : Fin s, ∀ u v : E,
      ‖f (t₀ + h * T.nodes j) u - f (t₀ + h * T.nodes j) v‖ ≤ L * ‖u - v‖)
    (u v : E) :
    ‖T.explicitStepNonauto f t₀ h u - T.explicitStepNonauto f t₀ h v‖ ≤
      (1 + h * (T.weightNorm * L * (1 + h₀ * T.rowSumNorm * L) ^ (s - 1))) * ‖u - v‖ := by
  have hsplit : T.explicitStepNonauto f t₀ h u - T.explicitStepNonauto f t₀ h v =
      (u - v) + ((T.explicitStepNonauto f t₀ h u - u) - (T.explicitStepNonauto f t₀ h v - v)) := by
    abel
  have htri := hsplit ▸ norm_add_le (u - v)
    ((T.explicitStepNonauto f t₀ h u - u) - (T.explicitStepNonauto f t₀ h v - v))
  have hinc := T.norm_explicitStepNonauto_increment_sub_le hL hh_pos hh_le hf u v
  linarith

/-- Global `HasNonautoLipschitzIncrement` regularity of `T.explicitStepNonauto f` on `[θ₀, θF]`
for any `L`-Lipschitz vector field `f` (`0 ≤ L`) and arbitrary endpoints `θ₀ θF : ℝ` (vacuous
when `θF < θ₀`). -/
theorem hasNonautoLipschitzIncrement_explicitStepNonauto (T : ButcherTableau s) {f : ℝ → E → E}
    {L : ℝ} (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L)
    (θ₀ θF : ℝ) :
    HasNonautoLipschitzIncrement (T.explicitStepNonauto f) θ₀ θF
      (T.weightNorm * L * (1 + (θF - θ₀) * T.rowSumNorm * L) ^ (s - 1)) := by
  intro t ht h hh htF u v
  exact T.norm_explicitStepNonauto_increment_sub_le hL hh (by linarith [ht.1, htF])
    (fun j _ _ ↦ hf _ _ _) u v

/-- Variable-step global convergence bound for `nonautoVariableRollout (T.explicitStepNonauto f)`
over any monotone grid `θ₀ ≤ θ 0 ≤ ... ≤ θ M ≤ θF`. -/
theorem norm_nonautoVariableRollout_explicitStepNonauto_sub_le (T : ButcherTableau s)
    {f : ℝ → E → E} {v : ℝ → E} {θ : ℕ → ℝ} {M : ℕ} {L θ₀ θF τ : ℝ}
    (hf : ∀ t : ℝ, ∀ u w : E, ‖f t u - f t w‖ ≤ L * ‖u - w‖) (hL : 0 ≤ L) (hτ : 0 ≤ τ)
    (ht₀ : θ₀ ≤ θ 0) (htF : θ M ≤ θF) (hmono : ∀ m < M, θ m ≤ θ (m + 1))
    (hloc : ∀ k < M,
      ‖nonautoLocalError (T.explicitStepNonauto f) v (θ k) (θ (k + 1) - θ k)‖ ≤
        (θ (k + 1) - θ k) * τ)
    {m : ℕ} (hm : m ≤ M) :
    let L_Ψ : ℝ := T.weightNorm * L * (1 + (θF - θ₀) * T.rowSumNorm * L) ^ (s - 1)
    ‖nonautoVariableRollout (T.explicitStepNonauto f) θ (v (θ 0)) m - v (θ m)‖ ≤
      Real.exp (L_Ψ * (θ M - θ 0)) * (θ M - θ 0) * τ := by
  intro L_Ψ
  have hθ_nn : 0 ≤ θF - θ₀ := sub_nonneg.mpr
    ((ht₀.trans (grid_mono_of_succ_le hmono (Nat.zero_le M) le_rfl)).trans htF)
  have hLΨ : 0 ≤ L_Ψ := mul_nonneg (mul_nonneg T.weightNorm_nonneg hL)
    (pow_nonneg (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hθ_nn T.rowSumNorm_nonneg) hL))
      (s - 1))
  exact norm_nonautoVariableRollout_sub_le_of_hasNonautoLipschitz_of_zero_step
    (T.hasNonautoLipschitzIncrement_explicitStepNonauto hf hL θ₀ θF)
    (fun t _ u ↦ T.explicitStepNonauto_zero_step f t u) hLΨ hτ ht₀ htF hmono hloc hm

end NonautoExplicitNormed

section CanonicalNonautoMethods

/-- Closed-form evaluation of `forwardEulerTableau.explicitStepNonauto f t₀ h y₀` over any real
module `E`. -/
theorem forwardEulerTableau_explicitStepNonauto_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    forwardEulerTableau.explicitStepNonauto f t₀ h y₀ = y₀ + h • f t₀ y₀ := by
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_one]
  simp only [Fin.isValue, forwardEulerTableau_weights_apply, forwardEulerTableau_nodes_apply,
    ButcherTableau.explicitStagesNonauto_zero, mul_zero, add_zero, one_smul]

/-- For Forward Euler, `HasNonautoLipschitzIncrement` simplifies directly to the Lipschitz
constant `L` of `f`. -/
theorem hasNonautoLipschitzIncrement_forwardEuler_explicitStepNonauto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {L : ℝ}
    (hf : ∀ t : ℝ, ∀ u v : E, ‖f t u - f t v‖ ≤ L * ‖u - v‖) (hL : 0 ≤ L) (θ₀ θF : ℝ) :
    HasNonautoLipschitzIncrement (forwardEulerTableau.explicitStepNonauto f) θ₀ θF L := by
  simpa using forwardEulerTableau.hasNonautoLipschitzIncrement_explicitStepNonauto hf hL θ₀ θF

/-- Closed-form evaluation of `heunTableau.explicitStepNonauto f t₀ h y₀` over any real module `E`:
`y₀ + (h / 2) • (f t₀ y₀ + f (t₀ + h) (y₀ + h • f t₀ y₀))`. -/
theorem heunTableau_explicitStepNonauto_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (f : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    heunTableau.explicitStepNonauto f t₀ h y₀ =
      y₀ + (h / 2) • (f t₀ y₀ + f (t₀ + h) (y₀ + h • f t₀ y₀)) := by
  have h1 : heunTableau.explicitStagesNonauto f t₀ h y₀ 1 = y₀ + h • f t₀ y₀ := by
    rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]; simp
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_two]
  simp only [Fin.isValue, heunTableau_weights_apply, heunTableau_nodes_zero,
    heunTableau_nodes_one, ButcherTableau.explicitStagesNonauto_zero, h1, mul_zero, add_zero,
    mul_one, ← smul_add, smul_smul]
  rw [show h * (1 / 2 : ℝ) = h / 2 by ring]

/-- Sharp scalar linear-ODE evaluation for `heunTableau.explicitStepNonauto`: for
`f := fun _ (x : ℝ) ↦ L * x`, the step difference is `(1 + h * L + h ^ 2 * L ^ 2 / 2) * (u - v)`.
-/
theorem heunTableau_explicitStepNonauto_linear_apply (L t₀ h u v : ℝ) :
    heunTableau.explicitStepNonauto (fun _ (x : ℝ) ↦ L * x) t₀ h u -
        heunTableau.explicitStepNonauto (fun _ (x : ℝ) ↦ L * x) t₀ h v =
      (1 + h * L + h ^ 2 * L ^ 2 / 2) * (u - v) := by
  rw [heunTableau_explicitStepNonauto_eq, heunTableau_explicitStepNonauto_eq]
  simp only [smul_eq_mul]; ring

/-- Separation and sharpness witness for explicit RK2 (`heunTableau`): for every `0 < h` and
`0 < L`, the Lipschitz amplification of `heunTableau.explicitStepNonauto` on `fun _ x ↦ L * x`
strictly exceeds the Euler linear bound `1 + h * L`. -/
theorem heunTableau_explicitStepNonauto_lipschitz_gt {L h : ℝ} (hh : 0 < h) (hL : 0 < L)
    (t₀ : ℝ) :
    1 + h * L <
      ‖heunTableau.explicitStepNonauto (fun _ (x : ℝ) ↦ L * x) t₀ h 1 -
        heunTableau.explicitStepNonauto (fun _ (x : ℝ) ↦ L * x) t₀ h 0‖ := by
  rw [heunTableau_explicitStepNonauto_linear_apply, sub_zero, mul_one, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith [show 0 < h ^ 2 * L ^ 2 / 2 by positivity]

end CanonicalNonautoMethods

end ButcherTableau

/-! ### Weighted Root-Mean-Square (WRMS) Norm -/

namespace NumericalAnalysis

section WRMS

/-- Weighted root-mean-square (WRMS) norm on `Fin N → ℝ` with component weights `w`:
`‖x‖_WRMS = √(N⁻¹ * ∑ j, (x j / w j) ^ 2)` (returning `0` for `N = 0` or `w j = 0`). -/
@[expose] noncomputable def wrmsNorm {N : ℕ} (w x : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2)

/-- Definitional unfolding of `wrmsNorm`. -/
lemma wrmsNorm_def {N : ℕ} (w x : Fin N → ℝ) :
    wrmsNorm w x = Real.sqrt ((N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2) := rfl

/-- The WRMS norm is always non-negative. -/
theorem wrmsNorm_nonneg {N : ℕ} (w x : Fin N → ℝ) : 0 ≤ wrmsNorm w x :=
  Real.sqrt_nonneg _

/-- The WRMS norm of the zero vector is `0`. -/
@[simp, grind =] lemma wrmsNorm_zero {N : ℕ} (w : Fin N → ℝ) : wrmsNorm w 0 = 0 := by
  simp [wrmsNorm_def]

/-- Positive homogeneity of the WRMS norm under scalar multiplication:
`wrmsNorm w (c • x) = |c| * wrmsNorm w x`. -/
theorem wrmsNorm_smul {N : ℕ} (w : Fin N → ℝ) (c : ℝ) (x : Fin N → ℝ) :
    wrmsNorm w (c • x) = |c| * wrmsNorm w x := by
  rw [wrmsNorm_def, wrmsNorm_def]
  have hterm : ∀ j : Fin N, ((c • x) j / w j) ^ 2 = c ^ 2 * (x j / w j) ^ 2 := fun j ↦ by
    rw [Pi.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow]
  have hsum : (N : ℝ)⁻¹ * ∑ j : Fin N, ((c • x) j / w j) ^ 2 =
      c ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2) := by
    simp_rw [hterm, ← Finset.mul_sum]; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Symmetry of the WRMS norm under negation: `wrmsNorm w (-x) = wrmsNorm w x`. -/
theorem wrmsNorm_neg {N : ℕ} (w x : Fin N → ℝ) : wrmsNorm w (-x) = wrmsNorm w x := by
  have hneg : -x = (-1 : ℝ) • x := by ext j; simp
  rw [hneg, wrmsNorm_smul, abs_neg, abs_one, one_mul]

/-- Definiteness of `wrmsNorm w` when `0 < N` and all weights are nonzero:
`wrmsNorm w x = 0 ↔ x = 0`. -/
theorem wrmsNorm_eq_zero_iff {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw : ∀ j : Fin N, w j ≠ 0)
    (x : Fin N → ℝ) : wrmsNorm w x = 0 ↔ x = 0 := by
  have hrad_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
  rw [wrmsNorm_def, Real.sqrt_eq_zero hrad_nn, mul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')),
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _), funext_iff]
  simp [hw]

/-- Triangle inequality for `wrmsNorm`: for any dimension `N : ℕ` and any weight and state vectors
`w x y : Fin N → ℝ`, `wrmsNorm w (x + y) ≤ wrmsNorm w x + wrmsNorm w y`. -/
theorem wrmsNorm_add_le {N : ℕ} (w x y : Fin N → ℝ) :
    wrmsNorm w (x + y) ≤ wrmsNorm w x + wrmsNorm w y := by
  -- Step 1: Apply Cauchy–Schwarz to the weighted coordinate vectors `a` and `b`.
  let a : Fin N → ℝ := fun j ↦ x j / w j
  let b : Fin N → ℝ := fun j ↦ y j / w j
  let SA : ℝ := ∑ j : Fin N, a j ^ 2
  let SB : ℝ := ∑ j : Fin N, b j ^ 2
  have hSA : 0 ≤ SA := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hSB : 0 ≤ SB := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hcs_sq : (∑ j : Fin N, a j * b j) ^ 2 ≤ (Real.sqrt SA * Real.sqrt SB) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hSA, Real.sq_sqrt hSB]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  have hcs : ∑ j : Fin N, a j * b j ≤ Real.sqrt SA * Real.sqrt SB :=
    (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  -- Step 2: Expand `∑ (a_j + b_j) ^ 2` and bound it by `(√SA + √SB) ^ 2`.
  have hsum_le : ∑ j : Fin N, ((x + y) j / w j) ^ 2 ≤ (Real.sqrt SA + Real.sqrt SB) ^ 2 := by
    have hterm : ∀ j : Fin N, ((x + y) j / w j) ^ 2 = a j ^ 2 + 2 * (a j * b j) + b j ^ 2 :=
      fun j ↦ by dsimp only [a, b]; rw [Pi.add_apply, add_div]; ring
    have hsplit : ∑ j : Fin N, ((x + y) j / w j) ^ 2 = SA + 2 * (∑ j : Fin N, a j * b j) + SB := by
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    have hsq_rhs : (Real.sqrt SA + Real.sqrt SB) ^ 2 =
        SA + 2 * (Real.sqrt SA * Real.sqrt SB) + SB := by
      rw [add_sq, Real.sq_sqrt hSA, Real.sq_sqrt hSB]; ring
    linarith
  -- Step 3: Rescale by `N⁻¹` and take square roots.
  have hN_nn : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg N)
  have hrhs_nn : 0 ≤ Real.sqrt (N : ℝ)⁻¹ * (Real.sqrt SA + Real.sqrt SB) :=
    mul_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hrad_le : (N : ℝ)⁻¹ * ∑ j : Fin N, ((x + y) j / w j) ^ 2 ≤
      (Real.sqrt (N : ℝ)⁻¹ * (Real.sqrt SA + Real.sqrt SB)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hN_nn]; exact mul_le_mul_of_nonneg_left hsum_le hN_nn
  have hw_eq : wrmsNorm w x + wrmsNorm w y =
      Real.sqrt (N : ℝ)⁻¹ * (Real.sqrt SA + Real.sqrt SB) := by
    rw [wrmsNorm_def, wrmsNorm_def, Real.sqrt_mul hN_nn, Real.sqrt_mul hN_nn, ← mul_add]
  have hsqrt_le : wrmsNorm w (x + y) ≤ Real.sqrt (N : ℝ)⁻¹ * (Real.sqrt SA + Real.sqrt SB) := by
    rw [wrmsNorm_def, ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hrad_le
  exact hsqrt_le.trans_eq hw_eq.symm

/-- Difference triangle inequality for `wrmsNorm`. -/
theorem wrmsNorm_sub_le {N : ℕ} (w x y : Fin N → ℝ) :
    wrmsNorm w (x - y) ≤ wrmsNorm w x + wrmsNorm w y := by
  rw [sub_eq_add_neg]; exact (wrmsNorm_add_le w x (-y)).trans_eq (by rw [wrmsNorm_neg])

/-- Reverse triangle inequality for `wrmsNorm`. -/
theorem abs_wrmsNorm_sub_wrmsNorm_le {N : ℕ} (w x y : Fin N → ℝ) :
    |wrmsNorm w x - wrmsNorm w y| ≤ wrmsNorm w (x - y) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have htri : wrmsNorm w x ≤ wrmsNorm w (x - y) + wrmsNorm w y := by
      simpa only [sub_add_cancel] using wrmsNorm_add_le w (x - y) y
    linarith
  · have htri : wrmsNorm w y ≤ wrmsNorm w (y - x) + wrmsNorm w x := by
      simpa only [sub_add_cancel] using wrmsNorm_add_le w (y - x) x
    have hsym : wrmsNorm w (y - x) = wrmsNorm w (x - y) := by rw [← neg_sub x y, wrmsNorm_neg]
    linarith

/-- Componentwise sup-bound implies WRMS bound: if `|x j / w j| ≤ M` (`0 ≤ M`) for all
`j : Fin N`, then `wrmsNorm w x ≤ M`. -/
theorem wrmsNorm_le_of_forall_abs_div_le {N : ℕ} (w x : Fin N → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hx : ∀ j : Fin N, |x j / w j| ≤ M) : wrmsNorm w x ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [wrmsNorm_def]; simpa using hM
  · have hsum : (∑ j : Fin N, (x j / w j) ^ 2) ≤ (N : ℝ) * M ^ 2 := by
      have hle : (∑ j : Fin N, (x j / w j) ^ 2) ≤ ∑ _j : Fin N, M ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs (x j / w j)]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
      simpa [nsmul_eq_mul] using hle
    have hrad : (N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2 ≤ M ^ 2 := by
      calc
        (N : ℝ)⁻¹ * ∑ j : Fin N, (x j / w j) ^ 2 ≤ (N : ℝ)⁻¹ * ((N : ℝ) * M ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
        _ = M ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    rw [wrmsNorm_def, ← Real.sqrt_sq hM]; exact Real.sqrt_le_sqrt hrad

/-- Componentwise bound from WRMS norm (`0 < N`): `|x j / w j| ≤ √N * wrmsNorm w x`. -/
theorem abs_div_le_sqrt_mul_wrmsNorm {N : ℕ} (hN : 0 < N) (w x : Fin N → ℝ) (j : Fin N) :
    |x j / w j| ≤ Real.sqrt N * wrmsNorm w x := by
  have hsq : (x j / w j) ^ 2 ≤ (N : ℝ) * ((N : ℝ)⁻¹ * ∑ k : Fin N, (x k / w k) ^ 2) := by
    rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_mul]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (x k / w k)) (Finset.mem_univ j)
  rw [wrmsNorm_def, ← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.le_sqrt_of_sq_le (by simpa [sq_abs] using hsq)

/-- Standard adaptive ODE/DAE component weights `w_j = reltol * |y_j| + abstol_j`. -/
@[expose] def wrmsWeights {N : ℕ} (reltol : ℝ) (abstol y : Fin N → ℝ) (j : Fin N) : ℝ :=
  reltol * |y j| + abstol j

/-- Definitional unfolding of `wrmsWeights`. -/
lemma wrmsWeights_def {N : ℕ} (reltol : ℝ) (abstol y : Fin N → ℝ) :
    wrmsWeights reltol abstol y = fun j ↦ reltol * |y j| + abstol j := rfl

/-- Evaluation formula for `wrmsWeights`. -/
@[simp, grind =] lemma wrmsWeights_apply {N : ℕ} (reltol : ℝ) (abstol y : Fin N → ℝ) (j : Fin N) :
    wrmsWeights reltol abstol y j = reltol * |y j| + abstol j := rfl

/-- Whenever `0 ≤ reltol` and `0 < abstol j` for every `j`, every adaptive weight
`wrmsWeights reltol abstol y j` is strictly positive. -/
theorem wrmsWeights_pos {N : ℕ} {reltol : ℝ} {abstol y : Fin N → ℝ}
    (hrel : 0 ≤ reltol) (habs : ∀ j : Fin N, 0 < abstol j) (j : Fin N) :
    0 < wrmsWeights reltol abstol y j :=
  add_pos_of_nonneg_of_pos (mul_nonneg hrel (abs_nonneg (y j))) (habs j)

/-- Whenever `0 ≤ reltol`, `0 < abstol j`, and `|e_j| ≤ reltol * |y_j| + abstol_j` componentwise,
the WRMS norm satisfies `wrmsNorm (wrmsWeights reltol abstol y) e ≤ 1`. -/
theorem wrmsNorm_wrmsWeights_le_one_of_le {N : ℕ} {reltol : ℝ} {abstol y e : Fin N → ℝ}
    (hrel : 0 ≤ reltol) (habs : ∀ j : Fin N, 0 < abstol j)
    (he : ∀ j : Fin N, |e j| ≤ wrmsWeights reltol abstol y j) :
    wrmsNorm (wrmsWeights reltol abstol y) e ≤ 1 := by
  refine wrmsNorm_le_of_forall_abs_div_le (wrmsWeights reltol abstol y) e zero_le_one fun j ↦ ?_
  have hw_pos := wrmsWeights_pos (y := y) hrel habs j
  rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]; exact he j

end WRMS

section WRMSWitnesses

/-- Concrete normalization witness: on `Fin 2 → ℝ`, `wrmsNorm (fun _ ↦ 1) (fun _ ↦ 1) = 1`. -/
theorem wrmsNorm_finTwo_ones : wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 := by
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num

/-- Concrete scaled basis witness on `Fin 2 → ℝ`:
`wrmsNorm (fun _ ↦ 2) ![2, 0] = √(1 / 2)`. -/
theorem wrmsNorm_finTwo_scale_basis :
    wrmsNorm (fun _ : Fin 2 ↦ (2 : ℝ)) ![2, 0] = Real.sqrt (1 / 2) := by
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num

/-- Positive non-degeneracy witness on `Fin 2 → ℝ`: `0 < wrmsNorm (fun _ ↦ 1) ![1, 0]`. -/
theorem wrmsNorm_finTwo_basis_pos : 0 < wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 0] := by
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num

/-- Strict separation from the sup norm on `Fin 2 → ℝ`: `wrmsNorm (fun _ ↦ 1) ![1, 0] < 1`. -/
theorem wrmsNorm_finTwo_basis_lt_one : wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 0] < 1 := by
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num
  exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by norm_num))

/-- Totalized zero-weight witness on `Fin 2 → ℝ`: `wrmsNorm 0 ![1, 1] = 0`. -/
theorem wrmsNorm_finTwo_zero_weight : wrmsNorm (0 : Fin 2 → ℝ) ![1, 1] = 0 := by
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num

/-- Strict triangle-inequality witness on `Fin 2 → ℝ`:
`wrmsNorm (fun _ ↦ 1) (![1, 0] + ![0, 1]) <`
`wrmsNorm (fun _ ↦ 1) ![1, 0] + wrmsNorm (fun _ ↦ 1) ![0, 1]`. -/
theorem wrmsNorm_finTwo_strict_triangle :
    wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) (![1, 0] + ![0, 1]) <
      wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 0] +
        wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![0, 1] := by
  have hL : wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) (![1, 0] + ![0, 1]) = 1 := by
    rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num
  have h1 : wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 0] = Real.sqrt (1 / 2) := by
    rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num
  have h2 : wrmsNorm (fun _ : Fin 2 ↦ (1 : ℝ)) ![0, 1] = Real.sqrt (1 / 2) := by
    rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num
  have hgt : (1 / 2 : ℝ) < Real.sqrt (1 / 2) := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hL, h1, h2]; linarith

/-- Concrete positive tolerance-weight witness on `Fin 2 → ℝ` for `reltol = 1 / 10`,
`abstol = ![1, 2]`, `y = ![10, -5]`, and error `e = ![2, 5 / 2]`. -/
theorem wrmsWeights_finTwo_witness :
    (∀ j : Fin 2, 0 < wrmsWeights (1 / 10) ![1, 2] ![10, -5] j) ∧
      wrmsNorm (wrmsWeights (1 / 10) ![1, 2] ![10, -5]) ![2, 5 / 2] = 1 := by
  refine ⟨fun j ↦ wrmsWeights_pos (by norm_num) (fun k ↦ by fin_cases k <;> norm_num) j, ?_⟩
  rw [wrmsNorm_def, Fin.sum_univ_two]; norm_num

end WRMSWitnesses

end NumericalAnalysis
