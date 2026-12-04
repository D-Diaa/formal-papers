/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SobolevSymmetrization.MoserTrudinger

import PaperLib.Analysis.SobolevSymmetrization.RadialPLaplacian
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The Critical Moser–Trudinger Inequality and Truncated Exponential Estimates in `W^{1,n}_0(Ω)`

This module establishes the **critical** (`β = moserCritExp n = α_n`) Moser–Trudinger inequality
in `W^{1,n}_0(Ω)` on bounded open domains `Ω ⊆ ℝⁿ` (`2 ≤ n`) **under standard Lean axioms** via
Schwarz symmetrization (`PolyaSzego`), 1D Hölder decomposition on radial Lipschitz profiles, and
Fatou's lemma, together with the truncated exponential series `truncatedMoserExp` and its
superhomogeneity and critical energy-scaled integral estimates:

1. **Truncated Moser exponential**:
   `truncatedMoserExp n α y = exp(α |y|^{n/(n-1)}) - ∑_{k=0}^{n-2} (α |y|^{n/(n-1)})^k / k!`,
   with nonnegativity, `≤ exp`, monotone dependence on `|y|` and `α`, power-series representation,
   single-term lower bounds `x^m / m! ≤ truncatedMoserExp`, and superhomogeneity
   `truncatedMoserExp n α y ≤ c^n · truncatedMoserExp n α (y / c)` for `0 < c ≤ 1`.
2. **Critical 1D radial estimate**: for radial Lipschitz profiles `g` on `[0, R]` with `g(R) = 0`
   and `ω_{n-1} ∫_0^R |g'(r)|^n r^{n-1} dr ≤ 1`, splitting `{r ∈ (0, R) | -λ ≤ α_n g(r)^q -
   n log(R/r)}` at `n log(R/r) = 2(n-1)λ` and applying Hölder on `(r₂, R]` and `(r₁, r₂]` plus
   Bernoulli's inequality bounds the logarithmic measure of each layer `λ = k + 1` linearly in `λ`,
   yielding `∫_{B_R} exp(α_n g(|x|)^{n/(n-1)}) dx ≤ moserCriticalConstant n · |B_R|`.
3. **Critical Moser–Trudinger inequality on `W^{1,n}_0(Ω)`**: for bounded open `Ω ⊆ ℝⁿ`
   (`2 ≤ n`) and `u ∈ W^{1,n}_0(Ω)` with `‖∇ u‖_{L^n(Ω)} ≤ M` (`M > 0`),
   `∫_Ω exp(α_n (|u| / M)^{n/(n-1)}) ≤ moserCriticalConstant n · |Ω|` (in `∫⁻`, `IntegrableOn`,
   and `∫` forms).
4. **Energy-scaled truncated exponential bound**: for `u ∈ W^{1,n}_0(Ω)` with `‖∇ u‖_{L^n(Ω)} ≤ 1`,
   `∫_Ω truncatedMoserExp n (α_n) u ≤ moserCriticalConstant n · |Ω| · ∫_Ω ‖∇ u‖^n`.

## Main declarations

* `SobolevSymmetrization.truncatedMoserExp`, `SobolevSymmetrization.truncatedMoserExp_nonneg`,
  `SobolevSymmetrization.truncatedMoserExp_le_exp`,
  `SobolevSymmetrization.truncatedMoserExp_mono_abs`,
  `SobolevSymmetrization.truncatedMoserExp_mono_alpha`,
  `SobolevSymmetrization.truncatedMoserExp_eq_tsum`,
  `SobolevSymmetrization.truncatedMoserExp_le_pow_mul_div`,
  `SobolevSymmetrization.inv_mul_truncatedMoserExp_le_div`,
  `SobolevSymmetrization.rpow_div_factorial_le_truncatedMoserExp`.
* `SobolevSymmetrization.moserCriticalConstant`, `SobolevSymmetrization.moserCriticalConstant_pos`.
* `SobolevSymmetrization.setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le`,
  `SobolevSymmetrization.integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le`,
  `SobolevSymmetrization.setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le`,
  `SobolevSymmetrization.setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le_one`,
  `SobolevSymmetrization.integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le_one`,
  `SobolevSymmetrization.setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le_one`,
  `SobolevSymmetrization.integrableOn_truncatedMoserExp_critical_of_norm_gradient_le_one`,
  `SobolevSymmetrization.setIntegral_truncatedMoserExp_critical_le`.
-/

public section

noncomputable section

namespace SobolevSymmetrization

open Bornology Filter TauCeti _root_.MeasureTheory Metric Set TopologicalSpace Topology
open scoped Distributions ENNReal NNReal

/-! ### 1. Truncated Moser Exponential and Power-Series Estimates -/

section TruncatedMoserExp

/-- Truncated Moser–Trudinger exponential
`exp(α |y|^{n/(n-1)}) - ∑_{k=0}^{n-2} (α |y|^{n/(n-1)})^k / k!`. -/
def truncatedMoserExp (n : ℕ) (α y : ℝ) : ℝ :=
  Real.exp (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) -
    ∑ k ∈ Finset.range (n - 1),
      (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ k / (k.factorial : ℝ)

/-- Definitional formula for `truncatedMoserExp`. -/
theorem truncatedMoserExp_def (n : ℕ) (α y : ℝ) :
    truncatedMoserExp n α y =
      Real.exp (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) -
        ∑ k ∈ Finset.range (n - 1),
          (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ k / (k.factorial : ℝ) := by
  rfl

/-- `truncatedMoserExp` vanishes at `y = 0` for `2 ≤ n`. -/
@[simp, grind =]
theorem truncatedMoserExp_zero {n : ℕ} (hn : 2 ≤ n) (α : ℝ) :
    truncatedMoserExp n α 0 = 0 := by
  have hq : (n : ℝ) / ((n : ℝ) - 1) ≠ 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact div_ne_zero hn_pos.ne' hn1_pos.ne'
  rw [truncatedMoserExp_def, abs_zero, Real.zero_rpow hq, mul_zero, Real.exp_zero]
  have hr : 0 < n - 1 := by omega
  rw [Finset.sum_range_eq_add_Ico _ hr]
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, div_one]
  have hzero : ∑ k ∈ Finset.Ico 1 (n - 1), (0 : ℝ) ^ k / (k.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Finset.mem_Ico] at hk
      rw [zero_pow (by omega), zero_div]
  rw [hzero, add_zero, sub_self]

/-- `truncatedMoserExp` is even in `y`. -/
@[simp, grind =]
theorem truncatedMoserExp_neg (n : ℕ) (α y : ℝ) :
    truncatedMoserExp n α (-y) = truncatedMoserExp n α y := by
  simp [truncatedMoserExp_def]

private theorem sum_range_div_factorial_add_tsum {m : ℕ} {x : ℝ} :
    Real.exp x - ∑ k ∈ Finset.range m, x ^ k / (k.factorial : ℝ) =
      ∑' k : ℕ, x ^ (k + m) / ((k + m).factorial : ℝ) := by
  have hs : Summable (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).congr fun k ↦ by
      rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  have hsum : Real.exp x = ∑' k : ℕ, x ^ k / (k.factorial : ℝ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  rw [hsum, ← hs.sum_add_tsum_nat_add m, add_comm, add_sub_cancel_right]

/-- Power-series tail representation of `truncatedMoserExp`. -/
theorem truncatedMoserExp_eq_tsum (n : ℕ) (α y : ℝ) :
    truncatedMoserExp n α y =
      ∑' k : ℕ,
        (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ (k + (n - 1)) /
          (((k + (n - 1)).factorial : ℕ) : ℝ) := by
  rw [truncatedMoserExp_def]
  exact sum_range_div_factorial_add_tsum

private theorem summable_tail_exp (m : ℕ) (x : ℝ) :
    Summable (fun k : ℕ ↦ x ^ (k + m) / ((k + m).factorial : ℝ)) := by
  have hs : Summable (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) :=
    (NormedSpace.expSeries_summable' (𝕂 := ℝ) x).congr fun k ↦ by
      rw [smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact (summable_nat_add_iff m).2 hs

/-- For `α ≥ 0`, `truncatedMoserExp n α y` is nonnegative. -/
theorem truncatedMoserExp_nonneg {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (y : ℝ) :
    0 ≤ truncatedMoserExp n α y := by
  rw [truncatedMoserExp_def]
  exact sub_nonneg.2 (Real.sum_le_exp_of_nonneg
    (mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y) _)) (n - 1))

/-- For `α ≥ 0`, `truncatedMoserExp n α y ≤ exp(α |y|^{n/(n-1)})`. -/
theorem truncatedMoserExp_le_exp {n : ℕ} {α : ℝ} (hα : 0 ≤ α) (y : ℝ) :
    truncatedMoserExp n α y ≤ Real.exp (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
  rw [truncatedMoserExp_def]
  refine sub_le_self _ (Finset.sum_nonneg fun k _ ↦ ?_)
  exact div_nonneg (pow_nonneg (mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y) _)) k)
    (Nat.cast_nonneg _)

/-- Monotonicity of `truncatedMoserExp n α y` in `|y|` for `n ≥ 2` and `α ≥ 0`. -/
theorem truncatedMoserExp_mono_abs {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 ≤ α) {y₁ y₂ : ℝ}
    (hy : |y₁| ≤ |y₂|) :
    truncatedMoserExp n α y₁ ≤ truncatedMoserExp n α y₂ := by
  rw [truncatedMoserExp_eq_tsum, truncatedMoserExp_eq_tsum]
  have hq : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact div_nonneg hn_pos.le hn1_pos.le
  have harg : α * |y₁| ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤ α * |y₂| ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg y₁) hy hq) hα
  have harg_nn : 0 ≤ α * |y₁| ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
    mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y₁) _)
  refine (summable_tail_exp (n - 1) _).tsum_le_tsum (fun k ↦ ?_) (summable_tail_exp (n - 1) _)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ harg_nn harg _) (Nat.cast_nonneg _)

/-- Monotonicity of `truncatedMoserExp n α y` in `α` for `0 ≤ α₁ ≤ α₂`. -/
theorem truncatedMoserExp_mono_alpha (n : ℕ) {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) (y : ℝ) :
    truncatedMoserExp n α₁ y ≤ truncatedMoserExp n α₂ y := by
  rw [truncatedMoserExp_eq_tsum, truncatedMoserExp_eq_tsum]
  have hy_nn : 0 ≤ |y| ^ ((n : ℝ) / ((n : ℝ) - 1)) := Real.rpow_nonneg (abs_nonneg y) _
  have harg : α₁ * |y| ^ ((n : ℝ) / ((n : ℝ) - 1)) ≤ α₂ * |y| ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_right hα hy_nn
  refine (summable_tail_exp (n - 1) _).tsum_le_tsum (fun k ↦ ?_) (summable_tail_exp (n - 1) _)
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hα₁ hy_nn) harg _)
    (Nat.cast_nonneg _)

/-- Single-term Taylor lower bound for `truncatedMoserExp`: for `m ≥ n - 1` and `α ≥ 0`,
`(α |y|^{n/(n-1)})^m / m! ≤ truncatedMoserExp n α y`. -/
theorem rpow_div_factorial_le_truncatedMoserExp {n m : ℕ} (hm : n - 1 ≤ m) {α : ℝ} (hα : 0 ≤ α)
    (y : ℝ) :
    (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ m / (m.factorial : ℝ) ≤ truncatedMoserExp n α y := by
  rw [truncatedMoserExp_eq_tsum]
  have hs := summable_tail_exp (n - 1) (α * |y| ^ ((n : ℝ) / ((n : ℝ) - 1)))
  have hle := hs.le_tsum (m - (n - 1)) fun k _ ↦
    div_nonneg (pow_nonneg (mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y) _)) _)
      (Nat.cast_nonneg _)
  simpa [Nat.sub_add_cancel hm] using hle

/-- Superhomogeneity of `truncatedMoserExp` (`0 < c ≤ 1`, `2 ≤ n`):
`truncatedMoserExp n α y ≤ c ^ n * truncatedMoserExp n α (y / c)`. -/
theorem truncatedMoserExp_le_pow_mul_div {n : ℕ} (hn : 2 ≤ n) {α c : ℝ} (hα : 0 ≤ α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (y : ℝ) :
    truncatedMoserExp n α y ≤ c ^ n * truncatedMoserExp n α (y / c) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hq0 : 0 ≤ q := div_nonneg hn_pos.le hn1_pos.le
  have hc_inv_ge : 1 ≤ c⁻¹ := (one_le_inv₀ hc0).2 hc1
  have harg : α * |y / c| ^ q = (c⁻¹) ^ q * (α * |y| ^ q) := by
    rw [abs_div, abs_of_pos hc0, div_eq_mul_inv, Real.mul_rpow (abs_nonneg y) (inv_nonneg.2 hc0.le)]
    ring
  rw [truncatedMoserExp_eq_tsum, truncatedMoserExp_eq_tsum, harg, ← tsum_mul_left]
  refine (summable_tail_exp (n - 1) _).tsum_le_tsum (fun k ↦ ?_)
    ((summable_tail_exp (n - 1) _).mul_left (c ^ n))
  have hexp_ge : (n : ℝ) ≤ q * ((k + (n - 1) : ℕ) : ℝ) := by
    have hkn : (n - 1 : ℝ) ≤ ((k + (n - 1) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    calc (n : ℝ) = q * ((n : ℝ) - 1) := by dsimp [q]; field_simp [hn1_pos.ne']
      _ ≤ q * ((k + (n - 1) : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hkn hq0
  have hrpow_ge : (c⁻¹) ^ (n : ℝ) ≤ (c⁻¹) ^ (q * ((k + (n - 1) : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hc_inv_ge hexp_ge
  have hterm_nn : 0 ≤ (α * |y| ^ q) ^ (k + (n - 1)) / (((k + (n - 1)).factorial : ℕ) : ℝ) :=
    div_nonneg (pow_nonneg (mul_nonneg hα (Real.rpow_nonneg (abs_nonneg y) _)) _)
      (Nat.cast_nonneg _)
  have hc_pow : c ^ n * (c⁻¹) ^ (n : ℝ) = 1 := by
    rw [Real.rpow_natCast, ← mul_pow, mul_inv_cancel₀ hc0.ne', one_pow]
  have hrhs_eq :
      c ^ n * (((c⁻¹) ^ q * (α * |y| ^ q)) ^ (k + (n - 1)) /
        (((k + (n - 1)).factorial : ℕ) : ℝ)) =
      c ^ n * ((c⁻¹) ^ (q * ((k + (n - 1) : ℕ) : ℝ)) *
        ((α * |y| ^ q) ^ (k + (n - 1)) / (((k + (n - 1)).factorial : ℕ) : ℝ))) := by
    rw [mul_pow, ← Real.rpow_natCast (c⁻¹ ^ q) (k + (n - 1)),
      ← Real.rpow_mul (inv_nonneg.2 hc0.le)]
    ring
  rw [hrhs_eq]
  calc (α * |y| ^ q) ^ (k + (n - 1)) / (((k + (n - 1)).factorial : ℕ) : ℝ)
      = c ^ n * ((c⁻¹) ^ (n : ℝ) *
          ((α * |y| ^ q) ^ (k + (n - 1)) / (((k + (n - 1)).factorial : ℕ) : ℝ))) := by
        rw [← mul_assoc, hc_pow, one_mul]
    _ ≤ c ^ n * ((c⁻¹) ^ (q * ((k + (n - 1) : ℕ) : ℝ)) *
          ((α * |y| ^ q) ^ (k + (n - 1)) / (((k + (n - 1)).factorial : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hrpow_ge hterm_nn) (pow_nonneg hc0.le n)

/-- First-power (`1 / c`) form of superhomogeneity for the truncated Moser exponential:
for `2 ≤ n`, `α ≥ 0`, and `0 < c ≤ 1`,
`c⁻¹ * truncatedMoserExp n α y ≤ truncatedMoserExp n α (y / c)`. -/
theorem inv_mul_truncatedMoserExp_le_div {n : ℕ} (hn : 2 ≤ n) {α c : ℝ} (hα : 0 ≤ α)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (y : ℝ) :
    c⁻¹ * truncatedMoserExp n α y ≤ truncatedMoserExp n α (y / c) := by
  have h1 := truncatedMoserExp_le_pow_mul_div hn hα hc0 hc1 y
  have h2 : truncatedMoserExp n α y ≤ c * truncatedMoserExp n α (y / c) := by
    have hc_pow : c ^ n ≤ c := by
      have : c ^ n ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by omega)
      simpa using this
    exact h1.trans (mul_le_mul_of_nonneg_right hc_pow (truncatedMoserExp_nonneg hα _))
  rwa [inv_mul_le_iff₀ hc0]

end TruncatedMoserExp

/-! ### 2. Critical Moser–Trudinger Constant and 1D Radial Estimate -/

section CriticalConstants

/-- Auxiliary saturation bound `U₀(n) = (1 - 2^{-1/n})^{-n/(n-1)}` in the 1D critical
Moser–Trudinger layer-cake proof. -/
def moserCriticalU0 (n : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹)) ^ (-((n : ℝ) / ((n : ℝ) - 1)))

/-- Auxiliary slope lower bound `κ(n) = ((n-1)/n) (1 + U₀(n))^{-1/n}` in the 1D critical
Moser–Trudinger layer-cake proof. -/
def moserCriticalKappa (n : ℕ) : ℝ :=
  (((n : ℝ) - 1) / (n : ℝ)) * (1 + moserCriticalU0 n) ^ (-((n : ℝ)⁻¹))

/-- Auxiliary logarithmic interval-width constant `C₀(n)` in the 1D critical Moser–Trudinger
layer-cake proof. -/
def moserCriticalC0 (n : ℕ) : ℝ :=
  max 2 (((n : ℝ) - 1) * (2 / moserCriticalKappa n) ^ n)

/-- Explicit critical Moser–Trudinger constant `C_MT(n) > 0` (`2 ≤ n`) depending only on `n`
such that `∫_Ω exp(α_n (|u|/M)^{n/(n-1)}) ≤ moserCriticalConstant n * |Ω|` whenever
`‖∇ u‖_{L^n(Ω)} ≤ M`. -/
def moserCriticalConstant (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) *
    ∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-(k : ℝ))

private lemma summable_nat_add_one_mul_exp_neg :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) := by
  have hexp_lt : (2 : ℝ) * Real.exp (-1) < 1 := by
    rw [Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos 1)]
    have := Real.exp_one_gt_d9
    linarith
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) * Real.exp (-1)) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hexp_lt
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) hgeom
  have hpow : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
        omega : k + 1 ≤ 2 ^ k)
  calc ((k : ℝ) + 1) * Real.exp (-(k : ℝ))
      = ((k : ℝ) + 1) * (Real.exp (-1)) ^ k := by
        rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ (2 : ℝ) ^ k * (Real.exp (-1)) ^ k :=
        mul_le_mul_of_nonneg_right hpow (pow_nonneg (Real.exp_pos (-1)).le k)
    _ = ((2 : ℝ) * Real.exp (-1)) ^ k := by rw [← mul_pow]

private lemma moserCriticalU0_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moserCriticalU0 n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hhalf : (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 hn_pos)
  exact Real.rpow_pos_of_pos (sub_pos.2 hhalf) _

private lemma moserCriticalKappa_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moserCriticalKappa n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1u : 0 < 1 + moserCriticalU0 n := by linarith [moserCriticalU0_pos hn]
  exact mul_pos (div_pos hn1_pos hn_pos) (Real.rpow_pos_of_pos h1u _)

private lemma moserCriticalC0_pos {n : ℕ} : 0 < moserCriticalC0 n :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- For every `2 ≤ n`, `moserCriticalConstant n` is strictly positive. -/
theorem moserCriticalConstant_pos {n : ℕ} (hn : 2 ≤ n) : 0 < moserCriticalConstant n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsum_pos : 0 < ∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) := by
    have h0 : (((0 : ℕ) : ℝ) + 1) * Real.exp (-((0 : ℕ) : ℝ)) ≤
        ∑' k : ℕ, ((k : ℝ) + 1) * Real.exp (-(k : ℝ)) :=
      summable_nat_add_one_mul_exp_neg.le_tsum 0 fun k _ ↦ by positivity
    simp only [Nat.cast_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at h0
    exact lt_of_lt_of_le zero_lt_one h0
  exact mul_pos (by linarith [moserCriticalC0_pos (n := n)]) hsum_pos

end CriticalConstants

section CriticalRadial1D

private lemma nontrivial_euclideanSpace_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  infer_instance

private lemma abs_deriv_le_of_lipschitzOn_Icc {K R : ℝ≥0} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Icc 0 (R : ℝ))) {r : ℝ} (hr : r ∈ Ioo 0 (R : ℝ)) :
    |deriv g r| ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ g r
  · have htend : Tendsto (fun t : ℝ ↦ (t - r)⁻¹ * (g t - g r)) (𝓝[≠] r) (𝓝 (deriv g r)) := by
      have h0 : Tendsto (fun t : ℝ ↦ slope g r t) (𝓝[≠] r) (𝓝 (deriv g r)) :=
        hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt
      simp_rw [slope_def_field, div_eq_inv_mul] at h0
      exact h0
    refine le_of_tendsto htend.abs ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hr), self_mem_nhdsWithin]
      with t ht htr
    have hdist : |g t - g r| ≤ (K : ℝ) * |t - r| := by
      simpa [Real.dist_eq] using
        hg_lip.dist_le_mul t (Ioo_subset_Icc_self ht) r (Ioo_subset_Icc_self hr)
    rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 htr)), mul_comm]
    exact hdist
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact K.coe_nonneg

private lemma ae_hasDerivAt_of_lipschitzOn_Icc {K R : ℝ≥0} {g : ℝ → ℝ}
    (hg_lip : LipschitzOnWith K g (Icc 0 (R : ℝ))) :
    ∀ᵐ r ∂volume.restrict (Ioo 0 (R : ℝ)), HasDerivAt g (deriv g r) r := by
  have hAC : AbsolutelyContinuousOnInterval g 0 (R : ℝ) :=
    (hg_lip.mono (by rw [uIcc_of_le R.coe_nonneg])).absolutelyContinuousOnInterval
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hAC.ae_differentiableAt] with r hr hr_mem
  exact (hr (by rw [uIcc_of_le R.coe_nonneg]; exact Ioo_subset_Icc_self hr_mem)).hasDerivAt

private lemma integral_radial_deriv_rpow_eq_gradient {n : ℕ} (hn : 2 ≤ n)
    [Fact (1 ≤ (n : ℝ≥0∞))] {R : ℝ} (hR : 0 < R) {B : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : (B : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    (w : W1p volume B (n : ℝ≥0∞))
    (hw_val : ⇑(W1p.value w) =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖) :
    unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) =
      ∫ x in (B : Set (EuclideanSpace ℝ (Fin n))), ‖W1p.gradient w x‖ ^ (n : ℝ) := by
  have hB_eq : B = ⟨ball 0 R, isOpen_ball⟩ := Opens.ext hB
  subst hB_eq
  have hderiv := ae_hasDerivAt_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hg_lip
  let wRad : W1p0 volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞) :=
    PDE.radialW1p0OfLipschitz (by omega : 0 < n) hR (ENNReal.natCast_ne_top n) hg_lip hg_zero hderiv
  have hw_eq : w =
      (wRad : W1p volume ⟨ball (0 : EuclideanSpace ℝ (Fin n)) R, isOpen_ball⟩ (n : ℝ≥0∞)) :=
    W1p.ext_value (Lp.ext (hw_val.trans
      (PDE.value_radialW1p0OfLipschitz_ae (by omega : 0 < n) hR (ENNReal.natCast_ne_top n)
        hg_lip hg_zero hderiv).symm))
  rw [hw_eq, unitSphereArea_def]
  have hE := PDE.integral_norm_gradient_rpow_radialW1p0OfLipschitz (by omega : 0 < n) hR
    (ENNReal.natCast_ne_top n) hg_lip hg_zero hderiv
  rw [ENNReal.toReal_natCast] at hE
  exact hE.symm

/-- Subinterval Hölder increment bound on `Ioc r₁ r₂` (`0 < r₁ < r₂ ≤ R`) for a Lipschitz
profile `g` on `[0, R]`. -/
private lemma radial_sub_pointwise_bound {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {K : ℝ≥0} {g : ℝ → ℝ} (hg_lip : LipschitzOnWith K g (Icc 0 R))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ ≤ R) :
    g r₁ - g r₂ ≤ (∫ t in Ioc r₁ r₂, |deriv g t| ^ (n : ℝ) * t ^ (n - 1)) ^ ((n : ℝ)⁻¹) *
      (Real.log (r₂ / r₁)) ^ (((n : ℝ) - 1) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn_gt1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.2 hn_gt1
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hpq : (n : ℝ).HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hn_gt1, ?_⟩
    dsimp only [q]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
  have hAC : AbsolutelyContinuousOnInterval g r₁ r₂ :=
    (hg_lip.mono (by rw [uIcc_of_le hr₁₂.le]; exact Icc_subset_Icc hr₁.le hr₂))
      |>.absolutelyContinuousOnInterval
  have hgr_le : g r₁ - g r₂ ≤ ∫ t in Ioc r₁ r₂, |deriv g t| := by
    have hftc : ∫ t in Ioc r₁ r₂, deriv g t = g r₂ - g r₁ := by
      rw [← intervalIntegral.integral_of_le hr₁₂.le, hAC.integral_deriv_eq_sub]
    calc g r₁ - g r₂ = -(∫ t in Ioc r₁ r₂, deriv g t) := by rw [hftc, neg_sub]
      _ ≤ |∫ t in Ioc r₁ r₂, deriv g t| := neg_le_abs _
      _ ≤ ∫ t in Ioc r₁ r₂, |deriv g t| := abs_integral_le_integral_abs
  let f₁ : ℝ → ℝ := fun t ↦ |deriv g t| * t ^ (((n : ℝ) - 1) / (n : ℝ))
  let f₂ : ℝ → ℝ := fun t ↦ t ^ (-(((n : ℝ) - 1) / (n : ℝ)))
  have hprod : ∀ t ∈ Ioc r₁ r₂, f₁ t * f₂ t = |deriv g t| := fun t ht ↦ by
    dsimp only [f₁, f₂]
    rw [mul_assoc, ← Real.rpow_add (hr₁.trans ht.1), add_neg_cancel, Real.rpow_zero, mul_one]
  have hf₁_pow : ∀ t ∈ Ioc r₁ r₂, f₁ t ^ (n : ℝ) = |deriv g t| ^ (n : ℝ) * t ^ (n - 1) :=
    fun t ht ↦ by
      have ht_pos : 0 < t := hr₁.trans ht.1
      dsimp only [f₁]
      rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg ht_pos.le _),
        ← Real.rpow_mul ht_pos.le, div_mul_cancel₀ _ hn_pos.ne',
        ← Real.rpow_natCast t (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hf₂_pow : ∀ t ∈ Ioc r₁ r₂, f₂ t ^ q = t⁻¹ := fun t ht ↦ by
    dsimp only [f₂, q]
    rw [← Real.rpow_mul (hr₁.trans ht.1).le,
      show -(((n : ℝ) - 1) / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - 1)) = -1 by
        field_simp [hn_pos.ne', hn1_pos.ne'],
      Real.rpow_neg_one]
  have hmeas_abs_deriv : Measurable fun t : ℝ ↦ |deriv g t| :=
    continuous_abs.measurable.comp (measurable_deriv g)
  have : IsFiniteMeasure (volume.restrict (Ioc r₁ r₂)) := ⟨by simp⟩
  have hf₁_mem : MemLp f₁ (ENNReal.ofReal n) (volume.restrict (Ioc r₁ r₂)) := by
    refine MemLp.of_bound (hmeas_abs_deriv.mul (measurable_id.pow_const _)).aestronglyMeasurable
      ((K : ℝ) * R ^ (((n : ℝ) - 1) / (n : ℝ))) ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht_pos : 0 < t := hr₁.trans ht.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg ht_pos.le _))]
    exact mul_le_mul (abs_deriv_le_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hg_lip
        ⟨ht_pos, ht.2.trans_le hr₂⟩)
      (Real.rpow_le_rpow ht_pos.le (ht.2.le.trans hr₂) (div_nonneg hn1_pos.le hn_pos.le))
      (Real.rpow_nonneg ht_pos.le _) K.coe_nonneg
  have hf₂_mem : MemLp f₂ (ENNReal.ofReal q) (volume.restrict (Ioc r₁ r₂)) := by
    refine MemLp.of_bound (measurable_id.pow_const _).aestronglyMeasurable
      (r₁ ^ (-(((n : ℝ) - 1) / (n : ℝ)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hr₁.trans ht.1).le _)]
    exact Real.rpow_le_rpow_of_nonpos hr₁ ht.1.le (neg_nonpos.2 (div_nonneg hn1_pos.le hn_pos.le))
  have hf₁_nn : 0 ≤ᵐ[volume.restrict (Ioc r₁ r₂)] f₁ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hr₁.trans ht.1).le _)
  have hf₂_nn : 0 ≤ᵐ[volume.restrict (Ioc r₁ r₂)] f₂ :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ Real.rpow_nonneg (hr₁.trans ht.1).le _
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf₁_nn hf₂_nn hf₁_mem hf₂_mem
  have hlog : ∫ t in Ioc r₁ r₂, t⁻¹ = Real.log (r₂ / r₁) := by
    rw [← intervalIntegral.integral_of_le hr₁₂.le, integral_inv_of_pos hr₁ (hr₁.trans hr₁₂)]
  rw [setIntegral_congr_fun measurableSet_Ioc hprod,
    setIntegral_congr_fun measurableSet_Ioc hf₁_pow,
    setIntegral_congr_fun measurableSet_Ioc hf₂_pow, hlog, one_div,
    show 1 / q = ((n : ℝ) - 1) / (n : ℝ) by dsimp only [q]; rw [one_div_div]] at hholder
  exact hgr_le.trans hholder

/-- Real-variable core of the critical Moser–Trudinger layer-width bound:
if `1 + u - δ ≤ (1 + c u^{1/q})^q` (`δ ≤ 1/2`, `c = ((n-1)δ)^{1/n}`, `u > 0`), then
`u ≤ moserCriticalC0 n * δ`. -/
private lemma critical_gap_algebra_bound {n : ℕ} (hn : 2 ≤ n) {δ u : ℝ}
    (hδ0 : 0 < δ) (hδ1 : (n - 1 : ℝ) * δ ≤ 1 / 2) (hu0 : 0 < u)
    (hineq : (1 + u - δ) ^ (((n : ℝ) - 1) / (n : ℝ)) ≤
      1 + ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) * u ^ (((n : ℝ) - 1) / (n : ℝ))) :
    u ≤ moserCriticalC0 n * δ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1_ge1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hδ_half : δ ≤ 1 / 2 := by nlinarith
  set invq : ℝ := ((n : ℝ) - 1) / (n : ℝ)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hinvq_pos : 0 < invq := div_pos hn1_pos hn_pos
  have hinvq_lt1 : invq < 1 := (div_lt_one hn_pos).2 (by linarith)
  have hq_pos : 0 < q := div_pos hn_pos hn1_pos
  have hq_invq : invq * q = 1 := by dsimp [invq, q]; field_simp [hn_pos.ne', hn1_pos.ne']
  set c0 : ℝ := (1 / 2 : ℝ) ^ ((n : ℝ)⁻¹)
  have hc0_lt1 : c0 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.2 hn_pos)
  have hc_le : ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) ≤ c0 :=
    Real.rpow_le_rpow (by positivity) hδ1 (inv_nonneg.2 hn_pos.le)
  have hu_le_U0 : u ≤ moserCriticalU0 n := by
    have h1 : u ^ invq ≤ (1 + u - δ) ^ invq :=
      Real.rpow_le_rpow hu0.le (by linarith) hinvq_pos.le
    have h2 : u ^ invq ≤ 1 + c0 * u ^ invq := by
      have h2' : 1 + ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) * u ^ invq ≤ 1 + c0 * u ^ invq :=
        add_le_add_right (mul_le_mul_of_nonneg_right hc_le (Real.rpow_nonneg hu0.le _)) 1
      exact h1.trans (hineq.trans h2')
    have h3 : (1 - c0) * u ^ invq ≤ 1 := by linarith
    have h4 : u ^ invq ≤ (1 - c0)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀' (sub_pos.2 hc0_lt1)).2 h3
    have h5 := Real.rpow_le_rpow (Real.rpow_nonneg hu0.le _) h4 hq_pos.le
    rw [← Real.rpow_mul hu0.le, hq_invq, Real.rpow_one] at h5
    refine h5.trans_eq ?_
    rw [moserCriticalU0, Real.rpow_neg (sub_pos.2 hc0_lt1).le, Real.inv_rpow (sub_pos.2 hc0_lt1).le]
  rcases le_or_gt u (2 * δ) with hu_small | hu_big
  · exact hu_small.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le)
  · set x : ℝ := u - δ
    have hx_pos : 0 < x := by linarith
    have hx_half : u / 2 < x := by linarith
    have hx_U0 : x ≤ moserCriticalU0 n := by linarith
    have hmvt : moserCriticalKappa n * x ≤ (1 + x) ^ invq - 1 := by
      let f : ℝ → ℝ := fun t ↦ (1 + t) ^ invq
      have hf_diff : ∀ t ∈ Icc 0 x, HasDerivAt f (invq * (1 + t) ^ (invq - 1)) t := by
        intro t ht
        have h1t : 0 < 1 + t := by linarith [ht.1]
        have hd := HasDerivAt.rpow_const (p := invq) ((hasDerivAt_id t).const_add 1)
          (Or.inl h1t.ne')
        simpa [f] using hd
      have hf_cont : ContinuousOn f (Icc 0 x) := fun t ht ↦
        (hf_diff t ht).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f _ hx_pos hf_cont
        fun t ht ↦ hf_diff t (Ioo_subset_Icc_self ht)
      have hderiv_ge : moserCriticalKappa n ≤ invq * (1 + ξ) ^ (invq - 1) := by
        have hinvq_sub : invq - 1 = -((n : ℝ)⁻¹) := by
          dsimp [invq]; field_simp [hn_pos.ne']; ring
        have hexp_np : invq - 1 ≤ 0 := by
          rw [hinvq_sub]
          exact neg_nonpos.2 (inv_nonneg.2 hn_pos.le)
        rw [moserCriticalKappa, ← hinvq_sub]
        have hξ_pos : 0 < 1 + ξ := by linarith [hξ.1]
        have hξ_le : 1 + ξ ≤ 1 + moserCriticalU0 n := by linarith [hξ.2]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hξ_pos hξ_le hexp_np) hinvq_pos.le
      have hslope_eq : (f x - f 0) / (x - 0) = ((1 + x) ^ invq - 1) / x := by simp [f]
      rw [hslope_eq, eq_div_iff hx_pos.ne'] at hslope
      nlinarith
    have h_sub : (moserCriticalKappa n / 2) * u ≤
        ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) * u ^ invq := by
      have h1 : 1 + moserCriticalKappa n * x ≤ (1 + u - δ) ^ invq := by
        have hx_eq : 1 + x = 1 + u - δ := by dsimp [x]; ring
        rw [← hx_eq]
        linarith
      have h2 : moserCriticalKappa n * x ≤ ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) * u ^ invq := by
        linarith
      have h3 : (moserCriticalKappa n / 2) * u ≤ moserCriticalKappa n * x := by
        nlinarith [moserCriticalKappa_pos hn]
      exact h3.trans h2
    have hu_invq_pos : 0 < u ^ invq := Real.rpow_pos_of_pos hu0 _
    have hdiv : (moserCriticalKappa n / 2) * u ^ ((n : ℝ)⁻¹) ≤ ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) := by
      have hsub' : (moserCriticalKappa n / 2) * u ^ ((n : ℝ)⁻¹) * u ^ invq ≤
          ((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹) * u ^ invq := by
        have hexp : (n : ℝ)⁻¹ + invq = 1 := by
          dsimp [invq]; field_simp [hn_pos.ne']; ring
        rw [mul_assoc, ← Real.rpow_add hu0, hexp, Real.rpow_one]
        exact h_sub
      exact le_of_mul_le_mul_right hsub' hu_invq_pos
    have hpow := pow_le_pow_left₀
      (mul_nonneg (div_nonneg (moserCriticalKappa_pos hn).le (by norm_num))
        (Real.rpow_nonneg hu0.le _)) hdiv n
    rw [mul_pow, ← Real.rpow_natCast (u ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul hu0.le,
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (((n - 1 : ℝ) * δ) ^ ((n : ℝ)⁻¹)) n,
      ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hn_pos.ne', Real.rpow_one] at hpow
    have hkap_pos : 0 < (moserCriticalKappa n / 2) ^ n :=
      pow_pos (div_pos (moserCriticalKappa_pos hn) (by norm_num)) n
    have hdiv2 : u ≤ ((n - 1 : ℝ) * δ) / (moserCriticalKappa n / 2) ^ n :=
      (le_div_iff₀' hkap_pos).2 hpow
    have hC0 : ((n - 1 : ℝ) * δ) / (moserCriticalKappa n / 2) ^ n =
        (((n : ℝ) - 1) * (2 / moserCriticalKappa n) ^ n) * δ := by
      rw [div_pow, div_pow, div_div_eq_mul_div]
      ring
    rw [hC0] at hdiv2
    exact hdiv2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0.le)

/-- Helper: `∫⁻ r in Icc a b, ENNReal.ofReal (r⁻¹) = ENNReal.ofReal (Real.log (b / a))`
for `0 < a ≤ b`. -/
private lemma setLIntegral_Icc_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ r in Icc a b, ENNReal.ofReal (r⁻¹) = ENNReal.ofReal (Real.log (b / a)) := by
  have hint : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx ↦ by
        rw [uIcc_of_le hab] at hx
        exact (ha.trans_le hx.1).ne') continuousOn_id)
  rw [setLIntegral_congr Ioc_ae_eq_Icc.symm,
    ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ inv_nonneg.2 (ha.trans hr.1).le),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

/-- Critical 1D radial Moser–Trudinger inequality on `ball 0 R ⊆ ℝⁿ` (`2 ≤ n`). -/
private lemma radial_critical_exp_setLIntegral_le {n : ℕ} (hn : 2 ≤ n) {R M : ℝ} (hR : 0 < R)
    (hM : 0 < M) {K : ℝ≥0} {g : ℝ → ℝ} (hg_nn : ∀ r, 0 ≤ g r) (hg_anti : Antitone g)
    (hg_lip : LipschitzOnWith K g (Icc 0 R)) (hg_zero : g R = 0)
    (henergy : unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) ≤
      M ^ (n : ℝ)) :
    ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (Real.exp (moserCritExp n *
          (g ‖x‖ / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (moserCriticalConstant n *
        volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hω_pos : 0 < unitSphereArea n := unitSphereArea_pos (by omega)
  set q : ℝ := (n : ℝ) / ((n : ℝ) - 1)
  have hq_pos : 0 < q := div_pos hn_pos hn1_pos
  have hinvq_pos : 0 < q⁻¹ := inv_pos.2 hq_pos
  have hq_inv : q⁻¹ = ((n : ℝ) - 1) / (n : ℝ) := by dsimp [q]; rw [inv_div]
  let gNorm : ℝ → ℝ := fun r ↦ g r / M
  have hgNorm_lip : LipschitzOnWith (K / ⟨M, hM.le⟩) gNorm (Icc 0 R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    have hsub : g x / M - g y / M = (g x - g y) / M := by ring
    rw [hsub, abs_div, abs_of_pos hM, div_le_iff₀ hM]
    have hd := hg_lip.dist_le_mul x hx y hy
    rw [Real.dist_eq, Real.dist_eq] at hd
    calc |g x - g y| ≤ (K : ℝ) * |x - y| := hd
      _ = ((K : ℝ) / M) * |x - y| * M := by field_simp [hM.ne']
  have hgNorm_zero : gNorm R = 0 := by simp [gNorm, hg_zero]
  have henergy_norm :
      unitSphereArea n * ∫ r in Ioc 0 R, |deriv gNorm r| ^ (n : ℝ) * r ^ (n - 1) ≤ 1 := by
    have hderiv_norm : ∀ r, deriv gNorm r = deriv g r / M := fun r ↦ by
      change deriv (fun t ↦ g t * M⁻¹) r = deriv g r * M⁻¹
      exact deriv_mul_const_field M⁻¹
    have heq : ∫ r in Ioc 0 R, |deriv gNorm r| ^ (n : ℝ) * r ^ (n - 1) =
        M ^ (-(n : ℝ)) * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [hderiv_norm, abs_div, abs_of_pos hM,
        Real.div_rpow (abs_nonneg _) hM.le, Real.rpow_neg hM.le, div_eq_inv_mul]
      ring
    rw [heq, show unitSphereArea n * (M ^ (-(n : ℝ)) *
        ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1)) =
        M ^ (-(n : ℝ)) * (unitSphereArea n *
          ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1)) by ring,
      Real.rpow_neg hM.le]
    exact (mul_le_mul_of_nonneg_left henergy (inv_nonneg.2 (Real.rpow_nonneg hM.le _))).trans_eq
      (inv_mul_cancel₀ (Real.rpow_pos_of_pos hM _).ne')
  have hmeas_abs_deriv : Measurable fun t : ℝ ↦ |deriv gNorm t| :=
    continuous_abs.measurable.comp (measurable_deriv gNorm)
  have hint_full : IntegrableOn (fun t : ℝ ↦ |deriv gNorm t| ^ (n : ℝ) * t ^ (n - 1))
      (Ioc 0 R) := by
    have : IsFiniteMeasure (volume.restrict (Ioc 0 R)) := ⟨by simp⟩
    refine Integrable.of_bound
      ((hmeas_abs_deriv.pow_const _).mul (measurable_id.pow_const _)).aestronglyMeasurable
      (((K / ⟨M, hM.le⟩ : ℝ≥0) : ℝ) ^ (n : ℝ) * R ^ (n - 1)) ?_
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg ht.1.le _))]
    exact mul_le_mul
      (Real.rpow_le_rpow (abs_nonneg _)
        (abs_deriv_le_of_lipschitzOn_Icc (R := ⟨R, hR.le⟩) hgNorm_lip ht) hn_pos.le)
      (pow_le_pow_left₀ ht.1.le ht.2.le _) (pow_nonneg ht.1.le _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)
  let E_int : ℝ → ℝ → ℝ := fun r₁ r₂ ↦
    unitSphereArea n * ∫ t in Ioc r₁ r₂, |deriv gNorm t| ^ (n : ℝ) * t ^ (n - 1)
  have hE_nonneg : ∀ r₁ r₂, 0 ≤ r₁ → 0 ≤ E_int r₁ r₂ := fun r₁ r₂ hr₁ ↦
    mul_nonneg hω_pos.le (setIntegral_nonneg measurableSet_Ioc fun _ ht ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (hr₁.trans ht.1.le) _))
  have hE_le_one : ∀ r, 0 ≤ r → E_int r R ≤ 1 := fun r hr ↦ by
    refine le_trans (mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_full
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg ht.1.le _))
      (Eventually.of_forall (Ioc_subset_Ioc_left hr))) hω_pos.le) henergy_norm
  have hE_add : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      E_int r₁ r₂ + E_int r₂ R = E_int r₁ R := fun r₁ r₂ hr₁ hr₁₂ hr₂ ↦ by
    have h1 := (hint_full.mono_set (Ioc_subset_Ioc hr₁.le hr₂))
    have h2 := (hint_full.mono_set (Ioc_subset_Ioc (hr₁.trans hr₁₂).le le_rfl))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₁₂.le).2 h1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr₂).2 h2)
    rw [intervalIntegral.integral_of_le hr₁₂.le, intervalIntegral.integral_of_le hr₂,
      intervalIntegral.integral_of_le (hr₁₂.le.trans hr₂)] at hadj
    dsimp only [E_int]; rw [← mul_add, hadj]
  let y : ℝ → ℝ := fun r ↦ (moserCritExp n) ^ q⁻¹ * gNorm r
  let tLog : ℝ → ℝ := fun r ↦ (n : ℝ) * Real.log (R / r)
  have hy_nn : ∀ r, 0 ≤ y r := fun r ↦
    mul_nonneg (Real.rpow_nonneg (moserCritExp_pos (by omega)).le _) (div_nonneg (hg_nn r) hM.le)
  have hy_pow : ∀ r, y r ^ q = moserCritExp n * gNorm r ^ q := fun r ↦ by
    dsimp only [y]
    rw [Real.mul_rpow (Real.rpow_nonneg (moserCritExp_pos (by omega)).le _)
        (div_nonneg (hg_nn r) hM.le),
      ← Real.rpow_mul (moserCritExp_pos (by omega)).le, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one]
  have hy_sub_bound : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ ≤ R →
      y r₁ - y r₂ ≤ (E_int r₁ r₂) ^ ((n : ℝ)⁻¹) * (tLog r₁ - tLog r₂) ^ q⁻¹ := by
    intro r₁ r₂ hr₁ hr₁₂ hr₂
    have hbd := radial_sub_pointwise_bound hn hR hgNorm_lip hr₁ hr₁₂ hr₂
    have ht_diff : tLog r₁ - tLog r₂ = (n : ℝ) * Real.log (r₂ / r₁) := by
      dsimp only [tLog]
      rw [Real.log_div hR.ne' hr₁.ne', Real.log_div hR.ne' (hr₁.trans hr₁₂).ne',
        Real.log_div (hr₁.trans hr₁₂).ne' hr₁.ne']
      ring
    have hα_factor : (moserCritExp n) ^ q⁻¹ =
        (unitSphereArea n) ^ ((n : ℝ)⁻¹) * (n : ℝ) ^ q⁻¹ := by
      rw [moserCritExp_def, hq_inv,
        Real.mul_rpow hn_pos.le (Real.rpow_nonneg hω_pos.le _),
        ← Real.rpow_mul hω_pos.le,
        show ((n : ℝ) - 1)⁻¹ * (((n : ℝ) - 1) / (n : ℝ)) = (n : ℝ)⁻¹ by
          field_simp [hn_pos.ne', hn1_pos.ne'],
        mul_comm]
    have hlog_nn : 0 ≤ Real.log (r₂ / r₁) := Real.log_nonneg ((one_le_div hr₁).2 hr₁₂.le)
    calc y r₁ - y r₂ = (moserCritExp n) ^ q⁻¹ * (gNorm r₁ - gNorm r₂) := by
          dsimp only [y]; ring
      _ ≤ (moserCritExp n) ^ q⁻¹ *
            ((∫ s in Ioc r₁ r₂, |deriv gNorm s| ^ (n : ℝ) * s ^ (n - 1)) ^ ((n : ℝ)⁻¹) *
              (Real.log (r₂ / r₁)) ^ q⁻¹) := by
          rw [hq_inv]
          exact mul_le_mul_of_nonneg_left hbd (Real.rpow_nonneg (moserCritExp_pos (by omega)).le _)
      _ = (E_int r₁ r₂) ^ ((n : ℝ)⁻¹) * (tLog r₁ - tLog r₂) ^ q⁻¹ := by
          rw [hα_factor, ht_diff,
            Real.mul_rpow hω_pos.le (setIntegral_nonneg measurableSet_Ioc fun _ hs ↦
              mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (pow_nonneg (hr₁.trans hs.1).le _)),
            Real.mul_rpow hn_pos.le hlog_nn]
          ring
  have hy_bound_R : ∀ r ∈ Ioo 0 R, y r ≤ (E_int r R) ^ ((n : ℝ)⁻¹) * (tLog r) ^ q⁻¹ := by
    intro r hr
    have h1 := hy_sub_bound r R hr.1 hr.2 le_rfl
    have hyR : y R = 0 := by simp [y, hgNorm_zero]
    have htR : tLog R = 0 := by simp [tLog, div_self hR.ne']
    simpa only [hyR, htR, sub_zero] using h1
  have hy_le_t : ∀ r ∈ Ioo 0 R, y r ^ q ≤ tLog r := fun r hr ↦ by
    have ht_nn : 0 ≤ tLog r :=
      mul_nonneg hn_pos.le (Real.log_nonneg ((one_le_div hr.1).2 hr.2.le))
    have hE1 : (E_int r R) ^ ((n : ℝ)⁻¹) ≤ 1 :=
      Real.rpow_le_one (hE_nonneg r R hr.1.le) (hE_le_one r hr.1.le) (inv_nonneg.2 hn_pos.le)
    have h1 : y r ≤ (tLog r) ^ q⁻¹ :=
      (hy_bound_R r hr).trans (by
        simpa using mul_le_mul_of_nonneg_right hE1 (Real.rpow_nonneg ht_nn q⁻¹))
    have h2 := Real.rpow_le_rpow (hy_nn r) h1 hq_pos.le
    rwa [← Real.rpow_mul ht_nn, inv_mul_cancel₀ hq_pos.ne', Real.rpow_one] at h2
  have hlayer_bound : ∀ k : ℕ,
      ∫⁻ r in (Ioo 0 R ∩ {r : ℝ | -((k : ℝ) + 1) ≤ y r ^ q - tLog r}),
        ENNReal.ofReal (r⁻¹) ≤
      ENNReal.ofReal ((2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) / (n : ℝ)) := by
    intro k
    set lam : ℝ := (k : ℝ) + 1
    have hlam_pos : 0 < lam := by positivity
    let S : Set ℝ := Ioo 0 R ∩ {r : ℝ | -lam ≤ y r ^ q - tLog r}
    let S₁ : Set ℝ := S ∩ {r : ℝ | tLog r ≤ 2 * ((n : ℝ) - 1) * lam}
    let S₂ : Set ℝ := S ∩ {r : ℝ | 2 * ((n : ℝ) - 1) * lam ≤ tLog r}
    have hS_sub : S ⊆ S₁ ∪ S₂ := fun r hr ↦ by
      rcases le_total (tLog r) (2 * ((n : ℝ) - 1) * lam) with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
    set a₁ : ℝ := R * Real.exp (-(2 * ((n : ℝ) - 1) * lam / (n : ℝ)))
    have ha₁_pos : 0 < a₁ := mul_pos hR (Real.exp_pos _)
    have ha₁_le : a₁ ≤ R := mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.2
      (neg_nonpos.2 (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn1_pos.le) hlam_pos.le)
        hn_pos.le)))
    have hS₁_sub : S₁ ⊆ Icc a₁ R := fun r ⟨⟨hr0R, _⟩, ht⟩ ↦ by
      refine ⟨?_, hr0R.2.le⟩
      have hlog : Real.log (R / r) ≤ 2 * ((n : ℝ) - 1) * lam / (n : ℝ) := (le_div_iff₀' hn_pos).2 ht
      have hdiv : R / r ≤ Real.exp (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) :=
        (Real.log_le_iff_le_exp (div_pos hR hr0R.1)).1 hlog
      rw [div_le_iff₀ hr0R.1] at hdiv
      have hexp := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (-(2 * ((n : ℝ) - 1) * lam /
        (n : ℝ)))).le
      rw [show Real.exp (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) * r *
            Real.exp (-(2 * ((n : ℝ) - 1) * lam / (n : ℝ))) =
          (Real.exp (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) *
            Real.exp (-(2 * ((n : ℝ) - 1) * lam / (n : ℝ)))) * r by ring,
        ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hexp
      exact hexp
    have hInt₁ : ∫⁻ r in S₁, ENNReal.ofReal (r⁻¹) ≤
        ENNReal.ofReal (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) := by
      refine (lintegral_mono_set hS₁_sub).trans ?_
      rw [setLIntegral_Icc_inv ha₁_pos ha₁_le]
      have hratio : R / a₁ = Real.exp (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) := by
        dsimp only [a₁]
        rw [div_mul_eq_div_div, div_self hR.ne', one_div, Real.exp_neg, inv_inv]
      rw [hratio, Real.log_exp]
    have hInt₂ : ∫⁻ r in S₂, ENNReal.ofReal (r⁻¹) ≤
        ENNReal.ofReal (2 * moserCriticalC0 n * lam / (n : ℝ)) := by
      by_cases hne : S₂.Nonempty
      · obtain ⟨r₀, hr₀⟩ := hne
        have hgap : ∀ r₁ r₂, r₁ ∈ S₂ → r₂ ∈ S₂ → r₁ < r₂ →
            tLog r₁ - tLog r₂ ≤ moserCriticalC0 n * lam := by
          intro r₁ r₂ hr₁ hr₂ hr₁₂
          set t₁ : ℝ := tLog r₂
          set t₂ : ℝ := tLog r₁
          have ht₁_ge : 2 * ((n : ℝ) - 1) * lam ≤ t₁ := hr₂.2
          have ht₁_pos : 0 < t₁ :=
            lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hn1_pos) hlam_pos) ht₁_ge
          have ht₂_gt : t₁ < t₂ := by
            dsimp only [t₁, t₂, tLog]
            exact mul_lt_mul_of_pos_left (Real.log_lt_log (div_pos hR hr₂.1.1.1)
              (div_lt_div_of_pos_left hR hr₁.1.1.1 hr₁₂)) hn_pos
          set δ : ℝ := lam / t₁
          set u : ℝ := (t₂ - t₁) / t₁
          have hδ_pos : 0 < δ := div_pos hlam_pos ht₁_pos
          have hδ_bound : (n - 1 : ℝ) * δ ≤ 1 / 2 := by
            dsimp only [δ]
            rw [mul_div_assoc', div_le_div_iff₀ ht₁_pos (by norm_num)]
            linarith
          have hδ_le_half : δ ≤ 1 / 2 := by
            have : (1 : ℝ) ≤ (n : ℝ) - 1 := by
              have : (2 : ℝ) ≤ n := by exact_mod_cast hn
              linarith
            nlinarith
          have hu_pos : 0 < u := div_pos (sub_pos.2 ht₂_gt) ht₁_pos
          set a : ℝ := E_int r₂ R
          set b : ℝ := E_int r₁ r₂
          have ha_nn : 0 ≤ a := hE_nonneg r₂ R hr₂.1.1.1.le
          have hb_nn : 0 ≤ b := hE_nonneg r₁ r₂ hr₁.1.1.1.le
          have hab_le : a + b ≤ 1 := by
            rw [add_comm, hE_add r₁ r₂ hr₁.1.1.1 hr₁₂ hr₂.1.1.2.le]
            exact hE_le_one r₁ hr₁.1.1.1.le
          have ha_ge : 1 - ((n : ℝ) - 1) * δ ≤ a := by
            have hy₂_ge : t₁ * (1 - δ) ≤ y r₂ ^ q := by
              have hS₂ : -lam ≤ y r₂ ^ q - t₁ := hr₂.1.2
              have hmul : t₁ * δ = lam := mul_div_cancel₀ lam ht₁_pos.ne'
              linarith
            have hy₂_le : y r₂ ≤ a ^ ((n : ℝ)⁻¹) * t₁ ^ q⁻¹ := hy_bound_R r₂ hr₂.1.1
            have hpow_le : (t₁ * (1 - δ)) ^ q⁻¹ ≤ a ^ ((n : ℝ)⁻¹) * t₁ ^ q⁻¹ := by
              have h1 := Real.rpow_le_rpow (mul_nonneg ht₁_pos.le (by linarith)) hy₂_ge hinvq_pos.le
              have h2 : (y r₂ ^ q) ^ q⁻¹ = y r₂ := by
                rw [← Real.rpow_mul (hy_nn r₂), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
              rw [h2] at h1
              exact h1.trans hy₂_le
            rw [Real.mul_rpow ht₁_pos.le (by linarith), mul_comm (t₁ ^ q⁻¹)] at hpow_le
            have h1δ_le : (1 - δ) ^ q⁻¹ ≤ a ^ ((n : ℝ)⁻¹) :=
              le_of_mul_le_mul_right hpow_le (Real.rpow_pos_of_pos ht₁_pos _)
            have hpow_n := Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1δ_le hn_pos.le
            rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul ha_nn,
              inv_mul_cancel₀ hn_pos.ne', Real.rpow_one,
              show q⁻¹ * (n : ℝ) = ((n - 1 : ℕ) : ℝ) by
                rw [hq_inv, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
                field_simp [hn_pos.ne'],
              Real.rpow_natCast] at hpow_n
            have hbern : 1 + ((n - 1 : ℕ) : ℝ) * (-δ) ≤ (1 + (-δ)) ^ (n - 1) :=
              one_add_mul_le_pow (by linarith) (n - 1)
            rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hbern
            have hpow_eq : (1 + (-δ)) ^ (n - 1) = (1 - δ) ^ (n - 1) := by ring
            linarith
          have hb_le : b ≤ ((n : ℝ) - 1) * δ := by linarith
          have ha_le : a ≤ 1 := by linarith
          have hy₁_ge : t₁ ^ q⁻¹ * (1 + u - δ) ^ q⁻¹ ≤ y r₁ := by
            have h1uδ : 0 ≤ 1 + u - δ := by linarith
            have hS₁ : t₁ * (1 + u - δ) ≤ y r₁ ^ q := by
              have hmul_u : t₁ * u = t₂ - t₁ := mul_div_cancel₀ _ ht₁_pos.ne'
              have hmul_δ : t₁ * δ = lam := mul_div_cancel₀ _ ht₁_pos.ne'
              have hmem : -lam ≤ y r₁ ^ q - t₂ := hr₁.1.2
              linarith
            have h1 := Real.rpow_le_rpow (mul_nonneg ht₁_pos.le h1uδ) hS₁ hinvq_pos.le
            rw [← Real.rpow_mul (hy_nn r₁), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one,
              Real.mul_rpow ht₁_pos.le h1uδ] at h1
            exact h1
          have hy₁_le : y r₁ ≤ t₁ ^ q⁻¹ *
              (1 + (((n : ℝ) - 1) * δ) ^ ((n : ℝ)⁻¹) * u ^ q⁻¹) := by
            have hsub := hy_sub_bound r₁ r₂ hr₁.1.1.1 hr₁₂ hr₂.1.1.2.le
            have hy₂_le := hy_bound_R r₂ hr₂.1.1
            have ha_rpow : a ^ ((n : ℝ)⁻¹) ≤ 1 :=
              Real.rpow_le_one ha_nn ha_le (inv_nonneg.2 hn_pos.le)
            have hb_rpow : b ^ ((n : ℝ)⁻¹) ≤ (((n : ℝ) - 1) * δ) ^ ((n : ℝ)⁻¹) :=
              Real.rpow_le_rpow hb_nn hb_le (inv_nonneg.2 hn_pos.le)
            have ht_diff : t₂ - t₁ = u * t₁ := (div_mul_cancel₀ (t₂ - t₁) ht₁_pos.ne').symm
            have h2 : y r₂ ≤ t₁ ^ q⁻¹ := by
              simpa using hy₂_le.trans (mul_le_mul_of_nonneg_right ha_rpow
                (Real.rpow_nonneg ht₁_pos.le _))
            have h3 : y r₁ - y r₂ ≤ (((n : ℝ) - 1) * δ) ^ ((n : ℝ)⁻¹) * (u * t₁) ^ q⁻¹ := by
              refine hsub.trans ?_
              rw [ht_diff]
              exact mul_le_mul_of_nonneg_right hb_rpow
                (Real.rpow_nonneg (mul_nonneg hu_pos.le ht₁_pos.le) _)
            rw [Real.mul_rpow hu_pos.le ht₁_pos.le] at h3
            linarith
          have hineq : (1 + u - δ) ^ q⁻¹ ≤
              1 + (((n : ℝ) - 1) * δ) ^ ((n : ℝ)⁻¹) * u ^ q⁻¹ :=
            le_of_mul_le_mul_left (hy₁_ge.trans hy₁_le) (Real.rpow_pos_of_pos ht₁_pos _)
          rw [hq_inv] at hineq
          have hu_C0 := critical_gap_algebra_bound hn hδ_pos hδ_bound hu_pos hineq
          calc t₂ - t₁ = u * t₁ := (div_mul_cancel₀ (t₂ - t₁) ht₁_pos.ne').symm
            _ ≤ (moserCriticalC0 n * δ) * t₁ := mul_le_mul_of_nonneg_right hu_C0 ht₁_pos.le
            _ = moserCriticalC0 n * lam := by
                dsimp only [δ]; rw [mul_assoc, div_mul_cancel₀ lam ht₁_pos.ne']
        set W : ℝ := moserCriticalC0 n * lam / (n : ℝ)
        set a₂ : ℝ := r₀ * Real.exp (-W)
        set b₂ : ℝ := r₀ * Real.exp W
        have ha₂_pos : 0 < a₂ := mul_pos hr₀.1.1.1 (Real.exp_pos _)
        have hW_nn : 0 ≤ W :=
          div_nonneg (mul_nonneg (moserCriticalC0_pos (n := n)).le hlam_pos.le) hn_pos.le
        have hab₂ : a₂ ≤ b₂ := mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (by linarith)) hr₀.1.1.1.le
        have hS₂_sub : S₂ ⊆ Icc a₂ b₂ := fun r hr ↦ by
          have hdiff : |tLog r - tLog r₀| ≤ moserCriticalC0 n * lam := by
            rcases lt_trichotomy r r₀ with hlt | rfl | hgt
            · rw [abs_of_nonneg (sub_nonneg.2 (mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos hR hr₀.1.1.1) (div_le_div_of_nonneg_left hR.le
                  hr.1.1.1 hlt.le)) hn_pos.le))]
              exact hgap r r₀ hr hr₀ hlt
            · simp [mul_nonneg (moserCriticalC0_pos (n := n)).le hlam_pos.le]
            · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (mul_le_mul_of_nonneg_left
                (Real.log_le_log (div_pos hR hr.1.1.1) (div_le_div_of_nonneg_left hR.le
                  hr₀.1.1.1 hgt.le)) hn_pos.le))]
              exact hgap r₀ r hr₀ hr hgt
          have hlog_abs : |Real.log (r / r₀)| ≤ W := by
            have hteq : tLog r - tLog r₀ = (n : ℝ) * Real.log (r₀ / r) := by
              dsimp only [tLog]
              rw [Real.log_div hR.ne' hr.1.1.1.ne', Real.log_div hR.ne' hr₀.1.1.1.ne',
                Real.log_div hr₀.1.1.1.ne' hr.1.1.1.ne']
              ring
            rw [hteq, abs_mul, abs_of_pos hn_pos,
              show r₀ / r = (r / r₀)⁻¹ by rw [inv_div], Real.log_inv, abs_neg] at hdiff
            simpa only [W] using (le_div_iff₀' hn_pos).2 hdiff
          have hlog_bounds := abs_le.1 hlog_abs
          constructor
          · have h1 : Real.exp (-W) ≤ r / r₀ :=
              (Real.le_log_iff_exp_le (div_pos hr.1.1.1 hr₀.1.1.1)).1 hlog_bounds.1
            exact ((le_div_iff₀ hr₀.1.1.1).1 h1).trans_eq' (mul_comm _ _)
          · have h2 : r / r₀ ≤ Real.exp W :=
              (Real.log_le_iff_le_exp (div_pos hr.1.1.1 hr₀.1.1.1)).1 hlog_bounds.2
            exact ((div_le_iff₀ hr₀.1.1.1).1 h2).trans_eq (mul_comm _ _)
        refine (lintegral_mono_set hS₂_sub).trans ?_
        rw [setLIntegral_Icc_inv ha₂_pos hab₂]
        have hratio : b₂ / a₂ = Real.exp (2 * W) := by
          dsimp only [a₂, b₂]
          rw [mul_div_mul_left _ _ hr₀.1.1.1.ne', ← Real.exp_sub, sub_neg_eq_add, two_mul]
        rw [hratio, Real.log_exp]
        dsimp only [W]
        rw [show 2 * (moserCriticalC0 n * lam / (n : ℝ)) = 2 * moserCriticalC0 n * lam / (n : ℝ)
          by ring]
      · rw [Set.not_nonempty_iff_eq_empty.1 hne]
        simp
    calc ∫⁻ r in S, ENNReal.ofReal (r⁻¹)
        ≤ ∫⁻ r in S₁ ∪ S₂, ENNReal.ofReal (r⁻¹) := lintegral_mono_set hS_sub
      _ ≤ (∫⁻ r in S₁, ENNReal.ofReal (r⁻¹)) + ∫⁻ r in S₂, ENNReal.ofReal (r⁻¹) :=
          lintegral_union_le _ _ _
      _ ≤ ENNReal.ofReal (2 * ((n : ℝ) - 1) * lam / (n : ℝ)) +
            ENNReal.ofReal (2 * moserCriticalC0 n * lam / (n : ℝ)) :=
          add_le_add hInt₁ hInt₂
      _ = ENNReal.ofReal ((2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * lam / (n : ℝ)) := by
          have h1_nn : 0 ≤ 2 * ((n : ℝ) - 1) * lam / (n : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn1_pos.le) hlam_pos.le) hn_pos.le
          have h2_nn : 0 ≤ 2 * moserCriticalC0 n * lam / (n : ℝ) :=
            div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (moserCriticalC0_pos (n := n)).le)
              hlam_pos.le) hn_pos.le
          rw [← ENNReal.ofReal_add h1_nn h2_nn]
          congr 1; ring
  have hg_meas : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((hg_anti.measurable.div_const M).pow_const _)))
  let A : ℕ → Set ℝ := fun k ↦
    Ioo 0 R ∩ {r : ℝ | -((k : ℝ) + 1) ≤ y r ^ q - tLog r ∧ y r ^ q - tLog r ≤ -(k : ℝ)}
  have hcover : Ioo 0 R ⊆ ⋃ k : ℕ, A k := fun r hr ↦ by
    have hle : y r ^ q - tLog r ≤ 0 := sub_nonpos.2 (hy_le_t r hr)
    set k : ℕ := Nat.floor (-(y r ^ q - tLog r))
    refine mem_iUnion.2 ⟨k, hr, ?_, ?_⟩
    · have hk := Nat.lt_floor_add_one (-(y r ^ q - tLog r))
      linarith
    · have hk := Nat.floor_le (neg_nonneg.2 hle)
      linarith
  have hrad_le :
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) *
        ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q)) ≤
      ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) * moserCriticalConstant n) := by
    have hpiece : ∀ k : ℕ,
        ∫⁻ r in A k, ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q)) ≤
        ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
          (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) :=
      fun k ↦ by
        have hm1 : Measurable y := (hg_anti.measurable.div_const M).const_mul _
        have hm2 : Measurable tLog :=
          measurable_const.mul (Real.measurable_log.comp (measurable_const.div measurable_id))
        have hA_meas : MeasurableSet (A k) := by
          change MeasurableSet (Ioo 0 R ∩ ({r : ℝ | -((k : ℝ) + 1) ≤ y r ^ q - tLog r} ∩
            {r : ℝ | y r ^ q - tLog r ≤ -(k : ℝ)}))
          exact measurableSet_Ioo.inter ((measurableSet_le measurable_const
            ((hm1.pow_const _).sub hm2)).inter (measurableSet_le ((hm1.pow_const _).sub hm2)
              measurable_const))
        have hmono_fn :
            ∫⁻ r in A k, ENNReal.ofReal (r ^ (n - 1)) *
              ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q)) ≤
            ∫⁻ r in A k, ENNReal.ofReal (R ^ (n : ℝ) * Real.exp (-(k : ℝ))) *
              ENNReal.ofReal (r⁻¹) := by
          refine setLIntegral_mono_ae' hA_meas (Eventually.of_forall fun r ⟨hr, _, hk_up⟩ ↦ ?_)
          rw [← ENNReal.ofReal_mul (pow_nonneg hr.1.le _),
            ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hR.le _) (Real.exp_pos _).le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hexp_eq : r ^ (n - 1) * Real.exp (moserCritExp n * gNorm r ^ q) =
              R ^ (n : ℝ) * Real.exp (y r ^ q - tLog r) * r⁻¹ := by
            have ht_exp : Real.exp (tLog r) = (R / r) ^ (n : ℝ) := by
              dsimp only [tLog]
              rw [mul_comm, Real.exp_mul, Real.exp_log (div_pos hR hr.1)]
            rw [hy_pow, Real.exp_sub, ht_exp, Real.div_rpow hR.le hr.1.le,
              ← Real.rpow_natCast r (n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
              Real.rpow_sub hr.1, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos hR _).ne', (Real.rpow_pos_of_pos hr.1 _).ne',
              hr.1.ne']
          rw [hexp_eq]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hk_up)
            (Real.rpow_nonneg hR.le _)) (inv_nonneg.2 hr.1.le)
        have hA_sub : A k ⊆ Ioo 0 R ∩ {r : ℝ | -((k : ℝ) + 1) ≤ y r ^ q - tLog r} :=
          fun _ hr ↦ ⟨hr.1, hr.2.1⟩
        calc ∫⁻ r in A k, ENNReal.ofReal (r ^ (n - 1)) *
                ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q))
            ≤ ∫⁻ r in A k, ENNReal.ofReal (R ^ (n : ℝ) * Real.exp (-(k : ℝ))) *
                ENNReal.ofReal (r⁻¹) := hmono_fn
          _ = ENNReal.ofReal (R ^ (n : ℝ) * Real.exp (-(k : ℝ))) *
                ∫⁻ r in A k, ENNReal.ofReal (r⁻¹) :=
              lintegral_const_mul _ (ENNReal.measurable_ofReal.comp measurable_inv)
          _ ≤ ENNReal.ofReal (R ^ (n : ℝ) * Real.exp (-(k : ℝ))) *
                ∫⁻ r in (Ioo 0 R ∩ {r : ℝ | -((k : ℝ) + 1) ≤ y r ^ q - tLog r}),
                  ENNReal.ofReal (r⁻¹) :=
              mul_le_mul_right (lintegral_mono_set hA_sub) _
          _ ≤ ENNReal.ofReal (R ^ (n : ℝ) * Real.exp (-(k : ℝ))) *
                ENNReal.ofReal ((2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) /
                  (n : ℝ)) :=
              mul_le_mul_right (hlayer_bound k) _
          _ = ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
                (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) *
                Real.exp (-(k : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
    have hsum_term :
        (∑' k : ℕ, ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
          (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ)))) =
        ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) * moserCriticalConstant n) := by
      have hs : Summable (fun k : ℕ ↦
          R ^ (n : ℝ) / (n : ℝ) * (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) *
            (((k : ℝ) + 1) * Real.exp (-(k : ℝ)))) :=
        summable_nat_add_one_mul_exp_neg.mul_left _
      have hof : (fun k : ℕ ↦ ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
          (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ)))) =
          fun k : ℕ ↦ ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
            (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) *
            (((k : ℝ) + 1) * Real.exp (-(k : ℝ)))) := by
        ext k; congr 1; ring
      rw [hof, ← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by
        have := moserCriticalC0_pos (n := n); positivity) hs, tsum_mul_left,
        moserCriticalConstant, ← mul_assoc]
    calc ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q))
        ≤ ∫⁻ r in ⋃ k : ℕ, A k, ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q)) :=
          lintegral_mono_set hcover
      _ ≤ ∑' k : ℕ, ∫⁻ r in A k, ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q)) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) *
            (2 * ((n : ℝ) - 1) + 2 * moserCriticalC0 n) * ((k : ℝ) + 1) * Real.exp (-(k : ℝ))) :=
          tsum_le_tsum hpiece
      _ = ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) * moserCriticalConstant n) := hsum_term
  have hω_enn : (n : ℝ≥0∞) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      ENNReal.ofReal (unitSphereArea n) := by
    rw [unitSphereArea_def, ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast,
      ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  have hvol_eq : unitSphereArea n * (R ^ (n : ℝ) / (n : ℝ) * moserCriticalConstant n) =
      moserCriticalConstant n * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rw [Measure.real_def, Measure.addHaar_ball_of_pos volume 0 hR, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hR.le _), finrank_euclideanSpace_fin,
      unitSphereArea_def, Real.rpow_natCast]
    field_simp [hn_pos.ne']
  rw [setLIntegral_fun_norm_ball (by omega : 0 < n) R hg_meas, hω_enn,
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  calc ENNReal.ofReal (unitSphereArea n) *
        ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (n - 1)) *
          ENNReal.ofReal (Real.exp (moserCritExp n * gNorm r ^ q))
      ≤ ENNReal.ofReal (unitSphereArea n) *
          ENNReal.ofReal (R ^ (n : ℝ) / (n : ℝ) * moserCriticalConstant n) :=
        mul_le_mul_right hrad_le _
    _ = ENNReal.ofReal (moserCriticalConstant n *
          volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R)) := by
        rw [← ENNReal.ofReal_mul hω_pos.le, hvol_eq]

end CriticalRadial1D

/-! ### 3. Critical Moser–Trudinger Inequality in `W^{1,n}_0(Ω)` -/

section CriticalMoserTrudingerInequality

private lemma setLIntegral_exp_criticalMoserTrudinger_le_ofTestFunction {n : ℕ} (hn : 2 ≤ n)
    [Fact (1 ≤ (n : ℝ≥0∞))] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M : ℝ} (hM : 0 < M) (φ : 𝓓(Ω, ℝ))
    (hφ : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ)‖ ≤ M) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (moserCritExp n *
          (|W1p.value (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ) x| / M) ^
            ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (moserCriticalConstant n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_two_le hn
  rcases eq_or_ne (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) 0 with hΩ0 | hΩ_ne
  · rw [setLIntegral_measure_zero _ _ hΩ0]; exact zero_le
  have hΩ_pos : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n))) := pos_iff_ne_zero.2 hΩ_ne
  have hΩ_fin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) ≠ ∞ := hΩ.measure_lt_top.ne
  set R : ℝ := symmetrizedRadius volume (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hR_pos : 0 < R := symmetrizedRadius_pos volume hΩ_pos hΩ_fin
  have hB : symmetrizedBall volume (Ω : Set (EuclideanSpace ℝ (Fin n))) = ball 0 R :=
    symmetrizedBall_eq_ball_symmetrizedRadius volume hΩ_fin
  have hp1 : (1 : ℝ≥0∞) < (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 < n)
  have hp_top : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  let uφ : W1p0 volume Ω (n : ℝ≥0∞) :=
    ⟨W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
  let uS : W1p0 volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞) :=
    W1p0.schwarzSymmetrization hΩ hp1 hp_top uφ
  obtain ⟨K, g, hg_nn, hg_anti, hg_lip_Ici, hg_zero, hval_ae⟩ :=
    W1p0.exists_lipschitz_radial_profile_ofTestFunction (μ := volume) hΩ hp1 hp_top φ
  have hg_lip : LipschitzOnWith K g (Icc 0 R) := hg_lip_Ici.mono fun _ hx ↦ hx.1
  have hval_ae' : ⇑(W1p.value (uS : W1p volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞)))
      =ᵐ[volume.restrict (ball 0 R)] fun x ↦ g ‖x‖ := by rwa [← hB]
  let F : ℝ≥0∞ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (Real.exp (moserCritExp n * (t.toReal / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  have hF_meas : Measurable F :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((ENNReal.measurable_toReal.div_const M).pow_const _)))
  have htransfer :
      (∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ENNReal.ofReal (Real.exp (moserCritExp n *
            (|W1p.value (uφ : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^
              ((n : ℝ) / ((n : ℝ) - 1))))) =
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (Real.exp (moserCritExp n * (g ‖x‖ / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) := by
    have h1 : ∀ y : ℝ, ENNReal.ofReal (Real.exp (moserCritExp n *
        (|y| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) = F ‖y‖ₑ := fun y ↦ by
      simp [F, Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg y)]
    simp_rw [h1]
    rw [← W1p0.setLIntegral_comp_enorm_schwarzSymmetrization hΩ hp1 hp_top uφ hF_meas, hB]
    refine lintegral_congr_ae ?_
    filter_upwards [hval_ae'] with x hx
    rw [hx, ← h1 (g ‖x‖), abs_of_nonneg (hg_nn ‖x‖)]
  have henergy :
      unitSphereArea n * ∫ r in Ioc 0 R, |deriv g r| ^ (n : ℝ) * r ^ (n - 1) ≤ M ^ (n : ℝ) := by
    rw [integral_radial_deriv_rpow_eq_gradient hn hR_pos
      (by rw [coe_symmetrizedBallOpens, hB]) hg_lip (hg_zero R le_rfl)
      (uS : W1p volume (symmetrizedBallOpens volume Ω) (n : ℝ≥0∞)) hval_ae']
    have hps := W1p0.integral_norm_gradient_schwarzSymmetrization_rpow_le hΩ hp1 hp_top uφ
    rw [ENNReal.toReal_natCast, ← coe_symmetrizedBallOpens] at hps
    have hgrad_int : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞)) x‖ ^ (n : ℝ) =
        ‖W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞))‖ ^ (n : ℝ) := by
      simpa [ENNReal.toReal_natCast] using Lp.integral_norm_rpow_eq_norm_rpow
        (zero_lt_one.trans hp1).ne' hp_top (W1p.gradient (uφ : W1p volume Ω (n : ℝ≥0∞)))
    exact hps.trans (hgrad_int.le.trans (Real.rpow_le_rpow (norm_nonneg _) hφ (Nat.cast_nonneg n)))
  have hΩ_ball : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    dsimp only [R]
    rw [Measure.real_def, Measure.real_def, addHaar_ball_symmetrizedRadius volume hΩ_fin]
  rw [htransfer, ← hΩ_ball]
  exact radial_critical_exp_setLIntegral_le hn hR_pos hM hg_nn hg_anti hg_lip (hg_zero R le_rfl)
    henergy

variable {n : ℕ} [Fact (1 ≤ (n : ℝ≥0∞))] {Ω : Opens (EuclideanSpace ℝ (Fin n))}

/-- **Critical Moser–Trudinger inequality (`ℝ≥0∞` form with gradient bound `M`).**
For `2 ≤ n`, bounded open `Ω ⊆ ℝⁿ`, `0 < M`, and `u ∈ W^{1,n}_0(Ω)` with `‖∇ u‖_{L^n(Ω)} ≤ M`,
`∫⁻ x in Ω, ENNReal.ofReal (exp (α_n (|u x| / M)^{n/(n-1)})) ≤ ENNReal.ofReal (C_MT(n) * |Ω|)`. -/
theorem setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M : ℝ} (hM : 0 < M) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (moserCritExp n *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (moserCriticalConstant n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨v_seq, hv_range, hv_lim⟩ := mem_closure_iff_seq_limit.1
    (show (u : W1p volume Ω (n : ℝ≥0∞)) ∈
        closure (range (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞))) by
      rw [← coe_w1p0Submodule]; exact u.2)
  choose φ hφ using hv_range
  have hval_lim : Tendsto (fun k ↦ W1p.value (v_seq k)) atTop
      (𝓝 (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      (W1p.valueL.continuous.tendsto _).comp hv_lim
  obtain ⟨ψ, hψ_mono, hψ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  let M_seq : ℕ → ℝ := fun k ↦ max M ‖W1p.gradient (v_seq (ψ k))‖
  have hM_pos : ∀ k, 0 < M_seq k := fun k ↦ hM.trans_le (le_max_left _ _)
  have hM_lim : Tendsto M_seq atTop (𝓝 M) := by
    have hgrad_lim : Tendsto (fun k ↦ ‖W1p.gradient (v_seq (ψ k))‖) atTop
        (𝓝 ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖) := by
      simpa only [Function.comp_def, W1p.gradientL_apply] using
        ((W1p.gradientL.continuous.norm.tendsto _).comp hv_lim).comp hψ_mono.tendsto_atTop
    simpa [M_seq, max_eq_left hu] using (tendsto_const_nhds (x := M)).max hgrad_lim
  let F_seq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun k x ↦
    ENNReal.ofReal (Real.exp (moserCritExp n *
      (|W1p.value (v_seq (ψ k)) x| / M_seq k) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  let F_lim : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (moserCritExp n *
      (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
  have hF_meas : ∀ k, AEMeasurable (F_seq k) (volume.restrict (Ω : Set _)) := fun k ↦
    (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul ((measurable_id.div_const (M_seq k)).pow_const _)))).comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).aemeasurable
  have hF_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      F_lim x = liminf (fun k ↦ F_seq k x) atTop := by
    filter_upwards [hψ_ae] with x hx
    have hpow : Tendsto
        (fun k ↦ (|W1p.value (v_seq (ψ k)) x| / M_seq k) ^ ((n : ℝ) / ((n : ℝ) - 1))) atTop
        (𝓝 ((|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1)))) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr (div_nonneg hn_pos.le hn1_pos.le)).tendsto _).comp
        (hx.abs.div hM_lim hM.ne')
    exact ((ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (hpow.const_mul (moserCritExp n)))).liminf_eq.symm
  have hstep : ∀ k, ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_seq k x ≤
      ENNReal.ofReal (moserCriticalConstant n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun k ↦ by
    have hgrad_le : ‖W1p.gradient (W1p.ofTestFunctionₗ volume Ω (n : ℝ≥0∞) (φ (ψ k)))‖ ≤
        M_seq k := by rw [hφ (ψ k)]; exact le_max_right _ _
    simpa only [F_seq, hφ (ψ k)] using setLIntegral_exp_criticalMoserTrudinger_le_ofTestFunction
      hn hΩ (hM_pos k) (φ (ψ k)) hgrad_le
  calc ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_lim x
      = ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), liminf (fun k ↦ F_seq k x) atTop :=
          lintegral_congr_ae hF_ae
    _ ≤ liminf (fun k ↦ ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), F_seq k x) atTop :=
          lintegral_liminf_le' hF_meas
    _ ≤ liminf (fun _ : ℕ ↦ ENNReal.ofReal (moserCriticalConstant n *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))) atTop :=
          liminf_le_liminf (Eventually.of_forall hstep)
    _ = ENNReal.ofReal (moserCriticalConstant n *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := liminf_const _

/-- **Critical Moser–Trudinger exponential integrability (`IntegrableOn`)** with gradient
upper bound `M`. -/
theorem integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M : ℝ} (hM : 0 < M) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    IntegrableOn (fun x ↦ Real.exp (moserCritExp n *
        (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ Real.exp (moserCritExp n *
        (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (volume.restrict (Ω : Set _)) :=
    ((Real.measurable_exp.comp
      (measurable_const.mul ((measurable_id.div_const M).pow_const _))).comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable _)).aemeasurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact (setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le hn hΩ hM u hu).trans_lt
    ENNReal.ofReal_lt_top

/-- **Critical Moser–Trudinger inequality (Bochner integral form with gradient bound `M`).** -/
theorem setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {M : ℝ} (hM : 0 < M) (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ M) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (moserCritExp n *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤
      moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hint := integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le hn hΩ hM u hu
  have hlint := setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le hn hΩ hM u hu
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)] at hlint
  have hrhs_nn : 0 ≤ moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    mul_nonneg (moserCriticalConstant_pos hn).le measureReal_nonneg
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hlint

/-- **Critical Moser–Trudinger inequality (`ℝ≥0∞` form on the unit gradient ball
`‖∇ u‖_{L^n(Ω)} ≤ 1`).** -/
theorem setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ENNReal.ofReal (Real.exp (moserCritExp n *
          |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1)))) ≤
      ENNReal.ofReal (moserCriticalConstant n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  simpa only [div_one] using
    setLIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le hn hΩ zero_lt_one u hu

/-- **Critical Moser–Trudinger exponential integrability (`IntegrableOn`) on the unit gradient
ball `‖∇ u‖_{L^n(Ω)} ≤ 1`.** -/
theorem integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    IntegrableOn (fun x ↦ Real.exp (moserCritExp n *
        |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1))))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [div_one] using
    integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le hn hΩ zero_lt_one u hu

/-- **Critical Moser–Trudinger inequality (Bochner integral form on the unit gradient ball
`‖∇ u‖_{L^n(Ω)} ≤ 1`).** -/
theorem setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        Real.exp (moserCritExp n *
          |W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| ^ ((n : ℝ) / ((n : ℝ) - 1))) ≤
      moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  simpa only [div_one] using
    setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le hn hΩ zero_lt_one u hu

/-- **Integrability of the critical truncated exponential on the unit gradient ball.** -/
theorem integrableOn_truncatedMoserExp_critical_of_norm_gradient_le_one (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    IntegrableOn (fun x ↦ truncatedMoserExp n (moserCritExp n)
        (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x))
      (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ truncatedMoserExp n (moserCritExp n)
        (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x))
      (volume.restrict (Ω : Set _)) := by
    have hcont : Continuous (truncatedMoserExp n (moserCritExp n)) := by
      have hq : 0 ≤ (n : ℝ) / ((n : ℝ) - 1) := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        exact div_nonneg hn_pos.le hn1_pos.le
      have harg : Continuous fun y : ℝ ↦
          moserCritExp n * |y| ^ ((n : ℝ) / ((n : ℝ) - 1)) :=
        continuous_const.mul ((continuous_id.abs).rpow_const fun _ ↦ Or.inr hq)
      have hsum : Continuous fun y : ℝ ↦ ∑ k ∈ Finset.range (n - 1),
          (moserCritExp n * |y| ^ ((n : ℝ) / ((n : ℝ) - 1))) ^ k / (k.factorial : ℝ) :=
        continuous_finsetSum _ fun k _ ↦ (harg.pow k).div_const _
      exact (Real.continuous_exp.comp harg).sub hsum
    exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
  refine (integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le_one hn hΩ u hu).mono'
    hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (truncatedMoserExp_nonneg (moserCritExp_pos (by omega)).le _)]
  exact truncatedMoserExp_le_exp (moserCritExp_pos (by omega)).le _

/-- **Energy-scaled critical truncated Moser–Trudinger inequality.**
For `2 ≤ n`, bounded open `Ω ⊆ ℝⁿ`, and `u ∈ W^{1,n}_0(Ω)` with `‖∇ u‖_{L^n(Ω)} ≤ 1`,
`∫_Ω truncatedMoserExp n (α_n) u ≤ moserCriticalConstant n · |Ω| · ∫_Ω ‖∇ u‖^n`. -/
theorem setIntegral_truncatedMoserExp_critical_le (hn : 2 ≤ n)
    (hΩ : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (u : W1p0 volume Ω (n : ℝ≥0∞))
    (hu : ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ≤ 1) :
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        truncatedMoserExp n (moserCritExp n) (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x) ≤
      moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞)) x‖ ^ (n : ℝ) := by
  have hα0 : 0 ≤ moserCritExp n := (moserCritExp_pos (by omega)).le
  have hint := integrableOn_truncatedMoserExp_critical_of_norm_gradient_le_one hn hΩ u hu
  have hgrad_int :
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞)) x‖ ^ (n : ℝ) =
      ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖ ^ (n : ℝ) := by
    simpa [ENNReal.toReal_natCast] using Lp.integral_norm_rpow_eq_norm_rpow
      (by exact_mod_cast (by omega : n ≠ 0)) (ENNReal.natCast_ne_top n)
      (W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞)))
  rw [hgrad_int]
  set c : ℝ := ‖W1p.gradient (u : W1p volume Ω (n : ℝ≥0∞))‖
  have hc_nn : 0 ≤ c := norm_nonneg _
  have hscaled : ∀ M : ℝ, 0 < M → M ≤ 1 → c ≤ M →
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          truncatedMoserExp n (moserCritExp n) (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x) ≤
        M ^ n * (moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
    intro M hM0 hM1 hcM
    have hle := setIntegral_exp_criticalMoserTrudinger_le_of_norm_gradient_le hn hΩ hM0 u hcM
    have hint_exp := integrableOn_exp_criticalMoserTrudinger_of_norm_gradient_le hn hΩ hM0 u hcM
    have hpt : ∀ x, truncatedMoserExp n (moserCritExp n)
          (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x) ≤
        M ^ n * Real.exp (moserCritExp n *
          (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) := by
      intro x
      refine (truncatedMoserExp_le_pow_mul_div hn hα0 hM0 hM1 _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hM0.le n)
      have h1 := truncatedMoserExp_le_exp (n := n) hα0
        (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x / M)
      rwa [abs_div, abs_of_pos hM0] at h1
    calc ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            truncatedMoserExp n (moserCritExp n) (W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x)
        ≤ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            M ^ n * Real.exp (moserCritExp n *
              (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) :=
          integral_mono hint (hint_exp.const_mul _) hpt
      _ = M ^ n * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            Real.exp (moserCritExp n *
              (|W1p.value (u : W1p volume Ω (n : ℝ≥0∞)) x| / M) ^ ((n : ℝ) / ((n : ℝ) - 1))) :=
          integral_const_mul _ _
      _ ≤ M ^ n * (moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
          mul_le_mul_of_nonneg_left hle (pow_nonneg hM0.le n)
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · have hc_zero : c = 0 := hc0.symm
    rw [hc_zero, Real.zero_rpow (by exact_mod_cast (by omega : n ≠ 0)), mul_zero]
    have htend : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ n *
        (moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))))
        atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k ↦ by rw [one_div]
      simpa [zero_pow (by omega : n ≠ 0)] using
        (hinv.pow n).mul_const
          (moserCriticalConstant n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))))
    refine ge_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hk_pos : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hk_le1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact hscaled _ hk_pos hk_le1 (by linarith)
  · rw [Real.rpow_natCast]
    exact (hscaled c hc_pos hu le_rfl).trans_eq (mul_comm _ _)

end CriticalMoserTrudingerInequality

end SobolevSymmetrization

end

