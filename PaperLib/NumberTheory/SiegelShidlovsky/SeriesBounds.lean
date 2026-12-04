module

public import PaperLib.NumberTheory.SiegelShidlovsky.DiffEq
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Stirling-Free Factorial Bounds and Analytic $E$-Series Calculus

This module collects elementary factorial estimates, super-exponential summability criteria,
termwise complex differentiation of $E$-series via `hasDerivAt_tsum_of_isPreconnected`,
polynomial-power-series multiplication, an identity theorem for $E$-series, and the passage from
pointwise cleared linear ODEs to formal power-series identities in `PowerSeries ℂ`.
-/

public section

open Finset Filter Polynomial

namespace SiegelShidlovsky

/-! ### Elementary Factorial, Growth, and $E$-Series Calculus -/

/-- Stirling-free lower bound on factorials: $(n + 1)^n \le e^{n + 1} \cdot n!$ for all $n$. -/
theorem pow_succ_le_exp_mul_factorial (n : ℕ) :
    ((n + 1 : ℝ) ^ n) ≤ Real.exp (n + 1) * (n.factorial : ℝ) := by
  have hnonneg : (0 : ℝ) ≤ (n + 1 : ℝ) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hnonneg (n + 2)
  have hmem : n + 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hsingle : (n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp (n + 1) :=
    (Finset.single_le_sum (fun k _ ↦ by positivity) hmem).trans hsum
  have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hdiv : (n + 1 : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n + 1) := by
    have hEq : (n + 1 : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        (n + 1 : ℝ) ^ n / (n.factorial : ℝ) := by
      rw [pow_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      exact mul_div_mul_left _ _ hn1.ne'
    rwa [← hEq]
  exact (div_le_iff₀ hfac).mp hdiv

/-- Elementary upper bound on factorials: $n! \le (n + 1)^n$ for all $n$. -/
theorem factorial_le_succ_pow (n : ℕ) : (n.factorial : ℝ) ≤ (n + 1 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
      _ ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((k : ℝ) + 1) ^ (k + 1) := (pow_succ' _ k).symm
      _ ≤ ((k : ℝ) + 1 + 1) ^ (k + 1) := by
          gcongr
          linarith

/-- Any exponential sequence $B^n$ ($B \ge 1$) is dominated by $C (n + 1)^{\varepsilon n}$ for any
$\varepsilon > 0$. -/
theorem exists_const_pow_le_succ_rpow_mul {B : ℝ} (hB : 1 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, B ^ n ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (B ^ ε⁻¹)
  have hB0 : 0 < B := by linarith
  refine ⟨B ^ N, pow_pos hB0 N, fun n ↦ ?_⟩
  by_cases hn : n < N
  · calc B ^ n
      _ ≤ B ^ N * 1 := by linarith [pow_le_pow_right₀ hB hn.le]
      _ ≤ B ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
          (pow_nonneg hB0.le N)
  · push Not at hn
    have hBN : B ≤ (n + 1 : ℝ) ^ ε := by
      have h1 : B ^ ε⁻¹ < (n + 1 : ℝ) := by
        calc B ^ ε⁻¹
          _ < (N : ℝ) := hN
          _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
          _ < (n + 1 : ℝ) := by linarith
      have h2 : (B ^ ε⁻¹) ^ ε ≤ (n + 1 : ℝ) ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h1.le hε.le
      rwa [← Real.rpow_mul hB0.le, inv_mul_cancel₀ hε.ne', Real.rpow_one] at h2
    have hpow_n : B ^ n ≤ ((n + 1 : ℝ) ^ ε) ^ n := pow_le_pow_left₀ hB0.le hBN n
    rw [← Real.rpow_natCast ((n + 1 : ℝ) ^ ε) n,
      ← Real.rpow_mul (by linarith [Nat.cast_nonneg (α := ℝ) n])] at hpow_n
    calc B ^ n
      _ ≤ 1 * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by linarith
      _ ≤ B ^ N * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hB) (by positivity)

/-- For any $B \ge 0$ and $\alpha > 0$, the super-exponentially decaying series
$\sum_{n=0}^\infty B^n / (n + 1)^{\alpha n}$ is summable. -/
theorem summable_pow_div_succ_rpow {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) :
    Summable (fun n : ℕ ↦ B ^ n / ((n + 1 : ℝ) ^ (α * (n : ℝ)))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * B) ^ α⁻¹)
  refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (n + 1 : ℝ) ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos hpos _
  rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hB n) hden_pos.le)]
  have h2B : 2 * B ≤ (n + 1 : ℝ) ^ α := by
    have h1 : (2 * B) ^ α⁻¹ < (n + 1 : ℝ) := by
      calc (2 * B) ^ α⁻¹
        _ < (N : ℝ) := hN
        _ ≤ (n : ℝ) := Nat.cast_le.mpr hn
        _ < (n + 1 : ℝ) := by linarith
    have h2 : ((2 * B) ^ α⁻¹) ^ α ≤ (n + 1 : ℝ) ^ α :=
      Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) h1.le hα.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα.ne', Real.rpow_one] at h2
  have hpow : (2 * B) ^ n ≤ (n + 1 : ℝ) ^ (α * (n : ℝ)) := by
    calc (2 * B) ^ n
      _ ≤ ((n + 1 : ℝ) ^ α) ^ n := pow_le_pow_left₀ (by positivity) h2B n
      _ = (n + 1 : ℝ) ^ (α * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]
  rw [div_le_iff₀ hden_pos]
  calc B ^ n
    _ = (1 / 2 : ℝ) ^ n * (2 * B) ^ n := by
        rw [← mul_pow]
        congr 1
        ring
    _ ≤ (1 / 2 : ℝ) ^ n * (n + 1 : ℝ) ^ (α * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)

/-- Absolute summability of any $E$-series on every disk of radius $R \ge 0$. -/
theorem summable_eSeries_norm {a : ℕ → ℂ}
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun n : ℕ ↦ ‖a n / (n.factorial : ℂ)‖ * R ^ n) := by
  obtain ⟨C, hC, hbound⟩ := hgrow (1 / 2) (by norm_num)
  have hdom : Summable (fun n : ℕ ↦
      (C * Real.exp 1) * ((Real.exp 1 * R) ^ n / ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))))) :=
    (summable_pow_div_succ_rpow (B := Real.exp 1 * R) (α := 1 / 2)
      (by positivity) (by norm_num)).mul_left (C * Real.exp 1)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hinv_fac : (1 : ℝ) / (n.factorial : ℝ) ≤ Real.exp (n + 1) / ((n + 1 : ℝ) ^ n) := by
    rw [div_le_div_iff₀ hfac_pos (pow_pos hpos n), one_mul]
    exact pow_succ_le_exp_mul_factorial n
  have hhalf : ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) / ((n + 1 : ℝ) ^ n) =
      1 / ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) := by
    have hmul : ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) *
        ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) = (n + 1 : ℝ) ^ n := by
      rw [← Real.rpow_add hpos, ← Real.rpow_natCast]
      congr 1
      ring
    rw [div_eq_div_iff (pow_pos hpos n).ne' (Real.rpow_pos_of_pos hpos _).ne', one_mul, hmul]
  have hexp : Real.exp ((n : ℝ) + 1) = Real.exp 1 * (Real.exp 1) ^ n := by
    rw [Real.exp_add, mul_comm, ← Real.exp_nat_mul, mul_one]
  calc ‖a n / (n.factorial : ℂ)‖ * R ^ n
    _ = ‖a n‖ * (1 / (n.factorial : ℝ)) * R ^ n := by
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv, one_div]
    _ ≤ (C * ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)))) *
          (Real.exp (n + 1) / ((n + 1 : ℝ) ^ n)) * R ^ n := by
        gcongr
        exact hbound n
    _ = (C * Real.exp 1) *
          ((Real.exp 1 * R) ^ n / ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)))) := by
        rw [hexp, mul_pow]
        calc C * (n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)) *
              (Real.exp 1 * Real.exp 1 ^ n / (n + 1 : ℝ) ^ n) * R ^ n
          _ = C * Real.exp 1 * (Real.exp 1 ^ n * R ^ n) *
              (((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ))) / ((n + 1 : ℝ) ^ n)) := by ring
          _ = C * Real.exp 1 * (Real.exp 1 ^ n * R ^ n) *
              (1 / ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)))) := by rw [hhalf]
          _ = (C * Real.exp 1) *
              (Real.exp 1 ^ n * R ^ n / ((n + 1 : ℝ) ^ ((1 / 2 : ℝ) * (n : ℝ)))) := by ring

/-- Shift closure of the $E$-function coefficient growth condition. -/
private lemma eSeries_growth_shift {a : ℕ → ℂ}
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a (n + 1)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hgrow (ε / 2) (by linarith)
  -- Bound `(n + 2)^((ε/2)*(n+1)) ≤ (2 * (n + 1))^((ε/2)*(n+1)) ≤ C₃ * (n + 1)^(ε * n)`.
  have hbase : ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ n : ℕ, ((2 : ℝ) ^ (ε / 2)) ^ (n + 1) * ((n + 1 : ℝ) ^ (ε / 2)) ≤
        C₃ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by
    have hB : 1 ≤ (2 : ℝ) ^ (ε / 2) * 2 := by
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (ε / 2) := Real.one_le_rpow (by norm_num) (by positivity)
      linarith
    obtain ⟨C₄, hC₄, h4⟩ := exists_const_pow_le_succ_rpow_mul hB (show 0 < ε / 4 by linarith)
    -- Also `(n + 1)^(ε / 2) ≤ C₅ * (n + 1)^((ε / 4) * n)` (for `n ≥ 2`, `ε/2 ≤ (ε/4)*n`).
    refine ⟨(2 : ℝ) ^ (ε / 2) * C₄ * (3 : ℝ) ^ (ε / 2), by positivity, fun n ↦ ?_⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hA : ((2 : ℝ) ^ (ε / 2)) ^ n ≤ C₄ * ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by
      calc ((2 : ℝ) ^ (ε / 2)) ^ n
        _ ≤ ((2 : ℝ) ^ (ε / 2) * 2) ^ n := by
            gcongr
            have : (0 : ℝ) ≤ (2 : ℝ) ^ (ε / 2) := by positivity
            linarith
        _ ≤ C₄ * ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ))) := h4 n
    have hB' : (n + 1 : ℝ) ^ (ε / 2) ≤ (3 : ℝ) ^ (ε / 2) * ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by
      by_cases hn : n < 2
      · have hle3 : (n + 1 : ℝ) ≤ 3 := by
          have : n ≤ 2 := hn.le
          exact_mod_cast Nat.add_le_add_right this 1
        have h1' : (n + 1 : ℝ) ^ (ε / 2) ≤ (3 : ℝ) ^ (ε / 2) :=
          Real.rpow_le_rpow hpos.le hle3 (by positivity)
        have h2' : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        nlinarith [Real.rpow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) (ε / 2)]
      · push Not at hn
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp : ε / 2 ≤ (ε / 4) * (n : ℝ) := by nlinarith
        have h1' : (n + 1 : ℝ) ^ (ε / 2) ≤ (n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hexp
        have h3 : (1 : ℝ) ≤ (3 : ℝ) ^ (ε / 2) := Real.one_le_rpow (by norm_num) (by positivity)
        nlinarith [Real.rpow_pos_of_pos hpos ((ε / 4) * (n : ℝ))]
    calc ((2 : ℝ) ^ (ε / 2)) ^ (n + 1) * ((n + 1 : ℝ) ^ (ε / 2))
      _ = (2 : ℝ) ^ (ε / 2) * (((2 : ℝ) ^ (ε / 2)) ^ n * ((n + 1 : ℝ) ^ (ε / 2))) := by
          rw [pow_succ']; ring
      _ ≤ (2 : ℝ) ^ (ε / 2) *
          ((C₄ * ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ)))) *
            ((3 : ℝ) ^ (ε / 2) * ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ))))) := by
          gcongr
      _ = (2 : ℝ) ^ (ε / 2) * C₄ * (3 : ℝ) ^ (ε / 2) *
          ((n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ)) * (n + 1 : ℝ) ^ ((ε / 4) * (n : ℝ))) := by ring
      _ = (2 : ℝ) ^ (ε / 2) * C₄ * (3 : ℝ) ^ (ε / 2) *
          ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by
          congr 1
          rw [← Real.rpow_add hpos]
          congr 1
          ring
  obtain ⟨C₃, hC₃, h3⟩ := hbase
  refine ⟨C₁ * C₃, mul_pos hC₁ hC₃, fun n ↦ ?_⟩
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hle : ((n + 1 : ℕ) + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by push_cast; linarith
  calc ‖a (n + 1)‖
    _ ≤ C₁ * (((n + 1 : ℕ) + 1 : ℝ) ^ ((ε / 2) * ((n + 1 : ℕ) : ℝ))) := h1 (n + 1)
    _ ≤ C₁ * ((2 * (n + 1 : ℝ)) ^ ((ε / 2) * ((n + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = C₁ * (((2 : ℝ) ^ (ε / 2)) ^ (n + 1) * ((n + 1 : ℝ) ^ (ε / 2)) *
          ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) := by
        congr 1
        rw [Real.mul_rpow (by norm_num) hpos.le,
          Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_assoc]
        congr 1
        rw [← Real.rpow_add hpos]
        congr 1
        push_cast
        ring
    _ ≤ C₁ * ((C₃ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) *
          ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (h3 n) (by positivity)) hC₁.le
    _ = (C₁ * C₃) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
        have hmul : (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) *
            (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) = (n + 1 : ℝ) ^ (ε * (n : ℝ)) := by
          rw [← Real.rpow_add hpos]
          congr 1
          ring
        calc C₁ * ((C₃ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) *
              ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))))
          _ = (C₁ * C₃) * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) *
              (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by ring
          _ = (C₁ * C₃) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [hmul]

/-- Termwise complex differentiation of an $E$-series at every $z \in \mathbb{C}$. -/
theorem hasDerivAt_eSeries {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) (f z))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (z : ℂ) :
    HasDerivAt f (∑' n : ℕ, a (n + 1) / (n.factorial : ℂ) * z ^ n) z := by
  let R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  let g : ℕ → ℂ → ℂ := fun n w ↦ a n / (n.factorial : ℂ) * w ^ n
  let g' : ℕ → ℂ → ℂ := fun n w ↦
    match n with
    | 0 => 0
    | k + 1 => a (k + 1) / (k.factorial : ℂ) * w ^ k
  let u : ℕ → ℝ := fun n ↦
    match n with
    | 0 => 0
    | k + 1 => ‖a (k + 1) / (k.factorial : ℂ)‖ * R ^ k
  have hu : Summable u := by
    have hshift := summable_eSeries_norm (eSeries_growth_shift hgrow) R hR
    exact (summable_nat_add_iff 1).mp (by simpa [u] using hshift)
  have hg_deriv : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 0 R → HasDerivAt (g n) (g' n w) w := by
    intro n w _
    cases n with
    | zero =>
      simpa [g, g'] using hasDerivAt_const w (a 0 / (Nat.factorial 0 : ℂ))
    | succ k =>
      have hpow := (hasDerivAt_pow (k + 1) w).const_mul (a (k + 1) / ((k + 1).factorial : ℂ))
      convert hpow using 1
      simp only [g', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Nat.add_sub_cancel]
      have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      have hkfac : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp
  have hg_bound : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball 0 R → ‖g' n w‖ ≤ u n := by
    intro n w hw
    cases n with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, norm_mul, norm_pow]
      have hwR : ‖w‖ ≤ R := by
        simpa [Metric.mem_ball, dist_zero_right] using (Metric.mem_ball.mp hw).le
      gcongr
  have hg0 : Summable (fun n ↦ g n 0) := (hsum 0).summable
  have hmem0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    simp only [Metric.mem_ball, dist_self]
    positivity
  have hmemz : z ∈ Metric.ball (0 : ℂ) R := by simp [R, Metric.mem_ball, dist_zero_right]
  have hd := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound hmem0 hg0 hmemz
  have hfeq : (fun w ↦ ∑' n, g n w) = f := funext fun w ↦ (hsum w).tsum_eq
  have hsum_g' : Summable (fun n ↦ g' n z) :=
    Summable.of_norm_bounded hu fun n ↦ hg_bound n z hmemz
  have hderiv_eq : (∑' n, g' n z) = ∑' k, a (k + 1) / (k.factorial : ℂ) * z ^ k := by
    rw [hsum_g'.tsum_eq_zero_add]
    simp [g']
  rwa [hfeq, hderiv_eq] at hd

/-- Termwise derivative `HasSum` for an $E$-series. -/
theorem hasSum_eSeries_deriv {a : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) (f z))
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (z : ℂ) :
    HasSum (fun n : ℕ ↦ a (n + 1) / (n.factorial : ℂ) * z ^ n) (deriv f z) := by
  have hd := hasDerivAt_eSeries hsum hgrow z
  rw [hd.deriv]
  have hsn : Summable (fun n : ℕ ↦ ‖a (n + 1) / (n.factorial : ℂ) * z ^ n‖) := by
    simpa only [norm_mul, norm_pow] using
      summable_eSeries_norm (eSeries_growth_shift hgrow) ‖z‖ (norm_nonneg z)
  exact hsn.of_norm.hasSum

/-- Multiplying a formal power series by a polynomial preserves pointwise `HasSum` evaluation. -/
theorem hasSum_poly_mul_powerSeries (P : Polynomial ℂ) (S : PowerSeries ℂ) {z v : ℂ}
    (hv : HasSum (fun n : ℕ ↦ PowerSeries.coeff n S * z ^ n) v) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((P : PowerSeries ℂ) * S) * z ^ n) (P.eval z * v) := by
  have hpow : ∀ k : ℕ, HasSum
      (fun n : ℕ ↦ PowerSeries.coeff n (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) *
        z ^ n)
      (z ^ k * v) := by
    intro k
    have hcoeff : ∀ n : ℕ,
        PowerSeries.coeff (n + k) (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) =
          PowerSeries.coeff n S := by
      intro n
      rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul]
    have hzero : ∀ n : ℕ, n < k →
        PowerSeries.coeff n (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) = 0 := by
      intro n hn
      rw [Polynomial.coe_pow, Polynomial.coe_X, PowerSeries.coeff_X_pow_mul']
      simp only [not_le.mpr hn, ↓reduceIte]
    rw [← hasSum_nat_add_iff' k]
    have hzero_sum : ∑ i ∈ Finset.range k,
        PowerSeries.coeff i (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) * z ^ i =
        0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [hzero i (Finset.mem_range.mp hi), zero_mul]
    rw [hzero_sum, sub_zero]
    have hterm : (fun n : ℕ ↦
        PowerSeries.coeff (n + k) (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) *
          z ^ (n + k)) =
        fun n : ℕ ↦ z ^ k * (PowerSeries.coeff n S * z ^ n) := by
      funext n
      rw [hcoeff n, pow_add]
      ring
    rw [hterm]
    exact hv.mul_left (z ^ k)
  have hPeq : P = ∑ k ∈ Finset.range (P.natDegree + 1),
      Polynomial.C (P.coeff k) * Polynomial.X ^ k :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have hsum_terms : HasSum
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k *
          (PowerSeries.coeff n (((Polynomial.X ^ k : Polynomial ℂ) : PowerSeries ℂ) * S) * z ^ n))
      (∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (z ^ k * v)) :=
    hasSum_sum fun k _ ↦ (hpow k).mul_left (P.coeff k)
  convert hsum_terms using 1
  · funext n
    conv_lhs => rw [hPeq]
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C,
      mul_assoc, PowerSeries.coeff_C_mul]
    ring
  · rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Identity theorem for $E$-series**: if an $E$-series sums to $0$ everywhere on $\mathbb{C}$,
all of its Taylor coefficients vanish. -/
theorem eSeries_eq_zero_of_hasSum_zero {a : ℕ → ℂ}
    (hsum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ a n / (n.factorial : ℂ) * z ^ n) 0)
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :
    ∀ n : ℕ, a n = 0 := by
  intro n
  induction n generalizing a with
  | zero =>
    have h0 := (hsum 0).tsum_eq
    rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])] at h0
    simpa using h0
  | succ k ih =>
    have hderiv : ∀ z : ℂ,
        HasSum (fun m : ℕ ↦ a (m + 1) / (m.factorial : ℂ) * z ^ m) 0 := by
      intro z
      have hd := hasSum_eSeries_deriv (f := fun _ ↦ 0) hsum hgrow z
      simpa using hd
    exact ih hderiv (eSeries_growth_shift hgrow)

/-- Coefficient growth bound for multiplying a power series by a polynomial. -/
private lemma eSeries_growth_poly_mul (P : Polynomial ℂ) (S : PowerSeries ℂ)
    (hgrow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖PowerSeries.coeff n S * (n.factorial : ℂ)‖ ≤
        C * ((n + 1 : ℝ) ^ (ε * (n : ℝ)))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖PowerSeries.coeff n ((P : PowerSeries ℂ) * S) * (n.factorial : ℂ)‖ ≤
        C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
  intro ε hε
  obtain ⟨C₁, hC₁, h1⟩ := hgrow (ε / 2) (by linarith)
  let D : ℕ := P.natDegree
  let M : ℝ := ∑ k ∈ Finset.range (D + 1), ‖P.coeff k‖
  -- Bound `(n + 1)^D ≤ C₂ * (n + 1)^((ε / 2) * n)`.
  have hpoly_grow : ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ n : ℕ, (n + 1 : ℝ) ^ D ≤ C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (D : ℝ) / ε)
    refine ⟨((N + 1 : ℝ) ^ D), by positivity, fun n ↦ ?_⟩
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    by_cases hn : n < N
    · have hle : (n + 1 : ℝ) ^ D ≤ (N + 1 : ℝ) ^ D :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn.le 1) D
      have h1' : (1 : ℝ) ≤ (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) :=
        Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ (N + 1 : ℝ) by positivity) D]
    · push Not at hn
      have hDn : (D : ℝ) ≤ (ε / 2) * (n : ℝ) := by
        have hlt : 2 * (D : ℝ) / ε < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
        have := (div_lt_iff₀ hε).mp hlt
        linarith
      have hle : (n + 1 : ℝ) ^ D ≤ (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le
          (by linarith [Nat.cast_nonneg (α := ℝ) n]) hDn
      have hN1 : (1 : ℝ) ≤ (N + 1 : ℝ) ^ D := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) N])
      nlinarith [Real.rpow_pos_of_pos hpos ((ε / 2) * (n : ℝ))]
  obtain ⟨C₂, hC₂, h2⟩ := hpoly_grow
  refine ⟨(M + 1) * C₁ * C₂, by positivity, fun n ↦ ?_⟩
  have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcoeff_eq : PowerSeries.coeff n ((P : PowerSeries ℂ) * S) =
      ∑ k ∈ Finset.range (D + 1),
        if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (P : PowerSeries ℂ) * PowerSeries.coeff j S)]
    have hsub1 : Finset.range (n + 1) ⊆ Finset.range (max n D + 1) :=
      Finset.range_mono (by omega)
    have hsub2 : Finset.range (D + 1) ⊆ Finset.range (max n D + 1) :=
      Finset.range_mono (by omega)
    have hsum1 : ∑ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k (P : PowerSeries ℂ) * PowerSeries.coeff (n - k) S =
        ∑ k ∈ Finset.range (max n D + 1),
          if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0 := by
      rw [← Finset.sum_subset hsub1 (fun k _ hnot ↦ by
        have hkn : ¬ k ≤ n := by have := Finset.mem_range.not.mp hnot; omega
        simp only [hkn, ↓reduceIte])]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [hkn, ↓reduceIte, Polynomial.coeff_coe]
    have hsum2 : ∑ k ∈ Finset.range (D + 1),
        (if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0) =
        ∑ k ∈ Finset.range (max n D + 1),
          if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0 := by
      refine Finset.sum_subset hsub2 fun k _ hnot ↦ ?_
      have hk_gt : D < k := by
        have := Finset.mem_range.not.mp hnot
        omega
      split_ifs
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk_gt, zero_mul]
      · rfl
    exact hsum1.trans hsum2.symm
  rw [hcoeff_eq, Finset.sum_mul]
  calc ‖∑ k ∈ Finset.range (D + 1),
        (if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0) * (n.factorial : ℂ)‖
    _ ≤ ∑ k ∈ Finset.range (D + 1),
        ‖(if k ≤ n then P.coeff k * PowerSeries.coeff (n - k) S else 0) * (n.factorial : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (D + 1),
        ‖P.coeff k‖ * (C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) * (n + 1 : ℝ) ^ D) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        split_ifs with hkn
        · have hfac_ratio : (n.factorial : ℝ) ≤
              ((n - k).factorial : ℝ) * (n + 1 : ℝ) ^ k := by
            have hstep : ∀ j : ℕ, j ≤ k → ((n - k + j).factorial : ℝ) ≤
                ((n - k).factorial : ℝ) * (n + 1 : ℝ) ^ j := by
              intro j hj
              induction j with
              | zero => simp
              | succ j ih =>
                rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, pow_succ]
                have hlt : ((n - k + j + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
                  exact_mod_cast (show n - k + j + 1 ≤ n + 1 by omega)
                calc ((n - k + j + 1 : ℕ) : ℝ) * ((n - k + j).factorial : ℝ)
                  _ ≤ (n + 1 : ℝ) * (((n - k).factorial : ℝ) * (n + 1 : ℝ) ^ j) :=
                      mul_le_mul hlt (ih (by omega)) (by positivity) (by positivity)
                  _ = ((n - k).factorial : ℝ) * ((n + 1 : ℝ) ^ j * (n + 1 : ℝ)) := by ring
            have h := hstep k le_rfl
            rwa [Nat.sub_add_cancel hkn] at h
          have hpow_le : (n + 1 : ℝ) ^ k ≤ (n + 1 : ℝ) ^ D :=
            pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hkD
          have hsub_le : ((n - k + 1 : ℕ) : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)) ≤
              (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) := by
            have h1' : ((n - k + 1 : ℕ) : ℝ) ≤ (n + 1 : ℝ) := by
              exact_mod_cast Nat.add_le_add_right (Nat.sub_le n k) 1
            have h2' : (ε / 2) * ((n - k : ℕ) : ℝ) ≤ (ε / 2) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le n k) (by positivity)
            calc ((n - k + 1 : ℕ) : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ))
              _ ≤ (n + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ)) :=
                  Real.rpow_le_rpow (by positivity) h1' (by positivity)
              _ ≤ (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) :=
                  Real.rpow_le_rpow_of_exponent_le
                    (by linarith [Nat.cast_nonneg (α := ℝ) n]) h2'
          have hSnk : ‖PowerSeries.coeff (n - k) S‖ * ((n - k).factorial : ℝ) ≤
              C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by
            have hraw := h1 (n - k)
            rw [norm_mul, Complex.norm_natCast] at hraw
            calc ‖PowerSeries.coeff (n - k) S‖ * ((n - k).factorial : ℝ)
              _ ≤ C₁ * (((n - k : ℕ) + 1 : ℝ) ^ ((ε / 2) * ((n - k : ℕ) : ℝ))) := hraw
              _ ≤ C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by
                  gcongr
                  simpa using hsub_le
          rw [norm_mul, norm_mul, Complex.norm_natCast]
          calc ‖P.coeff k‖ * ‖PowerSeries.coeff (n - k) S‖ * (n.factorial : ℝ)
            _ ≤ ‖P.coeff k‖ * ‖PowerSeries.coeff (n - k) S‖ *
                  (((n - k).factorial : ℝ) * (n + 1 : ℝ) ^ k) := by gcongr
            _ = ‖P.coeff k‖ *
                  ((‖PowerSeries.coeff (n - k) S‖ * ((n - k).factorial : ℝ)) * (n + 1 : ℝ) ^ k) :=
                by ring
            _ ≤ ‖P.coeff k‖ * ((C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)))) * (n + 1 : ℝ) ^ D) := by
                gcongr
        · simp only [zero_mul, norm_zero]
          positivity
    _ = M * (C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) * (n + 1 : ℝ) ^ D) := by
        rw [← Finset.sum_mul]
    _ ≤ (M + 1) * (C₁ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) *
          (C₂ * ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))))) := by
        gcongr
        · linarith
        · exact h2 n
    _ = (M + 1) * C₁ * C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
        have hmul : (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) =
            (n + 1 : ℝ) ^ (ε * (n : ℝ)) := by
          rw [← Real.rpow_add hpos]
          congr 1
          ring
        calc (M + 1) * (C₁ * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) *
              (C₂ * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))))
          _ = (M + 1) * C₁ * C₂ *
              ((n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ)) * (n + 1 : ℝ) ^ ((ε / 2) * (n : ℝ))) := by ring
          _ = (M + 1) * C₁ * C₂ * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by rw [hmul]

/-- Convert a pointwise polynomial-cleared inhomogeneous linear ODE for $E$-series into an identity
in `PowerSeries ℂ`. -/
theorem eSeries_ode_to_powerSeries {r : ℕ}
    {T : Polynomial ℂ} {A : Matrix (Fin r) (Fin r) (Polynomial ℂ)}
    {b : Fin r → Polynomial ℂ} {f : Fin r → ℂ → ℂ} {a : Fin r → ℕ → ℂ}
    (hsum : ∀ i z, HasSum (fun n : ℕ ↦ a i n / (n.factorial : ℂ) * z ^ n) (f i z))
    (hgrow : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖a i n‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))))
    (hode : SatisfiesClearedLinearDiffEq T A b f) :
    let F : Fin r → PowerSeries ℂ := fun i ↦ PowerSeries.mk fun n ↦ a i n / (n.factorial : ℂ)
    ∀ i : Fin r, (T : PowerSeries ℂ) * PowerSeries.derivative (F i) =
      (b i : PowerSeries ℂ) + ∑ j : Fin r, (A i j : PowerSeries ℂ) * F j := by
  intro F i
  let G : PowerSeries ℂ :=
    (T : PowerSeries ℂ) * PowerSeries.derivative (F i) - (b i : PowerSeries ℂ) -
      ∑ j : Fin r, (A i j : PowerSeries ℂ) * F j
  suffices hG : G = 0 from sub_eq_zero.mp (by simpa [G, sub_sub] using hG)
  have hF_coeff : ∀ j n, PowerSeries.coeff n (F j) = a j n / (n.factorial : ℂ) := fun j n ↦ by
    simp [F]
  have hFd_coeff : ∀ n, PowerSeries.coeff n (PowerSeries.derivative (F i)) =
      a i (n + 1) / (n.factorial : ℂ) := by
    intro n
    rw [PowerSeries.coeff_derivative, hF_coeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hG_sum : ∀ z : ℂ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n G * z ^ n) 0 := by
    intro z
    have h1 : HasSum (fun n : ℕ ↦ PowerSeries.coeff n ((T : PowerSeries ℂ) *
        PowerSeries.derivative (F i)) * z ^ n) (T.eval z * deriv (f i) z) := by
      refine hasSum_poly_mul_powerSeries T (PowerSeries.derivative (F i)) ?_
      simpa only [hFd_coeff] using hasSum_eSeries_deriv (hsum i) (hgrow i) z
    have h2 : HasSum (fun n : ℕ ↦ PowerSeries.coeff n (b i : PowerSeries ℂ) * z ^ n)
        ((b i).eval z) := by
      rw [Polynomial.eval_eq_sum_range]
      simp_rw [← Polynomial.coeff_coe]
      refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
      rw [Polynomial.coeff_coe,
        Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge (by simpa using hn)), zero_mul]
    have h3 : HasSum (fun n : ℕ ↦ PowerSeries.coeff n
        (∑ j : Fin r, (A i j : PowerSeries ℂ) * F j) * z ^ n)
        (∑ j : Fin r, (A i j).eval z * f j z) := by
      have hs : HasSum (fun n : ℕ ↦ ∑ j : Fin r,
          PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) * z ^ n)
          (∑ j : Fin r, (A i j).eval z * f j z) :=
        hasSum_sum fun j _ ↦ hasSum_poly_mul_powerSeries (A i j) (F j)
          (by simpa only [hF_coeff] using hsum j z)
      simpa only [map_sum, Finset.sum_mul] using hs
    have hdiff := (h1.sub h2).sub h3
    have hval : T.eval z * deriv (f i) z - (b i).eval z -
        ∑ j : Fin r, (A i j).eval z * f j z = 0 := by
      rw [hode.mul_deriv_eq i z]
      ring
    rw [hval] at hdiff
    simpa only [G, map_sub, sub_mul] using hdiff
  have hG_grow : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, ‖PowerSeries.coeff n G * (n.factorial : ℂ)‖ ≤
        C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
    intro ε hε
    have hT_grow : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ‖PowerSeries.coeff n ((T : PowerSeries ℂ) * PowerSeries.derivative (F i)) *
          (n.factorial : ℂ)‖ ≤ C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
      refine eSeries_growth_poly_mul T (PowerSeries.derivative (F i)) (fun δ hδ ↦ ?_) ε hε
      obtain ⟨C, hC, h⟩ := eSeries_growth_shift (hgrow i) δ hδ
      refine ⟨C, hC, fun n ↦ ?_⟩
      rw [hFd_coeff, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      exact h n
    have hb_grow : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ‖PowerSeries.coeff n (b i : PowerSeries ℂ) * (n.factorial : ℂ)‖ ≤
          C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
      let D := (b i).natDegree
      refine ⟨1 + ∑ k ∈ Finset.range (D + 1), ‖(b i).coeff k‖ * (k.factorial : ℝ),
        by positivity, fun n ↦ ?_⟩
      by_cases hn : n ≤ D
      · have hmem : n ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
        have hle : ‖(b i).coeff n‖ * (n.factorial : ℝ) ≤
            ∑ k ∈ Finset.range (D + 1), ‖(b i).coeff k‖ * (k.factorial : ℝ) :=
          Finset.single_le_sum (f := fun k ↦ ‖(b i).coeff k‖ * (k.factorial : ℝ))
            (fun k _ ↦ show (0 : ℝ) ≤ ‖(b i).coeff k‖ * (k.factorial : ℝ) by positivity) hmem
        have h1' : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (ε * (n : ℝ)) :=
          Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        rw [Polynomial.coeff_coe, norm_mul, Complex.norm_natCast]
        nlinarith [Finset.sum_nonneg (s := Finset.range (D + 1))
          (fun k _ ↦ show (0 : ℝ) ≤ ‖(b i).coeff k‖ * (k.factorial : ℝ) by positivity)]
      · rw [Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul,
          norm_zero]
        positivity
    have hA_grow : ∀ j : Fin r, ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
        ‖PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) * (n.factorial : ℂ)‖ ≤
          C * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := fun j ↦ by
      refine eSeries_growth_poly_mul (A i j) (F j) (fun δ hδ ↦ ?_) ε hε
      obtain ⟨C, hC, h⟩ := hgrow j δ hδ
      refine ⟨C, hC, fun n ↦ ?_⟩
      rw [hF_coeff, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
      exact h n
    obtain ⟨C_T, hCT, hT⟩ := hT_grow
    obtain ⟨C_b, hCb, hb⟩ := hb_grow
    choose C_A hCA hA using hA_grow
    have hsumA_nonneg : 0 ≤ ∑ j : Fin r, C_A j :=
      Finset.sum_nonneg fun j _ ↦ (hCA j).le
    refine ⟨C_T + C_b + ∑ j : Fin r, C_A j, by linarith, fun n ↦ ?_⟩
    simp only [G, map_sub, map_sum, sub_mul, Finset.sum_mul]
    calc ‖PowerSeries.coeff n ((T : PowerSeries ℂ) * PowerSeries.derivative (F i)) *
            (n.factorial : ℂ) -
            PowerSeries.coeff n (b i : PowerSeries ℂ) * (n.factorial : ℂ) -
            ∑ j : Fin r, PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) *
              (n.factorial : ℂ)‖
      _ ≤ ‖PowerSeries.coeff n ((T : PowerSeries ℂ) * PowerSeries.derivative (F i)) *
            (n.factorial : ℂ)‖ +
          ‖PowerSeries.coeff n (b i : PowerSeries ℂ) * (n.factorial : ℂ)‖ +
          ∑ j : Fin r, ‖PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) *
            (n.factorial : ℂ)‖ := by
          calc _ ≤ ‖PowerSeries.coeff n ((T : PowerSeries ℂ) * PowerSeries.derivative (F i)) *
                  (n.factorial : ℂ) -
                  PowerSeries.coeff n (b i : PowerSeries ℂ) * (n.factorial : ℂ)‖ +
                ‖∑ j : Fin r, PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) *
                  (n.factorial : ℂ)‖ := norm_sub_le _ _
            _ ≤ (‖PowerSeries.coeff n ((T : PowerSeries ℂ) * PowerSeries.derivative (F i)) *
                  (n.factorial : ℂ)‖ +
                ‖PowerSeries.coeff n (b i : PowerSeries ℂ) * (n.factorial : ℂ)‖) +
                ∑ j : Fin r, ‖PowerSeries.coeff n ((A i j : PowerSeries ℂ) * F j) *
                  (n.factorial : ℂ)‖ :=
                add_le_add (norm_sub_le _ _) (norm_sum_le _ _)
      _ ≤ C_T * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) + C_b * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) +
          ∑ j : Fin r, C_A j * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) :=
          add_le_add (add_le_add (hT n) (hb n)) (Finset.sum_le_sum fun j _ ↦ hA j n)
      _ = (C_T + C_b + ∑ j : Fin r, C_A j) * ((n + 1 : ℝ) ^ (ε * (n : ℝ))) := by
          rw [← Finset.sum_mul]
          ring
  have hfac_ne : ∀ n : ℕ, (n.factorial : ℂ) ≠ 0 :=
    fun n ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hall := eSeries_eq_zero_of_hasSum_zero
    (a := fun n ↦ PowerSeries.coeff n G * (n.factorial : ℂ))
    (fun z ↦ by
      simpa only [mul_div_cancel_right₀ _ (hfac_ne _)] using hG_sum z)
    hG_grow
  ext n
  have hn := hall n
  exact (mul_eq_zero.mp hn).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))


end SiegelShidlovsky

end
