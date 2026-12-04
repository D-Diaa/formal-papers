module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Non-Asymptotic Two-Sided Robbins–Stirling Factorial Bounds

This module builds on Mathlib's `Stirling` module to establish explicit, non-asymptotic two-sided
Robbins (1955) factorial bounds valid for every positive integer $n \ge 1$:
$$\sqrt{2\pi n}\left(\frac{n}{e}\right)^n \exp\!\left(\frac{1}{12n + 1}\right)
  < n!
  < \sqrt{2\pi n}\left(\frac{n}{e}\right)^n \exp\!\left(\frac{1}{12n}\right),$$
together with their logarithmic counterparts, the simpler classical envelopes
$e (n/e)^n \le n!$ and $\sqrt{2\pi n}(n/e)^n \le n! \le e\sqrt{n}(n/e)^n$, and explicit
Gamma-ratio and Wallis-product consequences.

The proof uses the exact power-series representation of the stepwise log-difference
$\log(\mathrm{stirlingSeq}(n)) - \log(\mathrm{stirlingSeq}(n + 1))$ from
`Stirling.log_stirlingSeq_sdiff_hasSum`: comparing with the leading term $1 / (3 (2n + 1)^2)$
and the dominating geometric series $1 / (12 n (n + 1))$ gives telescoping bounds on
$\log(\mathrm{stirlingSeq}(n)) - \log \sqrt{\pi} = \log(n! / \mathrm{stirlingApprox}(n))$.

## Main declarations

- `Combinatorics.BinomialStirling.stirlingApprox`, `stirlingApprox_def`, `stirlingApprox_zero`,
  `stirlingApprox_one`, `stirlingApprox_pos`, `stirlingApprox_nonneg`,
  `stirlingApprox_eq_sqrt_pi_mul`, `factorial_div_stirlingApprox_eq`, `log_stirlingApprox`,
  `tendsto_factorial_div_stirlingApprox`: leading Stirling approximation $\sqrt{2\pi n}(n/e)^n$
  and its algebraic/asymptotic interface.
- `Combinatorics.BinomialStirling.robbins_log_ratio_lower_strict`,
  `robbins_log_ratio_upper_strict`, `robbins_factorial_lower_strict`,
  `robbins_factorial_upper_strict`, `robbins_factorial_lower`, `robbins_factorial_upper`:
  strict and non-strict two-sided Robbins (1955) bounds on $n!$ for all $n \ge 1$.
- `Combinatorics.BinomialStirling.robbins_log_factorial_lower_strict`,
  `robbins_log_factorial_upper_strict`, `robbins_log_factorial_lower`,
  `robbins_log_factorial_upper`: two-sided Robbins bounds on $\log(n!)$.
- `Combinatorics.BinomialStirling.exp_mul_div_exp_pow_le_factorial`,
  `div_exp_pow_le_factorial`, `stirlingApprox_le_factorial`,
  `factorial_le_exp_mul_sqrt_mul_div_exp_pow`,
  `mul_log_sub_add_one_le_log_factorial`,
  `log_factorial_le_mul_log_sub_add_half_log_add_one`: ubiquitous elementary factorial and
  log-factorial envelopes.
- `Combinatorics.BinomialStirling.robbins_gamma_nat_add_one_lower`,
  `robbins_gamma_nat_add_one_upper`, `gamma_nat_add_half_div_gamma_nat_add_one_eq`,
  `gamma_ratio_lower_robbins`, `gamma_ratio_upper_robbins`, `gamma_ratio_lower`,
  `gamma_ratio_upper`, `wallis_W_robbins_bounds`: Gamma-function, half-integer Gamma-ratio, and
  Wallis-product consequences.
- `Combinatorics.BinomialStirling.robbinsStirling_witnesses`: small-$n$ sharpness and boundary
  witnesses.
-/

public section

open Filter Real
open scoped Nat Topology

namespace Combinatorics.BinomialStirling

/-! ### Leading Stirling approximation and basic API -/

/-- The leading Stirling approximation to `n!`, namely
$\sqrt{2\pi n}(n/e)^n$. -/
noncomputable def stirlingApprox (n : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n

/-- Definitional expansion of `Combinatorics.BinomialStirling.stirlingApprox`. -/
theorem stirlingApprox_def (n : ℕ) :
    stirlingApprox n = Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by
  rw [stirlingApprox]

/-- `stirlingApprox 0 = 0`. -/
@[simp, grind =]
theorem stirlingApprox_zero : stirlingApprox 0 = 0 := by
  simp [stirlingApprox_def]

/-- `stirlingApprox 1 = √(2π) / e`. -/
@[simp, grind =]
theorem stirlingApprox_one : stirlingApprox 1 = Real.sqrt (2 * Real.pi) / Real.exp 1 := by
  rw [stirlingApprox_def]
  simp [div_eq_mul_inv]

/-- For every `n ≥ 1`, `stirlingApprox n` is strictly positive. -/
theorem stirlingApprox_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirlingApprox n := by
  rw [stirlingApprox_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

/-- For every `n : ℕ`, `stirlingApprox n` is nonnegative. -/
theorem stirlingApprox_nonneg (n : ℕ) : 0 ≤ stirlingApprox n := by
  rw [stirlingApprox_def]
  positivity

/-- Factors $\sqrt{\pi}$ out of `stirlingApprox n` to align with `Stirling.stirlingSeq`. -/
theorem stirlingApprox_eq_sqrt_pi_mul (n : ℕ) :
    stirlingApprox n =
      Real.sqrt Real.pi * (Real.sqrt (2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
  rw [stirlingApprox_def]
  have hsq : Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt Real.pi * Real.sqrt (2 * (n : ℝ)) := by
    rw [show 2 * Real.pi * (n : ℝ) = Real.pi * (2 * (n : ℝ)) by ring,
      Real.sqrt_mul Real.pi_pos.le]
  rw [hsq, mul_assoc]

/-- Relates the ratio `n! / stirlingApprox n` to `Stirling.stirlingSeq n / √π` for `n ≥ 1`. -/
theorem factorial_div_stirlingApprox_eq {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) / stirlingApprox n = Stirling.stirlingSeq n / Real.sqrt Real.pi := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [stirlingApprox_eq_sqrt_pi_mul, Stirling.stirlingSeq]
  field_simp

/-- Logarithm of `stirlingApprox n` for every `n ≥ 1`:
$\log(\mathrm{stirlingApprox}(n)) = n \log n - n + \frac{1}{2} \log(2\pi n)$. -/
theorem log_stirlingApprox {n : ℕ} (hn : 1 ≤ n) :
    Real.log (stirlingApprox n) =
      (n : ℝ) * Real.log n - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [stirlingApprox_def, Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt (by positivity), Real.log_pow,
    Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- The ratio `n! / stirlingApprox n` tends to `1` as `n → ∞`. -/
theorem tendsto_factorial_div_stirlingApprox :
    Tendsto (fun n : ℕ ↦ (n ! : ℝ) / stirlingApprox n) atTop (𝓝 1) := by
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hlim : Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n / Real.sqrt Real.pi) atTop (𝓝 1) := by
    simpa only [div_self hpi_ne] using
      Stirling.tendsto_stirlingSeq_sqrt_pi.div_const (Real.sqrt Real.pi)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (factorial_div_stirlingApprox_eq hn).symm

/-! ### Stepwise telescoping proof of Robbins' (1955) two-sided bounds -/

private lemma stepwise_lower_lt_log_stirlingSeq_sdiff {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) <
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  let a : ℕ → ℝ := fun k ↦
    (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) + 1) * ((1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2) ^ (k + 1)
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by
    dsimp only [a]
    positivity
  have hfirst_lt : a 0 < Real.log (Stirling.stirlingSeq (m + 1)) -
      Real.log (Stirling.stirlingSeq (m + 2)) := by
    have hsplit : ∑ i ∈ Finset.range 2, a i ≤
        Real.log (Stirling.stirlingSeq (m + 1)) - Real.log (Stirling.stirlingSeq (m + 2)) :=
      sum_le_hasSum (Finset.range 2) (fun k _ ↦ (ha_pos k).le) hsum
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
    linarith [ha_pos 1]
  have ha0 : a 0 = 1 / (3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    dsimp only [a]
    norm_num
    ring
  have halg : 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m + 2 : ℕ) : ℝ) + 1) <
      1 / (3 * (2 * ((m + 1 : ℕ) : ℝ) + 1) ^ 2) := by
    set x : ℝ := ((m + 1 : ℕ) : ℝ) with hx
    have hx1 : (1 : ℝ) ≤ x := by
      rw [hx]
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hx2 : ((m + 2 : ℕ) : ℝ) = x + 1 := by
      rw [hx]
      push_cast
      ring
    rw [hx2]
    have hd1 : (0 : ℝ) < 12 * x + 1 := by positivity
    have hd2 : (0 : ℝ) < 12 * (x + 1) + 1 := by positivity
    have hd3 : (0 : ℝ) < 3 * (2 * x + 1) ^ 2 := by positivity
    have hsub : 1 / (12 * x + 1) - 1 / (12 * (x + 1) + 1) =
        12 / ((12 * x + 1) * (12 * (x + 1) + 1)) := by
      field_simp [hd1.ne', hd2.ne']
      ring
    rw [hsub, div_lt_div_iff₀ (mul_pos hd1 hd2) hd3]
    nlinarith
  linarith

private lemma log_stirlingSeq_sdiff_lt_stepwise_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) <
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m
  set r : ℝ := (1 / (2 * ((m + 1 : ℕ) : ℝ) + 1)) ^ 2 with hr
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    rw [hr, div_pow, one_pow, div_lt_one (by positivity)]
    have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    nlinarith
  have hgeo : HasSum (fun j : ℕ ↦ r ^ (j + 1) / 3)
      (1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 : ℕ) : ℝ))) := by
    have hg := ((hasSum_geometric_of_lt_one hr_pos.le hr_lt).mul_right r).div_const 3
    have hval : (1 - r)⁻¹ * r / 3 =
        1 / (12 * ((m + 1 : ℕ) : ℝ)) - 1 / (12 * ((m + 2 : ℕ) : ℝ)) := by
      set x : ℝ := ((m + 1 : ℕ) : ℝ) with hx
      have hx_pos : 0 < x := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) = x + 1 := by rw [hx]; push_cast; ring
      have h1mr : 1 - r = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
        rw [hr]
        field_simp [(by positivity : 2 * x + 1 ≠ 0)]
        ring
      rw [hm2, h1mr, inv_div, hr]
      field_simp [hx_pos.ne', (by positivity : x + 1 ≠ 0), (by positivity : 2 * x + 1 ≠ 0)]
      ring
    simpa only [pow_succ, hval] using hg
  refine hasSum_lt (i := 1) (fun j ↦ ?_) ?_ hsum hgeo
  · change 1 / (2 * ((j + 1 : ℕ) : ℝ) + 1) * r ^ (j + 1) ≤ r ^ (j + 1) / 3
    rw [div_eq_mul_inv (r ^ (j + 1)), mul_comm (r ^ (j + 1)), ← one_div]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le _)
    exact one_div_le_one_div_of_le (by norm_num) (by push_cast; linarith)
  · have hpow : 0 < r ^ (1 + 1) := pow_pos hr_pos _
    norm_num
    nlinarith

/-- Strict lower Robbins bound on $\log(n! / \mathrm{stirlingApprox}(n))$ for every `n ≥ 1`:
$\frac{1}{12n + 1} < \log(n! / \mathrm{stirlingApprox}(n))$. -/
theorem robbins_log_ratio_lower_strict {n : ℕ} (hn : 1 ≤ n) :
    1 / (12 * (n : ℝ) + 1) < Real.log ((n ! : ℝ) / stirlingApprox n) := by
  have hstrict_step :
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) <
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) :=
    stepwise_lower_lt_log_stirlingSeq_sdiff hn
  have hshift : Tendsto (fun N : ℕ ↦ n + 1 + N) atTop atTop :=
    (tendsto_add_atTop_nat (n + 1)).congr fun N ↦ Nat.add_comm N (n + 1)
  have htail :
      1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Real.sqrt Real.pi) := by
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((n + 1 + N : ℕ) : ℝ) + 1))
        atTop (𝓝 (1 / (12 * ((n + 1 : ℕ) : ℝ) + 1) - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      have h1 : Tendsto (fun N : ℕ ↦ ((n + 1 + N : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hshift
      exact (h1.const_mul_atTop (by norm_num : (0 : ℝ) < 12)).atTop_add tendsto_const_nhds
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        Real.log (Stirling.stirlingSeq (n + 1)) -
          Real.log (Stirling.stirlingSeq (n + 1 + N)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Real.sqrt Real.pi))) := by
      refine tendsto_const_nhds.sub ?_
      have hs : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (n + 1 + N)) atTop
          (𝓝 (Real.sqrt Real.pi)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift
      exact (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp hs
    rw [sub_zero] at hlim_lhs
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have hsum :
        ∑ k ∈ Finset.range N,
            (1 / (12 * ((n + 1 + k : ℕ) : ℝ) + 1) -
              1 / (12 * ((n + 1 + (k + 1) : ℕ) : ℝ) + 1)) ≤
          ∑ k ∈ Finset.range N,
            (Real.log (Stirling.stirlingSeq (n + 1 + k)) -
              Real.log (Stirling.stirlingSeq (n + 1 + (k + 1)))) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [Nat.add_assoc] using
          (stepwise_lower_lt_log_stirlingSeq_sdiff (n := n + 1 + k) (by omega)).le
    rw [Finset.sum_range_sub' (fun k ↦ 1 / (12 * ((n + 1 + k : ℕ) : ℝ) + 1)) N,
      Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (n + 1 + k))) N] at hsum
    simpa only [add_zero] using hsum
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  rw [factorial_div_stirlingApprox_eq hn,
    Real.log_div hseq_pos.ne' (Real.sqrt_pos.2 Real.pi_pos).ne']
  linarith

/-- Strict upper Robbins bound on $\log(n! / \mathrm{stirlingApprox}(n))$ for every `n ≥ 1`:
$\log(n! / \mathrm{stirlingApprox}(n)) < \frac{1}{12n}$. -/
theorem robbins_log_ratio_upper_strict {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n ! : ℝ) / stirlingApprox n) < 1 / (12 * (n : ℝ)) := by
  have hstrict_step :
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) <
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + 1 : ℕ) : ℝ)) :=
    log_stirlingSeq_sdiff_lt_stepwise_upper hn
  have hshift : Tendsto (fun N : ℕ ↦ n + 1 + N) atTop atTop :=
    (tendsto_add_atTop_nat (n + 1)).congr fun N ↦ Nat.add_comm N (n + 1)
  have htail :
      Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Real.sqrt Real.pi) ≤
        1 / (12 * ((n + 1 : ℕ) : ℝ)) := by
    have hlim_lhs : Tendsto (fun N : ℕ ↦
        Real.log (Stirling.stirlingSeq (n + 1)) -
          Real.log (Stirling.stirlingSeq (n + 1 + N)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq (n + 1)) - Real.log (Real.sqrt Real.pi))) := by
      refine tendsto_const_nhds.sub ?_
      have hs : Tendsto (fun N : ℕ ↦ Stirling.stirlingSeq (n + 1 + N)) atTop
          (𝓝 (Real.sqrt Real.pi)) :=
        Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift
      exact (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp hs
    have hlim_rhs : Tendsto (fun N : ℕ ↦
        1 / (12 * ((n + 1 : ℕ) : ℝ)) - 1 / (12 * ((n + 1 + N : ℕ) : ℝ)))
        atTop (𝓝 (1 / (12 * ((n + 1 : ℕ) : ℝ)) - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ?_)
      have h1 : Tendsto (fun N : ℕ ↦ ((n + 1 + N : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hshift
      exact h1.const_mul_atTop (by norm_num : (0 : ℝ) < 12)
    rw [sub_zero] at hlim_rhs
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    have hsum :
        ∑ k ∈ Finset.range N,
            (Real.log (Stirling.stirlingSeq (n + 1 + k)) -
              Real.log (Stirling.stirlingSeq (n + 1 + (k + 1)))) ≤
          ∑ k ∈ Finset.range N,
            (1 / (12 * ((n + 1 + k : ℕ) : ℝ)) -
              1 / (12 * ((n + 1 + (k + 1) : ℕ) : ℝ))) :=
      Finset.sum_le_sum fun k _ ↦ by
        simpa only [Nat.add_assoc] using
          (log_stirlingSeq_sdiff_lt_stepwise_upper (n := n + 1 + k) (by omega)).le
    rw [Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (n + 1 + k))) N,
      Finset.sum_range_sub' (fun k ↦ 1 / (12 * ((n + 1 + k : ℕ) : ℝ))) N] at hsum
    simpa only [add_zero] using hsum
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact Stirling.stirlingSeq'_pos m
  rw [factorial_div_stirlingApprox_eq hn,
    Real.log_div hseq_pos.ne' (Real.sqrt_pos.2 Real.pi_pos).ne']
  linarith

/-! ### Main two-sided Robbins (1955) factorial and log-factorial bounds -/

/-- Strict lower Robbins (1955) factorial bound for all `n ≥ 1`:
$\sqrt{2\pi n}(n/e)^n \exp(1 / (12n + 1)) < n!$. -/
theorem robbins_factorial_lower_strict {n : ℕ} (hn : 1 ≤ n) :
    stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1)) < (n ! : ℝ) := by
  have hst : 0 < stirlingApprox n := stirlingApprox_pos hn
  have hfac : (0 : ℝ) < n ! := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hexp : Real.exp (1 / (12 * (n : ℝ) + 1)) < (n ! : ℝ) / stirlingApprox n := by
    rw [← Real.lt_log_iff_exp_lt (div_pos hfac hst)]
    exact robbins_log_ratio_lower_strict hn
  have hmul := mul_lt_mul_of_pos_left hexp hst
  rwa [mul_div_cancel₀ _ hst.ne'] at hmul

/-- Strict upper Robbins (1955) factorial bound for all `n ≥ 1`:
$n! < \sqrt{2\pi n}(n/e)^n \exp(1 / (12n))$. -/
theorem robbins_factorial_upper_strict {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) < stirlingApprox n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hst : 0 < stirlingApprox n := stirlingApprox_pos hn
  have hfac : (0 : ℝ) < n ! := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hexp : (n ! : ℝ) / stirlingApprox n < Real.exp (1 / (12 * (n : ℝ))) := by
    rw [← Real.log_lt_iff_lt_exp (div_pos hfac hst)]
    exact robbins_log_ratio_upper_strict hn
  have hmul := mul_lt_mul_of_pos_left hexp hst
  rwa [mul_div_cancel₀ _ hst.ne'] at hmul

/-- Non-strict lower Robbins (1955) factorial bound for all `n ≥ 1`:
$\sqrt{2\pi n}(n/e)^n \exp(1 / (12n + 1)) \le n!$. -/
theorem robbins_factorial_lower {n : ℕ} (hn : 1 ≤ n) :
    stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1)) ≤ (n ! : ℝ) :=
  (robbins_factorial_lower_strict hn).le

/-- Non-strict upper Robbins (1955) factorial bound for all `n ≥ 1`:
$n! \le \sqrt{2\pi n}(n/e)^n \exp(1 / (12n))$. -/
theorem robbins_factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ stirlingApprox n * Real.exp (1 / (12 * (n : ℝ))) :=
  (robbins_factorial_upper_strict hn).le

/-- Strict lower Robbins bound on $\log(n!)$ for every `n ≥ 1`:
$n \log n - n + \frac{1}{2}\log(2\pi n) + \frac{1}{12n + 1} < \log(n!)$. -/
theorem robbins_log_factorial_lower_strict {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
        1 / (12 * (n : ℝ) + 1) < Real.log (n ! : ℝ) := by
  have hfac : (0 : ℝ) < n ! := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hst : 0 < stirlingApprox n := stirlingApprox_pos hn
  have h := robbins_log_ratio_lower_strict hn
  rw [Real.log_div hfac.ne' hst.ne', log_stirlingApprox hn] at h
  linarith

/-- Strict upper Robbins bound on $\log(n!)$ for every `n ≥ 1`:
$\log(n!) < n \log n - n + \frac{1}{2}\log(2\pi n) + \frac{1}{12n}$. -/
theorem robbins_log_factorial_upper_strict {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) <
      (n : ℝ) * Real.log n - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
        1 / (12 * (n : ℝ)) := by
  have hfac : (0 : ℝ) < n ! := Nat.cast_pos.2 (Nat.factorial_pos n)
  have hst : 0 < stirlingApprox n := stirlingApprox_pos hn
  have h := robbins_log_ratio_upper_strict hn
  rw [Real.log_div hfac.ne' hst.ne', log_stirlingApprox hn] at h
  linarith

/-- Non-strict lower Robbins bound on $\log(n!)$ for every `n ≥ 1`. -/
theorem robbins_log_factorial_lower {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
        1 / (12 * (n : ℝ) + 1) ≤ Real.log (n ! : ℝ) :=
  (robbins_log_factorial_lower_strict hn).le

/-- Non-strict upper Robbins bound on $\log(n!)$ for every `n ≥ 1`. -/
theorem robbins_log_factorial_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤
      (n : ℝ) * Real.log n - (n : ℝ) + Real.log (2 * Real.pi * (n : ℝ)) / 2 +
        1 / (12 * (n : ℝ)) :=
  (robbins_log_factorial_upper_strict hn).le

/-! ### Elementary non-asymptotic factorial and log-factorial envelopes -/

/-- Classical elementary lower bound $e (n / e)^n \le n!$ for all `n ≥ 1` (sharp at `n = 1`). -/
theorem exp_mul_div_exp_pow_le_factorial {n : ℕ} (hn : 1 ≤ n) :
    Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    have hstep : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
        linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      calc
        (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / (k : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := by rw [← Real.exp_nat_mul]
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    have hpow :
        Real.exp 1 * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) =
          (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) *
            (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (1 + 1 / (k : ℝ)) ^ k := by
      have h1 : (((k + 1 : ℕ) : ℝ) / Real.exp 1) =
          ((k : ℝ) / Real.exp 1) * (1 + 1 / (k : ℝ)) := by
        push_cast
        field_simp [hk_pos.ne', hexp_pos.ne']
      rw [pow_succ, h1, mul_pow]
      ring
    rw [hpow, Nat.factorial_succ, Nat.cast_mul]
    calc
      (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) *
          (1 + 1 / (k : ℝ)) ^ k
        ≤ (k ! : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) * Real.exp 1 := by
          have hmul1 :
              (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) ≤
                (k ! : ℝ) * (((k + 1 : ℕ) : ℝ) / Real.exp 1) :=
            mul_le_mul_of_nonneg_right ih (by positivity)
          exact mul_le_mul hmul1 hstep (by positivity) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) * (k ! : ℝ) := by
          field_simp [hexp_pos.ne']

/-- Elementary lower bound $(n / e)^n \le n!$ valid for every `n : ℕ`. -/
theorem div_exp_pow_le_factorial (n : ℕ) :
    ((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hpow : 0 ≤ ((n : ℝ) / Real.exp 1) ^ n := by positivity
    calc
      ((n : ℝ) / Real.exp 1) ^ n = 1 * ((n : ℝ) / Real.exp 1) ^ n := (one_mul _).symm
      _ ≤ Real.exp 1 * ((n : ℝ) / Real.exp 1) ^ n := mul_le_mul_of_nonneg_right h1 hpow
      _ ≤ (n ! : ℝ) := exp_mul_div_exp_pow_le_factorial hn

/-- Leading Stirling lower bound $\sqrt{2\pi n}(n/e)^n \le n!$ valid for every `n : ℕ`. -/
theorem stirlingApprox_le_factorial (n : ℕ) : stirlingApprox n ≤ (n ! : ℝ) :=
  Stirling.le_factorial_stirling n

private lemma two_pi_lt_exp_twenty_three_div_twelve :
    2 * Real.pi < Real.exp (23 / 12 : ℝ) := by
  have hpi : 2 * Real.pi < (63 / 10 : ℝ) := by linarith [Real.pi_lt_d2]
  have hexp := Real.sum_le_exp_of_nonneg (x := (23 / 12 : ℝ)) (by norm_num) 5
  have hsum : ∑ i ∈ Finset.range 5, (23 / 12 : ℝ) ^ i / (i ! : ℝ) = 3229489 / 497664 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- Classical elementary upper bound $n! \le e \sqrt{n} (n / e)^n$ valid for every `n ≥ 1`
(sharp at `n = 1`). -/
theorem factorial_le_exp_mul_sqrt_mul_div_exp_pow {n : ℕ} (hn : 1 ≤ n) :
    (n ! : ℝ) ≤ Real.exp 1 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · simp
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hrob := robbins_factorial_upper hn
    have hconst : Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ))) ≤ Real.exp 1 := by
      have hexp_mono : Real.exp (1 / (12 * (n : ℝ))) ≤ Real.exp (1 / 24 : ℝ) := by
        apply Real.exp_le_exp.2
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hsq : Real.sqrt (2 * Real.pi) ≤ Real.exp (23 / 24 : ℝ) := by
        rw [Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
        have h23 : (2 : ℝ) * (23 / 24 : ℝ) = (23 / 12 : ℝ) := by ring
        rw [Nat.cast_ofNat, h23]
        exact two_pi_lt_exp_twenty_three_div_twelve.le
      calc
        Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ)))
          ≤ Real.exp (23 / 24 : ℝ) * Real.exp (1 / 24 : ℝ) :=
            mul_le_mul hsq hexp_mono (Real.exp_pos _).le (Real.exp_pos _).le
        _ = Real.exp ((23 / 24 : ℝ) + (1 / 24 : ℝ)) := (Real.exp_add _ _).symm
        _ = Real.exp 1 := by norm_num
    have hst : stirlingApprox n * Real.exp (1 / (12 * (n : ℝ))) =
        (Real.sqrt (2 * Real.pi) * Real.exp (1 / (12 * (n : ℝ)))) *
          Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
      rw [stirlingApprox_def, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      ring
    rw [hst] at hrob
    refine hrob.trans ?_
    have hfac_nonneg : 0 ≤ Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by positivity
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hconst hfac_nonneg

/-- Elementary lower bound $n \log n - n + 1 \le \log(n!)$ for every `n ≥ 1`. -/
theorem mul_log_sub_add_one_le_log_factorial {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (n : ℝ) + 1 ≤ Real.log (n ! : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 := exp_mul_div_exp_pow_le_factorial hn
  have hlog := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp,
    Real.log_pow, Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  linarith

/-- Elementary upper bound $\log(n!) \le n \log n - n + \frac{1}{2}\log n + 1$ for every
`n ≥ 1`. -/
theorem log_factorial_le_mul_log_sub_add_half_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log n - (n : ℝ) + Real.log n / 2 + 1 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h1 := factorial_le_exp_mul_sqrt_mul_div_exp_pow hn
  have hlog := Real.log_le_log (Nat.cast_pos.2 (Nat.factorial_pos n)) h1
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (Real.exp_pos 1).ne' (Real.sqrt_pos.2 hn_pos).ne',
    Real.log_exp, Real.log_sqrt hn_pos.le, Real.log_pow,
    Real.log_div hn_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at hlog
  linarith

/-! ### Gamma-function, half-integer Gamma-ratio, and Wallis-product consequences -/

/-- Lower Robbins bound for $\Gamma(n + 1)$ for all `n ≥ 1`. -/
theorem robbins_gamma_nat_add_one_lower {n : ℕ} (hn : 1 ≤ n) :
    stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1)) ≤ Real.Gamma ((n : ℝ) + 1) := by
  rw [Real.Gamma_nat_eq_factorial]
  exact robbins_factorial_lower hn

/-- Upper Robbins bound for $\Gamma(n + 1)$ for all `n ≥ 1`. -/
theorem robbins_gamma_nat_add_one_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) + 1) ≤ stirlingApprox n * Real.exp (1 / (12 * (n : ℝ))) := by
  rw [Real.Gamma_nat_eq_factorial]
  exact robbins_factorial_upper hn

/-- Exact factorial identity for the half-integer Gamma ratio:
$\frac{\Gamma(n + 1/2)}{\Gamma(n + 1)} = \sqrt{\pi} \frac{(2n)!}{4^n (n!)^2}$. -/
theorem gamma_nat_add_half_div_gamma_nat_add_one_eq (n : ℕ) :
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) =
      Real.sqrt Real.pi * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ) ^ 2)) := by
  have hnum : Real.Gamma ((n : ℝ) + 1 / 2) =
      Real.sqrt Real.pi * (((2 * n)! : ℝ) / ((4 : ℝ) ^ n * (n ! : ℝ))) := by
    induction n with
    | zero =>
      simp only [Nat.cast_zero, zero_add, mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero,
        mul_one, div_one, Real.Gamma_one_half_eq]
    | succ k ih =>
      have hk : ((k : ℝ) + 1 / 2) ≠ 0 := by positivity
      have harg : ((k + 1 : ℕ) : ℝ) + 1 / 2 = ((k : ℝ) + 1 / 2) + 1 := by push_cast; ring
      rw [harg, Real.Gamma_add_one hk, ih]
      have hfac2 : ((2 * (k + 1))! : ℝ) =
          (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k)! : ℝ) := by
        have hnat : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring
        exact_mod_cast hnat
      have hfac1 : (((k + 1)! : ℕ) : ℝ) = ((k : ℝ) + 1) * (k ! : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      rw [hfac2, hfac1, pow_succ]
      have hk_fac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
      have h4_ne : (4 : ℝ) ^ k ≠ 0 := by positivity
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_fac, h4_ne, hk1_ne]
      ring
  rw [hnum, Real.Gamma_nat_eq_factorial]
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hfac_ne, h4_ne]

private lemma stirlingApprox_two_mul_div_sq {n : ℕ} (hn : 1 ≤ n) :
    stirlingApprox (2 * n) / (stirlingApprox n) ^ 2 =
      (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [stirlingApprox_def, stirlingApprox_def, mul_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (n : ℝ))]
  have hsqrt : Real.sqrt (2 * Real.pi * ((2 * n : ℕ) : ℝ)) = 2 * Real.sqrt (Real.pi * (n : ℝ)) := by
    rw [show 2 * Real.pi * ((2 * n : ℕ) : ℝ) = 2 ^ 2 * (Real.pi * (n : ℝ)) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow : (((2 * n : ℕ) : ℝ) / Real.exp 1) ^ (2 * n) =
      (4 : ℝ) ^ n * (((n : ℝ) / Real.exp 1) ^ n) ^ 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc, mul_pow, mul_comm 2 n, pow_mul, pow_mul]
    congr 1
    rw [← pow_mul, mul_comm n 2, pow_mul]
    norm_num
  rw [hsqrt, hpow]
  have hpin_sq : Real.sqrt (Real.pi * (n : ℝ)) ^ 2 = Real.pi * (n : ℝ) :=
    Real.sq_sqrt (mul_pos hpi_pos hn_pos).le
  have hbase_ne : (((n : ℝ) / Real.exp 1) ^ n) ^ 2 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (Real.pi * (n : ℝ)) ≠ 0 := by positivity
  field_simp [hbase_ne, hsqrt_ne, hpi_pos.ne', hn_pos.ne']
  nlinarith [hpin_sq]

/-- Sharp Robbins–Stirling lower bound on the half-integer Gamma ratio for `n ≥ 1`:
$\frac{1}{\sqrt{n}} \exp\!\left(\frac{1}{24n+1} - \frac{1}{6n}\right)
  < \frac{\Gamma(n + 1/2)}{\Gamma(n + 1)}$. -/
theorem gamma_ratio_lower_robbins {n : ℕ} (hn : 1 ≤ n) :
    1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) <
      Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) := by
  rw [gamma_nat_add_half_div_gamma_nat_add_one_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2n : 1 ≤ 2 * n := by omega
  have hnum := robbins_factorial_lower_strict h2n
  have hden := robbins_factorial_upper_strict hn
  have hden_sq : (n ! : ℝ) ^ 2 <
      (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 :=
    pow_lt_pow_left₀ hden (Nat.cast_nonneg _) two_ne_zero
  have hfac_ratio :
      (stirlingApprox (2 * n) / (stirlingApprox n) ^ 2) *
          Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) <
        ((2 * n)! : ℝ) / (n ! : ℝ) ^ 2 := by
    have hexp_id :
        Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1)) / (Real.exp (1 / (12 * (n : ℝ)))) ^ 2 =
          Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    have h1 :
        (stirlingApprox (2 * n) * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1))) /
            (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 <
          ((2 * n)! : ℝ) / (n ! : ℝ) ^ 2 := by
      have hs1 : 0 < stirlingApprox n := stirlingApprox_pos hn
      have hs2 : 0 < stirlingApprox (2 * n) := stirlingApprox_pos h2n
      exact (div_lt_div_iff₀ (by positivity) (by positivity)).2
        (mul_lt_mul'' hnum hden_sq (by positivity) (by positivity))
    have h2 :
        (stirlingApprox (2 * n) * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ) + 1))) /
            (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ)))) ^ 2 =
          (stirlingApprox (2 * n) / (stirlingApprox n) ^ 2) *
            Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) := by
      rw [mul_pow, ← hexp_id]
      ring
    linarith
  rw [stirlingApprox_two_mul_div_sq hn] at hfac_ratio
  have h4_pos : (0 : ℝ) < 4 ^ n := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul := mul_lt_mul_of_pos_left hfac_ratio (div_pos (Real.sqrt_pos.2 hpi_pos) h4_pos)
  have hlhs :
      Real.sqrt Real.pi / 4 ^ n *
          (4 ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
            Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))) =
        1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) := by
    rw [Real.sqrt_mul hpi_pos.le]
    field_simp [(Real.sqrt_pos.2 hpi_pos).ne', (Real.sqrt_pos.2 hn_pos).ne', h4_pos.ne']
  have hrhs :
      Real.sqrt Real.pi / 4 ^ n * (((2 * n)! : ℝ) / (n ! : ℝ) ^ 2) =
        Real.sqrt Real.pi * (((2 * n)! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2)) := by
    ring
  linarith

/-- Sharp Robbins–Stirling upper bound on the half-integer Gamma ratio for `n ≥ 1`:
$\frac{\Gamma(n + 1/2)}{\Gamma(n + 1)}
  < \frac{1}{\sqrt{n}} \exp\!\left(\frac{1}{24n} - \frac{2}{12n+1}\right)$. -/
theorem gamma_ratio_upper_robbins {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) <
      1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
  rw [gamma_nat_add_half_div_gamma_nat_add_one_eq]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have h2n : 1 ≤ 2 * n := by omega
  have hnum := robbins_factorial_upper_strict h2n
  have hden := robbins_factorial_lower_strict hn
  have hden_pos : 0 < stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1)) :=
    mul_pos (stirlingApprox_pos hn) (Real.exp_pos _)
  have hden_sq :
      (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 < (n ! : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hden hden_pos.le two_ne_zero
  have hfac_ratio :
      ((2 * n)! : ℝ) / (n ! : ℝ) ^ 2 <
        (stirlingApprox (2 * n) / (stirlingApprox n) ^ 2) *
          Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
    have hexp_id :
        Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ))) / (Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 =
          Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sub]
      congr 1
      push_cast
      ring
    have h1 :
        ((2 * n)! : ℝ) / (n ! : ℝ) ^ 2 <
          (stirlingApprox (2 * n) * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ)))) /
            (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 :=
      (div_lt_div_iff₀ (by positivity) (by positivity)).2
        (mul_lt_mul'' hnum hden_sq (by positivity) (by positivity))
    have h2 :
        (stirlingApprox (2 * n) * Real.exp (1 / (12 * ((2 * n : ℕ) : ℝ)))) /
            (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1))) ^ 2 =
          (stirlingApprox (2 * n) / (stirlingApprox n) ^ 2) *
            Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
      rw [mul_pow, ← hexp_id]
      ring
    linarith
  rw [stirlingApprox_two_mul_div_sq hn] at hfac_ratio
  have h4_pos : (0 : ℝ) < 4 ^ n := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hmul := mul_lt_mul_of_pos_left hfac_ratio (div_pos (Real.sqrt_pos.2 hpi_pos) h4_pos)
  have hrhs :
      Real.sqrt Real.pi / 4 ^ n *
          (4 ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
            Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1))) =
        1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
    rw [Real.sqrt_mul hpi_pos.le]
    field_simp [(Real.sqrt_pos.2 hpi_pos).ne', (Real.sqrt_pos.2 hn_pos).ne', h4_pos.ne']
  have hlhs :
      Real.sqrt Real.pi / 4 ^ n * (((2 * n)! : ℝ) / (n ! : ℝ) ^ 2) =
        Real.sqrt Real.pi * (((2 * n)! : ℝ) / (4 ^ n * (n ! : ℝ) ^ 2)) := by
    ring
  linarith

/-- Sharp Wallis/Gautschi lower bound on the half-integer Gamma ratio for every `n : ℕ`:
$\frac{1}{\sqrt{n + 1/2}} < \frac{\Gamma(n + 1/2)}{\Gamma(n + 1)}$. -/
theorem gamma_ratio_lower (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1 / 2) <
      Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_add, Real.Gamma_one_half_eq, Real.Gamma_one, div_one]
    rw [div_lt_iff₀ (by positivity)]
    have hsq : (1 : ℝ) < Real.sqrt Real.pi * Real.sqrt (1 / 2) := by
      rw [← Real.sqrt_mul Real.pi_pos.le, Real.lt_sqrt zero_le_one]
      linarith [Real.pi_gt_three]
    linarith
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    set t : ℝ := 1 / (3 * (n : ℝ)) - 2 / (24 * (n : ℝ) + 1) with ht
    have ht_lt : t < 1 / (2 * (n : ℝ) + 1) := by
      have hd1 : (0 : ℝ) < 3 * (n : ℝ) := by positivity
      have hd2 : (0 : ℝ) < 24 * (n : ℝ) + 1 := by positivity
      have hd3 : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
      have ht_eq : t = (18 * (n : ℝ) + 1) / (3 * (n : ℝ) * (24 * (n : ℝ) + 1)) := by
        rw [ht]
        field_simp [hd1.ne', hd2.ne']
        ring
      rw [ht_eq, div_lt_div_iff₀ (mul_pos hd1 hd2) hd3]
      nlinarith
    have h1mt_pos : 0 < 1 - t := by
      have : 1 / (2 * (n : ℝ) + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      linarith
    have hexp_t : Real.exp t < 1 + 1 / (2 * (n : ℝ)) := by
      have hinv : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
      have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
        rw [le_inv_comm₀ (Real.exp_pos t) h1mt_pos, ← Real.exp_neg]
        exact hinv
      have hfrac : (1 - t)⁻¹ < 1 + 1 / (2 * (n : ℝ)) := by
        have hstep : 2 * (n : ℝ) / (2 * (n : ℝ) + 1) < 1 - t := by
          have : 1 - 1 / (2 * (n : ℝ) + 1) = 2 * (n : ℝ) / (2 * (n : ℝ) + 1) := by
            field_simp [(by positivity : (2 * (n : ℝ) + 1) ≠ 0)]
            ring
          linarith
        have hinv_lt : (1 - t)⁻¹ < (2 * (n : ℝ) / (2 * (n : ℝ) + 1))⁻¹ :=
          inv_strictAnti₀ (by positivity) hstep
        have heq : (2 * (n : ℝ) / (2 * (n : ℝ) + 1))⁻¹ = 1 + 1 / (2 * (n : ℝ)) := by
          rw [inv_div]
          field_simp [hn_pos.ne']
        linarith
      exact hexp_le.trans_lt hfrac
    have hcmp :
        1 / Real.sqrt ((n : ℝ) + 1 / 2) <
          1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) := by
      have hsq :
          (1 / Real.sqrt ((n : ℝ) + 1 / 2)) ^ 2 <
            (1 / Real.sqrt (n : ℝ) *
              Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))) ^ 2 := by
        rw [div_pow, one_pow, mul_pow, div_pow, one_pow,
          Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1 / 2),
          Real.sq_sqrt hn_pos.le, ← Real.exp_nat_mul]
        have hexp_neg : Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))) =
            (Real.exp t)⁻¹ := by
          rw [← Real.exp_neg]
          congr 1
          rw [ht]
          push_cast
          ring
        rw [hexp_neg, one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
          lt_inv_mul_iff₀ (Real.exp_pos t), mul_comm (Real.exp t)]
        have hmul := mul_lt_mul_of_pos_left hexp_t hn_pos
        have hprod : (n : ℝ) * (1 + 1 / (2 * (n : ℝ))) = (n : ℝ) + 1 / 2 := by
          field_simp [hn_pos.ne']
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    exact hcmp.trans (gamma_ratio_lower_robbins hn)

/-- Sharp Wallis/Gautschi upper bound on the half-integer Gamma ratio for every `n ≥ 1`:
$\frac{\Gamma(n + 1/2)}{\Gamma(n + 1)} < \frac{1}{\sqrt{n}}$. -/
theorem gamma_ratio_upper {n : ℕ} (hn : 1 ≤ n) :
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) < 1 / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hneg : 1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1) < 0 := by
    rw [sub_lt_zero, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hexp_lt : Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.2 hneg
  calc
    Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)
      < 1 / Real.sqrt (n : ℝ) * Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) :=
        gamma_ratio_upper_robbins hn
    _ < 1 / Real.sqrt (n : ℝ) * 1 :=
        mul_lt_mul_of_pos_left hexp_lt (by positivity)
    _ = 1 / Real.sqrt (n : ℝ) := mul_one _

/-- Explicit two-sided Robbins–Stirling bounds on the `n`-th Wallis partial product
`Real.Wallis.W n` for every `n ≥ 1`. -/
theorem wallis_W_robbins_bounds {n : ℕ} (hn : 1 ≤ n) :
    Real.pi / 2 * (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) *
        Real.exp (4 / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ))) < Real.Wallis.W n ∧
      Real.Wallis.W n <
        Real.pi / 2 * (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) *
          Real.exp (1 / (3 * (n : ℝ)) - 2 / (24 * (n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hW_eq :
      Real.Wallis.W n =
        Real.pi / ((2 * (n : ℝ) + 1) *
          (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2) := by
    rw [Real.Wallis.W_eq_factorial_ratio, gamma_nat_add_half_div_gamma_nat_add_one_eq, mul_pow,
      Real.sq_sqrt hpi_pos.le]
    have h2 : (2 : ℝ) ^ (4 * n) = ((4 : ℝ) ^ n) ^ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hfac1 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    have hfac2 : ((2 * n)! : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero (2 * n))
    have h4 : (4 : ℝ) ^ n ≠ 0 := by positivity
    have hodd : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    rw [h2]
    field_simp [hpi_pos.ne', hfac1, hfac2, h4, hodd]
  have hgam_pos : 0 < Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1) :=
    lt_trans (by positivity) (gamma_ratio_lower n)
  have hsq : (1 / Real.sqrt (n : ℝ)) ^ 2 = 1 / (n : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
  rw [hW_eq]
  constructor
  · have hup :
        (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2 <
          1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1))) := by
      have h := pow_lt_pow_left₀ (gamma_ratio_upper_robbins hn) hgam_pos.le two_ne_zero
      rwa [mul_pow, hsq, ← Real.exp_nat_mul] at h
    have hdiv :
        Real.pi / ((2 * (n : ℝ) + 1) *
            (1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1))))) <
          Real.pi / ((2 * (n : ℝ) + 1) *
            (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2) :=
      div_lt_div_of_pos_left hpi_pos (by positivity)
        (mul_lt_mul_of_pos_left hup (by positivity))
    have heq :
        Real.pi / ((2 * (n : ℝ) + 1) *
            (1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1))))) =
          Real.pi / 2 * (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) *
            Real.exp (4 / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ))) := by
      have hexp : (Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1))))⁻¹ =
          Real.exp (4 / (12 * (n : ℝ) + 1) - 1 / (12 * (n : ℝ))) := by
        rw [← Real.exp_neg]
        congr 1
        push_cast
        ring
      rw [← hexp]
      field_simp [hn_pos.ne', (by positivity : 2 * (n : ℝ) + 1 ≠ 0), (Real.exp_pos _).ne']
    linarith
  · have hlo :
        1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))) <
          (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2 := by
      have h := pow_lt_pow_left₀ (gamma_ratio_lower_robbins hn) (by positivity) two_ne_zero
      rwa [mul_pow, hsq, ← Real.exp_nat_mul] at h
    have hdiv :
        Real.pi / ((2 * (n : ℝ) + 1) *
            (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) ^ 2) <
          Real.pi / ((2 * (n : ℝ) + 1) *
            (1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))))) :=
      div_lt_div_of_pos_left hpi_pos (by positivity)
        (mul_lt_mul_of_pos_left hlo (by positivity))
    have heq :
        Real.pi / ((2 * (n : ℝ) + 1) *
            (1 / (n : ℝ) * Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))))) =
          Real.pi / 2 * (2 * (n : ℝ) / (2 * (n : ℝ) + 1)) *
            Real.exp (1 / (3 * (n : ℝ)) - 2 / (24 * (n : ℝ) + 1)) := by
      have hexp : (Real.exp ((2 : ℕ) * (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ)))))⁻¹ =
          Real.exp (1 / (3 * (n : ℝ)) - 2 / (24 * (n : ℝ) + 1)) := by
        rw [← Real.exp_neg]
        congr 1
        push_cast
        ring
      rw [← hexp]
      field_simp [hn_pos.ne', (by positivity : 2 * (n : ℝ) + 1 ≠ 0), (Real.exp_pos _).ne']
    linarith

/-! ### Concrete small-$n$ sharpness and boundary witnesses -/

/-- Concrete finite-$n$ witnesses demonstrating the two-sided Robbins bounds at $n = 1, 2$,
sharpness of the elementary bounds $e (n/e)^n \le n! \le e \sqrt{n} (n/e)^n$ at $n = 1$, and
the necessity of $n \ge 1$ for $e (n/e)^n \le n!$ at $n = 0$. -/
theorem robbinsStirling_witnesses :
    (stirlingApprox 1 * Real.exp (1 / 13 : ℝ) < 1 ∧
        (1 : ℝ) < stirlingApprox 1 * Real.exp (1 / 12 : ℝ)) ∧
      (stirlingApprox 2 * Real.exp (1 / 25 : ℝ) < 2 ∧
        (2 : ℝ) < stirlingApprox 2 * Real.exp (1 / 24 : ℝ)) ∧
      Real.exp 1 * ((1 : ℝ) / Real.exp 1) ^ 1 = ((1 ! : ℕ) : ℝ) ∧
      Real.exp 1 * Real.sqrt 1 * ((1 : ℝ) / Real.exp 1) ^ 1 = ((1 ! : ℕ) : ℝ) ∧
      ((0 ! : ℕ) : ℝ) < Real.exp 1 * ((0 : ℝ) / Real.exp 1) ^ 0 := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · have h := robbins_factorial_lower_strict (n := 1) le_rfl
    norm_num [Nat.factorial] at h ⊢
    exact h
  · have h := robbins_factorial_upper_strict (n := 1) le_rfl
    norm_num [Nat.factorial] at h ⊢
    exact h
  · have h := robbins_factorial_lower_strict (n := 2) (by decide)
    norm_num [Nat.factorial] at h ⊢
    exact h
  · have h := robbins_factorial_upper_strict (n := 2) (by decide)
    norm_num [Nat.factorial] at h ⊢
    exact h
  · simp
  · simp
  · simp only [Nat.factorial_zero, Nat.cast_one, zero_div, pow_zero, mul_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]

end Combinatorics.BinomialStirling
