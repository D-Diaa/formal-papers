/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Nat.Choose.Central

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Vandermonde
import PaperLib.Combinatorics.Enumerative.BinomialStirling.RobbinsStirling

/-!
# Sharp Non-Asymptotic Binomial, Entropy-Tail, and Central Binomial Inequalities

This module builds on Robbins' factorial bounds, Mathlib's `Nat.choose_le_pow_div`, and Mathlib's
`Real.sum_choose_le_exp_pow` to provide a non-asymptotic suite of binomial inequalities over `ℝ`
together with universe-polymorphic semiring cast identities for Chu–Vandermonde and hockey-stick
sums, proved unconditionally under standard Lean axioms:

- Elementary power bounds:
  $$\left(\frac{n}{k}\right)^k \le \binom{n}{k} \le \left(\frac{e n}{k}\right)^k \qquad
    (1 \le k \le n,\text{ with upper bound for all } n \in \mathbb{N},\ k \ge 1).$$
- Sharp binary-entropy tail bounds using `Real.binEntropy`
  ($h(p) = -p \log p - (1 - p) \log(1 - p)$):
  $$\binom{n}{k} \le \exp(n \cdot h(k/n)) \quad (1 \le n,\ k \le n), \qquad
    \sum_{j=0}^{k} \binom{n}{j} \le \exp(n \cdot h(k/n)) \quad (1 \le n,\ k \le n / 2).$$
- Two-sided Robbins–Stirling binomial bounds for $1 \le k < n$:
  $$\frac{1}{\sqrt{8 k (1 - k/n)}} \exp(n \cdot h(k/n))
    \le \binom{n}{k}
    < \frac{1}{\sqrt{2\pi k (1 - k/n)}} \exp(n \cdot h(k/n)),$$
  with exact equality in the lower bound at $(n, k) = (2, 1)$.
- Sharp central binomial bounds derived from Robbins–Stirling:
  $$\frac{4^n}{\sqrt{\pi (n + 1/2)}} < \binom{2n}{n} < \frac{4^n}{\sqrt{\pi n}} \qquad (n \ge 1),$$
  with the lower bound valid for every $n \in \mathbb{N}$ and accompanied by sharper exponential
  Robbins–Stirling factors.
- Universe-polymorphic semiring cast forms of Chu–Vandermonde and the hockey-stick identity,
  together with real-cast corollaries.

## Main results

- `PaperLib.Combinatorics.Enumerative.BinomialStirling.choose_ge_div_pow`,
  `PaperLib.Combinatorics.Enumerative.BinomialStirling.choose_le_exp_mul_div_pow`: elementary
  multiplicative lower and upper binomial bounds $(n / k)^k \le \binom{n}{k} \le (e n / k)^k$.
- `PaperLib.Combinatorics.Enumerative.BinomialStirling.exp_mul_binEntropy_eq`,
  `choose_le_exp_binEntropy`, `sum_choose_le_exp_binEntropy`: binary-entropy upper bounds for
  individual binomial coefficients and lower tails $k \le n / 2$.
- `PaperLib.Combinatorics.Enumerative.BinomialStirling.choose_le_binEntropy_div_sqrt_strict`,
  `choose_le_binEntropy_div_sqrt`, `choose_ge_binEntropy_div_sqrt`: sharp two-sided
  Robbins–Stirling entropy bounds for $1 \le k < n$.
- `PaperLib.Combinatorics.Enumerative.BinomialStirling.centralBinom_lower_robbins`,
  `centralBinom_upper_robbins`, `centralBinom_lower_strict`, `centralBinom_upper_strict`,
  `centralBinom_lower`, `centralBinom_upper`: sharp central binomial bounds.
- `PaperLib.Combinatorics.Enumerative.BinomialStirling.chu_vandermonde_cast`,
  `chu_vandermonde_range_cast`, `sum_choose_sq_eq_centralBinom_cast`, `hockey_stick_range_cast`,
  `hockey_stick_Icc_cast`, `sum_choose_sq_lower`, `sum_choose_sq_upper`,
  `hockey_stick_le_exp_mul_div_pow`: Chu–Vandermonde and hockey-stick cast identities and
  inequality corollaries.

## References

* [P. Flajolet and R. Sedgewick, *Analytic Combinatorics*][flajolet_sedgewick2009] (2009),
  Cambridge University Press, doi:10.1017/cbo9780511801655.
* [L. Comtet, *Advanced Combinatorics*][comtet1974] (1974), D. Reidel Publishing Company,
  doi:10.1007/978-94-010-2196-8.
* [L. Lovász, *Combinatorial Problems and Exercises*][lovasz2007] (2007), American Mathematical
  Society, doi:10.1090/chel/361.
* [H. Robbins, *A Remark on Stirling's Formula*][robbins1955] (1955), The American Mathematical
  Monthly, doi:10.2307/2308012.
* [L. H. Harper, *Stirling Behavior is Asymptotically Normal*][harper1967] (1967), The Annals of
  Mathematical Statistics, doi:10.1214/aoms/1177698956.

## Tags

binomial coefficients, Stirling's formula, binary entropy, central binomial coefficient,
Chu–Vandermonde identity, hockey-stick identity
-/

public section

open Real
open scoped Nat

namespace PaperLib.Combinatorics.Enumerative.BinomialStirling

open Combinatorics.BinomialStirling

/-! ### Elementary multiplicative binomial bounds -/

/-- Elementary lower bound $(n / k)^k \le \binom{n}{k}$ for all `1 ≤ k ≤ n`. -/
theorem choose_ge_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ((n : ℝ) / (k : ℝ)) ^ k ≤ (n.choose k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hfac_pos : (0 : ℝ) < k ! := Nat.cast_pos.2 (Nat.factorial_pos k)
  have hprod_desc : (n.descFactorial k : ℝ) = ∏ i ∈ Finset.range k, ((n - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_prod_range n k
  have hprod_fac : (k ! : ℝ) = ∏ i ∈ Finset.range k, ((k - i : ℕ) : ℝ) := by
    have h := Nat.descFactorial_eq_prod_range k k
    rw [Nat.descFactorial_self] at h
    exact_mod_cast h
  have hchoose_eq :
      (n.choose k : ℝ) = ∏ i ∈ Finset.range k, (((n - i : ℕ) : ℝ) / ((k - i : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, ← hprod_desc, ← hprod_fac, eq_div_iff hfac_pos.ne']
    have hnat : n.choose k * k ! = n.descFactorial k := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast hnat
  have hpow_eq : ((n : ℝ) / (k : ℝ)) ^ k = ∏ _i ∈ Finset.range k, ((n : ℝ) / (k : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hchoose_eq, hpow_eq]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  have hi_lt : i < k := Finset.mem_range.1 hi
  have hki_pos : (0 : ℝ) < ((k - i : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  rw [div_le_div_iff₀ hk_pos hki_pos]
  have hnat : n * (k - i) ≤ (n - i) * k := by
    have h1 : n * (k - i) + n * i = n * k := by
      rw [← mul_add, Nat.sub_add_cancel hi_lt.le]
    have h2 : (n - i) * k + i * k = n * k := by
      rw [← add_mul, Nat.sub_add_cancel (hi_lt.le.trans hkn)]
    have h3 : i * k ≤ n * i := by
      rw [mul_comm n i]
      exact Nat.mul_le_mul_left i hkn
    omega
  exact_mod_cast hnat

/-- Elementary upper bound $\binom{n}{k} \le (e n / k)^k$ valid for all `n : ℕ` and `1 ≤ k`. -/
theorem choose_le_exp_mul_div_pow (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (n.choose k : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hpow_fac : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := by
    simpa only [Nat.cast_pow] using Nat.choose_le_pow_div (α := ℝ) k n
  have hfac_low : ((k : ℝ) / Real.exp 1) ^ k ≤ (k ! : ℝ) := div_exp_pow_le_factorial k
  have hpow_pos : (0 : ℝ) < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  calc
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k ! : ℝ) := hpow_fac
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) / Real.exp 1) ^ k :=
        div_le_div_of_nonneg_left (by positivity) hpow_pos hfac_low
    _ = (Real.exp 1 * (n : ℝ) / (k : ℝ)) ^ k := by
        rw [← div_pow]
        congr 1
        field_simp [hk_pos.ne', (Real.exp_pos 1).ne']

/-! ### Binary-entropy tail bounds -/

private lemma one_sub_div_natCast {n k : ℕ} (hk : k ≤ n) (hn : 1 ≤ n) :
    1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Nat.cast_sub hk]
  field_simp [hn_pos.ne']

/-- Exact exponential identity for `Real.binEntropy` at rational parameter $k / n$ ($1 \le k < n$):
$$\exp(n \cdot h(k/n)) = \left(\frac{n}{k}\right)^k \left(\frac{n}{n - k}\right)^{n - k}.$$ -/
theorem exp_mul_binEntropy_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) =
      ((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have h1mp := one_sub_div_natCast hkn.le (hk.trans hkn.le)
  have hexp_arg :
      (n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ)) =
        (k : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
          ((n - k : ℕ) : ℝ) * Real.log ((n : ℝ) / ((n - k : ℕ) : ℝ)) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1mp, Real.negMulLog_def]
    dsimp only
    rw [Real.log_div hn_pos.ne' hk_pos.ne', Real.log_div hn_pos.ne' hm_pos.ne',
      Real.log_div hk_pos.ne' hn_pos.ne', Real.log_div hm_pos.ne' hn_pos.ne']
    field_simp [hn_pos.ne']
    ring
  rw [hexp_arg, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (div_pos hn_pos hk_pos), Real.exp_log (div_pos hn_pos hm_pos)]

private lemma sum_choose_mul_pow_mul_one_sub_pow (n : ℕ) (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
  have h := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm

private lemma inv_pow_mul_one_sub_pow_eq_exp_binEntropy {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k))⁻¹ =
      Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  rw [exp_mul_binEntropy_eq hk hkn, mul_inv, ← inv_pow, ← inv_pow,
    one_sub_div_natCast hkn.le (hk.trans hkn.le), inv_div, inv_div]

/-- Sharp binary-entropy upper bound $\binom{n}{k} \le \exp(n \cdot h(k / n))$ for all
`1 ≤ n` and `k ≤ n`. -/
theorem choose_le_exp_binEntropy {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) :
    (n.choose k : ℝ) ≤ Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos_nat
  · simp
  rcases eq_or_lt_of_le hkn with rfl | hkn_lt
  · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simp [div_self hk_ne]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos_nat
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    set p : ℝ := (k : ℝ) / (n : ℝ) with hp
    have hp_pos : 0 < p := div_pos hk_pos hn_pos
    have h1mp_pos : 0 < 1 - p := by
      rw [hp, sub_pos, div_lt_one hn_pos]
      exact_mod_cast hkn_lt
    have hterm_le_one : (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) ≤ 1 := by
      have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hkn)
      have hsingle := Finset.single_le_sum
        (f := fun j ↦ (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))
        (fun j _ ↦ by positivity) hmem
      linarith [sum_choose_mul_pow_mul_one_sub_pow n p]
    have hprod_pos : 0 < p ^ k * (1 - p) ^ (n - k) :=
      mul_pos (pow_pos hp_pos k) (pow_pos h1mp_pos (n - k))
    calc
      (n.choose k : ℝ) = ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) *
          (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
        field_simp [hprod_pos.ne']
      _ ≤ 1 * (p ^ k * (1 - p) ^ (n - k))⁻¹ :=
        mul_le_mul_of_nonneg_right hterm_le_one (inv_nonneg.2 hprod_pos.le)
      _ = Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
        rw [one_mul, hp, inv_pow_mul_one_sub_pow_eq_exp_binEntropy hk_pos_nat hkn_lt]

/-- Sharp binary-entropy lower-tail sum bound
$\sum_{j=0}^{k} \binom{n}{j} \le \exp(n \cdot h(k / n))$ for `1 ≤ n` and `k ≤ n / 2`. -/
theorem sum_choose_le_exp_binEntropy {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n / 2) :
    ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
      Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  have h2k : 2 * k ≤ n := (Nat.le_div_iff_mul_le zero_lt_two).1 hkn |> fun h ↦ by omega
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos_nat
  · simp
  · have hkn_lt : k < n := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 hk_pos_nat
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    set p : ℝ := (k : ℝ) / (n : ℝ) with hp
    have hp_pos : 0 < p := div_pos hk_pos hn_pos
    have h1mp_pos : 0 < 1 - p := by
      rw [hp, sub_pos, div_lt_one hn_pos]
      exact_mod_cast hkn_lt
    have hp_le_1mp : p ≤ 1 - p := by
      have hk_le_half : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k
      rw [hp, le_sub_iff_add_le, ← two_mul, ← mul_div_assoc, div_le_iff₀ hn_pos]
      linarith
    have hratio_le : p / (1 - p) ≤ 1 := (div_le_one h1mp_pos).2 hp_le_1mp
    have hweight : ∀ j ≤ k, p ^ k * (1 - p) ^ (n - k) ≤ p ^ j * (1 - p) ^ (n - j) := by
      intro j hjk
      have hpow_le : (p / (1 - p)) ^ k ≤ (p / (1 - p)) ^ j :=
        pow_le_pow_of_le_one (div_pos hp_pos h1mp_pos).le hratio_le hjk
      have hmul := mul_le_mul_of_nonneg_right hpow_le (pow_pos h1mp_pos n).le
      have hlhs : (p / (1 - p)) ^ k * (1 - p) ^ n = p ^ k * (1 - p) ^ (n - k) := by
        rw [div_pow, show (1 - p) ^ n = (1 - p) ^ k * (1 - p) ^ (n - k) by
          rw [← pow_add, Nat.add_sub_cancel' hkn_lt.le]]
        field_simp [(pow_pos h1mp_pos k).ne']
      have hrhs : (p / (1 - p)) ^ j * (1 - p) ^ n = p ^ j * (1 - p) ^ (n - j) := by
        rw [div_pow, show (1 - p) ^ n = (1 - p) ^ j * (1 - p) ^ (n - j) by
          rw [← pow_add, Nat.add_sub_cancel' (hjk.trans hkn_lt.le)]]
        field_simp [(pow_pos h1mp_pos j).ne']
      linarith
    have hsum_le_one :
        p ^ k * (1 - p) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤ 1 := by
      have h1 :
          p ^ k * (1 - p) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) ≤
            ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        rw [mul_comm (p ^ k * (1 - p) ^ (n - k))]
        exact mul_le_mul_of_nonneg_left (hweight j hjk) (Nat.cast_nonneg _)
      have h2 :
          ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) ≤
            ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hkn_lt.le)) (fun j _ _ ↦ by positivity)
      have hbinom := sum_choose_mul_pow_mul_one_sub_pow n p
      have hbinom' :
          ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) = 1 := by
        simpa only [mul_assoc] using hbinom
      linarith
    have hprod_pos : 0 < p ^ k * (1 - p) ^ (n - k) :=
      mul_pos (pow_pos hp_pos k) (pow_pos h1mp_pos (n - k))
    calc
      ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)
        = (p ^ k * (1 - p) ^ (n - k) * ∑ j ∈ Finset.range (k + 1), (n.choose j : ℝ)) *
            (p ^ k * (1 - p) ^ (n - k))⁻¹ := by
          field_simp [hprod_pos.ne']
      _ ≤ 1 * (p ^ k * (1 - p) ^ (n - k))⁻¹ :=
          mul_le_mul_of_nonneg_right hsum_le_one (inv_nonneg.2 hprod_pos.le)
      _ = Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
          rw [one_mul, hp, inv_pow_mul_one_sub_pow_eq_exp_binEntropy hk_pos_nat hkn_lt]

/-! ### Two-sided Robbins–Stirling binomial bounds -/

private lemma stirlingApprox_choose_ratio {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k)) =
      (1 / Real.sqrt (2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
        Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [stirlingApprox_def, stirlingApprox_def, stirlingApprox_def, exp_mul_binEntropy_eq hk hkn]
  have hpow :
      ((n : ℝ) / Real.exp 1) ^ n /
          (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k)) =
        ((n : ℝ) / (k : ℝ)) ^ k * ((n : ℝ) / ((n - k : ℕ) : ℝ)) ^ (n - k) := by
    rw [div_pow, div_pow, div_pow, div_pow, div_pow]
    have hne : (Real.exp 1) ^ n = (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn.le]
    have hnn : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkn.le]
    rw [hne, hnn]
    field_simp [(pow_pos hexp_pos k).ne', (pow_pos hexp_pos (n - k)).ne',
      (pow_pos hk_pos k).ne', (pow_pos hm_pos (n - k)).ne']
  have hsqrt :
      Real.sqrt (2 * Real.pi * (n : ℝ)) /
          (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
        1 / Real.sqrt (2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
    have harg :
        2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) =
          2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [one_sub_div_natCast hkn.le (hk.trans hkn.le)]
      ring
    rw [harg, Real.sqrt_div (by positivity), one_div_div,
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (k : ℝ))]
    have h2pi :
        Real.sqrt (2 * Real.pi * (n : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (n : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hden :
        Real.sqrt (2 * Real.pi * (k : ℝ) * (2 * Real.pi * ((n - k : ℕ) : ℝ))) =
          Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ)) := by
      rw [show 2 * Real.pi * (k : ℝ) * (2 * Real.pi * ((n - k : ℕ) : ℝ)) =
        (2 * Real.pi) * (2 * Real.pi * (k : ℝ) * ((n - k : ℕ) : ℝ)) by ring,
        Real.sqrt_mul (by positivity)]
    rw [h2pi, hden]
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [h2pi_ne]
  have hsplit :
      Real.sqrt (2 * Real.pi * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n /
          (Real.sqrt (2 * Real.pi * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k *
            (Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)) *
              (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) =
        (Real.sqrt (2 * Real.pi * (n : ℝ)) /
            (Real.sqrt (2 * Real.pi * (k : ℝ)) * Real.sqrt (2 * Real.pi * ((n - k : ℕ) : ℝ)))) *
          (((n : ℝ) / Real.exp 1) ^ n /
            (((k : ℝ) / Real.exp 1) ^ k * (((n - k : ℕ) : ℝ) / Real.exp 1) ^ (n - k))) := by
    ring
  rw [hsplit, hsqrt, hpow]

/-- Strict Robbins–Stirling upper bound on $\binom{n}{k}$ for all $1 \le k < n$:
$$\binom{n}{k} < \frac{1}{\sqrt{2\pi k (1 - k/n)}} \exp(n \cdot h(k/n)).$$ -/
theorem choose_le_binEntropy_div_sqrt_strict {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) <
      (1 / Real.sqrt (2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
        Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) := by
  have hm : 1 ≤ n - k := by omega
  have hn : 1 ≤ n := by omega
  have hchoose_eq : (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) :=
    Nat.cast_choose ℝ hkn.le
  have hnum := robbins_factorial_upper_strict hn
  have hden1 := robbins_factorial_lower_strict hk
  have hden2 := robbins_factorial_lower_strict hm
  have hden_lt :
      (stirlingApprox k * Real.exp (1 / (12 * (k : ℝ) + 1))) *
          (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1))) <
        (k ! : ℝ) * ((n - k)! : ℝ) :=
    mul_lt_mul'' hden1 hden2 (by positivity [stirlingApprox_pos hk])
      (by positivity [stirlingApprox_pos hm])
  have hdiv :
      (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) <
        (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ)))) /
          ((stirlingApprox k * Real.exp (1 / (12 * (k : ℝ) + 1))) *
            (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1)))) := by
    have hsk : 0 < stirlingApprox k := stirlingApprox_pos hk
    have hsm : 0 < stirlingApprox (n - k) := stirlingApprox_pos hm
    exact (div_lt_div_iff₀ (by positivity) (by positivity)).2
      (mul_lt_mul'' hnum hden_lt (by positivity) (by positivity))
  have hexp_lt_one :
      Real.exp (1 / (12 * (n : ℝ))) /
          (Real.exp (1 / (12 * (k : ℝ) + 1)) *
            Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1))) < 1 := by
    rw [← Real.exp_add, ← Real.exp_sub, Real.exp_lt_one_iff]
    have hlt1 : 1 / (12 * (n : ℝ)) < 1 / (12 * (k : ℝ) + 1) := by
      have hk_le : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hpos2 : (0 : ℝ) < 1 / (12 * ((n - k : ℕ) : ℝ) + 1) := by positivity
    linarith
  have hratio_eq :
      (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ)))) /
          ((stirlingApprox k * Real.exp (1 / (12 * (k : ℝ) + 1))) *
            (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1)))) =
        (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) *
          (Real.exp (1 / (12 * (n : ℝ))) /
            (Real.exp (1 / (12 * (k : ℝ) + 1)) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1)))) := by
    ring
  rw [hchoose_eq, ← stirlingApprox_choose_ratio hk hkn]
  have hst_ratio_pos : 0 < stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k)) :=
    div_pos (stirlingApprox_pos hn) (mul_pos (stirlingApprox_pos hk) (stirlingApprox_pos hm))
  calc
    (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ))
      < (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) *
          (Real.exp (1 / (12 * (n : ℝ))) /
            (Real.exp (1 / (12 * (k : ℝ) + 1)) *
              Real.exp (1 / (12 * ((n - k : ℕ) : ℝ) + 1)))) := by
        linarith
    _ < (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) * 1 :=
        mul_lt_mul_of_pos_left hexp_lt_one hst_ratio_pos
    _ = stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k)) := mul_one _

/-- Non-strict Robbins–Stirling upper bound on $\binom{n}{k}$ for all $1 \le k < n$:
$$\binom{n}{k} \le \frac{1}{\sqrt{2\pi k (1 - k/n)}} \exp(n \cdot h(k/n)).$$ -/
theorem choose_le_binEntropy_div_sqrt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) ≤
      (1 / Real.sqrt (2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
        Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) :=
  (choose_le_binEntropy_div_sqrt_strict hk hkn).le

private lemma one_add_inv_pow_two_mul_add_one_le_eight {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ (2 * m + 1) ≤ 8 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hsum_m :
      HasSum (fun j : ℕ ↦ (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1 / (2 * (m : ℝ) + 1)) ^ (2 * j))
        ((2 * (m : ℝ) + 1) * Real.log (1 + (m : ℝ)⁻¹)) := by
    have h := (Real.hasSum_log_one_add_inv hm_pos).mul_left (2 * (m : ℝ) + 1)
    refine h.congr_fun fun j ↦ ?_
    have hd : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd]
  have hsum_one :
      HasSum (fun j : ℕ ↦ (2 : ℝ) * (1 / (2 * (j : ℝ) + 1)) * (1 / (3 : ℝ)) ^ (2 * j))
        (3 * Real.log 2) := by
    have h := (Real.hasSum_log_one_add_inv zero_lt_one).mul_left 3
    convert h using 1
    · ext j
      rw [pow_succ]
      norm_num
      ring
    · norm_num
  have hlog_le : (2 * (m : ℝ) + 1) * Real.log (1 + 1 / (m : ℝ)) ≤ Real.log 8 := by
    have hle : (2 * (m : ℝ) + 1) * Real.log (1 + (m : ℝ)⁻¹) ≤ 3 * Real.log 2 := by
      refine hasSum_le (fun j ↦ ?_) hsum_m hsum_one
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine pow_le_pow_left₀ (by positivity) ?_ (2 * j)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      norm_num
    rw [one_div, hlog8]
    exact hle
  have hexp := Real.exp_le_exp.2 hlog_le
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 8)] at hexp
  have hlhs :
      Real.exp ((2 * (m : ℝ) + 1) * Real.log (1 + 1 / (m : ℝ))) =
        (1 + 1 / (m : ℝ)) ^ (2 * m + 1) := by
    have hcast : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
    rw [← hcast, Real.exp_nat_mul, Real.exp_log (by positivity)]
  linarith

private lemma choose_ge_binEntropy_div_sqrt_of_one {n : ℕ} (hn : 1 < n) :
    (1 / Real.sqrt (8 * (1 : ℝ) * (1 - (1 : ℝ) / (n : ℝ)))) *
        Real.exp ((n : ℝ) * Real.binEntropy ((1 : ℝ) / (n : ℝ))) ≤ (n.choose 1 : ℝ) := by
  set m : ℕ := n - 1 with hm_def
  have hm : 1 ≤ m := by omega
  have hn_eq : n = m + 1 := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hexp_eq :
      Real.exp ((n : ℝ) * Real.binEntropy ((1 : ℝ) / (n : ℝ))) =
        (n : ℝ) * (1 + 1 / (m : ℝ)) ^ m := by
    have h := exp_mul_binEntropy_eq (n := n) (k := 1) le_rfl hn
    simp only [Nat.cast_one, div_one, pow_one] at h
    rw [h]
    congr 1
    have hfrac : (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / (m : ℝ) := by
      rw [← hm_def, hn_eq]
      push_cast
      field_simp [hm_pos.ne']
    rw [hfrac]
  have hsqrt_eq :
      8 * (1 : ℝ) * (1 - (1 : ℝ) / (n : ℝ)) = 8 * (m : ℝ) / (n : ℝ) := by
    rw [hn_eq]
    push_cast
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
    ring
  rw [Nat.choose_one_right, hexp_eq, hsqrt_eq, one_div_mul_eq_div,
    div_le_iff₀ (Real.sqrt_pos.2 (by positivity))]
  have hbound : (1 + 1 / (m : ℝ)) ^ m ≤ Real.sqrt (8 * (m : ℝ) / (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    have h8 := one_add_inv_pow_two_mul_add_one_le_eight hm
    have hratio : 1 + 1 / (m : ℝ) = (n : ℝ) / (m : ℝ) := by
      rw [hn_eq]
      push_cast
      field_simp [hm_pos.ne']
    have hpow : ((1 + 1 / (m : ℝ)) ^ m) ^ 2 * ((n : ℝ) / (m : ℝ)) =
        (1 + 1 / (m : ℝ)) ^ (2 * m + 1) := by
      rw [← hratio, ← pow_mul, mul_comm m 2, ← pow_succ]
    rw [le_div_iff₀ hn_pos]
    have hmul : ((1 + 1 / (m : ℝ)) ^ m) ^ 2 * (n : ℝ) ≤ 8 * (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right h8 hm_pos.le
      have h2 : (1 + 1 / (m : ℝ)) ^ (2 * m + 1) * (m : ℝ) =
          ((1 + 1 / (m : ℝ)) ^ m) ^ 2 * (n : ℝ) := by
        rw [← hpow]
        field_simp [hm_pos.ne']
      linarith
    exact hmul
  have hmul := mul_le_mul_of_nonneg_left hbound hn_pos.le
  linarith

/-- Sharp two-sided Robbins–Stirling lower bound on $\binom{n}{k}$ for all $1 \le k < n$:
$$\frac{1}{\sqrt{8 k (1 - k/n)}} \exp(n \cdot h(k/n)) \le \binom{n}{k},$$
with exact equality at $(n, k) = (2, 1)$. -/
theorem choose_ge_binEntropy_div_sqrt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (1 / Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
        Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) ≤ (n.choose k : ℝ) := by
  -- Step 1: Boundary case `k = 1`.
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa only [Nat.cast_one] using choose_ge_binEntropy_div_sqrt_of_one hkn
  -- Step 2: Boundary case `k = n - 1` via symmetry.
  have hm1 : 1 ≤ n - k := by omega
  rcases eq_or_lt_of_le hm1 with hm_eq | hm2
  · have hsym_choose : n.choose k = n.choose 1 := by
      rw [← Nat.choose_symm hkn.le, ← hm_eq]
    have hn1 : 1 < n := by omega
    have hfrac : (k : ℝ) / (n : ℝ) = 1 - (1 : ℝ) / (n : ℝ) := by
      have hnk : k = n - 1 := by omega
      rw [hnk, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hn_ne]
    have hprod : (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) = (1 : ℝ) * (1 - (1 : ℝ) / (n : ℝ)) := by
      have hnk : k = n - 1 := by omega
      rw [hfrac, hnk, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
      field_simp [hn_ne]
      ring
    rw [hsym_choose, mul_assoc 8, hprod, ← mul_assoc 8, hfrac, Real.binEntropy_one_sub]
    exact choose_ge_binEntropy_div_sqrt_of_one hn1
  -- Step 3: Interior case `2 ≤ k ≤ n - 2` via Robbins' two-sided factorial bounds.
  · have hn : 1 ≤ n := by omega
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hchoose_eq : (n.choose k : ℝ) = (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) :=
      Nat.cast_choose ℝ hkn.le
    have hnum := robbins_factorial_lower hn
    have hden1 := robbins_factorial_upper hk
    have hden2 := robbins_factorial_upper hm1
    have hden_le :
        (k ! : ℝ) * ((n - k)! : ℝ) ≤
          (stirlingApprox k * Real.exp (1 / (12 * (k : ℝ)))) *
            (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) :=
      mul_le_mul hden1 hden2 (Nat.cast_nonneg _)
        (mul_nonneg (stirlingApprox_nonneg k) (Real.exp_pos _).le)
    have hdiv :
        (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1))) /
            ((stirlingApprox k * Real.exp (1 / (12 * (k : ℝ)))) *
              (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) ≤
          (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) :=
      div_le_div₀ (by positivity) hnum
        (mul_pos (Nat.cast_pos.2 (Nat.factorial_pos k))
          (Nat.cast_pos.2 (Nat.factorial_pos (n - k)))) hden_le
    have hconst : Real.sqrt (2 * Real.pi) / Real.sqrt 8 ≤
        Real.exp (1 / (12 * (n : ℝ) + 1)) /
          (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) := by
      have hexp_ge :
          Real.exp (-1 / 12 : ℝ) ≤
            Real.exp (1 / (12 * (n : ℝ) + 1)) /
              (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ)))) := by
        rw [← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp]
        have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        have hm2r : (2 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hm2
        have h1 : 1 / (12 * (k : ℝ)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h2 : 1 / (12 * ((n - k : ℕ) : ℝ)) ≤ 1 / 24 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h3 : (0 : ℝ) < 1 / (12 * (n : ℝ) + 1) := by positivity
        linarith
      have hsqrt_le : Real.sqrt (2 * Real.pi) / Real.sqrt 8 ≤ Real.exp (-1 / 12 : ℝ) := by
        have hsq : (Real.sqrt (2 * Real.pi) / Real.sqrt 8) ^ 2 ≤ (Real.exp (-1 / 12 : ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by norm_num),
            ← Real.exp_nat_mul]
          have h1 : (5 / 6 : ℝ) ≤ Real.exp (-1 / 6 : ℝ) := by
            linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]
          have h2 : (2 : ℝ) * (-1 / 12 : ℝ) = -1 / 6 := by ring
          rw [Nat.cast_ofNat, h2]
          have hpi : 2 * Real.pi / 8 ≤ 5 / 6 := by linarith [Real.pi_lt_d2]
          exact hpi.trans h1
        exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le hsq
      exact hsqrt_le.trans hexp_ge
    have hst_ratio_pos : 0 < stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k)) :=
      div_pos (stirlingApprox_pos hn) (mul_pos (stirlingApprox_pos hk) (stirlingApprox_pos hm1))
    have hfactor :
        (1 / Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)))) *
            Real.exp ((n : ℝ) * Real.binEntropy ((k : ℝ) / (n : ℝ))) =
          (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) *
            (Real.sqrt (2 * Real.pi) / Real.sqrt 8) := by
      rw [stirlingApprox_choose_ratio hk hkn]
      have h1mk : 0 < (k : ℝ) * (1 - (k : ℝ) / (n : ℝ)) := by
        have : 0 < 1 - (k : ℝ) / (n : ℝ) := by
          rw [sub_pos, div_lt_one hn_pos]
          exact_mod_cast hkn
        exact mul_pos hk_pos this
      have hsq1 : Real.sqrt (8 * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) =
          Real.sqrt 8 * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
        rw [mul_assoc 8, Real.sqrt_mul (by norm_num)]
      have hsq2 : Real.sqrt (2 * Real.pi * (k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) =
          Real.sqrt (2 * Real.pi) * Real.sqrt ((k : ℝ) * (1 - (k : ℝ) / (n : ℝ))) := by
        rw [mul_assoc (2 * Real.pi), Real.sqrt_mul (by positivity)]
      rw [hsq1, hsq2]
      field_simp [(Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
        (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 8)).ne',
        (Real.sqrt_pos.2 h1mk).ne']
    rw [hchoose_eq, hfactor]
    calc
      (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) *
          (Real.sqrt (2 * Real.pi) / Real.sqrt 8)
        ≤ (stirlingApprox n / (stirlingApprox k * stirlingApprox (n - k))) *
            (Real.exp (1 / (12 * (n : ℝ) + 1)) /
              (Real.exp (1 / (12 * (k : ℝ))) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) :=
          mul_le_mul_of_nonneg_left hconst hst_ratio_pos.le
      _ = (stirlingApprox n * Real.exp (1 / (12 * (n : ℝ) + 1))) /
            ((stirlingApprox k * Real.exp (1 / (12 * (k : ℝ)))) *
              (stirlingApprox (n - k) * Real.exp (1 / (12 * ((n - k : ℕ) : ℝ))))) := by
          ring
      _ ≤ (n ! : ℝ) / ((k ! : ℝ) * ((n - k)! : ℝ)) := hdiv

/-! ### Sharp central binomial bounds -/

private lemma centralBinom_eq_gamma_ratio (n : ℕ) :
    (n.centralBinom : ℝ) =
      (4 : ℝ) ^ n / Real.sqrt Real.pi *
        (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma ((n : ℝ) + 1)) := by
  rw [gamma_nat_add_half_div_gamma_nat_add_one_eq]
  have hfac_nat : n.centralBinom * n ! * n ! = (2 * n)! := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left n zero_lt_two)
    rwa [show 2 * n - n = n by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  have hfac : ((2 * n)! : ℝ) = (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 := by
    have h : (n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ) = ((2 * n)! : ℝ) := by
      exact_mod_cast hfac_nat
    linarith [show (n.centralBinom : ℝ) * (n ! : ℝ) * (n ! : ℝ) =
      (n.centralBinom : ℝ) * (n ! : ℝ) ^ 2 by ring]
  rw [hfac]
  field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne',
    (by positivity : (4 : ℝ) ^ n ≠ 0),
    Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)]

private lemma four_pow_div_sqrt_pi_mul_div_sqrt (n : ℕ) (x : ℝ) :
    (4 : ℝ) ^ n / Real.sqrt Real.pi * (1 / Real.sqrt x) =
      (4 : ℝ) ^ n / Real.sqrt (Real.pi * x) := by
  rw [Real.sqrt_mul Real.pi_pos.le]
  ring

/-- Sharp Robbins–Stirling lower bound on the central binomial coefficient for `n ≥ 1`:
$$\frac{4^n}{\sqrt{\pi n}} \exp\!\left(\frac{1}{24n + 1} - \frac{1}{6n}\right) < \binom{2n}{n}.$$ -/
theorem centralBinom_lower_robbins {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        Real.exp (1 / (24 * (n : ℝ) + 1) - 1 / (6 * (n : ℝ))) < (n.centralBinom : ℝ) := by
  rw [centralBinom_eq_gamma_ratio]
  have h4pi : 0 < (4 : ℝ) ^ n / Real.sqrt Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left (gamma_ratio_lower_robbins hn) h4pi
  rwa [← mul_assoc, four_pow_div_sqrt_pi_mul_div_sqrt] at hmul

/-- Sharp Robbins–Stirling upper bound on the central binomial coefficient for `n ≥ 1`:
$$\binom{2n}{n}
  < \frac{4^n}{\sqrt{\pi n}} \exp\!\left(\frac{1}{24n} - \frac{2}{12n + 1}\right).$$ -/
theorem centralBinom_upper_robbins {n : ℕ} (hn : 1 ≤ n) :
    (n.centralBinom : ℝ) <
      (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) *
        Real.exp (1 / (24 * (n : ℝ)) - 2 / (12 * (n : ℝ) + 1)) := by
  rw [centralBinom_eq_gamma_ratio]
  have h4pi : 0 < (4 : ℝ) ^ n / Real.sqrt Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left (gamma_ratio_upper_robbins hn) h4pi
  rwa [← mul_assoc, four_pow_div_sqrt_pi_mul_div_sqrt] at hmul

/-- Strict lower central binomial bound $\frac{4^n}{\sqrt{\pi (n + 1/2)}} < \binom{2n}{n}$
valid for every `n : ℕ`. -/
theorem centralBinom_lower_strict (n : ℕ) :
    (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) < (n.centralBinom : ℝ) := by
  rw [centralBinom_eq_gamma_ratio]
  have h4pi : 0 < (4 : ℝ) ^ n / Real.sqrt Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left (gamma_ratio_lower n) h4pi
  rwa [four_pow_div_sqrt_pi_mul_div_sqrt] at hmul

/-- Strict upper central binomial bound $\binom{2n}{n} < \frac{4^n}{\sqrt{\pi n}}$
valid for every `n ≥ 1`. -/
theorem centralBinom_upper_strict {n : ℕ} (hn : 1 ≤ n) :
    (n.centralBinom : ℝ) < (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
  rw [centralBinom_eq_gamma_ratio]
  have h4pi : 0 < (4 : ℝ) ^ n / Real.sqrt Real.pi := by positivity
  have hmul := mul_lt_mul_of_pos_left (gamma_ratio_upper hn) h4pi
  rwa [four_pow_div_sqrt_pi_mul_div_sqrt] at hmul

/-- Non-strict lower central binomial bound $\frac{4^n}{\sqrt{\pi (n + 1/2)}} \le \binom{2n}{n}$
valid for every `n : ℕ`. -/
theorem centralBinom_lower (n : ℕ) :
    (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤ (n.centralBinom : ℝ) :=
  (centralBinom_lower_strict n).le

/-- Non-strict upper central binomial bound $\binom{2n}{n} \le \frac{4^n}{\sqrt{\pi n}}$
valid for every `n ≥ 1`. -/
theorem centralBinom_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.centralBinom : ℝ) ≤ (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) :=
  (centralBinom_upper_strict hn).le

/-! ### Chu–Vandermonde and hockey-stick cast corollaries -/

/-- Universe-polymorphic semiring cast form of the Chu–Vandermonde identity (antidiagonal form). -/
theorem chu_vandermonde_cast {R : Type*} [Semiring R] (m n k : ℕ) :
    (((m + n).choose k : ℕ) : R) =
      ∑ ij ∈ Finset.antidiagonal k, (m.choose ij.1 : R) * (n.choose ij.2 : R) := by
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    congrArg (Nat.cast : ℕ → R) (Nat.add_choose_eq m n k)

/-- Universe-polymorphic semiring cast form of the Chu–Vandermonde identity (range form). -/
theorem chu_vandermonde_range_cast {R : Type*} [Semiring R] (m n k : ℕ) :
    (((m + n).choose k : ℕ) : R) =
      ∑ j ∈ Finset.range (k + 1), (m.choose j : R) * (n.choose (k - j) : R) := by
  rw [chu_vandermonde_cast, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (m.choose a : R) * (n.choose b : R)) k]

/-- Universe-polymorphic semiring cast identity
$\sum_{k=0}^{n} \binom{n}{k}^2 = \binom{2n}{n}$. -/
theorem sum_choose_sq_eq_centralBinom_cast {R : Type*} [Semiring R] (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : R) ^ 2 = (n.centralBinom : R) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  simpa only [Nat.cast_sum, Nat.cast_pow] using
    congrArg (Nat.cast : ℕ → R) (Nat.sum_range_choose_sq n)

/-- Universe-polymorphic semiring cast form of the hockey-stick identity (range form):
$\sum_{i=0}^{n} \binom{i + k}{k} = \binom{n + k + 1}{k + 1}$. -/
theorem hockey_stick_range_cast {R : Type*} [Semiring R] (n k : ℕ) :
    ∑ i ∈ Finset.range (n + 1), (((i + k).choose k : ℕ) : R) =
      (((n + k + 1).choose (k + 1) : ℕ) : R) := by
  simpa only [Nat.cast_sum] using
    congrArg (Nat.cast : ℕ → R) (Nat.sum_range_add_choose n k)

/-- Universe-polymorphic semiring cast form of the hockey-stick identity (`Finset.Icc` form):
$\sum_{i=k}^{n} \binom{i}{k} = \binom{n + 1}{k + 1}$. -/
theorem hockey_stick_Icc_cast {R : Type*} [Semiring R] (n k : ℕ) :
    ∑ i ∈ Finset.Icc k n, ((i.choose k : ℕ) : R) = (((n + 1).choose (k + 1) : ℕ) : R) := by
  simpa only [Nat.cast_sum] using
    congrArg (Nat.cast : ℕ → R) (Nat.sum_Icc_choose n k)

/-- Real-cast Chu–Vandermonde lower bound for $\sum_{k=0}^{n} \binom{n}{k}^2$ for all `n : ℕ`. -/
theorem sum_choose_sq_lower (n : ℕ) :
    (4 : ℝ) ^ n / Real.sqrt (Real.pi * ((n : ℝ) + 1 / 2)) ≤
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 := by
  rw [sum_choose_sq_eq_centralBinom_cast]
  exact centralBinom_lower n

/-- Real-cast Chu–Vandermonde upper bound for $\sum_{k=0}^{n} \binom{n}{k}^2$ for `n ≥ 1`. -/
theorem sum_choose_sq_upper {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) ^ 2 ≤
      (4 : ℝ) ^ n / Real.sqrt (Real.pi * (n : ℝ)) := by
  rw [sum_choose_sq_eq_centralBinom_cast]
  exact centralBinom_upper hn

/-- Real-cast hockey-stick upper bound
$\sum_{i=k}^{n} \binom{i}{k} \le \left(\frac{e(n + 1)}{k + 1}\right)^{k+1}$ for all `n k : ℕ`. -/
theorem hockey_stick_le_exp_mul_div_pow (n k : ℕ) :
    ∑ i ∈ Finset.Icc k n, (i.choose k : ℝ) ≤
      (Real.exp 1 * ((n + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
  rw [hockey_stick_Icc_cast]
  exact choose_le_exp_mul_div_pow (n + 1) (Nat.succ_pos k)

/-! ### Concrete small-$n$ sharpness and boundary witnesses -/

section Examples

-- Exact equality in `choose_ge_binEntropy_div_sqrt` at `(n, k) = (2, 1)`.
example :
    (1 / Real.sqrt (8 * (1 : ℝ) * (1 - (1 : ℝ) / 2))) *
        Real.exp ((2 : ℝ) * Real.binEntropy ((1 : ℝ) / 2)) = ((2 : ℕ).choose 1 : ℝ) := by
  have h12 : (1 : ℝ) / 2 = 2⁻¹ := by norm_num
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h12, Real.binEntropy_two_inv, show (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 2)]
  norm_num [h4]

-- Strict two-sided binary-entropy bounds at `(n, k) = (4, 2)`.
example :
    (1 / Real.sqrt (8 * (2 : ℝ) * (1 - (2 : ℝ) / 4))) *
        Real.exp ((4 : ℝ) * Real.binEntropy ((2 : ℝ) / 4)) < ((4 : ℕ).choose 2 : ℝ) ∧
      ((4 : ℕ).choose 2 : ℝ) <
        (1 / Real.sqrt (2 * Real.pi * (2 : ℝ) * (1 - (2 : ℝ) / 4))) *
          Real.exp ((4 : ℝ) * Real.binEntropy ((2 : ℝ) / 4)) := by
  refine ⟨?_, choose_le_binEntropy_div_sqrt_strict (n := 4) (k := 2) (by decide) (by decide)⟩
  have h24 : (2 : ℝ) / 4 = 2⁻¹ := by norm_num
  rw [h24, Real.binEntropy_two_inv, show (4 : ℝ) * Real.log 2 = Real.log (2 ^ 4) by
    rw [Real.log_pow]; norm_num, Real.exp_log (by norm_num : (0 : ℝ) < 2 ^ 4)]
  have h8 : 8 * (2 : ℝ) * (1 - 2⁻¹) = 8 := by norm_num
  have hchoose : ((4 : ℕ).choose 2 : ℝ) = 6 := by
    exact_mod_cast (by decide : Nat.choose 4 2 = 6)
  rw [h8, hchoose, one_div_mul_eq_div, div_lt_iff₀ (Real.sqrt_pos.2 (by norm_num))]
  have hsq : ((2 : ℝ) ^ 4) ^ 2 < (6 * Real.sqrt 8) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

-- Strict two-sided central binomial bounds at `n = 1`.
example :
    4 / Real.sqrt (Real.pi * (3 / 2 : ℝ)) < ((1 : ℕ).centralBinom : ℝ) ∧
      ((1 : ℕ).centralBinom : ℝ) < 4 / Real.sqrt Real.pi := by
  refine ⟨?_, ?_⟩
  · have h := centralBinom_lower_strict 1
    norm_num at h ⊢
    exact h
  · have h := centralBinom_upper_strict (n := 1) le_rfl
    norm_num at h ⊢
    exact h

-- Necessity of the `k ≤ n / 2` hypothesis in `sum_choose_le_exp_binEntropy` at `(n, k) = (2, 2)`.
example :
    Real.exp ((2 : ℝ) * Real.binEntropy ((2 : ℝ) / 2)) <
      ∑ j ∈ Finset.range 3, ((2 : ℕ).choose j : ℝ) := by
  norm_num [Finset.sum_range_succ, Nat.choose]

end Examples

end PaperLib.Combinatorics.Enumerative.BinomialStirling
