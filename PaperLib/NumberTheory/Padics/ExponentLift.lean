/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.DegenerateExp
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Nat.Choose.Dvd
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Ultrametric Lifting-the-Exponent Theorem over $p$-adic Normed Algebras

For any prime $p$ and ultrametric normed $\mathbb{Q}_p$-algebra $K$ (including $\mathbb{Q}_p$,
$\overline{\mathbb{Q}}_p = \mathrm{PadicAlgCl}\;p$, $\mathbb{C}_p$, and every finite extension of
$\mathbb{Q}_p$), this module proves the ultrametric Lifting-the-Exponent (LTE) theorem inside the
sharp exponential convergence disc $\|q - 1\| < r_p = p^{-1/(p-1)}$ (`Padic.expRadius p`):
\[
  \|q^n - 1\| = \|q - 1\| \cdot \|n\|
  \qquad (n \in \mathbb{N},\; \|q - 1\| < r_p,\; \|1_K\| = 1).
\]
Equivalently, for $q \neq 1$ and $n \ge 1$, the negative base-$p$ log-norm satisfies the additive
valuation identity $-\log_p \|q^n - 1\| = -\log_p \|q - 1\| + v_p(n)$ whenever
$-\log_p \|q - 1\| > (p - 1)^{-1}$. Specializing to $K = \mathbb{Q}_p$ and rational integers
recovers the classical LTE identities $v_p(q^n - 1) = v_p(q - 1) + v_p(n)$ for $p \mid q - 1$
($p$ odd) and for $4 \mid q - 1$ ($p = 2$), together with positive witnesses on
$\mathrm{PadicAlgCl}\;3$ and $\mathbb{Z}$ and the sharp $p = 2$, $q = 3$ boundary counterexample.

## Main declarations

* `PaperLib.Padic.norm_pow_sub_one_eq_of_coprime`: stability $\|q^m - 1\| = \|q - 1\|$ for
  $\|q - 1\| < 1$ and $\gcd(m, p) = 1$ ($m \ge 1$).
* `PaperLib.Padic.norm_pow_prime_sub_one_eq`, `PaperLib.Padic.norm_pow_prime_sub_one_lt_expRadius`,
  `PaperLib.Padic.norm_pow_prime_pow_sub_one_eq`: the prime-power contraction step
  $\|q^p - 1\| = p^{-1} \|q - 1\|$ and invariance of $\|q - 1\| < r_p$.
* `PaperLib.Padic.norm_pow_sub_one_eq_mul`, `PaperLib.Padic.inv_expRadius_lt_iff`,
  `PaperLib.Padic.neg_logb_norm_pow_sub_one_eq`: full ultrametric LTE, logarithmic threshold
  equivalence, and additive log-norm formula.
* `PaperLib.Padic.norm_pow_sub_pow_eq_mul`, `PaperLib.Padic.norm_pow_add_pow_eq_mul`:
  two-variable ultrametric LTE for $x^n - y^n$ and odd-exponent $x^n + y^n$ in ultrametric normed
  field extensions of $\mathbb{Q}_p$.
* `PaperLib.Padic.norm_intCast_sub_one_lt_expRadius_of_ne_two`,
  `PaperLib.Padic.norm_intCast_sub_one_lt_expRadius_two`,
  `PaperLib.Padic.padicValInt_pow_sub_one_eq_of_ne_two`,
  `PaperLib.Padic.padicValInt_pow_sub_one_eq_two`: integer specializations for odd primes and
  $p = 2$.
* Positive and negative sharpness witnesses:
  `PaperLib.Padic.norm_four_sub_one_lt_expRadius_three`,
  `PaperLib.Padic.norm_four_pow_six_sub_one_padicAlgCl_three`,
  `PaperLib.Padic.norm_four_pow_six_sub_one_padicComplex_three`,
  `PaperLib.Padic.neg_logb_norm_four_pow_six_sub_one_padicAlgCl_three`,
  `PaperLib.Padic.padicValInt_five_sq_sub_one_two`,
  `PaperLib.Padic.not_norm_three_sub_one_lt_expRadius_two`,
  `PaperLib.Padic.padicValInt_three_sq_sub_one_ne_two`.
-/

public section

open Finset
open Padic (expRadius expRadius_def expRadius_pos expRadius_lt_one inv_lt_expRadius expRadius_two)

namespace PaperLib.Padic

/-! ### 1. Exponential radius threshold in logarithmic form -/

section RadiusThreshold

variable {p : ℕ} [hp : Fact p.Prime]

private lemma lt_expRadius_iff_pow_sub_one_lt_inv {r : ℝ} (hr : 0 ≤ r) :
    r < expRadius p ↔ r ^ (p - 1) < (p : ℝ)⁻¹ := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hsub_ne : p - 1 ≠ 0 := Nat.sub_ne_zero_of_lt hp.out.one_lt
  have hpow : expRadius p ^ (p - 1) = (p : ℝ)⁻¹ := by
    rw [expRadius_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Nat.cast_sub hp.out.one_le, Nat.cast_one,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hp1.ne'), Real.rpow_neg_one]
  rw [← hpow]
  exact (pow_lt_pow_iff_left₀ hr expRadius_pos.le hsub_ne).symm

/-- For `q ≠ 1` in a normed ring `K`, `((p : ℝ) - 1)⁻¹ < -Real.logb p ‖q - 1‖` holds if and
only if `‖q - 1‖ < Padic.expRadius p`. -/
theorem inv_expRadius_lt_iff {K : Type*} [NormedRing K] {q : K} (hq : q ≠ 1) :
    ((p : ℝ) - 1)⁻¹ < -Real.logb p ‖q - 1‖ ↔ ‖q - 1‖ < expRadius p := by
  have hp1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hnorm : 0 < ‖q - 1‖ := norm_sub_pos_iff.mpr hq
  rw [lt_neg, Real.logb_lt_iff_lt_rpow hp1 hnorm, expRadius_def,
    show -((p : ℝ) - 1)⁻¹ = -(1 : ℝ) / ((p : ℝ) - 1) by ring]

end RadiusThreshold

/-! ### 2. Prime-to-`p` power stability and prime-power contraction -/

section PrimePowerStep

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*}
  [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

omit [IsUltrametricDist K] [NormOneClass K] in
private lemma norm_natCast_mul_eq_norm_padic_mul (m : ℕ) (a : K) :
    ‖(m : K) * a‖ = ‖(m : ℚ_[p])‖ * ‖a‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] K) m, ← Algebra.smul_def, norm_smul]

omit [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] in
private lemma binomial_sub_one_eq {R : Type*} [Ring R] (a : R) {m : ℕ} (hm : 1 ≤ m) :
    (1 + a) ^ m - 1 = (m : R) * a + ∑ k ∈ Ico 2 (m + 1), (m.choose k : R) * a ^ k := by
  have hexp := (Commute.one_right a).add_pow m
  simp only [one_pow, mul_one] at hexp
  have h01 : ∑ k ∈ range (m + 1), a ^ k * (m.choose k : R) =
      1 + (m : R) * a + ∑ k ∈ Ico 2 (m + 1), (m.choose k : R) * a ^ k := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [zero_add, pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_one,
      Nat.choose_one_right, (Nat.cast_commute m a).symm.eq, ← add_assoc]
    congr 1
    exact sum_congr rfl fun k _ ↦ (Nat.cast_commute (m.choose k) (a ^ k)).symm
  rw [add_comm 1 a, hexp, h01]
  abel

/-- **Prime-to-`p` power stability**: if `‖q - 1‖ < 1`, `1 ≤ m`, and `m.Coprime p`, then
`‖q ^ m - 1‖ = ‖q - 1‖`. -/
theorem norm_pow_sub_one_eq_of_coprime {q : K} (hq : ‖q - 1‖ < 1) {m : ℕ} (hm : 1 ≤ m)
    (hmp : m.Coprime p) : ‖q ^ m - 1‖ = ‖q - 1‖ := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  set a : K := q - 1
  have ha_pos : 0 < ‖a‖ := norm_sub_pos_iff.mpr hq1
  have hq_eq : q ^ m - 1 = (m : K) * a + ∑ k ∈ Ico 2 (m + 1), (m.choose k : K) * a ^ k := by
    simpa [a] using binomial_sub_one_eq a hm
  have hmain : ‖(m : K) * a‖ = ‖a‖ := by
    rw [norm_natCast_mul_eq_norm_padic_mul (p := p),
      Padic.norm_natCast_eq_one_iff.mpr hmp.symm, one_mul]
  have htail : ‖∑ k ∈ Ico 2 (m + 1), (m.choose k : K) * a ^ k‖ ≤ ‖a‖ ^ 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (sq_nonneg _) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    calc ‖(m.choose k : K) * a ^ k‖
        = ‖(m.choose k : ℚ_[p])‖ * ‖a ^ k‖ := norm_natCast_mul_eq_norm_padic_mul (p := p) _ _
      _ ≤ 1 * ‖a‖ ^ k := mul_le_mul (by simpa using Padic.norm_int_le_one (m.choose k : ℕ))
          (norm_pow_le a k) (norm_nonneg _) zero_le_one
      _ ≤ ‖a‖ ^ 2 := by
          rw [one_mul]
          exact pow_le_pow_of_le_one (norm_nonneg a) hq.le hk2
  have hlt : ‖∑ k ∈ Ico 2 (m + 1), (m.choose k : K) * a ^ k‖ < ‖(m : K) * a‖ := by
    rw [hmain]
    refine htail.trans_lt ?_
    rw [sq]
    exact mul_lt_of_lt_one_left ha_pos hq
  rw [hq_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le, hmain]

/-- **Prime-power step inside `Padic.expRadius p`**: if `‖q - 1‖ < Padic.expRadius p`, then
`‖q ^ p - 1‖ = (p : ℝ)⁻¹ * ‖q - 1‖`. -/
theorem norm_pow_prime_sub_one_eq {q : K} (hq : ‖q - 1‖ < expRadius p) :
    ‖q ^ p - 1‖ = (p : ℝ)⁻¹ * ‖q - 1‖ := by
  rcases eq_or_ne q 1 with rfl | hq1
  · simp
  set a : K := q - 1
  have ha_pos : 0 < ‖a‖ := norm_sub_pos_iff.mpr hq1
  have ha_lt_one : ‖a‖ < 1 := hq.trans expRadius_lt_one
  have hp2 : 2 ≤ p := hp.out.two_le
  have hq_eq : q ^ p - 1 = (p : K) * a +
      ((∑ k ∈ Ico 2 p, (p.choose k : K) * a ^ k) + a ^ p) := by
    have hbin := binomial_sub_one_eq a hp.out.one_le
    rw [show 1 + a = q by simp [a]] at hbin
    rw [hbin, sum_Ico_succ_top hp2, Nat.choose_self, Nat.cast_one, one_mul]
  have hmain : ‖(p : K) * a‖ = (p : ℝ)⁻¹ * ‖a‖ := by
    rw [norm_natCast_mul_eq_norm_padic_mul (p := p), Padic.norm_p]
  have hmid : ‖∑ k ∈ Ico 2 p, (p.choose k : K) * a ^ k‖ ≤ (p : ℝ)⁻¹ * ‖a‖ ^ 2 := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hkp : k < p := (mem_Ico.mp hk).2
    obtain ⟨t, ht⟩ := hp.out.dvd_choose_self (by omega) hkp
    have hchoose : ‖(p.choose k : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
      rw [ht, Nat.cast_mul, norm_mul, Padic.norm_p]
      exact mul_le_of_le_one_right (by positivity) (by simpa using Padic.norm_int_le_one (t : ℕ))
    calc ‖(p.choose k : K) * a ^ k‖
        = ‖(p.choose k : ℚ_[p])‖ * ‖a ^ k‖ := norm_natCast_mul_eq_norm_padic_mul (p := p) _ _
      _ ≤ (p : ℝ)⁻¹ * ‖a‖ ^ k :=
          mul_le_mul hchoose (norm_pow_le a k) (norm_nonneg _) (by positivity)
      _ ≤ (p : ℝ)⁻¹ * ‖a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg a) ha_lt_one.le hk2)
            (by positivity)
  have hmid_lt : ‖∑ k ∈ Ico 2 p, (p.choose k : K) * a ^ k‖ < (p : ℝ)⁻¹ * ‖a‖ := by
    refine hmid.trans_lt ?_
    have hp_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    rw [sq]
    exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left ha_pos ha_lt_one) hp_pos
  have htop_lt : ‖a ^ p‖ < (p : ℝ)⁻¹ * ‖a‖ := by
    have hpow_lt : ‖a‖ ^ (p - 1) < (p : ℝ)⁻¹ :=
      (lt_expRadius_iff_pow_sub_one_lt_inv (norm_nonneg a)).mp hq
    calc ‖a ^ p‖ ≤ ‖a‖ ^ p := norm_pow_le a p
      _ = ‖a‖ ^ (p - 1) * ‖a‖ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      _ < (p : ℝ)⁻¹ * ‖a‖ := mul_lt_mul_of_pos_right hpow_lt ha_pos
  have htail_lt : ‖(∑ k ∈ Ico 2 p, (p.choose k : K) * a ^ k) + a ^ p‖ < ‖(p : K) * a‖ := by
    rw [hmain]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hmid_lt htop_lt)
  rw [hq_eq, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm htail_lt.ne',
    max_eq_left htail_lt.le, hmain]

/-- The open disc `‖q - 1‖ < Padic.expRadius p` is invariant under raising `q` to the `p`-th
power. -/
theorem norm_pow_prime_sub_one_lt_expRadius {q : K} (hq : ‖q - 1‖ < expRadius p) :
    ‖q ^ p - 1‖ < expRadius p := by
  rw [norm_pow_prime_sub_one_eq hq]
  have hp_inv : (p : ℝ)⁻¹ ≤ 1 := (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).le
  exact (mul_le_of_le_one_left (norm_nonneg _) hp_inv).trans_lt hq

/-- Iterated prime-power step inside `Padic.expRadius p`: for every `k : ℕ`,
`‖q ^ (p ^ k) - 1‖ = (p : ℝ) ^ (-(k : ℤ)) * ‖q - 1‖`. -/
theorem norm_pow_prime_pow_sub_one_eq {q : K} (hq : ‖q - 1‖ < expRadius p) (k : ℕ) :
    ‖q ^ (p ^ k) - 1‖ = (p : ℝ) ^ (-(k : ℤ)) * ‖q - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : ‖q ^ (p ^ k) - 1‖ < expRadius p := by
      rw [ih]
      have hle : (p : ℝ) ^ (-(k : ℤ)) ≤ 1 :=
        zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by simp)
      exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans_lt hq
    rw [pow_succ, pow_mul, norm_pow_prime_sub_one_eq hlt, ih, ← mul_assoc]
    congr 1
    rw [Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by exact_mod_cast hp.out.ne_zero),
      zpow_neg_one, mul_comm]

end PrimePowerStep

/-! ### 3. Full ultrametric Lifting-the-Exponent theorem -/

section UltrametricLTE

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*}
  [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

/-- **Ultrametric Lifting-the-Exponent theorem**: if `‖q - 1‖ < Padic.expRadius p`, then for every
`n : ℕ`, `‖q ^ n - 1‖ = ‖q - 1‖ * ‖(n : K)‖`. -/
theorem norm_pow_sub_one_eq_mul {q : K} (hq : ‖q - 1‖ < expRadius p) (n : ℕ) :
    ‖q ^ n - 1‖ = ‖q - 1‖ * ‖(n : K)‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  set v : ℕ := padicValNat p n
  set m : ℕ := n / p ^ v
  have hv : v = multiplicity p n := Nat.padicValNat_def
  have hdvd : p ^ v ∣ n := by
    rw [hv]
    exact pow_multiplicity_dvd p n
  have hn_eq : n = p ^ v * m := (Nat.mul_div_cancel' hdvd).symm
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ hn (by simp [hn_eq, hm0])
  have hm_cop : m.Coprime p := by
    refine (hp.out.coprime_iff_not_dvd.mpr fun hpm ↦ ?_).symm
    have hsucc : p ^ (multiplicity p n + 1) ∣ n := by
      rw [← hv, pow_succ, hn_eq]
      exact mul_dvd_mul_left (p ^ v) hpm
    exact pow_succ_multiplicity_not_dvd (p := p) hn hsucc
  have hqv : ‖q ^ (p ^ v) - 1‖ = (p : ℝ) ^ (-(v : ℤ)) * ‖q - 1‖ :=
    norm_pow_prime_pow_sub_one_eq hq v
  have hqv_lt : ‖q ^ (p ^ v) - 1‖ < 1 := by
    rw [hqv]
    have hv_le : (p : ℝ) ^ (-(v : ℤ)) ≤ 1 :=
      zpow_le_one_of_nonpos₀ (by exact_mod_cast hp.out.one_lt.le) (by simp)
    exact ((mul_le_of_le_one_left (norm_nonneg _) hv_le).trans_lt hq).trans expRadius_lt_one
  nth_rw 1 [hn_eq]
  rw [pow_mul, norm_pow_sub_one_eq_of_coprime hqv_lt hm_pos hm_cop, hqv, mul_comm,
    TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_zpow hn]

/-- **Logarithmic form of ultrametric LTE**: if `‖q - 1‖ < Padic.expRadius p`, `q ≠ 1`, and
`1 ≤ n`, then `-Real.logb p ‖q ^ n - 1‖ = -Real.logb p ‖q - 1‖ + (padicValNat p n : ℝ)`. -/
theorem neg_logb_norm_pow_sub_one_eq {q : K} (hq : ‖q - 1‖ < expRadius p) (hq1 : q ≠ 1)
    {n : ℕ} (hn : 1 ≤ n) :
    -Real.logb p ‖q ^ n - 1‖ = -Real.logb p ‖q - 1‖ + (padicValNat p n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hq_ne : ‖q - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hq1)
  have hn_norm : ‖(n : K)‖ = (p : ℝ) ^ (-(padicValNat p n : ℤ)) := by
    rw [TauCeti.norm_natCast_eq_norm_padic (p := p), Padic.norm_natCast_eq_zpow hn0]
  have hn_ne : ‖(n : K)‖ ≠ 0 := by
    rw [hn_norm]
    exact (zpow_pos (by exact_mod_cast hp.out.pos) _).ne'
  rw [norm_pow_sub_one_eq_mul hq n, Real.logb_mul hq_ne hn_ne, hn_norm, ← Real.rpow_intCast,
    Int.cast_neg, Int.cast_natCast,
    Real.logb_rpow (by exact_mod_cast hp.out.pos) (by exact_mod_cast hp.out.ne_one)]
  ring

end UltrametricLTE

section FieldForm

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*}
  [NormedField K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]

/-- **Two-variable ultrametric LTE**: in an ultrametric normed field extension `K / ℚ_[p]`,
if `y ≠ 0` and `‖x - y‖ < Padic.expRadius p * ‖y‖`, then for every `n : ℕ`,
`‖x ^ n - y ^ n‖ = ‖y‖ ^ (n - 1) * ‖x - y‖ * ‖(n : K)‖`. -/
theorem norm_pow_sub_pow_eq_mul {x y : K} (hy : y ≠ 0) (hxy : ‖x - y‖ < expRadius p * ‖y‖)
    (n : ℕ) : ‖x ^ n - y ^ n‖ = ‖y‖ ^ (n - 1) * ‖x - y‖ * ‖(n : K)‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hdiv : ‖x / y - 1‖ < expRadius p := by
    rw [div_sub_one hy, norm_div]
    exact (div_lt_iff₀ hy_pos).mpr hxy
  have hmul : x ^ n - y ^ n = y ^ n * ((x / y) ^ n - 1) := by
    rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hy)]
  rw [hmul, norm_mul, norm_pow, norm_pow_sub_one_eq_mul hdiv n, div_sub_one hy, norm_div]
  calc ‖y‖ ^ n * (‖x - y‖ / ‖y‖ * ‖(n : K)‖)
      = (‖y‖ ^ (n - 1) * ‖y‖) * (‖x - y‖ / ‖y‖) * ‖(n : K)‖ := by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn), mul_assoc]
    _ = ‖y‖ ^ (n - 1) * ‖x - y‖ * ‖(n : K)‖ := by
          rw [mul_assoc (‖y‖ ^ (n - 1)), mul_div_cancel₀ _ hy_pos.ne']

/-- **Odd-exponent sum LTE**: in an ultrametric normed field extension `K / ℚ_[p]`,
if `y ≠ 0`, `‖x + y‖ < Padic.expRadius p * ‖y‖`, and `Odd n`, then
`‖x ^ n + y ^ n‖ = ‖y‖ ^ (n - 1) * ‖x + y‖ * ‖(n : K)‖`. -/
theorem norm_pow_add_pow_eq_mul {x y : K} (hy : y ≠ 0) (hxy : ‖x + y‖ < expRadius p * ‖y‖)
    {n : ℕ} (hn : Odd n) : ‖x ^ n + y ^ n‖ = ‖y‖ ^ (n - 1) * ‖x + y‖ * ‖(n : K)‖ := by
  have hy' : -y ≠ 0 := neg_ne_zero.mpr hy
  have hxy' : ‖x - -y‖ < expRadius p * ‖-y‖ := by simpa only [sub_neg_eq_add, norm_neg] using hxy
  simpa only [hn.neg_pow, sub_neg_eq_add, norm_neg] using norm_pow_sub_pow_eq_mul hy' hxy' n

end FieldForm

/-! ### 4. Integer specializations and sharpness witnesses -/

section IntegerSpecializations

private lemma norm_intCast_sub_one_le_of_dvd {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    {a : ℕ} {q : ℤ} (hq : (p : ℤ) ^ a ∣ q - 1) :
    ‖(q : K) - 1‖ ≤ (p : ℝ) ^ (-(a : ℤ)) := by
  obtain ⟨t, ht⟩ := hq
  have hcast : (q : K) - 1 = ((p : ℚ_[p]) ^ a) • (t : K) := by
    rw [← Int.cast_one, ← Int.cast_sub, ht]
    push_cast
    rw [Algebra.smul_def, map_pow, map_natCast]
  rw [hcast, norm_smul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  have ht1 : ‖(t : K)‖ ≤ 1 := by
    simpa only [norm_one] using IsUltrametricDist.norm_intCast_le_norm_one (R := K) t
  exact mul_le_of_le_one_right (by positivity) ht1

/-- For an odd prime `p ≠ 2`, `(p : ℤ) ∣ q - 1` implies `‖(q : K) - 1‖ < Padic.expRadius p` in
every ultrametric normed `ℚ_[p]`-algebra `K` with `‖1‖ = 1`. -/
theorem norm_intCast_sub_one_lt_expRadius_of_ne_two {p : ℕ} [hp : Fact p.Prime] {K : Type*}
    [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    (hp2 : p ≠ 2) {q : ℤ} (hq : (p : ℤ) ∣ q - 1) :
    ‖(q : K) - 1‖ < expRadius p :=
  ((norm_intCast_sub_one_le_of_dvd (p := p) (K := K) (a := 1)
    (by simpa using hq)).trans_eq (by simp)).trans_lt (inv_lt_expRadius hp2)

/-- For `p = 2`, `(4 : ℤ) ∣ q - 1` implies `‖(q : K) - 1‖ < Padic.expRadius 2` in every
ultrametric normed `ℚ_[2]`-algebra `K` with `‖1‖ = 1`. -/
theorem norm_intCast_sub_one_lt_expRadius_two {K : Type*}
    [NormedRing K] [NormOneClass K] [IsUltrametricDist K] [NormedAlgebra ℚ_[2] K]
    {q : ℤ} (hq : (4 : ℤ) ∣ q - 1) :
    ‖(q : K) - 1‖ < expRadius 2 := by
  have hle : ‖(q : K) - 1‖ ≤ (4 : ℝ)⁻¹ := by
    have hq' : (2 : ℤ) ^ 2 ∣ q - 1 := by simpa only [show (2 : ℤ) ^ 2 = 4 by norm_num] using hq
    simpa only [Nat.cast_ofNat, zpow_neg, zpow_ofNat] using
      (norm_intCast_sub_one_le_of_dvd (p := 2) (K := K) (a := 2) hq').trans_eq (by norm_num)
  exact hle.trans_lt (by rw [expRadius_two]; norm_num)

private lemma norm_intCast_eq_zpow {p : ℕ} [hp : Fact p.Prime] {z : ℤ} (hz : z ≠ 0) :
    ‖(z : ℚ_[p])‖ = (p : ℝ) ^ (-(padicValInt p z : ℤ)) := by
  rw [Padic.norm_eq_zpow_neg_valuation (Int.cast_ne_zero.mpr hz), Padic.valuation_intCast]

private lemma padicValInt_pow_sub_one_eq_of_norm_lt {p : ℕ} [hp : Fact p.Prime] {q : ℤ}
    (hq1 : q ≠ 1) (hlt : ‖(q : ℚ_[p]) - 1‖ < expRadius p) {n : ℕ} (hn : 1 ≤ n) :
    padicValInt p (q ^ n - 1) = padicValInt p (q - 1) + padicValNat p n := by
  have hn0 : n ≠ 0 := by omega
  have hqsub : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hmul : ‖((q ^ n - 1 : ℤ) : ℚ_[p])‖ = ‖((q - 1 : ℤ) : ℚ_[p])‖ * ‖(n : ℚ_[p])‖ := by
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_one] using norm_pow_sub_one_eq_mul hlt n
  have hpos : 0 < ‖((q ^ n - 1 : ℤ) : ℚ_[p])‖ := by
    rw [hmul]
    exact mul_pos (norm_pos_iff.mpr (Int.cast_ne_zero.mpr hqsub))
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hn0))
  have hpow_ne : q ^ n - 1 ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  rw [norm_intCast_eq_zpow hpow_ne, norm_intCast_eq_zpow hqsub,
    Padic.norm_natCast_eq_zpow hn0, ← zpow_add₀ (by exact_mod_cast hp.out.ne_zero),
    ← neg_add, ← Nat.cast_add] at hmul
  exact Int.natCast_inj.mp (neg_injective ((zpow_right_strictMono₀
    (Nat.one_lt_cast.mpr hp.out.one_lt)).injective hmul))

/-- **Integer LTE for odd primes**: if `p ≠ 2`, `q ≠ 1`, `(p : ℤ) ∣ q - 1`, and `1 ≤ n`, then
`padicValInt p (q ^ n - 1) = padicValInt p (q - 1) + padicValNat p n`. -/
theorem padicValInt_pow_sub_one_eq_of_ne_two {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) {q : ℤ}
    (hq1 : q ≠ 1) (hq : (p : ℤ) ∣ q - 1) {n : ℕ} (hn : 1 ≤ n) :
    padicValInt p (q ^ n - 1) = padicValInt p (q - 1) + padicValNat p n :=
  padicValInt_pow_sub_one_eq_of_norm_lt hq1 (norm_intCast_sub_one_lt_expRadius_of_ne_two hp2 hq) hn

/-- **Integer LTE for `p = 2`**: if `q ≠ 1`, `(4 : ℤ) ∣ q - 1`, and `1 ≤ n`, then
`padicValInt 2 (q ^ n - 1) = padicValInt 2 (q - 1) + padicValNat 2 n`. -/
theorem padicValInt_pow_sub_one_eq_two {q : ℤ} (hq1 : q ≠ 1) (hq : (4 : ℤ) ∣ q - 1)
    {n : ℕ} (hn : 1 ≤ n) :
    padicValInt 2 (q ^ n - 1) = padicValInt 2 (q - 1) + padicValNat 2 n :=
  padicValInt_pow_sub_one_eq_of_norm_lt hq1 (norm_intCast_sub_one_lt_expRadius_two hq) hn

end IntegerSpecializations

/-! ### 5. Positive witnesses and sharpness counterexamples -/

section Witnesses

/-- Positive witness in `PadicAlgCl 3`: `4 - 1` lies strictly inside `Padic.expRadius 3`. -/
theorem norm_four_sub_one_lt_expRadius_three :
    ‖(4 : PadicAlgCl 3) - 1‖ < expRadius 3 := by
  simpa using norm_intCast_sub_one_lt_expRadius_of_ne_two (p := 3) (K := PadicAlgCl 3)
    (by decide) (q := 4) (by norm_num)

/-- Positive witness in `PadicAlgCl 3` at `q = 4, n = 6`:
`‖(4 : PadicAlgCl 3) ^ 6 - 1‖ = ‖(4 : PadicAlgCl 3) - 1‖ * ‖(6 : PadicAlgCl 3)‖ = 9⁻¹`. -/
theorem norm_four_pow_six_sub_one_padicAlgCl_three :
    ‖(4 : PadicAlgCl 3) ^ 6 - 1‖ = ‖(4 : PadicAlgCl 3) - 1‖ * ‖(6 : PadicAlgCl 3)‖ ∧
      ‖(4 : PadicAlgCl 3) ^ 6 - 1‖ = (9 : ℝ)⁻¹ := by
  have hmul := norm_pow_sub_one_eq_mul norm_four_sub_one_lt_expRadius_three 6
  refine ⟨hmul, ?_⟩
  rw [hmul, show (4 : PadicAlgCl 3) - 1 = ((3 : ℕ) : PadicAlgCl 3) by norm_num,
    TauCeti.norm_natCast_eq_norm_padic (p := 3) 3,
    TauCeti.norm_natCast_eq_norm_padic (p := 3) 6,
    Padic.norm_natCast_eq_zpow (by decide), Padic.norm_natCast_eq_zpow (by decide)]
  have hv3 : padicValNat 3 3 = 1 := by rw [Nat.padicValNat_def]; exact Nat.Prime.multiplicity_self
  have hv6 : padicValNat 3 6 = 1 := by
    rw [show (6 : ℕ) = 3 * 2 by norm_num, Nat.padicValNat_def,
      Nat.multiplicity_mul (by decide) (by decide), Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [hv3, hv6]
  norm_num

/-- Positive witness in `ℂ_[3]` at `q = 4, n = 6`:
`‖(4 : ℂ_[3]) ^ 6 - 1‖ = ‖(4 : ℂ_[3]) - 1‖ * ‖(6 : ℂ_[3])‖`. -/
theorem norm_four_pow_six_sub_one_padicComplex_three :
    ‖(4 : ℂ_[3]) ^ 6 - 1‖ = ‖(4 : ℂ_[3]) - 1‖ * ‖(6 : ℂ_[3])‖ := by
  have hlt : ‖(4 : ℂ_[3]) - 1‖ < expRadius 3 := by
    simpa using norm_intCast_sub_one_lt_expRadius_of_ne_two (p := 3) (K := ℂ_[3])
      (by decide) (q := 4) (by norm_num)
  exact norm_pow_sub_one_eq_mul hlt 6

/-- Logarithmic witness in `PadicAlgCl 3` at `q = 4, n = 6`:
`-Real.logb 3 ‖(4 : PadicAlgCl 3) ^ 6 - 1‖ = -Real.logb 3 ‖(4 : PadicAlgCl 3) - 1‖ + v₃(6)`. -/
theorem neg_logb_norm_four_pow_six_sub_one_padicAlgCl_three :
    -Real.logb 3 ‖(4 : PadicAlgCl 3) ^ 6 - 1‖ =
      -Real.logb 3 ‖(4 : PadicAlgCl 3) - 1‖ + (padicValNat 3 6 : ℝ) :=
  neg_logb_norm_pow_sub_one_eq norm_four_sub_one_lt_expRadius_three (by norm_num) (by decide)

/-- Positive integer witness at `p = 2, q = 5, n = 2`: `4 ∣ 5 - 1`, so
`padicValInt 2 (5 ^ 2 - 1) = padicValInt 2 (5 - 1) + padicValNat 2 2`. -/
theorem padicValInt_five_sq_sub_one_two :
    padicValInt 2 ((5 : ℤ) ^ 2 - 1) = padicValInt 2 (5 - 1) + padicValNat 2 2 :=
  padicValInt_pow_sub_one_eq_two (by decide) (by norm_num) (by decide)

/-- Sharpness witness in `PadicAlgCl 2`: `q = 3` sits on the boundary `‖3 - 1‖ = expRadius 2`,
so `¬ (‖(3 : PadicAlgCl 2) - 1‖ < Padic.expRadius 2)`. -/
theorem not_norm_three_sub_one_lt_expRadius_two :
    ¬ (‖(3 : PadicAlgCl 2) - 1‖ < expRadius 2) := by
  have hnorm : ‖(3 : PadicAlgCl 2) - 1‖ = (2 : ℝ)⁻¹ := by
    rw [show (3 : PadicAlgCl 2) - 1 = ((2 : ℕ) : PadicAlgCl 2) by norm_num,
      TauCeti.norm_natCast_eq_norm_padic (p := 2) 2, Padic.norm_p]
    norm_num
  rw [hnorm, expRadius_two]
  exact lt_irrefl _

/-- Negative integer sharpness counterexample at `p = 2, q = 3, n = 2`: `4 ∤ 3 - 1`, and
`padicValInt 2 (3 ^ 2 - 1) = 3 ≠ 1 + 1 = padicValInt 2 (3 - 1) + padicValNat 2 2`. -/
theorem padicValInt_three_sq_sub_one_ne_two :
    padicValInt 2 ((3 : ℤ) ^ 2 - 1) ≠ padicValInt 2 (3 - 1) + padicValNat 2 2 := by
  have h8 : padicValInt 2 ((3 : ℤ) ^ 2 - 1) = 3 := by
    rw [show (3 : ℤ) ^ 2 - 1 = ((2 ^ 3 : ℕ) : ℤ) by norm_num, padicValInt.of_nat,
      Nat.multiplicity_prime_pow]
  have h2 : padicValInt 2 (3 - 1) = 1 := by
    rw [show (3 : ℤ) - 1 = ((2 : ℕ) : ℤ) by norm_num, padicValInt.of_nat,
      Nat.Prime.multiplicity_self]
  have hn : padicValNat 2 2 = 1 := by
    rw [Nat.padicValNat_def]
    exact Nat.Prime.multiplicity_self
  omega

end Witnesses

end PaperLib.Padic
