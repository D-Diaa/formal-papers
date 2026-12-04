module

public import PaperLib.NumberTheory.LehmerSequence.Cyclotomic

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient

/-!
# Archimedean Möbius Decomposition and Divisor–Totient Comparison

This module establishes the sub-polynomial comparison between divisor counts weighted by logarithms
and Euler's totient function, together with the unconditional archimedean Möbius decomposition and
open-disk error bounds for the complex cyclotomic Lehmer numbers $\phi_r(\zeta, \eta)$ associated
to a Lehmer pair $(\zeta, \eta, c_1, c_2)$:

1. **Divisor–totient logarithmic comparison**: there exists an absolute constant $A > 0$ such that
   $\tau(r) \log(r + 1) \le A\, \varphi(r)$ for every integer $r \ge 1$.
2. **Archimedean Möbius decomposition**: for every Lehmer pair $(\zeta, \eta, c_1, c_2)$ and every
   $r \ge 1$,
   $\log \|\phi_r(\zeta, \eta)\| = \varphi(r) \log \|\zeta\| +
     \sum_{d \mid r} \mu(r / d) \log \bigl\|1 - (\eta / \zeta)^d\bigr\|,$
   whence $\bigl|\log \|\phi_r(\zeta, \eta)\| - \varphi(r) \log \|\zeta\|\bigr| \le
   \sum_{d \mid r} \bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$.
3. **Open-disk logarithmic bounds**: when $\|\eta\| < \|\zeta\|$, each factor satisfies
   $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le \max(|\log(1 - \|\eta / \zeta\|)|, \log 2)$ for
   all $d \ge 1$, yielding a uniform $O(\log(d + 1))$ upper bound.

## Main declarations

* `Nat.exists_card_divisors_mul_log_add_one_le_mul_totient`: existence of an absolute constant
  $A > 0$ such that $\tau(r) \log(r + 1) \le A\, \varphi(r)$ for every $r \ge 1$.
* `IsLehmerPair.log_norm_lehmerCyclotomicComplex_eq`: exact archimedean Möbius formula for
  $\log \|\phi_r(\zeta, \eta)\|$ ($r \ge 1$).
* `IsLehmerPair.abs_log_norm_lehmerCyclotomicComplex_sub_le`: unconditional divisor-sum error bound
  for $\bigl|\log \|\phi_r(\zeta, \eta)\| - \varphi(r) \log \|\zeta\|\bigr|$ ($r \ge 1$).
* `IsLehmerPair.abs_log_norm_one_sub_div_pow_le_of_norm_lt`: uniform open-disk bound on
  $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$ when $\|\eta\| < \|\zeta\|$ ($d \ge 1$).
* `IsLehmerPair.exists_abs_log_norm_one_sub_div_pow_le_of_norm_lt`: existence of $C_0 > 0$ bounding
  $\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$ by $C_0 \log(d + 1)$ for all $d \ge 1$ when
  $\|\eta\| < \|\zeta\|$.
-/

@[expose] public section

section DivisorLogTotientComparison

namespace Nat

private lemma rpow_three_quarters_le_divisorRpowBoundConst_mul_totient {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) ^ (3 / 4 : ℝ) ≤ divisorRpowBoundConst (1 / 4) * (r.totient : ℝ) := by
  have hr_ne : r ≠ 0 := by omega
  have hr_pos : (0 : ℝ) < r := by positivity
  have htot_pos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hprod_le : (r : ℝ) / (r.totient : ℝ) ≤ (2 : ℝ) ^ r.primeFactors.card := by
    rw [div_totient_eq_prod_primeFactors hr_ne]
    calc
      ∏ p ∈ r.primeFactors, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ _ ∈ r.primeFactors, (2 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun p hp ↦ ?_) (fun p hp ↦ ?_)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact div_nonneg (by linarith) (by linarith)
          · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
            exact (div_le_iff₀ (by linarith)).mpr (by linarith)
      _ = (2 : ℝ) ^ r.primeFactors.card := by simp
  have hpow_le_card : (2 : ℝ) ^ r.primeFactors.card ≤ (r.divisors.card : ℝ) := by
    exact_mod_cast two_pow_card_primeFactors_le_card_divisors hr_ne
  have hcard_le : (r.divisors.card : ℝ) ≤ divisorRpowBoundConst (1 / 4) * (r : ℝ) ^ (1 / 4 : ℝ) :=
    card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num) r
  have hdiv_le : (r : ℝ) / (r.totient : ℝ) ≤
      divisorRpowBoundConst (1 / 4) * (r : ℝ) ^ (1 / 4 : ℝ) :=
    (hprod_le.trans hpow_le_card).trans hcard_le
  have hr_mul : (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) = (r : ℝ) := by
    rw [← Real.rpow_add hr_pos]
    norm_num
  have hmul_le : (r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (3 / 4 : ℝ) ≤
      (r : ℝ) ^ (1 / 4 : ℝ) * (divisorRpowBoundConst (1 / 4) * (r.totient : ℝ)) := by
    linarith [(div_le_iff₀ htot_pos).mp hdiv_le, hr_mul]
  exact le_of_mul_le_mul_left hmul_le (Real.rpow_pos_of_pos hr_pos _)

private lemma log_add_one_le_eight_mul_rpow_quarter {r : ℕ} (hr : 1 ≤ r) :
    Real.log ((r : ℝ) + 1) ≤ 8 * (r : ℝ) ^ (1 / 4 : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
  have hlog_2r : Real.log (2 * (r : ℝ)) = 4 * Real.log ((2 * (r : ℝ)) ^ (1 / 4 : ℝ)) := by
    rw [Real.log_rpow h2r_pos]
    ring
  have hu_le : (2 * (r : ℝ)) ^ (1 / 4 : ℝ) ≤ 2 * (r : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hr_pos.le]
    have h2_rpow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)
    exact mul_le_mul_of_nonneg_right h2_rpow (by positivity)
  calc
    Real.log ((r : ℝ) + 1) ≤ Real.log (2 * (r : ℝ)) :=
        Real.log_le_log (by positivity) (by linarith)
    _ = 4 * Real.log ((2 * (r : ℝ)) ^ (1 / 4 : ℝ)) := hlog_2r
    _ ≤ 4 * ((2 * (r : ℝ)) ^ (1 / 4 : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h2r_pos _)) (by norm_num)
    _ ≤ 8 * (r : ℝ) ^ (1 / 4 : ℝ) := by linarith

/-- Sub-polynomial comparison between divisor count weighted by $\log(r + 1)$ and Euler's totient:
there exists an absolute constant $A > 0$ such that for every integer $r \ge 1$,
$\tau(r) \log(r + 1) \le A\, \varphi(r)$. -/
theorem exists_card_divisors_mul_log_add_one_le_mul_totient :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℕ, 1 ≤ r →
      (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1) ≤ A * (r.totient : ℝ) := by
  let C : ℝ := divisorRpowBoundConst (1 / 4)
  have hC_pos : 0 < C := divisorRpowBoundConst_pos (by norm_num)
  refine ⟨8 * C ^ 2, by positivity, fun r hr ↦ ?_⟩
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hcard_le : (r.divisors.card : ℝ) ≤ C * (r : ℝ) ^ (1 / 4 : ℝ) :=
    card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num) r
  have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith)
  calc
    (r.divisors.card : ℝ) * Real.log ((r : ℝ) + 1)
      ≤ (C * (r : ℝ) ^ (1 / 4 : ℝ)) * (8 * (r : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul hcard_le (log_add_one_le_eight_mul_rpow_quarter hr) hlog_nn (by positivity)
    _ = 8 * C * ((r : ℝ) ^ (1 / 4 : ℝ) * (r : ℝ) ^ (1 / 4 : ℝ)) := by ring
    _ = 8 * C * (r : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hr_pos]
        norm_num
    _ ≤ 8 * C * (r : ℝ) ^ (3 / 4 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)) (by positivity)
    _ ≤ 8 * C * (C * (r.totient : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (rpow_three_quarters_le_divisorRpowBoundConst_mul_totient hr) (by positivity)
    _ = 8 * C ^ 2 * (r.totient : ℝ) := by ring

-- Non-vacuity witness: instantiating `exists_card_divisors_mul_log_add_one_le_mul_totient` at
-- `r = 6` yields `∃ A > 0, (6.divisors.card : ℝ) * log 7 ≤ A * 6.totient`.
example :
    ∃ A : ℝ, 0 < A ∧ ((6 : ℕ).divisors.card : ℝ) * Real.log ((6 : ℝ) + 1) ≤
      A * ((6 : ℕ).totient : ℝ) := by
  obtain ⟨A, hA_pos, hA⟩ := exists_card_divisors_mul_log_add_one_le_mul_totient
  exact ⟨A, hA_pos, hA 6 (by decide)⟩

end Nat

end DivisorLogTotientComparison

section LehmerCyclotomicArchimedean

open Finset
open scoped ArithmeticFunction.Moebius

private lemma sum_divisors_moebius_mul_self (r : ℕ) :
    ∑ d ∈ r.divisors, (μ (r / d) : ℝ) * (d : ℝ) = (r.totient : ℝ) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · have htot : ∀ n : ℕ, 0 < n → ∑ d ∈ n.divisors, (d.totient : ℝ) = (n : ℝ) := fun n _ ↦ by
      exact_mod_cast Nat.sum_totient n
    simpa only [Nat.sum_divisorsAntidiagonal' (fun x y ↦ (μ x : ℝ) * (y : ℝ))] using
      ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp htot r hr

namespace IsLehmerPair

variable {ζ η : ℂ} {c₁ c₂ : ℤ}

variable (c₁ c₂) in
/-- Exact archimedean Möbius decomposition of $\log \|\phi_r(\zeta, \eta)\|$ for any Lehmer pair
$(\zeta, \eta, c_1, c_2)$ and every integer $r \ge 1$:
$\log \|\phi_r(\zeta, \eta)\| = \varphi(r) \log \|\zeta\| +
\sum_{d \mid r} \mu(r / d) \log \|1 - (\eta / \zeta)^d\|$. -/
theorem log_norm_lehmerCyclotomicComplex_eq [hP : IsLehmerPair ζ η c₁ c₂]
    {r : ℕ} (hr : 1 ≤ r) :
    Real.log ‖lehmerCyclotomicComplex ζ η r‖ =
      (r.totient : ℝ) * Real.log ‖ζ‖ +
        ∑ d ∈ r.divisors, (μ (r / d) : ℝ) * Real.log ‖1 - (η / ζ) ^ d‖ := by
  rw [lehmerCyclotomicComplex_eq_prod_sub_pow_moebius c₁ c₂ hr]
  have hterm_ne : ∀ d ∈ r.divisors, ζ ^ d - η ^ d ≠ 0 := by
    intro d hd h0
    have hd_pos := Nat.pos_of_mem_divisors hd
    have hpow := sub_eq_zero.mp h0
    have hdiv : (ζ / η) ^ d = 1 := by
      rw [div_pow, hpow, div_self (pow_ne_zero d (eta_ne_zero ζ η c₁ c₂))]
    exact hP.div_pow_ne_one hd_pos hdiv
  rw [norm_prod, Real.log_prod fun d hd ↦ norm_ne_zero_iff.mpr (zpow_ne_zero _ (hterm_ne d hd))]
  simp only [norm_zpow, Real.log_zpow]
  have hζ_ne : ζ ≠ 0 := zeta_ne_zero ζ η c₁ c₂
  have hsplit : ∀ d ∈ r.divisors,
      Real.log ‖ζ ^ d - η ^ d‖ =
        (d : ℝ) * Real.log ‖ζ‖ + Real.log ‖1 - (η / ζ) ^ d‖ := by
    intro d hd
    have hfac : ζ ^ d - η ^ d = ζ ^ d * (1 - (η / ζ) ^ d) := by
      rw [div_pow, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero d hζ_ne)]
    have h1_ne : 1 - (η / ζ) ^ d ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hfac
      exact hterm_ne d hd hfac
    rw [hfac, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr (pow_ne_zero d hζ_ne)) (norm_ne_zero_iff.mpr h1_ne),
      norm_pow, Real.log_pow]
  have hsum_eq : ∑ d ∈ r.divisors, (μ (r / d) : ℝ) * Real.log ‖ζ ^ d - η ^ d‖ =
      (∑ d ∈ r.divisors, (μ (r / d) : ℝ) * (d : ℝ)) * Real.log ‖ζ‖ +
        ∑ d ∈ r.divisors, (μ (r / d) : ℝ) * Real.log ‖1 - (η / ζ) ^ d‖ := by
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun d hd ↦ ?_
    rw [hsplit d hd]
    ring
  rw [hsum_eq, sum_divisors_moebius_mul_self]

variable (c₁ c₂) in
/-- Unconditional archimedean Möbius error bound for $\log \|\phi_r(\zeta, \eta)\|$ of any Lehmer
pair $(\zeta, \eta, c_1, c_2)$ and every integer $r \ge 1$:
$\bigl|\log \|\phi_r(\zeta, \eta)\| - \varphi(r) \log \|\zeta\|\bigr| \le
\sum_{d \mid r} \bigl|\log \|1 - (\eta / \zeta)^d\|\bigr|$. -/
theorem abs_log_norm_lehmerCyclotomicComplex_sub_le [IsLehmerPair ζ η c₁ c₂]
    {r : ℕ} (hr : 1 ≤ r) :
    |Real.log ‖lehmerCyclotomicComplex ζ η r‖ - (r.totient : ℝ) * Real.log ‖ζ‖| ≤
      ∑ d ∈ r.divisors, |Real.log ‖1 - (η / ζ) ^ d‖| := by
  rw [log_norm_lehmerCyclotomicComplex_eq c₁ c₂ hr, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ ↦ ?_)
  rw [abs_mul]
  have hmu : |(μ (r / d) : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
  nlinarith [abs_nonneg (Real.log ‖1 - (η / ζ) ^ d‖)]

variable (c₁ c₂) in
/-- Elementary open-disk logarithmic bound for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with
$\|\eta\| < \|\zeta\|$: for every integer $d \ge 1$,
$\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le
\max\bigl(|\log(1 - \|\eta / \zeta\|)|, \log 2\bigr)$. -/
theorem abs_log_norm_one_sub_div_pow_le_of_norm_lt [IsLehmerPair ζ η c₁ c₂]
    (hlt : ‖η‖ < ‖ζ‖) {d : ℕ} (hd : 1 ≤ d) :
    |Real.log ‖1 - (η / ζ) ^ d‖| ≤ max |Real.log (1 - ‖η / ζ‖)| (Real.log 2) := by
  set z : ℂ := η / ζ
  have hζ_pos : 0 < ‖ζ‖ := zero_lt_one.trans (one_lt_norm_zeta η c₁ c₂)
  have hz_lt1 : ‖z‖ < 1 := by
    dsimp [z]
    rwa [norm_div, div_lt_one hζ_pos]
  have hpow_le : ‖z‖ ^ d ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg z) hz_lt1.le (by omega)
  have hlb : 1 - ‖z‖ ≤ ‖1 - z ^ d‖ := by
    have htri : (1 : ℝ) - ‖z ^ d‖ ≤ ‖(1 : ℂ) - z ^ d‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (z ^ d)
    rw [norm_pow] at htri
    linarith
  have hub : ‖1 - z ^ d‖ ≤ 2 := by
    have htri : ‖(1 : ℂ) - z ^ d‖ ≤ 1 + ‖z ^ d‖ := by
      simpa using norm_sub_le (1 : ℂ) (z ^ d)
    rw [norm_pow] at htri
    linarith
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt1
  have hnorm_pos : 0 < ‖1 - z ^ d‖ := h1z_pos.trans_le hlb
  refine abs_le.mpr ⟨?_, ?_⟩
  · calc
      -max |Real.log (1 - ‖z‖)| (Real.log 2) ≤ -|Real.log (1 - ‖z‖)| :=
          neg_le_neg (le_max_left _ _)
      _ ≤ Real.log (1 - ‖z‖) := neg_abs_le _
      _ ≤ Real.log ‖1 - z ^ d‖ := Real.log_le_log h1z_pos hlb
  · exact (Real.log_le_log hnorm_pos hub).trans (le_max_right _ _)

variable (c₁ c₂) in
/-- Uniform $\log(d + 1)$-scaled bound for any Lehmer pair $(\zeta, \eta, c_1, c_2)$ with
$\|\eta\| < \|\zeta\|$: there exists $C_0 > 0$ such that
$\bigl|\log \|1 - (\eta / \zeta)^d\|\bigr| \le C_0 \log(d + 1)$ for every integer $d \ge 1$. -/
theorem exists_abs_log_norm_one_sub_div_pow_le_of_norm_lt [IsLehmerPair ζ η c₁ c₂]
    (hlt : ‖η‖ < ‖ζ‖) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (η / ζ) ^ d‖| ≤ C₀ * Real.log ((d : ℝ) + 1) := by
  let K : ℝ := max |Real.log (1 - ‖η / ζ‖)| (Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK_pos : 0 < K := hlog2.trans_le (le_max_right _ _)
  refine ⟨K / Real.log 2, div_pos hK_pos hlog2, fun d hd ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast Nat.succ_le_succ hd)
  calc
    |Real.log ‖1 - (η / ζ) ^ d‖| ≤ K :=
        abs_log_norm_one_sub_div_pow_le_of_norm_lt c₁ c₂ hlt hd
    _ = (K / Real.log 2) * Real.log 2 := (div_mul_cancel₀ K hlog2.ne').symm
    _ ≤ (K / Real.log 2) * Real.log ((d : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hlog_ge (div_pos hK_pos hlog2).le

-- Non-vacuity witness: the Fibonacci Lehmer pair `((1 + √5) / 2, (1 - √5) / 2, 1, -1)` satisfies
-- `‖fibLehmerEta‖ < ‖fibLehmerZeta‖` and realizes both the archimedean decomposition and the
-- open-disk logarithmic bound.
example :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ d : ℕ, 1 ≤ d →
      |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| ≤ C₀ * Real.log ((d : ℝ) + 1) := by
  have h1 : 1 < ‖fibLehmerZeta‖ := one_lt_norm_zeta fibLehmerEta 1 (-1)
  have hmul : ‖fibLehmerZeta‖ * ‖fibLehmerEta‖ = 1 := by
    simpa [norm_mul] using
      congrArg norm (IsLehmerPair.mul_eq (ζ := fibLehmerZeta) (η := fibLehmerEta)
        (c₁ := 1) (c₂ := -1))
  have hlt : ‖fibLehmerEta‖ < ‖fibLehmerZeta‖ := by
    nlinarith [norm_nonneg fibLehmerEta]
  exact exists_abs_log_norm_one_sub_div_pow_le_of_norm_lt 1 (-1) hlt

example {r : ℕ} (hr : 1 ≤ r) :
    |Real.log ‖lehmerCyclotomicComplex fibLehmerZeta fibLehmerEta r‖ -
        (r.totient : ℝ) * Real.log ‖fibLehmerZeta‖| ≤
      ∑ d ∈ r.divisors, |Real.log ‖1 - (fibLehmerEta / fibLehmerZeta) ^ d‖| :=
  abs_log_norm_lehmerCyclotomicComplex_sub_le 1 (-1) hr

end IsLehmerPair

end LehmerCyclotomicArchimedean
