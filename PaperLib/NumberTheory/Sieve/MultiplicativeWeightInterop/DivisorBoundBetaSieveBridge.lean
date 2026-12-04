module

public import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
public import PaperLib.NumberTheory.Sieve.Basic
public import PaperLib.NumberTheory.Sieve.BetaSieve
public import PaperLib.NumberTheory.Sieve.BetaSieveLemma
public import PaperLib.NumberTheory.Sieve.BrunTitchmarsh
public import PaperLib.NumberTheory.Sieve.LinearFormSieve
public import PaperLib.NumberTheory.Sieve.ShiftedPrime
public import PaperLib.NumberTheory.Sieve.ProgressionTwinSieve

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Data.Int.ChineseRemainder

/-!
# Interoperability Bridges Between Subpolynomial Divisor Bounds and the Beta-Sieve

This module bridges the subpolynomial divisor-count and divisor-sum bounds of
`TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds` with the combinatorial and Rosser--Iwaniec
beta-sieve (`PaperLib.NumberTheory.Sieve.Basic`, `BetaSieve`, `BetaSieveLemma`,
`BrunTitchmarsh`, `LinearFormSieve`, `ShiftedPrime`, and `ProgressionTwinSieve`) under standard
Lean axioms.

## Main results

- `NumberTheory.ArithSieveInterop.cardDivisors_pow_le_rpow`,
  `NumberTheory.ArithSieveInterop.moebiusSq_mul_omega_pow_le_rpow`,
  `NumberTheory.ArithSieveInterop.sum_Icc_sigma_le_rpow_mul_tsum`,
  `NumberTheory.ArithSieveInterop.sum_divisors_pow_filter_le_rpow_mul_tsum`, and
  `NumberTheory.ArithSieveInterop.divisorBound_subpolynomial_eps_bridge`: subpolynomial
  $\varepsilon$-bounds $\mu(d)^2 \omega(d)^m \le \tau(d)^m \le C d^\varepsilon$ and truncated
  divisor sums bounded by $C D^{1 + \varepsilon}$.
- `NumberTheory.ArithSieveInterop.not_isLowerMoebius_betaSieveWeight_false`,
  `NumberTheory.ArithSieveInterop.sum_divisors_betaSieveWeight_false_le_of_dvd`,
  `NumberTheory.ArithSieveInterop.betaSieveLowerMoebius`,
  `NumberTheory.ArithSieveInterop.isLowerMoebius_betaSieveLowerMoebius`, and
  `NumberTheory.ArithSieveInterop.siftedSum_between_betaSieveWeights`: sharpness of $P$-local
  lower beta-sieve weights, their canonical Möbius completion, and the two-sided `BoundingSieve`
  sandwich.
- `NumberTheory.ArithSieveInterop.betaSieve_remainder_divisorSum_bound`,
  `NumberTheory.ArithSieveInterop.betaSieve_upper_of_divisorBound_rem`,
  `NumberTheory.ArithSieveInterop.betaSieve_lower_of_divisorBound_rem`,
  `NumberTheory.ArithSieveInterop.shiftedPrime_remainder_divisorSum_bound`, and
  `NumberTheory.ArithSieveInterop.progressionTwin_remainder_divisorSum_bound`: $O_\varepsilon(M
  D^{1 + \varepsilon})$ remainder bounds and instantiations on `BoundingSieve.shiftedPrime` and
  `BoundingSieve.progressionTwin`.
- `NumberTheory.ArithSieveInterop.isOneSidedSieveDimension_primesCongrOne`,
  `NumberTheory.ArithSieveInterop.card_Icc_modEq_and_dvd_sub_le_one`,
  `NumberTheory.ArithSieveInterop.betaSieve_arithProg_upper_bridge`,
  `NumberTheory.ArithSieveInterop.betaSieve_arithProg_primesCongrOne_upper_bridge`, and
  `NumberTheory.ArithSieveInterop.betaSieve_brunTitchmarsh_upper_bridge`: beta-sieve bounds for
  sifted arithmetic progressions and combined Brun--Titchmarsh / beta-sieve bounds for shifted
  prime pairs $p, p + h \le x$ with $p \equiv a \pmod q$.
-/

public section

namespace NumberTheory.ArithSieveInterop

open scoped BigOperators ArithmeticFunction.Moebius

/-! ### Section 1: Divisor-Moment Bounds and Subpolynomial Epsilon Bridges -/

section DivisorMomentBridges

private lemma primeFactors_subset_divisors_of_ne_zero {d : ℕ} (hd : d ≠ 0) :
    d.primeFactors ⊆ d.divisors := fun _ hp ↦
  Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hd⟩

/-- For any $\varepsilon > 0$ and $m \ge 1$, the $m$-th power of the divisor-counting function
satisfies $\tau(d)^m \le C d^\varepsilon$ for some $C > 0$ independent of $d \in \mathbb{N}$. -/
theorem cardDivisors_pow_le_rpow {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d.divisors.card : ℝ) ^ m ≤ C * (d : ℝ) ^ ε := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := TauCeti.exists_pos_card_divisors_le_rpow (div_pos hε hm_pos)
  refine ⟨C₀ ^ m, pow_pos hC₀_pos m, fun d ↦ ?_⟩
  have hpow : (d.divisors.card : ℝ) ^ m ≤ (C₀ * (d : ℝ) ^ (ε / (m : ℝ))) ^ m :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hC₀ d) m
  have hrpow : ((d : ℝ) ^ (ε / (m : ℝ))) ^ m = (d : ℝ) ^ ε := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d), div_mul_cancel₀ _ hm_pos.ne']
  rwa [mul_pow, hrpow] at hpow

/-- Pointwise bound $\mu(d)^2 \le 1$ for every $d \in \mathbb{N}$. -/
theorem moebiusSq_le_one (d : ℕ) : (μ d : ℝ) ^ 2 ≤ 1 := by
  have h : (μ d : ℝ) ^ 2 = ((μ d ^ 2 : ℤ) : ℝ) := by push_cast; rfl
  rw [h, ArithmeticFunction.moebius_sq]; split_ifs <;> norm_num

/-- Pointwise comparison $\mu(d)^2 \omega(d)^m \le \tau(d)^m$ for all $d, m \in \mathbb{N}$. -/
theorem moebiusSq_mul_omega_pow_le_cardDivisors_pow (d m : ℕ) :
    (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) ^ m ≤ (d.divisors.card : ℝ) ^ m := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hle : (d.primeFactors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (primeFactors_subset_divisors_of_ne_zero hd0)
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg _) hle m
    exact (mul_le_mul (moebiusSq_le_one d) hpow (by positivity) zero_le_one).trans_eq (one_mul _)

/-- For any $\varepsilon > 0$ and $m \ge 1$, $\mu(d)^2 \omega(d)^m \le C d^\varepsilon$ for some
$C > 0$ independent of $d \in \mathbb{N}$. -/
theorem moebiusSq_mul_omega_pow_le_rpow {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
      (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) ^ m ≤ C * (d : ℝ) ^ ε := by
  obtain ⟨C, hC_pos, hC⟩ := cardDivisors_pow_le_rpow hε hm
  exact ⟨C, hC_pos, fun d ↦ (moebiusSq_mul_omega_pow_le_cardDivisors_pow d m).trans (hC d)⟩

private lemma sum_filter_le_rpow_add_one {S : Finset ℕ} {f : ℕ → ℝ} {C ε D : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    (hS : ∀ d ∈ S, 1 ≤ d) (hf : ∀ d ∈ S, f d ≤ C * (d : ℝ) ^ ε) :
    (∑ d ∈ S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), f d) ≤ C * D ^ (1 + ε) := by
  by_cases hfl : ⌊D⌋₊ = 0
  · have hemp : S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun d hd ↦ by
        rcases Finset.mem_filter.mp hd with ⟨hdS, hdD⟩
        have := hS d hdS; have := Nat.le_floor hdD; omega
    rw [hemp, Finset.sum_empty]; positivity
  · have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one
      ((Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hfl)).trans (Nat.floor_le hD))
    have hsub : S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D) ⊆ Finset.Icc 1 ⌊D⌋₊ := fun d hd ↦ by
      rcases Finset.mem_filter.mp hd with ⟨hdS, hdD⟩
      exact Finset.mem_Icc.mpr ⟨hS d hdS, Nat.le_floor hdD⟩
    have hcard : ((S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D)).card : ℝ) ≤ D :=
      (Nat.cast_le.mpr (by simpa using Finset.card_le_card hsub)).trans (Nat.floor_le hD)
    calc
      ∑ d ∈ S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), f d
          ≤ ∑ _d ∈ S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), C * D ^ ε :=
            Finset.sum_le_sum fun d hd ↦ (hf d (Finset.mem_filter.mp hd).1).trans
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg d) (Finset.mem_filter.mp hd).2 hε) hC)
      _ = ((S.filter (fun d : ℕ ↦ (d : ℝ) ≤ D)).card : ℝ) * (C * D ^ ε) := by simp
      _ ≤ D * (C * D ^ ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C * D ^ (1 + ε) := by
        rw [show D * (C * D ^ ε) = C * (D ^ (1 : ℝ) * D ^ ε) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hD_pos]

/-- Truncated sum bridge for `TauCeti.sigma_le_rpow_mul_tsum`: for $k \le s$, $s > 1$, and
$D \ge 0$, $\sum_{1 \le n \le D} \sigma_k(n) \le (\sum_{d=0}^\infty d^{-s}) D^{1 + s}$. -/
theorem sum_Icc_sigma_le_rpow_mul_tsum (k : ℕ) {s D : ℝ} (hk : (k : ℝ) ≤ s) (hs : 1 < s)
    (hD : 0 ≤ D) :
    (∑ n ∈ Finset.Icc 1 ⌊D⌋₊, (ArithmeticFunction.sigma k n : ℝ)) ≤
      (∑' d : ℕ, ((d : ℝ) ^ s)⁻¹) * D ^ (1 + s) := by
  have hflt : (Finset.Icc 1 ⌊D⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ D) = Finset.Icc 1 ⌊D⌋₊ := by
    ext n; simp only [Finset.mem_filter, Finset.mem_Icc, and_iff_left_iff_imp]
    exact fun hn ↦ (Nat.cast_le.mpr hn.2).trans (Nat.floor_le hD)
  rw [← hflt]
  exact sum_filter_le_rpow_add_one (tsum_nonneg fun _ ↦ by positivity) (by linarith) hD
    (fun n hn ↦ (Finset.mem_Icc.mp hn).1)
    (fun n _ ↦ by rw [mul_comm]; exact TauCeti.sigma_le_rpow_mul_tsum k hk hs n)

/-- Truncated sum bridge for `TauCeti.sum_divisors_pow_le`: for $e > 1$, $P \in \mathbb{N}$, and
$D \ge 0$, $\sum_{n \mid P,\, n \le D} \sum_{d \mid n} d^e \le
(\sum_{d=0}^\infty d^{-e}) D^{1+e}$. -/
theorem sum_divisors_pow_filter_le_rpow_mul_tsum (e : ℕ) (he : 1 < e) (P : ℕ) {D : ℝ}
    (hD : 0 ≤ D) :
    (∑ n ∈ P.divisors.filter (fun n : ℕ ↦ (n : ℝ) ≤ D), ∑ d ∈ n.divisors, (d : ℝ) ^ e) ≤
      (∑' d : ℕ, ((d : ℝ) ^ (e : ℝ))⁻¹) * D ^ (1 + (e : ℝ)) := by
  refine sum_filter_le_rpow_add_one (tsum_nonneg fun _ ↦ by positivity) (by positivity) hD
    (fun _ hn ↦ Nat.pos_of_mem_divisors hn) fun n _ ↦ ?_
  have hbound := TauCeti.sum_divisors_pow_le e he n
  simp only [← Real.rpow_natCast] at hbound ⊢
  linarith [mul_comm ((n : ℝ) ^ (e : ℝ)) (∑' d : ℕ, ((d : ℝ) ^ (e : ℝ))⁻¹)]

/-- Subpolynomial $\varepsilon$-bridge for squarefree prime-count and divisor-moment sums over
divisors $d \mid P$ with $d \le D$. -/
theorem divisorBound_subpolynomial_eps_bridge {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : ℕ) (D : ℝ), 0 ≤ D →
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) ^ m) ≤ C * D ^ (1 + ε) ∧
      (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        (d.divisors.card : ℝ) ^ m) ≤ C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := cardDivisors_pow_le_rpow hε hm
  exact ⟨C, hC_pos, fun P D hD ↦
    ⟨sum_filter_le_rpow_add_one hC_pos.le hε.le hD (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
      (fun d _ ↦ (moebiusSq_mul_omega_pow_le_cardDivisors_pow d m).trans (hC d)),
     sum_filter_le_rpow_add_one hC_pos.le hε.le hD (fun _ hd ↦ Nat.pos_of_mem_divisors hd)
      (fun d _ ↦ hC d)⟩⟩

/-- Concrete non-vacuity and strict-gap witness for `divisorBound_subpolynomial_eps_bridge`
at $P = 6$, $D = 6$, and $m = 1$. -/
theorem divisorBound_subpolynomial_eps_witness :
    (∑ d ∈ (6 : ℕ).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ 6),
      (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) ^ 1) = 4 ∧
    (∑ d ∈ (6 : ℕ).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ 6),
      (d.divisors.card : ℝ) ^ 1) = 9 := by
  have hflt : (6 : ℕ).divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ 6) = {1, 2, 3, 6} := by
    rw [show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    ext d; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      and_iff_left_iff_imp]
    rintro (rfl | rfl | rfl | rfl) <;> norm_num
  have hmu2 : μ 2 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have hmu3 : μ 3 = -1 := ArithmeticFunction.moebius_apply_prime Nat.prime_three
  have hmu6 : μ 6 = 1 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
      ArithmeticFunction.isMultiplicative_moebius (by decide), hmu2, hmu3]
    norm_num
  have hpf6 : (6 : ℕ).primeFactors = {2, 3} := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
    ext p; simp
  rw [hflt]; constructor
  · simp [hmu2, hmu3, hmu6, Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, hpf6]
    norm_num
  · simp [show (1 : ℕ).divisors = {1} by decide, show (2 : ℕ).divisors = {1, 2} by decide,
      show (3 : ℕ).divisors = {1, 3} by decide, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]
    norm_num

end DivisorMomentBridges

/-! ### Section 2: Beta-Sieve Weights, Remainder Divisor-Sum Bounds, and Linear-Form Bridges -/

section BetaSieveRemainderBridges

/-- Sharpness counterexample: for every $P \ge 1$, `Nat.betaSieveWeight false P D β` itself fails
global `BoundingSieve.IsLowerMoebius`, because any prime $q > P$ satisfies
$\sum_{d \mid q} \lambda_d^- = \lambda_1^- = 1 > 0$. -/
theorem not_isLowerMoebius_betaSieveWeight_false {P : ℕ} (hP : 1 ≤ P) (D β : ℝ) :
    ¬ BoundingSieve.IsLowerMoebius (Nat.betaSieveWeight false P D β) := by
  intro hlow
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (P + 1)
  have hq_not_dvd : ¬ q ∣ P := fun hdvd ↦ by have := Nat.le_of_dvd hP hdvd; omega
  have hsum_le := hlow.sum_divisors_nonpos_of_one_lt hq_prime.one_lt
  rw [hq_prime.divisors, Finset.sum_pair hq_prime.ne_one.symm, Nat.betaSieveWeight_one,
    Nat.betaSieveWeight_of_not_dvd hq_not_dvd, add_zero] at hsum_le
  linarith

/-- Concrete witness of `not_isLowerMoebius_betaSieveWeight_false` at $P = 3$, $D = 10$,
$\beta = 1$. -/
theorem not_isLowerMoebius_betaSieveWeight_false_three :
    ¬ BoundingSieve.IsLowerMoebius (Nat.betaSieveWeight false 3 10 1) :=
  not_isLowerMoebius_betaSieveWeight_false (by decide) 10 1

/-- Sharp $P$-local lower Möbius inequality: for squarefree $P$ and every divisor $d \mid P$,
$\sum_{k \mid d} \lambda_k^- \le \mathbf{1}_{d = 1}$. -/
theorem sum_divisors_betaSieveWeight_false_le_of_dvd {P : ℕ} (hP : Squarefree P) (D β : ℝ)
    {d : ℕ} (hd : d ∣ P) :
    ∑ k ∈ d.divisors, Nat.betaSieveWeight false P D β k ≤ if d = 1 then 1 else 0 := by
  rcases eq_or_ne d 1 with rfl | hd1
  · simp
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP.ne_zero hd)
    have hnot_cop : ¬ Nat.Coprime d P := fun hcop ↦ hd1 (hcop.eq_one_of_dvd hd)
    simpa [hd1, hnot_cop] using Nat.sum_divisors_betaSieveWeight_false_le hP D β hd_pos

/-- Canonical Möbius-completed lower beta-sieve weight agreeing with
`Nat.betaSieveWeight false P D β` on divisors $d \mid P$ and extended by $\mu$ on prime factors
coprime to $P$. -/
@[expose] noncomputable def betaSieveLowerMoebius (P : ℕ) (D β : ℝ) (d : ℕ) : ℝ :=
  if Nat.Coprime (d / Nat.gcd d P) P then
    Nat.betaSieveWeight false P D β (Nat.gcd d P) * (μ (d / Nat.gcd d P) : ℝ)
  else 0

/-- Definitional unfolding of `betaSieveLowerMoebius`. -/
theorem betaSieveLowerMoebius_def (P : ℕ) (D β : ℝ) :
    betaSieveLowerMoebius P D β = fun d : ℕ ↦
      if Nat.Coprime (d / Nat.gcd d P) P then
        Nat.betaSieveWeight false P D β (Nat.gcd d P) * (μ (d / Nat.gcd d P) : ℝ)
      else 0 := rfl

/-- Pointwise evaluation of `betaSieveLowerMoebius`. -/
@[simp, grind =]
theorem betaSieveLowerMoebius_apply (P : ℕ) (D β : ℝ) (d : ℕ) :
    betaSieveLowerMoebius P D β d =
      if Nat.Coprime (d / Nat.gcd d P) P then
        Nat.betaSieveWeight false P D β (Nat.gcd d P) * (μ (d / Nat.gcd d P) : ℝ)
      else 0 := rfl

/-- Evaluation of `betaSieveLowerMoebius` at $1$. -/
theorem betaSieveLowerMoebius_one (P : ℕ) (D β : ℝ) :
    betaSieveLowerMoebius P D β 1 = 1 := by simp [betaSieveLowerMoebius_apply]

/-- Agreement of `betaSieveLowerMoebius P D β` with `Nat.betaSieveWeight false P D β` on every
divisor $d \mid P$ (for $P \ge 1$). -/
theorem betaSieveLowerMoebius_eq_of_dvd {P d : ℕ} (hP : 1 ≤ P) (hd : d ∣ P) (D β : ℝ) :
    betaSieveLowerMoebius P D β d = Nat.betaSieveWeight false P D β d := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hd)
  rw [betaSieveLowerMoebius_apply, Nat.gcd_eq_left hd, Nat.div_self hd_pos]; simp

private lemma betaSieveLowerMoebius_mul_prime_pow {P p k c : ℕ} (hp : p.Prime)
    (hpP : ¬ p ∣ P) (hcop_pc : Nat.Coprime p c) (D β : ℝ) :
    betaSieveLowerMoebius P D β (p ^ k * c) =
      (μ (p ^ k) : ℝ) * betaSieveLowerMoebius P D β c := by
  have hcop_pkP : Nat.Coprime (p ^ k) P := (hp.coprime_iff_not_dvd.mpr hpP).pow_left k
  have hgcd : Nat.gcd (p ^ k * c) P = Nat.gcd c P := hcop_pkP.gcd_mul_left_cancel c
  have hdvd_gcd : Nat.gcd c P ∣ c := Nat.gcd_dvd_left c P
  have hdiv : (p ^ k * c) / Nat.gcd (p ^ k * c) P = p ^ k * (c / Nat.gcd c P) := by
    rw [hgcd, Nat.mul_div_assoc _ hdvd_gcd]
  have hcop_div : Nat.Coprime (p ^ k * (c / Nat.gcd c P)) P ↔ Nat.Coprime (c / Nat.gcd c P) P :=
    by rw [Nat.coprime_mul_iff_left, and_iff_right hcop_pkP]
  have hcop_pk_div : Nat.Coprime (p ^ k) (c / Nat.gcd c P) :=
    (hcop_pc.pow_left k).coprime_dvd_right (Nat.div_dvd_of_dvd hdvd_gcd)
  rw [betaSieveLowerMoebius_apply, betaSieveLowerMoebius_apply, hdiv, hgcd]
  by_cases h : Nat.Coprime (c / Nat.gcd c P) P
  · rw [ite_eq_left (hcop_div.mpr h), ite_eq_left h,
      ArithmeticFunction.IsMultiplicative.map_mul_of_coprime
        ArithmeticFunction.isMultiplicative_moebius hcop_pk_div]
    push_cast; ring
  · rw [ite_eq_right (fun h1 ↦ h (hcop_div.mp h1)), ite_eq_right h, mul_zero]

private lemma sum_range_moebius_prime_pow_eq_zero {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (k + 1), (μ (p ^ j) : ℝ) = 0 := by
  rw [show k + 1 = 2 + (k - 1) by omega, Finset.sum_range_add]
  have h2 : ∑ j ∈ Finset.range 2, (μ (p ^ j) : ℝ) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hp]; norm_num
  have hrest : ∑ j ∈ Finset.range (k - 1), (μ (p ^ (2 + j)) : ℝ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega), ite_eq_right (by omega)]
      norm_num
  rw [h2, hrest, add_zero]

private lemma prod_primeFactors_divisors_eq_mul {p k m : ℕ} (hp : p.Prime) (hm0 : m ≠ 0) :
    (p ^ k * m).divisors =
      (Finset.range (k + 1) ×ˢ m.divisors).image (fun x : ℕ × ℕ ↦ p ^ x.1 * x.2) := by
  have hne : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hm0
  ext d; simp only [Nat.mem_divisors, Finset.mem_image, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨hd_dvd, -⟩
    rcases Nat.dvd_mul.mp hd_dvd with ⟨a, b, ha, hb, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.mem_divisors_prime_pow hp k).mp
      (Nat.mem_divisors.mpr ⟨ha, pow_ne_zero _ hp.ne_zero⟩)
    exact ⟨⟨j, b⟩, ⟨Nat.lt_succ_of_le hj, hb, hm0⟩, rfl⟩
  · rintro ⟨⟨j, b⟩, ⟨hj, hb_dvd, -⟩, rfl⟩
    exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hj)) hb_dvd, hne⟩

/-- The Möbius-completed lower beta-sieve weight `betaSieveLowerMoebius P D β` satisfies
`BoundingSieve.IsLowerMoebius` for every squarefree $P \in \mathbb{N}$. -/
theorem isLowerMoebius_betaSieveLowerMoebius {P : ℕ} (hP : Squarefree P) (D β : ℝ) :
    BoundingSieve.IsLowerMoebius (betaSieveLowerMoebius P D β) := by
  rw [BoundingSieve.isLowerMoebius_iff_forall_one_le]
  intro n hn
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  · rw [ite_eq_right hn1]
    by_cases hsub : n.primeFactors ⊆ P.primeFactors
    · have hflt : ∀ d ∈ n.divisors, betaSieveLowerMoebius P D β d =
          if d ∣ P then Nat.betaSieveWeight false P D β d else 0 := fun d hd ↦ by
        by_cases hdP : d ∣ P
        · rw [ite_eq_left hdP,
            betaSieveLowerMoebius_eq_of_dvd (Nat.pos_of_ne_zero hP.ne_zero) hdP]
        · rw [ite_eq_right hdP]
          have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
          have hdiv_gt : 1 < d / Nat.gcd d P := by
            have hdvd := Nat.gcd_dvd_left d P
            have hdiv_ne : d / Nat.gcd d P ≠ 1 := fun h1 ↦ by
              have hdeq : d = Nat.gcd d P := by
                calc d = (d / Nat.gcd d P) * Nat.gcd d P := (Nat.div_mul_cancel hdvd).symm
                  _ = Nat.gcd d P := by rw [h1, one_mul]
              exact hdP (hdeq ▸ Nat.gcd_dvd_right d P)
            have := Nat.div_pos (Nat.le_of_dvd hd_pos hdvd) (Nat.gcd_pos_of_pos_left P hd_pos)
            omega
          obtain ⟨p, hp_pr, hp_dvd⟩ := Nat.exists_prime_and_dvd hdiv_gt.ne'
          have hp_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
            ⟨hp_pr, (hp_dvd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d P))).trans
              (Nat.dvd_of_mem_divisors hd), by omega⟩
          have hp_P : p ∣ P := (Nat.mem_primeFactors.mp (hsub hp_n)).2.1
          have hnot_cop : ¬ Nat.Coprime (d / Nat.gcd d P) P := fun hcop ↦
            hp_pr.not_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd hp_dvd hp_P)
          simp [betaSieveLowerMoebius_apply, hnot_cop]
      have hsum_eq : ∑ d ∈ n.divisors, betaSieveLowerMoebius P D β d =
          ∑ d ∈ (Nat.gcd n P).divisors, Nat.betaSieveWeight false P D β d := by
        rw [Finset.sum_congr rfl hflt, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        exact ⟨fun ⟨⟨hdn, _⟩, hdP⟩ ↦ ⟨⟨hdn, hdP⟩, Nat.gcd_ne_zero_right hP.ne_zero⟩,
          fun ⟨⟨hdn, hdP⟩, _⟩ ↦ ⟨⟨hdn, by omega⟩, hdP⟩⟩
      rw [hsum_eq]
      obtain ⟨p, hp_pr, hp_n⟩ := Nat.exists_prime_and_dvd hn1
      have hp_P : p ∣ P := (Nat.mem_primeFactors.mp
        (hsub (Nat.mem_primeFactors.mpr ⟨hp_pr, hp_n, by omega⟩))).2.1
      have hnot_cop : ¬ Nat.Coprime n P := fun hcop ↦
        hp_pr.not_dvd_one (by rw [← hcop]; exact Nat.dvd_gcd hp_n hp_P)
      simpa [hnot_cop] using Nat.sum_divisors_gcd_betaSieveWeight_false_le hP D β n
    · rw [Finset.not_subset] at hsub
      obtain ⟨p, hp_n, hp_notP⟩ := hsub
      have hp_pr := Nat.prime_of_mem_primeFactors hp_n
      have hp_not_dvd_P : ¬ p ∣ P := fun hdvd ↦
        hp_notP (Nat.mem_primeFactors.mpr ⟨hp_pr, hdvd, hP.ne_zero⟩)
      let k := n.factorization p
      have hk : 1 ≤ k := Nat.Prime.factorization_pos_of_dvd hp_pr (by omega)
        (Nat.dvd_of_mem_primeFactors hp_n)
      let m := n / p ^ k
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd n p)).symm
      have hm_ne0 : m ≠ 0 := fun hm0 ↦ by rw [hm0, mul_zero] at hn_eq; omega
      have hm_not_dvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp_pr (by omega)
      have hinj : ∀ x₁ ∈ Finset.range (k + 1) ×ˢ m.divisors,
          ∀ x₂ ∈ Finset.range (k + 1) ×ˢ m.divisors,
          p ^ x₁.1 * x₁.2 = p ^ x₂.1 * x₂.2 → x₁ = x₂ := fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rcases Finset.mem_product.mp hx₁ with ⟨_, h₁m⟩
        rcases Finset.mem_product.mp hx₂ with ⟨_, h₂m⟩
        have hx12 : x₁.1 = x₂.1 := by
          have hpad := congrArg (fun t ↦ t.factorization p) heq
          rw [Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero)
              (Nat.pos_of_mem_divisors h₁m).ne',
            Nat.factorization_mul (pow_ne_zero _ hp_pr.ne_zero)
              (Nat.pos_of_mem_divisors h₂m).ne',
            Finsupp.add_apply, Finsupp.add_apply, hp_pr.factorization_pow, hp_pr.factorization_pow,
            Finsupp.single_eq_same, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hm_not_dvd (h.trans (Nat.dvd_of_mem_divisors h₁m))),
            Nat.factorization_eq_zero_of_not_dvd
              (fun h ↦ hm_not_dvd (h.trans (Nat.dvd_of_mem_divisors h₂m)))] at hpad
          simpa using hpad
        rw [hx12] at heq
        exact Prod.ext hx12 (mul_left_cancel₀ (pow_ne_zero _ hp_pr.ne_zero) heq)
      rw [hn_eq, prod_primeFactors_divisors_eq_mul (k := k) hp_pr hm_ne0, Finset.sum_image hinj,
        Finset.sum_product]
      have hterm : ∀ j ∈ Finset.range (k + 1), ∀ c ∈ m.divisors,
          betaSieveLowerMoebius P D β (p ^ j * c) =
            (μ (p ^ j) : ℝ) * betaSieveLowerMoebius P D β c := fun j _ c hc ↦
        betaSieveLowerMoebius_mul_prime_pow hp_pr hp_not_dvd_P
          (hp_pr.coprime_iff_not_dvd.mpr fun h ↦
            hm_not_dvd (h.trans (Nat.dvd_of_mem_divisors hc))) D β
      rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl (hterm j hj),
        ← Finset.sum_mul_sum, sum_range_moebius_prime_pow_eq_zero hp_pr hk, zero_mul]

/-- Two-sided `BoundingSieve` sandwich bridging
`BoundingSieve.mainSum_sub_errSum_le_siftedSum_of_lowerMoebius` and
`BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius` with `Nat.betaSieveWeight`. -/
theorem siftedSum_between_betaSieveWeights (bs : BoundingSieve) (D β : ℝ) :
    bs.totalMass * bs.mainSum (Nat.betaSieveWeight false bs.prodPrimes D β) -
      bs.errSum (Nat.betaSieveWeight false bs.prodPrimes D β) ≤ bs.siftedSum ∧
    bs.siftedSum ≤
      bs.totalMass * bs.mainSum (Nat.betaSieveWeight true bs.prodPrimes D β) +
        bs.errSum (Nat.betaSieveWeight true bs.prodPrimes D β) := by
  have hP1 : 1 ≤ bs.prodPrimes := Nat.pos_of_ne_zero bs.prodPrimes_ne_zero
  have hlow := bs.mainSum_sub_errSum_le_siftedSum_of_lowerMoebius
    (betaSieveLowerMoebius bs.prodPrimes D β)
    (isLowerMoebius_betaSieveLowerMoebius bs.prodPrimes_squarefree D β)
  have heq : bs.mainSum (betaSieveLowerMoebius bs.prodPrimes D β) =
      bs.mainSum (Nat.betaSieveWeight false bs.prodPrimes D β) ∧
      bs.errSum (betaSieveLowerMoebius bs.prodPrimes D β) =
      bs.errSum (Nat.betaSieveWeight false bs.prodPrimes D β) :=
    ⟨Finset.sum_congr rfl fun _ hd ↦ by
        rw [betaSieveLowerMoebius_eq_of_dvd hP1 (Nat.dvd_of_mem_divisors hd)],
     Finset.sum_congr rfl fun _ hd ↦ by
        rw [betaSieveLowerMoebius_eq_of_dvd hP1 (Nat.dvd_of_mem_divisors hd)]⟩
  rw [heq.1, heq.2] at hlow
  exact ⟨hlow, bs.siftedSum_le_mainSum_errSum_of_upperMoebius
    (Nat.betaSieveWeight true bs.prodPrimes D β)
    (Nat.isUpperMoebius_betaSieveWeight_true bs.prodPrimes_squarefree D β)⟩

/-- Subpolynomial beta-sieve remainder bound: if $|R_d| \le M \tau(d)^r$ for all $d \mid P$ with
$d \le D$, then both $\sum_{d \mid P,\, d \le D} \mu(d)^2 \omega(d) |R_d|$ and
$\sum_{d \mid P,\, d \le D} |R_d|$ are bounded by $C M D^{1 + \varepsilon}$ with $C > 0$ depending
only on $\varepsilon$ and $r$. -/
theorem betaSieve_remainder_divisorSum_bound {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bs : BoundingSieve) (D M : ℝ), 0 ≤ D → 0 ≤ M →
      (∀ d ∈ bs.prodPrimes.divisors, (d : ℝ) ≤ D →
        |bs.rem d| ≤ M * (d.divisors.card : ℝ) ^ r) →
      (∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) * |bs.rem d|) ≤
          C * M * D ^ (1 + ε) ∧
      (∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |bs.rem d|) ≤ C * M * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := divisorBound_subpolynomial_eps_bridge hε (Nat.succ_pos r)
  refine ⟨C, hC_pos, fun bs D M hD hM hrem ↦ ?_⟩
  have hMdiv : M * ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
      (d.divisors.card : ℝ) ^ (r + 1) ≤ C * M * D ^ (1 + ε) :=
    (mul_le_mul_of_nonneg_left (hC bs.prodPrimes D hD).2 hM).trans_eq (by ring)
  constructor
  · refine le_trans ?_ hMdiv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_le⟩
    have hpf : (d.primeFactors.card : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        (primeFactors_subset_divisors_of_ne_zero (Nat.pos_of_mem_divisors hd_mem).ne')
    calc
      (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) * |bs.rem d|
          ≤ 1 * (d.divisors.card : ℝ) * (M * (d.divisors.card : ℝ) ^ r) :=
            mul_le_mul (mul_le_mul (moebiusSq_le_one d) hpf (Nat.cast_nonneg _) zero_le_one)
              (hrem d hd_mem hd_le) (abs_nonneg _) (by positivity)
      _ = M * (d.divisors.card : ℝ) ^ (r + 1) := by rw [pow_succ']; ring
  · refine le_trans ?_ hMdiv
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd ↦ ?_
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_le⟩
    have h1_le : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr
        ⟨1, Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd_mem).ne'⟩
    calc
      |bs.rem d| ≤ M * (d.divisors.card : ℝ) ^ r := hrem d hd_mem hd_le
      _ ≤ M * ((d.divisors.card : ℝ) ^ r * (d.divisors.card : ℝ)) := by
            gcongr; exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg _) r) h1_le
      _ = M * (d.divisors.card : ℝ) ^ (r + 1) := by rw [pow_succ]

/-- Beta-sieve upper bound with subpolynomial divisor remainder $C M D^{1 + \varepsilon}$
for any `BoundingSieve` satisfying $|R_d| \le M \tau(d)^r$ for $d \mid P$ with $d \le D$. -/
theorem betaSieve_upper_of_divisorBound_rem {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass →
      ∀ {κ K z s D M : ℝ}, 0 ≤ M →
        Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu κ K →
        2 ≤ z → (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) →
        9 * κ + 1 ≤ s → z ^ s = D →
        (∀ d ∈ bs.prodPrimes.divisors, (d : ℝ) ≤ D →
          |bs.rem d| ≤ M * (d.divisors.card : ℝ) ^ r) →
        bs.siftedSum ≤
          bs.totalMass * (1 + Real.exp (9 * κ - s) * K ^ 10) *
            (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) +
            C * M * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := betaSieve_remainder_divisorSum_bound hε r
  refine ⟨C, hC_pos, fun bs hX κ K z s D M hM hdim hz hpz hs hD hrem ↦ ?_⟩
  have htop := bs.siftedSum_le_betaSieve_upper hX hdim hz hpz hs hD
  have herr_lt :
      (∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d|) ≤
        ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), |bs.rem d| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
        (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _
  linarith [herr_lt.trans (hC bs D M (hD ▸ Real.rpow_nonneg (by linarith) s) hM hrem).2]

/-- Beta-sieve lower bound with subpolynomial divisor remainder $C M D^{1 + \varepsilon}$
for any `BoundingSieve` satisfying $|R_d| \le M \tau(d)^r$ for $d \mid P$ with $d \le D$. -/
theorem betaSieve_lower_of_divisorBound_rem {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (bs : BoundingSieve), 0 ≤ bs.totalMass →
      ∀ {κ K z s D M : ℝ}, 0 ≤ M →
        Nat.IsOneSidedSieveDimension bs.prodPrimes bs.nu κ K →
        2 ≤ z → (∀ p ∈ bs.prodPrimes.primeFactors, (p : ℝ) < z) →
        9 * κ + 1 ≤ s → z ^ s = D →
        (∀ d ∈ bs.prodPrimes.divisors, (d : ℝ) ≤ D →
          |bs.rem d| ≤ M * (d.divisors.card : ℝ) ^ r) →
        bs.totalMass * (1 - Real.exp (9 * κ - s) * K ^ 10) *
            (∏ p ∈ bs.prodPrimes.primeFactors, (1 - bs.nu p)) - C * M * D ^ (1 + ε) ≤
          bs.siftedSum := by
  obtain ⟨C, hC_pos, hC⟩ := betaSieve_remainder_divisorSum_bound hε r
  refine ⟨C, hC_pos, fun bs hX κ K z s D M hM hdim hz hpz hs hD hrem ↦ ?_⟩
  have hbot := bs.betaSieve_lower_le_siftedSum hX hdim hz hpz hs hD
  have herr_lt :
      (∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) < D), |bs.rem d|) ≤
        ∑ d ∈ bs.prodPrimes.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D), |bs.rem d| :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun d hd ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1,
        (Finset.mem_filter.mp hd).2.le⟩) fun _ _ _ ↦ abs_nonneg _
  linarith [herr_lt.trans (hC bs D M (hD ▸ Real.rpow_nonneg (by linarith) s) hM hrem).2]

/-- Pointwise remainder bound $|R_d| \le \tau(d)$ for `BoundingSieve.shiftedPrime` on
divisors $d \mid P_{\mathrm{odd}}(z_0)$. -/
theorem abs_shiftedPrime_rem_le (h : ℕ) (y : ℝ) (z₀ : ℕ) {d : ℕ}
    (hd : d ∈ (BoundingSieve.shiftedPrime h y z₀).prodPrimes.divisors) :
    |(BoundingSieve.shiftedPrime h y z₀).rem d| ≤ (d.divisors.card : ℝ) := by
  rw [BoundingSieve.shiftedPrime_prodPrimes] at hd
  rw [BoundingSieve.shiftedPrime_def]
  refine (Int.abs_linearFormsBoundingSieve_rem_le _ _ _ _ _ _ _ _
    (Nat.pos_of_mem_divisors hd)).trans ?_
  exact_mod_cast Int.linearFormSolutionCount_shifted_le_card_divisors (h := h)
    ((Nat.squarefree_oddSiftingProd z₀).squarefree_of_dvd (Nat.dvd_of_mem_divisors hd))

/-- Subpolynomial remainder bound for `BoundingSieve.shiftedPrime`. -/
theorem shiftedPrime_remainder_divisorSum_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (y : ℝ) (z₀ : ℕ) (D : ℝ), 0 ≤ D →
      (∑ d ∈ (BoundingSieve.shiftedPrime h y z₀).prodPrimes.divisors.filter
          (fun d : ℕ ↦ (d : ℝ) ≤ D),
        (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) *
          |(BoundingSieve.shiftedPrime h y z₀).rem d|) ≤ C * D ^ (1 + ε) ∧
      (∑ d ∈ (BoundingSieve.shiftedPrime h y z₀).prodPrimes.divisors.filter
          (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(BoundingSieve.shiftedPrime h y z₀).rem d|) ≤ C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := betaSieve_remainder_divisorSum_bound hε 1
  exact ⟨C, hC_pos, fun h y z₀ D hD ↦ by
    simpa using hC (BoundingSieve.shiftedPrime h y z₀) D 1 hD zero_le_one fun d hd _ ↦ by
      simpa using abs_shiftedPrime_rem_le h y z₀ hd⟩

/-- Pointwise remainder bound $|R_d| \le \tau(d)$ for `BoundingSieve.progressionTwin` on
divisors $d \mid P_q(z_0)$. -/
theorem abs_progressionTwin_rem_le (q : ℕ) (b : ℤ) (y : ℝ) (z₀ : ℕ) {d : ℕ}
    (hd : d ∈ (BoundingSieve.progressionTwin q b y z₀).prodPrimes.divisors) :
    |(BoundingSieve.progressionTwin q b y z₀).rem d| ≤ (d.divisors.card : ℝ) := by
  rw [BoundingSieve.progressionTwin_prodPrimes] at hd
  have hdvd : d ∣ Nat.progressionTwinSiftingProd q z₀ := Nat.dvd_of_mem_divisors hd
  rw [BoundingSieve.progressionTwin_def]
  refine (Int.abs_linearFormsBoundingSieve_rem_le _ _ _ _ _ _ _ _
    (Nat.pos_of_mem_divisors hd)).trans ?_
  rw [Int.linearFormSolutionCount_progressionTwin_eq_card_divisors b
    ((Nat.squarefree_progressionTwinSiftingProd q z₀).squarefree_of_dvd hdvd)
    fun p hp ↦ Nat.not_dvd_two_mul_of_prime_dvd_progressionTwinSiftingProd
      (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hdvd)]

/-- Subpolynomial remainder bound for `BoundingSieve.progressionTwin`. -/
theorem progressionTwin_remainder_divisorSum_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) (b : ℤ) (y : ℝ) (z₀ : ℕ) (D : ℝ), 0 ≤ D →
      (∑ d ∈ (BoundingSieve.progressionTwin q b y z₀).prodPrimes.divisors.filter
          (fun d : ℕ ↦ (d : ℝ) ≤ D),
        (μ d : ℝ) ^ 2 * (d.primeFactors.card : ℝ) *
          |(BoundingSieve.progressionTwin q b y z₀).rem d|) ≤ C * D ^ (1 + ε) ∧
      (∑ d ∈ (BoundingSieve.progressionTwin q b y z₀).prodPrimes.divisors.filter
          (fun d : ℕ ↦ (d : ℝ) ≤ D),
        |(BoundingSieve.progressionTwin q b y z₀).rem d|) ≤ C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := betaSieve_remainder_divisorSum_bound hε 1
  exact ⟨C, hC_pos, fun q b y z₀ D hD ↦ by
    simpa using hC (BoundingSieve.progressionTwin q b y z₀) D 1 hD zero_le_one fun d hd _ ↦ by
      simpa using abs_progressionTwin_rem_le q b y z₀ hd⟩

/-- Concrete non-vacuity witness for `siftedSum_between_betaSieveWeights` and
`abs_shiftedPrime_rem_le` on `BoundingSieve.shiftedPrime 2 10 5`. -/
theorem shiftedPrime_betaSieve_witness :
    let bs := BoundingSieve.shiftedPrime 2 10 5
    bs.prodPrimes = 15 ∧ bs.totalMass = 10 ∧
    (bs.totalMass * bs.mainSum (Nat.betaSieveWeight false bs.prodPrimes 6 2) -
      bs.errSum (Nat.betaSieveWeight false bs.prodPrimes 6 2) ≤ bs.siftedSum ∧
    bs.siftedSum ≤
      bs.totalMass * bs.mainSum (Nat.betaSieveWeight true bs.prodPrimes 6 2) +
        bs.errSum (Nat.betaSieveWeight true bs.prodPrimes 6 2)) ∧
    |bs.rem 3| ≤ (3 : ℕ).divisors.card := by
  intro bs
  have hP : bs.prodPrimes = 15 := by
    dsimp [bs]; rw [BoundingSieve.shiftedPrime_prodPrimes, Nat.oddSiftingProd_def]
    have hflt : (Finset.Icc 1 5).filter (fun p : ℕ ↦ p.Prime ∧ 3 ≤ p) = {3, 5} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨⟨_, hp5⟩, hp, hp3⟩ ↦ by interval_cases p <;>
        first | exact Or.inl rfl | exact Or.inr rfl | exact absurd hp (by decide),
        by rintro (rfl | rfl)
           · exact ⟨by norm_num, Nat.prime_three, by norm_num⟩
           · exact ⟨by norm_num, Nat.prime_five, by norm_num⟩⟩
    rw [hflt, Finset.prod_pair (by norm_num)]; norm_num
  exact ⟨hP, by dsimp [bs]; simp, siftedSum_between_betaSieveWeights bs 6 2,
    abs_shiftedPrime_rem_le 2 10 5 (by rw [hP]; exact Nat.mem_divisors.mpr ⟨by norm_num,
      by norm_num⟩)⟩

end BetaSieveRemainderBridges

/-! ### Section 3: Arithmetic Progressions, Congruent Primes, and Beta-Sieve–Brun–Titchmarsh -/

section BrunTitchmarshBetaSieveBridges

private lemma primeFactors_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons, Nat.primeFactors_mul hp.ne_zero
      (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q hq).ne_zero), hp.primeFactors, ih hT]
    ext q; simp

private lemma squarefree_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p T hpT ih =>
    have hp := hS p (Finset.mem_cons_self p T)
    have hT : ∀ q ∈ T, q.Prime := fun q hq ↦ hS q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons, Nat.squarefree_mul_iff]
    exact ⟨Nat.Coprime.prod_right fun q hq ↦
      (Nat.coprime_primes hp (hT q hq)).mpr fun heq ↦ hpT (heq ▸ hq), hp.squarefree, ih hT⟩

/-- Prime factors of $\prod_{p \in \mathcal{P}_m(z)} p$ equal `Nat.primesCongrOne m z`. -/
theorem primeFactors_prod_primesCongrOne (m : ℕ) (z : ℝ) :
    (∏ p ∈ Nat.primesCongrOne m z, p).primeFactors = Nat.primesCongrOne m z :=
  primeFactors_prod_primes _ fun _ hp ↦ (Nat.mem_primesCongrOne_iff.mp hp).1

/-- The sifting product $\prod_{p \in \mathcal{P}_m(z)} p$ is squarefree. -/
theorem squarefree_prod_primesCongrOne (m : ℕ) (z : ℝ) :
    Squarefree (∏ p ∈ Nat.primesCongrOne m z, p) :=
  squarefree_prod_primes _ fun _ hp ↦ (Nat.mem_primesCongrOne_iff.mp hp).1

/-- For every $q \mid m$, $\prod_{p \in \mathcal{P}_m(z)} p$ is coprime to $q$. -/
theorem coprime_prod_primesCongrOne_of_dvd {m q : ℕ} (hqm : q ∣ m) (z : ℝ) :
    Nat.Coprime (∏ p ∈ Nat.primesCongrOne m z, p) q := by
  refine Nat.Coprime.prod_left fun p hp ↦ ?_
  have hmodq : p ≡ 1 [MOD q] := (Nat.mem_primesCongrOne_iff.mp hp).2.2.of_dvd hqm
  exact Nat.coprime_of_dvd fun r hr hrp hrq ↦ by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmodq)
    push_cast at hk
    have h1 : (r : ℤ) ∣ (1 : ℤ) := by
      rw [show (1 : ℤ) = (p : ℤ) + (q : ℤ) * k by linarith]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hrp)
        ((Int.natCast_dvd_natCast.mpr hrq).mul_right k)
    exact hr.not_dvd_one (Int.natCast_dvd_natCast.mp h1)

private lemma inv_one_sub_inv_nat_le_exp_two_div {p : ℕ} (hp : 2 ≤ p) :
    (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (2 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hu_half : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hden : 0 < 1 - 1 / (p : ℝ) := by linarith
  have hmul : 1 ≤ (1 - 1 / (p : ℝ)) * (1 + 2 / (p : ℝ)) := by
    have hsq : 0 ≤ (1 / (p : ℝ)) * (1 - 2 * (1 / (p : ℝ))) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith [show 2 / (p : ℝ) = 2 * (1 / (p : ℝ)) by ring]
  exact ((inv_le_iff_one_le_mul₀' hden).mpr hmul).trans
    (by linarith [Real.add_one_le_exp (2 / (p : ℝ))])

/-- One-sided sieve dimension $\kappa = 1$ with constant
$K = \exp(218 \frac{\log \log z}{\varphi(m)})$ for $P = \prod_{p \in \mathcal{P}_m(z)} p$ and
local density $g(d) = 1 / d$ ($m \ge 1$, $z > e^e$). -/
theorem isOneSidedSieveDimension_primesCongrOne {m : ℕ} (hm : 1 ≤ m) {z : ℝ}
    (hz : Real.exp (Real.exp 1) < z) :
    Nat.IsOneSidedSieveDimension (∏ p ∈ Nat.primesCongrOne m z, p) (fun d ↦ 1 / (d : ℝ)) 1
      (Real.exp (218 * (Real.log (Real.log z) / (m.totient : ℝ)))) := by
  let P := ∏ p ∈ Nat.primesCongrOne m z, p
  let K := Real.exp (218 * (Real.log (Real.log z) / (m.totient : ℝ)))
  have hll : 1 < Real.log (Real.log z) := Real.one_lt_log_log_of_exp_exp_lt hz
  have htot_pos : (0 : ℝ) < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hmult : Nat.IsMultiplicativeOnDivisors P (fun d ↦ 1 / (d : ℝ)) :=
    ⟨by norm_num, fun a b _ _ _ ↦ by simp [Nat.cast_mul, mul_comm]⟩
  have hgp : ∀ p ∈ P.primeFactors, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) < 1 := fun p hp ↦
    ⟨by positivity, (div_lt_one (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos)).mpr
      (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt)⟩
  refine ⟨zero_lt_one, Real.one_le_exp (by positivity), hmult, hgp, fun w z' hw hwz ↦ ?_⟩
  let S := P.primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z')
  have hS_sub : S ⊆ Nat.primesCongrOne m z := by
    dsimp [S]; rw [primeFactors_prod_primesCongrOne m z]; exact Finset.filter_subset _ _
  have hsum_inv : (∑ p ∈ S, 1 / (p : ℝ)) ≤ 109 * (Real.log (Real.log z) / (m.totient : ℝ)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ ↦ by positivity).trans
      (Nat.sum_inv_primesCongrOne_le hm hz)
  have hprod_le_exp : ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ≤ Real.exp (∑ p ∈ S, 2 / (p : ℝ)) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀
      (fun p hp ↦ inv_nonneg.mpr (sub_nonneg.mpr (hgp p (Finset.mem_filter.mp hp).1).2.le))
      fun p hp ↦ inv_one_sub_inv_nat_le_exp_two_div
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).two_le
  have hsum2 : ∑ p ∈ S, 2 / (p : ℝ) ≤ 218 * (Real.log (Real.log z) / (m.totient : ℝ)) := by
    calc ∑ p ∈ S, 2 / (p : ℝ) = 2 * ∑ p ∈ S, 1 / (p : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
      _ ≤ 218 * (Real.log (Real.log z) / (m.totient : ℝ)) := by linarith
  have hlog_ratio : 1 ≤ Real.log z' / Real.log w :=
    (one_le_div (Real.log_pos (by linarith))).mpr (Real.log_le_log (by linarith) hwz)
  simpa [Real.rpow_one] using
    (hprod_le_exp.trans (Real.exp_le_exp.mpr hsum2)).trans
      (le_mul_of_one_le_right (by positivity) hlog_ratio)

private lemma exists_modEq_mul_of_coprime {m n : ℕ} (hcop : m.Coprime n) (x y : ℤ) :
    ∃ z : ℤ, ∀ k : ℕ, ((k : ℤ) ≡ x [ZMOD (m : ℤ)] ∧ (k : ℤ) ≡ y [ZMOD (n : ℤ)]) ↔
      (k : ℤ) ≡ z [ZMOD ((m * n : ℕ) : ℤ)] := by
  have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 1 := by simpa [Int.gcd] using hcop
  obtain ⟨z, hzx, hzy⟩ := Int.exists_modEq_and_modEq_of_modEq_gcd
    (m := (m : ℤ)) (n := (n : ℤ)) (x := x) (y := y) (by rw [hgcd]; simp [Int.modEq_one])
  refine ⟨z, fun k ↦ ?_⟩
  have hlcm : Int.lcm (m : ℤ) (n : ℤ) = m * n := hcop.lcm_eq_mul
  calc ((k : ℤ) ≡ x [ZMOD (m : ℤ)] ∧ (k : ℤ) ≡ y [ZMOD (n : ℤ)])
      ↔ ((k : ℤ) ≡ z [ZMOD (m : ℤ)] ∧ (k : ℤ) ≡ z [ZMOD (n : ℤ)]) :=
        and_congr ⟨fun h ↦ h.trans hzx.symm, fun h ↦ h.trans hzx⟩
          ⟨fun h ↦ h.trans hzy.symm, fun h ↦ h.trans hzy⟩
    _ ↔ (k : ℤ) ≡ z [ZMOD ↑(Int.lcm (m : ℤ) (n : ℤ))] := Int.modEq_and_modEq_iff_modEq_lcm
    _ ↔ (k : ℤ) ≡ z [ZMOD ((m * n : ℕ) : ℤ)] := by rw [hlcm]

/-- Interval congruence counting bound: for any $M \ge 1$, $r_0 \in \mathbb{Z}$, and $x \ge 0$,
$| |\{1 \le n \le \lfloor x \rfloor_+ : n \equiv r_0 \pmod M\}| - x / M | \le 1$. -/
theorem abs_card_Icc_modEq_sub_div_le_one {M : ℕ} (hM : 1 ≤ M) (r₀ : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ r₀ [ZMOD (M : ℤ)])).card : ℝ) -
      x / (M : ℝ)| ≤ 1 := by
  let N : ℕ := ⌊x⌋₊
  let r : ℕ := (r₀ % (M : ℤ)).toNat
  have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hr_coe : (r : ℤ) = r₀ % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg r₀ hM_posZ.ne')
  have hr_lt : r < M := by exact_mod_cast (hr_coe ▸ Int.emod_lt_of_pos r₀ hM_posZ)
  have heq_flt : (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ r₀ [ZMOD (M : ℤ)]) =
      (Finset.Icc 1 N).filter (fun n : ℕ ↦ n % M = r) := by
    ext n; rw [Finset.mem_filter, Finset.mem_filter, Int.ModEq, ← hr_coe, ← Int.natCast_emod]
    exact and_congr_right fun _ ↦ Int.natCast_inj
  rw [heq_flt]
  let F := (Finset.Icc 1 N).filter (fun n : ℕ ↦ n % M = r)
  change |((F.card : ℝ) - x / (M : ℝ))| ≤ 1
  have hcard_le : F.card ≤ N / M + 1 := by
    simpa using Finset.card_le_card_of_injOn (s := F) (t := Finset.range (N / M + 1)) (· / M)
      (fun n hn ↦ by
        rw [Finset.mem_coe] at hn ⊢; rw [Finset.mem_filter, Finset.mem_Icc] at hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hn.1.2)))
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂; dsimp only at heq
        rw [← Nat.div_add_mod n₁ M, ← Nat.div_add_mod n₂ M, heq, hn₁.2, hn₂.2])
  have hle_card : N / M ≤ F.card := by
    rcases eq_or_ne r 0 with hr0 | hr_ne0
    · simpa using Finset.card_le_card_of_injOn (s := Finset.range (N / M)) (t := F)
        (fun k ↦ M * (k + 1))
        (fun k hk ↦ by
          rw [Finset.mem_coe] at hk ⊢; rw [Finset.mem_range] at hk
          rw [Finset.mem_filter, Finset.mem_Icc, hr0]
          exact ⟨⟨by nlinarith, (Nat.mul_le_mul_left M hk).trans (Nat.mul_div_le N M)⟩,
            Nat.mul_mod_right M (k + 1)⟩)
        (fun k₁ _ k₂ _ heq ↦ by dsimp only at heq; have := mul_left_cancel₀ (by omega) heq; omega)
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr_ne0
      simpa using Finset.card_le_card_of_injOn (s := Finset.range (N / M)) (t := F)
        (fun k ↦ M * k + r)
        (fun k hk ↦ by
          rw [Finset.mem_coe] at hk ⊢; rw [Finset.mem_range] at hk
          rw [Finset.mem_filter, Finset.mem_Icc]
          have hlt : M * k + r < M * (k + 1) := by rw [mul_add, mul_one]; omega
          exact ⟨⟨Nat.le_trans hr_pos (Nat.le_add_left r (M * k)),
            (Nat.le_of_lt hlt).trans ((Nat.mul_le_mul_left M hk).trans (Nat.mul_div_le N M))⟩,
            by rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod]
               exact Nat.mod_eq_of_lt hr_lt⟩)
        (fun k₁ _ k₂ _ heq ↦ by
          dsimp only at heq; exact mul_left_cancel₀ (by omega) (Nat.add_right_cancel heq))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_lt_M : N + 1 ≤ M * (N / M + 1) := by
    have := Nat.div_add_mod N M; have := Nat.mod_lt N (by omega : 0 < M); nlinarith
  have hx_lt_M : x < (M : ℝ) * (((N / M : ℕ) : ℝ) + 1) :=
    (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hN_lt_M)
  have hlow : x / (M : ℝ) - 1 ≤ (F.card : ℝ) := by
    have := (div_lt_iff₀' hM_pos).mpr hx_lt_M
    have : ((N / M : ℕ) : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hle_card
    linarith
  have hhigh : (F.card : ℝ) ≤ x / (M : ℝ) + 1 := by
    have h1 : (F.card : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_le
    have h2 : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀' hM_pos]; exact_mod_cast Nat.mul_div_le N M
    have h3 : (N : ℝ) / (M : ℝ) ≤ x / (M : ℝ) :=
      div_le_div_of_nonneg_right (Nat.floor_le hx) hM_pos.le
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform CRT remainder bound in arithmetic progressions: for $1 \le q$, $1 \le d$ with
$\gcd(d, q) = 1$, $a \in \mathbb{Z}$, and $N \in \mathbb{N}$,
$| |\{1 \le n \le N : n \equiv a \pmod q,\, d \mid n\}| - \frac{N}{q} \cdot \frac{1}{d} | \le 1$. -/
theorem card_Icc_modEq_and_dvd_sub_le_one {q d : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop : Nat.Coprime d q) (a : ℤ) (N : ℕ) :
    |(((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n)).card : ℝ) -
      ((N : ℝ) / (q : ℝ)) * (1 / (d : ℝ))| ≤ 1 := by
  obtain ⟨z, hz⟩ := exists_modEq_mul_of_coprime hcop.symm a 0
  have hflt : (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n) =
      (Finset.Icc 1 ⌊(N : ℝ)⌋₊).filter (fun n : ℕ ↦ (n : ℤ) ≡ z [ZMOD ((q * d : ℕ) : ℤ)]) := by
    ext n; rw [Nat.floor_natCast, Finset.mem_filter, Finset.mem_filter]
    refine and_congr_right fun _ ↦ ?_
    rw [show d ∣ n ↔ (n : ℤ) ≡ 0 [ZMOD (d : ℤ)] by
      rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]]
    exact hz n
  rw [hflt, show ((N : ℝ) / (q : ℝ)) * (1 / (d : ℝ)) = (N : ℝ) / ((q * d : ℕ) : ℝ) by
    rw [Nat.cast_mul]; ring]
  exact abs_card_Icc_modEq_sub_div_le_one (by nlinarith) z (Nat.cast_nonneg N)

/-- Beta-sieve upper bound for sifted arithmetic progressions
$\{1 \le n \le N : n \equiv a \pmod q,\, \gcd(n, P) = 1\}$ with subpolynomial divisor remainder
$C D^{1 + \varepsilon}$. -/
theorem betaSieve_arithProg_upper_bridge {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ) (N : ℕ) {P : ℕ}, Squarefree P →
        Nat.Coprime P q → ∀ {κ K z s D : ℝ},
        Nat.IsOneSidedSieveDimension P (fun d : ℕ ↦ 1 / (d : ℝ)) κ K →
        2 ≤ z → (∀ p ∈ P.primeFactors, (p : ℝ) < z) → 9 * κ + 1 ≤ s → z ^ s = D →
        (((Finset.Icc 1 N).filter
          (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ Nat.Coprime n P)).card : ℝ) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.exp (9 * κ - s) * K ^ 10) *
            (∏ p ∈ P.primeFactors, (1 - 1 / (p : ℝ))) + C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := divisorBound_subpolynomial_eps_bridge hε le_rfl
  refine ⟨C, hC_pos, fun {q} hq a N {P} hP hPq {κ K z s D} hdim hz hpz hs hD ↦ ?_⟩
  let wseq : ℕ → ℝ := fun n ↦ if (n : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0
  have hw_nn : ∀ n ∈ Finset.Icc 1 N, 0 ≤ wseq n := fun _ _ ↦ by
    dsimp [wseq]; split_ifs <;> norm_num
  have hsifted_eq : (((Finset.Icc 1 N).filter
      (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ Nat.Coprime n P)).card : ℝ) =
      (Finset.Icc 1 N).siftedSum wseq (Nat.gcd · P) := by
    rw [Finset.siftedSum_def]
    calc (((Finset.Icc 1 N).filter
          (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ Nat.Coprime n P)).card : ℝ)
        = (((((Finset.Icc 1 N).filter (fun n : ℕ ↦ Nat.gcd n P = 1)).filter
            (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)]))).card : ℝ) := by
          congr 2; ext n; simp only [Finset.mem_filter, Nat.Coprime]; tauto
      _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ ↦ Nat.gcd n P = 1), wseq n := by
          rw [← Finset.sum_filter]; simp
  have hbeta := Finset.siftedSum_Icc_le_betaSieve_upper hP hw_nn (by positivity : 0 ≤ (N : ℝ) / q)
    hdim hz hpz hs hD
  have hrem : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
      |(∑ n ∈ Finset.Icc 1 N with d ∣ n, wseq n) -
        (1 / (d : ℝ)) * ((N : ℝ) / (q : ℝ))|) ≤ C * D ^ (1 + ε) := by
    refine le_trans ?_ (hC P D (hD ▸ Real.rpow_nonneg (by linarith) s)).2
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hd_mem := (Finset.mem_filter.mp hd).1
    have hsum_d : (∑ n ∈ Finset.Icc 1 N with d ∣ n, wseq n) =
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n)).card : ℝ) := by
      calc (∑ n ∈ Finset.Icc 1 N with d ∣ n, wseq n)
          = (((((Finset.Icc 1 N).filter (fun n : ℕ ↦ d ∣ n)).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)]))).card : ℝ) := by
            rw [← Finset.sum_filter]; simp
        _ = (((Finset.Icc 1 N).filter
              (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n)).card : ℝ) := by
            congr 2; ext n; simp only [Finset.mem_filter]; tauto
    rw [hsum_d, mul_comm (1 / (d : ℝ)) ((N : ℝ) / (q : ℝ))]
    refine (card_Icc_modEq_and_dvd_sub_le_one hq (Nat.pos_of_mem_divisors hd_mem)
      (hPq.coprime_dvd_left (Nat.dvd_of_mem_divisors hd_mem)) a N).trans ?_
    rw [pow_one]
    exact_mod_cast Finset.card_pos.mpr
      ⟨1, Nat.one_mem_divisors.mpr (Nat.pos_of_mem_divisors hd_mem).ne'⟩
  rw [hsifted_eq]; linarith

/-- Concrete specialization of `betaSieve_arithProg_upper_bridge` to
$P = \prod_{p \in \mathcal{P}_m(z_0)} p$ for $m \ge 1$ and $z_0 > e^e$. -/
theorem betaSieve_arithProg_primesCongrOne_upper_bridge {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {m q : ℕ}, 1 ≤ m → 1 ≤ q → ∀ (a : ℤ) (N : ℕ) {z₀ z s D : ℝ},
        Real.exp (Real.exp 1) < z₀ → z₀ < z →
        Nat.Coprime (∏ p ∈ Nat.primesCongrOne m z₀, p) q →
        10 ≤ s → z ^ s = D →
        (((Finset.Icc 1 N).filter (fun n : ℕ ↦
          (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
          Nat.Coprime n (∏ p ∈ Nat.primesCongrOne m z₀, p))).card : ℝ) ≤
          ((N : ℝ) / (q : ℝ)) *
            (1 + Real.exp (9 - s) *
              (Real.exp (218 * (Real.log (Real.log z₀) / (m.totient : ℝ)))) ^ 10) *
            (∏ p ∈ Nat.primesCongrOne m z₀, (1 - 1 / (p : ℝ))) + C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := betaSieve_arithProg_upper_bridge hε
  refine ⟨C, hC_pos, fun {m q} hm hq a N {z₀ z s D} hz₀ hzz₀ hPq hs hD ↦ ?_⟩
  let P := ∏ p ∈ Nat.primesCongrOne m z₀, p
  let K := Real.exp (218 * (Real.log (Real.log z₀) / (m.totient : ℝ)))
  have hdim : Nat.IsOneSidedSieveDimension P (fun d : ℕ ↦ 1 / (d : ℝ)) (1 : ℝ) K :=
    isOneSidedSieveDimension_primesCongrOne hm hz₀
  have hz2 : 2 ≤ z := by
    have h1 : (1 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he2 : (2 : ℝ) < Real.exp (Real.exp 1) :=
      (show (2 : ℝ) < Real.exp 1 by linarith [Real.exp_one_gt_d9]).trans (Real.exp_lt_exp.mpr h1)
    linarith
  have hpz : ∀ p ∈ P.primeFactors, (p : ℝ) < z := fun p hp ↦
    (Nat.mem_primesCongrOne_iff.mp (by rwa [primeFactors_prod_primesCongrOne] at hp)).2.1.trans_lt
      hzz₀
  have hres := hC hq a N (squarefree_prod_primesCongrOne m z₀) hPq hdim hz2 hpz
    (show 9 * (1 : ℝ) + 1 ≤ s by linarith) hD
  simpa [P, K, primeFactors_prod_primesCongrOne m z₀] using hres

private lemma coprime_div_self_of_squarefree {d d₁ : ℕ} (hd : Squarefree d) (hd₁ : d₁ ∣ d) :
    Nat.Coprime d₁ (d / d₁) :=
  Nat.coprime_of_dvd fun p hp hp₁ hp₂ ↦
    hp.not_isUnit (hd p ((mul_dvd_mul hp₁ hp₂).trans (dvd_of_eq (Nat.mul_div_cancel' hd₁))))

private lemma dvd_mul_add_iff_exists_divisors {d n h : ℕ} (hd : Squarefree d) :
    d ∣ n * (n + h) ↔ ∃ d₁ ∈ d.divisors, d₁ ∣ n ∧ d / d₁ ∣ n + h := by
  constructor
  · intro hdvd
    let d₁ := Nat.gcd d n
    have hd₁ : d₁ ∣ d := Nat.gcd_dvd_left d n
    have hcop_div_n : Nat.Coprime (d / d₁) n :=
      Nat.coprime_of_dvd fun p hp hpdvd hpn ↦
        hp.not_dvd_one ((coprime_div_self_of_squarefree hd hd₁) ▸
          Nat.dvd_gcd (Nat.dvd_gcd (hpdvd.trans (Nat.div_dvd_of_dvd hd₁)) hpn) hpdvd)
    exact ⟨d₁, Nat.mem_divisors.mpr ⟨hd₁, hd.ne_zero⟩, Nat.gcd_dvd_right d n,
      hcop_div_n.dvd_of_dvd_mul_left ((Nat.div_dvd_of_dvd hd₁).trans hdvd)⟩
  · rintro ⟨d₁, hd₁_mem, hd₁_n, hdiv_nh⟩
    simpa [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁_mem)] using mul_dvd_mul hd₁_n hdiv_nh

private lemma eq_of_dvd_and_div_dvd_add {d d₁ d₂ n h : ℕ} (hd₁ : d₁ ∣ d) (hd₂ : d₂ ∣ d)
    (hdh : Nat.Coprime d h) (h1n : d₁ ∣ n) (h1nh : d / d₁ ∣ n + h)
    (h2n : d₂ ∣ n) (h2nh : d / d₂ ∣ n + h) : d₁ = d₂ := by
  have hcop12 : Nat.Coprime d₁ (d / d₂) := Nat.coprime_of_dvd fun p hp hp1 hp_div2 ↦
    hp.not_dvd_one (hdh ▸ Nat.dvd_gcd (hp1.trans hd₁)
      ((Nat.dvd_add_right (hp1.trans h1n)).mp (hp_div2.trans h2nh)))
  have hcop21 : Nat.Coprime d₂ (d / d₁) := Nat.coprime_of_dvd fun p hp hp2 hp_div1 ↦
    hp.not_dvd_one (hdh ▸ Nat.dvd_gcd (hp2.trans hd₂)
      ((Nat.dvd_add_right (hp2.trans h2n)).mp (hp_div1.trans h1nh)))
  exact Nat.dvd_antisymm
    (hcop12.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hd₂]))
    (hcop21.dvd_of_dvd_mul_right (by rwa [Nat.mul_div_cancel' hd₁]))

private lemma abs_sum_bpush_sub_le_card_divisors {q d h : ℕ} (hq : 1 ≤ q) (a : ℤ) {x : ℝ}
    (hx : 0 ≤ x) (hd_sq : Squarefree d) (hdq : Nat.Coprime d q) (hdh : Nat.Coprime d h) :
    |(((Finset.Icc 1 ⌊x⌋₊).filter
        (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n * (n + h))).card : ℝ) -
      ((d.divisors.card : ℝ) / (d : ℝ)) * (x / (q : ℝ))| ≤ (d.divisors.card : ℝ) := by
  let N := ⌊x⌋₊
  let Sd := (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n * (n + h))
  let A : ℕ → Finset ℕ := fun d₁ ↦
    (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d₁ ∣ n ∧ d / d₁ ∣ n + h)
  have hSd_eq : Sd = d.divisors.biUnion A := by
    ext n; simp only [Sd, A, Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨fun ⟨hnI, hnq, hdvd⟩ ↦ let ⟨d₁, h₁, h₂, h₃⟩ :=
        (dvd_mul_add_iff_exists_divisors hd_sq).mp hdvd
      ⟨d₁, h₁, hnI, hnq, h₂, h₃⟩,
      fun ⟨d₁, h₁, hnI, hnq, h₂, h₃⟩ ↦
        ⟨hnI, hnq, (dvd_mul_add_iff_exists_divisors hd_sq).mpr ⟨d₁, h₁, h₂, h₃⟩⟩⟩
  have hdisj : (d.divisors : Set ℕ).PairwiseDisjoint A := fun d₁ hd₁ d₂ hd₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro n hn1 hn2
    rcases Finset.mem_filter.mp hn1 with ⟨_, _, h1n, h1nh⟩
    rcases Finset.mem_filter.mp hn2 with ⟨_, _, h2n, h2nh⟩
    exact hne (eq_of_dvd_and_div_dvd_add (Nat.dvd_of_mem_divisors hd₁)
      (Nat.dvd_of_mem_divisors hd₂) hdh h1n h1nh h2n h2nh)
  have hcard_Sd : (Sd.card : ℝ) = ∑ d₁ ∈ d.divisors, ((A d₁).card : ℝ) := by
    rw [hSd_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_sq.ne_zero
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hg_split : ((d.divisors.card : ℝ) / (d : ℝ)) * (x / (q : ℝ)) =
      ∑ _d₁ ∈ d.divisors, x / ((q * d : ℕ) : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]; field_simp [hd_ne, hq_ne]
  rw [show ((Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧
      d ∣ n * (n + h))).card = Sd.card from rfl, hcard_Sd, hg_split, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ d₁ ∈ d.divisors, |((A d₁).card : ℝ) - x / ((q * d : ℕ) : ℝ)|
      ≤ ∑ _d₁ ∈ d.divisors, (1 : ℝ) := Finset.sum_le_sum fun d₁ hd₁ ↦ by
        have hd₁_dvd := Nat.dvd_of_mem_divisors hd₁
        obtain ⟨r₀, hr₀⟩ := exists_modEq_mul_of_coprime
          (coprime_div_self_of_squarefree hd_sq hd₁_dvd) 0 (-(h : ℤ))
        obtain ⟨r₁, hr₁⟩ := exists_modEq_mul_of_coprime hdq r₀ a
        have hA_eq : A d₁ = (Finset.Icc 1 ⌊x⌋₊).filter
            (fun n : ℕ ↦ (n : ℤ) ≡ r₁ [ZMOD ((d * q : ℕ) : ℤ)]) := by
          ext n; simp only [A, Finset.mem_filter, N]; refine and_congr_right fun _ ↦ ?_
          have h1 : d₁ ∣ n ↔ (n : ℤ) ≡ 0 [ZMOD (d₁ : ℤ)] := by
            rw [Int.modEq_zero_iff_dvd, Int.natCast_dvd_natCast]
          have h2 : d / d₁ ∣ n + h ↔ (n : ℤ) ≡ -(h : ℤ) [ZMOD ((d / d₁ : ℕ) : ℤ)] := by
            rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]; push_cast
            rw [show -(h : ℤ) - (n : ℤ) = -((n : ℤ) + (h : ℤ)) by ring, dvd_neg]
          have hr₀' : ((n : ℤ) ≡ 0 [ZMOD (d₁ : ℤ)] ∧
              (n : ℤ) ≡ -(h : ℤ) [ZMOD ((d / d₁ : ℕ) : ℤ)]) ↔ (n : ℤ) ≡ r₀ [ZMOD (d : ℤ)] := by
            simpa [Nat.mul_div_cancel' hd₁_dvd] using hr₀ n
          rw [h1, h2, hr₀', and_comm]; exact hr₁ n
        rw [hA_eq, show (q * d : ℕ) = d * q by ring]
        have hqd : 1 ≤ d * q := Nat.mul_pos (Nat.pos_of_ne_zero hd_sq.ne_zero) hq
        exact abs_card_Icc_modEq_sub_div_le_one hqd r₁ hx
    _ = (d.divisors.card : ℝ) := by simp

/-- Combined Brun--Titchmarsh and Rosser--Iwaniec beta-sieve upper bound for shifted prime pairs
$p, p + h \le x$ with $p \equiv a \pmod q$, with subpolynomial divisor remainder
$C D^{1 + \varepsilon}$. -/
theorem betaSieve_brunTitchmarsh_upper_bridge {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ}, 1 ≤ q → ∀ (a : ℤ) {h : ℕ}, 1 ≤ h →
        ∀ {x z κ K s D : ℝ}, 0 ≤ x → (q : ℝ) < z → 2 ≤ z →
        9 * κ + 1 ≤ s → z ^ s = D →
        ∀ {P : ℕ}, Squarefree P → Nat.Coprime P q → Nat.Coprime P h →
        (∀ p ∈ P.primeFactors, (p : ℝ) < z) →
        Nat.IsOneSidedSieveDimension P (fun d : ℕ ↦ (d.divisors.card : ℝ) / (d : ℝ)) κ K →
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun p : ℕ ↦
          p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ p + h ≤ ⌊x⌋₊ ∧ (p + h).Prime)).card : ℝ) ≤
          9 * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) +
            (x / (q : ℝ)) * (1 + Real.exp (9 * κ - s) * K ^ 10) *
              (∏ p ∈ P.primeFactors, (1 - (2 : ℝ) / (p : ℝ))) + C * D ^ (1 + ε) := by
  obtain ⟨C, hC_pos, hC⟩ := divisorBound_subpolynomial_eps_bridge hε le_rfl
  refine ⟨C, hC_pos, fun {q} hq a {h} hh {x z κ K s D} hx hqz hz hs hD {P} hP hPq hPh hpz hdim ↦
    ?_⟩
  let N : ℕ := ⌊x⌋₊
  let S := (Finset.Icc 1 N).filter (fun p : ℕ ↦
    p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ p + h ≤ N ∧ (p + h).Prime)
  let S₁ := S.filter (fun p : ℕ ↦ (p : ℝ) ≤ z)
  let S₂ := S.filter (fun p : ℕ ↦ z < (p : ℝ))
  have hcard_split : (S.card : ℝ) ≤ (S₁.card : ℝ) + (S₂.card : ℝ) := by
    have hS_sub : S ⊆ S₁ ∪ S₂ := fun p hp ↦ (le_or_gt (p : ℝ) z).elim
      (fun hle ↦ Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hle⟩))
      (fun hlt ↦ Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hlt⟩))
    exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_union_le S₁ S₂)
  have hS₁_le : (S₁.card : ℝ) ≤ 9 * (z / ((q.totient : ℝ) * Real.log (z / (q : ℝ)))) := by
    have hsub₁ : S₁ ⊆ (Finset.Icc 1 ⌊z⌋₊).filter
        (fun p : ℕ ↦ p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q : ℤ)]) := fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp_le⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, hp_pr, hpa, -, -⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, Nat.le_floor hp_le⟩, hp_pr, hpa⟩
    exact (by rw [Nat.primeCountingMod_def]; exact_mod_cast Finset.card_le_card hsub₁ :
      (S₁.card : ℝ) ≤ (Nat.primeCountingMod z q a : ℝ)).trans
      (Nat.primeCountingMod_le_nine_mul_div hq a hqz)
  let Mmax : ℕ := N * (N + h)
  let bpush : ℕ → ℝ := fun m ↦ (((Finset.Icc 1 N).filter
    (fun n : ℕ ↦ n * (n + h) = m ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)])).card : ℝ)
  have hbpush_nn : ∀ m ∈ Finset.Icc 1 Mmax, 0 ≤ bpush m := fun _ _ ↦ Nat.cast_nonneg _
  have hS₂_le_sifted : (S₂.card : ℝ) ≤ (Finset.Icc 1 Mmax).siftedSum bpush (Nat.gcd · P) := by
    have hinj : ∀ p₁ ∈ S₂, ∀ p₂ ∈ S₂, p₁ * (p₁ + h) = p₂ * (p₂ + h) → p₁ = p₂ :=
      fun p₁ _ p₂ _ heq ↦ by
        rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
        · exact absurd heq
            (mul_lt_mul' hlt.le (by omega) (Nat.zero_le _) (by omega)).ne
        · rfl
        · exact absurd heq.symm
            (mul_lt_mul' hgt.le (by omega) (Nat.zero_le _) (by omega)).ne
    let T := (Finset.Icc 1 Mmax).filter (fun m : ℕ ↦ Nat.gcd m P = 1)
    have hsub_img : S₂.image (fun p ↦ p * (p + h)) ⊆ T := fun m hm ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      rcases Finset.mem_filter.mp hp with ⟨hpS, hp_gt⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, hp_pr, _, _, hph_pr⟩
      have hp1 := (Finset.mem_Icc.mp hpI).1
      have hpN := (Finset.mem_Icc.mp hpI).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.mul_pos hp1 (by omega), Nat.mul_le_mul hpN (by omega)⟩, ?_⟩
      rw [← Nat.prod_primeFactors_of_squarefree hP]
      refine Nat.Coprime.prod_right fun r hr ↦ ?_
      have hr_pr := Nat.prime_of_mem_primeFactors hr
      have hr_lt_p : r < p := by exact_mod_cast (hpz r hr).trans hp_gt
      have hnrp : ¬ r ∣ p := fun hdvd ↦ by
        rcases (Nat.dvd_prime hp_pr).mp hdvd with rfl | rfl
        · exact hr_pr.ne_one rfl
        · exact hr_lt_p.ne rfl
      have hnrph : ¬ r ∣ p + h := fun hdvd ↦ by
        rcases (Nat.dvd_prime hph_pr).mp hdvd with rfl | rfl
        · exact hr_pr.ne_one rfl
        · omega
      exact (hr_pr.coprime_iff_not_dvd.mpr hnrp).symm.mul_left
        (hr_pr.coprime_iff_not_dvd.mpr hnrph).symm
    have hcard_img : (S₂.card : ℝ) = ((S₂.image (fun p ↦ p * (p + h))).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injOn hinj).symm
    have hone_le_bpush : ∀ m ∈ S₂.image (fun p ↦ p * (p + h)), (1 : ℝ) ≤ bpush m := fun m hm ↦ by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
      rcases Finset.mem_filter.mp hp with ⟨hpS, _⟩
      rcases Finset.mem_filter.mp hpS with ⟨hpI, _, hpa, _, _⟩
      exact Nat.one_le_cast.mpr (Finset.card_pos.mpr
        ⟨p, Finset.mem_filter.mpr ⟨hpI, rfl, hpa⟩⟩)
    rw [Finset.siftedSum_def, hcard_img]
    calc ((S₂.image (fun p ↦ p * (p + h))).card : ℝ)
        = ∑ _m ∈ S₂.image (fun p ↦ p * (p + h)), (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ S₂.image (fun p ↦ p * (p + h)), bpush m := Finset.sum_le_sum hone_le_bpush
      _ ≤ ∑ m ∈ T, bpush m :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img fun m hm _ ↦
            hbpush_nn m (Finset.mem_filter.mp hm).1
  let g : ℕ → ℝ := fun d ↦ (d.divisors.card : ℝ) / (d : ℝ)
  have hbeta := Finset.siftedSum_Icc_le_betaSieve_upper hP hbpush_nn (by positivity : 0 ≤ x / q)
    hdim hz hpz hs hD
  have hprod_eq : (∏ p ∈ P.primeFactors, (1 - g p)) =
      ∏ p ∈ P.primeFactors, (1 - (2 : ℝ) / (p : ℝ)) :=
    Finset.prod_congr rfl fun p hp ↦ by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      rw [show g p = (2 : ℝ) / (p : ℝ) by
        simp [g, hp_pr.divisors, Finset.card_pair hp_pr.ne_one.symm]]
  have hrem : (∑ d ∈ P.divisors.filter (fun d : ℕ ↦ (d : ℝ) ≤ D),
      |(∑ m ∈ Finset.Icc 1 Mmax with d ∣ m, bpush m) - g d * (x / (q : ℝ))|) ≤
      C * D ^ (1 + ε) := by
    refine le_trans ?_ (hC P D (hD ▸ Real.rpow_nonneg (by linarith) s)).2
    refine Finset.sum_le_sum fun d hd ↦ ?_
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1
    let Sd := (Finset.Icc 1 N).filter (fun n : ℕ ↦ (n : ℤ) ≡ a [ZMOD (q : ℤ)] ∧ d ∣ n * (n + h))
    have hsum_m : (∑ m ∈ Finset.Icc 1 Mmax with d ∣ m, bpush m) = (Sd.card : ℝ) := by
      let Tm := (Finset.Icc 1 Mmax).filter (fun m : ℕ ↦ d ∣ m)
      have hmaps : ∀ n ∈ Sd, n * (n + h) ∈ Tm := fun n hn ↦ by
        rcases Finset.mem_filter.mp hn with ⟨hnI, _, hdvd⟩
        have hn1 := (Finset.mem_Icc.mp hnI).1
        have hnN := (Finset.mem_Icc.mp hnI).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hn1 (Nat.add_pos_left hn1 h),
            Nat.mul_le_mul hnN (Nat.add_le_add_right hnN h)⟩, hdvd⟩
      have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ (1 : ℝ))
      rw [show (Sd.card : ℝ) = ∑ m ∈ Tm,
          ∑ _n ∈ Sd.filter (fun n : ℕ ↦ n * (n + h) = m), (1 : ℝ) by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using hfib.symm]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hflt_eq : Sd.filter (fun n : ℕ ↦ n * (n + h) = m) =
          (Finset.Icc 1 N).filter (fun n : ℕ ↦ n * (n + h) = m ∧ (n : ℤ) ≡ a [ZMOD (q : ℤ)]) := by
        ext n; simp only [Sd, Finset.mem_filter]
        exact ⟨fun ⟨⟨hnI, hnq, _⟩, hnm⟩ ↦ ⟨hnI, hnm, hnq⟩,
          fun ⟨hnI, hnm, hnq⟩ ↦ ⟨⟨hnI, hnq, hnm ▸ (Finset.mem_filter.mp hm).2⟩, hnm⟩⟩
      simp [bpush, hflt_eq]
    rw [hsum_m]
    simpa [g] using abs_sum_bpush_sub_le_card_divisors hq a hx
      (hP.squarefree_of_dvd hdP) (hPq.coprime_dvd_left hdP) (hPh.coprime_dvd_left hdP)
  rw [hprod_eq] at hbeta
  dsimp only [g] at hrem hbeta
  linarith

/-- Concrete non-vacuity witness for the one-sided sieve dimension hypothesis on $P = 15$ with
local density $g(d) = \tau(d) / d$, $\kappa = 2$, and $K = 5$. -/
theorem isOneSidedSieveDimension_divisorRatio_fifteen :
    Nat.IsOneSidedSieveDimension 15 (fun d : ℕ ↦ (d.divisors.card : ℝ) / (d : ℝ)) 2 5 := by
  let g : ℕ → ℝ := fun d ↦ (d.divisors.card : ℝ) / (d : ℝ)
  have h15_pf : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]; ext p; simp
  have hmult : Nat.IsMultiplicativeOnDivisors 15 g := ⟨by norm_num [g], fun a b _ _ hcop ↦ by
    dsimp [g]; rw [hcop.card_divisors_mul, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]⟩
  have hgp : ∀ p ∈ (15 : ℕ).primeFactors, 0 ≤ g p ∧ g p < 1 := fun p hp ↦ by
    rw [h15_pf, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [g, show (3 : ℕ).divisors = {1, 3} by decide]; norm_num
    · simp [g, show (5 : ℕ).divisors = {1, 5} by decide]; norm_num
  refine ⟨by norm_num, by norm_num, hmult, hgp, fun w z' hw hwz ↦ ?_⟩
  let S := (15 : ℕ).primeFactors.filter (fun p : ℕ ↦ w ≤ (p : ℝ) ∧ (p : ℝ) < z')
  have hS_sub : S ⊆ {3, 5} := h15_pf ▸ Finset.filter_subset _ _
  have hge1 : ∀ p ∈ ({3, 5} : Finset ℕ), (1 : ℝ) ≤ (1 - g p)⁻¹ := fun p hp ↦ by
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · simp [g, show (3 : ℕ).divisors = {1, 3} by decide]; norm_num
    · simp [g, show (5 : ℕ).divisors = {1, 5} by decide]; norm_num
  have hprod_le : ∏ p ∈ S, (1 - g p)⁻¹ ≤ ∏ p ∈ ({3, 5} : Finset ℕ), (1 - g p)⁻¹ :=
    Finset.prod_le_prod_of_subset_of_one_le₀ hS_sub
      (fun p hp ↦ (zero_le_one.trans (hge1 p (hS_sub hp)))) fun p hp _ ↦ hge1 p hp
  have hprod_five : ∏ p ∈ ({3, 5} : Finset ℕ), (1 - g p)⁻¹ = 5 := by
    rw [Finset.prod_pair (by norm_num)]
    simp [g, show (3 : ℕ).divisors = {1, 3} by decide, show (5 : ℕ).divisors = {1, 5} by decide]
    norm_num
  have hlog_ratio : 1 ≤ (Real.log z' / Real.log w) ^ (2 : ℝ) :=
    Real.one_le_rpow ((one_le_div (Real.log_pos (by linarith))).mpr
      (Real.log_le_log (by linarith) hwz)) (by norm_num)
  exact (hprod_le.trans_eq hprod_five).trans (by nlinarith)

/-- Concrete joint-hypothesis non-vacuity witness for `betaSieve_brunTitchmarsh_upper_bridge`
at $q = 2$, $a = 1$, $h = 2$, $x = 20$, $z = 8$, $\kappa = 2$, $K = 5$, $s = 19$, $D = 8^{19}$,
and $P = 15$, showing at least $4$ twin-prime pairs ($3, 5, 11, 17$) lie in the counted set. -/
theorem betaSieve_brunTitchmarsh_upper_witness :
    Squarefree 15 ∧ Nat.Coprime 15 2 ∧
    (∀ p ∈ (15 : ℕ).primeFactors, (p : ℝ) < 8) ∧
    Nat.IsOneSidedSieveDimension 15 (fun d : ℕ ↦ (d.divisors.card : ℝ) / (d : ℝ)) 2 5 ∧
    4 ≤ ((Finset.Icc 1 ⌊(20 : ℝ)⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ p + 2 ≤ ⌊(20 : ℝ)⌋₊ ∧ (p + 2).Prime)).card := by
  have h15_sq : Squarefree 15 :=
    (show (15 : ℕ) = 3 * 5 by norm_num) ▸
      Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩
  have h15_pf : (15 : ℕ).primeFactors = {3, 5} := by
    rw [show (15 : ℕ) = 3 * 5 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]; ext p; simp
  have hpz : ∀ p ∈ (15 : ℕ).primeFactors, (p : ℝ) < 8 := fun p hp ↦ by
    rw [h15_pf, Finset.mem_insert,
      Finset.mem_singleton] at hp; rcases hp with rfl | rfl <;> norm_num
  have hsub : ({3, 5, 11, 17} : Finset ℕ) ⊆ (Finset.Icc 1 ⌊(20 : ℝ)⌋₊).filter (fun p : ℕ ↦
      p.Prime ∧ (p : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ p + 2 ≤ ⌊(20 : ℝ)⌋₊ ∧ (p + 2).Prime) := by
    rw [show ⌊(20 : ℝ)⌋₊ = 20 by norm_num]; intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp; rw [Finset.mem_filter,
      Finset.mem_Icc]
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, Nat.prime_three, by decide, by norm_num, Nat.prime_five⟩
    · exact ⟨by norm_num, Nat.prime_five, by decide, by norm_num, Nat.prime_seven⟩
    · exact ⟨by norm_num, by decide, by decide, by norm_num, by decide⟩
    · exact ⟨by norm_num, by decide, by decide, by norm_num, by decide⟩
  exact ⟨h15_sq, by decide, hpz, isOneSidedSieveDimension_divisorRatio_fifteen,
    (by decide : 4 ≤ ({3, 5, 11, 17} : Finset ℕ).card).trans (Finset.card_le_card hsub)⟩

/-- Concrete non-vacuity witness for `isOneSidedSieveDimension_primesCongrOne` at $m = 4$ and
$z = 28 > e^e$, with $5 \in \mathcal{P}_4(28)$. -/
theorem isOneSidedSieveDimension_primesCongrOne_twentyEight_witness :
    Real.exp (Real.exp 1) < 28 ∧ 5 ∈ Nat.primesCongrOne 4 28 ∧
    Nat.IsOneSidedSieveDimension (∏ p ∈ Nat.primesCongrOne 4 28, p) (fun d ↦ 1 / (d : ℝ)) 1
      (Real.exp (218 * (Real.log (Real.log 28) / ((4 : ℕ).totient : ℝ)))) := by
  have hee : Real.exp (Real.exp 1) < 28 := by
    have h2 : Real.exp (Real.exp 1) < Real.exp 3 :=
      Real.exp_lt_exp.mpr (Real.exp_one_lt_d9.trans (by norm_num))
    have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    have : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    nlinarith [Real.exp_pos 1]
  exact ⟨hee, Nat.mem_primesCongrOne_iff.mpr ⟨Nat.prime_five, by norm_num, by decide⟩,
    isOneSidedSieveDimension_primesCongrOne (by decide) hee⟩

/-- Sharpness witness for `card_Icc_modEq_and_dvd_sub_le_one` at $(q, d, a, N) = (2, 3, 1, 1)$
and $(q, d, a, N) = (2, 1, 1, 1)$. -/
theorem card_Icc_modEq_and_dvd_sub_le_one_witness :
    |(((Finset.Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ 3 ∣ n)).card : ℝ) -
      ((1 : ℝ) / 2) * (1 / 3)| = 1 / 6 ∧
    |(((Finset.Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ 1 ∣ n)).card : ℝ) -
      ((1 : ℝ) / 2) * (1 / 1)| = 1 / 2 := by
  rw [show (Finset.Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ 3 ∣ n) = ∅ by decide,
    show (Finset.Icc 1 1).filter (fun n : ℕ ↦ (n : ℤ) ≡ 1 [ZMOD (2 : ℤ)] ∧ 1 ∣ n) = {1} by decide]
  norm_num

end BrunTitchmarshBetaSieveBridges

end NumberTheory.ArithSieveInterop

end
