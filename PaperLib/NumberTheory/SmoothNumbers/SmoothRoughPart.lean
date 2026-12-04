module

public import PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.SmoothRough
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.MaxPrimeFac
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import PaperLib.NumberTheory.ArithmeticFunction.DivisorTotientBound
import PaperLib.NumberTheory.ArithmeticFunction.NormalOrder
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Extension API for Smooth and Rough Parts, Divisor-Sum Bounds, and Interval Counting

This module extends the canonical real-threshold $y$-smooth and $y$-rough parts
`PaperLib.Nat.smoothPart` and `PaperLib.Nat.roughPart` (from
`PaperLib.NumberTheory.ArithmeticFunction.AbundancyDensity.SmoothRough`) with
divisibility, exact $p$-adic valuation, prime-factor characterization, multiplicativity, prime-power
evaluation, squarefree preservation, prime-factor-count, and greatest-prime-factor APIs, together
with reusable divisor-sum and interval-counting bounds.

## Main declarations

* Extension API on `PaperLib.Nat.smoothPart` and `PaperLib.Nat.roughPart`: divisibility
  (`Nat.smoothPart_dvd`, `Nat.roughPart_dvd`), exact $p$-adic valuation formulas
  (`Nat.factorization_smoothPart`, `Nat.factorization_roughPart`), prime-factor characterizations
  (`Nat.mem_primeFactors_smoothPart`, `Nat.mem_primeFactors_roughPart`,
  `Nat.le_of_mem_primeFactors_smoothPart`, `Nat.lt_of_mem_primeFactors_roughPart`),
  multiplicativity (`Nat.smoothPart_mul`, `Nat.roughPart_mul`), prime and prime-power evaluations
  (`Nat.smoothPart_prime`, `Nat.roughPart_prime`, `Nat.smoothPart_prime_pow`,
  `Nat.roughPart_prime_pow`), squarefree preservation (`Nat.squarefree_smoothPart`,
  `Nat.squarefree_roughPart`), total prime-factor counting (`Nat.cardFactors_roughPart_le`,
  `Nat.cardFactors_smoothPart_le`, `Nat.cardFactors_smoothPart_add_cardFactors_roughPart`),
  greatest prime factor bound (`Nat.maxPrimeFac_smoothPart_le`), and concrete witnesses at
  $y = 3, n = 30$ (`Nat.smoothPart_three_thirty`, `Nat.roughPart_three_thirty`).
* `ArithmeticFunction.sigma_one_le_sq`: pointwise bound $\sigma_1(n) \le n^2$.
* `ArithmeticFunction.sum_Icc_sigma_one_le_sq`: average bound
  $\sum_{m=1}^M \sigma_1(m) \le M^2$ for all $M \in \mathbb{N}$.
* `ArithmeticFunction.sigma_one_le_exp_eleven_mul_log_log`: explicit Landau-type upper bound
  $\sigma_1(v) \le e^{11} v \log \log v$ for $v \ge 8$.
* `ArithmeticFunction.exists_const_sigma_one_le_mul_log_log`: global bound
  $\sigma_1(v) \le C v \log \log(3v)$ for all $v \ge 1$.
* `Nat.card_filter_Icc_modEq_le`: residue-class counting bound in $[1, M]$ modulo $Q > 0$,
  $\#\{1 \le n \le M : n \equiv r \pmod{Q}\} \le 1 + M / Q$.
* `Real.sum_Icc_inv_sq_gt_le`: telescoping tail bound
  $\sum_{T < d \le N} 1 / d^2 \le 2 / T$ for $T \ge 1$.
-/

public section

/-! ### Extension API for `PaperLib.Nat.smoothPart` and `PaperLib.Nat.roughPart` -/

namespace Nat

open PaperLib.Nat

section SmoothRoughAPI

private lemma prime_le_floor_iff {p : ℕ} (hp : p.Prime) (y : ℝ) :
    p ≤ ⌊y⌋₊ ↔ (p : ℝ) ≤ y := by
  by_cases hy : 0 ≤ y
  · exact Nat.le_floor_iff hy
  · push Not at hy
    rw [Nat.floor_of_nonpos hy.le]
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    constructor
    · intro h; exact absurd h (not_le_of_gt hp.pos)
    · intro h; linarith

private lemma floor_lt_prime_iff {p : ℕ} (hp : p.Prime) (y : ℝ) :
    ⌊y⌋₊ < p ↔ y < (p : ℝ) := by
  rw [← not_le, ← not_le, prime_le_floor_iff hp y]

/-- For every `y : ℝ` and `n : ℕ`, `Nat.smoothPart y n` divides `n`. -/
theorem smoothPart_dvd (y : ℝ) (n : ℕ) : smoothPart y n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ⟨roughPart y n, (smoothPart_mul_roughPart hn).symm⟩

/-- For every `y : ℝ` and `n : ℕ`, `Nat.roughPart y n` divides `n`. -/
theorem roughPart_dvd (y : ℝ) (n : ℕ) : roughPart y n ∣ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact ⟨smoothPart y n, by rw [mul_comm, smoothPart_mul_roughPart hn]⟩

/-- The prime-power factorization exponent of `Nat.smoothPart y n` at `p`. -/
theorem factorization_smoothPart (y : ℝ) (n p : ℕ) :
    (smoothPart y n).factorization p = if (p : ℝ) ≤ y then n.factorization p else 0 := by
  classical
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [smoothPart_def]
    have hnz : ∀ q ∈ n.primeFactors.filter (· ≤ ⌊y⌋₊), q ^ n.factorization q ≠ 0 := fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    rw [Nat.factorization_prod_apply hnz]
    have hterm : ∀ q ∈ n.primeFactors.filter (· ≤ ⌊y⌋₊),
        (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.Prime.factorization_pow hqp, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hp : p ∈ n.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [Finset.mem_filter, hp, true_and, prime_le_floor_iff hpp y]
    · have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hp, h0]

/-- The prime-power factorization exponent of `Nat.roughPart y n` at `p`. -/
theorem factorization_roughPart (y : ℝ) (n p : ℕ) :
    (roughPart y n).factorization p = if y < (p : ℝ) then n.factorization p else 0 := by
  classical
  rcases eq_or_ne n 0 with rfl | _
  · simp
  · rw [roughPart_def]
    have hnz : ∀ q ∈ n.primeFactors.filter (⌊y⌋₊ < ·), q ^ n.factorization q ≠ 0 := fun q hq ↦
      pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
    rw [Nat.factorization_prod_apply hnz]
    have hterm : ∀ q ∈ n.primeFactors.filter (⌊y⌋₊ < ·),
        (q ^ n.factorization q).factorization p = if q = p then n.factorization p else 0 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      rw [Nat.Prime.factorization_pow hqp, Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hp : p ∈ n.primeFactors
    · have hpp := Nat.prime_of_mem_primeFactors hp
      simp only [Finset.mem_filter, hp, true_and, floor_lt_prime_iff hpp y]
    · have h0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      simp [hp, h0]

/-- Characterization of prime factors of `Nat.smoothPart y n`. -/
theorem mem_primeFactors_smoothPart {y : ℝ} {n p : ℕ} :
    p ∈ (smoothPart y n).primeFactors ↔ p ∈ n.primeFactors ∧ (p : ℝ) ≤ y := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_smoothPart,
    ← Nat.support_factorization, Finsupp.mem_support_iff]
  split_ifs with h <;> simp [h]

/-- Characterization of prime factors of `Nat.roughPart y n`. -/
theorem mem_primeFactors_roughPart {y : ℝ} {n p : ℕ} :
    p ∈ (roughPart y n).primeFactors ↔ p ∈ n.primeFactors ∧ y < (p : ℝ) := by
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_roughPart,
    ← Nat.support_factorization, Finsupp.mem_support_iff]
  split_ifs with h <;> simp [h]

/-- Every prime factor of `Nat.smoothPart y n` satisfies `(p : ℝ) ≤ y`. -/
theorem le_of_mem_primeFactors_smoothPart {y : ℝ} {n p : ℕ}
    (hp : p ∈ (smoothPart y n).primeFactors) : (p : ℝ) ≤ y :=
  (mem_primeFactors_smoothPart.mp hp).2

/-- Every prime factor of `Nat.roughPart y n` satisfies `y < (p : ℝ)`. -/
theorem lt_of_mem_primeFactors_roughPart {y : ℝ} {n p : ℕ}
    (hp : p ∈ (roughPart y n).primeFactors) : y < (p : ℝ) :=
  (mem_primeFactors_roughPart.mp hp).2

/-- Multiplicativity of `Nat.smoothPart y` on nonzero natural numbers. -/
theorem smoothPart_mul (y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    smoothPart y (m * n) = smoothPart y m * smoothPart y n := by
  have hmn0 : smoothPart y (m * n) ≠ 0 := (smoothPart_pos y (m * n)).ne'
  have hm0 : smoothPart y m ≠ 0 := (smoothPart_pos y m).ne'
  have hn0 : smoothPart y n ≠ 0 := (smoothPart_pos y n).ne'
  refine Nat.eq_of_factorization_eq hmn0 (mul_ne_zero hm0 hn0) fun p ↦ ?_
  rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, factorization_smoothPart,
    factorization_smoothPart, factorization_smoothPart, Nat.factorization_mul hm hn,
    Finsupp.add_apply]
  split_ifs <;> simp

/-- Multiplicativity of `Nat.roughPart y` on nonzero natural numbers. -/
theorem roughPart_mul (y : ℝ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    roughPart y (m * n) = roughPart y m * roughPart y n := by
  have hmn0 : roughPart y (m * n) ≠ 0 := (roughPart_pos y (m * n)).ne'
  have hm0 : roughPart y m ≠ 0 := (roughPart_pos y m).ne'
  have hn0 : roughPart y n ≠ 0 := (roughPart_pos y n).ne'
  refine Nat.eq_of_factorization_eq hmn0 (mul_ne_zero hm0 hn0) fun p ↦ ?_
  rw [Nat.factorization_mul hm0 hn0, Finsupp.add_apply, factorization_roughPart,
    factorization_roughPart, factorization_roughPart, Nat.factorization_mul hm hn,
    Finsupp.add_apply]
  split_ifs <;> simp

/-- Evaluation of `Nat.smoothPart y` at a prime power `p ^ k`. -/
theorem smoothPart_prime_pow (y : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    smoothPart y (p ^ k) = if (p : ℝ) ≤ y then p ^ k else 1 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [smoothPart_def, Nat.primeFactors_pow p hk, hp.primeFactors, Finset.prod_filter,
      Finset.prod_singleton, Nat.factorization_pow_self hp]
    simp only [prime_le_floor_iff hp y]

/-- Evaluation of `Nat.roughPart y` at a prime power `p ^ k`. -/
theorem roughPart_prime_pow (y : ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    roughPart y (p ^ k) = if y < (p : ℝ) then p ^ k else 1 := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [roughPart_def, Nat.primeFactors_pow p hk, hp.primeFactors, Finset.prod_filter,
      Finset.prod_singleton, Nat.factorization_pow_self hp]
    simp only [floor_lt_prime_iff hp y]

/-- Evaluation of `Nat.smoothPart y` at a prime `p`. -/
theorem smoothPart_prime (y : ℝ) {p : ℕ} (hp : p.Prime) :
    smoothPart y p = if (p : ℝ) ≤ y then p else 1 := by
  simpa using smoothPart_prime_pow y hp 1

/-- Evaluation of `Nat.roughPart y` at a prime `p`. -/
theorem roughPart_prime (y : ℝ) {p : ℕ} (hp : p.Prime) :
    roughPart y p = if y < (p : ℝ) then p else 1 := by
  simpa using roughPart_prime_pow y hp 1

/-- If `n` is squarefree, then `Nat.smoothPart y n` is squarefree. -/
theorem squarefree_smoothPart (y : ℝ) {n : ℕ} (hn : Squarefree n) :
    Squarefree (smoothPart y n) :=
  hn.squarefree_of_dvd (smoothPart_dvd y n)

/-- If `n` is squarefree, then `Nat.roughPart y n` is squarefree. -/
theorem squarefree_roughPart (y : ℝ) {n : ℕ} (hn : Squarefree n) :
    Squarefree (roughPart y n) :=
  hn.squarefree_of_dvd (roughPart_dvd y n)

/-- Additivity of `ArithmeticFunction.cardFactors` across the `smoothPart` / `roughPart`
factorization for nonzero `n`. -/
theorem cardFactors_smoothPart_add_cardFactors_roughPart (y : ℝ) {n : ℕ} (hn : n ≠ 0) :
    ArithmeticFunction.cardFactors (smoothPart y n) +
        ArithmeticFunction.cardFactors (roughPart y n) =
      ArithmeticFunction.cardFactors n := by
  have hs0 : smoothPart y n ≠ 0 := (smoothPart_pos y n).ne'
  have hr0 : roughPart y n ≠ 0 := (roughPart_pos y n).ne'
  rw [← ArithmeticFunction.cardFactors_mul hs0 hr0, smoothPart_mul_roughPart hn]

/-- The total number of prime factors (with multiplicity) of `Nat.roughPart y n` is at most that
of `n`. -/
theorem cardFactors_roughPart_le (y : ℝ) (n : ℕ) :
    ArithmeticFunction.cardFactors (roughPart y n) ≤ ArithmeticFunction.cardFactors n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← cardFactors_smoothPart_add_cardFactors_roughPart y hn]
    exact Nat.le_add_left _ _

/-- The total number of prime factors (with multiplicity) of `Nat.smoothPart y n` is at most that
of `n`. -/
theorem cardFactors_smoothPart_le (y : ℝ) (n : ℕ) :
    ArithmeticFunction.cardFactors (smoothPart y n) ≤ ArithmeticFunction.cardFactors n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [← cardFactors_smoothPart_add_cardFactors_roughPart y hn]
    exact Nat.le_add_right _ _

/-- For `1 ≤ y`, the greatest prime factor of `Nat.smoothPart y n` is at most `y`. -/
theorem maxPrimeFac_smoothPart_le {y : ℝ} (hy : 1 ≤ y) {n : ℕ} :
    ((smoothPart y n).maxPrimeFac : ℝ) ≤ y := by
  set s := smoothPart y n
  have hs_pos : 0 < s := smoothPart_pos y n
  rcases eq_or_ne s 1 with hs1 | hs_ne1
  · simp [hs1, hy]
  · have hs_gt : 1 < s := by omega
    have hpr : s.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hs_gt
    have hdvd : s.maxPrimeFac ∣ s := Nat.maxPrimeFac_dvd
    exact le_of_mem_primeFactors_smoothPart
      (Nat.mem_primeFactors.mpr ⟨hpr, hdvd, hs_pos.ne'⟩)

/-- Concrete witness evaluating the `3`-smooth part of `30`: `Nat.smoothPart 3 30 = 6`. -/
theorem smoothPart_three_thirty : smoothPart 3 30 = 6 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30, smoothPart_mul 3 (by decide) (by decide),
    smoothPart_mul 3 (by decide) (by decide),
    smoothPart_prime 3 Nat.prime_two,
    smoothPart_prime 3 Nat.prime_three,
    smoothPart_prime 3 (by decide : Nat.Prime 5)]
  norm_num

/-- Concrete witness evaluating the `3`-rough part of `30`: `Nat.roughPart 3 30 = 5`. -/
theorem roughPart_three_thirty : roughPart 3 30 = 5 := by
  have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
  rw [h30, roughPart_mul 3 (by decide) (by decide),
    roughPart_mul 3 (by decide) (by decide),
    roughPart_prime 3 Nat.prime_two,
    roughPart_prime 3 Nat.prime_three,
    roughPart_prime 3 (by decide : Nat.Prime 5)]
  norm_num

end SmoothRoughAPI

end Nat

/-! ### Divisor-Sum Bounds -/

namespace ArithmeticFunction

section SigmaBounds

/-- Pointwise quadratic upper bound on the sum-of-divisors function:
`sigma 1 n ≤ n ^ 2` for every `n : ℕ`. -/
theorem sigma_one_le_sq (n : ℕ) : sigma 1 n ≤ n ^ 2 :=
  sigma_le_pow_succ 1 n

/-- Quadratic upper bound on the partial sums of the sum-of-divisors function:
`∑ m ∈ Finset.Icc 1 M, sigma 1 m ≤ M ^ 2` for every `M : ℕ`. -/
theorem sum_Icc_sigma_one_le_sq (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, sigma 1 m ≤ M ^ 2 := by
  have h1 : ∑ m ∈ Finset.Icc 1 M, sigma 1 m =
      ∑ m ∈ Finset.Icc 1 M, ∑ d ∈ m.divisors, d :=
    Finset.sum_congr rfl fun m _ ↦ sigma_one_apply m
  rw [h1, Nat.sum_Icc_sum_divisors M (fun d _ ↦ d)]
  calc ∑ d ∈ Finset.Icc 1 M, ∑ _q ∈ Finset.Icc 1 (M / d), d
      = ∑ d ∈ Finset.Icc 1 M, (M / d) * d := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]
    _ ≤ ∑ _d ∈ Finset.Icc 1 M, M := Finset.sum_le_sum fun d _ ↦ Nat.div_mul_le_self M d
    _ = M ^ 2 := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, sq]

/-- Explicit Landau-type upper bound on `sigma 1 v`: for `8 ≤ v`,
`(sigma 1 v : ℝ) ≤ Real.exp 11 * (v : ℝ) * Real.log (Real.log (v : ℝ))`. -/
theorem sigma_one_le_exp_eleven_mul_log_log {v : ℕ} (hv : 8 ≤ v) :
    (sigma 1 v : ℝ) ≤ Real.exp 11 * (v : ℝ) * Real.log (Real.log (v : ℝ)) := by
  have htot_pos : (0 : ℝ) < (v.totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hprod : (sigma 1 v : ℝ) * (v.totient : ℝ) ≤ (v : ℝ) ^ 2 := by
    exact_mod_cast sigma_one_mul_totient_le_sq v
  have hdiv : (sigma 1 v : ℝ) ≤ (v : ℝ) * ((v : ℝ) / (v.totient : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ htot_pos]
    simpa [sq] using hprod
  have hlog : (v : ℝ) / (v.totient : ℝ) ≤ Real.exp 11 * Real.log (Real.log (v : ℝ)) :=
    Nat.div_totient_le_const_mul_log_log hv
  calc (sigma 1 v : ℝ)
      ≤ (v : ℝ) * ((v : ℝ) / (v.totient : ℝ)) := hdiv
    _ ≤ (v : ℝ) * (Real.exp 11 * Real.log (Real.log (v : ℝ))) :=
        mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg v)
    _ = Real.exp 11 * (v : ℝ) * Real.log (Real.log (v : ℝ)) := by ring

/-- Global upper bound on `sigma 1`: there exists `C > 0` such that for all `v ≥ 1`,
`(sigma 1 v : ℝ) ≤ C * (v : ℝ) * Real.log (Real.log (3 * (v : ℝ)))`. -/
theorem exists_const_sigma_one_le_mul_log_log :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℕ, 1 ≤ v →
      (sigma 1 v : ℝ) ≤ C * (v : ℝ) * Real.log (Real.log (3 * (v : ℝ))) := by
  have hexp1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3_gt1 : 1 < Real.log 3 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp1
  have hll3_pos : 0 < Real.log (Real.log 3) := Real.log_pos hlog3_gt1
  set C : ℝ := max (Real.exp 11) (7 / Real.log (Real.log 3))
  have hC_pos : 0 < C := lt_of_lt_of_le (Real.exp_pos 11) (le_max_left _ _)
  refine ⟨C, hC_pos, fun v hv ↦ ?_⟩
  have hv_real : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv
  have h3v_ge : (3 : ℝ) ≤ 3 * (v : ℝ) := by linarith
  have hll3_le : Real.log (Real.log 3) ≤ Real.log (Real.log (3 * (v : ℝ))) :=
    Real.log_le_log (by linarith) (Real.log_le_log (by norm_num) h3v_ge)
  have _hll3v_pos : 0 < Real.log (Real.log (3 * (v : ℝ))) := hll3_pos.trans_le hll3_le
  by_cases hv8 : 8 ≤ v
  · have he2 : Real.exp 2 ≤ 8 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have hlogv_ge2 : 2 ≤ Real.log (v : ℝ) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 2)
        (he2.trans (by exact_mod_cast hv8))
    have hllv_le : Real.log (Real.log (v : ℝ)) ≤ Real.log (Real.log (3 * (v : ℝ))) :=
      Real.log_le_log (by linarith) (Real.log_le_log (by linarith) (by linarith))
    have hllv_nn : 0 ≤ Real.log (Real.log (v : ℝ)) :=
      Real.log_nonneg (by linarith)
    calc (sigma 1 v : ℝ)
        ≤ Real.exp 11 * (v : ℝ) * Real.log (Real.log (v : ℝ)) :=
          sigma_one_le_exp_eleven_mul_log_log hv8
      _ ≤ C * (v : ℝ) * Real.log (Real.log (v : ℝ)) := by
          gcongr
          exact le_max_left _ _
      _ ≤ C * (v : ℝ) * Real.log (Real.log (3 * (v : ℝ))) := by
          gcongr
  · have hv7 : v ≤ 7 := by omega
    have hsq : sigma 1 v ≤ 7 * v :=
      (sigma_one_le_sq v).trans (by rw [sq]; exact Nat.mul_le_mul_right v hv7)
    have hsqR : (sigma 1 v : ℝ) ≤ 7 * (v : ℝ) := by exact_mod_cast hsq
    have h7_le : 7 ≤ C * Real.log (Real.log (3 * (v : ℝ))) := by
      calc (7 : ℝ) = (7 / Real.log (Real.log 3)) * Real.log (Real.log 3) := by
            field_simp [hll3_pos.ne']
        _ ≤ C * Real.log (Real.log (3 * (v : ℝ))) :=
            mul_le_mul (le_max_right _ _) hll3_le hll3_pos.le hC_pos.le
    calc (sigma 1 v : ℝ)
        ≤ 7 * (v : ℝ) := hsqR
      _ ≤ (C * Real.log (Real.log (3 * (v : ℝ)))) * (v : ℝ) :=
          mul_le_mul_of_nonneg_right h7_le (by linarith)
      _ = C * (v : ℝ) * Real.log (Real.log (3 * (v : ℝ))) := by ring

end SigmaBounds

end ArithmeticFunction

/-! ### Interval Residue-Class and Reciprocal-Square Tail Bounds -/

namespace Nat

section ResidueCounting

/-- Upper bound on the number of integers in `Finset.Icc 1 M` congruent to `r` modulo `Q > 0`:
the count is at most `1 + (M : ℝ) / (Q : ℝ)`. -/
theorem card_filter_Icc_modEq_le (M : ℕ) {Q : ℕ} (hQ : 0 < Q) (r : ℤ) :
    (((Finset.Icc 1 M).filter fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (Q : ℤ)]).card : ℝ) ≤
      1 + (M : ℝ) / (Q : ℝ) := by
  set S : Finset ℕ := (Finset.Icc 1 M).filter fun n : ℕ ↦ (n : ℤ) ≡ r [ZMOD (Q : ℤ)]
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hcard_nat : S.card ≤ 1 + M / Q := by
    by_cases hne : S.Nonempty
    · set n₀ : ℕ := S.min' hne
      have hn₀_mem : n₀ ∈ S := S.min'_mem hne
      have hn₀_mod : (n₀ : ℤ) ≡ r [ZMOD (Q : ℤ)] := (Finset.mem_filter.mp hn₀_mem).2
      have hsub_inj : Set.InjOn (fun n : ℕ ↦ (n - n₀) / Q) (S : Set ℕ) := by
        intro a ha b hb hab
        have haS : a ∈ S := ha
        have hbS : b ∈ S := hb
        have hna : n₀ ≤ a := S.min'_le a haS
        have hnb : n₀ ≤ b := S.min'_le b hbS
        have hmoda : (a : ℤ) ≡ (n₀ : ℤ) [ZMOD (Q : ℤ)] :=
          (Finset.mem_filter.mp haS).2.trans hn₀_mod.symm
        have hmodb : (b : ℤ) ≡ (n₀ : ℤ) [ZMOD (Q : ℤ)] :=
          (Finset.mem_filter.mp hbS).2.trans hn₀_mod.symm
        have hdvd_a : Q ∣ a - n₀ := by
          have hz : (Q : ℤ) ∣ ((a - n₀ : ℕ) : ℤ) := by
            rw [Nat.cast_sub hna]
            exact Int.modEq_iff_dvd.mp hmoda.symm
          exact Int.ofNat_dvd.mp hz
        have hdvd_b : Q ∣ b - n₀ := by
          have hz : (Q : ℤ) ∣ ((b - n₀ : ℕ) : ℤ) := by
            rw [Nat.cast_sub hnb]
            exact Int.modEq_iff_dvd.mp hmodb.symm
          exact Int.ofNat_dvd.mp hz
        have heq_sub : a - n₀ = b - n₀ := by
          dsimp only at hab
          calc a - n₀ = Q * ((a - n₀) / Q) := (Nat.mul_div_cancel' hdvd_a).symm
            _ = Q * ((b - n₀) / Q) := by rw [hab]
            _ = b - n₀ := Nat.mul_div_cancel' hdvd_b
        omega
      have hmaps : ∀ n ∈ S, (n - n₀) / Q ∈ Finset.range (1 + M / Q) := by
        intro n hn
        have hnM : n ≤ M := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hle : (n - n₀) / Q ≤ M / Q := Nat.div_le_div_right ((Nat.sub_le n n₀).trans hnM)
        exact Finset.mem_range.mpr (by omega)
      calc S.card
          ≤ (Finset.range (1 + M / Q)).card := Finset.card_le_card_of_injOn _ hmaps hsub_inj
        _ = 1 + M / Q := Finset.card_range _
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  have hdiv_le : ((M / Q : ℕ) : ℝ) ≤ (M : ℝ) / (Q : ℝ) := by
    rw [le_div_iff₀ hQ_pos]
    exact_mod_cast Nat.div_mul_le_self M Q
  have hcard_real : (S.card : ℝ) ≤ 1 + ((M / Q : ℕ) : ℝ) := by
    exact_mod_cast hcard_nat
  linarith

end ResidueCounting

end Nat

namespace Real

section TailBound

private lemma sum_Icc_succ_inv_sq_le_sub (k N : ℕ) (hk : 1 ≤ k) :
    ∑ d ∈ Finset.Icc (k + 1) N, (1 / (d : ℝ) ^ 2) ≤
      1 / (k : ℝ) - 1 / ((max k N : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ n ih =>
    by_cases hn : k ≤ n
    · have hIcc : Finset.Icc (k + 1) (n + 1) = insert (n + 1) (Finset.Icc (k + 1) n) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hmax_n : max k n = n := max_eq_right hn
      have hmax_n1 : max k (n + 1) = n + 1 := max_eq_right (by omega)
      rw [hmax_n] at ih
      rw [hmax_n1]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have _hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : 1 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp [hn_pos.ne']
          ring
        rw [hdiff]
        gcongr
        push_cast
        linarith
      linarith
    · have _hlt : n < k := Nat.lt_of_not_ge hn
      have hmax_n1 : max k (n + 1) = k := max_eq_left (by omega)
      rw [Finset.Icc_eq_empty (by omega : ¬ k + 1 ≤ n + 1), Finset.sum_empty, hmax_n1, sub_self]

/-- Telescoping reciprocal-square tail bound: for any `N : ℕ` and `1 ≤ T`,
`∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ ↦ T < (d : ℝ)), (1 / (d : ℝ) ^ 2) ≤ 2 / T`. -/
theorem sum_Icc_inv_sq_gt_le (N : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ ↦ T < (d : ℝ)), (1 / (d : ℝ) ^ 2) ≤ 2 / T := by
  classical
  set k : ℕ := ⌊T⌋₊
  have hk1 : 1 ≤ k := Nat.le_floor (by exact_mod_cast hT)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hT_pos : 0 < T := zero_lt_one.trans_le hT
  have hsub : (Finset.Icc 1 N).filter (fun d : ℕ ↦ T < (d : ℝ)) ⊆ Finset.Icc (k + 1) N := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdIcc, hTd⟩
    have hdN : d ≤ N := (Finset.mem_Icc.mp hdIcc).2
    have hkd : k < d := (Nat.floor_lt (zero_le_one.trans hT)).mpr hTd
    exact Finset.mem_Icc.mpr ⟨by omega, hdN⟩
  have hsum1 :
      ∑ d ∈ (Finset.Icc 1 N).filter (fun d : ℕ ↦ T < (d : ℝ)), (1 / (d : ℝ) ^ 2) ≤
        ∑ d ∈ Finset.Icc (k + 1) N, (1 / (d : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  have hsum2 : ∑ d ∈ Finset.Icc (k + 1) N, (1 / (d : ℝ) ^ 2) ≤ 1 / (k : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ 1 / ((max k N : ℕ) : ℝ) := by positivity
    linarith [sum_Icc_succ_inv_sq_le_sub k N hk1]
  have hT_le_2k : T ≤ 2 * (k : ℝ) := by
    have hlt : T < (k : ℝ) + 1 := Nat.lt_floor_add_one T
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    linarith
  have hinv_le : 1 / (k : ℝ) ≤ 2 / T := by
    rw [div_le_div_iff₀ hk_pos hT_pos]
    linarith
  exact hsum1.trans (hsum2.trans hinv_le)

end TailBound

end Real
