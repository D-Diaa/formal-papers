module

public import Mathlib.NumberTheory.SelbergSieve
public import PaperLib.NumberTheory.Sieve.Defs
public import PaperLib.NumberTheory.Sieve.BrunPureSieve
public import PaperLib.NumberTheory.Prime.GoldbachTwin
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import PaperLib.NumberTheory.EulerProduct.MertensProduct

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.ModEq

/-!
# Brun's Pure Combinatorial Sieve, Parity-Truncated Möbius Weights, and Twin Primes

This module develops Brun's pure combinatorial sieve directly on Mathlib's canonical
`BoundingSieve` carrier and proves Brun's twin-prime upper bound and the convergence of the
reciprocal twin-prime series under standard Lean axioms:

- **Parity-truncated Möbius sieve weights**: `mobiusEvenUpperSieveWeight` ($\mu^+_m$) and
  `mobiusOddLowerSieveWeight` ($\mu^-_m$), their boundary evaluations, unit-modulus bounds,
  bridges to `Nat.truncatedMoebiusWeight`, and upper/lower Möbius sieve admissibility.
- **Alternating binomial sums and parity truncation sandwich**: explicit alternating binomial
  identities and inequalities leading to `mobius_parity_truncation_sandwich`, together with
  concrete non-degenerate numerical witness evaluations.
- **Two-sided Brun pure sieve on `BoundingSieve`**: the lower-bound dual
  `siftedSum_ge_mainSum_sub_errSum_of_lowerMoebius`, the exponential factorial tail estimate
  `sum_Ico_pow_div_factorial_le`, and the two-sided theorem `brun_pure_twoSided_sieve`.
- **Twin-prime sieve and Brun's theorem**: the concrete `BoundingSieve` instantiation
  `twinPrimeBoundingSieve`, the Chinese Remainder Theorem remainder estimate
  `twinPrimeBoundingSieve_rem_abs_le`, Brun's upper bound
  `brun_pure_twinPrimes_upper_bound`, and the convergence of the reciprocal twin-prime series
  `brun_pure_twinPrimes_convergent_series` and `summable_inv_twinPrimeMember`.

## Main declarations

- `NumberTheory.BrunCombinatorial.mobiusEvenUpperSieveWeight`,
  `NumberTheory.BrunCombinatorial.mobiusOddLowerSieveWeight`
- `NumberTheory.BrunCombinatorial.alternating_choose_sum_odd_le`,
  `NumberTheory.BrunCombinatorial.le_alternating_choose_sum_even`,
  `NumberTheory.BrunCombinatorial.mobius_parity_truncation_sandwich`
- `NumberTheory.BrunCombinatorial.siftedSum_ge_mainSum_sub_errSum_of_lowerMoebius`,
  `NumberTheory.BrunCombinatorial.sum_Ico_pow_div_factorial_le`,
  `NumberTheory.BrunCombinatorial.brun_pure_twoSided_sieve`
- `NumberTheory.BrunCombinatorial.twinPrimeBoundingSieve`,
  `NumberTheory.BrunCombinatorial.twinPrimeBoundingSieve_rem_abs_le`
- `NumberTheory.BrunCombinatorial.brun_pure_twinPrimes_upper_bound`,
  `NumberTheory.BrunCombinatorial.brun_pure_twinPrimes_convergent_series`,
  `NumberTheory.BrunCombinatorial.summable_inv_twinPrimeMember`
-/

public section

namespace NumberTheory.BrunCombinatorial

open scoped BigOperators
open Finset Filter

/-! ### Section 1: Parity-Truncated Möbius Sieve Weights -/

/-- Even-truncated Möbius upper-bound sieve weight: $\mu^+_m(d) = \mu(d)$ when $\omega(d) \le 2m$
and $0$ otherwise. -/
def mobiusEvenUpperSieveWeight (m d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ 2 * m then (ArithmeticFunction.moebius d : ℝ) else 0

/-- Unapplied definitional equation for `mobiusEvenUpperSieveWeight`. -/
theorem mobiusEvenUpperSieveWeight_def :
    mobiusEvenUpperSieveWeight = fun m d : ℕ ↦
      if d.primeFactors.card ≤ 2 * m then (ArithmeticFunction.moebius d : ℝ) else 0 := by rfl

/-- Applied definitional equation for `mobiusEvenUpperSieveWeight`. -/
theorem mobiusEvenUpperSieveWeight_apply (m d : ℕ) :
    mobiusEvenUpperSieveWeight m d =
      if d.primeFactors.card ≤ 2 * m then (ArithmeticFunction.moebius d : ℝ) else 0 := by rfl

/-- Evaluation of `mobiusEvenUpperSieveWeight` at `0`. -/
@[simp]
theorem mobiusEvenUpperSieveWeight_zero (m : ℕ) :
    mobiusEvenUpperSieveWeight m 0 = 0 := by simp [mobiusEvenUpperSieveWeight_apply]

/-- Evaluation of `mobiusEvenUpperSieveWeight` at `1`. -/
@[simp]
theorem mobiusEvenUpperSieveWeight_one (m : ℕ) :
    mobiusEvenUpperSieveWeight m 1 = 1 := by simp [mobiusEvenUpperSieveWeight_apply]

/-- Vanishing of `mobiusEvenUpperSieveWeight` on non-squarefree integers. -/
theorem mobiusEvenUpperSieveWeight_of_not_squarefree (m : ℕ) {d : ℕ} (hd : ¬ Squarefree d) :
    mobiusEvenUpperSieveWeight m d = 0 := by
  rw [mobiusEvenUpperSieveWeight_apply]
  split_ifs <;> simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

/-- Bridge from `mobiusEvenUpperSieveWeight` to `Nat.truncatedMoebiusWeight`. -/
theorem mobiusEvenUpperSieveWeight_eq_truncatedMoebiusWeight (m d : ℕ) :
    mobiusEvenUpperSieveWeight m d = Nat.truncatedMoebiusWeight (2 * m) d := by
  rw [mobiusEvenUpperSieveWeight_apply, Nat.truncatedMoebiusWeight_apply,
    Nat.moebiusSieveWeight_apply]

/-- The even-truncated Möbius sieve weight has absolute value at most `1`. -/
theorem abs_mobiusEvenUpperSieveWeight_le_one (m d : ℕ) :
    |mobiusEvenUpperSieveWeight m d| ≤ 1 := by
  rw [mobiusEvenUpperSieveWeight_apply]
  split_ifs
  · rw [← Nat.moebiusSieveWeight_apply]; exact Nat.abs_moebiusSieveWeight_le_one d
  · simp

/-- Odd-truncated Möbius lower-bound sieve weight: $\mu^-_m(d) = \mu(d)$ when
$\omega(d) \le 2m + 1$ and $0$ otherwise. -/
def mobiusOddLowerSieveWeight (m d : ℕ) : ℝ :=
  if d.primeFactors.card ≤ 2 * m + 1 then (ArithmeticFunction.moebius d : ℝ) else 0

/-- Unapplied definitional equation for `mobiusOddLowerSieveWeight`. -/
theorem mobiusOddLowerSieveWeight_def :
    mobiusOddLowerSieveWeight = fun m d : ℕ ↦
      if d.primeFactors.card ≤ 2 * m + 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := by rfl

/-- Applied definitional equation for `mobiusOddLowerSieveWeight`. -/
theorem mobiusOddLowerSieveWeight_apply (m d : ℕ) :
    mobiusOddLowerSieveWeight m d =
      if d.primeFactors.card ≤ 2 * m + 1 then (ArithmeticFunction.moebius d : ℝ) else 0 := by rfl

/-- Evaluation of `mobiusOddLowerSieveWeight` at `0`. -/
@[simp]
theorem mobiusOddLowerSieveWeight_zero (m : ℕ) :
    mobiusOddLowerSieveWeight m 0 = 0 := by simp [mobiusOddLowerSieveWeight_apply]

/-- Evaluation of `mobiusOddLowerSieveWeight` at `1`. -/
@[simp]
theorem mobiusOddLowerSieveWeight_one (m : ℕ) :
    mobiusOddLowerSieveWeight m 1 = 1 := by simp [mobiusOddLowerSieveWeight_apply]

/-- Vanishing of `mobiusOddLowerSieveWeight` on non-squarefree integers. -/
theorem mobiusOddLowerSieveWeight_of_not_squarefree (m : ℕ) {d : ℕ} (hd : ¬ Squarefree d) :
    mobiusOddLowerSieveWeight m d = 0 := by
  rw [mobiusOddLowerSieveWeight_apply]
  split_ifs <;> simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hd]

/-- Bridge from `mobiusOddLowerSieveWeight` to `Nat.truncatedMoebiusWeight`. -/
theorem mobiusOddLowerSieveWeight_eq_truncatedMoebiusWeight (m d : ℕ) :
    mobiusOddLowerSieveWeight m d = Nat.truncatedMoebiusWeight (2 * m + 1) d := by
  rw [mobiusOddLowerSieveWeight_apply, Nat.truncatedMoebiusWeight_apply,
    Nat.moebiusSieveWeight_apply]

/-- The odd-truncated Möbius sieve weight has absolute value at most `1`. -/
theorem abs_mobiusOddLowerSieveWeight_le_one (m d : ℕ) :
    |mobiusOddLowerSieveWeight m d| ≤ 1 := by
  rw [mobiusOddLowerSieveWeight_apply]
  split_ifs
  · rw [← Nat.moebiusSieveWeight_apply]; exact Nat.abs_moebiusSieveWeight_le_one d
  · simp

/-! ### Section 2: Alternating Binomial Sums and the Möbius Parity Truncation Sandwich -/

private lemma alternating_choose_sum_eq (k r : ℕ) :
    (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ)) =
      if k = 0 then 1 else (-1 : ℝ) ^ r * ((k - 1).choose r : ℝ) := by
  cases k with
  | zero =>
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; simp [Nat.choose_zero_succ]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ]
      push_cast; rw [pow_succ]; ring

/-- Odd-truncated alternating binomial sum inequality:
$\sum_{j=0}^{2m+1} (-1)^j \binom{k}{j} \le \mathbf{1}_{k=0}$. -/
theorem alternating_choose_sum_odd_le (k m : ℕ) :
    (∑ j ∈ Finset.range (2 * m + 2), (-1 : ℝ) ^ j * (k.choose j : ℝ)) ≤
      if k = 0 then (1 : ℝ) else 0 := by
  rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, alternating_choose_sum_eq]
  split_ifs
  · exact le_rfl
  · rw [pow_succ, Even.neg_one_pow ⟨m, by ring⟩]
    have hnonneg : (0 : ℝ) ≤ ((k - 1).choose (2 * m + 1) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Even-truncated alternating binomial sum inequality:
$\mathbf{1}_{k=0} \le \sum_{j=0}^{2m} (-1)^j \binom{k}{j}$. -/
theorem le_alternating_choose_sum_even (k m : ℕ) :
    (if k = 0 then (1 : ℝ) else 0) ≤
      ∑ j ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) := by
  rw [alternating_choose_sum_eq]
  split_ifs
  · exact le_rfl
  · rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul]
    exact Nat.cast_nonneg _

private lemma powersetCard_pairwiseDisjoint {α : Type*} (S : Finset α) (I : Finset ℕ) :
    (I : Set ℕ).PairwiseDisjoint (fun k ↦ S.powersetCard k) := fun _ _ _ _ hij ↦
  Finset.disjoint_left.mpr fun _ hAi hAj ↦
    hij ((Finset.mem_powersetCard.mp hAi).2.symm.trans (Finset.mem_powersetCard.mp hAj).2)

private lemma sum_divisors_truncatedMoebiusWeight_eq_alternating_choose (r n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, Nat.truncatedMoebiusWeight r d) =
      ∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ j * (n.primeFactors.card.choose j : ℝ) := by
  have h1 :
      (∑ d ∈ n.divisors, Nat.truncatedMoebiusWeight r d) =
        ∑ d ∈ n.divisors,
          Nat.moebiusSieveWeight d * (if d.primeFactors.card ≤ r then (1 : ℝ) else 0) * 1 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Nat.truncatedMoebiusWeight_apply]; split_ifs <;> ring
  rw [h1, Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors hn
    (fun A ↦ if A.card ≤ r then (1 : ℝ) else 0) (fun _ ↦ 1)]
  have h2 :
      (∑ A ∈ n.primeFactors.powerset,
          (-1 : ℝ) ^ A.card * (if A.card ≤ r then (1 : ℝ) else 0) * 1) =
        ∑ A ∈ n.primeFactors.powerset with A.card ≤ r, (-1 : ℝ) ^ A.card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    split_ifs <;> ring
  have hfiber :
      (n.primeFactors.powerset.filter (fun A ↦ A.card ≤ r)) =
        (Finset.range (r + 1)).biUnion (fun j ↦ n.primeFactors.powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hs, hc⟩ ↦ ⟨A.card, hc, hs, rfl⟩, fun ⟨_, hj, hs, he⟩ ↦ ⟨hs, he ▸ hj⟩⟩
  rw [h2, hfiber, Finset.sum_biUnion (powersetCard_pairwiseDisjoint n.primeFactors _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    (∑ A ∈ n.primeFactors.powersetCard j, (-1 : ℝ) ^ A.card) =
        ∑ _A ∈ n.primeFactors.powersetCard j, (-1 : ℝ) ^ j :=
      Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2]
    _ = (-1 : ℝ) ^ j * (n.primeFactors.card.choose j : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, mul_comm]

/-- Möbius parity truncation sandwich: for every truncation level $m \in \mathbb{N}$ and every
$n \in \mathbb{N}$,
$$
  \sum_{d \mid n} \mu^-_m(d) \le \mathbf{1}_{n=1} \le \sum_{d \mid n} \mu^+_m(d).
$$ -/
theorem mobius_parity_truncation_sandwich (m n : ℕ) :
    (∑ d ∈ n.divisors, mobiusOddLowerSieveWeight m d) ≤ (if n = 1 then (1 : ℝ) else 0) ∧
      (if n = 1 then (1 : ℝ) else 0) ≤ ∑ d ∈ n.divisors, mobiusEvenUpperSieveWeight m d := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hcard0 : n.primeFactors.card = 0 ↔ n = 1 := by
      rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty]; omega
    have hite : (if n.primeFactors.card = 0 then (1 : ℝ) else 0) = if n = 1 then 1 else 0 := by
      simp [hcard0]
    simp_rw [mobiusOddLowerSieveWeight_eq_truncatedMoebiusWeight,
      mobiusEvenUpperSieveWeight_eq_truncatedMoebiusWeight]
    rw [sum_divisors_truncatedMoebiusWeight_eq_alternating_choose (2 * m + 1) n hn1,
      sum_divisors_truncatedMoebiusWeight_eq_alternating_choose (2 * m) n hn1, ← hite]
    exact ⟨alternating_choose_sum_odd_le n.primeFactors.card m,
      le_alternating_choose_sum_even n.primeFactors.card m⟩

/-- The even-truncated Möbius weight is an upper Möbius sieve weight. -/
theorem isUpperMoebius_mobiusEvenUpperSieveWeight (m : ℕ) :
    BoundingSieve.IsUpperMoebius (mobiusEvenUpperSieveWeight m) :=
  fun n ↦ (mobius_parity_truncation_sandwich m n).2

/-- The odd-truncated Möbius weight is a lower Möbius sieve weight. -/
theorem isLowerMoebius_mobiusOddLowerSieveWeight (m : ℕ) :
    BoundingSieve.IsLowerMoebius (mobiusOddLowerSieveWeight m) :=
  fun n ↦ (mobius_parity_truncation_sandwich m n).1

/-- Concrete witness of the Möbius parity truncation sandwich at $n = 1$, $m = 0$. -/
theorem mobius_parity_truncation_sandwich_witness_one :
    (∑ d ∈ (1 : ℕ).divisors, mobiusOddLowerSieveWeight 0 d) = 1 ∧
      (∑ d ∈ (1 : ℕ).divisors, mobiusEvenUpperSieveWeight 0 d) = 1 := by
  simp

/-- Concrete non-degenerate witness at $n = 6$ ($\omega(6) = 2$), $m = 0$: the lower sum is $-1$
and the upper sum is $1$. -/
theorem mobius_parity_truncation_sandwich_witness_six :
    (∑ d ∈ (6 : ℕ).divisors, mobiusOddLowerSieveWeight 0 d) = -1 ∧
      (∑ d ∈ (6 : ℕ).divisors, mobiusEvenUpperSieveWeight 0 d) = 1 := by
  have h6 : (6 : ℕ).primeFactors.card = 2 := by
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors]
      decide
    rw [hpf]; decide
  simp_rw [mobiusOddLowerSieveWeight_eq_truncatedMoebiusWeight,
    mobiusEvenUpperSieveWeight_eq_truncatedMoebiusWeight]
  rw [sum_divisors_truncatedMoebiusWeight_eq_alternating_choose 1 6 (by norm_num),
    sum_divisors_truncatedMoebiusWeight_eq_alternating_choose 0 6 (by norm_num), h6]
  exact ⟨by simp [Finset.sum_range_succ]; norm_num, by simp⟩

/-- Concrete non-degenerate witness at $n = 30$ ($\omega(30) = 3$), $m = 1$: the lower sum is $0$
and the upper sum is $1$. -/
theorem mobius_parity_truncation_sandwich_witness_thirty :
    (∑ d ∈ (30 : ℕ).divisors, mobiusOddLowerSieveWeight 1 d) = 0 ∧
      (∑ d ∈ (30 : ℕ).divisors, mobiusEvenUpperSieveWeight 1 d) = 1 := by
  have h30 : (30 : ℕ).primeFactors.card = 3 := by
    have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
      rw [show (30 : ℕ) = 2 * (3 * 5) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
        (by decide : Nat.Prime 5).primeFactors]
      decide
    rw [hpf]; decide
  simp_rw [mobiusOddLowerSieveWeight_eq_truncatedMoebiusWeight,
    mobiusEvenUpperSieveWeight_eq_truncatedMoebiusWeight]
  rw [sum_divisors_truncatedMoebiusWeight_eq_alternating_choose 3 30 (by norm_num),
    sum_divisors_truncatedMoebiusWeight_eq_alternating_choose 2 30 (by norm_num), h30]
  exact ⟨by simp [Finset.sum_range_succ]; norm_num, by simp [Finset.sum_range_succ]⟩

/-! ### Section 3: Pure Two-Sided Brun Sieve on `BoundingSieve` -/

/-- Lower-bound dual of `BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius` for any
lower Möbius weight `muMinus`. -/
theorem siftedSum_ge_mainSum_sub_errSum_of_lowerMoebius (s : BoundingSieve) (muMinus : ℕ → ℝ)
    (h : BoundingSieve.IsLowerMoebius muMinus) :
    s.totalMass * s.mainSum muMinus - s.errSum muMinus ≤ s.siftedSum := by
  have hswap :
      (∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d) ≤ s.siftedSum := by
    calc
      (∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d) =
          ∑ n ∈ s.support, ∑ d ∈ s.prodPrimes.divisors,
            if d ∣ n then s.weights n * muMinus d else 0 := by
        rw [Finset.sum_comm]
        simp_rw [BoundingSieve.multSum, ← Finset.sum_filter, Finset.mul_sum, mul_comm]
      _ = ∑ n ∈ s.support, s.weights n * ∑ d ∈ (Nat.gcd s.prodPrimes n).divisors, muMinus d := by
        simp_rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        congr 1
        rw [← Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero (Nat.gcd_dvd_left _ _)]
        ext x; simp +contextual [Nat.dvd_gcd_iff]
      _ ≤ s.siftedSum := by
        rw [BoundingSieve.siftedSum_eq_sum_support_mul_ite]
        exact Finset.sum_le_sum fun n _ ↦
          mul_le_mul_of_nonneg_left (h (Nat.gcd s.prodPrimes n)) (s.weights_nonneg n)
  have hdecomp :
      (∑ d ∈ s.prodPrimes.divisors, muMinus d * s.multSum d) =
        s.totalMass * s.mainSum muMinus + ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.rem d := by
    rw [BoundingSieve.mainSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by rw [BoundingSieve.rem]; ring
  have herr : -s.errSum muMinus ≤ ∑ d ∈ s.prodPrimes.divisors, muMinus d * s.rem d := by
    rw [BoundingSieve.errSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun d _ ↦ by rw [← abs_mul]; exact neg_abs_le _
  linarith

/-- Elementary exponential tail bound: for $x \ge 0$ and integers $r, M \in \mathbb{N}$,
$$
  \sum_{k = r}^{M - 1} \frac{x^k}{k!} \le \frac{x^r}{r!} e^x.
$$ -/
theorem sum_Ico_pow_div_factorial_le {x : ℝ} (hx : 0 ≤ x) (r M : ℕ) :
    (∑ k ∈ Finset.Ico r M, x ^ k / (k.factorial : ℝ)) ≤
      x ^ r / (r.factorial : ℝ) * Real.exp x := by
  by_cases hM : M ≤ r
  · rw [Finset.Ico_eq_empty_of_le hM, Finset.sum_empty]; positivity
  · have hshift :
        (∑ k ∈ Finset.Ico r M, x ^ k / (k.factorial : ℝ)) =
          ∑ j ∈ Finset.range (M - r), x ^ (r + j) / ((r + j).factorial : ℝ) := by
      refine Finset.sum_nbij' (fun k ↦ k - r) (fun j ↦ r + j)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
        (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; omega)
        (fun _ _ ↦ by omega)
        (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [show r + (k - r) = k by omega])
    rw [hshift]
    calc
      (∑ j ∈ Finset.range (M - r), x ^ (r + j) / ((r + j).factorial : ℝ)) ≤
          ∑ j ∈ Finset.range (M - r),
            (x ^ r / (r.factorial : ℝ)) * (x ^ j / (j.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hfac : (r.factorial : ℝ) * (j.factorial : ℝ) ≤ ((r + j).factorial : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos (r + j))
            (Nat.factorial_mul_factorial_dvd_factorial_add r j)
        rw [pow_add, div_mul_div_comm]
        exact div_le_div_of_nonneg_left (by positivity)
          (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos r))
            (Nat.cast_pos.mpr (Nat.factorial_pos j))) hfac
      _ = (x ^ r / (r.factorial : ℝ)) * ∑ j ∈ Finset.range (M - r), x ^ j / (j.factorial : ℝ) := by
        rw [← Finset.mul_sum]
      _ ≤ (x ^ r / (r.factorial : ℝ)) * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx (M - r)) (by positivity)

private lemma abs_mainSum_truncatedMoebiusWeight_sub_prod_le (s : BoundingSieve) (r : ℕ) :
    let S := s.prodPrimes.primeFactors
    let W := ∏ p ∈ S, (1 - s.nu p)
    let Λ := ∑ p ∈ S, s.nu p
    |s.mainSum (Nat.truncatedMoebiusWeight r) - W| ≤
      Λ ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp Λ := by
  intro S W Λ
  have hP1 : 1 ≤ s.prodPrimes := Nat.one_le_iff_ne_zero.mpr s.prodPrimes_ne_zero
  have hmain :
      s.mainSum (Nat.truncatedMoebiusWeight r) =
        ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (if A.card ≤ r then (1 : ℝ) else 0) *
          ∏ p ∈ A, s.nu p := by
    rw [BoundingSieve.mainSum]
    have hrew :
        (∑ d ∈ s.prodPrimes.divisors, Nat.truncatedMoebiusWeight r d * s.nu d) =
          ∑ d ∈ s.prodPrimes.divisors,
            Nat.moebiusSieveWeight d * (if d.primeFactors.card ≤ r then (1 : ℝ) else 0) *
              s.nu d :=
      Finset.sum_congr rfl fun d _ ↦ by rw [Nat.truncatedMoebiusWeight_apply]; split_ifs <;> ring
    rw [hrew, Nat.sum_divisors_moebiusSieveWeight_mul_primeFactors hP1
      (fun A ↦ if A.card ≤ r then (1 : ℝ) else 0) (fun d ↦ s.nu d)]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [s.nu_mult.map_prod_of_subset_primeFactors _ _ (Finset.mem_powerset.mp hA)]
  have hW : W = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * ∏ p ∈ A, s.nu p :=
    (Nat.sum_powerset_neg_one_pow_mul_prod S (fun p ↦ s.nu p)).symm
  have hdiff :
      s.mainSum (Nat.truncatedMoebiusWeight r) - W =
        -∑ A ∈ S.powerset with r + 1 ≤ A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, s.nu p := by
    rw [hmain, hW, ← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hle : A.card ≤ r
    · have hlt : ¬ r + 1 ≤ A.card := by omega
      simp [hle, hlt]
    · have hge : r + 1 ≤ A.card := by omega
      simp [hle, hge]
  have hnu_nonneg : ∀ p ∈ S, 0 ≤ s.nu p := fun p hp ↦
    le_of_lt (s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp))
  have hfiber :
      (S.powerset.filter (fun A ↦ r + 1 ≤ A.card)) =
        (Finset.Ico (r + 1) (S.card + 1)).biUnion (fun k ↦ S.powersetCard k) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Ico,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hs, hg⟩ ↦ ⟨A.card, ⟨hg, Finset.card_le_card hs⟩, hs, rfl⟩,
      fun ⟨_, ⟨hg, _⟩, hs, he⟩ ↦ ⟨hs, he ▸ hg⟩⟩
  rw [hdiff, abs_neg]
  calc
    |∑ A ∈ S.powerset with r + 1 ≤ A.card, (-1 : ℝ) ^ A.card * ∏ p ∈ A, s.nu p| ≤
        ∑ A ∈ S.powerset with r + 1 ≤ A.card, |(-1 : ℝ) ^ A.card * ∏ p ∈ A, s.nu p| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ A ∈ S.powerset with r + 1 ≤ A.card, ∏ p ∈ A, s.nu p := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hsub : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Finset.prod_nonneg fun p hp ↦ hnu_nonneg p (hsub hp))]
    _ = ∑ k ∈ Finset.Ico (r + 1) (S.card + 1), ∑ A ∈ S.powersetCard k, ∏ p ∈ A, s.nu p := by
      rw [hfiber, Finset.sum_biUnion (powersetCard_pairwiseDisjoint S _)]
    _ ≤ ∑ k ∈ Finset.Ico (r + 1) (S.card + 1), Λ ^ k / (k.factorial : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ Finset.sum_powersetCard_prod_le_pow_div_factorial hnu_nonneg k
    _ ≤ Λ ^ (r + 1) / ((r + 1).factorial : ℝ) * Real.exp Λ :=
      sum_Ico_pow_div_factorial_le (Finset.sum_nonneg hnu_nonneg) (r + 1) (S.card + 1)

private lemma errSum_truncatedMoebiusWeight_le (s : BoundingSieve) (r : ℕ) :
    s.errSum (Nat.truncatedMoebiusWeight r) ≤
      ∑ d ∈ s.prodPrimes.divisors with d.primeFactors.card ≤ r, |s.rem d| := by
  rw [BoundingSieve.errSum, Finset.sum_filter]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  rw [Nat.truncatedMoebiusWeight_apply]
  split_ifs
  · simpa using mul_le_mul_of_nonneg_right (Nat.abs_moebiusSieveWeight_le_one d) (abs_nonneg _)
  · simp

/-- Brun's pure two-sided combinatorial sieve on Mathlib's canonical `BoundingSieve` carrier.
For any nonnegative total mass approximation `s.totalMass` and any truncation parameter `m : ℕ`,
the sifted sum is sandwiched between $X W \pm X \frac{\Lambda^r}{r!} e^\Lambda$ plus the
truncated remainder sum, with $r = 2m + 2$ for the lower bound and $r = 2m + 1$ for the upper
bound. -/
theorem brun_pure_twoSided_sieve (s : BoundingSieve) (hX : 0 ≤ s.totalMass) (m : ℕ) :
    let S := s.prodPrimes.primeFactors
    let W := ∏ p ∈ S, (1 - s.nu p)
    let Λ := ∑ p ∈ S, s.nu p
    s.totalMass * W
      - s.totalMass * (Λ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) * Real.exp Λ)
      - ∑ d ∈ s.prodPrimes.divisors with d.primeFactors.card ≤ 2 * m + 1, |s.rem d|
      ≤ s.siftedSum
    ∧ s.siftedSum ≤
      s.totalMass * W
      + s.totalMass * (Λ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.exp Λ)
      + ∑ d ∈ s.prodPrimes.divisors with d.primeFactors.card ≤ 2 * m, |s.rem d| := by
  intro S W Λ
  have hodd_eq : mobiusOddLowerSieveWeight m = Nat.truncatedMoebiusWeight (2 * m + 1) :=
    funext (mobiusOddLowerSieveWeight_eq_truncatedMoebiusWeight m)
  have heven_eq : mobiusEvenUpperSieveWeight m = Nat.truncatedMoebiusWeight (2 * m) :=
    funext (mobiusEvenUpperSieveWeight_eq_truncatedMoebiusWeight m)
  constructor
  · have hlow := siftedSum_ge_mainSum_sub_errSum_of_lowerMoebius s
      (mobiusOddLowerSieveWeight m) (isLowerMoebius_mobiusOddLowerSieveWeight m)
    rw [hodd_eq] at hlow
    have habs :=
      (abs_sub_le_iff.mp (abs_mainSum_truncatedMoebiusWeight_sub_prod_le s (2 * m + 1))).2
    have hmain_low :
        W - Λ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) * Real.exp Λ ≤
          s.mainSum (Nat.truncatedMoebiusWeight (2 * m + 1)) := by
      simpa [Nat.add_assoc] using (by linarith :
        W - Λ ^ (2 * m + 1 + 1) / ((2 * m + 1 + 1).factorial : ℝ) * Real.exp Λ ≤
          s.mainSum (Nat.truncatedMoebiusWeight (2 * m + 1)))
    have hmul := mul_le_mul_of_nonneg_left hmain_low hX
    have herr := errSum_truncatedMoebiusWeight_le s (2 * m + 1)
    linarith
  · have hup := s.siftedSum_le_mainSum_errSum_of_upperMoebius
      (mobiusEvenUpperSieveWeight m) (isUpperMoebius_mobiusEvenUpperSieveWeight m)
    rw [heven_eq] at hup
    have habs := (abs_sub_le_iff.mp (abs_mainSum_truncatedMoebiusWeight_sub_prod_le s (2 * m))).1
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      s.mainSum (Nat.truncatedMoebiusWeight (2 * m)) ≤
        W + Λ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.exp Λ) hX
    have herr := errSum_truncatedMoebiusWeight_le s (2 * m)
    linarith

/-! ### Section 4: Twin-Prime `BoundingSieve` and Chinese Remainder Theorem Error Bound -/

/-- The finite set of odd primes up to `⌊z⌋₊`. -/
noncomputable def oddPrimesUpTo (z : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ 2 < p)

/-- Unapplied definitional equation for `oddPrimesUpTo`. -/
theorem oddPrimesUpTo_def :
    oddPrimesUpTo = fun z : ℝ ↦ (Finset.Icc 1 ⌊z⌋₊).filter (fun p ↦ p.Prime ∧ 2 < p) := by
  rfl

/-- Membership characterization for `oddPrimesUpTo`. -/
theorem mem_oddPrimesUpTo_iff {z : ℝ} {p : ℕ} :
    p ∈ oddPrimesUpTo z ↔ 1 ≤ p ∧ p ≤ ⌊z⌋₊ ∧ p.Prime ∧ 2 < p := by
  simp [oddPrimesUpTo, and_assoc]

private lemma squarefree_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      hp.coprime_iff_not_dvd.mpr fun hdvd ↦
        hps ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).mp hdvd ▸ hq)
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs⟩

private lemma primeFactors_prod_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps]
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hne : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hs q hq).ne_zero
    rw [Nat.primeFactors_mul hp.ne_zero hne, hp.primeFactors, ih hs]
    ext q; simp

/-- Multiplicative local density for the twin-prime sieve $n(n + 2)$: $\nu(0) = 0$ and
$\nu(d) = \prod_{p \mid d} \nu(p)$ with $\nu(2) = 0$ and $\nu(p) = 2 / p$ for odd primes $p$. -/
noncomputable def twinPrimeDensity : ArithmeticFunction ℝ where
  toFun d := if d = 0 then 0 else ∏ p ∈ d.primeFactors, (if p = 2 then (0 : ℝ) else 2 / (p : ℝ))
  map_zero' := rfl

/-- Evaluation formula for `twinPrimeDensity`. -/
theorem twinPrimeDensity_apply (d : ℕ) :
    twinPrimeDensity d =
      if d = 0 then 0 else ∏ p ∈ d.primeFactors, (if p = 2 then (0 : ℝ) else 2 / (p : ℝ)) := by
  rfl

/-- `twinPrimeDensity` is a multiplicative arithmetic function. -/
theorem isMultiplicative_twinPrimeDensity : twinPrimeDensity.IsMultiplicative := by
  refine ⟨by simp [twinPrimeDensity_apply], fun {m n} hmn ↦ ?_⟩
  by_cases hm : m = 0
  · simp [hm, twinPrimeDensity_apply]
  · by_cases hn : n = 0
    · simp [hn, twinPrimeDensity_apply]
    · simp only [twinPrimeDensity_apply, hm, hn, mul_ne_zero hm hn, ↓reduceIte]
      rw [Nat.primeFactors_mul hm hn, Finset.prod_union hmn.disjoint_primeFactors]

/-- Evaluation of `twinPrimeDensity` at an odd prime $p > 2$. -/
theorem twinPrimeDensity_of_odd_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    twinPrimeDensity p = 2 / (p : ℝ) := by
  have hp2 : p ≠ 2 := by omega
  simp [twinPrimeDensity_apply, hp.ne_zero, hp.primeFactors, hp2]

/-- Canonical `BoundingSieve` instance for the twin-prime product sequence
$\{n(n + 2) : 1 \le n \le N\}$ sifted by odd primes up to $\lfloor z \rfloor$. -/
noncomputable def twinPrimeBoundingSieve (N : ℕ) (z : ℝ) : BoundingSieve where
  support := (Finset.Icc 1 N).image (fun n ↦ n * (n + 2))
  prodPrimes := ∏ p ∈ oddPrimesUpTo z, p
  prodPrimes_squarefree := squarefree_prod_of_prime fun _ hp ↦ (mem_oddPrimesUpTo_iff.mp hp).2.2.1
  weights := fun _ ↦ 1
  weights_nonneg := fun _ ↦ zero_le_one
  totalMass := (N : ℝ)
  nu := twinPrimeDensity
  nu_mult := isMultiplicative_twinPrimeDensity
  nu_pos_of_prime := by
    intro p hp hdvd
    have hpf : p ∈ (∏ q ∈ oddPrimesUpTo z, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd,
        Finset.prod_ne_zero_iff.mpr fun _ hq ↦ (mem_oddPrimesUpTo_iff.mp hq).2.2.1.ne_zero⟩
    rw [primeFactors_prod_of_prime fun _ hq ↦ (mem_oddPrimesUpTo_iff.mp hq).2.2.1] at hpf
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [twinPrimeDensity_of_odd_prime hp (mem_oddPrimesUpTo_iff.mp hpf).2.2.2]; positivity
  nu_lt_one_of_prime := by
    intro p hp hdvd
    have hpf : p ∈ (∏ q ∈ oddPrimesUpTo z, q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hdvd,
        Finset.prod_ne_zero_iff.mpr fun _ hq ↦ (mem_oddPrimesUpTo_iff.mp hq).2.2.1.ne_zero⟩
    rw [primeFactors_prod_of_prime fun _ hq ↦ (mem_oddPrimesUpTo_iff.mp hq).2.2.1] at hpf
    have h2 : 2 < p := (mem_oddPrimesUpTo_iff.mp hpf).2.2.2
    have hpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [twinPrimeDensity_of_odd_prime hp h2, div_lt_one hpos]
    exact_mod_cast h2

/-- Prime factors of `(twinPrimeBoundingSieve N z).prodPrimes` are `oddPrimesUpTo z`. -/
theorem twinPrimeBoundingSieve_primeFactors (N : ℕ) (z : ℝ) :
    (twinPrimeBoundingSieve N z).prodPrimes.primeFactors = oddPrimesUpTo z :=
  primeFactors_prod_of_prime fun _ hp ↦ (mem_oddPrimesUpTo_iff.mp hp).2.2.1

/-- Total mass of `twinPrimeBoundingSieve N z` equals `N`. -/
@[simp]
theorem twinPrimeBoundingSieve_totalMass (N : ℕ) (z : ℝ) :
    (twinPrimeBoundingSieve N z).totalMass = (N : ℝ) := by
  rfl

private lemma mul_add_two_injective : Function.Injective (fun n : ℕ ↦ n * (n + 2)) := by
  intro a b hab
  dsimp only at hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith

private def twinRoots (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r ↦ d ∣ r * (r + 2))

private lemma card_twinRoots_odd_prime {p : ℕ} (hp : p.Prime) (h2 : 2 < p) :
    (twinRoots p).card = 2 := by
  have heq : twinRoots p = {0, p - 2} := by
    ext r
    simp only [twinRoots, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hr, hdvd⟩
      rcases hp.dvd_mul.mp hdvd with hr0 | ⟨k, hk⟩
      · exact Or.inl (Nat.eq_zero_of_dvd_of_lt hr0 hr)
      · have hk1 : k = 1 := by nlinarith
        subst hk1; exact Or.inr (by omega)
    · rintro (rfl | rfl)
      · exact ⟨by omega, by simp⟩
      · exact ⟨by omega, by rw [show p - 2 + 2 = p by omega]; exact dvd_mul_left p (p - 2)⟩
  rw [heq, Finset.card_pair (by omega)]

private lemma dvd_mul_add_two_mod_iff {d n : ℕ} :
    d ∣ (n % d) * (n % d + 2) ↔ d ∣ n * (n + 2) :=
  Nat.ModEq.dvd_iff ((Nat.mod_modEq n d).mul ((Nat.mod_modEq n d).add_right 2)) dvd_rfl

private lemma card_twinRoots_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    (twinRoots (a * b)).card = (twinRoots a).card * (twinRoots b).card := by
  rw [← Finset.card_product]
  refine Finset.card_bij (fun r _ ↦ (r % a, r % b)) ?_ ?_ ?_
  · intro r hr
    simp only [twinRoots, Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_product, twinRoots, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt r ha, dvd_mul_add_two_mod_iff.mpr (dvd_trans (dvd_mul_right a b) hr.2)⟩,
      ⟨Nat.mod_lt r hb, dvd_mul_add_two_mod_iff.mpr (dvd_trans (dvd_mul_left b a) hr.2)⟩⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    simp only [Prod.mk.injEq] at heq
    simp only [twinRoots, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    have hmab : r₁ ≡ r₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp heq
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁.1, Nat.mod_eq_of_lt hr₂.1] at hmab
  · rintro ⟨r₁, r₂⟩ hmem
    simp only [Finset.mem_product, twinRoots, Finset.mem_filter, Finset.mem_range] at hmem
    let c := (Nat.chineseRemainder hcop r₁ r₂).val % (a * b)
    have hca : c % a = r₁ := by
      have h3 : c ≡ r₁ [MOD a] :=
        ((Nat.mod_modEq _ (a * b)).of_mul_right b).trans (Nat.chineseRemainder hcop r₁ r₂).2.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hmem.1.1] at h3
    have hcb : c % b = r₂ := by
      have h3 : c ≡ r₂ [MOD b] :=
        ((Nat.mod_modEq _ (a * b)).of_mul_left a).trans (Nat.chineseRemainder hcop r₁ r₂).2.2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hmem.2.1] at h3
    refine ⟨c, ?_, Prod.ext hca hcb⟩
    simp only [twinRoots, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ (Nat.mul_pos ha hb),
      hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_add_two_mod_iff.mp (hca ▸ hmem.1.2))
        (dvd_mul_add_two_mod_iff.mp (hcb ▸ hmem.2.2))⟩

private lemma card_twinRoots_prod_odd_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 2 < p) :
    (twinRoots (∏ p ∈ S, p)).card = 2 ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h1 : twinRoots 1 = {0} := by ext r; simp [twinRoots]
    simp [h1]
  | @insert p s hps ih =>
    rw [Finset.prod_insert hps, Finset.card_insert_of_notMem hps, pow_succ']
    have hp := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime ∧ 2 < q := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq ↦
      hp.1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hps ((Nat.prime_dvd_prime_iff_eq hp.1 (hs q hq).1).mp hdvd ▸ hq)
    rw [card_twinRoots_mul hp.1.pos (Finset.prod_pos fun q hq ↦ (hs q hq).1.pos) hcop,
      card_twinRoots_odd_prime hp.1 hp.2, ih hs]

private lemma card_Icc_mod_eq_bounds (N d r : ℕ) (hd : 0 < d) (hr : r < d) :
    N / d ≤ ((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card ∧
      ((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card ≤ N / d + 1 := by
  by_cases hr0 : r = 0
  · subst hr0
    have heq :
        ((Finset.Icc 1 N).filter (fun n ↦ n % d = 0)) =
          (Finset.Icc 1 (N / d)).image (fun k ↦ k * d) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨h1, hN⟩, hmod⟩
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
        exact ⟨n / d, ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd, Nat.div_le_div_right hN⟩,
          Nat.div_mul_cancel hdvd⟩
      · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
        exact ⟨⟨by nlinarith, (Nat.mul_le_mul_right d hkN).trans (Nat.div_mul_le_self N d)⟩,
          Nat.mul_mod_left k d⟩
    rw [heq, Finset.card_image_of_injective _ (mul_left_injective₀ hd.ne'), Nat.card_Icc]
    simp
  · let M := if r ≤ N % d then N / d + 1 else N / d
    have heq :
        ((Finset.Icc 1 N).filter (fun n ↦ n % d = r)) =
          (Finset.range M).image (fun k ↦ k * d + r) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, hN⟩, hmod⟩
        refine ⟨n / d, ?_, by have := Nat.div_add_mod n d; rw [mul_comm, hmod] at this; exact this⟩
        have hdiv := Nat.div_add_mod n d
        have hdivN := Nat.div_add_mod N d
        dsimp only [M]; split_ifs with hrm
        · exact Nat.lt_succ_of_le (Nat.div_le_div_right hN)
        · by_contra hge
          have hle : N / d ≤ n / d := le_of_not_gt hge
          rw [hmod] at hdiv
          nlinarith
      · rintro ⟨k, hk, rfl⟩
        have hdivN := Nat.div_add_mod N d
        refine ⟨⟨by omega, ?_⟩, by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]⟩
        dsimp only [M] at hk; split_ifs at hk with hrm
        · have : k ≤ N / d := by omega
          nlinarith
        · have : k + 1 ≤ N / d := by omega
          have : k * d + d ≤ d * (N / d) := by nlinarith
          omega
    have hinj : Function.Injective (fun k : ℕ ↦ k * d + r) := fun k₁ k₂ h ↦
      mul_left_injective₀ hd.ne' (by change k₁ * d = k₂ * d; dsimp only at h; omega)
    rw [heq, Finset.card_image_of_injective _ hinj, Finset.card_range]
    dsimp only [M]; split_ifs <;> omega

/-- Chinese Remainder Theorem remainder bound for the twin-prime `BoundingSieve`: for every
divisor `d ∣ (twinPrimeBoundingSieve N z).prodPrimes`, $|R_d| \le 2^{\omega(d)}$. -/
theorem twinPrimeBoundingSieve_rem_abs_le (N : ℕ) (z : ℝ) {d : ℕ}
    (hd : d ∣ (twinPrimeBoundingSieve N z).prodPrimes) :
    |(twinPrimeBoundingSieve N z).rem d| ≤ (2 : ℝ) ^ d.primeFactors.card := by
  have hd_sq : Squarefree d := (twinPrimeBoundingSieve N z).squarefree_of_dvd_prodPrimes hd
  have hd_ne : d ≠ 0 := hd_sq.ne_zero
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_ne
  have hd_sub : d.primeFactors ⊆ oddPrimesUpTo z := by
    rw [← twinPrimeBoundingSieve_primeFactors N z]
    exact Nat.primeFactors_mono hd (twinPrimeBoundingSieve N z).prodPrimes_ne_zero
  have hd_odd : ∀ p ∈ d.primeFactors, p.Prime ∧ 2 < p := fun _ hp ↦
    ⟨(mem_oddPrimesUpTo_iff.mp (hd_sub hp)).2.2.1, (mem_oddPrimesUpTo_iff.mp (hd_sub hp)).2.2.2⟩
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
  have hcard_R : (twinRoots d).card = 2 ^ d.primeFactors.card := by
    conv_lhs => rw [← hprod_d]
    exact card_twinRoots_prod_odd_primes hd_odd
  have hnu_d : (twinPrimeBoundingSieve N z).nu d = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
    change twinPrimeDensity d = _
    rw [twinPrimeDensity_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hd_ne)]
    calc
      (∏ p ∈ d.primeFactors, if p = 2 then (0 : ℝ) else 2 / (p : ℝ)) =
          ∏ p ∈ d.primeFactors, (2 : ℝ) / (p : ℝ) :=
        Finset.prod_congr rfl fun p hp ↦ by have := (hd_odd p hp).2; simp [show p ≠ 2 by omega]
      _ = (∏ _p ∈ d.primeFactors, (2 : ℝ)) / (∏ p ∈ d.primeFactors, (p : ℝ)) := by
        rw [Finset.prod_div_distrib]
      _ = (2 : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        rw [Finset.prod_const, ← Nat.cast_prod, hprod_d]
  have hmult :
      (twinPrimeBoundingSieve N z).multSum d =
        ∑ r ∈ twinRoots d, (((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card : ℝ) := by
    rw [BoundingSieve.multSum]
    change (∑ m ∈ (Finset.Icc 1 N).image (fun n ↦ n * (n + 2)),
      if d ∣ m then (1 : ℝ) else 0) = _
    rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_add_two_injective h), Finset.sum_boole]
    have hpart :
        ((Finset.Icc 1 N).filter (fun n ↦ d ∣ n * (n + 2))) =
          (twinRoots d).biUnion (fun r ↦ (Finset.Icc 1 N).filter (fun n ↦ n % d = r)) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, twinRoots, Finset.mem_range]
      exact ⟨fun ⟨hn, hdvd⟩ ↦ ⟨n % d, ⟨Nat.mod_lt n hd_pos, dvd_mul_add_two_mod_iff.mpr hdvd⟩,
        hn, rfl⟩, fun ⟨_, ⟨_, h⟩, hn, hr⟩ ↦ ⟨hn, dvd_mul_add_two_mod_iff.mp (hr ▸ h)⟩⟩
    rw [hpart, Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))]
    push_cast; rfl
  have hmain :
      (twinPrimeBoundingSieve N z).nu d * (twinPrimeBoundingSieve N z).totalMass =
        ∑ _r ∈ twinRoots d, (N : ℝ) / (d : ℝ) := by
    rw [hnu_d, twinPrimeBoundingSieve_totalMass, Finset.sum_const, nsmul_eq_mul, hcard_R]
    push_cast; ring
  rw [BoundingSieve.rem, hmult, hmain, ← Finset.sum_sub_distrib]
  calc
    |∑ r ∈ twinRoots d,
        ((((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ))| ≤
        ∑ r ∈ twinRoots d,
          |(((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card : ℝ) - (N : ℝ) / (d : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _r ∈ twinRoots d, (1 : ℝ) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      have hbnd :=
        card_Icc_mod_eq_bounds N d r hd_pos (Finset.mem_range.mp (Finset.mem_filter.mp hr).1)
      have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hq_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_posR]; exact_mod_cast Nat.div_mul_le_self N d
      have hq_ge : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd_posR]
        have hlt : N < (N / d + 1) * d := by
          have := Nat.div_add_mod N d; have := Nat.mod_lt N hd_pos; nlinarith
        have hle : (N : ℝ) ≤ (((N / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast le_of_lt hlt
        push_cast at hle; linarith
      have hc_lo : ((N / d : ℕ) : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card : ℝ) := by exact_mod_cast hbnd.1
      have hc_hi : (((Finset.Icc 1 N).filter (fun n ↦ n % d = r)).card : ℝ) ≤
          ((N / d : ℕ) : ℝ) + 1 := by exact_mod_cast hbnd.2
      rw [abs_le]; constructor <;> linarith
    _ = (2 : ℝ) ^ d.primeFactors.card := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard_R]; push_cast; rfl

/-- Non-vacuity witness for `twinPrimeBoundingSieve`: for $N = 12$ and $z = 5$, the twin pair
$(11, 13)$ survives sifting by the odd primes $\{3, 5\}$, yielding a strictly positive sifted
sum. -/
theorem twinPrimeBoundingSieve_siftedSum_pos_witness :
    0 < (twinPrimeBoundingSieve 12 5).siftedSum := by
  rw [BoundingSieve.siftedSum]
  refine Finset.sum_pos' (fun d _ ↦ by split_ifs; exacts [zero_le_one, le_rfl]) ?_
  refine ⟨11 * (11 + 2), Finset.mem_image.mpr ⟨11, by decide, rfl⟩, ?_⟩
  have hcop : Nat.Coprime (twinPrimeBoundingSieve 12 5).prodPrimes (11 * (11 + 2)) := by
    change Nat.Coprime (∏ p ∈ oddPrimesUpTo 5, p) (11 * 13)
    refine Nat.Coprime.prod_left fun p hp ↦ ?_
    have hmem := mem_oddPrimesUpTo_iff.mp hp
    have hp5 : p ≤ 5 := by
      have hf : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
      omega
    have h11 : Nat.Coprime p 11 := hmem.2.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hmem.2.2.1 (by decide : Nat.Prime 11)).mp hdvd; omega
    have h13 : Nat.Coprime p 13 := hmem.2.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have := (Nat.prime_dvd_prime_iff_eq hmem.2.2.1 (by decide : Nat.Prime 13)).mp hdvd; omega
    exact h11.mul_right h13
  change 0 < if (twinPrimeBoundingSieve 12 5).prodPrimes.Coprime (11 * (11 + 2)) then (1 : ℝ) else 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcop h]
  exact one_pos

/-! ### Section 5: Brun's Twin-Prime Upper Bound and Convergence of Reciprocal Twin Primes -/

private lemma sum_range_pow_le_pow_of_two_le {a : ℝ} (ha : 2 ≤ a) (n : ℕ) :
    (∑ j ∈ Finset.range n, a ^ j) ≤ a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    nlinarith [pow_nonneg (by linarith : 0 ≤ a) n]

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
  (Finset.single_le_sum (f := fun j ↦ (k : ℝ) ^ j / (j.factorial : ℝ))
    (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1))

private lemma card_lowerTwinPrime_le_floor_add_siftedSum (x z : ℝ) :
    (((Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime).card : ℝ) ≤
      (⌊z⌋₊ : ℝ) + (twinPrimeBoundingSieve ⌊x⌋₊ z).siftedSum := by
  let A := (Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime
  let A_small := A.filter (fun p ↦ p ≤ ⌊z⌋₊)
  let A_large := A.filter (fun p ↦ ¬ p ≤ ⌊z⌋₊)
  have hdisj : Disjoint A_small A_large := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hsplit : A.card = A_small.card + A_large.card := by
    rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]
  have hsmall : A_small.card ≤ ⌊z⌋₊ := by
    calc
      A_small.card ≤ (Finset.Icc 1 ⌊z⌋₊).card := Finset.card_le_card fun p hp ↦ by
        simp only [A_small, A, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.1.1.1, hp.2⟩
      _ = ⌊z⌋₊ := by simp
  have hlarge : (A_large.card : ℝ) ≤ (twinPrimeBoundingSieve ⌊x⌋₊ z).siftedSum := by
    rw [BoundingSieve.siftedSum]
    change (A_large.card : ℝ) ≤
      ∑ m ∈ (Finset.Icc 1 ⌊x⌋₊).image (fun n ↦ n * (n + 2)),
        if Nat.Coprime (∏ q ∈ oddPrimesUpTo z, q) m then (1 : ℝ) else 0
    rw [Finset.sum_image (fun _ _ _ _ h ↦ mul_add_two_injective h), Finset.sum_boole]
    have hsub : A_large ⊆
        (Finset.Icc 1 ⌊x⌋₊).filter
          (fun n ↦ Nat.Coprime (∏ q ∈ oddPrimesUpTo z, q) (n * (n + 2))) := by
      intro p hp
      simp only [A_large, A, Finset.mem_filter, Finset.mem_Icc, not_le] at hp ⊢
      refine ⟨hp.1.1, Nat.Coprime.prod_left fun q hq ↦ ?_⟩
      have htwin := PaperLib.Nat.isLowerTwinPrime_iff.mp hp.1.2
      have hqmem := mem_oddPrimesUpTo_iff.mp hq
      have hqp : Nat.Coprime q p := hqmem.2.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hqmem.2.2.1 htwin.1).mp hdvd; omega
      have hqp2 : Nat.Coprime q (p + 2) := hqmem.2.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have := (Nat.prime_dvd_prime_iff_eq hqmem.2.2.1 htwin.2).mp hdvd; omega
      exact hqp.mul_right hqp2
    exact_mod_cast Finset.card_le_card hsub
  have hsplitR : (A.card : ℝ) = (A_small.card : ℝ) + (A_large.card : ℝ) := by exact_mod_cast hsplit
  have hsmallR : (A_small.card : ℝ) ≤ (⌊z⌋₊ : ℝ) := by exact_mod_cast hsmall
  linarith

private lemma oddPrimesUpTo_prod_eq_mertensGenProd (z : ℝ) :
    (∏ p ∈ oddPrimesUpTo z, (1 - twinPrimeDensity p)) = EulerProduct.mertensGenProd 2 z := by
  rw [EulerProduct.mertensGenProd_apply]
  have hset :
      oddPrimesUpTo z = (Finset.Icc 1 ⌊z⌋₊).filter (fun p : ℕ ↦ p.Prime ∧ (2 : ℝ) < (p : ℝ)) := by
    ext p; simp [oddPrimesUpTo]
  rw [hset]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hpm := Finset.mem_filter.mp hp
  rw [twinPrimeDensity_of_odd_prime hpm.2.1 (by exact_mod_cast hpm.2.2)]

private lemma oddPrimesUpTo_sum_le_two_mul_mertensSecondSum (z : ℝ) :
    (∑ p ∈ oddPrimesUpTo z, twinPrimeDensity p) ≤ 2 * EulerProduct.mertensSecondSum z := by
  rw [EulerProduct.mertensSecondSum_eq, Finset.mul_sum]
  calc
    (∑ p ∈ oddPrimesUpTo z, twinPrimeDensity p) =
        ∑ p ∈ oddPrimesUpTo z, 2 * (1 / (p : ℝ)) :=
      Finset.sum_congr rfl fun p hp ↦ by
        have hpm := mem_oddPrimesUpTo_iff.mp hp
        rw [twinPrimeDensity_of_odd_prime hpm.2.2.1 hpm.2.2.2]; ring
    _ ≤ ∑ p ∈ Nat.primesLE ⌊z⌋₊, 2 * (1 / (p : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hp ↦ by
        have hpm := mem_oddPrimesUpTo_iff.mp hp; exact Nat.mem_primesLE.mpr ⟨hpm.2.1, hpm.2.2.1⟩)
        (fun _ _ _ ↦ by positivity)

private lemma twinPrime_rem_sum_bound (N : ℕ) {z : ℝ} (hz : 1 ≤ z) (m : ℕ) :
    (∑ d ∈ (twinPrimeBoundingSieve N z).prodPrimes.divisors with d.primeFactors.card ≤ 2 * m,
      |(twinPrimeBoundingSieve N z).rem d|) ≤ (2 * z) ^ (2 * m + 1) := by
  let P := (twinPrimeBoundingSieve N z).prodPrimes
  let S := oddPrimesUpTo z
  have hS_pf : P.primeFactors = S := twinPrimeBoundingSieve_primeFactors N z
  have hP_sq : Squarefree P := (twinPrimeBoundingSieve N z).prodPrimes_squarefree
  have hstep1 :
      (∑ d ∈ P.divisors with d.primeFactors.card ≤ 2 * m,
          |(twinPrimeBoundingSieve N z).rem d|) ≤
        ∑ d ∈ P.divisors with d.primeFactors.card ≤ 2 * m, (2 : ℝ) ^ d.primeFactors.card :=
    Finset.sum_le_sum fun _ hd ↦
      twinPrimeBoundingSieve_rem_abs_le N z (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
  have hbij :
      (∑ d ∈ P.divisors with d.primeFactors.card ≤ 2 * m, (2 : ℝ) ^ d.primeFactors.card) =
        ∑ A ∈ S.powerset with A.card ≤ 2 * m, (2 : ℝ) ^ A.card := by
    refine Finset.sum_bij (fun d _ ↦ d.primeFactors) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro d hd
      rw [Finset.mem_filter] at hd ⊢
      rw [Finset.mem_powerset, ← hS_pf]
      exact ⟨Nat.primeFactors_mono (Nat.mem_divisors.mp hd.1).1 hP_sq.ne_zero, hd.2⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      have hd₁' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₁).1).1
      have hd₂' := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd₂).1).1
      rw [← Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hd₁' hP_sq),
        ← Nat.prod_primeFactors_of_squarefree (Squarefree.squarefree_of_dvd hd₂' hP_sq), heq]
    · intro A hA
      rw [Finset.mem_filter, Finset.mem_powerset] at hA
      have hAp : ∀ p ∈ A, p.Prime := fun _ hp ↦ (mem_oddPrimesUpTo_iff.mp (hA.1 hp)).2.2.1
      refine ⟨∏ p ∈ A, p, ?_, primeFactors_prod_of_prime hAp⟩
      rw [Finset.mem_filter, Nat.mem_divisors, primeFactors_prod_of_prime hAp]
      exact ⟨⟨Finset.prod_dvd_prod_of_subset A S (fun p ↦ p) hA.1, hP_sq.ne_zero⟩, hA.2⟩
  have hfiber :
      (S.powerset.filter (fun A ↦ A.card ≤ 2 * m)) =
        (Finset.range (2 * m + 1)).biUnion (fun j ↦ S.powersetCard j) := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun ⟨hs, hl⟩ ↦ ⟨A.card, hl, hs, rfl⟩, fun ⟨_, hj, hs, he⟩ ↦ ⟨hs, he ▸ hj⟩⟩
  have hScard : (S.card : ℝ) ≤ z := by
    have h1 : S.card ≤ ⌊z⌋₊ :=
      (Finset.card_filter_le _ _).trans_eq (by simp : (Finset.Icc 1 ⌊z⌋₊).card = ⌊z⌋₊)
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
  calc
    (∑ d ∈ P.divisors with d.primeFactors.card ≤ 2 * m,
        |(twinPrimeBoundingSieve N z).rem d|) ≤
        ∑ A ∈ S.powerset with A.card ≤ 2 * m, (2 : ℝ) ^ A.card := hbij ▸ hstep1
    _ = ∑ j ∈ Finset.range (2 * m + 1), ∑ A ∈ S.powersetCard j, (2 : ℝ) ^ A.card := by
      rw [hfiber, Finset.sum_biUnion (powersetCard_pairwiseDisjoint S _)]
    _ = ∑ j ∈ Finset.range (2 * m + 1), (S.card.choose j : ℝ) * (2 : ℝ) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_congr rfl fun A hA ↦ by rw [(Finset.mem_powersetCard.mp hA).2],
        Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    _ ≤ ∑ j ∈ Finset.range (2 * m + 1), (2 * z) ^ j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hch : (S.card.choose j : ℝ) ≤ (S.card : ℝ) ^ j :=
        (Nat.choose_le_pow_div j S.card).trans
          (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j))
      calc
        (S.card.choose j : ℝ) * (2 : ℝ) ^ j ≤ z ^ j * (2 : ℝ) ^ j :=
          mul_le_mul_of_nonneg_right
            (hch.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard j)) (by positivity)
        _ = (2 * z) ^ j := by rw [mul_pow, mul_comm]
    _ ≤ (2 * z) ^ (2 * m + 1) := sum_range_pow_le_pow_of_two_le (by linarith) (2 * m + 1)

private lemma brun_tail_bound {L Λ logx : ℝ} {k : ℕ} (hL : 0 < L) (hΛ_nonneg : 0 ≤ Λ)
    (hΛ : Λ ≤ (5 / 2 : ℝ) * L) (hk : 16 * L ≤ (k : ℝ))
    (hexpL : Real.exp L = logx) :
    Λ ^ k / (k.factorial : ℝ) * Real.exp Λ ≤ 1 / logx ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hfac : Λ ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * Λ / (k : ℝ)) ^ k := by
    have hrew : Λ ^ k / (k.factorial : ℝ) =
        (Λ / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) := by rw [div_pow]; field_simp
    rw [hrew]
    calc
      (Λ / (k : ℝ)) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤
          (Λ / (k : ℝ)) ^ k * Real.exp (k : ℝ) :=
        mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp k) (by positivity)
      _ = (Real.exp 1 * Λ / (k : ℝ)) ^ k := by
        rw [show (k : ℝ) = (k : ℝ) * 1 by ring, Real.exp_nat_mul, ← mul_pow]; congr 1; ring
  have hbase : Real.exp 1 * Λ / (k : ℝ) ≤ 1 / 2 := by
    have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    rw [div_le_iff₀ hk_pos]; nlinarith
  have hhalf : (1 / 2 : ℝ) ^ k ≤ Real.exp (-(8 * L)) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := calc
      (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
      _ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) Nat.exp_half_le_two
      _ = Real.exp (-(1 / 2 : ℝ)) := (Real.exp_neg _).symm
    calc
      (1 / 2 : ℝ) ^ k ≤ (Real.exp (-(1 / 2 : ℝ))) ^ k := pow_le_pow_left₀ (by norm_num) h1 k
      _ = Real.exp ((k : ℝ) * -(1 / 2 : ℝ)) := (Real.exp_nat_mul _ k).symm
      _ ≤ Real.exp (-(8 * L)) := Real.exp_le_exp.mpr (by linarith)
  calc
    Λ ^ k / (k.factorial : ℝ) * Real.exp Λ ≤ Real.exp (-(8 * L)) * Real.exp (3 * L) :=
      mul_le_mul (hfac.trans ((pow_le_pow_left₀ (by positivity) hbase k).trans hhalf))
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(5 * L)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-(2 * L)) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / logx ^ 2 := by
      rw [show -(2 * L) = -((2 : ℕ) * L) by push_cast; ring, Real.exp_neg, Real.exp_nat_mul,
        hexpL, one_div]

private lemma brun_rem_rpow_bound {x L : ℝ} {m : ℕ} (hx : 1 ≤ x) (hL : 10 ≤ L)
    (hz : 2 ≤ x ^ (1 / (40 * L))) (hm : (m : ℝ) < 8 * L + 1) :
    (2 * x ^ (1 / (40 * L))) ^ (2 * m + 1) ≤ x ^ (9 / 10 : ℝ) := by
  set z : ℝ := x ^ (1 / (40 * L))
  have hx_pos : 0 < x := by linarith
  have h2z : 2 * z ≤ z ^ 2 := by nlinarith
  have hexp_le : ((4 * m + 2 : ℕ) : ℝ) ≤ 36 * L := by push_cast; linarith
  calc
    (2 * z) ^ (2 * m + 1) ≤ (z ^ 2) ^ (2 * m + 1) := pow_le_pow_left₀ (by positivity) h2z _
    _ = z ^ (4 * m + 2) := by rw [← pow_mul]; congr 1; ring
    _ = z ^ ((4 * m + 2 : ℕ) : ℝ) := (Real.rpow_natCast z _).symm
    _ ≤ z ^ (36 * L) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_le
    _ = x ^ (9 / 10 : ℝ) := by
      dsimp only [z]; rw [← Real.rpow_mul hx_pos.le]; congr 1
      have hL0 : L ≠ 0 := by linarith
      field_simp [hL0]; norm_num

private lemma eventually_brun_twinPrimes_large :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      (((Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime).card : ℝ) ≤
        C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hMertens⟩ :=
    EulerProduct.exists_abs_mertensGenProd_mul_rpow_log_sub_le (by norm_num : (0 : ℝ) < 2)
  let A₁ : ℝ := (EulerProduct.mertensGenConst 2) ^ (2 : ℝ) + C₁
  have hA₁_pos : 0 < A₁ := by
    have := Real.rpow_pos_of_pos (EulerProduct.mertensGenConst_pos 2) 2; linarith
  refine ⟨1600 * A₁ + 3, by positivity, ?_⟩
  have hL_top : Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  have hlog_z_top :
      Tendsto (fun x : ℝ ↦ Real.log x / (40 * Real.log (Real.log x))) atTop atTop := by
    have hlog_div : Tendsto (fun x : ℝ ↦ Real.log (Real.log x) / Real.log x) atTop (nhds 0) :=
      (by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero :
        Tendsto (fun t : ℝ ↦ Real.log t / t) atTop (nhds 0)).comp Real.tendsto_log_atTop
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log (Real.log x) / Real.log x := by
      filter_upwards [hL_top.eventually_gt_atTop 1,
        Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hL hlog; positivity
    have hconst := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 40)
      (Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlog_div hpos))
    refine hconst.congr' ?_
    filter_upwards [hL_top.eventually_gt_atTop 1,
      Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hL hlog
    rw [Pi.inv_apply]; field_simp
  have hpow_log : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x ^ (1 / 10 : ℝ)) atTop (nhds 0) := by
    have h0 := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).tendsto_div_nhds_zero
    have hsq := h0.pow 2
    rw [zero_pow two_ne_zero] at hsq
    refine hsq.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 20 : ℝ)) 2, ← Real.rpow_mul hx.le]; norm_num
  filter_upwards [hL_top.eventually_ge_atTop
      (max 10 (4 * (EulerProduct.meisselMertensConstant + 15))),
    Filter.eventually_ge_atTop (Real.exp (Real.exp 2)),
    hlog_z_top.eventually_ge_atTop 2,
    hpow_log.eventually (ge_mem_nhds one_pos)] with x hL hxe hlogz hpow
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (Real.exp 2), Real.exp_pos 2]) hxe
  have hlogx_ge : Real.exp 2 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxe; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 2) hlogx_ge
  let L : ℝ := Real.log (Real.log x)
  have hL10 : 10 ≤ L := le_trans (le_max_left _ _) hL
  let z : ℝ := x ^ (1 / (40 * L))
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hx_pos _
  have hlogz_eq : Real.log z = Real.log x / (40 * L) := by rw [Real.log_rpow hx_pos]; ring
  have hlogz_ge2 : 2 ≤ Real.log z := hlogz_eq ▸ hlogz
  have hz_ge2 : 2 ≤ z := by
    have h1 : Real.exp 2 ≤ z := by
      have := Real.exp_le_exp.mpr hlogz_ge2; rwa [Real.exp_log hz_pos] at this
    linarith [Real.add_one_le_exp (2 : ℝ)]
  let m : ℕ := ⌈8 * L⌉₊
  let s : BoundingSieve := twinPrimeBoundingSieve ⌊x⌋₊ z
  have hsieve := (brun_pure_twoSided_sieve s (Nat.cast_nonneg _) m).2
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
  have hS_eq : s.prodPrimes.primeFactors = oddPrimesUpTo z :=
    twinPrimeBoundingSieve_primeFactors ⌊x⌋₊ z
  have hL2_ge : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hterm1 :
      (⌊x⌋₊ : ℝ) * (∏ p ∈ s.prodPrimes.primeFactors, (1 - s.nu p)) ≤
        (1600 * A₁) * x * L ^ 2 / (Real.log x) ^ 2 := by
    rw [hS_eq]
    change (⌊x⌋₊ : ℝ) * (∏ p ∈ oddPrimesUpTo z, (1 - twinPrimeDensity p)) ≤ _
    rw [oddPrimesUpTo_prod_eq_mertensGenProd]
    have hW_le : EulerProduct.mertensGenProd 2 z ≤ A₁ / (Real.log z) ^ 2 := by
      have h1 := (abs_sub_le_iff.mp (hMertens z hz_ge2)).1
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : C₁ / Real.log z ≤ C₁ := by rw [div_le_iff₀ (by linarith)]; nlinarith
      rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]; dsimp only [A₁]; linarith
    calc
      (⌊x⌋₊ : ℝ) * EulerProduct.mertensGenProd 2 z ≤ x * (A₁ / (Real.log z) ^ 2) :=
        mul_le_mul hfloor_le hW_le (EulerProduct.mertensGenProd_pos 2 z).le hx_pos.le
      _ = (1600 * A₁) * x * L ^ 2 / (Real.log x) ^ 2 := by rw [hlogz_eq]; field_simp; ring
  let Λ : ℝ := ∑ p ∈ s.prodPrimes.primeFactors, s.nu p
  have hΛ_le : Λ ≤ (5 / 2 : ℝ) * L := by
    have h1 : Λ ≤ 2 * EulerProduct.mertensSecondSum z := by
      dsimp only [Λ]; rw [hS_eq]; exact oddPrimesUpTo_sum_le_two_mul_mertensSecondSum z
    have hMM := (abs_sub_le_iff.mp
      (EulerProduct.abs_mertensSecondSum_sub_log_log_sub_meisselMertensConstant_le hz_ge2)).1
    have h15 : 15 / Real.log z ≤ 15 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hllz : Real.log (Real.log z) ≤ L :=
      Real.log_le_log (by linarith) (hlogz_eq ▸ div_le_self hlogx_pos.le (by linarith))
    have hc : 4 * (EulerProduct.meisselMertensConstant + 15) ≤ L := le_trans (le_max_right _ _) hL
    linarith
  have hterm2 :
      (⌊x⌋₊ : ℝ) * (Λ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.exp Λ) ≤
        x * L ^ 2 / (Real.log x) ^ 2 := by
    have hΛ_nn : 0 ≤ Λ := Finset.sum_nonneg fun p hp ↦
      (s.nu_pos_of_prime p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).le
    have hk_ge : 16 * L ≤ ((2 * m + 1 : ℕ) : ℝ) := by
      push_cast; linarith [Nat.le_ceil (8 * L)]
    have htail := brun_tail_bound (by linarith) hΛ_nn hΛ_le hk_ge (Real.exp_log hlogx_pos)
    calc
      (⌊x⌋₊ : ℝ) * (Λ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) * Real.exp Λ) ≤
          x * (1 / (Real.log x) ^ 2) := mul_le_mul hfloor_le htail (by positivity) hx_pos.le
      _ ≤ x * (L ^ 2 / (Real.log x) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL2_ge (sq_nonneg _)) hx_pos.le
      _ = x * L ^ 2 / (Real.log x) ^ 2 := by ring
  have hx910_le : x ^ (9 / 10 : ℝ) ≤ x * L ^ 2 / (Real.log x) ^ 2 := by
    have h1 : (Real.log x) ^ 2 ≤ x ^ (1 / 10 : ℝ) := by
      rwa [div_le_one (Real.rpow_pos_of_pos hx_pos _)] at hpow
    have h2 : x ^ (9 / 10 : ℝ) * (Real.log x) ^ 2 ≤ x := by
      calc
        x ^ (9 / 10 : ℝ) * (Real.log x) ^ 2 ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le _)
        _ = x := by rw [← Real.rpow_add hx_pos]; norm_num
    rw [le_div_iff₀ (sq_pos_of_pos hlogx_pos)]; nlinarith
  have hterm3 :
      (∑ d ∈ s.prodPrimes.divisors with d.primeFactors.card ≤ 2 * m, |s.rem d|) ≤
        x * L ^ 2 / (Real.log x) ^ 2 :=
    (twinPrime_rem_sum_bound ⌊x⌋₊ (by linarith) m).trans
      ((brun_rem_rpow_bound hx1 hL10 hz_ge2 (Nat.ceil_lt_add_one (by positivity))).trans hx910_le)
  have hterm4 : (⌊z⌋₊ : ℝ) ≤ x * L ^ 2 / (Real.log x) ^ 2 := by
    have hz_le : z ≤ x ^ (9 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1
      (by rw [div_le_iff₀ (by linarith)]; linarith)
    exact (Nat.floor_le hz_pos.le).trans (hz_le.trans hx910_le)
  have hcard_le := card_lowerTwinPrime_le_floor_add_siftedSum x z
  have htot : s.totalMass = (⌊x⌋₊ : ℝ) := rfl
  rw [htot] at hsieve
  have hsum :
      (((Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime).card : ℝ) ≤
        (1600 * A₁) * x * L ^ 2 / (Real.log x) ^ 2 +
          3 * (x * L ^ 2 / (Real.log x) ^ 2) := by linarith
  exact hsum.trans_eq (by dsimp only [L]; ring)

/-- Brun's upper bound for twin primes: there exists an absolute constant $C > 0$ such that for
all $x \ge e^{e^2}$,
$$
  \#\{1 \le p \le x : p \text{ and } p + 2 \text{ are prime}\} \le
    C \frac{x (\log \log x)^2}{(\log x)^2}.
$$ -/
theorem brun_pure_twinPrimes_upper_bound :
    ∃ C > 0, ∀ x : ℝ, Real.exp (Real.exp 2) ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime).card : ℝ) ≤
        C * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hev⟩ := eventually_brun_twinPrimes_large
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.mp hev
  let X₀ : ℝ := max X₁ (Real.exp (Real.exp 2))
  have hlogX₀_pos : 0 < Real.log X₀ := by
    have h := Real.log_le_log (Real.exp_pos _) (le_max_right X₁ (Real.exp (Real.exp 2)))
    rw [Real.log_exp] at h; exact lt_of_lt_of_le (Real.exp_pos 2) h
  let C_compact : ℝ := (Real.log X₀) ^ 2 / 4
  refine ⟨max C₀ C_compact, lt_max_of_lt_left hC₀_pos, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hnonneg : 0 ≤ x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by positivity
  by_cases hbig : X₀ ≤ x
  · have hbnd := hX₁ x (le_trans (le_max_left _ _) hbig)
    have hmul := mul_le_mul_of_nonneg_right (le_max_left C₀ C_compact) hnonneg
    have h1 : C₀ * (x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) =
        C₀ * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by ring
    have h2 : max C₀ C_compact * (x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) =
        max C₀ C_compact * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by ring
    linarith
  · have hx_le : x ≤ X₀ := le_of_not_ge hbig
    have hlogx_ge : Real.exp 2 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 2) hlogx_ge
    have hL_ge : 2 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 2) hlogx_ge; rwa [Real.log_exp] at this
    have hcard_le_x :
        (((Finset.Icc 1 ⌊x⌋₊).filter PaperLib.Nat.IsLowerTwinPrime).card : ℝ) ≤ x :=
      le_trans (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by simp))
        (Nat.floor_le hx_pos.le)
    have hratio : 1 ≤ C_compact * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by
      dsimp only [C_compact]
      rw [one_le_div (sq_pos_of_pos hlogx_pos)]
      have hsq1 : (Real.log x) ^ 2 ≤ (Real.log X₀) ^ 2 :=
        sq_le_sq' (by linarith) (Real.log_le_log hx_pos hx_le)
      have hsq2 : (4 : ℝ) ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
      nlinarith
    have hmul1 : x ≤ C_compact * (x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) :=
      calc
        x = x * 1 := (mul_one x).symm
        _ ≤ x * (C_compact * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hratio hx_pos.le
        _ = C_compact * (x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) := by ring
    have hmul2 := mul_le_mul_of_nonneg_right (le_max_right C₀ C_compact) hnonneg
    have h2 : max C₀ C_compact * (x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) =
        max C₀ C_compact * x * (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 := by ring
    linarith

private lemma summable_inv_lowerTwinPrime :
    Summable (fun p : ℕ ↦ if PaperLib.Nat.IsLowerTwinPrime p then 1 / (p : ℝ) else 0) := by
  let f : ℕ → ℝ := fun p ↦ if PaperLib.Nat.IsLowerTwinPrime p then 1 / (p : ℝ) else 0
  have hf_nonneg : ∀ p : ℕ, 0 ≤ f p := fun p ↦ by dsimp only [f]; split_ifs <;> positivity
  obtain ⟨C, hC_pos, hbrun⟩ := brun_pure_twinPrimes_upper_bound
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_ge_atTop
      (Real.exp (Real.exp 2)))
  have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_log (Real.exp_pos _) Nat.exp_half_le_two; rwa [Real.log_exp] at this
  have hlog2_hi : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      (by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1)
    rwa [Real.log_exp] at this
  have hblock :
      ∀ k : ℕ, K₀ ≤ k →
        (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) ≤
          128 * C * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    intro k hk
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hx_ge : Real.exp (Real.exp 2) ≤ (2 : ℝ) ^ (k + 1) := hK₀ (k + 1) (by omega)
    have hsum_le :
        (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) ≤
          (((Finset.Icc 1 (2 ^ (k + 1))).filter
            PaperLib.Nat.IsLowerTwinPrime).card : ℝ) / (2 : ℝ) ^ k := by
      calc
        (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) =
            ∑ p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter PaperLib.Nat.IsLowerTwinPrime,
              1 / (p : ℝ) := by
          rw [Finset.sum_filter]
        _ ≤ ∑ _p ∈ (Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter PaperLib.Nat.IsLowerTwinPrime,
              1 / (2 : ℝ) ^ k :=
          Finset.sum_le_sum fun p hp ↦
            one_div_le_one_div_of_le h2k_pos
              (by exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).1)
        _ = (((Finset.Ico (2 ^ k) (2 ^ (k + 1))).filter
              PaperLib.Nat.IsLowerTwinPrime).card : ℝ) / (2 : ℝ) ^ k := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
        _ ≤ (((Finset.Icc 1 (2 ^ (k + 1))).filter
              PaperLib.Nat.IsLowerTwinPrime).card : ℝ) / (2 : ℝ) ^ k := by
          refine div_le_div_of_nonneg_right ?_ h2k_pos.le
          exact_mod_cast Finset.card_le_card fun p hp ↦ by
            rw [Finset.mem_filter, Finset.mem_Ico] at hp
            rw [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨⟨le_trans (Nat.one_le_pow k 2 (by norm_num)) hp.1.1, le_of_lt hp.1.2⟩, hp.2⟩
    have hbrun_k := hbrun ((2 : ℝ) ^ (k + 1)) hx_ge
    have hfl : ⌊(2 : ℝ) ^ (k + 1)⌋₊ = 2 ^ (k + 1) := by
      rw [show (2 : ℝ) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
    rw [hfl] at hbrun_k
    have hlog_eq : Real.log ((2 : ℝ) ^ (k + 1)) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlog_ge : Real.exp 2 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_le_log (Real.exp_pos _) hx_ge; rwa [Real.log_exp, hlog_eq] at this
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hloglog_le : Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤
        4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (lt_of_lt_of_le (Real.exp_pos 2) hlog_ge) (by nlinarith)
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hk1_pos (1 / 4 : ℝ))
      rw [Real.log_rpow hk1_pos] at h2
      linarith
    have hloglog_nn : 0 ≤ Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
      Real.log_nonneg (by linarith [Real.add_one_le_exp (2 : ℝ)])
    have hsq_num :
        (Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2)) ^ 2 ≤
          16 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
      calc
        (Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2)) ^ 2 ≤
            (4 * ((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [Real.rpow_pos_of_pos hk1_pos (1 / 4 : ℝ)]) hloglog_le
        _ = 16 * (((k + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
        _ = 16 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hk1_pos.le]; norm_num
    have hsq_den : ((k + 1 : ℕ) : ℝ) ^ 2 / 4 ≤ (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2 := by
      have h1 : (1 / 4 : ℝ) ≤ (Real.log 2) ^ 2 := by nlinarith
      rw [mul_pow]
      nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
    calc
      (∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) ≤
          (C * (2 : ℝ) ^ (k + 1) * (Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2)) ^ 2 /
            (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) / (2 : ℝ) ^ k := by
        rw [← hlog_eq]; exact hsum_le.trans (div_le_div_of_nonneg_right hbrun_k h2k_pos.le)
      _ = 2 * C * ((Real.log (((k + 1 : ℕ) : ℝ) * Real.log 2)) ^ 2 /
            (((k + 1 : ℕ) : ℝ) * Real.log 2) ^ 2) := by rw [pow_succ]; field_simp
      _ ≤ 2 * C * ((16 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) /
            (((k + 1 : ℕ) : ℝ) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hsq_num (by positivity) hsq_den)
          (by positivity)
      _ = 128 * C * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
        have hrpow :
            ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 =
              1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
          rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.rpow_add hk1_pos,
            show (1 / 2 : ℝ) + 3 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        calc
          2 * C * ((16 * ((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ)) / (((k + 1 : ℕ) : ℝ) ^ 2 / 4)) =
              128 * C * (((k + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by ring
          _ = 128 * C * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by rw [hrpow]
  have hpseries : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2))
    exact h.congr fun _ ↦ by simp [one_div]
  let B : ℝ :=
    (∑ p ∈ Finset.range (2 ^ K₀), f p) +
      128 * C * (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))
  refine summable_of_sum_range_le hf_nonneg (c := B) fun N ↦ ?_
  let M : ℕ := max N K₀
  have hstep1 : (∑ p ∈ Finset.range N, f p) ≤ ∑ p ∈ Finset.range (2 ^ M), f p :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_trans (le_max_left N K₀) (le_of_lt Nat.lt_two_pow_self)))
      (fun p _ _ ↦ hf_nonneg p)
  have hdyadic :
      ∀ n : ℕ, K₀ ≤ n →
        (∑ p ∈ Finset.range (2 ^ n), f p) =
          (∑ p ∈ Finset.range (2 ^ K₀), f p) +
            ∑ k ∈ Finset.Ico K₀ n, ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top hn, ← add_assoc, ← ih]
      exact (Finset.sum_range_add_sum_Ico f
        (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))).symm
  have hsum_tail :
      (∑ k ∈ Finset.Ico K₀ M, ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) ≤
        128 * C * (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
    calc
      (∑ k ∈ Finset.Ico K₀ M, ∑ p ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), f p) ≤
          ∑ k ∈ Finset.Ico K₀ M, 128 * C * (1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ hblock k (Finset.mem_Ico.mp hk).1
      _ = 128 * C * ∑ k ∈ Finset.Ico K₀ M, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Finset.mul_sum]
      _ ≤ 128 * C * (∑' k : ℕ, 1 / ((k + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (hpseries.sum_le_tsum (Finset.Ico K₀ M) (fun _ _ ↦ by positivity)) (by positivity)
  have hM := hdyadic M (le_max_right N K₀)
  dsimp only [B]
  linarith

/-- Brun's theorem on the convergence of the sum of reciprocals of twin primes:
$$
  \sum_{\substack{p \text{ prime} \\ p + 2 \text{ prime}}}
    \left(\frac{1}{p} + \frac{1}{p + 2}\right) < \infty.
$$ -/
theorem brun_pure_twinPrimes_convergent_series :
    Summable (fun p : ℕ ↦
      if PaperLib.Nat.IsLowerTwinPrime p then 1 / (p : ℝ) + 1 / ((p + 2 : ℕ) : ℝ) else 0) := by
  refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
    (summable_inv_lowerTwinPrime.mul_left 2)
  split_ifs with hp
  · have hle : 1 / ((p + 2 : ℕ) : ℝ) ≤ 1 / (p : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.prime.pos)
        (by exact_mod_cast Nat.le_add_right p 2)
    linarith
  · simp

/-- Convergence of the sum of reciprocals over all twin prime members
`PaperLib.Nat.IsTwinPrimeMember`. -/
theorem summable_inv_twinPrimeMember :
    Summable (fun p : ℕ ↦ if PaperLib.Nat.IsTwinPrimeMember p then 1 / (p : ℝ) else 0) := by
  have hupper_shift :
      Summable (fun p : ℕ ↦
        if PaperLib.Nat.IsUpperTwinPrime (p + 2) then 1 / ((p + 2 : ℕ) : ℝ) else 0) := by
    refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
      summable_inv_lowerTwinPrime
    simp only [PaperLib.Nat.isUpperTwinPrime_add_two_iff]
    split_ifs with hp
    · exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hp.prime.pos)
        (by exact_mod_cast Nat.le_add_right p 2)
    · exact le_rfl
  have hupper :
      Summable (fun p : ℕ ↦ if PaperLib.Nat.IsUpperTwinPrime p then 1 / (p : ℝ) else 0) :=
    (summable_nat_add_iff 2).mp hupper_shift
  refine Summable.of_nonneg_of_le (fun p ↦ by split_ifs <;> positivity) (fun p ↦ ?_)
    (summable_inv_lowerTwinPrime.add hupper)
  by_cases hlow : PaperLib.Nat.IsLowerTwinPrime p
  · have hmem : PaperLib.Nat.IsTwinPrimeMember p := hlow.isTwinPrimeMember
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ite_eq_left_iff.mpr fun h ↦ absurd hlow h]
    have hnn : (0 : ℝ) ≤ if PaperLib.Nat.IsUpperTwinPrime p then 1 / (p : ℝ) else 0 := by
      split_ifs <;> positivity
    linarith
  · by_cases hup : PaperLib.Nat.IsUpperTwinPrime p
    · have hmem : PaperLib.Nat.IsTwinPrimeMember p := hup.isTwinPrimeMember
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlow,
        ite_eq_left_iff.mpr fun h ↦ absurd hup h, zero_add]
    · have hnot : ¬ PaperLib.Nat.IsTwinPrimeMember p := by
        rw [PaperLib.Nat.isTwinPrimeMember_def]; exact not_or.mpr ⟨hlow, hup⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
        ite_eq_right_iff.mpr fun h ↦ absurd h hlow,
        ite_eq_right_iff.mpr fun h ↦ absurd h hup, zero_add]

end NumberTheory.BrunCombinatorial
