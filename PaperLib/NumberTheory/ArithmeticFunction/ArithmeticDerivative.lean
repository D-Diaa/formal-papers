module

public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.Squarefree

/-!
# Arithmetic Derivative, Prime-Divisor Quotient Sums, and the Dahl–Olsson–Loiko Bound

This module develops the classical arithmetic derivative $D(n)$, the prime-divisor quotient sum
$q(n)$ (OEIS A069359), and the Dahl–Olsson–Loiko (DOL) logarithmic upper bound:

1. **The arithmetic derivative**: defines `Nat.arithmeticDerivative` ($D(n) = \sum_{p \in
   n.\mathrm{primeFactors}} v_p(n) \cdot (n / p)$, with $D(0) = D(1) = 0$), establishes the
   Leibniz product rule $D(mn) = D(m)\,n + m\,D(n)$ for all $m, n \in \mathbb{N}$, the power rule
   $D(n^k) = k\,n^{k-1}\,D(n)$, prime-power evaluations $D(p^k) = k\,p^{k-1}$ and $D(p^p) = p^p$,
   zero/positivity characterizations, divisibility monotonicity, existence and uniqueness from
   $f(p) = 1$ and the Leibniz rule, fraction-sum cast identities over semifields of characteristic
   zero (specialized to $\mathbb{R}$ and $\mathbb{Q}$), and concrete values $D(4) = 4$, $D(6) = 5$,
   and $D(12) = 16$.
2. **Prime-divisor quotient sum (OEIS A069359)**: defines `Nat.primeDivisorQuotientSum`
   ($q(n) = \sum_{p \in n.\mathrm{primeFactors}} (n / p)$), establishes its basic values, coprime
   Leibniz rule, and prime-power formula $q(p^k) = p^{k-1}$ ($k \ge 1$), proves $q(n) \le D(n)$
   with equality for $n \neq 0$ iff `Squarefree n` (and sharpness witness at $n = 0$), proves
   fraction-sum cast identities over semifields of characteristic zero (`ℝ` and `ℚ` versions), and
   evaluates $q(4) = 2$, $q(6) = 5$, and $q(12) = 10$.
3. **Dahl–Olsson–Loiko (DOL) bound**: proves for all $n \ge 2$ with $p_1 = n.\mathrm{minFac}$ that
   $D(n) \le n \log_{p_1}(n) / p_1$ (and hence $q(n) \le n \log_{p_1}(n) / p_1$), characterizes
   equality by `IsPrimePow n` (and strict inequality by `¬ IsPrimePow n`), and supplies concrete
   witnesses at $n = 4 = 2^2$ (equality), $n = 6 = 2 \cdot 3$ (strict inequality), and
   $n \in \{0, 1\}$ (sharpness of $2 \le n$).

## Main declarations

- `Nat.arithmeticDerivative`, `Nat.arithmeticDerivative_def`: the arithmetic derivative $D(n)$.
- `Nat.arithmeticDerivative_mul`, `Nat.arithmeticDerivative_pow`,
  `Nat.Prime.arithmeticDerivative_pow`: Leibniz product rule and power rules for $D$.
- `Nat.eq_arithmeticDerivative_of_prime_of_mul`, `Nat.existsUnique_arithmeticDerivative`:
  characterization and unique existence of the arithmetic derivative.
- `Nat.cast_arithmeticDerivative_eq_mul_sum_of_charZero`,
  `Nat.cast_arithmeticDerivative_eq_mul_sum`, `Nat.cast_arithmeticDerivative_eq_mul_sum_rat`:
  fraction-sum cast identities for $D(n)$.
- `Nat.primeDivisorQuotientSum`, `Nat.primeDivisorQuotientSum_def`: the prime-divisor quotient sum
  $q(n) = \sum_{p \mid n} n / p$ (OEIS A069359).
- `Nat.primeDivisorQuotientSum_le_arithmeticDerivative`,
  `Nat.primeDivisorQuotientSum_eq_arithmeticDerivative_iff_squarefree`,
  `Squarefree.primeDivisorQuotientSum_eq_arithmeticDerivative`: comparison with $D(n)$ and
  squarefree equality characterization.
- `Nat.cast_primeDivisorQuotientSum_eq_mul_sum_of_charZero`,
  `Nat.cast_primeDivisorQuotientSum_eq_mul_sum_real`,
  `Nat.cast_primeDivisorQuotientSum_eq_mul_sum_rat`: fraction-sum cast identities for $q(n)$.
- `Nat.arithmeticDerivative_le_mul_logb_div_minFac`,
  `Nat.arithmeticDerivative_eq_mul_logb_div_minFac_iff`,
  `Nat.arithmeticDerivative_lt_mul_logb_div_minFac_iff`: the Dahl–Olsson–Loiko upper bound and
  prime-power equality characterization.
-/

@[expose] public section

namespace Nat

private lemma factorization_eq_zero_of_notMem_primeFactors {n p : ℕ}
    (hp : p ∉ n.primeFactors) : n.factorization p = 0 := by
  rw [← support_factorization] at hp
  exact Finsupp.notMem_support_iff.mp hp

private lemma one_le_factorization_of_mem_primeFactors {n p : ℕ}
    (hp : p ∈ n.primeFactors) : 1 ≤ n.factorization p :=
  (prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization
    (mem_primeFactors.mp hp).2.2 |>.mp (dvd_of_mem_primeFactors hp)

/-! ### The arithmetic derivative -/

/-- The arithmetic derivative $D(n) = \sum_{p \in n.\mathrm{primeFactors}} v_p(n) \cdot (n / p)$
of a natural number $n$, with $D(0) = 0$ and $D(1) = 0$. -/
def arithmeticDerivative (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- Definitional unfolding of `Nat.arithmeticDerivative`. -/
theorem arithmeticDerivative_def (n : ℕ) :
    n.arithmeticDerivative = ∑ p ∈ n.primeFactors, n.factorization p * (n / p) := rfl

@[simp]
theorem arithmeticDerivative_zero : arithmeticDerivative 0 = 0 := by
  simp [arithmeticDerivative]

@[simp]
theorem arithmeticDerivative_one : arithmeticDerivative 1 = 0 := by
  simp [arithmeticDerivative]

@[simp]
theorem Prime.arithmeticDerivative_eq_one {p : ℕ} (hp : p.Prime) :
    p.arithmeticDerivative = 1 := by
  rw [arithmeticDerivative_def, hp.primeFactors]
  simp [hp.factorization_self, Nat.div_self hp.pos]

/-- The arithmetic derivative vanishes if and only if `n ≤ 1`. -/
theorem arithmeticDerivative_eq_zero_iff {n : ℕ} :
    n.arithmeticDerivative = 0 ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hmem : n.minFac ∈ n.primeFactors :=
      mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩
    have hle : n.factorization n.minFac * (n / n.minFac) ≤ n.arithmeticDerivative := by
      rw [arithmeticDerivative_def]
      exact Finset.single_le_sum (f := fun p ↦ n.factorization p * (n / p))
        (fun _ _ ↦ Nat.zero_le _) hmem
    have hfac : 1 ≤ n.factorization n.minFac := one_le_factorization_of_mem_primeFactors hmem
    have hdiv : 1 ≤ n / n.minFac :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (minFac_dvd n)) (minFac_pos n)
    have hpos : 0 < n.factorization n.minFac * (n / n.minFac) := by positivity
    omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp

/-- The arithmetic derivative is strictly positive if and only if `2 ≤ n`. -/
theorem arithmeticDerivative_pos_iff {n : ℕ} :
    0 < n.arithmeticDerivative ↔ 2 ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, arithmeticDerivative_eq_zero_iff]; omega

/-- The Leibniz product rule for the arithmetic derivative:
`D(m * n) = D(m) * n + m * D(n)` for all natural numbers `m` and `n`. -/
theorem arithmeticDerivative_mul (m n : ℕ) :
    (m * n).arithmeticDerivative =
      m.arithmeticDerivative * n + m * n.arithmeticDerivative := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [arithmeticDerivative_def, arithmeticDerivative_def, arithmeticDerivative_def]
  have hterm : ∀ p ∈ (m * n).primeFactors,
      (m * n).factorization p * (m * n / p) =
        m.factorization p * (m / p) * n + m * (n.factorization p * (n / p)) := by
    intro p _
    rw [factorization_mul hm hn, Finsupp.add_apply, add_mul]
    congr 1
    · by_cases hpm : p ∈ m.primeFactors
      · rw [Nat.mul_div_right_comm (dvd_of_mem_primeFactors hpm), mul_assoc]
      · simp [factorization_eq_zero_of_notMem_primeFactors hpm]
    · by_cases hpn : p ∈ n.primeFactors
      · rw [Nat.mul_div_assoc m (dvd_of_mem_primeFactors hpn)]; ring
      · simp [factorization_eq_zero_of_notMem_primeFactors hpn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  · congr 1
    refine (Finset.sum_subset (Nat.primeFactors_mul hm hn ▸ Finset.subset_union_left) ?_).symm
    exact fun p _ hpm ↦ by simp [factorization_eq_zero_of_notMem_primeFactors hpm]
  · congr 1
    refine (Finset.sum_subset (Nat.primeFactors_mul hm hn ▸ Finset.subset_union_right) ?_).symm
    exact fun p _ hpn ↦ by simp [factorization_eq_zero_of_notMem_primeFactors hpn]

/-- Power rule for the arithmetic derivative: `D(n ^ k) = k * n ^ (k - 1) * D(n)` for all
natural numbers `n` and `k`. -/
theorem arithmeticDerivative_pow (n k : ℕ) :
    (n ^ k).arithmeticDerivative = k * n ^ (k - 1) * n.arithmeticDerivative := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, arithmeticDerivative_mul, ih]
    cases k with
    | zero => simp
    | succ k =>
      simp only [add_tsub_cancel_right]
      calc
        (k + 1) * n ^ k * n.arithmeticDerivative * n + n ^ (k + 1) * n.arithmeticDerivative
            = (k + 1) * (n ^ k * n) * n.arithmeticDerivative +
                n ^ (k + 1) * n.arithmeticDerivative := by ring
        _ = (k + 1 + 1) * n ^ (k + 1) * n.arithmeticDerivative := by rw [← pow_succ]; ring

/-- Prime-power evaluation of the arithmetic derivative: `D(p ^ k) = k * p ^ (k - 1)` for every
prime `p` and exponent `k`. -/
theorem Prime.arithmeticDerivative_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p ^ k).arithmeticDerivative = k * p ^ (k - 1) := by
  rw [Nat.arithmeticDerivative_pow, hp.arithmeticDerivative_eq_one, mul_one]

/-- Fixed points of the form `p ^ p`: `D(p ^ p) = p ^ p` for every prime `p`. -/
theorem Prime.arithmeticDerivative_pow_self {p : ℕ} (hp : p.Prime) :
    (p ^ p).arithmeticDerivative = p ^ p := by
  rw [hp.arithmeticDerivative_pow, mul_comm, ← pow_succ, Nat.sub_add_cancel hp.one_le]

/-- Divisibility monotonicity of the arithmetic derivative for nonzero `n`: if `n ≠ 0` and
`d ∣ n`, then `D(d) ≤ D(n)`. -/
theorem arithmeticDerivative_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.arithmeticDerivative ≤ n.arithmeticDerivative := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
  rw [arithmeticDerivative_mul]
  calc
    d.arithmeticDerivative = d.arithmeticDerivative * 1 := (mul_one _).symm
    _ ≤ d.arithmeticDerivative * k := Nat.mul_le_mul_left _ hk
    _ ≤ d.arithmeticDerivative * k + d * k.arithmeticDerivative := Nat.le_add_right _ _

/-- Uniqueness of the arithmetic derivative: any function `f : ℕ → ℕ` sending every prime to `1`
and satisfying the Leibniz product rule `f (m * n) = f m * n + m * f n` equals
`Nat.arithmeticDerivative`. -/
theorem eq_arithmeticDerivative_of_prime_of_mul {f : ℕ → ℕ}
    (hprime : ∀ p, p.Prime → f p = 1)
    (hmul : ∀ m n, f (m * n) = f m * n + m * f n) :
    f = arithmeticDerivative := by
  have hf0 : f 0 = 0 := by simpa using hmul 0 0
  have hf1 : f 1 = 0 := by have h := hmul 1 1; simp only [mul_one, one_mul] at h; omega
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [hf0]
    | 1 => simp [hf1]
    | n + 2 =>
      set m := n + 2
      set p := m.minFac
      have hp : p.Prime := minFac_prime (by omega)
      set q := m / p
      have hmq : m = p * q := (Nat.mul_div_cancel' (minFac_dvd m)).symm
      have hq_lt : q < m := Nat.div_lt_self (by omega) hp.one_lt
      calc
        f m = f (p * q) := by rw [hmq]
        _ = f p * q + p * f q := hmul p q
        _ = p.arithmeticDerivative * q + p * q.arithmeticDerivative := by
            rw [hprime p hp, ih q hq_lt, hp.arithmeticDerivative_eq_one]
        _ = m.arithmeticDerivative := by rw [← arithmeticDerivative_mul, ← hmq]

/-- Existence and uniqueness of the arithmetic derivative on `ℕ`. -/
theorem existsUnique_arithmeticDerivative :
    ∃! f : ℕ → ℕ, (∀ p, p.Prime → f p = 1) ∧ (∀ m n, f (m * n) = f m * n + m * f n) :=
  ⟨arithmeticDerivative,
    ⟨fun _ hp ↦ hp.arithmeticDerivative_eq_one, arithmeticDerivative_mul⟩,
    fun _ ⟨hprime, hmul⟩ ↦ eq_arithmeticDerivative_of_prime_of_mul hprime hmul⟩

/-- Logarithmic-fraction identity for the arithmetic derivative over any semifield `K` of
characteristic zero: `(D(n) : K) = n * ∑ p ∈ n.primeFactors, (n.factorization p : K) / p`. -/
theorem cast_arithmeticDerivative_eq_mul_sum_of_charZero
    {K : Type*} [Semifield K] [CharZero K] (n : ℕ) :
    (n.arithmeticDerivative : K) =
      (n : K) * ∑ p ∈ n.primeFactors, (n.factorization p : K) / (p : K) := by
  rw [arithmeticDerivative_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_mul, Nat.cast_div (dvd_of_mem_primeFactors hp) hp0]
  ring

/-- Real cast identity for the arithmetic derivative:
`(n.arithmeticDerivative : ℝ) = n * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) / p`. -/
theorem cast_arithmeticDerivative_eq_mul_sum (n : ℕ) :
    (n.arithmeticDerivative : ℝ) =
      (n : ℝ) * ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) / (p : ℝ) :=
  cast_arithmeticDerivative_eq_mul_sum_of_charZero n

/-- Rational cast identity for the arithmetic derivative:
`(n.arithmeticDerivative : ℚ) = n * ∑ p ∈ n.primeFactors, (n.factorization p : ℚ) / p`. -/
theorem cast_arithmeticDerivative_eq_mul_sum_rat (n : ℕ) :
    (n.arithmeticDerivative : ℚ) =
      (n : ℚ) * ∑ p ∈ n.primeFactors, (n.factorization p : ℚ) / (p : ℚ) :=
  cast_arithmeticDerivative_eq_mul_sum_of_charZero n

/-- Concrete evaluation `D(4) = 4`. -/
theorem arithmeticDerivative_four : arithmeticDerivative 4 = 4 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, prime_two.arithmeticDerivative_pow]; norm_num

/-- Concrete evaluation `D(6) = 5`. -/
theorem arithmeticDerivative_six : arithmeticDerivative 6 = 5 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, arithmeticDerivative_mul,
    prime_two.arithmeticDerivative_eq_one, prime_three.arithmeticDerivative_eq_one]

/-- Concrete evaluation `D(12) = 16`. -/
theorem arithmeticDerivative_twelve : arithmeticDerivative 12 = 16 := by
  rw [show (12 : ℕ) = 4 * 3 by norm_num, arithmeticDerivative_mul,
    arithmeticDerivative_four, prime_three.arithmeticDerivative_eq_one]

/-! ### Prime-divisor quotient sum (OEIS A069359) -/

/-- The prime-divisor quotient sum $q(n) = \sum_{p \in n.\mathrm{primeFactors}} (n / p)$
(OEIS A069359), with $q(0) = 0$ and $q(1) = 0$. -/
def primeDivisorQuotientSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p

/-- Definitional unfolding of `Nat.primeDivisorQuotientSum`. -/
theorem primeDivisorQuotientSum_def (n : ℕ) :
    n.primeDivisorQuotientSum = ∑ p ∈ n.primeFactors, n / p := rfl

@[simp]
theorem primeDivisorQuotientSum_zero : primeDivisorQuotientSum 0 = 0 := by
  simp [primeDivisorQuotientSum]

@[simp]
theorem primeDivisorQuotientSum_one : primeDivisorQuotientSum 1 = 0 := by
  simp [primeDivisorQuotientSum]

@[simp]
theorem Prime.primeDivisorQuotientSum_eq_one {p : ℕ} (hp : p.Prime) :
    p.primeDivisorQuotientSum = 1 := by
  rw [primeDivisorQuotientSum_def, hp.primeFactors]
  simp [Nat.div_self hp.pos]

/-- The prime-divisor quotient sum vanishes if and only if `n ≤ 1`. -/
theorem primeDivisorQuotientSum_eq_zero_iff {n : ℕ} :
    n.primeDivisorQuotientSum = 0 ↔ n ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hmem : n.minFac ∈ n.primeFactors :=
      mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩
    have hle : n / n.minFac ≤ n.primeDivisorQuotientSum := by
      rw [primeDivisorQuotientSum_def]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    have hdiv : 1 ≤ n / n.minFac :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (minFac_dvd n)) (minFac_pos n)
    omega
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with rfl | rfl <;> simp

/-- The prime-divisor quotient sum is strictly positive if and only if `2 ≤ n`. -/
theorem primeDivisorQuotientSum_pos_iff {n : ℕ} :
    0 < n.primeDivisorQuotientSum ↔ 2 ≤ n := by
  rw [Nat.pos_iff_ne_zero, ne_eq, primeDivisorQuotientSum_eq_zero_iff]; omega

/-- Coprime Leibniz rule for the prime-divisor quotient sum: if `m.Coprime n`, then
`q(m * n) = q(m) * n + m * q(n)`. -/
theorem Coprime.primeDivisorQuotientSum_mul {m n : ℕ} (h : m.Coprime n) :
    (m * n).primeDivisorQuotientSum =
      m.primeDivisorQuotientSum * n + m * n.primeDivisorQuotientSum := by
  rcases eq_or_ne m 0 with rfl | hm; · simp
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [primeDivisorQuotientSum_def, primeDivisorQuotientSum_def, primeDivisorQuotientSum_def,
    Nat.primeFactors_mul hm hn, Finset.sum_union h.disjoint_primeFactors,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun p hp ↦ Nat.mul_div_right_comm (dvd_of_mem_primeFactors hp) n
  · exact Finset.sum_congr rfl fun p hp ↦ Nat.mul_div_assoc m (dvd_of_mem_primeFactors hp)

/-- Prime-power evaluation of the prime-divisor quotient sum: for a prime `p` and `k ≠ 0`,
`q(p ^ k) = p ^ (k - 1)`. -/
theorem Prime.primeDivisorQuotientSum_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).primeDivisorQuotientSum = p ^ (k - 1) := by
  rw [primeDivisorQuotientSum_def, primeFactors_pow p hk, hp.primeFactors, Finset.sum_singleton]
  simpa using Nat.pow_div (Nat.one_le_iff_ne_zero.mpr hk) hp.pos

/-- The prime-divisor quotient sum never exceeds the arithmetic derivative: `q(n) ≤ D(n)` for
all `n : ℕ`. -/
theorem primeDivisorQuotientSum_le_arithmeticDerivative (n : ℕ) :
    n.primeDivisorQuotientSum ≤ n.arithmeticDerivative := by
  rw [primeDivisorQuotientSum_def, arithmeticDerivative_def]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  simpa [one_mul] using Nat.mul_le_mul_right (n / p) (one_le_factorization_of_mem_primeFactors hp)

/-- For nonzero `n`, the prime-divisor quotient sum equals the arithmetic derivative if and only
if `n` is squarefree. -/
theorem primeDivisorQuotientSum_eq_arithmeticDerivative_iff_squarefree {n : ℕ} (hn : n ≠ 0) :
    n.primeDivisorQuotientSum = n.arithmeticDerivative ↔ Squarefree n := by
  rw [primeDivisorQuotientSum_def, arithmeticDerivative_def,
    squarefree_iff_factorization_le_one hn]
  have hle : ∀ p ∈ n.primeFactors, n / p ≤ n.factorization p * (n / p) := fun p hp ↦ by
    simpa [one_mul] using
      Nat.mul_le_mul_right (n / p) (one_le_factorization_of_mem_primeFactors hp)
  rw [Finset.sum_eq_sum_iff_of_le hle]
  refine ⟨fun heq p ↦ ?_, fun hsf p hp ↦ ?_⟩
  · by_cases hp : p ∈ n.primeFactors
    · have hdiv_pos : 0 < n / p :=
        Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (dvd_of_mem_primeFactors hp))
          (prime_of_mem_primeFactors hp).pos
      have h1 : 1 * (n / p) = n.factorization p * (n / p) := by simpa [one_mul] using heq p hp
      exact (Nat.mul_right_cancel hdiv_pos h1).symm.le
    · rw [factorization_eq_zero_of_notMem_primeFactors hp]; omega
  · have hfac_eq : n.factorization p = 1 :=
      le_antisymm (hsf p) (one_le_factorization_of_mem_primeFactors hp)
    simp [hfac_eq]

/-- On every squarefree natural number `n`, the prime-divisor quotient sum coincides with the
arithmetic derivative. -/
theorem _root_.Squarefree.primeDivisorQuotientSum_eq_arithmeticDerivative
    {n : ℕ} (hn : Squarefree n) :
    n.primeDivisorQuotientSum = n.arithmeticDerivative :=
  (primeDivisorQuotientSum_eq_arithmeticDerivative_iff_squarefree hn.ne_zero).mpr hn

/-- Sharpness witness for the `n ≠ 0` guard in
`Nat.primeDivisorQuotientSum_eq_arithmeticDerivative_iff_squarefree`: at `n = 0`, both functions
vanish although `0` is not squarefree. -/
theorem primeDivisorQuotientSum_eq_arithmeticDerivative_zero_witness :
    primeDivisorQuotientSum 0 = arithmeticDerivative 0 ∧ ¬ Squarefree (0 : ℕ) :=
  ⟨by simp, not_squarefree_zero⟩

/-- Fraction-sum cast identity for the prime-divisor quotient sum over any semifield `K` of
characteristic zero: `(q(n) : K) = n * ∑ p ∈ n.primeFactors, 1 / p`. -/
theorem cast_primeDivisorQuotientSum_eq_mul_sum_of_charZero
    {K : Type*} [Semifield K] [CharZero K] (n : ℕ) :
    (n.primeDivisorQuotientSum : K) =
      (n : K) * ∑ p ∈ n.primeFactors, (1 : K) / (p : K) := by
  rw [primeDivisorQuotientSum_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
  rw [Nat.cast_div (dvd_of_mem_primeFactors hp) hp0]
  ring

/-- Real cast identity for the prime-divisor quotient sum:
`(n.primeDivisorQuotientSum : ℝ) = n * ∑ p ∈ n.primeFactors, 1 / p`. -/
theorem cast_primeDivisorQuotientSum_eq_mul_sum_real (n : ℕ) :
    (n.primeDivisorQuotientSum : ℝ) =
      (n : ℝ) * ∑ p ∈ n.primeFactors, (1 : ℝ) / (p : ℝ) :=
  cast_primeDivisorQuotientSum_eq_mul_sum_of_charZero n

/-- Rational cast identity for the prime-divisor quotient sum:
`(n.primeDivisorQuotientSum : ℚ) = n * ∑ p ∈ n.primeFactors, 1 / p`. -/
theorem cast_primeDivisorQuotientSum_eq_mul_sum_rat (n : ℕ) :
    (n.primeDivisorQuotientSum : ℚ) =
      (n : ℚ) * ∑ p ∈ n.primeFactors, (1 : ℚ) / (p : ℚ) :=
  cast_primeDivisorQuotientSum_eq_mul_sum_of_charZero n

/-- Concrete evaluation `q(4) = 2` (strictly less than `D(4) = 4`, witnessing non-squarefree). -/
theorem primeDivisorQuotientSum_four : primeDivisorQuotientSum 4 = 2 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, prime_two.primeDivisorQuotientSum_pow (by decide)]
  norm_num

/-- Concrete evaluation `q(6) = 5` (equal to `D(6) = 5`, witnessing squarefree equality). -/
theorem primeDivisorQuotientSum_six : primeDivisorQuotientSum 6 = 5 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num,
    (by decide : Nat.Coprime 2 3).primeDivisorQuotientSum_mul,
    prime_two.primeDivisorQuotientSum_eq_one, prime_three.primeDivisorQuotientSum_eq_one]

/-- Concrete evaluation `q(12) = 10` (strictly less than `D(12) = 16`). -/
theorem primeDivisorQuotientSum_twelve : primeDivisorQuotientSum 12 = 10 := by
  rw [show (12 : ℕ) = 4 * 3 by norm_num,
    (by decide : Nat.Coprime 4 3).primeDivisorQuotientSum_mul,
    primeDivisorQuotientSum_four, prime_three.primeDivisorQuotientSum_eq_one]

/-! ### Dahl–Olsson–Loiko (DOL) upper bound -/

private lemma real_log_eq_sum_factorization_mul_log {n : ℕ} (hn : n ≠ 0) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    exact_mod_cast prod_primeFactors_pow_factorization hn
  rw [hprod, Real.log_prod]
  · exact Finset.sum_congr rfl fun p _ ↦ Real.log_pow (p : ℝ) (n.factorization p)
  · exact fun p hp ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero)

private lemma dol_lhs_eq {n : ℕ} :
    (n.arithmeticDerivative : ℝ) =
      ((n : ℝ) / (n.minFac : ℝ)) *
        ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * ((n.minFac : ℝ) / (p : ℝ)) := by
  have hp1_pos : (0 : ℝ) < (n.minFac : ℝ) := Nat.cast_pos.mpr (minFac_pos n)
  rw [cast_arithmeticDerivative_eq_mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  field_simp

private lemma dol_rhs_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) * Real.logb (n.minFac : ℝ) (n : ℝ) / (n.minFac : ℝ) =
      ((n : ℝ) / (n.minFac : ℝ)) *
        ∑ p ∈ n.primeFactors,
          (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) := by
  rw [Real.logb, real_log_eq_sum_factorization_mul_log (by omega), mul_div_right_comm]
  congr 1
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_assoc, ← div_eq_mul_inv]

private lemma dol_term_le {n p : ℕ} (hn : 2 ≤ n) (hp : p ∈ n.primeFactors) :
    (n.factorization p : ℝ) * ((n.minFac : ℝ) / (p : ℝ)) ≤
      (n.factorization p : ℝ) * (Real.log (p : ℝ) / Real.log (n.minFac : ℝ)) := by
  have hp_prime : p.Prime := prime_of_mem_primeFactors hp
  have hle_real : (n.minFac : ℝ) ≤ (p : ℝ) :=
    Nat.cast_le.mpr (minFac_le_of_dvd hp_prime.two_le (dvd_of_mem_primeFactors hp))
  have hlog_pos : 0 < Real.log (n.minFac : ℝ) :=
    Real.log_pos (by exact_mod_cast (minFac_prime (by omega)).one_lt)
  have h1 : (n.minFac : ℝ) / (p : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hle_real
  have h2 : 1 ≤ Real.log (p : ℝ) / Real.log (n.minFac : ℝ) :=
    (one_le_div hlog_pos).mpr
      (Real.log_le_log (Nat.cast_pos.mpr (minFac_pos n)) hle_real)
  exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)

/-- The Dahl–Olsson–Loiko (DOL) upper bound on the arithmetic derivative: for every integer
`n ≥ 2` with least prime factor `p₁ = n.minFac`,
`D(n) ≤ n * log_{p₁}(n) / p₁`. -/
theorem arithmeticDerivative_le_mul_logb_div_minFac {n : ℕ} (hn : 2 ≤ n) :
    (n.arithmeticDerivative : ℝ) ≤
      (n : ℝ) * Real.logb (n.minFac : ℝ) (n : ℝ) / (n.minFac : ℝ) := by
  rw [dol_lhs_eq, dol_rhs_eq hn]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ dol_term_le hn hp) (by positivity)

/-- Equality characterization for the Dahl–Olsson–Loiko upper bound: for `n ≥ 2`,
`D(n) = n * log_{n.minFac}(n) / n.minFac` holds if and only if `n` is a prime power. -/
theorem arithmeticDerivative_eq_mul_logb_div_minFac_iff {n : ℕ} (hn : 2 ≤ n) :
    (n.arithmeticDerivative : ℝ) =
      (n : ℝ) * Real.logb (n.minFac : ℝ) (n : ℝ) / (n.minFac : ℝ) ↔ IsPrimePow n := by
  have hcoeff : (0 : ℝ) < (n : ℝ) / (n.minFac : ℝ) :=
    _root_.div_pos (by positivity) (Nat.cast_pos.mpr (minFac_pos n))
  rw [dol_lhs_eq, dol_rhs_eq hn, mul_right_inj' hcoeff.ne',
    Finset.sum_eq_sum_iff_of_le (fun p hp ↦ dol_term_le hn hp)]
  have hp1_mem : n.minFac ∈ n.primeFactors :=
    mem_primeFactors.mpr ⟨minFac_prime (by omega), minFac_dvd n, by omega⟩
  rw [isPrimePow_iff_card_primeFactors_eq_one, Finset.card_eq_one]
  constructor
  · intro heq
    refine ⟨n.minFac, Finset.eq_singleton_iff_unique_mem.mpr ⟨hp1_mem, fun p hp ↦ ?_⟩⟩
    have hp_prime : p.Prime := prime_of_mem_primeFactors hp
    have hfac_ne : (n.factorization p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr <|
      Nat.one_le_iff_ne_zero.mp (one_le_factorization_of_mem_primeFactors hp)
    have hrat : (n.minFac : ℝ) / (p : ℝ) = Real.log (p : ℝ) / Real.log (n.minFac : ℝ) :=
      mul_left_cancel₀ hfac_ne (heq p hp)
    by_contra hne
    have hlt_real : (n.minFac : ℝ) < (p : ℝ) := Nat.cast_lt.mpr <|
      lt_of_le_of_ne (minFac_le_of_dvd hp_prime.two_le (dvd_of_mem_primeFactors hp)) (Ne.symm hne)
    have hlog_pos : 0 < Real.log (n.minFac : ℝ) :=
      Real.log_pos (by exact_mod_cast (minFac_prime (by omega)).one_lt)
    have h1 : (n.minFac : ℝ) / (p : ℝ) < 1 :=
      (div_lt_one (Nat.cast_pos.mpr hp_prime.pos)).mpr hlt_real
    have h2 : 1 ≤ Real.log (p : ℝ) / Real.log (n.minFac : ℝ) :=
      (one_le_div hlog_pos).mpr (Real.log_le_log (Nat.cast_pos.mpr (minFac_pos n)) hlt_real.le)
    linarith
  · rintro ⟨q, hq⟩ p hp
    have hp_eq : p = n.minFac :=
      (Finset.mem_singleton.mp (hq ▸ hp)).trans (Finset.mem_singleton.mp (hq ▸ hp1_mem)).symm
    rw [hp_eq]
    have hp1_prime : n.minFac.Prime := minFac_prime (by omega)
    have hp1_ne : (n.minFac : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1_prime.ne_zero
    have hlog_ne : Real.log (n.minFac : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hp1_prime.one_lt)).ne'
    simp [div_self hp1_ne, div_self hlog_ne]

/-- Strict Dahl–Olsson–Loiko inequality: for `n ≥ 2`, `D(n) < n * log_{n.minFac}(n) / n.minFac`
holds if and only if `n` is not a prime power. -/
theorem arithmeticDerivative_lt_mul_logb_div_minFac_iff {n : ℕ} (hn : 2 ≤ n) :
    (n.arithmeticDerivative : ℝ) <
      (n : ℝ) * Real.logb (n.minFac : ℝ) (n : ℝ) / (n.minFac : ℝ) ↔ ¬ IsPrimePow n := by
  rw [← arithmeticDerivative_eq_mul_logb_div_minFac_iff hn]
  exact ⟨fun hlt ↦ hlt.ne, fun hne ↦
    lt_of_le_of_ne (arithmeticDerivative_le_mul_logb_div_minFac hn) hne⟩

/-- Dahl–Olsson–Loiko upper bound for the prime-divisor quotient sum: for every `n ≥ 2`,
`q(n) ≤ n * log_{n.minFac}(n) / n.minFac`. -/
theorem primeDivisorQuotientSum_le_mul_logb_div_minFac {n : ℕ} (hn : 2 ≤ n) :
    (n.primeDivisorQuotientSum : ℝ) ≤
      (n : ℝ) * Real.logb (n.minFac : ℝ) (n : ℝ) / (n.minFac : ℝ) :=
  (Nat.cast_le.mpr (primeDivisorQuotientSum_le_arithmeticDerivative n)).trans
    (arithmeticDerivative_le_mul_logb_div_minFac hn)

/-- Concrete equality witness for the DOL bound at `n = 4 = 2 ^ 2`: both sides equal `4` and
`IsPrimePow 4`. -/
theorem arithmeticDerivative_four_eq_dol_bound :
    IsPrimePow (4 : ℕ) ∧
      ((arithmeticDerivative 4 : ℕ) : ℝ) =
        (4 : ℝ) * Real.logb ((4 : ℕ).minFac : ℝ) (4 : ℝ) / ((4 : ℕ).minFac : ℝ) := by
  have hpp : IsPrimePow (4 : ℕ) := ⟨2, 2, prime_two.prime, by omega, by norm_num⟩
  exact ⟨hpp, (arithmeticDerivative_eq_mul_logb_div_minFac_iff (by omega)).mpr hpp⟩

/-- Concrete strict-inequality witness for the DOL bound at `n = 6 = 2 * 3`: `¬ IsPrimePow 6` and
`D(6) = 5 < 6 * log_2(6) / 2`. -/
theorem arithmeticDerivative_six_lt_dol_bound :
    ¬ IsPrimePow (6 : ℕ) ∧
      ((arithmeticDerivative 6 : ℕ) : ℝ) <
        (6 : ℝ) * Real.logb ((6 : ℕ).minFac : ℝ) (6 : ℝ) / ((6 : ℕ).minFac : ℝ) := by
  have hnot : ¬ IsPrimePow (6 : ℕ) := by
    rw [isPrimePow_iff_card_primeFactors_eq_one]
    have hpf : (6 : ℕ).primeFactors = {2, 3} := by
      rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.primeFactors_mul (by norm_num) (by norm_num),
        prime_two.primeFactors, prime_three.primeFactors]
      rfl
    rw [hpf]; decide
  exact ⟨hnot, (arithmeticDerivative_lt_mul_logb_div_minFac_iff (by omega)).mpr hnot⟩

/-- Boundary sharpness witness at `n = 0`: both sides of the DOL equality vanish even though
`¬ IsPrimePow 0`. -/
theorem dol_bound_zero_witness :
    ¬ IsPrimePow (0 : ℕ) ∧
      ((arithmeticDerivative 0 : ℕ) : ℝ) =
        (0 : ℝ) * Real.logb ((0 : ℕ).minFac : ℝ) (0 : ℝ) / ((0 : ℕ).minFac : ℝ) :=
  ⟨not_isPrimePow_zero, by simp⟩

/-- Boundary sharpness witness at `n = 1`: both sides of the DOL equality vanish even though
`¬ IsPrimePow 1`. -/
theorem dol_bound_one_witness :
    ¬ IsPrimePow (1 : ℕ) ∧
      ((arithmeticDerivative 1 : ℕ) : ℝ) =
        (1 : ℝ) * Real.logb ((1 : ℕ).minFac : ℝ) (1 : ℝ) / ((1 : ℕ).minFac : ℝ) :=
  ⟨not_isPrimePow_one, by simp [Real.logb]⟩

end Nat
