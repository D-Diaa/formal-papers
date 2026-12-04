module

public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Nth

import Mathlib.NumberTheory.Bertrand

/-!
# $1$-Indexed Primes and Consecutive-Prime Congruence Strings

This module defines the canonical $1$-indexed prime sequence $p_n = \mathrm{nth}\,\mathrm{Prime}\,
(n - 1)$ (`Nat.nthPrimeOne`), matching the analytic convention $2 = p_1 < p_2 < \dots$, and the
predicates `Nat.HasConsecutivePrimesModEq` and `Nat.HasConsecutivePrimesModOne` asserting that $k$
consecutive primes $p_{m+1}, \dots, p_{m+k}$ lie in a prescribed residue class modulo $q$:

- **The $1$-indexed prime sequence (`Nat.nthPrimeOne`)**: small evaluations $p_0, \dots, p_7$,
  primality, lower bounds, monotonicity on $\mathbb{N}$, strict monotonicity on $\{n \in \mathbb{N}
  \mid 1 \le n\}$, surjectivity onto primes via `Nat.count`, and the Bertrand upper bound
  $p_n \le 2^n$ for $n \ge 1$.
- **Consecutive congruent prime blocks (`Nat.HasConsecutivePrimesModEq`,
  `Nat.HasConsecutivePrimesModOne`)**: decidability, monotonicity in block length, divisibility
  inheritance in the modulus, base-power monotonicity across $b^{n_1} \mid b^{n_2}$, and indexing
  bridges between `Nat.nthPrimeOne` blocks and $0$-indexed `Nat.nth Nat.Prime` blocks.

## Main declarations

- `Nat.nthPrimeOne`, `Nat.strictMonoOn_nthPrimeOne`, `Nat.nthPrimeOne_le_two_pow`: $1$-indexed
  primes $p_n$ and Bertrand's exponential upper bound.
- `Nat.HasConsecutivePrimesModEq`, `Nat.HasConsecutivePrimesModOne`: consecutive-prime congruence
  predicates modulo $q$.
- `Nat.hasConsecutivePrimesModEq_iff_nth`, `Nat.HasConsecutivePrimesModEq.mono_length`,
  `Nat.HasConsecutivePrimesModEq.of_dvd`, `Nat.HasConsecutivePrimesModOne.mono_pow`,
  `Nat.HasConsecutivePrimesModOne.last_modEq`: indexing bridges and structural permanence.
-/

@[expose] public section

namespace Nat

/-! ### The $1$-indexed sequence of prime numbers -/

/-- The $1$-indexed sequence of prime numbers $p_n = \mathrm{nth}\,\mathrm{Prime}\,(n - 1)$,
satisfying $p_1 = 2$, $p_2 = 3$, $p_3 = 5$, and $p_0 = 2$ under natural subtraction. -/
noncomputable def nthPrimeOne (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- Definitional unfolding of `Nat.nthPrimeOne n` as `Nat.nth Nat.Prime (n - 1)`. -/
theorem nthPrimeOne_def (n : ℕ) : nthPrimeOne n = Nat.nth Nat.Prime (n - 1) := rfl

/-- Shifting the $1$-indexed prime sequence by $1$ recovers the $0$-indexed $n$-th prime
`Nat.nth Nat.Prime n`. -/
@[simp, grind =]
theorem nthPrimeOne_succ (n : ℕ) : nthPrimeOne (n + 1) = Nat.nth Nat.Prime n := rfl

/-- Evaluation of `Nat.nthPrimeOne` at an additive index $m + i$. -/
theorem nthPrimeOne_add (m i : ℕ) :
    nthPrimeOne (m + i) = Nat.nth Nat.Prime (m + i - 1) := rfl

/-- At $n = 0$, truncated subtraction gives `nthPrimeOne 0 = 2`. -/
@[simp, grind =]
theorem nthPrimeOne_zero : nthPrimeOne 0 = 2 := nth_prime_zero_eq_two

/-- The first prime in the $1$-indexed prime sequence is $p_1 = 2$. -/
@[grind =]
theorem nthPrimeOne_one : nthPrimeOne 1 = 2 := nth_prime_zero_eq_two

/-- The second prime in the $1$-indexed prime sequence is $p_2 = 3$. -/
@[grind =]
theorem nthPrimeOne_two : nthPrimeOne 2 = 3 := nth_prime_one_eq_three

/-- The third prime in the $1$-indexed prime sequence is $p_3 = 5$. -/
@[grind =]
theorem nthPrimeOne_three : nthPrimeOne 3 = 5 := nth_prime_two_eq_five

/-- The fourth prime in the $1$-indexed prime sequence is $p_4 = 7$. -/
@[grind =]
theorem nthPrimeOne_four : nthPrimeOne 4 = 7 := nth_prime_three_eq_seven

/-- The fifth prime in the $1$-indexed prime sequence is $p_5 = 11$. -/
@[grind =]
theorem nthPrimeOne_five : nthPrimeOne 5 = 11 := nth_prime_four_eq_eleven

/-- The sixth prime in the $1$-indexed prime sequence is $p_6 = 13$. -/
@[grind =]
theorem nthPrimeOne_six : nthPrimeOne 6 = 13 := by
  have h13 : Nat.Prime 13 := by decide
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  rw [nthPrimeOne_def, show 6 - 1 = 5 from rfl, ← hc, nth_count h13]

/-- The seventh prime in the $1$-indexed prime sequence is $p_7 = 17$. -/
@[grind =]
theorem nthPrimeOne_seven : nthPrimeOne 7 = 17 := by
  have h17 : Nat.Prime 17 := by decide
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  rw [nthPrimeOne_def, show 7 - 1 = 6 from rfl, ← hc, nth_count h17]

/-- Every term of the $1$-indexed prime sequence `Nat.nthPrimeOne` is prime. -/
@[simp]
theorem nthPrimeOne_prime (n : ℕ) : (nthPrimeOne n).Prime :=
  nth_mem_of_infinite infinite_setOfPred_prime (n - 1)

/-- Every term of `Nat.nthPrimeOne` is at least $2$. -/
theorem two_le_nthPrimeOne (n : ℕ) : 2 ≤ nthPrimeOne n := (nthPrimeOne_prime n).two_le

/-- Every term of `Nat.nthPrimeOne` is strictly positive. -/
theorem nthPrimeOne_pos (n : ℕ) : 0 < nthPrimeOne n := (nthPrimeOne_prime n).pos

/-- The $1$-indexed prime sequence `Nat.nthPrimeOne` is monotone on $\mathbb{N}$. -/
theorem monotone_nthPrimeOne : Monotone nthPrimeOne :=
  fun _ _ h ↦ (nth_monotone infinite_setOfPred_prime) (Nat.sub_le_sub_right h 1)

/-- Monotonicity of `Nat.nthPrimeOne`: if $m \le n$, then $p_m \le p_n$. -/
theorem nthPrimeOne_le_nthPrimeOne {m n : ℕ} (hmn : m ≤ n) : nthPrimeOne m ≤ nthPrimeOne n :=
  monotone_nthPrimeOne hmn

/-- Strict monotonicity of `Nat.nthPrimeOne` for positive indices: if $1 \le m$ and $m < n$, then
$p_m < p_n$. -/
theorem nthPrimeOne_lt_nthPrimeOne {m n : ℕ} (hm : 1 ≤ m) (hmn : m < n) :
    nthPrimeOne m < nthPrimeOne n :=
  (nth_strictMono infinite_setOfPred_prime) (Nat.sub_lt_sub_right hm hmn)

/-- The $1$-indexed prime sequence `Nat.nthPrimeOne` is strictly monotone on $\{n \in \mathbb{N}
\mid 1 \le n\}$. -/
theorem strictMonoOn_nthPrimeOne : StrictMonoOn nthPrimeOne (Set.Ici 1) :=
  fun _ hm _ _ hmn ↦ nthPrimeOne_lt_nthPrimeOne hm hmn

/-- Every natural number $n$ is bounded above by $p_n$. -/
theorem le_nthPrimeOne (n : ℕ) : n ≤ nthPrimeOne n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hlt : nthPrimeOne n < nthPrimeOne (n + 1) :=
        nthPrimeOne_lt_nthPrimeOne (Nat.one_le_iff_ne_zero.mpr hn) (Nat.lt_succ_self n)
      omega

/-- Evaluating `Nat.nthPrimeOne` at `Nat.count Nat.Prime p + 1` recovers any prime $p$. -/
theorem nthPrimeOne_count_add_one {p : ℕ} (hp : p.Prime) :
    nthPrimeOne (Nat.count Nat.Prime p + 1) = p := nth_count hp

/-- Every prime number $p$ occurs in `Nat.nthPrimeOne` at some positive index $n \ge 1$. -/
theorem exists_nthPrimeOne_eq {p : ℕ} (hp : p.Prime) : ∃ n : ℕ, 1 ≤ n ∧ nthPrimeOne n = p :=
  ⟨Nat.count Nat.Prime p + 1, Nat.le_add_left 1 _, nthPrimeOne_count_add_one hp⟩

/-- Bertrand upper bound for the $1$-indexed prime sequence: for every $n \ge 1$, $p_n \le 2^n$. -/
theorem nthPrimeOne_le_two_pow {n : ℕ} (hn : 1 ≤ n) : nthPrimeOne n ≤ 2 ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
    obtain ⟨p, hp, hgt, hle⟩ :=
      Nat.exists_prime_lt_and_le_two_mul (nthPrimeOne (k + 1)) (nthPrimeOne_pos (k + 1)).ne'
    obtain ⟨m, _, rfl⟩ := exists_nthPrimeOne_eq hp
    have hlt_idx : k + 1 < m := by
      by_contra! hle_idx
      have hmono := nthPrimeOne_le_nthPrimeOne hle_idx
      omega
    calc
      nthPrimeOne (k + 1 + 1) ≤ nthPrimeOne m := nthPrimeOne_le_nthPrimeOne hlt_idx
      _ ≤ 2 * nthPrimeOne (k + 1) := hle
      _ ≤ 2 * 2 ^ (k + 1) := Nat.mul_le_mul_left 2 (ih hk1)
      _ = 2 ^ (k + 1 + 1) := by ring

/-! ### Consecutive congruent prime blocks -/

/-- Predicate asserting that the $k$ consecutive primes $p_{m+1}, \dots, p_{m+k}$ in the $1$-indexed
prime sequence are all congruent to $a$ modulo $q$. -/
def HasConsecutivePrimesModEq (q a k m : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ a [MOD q]

/-- Definitional unfolding of `Nat.HasConsecutivePrimesModEq`. -/
theorem hasConsecutivePrimesModEq_def (q a k m : ℕ) :
    HasConsecutivePrimesModEq q a k m =
      (∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ a [MOD q]) := rfl

/-- Logical equivalence unfolding `Nat.HasConsecutivePrimesModEq`. -/
@[simp, grind =]
theorem hasConsecutivePrimesModEq_iff (q a k m : ℕ) :
    HasConsecutivePrimesModEq q a k m ↔
      ∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ a [MOD q] := Iff.rfl

/-- Equivalence between $1$-indexed `Nat.HasConsecutivePrimesModEq` and $0$-indexed consecutive
blocks of `Nat.nth Nat.Prime`. -/
theorem hasConsecutivePrimesModEq_iff_nth (q a k m : ℕ) :
    HasConsecutivePrimesModEq q a k m ↔
      ∀ j < k, Nat.nth Nat.Prime (m + j) ≡ a [MOD q] := by
  rw [hasConsecutivePrimesModEq_iff]
  constructor
  · intro h j hj
    have hi : j + 1 ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmod := h (j + 1) hi
    rwa [show m + (j + 1) = (m + j) + 1 by omega, nthPrimeOne_succ] at hmod
  · intro h i hi
    rw [Finset.mem_Icc] at hi
    have hj : i - 1 < k := by omega
    have hmod := h (i - 1) hj
    rwa [← nthPrimeOne_succ, show (m + (i - 1)) + 1 = m + i by omega] at hmod

/-- Decidability of `Nat.HasConsecutivePrimesModEq` as a bounded universal quantification over
modular congruences. -/
noncomputable instance instDecidableHasConsecutivePrimesModEq (q a k m : ℕ) :
    Decidable (HasConsecutivePrimesModEq q a k m) := by
  rw [hasConsecutivePrimesModEq_def]
  infer_instance

/-- Decreasing the string length preserves `Nat.HasConsecutivePrimesModEq`. -/
theorem HasConsecutivePrimesModEq.mono_length {q a k₁ k₂ m : ℕ}
    (h : HasConsecutivePrimesModEq q a k₂ m) (hk : k₁ ≤ k₂) :
    HasConsecutivePrimesModEq q a k₁ m := fun i hi ↦ h i (Finset.Icc_subset_Icc_right hk hi)

/-- Replacing the modulus by a divisor preserves `Nat.HasConsecutivePrimesModEq`. -/
theorem HasConsecutivePrimesModEq.of_dvd {q₁ q₂ a k m : ℕ}
    (h : HasConsecutivePrimesModEq q₂ a k m) (hdvd : q₁ ∣ q₂) :
    HasConsecutivePrimesModEq q₁ a k m := fun i hi ↦ (h i hi).of_dvd hdvd

/-- Predicate asserting that the $k$ consecutive primes $p_{m+1}, \dots, p_{m+k}$ in the $1$-indexed
prime sequence are all congruent to $1$ modulo $q$. -/
def HasConsecutivePrimesModOne (q k m : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ 1 [MOD q]

/-- Definitional unfolding of `Nat.HasConsecutivePrimesModOne`. -/
theorem hasConsecutivePrimesModOne_def (q k m : ℕ) :
    HasConsecutivePrimesModOne q k m =
      (∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ 1 [MOD q]) := rfl

/-- Logical equivalence unfolding `Nat.HasConsecutivePrimesModOne`. -/
@[simp, grind =]
theorem hasConsecutivePrimesModOne_iff (q k m : ℕ) :
    HasConsecutivePrimesModOne q k m ↔
      ∀ i ∈ Finset.Icc 1 k, nthPrimeOne (m + i) ≡ 1 [MOD q] := Iff.rfl

/-- `Nat.HasConsecutivePrimesModOne q k m` coincides with `Nat.HasConsecutivePrimesModEq q 1 k m`.
-/
theorem hasConsecutivePrimesModOne_iff_modEq (q k m : ℕ) :
    HasConsecutivePrimesModOne q k m ↔ HasConsecutivePrimesModEq q 1 k m := Iff.rfl

/-- Equivalence between `Nat.HasConsecutivePrimesModOne` and $0$-indexed consecutive blocks of
`Nat.nth Nat.Prime` congruent to $1$ modulo $q$. -/
theorem hasConsecutivePrimesModOne_iff_nth (q k m : ℕ) :
    HasConsecutivePrimesModOne q k m ↔
      ∀ j < k, Nat.nth Nat.Prime (m + j) ≡ 1 [MOD q] :=
  hasConsecutivePrimesModEq_iff_nth q 1 k m

/-- Decidability of `Nat.HasConsecutivePrimesModOne` as a bounded universal quantification over
modular congruences. -/
noncomputable instance instDecidableHasConsecutivePrimesModOne (q k m : ℕ) :
    Decidable (HasConsecutivePrimesModOne q k m) := by
  rw [hasConsecutivePrimesModOne_def]
  infer_instance

/-- Decreasing the string length preserves `Nat.HasConsecutivePrimesModOne`. -/
theorem HasConsecutivePrimesModOne.mono_length {q k₁ k₂ m : ℕ}
    (h : HasConsecutivePrimesModOne q k₂ m) (hk : k₁ ≤ k₂) :
    HasConsecutivePrimesModOne q k₁ m := fun i hi ↦ h i (Finset.Icc_subset_Icc_right hk hi)

/-- Replacing the modulus by a divisor preserves `Nat.HasConsecutivePrimesModOne`. -/
theorem HasConsecutivePrimesModOne.of_dvd {q₁ q₂ k m : ℕ}
    (h : HasConsecutivePrimesModOne q₂ k m) (hdvd : q₁ ∣ q₂) :
    HasConsecutivePrimesModOne q₁ k m := fun i hi ↦ (h i hi).of_dvd hdvd

/-- Monotonicity of `Nat.HasConsecutivePrimesModOne` along base-power moduli: if $n_1 \le n_2$ and
$m$ witnesses $n_2$ consecutive primes congruent to $1$ modulo $b^{n_2}$, then $m$ also witnesses
$n_1$ consecutive primes congruent to $1$ modulo $b^{n_1}$. -/
theorem HasConsecutivePrimesModOne.mono_pow {b n₁ n₂ m : ℕ}
    (h : HasConsecutivePrimesModOne (b ^ n₂) n₂ m) (hn : n₁ ≤ n₂) :
    HasConsecutivePrimesModOne (b ^ n₁) n₁ m := (h.mono_length hn).of_dvd (Nat.pow_dvd_pow b hn)

/-- If $m$ witnesses $k \ge 1$ consecutive primes congruent to $1$ modulo $q$, then the final prime
$p_{m+k}$ in the block satisfies $p_{m+k} \equiv 1 \pmod{q}$. -/
theorem HasConsecutivePrimesModOne.last_modEq {q k m : ℕ} (hk : 1 ≤ k)
    (h : HasConsecutivePrimesModOne q k m) :
    nthPrimeOne (m + k) ≡ 1 [MOD q] := h k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)

end Nat
