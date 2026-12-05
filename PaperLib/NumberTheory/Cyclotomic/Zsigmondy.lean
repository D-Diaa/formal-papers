module

public import PaperLib.NumberTheory.Cyclotomic.Evaluation

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.PrimitivePrimeDivisors.Order
import TauCeti.NumberTheory.PrimitivePrimeDivisors.SmallExponents

/-!
# Zsigmondy's Primitive Prime Divisor Theorem and Bang's Theorem

This module develops Zsigmondy primes (`Nat.IsZsigmondyPrime a n p`, primitive prime divisors of
$a^n - 1$) and Zsigmondy exceptional pairs (`Nat.IsZsigmondyException q N`). Using cyclotomic
evaluations from `PaperLib.NumberTheory.Cyclotomic.Evaluation`, we show that at most one prime
divisor of $\lvert \Phi_n(a) \rvert$ fails to be a Zsigmondy prime for $(a, n)$ and that its square
never divides $\lvert \Phi_n(a) \rvert$ for $n \ne 2$, proving Bang's theorem for $2^m - 1$,
Zsigmondy's theorem for $a^n - 1$ and $a^n + 1$, sharp prime-power exception classifications, and
cyclotomic quotient inequalities.

## Main declarations

- `Nat.IsZsigmondyPrime`, `Nat.IsZsigmondyException`, `Nat.instDecidableIsZsigmondyPrime`:
  Zsigmondy prime and exception predicates with decidability and nontrivial witnesses
  (`Nat.exists_nontrivial_isZsigmondyPrime`, `Nat.exists_nontrivial_not_isZsigmondyPrime`,
  `Nat.exists_nontrivial_isZsigmondyException`, `Nat.exists_nontrivial_not_isZsigmondyException`).
- `Nat.isZsigmondyException_pow_iff`, `Nat.isZsigmondyException_pow_iff_eq_one`,
  `Nat.not_isZsigmondyException_pow_of_two_le`: prime-power exception classification.
- `Nat.isZsigmondyPrime_iff_orderOf_eq_of_pos`, `Nat.isZsigmondyPrime_iff_isPrimitiveRoot_of_pos`,
  `Nat.isZsigmondyPrime_tfae`, `Nat.isZsigmondyPrime_two_pow_iff`,
  `Nat.isZsigmondyPrime_two_right_iff`, `Nat.forall_not_isZsigmondyPrime_two_iff`: multiplicative
  order equivalences and small-exponent reductions.
- `Nat.one_lt_cyclotomicEval`, `Nat.isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval`,
  `Nat.dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime`,
  `Nat.eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime`, `Nat.not_sq_dvd_cyclotomicEval`,
  `Nat.IsZsigmondyPrime.dvd_cyclotomicEval`: cyclotomic divisibility and non-primitive uniqueness.
- `Nat.exists_isZsigmondyPrime_two`, `Nat.zsigmondyPrime`, `Nat.zsigmondyPrime_def`,
  `Nat.zsigmondyPrime_two_ne_of_ne`, `Nat.exists_isZsigmondyPrime_of_three_le`,
  `Nat.forall_not_isZsigmondyPrime_iff`, `Nat.forall_not_isZsigmondyPrime_tfae`,
  `Nat.exists_isZsigmondyPrime_tfae`, `Nat.exists_isZsigmondyPrime_iff`,
  `Nat.exists_isZsigmondyPrime_iff_not_isZsigmondyException`, `Nat.exists_isZsigmondyPrime_pow_iff`,
  `Nat.exists_isZsigmondyPrime_two_mul_and_dvd_pow_add_one`,
  `Nat.mul_lt_sub_one_mul_div_pow_sub_one`, `Nat.lt_one_sub_inv_mul_div_pow_sub_one_real`:
  Bang's theorem, Zsigmondy's theorem, and prime-power quotient bounds.
-/

public section

namespace Nat

section DefinitionsAndExceptions

/-- A natural number $p$ is a *Zsigmondy prime* for $(a, n)$ if $a \ge 1$, $n > 0$, $p$ is prime,
$p \mid a^n - 1$, and $p \nmid a^k - 1$ for all $0 < k < n$. -/
@[expose]
def IsZsigmondyPrime (a n p : ℕ) : Prop :=
  1 ≤ a ∧ 0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ a ^ k - 1

/-- Characterization of `Nat.IsZsigmondyPrime` by primality, divisibility, and minimality. -/
@[grind =] theorem isZsigmondyPrime_iff {a n p : ℕ} :
    IsZsigmondyPrime a n p ↔
      1 ≤ a ∧ 0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k : ℕ, 0 < k → k < n → ¬ p ∣ a ^ k - 1 :=
  Iff.rfl

/-- Decidability of `Nat.IsZsigmondyPrime` by bounded quantification over $k < n$. -/
@[expose, instance_reducible]
def instDecidableIsZsigmondyPrime (a n p : ℕ) : Decidable (IsZsigmondyPrime a n p) :=
  decidable_of_iff
    (1 ≤ a ∧ 0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ k < n, 0 < k → ¬ p ∣ a ^ k - 1)
    ⟨fun ⟨ha, hn, hp, hdvd, hnot⟩ ↦ ⟨ha, hn, hp, hdvd, fun k hk0 hkn ↦ hnot k hkn hk0⟩,
     fun ⟨ha, hn, hp, hdvd, hnot⟩ ↦ ⟨ha, hn, hp, hdvd, fun k hkn hk0 ↦ hnot k hk0 hkn⟩⟩

attribute [instance] instDecidableIsZsigmondyPrime
/-- A pair $(q, N)$ is a *Zsigmondy exception* if either $N = 2$ and $q = 2^i - 1$ for some
$i \ge 2$, or $N = 6$ and $q = 2$. -/
@[expose]
def IsZsigmondyException (q N : ℕ) : Prop :=
  (N = 2 ∧ ∃ i : ℕ, 2 ≤ i ∧ q = 2 ^ i - 1) ∨ (N = 6 ∧ q = 2)

/-- Characterization of `Nat.IsZsigmondyException` as Mersenne ($N = 2$) or $(2, 6)$. -/
@[grind =] theorem isZsigmondyException_iff {q N : ℕ} :
    IsZsigmondyException q N ↔
      (N = 2 ∧ ∃ i : ℕ, 2 ≤ i ∧ q = 2 ^ i - 1) ∨ (N = 6 ∧ q = 2) :=
  Iff.rfl

private lemma prime_pow_eq_two_iff {p a : ℕ} (hp : p.Prime) : p ^ a = 2 ↔ p = 2 ∧ a = 1 := by
  refine ⟨fun h ↦ ?_, fun ⟨hp2, ha1⟩ ↦ by rw [hp2, ha1, pow_one]⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at h
  have hp2 : p = 2 :=
    ((Nat.dvd_prime prime_two).mp (h ▸ dvd_pow_self p ha0)).resolve_left hp.ne_one
  refine ⟨hp2, ?_⟩; rw [hp2] at h; by_contra ha1
  have hge : 2 ^ 2 ≤ 2 ^ a := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega

/-- For a prime $p$, $(p^a, N)$ is a Zsigmondy exception iff either $N = 2$ and $p^a = 2^i - 1$
($i \ge 2$) or $N = 6, p = 2, a = 1$. -/
theorem isZsigmondyException_pow_iff {p a N : ℕ} (hp : p.Prime) :
    IsZsigmondyException (p ^ a) N ↔
      (N = 2 ∧ ∃ i : ℕ, 2 ≤ i ∧ p ^ a = 2 ^ i - 1) ∨ (N = 6 ∧ p = 2 ∧ a = 1) := by
  simp only [isZsigmondyException_iff, prime_pow_eq_two_iff hp]

/-- Catalan–Mersenne rigidity: if a prime power $p^a$ equals $2^i - 1$ with $i \ge 2$, then
$a = 1$. -/
theorem eq_one_of_prime_pow_eq_two_pow_sub_one {p a i : ℕ} (hp : p.Prime) (hi : 2 ≤ i)
    (h : p ^ a = 2 ^ i - 1) : a = 1 := by
  have hi_pow : 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  have ha0 : a ≠ 0 := by rintro rfl; rw [pow_zero] at h; omega
  have hmod4_rhs : (2 ^ i - 1) % 4 = 3 := by
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 2 := ⟨i - 2, by omega⟩
    have hm : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have hm_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hp_ne2 : p ≠ 2 := by rintro rfl; have hdvd2 : 2 ∣ 2 ^ a := dvd_pow_self 2 ha0; omega
  have hodd_a : Odd a := by
    rw [← Nat.not_even_iff_odd]; rintro ⟨k, rfl⟩
    obtain ⟨m, rfl⟩ := hp.odd_of_ne_two hp_ne2
    have hp4 : (2 * m + 1) ^ 2 % 4 = 1 := by
      rw [show (2 * m + 1) ^ 2 = 4 * (m ^ 2 + m) + 1 by ring]; omega
    have hpa4 : (2 * m + 1) ^ (k + k) % 4 = 1 := by
      rw [← two_mul, pow_mul, Nat.pow_mod, hp4, one_pow]; rfl
    omega
  rcases hodd_a with ⟨k, rfl⟩
  by_contra ha1
  have hk1 : 1 ≤ k := by omega
  have hdvd : p + 1 ∣ 2 ^ i := by
    have hz : ((p ^ (2 * k + 1) + 1 : ℕ) : ZMod (p + 1)) = 0 := by
      have hp_neg : (p : ZMod (p + 1)) = -1 := by
        have h0 : ((p + 1 : ℕ) : ZMod (p + 1)) = 0 := ZMod.natCast_self (p + 1)
        push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
      push_cast; rw [hp_neg, Odd.neg_one_pow ⟨k, rfl⟩, neg_add_cancel]
    have hm := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rwa [h, Nat.sub_add_cancel (by omega)] at hm
  obtain ⟨j, -, hj_eq⟩ := (Nat.dvd_prime_pow prime_two).mp hdvd
  have hp2 := hp.two_le
  have hj2 : 2 ≤ j := by by_contra! hj1; interval_cases j <;> omega
  have hp_eq : p = 2 ^ j - 1 := by omega
  have hlt_pow : 2 ^ j < 2 ^ i := by
    have hp3 : p < p ^ (2 * k + 1) := by
      simpa using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < 2 * k + 1)
    omega
  have hj_lt_i : j < i := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_pow
  have hdvd_j1 : 2 ^ (j + 1) ∣ (2 ^ j - 1) ^ (2 * k + 1) + 1 := by
    rw [← hp_eq, show p ^ (2 * k + 1) + 1 = 2 ^ i by omega]
    exact Nat.pow_dvd_pow 2 hj_lt_i
  have hz : (((2 ^ j - 1) ^ (2 * k + 1) + 1 : ℕ) : ZMod (2 ^ (j + 1))) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_j1
  have h1j : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have h2j1_zero : (2 : ZMod (2 ^ (j + 1))) ^ (j + 1) = 0 := by
    rw [← Nat.cast_ofNat (R := ZMod (2 ^ (j + 1))), ← Nat.cast_pow, ZMod.natCast_self]
  have hsq1 : ((2 ^ j - 1 : ℕ) : ZMod (2 ^ (j + 1))) ^ 2 = 1 := by
    rw [Nat.cast_sub h1j, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h2j_zero : ((2 : ZMod (2 ^ (j + 1))) ^ j) ^ 2 = 0 := by
      rw [← _root_.pow_mul, show j * 2 = (j + 1) + (j - 1) by omega,
        _root_.pow_add _ (j + 1) (j - 1), h2j1_zero, zero_mul]
    have h2j1_mul : 2 * (2 : ZMod (2 ^ (j + 1))) ^ j = 0 := by
      rwa [← _root_.pow_succ' (2 : ZMod (2 ^ (j + 1))) j]
    linear_combination h2j_zero - h2j1_mul
  rw [Nat.cast_add, Nat.cast_pow, _root_.pow_add _ (2 * k) 1, _root_.pow_mul _ 2 k, hsq1,
    _root_.one_pow, one_mul, _root_.pow_one, Nat.cast_sub h1j, Nat.cast_one, sub_add_cancel] at hz
  have hdvd_bad : 2 ^ (j + 1) ∣ 2 ^ j := (ZMod.natCast_eq_zero_iff _ _).mp hz
  have hle_bad := Nat.le_of_dvd h1j hdvd_bad
  rw [pow_succ] at hle_bad; omega

/-- Sharp characterization of prime-power Zsigmondy exceptions: $(p^a, N)$ is exceptional iff
$a = 1$ and either $N = 2$ with $p = 2^i - 1$ ($i \ge 2$) or $N = 6$ with $p = 2$. -/
theorem isZsigmondyException_pow_iff_eq_one {p a N : ℕ} (hp : p.Prime) :
    IsZsigmondyException (p ^ a) N ↔
      a = 1 ∧ ((N = 2 ∧ ∃ i : ℕ, 2 ≤ i ∧ p = 2 ^ i - 1) ∨ (N = 6 ∧ p = 2)) := by
  rw [isZsigmondyException_pow_iff hp]
  refine ⟨?_, ?_⟩
  · rintro (⟨rfl, i, hi, hpa⟩ | ⟨rfl, rfl, rfl⟩)
    · obtain rfl := eq_one_of_prime_pow_eq_two_pow_sub_one hp hi hpa
      exact ⟨rfl, Or.inl ⟨rfl, i, hi, by simpa using hpa⟩⟩
    · exact ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨rfl, ⟨rfl, i, hi, hp_eq⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨rfl, i, hi, by rw [pow_one, hp_eq]⟩
    · exact Or.inr ⟨rfl, rfl, rfl⟩

/-- No proper prime power $p^a$ ($a \ge 2$) is ever a Zsigmondy exception. -/
theorem not_isZsigmondyException_pow_of_two_le {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (N : ℕ) :
    ¬ IsZsigmondyException (p ^ a) N := by
  rw [isZsigmondyException_pow_iff_eq_one hp]; rintro ⟨ha1, -⟩; omega

/-- Concrete positive witness: $3$ is a Zsigmondy prime for $(2, 2)$. -/
theorem isZsigmondyPrime_two_two_three : IsZsigmondyPrime 2 2 3 := by decide

/-- Concrete exceptional witness: $(2, 6)$ satisfies `Nat.IsZsigmondyException`. -/
theorem isZsigmondyException_two_six : IsZsigmondyException 2 6 := Or.inr ⟨rfl, rfl⟩

/-- Concrete non-exceptional witness: $(2, 2)$ does not satisfy `Nat.IsZsigmondyException`. -/
theorem not_isZsigmondyException_two_two : ¬ IsZsigmondyException 2 2 := by
  rintro (⟨-, i, hi, _⟩ | ⟨_, -⟩)
  · have hge : 4 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hi; omega
  · omega

/-- Nontrivial positive witness for `Nat.IsZsigmondyPrime` with nontrivial `ZMod p`. -/
theorem exists_nontrivial_isZsigmondyPrime :
    ∃ a n p : ℕ, Nontrivial (ZMod p) ∧ 2 ≤ a ∧ 2 ≤ n ∧ IsZsigmondyPrime a n p :=
  ⟨2, 2, 3, ZMod.nontrivial_iff.mpr (by decide), by decide, by decide,
    isZsigmondyPrime_two_two_three⟩

/-- Nontrivial positive witness for `Nat.IsZsigmondyException` over nontrivial `ZMod` carriers. -/
theorem exists_nontrivial_isZsigmondyException :
    ∃ q N : ℕ, Nontrivial (ZMod q) ∧ Nontrivial (ZMod N) ∧ IsZsigmondyException q N :=
  ⟨2, 6, ZMod.nontrivial_iff.mpr (by decide), ZMod.nontrivial_iff.mpr (by decide),
    isZsigmondyException_two_six⟩

/-- Nontrivial negative witness for `Nat.IsZsigmondyException` over nontrivial `ZMod` carriers. -/
theorem exists_nontrivial_not_isZsigmondyException :
    ∃ q N : ℕ, Nontrivial (ZMod q) ∧ Nontrivial (ZMod N) ∧ ¬ IsZsigmondyException q N :=
  ⟨2, 2, ZMod.nontrivial_iff.mpr (by decide), ZMod.nontrivial_iff.mpr (by decide),
    not_isZsigmondyException_two_two⟩
end DefinitionsAndExceptions

section OrderAndSmallExponents
namespace IsZsigmondyPrime
variable {a n p : ℕ}
/-- A Zsigmondy prime for $(a, n)$ has $1 \le a$. -/
theorem one_le (h : IsZsigmondyPrime a n p) : 1 ≤ a := h.1

/-- A Zsigmondy prime for $(a, n)$ has $0 < n$. -/
theorem pos (h : IsZsigmondyPrime a n p) : 0 < n := h.2.1

/-- A Zsigmondy prime $p$ is prime. -/
theorem prime (h : IsZsigmondyPrime a n p) : p.Prime := h.2.2.1

/-- A Zsigmondy prime $p$ for $(a, n)$ divides $a^n - 1$. -/
theorem dvd (h : IsZsigmondyPrime a n p) : p ∣ a ^ n - 1 := h.2.2.2.1

/-- A Zsigmondy prime $p$ for $(a, n)$ divides no $a^k - 1$ with $0 < k < n$. -/
theorem not_dvd_of_lt {k : ℕ} (h : IsZsigmondyPrime a n p) (hk0 : 0 < k) (hkn : k < n) :
    ¬ p ∣ a ^ k - 1 := h.2.2.2.2 k hk0 hkn

/-- A Zsigmondy prime $p$ for $(a, n)$ does not divide the base $a$. -/
theorem not_dvd_base (h : IsZsigmondyPrime a n p) : ¬ p ∣ a :=
  not_dvd_of_dvd_pow_sub_one h.prime h.pos h.one_le h.dvd

/-- For any Zsigmondy prime $p$ for $(a, n)$, $(a : \mathrm{ZMod}\,p) \ne 0$. -/
theorem natCast_ne_zero_zmod (h : IsZsigmondyPrime a n p) : (a : ZMod p) ≠ 0 :=
  mt (ZMod.natCast_eq_zero_iff a p).mp h.not_dvd_base
end IsZsigmondyPrime

/-- For $a \ge 1$, $n > 0$, and prime $p$, `Nat.IsZsigmondyPrime a n p` iff
`orderOf (a : ZMod p) = n`. -/
theorem isZsigmondyPrime_iff_orderOf_eq_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ orderOf (a : ZMod p) = n := by
  have hiff : ∀ k : ℕ, p ∣ a ^ k - 1 ↔ (a : ZMod p) ^ k = 1 := fun k ↦ by
    rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha, orderOf_dvd_iff_pow_eq_one]
  rw [isZsigmondyPrime_iff, orderOf_eq_iff hn]
  exact ⟨fun ⟨_, _, _, hdvd, hnot⟩ ↦
      ⟨(hiff n).mp hdvd, fun k hkn hk0 ↦ mt (hiff k).mpr (hnot k hk0 hkn)⟩,
    fun ⟨hpow, hnot⟩ ↦
      ⟨ha, hn, hp, (hiff n).mpr hpow, fun k hk0 hkn ↦ mt (hiff k).mp (hnot k hkn hk0)⟩⟩

/-- For $a \ge 1$, $n > 0$, and prime $p$, `Nat.IsZsigmondyPrime a n p` iff `(a : ZMod p)` is a
primitive $n$-th root of unity. -/
theorem isZsigmondyPrime_iff_isPrimitiveRoot_of_pos {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n)
    (hp : p.Prime) : IsZsigmondyPrime a n p ↔ IsPrimitiveRoot (a : ZMod p) n := by
  rw [isZsigmondyPrime_iff_orderOf_eq_of_pos ha hn hp, IsPrimitiveRoot.iff_orderOf]

namespace IsZsigmondyPrime
variable {a n p : ℕ}
/-- If $p$ is a Zsigmondy prime for $(a, n)$, then `orderOf (a : ZMod p) = n`. -/
theorem orderOf_eq (h : IsZsigmondyPrime a n p) : orderOf (a : ZMod p) = n :=
  (isZsigmondyPrime_iff_orderOf_eq_of_pos h.one_le h.pos h.prime).mp h

/-- If $p$ is a Zsigmondy prime for $(a, n)$, then `(a : ZMod p)` is a primitive $n$-th root of
unity. -/
theorem isPrimitiveRoot (h : IsZsigmondyPrime a n p) : IsPrimitiveRoot (a : ZMod p) n :=
  IsPrimitiveRoot.iff_orderOf.mpr h.orderOf_eq

/-- If $p$ is a Zsigmondy prime for $(a, n)$, then $p \mid a^m - 1 \iff n \mid m$. -/
theorem dvd_pow_sub_one_iff_dvd {m : ℕ} (h : IsZsigmondyPrime a n p) :
    p ∣ a ^ m - 1 ↔ n ∣ m := by
  rw [ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd h.one_le, h.orderOf_eq]

/-- If $p$ is a Zsigmondy prime for $(a, n)$, then $n \mid p - 1$. -/
theorem dvd_sub_one (h : IsZsigmondyPrime a n p) : n ∣ p - 1 :=
  h.prime.dvd_sub_one_of_primitive (a := a) (b := 1) h.pos (by simpa using h.dvd)
    (fun k hk0 hkn ↦ by simpa using h.not_dvd_of_lt hk0 hkn)

/-- Every Zsigmondy prime $p$ for $(a, n)$ satisfies $n < p$. -/
theorem lt_prime (h : IsZsigmondyPrime a n p) : n < p :=
  h.prime.exponent_lt_of_primitive (a := a) (b := 1) (by simpa using h.dvd)
    (fun k hk0 hkn ↦ by simpa using h.not_dvd_of_lt hk0 hkn)

/-- If $p$ is a Zsigmondy prime for $(a, n)$ with $n \ge 2$, then $2 < p$. -/
theorem two_lt_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : 2 < p :=
  lt_of_le_of_lt hn h.lt_prime

/-- If $p$ is a Zsigmondy prime for $(a, n)$ with $n \ge 2$, then $p \ne 2$. -/
theorem ne_two_of_two_le (h : IsZsigmondyPrime a n p) (hn : 2 ≤ n) : p ≠ 2 :=
  (h.two_lt_of_two_le hn).ne'

/-- Uniqueness of the exponent for a given base $a$ and Zsigmondy prime $p$. -/
theorem eq_of_eq {n₁ n₂ : ℕ} (h₁ : IsZsigmondyPrime a n₁ p) (h₂ : IsZsigmondyPrime a n₂ p) :
    n₁ = n₂ := by rw [← h₁.orderOf_eq, ← h₂.orderOf_eq]

/-- Zsigmondy primes for base $a$ at distinct exponents are distinct. -/
theorem ne_of_ne {n₁ n₂ p₁ p₂ : ℕ} (h₁ : IsZsigmondyPrime a n₁ p₁) (h₂ : IsZsigmondyPrime a n₂ p₂)
    (hn : n₁ ≠ n₂) : p₁ ≠ p₂ := by rintro rfl; exact hn (h₁.eq_of_eq h₂)

/-- Every Zsigmondy prime for $(2, m)$ satisfies $2 \le m$. -/
theorem two_le_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : 2 ≤ m := by
  by_contra! hm; have hpos := h.pos; obtain rfl : m = 1 := by omega
  exact h.prime.not_dvd_one h.dvd

/-- Every Zsigmondy prime for $(2, m)$ is odd ($p \ne 2$). -/
theorem ne_two_of_two {m : ℕ} (h : IsZsigmondyPrime 2 m p) : p ≠ 2 :=
  h.ne_two_of_two_le h.two_le_of_two
end IsZsigmondyPrime

/-- Maximal-proper-divisor criterion for `Nat.IsZsigmondyPrime` ($a \ge 1$). -/
theorem isZsigmondyPrime_iff_forall_prime_dvd {a n p : ℕ} (ha : 1 ≤ a) :
    IsZsigmondyPrime a n p ↔
      0 < n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧ ∀ q : ℕ, q.Prime → q ∣ n → ¬ p ∣ a ^ (n / q) - 1 := by
  refine ⟨fun ⟨_, hn, hp, hdvd, hnot⟩ ↦ ⟨hn, hp, hdvd, fun q hq hqn ↦
      hnot (n / q) (Nat.div_pos (Nat.le_of_dvd hn hqn) hq.pos) (Nat.div_lt_self hn hq.one_lt)⟩,
    fun ⟨hn, hp, hdvd, hqnot⟩ ↦ ⟨ha, hn, hp, hdvd, fun k hk0 hklt hkdvd ↦ ?_⟩⟩
  set d := orderOf (a : ZMod p)
  have hn_ord : d ∣ n := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha n).mp hdvd
  have hk_ord : d ∣ k := (ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha k).mp hkdvd
  have hd_lt : d < n := lt_of_le_of_lt (Nat.le_of_dvd hk0 hk_ord) hklt
  have h1lt : 1 < n / d := by rw [Nat.lt_div_iff_mul_lt' hn_ord]; simpa using hd_lt
  set q := (n / d).minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨m, hm⟩ := Nat.minFac_dvd (n / d)
  have hn_eq : n = d * q * m := by rw [← Nat.mul_div_cancel' hn_ord, hm, mul_assoc]
  have hq_dvd_n : q ∣ n := ⟨d * m, by rw [hn_eq]; ring⟩
  have hd_dvd_nq : d ∣ n / q :=
    ⟨m, by rw [show n = q * (d * m) by rw [hn_eq]; ring, Nat.mul_div_cancel_left _ hq_prime.pos]⟩
  exact hqnot q hq_prime hq_dvd_n
    ((ZMod.dvd_pow_sub_one_iff_orderOf_natCast_dvd ha (n / q)).mpr hd_dvd_nq)

/-- Five-way `List.TFAE` equivalence between `Nat.IsZsigmondyPrime`, multiplicative order,
coprimality plus order, primitive roots in `ZMod p`, and prime-divisor testing ($a \ge 1$,
$n > 0$, prime $p$). -/
theorem isZsigmondyPrime_tfae {a n p : ℕ} (ha : 1 ≤ a) (hn : 0 < n) (hp : p.Prime) :
    List.TFAE [IsZsigmondyPrime a n p, orderOf (a : ZMod p) = n,
      ¬ p ∣ a ∧ orderOf (a : ZMod p) = n, IsPrimitiveRoot (a : ZMod p) n,
      p ∣ a ^ n - 1 ∧ ∀ q : ℕ, q.Prime → q ∣ n → ¬ p ∣ a ^ (n / q) - 1] := by
  tfae_have 1 ↔ 2 := isZsigmondyPrime_iff_orderOf_eq_of_pos ha hn hp
  tfae_have 1 ↔ 3 := ⟨fun h ↦ ⟨h.not_dvd_base, h.orderOf_eq⟩,
    fun h ↦ (isZsigmondyPrime_iff_orderOf_eq_of_pos ha hn hp).mpr h.2⟩
  tfae_have 1 ↔ 4 := isZsigmondyPrime_iff_isPrimitiveRoot_of_pos ha hn hp
  tfae_have 1 ↔ 5 := (isZsigmondyPrime_iff_forall_prime_dvd ha).trans
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨hn, hp, h⟩⟩
  tfae_finish

/-- For $j \ge 1$, $p$ is a Zsigmondy prime for $(2, 2^j)$ iff $p$ is prime and
$p \mid 2^{2^{j-1}} + 1$. -/
theorem isZsigmondyPrime_two_pow_iff {j p : ℕ} (hj : 1 ≤ j) :
    IsZsigmondyPrime 2 (2 ^ j) p ↔ p.Prime ∧ p ∣ 2 ^ (2 ^ (j - 1)) + 1 := by
  have hj' : 2 ^ j = 2 ^ (j - 1) * 2 := by conv_lhs => rw [← Nat.sub_add_cancel hj, pow_succ]
  have hpow : 2 ^ (2 ^ j) - 1 = (2 ^ (2 ^ (j - 1)) + 1) * (2 ^ (2 ^ (j - 1)) - 1) := by
    symm; rw [← Nat.sq_sub_sq, one_pow, ← pow_mul, ← hj']
  rw [isZsigmondyPrime_iff_forall_prime_dvd (by decide)]
  refine ⟨fun ⟨_, hp, hdvd, hnot⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hdvd⟩ ↦ ⟨by positivity, hp, ?_, ?_⟩⟩
  · rw [hpow] at hdvd
    refine (hp.dvd_mul.mp hdvd).resolve_right ?_
    have hnot2 := hnot 2 prime_two (dvd_pow_self 2 (by omega))
    rwa [hj', Nat.mul_div_cancel _ two_pos] at hnot2
  · rw [hpow]; exact dvd_mul_of_dvd_left hdvd _
  · intro q hq hq_dvd
    obtain rfl : q = 2 :=
      ((Nat.dvd_prime prime_two).mp (hq.dvd_of_dvd_pow hq_dvd)).resolve_left hq.ne_one
    rw [hj', Nat.mul_div_cancel _ two_pos]
    intro hdvd_sub
    have hdvd2 : p ∣ 2 ^ (2 ^ (j - 1)) + 1 - (2 ^ (2 ^ (j - 1)) - 1) := Nat.dvd_sub hdvd hdvd_sub
    have h1pow : 1 ≤ 2 ^ (2 ^ (j - 1)) := Nat.one_le_two_pow
    rw [show 2 ^ (2 ^ (j - 1)) + 1 - (2 ^ (2 ^ (j - 1)) - 1) = 2 by omega] at hdvd2
    obtain rfl : p = 2 := ((Nat.dvd_prime prime_two).mp hdvd2).resolve_left hp.ne_one
    have h2dvd : 2 ∣ 2 ^ (2 ^ (j - 1)) := dvd_pow_self 2 (by positivity)
    omega

/-- If $p$ is a Zsigmondy prime for $(2, 2^j)$ ($j \ge 1$), then $p \mid 2^{2^{j-1}} + 1$. -/
theorem IsZsigmondyPrime.dvd_two_pow_add_one {j p : ℕ} (hj : 1 ≤ j)
    (h : IsZsigmondyPrime 2 (2 ^ j) p) : p ∣ 2 ^ (2 ^ (j - 1)) + 1 :=
  ((isZsigmondyPrime_two_pow_iff hj).mp h).2

/-- If $p$ is a Zsigmondy prime for $(2, 2^j)$ ($j \ge 1$), then
`(2 : ZMod p) ^ (2 ^ (j - 1)) = -1`. -/
theorem IsZsigmondyPrime.two_pow_eq_neg_one {j p : ℕ} (hj : 1 ≤ j)
    (h : IsZsigmondyPrime 2 (2 ^ j) p) : (2 : ZMod p) ^ (2 ^ (j - 1)) = -1 := by
  have hdvd : ((2 ^ (2 ^ (j - 1)) + 1 : ℕ) : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p).mpr (h.dvd_two_pow_add_one hj)
  rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, add_eq_zero_iff_eq_neg] at hdvd

/-- Negative witness at $(2, 6)$: no prime is a Zsigmondy prime for $(2, 6)$. -/
theorem not_isZsigmondyPrime_two_six (p : ℕ) : ¬ IsZsigmondyPrime 2 6 p := by
  rintro ⟨-, -, hp, hdvd, hnot⟩
  exact TauCeti.not_exists_prime_dvd_two_pow_six_sub_one_pow_six
    ⟨p, hp, by simpa using hdvd, fun k hk0 hkn ↦ by simpa using hnot k hk0 hkn⟩

/-- Nontrivial negative witness for `Nat.IsZsigmondyPrime`: $7$ is prime and divides $2^6 - 1$
with nontrivial `ZMod 7`, yet `¬ IsZsigmondyPrime 2 6 7`. -/
theorem exists_nontrivial_not_isZsigmondyPrime :
    ∃ a n p : ℕ, Nontrivial (ZMod p) ∧ 2 ≤ a ∧ 2 ≤ n ∧ p.Prime ∧ p ∣ a ^ n - 1 ∧
      ¬ IsZsigmondyPrime a n p :=
  ⟨2, 6, 7, ZMod.nontrivial_iff.mpr (by decide), by decide, by decide, by decide, by decide,
    not_isZsigmondyPrime_two_six 7⟩

/-- For $a \ge 1$, $p$ is a Zsigmondy prime for $(a, 2)$ iff $p \ne 2$ is an odd prime dividing
$a + 1$. -/
theorem isZsigmondyPrime_two_right_iff {a p : ℕ} (ha : 1 ≤ a) :
    IsZsigmondyPrime a 2 p ↔ p.Prime ∧ p ≠ 2 ∧ p ∣ a + 1 := by
  have hsq : a ^ 2 - 1 = (a + 1) * (a - 1) := by simpa using Nat.sq_sub_sq a 1
  rw [isZsigmondyPrime_iff_forall_prime_dvd ha]
  refine ⟨fun h ↦ ?_, fun ⟨hp, hp2, hdvd⟩ ↦ ⟨by decide, hp, ?_, ?_⟩⟩
  · have hprim : IsZsigmondyPrime a 2 p := (isZsigmondyPrime_iff_forall_prime_dvd ha).mpr h
    obtain ⟨_, hp, hdvd, hnot⟩ := h; rw [hsq] at hdvd
    have hnot1 : ¬ p ∣ a - 1 := by simpa using hnot 2 prime_two dvd_rfl
    exact ⟨hp, hprim.ne_two_of_two_le (by decide), (hp.dvd_mul.mp hdvd).resolve_right hnot1⟩
  · rw [hsq]; exact dvd_mul_of_dvd_left hdvd (a - 1)
  · intro q hq hq2
    obtain rfl : q = 2 := ((Nat.dvd_prime prime_two).mp hq2).resolve_left hq.ne_one
    simp only [Nat.div_self (by decide : 0 < 2), pow_one]; intro hdvd_sub
    have hdvd2 : p ∣ a + 1 - (a - 1) := Nat.dvd_sub hdvd hdvd_sub
    rw [show a + 1 - (a - 1) = 2 by omega] at hdvd2
    exact hp2 (((Nat.dvd_prime prime_two).mp hdvd2).resolve_left hp.ne_one)

/-- For $a > 1$, $(a, 2)$ has no Zsigmondy prime iff $a = 2^k - 1$ for some $k > 0$. -/
theorem forall_not_isZsigmondyPrime_two_iff {a : ℕ} (ha : 1 < a) :
    (∀ p, ¬ IsZsigmondyPrime a 2 p) ↔ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1 := by
  have htau :=
    (TauCeti.exists_prime_dvd_sq_sub_sq_iff (a := a) (b := 1) ha.le (coprime_one_right a)).not
  push Not at htau
  refine ⟨fun h ↦ ?_, fun ⟨k, _, hk⟩ p hp ↦ ?_⟩
  · obtain ⟨k, hk⟩ := htau.mp fun p hp hdvd ↦ by
      have hn : ¬ IsZsigmondyPrime a 2 p := h p
      rw [isZsigmondyPrime_iff] at hn; push Not at hn
      simpa using hn ha.le (by decide) hp (by simpa using hdvd)
    refine ⟨k, ?_, by omega⟩
    by_contra hk0; rw [show k = 0 by omega, pow_zero] at hk; omega
  · have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    obtain ⟨m, hm0, hm2, hmdvd⟩ := htau.mpr ⟨k, by omega⟩ p hp.prime (by simpa using hp.dvd)
    exact hp.not_dvd_of_lt hm0 hm2 (by simpa using hmdvd)
end OrderAndSmallExponents

section CyclotomicDivisibility
/-- For $a > 1$ and $n > 1$, `1 < Nat.cyclotomicEval n a`. -/
theorem one_lt_cyclotomicEval {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    1 < cyclotomicEval n a := by
  have hlt : a - 1 < cyclotomicEval n a := by
    rw [cyclotomicEval_def]; exact Polynomial.sub_one_lt_natAbs_cyclotomic_eval hn (by omega)
  omega

/-- If a prime $p$ divides `Nat.cyclotomicEval n a` ($a > 1, n \ne 0$), then $p$ is a Zsigmondy
prime for `(a, ordCompl[p] n)`. -/
theorem isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval {a n p : ℕ} (ha : 1 < a) (hn : n ≠ 0)
    (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a) : IsZsigmondyPrime a (ordCompl[p] n) p := by
  rw [isZsigmondyPrime_iff_isPrimitiveRoot_of_pos (by omega) (Nat.ordCompl_pos p hn) hp]
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero ((ordCompl[p] n : ℕ) : ZMod p) :=
    ⟨mt (ZMod.natCast_eq_zero_iff _ p).mp (Nat.not_dvd_ordCompl hp hn)⟩
  have hroot : (Polynomial.cyclotomic n (ZMod p)).IsRoot (a : ZMod p) := by
    have heval := Polynomial.cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom (ZMod p))
    simp only [Int.coe_castRingHom, Int.cast_natCast] at heval
    rw [Polynomial.IsRoot.def, heval, ← intCast_cyclotomicEval ha.le, Int.cast_natCast,
      ZMod.natCast_eq_zero_iff]
    exact hdvd
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hroot
  exact (Polynomial.isRoot_cyclotomic_prime_pow_mul_iff_of_charP (R := ZMod p)).mp hroot

/-- Any prime divisor $p$ of `Nat.cyclotomicEval n a` ($a > 1, n \ne 0$) that is not a Zsigmondy
prime for $(a, n)$ must divide $n$. -/
theorem dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime {a n p : ℕ} (ha : 1 < a)
    (hn : n ≠ 0) (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a)
    (hnot : ¬ IsZsigmondyPrime a n p) : p ∣ n := by
  by_contra hpn
  have heq : ordCompl[p] n = n := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd n hp).mpr (Or.inr hpn)
  exact hnot (heq ▸ isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp hdvd)

private lemma prime_le_of_dvd_of_ordCompl_lt {n p q : ℕ} (hn : n ≠ 0) (hq : q.Prime) (hqn : q ∣ n)
    (hlt : ordCompl[p] n < p) : q ≤ p := by
  rw [← Nat.ordProj_mul_ordCompl_eq_self n p] at hqn
  rcases hq.dvd_mul.mp hqn with hq_proj | hq_compl
  · exact Nat.le_of_dvd (Nat.zero_lt_of_lt hlt) (hq.dvd_of_dvd_pow hq_proj)
  · exact (Nat.le_of_dvd (Nat.ordCompl_pos p hn) hq_compl).trans hlt.le

/-- Uniqueness of the non-primitive prime divisor of `Nat.cyclotomicEval n a` ($a > 1, n \ne 0$). -/
theorem eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime {a n p₁ p₂ : ℕ} (ha : 1 < a)
    (hn : n ≠ 0) (hp₁ : p₁.Prime) (hdvd₁ : p₁ ∣ cyclotomicEval n a)
    (hnot₁ : ¬ IsZsigmondyPrime a n p₁) (hp₂ : p₂.Prime) (hdvd₂ : p₂ ∣ cyclotomicEval n a)
    (hnot₂ : ¬ IsZsigmondyPrime a n p₂) : p₁ = p₂ := by
  have h₁ := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp₁ hdvd₁
  have h₂ := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval ha hn hp₂ hdvd₂
  have hp₁n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn hp₁ hdvd₁ hnot₁
  have hp₂n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn hp₂ hdvd₂ hnot₂
  exact le_antisymm
    (prime_le_of_dvd_of_ordCompl_lt hn hp₁ hp₁n h₂.lt_prime)
    (prime_le_of_dvd_of_ordCompl_lt hn hp₂ hp₂n h₁.lt_prime)

/-- Squarefreeness at non-primitive prime divisors of `Nat.cyclotomicEval n a` ($a > 1$,
$n \ne 0, 2$). -/
theorem not_sq_dvd_cyclotomicEval {a n p : ℕ} (ha : 1 < a) (hn0 : n ≠ 0) (hn2 : n ≠ 2)
    (hp : p.Prime) (hdvd : p ∣ cyclotomicEval n a) (hnot : ¬ IsZsigmondyPrime a n p) :
    ¬ p ^ 2 ∣ cyclotomicEval n a := by
  have hpn : p ∣ n := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha hn0 hp hdvd hnot
  have hp2 := hp.two_le
  have hn_le : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hpn
  have hval := padicValNat_cyclotomicEval_le_one_of_dvd (by omega) ha hp hpn
  have : Fact p.Prime := ⟨hp⟩
  intro hsq; rw [padicValNat_def] at hval
  have h2le := (multiplicity_dvd_iff_le (cyclotomicEval_ne_zero ha)).mp hsq
  omega

/-- Every Zsigmondy prime $p$ for $(a, n)$ divides `Nat.cyclotomicEval n a`. -/
theorem IsZsigmondyPrime.dvd_cyclotomicEval {a n p : ℕ} (h : IsZsigmondyPrime a n p) :
    p ∣ cyclotomicEval n a := by
  have hprod : p ∣ ∏ d ∈ n.divisors, cyclotomicEval d a := by
    rw [prod_cyclotomicEval_eq_pow_sub_one h.pos h.one_le]; exact h.dvd
  obtain ⟨d, hd_mem, hd_dvd⟩ := (h.prime.prime.dvd_finsetProd_iff _).mp hprod
  obtain ⟨hdn, _⟩ := Nat.mem_divisors.mp hd_mem
  rcases eq_or_lt_of_le (Nat.le_of_dvd h.pos hdn) with rfl | hd_lt
  · exact hd_dvd
  · exact absurd (hd_dvd.trans (cyclotomicEval_dvd_pow_sub_one dvd_rfl h.one_le))
      (h.not_dvd_of_lt (Nat.pos_of_dvd_of_pos hdn h.pos) hd_lt)

private lemma eq_prime_of_forall_prime_dvd_eq {C p : ℕ} (hC : 1 < C)
    (hunq : ∀ q : ℕ, q.Prime → q ∣ C → q = p) (hnsq : ¬ p ^ 2 ∣ C) : C = p := by
  have hp_eq : C.minFac = p := hunq C.minFac (Nat.minFac_prime hC.ne') (Nat.minFac_dvd C)
  obtain ⟨d, hd⟩ : p ∣ C := hp_eq ▸ Nat.minFac_dvd C
  by_cases hd1 : d = 1
  · rw [hd, hd1, mul_one]
  · have hq_eq : d.minFac = p :=
      hunq d.minFac (Nat.minFac_prime hd1) (hd ▸ dvd_mul_of_dvd_right (Nat.minFac_dvd d) p)
    obtain ⟨k, hk⟩ : p ∣ d := hq_eq ▸ Nat.minFac_dvd d
    exact (hnsq ⟨k, by rw [hd, hk]; ring⟩).elim
end CyclotomicDivisibility

section BangAndZsigmondy
private lemma lt_two_pow_sub_one {p : ℕ} (hp : 2 ≤ p) : p < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

private lemma three_mul_lt_two_pow_sub_one {p : ℕ} (hp : 5 ≤ p) : 3 * p < 2 ^ p - 1 := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p _ ih => rw [pow_succ]; omega

private lemma lt_cyclotomicEval_two_of_dvd {m' p : ℕ} (hm' : 1 < m') (hp : p.Prime)
    (hdvd : p ∣ m') : p < cyclotomicEval (m' * p) 2 := by
  have hexp := congr_arg (Polynomial.eval (2 : ℤ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic hp hdvd ℤ)
  rw [Polynomial.expand_eval] at hexp
  have hpow : 2 ^ p ≠ 1 := (Nat.one_lt_pow hp.ne_zero one_lt_two).ne'
  have hlt := Polynomial.sub_one_lt_natAbs_cyclotomic_eval hm' hpow
  rw [Nat.cast_pow, Nat.cast_ofNat, hexp, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
    ← cyclotomicEval_def] at hlt
  exact (lt_two_pow_sub_one hp.two_le).trans hlt

private lemma lt_cyclotomicEval_two_of_not_dvd {m p : ℕ} (hm : 2 ≤ m) (hp : p.Prime)
    (hp5 : 5 ≤ p) (hndvd : ¬ p ∣ m) : p < cyclotomicEval (m * p) 2 := by
  have hexp := congr_arg (Polynomial.eval (2 : ℝ))
    (Polynomial.cyclotomic_expand_eq_cyclotomic_mul hp hndvd ℝ)
  rw [Polynomial.expand_eval, Polynomial.eval_mul] at hexp
  have h1 := Polynomial.sub_one_pow_totient_lt_cyclotomic_eval hm
    (one_lt_pow₀ (by norm_num : (1 : ℝ) < 2) hp.ne_zero)
  have h2 := Polynomial.cyclotomic_eval_le_add_one_pow_totient (by norm_num : (1 : ℝ) < 2) m
  have hpos := Polynomial.cyclotomic_pos' m (by norm_num : (1 : ℝ) < 2)
  have htot : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
  have h3p : (3 : ℝ) * p < (2 : ℝ) ^ p - 1 := by
    have hnat := three_mul_lt_two_pow_sub_one hp5
    have hpow1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hreal : ((3 * p + 1 : ℕ) : ℝ) < ((2 ^ p : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
    push_cast at hreal; linarith
  have hpow_le : (p : ℝ) * (3 : ℝ) ^ m.totient ≤ ((2 : ℝ) ^ p - 1) ^ m.totient :=
    calc (p : ℝ) * (3 : ℝ) ^ m.totient ≤ (p : ℝ) ^ m.totient * (3 : ℝ) ^ m.totient := by
          gcongr; exact le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ p)) (by omega)
      _ = ((3 : ℝ) * p) ^ m.totient := by rw [← mul_pow, mul_comm]
      _ ≤ ((2 : ℝ) ^ p - 1) ^ m.totient := by gcongr
  have hlt_real : (p : ℝ) * (Polynomial.cyclotomic m ℝ).eval 2 <
      (Polynomial.cyclotomic (m * p) ℝ).eval 2 * (Polynomial.cyclotomic m ℝ).eval 2 :=
    calc (p : ℝ) * (Polynomial.cyclotomic m ℝ).eval 2 ≤ (p : ℝ) * (3 : ℝ) ^ m.totient := by
          gcongr; exact h2.trans (by norm_num)
      _ ≤ ((2 : ℝ) ^ p - 1) ^ m.totient := hpow_le
      _ < (Polynomial.cyclotomic m ℝ).eval ((2 : ℝ) ^ p) := h1
      _ = (Polynomial.cyclotomic (m * p) ℝ).eval 2 * (Polynomial.cyclotomic m ℝ).eval 2 := hexp
  have hlt_eval := lt_of_mul_lt_mul_right hlt_real hpos.le
  have heval_eq := realCast_cyclotomicEval (n := m * p) (a := 2) (by decide)
  simp only [Nat.cast_ofNat] at heval_eq; rw [← heval_eq] at hlt_eval
  exact_mod_cast hlt_eval

/-- **Bang's theorem**: for every $m \ge 2$ with $m \ne 6$, $2^m - 1$ admits a Zsigmondy prime. -/
theorem exists_isZsigmondyPrime_two {m : ℕ} (hm : 2 ≤ m) (hne : m ≠ 6) :
    ∃ p, IsZsigmondyPrime 2 m p := by
  by_contra! hnot
  have hm0 : m ≠ 0 := by omega
  have h1lt : 1 < cyclotomicEval m 2 := one_lt_cyclotomicEval one_lt_two (by omega)
  set p := (cyclotomicEval m 2).minFac
  have hp_prime : p.Prime := Nat.minFac_prime h1lt.ne'
  have hp_dvd_init : p ∣ cyclotomicEval m 2 := Nat.minFac_dvd _
  have hunq : ∀ q : ℕ, q.Prime → q ∣ cyclotomicEval m 2 → q = p := fun q hq hq_dvd ↦
    eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime one_lt_two hm0
      hq hq_dvd (hnot q) hp_prime hp_dvd_init (hnot p)
  have hm_ne2 : m ≠ 2 := by rintro rfl; exact hnot 3 isZsigmondyPrime_two_two_three
  have hnsq := not_sq_dvd_cyclotomicEval one_lt_two hm0 hm_ne2 hp_prime hp_dvd_init (hnot p)
  have hC_eq : cyclotomicEval m 2 = p := eq_prime_of_forall_prime_dvd_eq h1lt hunq hnsq
  have hp_dvd_C : p ∣ cyclotomicEval m 2 := hC_eq ▸ dvd_rfl
  have hpm := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime one_lt_two hm0 hp_prime
    hp_dvd_C (hnot p)
  have hprim_ord := isZsigmondyPrime_ordCompl_of_prime_dvd_cyclotomicEval one_lt_two hm0 hp_prime
    hp_dvd_C
  have hm'_mul : m / p * p = m := Nat.div_mul_cancel hpm
  have hord_dvd_m' : ordCompl[p] m ∣ m / p :=
    Nat.ordCompl_div_of_dvd hp_prime hpm ▸ Nat.ordCompl_dvd (m / p) p
  have hpos_m' : 0 < m / p := Nat.pos_of_ne_zero fun h0 ↦ hm0 (by rw [← hm'_mul, h0, zero_mul])
  have hm'2 : 2 ≤ m / p := hprim_ord.two_le_of_two.trans (Nat.le_of_dvd hpos_m' hord_dvd_m')
  by_cases hp_dvd_m' : p ∣ m / p
  · have hlt := lt_cyclotomicEval_two_of_dvd (by omega) hp_prime hp_dvd_m'
    rw [hm'_mul, hC_eq] at hlt; exact Nat.lt_irrefl p hlt
  · by_cases hp5 : 5 ≤ p
    · have hlt := lt_cyclotomicEval_two_of_not_dvd hm'2 hp_prime hp5 hp_dvd_m'
      rw [hm'_mul, hC_eq] at hlt; exact Nat.lt_irrefl p hlt
    · have hp_ne2 : p ≠ 2 := hprim_ord.ne_two_of_two
      have hp_ge2 := hp_prime.two_le
      have hp_ne4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp_prime; exact absurd hp_prime (by decide)
      have hp3 : p = 3 := by omega
      have hord_eq_m' : ordCompl[p] m = m / p := by
        rw [← Nat.ordCompl_div_of_dvd hp_prime hpm]
        exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd (m / p) hp_prime).mpr (Or.inr hp_dvd_m')
      have hm'_lt3 : m / 3 < 3 := by
        have hlt_p : m / p < p := hord_eq_m' ▸ hprim_ord.lt_prime
        rwa [hp3] at hlt_p
      rw [hp3] at hm'_mul hm'2
      exact hne (by rw [← hm'_mul, show m / 3 = 2 by omega])

/-- Canonical choice of a Zsigmondy prime for $(a, n)$ when one exists, and $0$ otherwise. -/
noncomputable def zsigmondyPrime (a n : ℕ) : ℕ := by
  classical exact if h : ∃ p, IsZsigmondyPrime a n p then h.choose else 0

/-- Definitional unfolding of `Nat.zsigmondyPrime`. -/
theorem zsigmondyPrime_def (a n : ℕ) [Decidable (∃ p, IsZsigmondyPrime a n p)] :
    zsigmondyPrime a n = if h : ∃ p, IsZsigmondyPrime a n p then h.choose else 0 := by
  rw [zsigmondyPrime]; split_ifs <;> rfl

/-- Specification of `Nat.zsigmondyPrime` when a Zsigmondy prime exists. -/
theorem isZsigmondyPrime_zsigmondyPrime {a n : ℕ} (h : ∃ p, IsZsigmondyPrime a n p) :
    IsZsigmondyPrime a n (zsigmondyPrime a n) := by
  rw [zsigmondyPrime]; simp only [h, ↓reduceDIte]; exact h.choose_spec

/-- When no Zsigmondy prime for $(a, n)$ exists, `Nat.zsigmondyPrime a n = 0`. -/
theorem zsigmondyPrime_eq_zero_of_not_exists {a n : ℕ} (h : ¬ ∃ p, IsZsigmondyPrime a n p) :
    zsigmondyPrime a n = 0 := by rw [zsigmondyPrime]; simp only [h, ↓reduceDIte]

/-- When a Zsigmondy prime for $(a, n)$ exists, `Nat.zsigmondyPrime a n` is prime. -/
theorem zsigmondyPrime_prime {a n : ℕ} (h : ∃ p, IsZsigmondyPrime a n p) :
    (zsigmondyPrime a n).Prime := (isZsigmondyPrime_zsigmondyPrime h).prime

/-- `Nat.zsigmondyPrime a n` vanishes iff no Zsigmondy prime exists for $(a, n)$. -/
@[simp, grind =] theorem zsigmondyPrime_eq_zero_iff {a n : ℕ} :
    zsigmondyPrime a n = 0 ↔ ¬ ∃ p, IsZsigmondyPrime a n p :=
  ⟨fun h0 hex ↦ (zsigmondyPrime_prime hex).ne_zero h0, zsigmondyPrime_eq_zero_of_not_exists⟩

/-- When a Zsigmondy prime for $(a, n)$ exists, `Nat.zsigmondyPrime a n` divides $a^n - 1$. -/
theorem zsigmondyPrime_dvd {a n : ℕ} (h : ∃ p, IsZsigmondyPrime a n p) :
    zsigmondyPrime a n ∣ a ^ n - 1 := (isZsigmondyPrime_zsigmondyPrime h).dvd

/-- When a Zsigmondy prime for $(a, n)$ exists, `Nat.zsigmondyPrime a n` divides no $a^k - 1$ for
$0 < k < n$. -/
theorem zsigmondyPrime_not_dvd_of_lt {a n k : ℕ} (h : ∃ p, IsZsigmondyPrime a n p)
    (hk0 : 0 < k) (hkn : k < n) : ¬ zsigmondyPrime a n ∣ a ^ k - 1 :=
  (isZsigmondyPrime_zsigmondyPrime h).not_dvd_of_lt hk0 hkn

/-- Distinct exponents admitting Zsigmondy primes for base $a$ yield distinct `Nat.zsigmondyPrime`
values. -/
theorem zsigmondyPrime_ne_of_ne {a n₁ n₂ : ℕ} (h₁ : ∃ p, IsZsigmondyPrime a n₁ p)
    (h₂ : ∃ p, IsZsigmondyPrime a n₂ p) (hn : n₁ ≠ n₂) :
    zsigmondyPrime a n₁ ≠ zsigmondyPrime a n₂ :=
  (isZsigmondyPrime_zsigmondyPrime h₁).ne_of_ne (isZsigmondyPrime_zsigmondyPrime h₂) hn

/-- For $m \ge 2$ with $m \ne 6$, `Nat.zsigmondyPrime 2 m` is a Zsigmondy prime for $(2, m)$. -/
theorem isZsigmondyPrime_zsigmondyPrime_two {m : ℕ} (hm : 2 ≤ m) (hne : m ≠ 6) :
    IsZsigmondyPrime 2 m (zsigmondyPrime 2 m) :=
  isZsigmondyPrime_zsigmondyPrime (exists_isZsigmondyPrime_two hm hne)

/-- For distinct $m_1, m_2 \ge 2$ with $m_1, m_2 \ne 6$,
`Nat.zsigmondyPrime 2 m₁ ≠ Nat.zsigmondyPrime 2 m₂`. -/
theorem zsigmondyPrime_two_ne_of_ne {m₁ m₂ : ℕ} (hm₁ : 2 ≤ m₁) (hne₁ : m₁ ≠ 6)
    (hm₂ : 2 ≤ m₂) (hne₂ : m₂ ≠ 6) (hm : m₁ ≠ m₂) :
    zsigmondyPrime 2 m₁ ≠ zsigmondyPrime 2 m₂ :=
  zsigmondyPrime_ne_of_ne (exists_isZsigmondyPrime_two hm₁ hne₁)
    (exists_isZsigmondyPrime_two hm₂ hne₂) hm

private lemma lt_two_pow_pred {p : ℕ} (hp : 3 ≤ p) : p < 2 ^ (p - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih => rw [show k + 1 + 3 - 1 = (k + 3 - 1) + 1 by omega, pow_succ]; omega

private lemma prime_lt_cyclotomicEval_of_dvd {a n p : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n)
    (hp : p.Prime) (hpn : p ∣ n) : p < cyclotomicEval n a := by
  have htot_pos : 0 < n.totient := Nat.totient_pos.mpr (by omega)
  have hp_le : p ≤ 2 ^ n.totient := by
    by_cases hp2 : p = 2
    · subst hp2; obtain ⟨k, hk⟩ := Nat.totient_even (by omega : 2 < n)
      exact (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hp3 : 3 ≤ p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
      have hle : p - 1 ≤ n.totient := by
        rw [← Nat.totient_prime hp]; exact Nat.le_of_dvd htot_pos (Nat.totient_dvd_of_dvd hpn)
      exact (lt_two_pow_pred hp3).le.trans (Nat.pow_le_pow_right (by decide) hle)
  exact (hp_le.trans (Nat.pow_le_pow_left (by omega) n.totient)).trans_lt
    (sub_one_pow_totient_lt_cyclotomicEval (by omega) (by omega))

/-- For all $a \ge 3$ and $n \ge 3$, $(a, n)$ admits a Zsigmondy prime. -/
theorem exists_isZsigmondyPrime_of_three_le {a n : ℕ} (ha : 3 ≤ a) (hn : 3 ≤ n) :
    ∃ p, IsZsigmondyPrime a n p := by
  by_contra! hnot
  have ha1 : 1 < a := by omega
  have hn0 : n ≠ 0 := by omega
  have h1lt : 1 < cyclotomicEval n a := one_lt_cyclotomicEval ha1 (by omega)
  set C := cyclotomicEval n a
  set p := C.minFac
  have hp_prime : p.Prime := Nat.minFac_prime h1lt.ne'
  have hp_dvd_C : p ∣ C := Nat.minFac_dvd C
  have hunq : ∀ q : ℕ, q.Prime → q ∣ C → q = p := fun q hq hq_dvd ↦
    eq_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha1 hn0
      hq hq_dvd (hnot q) hp_prime hp_dvd_C (hnot p)
  have hnsq := not_sq_dvd_cyclotomicEval ha1 hn0 (by omega) hp_prime hp_dvd_C (hnot p)
  have hC_eq : C = p := eq_prime_of_forall_prime_dvd_eq h1lt hunq hnsq
  have hpn := dvd_of_prime_dvd_cyclotomicEval_of_not_isZsigmondyPrime ha1 hn0 hp_prime hp_dvd_C
    (hnot p)
  have hlt : p < C := prime_lt_cyclotomicEval_of_dvd ha hn hp_prime hpn
  exact Nat.lt_irrefl p (hC_eq ▸ hlt)

/-- **Zsigmondy's theorem** (negated form): for $a > 1$ and $n > 1$, $(a, n)$ has no Zsigmondy
prime iff either $n = 2$ and $a = 2^k - 1$ ($k > 0$), or $n = 6$ and $a = 2$. -/
theorem forall_not_isZsigmondyPrime_iff {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    (∀ p, ¬ IsZsigmondyPrime a n p) ↔
      (n = 2 ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1) ∨ (n = 6 ∧ a = 2) := by
  by_cases hn2 : n = 2
  · subst hn2; rw [forall_not_isZsigmondyPrime_two_iff ha]; simp
  · by_cases ha2 : a = 2
    · subst ha2
      by_cases hn6 : n = 6
      · subst hn6; exact iff_of_true not_isZsigmondyPrime_two_six (by simp)
      · refine iff_of_false (fun h ↦ ?_) (by simp [hn2, hn6])
        obtain ⟨p, hp⟩ := exists_isZsigmondyPrime_two (by omega) hn6; exact h p hp
    · refine iff_of_false (fun h ↦ ?_) (by simp [hn2, ha2])
      obtain ⟨p, hp⟩ := exists_isZsigmondyPrime_of_three_le (a := a) (n := n) (by omega) (by omega)
      exact h p hp

/-- **Zsigmondy's theorem** (existential form): for $a > 1, n > 1$, $(a, n)$ admits a Zsigmondy
prime iff neither $n = 2$ with $a = 2^k - 1$ ($k > 0$) nor $(a, n) = (2, 6)$. -/
theorem exists_isZsigmondyPrime_iff {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    (∃ p, IsZsigmondyPrime a n p) ↔
      ¬ ((n = 2 ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1) ∨ (n = 6 ∧ a = 2)) := by
  classical
  rw [← not_iff_not, not_exists, Decidable.not_not]
  exact forall_not_isZsigmondyPrime_iff ha hn

/-- **Zsigmondy's theorem** via `Nat.IsZsigmondyException`: for $q > 1, N > 1$, $(q, N)$ admits a
Zsigmondy prime iff `¬ IsZsigmondyException q N`. -/
theorem exists_isZsigmondyPrime_iff_not_isZsigmondyException {q N : ℕ} (hq : 1 < q)
    (hN : 1 < N) : (∃ r, IsZsigmondyPrime q N r) ↔ ¬ IsZsigmondyException q N := by
  rw [exists_isZsigmondyPrime_iff hq hN, isZsigmondyException_iff]
  refine not_congr (or_congr (and_congr_right fun _ ↦ ⟨fun ⟨k, _, hk⟩ ↦ ⟨k, ?_, hk⟩,
    fun ⟨i, hi, hk⟩ ↦ ⟨i, by omega, hk⟩⟩) Iff.rfl)
  by_contra! hk1
  have hle : 2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega); omega

/-- Forward implication of Zsigmondy's theorem: for $q > 1, N > 1$ with
`¬ IsZsigmondyException q N`, $(q, N)$ admits a Zsigmondy prime. -/
theorem exists_isZsigmondyPrime_of_not_isZsigmondyException {q N : ℕ} (hq : 1 < q) (hN : 1 < N)
    (hne : ¬ IsZsigmondyException q N) : ∃ r, IsZsigmondyPrime q N r :=
  (exists_isZsigmondyPrime_iff_not_isZsigmondyException hq hN).mpr hne

/-- **Zsigmondy's theorem for prime powers** ($p$ prime, $a \ge 1$, $N > 1$): $(p^a, N)$ admits a
Zsigmondy prime iff $(p^a, N)$ is not an $a = 1$ Mersenne or $(2, 6)$ exception. -/
theorem exists_isZsigmondyPrime_pow_iff {p a N : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hN : 1 < N) :
    (∃ r, IsZsigmondyPrime (p ^ a) N r) ↔
      ¬ (a = 1 ∧ ((N = 2 ∧ ∃ i : ℕ, 2 ≤ i ∧ p = 2 ^ i - 1) ∨ (N = 6 ∧ p = 2))) := by
  rw [exists_isZsigmondyPrime_iff_not_isZsigmondyException (Nat.one_lt_pow (by omega) hp.one_lt) hN,
    isZsigmondyException_pow_iff_eq_one hp]

/-- Every proper prime power $p^a$ ($a \ge 2$) admits a Zsigmondy prime at every $N > 1$. -/
theorem exists_isZsigmondyPrime_pow_of_two_le {p a N : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (hN : 1 < N) : ∃ r, IsZsigmondyPrime (p ^ a) N r :=
  (exists_isZsigmondyPrime_pow_iff hp (by omega) hN).mpr fun ⟨ha1, _⟩ ↦ by omega

private lemma zsigmondy_primeFactors_subset_biUnion_iff {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    (a ^ n - 1).primeFactors ⊆ (Finset.Ioo 0 n).biUnion (fun k ↦ (a ^ k - 1).primeFactors) ↔
      (n = 2 ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1) ∨ (n = 6 ∧ a = 2) := by
  rw [← forall_not_isZsigmondyPrime_iff ha hn]
  have hn_pos : 0 < n := by omega
  have hne_zero : ∀ {m : ℕ}, 0 < m → a ^ m - 1 ≠ 0 :=
    fun hm ↦ Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hm.ne' ha)
  refine ⟨fun hsub p ⟨_, _, hp, hdvd, hnot⟩ ↦ ?_, fun hnot p hp_mem ↦ ?_⟩
  · obtain ⟨k, hk_mem, hk_pf⟩ :=
      Finset.mem_biUnion.mp (hsub (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hne_zero hn_pos⟩))
    rw [Finset.mem_Ioo] at hk_mem
    exact hnot k hk_mem.1 hk_mem.2 (Nat.dvd_of_mem_primeFactors hk_pf)
  · obtain ⟨hp, hdvd, -⟩ := Nat.mem_primeFactors.mp hp_mem
    have hnot_p := hnot p; rw [isZsigmondyPrime_iff] at hnot_p; push Not at hnot_p
    obtain ⟨k, hk0, hkn, hkdvd⟩ := hnot_p (by omega) hn_pos hp hdvd
    exact Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_Ioo.mpr ⟨hk0, hkn⟩, Nat.mem_primeFactors.mpr ⟨hp, hkdvd, hne_zero hk0⟩⟩

private lemma zsigmondy_setOf_prime_dvd_subset_iUnion_iff {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    {p : ℕ | p.Prime ∧ p ∣ a ^ n - 1} ⊆
        (⋃ k ∈ Set.Ioo 0 n, {p : ℕ | p.Prime ∧ p ∣ a ^ k - 1}) ↔
      (n = 2 ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1) ∨ (n = 6 ∧ a = 2) := by
  rw [← forall_not_isZsigmondyPrime_iff ha hn]
  have hn_pos : 0 < n := by omega
  refine ⟨fun hsub p ⟨_, _, hp, hdvd, hnot⟩ ↦ ?_, fun hnot p ⟨hp, hdvd⟩ ↦ ?_⟩
  · have hmem := hsub ⟨hp, hdvd⟩; simp only [Set.mem_iUnion, Set.mem_Ioo] at hmem
    obtain ⟨k, ⟨hk0, hkn⟩, -, hkdvd⟩ := hmem; exact hnot k hk0 hkn hkdvd
  · have hnot_p := hnot p; rw [isZsigmondyPrime_iff] at hnot_p; push Not at hnot_p
    obtain ⟨k, hk0, hkn, hkdvd⟩ := hnot_p (by omega) hn_pos hp hdvd
    simp only [Set.mem_iUnion, Set.mem_Ioo]; exact ⟨k, ⟨hk0, hkn⟩, hp, hkdvd⟩

/-- Negated four-way `List.TFAE` formulation of Zsigmondy's theorem ($a > 1, n > 1$). -/
theorem forall_not_isZsigmondyPrime_tfae {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    List.TFAE [
      ∀ p, ¬ IsZsigmondyPrime a n p,
      (a ^ n - 1).primeFactors ⊆ (Finset.Ioo 0 n).biUnion (fun k ↦ (a ^ k - 1).primeFactors),
      {p : ℕ | p.Prime ∧ p ∣ a ^ n - 1} ⊆
        ⋃ k ∈ Set.Ioo 0 n, {p : ℕ | p.Prime ∧ p ∣ a ^ k - 1},
      (n = 2 ∧ ∃ k : ℕ, 0 < k ∧ a = 2 ^ k - 1) ∨ (n = 6 ∧ a = 2)] := by
  tfae_have 1 ↔ 4 := forall_not_isZsigmondyPrime_iff ha hn
  tfae_have 2 ↔ 4 := zsigmondy_primeFactors_subset_biUnion_iff ha hn
  tfae_have 3 ↔ 4 := zsigmondy_setOf_prime_dvd_subset_iUnion_iff ha hn
  tfae_finish

/-- Positive three-way `List.TFAE` formulation of Zsigmondy's theorem ($a > 1, n > 1$). -/
theorem exists_isZsigmondyPrime_tfae {a n : ℕ} (ha : 1 < a) (hn : 1 < n) :
    List.TFAE [∃ p, IsZsigmondyPrime a n p,
      ¬ {q : ℕ | q.Prime ∧ q ∣ a ^ n - 1} ⊆
        ⋃ k ∈ Set.Ioo 0 n, {q : ℕ | q.Prime ∧ q ∣ a ^ k - 1},
      ¬ IsZsigmondyException a n] := by
  tfae_have 1 ↔ 3 := exists_isZsigmondyPrime_iff_not_isZsigmondyException ha hn
  tfae_have 2 ↔ 3 := by
    rw [not_congr (zsigmondy_setOf_prime_dvd_subset_iUnion_iff ha hn),
      ← exists_isZsigmondyPrime_iff ha hn,
      exists_isZsigmondyPrime_iff_not_isZsigmondyException ha hn]
  tfae_finish

/-- Every Zsigmondy prime $p$ for $(a, 2n)$ ($n > 0$) divides $a^n + 1$. -/
theorem IsZsigmondyPrime.dvd_pow_add_one_of_two_mul {a n p : ℕ} (hn : 0 < n)
    (h : IsZsigmondyPrime a (2 * n) p) : p ∣ a ^ n + 1 := by
  have hdvd : p ∣ (a ^ n + 1) * (a ^ n - 1) := by
    rw [← Nat.sq_sub_sq, one_pow, ← pow_mul, mul_comm n 2]; exact h.dvd
  exact (h.prime.dvd_mul.mp hdvd).resolve_right (h.not_dvd_of_lt hn (by omega))

/-- **Zsigmondy's theorem for $a^n + 1$**: for $a > 1, n \ge 1$ with $(a, n) \ne (2, 3)$ and
$(n = 1 \implies \forall k \ge 2, a \ne 2^k - 1)$, $(a, 2n)$ has a Zsigmondy prime dividing
$a^n + 1$. -/
theorem exists_isZsigmondyPrime_two_mul_and_dvd_pow_add_one {a n : ℕ} (ha : 1 < a) (hn : 0 < n)
    (hnot_two_three : ¬ (a = 2 ∧ n = 3))
    (hnot_mersenne : n = 1 → ∀ k : ℕ, 2 ≤ k → a ≠ 2 ^ k - 1) :
    ∃ p, IsZsigmondyPrime a (2 * n) p ∧ p ∣ a ^ n + 1 := by
  have hex : ∃ p, IsZsigmondyPrime a (2 * n) p := by
    rw [exists_isZsigmondyPrime_iff_not_isZsigmondyException ha (by omega : 1 < 2 * n),
      isZsigmondyException_iff]
    rintro (⟨h2n_eq, k, hk2, hk⟩ | ⟨h2n_eq, rfl⟩)
    · exact hnot_mersenne (by omega) k hk2 hk
    · exact hnot_two_three ⟨rfl, by omega⟩
  obtain ⟨p, hp⟩ := hex
  exact ⟨p, hp, hp.dvd_pow_add_one_of_two_mul hn⟩
end BangAndZsigmondy

section PrimePowerQuotientInequalities
/-- If $p > 1$, $1 \le b < m$, and $b \mid m$, then $p^{m / 2} + 1 \le (p^m - 1) / (p^b - 1)$. -/
theorem pow_half_add_one_le_div_pow_sub_one {p b m : ℕ} (hp : 1 < p) (hb : 1 ≤ b)
    (hdvd : b ∣ m) (hlt : b < m) : p ^ (m / 2) + 1 ≤ (p ^ m - 1) / (p ^ b - 1) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk2 : 2 ≤ k := by by_contra! hk; have hbk := Nat.mul_le_mul_left b (by omega : k ≤ 1); omega
  have hpb1 : 1 < p ^ b := Nat.one_lt_pow (by omega) hp
  rw [Nat.le_div_iff_mul_le (by omega)]
  have hhalf_le : b * k / 2 ≤ b * (k - 1) := by
    have hbk_le : b * k ≤ 2 * (b * (k - 1)) :=
      (Nat.mul_le_mul_left b (by omega : k ≤ 2 * (k - 1))).trans_eq (by ring)
    omega
  have hpow_le : p ^ (b * k / 2) ≤ p ^ (b * (k - 1)) := Nat.pow_le_pow_right (by omega) hhalf_le
  have hb_le : b ≤ b * (k - 1) := by simpa using Nat.mul_le_mul_left b (by omega : 1 ≤ k - 1)
  have hpow_b_le : p ^ b ≤ p ^ (b * (k - 1)) := Nat.pow_le_pow_right (by omega) hb_le
  have hmul_eq : b * (k - 1) + b = b * k := by
    rw [show b * (k - 1) + b = b * (k - 1 + 1) by ring, Nat.sub_add_cancel (by omega)]
  have hprod : (p ^ (b * (k - 1)) + 1) * (p ^ b - 1) ≤ p ^ (b * k) - 1 := by
    have h1 : (p ^ (b * (k - 1)) + 1) * (p ^ b - 1) + p ^ (b * (k - 1)) + 1 =
        p ^ (b * k) + p ^ b := by
      calc (p ^ (b * (k - 1)) + 1) * (p ^ b - 1) + p ^ (b * (k - 1)) + 1
          = p ^ (b * (k - 1)) * (p ^ b - 1 + 1) + (p ^ b - 1 + 1) := by ring
        _ = p ^ (b * (k - 1) + b) + p ^ b := by rw [Nat.sub_add_cancel (by omega), ← pow_add]
        _ = p ^ (b * k) + p ^ b := by rw [hmul_eq]
    omega
  exact (Nat.mul_le_mul_right (p ^ b - 1) (by omega)).trans hprod

private lemma eq_one_of_dvd_prime_of_lt {b q : ℕ} (hq : q.Prime) (hdvd : b ∣ q) (hlt : b < q) :
    b = 1 := (hq.eq_one_or_self_of_dvd b hdvd).resolve_right hlt.ne

private lemma mul_lt_sub_one_mul_pow_half_add_one_of_lt {p m r c : ℕ} (hc : 2 ≤ c) (hr : c ≤ r)
    (hbase : c * (2 * (m / 2) + 1) < (c - 1) * (p ^ (m / 2) + 1)) :
    r * m < (r - 1) * (p ^ (m / 2) + 1) := by
  have hcr : (c - 1) * r ≤ c * (r - 1) := by
    rw [Nat.sub_one_mul, Nat.mul_sub_one]; exact Nat.sub_le_sub_left hr (c * r)
  have hrm : (c - 1) * (r * m) ≤ c * (r - 1) * (2 * (m / 2) + 1) := by
    rw [← mul_assoc]; exact Nat.mul_le_mul hcr (by omega)
  have hlt : c * (r - 1) * (2 * (m / 2) + 1) < (c - 1) * ((r - 1) * (p ^ (m / 2) + 1)) := by
    have hmul := Nat.mul_lt_mul_of_pos_left hbase (by omega : 0 < r - 1); linarith
  exact Nat.lt_of_mul_lt_mul_left (hrm.trans_lt hlt)

/-- Prime-power cyclotomic quotient inequality: for prime $p$, $1 \le b < m$ with $b \mid m$,
Zsigmondy prime $r$ for $(p, m)$, and $(p, m) \notin \{(2, 2), (2, 4), (2, 6)\}$,
$r m < (r - 1) ((p^m - 1) / (p^b - 1))$. -/
theorem mul_lt_sub_one_mul_div_pow_sub_one {p b m r : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hdvd : b ∣ m) (hlt : b < m) (hprim : IsZsigmondyPrime p m r)
    (hnot_two : ¬ (p = 2 ∧ (m = 2 ∨ m = 4 ∨ m = 6))) :
    r * m < (r - 1) * ((p ^ m - 1) / (p ^ b - 1)) := by
  have hm : 2 ≤ m := by omega
  have hquot := pow_half_add_one_le_div_pow_sub_one hp.one_lt hb hdvd hlt
  have hlt_r : 2 < r := hprim.two_lt_of_two_le hm
  have hr3 : 3 ≤ r := by omega
  by_cases hm3 : m = 3
  · subst hm3; obtain rfl : b = 1 := eq_one_of_dvd_prime_of_lt prime_three hdvd hlt; rw [pow_one]
    have h7 : 7 ≤ (p ^ 3 - 1) / (p - 1) := by
      have hp2 := hp.two_le; rw [Nat.le_div_iff_mul_le (by omega)]
      obtain ⟨k, rfl⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
      have hexp : (k + 2) ^ 3 = k ^ 3 + 6 * k ^ 2 + 12 * k + 8 := by ring
      omega
    exact lt_of_lt_of_le (by omega : r * 3 < (r - 1) * 7) (Nat.mul_le_mul_left (r - 1) h7)
  · by_cases hp5 : 5 ≤ p
    · have h5_le : 5 ^ (m / 2) ≤ p ^ (m / 2) := Nat.pow_le_pow_left hp5 (m / 2)
      have hbase5 : ∀ d ≥ 1, 3 * (2 * d + 1) < 2 * (5 ^ d + 1) := fun d hd1 ↦ by
        induction d, hd1 using Nat.le_induction with
        | base => decide
        | succ d _ ih => rw [pow_succ]; omega
      have h5 := hbase5 (m / 2) (by omega)
      exact lt_of_lt_of_le
        (mul_lt_sub_one_mul_pow_half_add_one_of_lt (c := 3) (by decide) hr3 (by omega))
        (Nat.mul_le_mul_left (r - 1) hquot)
    · have hp_cases : p = 2 ∨ p = 3 := by
        have hp2 := hp.two_le
        have hp4 : p ≠ 4 := fun h4 ↦ by rw [h4] at hp; exact absurd hp (by decide)
        omega
      rcases hp_cases with rfl | rfl
      · by_cases hm5 : m = 5
        · subst hm5; obtain rfl : b = 1 := eq_one_of_dvd_prime_of_lt (by decide) hdvd hlt; omega
        · have hr_gt_m : m < r := hprim.lt_prime
          have hbase2 : ∀ d ≥ 3, 5 * (2 * d + 1) < 4 * (2 ^ d + 1) := fun d hd3 ↦ by
            induction d, hd3 using Nat.le_induction with
            | base => decide
            | succ d _ ih => rw [pow_succ]; omega
          have h2 := hbase2 (m / 2) (by omega)
          exact lt_of_lt_of_le
            (mul_lt_sub_one_mul_pow_half_add_one_of_lt (c := 5) (by decide) (by omega) h2)
            (Nat.mul_le_mul_left (r - 1) hquot)
      · have hr_ne3 : r ≠ 3 := hprim.not_dvd_base ∘ dvd_of_eq
        have hr_ne4 : r ≠ 4 := fun h4 ↦ by rw [h4] at hprim; exact absurd hprim.prime (by decide)
        have hbase3 : ∀ d ≥ 1, 5 * (2 * d + 1) < 4 * (3 ^ d + 1) := fun d hd1 ↦ by
          induction d, hd1 using Nat.le_induction with
          | base => decide
          | succ d _ ih => rw [pow_succ]; omega
        have h3 := hbase3 (m / 2) (by omega)
        exact lt_of_lt_of_le
          (mul_lt_sub_one_mul_pow_half_add_one_of_lt (c := 5) (by decide) (by omega) h3)
          (Nat.mul_le_mul_left (r - 1) hquot)

/-- Cast-quotient real ratio form of `Nat.mul_lt_sub_one_mul_div_pow_sub_one`: for prime $p$,
$1 \le b < m$ with $b \mid m$, Zsigmondy prime $r$ for $(p, m)$, and
$(p, m) \notin \{(2, 2), (2, 4), (2, 6)\}$, $m < (1 - 1 / r) ((p^m - 1) / (p^b - 1))$. -/
theorem natCast_lt_one_sub_inv_mul_div_pow_sub_one {p b m r : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hdvd : b ∣ m) (hlt : b < m) (hprim : IsZsigmondyPrime p m r)
    (hnot_two : ¬ (p = 2 ∧ (m = 2 ∨ m = 4 ∨ m = 6))) :
    (m : ℝ) < (1 - 1 / (r : ℝ)) * (((p ^ m - 1) / (p ^ b - 1) : ℕ) : ℝ) := by
  have hr : 1 ≤ r := hprim.prime.one_lt.le
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcast : ((r * m : ℕ) : ℝ) <
      (((r - 1) * ((p ^ m - 1) / (p ^ b - 1)) : ℕ) : ℝ) :=
    Nat.cast_lt.mpr (mul_lt_sub_one_mul_div_pow_sub_one hp hb hdvd hlt hprim hnot_two)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one] at hcast
  rw [one_sub_div hr_pos.ne', div_mul_eq_mul_div, lt_div_iff₀ hr_pos]
  linarith

/-- Exact real-division form of `Nat.mul_lt_sub_one_mul_div_pow_sub_one`: for prime $p$,
$1 \le b < m$ with $b \mid m$, Zsigmondy prime $r$ for $(p, m)$, and
$(p, m) \notin \{(2, 2), (2, 4), (2, 6)\}$, $m < (1 - 1 / r) ((p^m - 1) / (p^b - 1))$ in
$\mathbb{R}$. -/
theorem lt_one_sub_inv_mul_div_pow_sub_one_real {p b m r : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hdvd : b ∣ m) (hlt : b < m) (hprim : IsZsigmondyPrime p m r)
    (hnot_two : ¬ (p = 2 ∧ (m = 2 ∨ m = 4 ∨ m = 6))) :
    (m : ℝ) < (1 - 1 / (r : ℝ)) * (((p : ℝ) ^ m - 1) / ((p : ℝ) ^ b - 1)) := by
  have hlt_cast := natCast_lt_one_sub_inv_mul_div_pow_sub_one hp hb hdvd hlt hprim hnot_two
  have hpb_dvd : p ^ b - 1 ∣ p ^ m - 1 := Nat.pow_sub_one_dvd_pow_sub_one p hdvd
  have hpb_gt1 : 1 < p ^ b := Nat.one_lt_pow (by omega) hp.one_lt
  have hpm_gt1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp.one_lt
  have hpb_ne : ((p ^ b - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ^ b - 1 ≠ 0)
  rw [Nat.cast_div hpb_dvd hpb_ne, Nat.cast_sub hpm_gt1.le, Nat.cast_sub hpb_gt1.le,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hlt_cast
  exact hlt_cast
end PrimePowerQuotientInequalities

end Nat

end
