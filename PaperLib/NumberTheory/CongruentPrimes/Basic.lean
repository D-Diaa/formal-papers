module

public import PaperLib.NumberTheory.CongruentPrimes.Defs
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Base Cases and Hypothesis-Sharpness (under standard Lean axioms) Obstructions for Congruent Primes

This module develops standard Lean axioms consequences of `Nat.nthPrimeOne`,
`Nat.HasConsecutivePrimesModEq`, and `Nat.HasConsecutivePrimesModOne`, free of external
`megatheorem` axioms:

1. **Arbitrary-length trivial-modulus base cases ($q = 1$, $q = 2$)**: every prime modulo $1$
   satisfies any congruence, and every prime $p_n \ge 3$ ($n \ge 2$) is odd, yielding infinitely
   many runs of consecutive primes congruent to $a \pmod{q}$ whenever $q \in \{1, 2\}$ and
   $\gcd(a, q) = 1$.
2. **Unconditional single-prime ($k = 1$) arithmetic progression base cases via Dirichlet's
   theorem**: infinitely many primes $p_n \equiv a \pmod{q}$ and arbitrary shifts $m$ satisfying
   $p_{m+n} \equiv a \pmod{q}$ whenever $q \ge 1$ and $\gcd(a, q) = 1$, giving unconditional
   $k = 1$ witnesses for `Nat.HasConsecutivePrimesModEq q a 1` and
   `Nat.HasConsecutivePrimesModOne q 1`.
3. **Explicit small-modulus witnesses and negative witnesses**: explicit witnesses $m = 1$ for
   `Nat.HasConsecutivePrimesModOne 2 1 1` and $m = 5$ for `Nat.HasConsecutivePrimesModOne 4 2 5`
   ($p_6 = 13$, $p_7 = 17$), together with the negative witness
   `¬ Nat.HasConsecutivePrimesModOne 2 1 0`.
4. **Hypothesis-sharpness counterexamples**: refutations showing that neither coprimality
   $\gcd(a, q) = 1$ (which fails whenever $\gcd(a, q) > 1$ and $k \ge 2$) nor positivity $q \ge 1$
   (which fails at $q = 0$ for every $k \ge 1$) can be dropped from Shiu's theorem.

## Main declarations

- `Nat.frequently_nth_prime_add_modEq_one`, `Nat.hasConsecutivePrimesModEq_one_left`,
  `Nat.frequently_nth_prime_add_modEq_two`, `Nat.hasConsecutivePrimesModOne_two`: arbitrary-length
  base cases (under standard Lean axioms) at $q = 1$ and $q = 2$.
- `Nat.frequently_nth_prime_modEq`, `Nat.exists_nthPrimeOne_add_modEq`,
  `Nat.exists_nthPrimeOne_add_modEq_one`, `Nat.frequently_hasConsecutivePrimesModEq_one`,
  `Nat.frequently_hasConsecutivePrimesModOne_one`, `Nat.exists_hasConsecutivePrimesModEq_one`,
  `Nat.exists_hasConsecutivePrimesModOne_one`: unconditional Dirichlet ($k = 1$) witnesses.
- `Nat.hasConsecutivePrimesModOne_two_one_one`, `Nat.exists_dyadic_consecutive_primes_one`,
  `Nat.hasConsecutivePrimesModOne_four_two_five`, `Nat.exists_dyadic_consecutive_primes_two`,
  `Nat.not_hasConsecutivePrimesModOne_two_one_zero`: explicit witnesses and non-tautologicality.
- `Nat.not_exists_hasConsecutivePrimesModEq_of_not_coprime`,
  `Nat.not_frequently_nth_prime_add_modEq_of_not_coprime`,
  `Nat.not_frequently_nth_prime_add_modEq_zero`: hypothesis-sharpness refutations for $\gcd(a, q)$
  and $q \ge 1$.
-/

@[expose] public section

namespace Nat

/-! ### 1. Arbitrary-Length Base Cases for Moduli $q = 1$ and $q = 2$ -/

/-- Every block of consecutive primes of arbitrary length $k$ is congruent to any $a \in \mathbb{N}$
modulo $q = 1$. -/
theorem hasConsecutivePrimesModEq_one_left (a k m : ℕ) :
    HasConsecutivePrimesModEq 1 a k m := by
  rw [hasConsecutivePrimesModEq_iff]
  intro _ _
  exact Nat.modEq_one

/-- Unconditional base case (under standard Lean axioms) $q = 1$: for every $a, k \in \mathbb{N}$,
  infinitely many
blocks of $k$ consecutive primes satisfy $p_{n+j} \equiv a \pmod{1}$. -/
theorem frequently_nth_prime_add_modEq_one (a k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD 1] :=
  Filter.Frequently.of_forall fun _ _ _ ↦ Nat.modEq_one

/-- Every block of $k$ consecutive odd primes starting at $m \ge 1$ (so $p_{m+i} \ge p_2 = 3$)
satisfies $p_{m+i} \equiv a \pmod{2}$ whenever $\gcd(a, 2) = 1$. -/
theorem hasConsecutivePrimesModEq_two_of_odd {a k m : ℕ} (hcop : a.Coprime 2) (hm : 1 ≤ m) :
    HasConsecutivePrimesModEq 2 a k m := by
  rw [hasConsecutivePrimesModEq_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  have hlt : 2 < nthPrimeOne (m + i) := by
    rw [← nthPrimeOne_one]
    exact nthPrimeOne_lt_nthPrimeOne le_rfl (by omega)
  have hp_odd : nthPrimeOne (m + i) % 2 = 1 :=
    ((nthPrimeOne_prime (m + i)).eq_two_or_odd.resolve_left hlt.ne')
  have ha_odd : a % 2 = 1 := by
    by_contra ha0
    have ha2 : a % 2 = 0 := by omega
    have h2dvd : 2 ∣ a := Nat.dvd_of_mod_eq_zero ha2
    have h2 : 2 ∣ Nat.gcd a 2 := Nat.dvd_gcd h2dvd (dvd_refl 2)
    rw [hcop.gcd_eq_one] at h2
    omega
  rw [Nat.ModEq, hp_odd, ha_odd]

/-- Every block of $k$ consecutive primes starting at $m \ge 1$ is congruent to $1$ modulo $2$. -/
theorem hasConsecutivePrimesModOne_two (k : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    HasConsecutivePrimesModOne 2 k m := by
  rw [hasConsecutivePrimesModOne_iff_modEq]
  exact hasConsecutivePrimesModEq_two_of_odd (Nat.coprime_one_left 2) hm

/-- Unconditional base case (under standard Lean axioms) $q = 2$: for every $a$ coprime to $2$ and
  every length
$k \in \mathbb{N}$, infinitely many blocks of $k$ consecutive primes satisfy
$p_{n+j} \equiv a \pmod{2}$. -/
theorem frequently_nth_prime_add_modEq_two {a : ℕ} (hcop : a.Coprime 2) (k : ℕ) :
    ∃ᶠ n in Filter.atTop, ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD 2] := by
  refine (Filter.eventually_ge_atTop 1).frequently.mono fun n hn ↦ ?_
  exact (hasConsecutivePrimesModEq_iff_nth 2 a k n).mp
    (hasConsecutivePrimesModEq_two_of_odd hcop hn)

/-! ### 2. Unconditional Dirichlet ($k = 1$) Witnesses and Explicit Dyadic Cases -/

/-- By Dirichlet's theorem on primes in arithmetic progressions, for every $q \ge 1$ and $a$
coprime to $q$, infinitely many $0$-indexed primes satisfy $\mathrm{nth}\,\mathrm{Prime}\,n \equiv a
\pmod{q}$. -/
theorem frequently_nth_prime_modEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ∃ᶠ n in Filter.atTop, Nat.nth Nat.Prime n ≡ a [MOD q] := by
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨p, hgt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (Nat.nth Nat.Prime N) (by omega : q ≠ 0) hcop
  have hlt : N < Nat.count Nat.Prime p := by
    by_contra! hle
    have hmono : Nat.nth Nat.Prime (Nat.count Nat.Prime p) ≤ Nat.nth Nat.Prime N :=
      nth_monotone infinite_setOfPred_prime hle
    rw [nth_count hp] at hmono
    omega
  refine ⟨Nat.count Nat.Prime p, hlt.le, ?_⟩
  rwa [nth_count hp]

/-- By Dirichlet's theorem on primes in arithmetic progressions, for every modulus $q \ge 1$, every
residue $a$ coprime to $q$, and every shift $n \in \mathbb{N}$, there exists $m \in \mathbb{N}$
such that $p_{m+n} \equiv a \pmod{q}$. -/
theorem exists_nthPrimeOne_add_modEq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) (n : ℕ) :
    ∃ m : ℕ, nthPrimeOne (m + n) ≡ a [MOD q] := by
  obtain ⟨p, hgt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (nthPrimeOne n) (by omega : q ≠ 0) hcop
  obtain ⟨k, _, hkp⟩ := exists_nthPrimeOne_eq hp
  have hnk : n < k := by
    by_contra! hle
    have hmono := nthPrimeOne_le_nthPrimeOne hle
    omega
  refine ⟨k - n, ?_⟩
  rwa [Nat.sub_add_cancel hnk.le, hkp]

/-- For every modulus $q \ge 1$ and every shift $n \in \mathbb{N}$, there exists $m \in \mathbb{N}$
such that $p_{m+n} \equiv 1 \pmod{q}$. -/
theorem exists_nthPrimeOne_add_modEq_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∃ m : ℕ, nthPrimeOne (m + n) ≡ 1 [MOD q] :=
  exists_nthPrimeOne_add_modEq hq (Nat.coprime_one_left q) n

/-- Unconditional $k = 1$ case: for every $q \ge 1$ and every $a$ coprime to $q$, infinitely many
$m \in \mathbb{N}$ satisfy `Nat.HasConsecutivePrimesModEq q a 1 m`. -/
theorem frequently_hasConsecutivePrimesModEq_one {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ∃ᶠ m in Filter.atTop, HasConsecutivePrimesModEq q a 1 m :=
  (frequently_nth_prime_modEq hq hcop).mono fun m hm ↦
    (hasConsecutivePrimesModEq_iff_nth q a 1 m).mpr fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      simpa only [add_zero] using hm

/-- Unconditional $k = 1$ case: for every $q \ge 1$, infinitely many $m \in \mathbb{N}$ satisfy
`Nat.HasConsecutivePrimesModOne q 1 m`. -/
theorem frequently_hasConsecutivePrimesModOne_one {q : ℕ} (hq : 1 ≤ q) :
    ∃ᶠ m in Filter.atTop, HasConsecutivePrimesModOne q 1 m :=
  frequently_hasConsecutivePrimesModEq_one hq (Nat.coprime_one_left q)

/-- Unconditional $k = 1$ case: for every $q \ge 1$ and every $a$ coprime to $q$, there exists
$m \in \mathbb{N}$ satisfying `Nat.HasConsecutivePrimesModEq q a 1 m`. -/
theorem exists_hasConsecutivePrimesModEq_one {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ∃ m : ℕ, HasConsecutivePrimesModEq q a 1 m :=
  (frequently_hasConsecutivePrimesModEq_one hq hcop).exists

/-- Unconditional $k = 1$ case: for every $q \ge 1$, there exists $m \in \mathbb{N}$ satisfying
`Nat.HasConsecutivePrimesModOne q 1 m`. -/
theorem exists_hasConsecutivePrimesModOne_one {q : ℕ} (hq : 1 ≤ q) :
    ∃ m : ℕ, HasConsecutivePrimesModOne q 1 m :=
  exists_hasConsecutivePrimesModEq_one hq (Nat.coprime_one_left q)

/-- Explicit witness $m = 1$ for `Nat.HasConsecutivePrimesModOne 2 1 1`
($p_2 = 3 \equiv 1 \pmod{2}$). -/
theorem hasConsecutivePrimesModOne_two_one_one : HasConsecutivePrimesModOne 2 1 1 := by
  rw [hasConsecutivePrimesModOne_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain rfl : i = 1 := by omega
  change nthPrimeOne 2 ≡ 1 [MOD 2]
  rw [nthPrimeOne_two]
  decide

/-- The dyadic prime-string congruence holds unconditionally at $n = 1$ (witnessed by $m = 1$). -/
theorem exists_dyadic_consecutive_primes_one :
    ∃ m : ℕ, HasConsecutivePrimesModOne (2 ^ 1) 1 m := ⟨1, hasConsecutivePrimesModOne_two_one_one⟩

/-- Explicit witness $m = 5$ for `Nat.HasConsecutivePrimesModOne 4 2 5`
($p_6 = 13 \equiv 1 \pmod{4}$ and $p_7 = 17 \equiv 1 \pmod{4}$). -/
theorem hasConsecutivePrimesModOne_four_two_five : HasConsecutivePrimesModOne 4 2 5 := by
  rw [hasConsecutivePrimesModOne_iff]
  intro i hi
  rw [Finset.mem_Icc] at hi
  obtain rfl | rfl : i = 1 ∨ i = 2 := by omega
  · change nthPrimeOne 6 ≡ 1 [MOD 4]
    rw [nthPrimeOne_six]
    decide
  · change nthPrimeOne 7 ≡ 1 [MOD 4]
    rw [nthPrimeOne_seven]
    decide

/-- The dyadic prime-string congruence holds unconditionally at $n = 2$ (witnessed by $m = 5$). -/
theorem exists_dyadic_consecutive_primes_two :
    ∃ m : ℕ, HasConsecutivePrimesModOne (2 ^ 2) 2 m := ⟨5, hasConsecutivePrimesModOne_four_two_five⟩

/-- Negative witness showing `Nat.HasConsecutivePrimesModOne` is non-tautological: at $q = 2, k = 1,
m = 0$, $p_1 = 2 \not\equiv 1 \pmod{2}$. -/
theorem not_hasConsecutivePrimesModOne_two_one_zero : ¬ HasConsecutivePrimesModOne 2 1 0 := by
  intro h
  rw [hasConsecutivePrimesModOne_iff] at h
  have h1 := h 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  rw [zero_add, nthPrimeOne_one] at h1
  revert h1
  decide

/-! ### 3. Hypothesis-Sharpness Counterexamples -/

/-- Coprimality obstruction for consecutive congruent primes: if $\gcd(a, q) > 1$ and $k \ge 2$, no
block of $k$ consecutive primes can all be congruent to $a$ modulo $q$, since $\gcd(a, q)$ would
divide two distinct primes $p_{m+1} < p_{m+2}$. -/
theorem not_exists_hasConsecutivePrimesModEq_of_not_coprime {q a k : ℕ}
    (hg : 1 < Nat.gcd a q) (hk : 2 ≤ k) :
    ¬ ∃ m : ℕ, HasConsecutivePrimesModEq q a k m := by
  rintro ⟨m, hm⟩
  rw [hasConsecutivePrimesModEq_iff] at hm
  set d := Nat.gcd a q
  have hda : d ∣ a := Nat.gcd_dvd_left a q
  have hdq : d ∣ q := Nat.gcd_dvd_right a q
  have hdvd_prime : ∀ i ∈ Finset.Icc 1 k, d ∣ nthPrimeOne (m + i) := by
    intro i hi
    have hmod : nthPrimeOne (m + i) ≡ a [MOD d] := (hm i hi).of_dvd hdq
    rw [Nat.ModEq, Nat.mod_eq_zero_of_dvd hda] at hmod
    exact Nat.dvd_of_mod_eq_zero hmod
  have hd1 : d ∣ nthPrimeOne (m + 1) :=
    hdvd_prime 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have hd2 : d ∣ nthPrimeOne (m + 2) :=
    hdvd_prime 2 (Finset.mem_Icc.mpr ⟨by omega, hk⟩)
  have heq1 : nthPrimeOne (m + 1) = d :=
    ((nthPrimeOne_prime (m + 1)).dvd_iff_eq hg.ne').mp hd1
  have heq2 : nthPrimeOne (m + 2) = d :=
    ((nthPrimeOne_prime (m + 2)).dvd_iff_eq hg.ne').mp hd2
  have hlt : nthPrimeOne (m + 1) < nthPrimeOne (m + 2) :=
    nthPrimeOne_lt_nthPrimeOne (by omega) (by omega)
  omega

/-- Hypothesis-sharpness refutation for `a.Coprime q`: whenever $\gcd(a, q) > 1$ and $k \ge 2$,
infinitely many $k$-term runs of consecutive primes congruent to $a$ modulo $q$ cannot exist (not
even a single run exists). -/
theorem not_frequently_nth_prime_add_modEq_of_not_coprime {q a k : ℕ}
    (hg : 1 < Nat.gcd a q) (hk : 2 ≤ k) :
    ¬ ∃ᶠ n in Filter.atTop, ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD q] := by
  intro hfreq
  obtain ⟨m, -, hm⟩ := hfreq.forall_exists_of_atTop 0
  exact not_exists_hasConsecutivePrimesModEq_of_not_coprime hg hk
    ⟨m, (hasConsecutivePrimesModEq_iff_nth q a k m).mpr hm⟩

/-- Hypothesis-sharpness refutation for `1 ≤ q`: at $q = 0$, $p \equiv a \pmod{0}$ forces $p = a$,
so for every $k \ge 1$ and $a \in \mathbb{N}$ there cannot exist infinitely many blocks of $k$
consecutive primes congruent to $a$ modulo $0$. -/
theorem not_frequently_nth_prime_add_modEq_zero (a : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ᶠ n in Filter.atTop, ∀ j < k, Nat.nth Nat.Prime (n + j) ≡ a [MOD 0] := by
  intro hfreq
  obtain ⟨n, hge, hn⟩ := hfreq.forall_exists_of_atTop (a + 1)
  have hmod : Nat.nth Nat.Prime n ≡ a [MOD 0] := by simpa using hn 0 hk
  rw [Nat.modEq_zero_iff] at hmod
  have hgt : n < Nat.nth Nat.Prime n := by
    have hle : n + 1 ≤ nthPrimeOne (n + 1) := le_nthPrimeOne (n + 1)
    rw [nthPrimeOne_succ] at hle
    omega
  omega

/-- Negative witness at $q = 0$: `Nat.HasConsecutivePrimesModOne 0 k m` fails for all $k \ge 1$
and $m \in \mathbb{N}$ because every prime satisfies $p_{m+1} \ge 2 > 1$. -/
theorem not_exists_hasConsecutivePrimesModOne_zero {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ m : ℕ, HasConsecutivePrimesModOne 0 k m := by
  rintro ⟨m, hm⟩
  rw [hasConsecutivePrimesModOne_iff] at hm
  have h1 : nthPrimeOne (m + 1) ≡ 1 [MOD 0] := hm 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  rw [Nat.modEq_zero_iff] at h1
  have hp2 := two_le_nthPrimeOne (m + 1)
  omega

end Nat
