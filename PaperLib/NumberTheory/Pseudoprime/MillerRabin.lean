module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import Mathlib.Tactic.Simproc.Factors

/-!
# The Miller--Rabin Primality Test and Strong Pseudoprimes

This module formalizes the Miller--Rabin strong probable-primality test, strong pseudoprimes,
a kernel-fast logarithmic modular-exponentiation decision procedure, prime soundness and reduction
to Fermat probable primality, the Rabin--Monier--Arnault squarefree characterization via `2`-adic
valuations of multiplicative orders modulo prime factors, and Arnault's Jacobi-symbol criterion for
constructing Carmichael numbers that are strong pseudoprimes.

1. **Logarithmic `2`-adic splitting (`Nat.twoAdicSplit`)**: computes `(s, d)` by well-founded
   division by `2` in $O(\log_2 m)$ steps without prime factorization, identifying `s` with
   `m.factorization 2` and `d` with `ordCompl[2] m` for `m ≠ 0`.
2. **Strong probable primes, strong pseudoprimes, and fast decidability**: defines
   `Nat.IsStrongProbablePrime` and `Nat.IsStrongPseudoprime`, establishes boundary lemmas, and
   constructs `Nat.decideStrongProbablePrime` via `Nat.twoAdicSplit`, `Nat.powMod`, and iterative
   modular squaring `Nat.millerRabinLoop`, equipping `Nat.IsStrongProbablePrime` with a fast
   kernel-reducible `Decidable` instance.
3. **Prime soundness and Fermat reduction**: proves that every prime `p` is a strong probable prime
   to every base `b` not divisible by `p`, and that every strong probable prime (respectively,
   strong pseudoprime) is coprime to its base and is a Fermat probable prime (respectively, Fermat
   pseudoprime).
4. **Rabin--Monier--Arnault characterization, Arnault's criterion, and benchmarks**: characterizes
   strong probable primality for odd squarefree moduli and Carmichael numbers by constancy of
   `((orderOf (b : ZMod p)).factorization 2)` across prime divisors `p ∣ n`, derives Arnault's
   Jacobi-symbol criterion for Carmichael strong pseudoprimes, and verifies classic positive and
   negative benchmarks on `561`, `2047`, and `8911`.

## Main declarations

- `Nat.twoAdicSplit`, `Nat.twoAdicSplit_def`, `Nat.odd_twoAdicSplit_snd`,
  `Nat.twoAdicSplit_snd_mul_two_pow`, `Nat.twoAdicSplit_fst_eq_factorization`,
  `Nat.twoAdicSplit_snd_eq_ordCompl`: fast $O(\log_2 m)$ `2`-adic splitting and bridges to
  `Nat.factorization` and `ordCompl[2]`.
- `Nat.IsStrongProbablePrime`, `Nat.isStrongProbablePrime_def`, `Nat.isStrongProbablePrime_iff`,
  `Nat.not_isStrongProbablePrime_zero`, `Nat.not_isStrongProbablePrime_one`,
  `Nat.not_isStrongProbablePrime_base_zero`, `Nat.isStrongProbablePrime_base_one`,
  `Nat.IsStrongPseudoprime`, `Nat.isStrongPseudoprime_def`, `Nat.isStrongPseudoprime_iff`:
  strong probable primes and strong pseudoprimes.
- `Nat.millerRabinLoop`, `Nat.decideStrongProbablePrime`,
  `Nat.decideStrongProbablePrime_eq_true_iff`, `Nat.instDecidableIsStrongProbablePrime`:
  kernel-fast Miller--Rabin Boolean checker and `Decidable` instance.
- `Nat.Prime.isStrongProbablePrime`, `Nat.Prime.isStrongProbablePrime_of_coprime`,
  `Nat.IsStrongProbablePrime.one_lt`, `Nat.IsStrongProbablePrime.coprime`,
  `Nat.IsStrongProbablePrime.zmod_pow_sub_one_eq_one`,
  `Nat.IsStrongProbablePrime.probablePrime`, `Nat.IsStrongPseudoprime.fermatPsp`:
  soundness on primes and reduction to Fermat probable primes and pseudoprimes.
- `Nat.isStrongProbablePrime_iff_zmod_of_odd_squarefree`,
  `Nat.isStrongProbablePrime_iff_of_odd_squarefree`,
  `Nat.IsCarmichael.isStrongProbablePrime_iff`,
  `Nat.IsCarmichael.isStrongPseudoprime_of_forall_prime_jacobiSym_eq_neg_one`:
  Rabin--Monier--Arnault squarefree characterization and Arnault's Jacobi-symbol criterion.
- `Nat.not_isStrongProbablePrime_561_two`, `Nat.isStrongPseudoprime_2047_two`,
  `Nat.not_isStrongProbablePrime_2047_three`, `Nat.isCarmichael_8911`,
  `Nat.isStrongPseudoprime_8911_three`,
  `Nat.probablePrime_three_zero_and_not_isStrongProbablePrime`,
  `Nat.not_isStrongProbablePrime_two_pow_176_prod_two`: positive, negative, sharpness, and
  352-bit composite benchmarks.
-/

@[expose] public section

namespace Nat

/-! ### 1. Fast Logarithmic `2`-Adic Splitting -/

section TwoAdicSplit

/-- Splits a natural number `m` into `(s, d)` by well-founded division by `2` in $O(\log_2 m)$
steps without prime factorization, satisfying `d * 2 ^ s = m` for all `m` and
`(s, d) = (m.factorization 2, ordCompl[2] m)` for `m ≠ 0`. -/
@[semireducible]
def twoAdicSplit (m : ℕ) : ℕ × ℕ :=
  if m = 0 ∨ m % 2 = 1 then (0, m)
  else
    let p := twoAdicSplit (m / 2)
    (p.1 + 1, p.2)
termination_by m

/-- Unfolding equation for `Nat.twoAdicSplit`. -/
theorem twoAdicSplit_def (m : ℕ) :
    twoAdicSplit m =
      if m = 0 ∨ m % 2 = 1 then (0, m)
      else
        let p := twoAdicSplit (m / 2)
        (p.1 + 1, p.2) := by
  rw [twoAdicSplit]

/-- At `0`, `Nat.twoAdicSplit 0` evaluates to `(0, 0)`. -/
@[simp, grind =]
theorem twoAdicSplit_zero : twoAdicSplit 0 = (0, 0) := by
  rw [twoAdicSplit_def]
  simp

/-- For every nonzero natural number `m`, the odd-part component `(twoAdicSplit m).2` is odd. -/
theorem odd_twoAdicSplit_snd {m : ℕ} (hm : m ≠ 0) : Odd (twoAdicSplit m).2 := by
  fun_induction twoAdicSplit m with
  | case1 m h =>
    exact odd_iff.mpr (h.resolve_left hm)
  | case2 m h p ih =>
    subst p
    exact ih (by omega)

/-- For every natural number `m`, `(twoAdicSplit m).2 * 2 ^ (twoAdicSplit m).1 = m`. -/
theorem twoAdicSplit_snd_mul_two_pow (m : ℕ) :
    (twoAdicSplit m).2 * 2 ^ (twoAdicSplit m).1 = m := by
  fun_induction twoAdicSplit m with
  | case1 m _ =>
    simp
  | case2 m h p ih =>
    subst p
    have hm2 : (m / 2) * 2 = m := by omega
    calc (twoAdicSplit (m / 2)).2 * 2 ^ ((twoAdicSplit (m / 2)).1 + 1)
        = (twoAdicSplit (m / 2)).2 * 2 ^ (twoAdicSplit (m / 2)).1 * 2 := by ring
      _ = (m / 2) * 2 := by rw [ih]
      _ = m := hm2

/-- For `m ≠ 0`, `(twoAdicSplit m).2` equals the odd part `ordCompl[2] m`. -/
@[simp, grind =]
theorem twoAdicSplit_snd_eq_ordCompl {m : ℕ} (hm : m ≠ 0) :
    (twoAdicSplit m).2 = ordCompl[2] m := by
  have hodd : ¬ 2 ∣ (twoAdicSplit m).2 := (odd_twoAdicSplit_snd hm).not_two_dvd_nat
  have hmul : 2 ^ (twoAdicSplit m).1 * (twoAdicSplit m).2 = m := by
    rw [mul_comm, twoAdicSplit_snd_mul_two_pow]
  conv_rhs => rw [← hmul]
  exact (ordCompl_pow_mul_of_not_dvd (twoAdicSplit m).1 prime_two hodd).symm

/-- For `m ≠ 0`, `(twoAdicSplit m).1` equals the `2`-adic valuation `m.factorization 2`. -/
@[simp, grind =]
theorem twoAdicSplit_fst_eq_factorization {m : ℕ} (hm : m ≠ 0) :
    (twoAdicSplit m).1 = m.factorization 2 := by
  have hd_odd : Odd (twoAdicSplit m).2 := odd_twoAdicSplit_snd hm
  have hd_ne : (twoAdicSplit m).2 ≠ 0 := hd_odd.pos.ne'
  have hd_ndvd : ¬ 2 ∣ (twoAdicSplit m).2 := hd_odd.not_two_dvd_nat
  conv_rhs => rw [← twoAdicSplit_snd_mul_two_pow m]
  rw [factorization_mul hd_ne (by positivity), Finsupp.add_apply,
    factorization_eq_zero_of_not_dvd hd_ndvd, zero_add, factorization_pow, Finsupp.smul_apply,
    prime_two.factorization_self, smul_eq_mul, mul_one]

end TwoAdicSplit

/-! ### 2. Strong Probable Primes, Strong Pseudoprimes, and Fast Decidability -/

section Defs

/-- A natural number `n` is a **strong probable prime** to base `b` (passes the Miller--Rabin test
to base `b`) if `1 < n` and, writing `n - 1 = d * 2 ^ s` with `d = ordCompl[2] (n - 1)` odd and
`s = (n - 1).factorization 2`, either `b ^ d ≡ 1 (mod n)` or `b ^ (d * 2 ^ r) ≡ -1 (mod n)` for
some `0 ≤ r < s`. -/
def IsStrongProbablePrime (n b : ℕ) : Prop :=
  1 < n ∧
    ((b : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
      ∃ r < (n - 1).factorization 2, (b : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1)

/-- Definitional equality for `Nat.IsStrongProbablePrime`. -/
theorem isStrongProbablePrime_def (n b : ℕ) :
    IsStrongProbablePrime n b =
      (1 < n ∧
        ((b : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
          ∃ r < (n - 1).factorization 2, (b : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1)) :=
  rfl

/-- Unfolding equivalence for `Nat.IsStrongProbablePrime`. -/
theorem isStrongProbablePrime_iff {n b : ℕ} :
    IsStrongProbablePrime n b ↔
      1 < n ∧
        ((b : ZMod n) ^ ordCompl[2] (n - 1) = 1 ∨
          ∃ r < (n - 1).factorization 2, (b : ZMod n) ^ (ordCompl[2] (n - 1) * 2 ^ r) = -1) :=
  Iff.rfl

/-- `0` is not a strong probable prime to any base `b`. -/
@[simp]
theorem not_isStrongProbablePrime_zero (b : ℕ) : ¬ IsStrongProbablePrime 0 b := by
  simp [IsStrongProbablePrime]

/-- `1` is not a strong probable prime to any base `b`. -/
@[simp]
theorem not_isStrongProbablePrime_one (b : ℕ) : ¬ IsStrongProbablePrime 1 b := by
  simp [IsStrongProbablePrime]

/-- No natural number `n` is a strong probable prime to base `0`. -/
@[simp]
theorem not_isStrongProbablePrime_base_zero (n : ℕ) : ¬ IsStrongProbablePrime n 0 := by
  rintro ⟨hn, h⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn.ne'
  have hd : ordCompl[2] (n - 1) ≠ 0 := (ordCompl_pos 2 (by omega)).ne'
  rcases h with h1 | ⟨r, _, hr⟩
  · rw [cast_zero, zero_pow hd] at h1
    exact zero_ne_one h1
  · have hdr : ordCompl[2] (n - 1) * 2 ^ r ≠ 0 := mul_ne_zero hd (by positivity)
    rw [cast_zero, zero_pow hdr] at hr
    exact neg_ne_zero.mpr one_ne_zero hr.symm

/-- A natural number `n` is a strong probable prime to base `1` if and only if `1 < n`. -/
@[simp]
theorem isStrongProbablePrime_base_one {n : ℕ} : IsStrongProbablePrime n 1 ↔ 1 < n := by
  refine ⟨fun h ↦ h.1, fun hn ↦ ⟨hn, Or.inl ?_⟩⟩
  simp

/-- An odd composite natural number `n` is a **strong pseudoprime** to base `b` if it is a strong
probable prime to base `b`. -/
def IsStrongPseudoprime (n b : ℕ) : Prop :=
  Odd n ∧ ¬ n.Prime ∧ IsStrongProbablePrime n b

/-- Definitional equality for `Nat.IsStrongPseudoprime`. -/
theorem isStrongPseudoprime_def (n b : ℕ) :
    IsStrongPseudoprime n b = (Odd n ∧ ¬ n.Prime ∧ IsStrongProbablePrime n b) :=
  rfl

/-- Unfolding equivalence for `Nat.IsStrongPseudoprime`. -/
@[simp, grind =]
theorem isStrongPseudoprime_iff {n b : ℕ} :
    IsStrongPseudoprime n b ↔ Odd n ∧ ¬ n.Prime ∧ IsStrongProbablePrime n b :=
  Iff.rfl

/-- Iterative squaring loop of the Miller--Rabin test: checks whether `k` successive squarings of
`x` modulo `n` hit `n - 1`. -/
def millerRabinLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => (x == n - 1) || millerRabinLoop n k ((x * x) % n)

/-- Unfolding equation for `Nat.millerRabinLoop`. -/
theorem millerRabinLoop_def (n k x : ℕ) :
    millerRabinLoop n k x =
      match k with
      | 0 => false
      | k' + 1 => (x == n - 1) || millerRabinLoop n k' ((x * x) % n) := by
  cases k <;> rfl

/-- Base step of `Nat.millerRabinLoop` at `0` remaining squarings. -/
@[simp, grind =]
theorem millerRabinLoop_zero (n x : ℕ) : millerRabinLoop n 0 x = false :=
  rfl

/-- Successor step of `Nat.millerRabinLoop` at `k + 1` remaining squarings. -/
@[simp, grind =]
theorem millerRabinLoop_succ (n k x : ℕ) :
    millerRabinLoop n (k + 1) x = ((x == n - 1) || millerRabinLoop n k ((x * x) % n)) :=
  rfl

private lemma zmod_natCast_eq_one_iff_of_lt {n x : ℕ} (hn : 1 < n) (hx : x < n) :
    (x : ZMod n) = 1 ↔ x = 1 := by
  have : NeZero n := ⟨by omega⟩
  have : Fact (1 < n) := ⟨hn⟩
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_one n] at hval
  · rintro rfl
    exact cast_one

private lemma zmod_natCast_eq_neg_one_iff_of_lt {n x : ℕ} (hn : 1 < n) (hx : x < n) :
    (x : ZMod n) = -1 ↔ x = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    have hadd : ((n - 1 : ℕ) : ZMod n) + 1 = ((n - 1 + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [hadd, Nat.sub_add_cancel hn.le, ZMod.natCast_self]
  rw [← hneg]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt (by omega)] at hval
  · rintro rfl
    rfl

private lemma millerRabinLoop_eq_true_iff {n : ℕ} (hn : 1 < n) :
    ∀ (k : ℕ) {x : ℕ}, x < n →
      (millerRabinLoop n k x = true ↔ ∃ r < k, (x : ZMod n) ^ (2 ^ r) = -1)
  | 0, x, _ => by simp
  | k + 1, x, hx => by
    have hsq_lt : (x * x) % n < n := mod_lt _ (by omega)
    rw [millerRabinLoop_succ, Bool.or_eq_true, beq_iff_eq,
      millerRabinLoop_eq_true_iff hn k hsq_lt, ← zmod_natCast_eq_neg_one_iff_of_lt hn hx]
    constructor
    · rintro (h0 | ⟨r', hr', hpow⟩)
      · exact ⟨0, by omega, by simpa using h0⟩
      · refine ⟨r' + 1, by omega, ?_⟩
        rw [ZMod.natCast_mod, cast_mul, ← sq, ← pow_mul, ← pow_succ'] at hpow
        exact hpow
    · rintro ⟨r, hr, hpow⟩
      rcases r with _ | r'
      · exact Or.inl (by simpa using hpow)
      · refine Or.inr ⟨r', by omega, ?_⟩
        rw [ZMod.natCast_mod, cast_mul, ← sq, ← pow_mul, ← pow_succ']
        exact hpow

/-- Kernel-fast Boolean Miller--Rabin strong probable-primality checker using `Nat.twoAdicSplit`,
`Nat.powMod`, and iterative modular squaring `Nat.millerRabinLoop`, avoiding prime factorization at
runtime. -/
def decideStrongProbablePrime (n b : ℕ) : Bool :=
  if n ≤ 1 then false
  else
    let p := twoAdicSplit (n - 1)
    let x := Nat.powMod b p.2 n
    (x == 1) || millerRabinLoop n p.1 x

/-- Unfolding equation for `Nat.decideStrongProbablePrime`. -/
theorem decideStrongProbablePrime_def (n b : ℕ) :
    decideStrongProbablePrime n b =
      if n ≤ 1 then false
      else
        let p := twoAdicSplit (n - 1)
        let x := Nat.powMod b p.2 n
        (x == 1) || millerRabinLoop n p.1 x :=
  rfl

/-- Equivalence between the fast Boolean checker `Nat.decideStrongProbablePrime n b = true` and
`Nat.IsStrongProbablePrime n b`. -/
@[simp, grind =]
theorem decideStrongProbablePrime_eq_true_iff (n b : ℕ) :
    decideStrongProbablePrime n b = true ↔ IsStrongProbablePrime n b := by
  rw [decideStrongProbablePrime_def, isStrongProbablePrime_iff]
  split_ifs with hn
  · simp [show ¬ 1 < n by omega]
  · have hn1 : 1 < n := by omega
    have hm : n - 1 ≠ 0 := by omega
    have hx_lt : Nat.powMod b (twoAdicSplit (n - 1)).2 n < n := by
      rw [Nat.powMod_def]
      exact mod_lt _ (by omega)
    have hx_cast :
        ((Nat.powMod b (twoAdicSplit (n - 1)).2 n : ℕ) : ZMod n) =
          (b : ZMod n) ^ ordCompl[2] (n - 1) := by
      rw [Nat.powMod_def, ZMod.natCast_mod, cast_pow, twoAdicSplit_snd_eq_ordCompl hm]
    rw [Bool.or_eq_true, beq_iff_eq, millerRabinLoop_eq_true_iff hn1 _ hx_lt,
      ← zmod_natCast_eq_one_iff_of_lt hn1 hx_lt, hx_cast, twoAdicSplit_fst_eq_factorization hm]
    simp only [hn1, true_and, ← pow_mul]

/-- Fast kernel-reducible `Decidable` instance for `Nat.IsStrongProbablePrime` backed by
`Nat.decideStrongProbablePrime`. -/
instance instDecidableIsStrongProbablePrime (n b : ℕ) : Decidable (IsStrongProbablePrime n b) :=
  decidable_of_iff (decideStrongProbablePrime n b = true)
    (decideStrongProbablePrime_eq_true_iff n b)

/-- `Decidable` instance for `Nat.IsStrongPseudoprime`. -/
instance instDecidableIsStrongPseudoprime (n b : ℕ) : Decidable (IsStrongPseudoprime n b) :=
  decidable_of_iff _ isStrongPseudoprime_iff.symm

end Defs

/-! ### 3. Prime Soundness and Fermat Reduction -/

section Soundness

private lemma pow_two_pow_eq_one_dichotomy {R : Type*} [CommRing R] [IsDomain R] (x : R) :
    ∀ (k : ℕ), x ^ (2 ^ k) = 1 → x = 1 ∨ ∃ r < k, x ^ (2 ^ r) = -1
  | 0, h => Or.inl (by simpa using h)
  | k + 1, h => by
    have hsq : (x ^ (2 ^ k)) ^ 2 = 1 := by
      rw [pow_succ, pow_mul] at h
      exact h
    rcases sq_eq_one_iff.mp hsq with h1 | hneg
    · rcases pow_two_pow_eq_one_dichotomy x k h1 with hx1 | ⟨r, hr, hxr⟩
      · exact Or.inl hx1
      · exact Or.inr ⟨r, by omega, hxr⟩
    · exact Or.inr ⟨k, by omega, hneg⟩

/-- **Soundness of the Miller--Rabin test**: every prime `p` is a strong probable prime to every
base `b` not divisible by `p`. -/
theorem Prime.isStrongProbablePrime {p b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) :
    IsStrongProbablePrime p b := by
  have : Fact p.Prime := ⟨hp⟩
  have hb_ne : (b : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hfermat : (b : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hb_ne
  have hsplit : ordCompl[2] (p - 1) * 2 ^ ((p - 1).factorization 2) = p - 1 := by
    rw [mul_comm]
    exact ordProj_mul_ordCompl_eq_self (p - 1) 2
  rw [← hsplit, pow_mul] at hfermat
  refine ⟨hp.one_lt, ?_⟩
  simpa only [pow_mul] using
    pow_two_pow_eq_one_dichotomy ((b : ZMod p) ^ ordCompl[2] (p - 1))
      ((p - 1).factorization 2) hfermat

/-- Every prime `p` is a strong probable prime to every base `b` coprime to `p`. -/
theorem Prime.isStrongProbablePrime_of_coprime {p b : ℕ} (hp : p.Prime) (hb : b.Coprime p) :
    IsStrongProbablePrime p b :=
  hp.isStrongProbablePrime (hp.coprime_iff_not_dvd.mp hb.symm)

/-- A strong probable prime `n` satisfies `1 < n`. -/
theorem IsStrongProbablePrime.one_lt {n b : ℕ} (h : IsStrongProbablePrime n b) : 1 < n :=
  h.1

/-- If `n` is a strong probable prime to base `b`, then `b ≠ 0`. -/
theorem IsStrongProbablePrime.ne_zero_base {n b : ℕ} (h : IsStrongProbablePrime n b) : b ≠ 0 := by
  rintro rfl
  exact not_isStrongProbablePrime_base_zero n h

/-- Every strong probable prime `n` to base `b` satisfies Fermat's congruence
`(b : ZMod n) ^ (n - 1) = 1`. -/
theorem IsStrongProbablePrime.zmod_pow_sub_one_eq_one {n b : ℕ}
    (h : IsStrongProbablePrime n b) : (b : ZMod n) ^ (n - 1) = 1 := by
  let d := ordCompl[2] (n - 1)
  let s := (n - 1).factorization 2
  have hsplit : n - 1 = d * 2 ^ s := by
    dsimp only [d, s]
    rw [mul_comm, ordProj_mul_ordCompl_eq_self]
  rw [hsplit]
  rcases h.2 with h1 | ⟨r, hr, hneg⟩
  · change (b : ZMod n) ^ d = 1 at h1
    rw [pow_mul, h1, one_pow]
  · change r < s at hr
    change (b : ZMod n) ^ (d * 2 ^ r) = -1 at hneg
    have hexp : s = r + 1 + (s - (r + 1)) := by omega
    rw [hexp, pow_add, ← mul_assoc, pow_succ, ← mul_assoc, pow_mul, pow_mul, hneg, neg_one_sq,
      one_pow]

/-- Every strong probable prime to base `b` is a Fermat probable prime to base `b`. -/
theorem IsStrongProbablePrime.probablePrime {n b : ℕ} (h : IsStrongProbablePrime n b) :
    ProbablePrime n b :=
  (probablePrime_iff_zmod_one n h.ne_zero_base).mpr h.zmod_pow_sub_one_eq_one

/-- If `n` is a strong probable prime to base `b`, then `b` and `n` are coprime. -/
theorem IsStrongProbablePrime.coprime {n b : ℕ} (h : IsStrongProbablePrime n b) :
    b.Coprime n :=
  (coprime_of_probablePrime h.probablePrime h.one_lt.le (Nat.pos_of_ne_zero h.ne_zero_base)).symm

/-- A strong pseudoprime `n` is odd. -/
theorem IsStrongPseudoprime.odd {n b : ℕ} (h : IsStrongPseudoprime n b) : Odd n :=
  h.1

/-- A strong pseudoprime `n` is composite (`¬ n.Prime`). -/
theorem IsStrongPseudoprime.not_prime {n b : ℕ} (h : IsStrongPseudoprime n b) : ¬ n.Prime :=
  h.2.1

/-- A strong pseudoprime `n` to base `b` is a strong probable prime to base `b`. -/
theorem IsStrongPseudoprime.isStrongProbablePrime {n b : ℕ} (h : IsStrongPseudoprime n b) :
    IsStrongProbablePrime n b :=
  h.2.2

/-- Every strong pseudoprime to base `b` is a Fermat pseudoprime to base `b`. -/
theorem IsStrongPseudoprime.fermatPsp {n b : ℕ} (h : IsStrongPseudoprime n b) : FermatPsp n b :=
  ⟨h.isStrongProbablePrime.probablePrime, h.not_prime, h.isStrongProbablePrime.one_lt⟩

end Soundness

/-! ### 4. Rabin--Monier--Arnault Squarefree Characterization & Arnault's Criterion -/

section RabinMonierArnault

private lemma dvd_iff_forall_prime_dvd_of_squarefree {n m : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n) :
    n ∣ m ↔ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ m := by
  refine ⟨fun hnm p _ hpn ↦ hpn.trans hnm, fun h ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0
  · exact dvd_zero n
  · rw [← factorization_le_iff_dvd hn0 hm0]
    intro p
    by_cases hp : p.Prime
    · by_cases hpn : p ∣ n
      · rw [factorization_eq_one_of_squarefree hsq hp hpn]
        exact (hp.dvd_iff_one_le_factorization hm0).mp (h p hp hpn)
      · simp [factorization_eq_zero_of_not_dvd hpn]
    · simp [factorization_eq_zero_of_not_prime n hp]

private lemma zmod_eq_iff_forall_prime_castHom {n : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (x y : ZMod n) :
    x = y ↔ ∀ p : ℕ, p.Prime → ∀ hpn : p ∣ n,
      ZMod.castHom hpn (ZMod p) x = ZMod.castHom hpn (ZMod p) y := by
  have : NeZero n := ⟨hn0⟩
  constructor
  · rintro rfl _ _ _
    rfl
  · intro h
    rw [← sub_eq_zero]
    let z : ZMod n := x - y
    change z = 0
    have hz : ((z.val : ℕ) : ZMod n) = z := ZMod.natCast_zmod_val z
    rw [← hz, ZMod.natCast_eq_zero_iff, dvd_iff_forall_prime_dvd_of_squarefree hn0 hsq]
    intro p hp hpn
    rw [← ZMod.natCast_eq_zero_iff]
    have hcast : ((z.val : ℕ) : ZMod p) = ZMod.castHom hpn (ZMod p) ((z.val : ℕ) : ZMod n) := by
      rw [map_natCast]
    rw [hcast, hz]
    dsimp only [z]
    rw [map_sub, h p hp hpn, sub_self]

private lemma zmod_castHom_natCast_pow {n p : ℕ} (hpn : p ∣ n) (b e : ℕ) :
    ZMod.castHom hpn (ZMod p) ((b : ZMod n) ^ e) = (b : ZMod p) ^ e := by
  rw [map_pow, map_natCast]

private lemma neg_one_ne_one_zmod_of_odd_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (-1 : ZMod p) ≠ 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by
    have h1 : (1 : ZMod p) + 1 = 0 := by
      calc (1 : ZMod p) + 1 = 1 + (-1) := by rw [h]
        _ = 0 := add_neg_cancel 1
    simpa [one_add_one_eq_two] using h1
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hle : p ≤ 2 := le_of_dvd (by decide) hdvd
  have hp2 : p = 2 := le_antisymm hle hp.two_le
  subst hp2
  exact absurd hodd (by decide)

private lemma pow_odd_eq_one_iff_orderOf_factorization_two_eq_zero {p d s : ℕ}
    (hd : Odd d) {x : ZMod p} (hx : x ^ (d * 2 ^ s) = 1) :
    x ^ d = 1 ↔ (orderOf x).factorization 2 = 0 := by
  have hd_ne : d ≠ 0 := hd.pos.ne'
  have hd_ndvd : ¬ 2 ∣ d := hd.not_two_dvd_nat
  have hord_dvd : orderOf x ∣ d * 2 ^ s := orderOf_dvd_of_pow_eq_one hx
  have hord_ne : orderOf x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero hd_ne (by positivity)) hord_dvd
  constructor
  · intro hxd
    have hdvd_d : orderOf x ∣ d := orderOf_dvd_of_pow_eq_one hxd
    exact factorization_eq_zero_of_not_dvd (fun h2 ↦ hd_ndvd (h2.trans hdvd_d))
  · intro hfac
    have hndvd2 : ¬ 2 ∣ orderOf x := by
      intro h2
      have hle := (prime_two.dvd_iff_one_le_factorization hord_ne).mp h2
      omega
    have hcompl_eq : ordCompl[2] (orderOf x) = orderOf x :=
      (ordCompl_eq_self_iff_zero_or_not_dvd (orderOf x) prime_two).mpr (Or.inr hndvd2)
    have hcompl_dvd : ordCompl[2] (orderOf x) ∣ ordCompl[2] (2 ^ s * d) :=
      ordCompl_dvd_ordCompl_of_dvd (mul_comm d (2 ^ s) ▸ hord_dvd) 2
    rw [hcompl_eq, ordCompl_pow_mul_of_not_dvd s prime_two hd_ndvd] at hcompl_dvd
    exact orderOf_dvd_iff_pow_eq_one.mp hcompl_dvd

private lemma pow_odd_mul_two_pow_eq_neg_one_iff_orderOf_factorization_two_eq_succ {p d s r : ℕ}
    (hp : p.Prime) (hp_odd : Odd p) (hd : Odd d) {x : ZMod p} (hx : x ^ (d * 2 ^ s) = 1) :
    x ^ (d * 2 ^ r) = -1 ↔ (orderOf x).factorization 2 = r + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hd_ne : d ≠ 0 := hd.pos.ne'
  have hd_ndvd : ¬ 2 ∣ d := hd.not_two_dvd_nat
  have hord_dvd : orderOf x ∣ d * 2 ^ s := orderOf_dvd_of_pow_eq_one hx
  have hord_ne : orderOf x ≠ 0 :=
    ne_zero_of_dvd_ne_zero (mul_ne_zero hd_ne (by positivity)) hord_dvd
  let c := ordCompl[2] (orderOf x)
  have hc_dvd : c ∣ d := by
    have h := ordCompl_dvd_ordCompl_of_dvd (mul_comm d (2 ^ s) ▸ hord_dvd) 2
    rwa [ordCompl_pow_mul_of_not_dvd s prime_two hd_ndvd] at h
  have hc_eq : 2 ^ (orderOf x).factorization 2 * c = orderOf x :=
    ordProj_mul_ordCompl_eq_self (orderOf x) 2
  have hfac_pow : ∀ m : ℕ, (d * 2 ^ m).factorization 2 = m := fun m ↦ by
    rw [factorization_mul hd_ne (by positivity), Finsupp.add_apply,
      factorization_eq_zero_of_not_dvd hd_ndvd, zero_add, factorization_pow, Finsupp.smul_apply,
      prime_two.factorization_self, smul_eq_mul, mul_one]
  constructor
  · intro hneg
    have hsq1 : x ^ (d * 2 ^ (r + 1)) = 1 := by
      rw [pow_succ, ← mul_assoc, pow_mul, hneg, neg_one_sq]
    have hdvd_succ : orderOf x ∣ d * 2 ^ (r + 1) := orderOf_dvd_of_pow_eq_one hsq1
    have hle : (orderOf x).factorization 2 ≤ r + 1 := by
      have h := (factorization_le_iff_dvd hord_ne (mul_ne_zero hd_ne (by positivity))).mpr
        hdvd_succ 2
      rwa [hfac_pow (r + 1)] at h
    have hnot_le_r : ¬ (orderOf x).factorization 2 ≤ r := by
      intro hler
      have hdvd_r : orderOf x ∣ d * 2 ^ r := by
        rw [← hc_eq, mul_comm d]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 hler) hc_dvd
      have hx1 : x ^ (d * 2 ^ r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_r
      rw [hneg] at hx1
      exact neg_one_ne_one_zmod_of_odd_prime hp hp_odd hx1
    omega
  · intro hfac
    have hdvd_succ : orderOf x ∣ d * 2 ^ (r + 1) := by
      rw [← hc_eq, hfac, mul_comm d]
      exact mul_dvd_mul_left (2 ^ (r + 1)) hc_dvd
    have hsq1 : (x ^ (d * 2 ^ r)) ^ 2 = 1 := by
      rw [← pow_mul, mul_assoc, ← pow_succ]
      exact orderOf_dvd_iff_pow_eq_one.mp hdvd_succ
    rcases sq_eq_one_iff.mp hsq1 with hx1 | hxneg
    · exfalso
      have hdvd_r : orderOf x ∣ d * 2 ^ r := orderOf_dvd_of_pow_eq_one hx1
      have hle := (factorization_le_iff_dvd hord_ne (mul_ne_zero hd_ne (by positivity))).mpr
        hdvd_r 2
      rw [hfac, hfac_pow r] at hle
      omega
    · exact hxneg

/-- **Rabin--Monier--Arnault squarefree characterization** (`ZMod` form): for an odd squarefree
integer `n > 1` and any base `b : ℕ`, `n` is a strong probable prime to base `b` if and only if
`(b : ZMod n) ^ (n - 1) = 1` and the `2`-adic valuation `(orderOf (b : ZMod p)).factorization 2` is
constant across all prime divisors `p ∣ n`. -/
theorem isStrongProbablePrime_iff_zmod_of_odd_squarefree {n b : ℕ} (hn1 : 1 < n) (hodd : Odd n)
    (hsq : Squarefree n) :
    IsStrongProbablePrime n b ↔
      (b : ZMod n) ^ (n - 1) = 1 ∧
        ∃ k : ℕ, ∀ p : ℕ, p.Prime → p ∣ n → (orderOf (b : ZMod p)).factorization 2 = k := by
  have hn0 : n ≠ 0 := by omega
  have hm0 : n - 1 ≠ 0 := by omega
  let d := ordCompl[2] (n - 1)
  let s := (n - 1).factorization 2
  have hd_odd : Odd d := by
    have h := odd_twoAdicSplit_snd hm0
    rwa [twoAdicSplit_snd_eq_ordCompl hm0] at h
  have hd_ndvd : ¬ 2 ∣ d := hd_odd.not_two_dvd_nat
  have hsplit : d * 2 ^ s = n - 1 := by
    dsimp only [d, s]
    rw [mul_comm, ordProj_mul_ordCompl_eq_self]
  constructor
  · intro hspp
    have hpow1 : (b : ZMod n) ^ (n - 1) = 1 := hspp.zmod_pow_sub_one_eq_one
    refine ⟨hpow1, ?_⟩
    have hp_pow : ∀ {p : ℕ}, p.Prime → p ∣ n → (b : ZMod p) ^ (d * 2 ^ s) = 1 := by
      intro p _ hpn
      rw [hsplit]
      have hcast := congrArg (ZMod.castHom hpn (ZMod p)) hpow1
      rwa [zmod_castHom_natCast_pow, map_one] at hcast
    rcases hspp.2 with hd1 | ⟨r, _, hdr⟩
    · refine ⟨0, fun p hp hpn ↦ ?_⟩
      have hcast : (b : ZMod p) ^ d = 1 := by
        have h := congrArg (ZMod.castHom hpn (ZMod p)) hd1
        rwa [zmod_castHom_natCast_pow, map_one] at h
      exact (pow_odd_eq_one_iff_orderOf_factorization_two_eq_zero hd_odd
        (hp_pow hp hpn)).mp hcast
    · refine ⟨r + 1, fun p hp hpn ↦ ?_⟩
      have hcast : (b : ZMod p) ^ (d * 2 ^ r) = -1 := by
        have h := congrArg (ZMod.castHom hpn (ZMod p)) hdr
        rwa [zmod_castHom_natCast_pow, map_neg, map_one] at h
      exact (pow_odd_mul_two_pow_eq_neg_one_iff_orderOf_factorization_two_eq_succ hp
        (hodd.of_dvd_nat hpn) hd_odd (hp_pow hp hpn)).mp hcast
  · rintro ⟨hpow1, k, hk⟩
    have hp_pow : ∀ {p : ℕ}, p.Prime → p ∣ n → (b : ZMod p) ^ (d * 2 ^ s) = 1 := by
      intro p _ hpn
      rw [hsplit]
      have hcast := congrArg (ZMod.castHom hpn (ZMod p)) hpow1
      rwa [zmod_castHom_natCast_pow, map_one] at hcast
    refine ⟨hn1, ?_⟩
    rcases k with _ | r
    · left
      rw [zmod_eq_iff_forall_prime_castHom hn0 hsq]
      intro p hp hpn
      rw [zmod_castHom_natCast_pow, map_one]
      exact (pow_odd_eq_one_iff_orderOf_factorization_two_eq_zero hd_odd
        (hp_pow hp hpn)).mpr (hk p hp hpn)
    · right
      let p₀ := n.minFac
      have hp₀ : p₀.Prime := minFac_prime hn1.ne'
      have hp₀n : p₀ ∣ n := minFac_dvd n
      have hord_dvd : orderOf (b : ZMod p₀) ∣ d * 2 ^ s :=
        orderOf_dvd_of_pow_eq_one (hp_pow hp₀ hp₀n)
      have hds_ne : d * 2 ^ s ≠ 0 := mul_ne_zero hd_odd.pos.ne' (by positivity)
      have hord_ne : orderOf (b : ZMod p₀) ≠ 0 := ne_zero_of_dvd_ne_zero hds_ne hord_dvd
      have hrs : r < s := by
        have hle := (factorization_le_iff_dvd hord_ne hds_ne).mpr hord_dvd 2
        rw [hk p₀ hp₀ hp₀n, factorization_mul hd_odd.pos.ne' (by positivity), Finsupp.add_apply,
          factorization_eq_zero_of_not_dvd hd_ndvd, zero_add, factorization_pow, Finsupp.smul_apply,
          prime_two.factorization_self, smul_eq_mul, mul_one] at hle
        omega
      refine ⟨r, hrs, ?_⟩
      rw [zmod_eq_iff_forall_prime_castHom hn0 hsq]
      intro p hp hpn
      rw [zmod_castHom_natCast_pow, map_neg, map_one]
      exact (pow_odd_mul_two_pow_eq_neg_one_iff_orderOf_factorization_two_eq_succ hp
        (hodd.of_dvd_nat hpn) hd_odd (hp_pow hp hpn)).mpr (hk p hp hpn)

/-- **Rabin--Monier--Arnault squarefree characterization**: for an odd squarefree integer `n > 1`
and any nonzero base `b`, `n` is a strong probable prime to base `b` if and only if `n` is a Fermat
probable prime to base `b` and `(orderOf (b : ZMod p)).factorization 2` takes a single common value
across all prime divisors `p ∣ n`. (The hypothesis `b ≠ 0` guards `Nat.ProbablePrime n 0`, which
holds in `ℕ` by truncated subtraction; see `Nat.isStrongProbablePrime_iff_zmod_of_odd_squarefree`
for the unconditional `ZMod` formulation.) -/
theorem isStrongProbablePrime_iff_of_odd_squarefree {n b : ℕ} (hn1 : 1 < n) (hodd : Odd n)
    (hsq : Squarefree n) (hb : b ≠ 0) :
    IsStrongProbablePrime n b ↔
      ProbablePrime n b ∧
        ∃ k : ℕ, ∀ p : ℕ, p.Prime → p ∣ n → (orderOf (b : ZMod p)).factorization 2 = k := by
  rw [isStrongProbablePrime_iff_zmod_of_odd_squarefree hn1 hodd hsq,
    probablePrime_iff_zmod_one n hb]

/-- Characterization of strong probable primality for a Carmichael number `n` to a coprime base `b`:
`IsStrongProbablePrime n b` holds if and only if `(orderOf (b : ZMod p)).factorization 2` is
constant across all prime divisors `p ∣ n`. -/
theorem IsCarmichael.isStrongProbablePrime_iff {n b : ℕ} (hn : n.IsCarmichael)
    (hb : b.Coprime n) :
    IsStrongProbablePrime n b ↔
      ∃ k : ℕ, ∀ p : ℕ, p.Prime → p ∣ n → (orderOf (b : ZMod p)).factorization 2 = k := by
  have hn1 : 1 < n := by have := hn.two_lt; omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [coprime_zero_left] at hb
    have := hn.two_lt
    omega
  rw [isStrongProbablePrime_iff_of_odd_squarefree hn1 hn.odd hn.squarefree hb0]
  exact and_iff_right (hn.probablePrime_of_coprime hb)

private lemma factorization_two_eq_of_dvd_mul_two_of_not_dvd {m M : ℕ}
    (hdvd : m ∣ M * 2) (hndvd : ¬ m ∣ M) :
    m.factorization 2 = (M * 2).factorization 2 := by
  have hM : M ≠ 0 := by
    rintro rfl
    exact hndvd (dvd_zero m)
  have hm : m ≠ 0 := ne_zero_of_dvd_ne_zero (mul_ne_zero hM two_ne_zero) hdvd
  have hle : m.factorization 2 ≤ (M * 2).factorization 2 :=
    (factorization_le_iff_dvd hm (mul_ne_zero hM two_ne_zero)).mpr hdvd 2
  have hfac_mul : (M * 2).factorization 2 = M.factorization 2 + 1 := by
    rw [factorization_mul hM two_ne_zero, Finsupp.add_apply, prime_two.factorization_self]
  by_contra hne
  have hle_M : m.factorization 2 ≤ M.factorization 2 := by omega
  have hfac_le : m.factorization ≤ M.factorization := by
    intro q
    by_cases hq : q = 2
    · subst hq
      exact hle_M
    · have hq_le := (factorization_le_iff_dvd hm (mul_ne_zero hM two_ne_zero)).mpr hdvd q
      rw [factorization_mul hM two_ne_zero, Finsupp.add_apply, prime_two.factorization,
        Finsupp.single_eq_of_ne hq, add_zero] at hq_le
      exact hq_le
  exact hndvd ((factorization_le_iff_dvd hm hM).mp hfac_le)

/-- **Arnault's criterion** for Carmichael strong pseudoprimes: if `n` is a Carmichael number such
that every prime divisor `p ∣ n` has `(p - 1).factorization 2 = k` and Jacobi symbol
`jacobiSym (b : ℤ) p = -1`, then `n` is a strong pseudoprime to base `b`. -/
theorem IsCarmichael.isStrongPseudoprime_of_forall_prime_jacobiSym_eq_neg_one {n b k : ℕ}
    (hn : n.IsCarmichael)
    (hval : ∀ p : ℕ, p.Prime → p ∣ n → (p - 1).factorization 2 = k)
    (hjac : ∀ p : ℕ, p.Prime → p ∣ n → jacobiSym (b : ℤ) p = -1) :
    IsStrongPseudoprime n b := by
  have hb_cop : b.Coprime n := by
    refine coprime_of_dvd fun p hp hpb hpn ↦ ?_
    have : Fact p.Prime := ⟨hp⟩
    have hleg : legendreSym p (b : ℤ) = -1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      exact hjac p hp hpn
    have hb0 : ((b : ℤ) : ZMod p) = 0 := by
      simpa using (ZMod.natCast_eq_zero_iff b p).mpr hpb
    have hleg0 : legendreSym p (b : ℤ) = 0 := (legendreSym.eq_zero_iff p (b : ℤ)).mpr hb0
    omega
  refine ⟨hn.odd, hn.not_prime, (hn.isStrongProbablePrime_iff hb_cop).mpr ⟨k, fun p hp hpn ↦ ?_⟩⟩
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hn.odd.of_dvd_nat hpn
  have hleg : legendreSym p (b : ℤ) = -1 := by
    rw [jacobiSym.legendreSym.to_jacobiSym]
    exact hjac p hp hpn
  have heuler : (b : ZMod p) ^ (p / 2) = -1 := by
    have h := legendreSym.eq_pow p (b : ℤ)
    rw [hleg] at h
    simpa using h.symm
  have hb_ne : (b : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact hp.coprime_iff_not_dvd.mp (hb_cop.coprime_dvd_right hpn).symm
  have hp_sub : (p / 2) * 2 = p - 1 := by
    rw [mul_comm]
    exact two_mul_odd_div_two (odd_iff.mp hp_odd)
  have hdvd : orderOf (b : ZMod p) ∣ (p / 2) * 2 := by
    rw [hp_sub]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hb_ne)
  have hndvd : ¬ orderOf (b : ZMod p) ∣ p / 2 := by
    intro hd
    have h1 : (b : ZMod p) ^ (p / 2) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
    rw [heuler] at h1
    exact neg_one_ne_one_zmod_of_odd_prime hp hp_odd h1
  rw [factorization_two_eq_of_dvd_mul_two_of_not_dvd hdvd hndvd, hp_sub, hval p hp hpn]

/-! ### 5. Classic Positive and Negative Benchmarks -/

/-- Although `561` is a Carmichael number (`Nat.isCarmichael_561`), the Miller--Rabin test to base
`2` detects its compositeness: `¬ IsStrongProbablePrime 561 2`. -/
theorem not_isStrongProbablePrime_561_two : ¬ IsStrongProbablePrime 561 2 := by
  decide

/-- The smallest odd composite strong probable prime to base `2` is `2047 = 23 * 89`:
`IsStrongPseudoprime 2047 2`. -/
theorem isStrongPseudoprime_2047_two : IsStrongPseudoprime 2047 2 := by
  refine ⟨by decide, ?_, by decide⟩
  rw [show (2047 : ℕ) = 23 * 89 by norm_num]
  exact not_prime_mul (by norm_num) (by norm_num)

/-- Base `3` witnesses the compositeness of `2047 = 23 * 89`: `¬ IsStrongProbablePrime 2047 3`. -/
theorem not_isStrongProbablePrime_2047_three : ¬ IsStrongProbablePrime 2047 3 := by
  decide

/-- `8911 = 7 * 19 * 67` is a Carmichael number whose prime factors are all congruent to
`3` modulo `4`. -/
theorem isCarmichael_8911 : IsCarmichael 8911 := by
  have hlist : (8911 : ℕ).primeFactorsList = [7, 19, 67] := by simp
  rw [isCarmichael_iff_korselt_primeFactorsList, hlist]
  norm_num

private lemma jacobiSym_eq_neg_one_of_prime_pow {p b : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hpow : (b : ZMod p) ^ (p / 2) = -1) : jacobiSym (b : ℤ) p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.one_lt.ne'
  rcases jacobiSym.trichotomy (b : ℤ) p with h0 | h1 | hneg
  · exfalso
    have hleg : legendreSym p (b : ℤ) = 0 := by
      rw [jacobiSym.legendreSym.to_jacobiSym, h0]
    have h := legendreSym.eq_pow p (b : ℤ)
    rw [hleg, Int.cast_zero, Int.cast_natCast, hpow] at h
    exact neg_ne_zero.mpr one_ne_zero h.symm
  · exfalso
    have hleg : legendreSym p (b : ℤ) = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym, h1]
    have h := legendreSym.eq_pow p (b : ℤ)
    rw [hleg, Int.cast_one, Int.cast_natCast, hpow] at h
    exact neg_one_ne_one_zmod_of_odd_prime hp hp_odd h.symm
  · exact hneg

/-- Non-vacuity witness for Arnault's criterion
`Nat.IsCarmichael.isStrongPseudoprime_of_forall_prime_jacobiSym_eq_neg_one`: `8911 = 7 * 19 * 67`
is a Carmichael strong pseudoprime to base `3` with common `2`-adic valuation `k = 1`. -/
theorem isStrongPseudoprime_8911_three : IsStrongPseudoprime 8911 3 := by
  have hmem : ∀ p : ℕ, p.Prime → p ∣ 8911 → p = 7 ∨ p = 19 ∨ p = 67 := by
    intro p hp hpn
    have hlist : p ∈ (8911 : ℕ).primeFactorsList :=
      (mem_primeFactorsList (by norm_num)).mpr ⟨hp, hpn⟩
    have heq : (8911 : ℕ).primeFactorsList = [7, 19, 67] := by simp
    simpa [heq] using hlist
  refine isCarmichael_8911.isStrongPseudoprime_of_forall_prime_jacobiSym_eq_neg_one (k := 1)
    (fun p hp hpn ↦ ?_) (fun p hp hpn ↦ ?_)
  · rcases hmem p hp hpn with rfl | rfl | rfl <;>
      · rw [← twoAdicSplit_fst_eq_factorization (by norm_num)]
        decide
  · rcases hmem p hp hpn with rfl | rfl | rfl <;>
      exact jacobiSym_eq_neg_one_of_prime_pow hp (by decide) (by decide)

/-- Sharpness of `hb : b ≠ 0` in `Nat.isStrongProbablePrime_iff_of_odd_squarefree`: at `n = 3` and
`b = 0`, `Nat.ProbablePrime 3 0` holds via truncated subtraction (`0 ^ 2 - 1 = 0`) and `3` has a
single prime divisor, yet `¬ IsStrongProbablePrime 3 0`. -/
theorem probablePrime_three_zero_and_not_isStrongProbablePrime :
    1 < 3 ∧ Odd 3 ∧ Squarefree 3 ∧ ProbablePrime 3 0 ∧
      (∃ k : ℕ, ∀ p : ℕ, p.Prime → p ∣ 3 → (orderOf (0 : ZMod p)).factorization 2 = k) ∧
      ¬ IsStrongProbablePrime 3 0 := by
  refine ⟨by decide, by decide, prime_three.squarefree, by decide,
    ⟨(orderOf (0 : ZMod 3)).factorization 2, fun p hp hp3 ↦ ?_⟩,
    not_isStrongProbablePrime_base_zero 3⟩
  have hle : p ≤ 3 := le_of_dvd (by decide) hp3
  have hp_eq : p = 3 := by
    have := hp.two_le
    rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl
    · exact absurd hp3 (by decide)
    · rfl
  subst hp_eq
  rfl

/-- Kernel-reduction benchmark on a `352`-bit odd composite `(2 ^ 176 + 1) * (2 ^ 176 + 3)`:
`Nat.decideStrongProbablePrime` rejects base `2` directly in Lean's kernel. -/
theorem not_isStrongProbablePrime_two_pow_176_prod_two :
    ¬ IsStrongProbablePrime ((2 ^ 176 + 1) * (2 ^ 176 + 3)) 2 := by
  decide +kernel

end RabinMonierArnault

end Nat
