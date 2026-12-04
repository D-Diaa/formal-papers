/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Pseudoprime.MillerRabin
public import PaperLib.NumberTheory.Pseudoprime.StrongLucas

import Mathlib.Tactic.NormNum.LegendreSymbol

/-!
# Selfridge Parameter Selection and the Baillie--PSW Primality Test

This module formalizes Selfridge's alternating discriminant parameter selection on odd non-square
natural numbers, the Baillie--Pomerance--Selfridge--Wagstaff (Baillie--PSW) probable prime test and
pseudoprime predicate, prime soundness, component-independence and Wieferich-square sharpness
witnesses, and the open conjecture `Nat.BailliePSWConjecture`.

1. **Selfridge parameter selection**: defines `Nat.selfridgeDiscSeq k = (-1) ^ k * (2 * k + 5)` and
   `Nat.lucasQOfDisc D = (1 - D) / 4`, proves `selfridgeDiscSeq k ≡ 1 [ZMOD 4]` and discriminant
   recovery `1 ^ 2 - 4 * lucasQOfDisc D = D`, establishes the sharp existence characterization
   `Nat.exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff` on odd moduli (`∃ k, J(D_k | n) = -1 ↔
   ¬ IsSquare n`), and defines the least index `Nat.selfridgeIndex`, discriminant
   `Nat.selfridgeDisc`, and companion parameter `Nat.selfridgeQ`.
2. **Baillie--PSW probable primes and pseudoprimes**: defines `Nat.IsBailliePSWProbablePrime` and
   `Nat.IsBailliePSWPseudoprime`, proves boundary evaluations (`0`, `1`, `2`) and non-squareness,
   and proves unconditional prime soundness `Nat.Prime.isBailliePSWProbablePrime`.
3. **Component-independence and Wieferich-square witnesses**: proves that `2047 = 23 * 89` is a
   base-`2` strong pseudoprime rejected by the Selfridge strong Lucas component, `5459 = 53 * 103`
   is a Selfridge strong Lucas pseudoprime rejected by the base-`2` Miller--Rabin component, and
   the Wieferich prime square `1194649 = 1093 ^ 2` is a base-`2` strong pseudoprime for which every
   Selfridge discriminant has Jacobi symbol `≠ -1`.
4. **The Baillie--PSW Conjecture**: defines the canonical open conjecture `Nat.BailliePSWConjecture`
   asserting that no Baillie--PSW pseudoprime exists, proves its equivalence with the exact
   primality characterization `∀ n, IsBailliePSWProbablePrime n ↔ n.Prime`, and derives conditional
   primality transfer `Nat.IsBailliePSWProbablePrime.prime_of_bailliePSWConjecture`.

## Main definitions

- `Nat.selfridgeDiscSeq`: Selfridge's alternating discriminant sequence $D_k = (-1)^k (2k + 5)$.
- `Nat.lucasQOfDisc`: companion Lucas parameter $Q(D) = (1 - D) / 4$.
- `Nat.selfridgeIndex`, `Nat.selfridgeDisc`, `Nat.selfridgeQ`: least Selfridge index $k_0(n)$
  attaining $(D_k / n) = -1$ and associated parameters $D_{k_0(n)}$ and $Q(D_{k_0(n)})$.
- `Nat.IsBailliePSWProbablePrime`, `Nat.IsBailliePSWPseudoprime`: Baillie--PSW probable prime
  and pseudoprime predicates.
- `Nat.BailliePSWConjecture`: the open conjecture that no composite natural number passes the
  Baillie--PSW probable prime test.

## Main results

- `Nat.selfridgeDiscSeq_modEq_four`, `Nat.disc_one_lucasQOfDisc`,
  `Nat.disc_one_lucasQOfDisc_selfridgeDiscSeq`: congruence $D_k \equiv 1 \pmod 4$ and discriminant
  recovery $1^2 - 4 Q(D_k) = D_k$.
- `Nat.exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff`, `Nat.jacobiSym_selfridgeDisc`,
  `Nat.selfridgeIndex_min`, `Nat.selfridgeDisc_eq_of_first`: sharp existence characterization on
  odd non-squares and minimality of `Nat.selfridgeIndex`.
- `Nat.Prime.isBailliePSWProbablePrime`: unconditional soundness of the Baillie--PSW test on primes.
- `Nat.isStrongPseudoprime_2047_and_not_isBailliePSWProbablePrime`,
  `Nat.isStrongLucasPseudoprime_5459_and_not_isBailliePSWProbablePrime`,
  `Nat.isStrongPseudoprime_1194649_and_isSquare`: component-independence and odd-square sharpness
  witnesses.
- `Nat.bailliePSWConjecture_iff_isBailliePSWProbablePrime_iff_prime`,
  `Nat.IsBailliePSWProbablePrime.prime_of_bailliePSWConjecture`: conditional primality equivalence.

## References

- R. Baillie and S. S. Wagstaff, Jr., *Lucas pseudoprimes* (1980), Math. Comp. 35(152),
  1391--1417.
- C. Pomerance, J. L. Selfridge, and S. S. Wagstaff, Jr., *The pseudoprimes to $25 \cdot 10^9$*
  (1980), Math. Comp. 35(151), 1003--1026.
- C. Pomerance, *Are there counter-examples to the Baillie--PSW primality test?* (1984),
  Dopo le Parole aangeboden aan Dr. A. K. Lenstra.
- H. Cohen, *A Course in Computational Algebraic Number Theory* (1993), Graduate Texts in
  Mathematics 138, Springer-Verlag, Berlin, Section 8.2.
- R. Crandall and C. Pomerance, *Prime Numbers: A Computational Perspective* (2005), 2nd ed.,
  Springer, New York, Section 3.5.

## Tags

baillie-psw, selfridge selection, pseudoprime, strong lucas, miller-rabin, primality test
-/

public section

namespace Nat

/-! ### 1. Selfridge Parameter Selection -/

section SelfridgeSelection

/-- Selfridge's alternating odd discriminant sequence $D_k = (-1)^k (2k + 5)$
($5, -7, 9, -11, 13, -15, \dots$). -/
@[expose] def selfridgeDiscSeq (k : ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (2 * (k : ℤ) + 5)

/-- Definitional equation for `Nat.selfridgeDiscSeq`. -/
theorem selfridgeDiscSeq_def (k : ℕ) :
    selfridgeDiscSeq k = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 5) :=
  rfl

/-- Evaluation `selfridgeDiscSeq 0 = 5`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_zero : selfridgeDiscSeq 0 = 5 :=
  rfl

/-- Evaluation `selfridgeDiscSeq 1 = -7`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_one : selfridgeDiscSeq 1 = -7 :=
  rfl

/-- Evaluation `selfridgeDiscSeq 2 = 9`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_two : selfridgeDiscSeq 2 = 9 :=
  rfl

/-- Evaluation `selfridgeDiscSeq 3 = -11`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_three : selfridgeDiscSeq 3 = -11 :=
  rfl

/-- Evaluation `selfridgeDiscSeq 4 = 13`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_four : selfridgeDiscSeq 4 = 13 :=
  rfl

/-- Evaluation `selfridgeDiscSeq 5 = -15`. -/
@[simp, grind =]
theorem selfridgeDiscSeq_five : selfridgeDiscSeq 5 = -15 :=
  rfl

/-- Even-index formula `selfridgeDiscSeq (2 * m) = 4 * m + 5`. -/
theorem selfridgeDiscSeq_two_mul (m : ℕ) :
    selfridgeDiscSeq (2 * m) = 4 * (m : ℤ) + 5 := by
  rw [selfridgeDiscSeq_def, pow_mul, neg_one_sq, one_pow, one_mul]
  push_cast
  ring

/-- Odd-index formula `selfridgeDiscSeq (2 * m + 1) = -(4 * m + 7)`. -/
theorem selfridgeDiscSeq_two_mul_add_one (m : ℕ) :
    selfridgeDiscSeq (2 * m + 1) = -(4 * (m : ℤ) + 7) := by
  rw [selfridgeDiscSeq_def, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
  push_cast
  ring

/-- Every Selfridge discriminant satisfies $D_k \equiv 1 \pmod 4$. -/
theorem selfridgeDiscSeq_modEq_four (k : ℕ) : selfridgeDiscSeq k ≡ 1 [ZMOD 4] := by
  let m := k / 2
  rcases mod_two_eq_zero_or_one k with hk | hk
  · have hkeq : k = 2 * m := by omega
    rw [hkeq, selfridgeDiscSeq_two_mul, Int.modEq_iff_dvd]
    refine ⟨-(m : ℤ) - 1, ?_⟩
    ring
  · have hkeq : k = 2 * m + 1 := by omega
    rw [hkeq, selfridgeDiscSeq_two_mul_add_one, Int.modEq_iff_dvd]
    refine ⟨(m : ℤ) + 2, ?_⟩
    ring

/-- Companion Lucas parameter $Q(D) = (1 - D) / 4$ associated with a discriminant $D$ paired with
$P = 1$. -/
@[expose] def lucasQOfDisc (D : ℤ) : ℤ :=
  (1 - D) / 4

/-- Definitional equation for `Nat.lucasQOfDisc`. -/
theorem lucasQOfDisc_def (D : ℤ) : lucasQOfDisc D = (1 - D) / 4 :=
  rfl

/-- Evaluation `lucasQOfDisc 5 = -1`. -/
@[simp, grind =]
theorem lucasQOfDisc_five : lucasQOfDisc 5 = -1 :=
  rfl

/-- Evaluation `lucasQOfDisc (-7) = 2`. -/
@[simp, grind =]
theorem lucasQOfDisc_neg_seven : lucasQOfDisc (-7) = 2 :=
  rfl

/-- Evaluation `lucasQOfDisc 9 = -2`. -/
@[simp, grind =]
theorem lucasQOfDisc_nine : lucasQOfDisc 9 = -2 :=
  rfl

/-- Evaluation `lucasQOfDisc (-11) = 3`. -/
@[simp, grind =]
theorem lucasQOfDisc_neg_eleven : lucasQOfDisc (-11) = 3 :=
  rfl

/-- Evaluation `lucasQOfDisc 13 = -3`. -/
@[simp, grind =]
theorem lucasQOfDisc_thirteen : lucasQOfDisc 13 = -3 :=
  rfl

/-- Evaluation `lucasQOfDisc (-15) = 4`. -/
@[simp, grind =]
theorem lucasQOfDisc_neg_fifteen : lucasQOfDisc (-15) = 4 :=
  rfl

/-- Whenever $D \equiv 1 \pmod 4$, the pair $(1, Q(D))$ recovers discriminant $1^2 - 4 Q(D) = D$. -/
theorem disc_one_lucasQOfDisc {D : ℤ} (hD : D ≡ 1 [ZMOD 4]) :
    (1 : ℤ) ^ 2 - 4 * lucasQOfDisc D = D := by
  obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hD
  rw [lucasQOfDisc_def, ht]
  omega

/-- For every $k \in \mathbb{N}$, the pair $(1, Q(D_k))$ has discriminant $D_k$. -/
theorem disc_one_lucasQOfDisc_selfridgeDiscSeq (k : ℕ) :
    (1 : ℤ) ^ 2 - 4 * lucasQOfDisc (selfridgeDiscSeq k) = selfridgeDiscSeq k :=
  disc_one_lucasQOfDisc (selfridgeDiscSeq_modEq_four k)

/-- `simp`-normal form of `Nat.disc_one_lucasQOfDisc_selfridgeDiscSeq` after `one_pow`. -/
@[simp, grind =]
theorem one_sub_four_mul_lucasQOfDisc_selfridgeDiscSeq (k : ℕ) :
    1 - 4 * lucasQOfDisc (selfridgeDiscSeq k) = selfridgeDiscSeq k := by
  simpa using disc_one_lucasQOfDisc_selfridgeDiscSeq k

private lemma jacobiSym_natCast_congr {a b m : ℕ} (h : a ≡ b [MOD m]) :
    jacobiSym (a : ℤ) m = jacobiSym (b : ℤ) m := by
  apply jacobiSym.mod_left'
  rw [← Int.natCast_emod, ← Int.natCast_emod, h]

/-- **Sharp Selfridge parameter existence theorem**: for an odd natural number $n$, there exists an
index $k \in \mathbb{N}$ with Jacobi symbol $(D_k / n) = -1$ if and only if $n$ is not a perfect
square. -/
theorem exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff {n : ℕ} (hodd : Odd n) :
    (∃ k : ℕ, jacobiSym (selfridgeDiscSeq k) n = -1) ↔ ¬ IsSquare n := by
  constructor
  · rintro ⟨k, hk⟩ ⟨m, rfl⟩
    rw [← sq, jacobiSym.pow_right] at hk
    have hnn : 0 ≤ (jacobiSym (selfridgeDiscSeq k) m) ^ 2 := sq_nonneg _
    omega
  · intro hnsq
    -- Step 1: pick an odd prime `p` dividing `n` to an odd power and a non-square `u₀` mod `p`.
    have hn0 : n ≠ 0 := hodd.pos.ne'
    have hex_odd : ∃ p : ℕ, p.Prime ∧ Odd (n.factorization p) := by
      by_contra! hall
      exact hnsq (isSquare_iff_even_factorization.mpr fun p hp ↦ hall p hp)
    obtain ⟨p, hp, hp_exp_odd⟩ := hex_odd
    have he_pos : 0 < n.factorization p := hp_exp_odd.pos
    have hpn : p ∣ n := by
      by_contra hdiv
      exact he_pos.ne' (factorization_eq_zero_of_not_dvd hdiv)
    have hp_odd : Odd p := hodd.of_dvd_nat hpn
    have hp_ne2 : p ≠ 2 := by
      rintro rfl
      exact absurd hp_odd (by decide)
    have : Fact p.Prime := ⟨hp⟩
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp_ne2
    obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) hchar
    let u₀ : ℕ := u.val
    have hu₀_jac : jacobiSym (u₀ : ℤ) p = -1 := by
      rw [ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
      simpa [u₀, ZMod.natCast_zmod_val] using hu
    -- Step 2: use CRT on `p ^ e` and `ordCompl[p] n` to find `r` with `(r / n) = -1`.
    let e := n.factorization p
    let b := ordCompl[p] n
    have hcop_pb : (p ^ e).Coprime b :=
      (hp.coprime_iff_not_dvd.mpr (not_dvd_ordCompl hp hn0)).pow_left e
    let r_crt := chineseRemainder hcop_pb u₀ 1
    let r : ℕ := r_crt.val
    have hr_pe : r ≡ u₀ [MOD p ^ e] := r_crt.prop.1
    have hr_b : r ≡ 1 [MOD b] := r_crt.prop.2
    have hr_p : r ≡ u₀ [MOD p] := hr_pe.of_dvd (dvd_pow_self p he_pos.ne')
    have hjac_r : jacobiSym (r : ℤ) n = -1 := by
      have hsplit : p ^ e * b = n := ordProj_mul_ordCompl_eq_self n p
      have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e hp.ne_zero
      have hb_ne : b ≠ 0 := (ordCompl_pos p hn0).ne'
      rw [← hsplit, jacobiSym.mul_right' (r : ℤ) hpe_ne hb_ne, jacobiSym.pow_right,
        jacobiSym_natCast_congr hr_p, hu₀_jac, jacobiSym_natCast_congr hr_b, Nat.cast_one,
        jacobiSym.one_left, mul_one]
      rcases hp_exp_odd with ⟨t, ht⟩
      change (-1 : ℤ) ^ n.factorization p = -1
      rw [ht, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
    -- Step 3: lift `r` to `d ≥ 5` with `d ≡ 1 [MOD 4]` and `d ≡ r [MOD n]` so `d = D_{2m}`.
    have hcop4 : (4 : ℕ).Coprime n := by
      have hcop2 : (2 : ℕ).Coprime n := prime_two.coprime_iff_not_dvd.mpr hodd.not_two_dvd_nat
      simpa using hcop2.pow_left 2
    let c_crt := chineseRemainder hcop4 1 r
    let c : ℕ := c_crt.val
    have hc4 : c % 4 = 1 := by simpa [ModEq] using c_crt.prop.1
    have hcn : c ≡ r [MOD n] := c_crt.prop.2
    let d : ℕ := c + 4 * n
    let m : ℕ := (d - 5) / 4
    have hdm : 4 * m + 5 = d := by omega
    have hdn : d ≡ r [MOD n] := by
      have h0 : d ≡ c [MOD n] := by
        change (c + 4 * n) % n = c % n
        rw [mul_comm 4 n, add_mul_mod_self_left]
      exact h0.trans hcn
    refine ⟨2 * m, ?_⟩
    have hcast : selfridgeDiscSeq (2 * m) = (d : ℤ) := by
      rw [selfridgeDiscSeq_two_mul]
      exact_mod_cast hdm
    rw [hcast, jacobiSym_natCast_congr hdn, hjac_r]

/-- Least Selfridge index $k_0(n) = \min\{k \in \mathbb{N} : (D_k / n) = -1\}$ for an odd
non-square natural number $n$ (defaulting to `0` if $n$ is even or a square). -/
@[expose] noncomputable def selfridgeIndex (n : ℕ) : ℕ :=
  if h : Odd n ∧ ¬ IsSquare n then
    Nat.find ((exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff h.1).mpr h.2)
  else 0

/-- Canonical Selfridge discriminant $D_{k_0(n)}$ associated with $n$. -/
@[expose] noncomputable def selfridgeDisc (n : ℕ) : ℤ :=
  selfridgeDiscSeq (selfridgeIndex n)

/-- Canonical Selfridge companion parameter $Q(D_{k_0(n)}) = (1 - D_{k_0(n)}) / 4$. -/
@[expose] noncomputable def selfridgeQ (n : ℕ) : ℤ :=
  lucasQOfDisc (selfridgeDisc n)

/-- Definitional unfolding of `Nat.selfridgeIndex`. -/
theorem selfridgeIndex_def (n : ℕ) :
    selfridgeIndex n =
      if h : Odd n ∧ ¬ IsSquare n then
        Nat.find ((exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff h.1).mpr h.2)
      else 0 :=
  rfl

/-- Definitional equation for `Nat.selfridgeDisc`. -/
theorem selfridgeDisc_def (n : ℕ) : selfridgeDisc n = selfridgeDiscSeq (selfridgeIndex n) :=
  rfl

/-- Definitional equation for `Nat.selfridgeQ`. -/
theorem selfridgeQ_def (n : ℕ) : selfridgeQ n = lucasQOfDisc (selfridgeDisc n) :=
  rfl

/-- For every $n \in \mathbb{N}$, `selfridgeDisc n ≡ 1 [ZMOD 4]`. -/
theorem selfridgeDisc_modEq_four (n : ℕ) : selfridgeDisc n ≡ 1 [ZMOD 4] :=
  selfridgeDiscSeq_modEq_four (selfridgeIndex n)

/-- For every odd non-square natural number $n$, the canonical Selfridge discriminant satisfies
`jacobiSym (selfridgeDisc n) n = -1`. -/
theorem jacobiSym_selfridgeDisc {n : ℕ} (hodd : Odd n) (hnsq : ¬ IsSquare n) :
    jacobiSym (selfridgeDisc n) n = -1 := by
  rw [selfridgeDisc_def, selfridgeIndex_def]
  split_ifs with h
  · exact Nat.find_spec ((exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff h.1).mpr h.2)
  · exact absurd ⟨hodd, hnsq⟩ h

/-- Minimality of `Nat.selfridgeIndex`: every index $k < k_0(n)$ satisfies
`jacobiSym (selfridgeDiscSeq k) n ≠ -1`. -/
theorem selfridgeIndex_min {n k : ℕ} (hk : k < selfridgeIndex n) :
    jacobiSym (selfridgeDiscSeq k) n ≠ -1 := by
  rw [selfridgeIndex_def] at hk
  split_ifs at hk with h
  · exact Nat.find_min _ hk
  · omega

/-- For every $n \in \mathbb{N}$, the canonical Selfridge parameters $(1, \mathrm{selfridgeQ}(n))$
have discriminant `selfridgeDisc n`. -/
theorem disc_one_selfridgeQ (n : ℕ) :
    (1 : ℤ) ^ 2 - 4 * selfridgeQ n = selfridgeDisc n :=
  disc_one_lucasQOfDisc (selfridgeDisc_modEq_four n)

/-- `simp`-normal form of `Nat.disc_one_selfridgeQ` after `one_pow`. -/
@[simp, grind =]
theorem one_sub_four_mul_selfridgeQ (n : ℕ) :
    1 - 4 * selfridgeQ n = selfridgeDisc n := by
  simpa using disc_one_selfridgeQ n

/-- Characterization of `Nat.selfridgeDisc` from the first index $k$ at which an odd modulus $n$
attains Jacobi symbol `-1`. -/
theorem selfridgeDisc_eq_of_first {n k : ℕ} (hodd : Odd n)
    (hk : jacobiSym (selfridgeDiscSeq k) n = -1)
    (hmin : ∀ j < k, jacobiSym (selfridgeDiscSeq j) n ≠ -1) :
    selfridgeDisc n = selfridgeDiscSeq k := by
  have hnsq : ¬ IsSquare n :=
    (exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff hodd).mp ⟨k, hk⟩
  have hidx : selfridgeIndex n = k := by
    rw [selfridgeIndex_def]
    split_ifs with h
    · exact (Nat.find_eq_iff _).mpr ⟨hk, hmin⟩
    · exact absurd ⟨hodd, hnsq⟩ h
  rw [selfridgeDisc_def, hidx]

/-- Whenever an odd natural number $n$ satisfies `jacobiSym 5 n = -1`, its canonical Selfridge
discriminant is `5`. -/
theorem selfridgeDisc_eq_five_of_jacobiSym {n : ℕ} (hodd : Odd n) (h5 : jacobiSym 5 n = -1) :
    selfridgeDisc n = 5 :=
  selfridgeDisc_eq_of_first hodd (by simpa using h5) (fun _ hj ↦ absurd hj (not_lt_zero _))

/-- Whenever an odd natural number $n$ satisfies `jacobiSym 5 n = -1`, its canonical Selfridge
companion parameter is `-1` (the Fibonacci parameter pair $(1, -1)$). -/
theorem selfridgeQ_eq_neg_one_of_jacobiSym {n : ℕ} (hodd : Odd n) (h5 : jacobiSym 5 n = -1) :
    selfridgeQ n = -1 := by
  rw [selfridgeQ_def, selfridgeDisc_eq_five_of_jacobiSym hodd h5, lucasQOfDisc_five]

end SelfridgeSelection

/-! ### 2. Baillie--PSW Probable Primes, Pseudoprimes, and Soundness -/

section BailliePSWTest

/-- A natural number $n$ **passes the Baillie--PSW probable prime test** if either $n = 2$, or $n$
is an odd non-square integer that is both a strong probable prime to base `2` and a strong Lucas
probable prime with Selfridge parameters `(1, selfridgeQ n)`. -/
@[expose] def IsBailliePSWProbablePrime (n : ℕ) : Prop :=
  n = 2 ∨
    (Odd n ∧ ¬ IsSquare n ∧ IsStrongProbablePrime n 2 ∧
      IsStrongLucasProbablePrime 1 (selfridgeQ n) n)

/-- Definitional equality for `Nat.IsBailliePSWProbablePrime`. -/
theorem isBailliePSWProbablePrime_def (n : ℕ) :
    IsBailliePSWProbablePrime n =
      (n = 2 ∨
        (Odd n ∧ ¬ IsSquare n ∧ IsStrongProbablePrime n 2 ∧
          IsStrongLucasProbablePrime 1 (selfridgeQ n) n)) :=
  rfl

/-- Unfolding equivalence for `Nat.IsBailliePSWProbablePrime`. -/
theorem isBailliePSWProbablePrime_iff {n : ℕ} :
    IsBailliePSWProbablePrime n ↔
      n = 2 ∨
        (Odd n ∧ ¬ IsSquare n ∧ IsStrongProbablePrime n 2 ∧
          IsStrongLucasProbablePrime 1 (selfridgeQ n) n) :=
  Iff.rfl

/-- `0` does not pass the Baillie--PSW probable prime test. -/
@[simp]
theorem not_isBailliePSWProbablePrime_zero : ¬ IsBailliePSWProbablePrime 0 := by
  rintro (h2 | ⟨hodd, _, _, _⟩)
  · exact absurd h2 (by decide)
  · exact absurd hodd (by decide)

/-- `1` does not pass the Baillie--PSW probable prime test. -/
@[simp]
theorem not_isBailliePSWProbablePrime_one : ¬ IsBailliePSWProbablePrime 1 := by
  rintro (h2 | ⟨_, hnsq, _, _⟩)
  · exact absurd h2 (by decide)
  · exact hnsq ⟨1, rfl⟩

/-- `2` passes the Baillie--PSW probable prime test. -/
@[simp]
theorem isBailliePSWProbablePrime_two : IsBailliePSWProbablePrime 2 :=
  Or.inl rfl

private lemma not_isSquare_of_prime {p : ℕ} (hp : p.Prime) : ¬ IsSquare p := by
  rw [isSquare_iff_even_factorization]
  intro hev
  have h1 := hev p hp
  rw [hp.factorization_self] at h1
  exact absurd h1 (by decide)

/-- No perfect square passes the Baillie--PSW probable prime test. -/
theorem IsBailliePSWProbablePrime.not_isSquare {n : ℕ} (h : IsBailliePSWProbablePrime n) :
    ¬ IsSquare n := by
  rcases h with rfl | ⟨_, hnsq, _, _⟩
  · exact not_isSquare_of_prime prime_two
  · exact hnsq

/-- A **Baillie--PSW pseudoprime** is a composite natural number that passes the Baillie--PSW
probable prime test. -/
@[expose] def IsBailliePSWPseudoprime (n : ℕ) : Prop :=
  ¬ n.Prime ∧ IsBailliePSWProbablePrime n

/-- Definitional equality for `Nat.IsBailliePSWPseudoprime`. -/
theorem isBailliePSWPseudoprime_def (n : ℕ) :
    IsBailliePSWPseudoprime n = (¬ n.Prime ∧ IsBailliePSWProbablePrime n) :=
  rfl

/-- Unfolding equivalence for `Nat.IsBailliePSWPseudoprime`. -/
theorem isBailliePSWPseudoprime_iff {n : ℕ} :
    IsBailliePSWPseudoprime n ↔ ¬ n.Prime ∧ IsBailliePSWProbablePrime n :=
  Iff.rfl

/-- **Prime soundness of the Baillie--PSW test**: every prime natural number passes the
Baillie--PSW probable prime test. -/
theorem Prime.isBailliePSWProbablePrime {p : ℕ} (hp : p.Prime) : IsBailliePSWProbablePrime p := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact isBailliePSWProbablePrime_two
  · have hnsq : ¬ IsSquare p := not_isSquare_of_prime hp
    have hndvd2 : ¬ p ∣ 2 := fun hp2 ↦
      absurd ((prime_two.eq_one_or_self_of_dvd p hp2).resolve_left hp.ne_one ▸ hodd) (by decide)
    have hjac : jacobiSym ((1 : ℤ) ^ 2 - 4 * selfridgeQ p) p = -1 := by
      rw [disc_one_selfridgeQ]
      exact jacobiSym_selfridgeDisc hodd hnsq
    exact Or.inr ⟨hodd, hnsq, hp.isStrongProbablePrime hndvd2,
      hp.isStrongLucasProbablePrime hodd hjac⟩

/-! ### 3. Component-Independence and Wieferich-Square Witnesses -/

/-- Component-independence witness `2047 = 23 * 89`: `2047` is a strong pseudoprime to base `2`,
fails the Selfridge strong Lucas test (`selfridgeQ 2047 = -1`), and is rejected by the
Baillie--PSW test. -/
theorem isStrongPseudoprime_2047_and_not_isBailliePSWProbablePrime :
    IsStrongPseudoprime 2047 2 ∧
      ¬ IsStrongLucasProbablePrime 1 (selfridgeQ 2047) 2047 ∧
      ¬ IsBailliePSWProbablePrime 2047 := by
  have hq : selfridgeQ 2047 = -1 :=
    selfridgeQ_eq_neg_one_of_jacobiSym (by decide) (by norm_num)
  have hnluc : ¬ IsStrongLucasProbablePrime 1 (selfridgeQ 2047) 2047 := by
    rw [hq, isStrongLucasProbablePrime_def]
    rintro ⟨_, _, _, hcong⟩
    have hdec : decideStrongLucasCongruent 1 (-1) 2047 = true :=
      (decideStrongLucasCongruent_eq_true_iff (by decide)).mpr hcong
    exact absurd hdec (by decide)
  refine ⟨isStrongPseudoprime_2047_two, hnluc, ?_⟩
  rintro (h2 | ⟨_, _, _, hluc⟩)
  · exact absurd h2 (by decide)
  · exact hnluc hluc

/-- Component-independence witness `5459 = 53 * 103`: `5459` is a strong Lucas pseudoprime for its
canonical Selfridge parameters `(1, selfridgeQ 5459) = (1, 2)` (`selfridgeDisc 5459 = -7`), fails
the base-`2` strong probable prime test, and is rejected by the Baillie--PSW test. -/
theorem isStrongLucasPseudoprime_5459_and_not_isBailliePSWProbablePrime :
    IsStrongLucasPseudoprime 1 (selfridgeQ 5459) 5459 ∧
      ¬ IsStrongProbablePrime 5459 2 ∧
      ¬ IsBailliePSWProbablePrime 5459 := by
  have hd : selfridgeDisc 5459 = -7 := by
    have h1 := selfridgeDisc_eq_of_first (n := 5459) (k := 1) (by decide)
      (by rw [selfridgeDiscSeq_one]; norm_num)
      (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        rw [selfridgeDiscSeq_zero]
        norm_num)
    simpa using h1
  have hq : selfridgeQ 5459 = 2 := by
    rw [selfridgeQ_def, hd, lucasQOfDisc_neg_seven]
  have hnmr : ¬ IsStrongProbablePrime 5459 2 := by
    rw [← decideStrongProbablePrime_eq_true_iff]
    decide
  refine ⟨hq ▸ isStrongLucasPseudoprime_5459.1, hnmr, ?_⟩
  rintro (h2 | ⟨_, _, hmr, _⟩)
  · exact absurd h2 (by decide)
  · exact hnmr hmr

/-- Odd-square sharpness witness at the Wieferich prime square `1194649 = 1093 ^ 2`: `1194649` is
a strong pseudoprime to base `2` and a perfect square, so every Selfridge discriminant has Jacobi
symbol `≠ -1` and `1194649` is rejected by the Baillie--PSW test. -/
theorem isStrongPseudoprime_1194649_and_isSquare :
    IsStrongPseudoprime 1194649 2 ∧
      IsSquare (1194649 : ℕ) ∧
      (∀ k : ℕ, jacobiSym (selfridgeDiscSeq k) 1194649 ≠ -1) ∧
      ¬ IsBailliePSWProbablePrime 1194649 := by
  have hodd : Odd (1194649 : ℕ) := ⟨597324, rfl⟩
  have hsq : IsSquare (1194649 : ℕ) := ⟨1093, by norm_num⟩
  have hcomp : ¬ (1194649 : ℕ).Prime := by
    rw [show (1194649 : ℕ) = 1093 * 1093 by norm_num]
    exact not_prime_mul (by norm_num) (by norm_num)
  have hmr : IsStrongProbablePrime 1194649 2 :=
    (decideStrongProbablePrime_eq_true_iff 1194649 2).mp (by decide)
  have hpsp : IsStrongPseudoprime 1194649 2 :=
    isStrongPseudoprime_iff.mpr ⟨hodd, hcomp, hmr⟩
  refine ⟨hpsp, hsq, fun k hk ↦ ?_, fun hbpsw ↦ hbpsw.not_isSquare hsq⟩
  exact (exists_selfridgeDiscSeq_jacobiSym_eq_neg_one_iff hodd).mp ⟨k, hk⟩ hsq

/-! ### 4. The Baillie--PSW Conjecture -/

/-- **The Baillie--PSW Conjecture** (Baillie--Pomerance--Selfridge--Wagstaff, 1980): no composite
natural number passes the Baillie--PSW probable prime test (`∀ n, ¬ IsBailliePSWPseudoprime n`). -/
@[expose] def BailliePSWConjecture : Prop :=
  ∀ n : ℕ, ¬ IsBailliePSWPseudoprime n

/-- Definitional equality for `Nat.BailliePSWConjecture`. -/
theorem bailliePSWConjecture_def :
    BailliePSWConjecture = (∀ n : ℕ, ¬ IsBailliePSWPseudoprime n) :=
  rfl

/-- Unfolding equivalence for `Nat.BailliePSWConjecture`. -/
theorem bailliePSWConjecture_iff :
    BailliePSWConjecture ↔ ∀ n : ℕ, ¬ IsBailliePSWPseudoprime n :=
  Iff.rfl

/-- `BailliePSWConjecture` holds if and only if passing the Baillie--PSW probable prime test is
equivalent to primality for every natural number. -/
theorem bailliePSWConjecture_iff_isBailliePSWProbablePrime_iff_prime :
    BailliePSWConjecture ↔ ∀ n : ℕ, IsBailliePSWProbablePrime n ↔ n.Prime := by
  constructor
  · intro hconj n
    refine ⟨fun h ↦ ?_, fun hp ↦ hp.isBailliePSWProbablePrime⟩
    by_contra hnp
    exact hconj n ⟨hnp, h⟩
  · intro hiff n ⟨hnp, h⟩
    exact hnp ((hiff n).mp h)

/-- Conditional primality transfer: assuming `BailliePSWConjecture`, every natural number passing
the Baillie--PSW probable prime test is prime. -/
theorem IsBailliePSWProbablePrime.prime_of_bailliePSWConjecture {n : ℕ}
    (hconj : BailliePSWConjecture) (h : IsBailliePSWProbablePrime n) : n.Prime :=
  (bailliePSWConjecture_iff_isBailliePSWProbablePrime_iff_prime.mp hconj n).mp h

end BailliePSWTest

end Nat
