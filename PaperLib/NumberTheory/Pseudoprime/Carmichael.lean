module

public import PaperLib.NumberTheory.Divisor.CompositeSequence.Basic
public import PaperLib.NumberTheory.Pseudoprime.PrimalityCert
public import Mathlib.NumberTheory.CarmichaelNumber

import PaperLib.NumberTheory.ArithmeticFunction.Carmichael
import Mathlib.Tactic.NormNum.Prime

/-!
# Carmichael Numbers, Carmichael Index, and Korselt Certification

This module builds reusable theory for Carmichael numbers (`Nat.IsCarmichael`) via the
Carmichael function `ArithmeticFunction.carmichael`, the Carmichael index, atomic Carmichael
numbers, and kernel-decidable list-product Korselt primality certification:

1. **Carmichael numbers via `ArithmeticFunction.carmichael`**: composite characterization
   `PaperLib.Nat.isCarmichael_iff_carmichael_dvd_sub_one`, squarefree LCM and totient formulas
   `PaperLib.Nat.IsCarmichael.carmichael_eq_lcm_primeFactors` and
   `PaperLib.Nat.IsCarmichael.totient_eq_prod_primeFactors`, parity, positivity, coprimality, the
   squaring law `PaperLib.Nat.IsCarmichael.carmichael_sq` (`λ(n²) = n · λ(n)`), non-Carmichaelness
   of `n²`, oddness of prime divisors, and universal-message RSA invertibility modulo `n₁ * p`
   (`PaperLib.Nat.IsCarmichael.rsa_pow_modEq`, valid for every `m : ℕ` regardless of
   `gcd(m, n₁ * p)`).
2. **Carmichael index and atomic Carmichael numbers**: `PaperLib.Nat.carmichaelIndex`
   (`i(n) = (n - 1) / λ(n)`), 2-adic valuation additivity
   `PaperLib.Nat.IsCarmichael.padicValNat_two_sub_one_eq_add` and supremum formula
   `PaperLib.Nat.IsCarmichael.padicValNat_two_carmichael_eq_sup`, and
   `PaperLib.Nat.IsAtomicCarmichael` with the `< 6` prime-factors atomicity criterion and existence
   of an atomic Carmichael divisor.
3. **List-product Korselt certification**: `PaperLib.Nat.isStrictlyIncreasing` with
   pairwise/nodup/head-bound soundness, prime-list Korselt certification
   (`PaperLib.Nat.isCarmichael_of_primeList_korselt`,
   `PaperLib.Nat.primeFactors_prod_of_primeList`, `PaperLib.Nat.carmichael_prod_of_primeList`), and
   the computable certificate verifier `PaperLib.Nat.checkCarmichaelCert` backed by
   `PaperLib.Nat.checkLucasCertList`.
4. **Positive, negative, and sharpness witnesses**: `561` (`λ(561) = 80`, `i(561) = 7`, atomic,
   `561²` not Carmichael with `λ(561²) = 44880`), `341` (Fermat pseudoprime failing Carmichael), and
   verified `PaperLib.Nat.checkCarmichaelCert` witnesses.

## Main declarations

- `PaperLib.Nat.IsCarmichael.isComposite`, `PaperLib.Nat.isCarmichael_iff_carmichael_dvd_sub_one`,
  `PaperLib.Nat.IsCarmichael.carmichael_eq_lcm_primeFactors`,
  `PaperLib.Nat.IsCarmichael.carmichael_pos`, `PaperLib.Nat.IsCarmichael.two_dvd_carmichael`,
  `PaperLib.Nat.IsCarmichael.even_carmichael`, `PaperLib.Nat.IsCarmichael.one_lt_carmichael`,
  `PaperLib.Nat.IsCarmichael.totient_eq_prod_primeFactors`,
  `PaperLib.Nat.IsCarmichael.coprime_carmichael`,
  `PaperLib.Nat.IsCarmichael.carmichael_sq`, `PaperLib.Nat.IsCarmichael.not_dvd_sq_sub_one`,
  `PaperLib.Nat.IsCarmichael.not_isCarmichael_sq`, `PaperLib.Nat.IsCarmichael.prime_odd`,
  `PaperLib.Nat.IsCarmichael.rsa_pow_modEq`.
- `PaperLib.Nat.carmichaelIndex`, `PaperLib.Nat.carmichaelIndex_def`,
  `PaperLib.Nat.carmichaelIndex_zero`, `PaperLib.Nat.carmichaelIndex_one`,
  `PaperLib.Nat.carmichaelIndex_of_prime`, `PaperLib.Nat.IsCarmichael.carmichaelIndex_pos`,
  `PaperLib.Nat.IsCarmichael.carmichaelIndex_mul_carmichael`,
  `PaperLib.Nat.IsCarmichael.padicValNat_two_sub_one_eq_add`,
  `PaperLib.Nat.IsCarmichael.padicValNat_two_carmichael_eq_sup`,
  `PaperLib.Nat.IsCarmichael.exists_mem_primeFactors_padicValNat_two_eq`.
- `PaperLib.Nat.IsAtomicCarmichael`, `PaperLib.Nat.isAtomicCarmichael_def`,
  `PaperLib.Nat.isAtomicCarmichael_iff`, `PaperLib.Nat.IsAtomicCarmichael.isCarmichael`,
  `PaperLib.Nat.IsCarmichael.isAtomicCarmichael_of_card_primeFactors_lt_six`,
  `PaperLib.Nat.IsCarmichael.exists_atomic_dvd`.
- `PaperLib.Nat.isStrictlyIncreasing`, `PaperLib.Nat.isStrictlyIncreasing_def`,
  `PaperLib.Nat.isStrictlyIncreasing_nil`, `PaperLib.Nat.isStrictlyIncreasing_singleton`,
  `PaperLib.Nat.isStrictlyIncreasing_cons_cons`, `PaperLib.Nat.isStrictlyIncreasing_iff_pairwise`,
  `PaperLib.Nat.pairwise_lt_of_isStrictlyIncreasing`, `PaperLib.Nat.nodup_of_isStrictlyIncreasing`,
  `PaperLib.Nat.head_le_of_isStrictlyIncreasing`, `PaperLib.Nat.isCarmichael_of_primeList_korselt`,
  `PaperLib.Nat.primeFactors_prod_of_primeList`, `PaperLib.Nat.carmichael_prod_of_primeList`,
  `PaperLib.Nat.checkCarmichaelCert`, `PaperLib.Nat.checkCarmichaelCert_def`,
  `PaperLib.Nat.checkCarmichaelCert_eq_true_iff`,
  `PaperLib.Nat.isCarmichael_of_checkCarmichaelCert`,
  `PaperLib.Nat.carmichael_of_checkCarmichaelCert`,
  `PaperLib.Nat.primeFactors_of_checkCarmichaelCert`,
  `PaperLib.Nat.min_prime_dvd_of_checkCarmichaelCert`.
- Witnesses `PaperLib.Nat.carmichael_561_eq`, `PaperLib.Nat.carmichaelIndex_561`,
  `PaperLib.Nat.isAtomicCarmichael_561`, `PaperLib.Nat.not_isCarmichael_561_sq`,
  `PaperLib.Nat.carmichael_561_sq`, `PaperLib.Nat.not_isCarmichael_341`,
  `PaperLib.Nat.checkCarmichaelCert_561_true`, `PaperLib.Nat.checkCarmichaelCert_341_false`.
-/

public section

namespace PaperLib.Nat

private lemma mem_of_prime_dvd_list {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime) {p : ℕ}
    (hp : p.Prime) (hdvd : p ∣ ps.prod) : p ∈ ps := by
  induction ps with
  | nil =>
    rw [List.prod_nil] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | cons q t ih =>
    rw [List.prod_cons] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpq | hpt
    · obtain rfl := ((hps q List.mem_cons_self).dvd_iff_eq hp.ne_one).mp hpq
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem q (ih (fun r hr ↦ hps r (List.mem_cons_of_mem q hr)) hpt)

private lemma dvd_of_squarefree_of_forall_prime_dvd {N D : ℕ} (hN : Squarefree N)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ N → q ∣ D) : N ∣ D := by
  rcases eq_or_ne D 0 with rfl | hD0
  · exact dvd_zero N
  refine (Nat.factorization_le_iff_dvd hN.ne_zero hD0).mp (Finsupp.le_def.mpr fun q ↦ ?_)
  by_cases hq_mem : q ∈ N.primeFactors
  · have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
    have hqN : q ∣ N := Nat.dvd_of_mem_primeFactors hq_mem
    rw [Nat.factorization_eq_one_of_squarefree hN hqp hqN]
    exact hqp.factorization_pos_of_dvd hD0 (hprime q hqp hqN)
  · rw [N.factorization.notMem_support_iff.mp hq_mem]
    exact Nat.zero_le _

private lemma modEq_of_squarefree_of_forall_prime_dvd {a b N : ℕ} (hN : Squarefree N)
    (hprime : ∀ q : ℕ, q.Prime → q ∣ N → a ≡ b [MOD q]) : a ≡ b [MOD N] := by
  rw [Nat.modEq_iff_dvd, Int.natCast_dvd]
  refine dvd_of_squarefree_of_forall_prime_dvd hN fun q hq hqN ↦ ?_
  exact Int.natCast_dvd.mp (Nat.modEq_iff_dvd.mp (hprime q hq hqN))

/-! ### 1. Carmichael Numbers via `ArithmeticFunction.carmichael` -/

namespace IsCarmichael

/-- Every Carmichael number is composite. -/
theorem isComposite {n : ℕ} (h : n.IsCarmichael) : PaperLib.Nat.IsComposite n :=
  PaperLib.Nat.isComposite_iff.mpr ⟨lt_trans one_lt_two h.two_lt, h.not_prime⟩

end IsCarmichael

/-- A composite natural number `n` is a Carmichael number if and only if `λ(n) ∣ n - 1`. -/
theorem isCarmichael_iff_carmichael_dvd_sub_one {n : ℕ} (hn : PaperLib.Nat.IsComposite n) :
    n.IsCarmichael ↔ ArithmeticFunction.carmichael n ∣ n - 1 := by
  refine ⟨_root_.Nat.IsCarmichael.carmichael_dvd_sub_one,
    fun hdvd ↦ ⟨?_, hn.not_prime, fun b hb ↦ ?_⟩⟩
  · have h4 := hn.four_le
    omega
  · have hb_ne : b ≠ 0 := by
      rintro rfl
      rw [Nat.coprime_zero_left] at hb
      exact hn.ne_one hb
    have hpow_lam : b ^ ArithmeticFunction.carmichael n ≡ 1 [MOD n] :=
      ArithmeticFunction.pow_carmichael_modEq_one hb
    obtain ⟨k, hk⟩ := hdvd
    have hpow_sub : b ^ (n - 1) ≡ 1 [MOD n] := by
      rw [hk, pow_mul]
      simpa [one_pow] using hpow_lam.pow k
    exact (_root_.Nat.probablePrime_iff_modEq n (Nat.pos_of_ne_zero hb_ne)).mpr hpow_sub

namespace IsCarmichael

/-- For any Carmichael number `n`, `λ(n) = lcm_{p ∈ n.primeFactors} (p - 1)`. -/
theorem carmichael_eq_lcm_primeFactors {n : ℕ} (h : n.IsCarmichael) :
    ArithmeticFunction.carmichael n = n.primeFactors.lcm (fun p ↦ p - 1) := by
  have : NeZero n := h.neZero
  rw [ArithmeticFunction.carmichael_factorization n]
  refine Finset.lcm_congr rfl fun p hp_mem ↦ ?_
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
  rw [Nat.factorization_eq_one_of_squarefree h.squarefree hp hpn, pow_one,
    ArithmeticFunction.carmichael_of_prime hp]

/-- For any Carmichael number `n`, `λ(n) > 0`. -/
theorem carmichael_pos {n : ℕ} (h : n.IsCarmichael) :
    0 < ArithmeticFunction.carmichael n :=
  ArithmeticFunction.carmichael_pos h.neZero.ne

/-- For any Carmichael number `n`, `2 ∣ λ(n)`. -/
theorem two_dvd_carmichael {n : ℕ} (h : n.IsCarmichael) :
    2 ∣ ArithmeticFunction.carmichael n := by
  have hn1 : n ≠ 1 := by
    have := h.two_lt
    omega
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
  obtain ⟨k, hk⟩ := h.odd.of_dvd_nat hpn
  have h2_p : 2 ∣ p - 1 := ⟨k, by omega⟩
  have hp_lam : p - 1 ∣ ArithmeticFunction.carmichael n := by
    rw [← ArithmeticFunction.carmichael_of_prime hp]
    exact ArithmeticFunction.carmichael_dvd hpn
  exact h2_p.trans hp_lam

/-- For any Carmichael number `n`, `λ(n)` is even. -/
theorem even_carmichael {n : ℕ} (h : n.IsCarmichael) :
    Even (ArithmeticFunction.carmichael n) :=
  even_iff_two_dvd.mpr (two_dvd_carmichael h)

/-- For any Carmichael number `n`, `1 < λ(n)`. -/
theorem one_lt_carmichael {n : ℕ} (h : n.IsCarmichael) :
    1 < ArithmeticFunction.carmichael n :=
  Nat.lt_of_lt_of_le one_lt_two (Nat.le_of_dvd (carmichael_pos h) (two_dvd_carmichael h))

/-- For any Carmichael number `n`, `φ(n) = ∏ p ∈ n.primeFactors, (p - 1)`. -/
theorem totient_eq_prod_primeFactors {n : ℕ} (h : n.IsCarmichael) :
    n.totient = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree h.squarefree
  have htot := Nat.totient_mul_prod_primeFactors n
  rw [hprod, mul_comm n] at htot
  exact Nat.mul_right_cancel (lt_trans Nat.zero_lt_two h.two_lt) htot

/-- Every Carmichael number `n` is coprime to `λ(n)`. -/
theorem coprime_carmichael {n : ℕ} (h : n.IsCarmichael) :
    n.Coprime (ArithmeticFunction.carmichael n) := by
  have hn1 : 1 ≤ n := lt_trans Nat.one_lt_two h.two_lt |>.le
  have hcop : n.Coprime (n - 1) := by
    have hs : (n - 1 + 1).Coprime (n - 1) := by simp
    simpa [Nat.sub_add_cancel hn1] using hs
  exact hcop.coprime_dvd_right h.carmichael_dvd_sub_one

/-- For any Carmichael number `n`, `λ(n ^ 2) = n * λ(n)`. -/
theorem carmichael_sq {n : ℕ} (h : n.IsCarmichael) :
    ArithmeticFunction.carmichael (n ^ 2) = n * ArithmeticFunction.carmichael n := by
  have hn0 : n ≠ 0 := h.neZero.ne
  have hn2_0 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn0
  refine Nat.dvd_antisymm ?_ ?_
  · rw [sq, mul_comm n (ArithmeticFunction.carmichael n)]
    exact ArithmeticFunction.carmichael_mul_dvd_carmichael_mul_of_primeFactors_subset
      Finset.Subset.rfl
  · refine (coprime_carmichael h).mul_dvd_of_dvd_of_dvd ?_
      (ArithmeticFunction.carmichael_dvd (dvd_pow_self n two_ne_zero))
    refine dvd_of_squarefree_of_forall_prime_dvd h.squarefree fun p hp hpn ↦ ?_
    rw [ArithmeticFunction.prime_dvd_carmichael_iff hn2_0 hp]
    rcases hpn with ⟨k, rfl⟩
    exact Or.inl ⟨k ^ 2, by ring⟩

/-- No Carmichael number `n` divides `n ^ 2 - 1`. -/
theorem not_dvd_sq_sub_one {n : ℕ} (h : n.IsCarmichael) : ¬ n ∣ n ^ 2 - 1 := by
  intro hdvd
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (lt_trans Nat.zero_lt_two h.two_lt)
  have hsub : n ∣ n ^ 2 - (n ^ 2 - 1) := Nat.dvd_sub (dvd_pow_self n two_ne_zero) hdvd
  rw [Nat.sub_sub_self h1] at hsub
  have hle : n ≤ 1 := Nat.le_of_dvd one_pos hsub
  have := h.two_lt
  omega

/-- The square of a Carmichael number is never a Carmichael number. -/
theorem not_isCarmichael_sq {n : ℕ} (h : n.IsCarmichael) : ¬ (n ^ 2).IsCarmichael := by
  intro hsq
  have hdvd : n ∣ n ^ 2 - 1 := by
    calc
      n ∣ n * ArithmeticFunction.carmichael n := dvd_mul_right n _
      _ = ArithmeticFunction.carmichael (n ^ 2) := (carmichael_sq h).symm
      _ ∣ n ^ 2 - 1 := hsq.carmichael_dvd_sub_one
  exact not_dvd_sq_sub_one h hdvd

/-- Every prime factor of a Carmichael number is odd. -/
theorem prime_odd {n p : ℕ} (h : n.IsCarmichael) (hp : p.Prime) (hpn : p ∣ n) : Odd p := by
  rcases hp.eq_two_or_odd with rfl | hp_odd
  · exact absurd (even_iff_two_dvd.mpr hpn) (Nat.not_even_iff_odd.mpr h.odd)
  · exact Nat.odd_iff.mpr hp_odd

/-- Universal-message RSA invertibility with a Carmichael modulus factor: if `n₁` is Carmichael,
`p` is prime with `¬ p ∣ n₁`, `1 ≤ e`, `1 ≤ d`, and `e * d ≡ 1 [MOD (n₁ - 1) * (p - 1)]`, then
`(m ^ e) ^ d ≡ m [MOD n₁ * p]` for every `m : ℕ` (including when `gcd(m, n₁ * p) > 1`). -/
theorem rsa_pow_modEq {n₁ p e d m : ℕ} (hn₁ : n₁.IsCarmichael) (hp : p.Prime)
    (hndvd : ¬ p ∣ n₁) (he : 1 ≤ e) (hd : 1 ≤ d)
    (hed : e * d ≡ 1 [MOD (n₁ - 1) * (p - 1)]) :
    (m ^ e) ^ d ≡ m [MOD n₁ * p] := by
  have hcop : n₁.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hsq : Squarefree (n₁ * p) :=
    (Nat.squarefree_mul hcop).mpr ⟨hn₁.squarefree, hp.squarefree⟩
  have hed_pos : 1 ≤ e * d := Nat.mul_pos he hd
  refine modEq_of_squarefree_of_forall_prime_dvd hsq fun q hq hqd ↦ ?_
  have hq_sub_dvd : q - 1 ∣ (n₁ - 1) * (p - 1) := by
    rcases hq.dvd_mul.mp hqd with hqn₁ | hqp
    · exact dvd_mul_of_dvd_left (hn₁.prime_sub_one_dvd hq hqn₁) (p - 1)
    · obtain rfl := (hp.dvd_iff_eq hq.ne_one).mp hqp
      exact dvd_mul_left (p - 1) (n₁ - 1)
  have hed_q : e * d ≡ 1 [MOD q - 1] := hed.of_dvd hq_sub_dvd
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hed_pos).mp hed_q.symm
  have hk_eq : e * d = 1 + (q - 1) * k := by omega
  rw [← pow_mul]
  by_cases hqm : q ∣ m
  · exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow hqm (by omega : e * d ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr hqm).symm
  · have hm_cop : m.Coprime q := (hq.coprime_iff_not_dvd.mpr hqm).symm
    have hflt : m ^ (q - 1) ≡ 1 [MOD q] := by
      simpa [Nat.totient_prime hq] using Nat.ModEq.pow_totient hm_cop
    rw [hk_eq, pow_add, pow_one, pow_mul]
    simpa [one_pow, mul_one] using Nat.ModEq.mul_left m (hflt.pow k)

end IsCarmichael

/-! ### 2. Carmichael Index and Atomic Carmichael Numbers -/

/-- The *Carmichael index* `i(n) = (n - 1) / λ(n)`. -/
@[expose]
def carmichaelIndex (n : ℕ) : ℕ :=
  (n - 1) / ArithmeticFunction.carmichael n

/-- Definitional equality for `PaperLib.Nat.carmichaelIndex`. -/
lemma carmichaelIndex_def (n : ℕ) :
    carmichaelIndex n = (n - 1) / ArithmeticFunction.carmichael n :=
  rfl

@[simp, grind =]
theorem carmichaelIndex_zero : carmichaelIndex 0 = 0 := by
  rw [carmichaelIndex_def]
  simp

@[simp, grind =]
theorem carmichaelIndex_one : carmichaelIndex 1 = 0 := by
  rw [carmichaelIndex_def]
  simp

/-- For every prime `p`, `PaperLib.Nat.carmichaelIndex p = 1`. -/
theorem carmichaelIndex_of_prime {p : ℕ} (hp : p.Prime) : carmichaelIndex p = 1 := by
  rw [carmichaelIndex_def, ArithmeticFunction.carmichael_of_prime hp,
    Nat.div_self (Nat.sub_pos_of_lt hp.one_lt)]

namespace IsCarmichael

/-- For every Carmichael number `n`, `0 < PaperLib.Nat.carmichaelIndex n`. -/
theorem carmichaelIndex_pos {n : ℕ} (h : n.IsCarmichael) : 0 < carmichaelIndex n :=
  Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_trans one_lt_two h.two_lt))
    h.carmichael_dvd_sub_one) (carmichael_pos h)

/-- For every Carmichael number `n`, `PaperLib.Nat.carmichaelIndex n * λ(n) = n - 1`. -/
theorem carmichaelIndex_mul_carmichael {n : ℕ} (h : n.IsCarmichael) :
    carmichaelIndex n * ArithmeticFunction.carmichael n = n - 1 :=
  Nat.div_mul_cancel h.carmichael_dvd_sub_one

/-- 2-adic valuation additivity for a Carmichael number:
`v₂(n - 1) = v₂(i(n)) + v₂(λ(n))`. -/
theorem padicValNat_two_sub_one_eq_add {n : ℕ} (h : n.IsCarmichael) :
    padicValNat 2 (n - 1) =
      padicValNat 2 (carmichaelIndex n) + padicValNat 2 (ArithmeticFunction.carmichael n) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp only [Nat.padicValNat_def]
  rw [← carmichaelIndex_mul_carmichael h]
  exact Nat.multiplicity_mul (carmichaelIndex_pos h).ne' (carmichael_pos h).ne'

/-- For any Carmichael number `n`, `v₂(λ(n)) = sup_{p ∈ n.primeFactors} v₂(p - 1)`. -/
theorem padicValNat_two_carmichael_eq_sup {n : ℕ} (h : n.IsCarmichael) :
    padicValNat 2 (ArithmeticFunction.carmichael n) =
      n.primeFactors.sup (fun p ↦ padicValNat 2 (p - 1)) := by
  have hn0 : n ≠ 0 := h.neZero.ne
  have hnot2 : ¬ 2 ∣ n := h.odd.not_two_dvd_nat
  have hfac2 : n.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hnot2
  have hlam := ArithmeticFunction.factorization_carmichael_two hn0
  rw [hfac2] at hlam
  simp only [Nat.zero_le, ↓reduceIte, Nat.zero_sub, max_eq_right (Nat.zero_le _)] at hlam
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two, hlam]
  refine Finset.sup_congr rfl fun p _ ↦ ?_
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ Nat.prime_two]

/-- Every Carmichael number `n` has a prime factor `p` attaining `v₂(p - 1) = v₂(λ(n))`. -/
theorem exists_mem_primeFactors_padicValNat_two_eq {n : ℕ} (h : n.IsCarmichael) :
    ∃ p ∈ n.primeFactors,
      padicValNat 2 (p - 1) = padicValNat 2 (ArithmeticFunction.carmichael n) := by
  have hne : n.primeFactors.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by decide) h.three_le_card_primeFactors)
  obtain ⟨p, hp_mem, hp_eq⟩ :=
    Finset.exists_mem_eq_sup n.primeFactors hne (fun p ↦ padicValNat 2 (p - 1))
  exact ⟨p, hp_mem, hp_eq.symm.trans (padicValNat_two_carmichael_eq_sup h).symm⟩

end IsCarmichael

/-- A Carmichael number is *atomic* if it cannot be written as a product of two Carmichael
numbers. -/
@[expose]
def IsAtomicCarmichael (n : ℕ) : Prop :=
  n.IsCarmichael ∧ ¬ ∃ n₁ n₂ : ℕ, n₁.IsCarmichael ∧ n₂.IsCarmichael ∧ n = n₁ * n₂

/-- Definitional equality for `PaperLib.Nat.IsAtomicCarmichael`. -/
lemma isAtomicCarmichael_def (n : ℕ) :
    IsAtomicCarmichael n =
      (n.IsCarmichael ∧ ¬ ∃ n₁ n₂ : ℕ, n₁.IsCarmichael ∧ n₂.IsCarmichael ∧ n = n₁ * n₂) :=
  rfl

/-- Unfolding characterization of `PaperLib.Nat.IsAtomicCarmichael`. -/
@[grind =]
theorem isAtomicCarmichael_iff {n : ℕ} :
    IsAtomicCarmichael n ↔
      n.IsCarmichael ∧ ¬ ∃ n₁ n₂ : ℕ, n₁.IsCarmichael ∧ n₂.IsCarmichael ∧ n = n₁ * n₂ :=
  Iff.rfl

/-- Every atomic Carmichael number is a Carmichael number. -/
theorem IsAtomicCarmichael.isCarmichael {n : ℕ} (h : IsAtomicCarmichael n) : n.IsCarmichael :=
  h.1

/-- Any Carmichael number with strictly fewer than `6` prime factors is atomic. -/
theorem IsCarmichael.isAtomicCarmichael_of_card_primeFactors_lt_six {n : ℕ}
    (h : n.IsCarmichael) (hcard : n.primeFactors.card < 6) : IsAtomicCarmichael n := by
  refine ⟨h, ?_⟩
  rintro ⟨n₁, n₂, h₁, h₂, rfl⟩
  have hcop : n₁.Coprime n₂ := Nat.coprime_of_squarefree_mul h.squarefree
  have hpf : (n₁ * n₂).primeFactors = n₁.primeFactors ∪ n₂.primeFactors :=
    Nat.primeFactors_mul h₁.neZero.ne h₂.neZero.ne
  have hcard_eq : (n₁ * n₂).primeFactors.card = n₁.primeFactors.card + n₂.primeFactors.card := by
    rw [hpf]
    exact Finset.card_union_of_disjoint hcop.disjoint_primeFactors
  have hc1 := h₁.three_le_card_primeFactors
  have hc2 := h₂.three_le_card_primeFactors
  omega

/-- Every Carmichael number has an atomic Carmichael divisor. -/
theorem IsCarmichael.exists_atomic_dvd {n : ℕ} (h : n.IsCarmichael) :
    ∃ m : ℕ, IsAtomicCarmichael m ∧ m ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases ha : IsAtomicCarmichael n
    · exact ⟨n, ha, dvd_rfl⟩
    · rw [isAtomicCarmichael_iff] at ha
      push Not at ha
      obtain ⟨n₁, n₂, h₁, h₂, rfl⟩ := ha h
      have hn₁_lt : n₁ < n₁ * n₂ :=
        lt_mul_of_one_lt_right (Nat.pos_of_ne_zero h₁.neZero.ne) (lt_trans one_lt_two h₂.two_lt)
      obtain ⟨m, hm_at, hm_dvd⟩ := ih n₁ hn₁_lt h₁
      exact ⟨m, hm_at, hm_dvd.trans (dvd_mul_right n₁ n₂)⟩

/-! ### 3. List-Product Korselt Certification -/

/-- Decidable check that a list of natural numbers is strictly increasing. -/
@[expose]
def isStrictlyIncreasing : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => decide (a < b) && isStrictlyIncreasing (b :: t)

/-- Definitional unfolding of `PaperLib.Nat.isStrictlyIncreasing`. -/
lemma isStrictlyIncreasing_def (l : List ℕ) :
    isStrictlyIncreasing l =
      match l with
      | [] => true
      | [_] => true
      | a :: b :: t => decide (a < b) && isStrictlyIncreasing (b :: t) := by
  cases l with
  | nil => rfl
  | cons a t => cases t <;> rfl

@[simp, grind =]
theorem isStrictlyIncreasing_nil : isStrictlyIncreasing [] = true := rfl

@[simp, grind =]
theorem isStrictlyIncreasing_singleton (a : ℕ) : isStrictlyIncreasing [a] = true := rfl

@[simp, grind =]
theorem isStrictlyIncreasing_cons_cons (a b : ℕ) (t : List ℕ) :
    isStrictlyIncreasing (a :: b :: t) =
      (decide (a < b) && isStrictlyIncreasing (b :: t)) := rfl

/-- `PaperLib.Nat.isStrictlyIncreasing l = true` if and only if `l` is pairwise strictly
increasing. -/
theorem isStrictlyIncreasing_iff_pairwise {l : List ℕ} :
    isStrictlyIncreasing l = true ↔ l.Pairwise (· < ·) := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: t =>
    rw [isStrictlyIncreasing_cons_cons, Bool.and_eq_true, decide_eq_true_eq,
      isStrictlyIncreasing_iff_pairwise]
    constructor
    · rintro ⟨hab, hbt⟩
      refine List.Pairwise.cons (fun x hx ↦ ?_) hbt
      rcases List.mem_cons.mp hx with rfl | hxt
      · exact hab
      · exact lt_trans hab (List.rel_of_pairwise_cons hbt hxt)
    · intro hpair
      exact ⟨List.rel_of_pairwise_cons hpair List.mem_cons_self,
        (List.pairwise_cons.mp hpair).2⟩

/-- Soundness of `PaperLib.Nat.isStrictlyIncreasing`: `l` is pairwise strictly increasing. -/
theorem pairwise_lt_of_isStrictlyIncreasing {l : List ℕ} (h : isStrictlyIncreasing l = true) :
    l.Pairwise (· < ·) :=
  isStrictlyIncreasing_iff_pairwise.mp h

/-- Soundness of `PaperLib.Nat.isStrictlyIncreasing`: `l` has no duplicate elements. -/
theorem nodup_of_isStrictlyIncreasing {l : List ℕ} (h : isStrictlyIncreasing l = true) :
    l.Nodup :=
  (pairwise_lt_of_isStrictlyIncreasing h).imp Nat.ne_of_lt

/-- Every element of a strictly increasing list is at least its head element. -/
theorem head_le_of_isStrictlyIncreasing {l : List ℕ} (h : isStrictlyIncreasing l = true) :
    ∀ a ∈ l, l.head?.elim True (· ≤ a) := by
  intro a ha
  match l with
  | [] => cases ha
  | hd :: tl =>
    change hd ≤ a
    rcases List.mem_cons.mp ha with rfl | htl
    · exact le_rfl
    · exact (List.rel_of_pairwise_cons (pairwise_lt_of_isStrictlyIncreasing h) htl).le

private lemma isStrictlyIncreasing_tail {a : ℕ} {t : List ℕ}
    (h : isStrictlyIncreasing (a :: t) = true) : isStrictlyIncreasing t = true := by
  cases t with
  | nil => rfl
  | cons b t' =>
    rw [isStrictlyIncreasing_cons_cons, Bool.and_eq_true] at h
    exact h.2

private lemma squarefree_prod_of_primeList {ps : List ℕ} (hps_prime : ∀ p ∈ ps, p.Prime)
    (hps_nodup : ps.Nodup) : Squarefree ps.prod := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hps_prime p List.mem_cons_self
    have ht_prime : ∀ q ∈ t, q.Prime := fun q hq ↦ hps_prime q (List.mem_cons_of_mem p hq)
    obtain ⟨hp_not_mem, ht_nodup⟩ := List.nodup_cons.mp hps_nodup
    have hp_ndvd : ¬ p ∣ t.prod := fun hd ↦ hp_not_mem (mem_of_prime_dvd_list ht_prime hp hd)
    rw [List.prod_cons, Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hp_ndvd)]
    exact ⟨hp.squarefree, ih ht_prime ht_nodup⟩

/-- List-product Korselt criterion: if `ps` is a strictly increasing list of at least `3` primes
such that `(ps.prod - 1) % (p - 1) = 0` for every `p ∈ ps`, then `ps.prod` is a Carmichael
number. -/
theorem isCarmichael_of_primeList_korselt {ps : List ℕ} (hps_prime : ∀ p ∈ ps, p.Prime)
    (hps_inc : isStrictlyIncreasing ps = true) (hlen : 3 ≤ ps.length)
    (hdvd : ∀ p ∈ ps, (ps.prod - 1) % (p - 1) = 0) : ps.prod.IsCarmichael := by
  match ps with
  | [] | [_] | [_, _] => simp at hlen
  | a :: b :: c :: t =>
    have ha : a.Prime := hps_prime a (by simp)
    have hb : b.Prime := hps_prime b (by simp)
    have hc : c.Prime := hps_prime c (by simp)
    have ht_pos : 1 ≤ t.prod := Nat.one_le_of_lt <|
      List.prod_pos fun p hp ↦ (hps_prime p (by simp [hp])).pos
    have ha2 : 2 ≤ a := ha.two_le
    have hb2 : 2 ≤ b := hb.two_le
    have hc2 : 2 ≤ c := hc.two_le
    have hct : 2 ≤ c * t.prod := by nlinarith
    have hbct : 4 ≤ (b :: c :: t).prod := by
      simp only [List.prod_cons]
      nlinarith
    have hgt2 : 2 < (a :: b :: c :: t).prod := by
      rw [List.prod_cons]
      nlinarith
    have hcomp : PaperLib.Nat.IsComposite (a :: b :: c :: t).prod := by
      rw [List.prod_cons]
      exact PaperLib.Nat.isComposite_of_mul ha.one_lt (by omega)
    have hsq := squarefree_prod_of_primeList hps_prime (nodup_of_isStrictlyIncreasing hps_inc)
    refine _root_.Nat.isCarmichael_iff_korselt.mpr ⟨hgt2, hcomp.not_prime, hsq, fun p hp hpd ↦ ?_⟩
    exact Nat.dvd_of_mod_eq_zero (hdvd p (mem_of_prime_dvd_list hps_prime hp hpd))

/-- The `primeFactors` finset of the product of a strictly increasing list of primes `ps` equals
`ps.toFinset`. -/
theorem primeFactors_prod_of_primeList {ps : List ℕ} (hps_prime : ∀ p ∈ ps, p.Prime)
    (hps_inc : isStrictlyIncreasing ps = true) : ps.prod.primeFactors = ps.toFinset := by
  have hprod : ∏ p ∈ ps.toFinset, p = ps.prod := by
    rw [List.prod_toFinset _ (nodup_of_isStrictlyIncreasing hps_inc), List.map_id']
  rw [← hprod]
  exact Nat.primeFactors_prod fun p hp ↦ hps_prime p (List.mem_toFinset.mp hp)

/-- For a strictly increasing list of primes `ps`,
`λ(ps.prod) = ps.foldr (fun p acc ↦ Nat.lcm (p - 1) acc) 1`. -/
theorem carmichael_prod_of_primeList {ps : List ℕ} (hps_prime : ∀ p ∈ ps, p.Prime)
    (hps_inc : isStrictlyIncreasing ps = true) :
    ArithmeticFunction.carmichael ps.prod = ps.foldr (fun p acc ↦ Nat.lcm (p - 1) acc) 1 := by
  induction ps with
  | nil => simp
  | cons p t ih =>
    have hp : p.Prime := hps_prime p List.mem_cons_self
    have ht_prime : ∀ q ∈ t, q.Prime := fun q hq ↦ hps_prime q (List.mem_cons_of_mem p hq)
    have ht_inc : isStrictlyIncreasing t = true := isStrictlyIncreasing_tail hps_inc
    obtain ⟨hp_not_mem, _⟩ := List.nodup_cons.mp (nodup_of_isStrictlyIncreasing hps_inc)
    have hp_ndvd : ¬ p ∣ t.prod := fun hd ↦ hp_not_mem (mem_of_prime_dvd_list ht_prime hp hd)
    rw [List.prod_cons, ArithmeticFunction.carmichael_mul (hp.coprime_iff_not_dvd.mpr hp_ndvd),
      ArithmeticFunction.carmichael_of_prime hp, ih ht_prime ht_inc]
    rfl

/-- Kernel-computable Carmichael certificate checker: given a list of candidate prime factors `qs`
and a list of `(p, a)` Lucas primality certificates `certs`, checks that `3 ≤ certs.length`,
`certs.map Prod.fst` is strictly increasing, every pair passes
`PaperLib.Nat.checkLucasCertList qs`, and `p - 1 ∣ ps.prod - 1` for every `p ∈ ps`. -/
@[expose]
def checkCarmichaelCert (qs : List ℕ) (certs : List (ℕ × ℕ)) : Bool :=
  let ps := certs.map Prod.fst
  let n := ps.prod
  decide (3 ≤ certs.length) &&
    isStrictlyIncreasing ps &&
    checkLucasCertList qs certs &&
    ps.all (fun p ↦ (n - 1) % (p - 1) == 0)

/-- Definitional unfolding of `PaperLib.Nat.checkCarmichaelCert`. -/
lemma checkCarmichaelCert_def (qs : List ℕ) (certs : List (ℕ × ℕ)) :
    checkCarmichaelCert qs certs =
      (let ps := certs.map Prod.fst
      let n := ps.prod
      decide (3 ≤ certs.length) &&
        isStrictlyIncreasing ps &&
        checkLucasCertList qs certs &&
        ps.all (fun p ↦ (n - 1) % (p - 1) == 0)) :=
  rfl

@[grind =]
theorem checkCarmichaelCert_eq_true_iff (qs : List ℕ) (certs : List (ℕ × ℕ)) :
    checkCarmichaelCert qs certs = true ↔
      3 ≤ certs.length ∧
        isStrictlyIncreasing (certs.map Prod.fst) = true ∧
        checkLucasCertList qs certs = true ∧
        ∀ p ∈ certs.map Prod.fst, ((certs.map Prod.fst).prod - 1) % (p - 1) = 0 := by
  simp only [checkCarmichaelCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq, and_assoc]

private lemma primeList_data_of_checkCarmichaelCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkCarmichaelCert qs certs = true) :
    (∀ p ∈ certs.map Prod.fst, p.Prime) ∧
      isStrictlyIncreasing (certs.map Prod.fst) = true ∧
      3 ≤ (certs.map Prod.fst).length ∧
      ∀ p ∈ certs.map Prod.fst, ((certs.map Prod.fst).prod - 1) % (p - 1) = 0 := by
  obtain ⟨hlen, hinc, hlucas, hdvd⟩ := (checkCarmichaelCert_eq_true_iff qs certs).mp h
  have hprimes := primes_of_checkLucasCertList hqs hlucas
  refine ⟨fun p hp ↦ ?_, hinc, by simpa using hlen, hdvd⟩
  obtain ⟨pa, hpa_mem, rfl⟩ := List.mem_map.mp hp
  exact hprimes pa hpa_mem

/-- Soundness of `PaperLib.Nat.checkCarmichaelCert`: if every element of `qs` is prime and
`checkCarmichaelCert qs certs = true`, then `(certs.map Prod.fst).prod` is a Carmichael
number. -/
theorem isCarmichael_of_checkCarmichaelCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkCarmichaelCert qs certs = true) :
    (certs.map Prod.fst).prod.IsCarmichael := by
  obtain ⟨hps, hinc, hlen, hdvd⟩ := primeList_data_of_checkCarmichaelCert hqs h
  exact isCarmichael_of_primeList_korselt hps hinc hlen hdvd

/-- Certified evaluation of `λ(n)` for `n = (certs.map Prod.fst).prod` from
`PaperLib.Nat.checkCarmichaelCert`. -/
theorem carmichael_of_checkCarmichaelCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkCarmichaelCert qs certs = true) :
    ArithmeticFunction.carmichael (certs.map Prod.fst).prod =
      (certs.map Prod.fst).foldr (fun p acc ↦ Nat.lcm (p - 1) acc) 1 := by
  obtain ⟨hps, hinc, -, -⟩ := primeList_data_of_checkCarmichaelCert hqs h
  exact carmichael_prod_of_primeList hps hinc

/-- Certified `primeFactors` finset of `(certs.map Prod.fst).prod` from
`PaperLib.Nat.checkCarmichaelCert`. -/
theorem primeFactors_of_checkCarmichaelCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkCarmichaelCert qs certs = true) :
    (certs.map Prod.fst).prod.primeFactors = (certs.map Prod.fst).toFinset := by
  obtain ⟨hps, hinc, -, -⟩ := primeList_data_of_checkCarmichaelCert hqs h
  exact primeFactors_prod_of_primeList hps hinc

/-- Lower bound on prime divisors of `(certs.map Prod.fst).prod`: every prime dividing the
certified product is at least the first prime in `certs`. -/
theorem min_prime_dvd_of_checkCarmichaelCert {qs : List ℕ} (hqs : ∀ q ∈ qs, q.Prime)
    {certs : List (ℕ × ℕ)} (h : checkCarmichaelCert qs certs = true) :
    ∀ p : ℕ, p.Prime → p ∣ (certs.map Prod.fst).prod →
      certs.head?.elim True (fun hd ↦ hd.1 ≤ p) := by
  obtain ⟨hps, hinc, -, -⟩ := primeList_data_of_checkCarmichaelCert hqs h
  intro p hp hpdvd
  have hmem : p ∈ certs.map Prod.fst := mem_of_prime_dvd_list hps hp hpdvd
  have hhead := head_le_of_isStrictlyIncreasing hinc p hmem
  cases certs with
  | nil => exact trivial
  | cons hd tl => exact hhead

/-! ### 4. Positive, Negative, and Sharpness Witnesses -/

/-- Positive witness: `λ(561) = 80`. -/
theorem carmichael_561_eq : ArithmeticFunction.carmichael 561 = 80 := by
  have hlam := carmichael_prod_of_primeList (ps := [3, 11, 17]) (by decide) rfl
  norm_num at hlam
  exact hlam

/-- Positive witness: the Carmichael index of `561` is `7`. -/
theorem carmichaelIndex_561 : carmichaelIndex 561 = 7 := by
  rw [carmichaelIndex_def, carmichael_561_eq]

/-- Positive witness: `561 = 3 * 11 * 17` is an atomic Carmichael number. -/
theorem isAtomicCarmichael_561 : IsAtomicCarmichael 561 := by
  refine IsCarmichael.isAtomicCarmichael_of_card_primeFactors_lt_six
    _root_.Nat.isCarmichael_561 ?_
  have hpf := primeFactors_prod_of_primeList (ps := [3, 11, 17]) (by decide) rfl
  norm_num at hpf
  rw [hpf]
  decide

/-- Negative witness: `561 ^ 2` is not a Carmichael number. -/
theorem not_isCarmichael_561_sq : ¬ (561 ^ 2).IsCarmichael :=
  IsCarmichael.not_isCarmichael_sq _root_.Nat.isCarmichael_561

/-- Positive witness: `λ(561 ^ 2) = 44880`. -/
theorem carmichael_561_sq : ArithmeticFunction.carmichael (561 ^ 2) = 44880 := by
  rw [IsCarmichael.carmichael_sq _root_.Nat.isCarmichael_561, carmichael_561_eq]

/-- Sharpness negative witness: the base-`2` Fermat pseudoprime `341 = 11 * 31` is not a
Carmichael number (`31 - 1 = 30 ∤ 340`). -/
theorem not_isCarmichael_341 : ¬ (341 : ℕ).IsCarmichael := by
  intro h
  have hdvd : 31 - 1 ∣ 341 - 1 := h.prime_sub_one_dvd (by decide) ⟨11, by norm_num⟩
  revert hdvd
  decide

/-- Positive certificate witness: `PaperLib.Nat.checkCarmichaelCert` verifies `561 = 3 * 11 * 17`.
-/
theorem checkCarmichaelCert_561_true :
    checkCarmichaelCert [2, 5] [(3, 2), (11, 2), (17, 3)] = true :=
  rfl

/-- Negative certificate witness: `PaperLib.Nat.checkCarmichaelCert` rejects `341 = 11 * 31`. -/
theorem checkCarmichaelCert_341_false :
    checkCarmichaelCert [2, 3, 5] [(11, 2), (31, 3)] = false :=
  rfl

end PaperLib.Nat
