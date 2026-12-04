/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.CarmichaelNumber

import PaperLib.NumberTheory.BernoulliPolynomial.ToddDenominator
import PaperLib.NumberTheory.Korselt

/-!
# Bernoulli Denominators for Carmichael Numbers, Giuga Numbers, and Agoh–Giuga

This module complements `PaperLib.NumberTheory.Korselt` with Bernoulli denominator divisibility
for Carmichael numbers (`Nat.IsCarmichael.dvd_den_bernoulli`), the theory of Giuga
numbers (`Nat.IsGiuga`), and the equivalence between the Agoh–Giuga conjecture
(`Nat.AgohGiugaConjecture`) and the nonexistence of integers that are simultaneously
Carmichael and Giuga, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Nat.IsGiuga`: composite natural numbers $n > 1$ such that $p \mid n / p - 1$ for
  every prime divisor $p$ of $n$.
- `Nat.AgohGiugaConjecture`: the open conjecture that for every $n \ge 2$,
  $n B_{n - 1} + 1 \in n \mathbb{Z}_{(n)}$ if and only if $n$ is prime.

## Main results

- `Nat.IsCarmichael.dvd_den_bernoulli`: von Staudt–Clausen denominator divisibility
  $n \mid \mathrm{den}(B_{n - 1})$ for every Carmichael number $n$.
- `Nat.dvd_div_sub_one_tfae`, `Nat.IsGiuga.squarefree`,
  `Nat.isGiuga_iff_sum_inv`: three-way divisibility/congruence equivalence, automatic
  squarefreeness, and reciprocal-sum integrality characterization
  $\sum_{p \mid n} 1/p - 1/n \in \mathbb{Z}$ for Giuga numbers.
- `Nat.agohGiuga_condition_iff`,
  `Nat.agohGiugaConjecture_iff_not_exists_isCarmichael_isGiuga`: characterization of
  the Agoh–Giuga condition as `n.Prime ∨ (n.IsCarmichael ∧ n.IsGiuga)` and equivalence with the
  nonexistence of simultaneous Carmichael–Giuga numbers.
- `Nat.isGiuga_30`, `Nat.isGiuga_858`, `Nat.not_isGiuga_561`,
  `Nat.not_isCarmichael_30`, `Nat.agohGiuga_condition_two`,
  `Nat.not_agohGiuga_condition_four`, `Nat.not_agohGiuga_condition_561`,
  `Nat.not_agohGiuga_condition_30`: concrete positive and separation witnesses.

## References

- G. Giuga, *Su una presumibile proprietà caratteristica dei numeri primi*,
  *Ist. Lombardo Sci. Lett. Rend. Cl. Sci. Mat. Nat.* (3) **14**(83) (1950), 511–528.
- T. Agoh, *On Giuga's conjecture*, *Manuscripta Math.* **87** (1995), 501–510.
- D. Borwein, J. M. Borwein, P. B. Borwein, and R. Girgensohn, *Giuga's conjecture on
  primality*, *Amer. Math. Monthly* **103** (1996), 40–50.
-/

public section

namespace Nat

section CarmichaelBernoulli

/-- Every Carmichael number `n` divides the denominator of the Bernoulli number `B_{n - 1}`. -/
theorem IsCarmichael.dvd_den_bernoulli {n : ℕ} (h : n.IsCarmichael) :
    n ∣ (bernoulli (n - 1)).den := by
  obtain ⟨k, hk_eq⟩ : ∃ k, n - 1 = 2 * k := by
    obtain ⟨k, hk⟩ := h.odd
    exact ⟨k, by omega⟩
  have hk : 1 ≤ k := by have := h.two_lt; omega
  rw [hk_eq]
  refine (Nat.factorization_prime_le_iff_dvd h.neZero.out (bernoulli (2 * k)).den_nz).mp
    fun p hp ↦ ?_
  by_cases hpn : p ∣ n
  · have hfn : n.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree h.squarefree hp hpn
    have hpk : p - 1 ∣ 2 * k := hk_eq ▸ h.prime_sub_one_dvd hp hpn
    have hpd : p ∣ (bernoulli (2 * k)).den :=
      (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mpr hpk
    have hfd : 1 ≤ (bernoulli (2 * k)).den.factorization p :=
      hp.factorization_pos_of_dvd (bernoulli (2 * k)).den_nz hpd
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
    exact Nat.zero_le _

end CarmichaelBernoulli

section GiugaNumbers

/-- A natural number `n` is a **Giuga number** if it is composite (`1 < n` and `¬ n.Prime`) and
every prime divisor `p` of `n` divides `n / p - 1`. -/
@[expose] def IsGiuga (n : ℕ) : Prop :=
  1 < n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1

/-- Definitional equality for `Nat.IsGiuga`. -/
theorem isGiuga_def (n : ℕ) :
    IsGiuga n = (1 < n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1) :=
  rfl

/-- Unfolding characterization of `Nat.IsGiuga`. -/
@[simp, grind =]
theorem isGiuga_iff {n : ℕ} :
    n.IsGiuga ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 :=
  Iff.rfl

/-- Every Giuga number satisfies `1 < n`. -/
theorem IsGiuga.one_lt {n : ℕ} (h : n.IsGiuga) : 1 < n := h.1

/-- Every Giuga number is composite (`¬ n.Prime`). -/
theorem IsGiuga.not_prime {n : ℕ} (h : n.IsGiuga) : ¬ n.Prime := h.2.1

/-- Every prime divisor `p` of a Giuga number `n` divides `n / p - 1`. -/
theorem IsGiuga.dvd_div_sub_one {n p : ℕ} (h : n.IsGiuga) (hp : p.Prime) (hpn : p ∣ n) :
    p ∣ n / p - 1 :=
  h.2.2 p hp hpn

/-- Every Giuga number is positive. -/
theorem IsGiuga.pos {n : ℕ} (h : n.IsGiuga) : 0 < n :=
  Nat.zero_lt_of_lt h.one_lt

/-- Every Giuga number is nonzero. -/
theorem IsGiuga.neZero {n : ℕ} (h : n.IsGiuga) : NeZero n :=
  ⟨h.pos.ne'⟩

/-- `0` is not a Giuga number. -/
theorem not_isGiuga_zero : ¬ IsGiuga 0 :=
  fun h ↦ by have := h.one_lt; omega

/-- `1` is not a Giuga number. -/
theorem not_isGiuga_one : ¬ IsGiuga 1 :=
  fun h ↦ by have := h.one_lt; omega

/-- No prime number is a Giuga number. -/
theorem Prime.not_isGiuga {n : ℕ} (hn : n.Prime) : ¬ n.IsGiuga :=
  fun h ↦ h.not_prime hn

/-- Three-way equivalence of the Giuga divisibility condition for a prime `p ∣ n` ($n \neq 0$):
`p ∣ n / p - 1`, `p ^ 2 ∣ n - p`, and `n ≡ p [MOD p ^ 2]`. -/
theorem dvd_div_sub_one_tfae {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hn : n ≠ 0) :
    [p ∣ n / p - 1, p ^ 2 ∣ n - p, n ≡ p [MOD p ^ 2]].TFAE := by
  tfae_have 1 ↔ 2 := by
    have hmul : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
    have hsub : n - p = p * (n / p - 1) := by
      conv_lhs => rw [hmul]
      rw [Nat.mul_sub_one]
    rw [hsub, sq, Nat.mul_dvd_mul_iff_left hp.pos]
  tfae_have 2 ↔ 3 := by
    have hle : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hpn
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hle]
  tfae_finish

/-- Every Giuga number is squarefree. -/
theorem IsGiuga.squarefree {n : ℕ} (h : n.IsGiuga) : Squarefree n := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ ?_
  have hpn : p ∣ n := dvd_trans (dvd_mul_left p p) hpp
  have hp_div : p ∣ n / p := Nat.dvd_div_of_mul_dvd hpp
  have hp_sub : p ∣ n / p - 1 := h.dvd_div_sub_one hp hpn
  have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd h.pos hpn) hp.pos
  have h1 : p ∣ 1 := by
    have hd := Nat.dvd_sub hp_div hp_sub
    rwa [Nat.sub_sub_self h1_le] at hd
  exact hp.not_dvd_one h1

private lemma dvd_int_of_squarefree_forall_primeFactors {n : ℕ} (hsq : Squarefree n) {Z : ℤ}
    (hZ : ∀ p ∈ n.primeFactors, (p : ℤ) ∣ Z) : (n : ℤ) ∣ Z := by
  have hn : n = ∏ p ∈ n.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  rw [hn, Int.ofNat_dvd_left]
  have hnat : ∀ p ∈ n.primeFactors, p ∣ Z.natAbs :=
    fun p hp ↦ Int.ofNat_dvd_left.mp (hZ p hp)
  have hprod : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime ∧ p ∣ Z.natAbs) → ∏ p ∈ s, p ∣ Z.natAbs := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hs
      rw [Finset.prod_insert ha]
      have haP : a.Prime := (hs a (Finset.mem_insert_self a s)).1
      have haZ : a ∣ Z.natAbs := (hs a (Finset.mem_insert_self a s)).2
      have hsZ : ∏ p ∈ s, p ∣ Z.natAbs :=
        ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)
      have hcop : a.Coprime (∏ p ∈ s, p) := by
        refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hpP : p.Prime := (hs p (Finset.mem_insert_of_mem hp)).1
        exact (Nat.coprime_primes haP hpP).mpr fun heq ↦ ha (heq ▸ hp)
      exact hcop.mul_dvd_of_dvd_of_dvd haZ hsZ
  exact hprod n.primeFactors fun p hp ↦ ⟨Nat.prime_of_mem_primeFactors hp, hnat p hp⟩

private lemma prime_dvd_sum_erase_div {n p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    (p : ℤ) ∣ ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ℤ) := by
  refine Finset.dvd_sum fun q hq ↦ ?_
  have hq_mem := Finset.mem_of_mem_erase hq
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  have hqn := Nat.dvd_of_mem_primeFactors hq_mem
  have hpq : p.Coprime q :=
    (Nat.coprime_primes hp hq_prime).mpr (Finset.ne_of_mem_erase hq).symm
  have hmul_dvd : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
  exact Int.natCast_dvd_natCast.mpr (hpq.dvd_of_dvd_mul_left hmul_dvd)

private lemma mul_sum_inv_sub_inv {n : ℕ} (hn0 : n ≠ 0) :
    (n : ℚ) * (∑ q ∈ n.primeFactors, (1 : ℚ) / q - (1 : ℚ) / n) =
      ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℚ) - 1 := by
  have hn_q_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  rw [mul_sub, Finset.mul_sum, mul_one_div_cancel hn_q_ne]
  congr 1
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq_prime := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  rw [mul_one_div, Nat.cast_div hqn (Nat.cast_ne_zero.mpr hq_prime.ne_zero)]

/-- Reciprocal-sum characterization of Giuga numbers: `n` is a Giuga number if and only if
`1 < n`, `¬ n.Prime`, and `∑ p ∈ n.primeFactors, (1 : ℚ) / p - (1 : ℚ) / n ∈ Set.range Int.cast`. -/
theorem isGiuga_iff_sum_inv {n : ℕ} :
    n.IsGiuga ↔
      1 < n ∧ ¬ n.Prime ∧
        (∑ p ∈ n.primeFactors, (1 : ℚ) / p - (1 : ℚ) / n ∈ Set.range Int.cast) := by
  rw [isGiuga_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun hnp ↦ ?_
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have hn_q_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
  constructor
  · intro hfor
    have hsq : Squarefree n := IsGiuga.squarefree ⟨h1, hnp, hfor⟩
    let Z : ℤ := (∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ)) - 1
    have hZ_dvd : (n : ℤ) ∣ Z := by
      refine dvd_int_of_squarefree_forall_primeFactors hsq fun p hp_mem ↦ ?_
      have hp := Nat.prime_of_mem_primeFactors hp_mem
      have hpn := Nat.dvd_of_mem_primeFactors hp_mem
      have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hnpos hpn) hp.pos
      have hsum_er : ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ) =
          ((n / p : ℕ) : ℤ) + ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ℤ) :=
        (Finset.add_sum_erase n.primeFactors (fun q ↦ ((n / q : ℕ) : ℤ)) hp_mem).symm
      have hZ_eq : Z = (∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ)) - 1 := rfl
      have hsplit : Z = ((n / p - 1 : ℕ) : ℤ) +
          ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ℤ) := by
        rw [hZ_eq, hsum_er, Nat.cast_sub h1_le, Nat.cast_one]
        ring
      rw [hsplit]
      exact dvd_add (Int.natCast_dvd_natCast.mpr (hfor p hp hpn))
        (prime_dvd_sum_erase_div hp hpn)
    obtain ⟨m, hm⟩ := hZ_dvd
    refine ⟨m, ?_⟩
    have hm_q : (m : ℚ) * (n : ℚ) = ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℚ) - 1 := by
      have hm' : (m : ℤ) * (n : ℤ) = (∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ)) - 1 := by
        rw [mul_comm]; exact hm.symm
      exact_mod_cast hm'
    have hmul_n := mul_sum_inv_sub_inv hn0
    have heq : (n : ℚ) * (∑ q ∈ n.primeFactors, (1 : ℚ) / q - (1 : ℚ) / n) =
        (n : ℚ) * (m : ℚ) := by
      rw [hmul_n, ← hm_q, mul_comm]
    exact (mul_left_cancel₀ hn_q_ne heq).symm
  · rintro ⟨m, hm⟩
    have hmul_q : ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℚ) - 1 = (m : ℚ) * (n : ℚ) := by
      calc ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℚ) - 1
          = (n : ℚ) * (∑ q ∈ n.primeFactors, (1 : ℚ) / q - (1 : ℚ) / n) :=
            (mul_sum_inv_sub_inv hn0).symm
        _ = (n : ℚ) * (m : ℚ) := by rw [hm]
        _ = (m : ℚ) * (n : ℚ) := by ring
    have hmul_z : (∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ)) - 1 = m * (n : ℤ) := by
      exact_mod_cast hmul_q
    intro p hp hpn
    have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn0⟩
    have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hnpos hpn) hp.pos
    have hsum_er : ∑ q ∈ n.primeFactors, ((n / q : ℕ) : ℤ) =
        ((n / p : ℕ) : ℤ) + ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ℤ) :=
      (Finset.add_sum_erase n.primeFactors (fun q ↦ ((n / q : ℕ) : ℤ)) hp_mem).symm
    have hsub_eq : ((n / p - 1 : ℕ) : ℤ) =
        m * (n : ℤ) - ∑ q ∈ n.primeFactors.erase p, ((n / q : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1_le, Nat.cast_one]
      linarith
    rw [← Int.natCast_dvd_natCast, hsub_eq]
    have h1 : (p : ℤ) ∣ m * (n : ℤ) := dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) m
    exact Int.dvd_sub h1 (prime_dvd_sum_erase_div hp hpn)

private lemma isGiuga_iff_primeFactors {n : ℕ} :
    n.IsGiuga ↔ 1 < n ∧ ¬ n.Prime ∧ ∀ p ∈ n.primeFactors, p ∣ n / p - 1 := by
  rw [isGiuga_iff]
  refine and_congr_right fun h1 ↦ and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp hpn ↦ ?_⟩
  · exact h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · exact h p (Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩)

/-- `30` is a Giuga number (`30 = 2 · 3 · 5`). -/
theorem isGiuga_30 : IsGiuga 30 := by
  rw [isGiuga_iff_primeFactors]
  have hpf : (30 : ℕ).primeFactors = {2, 3, 5} := by
    have h30 : (30 : ℕ) = 2 * (3 * 5) := by norm_num
    rw [h30, Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 * 5 : ℕ) ≠ 0),
      Nat.primeFactors_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (5 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 5).primeFactors]
    rfl
  have hnp : ¬ Nat.Prime 30 := by
    rw [show (30 : ℕ) = 2 * 15 by norm_num]
    exact Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) (by decide : (15 : ℕ) ≠ 1)
  refine ⟨by decide, hnp, ?_⟩
  rw [hpf]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> decide

/-- `858` is a Giuga number (`858 = 2 · 3 · 11 · 13`). -/
theorem isGiuga_858 : IsGiuga 858 := by
  rw [isGiuga_iff_primeFactors]
  have hpf : (858 : ℕ).primeFactors = {2, 3, 11, 13} := by
    have h858 : (858 : ℕ) = 2 * (3 * (11 * 13)) := by norm_num
    rw [h858,
      Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) (by decide : (3 * (11 * 13) : ℕ) ≠ 0),
      Nat.primeFactors_mul (by decide : (3 : ℕ) ≠ 0) (by decide : (11 * 13 : ℕ) ≠ 0),
      Nat.primeFactors_mul (by decide : (11 : ℕ) ≠ 0) (by decide : (13 : ℕ) ≠ 0),
      (by decide : Nat.Prime 2).primeFactors, (by decide : Nat.Prime 3).primeFactors,
      (by decide : Nat.Prime 11).primeFactors, (by decide : Nat.Prime 13).primeFactors]
    rfl
  have hnp : ¬ Nat.Prime 858 := by
    rw [show (858 : ℕ) = 2 * 429 by norm_num]
    exact Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) (by decide : (429 : ℕ) ≠ 1)
  refine ⟨by decide, hnp, ?_⟩
  rw [hpf]
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> norm_num

/-- `561` is not a Giuga number (`11 ∤ 561 / 11 - 1 = 50`). -/
theorem not_isGiuga_561 : ¬ IsGiuga 561 := fun h ↦ by
  have hdvd := h.dvd_div_sub_one (by decide : Nat.Prime 11) (by decide : 11 ∣ 561)
  norm_num at hdvd

/-- `30` is not a Carmichael number (since `30` is even). -/
theorem not_isCarmichael_30 : ¬ IsCarmichael 30 :=
  not_isCarmichael_of_even (by decide)

end GiugaNumbers

section AgohGiuga

/-- The **Agoh–Giuga conjecture** (G. Giuga, 1950; T. Agoh, 1995; D. Borwein, J. M. Borwein,
P. B. Borwein, and R. Girgensohn, *Amer. Math. Monthly* 103 (1996), 40–50; open): for every
integer `n ≥ 2`, the congruence `n * B_{n - 1} ≡ -1 (mod n)` (stated in $\mathbb{Z}_{(n)}$ as
existence of a rational `r` with `r.den.Coprime n` and
`(n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r`) holds if and only if `n` is prime. -/
@[expose] def AgohGiugaConjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ((∃ r : ℚ, r.den.Coprime n ∧ (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r) ↔ n.Prime)

/-- Definitional equality for `Nat.AgohGiugaConjecture`. -/
theorem agohGiugaConjecture_def :
    AgohGiugaConjecture =
      (∀ n : ℕ, 2 ≤ n →
        ((∃ r : ℚ, r.den.Coprime n ∧ (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r) ↔
          n.Prime)) :=
  rfl

/-- Unfolding characterization of `Nat.AgohGiugaConjecture`. -/
@[simp, grind =]
theorem agohGiugaConjecture_iff :
    AgohGiugaConjecture ↔
      ∀ n : ℕ, 2 ≤ n →
        ((∃ r : ℚ, r.den.Coprime n ∧ (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r) ↔
          n.Prime) :=
  Iff.rfl

private lemma exists_rat_agohGiuga_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ r : ℚ, r.den.Coprime n ∧ (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r) ↔
      (bernoulli (n - 1) + (1 : ℚ) / n).den.Coprime n := by
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · rintro ⟨r, hcop, hr⟩
    have heq : r = bernoulli (n - 1) + (1 : ℚ) / n := by
      apply mul_left_cancel₀ hn_ne
      rw [← hr]
      field_simp [hn_ne]
    rwa [← heq]
  · intro hcop
    refine ⟨bernoulli (n - 1) + (1 : ℚ) / n, hcop, ?_⟩
    field_simp [hn_ne]

private lemma prime_dvd_den_div_of_not_dvd_num {p : ℕ} (hp : p.Prime) {a : ℤ} {b : ℕ}
    (hb : b ≠ 0) (ha : ¬ (p : ℤ) ∣ a) (hpb : p ∣ b) : p ∣ ((a : ℚ) / (b : ℚ)).den := by
  set q : ℚ := (a : ℚ) / (b : ℚ)
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hq : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := Rat.num_div_den q
  have hcross_q : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) :=
    (div_eq_div_iff hden_ne hb_ne).mp hq
  have hcross_z : q.num * (b : ℤ) = a * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hp_dvd : (p : ℤ) ∣ a * (q.den : ℤ) := by
    rw [← hcross_z]
    exact dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpb) q.num
  have hp_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hp_int.dvd_or_dvd hp_dvd with hpa | hpq
  · exact absurd hpa ha
  · exact Int.natCast_dvd_natCast.mp hpq

private lemma agohGiuga_odd_step {n k m : ℕ} (hk : 1 ≤ k)
    (hden : (bernoulli (2 * k)).den = n * m) (hnm : n.Coprime m)
    {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) :
    (p : ℤ) ∣ (bernoulli (2 * k)).num + (m : ℤ) ↔ p ∣ n / p - 1 := by
  -- Step 1: Isolate `p` in the von Staudt–Clausen reciprocal prime sum `S = S' ∪ {p}`.
  let S := (Finset.range (2 * k + 2)).filter fun q ↦ q.Prime ∧ q - 1 ∣ 2 * k
  have hpk : p - 1 ∣ 2 * k :=
    (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mp (hden ▸ dvd_mul_of_dvd_left hpn m)
  have hp_le : p < 2 * k + 2 := by
    have := Nat.le_of_dvd (by omega) hpk
    have := hp.two_le
    omega
  have hp_mem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_le, hp, hpk⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  let S' := S.erase p
  let Q : ℕ := ∏ q ∈ S', q
  have hp_ndvd_Q : ¬ p ∣ Q := fun hd ↦ by
    obtain ⟨q, hq_mem, hqp⟩ := hp.prime.exists_mem_finset_dvd hd
    have hq_prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq_mem)).2.1
    exact (Finset.ne_of_mem_erase hq_mem) ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hqp).symm
  have hS'_sum : ∃ U : ℤ, (Q : ℚ) * ∑ q ∈ S', (1 : ℚ) / q = (U : ℚ) := by
    refine ⟨∑ q ∈ S', ((Q / q : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
    have hqQ : q ∣ Q := Finset.dvd_prod_of_mem _ hq
    rw [Int.cast_natCast, Nat.cast_div hqQ hq_ne, mul_one_div]
  obtain ⟨U, hU⟩ := hS'_sum
  -- Step 2: Clear denominators by `n * m * Q` to show `p ∣ B_{2k}.num + (n / p) * m`.
  have hsplit : ∑ q ∈ S, (1 : ℚ) / q = (1 : ℚ) / p + ∑ q ∈ S', (1 : ℚ) / q :=
    (Finset.add_sum_erase S (fun q ↦ (1 : ℚ) / q) hp_mem).symm
  have hB_eq : bernoulli (2 * k) = ((bernoulli (2 * k)).num : ℚ) / ((n * m : ℕ) : ℚ) := by
    rw [← hden, Rat.num_div_den]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun hn0 ↦ by simp [hn0] at hden)
  have hm_ne : m ≠ 0 := fun hm0 ↦ by simp [hm0] at hden
  have hmul_q : ((n * m * Q : ℕ) : ℚ) * (bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q) =
      ((n * m * Q : ℕ) : ℚ) * (z : ℚ) := by rw [hz]
  have hnm_ne : ((n * m : ℕ) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero hn_pos.ne' hm_ne)
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hn_fac : n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
  have hn_q_fac : (n : ℚ) = (p : ℚ) * ((n / p : ℕ) : ℚ) := by exact_mod_cast hn_fac
  have ht1 : ((n * m * Q : ℕ) : ℚ) * bernoulli (2 * k) =
      ((bernoulli (2 * k)).num : ℚ) * (Q : ℚ) := by
    conv_lhs => rhs; rw [hB_eq]
    rw [Nat.cast_mul (n * m) Q]
    field_simp [hnm_ne]
  have ht2 : ((n * m * Q : ℕ) : ℚ) * ((1 : ℚ) / p) =
      ((n / p * m : ℕ) : ℚ) * (Q : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hn_q_fac]
    field_simp [hp_ne]
  have ht3 : ((n * m * Q : ℕ) : ℚ) * ∑ q ∈ S', (1 : ℚ) / q =
      (p : ℚ) * ((n / p * m : ℕ) : ℚ) * (U : ℚ) := by
    have hfac_q : ((n * m * Q : ℕ) : ℚ) = (p : ℚ) * ((n / p * m : ℕ) : ℚ) * (Q : ℚ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hn_q_fac]
      ring
    rw [hfac_q, mul_assoc, hU]
  have hmul_lhs : ((n * m * Q : ℕ) : ℚ) * (bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q) =
      ((((bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ)) * (Q : ℤ) +
        (p : ℤ) * ((n / p * m : ℕ) : ℤ) * U : ℤ) : ℚ) := by
    rw [hsplit, mul_add, mul_add, ht1, ht2, ht3]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    ring
  have hmul_rhs : ((n * m * Q : ℕ) : ℚ) * (z : ℚ) =
      (((p : ℤ) * (((n / p * m * Q : ℕ) : ℤ) * z) : ℤ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, hn_q_fac]
    simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    ring
  rw [hmul_lhs, hmul_rhs] at hmul_q
  have hmul_z : ((bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ)) * (Q : ℤ) +
      (p : ℤ) * ((n / p * m : ℕ) : ℤ) * U =
      (p : ℤ) * (((n / p * m * Q : ℕ) : ℤ) * z) := by
    exact_mod_cast hmul_q
  have hp_dvd_prod : (p : ℤ) ∣ ((bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ)) * (Q : ℤ) := by
    refine ⟨((n / p * m * Q : ℕ) : ℤ) * z - ((n / p * m : ℕ) : ℤ) * U, ?_⟩
    linarith
  have hp_int : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd_sum : (p : ℤ) ∣ (bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ) :=
    (hp_int.dvd_or_dvd hp_dvd_prod).resolve_right fun hQ ↦
      hp_ndvd_Q (Int.natCast_dvd_natCast.mp hQ)
  -- Step 3: Subtract `B_{2k}.num + m` and cancel the coprime factor `m`.
  have h1_le : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn_pos hpn) hp.pos
  have hdiff : (bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ) -
      ((bernoulli (2 * k)).num + (m : ℤ)) =
      ((n / p - 1 : ℕ) : ℤ) * (m : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_one]
    ring
  have hp_cop_m : IsCoprime (p : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (hnm.coprime_dvd_left hpn)
  constructor
  · intro hBm
    have hprod : (p : ℤ) ∣ ((n / p - 1 : ℕ) : ℤ) * (m : ℤ) := by
      rw [← hdiff]
      exact Int.dvd_sub hp_dvd_sum hBm
    exact Int.natCast_dvd_natCast.mp (hp_cop_m.dvd_of_dvd_mul_right hprod)
  · intro hdiv
    have hprod : (p : ℤ) ∣ ((n / p - 1 : ℕ) : ℤ) * (m : ℤ) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdiv) _
    have hd := Int.dvd_sub hp_dvd_sum hprod
    have heq_sub : (bernoulli (2 * k)).num + ((n / p * m : ℕ) : ℤ) -
        ((n / p - 1 : ℕ) : ℤ) * (m : ℤ) = (bernoulli (2 * k)).num + (m : ℤ) := by
      rw [Nat.cast_mul, Nat.cast_sub h1_le, Nat.cast_one]
      ring
    rwa [heq_sub] at hd

private lemma agohGiuga_condition_odd_mp {n k : ℕ} (hk : 1 ≤ k) (hn_sub : n - 1 = 2 * k)
    (hcop : (bernoulli (2 * k) + (1 : ℚ) / n).den.Coprime n) :
    n.Prime ∨ (n.IsCarmichael ∧ n.IsGiuga) := by
  have h2lt : 2 < n := by omega
  set B := bernoulli (2 * k)
  have hB_sq : Squarefree B.den := Bernoulli.squarefree_den_bernoulli_two_mul k
  -- Step 1: Every prime `p ∣ n` satisfies `p - 1 ∣ 2 * k` and hence `p ∣ B.den`.
  have hpk_all : ∀ p : ℕ, p.Prime → p ∣ n → p - 1 ∣ 2 * k := by
    intro p hp hpn
    by_contra hnot
    have hp_ndvd : ¬ p ∣ B.den :=
      mt (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mp hnot
    have hsum : B + (1 : ℚ) / n =
        ((B.num * (n : ℤ) + (B.den : ℤ) : ℤ) : ℚ) / ((B.den * n : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den B]
      have hBden_ne : (B.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr B.den_nz
      have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp [hBden_ne, hn_ne]
    have hndvd_num : ¬ (p : ℤ) ∣ B.num * (n : ℤ) + (B.den : ℤ) := fun hd ↦ by
      have hp_mul : (p : ℤ) ∣ B.num * (n : ℤ) :=
        dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpn) B.num
      have h1 : (p : ℤ) ∣ (B.den : ℤ) := by
        have hd_sub := Int.dvd_sub hd hp_mul
        simpa using hd_sub
      exact hp_ndvd (Int.natCast_dvd_natCast.mp h1)
    have hp_den : p ∣ (B + (1 : ℚ) / n).den := by
      rw [hsum]
      exact prime_dvd_den_div_of_not_dvd_num hp (mul_ne_zero B.den_nz (by omega))
        hndvd_num (dvd_mul_of_dvd_right hpn _)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_den hpn hcop
  -- Step 2: Deduce `Squarefree n` from squarefreeness of `B.den`, so `n ∣ B.den`.
  have hsq_n : Squarefree n := by
    refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp ↦ ?_
    have hpn : p ∣ n := dvd_trans (dvd_mul_left p p) hpp
    have hp_den : p ∣ B.den :=
      (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mpr (hpk_all p hp hpn)
    have hp2_ndvd : ¬ p ^ 2 ∣ B.den := by
      intro h2
      rw [sq] at h2
      exact Nat.squarefree_iff_prime_squarefree.mp hB_sq p hp h2
    obtain ⟨d', hd'⟩ := hp_den
    have hp_ndvd_d' : ¬ p ∣ d' := fun h ↦ hp2_ndvd (by
      rw [hd', sq]
      exact mul_dvd_mul_left p h)
    have hd'_ne : d' ≠ 0 := fun h0 ↦ by simp [h0] at hd'
    obtain ⟨m', hm'⟩ := hpp
    have hm'_ne : m' ≠ 0 := fun h0 ↦ by simp [h0] at hm'; omega
    have hn_eq : n = p * p * m' := hm'
    have hsum : B + (1 : ℚ) / n =
        ((B.num * ((p * m' : ℕ) : ℤ) + (d' : ℤ) : ℤ) : ℚ) /
          ((p * p * d' * m' : ℕ) : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den B, hd', hn_eq]
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hd'_q : (d' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_ne
      have hm'_q : (m' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm'_ne
      push_cast
      field_simp [hp_ne, hd'_q, hm'_q]
    have hndvd_num : ¬ (p : ℤ) ∣ B.num * ((p * m' : ℕ) : ℤ) + (d' : ℤ) := fun hd ↦ by
      have hp_pm : (p : ℤ) ∣ ((p * m' : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_right p m')
      have hp_mul : (p : ℤ) ∣ B.num * ((p * m' : ℕ) : ℤ) :=
        dvd_mul_of_dvd_right hp_pm B.num
      have h1 : (p : ℤ) ∣ (d' : ℤ) := by
        have hd_sub := Int.dvd_sub hd hp_mul
        simpa using hd_sub
      exact hp_ndvd_d' (Int.natCast_dvd_natCast.mp h1)
    have hp_den_r : p ∣ (B + (1 : ℚ) / n).den := by
      rw [hsum]
      refine prime_dvd_den_div_of_not_dvd_num hp
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) hd'_ne) hm'_ne)
        hndvd_num ?_
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right p p) d') m'
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_den_r hpn hcop
  have hn_dvd_B : n ∣ B.den := by
    refine (Nat.factorization_prime_le_iff_dvd (by omega) B.den_nz).mp fun p hp ↦ ?_
    by_cases hpn : p ∣ n
    · have hfn := Nat.factorization_eq_one_of_squarefree hsq_n hp hpn
      have hpd := (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mpr (hpk_all p hp hpn)
      have hfd := hp.factorization_pos_of_dvd B.den_nz hpd
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  -- Step 3: Factor `B.den = n * m` and extract the Giuga condition via `agohGiuga_odd_step`.
  obtain ⟨m, hden_eq⟩ := hn_dvd_B
  have hnm : n.Coprime m := Nat.coprime_of_squarefree_mul (hden_eq ▸ hB_sq)
  have hm_ne : m ≠ 0 := fun hm0 ↦ by simp [hm0] at hden_eq
  have hsum : B + (1 : ℚ) / n =
      ((B.num + (m : ℤ) : ℤ) : ℚ) / ((n * m : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den B, hden_eq]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    push_cast
    field_simp [hn_ne, hm_q]
  have hp_dvd_Bm : ∀ p : ℕ, p.Prime → p ∣ n → (p : ℤ) ∣ B.num + (m : ℤ) := by
    intro p hp hpn
    by_contra hnot
    have hp_den : p ∣ (B + (1 : ℚ) / n).den := by
      rw [hsum]
      exact prime_dvd_den_div_of_not_dvd_num hp (mul_ne_zero (by omega) hm_ne) hnot
        (dvd_mul_of_dvd_left hpn m)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hp_den hpn hcop
  have hgiuga_cond : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 := fun p hp hpn ↦
    (agohGiuga_odd_step hk hden_eq hnm hp hpn).mp (hp_dvd_Bm p hp hpn)
  by_cases hp_n : n.Prime
  · exact Or.inl hp_n
  · refine Or.inr ⟨?_, ⟨by omega, hp_n, hgiuga_cond⟩⟩
    exact isCarmichael_iff_korselt.mpr ⟨h2lt, hp_n, hsq_n, fun p hp hpn ↦
      hn_sub ▸ hpk_all p hp hpn⟩

private lemma agohGiuga_condition_odd_mpr {n k : ℕ} (hk : 1 ≤ k) (hn_sub : n - 1 = 2 * k)
    (hdisj : n.Prime ∨ (n.IsCarmichael ∧ n.IsGiuga)) :
    (bernoulli (2 * k) + (1 : ℚ) / n).den.Coprime n := by
  set B := bernoulli (2 * k)
  have hB_sq : Squarefree B.den := Bernoulli.squarefree_den_bernoulli_two_mul k
  have hsq_n : Squarefree n := by
    rcases hdisj with hp | ⟨hc, _⟩
    · exact hp.squarefree
    · exact hc.squarefree
  have hn_dvd_B : n ∣ B.den := by
    rcases hdisj with hp | ⟨hc, _⟩
    · exact (Bernoulli.prime_dvd_den_bernoulli_two_mul_iff hp hk).mpr (by rw [← hn_sub])
    · simpa [hn_sub] using hc.dvd_den_bernoulli
  obtain ⟨m, hden_eq⟩ := hn_dvd_B
  have hnm : n.Coprime m := Nat.coprime_of_squarefree_mul (hden_eq ▸ hB_sq)
  have hm_ne : m ≠ 0 := fun hm0 ↦ by simp [hm0] at hden_eq
  have hgiuga_cond : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ n / p - 1 := by
    rcases hdisj with hp | ⟨_, hg⟩
    · intro p hp' hpn
      obtain rfl : p = n := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hpn
      simp [Nat.div_self hp.pos]
    · exact fun p hp hpn ↦ hg.dvd_div_sub_one hp hpn
  have hz_dvd : (n : ℤ) ∣ B.num + (m : ℤ) := by
    refine dvd_int_of_squarefree_forall_primeFactors hsq_n fun p hp_mem ↦ ?_
    have hp := Nat.prime_of_mem_primeFactors hp_mem
    have hpn := Nat.dvd_of_mem_primeFactors hp_mem
    exact (agohGiuga_odd_step hk hden_eq hnm hp hpn).mpr (hgiuga_cond p hp hpn)
  obtain ⟨t, ht⟩ := hz_dvd
  have heq : B + (1 : ℚ) / n = (t : ℚ) / (m : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den B, hden_eq]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm_q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
    have ht_q : (B.num : ℚ) + (m : ℚ) = (n : ℚ) * (t : ℚ) := by exact_mod_cast ht
    calc (B.num : ℚ) / ((n * m : ℕ) : ℚ) + (1 : ℚ) / n
        = ((B.num : ℚ) + (m : ℚ)) / ((n : ℚ) * (m : ℚ)) := by
          rw [Nat.cast_mul]; field_simp [hn_ne, hm_q]
      _ = ((n : ℚ) * (t : ℚ)) / ((n : ℚ) * (m : ℚ)) := by rw [ht_q]
      _ = (t : ℚ) / (m : ℚ) := by field_simp [hn_ne, hm_q]
  have hden_dvd_m : (B + (1 : ℚ) / n).den ∣ m := by
    rw [heq, ← Int.cast_natCast m, ← Rat.divInt_eq_div]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd t (m : ℤ))
  exact (hnm.coprime_dvd_right hden_dvd_m).symm

/-- Exact characterization of the Agoh–Giuga Bernoulli congruence at any `n ≥ 2`: it holds if
and only if `n` is prime or simultaneously Carmichael and Giuga. -/
theorem agohGiuga_condition_iff {n : ℕ} (hn : 2 ≤ n) :
    (∃ r : ℚ, r.den.Coprime n ∧ (n : ℚ) * bernoulli (n - 1) + 1 = (n : ℚ) * r) ↔
      n.Prime ∨ (n.IsCarmichael ∧ n.IsGiuga) := by
  rw [exists_rat_agohGiuga_iff hn]
  rcases eq_or_ne n 2 with rfl | hn2
  · have hr0 : bernoulli (2 - 1) + (1 : ℚ) / ((2 : ℕ) : ℚ) = 0 := by norm_num
    rw [hr0]
    simp [Nat.prime_two]
  have h2lt : 2 < n := by omega
  rcases Nat.even_or_odd n with heven | hodd
  · have hodd_sub : Odd (n - 1) := by
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have h1_lt_sub : 1 < n - 1 := by
      obtain ⟨k, hk⟩ := heven
      omega
    have hB0 : bernoulli (n - 1) = 0 := bernoulli_eq_zero_of_odd hodd_sub h1_lt_sub
    have hden : (bernoulli (n - 1) + (1 : ℚ) / n).den = n := by
      rw [hB0, zero_add, one_div, Rat.inv_natCast_den_of_pos (by omega)]
    have hlhs : ¬ (bernoulli (n - 1) + (1 : ℚ) / n).den.Coprime n := by
      rw [hden, Nat.coprime_self]
      omega
    have hnp : ¬ n.Prime := fun hp ↦ by
      have hmod1 : n % 2 = 1 := hp.eq_two_or_odd.resolve_left hn2
      have hmod0 : n % 2 = 0 := Nat.even_iff.mp heven
      omega
    have hnc : ¬ n.IsCarmichael := not_isCarmichael_of_even heven
    exact ⟨fun hc ↦ absurd hc hlhs,
      fun h ↦ h.elim (fun hp ↦ absurd hp hnp) (fun hcg ↦ absurd hcg.1 hnc)⟩
  · obtain ⟨k, hk_half⟩ := hodd
    have hk : 1 ≤ k := by omega
    have hn_sub : n - 1 = 2 * k := by omega
    rw [hn_sub]
    exact ⟨agohGiuga_condition_odd_mp hk hn_sub, agohGiuga_condition_odd_mpr hk hn_sub⟩

/-- The Agoh–Giuga conjecture holds if and only if no natural number is simultaneously a
Carmichael number and a Giuga number. -/
theorem agohGiugaConjecture_iff_not_exists_isCarmichael_isGiuga :
    AgohGiugaConjecture ↔ ¬ ∃ n : ℕ, n.IsCarmichael ∧ n.IsGiuga := by
  rw [agohGiugaConjecture_iff]
  constructor
  · rintro h ⟨n, hc, hg⟩
    have h2 : 2 ≤ n := by have := hc.two_lt; omega
    have hcond := (agohGiuga_condition_iff h2).mpr (Or.inr ⟨hc, hg⟩)
    exact hc.not_prime ((h n h2).mp hcond)
  · intro hnot n hn
    rw [agohGiuga_condition_iff hn]
    refine ⟨fun hdisj ↦ hdisj.elim id fun hcg ↦ False.elim (hnot ⟨n, hcg⟩), Or.inl⟩

/-- Positive Agoh–Giuga witness at the prime `n = 2`. -/
theorem agohGiuga_condition_two :
    ∃ r : ℚ, r.den.Coprime 2 ∧ (2 : ℚ) * bernoulli (2 - 1) + 1 = (2 : ℚ) * r :=
  ⟨0, by decide, by norm_num⟩

/-- Negative Agoh–Giuga witness at the even composite `n = 4`. -/
theorem not_agohGiuga_condition_four :
    ¬ ∃ r : ℚ, r.den.Coprime 4 ∧ (4 : ℚ) * bernoulli (4 - 1) + 1 = (4 : ℚ) * r := by
  intro h
  have hcond := (agohGiuga_condition_iff (n := 4) (by decide)).mp (by simpa using h)
  rcases hcond with hp | ⟨hc, _⟩
  · exact (by decide : ¬ Nat.Prime 4) hp
  · exact not_isCarmichael_of_even (by decide) hc

/-- Negative Agoh–Giuga witness at the Carmichael non-Giuga number `n = 561`. -/
theorem not_agohGiuga_condition_561 :
    ¬ ∃ r : ℚ, r.den.Coprime 561 ∧ (561 : ℚ) * bernoulli (561 - 1) + 1 = (561 : ℚ) * r := by
  intro h
  have hcond := (agohGiuga_condition_iff (n := 561) (by decide)).mp (by simpa using h)
  rcases hcond with hp | ⟨_, hg⟩
  · have h561 : ¬ Nat.Prime 561 := by
      rw [show (561 : ℕ) = 3 * 187 by norm_num]
      exact Nat.not_prime_mul (by decide : (3 : ℕ) ≠ 1) (by decide : (187 : ℕ) ≠ 1)
    exact h561 hp
  · exact not_isGiuga_561 hg

/-- Negative Agoh–Giuga witness at the Giuga non-Carmichael number `n = 30`. -/
theorem not_agohGiuga_condition_30 :
    ¬ ∃ r : ℚ, r.den.Coprime 30 ∧ (30 : ℚ) * bernoulli (30 - 1) + 1 = (30 : ℚ) * r := by
  intro h
  have hcond := (agohGiuga_condition_iff (n := 30) (by decide)).mp (by simpa using h)
  rcases hcond with hp | ⟨hc, _⟩
  · exact (by decide : ¬ Nat.Prime 30) hp
  · exact not_isCarmichael_30 hc

end AgohGiuga

end Nat

end
