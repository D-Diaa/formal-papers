/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.PrimeDivisorSum

/-!
# Squarefull Numbers, Squarefull–Squarefree Decomposition, and Prime Divisor Differences

This module develops the theory of squarefull (powerful) positive integers, the canonical
multiplicative decomposition $n = \mathrm{sf}(n)\,\mathrm{sfp}(n)$ into squarefull and squarefree
parts, and sharp structural bounds for the prime-divisor excess $B(n) - \beta(n)$:

1. **Squarefull integers (`Nat.IsSquarefull`)**: predicates and basic closure properties under
   coprime multiplication and prime powers $p^k$ ($k \ge 2$), together with the Golomb
   representation `Nat.exists_sq_mul_cube_of_isSquarefull` ($s = a^2 b^3$ for $a, b \ge 1$).
2. **Squarefull/squarefree decomposition (`Nat.squarefullPart`, `Nat.squarefreeCofactor`)**:
   exact coprime factorization $n = \mathrm{sf}(n)\,\mathrm{sfp}(n)$
   (`Nat.squarefullPart_mul_squarefreeCofactor`) and uniqueness
   (`Nat.eq_squarefullPart_and_squarefreeCofactor_of_mul_eq`).
3. **Excess $B(n) - \beta(n)$ and finiteness of squarefull fibres**: dependence solely on
   `Nat.squarefullPart`
   (`ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_squarefullPart`),
   value-set characterization (`N ≠ 1`), sharp quadratic bound $4\,(B(s) - \beta(s))^2 \le 9\,s$
   (`ArithmeticFunction.four_mul_sq_sumPrimeFactors_sub_le_of_isSquarefull`),
   exponential bound $s \le 3^{B(s) - \beta(s)}$
   (`ArithmeticFunction.le_three_pow_sumPrimeFactors_sub_of_isSquarefull`), and explicit
   finiteness of squarefull fibres `ArithmeticFunction.squarefullDiffFinset` and
   `ArithmeticFunction.finite_isSquarefull_sumPrimeFactors_sub_eq`.

## Main definitions

* `Nat.IsSquarefull`: predicate asserting `1 ≤ s` and `2 ≤ s.factorization p` for every prime
  factor `p ∈ s.primeFactors`.
* `Nat.squarefullPart`, `Nat.squarefreeCofactor`: canonical projections to the squarefull part
  $\mathrm{sf}(n)$ and unitary squarefree cofactor $\mathrm{sfp}(n)$.
* `ArithmeticFunction.squarefullDiffFinset`: finite set `{s ∈ Icc 1 (3 ^ N) | s.IsSquarefull ∧
  B(s) - β(s) = N}` realizing each squarefull fibre of $B - \beta$.

## Main results

* `Nat.isSquarefull_iff`, `Nat.isSquarefull_prime_pow_iff`, `Nat.IsSquarefull.four_le_of_ne_one`,
  `Nat.isSquarefull_mul_iff_of_coprime`, `Nat.isSquarefull_iff_exists_sq_mul_cube`: closure and
  $a^2 b^3$ characterization of squarefull integers.
* `Nat.squarefullPart_mul_squarefreeCofactor`, `Nat.isSquarefull_squarefullPart`,
  `Nat.squarefree_squarefreeCofactor`, `Nat.coprime_squarefullPart_squarefreeCofactor`,
  `Nat.eq_squarefullPart_and_squarefreeCofactor_of_mul_eq`: existence and uniqueness of the
  coprime squarefull–squarefree decomposition.
* `ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors`,
  `ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_squarefullPart`,
  `ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_mul_of_coprime`,
  `ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_zero_iff`,
  `ArithmeticFunction.sumPrimeFactors_sub_sumDistinctPrimeFactors_ne_one`,
  `ArithmeticFunction.exists_isSquarefull_sumPrimeFactors_sub_eq`: squarefull reduction,
  coprime additivity, and full image characterization (`N ≠ 1`) of $B(n) - \beta(n)$.
* `ArithmeticFunction.four_mul_sq_sumPrimeFactors_sub_le_of_isSquarefull`,
  `ArithmeticFunction.le_three_pow_sumPrimeFactors_sub_of_isSquarefull`,
  `ArithmeticFunction.mem_squarefullDiffFinset`,
  `ArithmeticFunction.finite_isSquarefull_sumPrimeFactors_sub_eq`: sharp quadratic and
  exponential upper bounds for squarefull integers and finiteness of fibres, together with
  explicit examples `Nat.isSquarefull_seventyTwo`, `ArithmeticFunction.squarefullDiffFinset_one`,
  `ArithmeticFunction.four_mem_squarefullDiffFinset_two`, and
  `ArithmeticFunction.four_mul_sq_sumPrimeFactors_sub_sixteen`.

## References

* K. Alladi and P. Erdős, *On an additive arithmetic function*, Pacific J. Math. **71** (1977),
  no. 2, 275–294, `doi:10.2140/pjm.1977.71.275`.
* S. W. Golomb, *Powerful Numbers*, Amer. Math. Monthly **77** (1970), no. 8, 848–852,
  `doi:10.1080/00029890.1970.11992598`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, 3rd ed., Grad. Stud.
  Math. **163**, American Mathematical Society, 2015, `doi:10.1090/gsm/163`.

## Tags

squarefull numbers, powerful numbers, prime divisor sum, Alladi–Erdős function, arithmetic function
-/

public section

open Finset
open scoped BigOperators

namespace Nat

section Squarefull

/-- A positive integer `s` is *squarefull* (or *powerful*) if `1 ≤ s` and every prime factor of
`s` divides `s` with multiplicity at least `2`. -/
@[expose] def IsSquarefull (s : ℕ) : Prop :=
  1 ≤ s ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p

/-- Definitional unfolding of `Nat.IsSquarefull`. -/
theorem isSquarefull_def (s : ℕ) :
    s.IsSquarefull = (1 ≤ s ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) := rfl

/-- Logical characterization of `Nat.IsSquarefull`. -/
theorem isSquarefull_iff {s : ℕ} :
    s.IsSquarefull ↔ 1 ≤ s ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p := Iff.rfl

/-- Decidability of `Nat.IsSquarefull`. -/
instance instDecidablePredIsSquarefull : DecidablePred Nat.IsSquarefull := fun s ↦
  decidable_of_iff (1 ≤ s ∧ ∀ p ∈ s.primeFactors, 2 ≤ s.factorization p) isSquarefull_iff.symm

/-- Every squarefull integer satisfies `1 ≤ s`. -/
theorem IsSquarefull.one_le {s : ℕ} (hs : s.IsSquarefull) : 1 ≤ s := hs.1

/-- Every squarefull integer is nonzero. -/
theorem IsSquarefull.ne_zero {s : ℕ} (hs : s.IsSquarefull) : s ≠ 0 :=
  Nat.pos_iff_ne_zero.mp hs.one_le

/-- `0` is not squarefull. -/
@[simp] theorem not_isSquarefull_zero : ¬ IsSquarefull 0 := by simp [isSquarefull_iff]

/-- `1` is squarefull. -/
@[simp] theorem isSquarefull_one : IsSquarefull 1 := by simp [isSquarefull_iff]

/-- No prime is squarefull. -/
@[simp] theorem not_isSquarefull_prime {p : ℕ} (hp : p.Prime) : ¬ IsSquarefull p := by
  rw [isSquarefull_iff]
  rintro ⟨_, h⟩
  have h2 := h p (hp.primeFactors ▸ mem_singleton_self p)
  rw [hp.factorization_self] at h2
  omega

/-- A prime power `p ^ k` is squarefull if and only if `k = 0` or `2 ≤ k`. -/
theorem isSquarefull_prime_pow_iff {p k : ℕ} (hp : p.Prime) :
    IsSquarefull (p ^ k) ↔ k = 0 ∨ 2 ≤ k := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · refine ⟨fun hs ↦ Or.inr ?_, fun h ↦ ?_⟩
    · have hp_mem : p ∈ (p ^ k).primeFactors := by
        rw [Nat.primeFactors_pow p hk0, hp.primeFactors]
        exact mem_singleton_self p
      have h2 := hs.2 p hp_mem
      rwa [Nat.factorization_pow_self hp] at h2
    · rcases h with rfl | hk2
      · exact (hk0 rfl).elim
      · refine ⟨Nat.one_le_pow k p hp.pos, fun q hq ↦ ?_⟩
        rw [Nat.primeFactors_pow p hk0, hp.primeFactors, mem_singleton] at hq
        subst hq
        rwa [Nat.factorization_pow_self hp]

/-- For a prime `p` and exponent `k ≥ 2`, `p ^ k` is squarefull. -/
theorem isSquarefull_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) :
    IsSquarefull (p ^ k) :=
  (isSquarefull_prime_pow_iff hp).mpr (Or.inr hk)

/-- Every squarefull integer `s ≠ 1` satisfies `4 ≤ s`. -/
theorem IsSquarefull.four_le_of_ne_one {s : ℕ} (hs : s.IsSquarefull) (hs1 : s ≠ 1) : 4 ≤ s := by
  set p := s.minFac
  have hp : p.Prime := Nat.minFac_prime hs1
  have hmem : p ∈ s.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, Nat.minFac_dvd s, hs.ne_zero⟩
  have hpow : p ^ 2 ∣ p ^ s.factorization p := Nat.pow_dvd_pow p (hs.2 p hmem)
  have hdvd : p ^ 2 ∣ s := hpow.trans (Nat.ordProj_dvd s p)
  have hp2 : 4 ≤ p ^ 2 := by nlinarith [hp.two_le]
  exact hp2.trans (Nat.le_of_dvd hs.one_le hdvd)

/-- A product of coprime integers is squarefull if and only if both factors are squarefull. -/
theorem isSquarefull_mul_iff_of_coprime {a b : ℕ} (hab : a.Coprime b) :
    IsSquarefull (a * b) ↔ IsSquarefull a ∧ IsSquarefull b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp
  rcases eq_or_ne b 0 with rfl | hb0; · simp
  have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb0
  have hab1 : 1 ≤ a * b := Nat.mul_pos ha1 hb1
  simp only [isSquarefull_iff, ha1, hb1, hab1, true_and, hab.primeFactors_mul]
  refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩, fun ⟨ha, hb⟩ p hp ↦ ?_⟩
  · have h2 := h p (mem_union_left _ hp)
    have hbp : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization b ▸ Finset.disjoint_left.mp hab.disjoint_primeFactors hp)
    simpa [Nat.factorization_mul ha0 hb0, hbp] using h2
  · have h2 := h p (mem_union_right _ hp)
    have hap : a.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (Nat.support_factorization a ▸ Finset.disjoint_right.mp hab.disjoint_primeFactors hp)
    simpa [Nat.factorization_mul ha0 hb0, hap] using h2
  · rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
    rcases mem_union.mp hp with hpa | hpb
    · exact (ha p hpa).trans (Nat.le_add_right _ _)
    · exact (hb p hpb).trans (Nat.le_add_left _ _)

/-- Coprime squarefull integers multiply to a squarefull integer. -/
theorem isSquarefull_mul_of_coprime {a b : ℕ} (ha : a.IsSquarefull) (hb : b.IsSquarefull)
    (hab : a.Coprime b) : (a * b).IsSquarefull :=
  (isSquarefull_mul_iff_of_coprime hab).mpr ⟨ha, hb⟩

/-- The *squarefull part* of `n`: `0` at `n = 0`, and
$\prod_{p \mid n,\, v_p(n) \ge 2} p^{v_p(n)}$ for `n ≥ 1`. -/
@[expose] def squarefullPart (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p

/-- Definitional unfolding of `Nat.squarefullPart`. -/
theorem squarefullPart_def (n : ℕ) :
    n.squarefullPart =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors with 2 ≤ n.factorization p, p ^ n.factorization p := rfl

/-- The *squarefree cofactor* (unitary squarefree part) of `n`: `0` at `n = 0`, and
$\prod_{p \mid n,\, v_p(n) = 1} p$ for `n ≥ 1`. -/
@[expose] def squarefreeCofactor (n : ℕ) : ℕ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors with n.factorization p = 1, p

/-- Definitional unfolding of `Nat.squarefreeCofactor`. -/
theorem squarefreeCofactor_def (n : ℕ) :
    n.squarefreeCofactor =
      if n = 0 then 0 else ∏ p ∈ n.primeFactors with n.factorization p = 1, p := rfl

/-- The squarefull part of `0` is `0`. -/
@[simp, grind =] theorem squarefullPart_zero : squarefullPart 0 = 0 := rfl

/-- The squarefree cofactor of `0` is `0`. -/
@[simp, grind =] theorem squarefreeCofactor_zero : squarefreeCofactor 0 = 0 := rfl

/-- The squarefull part of `1` is `1`. -/
@[grind =] theorem squarefullPart_one : squarefullPart 1 = 1 := by simp [squarefullPart_def]

/-- The squarefree cofactor of `1` is `1`. -/
@[grind =] theorem squarefreeCofactor_one : squarefreeCofactor 1 = 1 := by
  simp [squarefreeCofactor_def]

/-- Exact multiplicative decomposition `n.squarefullPart * n.squarefreeCofactor = n` for all
`n : ℕ`. -/
theorem squarefullPart_mul_squarefreeCofactor (n : ℕ) :
    n.squarefullPart * n.squarefreeCofactor = n := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [squarefullPart_def, squarefreeCofactor_def]
  simp only [hn, ↓reduceIte]
  have h1 : (∏ p ∈ n.primeFactors with n.factorization p = 1, p) =
      ∏ p ∈ n.primeFactors with ¬ 2 ≤ n.factorization p, p ^ n.factorization p := by
    refine prod_congr ?_ fun p hp ↦ ?_
    · ext p
      simp only [mem_filter]
      refine and_congr_right fun hp ↦ ?_
      have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
      omega
    · simp only [mem_filter] at hp
      have hpos : 0 < n.factorization p :=
        Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp.1))
      have heq1 : n.factorization p = 1 := by omega
      rw [heq1, pow_one]
  rw [h1, prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma factorization_prod_primeFactors_filter {n : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (e : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ n.primeFactors with P q, q ^ e q).factorization p =
      if p ∈ n.primeFactors ∧ P p then e p else 0 := by
  rw [Nat.factorization_prod_apply fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero]
  by_cases hp : p ∈ n.primeFactors ∧ P p
  · simp only [hp]
    rw [sum_eq_single p]
    · exact Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors hp.1)
    · intro q hq hne
      have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
      simp [Nat.factorization_pow, hqp.factorization, hne]
    · exact fun hnot ↦ (hnot (mem_filter.mpr hp)).elim
  · simp only [hp]
    refine sum_eq_zero fun q hq ↦ ?_
    have hne : q ≠ p := fun hqp ↦ hp (hqp ▸ mem_filter.mp hq)
    have hqp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    simp [Nat.factorization_pow, hqp.factorization, hne]

/-- Prime factorization of `n.squarefullPart` for `1 ≤ n`. -/
theorem factorization_squarefullPart {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    n.squarefullPart.factorization p =
      if 2 ≤ n.factorization p then n.factorization p else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [squarefullPart_def]
  simp only [hn0, ↓reduceIte]
  rw [factorization_prod_primeFactors_filter (fun q ↦ 2 ≤ n.factorization q) n.factorization p]
  by_cases h2 : 2 ≤ n.factorization p
  · have hmem : p ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
    simp [hmem, h2]
  · simp [h2]

/-- Prime factorization of `n.squarefreeCofactor` for `1 ≤ n`. -/
theorem factorization_squarefreeCofactor {n : ℕ} (hn : 1 ≤ n) (p : ℕ) :
    n.squarefreeCofactor.factorization p = if n.factorization p = 1 then 1 else 0 := by
  have hn0 : n ≠ 0 := by omega
  have hpow : (∏ q ∈ n.primeFactors with n.factorization q = 1, q) =
      ∏ q ∈ n.primeFactors with n.factorization q = 1, q ^ 1 := by simp
  rw [squarefreeCofactor_def]
  simp only [hn0, ↓reduceIte]
  rw [hpow, factorization_prod_primeFactors_filter (fun q ↦ n.factorization q = 1) (fun _ ↦ 1) p]
  by_cases h1 : n.factorization p = 1
  · have hmem : p ∈ n.primeFactors :=
      Nat.support_factorization n ▸ Finsupp.mem_support_iff.mpr (by omega)
    simp [hmem, h1]
  · simp [h1]

/-- For `1 ≤ n`, `n.squarefullPart` is squarefull. -/
theorem isSquarefull_squarefullPart {n : ℕ} (hn : 1 ≤ n) : n.squarefullPart.IsSquarefull := by
  have hne : n.squarefullPart ≠ 0 :=
    left_ne_zero_of_mul (squarefullPart_mul_squarefreeCofactor n ▸ (by omega : n ≠ 0))
  refine ⟨Nat.pos_of_ne_zero hne, fun p hp ↦ ?_⟩
  have hfp_ne : n.squarefullPart.factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (Nat.support_factorization _ ▸ hp)
  rw [factorization_squarefullPart hn p] at hfp_ne ⊢
  split_ifs at hfp_ne ⊢ with h2
  · exact h2
  · exact (hfp_ne rfl).elim

/-- For `1 ≤ n`, `n.squarefreeCofactor` is squarefree. -/
theorem squarefree_squarefreeCofactor {n : ℕ} (hn : 1 ≤ n) :
    Squarefree n.squarefreeCofactor := by
  have hne : n.squarefreeCofactor ≠ 0 :=
    right_ne_zero_of_mul (squarefullPart_mul_squarefreeCofactor n ▸ (by omega : n ≠ 0))
  refine Nat.squarefree_of_factorization_le_one hne fun p ↦ ?_
  rw [factorization_squarefreeCofactor hn p]
  split_ifs <;> decide

/-- For `1 ≤ n`, `n.squarefullPart` and `n.squarefreeCofactor` are coprime. -/
theorem coprime_squarefullPart_squarefreeCofactor {n : ℕ} (hn : 1 ≤ n) :
    n.squarefullPart.Coprime n.squarefreeCofactor := by
  have hs0 : n.squarefullPart ≠ 0 := (isSquarefull_squarefullPart hn).ne_zero
  have hq0 : n.squarefreeCofactor ≠ 0 := (squarefree_squarefreeCofactor hn).ne_zero
  refine Nat.coprime_of_dvd fun p hp hds hdq ↦ ?_
  have hs1 : 1 ≤ n.squarefullPart.factorization p := (hp.dvd_iff_one_le_factorization hs0).mp hds
  have hq1 : 1 ≤ n.squarefreeCofactor.factorization p :=
    (hp.dvd_iff_one_le_factorization hq0).mp hdq
  rw [factorization_squarefullPart hn p] at hs1
  rw [factorization_squarefreeCofactor hn p] at hq1
  split_ifs at hs1 hq1 <;> omega

/-- Uniqueness of the coprime squarefull/squarefree decomposition: if `s` is squarefull, `q` is
squarefree, `s.Coprime q`, and `s * q = n`, then `s = n.squarefullPart` and
`q = n.squarefreeCofactor`. -/
theorem eq_squarefullPart_and_squarefreeCofactor_of_mul_eq {n s q : ℕ}
    (hs : s.IsSquarefull) (hq : Squarefree q) (hcop : s.Coprime q) (hmul : s * q = n) :
    s = n.squarefullPart ∧ q = n.squarefreeCofactor := by
  have hs0 : s ≠ 0 := hs.ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  have hn1 : 1 ≤ n := hmul ▸ Nat.mul_pos hs.one_le (Nat.pos_of_ne_zero hq0)
  have hval : ∀ p, (s.factorization p = 0 ∧ q.factorization p ≤ 1) ∨
      (2 ≤ s.factorization p ∧ q.factorization p = 0) := fun p ↦ by
    by_cases hps : s.factorization p = 0
    · exact Or.inl ⟨hps, hq.natFactorization_le_one p⟩
    · have hp_mem : p ∈ s.primeFactors :=
        Nat.support_factorization s ▸ Finsupp.mem_support_iff.mpr hps
      exact Or.inr ⟨hs.2 p hp_mem, Finsupp.notMem_support_iff.mp
        (Nat.support_factorization q ▸ Finset.disjoint_left.mp hcop.disjoint_primeFactors hp_mem)⟩
  refine ⟨Nat.eq_of_factorization_eq hs0 (isSquarefull_squarefullPart hn1).ne_zero fun p ↦ ?_,
    Nat.eq_of_factorization_eq hq0 (squarefree_squarefreeCofactor hn1).ne_zero fun p ↦ ?_⟩
  · rw [factorization_squarefullPart hn1 p, ← hmul, Nat.factorization_mul hs0 hq0,
      Finsupp.add_apply]
    rcases hval p with ⟨hps, hqp⟩ | ⟨hps, hqp⟩ <;> split_ifs <;> omega
  · rw [factorization_squarefreeCofactor hn1 p, ← hmul, Nat.factorization_mul hs0 hq0,
      Finsupp.add_apply]
    rcases hval p with ⟨hps, hqp⟩ | ⟨hps, hqp⟩ <;> split_ifs <;> omega

/-- A squarefull integer equals its own `squarefullPart`. -/
@[simp] theorem squarefullPart_eq_self_of_isSquarefull {s : ℕ} (hs : s.IsSquarefull) :
    s.squarefullPart = s :=
  ((eq_squarefullPart_and_squarefreeCofactor_of_mul_eq hs squarefree_one
    (Nat.coprime_one_right s) (mul_one s)).1).symm

/-- A squarefree integer equals its own `squarefreeCofactor`. -/
@[simp] theorem squarefreeCofactor_eq_self_of_squarefree {q : ℕ} (hq : Squarefree q) :
    q.squarefreeCofactor = q :=
  ((eq_squarefullPart_and_squarefreeCofactor_of_mul_eq isSquarefull_one hq
    (Nat.coprime_one_left q) (one_mul q)).2).symm

/-- `n.squarefullPart = 1` if and only if `n` is squarefree. -/
theorem squarefullPart_eq_one_iff {n : ℕ} : n.squarefullPart = 1 ↔ Squarefree n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [not_squarefree_zero]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  refine ⟨fun h ↦ ?_, fun hq ↦ ?_⟩
  · have hmul : n.squarefreeCofactor = n := by
      simpa [h] using squarefullPart_mul_squarefreeCofactor n
    exact hmul ▸ squarefree_squarefreeCofactor hn1
  · exact ((eq_squarefullPart_and_squarefreeCofactor_of_mul_eq isSquarefull_one hq
      (Nat.coprime_one_left n) (one_mul n)).1).symm

/-- `n.squarefreeCofactor = 1` if and only if `n` is squarefull. -/
theorem squarefreeCofactor_eq_one_iff {n : ℕ} : n.squarefreeCofactor = 1 ↔ n.IsSquarefull := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  refine ⟨fun h ↦ ?_, fun hs ↦ ?_⟩
  · have hmul : n.squarefullPart = n := by
      simpa [h] using squarefullPart_mul_squarefreeCofactor n
    exact hmul ▸ isSquarefull_squarefullPart hn1
  · exact ((eq_squarefullPart_and_squarefreeCofactor_of_mul_eq hs squarefree_one
      (Nat.coprime_one_right n) (mul_one n)).2).symm

/-- Every product `a ^ 2 * b ^ 3` of positive integers `1 ≤ a`, `1 ≤ b` is squarefull. -/
theorem isSquarefull_sq_mul_cube {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (a ^ 2 * b ^ 3).IsSquarefull := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have hb3 : b ^ 3 ≠ 0 := pow_ne_zero 3 hb0
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero ha2) (Nat.pos_of_ne_zero hb3), fun p hp ↦ ?_⟩
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ a ^ 2 * b ^ 3 := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.factorization_mul ha2 hb3, Finsupp.add_apply, Nat.factorization_pow,
    Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  rcases hpr.dvd_mul.mp hdvd with hpa | hpb
  · have hpa1 : 1 ≤ a.factorization p :=
      (hpr.dvd_iff_one_le_factorization ha0).mp (hpr.dvd_of_dvd_pow hpa)
    omega
  · have hpb1 : 1 ≤ b.factorization p :=
      (hpr.dvd_iff_one_le_factorization hb0).mp (hpr.dvd_of_dvd_pow hpb)
    omega

/-- Every squarefull integer `s` has a representation `s = a ^ 2 * b ^ 3` with `1 ≤ a` and
`1 ≤ b`. -/
theorem exists_sq_mul_cube_of_isSquarefull {s : ℕ} (hs : s.IsSquarefull) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3 := by
  let a : ℕ := ∏ p ∈ s.primeFactors,
    p ^ (if Odd (s.factorization p) then (s.factorization p - 3) / 2 else s.factorization p / 2)
  let b : ℕ := ∏ p ∈ s.primeFactors with Odd (s.factorization p), p
  have ha : 1 ≤ a := Finset.prod_pos fun p hp ↦
    Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos
  have hb : 1 ≤ b := Finset.prod_pos fun p hp ↦
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
  refine ⟨a, b, ha, hb, ?_⟩
  have hb3 : b ^ 3 =
      ∏ p ∈ s.primeFactors, p ^ (3 * if Odd (s.factorization p) then 1 else 0) := by
    dsimp only [b]
    rw [← Finset.prod_pow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    split_ifs <;> simp
  have ha2 : a ^ 2 = ∏ p ∈ s.primeFactors,
      p ^ (2 * if Odd (s.factorization p)
        then (s.factorization p - 3) / 2 else s.factorization p / 2) := by
    dsimp only [a]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← pow_mul, mul_comm]
  rw [ha2, hb3, ← Finset.prod_mul_distrib]
  symm
  calc
    (∏ p ∈ s.primeFactors,
        p ^ (2 * if Odd (s.factorization p)
          then (s.factorization p - 3) / 2 else s.factorization p / 2) *
          p ^ (3 * if Odd (s.factorization p) then 1 else 0))
        = ∏ p ∈ s.primeFactors, p ^ s.factorization p := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      rw [← pow_add]
      congr 1
      have h2 : 2 ≤ s.factorization p := hs.2 p hp
      split_ifs with hodd
      · rcases hodd with ⟨k, hk⟩
        omega
      · rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩
        omega
    _ = s := (Nat.prod_primeFactors_pow_factorization hs.ne_zero).symm

/-- Characterization of squarefull integers: `s.IsSquarefull` if and only if `s = a ^ 2 * b ^ 3`
for some positive integers `1 ≤ a` and `1 ≤ b`. -/
theorem isSquarefull_iff_exists_sq_mul_cube {s : ℕ} :
    s.IsSquarefull ↔ ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ s = a ^ 2 * b ^ 3 :=
  ⟨exists_sq_mul_cube_of_isSquarefull, fun ⟨_, _, ha, hb, h⟩ ↦
    h ▸ isSquarefull_sq_mul_cube ha hb⟩

/-- `72 = 3 ^ 2 * 2 ^ 3` is squarefull. -/
theorem isSquarefull_seventyTwo : (72 : ℕ).IsSquarefull :=
  isSquarefull_iff_exists_sq_mul_cube.mpr ⟨3, 2, by decide, by decide, by decide⟩

end Squarefull

end Nat

namespace ArithmeticFunction

section SquarefullDifference

/-- Explicit prime-factor formula for the excess `B(n) - β(n) = ∑_{p ∣ n} (v_p(n) - 1) * p`. -/
theorem sumPrimeFactors_sub_sumDistinctPrimeFactors (n : ℕ) :
    sumPrimeFactors n - sumDistinctPrimeFactors n =
      ∑ p ∈ n.primeFactors, (n.factorization p - 1) * p := by
  apply Nat.sub_eq_of_eq_add
  rw [sumPrimeFactors_apply, sumDistinctPrimeFactors_apply, ← sum_add_distrib]
  refine sum_congr rfl fun p hp ↦ ?_
  have hpos : 1 ≤ n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  calc
    n.factorization p * p = (n.factorization p - 1 + 1) * p := by rw [Nat.sub_add_cancel hpos]
    _ = (n.factorization p - 1) * p + p := by rw [add_mul, one_mul]

/-- The excess `B(n) - β(n)` depends only on `n.squarefullPart`. -/
theorem sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_squarefullPart (n : ℕ) :
    sumPrimeFactors n - sumDistinctPrimeFactors n =
      sumPrimeFactors n.squarefullPart - sumDistinctPrimeFactors n.squarefullPart := by
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  rw [sumPrimeFactors_sub_sumDistinctPrimeFactors, sumPrimeFactors_sub_sumDistinctPrimeFactors]
  have hsupp : n.squarefullPart.primeFactors =
      {p ∈ n.primeFactors | 2 ≤ n.factorization p} := by
    ext p
    rw [← Nat.support_factorization, Finsupp.mem_support_iff,
      Nat.factorization_squarefullPart hn1 p, mem_filter, ← Nat.support_factorization,
      Finsupp.mem_support_iff]
    split_ifs with h2 <;> omega
  rw [hsupp, sum_filter]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [Nat.factorization_squarefullPart hn1 p]
  have hpos : 0 < n.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hp))
  split_ifs with h2
  · rfl
  · have heq1 : n.factorization p = 1 := by omega
    simp [heq1]

/-- Additivity of the excess `B - β` on coprime pairs:
`B(m * n) - β(m * n) = (B(m) - β(m)) + (B(n) - β(n))` whenever `m.Coprime n`. -/
theorem sumPrimeFactors_sub_sumDistinctPrimeFactors_mul_of_coprime {m n : ℕ} (hmn : m.Coprime n) :
    sumPrimeFactors (m * n) - sumDistinctPrimeFactors (m * n) =
      (sumPrimeFactors m - sumDistinctPrimeFactors m) +
        (sumPrimeFactors n - sumDistinctPrimeFactors n) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · have hn1 : n = 1 := Nat.coprime_zero_left n |>.mp hmn
    subst hn1; simp
  rcases eq_or_ne n 0 with rfl | hn0
  · have hm1 : m = 1 := Nat.coprime_zero_right m |>.mp hmn
    subst hm1; simp
  rw [sumPrimeFactors_mul hm0 hn0, sumDistinctPrimeFactors_mul_of_coprime hmn]
  have hm := sumDistinctPrimeFactors_le_sumPrimeFactors m
  have hn := sumDistinctPrimeFactors_le_sumPrimeFactors n
  omega

/-- For `1 ≤ n`, `B(n) - β(n) = 0` if and only if `n` is squarefree. -/
theorem sumPrimeFactors_sub_sumDistinctPrimeFactors_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    sumPrimeFactors n - sumDistinctPrimeFactors n = 0 ↔ Squarefree n := by
  have hn0 : n ≠ 0 := by omega
  rw [sumPrimeFactors_sub_sumDistinctPrimeFactors, Finset.sum_eq_zero_iff,
    Nat.squarefree_iff_factorization_le_one hn0]
  refine ⟨fun h p ↦ ?_, fun h p _hp ↦ ?_⟩
  · by_cases hmem : p ∈ n.primeFactors
    · have hp_pos : 0 < p := (Nat.prime_of_mem_primeFactors hmem).pos
      have hmul : (n.factorization p - 1) * p = 0 := h p hmem
      rcases Nat.mul_eq_zero.mp hmul with hsub | hp0
      · omega
      · omega
    · have hp0 : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hmem)
      omega
  · have hle : n.factorization p ≤ 1 := h p
    have hsub : n.factorization p - 1 = 0 := by omega
    simp [hsub]

/-- The difference `B(n) - β(n)` never equals `1`. -/
theorem sumPrimeFactors_sub_sumDistinctPrimeFactors_ne_one (n : ℕ) :
    sumPrimeFactors n - sumDistinctPrimeFactors n ≠ 1 := by
  rw [sumPrimeFactors_sub_sumDistinctPrimeFactors]
  intro hsum
  by_cases hex : ∃ p ∈ n.primeFactors, 2 ≤ n.factorization p
  · rcases hex with ⟨p, hp, h2⟩
    have hterm : 2 ≤ (n.factorization p - 1) * p :=
      Nat.mul_le_mul (show 1 ≤ n.factorization p - 1 by omega)
        (Nat.prime_of_mem_primeFactors hp).two_le
    have hle := single_le_sum (f := fun q ↦ (n.factorization q - 1) * q)
      (fun _ _ ↦ Nat.zero_le _) hp
    omega
  · push Not at hex
    have hzero : ∑ p ∈ n.primeFactors, (n.factorization p - 1) * p = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hlt := hex p hp
      have hsub : n.factorization p - 1 = 0 := by omega
      simp [hsub]
    omega

/-- Every natural number `N ≠ 1` is attained as `B(s) - β(s)` for some squarefull integer
`s`. -/
theorem exists_isSquarefull_sumPrimeFactors_sub_eq {N : ℕ} (hN : N ≠ 1) :
    ∃ s : ℕ, s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N := by
  rcases eq_or_ne N 0 with rfl | hN0
  · exact ⟨1, Nat.isSquarefull_one, by simp⟩
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · refine ⟨2 ^ (m + 1), Nat.isSquarefull_prime_pow Nat.prime_two (by omega), ?_⟩
    rw [sumPrimeFactors_apply_prime_pow Nat.prime_two,
      sumDistinctPrimeFactors_apply_prime_pow Nat.prime_two (by omega)]
    omega
  · rcases eq_or_lt_of_le (show 1 ≤ m by omega) with rfl | hm2
    · refine ⟨3 ^ 2, Nat.isSquarefull_prime_pow Nat.prime_three (by decide), ?_⟩
      rw [sumPrimeFactors_apply_prime_pow Nat.prime_three,
        sumDistinctPrimeFactors_apply_prime_pow Nat.prime_three (by decide)]
    · set s := 2 ^ m * 3 ^ 2
      have hcop : (2 ^ m).Coprime (3 ^ 2) := (by decide : Nat.Coprime 2 3).pow m 2
      have hs : s.IsSquarefull := Nat.isSquarefull_mul_of_coprime
        (Nat.isSquarefull_prime_pow Nat.prime_two hm2)
        (Nat.isSquarefull_prime_pow Nat.prime_three (by decide)) hcop
      have hB : sumPrimeFactors s = m * 2 + 2 * 3 := by
        rw [sumPrimeFactors_mul (pow_ne_zero m (by decide)) (by decide),
          sumPrimeFactors_apply_prime_pow Nat.prime_two,
          sumPrimeFactors_apply_prime_pow Nat.prime_three]
      have hβ : sumDistinctPrimeFactors s = 2 + 3 := by
        rw [sumDistinctPrimeFactors_mul_of_coprime hcop,
          sumDistinctPrimeFactors_apply_prime_pow Nat.prime_two (by omega),
          sumDistinctPrimeFactors_apply_prime_pow Nat.prime_three (by decide)]
      exact ⟨s, hs, by omega⟩

private lemma sumPrimeFactors_sub_sumDistinctPrimeFactors_prime_pow {p k : ℕ}
    (hp : p.Prime) (hk : 1 ≤ k) :
    sumPrimeFactors (p ^ k) - sumDistinctPrimeFactors (p ^ k) = (k - 1) * p := by
  rw [sumPrimeFactors_apply_prime_pow hp, sumDistinctPrimeFactors_apply_prime_pow hp (by omega)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  rw [add_mul, one_mul, Nat.add_sub_cancel]

private lemma four_mul_sq_add_three_le_nine_mul_two_pow_add_two :
    ∀ n : ℕ, 4 * (n + 3) ^ 2 ≤ 9 * 2 ^ (n + 2)
  | 0 => by decide
  | n + 1 => by
    have ih := four_mul_sq_add_three_le_nine_mul_two_pow_add_two n
    have hsq : 2 * (n + 3) ^ 2 = (n + 4) ^ 2 + (n ^ 2 + 4 * n + 2) := by ring
    have hstep : (n + 4) ^ 2 ≤ 2 * (n + 3) ^ 2 := by omega
    calc
      4 * (n + 4) ^ 2 ≤ 4 * (2 * (n + 3) ^ 2) := Nat.mul_le_mul_left 4 hstep
      _ = 2 * (4 * (n + 3) ^ 2) := by ring
      _ ≤ 2 * (9 * 2 ^ (n + 2)) := Nat.mul_le_mul_left 2 ih
      _ = 9 * 2 ^ (n + 3) := by ring

private lemma four_mul_sq_add_one_le_nine_mul_two_pow :
    ∀ m : ℕ, 4 * (m + 1) ^ 2 ≤ 9 * 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | n + 2 => four_mul_sq_add_three_le_nine_mul_two_pow_add_two n

private lemma four_mul_sq_add_le_nine_mul_of_four_le_lt {x y Mx My : ℕ}
    (hx : 4 ≤ x) (hxy : x < y) (hMx : 4 * Mx ^ 2 ≤ 9 * x) (hMy : 4 * My ^ 2 ≤ 9 * y) :
    4 * (Mx + My) ^ 2 ≤ 9 * (x * y) := by
  have hy : 5 ≤ y := by omega
  have hsum : x + y ≤ x * y := by nlinarith
  set d := x * y - (x + y)
  have hd_add : x + y + d = x * y := Nat.add_sub_cancel' hsum
  have hd_sq : 4 * x * y ≤ d ^ 2 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le' hx
    obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hy
    have hmul_eq :
        (u + 4) * (v + 5) = (u + 4 + (v + 5)) + (u * v + 4 * u + 3 * v + 11) := by ring
    have hd_eq : d = u * v + 4 * u + 3 * v + 11 := by
      dsimp only [d]; omega
    have hdiff : (u * v + 4 * u + 3 * v + 11) ^ 2 =
        4 * (u + 4) * (v + 5) + ((u * v) ^ 2 + 8 * u ^ 2 * v + 6 * u * v ^ 2 + 16 * u ^ 2 +
          9 * v ^ 2 + 42 * (u * v) + 68 * u + 50 * v + 41) := by ring
    rw [hd_eq, hdiff]
    exact Nat.le_add_right _ _
  have hcross_sq : (8 * Mx * My) ^ 2 ≤ (9 * d) ^ 2 := by
    calc
      (8 * Mx * My) ^ 2 = 4 * (4 * Mx ^ 2) * (4 * My ^ 2) := by ring
      _ ≤ 4 * (9 * x) * (9 * y) := by gcongr
      _ = 81 * (4 * x * y) := by ring
      _ ≤ 81 * d ^ 2 := Nat.mul_le_mul_left 81 hd_sq
      _ = (9 * d) ^ 2 := by ring
  have hcross : 8 * Mx * My ≤ 9 * d := by
    by_contra! hlt
    nlinarith
  calc
    4 * (Mx + My) ^ 2 = 4 * Mx ^ 2 + 4 * My ^ 2 + 8 * Mx * My := by ring
    _ ≤ 9 * x + 9 * y + 9 * d := by gcongr
    _ = 9 * (x + y + d) := by ring
    _ = 9 * (x * y) := by rw [hd_add]

/-- Sharp quadratic bound on squarefull numbers: for every squarefull integer `s`,
$4\,(B(s) - \beta(s))^2 \le 9\,s$, with equality at $s = 16$. -/
theorem four_mul_sq_sumPrimeFactors_sub_le_of_isSquarefull {s : ℕ} (hs : s.IsSquarefull) :
    4 * (sumPrimeFactors s - sumDistinctPrimeFactors s) ^ 2 ≤ 9 * s := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | zero => exact (Nat.not_isSquarefull_zero hs).elim
  | one => simp
  | prime_pow p k hp hk =>
    have hk2 : 2 ≤ k := by
      rcases (Nat.isSquarefull_prime_pow_iff hp).mp hs with rfl | hk2
      · omega
      · exact hk2
    rw [sumPrimeFactors_sub_sumDistinctPrimeFactors_prime_pow hp hk]
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 from rfl]
    have hm_bound : 4 * (m + 1) ^ 2 ≤ 9 * 2 ^ m :=
      four_mul_sq_add_one_le_nine_mul_two_pow m
    have h2p : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
    calc
      4 * ((m + 1) * p) ^ 2 = (4 * (m + 1) ^ 2) * p ^ 2 := by ring
      _ ≤ (9 * 2 ^ m) * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hm_bound
      _ ≤ (9 * p ^ m) * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) (Nat.mul_le_mul_left 9 h2p)
      _ = 9 * p ^ (m + 2) := by ring
  | coprime a b ha1 hb1 hcop iha ihb =>
    rcases (Nat.isSquarefull_mul_iff_of_coprime hcop).mp hs with ⟨ha, hb⟩
    have hMa := iha ha
    have hMb := ihb hb
    rw [sumPrimeFactors_sub_sumDistinctPrimeFactors_mul_of_coprime hcop]
    have ha4 : 4 ≤ a := ha.four_le_of_ne_one ha1.ne'
    have hb4 : 4 ≤ b := hb.four_le_of_ne_one hb1.ne'
    have hne : a ≠ b := by
      rintro rfl
      have ha_eq : a = 1 := by simpa using hcop
      omega
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact four_mul_sq_add_le_nine_mul_of_four_le_lt ha4 hab hMa hMb
    · rw [add_comm, mul_comm a b]
      exact four_mul_sq_add_le_nine_mul_of_four_le_lt hb4 hba hMb hMa

private lemma sq_le_three_pow_add_two : ∀ m : ℕ, (m + 2) ^ 2 ≤ 3 ^ (m + 2)
  | 0 => by decide
  | m + 1 => by
    have ih := sq_le_three_pow_add_two m
    have hsq : 3 * (m + 2) ^ 2 = (m + 3) ^ 2 + (2 * m ^ 2 + 6 * m + 3) := by ring
    have hstep : (m + 3) ^ 2 ≤ 3 * (m + 2) ^ 2 := by omega
    calc
      (m + 3) ^ 2 ≤ 3 * (m + 2) ^ 2 := hstep
      _ ≤ 3 * 3 ^ (m + 2) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (m + 3) := by ring

private lemma sq_le_three_pow (p : ℕ) : p ^ 2 ≤ 3 ^ p := by
  rcases p with _ | _ | m
  · decide
  · decide
  · exact sq_le_three_pow_add_two m

/-- Exponential upper bound on squarefull numbers: every squarefull integer `s` satisfies
$s \le 3^{B(s) - \beta(s)}$. -/
theorem le_three_pow_sumPrimeFactors_sub_of_isSquarefull {s : ℕ} (hs : s.IsSquarefull) :
    s ≤ 3 ^ (sumPrimeFactors s - sumDistinctPrimeFactors s) := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | zero => exact (Nat.not_isSquarefull_zero hs).elim
  | one => simp
  | prime_pow p k hp hk =>
    have hk2 : 2 ≤ k := by
      rcases (Nat.isSquarefull_prime_pow_iff hp).mp hs with rfl | hk2
      · omega
      · exact hk2
    rw [sumPrimeFactors_sub_sumDistinctPrimeFactors_prime_pow hp hk]
    calc
      p ^ k ≤ p ^ (2 * (k - 1)) := Nat.pow_le_pow_right hp.pos (by omega)
      _ = (p ^ 2) ^ (k - 1) := by rw [pow_mul]
      _ ≤ (3 ^ p) ^ (k - 1) := Nat.pow_le_pow_left (sq_le_three_pow p) (k - 1)
      _ = 3 ^ ((k - 1) * p) := by rw [← pow_mul, mul_comm p (k - 1)]
  | coprime a b _ha1 _hb1 hcop iha ihb =>
    rcases (Nat.isSquarefull_mul_iff_of_coprime hcop).mp hs with ⟨ha, hb⟩
    rw [sumPrimeFactors_sub_sumDistinctPrimeFactors_mul_of_coprime hcop, pow_add]
    exact Nat.mul_le_mul (iha ha) (ihb hb)

/-- The finite set of all squarefull integers `s` satisfying `B(s) - β(s) = N`, realized as a
filtered interval `Finset.Icc 1 (3 ^ N)`. -/
@[expose] def squarefullDiffFinset (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (3 ^ N)).filter
    (fun s ↦ s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N)

/-- Definitional unfolding of `ArithmeticFunction.squarefullDiffFinset`. -/
theorem squarefullDiffFinset_def (N : ℕ) :
    squarefullDiffFinset N = (Finset.Icc 1 (3 ^ N)).filter
      (fun s ↦ s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N) := rfl

/-- Membership characterization for `ArithmeticFunction.squarefullDiffFinset`:
`s ∈ squarefullDiffFinset N` if and only if `s` is squarefull and `B(s) - β(s) = N`. -/
@[simp] theorem mem_squarefullDiffFinset {N s : ℕ} :
    s ∈ squarefullDiffFinset N ↔
      s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N := by
  rw [squarefullDiffFinset_def, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun ⟨hs, hN⟩ ↦ ⟨⟨hs.one_le, ?_⟩, hs, hN⟩⟩
  simpa [hN] using le_three_pow_sumPrimeFactors_sub_of_isSquarefull hs

/-- Set coercion of `ArithmeticFunction.squarefullDiffFinset N`. -/
theorem coe_squarefullDiffFinset (N : ℕ) :
    (squarefullDiffFinset N : Set ℕ) =
      {s : ℕ | s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N} := by
  ext s
  simp

/-- For every `N : ℕ`, there are only finitely many squarefull integers `s` with
`B(s) - β(s) = N`. -/
theorem finite_isSquarefull_sumPrimeFactors_sub_eq (N : ℕ) :
    {s : ℕ | s.IsSquarefull ∧ sumPrimeFactors s - sumDistinctPrimeFactors s = N}.Finite := by
  rw [← coe_squarefullDiffFinset N]
  exact (squarefullDiffFinset N).finite_toSet

/-- The `N = 1` squarefull fibre of `B - β` is empty. -/
@[simp] theorem squarefullDiffFinset_one : squarefullDiffFinset 1 = ∅ := by
  ext s
  simp [sumPrimeFactors_sub_sumDistinctPrimeFactors_ne_one s]

/-- `4` lies in the `N = 2` squarefull fibre of `B - β`. -/
theorem four_mem_squarefullDiffFinset_two : 4 ∈ squarefullDiffFinset 2 := by
  rw [mem_squarefullDiffFinset]
  refine ⟨?_, ?_⟩
  · simpa using Nat.isSquarefull_prime_pow Nat.prime_two (by decide : 2 ≤ 2)
  · have h4B : sumPrimeFactors 4 = 4 := by
      simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
    have h4β : sumDistinctPrimeFactors 4 = 2 := by
      simpa using sumDistinctPrimeFactors_apply_prime_pow (p := 2) (k := 2) Nat.prime_two
        (by decide : 2 ≠ 0)
    omega

/-- Equality holds in `four_mul_sq_sumPrimeFactors_sub_le_of_isSquarefull` at `s = 16`. -/
theorem four_mul_sq_sumPrimeFactors_sub_sixteen :
    4 * (sumPrimeFactors 16 - sumDistinctPrimeFactors 16) ^ 2 = 9 * 16 := by
  have h16B : sumPrimeFactors 16 = 8 := by
    simpa using sumPrimeFactors_apply_prime_pow (p := 2) (k := 4) Nat.prime_two
  have h16β : sumDistinctPrimeFactors 16 = 2 := by
    simpa using sumDistinctPrimeFactors_apply_prime_pow (p := 2) (k := 4) Nat.prime_two
      (by decide : 4 ≠ 0)
  rw [h16B, h16β]
  decide

end SquarefullDifference

end ArithmeticFunction

end
