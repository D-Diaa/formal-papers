/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.QuadraticForm.HurwitzModified

import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eichler Type Number Sums for Definite Quaternion Orders of Squarefree Level

Defines the parity-stratified divisor sets $\mathcal{D}_{\mathrm{odd}}(N)$ and
$\mathcal{D}_{\mathrm{even}}(N)$, the weighted modified Hurwitz class-number sums
$A_N(n), B_N(n), C_N(n)$, and the Li--Skoruppa--Zhou Eichler-order type number formula $T_{N, F}$
for definite quaternion orders of squarefree level. Evaluates the closed-form expressions for
$A_N(4), 2 B_N(0), 2 B_N(3), B_N(4d), C_N(8d), C_N(8)$, proves the algebraic type-number identity
for odd squarefree $N$, and records concrete evaluations of $H^{(N_1, N_2)}(D)$.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.NumberTheory.QuadraticForm.oddPrimeFactorDivisors`,
  `PaperLib.NumberTheory.QuadraticForm.evenPrimeFactorDivisors`:
  divisors of $N$ with odd or even number of distinct prime factors.
- `PaperLib.NumberTheory.QuadraticForm.typeSumA`,
  `PaperLib.NumberTheory.QuadraticForm.typeSumB`,
  `PaperLib.NumberTheory.QuadraticForm.typeSumC`,
  `PaperLib.NumberTheory.QuadraticForm.lszTypeNumber`: weighted class-number sums and
  Li--Skoruppa--Zhou Eichler-order type number expression $T_{N, F}$.

## Main results

- `PaperLib.NumberTheory.QuadraticForm.typeSumA_four`,
  `PaperLib.NumberTheory.QuadraticForm.two_mul_typeSumB_zero`,
  `PaperLib.NumberTheory.QuadraticForm.two_mul_typeSumB_three`,
  `PaperLib.NumberTheory.QuadraticForm.typeSumB_four_mul`,
  `PaperLib.NumberTheory.QuadraticForm.typeSumC_eight`,
  `PaperLib.NumberTheory.QuadraticForm.typeSumC_eight_mul`,
  `PaperLib.NumberTheory.QuadraticForm.typeNumberFormula_sum_eq`: closed forms and algebraic
  type-number identity for odd squarefree $N$.
- `PaperLib.NumberTheory.QuadraticForm.modifiedHurwitzClassNumber_seven_one_100`,
  `PaperLib.NumberTheory.QuadraticForm.modifiedHurwitzClassNumber_two_one_4`,
  `PaperLib.NumberTheory.QuadraticForm.modifiedHurwitzClassNumber_three_one_12`,
  `PaperLib.NumberTheory.QuadraticForm.modifiedHurwitzClassNumber_two_one_0`,
  `PaperLib.NumberTheory.QuadraticForm.modifiedHurwitzClassNumber_two_three_27`:
  concrete evaluations of modified Hurwitz class numbers.

## References

- J. Voight, *Quaternion Algebras*, Springer, 2021, DOI `10.1007/978-3-030-56694-4`.
- D. Zagier, *Nombres de classes et formes modulaires de poids 3/2*, C. R. Acad. Sci. Paris 281
  (1975).
- H. Cohen, *A Course in Computational Algebraic Number Theory*, Springer, 1993,
  DOI `10.1007/978-3-662-02945-9`.
- J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, Springer, 1999,
  DOI `10.1007/978-1-4757-6568-7`.
-/

public section

open Finset QuaternionEichler
open TauCeti (hurwitzClassNumber kroneckerSym)

namespace PaperLib.NumberTheory.QuadraticForm

/-! ### Divisor parity sets and Eichler type-number sums -/

/-- Divisors of `N` having an odd number of distinct prime factors. -/
@[expose] def oddPrimeFactorDivisors (N : ℕ) : Finset ℕ :=
  N.divisors.filter fun d ↦ Odd d.primeFactors.card

/-- Divisors of `N` having an even number of distinct prime factors. -/
@[expose] def evenPrimeFactorDivisors (N : ℕ) : Finset ℕ :=
  N.divisors.filter fun d ↦ Even d.primeFactors.card

/-- The weighted modified Hurwitz class-number sum $A_N(n)$ for odd squarefree $N$. -/
@[expose] def typeSumA (N n : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ N.primeFactors.card *
      ∑ Nodd ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber Nodd (N / Nodd) n +
    3 * (2 : ℚ)⁻¹ ^ (N.primeFactors.card + 2) *
      (∑ Nodd ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber Nodd (2 * N / Nodd) n +
       ∑ Neven ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * Neven) (N / Neven) n)

/-- The weighted modified Hurwitz class-number sum $B_N(n)$ for odd squarefree $N$. -/
@[expose] def typeSumB (N n : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ N.primeFactors.card *
      ∑ Nodd ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber Nodd (N / Nodd) n +
    (2 : ℚ)⁻¹ ^ (N.primeFactors.card + 2) *
      (∑ Nodd ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber Nodd (2 * N / Nodd) n +
       ∑ Neven ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * Neven) (N / Neven) n)

/-- The weighted modified Hurwitz class-number sum $C_N(n)$ for odd squarefree $N$. -/
@[expose] def typeSumC (N n : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ (N.primeFactors.card + 2) *
    (∑ Nodd ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber Nodd (2 * N / Nodd) n +
     ∑ Neven ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * Neven) (N / Neven) n)

/-- The Li--Skoruppa--Zhou Eichler-order type number expression $T_{N, F}$. -/
@[expose] def lszTypeNumber (N F : ℕ) : ℚ :=
  (2 : ℚ)⁻¹ ^ ((N * F).primeFactors.card + 1) *
    ∑ n ∈ (N * F).divisors,
      ∑ r ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
        (fun r ↦ (n : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * (n : ℤ)),
        modifiedHurwitzClassNumber N F (4 * n - r.natAbs ^ 2)

/-- Membership criterion for `oddPrimeFactorDivisors N`. -/
@[simp]
theorem mem_oddPrimeFactorDivisors {N d : ℕ} :
    d ∈ oddPrimeFactorDivisors N ↔ d ∈ N.divisors ∧ Odd d.primeFactors.card :=
  Finset.mem_filter

/-- Membership criterion for `evenPrimeFactorDivisors N`. -/
@[simp]
theorem mem_evenPrimeFactorDivisors {N d : ℕ} :
    d ∈ evenPrimeFactorDivisors N ↔ d ∈ N.divisors ∧ Even d.primeFactors.card :=
  Finset.mem_filter

/-- `oddPrimeFactorDivisors 1` is empty. -/
@[simp]
theorem oddPrimeFactorDivisors_one : oddPrimeFactorDivisors 1 = ∅ := by
  ext d; simp only [mem_oddPrimeFactorDivisors, Nat.divisors_one, Finset.mem_singleton,
    Finset.notMem_empty, iff_false, not_and]
  rintro rfl; simp

/-- `evenPrimeFactorDivisors 1` is `{1}`. -/
@[simp]
theorem evenPrimeFactorDivisors_one : evenPrimeFactorDivisors 1 = {1} := by
  ext d; simp only [mem_evenPrimeFactorDivisors, Nat.divisors_one, Finset.mem_singleton]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩

/-! ### Divisor-sum and Kronecker-product helpers -/

private lemma primeFactors_mul_prime {p M : ℕ} (hp : p.Prime) (hM : M ≠ 0) :
    (p * M).primeFactors = insert p M.primeFactors := by
  rw [Nat.primeFactors_mul hp.ne_zero hM, hp.primeFactors, Finset.singleton_union]

private lemma not_mem_primeFactors_of_not_dvd {p M : ℕ} (hpM : ¬ p ∣ M) :
    p ∉ M.primeFactors := fun h ↦ hpM (Nat.dvd_of_mem_primeFactors h)

private lemma sum_divisors_mul_of_coprime {R : Type*} [AddCommMonoid R] {a b : ℕ}
    (hcop : Nat.Coprime a b) (f : ℕ → R) :
    ∑ d ∈ (a * b).divisors, f d = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x * y) := by
  rw [hcop.divisors_mul, Finset.sum_map]
  simpa [Finset.sum_product] using
    Finset.sum_attach (a.divisors ×ˢ b.divisors) (fun p ↦ f (p.1 * p.2))

private lemma sum_divisors_prod_primeFactors {N : ℕ} (hN : Squarefree N) (α β : ℕ → ℚ) :
    ∑ d ∈ N.divisors, (∏ p ∈ d.primeFactors, α p) * (∏ q ∈ (N / d).primeFactors, β q) =
      ∏ p ∈ N.primeFactors, (α p + β p) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 1 with rfl | hN1
    · simp
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hN1
      set M := N / p; have hN_eq : N = p * M := (Nat.mul_div_cancel' hp_dvd).symm
      have hM_sf := hN.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have hpM : ¬ p ∣ M := fun h ↦
        hp.ne_one (Nat.isUnit_iff.mp (hN p (hN_eq ▸ mul_dvd_mul_left p h)))
      rw [hN_eq, sum_divisors_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hpM),
        Nat.Prime.divisors hp, Finset.sum_pair hp.ne_one.symm]
      have h1 : (∑ y ∈ M.divisors, (∏ q ∈ (1 * y).primeFactors, α q) *
            (∏ q ∈ ((p * M) / (1 * y)).primeFactors, β q)) =
          β p * ∑ y ∈ M.divisors,
            (∏ q ∈ y.primeFactors, α q) * (∏ q ∈ (M / y).primeFactors, β q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        have hd := (Nat.mem_divisors.mp hy).1
        have hMy₀ := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM_sf.ne_zero) hd)
          (Nat.pos_of_mem_divisors hy)).ne'
        rw [one_mul, Nat.mul_div_assoc p hd, primeFactors_mul_prime hp hMy₀, Finset.prod_insert
          (not_mem_primeFactors_of_not_dvd fun h ↦ hpM (h.trans (Nat.div_dvd_of_dvd hd)))]; ring
      have h2 : (∑ y ∈ M.divisors, (∏ q ∈ (p * y).primeFactors, α q) *
            (∏ q ∈ ((p * M) / (p * y)).primeFactors, β q)) =
          α p * ∑ y ∈ M.divisors,
            (∏ q ∈ y.primeFactors, α q) * (∏ q ∈ (M / y).primeFactors, β q) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [Nat.mul_div_mul_left _ _ hp.pos,
          primeFactors_mul_prime hp (Nat.pos_of_mem_divisors hy).ne',
          Finset.prod_insert (not_mem_primeFactors_of_not_dvd fun h ↦
            hpM (h.trans (Nat.mem_divisors.mp hy).1))]; ring
      rw [h1, h2, ih M (Nat.div_lt_self (Nat.pos_of_ne_zero hN.ne_zero) hp.one_lt) hM_sf,
        primeFactors_mul_prime hp hM_sf.ne_zero,
        Finset.prod_insert (not_mem_primeFactors_of_not_dvd hpM)]; ring

private lemma sum_odd_even_prod_eq {N : ℕ} (hN : Squarefree N) (α β : ℕ → ℚ) {X : ℚ}
    (hplus : ∀ p ∈ N.primeFactors, β p + α p = 2)
    (hminus : ∏ p ∈ N.primeFactors, (β p - α p) = (2 : ℚ) ^ N.primeFactors.card * X) :
    ∑ d ∈ oddPrimeFactorDivisors N,
        (∏ p ∈ d.primeFactors, α p) * (∏ q ∈ (N / d).primeFactors, β q) =
      (2 : ℚ) ^ N.primeFactors.card * ((1 - X) / 2) ∧
    ∑ d ∈ evenPrimeFactorDivisors N,
        (∏ p ∈ d.primeFactors, α p) * (∏ q ∈ (N / d).primeFactors, β q) =
      (2 : ℚ) ^ N.primeFactors.card * ((1 + X) / 2) := by
  let f : ℕ → ℚ := fun d ↦ (∏ p ∈ d.primeFactors, α p) * (∏ q ∈ (N / d).primeFactors, β q)
  have hev : evenPrimeFactorDivisors N = N.divisors.filter fun d ↦ ¬ Odd d.primeFactors.card := by
    ext d; simp [evenPrimeFactorDivisors, Nat.not_odd_iff_even]
  have hp : (∑ d ∈ oddPrimeFactorDivisors N, f d) + (∑ d ∈ evenPrimeFactorDivisors N, f d) =
      (2 : ℚ) ^ N.primeFactors.card := by
    rw [hev, oddPrimeFactorDivisors, Finset.sum_filter_add_sum_filter_not]
    have h0 := sum_divisors_prod_primeFactors hN α β
    rw [Finset.prod_congr rfl fun p h ↦ show α p + β p = 2 by rw [add_comm]; exact hplus p h,
      Finset.prod_const] at h0; exact h0
  have hm : -(∑ d ∈ oddPrimeFactorDivisors N, f d) + (∑ d ∈ evenPrimeFactorDivisors N, f d) =
      (2 : ℚ) ^ N.primeFactors.card * X := by
    have h1 := sum_divisors_prod_primeFactors hN (fun p ↦ -α p) β
    rw [← Finset.sum_filter_add_sum_filter_not N.divisors (fun d ↦ Odd d.primeFactors.card)] at h1
    have hodd : ∑ d ∈ N.divisors with Odd d.primeFactors.card, (∏ p ∈ d.primeFactors, -α p) *
        (∏ q ∈ (N / d).primeFactors, β q) = -∑ d ∈ oddPrimeFactorDivisors N, f d := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [f, Finset.prod_neg, (Finset.mem_filter.mp hd).2.neg_one_pow]
    have heven : ∑ d ∈ N.divisors with ¬ Odd d.primeFactors.card, (∏ p ∈ d.primeFactors, -α p) *
        (∏ q ∈ (N / d).primeFactors, β q) = ∑ d ∈ evenPrimeFactorDivisors N, f d := by
      rw [← hev]; refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [f, Finset.prod_neg, (Finset.mem_filter.mp hd).2.neg_one_pow]
    rw [hodd, heven] at h1
    exact (show -(∑ d ∈ oddPrimeFactorDivisors N, f d) + (∑ d ∈ evenPrimeFactorDivisors N, f d) =
      ∏ p ∈ N.primeFactors, (β p - α p) by
        simpa [sub_eq_add_neg, add_comm] using h1).trans hminus
  constructor <;> linarith

private lemma prod_primeFactors_kroneckerSym (a : ℤ) {N : ℕ} (hN : Squarefree N) :
    ∏ p ∈ N.primeFactors, (TauCeti.kroneckerSym a p : ℚ) = (TauCeti.kroneckerSym a N : ℚ) := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_ne N 1 with rfl | hN1
    · simp
    · obtain ⟨p, hp, hp_dvd⟩ := Nat.exists_prime_and_dvd hN1
      set M := N / p; have hN_eq : N = p * M := (Nat.mul_div_cancel' hp_dvd).symm
      have hM_sf := hN.squarefree_of_dvd (Nat.div_dvd_of_dvd hp_dvd)
      have hpM : ¬ p ∣ M := fun h ↦
        hp.ne_one (Nat.isUnit_iff.mp (hN p (hN_eq ▸ mul_dvd_mul_left p h)))
      rw [hN_eq, primeFactors_mul_prime hp hM_sf.ne_zero, Finset.prod_insert
          (not_mem_primeFactors_of_not_dvd hpM), ih M (Nat.div_lt_self
          (Nat.pos_of_ne_zero hN.ne_zero) hp.one_lt) hM_sf, Int.natCast_mul,
        TauCeti.kroneckerSym_mul_right a (Int.natCast_ne_zero.mpr hp.ne_zero)
          (Int.natCast_ne_zero.mpr hM_sf.ne_zero), Int.cast_mul]

private lemma kroneckerSym_eq_zero_of_dvd {a b : ℤ} {p : ℕ} (hp : 1 < p) (hpa : (p : ℤ) ∣ a)
    (hpb : (p : ℤ) ∣ b) : TauCeti.kroneckerSym a b = 0 := by
  rw [TauCeti.kroneckerSym_eq_zero_iff]; intro h1
  have hpg : p ∣ Int.gcd a b := Int.dvd_gcd hpa hpb
  rw [h1] at hpg; exact hp.ne' (Nat.dvd_one.mp hpg)

private lemma odd_two_not_dvd_of_mem {N d : ℕ} (hNodd : Odd N) (hd : d ∈ N.divisors) : ¬ 2 ∣ d :=
  fun ⟨k, hk⟩ ↦ by
    obtain ⟨m, hm⟩ := (Nat.mem_divisors.mp hd).1; obtain ⟨t, ht⟩ := hNodd
    have : N = 2 * (k * m) := by rw [hm, hk]; ring
    omega

private lemma primeFactors_two_mul {N d : ℕ} (hNodd : Odd N) (hd : d ∈ N.divisors) :
    (2 * d).primeFactors = insert 2 d.primeFactors ∧ 2 ∉ d.primeFactors :=
  ⟨primeFactors_mul_prime Nat.prime_two (Nat.pos_of_mem_divisors hd).ne',
    not_mem_primeFactors_of_not_dvd (odd_two_not_dvd_of_mem hNodd hd)⟩

private lemma primeFactors_two_mul_div {N d : ℕ} (hN : N ≠ 0) (hNodd : Odd N)
    (hd : d ∈ N.divisors) :
    (2 * N / d).primeFactors = insert 2 (N / d).primeFactors ∧ 2 ∉ (N / d).primeFactors := by
  rw [Nat.mul_div_assoc 2 (Nat.mem_divisors.mp hd).1]
  exact primeFactors_two_mul hNodd
    (Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hN⟩)

private lemma pow_inv_mul_eq (s : ℕ) :
    (2 : ℚ)⁻¹ ^ s * (2 : ℚ) ^ s = 1 ∧ (2 : ℚ)⁻¹ ^ (s + 2) * (2 : ℚ) ^ s = 1 / 4 := by
  have h1 : (2 : ℚ)⁻¹ ^ s * (2 : ℚ) ^ s = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]
  exact ⟨h1, by rw [pow_add, mul_comm ((2 : ℚ)⁻¹ ^ s), mul_assoc, h1]; norm_num⟩

private lemma typeSums_of_prod_factorization {N : ℕ} (hN : Squarefree N)
    {n : ℕ} (c₁ c₂ u₂ v₂ : ℚ) (α₁ β₁ α₂ β₂ : ℕ → ℚ) {X₁ X₂ : ℚ}
    (h1 : ∀ d ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber d (N / d) n =
      c₁ * (∏ p ∈ d.primeFactors, α₁ p) * (∏ q ∈ (N / d).primeFactors, β₁ q))
    (h2 : ∀ d ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber d (2 * N / d) n =
      c₂ * u₂ * (∏ p ∈ d.primeFactors, α₂ p) * (∏ q ∈ (N / d).primeFactors, β₂ q))
    (h3 : ∀ d ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * d) (N / d) n =
      c₂ * v₂ * (∏ p ∈ d.primeFactors, α₂ p) * (∏ q ∈ (N / d).primeFactors, β₂ q))
    (hp₁ : ∀ p ∈ N.primeFactors, β₁ p + α₁ p = 2)
    (hm₁ : ∏ p ∈ N.primeFactors, (β₁ p - α₁ p) = (2 : ℚ) ^ N.primeFactors.card * X₁)
    (hp₂ : ∀ p ∈ N.primeFactors, β₂ p + α₂ p = 2)
    (hm₂ : ∏ p ∈ N.primeFactors, (β₂ p - α₂ p) = (2 : ℚ) ^ N.primeFactors.card * X₂) :
    typeSumA N n =
      c₁ * ((1 - X₁) / 2) + (3 / 4) * c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2)) ∧
    typeSumB N n =
      c₁ * ((1 - X₁) / 2) + (1 / 4) * c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2)) ∧
    typeSumC N n = (1 / 4) * c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2)) := by
  have hS1 : ∑ d ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber d (N / d) n = c₁ *
      ∑ d ∈ oddPrimeFactorDivisors N,
        (∏ p ∈ d.primeFactors, α₁ p) * (∏ q ∈ (N / d).primeFactors, β₁ q) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd ↦ by rw [h1 d hd, mul_assoc]
  have hS2 : ∑ d ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber d (2 * N / d) n =
      c₂ * u₂ * ∑ d ∈ oddPrimeFactorDivisors N,
        (∏ p ∈ d.primeFactors, α₂ p) * (∏ q ∈ (N / d).primeFactors, β₂ q) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd ↦ by rw [h2 d hd, mul_assoc]
  have hS3 : ∑ d ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * d) (N / d) n =
      c₂ * v₂ * ∑ d ∈ evenPrimeFactorDivisors N,
        (∏ p ∈ d.primeFactors, α₂ p) * (∏ q ∈ (N / d).primeFactors, β₂ q) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd ↦ by rw [h3 d hd, mul_assoc]
  obtain ⟨ho₁, _⟩ := sum_odd_even_prod_eq hN α₁ β₁ hp₁ hm₁
  obtain ⟨ho₂, he₂⟩ := sum_odd_even_prod_eq hN α₂ β₂ hp₂ hm₂
  obtain ⟨hpow, hpow2⟩ := pow_inv_mul_eq N.primeFactors.card
  refine ⟨?_, ?_, ?_⟩
  · unfold typeSumA; rw [hS1, hS2, hS3, ho₁, ho₂, he₂]
    linear_combination (c₁ * ((1 - X₁) / 2)) * hpow +
      (3 * c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2))) * hpow2
  · unfold typeSumB; rw [hS1, hS2, hS3, ho₁, ho₂, he₂]
    linear_combination (c₁ * ((1 - X₁) / 2)) * hpow +
      (c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2))) * hpow2
  · unfold typeSumC; rw [hS2, hS3, ho₂, he₂]
    linear_combination (c₂ * (u₂ * ((1 - X₂) / 2) + v₂ * ((1 + X₂) / 2))) * hpow2

private lemma typeSums_of_conductor_one {N D : ℕ} (hN : Squarefree N) (hNodd : Odd N)
    (hD₀ : D ≠ 0) (hD4 : D % 4 = 0 ∨ D % 4 = 3)
    (hf1 : ∀ Nodd ∈ oddPrimeFactorDivisors N, modifiedConductor Nodd (N / Nodd) D = 1)
    (hf2 : ∀ Nodd ∈ oddPrimeFactorDivisors N, modifiedConductor Nodd (2 * N / Nodd) D = 1)
    (hf3 : ∀ Neven ∈ evenPrimeFactorDivisors N, modifiedConductor (2 * Neven) (N / Neven) D = 1) :
    let χ := ∏ p ∈ N.primeFactors, (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ)
    let c2p := 1 + (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℚ)
    let c2m := 1 - (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℚ)
    typeSumA N D =
      TauCeti.hurwitzClassNumber D * ((1 - χ) / 2 + (3 / 8) * (c2p * (1 - χ) + c2m * (1 + χ))) ∧
    typeSumB N D =
      TauCeti.hurwitzClassNumber D * ((1 - χ) / 2 + (1 / 8) * (c2p * (1 - χ) + c2m * (1 + χ))) ∧
    typeSumC N D = TauCeti.hurwitzClassNumber D * ((1 / 8) * (c2p * (1 - χ) + c2m * (1 + χ))) := by
  let α : ℕ → ℚ := fun p ↦ 1 - (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ)
  let β : ℕ → ℚ := fun p ↦ 1 + (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ)
  have hm : ∏ p ∈ N.primeFactors, (β p - α p) = (2 : ℚ) ^ N.primeFactors.card *
      ∏ p ∈ N.primeFactors, (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ) := by
    rw [Finset.prod_congr rfl fun p _ ↦ show β p - α p = 2 *
        (TauCeti.kroneckerSym (-(D : ℤ)) p : ℚ) by dsimp only [α, β]; ring,
      Finset.prod_mul_distrib, Finset.prod_const]
  have hres := typeSums_of_prod_factorization hN (TauCeti.hurwitzClassNumber D)
    (TauCeti.hurwitzClassNumber D) (1 + (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℚ))
    (1 - (TauCeti.kroneckerSym (-(D : ℤ)) 2 : ℚ)) α β α β
    (fun d hd ↦ modifiedHurwitzClassNumber_of_conductor_one hD₀ hD4 (hf1 d hd))
    (fun d hd ↦ by
      have ⟨hpf, hn2⟩ := primeFactors_two_mul_div hN.ne_zero hNodd (Finset.mem_filter.mp hd).1
      rw [modifiedHurwitzClassNumber_of_conductor_one hD₀ hD4 (hf2 d hd), hpf,
        Finset.prod_insert hn2]; simp only [Nat.cast_ofNat]; dsimp only [α, β]; ring)
    (fun d hd ↦ by
      have ⟨hpf, hn2⟩ := primeFactors_two_mul hNodd (Finset.mem_filter.mp hd).1
      rw [modifiedHurwitzClassNumber_of_conductor_one hD₀ hD4 (hf3 d hd), hpf,
        Finset.prod_insert hn2]; simp only [Nat.cast_ofNat]; dsimp only [α, β]; ring)
    (fun p _ ↦ by dsimp only [α, β]; ring) hm (fun p _ ↦ by dsimp only [α, β]; ring) hm
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hres.1]; rw [hres.2.1]; rw [hres.2.2]] <;> ring

/-! ### Closed forms for $A_N(4), 2 B_N(0), 2 B_N(3), B_N(4d), C_N(8), C_N(8d)$ -/

/-- Evaluation of $A_N(4)$ for odd squarefree $N$:
$A_N(4) = \frac{5}{8} - \frac{1}{4}\left(\frac{-4}{N}\right)$. -/
theorem typeSumA_four {N : ℕ} (hN : Squarefree N) (hNodd : Odd N) :
    typeSumA N 4 = 5 / 8 - (1 / 4) * (TauCeti.kroneckerSym (-4) N : ℚ) := by
  have hf : ∀ N₁ N₂, modifiedConductor N₁ N₂ 4 = 1 := fun N₁ N₂ ↦ by
    simpa using modifiedConductor_pow2_mul_eq_one (N₁ := N₁) (N₂ := N₂)
      squarefree_one (Or.inl rfl) (by decide) (Or.inl rfl)
  have hA := (typeSums_of_conductor_one hN hNodd (by decide) (Or.inl rfl)
    (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _)).1
  have hk2 : TauCeti.kroneckerSym (-(4 : ℕ)) 2 = 0 := by rw [TauCeti.kroneckerSym_two_right]; decide
  rw [hA, TauCeti.hurwitzClassNumber_four, prod_primeFactors_kroneckerSym (-(4 : ℕ)) hN, hk2]
  norm_num; ring

/-- Evaluation of $2 B_N(0)$ for odd squarefree $N$:
$2 \cdot B_N(0) = \frac{N}{6} - \frac{1}{8}$. -/
theorem two_mul_typeSumB_zero {N : ℕ} (hN : Squarefree N) (hNodd : Odd N) :
    2 * typeSumB N 0 = (N : ℚ) / 6 - 1 / 8 := by
  let α : ℕ → ℚ := fun p ↦ 1 - (p : ℚ); let β : ℕ → ℚ := fun p ↦ 1 + (p : ℚ)
  have hm : ∏ p ∈ N.primeFactors, (β p - α p) = (2 : ℚ) ^ N.primeFactors.card * (N : ℚ) := by
    rw [Finset.prod_congr rfl fun p _ ↦ show β p - α p = 2 * (p : ℚ) by dsimp only [α, β]; ring,
      Finset.prod_mul_distrib, Finset.prod_const, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hN]
  rw [(typeSums_of_prod_factorization hN (-1 / 12) (-1 / 12) 3 (-1) α β α β
    (fun d _ ↦ by rw [modifiedHurwitzClassNumber_zero])
    (fun d hd ↦ by
      have ⟨hpf, hn2⟩ := primeFactors_two_mul_div hN.ne_zero hNodd (Finset.mem_filter.mp hd).1
      rw [modifiedHurwitzClassNumber_zero, hpf, Finset.prod_insert hn2]
      dsimp only [α, β]; norm_num; ring)
    (fun d hd ↦ by
      have ⟨hpf, hn2⟩ := primeFactors_two_mul hNodd (Finset.mem_filter.mp hd).1
      rw [modifiedHurwitzClassNumber_zero, hpf, Finset.prod_insert hn2]
      dsimp only [α, β]; norm_num)
    (fun p _ ↦ by dsimp only [α, β]; ring) hm (fun p _ ↦ by dsimp only [α, β]; ring) hm).2.1]
  ring

/-- Evaluation of $2 B_N(3)$ for odd squarefree $N$:
$2 \cdot B_N(3) = \frac{1}{2} - \frac{1}{6}\left(\frac{-3}{N}\right)$. -/
theorem two_mul_typeSumB_three {N : ℕ} (hN : Squarefree N) (hNodd : Odd N) :
    2 * typeSumB N 3 = 1 / 2 - (1 / 6) * (TauCeti.kroneckerSym (-3) N : ℚ) := by
  have hf : ∀ N₁ N₂, modifiedConductor N₁ N₂ 3 = 1 := fun N₁ N₂ ↦
    modifiedConductor_eq_one_of (by decide) (Or.inr rfl) fun p hp ↦ Or.inl (fun h ↦ by
      have := Nat.le_of_dvd (by decide) ((pow_dvd_pow_of_dvd (dvd_refl p) 2).trans h)
      have := (Nat.prime_of_mem_primeFactors hp).two_le; nlinarith)
  have hB := (typeSums_of_conductor_one hN hNodd (by decide) (Or.inr rfl)
    (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _)).2.1
  have hk2 : TauCeti.kroneckerSym (-(3 : ℕ)) 2 = -1 := by
    rw [TauCeti.kroneckerSym_two_right]; decide
  rw [hB, TauCeti.hurwitzClassNumber_three, prod_primeFactors_kroneckerSym (-(3 : ℕ)) hN, hk2]
  norm_num; ring

private lemma kroneckerSym_prod_eq_zero_of_dvd {N d a : ℕ} (hN : Squarefree N)
    (hd : d ∣ N) (hd1 : d ≠ 1) (ha : ∀ p ∈ d.primeFactors, (p : ℤ) ∣ -(a : ℤ)) :
    ∏ p ∈ N.primeFactors, (TauCeti.kroneckerSym (-(a : ℤ)) p : ℚ) = 0 := by
  obtain ⟨p₀, hp₀, hp₀_dvd⟩ := Nat.exists_prime_and_dvd hd1
  have hzero := kroneckerSym_eq_zero_of_dvd hp₀.one_lt (ha p₀ (Nat.mem_primeFactors.mpr
    ⟨hp₀, hp₀_dvd, fun h0 ↦ hN.ne_zero (by simpa [h0] using hd)⟩)) (dvd_refl (p₀ : ℤ))
  exact Finset.prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp₀, hp₀_dvd.trans hd, hN.ne_zero⟩)
    (by simp [hzero])

private lemma prod_factor_cond_two_eq {M : ℕ} (h2 : ¬ 2 ∣ M) (d : ℕ) :
    (∏ p ∈ M.primeFactors, (2 * (p : ℚ) * (p ^ (2 : ℕ).factorization p : ℚ) - p - 1 -
      (TauCeti.kroneckerSym (-(d : ℤ)) p : ℚ) *
        (2 * (p ^ (2 : ℕ).factorization p : ℚ) - p - 1)) / (p - 1)) =
      ∏ p ∈ M.primeFactors, (1 + (TauCeti.kroneckerSym (-(d : ℤ)) p : ℚ)) :=
  Finset.prod_congr rfl fun p hp ↦ by
    have hne : p ≠ 2 := fun h ↦ h2 (h ▸ Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.prime_two.factorization, Finsupp.single_apply, ite_eq_right hne.symm, pow_zero]
    exact modifiedHurwitzClassNumber_factor_one (Nat.prime_of_mem_primeFactors hp).ne_one _

/-- Evaluation of $B_N(4d)$ for $d \mid N$, $d \neq 1$, and odd squarefree $N$:
$B_N(4d) = \frac{3}{4} H(4d)$. -/
theorem typeSumB_four_mul {N d : ℕ} (hN : Squarefree N) (hNodd : Odd N) (hd : d ∣ N)
    (hd1 : d ≠ 1) : typeSumB N (4 * d) = (3 / 4) * TauCeti.hurwitzClassNumber (4 * d) := by
  have hd_sf := hN.squarefree_of_dvd hd
  have hd_mod2 : d % 2 = 1 := Nat.odd_iff.mp (hNodd.of_dvd_nat hd)
  have hN_mod2 : N % 2 = 1 := Nat.odd_iff.mp hNodd
  have h4d₀ : 4 * d ≠ 0 := mul_ne_zero (by decide) hd_sf.ne_zero
  have h4d4 : (4 * d) % 4 = 0 ∨ (4 * d) % 4 = 3 := Or.inl (by omega)
  have hk2 : TauCeti.kroneckerSym (-((4 * d : ℕ) : ℤ)) 2 = 0 :=
    kroneckerSym_eq_zero_of_dvd (by decide) ⟨-2 * (d : ℤ), by push_cast; ring⟩ (dvd_refl 2)
  have hk_4d : ∏ p ∈ N.primeFactors, (kroneckerSym (-((4 * d : ℕ) : ℤ)) p : ℚ) = 0 :=
    kroneckerSym_prod_eq_zero_of_dvd hN hd hd1 fun p hp ↦ (Int.natCast_dvd_natCast.mpr
      ((Nat.dvd_of_mem_primeFactors hp).trans (dvd_mul_left d 4))).neg_right
  -- Step 1: every odd-divisor pair `(x, N / x)` has modified conductor `1`.
  have hf_odd : ∀ x ∈ oddPrimeFactorDivisors N, modifiedConductor x (N / x) (4 * d) = 1 :=
    fun x hx ↦ modifiedConductor_eq_one_of h4d₀ h4d4 fun p hp ↦ by
      rcases eq_or_ne p 2 with rfl | hp2
      · rw [Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1] at hp
        have := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hp)
        omega
      · exact Or.inl fun hpsq ↦ hp2 (by
          have hp_p := Nat.prime_of_mem_primeFactors hp
          have hcop : Nat.Coprime (p ^ 2) 4 := (hp_p.coprime_iff_not_dvd.mpr fun h ↦
            hp2 ((Nat.prime_dvd_prime_iff_eq hp_p Nat.prime_two).mp
              (hp_p.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))).pow_left 2
          exact absurd (hd_sf p (by rw [← sq]; exact hcop.dvd_of_dvd_mul_left hpsq))
            (by exact hp_p.ne_one ∘ Nat.isUnit_iff.mp))
  -- Step 2: split by `d % 4 = 1` (all conductors `1`) vs `d % 4 = 3` (2N-pairs have conductor `2`).
  rcases (by omega : d % 4 = 1 ∨ d % 4 = 3) with hd14 | hd34
  · have hf2 : ∀ N₁ N₂, modifiedConductor N₁ N₂ (4 * d) = 1 := fun N₁ N₂ ↦
      modifiedConductor_pow2_mul_eq_one hd_sf (Or.inl rfl)
        (fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega) (Or.inl (by omega))
    rw [(typeSums_of_conductor_one hN hNodd h4d₀ h4d4 hf_odd
      (fun _ _ ↦ hf2 _ _) (fun _ _ ↦ hf2 _ _)).2.1, hk_4d, hk2]; norm_num; ring
  · have hd_odd : Odd d := Nat.odd_iff.mpr hd_mod2
    have hqp {x : ℕ} (hx : x ∈ N.divisors) : x ≠ 0 ∧ N / x ≠ 0 :=
      ⟨(Nat.pos_of_mem_divisors hx).ne', (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN.ne_zero)
        (Nat.mem_divisors.mp hx).1) (Nat.pos_of_mem_divisors hx)).ne'⟩
    have hf2 : ∀ x ∈ oddPrimeFactorDivisors N, modifiedConductor x (2 * N / x) (4 * d) = 2 :=
      fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).1
        rw [Nat.mul_div_assoc 2 (Nat.mem_divisors.mp hm).1]
        exact modifiedConductor_four_mul_eq_two hd_sf hd_odd hd34 ⟨x * (N / x), by ring⟩
          (mul_ne_zero (hqp hm).1 (mul_ne_zero (by decide) (hqp hm).2))
    have hf3 : ∀ x ∈ evenPrimeFactorDivisors N, modifiedConductor (2 * x) (N / x) (4 * d) = 2 :=
      fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).1
        exact modifiedConductor_four_mul_eq_two hd_sf hd_odd hd34 ⟨x * (N / x), by ring⟩
          (mul_ne_zero (mul_ne_zero (by decide) (hqp hm).1) (hqp hm).2)
    let α₁ : ℕ → ℚ := fun p ↦ 1 - (kroneckerSym (-((4 * d : ℕ) : ℤ)) p : ℚ)
    let β₁ : ℕ → ℚ := fun p ↦ 1 + (kroneckerSym (-((4 * d : ℕ) : ℤ)) p : ℚ)
    let α₂ : ℕ → ℚ := fun p ↦ 1 - (kroneckerSym (-(d : ℤ)) p : ℚ)
    let β₂ : ℕ → ℚ := fun p ↦ 1 + (kroneckerSym (-(d : ℤ)) p : ℚ)
    have hdiv2 : (4 * d) / 2 ^ 2 = d := by omega
    have hk_d : ∏ p ∈ N.primeFactors, (kroneckerSym (-(d : ℤ)) p : ℚ) = 0 :=
      kroneckerSym_prod_eq_zero_of_dvd hN hd hd1 fun p hp ↦
        (Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mem_primeFactors hp)).neg_right
    have hB := (typeSums_of_prod_factorization hN
      (hurwitzClassNumber (4 * d)) (hurwitzClassNumber d)
      (5 - (kroneckerSym (-(d : ℤ)) 2 : ℚ)) (1 - (kroneckerSym (-(d : ℤ)) 2 : ℚ)) α₁ β₁ α₂ β₂
      (fun x hx ↦ modifiedHurwitzClassNumber_of_conductor_one h4d₀ h4d4 (hf_odd x hx))
      (fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).1
        have ⟨hpf, hn2⟩ := primeFactors_two_mul_div hN.ne_zero hNodd hm
        have hnd2 := odd_two_not_dvd_of_mem hNodd (Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1, hN.ne_zero⟩)
        rw [modifiedHurwitzClassNumber_of_pos _ _ h4d₀ h4d4]; simp only [hf2 x hx, hdiv2]
        rw [hpf, Finset.prod_insert hn2, prod_factor_cond_two_eq hnd2 d,
          Nat.prime_two.factorization_self, pow_one]
        have h2f : (2 * ((2 : ℕ) : ℚ) * ((2 : ℕ) : ℚ) - ((2 : ℕ) : ℚ) - 1 -
            (kroneckerSym (-(d : ℤ)) ((2 : ℕ) : ℤ) : ℚ) *
              (2 * ((2 : ℕ) : ℚ) - ((2 : ℕ) : ℚ) - 1)) / (((2 : ℕ) : ℚ) - 1) =
            5 - (kroneckerSym (-(d : ℤ)) 2 : ℚ) := by norm_num
        rw [h2f]; dsimp only [α₂, β₂]; ring)
      (fun x hx ↦ by
        have hm := (Finset.mem_filter.mp hx).1
        have ⟨hpf, hn2⟩ := primeFactors_two_mul hNodd hm
        have hnd2 := odd_two_not_dvd_of_mem hNodd (Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1, hN.ne_zero⟩)
        rw [modifiedHurwitzClassNumber_of_pos _ _ h4d₀ h4d4]; simp only [hf3 x hx, hdiv2]
        rw [hpf, Finset.prod_insert hn2, prod_factor_cond_two_eq hnd2 d]
        simp only [Nat.cast_ofNat]; dsimp only [α₂, β₂]; ring)
      (fun p _ ↦ by dsimp only [α₁, β₁]; ring)
      (by rw [Finset.prod_congr rfl fun p _ ↦ show β₁ p - α₁ p = 2 *
            (kroneckerSym (-((4 * d : ℕ) : ℤ)) p : ℚ) by dsimp only [α₁, β₁]; ring,
          Finset.prod_mul_distrib, hk_4d, mul_zero, mul_zero])
      (fun p _ ↦ by dsimp only [α₂, β₂]; ring)
      (by rw [Finset.prod_congr rfl fun p _ ↦ show β₂ p - α₂ p = 2 *
            (kroneckerSym (-(d : ℤ)) p : ℚ) by dsimp only [α₂, β₂]; ring,
          Finset.prod_mul_distrib, hk_d, mul_zero, mul_zero])).2.1
    have hscale : hurwitzClassNumber (4 * d) =
        (3 - (kroneckerSym (-(d : ℤ)) 2 : ℚ)) * hurwitzClassNumber d := by
      have hmax : ∀ x : ℕ, x ^ 2 ∣ d → (d / x ^ 2) % 4 = 0 ∨ (d / x ^ 2) % 4 = 3 → ¬ 2 ∣ x :=
        fun x hx _ h2x ↦ by
          have := Nat.mod_eq_zero_of_dvd ((h2x.trans (dvd_pow_self x (by decide))).trans hx)
          omega
      have hstep := hurwitzClassNumber_prime_pow_succ_sub hd_sf.ne_zero (Or.inr hd34)
        Nat.prime_two hmax 0
      simp only [mul_zero, pow_zero, one_mul, show (2 : ℕ) ^ 2 = 4 from rfl] at hstep
      push_cast at hstep; linarith
    rw [hB, hscale]; ring

/-- Evaluation of $C_N(8d)$ for $d \mid N$ and odd squarefree $N$:
$C_N(8d) = \frac{1}{4} H(8d)$. -/
theorem typeSumC_eight_mul {N d : ℕ} (hN : Squarefree N) (hNodd : Odd N) (hd : d ∣ N) :
    typeSumC N (8 * d) = (1 / 4) * TauCeti.hurwitzClassNumber (8 * d) := by
  have hd_sf := hN.squarefree_of_dvd hd
  have hd_mod2 : d % 2 = 1 := Nat.odd_iff.mp (hNodd.of_dvd_nat hd)
  have hf : ∀ N₁ N₂, modifiedConductor N₁ N₂ (8 * d) = 1 := fun N₁ N₂ ↦
    modifiedConductor_pow2_mul_eq_one hd_sf (Or.inr rfl)
      (fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega) (Or.inr (by omega))
  have hC := (typeSums_of_conductor_one hN hNodd (mul_ne_zero (by decide) hd_sf.ne_zero)
    (Or.inl (by omega)) (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _) (fun _ _ ↦ hf _ _)).2.2
  have hk2 : kroneckerSym (-((8 * d : ℕ) : ℤ)) 2 = 0 :=
    kroneckerSym_eq_zero_of_dvd (by decide) ⟨-4 * (d : ℤ), by push_cast; ring⟩ (dvd_refl 2)
  rw [hC, hk2]; norm_num; ring

/-- Evaluation of $C_N(8)$ for odd squarefree $N$: $C_N(8) = \frac{1}{4}$. -/
theorem typeSumC_eight {N : ℕ} (hN : Squarefree N) (hNodd : Odd N) : typeSumC N 8 = 1 / 4 := by
  simpa [TauCeti.hurwitzClassNumber_eight] using typeSumC_eight_mul hN hNodd (one_dvd N)

/-! ### Algebraic type-number identity -/

private lemma sum_split_erase {S : Finset ℕ} {a : ℕ} (f : ℕ → ℚ) :
    ∑ n ∈ S, f n = (if a ∈ S then f a else 0) + ∑ n ∈ S.erase a, f n := by
  by_cases ha : a ∈ S
  · rw [ite_eq_left ha, Finset.add_sum_erase S f ha]
  · rw [ite_eq_right ha, zero_add, Finset.erase_eq_of_notMem ha]

private lemma sum_add_sum_comm {A B S : Finset ℕ} (f g : ℕ → ℕ → ℚ) :
    (∑ x ∈ A, ∑ d ∈ S, f x d) + (∑ y ∈ B, ∑ d ∈ S, g y d) =
      ∑ d ∈ S, ((∑ x ∈ A, f x d) + ∑ y ∈ B, g y d) := by
  rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]

private lemma lszTypeNumber_eq_expanded {N₁ N₂ : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0)
    (h4 : ¬ 4 ∣ N₁ * N₂) :
    lszTypeNumber N₁ N₂ = (2 : ℚ)⁻¹ ^ ((N₁ * N₂).primeFactors.card + 1) *
      (modifiedHurwitzClassNumber N₁ N₂ 4 + 2 * modifiedHurwitzClassNumber N₁ N₂ 3 +
        2 * modifiedHurwitzClassNumber N₁ N₂ 0 +
        (if 2 ∣ N₁ * N₂ then modifiedHurwitzClassNumber N₁ N₂ 8 +
          2 * modifiedHurwitzClassNumber N₁ N₂ 4 else 0) +
        (if 3 ∣ N₁ * N₂ then modifiedHurwitzClassNumber N₁ N₂ 12 +
          2 * modifiedHurwitzClassNumber N₁ N₂ 3 else 0) +
        ∑ n ∈ (N₁ * N₂).divisors.filter (5 ≤ ·), modifiedHurwitzClassNumber N₁ N₂ (4 * n)) := by
  set M := N₁ * N₂; have hM₀ : M ≠ 0 := mul_ne_zero hN₁ hN₂
  let inner : ℕ → ℚ := fun n ↦ ∑ r ∈ (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
    (fun r ↦ (n : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * (n : ℤ)),
      modifiedHurwitzClassNumber N₁ N₂ (4 * n - r.natAbs ^ 2)
  have h1 : inner 1 = modifiedHurwitzClassNumber N₁ N₂ 4 +
      2 * modifiedHurwitzClassNumber N₁ N₂ 3 + 2 * modifiedHurwitzClassNumber N₁ N₂ 0 := by
    have hs : (Finset.Icc (-(2 * ((1 : ℕ) : ℤ))) (2 * ((1 : ℕ) : ℤ))).filter
        (fun r ↦ ((1 : ℕ) : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * ((1 : ℕ) : ℤ)) = {-2, -1, 0, 1, 2} := by decide
    change ∑ r ∈ _, _ = _
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  have h2 : inner 2 =
      modifiedHurwitzClassNumber N₁ N₂ 8 + 2 * modifiedHurwitzClassNumber N₁ N₂ 4 := by
    have hs : (Finset.Icc (-(2 * ((2 : ℕ) : ℤ))) (2 * ((2 : ℕ) : ℤ))).filter
        (fun r ↦ ((2 : ℕ) : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * ((2 : ℕ) : ℤ)) = {-2, 0, 2} := by decide
    change ∑ r ∈ _, _ = _
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  have h3 : inner 3 =
      modifiedHurwitzClassNumber N₁ N₂ 12 + 2 * modifiedHurwitzClassNumber N₁ N₂ 3 := by
    have hs : (Finset.Icc (-(2 * ((3 : ℕ) : ℤ))) (2 * ((3 : ℕ) : ℤ))).filter
        (fun r ↦ ((3 : ℕ) : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * ((3 : ℕ) : ℤ)) = {-3, 0, 3} := by decide
    change ∑ r ∈ _, _ = _
    rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num; ring
  have h5 : ∀ n, 5 ≤ n → inner n = modifiedHurwitzClassNumber N₁ N₂ (4 * n) := fun n hn ↦ by
    have hs : (Finset.Icc (-(2 * (n : ℤ))) (2 * n)).filter
        (fun r ↦ (n : ℤ) ∣ r ∧ r ^ 2 ≤ 4 * (n : ℤ)) = {0} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
      refine ⟨fun ⟨_, hnr, hr2⟩ ↦ ?_,
        fun h ↦ by subst h; exact ⟨⟨by omega, by omega⟩, dvd_zero _, by omega⟩⟩
      by_contra hr0; have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hr0) (Int.natCast_dvd.mp hnr)
      have hsq : r.natAbs ^ 2 ≤ 4 * n := by exact_mod_cast Int.natAbs_sq r ▸ hr2
      nlinarith [Nat.pow_le_pow_left hle 2]
    simp [inner, hs]
  have hm2 : (2 ∈ M.divisors.erase 1) ↔ 2 ∣ M := by simp [Nat.mem_divisors, hM₀]
  have hm3 : (3 ∈ (M.divisors.erase 1).erase 2) ↔ 3 ∣ M := by simp [Nat.mem_divisors, hM₀]
  have hfilt : ((M.divisors.erase 1).erase 2).erase 3 = M.divisors.filter (5 ≤ ·) := by
    ext n; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter]
    refine ⟨fun ⟨_, _, _, hdvd, hnz⟩ ↦ ⟨⟨hdvd, hnz⟩, ?_⟩,
      fun ⟨⟨hdvd, hnz⟩, _⟩ ↦ ⟨by omega, by omega, by omega, hdvd, hnz⟩⟩
    have := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM₀)
    by_contra hlt; exact h4 ((show n = 4 by omega) ▸ hdvd)
  unfold lszTypeNumber; change (2 : ℚ)⁻¹ ^ (M.primeFactors.card + 1) * ∑ n ∈ M.divisors, inner n = _
  rw [← Finset.add_sum_erase _ inner (Nat.one_mem_divisors.mpr hM₀), sum_split_erase inner (a := 2),
    sum_split_erase inner (a := 3), hfilt,
    Finset.sum_congr rfl fun n hn ↦ h5 n (Finset.mem_filter.mp hn).2, h1, h2, h3]
  simp only [hm2, hm3]; ring

private lemma lszTypeNumber_two_mul_eq_expanded {N a b : ℕ} (hN₀ : N ≠ 0) (h2N : ¬ 2 ∣ N)
    (ha : a ≠ 0) (hb : b ≠ 0) (hmul : a * b = 2 * N) :
    lszTypeNumber a b = (2 : ℚ)⁻¹ ^ (N.primeFactors.card + 2) *
      (3 * modifiedHurwitzClassNumber a b 4 + 2 * modifiedHurwitzClassNumber a b 3 +
        2 * modifiedHurwitzClassNumber a b 0 + modifiedHurwitzClassNumber a b 8 +
        (if 3 ∣ N then modifiedHurwitzClassNumber a b 12 +
          2 * modifiedHurwitzClassNumber a b 3 else 0) +
        ∑ d ∈ N.divisors.filter (5 ≤ ·), modifiedHurwitzClassNumber a b (4 * d) +
        ∑ d ∈ N.divisors.erase 1, modifiedHurwitzClassNumber a b (8 * d)) := by
  have h2N_card : (2 * N).primeFactors.card = N.primeFactors.card + 1 := by
    rw [primeFactors_mul_prime Nat.prime_two hN₀,
      Finset.card_insert_of_notMem (not_mem_primeFactors_of_not_dvd h2N)]
  have h3_iff : 3 ∣ 2 * N ↔ 3 ∣ N :=
    Nat.Prime.dvd_mul Nat.prime_three |>.trans (by simp [(by decide : ¬ 3 ∣ 2)])
  have h2N_filt : ∀ f : ℕ → ℚ, ∑ n ∈ (2 * N).divisors.filter (5 ≤ ·), f (4 * n) =
      ∑ d ∈ N.divisors.filter (5 ≤ ·), f (4 * d) + ∑ d ∈ N.divisors.erase 1, f (8 * d) := fun f ↦ by
    rw [Finset.sum_filter, sum_divisors_mul_of_coprime (Nat.prime_two.coprime_iff_not_dvd.mpr h2N),
      Nat.Prime.divisors Nat.prime_two, Finset.sum_pair (by decide)]
    congr 1
    · rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun _ _ ↦ by simp
    · have hcond : ∀ y ∈ N.divisors, (if 5 ≤ 2 * y then f (4 * (2 * y)) else 0) =
          (if y ≠ 1 then f (8 * y) else 0) := fun y hy ↦ by
        have := Nat.pos_of_mem_divisors hy
        have : y ≠ 2 := fun h ↦ h2N (h ▸ (Nat.mem_divisors.mp hy).1)
        by_cases hy1 : y = 1
        · subst hy1; simp
        · rw [ite_eq_left (by omega), ite_eq_left hy1, show 4 * (2 * y) = 8 * y from by ring]
      rw [Finset.sum_congr rfl hcond, ← Finset.sum_filter]; congr 1; ext y
      simp [Finset.mem_erase, and_comm]
  have h4_2N : ¬ 4 ∣ a * b := fun h ↦ by
    have := Nat.mod_eq_zero_of_dvd h
    exact h2N (Nat.dvd_of_mod_eq_zero (by omega))
  rw [lszTypeNumber_eq_expanded ha hb h4_2N, hmul, h2N_card, ite_eq_left ⟨N, rfl⟩]
  simp only [h3_iff, h2N_filt]; ring

/-- **Algebraic type-number identity** for odd squarefree $N$. -/
theorem typeNumberFormula_sum_eq {N : ℕ} (hN : Squarefree N) (hNodd : Odd N) :
    (2 : ℚ) ^ N.primeFactors.card *
        (2 * ∑ Nodd ∈ oddPrimeFactorDivisors N, lszTypeNumber Nodd (N / Nodd) +
         ∑ Nodd ∈ oddPrimeFactorDivisors N, lszTypeNumber Nodd (2 * N / Nodd) +
         ∑ Neven ∈ evenPrimeFactorDivisors N, lszTypeNumber (2 * Neven) (N / Neven)) =
      (2 : ℚ) ^ N.primeFactors.card *
        ((N : ℚ) / 6 + 5 / 4 - (1 / 4) * (TauCeti.kroneckerSym (-4) N : ℚ) -
          (1 / 6) * (TauCeti.kroneckerSym (-3) N : ℚ) +
          (1 / 2) * (1 - (TauCeti.kroneckerSym N 3 : ℚ) ^ 2) +
          (1 / 4) * ∑ d ∈ N.divisors.erase 1,
            (3 * TauCeti.hurwitzClassNumber (4 * d) + TauCeti.hurwitzClassNumber (8 * d))) := by
  congr 1; have hN₀ := hN.ne_zero; set s := N.primeFactors.card
  have hN_mod2 : N % 2 = 1 := Nat.odd_iff.mp hNodd
  have h2N : ¬ 2 ∣ N := fun h ↦ by have := Nat.mod_eq_zero_of_dvd h; omega
  have h4N : ¬ 4 ∣ N := fun h ↦ h2N ((by decide : 2 ∣ 4).trans h)
  let S_odd : ℕ → ℚ := fun k ↦
    ∑ x ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber x (N / x) k
  let S_2N : ℕ → ℚ := fun k ↦
    ∑ x ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber x (2 * N / x) k +
      ∑ x ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * x) (N / x) k
  have hqp {x : ℕ} (hx : x ∈ N.divisors) : x ≠ 0 ∧ N / x ≠ 0 :=
    ⟨(Nat.pos_of_mem_divisors hx).ne', (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hN₀)
      (Nat.mem_divisors.mp hx).1) (Nat.pos_of_mem_divisors hx)).ne'⟩
  -- Step 1: fold the `3 ∣ N` term into `N.divisors.erase 1`.
  have hN_filt : ∀ f : ℕ → ℚ, (if 3 ∣ N then f (4 * 3) else 0) +
      ∑ d ∈ N.divisors.filter (5 ≤ ·), f (4 * d) = ∑ d ∈ N.divisors.erase 1, f (4 * d) := fun f ↦ by
    have hfilt : N.divisors.filter (5 ≤ ·) = (N.divisors.erase 1).erase 3 := by
      ext d; simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors]
      refine ⟨fun ⟨⟨hd, hnz⟩, _⟩ ↦ ⟨by omega, by omega, hd, hnz⟩, fun ⟨_, _, hd, hnz⟩ ↦ ⟨⟨hd, hnz⟩,
        by have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hN₀)
           have : d ≠ 2 := fun h ↦ h2N (h ▸ hd); have : d ≠ 4 := fun h ↦ h4N (h ▸ hd); omega⟩⟩
    have hm3 : (3 ∈ N.divisors.erase 1) ↔ 3 ∣ N := by simp [Nat.mem_divisors, hN₀]
    rw [hfilt]; simp only [← hm3, ← sum_split_erase (S := N.divisors.erase 1) (a := 3)
      (fun d ↦ f (4 * d))]
  -- Step 2: expand the odd-level sum `T_{Nodd, N/Nodd}` and the `2N`-level sums.
  have hT1 : ∑ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (N / x) = (2 : ℚ)⁻¹ ^ (s + 1) *
      (S_odd 4 + 2 * S_odd 3 + 2 * S_odd 0 + (if 3 ∣ N then S_odd 12 + 2 * S_odd 3 else 0) +
        ∑ n ∈ N.divisors.filter (5 ≤ ·), S_odd (4 * n)) := by
    have h_each : ∀ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (N / x) = _ := fun x hx ↦ by
      have hm := (Finset.mem_filter.mp hx).1
      have hmul := Nat.mul_div_cancel' (Nat.mem_divisors.mp hm).1
      rw [lszTypeNumber_eq_expanded (hqp hm).1 (hqp hm).2 (by rwa [hmul]), hmul, ite_eq_right h2N,
        add_zero]
    rw [Finset.sum_congr rfl h_each, ← Finset.mul_sum]; congr 1
    simp only [S_odd, Finset.sum_add_distrib, ← Finset.mul_sum]
    by_cases h3 : 3 ∣ N <;> simp only [h3, ite_true, ite_false, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const_zero] <;> rw [Finset.sum_comm]
  have hT23 : ∑ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (2 * N / x) +
        ∑ x ∈ evenPrimeFactorDivisors N, lszTypeNumber (2 * x) (N / x) =
      (2 : ℚ)⁻¹ ^ (s + 2) * (3 * S_2N 4 + 2 * S_2N 3 + 2 * S_2N 0 + S_2N 8 +
        (if 3 ∣ N then S_2N 12 + 2 * S_2N 3 else 0) +
        ∑ d ∈ N.divisors.filter (5 ≤ ·), S_2N (4 * d) +
        ∑ d ∈ N.divisors.erase 1, S_2N (8 * d)) := by
    have hsum1 : ∑ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (2 * N / x) =
        (2 : ℚ)⁻¹ ^ (s + 2) * ∑ x ∈ oddPrimeFactorDivisors N,
          (3 * modifiedHurwitzClassNumber x (2 * N / x) 4 +
            2 * modifiedHurwitzClassNumber x (2 * N / x) 3 +
            2 * modifiedHurwitzClassNumber x (2 * N / x) 0 +
            modifiedHurwitzClassNumber x (2 * N / x) 8 +
            (if 3 ∣ N then modifiedHurwitzClassNumber x (2 * N / x) 12 +
              2 * modifiedHurwitzClassNumber x (2 * N / x) 3 else 0) +
            ∑ d ∈ N.divisors.filter (5 ≤ ·), modifiedHurwitzClassNumber x (2 * N / x) (4 * d) +
            ∑ d ∈ N.divisors.erase 1, modifiedHurwitzClassNumber x (2 * N / x) (8 * d)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hm := (Finset.mem_filter.mp hx).1; have hd := (Nat.mem_divisors.mp hm).1
      exact lszTypeNumber_two_mul_eq_expanded hN₀ h2N (hqp hm).1
        (by rw [Nat.mul_div_assoc 2 hd]; exact mul_ne_zero (by decide) (hqp hm).2)
        (by rw [Nat.mul_div_assoc 2 hd, ← mul_assoc, mul_comm x 2, mul_assoc,
          Nat.mul_div_cancel' hd])
    have hsum2 : ∑ x ∈ evenPrimeFactorDivisors N, lszTypeNumber (2 * x) (N / x) =
        (2 : ℚ)⁻¹ ^ (s + 2) * ∑ x ∈ evenPrimeFactorDivisors N,
          (3 * modifiedHurwitzClassNumber (2 * x) (N / x) 4 +
            2 * modifiedHurwitzClassNumber (2 * x) (N / x) 3 +
            2 * modifiedHurwitzClassNumber (2 * x) (N / x) 0 +
            modifiedHurwitzClassNumber (2 * x) (N / x) 8 +
            (if 3 ∣ N then modifiedHurwitzClassNumber (2 * x) (N / x) 12 +
              2 * modifiedHurwitzClassNumber (2 * x) (N / x) 3 else 0) +
            ∑ d ∈ N.divisors.filter (5 ≤ ·), modifiedHurwitzClassNumber (2 * x) (N / x) (4 * d) +
            ∑ d ∈ N.divisors.erase 1, modifiedHurwitzClassNumber (2 * x) (N / x) (8 * d)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hm := (Finset.mem_filter.mp hx).1; have hd := (Nat.mem_divisors.mp hm).1
      exact lszTypeNumber_two_mul_eq_expanded hN₀ h2N (mul_ne_zero (by decide) (hqp hm).1)
        (hqp hm).2 (by rw [mul_assoc, Nat.mul_div_cancel' hd])
    rw [hsum1, hsum2, ← mul_add]; congr 1
    have hfold (k : ℕ) :
        (∑ x ∈ oddPrimeFactorDivisors N, modifiedHurwitzClassNumber x (2 * N / x) k) +
          ∑ x ∈ evenPrimeFactorDivisors N, modifiedHurwitzClassNumber (2 * x) (N / x) k =
        S_2N k := rfl
    have hf1 : (∑ x ∈ oddPrimeFactorDivisors N, ∑ d ∈ N.divisors.filter (5 ≤ ·),
          modifiedHurwitzClassNumber x (2 * N / x) (4 * d)) +
        ∑ y ∈ evenPrimeFactorDivisors N, ∑ d ∈ N.divisors.filter (5 ≤ ·),
          modifiedHurwitzClassNumber (2 * y) (N / y) (4 * d) =
        ∑ d ∈ N.divisors.filter (5 ≤ ·), S_2N (4 * d) := sum_add_sum_comm _ _
    have hf2 : (∑ x ∈ oddPrimeFactorDivisors N, ∑ d ∈ N.divisors.erase 1,
          modifiedHurwitzClassNumber x (2 * N / x) (8 * d)) +
        ∑ y ∈ evenPrimeFactorDivisors N, ∑ d ∈ N.divisors.erase 1,
          modifiedHurwitzClassNumber (2 * y) (N / y) (8 * d) =
        ∑ d ∈ N.divisors.erase 1, S_2N (8 * d) := sum_add_sum_comm _ _
    by_cases h3 : 3 ∣ N
    · simp only [h3, ite_true, Finset.sum_add_distrib, ← Finset.mul_sum]
      linear_combination hfold 12 + 2 * hfold 3 + 3 * hfold 4 + 2 * hfold 3 + 2 * hfold 0 +
        hfold 8 + hf1 + hf2
    · simp only [h3, ite_false, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const_zero]
      linear_combination 3 * hfold 4 + 2 * hfold 3 + 2 * hfold 0 + hfold 8 + hf1 + hf2
  -- Step 3: reassemble the expanded LSZ sum into `typeSumA`, `typeSumB`, `typeSumC`.
  have hpow_split : 2 * ((2 : ℚ)⁻¹ ^ (s + 1)) = (2 : ℚ)⁻¹ ^ s := by rw [pow_succ]; ring
  have hN_filt_odd := hN_filt S_odd; have hN_filt_2N := hN_filt S_2N
  rw [show (4 * 3 : ℕ) = 12 from rfl] at hN_filt_odd hN_filt_2N
  have hexpand : 2 * ∑ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (N / x) +
        ∑ x ∈ oddPrimeFactorDivisors N, lszTypeNumber x (2 * N / x) +
        ∑ x ∈ evenPrimeFactorDivisors N, lszTypeNumber (2 * x) (N / x) =
      typeSumA N 4 + 2 * typeSumB N 0 + 2 * typeSumB N 3 + typeSumC N 8 +
        (if 3 ∣ N then 2 * typeSumB N 3 else 0) +
        ∑ d ∈ N.divisors.erase 1, (typeSumB N (4 * d) + typeSumC N (8 * d)) := by
    have hB_eq : ∀ k, typeSumB N k = (2 : ℚ)⁻¹ ^ s * S_odd k + (2 : ℚ)⁻¹ ^ (s + 2) * S_2N k :=
      fun _ ↦ rfl
    have hC_eq : ∀ k, typeSumC N k = (2 : ℚ)⁻¹ ^ (s + 2) * S_2N k := fun _ ↦ rfl
    have hsumBC : ∑ d ∈ N.divisors.erase 1, (typeSumB N (4 * d) + typeSumC N (8 * d)) =
        (2 : ℚ)⁻¹ ^ s * ∑ d ∈ N.divisors.erase 1, S_odd (4 * d) +
        (2 : ℚ)⁻¹ ^ (s + 2) * ∑ d ∈ N.divisors.erase 1, S_2N (4 * d) +
        (2 : ℚ)⁻¹ ^ (s + 2) * ∑ d ∈ N.divisors.erase 1, S_2N (8 * d) := by
      simp only [hB_eq, hC_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [add_assoc (2 * _), hT1, hT23, ← mul_assoc, hpow_split, show typeSumA N 4 =
      (2 : ℚ)⁻¹ ^ s * S_odd 4 + 3 * (2 : ℚ)⁻¹ ^ (s + 2) * S_2N 4 from rfl,
      hB_eq 0, hB_eq 3, hC_eq 8, hsumBC]
    by_cases h3 : 3 ∣ N <;> [simp only [h3, ite_true] at hN_filt_odd hN_filt_2N ⊢;
      simp only [h3, ite_false, zero_add] at hN_filt_odd hN_filt_2N ⊢] <;>
      linear_combination (2 : ℚ)⁻¹ ^ s * hN_filt_odd + (2 : ℚ)⁻¹ ^ (s + 2) * hN_filt_2N
  -- Step 4: substitute the closed forms for `A_N`, `B_N`, `C_N` and the `3 ∣ N` indicator.
  have h3_term : (if 3 ∣ N then 2 * typeSumB N 3 else 0) =
      (1 / 2) * (1 - (kroneckerSym N 3 : ℚ) ^ 2) := by
    by_cases h3 : 3 ∣ N
    · have hk1 := kroneckerSym_eq_zero_of_dvd (a := -3) (b := N) (p := 3) (by decide) (by decide)
        (Int.natCast_dvd_natCast.mpr h3)
      have hk2 := kroneckerSym_eq_zero_of_dvd (p := 3) (by decide)
        (Int.natCast_dvd_natCast.mpr h3) (dvd_refl 3)
      rw [ite_eq_left h3, two_mul_typeSumB_three hN hNodd, hk1, hk2]; norm_num
    · have hk_ne : kroneckerSym N 3 ≠ 0 := by
        rw [ne_eq, TauCeti.kroneckerSym_eq_zero_iff, not_not]
        exact_mod_cast (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
      rcases TauCeti.kroneckerSym_trichotomy N 3 with h0 | h1 | hm1 <;>
        [exact absurd h0 hk_ne; rw [ite_eq_right h3, h1]; rw [ite_eq_right h3, hm1]] <;> norm_num
  have hsum_d : ∑ d ∈ N.divisors.erase 1, (typeSumB N (4 * d) + typeSumC N (8 * d)) = (1 / 4) *
      ∑ d ∈ N.divisors.erase 1, (3 * hurwitzClassNumber (4 * d) + hurwitzClassNumber (8 * d)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hm := Finset.mem_erase.mp hd
    rw [typeSumB_four_mul hN hNodd (Nat.mem_divisors.mp hm.2).1 hm.1,
      typeSumC_eight_mul hN hNodd (Nat.mem_divisors.mp hm.2).1]; ring
  rw [hexpand, h3_term, typeSumA_four hN hNodd, two_mul_typeSumB_zero hN hNodd,
    two_mul_typeSumB_three hN hNodd, typeSumC_eight hN hNodd, hsum_d]; ring

/-! ### Concrete modified Hurwitz class-number evaluations -/

private lemma kroneckerSym_neg_one_mul_sq {u p : ℕ} (hp : Odd p) (hu : u ≠ 0)
    (hcop : Nat.Coprime u p) (v : ℤ) (hχ : ZMod.χ₄ p = v) :
    kroneckerSym (-((u ^ 2 : ℕ) : ℤ)) p = v := by
  have hgcd : Int.gcd (u : ℤ) p = 1 := by
    rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, Int.natAbs_natCast,
      ← Nat.coprime_iff_gcd_eq_one]
  rw [show -((u ^ 2 : ℕ) : ℤ) = -1 * (u : ℤ) ^ 2 by push_cast; ring,
    TauCeti.kroneckerSym_mul_sq (Int.natCast_ne_zero.mpr hu) hgcd,
    TauCeti.kroneckerSym_eq_jacobiSym (-1) hp, jacobiSym.at_neg_one hp, hχ]

/-- Concrete evaluation $H^{(7,1)}(100) = 5$. -/
theorem modifiedHurwitzClassNumber_seven_one_100 : modifiedHurwitzClassNumber 7 1 100 = 5 := by
  have hf100 := modifiedConductor_prime_eq_one (D := 100) (by decide : Nat.Prime 7) (by decide)
    (Or.inl rfl) (by decide)
  have hf54 := modifiedConductor_prime_eq_one (D := 4) (by decide : Nat.Prime 5) (by decide)
    (Or.inl rfl) (by decide)
  have hsq := modifiedHurwitzClassNumber_prime_sq (D := 4) squarefree_one
    (by decide : Nat.Prime 5) (by decide) (Or.inr (Or.inl rfl))
  have hk45 : kroneckerSym (-4) 5 = 1 :=
    kroneckerSym_neg_one_mul_sq (u := 2) (by decide) (by decide) (by decide) 1 (by decide)
  rw [show 5 ^ 2 * 4 = 100 from rfl, modifiedHurwitzClassNumber_one_one,
    modifiedHurwitzClassNumber_one_one, TauCeti.hurwitzClassNumber_four] at hsq
  have h54 : modifiedHurwitzClassNumber (5 * 1) 1 4 = 0 := by
    rw [mul_one, modifiedHurwitzClassNumber_of_pos 5 1 (by decide) (Or.inl rfl), hf54]
    simp [(by decide : Nat.Prime 5).primeFactors, hk45]
  have h100 : hurwitzClassNumber 100 = 5 / 2 := by linarith
  have hk1007 : kroneckerSym (-100) 7 = -1 :=
    kroneckerSym_neg_one_mul_sq (u := 10) (by decide) (by decide) (by decide) (-1) (by decide)
  rw [modifiedHurwitzClassNumber_of_pos 7 1 (by decide) (Or.inl rfl), hf100]
  simp only [(by decide : Nat.Prime 7).primeFactors, Nat.primeFactors_one, Finset.prod_singleton,
    Finset.prod_empty, one_pow, Nat.div_one, h100, Nat.cast_ofNat, hk1007]; norm_num

/-- Concrete evaluation $H^{(2,1)}(4) = 1/2$. -/
theorem modifiedHurwitzClassNumber_two_one_4 : modifiedHurwitzClassNumber 2 1 4 = 1 / 2 := by
  have hf : modifiedConductor 2 1 4 = 1 := by
    simpa using modifiedConductor_pow2_mul_eq_one (N₁ := 2) (N₂ := 1)
      squarefree_one (Or.inl rfl) (by decide) (Or.inl rfl)
  have hk2 : kroneckerSym (-4) 2 = 0 := by rw [TauCeti.kroneckerSym_two_right]; decide
  rw [modifiedHurwitzClassNumber_of_pos 2 1 (by decide) (Or.inl rfl), hf]
  simp only [Nat.prime_two.primeFactors, Nat.primeFactors_one, Finset.prod_singleton,
    Finset.prod_empty, one_pow, Nat.div_one, TauCeti.hurwitzClassNumber_four, Nat.cast_ofNat, hk2]
  norm_num

/-- Concrete evaluation $H^{(3,1)}(12) = 4/3$. -/
theorem modifiedHurwitzClassNumber_three_one_12 : modifiedHurwitzClassNumber 3 1 12 = 4 / 3 := by
  have hf := modifiedConductor_prime_eq_one (D := 12) (by decide : Nat.Prime 3) (by decide)
    (Or.inl rfl) (by decide)
  have hk3 : kroneckerSym (-12) 3 = 0 :=
    kroneckerSym_eq_zero_of_dvd (by decide) (by decide) (dvd_refl 3)
  rw [modifiedHurwitzClassNumber_of_pos 3 1 (by decide) (Or.inl rfl), hf]
  simp [(by decide : Nat.Prime 3).primeFactors, TauCeti.hurwitzClassNumber_twelve, hk3]

/-- Concrete evaluation $H^{(2,1)}(0) = 1/12$. -/
theorem modifiedHurwitzClassNumber_two_one_0 : modifiedHurwitzClassNumber 2 1 0 = 1 / 12 := by
  simp only [modifiedHurwitzClassNumber_zero, Nat.prime_two.primeFactors, Nat.primeFactors_one,
    Finset.prod_singleton, Finset.prod_empty]; norm_num

/-- Concrete evaluation $H^{(2,3)}(27) = 14/3$. -/
theorem modifiedHurwitzClassNumber_two_three_27 : modifiedHurwitzClassNumber 2 3 27 = 14 / 3 := by
  have h3d : 3 ∣ modifiedConductor 2 3 27 := dvd_modifiedConductor_of (by decide) (Or.inr rfl)
    (by decide) (by rw [(by decide : Nat.Prime 3).primeFactors, primeFactors_mul_prime Nat.prime_two
      (by decide), (by decide : Nat.Prime 3).primeFactors]; exact Finset.subset_insert _ _)
    (by decide)
  have hle : (modifiedConductor 2 3 27) ^ 2 ≤ 27 :=
    Nat.le_of_dvd (by decide) (modifiedConductor_sq_dvd (by decide) (Or.inr rfl))
  obtain ⟨k, hk⟩ := h3d
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun hk' ↦ by
    have hpos := modifiedConductor_pos 2 3 27; rw [hk, hk', mul_zero] at hpos; exact hpos.false
  have hk1 : k = 1 := by nlinarith
  have hf : modifiedConductor 2 3 27 = 3 := by rw [hk, hk1, mul_one]
  have hk2 : kroneckerSym (-3) 2 = -1 := by rw [TauCeti.kroneckerSym_two_right]; decide
  have hk3 : kroneckerSym (-3) 3 = 0 :=
    kroneckerSym_eq_zero_of_dvd (by decide) (by decide) (dvd_refl 3)
  rw [modifiedHurwitzClassNumber_of_pos 2 3 (by decide) (Or.inr rfl), hf]
  simp only [Nat.prime_two.primeFactors, (by decide : Nat.Prime 3).primeFactors,
    Finset.prod_singleton, Nat.Prime.factorization_self (by decide : Nat.Prime 3),
    pow_one, Nat.cast_ofNat]
  rw [show 27 / 3 ^ 2 = 3 from rfl, TauCeti.hurwitzClassNumber_three]
  push_cast; rw [hk2, hk3]; norm_num

end PaperLib.NumberTheory.QuadraticForm
