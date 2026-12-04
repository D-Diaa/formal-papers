module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Algebra.Polynomial.Parity
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# Frobenius Digit Products, Ghioca's Hyperplane Return Set, and Weighted Vieta Maps

This module develops the algebraic constructions underlying Frobenius digit interpolation and
multiplicative split-torus return sets over rational function fields:

1. **Base-$b$ Digit Sums and Frobenius Power Sets**:
   `Nat.digits_sum_eq_one_iff`, `Nat.digits_sum_eq_two_iff`, and the canonical weighted Frobenius
   power set `Nat.frobeniusPowerSet` (`{n : ℕ | ∃ r : Fin m → ℕ, n = ∑ j, c j * q ^ r j}`).
2. **Ghioca's Odd-Characteristic Hyperplane Return Set**:
   the odd-characteristic polynomial identity `Polynomial.one_add_X_pow_add_one_sub_X_pow_eq_iff`,
   its rational-function counterparts, the explicit $3$-torus point `RatFunc.ghiocaUnit`, and the
   affine hyperplane polynomial `RatFunc.ghiocaHyperplanePoly` cutting out
   `{p ^ n₁ + p ^ n₂ | n₁ n₂ : ℕ}` (equivalently `Nat.frobeniusPowerSet p ![1, 1]`).
3. **Bivariate Frobenius Linear-Factor Products**:
   `Polynomial.frobeniusLinearFactorProd` over a finite field, its recursive base-$q$ expansion,
   monicity, outer degree, nodal evaluations at constants in `F`, splitting over domains, and
   root-form classification.
4. **Universal Weighted Vieta Maps and Linear-Shift Units**:
   `MvPolynomial.weightedVietaPoly`, `MvPolynomial.weightedVietaCoeff`,
   `MvPolynomial.weightedVietaAlgHom`, and `RatFunc.shiftUnit`.

## Main declarations

* `Nat.digits_sum_eq_one_iff`, `Nat.digits_sum_eq_two_iff`, `Nat.frobeniusPowerSet`,
  `Nat.mem_frobeniusPowerSet_iff`: base-$b$ digit-sum characterizations and Frobenius power sets.
* `Polynomial.one_add_X_pow_add_one_sub_X_pow_eq_iff`, `RatFunc.ghiocaUnit`,
  `RatFunc.ghiocaHyperplanePoly`, `RatFunc.eval_ghiocaHyperplanePoly_pow_eq_zero_iff`,
  `RatFunc.eval_ghiocaHyperplanePoly_pow_eq_zero_iff_mem_frobeniusPowerSet`: Ghioca's
  odd-characteristic polynomial and rational-function hyperplane return-set characterizations.
* `Polynomial.add_pow_card`, `Polynomial.X_add_C_pow_eq_mod_mul_expand`,
  `Polynomial.eval_C_map_expand`: Frobenius polynomial-expansion identities over finite fields and
  commutative semirings.
* `Polynomial.frobeniusLinearFactorProd`, `Polynomial.frobeniusLinearFactorProd_of_pos`,
  `Polynomial.eval_C_frobeniusLinearFactorProd`, `Polynomial.splits_map_frobeniusLinearFactorProd`:
  bivariate Frobenius linear-factor product and its evaluation and splitting laws.
* `MvPolynomial.weightedVietaPoly`, `MvPolynomial.weightedVietaCoeff`,
  `MvPolynomial.weightedVietaAlgHom`, `RatFunc.shiftUnit`: universal weighted Vieta polynomials and
  homomorphisms together with linear-shift units in `RatFunc`.
-/

@[expose] public section

section BaseDigitSumAndFrobeniusPowerSet

namespace Nat

private lemma digits_eq_zero_of_sum_eq_zero (b n : ℕ) (h : (digits b n).sum = 0) :
    n = 0 := by
  by_contra hne
  have hnil : digits b n ≠ [] := digits_ne_nil_iff_ne_zero.mpr hne
  have hlast : (digits b n).getLast hnil ≠ 0 := getLast_digit_ne_zero b hne
  have hle : (digits b n).getLast hnil ≤ (digits b n).sum :=
    List.le_sum_of_mem (List.getLast_mem hnil)
  omega

/-- A natural number `n` has base-`b` digit sum equal to `1` (`2 ≤ b`) if and only if `n = b ^ k`
for some `k : ℕ`. -/
theorem digits_sum_eq_one_iff {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    (digits b n).sum = 1 ↔ ∃ k : ℕ, n = b ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp only [digits_zero, List.sum_nil, zero_ne_one, false_iff]
      rintro ⟨k, hk⟩
      have hpos : 0 < b ^ k := Nat.pow_pos (by omega)
      omega
    · have hb1 : 1 < b := by omega
      have hdiv_lt : n / b < n := div_lt_self hn hb1
      rw [digits_of_two_le_of_pos hb hn, List.sum_cons]
      constructor
      · intro hsum
        rcases eq_zero_or_pos (n % b) with hmod0 | hmod_pos
        · rw [hmod0, zero_add] at hsum
          obtain ⟨k, hk⟩ := (ih (n / b) hdiv_lt).mp hsum
          refine ⟨k + 1, ?_⟩
          have hdiv_eq := mod_add_div n b
          rw [hmod0, zero_add, hk, ← pow_succ'] at hdiv_eq
          exact hdiv_eq.symm
        · have hmod1 : n % b = 1 := by omega
          have hdiv0 : n / b = 0 := digits_eq_zero_of_sum_eq_zero b (n / b) (by omega)
          refine ⟨0, ?_⟩
          have hdiv_eq := mod_add_div n b
          rw [hmod1, hdiv0, mul_zero, add_zero] at hdiv_eq
          rw [pow_zero]
          exact hdiv_eq.symm
      · rintro ⟨k, rfl⟩
        rcases k with _ | k
        · rw [pow_zero, mod_eq_of_lt hb1, div_eq_of_lt hb1, digits_zero, List.sum_nil, add_zero]
        · have hlt_pow : b ^ k < b ^ (k + 1) := Nat.pow_lt_pow_right hb1 (lt_succ_self k)
          rw [pow_succ', mul_mod_right, zero_add, Nat.mul_div_cancel_left _ (by omega)]
          exact (ih (b ^ k) hlt_pow).mpr ⟨k, rfl⟩

/-- A natural number `n` has base-`b` digit sum equal to `2` (`3 ≤ b`) if and only if
`n = b ^ k₁ + b ^ k₂` for some `k₁ k₂ : ℕ`. -/
theorem digits_sum_eq_two_iff {b : ℕ} (hb : 3 ≤ b) (n : ℕ) :
    (digits b n).sum = 2 ↔ ∃ k₁ k₂ : ℕ, n = b ^ k₁ + b ^ k₂ := by
  have hb2 : 2 ≤ b := by omega
  have hb1 : 1 < b := by omega
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_zero_or_pos n with rfl | hn
    · simp only [digits_zero, List.sum_nil, OfNat.zero_ne_ofNat, false_iff]
      rintro ⟨k₁, k₂, hk⟩
      have hpos : 0 < b ^ k₁ + b ^ k₂ := Nat.add_pos_left (Nat.pow_pos (by omega)) _
      omega
    · have hdiv_lt : n / b < n := div_lt_self hn hb1
      rw [digits_of_two_le_of_pos hb2 hn, List.sum_cons]
      constructor
      · intro hsum
        have hmod_le : n % b ≤ 2 := by omega
        interval_cases hmod : n % b
        · rw [zero_add] at hsum
          obtain ⟨k₁, k₂, hk⟩ := (ih (n / b) hdiv_lt).mp hsum
          refine ⟨k₁ + 1, k₂ + 1, ?_⟩
          have hdiv_eq := mod_add_div n b
          rw [hmod, zero_add, hk, mul_add, ← pow_succ', ← pow_succ'] at hdiv_eq
          exact hdiv_eq.symm
        · have hsum1 : (digits b (n / b)).sum = 1 := by omega
          obtain ⟨k, hk⟩ := (digits_sum_eq_one_iff hb2 (n / b)).mp hsum1
          refine ⟨0, k + 1, ?_⟩
          have hdiv_eq := mod_add_div n b
          rw [hmod, hk, ← pow_succ'] at hdiv_eq
          rw [pow_zero]
          exact hdiv_eq.symm
        · have hdiv0 : n / b = 0 := digits_eq_zero_of_sum_eq_zero b (n / b) (by omega)
          refine ⟨0, 0, ?_⟩
          have hdiv_eq := mod_add_div n b
          rw [hmod, hdiv0, mul_zero, add_zero] at hdiv_eq
          rw [pow_zero]
          omega
      · rintro ⟨k₁, k₂, rfl⟩
        rcases k₁ with _ | k₁ <;> rcases k₂ with _ | k₂
        · have h2 : 1 + 1 < b := by omega
          rw [pow_zero, mod_eq_of_lt h2, div_eq_of_lt h2, digits_zero, List.sum_nil, add_zero]
        · rw [pow_zero, pow_succ', add_mul_mod_self_left, mod_eq_of_lt hb1,
            add_mul_div_left _ _ (by omega), div_eq_of_lt hb1, zero_add]
          have h1 := (digits_sum_eq_one_iff hb2 (b ^ k₂)).mpr ⟨k₂, rfl⟩
          omega
        · have hcomm : b ^ (k₁ + 1) + b ^ 0 = 1 + b * b ^ k₁ := by
            rw [pow_succ', pow_zero, add_comm]
          rw [hcomm, add_mul_mod_self_left, mod_eq_of_lt hb1,
            add_mul_div_left _ _ (by omega), div_eq_of_lt hb1, zero_add]
          have h1 := (digits_sum_eq_one_iff hb2 (b ^ k₁)).mpr ⟨k₁, rfl⟩
          omega
        · have hmul : b ^ (k₁ + 1) + b ^ (k₂ + 1) = b * (b ^ k₁ + b ^ k₂) := by
            rw [pow_succ', pow_succ', mul_add]
          rw [hmul, mul_mod_right, zero_add, Nat.mul_div_cancel_left _ (by omega)]
          have hlt : b ^ k₁ + b ^ k₂ < b * (b ^ k₁ + b ^ k₂) := by
            have hpos : 0 < b ^ k₁ + b ^ k₂ := Nat.add_pos_left (Nat.pow_pos (by omega)) _
            nlinarith
          exact (ih (b ^ k₁ + b ^ k₂) (hmul ▸ hlt)).mpr ⟨k₁, k₂, rfl⟩

/-- The weighted Frobenius `q`-set `{n : ℕ | ∃ r : Fin m → ℕ, n = ∑ j, c j * q ^ r j}` associated
with base `q : ℕ` and multiplicity tuple `c : Fin m → ℕ`. -/
def frobeniusPowerSet (q : ℕ) {m : ℕ} (c : Fin m → ℕ) : Set ℕ :=
  {n : ℕ | ∃ r : Fin m → ℕ, n = ∑ j, c j * q ^ r j}

/-- Unfolding equation for `Nat.frobeniusPowerSet`. -/
theorem frobeniusPowerSet_def (q : ℕ) {m : ℕ} (c : Fin m → ℕ) :
    frobeniusPowerSet q c = {n : ℕ | ∃ r : Fin m → ℕ, n = ∑ j, c j * q ^ r j} :=
  rfl

/-- Membership characterization for `Nat.frobeniusPowerSet`: `n ∈ frobeniusPowerSet q c` if and
only if `n = ∑ j, c j * q ^ r j` for some exponent tuple `r : Fin m → ℕ`. -/
@[simp, grind =]
theorem mem_frobeniusPowerSet_iff {q m : ℕ} {c : Fin m → ℕ} {n : ℕ} :
    n ∈ frobeniusPowerSet q c ↔ ∃ r : Fin m → ℕ, n = ∑ j, c j * q ^ r j :=
  Iff.rfl

end Nat

end BaseDigitSumAndFrobeniusPowerSet

section GhiocaHyperplaneReturnSet

open scoped Polynomial RatFunc

private lemma two_ne_zero_of_odd_prime {K : Type*} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hp : p ≠ 2) : (2 : K) ≠ 0 := by
  intro h2
  have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp (by exact_mod_cast h2)
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with hp1 | rfl
  · exact (Fact.out : p.Prime).ne_one hp1
  · exact hp rfl

private lemma coeff_one_sub_X_pow {R : Type*} [CommRing R] (n k : ℕ) :
    ((1 - Polynomial.X : R[X]) ^ n).coeff k = (-1 : R) ^ k * (n.choose k : R) := by
  have hcomp : (1 - Polynomial.X : R[X]) ^ n =
      ((1 + Polynomial.X : R[X]) ^ n).comp (-Polynomial.X) := by
    rw [Polynomial.pow_comp]
    congr 1
    simp [sub_eq_add_neg]
  rw [hcomp, Polynomial.comp_neg_X_coeff, Polynomial.coeff_one_add_X_pow]

private lemma choose_not_dvd_of_lt {p d r : ℕ} (hp : p.Prime) (hd : d < p) (hr : r ≤ d) :
    ¬ p ∣ d.choose r := by
  intro hdvd
  have hfac : p ∣ d.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hr]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact not_le_of_gt hd (hp.dvd_factorial.mp hfac)

private lemma choose_not_dvd_add_mul {p d r m l : ℕ} [Fact p.Prime]
    (hd : d < p) (hr : r ≤ d) (hl : ¬ p ∣ m.choose l) :
    ¬ p ∣ (d + p * m).choose (r + p * l) := by
  have hp : p.Prime := Fact.out
  have hrp : r < p := lt_of_le_of_lt hr hd
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := d + p * m) (k := r + p * l) (p := p)
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hrp, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hd, zero_add,
    Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hrp, zero_add] at hmod
  intro hdvd
  have hdvd_prod : p ∣ d.choose r * m.choose l :=
    (Nat.ModEq.dvd_iff hmod dvd_rfl).mp hdvd
  rcases hp.dvd_mul.mp hdvd_prod with h1 | h2
  · exact choose_not_dvd_of_lt hp hd hr h1
  · exact hl h2

private lemma digits_sum_pos_iff (b n : ℕ) :
    0 < (Nat.digits b n).sum ↔ 0 < n := by
  constructor
  · intro hsum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp at hsum
    · exact hn
  · intro hn
    have hne : n ≠ 0 := hn.ne'
    have hnil : Nat.digits b n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hne
    have hlast : 0 < (Nat.digits b n).getLast hnil :=
      Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero b hne)
    exact lt_of_lt_of_le hlast (List.le_sum_of_mem (List.getLast_mem hnil))

private lemma exists_odd_lt_choose_not_dvd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {m : ℕ}
    (hodd : Odd m) (hsum : 1 < (Nat.digits p m).sum) :
    ∃ l : ℕ, 0 < l ∧ l < m ∧ Odd l ∧ ¬ p ∣ m.choose l := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1 : 1 < p := hp_prime.one_lt
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    have hm_pos : 0 < m := Odd.pos hodd
    have hdiv_lt : m / p < m := Nat.div_lt_self hm_pos hp1
    have hd_lt : m % p < p := Nat.mod_lt m hp_prime.pos
    have hdecomp : m % p + p * (m / p) = m := Nat.mod_add_div m p
    have hdig : (Nat.digits p m).sum = m % p + (Nat.digits p (m / p)).sum := by
      rw [Nat.digits_of_two_le_of_pos hp2 hm_pos, List.sum_cons]
    rcases Nat.eq_zero_or_pos (m % p) with hd0 | hd_pos
    · have hm_eq : p * (m / p) = m := by omega
      have hodd_pm : Odd (p * (m / p)) := hm_eq.symm ▸ hodd
      have hodd_div : Odd (m / p) := (Nat.odd_mul.mp hodd_pm).2
      have hsum_div : 1 < (Nat.digits p (m / p)).sum := by omega
      obtain ⟨l₀, hl₀_pos, hl₀_lt, hl₀_odd, hl₀_ndvd⟩ := ih (m / p) hdiv_lt hodd_div hsum_div
      refine ⟨p * l₀, Nat.mul_pos hp_prime.pos hl₀_pos, ?_, hp_odd.mul hl₀_odd, ?_⟩
      · have hlt_mul : p * l₀ < p * (m / p) := Nat.mul_lt_mul_of_pos_left hl₀_lt hp_prime.pos
        omega
      · have h := choose_not_dvd_add_mul (p := p) (d := 0) (r := 0) (m := m / p) (l := l₀)
          hp_prime.pos le_rfl hl₀_ndvd
        simpa only [zero_add, hm_eq] using h
    · refine ⟨1, Nat.zero_lt_one, ?_, odd_one, ?_⟩
      · rcases lt_or_eq_of_le (Nat.succ_le_of_lt hd_pos) with hd_gt1 | hd_eq1
        · omega
        · have hsum_div_pos : 0 < (Nat.digits p (m / p)).sum := by omega
          have hdiv_pos : 0 < m / p := (digits_sum_pos_iff p _).mp hsum_div_pos
          nlinarith
      · have h := choose_not_dvd_add_mul (p := p) (d := m % p) (r := 1) (m := m / p) (l := 0)
          hd_lt hd_pos (by simp [hp_prime.not_dvd_one])
        rwa [mul_zero, add_zero, hdecomp] at h

private lemma exists_even_choose_not_dvd {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    (heven : Even n) (hsum : 2 < (Nat.digits p n).sum) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Even k ∧ ¬ p ∣ n.choose k := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two hp
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1 : 1 < p := hp_prime.one_lt
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn_pos : 0 < n := (digits_sum_pos_iff p n).mp (by omega)
    have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp1
    have hd_lt : n % p < p := Nat.mod_lt n hp_prime.pos
    have hdecomp : n % p + p * (n / p) = n := Nat.mod_add_div n p
    have hdig : (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
      rw [Nat.digits_of_two_le_of_pos hp2 hn_pos, List.sum_cons]
    rcases Nat.even_or_odd (n % p) with hd_even | hd_odd
    · have heven_pm : Even (p * (n / p)) := by
        obtain ⟨u, hu⟩ := heven
        obtain ⟨v, hv⟩ := hd_even
        refine ⟨u - v, ?_⟩
        omega
      have heven_div : Even (n / p) := by
        rcases Nat.even_or_odd (n / p) with h | h
        · exact h
        · exact absurd (hp_odd.mul h) (Nat.not_odd_iff_even.mpr heven_pm)
      rcases Nat.eq_zero_or_pos (n % p) with hd0 | hd_pos
      · have hn_eq : p * (n / p) = n := by omega
        have hsum_div : 2 < (Nat.digits p (n / p)).sum := by omega
        obtain ⟨l, hl_pos, hl_lt, hl_even, hl_ndvd⟩ := ih (n / p) hdiv_lt heven_div hsum_div
        refine ⟨p * l, Nat.mul_pos hp_prime.pos hl_pos, ?_, hl_even.mul_left p, ?_⟩
        · have hlt_mul : p * l < p * (n / p) := Nat.mul_lt_mul_of_pos_left hl_lt hp_prime.pos
          omega
        · have h := choose_not_dvd_add_mul (p := p) (d := 0) (r := 0) (m := n / p) (l := l)
            hp_prime.pos le_rfl hl_ndvd
          simpa only [zero_add, hn_eq] using h
      · have hd_ge2 : 2 ≤ n % p := by
          obtain ⟨v, hv⟩ := hd_even
          omega
        refine ⟨2, by omega, ?_, even_two, ?_⟩
        · rcases lt_or_eq_of_le hd_ge2 with hd_gt2 | hd_eq2
          · omega
          · have hsum_div_pos : 0 < (Nat.digits p (n / p)).sum := by omega
            have hdiv_pos : 0 < n / p := (digits_sum_pos_iff p _).mp hsum_div_pos
            nlinarith
        · have h := choose_not_dvd_add_mul (p := p) (d := n % p) (r := 2) (m := n / p) (l := 0)
            hd_lt hd_ge2 (by simp [hp_prime.not_dvd_one])
          rwa [mul_zero, add_zero, hdecomp] at h
    · have hodd_pm : Odd (p * (n / p)) := by
        obtain ⟨u, hu⟩ := heven
        obtain ⟨v, hv⟩ := hd_odd
        refine ⟨u - v - 1, ?_⟩
        omega
      have hodd_div : Odd (n / p) := (Nat.odd_mul.mp hodd_pm).2
      have hd_pos : 1 ≤ n % p := Odd.pos hd_odd
      rcases lt_or_eq_of_le hd_pos with hd_gt1 | hd_eq1
      · have hge3 : 3 ≤ n % p := by
          obtain ⟨v, hv⟩ := hd_odd
          omega
        refine ⟨2, by omega, by omega, even_two, ?_⟩
        have h := choose_not_dvd_add_mul (p := p) (d := n % p) (r := 2) (m := n / p) (l := 0)
          hd_lt (by omega) (by simp [hp_prime.not_dvd_one])
        rwa [mul_zero, add_zero, hdecomp] at h
      · have hsum_div : 1 < (Nat.digits p (n / p)).sum := by omega
        obtain ⟨l, hl_pos, hl_lt, hl_odd, hl_ndvd⟩ :=
          exists_odd_lt_choose_not_dvd hp hodd_div hsum_div
        refine ⟨1 + p * l, by positivity, ?_, odd_one.add_odd (hp_odd.mul hl_odd), ?_⟩
        · have hmul_lt : p * l < p * (n / p) := Nat.mul_lt_mul_of_pos_left hl_lt hp_prime.pos
          omega
        · have h := choose_not_dvd_add_mul (p := p) (d := n % p) (r := 1) (m := n / p) (l := l)
            hd_lt hd_pos hl_ndvd
          rwa [hdecomp] at h

/-- Over any field `K` of odd prime characteristic `p ≠ 2`, the polynomial identity
`(1 + X) ^ n + (1 - X) ^ n = 2 + 2 * X ^ n` holds in `K[X]` if and only if `n = p ^ n₁ + p ^ n₂`
for some `n₁ n₂ : ℕ`. -/
theorem Polynomial.one_add_X_pow_add_one_sub_X_pow_eq_iff {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (n : ℕ) :
    ((1 + Polynomial.X : K[X]) ^ n + (1 - Polynomial.X : K[X]) ^ n =
      2 + 2 * (Polynomial.X : K[X]) ^ n) ↔
      ∃ n₁ n₂ : ℕ, n = p ^ n₁ + p ^ n₂ := by
  have hp_prime : p.Prime := Fact.out
  have hp_ge3 : 3 ≤ p := by
    have hp2 := hp_prime.two_le
    omega
  have h2_ne : (2 : K) ≠ 0 := two_ne_zero_of_odd_prime hp
  rw [← Nat.digits_sum_eq_two_iff hp_ge3 n]
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exfalso
      have hc0 := congrArg (fun f : K[X] ↦ f.coeff 0) h
      simp only [pow_zero, mul_one, coeff_add, AddMonoidAlgebra.coeff_one_zero,
        coeff_ofNat_zero] at hc0
      exact h2_ne (by linear_combination -hc0)
    · rcases Nat.even_or_odd n with heven | hodd
      · have hsum_pos : 0 < (Nat.digits p n).sum := (digits_sum_pos_iff p n).mpr hn_pos
        rcases lt_trichotomy (Nat.digits p n).sum 2 with hlt2 | heq2 | hgt2
        · have hsum1 : (Nat.digits p n).sum = 1 := by omega
          obtain ⟨k, rfl⟩ := (Nat.digits_sum_eq_one_iff hp_prime.two_le n).mp hsum1
          have hodd_pow : Odd (p ^ k) := (hp_prime.odd_of_ne_two hp).pow
          exact absurd hodd_pow (Nat.not_odd_iff_even.mpr heven)
        · exact heq2
        · exfalso
          obtain ⟨k, hk_pos, hk_lt, hk_even, hk_ndvd⟩ :=
            exists_even_choose_not_dvd hp heven hgt2
          have hck := congrArg (fun f : K[X] ↦ f.coeff k) h
          rw [coeff_add, coeff_one_add_X_pow, coeff_one_sub_X_pow, hk_even.neg_one_pow, one_mul,
            coeff_add, coeff_ofNat_mul, coeff_X_pow,
            ite_eq_right_iff.mpr fun h ↦ absurd h hk_lt.ne] at hck
          have hzero_k : (2 : K[X]).coeff k = 0 := by
            rw [← C_ofNat, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hk_pos.ne']
          rw [hzero_k, mul_zero, add_zero] at hck
          have h2choose : (2 : K) * (n.choose k : K) = 0 := by linear_combination hck
          have hchoose0 : (n.choose k : K) = 0 := (mul_eq_zero.mp h2choose).resolve_left h2_ne
          exact hk_ndvd ((CharP.cast_eq_zero_iff K p _).mp hchoose0)
      · exfalso
        have hcn := congrArg (fun f : K[X] ↦ f.coeff n) h
        rw [coeff_add, coeff_one_add_X_pow, coeff_one_sub_X_pow, hodd.neg_one_pow, neg_one_mul,
          Nat.choose_self, Nat.cast_one, add_neg_cancel, coeff_add, coeff_ofNat_mul,
          coeff_X_pow, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at hcn
        have hzero_n : (2 : K[X]).coeff n = 0 := by
          rw [← C_ofNat, coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne']
        rw [hzero_n, zero_add] at hcn
        exact h2_ne hcn.symm
  · intro hsum2
    obtain ⟨n₁, n₂, rfl⟩ := (Nat.digits_sum_eq_two_iff hp_ge3 n).mp hsum2
    have hfrob : ∀ x y : K[X], ∀ k : ℕ, (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) :=
      fun x y k ↦ add_pow_char_pow x y p k
    have hsub_frob : ∀ x y : K[X], ∀ k : ℕ, (x - y) ^ (p ^ k) = x ^ (p ^ k) - y ^ (p ^ k) :=
      fun x y k ↦ sub_pow_char_pow x y k
    rw [pow_add, pow_add, pow_add, hfrob, hfrob, hsub_frob, hsub_frob, one_pow, one_pow]
    ring

namespace RatFunc

/-- Over the rational function field `K⟮X⟯` of odd prime characteristic `p ≠ 2`, the identity
`(1 + X) ^ n + (1 - X) ^ n - 2 * X ^ n = 2` holds if and only if `n = p ^ n₁ + p ^ n₂` for some
`n₁ n₂ : ℕ`. -/
theorem one_add_X_pow_add_one_sub_X_pow_sub_two_X_pow_eq_two_iff {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (n : ℕ) :
    ((1 + RatFunc.X : K⟮X⟯) ^ n + (1 - RatFunc.X : K⟮X⟯) ^ n - 2 * (RatFunc.X : K⟮X⟯) ^ n = 2) ↔
      ∃ n₁ n₂ : ℕ, n = p ^ n₁ + p ^ n₂ := by
  rw [← Polynomial.one_add_X_pow_add_one_sub_X_pow_eq_iff (K := K) hp n]
  let ι : K[X] →+* K⟮X⟯ := algebraMap K[X] K⟮X⟯
  have hinj : Function.Injective ι := RatFunc.algebraMap_injective K
  have hsub : ((1 + RatFunc.X : K⟮X⟯) ^ n + (1 - RatFunc.X : K⟮X⟯) ^ n -
      2 * (RatFunc.X : K⟮X⟯) ^ n = 2) ↔
      ((1 + RatFunc.X : K⟮X⟯) ^ n + (1 - RatFunc.X : K⟮X⟯) ^ n =
        2 + 2 * (RatFunc.X : K⟮X⟯) ^ n) := by
    constructor <;> intro h <;> linear_combination h
  rw [hsub, ← hinj.eq_iff]
  simp only [ι, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, RatFunc.algebraMap_X]

/-- Over `K⟮X⟯` of odd prime characteristic `p ≠ 2`, `(1 + X) ^ n + (1 - X) ^ n - 2 * X ^ n = 2`
holds if and only if `n ∈ Nat.frobeniusPowerSet p ![1, 1]`. -/
theorem one_add_X_pow_mem_frobeniusPowerSet_iff {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (n : ℕ) :
    ((1 + RatFunc.X : K⟮X⟯) ^ n + (1 - RatFunc.X : K⟮X⟯) ^ n - 2 * (RatFunc.X : K⟮X⟯) ^ n = 2) ↔
      n ∈ Nat.frobeniusPowerSet p ![1, 1] := by
  rw [one_add_X_pow_add_one_sub_X_pow_sub_two_X_pow_eq_two_iff hp n,
    Nat.mem_frobeniusPowerSet_iff]
  constructor
  · rintro ⟨n₁, n₂, rfl⟩
    refine ⟨![n₁, n₂], ?_⟩
    simp [Fin.sum_univ_two]
  · rintro ⟨v, rfl⟩
    refine ⟨v 0, v 1, ?_⟩
    simp [Fin.sum_univ_two]

private lemma ratFunc_one_add_X_ne_zero (K : Type*) [Field K] :
    (1 + RatFunc.X : K⟮X⟯) ≠ 0 := by
  intro h
  have hpoly : (1 + Polynomial.X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by simpa [RatFunc.algebraMap_X] using h)
  have hc1 := congrArg (fun f : K[X] ↦ f.coeff 1) hpoly
  rw [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_X_one,
    Polynomial.coeff_zero] at hc1
  simp at hc1

private lemma ratFunc_one_sub_X_ne_zero (K : Type*) [Field K] :
    (1 - RatFunc.X : K⟮X⟯) ≠ 0 := by
  intro h
  have hpoly : (1 - Polynomial.X : K[X]) = 0 :=
    RatFunc.algebraMap_injective K (by simpa [RatFunc.algebraMap_X] using h)
  have hc1 := congrArg (fun f : K[X] ↦ f.coeff 1) hpoly
  rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_one,
    Polynomial.coeff_zero] at hc1
  simp at hc1

/-- Ghioca's $3$-tuple of nonzero rational functions `(1 + X, 1 - X, X) ∈ (K⟮X⟯ˣ) ^ 3` over any
field `K`. -/
noncomputable def ghiocaUnit (K : Type*) [Field K] : Fin 3 → (K⟮X⟯)ˣ :=
  ![Units.mk0 (1 + RatFunc.X) (by exact ratFunc_one_add_X_ne_zero K),
    Units.mk0 (1 - RatFunc.X) (by exact ratFunc_one_sub_X_ne_zero K),
    Units.mk0 RatFunc.X RatFunc.X_ne_zero]

/-- Unfolding equation for `RatFunc.ghiocaUnit`. -/
theorem ghiocaUnit_def (K : Type*) [Field K] (h₁ : (1 + RatFunc.X : K⟮X⟯) ≠ 0)
    (h₂ : (1 - RatFunc.X : K⟮X⟯) ≠ 0) :
    ghiocaUnit K =
      ![Units.mk0 (1 + RatFunc.X) h₁,
        Units.mk0 (1 - RatFunc.X) h₂,
        Units.mk0 RatFunc.X RatFunc.X_ne_zero] :=
  rfl

/-- Coercing the zeroth coordinate `RatFunc.ghiocaUnit K 0` to `K⟮X⟯` yields `1 + RatFunc.X`. -/
@[simp, grind =]
theorem coe_ghiocaUnit_zero (K : Type*) [Field K] :
    ((ghiocaUnit K 0 : (K⟮X⟯)ˣ) : K⟮X⟯) = 1 + RatFunc.X :=
  rfl

/-- Coercing the first coordinate `RatFunc.ghiocaUnit K 1` to `K⟮X⟯` yields `1 - RatFunc.X`. -/
@[simp, grind =]
theorem coe_ghiocaUnit_one (K : Type*) [Field K] :
    ((ghiocaUnit K 1 : (K⟮X⟯)ˣ) : K⟮X⟯) = 1 - RatFunc.X :=
  rfl

/-- Coercing the second coordinate `RatFunc.ghiocaUnit K 2` to `K⟮X⟯` yields `RatFunc.X`. -/
@[simp, grind =]
theorem coe_ghiocaUnit_two (K : Type*) [Field K] :
    ((ghiocaUnit K 2 : (K⟮X⟯)ˣ) : K⟮X⟯) = RatFunc.X :=
  rfl

/-- Ghioca's affine hyperplane polynomial `X 0 + X 1 - 2 * X 2 - 2` in
`MvPolynomial (Fin 3) K⟮X⟯`. -/
noncomputable def ghiocaHyperplanePoly (K : Type*) [Field K] :
    MvPolynomial (Fin 3) K⟮X⟯ :=
  MvPolynomial.X 0 + MvPolynomial.X 1 - 2 * MvPolynomial.X 2 - 2

/-- Unfolding equation for `RatFunc.ghiocaHyperplanePoly`. -/
theorem ghiocaHyperplanePoly_def (K : Type*) [Field K] :
    ghiocaHyperplanePoly K =
      MvPolynomial.X 0 + MvPolynomial.X 1 - 2 * MvPolynomial.X 2 - 2 :=
  rfl

/-- Evaluates `RatFunc.ghiocaHyperplanePoly K` at `v : Fin 3 → K⟮X⟯` as
`v 0 + v 1 - 2 * v 2 - 2`. -/
@[simp, grind =]
theorem eval_ghiocaHyperplanePoly {K : Type*} [Field K] (v : Fin 3 → K⟮X⟯) :
    MvPolynomial.eval v (ghiocaHyperplanePoly K) = v 0 + v 1 - 2 * v 2 - 2 := by
  simp [ghiocaHyperplanePoly_def]

/-- Evaluating `RatFunc.ghiocaHyperplanePoly` at the `n`-th power of `RatFunc.ghiocaUnit` over any
field `K` of odd prime characteristic `p ≠ 2` yields `0` if and only if `n = p ^ n₁ + p ^ n₂` for
some `n₁ n₂ : ℕ`. -/
theorem eval_ghiocaHyperplanePoly_pow_eq_zero_iff {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (n : ℕ) :
    MvPolynomial.eval (fun i : Fin 3 ↦ ((ghiocaUnit K i ^ n : (K⟮X⟯)ˣ) : K⟮X⟯))
      (ghiocaHyperplanePoly K) = 0 ↔
      ∃ n₁ n₂ : ℕ, n = p ^ n₁ + p ^ n₂ := by
  rw [← one_add_X_pow_add_one_sub_X_pow_sub_two_X_pow_eq_two_iff (K := K) hp n,
    eval_ghiocaHyperplanePoly]
  simp [sub_eq_zero]

/-- Evaluating `RatFunc.ghiocaHyperplanePoly` at the `n`-th power of `RatFunc.ghiocaUnit` over any
field `K` of odd prime characteristic `p ≠ 2` yields `0` if and only if
`n ∈ Nat.frobeniusPowerSet p ![1, 1]`. -/
theorem eval_ghiocaHyperplanePoly_pow_eq_zero_iff_mem_frobeniusPowerSet {K : Type*} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≠ 2) (n : ℕ) :
    MvPolynomial.eval (fun i : Fin 3 ↦ ((ghiocaUnit K i ^ n : (K⟮X⟯)ˣ) : K⟮X⟯))
      (ghiocaHyperplanePoly K) = 0 ↔
      n ∈ Nat.frobeniusPowerSet p ![1, 1] := by
  rw [← one_add_X_pow_mem_frobeniusPowerSet_iff (K := K) hp n, eval_ghiocaHyperplanePoly]
  simp [sub_eq_zero]

end RatFunc

end GhiocaHyperplaneReturnSet

section FrobeniusLinearFactorDefs

namespace Polynomial

/-- The bivariate Frobenius linear-factor product
`Q_n(t, Y) = ∏_{i = 0}^{L - 1} (Y + t ^ (q ^ i)) ^ d_i` in `F[X][X]`, where
`n = ∑_{i = 0}^{L - 1} d_i q ^ i` is the base-`q` expansion (`Nat.digits`) of `n` with
`q = Fintype.card F`. -/
noncomputable def frobeniusLinearFactorProd (F : Type*) [Field F] [Fintype F] (n : ℕ) : F[X][X] :=
  ((Nat.digits (Fintype.card F) n).zipIdx.map fun di ↦
    (X + C ((X : F[X]) ^ ((Fintype.card F) ^ di.2))) ^ di.1).prod

/-- Unfolding equation for `Polynomial.frobeniusLinearFactorProd`. -/
theorem frobeniusLinearFactorProd_def (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    frobeniusLinearFactorProd F n =
      ((Nat.digits (Fintype.card F) n).zipIdx.map fun di ↦
        (X + C ((X : F[X]) ^ ((Fintype.card F) ^ di.2))) ^ di.1).prod :=
  rfl

private noncomputable def frobeniusLinearFactorAux (F : Type*) [Field F] [Fintype F] :
    List ℕ → ℕ → F[X][X]
  | [], _ => 1
  | d :: tl, i =>
      (X + C ((X : F[X]) ^ ((Fintype.card F) ^ i))) ^ d *
        frobeniusLinearFactorAux F tl (i + 1)

private lemma zipIdx_prod_eq_aux (F : Type*) [Field F] [Fintype F] (l : List ℕ) (i : ℕ) :
    ((l.zipIdx i).map fun di ↦
      (X + C ((X : F[X]) ^ ((Fintype.card F) ^ di.2))) ^ di.1).prod =
      frobeniusLinearFactorAux F l i := by
  induction l generalizing i with
  | nil => rfl
  | cons d tl ih =>
    rw [List.zipIdx_cons, List.map_cons, List.prod_cons, frobeniusLinearFactorAux, ih (i + 1)]

private lemma frobeniusLinearFactorProd_eq_aux (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    frobeniusLinearFactorProd F n =
      frobeniusLinearFactorAux F (Nat.digits (Fintype.card F) n) 0 :=
  zipIdx_prod_eq_aux F _ 0

/-- At `n = 0`, `Polynomial.frobeniusLinearFactorProd F 0` equals `1`. -/
@[simp, grind =]
theorem frobeniusLinearFactorProd_zero (F : Type*) [Field F] [Fintype F] :
    frobeniusLinearFactorProd F 0 = 1 := by
  rw [frobeniusLinearFactorProd_eq_aux]
  simp [frobeniusLinearFactorAux]

private lemma map_expand_frobeniusLinearFactorAux (F : Type*) [Field F] [Fintype F]
    (l : List ℕ) (i : ℕ) :
    (frobeniusLinearFactorAux F l i).map (expand F (Fintype.card F)).toRingHom =
      frobeniusLinearFactorAux F l (i + 1) := by
  induction l generalizing i with
  | nil => simp [frobeniusLinearFactorAux]
  | cons d tl ih =>
    simp only [frobeniusLinearFactorAux, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, ih]
    congr 3
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, expand_X, ← pow_mul, ← pow_succ']

/-- Base-`q` recursive factorization of `Polynomial.frobeniusLinearFactorProd` for `0 < n`:
`Q_n(t, Y) = (Y + t) ^ (n % q) * (expand F q)_*(Q_{n / q}(t, Y))`. -/
theorem frobeniusLinearFactorProd_of_pos (F : Type*) [Field F] [Fintype F] {n : ℕ} (hn : 0 < n) :
    frobeniusLinearFactorProd F n =
      (X + C (X : F[X])) ^ (n % Fintype.card F) *
        (frobeniusLinearFactorProd F (n / Fintype.card F)).map
          (expand F (Fintype.card F)).toRingHom := by
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [frobeniusLinearFactorProd_eq_aux, Nat.digits_of_two_le_of_pos hcard hn,
    frobeniusLinearFactorAux, pow_zero, pow_one, frobeniusLinearFactorProd_eq_aux,
    map_expand_frobeniusLinearFactorAux]

private lemma monic_frobeniusLinearFactorAux (F : Type*) [Field F] [Fintype F]
    (l : List ℕ) (i : ℕ) :
    (frobeniusLinearFactorAux F l i).Monic := by
  induction l generalizing i with
  | nil => exact monic_one
  | cons d tl ih =>
    exact ((monic_X_add_C _).pow d).mul (ih (i + 1))

private lemma natDegree_frobeniusLinearFactorAux (F : Type*) [Field F] [Fintype F]
    (l : List ℕ) (i : ℕ) :
    (frobeniusLinearFactorAux F l i).natDegree = l.sum := by
  induction l generalizing i with
  | nil => simp [frobeniusLinearFactorAux]
  | cons d tl ih =>
    have hm1 : ((X + C ((X : F[X]) ^ ((Fintype.card F) ^ i))) ^ d).Monic :=
      (monic_X_add_C _).pow d
    have hm2 : (frobeniusLinearFactorAux F tl (i + 1)).Monic :=
      monic_frobeniusLinearFactorAux F tl (i + 1)
    rw [frobeniusLinearFactorAux, hm1.natDegree_mul hm2, natDegree_pow_X_add_C,
      ih (i + 1), List.sum_cons]

/-- `Polynomial.frobeniusLinearFactorProd` is monic in the outer variable `Y`. -/
theorem monic_frobeniusLinearFactorProd (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (frobeniusLinearFactorProd F n).Monic := by
  rw [frobeniusLinearFactorProd_eq_aux]
  exact monic_frobeniusLinearFactorAux F _ 0

/-- The outer natural degree of `Polynomial.frobeniusLinearFactorProd F n` equals the sum of the
base-`Fintype.card F` digits of `n`. -/
@[simp, grind =]
theorem natDegree_frobeniusLinearFactorProd (F : Type*) [Field F] [Fintype F] (n : ℕ) :
    (frobeniusLinearFactorProd F n).natDegree = (Nat.digits (Fintype.card F) n).sum := by
  rw [frobeniusLinearFactorProd_eq_aux]
  exact natDegree_frobeniusLinearFactorAux F _ 0

/-- The Frobenius identity for polynomials over a finite field `F`: raising a sum in `F[X]` to the
power `Fintype.card F` distributes over addition. -/
theorem add_pow_card {F : Type*} [Field F] [Fintype F] (x y : F[X]) :
    (x + y) ^ Fintype.card F = x ^ Fintype.card F + y ^ Fintype.card F := by
  obtain ⟨p, _⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨e, _, hcard⟩ := FiniteField.card F p
  rw [hcard]
  exact add_pow_char_pow x y p e

/-- Base-`q` splitting of `(X + C a) ^ n` over a finite field `F` of cardinality
`q = Fintype.card F`: `(X + C a) ^ n` factors as `(X + C a) ^ (n % q)` times
`expand F q ((X + C a) ^ (n / q))`. -/
theorem X_add_C_pow_eq_mod_mul_expand {F : Type*} [Field F] [Fintype F] (a : F) (n : ℕ) :
    (X + C a : F[X]) ^ n =
      (X + C a : F[X]) ^ (n % Fintype.card F) *
        expand F (Fintype.card F) ((X + C a : F[X]) ^ (n / Fintype.card F)) := by
  conv_lhs => rw [← Nat.mod_add_div n (Fintype.card F), pow_add, pow_mul]
  congr 1
  rw [add_pow_card, ← C_pow, FiniteField.pow_card, map_pow, map_add, expand_X, expand_C]

/-- Mapping coefficients of a bivariate polynomial `P : R[X][X]` by `Polynomial.expand R q`
commutes with evaluating the outer variable at a constant polynomial `C a`. -/
theorem eval_C_map_expand {R : Type*} [CommSemiring R] {q : ℕ} (P : R[X][X]) (a : R) :
    (P.map (expand R q).toRingHom).eval (C a) = expand R q (P.eval (C a)) := by
  have hca : (C a : R[X]) = (expand R q).toRingHom (C a) := by simp
  conv_lhs => rw [hca]
  exact eval_map_apply (expand R q).toRingHom (C a)

/-- Evaluating the outer variable of `Polynomial.frobeniusLinearFactorProd F n` at `C a` (`a : F`)
yields `(X + C a) ^ n`. -/
@[simp, grind =]
theorem eval_C_frobeniusLinearFactorProd {F : Type*} [Field F] [Fintype F] (n : ℕ) (a : F) :
    (frobeniusLinearFactorProd F n).eval (C a) = (X + C a : F[X]) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hdiv_lt : n / Fintype.card F < n := Nat.div_lt_self hn Fintype.one_lt_card
      rw [frobeniusLinearFactorProd_of_pos F hn, eval_mul, eval_pow, eval_add, eval_X, eval_C,
        add_comm (C a), eval_C_map_expand, ih _ hdiv_lt, ← X_add_C_pow_eq_mod_mul_expand]

/-- Evaluating the outer variable of `Polynomial.frobeniusLinearFactorProd F n` at `0` yields
`X ^ n`. -/
@[simp, grind =]
theorem eval_zero_frobeniusLinearFactorProd {F : Type*} [Field F] [Fintype F] (n : ℕ) :
    (frobeniusLinearFactorProd F n).eval 0 = (X : F[X]) ^ n := by
  simpa using eval_C_frobeniusLinearFactorProd (F := F) n 0

/-- Specializing `Polynomial.frobeniusLinearFactorProd` along any ring homomorphism
`φ : F[X] →+* R` and evaluating at `φ (C a)` (`a : F`) yields `(φ X + φ (C a)) ^ n`. -/
theorem eval_map_frobeniusLinearFactorProd {F : Type*} [Field F] [Fintype F]
    {R : Type*} [CommRing R] (φ : F[X] →+* R) (n : ℕ) (a : F) :
    ((frobeniusLinearFactorProd F n).map φ).eval (φ (C a)) =
      (φ X + φ (C a)) ^ n := by
  rw [eval_map_apply, eval_C_frobeniusLinearFactorProd, map_pow, map_add]

private lemma splits_frobeniusLinearFactorAux (F : Type*) [Field F] [Fintype F]
    {R : Type*} [CommRing R] [IsDomain R] (φ : F[X] →+* R) (l : List ℕ) (i : ℕ) :
    ((frobeniusLinearFactorAux F l i).map φ).Splits := by
  induction l generalizing i with
  | nil => simp [frobeniusLinearFactorAux]
  | cons d tl ih =>
    simp only [frobeniusLinearFactorAux, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    have hlin : (X + C (φ (X ^ Fintype.card F ^ i))).Splits :=
      Splits.of_natDegree_le_one_of_monic (by rw [natDegree_X_add_C]) (monic_X_add_C _)
    have hm1 : ((X + C (φ (X ^ Fintype.card F ^ i))) ^ d).Monic :=
      (monic_X_add_C _).pow d
    have hm2 : ((frobeniusLinearFactorAux F tl (i + 1)).map φ).Monic :=
      (monic_frobeniusLinearFactorAux F tl (i + 1)).map φ
    nontriviality R
    exact (splits_mul hm1.ne_zero hm2.ne_zero).mpr ⟨hlin.pow d, ih (i + 1)⟩

/-- For any integral domain `R` and ring homomorphism `φ : F[X] →+* R`, the mapped image of
`Polynomial.frobeniusLinearFactorProd` under `Polynomial.map` splits completely into monic linear
factors in `R[X]`. -/
theorem splits_map_frobeniusLinearFactorProd (F : Type*) [Field F] [Fintype F]
    {R : Type*} [CommRing R] [IsDomain R] (φ : F[X] →+* R) (n : ℕ) :
    ((frobeniusLinearFactorProd F n).map φ).Splits := by
  rw [frobeniusLinearFactorProd_eq_aux]
  exact splits_frobeniusLinearFactorAux F φ _ 0

private lemma isRoot_frobeniusLinearFactorAux_iff {F : Type*} [Field F] [Fintype F]
    {R : Type*} [CommRing R] [IsDomain R] (φ : F[X] →+* R) (l : List ℕ) (i : ℕ) (z : R) :
    ((frobeniusLinearFactorAux F l i).map φ).eval (-z) = 0 ↔
      ∃ j : Fin l.length, 0 < l.get j ∧ z = φ (X ^ (Fintype.card F ^ (i + j.1))) := by
  induction l generalizing i with
  | nil => simp [frobeniusLinearFactorAux]
  | cons d tl ih =>
    simp only [frobeniusLinearFactorAux, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_mul,
      eval_pow, eval_add, eval_X, eval_C, mul_eq_zero, pow_eq_zero_iff', neg_add_eq_zero,
      ih (i + 1)]
    constructor
    · rintro (⟨rfl, hd⟩ | ⟨j, hj, hz⟩)
      · refine ⟨⟨0, Nat.zero_lt_succ _⟩, Nat.pos_of_ne_zero hd, ?_⟩
        simp
      · refine ⟨j.succ, hj, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 j.1] using hz
    · rintro ⟨⟨_ | k, hk⟩, hj, hz⟩
      · left
        refine ⟨?_, (by simpa using hj : 0 < d).ne'⟩
        simpa using hz
      · right
        refine ⟨⟨k, Nat.lt_of_succ_lt_succ hk⟩, by simpa using hj, ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hz

/-- Over an integral domain `R` and ring homomorphism `φ : F[X] →+* R`, an element `-z : R` is a
root of `(frobeniusLinearFactorProd F n).map φ` only if `z = φ X ^ (Fintype.card F ^ r)` for some
`r : ℕ`. -/
theorem exists_pow_eq_of_eval_neg_map_frobeniusLinearFactorProd_eq_zero
    {F : Type*} [Field F] [Fintype F] {R : Type*} [CommRing R] [IsDomain R]
    (φ : F[X] →+* R) {n : ℕ} {z : R}
    (hz : ((frobeniusLinearFactorProd F n).map φ).eval (-z) = 0) :
    ∃ r : ℕ, z = φ X ^ (Fintype.card F ^ r) := by
  rw [frobeniusLinearFactorProd_eq_aux, isRoot_frobeniusLinearFactorAux_iff] at hz
  obtain ⟨j, _, rfl⟩ := hz
  exact ⟨j.1, by simp [map_pow]⟩

end Polynomial

end FrobeniusLinearFactorDefs

section WeightedVietaDefs

open scoped Polynomial

namespace MvPolynomial

/-- The universal weighted Vieta polynomial
`Φ_c(Z)(Y) = ∏ j : Fin m, (Y + Z_j) ^ c j` in `(MvPolynomial (Fin m) R)[X]` associated with a
multiplicity tuple `c : Fin m → ℕ` over a commutative semiring `R`. -/
noncomputable def weightedVietaPoly (R : Type*) [CommSemiring R] {m : ℕ}
    (c : Fin m → ℕ) : (MvPolynomial (Fin m) R)[X] :=
  ∏ j : Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X j)) ^ c j

/-- Unfolding equation for `MvPolynomial.weightedVietaPoly`. -/
theorem weightedVietaPoly_def (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) :
    weightedVietaPoly R c =
      ∏ j : Fin m, (Polynomial.X + Polynomial.C (MvPolynomial.X j)) ^ c j :=
  rfl

/-- At the zero multiplicity tuple, `MvPolynomial.weightedVietaPoly R 0` equals `1`. -/
@[simp, grind =]
theorem weightedVietaPoly_zero (R : Type*) [CommSemiring R] {m : ℕ} :
    weightedVietaPoly R (0 : Fin m → ℕ) = 1 := by
  simp [weightedVietaPoly_def]

/-- `MvPolynomial.weightedVietaPoly` is monic over any commutative semiring `R`. -/
theorem monic_weightedVietaPoly (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) :
    (weightedVietaPoly R c).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_add_C _).pow (c j)

/-- Over any nontrivial commutative semiring `R`, `MvPolynomial.weightedVietaPoly R c` has
`natDegree` equal to `∑ j, c j`. -/
@[simp, grind =]
theorem natDegree_weightedVietaPoly (R : Type*) [CommSemiring R] [Nontrivial R] {m : ℕ}
    (c : Fin m → ℕ) :
    (weightedVietaPoly R c).natDegree = ∑ j, c j := by
  rw [weightedVietaPoly_def, Polynomial.natDegree_prod_of_monic _ _
    fun j _ ↦ (Polynomial.monic_X_add_C _).pow (c j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.natDegree_pow_X_add_C]

/-- Mapping the coefficients of `MvPolynomial.weightedVietaPoly R c` by `MvPolynomial.aeval z`
specializes it to `∏ j, (X + C (z j)) ^ c j`. -/
@[simp, grind =]
theorem map_aeval_weightedVietaPoly {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {m : ℕ} (c : Fin m → ℕ) (z : Fin m → A) :
    (weightedVietaPoly R c).map (↑(MvPolynomial.aeval (R := R) z) : MvPolynomial (Fin m) R →+* A) =
      ∏ j : Fin m, (Polynomial.X + Polynomial.C (z j)) ^ c j := by
  simp [weightedVietaPoly_def, Polynomial.map_prod]

/-- The `k`-th lower-degree coefficient `(weightedVietaPoly R c).coeff k.1` in
`MvPolynomial (Fin m) R` for `k : Fin (∑ j, c j)`. -/
noncomputable def weightedVietaCoeff (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ)
    (k : Fin (∑ j, c j)) : MvPolynomial (Fin m) R :=
  (weightedVietaPoly R c).coeff k.1

/-- Unfolding equation for `MvPolynomial.weightedVietaCoeff`. -/
theorem weightedVietaCoeff_def (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ)
    (k : Fin (∑ j, c j)) :
    weightedVietaCoeff R c k = (weightedVietaPoly R c).coeff k.1 :=
  rfl

/-- Evaluating `MvPolynomial.weightedVietaCoeff R c k` at `z : Fin m → A` extracts the `k`-th
coefficient of `∏ j, (X + C (z j)) ^ c j`. -/
@[simp, grind =]
theorem aeval_weightedVietaCoeff {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {m : ℕ} (c : Fin m → ℕ) (z : Fin m → A) (k : Fin (∑ j, c j)) :
    MvPolynomial.aeval z (weightedVietaCoeff R c k) =
      (∏ j : Fin m, (Polynomial.X + Polynomial.C (z j)) ^ c j).coeff k.1 := by
  rw [weightedVietaCoeff_def, ← map_aeval_weightedVietaPoly (R := R), Polynomial.coeff_map,
    RingHom.coe_coe]

/-- Monic coefficient expansion of `MvPolynomial.weightedVietaPoly`:
`weightedVietaPoly R c = X ^ (∑ j, c j) + ∑ k, C (weightedVietaCoeff R c k) * X ^ k.1`. -/
theorem weightedVietaPoly_eq_X_pow_add_sum (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) :
    weightedVietaPoly R c =
      Polynomial.X ^ (∑ j, c j) +
        ∑ k : Fin (∑ j, c j), Polynomial.C (weightedVietaCoeff R c k) * Polynomial.X ^ k.1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have hdeg : (weightedVietaPoly R c).natDegree = ∑ j, c j := natDegree_weightedVietaPoly R c
    have hmonic : (weightedVietaPoly R c).Monic := monic_weightedVietaPoly R c
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (weightedVietaPoly R c), hdeg,
      Finset.sum_range_succ, ← hdeg, hmonic.coeff_natDegree, map_one, one_mul, hdeg,
      ← Fin.sum_univ_eq_sum_range, add_comm]
    rfl

/-- Whenever `0 < c j`, `-MvPolynomial.X j` is a root of `weightedVietaPoly R c`. -/
theorem eval_neg_X_weightedVietaPoly (R : Type*) [CommRing R] {m : ℕ} {c : Fin m → ℕ}
    (j : Fin m) (hj : 0 < c j) :
    (weightedVietaPoly R c).eval (-MvPolynomial.X j) = 0 := by
  rw [weightedVietaPoly_def, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    neg_add_cancel, zero_pow hj.ne']

/-- The universal weighted Vieta `R`-algebra homomorphism
`MvPolynomial (Fin (∑ j, c j)) R →ₐ[R] MvPolynomial (Fin m) R` sending `X k` to
`weightedVietaCoeff R c k`. -/
noncomputable def weightedVietaAlgHom (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) :
    MvPolynomial (Fin (∑ j, c j)) R →ₐ[R] MvPolynomial (Fin m) R :=
  MvPolynomial.aeval (weightedVietaCoeff R c)

/-- Unfolding equation for `MvPolynomial.weightedVietaAlgHom`. -/
theorem weightedVietaAlgHom_def (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) :
    weightedVietaAlgHom R c = MvPolynomial.aeval (weightedVietaCoeff R c) :=
  rfl

/-- `MvPolynomial.weightedVietaAlgHom R c` maps the `k`-th variable `MvPolynomial.X k` to
`weightedVietaCoeff R c k`. -/
@[simp, grind =]
theorem weightedVietaAlgHom_X (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ)
    (k : Fin (∑ j, c j)) :
    weightedVietaAlgHom R c (MvPolynomial.X k) = weightedVietaCoeff R c k := by
  simp [weightedVietaAlgHom_def]

/-- `MvPolynomial.weightedVietaAlgHom` fixes scalar constants `MvPolynomial.C r`. -/
theorem weightedVietaAlgHom_C (R : Type*) [CommSemiring R] {m : ℕ} (c : Fin m → ℕ) (r : R) :
    weightedVietaAlgHom R c (MvPolynomial.C r) = MvPolynomial.C r := by
  simp [weightedVietaAlgHom_def]

/-- Composing `MvPolynomial.aeval z` with `MvPolynomial.weightedVietaAlgHom R c` evaluates a
polynomial `f` at the lower-degree coefficients of `∏ j, (X + C (z j)) ^ c j`. -/
@[simp, grind =]
theorem aeval_comp_weightedVietaAlgHom {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {m : ℕ} (c : Fin m → ℕ) (z : Fin m → A) (f : MvPolynomial (Fin (∑ j, c j)) R) :
    MvPolynomial.aeval z (weightedVietaAlgHom R c f) =
      MvPolynomial.aeval
        (fun k : Fin (∑ j, c j) ↦
          (∏ j : Fin m, (Polynomial.X + Polynomial.C (z j)) ^ c j).coeff k.1) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp]

end MvPolynomial

end WeightedVietaDefs

section RatFuncShiftUnit

open scoped Polynomial RatFunc

namespace RatFunc

private lemma ratFunc_X_add_C_ne_zero {K : Type*} [Field K] (a : K) :
    RatFunc.X + RatFunc.C a ≠ 0 := by
  intro h
  have hpoly : (Polynomial.X + Polynomial.C a : K[X]) = 0 := by
    apply RatFunc.algebraMap_injective K
    simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h
  exact (Polynomial.monic_X_add_C a).ne_zero hpoly

/-- The linear-shift unit `X + C a ∈ K⟮X⟯ˣ` in the rational function field `K⟮X⟯` over a field `K`
associated with a constant `a : K`. -/
noncomputable def shiftUnit {K : Type*} [Field K] (a : K) : (K⟮X⟯)ˣ :=
  Units.mk0 (RatFunc.X + RatFunc.C a) (by exact ratFunc_X_add_C_ne_zero a)

/-- Unfolding equation for `RatFunc.shiftUnit`. -/
theorem shiftUnit_def {K : Type*} [Field K] (a : K) (ha : RatFunc.X + RatFunc.C a ≠ 0) :
    shiftUnit a = Units.mk0 (RatFunc.X + RatFunc.C a) ha :=
  rfl

/-- Coercing `RatFunc.shiftUnit a` to `K⟮X⟯` yields `RatFunc.X + RatFunc.C a`. -/
@[simp, grind =]
theorem coe_shiftUnit {K : Type*} [Field K] (a : K) :
    ((shiftUnit a : (K⟮X⟯)ˣ) : K⟮X⟯) = RatFunc.X + RatFunc.C a :=
  rfl

/-- At `a = 0`, `RatFunc.shiftUnit 0` coerces to `RatFunc.X`. -/
theorem coe_shiftUnit_zero (K : Type*) [Field K] :
    ((shiftUnit (0 : K) : (K⟮X⟯)ˣ) : K⟮X⟯) = RatFunc.X := by
  simp

/-- Raising `RatFunc.shiftUnit a` to the `n`-th power coerces to
`algebraMap K[X] K⟮X⟯ ((X + C a) ^ n)`. -/
theorem coe_shiftUnit_pow {K : Type*} [Field K] (a : K) (n : ℕ) :
    (((shiftUnit a ^ n : (K⟮X⟯)ˣ) : K⟮X⟯)) =
      algebraMap K[X] K⟮X⟯ ((Polynomial.X + Polynomial.C a) ^ n) := by
  rw [Units.val_pow_eq_pow_val, coe_shiftUnit, map_pow, map_add,
    RatFunc.algebraMap_X, RatFunc.algebraMap_C]

end RatFunc

end RatFuncShiftUnit
