module

public import PaperLib.Combinatorics.Enumerative.LucasAnalogue.Basic
public import PaperLib.Combinatorics.Enumerative.Narayana

/-!
# Lucasnomials, Lucas--Catalan Elements, and Lucas--Narayana Elements

This module develops characteristic-free generalized Lucas binomial coefficients
(`PaperLib.Combinatorics.lucasnomial`), Lucas--Catalan elements
(`PaperLib.Combinatorics.lucasCatalan`), and Lucas--Narayana elements
(`PaperLib.Combinatorics.lucasNarayana`) over arbitrary semirings, together with their universal
polynomial lifts in `ℕ[s, t]` and `ℤ[s, t]`, division-free factorial and product identities,
rational quotient identities in `FractionRing (MvPolynomial (Fin 2) ℤ)`, symmetries, and
specializations to ordinary binomial coefficients, Gaussian $q$-binomials, Fibonomials, Catalan
numbers, and Narayana numbers.

## Main declarations

* `PaperLib.Combinatorics.lucasnomial`, `PaperLib.Combinatorics.lucasnomialPoly`,
  `PaperLib.Combinatorics.lucasnomialPolyInt`,
  `PaperLib.Combinatorics.lucasnomial_mul_lucastorial_mul_lucastorial`,
  `PaperLib.Combinatorics.algebraMap_lucasnomialPolyInt_eq_div`,
  `PaperLib.Combinatorics.lucasnomial_eq_div`, `PaperLib.Combinatorics.lucasnomial_sub_self`,
  `PaperLib.Combinatorics.lucasnomial_succ_succ_dual`,
  `PaperLib.Combinatorics.lucasnomial_two_neg_one`,
  `PaperLib.Combinatorics.lucasnomial_one_add_neg`,
  `PaperLib.Combinatorics.lucasnomial_one_one_mul_fib_prod`:
  characteristic-free Lucasnomials, universal bivariate polynomials, factorial and quotient
  identities, symmetry, dual recurrence, and classical specializations.
* `PaperLib.Combinatorics.lucasCatalan`, `PaperLib.Combinatorics.lucasCatalanPoly`,
  `PaperLib.Combinatorics.lucasCatalanPolyInt`,
  `PaperLib.Combinatorics.lucasSeq_succ_mul_lucasCatalan`,
  `PaperLib.Combinatorics.algebraMap_lucasCatalanPolyInt_eq_div`,
  `PaperLib.Combinatorics.lucasCatalan_eq_div`,
  `PaperLib.Combinatorics.lucasCatalan_two_neg_one`:
  characteristic-free Lucas--Catalan elements, division-free and rational quotient
  characterizations, and specialization to `catalan`.
* `PaperLib.Combinatorics.lucasNarayana`, `PaperLib.Combinatorics.lucasNarayanaPoly`,
  `PaperLib.Combinatorics.lucasNarayanaPolyInt`,
  `PaperLib.Combinatorics.lucasSeq_mul_lucasNarayana`,
  `PaperLib.Combinatorics.algebraMap_lucasNarayanaPolyInt_eq_div`,
  `PaperLib.Combinatorics.lucasNarayana_eq_div`, `PaperLib.Combinatorics.lucasNarayana_symm`,
  `PaperLib.Combinatorics.lucasNarayana_two_neg_one`:
  characteristic-free Lucas--Narayana elements, the Garrett--Killpatrick identity, palindromic
  symmetry, and specialization to `PaperLib.Nat.narayanaNumber`.

## References

* B. E. Sagan and C. D. Savage, *Combinatorial interpretations of binomial coefficient analogues
  related to Lucas sequences*, Integers 10 (2010), A52, DOI 10.1515/integ.2010.052.
* C. Bennett, J. Carrillo, J. Machacek, and B. E. Sagan, *Combinatorial interpretations
  of Lucas analogues of binomial coefficients and Catalan numbers*, Annals of Combinatorics
  (2020), DOI 10.1007/s00026-020-00500-9.
* K. C. Garrett and K. Killpatrick, *A combinatorial proof of a formula for the Lucas--Narayana
  polynomials*, Discrete Mathematics (2022), DOI 10.1016/j.disc.2022.113077.
* T. Koshy, *Fibonacci and Lucas Numbers with Applications*, Wiley, 2001,
  DOI 10.1002/9781118033067.
* A. T. Benjamin and J. J. Quinn, *Proofs that Really Count*, Mathematical Association of America,
  2003, DOI 10.5948/9781614442080.
* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  DOI 10.1017/cbo9780511805967.
-/

public section

namespace PaperLib

namespace Combinatorics

private lemma eval₂_lucas_eq {R : Type*} [CommSemiring R] (s t : R)
    {p q : MvPolynomial (Fin 2) ℕ}
    (h : MvPolynomial.map Int.ofNatHom p = MvPolynomial.map Int.ofNatHom q) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] p =
      MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] q :=
  congrArg (MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t])
    (MvPolynomial.map_injective (Int.ofNatHom : ℕ →+* ℤ) Nat.cast_injective h)

private lemma lucastorial_X_ne_zero (m : ℕ) :
    lucastorial (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) m ≠ 0 := by
  rw [← lucastorialPolyInt_def]
  exact lucastorialPolyInt_ne_zero m

/-! ### Characteristic-Free Lucasnomials -/

section LucasnomialSemiring

variable {R : Type*} [Semiring R]

/-- The characteristic-free Lucasnomial `{n choose k}_{s, t}` over a semiring `R`, defined
recursively by `{n choose 0} = 1`, `{0 choose k + 1} = 0`, `{n + 1 choose n + 1} = 1`, and
`{n + 1 choose k + 1} = {k + 2} * {n choose k + 1} + t * {n - k - 1} * {n choose k}` for
`n ≠ k`. -/
def lucasnomial (s t : R) : ℕ → ℕ → R
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    if n = k then 1
    else lucasSeq s t (k + 2) * lucasnomial s t n (k + 1) +
      t * lucasSeq s t (n - k - 1) * lucasnomial s t n k

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasnomial`. -/
theorem lucasnomial_def (s t : R) (n k : ℕ) :
    lucasnomial s t n k =
      match n, k with
      | _, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, k + 1 =>
        if n = k then 1
        else lucasSeq s t (k + 2) * lucasnomial s t n (k + 1) +
          t * lucasSeq s t (n - k - 1) * lucasnomial s t n k := by
  cases n <;> cases k <;> rfl

@[simp, grind =]
theorem lucasnomial_zero_right (s t : R) (n : ℕ) : lucasnomial s t n 0 = 1 := by
  cases n <;> rfl

@[grind =]
theorem lucasnomial_zero_succ (s t : R) (k : ℕ) : lucasnomial s t 0 (k + 1) = 0 := by rfl

@[simp, grind =]
theorem lucasnomial_self (s t : R) (n : ℕ) : lucasnomial s t n n = 1 := by
  cases n with
  | zero => rfl
  | succ n => simp [lucasnomial_def]

/-- Off-diagonal recurrence for `PaperLib.Combinatorics.lucasnomial` when `n ≠ k`. -/
theorem lucasnomial_succ_succ_of_ne (s t : R) {n k : ℕ} (hnk : n ≠ k) :
    lucasnomial s t (n + 1) (k + 1) =
      lucasSeq s t (k + 2) * lucasnomial s t n (k + 1) +
        t * lucasSeq s t (n - k - 1) * lucasnomial s t n k := by
  rw [lucasnomial_def]
  dsimp only
  split_ifs with h
  · exact absurd h hnk
  · rfl

/-- Strict-below-diagonal recurrence for `PaperLib.Combinatorics.lucasnomial` when `k < n`. -/
theorem lucasnomial_succ_succ_of_lt (s t : R) {n k : ℕ} (hkn : k < n) :
    lucasnomial s t (n + 1) (k + 1) =
      lucasSeq s t (k + 2) * lucasnomial s t n (k + 1) +
        t * lucasSeq s t (n - k - 1) * lucasnomial s t n k :=
  lucasnomial_succ_succ_of_ne s t hkn.ne'

/-- Vanishing of `PaperLib.Combinatorics.lucasnomial s t n k` for `n < k` over a semiring `R`. -/
@[simp, grind =]
theorem lucasnomial_eq_zero_of_lt (s t : R) {n k : ℕ} (h : n < k) :
    lucasnomial s t n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => exact lucasnomial_zero_succ s t k
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hnk : n < k := Nat.lt_of_succ_lt_succ h
      rw [lucasnomial_succ_succ_of_ne s t hnk.ne, ih (Nat.lt_succ_of_lt hnk), ih hnk,
        mul_zero, mul_zero, zero_add]

@[simp, grind =]
theorem lucasnomial_one_right (s t : R) (n : ℕ) :
    lucasnomial s t n 1 = lucasSeq s t n := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [lucasnomial_succ_succ_of_lt s t (Nat.succ_pos m), ih, lucasnomial_zero_right,
        lucasSeq_two, show m + 1 - 0 - 1 = m by omega, mul_one, lucasSeq_add_two]

/-- Predecessor-diagonal evaluation `lucasnomial s t n (n - 1) = lucasSeq s t n` for `1 ≤ n` over
a semiring `R`. -/
theorem lucasnomial_pred_self (s t : R) {n : ℕ} (hn : 1 ≤ n) :
    lucasnomial s t n (n - 1) = lucasSeq s t n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  cases m with
  | zero => simp
  | succ m =>
    rw [show m + 1 + 1 - 1 = m + 1 by omega,
      lucasnomial_succ_succ_of_lt s t (Nat.lt_succ_self m), lucasnomial_self,
      show m + 1 - m - 1 = 0 by omega, lucasSeq_zero, mul_zero, zero_mul, add_zero, mul_one]

/-- Functoriality of `PaperLib.Combinatorics.lucasnomial` under semiring homomorphisms. -/
theorem map_lucasnomial {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n k : ℕ) :
    f (lucasnomial s t n k) = lucasnomial (f s) (f t) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      by_cases hnk : n = k
      · subst hnk; simp
      · rw [lucasnomial_succ_succ_of_ne s t hnk, lucasnomial_succ_succ_of_ne (f s) (f t) hnk]
        simp [map_lucasSeq, ih]

end LucasnomialSemiring

/-! ### Universal Bivariate Lucasnomial Polynomials -/

section LucasnomialPoly

/-- Universal bivariate Lucasnomial polynomial in `ℕ[s, t]`. -/
noncomputable def lucasnomialPoly (n k : ℕ) : MvPolynomial (Fin 2) ℕ :=
  lucasnomial (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Universal bivariate Lucasnomial polynomial in `ℤ[s, t]`. -/
noncomputable def lucasnomialPolyInt (n k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucasnomial (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasnomialPoly`. -/
theorem lucasnomialPoly_def (n k : ℕ) :
    lucasnomialPoly n k = lucasnomial (MvPolynomial.X 0) (MvPolynomial.X 1) n k := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasnomialPolyInt`. -/
theorem lucasnomialPolyInt_def (n k : ℕ) :
    lucasnomialPolyInt n k = lucasnomial (MvPolynomial.X 0) (MvPolynomial.X 1) n k := by rfl

/-- Mapping coefficients of `lucasnomialPoly n k` along `Int.ofNatHom` produces
`lucasnomialPolyInt n k`. -/
theorem map_lucasnomialPoly_int (n k : ℕ) :
    MvPolynomial.map Int.ofNatHom (lucasnomialPoly n k) = lucasnomialPolyInt n k := by
  rw [lucasnomialPoly_def, lucasnomialPolyInt_def, map_lucasnomial]; simp only [MvPolynomial.map_X]

/-- Universal evaluation of `lucasnomialPoly n k` at `(s, t)` in any commutative semiring `R`. -/
theorem eval₂_lucasnomialPoly {R : Type*} [CommSemiring R] (s t : R) (n k : ℕ) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] (lucasnomialPoly n k) = lucasnomial s t n k := by
  simpa [lucasnomialPoly_def] using map_lucasnomial
    (MvPolynomial.eval₂Hom (algebraMap ℕ R) ![s, t]) (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Universal algebra evaluation of `lucasnomialPolyInt n k` at `(s, t)` in any commutative ring
`R`. -/
theorem aeval_lucasnomialPolyInt {R : Type*} [CommRing R] (s t : R) (n k : ℕ) :
    MvPolynomial.aeval ![s, t] (lucasnomialPolyInt n k) = lucasnomial s t n k := by
  simpa [lucasnomialPolyInt_def] using map_lucasnomial
    (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    (MvPolynomial.X 0) (MvPolynomial.X 1) n k

end LucasnomialPoly

/-! ### Factorial Identity, Quotient Form, Symmetry, and Dual Recurrence -/

section LucasnomialCommSemiring

variable {R : Type*} [CommSemiring R]

/-- **Division-free Lucasnomial factorial identity** over any commutative semiring `R`: for
`k ≤ n`,
`lucasnomial s t n k * (lucastorial s t k * lucastorial s t (n - k)) = lucastorial s t n`. -/
theorem lucasnomial_mul_lucastorial_mul_lucastorial (s t : R) {n k : ℕ} (hkn : k ≤ n) :
    lucasnomial s t n k * (lucastorial s t k * lucastorial s t (n - k)) = lucastorial s t n := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hkn; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rcases eq_or_lt_of_le hkn with heq | hlt
      · obtain rfl : k = n := Nat.succ.inj heq; simp
      · have hk1 : k + 1 ≤ n := Nat.lt_succ_iff.mp hlt
        have hk0 : k ≤ n := Nat.le_of_succ_le hk1
        have hfnk : lucastorial s t (n + 1 - (k + 1)) =
            lucastorial s t (n - k - 1) * lucasSeq s t (n - k) := by
          rw [show n + 1 - (k + 1) = n - k - 1 + 1 by omega, lucastorial_succ,
            show n - k - 1 + 1 = n - k by omega]
        have hadd := lucasSeq_succ_mul_sub s t (by omega : k + 1 + 1 ≤ n + 1)
        rw [show n + 1 - (k + 1) = n - k by omega] at hadd
        calc
          lucasnomial s t (n + 1) (k + 1) *
              (lucastorial s t (k + 1) * lucastorial s t (n + 1 - (k + 1)))
            = lucasSeq s t (k + 2) * lucasSeq s t (n - k) *
                (lucasnomial s t n (k + 1) *
                  (lucastorial s t (k + 1) * lucastorial s t (n - (k + 1)))) +
              t * lucasSeq s t (k + 1) * lucasSeq s t (n - k - 1) *
                (lucasnomial s t n k * (lucastorial s t k * lucastorial s t (n - k))) := by
              rw [lucasnomial_succ_succ_of_lt s t hk1, add_mul]
              congr 1
              · rw [hfnk, show n - (k + 1) = n - k - 1 by omega]; ring
              · rw [show n + 1 - (k + 1) = n - k by omega, lucastorial_succ]; ring
          _ = (lucasSeq s t (k + 2) * lucasSeq s t (n - k) +
                t * lucasSeq s t (k + 1) * lucasSeq s t (n - k - 1)) * lucastorial s t n := by
              rw [ih hk1, ih hk0]; ring
          _ = lucastorial s t (n + 1) := by
              rw [hadd, lucastorial_succ, mul_comm]

end LucasnomialCommSemiring

section LucasnomialQuotients

/-- Fraction-field quotient formula in `FractionRing (MvPolynomial (Fin 2) ℤ)`:
for `k ≤ n`, `lucasnomialPolyInt n k` equals
`lucastorialPolyInt n / (lucastorialPolyInt k * lucastorialPolyInt (n - k))`. -/
theorem algebraMap_lucasnomialPolyInt_eq_div {n k : ℕ} (hkn : k ≤ n) :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (lucasnomialPolyInt n k) =
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucastorialPolyInt n) /
        (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
            (lucastorialPolyInt k) *
          algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
            (lucastorialPolyInt (n - k))) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ)
    (FractionRing (MvPolynomial (Fin 2) ℤ))
  have hden :
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucastorialPolyInt k) *
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucastorialPolyInt (n - k)) ≠ 0 :=
    mul_ne_zero
      ((map_ne_zero_iff _ hinj).mpr (lucastorialPolyInt_ne_zero k))
      ((map_ne_zero_iff _ hinj).mpr (lucastorialPolyInt_ne_zero (n - k)))
  rw [eq_div_iff hden, ← map_mul, ← map_mul]
  refine congrArg (algebraMap _ _) ?_
  simp only [lucasnomialPolyInt_def, lucastorialPolyInt_def]
  exact lucasnomial_mul_lucastorial_mul_lucastorial (MvPolynomial.X 0) (MvPolynomial.X 1) hkn

/-- Field-valued quotient formula for `PaperLib.Combinatorics.lucasnomial`: over a field `K`, if
`lucastorial s t k ≠ 0` and `lucastorial s t (n - k) ≠ 0` for `k ≤ n`, then
`lucasnomial s t n k = lucastorial s t n / (lucastorial s t k * lucastorial s t (n - k))`. -/
theorem lucasnomial_eq_div {K : Type*} [Field K] (s t : K) {n k : ℕ} (hkn : k ≤ n)
    (hk : lucastorial s t k ≠ 0) (hnk : lucastorial s t (n - k) ≠ 0) :
    lucasnomial s t n k = lucastorial s t n / (lucastorial s t k * lucastorial s t (n - k)) := by
  rw [eq_div_iff (mul_ne_zero hk hnk), lucasnomial_mul_lucastorial_mul_lucastorial s t hkn]

end LucasnomialQuotients

section LucasnomialSymmetryAndDual

variable {R : Type*} [CommSemiring R]

private lemma lucasnomialPolyInt_sub_self {n k : ℕ} (hkn : k ≤ n) :
    lucasnomialPolyInt n (n - k) = lucasnomialPolyInt n k := by
  rw [lucasnomialPolyInt_def, lucasnomialPolyInt_def]
  set s : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set t : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  apply mul_right_cancel₀ (mul_ne_zero (lucastorial_X_ne_zero k) (lucastorial_X_ne_zero (n - k)))
  have h1 := lucasnomial_mul_lucastorial_mul_lucastorial s t (Nat.sub_le n k)
  rw [Nat.sub_sub_self hkn, mul_comm (lucastorial s t (n - k))] at h1
  exact h1.trans (lucasnomial_mul_lucastorial_mul_lucastorial s t hkn).symm

/-- **Symmetry of Lucasnomials** over every commutative semiring `R`: for `k ≤ n`,
`lucasnomial s t n (n - k) = lucasnomial s t n k`. -/
theorem lucasnomial_sub_self (s t : R) {n k : ℕ} (hkn : k ≤ n) :
    lucasnomial s t n (n - k) = lucasnomial s t n k := by
  have h := eval₂_lucas_eq s t
    (p := lucasnomialPoly n (n - k)) (q := lucasnomialPoly n k) (by
      rw [map_lucasnomialPoly_int, map_lucasnomialPoly_int]
      exact lucasnomialPolyInt_sub_self hkn)
  simpa only [eval₂_lucasnomialPoly] using h

/-- **Dual Lucasnomial recurrence** over every commutative semiring `R`: for `k ≤ n`,
`lucasnomial s t (n + 1) (k + 1) =
t * lucasSeq s t k * lucasnomial s t n (k + 1) + lucasSeq s t (n - k + 1) * lucasnomial s t n k`.
-/
theorem lucasnomial_succ_succ_dual (s t : R) {n k : ℕ} (hkn : k ≤ n) :
    lucasnomial s t (n + 1) (k + 1) =
      t * lucasSeq s t k * lucasnomial s t n (k + 1) +
        lucasSeq s t (n - k + 1) * lucasnomial s t n k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · simp
  · set j : ℕ := n - k - 1
    have hj_lt : j < n := by omega
    rw [← lucasnomial_sub_self s t (Nat.succ_le_succ hkn),
      show n + 1 - (k + 1) = j + 1 by omega, lucasnomial_succ_succ_of_lt s t hj_lt,
      ← lucasnomial_sub_self s t (by omega : j + 1 ≤ n),
      ← lucasnomial_sub_self s t (Nat.le_of_lt hj_lt),
      show n - j - 1 = k by omega, show n - (j + 1) = k by omega,
      show n - j = k + 1 by omega, show j + 2 = n - k + 1 by omega, add_comm]

/-- Low-degree evaluation `{4 choose 2}_{s, t} = s ^ 4 + 3 * s ^ 2 * t + 2 * t ^ 2`. -/
theorem lucasnomial_four_two (s t : R) :
    lucasnomial s t 4 2 = s ^ 4 + 3 * s ^ 2 * t + 2 * t ^ 2 := by
  rw [lucasnomial_succ_succ_of_lt s t (by omega : 1 < 3), lucasnomial_pred_self s t (by omega),
    lucasnomial_one_right, show 3 - 1 - 1 = 1 by rfl, lucasSeq_one, lucasSeq_three]
  ring

/-- Low-degree evaluation
`{5 choose 2}_{s, t} = s ^ 6 + 5 * s ^ 4 * t + 7 * s ^ 2 * t ^ 2 + 2 * t ^ 3`. -/
theorem lucasnomial_five_two (s t : R) :
    lucasnomial s t 5 2 = s ^ 6 + 5 * s ^ 4 * t + 7 * s ^ 2 * t ^ 2 + 2 * t ^ 3 := by
  rw [lucasnomial_succ_succ_of_lt s t (by omega : 1 < 4), lucasnomial_four_two,
    lucasnomial_one_right, show 4 - 1 - 1 = 2 by rfl, lucasSeq_two, lucasSeq_three, lucasSeq_four]
  ring

end LucasnomialSymmetryAndDual

/-! ### Classical Specializations of Lucasnomials -/

section LucasnomialSpecializations

/-- Specialization `(s, t) = (1 + q, -q)` over any commutative ring `R` recovers the Gaussian
$q$-binomial coefficient `QAnalogue.qBinom q n k`. -/
theorem lucasnomial_one_add_neg {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    lucasnomial (1 + q) (-q) n k = QAnalogue.qBinom q n k := by
  have hX :
      lucasnomial (1 + Polynomial.X : Polynomial ℤ) (-Polynomial.X) n k =
        QAnalogue.qBinom (Polynomial.X : Polynomial ℤ) n k := by
    rcases le_or_gt k n with hkn | hnk
    · have hden :
          QAnalogue.qFactorial (Polynomial.X : Polynomial ℤ) k *
              QAnalogue.qFactorial (Polynomial.X : Polynomial ℤ) (n - k) ≠ 0 :=
        mul_ne_zero
          (QAnalogue.monic_polyQFactorial ℤ k).ne_zero
          (QAnalogue.monic_polyQFactorial ℤ (n - k)).ne_zero
      apply mul_right_cancel₀ hden
      have hlhs := lucasnomial_mul_lucastorial_mul_lucastorial
        (1 + Polynomial.X : Polynomial ℤ) (-Polynomial.X) hkn
      simp only [lucastorial_one_add_neg] at hlhs
      exact hlhs.trans (QAnalogue.qBinom_mul_qFactorial (Polynomial.X : Polynomial ℤ) hkn).symm
    · rw [lucasnomial_eq_zero_of_lt _ _ hnk, QAnalogue.qBinom_eq_zero_of_lt _ hnk]
  have hev := congrArg (Polynomial.aeval q : Polynomial ℤ →ₐ[ℤ] R).toRingHom hX
  rw [map_lucasnomial, QAnalogue.map_qBinom] at hev
  simpa using hev

/-- Specialization `(s, t) = (2, -1)` over any commutative ring `R` recovers the ordinary
binomial coefficient `(n.choose k : R)`. -/
theorem lucasnomial_two_neg_one {R : Type*} [CommRing R] (n k : ℕ) :
    lucasnomial (2 : R) (-1) n k = (n.choose k : R) := by
  have h := lucasnomial_one_add_neg (1 : R) n k
  rw [one_add_one_eq_two, QAnalogue.qBinom_one_left] at h
  exact h

/-- Fibonomial factorial identity: specialization `(s, t) = (1, 1)` over any commutative semiring
`R` satisfies
`{n choose k}_{1, 1} * ((∏ i ∈ [1, k], F_i) * (∏ j ∈ [1, n - k], F_j)) = ∏ i ∈ [1, n], F_i`
for `k ≤ n`. -/
theorem lucasnomial_one_one_mul_fib_prod {R : Type*} [CommSemiring R] {n k : ℕ} (hkn : k ≤ n) :
    lucasnomial (1 : R) 1 n k *
        ((∏ i ∈ Finset.Icc 1 k, (Nat.fib i : R)) *
          ∏ j ∈ Finset.Icc 1 (n - k), (Nat.fib j : R)) =
      ∏ i ∈ Finset.Icc 1 n, (Nat.fib i : R) := by
  simpa only [lucastorial_one_one] using
    lucasnomial_mul_lucastorial_mul_lucastorial (1 : R) 1 hkn

/-- Fibonomial quotient formula over any characteristic-zero field `K`: for `k ≤ n`,
`lucasnomial (1 : K) 1 n k` equals
`(∏ i ∈ Finset.Icc 1 k, (Nat.fib (n - k + i) : K)) / ∏ i ∈ Finset.Icc 1 k, (Nat.fib i : K)`. -/
theorem lucasnomial_one_one_eq_div {K : Type*} [Field K] [CharZero K] {n k : ℕ} (hkn : k ≤ n) :
    lucasnomial (1 : K) 1 n k =
      (∏ i ∈ Finset.Icc 1 k, (Nat.fib (n - k + i) : K)) /
        ∏ i ∈ Finset.Icc 1 k, (Nat.fib i : K) := by
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 (n - k) ∪ Finset.Icc (n - k + 1) n := by
    ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 (n - k)) (Finset.Icc (n - k + 1) n) :=
    Finset.disjoint_left.mpr fun _ hm1 hm2 ↦ by simp only [Finset.mem_Icc] at hm1 hm2; omega
  have hshift :
      ∏ j ∈ Finset.Icc (n - k + 1) n, (Nat.fib j : K) =
        ∏ i ∈ Finset.Icc 1 k, (Nat.fib (n - k + i) : K) := by
    symm
    refine Finset.prod_bij (fun i _ ↦ n - k + i)
      (fun _ hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega) (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - (n - k), Finset.mem_Icc.mpr ⟨by
        simp only [Finset.mem_Icc] at hj; omega, by
        simp only [Finset.mem_Icc] at hj; omega⟩, by
        simp only [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ rfl
  have hne : ∀ m, (∏ i ∈ Finset.Icc 1 m, (Nat.fib i : K)) ≠ 0 := fun m ↦
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      Nat.cast_ne_zero.mpr (Nat.fib_pos.mpr (Finset.mem_Icc.mp hi).1).ne'
  rw [eq_div_iff (hne k)]
  apply mul_right_cancel₀ (hne (n - k))
  rw [mul_assoc, lucasnomial_one_one_mul_fib_prod hkn, hsplit, Finset.prod_union hdisj, hshift,
    mul_comm]

end LucasnomialSpecializations

/-! ### Characteristic-Free Lucas--Catalan Elements -/

section LucasCatalanSemiring

variable {R : Type*} [Semiring R]

/-- The characteristic-free Lucas--Catalan element `C_{\{k\}}(s, t)` over a semiring `R`, defined
by `C_{\{0\}} = C_{\{1\}} = 1` and
`C_{\{k + 2\}} = {2k + 3 choose k + 1} + t * {2k + 3 choose k}`. -/
def lucasCatalan (s t : R) : ℕ → R
  | 0 => 1
  | 1 => 1
  | k + 2 => lucasnomial s t (2 * k + 3) (k + 1) + t * lucasnomial s t (2 * k + 3) k

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasCatalan`. -/
theorem lucasCatalan_def (s t : R) (k : ℕ) :
    lucasCatalan s t k = match k with
      | 0 => 1
      | 1 => 1
      | m + 2 => lucasnomial s t (2 * m + 3) (m + 1) + t * lucasnomial s t (2 * m + 3) m := by
  cases k with | zero => rfl | succ k => cases k <;> rfl

@[simp, grind =]
theorem lucasCatalan_zero (s t : R) : lucasCatalan s t 0 = 1 := by rfl

@[simp, grind =]
theorem lucasCatalan_one (s t : R) : lucasCatalan s t 1 = 1 := by rfl

/-- Step formula for `PaperLib.Combinatorics.lucasCatalan` at `k + 2`. -/
@[grind =]
theorem lucasCatalan_add_two (s t : R) (k : ℕ) :
    lucasCatalan s t (k + 2) =
      lucasnomial s t (2 * k + 3) (k + 1) + t * lucasnomial s t (2 * k + 3) k := by rfl

/-- Formula for `PaperLib.Combinatorics.lucasCatalan s t k` when `2 ≤ k`:
`lucasnomial s t (2 * k - 1) (k - 1) + t * lucasnomial s t (2 * k - 1) (k - 2)`. -/
theorem lucasCatalan_eq_of_two_le (s t : R) {k : ℕ} (hk : 2 ≤ k) :
    lucasCatalan s t k =
      lucasnomial s t (2 * k - 1) (k - 1) + t * lucasnomial s t (2 * k - 1) (k - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Functoriality of `PaperLib.Combinatorics.lucasCatalan` under semiring homomorphisms. -/
theorem map_lucasCatalan {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (k : ℕ) :
    f (lucasCatalan s t k) = lucasCatalan (f s) (f t) k := by
  cases k with
  | zero => simp
  | succ k => cases k with | zero => simp | succ m => simp [lucasCatalan_add_two, map_lucasnomial]

end LucasCatalanSemiring

section LucasCatalanPoly

/-- Universal bivariate Lucas--Catalan polynomial in `ℕ[s, t]`. -/
noncomputable def lucasCatalanPoly (k : ℕ) : MvPolynomial (Fin 2) ℕ :=
  lucasCatalan (MvPolynomial.X 0) (MvPolynomial.X 1) k

/-- Universal bivariate Lucas--Catalan polynomial in `ℤ[s, t]`. -/
noncomputable def lucasCatalanPolyInt (k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucasCatalan (MvPolynomial.X 0) (MvPolynomial.X 1) k

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasCatalanPoly`. -/
theorem lucasCatalanPoly_def (k : ℕ) :
    lucasCatalanPoly k = lucasCatalan (MvPolynomial.X 0) (MvPolynomial.X 1) k := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasCatalanPolyInt`. -/
theorem lucasCatalanPolyInt_def (k : ℕ) :
    lucasCatalanPolyInt k = lucasCatalan (MvPolynomial.X 0) (MvPolynomial.X 1) k := by rfl

/-- Mapping coefficients of `lucasCatalanPoly k` along `Int.ofNatHom` yields
`lucasCatalanPolyInt k`. -/
theorem map_lucasCatalanPoly_int (k : ℕ) :
    MvPolynomial.map Int.ofNatHom (lucasCatalanPoly k) = lucasCatalanPolyInt k := by
  rw [lucasCatalanPoly_def, lucasCatalanPolyInt_def, map_lucasCatalan]
  simp only [MvPolynomial.map_X]

/-- Universal evaluation of `lucasCatalanPoly k` at `(s, t)` in any commutative semiring `R`. -/
theorem eval₂_lucasCatalanPoly {R : Type*} [CommSemiring R] (s t : R) (k : ℕ) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] (lucasCatalanPoly k) = lucasCatalan s t k := by
  simpa [lucasCatalanPoly_def] using map_lucasCatalan
    (MvPolynomial.eval₂Hom (algebraMap ℕ R) ![s, t]) (MvPolynomial.X 0) (MvPolynomial.X 1) k

/-- Universal algebra evaluation of `lucasCatalanPolyInt k` at `(s, t)` in any commutative ring
`R`. -/
theorem aeval_lucasCatalanPolyInt {R : Type*} [CommRing R] (s t : R) (k : ℕ) :
    MvPolynomial.aeval ![s, t] (lucasCatalanPolyInt k) = lucasCatalan s t k := by
  simpa [lucasCatalanPolyInt_def] using map_lucasCatalan
    (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    (MvPolynomial.X 0) (MvPolynomial.X 1) k

end LucasCatalanPoly

section LucasCatalanIdentities

private lemma lucasPolyInt_succ_mul_lucasCatalanPolyInt (k : ℕ) :
    lucasPolyInt (k + 1) * lucasCatalanPolyInt k = lucasnomialPolyInt (2 * k) k := by
  rw [lucasPolyInt_def, lucasCatalanPolyInt_def, lucasnomialPolyInt_def]
  set s : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set t : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  rcases k with _ | _ | m
  · simp
  · simp
  · apply mul_right_cancel₀ (mul_ne_zero (lucastorial_X_ne_zero (m + 2))
      (lucastorial_X_ne_zero (m + 2)))
    have h1 := lucasnomial_mul_lucastorial_mul_lucastorial s t (by omega : m + 1 ≤ 2 * m + 3)
    rw [show 2 * m + 3 - (m + 1) = m + 2 by omega] at h1
    have h2 := lucasnomial_mul_lucastorial_mul_lucastorial s t (by omega : m ≤ 2 * m + 3)
    rw [show 2 * m + 3 - m = m + 3 by omega] at h2
    have h3 := lucasnomial_mul_lucastorial_mul_lucastorial s t (by omega : m + 2 ≤ 2 * (m + 2))
    rw [show 2 * (m + 2) - (m + 2) = m + 2 by omega] at h3
    have hadd := lucasSeq_add_one s t (m + 2) (m + 1)
    rw [show m + 2 + (m + 1) + 1 = 2 * m + 4 by omega] at hadd
    calc
      lucasSeq s t (m + 2 + 1) * lucasCatalan s t (m + 2) *
          (lucastorial s t (m + 2) * lucastorial s t (m + 2))
        = lucasSeq s t (m + 3) * lucasSeq s t (m + 2) *
            (lucasnomial s t (2 * m + 3) (m + 1) *
              (lucastorial s t (m + 1) * lucastorial s t (m + 2))) +
          t * lucasSeq s t (m + 2) * lucasSeq s t (m + 1) *
            (lucasnomial s t (2 * m + 3) m * (lucastorial s t m * lucastorial s t (m + 3))) := by
          rw [lucasCatalan_add_two, lucastorial_succ s t (m + 2),
            lucastorial_succ s t (m + 1), lucastorial_succ s t m]
          ring
      _ = (lucasSeq s t (m + 3) * lucasSeq s t (m + 2) +
            t * lucasSeq s t (m + 2) * lucasSeq s t (m + 1)) * lucastorial s t (2 * m + 3) := by
          rw [h1, h2]; ring
      _ = lucasSeq s t (2 * m + 4) * lucastorial s t (2 * m + 3) := by rw [hadd]
      _ = lucasnomial s t (2 * (m + 2)) (m + 2) *
            (lucastorial s t (m + 2) * lucastorial s t (m + 2)) := by
          rw [h3, show 2 * (m + 2) = 2 * m + 3 + 1 by omega, lucastorial_succ s t (2 * m + 3),
            mul_comm]

/-- **Division-free Lucas--Catalan identity** over any commutative semiring `R`:
`lucasSeq s t (k + 1) * lucasCatalan s t k = lucasnomial s t (2 * k) k`. -/
theorem lucasSeq_succ_mul_lucasCatalan {R : Type*} [CommSemiring R] (s t : R) (k : ℕ) :
    lucasSeq s t (k + 1) * lucasCatalan s t k = lucasnomial s t (2 * k) k := by
  have h := eval₂_lucas_eq s t
    (p := lucasPoly (k + 1) * lucasCatalanPoly k) (q := lucasnomialPoly (2 * k) k) (by
      rw [map_mul, map_lucasPoly_int, map_lucasCatalanPoly_int, map_lucasnomialPoly_int]
      exact lucasPolyInt_succ_mul_lucasCatalanPolyInt k)
  simpa only [MvPolynomial.eval₂_mul, eval₂_lucasPoly, eval₂_lucasCatalanPoly,
    eval₂_lucasnomialPoly] using h

/-- Fraction-field quotient identity for `lucasCatalanPolyInt`: in
`FractionRing (MvPolynomial (Fin 2) ℤ)`,
`lucasCatalanPolyInt k = lucasnomialPolyInt (2 * k) k / lucasPolyInt (k + 1)`. -/
theorem algebraMap_lucasCatalanPolyInt_eq_div (k : ℕ) :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (lucasCatalanPolyInt k) =
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasnomialPolyInt (2 * k) k) /
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasPolyInt (k + 1)) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ)
    (FractionRing (MvPolynomial (Fin 2) ℤ))
  have hden :
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasPolyInt (k + 1)) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (lucasPolyInt_ne_zero (Nat.succ_pos k))
  rw [eq_div_iff hden, mul_comm, ← map_mul]
  exact congrArg (algebraMap _ _) (lucasPolyInt_succ_mul_lucasCatalanPolyInt k)

/-- Field-valued quotient formula for `PaperLib.Combinatorics.lucasCatalan`: over a field `K`, if
`lucasSeq s t (k + 1) ≠ 0`, then
`lucasCatalan s t k = lucasnomial s t (2 * k) k / lucasSeq s t (k + 1)`. -/
theorem lucasCatalan_eq_div {K : Type*} [Field K] (s t : K) {k : ℕ}
    (hk : lucasSeq s t (k + 1) ≠ 0) :
    lucasCatalan s t k = lucasnomial s t (2 * k) k / lucasSeq s t (k + 1) := by
  rw [eq_div_iff hk, mul_comm, lucasSeq_succ_mul_lucasCatalan]

/-- Classical specialization `(s, t) = (2, -1)` over any commutative ring `R` recovers
`catalan k`. -/
theorem lucasCatalan_two_neg_one {R : Type*} [CommRing R] (k : ℕ) :
    lucasCatalan (2 : R) (-1) k = (catalan k : R) := by
  have hZ : lucasCatalan (2 : ℤ) (-1) k = (catalan k : ℤ) := by
    have hmul := lucasSeq_succ_mul_lucasCatalan (2 : ℤ) (-1) k
    rw [lucasSeq_two_neg_one, lucasnomial_two_neg_one] at hmul
    have hcat : ((k : ℤ) + 1) * (catalan k : ℤ) = ((2 * k).choose k : ℤ) := by
      exact_mod_cast succ_mul_catalan_eq_centralBinom k
    rw [Nat.cast_add, Nat.cast_one] at hmul
    exact mul_left_cancel₀ (by omega : (k : ℤ) + 1 ≠ 0) (hmul.trans hcat.symm)
  have hev := congrArg (Int.castRingHom R) hZ
  rw [map_lucasCatalan] at hev
  simpa using hev

/-- Low-degree evaluation `C_{\{2\}}(s, t) = s ^ 2 + 2 * t` over any commutative semiring `R`. -/
theorem lucasCatalan_two {R : Type*} [CommSemiring R] (s t : R) :
    lucasCatalan s t 2 = s ^ 2 + 2 * t := by
  rw [lucasCatalan_add_two, mul_zero, zero_add, lucasnomial_one_right, lucasnomial_zero_right,
    lucasSeq_three, mul_one]
  ring

end LucasCatalanIdentities

/-! ### Characteristic-Free Lucas--Narayana Elements -/

section LucasNarayanaSemiring

variable {R : Type*} [Semiring R]

/-- The characteristic-free Lucas--Narayana element `N_{\{n, k\}}(s, t)` over a semiring `R`,
equal to `1` at `(0, 0)` and on the boundary `1 ≤ k ≤ n` with `k = 1 ∨ k = n`, to
`{n - 1 choose k - 1} ^ 2 + t * {n - 1 choose k} * {n - 1 choose k - 2}` for `2 ≤ k ≤ n - 1`,
and to `0` otherwise. -/
def lucasNarayana (s t : R) (n k : ℕ) : R :=
  if n = 0 ∧ k = 0 then 1
  else if k = 0 ∨ n < k then 0
  else if k = 1 ∨ k = n then 1
  else lucasnomial s t (n - 1) (k - 1) ^ 2 +
    t * lucasnomial s t (n - 1) k * lucasnomial s t (n - 1) (k - 2)

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasNarayana`. -/
theorem lucasNarayana_def (s t : R) (n k : ℕ) :
    lucasNarayana s t n k =
      if n = 0 ∧ k = 0 then 1
      else if k = 0 ∨ n < k then 0
      else if k = 1 ∨ k = n then 1
      else lucasnomial s t (n - 1) (k - 1) ^ 2 +
        t * lucasnomial s t (n - 1) k * lucasnomial s t (n - 1) (k - 2) := by rfl

@[grind =]
theorem lucasNarayana_zero_zero (s t : R) : lucasNarayana s t 0 0 = 1 := by
  simp [lucasNarayana_def]

@[simp, grind =]
theorem lucasNarayana_succ_zero (s t : R) (n : ℕ) : lucasNarayana s t (n + 1) 0 = 0 := by
  simp [lucasNarayana_def]

/-- Vanishing of `PaperLib.Combinatorics.lucasNarayana s t n k` for `n < k` over a semiring `R`. -/
@[simp, grind =]
theorem lucasNarayana_eq_zero_of_lt (s t : R) {n k : ℕ} (h : n < k) :
    lucasNarayana s t n k = 0 := by
  rw [lucasNarayana_def]
  simp only [show ¬(n = 0 ∧ k = 0) by omega, ↓reduceIte, h, or_true]

@[simp, grind =]
theorem lucasNarayana_one_right (s t : R) {n : ℕ} (hn : 1 ≤ n) :
    lucasNarayana s t n 1 = 1 := by
  rw [lucasNarayana_def]
  simp only [show ¬(n = 0 ∧ (1 : ℕ) = 0) by omega, ↓reduceIte,
    show ¬((1 : ℕ) = 0 ∨ n < 1) by omega, true_or]

@[simp, grind =]
theorem lucasNarayana_self (s t : R) (n : ℕ) : lucasNarayana s t n n = 1 := by
  rw [lucasNarayana_def]
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, false_and, ↓reduceIte, lt_self_iff_false, or_self, or_true]

/-- Interior Garrett--Killpatrick formula for `PaperLib.Combinatorics.lucasNarayana` when
`2 ≤ k` and `k + 1 ≤ n` over a semiring `R`. -/
theorem lucasNarayana_eq_sq_add (s t : R) {n k : ℕ} (hk : 2 ≤ k) (hkn : k + 1 ≤ n) :
    lucasNarayana s t n k =
      lucasnomial s t (n - 1) (k - 1) ^ 2 +
        t * lucasnomial s t (n - 1) k * lucasnomial s t (n - 1) (k - 2) := by
  rw [lucasNarayana_def]
  simp only [show ¬(n = 0 ∧ k = 0) by omega, ↓reduceIte,
    show ¬(k = 0 ∨ n < k) by omega, show ¬(k = 1 ∨ k = n) by omega]

/-- Functoriality of `PaperLib.Combinatorics.lucasNarayana` under semiring homomorphisms. -/
theorem map_lucasNarayana {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n k : ℕ) :
    f (lucasNarayana s t n k) = lucasNarayana (f s) (f t) n k := by
  rw [lucasNarayana_def, lucasNarayana_def]
  split_ifs <;> simp [map_lucasnomial]

end LucasNarayanaSemiring

section LucasNarayanaPoly

/-- Universal bivariate Lucas--Narayana polynomial in `ℕ[s, t]`. -/
noncomputable def lucasNarayanaPoly (n k : ℕ) : MvPolynomial (Fin 2) ℕ :=
  lucasNarayana (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Universal bivariate Lucas--Narayana polynomial in `ℤ[s, t]`. -/
noncomputable def lucasNarayanaPolyInt (n k : ℕ) : MvPolynomial (Fin 2) ℤ :=
  lucasNarayana (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasNarayanaPoly`. -/
theorem lucasNarayanaPoly_def (n k : ℕ) :
    lucasNarayanaPoly n k = lucasNarayana (MvPolynomial.X 0) (MvPolynomial.X 1) n k := by rfl

/-- Definitional unfolding of `PaperLib.Combinatorics.lucasNarayanaPolyInt`. -/
theorem lucasNarayanaPolyInt_def (n k : ℕ) :
    lucasNarayanaPolyInt n k = lucasNarayana (MvPolynomial.X 0) (MvPolynomial.X 1) n k := by rfl

/-- Mapping coefficients of `lucasNarayanaPoly n k` along `Int.ofNatHom` produces
`lucasNarayanaPolyInt n k`. -/
theorem map_lucasNarayanaPoly_int (n k : ℕ) :
    MvPolynomial.map Int.ofNatHom (lucasNarayanaPoly n k) = lucasNarayanaPolyInt n k := by
  rw [lucasNarayanaPoly_def, lucasNarayanaPolyInt_def, map_lucasNarayana]
  simp only [MvPolynomial.map_X]

/-- Universal evaluation of `lucasNarayanaPoly n k` at `(s, t)` in any commutative semiring `R`. -/
theorem eval₂_lucasNarayanaPoly {R : Type*} [CommSemiring R] (s t : R) (n k : ℕ) :
    MvPolynomial.eval₂ (algebraMap ℕ R) ![s, t] (lucasNarayanaPoly n k) =
      lucasNarayana s t n k := by
  simpa [lucasNarayanaPoly_def] using map_lucasNarayana
    (MvPolynomial.eval₂Hom (algebraMap ℕ R) ![s, t]) (MvPolynomial.X 0) (MvPolynomial.X 1) n k

/-- Universal algebra evaluation of `lucasNarayanaPolyInt n k` at `(s, t)` in any commutative
ring `R`. -/
theorem aeval_lucasNarayanaPolyInt {R : Type*} [CommRing R] (s t : R) (n k : ℕ) :
    MvPolynomial.aeval ![s, t] (lucasNarayanaPolyInt n k) = lucasNarayana s t n k := by
  simpa [lucasNarayanaPolyInt_def] using map_lucasNarayana
    (MvPolynomial.aeval ![s, t] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] R).toRingHom
    (MvPolynomial.X 0) (MvPolynomial.X 1) n k

end LucasNarayanaPoly

section LucasNarayanaIdentities

private lemma lucasPolyInt_mul_lucasNarayanaPolyInt {n k : ℕ} (hk : 1 ≤ k) :
    lucasPolyInt n * lucasNarayanaPolyInt n k =
      lucasnomialPolyInt n k * lucasnomialPolyInt n (k - 1) := by
  rw [lucasPolyInt_def, lucasNarayanaPolyInt_def, lucasnomialPolyInt_def, lucasnomialPolyInt_def]
  set s : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  set t : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  rcases lt_or_ge n k with hnk | hkn
  · simp [hnk]
  · have hn1 : 1 ≤ n := hk.trans hkn
    by_cases hk1 : k = 1
    · subst hk1; simp [hn1]
    · by_cases hkn_eq : k = n
      · subst hkn_eq; simp [lucasnomial_pred_self s t hn1]
      · rcases show ∃ m d : ℕ, k = m + 2 ∧ n = m + d + 3 from
            ⟨k - 2, n - k - 1, by omega, by omega⟩ with ⟨m, d, rfl, rfl⟩
        have hden :
            lucastorial s t (m + 2) * lucastorial s t (m + 1) *
                lucastorial s t (d + 1) * lucastorial s t (d + 2) ≠ 0 :=
          mul_ne_zero
            (mul_ne_zero (mul_ne_zero (lucastorial_X_ne_zero _) (lucastorial_X_ne_zero _))
              (lucastorial_X_ne_zero _))
            (lucastorial_X_ne_zero _)
        rw [show m + 2 - 1 = m + 1 by omega]
        apply mul_right_cancel₀ hden
        have h1 := lucasnomial_mul_lucastorial_mul_lucastorial s t
          (by omega : m + 1 ≤ m + d + 2)
        rw [show m + d + 2 - (m + 1) = d + 1 by omega] at h1
        have h2 := lucasnomial_mul_lucastorial_mul_lucastorial s t
          (by omega : m + 2 ≤ m + d + 2)
        rw [show m + d + 2 - (m + 2) = d by omega] at h2
        have h3 := lucasnomial_mul_lucastorial_mul_lucastorial s t (by omega : m ≤ m + d + 2)
        rw [show m + d + 2 - m = d + 2 by omega] at h3
        have h4 := lucasnomial_mul_lucastorial_mul_lucastorial s t
          (by omega : m + 2 ≤ m + d + 3)
        rw [show m + d + 3 - (m + 2) = d + 1 by omega] at h4
        have h5 := lucasnomial_mul_lucastorial_mul_lucastorial s t
          (by omega : m + 1 ≤ m + d + 3)
        rw [show m + d + 3 - (m + 1) = d + 2 by omega] at h5
        have hadd := lucasSeq_add_one s t (m + 1) (d + 1)
        rw [show m + 1 + (d + 1) + 1 = m + d + 3 by omega] at hadd
        calc
          lucasSeq s t (m + d + 3) * lucasNarayana s t (m + d + 3) (m + 2) *
              (lucastorial s t (m + 2) * lucastorial s t (m + 1) *
                lucastorial s t (d + 1) * lucastorial s t (d + 2))
            = lucasSeq s t (m + d + 3) * lucasSeq s t (m + 2) * lucasSeq s t (d + 2) *
                (lucasnomial s t (m + d + 2) (m + 1) *
                  (lucastorial s t (m + 1) * lucastorial s t (d + 1))) ^ 2 +
              lucasSeq s t (m + d + 3) * (t * lucasSeq s t (m + 1) * lucasSeq s t (d + 1)) *
                (lucasnomial s t (m + d + 2) (m + 2) *
                  (lucastorial s t (m + 2) * lucastorial s t d)) *
                (lucasnomial s t (m + d + 2) m *
                  (lucastorial s t m * lucastorial s t (d + 2))) := by
              rw [lucasNarayana_eq_sq_add s t (by omega) (by omega),
                show m + d + 3 - 1 = m + d + 2 by omega,
                show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
                mul_add, add_mul]
              congr 1
              · rw [lucastorial_succ s t (m + 1), lucastorial_succ s t (d + 1)]; ring
              · rw [lucastorial_succ s t m, lucastorial_succ s t d]; ring
          _ = lucasSeq s t (m + d + 3) *
                (lucasSeq s t (m + 2) * lucasSeq s t (d + 2) +
                  t * lucasSeq s t (m + 1) * lucasSeq s t (d + 1)) *
                lucastorial s t (m + d + 2) ^ 2 := by rw [h1, h2, h3]; ring
          _ = lucastorial s t (m + d + 3) ^ 2 := by
              rw [hadd, lucastorial_succ s t (m + d + 2)]; ring
          _ = (lucasnomial s t (m + d + 3) (m + 2) *
                  (lucastorial s t (m + 2) * lucastorial s t (d + 1))) *
                (lucasnomial s t (m + d + 3) (m + 1) *
                  (lucastorial s t (m + 1) * lucastorial s t (d + 2))) := by rw [h4, h5, sq]
          _ = lucasnomial s t (m + d + 3) (m + 2) * lucasnomial s t (m + d + 3) (m + 1) *
                (lucastorial s t (m + 2) * lucastorial s t (m + 1) *
                  lucastorial s t (d + 1) * lucastorial s t (d + 2)) := by ring

/-- **Division-free Garrett--Killpatrick Lucas--Narayana identity** over any commutative semiring
`R`: for `1 ≤ k`,
`lucasSeq s t n * lucasNarayana s t n k = lucasnomial s t n k * lucasnomial s t n (k - 1)`. -/
theorem lucasSeq_mul_lucasNarayana {R : Type*} [CommSemiring R] (s t : R) {n k : ℕ}
    (hk : 1 ≤ k) :
    lucasSeq s t n * lucasNarayana s t n k = lucasnomial s t n k * lucasnomial s t n (k - 1) := by
  have h := eval₂_lucas_eq s t
    (p := lucasPoly n * lucasNarayanaPoly n k)
    (q := lucasnomialPoly n k * lucasnomialPoly n (k - 1)) (by
      rw [map_mul, map_mul, map_lucasPoly_int, map_lucasNarayanaPoly_int,
        map_lucasnomialPoly_int, map_lucasnomialPoly_int]
      exact lucasPolyInt_mul_lucasNarayanaPolyInt hk)
  simpa only [MvPolynomial.eval₂_mul, eval₂_lucasPoly, eval₂_lucasNarayanaPoly,
    eval₂_lucasnomialPoly] using h

/-- Fraction-field quotient identity for `lucasNarayanaPolyInt`: in
`FractionRing (MvPolynomial (Fin 2) ℤ)`, for `1 ≤ k ≤ n`,
`lucasNarayanaPolyInt n k` equals
`(lucasnomialPolyInt n k * lucasnomialPolyInt n (k - 1)) / lucasPolyInt n`. -/
theorem algebraMap_lucasNarayanaPolyInt_eq_div {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
        (lucasNarayanaPolyInt n k) =
      (algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasnomialPolyInt n k) *
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasnomialPolyInt n (k - 1))) /
        algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasPolyInt n) := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℤ)
    (FractionRing (MvPolynomial (Fin 2) ℤ))
  have hden :
      algebraMap (MvPolynomial (Fin 2) ℤ) (FractionRing (MvPolynomial (Fin 2) ℤ))
          (lucasPolyInt n) ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr (lucasPolyInt_ne_zero (hk1.trans hkn))
  rw [eq_div_iff hden, mul_comm, ← map_mul, ← map_mul]
  exact congrArg (algebraMap _ _) (lucasPolyInt_mul_lucasNarayanaPolyInt hk1)

/-- Field-valued quotient formula for `PaperLib.Combinatorics.lucasNarayana`: over a field `K`,
for `1 ≤ k` and `lucasSeq s t n ≠ 0`,
`lucasNarayana s t n k = lucasnomial s t n k * lucasnomial s t n (k - 1) / lucasSeq s t n`. -/
theorem lucasNarayana_eq_div {K : Type*} [Field K] (s t : K) {n k : ℕ} (hk1 : 1 ≤ k)
    (hn : lucasSeq s t n ≠ 0) :
    lucasNarayana s t n k = lucasnomial s t n k * lucasnomial s t n (k - 1) / lucasSeq s t n := by
  rw [eq_div_iff hn, mul_comm, lucasSeq_mul_lucasNarayana s t hk1]

private lemma lucasNarayanaPolyInt_symm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lucasNarayanaPolyInt n (n + 1 - k) = lucasNarayanaPolyInt n k := by
  apply mul_left_cancel₀ (lucasPolyInt_ne_zero (hk1.trans hkn))
  rw [lucasPolyInt_mul_lucasNarayanaPolyInt (by omega : 1 ≤ n + 1 - k),
    lucasPolyInt_mul_lucasNarayanaPolyInt hk1, lucasnomialPolyInt_def, lucasnomialPolyInt_def,
    lucasnomialPolyInt_def, lucasnomialPolyInt_def]
  have h1 := lucasnomial_sub_self
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) (by omega : k - 1 ≤ n)
  rw [show n - (k - 1) = n + 1 - k by omega] at h1
  have h2 := lucasnomial_sub_self
    (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) hkn
  rw [show n + 1 - k - 1 = n - k by omega, h1, h2, mul_comm]

/-- **Palindromic symmetry of Lucas--Narayana elements** over every commutative semiring `R`: for
`1 ≤ k ≤ n`, `lucasNarayana s t n (n + 1 - k) = lucasNarayana s t n k`. -/
theorem lucasNarayana_symm {R : Type*} [CommSemiring R] (s t : R) {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    lucasNarayana s t n (n + 1 - k) = lucasNarayana s t n k := by
  have h := eval₂_lucas_eq s t
    (p := lucasNarayanaPoly n (n + 1 - k)) (q := lucasNarayanaPoly n k) (by
      rw [map_lucasNarayanaPoly_int, map_lucasNarayanaPoly_int]
      exact lucasNarayanaPolyInt_symm hk1 hkn)
  simpa only [eval₂_lucasNarayanaPoly] using h

/-- Classical specialization `(s, t) = (2, -1)` over any commutative ring `R` recovers
`PaperLib.Nat.narayanaNumber n k`. -/
theorem lucasNarayana_two_neg_one {R : Type*} [CommRing R] (n k : ℕ) :
    lucasNarayana (2 : R) (-1) n k = (PaperLib.Nat.narayanaNumber n k : R) := by
  have hZ : lucasNarayana (2 : ℤ) (-1) n k = (PaperLib.Nat.narayanaNumber n k : ℤ) := by
    cases k with
    | zero =>
      cases n with
      | zero => simp
      | succ m => simp [PaperLib.Nat.narayanaNumber_eq_zero_of_zero]
    | succ j =>
      rcases lt_or_ge n (j + 1) with hnk | hkn
      · simp [PaperLib.Nat.narayanaNumber_eq_zero_of_lt hnk, hnk]
      · apply mul_left_cancel₀ (by omega : (n : ℤ) ≠ 0)
        have hlhs := lucasSeq_mul_lucasNarayana (2 : ℤ) (-1) (Nat.succ_pos j) (n := n)
        rw [lucasSeq_two_neg_one, lucasnomial_two_neg_one, lucasnomial_two_neg_one] at hlhs
        have hrhs : (n : ℤ) * (PaperLib.Nat.narayanaNumber n (j + 1) : ℤ) =
            (n.choose (j + 1) : ℤ) * (n.choose j : ℤ) := by
          have h := PaperLib.Nat.mul_narayanaNumber (n := n) (k := j + 1) (Nat.succ_pos j)
          rw [Nat.add_sub_cancel] at h
          exact_mod_cast h
        simpa [Nat.add_sub_cancel, hrhs] using hlhs
  have hev := congrArg (Int.castRingHom R) hZ
  rw [map_lucasNarayana] at hev
  simpa using hev

/-- Low-degree evaluation `N_{\{4, 2\}}(s, t) = s ^ 4 + 3 * s ^ 2 * t + 2 * t ^ 2` over any
commutative semiring `R`. -/
theorem lucasNarayana_four_two {R : Type*} [CommSemiring R] (s t : R) :
    lucasNarayana s t 4 2 = s ^ 4 + 3 * s ^ 2 * t + 2 * t ^ 2 := by
  rw [lucasNarayana_eq_sq_add s t le_rfl (by omega : 2 + 1 ≤ 4)]
  simp only [show 4 - 1 = 3 by rfl, show 2 - 1 = 1 by rfl, show 2 - 2 = 0 by rfl,
    lucasnomial_one_right, lucasnomial_pred_self s t (by omega : 1 ≤ 3),
    lucasnomial_zero_right, lucasSeq_three]
  ring

end LucasNarayanaIdentities

end Combinatorics

end PaperLib
