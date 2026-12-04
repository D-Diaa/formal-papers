module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.CharP.Lemmas

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Ring.GeomSum

/-!
# Alternating Geometric Power Expansions in Exponential Characteristic

In a ring `R` of exponential characteristic `p`, the Frobenius binomial laws
`(a + b) ^ p ^ k = a ^ p ^ k + b ^ p ^ k` and `(a - b) ^ p ^ k = a ^ p ^ k - b ^ p ^ k` for
commuting elements `a, b : R` admit a dual family of geometric power expansions at exponent
`p ^ k - 1`:

1. **Polynomial identity and binomial congruences**
   (`ExpChar.polynomial_add_one_pow_expChar_pow_sub_one`,
   `ExpChar.natCast_choose_expChar_pow_sub_one`): over `(ZMod p)[X]` for a prime `p`,
   `(X + 1) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), C ((-1 : ZMod p) ^ i) * X ^ i`.
   Reading coefficient `i < p ^ k` and mapping via `ZMod.castHom` (or checking `p = 1` directly)
   yields `(((p ^ k - 1).choose i : ℕ) : R) = (-1 : R) ^ i` in any associative unital ring `R`
   with `[ExpChar R p]`, without commutativity or domain hypotheses.
2. **Geometric power expansions for commuting elements**
   (`ExpChar.commute_sub_pow_expChar_pow_sub_one`, `ExpChar.commute_add_pow_expChar_pow_sub_one`,
   `ExpChar.sub_pow_expChar_pow_sub_one`, `ExpChar.sub_one_pow_expChar_pow_sub_one`,
   `ExpChar.geom_sum_expChar_pow_ne_zero`): whenever `Commute a b` holds in a ring `R` of
   exponential characteristic `p`, parity cancellation of `(-1 : R) ^ (p ^ k - 1) = 1` yields
   `(a - b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i)` and
   `(a + b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i * b ^ (p ^ k - 1 - i)`
   for all `p, k : ℕ` (including `p = 1` and `k = 0`). Specializing to `b = 1` removes
   commutativity of `R`, and over rings without zero divisors forces
   `∑ i ∈ Finset.range (p ^ k), a ^ i ≠ 0` whenever `a ≠ 1`.
3. **Finite-field geometric power expansions and sum evaluation**
   (`FiniteField.commute_sub_pow_card_pow_sub_one`, `FiniteField.sub_pow_card_sub_one`,
   `FiniteField.sub_pow_sq_card_sub_one`, `FiniteField.sub_one_pow_card_sub_one`,
   `FiniteField.sub_one_pow_sq_card_sub_one`, `FiniteField.geom_sum_card_of_ne_one`,
   `FiniteField.geom_sum_card_eq_zero_iff`): over a finite field `F` of cardinality `q` (and any
   `F`-algebra), `(a - b) ^ (q ^ m - 1)` expands into the geometric sum of length `q ^ m` (in
   particular at `q - 1` and `q ^ 2 - 1`), evaluating `∑ i ∈ Finset.range q, a ^ i` to `1` for
   `a ≠ 1` and `0` iff `a = 1`.
4. **Characteristic-`3` witnesses and rational/noncommutative counterexamples**: positive binomial,
   polynomial, and finite-field witnesses on `ZMod 3`, contrasted with failure over `Polynomial ℚ`,
   sharpness of `i < p ^ k`, and failure of the expansion for noncommuting matrices in
   `Matrix (Fin 2) (Fin 2) (ZMod 3)`.

## Main declarations

* `ExpChar.polynomial_add_one_pow_expChar_pow_sub_one`: alternating geometric expansion of
  `(X + 1) ^ (p ^ k - 1)` in `(ZMod p)[X]`.
* `ExpChar.natCast_choose_expChar_pow_sub_one`: `(((p ^ k - 1).choose i : ℕ) : R) = (-1 : R) ^ i`
  for `i < p ^ k` in any ring `R` with `[ExpChar R p]`.
* `ExpChar.commute_sub_pow_expChar_pow_sub_one`, `ExpChar.commute_add_pow_expChar_pow_sub_one`:
  non-alternating and alternating geometric expansions at exponent `p ^ k - 1` for commuting
  elements in `[Ring R]`.
* `ExpChar.sub_pow_expChar_pow_sub_one`, `ExpChar.add_pow_expChar_pow_sub_one`: commutative-ring
  geometric power expansions at `p ^ k - 1`.
* `ExpChar.sub_one_pow_expChar_pow_sub_one`, `ExpChar.one_sub_pow_expChar_pow_sub_one`,
  `ExpChar.add_one_pow_expChar_pow_sub_one`: one-variable geometric power expansions in `[Ring R]`.
* `ExpChar.commute_sub_pow_expChar_sub_one`, `ExpChar.sub_pow_expChar_sub_one`,
  `ExpChar.sub_one_pow_expChar_sub_one`: `k = 1` geometric power expansions at exponent `p - 1`.
* `ExpChar.geom_sum_expChar_pow_ne_zero`: nonvanishing of `∑ i ∈ Finset.range (p ^ k), a ^ i` for
  `a ≠ 1` in a ring without zero divisors.
* `FiniteField.commute_sub_pow_card_pow_sub_one`, `FiniteField.sub_pow_card_pow_sub_one`,
  `FiniteField.sub_one_pow_card_pow_sub_one`: finite-field `(q ^ m - 1)`-st geometric expansions
  over `F`-algebras and `F`.
* `FiniteField.sub_pow_card_sub_one`, `FiniteField.sub_pow_sq_card_sub_one`,
  `FiniteField.sub_one_pow_card_sub_one`, `FiniteField.sub_one_pow_sq_card_sub_one`: finite-field
  `(q - 1)`-st and `(q ^ 2 - 1)`-st geometric power expansions.
* `FiniteField.sum_range_card_pow_mul_pow_eq_one`,
  `FiniteField.sum_range_card_pow_mul_pow_eq_zero_iff`, `FiniteField.geom_sum_card_of_ne_one`,
  `FiniteField.geom_sum_card_eq_zero_iff`: exact finite-field evaluation of geometric sums of
  length `Fintype.card F`.
* `ExpChar.natCast_choose_zmod_three_witness`, `ExpChar.polynomial_add_one_sq_zmod_three_witness`,
  `ExpChar.polynomial_sub_one_sq_zmod_three_witness`,
  `FiniteField.geom_sum_card_zmod_three_witness`, `ExpChar.polynomial_sub_one_sq_rat_ne_witness`,
  `ExpChar.natCast_choose_zmod_three_sharpness_witness`,
  `ExpChar.exists_not_sub_pow_expChar_pow_sub_one_matrix_zmod_three`: nontrivial positive and
  negative witnesses.
-/

@[expose] public section

namespace ExpChar

section PolynomialAndChoose

/-- In `(ZMod p)[X]` for a prime `p`, `(X + 1) ^ (p ^ k - 1)` expands as the alternating geometric
polynomial `∑ i ∈ Finset.range (p ^ k), C ((-1 : ZMod p) ^ i) * X ^ i`. -/
theorem polynomial_add_one_pow_expChar_pow_sub_one {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k - 1) =
      ∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : ZMod p) ^ i) * Polynomial.X ^ i := by
  let S : Polynomial (ZMod p) :=
    ∑ i ∈ Finset.range (p ^ k), Polynomial.C ((-1 : ZMod p) ^ i) * Polynomial.X ^ i
  have hS_eq : S = ∑ i ∈ Finset.range (p ^ k), (-Polynomial.X) ^ i * (1 : Polynomial (ZMod p)) ^
      (p ^ k - 1 - i) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, neg_pow (Polynomial.X : Polynomial (ZMod p)), Polynomial.C_pow,
      Polynomial.C_neg, Polynomial.C_1]
  have htel := TauCeti.mul_geom_sum₂_add_pow (-Polynomial.X : Polynomial (ZMod p)) 1 (p ^ k)
  rw [← hS_eq, one_pow, mul_one] at htel
  have hmul : (Polynomial.X + 1 : Polynomial (ZMod p)) * S =
      (Polynomial.X + 1 : Polynomial (ZMod p)) *
        (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k - 1) := by
    have hneg_pow : (-Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) = -Polynomial.X ^ (p ^ k) :=
      TauCeti.neg_pow_expChar_pow p k (Polynomial.X : Polynomial (ZMod p))
    have hadd_pow : (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k) =
        Polynomial.X ^ (p ^ k) + 1 := by
      simpa only [one_pow] using add_pow_expChar_pow (Polynomial.X : Polynomial (ZMod p)) 1 p k
    have hq_pos : 1 ≤ p ^ k := expChar_pow_pos (ZMod p) p k
    calc
      (Polynomial.X + 1 : Polynomial (ZMod p)) * S
          = S - (-Polynomial.X) * S := by ring
      _ = (S + (-Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k)) -
            (-Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) - (-Polynomial.X) * S := by ring
      _ = 1 - (-Polynomial.X : Polynomial (ZMod p)) ^ (p ^ k) := by
          rw [← htel]
          ring
      _ = Polynomial.X ^ (p ^ k) + 1 := by
          rw [hneg_pow, sub_neg_eq_add, add_comm]
      _ = (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k) := hadd_pow.symm
      _ = (Polynomial.X + 1 : Polynomial (ZMod p)) *
            (Polynomial.X + 1 : Polynomial (ZMod p)) ^ (p ^ k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hq_pos]
  have hX1_ne : (Polynomial.X + 1 : Polynomial (ZMod p)) ≠ 0 := by
    simpa only [Polynomial.C_1] using Polynomial.X_add_C_ne_zero (1 : ZMod p)
  exact (mul_left_cancel₀ hX1_ne hmul).symm

/-- In any associative unital ring `R` of exponential characteristic `p`, every binomial coefficient
`(p ^ k - 1).choose i` with `i < p ^ k` satisfies `(((p ^ k - 1).choose i : ℕ) : R) = (-1 : R) ^ i`.
-/
theorem natCast_choose_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    {i : ℕ} (hi : i < p ^ k) :
    (((p ^ k - 1).choose i : ℕ) : R) = (-1 : R) ^ i := by
  rcases ‹ExpChar R p› with _ | hp
  · simp only [one_pow, tsub_self] at hi ⊢
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simp
  · have : Fact p.Prime := ⟨hp⟩
    have hcoeff := congrArg (fun f : Polynomial (ZMod p) ↦ f.coeff i)
      (polynomial_add_one_pow_expChar_pow_sub_one (p := p) k)
    rw [Polynomial.coeff_X_add_one_pow, Polynomial.finsetSum_coeff] at hcoeff
    have hzmod : (((p ^ k - 1).choose i : ℕ) : ZMod p) = (-1 : ZMod p) ^ i := by
      rw [hcoeff]
      simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_range.mpr hi, ↓reduceIte]
    have hmap := congrArg (ZMod.castHom (dvd_rfl : p ∣ p) R) hzmod
    simpa only [map_natCast, map_pow, map_neg, map_one] using hmap

end PolynomialAndChoose

section CommutingExpansions

private lemma neg_one_pow_expChar_pow_sub_one (R : Type*) [Ring R] (p k : ℕ) [ExpChar R p] :
    (-1 : R) ^ (p ^ k - 1) = 1 := by
  calc
    (-1 : R) ^ (p ^ k - 1)
        = (-1 : R) ^ (p ^ k - 1) * ((-1 : R) * (-1 : R)) := by
          rw [neg_mul_neg, one_mul, mul_one]
    _ = (-1 : R) ^ (p ^ k) * (-1 : R) := by
          rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel (expChar_pow_pos R p k)]
    _ = 1 := by
          rw [neg_one_pow_expChar_pow, neg_mul_neg, one_mul]

private lemma neg_one_pow_sub_eq_of_lt {R : Type*} [Ring R] (p k i : ℕ) [ExpChar R p]
    (hi : i < p ^ k) :
    (-1 : R) ^ (p ^ k - 1 - i) = (-1 : R) ^ i := by
  have hle : i ≤ p ^ k - 1 := Nat.le_pred_of_lt hi
  calc
    (-1 : R) ^ (p ^ k - 1 - i)
        = (-1 : R) ^ (p ^ k - 1 - i) * ((-1 : R) ^ i * (-1 : R) ^ i) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
    _ = (-1 : R) ^ (p ^ k - 1) * (-1 : R) ^ i := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
    _ = (-1 : R) ^ i := by
          rw [neg_one_pow_expChar_pow_sub_one R p k, one_mul]

/-- **Geometric power expansion for commuting elements**: in any associative unital ring `R` of
exponential characteristic `p`, if `a` and `b` commute, then
`(a - b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i)`. -/
theorem commute_sub_pow_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    {a b : R} (hab : Commute a b) :
    (a - b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i) := by
  rw [sub_eq_add_neg, hab.neg_right.add_pow (p ^ k - 1),
    Nat.sub_add_cancel (expChar_pow_pos R p k)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < p ^ k := Finset.mem_range.mp hi
  have hle : i ≤ p ^ k - 1 := Nat.le_pred_of_lt hi_lt
  rw [neg_pow, natCast_choose_expChar_pow_sub_one p k hi_lt]
  have hcomm1 : Commute (a ^ i) ((-1 : R) ^ (p ^ k - 1 - i)) :=
    (Commute.neg_one_right _).pow_right _
  have hcomm2 : Commute (b ^ (p ^ k - 1 - i)) ((-1 : R) ^ i) :=
    (Commute.neg_one_right _).pow_right _
  have hcomm3 : Commute (a ^ i) ((-1 : R) ^ i) :=
    (Commute.neg_one_right _).pow_right _
  calc
    a ^ i * ((-1 : R) ^ (p ^ k - 1 - i) * b ^ (p ^ k - 1 - i)) * (-1 : R) ^ i
        = (a ^ i * (-1 : R) ^ (p ^ k - 1 - i)) * (b ^ (p ^ k - 1 - i) * (-1 : R) ^ i) := by
          rw [mul_assoc (a ^ i), mul_assoc (a ^ i), mul_assoc]
    _ = ((-1 : R) ^ (p ^ k - 1 - i) * a ^ i) * ((-1 : R) ^ i * b ^ (p ^ k - 1 - i)) := by
          rw [hcomm1.eq, hcomm2.eq]
    _ = (-1 : R) ^ (p ^ k - 1 - i) * ((a ^ i * (-1 : R) ^ i) * b ^ (p ^ k - 1 - i)) := by
          rw [mul_assoc ((-1 : R) ^ (p ^ k - 1 - i)), ← mul_assoc (a ^ i)]
    _ = (-1 : R) ^ (p ^ k - 1 - i) * (((-1 : R) ^ i * a ^ i) * b ^ (p ^ k - 1 - i)) := by
          rw [hcomm3.eq]
    _ = ((-1 : R) ^ (p ^ k - 1 - i) * (-1 : R) ^ i) * (a ^ i * b ^ (p ^ k - 1 - i)) := by
          rw [mul_assoc ((-1 : R) ^ i), ← mul_assoc ((-1 : R) ^ (p ^ k - 1 - i))]
    _ = (-1 : R) ^ (p ^ k - 1) * (a ^ i * b ^ (p ^ k - 1 - i)) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
    _ = a ^ i * b ^ (p ^ k - 1 - i) := by
          rw [neg_one_pow_expChar_pow_sub_one R p k, one_mul]

/-- **Alternating geometric power expansion for commuting elements**: in any associative unital ring
`R` of exponential characteristic `p`, if `a` and `b` commute, then
`(a + b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i * b ^ (p ^ k - 1 - i)`.
-/
theorem commute_add_pow_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    {a b : R} (hab : Commute a b) :
    (a + b) ^ (p ^ k - 1) =
      ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i * b ^ (p ^ k - 1 - i) := by
  have hsub := commute_sub_pow_expChar_pow_sub_one p k hab.neg_right
  rw [sub_neg_eq_add] at hsub
  rw [hsub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_lt : i < p ^ k := Finset.mem_range.mp hi
  have hcomm : Commute (a ^ i) ((-1 : R) ^ (p ^ k - 1 - i)) :=
    (Commute.neg_one_right _).pow_right _
  rw [neg_pow, ← mul_assoc, hcomm.eq, neg_one_pow_sub_eq_of_lt p k i hi_lt]

/-- In any commutative ring `R` of exponential characteristic `p`,
`(a - b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i)`. -/
theorem sub_pow_expChar_pow_sub_one {R : Type*} [CommRing R] (p k : ℕ) [ExpChar R p]
    (a b : R) :
    (a - b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i * b ^ (p ^ k - 1 - i) :=
  commute_sub_pow_expChar_pow_sub_one p k (Commute.all a b)

/-- In any commutative ring `R` of exponential characteristic `p`,
`(a + b) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i * b ^ (p ^ k - 1 - i)`.
-/
theorem add_pow_expChar_pow_sub_one {R : Type*} [CommRing R] (p k : ℕ) [ExpChar R p]
    (a b : R) :
    (a + b) ^ (p ^ k - 1) =
      ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i * b ^ (p ^ k - 1 - i) :=
  commute_add_pow_expChar_pow_sub_one p k (Commute.all a b)

/-- In any associative unital ring `R` of exponential characteristic `p`,
`(a - 1) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i`. -/
theorem sub_one_pow_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    (a : R) :
    (a - 1) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i := by
  simpa only [one_pow, mul_one] using
    commute_sub_pow_expChar_pow_sub_one p k (Commute.one_right a)

/-- In any associative unital ring `R` of exponential characteristic `p`,
`(1 - a) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i`. -/
theorem one_sub_pow_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    (a : R) :
    (1 - a) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), a ^ i := by
  rw [commute_sub_pow_expChar_pow_sub_one p k (Commute.one_left a)]
  simp only [one_pow, one_mul]
  exact Finset.sum_range_reflect (fun i ↦ a ^ i) (p ^ k)

/-- In any associative unital ring `R` of exponential characteristic `p`,
`(a + 1) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i`. -/
theorem add_one_pow_expChar_pow_sub_one {R : Type*} [Ring R] (p k : ℕ) [ExpChar R p]
    (a : R) :
    (a + 1) ^ (p ^ k - 1) = ∑ i ∈ Finset.range (p ^ k), (-1 : R) ^ i * a ^ i := by
  simpa only [one_pow, mul_one] using
    commute_add_pow_expChar_pow_sub_one p k (Commute.one_right a)

/-- The `k = 1` commuting geometric expansion: in `[Ring R]` with `[ExpChar R p]`, if
`Commute a b`, then `(a - b) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i)`. -/
theorem commute_sub_pow_expChar_sub_one {R : Type*} [Ring R] (p : ℕ) [ExpChar R p]
    {a b : R} (hab : Commute a b) :
    (a - b) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i) := by
  simpa only [pow_one] using commute_sub_pow_expChar_pow_sub_one p 1 hab

/-- The `k = 1` commutative geometric expansion: in `[CommRing R]` with `[ExpChar R p]`,
`(a - b) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i)`. -/
theorem sub_pow_expChar_sub_one {R : Type*} [CommRing R] (p : ℕ) [ExpChar R p] (a b : R) :
    (a - b) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i * b ^ (p - 1 - i) :=
  commute_sub_pow_expChar_sub_one p (Commute.all a b)

/-- The `k = 1` one-variable geometric expansion: in `[Ring R]` with `[ExpChar R p]`,
`(a - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i`. -/
theorem sub_one_pow_expChar_sub_one {R : Type*} [Ring R] (p : ℕ) [ExpChar R p] (a : R) :
    (a - 1) ^ (p - 1) = ∑ i ∈ Finset.range p, a ^ i := by
  simpa only [pow_one] using sub_one_pow_expChar_pow_sub_one p 1 a

/-- In a ring `R` of exponential characteristic `p` without zero divisors, the geometric sum
`∑ i ∈ Finset.range (p ^ k), a ^ i` is nonzero whenever `a ≠ 1`. -/
theorem geom_sum_expChar_pow_ne_zero {R : Type*} [Ring R] [NoZeroDivisors R] (p k : ℕ)
    [ExpChar R p] {a : R} (ha : a ≠ 1) :
    ∑ i ∈ Finset.range (p ^ k), a ^ i ≠ 0 := by
  have hnt : Nontrivial R := ⟨⟨a, 1, ha⟩⟩
  rw [← sub_one_pow_expChar_pow_sub_one p k a]
  exact pow_ne_zero _ (sub_ne_zero.mpr ha)

end CommutingExpansions

end ExpChar

namespace FiniteField

section CardPowExpansions

/-- Over a finite field `F` of cardinality `q = Fintype.card F` and any associative unital
`F`-algebra `A`, commuting elements `a, b : A` satisfy
`(a - b) ^ (q ^ m - 1) = ∑ i ∈ Finset.range (q ^ m), a ^ i * b ^ (q ^ m - 1 - i)`. -/
theorem commute_sub_pow_card_pow_sub_one {F A : Type*} [Field F] [Fintype F] [Ring A]
    [Algebra F A] (m : ℕ) {a b : A} (hab : Commute a b) :
    (a - b) ^ (Fintype.card F ^ m - 1) =
      ∑ i ∈ Finset.range (Fintype.card F ^ m), a ^ i * b ^ (Fintype.card F ^ m - 1 - i) := by
  by_cases hnt : Nontrivial A
  · obtain ⟨p, hchar, n, hp, hcard⟩ := card' F
    have hExpF : ExpChar F p := ExpChar.prime hp
    have hExpA : ExpChar A p :=
      expChar_of_injective_algebraMap (algebraMap F A).injective p
    rw [hcard, ← pow_mul]
    exact ExpChar.commute_sub_pow_expChar_pow_sub_one p ((n : ℕ) * m) hab
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- In a finite field `F` of cardinality `q = Fintype.card F`, for every `m : ℕ` and `a, b : F`,
`(a - b) ^ (q ^ m - 1) = ∑ i ∈ Finset.range (q ^ m), a ^ i * b ^ (q ^ m - 1 - i)`. -/
theorem sub_pow_card_pow_sub_one {F : Type*} [Field F] [Fintype F] (m : ℕ) (a b : F) :
    (a - b) ^ (Fintype.card F ^ m - 1) =
      ∑ i ∈ Finset.range (Fintype.card F ^ m), a ^ i * b ^ (Fintype.card F ^ m - 1 - i) :=
  commute_sub_pow_card_pow_sub_one m (Commute.all a b)

/-- In a finite field `F` of cardinality `q = Fintype.card F`, for every `m : ℕ` and `a : F`,
`(a - 1) ^ (q ^ m - 1) = ∑ i ∈ Finset.range (q ^ m), a ^ i`. -/
theorem sub_one_pow_card_pow_sub_one {F : Type*} [Field F] [Fintype F] (m : ℕ) (a : F) :
    (a - 1) ^ (Fintype.card F ^ m - 1) = ∑ i ∈ Finset.range (Fintype.card F ^ m), a ^ i := by
  simpa only [one_pow, mul_one] using sub_pow_card_pow_sub_one m a 1

/-- In a finite field `F` of cardinality `q = Fintype.card F`,
`(a - b) ^ (q - 1) = ∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i)`. -/
theorem sub_pow_card_sub_one {F : Type*} [Field F] [Fintype F] (a b : F) :
    (a - b) ^ (Fintype.card F - 1) =
      ∑ i ∈ Finset.range (Fintype.card F), a ^ i * b ^ (Fintype.card F - 1 - i) := by
  simpa only [pow_one] using sub_pow_card_pow_sub_one 1 a b

/-- In a finite field `F` of cardinality `q = Fintype.card F`,
`(a - b) ^ (q ^ 2 - 1) = ∑ i ∈ Finset.range (q ^ 2), a ^ i * b ^ (q ^ 2 - 1 - i)`. -/
theorem sub_pow_sq_card_sub_one {F : Type*} [Field F] [Fintype F] (a b : F) :
    (a - b) ^ (Fintype.card F ^ 2 - 1) =
      ∑ i ∈ Finset.range (Fintype.card F ^ 2), a ^ i * b ^ (Fintype.card F ^ 2 - 1 - i) :=
  sub_pow_card_pow_sub_one 2 a b

/-- In a finite field `F` of cardinality `q = Fintype.card F`,
`(a - 1) ^ (q - 1) = ∑ i ∈ Finset.range q, a ^ i`. -/
theorem sub_one_pow_card_sub_one {F : Type*} [Field F] [Fintype F] (a : F) :
    (a - 1) ^ (Fintype.card F - 1) = ∑ i ∈ Finset.range (Fintype.card F), a ^ i := by
  simpa only [pow_one] using sub_one_pow_card_pow_sub_one 1 a

/-- In a finite field `F` of cardinality `q = Fintype.card F`,
`(a - 1) ^ (q ^ 2 - 1) = ∑ i ∈ Finset.range (q ^ 2), a ^ i`. -/
theorem sub_one_pow_sq_card_sub_one {F : Type*} [Field F] [Fintype F] (a : F) :
    (a - 1) ^ (Fintype.card F ^ 2 - 1) = ∑ i ∈ Finset.range (Fintype.card F ^ 2), a ^ i :=
  sub_one_pow_card_pow_sub_one 2 a

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, if `a ≠ b`, then
`∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) = 1`. -/
theorem sum_range_card_pow_mul_pow_eq_one {F : Type*} [Field F] [Fintype F] {a b : F}
    (hab : a ≠ b) :
    ∑ i ∈ Finset.range (Fintype.card F), a ^ i * b ^ (Fintype.card F - 1 - i) = 1 := by
  rw [← sub_pow_card_sub_one a b]
  exact pow_card_sub_one_eq_one (a - b) (sub_ne_zero.mpr hab)

/-- Over a finite field `F` of cardinality `q = Fintype.card F`,
`∑ i ∈ Finset.range q, a ^ i * b ^ (q - 1 - i) = 0 ↔ a = b`. -/
theorem sum_range_card_pow_mul_pow_eq_zero_iff {F : Type*} [Field F] [Fintype F] (a b : F) :
    ∑ i ∈ Finset.range (Fintype.card F), a ^ i * b ^ (Fintype.card F - 1 - i) = 0 ↔ a = b := by
  have hpos : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  rw [← sub_pow_card_sub_one a b, pow_eq_zero_iff hpos, sub_eq_zero]

/-- Over a finite field `F` of cardinality `q = Fintype.card F`, if `a ≠ 1`, then
`∑ i ∈ Finset.range q, a ^ i = 1`. -/
theorem geom_sum_card_of_ne_one {F : Type*} [Field F] [Fintype F] {a : F} (ha : a ≠ 1) :
    ∑ i ∈ Finset.range (Fintype.card F), a ^ i = 1 := by
  rw [← sub_one_pow_card_sub_one a]
  exact pow_card_sub_one_eq_one (a - 1) (sub_ne_zero.mpr ha)

/-- Over a finite field `F` of cardinality `q = Fintype.card F`,
`∑ i ∈ Finset.range q, a ^ i = 0 ↔ a = 1`. -/
theorem geom_sum_card_eq_zero_iff {F : Type*} [Field F] [Fintype F] (a : F) :
    ∑ i ∈ Finset.range (Fintype.card F), a ^ i = 0 ↔ a = 1 := by
  have hpos : Fintype.card F - 1 ≠ 0 := Nat.sub_ne_zero_of_lt Fintype.one_lt_card
  rw [← sub_one_pow_card_sub_one a, pow_eq_zero_iff hpos, sub_eq_zero]

end CardPowExpansions

end FiniteField

section Witnesses

namespace ExpChar

/-- Positive binomial witness on `ZMod 3`: `((3 ^ 2 - 1).choose 5 : ZMod 3) = (-1 : ZMod 3) ^ 5`. -/
theorem natCast_choose_zmod_three_witness :
    (((3 ^ 2 - 1).choose 5 : ℕ) : ZMod 3) = (-1 : ZMod 3) ^ 5 :=
  natCast_choose_expChar_pow_sub_one 3 2 (by decide)

/-- Positive alternating polynomial witness over `(ZMod 3)[X]`:
`(X + 1) ^ (3 - 1) = ∑ i ∈ Finset.range 3, C ((-1 : ZMod 3) ^ i) * X ^ i`. -/
theorem polynomial_add_one_sq_zmod_three_witness :
    (Polynomial.X + 1 : Polynomial (ZMod 3)) ^ (3 - 1) =
      ∑ i ∈ Finset.range 3, Polynomial.C ((-1 : ZMod 3) ^ i) * Polynomial.X ^ i := by
  simpa only [pow_one] using polynomial_add_one_pow_expChar_pow_sub_one (p := 3) 1

/-- Positive geometric polynomial witness over `(ZMod 3)[X]`:
`(X - 1) ^ (3 - 1) = ∑ i ∈ Finset.range 3, X ^ i`. -/
theorem polynomial_sub_one_sq_zmod_three_witness :
    (Polynomial.X - 1 : Polynomial (ZMod 3)) ^ (3 - 1) =
      ∑ i ∈ Finset.range 3, Polynomial.X ^ i := by
  simpa only [pow_one] using
    sub_one_pow_expChar_pow_sub_one (R := Polynomial (ZMod 3)) 3 1 Polynomial.X

/-- Negative characteristic-zero witness over `Polynomial ℚ`:
`(X - 1 : Polynomial ℚ) ^ (3 - 1) ≠ ∑ i ∈ Finset.range 3, X ^ i`. -/
theorem polynomial_sub_one_sq_rat_ne_witness :
    (Polynomial.X - 1 : Polynomial ℚ) ^ (3 - 1) ≠ ∑ i ∈ Finset.range 3, Polynomial.X ^ i := by
  intro h
  have hev := congrArg (Polynomial.evalRingHom 1) h
  simp only [map_pow, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_one, sub_self,
    map_sum, one_pow, Finset.sum_const, Finset.card_range, nsmul_one] at hev
  norm_num at hev

/-- Sharpness witness for `i < p ^ k` in `ExpChar.natCast_choose_expChar_pow_sub_one`: at
`p = 3, k = 1, i = 3`, `((3 ^ 1 - 1).choose 3 : ZMod 3) ≠ (-1 : ZMod 3) ^ 3`. -/
theorem natCast_choose_zmod_three_sharpness_witness :
    (((3 ^ 1 - 1).choose 3 : ℕ) : ZMod 3) ≠ (-1 : ZMod 3) ^ 3 := by
  decide

private def matE11 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

private def matE12 : Matrix (Fin 2) (Fin 2) (ZMod 3) :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Sharpness witness for `Commute a b` in `ExpChar.commute_sub_pow_expChar_pow_sub_one`: over the
noncommutative ring `Matrix (Fin 2) (Fin 2) (ZMod 3)` of characteristic `3`, there exist `a, b`
such that `(a - b) ^ (3 ^ 1 - 1) ≠ ∑ i ∈ Finset.range (3 ^ 1), a ^ i * b ^ (3 ^ 1 - 1 - i)`. -/
theorem exists_not_sub_pow_expChar_pow_sub_one_matrix_zmod_three :
    ∃ a b : Matrix (Fin 2) (Fin 2) (ZMod 3),
      (a - b) ^ (3 ^ 1 - 1) ≠ ∑ i ∈ Finset.range (3 ^ 1), a ^ i * b ^ (3 ^ 1 - 1 - i) := by
  refine ⟨matE11, matE12, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp only [pow_one, Nat.reduceSub, sq, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, Nat.sub_zero, pow_zero, one_mul, mul_one,
    show (2 : ℕ) - 1 = 1 by rfl, show (2 : ℕ) - 2 = 0 by rfl] at h01
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, matE11,
    matE12, Matrix.of_apply] at h01
  revert h01
  decide

end ExpChar

namespace FiniteField

/-- Positive finite-field witness over `ZMod 3`: `(2 - 1) ^ (Fintype.card (ZMod 3) - 1) = 1` and
`∑ i ∈ Finset.range (Fintype.card (ZMod 3)), (2 : ZMod 3) ^ i = 1`. -/
theorem geom_sum_card_zmod_three_witness :
    ((2 : ZMod 3) - 1) ^ (Fintype.card (ZMod 3) - 1) = 1 ∧
      ∑ i ∈ Finset.range (Fintype.card (ZMod 3)), (2 : ZMod 3) ^ i = 1 := by
  have hne : (2 : ZMod 3) ≠ 1 := by decide
  refine ⟨?_, geom_sum_card_of_ne_one hne⟩
  rw [sub_one_pow_card_sub_one, geom_sum_card_of_ne_one hne]

end FiniteField

end Witnesses
