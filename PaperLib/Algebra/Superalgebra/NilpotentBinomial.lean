/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Superalgebra.SuperCDGA
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.RingTheory.Binomial

import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.Tactic.Ring

/-!
# Nilpotent Binomial Series, Laurent Superpowers, and Grassmann Pair Sums

Finite binomial series `(1 + y) ^ r` for nilpotent elements in algebras over binomial rings,
half-integer Laurent and polynomial superpowers `(T^2 + y) ^ (n + 1/2)` with polynomiality
criteria and double-factorial degree-one coefficients, power expansions and nonvanishing of the
Grassmann pair sum `∑ i, θᵢ θ̄ᵢ` in `SemiFreeAlgebra`, and the quadratic differential Grassmann
identity for even superderivations, all proved under standard Lean axioms.

## Main declarations

- `PaperLib.Algebra.Superalgebra.nilpotentBinomial`,
  `PaperLib.Algebra.Superalgebra.nilpotentBinomial_add`,
  `PaperLib.Algebra.Superalgebra.nilpotentBinomial_natCast`,
  `PaperLib.Algebra.Superalgebra.nilpotentBinomial_half_sq`,
  `PaperLib.Algebra.Superalgebra.nilpotentBinomial_half_int_sq`,
  `PaperLib.Algebra.Superalgebra.laurentSuperPower`,
  `PaperLib.Algebra.Superalgebra.laurentSuperPower_sq`,
  `PaperLib.Algebra.Superalgebra.laurentSuperPower_mem_range_toLaurent_iff`,
  `PaperLib.Algebra.Superalgebra.polySuperPower`,
  `PaperLib.Algebra.Superalgebra.toLaurent_polySuperPower`,
  `PaperLib.Algebra.Superalgebra.polySuperPower_sq`,
  `PaperLib.Algebra.Superalgebra.coeff_polySuperPower_one`,
  `PaperLib.Algebra.Superalgebra.grassmannPair`,
  `PaperLib.Algebra.Superalgebra.grassmannPairSum`,
  `PaperLib.Algebra.Superalgebra.grassmannPairSum_pow`,
  `PaperLib.Algebra.Superalgebra.grassmannPairSum_pow_succ_eq_zero`,
  `PaperLib.Algebra.Superalgebra.grassmannPairSum_pow_top`,
  `PaperLib.Algebra.Superalgebra.grassmannPairSum_pow_ne_zero`,
  `PaperLib.Algebra.Superalgebra.polySuperPower_grassmannPairSum_coeff_one`,
  `PaperLib.Algebra.Superalgebra.differential_grassmann_identity_of_sq_zero`,
  `PaperLib.Algebra.Superalgebra.differential_grassmann_identity`

## References

- F. A. Berezin, *Introduction to Superanalysis*, Springer, Dordrecht, 1987,
  DOI `10.1007/978-94-017-1963-6`.
- N. Bourbaki, *Algebra II: Chapters 4–7*, Springer, Berlin, 1990, ISBN `3-540-19375-8`.
- V. S. Varadarajan, *Supersymmetry for Mathematicians: An Introduction*, Courant Lecture Notes
  in Mathematics 11, AMS, Providence, RI, 2004, DOI `10.1090/cln/011`.
-/

public section

open scoped LaurentPolynomial Polynomial TensorProduct
open _root_.Superalgebra

namespace PaperLib.Algebra.Superalgebra

/-! ### Finite nilpotent binomial series -/

section NilpotentBinomial

private lemma pow_eq_zero_of_le {A : Type*} [MonoidWithZero A] {y : A} {M k : ℕ}
    (hy : y ^ (M + 1) = 0) (hk : M + 1 ≤ k) : y ^ k = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [pow_add, hy, zero_mul]

variable {R A : Type*} [CommRing R] [BinomialRing R] [Ring A] [Algebra R A]

/-- Truncated finite binomial series `∑ k ∈ range (M + 1), Ring.choose r k • y ^ k`. -/
def nilpotentBinomial (r : R) (M : ℕ) (y : A) : A :=
  ∑ k ∈ Finset.range (M + 1), Ring.choose r k • y ^ k

/-- Definitional unfolding of `nilpotentBinomial`. -/
theorem nilpotentBinomial_def (r : R) (M : ℕ) (y : A) :
    nilpotentBinomial r M y = ∑ k ∈ Finset.range (M + 1), Ring.choose r k • y ^ k := by rfl

/-- Evaluating `nilpotentBinomial r M` at `0` yields `1`. -/
@[simp, grind =] theorem nilpotentBinomial_zero (r : R) (M : ℕ) :
    nilpotentBinomial r M (0 : A) = 1 := by
  rw [nilpotentBinomial_def, Finset.sum_range_succ']
  simp [pow_zero, zero_pow (Nat.succ_ne_zero _)]

/-- At exponent `0`, `nilpotentBinomial 0 M y` equals `1`. -/
@[simp, grind =] theorem nilpotentBinomial_zero_left (M : ℕ) (y : A) :
    nilpotentBinomial (0 : R) M y = 1 := by
  rw [nilpotentBinomial_def, Finset.sum_range_succ',
    Finset.sum_eq_zero fun k _ ↦ by rw [Ring.choose_zero_succ, zero_smul],
    zero_add, pow_zero, Ring.choose_zero_right, one_smul]

/-- At truncation order `0`, `nilpotentBinomial r 0 y` equals `1`. -/
@[simp, grind =] theorem nilpotentBinomial_zero_order (r : R) (y : A) :
    nilpotentBinomial r 0 y = 1 := by
  rw [nilpotentBinomial_def, Finset.range_one, Finset.sum_singleton, pow_zero,
    Ring.choose_zero_right, one_smul]

/-- Increasing truncation order beyond nilpotency index leaves `nilpotentBinomial` unchanged. -/
theorem nilpotentBinomial_congr_order {r : R} {M N : ℕ} {y : A} (hMN : M ≤ N)
    (hy : y ^ (M + 1) = 0) : nilpotentBinomial r N y = nilpotentBinomial r M y := by
  rw [nilpotentBinomial_def, nilpotentBinomial_def]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMN)) fun k _ hkM ↦ ?_).symm
  rw [Finset.mem_range, not_lt] at hkM; rw [pow_eq_zero_of_le hy hkM, smul_zero]

/-- For `n : ℕ`, `nilpotentBinomial (n : R) M y = (1 + y) ^ n` when `y ^ (M + 1) = 0`. -/
theorem nilpotentBinomial_natCast {n M : ℕ} {y : A} (hy : y ^ (M + 1) = 0) :
    nilpotentBinomial (n : R) M y = (1 + y) ^ n := by
  rw [nilpotentBinomial_def, add_comm 1 y, (Commute.one_right y).add_pow n]
  have hterm (k : ℕ) : Ring.choose (n : R) k • y ^ k = y ^ k * (1 : A) ^ (n - k) * n.choose k := by
    rw [one_pow, mul_one, (Nat.cast_commute (n.choose k) (y ^ k)).eq.symm, ← nsmul_eq_mul,
      Ring.choose_natCast, Nat.cast_smul_eq_nsmul]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m]
  rcases le_total M n with hMn | hnM
  · exact Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hMn)) fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk; rw [pow_eq_zero_of_le hy hk, zero_mul, zero_mul]
  · exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnM)) fun k _ hk ↦ by
      rw [Finset.mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, mul_zero]).symm

/-- **Multiplicativity of nilpotent binomial series**: if `y ^ (M + 1) = 0`, then
`nilpotentBinomial r₁ M y * nilpotentBinomial r₂ M y = nilpotentBinomial (r₁ + r₂) M y`. -/
theorem nilpotentBinomial_add {r₁ r₂ : R} {M : ℕ} {y : A} (hy : y ^ (M + 1) = 0) :
    nilpotentBinomial r₁ M y * nilpotentBinomial r₂ M y = nilpotentBinomial (r₁ + r₂) M y := by
  classical
  rw [nilpotentBinomial_def, nilpotentBinomial_def, nilpotentBinomial_def, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, ← pow_add, ← Finset.sum_product']
  let S := (Finset.range (M + 1) ×ˢ Finset.range (M + 1)).filter
    (fun ij : ℕ × ℕ ↦ ij.1 + ij.2 < M + 1)
  have hfilt : ∑ ij ∈ Finset.range (M + 1) ×ˢ Finset.range (M + 1),
      (Ring.choose r₁ ij.1 * Ring.choose r₂ ij.2) • y ^ (ij.1 + ij.2) =
      ∑ ij ∈ S, (Ring.choose r₁ ij.1 * Ring.choose r₂ ij.2) • y ^ (ij.1 + ij.2) :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun _ hij h ↦ by
      rw [Finset.mem_filter, not_and, not_lt] at h
      rw [pow_eq_zero_of_le hy (h hij), smul_zero]).symm
  have hanti : ∑ k ∈ Finset.range (M + 1), Ring.choose (r₁ + r₂) k • y ^ k =
      ∑ p ∈ (Finset.range (M + 1)).sigma Finset.antidiagonal,
        (Ring.choose r₁ p.2.1 * Ring.choose r₂ p.2.2) • y ^ (p.2.1 + p.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Ring.add_choose_eq k (Commute.all r₁ r₂), Finset.sum_smul]
    exact Finset.sum_congr rfl fun _ h ↦ by rw [Finset.mem_antidiagonal.mp h]
  rw [hfilt, hanti]
  refine (Finset.sum_bij (fun p _ ↦ p.2) (fun p hp ↦ ?_) (fun _ h₁ _ h₂ e ↦ ?_)
    (fun ij h ↦ ⟨⟨ij.1 + ij.2, ij⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Finset.mem_filter.mp h).2, Finset.mem_antidiagonal.mpr rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)).symm
  · obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hp
    have := Finset.mem_antidiagonal.mp h2; have := Finset.mem_range.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
  · exact Sigma.ext (by rw [← Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h₁).2,
      ← Finset.mem_antidiagonal.mp (Finset.mem_sigma.mp h₂).2, e]) (heq_of_eq e)

end NilpotentBinomial

section NilpotentBinomialRat

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- If `y ^ (M + 1) = 0`, `(nilpotentBinomial (1 / 2 : ℚ) M y) ^ 2 = 1 + y`. -/
theorem nilpotentBinomial_half_sq {M : ℕ} {y : A} (hy : y ^ (M + 1) = 0) :
    (nilpotentBinomial (1 / 2 : ℚ) M y) ^ 2 = 1 + y := by
  rw [sq, nilpotentBinomial_add hy, show (1 / 2 : ℚ) + 1 / 2 = ((1 : ℕ) : ℚ) by norm_num,
    nilpotentBinomial_natCast hy, pow_one]

/-- Half-integer nilpotent square identity when `y ^ (M + 1) = 0`. -/
theorem nilpotentBinomial_half_int_sq {n M : ℕ} {y : A} (hy : y ^ (M + 1) = 0) :
    (nilpotentBinomial (((2 * n + 1 : ℕ) : ℚ) / 2) M y) ^ 2 = (1 + y) ^ (2 * n + 1) := by
  rw [sq, nilpotentBinomial_add hy, show (((2 * n + 1 : ℕ) : ℚ) / 2) +
    (((2 * n + 1 : ℕ) : ℚ) / 2) = ((2 * n + 1 : ℕ) : ℚ) by ring, nilpotentBinomial_natCast hy]

end NilpotentBinomialRat

/-! ### Laurent-polynomial superpowers and polynomiality criterion -/

section LaurentAndPolySuperPower

private lemma smul_ne_zero_of_rat_ne_zero {A : Type*} [Ring A] [Algebra ℚ A] {q : ℚ} {x : A}
    (hq : q ≠ 0) (hx : x ≠ 0) : q • x ≠ 0 := fun h0 ↦ by
  have h := congrArg (q⁻¹ • ·) h0
  rw [smul_smul, inv_mul_cancel₀ hq, one_smul, smul_zero] at h; exact hx h

private lemma smeval_descPochhammer_eq_prod_range {R : Type*} [CommRing R] (k : ℕ) (r : R) :
    (descPochhammer ℤ k).smeval r = ∏ j ∈ Finset.range k, (r - (j : R)) := by
  induction k with | zero => simp | succ k ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]; simp

/-- The rational binomial coefficient `Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k` is nonzero. -/
theorem choose_half_odd_ne_zero (n k : ℕ) : Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k ≠ 0 := by
  intro h0
  have hprod : ∏ j ∈ Finset.range k, ((((2 * n + 1 : ℕ) : ℚ) / 2) - (j : ℚ)) = 0 := by
    rw [← smeval_descPochhammer_eq_prod_range,
      Ring.descPochhammer_eq_factorial_smul_choose (((2 * n + 1 : ℕ) : ℚ) / 2) k,
      nsmul_eq_mul, h0, mul_zero]
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hprod
  have hnat : 2 * n + 1 = 2 * j := by exact_mod_cast (by linarith : ((2 * n + 1 : ℕ) : ℚ) = 2 * j)
  omega

private lemma choose_half_odd_self (M : ℕ) :
    Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) M =
      (Nat.doubleFactorial (2 * M + 1) : ℚ) / ((2 : ℚ) ^ M * (M.factorial : ℚ)) := by
  have hmul : Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) M * (2 : ℚ) ^ M =
      (Nat.doubleFactorial (2 * M + 1) : ℚ) / (M.factorial : ℚ) := by
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), mul_comm, ← mul_assoc,
      show (M.factorial : ℚ) * Ring.choose (((2 * M + 1 : ℕ) : ℚ) / 2) M =
        ∏ j ∈ Finset.range M, ((((2 * M + 1 : ℕ) : ℚ) / 2) - (j : ℚ)) by
          rw [← smeval_descPochhammer_eq_prod_range,
            Ring.descPochhammer_eq_factorial_smul_choose (((2 * M + 1 : ℕ) : ℚ) / 2) M,
            nsmul_eq_mul],
      show (2 : ℚ) ^ M = ∏ _j ∈ Finset.range M, (2 : ℚ) by simp, ← Finset.prod_mul_distrib,
      show (∏ j ∈ Finset.range M, (((((2 * M + 1 : ℕ) : ℚ) / 2) - (j : ℚ)) * 2)) =
        ((∏ j ∈ Finset.range M, (2 * (M - j) + 1) : ℕ) : ℚ) by
          rw [Nat.cast_prod]; refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hjM : j ≤ M := le_of_lt (Finset.mem_range.mp hj)
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hjM]
          ring]
    congr 1
    rw [Nat.doubleFactorial_eq_prod_odd, ← Finset.prod_range_reflect (fun i ↦ 2 * (i + 1) + 1) M]
    exact Finset.prod_congr rfl fun j hj ↦ by
      have hjM : j < M := Finset.mem_range.mp hj; rw [show M - 1 - j + 1 = M - j by omega]
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero M two_ne_zero)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)))]
  rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))] at hmul
  linarith

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- Half-integer Laurent superpower expansion truncated at order `M`. -/
noncomputable def laurentSuperPower (n M : ℕ) (y : A) : A[T;T⁻¹] :=
  ∑ k ∈ Finset.range (M + 1),
    LaurentPolynomial.C (Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k) *
      LaurentPolynomial.T ((2 * n + 1 : ℤ) - 2 * k)

/-- Definitional unfolding of `laurentSuperPower`. -/
theorem laurentSuperPower_def (n M : ℕ) (y : A) :
    laurentSuperPower n M y = ∑ k ∈ Finset.range (M + 1),
      LaurentPolynomial.C (Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k) *
        LaurentPolynomial.T ((2 * n + 1 : ℤ) - 2 * k) := by rfl

omit [Algebra ℚ A] in
private lemma coeff_C_mul_T_apply (a : A) (m d : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff d = if m = d then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Coefficient formula for `laurentSuperPower n M y` at integer degree `d`. -/
theorem coeff_laurentSuperPower (n M : ℕ) (y : A) (d : ℤ) :
    (laurentSuperPower n M y).coeff d = ∑ k ∈ Finset.range (M + 1),
      if (2 * (n : ℤ) + 1 - 2 * (k : ℤ) = d) then
        Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k else 0 := by
  rw [laurentSuperPower_def, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  exact Finset.sum_congr rfl fun k _ ↦ coeff_C_mul_T_apply _ _ _

/-- Coefficient of `laurentSuperPower n M y` at `T ^ (2*n + 1 - 2*k)` for `k ≤ M`. -/
theorem coeff_laurentSuperPower_term {n M k : ℕ} (hk : k ≤ M) (y : A) :
    (laurentSuperPower n M y).coeff ((2 * n + 1 : ℤ) - 2 * k) =
      Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k := by
  rw [coeff_laurentSuperPower, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [show (2 * (n : ℤ) + 1 - 2 * (j : ℤ)) ≠ (2 * (n : ℤ) + 1 - 2 * (k : ℤ)) by omega]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- When `M ≤ n`, every negative-degree coefficient of `laurentSuperPower n M y` vanishes. -/
theorem coeff_laurentSuperPower_neg_eq_zero {n M : ℕ} (hMn : M ≤ n) (y : A) {d : ℤ}
    (hd : d < 0) : (laurentSuperPower n M y).coeff d = 0 := by
  rw [coeff_laurentSuperPower]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [show (2 * (n : ℤ) + 1 - 2 * (k : ℤ)) ≠ d by omega]

private lemma smul_C_laurent (q : ℚ) (a : A) :
    q • LaurentPolynomial.C a = LaurentPolynomial.C (q • a) := by
  ext d; simp [LaurentPolynomial.C_apply]

/-- If `y ^ (M + 1) = 0`, `(laurentSuperPower n M y) ^ 2 = (T 2 + C y) ^ (2 * n + 1)`. -/
theorem laurentSuperPower_sq {n M : ℕ} {y : A} (hy : y ^ (M + 1) = 0) :
    (laurentSuperPower n M y) ^ 2 =
      (LaurentPolynomial.T 2 + LaurentPolynomial.C y) ^ (2 * n + 1) := by
  let z : A[T;T⁻¹] := LaurentPolynomial.C y * LaurentPolynomial.T (-2)
  have hz_comm : Commute (LaurentPolynomial.C y) (LaurentPolynomial.T (-2)) :=
    (LaurentPolynomial.commute_T (-2) (LaurentPolynomial.C y)).symm
  have hfact : laurentSuperPower n M y = LaurentPolynomial.T (2 * n + 1) *
      nilpotentBinomial (((2 * n + 1 : ℕ) : ℚ) / 2) M z := by
    rw [laurentSuperPower_def, nilpotentBinomial_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hz_comm.mul_pow, ← map_pow, LaurentPolynomial.T_pow, ← smul_mul_assoc, smul_C_laurent,
      mul_comm (k : ℤ) (-2), neg_mul, (LaurentPolynomial.commute_T (2 * (n : ℤ) + 1) _).left_comm,
      ← LaurentPolynomial.T_add,
      show 2 * (n : ℤ) + 1 + -(2 * (k : ℤ)) = 2 * (n : ℤ) + 1 - 2 * (k : ℤ) by ring]
  have hTz : LaurentPolynomial.T (2 : ℤ) * z = LaurentPolynomial.C y := by
    rw [show z = LaurentPolynomial.C y * LaurentPolynomial.T (-2) from rfl,
      (LaurentPolynomial.commute_T 2 _).left_comm, ← LaurentPolynomial.T_add, add_neg_cancel,
      LaurentPolynomial.T_zero, mul_one]
  rw [hfact, (LaurentPolynomial.commute_T (2 * n + 1) _).mul_pow,
    nilpotentBinomial_half_int_sq (by rw [hz_comm.mul_pow, ← map_pow, hy, map_zero, zero_mul]),
    LaurentPolynomial.T_pow, show ((2 : ℕ) : ℤ) * (2 * (n : ℤ) + 1) = ↑(2 * n + 1) * 2 by
      push_cast; ring, ← LaurentPolynomial.T_pow, ← (LaurentPolynomial.commute_T 2 _).mul_pow,
    mul_add, mul_one, hTz]

/-- Provided `y ^ M ≠ 0`, the lowest Laurent coefficient at `T ^ (2*n + 1 - 2*M)` is nonzero. -/
theorem coeff_laurentSuperPower_lowest_ne_zero {n M : ℕ} {y : A} (hyM : y ^ M ≠ 0) :
    (laurentSuperPower n M y).coeff ((2 * n + 1 : ℤ) - 2 * M) ≠ 0 := by
  rw [coeff_laurentSuperPower_term (le_refl M) y]
  exact smul_ne_zero_of_rat_ne_zero (choose_half_odd_ne_zero n M) hyM

/-- When `M ≤ n`, `laurentSuperPower n M y` lies in the image of `Polynomial.toLaurent`. -/
theorem laurentSuperPower_mem_range_toLaurent_of_le {n M : ℕ} (hMn : M ≤ n) (y : A) :
    laurentSuperPower n M y ∈ Set.range Polynomial.toLaurent := by
  refine ⟨∑ k ∈ Finset.range (M + 1), Polynomial.monomial (2 * (n - k) + 1)
      (Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k), ?_⟩
  rw [map_sum, laurentSuperPower_def]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk); have hkn : k ≤ n := hkM.trans hMn
  rw [Polynomial.toLaurent_C_mul_T]; congr 2; omega

/-- **Polynomiality criterion**: if `y ^ M ≠ 0`, `laurentSuperPower n M y` is a polynomial iff
`M ≤ n`. -/
theorem laurentSuperPower_mem_range_toLaurent_iff {n M : ℕ} {y : A} (hyM : y ^ M ≠ 0) :
    laurentSuperPower n M y ∈ Set.range Polynomial.toLaurent ↔ M ≤ n := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun hMn ↦ laurentSuperPower_mem_range_toLaurent_of_le hMn y⟩
  by_contra hlt; have hnM : n < M := Nat.lt_of_not_ge hlt
  have hcoeff0 : (laurentSuperPower n M y).coeff ((2 * n + 1 : ℤ) - 2 * M) = 0 := by
    rw [← hp, LaurentPolynomial.coeff_toLaurent]
    change (p.coeff.mapDomain Nat.castEmbedding) ((2 * n + 1 : ℤ) - 2 * M) = 0
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨m, hm⟩; simp only [Nat.castEmbedding_apply] at hm; omega
  exact coeff_laurentSuperPower_lowest_ne_zero hyM hcoeff0

/-- Polynomial superpower `polySuperPower n M y : A[X]`. -/
noncomputable def polySuperPower (n M : ℕ) (y : A) : A[X] :=
  ∑ k ∈ Finset.range (M + 1), Polynomial.monomial (2 * (n - k) + 1)
    (Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k)

/-- Definitional unfolding of `polySuperPower`. -/
theorem polySuperPower_def (n M : ℕ) (y : A) :
    polySuperPower n M y = ∑ k ∈ Finset.range (M + 1), Polynomial.monomial (2 * (n - k) + 1)
      (Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k) := by rfl

/-- When `M ≤ n`, converting `polySuperPower n M y` to a Laurent polynomial yields
`laurentSuperPower n M y`. -/
@[simp, grind =] theorem toLaurent_polySuperPower {n M : ℕ} (hMn : M ≤ n) (y : A) :
    Polynomial.toLaurent (polySuperPower n M y) = laurentSuperPower n M y := by
  rw [polySuperPower_def, map_sum, laurentSuperPower_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn : k ≤ n := hkM.trans hMn
  rw [Polynomial.toLaurent_C_mul_T]; congr 2; omega

/-- If `M ≤ n` and `y ^ (M + 1) = 0`, `(polySuperPower n M y) ^ 2 = (X ^ 2 + C y) ^ (2 * n + 1)`.
-/
theorem polySuperPower_sq {n M : ℕ} (hMn : M ≤ n) {y : A} (hy : y ^ (M + 1) = 0) :
    (polySuperPower n M y) ^ 2 = (Polynomial.X ^ 2 + Polynomial.C y) ^ (2 * n + 1) := by
  apply Polynomial.toLaurent_injective
  rw [map_pow, toLaurent_polySuperPower hMn, laurentSuperPower_sq hy, map_pow, map_add, map_pow,
    Polynomial.toLaurent_X, Polynomial.toLaurent_C, LaurentPolynomial.T_pow, mul_one]; rfl

/-- Coefficient of `X ^ (2 * (n - k) + 1)` in `polySuperPower n M y` for `k ≤ M ≤ n`. -/
theorem coeff_polySuperPower_term {n M k : ℕ} (hMn : M ≤ n) (hk : k ≤ M) (y : A) :
    (polySuperPower n M y).coeff (2 * (n - k) + 1) =
      Ring.choose (((2 * n + 1 : ℕ) : ℚ) / 2) k • y ^ k := by
  rw [polySuperPower_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
  · simp
  · intro j hj _; have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjn : j ≤ n := hjM.trans hMn; have hkn : k ≤ n := hk.trans hMn
    rw [Polynomial.coeff_monomial_apply, ite_eq_right_iff]; intro heq; omega
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))

/-- When `M ≤ n`, the top coefficient of `polySuperPower n M y` at `X ^ (2 * n + 1)` is `1`. -/
theorem coeff_polySuperPower_leading {n M : ℕ} (hMn : M ≤ n) (y : A) :
    (polySuperPower n M y).coeff (2 * n + 1) = 1 := by
  simpa [Nat.sub_zero, Ring.choose_zero_right] using
    coeff_polySuperPower_term hMn (Nat.zero_le M) y

/-- When `1 ≤ M ≤ n`, the subleading coefficient at `X ^ (2 * n - 1)` is
`((2 * n + 1 : ℕ) / 2 : ℚ) • y`. -/
theorem coeff_polySuperPower_next {n M : ℕ} (hMn : M ≤ n) (hM : 1 ≤ M) (y : A) :
    (polySuperPower n M y).coeff (2 * n - 1) = ((((2 * n + 1 : ℕ) : ℚ) / 2)) • y := by
  have h := coeff_polySuperPower_term hMn hM y
  rw [show 2 * (n - 1) + 1 = 2 * n - 1 by omega, Ring.choose_one_right] at h
  simpa only [pow_one] using h

/-- Degree-`1` coefficient `(polySuperPower M M y).coeff 1` equals
`((2 * M + 1)‼ : ℚ) / (2 ^ M * M ! : ℚ) • y ^ M`. -/
theorem coeff_polySuperPower_one (M : ℕ) (y : A) :
    (polySuperPower M M y).coeff 1 =
      ((Nat.doubleFactorial (2 * M + 1) : ℚ) / ((2 : ℚ) ^ M * (Nat.factorial M : ℚ))) • y ^ M := by
  have h := coeff_polySuperPower_term (le_refl M) (le_refl M) y
  simp only [Nat.sub_self, mul_zero, zero_add] at h; rw [h, choose_half_odd_self]

end LaurentAndPolySuperPower

/-! ### Grassmann pair sum in `SemiFreeAlgebra` -/

private lemma odd_pair_sq_eq_zero {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [IsSuperCommutative 𝒜] {a b : A}
    (ha : a ∈ 𝒜 1) (hb : b ∈ 𝒜 1) (ha2 : a ^ 2 = 0) (hb2 : b ^ 2 = 0) :
    (a * b) * (a * b) = 0 := by
  calc (a * b) * (a * b) = a * (b * a) * b := by simp only [mul_assoc]
    _ = -((a ^ 2) * (b ^ 2)) := by
        rw [odd_mul_odd_comm hb ha]; simp only [sq, mul_neg, neg_mul, mul_assoc]
    _ = 0 := by rw [ha2, hb2, zero_mul, neg_zero]

section GrassmannPairSum

private lemma sum_pow_eq_factorial_nsmul_sum_powersetCard {B ι : Type*} [CommRing B]
    {f : ι → B} (hf : ∀ i, f i ^ 2 = 0) (S : Finset ι) (k : ℕ) :
    (∑ i ∈ S, f i) ^ k = k.factorial • ∑ s ∈ S.powersetCard k, ∏ i ∈ s, f i := by
  classical
  induction S using Finset.induction generalizing k with
  | empty => cases k with | zero => simp | succ k =>
    simp [Finset.powersetCard_eq_empty.mpr (by simp : k + 1 > (∅ : Finset ι).card)]
  | insert a S ha ih => cases k with | zero => simp | succ k =>
    rw [Finset.sum_insert ha, add_pow]
    have htrunc : ∑ m ∈ Finset.range (k + 2),
        f a ^ m * (∑ i ∈ S, f i) ^ (k + 1 - m) * ↑((k + 1).choose m) =
        (∑ i ∈ S, f i) ^ (k + 1) + (k + 1) • (f a * (∑ i ∈ S, f i) ^ k) := by
      rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero fun m _ ↦ by
          rw [show m + 1 + 1 = 2 + m by omega, pow_add, hf a, zero_mul, zero_mul, zero_mul]]
      simp [nsmul_eq_mul]; ring
    have hdisj : Disjoint (S.powersetCard (k + 1)) ((S.powersetCard k).image (insert a)) :=
      Finset.disjoint_left.mpr fun _ hs1 hs2 ↦ by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
        exact ha ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self a t))
    rw [htrunc, ih (k + 1), ih k, Finset.powersetCard_succ_insert ha, Finset.sum_union hdisj,
      Finset.sum_image fun t₁ ht₁ t₂ ht₂ heq ↦ by
        rw [← Finset.erase_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp ht₁).1 h)), heq,
          Finset.erase_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp ht₂).1 h))], smul_add]
    congr 1; rw [mul_smul_comm, smul_smul, ← Nat.factorial_succ]
    refine congrArg (Nat.factorial (k + 1) • ·) ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s hs ↦
      (Finset.prod_insert (fun h ↦ ha ((Finset.mem_powersetCard.mp hs).1 h))).symm

private lemma coe_gradeZero_pow {A σ : Type*} [Ring A] [SetLike σ A]
    {𝒜 : ZMod 2 → σ} [SetLike.GradedMonoid 𝒜] (x : ↥(𝒜 0)) (k : ℕ) :
    ((x ^ k : ↥(𝒜 0)) : A) = (x : A) ^ k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [pow_succ, SetLike.GradeZero.coe_mul, ih, pow_succ]

private noncomputable def contractCoord {R ι : Type*} [CommRing R] (j : ι) :
    ExteriorAlgebra R (ι →₀ R) →ₗ[R] ExteriorAlgebra R (ι →₀ R) :=
  CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm R (ι →₀ R)))
    (Finsupp.lapply (R := R) (M := R) j)

private lemma contractCoord_ι_self {R ι : Type*} [CommRing R] (j : ι) :
    contractCoord (R := R) j (ExteriorAlgebra.ι R (Finsupp.single j (1 : R))) = 1 := by
  rw [contractCoord, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R _)]; simp

private lemma contractCoord_ι_ne {R ι : Type*} [CommRing R] {j k : ι} (hjk : j ≠ k) :
    contractCoord (R := R) j (ExteriorAlgebra.ι R (Finsupp.single k (1 : R))) = 0 := by
  rw [contractCoord, CliffordAlgebra.contractLeft_ι (0 : QuadraticForm R _)]; simp [hjk.symm]

private lemma contractCoord_ι_mul_self {R ι : Type*} [CommRing R] (j : ι)
    (x : ExteriorAlgebra R (ι →₀ R)) :
    contractCoord (R := R) j (ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) * x) =
      x - ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) * contractCoord (R := R) j x := by
  simp [contractCoord, CliffordAlgebra.contractLeft_ι_mul]

private lemma contractCoord_ι_mul_ne {R ι : Type*} [CommRing R] {j k : ι} (hjk : j ≠ k)
    (x : ExteriorAlgebra R (ι →₀ R)) :
    contractCoord (R := R) j (ExteriorAlgebra.ι R (Finsupp.single k (1 : R)) * x) =
      -(ExteriorAlgebra.ι R (Finsupp.single k (1 : R)) * contractCoord (R := R) j x) := by
  simp [contractCoord, CliffordAlgebra.contractLeft_ι_mul, hjk.symm]

private noncomputable def semiFreeToExterior (R ι₀ ι₁ : Type*) [CommRing R] :
    SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] ExteriorAlgebra R (ι₁ →₀ R) :=
  Algebra.TensorProduct.lift
    ((Algebra.ofId R (ExteriorAlgebra R (ι₁ →₀ R))).comp (MvPolynomial.aeval (0 : ι₀ → R)))
    (AlgHom.id R (ExteriorAlgebra R (ι₁ →₀ R))) fun _ w ↦ by
      simp only [AlgHom.comp_apply, Algebra.ofId_apply, AlgHom.id_apply]; exact Algebra.commutes _ w

private lemma semiFreeToExterior_oddGen {R ι₀ ι₁ : Type*} [CommRing R] (j : ι₁) :
    semiFreeToExterior R ι₀ ι₁ (oddGen j) = ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) := by
  rw [semiFreeToExterior, oddGen_def, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, map_one,
    map_one, one_mul, AlgHom.id_apply]

variable {R ι₀ : Type*} [CommRing R]

/-- Single odd Grassmann pair `θᵢ θ̄ᵢ` in the even subalgebra of `SemiFreeAlgebra`. -/
noncomputable def grassmannPair {M : ℕ} (i : Fin M) :
    ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0) :=
  ⟨oddGen (Sum.inl i) * oddGen (Sum.inr i),
    odd_mul_odd_mem_zero (oddGen_mem_one (Sum.inl i)) (oddGen_mem_one (Sum.inr i))⟩

/-- Definitional unfolding of `grassmannPair`. -/
theorem grassmannPair_def {M : ℕ} (i : Fin M) :
    grassmannPair (R := R) (ι₀ := ι₀) i = ⟨oddGen (Sum.inl i) * oddGen (Sum.inr i),
      odd_mul_odd_mem_zero (oddGen_mem_one (Sum.inl i)) (oddGen_mem_one (Sum.inr i))⟩ := by rfl

/-- Coercing `grassmannPair i` gives `oddGen (Sum.inl i) * oddGen (Sum.inr i)`. -/
@[simp, grind =] theorem coe_grassmannPair {M : ℕ} (i : Fin M) :
    (grassmannPair (R := R) (ι₀ := ι₀) i : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)) =
      oddGen (Sum.inl i) * oddGen (Sum.inr i) := by rfl

/-- Every Grassmann pair `grassmannPair i` squares to zero. -/
@[simp, grind =] theorem grassmannPair_sq {M : ℕ} (i : Fin M) :
    grassmannPair (R := R) (ι₀ := ι₀) i ^ 2 = 0 := by
  apply Subtype.ext; rw [sq, ZeroMemClass.coe_zero]
  exact odd_pair_sq_eq_zero (oddGen_mem_one (Sum.inl i)) (oddGen_mem_one (Sum.inr i))
    (oddGen_sq _) (oddGen_sq _)

/-- Grassmann pair sum `∑ i : Fin M, oddGen (Sum.inl i) * oddGen (Sum.inr i)`. -/
noncomputable def grassmannPairSum (M : ℕ) : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M) :=
  ∑ i : Fin M, oddGen (Sum.inl i) * oddGen (Sum.inr i)

/-- Definitional unfolding of `grassmannPairSum`. -/
theorem grassmannPairSum_def (M : ℕ) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M =
      ∑ i : Fin M, oddGen (Sum.inl i) * oddGen (Sum.inr i) := by rfl

/-- `grassmannPairSum M` lies in the even piece `semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0`. -/
theorem grassmannPairSum_mem_zero (M : ℕ) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M ∈ semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0 :=
  Submodule.sum_mem _ fun i _ ↦ (grassmannPair i).2

/-- Power expansion of `grassmannPairSum M` in `SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)`. -/
theorem grassmannPairSum_pow (M k : ℕ) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M ^ k =
      (k.factorial) • ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ((∏ i ∈ s, grassmannPair (R := R) (ι₀ := ι₀) i :
          ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0)) :
            SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)) := by
  let gEven : ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0) :=
    ⟨grassmannPairSum M, grassmannPairSum_mem_zero M⟩
  have hpow : gEven ^ k = (k.factorial) • ∑ s ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
      ∏ i ∈ s, grassmannPair (R := R) (ι₀ := ι₀) i := by
    rw [show gEven = ∑ i : Fin M, grassmannPair i from
      Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; rfl)]
    exact sum_pow_eq_factorial_nsmul_sum_powersetCard
      (B := ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0)) (f := grassmannPair)
      (fun i ↦ grassmannPair_sq i) Finset.univ k
  have h := congrArg (fun x : ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0) ↦
    (x : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M))) hpow
  rw [coe_gradeZero_pow, AddSubmonoidClass.coe_nsmul, AddSubmonoidClass.coe_finsetSum] at h; exact h

/-- Nilpotency threshold: `grassmannPairSum M ^ (M + 1) = 0`. -/
theorem grassmannPairSum_pow_succ_eq_zero (M : ℕ) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M ^ (M + 1) = 0 := by
  rw [grassmannPairSum_pow, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, smul_zero]

private lemma coe_prod_finset_eq_list_prod {M : ℕ} (s : Finset (Fin M)) (L : List (Fin M))
    (hL : L.Nodup) (hset : L.toFinset = s) :
    ((∏ i ∈ s, grassmannPair (R := R) (ι₀ := ι₀) i :
        ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0)) : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)) =
      (L.map fun i ↦ oddGen (Sum.inl i) * oddGen (Sum.inr i)).prod := by
  induction L generalizing s with
  | nil => have hs : s = ∅ := by simpa using hset.symm
           subst hs; simp
  | cons a t ih =>
    rw [List.nodup_cons] at hL; have hs : s = insert a t.toFinset := by simpa using hset.symm
    subst hs; rw [Finset.prod_insert (by simpa using hL.1)]
    change ((grassmannPair (R := R) (ι₀ := ι₀) a : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)) *
      (∏ i ∈ t.toFinset, grassmannPair (R := R) (ι₀ := ι₀) i :
        ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0))) = _
    rw [coe_grassmannPair, ih t.toFinset hL.2 rfl, List.map_cons, List.prod_cons]

/-- Coercion of `∏ i : Fin M, grassmannPair i` as ordered list product over `List.finRange M`. -/
theorem coe_prod_grassmannPair_univ (M : ℕ) :
    ((∏ i : Fin M, grassmannPair (R := R) (ι₀ := ι₀) i :
        ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0)) : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M)) =
      ((List.finRange M).map fun i ↦ oddGen (Sum.inl i) * oddGen (Sum.inr i)).prod :=
  coe_prod_finset_eq_list_prod Finset.univ (List.finRange M) (List.nodup_finRange M)
    (by ext i; simp)

/-- Top-power formula in `SemiFreeAlgebra`. -/
theorem grassmannPairSum_pow_top (M : ℕ) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M ^ M = (M.factorial) •
      ((List.finRange M).map fun i ↦ oddGen (Sum.inl i) * oddGen (Sum.inr i)).prod := by
  have hself : (Finset.univ : Finset (Fin M)).powersetCard M = {Finset.univ} := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.powersetCard_self (Finset.univ : Finset (Fin M))
  rw [grassmannPairSum_pow, hself, Finset.sum_singleton, coe_prod_grassmannPair_univ]

private noncomputable def extPair {M : ℕ} (i : Fin M) :
    ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) :=
  ExteriorAlgebra.ι R (Finsupp.single (Sum.inl i) (1 : R)) *
    ExteriorAlgebra.ι R (Finsupp.single (Sum.inr i) (1 : R))

private noncomputable def projExt {M : ℕ} (s : Finset (Fin M)) :
    SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M) →ₐ[R] ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) :=
  (ExteriorAlgebra.map (Finsupp.lsum R fun j ↦
    if Sum.elim id id j ∈ s then Finsupp.lsingle j else 0)).comp
      (semiFreeToExterior R ι₀ (Fin M ⊕ Fin M))

private lemma projExt_oddGen {M : ℕ} (s : Finset (Fin M)) (j : Fin M ⊕ Fin M) :
    projExt (R := R) (ι₀ := ι₀) s (oddGen j) =
      if Sum.elim id id j ∈ s then ExteriorAlgebra.ι R (Finsupp.single j (1 : R)) else 0 := by
  rw [projExt, AlgHom.comp_apply, semiFreeToExterior_oddGen, ExteriorAlgebra.map_apply_ι,
    Finsupp.lsum_single]; split_ifs <;> simp

private lemma contractCoord_list_prod_of_notMem {M : ℕ} (L : List (Fin M)) {j : Fin M ⊕ Fin M}
    (hj : ∀ a ∈ L, j ≠ Sum.inl a ∧ j ≠ Sum.inr a) :
    contractCoord (R := R) j (L.map (extPair (R := R))).prod = 0 := by
  induction L with
  | nil => exact (isSuperderivation_contractLeft (R := R)
      (Finsupp.lapply (R := R) (M := R) j)).map_one
  | cons a t ih =>
    have hja := hj a (List.mem_cons_self ..)
    rw [List.map_cons, List.prod_cons, extPair, mul_assoc, contractCoord_ι_mul_ne hja.1,
      contractCoord_ι_mul_ne hja.2, ih (fun b hb ↦ hj b (List.mem_cons_of_mem _ hb)), mul_zero,
      neg_zero, mul_zero, neg_zero]

private noncomputable def contractPairList {M : ℕ} : List (Fin M) →
    ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R) →ₗ[R] ExteriorAlgebra R ((Fin M ⊕ Fin M) →₀ R)
  | [] => LinearMap.id
  | a :: t => (contractPairList t).comp
      ((contractCoord (R := R) (Sum.inr a)).comp (contractCoord (R := R) (Sum.inl a)))

private lemma contractPairList_list_prod {M : ℕ} (L : List (Fin M)) (hL : L.Nodup) :
    contractPairList (R := R) L (L.map (extPair (R := R))).prod = 1 := by
  induction L with
  | nil => simp [contractPairList]
  | cons a t ih =>
    rw [List.nodup_cons] at hL
    have hat : ∀ b ∈ t, (Sum.inl a : Fin M ⊕ Fin M) ≠ Sum.inl b ∧
        (Sum.inl a : Fin M ⊕ Fin M) ≠ Sum.inr b :=
      fun b hb ↦ ⟨fun h ↦ hL.1 ((Sum.inl.inj h) ▸ hb), by simp⟩
    have hat' : ∀ b ∈ t, (Sum.inr a : Fin M ⊕ Fin M) ≠ Sum.inl b ∧
        (Sum.inr a : Fin M ⊕ Fin M) ≠ Sum.inr b :=
      fun b hb ↦ ⟨by simp, fun h ↦ hL.1 ((Sum.inr.inj h) ▸ hb)⟩
    rw [contractPairList, LinearMap.comp_apply, LinearMap.comp_apply, List.map_cons,
      List.prod_cons, extPair, mul_assoc, contractCoord_ι_mul_self,
      contractCoord_ι_mul_ne (by simp), contractCoord_list_prod_of_notMem t hat, mul_zero,
      neg_zero, mul_zero, sub_zero, contractCoord_ι_mul_self,
      contractCoord_list_prod_of_notMem t hat', mul_zero, sub_zero, ih hL.2]

/-- Nonvanishing of `grassmannPairSum M ^ k` for every `k ≤ M` whenever `(k ! : R) ≠ 0`. -/
theorem grassmannPairSum_pow_ne_zero {M k : ℕ} (hk : k ≤ M) (hfact : (k.factorial : R) ≠ 0) :
    grassmannPairSum (R := R) (ι₀ := ι₀) M ^ k ≠ 0 := by
  classical
  intro hzero
  obtain ⟨s, hs⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin M)))
    (by simpa using hk)
  let F : SemiFreeAlgebra R ι₀ (Fin M ⊕ Fin M) →ₗ[R] R :=
    (exteriorAugmentation R ((Fin M ⊕ Fin M) →₀ R)).toLinearMap.comp
      ((contractPairList (R := R) s.toList).comp (projExt (R := R) (ι₀ := ι₀) s).toLinearMap)
  have hF0 : F (grassmannPairSum (R := R) (ι₀ := ι₀) M ^ k) = 0 := by rw [hzero, map_zero]
  have hF1 : F (grassmannPairSum (R := R) (ι₀ := ι₀) M ^ k) = (k.factorial : R) := by
    rw [grassmannPairSum_pow, map_nsmul]
    simp only [F, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_sum]
    have hsum : (∑ t ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        contractPairList (R := R) s.toList (projExt (R := R) (ι₀ := ι₀) s
          ((∏ i ∈ t, grassmannPair (R := R) (ι₀ := ι₀) i :
            ↥(semiFreeGrading R ι₀ (Fin M ⊕ Fin M) 0)) : _))) = 1 := by
      rw [Finset.sum_eq_single s]
      · rw [coe_prod_finset_eq_list_prod s s.toList (Finset.nodup_toList s) (by simp),
          map_list_prod, List.map_map, show (s.toList.map (projExt (R := R) (ι₀ := ι₀) s ∘
            fun i ↦ oddGen (Sum.inl i) * oddGen (Sum.inr i))) = s.toList.map (extPair (R := R))
            from List.map_congr_left fun i hi ↦ by simp [Function.comp_apply, map_mul,
              projExt_oddGen, Finset.mem_toList.mp hi, extPair],
          contractPairList_list_prod _ (Finset.nodup_toList s)]
      · intro t ht hts
        obtain ⟨a, hat, has⟩ : ∃ a ∈ t, a ∉ s := by
          by_contra hall; push Not at hall
          have htcard : t.card = k := (Finset.mem_powersetCard.mp ht).2
          exact hts (Finset.eq_of_subset_of_card_le hall (by omega))
        rw [coe_prod_finset_eq_list_prod t t.toList (Finset.nodup_toList t) (by simp),
          map_list_prod, List.prod_eq_zero (List.mem_map.mpr
            ⟨oddGen (Sum.inl a) * oddGen (Sum.inr a), List.mem_map.mpr
              ⟨a, Finset.mem_toList.mpr hat, rfl⟩, by simp [map_mul, projExt_oddGen, has]⟩),
          map_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_powersetCard.mpr hs))
    rw [← map_sum, hsum, map_one, nsmul_eq_mul, mul_one]
  exact hfact (hF1.symm.trans hF0)

/-- Over any characteristic-zero commutative ring `R`, `grassmannPairSum M ^ k ≠ 0`
for all `k ≤ M`. -/
theorem grassmannPairSum_pow_ne_zero_of_charZero [CharZero R] {M k : ℕ}
    (hk : k ≤ M) : grassmannPairSum (R := R) (ι₀ := ι₀) M ^ k ≠ 0 :=
  grassmannPairSum_pow_ne_zero hk (Nat.cast_ne_zero (R := R).mpr (Nat.factorial_ne_zero k))

/-- In `SemiFreeAlgebra ℚ ι₀ (Fin M ⊕ Fin M)`, `(polySuperPower M M (grassmannPairSum M)).coeff 1`
equals `((2 * M + 1)‼ / 2 ^ M) • ∏ i : Fin M, θᵢ θ̄ᵢ`. -/
theorem polySuperPower_grassmannPairSum_coeff_one (M : ℕ) :
    (polySuperPower M M (grassmannPairSum (R := ℚ) (ι₀ := ι₀) M)).coeff 1 =
      ((Nat.doubleFactorial (2 * M + 1) : ℚ) / (2 : ℚ) ^ M) •
        ((List.finRange M).map fun i : Fin M ↦ oddGen (Sum.inl i) * oddGen (Sum.inr i)).prod := by
  rw [coeff_polySuperPower_one, grassmannPairSum_pow_top, ← Nat.cast_smul_eq_nsmul ℚ M.factorial,
    smul_smul, div_mul_eq_div_mul_one_div, mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), mul_one]

end GrassmannPairSum

/-! ### Differential Grassmann identity and non-degenerate witnesses -/

section DifferentialGrassmann

private lemma odd_mul_mid_comm {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {𝒜 : ZMod 2 → Submodule R A} [IsSuperCommutative 𝒜] {a b c d : A}
    (hb : b ∈ 𝒜 1) (hc : c ∈ 𝒜 1) : (a * b) * (c * d) = -((a * c) * (b * d)) := by
  rw [mul_assoc, ← mul_assoc b c d, odd_mul_odd_comm hb hc, neg_mul, mul_neg]
  simp only [mul_assoc]

/-- **Differential Grassmann identity (characteristic-free)**: over `(A, 𝒜)` with an even
superderivation `d`, for odd `θ, θbar ∈ 𝒜 1` with `θ`, `θbar`, `d θ`, `d θbar` square-zero,
`(d (θ * θbar)) ^ 2 = -(2 • ((θ * θbar) * (d θ * d θbar)))`. -/
theorem differential_grassmann_identity_of_sq_zero {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [IsSuperCommutative 𝒜]
    {d : A →ₗ[R] A} (hd : IsSuperderivation 𝒜 0 d) {θ θbar : A}
    (hθ : θ ∈ 𝒜 1) (hθbar : θbar ∈ 𝒜 1) (hθ_sq : θ ^ 2 = 0) (hθbar_sq : θbar ^ 2 = 0)
    (hdθ_sq : (d θ) ^ 2 = 0) (hdθbar_sq : (d θbar) ^ 2 = 0) :
    (d (θ * θbar)) ^ 2 = -(2 • ((θ * θbar) * (d θ * d θbar))) := by
  have hdθ : d θ ∈ 𝒜 1 := by simpa using hd.map_mem hθ
  have hdθbar : d θbar ∈ 𝒜 1 := by simpa using hd.map_mem hθbar
  have h1 : (d θ * θbar) * (d θ * θbar) = 0 := odd_pair_sq_eq_zero hdθ hθbar hdθ_sq hθbar_sq
  have h2 : (θ * d θbar) * (θ * d θbar) = 0 := odd_pair_sq_eq_zero hθ hdθbar hθ_sq hdθbar_sq
  have h3 : (d θ * θbar) * (θ * d θbar) = -((θ * θbar) * (d θ * d θbar)) := by
    rw [odd_mul_mid_comm hθbar hθ, odd_mul_odd_comm hdθ hθ, neg_mul, neg_neg,
      odd_mul_mid_comm hdθ hθbar]
  have h4 : (θ * d θbar) * (d θ * θbar) = -((θ * θbar) * (d θ * d θbar)) := by
    rw [odd_mul_mid_comm hdθbar hdθ, odd_mul_odd_comm hdθbar hθbar, mul_neg, neg_neg,
      odd_mul_mid_comm hdθ hθbar]
  rw [hd.leibniz hθ θbar, koszulSign_zero_left, one_smul, sq, add_mul, mul_add, mul_add,
    h1, h2, h3, h4, zero_add, add_zero, ← two_nsmul, ← smul_neg]

/-- **Differential Grassmann identity** when `2` is invertible in `R`. -/
theorem differential_grassmann_identity {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {𝒜 : ZMod 2 → Submodule R A} [IsSuperCommutative 𝒜]
    {d : A →ₗ[R] A} (hd : IsSuperderivation 𝒜 0 d) {θ θbar : A}
    (hθ : θ ∈ 𝒜 1) (hθbar : θbar ∈ 𝒜 1) :
    (d (θ * θbar)) ^ 2 = -(2 • ((θ * θbar) * (d θ * d θbar))) :=
  differential_grassmann_identity_of_sq_zero hd hθ hθbar (sq_eq_zero_of_mem_one hθ)
    (sq_eq_zero_of_mem_one hθbar) (sq_eq_zero_of_mem_one (by simpa using hd.map_mem hθ))
    (sq_eq_zero_of_mem_one (by simpa using hd.map_mem hθbar))

section ExtLiftDeriv

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private noncomputable def extLiftDerivAux (f : M →ₗ[R] M) :
    M →ₗ[R] ExteriorAlgebra R M × ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M where
  toFun m :=
    { toFun := fun p ↦ ExteriorAlgebra.ι R (f m) * p.1 + ExteriorAlgebra.ι R m * p.2
      map_add' := fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add]; abel
      map_smul' := fun _ _ ↦ by simp [smul_add] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp only [LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.add_apply, map_add, add_mul]; abel
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [smul_add]

private lemma extLiftDerivAux_sq (f : M →ₗ[R] M) (m : M) (x fx : ExteriorAlgebra R M) :
    extLiftDerivAux f m (ExteriorAlgebra.ι R m * x, extLiftDerivAux f m (x, fx)) =
      (0 : QuadraticForm R M) m • fx := by
  rw [show (0 : QuadraticForm R M) m = 0 from rfl, zero_smul]
  change ExteriorAlgebra.ι R (f m) * (ExteriorAlgebra.ι R m * x) +
      ExteriorAlgebra.ι R m * (ExteriorAlgebra.ι R (f m) * x + ExteriorAlgebra.ι R m * fx) = 0
  rw [mul_add, ← mul_assoc (ExteriorAlgebra.ι R m) (ExteriorAlgebra.ι R m),
    ExteriorAlgebra.ι_sq_zero, zero_mul, add_zero, ← mul_assoc, ← mul_assoc, ← add_mul, add_comm,
    ExteriorAlgebra.ι_add_mul_swap, zero_mul]

private noncomputable def extLiftDeriv (f : M →ₗ[R] M) :
    ExteriorAlgebra R M →ₗ[R] ExteriorAlgebra R M :=
  CliffordAlgebra.foldr' (0 : QuadraticForm R M) (extLiftDerivAux f) (extLiftDerivAux_sq f) 0

private lemma extLiftDeriv_algebraMap (f : M →ₗ[R] M) (r : R) :
    extLiftDeriv f (algebraMap R (ExteriorAlgebra R M) r) = 0 := by
  rw [extLiftDeriv, CliffordAlgebra.foldr'_algebraMap, smul_zero]

private lemma extLiftDeriv_ι_mul (f : M →ₗ[R] M) (m : M) (x : ExteriorAlgebra R M) :
    extLiftDeriv f (ExteriorAlgebra.ι R m * x) =
      ExteriorAlgebra.ι R (f m) * x + ExteriorAlgebra.ι R m * extLiftDeriv f x := by
  rw [extLiftDeriv, CliffordAlgebra.foldr'_ι_mul]; rfl

private lemma extLiftDeriv_ι (f : M →ₗ[R] M) (m : M) :
    extLiftDeriv f (ExteriorAlgebra.ι R m) = ExteriorAlgebra.ι R (f m) := by
  rw [← mul_one (ExteriorAlgebra.ι R m), extLiftDeriv_ι_mul,
    ← map_one (algebraMap R (ExteriorAlgebra R M)), extLiftDeriv_algebraMap, mul_zero, add_zero,
    map_one, mul_one]

private lemma extLiftDeriv_mul (f : M →ₗ[R] M) (a b : ExteriorAlgebra R M) :
    extLiftDeriv f (a * b) = extLiftDeriv f a * b + a * extLiftDeriv f b := by
  induction a using CliffordAlgebra.left_induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul,
      ← Algebra.algebraMap_eq_smul_one, extLiftDeriv_algebraMap, zero_mul, zero_add,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  | add _ _ ihu ihv => simp only [add_mul, map_add, ihu, ihv]; abel
  | ι_mul _ _ ih => rw [mul_assoc, extLiftDeriv_ι_mul, ih, extLiftDeriv_ι_mul, mul_add, add_mul,
      mul_assoc, mul_assoc, mul_assoc, add_assoc]

private lemma isSuperderivation_extLiftDeriv (f : M →ₗ[R] M) :
    IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm R M)) 0 (extLiftDeriv f) := by
  refine isSuperderivation_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_,
    fun _ _ _ _ ↦ by rw [koszulSign_zero_left, one_smul, extLiftDeriv_mul]⟩
  rw [add_zero]
  have hstep {a b : M} {y : ExteriorAlgebra R M} {k : ZMod 2}
      (hy : y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) k)
      (ihy : extLiftDeriv f y ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) k) :
      extLiftDeriv f (ExteriorAlgebra.ι R a * ExteriorAlgebra.ι R b * y) ∈
        CliffordAlgebra.evenOdd (0 : QuadraticForm R M) k := by
    have hm {u v : M} {z : ExteriorAlgebra R M}
        (hz : z ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm R M) k) :
        ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R v * z) ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm R M) k := by
      have h12 : ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v ∈
          CliffordAlgebra.evenOdd (0 : QuadraticForm R M) 0 :=
        odd_mul_odd_mem_zero (CliffordAlgebra.ι_mem_evenOdd_one _ u)
          (CliffordAlgebra.ι_mem_evenOdd_one _ v)
      simpa [mul_assoc, zero_add] using SetLike.mul_mem_graded h12 hz
    rw [mul_assoc, extLiftDeriv_ι_mul, extLiftDeriv_ι_mul, mul_add]
    exact add_mem (hm hy) (add_mem (hm hy) (hm ihy))
  rcases eq_zero_or_eq_one i with rfl | rfl
  · induction x, hx using CliffordAlgebra.even_induction with
    | algebraMap _ => rw [extLiftDeriv_algebraMap]; exact zero_mem _
    | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul _ _ _ hx' ih => exact hstep hx' ih
  · induction x, hx using CliffordAlgebra.odd_induction with
    | ι _ => rw [extLiftDeriv_ι]; exact CliffordAlgebra.ι_mem_evenOdd_one _ _
    | add _ _ _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
    | ι_mul_ι_mul _ _ _ hx' ih => exact hstep hx' ih

end ExtLiftDeriv

example :
    let y : SemiFreeAlgebra ℚ Unit (Fin 2 ⊕ Fin 2) := grassmannPairSum 2
    y ^ 2 ≠ 0 ∧ y ^ 3 = 0 ∧
      laurentSuperPower 1 2 y ∉ Set.range Polynomial.toLaurent ∧
      Polynomial.toLaurent (polySuperPower 2 2 y) = laurentSuperPower 2 2 y ∧
      (polySuperPower 2 2 y) ^ 2 = (Polynomial.X ^ 2 + Polynomial.C y) ^ 5 ∧
      (polySuperPower 2 2 y).coeff 1 ≠ 0 := by
  intro y
  have hy2 : y ^ 2 ≠ 0 := grassmannPairSum_pow_ne_zero (M := 2) (k := 2) le_rfl (by norm_num)
  have hy3 : y ^ 3 = 0 := grassmannPairSum_pow_succ_eq_zero 2
  exact ⟨hy2, hy3, by rw [laurentSuperPower_mem_range_toLaurent_iff hy2]; decide,
    toLaurent_polySuperPower le_rfl y, polySuperPower_sq le_rfl hy3,
    by rw [coeff_polySuperPower_one 2 y]; exact smul_ne_zero_of_rat_ne_zero (by norm_num) hy2⟩

example :
    ∃ (d : ExteriorAlgebra ℚ (Fin 4 →₀ ℚ) →ₗ[ℚ] ExteriorAlgebra ℚ (Fin 4 →₀ ℚ)),
      IsSuperderivation (CliffordAlgebra.evenOdd (0 : QuadraticForm ℚ (Fin 4 →₀ ℚ))) 0 d ∧
        let θ : ExteriorAlgebra ℚ (Fin 4 →₀ ℚ) := ExteriorAlgebra.ι ℚ (Finsupp.single 0 1)
        let θbar : ExteriorAlgebra ℚ (Fin 4 →₀ ℚ) := ExteriorAlgebra.ι ℚ (Finsupp.single 1 1)
        (d (θ * θbar)) ^ 2 = -(2 • ((θ * θbar) * (d θ * d θbar))) ∧
        (d (θ * θbar)) ^ 2 ≠ 0 ∧
        -(2 • ((θ * θbar) * (d θ * d θbar))) ≠ 0 := by
  let f : (Fin 4 →₀ ℚ) →ₗ[ℚ] (Fin 4 →₀ ℚ) :=
    (Finsupp.lsingle 2).comp (Finsupp.lapply 0) + (Finsupp.lsingle 3).comp (Finsupp.lapply 1)
  let d := extLiftDeriv f
  have hd := isSuperderivation_extLiftDeriv f
  let ι4 (j : Fin 4) := ExteriorAlgebra.ι ℚ (Finsupp.single j (1 : ℚ))
  have hd0 : d (ι4 0) = ι4 2 := by
    rw [show d = extLiftDeriv f from rfl, extLiftDeriv_ι]; simp [f, ι4]
  have hd1 : d (ι4 1) = ι4 3 := by
    rw [show d = extLiftDeriv f from rfl, extLiftDeriv_ι]; simp [f, ι4]
  let _ : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  have hid : (d (ι4 0 * ι4 1)) ^ 2 = -(2 • ((ι4 0 * ι4 1) * (d (ι4 0) * d (ι4 1)))) :=
    differential_grassmann_identity hd
      (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℚ (Fin 4 →₀ ℚ)) (Finsupp.single 0 1))
      (CliffordAlgebra.ι_mem_evenOdd_one (0 : QuadraticForm ℚ (Fin 4 →₀ ℚ)) (Finsupp.single 1 1))
  let c (j : Fin 4) := contractCoord (R := ℚ) j
  let eval4 : ExteriorAlgebra ℚ (Fin 4 →₀ ℚ) →ₗ[ℚ] ℚ :=
    (exteriorAugmentation ℚ (Fin 4 →₀ ℚ)).toLinearMap.comp
      ((c 3).comp ((c 2).comp ((c 1).comp (c 0))))
  have hval : eval4 ((d (ι4 0 * ι4 1)) ^ 2) = -2 := by
    have h1 : eval4 ((ι4 0 * ι4 1) * (ι4 2 * ι4 3)) = 1 := by
      simp only [eval4, LinearMap.comp_apply, AlgHom.toLinearMap_apply, mul_assoc, c, ι4,
        contractCoord_ι_mul_self, contractCoord_ι_mul_ne (by decide : (0 : Fin 4) ≠ 1),
        contractCoord_ι_mul_ne (by decide : (0 : Fin 4) ≠ 2),
        contractCoord_ι_mul_ne (by decide : (1 : Fin 4) ≠ 2),
        contractCoord_ι_ne (by decide : (0 : Fin 4) ≠ 3),
        contractCoord_ι_ne (by decide : (1 : Fin 4) ≠ 3),
        contractCoord_ι_ne (by decide : (2 : Fin 4) ≠ 3),
        contractCoord_ι_self, map_one, mul_zero, neg_zero, sub_zero]
    rw [hid, hd0, hd1, map_neg, map_nsmul, h1]; norm_num
  refine ⟨d, hd, hid, fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rw [hz, map_zero] at hval; norm_num at hval
  · have h' : (d (ι4 0 * ι4 1)) ^ 2 = 0 := hid.trans hz
    rw [h', map_zero] at hval; norm_num at hval

end DifferentialGrassmann

end PaperLib.Algebra.Superalgebra
