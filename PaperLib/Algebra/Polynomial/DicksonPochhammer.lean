module

public import PaperLib.Algebra.Polynomial.Indecomposable
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.FieldTheory.Finite.Basic

/-!
# Shifted Rising Factorial Polynomials and Non-Dickson Comparison

This module introduces the shifted rising factorial polynomials
$P_j(X) = \prod_{i=1}^j (X + i)$ (`Polynomial.shiftedAscPochhammer`), establishes their evaluation,
monicity, degree, prime-degree indecomposability, and cleared-denominator leading coefficients up
to codimension $6$, and proves via sixth-order leading-coefficient elimination that $P_j(X)$ is
never affine-equivalent to a first-kind Dickson polynomial in characteristic zero for $j \ge 5$ or
over a field of positive characteristic $p$ for $5 \le j < p - 1$, together with the sharp boundary
identity $P_{p-1}(X) = D_{p-1, 0}(X) - 1$ over $\mathbb{F}_p$.

## Main declarations

- `Polynomial.shiftedAscPochhammer`: the shifted rising factorial polynomial
  $P_j(X) = \prod_{i=1}^j (X + i)$, defined as `(ascPochhammer R j).comp (X + 1)`.
- `Polynomial.monic_shiftedAscPochhammer`, `Polynomial.natDegree_shiftedAscPochhammer`,
  `Polynomial.isIndecomposable_shiftedAscPochhammer_of_prime`: monicity, degree, and prime-degree
  indecomposability of `Polynomial.shiftedAscPochhammer`.
- `Polynomial.coeff_shiftedAscPochhammer_self`,
  `Polynomial.two_mul_coeff_shiftedAscPochhammer_sub_one`,
  `Polynomial.coeff_shiftedAscPochhammer_sub_one`,
  `Polynomial.twenty_four_mul_coeff_shiftedAscPochhammer_sub_two`,
  `Polynomial.forty_eight_mul_coeff_shiftedAscPochhammer_sub_three`,
  `Polynomial.coeff_shiftedAscPochhammer_sub_four_mul`,
  `Polynomial.coeff_shiftedAscPochhammer_sub_six_mul`: leading coefficients of
  `Polynomial.shiftedAscPochhammer` up to codimension $6$.
- `Polynomial.shiftedAscPochhammer_ne_affine_dickson_of_coeff_four`,
  `Polynomial.shiftedAscPochhammer_ne_affine_dickson_charZero`,
  `Polynomial.shiftedAscPochhammer_ne_affine_dickson_of_lt_ringChar`,
  `Polynomial.shiftedAscPochhammer_ne_affine_dickson`,
  `Polynomial.shiftedAscPochhammer_zmod_ne_affine_dickson`,
  `Polynomial.shiftedAscPochhammer_zmod_eq_affine_dickson_pred`: non-Dickson comparison theorems
  for $P_j(X)$ and sharpness at $j = p - 1$ over $\mathbb{F}_p$.
-/

public section

open scoped BigOperators

namespace Polynomial

section ShiftedRisingFactorialSemiring

/-- The shifted rising factorial polynomial $P_j(X) = \prod_{i=1}^j (X + i) \in R[X]$ over a
semiring $R$, defined as `(ascPochhammer R j).comp (X + 1)`. -/
@[expose]
noncomputable def shiftedAscPochhammer (R : Type*) [Semiring R] (j : ℕ) : R[X] :=
  (ascPochhammer R j).comp (X + 1)

/-- Explicit unfolding of `Polynomial.shiftedAscPochhammer` as
`(ascPochhammer R j).comp (X + 1)`. -/
theorem shiftedAscPochhammer_def (R : Type*) [Semiring R] (j : ℕ) :
    shiftedAscPochhammer R j = (ascPochhammer R j).comp (X + 1) :=
  rfl

/-- Over any semiring $R$, the $0$-th shifted rising factorial polynomial is $1$. -/
@[simp, grind =]
theorem shiftedAscPochhammer_zero (R : Type*) [Semiring R] :
    shiftedAscPochhammer R 0 = 1 := by
  simp [shiftedAscPochhammer_def]

/-- Over any semiring $R$, the $1$-st shifted rising factorial polynomial is $X + 1$. -/
@[grind =]
theorem shiftedAscPochhammer_one (R : Type*) [Semiring R] :
    shiftedAscPochhammer R 1 = X + 1 := by
  simp [shiftedAscPochhammer_def]

/-- Step recurrence $P_{j+1}(X) = P_j(X) (X + (j + 1))$ over any semiring $R$. -/
@[simp, grind =]
theorem shiftedAscPochhammer_succ (R : Type*) [Semiring R] (j : ℕ) :
    shiftedAscPochhammer R (j + 1) =
      shiftedAscPochhammer R j * (X + C ((j + 1 : ℕ) : R)) := by
  rw [shiftedAscPochhammer_def, shiftedAscPochhammer_def, ascPochhammer_succ_right,
    mul_X_add_natCast_comp, add_assoc, ← C_1, ← C_eq_natCast, ← C_add, Nat.cast_add,
    Nat.cast_one, add_comm (1 : R)]

/-- Mapping `Polynomial.shiftedAscPochhammer` along a ring homomorphism $f : R \to+* S$ yields
`Polynomial.shiftedAscPochhammer` over $S$. -/
@[simp, grind =]
theorem map_shiftedAscPochhammer {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (j : ℕ) :
    (shiftedAscPochhammer R j).map f = shiftedAscPochhammer S j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [shiftedAscPochhammer_succ, shiftedAscPochhammer_succ, Polynomial.map_mul, ih]; simp

/-- Over a commutative semiring $A$, `Polynomial.shiftedAscPochhammer` equals the rising product
$\prod_{i \in \mathrm{Icc}\, 1\, j} (X + C(i))$. -/
theorem shiftedAscPochhammer_eq_prod_Icc {A : Type*} [CommSemiring A] (j : ℕ) :
    shiftedAscPochhammer A j = ∏ i ∈ Finset.Icc 1 j, (X + C (i : A)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hIcc : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [shiftedAscPochhammer_succ, ih, hIcc, Finset.prod_insert (by simp), mul_comm]

/-- Evaluation of `Polynomial.shiftedAscPochhammer` at $x \in A$ over a commutative semiring $A$. -/
@[simp, grind =]
theorem eval_shiftedAscPochhammer {A : Type*} [CommSemiring A] (j : ℕ) (x : A) :
    (shiftedAscPochhammer A j).eval x = ∏ i ∈ Finset.Icc 1 j, (x + (i : A)) := by
  rw [shiftedAscPochhammer_eq_prod_Icc, eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Homomorphism evaluation of `Polynomial.shiftedAscPochhammer` into a commutative semiring $B$. -/
@[simp, grind =]
theorem eval₂_shiftedAscPochhammer {R B : Type*} [Semiring R] [CommSemiring B]
    (f : R →+* B) (x : B) (j : ℕ) :
    (shiftedAscPochhammer R j).eval₂ f x = ∏ i ∈ Finset.Icc 1 j, (x + (i : B)) := by
  rw [← eval_map, map_shiftedAscPochhammer, eval_shiftedAscPochhammer]

/-- Algebra evaluation of `Polynomial.shiftedAscPochhammer` in a commutative $R$-algebra $A$. -/
@[simp, grind =]
theorem aeval_shiftedAscPochhammer {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : A) (j : ℕ) :
    aeval x (shiftedAscPochhammer R j) = ∏ i ∈ Finset.Icc 1 j, (x + (i : A)) := by
  rw [aeval_def, eval₂_shiftedAscPochhammer]

/-- Every `Polynomial.shiftedAscPochhammer` over a commutative semiring $A$ is monic. -/
theorem monic_shiftedAscPochhammer {A : Type*} [CommSemiring A] (j : ℕ) :
    (shiftedAscPochhammer A j).Monic := by
  rw [shiftedAscPochhammer_eq_prod_Icc]
  exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_add_C (i : A)

/-- Over a nontrivial commutative semiring $A$, `Polynomial.shiftedAscPochhammer` is nonzero. -/
theorem shiftedAscPochhammer_ne_zero {A : Type*} [CommSemiring A] [Nontrivial A] (j : ℕ) :
    shiftedAscPochhammer A j ≠ 0 :=
  (monic_shiftedAscPochhammer j).ne_zero

/-- Over a nontrivial commutative semiring $A$, `Polynomial.shiftedAscPochhammer` has `natDegree`
equal to $j$. -/
@[simp, grind =]
theorem natDegree_shiftedAscPochhammer {A : Type*} [CommSemiring A] [Nontrivial A] (j : ℕ) :
    (shiftedAscPochhammer A j).natDegree = j := by
  rw [shiftedAscPochhammer_eq_prod_Icc,
    natDegree_prod_of_monic (s := Finset.Icc 1 j) (f := fun i : ℕ ↦ X + C (i : A))
      (fun i _ ↦ monic_X_add_C (i : A)),
    Finset.sum_congr rfl (fun (i : ℕ) _ ↦ natDegree_X_add_C (i : A)), Finset.sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_one]

/-- Over a nontrivial commutative semiring $A$ without zero divisors,
`Polynomial.shiftedAscPochhammer` is indecomposable whenever $j$ is prime. -/
theorem isIndecomposable_shiftedAscPochhammer_of_prime {A : Type*} [CommSemiring A] [Nontrivial A]
    [NoZeroDivisors A] {j : ℕ} (hj : j.Prime) :
    (shiftedAscPochhammer A j).IsIndecomposable := by
  apply IsIndecomposable.of_prime_natDegree
  rwa [natDegree_shiftedAscPochhammer]

end ShiftedRisingFactorialSemiring

section ShiftedRisingFactorialCoeffs

variable {R : Type*} [CommRing R]

private noncomputable def topCoeff (j k : ℕ) : ℤ :=
  if k ≤ j then (shiftedAscPochhammer ℤ j).coeff (j - k) else 0

private lemma topCoeff_zero_left : ∀ k : ℕ, topCoeff 0 k = if k = 0 then 1 else 0
  | 0 => by simp [topCoeff]
  | _ + 1 => by simp [topCoeff]

private lemma topCoeff_zero_right (j : ℕ) : topCoeff j 0 = 1 := by
  simp only [topCoeff, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
  have hd := natDegree_shiftedAscPochhammer (A := ℤ) j
  have hm := (monic_shiftedAscPochhammer (A := ℤ) j).leadingCoeff
  rwa [leadingCoeff, hd] at hm

private lemma topCoeff_succ (j k : ℕ) :
    topCoeff (j + 1) (k + 1) = topCoeff j (k + 1) + ((j + 1 : ℕ) : ℤ) * topCoeff j k := by
  by_cases hkj : k ≤ j
  · simp only [topCoeff, show k + 1 ≤ j + 1 by omega, hkj, ↓reduceIte, Nat.add_sub_add_right]
    rw [shiftedAscPochhammer_succ, mul_add, coeff_add, mul_comm _ (C _), coeff_C_mul]
    congr 1
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · simp [show ¬(k + 1 ≤ k) by omega]
    · rw [ite_eq_left (by omega : k + 1 ≤ j), show j - k = (j - (k + 1)) + 1 by omega, coeff_mul_X]
  · simp only [topCoeff, show ¬(k + 1 ≤ j + 1) by omega, show ¬(k + 1 ≤ j) by omega, hkj,
      ↓reduceIte, mul_zero, add_zero]

private lemma topCoeff_one (j : ℕ) : 2 * topCoeff j 1 = (j : ℤ) * ((j : ℤ) + 1) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ, topCoeff_zero_right]
    push_cast; linear_combination ih

private lemma topCoeff_two (j : ℕ) :
    24 * topCoeff j 2 = (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) + 1) * (3 * (j : ℤ) + 2) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ]; have hprev := topCoeff_one j
    push_cast; linear_combination ih + 12 * ((j : ℤ) + 1) * hprev

private lemma topCoeff_three (j : ℕ) :
    48 * topCoeff j 3 =
      (j : ℤ) ^ 2 * ((j : ℤ) + 1) ^ 2 * ((j : ℤ) - 1) * ((j : ℤ) - 2) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ]; have hprev := topCoeff_two j
    push_cast; linear_combination ih + 2 * ((j : ℤ) + 1) * hprev

private lemma topCoeff_four (j : ℕ) :
    5760 * topCoeff j 4 =
      (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) * ((j : ℤ) - 3) * ((j : ℤ) + 1) *
        (15 * (j : ℤ) ^ 3 + 15 * (j : ℤ) ^ 2 - 10 * (j : ℤ) - 8) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ]; have hprev := topCoeff_three j
    push_cast; linear_combination ih + 120 * ((j : ℤ) + 1) * hprev

private lemma topCoeff_five (j : ℕ) :
    11520 * topCoeff j 5 =
      (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) * ((j : ℤ) - 3) * ((j : ℤ) - 4) * ((j : ℤ) + 1) *
        (3 * (j : ℤ) ^ 4 + 2 * (j : ℤ) ^ 3 - 7 * (j : ℤ) ^ 2 - 6 * (j : ℤ)) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ]; have hprev := topCoeff_four j
    push_cast; linear_combination ih + 2 * ((j : ℤ) + 1) * hprev

private lemma topCoeff_six (j : ℕ) :
    2903040 * topCoeff j 6 =
      (j : ℤ) * ((j : ℤ) - 1) * ((j : ℤ) - 2) * ((j : ℤ) - 3) * ((j : ℤ) - 4) * ((j : ℤ) - 5) *
        ((j : ℤ) + 1) *
        (63 * (j : ℤ) ^ 5 - 315 * (j : ℤ) ^ 3 - 224 * (j : ℤ) ^ 2 + 140 * (j : ℤ) + 96) := by
  induction j with
  | zero => simp [topCoeff_zero_left]
  | succ j ih =>
    rw [topCoeff_succ]; have hprev := topCoeff_five j
    push_cast; linear_combination ih + 252 * ((j : ℤ) + 1) * hprev

private lemma coeff_shiftedAscPochhammer_eq_cast_topCoeff {j k : ℕ} (hk : k ≤ j) :
    (shiftedAscPochhammer R j).coeff (j - k) = (topCoeff j k : R) := by
  rw [topCoeff, ite_eq_left hk, ← map_shiftedAscPochhammer (Int.castRingHom R) j, coeff_map,
    eq_intCast]

/-- The leading degree-$j$ coefficient of `Polynomial.shiftedAscPochhammer` is $1$. -/
@[simp, grind =]
theorem coeff_shiftedAscPochhammer_self (j : ℕ) :
    (shiftedAscPochhammer R j).coeff j = 1 := by
  simpa [topCoeff_zero_right] using
    coeff_shiftedAscPochhammer_eq_cast_topCoeff (R := R) (j := j) (k := 0) (Nat.zero_le j)

/-- Cleared-denominator subleading coefficient of $X^{j - 1}$ in
`Polynomial.shiftedAscPochhammer` ($j \ge 1$): $2 [X^{j - 1}] P_j(X) = j(j + 1)$. -/
theorem two_mul_coeff_shiftedAscPochhammer_sub_one {j : ℕ} (hj : 1 ≤ j) :
    2 * (shiftedAscPochhammer R j).coeff (j - 1) = (j : R) * ((j : R) + 1) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  simpa using congr_arg (Int.castRingHom R) (topCoeff_one j)

/-- Exact subleading coefficient of $X^{j - 1}$ in `Polynomial.shiftedAscPochhammer` ($j \ge 1$):
$[X^{j - 1}] P_j(X) = \binom{j + 1}{2}$. -/
theorem coeff_shiftedAscPochhammer_sub_one {j : ℕ} (hj : 1 ≤ j) :
    (shiftedAscPochhammer R j).coeff (j - 1) = ((j + 1).choose 2 : R) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  suffices h : topCoeff j 1 = ((j + 1).choose 2 : ℤ) by rw [h, Int.cast_natCast]
  have h2 : ∀ n : ℕ, 2 * ((n + 1).choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, mul_add, ihm]
      push_cast; ring
  linarith [topCoeff_one j, h2 j]

/-- Cleared-denominator coefficient of $X^{j - 2}$ in `Polynomial.shiftedAscPochhammer`
($j \ge 2$): $24 [X^{j - 2}] P_j(X) = j(j - 1)(j + 1)(3j + 2)$. -/
theorem twenty_four_mul_coeff_shiftedAscPochhammer_sub_two {j : ℕ} (hj : 2 ≤ j) :
    24 * (shiftedAscPochhammer R j).coeff (j - 2) =
      (j : R) * ((j : R) - 1) * ((j : R) + 1) * (3 * (j : R) + 2) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  simpa using congr_arg (Int.castRingHom R) (topCoeff_two j)

/-- Cleared-denominator coefficient of $X^{j - 3}$ in `Polynomial.shiftedAscPochhammer`
($j \ge 3$): $48 [X^{j - 3}] P_j(X) = j^2 (j + 1)^2 (j - 1)(j - 2)$. -/
theorem forty_eight_mul_coeff_shiftedAscPochhammer_sub_three {j : ℕ} (hj : 3 ≤ j) :
    48 * (shiftedAscPochhammer R j).coeff (j - 3) =
      (j : R) ^ 2 * ((j : R) + 1) ^ 2 * ((j : R) - 1) * ((j : R) - 2) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  simpa using congr_arg (Int.castRingHom R) (topCoeff_three j)

/-- Cleared-denominator coefficient of $X^{j - 4}$ in `Polynomial.shiftedAscPochhammer` ($j \ge 4$):
$5760 [X^{j - 4}] P_j(X) = j(j - 1)(j - 2)(j - 3)(j + 1)(15 j^3 + 15 j^2 - 10 j - 8)$. -/
theorem coeff_shiftedAscPochhammer_sub_four_mul {j : ℕ} (hj : 4 ≤ j) :
    5760 * (shiftedAscPochhammer R j).coeff (j - 4) =
      (j : R) * ((j : R) - 1) * ((j : R) - 2) * ((j : R) - 3) * ((j : R) + 1) *
        (15 * (j : R) ^ 3 + 15 * (j : R) ^ 2 - 10 * (j : R) - 8) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  simpa using congr_arg (Int.castRingHom R) (topCoeff_four j)

/-- Cleared-denominator coefficient of $X^{j - 6}$ in `Polynomial.shiftedAscPochhammer`
($j \ge 6$): $2903040 [X^{j - 6}] P_j(X) =
j(j - 1)(j - 2)(j - 3)(j - 4)(j - 5)(j + 1)(63 j^5 - 315 j^3 - 224 j^2 + 140 j + 96)$. -/
theorem coeff_shiftedAscPochhammer_sub_six_mul {j : ℕ} (hj : 6 ≤ j) :
    2903040 * (shiftedAscPochhammer R j).coeff (j - 6) =
      (j : R) * ((j : R) - 1) * ((j : R) - 2) * ((j : R) - 3) * ((j : R) - 4) * ((j : R) - 5) *
        ((j : R) + 1) *
        (63 * (j : R) ^ 5 - 315 * (j : R) ^ 3 - 224 * (j : R) ^ 2 + 140 * (j : R) + 96) := by
  rw [coeff_shiftedAscPochhammer_eq_cast_topCoeff hj]
  simpa using congr_arg (Int.castRingHom R) (topCoeff_six j)

end ShiftedRisingFactorialCoeffs

section NonDicksonObstruction

private lemma eq_one_and_coeff_eq_of_eq_affine_dickson {R : Type*} [CommRing R] {j : ℕ}
    (hj : 1 ≤ j) {α a b c : R}
    (heq : shiftedAscPochhammer R j = C α * (dickson 1 a j).comp (X + C b) + C c) :
    α = 1 ∧ ∀ k, k < j →
      (shiftedAscPochhammer R j).coeff (j - k) =
        ((dickson 1 a j).comp (X + C b)).coeff (j - k) := by
  have hα : α = 1 := by
    have h0 := congr_arg (fun p ↦ p.coeff j) heq
    rwa [coeff_shiftedAscPochhammer_self, coeff_affine_dickson_self _ _ _ _ hj, eq_comm] at h0
  refine ⟨hα, fun k hk ↦ ?_⟩
  have hk0 := congr_arg (fun p ↦ p.coeff (j - k)) heq
  simpa [hα, coeff_add, coeff_C, ite_eq_right (by omega : j - k ≠ 0)] using hk0

private lemma coeff_system_obstruction_four {R : Type*} [CommRing R]
    {J a b p₁ p₂ p₄ d₁ d₂ d₄ : R}
    (hp₁ : 2 * p₁ = J * (J + 1))
    (hp₂ : 24 * p₂ = J * (J - 1) * (J + 1) * (3 * J + 2))
    (hp₄ : 5760 * p₄ =
      J * (J - 1) * (J - 2) * (J - 3) * (J + 1) * (15 * J ^ 3 + 15 * J ^ 2 - 10 * J - 8))
    (hd₁ : d₁ = J * b)
    (hd₂ : 2 * d₂ = J * (J - 1) * b ^ 2 - 2 * J * a)
    (hd₄ : 24 * d₄ =
      J * (J - 1) * (J - 2) * (J - 3) * b ^ 4 -
        12 * J * (J - 2) * (J - 3) * a * b ^ 2 + 12 * J * (J - 3) * a ^ 2)
    (he₁ : p₁ = d₁) (he₂ : p₂ = d₂) :
    5760 * J ^ 3 * (p₄ - d₄) = -3 * J ^ 4 * (J - 1) * (J + 1) * (J - 3) * (J + 3) := by
  have h2b : 2 * J * b = J * (J + 1) := by linear_combination hp₁ - 2 * he₁ - 2 * hd₁
  have hb2 : (2 * J * b) ^ 2 = (J * (J + 1)) ^ 2 := by rw [h2b]
  have hb4 : (2 * J * b) ^ 4 = (J * (J + 1)) ^ 4 := by rw [h2b]
  have h24a : 24 * J ^ 2 * a = J ^ 2 * (J - 1) * (J + 1) := by
    linear_combination 12 * J * hd₂ + 3 * (J - 1) * hb2 + 24 * J * he₂ - J * hp₂
  have ha2 : (24 * J ^ 2 * a) ^ 2 = (J ^ 2 * (J - 1) * (J + 1)) ^ 2 := by rw [h24a]
  have hab2 : (24 * J ^ 2 * a) * (2 * J * b) ^ 2 =
      (J ^ 2 * (J - 1) * (J + 1)) * (J * (J + 1)) ^ 2 := by rw [h24a, hb2]
  linear_combination J ^ 3 * hp₄ - 240 * J ^ 3 * hd₄ -
    15 * (J - 1) * (J - 2) * (J - 3) * hb4 + 30 * (J - 2) * (J - 3) * hab2 -
    5 * (J - 3) * ha2

private lemma coeff_system_obstruction_six {R : Type*} [CommRing R]
    {J a b p₁ p₂ p₆ d₁ d₂ d₆ : R}
    (hp₁ : 2 * p₁ = J * (J + 1))
    (hp₂ : 24 * p₂ = J * (J - 1) * (J + 1) * (3 * J + 2))
    (hp₆ : 2903040 * p₆ =
      J * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5) * (J + 1) *
        (63 * J ^ 5 - 315 * J ^ 3 - 224 * J ^ 2 + 140 * J + 96))
    (hd₁ : d₁ = J * b)
    (hd₂ : 2 * d₂ = J * (J - 1) * b ^ 2 - 2 * J * a)
    (hd₆ : 720 * d₆ =
      J * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5) * b ^ 6 -
        30 * J * (J - 2) * (J - 3) * (J - 4) * (J - 5) * a * b ^ 4 +
        180 * J * (J - 3) * (J - 4) * (J - 5) * a ^ 2 * b ^ 2 -
        120 * J * (J - 4) * (J - 5) * a ^ 3)
    (he₁ : p₁ = d₁) (he₂ : p₂ = d₂) (hJ3 : J + 3 = 0) :
    2903040 * J ^ 5 * (p₆ - d₆) = 26127360 := by
  have h2b : 2 * J * b = J * (J + 1) := by linear_combination hp₁ - 2 * he₁ - 2 * hd₁
  have hb2 : (2 * J * b) ^ 2 = (J * (J + 1)) ^ 2 := by rw [h2b]
  have hb4 : (2 * J * b) ^ 4 = (J * (J + 1)) ^ 4 := by rw [h2b]
  have hb6 : (2 * J * b) ^ 6 = (J * (J + 1)) ^ 6 := by rw [h2b]
  have h24a : 24 * J ^ 2 * a = J ^ 2 * (J - 1) * (J + 1) := by
    linear_combination 12 * J * hd₂ + 3 * (J - 1) * hb2 + 24 * J * he₂ - J * hp₂
  have ha2 : (24 * J ^ 2 * a) ^ 2 = (J ^ 2 * (J - 1) * (J + 1)) ^ 2 := by rw [h24a]
  have ha3 : (24 * J ^ 2 * a) ^ 3 = (J ^ 2 * (J - 1) * (J + 1)) ^ 3 := by rw [h24a]
  have hab4 : (24 * J ^ 2 * a) * (2 * J * b) ^ 4 =
      (J ^ 2 * (J - 1) * (J + 1)) * (J * (J + 1)) ^ 4 := by rw [h24a, hb4]
  have ha2b2 : (24 * J ^ 2 * a) ^ 2 * (2 * J * b) ^ 2 =
      (J ^ 2 * (J - 1) * (J + 1)) ^ 2 * (J * (J + 1)) ^ 2 := by rw [ha2, hb2]
  have hdiff6 : 2903040 * J ^ 5 * (p₆ - d₆) =
      J ^ 6 * (J - 1) * (J - 4) * (J - 5) * (J + 1) *
        (-189 * J ^ 4 - 315 * J ^ 3 + 1699 * J ^ 2 + 3195 * J + 1178) := by
    linear_combination J ^ 5 * hp₆ - 4032 * J ^ 5 * hd₆ -
      63 * (J - 1) * (J - 2) * (J - 3) * (J - 4) * (J - 5) * hb6 +
      315 * (J - 2) * (J - 3) * (J - 4) * (J - 5) * hab4 -
      315 * (J - 3) * (J - 4) * (J - 5) * ha2b2 +
      35 * (J - 4) * (J - 5) * ha3
  have hJ : J = -3 := by linear_combination hJ3
  rw [hdiff6, hJ]
  norm_num

/-- General coefficient-comparison theorem over any commutative ring $R$: if $j \ge 5$ and
$3 j^4 (j - 1)(j + 1)(j - 3)(j + 3) \neq 0$ in $R$, then $P_j(X)$ is never equal to an affine
transform $\alpha D_{j, a}(X + b) + c$ of a degree-$j$ Dickson polynomial of the first kind. -/
theorem shiftedAscPochhammer_ne_affine_dickson_of_coeff_four {R : Type*} [CommRing R]
    {j : ℕ} (hj : 5 ≤ j)
    (hnonz : (3 : R) * (j : R) ^ 4 * ((j : R) - 1) * ((j : R) + 1) * ((j : R) - 3) *
      ((j : R) + 3) ≠ 0)
    (α a b c : R) :
    shiftedAscPochhammer R j ≠ C α * (dickson 1 a j).comp (X + C b) + C c := by
  intro heq
  obtain ⟨rfl, hcoeff⟩ := eq_one_and_coeff_eq_of_eq_affine_dickson (by omega) heq
  have hd₁ : ((dickson 1 a j).comp (X + C b)).coeff (j - 1) = (j : R) * b := by
    simpa using coeff_affine_dickson_sub_one (1 : R) a b 0 (by omega : 2 ≤ j)
  have hobs := coeff_system_obstruction_four
    (two_mul_coeff_shiftedAscPochhammer_sub_one (by omega))
    (twenty_four_mul_coeff_shiftedAscPochhammer_sub_two (by omega))
    (coeff_shiftedAscPochhammer_sub_four_mul (by omega)) hd₁
    (two_mul_coeff_dickson_comp_sub_two a b (by omega))
    (twenty_four_mul_coeff_dickson_comp_sub_four a b hj)
    (hcoeff 1 (by omega)) (hcoeff 2 (by omega))
  rw [hcoeff 4 (by omega), sub_self, mul_zero] at hobs
  apply hnonz
  linear_combination hobs

/-- Over any characteristic-zero commutative ring $R$ (such as $\mathbb{Z}$, $\mathbb{Q}$,
$\mathbb{R}$, or $\mathbb{C}$), for every $j \ge 5$, `Polynomial.shiftedAscPochhammer` is never
equal to an affine transform $\alpha D_{j, a}(X + b) + c$ of a degree-$j$ Dickson polynomial of the
first kind. -/
theorem shiftedAscPochhammer_ne_affine_dickson_charZero {R : Type*} [CommRing R] [CharZero R]
    {j : ℕ} (hj : 5 ≤ j) (α a b c : R) :
    shiftedAscPochhammer R j ≠ C α * (dickson 1 a j).comp (X + C b) + C c := by
  apply shiftedAscPochhammer_ne_affine_dickson_of_coeff_four hj
  have hprod_pos : 0 < 3 * j ^ 4 * (j - 1) * (j + 1) * (j - 3) * (j + 3) :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega)
      (pow_pos (by omega) 4)) (by omega)) (by omega)) (by omega)) (by omega)
  have hcast : (((3 * j ^ 4 * (j - 1) * (j + 1) * (j - 3) * (j + 3) : ℕ)) : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr hprod_pos.ne'
  have heq : (3 : R) * (j : R) ^ 4 * ((j : R) - 1) * ((j : R) + 1) * ((j : R) - 3) *
      ((j : R) + 3) = (((3 * j ^ 4 * (j - 1) * (j + 1) * (j - 3) * (j + 3) : ℕ)) : R) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_sub (by omega : 3 ≤ j)]
    push_cast; ring
  rwa [heq]

end NonDicksonObstruction

section NonDicksonFieldComparison

private lemma nat_cast_ne_zero_of_lt_ringChar {K : Type*} [Field K] {n : ℕ}
    (hn0 : 0 < n) (hnp : n < ringChar K) : (n : K) ≠ 0 := fun h0 ↦
  absurd (Nat.le_of_dvd hn0 ((ringChar.spec K n).mp h0)) (not_le.mpr hnp)

/-- Over any field $K$ with positive characteristic $p = \mathrm{ringChar}(K)$, for every integer
$j$ with $5 \le j$ and $j + 1 < p$ (equivalently $5 \le j < p - 1$), $P_j(X)$ is never equal to
an affine transform $\alpha D_{j, a}(X + b) + c$ of a degree-$j$ Dickson polynomial of the first
kind. -/
theorem shiftedAscPochhammer_ne_affine_dickson_of_lt_ringChar {K : Type*} [Field K]
    {j : ℕ} (hj : 5 ≤ j) (hjp : j + 1 < ringChar K) (α a b c : K) :
    shiftedAscPochhammer K j ≠ C α * (dickson 1 a j).comp (X + C b) + C c := by
  have hp_prime : Nat.Prime (ringChar K) := by
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hp0
    · exact hp
    · omega
  by_cases hj3 : ((j : K) + 3) = 0
  · intro heq
    have hp_ge_11 : 11 ≤ ringChar K := by
      have hdvd : ringChar K ∣ j + 3 := (ringChar.spec K (j + 3)).mp (by push_cast; exact hj3)
      have hne7 : ringChar K ≠ 7 := fun h ↦ by rw [h] at hdvd hjp; omega
      have hne8 : ringChar K ≠ 8 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      have hne9 : ringChar K ≠ 9 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      have hne10 : ringChar K ≠ 10 :=
        fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      omega
    have hj7 : 7 ≤ j := by
      have hdvd : ringChar K ∣ j + 3 := (ringChar.spec K (j + 3)).mp (by push_cast; exact hj3)
      have hle : ringChar K ≤ j + 3 := Nat.le_of_dvd (by omega) hdvd
      omega
    obtain ⟨rfl, hcoeff⟩ := eq_one_and_coeff_eq_of_eq_affine_dickson (by omega) heq
    have hd₁ : ((dickson 1 a j).comp (X + C b)).coeff (j - 1) = (j : K) * b := by
      simpa using coeff_affine_dickson_sub_one (1 : K) a b 0 (by omega : 2 ≤ j)
    have hobs6 := coeff_system_obstruction_six
      (two_mul_coeff_shiftedAscPochhammer_sub_one (by omega))
      (twenty_four_mul_coeff_shiftedAscPochhammer_sub_two (by omega))
      (coeff_shiftedAscPochhammer_sub_six_mul (by omega)) hd₁
      (two_mul_coeff_dickson_comp_sub_two a b (by omega))
      (seven_hundred_twenty_mul_coeff_dickson_comp_sub_six a b hj7)
      (hcoeff 1 (by omega)) (hcoeff 2 (by omega)) hj3
    rw [hcoeff 6 (by omega), sub_self, mul_zero] at hobs6
    have hfactor : (26127360 : K) =
        ((2 : ℕ) : K) ^ 10 * ((3 : ℕ) : K) ^ 6 * ((5 : ℕ) : K) * ((7 : ℕ) : K) := by norm_num
    have h2 : ((2 : ℕ) : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have h3 : ((3 : ℕ) : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have h5 : ((5 : ℕ) : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have h7 : ((7 : ℕ) : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have hne : (26127360 : K) ≠ 0 := by
      rw [hfactor]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 10 h2) (pow_ne_zero 6 h3)) h5) h7
    exact hne hobs6.symm
  · apply shiftedAscPochhammer_ne_affine_dickson_of_coeff_four hj
    have h3 : ((3 : ℕ) : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have h3' : (3 : K) ≠ 0 := by simpa using h3
    have hj0 : (j : K) ≠ 0 := nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have hjm1 : ((j : K) - 1) ≠ 0 := by
      rw [show (j : K) - 1 = ((j - 1 : ℕ) : K) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
      exact nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    have hjp1 : ((j : K) + 1) ≠ 0 := by
      rw [show (j : K) + 1 = ((j + 1 : ℕ) : K) by push_cast; rfl]
      exact nat_cast_ne_zero_of_lt_ringChar (by omega) hjp
    have hjm3 : ((j : K) - 3) ≠ 0 := by
      rw [show (j : K) - 3 = ((j - 3 : ℕ) : K) by rw [Nat.cast_sub (by omega)]; push_cast; rfl]
      exact nat_cast_ne_zero_of_lt_ringChar (by omega) (by omega)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h3' (pow_ne_zero 4 hj0))
      hjm1) hjp1) hjm3) hj3

/-- Unified field non-Dickson comparison theorem: over any field $K$, if $j \ge 5$ and either
$\mathrm{ringChar}(K) = 0$ or $j + 1 < \mathrm{ringChar}(K)$, then
`Polynomial.shiftedAscPochhammer` is never equal to an affine transform $\alpha D_{j, a}(X + b) + c$
of a degree-$j$ Dickson polynomial of the first kind. -/
theorem shiftedAscPochhammer_ne_affine_dickson {K : Type*} [Field K] {j : ℕ} (hj : 5 ≤ j)
    (hchar : ringChar K = 0 ∨ j + 1 < ringChar K) (α a b c : K) :
    shiftedAscPochhammer K j ≠ C α * (dickson 1 a j).comp (X + C b) + C c := by
  rcases hchar with h0 | hlt
  · have hcp : CharP K 0 := h0 ▸ inferInstance
    have : CharZero K := CharP.charP_to_charZero K
    exact shiftedAscPochhammer_ne_affine_dickson_charZero hj α a b c
  · exact shiftedAscPochhammer_ne_affine_dickson_of_lt_ringChar hj hlt α a b c

/-- Over $\mathbb{F}_p = \mathrm{ZMod}\, p$ for any prime $p$ and any $5 \le j < p - 1$,
`Polynomial.shiftedAscPochhammer` is not an affine transform $\alpha D_{j, a}(X + b) + c$ of a
Dickson polynomial of the first kind. -/
theorem shiftedAscPochhammer_zmod_ne_affine_dickson (p : ℕ) [Fact p.Prime] {j : ℕ}
    (hj : 5 ≤ j) (hjp : j + 1 < p) (α a b c : ZMod p) :
    shiftedAscPochhammer (ZMod p) j ≠ C α * (dickson 1 a j).comp (X + C b) + C c := by
  apply shiftedAscPochhammer_ne_affine_dickson_of_lt_ringChar hj
  rwa [ZMod.ringChar_zmod_n p]

/-- Sharp boundary identity at $j = p - 1$: over $\mathbb{F}_p = \mathrm{ZMod}\, p$ for any prime
$p$, $P_{p - 1}(X) = X^{p - 1} - 1 = 1 \cdot D_{p - 1, 0}(X + 0) + (-1)$ is an affine transform of
the Dickson polynomial $D_{p - 1, 0}(X) = X^{p - 1}$, showing that the upper bound $j < p - 1$ in
`Polynomial.shiftedAscPochhammer_zmod_ne_affine_dickson` is sharp. -/
theorem shiftedAscPochhammer_zmod_eq_affine_dickson_pred (p : ℕ) [Fact p.Prime] :
    shiftedAscPochhammer (ZMod p) (p - 1) =
      C (1 : ZMod p) * (dickson 1 (0 : ZMod p) (p - 1)).comp (X + C (0 : ZMod p)) +
        C (-1 : ZMod p) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [shiftedAscPochhammer_eq_prod_Icc, dickson_one_zero_eq_X_pow (by omega : 1 ≤ p - 1)]
  simp only [C_1, one_mul, C_0, add_zero, comp_X, map_neg]
  have hmul : X * (∏ i ∈ Finset.Icc 1 (p - 1), (X + C (i : ZMod p) : (ZMod p)[X])) =
      X * (X ^ (p - 1) + -1) := by
    have hprod : ∏ a : ZMod p, (X - C a : (ZMod p)[X]) = X ^ p - X := by
      have hdeg : (X : (ZMod p)[X]).degree < (X ^ Fintype.card (ZMod p) : (ZMod p)[X]).degree := by
        rw [degree_X, degree_X_pow]
        exact mod_cast Fintype.one_lt_card
      have hmon : (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).Monic :=
        (monic_X_pow _).sub_of_left hdeg
      have hr : Multiset.card (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).roots =
          (X ^ Fintype.card (ZMod p) - X : (ZMod p)[X]).natDegree := by
        rw [FiniteField.roots_X_pow_card_sub_X,
          natDegree_X_pow_sub_X Fintype.one_lt_card,
          ← Finset.card_def, Finset.card_univ]
      have hp' := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon hr
      rw [FiniteField.roots_X_pow_card_sub_X] at hp'
      simpa [ZMod.card p] using hp'
    have hbij : ∏ a : ZMod p, (X + C a : (ZMod p)[X]) = ∏ a : ZMod p, (X - C a : (ZMod p)[X]) :=
      Fintype.prod_equiv (Equiv.neg (ZMod p)) _ _ (fun a ↦ by simp [sub_eq_add_neg])
    have hrange : ∏ k ∈ Finset.range p, (X + C (k : ZMod p) : (ZMod p)[X]) =
        ∏ a : ZMod p, (X + C a : (ZMod p)[X]) := by
      refine Finset.prod_bij (fun k _ ↦ (k : ZMod p)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        (fun _ _ ↦ rfl)
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        simpa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congr_arg ZMod.val hab
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    have hsplit : ∏ k ∈ Finset.range p, (X + C (k : ZMod p) : (ZMod p)[X]) =
        X * ∏ i ∈ Finset.Icc 1 (p - 1), (X + C (i : ZMod p) : (ZMod p)[X]) := by
      rw [show Finset.range p = Finset.range ((p - 1) + 1) by congr 1; omega,
        Finset.prod_range_succ']
      simp only [Nat.cast_zero, C_0, add_zero, mul_comm]
      congr 1
      refine Finset.prod_bij (fun k _ ↦ k + 1) (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ by omega)
        (fun i hi ↦ ?_) (fun k _ ↦ by simp)
      · rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
      · rw [Finset.mem_Icc] at hi
        exact ⟨i - 1, Finset.mem_range.mpr (by omega), by omega⟩
    rw [← hsplit, hrange, hbij, hprod, mul_add, mul_neg, mul_one, ← pow_succ',
      show p - 1 + 1 = p by omega, sub_eq_add_neg]
  exact mul_left_cancel₀ X_ne_zero hmul

end NonDicksonFieldComparison

end Polynomial
