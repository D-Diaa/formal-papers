/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.Binomial

import TauCeti.RingTheory.Polynomial.Binomial.Basis

/-!
# Bivariate Binomial-Basis Polynomials and Masser–Lipschitz Bounds

Building on Mathlib's generalized binomial coefficients `Ring.choose` and the `TauCeti` canonical
binomial polynomial basis `TauCeti.linearIndependent_ringChoose_X` /
`TauCeti.binomialPolynomialBasis` (`TauCeti.RingTheory.Polynomial.Binomial.Basis`), this module
develops algebraic identities, bivariate binomial-basis polynomials, Masser's complex binomial
coefficient bounds over `RCLike` scalar fields, and Lipschitz difference estimates for bivariate
polynomials expanded in the binomial basis. All results are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.NumberTheory.Transcendental.evalBinomialBivariate`: bivariate binomial-basis evaluation
  $\sum_{i=0}^L \sum_{j=0}^M p_{i, j} \binom{x}{i} y^j$ over any binomial ring.
* `PaperLib.NumberTheory.Transcendental.bivariateBinomialPoly`: bivariate polynomial
  $\sum_{j=0}^M \bigl(\sum_{i=0}^L p_{i, j} \binom{X}{i}\bigr) Y^j \in K[X][Y]$.

## Main results

* `PaperLib.NumberTheory.Transcendental.smeval_descPochhammer_eq_prod_sub`,
  `PaperLib.NumberTheory.Transcendental.factorial_mul_ringChoose_eq_prod_sub`,
  `PaperLib.NumberTheory.Transcendental.add_one_mul_ringChoose_succ`,
  `PaperLib.NumberTheory.Transcendental.ringChoose_eq_prod_sub_div_factorial`: descending
  Pochhammer and factorial recurrence identities for `Ring.choose`.
* `PaperLib.NumberTheory.Transcendental.sum_mul_ringChoose_X_eq_zero_iff`,
  `PaperLib.NumberTheory.Transcendental.bivariateBinomialPoly_eq_zero_iff`: linear independence
  and coefficient vanishing criteria in $K[X]$ and $K[X][Y]$ over commutative $\mathbb{Q}$-algebras.
* `PaperLib.NumberTheory.Transcendental.norm_ringChoose_le_pow_div_factorial`,
  `PaperLib.NumberTheory.Transcendental.norm_ringChoose_le_exp_mul_div_pow`,
  `PaperLib.NumberTheory.Transcendental.norm_ringChoose_le_mul_exp_pow`: Masser's complex
  binomial coefficient upper bounds over `RCLike` fields.
* `PaperLib.NumberTheory.Transcendental.norm_evalBinomialBivariate_le`,
  `PaperLib.NumberTheory.Transcendental.norm_evalBinomialBivariate_sub_le_of_norm_le`,
  `PaperLib.NumberTheory.Transcendental.norm_evalBinomialBivariate_sub_le_of_one_le`,
  `PaperLib.NumberTheory.Transcendental.abs_evalBinomialBivariate_sub_le_of_one_le`: pointwise
  and Masser–Lipschitz difference bounds for bivariate binomial-basis polynomials.

## References

* D. W. Masser, *Auxiliary Polynomials in Number Theory* (2016), Cambridge Tracts in Mathematics
  207, Cambridge University Press, doi:10.1017/CBO9781316471104.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups* (2000), Grundlehren der
  mathematischen Wissenschaften 326, Springer, doi:10.1007/978-3-662-11569-5.
* S. Lang, *Introduction to Diophantine Approximations* (1995), Springer,
  doi:10.1007/978-1-4612-4220-8.
* A. Baker, *Transcendental Number Theory* (1975), Cambridge University Press,
  ISBN 978-0-521-20461-3.

## Tags

binomial basis, Masser bound, auxiliary polynomial, transcendence, Lipschitz bound
-/

public section

namespace PaperLib.NumberTheory.Transcendental

section BinomialAlgebra

open Finset Polynomial

variable {R : Type*} [CommRing R]

/-- Evaluating the integer descending Pochhammer polynomial $X^{\underline{i}} \in \mathbb{Z}[X]$
via `Polynomial.smeval` at $r \in R$ gives $\prod_{k=0}^{i-1} (r - k)$. -/
lemma smeval_descPochhammer_eq_prod_sub (r : R) (i : ℕ) :
    (descPochhammer ℤ i).smeval r = ∏ k ∈ range i, (r - (k : R)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [descPochhammer_succ_right, smeval_mul, ih, prod_range_succ, smeval_sub, smeval_X,
      smeval_natCast]
    simp

/-- Over a commutative ring $R$, evaluating `descPochhammer` over $\mathbb{Z}$ via
`Polynomial.smeval` at $r$ agrees with `Polynomial.eval` of `descPochhammer` over $R$ at $r$. -/
lemma smeval_descPochhammer_eq_eval (r : R) (i : ℕ) :
    (descPochhammer ℤ i).smeval r = (descPochhammer R i).eval r := by
  rw [smeval_descPochhammer_eq_prod_sub, descPochhammer_eval_eq_prod_range]

variable [BinomialRing R]

/-- In a commutative binomial ring $R$, $i! \binom{r}{i} = \prod_{k=0}^{i-1} (r - k)$. -/
lemma factorial_mul_ringChoose_eq_prod_sub (r : R) (i : ℕ) :
    (i.factorial : R) * Ring.choose r i = ∏ k ∈ range i, (r - (k : R)) := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
    smeval_descPochhammer_eq_prod_sub]

/-- In a commutative binomial ring $R$, $(i + 1) \binom{r}{i+1} = (r - i) \binom{r}{i}$. -/
lemma add_one_mul_ringChoose_succ (r : R) (i : ℕ) :
    ((i + 1 : ℕ) : R) * Ring.choose r (i + 1) = (r - (i : R)) * Ring.choose r i := by
  let := BinomialRing.toHasUniqueDiv (R := R)
  rw [← nsmul_right_inj (Nat.factorial_ne_zero i), nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc,
    ← Nat.cast_mul, mul_comm i.factorial (i + 1), ← Nat.factorial_succ,
    factorial_mul_ringChoose_eq_prod_sub, prod_range_succ,
    ← factorial_mul_ringChoose_eq_prod_sub]
  ring

end BinomialAlgebra

section BinomialEval

open Finset

variable {R : Type*} [Ring R] [BinomialRing R]

/-- Bivariate binomial-basis evaluation $\sum_{i=0}^L \sum_{j=0}^M p_{i, j} \binom{x}{i} y^j$. -/
def evalBinomialBivariate (L M : ℕ) (p : ℕ → ℕ → R) (x y : R) : R :=
  ∑ i ∈ range (L + 1), ∑ j ∈ range (M + 1), p i j * Ring.choose x i * y ^ j

/-- Definitional expansion of `evalBinomialBivariate`. -/
lemma evalBinomialBivariate_def (L M : ℕ) (p : ℕ → ℕ → R) (x y : R) :
    evalBinomialBivariate L M p x y =
      ∑ i ∈ range (L + 1), ∑ j ∈ range (M + 1), p i j * Ring.choose x i * y ^ j := by
  rfl

/-- At zero coefficients, `evalBinomialBivariate` vanishes. -/
@[simp] lemma evalBinomialBivariate_zero (L M : ℕ) (x y : R) :
    evalBinomialBivariate L M (0 : ℕ → ℕ → R) x y = 0 := by
  simp [evalBinomialBivariate]

/-- Ring homomorphisms between binomial rings preserve `evalBinomialBivariate`. -/
lemma map_evalBinomialBivariate {S F : Type*} [Ring S] [BinomialRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (L M : ℕ) (p : ℕ → ℕ → R) (x y : R) :
    f (evalBinomialBivariate L M p x y) =
      evalBinomialBivariate L M (fun i j ↦ f (p i j)) (f x) (f y) := by
  simp [evalBinomialBivariate, map_sum, Ring.map_choose]

/-- Casting an integer `evalBinomialBivariate` evaluation to $R$ agrees with evaluating the cast
coefficients at the images of $n$ and $m$ in $R$. -/
@[simp, norm_cast]
lemma intCast_evalBinomialBivariate (L M : ℕ) (p : ℕ → ℕ → ℤ) (n m : ℤ) :
    ((evalBinomialBivariate L M p n m : ℤ) : R) =
      evalBinomialBivariate L M (fun i j ↦ (p i j : R)) (n : R) (m : R) :=
  map_evalBinomialBivariate (Int.castRingHom R) L M p n m

end BinomialEval

section FieldBinomialPoly

open Finset Polynomial

/-- In a characteristic-zero field $K$,
$\binom{z}{i} = \left(\prod_{k=0}^{i-1} (z - k)\right) / i!$. -/
lemma ringChoose_eq_prod_sub_div_factorial {K : Type*} [Field K] [CharZero K] (z : K) (i : ℕ) :
    Ring.choose z i = (∏ k ∈ range i, (z - (k : K))) / (i.factorial : K) := by
  have hfac : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  rw [eq_div_iff hfac, mul_comm, factorial_mul_ringChoose_eq_prod_sub]

private lemma ringChoose_congr_inst {R : Type*} [Ring R] (inst₁ inst₂ : BinomialRing R)
    (r : R) (n : ℕ) :
    @Ring.choose R _ _ inst₁ r n = @Ring.choose R _ _ inst₂ r n := by
  let := inst₁.toHasUniqueDiv
  apply nsmul_right_injective n.factorial_ne_zero
  dsimp only
  rw [← @Ring.descPochhammer_eq_factorial_smul_choose R _ _ inst₁ _ r n,
    ← @Ring.descPochhammer_eq_factorial_smul_choose R _ _ inst₂ _ r n]

/-- Evaluating the `i`-th binomial polynomial `Ring.choose X i` at `x` yields `Ring.choose x i`. -/
lemma eval_ringChoose_X {R : Type*} [CommRing R] [BinomialRing R] [BinomialRing R[X]]
    (x : R) (i : ℕ) :
    (Ring.choose (X : R[X]) i).eval x = Ring.choose x i := by
  simpa only [coe_evalRingHom, eval_X] using Ring.map_choose (evalRingHom x) (X : R[X]) i

/-- Over a commutative $\mathbb{Q}$-algebra $K$ with a `BinomialRing K[X]` structure, the binomial
polynomials $\binom{X}{0}, \dots, \binom{X}{L}$ are linearly independent over $K$:
$\sum_{i=0}^L C(c_i) \binom{X}{i} = 0$ in $K[X]$ iff $c_i = 0$ for all $i \le L$. -/
theorem sum_mul_ringChoose_X_eq_zero_iff {K : Type*} [CommRing K] [Algebra ℚ K]
    [inst : BinomialRing K[X]] (L : ℕ) (c : ℕ → K) :
    ∑ i ∈ range (L + 1), C (c i) * Ring.choose (X : K[X]) i = 0 ↔ ∀ i ≤ L, c i = 0 := by
  refine ⟨fun h i hi ↦ ?_, fun h ↦ sum_eq_zero fun i hi ↦ by
    simp [h i (Nat.lt_succ_iff.mp (mem_range.mp hi))]⟩
  refine linearIndependent_iff'.mp (TauCeti.linearIndependent_ringChoose_X K) (range (L + 1)) c ?_
    i (mem_range.mpr (Nat.lt_succ_of_le hi))
  refine (sum_congr rfl fun k _ ↦ ?_).trans h
  rw [smul_eq_C_mul, ringChoose_congr_inst _ inst]

/-- Bivariate binomial-basis polynomial
$\sum_{j=0}^M \left(\sum_{i=0}^L p_{i, j} \binom{X}{i}\right) Y^j \in K[X][Y]$. -/
noncomputable def bivariateBinomialPoly {K : Type*} [CommRing K] [BinomialRing K[X]]
    (L M : ℕ) (p : ℕ → ℕ → K) : K[X][X] :=
  ∑ j ∈ range (M + 1), C (∑ i ∈ range (L + 1), C (p i j) * Ring.choose (X : K[X]) i) * X ^ j

/-- Definitional expansion of `bivariateBinomialPoly`. -/
lemma bivariateBinomialPoly_def {K : Type*} [CommRing K] [BinomialRing K[X]]
    (L M : ℕ) (p : ℕ → ℕ → K) :
    bivariateBinomialPoly L M p =
      ∑ j ∈ range (M + 1),
        C (∑ i ∈ range (L + 1), C (p i j) * Ring.choose (X : K[X]) i) * X ^ j := by
  rfl

/-- At zero coefficients, `bivariateBinomialPoly` vanishes. -/
@[simp] lemma bivariateBinomialPoly_zero {K : Type*} [CommRing K] [BinomialRing K[X]]
    (L M : ℕ) :
    bivariateBinomialPoly L M (0 : ℕ → ℕ → K) = 0 := by
  simp [bivariateBinomialPoly]

/-- Evaluating `bivariateBinomialPoly` at `(evalRingHom x, y)` via `Polynomial.eval₂` agrees with
`evalBinomialBivariate`. -/
@[simp] lemma eval2_bivariateBinomialPoly {K : Type*} [CommRing K] [BinomialRing K]
    [BinomialRing K[X]] (L M : ℕ) (p : ℕ → ℕ → K) (x y : K) :
    (bivariateBinomialPoly L M p).eval₂ (evalRingHom x) y = evalBinomialBivariate L M p x y := by
  rw [bivariateBinomialPoly, evalBinomialBivariate, sum_comm]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow, coe_evalRingHom,
    eval_finsetSum, eval_mul, eval_C, eval_ringChoose_X, sum_mul]

/-- Iterated evaluation of `bivariateBinomialPoly` at $Y = C(y)$ and $X = x$ agrees with
`evalBinomialBivariate`. -/
@[simp] lemma eval_eval_bivariateBinomialPoly {K : Type*} [CommRing K] [BinomialRing K]
    [BinomialRing K[X]] (L M : ℕ) (p : ℕ → ℕ → K) (x y : K) :
    ((bivariateBinomialPoly L M p).eval (C y)).eval x = evalBinomialBivariate L M p x y := by
  have h := hom_eval₂ (bivariateBinomialPoly L M p) (RingHom.id K[X]) (evalRingHom x) (C y)
  simpa only [eval₂_id, coe_evalRingHom, RingHom.comp_id, eval_C,
    eval2_bivariateBinomialPoly] using h

/-- `bivariateBinomialPoly` for $(L, M, p)$ vanishes in $K[X][Y]$ iff $p_{i, j} = 0$ for all
$i \le L$ and $j \le M$. -/
theorem bivariateBinomialPoly_eq_zero_iff {K : Type*} [CommRing K] [Algebra ℚ K]
    [BinomialRing K[X]] (L M : ℕ) (p : ℕ → ℕ → K) :
    bivariateBinomialPoly L M p = 0 ↔ ∀ i ≤ L, ∀ j ≤ M, p i j = 0 := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · have hcoeff := congr_arg (fun Q : K[X][X] ↦ Q.coeff j) h
    have hj_mem : j ∈ range (M + 1) := mem_range.mpr (Nat.lt_succ_of_le hj)
    simp only [bivariateBinomialPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
      mul_zero, sum_ite_eq, hj_mem, ↓reduceIte, coeff_zero] at hcoeff
    exact (sum_mul_ringChoose_X_eq_zero_iff L (fun i ↦ p i j)).mp hcoeff i hi
  · refine sum_eq_zero fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsum : ∑ i ∈ range (L + 1), C (p i j) * Ring.choose (X : K[X]) i = 0 :=
      (sum_mul_ringChoose_X_eq_zero_iff L (fun i ↦ p i j)).mpr fun i hi ↦ h i hi j hjM
    rw [hsum, C_0, zero_mul]

end FieldBinomialPoly

section ComplexBinomialBounds

open Finset

variable {K : Type*} [RCLike K]

/-- For $z \in K$ in an `RCLike` field and $i \in \mathbb{N}$,
$\left\|\prod_{k=0}^{i-1} (z - k)\right\| \le (\|z\| + i)^i$. -/
lemma norm_prod_sub_natCast_le_pow (z : K) (i : ℕ) :
    ‖∏ k ∈ range i, (z - (k : K))‖ ≤ (‖z‖ + (i : ℝ)) ^ i := by
  rw [norm_prod]
  refine (prod_le_prod₀ (g := fun _ ↦ ‖z‖ + (i : ℝ)) (fun k _ ↦ norm_nonneg _)
    fun k hk ↦ ?_).trans_eq (by simp)
  have hk_le : (k : ℝ) ≤ (i : ℝ) := by exact_mod_cast (mem_range.mp hk).le
  have hnorm : ‖z - (k : K)‖ ≤ ‖z‖ + ‖(k : K)‖ := norm_sub_le z (k : K)
  rw [RCLike.norm_natCast] at hnorm
  linarith

/-- For $z \in K$ and $i \in \mathbb{N}$,
$\left\|\binom{z}{i}\right\| \le \frac{(\|z\| + i)^i}{i!}$. -/
lemma norm_ringChoose_le_pow_div_factorial (z : K) (i : ℕ) :
    ‖Ring.choose z i‖ ≤ (‖z‖ + (i : ℝ)) ^ i / (i.factorial : ℝ) := by
  rw [ringChoose_eq_prod_sub_div_factorial, norm_div, RCLike.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_prod_sub_natCast_le_pow z i) (Nat.cast_nonneg i.factorial)

/-- For $z \in K$ and $i \le L$,
$\left\|\binom{z}{i}\right\| \le \frac{(\|z\| + L)^i}{i!}$. -/
lemma norm_ringChoose_le_add_pow_div_factorial (z : K) {i L : ℕ} (hi : i ≤ L) :
    ‖Ring.choose z i‖ ≤ (‖z‖ + (L : ℝ)) ^ i / (i.factorial : ℝ) := by
  refine (norm_ringChoose_le_pow_div_factorial z i).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg i.factorial))
  have hiL : (i : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hi
  exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg z]) i

/-- **Masser's complex binomial coefficient bound**: for $z \in K$ and $i \le L$,
$\left\|\binom{z}{i}\right\| \le e^L \left(\frac{\|z\| + L}{L}\right)^L$ (with the $L = 0$ case
reducing to $1 \le 1$ via $x^0 = 1$). -/
theorem norm_ringChoose_le_exp_mul_div_pow (z : K) {i L : ℕ} (hi : i ≤ L) :
    ‖Ring.choose z i‖ ≤ Real.exp L * ((‖z‖ + (L : ℝ)) / (L : ℝ)) ^ L := by
  rcases L.eq_zero_or_pos with rfl | hL
  · obtain rfl : i = 0 := by omega
    simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    have h1_le : 1 ≤ (‖z‖ + (L : ℝ)) / (L : ℝ) := by
      rw [le_div_iff₀ hL_pos, one_mul]
      linarith [norm_nonneg z]
    refine (norm_ringChoose_le_add_pow_div_factorial z hi).trans ?_
    rw [show (‖z‖ + (L : ℝ)) ^ i / (i.factorial : ℝ) =
      ((L : ℝ) ^ i / (i.factorial : ℝ)) * ((‖z‖ + (L : ℝ)) / (L : ℝ)) ^ i by
      rw [div_mul_eq_mul_div, ← mul_pow, mul_div_cancel₀ _ hL_pos.ne']]
    exact mul_le_mul (Real.pow_div_factorial_le_exp (L : ℝ) hL_pos.le i)
      (pow_le_pow_right₀ h1_le hi) (by positivity) (Real.exp_nonneg L)

/-- If $\|z\| \le R$ and $i \le L$, then
$\left\|\binom{z}{i}\right\| \le e^L \left(\frac{R}{L} + 1\right)^L$. -/
lemma norm_ringChoose_le_exp_mul_div_add_one_pow {z : K} {R : ℝ} {i L : ℕ}
    (hz : ‖z‖ ≤ R) (hi : i ≤ L) :
    ‖Ring.choose z i‖ ≤ Real.exp L * (R / (L : ℝ) + 1) ^ L := by
  rcases L.eq_zero_or_pos with rfl | hL
  · obtain rfl : i = 0 := by omega
    simp
  · have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
    refine (norm_ringChoose_le_exp_mul_div_pow z hi).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ L) (Real.exp_nonneg L))
    rw [add_div, div_self hL_pos.ne']
    exact add_le_add_left (div_le_div_of_nonneg_right hz hL_pos.le) 1

/-- If $1 \le k$, $0 \le C$, $\|z\| \le k L C$, and $i \le L$, then
$\left\|\binom{z}{i}\right\| \le (k e)^L (C + 1)^L$. -/
lemma norm_ringChoose_le_mul_exp_pow {z : K} {k C : ℝ} {i L : ℕ}
    (hk : 1 ≤ k) (hC : 0 ≤ C) (hz : ‖z‖ ≤ k * (L : ℝ) * C) (hi : i ≤ L) :
    ‖Ring.choose z i‖ ≤ (k * Real.exp 1) ^ L * (C + 1) ^ L := by
  have hdiv : k * (L : ℝ) * C / (L : ℝ) + 1 ≤ k * (C + 1) := by
    rcases L.eq_zero_or_pos with rfl | hL
    · simp only [Nat.cast_zero, mul_zero, zero_mul, div_zero, zero_add]
      nlinarith
    · rw [mul_right_comm k (L : ℝ) C,
        mul_div_cancel_right₀ (k * C) (Nat.cast_ne_zero.mpr hL.ne')]
      linarith
  refine (norm_ringChoose_le_exp_mul_div_add_one_pow hz hi).trans ?_
  rw [show Real.exp L = (Real.exp 1) ^ L by rw [← Real.exp_nat_mul, mul_one],
    show (k * Real.exp 1) ^ L * (C + 1) ^ L = (Real.exp 1) ^ L * (k * (C + 1)) ^ L by
      rw [mul_pow, mul_pow]
      ring]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv L) (by positivity)

end ComplexBinomialBounds

section BinomialBivariateLipschitz

open Finset

variable {K : Type*} [NormedField K]

/-- For $b, b' \in K$, $1 \le B$, $\|b\|, \|b'\| \le B$, and $j \le M$,
$\|b^j - (b')^j\| \le (M + 1) B^M \|b - b'\|$. -/
lemma norm_pow_sub_pow_le_mul_pow {b b' : K} {B : ℝ} (hb : ‖b‖ ≤ B) (hb' : ‖b'‖ ≤ B)
    (hB : 1 ≤ B) {j M : ℕ} (hj : j ≤ M) :
    ‖b ^ j - b' ^ j‖ ≤ (M + 1 : ℝ) * B ^ M * ‖b - b'‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (sum_le_sum (g := fun _ ↦ B ^ M) fun k hk ↦ ?_).trans ?_
  · rw [norm_mul, norm_pow, norm_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hb k)
      (pow_le_pow_left₀ (norm_nonneg _) hb' _) (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hB (by have := mem_range.mp hk; omega)
  · rw [sum_const, card_range, nsmul_eq_mul]
    have hjM : (j : ℝ) ≤ (M : ℝ) + 1 := by
      linarith [show (j : ℝ) ≤ M from Nat.cast_le.mpr hj]
    exact mul_le_mul_of_nonneg_right hjM (by positivity)

/-- For $1 \le \|b\|$, $1 \le \|b'\|$, and $j \le M$,
$\|b^j - (b')^j\| \le (M + 1) \|b\|^M \|b'\|^M \|b - b'\|$. -/
lemma norm_pow_sub_pow_le_of_one_le {b b' : K} (hb : 1 ≤ ‖b‖) (hb' : 1 ≤ ‖b'‖)
    {j M : ℕ} (hj : j ≤ M) :
    ‖b ^ j - b' ^ j‖ ≤ (M + 1 : ℝ) * ‖b‖ ^ M * ‖b'‖ ^ M * ‖b - b'‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  refine (sum_le_sum (g := fun _ ↦ ‖b‖ ^ M * ‖b'‖ ^ M) fun k hk ↦ ?_).trans ?_
  · rw [norm_mul, norm_pow, norm_pow]
    exact mul_le_mul (pow_le_pow_right₀ hb ((mem_range.mp hk).le.trans hj))
      (pow_le_pow_right₀ hb' (by omega)) (by positivity) (by positivity)
  · rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc]
    have hjM : (j : ℝ) ≤ (M : ℝ) + 1 := by
      linarith [show (j : ℝ) ≤ M from Nat.cast_le.mpr hj]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hjM (by positivity))
      (by positivity)

variable [CharZero K]

private lemma norm_double_sum_binomial_mul_le {L M : ℕ} {p : ℕ → ℕ → K} {a : K}
    {q : ℕ → K} {Bp Bbin D : ℝ}
    (hp : ∀ i ≤ L, ∀ j ≤ M, ‖p i j‖ ≤ Bp)
    (ha : ∀ i ≤ L, ‖Ring.choose a i‖ ≤ Bbin)
    (hq : ∀ j ≤ M, ‖q j‖ ≤ D) :
    ‖∑ i ∈ range (L + 1), ∑ j ∈ range (M + 1), p i j * Ring.choose a i * q j‖ ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) * Bp * Bbin * D := by
  have hBp0 : 0 ≤ Bp := (norm_nonneg _).trans (hp 0 (Nat.zero_le L) 0 (Nat.zero_le M))
  have hBbin0 : 0 ≤ Bbin := (norm_nonneg _).trans (ha 0 (Nat.zero_le L))
  have h1 : ∀ i ∈ range (L + 1),
      ‖∑ j ∈ range (M + 1), p i j * Ring.choose a i * q j‖ ≤
        ∑ _j ∈ range (M + 1), Bp * Bbin * D := fun i hi ↦ by
    have hiL : i ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hi)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj ↦ ?_)
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (mul_le_mul (hp i hiL j hjM) (ha i hiL) (norm_nonneg _) hBp0)
      (hq j hjM) (norm_nonneg _) (mul_nonneg hBp0 hBbin0)
  refine (norm_sum_le _ _).trans ((sum_le_sum h1).trans_eq ?_)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- Triangle-inequality upper bound on `evalBinomialBivariate` at $(L, M, p, x, y)$. -/
lemma norm_evalBinomialBivariate_le {L M : ℕ} {p : ℕ → ℕ → K} {x y : K}
    {Bp Bbin BY : ℝ} (hBY1 : 1 ≤ BY)
    (hp : ∀ i ≤ L, ∀ j ≤ M, ‖p i j‖ ≤ Bp)
    (hx : ∀ i ≤ L, ‖Ring.choose x i‖ ≤ Bbin) (hy : ‖y‖ ≤ BY) :
    ‖evalBinomialBivariate L M p x y‖ ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) * Bp * Bbin * BY ^ M := by
  rw [evalBinomialBivariate_def]
  exact norm_double_sum_binomial_mul_le hp hx fun j hj ↦ by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg y) hy j).trans (pow_le_pow_right₀ hBY1 hj)

private lemma norm_evalBinomialBivariate_sub_le_of_pow_sub_le {L M : ℕ} {p : ℕ → ℕ → K}
    {a b b' : K} {Bp Bbin D : ℝ}
    (hp : ∀ i ≤ L, ∀ j ≤ M, ‖p i j‖ ≤ Bp)
    (ha : ∀ i ≤ L, ‖Ring.choose a i‖ ≤ Bbin)
    (hb : ∀ j ≤ M, ‖b ^ j - b' ^ j‖ ≤ D) :
    ‖evalBinomialBivariate L M p a b - evalBinomialBivariate L M p a b'‖ ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) * Bp * Bbin * D := by
  have hsub : evalBinomialBivariate L M p a b - evalBinomialBivariate L M p a b' =
      ∑ i ∈ range (L + 1),
        ∑ j ∈ range (M + 1), p i j * Ring.choose a i * (b ^ j - b' ^ j) := by
    rw [evalBinomialBivariate_def, evalBinomialBivariate_def, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hsub]
  exact norm_double_sum_binomial_mul_le hp ha hb

/-- **Lipschitz difference bound for bivariate binomial-basis polynomials on a bounded disk**:
for `evalBinomialBivariate`,
$\|P(a, b) - P(a, b')\| \le (L + 1)(M + 1)^2 B_p B_{\mathrm{bin}} B_Y^M \|b - b'\|$. -/
theorem norm_evalBinomialBivariate_sub_le_of_norm_le {L M : ℕ} {p : ℕ → ℕ → K}
    {a b b' : K} {Bp Bbin BY : ℝ} (hBY1 : 1 ≤ BY)
    (hp : ∀ i ≤ L, ∀ j ≤ M, ‖p i j‖ ≤ Bp)
    (ha : ∀ i ≤ L, ‖Ring.choose a i‖ ≤ Bbin)
    (hb : ‖b‖ ≤ BY) (hb' : ‖b'‖ ≤ BY) :
    ‖evalBinomialBivariate L M p a b - evalBinomialBivariate L M p a b'‖ ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) ^ 2 * Bp * Bbin * BY ^ M * ‖b - b'‖ :=
  (norm_evalBinomialBivariate_sub_le_of_pow_sub_le hp ha
    fun _ hj ↦ norm_pow_sub_pow_le_mul_pow hb hb' hBY1 hj).trans_eq (by ring)

/-- **Lipschitz difference bound for bivariate binomial-basis polynomials**: for $1 \le \|b\|,
\|b'\|$ and `evalBinomialBivariate`,
$\|P(a, b) - P(a, b')\| \le (L + 1)(M + 1)^2 B_p B_{\mathrm{bin}} \|b\|^M \|b'\|^M \|b - b'\|$. -/
theorem norm_evalBinomialBivariate_sub_le_of_one_le {L M : ℕ} {p : ℕ → ℕ → K} {a b b' : K}
    {Bp Bbin : ℝ} (hp : ∀ i ≤ L, ∀ j ≤ M, ‖p i j‖ ≤ Bp)
    (ha : ∀ i ≤ L, ‖Ring.choose a i‖ ≤ Bbin) (hb : 1 ≤ ‖b‖) (hb' : 1 ≤ ‖b'‖) :
    ‖evalBinomialBivariate L M p a b - evalBinomialBivariate L M p a b'‖ ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) ^ 2 * Bp * Bbin *
        ‖b‖ ^ M * ‖b'‖ ^ M * ‖b - b'‖ :=
  (norm_evalBinomialBivariate_sub_le_of_pow_sub_le hp ha
    fun _ hj ↦ norm_pow_sub_pow_le_of_one_le hb hb' hj).trans_eq (by ring)

/-- For real coefficients $|p_{i, j}| \le B_p$, $|\binom{a}{i}| \le B_{\mathrm{bin}}$, and
$1 \le b, b'$, `evalBinomialBivariate` satisfies
$|P(a, b) - P(a, b')| \le (L + 1)(M + 1)^2 B_p B_{\mathrm{bin}} b^M (b')^M |b - b'|$. -/
lemma abs_evalBinomialBivariate_sub_le_of_one_le {L M : ℕ} {p : ℕ → ℕ → ℝ}
    {a b b' : ℝ} {Bp Bbin : ℝ}
    (hp : ∀ i ≤ L, ∀ j ≤ M, |p i j| ≤ Bp) (ha : ∀ i ≤ L, |Ring.choose a i| ≤ Bbin)
    (hb : 1 ≤ b) (hb' : 1 ≤ b') :
    |evalBinomialBivariate L M p a b - evalBinomialBivariate L M p a b'| ≤
      ((L : ℝ) + 1) * ((M : ℝ) + 1) ^ 2 * Bp * Bbin * b ^ M * b' ^ M * |b - b'| := by
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hb'0 : 0 ≤ b' := zero_le_one.trans hb'
  have h := norm_evalBinomialBivariate_sub_le_of_one_le (K := ℝ)
    (fun i hi j hj ↦ by simpa using hp i hi j hj) (fun i hi ↦ by simpa using ha i hi)
    (by rwa [Real.norm_of_nonneg hb0]) (by rwa [Real.norm_of_nonneg hb'0])
  simpa only [Real.norm_eq_abs, abs_of_nonneg hb0, abs_of_nonneg hb'0] using h

end BinomialBivariateLipschitz

end PaperLib.NumberTheory.Transcendental
