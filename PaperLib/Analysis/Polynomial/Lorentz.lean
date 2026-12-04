/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Bernstein

import PaperLib.Analysis.Polynomial.Bernstein
import PaperLib.Analysis.Polynomial.Markov
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Lorentz's Derivative Inequality for Nonnegative Bernstein Polynomials

Pointwise $r$-th derivative bounds with $\sqrt{u(1 - u)}$ boundary weights and $O(n^{r/2})$ degree
growth for real polynomials with nonnegative Bernstein coefficients on $[0, 1]$
(`PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_le`,
`PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_rpow_le`), forward-difference formulas
for iterated Bernstein derivatives
(`PaperLib.Analysis.Polynomial.iterate_derivative_sum_bernsteinPolynomial`), and monomial /
Chebyshev sharpness witnesses. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Analysis.Polynomial.lorentzBernsteinConst`: explicit positive constant `C_r > 0`
  for Lorentz's derivative inequality of order `r`.

## Main results

- `PaperLib.Analysis.Polynomial.derivative_sum_bernsteinPolynomial_succ`,
  `PaperLib.Analysis.Polynomial.iterate_derivative_sum_bernsteinPolynomial`
- `PaperLib.Analysis.Polynomial.lorentzBernsteinConst_pos`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_le_const`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_le`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_rpow_le_const`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_rpow_le`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_zero_le`,
  `PaperLib.Analysis.Polynomial.lorentz_bernstein_nonneg_deriv_one_le`
- `PaperLib.Analysis.Polynomial.lorentz_bernstein_witness_monomial`,
  `PaperLib.Analysis.Polynomial.not_forall_deriv_le_sqrt_without_nonneg`

## References

- G. G. Lorentz, *The degree of approximation by polynomials with positive coefficients*,
  Math. Ann. **151** (1963), 239–251.
- R. A. DeVore and G. G. Lorentz, *Constructive Approximation*, Grundlehren der mathematischen
  Wissenschaften **303**, Springer-Verlag, Berlin, 1993, `doi:10.1007/978-3-662-02888-9`.
- J. Bustamante, *Bernstein Operators and Their Properties*, Springer International Publishing,
  Cham, 2017, `doi:10.1007/978-3-319-55402-0`.
- B. Bajšanski and R. Bojanić, *A note on approximation by Bernstein polynomials*, Bull. Amer. Math.
  Soc. **70** (1964), no. 5, 675–677, `doi:10.1090/s0002-9904-1964-11156-3`.
- G. T. Cargo and O. Shisha, *The Bernstein form of a polynomial*, J. Res. Nat. Bur. Standards
  Sect. B **70B** (1966), no. 1, 79, `doi:10.6028/jres.070b.005`.
- Z. Ditzian, *Multivariate Bernstein and Markov inequalities*, J. Approx. Theory **70** (1992),
  no. 3, 273–283, `doi:10.1016/0021-9045(92)90061-r`.

## Tags

Bernstein polynomial, Lorentz inequality, Markov inequality, weighted derivative bound
-/

public section

open Polynomial

namespace PaperLib.Analysis.Polynomial

section ForwardDifference

/-- Single-step differentiation of a Bernstein linear combination of degree `n + 1`:
`derivative (∑ k ∈ range (n + 2), C (c k) * bernsteinPolynomial R (n + 1) k)` equals
`(n + 1) * ∑ k ∈ range (n + 1), C (c (k + 1) - c k) * bernsteinPolynomial R n k`. -/
theorem derivative_sum_bernsteinPolynomial_succ {R : Type*} [CommRing R] (n : ℕ) (c : ℕ → R) :
    (∑ k ∈ Finset.range (n + 2), C (c k) * bernsteinPolynomial R (n + 1) k).derivative =
      ((n + 1 : ℕ) : R[X]) *
        ∑ k ∈ Finset.range (n + 1), C (c (k + 1) - c k) * bernsteinPolynomial R n k := by
  rw [derivative_sum]
  have hterm : ∀ k : ℕ, (C (c k) * bernsteinPolynomial R (n + 1) k).derivative =
      ((n + 1 : ℕ) : R[X]) * (C (c k) * bernsteinInt R n ((k : ℤ) - 1) -
        C (c k) * bernsteinInt R n (k : ℤ)) := fun k ↦ by
    rw [derivative_C_mul, ← bernsteinInt_natCast R (n + 1) k, derivative_bernsteinInt]
    simp only [Nat.add_sub_cancel]; ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]; congr 1
  have h1 : ∑ k ∈ Finset.range (n + 2), C (c k) * bernsteinInt R n ((k : ℤ) - 1) =
      ∑ k ∈ Finset.range (n + 1), C (c (k + 1)) * bernsteinPolynomial R n k := by
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_sub,
      bernsteinInt_of_neg R n (by omega : (-1 : ℤ) < 0), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_sub_cancel_right]
  have h2 : ∑ k ∈ Finset.range (n + 2), C (c k) * bernsteinInt R n (k : ℤ) =
      ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial R n k := by
    rw [Finset.sum_range_succ,
      bernsteinInt_of_gt R (by omega : (n : ℤ) < ((n + 1 : ℕ) : ℤ)), mul_zero, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [bernsteinInt_natCast]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← sub_mul, C_sub]

/-- Exact `r`-th derivative of a Bernstein linear combination for `r ≤ n` in terms of `r`-th
forward differences of the coefficients. -/
theorem iterate_derivative_sum_bernsteinPolynomial {R : Type*} [CommRing R] {r n : ℕ}
    (hrn : r ≤ n) (c : ℕ → R) :
    derivative^[r] (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial R n k) =
      (n.descFactorial r : R[X]) * ∑ k ∈ Finset.range (n - r + 1),
        C (∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * c (k + j)) *
          bernsteinPolynomial R (n - r) k := by
  induction r generalizing n c with
  | zero => simp
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply, derivative_sum_bernsteinPolynomial_succ,
      iterate_derivative_natCast_mul, ih (by omega : r ≤ m) (fun k ↦ c (k + 1) - c k),
      ← mul_assoc, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.succ_sub_succ_eq_sub]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 2
    have hsplit : ∑ j ∈ Finset.range (r + 1),
          (-1 : R) ^ (r - j) * (r.choose j : R) * (c (k + j + 1) - c (k + j)) =
        (∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * c (k + (j + 1))) -
          ∑ j ∈ Finset.range (r + 1), (-1 : R) ^ (r - j) * (r.choose j : R) * c (k + j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_sub, add_assoc]
    rw [hsplit, Finset.sum_range_succ'
        (fun j ↦ (-1 : R) ^ (r + 1 - j) * ((r + 1).choose j : R) * c (k + j)),
      Finset.sum_range_succ
        (fun i ↦ (-1 : R) ^ (r + 1 - (i + 1)) * ((r + 1).choose (i + 1) : R) * c (k + (i + 1))),
      Finset.sum_range_succ (fun j ↦ (-1 : R) ^ (r - j) * (r.choose j : R) * c (k + (j + 1))),
      Finset.sum_range_succ' (fun j ↦ (-1 : R) ^ (r - j) * (r.choose j : R) * c (k + j))]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.add_zero, Nat.sub_self, pow_zero,
      one_mul, Nat.choose_self, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    have hmid : ∑ i ∈ Finset.range r,
          (-1 : R) ^ (r - i) * ((r + 1).choose (i + 1) : R) * c (k + (i + 1)) =
        (∑ i ∈ Finset.range r, (-1 : R) ^ (r - i) * (r.choose i : R) * c (k + (i + 1))) -
          ∑ i ∈ Finset.range r,
            (-1 : R) ^ (r - (i + 1)) * (r.choose (i + 1) : R) * c (k + (i + 1)) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir := Finset.mem_range.mp hi
      rw [Nat.choose_succ_succ, Nat.cast_add, show r - i = (r - (i + 1)) + 1 by omega, pow_succ]
      ring
    rw [hmid, pow_succ]; ring

end ForwardDifference

section SmallDegreeMarkov

private lemma natDegree_bernsteinPolynomial_le {R : Type*} [CommRing R] (n k : ℕ) :
    (bernsteinPolynomial R n k).natDegree ≤ n := by
  by_cases hkn : k ≤ n
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose k : R[X]) * X ^ k).natDegree ≤ k := natDegree_mul_le.trans (by
      have := natDegree_natCast (R := R) (n.choose k); have := natDegree_X_pow_le (R := R) k; omega)
    have h1X : (1 - X : R[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans
      (max_le (natDegree_one.le.trans (Nat.zero_le 1)) natDegree_X_le)
    have h2 : ((1 - X : R[X]) ^ (n - k)).natDegree ≤ n - k :=
      natDegree_pow_le.trans ((Nat.mul_le_mul_left (n - k) h1X).trans (by omega))
    exact natDegree_mul_le.trans (by omega)
  · rw [bernsteinPolynomial.eq_zero_of_lt R (Nat.lt_of_not_ge hkn), natDegree_zero]; omega

private lemma coeff_sum_bernsteinPolynomial_eq_zero_of_gt {R : Type*} [CommRing R] {n m : ℕ}
    (hm : n < m) (c : ℕ → R) :
    (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial R n k).coeff m = 0 :=
  coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ((natDegree_sum_le _ _).trans (Finset.sup_le
    fun k _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_bernsteinPolynomial_le n k))) hm)

private lemma abs_eval_iterate_derivative_le_two_mul_sq_pow_Icc {p : ℝ[X]} {n : ℕ}
    (hdeg : ∀ j > n, p.coeff j = 0) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |p.eval u| ≤ M)
    (r : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |(derivative^[r] p).eval u| ≤ (2 * (n : ℝ) ^ 2) ^ r * M := by
  induction r generalizing p M with
  | zero => simpa using hbnd u hu
  | succ r ih =>
    rw [Function.iterate_succ_apply]; exact (ih (fun j hj ↦ by
      rw [coeff_derivative, hdeg (j + 1) (by omega), zero_mul]) (fun v hv ↦ by
      simpa [sub_zero, div_one] using
        abs_eval_derivative_le_two_mul_sq_div_sub_mul hdeg zero_lt_one hbnd hv)).trans_eq (by ring)

end SmallDegreeMarkov

section InteriorBulk

private def lorentzWeight4 : Fin 4 → ℕ := ![1, 2, 2, 1]

private def lorentzDeg4 (d : Fin 4 →₀ ℕ) : ℕ := d 0 + 2 * d 1 + 2 * d 2 + d 3

private lemma lorentzDeg4_add (d₁ d₂ : Fin 4 →₀ ℕ) :
    lorentzDeg4 (d₁ + d₂) = lorentzDeg4 d₁ + lorentzDeg4 d₂ := by
  simp only [lorentzDeg4, Finsupp.add_apply]; omega

private lemma lorentzDeg4_single_one (i : Fin 4) :
    lorentzDeg4 (Finsupp.single i 1) = lorentzWeight4 i := by
  fin_cases i <;> simp [lorentzDeg4, lorentzWeight4]

private noncomputable def lorentzPoly : ℕ → MvPolynomial (Fin 4) ℝ
  | 0 => 1
  | r + 1 =>
    let P := lorentzPoly r
    (MvPolynomial.X 0 - MvPolynomial.C (r : ℝ) * MvPolynomial.X 3) * P -
      MvPolynomial.X 1 * MvPolynomial.pderiv 0 P + MvPolynomial.X 3 *
        (MvPolynomial.X 1 * MvPolynomial.pderiv 1 P + MvPolynomial.X 2 * MvPolynomial.pderiv 2 P) -
      MvPolynomial.C (2 : ℝ) * MvPolynomial.X 2 * MvPolynomial.pderiv 3 P

private lemma mem_support_add_or {p q : MvPolynomial (Fin 4) ℝ} {d : Fin 4 →₀ ℕ}
    (hd : d ∈ (p + q).support) : d ∈ p.support ∨ d ∈ q.support := by
  classical exact Finset.mem_union.mp (Finsupp.support_add hd)

private lemma mem_support_sub_or {p q : MvPolynomial (Fin 4) ℝ} {d : Fin 4 →₀ ℕ}
    (hd : d ∈ (p - q).support) : d ∈ p.support ∨ d ∈ q.support := by
  classical exact Finset.mem_union.mp (Finsupp.support_sub hd)

private lemma weight_le_add_of_mem_support_mul {p q : MvPolynomial (Fin 4) ℝ} {a b : ℕ}
    (hp : ∀ d ∈ p.support, lorentzDeg4 d ≤ a) (hq : ∀ d ∈ q.support, lorentzDeg4 d ≤ b) :
    ∀ d ∈ (p * q).support, lorentzDeg4 d ≤ a + b := fun d hd ↦ by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  rw [← Finset.mem_antidiagonal.mp hmem, lorentzDeg4_add]
  exact Nat.add_le_add (hp d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
    (hq d₂ (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))

private lemma weight_X_le (i : Fin 4) : ∀ d ∈ (MvPolynomial.X i : MvPolynomial (Fin 4) ℝ).support,
    lorentzDeg4 d ≤ lorentzWeight4 i := fun d hd ↦ by
  rw [MvPolynomial.X, MvPolynomial.support_monomial] at hd
  split_ifs at hd with h0; · simp at hd
  rw [Finset.mem_singleton.mp hd, lorentzDeg4_single_one]

private lemma weight_C_le (c : ℝ) : ∀ d ∈ (MvPolynomial.C c : MvPolynomial (Fin 4) ℝ).support,
    lorentzDeg4 d ≤ 0 := fun d hd ↦ by
  rw [MvPolynomial.C_apply, MvPolynomial.support_monomial] at hd
  split_ifs at hd with h0; · simp at hd
  rw [Finset.mem_singleton.mp hd]; simp [lorentzDeg4]

private lemma weight_mul_pderiv_le {p q : MvPolynomial (Fin 4) ℝ} {r a : ℕ} (i : Fin 4)
    (hq : ∀ d ∈ q.support, lorentzDeg4 d ≤ a) (hp : ∀ d ∈ p.support, lorentzDeg4 d ≤ r)
    (ha : a ≤ lorentzWeight4 i + 1) :
    ∀ d ∈ (q * MvPolynomial.pderiv i p).support, lorentzDeg4 d ≤ r + 1 := fun d hd ↦ by
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  obtain ⟨⟨d₁, d₂⟩, hmem, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  have hd₁ := hq d₁ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have hd₂_nz := right_ne_zero_of_mul hne; rw [MvPolynomial.coeff_pderiv] at hd₂_nz
  have hd₂ := hp (d₂ + Finsupp.single i 1)
    (MvPolynomial.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hd₂_nz)
  rw [lorentzDeg4_add, lorentzDeg4_single_one] at hd₂
  have heq : d₁ + d₂ = d := Finset.mem_antidiagonal.mp hmem; rw [← heq, lorentzDeg4_add]; omega

private lemma lorentzPoly_weight_le (r : ℕ) :
    ∀ d ∈ (lorentzPoly r).support, lorentzDeg4 d ≤ r := by
  induction r with
  | zero =>
    intro d hd; change d ∈ (1 : MvPolynomial (Fin 4) ℝ).support at hd
    rw [← MvPolynomial.C_1] at hd; exact weight_C_le 1 d hd
  | succ r ih =>
    have h_lin : ∀ d ∈ (MvPolynomial.X 0 - MvPolynomial.C (r : ℝ) * MvPolynomial.X 3 :
        MvPolynomial (Fin 4) ℝ).support, lorentzDeg4 d ≤ 1 := fun d hd ↦
      (mem_support_sub_or hd).elim (weight_X_le 0 d)
        (weight_le_add_of_mem_support_mul (weight_C_le _) (weight_X_le 3) d)
    have ht1 : ∀ d ∈ ((MvPolynomial.X 0 - MvPolynomial.C (r : ℝ) * MvPolynomial.X 3) *
        lorentzPoly r).support, lorentzDeg4 d ≤ r + 1 := fun d hd ↦
      (weight_le_add_of_mem_support_mul h_lin ih d hd).trans_eq (Nat.add_comm 1 r)
    have ht2 := weight_mul_pderiv_le 0 (weight_X_le 1) ih (by decide)
    have ht3a := weight_mul_pderiv_le 1
      (weight_le_add_of_mem_support_mul (weight_X_le 3) (weight_X_le 1)) ih (by decide)
    have ht3b := weight_mul_pderiv_le 2
      (weight_le_add_of_mem_support_mul (weight_X_le 3) (weight_X_le 2)) ih (by decide)
    have ht4 := weight_mul_pderiv_le 3
      (weight_le_add_of_mem_support_mul (weight_C_le 2) (weight_X_le 2)) ih (by decide)
    intro d hd; rw [show lorentzPoly (r + 1) =
      (MvPolynomial.X 0 - MvPolynomial.C (r : ℝ) * MvPolynomial.X 3) * lorentzPoly r -
        MvPolynomial.X 1 * MvPolynomial.pderiv 0 (lorentzPoly r) +
        (MvPolynomial.X 3 * MvPolynomial.X 1 * MvPolynomial.pderiv 1 (lorentzPoly r) +
          MvPolynomial.X 3 * MvPolynomial.X 2 * MvPolynomial.pderiv 2 (lorentzPoly r)) -
        MvPolynomial.C (2 : ℝ) * MvPolynomial.X 2 * MvPolynomial.pderiv 3 (lorentzPoly r) by
      dsimp [lorentzPoly]; ring] at hd
    exact (mem_support_sub_or hd).elim (fun hA ↦ (mem_support_add_or hA).elim
      (fun hB ↦ (mem_support_sub_or hB).elim (ht1 d) (ht2 d))
      (fun h3 ↦ (mem_support_add_or h3).elim (ht3a d) (ht3b d))) (ht4 d)

private noncomputable def lorentzTuple (n k : ℕ) (u : ℝ) : Fin 4 → ℝ :=
  ![(k : ℝ) - (n : ℝ) * u, (n : ℝ) * u * (1 - u), u * (1 - u), 1 - 2 * u]

private lemma bernstein_mul_derivative_eq (n k : ℕ) :
    (X * (1 - X) : ℝ[X]) * (bernsteinPolynomial ℝ n k).derivative =
      (C (k : ℝ) - C (n : ℝ) * X) * bernsteinPolynomial ℝ n k := by
  by_cases hkn : k ≤ n
  · rcases k with _ | m
    · rw [bernsteinPolynomial.derivative_zero]; rcases n with _ | d; · simp [bernsteinPolynomial]
      simp only [bernsteinPolynomial, Nat.choose_zero_right, Nat.cast_zero, C_0, zero_sub,
        Nat.add_sub_cancel, Nat.sub_zero, pow_zero, mul_one, Nat.cast_succ, C_add, C_1,
        C_eq_natCast]; rw [pow_succ' (1 - X : ℝ[X]) d]; ring
    · rw [bernsteinPolynomial.derivative_succ]; rcases n with _ | d; · omega
      rw [Nat.add_sub_cancel, mul_sub (((d + 1 : ℕ) : ℝ[X])), mul_sub (X * (1 - X) : ℝ[X])]
      have h1 : (X * (1 - X) : ℝ[X]) * (((d + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ d m) =
          (1 - X) * (((m + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (d + 1) (m + 1)) := by
        have hx := mul_X_bernsteinPolynomial ℝ d m; push_cast at hx ⊢
        linear_combination (1 - X) * hx
      have h2 : (X * (1 - X) : ℝ[X]) * (((d + 1 : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ d (m + 1)) =
          X * (((d - m : ℕ) : ℝ[X]) * bernsteinPolynomial ℝ (d + 1) (m + 1)) := by
        by_cases hmd : m + 1 ≤ d
        · have hx := mul_one_sub_bernsteinPolynomial ℝ hmd
          rw [Nat.succ_sub_succ d m] at hx; push_cast at hx ⊢; linear_combination X * hx
        · obtain rfl : m = d := by omega
          simp [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self m)]
      have hcast : ((d - m : ℕ) : ℝ[X]) = (d : ℝ[X]) - (m : ℝ[X]) := by
        exact_mod_cast Nat.cast_sub (R := ℝ[X]) (by omega : m ≤ d)
      rw [h1, h2, hcast]; simp only [Nat.cast_add, Nat.cast_one, C_add, C_1, C_eq_natCast]; ring
  · rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_of_not_ge hkn)]; simp

private lemma hasDerivAt_mvPolynomial_eval {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) {g : σ → ℝ → ℝ} {g' : σ → ℝ} {u : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (g' i) u) :
    HasDerivAt (fun t ↦ MvPolynomial.eval (fun i ↦ g i t) P)
      (∑ i : σ, MvPolynomial.eval (fun j ↦ g j u) (MvPolynomial.pderiv i P) * g' i) u := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp_rw [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const u a
  | add p q hp hq => simp only [map_add, add_mul, Finset.sum_add_distrib]; exact hp.add hq
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.eval_X]; refine (hp.mul (hg j)).congr_deriv ?_
    have hpderiv : ∀ i : σ,
        MvPolynomial.eval (fun k ↦ g k u) (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * g' i =
          MvPolynomial.eval (fun k ↦ g k u) (MvPolynomial.pderiv i p) * g' i * g j u +
            if i = j then MvPolynomial.eval (fun k ↦ g k u) p * g' j else 0 := fun i ↦ by
      rw [Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, smul_eq_mul, map_add, map_mul,
        map_mul, MvPolynomial.eval_X, add_mul, add_comm]; congr 1; · ring
      by_cases hij : i = j
      · subst hij; rw [Pi.single_eq_same, ite_eq_left rfl, map_one, mul_one]
      · rw [Pi.single_eq_of_ne (Ne.symm hij), ite_eq_right hij, map_zero, mul_zero, zero_mul]
    simp_rw [hpderiv]; rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_ite_eq' Finset.univ j,
      ite_eq_left (Finset.mem_univ j)]

private lemma hasDerivAt_quad_one_sub (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * u) u := by
  have h : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 * (1 - u) + u * (0 - 1)) u :=
    (hasDerivAt_id u).mul ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u))
  exact h.congr_deriv (by ring)

private lemma weight_pow_mul_iterate_derivative_bernstein (r n k : ℕ) (u : ℝ) :
    (u * (1 - u)) ^ r * (derivative^[r] (bernsteinPolynomial ℝ n k)).eval u =
      MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r) *
        (bernsteinPolynomial ℝ n k).eval u := by
  induction r generalizing u with
  | zero => simp [lorentzPoly]
  | succ r ih =>
    let q := derivative^[r] (bernsteinPolynomial ℝ n k); let b := bernsteinPolynomial ℝ n k
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ (t * (1 - t)) ^ r * q.eval t)
        ((r : ℝ) * (u * (1 - u)) ^ (r - 1) * (1 - 2 * u) * q.eval u +
          (u * (1 - u)) ^ r * q.derivative.eval u) u :=
      ((hasDerivAt_quad_one_sub u).pow r).mul (q.hasDerivAt u)
    let g : Fin 4 → ℝ → ℝ := fun i t ↦ lorentzTuple n k t i
    let g' : Fin 4 → ℝ := ![-(n : ℝ), (n : ℝ) * (1 - 2 * u), 1 - 2 * u, -2]
    have hg : ∀ i : Fin 4, HasDerivAt (g i) (g' i) u := fun i ↦ by
      fin_cases i
      · dsimp [g, g', lorentzTuple]
        exact (((hasDerivAt_const u (k : ℝ)).sub ((hasDerivAt_id u).const_mul (n : ℝ))) :
          HasDerivAt (fun t : ℝ ↦ (k : ℝ) - (n : ℝ) * t) (0 - (n : ℝ) * 1) u).congr_deriv (by ring)
      · dsimp [g, g', lorentzTuple]
        simpa only [mul_assoc] using (hasDerivAt_quad_one_sub u).const_mul (n : ℝ)
      · exact hasDerivAt_quad_one_sub u
      · dsimp [g, g', lorentzTuple]
        exact (((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))) :
          HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (0 - (2 : ℝ) * 1) u).congr_deriv (by ring)
    have hd_rhs := (hasDerivAt_mvPolynomial_eval (lorentzPoly r) hg).mul (b.hasDerivAt u)
    rw [_root_.funext ih] at hd_lhs
    have hmul_u := congrArg (fun z ↦ (u * (1 - u)) * z) (hd_lhs.unique hd_rhs)
    have hpow_r : (u * (1 - u)) * ((r : ℝ) * (u * (1 - u)) ^ (r - 1) * (1 - 2 * u) * q.eval u) =
        (r : ℝ) * (1 - 2 * u) * ((u * (1 - u)) ^ r * q.eval u) := by
      rcases r with _ | m; · simp
      simp only [Nat.add_sub_cancel]; rw [pow_succ' (u * (1 - u)) m]; ring
    have hpow_r1 : (u * (1 - u)) * ((u * (1 - u)) ^ r * q.derivative.eval u) =
        (u * (1 - u)) ^ (r + 1) * (derivative^[r + 1] b).eval u := by
      rw [Function.iterate_succ_apply' derivative r b, pow_succ' (u * (1 - u)) r]; ring
    have hb_deriv : (u * (1 - u)) * b.derivative.eval u = ((k : ℝ) - (n : ℝ) * u) * b.eval u := by
      simpa [b, eval_mul, eval_sub, eval_C, eval_X] using
        congrArg (eval u) (bernstein_mul_derivative_eq n k)
    have hlhs_simp : (u * (1 - u)) * ((r : ℝ) * (u * (1 - u)) ^ (r - 1) * (1 - 2 * u) * q.eval u +
          (u * (1 - u)) ^ r * q.derivative.eval u) = (r : ℝ) * (1 - 2 * u) *
          (MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r) * b.eval u) +
          (u * (1 - u)) ^ (r + 1) * (derivative^[r + 1] b).eval u := by
      rw [mul_add, hpow_r, ih u, hpow_r1]
    have hrhs_simp : (u * (1 - u)) * ((∑ i : Fin 4, MvPolynomial.eval (fun j ↦ g j u)
            (MvPolynomial.pderiv i (lorentzPoly r)) * g' i) * b.eval u +
          MvPolynomial.eval (fun i ↦ g i u) (lorentzPoly r) * b.derivative.eval u) =
        (u * (1 - u)) * (∑ i : Fin 4, MvPolynomial.eval (lorentzTuple n k u)
          (MvPolynomial.pderiv i (lorentzPoly r)) * g' i) * b.eval u +
          MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r) *
            (((k : ℝ) - (n : ℝ) * u) * b.eval u) := by
      dsimp only [g]; rw [mul_add, ← mul_assoc, ← mul_assoc (u * (1 - u)),
        mul_comm (u * (1 - u)) (MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r)),
        mul_assoc (MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r)), hb_deriv]
    rw [hlhs_simp, hrhs_simp, Fin.sum_univ_four] at hmul_u; dsimp only [lorentzPoly]
    simp only [map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]
    dsimp only [lorentzTuple, g', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hmul_u ⊢; linarith

private noncomputable def lorentzPolyCoeffSum (r : ℕ) : ℝ :=
  ∑ d ∈ (lorentzPoly r).support, |(lorentzPoly r).coeff d|

private lemma pow_le_one_add_pow {s : ℝ} (hs : 0 ≤ s) {a r : ℕ} (har : a ≤ r) :
    s ^ a ≤ 1 + s ^ r :=
  (le_total s 1).elim (fun hs1 ↦ by linarith [pow_le_one₀ (n := a) hs hs1, pow_nonneg hs r])
    fun hs1 ↦ by linarith [pow_le_pow_right₀ hs1 har]

private lemma abs_eval_lorentzPoly_le (r n k : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hn : 1 ≤ n) (hX : 4 ≤ (n : ℝ) * u * (1 - u)) :
    |MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r)| ≤
      lorentzPolyCoeffSum r * (Real.sqrt ((n : ℝ) * u * (1 - u))) ^ r *
        (1 + (|(k : ℝ) - (n : ℝ) * u| / Real.sqrt ((n : ℝ) * u * (1 - u))) ^ r) := by
  set Xv := (n : ℝ) * u * (1 - u); set sX := Real.sqrt Xv; have hXv_pos : 0 < Xv := by linarith
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hXv_pos
  have hsX_sq : sX ^ 2 = Xv := Real.sq_sqrt hXv_pos.le
  have hsX_one : 1 ≤ sX := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
  have hZ_nn : 0 ≤ u * (1 - u) := mul_nonneg hu.1 (sub_nonneg.mpr hu.2)
  have hZ_le_Xv : u * (1 - u) ≤ Xv := by have : (1 : ℝ) ≤ n := by exact_mod_cast hn
                                         dsimp [Xv]; nlinarith
  have hY_le : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [MvPolynomial.eval_eq]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [lorentzPolyCoeffSum, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_le_sum fun d hd ↦ ?_
  have hw : d 0 + 2 * d 1 + 2 * d 2 + d 3 ≤ r := lorentzPoly_weight_le r d hd
  rw [abs_mul, Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, pow_zero], Fin.prod_univ_four]
  simp only [abs_mul, abs_pow]
  dsimp only [lorentzTuple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [abs_of_pos hXv_pos, abs_of_nonneg hZ_nn]; set T := |(k : ℝ) - (n : ℝ) * u|
  have hT_eq : T ^ d 0 = (T / sX) ^ d 0 * sX ^ d 0 := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hsX_pos.ne')]
  have hX_eq : Xv ^ d 1 = sX ^ (2 * d 1) := by rw [pow_mul, hsX_sq]
  have hZ_le : (u * (1 - u)) ^ d 2 ≤ sX ^ (2 * d 2) := by
    rw [pow_mul, hsX_sq]; exact pow_le_pow_left₀ hZ_nn hZ_le_Xv (d 2)
  have hY_pow : |1 - 2 * u| ^ d 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hY_le
  have hsX_pow : sX ^ (d 0 + 2 * d 1 + 2 * d 2) ≤ sX ^ r := pow_le_pow_right₀ hsX_one (by omega)
  have hTs_pow : (T / sX) ^ d 0 ≤ 1 + (T / sX) ^ r :=
    pow_le_one_add_pow (div_nonneg (abs_nonneg _) hsX_pos.le) (by omega)
  have hcomb : T ^ d 0 * Xv ^ d 1 * (u * (1 - u)) ^ d 2 * |1 - 2 * u| ^ d 3 ≤
      sX ^ r * (1 + (T / sX) ^ r) := by
    calc T ^ d 0 * Xv ^ d 1 * (u * (1 - u)) ^ d 2 * |1 - 2 * u| ^ d 3
        ≤ T ^ d 0 * Xv ^ d 1 * sX ^ (2 * d 2) * 1 := by gcongr
      _ = (T / sX) ^ d 0 * sX ^ (d 0 + 2 * d 1 + 2 * d 2) := by
          rw [hT_eq, hX_eq, pow_add, pow_add]; ring
      _ ≤ (1 + (T / sX) ^ r) * sX ^ r := by gcongr
      _ = sX ^ r * (1 + (T / sX) ^ r) := mul_comm _ _
  exact (mul_le_mul_of_nonneg_left hcomb (abs_nonneg _)).trans_eq (by ring)

private lemma delta_collar_bounds {n : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hn : 1 ≤ n)
    (hX : 4 ≤ (n : ℝ) * u * (1 - u)) :
    0 < u ∧ 0 < 1 - u ∧ Real.sqrt (u * (1 - u) / (n : ℝ)) / 2 =
        Real.sqrt ((n : ℝ) * u * (1 - u)) / (2 * (n : ℝ)) ∧
      4 * (Real.sqrt (u * (1 - u) / (n : ℝ)) / 2) ≤ u ∧
      4 * (Real.sqrt (u * (1 - u) / (n : ℝ)) / 2) ≤ 1 - u := by
  have hn_pos : (0 : ℝ) < n := by positivity
  set Xv := (n : ℝ) * u * (1 - u); set sX := Real.sqrt Xv; have hXv_pos : 0 < Xv := by linarith
  have hsX_ge_two : 2 ≤ sX := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by linarith)
  have hu_pos : 0 < u := by
    by_contra! hu0; have : Xv = 0 := by dsimp [Xv]; rw [le_antisymm hu0 hu.1]; ring
    linarith
  have hu1_pos : 0 < 1 - u := by
    by_contra! hu1; have : Xv = 0 := by dsimp [Xv]; rw [show u = 1 by linarith [hu.2]]; ring
    linarith
  set δ := Real.sqrt (u * (1 - u) / (n : ℝ)) / 2
  have hδ_eq : δ = sX / (2 * (n : ℝ)) := by
    dsimp [δ, sX, Xv]; rw [show u * (1 - u) / (n : ℝ) =
      ((n : ℝ) * u * (1 - u)) / (n : ℝ) ^ 2 by field_simp, Real.sqrt_div hXv_pos.le,
      Real.sqrt_sq hn_pos.le]; ring
  have hsq : 4 * sX ≤ 2 * Xv := by rw [← Real.mul_self_sqrt hXv_pos.le]; nlinarith [hsX_ge_two]
  have h1 : 4 * δ * (2 * (n : ℝ)) = 4 * sX := by rw [hδ_eq]; field_simp
  refine ⟨hu_pos, hu1_pos, hδ_eq, ?_, ?_⟩
  · have : 2 * Xv ≤ 2 * (n : ℝ) * u := by dsimp [Xv]; nlinarith [hu.2, mul_nonneg hn_pos.le hu.1]
    nlinarith
  · have : 2 * Xv ≤ 2 * (n : ℝ) * (1 - u) := by
      dsimp [Xv]; nlinarith [hu.1, mul_nonneg hn_pos.le (sub_nonneg.mpr hu.2)]
    nlinarith

private lemma bernstein_right_tail_exp_le {n k : ℕ} (hkn : k ≤ n) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hn : 1 ≤ n) (hX : 4 ≤ (n : ℝ) * u * (1 - u))
    (hk : (n : ℝ) * u + 2 * Real.sqrt ((n : ℝ) * u * (1 - u)) ≤ (k : ℝ)) :
    (bernsteinPolynomial ℝ n k).eval u *
        Real.exp (((k : ℝ) - (n : ℝ) * u) / (5 * Real.sqrt ((n : ℝ) * u * (1 - u)))) ≤
      (bernsteinPolynomial ℝ n k).eval (u + Real.sqrt (u * (1 - u) / (n : ℝ)) / 2) ∧
      u + Real.sqrt (u * (1 - u) / (n : ℝ)) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  obtain ⟨hu_pos, hu1_pos, hδ_eq, hδ_le_u, hδ_le_1u⟩ := delta_collar_bounds hu hn hX
  set Xv := (n : ℝ) * u * (1 - u); set sX := Real.sqrt Xv; have hXv_pos : 0 < Xv := by linarith
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr hXv_pos; set δ := Real.sqrt (u * (1 - u) / (n : ℝ)) / 2
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  refine ⟨?_, ⟨by linarith [hu.1], by linarith⟩⟩
  let g : ℝ → ℝ := fun t ↦ (k : ℝ) * Real.log t + ((n - k : ℕ) : ℝ) * Real.log (1 - t)
  let g' : ℝ → ℝ := fun t ↦ ((k : ℝ) - (n : ℝ) * t) / (t * (1 - t))
  have hg_deriv : ∀ t ∈ Set.Icc u (u + δ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) :
        HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t).congr_deriv (by ring)
    have hd2 := ((Real.hasDerivAt_log ht1.ne').comp t hsub).const_mul ((n - k : ℕ) : ℝ)
    refine (((Real.hasDerivAt_log ht0.ne').const_mul (k : ℝ)).add hd2).congr_deriv ?_
    dsimp [g']; rw [Nat.cast_sub hkn]; have := ht0.ne'; have := ht1.ne'; field_simp; ring
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : u < u + δ)
    (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hξ0 : 0 < ξ := by linarith [hξ.1]
  have hξ1 : 0 < 1 - ξ := by linarith [hξ.2]
  have hnδ : (n : ℝ) * δ = sX / 2 := by rw [hδ_eq]; field_simp
  have hnum : (3 / 4 : ℝ) * ((k : ℝ) - (n : ℝ) * u) ≤ (k : ℝ) - (n : ℝ) * ξ := by
    linarith [mul_le_mul_of_nonneg_left hξ.2.le hn_pos.le]
  have hden : ξ * (1 - ξ) ≤ (5 / 4 : ℝ) * (u * (1 - u)) :=
    (mul_le_mul (by linarith [hξ.2] : ξ ≤ (5 / 4 : ℝ) * u) (by linarith [hξ.1] : 1 - ξ ≤ 1 - u)
      hξ1.le (by positivity)).trans_eq (by ring)
  have hg'_lower : ((k : ℝ) - (n : ℝ) * u) / (5 * sX) ≤ g' ξ * δ := by
    dsimp [g']; have hξ_prod : 0 < ξ * (1 - ξ) := mul_pos hξ0 hξ1
    have hu_prod : 0 < u * (1 - u) := mul_pos hu_pos hu1_pos
    have hdiv : (3 / 4 : ℝ) * ((k : ℝ) - (n : ℝ) * u) / ((5 / 4 : ℝ) * (u * (1 - u))) ≤
        ((k : ℝ) - (n : ℝ) * ξ) / (ξ * (1 - ξ)) :=
      (div_le_div_iff₀ (by positivity) hξ_prod).mpr (mul_le_mul hnum hden hξ_prod.le (by linarith))
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hdiv hδ_pos.le); rw [hδ_eq]
    have hident : (3 / 4 : ℝ) * ((k : ℝ) - (n : ℝ) * u) / ((5 / 4 : ℝ) * (u * (1 - u))) *
        (sX / (2 * (n : ℝ))) = (3 / 10 : ℝ) * (((k : ℝ) - (n : ℝ) * u) / sX) := by
      have hsX2 := Real.sq_sqrt hXv_pos.le; have := hsX_pos.ne'; have := hn_pos.ne'
      have := hu_prod.ne'; field_simp; rw [hsX2]; ring
    rw [hident, show ((k : ℝ) - (n : ℝ) * u) / (5 * sX) =
      (1 / 5 : ℝ) * (((k : ℝ) - (n : ℝ) * u) / sX) by ring]
    linarith [div_nonneg (by linarith : 0 ≤ (k : ℝ) - (n : ℝ) * u) hsX_pos.le]
  rw [add_sub_cancel_left] at hslope
  have hg_diff : g (u + δ) - g u = g' ξ * δ := ((eq_div_iff hδ_pos.ne').mp hslope).symm
  have hexp_eval : ∀ t : ℝ, 0 < t → t < 1 →
      (n.choose k : ℝ) * Real.exp (g t) = (bernsteinPolynomial ℝ n k).eval t := fun t ht0 ht1 ↦ by
    dsimp [g]; rw [Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log ht0,
      Real.exp_log (sub_pos.mpr ht1)]; simp [bernsteinPolynomial, mul_assoc]
  have hexp_mul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (by linarith : g u + ((k : ℝ) - (n : ℝ) * u) / (5 * sX) ≤ g (u + δ)))
    (Nat.cast_nonneg (n.choose k))
  rwa [Real.exp_add, ← mul_assoc, hexp_eval u hu_pos (by linarith),
    hexp_eval (u + δ) (by linarith) (by linarith)] at hexp_mul

private lemma pow_le_factorial_mul_five_pow_exp (r : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    s ^ r ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r * Real.exp (s / 5) := by
  have h := Real.pow_div_factorial_le_exp (s / 5) (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 5)) r
  rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)),
    div_le_iff₀ (by positivity : (0 : ℝ) < (5 : ℝ) ^ r)] at h; linarith

private lemma tail_moment_term_le (r : ℕ) {c b b' s : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (hs : 0 ≤ s)
    (htail : b * Real.exp (s / 5) ≤ b') :
    c * b * s ^ r ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r * (c * b') := by
  calc c * b * s ^ r ≤ c * b * ((r.factorial : ℝ) * (5 : ℝ) ^ r * Real.exp (s / 5)) :=
        mul_le_mul_of_nonneg_left (pow_le_factorial_mul_five_pow_exp r hs) (mul_nonneg hc hb)
    _ = (r.factorial : ℝ) * (5 : ℝ) ^ r * c * (b * Real.exp (s / 5)) := by ring
    _ ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r * c * b' := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (r.factorial : ℝ) * (5 : ℝ) ^ r * (c * b') := by ring

private lemma sum_bernstein_moment_le (r n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k)
    {M : ℝ} (hbnd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval v| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hX : 4 ≤ (n : ℝ) * u * (1 - u)) :
    ∑ k ∈ Finset.range (n + 1), c k * (bernsteinPolynomial ℝ n k).eval u *
        (|(k : ℝ) - (n : ℝ) * u| / Real.sqrt ((n : ℝ) * u * (1 - u))) ^ r ≤
      ((2 : ℝ) ^ r + 2 * (r.factorial : ℝ) * (5 : ℝ) ^ r) * M := by
  obtain ⟨_, _, hδ_eq, h4δ_u, h4δ_1u⟩ := delta_collar_bounds hu hn hX
  set Xv := (n : ℝ) * u * (1 - u); set sX := Real.sqrt Xv
  have hsX_pos : 0 < sX := Real.sqrt_pos.mpr (by linarith)
  set δ := Real.sqrt (u * (1 - u) / (n : ℝ)) / 2; have hδ_nn : 0 ≤ δ := by rw [hδ_eq]; positivity
  have h1u_mem : 1 - u ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hu.2, by linarith [hu.1]⟩
  have hX_symm : 4 ≤ (n : ℝ) * (1 - u) * (1 - (1 - u)) := by rw [sub_sub_cancel]; linarith
  have hδ_symm : Real.sqrt ((1 - u) * (1 - (1 - u)) / (n : ℝ)) / 2 = δ := by
    dsimp [δ]; rw [sub_sub_cancel, mul_comm (1 - u) u]
  let H : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
  have hH_eval : ∀ v : ℝ, H.eval v = ∑ k ∈ Finset.range (n + 1),
      c k * (bernsteinPolynomial ℝ n k).eval v := fun v ↦ by simp [H, eval_finsetSum]
  have hH_le_M : ∀ v ∈ Set.Icc (0 : ℝ) 1, H.eval v ≤ M :=
    fun v hv ↦ (le_abs_self _).trans (hbnd v hv)
  have hu_add_mem : u + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hu.1], by linarith⟩
  have hu_sub_mem : u - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
  have hterm : ∀ k ∈ Finset.range (n + 1),
      c k * (bernsteinPolynomial ℝ n k).eval u * (|(k : ℝ) - (n : ℝ) * u| / sX) ^ r ≤
        (2 : ℝ) ^ r * (c k * (bernsteinPolynomial ℝ n k).eval u) + (r.factorial : ℝ) * (5 : ℝ) ^ r *
          (c k * (bernsteinPolynomial ℝ n k).eval (u + δ) +
            c k * (bernsteinPolynomial ℝ n k).eval (u - δ)) := fun k hk_mem ↦ by
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem); have hck := hc k hkn
    have hbu := bernsteinPolynomial_eval_nonneg hu.1 hu.2 (n := n) (k := k)
    have hbp := bernsteinPolynomial_eval_nonneg hu_add_mem.1 hu_add_mem.2 (n := n) (k := k)
    have hbm := bernsteinPolynomial_eval_nonneg hu_sub_mem.1 hu_sub_mem.2 (n := n) (k := k)
    by_cases hmid : |(k : ℝ) - (n : ℝ) * u| ≤ 2 * sX
    · have h1 : c k * (bernsteinPolynomial ℝ n k).eval u * (|(k : ℝ) - (n : ℝ) * u| / sX) ^ r ≤
          (2 : ℝ) ^ r * (c k * (bernsteinPolynomial ℝ n k).eval u) := by
        rw [mul_comm ((2 : ℝ) ^ r)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hsX_pos.le)
          ((div_le_iff₀ hsX_pos).mpr hmid) r) (mul_nonneg hck hbu)
      linarith [show 0 ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r *
        (c k * (bernsteinPolynomial ℝ n k).eval (u + δ) +
          c k * (bernsteinPolynomial ℝ n k).eval (u - δ)) by positivity]
    · push Not at hmid; rcases le_or_gt ((n : ℝ) * u) (k : ℝ) with hright | hleft
      · have hk_ge : (n : ℝ) * u + 2 * sX ≤ (k : ℝ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hright)] at hmid; linarith
        have htail := (bernstein_right_tail_exp_le hkn hu hn hX hk_ge).1
        rw [show ((k : ℝ) - (n : ℝ) * u) / (5 * sX) =
          (((k : ℝ) - (n : ℝ) * u) / sX) / 5 by ring] at htail
        have h1 := tail_moment_term_le r hck hbu
          (div_nonneg (sub_nonneg.mpr hright) hsX_pos.le) htail
        rw [abs_of_nonneg (sub_nonneg.mpr hright)]
        linarith [show 0 ≤ (2 : ℝ) ^ r * (c k * (bernsteinPolynomial ℝ n k).eval u) by positivity,
          show 0 ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r *
            (c k * (bernsteinPolynomial ℝ n k).eval (u - δ)) by positivity]
      · have hnk_cast : ((n - k : ℕ) : ℝ) - (n : ℝ) * (1 - u) = (n : ℝ) * u - (k : ℝ) := by
          rw [Nat.cast_sub hkn]; ring
        have hsX_symm : Real.sqrt ((n : ℝ) * (1 - u) * (1 - (1 - u))) = sX := by
          dsimp [sX, Xv]; rw [sub_sub_cancel]; ring_nf
        have hnk_ge : (n : ℝ) * (1 - u) +
            2 * Real.sqrt ((n : ℝ) * (1 - u) * (1 - (1 - u))) ≤ ((n - k : ℕ) : ℝ) := by
          rw [hsX_symm]; rw [abs_of_neg (sub_neg.mpr hleft)] at hmid; linarith [hnk_cast]
        have htail := (bernstein_right_tail_exp_le (Nat.sub_le n k) h1u_mem hn hX_symm hnk_ge).1
        rw [hδ_symm, hsX_symm, hnk_cast, bernsteinPolynomial_eval_one_sub hkn u,
          show 1 - u + δ = 1 - (u - δ) by ring, bernsteinPolynomial_eval_one_sub hkn (u - δ),
          show ((n : ℝ) * u - (k : ℝ)) / (5 * sX) =
            (((n : ℝ) * u - (k : ℝ)) / sX) / 5 by ring] at htail
        have h1 := tail_moment_term_le r hck hbu
          (div_nonneg (sub_nonneg.mpr hleft.le) hsX_pos.le) htail
        rw [abs_of_neg (sub_neg.mpr hleft), neg_sub]
        linarith [show 0 ≤ (2 : ℝ) ^ r * (c k * (bernsteinPolynomial ℝ n k).eval u) by positivity,
          show 0 ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r *
            (c k * (bernsteinPolynomial ℝ n k).eval (u + δ)) by positivity]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib,
    ← hH_eval u, ← hH_eval (u + δ), ← hH_eval (u - δ)]
  have h2r : (0 : ℝ) ≤ (2 : ℝ) ^ r := by positivity
  have hfr : (0 : ℝ) ≤ (r.factorial : ℝ) * (5 : ℝ) ^ r := by positivity
  nlinarith [hH_le_M u hu, hH_le_M (u + δ) hu_add_mem, hH_le_M (u - δ) hu_sub_mem]

private noncomputable def lorentzBulkConst (r : ℕ) : ℝ :=
  lorentzPolyCoeffSum r * (1 + (2 : ℝ) ^ r + 2 * (r.factorial : ℝ) * (5 : ℝ) ^ r)

private lemma lorentz_bulk_bound (r n : ℕ) (hn : 1 ≤ n) (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k)
    {M : ℝ} (hbnd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval v| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hX : 4 ≤ (n : ℝ) * u * (1 - u)) :
    (Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r]
        (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      lorentzBulkConst r * (Real.sqrt (n : ℝ)) ^ r * M := by
  have hu_prod_pos : 0 < u * (1 - u) := by by_contra! hle; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hs_pos : 0 < (Real.sqrt (u * (1 - u))) ^ r := pow_pos (Real.sqrt_pos.mpr hu_prod_pos) r
  let H : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
  have hHu_le : H.eval u ≤ M := (le_abs_self _).trans (hbnd u hu)
  have hlhs_mul : (Real.sqrt (u * (1 - u))) ^ r *
      ((Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r] H).eval u|) =
      |(u * (1 - u)) ^ r * (derivative^[r] H).eval u| := by
    rw [← mul_assoc, ← mul_pow, Real.mul_self_sqrt hu_prod_pos.le,
      abs_mul, abs_of_pos (pow_pos hu_prod_pos r)]
  have hident : (u * (1 - u)) ^ r * (derivative^[r] H).eval u = ∑ k ∈ Finset.range (n + 1),
      c k * (MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r) *
        (bernsteinPolynomial ℝ n k).eval u) := by
    simp only [H, iterate_derivative_sum, iterate_derivative_C_mul, eval_finsetSum, eval_mul,
      eval_C, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← mul_assoc, mul_comm ((u * (1 - u)) ^ r) (c k), mul_assoc,
        weight_pow_mul_iterate_derivative_bernstein]
  set sX := Real.sqrt ((n : ℝ) * u * (1 - u))
  have hsX_eq : sX = Real.sqrt (n : ℝ) * Real.sqrt (u * (1 - u)) := by
    dsimp [sX]; rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
  have habs_sum : |(u * (1 - u)) ^ r * (derivative^[r] H).eval u| ≤
      lorentzPolyCoeffSum r * sX ^ r * (H.eval u + ∑ k ∈ Finset.range (n + 1),
        c k * (bernsteinPolynomial ℝ n k).eval u * (|(k : ℝ) - (n : ℝ) * u| / sX) ^ r) := by
    rw [hident]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun k ↦ lorentzPolyCoeffSum r * sX ^ r *
        (c k * (bernsteinPolynomial ℝ n k).eval u +
          c k * (bernsteinPolynomial ℝ n k).eval u * (|(k : ℝ) - (n : ℝ) * u| / sX) ^ r))
      fun k hk ↦ ?_).trans_eq ?_
    · have hck : 0 ≤ c k := hc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hbu := bernsteinPolynomial_eval_nonneg hu.1 hu.2 (n := n) (k := k)
      rw [abs_mul, abs_mul, abs_of_nonneg hck, abs_of_nonneg hbu,
        show c k * (|MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r)| *
          (bernsteinPolynomial ℝ n k).eval u) = (c k * (bernsteinPolynomial ℝ n k).eval u) *
            |MvPolynomial.eval (lorentzTuple n k u) (lorentzPoly r)| by ring]
      exact (mul_le_mul_of_nonneg_left (abs_eval_lorentzPoly_le r n k hu hn hX)
        (mul_nonneg hck hbu)).trans_eq (by ring)
    · rw [← Finset.mul_sum, Finset.sum_add_distrib]; congr 2; simp [H, eval_finsetSum]
  have hmom := sum_bernstein_moment_le r n hn c hc hbnd hu hX
  have hA_nn : 0 ≤ lorentzPolyCoeffSum r := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine le_of_mul_le_mul_left ?_ hs_pos
  rw [hlhs_mul]; refine habs_sum.trans ?_
  calc lorentzPolyCoeffSum r * sX ^ r * (H.eval u + ∑ k ∈ Finset.range (n + 1),
          c k * (bernsteinPolynomial ℝ n k).eval u * (|(k : ℝ) - (n : ℝ) * u| / sX) ^ r)
      ≤ lorentzPolyCoeffSum r * sX ^ r *
          (M + ((2 : ℝ) ^ r + 2 * (r.factorial : ℝ) * (5 : ℝ) ^ r) * M) := by gcongr
    _ = (Real.sqrt (u * (1 - u))) ^ r * (lorentzBulkConst r * (Real.sqrt (n : ℝ)) ^ r * M) := by
        rw [hsX_eq, mul_pow, lorentzBulkConst]; ring

end InteriorBulk

section BoundaryCollar

private lemma descFactorial_choose_le_mul_choose {n r k j : ℕ} (hrn : r ≤ n) (hjr : j ≤ r)
    (hk : k ≤ n - r) :
    n.descFactorial r * (n - r).choose k ≤ (k + r) ^ j * n ^ (r - j) * n.choose (k + j) := by
  have h1 := Nat.factorial_mul_descFactorial hrn
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : k + j ≤ n)
  have h4 := Nat.factorial_mul_descFactorial (Nat.le_add_left j k); rw [Nat.add_sub_cancel] at h4
  have h5 := Nat.factorial_mul_descFactorial (by omega : r - j ≤ n - (k + j))
  rw [show n - (k + j) - (r - j) = n - r - k by omega] at h5
  have h_ident : k.factorial * (n - r - k).factorial * (n.descFactorial r * (n - r).choose k) =
      k.factorial * (n - r - k).factorial *
        ((k + j).descFactorial j * (n - (k + j)).descFactorial (r - j) * n.choose (k + j)) := by
    calc k.factorial * (n - r - k).factorial * (n.descFactorial r * (n - r).choose k)
        = ((n - r).choose k * k.factorial * (n - r - k).factorial) * n.descFactorial r := by ring
      _ = n.choose (k + j) * (k + j).factorial * (n - (k + j)).factorial := by rw [h2, h1, ← h3]
      _ = k.factorial * (n - r - k).factorial *
            ((k + j).descFactorial j * (n - (k + j)).descFactorial (r - j) * n.choose (k + j)) := by
          rw [← h4, ← h5]; ring
  rw [Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) h_ident]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul
    ((Nat.descFactorial_le_pow (k + j) j).trans (Nat.pow_le_pow_left (by omega) j))
    ((Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)))

private lemma pow_div_two_pow_le_const (r k j : ℕ) (hjr : j ≤ r) :
    ((k + r : ℝ) ^ j) / (2 : ℝ) ^ k ≤ (2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r := by
  have hexp := Real.pow_div_factorial_le_exp ((k + r : ℝ) / 2) (by positivity) r
  rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos r)),
    div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)] at hexp
  have hexp_bound : Real.exp (((k + r : ℝ) / 2)) ≤ (2 : ℝ) ^ (k + r) := by
    have he2 : Real.exp ((1 / 2 : ℝ)) ≤ 2 := by
      have hexp_half : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.add_one_le_exp (-1 / 2 : ℝ), Real.exp_pos (1 / 2 : ℝ)]
    rw [show ((k + r : ℝ) / 2) = ((k + r : ℕ) : ℝ) * (1 / 2 : ℝ) by push_cast; ring,
      Real.exp_nat_mul]; exact pow_le_pow_left₀ (Real.exp_pos _).le he2 (k + r)
  have hpow_j : (k + r : ℝ) ^ j ≤ (k + r : ℝ) ^ r := by
    rcases eq_or_lt_of_le (Nat.zero_le (k + r)) with h0 | hpos
    · obtain rfl : r = 0 := by omega
      obtain rfl : j = 0 := by omega
      simp
    · exact pow_le_pow_right₀ (by exact_mod_cast hpos) hjr
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  calc (k + r : ℝ) ^ j ≤ Real.exp ((k + r : ℝ) / 2) * (r.factorial : ℝ) * (2 : ℝ) ^ r :=
        hpow_j.trans hexp
    _ ≤ (2 : ℝ) ^ (k + r) * (r.factorial : ℝ) * (2 : ℝ) ^ r := by gcongr
    _ = ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r) * (2 : ℝ) ^ k := by rw [pow_add]; ring

private lemma inv_one_sub_sixteen_div_pow_le_exp {n : ℕ} (hn : 32 ≤ n) :
    1 / (1 - (16 : ℝ) / (n : ℝ)) ^ n ≤ Real.exp 32 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn32 : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < 1 - (16 : ℝ) / (n : ℝ) := by
    have : (16 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
      (div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
    linarith
  have hstep : 1 / (1 - (16 : ℝ) / (n : ℝ)) ≤ Real.exp ((32 : ℝ) / (n : ℝ)) := by
    have hmul : (n : ℝ) * ((1 - (16 : ℝ) / (n : ℝ)) * (1 + (32 : ℝ) / (n : ℝ)) - 1) =
        16 - (512 : ℝ) / (n : ℝ) := by have := hn_pos.ne'; field_simp; ring
    have h512 : (512 : ℝ) / (n : ℝ) ≤ 16 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have h2 : 1 / (1 - (16 : ℝ) / (n : ℝ)) ≤ 1 + (32 : ℝ) / (n : ℝ) :=
      (div_le_iff₀ hpos).mpr (by nlinarith)
    linarith [Real.add_one_le_exp ((32 : ℝ) / (n : ℝ))]
  calc 1 / (1 - (16 : ℝ) / (n : ℝ)) ^ n = (1 / (1 - (16 : ℝ) / (n : ℝ))) ^ n := by rw [one_div_pow]
    _ ≤ (Real.exp ((32 : ℝ) / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) hstep n
    _ = Real.exp 32 := by rw [← Real.exp_nat_mul]; congr 1; field_simp

private lemma bernstein_collar_term_le {n r k j : ℕ} (hn32 : 32 ≤ n) (hrn : r ≤ n) (hjr : j ≤ r)
    (hk : k ≤ n - r) {u : ℝ} (hu0 : 0 ≤ u) (hu8 : u < 8 / (n : ℝ)) :
    let u' := 2 * max u (1 / (n : ℝ))
    (n.descFactorial r : ℝ) * (bernsteinPolynomial ℝ (n - r) k).eval u ≤
      ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32) *
        (n : ℝ) ^ r * (bernsteinPolynomial ℝ n (k + j)).eval u' := by
  intro u'; have hn_pos : (0 : ℝ) < n := by positivity
  have hn32_r : (32 : ℝ) ≤ n := by exact_mod_cast hn32
  have hu'_ge_2u : 2 * u ≤ u' := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hu'_ge_2n : 2 / (n : ℝ) ≤ u' := by
    change 2 / (n : ℝ) ≤ 2 * max u (1 / (n : ℝ))
    rw [show (2 : ℝ) / (n : ℝ) = 2 * (1 / (n : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hu'_pos : 0 < u' := lt_of_lt_of_le (by positivity) hu'_ge_2n
  have hu'_le_16 : u' ≤ 16 / (n : ℝ) := by
    change 2 * max u (1 / (n : ℝ)) ≤ 16 / (n : ℝ)
    have hm := max_le hu8.le (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8) hn_pos.le)
    linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2),
      show 2 * ((8 : ℝ) / (n : ℝ)) = 16 / (n : ℝ) by ring]
  have h16_half : (16 : ℝ) / (n : ℝ) ≤ 1 / 2 :=
    (div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have h1u'_pos : 0 < 1 - u' := by linarith
  have h1u_nn : 0 ≤ 1 - u := by linarith [(div_le_one hn_pos).mpr (by linarith : (8 : ℝ) ≤ n)]
  have hcomb : (n.descFactorial r : ℝ) * ((n - r).choose k : ℝ) ≤
      (k + r : ℝ) ^ j * (n : ℝ) ^ (r - j) * (n.choose (k + j) : ℝ) := by
    exact_mod_cast descFactorial_choose_le_mul_choose hrn hjr hk
  have hu_pow : u ^ k ≤ (1 / (2 : ℝ) ^ k) * (n : ℝ) ^ j * u' ^ (k + j) := by
    have h2 : (1 : ℝ) ≤ (n : ℝ) * u' := by
      have hsimp : (n : ℝ) * (2 / (n : ℝ)) = 2 := by have := hn_pos.ne'; field_simp
      linarith [mul_le_mul_of_nonneg_left hu'_ge_2n hn_pos.le]
    calc u ^ k ≤ (u' / 2) ^ k * 1 := by linarith [pow_le_pow_left₀ hu0 (by linarith : u ≤ u' / 2) k]
      _ ≤ (u' / 2) ^ k * ((n : ℝ) * u') ^ j :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ h2) (by positivity)
      _ = (1 / (2 : ℝ) ^ k) * (n : ℝ) ^ j * u' ^ (k + j) := by rw [div_pow, mul_pow, pow_add]; ring
  have h1u_pow : (1 - u) ^ (n - r - k) ≤ Real.exp 32 * (1 - u') ^ (n - (k + j)) := by
    have h16_pos : 0 < 1 - (16 : ℝ) / (n : ℝ) := by linarith
    have hle2 : (1 - (16 : ℝ) / (n : ℝ)) ^ n ≤ (1 - u') ^ (n - (k + j)) :=
      (pow_le_pow_of_le_one h16_pos.le (by linarith [div_pos (by norm_num : (0 : ℝ) < 16) hn_pos])
        (Nat.sub_le _ _)).trans (pow_le_pow_left₀ h16_pos.le (by linarith) _)
    exact (pow_le_one₀ h1u_nn (by linarith)).trans (((div_le_iff₀ (pow_pos h16_pos n)).mp
      (inv_one_sub_sixteen_div_pow_le_exp hn32)).trans
        (mul_le_mul_of_nonneg_left hle2 (Real.exp_pos 32).le))
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
  rw [show (n.descFactorial r : ℝ) * (((n - r).choose k : ℝ) * u ^ k * (1 - u) ^ (n - r - k)) =
    ((n.descFactorial r : ℝ) * ((n - r).choose k : ℝ)) * u ^ k * (1 - u) ^ (n - r - k) by ring]
  refine (mul_le_mul (mul_le_mul hcomb hu_pow (pow_nonneg hu0 k) (by positivity))
    h1u_pow (pow_nonneg h1u_nn _) (by positivity)).trans ?_
  have hnpow : (n : ℝ) ^ (r - j) * (n : ℝ) ^ j = (n : ℝ) ^ r := by
    rw [← pow_add, Nat.sub_add_cancel hjr]
  have hkr_bnd := pow_div_two_pow_le_const r k j hjr
  calc (k + r : ℝ) ^ j * (n : ℝ) ^ (r - j) * (n.choose (k + j) : ℝ) *
        (1 / (2 : ℝ) ^ k * (n : ℝ) ^ j * u' ^ (k + j)) * (Real.exp 32 * (1 - u') ^ (n - (k + j)))
      = (((k + r : ℝ) ^ j) / (2 : ℝ) ^ k) * Real.exp 32 * ((n : ℝ) ^ r *
          ((n.choose (k + j) : ℝ) * u' ^ (k + j) * (1 - u') ^ (n - (k + j)))) := by
          rw [← hnpow]; ring
    _ ≤ ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r) * Real.exp 32 * ((n : ℝ) ^ r *
          ((n.choose (k + j) : ℝ) * u' ^ (k + j) * (1 - u') ^ (n - (k + j)))) := by gcongr
    _ = (2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32 * (n : ℝ) ^ r *
          ((n.choose (k + j) : ℝ) * u' ^ (k + j) * (1 - u') ^ (n - (k + j))) := by ring

private noncomputable def lorentzCollarConst (r : ℕ) : ℝ :=
  (2 : ℝ) ^ r * ((2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32))

private lemma abs_iterate_derivative_left_collar_le {r n : ℕ} (hn32 : 32 ≤ n) (hrn : r ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k) {M : ℝ} (hbnd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval v| ≤ M)
    {u : ℝ} (hu0 : 0 ≤ u) (hu8 : u < 8 / (n : ℝ)) :
    |(derivative^[r] (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      ((2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32)) *
        (n : ℝ) ^ r * M := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn32_r : (32 : ℝ) ≤ n := by exact_mod_cast hn32
  have hu1 : u ≤ 1 := by linarith [(div_le_one hn_pos).mpr (by linarith : (8 : ℝ) ≤ n)]
  let u' := 2 * max u (1 / (n : ℝ))
  have hu'_mem : u' ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩; change 2 * max u (1 / (n : ℝ)) ≤ 1
    have hm := max_le hu8.le (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 8) hn_pos.le)
    linarith [mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2),
      (div_le_one hn_pos).mpr (by linarith : (16 : ℝ) ≤ n),
      show 2 * ((8 : ℝ) / (n : ℝ)) = 16 / (n : ℝ) by ring]
  let H : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
  have hHu'_le : H.eval u' ≤ M := (le_abs_self _).trans (hbnd u' hu'_mem)
  rw [iterate_derivative_sum_bernsteinPolynomial hrn c, eval_mul, eval_natCast, eval_finsetSum,
    Finset.mul_sum]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set K₀ := (2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32
  have hterm : ∀ k ∈ Finset.range (n - r + 1), |(n.descFactorial r : ℝ) *
        (C (∑ j ∈ Finset.range (r + 1), (-1 : ℝ) ^ (r - j) * (r.choose j : ℝ) * c (k + j)) *
          bernsteinPolynomial ℝ (n - r) k).eval u| ≤ ∑ j ∈ Finset.range (r + 1),
        (r.choose j : ℝ) * K₀ * (n : ℝ) ^ r *
          (c (k + j) * (bernsteinPolynomial ℝ n (k + j)).eval u') := fun k hk_mem ↦ by
    have hk : k ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
    rw [eval_mul, eval_C, ← mul_assoc, mul_comm (n.descFactorial r : ℝ), mul_assoc, abs_mul,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (bernsteinPolynomial_eval_nonneg hu0 hu1))]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (mul_nonneg (Nat.cast_nonneg _) (bernsteinPolynomial_eval_nonneg hu0 hu1))).trans ?_
    rw [Finset.sum_mul]; refine Finset.sum_le_sum fun j hj_mem ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
    have hckj : 0 ≤ c (k + j) := hc (k + j) (by omega)
    rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg hckj]
    exact (mul_le_mul_of_nonneg_left (bernstein_collar_term_le hn32 hrn hjr hk hu0 hu8)
      (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hterm).trans ?_; rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (r + 1), ∑ k ∈ Finset.range (n - r + 1), (r.choose j : ℝ) * K₀ *
      (n : ℝ) ^ r * (c (k + j) * (bernsteinPolynomial ℝ n (k + j)).eval u') ≤
        (r.choose j : ℝ) * (K₀ * (n : ℝ) ^ r * M) := fun j hj_mem ↦ by
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem); rw [← Finset.mul_sum]
    have hsub_sum : ∑ k ∈ Finset.range (n - r + 1),
        c (k + j) * (bernsteinPolynomial ℝ n (k + j)).eval u' ≤ H.eval u' := by
      simp only [H, eval_finsetSum, eval_mul, eval_C]
      rw [show ∑ k ∈ Finset.range (n - r + 1),
          c (k + j) * (bernsteinPolynomial ℝ n (k + j)).eval u' =
        ∑ m ∈ (Finset.range (n - r + 1)).map ⟨(· + j), add_left_injective j⟩,
          c m * (bernsteinPolynomial ℝ n m).eval u' by rw [Finset.sum_map]; rfl]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m hm _ ↦ ?_
      · rcases Finset.mem_map.mp hm with ⟨k, hk_r, rfl⟩
        have := Finset.mem_range.mp hk_r; change k + j ∈ Finset.range (n + 1)
        exact Finset.mem_range.mpr (by omega)
      · exact mul_nonneg (hc m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))
          (bernsteinPolynomial_eval_nonneg hu'_mem.1 hu'_mem.2)
    exact (mul_le_mul_of_nonneg_left (hsub_sum.trans hHu'_le) (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum hinner).trans_eq ?_
  rw [← Finset.sum_mul, show ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) = (2 : ℝ) ^ r by
    exact_mod_cast Nat.sum_range_choose r]; ring

private lemma sum_bernsteinPolynomial_comp_one_sub_X (n : ℕ) (c : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).comp (1 - X) =
      ∑ k ∈ Finset.range (n + 1), C (c (n - k)) * bernsteinPolynomial ℝ n k := by
  rw [sum_comp, Finset.sum_congr rfl fun k hk ↦ by
    rw [mul_comp, C_comp, bernsteinPolynomial.flip ℝ n k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]
  exact Finset.sum_bij (fun k _ ↦ n - k) (fun _ _ ↦ Finset.mem_range.mpr (by omega))
    (fun _ hk₁ _ hk₂ _ ↦ by have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
    (fun j hj ↦ ⟨n - j, Finset.mem_range.mpr (by omega), by have := Finset.mem_range.mp hj; omega⟩)
    (fun k hk ↦ by rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))])

private lemma lorentz_collar_bound (r n : ℕ) (hn32 : 32 ≤ n) (hrn : r ≤ n) (c : ℕ → ℝ)
    (hc : ∀ k ≤ n, 0 ≤ c k) {M : ℝ} (hbnd : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval v| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hX : (n : ℝ) * u * (1 - u) < 4) :
    (Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r]
        (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      lorentzCollarConst r * (Real.sqrt (n : ℝ)) ^ r * M := by
  -- Step 1: Locate `u` in either the left collar `u < 8/n` or the right collar `1 - u < 8/n`.
  have hn_pos : (0 : ℝ) < n := by positivity
  have hu_or : u < 8 / (n : ℝ) ∨ 1 - u < 8 / (n : ℝ) := by
    by_contra! hge
    have hnu : 8 ≤ (n : ℝ) * u := by have := (div_le_iff₀ hn_pos).mp hge.1; linarith
    have hn1u : 8 ≤ (n : ℝ) * (1 - u) := by have := (div_le_iff₀ hn_pos).mp hge.2; linarith
    rcases le_total u (1 / 2 : ℝ) with hu_half | hu_half <;> nlinarith [hu_half]
  -- Step 2: Bound `|H^{(r)}(u)|` via the left collar estimate or reflection `u ↦ 1 - u`.
  have hderiv_bnd : |(derivative^[r]
        (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      ((2 : ℝ) ^ r * ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32)) *
        (n : ℝ) ^ r * M := by
    rcases hu_or with hu_left | hu_right
    · exact abs_iterate_derivative_left_collar_le hn32 hrn c hc hbnd hu.1 hu_left
    · let c' : ℕ → ℝ := fun k ↦ c (n - k)
      let H := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
      let H' := ∑ k ∈ Finset.range (n + 1), C (c' k) * bernsteinPolynomial ℝ n k
      have hHH' : H.comp (1 - X) = H' := sum_bernsteinPolynomial_comp_one_sub_X n c
      have hbnd' : ∀ v ∈ Set.Icc (0 : ℝ) 1, |H'.eval v| ≤ M := fun v hv ↦ by
        rw [← hHH', eval_comp, eval_sub, eval_one, eval_X]
        exact hbnd (1 - v) ⟨sub_nonneg.mpr hv.2, by linarith [hv.1]⟩
      have hleft := abs_iterate_derivative_left_collar_le hn32 hrn c'
        (fun k _ ↦ hc (n - k) (Nat.sub_le n k)) hbnd' (sub_nonneg.mpr hu.2) hu_right
      have hrel : |(derivative^[r] H').eval (1 - u)| = |(derivative^[r] H).eval u| := by
        rw [← hHH', iterate_derivative_comp_one_sub_X, eval_mul, eval_pow, eval_neg, eval_one,
          eval_comp, eval_sub, eval_one, eval_X, sub_sub_cancel, abs_mul, abs_neg_one_pow, one_mul]
      rwa [hrel] at hleft
  -- Step 3: Absorb `(√(u(1 - u)))^r ≤ 2^r / (√n)^r` to recover `(√n)^r`.
  have hweight : (Real.sqrt (u * (1 - u))) ^ r * (Real.sqrt (n : ℝ)) ^ r ≤ (2 : ℝ) ^ r := by
    rw [← mul_pow, ← Real.sqrt_mul (mul_nonneg hu.1 (sub_nonneg.mpr hu.2))]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) ?_ r
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; refine Real.sqrt_le_sqrt ?_
    linarith [show u * (1 - u) * (n : ℝ) = (n : ℝ) * u * (1 - u) by ring]
  have hsn_pos : 0 < (Real.sqrt (n : ℝ)) ^ r := pow_pos (Real.sqrt_pos.mpr hn_pos) r
  have hsn_sq : (Real.sqrt (n : ℝ)) ^ r * (Real.sqrt (n : ℝ)) ^ r = (n : ℝ) ^ r := by
    rw [← mul_pow, Real.mul_self_sqrt hn_pos.le]
  let H := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
  refine le_of_mul_le_mul_left ?_ hsn_pos
  calc (Real.sqrt (n : ℝ)) ^ r * ((Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r] H).eval u|)
      = ((Real.sqrt (u * (1 - u))) ^ r * (Real.sqrt (n : ℝ)) ^ r) * |(derivative^[r] H).eval u| :=
          by ring
    _ ≤ (2 : ℝ) ^ r * (((2 : ℝ) ^ r *
          ((2 : ℝ) ^ r * (r.factorial : ℝ) * (2 : ℝ) ^ r * Real.exp 32)) * (n : ℝ) ^ r * M) :=
        mul_le_mul hweight hderiv_bnd (abs_nonneg _) (by positivity)
    _ = (Real.sqrt (n : ℝ)) ^ r * (lorentzCollarConst r * (Real.sqrt (n : ℝ)) ^ r * M) := by
        rw [← hsn_sq, lorentzCollarConst]; ring

end BoundaryCollar

section LorentzInequality

/-- Explicit positive constant `C_r > 0` for Lorentz's derivative inequality of order `r` on
polynomials with nonnegative Bernstein coefficients. -/
noncomputable def lorentzBernsteinConst (r : ℕ) : ℝ :=
  max 1 (max ((2 * ((max 32 (2 * r + 1) : ℕ) : ℝ) ^ 2) ^ r)
    (max (lorentzBulkConst r) (lorentzCollarConst r)))

/-- Strict positivity of `PaperLib.Analysis.Polynomial.lorentzBernsteinConst r` for all `r : ℕ`.
-/
theorem lorentzBernsteinConst_pos (r : ℕ) : 0 < lorentzBernsteinConst r :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- **Lorentz's (1963) derivative inequality** (with explicit constant `lorentzBernsteinConst r`):
for every derivative order `r : ℕ`, degree `n ≥ 1`, nonnegative Bernstein coefficients
`c_0, …, c_n ≥ 0`, and uniform bound `|H(u)| ≤ M` on `[0, 1]`, we have
`(√(u(1 - u)))^r |H^{(r)}(u)| ≤ C_r (√n)^r M` for all `u ∈ [0, 1]`. -/
theorem lorentz_bernstein_nonneg_deriv_le_const (r : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r]
        (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      lorentzBernsteinConst r * (Real.sqrt (n : ℝ)) ^ r * M := by
  let H : ℝ[X] := ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k
  have hM_nn : 0 ≤ M := (abs_nonneg (H.eval u)).trans (hbnd u hu)
  have hsn_ge_one : 1 ≤ (Real.sqrt (n : ℝ)) ^ r :=
    one_le_pow₀ (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hn))
  -- Step 1: Small-degree regime `n < max 32 (2r + 1)` via Markov's inequality on `[0, 1]`.
  by_cases hn_small : n < max 32 (2 * r + 1)
  · have hmk := abs_eval_iterate_derivative_le_two_mul_sq_pow_Icc
      (fun j hj ↦ coeff_sum_bernsteinPolynomial_eq_zero_of_gt hj c) hbnd r hu
    have hsqrt_le : (Real.sqrt (u * (1 - u))) ^ r ≤ 1 := pow_le_one₀ (Real.sqrt_nonneg _)
      ((Real.sqrt_le_sqrt (by nlinarith [hu.1, hu.2] : u * (1 - u) ≤ 1)).trans_eq Real.sqrt_one)
    have hn_le : (n : ℝ) ≤ ((max 32 (2 * r + 1) : ℕ) : ℝ) := by exact_mod_cast hn_small.le
    have hpow_le : (2 * (n : ℝ) ^ 2) ^ r ≤ (2 * ((max 32 (2 * r + 1) : ℕ) : ℝ) ^ 2) ^ r := by gcongr
    have hC_ge : (2 * ((max 32 (2 * r + 1) : ℕ) : ℝ) ^ 2) ^ r ≤ lorentzBernsteinConst r := by
      unfold lorentzBernsteinConst; exact (le_max_left _ _).trans (le_max_right _ _)
    calc (Real.sqrt (u * (1 - u))) ^ r * |(derivative^[r] H).eval u|
        ≤ 1 * ((2 * (n : ℝ) ^ 2) ^ r * M) := mul_le_mul hsqrt_le hmk (abs_nonneg _) zero_le_one
      _ ≤ lorentzBernsteinConst r * 1 * M := by
          rw [one_mul, mul_one]; exact mul_le_mul_of_nonneg_right (hpow_le.trans hC_ge) hM_nn
      _ ≤ lorentzBernsteinConst r * (Real.sqrt (n : ℝ)) ^ r * M := by
          have := (lorentzBernsteinConst_pos r).le; gcongr
  -- Step 2: Large-degree regime `n ≥ max 32 (2r + 1)`, splitting at `n * u * (1 - u) = 4`.
  · push Not at hn_small
    have hn32 : 32 ≤ n := (le_max_left _ _).trans hn_small
    have hrn : r ≤ n := by have := (le_max_right _ _).trans hn_small; omega
    by_cases hX : 4 ≤ (n : ℝ) * u * (1 - u)
    · have hC_ge : lorentzBulkConst r ≤ lorentzBernsteinConst r := by
        unfold lorentzBernsteinConst
        exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (lorentz_bulk_bound r n hn c hc hbnd hu hX).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hM_nn)
    · push Not at hX
      have hC_ge : lorentzCollarConst r ≤ lorentzBernsteinConst r := by
        unfold lorentzBernsteinConst
        exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact (lorentz_collar_bound r n hn32 hrn c hc hbnd hu hX).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC_ge (by positivity)) hM_nn)

/-- **Lorentz's (1963) derivative inequality** for polynomials with nonnegative Bernstein
coefficients: for every `r : ℕ`, there exists a constant `C₀ > 0` depending only on `r` such that
for every `n ≥ 1`, nonnegative coefficients `c_0, …, c_n ≥ 0`, and uniform bound `|H| ≤ M` on
`[0, 1]`, `(√(u(1 - u)))^r |H^{(r)}(u)| ≤ C₀ (√n)^r M` for all `u ∈ [0, 1]`. -/
theorem lorentz_bernstein_nonneg_deriv_le (r : ℕ) :
    ∃ C₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ → ℝ), (∀ k ≤ n, 0 ≤ c k) →
      ∀ M : ℝ, (∀ u ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, (Real.sqrt (u * (1 - u))) ^ r * |(Polynomial.derivative^[r]
          (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
        C₀ * (Real.sqrt (n : ℝ)) ^ r * M :=
  ⟨lorentzBernsteinConst r, lorentzBernsteinConst_pos r,
    fun _ hn c hc _ hbnd _ hu ↦ lorentz_bernstein_nonneg_deriv_le_const r hn c hc hbnd hu⟩

private lemma sqrt_pow_eq_rpow_div_two {x : ℝ} (hx : 0 ≤ x) (r : ℕ) :
    (Real.sqrt x) ^ r = x ^ ((r : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / (2 : ℝ))) r, ← Real.rpow_mul hx]
  congr 1; ring

/-- Real-power (`rpow`) formulation of Lorentz's derivative inequality with explicit constant
`lorentzBernsteinConst r`: `(u(1 - u))^{r/2} |H^{(r)}(u)| ≤ C_r n^{r/2} M` on `[0, 1]`. -/
theorem lorentz_bernstein_nonneg_deriv_rpow_le_const (r : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (u * (1 - u)) ^ ((r : ℝ) / 2) * |(derivative^[r]
        (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
      lorentzBernsteinConst r * (n : ℝ) ^ ((r : ℝ) / 2) * M := by
  rw [← sqrt_pow_eq_rpow_div_two (mul_nonneg hu.1 (sub_nonneg.mpr hu.2)) r,
    ← sqrt_pow_eq_rpow_div_two (Nat.cast_nonneg n) r]
  exact lorentz_bernstein_nonneg_deriv_le_const r hn c hc hbnd hu

/-- Real-power (`rpow`) existential formulation of Lorentz's (1963) derivative inequality:
for every `r : ℕ`, there exists `C₀ > 0` such that `(u(1 - u))^{r/2} |H^{(r)}(u)| ≤ C₀ n^{r/2} M`
across all `n ≥ 1`, nonnegative Bernstein coefficients `c_k ≥ 0`, and `u ∈ [0, 1]`. -/
theorem lorentz_bernstein_nonneg_deriv_rpow_le (r : ℕ) :
    ∃ C₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ (c : ℕ → ℝ), (∀ k ≤ n, 0 ≤ c k) →
      ∀ M : ℝ, (∀ u ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M) →
      ∀ u ∈ Set.Icc (0 : ℝ) 1, (u * (1 - u)) ^ ((r : ℝ) / 2) * |(Polynomial.derivative^[r]
          (∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k)).eval u| ≤
        C₀ * (n : ℝ) ^ ((r : ℝ) / 2) * M :=
  ⟨lorentzBernsteinConst r, lorentzBernsteinConst_pos r,
    fun _ hn c hc _ hbnd _ hu ↦ lorentz_bernstein_nonneg_deriv_rpow_le_const r hn c hc hbnd hu⟩

/-- Order `r = 0` specialization: `|H(u)| ≤ M` on `[0, 1]` with sharp constant `1`. -/
theorem lorentz_bernstein_nonneg_deriv_zero_le {n : ℕ} (c : ℕ → ℝ) {M : ℝ}
    (hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M :=
  hbnd u hu

/-- First-derivative (`r = 1`) specialization of Lorentz's derivative inequality: for any degree
`n ≥ 1`, nonnegative Bernstein coefficients `c_0, …, c_n ≥ 0`, and bound `|H| ≤ M` on `[0, 1]`,
`√(u(1 - u)) |H'(u)| ≤ lorentzBernsteinConst 1 * √n * M` for all `u ∈ [0, 1]`. -/
theorem lorentz_bernstein_nonneg_deriv_one_le {n : ℕ} (hn : 1 ≤ n)
    (c : ℕ → ℝ) (hc : ∀ k ≤ n, 0 ≤ c k) {M : ℝ} (hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ M)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Real.sqrt (u * (1 - u)) *
        |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).derivative.eval u| ≤
      lorentzBernsteinConst 1 * Real.sqrt (n : ℝ) * M := by
  simpa using lorentz_bernstein_nonneg_deriv_le_const 1 hn c hc hbnd hu

end LorentzInequality

section Witnesses

/-- Active positive witness: for the monomial `X^n = b_{n, n}(X)` (`n ≥ 1`), its Bernstein
coefficients are nonnegative, `|b_{n, n}(u)| ≤ 1` on `[0, 1]`, and at `u = 1 / 2` the weighted
first derivative is strictly positive while obeying Lorentz's `O(√n)` bound. -/
theorem lorentz_bernstein_witness_monomial {n : ℕ} (hn : 1 ≤ n) :
    let c : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
    (∀ k ≤ n, 0 ≤ c k) ∧ (∀ u ∈ Set.Icc (0 : ℝ) 1,
        |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ 1) ∧
      0 < Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) * |(∑ k ∈ Finset.range (n + 1),
            C (c k) * bernsteinPolynomial ℝ n k).derivative.eval (1 / 2 : ℝ)| ∧
      Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) * |(∑ k ∈ Finset.range (n + 1),
            C (c k) * bernsteinPolynomial ℝ n k).derivative.eval (1 / 2 : ℝ)| ≤
        lorentzBernsteinConst 1 * Real.sqrt (n : ℝ) := by
  intro c
  have hsum_eq : ∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k = X ^ n := by
    rw [Finset.sum_congr rfl (g := fun k ↦ if k = n then bernsteinPolynomial ℝ n n else 0)
        fun k _ ↦ by dsimp [c]; split_ifs with hkn <;> simp [hkn],
      Finset.sum_ite_eq' (Finset.range (n + 1)) n,
      ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self n))]; simp [bernsteinPolynomial]
  have hc : ∀ k ≤ n, 0 ≤ c k := fun k _ ↦ by dsimp [c]; split_ifs <;> norm_num
  have hbnd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |(∑ k ∈ Finset.range (n + 1), C (c k) * bernsteinPolynomial ℝ n k).eval u| ≤ 1 :=
    fun u hu ↦ by
      rw [hsum_eq, eval_pow, eval_X, abs_of_nonneg (pow_nonneg hu.1 n)]; exact pow_le_one₀ hu.1 hu.2
  refine ⟨hc, hbnd, ?_, ?_⟩
  · rw [hsum_eq, derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    have hn_pos : (0 : ℝ) < n := by positivity
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num))
      (abs_pos.mpr (mul_ne_zero hn_pos.ne' (pow_ne_zero _ (by norm_num))))
  · simpa using lorentz_bernstein_nonneg_deriv_one_le hn c hc hbnd
      (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc 0 1)

/-- Hypothesis-sharpness witness (necessity of `c_k ≥ 0`): Chebyshev polynomials `T_n` shifted to
`[0, 1]` have Bernstein coefficients of mixed sign, satisfy `|Q_n(u)| ≤ 1` on `[0, 1]`, yet
attain `√(u(1 - u)) |Q_n'(u)| = n` at `u = 1 / 2` for odd `n`, refuting any uniform `C₀ √n` bound
across all `n ≥ 1` when nonnegativity `c_k ≥ 0` is dropped. -/
theorem not_forall_deriv_le_sqrt_without_nonneg :
    ¬ ∃ C₀ > 0, ∀ (n : ℕ), 1 ≤ n → ∀ p : ℝ[X], p.natDegree ≤ n →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, |p.eval u| ≤ 1) → ∀ u ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (u * (1 - u)) * |p.derivative.eval u| ≤ C₀ * Real.sqrt (n : ℝ) := by
  rintro ⟨C₀, hC_pos, hall⟩; obtain ⟨m, hm⟩ := exists_nat_gt C₀
  let n : ℕ := 2 * (m + 1) ^ 2 + 1; let q : ℝ[X] := (Chebyshev.T ℝ n).comp (C 2 * X - 1)
  have hlin_deg : (C 2 * X - 1 : ℝ[X]).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (by simp))
  have hq_deg : q.natDegree ≤ n := by
    dsimp [q]; refine natDegree_comp.trans_le ?_
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; nlinarith
  have hq_bnd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |q.eval u| ≤ 1 := fun u hu ↦ by
    dsimp [q]; rw [eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one]
    exact Chebyshev.abs_eval_T_real_le_one n (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hmid := hall n (Nat.le_add_left 1 _) q hq_deg hq_bnd (1 / 2) ⟨by norm_num, by norm_num⟩
  have hq'_eval : |q.derivative.eval (1 / 2 : ℝ)| = 2 * (n : ℝ) := by
    dsimp [q]; rw [derivative_comp, show (C 2 * X - 1 : ℝ[X]).derivative = C 2 by
      rw [derivative_sub, derivative_C_mul, derivative_X, mul_one, derivative_one, sub_zero],
      eval_mul, eval_comp, eval_sub, eval_mul, eval_C, eval_X, eval_one,
      show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Chebyshev.T_derivative_eq_U, eval_mul,
      Int.cast_natCast, eval_natCast]
    have hU := Chebyshev.U_real_cos (Real.pi / 2) ((n : ℤ) - 1)
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_one] at hU
    have hU0 : |(Chebyshev.U ℝ ((n : ℤ) - 1)).eval 0| = 1 := by
      rw [hU, show ((((n : ℤ) - 1 : ℤ) : ℝ) + 1) * (Real.pi / 2) =
        (((m + 1) ^ 2 : ℕ) : ℝ) * Real.pi + Real.pi / 2 by dsimp [n]; push_cast; ring,
        Real.sin_add_pi_div_two, Real.cos_nat_mul_pi, abs_neg_one_pow]
    rw [abs_mul, abs_mul, hU0, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (Nat.cast_nonneg n), mul_comm]
  rw [show Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
    hq'_eval] at hmid
  have hsn_sq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsn_le_C : Real.sqrt (n : ℝ) ≤ C₀ := by nlinarith [hC_pos]
  have h_gt : C₀ < Real.sqrt (n : ℝ) := lt_of_lt_of_le (by linarith : C₀ < (m + 1 : ℝ))
    (by rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ m + 1)]
        exact Real.sqrt_le_sqrt (by dsimp [n]; push_cast; nlinarith))
  linarith

end Witnesses

end PaperLib.Analysis.Polynomial
