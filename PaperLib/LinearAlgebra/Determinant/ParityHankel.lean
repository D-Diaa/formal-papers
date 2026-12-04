/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OrthogonalPolynomials.ReciprocalFactorial
public import Mathlib.Algebra.Polynomial.Derivative

import PaperLib.LinearAlgebra.Determinant.Cauchy
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Parity-Vanishing Factorial Hankel Matrices

Over a semiring `R` (and for determinants, an arbitrary commutative ring `R`), this module defines
and evaluates the `N × N` parity-vanishing factorial Hankel matrix
`PaperLib.Matrix.parityHankelMatrix R N`, whose `(i, j)`-entry equals `(i + j)! / ((i + j) / 2)!`
when `i + j` is even and `0` when `i + j` is odd. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Exact divisibility and matrix API**: `PaperLib.Nat.factorial_dvd_two_mul_factorial` and
   `PaperLib.Nat.div_two_factorial_dvd_factorial` show that the integer quotients `(2k)! / k!` and
   `n! / (n / 2)!` are exact, and `PaperLib.Nat.two_mul_factorial_div_factorial` expresses
   `(2k)! / k! = 2^k ∏_{j < k} (2j + 1)`.
   The module provides definitional, entrywise, transpose/symmetry, ring-homomorphism, parity-case,
   and leading principal submatrix API for `PaperLib.Matrix.parityHankelMatrix`.
2. **Even/odd block splitting and `(i + j) / 2`-power scaling**: reindexing rows and columns
   simultaneously along `Fin ((N + 1) / 2) ⊕ Fin (N / 2) ≃ Fin N` decomposes
   `parityHankelMatrix R N` into a block-diagonal matrix with even block `parityEvenBlock R
   ((N + 1) / 2)` and odd block `parityOddBlock R (N / 2)`
   (`PaperLib.Matrix.det_parityHankelMatrix_eq_det_evenBlock_mul_det_oddBlock`). For any matrix `A`
   vanishing on odd `i + j`, scaling entry `(i, j)` by `c ^ ((i + j) / 2)` multiplies the
   determinant by `c ^ (N * (N - 1) / 2)` universally over `[CommRing R]`
   (`PaperLib.Matrix.det_pow_half_add_mul_of_odd_eq_zero`,
   `PaperLib.Matrix.det_pow_half_add_mul_parityHankelMatrix`).
3. **Closed-form determinant evaluation**: over `ℚ`, factoring powers of `4` and rising factorials
   `ascPochhammer ℚ` reduces the even and odd blocks via
   `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` and `Matrix.det_vandermonde_natCast` to
   `PaperLib.Nat.superfactorial`, yielding
   `det (parityEvenBlock R m) = ∏ a : Fin m, 2 ^ (2 * a) * (2 * a)!`,
   `det (parityOddBlock R m) = ∏ a : Fin m, 2 ^ (2 * a + 1) * (2 * a + 1)!`, and the closed form
   `det (parityHankelMatrix R N) = 2 ^ (N * (N - 1) / 2) * PaperLib.Nat.superfactorial N`
   (`PaperLib.Matrix.det_parityHankelMatrix`) over every `[CommRing R]` via `ℤ → ℚ` injectivity and
   `Int.castRingHom R`.
4. **Second-derivative Gaussian moment bridge and concrete examples**: connects the scaled matrix
   to the finite Taylor sum `∑ n, ((2 * α)^n * n!)⁻¹ * (derivative^[2 * n] (X ^ (i + j))).eval 0`
   (`PaperLib.Polynomial.iterate_derivative_X_pow_eval_zero`,
   `PaperLib.Matrix.sum_gaussianMomentTerm_eq_parityHankelMatrix`,
   `PaperLib.Matrix.mul_factorial_det_gaussianMomentMatrix`), evaluates `N = 0, 1, 2, 3, 4`
   explicitly (including direct entrywise verification at `N = 3`), and proves characteristic-`2`
   collapse over `[CharP R 2]` for `2 ≤ N` alongside `N = 1` unit sharpness over `ZMod 2`.

## Main definitions

* `PaperLib.Matrix.parityHankelMatrix`: the `N × N` parity-vanishing factorial Hankel matrix over
  `R`.
* `PaperLib.Matrix.parityEvenBlock`: the `m × m` even-index diagonal block with `(p, q)`-entry
  `((2 * (p + q))! / (p + q)! : R)`.
* `PaperLib.Matrix.parityOddBlock`: the `m × m` odd-index diagonal block with `(p, q)`-entry
  `((2 * (p + q + 1))! / (p + q + 1)! : R)`.

## Main results

* `PaperLib.Nat.factorial_dvd_two_mul_factorial`,
  `PaperLib.Nat.div_two_factorial_dvd_factorial`,
  `PaperLib.Nat.two_mul_factorial_div_factorial`: exact factorial divisibility and odd-product
  factorization.
* `PaperLib.Matrix.parityHankelMatrix_apply`, `PaperLib.Matrix.parityHankelMatrix_transpose`,
  `PaperLib.Matrix.parityHankelMatrix_isSymm`, `PaperLib.Matrix.parityHankelMatrix_map`,
  `PaperLib.Matrix.parityHankelMatrix_even`, `PaperLib.Matrix.parityHankelMatrix_odd`,
  `PaperLib.Matrix.parityHankelMatrix_two_mul`, `PaperLib.Matrix.parityHankelMatrix_submatrix_fin`,
  `PaperLib.Matrix.parityEvenBlock_apply`, `PaperLib.Matrix.parityEvenBlock_map`,
  `PaperLib.Matrix.parityOddBlock_apply`, `PaperLib.Matrix.parityOddBlock_map`: matrix API.
* `PaperLib.Matrix.det_parityHankelMatrix_eq_det_evenBlock_mul_det_oddBlock`,
  `PaperLib.Matrix.det_pow_half_add_mul_of_odd_eq_zero`,
  `PaperLib.Matrix.det_pow_half_add_mul_parityHankelMatrix`: even/odd block splitting and
  `(i + j) / 2`-power scaling.
* `PaperLib.Matrix.det_parityEvenBlock`, `PaperLib.Matrix.det_parityOddBlock`,
  `PaperLib.Matrix.det_parityHankelMatrix`, `PaperLib.Matrix.det_parityHankelMatrix_ne_zero`,
  `PaperLib.Matrix.isUnit_parityHankelMatrix_iff`, `PaperLib.Matrix.isUnit_parityHankelMatrix`:
  closed-form determinant evaluations and invertibility criteria.
* `PaperLib.Polynomial.iterate_derivative_X_pow_eval_zero`,
  `PaperLib.Matrix.sum_gaussianMomentTerm_eq_parityHankelMatrix`,
  `PaperLib.Matrix.mul_factorial_det_gaussianMomentMatrix`,
  `PaperLib.Matrix.mul_factorial_det_gaussianMomentMatrix_natCast`: Gaussian moment bridge.
* `PaperLib.Matrix.parityHankelMatrix_fin_three_eq`,
  `PaperLib.Matrix.det_parityHankelMatrix_zero`, `PaperLib.Matrix.det_parityHankelMatrix_one`,
  `PaperLib.Matrix.det_parityHankelMatrix_two`, `PaperLib.Matrix.det_parityHankelMatrix_three`,
  `PaperLib.Matrix.det_parityHankelMatrix_four`,
  `PaperLib.Matrix.det_parityHankelMatrix_eq_zero_of_char_two`: low-order evaluations and
  characteristic-`2` collapse.

## References

* C. Krattenthaler, *Advanced Determinant Calculus*, Sém. Lothar. Combin. **42** (1999), Art. B42q;
  reprinted in *The Andrews Festschrift*, Springer, Berlin, 2001,
  `doi:10.1007/978-3-642-56513-7_17`, `arXiv:math/9902004`.
* C. Krattenthaler, *Advanced determinant calculus: A complement*, Linear Algebra Appl. **411**
  (2005), 68–166, `doi:10.1016/j.laa.2005.06.042`, `arXiv:math/0503507`.
* R. Vein and P. Dale, *Determinants and Their Applications in Mathematical Physics*, Applied
  Mathematical Sciences **134**, Springer, New York, 1999, `doi:10.1007/b98968`.
* D. M. Bressoud, *Proofs and Confirmations: The Story of the Alternating Sign Matrix Conjecture*,
  Cambridge University Press, Cambridge, 1999, `doi:10.1017/cbo9780511613449`.

## Tags

Hankel matrix, determinant, superfactorial, Pochhammer symbol, Vandermonde, Gaussian moments
-/

public section

open PaperLib.Nat

open Finset Matrix
open scoped Nat Matrix

/-! ### 1. Exact factorial divisibility and parity-vanishing Hankel matrix API -/

namespace PaperLib.Nat

/-- For every natural number `k`, `k!` divides `(2 * k)!`. -/
theorem factorial_dvd_two_mul_factorial (k : ℕ) : k ! ∣ (2 * k)! :=
  Nat.factorial_dvd_factorial (by omega)

/-- For every natural number `n`, `(n / 2)!` divides `n!`. -/
theorem div_two_factorial_dvd_factorial (n : ℕ) : (n / 2)! ∣ n ! :=
  Nat.factorial_dvd_factorial (Nat.div_le_self n 2)

private theorem two_mul_factorial_eq_mul_prod (k : ℕ) :
    (2 * k)! = k ! * (2 ^ k * ∏ j ∈ Finset.range k, (2 * j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ, ih, Finset.prod_range_succ, pow_succ]
    ring

/-- Odd-product factorization `(2 * k)! / k! = 2 ^ k * ∏ j ∈ Finset.range k, (2 * j + 1)`. -/
theorem two_mul_factorial_div_factorial (k : ℕ) :
    (2 * k)! / k ! = 2 ^ k * ∏ j ∈ Finset.range k, (2 * j + 1) := by
  rw [two_mul_factorial_eq_mul_prod, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

end PaperLib.Nat

namespace PaperLib.Matrix

section Definition

/-- The `N × N` parity-vanishing factorial Hankel matrix over `R`, whose `(i, j)`-entry equals
`((i + j)! / ((i + j) / 2)! : R)` when `i + j` is even and `0` when `i + j` is odd. -/
@[expose]
def parityHankelMatrix (R : Type*) [Semiring R] (N : ℕ) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if Even (i.1 + j.1) then (((i.1 + j.1)! / ((i.1 + j.1) / 2)! : ℕ) : R) else 0

/-- Entrywise evaluation of `PaperLib.Matrix.parityHankelMatrix`. -/
@[grind =]
theorem parityHankelMatrix_apply (R : Type*) [Semiring R] (N : ℕ) (i j : Fin N) :
    parityHankelMatrix R N i j =
      if Even (i.1 + j.1) then (((i.1 + j.1)! / ((i.1 + j.1) / 2)! : ℕ) : R) else 0 := rfl

/-- `PaperLib.Matrix.parityHankelMatrix` is symmetric. -/
@[simp]
theorem parityHankelMatrix_transpose (R : Type*) [Semiring R] (N : ℕ) :
    (parityHankelMatrix R N)ᵀ = parityHankelMatrix R N := by
  ext i j
  simp [parityHankelMatrix_apply, add_comm]

/-- `PaperLib.Matrix.parityHankelMatrix` satisfies `Matrix.IsSymm`. -/
theorem parityHankelMatrix_isSymm (R : Type*) [Semiring R] (N : ℕ) :
    (parityHankelMatrix R N).IsSymm :=
  parityHankelMatrix_transpose R N

/-- Ring homomorphisms preserve `PaperLib.Matrix.parityHankelMatrix` entrywise. -/
theorem parityHankelMatrix_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (N : ℕ) :
    f.mapMatrix (parityHankelMatrix R N) = parityHankelMatrix S N := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, parityHankelMatrix_apply]
  split_ifs <;> simp

/-- Entry evaluation of `PaperLib.Matrix.parityHankelMatrix` at an even index sum `i + j`. -/
theorem parityHankelMatrix_even {R : Type*} [Semiring R] {N : ℕ} {i j : Fin N}
    (hij : Even (i.1 + j.1)) :
    parityHankelMatrix R N i j = (((i.1 + j.1)! / ((i.1 + j.1) / 2)! : ℕ) : R) := by
  simp [parityHankelMatrix_apply, hij]

/-- Entry vanishing of `PaperLib.Matrix.parityHankelMatrix` at an odd index sum `i + j`. -/
theorem parityHankelMatrix_odd {R : Type*} [Semiring R] {N : ℕ} {i j : Fin N}
    (hij : Odd (i.1 + j.1)) :
    parityHankelMatrix R N i j = 0 := by
  simp [parityHankelMatrix_apply, Nat.not_even_iff_odd.mpr hij]

/-- Odd-product representation of an even-sum entry of `PaperLib.Matrix.parityHankelMatrix`. -/
theorem parityHankelMatrix_two_mul {R : Type*} [Semiring R] {N : ℕ} {i j : Fin N}
    (hij : Even (i.1 + j.1)) :
    parityHankelMatrix R N i j =
      ((2 ^ ((i.1 + j.1) / 2) *
        ∏ k ∈ Finset.range ((i.1 + j.1) / 2), (2 * k + 1) : ℕ) : R) := by
  rw [parityHankelMatrix_even hij, ← PaperLib.Nat.two_mul_factorial_div_factorial,
    Nat.two_mul_div_two_of_even hij]

/-- Restricting `PaperLib.Matrix.parityHankelMatrix R N` to a leading `M × M` principal submatrix
(`M ≤ N`) recovers `PaperLib.Matrix.parityHankelMatrix R M`. -/
theorem parityHankelMatrix_submatrix_fin (R : Type*) [Semiring R] {M N : ℕ} (hMN : M ≤ N) :
    (parityHankelMatrix R N).submatrix (Fin.castLE hMN) (Fin.castLE hMN) =
      parityHankelMatrix R M := by
  ext i j
  simp [parityHankelMatrix_apply]

end Definition

/-! ### 2. Even/odd block splitting and `(i + j) / 2`-power scaling -/

section BlockSplitting

/-- Even-index diagonal block of `PaperLib.Matrix.parityHankelMatrix`, of size `m × m` with
`(p, q)`-entry `((2 * (p + q))! / (p + q)! : R)`. -/
@[expose]
def parityEvenBlock (R : Type*) [Semiring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun p q ↦ (((2 * (p.1 + q.1))! / (p.1 + q.1)! : ℕ) : R)

/-- Entrywise evaluation of `PaperLib.Matrix.parityEvenBlock`. -/
@[grind =]
theorem parityEvenBlock_apply (R : Type*) [Semiring R] (m : ℕ) (p q : Fin m) :
    parityEvenBlock R m p q = (((2 * (p.1 + q.1))! / (p.1 + q.1)! : ℕ) : R) := rfl

/-- Ring homomorphisms preserve `PaperLib.Matrix.parityEvenBlock`. -/
theorem parityEvenBlock_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    f.mapMatrix (parityEvenBlock R m) = parityEvenBlock S m := by
  ext p q
  simp [parityEvenBlock_apply]

/-- Odd-index diagonal block of `PaperLib.Matrix.parityHankelMatrix`, of size `m × m` with
`(p, q)`-entry `((2 * (p + q + 1))! / (p + q + 1)! : R)`. -/
@[expose]
def parityOddBlock (R : Type*) [Semiring R] (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun p q ↦ (((2 * (p.1 + q.1 + 1))! / (p.1 + q.1 + 1)! : ℕ) : R)

/-- Entrywise evaluation of `PaperLib.Matrix.parityOddBlock`. -/
@[grind =]
theorem parityOddBlock_apply (R : Type*) [Semiring R] (m : ℕ) (p q : Fin m) :
    parityOddBlock R m p q = (((2 * (p.1 + q.1 + 1))! / (p.1 + q.1 + 1)! : ℕ) : R) := rfl

/-- Ring homomorphisms preserve `PaperLib.Matrix.parityOddBlock`. -/
theorem parityOddBlock_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (m : ℕ) :
    f.mapMatrix (parityOddBlock R m) = parityOddBlock S m := by
  ext p q
  simp [parityOddBlock_apply]

private def evenOddFinEquiv (N : ℕ) : Fin ((N + 1) / 2) ⊕ Fin (N / 2) ≃ Fin N where
  toFun := Sum.elim (fun p ↦ ⟨2 * p.1, by omega⟩) (fun q ↦ ⟨2 * q.1 + 1, by omega⟩)
  invFun i :=
    if _h : i.1 % 2 = 0 then Sum.inl ⟨i.1 / 2, by omega⟩ else Sum.inr ⟨i.1 / 2, by omega⟩
  left_inv x := by
    rcases x with p | q <;> dsimp <;> split_ifs with h
    · congr 1; ext; dsimp; omega
    · omega
    · omega
    · congr 1; ext; dsimp; omega
  right_inv i := by
    dsimp
    split_ifs with h <;> dsimp <;> ext <;> dsimp <;> omega

private theorem evenOddFinEquiv_inl (N : ℕ) (p : Fin ((N + 1) / 2)) :
    (evenOddFinEquiv N (.inl p)).1 = 2 * p.1 := rfl

private theorem evenOddFinEquiv_inr (N : ℕ) (q : Fin (N / 2)) :
    (evenOddFinEquiv N (.inr q)).1 = 2 * q.1 + 1 := rfl

private theorem odd_evenOddFinEquiv_inl_inr (N : ℕ)
    (p : Fin ((N + 1) / 2)) (s : Fin (N / 2)) :
    Odd ((evenOddFinEquiv N (.inl p)).1 + (evenOddFinEquiv N (.inr s)).1) := by
  refine ⟨p.1 + s.1, ?_⟩
  simp only [evenOddFinEquiv_inl, evenOddFinEquiv_inr]
  omega

private theorem odd_evenOddFinEquiv_inr_inl (N : ℕ)
    (q : Fin (N / 2)) (r : Fin ((N + 1) / 2)) :
    Odd ((evenOddFinEquiv N (.inr q)).1 + (evenOddFinEquiv N (.inl r)).1) := by
  refine ⟨q.1 + r.1, ?_⟩
  simp only [evenOddFinEquiv_inr, evenOddFinEquiv_inl]
  omega

private theorem parityHankelMatrix_submatrix_evenOdd (R : Type*) [Semiring R] (N : ℕ) :
    (parityHankelMatrix R N).submatrix (evenOddFinEquiv N) (evenOddFinEquiv N) =
      Matrix.fromBlocks (parityEvenBlock R ((N + 1) / 2)) 0 0 (parityOddBlock R (N / 2)) := by
  ext (p | q) (r | s)
  · rw [submatrix_apply, fromBlocks_apply₁₁, parityEvenBlock_apply, parityHankelMatrix_even]
    · rw [evenOddFinEquiv_inl, evenOddFinEquiv_inl,
        show 2 * p.1 + 2 * r.1 = 2 * (p.1 + r.1) by omega, Nat.mul_div_right _ (by omega)]
    · rw [evenOddFinEquiv_inl, evenOddFinEquiv_inl, ← mul_add]
      exact even_two_mul _
  · rw [submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
    exact parityHankelMatrix_odd (odd_evenOddFinEquiv_inl_inr N p s)
  · rw [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
    exact parityHankelMatrix_odd (odd_evenOddFinEquiv_inr_inl N q r)
  · rw [submatrix_apply, fromBlocks_apply₂₂, parityOddBlock_apply, parityHankelMatrix_even]
    · rw [evenOddFinEquiv_inr, evenOddFinEquiv_inr,
        show 2 * q.1 + 1 + (2 * s.1 + 1) = 2 * (q.1 + s.1 + 1) by omega,
        Nat.mul_div_right _ (by omega)]
    · rw [evenOddFinEquiv_inr, evenOddFinEquiv_inr,
        show 2 * q.1 + 1 + (2 * s.1 + 1) = 2 * (q.1 + s.1 + 1) by omega]
      exact even_two_mul _

/-- Block-diagonal factorization of `det (parityHankelMatrix R N)` into the product of the even
and odd index block determinants over any commutative ring `R`. -/
theorem det_parityHankelMatrix_eq_det_evenBlock_mul_det_oddBlock
    (R : Type*) [CommRing R] (N : ℕ) :
    (parityHankelMatrix R N).det =
      (parityEvenBlock R ((N + 1) / 2)).det * (parityOddBlock R (N / 2)).det := by
  rw [← Matrix.det_submatrix_equiv_self (evenOddFinEquiv N), parityHankelMatrix_submatrix_evenOdd,
    Matrix.det_fromBlocks_zero₂₁]

private theorem two_mul_sum_fin_val (m : ℕ) :
    2 * ∑ p : Fin m, p.1 = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih, Nat.add_sub_cancel]
    rcases m with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private theorem half_succ_mul_pred_add_half_sq (N : ℕ) :
    (N + 1) / 2 * ((N + 1) / 2 - 1) + (N / 2) ^ 2 = N * (N - 1) / 2 := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k) / 2 = k := by omega
    rw [h1, h2]
    rcases k with _ | m
    · simp
    · have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h3 : 2 * (m + 1) * (2 * (m + 1) - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
        rw [hsub]
        ring
      rw [h3, Nat.mul_div_right _ (by omega)]
      simp only [Nat.add_sub_cancel]
      ring
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have h3 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      rw [hsub]
      ring
    rw [h1, h2, h3, Nat.mul_div_right _ (by omega)]
    simp only [Nat.add_sub_cancel]
    ring

/-- Universal `(i + j) / 2`-power scaling law for any `N × N` matrix over a commutative ring `R`
whose entries vanish whenever `i + j` is odd: scaling entry `(i, j)` by `c ^ ((i + j) / 2)`
multiplies the determinant by `c ^ (N * (N - 1) / 2)`. -/
theorem det_pow_half_add_mul_of_odd_eq_zero {R : Type*} [CommRing R] {N : ℕ} (c : R)
    {A : Matrix (Fin N) (Fin N) R} (hA : ∀ i j : Fin N, Odd (i.1 + j.1) → A i j = 0) :
    (Matrix.of fun i j : Fin N ↦ c ^ ((i.1 + j.1) / 2) * A i j).det =
      c ^ (N * (N - 1) / 2) * A.det := by
  let e := evenOddFinEquiv N
  let B : Matrix (Fin N) (Fin N) R := Matrix.of fun i j : Fin N ↦ c ^ ((i.1 + j.1) / 2) * A i j
  let AE : Matrix (Fin ((N + 1) / 2)) (Fin ((N + 1) / 2)) R :=
    Matrix.of fun p r ↦ A (e (.inl p)) (e (.inl r))
  let AO : Matrix (Fin (N / 2)) (Fin (N / 2)) R :=
    Matrix.of fun q s ↦ A (e (.inr q)) (e (.inr s))
  let BE : Matrix (Fin ((N + 1) / 2)) (Fin ((N + 1) / 2)) R :=
    Matrix.of fun p r ↦ c ^ p.1 * (c ^ r.1 * AE p r)
  let BO : Matrix (Fin (N / 2)) (Fin (N / 2)) R :=
    Matrix.of fun q s ↦ c ^ q.1 * (c ^ s.1 * (c * AO q s))
  -- Step 1: Put `A` and the scaled matrix `B` into even/odd block-diagonal form.
  have hA_blocks : A.submatrix e e = Matrix.fromBlocks AE 0 0 AO := by
    ext (p | q) (r | s)
    · rfl
    · simp only [submatrix_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hA _ _ (odd_evenOddFinEquiv_inl_inr N p s)
    · simp only [submatrix_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hA _ _ (odd_evenOddFinEquiv_inr_inl N q r)
    · rfl
  have hB_blocks : B.submatrix e e = Matrix.fromBlocks BE 0 0 BO := by
    ext (p | q) (r | s)
    · simp only [B, submatrix_apply, Matrix.of_apply, fromBlocks_apply₁₁, BE, AE,
        e, evenOddFinEquiv_inl]
      rw [show (2 * p.1 + 2 * r.1) / 2 = p.1 + r.1 by omega, pow_add]
      ring
    · simp only [B, submatrix_apply, Matrix.of_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hA _ _ (odd_evenOddFinEquiv_inl_inr N p s), mul_zero]
    · simp only [B, submatrix_apply, Matrix.of_apply, fromBlocks_apply₂₁, Matrix.zero_apply]
      rw [hA _ _ (odd_evenOddFinEquiv_inr_inl N q r), mul_zero]
    · simp only [B, submatrix_apply, Matrix.of_apply, fromBlocks_apply₂₂, BO, AO,
        e, evenOddFinEquiv_inr]
      rw [show (2 * q.1 + 1 + (2 * s.1 + 1)) / 2 = q.1 + s.1 + 1 by omega, pow_succ, pow_add]
      ring
  -- Step 2: Factor row and column powers of `c` out of the even and odd blocks.
  have hBE_det : BE.det = c ^ ((N + 1) / 2 * ((N + 1) / 2 - 1)) * AE.det := by
    have hrow : (Matrix.of fun p r : Fin ((N + 1) / 2) ↦ c ^ r.1 * AE p r).det =
        (∏ r : Fin ((N + 1) / 2), c ^ r.1) * AE.det :=
      Matrix.det_mul_row (fun r : Fin ((N + 1) / 2) ↦ c ^ r.1) AE
    have hcol : BE.det =
        (∏ p : Fin ((N + 1) / 2), c ^ p.1) *
          (Matrix.of fun p r : Fin ((N + 1) / 2) ↦ c ^ r.1 * AE p r).det :=
      Matrix.det_mul_column (fun p : Fin ((N + 1) / 2) ↦ c ^ p.1) _
    rw [hcol, hrow, ← mul_assoc, Finset.prod_pow_eq_pow_sum, ← pow_add, ← two_mul,
      two_mul_sum_fin_val]
  have hBO_det : BO.det = c ^ ((N / 2) ^ 2) * AO.det := by
    have hsmul : (Matrix.of fun q s : Fin (N / 2) ↦ c * AO q s).det =
        c ^ (N / 2) * AO.det := by
      change (c • AO).det = c ^ (N / 2) * AO.det
      rw [Matrix.det_smul, Fintype.card_fin]
    have hrow : (Matrix.of fun q s : Fin (N / 2) ↦ c ^ s.1 * (c * AO q s)).det =
        (∏ s : Fin (N / 2), c ^ s.1) * (Matrix.of fun q s : Fin (N / 2) ↦ c * AO q s).det :=
      Matrix.det_mul_row (fun s : Fin (N / 2) ↦ c ^ s.1) (Matrix.of fun q s ↦ c * AO q s)
    have hcol : BO.det =
        (∏ q : Fin (N / 2), c ^ q.1) *
          (Matrix.of fun q s : Fin (N / 2) ↦ c ^ s.1 * (c * AO q s)).det :=
      Matrix.det_mul_column (fun q : Fin (N / 2) ↦ c ^ q.1) _
    rw [hcol, hrow, hsmul, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← mul_assoc, ← pow_add,
      ← two_mul, two_mul_sum_fin_val, ← pow_add]
    congr 2
    rcases N / 2 with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  -- Step 3: Recombine the block determinants and total exponent.
  have hAdet : A.det = AE.det * AO.det := by
    rw [← Matrix.det_submatrix_equiv_self e A, hA_blocks, Matrix.det_fromBlocks_zero₂₁]
  have hBdet : B.det = BE.det * BO.det := by
    rw [← Matrix.det_submatrix_equiv_self e B, hB_blocks, Matrix.det_fromBlocks_zero₂₁]
  change B.det = c ^ (N * (N - 1) / 2) * A.det
  rw [hBdet, hBE_det, hBO_det, hAdet]
  calc
    c ^ ((N + 1) / 2 * ((N + 1) / 2 - 1)) * AE.det * (c ^ ((N / 2) ^ 2) * AO.det)
        = (c ^ ((N + 1) / 2 * ((N + 1) / 2 - 1)) * c ^ ((N / 2) ^ 2)) * (AE.det * AO.det) := by
          ring
    _ = c ^ ((N + 1) / 2 * ((N + 1) / 2 - 1) + (N / 2) ^ 2) * (AE.det * AO.det) := by
          rw [pow_add]
    _ = c ^ (N * (N - 1) / 2) * (AE.det * AO.det) := by
          rw [half_succ_mul_pred_add_half_sq]

/-- Specialization of `PaperLib.Matrix.det_pow_half_add_mul_of_odd_eq_zero` to
`PaperLib.Matrix.parityHankelMatrix R N`. -/
theorem det_pow_half_add_mul_parityHankelMatrix {R : Type*} [CommRing R] (N : ℕ) (c : R) :
    (Matrix.of fun i j : Fin N ↦ c ^ ((i.1 + j.1) / 2) * parityHankelMatrix R N i j).det =
      c ^ (N * (N - 1) / 2) * (parityHankelMatrix R N).det :=
  det_pow_half_add_mul_of_odd_eq_zero c fun _ _ hij ↦ parityHankelMatrix_odd hij

end BlockSplitting

/-! ### 3. Pochhammer-Vandermonde determinant evaluation and closed-form proof -/

section Determinant

private theorem ascPochhammer_eval_add {S : Type*} [CommSemiring S] (a b : ℕ) (c : S) :
    (ascPochhammer S (a + b)).eval c =
      (ascPochhammer S a).eval c * (ascPochhammer S b).eval (c + (a : S)) := by
  have h := congrArg (Polynomial.eval c) (ascPochhammer_mul S a b)
  simpa [Polynomial.eval_mul, Polynomial.eval_comp] using h.symm

private theorem two_mul_factorial_div_factorial_cast_rat (m : ℕ) :
    (((2 * m)! / m ! : ℕ) : ℚ) = (4 : ℚ) ^ m * (ascPochhammer ℚ m).eval (1 / 2) := by
  rw [PaperLib.Nat.two_mul_factorial_div_factorial m, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_prod]
  have hp : (ascPochhammer ℚ m).eval (1 / 2) =
      ∏ j ∈ Finset.range m, ((1 / 2 : ℚ) + (j : ℚ)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, Finset.prod_range_succ, ih]
  rw [hp, show (4 : ℚ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
  congr 1
  have h2m : (2 : ℚ) ^ m = ∏ _j ∈ Finset.range m, (2 : ℚ) := by simp
  rw [h2m, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private theorem two_mul_succ_factorial_div_succ_factorial_cast_rat (m : ℕ) :
    (((2 * (m + 1))! / (m + 1)! : ℕ) : ℚ) =
      2 * (4 : ℚ) ^ m * (ascPochhammer ℚ m).eval (3 / 2) := by
  rw [two_mul_factorial_div_factorial_cast_rat (m + 1), show m + 1 = 1 + m by omega,
    ascPochhammer_eval_add]
  simp only [ascPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  ring_nf

private noncomputable def pochhammerHankelRat (c : ℚ) (m : ℕ) : Matrix (Fin m) (Fin m) ℚ :=
  Matrix.of fun a b ↦ (4 : ℚ) ^ (a.1 + b.1) * (ascPochhammer ℚ (a.1 + b.1)).eval c

private theorem det_pochhammerHankelRat (c : ℚ) (m : ℕ) :
    (pochhammerHankelRat c m).det =
      (∏ a : Fin m, (4 : ℚ) ^ (2 * a.1) * (ascPochhammer ℚ a.1).eval c) *
        (PaperLib.Nat.superfactorial m : ℚ) := by
  have hsplit : pochhammerHankelRat c m =
      Matrix.of fun a b : Fin m ↦
        ((4 : ℚ) ^ a.1 * (ascPochhammer ℚ a.1).eval c) *
          ((4 : ℚ) ^ b.1 * (ascPochhammer ℚ b.1).eval ((a.1 : ℚ) + c)) := by
    ext a b
    simp only [pochhammerHankelRat, Matrix.of_apply, pow_add, ascPochhammer_eval_add,
      add_comm c (a.1 : ℚ)]
    ring
  have hcol := Matrix.det_mul_column
    (fun a : Fin m ↦ (4 : ℚ) ^ a.1 * (ascPochhammer ℚ a.1).eval c)
    (Matrix.of fun a b : Fin m ↦
      (4 : ℚ) ^ b.1 * (ascPochhammer ℚ b.1).eval ((a.1 : ℚ) + c))
  have hrow := Matrix.det_mul_row
    (fun b : Fin m ↦ (4 : ℚ) ^ b.1)
    (Matrix.of fun a b : Fin m ↦ (ascPochhammer ℚ b.1).eval ((a.1 : ℚ) + c))
  simp only [Matrix.of_apply] at hcol hrow
  rw [hsplit, hcol, hrow]
  have hvand :
      (Matrix.of fun a b : Fin m ↦ (ascPochhammer ℚ b.1).eval ((a.1 : ℚ) + c)).det =
        (PaperLib.Nat.superfactorial m : ℚ) := by
    rw [← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
      (fun a : Fin m ↦ (a.1 : ℚ) + c)
      (fun b : Fin m ↦ ascPochhammer ℚ b.1)
      (fun b ↦ ascPochhammer_natDegree ℚ b.1)
      (fun b ↦ monic_ascPochhammer ℚ b.1),
      Matrix.det_vandermonde_add, Matrix.det_vandermonde_natCast, PaperLib.Nat.superfactorial_def,
      Nat.cast_prod, Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k ! : ℚ)) m]
  rw [hvand, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [two_mul, pow_add]
  ring

private theorem parityEvenBlock_rat_eq (m : ℕ) :
    parityEvenBlock ℚ m = pochhammerHankelRat (1 / 2) m := by
  ext p q
  simp only [parityEvenBlock_apply, pochhammerHankelRat, Matrix.of_apply]
  exact two_mul_factorial_div_factorial_cast_rat (p.1 + q.1)

private theorem parityOddBlock_rat_eq (m : ℕ) :
    parityOddBlock ℚ m = (2 : ℚ) • pochhammerHankelRat (3 / 2) m := by
  ext p q
  simp only [parityOddBlock_apply, Matrix.smul_apply, smul_eq_mul, pochhammerHankelRat,
    Matrix.of_apply]
  rw [two_mul_succ_factorial_div_succ_factorial_cast_rat (p.1 + q.1)]
  ring

private theorem det_parityEvenBlock_rat (m : ℕ) :
    (parityEvenBlock ℚ m).det =
      ∏ a : Fin m, ((2 : ℚ) ^ (2 * a.1) * ((2 * a.1)! : ℚ)) := by
  rw [parityEvenBlock_rat_eq, det_pochhammerHankelRat, PaperLib.Nat.superfactorial_def,
    Nat.cast_prod, ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k ! : ℚ)) m,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hfac : (((2 * a.1)! / a.1 ! : ℕ) : ℚ) * (a.1 ! : ℚ) = ((2 * a.1)! : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (PaperLib.Nat.factorial_dvd_two_mul_factorial a.1)
  have h4 : (4 : ℚ) ^ a.1 = (2 : ℚ) ^ (2 * a.1) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  calc
    (4 : ℚ) ^ (2 * a.1) * (ascPochhammer ℚ a.1).eval (1 / 2) * (a.1 ! : ℚ)
        = (4 : ℚ) ^ a.1 * ((4 : ℚ) ^ a.1 * (ascPochhammer ℚ a.1).eval (1 / 2)) * (a.1 ! : ℚ) := by
          rw [two_mul, pow_add]; ring
    _ = (2 : ℚ) ^ (2 * a.1) * ((((2 * a.1)! / a.1 ! : ℕ) : ℚ) * (a.1 ! : ℚ)) := by
          rw [← two_mul_factorial_div_factorial_cast_rat a.1, h4, mul_assoc]
    _ = (2 : ℚ) ^ (2 * a.1) * ((2 * a.1)! : ℚ) := by rw [hfac]

private theorem two_mul_succ_factorial_div_mul_factorial (a : ℕ) :
    ((2 * (a + 1))! / (a + 1)!) * a ! = 2 * (2 * a + 1)! := by
  apply Nat.mul_right_cancel (Nat.succ_pos a)
  calc
    ((2 * (a + 1))! / (a + 1)!) * a ! * (a + 1)
        = ((2 * (a + 1))! / (a + 1)!) * (a + 1)! := by
          rw [Nat.factorial_succ]; ring
    _ = (2 * (a + 1))! :=
          Nat.div_mul_cancel (PaperLib.Nat.factorial_dvd_two_mul_factorial (a + 1))
    _ = (2 * a + 2) * (2 * a + 1)! := by
          rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, Nat.factorial_succ]
    _ = 2 * (2 * a + 1)! * (a + 1) := by ring

private theorem det_parityOddBlock_rat (m : ℕ) :
    (parityOddBlock ℚ m).det =
      ∏ a : Fin m, ((2 : ℚ) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : ℚ)) := by
  rw [parityOddBlock_rat_eq, Matrix.det_smul, Fintype.card_fin, det_pochhammerHankelRat,
    PaperLib.Nat.superfactorial_def, Nat.cast_prod,
    ← Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ (k ! : ℚ)) m, ← Finset.prod_mul_distrib,
    show (2 : ℚ) ^ m = ∏ _a : Fin m, (2 : ℚ) by simp, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  have hfac : (((2 * (a.1 + 1))! / (a.1 + 1)! : ℕ) : ℚ) * (a.1 ! : ℚ) =
      2 * ((2 * a.1 + 1)! : ℚ) := by
    exact_mod_cast two_mul_succ_factorial_div_mul_factorial a.1
  have h4 : (4 : ℚ) ^ a.1 = (2 : ℚ) ^ (2 * a.1) := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm]
  calc
    (2 : ℚ) * ((4 : ℚ) ^ (2 * a.1) * (ascPochhammer ℚ a.1).eval (3 / 2) * (a.1 ! : ℚ))
        = (4 : ℚ) ^ a.1 * (2 * (4 : ℚ) ^ a.1 * (ascPochhammer ℚ a.1).eval (3 / 2)) *
            (a.1 ! : ℚ) := by
          rw [show 2 * a.1 = a.1 + a.1 by ring, pow_add]; ring
    _ = (2 : ℚ) ^ (2 * a.1) * ((((2 * (a.1 + 1))! / (a.1 + 1)! : ℕ) : ℚ) * (a.1 ! : ℚ)) := by
          rw [← two_mul_succ_factorial_div_succ_factorial_cast_rat a.1, h4, mul_assoc]
    _ = (2 : ℚ) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : ℚ) := by
          rw [hfac, pow_succ]; ring

/-- Closed-form determinant of the `m × m` even index block `PaperLib.Matrix.parityEvenBlock R m`
over any commutative ring `R`:
`det (parityEvenBlock R m) = ∏ a : Fin m, 2 ^ (2 * a) * (2 * a)!`. -/
theorem det_parityEvenBlock (R : Type*) [CommRing R] (m : ℕ) :
    (parityEvenBlock R m).det =
      ∏ a : Fin m, ((2 : R) ^ (2 * a.1) * ((2 * a.1)! : R)) := by
  have hz : (parityEvenBlock ℤ m).det =
      ∏ a : Fin m, ((2 : ℤ) ^ (2 * a.1) * ((2 * a.1)! : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) (parityEvenBlock ℤ m).det =
      (Int.castRingHom ℚ) (∏ a : Fin m, ((2 : ℤ) ^ (2 * a.1) * ((2 * a.1)! : ℤ)))
    rw [(Int.castRingHom ℚ).map_det, parityEvenBlock_map, det_parityEvenBlock_rat]
    simp
  have hR := congrArg (Int.castRingHom R) hz
  rw [(Int.castRingHom R).map_det, parityEvenBlock_map] at hR
  simpa using hR

/-- Closed-form determinant of the `m × m` odd index block `PaperLib.Matrix.parityOddBlock R m`
over any commutative ring `R`:
`det (parityOddBlock R m) = ∏ a : Fin m, 2 ^ (2 * a + 1) * (2 * a + 1)!`. -/
theorem det_parityOddBlock (R : Type*) [CommRing R] (m : ℕ) :
    (parityOddBlock R m).det =
      ∏ a : Fin m, ((2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)) := by
  have hz : (parityOddBlock ℤ m).det =
      ∏ a : Fin m, ((2 : ℤ) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : ℤ)) := by
    apply Int.cast_injective (α := ℚ)
    change (Int.castRingHom ℚ) (parityOddBlock ℤ m).det =
      (Int.castRingHom ℚ) (∏ a : Fin m, ((2 : ℤ) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : ℤ)))
    rw [(Int.castRingHom ℚ).map_det, parityOddBlock_map, det_parityOddBlock_rat]
    simp
  have hR := congrArg (Int.castRingHom R) hz
  rw [(Int.castRingHom R).map_det, parityOddBlock_map] at hR
  simpa using hR

private theorem succ_mul_self_div_two (N : ℕ) :
    (N + 1) * N / 2 = N * (N - 1) / 2 + N := by
  rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
  · rcases k with _ | m
    · simp
    · have h1 : (2 * (m + 1) + 1) * (2 * (m + 1)) = 2 * ((2 * (m + 1) + 1) * (m + 1)) := by
        ring
      have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      have h2 : 2 * (m + 1) * (2 * (m + 1) - 1) = 2 * ((m + 1) * (2 * m + 1)) := by
        rw [hsub]
        ring
      rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      ring
  · have h1 : (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
    have hsub : 2 * k + 1 - 1 = 2 * k := by omega
    have h2 : (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) := by
      rw [hsub]
      ring
    rw [h1, h2, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
    ring

/-- Closed-form determinant of `PaperLib.Matrix.parityHankelMatrix R N` over every commutative ring
`R`: `det (parityHankelMatrix R N) = 2 ^ (N * (N - 1) / 2) * PaperLib.Nat.superfactorial N`. -/
theorem det_parityHankelMatrix (R : Type*) [CommRing R] (N : ℕ) :
    (parityHankelMatrix R N).det =
      (2 : R) ^ (N * (N - 1) / 2) * (PaperLib.Nat.superfactorial N : R) := by
  induction N with
  | zero => simp
  | succ N ih =>
    -- Step 1: Expand both sides via even/odd block splitting and the superfactorial recurrence.
    rw [det_parityHankelMatrix_eq_det_evenBlock_mul_det_oddBlock, det_parityEvenBlock,
      det_parityOddBlock]
    rw [det_parityHankelMatrix_eq_det_evenBlock_mul_det_oddBlock, det_parityEvenBlock,
      det_parityOddBlock] at ih
    rw [Nat.add_sub_cancel, succ_mul_self_div_two, pow_add, superfactorial_succ, Nat.cast_mul]
    -- Step 2: Peel off the new last factor from the even block (N even) or odd block (N odd).
    rcases Nat.even_or_odd' N with ⟨k, rfl | rfl⟩
    · have hk1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hk2 : (2 * k + 1) / 2 = k := by omega
      have hk3 : (2 * k) / 2 = k := by omega
      rw [hk1, hk2, Fin.prod_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [hk2, hk3] at ih
      calc
        (∏ a : Fin k, (2 : R) ^ (2 * a.1) * ((2 * a.1)! : R)) *
            ((2 : R) ^ (2 * k) * ((2 * k)! : R)) *
            ∏ a : Fin k, (2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)
            = ((∏ a : Fin k, (2 : R) ^ (2 * a.1) * ((2 * a.1)! : R)) *
                ∏ a : Fin k, (2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)) *
                ((2 : R) ^ (2 * k) * ((2 * k)! : R)) := by ring
        _ = (2 : R) ^ (2 * k * (2 * k - 1) / 2) * (PaperLib.Nat.superfactorial (2 * k) : R) *
              ((2 : R) ^ (2 * k) * ((2 * k)! : R)) := by rw [ih]
        _ = (2 : R) ^ (2 * k * (2 * k - 1) / 2) * (2 : R) ^ (2 * k) *
              ((PaperLib.Nat.superfactorial (2 * k) : R) * ((2 * k)! : R)) := by ring
    · have hk1 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
      have hk2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hk3 : (2 * k + 1) / 2 = k := by omega
      rw [hk1, hk2]
      rw [Fin.prod_univ_castSucc (f := fun a : Fin (k + 1) ↦
        (2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)), Fin.val_last]
      simp only [Fin.val_castSucc]
      rw [hk2, hk3] at ih
      calc
        (∏ a : Fin (k + 1), (2 : R) ^ (2 * a.1) * ((2 * a.1)! : R)) *
            ((∏ a : Fin k, (2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)) *
              ((2 : R) ^ (2 * k + 1) * ((2 * k + 1)! : R)))
            = ((∏ a : Fin (k + 1), (2 : R) ^ (2 * a.1) * ((2 * a.1)! : R)) *
                ∏ a : Fin k, (2 : R) ^ (2 * a.1 + 1) * ((2 * a.1 + 1)! : R)) *
                ((2 : R) ^ (2 * k + 1) * ((2 * k + 1)! : R)) := by ring
        _ = (2 : R) ^ ((2 * k + 1) * (2 * k + 1 - 1) / 2) *
              (PaperLib.Nat.superfactorial (2 * k + 1) : R) *
              ((2 : R) ^ (2 * k + 1) * ((2 * k + 1)! : R)) := by rw [ih]
        _ = (2 : R) ^ ((2 * k + 1) * (2 * k + 1 - 1) / 2) * (2 : R) ^ (2 * k + 1) *
              ((PaperLib.Nat.superfactorial (2 * k + 1) : R) * ((2 * k + 1)! : R)) := by ring

/-- Over any integral domain of characteristic zero, `PaperLib.Matrix.parityHankelMatrix R N` has
nonzero determinant. -/
theorem det_parityHankelMatrix_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (N : ℕ) : (parityHankelMatrix R N).det ≠ 0 := by
  rw [det_parityHankelMatrix]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (PaperLib.Nat.superfactorial_ne_zero N))

/-- Characterization of invertibility of `PaperLib.Matrix.parityHankelMatrix R N` over any
commutative ring `R`. -/
theorem isUnit_parityHankelMatrix_iff (R : Type*) [CommRing R] (N : ℕ) :
    IsUnit (parityHankelMatrix R N) ↔
      IsUnit ((2 : R) ^ (N * (N - 1) / 2) * (PaperLib.Nat.superfactorial N : R)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_parityHankelMatrix]

/-- Over any field of characteristic zero, `PaperLib.Matrix.parityHankelMatrix K N` is
invertible. -/
theorem isUnit_parityHankelMatrix {K : Type*} [Field K] [CharZero K] (N : ℕ) :
    IsUnit (parityHankelMatrix K N) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact det_parityHankelMatrix_ne_zero N

end Determinant

end PaperLib.Matrix

/-! ### 4. Second-derivative Gaussian moment bridge and concrete examples -/

namespace PaperLib.Polynomial

/-- Evaluating the `k`-th iterated derivative of `X ^ m` at `0` yields `m!` when `k = m` and `0`
otherwise, over any commutative ring `R`. -/
theorem iterate_derivative_X_pow_eval_zero (R : Type*) [CommRing R] (k m : ℕ) :
    (Polynomial.derivative^[k] ((Polynomial.X : Polynomial R) ^ m)).eval 0 =
      if k = m then (m ! : R) else 0 := by
  rw [Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  split_ifs with hkm
  · subst hkm
    simp [Nat.descFactorial_self]
  · rcases lt_trichotomy k m with hlt | heq | hgt
    · have hpos : 0 < m - k := Nat.sub_pos_of_lt hlt
      rw [zero_pow hpos.ne', mul_zero]
    · exact absurd heq hkm
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt, Nat.cast_zero, zero_mul]

end PaperLib.Polynomial

namespace PaperLib.Matrix

section GaussianMoments

/-- Over a field `K` of characteristic zero and any nonzero `c : K`, the finite second-derivative
Taylor sum evaluating `∑ n, (c ^ n * n!)⁻¹ * d^{2n}/dx^{2n} (x^{i+j})|_{x=0}` equals the
`c⁻¹ ^ ((i + j) / 2)`-rescaled entry of `PaperLib.Matrix.parityHankelMatrix K N`. -/
theorem sum_gaussianMomentTerm_eq_parityHankelMatrix
    {K : Type*} [Field K] [CharZero K] {c : K} (hc : c ≠ 0) (N : ℕ) (i j : Fin N) :
    (∑ n ∈ Finset.range (i.1 + j.1 + 1),
      (c ^ n * (n ! : K))⁻¹ *
        (Polynomial.derivative^[2 * n] ((Polynomial.X : Polynomial K) ^ (i.1 + j.1))).eval 0) =
      c⁻¹ ^ ((i.1 + j.1) / 2) * parityHankelMatrix K N i j := by
  simp_rw [PaperLib.Polynomial.iterate_derivative_X_pow_eval_zero]
  by_cases hev : Even (i.1 + j.1)
  · rw [parityHankelMatrix_even hev]
    set k := (i.1 + j.1) / 2
    have h2k : 2 * k = i.1 + j.1 := Nat.two_mul_div_two_of_even hev
    have hk_mem : k ∈ Finset.range (i.1 + j.1 + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k]
    · simp only [h2k, ↓reduceIte]
      have hfac : ((i.1 + j.1)! : K) = (k ! : K) * (((i.1 + j.1)! / k ! : ℕ) : K) := by
        exact_mod_cast
          (Nat.mul_div_cancel' (PaperLib.Nat.div_two_factorial_dvd_factorial (i.1 + j.1))).symm
      have hck : c ^ k ≠ 0 := pow_ne_zero k hc
      have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [hfac, mul_inv, inv_pow]
      field_simp
    · intro n _ hnk
      have hne : 2 * n ≠ i.1 + j.1 := by omega
      simp [hne]
    · intro hnk
      exact absurd hk_mem hnk
  · have hodd : Odd (i.1 + j.1) := Nat.not_even_iff_odd.mp hev
    rw [parityHankelMatrix_odd hodd, mul_zero]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hne : 2 * n ≠ i.1 + j.1 := by
      rcases hodd with ⟨m, hm⟩
      omega
    simp [hne]

/-- Exact Gaussian-moment normalization identity in characteristic zero: for any nonzero `α : K`,
`N! * det { ∑ n, ((2 * α)^n * n!)⁻¹ * d^{2n}/dx^{2n} (x^{i+j})|_{x=0} } =
α⁻¹ ^ (N * (N - 1) / 2) * PaperLib.Nat.superfactorial (N + 1)`. -/
theorem mul_factorial_det_gaussianMomentMatrix
    {K : Type*} [Field K] [CharZero K] {α : K} (hα : α ≠ 0) (N : ℕ) :
    (N ! : K) *
        (Matrix.of fun i j : Fin N ↦
          ∑ n ∈ Finset.range (i.1 + j.1 + 1),
            ((2 * α) ^ n * (n ! : K))⁻¹ *
              (Polynomial.derivative^[2 * n]
                ((Polynomial.X : Polynomial K) ^ (i.1 + j.1))).eval 0).det =
      α⁻¹ ^ (N * (N - 1) / 2) * (PaperLib.Nat.superfactorial (N + 1) : K) := by
  have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
  have hmat :
      (Matrix.of fun i j : Fin N ↦
        ∑ n ∈ Finset.range (i.1 + j.1 + 1),
          ((2 * α) ^ n * (n ! : K))⁻¹ *
            (Polynomial.derivative^[2 * n]
              ((Polynomial.X : Polynomial K) ^ (i.1 + j.1))).eval 0) =
      Matrix.of fun i j : Fin N ↦
        (2 * α)⁻¹ ^ ((i.1 + j.1) / 2) * parityHankelMatrix K N i j := by
    ext i j
    exact sum_gaussianMomentTerm_eq_parityHankelMatrix h2α N i j
  rw [hmat, det_pow_half_add_mul_parityHankelMatrix, det_parityHankelMatrix]
  set e := N * (N - 1) / 2
  have hpow : (2 * α)⁻¹ ^ e * (2 : K) ^ e = α⁻¹ ^ e := by
    rw [mul_inv, mul_pow, mul_assoc, mul_comm (α⁻¹ ^ e), ← mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (two_ne_zero' K), one_pow, one_mul]
  calc
    (N ! : K) * ((2 * α)⁻¹ ^ e * ((2 : K) ^ e * (PaperLib.Nat.superfactorial N : K)))
        = ((2 * α)⁻¹ ^ e * (2 : K) ^ e) * ((superfactorial N : K) * (N ! : K)) := by ring
    _ = α⁻¹ ^ e * (PaperLib.Nat.superfactorial (N + 1) : K) := by
          rw [hpow, PaperLib.Nat.superfactorial_succ, Nat.cast_mul]

/-- Specialization of `PaperLib.Matrix.mul_factorial_det_gaussianMomentMatrix` to `α = (N : K)`
(`N ≠ 0`), giving the reciprocal normalization
`N ^ (N * (N - 1) / 2) / ∏_{j=1}^N j!`. -/
theorem mul_factorial_det_gaussianMomentMatrix_natCast
    {K : Type*} [Field K] [CharZero K] {N : ℕ} (hN : N ≠ 0) :
    ((N ! : K) *
        (Matrix.of fun i j : Fin N ↦
          ∑ n ∈ Finset.range (i.1 + j.1 + 1),
            ((2 * (N : K)) ^ n * (n ! : K))⁻¹ *
              (Polynomial.derivative^[2 * n]
                ((Polynomial.X : Polynomial K) ^ (i.1 + j.1))).eval 0).det)⁻¹ =
      (N : K) ^ (N * (N - 1) / 2) / (∏ j ∈ Finset.Icc 1 N, (j ! : K)) := by
  have hNK : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [mul_factorial_det_gaussianMomentMatrix hNK N, mul_inv, ← inv_pow, inv_inv]
  have hprod : (PaperLib.Nat.superfactorial (N + 1) : K) = ∏ j ∈ Finset.Icc 1 N, (j ! : K) := by
    rw [superfactorial_eq_prod_Ico, ← Finset.Ico_add_one_right_eq_Icc 1 N, Nat.cast_prod]
  rw [hprod, inv_eq_one_div, mul_one_div]

end GaussianMoments

section Examples

/-- Explicit `3 × 3` entrywise verification of `PaperLib.Matrix.parityHankelMatrix R 3`. -/
theorem parityHankelMatrix_fin_three_eq (R : Type*) [Semiring R] :
    parityHankelMatrix R 3 = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 2 => 2
      | 1, 1 => 2
      | 2, 0 => 2
      | 2, 2 => 12
      | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parityHankelMatrix_apply, Nat.even_iff, Nat.factorial]

/-- Concrete `0 × 0` evaluation: `det (parityHankelMatrix R 0) = 1`. -/
theorem det_parityHankelMatrix_zero (R : Type*) [CommRing R] :
    (parityHankelMatrix R 0).det = 1 := by
  rw [det_parityHankelMatrix, PaperLib.Nat.superfactorial_zero]
  norm_num

/-- Concrete `1 × 1` evaluation: `det (parityHankelMatrix R 1) = 1`. -/
theorem det_parityHankelMatrix_one (R : Type*) [CommRing R] :
    (parityHankelMatrix R 1).det = 1 := by
  rw [det_parityHankelMatrix, PaperLib.Nat.superfactorial_one]
  norm_num

/-- Concrete `2 × 2` evaluation: `det (parityHankelMatrix R 2) = 2`. -/
theorem det_parityHankelMatrix_two (R : Type*) [CommRing R] :
    (parityHankelMatrix R 2).det = 2 := by
  rw [det_parityHankelMatrix, PaperLib.Nat.superfactorial_two]
  norm_num

/-- Concrete `3 × 3` evaluation: `det (parityHankelMatrix R 3) = 16`. -/
theorem det_parityHankelMatrix_three (R : Type*) [CommRing R] :
    (parityHankelMatrix R 3).det = 16 := by
  rw [det_parityHankelMatrix, show (3 : ℕ) = 2 + 1 by rfl, PaperLib.Nat.superfactorial_succ,
    PaperLib.Nat.superfactorial_two]
  norm_num [Nat.factorial]

/-- Concrete `4 × 4` evaluation: `det (parityHankelMatrix R 4) = 768`. -/
theorem det_parityHankelMatrix_four (R : Type*) [CommRing R] :
    (parityHankelMatrix R 4).det = 768 := by
  rw [det_parityHankelMatrix, show (4 : ℕ) = 3 + 1 by rfl, PaperLib.Nat.superfactorial_succ,
    show (3 : ℕ) = 2 + 1 by rfl, PaperLib.Nat.superfactorial_succ, PaperLib.Nat.superfactorial_two]
  norm_num [Nat.factorial]

/-- Over any commutative ring `R` of characteristic `2`, `PaperLib.Matrix.parityHankelMatrix R N`
has determinant zero whenever `2 ≤ N`. -/
theorem det_parityHankelMatrix_eq_zero_of_char_two
    (R : Type*) [CommRing R] [CharP R 2] {N : ℕ} (hN : 2 ≤ N) :
    (parityHankelMatrix R N).det = 0 := by
  rw [det_parityHankelMatrix]
  have hexp : 1 ≤ N * (N - 1) / 2 := by
    have h2 : 2 ≤ N * (N - 1) := by
      calc
        2 = 2 * 1 := by ring
        _ ≤ N * (N - 1) := Nat.mul_le_mul hN (by omega)
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hexp
  have h2zero : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  rw [hm, pow_succ, h2zero, mul_zero, zero_mul]

/-- Characteristic-`2` collapse and sharpness example: over `ZMod 2`,
`parityHankelMatrix (ZMod 2) 2` has determinant `0` and is non-invertible, whereas over `ℚ` it
is invertible with determinant `2`, and at `N = 1` over `ZMod 2` it remains a unit with
determinant `1`. -/
example :
    (parityHankelMatrix (ZMod 2) 2).det = 0 ∧
      ¬ IsUnit (parityHankelMatrix (ZMod 2) 2) ∧
      (parityHankelMatrix ℚ 2).det = 2 ∧
      IsUnit (parityHankelMatrix ℚ 2) ∧
      (parityHankelMatrix (ZMod 2) 1).det = 1 ∧
      IsUnit (parityHankelMatrix (ZMod 2) 1) := by
  refine ⟨det_parityHankelMatrix_eq_zero_of_char_two (ZMod 2) le_rfl, ?_,
    det_parityHankelMatrix_two ℚ, isUnit_parityHankelMatrix 2,
    det_parityHankelMatrix_one (ZMod 2), ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, det_parityHankelMatrix_eq_zero_of_char_two (ZMod 2) le_rfl]
    exact not_isUnit_zero
  · rw [Matrix.isUnit_iff_isUnit_det, det_parityHankelMatrix_one]
    exact isUnit_one

end Examples

end PaperLib.Matrix
