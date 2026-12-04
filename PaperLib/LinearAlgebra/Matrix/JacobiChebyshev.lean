/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.Matrix.UnreducedJacobi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Toeplitz and Boundary-Perturbed Tridiagonal Characteristic Polynomials via Chebyshev Polynomials

This module establishes explicit characteristic polynomial formulas for constant-coefficient
(`Matrix.constTridiag`) and corner-perturbed (`Matrix.boundaryTridiag`) symmetric tridiagonal
matrices in terms of the rescaled Chebyshev polynomials of the second kind
`Polynomial.Chebyshev.S` (Vieta–Fibonacci polynomials), together with trigonometric and Laurent
spectral evaluations for the staggered bidiagonal parity block `Matrix.staggeredEvenBlock`. All
results are proved under standard Lean axioms.

## Main definitions

- `Matrix.constTridiag`: the `n × n` symmetric Toeplitz tridiagonal matrix with constant diagonal
  `a` and constant superdiagonal and subdiagonal `b`.
- `Matrix.boundaryTridiag`: the `n × n` corner-perturbed symmetric tridiagonal matrix with `(0, 0)`
  entry `a₀`, remaining diagonal entries `a`, and constant off-diagonal entries `b`.

## Main results

- `Matrix.constTridiag_transpose`, `Matrix.constTridiag_map`, `Matrix.boundaryTridiag_transpose`,
  `Matrix.boundaryTridiag_map`, `Matrix.constTridiag_eq_boundaryTridiag`,
  `Matrix.staggeredEvenBlock_eq_boundaryTridiag`: basic algebraic, symmetry, and parity-block
  identifications.
- `Matrix.charpoly_constTridiag_one`: over any commutative ring `R`, the characteristic polynomial
  of `constTridiag n a 1` is `(Polynomial.Chebyshev.S R n).comp (X - C a)`.
- `Matrix.charpoly_constTridiag`: over any field `K` with `b ≠ 0`, the characteristic polynomial
  of `constTridiag n a b` is `C (b ^ n) * (Polynomial.Chebyshev.S K n).comp (C b⁻¹ * (X - C a))`.
- `Matrix.charpoly_boundaryTridiag`: closed-form `Polynomial.Chebyshev.S` formula for
  `(boundaryTridiag (M + 1) a b a₀).charpoly` over any field `K` with `b ≠ 0`.
- `Matrix.sin_mul_eval_charpoly_staggeredEvenBlock`: complex trigonometric evaluation of
  `(staggeredEvenBlock (M + 1) u v).charpoly` at `u ^ 2 + v ^ 2 + 2 * u * v * Complex.cos θ`.
- `Matrix.sub_mul_eval_charpoly_staggeredEvenBlock`: Laurent evaluation of
  `(staggeredEvenBlock (M + 1) u v).charpoly` at `u ^ 2 + v ^ 2 + u * v * (w + w⁻¹)` over any
  field.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, ISBN 978-0-521-54823-6, doi:10.1017/CBO9781139020411.
- Devadatta Kulkarni, Darrell Schmidt, and Sze-Kai Tsui, *Eigenvalues of tridiagonal
  pseudo-Toeplitz matrices*, Linear Algebra and its Applications **297** (1999), 63–80,
  doi:10.1016/S0024-3795(99)00114-7.

## Tags

tridiagonal matrix, Toeplitz matrix, Jacobi matrix, characteristic polynomial, Chebyshev polynomial
-/

public section

open scoped Polynomial

namespace Matrix

open Polynomial

/-! ### Toeplitz and boundary-perturbed tridiagonal matrices -/

section ToeplitzAndBoundary

variable {R S : Type*}

/-- The `n × n` symmetric Toeplitz tridiagonal matrix with constant diagonal `a` and constant
superdiagonal and subdiagonal `b`. -/
def constTridiag (n : ℕ) [Zero R] (a b : R) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n

/-- Definitional unfolding of `Matrix.constTridiag`. -/
theorem constTridiag_def (n : ℕ) [Zero R] (a b : R) :
    constTridiag n a b = tridiagonalMatrix (fun _ ↦ b) (fun _ ↦ a) (fun _ ↦ b) n := by
  rfl

@[simp, grind =]
theorem constTridiag_apply_diag (n : ℕ) [Zero R] (a b : R) (i : Fin n) :
    constTridiag n a b i i = a := by
  rw [constTridiag_def, tridiagonalMatrix_apply_diag]

@[simp, grind =]
theorem constTridiag_apply_superdiag (n : ℕ) [Zero R] (a b : R) {i j : Fin n}
    (h : (i : ℕ) + 1 = j) :
    constTridiag n a b i j = b := by
  rw [constTridiag_def, tridiagonalMatrix_apply_superdiag _ _ _ h]

@[simp, grind =]
theorem constTridiag_apply_subdiag (n : ℕ) [Zero R] (a b : R) {i j : Fin n}
    (h : (j : ℕ) + 1 = i) :
    constTridiag n a b i j = b := by
  rw [constTridiag_def, tridiagonalMatrix_apply_subdiag _ _ _ h]

@[simp, grind =]
theorem constTridiag_apply_of_two_le_dist (n : ℕ) [Zero R] (a b : R) {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    constTridiag n a b i j = 0 := by
  rw [constTridiag_def, tridiagonalMatrix_apply_of_two_le_dist _ _ _ h]

/-- `Matrix.constTridiag n a b` is symmetric (`Mᵀ = M`). -/
theorem constTridiag_transpose (n : ℕ) [Zero R] (a b : R) :
    (constTridiag n a b)ᵀ = constTridiag n a b := by
  rw [constTridiag_def, tridiagonalMatrix_transpose]

/-- Mapping a zero-preserving function across `Matrix.constTridiag n a b` yields
`Matrix.constTridiag n (f a) (f b)`. -/
theorem constTridiag_map (n : ℕ) [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0) (a b : R) :
    (constTridiag n a b).map f = constTridiag n (f a) (f b) := by
  rw [constTridiag_def, tridiagonalMatrix_map hf, constTridiag_def]
  rfl

/-- The `n × n` corner-perturbed symmetric tridiagonal matrix with `(0, 0)` entry `a₀`, remaining
diagonal entries `a`, and constant superdiagonal and subdiagonal `b`. -/
def boundaryTridiag (n : ℕ) [Zero R] (a b a₀ : R) : Matrix (Fin n) (Fin n) R :=
  tridiagonalMatrix (fun _ ↦ b) (fun k ↦ if k = 0 then a₀ else a) (fun _ ↦ b) n

/-- Definitional unfolding of `Matrix.boundaryTridiag`. -/
theorem boundaryTridiag_def (n : ℕ) [Zero R] (a b a₀ : R) :
    boundaryTridiag n a b a₀ =
      tridiagonalMatrix (fun _ ↦ b) (fun k ↦ if k = 0 then a₀ else a) (fun _ ↦ b) n := by
  rfl

@[simp, grind =]
theorem boundaryTridiag_apply_zero_zero (n : ℕ) [Zero R] (a b a₀ : R) :
    boundaryTridiag (n + 1) a b a₀ 0 0 = a₀ := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_diag]
  simp only [Fin.val_zero, ↓reduceIte]

@[simp, grind =]
theorem boundaryTridiag_apply_diag_of_pos (n : ℕ) [Zero R] (a b a₀ : R) {i : Fin n}
    (hi : 0 < (i : ℕ)) :
    boundaryTridiag n a b a₀ i i = a := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_diag]
  simp only [Nat.ne_of_gt hi, ↓reduceIte]

/-- Diagonal entry formula for `Matrix.boundaryTridiag`. -/
theorem boundaryTridiag_apply_diag (n : ℕ) [Zero R] (a b a₀ : R) (i : Fin n) :
    boundaryTridiag n a b a₀ i i = if (i : ℕ) = 0 then a₀ else a := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_diag]

@[simp, grind =]
theorem boundaryTridiag_apply_superdiag (n : ℕ) [Zero R] (a b a₀ : R) {i j : Fin n}
    (h : (i : ℕ) + 1 = j) :
    boundaryTridiag n a b a₀ i j = b := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_superdiag _ _ _ h]

@[simp, grind =]
theorem boundaryTridiag_apply_subdiag (n : ℕ) [Zero R] (a b a₀ : R) {i j : Fin n}
    (h : (j : ℕ) + 1 = i) :
    boundaryTridiag n a b a₀ i j = b := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_subdiag _ _ _ h]

@[simp, grind =]
theorem boundaryTridiag_apply_of_two_le_dist (n : ℕ) [Zero R] (a b a₀ : R) {i j : Fin n}
    (h : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) :
    boundaryTridiag n a b a₀ i j = 0 := by
  rw [boundaryTridiag_def, tridiagonalMatrix_apply_of_two_le_dist _ _ _ h]

/-- `Matrix.boundaryTridiag n a b a₀` is symmetric (`Mᵀ = M`). -/
theorem boundaryTridiag_transpose (n : ℕ) [Zero R] (a b a₀ : R) :
    (boundaryTridiag n a b a₀)ᵀ = boundaryTridiag n a b a₀ := by
  rw [boundaryTridiag_def, tridiagonalMatrix_transpose]

/-- Mapping a zero-preserving function across `Matrix.boundaryTridiag n a b a₀` yields
`Matrix.boundaryTridiag n (f a) (f b) (f a₀)`. -/
theorem boundaryTridiag_map (n : ℕ) [Zero R] [Zero S] {f : R → S} (hf : f 0 = 0)
    (a b a₀ : R) :
    (boundaryTridiag n a b a₀).map f = boundaryTridiag n (f a) (f b) (f a₀) := by
  rw [boundaryTridiag_def, tridiagonalMatrix_map hf, boundaryTridiag_def]
  congr 1
  funext k
  dsimp only [Function.comp_apply]
  split_ifs <;> rfl

/-- `Matrix.constTridiag n a b` coincides with `Matrix.boundaryTridiag n a b a`. -/
theorem constTridiag_eq_boundaryTridiag (n : ℕ) [Zero R] (a b : R) :
    constTridiag n a b = boundaryTridiag n a b a := by
  rw [constTridiag_def, boundaryTridiag_def]
  congr 1
  funext k
  split_ifs <;> rfl

/-- The staggered even block `Matrix.staggeredEvenBlock M u v` is the corner-perturbed tridiagonal
matrix `Matrix.boundaryTridiag M (u ^ 2 + v ^ 2) (u * v) (v ^ 2)`. -/
theorem staggeredEvenBlock_eq_boundaryTridiag (M : ℕ) [Semiring R] (u v : R) :
    staggeredEvenBlock M u v = boundaryTridiag M (u ^ 2 + v ^ 2) (u * v) (v ^ 2) := by
  rw [staggeredEvenBlock_def, boundaryTridiag_def]

end ToeplitzAndBoundary

/-! ### Characteristic polynomial formulas via `Polynomial.Chebyshev.S` -/

section CharpolyChebyshev

variable {R K : Type*}

private lemma charmatrix_boundaryTridiag (n : ℕ) [CommRing R] (a b a₀ : R) :
    charmatrix (boundaryTridiag n a b a₀) =
      tridiagonalMatrix (fun _ ↦ -C b) (fun k ↦ if k = 0 then X - C a₀ else X - C a)
        (fun _ ↦ -C b) n := by
  refine Matrix.ext fun i j ↦ ?_
  rw [tridiagonalMatrix_apply]
  rcases eq_or_ne i j with rfl | hij
  · by_cases h0 : (i : ℕ) = 0 <;> simp [charmatrix_apply_eq, boundaryTridiag_apply_diag, h0]
  · rw [charmatrix_apply_ne _ _ _ hij]
    have hneq : (i : ℕ) ≠ (j : ℕ) := Fin.ext_iff.not.mp hij
    by_cases h1 : (i : ℕ) + 1 = j
    · rw [boundaryTridiag_apply_superdiag _ _ _ _ h1]
      simp [hneq, h1]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1
      · rw [boundaryTridiag_apply_subdiag _ _ _ _ h2.symm]
        simp [h2]
      · have hdist : (i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i := by omega
        rw [boundaryTridiag_apply_of_two_le_dist _ _ _ _ hdist, map_zero, neg_zero]
        simp [hneq, h1, h2]

private lemma charpoly_boundaryTridiag_eq_det (n : ℕ) [CommRing R] (a b a₀ : R) :
    (boundaryTridiag n a b a₀).charpoly =
      (tridiagonalMatrix (fun _ ↦ -C b) (fun k ↦ if k = 0 then X - C a₀ else X - C a)
        (fun _ ↦ -C b) n).det := by
  rw [Matrix.charpoly, charmatrix_boundaryTridiag]

private lemma rescaled_chebyshevS_add_two [Field K] (a : K) {b : K} (hb : b ≠ 0)
    (k : ℕ) (n : ℤ) :
    C (b ^ (k + 2)) * (Chebyshev.S K (n + 2)).comp (C b⁻¹ * (X - C a)) =
      (X - C a) * (C (b ^ (k + 1)) * (Chebyshev.S K (n + 1)).comp (C b⁻¹ * (X - C a))) -
        C b * C b * (C (b ^ k) * (Chebyshev.S K n).comp (C b⁻¹ * (X - C a))) := by
  rw [Chebyshev.S_add_two]
  simp only [sub_comp, mul_comp, X_comp]
  have hpow1 : C (b ^ (k + 2)) * C b⁻¹ = C (b ^ (k + 1)) := by
    rw [← C_mul, pow_succ, mul_assoc, mul_inv_cancel₀ hb, mul_one]
  have hpow2 : C (b ^ (k + 2)) = C b * C b * C (b ^ k) := by
    rw [← C_mul, ← C_mul, show b * b * b ^ k = b ^ (k + 2) by ring]
  calc
    C (b ^ (k + 2)) *
        (C b⁻¹ * (X - C a) * (Chebyshev.S K (n + 1)).comp (C b⁻¹ * (X - C a)) -
          (Chebyshev.S K n).comp (C b⁻¹ * (X - C a))) =
      (C (b ^ (k + 2)) * C b⁻¹) * (X - C a) *
        (Chebyshev.S K (n + 1)).comp (C b⁻¹ * (X - C a)) -
      C (b ^ (k + 2)) * (Chebyshev.S K n).comp (C b⁻¹ * (X - C a)) := by ring
    _ = (X - C a) * (C (b ^ (k + 1)) * (Chebyshev.S K (n + 1)).comp (C b⁻¹ * (X - C a))) -
      C b * C b * (C (b ^ k) * (Chebyshev.S K n).comp (C b⁻¹ * (X - C a))) := by
      rw [hpow1, hpow2]
      ring

/-- Over any commutative ring `R`, the characteristic polynomial of `Matrix.constTridiag n a 1`
is `(Polynomial.Chebyshev.S R n).comp (X - C a)`. -/
theorem charpoly_constTridiag_one (n : ℕ) [CommRing R] (a : R) :
    (constTridiag n a 1).charpoly = (Polynomial.Chebyshev.S R n).comp (X - C a) := by
  rw [constTridiag_eq_boundaryTridiag, charpoly_boundaryTridiag_eq_det]
  let u : ℕ → R[X] := fun k ↦ (Polynomial.Chebyshev.S R k).comp (X - C a)
  change _ = u n
  refine det_tridiagonalMatrix_eq_of_threeTerm (by simp [u]) (fun _ ↦ by simp [u]) (fun k _ ↦ ?_)
  dsimp only [u]
  simp only [neg_mul_neg, map_one, mul_one, ite_self]
  rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.S_add_two]
  simp only [Nat.cast_add, Nat.cast_one, sub_comp, mul_comp, X_comp]
  ring

/-- Over any field `K`, for `b ≠ 0`, the characteristic polynomial of `Matrix.constTridiag n a b`
is `C (b ^ n) * (Polynomial.Chebyshev.S K n).comp (C b⁻¹ * (X - C a))`. -/
theorem charpoly_constTridiag (n : ℕ) [Field K] (a : K) {b : K} (hb : b ≠ 0) :
    (constTridiag n a b).charpoly =
      C (b ^ n) * (Polynomial.Chebyshev.S K n).comp (C b⁻¹ * (X - C a)) := by
  rw [constTridiag_eq_boundaryTridiag, charpoly_boundaryTridiag_eq_det]
  let u : ℕ → K[X] := fun k ↦ C (b ^ k) * (Polynomial.Chebyshev.S K k).comp (C b⁻¹ * (X - C a))
  change _ = u n
  refine det_tridiagonalMatrix_eq_of_threeTerm (by simp [u]) (fun _ ↦ ?_) (fun k _ ↦ ?_)
  · simp only [u, pow_one, Nat.cast_one, Chebyshev.S_one, X_comp, ↓reduceIte]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  · simp only [u, neg_mul_neg, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    exact rescaled_chebyshevS_add_two a hb k (k : ℤ)

/-- Over any field `K`, for `b ≠ 0`, the characteristic polynomial of
`Matrix.boundaryTridiag (M + 1) a b a₀` is `C (b ^ (M + 1)) * (C b⁻¹ * (X - C a₀) *
(Polynomial.Chebyshev.S K M).comp (C b⁻¹ * (X - C a)) -
(Polynomial.Chebyshev.S K ((M : ℤ) - 1)).comp (C b⁻¹ * (X - C a)))`. -/
theorem charpoly_boundaryTridiag (M : ℕ) [Field K] (a : K) {b : K} (hb : b ≠ 0) (a₀ : K) :
    (boundaryTridiag (M + 1) a b a₀).charpoly =
      C (b ^ (M + 1)) *
        (C b⁻¹ * (X - C a₀) * (Polynomial.Chebyshev.S K M).comp (C b⁻¹ * (X - C a)) -
          (Polynomial.Chebyshev.S K ((M : ℤ) - 1)).comp (C b⁻¹ * (X - C a))) := by
  rw [charpoly_boundaryTridiag_eq_det]
  let u : ℕ → K[X] := fun k ↦
    if k = 0 then 1
    else
      C (b ^ k) *
        (C b⁻¹ * (X - C a₀) * (Chebyshev.S K ((k : ℤ) - 1)).comp (C b⁻¹ * (X - C a)) -
          (Chebyshev.S K ((k : ℤ) - 2)).comp (C b⁻¹ * (X - C a)))
  have hu_succ : ∀ m : ℕ, u (m + 1) =
      C (b ^ (m + 1)) *
        (C b⁻¹ * (X - C a₀) * (Chebyshev.S K m).comp (C b⁻¹ * (X - C a)) -
          (Chebyshev.S K ((m : ℤ) - 1)).comp (C b⁻¹ * (X - C a))) := by
    intro m
    simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.cast_add,
      Nat.cast_one, add_sub_cancel_right]
    congr 4
    omega
  rw [← hu_succ M]
  refine det_tridiagonalMatrix_eq_of_threeTerm (by simp [u]) (fun _ ↦ ?_) (fun k _ ↦ ?_)
  · rw [hu_succ 0]
    simp only [zero_add, pow_one, Nat.cast_zero, Chebyshev.S_zero, one_comp, mul_one, zero_sub,
      Chebyshev.S_neg_one, zero_comp, sub_zero, ↓reduceIte]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hb, map_one, one_mul]
  · rcases k with _ | m
    · rw [hu_succ 1, hu_succ 0]
      simp only [u, zero_add, pow_one, Nat.cast_zero, Chebyshev.S_zero, one_comp, mul_one,
        zero_sub, Chebyshev.S_neg_one, zero_comp, sub_zero, Nat.cast_one, Chebyshev.S_one, X_comp,
        neg_mul_neg, one_ne_zero, ↓reduceIte, sub_self]
      have hbi : C b * C b⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hb, map_one]
      have hb2 : C (b ^ 2) = C b * C b := by rw [sq, map_mul]
      rw [hb2]
      calc
        C b * C b * (C b⁻¹ * (X - C a₀) * (C b⁻¹ * (X - C a)) - 1) =
          (C b * C b⁻¹) * (C b * C b⁻¹) * (X - C a₀) * (X - C a) - C b * C b := by ring
        _ = (X - C a) * ((C b * C b⁻¹) * (X - C a₀)) - C b * C b := by rw [hbi]; ring
        _ = (X - C a) * (C b * (C b⁻¹ * (X - C a₀))) - C b * C b := by ring
    · rw [hu_succ (m + 2), hu_succ (m + 1), hu_succ m]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_mul_neg]
      have h1 := rescaled_chebyshevS_add_two a hb (m + 1) (m : ℤ)
      have h2 := rescaled_chebyshevS_add_two a hb (m + 1) ((m : ℤ) - 1)
      have hm1 : (m : ℤ) - 1 + 2 = ((m + 2 : ℕ) : ℤ) - 1 := by omega
      have hm2 : (m : ℤ) - 1 + 1 = ((m + 1 : ℕ) : ℤ) - 1 := by omega
      have hm3 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
      have hm4 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
      rw [hm3, hm4] at h1
      rw [hm1, hm2] at h2
      linear_combination C b⁻¹ * (X - C a₀) * h1 - h2

end CharpolyChebyshev

/-! ### Complex trigonometric and Laurent spectral evaluations -/

section StaggeredEvaluations

private lemma eval_charpoly_staggeredEvenBlock {K : Type*} [Field K] (M : ℕ) {u v : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (t : K) :
    (staggeredEvenBlock (M + 1) u v).charpoly.eval (u ^ 2 + v ^ 2 + u * v * t) =
      (u * v) ^ (M + 1) *
        ((u * v⁻¹ + t) * (Polynomial.Chebyshev.S K M).eval t -
          (Polynomial.Chebyshev.S K ((M : ℤ) - 1)).eval t) := by
  have huv : u * v ≠ 0 := mul_ne_zero hu hv
  rw [staggeredEvenBlock_eq_boundaryTridiag,
    charpoly_boundaryTridiag M (u ^ 2 + v ^ 2) huv (v ^ 2)]
  have hx1 : (u * v)⁻¹ * (u ^ 2 + v ^ 2 + u * v * t - (u ^ 2 + v ^ 2)) = t := by
    field_simp
    ring
  have hx0 : (u * v)⁻¹ * (u ^ 2 + v ^ 2 + u * v * t - v ^ 2) = u * v⁻¹ + t := by
    field_simp
    ring
  simp only [eval_mul, eval_sub, eval_C, eval_X, eval_comp, hx1, hx0]

/-- Complex trigonometric evaluation of `(staggeredEvenBlock (M + 1) u v).charpoly` along the
dispersion curve `x(θ) = u ^ 2 + v ^ 2 + 2 * u * v * Complex.cos θ`. -/
theorem sin_mul_eval_charpoly_staggeredEvenBlock (M : ℕ) {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (θ : ℂ) :
    Complex.sin θ *
        (staggeredEvenBlock (M + 1) u v).charpoly.eval
          (u ^ 2 + v ^ 2 + 2 * u * v * Complex.cos θ) =
      u ^ (M + 1) * v ^ M *
        (v * Complex.sin ((M + 2) * θ) + u * Complex.sin ((M + 1) * θ)) := by
  have hx : u ^ 2 + v ^ 2 + 2 * u * v * Complex.cos θ =
      u ^ 2 + v ^ 2 + u * v * (2 * Complex.cos θ) := by ring
  rw [hx, eval_charpoly_staggeredEvenBlock M hu hv (2 * Complex.cos θ)]
  have hS1 : (Polynomial.Chebyshev.S ℂ M).eval (2 * Complex.cos θ) * Complex.sin θ =
      Complex.sin (((M + 1 : ℕ) : ℂ) * θ) := by
    simp [Nat.cast_add, Nat.cast_one]
  have hS2 : (Polynomial.Chebyshev.S ℂ ((M : ℤ) - 1)).eval (2 * Complex.cos θ) * Complex.sin θ =
      Complex.sin ((M : ℂ) * θ) := by
    simp
  have hsin_sum : Complex.sin (((M + 2 : ℕ) : ℂ) * θ) + Complex.sin ((M : ℂ) * θ) =
      2 * Complex.cos θ * Complex.sin (((M + 1 : ℕ) : ℂ) * θ) := by
    have ha : ((M + 2 : ℕ) : ℂ) * θ = ((M + 1 : ℕ) : ℂ) * θ + θ := by
      push_cast
      ring
    have hb : (M : ℂ) * θ = ((M + 1 : ℕ) : ℂ) * θ - θ := by
      push_cast
      ring
    rw [ha, hb, Complex.sin_add, Complex.sin_sub]
    ring
  calc
    Complex.sin θ * ((u * v) ^ (M + 1) *
        ((u * v⁻¹ + 2 * Complex.cos θ) * (Polynomial.Chebyshev.S ℂ M).eval (2 * Complex.cos θ) -
          (Polynomial.Chebyshev.S ℂ ((M : ℤ) - 1)).eval (2 * Complex.cos θ))) =
      (u * v) ^ (M + 1) *
        ((u * v⁻¹ + 2 * Complex.cos θ) *
            ((Polynomial.Chebyshev.S ℂ M).eval (2 * Complex.cos θ) * Complex.sin θ) -
          (Polynomial.Chebyshev.S ℂ ((M : ℤ) - 1)).eval (2 * Complex.cos θ) * Complex.sin θ) := by
      ring
    _ = (u * v) ^ (M + 1) *
        ((u * v⁻¹ + 2 * Complex.cos θ) * Complex.sin (((M + 1 : ℕ) : ℂ) * θ) -
          Complex.sin ((M : ℂ) * θ)) := by
      rw [hS1, hS2]
    _ = u ^ (M + 1) * v ^ M *
        (v * (2 * Complex.cos θ * Complex.sin (((M + 1 : ℕ) : ℂ) * θ) -
            Complex.sin ((M : ℂ) * θ)) +
          u * Complex.sin (((M + 1 : ℕ) : ℂ) * θ)) := by
      field_simp
      ring
    _ = u ^ (M + 1) * v ^ M *
        (v * Complex.sin (((M + 2 : ℕ) : ℂ) * θ) +
          u * Complex.sin (((M + 1 : ℕ) : ℂ) * θ)) := by
      have hdiff : 2 * Complex.cos θ * Complex.sin (((M + 1 : ℕ) : ℂ) * θ) -
          Complex.sin ((M : ℂ) * θ) = Complex.sin (((M + 2 : ℕ) : ℂ) * θ) := by
        linear_combination -hsin_sum
      rw [hdiff]
    _ = u ^ (M + 1) * v ^ M *
        (v * Complex.sin ((M + 2) * θ) + u * Complex.sin ((M + 1) * θ)) := by
      push_cast
      rfl

private lemma sub_mul_eval_chebyshevS {K : Type*} [Field K] {w : K} (hw : w ≠ 0) :
    ∀ k : ℕ, (w - w⁻¹) * (Polynomial.Chebyshev.S K ((k : ℤ) - 1)).eval (w + w⁻¹) =
      w ^ k - w⁻¹ ^ k := by
  intro k
  induction k using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    simp
  | more k ih1 ih2 =>
    have hrec := Polynomial.Chebyshev.S_add_two K ((k : ℤ) - 1)
    have h1 : ((k : ℤ) - 1 + 2) = (((k + 2 : ℕ) : ℤ) - 1) := by omega
    have h2 : ((k : ℤ) - 1 + 1) = (((k + 1 : ℕ) : ℤ) - 1) := by omega
    rw [h1, h2] at hrec
    rw [hrec]
    simp only [eval_sub, eval_mul, eval_X]
    calc
      (w - w⁻¹) * ((w + w⁻¹) *
          (Polynomial.Chebyshev.S K (((k + 1 : ℕ) : ℤ) - 1)).eval (w + w⁻¹) -
          (Polynomial.Chebyshev.S K ((k : ℤ) - 1)).eval (w + w⁻¹)) =
        (w + w⁻¹) * ((w - w⁻¹) *
          (Polynomial.Chebyshev.S K (((k + 1 : ℕ) : ℤ) - 1)).eval (w + w⁻¹)) -
          (w - w⁻¹) * (Polynomial.Chebyshev.S K ((k : ℤ) - 1)).eval (w + w⁻¹) := by ring
      _ = (w + w⁻¹) * (w ^ (k + 1) - w⁻¹ ^ (k + 1)) - (w ^ k - w⁻¹ ^ k) := by
        rw [ih2, ih1]
      _ = w ^ (k + 2) - w⁻¹ ^ (k + 2) := by
        simp only [inv_pow]
        field_simp
        ring

/-- Laurent/exponential evaluation of `(staggeredEvenBlock (M + 1) u v).charpoly` over any field
`K` at `u ^ 2 + v ^ 2 + u * v * (w + w⁻¹)` for `u, v, w ≠ 0`. -/
theorem sub_mul_eval_charpoly_staggeredEvenBlock {K : Type*} [Field K] (M : ℕ) {u v w : K}
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (w - w⁻¹) *
        (staggeredEvenBlock (M + 1) u v).charpoly.eval (u ^ 2 + v ^ 2 + u * v * (w + w⁻¹)) =
      u ^ (M + 1) * v ^ M *
        (v * (w ^ (M + 2) - w⁻¹ ^ (M + 2)) + u * (w ^ (M + 1) - w⁻¹ ^ (M + 1))) := by
  rw [eval_charpoly_staggeredEvenBlock M hu hv (w + w⁻¹)]
  have hS1 : (w - w⁻¹) * (Polynomial.Chebyshev.S K M).eval (w + w⁻¹) =
      w ^ (M + 1) - w⁻¹ ^ (M + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using sub_mul_eval_chebyshevS hw (M + 1)
  have hS2 : (w - w⁻¹) * (Polynomial.Chebyshev.S K ((M : ℤ) - 1)).eval (w + w⁻¹) =
      w ^ M - w⁻¹ ^ M :=
    sub_mul_eval_chebyshevS hw M
  calc
    (w - w⁻¹) * ((u * v) ^ (M + 1) *
        ((u * v⁻¹ + (w + w⁻¹)) * (Polynomial.Chebyshev.S K M).eval (w + w⁻¹) -
          (Polynomial.Chebyshev.S K ((M : ℤ) - 1)).eval (w + w⁻¹))) =
      (u * v) ^ (M + 1) *
        ((u * v⁻¹ + (w + w⁻¹)) * ((w - w⁻¹) * (Polynomial.Chebyshev.S K M).eval (w + w⁻¹)) -
          (w - w⁻¹) * (Polynomial.Chebyshev.S K ((M : ℤ) - 1)).eval (w + w⁻¹)) := by
      ring
    _ = (u * v) ^ (M + 1) *
        ((u * v⁻¹ + (w + w⁻¹)) * (w ^ (M + 1) - w⁻¹ ^ (M + 1)) - (w ^ M - w⁻¹ ^ M)) := by
      rw [hS1, hS2]
    _ = u ^ (M + 1) * v ^ M *
        (v * (w ^ (M + 2) - w⁻¹ ^ (M + 2)) + u * (w ^ (M + 1) - w⁻¹ ^ (M + 1))) := by
      simp only [inv_pow]
      field_simp
      ring

end StaggeredEvaluations

end Matrix
