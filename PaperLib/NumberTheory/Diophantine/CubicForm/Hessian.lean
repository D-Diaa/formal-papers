/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.LinearCombination

/-!
# Hessian Matrices, Bilinearization, and Non-Singular Slicing for Cubic Forms

Given a multivariate polynomial `C : MvPolynomial σ R` over a commutative semiring `R` and a
point `x : σ → R`, the matrix of evaluated second partial derivatives
`PaperLib.MvPolynomial.cubicHessian C x : Matrix σ σ R` has `(i, j)`-entry
`eval x (pderiv i (pderiv j C))`. When `C` is homogeneous of degree `3`, `cubicHessian C x`
depends `R`-linearly on the basepoint `x`, satisfies Euler's degree-`3` identities, and governs
both the characteristic-free second-difference bilinearization of `eval · C` and the Taylor
expansion of `C` along lines through singular zeros. Over any infinite field (in particular any
field of characteristic zero), if `cubicHessian C x₀` has nonzero determinant at some point `x₀`,
slicing along an affine line through a nonzero zero produces a nonzero non-singular zero of `C`.

## Main definitions

- `PaperLib.MvPolynomial.cubicHessian`: evaluated Hessian matrix
  `Matrix.of fun i j ↦ eval x (pderiv i (pderiv j C))` of `C` at `x : σ → R`.

## Main results

- `PaperLib.MvPolynomial.isSymm_cubicHessian`, `PaperLib.MvPolynomial.cubicHessian_map`: symmetry
  and ring-map functoriality of `PaperLib.MvPolynomial.cubicHessian`.
- `PaperLib.MvPolynomial.cubicHessian_zero`, `PaperLib.MvPolynomial.cubicHessian_add`,
  `PaperLib.MvPolynomial.cubicHessian_smul`, `PaperLib.MvPolynomial.cubicHessian_neg`,
  `PaperLib.MvPolynomial.cubicHessian_sub`: basepoint linearity of `cubicHessian C` for
  homogeneous degree-`3` polynomials.
- `PaperLib.MvPolynomial.mulVec_cubicHessian_self`,
  `PaperLib.MvPolynomial.dotProduct_cubicHessian_mulVec_self`: Euler homogeneous identities
  `(cubicHessian C x).mulVec x i = 2 * eval x (pderiv i C)` and
  `dotProduct x ((cubicHessian C x).mulVec x) = 6 * eval x C`.
- `PaperLib.MvPolynomial.secondDiff_eval_eq_cubicHessian`,
  `PaperLib.MvPolynomial.thirdDiff_eval_eq_cubicHessian`: characteristic-free second- and
  third-difference bilinearization identities in terms of
  `dotProduct x ((cubicHessian C h).mulVec y)`.
- `PaperLib.MvPolynomial.eval_add_smul_of_singular_zero`,
  `PaperLib.MvPolynomial.sum_mul_eval_add_smul_pderiv_of_singular_zero`: affine line expansion
  through a singular zero of a degree-`3` form and translation invariance of its linear
  coefficient.
- `PaperLib.MvPolynomial.exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero`:
  non-singular zero slicing over characteristic-zero fields whenever `(cubicHessian C x₀).det ≠ 0`
  at some point.
- `PaperLib.MvPolynomial.exists_cubicForm_singular_zero_and_nonsingular_zero_rat`,
  `PaperLib.MvPolynomial.exists_cubicForm_det_cubicHessian_eq_zero_and_forall_zero_singular_rat`:
  nontrivial positive witness on `Fin 3 → ℚ` and degenerate sharpness counterexample on
  `Fin 2 → ℚ`.

## References

- B. J. Birch, *Forms in many variables*, Proceedings of the Royal Society of London A
  Mathematical and Physical Sciences, 1962. DOI `10.1098/rspa.1962.0007`.
- D. R. Heath-Brown, *Cubic Forms in Ten Variables*, Proceedings of the London Mathematical
  Society, 1983. DOI `10.1112/plms/s3-47.2.225`.
- H. Davenport and T. D. Browning, *Analytic Methods for Diophantine Equations and Diophantine
  Inequalities*, Cambridge University Press, 2005. DOI `10.1017/cbo9780511542893`.
- T. D. Browning, *Quantitative Arithmetic of Projective Varieties*, Birkhäuser, 2009.
  DOI `10.1007/978-3-0346-0129-0`.
-/

public section

open _root_.MvPolynomial

namespace PaperLib.MvPolynomial

/-! ### Private Monomial-Span Helpers for Homogeneous Cubic Polynomials -/

section PrivateHelpers

private lemma eval_smul_eq_mul {σ R : Type*} [CommSemiring R] (x : σ → R) (r : R)
    (p : _root_.MvPolynomial σ R) : eval x (r • p) = r * eval x p := by
  rw [smul_eq_C_mul, map_mul, eval_C]

private lemma isHomogeneous_three_induction {σ R : Type*} [CommSemiring R]
    {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (P : _root_.MvPolynomial σ R → Prop) (h0 : P 0)
    (hadd : ∀ p q, P p → P q → P (p + q))
    (hsmul : ∀ (r : R) p, P p → P (r • p))
    (hmon : ∀ a b c : σ, P (X a * X b * X c)) : P C := by
  open scoped Pointwise in
  have hmem : C ∈ Submodule.span R ((Set.range (X : σ → _root_.MvPolynomial σ R)) ^ 3) := by
    rw [← Submodule.span_pow, ← homogeneousSubmodule_one_eq_span_X,
      homogeneousSubmodule_one_pow, mem_homogeneousSubmodule]
    exact hC
  open scoped Pointwise in
  refine Submodule.span_induction ?_ h0 (fun p q _ _ hp hq ↦ hadd p q hp hq)
    (fun r p _ hp ↦ hsmul r p hp) hmem
  open scoped Pointwise in
  rw [pow_three]
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨b, rfl⟩, _, ⟨c, rfl⟩, rfl⟩, rfl⟩
  simpa [mul_assoc] using hmon a b c

private lemma pderiv_X_eq_C_ite {σ R : Type*} [CommSemiring R] [DecidableEq σ] (i j : σ) :
    pderiv i (X j : _root_.MvPolynomial σ R) = C (if i = j then 1 else 0) := by
  by_cases hij : i = j
  · subst hij
    simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, pderiv_X_of_ne hji]

private lemma pderiv_X_mul_X_mul_X {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (j a b c : σ) :
    pderiv j (X a * X b * X c : _root_.MvPolynomial σ R) =
      C (if j = a then 1 else 0) * X b * X c +
      C (if j = b then 1 else 0) * X a * X c +
      C (if j = c then 1 else 0) * X a * X b := by
  simp only [pderiv_mul, pderiv_X_eq_C_ite]
  ring

private lemma pderiv_pderiv_X_mul_X_mul_X {σ R : Type*} [CommSemiring R] [DecidableEq σ]
    (i j a b c : σ) :
    pderiv i (pderiv j (X a * X b * X c : _root_.MvPolynomial σ R)) =
      C (if j = a then 1 else 0) *
        (C (if i = b then 1 else 0) * X c + C (if i = c then 1 else 0) * X b) +
      C (if j = b then 1 else 0) *
        (C (if i = a then 1 else 0) * X c + C (if i = c then 1 else 0) * X a) +
      C (if j = c then 1 else 0) *
        (C (if i = a then 1 else 0) * X b + C (if i = b then 1 else 0) * X a) := by
  rw [pderiv_X_mul_X_mul_X]
  simp only [map_add, pderiv_mul, pderiv_C, zero_mul, pderiv_X_eq_C_ite]
  ring

private lemma sum_mul_eval_pderiv_X_mul_X_mul_X {σ R : Type*} [Fintype σ] [CommSemiring R]
    (u y : σ → R) (a b c : σ) :
    ∑ i : σ, u i * eval y (pderiv i (X a * X b * X c)) =
      u a * y b * y c + u b * y a * y c + u c * y a * y b := by
  classical
  simp only [pderiv_X_mul_X_mul_X, map_add, map_mul, eval_C, eval_X, mul_add,
    Finset.sum_add_distrib]
  have hsum : ∀ (v : σ) (z w : R),
      ∑ i : σ, u i * ((if i = v then (1 : R) else 0) * z * w) = u v * z * w := fun v z w ↦ by
    simp [mul_ite, mul_assoc]
  rw [hsum, hsum, hsum]

private lemma sum_eval_pderiv_pderiv_X_mul_X_mul_X_mul {σ R : Type*} [Fintype σ] [CommSemiring R]
    [DecidableEq σ] (x y : σ → R) (i a b c : σ) :
    ∑ j : σ, eval x (pderiv i (pderiv j (X a * X b * X c))) * y j =
      y a * ((if i = b then 1 else 0) * x c + (if i = c then 1 else 0) * x b) +
      y b * ((if i = a then 1 else 0) * x c + (if i = c then 1 else 0) * x a) +
      y c * ((if i = a then 1 else 0) * x b + (if i = b then 1 else 0) * x a) := by
  simp only [pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul, eval_C, eval_X, add_mul,
    Finset.sum_add_distrib]
  have hsum : ∀ (v : σ) (z : R),
      ∑ j : σ, (if j = v then (1 : R) else 0) * z * y j = y v * z := fun v z ↦ by
    simp [ite_mul, mul_comm z]
  rw [hsum, hsum, hsum]

end PrivateHelpers

/-! ### Hessian Matrix Definition, Symmetry, Functoriality, and Pointwise Semiring Linearity -/

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- The evaluated Hessian matrix of a multivariate polynomial `C : MvPolynomial σ R` at a point
`x : σ → R`, with `(i, j)`-entry
`MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j C))`. -/
noncomputable def cubicHessian (C : _root_.MvPolynomial σ R) (x : σ → R) : Matrix σ σ R :=
  Matrix.of fun i j ↦ _root_.MvPolynomial.eval x
    (_root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j C))

/-- Definitional matrix representation of `PaperLib.MvPolynomial.cubicHessian`. -/
theorem cubicHessian_def (C : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian C x =
      Matrix.of fun i j ↦ _root_.MvPolynomial.eval x
        (_root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j C)) := by
  rfl

@[simp, grind =]
theorem cubicHessian_apply (C : _root_.MvPolynomial σ R) (x : σ → R) (i j : σ) :
    cubicHessian C x i j =
      _root_.MvPolynomial.eval x
        (_root_.MvPolynomial.pderiv i (_root_.MvPolynomial.pderiv j C)) := by
  rfl

@[simp, grind =]
theorem zero_cubicHessian (x : σ → R) :
    cubicHessian (0 : _root_.MvPolynomial σ R) x = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem C_cubicHessian (r : R) (x : σ → R) :
    cubicHessian (_root_.MvPolynomial.C r : _root_.MvPolynomial σ R) x = 0 := by
  ext i j
  simp

@[simp, grind =]
theorem X_cubicHessian (k : σ) (x : σ → R) :
    cubicHessian (_root_.MvPolynomial.X k : _root_.MvPolynomial σ R) x = 0 := by
  classical
  ext i j
  simp only [cubicHessian_apply, pderiv_X_eq_C_ite, pderiv_C, map_zero, Matrix.zero_apply]

/-- Addition of polynomials induces entrywise addition of their Hessian matrices. -/
theorem add_cubicHessian (C₁ C₂ : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian (C₁ + C₂) x = cubicHessian C₁ x + cubicHessian C₂ x := by
  ext i j
  simp

/-- Scalar multiplication of a polynomial scales its Hessian matrix by the same scalar. -/
theorem smul_cubicHessian (r : R) (C : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian (r • C) x = r • cubicHessian C x := by
  ext i j
  simp

/-- Symmetry of the Hessian matrix `cubicHessian C x` from commutativity of formal partial
derivatives. -/
theorem isSymm_cubicHessian (C : _root_.MvPolynomial σ R) (x : σ → R) :
    (cubicHessian C x).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, pderiv_comm]

/-- Entrywise symmetry `cubicHessian C x i j = cubicHessian C x j i`. -/
theorem cubicHessian_comm (C : _root_.MvPolynomial σ R) (x : σ → R) (i j : σ) :
    cubicHessian C x i j = cubicHessian C x j i := by
  simp [pderiv_comm]

@[simp]
theorem transpose_cubicHessian (C : _root_.MvPolynomial σ R) (x : σ → R) :
    Matrix.transpose (cubicHessian C x) = cubicHessian C x :=
  (isSymm_cubicHessian C x).eq

/-- Functoriality of `PaperLib.MvPolynomial.cubicHessian` along a ring homomorphism
`f : R →+* S`. -/
theorem cubicHessian_map {S : Type*} [CommSemiring S] (f : R →+* S)
    (C : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian (C.map f) (f ∘ x) = (cubicHessian C x).map f := by
  ext i j
  simp [pderiv_map, eval_map, ← eval₂_comp]

/-- For a homogeneous polynomial `C` of degree `3`, the Hessian matrix vanishes at the origin
because all second partial derivatives are homogeneous of degree `1`. -/
theorem cubicHessian_zero {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3) :
    cubicHessian C 0 = 0 := by
  classical
  refine isHomogeneous_three_induction hC (fun C ↦ cubicHessian C 0 = 0) (by simp)
    (fun p q hp hq ↦ by simp [add_cubicHessian, hp, hq])
    (fun r p hp ↦ by simp [smul_cubicHessian, hp]) fun a b c ↦ ?_
  ext i j
  simp only [cubicHessian_apply, pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul, eval_C, eval_X,
    Pi.zero_apply, mul_zero, add_zero, Matrix.zero_apply]

/-- For a homogeneous polynomial `C` of degree `3`, `cubicHessian C` is additive in the evaluation
point. -/
theorem cubicHessian_add {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3) (x y : σ → R) :
    cubicHessian C (x + y) = cubicHessian C x + cubicHessian C y := by
  classical
  refine isHomogeneous_three_induction hC
    (fun C ↦ cubicHessian C (x + y) = cubicHessian C x + cubicHessian C y) (by simp)
    (fun p q hp hq ↦ by
      rw [add_cubicHessian, add_cubicHessian, add_cubicHessian, hp, hq]
      abel)
    (fun r p hp ↦ by simp [smul_cubicHessian, hp, smul_add]) fun a b c ↦ ?_
  ext i j
  simp only [cubicHessian_apply, Matrix.add_apply, pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul,
    eval_C, eval_X, Pi.add_apply]
  ring

/-- For a homogeneous polynomial `C` of degree `3`, `cubicHessian C` is homogeneous of degree `1`
with respect to scalar multiplication of the evaluation point. -/
theorem cubicHessian_smul {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3) (r : R)
    (x : σ → R) :
    cubicHessian C (r • x) = r • cubicHessian C x := by
  classical
  refine isHomogeneous_three_induction hC
    (fun C ↦ cubicHessian C (r • x) = r • cubicHessian C x) (by simp)
    (fun p q hp hq ↦ by simp [add_cubicHessian, hp, hq, smul_add])
    (fun s p hp ↦ by
      ext i j
      simp only [smul_cubicHessian, hp, Matrix.smul_apply, smul_eq_mul]
      ring)
    fun a b c ↦ ?_
  ext i j
  simp only [cubicHessian_apply, Matrix.smul_apply, pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul,
    eval_C, eval_X, Pi.smul_apply, smul_eq_mul]
  ring

end CommSemiring

/-! ### Euler Identities and Directional Taylor Expansion over Finite Index Types -/

section FintypeCommSemiring

variable {σ R : Type*} [Fintype σ] [CommSemiring R]

/-- First-order Euler identity for a homogeneous polynomial `C` of degree `3`:
`∑ i, x i * eval x (pderiv i C) = 3 * eval x C`. -/
theorem sum_mul_eval_pderiv_eq_three_mul {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (x : σ → R) :
    ∑ i : σ, x i * _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i C) =
      3 * _root_.MvPolynomial.eval x C := by
  refine isHomogeneous_three_induction hC
    (fun C ↦ ∑ i : σ, x i * eval x (pderiv i C) = 3 * eval x C) (by simp)
    (fun p q hp hq ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq])
    (fun r p hp ↦ by
      have hfactor : ∑ i : σ, x i * (r * eval x (pderiv i p)) =
          r * ∑ i : σ, x i * eval x (pderiv i p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [Derivation.map_smul, eval_smul_eq_mul, hfactor, hp]
      ring)
    fun a b c ↦ ?_
  rw [sum_mul_eval_pderiv_X_mul_X_mul_X]
  simp only [map_mul, eval_X]
  ring

/-- Second-order Euler identity for a homogeneous polynomial `C` of degree `3`: multiplying
`cubicHessian C x` by `x` recovers twice the gradient of `C` at `x`. -/
theorem mulVec_cubicHessian_self {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (x : σ → R) (i : σ) :
    (cubicHessian C x).mulVec x i =
      2 * _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i C) := by
  classical
  refine isHomogeneous_three_induction hC
    (fun C ↦ (cubicHessian C x).mulVec x i = 2 * eval x (pderiv i C)) (by simp)
    (fun p q hp hq ↦ by
      simp only [add_cubicHessian, Matrix.add_mulVec, Pi.add_apply, hp, hq, map_add, mul_add])
    (fun r p hp ↦ by
      simp only [smul_cubicHessian, Matrix.smul_mulVec, Pi.smul_apply, hp, Derivation.map_smul,
        eval_smul_eq_mul, smul_eq_mul]
      ring)
    fun a b c ↦ ?_
  rw [Matrix.mulVec, dotProduct]
  simp only [cubicHessian_apply]
  rw [sum_eval_pderiv_pderiv_X_mul_X_mul_X_mul, pderiv_X_mul_X_mul_X]
  simp only [map_add, map_mul, eval_C, eval_X]
  ring

/-- Full Euler identity for a homogeneous polynomial `C` of degree `3`: contracting
`cubicHessian C x` twice with `x` yields `6 * eval x C`. -/
theorem dotProduct_cubicHessian_mulVec_self {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (x : σ → R) :
    dotProduct x ((cubicHessian C x).mulVec x) = 6 * _root_.MvPolynomial.eval x C := by
  have hstep :
      dotProduct x ((cubicHessian C x).mulVec x) =
        2 * ∑ i : σ, x i * _root_.MvPolynomial.eval x (_root_.MvPolynomial.pderiv i C) := by
    simp only [dotProduct, mulVec_cubicHessian_self hC x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hstep, sum_mul_eval_pderiv_eq_three_mul hC x]
  ring

/-- Characteristic-free cubic Taylor expansion of a degree-`3` homogeneous polynomial `C` along an
affine line `y + t • v`. -/
theorem eval_add_smul_eq_of_isHomogeneous_three {C : _root_.MvPolynomial σ R}
    (hC : C.IsHomogeneous 3) (y v : σ → R) (t : R) :
    _root_.MvPolynomial.eval (y + t • v) C =
      _root_.MvPolynomial.eval y C +
        t * (∑ i : σ, v i * _root_.MvPolynomial.eval y (_root_.MvPolynomial.pderiv i C)) +
        t ^ 2 * (∑ i : σ, y i * _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C)) +
        t ^ 3 * _root_.MvPolynomial.eval v C := by
  refine isHomogeneous_three_induction hC
    (fun C ↦ eval (y + t • v) C =
      eval y C + t * (∑ i : σ, v i * eval y (pderiv i C)) +
        t ^ 2 * (∑ i : σ, y i * eval v (pderiv i C)) + t ^ 3 * eval v C) (by simp)
    (fun p q hp hq ↦ by
      simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
      abel)
    (fun r p hp ↦ by
      have hvy : ∑ i : σ, v i * (r * eval y (pderiv i p)) =
          r * ∑ i : σ, v i * eval y (pderiv i p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hyv : ∑ i : σ, y i * (r * eval v (pderiv i p)) =
          r * ∑ i : σ, y i * eval v (pderiv i p) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [eval_smul_eq_mul, Derivation.map_smul, hvy, hyv, hp]
      ring)
    fun a b c ↦ ?_
  rw [sum_mul_eval_pderiv_X_mul_X_mul_X, sum_mul_eval_pderiv_X_mul_X_mul_X]
  simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Characteristic-free expansion of a degree-`3` homogeneous polynomial `C` along an affine line
`y + t • v` directed by a singular zero `v` (`eval v C = 0` and `∀ i, eval v (pderiv i C) = 0`). -/
theorem eval_add_smul_of_singular_zero {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    {v : σ → R} (hv0 : _root_.MvPolynomial.eval v C = 0)
    (hvsing : ∀ i : σ, _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C) = 0)
    (y : σ → R) (t : R) :
    _root_.MvPolynomial.eval (y + t • v) C =
      _root_.MvPolynomial.eval y C +
        t * ∑ i : σ, v i * _root_.MvPolynomial.eval y (_root_.MvPolynomial.pderiv i C) := by
  rw [eval_add_smul_eq_of_isHomogeneous_three hC y v t]
  simp [hv0, hvsing]

end FintypeCommSemiring

/-! ### Pointwise Ring Linearity, Second Differences, and Singular-Line Invariance -/

section CommRing

variable {σ R : Type*} [CommRing R]

/-- Negating a polynomial negates its Hessian matrix. -/
theorem neg_cubicHessian (C : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian (-C) x = -cubicHessian C x := by
  ext i j
  simp

/-- Subtracting polynomials subtracts their Hessian matrices. -/
theorem sub_cubicHessian (C₁ C₂ : _root_.MvPolynomial σ R) (x : σ → R) :
    cubicHessian (C₁ - C₂) x = cubicHessian C₁ x - cubicHessian C₂ x := by
  ext i j
  simp

/-- For a homogeneous polynomial `C` of degree `3`, negating the evaluation point negates
`cubicHessian C`. -/
theorem cubicHessian_neg {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3) (x : σ → R) :
    cubicHessian C (-x) = -cubicHessian C x := by
  simpa using cubicHessian_smul hC (-1 : R) x

/-- For a homogeneous polynomial `C` of degree `3`, `cubicHessian C` preserves subtraction of
evaluation points. -/
theorem cubicHessian_sub {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3) (x y : σ → R) :
    cubicHessian C (x - y) = cubicHessian C x - cubicHessian C y := by
  rw [sub_eq_add_neg, cubicHessian_add hC, cubicHessian_neg hC, ← sub_eq_add_neg]

end CommRing

section FintypeCommRing

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- Characteristic-free second-difference bilinearization of a degree-`3` homogeneous polynomial:
for all `x y h : σ → R`, the second difference of `eval · C` along `(y, h)` at `x` decomposes into
its `x`-independent value at `0` plus `dotProduct x ((cubicHessian C h).mulVec y)`. -/
theorem secondDiff_eval_eq_cubicHessian {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (x y h : σ → R) :
    _root_.MvPolynomial.eval (x + y + h) C - _root_.MvPolynomial.eval (x + y) C -
        _root_.MvPolynomial.eval (x + h) C + _root_.MvPolynomial.eval x C =
      (_root_.MvPolynomial.eval (y + h) C - _root_.MvPolynomial.eval y C -
          _root_.MvPolynomial.eval h C) +
        dotProduct x ((cubicHessian C h).mulVec y) := by
  classical
  refine isHomogeneous_three_induction hC
    (fun C ↦ eval (x + y + h) C - eval (x + y) C - eval (x + h) C + eval x C =
      (eval (y + h) C - eval y C - eval h C) + dotProduct x ((cubicHessian C h).mulVec y))
    (by simp)
    (fun p q hp hq ↦ by
      simp only [map_add, add_cubicHessian, Matrix.add_mulVec, dotProduct_add]
      linear_combination hp + hq)
    (fun r p hp ↦ by
      simp only [eval_smul_eq_mul, smul_cubicHessian, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      linear_combination r * hp)
    fun a b c ↦ ?_
  have hbilin :
      dotProduct x ((cubicHessian (X a * X b * X c : _root_.MvPolynomial σ R) h).mulVec y) =
        y a * (x b * h c + x c * h b) +
        y b * (x a * h c + x c * h a) +
        y c * (x a * h b + x b * h a) := by
    simp only [dotProduct, Matrix.mulVec, cubicHessian_apply,
      sum_eval_pderiv_pderiv_X_mul_X_mul_X_mul, mul_add, Finset.sum_add_distrib]
    have hsum : ∀ (v : σ) (u z : R),
        ∑ i : σ, x i * (u * ((if i = v then (1 : R) else 0) * z)) = u * (x v * z) :=
      fun v u z ↦ by simp [mul_ite, mul_left_comm]
    rw [hsum, hsum, hsum, hsum, hsum, hsum]
  rw [hbilin]
  simp only [map_mul, eval_X, Pi.add_apply]
  ring

/-- Characteristic-free third-difference trilinearization of a degree-`3` homogeneous polynomial
`C` in terms of `dotProduct x ((cubicHessian C h).mulVec y)`. -/
theorem thirdDiff_eval_eq_cubicHessian {C : _root_.MvPolynomial σ R} (hC : C.IsHomogeneous 3)
    (x y h : σ → R) :
    _root_.MvPolynomial.eval (x + y + h) C - _root_.MvPolynomial.eval (x + y) C -
        _root_.MvPolynomial.eval (x + h) C - _root_.MvPolynomial.eval (y + h) C +
        _root_.MvPolynomial.eval x C + _root_.MvPolynomial.eval y C +
        _root_.MvPolynomial.eval h C =
      dotProduct x ((cubicHessian C h).mulVec y) := by
  linear_combination secondDiff_eval_eq_cubicHessian hC x y h

/-- If `v` is a singular zero of a homogeneous degree-`3` polynomial `C`, then the directional
derivative `∑ i, v i * eval · (pderiv i C)` is invariant under translation along `v`. -/
theorem sum_mul_eval_add_smul_pderiv_of_singular_zero {C : _root_.MvPolynomial σ R}
    (hC : C.IsHomogeneous 3) {v : σ → R} (hv0 : _root_.MvPolynomial.eval v C = 0)
    (hvsing : ∀ i : σ, _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C) = 0)
    (y : σ → R) (t : R) :
    ∑ i : σ, v i * _root_.MvPolynomial.eval (y + t • v) (_root_.MvPolynomial.pderiv i C) =
      ∑ i : σ, v i * _root_.MvPolynomial.eval y (_root_.MvPolynomial.pderiv i C) := by
  have h1 := eval_add_smul_of_singular_zero hC hv0 hvsing y (t + 1)
  have h2 := eval_add_smul_of_singular_zero hC hv0 hvsing (y + t • v) 1
  have hvec : y + (t + 1) • v = (y + t • v) + (1 : R) • v := by
    rw [add_smul, add_assoc]
  rw [hvec] at h1
  rw [eval_add_smul_of_singular_zero hC hv0 hvsing y t] at h2
  linear_combination h1 - h2

end FintypeCommRing

/-! ### Non-Singular Zero Slicing over Infinite and Characteristic-Zero Fields -/

section FieldSlicing

/-- Over any infinite field `K`, if a homogeneous degree-`3` polynomial `C` has a point `x₀` at
which `(cubicHessian C x₀).det ≠ 0` and admits a nonzero zero `v`, then `C` admits a nonzero
non-singular zero `w` (`eval w C = 0` and `eval w (pderiv i C) ≠ 0` for some `i`). -/
theorem exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero_of_infinite
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [Infinite K]
    {C : _root_.MvPolynomial σ K} (hC : C.IsHomogeneous 3)
    {x₀ : σ → K} (hdet : (cubicHessian C x₀).det ≠ 0)
    {v : σ → K} (hv_ne : v ≠ 0) (hv_zero : _root_.MvPolynomial.eval v C = 0) :
    ∃ w : σ → K, w ≠ 0 ∧ _root_.MvPolynomial.eval w C = 0 ∧
      ∃ i : σ, _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0 := by
  by_cases hns : ∃ i : σ, _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C) ≠ 0
  · exact ⟨v, hv_ne, hv_zero, hns⟩
  · push Not at hns
    let P_L : _root_.MvPolynomial σ K :=
      ∑ i : σ, _root_.MvPolynomial.C (v i) * _root_.MvPolynomial.pderiv i C
    have hmul_ne : (cubicHessian C x₀).mulVec v ≠ 0 := fun hmul ↦
      hv_ne (Matrix.eq_zero_of_mulVec_eq_zero hdet hmul)
    obtain ⟨j, hj⟩ : ∃ j : σ, (cubicHessian C x₀).mulVec v j ≠ 0 :=
      Function.ne_iff.mp hmul_ne
    have hpderiv_PL :
        _root_.MvPolynomial.eval x₀ (_root_.MvPolynomial.pderiv j P_L) =
          (cubicHessian C x₀).mulVec v j := by
      simp only [P_L, map_sum, pderiv_C_mul, map_mul, eval_C, Matrix.mulVec, dotProduct,
        cubicHessian_apply]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [pderiv_comm j i C, mul_comm]
    have hPL_ne : P_L ≠ 0 := by
      intro hPL0
      apply hj
      rw [← hpderiv_PL, hPL0]
      simp
    have hex_y : ∃ y : σ → K, _root_.MvPolynomial.eval y P_L ≠ 0 := by
      by_contra h_all
      push Not at h_all
      exact hPL_ne (_root_.MvPolynomial.funext fun y ↦ by simpa using h_all y)
    obtain ⟨y, hy⟩ := hex_y
    have hy_sum :
        ∑ i : σ, v i * _root_.MvPolynomial.eval y (_root_.MvPolynomial.pderiv i C) =
          _root_.MvPolynomial.eval y P_L := by
      simp [P_L]
    let t : K := -_root_.MvPolynomial.eval y C / _root_.MvPolynomial.eval y P_L
    let w : σ → K := y + t • v
    have hw_zero : _root_.MvPolynomial.eval w C = 0 := by
      rw [eval_add_smul_of_singular_zero hC hv_zero hns y t, hy_sum]
      simp [t, div_mul_cancel₀ _ hy]
    have hw_lin_ne :
        ∑ i : σ, v i * _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0 := by
      rw [sum_mul_eval_add_smul_pderiv_of_singular_zero hC hv_zero hns y t, hy_sum]
      exact hy
    obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ,
        v i * _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero hw_lin_ne
    have hwi_ne : _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0 :=
      right_ne_zero_of_mul hi
    have hw_ne : w ≠ 0 := by
      intro hw0
      rw [hw0] at hwi_ne
      apply hwi_ne
      refine isHomogeneous_three_induction hC (fun C ↦ eval (0 : σ → K) (pderiv i C) = 0)
        (by simp)
        (fun p q hp hq ↦ by rw [map_add, map_add, hp, hq, add_zero])
        (fun r p hp ↦ by rw [Derivation.map_smul, eval_smul_eq_mul, hp, mul_zero])
        fun a b c ↦ by
          rw [pderiv_X_mul_X_mul_X]
          simp only [map_add, map_mul, eval_C, eval_X, Pi.zero_apply, mul_zero, add_zero]
    exact ⟨w, hw_ne, hw_zero, i, hwi_ne⟩

/-- Over any field `K` of characteristic zero, if a homogeneous degree-`3` polynomial `C` has a
point `x₀` at which `(cubicHessian C x₀).det ≠ 0` and admits a nonzero zero `v`, then `C` admits
a nonzero non-singular zero `w` (`eval w C = 0` and `eval w (pderiv i C) ≠ 0` for some `i`). -/
theorem exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero
    {σ K : Type*} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    {C : _root_.MvPolynomial σ K} (hC : C.IsHomogeneous 3)
    {x₀ : σ → K} (hdet : (cubicHessian C x₀).det ≠ 0)
    {v : σ → K} (hv_ne : v ≠ 0) (hv_zero : _root_.MvPolynomial.eval v C = 0) :
    ∃ w : σ → K, w ≠ 0 ∧ _root_.MvPolynomial.eval w C = 0 ∧
      ∃ i : σ, _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0 :=
  exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero_of_infinite hC hdet hv_ne hv_zero

end FieldSlicing

/-! ### Nontrivial Witnesses and Sharpness Counterexample -/

section Witnesses

/-- Concrete nontrivial witness on `Fin 3 → ℚ`: the cubic form `X 0 ^ 3 + X 1 * X 2 ^ 2` is
homogeneous of degree `3`, possesses a nonzero singular zero `(0, 1, 0)`, has nonzero Hessian
determinant at `(1, 0, 1)`, and therefore admits a nonzero non-singular zero. -/
theorem exists_cubicForm_singular_zero_and_nonsingular_zero_rat :
    ∃ (C : _root_.MvPolynomial (Fin 3) ℚ) (x₀ v w : Fin 3 → ℚ),
      C.IsHomogeneous 3 ∧
      (cubicHessian C x₀).det ≠ 0 ∧
      v ≠ 0 ∧ _root_.MvPolynomial.eval v C = 0 ∧
      (∀ i : Fin 3, _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C) = 0) ∧
      w ≠ 0 ∧ _root_.MvPolynomial.eval w C = 0 ∧
      (∃ i : Fin 3, _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) ≠ 0) := by
  let C : _root_.MvPolynomial (Fin 3) ℚ := X 0 ^ 3 + X 1 * X 2 ^ 2
  let x₀ : Fin 3 → ℚ := ![1, 0, 1]
  let v : Fin 3 → ℚ := ![0, 1, 0]
  have hC_eq : C = X 0 * X 0 * X 0 + X 1 * X 2 * X 2 := by
    simp only [C]
    ring
  have hC : C.IsHomogeneous 3 := by
    refine IsHomogeneous.add (isHomogeneous_X_pow (0 : Fin 3) 3) ?_
    simpa using (isHomogeneous_X ℚ (1 : Fin 3)).mul (isHomogeneous_X_pow (2 : Fin 3) 2)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h1 : v 1 = 0 := congr_fun hv0 1
    norm_num [v] at h1
  have hv_zero : _root_.MvPolynomial.eval v C = 0 := by
    simp [C, v]
  have hv_sing : ∀ i : Fin 3, _root_.MvPolynomial.eval v (_root_.MvPolynomial.pderiv i C) = 0 := by
    intro i
    rw [hC_eq, map_add, pderiv_X_mul_X_mul_X, pderiv_X_mul_X_mul_X]
    fin_cases i <;> simp [v]
  have hdet : (cubicHessian C x₀).det ≠ 0 := by
    have hentry : ∀ i j : Fin 3,
        cubicHessian C x₀ i j =
          eval x₀ (pderiv i (pderiv j (X 0 * X 0 * X 0 : _root_.MvPolynomial (Fin 3) ℚ))) +
          eval x₀ (pderiv i (pderiv j (X 1 * X 2 * X 2 : _root_.MvPolynomial (Fin 3) ℚ))) := by
      intro i j
      rw [hC_eq, add_cubicHessian, Matrix.add_apply, cubicHessian_apply, cubicHessian_apply]
    rw [Matrix.det_fin_three]
    simp only [hentry, pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul, eval_C, eval_X, x₀]
    norm_num
  obtain ⟨w, hw_ne, hw_zero, hw_ns⟩ :=
    exists_nonsingular_zero_of_zero_of_det_cubicHessian_ne_zero hC hdet hv_ne hv_zero
  exact ⟨C, x₀, v, w, hC, hdet, hv_ne, hv_zero, hv_sing, hw_ne, hw_zero, hw_ns⟩

/-- Hypothesis-sharpness counterexample on `Fin 2 → ℚ`: the degenerate cubic form `X 0 ^ 3` is
homogeneous of degree `3` and has the nonzero zero `(0, 1)`, yet its Hessian determinant vanishes
identically and every zero of `X 0 ^ 3` is singular. -/
theorem exists_cubicForm_det_cubicHessian_eq_zero_and_forall_zero_singular_rat :
    ∃ (C : _root_.MvPolynomial (Fin 2) ℚ) (v : Fin 2 → ℚ),
      C.IsHomogeneous 3 ∧
      v ≠ 0 ∧ _root_.MvPolynomial.eval v C = 0 ∧
      (∀ x : Fin 2 → ℚ, (cubicHessian C x).det = 0) ∧
      (∀ w : Fin 2 → ℚ, _root_.MvPolynomial.eval w C = 0 →
        ∀ i : Fin 2, _root_.MvPolynomial.eval w (_root_.MvPolynomial.pderiv i C) = 0) := by
  let C : _root_.MvPolynomial (Fin 2) ℚ := X 0 ^ 3
  let v : Fin 2 → ℚ := ![0, 1]
  have hC_eq : C = X 0 * X 0 * X 0 := by
    simp only [C]
    ring
  refine ⟨C, v, isHomogeneous_X_pow (0 : Fin 2) 3, ?_, ?_, ?_, ?_⟩
  · intro hv0
    have h1 : v 1 = 0 := congr_fun hv0 1
    norm_num [v] at h1
  · simp [C, v]
  · intro x
    rw [Matrix.det_fin_two]
    simp only [cubicHessian_apply, hC_eq, pderiv_pderiv_X_mul_X_mul_X, map_add, map_mul, eval_C,
      eval_X]
    ring
  · intro w hw i
    have hw0 : w 0 = 0 := by
      have hpow : w 0 ^ 3 = 0 := by simpa [C] using hw
      exact eq_zero_of_pow_eq_zero hpow
    rw [hC_eq, pderiv_X_mul_X_mul_X]
    fin_cases i <;> simp [hw0]

end Witnesses

end PaperLib.MvPolynomial
