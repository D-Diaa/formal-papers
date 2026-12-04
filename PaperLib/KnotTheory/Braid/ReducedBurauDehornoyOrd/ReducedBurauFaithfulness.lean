/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.RepresentationTheory.Braid.SquierForm
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.KnotTheory.Burau.Normalization

import PaperLib.GroupTheory.BoundedCohomology.Rademacher
import PaperLib.NumberTheory.Modular.FreeProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.DSimpPercent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Braid.Basic
import TauCeti.KnotTheory.Burau.Reduced.Alexander
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.ModularGroup

/-!
# Reduced Burau Representation, Squier's Hermitian Form, and Three-Strand Faithfulness

This module develops the reduced Burau representation `TauCeti.KnotTheory.reducedBurauCol` on
the Artin braid groups `TauCeti.BraidGroup n`:

1. **Laurent Squier Hermitian invariance and reduced Burau determinants**: defines the Laurent
   invert-conjugate transpose `laurentInvertConjTranspose` on matrices over `R[T;T⁻¹]`, proves
   Squier's sesquilinear and Hermitian unitarity identities over `R[T;T⁻¹]` and over any star
   commutative ring `R` at unit roots of unity, computes the cyclotomic determinant of
   `hermitianSquierMatrix`, and ties `reducedBurauDet` to `ArtinGroup.exponentSum`.
2. **Three-strand faithfulness via `PSL(2, ℤ)` and Alexander closure**: evaluates
   `reducedBurauCol 3` on `halfTwist3` and `fullTwist3`, constructs `braid3ToPSL2Z` and the
   canonical isomorphism `quotientFullTwist3EquivPSL2Z : BraidGroup 3 ⧸ ⟨fullTwist3⟩ ≃* PSL(2, ℤ)`,
   identifies `ker (reducedBurauCol 3 (-1 : ℤˣ)) = Subgroup.zpowers (fullTwist3 ^ 2)`, deduces
   injectivity of `reducedBurauCol 3 (LaurentPolynomial.genericUnit ℤ)`, and links
   `det_reducedBurauCol_sub_one` with `normalizedBurauAlexander`.

## Main definitions

In `PaperLib.KnotTheory.Braid.ReducedBurau`:
* `laurentInvertConjTranspose`, `reducedBurauDet`
* `halfTwist3`, `fullTwist3`, `braid3ToPSL2Z`, `quotientFullTwist3EquivPSL2Z`,
  `reducedBurauColThreeNegOneToSL2Z`

## Main results

In `PaperLib.KnotTheory.Braid.ReducedBurau`:
* `det_hermitianSquierMatrix`,
  `reducedBurauCol_laurentInvertTranspose_mul_squierMatrix_mul`,
  `reducedBurauCol_laurentInvertTranspose_mul_hermitianSquierMatrix_mul`
* `reducedBurauDet_eq_neg_pow_exponentSum`,
  `reducedBurauMatrix_squierHermitian_unitary`,
  `reducedBurauMatrix_squierHermitian_unitary_complex`
* `braid3ToPSL2Z_ker`, `ker_reducedBurauCol_three_neg_one`,
  `reducedBurauCol_three_genericUnit_injective`
* `det_reducedBurauCol_sub_one_eq_normalizedBurauAlexander`,
  `reducedBurau_threeStrand_faithful_det`

## References

* J. S. Birman, *Braids, Links, and Mapping Class Groups*, Annals of Mathematics Studies 82,
  Princeton University Press, 1974 (Chapter 3, ISBN 0-691-08149-2).
* C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics 247, Springer, New York,
  2008 (Chapter 3, doi:10.1007/978-0-387-68548-9).
* W. Magnus and A. Peluso, *On a theorem of V. I. Arnol'd*, Comm. Pure Appl. Math. 22 (1969),
  683–692 (doi:10.1002/cpa.3160220508).
* C. C. Squier, *The Burau representation is unitary*, Proc. Amer. Math. Soc. 90 (1984),
  199–202 (doi:10.1090/s0002-9939-1984-0727232-8).
-/

public section

open Matrix LaurentPolynomial
open scoped MatrixGroups

namespace PaperLib.KnotTheory.Braid.ReducedBurau

/-! ### 1. Laurent Invert-Conjugate Transpose, Squier Hermitian Unitarity, and Determinants -/

section LaurentInvertTranspose

variable {R : Type*} [CommSemiring R] {ι κ μ : Type*}

/-- Laurent invert-conjugate transpose `M♯ = (M.map LaurentPolynomial.invert)ᵀ` for matrices over
`R[T;T⁻¹]`. -/
noncomputable def laurentInvertConjTranspose (M : Matrix ι κ R[T;T⁻¹]) :
    Matrix κ ι R[T;T⁻¹] :=
  (M.map LaurentPolynomial.invert)ᵀ

/-- Definitional unfolding of `laurentInvertConjTranspose`. -/
theorem laurentInvertConjTranspose_def (M : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose M = (M.map LaurentPolynomial.invert)ᵀ := (rfl)

/-- Entrywise evaluation of `laurentInvertConjTranspose`. -/
@[simp, grind =]
theorem laurentInvertConjTranspose_apply (M : Matrix ι κ R[T;T⁻¹]) (j : κ) (i : ι) :
    laurentInvertConjTranspose M j i = LaurentPolynomial.invert (M i j) := (rfl)

/-- `laurentInvertConjTranspose` is an involution. -/
@[simp]
theorem laurentInvertConjTranspose_laurentInvertConjTranspose (M : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose (laurentInvertConjTranspose M) = M :=
  Matrix.ext fun i j ↦ by
    simpa [laurentInvertConjTranspose_apply] using
      (LaurentPolynomial.invert (R := R)).symm_apply_apply (M i j)

/-- `laurentInvertConjTranspose` preserves zero matrices. -/
@[simp]
theorem laurentInvertConjTranspose_zero :
    laurentInvertConjTranspose (0 : Matrix ι κ R[T;T⁻¹]) = 0 :=
  Matrix.ext fun _ _ ↦ by simp

/-- `laurentInvertConjTranspose` preserves identity matrices. -/
@[simp]
theorem laurentInvertConjTranspose_one [DecidableEq ι] :
    laurentInvertConjTranspose (1 : Matrix ι ι R[T;T⁻¹]) = 1 :=
  Matrix.ext fun i j ↦ by
    rw [laurentInvertConjTranspose_apply]
    by_cases hij : i = j
    · subst hij; simp
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij), map_zero]

/-- `laurentInvertConjTranspose` distributes over addition. -/
@[simp]
theorem laurentInvertConjTranspose_add (A B : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose (A + B) =
      laurentInvertConjTranspose A + laurentInvertConjTranspose B :=
  Matrix.ext fun _ _ ↦ by simp

/-- `laurentInvertConjTranspose` reverses matrix multiplication. -/
theorem laurentInvertConjTranspose_mul [Fintype κ]
    (A : Matrix ι κ R[T;T⁻¹]) (B : Matrix κ μ R[T;T⁻¹]) :
    laurentInvertConjTranspose (A * B) =
      laurentInvertConjTranspose B * laurentInvertConjTranspose A :=
  Matrix.ext fun _ _ ↦ by
    simp [laurentInvertConjTranspose_apply, Matrix.mul_apply, map_sum, map_mul, mul_comm]

/-- `laurentInvertConjTranspose` scales by `LaurentPolynomial.invert c`. -/
@[simp]
theorem laurentInvertConjTranspose_smul (c : R[T;T⁻¹]) (M : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose (c • M) =
      LaurentPolynomial.invert c • laurentInvertConjTranspose M :=
  Matrix.ext fun _ _ ↦ by simp

end LaurentInvertTranspose

section LaurentInvertRing

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- `laurentInvertConjTranspose` negates along with negation. -/
@[simp]
theorem laurentInvertConjTranspose_neg (M : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose (-M) = -laurentInvertConjTranspose M :=
  Matrix.ext fun _ _ ↦ by simp

/-- `laurentInvertConjTranspose` distributes over subtraction. -/
@[simp]
theorem laurentInvertConjTranspose_sub (A B : Matrix ι κ R[T;T⁻¹]) :
    laurentInvertConjTranspose (A - B) =
      laurentInvertConjTranspose A - laurentInvertConjTranspose B :=
  Matrix.ext fun _ _ ↦ by simp

/-- The Hermitian Squier matrix at the generic Laurent unit is fixed by
`laurentInvertConjTranspose`. -/
@[simp]
theorem laurentInvertConjTranspose_hermitianSquierMatrix_genericUnit (m : ℕ) :
    laurentInvertConjTranspose
        (TauCeti.KnotTheory.hermitianSquierMatrix m (LaurentPolynomial.genericUnit R)) =
      TauCeti.KnotTheory.hermitianSquierMatrix m (LaurentPolynomial.genericUnit R) :=
  Matrix.ext fun i j ↦ by
    rw [laurentInvertConjTranspose_apply]
    by_cases hij : i = j
    · subst hij
      rw [TauCeti.KnotTheory.hermitianSquierMatrix_self,
        LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]; simp [add_comm]
    · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · rw [TauCeti.KnotTheory.hermitianSquierMatrix_of_succ_rev _ _ h1,
          TauCeti.KnotTheory.hermitianSquierMatrix_of_succ _ _ h1,
          LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]; simp
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
        · rw [TauCeti.KnotTheory.hermitianSquierMatrix_of_succ _ _ h2,
            TauCeti.KnotTheory.hermitianSquierMatrix_of_succ_rev _ _ h2,
            LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]; simp
        · have hna : (i : ℕ) + 2 ≤ (j : ℕ) ∨ (j : ℕ) + 2 ≤ (i : ℕ) := by
            have : (i : ℕ) ≠ (j : ℕ) := fun hv ↦ hij (Fin.ext hv); omega
          rw [TauCeti.KnotTheory.hermitianSquierMatrix_of_not_adjacent _ _ hna.symm,
            TauCeti.KnotTheory.hermitianSquierMatrix_of_not_adjacent _ _ hna]; simp

end LaurentInvertRing

section SquierAndReducedBurau

variable {R : Type*} [CommRing R]

/-- Determinant of the Hermitian Squier matrix `S_m(s) = s⁻¹ • H_m(s²)`. -/
theorem det_hermitianSquierMatrix (m : ℕ) (s : Rˣ) :
    (TauCeti.KnotTheory.hermitianSquierMatrix m s).det =
      ((s⁻¹ : Rˣ) : R) ^ m * ∑ j ∈ Finset.range (m + 1), (s : R) ^ (2 * j) := by
  rw [TauCeti.KnotTheory.hermitianSquierMatrix_def, Matrix.det_smul, Fintype.card_fin,
    TauCeti.KnotTheory.det_squierMatrix]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul]

/-- Entrywise Laurent inversion sends `reducedBurauCol n (genericUnit R) b` to
`reducedBurauCol n (genericUnit R)⁻¹ b`. -/
theorem map_invert_coe_reducedBurauCol (n : ℕ) (b : TauCeti.BraidGroup n) :
    (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R) b :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]).map
      ((LaurentPolynomial.invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingHom) =
      (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R)⁻¹ b :
        Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) :=
  TauCeti.KnotTheory.map_coe_reducedBurauCol_of_eq _ n
    (by simp [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv]) b

/-- Squier's sesquilinear invariance identity over `R[T;T⁻¹]` using
`laurentInvertConjTranspose` at `T` and `T⁻¹`. -/
theorem reducedBurauCol_laurentInvertTranspose_mul_squierMatrix_mul (n : ℕ)
    (b : TauCeti.BraidGroup n) :
    laurentInvertConjTranspose
          (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R) b :
            Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) *
        TauCeti.KnotTheory.squierMatrix (n - 1) (LaurentPolynomial.T (-1)) *
        (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R) b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) =
      TauCeti.KnotTheory.squierMatrix (n - 1) (LaurentPolynomial.T (-1)) := by
  have hmap :
      (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R) b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]).map ⇑LaurentPolynomial.invert =
        (TauCeti.KnotTheory.reducedBurauCol n (LaurentPolynomial.genericUnit R)⁻¹ b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) :=
    map_invert_coe_reducedBurauCol n b
  rw [laurentInvertConjTranspose_def, hmap]
  simpa [LaurentPolynomial.genericUnit_inv, inv_inv] using
    TauCeti.KnotTheory.reducedBurauCol_transpose_mul_squierMatrix_mul
      (R := R[T;T⁻¹]) (n := n) (LaurentPolynomial.genericUnit R)⁻¹ b

/-- Squier Hermitian unitarity over `R[T;T⁻¹]` using `laurentInvertConjTranspose` and
`hermitianSquierMatrix` at `s = genericUnit R` and `t = s⁻²`. -/
theorem reducedBurauCol_laurentInvertTranspose_mul_hermitianSquierMatrix_mul (n : ℕ)
    (b : TauCeti.BraidGroup n) :
    laurentInvertConjTranspose
          (TauCeti.KnotTheory.reducedBurauCol n ((LaurentPolynomial.genericUnit R) ^ 2)⁻¹ b :
            Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) *
        TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) (LaurentPolynomial.genericUnit R) *
        (TauCeti.KnotTheory.reducedBurauCol n ((LaurentPolynomial.genericUnit R) ^ 2)⁻¹ b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) =
      TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) (LaurentPolynomial.genericUnit R) := by
  have hmap :
      (TauCeti.KnotTheory.reducedBurauCol n ((LaurentPolynomial.genericUnit R) ^ 2)⁻¹ b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]).map ⇑LaurentPolynomial.invert =
        (TauCeti.KnotTheory.reducedBurauCol n ((LaurentPolynomial.genericUnit R) ^ 2) b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R[T;T⁻¹]) :=
    TauCeti.KnotTheory.map_coe_reducedBurauCol_of_eq
      ((LaurentPolynomial.invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingHom) n
      (by simp [LaurentPolynomial.genericUnit_val, LaurentPolynomial.genericUnit_inv, sq]) b
  rw [laurentInvertConjTranspose_def, hmap, TauCeti.KnotTheory.hermitianSquierMatrix_def,
    Matrix.mul_smul, Matrix.smul_mul]
  congr 1; rw [← Units.val_pow_eq_pow_val]
  exact TauCeti.KnotTheory.reducedBurauCol_transpose_mul_squierMatrix_mul
    (R := R[T;T⁻¹]) (n := n) ((LaurentPolynomial.genericUnit R) ^ 2) b

/-- Determinant of the reduced Burau representation `reducedBurauCol n t b`. -/
def reducedBurauDet (n : ℕ) (t : Rˣ) (b : TauCeti.BraidGroup n) : R :=
  (TauCeti.KnotTheory.reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).det

/-- Definitional unfolding of `reducedBurauDet`. -/
theorem reducedBurauDet_def (n : ℕ) (t : Rˣ) (b : TauCeti.BraidGroup n) :
    reducedBurauDet n t b =
      (TauCeti.KnotTheory.reducedBurauCol n t b : Matrix (Fin (n - 1)) (Fin (n - 1)) R).det := (rfl)

/-- `reducedBurauDet` evaluates to `1` on the trivial braid. -/
@[simp, grind =]
theorem reducedBurauDet_one (n : ℕ) (t : Rˣ) :
    reducedBurauDet n t (1 : TauCeti.BraidGroup n) = 1 := by simp [reducedBurauDet_def]

/-- `reducedBurauDet` is multiplicative in the braid argument. -/
@[simp]
theorem reducedBurauDet_mul (n : ℕ) (t : Rˣ) (a b : TauCeti.BraidGroup n) :
    reducedBurauDet n t (a * b) = reducedBurauDet n t a * reducedBurauDet n t b := by
  simp [reducedBurauDet_def, Matrix.det_mul]

/-- `reducedBurauDet` is always a unit, with inverse `reducedBurauDet n t b⁻¹`. -/
@[simp]
theorem reducedBurauDet_inv_mul (n : ℕ) (t : Rˣ) (b : TauCeti.BraidGroup n) :
    reducedBurauDet n t b⁻¹ * reducedBurauDet n t b = 1 := by
  rw [← reducedBurauDet_mul, inv_mul_cancel, reducedBurauDet_one]

/-- `reducedBurauDet` is a unit in `R`. -/
theorem isUnit_reducedBurauDet (n : ℕ) (t : Rˣ) (b : TauCeti.BraidGroup n) :
    IsUnit (reducedBurauDet n t b) :=
  isUnit_iff_exists_inv.mpr ⟨reducedBurauDet n t b⁻¹, by rw [mul_comm, reducedBurauDet_inv_mul]⟩

/-- Explicit exponent-sum formula for `reducedBurauDet`:
`det (β̄_{n, t}(b)) = ((-t : Rˣ) ^ (exponentSum b) : R)`. -/
theorem reducedBurauDet_eq_neg_pow_exponentSum (n : ℕ) (t : Rˣ) (b : TauCeti.BraidGroup n) :
    reducedBurauDet n t b =
      (((-t : Rˣ) ^ Multiplicative.toAdd
        (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A (n - 1)) b) : Rˣ) : R) := by
  simpa [reducedBurauDet_def] using
    congrArg (fun u : Rˣ ↦ (u : R)) (TauCeti.KnotTheory.det_reducedBurauCol t b)

/-- On every Artin generator `sigma i`, `reducedBurauDet` equals `-t`. -/
@[simp]
theorem reducedBurauDet_sigma (n : ℕ) (t : Rˣ) (i : Fin (n - 1)) :
    reducedBurauDet n t (TauCeti.BraidGroup.sigma i) = -(t : R) := by
  rw [reducedBurauDet_eq_neg_pow_exponentSum, TauCeti.BraidGroup.exponentSum_sigma,
    toAdd_ofAdd, zpow_one, Units.val_neg]

/-- **Squier Hermitian Unitarity Theorem** over any star commutative ring `R` at a unit `s`
satisfying `star s = s⁻¹`: `hermitianSquierMatrix (n - 1) s` is Hermitian, invariant under
`(reducedBurauCol n (s ^ 2)⁻¹ b)ᴴ * · * (reducedBurauCol n (s ^ 2)⁻¹ b)`, and has explicit
cyclotomic determinant. -/
theorem reducedBurauMatrix_squierHermitian_unitary
    [StarRing R] (n : ℕ) (s : Rˣ)
    (hs : star (s : R) = ((s⁻¹ : Rˣ) : R)) (b : TauCeti.BraidGroup n) :
    (TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s).IsHermitian ∧
      (TauCeti.KnotTheory.reducedBurauCol n (s ^ 2)⁻¹ b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) R)ᴴ *
          TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s *
          (TauCeti.KnotTheory.reducedBurauCol n (s ^ 2)⁻¹ b :
            Matrix (Fin (n - 1)) (Fin (n - 1)) R) =
        TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s ∧
      (TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s).det =
        ((s⁻¹ : Rˣ) : R) ^ (n - 1) * ∑ j ∈ Finset.range (n - 1 + 1), (s : R) ^ (2 * j) :=
  ⟨TauCeti.KnotTheory.isHermitian_hermitianSquierMatrix (n - 1) hs,
    TauCeti.KnotTheory.reducedBurauCol_conjTranspose_mul_hermitianSquierMatrix_mul hs b,
    det_hermitianSquierMatrix (n - 1) s⟩

/-- Complex specialization of Squier Hermitian unitarity for any unit `s : ℂˣ` lying in
`unitary ℂ`. -/
theorem reducedBurauMatrix_squierHermitian_unitary_complex (n : ℕ) (s : ℂˣ)
    (hs : (s : ℂ) ∈ unitary ℂ) (b : TauCeti.BraidGroup n) :
    (TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s).IsHermitian ∧
      (TauCeti.KnotTheory.reducedBurauCol n (s ^ 2)⁻¹ b :
          Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ)ᴴ *
          TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s *
          (TauCeti.KnotTheory.reducedBurauCol n (s ^ 2)⁻¹ b :
            Matrix (Fin (n - 1)) (Fin (n - 1)) ℂ) =
        TauCeti.KnotTheory.hermitianSquierMatrix (n - 1) s := by
  have hstar : star (s : ℂ) = ((s⁻¹ : ℂˣ) : ℂ) := by
    simpa only [Units.val_inv_eq_inv_val] using eq_inv_of_mul_eq_one_left (Unitary.mem_iff.mp hs).1
  exact ⟨(reducedBurauMatrix_squierHermitian_unitary n s hstar b).1,
    (reducedBurauMatrix_squierHermitian_unitary n s hstar b).2.1⟩

end SquierAndReducedBurau

/-! ### 2. Three-Strand Faithfulness via `PSL(2, ℤ)` at `t = -1` and Alexander Closure -/

section ThreeStrandFaithfulnessAndAlexander

open TauCeti.BraidGroup (sigma)
open TauCeti.KnotTheory (reducedBurauCol)

/-- The Garside half-twist `Δ = σ₀ σ₁ σ₀` on three strands. -/
def halfTwist3 : TauCeti.BraidGroup 3 := sigma 0 * sigma 1 * sigma 0

/-- Definitional unfolding of `halfTwist3`. -/
theorem halfTwist3_def : halfTwist3 = sigma 0 * sigma 1 * sigma 0 := (rfl)

/-- Braid relation rewriting `halfTwist3` as `σ₁ σ₀ σ₁`. -/
theorem halfTwist3_braid : halfTwist3 = sigma 1 * sigma 0 * sigma 1 := by
  rw [halfTwist3_def]; exact TauCeti.BraidGroup.sigma_braid (n := 3) (i := 0) (j := 1) (Or.inl rfl)

/-- The Garside full twist `Δ² = (σ₀ σ₁ σ₀)²` on three strands. -/
def fullTwist3 : TauCeti.BraidGroup 3 := halfTwist3 ^ 2

/-- Definitional unfolding of `fullTwist3`. -/
theorem fullTwist3_def : fullTwist3 = halfTwist3 ^ 2 := (rfl)

/-- Conjugation action of `halfTwist3` swaps `σ₀` and `σ₁`: `Δ σ₀ = σ₁ Δ`. -/
theorem halfTwist3_mul_sigma_zero : halfTwist3 * sigma 0 = sigma 1 * halfTwist3 := by
  conv_lhs => rw [halfTwist3_braid]
  simp only [halfTwist3_def, mul_assoc]

/-- Conjugation action of `halfTwist3` swaps `σ₀` and `σ₁`: `Δ σ₁ = σ₀ Δ`. -/
theorem halfTwist3_mul_sigma_one : halfTwist3 * sigma 1 = sigma 0 * halfTwist3 := by
  conv_lhs => rw [halfTwist3_def]
  conv_rhs => rw [halfTwist3_braid]
  simp only [mul_assoc]

/-- `fullTwist3` commutes with every Artin generator `σᵢ` of `BraidGroup 3`. -/
theorem fullTwist3_comm_sigma (i : Fin (3 - 1)) : Commute fullTwist3 (sigma i) := by
  fin_cases i
  · change fullTwist3 * sigma 0 = sigma 0 * fullTwist3
    rw [fullTwist3_def, sq, mul_assoc, halfTwist3_mul_sigma_zero, ← mul_assoc,
      halfTwist3_mul_sigma_one, mul_assoc]
  · change fullTwist3 * sigma 1 = sigma 1 * fullTwist3
    rw [fullTwist3_def, sq, mul_assoc, halfTwist3_mul_sigma_one, ← mul_assoc,
      halfTwist3_mul_sigma_zero, mul_assoc]

/-- `fullTwist3` lies in the center of `BraidGroup 3`. -/
theorem fullTwist3_mem_center : fullTwist3 ∈ Subgroup.center (TauCeti.BraidGroup 3) := by
  rw [Subgroup.mem_center_iff]; intro b
  induction b using TauCeti.BraidGroup.sigma_induction_on with
  | sigma i => exact (fullTwist3_comm_sigma i).symm.eq
  | one => simp
  | mul x y hx hy => rw [mul_assoc, hy, ← mul_assoc, hx, mul_assoc]
  | inv x hx => calc x⁻¹ * fullTwist3 = x⁻¹ * (fullTwist3 * x) * x⁻¹ := by group
      _ = fullTwist3 * x⁻¹ := by rw [← hx]; group

/-- The cyclic subgroup generated by `fullTwist3` is normal in `BraidGroup 3`. -/
scoped instance instNormalZPowersFullTwist3 : (Subgroup.zpowers fullTwist3).Normal :=
  Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr fullTwist3_mem_center)

/-- Reduced Burau matrix of `halfTwist3` in the Burau-column basis. -/
theorem coe_reducedBurauCol_halfTwist3 {R : Type*} [CommRing R] (t : Rˣ) :
    (reducedBurauCol 3 t halfTwist3 : Matrix (Fin 2) (Fin 2) R) =
      !![0, -(t : R) ^ 2; -(t : R), 0] := by
  simp only [halfTwist3_def, map_mul, Units.val_mul, TauCeti.KnotTheory.coe_reducedBurauCol_sigma,
    TauCeti.KnotTheory.reducedBurauColMatrix_three_zero,
    TauCeti.KnotTheory.reducedBurauColMatrix_three_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sq]

/-- Reduced Burau matrix of `fullTwist3` is scalar multiplication by `t³`. -/
theorem coe_reducedBurauCol_fullTwist3 {R : Type*} [CommRing R] (t : Rˣ) :
    (reducedBurauCol 3 t fullTwist3 : Matrix (Fin 2) (Fin 2) R) = ((t : R) ^ 3) • 1 := by
  simp only [fullTwist3_def, sq, map_mul, Units.val_mul, coe_reducedBurauCol_halfTwist3]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

private def scalarMatrixHom (R : Type*) [CommRing R] : Rˣ →* (Matrix (Fin 2) (Fin 2) R)ˣ where
  toFun c := ⟨(c : R) • 1, ((c⁻¹ : Rˣ) : R) • 1, by simp [smul_smul], by simp [smul_smul]⟩
  map_one' := Units.ext (by simp)
  map_mul' _ _ := Units.ext (by simp [smul_smul, mul_comm])

/-- Reduced Burau matrix of `fullTwist3 ^ k` is scalar multiplication by `t ^ (3 * k)`. -/
theorem coe_reducedBurauCol_fullTwist3_zpow {R : Type*} [CommRing R] (t : Rˣ) (k : ℤ) :
    (reducedBurauCol 3 t (fullTwist3 ^ k) : Matrix (Fin 2) (Fin 2) R) =
      ((t ^ (3 * k) : Rˣ) : R) • 1 := by
  have h1 : reducedBurauCol 3 t fullTwist3 = scalarMatrixHom R (t ^ 3) := Units.ext <| by
    simpa [scalarMatrixHom, Units.val_pow_eq_pow_val] using coe_reducedBurauCol_fullTwist3 t
  have hpow := congrArg Units.val <|
    (map_zpow (reducedBurauCol 3 t) fullTwist3 k).trans (by rw [h1, ← map_zpow])
  rw [← zpow_natCast t 3, ← _root_.zpow_mul] at hpow; exact hpow

private lemma rademacherL_rademacherR_inv_braid :
    ModularGroup.rademacherL * ModularGroup.rademacherR⁻¹ * ModularGroup.rademacherL =
      (ModularGroup.S : PSL(2, ℤ)) ∧
    ModularGroup.rademacherR⁻¹ * ModularGroup.rademacherL * ModularGroup.rademacherR⁻¹ =
      (ModularGroup.S : PSL(2, ℤ)) := by
  let s : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod 2))
  let u : Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) :=
    Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod 3))
  have hs_sq : s * s = 1 := by
    rw [← sq]; dsimp only [s]; rw [← map_pow, ← ofAdd_nsmul]
    simp [show (2 • (1 : ZMod 2)) = 0 by decide]
  have hu_cube : u * u * u = 1 := by
    rw [show u * u * u = u ^ 3 by rw [pow_three, mul_assoc]]; dsimp only [u]
    rw [← map_pow, ← ofAdd_nsmul]; simp [show (3 • (1 : ZMod 3)) = 0 by decide]
  have hu_inv : (Monoid.Coprod.inr (Multiplicative.ofAdd (2 : ZMod 3)) :
      Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))⁻¹ = u := by
    dsimp only [u]; rw [← MonoidHom.map_inv]; congr 1
  have hR : ModularGroup.psl2zCoprodEquivSU.symm ModularGroup.rademacherR⁻¹ = u * s := by
    rw [map_inv, ModularGroup.psl2zCoprodEquivSU_symm_rademacherR, _root_.mul_inv_rev,
      inv_eq_iff_mul_eq_one.mpr hs_sq, hu_inv]
  constructor <;> apply ModularGroup.psl2zCoprodEquivSU.symm.injective <;>
    simp only [map_mul, ModularGroup.psl2zCoprodEquivSU_symm_rademacherL, hR,
      ModularGroup.psl2zCoprodEquivSU_symm_coe_S]
  · calc s * u * (u * s) * (s * u) = s * u * u * (s * s) * u := by group
      _ = s * (u * u * u) := by rw [hs_sq, mul_one]; group
      _ = s := by rw [hu_cube, mul_one]
  · calc u * s * (s * u) * (u * s) = u * (s * s) * u * u * s := by group
      _ = (u * u * u) * s := by rw [hs_sq, mul_one]
      _ = s := by rw [hu_cube, one_mul]

/-- Canonical surjective homomorphism `BraidGroup 3 →* PSL(2, ℤ)` sending `σ₀ ↦ rademacherL = T`
and `σ₁ ↦ rademacherR⁻¹ = S * T * S`. -/
def braid3ToPSL2Z : TauCeti.BraidGroup 3 →* PSL(2, ℤ) :=
  TauCeti.BraidGroup.lift ![ModularGroup.rademacherL, ModularGroup.rademacherR⁻¹]
    (fun {i j} h ↦ by fin_cases i <;> fin_cases j <;> simp at h)
    (fun {i j} h ↦ by
      fin_cases i <;> fin_cases j
      · simp at h
      · exact rademacherL_rademacherR_inv_braid.1.trans rademacherL_rademacherR_inv_braid.2.symm
      · exact rademacherL_rademacherR_inv_braid.2.trans rademacherL_rademacherR_inv_braid.1.symm
      · simp at h)

/-- Value of `braid3ToPSL2Z` on `σ₀`. -/
@[simp]
theorem braid3ToPSL2Z_sigma_zero :
    braid3ToPSL2Z (sigma 0) = (ModularGroup.T : PSL(2, ℤ)) := by
  simp [braid3ToPSL2Z, ModularGroup.rademacherL_def]

/-- Value of `braid3ToPSL2Z` on `σ₁`. -/
@[simp]
theorem braid3ToPSL2Z_sigma_one :
    braid3ToPSL2Z (sigma 1) =
      (ModularGroup.S : PSL(2, ℤ)) * (ModularGroup.T : PSL(2, ℤ)) *
        (ModularGroup.S : PSL(2, ℤ)) := by
  have hs1 : braid3ToPSL2Z (sigma 1) = ModularGroup.rademacherR⁻¹ := by simp [braid3ToPSL2Z]
  rw [hs1, ModularGroup.rademacherR_def, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv,
    TauCeti.ModularGroup.coe_S_inv, mul_assoc]

/-- Value of `braid3ToPSL2Z` on `halfTwist3`. -/
@[simp]
theorem braid3ToPSL2Z_halfTwist3 : braid3ToPSL2Z halfTwist3 = (ModularGroup.S : PSL(2, ℤ)) := by
  have hs0 : braid3ToPSL2Z (sigma 0) = ModularGroup.rademacherL := by simp [braid3ToPSL2Z]
  have hs1 : braid3ToPSL2Z (sigma 1) = ModularGroup.rademacherR⁻¹ := by simp [braid3ToPSL2Z]
  rw [halfTwist3_def, map_mul, map_mul, hs0, hs1]; exact rademacherL_rademacherR_inv_braid.1

/-- `fullTwist3` lies in the kernel of `braid3ToPSL2Z`. -/
@[simp]
theorem braid3ToPSL2Z_fullTwist3 : braid3ToPSL2Z fullTwist3 = 1 := by
  rw [fullTwist3_def, map_pow, braid3ToPSL2Z_halfTwist3, TauCeti.ModularGroup.coe_S_sq]

private noncomputable def psl2zToQuotientFullTwist3 :
    PSL(2, ℤ) →* TauCeti.BraidGroup 3 ⧸ Subgroup.zpowers fullTwist3 :=
  let q := QuotientGroup.mk' (Subgroup.zpowers fullTwist3)
  have hsBar : q halfTwist3 ^ 2 = 1 := by
    rw [← map_pow, ← fullTwist3_def]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers fullTwist3)
  have hvBar : q (sigma 0 * halfTwist3⁻¹) ^ 3 = 1 := by
    have hcube : (sigma 0 * sigma 1) ^ 3 = fullTwist3 := by
      calc (sigma 0 * sigma 1) ^ 3
          = (sigma 0 * sigma 1 * sigma 0) * (sigma 1 * sigma 0 * sigma 1) := by
            rw [pow_three]; group
        _ = halfTwist3 * halfTwist3 := by rw [← halfTwist3_def, ← halfTwist3_braid]
        _ = fullTwist3 := by rw [← sq, ← fullTwist3_def]
    have hv1 : q (sigma 0 * halfTwist3⁻¹) = (q (sigma 0 * sigma 1))⁻¹ := by
      rw [← map_inv]; congr 1; rw [halfTwist3_def]; group
    rw [hv1, inv_pow, ← map_pow, hcube]
    exact inv_eq_one.mpr ((QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers fullTwist3))
  ModularGroup.psl2zLift (q halfTwist3) (q (sigma 0 * halfTwist3⁻¹)) hsBar hvBar

/-- Canonical isomorphism `BraidGroup 3 ⧸ Subgroup.zpowers fullTwist3 ≃* PSL(2, ℤ)`. -/
noncomputable def quotientFullTwist3EquivPSL2Z :
    TauCeti.BraidGroup 3 ⧸ Subgroup.zpowers fullTwist3 ≃* PSL(2, ℤ) :=
  -- Step 1: Descend `braid3ToPSL2Z` to the quotient by `⟨fullTwist3⟩`.
  let fwd : TauCeti.BraidGroup 3 ⧸ Subgroup.zpowers fullTwist3 →* PSL(2, ℤ) :=
    QuotientGroup.lift (Subgroup.zpowers fullTwist3) braid3ToPSL2Z
      (Subgroup.zpowers_le.mpr (MonoidHom.mem_ker.mpr braid3ToPSL2Z_fullTwist3))
  MonoidHom.toMulEquiv fwd psl2zToQuotientFullTwist3
    (by
      -- Step 2: Verify `psl2zToQuotientFullTwist3 ∘ fwd = id` on generators `σ₀, σ₁`.
      apply QuotientGroup.monoidHom_ext; apply TauCeti.BraidGroup.hom_ext; intro i; fin_cases i
      · change psl2zToQuotientFullTwist3 (braid3ToPSL2Z (sigma 0)) =
          QuotientGroup.mk' (Subgroup.zpowers fullTwist3) (sigma 0)
        have hT : (ModularGroup.T : PSL(2, ℤ)) =
            ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) * ModularGroup.S := by
          rw [mul_assoc, ← sq, TauCeti.ModularGroup.coe_S_sq, mul_one]
        rw [braid3ToPSL2Z_sigma_zero, hT, map_mul]
        simp only [psl2zToQuotientFullTwist3, ModularGroup.psl2zLift_coe_T_mul_coe_S,
          ModularGroup.psl2zLift_coe_S, ← map_mul]; congr 1; group
      · change psl2zToQuotientFullTwist3 (braid3ToPSL2Z (sigma 1)) =
          QuotientGroup.mk' (Subgroup.zpowers fullTwist3) (sigma 1)
        rw [braid3ToPSL2Z_sigma_one, mul_assoc (ModularGroup.S : PSL(2, ℤ)), map_mul]
        simp only [psl2zToQuotientFullTwist3, ModularGroup.psl2zLift_coe_S,
          ModularGroup.psl2zLift_coe_T_mul_coe_S, ← map_mul]
        congr 1; rw [← mul_assoc, halfTwist3_mul_sigma_zero]; group)
    (by
      -- Step 3: Verify `fwd ∘ psl2zToQuotientFullTwist3 = id` via the `(S, TS)` presentation.
      refine (ModularGroup.existsUnique_monoidHom_psl2z_of_S_TS
        (ModularGroup.S : PSL(2, ℤ)) ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S)
        TauCeti.ModularGroup.coe_S_sq TauCeti.ModularGroup.coe_T_mul_coe_S_pow_three).unique
        ⟨?_, ?_⟩ ⟨rfl, rfl⟩
      · simp only [MonoidHom.comp_apply, psl2zToQuotientFullTwist3,
          ModularGroup.psl2zLift_coe_S, fwd]; exact braid3ToPSL2Z_halfTwist3
      · simp only [MonoidHom.comp_apply, psl2zToQuotientFullTwist3,
          ModularGroup.psl2zLift_coe_T_mul_coe_S, fwd]
        change braid3ToPSL2Z (sigma 0 * halfTwist3⁻¹) =
          (ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S
        rw [map_mul, map_inv, braid3ToPSL2Z_sigma_zero, braid3ToPSL2Z_halfTwist3,
          TauCeti.ModularGroup.coe_S_inv])

/-- Evaluation of `quotientFullTwist3EquivPSL2Z` on coset representatives. -/
@[simp]
theorem quotientFullTwist3EquivPSL2Z_mk (b : TauCeti.BraidGroup 3) :
    quotientFullTwist3EquivPSL2Z (QuotientGroup.mk b) = braid3ToPSL2Z b := by
  unfold quotientFullTwist3EquivPSL2Z; simp

/-- The kernel of `braid3ToPSL2Z` is precisely `Subgroup.zpowers fullTwist3`. -/
theorem braid3ToPSL2Z_ker : braid3ToPSL2Z.ker = Subgroup.zpowers fullTwist3 := by
  ext b; rw [MonoidHom.mem_ker, ← quotientFullTwist3EquivPSL2Z_mk, MulEquiv.map_eq_one_iff,
    QuotientGroup.eq_one_iff]

private abbrev signDiag : Matrix (Fin 2) (Fin 2) ℤ := !![(1 : ℤ), 0; 0, -1]

private lemma signDiag_mul_self : signDiag * signDiag = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signDiag, Matrix.mul_apply, Fin.sum_univ_two]

/-- Determinant of the conjugated reduced Burau matrix at `t = -1` is `1`. -/
theorem reducedBurauCol_three_neg_one_conj_det (b : TauCeti.BraidGroup 3) :
    (!![(1 : ℤ), 0; 0, -1] *
      (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ) *
      !![(1 : ℤ), 0; 0, -1]).det = 1 := by
  have hdet : (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [← reducedBurauDet_def, reducedBurauDet_eq_neg_pow_exponentSum]; simp
  rw [Matrix.det_mul, Matrix.det_mul, hdet, show signDiag.det = -1 by decide]; norm_num

/-- Conjugated three-strand reduced Burau representation at `t = -1` valued in `SL(2, ℤ)`. -/
def reducedBurauColThreeNegOneToSL2Z : TauCeti.BraidGroup 3 →* SL(2, ℤ) where
  toFun b := ⟨signDiag * (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ) * signDiag,
    reducedBurauCol_three_neg_one_conj_det b⟩
  map_one' := Subtype.ext <| Matrix.ext fun i j ↦ by
    change (signDiag * (reducedBurauCol 3 (-1 : ℤˣ) 1 : Matrix (Fin 2) (Fin 2) ℤ) *
      signDiag) i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
    rw [map_one, Units.val_one, Matrix.mul_one]; exact congrFun (congrFun signDiag_mul_self i) j
  map_mul' a b := Subtype.ext <| by
    change signDiag * (reducedBurauCol 3 (-1 : ℤˣ) (a * b) : Matrix (Fin 2) (Fin 2) ℤ) *
      signDiag = (signDiag * (reducedBurauCol 3 (-1 : ℤˣ) a : Matrix (Fin 2) (Fin 2) ℤ) *
        signDiag) * (signDiag * (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ) *
          signDiag)
    rw [map_mul, Units.val_mul]
    calc _ = signDiag * (reducedBurauCol 3 (-1 : ℤˣ) a : Matrix (Fin 2) (Fin 2) ℤ) *
            (signDiag * signDiag) *
            (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ) * signDiag := by
          rw [signDiag_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]

/-- Underlying matrix formula for `reducedBurauColThreeNegOneToSL2Z`. -/
theorem coe_reducedBurauColThreeNegOneToSL2Z (b : TauCeti.BraidGroup 3) :
    (reducedBurauColThreeNegOneToSL2Z b : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(1 : ℤ), 0; 0, -1] *
        (reducedBurauCol 3 (-1 : ℤˣ) b : Matrix (Fin 2) (Fin 2) ℤ) * !![(1 : ℤ), 0; 0, -1] := (rfl)

/-- On `σ₀`, `reducedBurauColThreeNegOneToSL2Z` evaluates to `ModularGroup.T`. -/
@[simp]
theorem reducedBurauColThreeNegOneToSL2Z_sigma_zero :
    reducedBurauColThreeNegOneToSL2Z (sigma 0) = ModularGroup.T :=
  Subtype.ext <| Matrix.ext fun i j ↦ by
    rw [coe_reducedBurauColThreeNegOneToSL2Z, TauCeti.KnotTheory.coe_reducedBurauCol_sigma,
      TauCeti.KnotTheory.reducedBurauColMatrix_three_zero]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T]

/-- On `σ₁`, `reducedBurauColThreeNegOneToSL2Z` evaluates to `!![1, 0; -1, 1]`. -/
@[simp]
theorem coe_reducedBurauColThreeNegOneToSL2Z_sigma_one :
    (reducedBurauColThreeNegOneToSL2Z (sigma 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; -1, 1] := by
  rw [coe_reducedBurauColThreeNegOneToSL2Z, TauCeti.KnotTheory.coe_reducedBurauCol_sigma,
    TauCeti.KnotTheory.reducedBurauColMatrix_three_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Projecting `reducedBurauColThreeNegOneToSL2Z` to `PSL(2, ℤ)` recovers `braid3ToPSL2Z`. -/
theorem coe_reducedBurauColThreeNegOneToSL2Z_psl (b : TauCeti.BraidGroup 3) :
    (reducedBurauColThreeNegOneToSL2Z b : PSL(2, ℤ)) = braid3ToPSL2Z b := by
  let proj : TauCeti.BraidGroup 3 →* PSL(2, ℤ) :=
    (QuotientGroup.mk' (Subgroup.center SL(2, ℤ))).comp reducedBurauColThreeNegOneToSL2Z
  suffices proj = braid3ToPSL2Z from DFunLike.congr_fun this b
  apply TauCeti.BraidGroup.hom_ext; intro i; fin_cases i
  · change (reducedBurauColThreeNegOneToSL2Z (sigma 0) : PSL(2, ℤ)) = braid3ToPSL2Z (sigma 0)
    rw [reducedBurauColThreeNegOneToSL2Z_sigma_zero, braid3ToPSL2Z_sigma_zero]
  · change (reducedBurauColThreeNegOneToSL2Z (sigma 1) : PSL(2, ℤ)) = braid3ToPSL2Z (sigma 1)
    have hs1_sl : reducedBurauColThreeNegOneToSL2Z (sigma 1) = (TauCeti.ModularGroup.tPrime)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one]; apply Matrix.SpecialLinearGroup.ext; intro r c
      rw [Matrix.SpecialLinearGroup.coe_mul, coe_reducedBurauColThreeNegOneToSL2Z_sigma_one,
        TauCeti.ModularGroup.coe_tPrime]
      fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hs1_psl : braid3ToPSL2Z (sigma 1) = ModularGroup.rademacherR⁻¹ := by simp [braid3ToPSL2Z]
    rw [hs1_sl, hs1_psl, ModularGroup.rademacherR_eq_coe_tPrime]; rfl

/-- Kernel of `reducedBurauCol 3 (-1 : ℤˣ)` equals `Subgroup.zpowers (fullTwist3 ^ 2)`. -/
theorem ker_reducedBurauCol_three_neg_one :
    (reducedBurauCol 3 (-1 : ℤˣ)).ker = Subgroup.zpowers (fullTwist3 ^ 2) := by
  ext b; rw [MonoidHom.mem_ker]; constructor
  · intro hb
    -- Step 1: Project to `PSL(2, ℤ)` so `b ∈ ker braid3ToPSL2Z = ⟨fullTwist3⟩`.
    have hpsl : braid3ToPSL2Z b = 1 := by
      rw [← coe_reducedBurauColThreeNegOneToSL2Z_psl]
      have hsl : reducedBurauColThreeNegOneToSL2Z b = 1 := Subtype.ext <| by
        rw [coe_reducedBurauColThreeNegOneToSL2Z, hb, Units.val_one, Matrix.mul_one]
        exact signDiag_mul_self
      rw [hsl]; rfl
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp
      (braid3ToPSL2Z_ker ▸ MonoidHom.mem_ker.mpr hpsl)
    -- Step 2: Compare the `(0, 0)` entry `(-1)^(3k)` against `1` to force `k` even.
    have h00 : (reducedBurauCol 3 (-1 : ℤˣ) (fullTwist3 ^ k) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
        1 := by rw [hb, Units.val_one]; rfl
    rw [coe_reducedBurauCol_fullTwist3_zpow] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [← two_mul, Subgroup.mem_zpowers_iff]
      exact ⟨m, by rw [← zpow_natCast, ← _root_.zpow_mul, Nat.cast_ofNat]⟩
    · exfalso
      have hodd : ((-1 : ℤˣ) ^ (3 * (2 * m + 1)) : ℤˣ) = -1 := by
        rw [show (3 : ℤ) * (2 * m + 1) = 2 * (3 * m + 1) + 1 by ring,
          _root_.zpow_add, zpow_one, _root_.zpow_mul]; norm_num
      rw [hodd] at h00; norm_num at h00
  · -- Step 3: Conversely, every power `(fullTwist3 ^ 2) ^ m` acts as `(-1)^(6m) • 1 = 1`.
    intro hb; rcases Subgroup.mem_zpowers_iff.mp hb with ⟨m, rfl⟩; apply Units.ext
    rw [show (fullTwist3 ^ 2) ^ m = fullTwist3 ^ (2 * m) by
      rw [← zpow_natCast, ← _root_.zpow_mul, Nat.cast_ofNat], coe_reducedBurauCol_fullTwist3_zpow]
    have hval : ((-1 : ℤˣ) ^ (3 * (2 * m)) : ℤˣ) = 1 := by
      rw [show (3 : ℤ) * (2 * m) = 2 * (3 * m) by ring, _root_.zpow_mul]; norm_num
    rw [hval, Units.val_one, one_smul, Units.val_one]

/-- **Faithfulness of three-strand reduced Burau over `ℤ[T;T⁻¹]`**:
`reducedBurauCol 3 (LaurentPolynomial.genericUnit ℤ)` is injective. -/
theorem reducedBurauCol_three_genericUnit_injective :
    Function.Injective (reducedBurauCol 3 (LaurentPolynomial.genericUnit ℤ)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro b hb
  rw [MonoidHom.mem_ker] at hb
  -- Step 1: Specialize `T ↦ -1` to land `b` in `ker (reducedBurauCol 3 (-1)) = ⟨fullTwist3 ^ 2⟩`.
  let ev : ℤ[T;T⁻¹] →+* ℤ := (TauCeti.laurentEval (R := ℤ) (-1 : ℤˣ)).toRingHom
  have hev : ev (LaurentPolynomial.genericUnit ℤ : ℤ[T;T⁻¹]) = ((-1 : ℤˣ) : ℤ) := by
    rw [LaurentPolynomial.genericUnit_val]; exact TauCeti.laurentEval_T_one (-1 : ℤˣ)
  have hneg : reducedBurauCol 3 (-1 : ℤˣ) b = 1 := Units.ext <| by
    have hmap := TauCeti.KnotTheory.map_coe_reducedBurauCol_of_eq ev 3 hev b
    rw [hb, Units.val_one, Matrix.map_one ev (map_zero ev) (map_one ev)] at hmap; exact hmap.symm
  obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp
    (ker_reducedBurauCol_three_neg_one ▸ MonoidHom.mem_ker.mpr hneg)
  -- Step 2: Compare the `(0, 0)` Laurent entry `T^(6m)` against `T^0 = 1` to force `m = 0`.
  have h00 : (reducedBurauCol 3 (LaurentPolynomial.genericUnit ℤ)
      ((fullTwist3 ^ 2) ^ m) : Matrix (Fin 2) (Fin 2) ℤ[T;T⁻¹]) 0 0 = 1 := by
    rw [hb, Units.val_one]; rfl
  rw [show (fullTwist3 ^ 2) ^ m = fullTwist3 ^ (2 * m) by
      rw [← zpow_natCast, ← _root_.zpow_mul, Nat.cast_ofNat],
    coe_reducedBurauCol_fullTwist3_zpow] at h00
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hT : (LaurentPolynomial.T (3 * (2 * m)) : ℤ[T;T⁻¹]) = LaurentPolynomial.T 0 := by
    simpa [LaurentPolynomial.genericUnit_zpow_val] using h00
  have hm0 : 3 * (2 * m) = 0 := by
    by_contra hne; exact LaurentPolynomial.T_sub_T_ne_zero (R := ℤ) hne (sub_eq_zero.mpr hT)
  simp [show m = 0 by omega]

/-- Bridge between `det_reducedBurauCol_sub_one` (`TauCeti.KnotTheory.Burau.Reduced.Alexander`) and
`normalizedBurauAlexander` (`TauCeti.KnotTheory.Burau.Normalization`) at `t = s²`. -/
theorem det_reducedBurauCol_sub_one_eq_normalizedBurauAlexander
    {R : Type*} [CommRing R] {n : ℕ} (b : TauCeti.BraidGroup (n + 1)) (s : Rˣ) :
    (dsimp% only [Nat.add_one_sub_one]
      ((reducedBurauCol (n + 1) (s ^ 2) b :
          Matrix (Fin (n + 1 - 1)) (Fin (n + 1 - 1)) R) - 1).det) =
      (-1 : R) ^ n * (∑ i : Fin (n + 1), (s : R) ^ (2 * (i : ℕ))) *
        ((s ^ (Multiplicative.toAdd
          (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A n) b) - (n : ℤ)) : Rˣ) : R) *
        TauCeti.MarkovBraid.normalizedBurauAlexander ⟨n, b⟩ s := by
  have hdet := TauCeti.KnotTheory.det_reducedBurauCol_sub_one b (s ^ 2)
  have hnorm := TauCeti.MarkovBraid.normalizedBurauAlexander_def (R := R) ⟨n, b⟩ s
  dsimp only at hnorm
  -- Step 1: Cancel `(-1)^n` and reconcile powers of `s` with `(s²)^(-n)`.
  have hsign : (-1 : R) ^ n * (-1 : R) ^ n = 1 := by rw [← mul_pow]; simp
  have hexp_s :
      ((s ^ (Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A n) b) -
          (n : ℤ)) : Rˣ) : R) *
        ((s ^ (-(Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A n) b) +
          (n : ℤ))) : Rˣ) : R) =
      (((s ^ 2 : Rˣ)⁻¹ : Rˣ) : R) ^ n := by
    rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]; congr 1
    rw [← _root_.zpow_add, ← zpow_natCast, _root_.inv_zpow, ← _root_.zpow_neg,
      ← zpow_natCast s 2, ← _root_.zpow_mul]; congr 1; ring
  have hsum_eq :
      (∑ i : Fin (n + 1), ((s ^ 2 : Rˣ) : R) ^ (i : ℕ)) =
        ∑ i : Fin (n + 1), (s : R) ^ (2 * (i : ℕ)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Units.val_pow_eq_pow_val, ← pow_mul, mul_comm]
  -- Step 2: Assemble the determinant product and match the normalized Alexander invariant.
  rw [hdet, hnorm]
  calc (∑ i : Fin (n + 1), ((s ^ 2 : Rˣ) : R) ^ (i : ℕ)) *
        (((s ^ 2 : Rˣ)⁻¹ : Rˣ) : R) ^ n * TauCeti.MarkovBraid.burauAlexander ⟨n, b⟩ (s ^ 2)
      = (∑ i : Fin (n + 1), (s : R) ^ (2 * (i : ℕ))) * ((-1 : R) ^ n * (-1 : R) ^ n) *
          (((s ^ (Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A n) b) -
              (n : ℤ)) : Rˣ) : R) *
            ((s ^ (-(Multiplicative.toAdd (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A n) b) +
              (n : ℤ))) : Rˣ) : R)) *
          TauCeti.MarkovBraid.burauAlexander ⟨n, b⟩ (s ^ 2) := by
        rw [hsum_eq, hsign, mul_one, hexp_s]
    _ = _ := by dsimp only [Nat.add_one_sub_one]; ring

/-- **Three-Strand Reduced Burau Faithfulness and Alexander Determinant Theorem**:
combines injectivity of `reducedBurauCol 3 (genericUnit ℤ)`, exact kernel identification at
`t = -1` (`Subgroup.zpowers (fullTwist3 ^ 2)`), the exponent-sum determinant formula for
`reducedBurauDet 3`, and the Alexander closure determinant bridge to `normalizedBurauAlexander`. -/
theorem reducedBurau_threeStrand_faithful_det
    {R : Type*} [CommRing R] (s : Rˣ) (b : TauCeti.BraidGroup 3) :
    Function.Injective (reducedBurauCol 3 (LaurentPolynomial.genericUnit ℤ)) ∧
      (reducedBurauCol 3 (-1 : ℤˣ)).ker = Subgroup.zpowers (fullTwist3 ^ 2) ∧
      reducedBurauDet 3 (s ^ 2) b =
        (((-(s ^ 2) : Rˣ) ^ Multiplicative.toAdd
          (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) b) : Rˣ) : R) ∧
      ((reducedBurauCol 3 (s ^ 2) b : Matrix (Fin 2) (Fin 2) R) - 1).det =
        (1 + (s : R) ^ 2 + (s : R) ^ 4) *
          ((s ^ (Multiplicative.toAdd
            (TauCeti.ArtinGroup.exponentSum (CoxeterMatrix.A 2) b) - 2) : Rˣ) : R) *
          TauCeti.MarkovBraid.normalizedBurauAlexander ⟨2, b⟩ s := by
  refine ⟨reducedBurauCol_three_genericUnit_injective, ker_reducedBurauCol_three_neg_one,
    reducedBurauDet_eq_neg_pow_exponentSum 3 (s ^ 2) b, ?_⟩
  have hbr := det_reducedBurauCol_sub_one_eq_normalizedBurauAlexander b s
  have hsum : (∑ i : Fin 3, (s : R) ^ (2 * (i : ℕ))) = 1 + (s : R) ^ 2 + (s : R) ^ 4 := by
    simp [Fin.sum_univ_three]
  simpa [hsum] using hbr

end ThreeStrandFaithfulnessAndAlexander

end PaperLib.KnotTheory.Braid.ReducedBurau
