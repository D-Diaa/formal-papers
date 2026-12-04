/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Module.FittingDecomposition
public import TauCeti.Algebra.Ring.IsFormallyReal

import Mathlib.RingTheory.Artinian.Module

/-!
# Normal Matrices over Formally Real Rings: Ascent One and Fitting Splitting

This module proves that every normal matrix (`Commute Aᵀ A`) — and in particular every symmetric
matrix (`Aᵀ = A`) — over a formally real commutative ring induces an ascent-one (square-anisotropic)
operator `Matrix.mulVecLin A`, admits no nonzero nilpotent normal matrices, and splits at stage `1`
into `ker A ⊕ im A` over any formally real field.

## Main results

- `PaperLib.LinearAlgebra.Matrix.normal_matrix_mulVecLin_hasAscentAt_one`: every normal matrix over
  a formally real commutative ring has ascent at `1`.
- `PaperLib.LinearAlgebra.Matrix.symmetric_matrix_mulVecLin_hasAscentAt_one`: every symmetric
  matrix over a formally real commutative ring has ascent at `1`.
- `PaperLib.LinearAlgebra.Matrix.normal_matrix_noNilpotent`: every nilpotent normal matrix over a
  formally real commutative ring vanishes identically.
- `PaperLib.LinearAlgebra.Matrix.normal_matrix_fitting_split_of_field`: over a formally real field,
  every normal matrix has ascent `≤ 1`, descent `≤ 1`, and a complementary kernel-range splitting.

## References

- R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2012,
  Chapter 2.
- T. Y. Lam, *An introduction to real algebra*, Rocky Mountain Journal of Mathematics 14 (1984),
  767–814.

## Tags

normal matrix, symmetric matrix, formally real ring, ascent, Fitting decomposition
-/

public section

open scoped Matrix

namespace PaperLib.LinearAlgebra.Matrix

open PaperLib.Algebra.Module

private lemma eq_zero_of_dotProduct_self_eq_zero {ι R : Type*} [Fintype ι] [CommRing R]
    [IsFormallyReal R] {v : ι → R} (hv : v ⬝ᵥ v = 0) : v = 0 := by
  classical
  ext i
  have hsplit : v i * v i + ∑ j ∈ (Finset.univ : Finset ι).erase i, v j * v j = 0 :=
    (Finset.add_sum_erase Finset.univ (fun j ↦ v j * v j) (Finset.mem_univ i)).trans hv
  exact IsFormallyReal.eq_zero_of_mul_self_eq_zero
    (IsFormallyReal.eq_zero_of_add_right (.mul_self _) (IsSumSq.sum_mul_self _ _) hsplit)

/-- Over any formally real commutative ring `R`, every normal matrix $A$ ($A^{\mathsf{T}} A =
A A^{\mathsf{T}}$) induces an ascent-one (square-anisotropic) endomorphism `Matrix.mulVecLin A`. -/
theorem normal_matrix_mulVecLin_hasAscentAt_one {ι R : Type*} [Fintype ι] [CommRing R]
    [IsFormallyReal R] {A : Matrix ι ι R} (hA : Commute Aᵀ A) :
    Module.End.HasAscentAt (Matrix.mulVecLin A) 1 := by
  rw [hasAscentAt_one_iff_ker_sq_eq_ker]
  intro x hx
  have hx' : A *ᵥ (A *ᵥ x) = 0 := by simpa only [Matrix.mulVecLin_apply] using hx
  let y : ι → R := Aᵀ *ᵥ (A *ᵥ x)
  have hy_dot : y ⬝ᵥ y = 0 := by
    calc
      y ⬝ᵥ y = (Aᵀ *ᵥ (A *ᵥ x)) ⬝ᵥ y := rfl
      _ = ((A *ᵥ x) ᵥ* A) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
      _ = (A *ᵥ x) ⬝ᵥ (A *ᵥ y) := by rw [← Matrix.dotProduct_mulVec]
      _ = (A *ᵥ x) ⬝ᵥ ((A * Aᵀ) *ᵥ (A *ᵥ x)) := by
        dsimp only [y]
        rw [Matrix.mulVec_mulVec]
      _ = (A *ᵥ x) ⬝ᵥ ((Aᵀ * A) *ᵥ (A *ᵥ x)) := by rw [hA.symm.eq]
      _ = (A *ᵥ x) ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ (A *ᵥ x))) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hx', Matrix.mulVec_zero, dotProduct_zero]
  have hy_zero : y = 0 := eq_zero_of_dotProduct_self_eq_zero hy_dot
  have hax_dot : (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = 0 := by
    calc
      (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = ((A *ᵥ x) ᵥ* A) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec]
      _ = (Aᵀ *ᵥ (A *ᵥ x)) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = y ⬝ᵥ x := rfl
      _ = 0 := by rw [hy_zero, zero_dotProduct]
  rw [Matrix.mulVecLin_apply]
  exact eq_zero_of_dotProduct_self_eq_zero hax_dot

/-- Over any formally real commutative ring `R`, every symmetric matrix $A^{\mathsf{T}} = A$
induces an ascent-one endomorphism `Matrix.mulVecLin A`. -/
theorem symmetric_matrix_mulVecLin_hasAscentAt_one {ι R : Type*} [Fintype ι] [CommRing R]
    [IsFormallyReal R] {A : Matrix ι ι R} (hA : Aᵀ = A) :
    Module.End.HasAscentAt (Matrix.mulVecLin A) 1 :=
  normal_matrix_mulVecLin_hasAscentAt_one (by rw [hA])

/-- Over any formally real commutative ring `R`, every nilpotent normal matrix $A$ vanishes. -/
theorem normal_matrix_noNilpotent {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [IsFormallyReal R] {A : Matrix ι ι R} (hA : Commute Aᵀ A) (hnil : IsNilpotent A) : A = 0 := by
  obtain ⟨k, hk⟩ := hnil
  have hnil_end : IsNilpotent (Matrix.mulVecLin A) :=
    ⟨k, by rw [← Matrix.toLin'_apply', ← Matrix.toLin'_pow, hk, map_zero]⟩
  have h0 : Matrix.mulVecLin A = 0 :=
    eq_zero_of_hasAscentAt_one_of_isNilpotent (normal_matrix_mulVecLin_hasAscentAt_one hA) hnil_end
  ext i j
  have hv := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, mul_one] using hv

/-- Over a formally real field `K`, every normal matrix $A \in M_\iota(K)$ has ascent at $1$,
descent at $1$, and a stage-$1$ Fitting direct-sum splitting $\ker(A) \oplus \mathrm{im}(A)$. -/
theorem normal_matrix_fitting_split_of_field {ι K : Type*} [Fintype ι] [Field K]
    [IsFormallyReal K] {A : Matrix ι ι K} (hA : Commute Aᵀ A) :
    Module.End.HasAscentAt (Matrix.mulVecLin A) 1 ∧
      Module.End.HasDescentAt (Matrix.mulVecLin A) 1 ∧
      IsCompl (LinearMap.ker (Matrix.mulVecLin A)) (LinearMap.range (Matrix.mulVecLin A)) := by
  have ha1 := normal_matrix_mulVecLin_hasAscentAt_one hA
  have hfa : Module.End.HasFiniteAscent (Matrix.mulVecLin A) := ⟨1, ha1⟩
  have hfd : Module.End.HasFiniteDescent (Matrix.mulVecLin A) :=
    Module.End.hasFiniteDescent_of_isArtinian (Matrix.mulVecLin A)
  have hd1 : Module.End.HasDescentAt (Matrix.mulVecLin A) 1 :=
    (hasAscentAt_iff_hasDescentAt_of_finite hfa hfd 1).mp ha1
  exact ⟨ha1, hd1, (hasAscentAt_one_hasDescentAt_one_fitting_split ha1 hd1).1⟩

end PaperLib.LinearAlgebra.Matrix

end
