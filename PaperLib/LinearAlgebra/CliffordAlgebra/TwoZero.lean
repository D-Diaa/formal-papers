module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Conjugation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import TauCeti.LinearAlgebra.CliffordAlgebra.Bivector.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
public import TauCeti.LinearAlgebra.CliffordAlgebra.Reversal.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Dimensional Positive-Definite Real Clifford Algebra

This module develops the canonical explicit identifications for the Clifford algebra of the
two-dimensional sum-of-squares form:
1. Over any commutative ring `R` in which `2` is invertible, the Clifford algebra
   `CliffordAlgebra (QuadraticMap.weightedSumSquares R ![(1 : R), 1])` is isomorphic as an
   `R`-algebra to `Matrix (Fin 2) (Fin 2) R`, sending `e₀` to `diag(1, -1)` and `e₁` to the swap
   matrix `[[0, 1], [1, 0]]` and identifying Clifford reversal with matrix transpose. Over `ℝ`,
   this specializes to `TauCeti.realCliffordForm 2 0`.
2. Over `ℝ`, the even subalgebra `CliffordAlgebra.even (TauCeti.realCliffordForm 2 0)` is
   isomorphic as an `ℝ`-algebra to `ℂ`, sending the unit bivector `e₀ e₁` to `Complex.I`,
   identifying even Clifford reversal with complex conjugation, and expressing planar vectors
   `ι v` in `Cl(2, 0)` in complex even-subalgebra form `e₀ * z = star z * e₀`.

## Main declarations

* `CliffordAlgebra.weightedSumSquaresTwoEquivMatrix`: explicit `R`-algebra isomorphism from
  `CliffordAlgebra (QuadraticMap.weightedSumSquares R ![1, 1])` to `Matrix (Fin 2) (Fin 2) R`.
* `CliffordAlgebra.realCliffordTwoZeroEquivMatrix`: specialization to
  `TauCeti.realCliffordForm 2 0`.
* `CliffordAlgebra.realCliffordTwoZeroBivectorUnit`: the unit bivector `e₀ e₁` in `Cl⁺(2, 0)`.
* `CliffordAlgebra.realCliffordTwoZeroEvenEquivComplex`: explicit `ℝ`-algebra isomorphism
  `CliffordAlgebra.even (TauCeti.realCliffordForm 2 0) ≃ₐ[ℝ] ℂ`.
* Vector-even product, dot/bivector decomposition, vector inverse, and Euler-rotation identities.
-/

public section

namespace CliffordAlgebra

open QuadraticMap

/-! ### 1. Matrix isomorphism for `Cl(R², x₀² + x₁²)` -/

section MatrixIso

variable (R : Type*) [CommRing R]

private def vecToMatTwo (v : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of ![![v 0, v 1], ![v 1, -v 0]]

private def vecToMatTwoLM : (Fin 2 → R) →ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toFun := vecToMatTwo R
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecToMatTwo]
    ring
  map_smul' c v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecToMatTwo]

private lemma vecToMatTwoLM_sq (v : Fin 2 → R) :
    vecToMatTwoLM R v * vecToMatTwoLM R v =
      algebraMap R (Matrix (Fin 2) (Fin 2) R)
        (weightedSumSquares R ![(1 : R), 1] v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vecToMatTwoLM, vecToMatTwo, Matrix.mul_apply, Fin.sum_univ_two,
      weightedSumSquares_apply, Algebra.algebraMap_eq_smul_one] <;> ring

private noncomputable def weightedSumSquaresTwoToMatrix :
    CliffordAlgebra (weightedSumSquares R ![(1 : R), 1]) →ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  lift _ ⟨vecToMatTwoLM R, vecToMatTwoLM_sq R⟩

private lemma weightedSumSquaresTwoToMatrix_ι (v : Fin 2 → R) :
    weightedSumSquaresTwoToMatrix R (ι _ v) = Matrix.of ![![v 0, v 1], ![v 1, -v 0]] := by
  simp [weightedSumSquaresTwoToMatrix, vecToMatTwoLM, vecToMatTwo]

private noncomputable def twoBasisCombo (a b c d : R) :
    CliffordAlgebra (weightedSumSquares R ![(1 : R), 1]) :=
  algebraMap R _ a + b • ι _ ![1, 0] + c • ι _ ![0, 1] +
    d • (ι _ ![1, 0] * ι _ ![0, 1])

private lemma twoBasisCombo_add (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    twoBasisCombo R a₁ b₁ c₁ d₁ + twoBasisCombo R a₂ b₂ c₂ d₂ =
      twoBasisCombo R (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  simp only [twoBasisCombo, map_add, add_smul]
  abel

private lemma twoBasisCombo_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    twoBasisCombo R a₁ b₁ c₁ d₁ * twoBasisCombo R a₂ b₂ c₂ d₂ =
      twoBasisCombo R (a₁ * a₂ + b₁ * b₂ + c₁ * c₂ - d₁ * d₂)
        (a₁ * b₂ + b₁ * a₂ - c₁ * d₂ + d₁ * c₂)
        (a₁ * c₂ + c₁ * a₂ + b₁ * d₂ - d₁ * b₂)
        (a₁ * d₂ + d₁ * a₂ + b₁ * c₂ - c₁ * b₂) := by
  have he0sq :
      ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] = 1 := by
    rw [ι_sq_scalar,
      show weightedSumSquares R ![(1 : R), 1] ![1, 0] = 1 by
        simp [weightedSumSquares_apply, Fin.sum_univ_two], map_one]
  have he1sq :
      ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] = 1 := by
    rw [ι_sq_scalar,
      show weightedSumSquares R ![(1 : R), 1] ![0, 1] = 1 by
        simp [weightedSumSquares_apply, Fin.sum_univ_two], map_one]
  have hortho : (weightedSumSquares R ![(1 : R), 1]).IsOrtho ![1, 0] ![0, 1] := by
    rw [isOrtho_def]
    simp [weightedSumSquares_apply, Fin.sum_univ_two]
  have he10 :
      ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] =
      -(ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) :=
    ι_mul_ι_comm_of_isOrtho hortho.symm
  have he0_01 :
      ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
          ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) =
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] := by
    rw [← mul_assoc, he0sq, one_mul]
  have he1_01 :
      ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] *
        (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
          ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) =
        -(ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0]) := by
    calc ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] *
          (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
            ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1])
        = (ι _ ![0, 1] * ι _ ![1, 0]) * ι _ ![0, 1] := (mul_assoc _ _ _).symm
      _ = -(ι _ ![1, 0] * ι _ ![0, 1]) * ι _ ![0, 1] := by rw [he10]
      _ = -(ι _ ![1, 0] * (ι _ ![0, 1] * ι _ ![0, 1])) := by rw [neg_mul, mul_assoc]
      _ = -(ι _ ![1, 0]) := by rw [he1sq, mul_one]
  have he01_0 :
      (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) *
        ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] =
        -(ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) := by
    rw [mul_assoc, he10, mul_neg, ← mul_assoc, he0sq, one_mul]
  have he01_1 :
      (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1] =
        ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] := by
    rw [mul_assoc, he1sq, mul_one]
  have he01_01 :
      (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
        ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) *
        (ι (weightedSumSquares R ![(1 : R), 1]) ![1, 0] *
          ι (weightedSumSquares R ![(1 : R), 1]) ![0, 1]) = -1 := by
    rw [mul_assoc, he1_01, mul_neg, he0sq]
  simp only [twoBasisCombo, Algebra.algebraMap_eq_smul_one, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul, mul_one,
    he0sq, he1sq, he10, he0_01, he1_01, he01_0, he01_1, he01_01,
    smul_neg, add_smul, sub_smul]
  simp only [mul_comm a₂, mul_comm b₂, mul_comm c₂, mul_comm d₂]
  abel

private lemma exists_twoBasisCombo (x : CliffordAlgebra (weightedSumSquares R ![(1 : R), 1])) :
    ∃ a b c d : R, x = twoBasisCombo R a b c d := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨r, 0, 0, 0, ?_⟩
    simp [twoBasisCombo]
  | ι v =>
    refine ⟨0, v 0, v 1, 0, ?_⟩
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [twoBasisCombo]
  | mul x y hx hy =>
    obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hy
    exact ⟨_, _, _, _, twoBasisCombo_mul R a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂⟩
  | add x y hx hy =>
    obtain ⟨a₁, b₁, c₁, d₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, c₂, d₂, rfl⟩ := hy
    exact ⟨_, _, _, _, twoBasisCombo_add R a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂⟩

variable [Invertible (2 : R)]

private noncomputable def matrixToWeightedSumSquaresTwo :
    Matrix (Fin 2) (Fin 2) R →ₗ[R]
      CliffordAlgebra (weightedSumSquares R ![(1 : R), 1]) where
  toFun A :=
    algebraMap R _ (⅟(2 : R) * (A 0 0 + A 1 1)) +
      (⅟(2 : R) * (A 0 0 - A 1 1)) • ι _ ![1, 0] +
      (⅟(2 : R) * (A 0 1 + A 1 0)) • ι _ ![0, 1] +
      (⅟(2 : R) * (A 0 1 - A 1 0)) • (ι _ ![1, 0] * ι _ ![0, 1])
  map_add' A B := by
    simp only [Matrix.add_apply, Algebra.algebraMap_eq_smul_one, mul_add, mul_sub, add_smul,
      sub_smul]
    abel
  map_smul' c A := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
      smul_add, smul_smul]
    congr 1
    · congr 1
      · congr 1 <;> congr 1 <;> ring
      · congr 1; ring
    · congr 1; ring

private lemma weightedSumSquaresTwoToMatrix_comp_inv (A : Matrix (Fin 2) (Fin 2) R) :
    weightedSumSquaresTwoToMatrix R (matrixToWeightedSumSquaresTwo R A) = A := by
  have hi0 : weightedSumSquaresTwoToMatrix R (ι _ ![1, 0]) =
      Matrix.of ![![(1 : R), 0], ![0, -1]] := by
    simp [weightedSumSquaresTwoToMatrix_ι]
  have hi1 : weightedSumSquaresTwoToMatrix R (ι _ ![0, 1]) =
      Matrix.of ![![(0 : R), 1], ![1, 0]] := by
    simp [weightedSumSquaresTwoToMatrix_ι]
  have hprod :
      weightedSumSquaresTwoToMatrix R (ι _ ![1, 0] * ι _ ![0, 1]) =
        Matrix.of ![![(0 : R), 1], ![-1, 0]] := by
    rw [map_mul, hi0, hi1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hhalf : ∀ t : R, 2 * (⅟(2 : R) * t) = t := fun t ↦ by
    rw [← mul_assoc, mul_invOf_self, one_mul]
  change weightedSumSquaresTwoToMatrix R
      (algebraMap R _ (⅟(2 : R) * (A 0 0 + A 1 1)) +
        (⅟(2 : R) * (A 0 0 - A 1 1)) • ι _ ![1, 0] +
        (⅟(2 : R) * (A 0 1 + A 1 0)) • ι _ ![0, 1] +
        (⅟(2 : R) * (A 0 1 - A 1 0)) • (ι _ ![1, 0] * ι _ ![0, 1])) = A
  rw [map_add, map_add, map_add, AlgHom.commutes, map_smul, map_smul, map_smul, hi0, hi1, hprod]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Algebra.algebraMap_eq_smul_one,
      show ⅟(2 : R) * (A 0 0 + A 1 1) + ⅟(2 : R) * (A 0 0 - A 1 1) = A 0 0 from by
        rw [show ⅟(2 : R) * (A 0 0 + A 1 1) + ⅟(2 : R) * (A 0 0 - A 1 1) =
          2 * (⅟(2 : R) * A 0 0) by ring, hhalf]]
  · simp [Algebra.algebraMap_eq_smul_one,
      show ⅟(2 : R) * (A 0 1 + A 1 0) + ⅟(2 : R) * (A 0 1 - A 1 0) = A 0 1 from by
        rw [show ⅟(2 : R) * (A 0 1 + A 1 0) + ⅟(2 : R) * (A 0 1 - A 1 0) =
          2 * (⅟(2 : R) * A 0 1) by ring, hhalf]]
  · simp [Algebra.algebraMap_eq_smul_one,
      show ⅟(2 : R) * (A 0 1 + A 1 0) + -(⅟(2 : R) * (A 0 1 - A 1 0)) = A 1 0 from by
        rw [show ⅟(2 : R) * (A 0 1 + A 1 0) + -(⅟(2 : R) * (A 0 1 - A 1 0)) =
          2 * (⅟(2 : R) * A 1 0) by ring, hhalf]]
  · simp [Algebra.algebraMap_eq_smul_one,
      show ⅟(2 : R) * (A 0 0 + A 1 1) + -(⅟(2 : R) * (A 0 0 - A 1 1)) = A 1 1 from by
        rw [show ⅟(2 : R) * (A 0 0 + A 1 1) + -(⅟(2 : R) * (A 0 0 - A 1 1)) =
          2 * (⅟(2 : R) * A 1 1) by ring, hhalf]]

private lemma matrixToWeightedSumSquaresTwo_comp (x) :
    matrixToWeightedSumSquaresTwo R (weightedSumSquaresTwoToMatrix R x) = x := by
  obtain ⟨a, b, c, d, rfl⟩ := exists_twoBasisCombo R x
  have hi0 : weightedSumSquaresTwoToMatrix R (ι _ ![1, 0]) =
      Matrix.of ![![(1 : R), 0], ![0, -1]] := by
    simp [weightedSumSquaresTwoToMatrix_ι]
  have hi1 : weightedSumSquaresTwoToMatrix R (ι _ ![0, 1]) =
      Matrix.of ![![(0 : R), 1], ![1, 0]] := by
    simp [weightedSumSquaresTwoToMatrix_ι]
  have hhalf : ∀ t : R, ⅟(2 : R) * (2 * t) = t := fun t ↦ by
    rw [← mul_assoc, invOf_mul_self, one_mul]
  have h00 : weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 0 = a + b := by
    simp [twoBasisCombo, hi0, hi1, Algebra.algebraMap_eq_smul_one]
  have h01 : weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 1 = c + d := by
    simp [twoBasisCombo, hi0, hi1, Algebra.algebraMap_eq_smul_one]
  have h10 : weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 0 = c - d := by
    simp [twoBasisCombo, hi0, hi1, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  have h11 : weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 1 = a - b := by
    simp [twoBasisCombo, hi0, hi1, Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]
  change algebraMap R _ (⅟(2 : R) * (weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 0 +
      weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 1)) +
    (⅟(2 : R) * (weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 0 -
      weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 1)) • ι _ ![1, 0] +
    (⅟(2 : R) * (weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 1 +
      weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 0)) • ι _ ![0, 1] +
    (⅟(2 : R) * (weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 0 1 -
      weightedSumSquaresTwoToMatrix R (twoBasisCombo R a b c d) 1 0)) •
      (ι _ ![1, 0] * ι _ ![0, 1]) = twoBasisCombo R a b c d
  rw [h00, h01, h10, h11, twoBasisCombo]
  rw [show a + b + (a - b) = 2 * a by ring, show a + b - (a - b) = 2 * b by ring,
    show c + d + (c - d) = 2 * c by ring, show c + d - (c - d) = 2 * d by ring,
    hhalf a, hhalf b, hhalf c, hhalf d]

/-- Explicit `R`-algebra isomorphism `Cl(R², x₀² + x₁²) ≃ₐ[R] M₂(R)` when `2` is invertible in `R`,
sending `ι ![1, 0]` to `diag(1, -1)` and `ι ![0, 1]` to `[[0, 1], [1, 0]]`. -/
noncomputable def weightedSumSquaresTwoEquivMatrix :
    CliffordAlgebra (weightedSumSquares R ![(1 : R), 1]) ≃ₐ[R] Matrix (Fin 2) (Fin 2) R :=
  AlgEquiv.ofLinearEquiv
    { toLinearMap := (weightedSumSquaresTwoToMatrix R).toLinearMap
      invFun := matrixToWeightedSumSquaresTwo R
      left_inv := matrixToWeightedSumSquaresTwo_comp R
      right_inv := weightedSumSquaresTwoToMatrix_comp_inv R }
    ((weightedSumSquaresTwoToMatrix R).map_one)
    (fun x y ↦ map_mul (weightedSumSquaresTwoToMatrix R) x y)

/-- Image of a Clifford vector generator under `weightedSumSquaresTwoEquivMatrix`. -/
@[simp]
theorem weightedSumSquaresTwoEquivMatrix_ι (v : Fin 2 → R) :
    weightedSumSquaresTwoEquivMatrix R (ι _ v) = Matrix.of ![![v 0, v 1], ![v 1, -v 0]] := by
  unfold weightedSumSquaresTwoEquivMatrix
  exact weightedSumSquaresTwoToMatrix_ι R v

/-- Inverse image of a `2 × 2` matrix under `weightedSumSquaresTwoEquivMatrix`. -/
@[simp]
theorem weightedSumSquaresTwoEquivMatrix_symm_apply (A : Matrix (Fin 2) (Fin 2) R) :
    (weightedSumSquaresTwoEquivMatrix R).symm A =
      algebraMap R _ (⅟(2 : R) * (A 0 0 + A 1 1)) +
        (⅟(2 : R) * (A 0 0 - A 1 1)) • ι _ ![1, 0] +
        (⅟(2 : R) * (A 0 1 + A 1 0)) • ι _ ![0, 1] +
        (⅟(2 : R) * (A 0 1 - A 1 0)) • (ι _ ![1, 0] * ι _ ![0, 1]) := by
  unfold weightedSumSquaresTwoEquivMatrix matrixToWeightedSumSquaresTwo
  rfl

/-- Determinant of a generator matrix in `weightedSumSquaresTwoEquivMatrix` is `-(v₀² + v₁²)`. -/
theorem weightedSumSquaresTwoEquivMatrix_det_ι (v : Fin 2 → R) :
    (weightedSumSquaresTwoEquivMatrix R (ι _ v)).det = -(v 0 ^ 2 + v 1 ^ 2) := by
  rw [weightedSumSquaresTwoEquivMatrix_ι, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `weightedSumSquaresTwoEquivMatrix` identifies Clifford reversal with matrix transpose. -/
@[simp]
theorem weightedSumSquaresTwoEquivMatrix_reverse
    (x : CliffordAlgebra (weightedSumSquares R ![(1 : R), 1])) :
    weightedSumSquaresTwoEquivMatrix R (reverse x) =
      (weightedSumSquaresTwoEquivMatrix R x).transpose := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reverse_ι]
  | mul a b ha hb =>
    simp [reverse.map_mul, ha, hb, Matrix.transpose_mul]
  | add a b ha hb =>
    simp [map_add, ha, hb, Matrix.transpose_add]

end MatrixIso

/-! ### 2. Real specialization `Cl(2, 0) ≃ₐ[ℝ] M₂(ℝ)` and `Cl⁺(2, 0) ≃ₐ[ℝ] ℂ` -/

private lemma pi_single_zero_eq : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) = ![1, 0] := by
  ext i; fin_cases i <;> simp

private lemma pi_single_one_eq : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) = ![0, 1] := by
  ext i; fin_cases i <;> simp

private lemma realCliffordForm_two_zero_e0 :
    TauCeti.realCliffordForm 2 0 ![1, 0] = 1 := by
  rw [← pi_single_zero_eq]
  simp

private lemma realCliffordForm_two_zero_e1 :
    TauCeti.realCliffordForm 2 0 ![0, 1] = 1 := by
  rw [← pi_single_one_eq]
  simp

private lemma realCliffordForm_two_zero_isOrtho :
    (TauCeti.realCliffordForm 2 0).IsOrtho ![1, 0] ![0, 1] := by
  rw [← pi_single_zero_eq, ← pi_single_one_eq]
  simpa using TauCeti.isOrtho_realCliffordForm_single (p := 2) (q := 0)
    (by decide : (0 : Fin 2) ≠ 1) 1 1

private noncomputable def realCliffordTwoZeroIsometry :
    (TauCeti.realCliffordForm 2 0).IsometryEquiv (weightedSumSquares ℝ ![(1 : ℝ), 1]) where
  toLinearEquiv := LinearEquiv.refl ℝ (Fin 2 → ℝ)
  map_app' v := by
    rw [TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one]
    simp [weightedSumSquares_apply, Fin.sum_univ_two]

private lemma realCliffordTwoZeroIsometry_apply (v : Fin 2 → ℝ) :
    realCliffordTwoZeroIsometry v = v :=
  rfl

/-- Explicit `ℝ`-algebra isomorphism `Cl(2, 0) ≃ₐ[ℝ] M₂(ℝ)` on `TauCeti.realCliffordForm 2 0`. -/
noncomputable def realCliffordTwoZeroEquivMatrix :
    CliffordAlgebra (TauCeti.realCliffordForm 2 0) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  (equivOfIsometry realCliffordTwoZeroIsometry).trans (weightedSumSquaresTwoEquivMatrix ℝ)

/-- Image of a generator under `realCliffordTwoZeroEquivMatrix`. -/
@[simp]
theorem realCliffordTwoZeroEquivMatrix_ι (v : Fin 2 → ℝ) :
    realCliffordTwoZeroEquivMatrix (ι _ v) = Matrix.of ![![v 0, v 1], ![v 1, -v 0]] := by
  rw [realCliffordTwoZeroEquivMatrix, AlgEquiv.trans_apply, equivOfIsometry_apply, map_apply_ι,
    QuadraticMap.IsometryEquiv.toIsometry_apply, realCliffordTwoZeroIsometry_apply,
    weightedSumSquaresTwoEquivMatrix_ι]

/-- Determinant of a generator matrix in `realCliffordTwoZeroEquivMatrix` is `-(v₀² + v₁²)`. -/
theorem realCliffordTwoZeroEquivMatrix_det_ι (v : Fin 2 → ℝ) :
    (realCliffordTwoZeroEquivMatrix (ι _ v)).det = -(v 0 ^ 2 + v 1 ^ 2) := by
  rw [realCliffordTwoZeroEquivMatrix_ι, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `realCliffordTwoZeroEquivMatrix` identifies Clifford reversal with matrix transpose. -/
@[simp]
theorem realCliffordTwoZeroEquivMatrix_reverse
    (x : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) :
    realCliffordTwoZeroEquivMatrix (reverse x) =
      (realCliffordTwoZeroEquivMatrix x).transpose := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | ι v =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reverse_ι]
  | mul a b ha hb =>
    simp [reverse.map_mul, ha, hb, Matrix.transpose_mul]
  | add a b ha hb =>
    simp [map_add, ha, hb, Matrix.transpose_add]

/-- The canonical unit bivector `e₀ e₁` in `Cl⁺(2, 0)`. -/
noncomputable def realCliffordTwoZeroBivectorUnit :
    even (TauCeti.realCliffordForm 2 0) :=
  (even.ι (TauCeti.realCliffordForm 2 0)).bilin ![1, 0] ![0, 1]

/-- Defining equation for `realCliffordTwoZeroBivectorUnit`. -/
theorem realCliffordTwoZeroBivectorUnit_def :
    realCliffordTwoZeroBivectorUnit =
      (even.ι (TauCeti.realCliffordForm 2 0)).bilin ![1, 0] ![0, 1] := by
  unfold realCliffordTwoZeroBivectorUnit
  rfl

/-- Coercion of `realCliffordTwoZeroBivectorUnit` into `Cl(2, 0)` equals `ι ![1, 0] * ι ![0, 1]`. -/
theorem coe_realCliffordTwoZeroBivectorUnit :
    (realCliffordTwoZeroBivectorUnit : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) =
      ι _ ![1, 0] * ι _ ![0, 1] := by
  unfold realCliffordTwoZeroBivectorUnit
  rfl

/-- The square of `realCliffordTwoZeroBivectorUnit` is `-1`. -/
@[simp]
theorem realCliffordTwoZeroBivectorUnit_sq :
    realCliffordTwoZeroBivectorUnit * realCliffordTwoZeroBivectorUnit = -1 := by
  apply Subtype.ext
  have h10 : ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e0, map_one]
  have h01 : ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
      ι (TauCeti.realCliffordForm 2 0) ![0, 1] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e1, map_one]
  have hanti : ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] =
      -(ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
        ι (TauCeti.realCliffordForm 2 0) ![0, 1]) :=
    ι_mul_ι_comm_of_isOrtho realCliffordForm_two_zero_isOrtho.symm
  have hneg1 : ((-1 : even (TauCeti.realCliffordForm 2 0)) :
      CliffordAlgebra (TauCeti.realCliffordForm 2 0)) = -1 := rfl
  rw [Subalgebra.coe_mul, coe_realCliffordTwoZeroBivectorUnit, hneg1]
  calc (ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
        ι (TauCeti.realCliffordForm 2 0) ![0, 1]) *
        (ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
          ι (TauCeti.realCliffordForm 2 0) ![0, 1])
      = ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
          ((ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
            ι (TauCeti.realCliffordForm 2 0) ![1, 0]) *
            ι (TauCeti.realCliffordForm 2 0) ![0, 1]) := by
        simp only [mul_assoc]
    _ = ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
          (-(ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
            ι (TauCeti.realCliffordForm 2 0) ![0, 1]) *
            ι (TauCeti.realCliffordForm 2 0) ![0, 1]) := by rw [hanti]
    _ = -(ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
          (ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
            (ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
              ι (TauCeti.realCliffordForm 2 0) ![0, 1]))) := by
        simp only [neg_mul, mul_neg, mul_assoc]
    _ = -((ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
          ι (TauCeti.realCliffordForm 2 0) ![1, 0]) * 1) := by rw [h01, ← mul_assoc]
    _ = -1 := by rw [h10, one_mul]

/-- Right-multiplying `e₀` by `realCliffordTwoZeroBivectorUnit` gives `e₁`. -/
@[simp]
theorem ι_zero_mul_bivectorUnit :
    ι (TauCeti.realCliffordForm 2 0) ![1, 0] * (realCliffordTwoZeroBivectorUnit : _) =
      ι (TauCeti.realCliffordForm 2 0) ![0, 1] := by
  have h10 : ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e0, map_one]
  rw [coe_realCliffordTwoZeroBivectorUnit, ← mul_assoc, h10, one_mul]

/-- Left-multiplying `e₀` by `realCliffordTwoZeroBivectorUnit` gives `-e₁`. -/
@[simp]
theorem bivectorUnit_mul_ι_zero :
    (realCliffordTwoZeroBivectorUnit : _) * ι (TauCeti.realCliffordForm 2 0) ![1, 0] =
      -(ι (TauCeti.realCliffordForm 2 0) ![0, 1]) := by
  have hanti := ι_mul_ι_comm_of_isOrtho realCliffordForm_two_zero_isOrtho.symm
  have h10 : ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e0, map_one]
  rw [coe_realCliffordTwoZeroBivectorUnit, mul_assoc, hanti, mul_neg, ← mul_assoc, h10, one_mul]

/-- Right-multiplying `e₁` by `realCliffordTwoZeroBivectorUnit` gives `-e₀`. -/
@[simp]
theorem ι_one_mul_bivectorUnit :
    ι (TauCeti.realCliffordForm 2 0) ![0, 1] * (realCliffordTwoZeroBivectorUnit : _) =
      -(ι (TauCeti.realCliffordForm 2 0) ![1, 0]) := by
  have hanti := ι_mul_ι_comm_of_isOrtho realCliffordForm_two_zero_isOrtho.symm
  have h01 : ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
      ι (TauCeti.realCliffordForm 2 0) ![0, 1] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e1, map_one]
  rw [coe_realCliffordTwoZeroBivectorUnit, ← mul_assoc, hanti, neg_mul, mul_assoc, h01, mul_one]

/-- Left-multiplying `e₁` by `realCliffordTwoZeroBivectorUnit` gives `e₀`. -/
@[simp]
theorem bivectorUnit_mul_ι_one :
    (realCliffordTwoZeroBivectorUnit : _) * ι (TauCeti.realCliffordForm 2 0) ![0, 1] =
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] := by
  have h01 : ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
      ι (TauCeti.realCliffordForm 2 0) ![0, 1] = 1 := by
    rw [ι_sq_scalar, realCliffordForm_two_zero_e1, map_one]
  rw [coe_realCliffordTwoZeroBivectorUnit, mul_assoc, h01, mul_one]

/-- Even reversal negates `realCliffordTwoZeroBivectorUnit`. -/
@[simp]
theorem reverseEven_realCliffordTwoZeroBivectorUnit :
    reverseEven (TauCeti.realCliffordForm 2 0) realCliffordTwoZeroBivectorUnit =
      -realCliffordTwoZeroBivectorUnit := by
  rw [realCliffordTwoZeroBivectorUnit_def]
  exact reverseEven_even_ι_bilin_of_isOrtho realCliffordForm_two_zero_isOrtho

private noncomputable def realCliffordTwoZeroEvenHomComplex :
    EvenHom (TauCeti.realCliffordForm 2 0) ℂ where
  bilin := LinearMap.mk₂ ℝ
    (fun x y ↦ ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) +
      ((x 0 * y 1 - x 1 * y 0 : ℝ) : ℂ) * Complex.I)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; push_cast; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring)
    (fun _ _ _ ↦ by simp only [Pi.add_apply]; push_cast; ring)
    (fun _ _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, Complex.real_smul]; push_cast; ring)
  contract m := by
    rw [TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one, weightedSumSquares_apply,
      Fin.sum_univ_two]
    apply Complex.ext <;> simp [LinearMap.mk₂_apply, Algebra.algebraMap_eq_smul_one]; ring
  contract_mid a b c := by
    rw [TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one, weightedSumSquares_apply,
      Fin.sum_univ_two]
    apply Complex.ext <;> simp [LinearMap.mk₂_apply] <;> ring

private noncomputable def complexToRealCliffordTwoZeroEven :
    ℂ →ₐ[ℝ] even (TauCeti.realCliffordForm 2 0) where
  toFun z := algebraMap ℝ _ z.re + z.im • realCliffordTwoZeroBivectorUnit
  map_one' := by simp
  map_mul' z w := by
    simp only [Complex.mul_re, Complex.mul_im, Algebra.algebraMap_eq_smul_one, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, one_mul, mul_one,
      realCliffordTwoZeroBivectorUnit_sq, smul_neg, add_smul, sub_smul]
    simp only [mul_comm w.re, mul_comm w.im]
    abel
  map_zero' := by simp
  map_add' z w := by
    simp only [Complex.add_re, Complex.add_im, map_add, add_smul]
    abel
  commutes' r := by simp

private lemma complexToRealCliffordTwoZeroEven_comp_evenLift (x) :
    complexToRealCliffordTwoZeroEven
        (even.lift _ realCliffordTwoZeroEvenHomComplex x) = x := by
  let f : even (TauCeti.realCliffordForm 2 0) →ₐ[ℝ] even (TauCeti.realCliffordForm 2 0) :=
    complexToRealCliffordTwoZeroEven.comp (even.lift _ realCliffordTwoZeroEvenHomComplex)
  have hf : f = AlgHom.id ℝ _ := by
    apply even.algHom_ext (Q := TauCeti.realCliffordForm 2 0)
    apply EvenHom.ext
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro v
    change complexToRealCliffordTwoZeroEven
        (even.lift _ realCliffordTwoZeroEvenHomComplex
          ((even.ι (TauCeti.realCliffordForm 2 0)).bilin u v)) =
      (even.ι (TauCeti.realCliffordForm 2 0)).bilin u v
    rw [even.lift_ι]
    simp only [complexToRealCliffordTwoZeroEven, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, AlgHom.coe_mk, realCliffordTwoZeroEvenHomComplex, LinearMap.mk₂_apply]
    have hre : (((u 0 * v 0 + u 1 * v 1 : ℝ) : ℂ) +
        ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) * Complex.I).re =
        u 0 * v 0 + u 1 * v 1 := by simp
    have him : (((u 0 * v 0 + u 1 * v 1 : ℝ) : ℂ) +
        ((u 0 * v 1 - u 1 * v 0 : ℝ) : ℂ) * Complex.I).im =
        u 0 * v 1 - u 1 * v 0 := by simp
    rw [hre, him]
    apply Subtype.ext
    have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    have h10 : ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
        ι (TauCeti.realCliffordForm 2 0) ![1, 0] = 1 := by
      rw [ι_sq_scalar, realCliffordForm_two_zero_e0, map_one]
    have h01 : ι (TauCeti.realCliffordForm 2 0) ![0, 1] *
        ι (TauCeti.realCliffordForm 2 0) ![0, 1] = 1 := by
      rw [ι_sq_scalar, realCliffordForm_two_zero_e1, map_one]
    have hanti := ι_mul_ι_comm_of_isOrtho realCliffordForm_two_zero_isOrtho.symm
    have hsub : ((even.ι (TauCeti.realCliffordForm 2 0)).bilin u v :
        CliffordAlgebra (TauCeti.realCliffordForm 2 0)) = ι _ u * ι _ v := rfl
    rw [hsub]
    conv_rhs => rw [hu, hv, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    simp only [Algebra.algebraMap_eq_smul_one, add_smul, sub_smul, Subalgebra.coe_add,
      Subalgebra.coe_sub, Subalgebra.coe_smul, Subalgebra.coe_one,
      coe_realCliffordTwoZeroBivectorUnit, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      smul_add, smul_smul, h10, h01, hanti, smul_neg]
    simp only [mul_comm (v 0), mul_comm (v 1)]
    abel
  exact AlgHom.congr_fun hf x

private lemma evenLift_comp_complexToRealCliffordTwoZeroEven (z : ℂ) :
    even.lift _ realCliffordTwoZeroEvenHomComplex
        (complexToRealCliffordTwoZeroEven z) = z := by
  have hbiv : even.lift _ realCliffordTwoZeroEvenHomComplex
      realCliffordTwoZeroBivectorUnit = Complex.I := by
    rw [realCliffordTwoZeroBivectorUnit_def, even.lift_ι]
    simp [realCliffordTwoZeroEvenHomComplex]
  change even.lift _ realCliffordTwoZeroEvenHomComplex
      (algebraMap ℝ _ z.re + z.im • realCliffordTwoZeroBivectorUnit) = z
  rw [map_add, AlgHom.commutes, map_smul, hbiv, Complex.coe_algebraMap, Complex.real_smul,
    Complex.re_add_im]

/-- Explicit `ℝ`-algebra isomorphism `Cl⁺(2, 0) ≃ₐ[ℝ] ℂ` identifying the unit bivector `e₀ e₁`
with `Complex.I`. -/
noncomputable def realCliffordTwoZeroEvenEquivComplex :
    even (TauCeti.realCliffordForm 2 0) ≃ₐ[ℝ] ℂ :=
  AlgEquiv.ofAlgHom (even.lift _ realCliffordTwoZeroEvenHomComplex)
    complexToRealCliffordTwoZeroEven
    (AlgHom.ext evenLift_comp_complexToRealCliffordTwoZeroEven)
    (AlgHom.ext complexToRealCliffordTwoZeroEven_comp_evenLift)

/-- Value of `realCliffordTwoZeroEvenEquivComplex` on a product `(even.ι _).bilin x y`. -/
@[simp]
theorem realCliffordTwoZeroEvenEquivComplex_ι (x y : Fin 2 → ℝ) :
    realCliffordTwoZeroEvenEquivComplex ((even.ι _).bilin x y) =
      ((x 0 * y 0 + x 1 * y 1 : ℝ) : ℂ) + ((x 0 * y 1 - x 1 * y 0 : ℝ) : ℂ) * Complex.I := by
  rw [realCliffordTwoZeroEvenEquivComplex]
  change even.lift _ realCliffordTwoZeroEvenHomComplex ((even.ι _).bilin x y) = _
  rw [even.lift_ι]
  simp [realCliffordTwoZeroEvenHomComplex]

/-- `realCliffordTwoZeroEvenEquivComplex` sends the unit bivector `e₀ e₁` to `Complex.I`. -/
@[simp]
theorem realCliffordTwoZeroEvenEquivComplex_bivectorUnit :
    realCliffordTwoZeroEvenEquivComplex realCliffordTwoZeroBivectorUnit = Complex.I := by
  rw [realCliffordTwoZeroBivectorUnit_def, realCliffordTwoZeroEvenEquivComplex_ι]
  simp

/-- Inverse of `realCliffordTwoZeroEvenEquivComplex` in terms of `1` and the unit bivector. -/
@[simp]
theorem realCliffordTwoZeroEvenEquivComplex_symm_apply (z : ℂ) :
    realCliffordTwoZeroEvenEquivComplex.symm z =
      algebraMap ℝ _ z.re + z.im • realCliffordTwoZeroBivectorUnit := by
  unfold realCliffordTwoZeroEvenEquivComplex complexToRealCliffordTwoZeroEven
  rfl

/-- `realCliffordTwoZeroEvenEquivComplex` intertwines even Clifford reversal with complex
conjugation. -/
@[simp]
theorem realCliffordTwoZeroEvenEquivComplex_reverseEven
    (x : even (TauCeti.realCliffordForm 2 0)) :
    realCliffordTwoZeroEvenEquivComplex (reverseEven _ x) =
      starRingEnd ℂ (realCliffordTwoZeroEvenEquivComplex x) := by
  obtain ⟨z, rfl⟩ := realCliffordTwoZeroEvenEquivComplex.symm.surjective x
  rw [realCliffordTwoZeroEvenEquivComplex.apply_symm_apply,
    realCliffordTwoZeroEvenEquivComplex_symm_apply, map_add, map_smul,
    reverseEven_algebraMap, reverseEven_realCliffordTwoZeroBivectorUnit, smul_neg]
  simp only [map_add, map_neg, map_smul, AlgEquiv.commutes,
    realCliffordTwoZeroEvenEquivComplex_bivectorUnit, Complex.coe_algebraMap]
  apply Complex.ext <;> simp

/-- In `Cl(2, 0)`, the even-algebra matrix representation of `z : ℂ` is
`[[re z, im z], [-im z, re z]]`. -/
theorem realCliffordTwoZeroEquivMatrix_even (z : ℂ) :
    realCliffordTwoZeroEquivMatrix
        ((realCliffordTwoZeroEvenEquivComplex.symm z : even (TauCeti.realCliffordForm 2 0)) :
          CliffordAlgebra (TauCeti.realCliffordForm 2 0)) =
      Matrix.of ![![z.re, z.im], ![-z.im, z.re]] := by
  simp only [realCliffordTwoZeroEvenEquivComplex_symm_apply, Subalgebra.coe_add,
    Subalgebra.coe_smul, Subalgebra.coe_algebraMap, coe_realCliffordTwoZeroBivectorUnit,
    map_add, map_smul, map_mul, realCliffordTwoZeroEquivMatrix_ι]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Algebra.algebraMap_eq_smul_one]

/-! ### 3. Vector-complex algebra in `Cl(2, 0)` -/

/-- Every planar vector `v : Fin 2 → ℝ` decomposes in `Cl(2, 0)` as `e₀ * z_v`. -/
theorem ι_realCliffordTwoZero_eq_e0_mul_complex (v : Fin 2 → ℝ) :
    ι (TauCeti.realCliffordForm 2 0) v =
      ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
        (realCliffordTwoZeroEvenEquivComplex.symm
          ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) :
          even (TauCeti.realCliffordForm 2 0)) := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hre : ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I).re = v 0 := by simp
  have him : ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I).im = v 1 := by simp
  rw [realCliffordTwoZeroEvenEquivComplex_symm_apply, hre, him]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_one, mul_add, mul_smul_comm, mul_one, ι_zero_mul_bivectorUnit]

/-- Every planar vector `v : Fin 2 → ℝ` also decomposes as `(star z_v) * e₀`. -/
theorem ι_realCliffordTwoZero_eq_complex_mul_e0 (v : Fin 2 → ℝ) :
    ι (TauCeti.realCliffordForm 2 0) v =
      (realCliffordTwoZeroEvenEquivComplex.symm
        (starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) :
        even (TauCeti.realCliffordForm 2 0)) *
        ι (TauCeti.realCliffordForm 2 0) ![1, 0] := by
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hre : (starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)).re = v 0 := by simp
  have him : (starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)).im = -v 1 := by simp
  rw [realCliffordTwoZeroEvenEquivComplex_symm_apply, hre, him]
  conv_lhs => rw [hv, map_add, map_smul, map_smul]
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Algebra.algebraMap_eq_smul_one,
    Subalgebra.coe_one, add_mul, smul_mul_assoc, one_mul, neg_smul]
  rw [NegMemClass.coe_neg, neg_mul, Subalgebra.coe_smul, smul_mul_assoc,
    bivectorUnit_mul_ι_zero, smul_neg, neg_neg]

/-- Geometric product of two planar vectors in `Cl(2, 0)` equals the even-subalgebra image
of `star z_u * z_v`. -/
theorem ι_realCliffordTwoZero_mul_ι (u v : Fin 2 → ℝ) :
    ι (TauCeti.realCliffordForm 2 0) u * ι (TauCeti.realCliffordForm 2 0) v =
      (realCliffordTwoZeroEvenEquivComplex.symm
        (starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) *
          ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)) :
        even (TauCeti.realCliffordForm 2 0)) := by
  have h : ι (TauCeti.realCliffordForm 2 0) u * ι (TauCeti.realCliffordForm 2 0) v =
      ((even.ι (TauCeti.realCliffordForm 2 0)).bilin u v :
        CliffordAlgebra (TauCeti.realCliffordForm 2 0)) := rfl
  rw [h]
  apply congrArg (Subtype.val : even (TauCeti.realCliffordForm 2 0) → _)
  apply realCliffordTwoZeroEvenEquivComplex.injective
  rw [realCliffordTwoZeroEvenEquivComplex.apply_symm_apply,
    realCliffordTwoZeroEvenEquivComplex_ι]
  apply Complex.ext <;> simp; ring

/-- The Clifford bivector of two planar vectors in `Cl(2, 0)` is `(u₀ v₁ - u₁ v₀) • (e₀ e₁)`. -/
theorem bivector_realCliffordTwoZero (u v : Fin 2 → ℝ) :
    bivector (TauCeti.realCliffordForm 2 0) u v =
      (u 0 * v 1 - u 1 * v 0) •
        (realCliffordTwoZeroBivectorUnit : CliffordAlgebra (TauCeti.realCliffordForm 2 0)) := by
  have h1 := ι_realCliffordTwoZero_mul_ι u v
  have h2 := ι_realCliffordTwoZero_mul_ι v u
  have hre1 : (starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) *
      ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)).re = u 0 * v 0 + u 1 * v 1 := by
    simp [Complex.mul_re]
  have him1 : (starRingEnd ℂ ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I) *
      ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I)).im = u 0 * v 1 - u 1 * v 0 := by
    simp [Complex.mul_im]; ring
  have hre2 : (starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
      ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)).re = u 0 * v 0 + u 1 * v 1 := by
    simp [Complex.mul_re]; ring
  have him2 : (starRingEnd ℂ ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) *
      ((u 0 : ℂ) + (u 1 : ℂ) * Complex.I)).im = -(u 0 * v 1 - u 1 * v 0) := by
    simp [Complex.mul_im]; ring
  rw [bivector_def, h1, h2, realCliffordTwoZeroEvenEquivComplex_symm_apply,
    realCliffordTwoZeroEvenEquivComplex_symm_apply, hre1, him1, hre2, him2]
  simp only [Subalgebra.coe_add, Subalgebra.coe_smul, Algebra.algebraMap_eq_smul_one,
    add_sub_add_left_eq_sub, ← sub_smul, sub_neg_eq_add, smul_smul]
  rw [show (⅟(2 : ℝ) * (u 0 * v 1 - u 1 * v 0 + (u 0 * v 1 - u 1 * v 0))) =
      u 0 * v 1 - u 1 * v 0 by norm_num; ring]

/-- Square of a planar vector in `Cl(2, 0)` equals the scalar `v₀² + v₁²`. -/
theorem ι_realCliffordTwoZero_sq (v : Fin 2 → ℝ) :
    ι (TauCeti.realCliffordForm 2 0) v * ι (TauCeti.realCliffordForm 2 0) v =
      algebraMap ℝ (CliffordAlgebra (TauCeti.realCliffordForm 2 0)) (v 0 ^ 2 + v 1 ^ 2) := by
  rw [ι_sq_scalar, TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one]
  simp [weightedSumSquares_apply, Fin.sum_univ_two, pow_two]

/-- Every nonzero planar vector `v : Fin 2 → ℝ` is invertible in `Cl(2, 0)` with inverse
`(v₀² + v₁²)⁻¹ • ι v`. -/
theorem ι_realCliffordTwoZero_mul_inv {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    ι (TauCeti.realCliffordForm 2 0) v *
        ((v 0 ^ 2 + v 1 ^ 2)⁻¹ • ι (TauCeti.realCliffordForm 2 0) v) = 1 := by
  have hne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    · simp only [Fin.mk_one, Fin.isValue, Pi.zero_apply]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  rw [mul_smul_comm, ι_realCliffordTwoZero_sq, Algebra.smul_def, ← map_mul,
    inv_mul_cancel₀ hne, map_one]

/-- Euler bivector rotation formula in `Cl(2, 0)`: `e₀ * exp(φ î) = cos φ • e₀ + sin φ • e₁`. -/
theorem ι_zero_mul_even_cexp (φ : ℝ) :
    ι (TauCeti.realCliffordForm 2 0) ![1, 0] *
        (realCliffordTwoZeroEvenEquivComplex.symm (Complex.exp (φ * Complex.I)) :
          even (TauCeti.realCliffordForm 2 0)) =
      Real.cos φ • ι (TauCeti.realCliffordForm 2 0) ![1, 0] +
        Real.sin φ • ι (TauCeti.realCliffordForm 2 0) ![0, 1] := by
  have h := ι_realCliffordTwoZero_eq_e0_mul_complex ![Real.cos φ, Real.sin φ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [Complex.exp_mul_I]
  conv_lhs => rw [show (Complex.cos φ + Complex.sin φ * Complex.I) =
      ((Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I) by simp, ← h]
  have hv : ![Real.cos φ, Real.sin φ] = Real.cos φ • ![1, 0] + Real.sin φ • ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul]

end CliffordAlgebra
