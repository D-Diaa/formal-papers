/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.ParisiSourlasIdentities

/-!
# Parisi--Sourlas Differentiability and Column Actions (β = 1, 2)

Proves that every entry of the elementary `(γ₁, γ₂)` step Wick-rotated Wishart supermatrix
`B₁(u) = dysonStepWishartSupermatrix β K₀ c d ψ u` is Grassmann-differentiable and establishes
the linear column-action laws of the Parisi--Sourlas odd localization operator
`parisiSourlasOp β K₀ c d` for the unitary (`β = 2`) and orthogonal (`β = 1`) classes:

* `grassmannDiffAt_dysonStepWishart_P`, `_Q`, `_R`, `_S`;
* `dysonWickWishart_P_apply`, `_Q_apply`, `_R_apply`, `_S_apply`;
* `col_unitary_*` and `col_orth_*`.

## References

* G. Parisi and N. Sourlas, *Random Magnetic Fields, Supersymmetry, and Negative Dimensions*,
  Phys. Rev. Lett. **43** (1979), 744--745, doi:10.1103/physrevlett.43.744.
* F. Constantinescu, *The supersymmetric transfer matrix for linear chains with nondiagonal
  disorder*, J. Stat. Phys. **50** (1988), 1167--1177, doi:10.1007/bf01019159.
* M. Kieburg, H. Kohler, and T. Guhr, *Integration of Grassmann variables over invariant functions
  on flat superspaces*, J. Math. Phys. **50** (2009), 013528, doi:10.1063/1.3049630.
-/

public section

noncomputable section

open ProbabilityTheory Superalgebra PaperLib.Superalgebra
open scoped BigOperators ExteriorAlgebra Matrix

namespace PaperLib.ProbabilityTheory

private lemma fin_eq_zero_of_eq_one {n : ℕ} (hn : n = 1) (x : Fin n) :
    x = ⟨0, by omega⟩ := Fin.ext (by omega)

private lemma sum_fin_eq_two {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : n = 2)
    (f : Fin n → M) : ∑ k, f k = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn; exact Fin.sum_univ_two f

private lemma diffAt_stepX (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma1) (n : Fin c)
    (l : Fin β) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) u := by
  have h : (fun y : DysonStepBosonCoord β c d ↦ (y.1 m n l : ℂ)) = stepCoordX β c d m n l :=
    funext fun y ↦ (stepCoordX_apply β c d m n l y).symm
  rw [h]
  exact (stepCoordX β c d m n l).differentiableAt

private lemma diffAt_stepY (β : DysonIndex) (c d : ℕ) (m : Fin β.gamma2) (n : Fin d)
    (l : Fin β.dual) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦ (y.2 m n l : ℂ)) u := by
  have h : (fun y : DysonStepBosonCoord β c d ↦ (y.2 m n l : ℂ)) = stepCoordY β c d m n l :=
    funext fun y ↦ (stepCoordY_apply β c d m n l y).symm
  rw [h]
  exact (stepCoordY β c d m n l).differentiableAt

/-! ### Section 1: Differentiability and Block Decomposition of `dysonStepWishartSupermatrix` -/

private lemma algebraMap_mul_eq_smul {K : ℕ} (c : ℂ) (w : ComplexGrassmannAlgebra K) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) c * w = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

private lemma mul_algebraMap_eq_smul {K : ℕ} (w : ComplexGrassmannAlgebra K) (c : ℂ) :
    w * algebraMap ℂ (ComplexGrassmannAlgebra K) c = c • w := by
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]

private lemma superStar_algebraMap_grassmann {K : ℕ} (c : ℂ) :
    superStar (algebraMap ℂ (ComplexGrassmannAlgebra K) c) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (star c) := by
  rw [Algebra.algebraMap_eq_smul_one, SuperStarAlgebra.superStar_smul,
    SuperStarAlgebra.superStar_one, ← Algebra.algebraMap_eq_smul_one]

private lemma differentiableAt_dysonBosonicRectBlock (β : DysonIndex) (c d : ℕ)
    (i : Fin (β.gamma2 * c)) (k : Fin (β.gamma2 * β.gamma1)) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦
      dysonBosonicRectBlock β c β.gamma1 y.1 i k) u := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonBosonicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    exact diffAt_stepX .orthogonal c d _ _ _ u
  · simp only [dysonBosonicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    exact (diffAt_stepX .unitary c d _ _ _ u).sub
      ((differentiableAt_const _).mul (diffAt_stepX .unitary c d _ _ _ u))
  · simp only [dysonBosonicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv c).trans
        (finCongr (by simp [DysonIndex.gamma2_def, DysonIndex.symplectic_val]))).symm i with
    | inl n =>
      cases ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
          (finCongr (by simp [DysonIndex.gamma2_def, DysonIndex.symplectic_val]))).symm k with
      | inl m =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply, map_add,
          map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        exact (diffAt_stepX .symplectic c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepX .symplectic c d m n _ u))
      | inr m =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply, map_add,
          map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        exact (diffAt_stepX .symplectic c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepX .symplectic c d m n _ u))
    | inr n =>
      cases ((dysonSplitEquiv DysonIndex.symplectic.gamma1).trans
          (finCongr (by simp [DysonIndex.gamma2_def, DysonIndex.symplectic_val]))).symm k with
      | inl m =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.of_apply]
        exact ((diffAt_stepX .symplectic c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepX .symplectic c d m n _ u))).neg
      | inr m =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        exact (diffAt_stepX .symplectic c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepX .symplectic c d m n _ u))

private lemma differentiableAt_dysonFermionicRectBlock (β : DysonIndex) (c d : ℕ)
    (i : Fin (β.gamma1 * d)) (l : Fin (β.gamma1 * β.gamma2)) (u : DysonStepBosonCoord β c d) :
    DifferentiableAt ℝ (fun y : DysonStepBosonCoord β c d ↦
      dysonFermionicRectBlock β d β.gamma2 y.2 i l) u := by
  rcases β.eq_cases with rfl | rfl | rfl
  · simp only [dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply]
    cases ((dysonSplitEquiv d).trans
        (finCongr (by simp [DysonIndex.gamma1_def, DysonIndex.orthogonal_val]))).symm i with
    | inl n =>
      cases ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
          (finCongr (by simp [DysonIndex.gamma1_def, DysonIndex.orthogonal_val]))).symm l with
      | inl m =>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply, map_add,
          map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        exact (diffAt_stepY .orthogonal c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepY .orthogonal c d m n _ u))
      | inr m =>
        simp only [Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply, map_add,
          map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
        exact (diffAt_stepY .orthogonal c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepY .orthogonal c d m n _ u))
    | inr n =>
      cases ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
          (finCongr (by simp [DysonIndex.gamma1_def, DysonIndex.orthogonal_val]))).symm l with
      | inl m =>
        simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.of_apply]
        exact ((diffAt_stepY .orthogonal c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepY .orthogonal c d m n _ u))).neg
      | inr m =>
        simp only [Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
        exact (diffAt_stepY .orthogonal c d m n _ u).add
          ((differentiableAt_const _).mul (diffAt_stepY .orthogonal c d m n _ u))
  · simp only [dysonFermionicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    exact (diffAt_stepY .unitary c d _ _ _ u).sub
      ((differentiableAt_const _).mul (diffAt_stepY .unitary c d _ _ _ u))
  · simp only [dysonFermionicRectBlock_def, DysonIndex.symplectic_val, show ¬(4 = 1) by decide,
      show ¬(4 = 2) by decide, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply]
    exact diffAt_stepY .symplectic c d _ _ _ u

theorem grassmannDiffAt_stepRect_P (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma2 * c)) (k : Fin (β.gamma2 * β.gamma1)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).P i k).1) u := by
  have h : (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).P i k).1) =
      fun y ↦ algebraMap ℂ _ (dysonBosonicRectBlock β c β.gamma1 y.1 i k) := by
    funext y; simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]
  rw [h]; exact grassmannDiffAt_algebraMap (differentiableAt_dysonBosonicRectBlock β c d i k u)

theorem grassmannDiffAt_stepRect_P_star (β : DysonIndex) (K₀ c d : ℕ)
    (j : Fin (β.gamma2 * c)) (k : Fin (β.gamma2 * β.gamma1)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) u := by
  have h : (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) =
      fun y ↦ algebraMap ℂ _
        (Complex.conjCLE (dysonBosonicRectBlock β c β.gamma1 y.1 j k)) := by
    funext y; simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]
  rw [h]
  exact grassmannDiffAt_algebraMap
    (Complex.conjCLE.differentiableAt.comp u (differentiableAt_dysonBosonicRectBlock β c d j k u))

theorem grassmannDiffAt_stepRect_S (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma1 * d)) (l : Fin (β.gamma1 * β.gamma2)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).S i l).1) u := by
  have h : (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).S i l).1) =
      fun y ↦ algebraMap ℂ _ (dysonFermionicRectBlock β d β.gamma2 y.2 i l) := by
    funext y; simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]
  rw [h]; exact grassmannDiffAt_algebraMap (differentiableAt_dysonFermionicRectBlock β c d i l u)

theorem grassmannDiffAt_stepRect_S_star (β : DysonIndex) (K₀ c d : ℕ)
    (j : Fin (β.gamma1 * d)) (l : Fin (β.gamma1 * β.gamma2)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) u := by
  have h : (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) =
      fun y ↦ algebraMap ℂ _
        (Complex.conjCLE (dysonFermionicRectBlock β d β.gamma2 y.2 j l)) := by
    funext y; simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]
  rw [h]
  exact grassmannDiffAt_algebraMap
    (Complex.conjCLE.differentiableAt.comp u
      (differentiableAt_dysonFermionicRectBlock β c d j l u))

private lemma stepRect_Q_const (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma2 * c)) (l : Fin (β.gamma1 * β.gamma2)) (y u : DysonStepBosonCoord β c d) :
    ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 =
      ((dysonStepRectSupermatrix β K₀ c d u).Q i l).1 := by
  simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]

private lemma stepRect_R_const (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma1 * d)) (k : Fin (β.gamma2 * β.gamma1)) (y u : DysonStepBosonCoord β c d) :
    ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 =
      ((dysonStepRectSupermatrix β K₀ c d u).R i k).1 := by
  simp [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def]

theorem grassmannDiffAt_stepRect_Q (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma2 * c)) (l : Fin (β.gamma1 * β.gamma2)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1) u := by
  have h : (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1) =
      fun _ ↦ ((dysonStepRectSupermatrix β K₀ c d u).Q i l).1 :=
    funext fun y ↦ stepRect_Q_const β K₀ c d i l y u
  rw [h]; exact grassmannDiffAt_const _ u

theorem grassmannDiffAt_stepRect_Q_adj (β : DysonIndex) (K₀ c d : ℕ)
    (j : Fin (β.gamma2 * c)) (l : Fin (β.gamma1 * β.gamma2)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt
      (fun y ↦ -superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1) u := by
  have h : (fun y ↦ -superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1) =
      fun _ ↦ -superStar ((dysonStepRectSupermatrix β K₀ c d u).Q j l).1 :=
    funext fun y ↦ by rw [stepRect_Q_const β K₀ c d j l y u]
  rw [h]; exact grassmannDiffAt_const _ u

theorem grassmannDiffAt_stepRect_R (β : DysonIndex) (K₀ c d : ℕ)
    (i : Fin (β.gamma1 * d)) (k : Fin (β.gamma2 * β.gamma1)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).R i k).1) u := by
  have h : (fun y ↦ ((dysonStepRectSupermatrix β K₀ c d y).R i k).1) =
      fun _ ↦ ((dysonStepRectSupermatrix β K₀ c d u).R i k).1 :=
    funext fun y ↦ stepRect_R_const β K₀ c d i k y u
  rw [h]; exact grassmannDiffAt_const _ u

theorem grassmannDiffAt_stepRect_R_star (β : DysonIndex) (K₀ c d : ℕ)
    (j : Fin (β.gamma1 * d)) (k : Fin (β.gamma2 * β.gamma1)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) u := by
  have h : (fun y ↦ superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) =
      fun _ ↦ superStar ((dysonStepRectSupermatrix β K₀ c d u).R j k).1 :=
    funext fun y ↦ by rw [stepRect_R_const β K₀ c d j k y u]
  rw [h]; exact grassmannDiffAt_const _ u

theorem dysonWickWishart_P_apply (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ)
    (i j : Fin (β.gamma2 * c)) :
    ((dysonWickWishartSupermatrix β V ψ).P i j).1 =
      ((β.gammaTilde : ℂ)⁻¹) •
        ((∑ k : Fin (β.gamma2 * a), (V.P i k).1 * superStar (V.P j k).1) +
          ∑ l : Fin (β.gamma1 * b), (V.Q i l).1 * (-superStar (V.Q j l).1)) := by
  rw [dysonWickWishartSupermatrix_def, dysonWickCol_def, dysonWickDiag_def,
    dysonWishartSupermatrix_def]
  simp only [RectSupermatrix.hMul_P, RectSupermatrix.smul_P,
    oddMulOdd_zero_left, oddMulOdd_zero_right, add_zero, one_mul, mul_one,
    Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply,
    SetLike.val_smul, Submodule.coe_add, Submodule.coe_sum,
    SetLike.GradeZero.coe_mul, coe_oddMulOdd_apply,
    RectSupermatrix.superAdjoint_P_apply, RectSupermatrix.superAdjoint_R_apply]

theorem dysonWickWishart_Q_apply (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ)
    (i : Fin (β.gamma2 * c)) (j : Fin (β.gamma1 * d)) :
    ((dysonWickWishartSupermatrix β V ψ).Q i j).1 =
      (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k : Fin (β.gamma2 * a), (V.P i k).1 * superStar (V.R j k).1) +
          ∑ l : Fin (β.gamma1 * b), (V.Q i l).1 * superStar (V.S j l).1) := by
  rw [dysonWickWishartSupermatrix_def, dysonWickCol_def, dysonWickDiag_def,
    dysonWishartSupermatrix_def]
  simp only [RectSupermatrix.hMul_Q, RectSupermatrix.smul_Q,
    evenOddMulLeft_one_left, evenOddMulLeft_zero_right, evenOddMulRight_zero_left,
    zero_add, add_zero, coe_evenOddMulRight_apply, Matrix.map_apply, coe_evenOfScalar,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, mul_algebraMap_eq_smul, SetLike.val_smul, Matrix.add_apply,
    Submodule.coe_add, coe_evenOddMulLeft_apply, smul_smul, ite_mul, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    RectSupermatrix.superAdjoint_Q_apply, RectSupermatrix.superAdjoint_S_apply]

theorem dysonWickWishart_R_apply (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ)
    (i : Fin (β.gamma1 * d)) (j : Fin (β.gamma2 * c)) :
    ((dysonWickWishartSupermatrix β V ψ).R i j).1 =
      (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k : Fin (β.gamma2 * a), (V.R i k).1 * superStar (V.P j k).1) +
          ∑ l : Fin (β.gamma1 * b), (V.S i l).1 * (-superStar (V.Q j l).1)) := by
  rw [dysonWickWishartSupermatrix_def, dysonWickCol_def, dysonWickDiag_def,
    dysonWishartSupermatrix_def]
  simp only [RectSupermatrix.hMul_R, RectSupermatrix.smul_R,
    evenOddMulRight_one_right, evenOddMulLeft_zero_right, evenOddMulRight_zero_left,
    add_zero, zero_add, coe_evenOddMulLeft_apply, Matrix.map_apply, coe_evenOfScalar,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero, algebraMap_mul_eq_smul, SetLike.val_smul, Matrix.add_apply,
    Submodule.coe_add, coe_evenOddMulRight_apply, smul_smul, ite_mul, zero_mul, ite_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    RectSupermatrix.superAdjoint_P_apply, RectSupermatrix.superAdjoint_R_apply]

theorem dysonWickWishart_S_apply (β : DysonIndex) {c d a b K : ℕ}
    (V : RectSupermatrix (grassmannGrading K)
      (Fin (β.gamma2 * c)) (Fin (β.gamma1 * d))
      (Fin (β.gamma2 * a)) (Fin (β.gamma1 * b))) (ψ : ℝ)
    (i j : Fin (β.gamma1 * d)) :
    ((dysonWickWishartSupermatrix β V ψ).S i j).1 =
      (Complex.exp (Complex.I * (ψ : ℂ) / 2) *
          (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹)) •
        ((∑ k : Fin (β.gamma2 * a), (V.R i k).1 * superStar (V.R j k).1) +
          ∑ l : Fin (β.gamma1 * b), (V.S i l).1 * superStar (V.S j l).1) := by
  rw [dysonWickWishartSupermatrix_def, dysonWickCol_def, dysonWickDiag_def,
    dysonWishartSupermatrix_def]
  simp only [RectSupermatrix.hMul_S, RectSupermatrix.smul_S,
    oddMulOdd_zero_left, oddMulOdd_zero_right, zero_add,
    Matrix.mul_apply, Matrix.zero_apply, Submodule.coe_sum,
    SetLike.GradeZero.coe_mul, Matrix.map_apply, coe_evenOfScalar, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, algebraMap_mul_eq_smul,
    mul_algebraMap_eq_smul, SetLike.val_smul, Matrix.add_apply, Submodule.coe_add,
    coe_oddMulOdd_apply, smul_smul, ite_mul, zero_mul, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    RectSupermatrix.superAdjoint_Q_apply, RectSupermatrix.superAdjoint_S_apply]

theorem grassmannDiffAt_dysonStepWishart_P (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i j : Fin (β.gamma2 * c)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).P i j).1) u := by
  have h : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).P i j).1) =
      fun y ↦ ((β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
            (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) :=
    funext fun y ↦ dysonWickWishart_P_apply β _ ψ i j
  rw [h]
  exact grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_add
    (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_P β K₀ c d i k u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
    (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)))

theorem grassmannDiffAt_dysonStepWishart_Q (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i : Fin (β.gamma2 * c)) (j : Fin (β.gamma1 * d)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).Q i j).1) u := by
  have h : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).Q i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).P i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).Q i l).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) :=
    funext fun y ↦ dysonWickWishart_Q_apply β _ ψ i j
  rw [h]
  exact grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_add
    (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_P β K₀ c d i k u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
    (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_Q β K₀ c d i l u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)))

theorem grassmannDiffAt_dysonStepWishart_R (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i : Fin (β.gamma1 * d)) (j : Fin (β.gamma2 * c)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).R i j).1) u := by
  have h : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).R i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).P j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
            (-superStar ((dysonStepRectSupermatrix β K₀ c d y).Q j l).1)) :=
    funext fun y ↦ dysonWickWishart_R_apply β _ ψ i j
  rw [h]
  exact grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_add
    (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_R β K₀ c d i k u)
      (grassmannDiffAt_stepRect_P_star β K₀ c d j k u))
    (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_S β K₀ c d i l u)
      (grassmannDiffAt_stepRect_Q_adj β K₀ c d j l u)))

theorem grassmannDiffAt_dysonStepWishart_S (β : DysonIndex) (K₀ c d : ℕ) (ψ : ℝ)
    (i j : Fin (β.gamma1 * d)) (u : DysonStepBosonCoord β c d) :
    GrassmannDiffAt (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).S i j).1) u := by
  have h : (fun y ↦ ((dysonStepWishartSupermatrix β K₀ c d ψ y).S i j).1) =
      fun y ↦ (Complex.exp (Complex.I * (ψ : ℂ) / 2) *
          (Complex.exp (Complex.I * (ψ : ℂ) / 2) * (β.gammaTilde : ℂ)⁻¹)) •
        ((∑ k, ((dysonStepRectSupermatrix β K₀ c d y).R i k).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).R j k).1) +
          ∑ l, ((dysonStepRectSupermatrix β K₀ c d y).S i l).1 *
            superStar ((dysonStepRectSupermatrix β K₀ c d y).S j l).1) :=
    funext fun y ↦ dysonWickWishart_S_apply β _ ψ i j
  rw [h]
  exact grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_add
    (grassmannDiffAt_sum _ fun k _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_R β K₀ c d i k u)
      (grassmannDiffAt_stepRect_R_star β K₀ c d j k u))
    (grassmannDiffAt_sum _ fun l _ ↦ grassmannDiffAt_mul
      (grassmannDiffAt_stepRect_S β K₀ c d i l u)
      (grassmannDiffAt_stepRect_S_star β K₀ c d j l u)))

/-! ### Section 2: Column-Action Identities for `D_β` on `dysonStepRectSupermatrix` -/

theorem apply_complexLinComb {β : DysonIndex} {K₀ c d : ℕ}
    (D : OddLocalizationOp (DysonStepBosonCoord β c d) (K₀ + dysonStepGrassmannRank β c d))
    (a b : ℂ) {f g : DysonStepBosonCoord β c d → ℂ} {u : DysonStepBosonCoord β c d}
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u) :
    D.apply (fun y ↦ algebraMap ℂ _ (a * f y + b * g y)) u =
      a • D.apply (fun y ↦ algebraMap ℂ _ (f y)) u +
        b • D.apply (fun y ↦ algebraMap ℂ _ (g y)) u := by
  have heq : (fun y ↦ algebraMap ℂ
        (ComplexGrassmannAlgebra (K₀ + dysonStepGrassmannRank β c d)) (a * f y + b * g y)) =
      fun y ↦ a • algebraMap ℂ _ (f y) + b • algebraMap ℂ _ (g y) := by
    funext y; simp [map_add, map_mul, algebraMap_mul_eq_smul]
  rw [heq,
    D.apply_add (grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_algebraMap hf))
      (grassmannDiffAt_smul (differentiableAt_const _) (grassmannDiffAt_algebraMap hg)),
    D.apply_smul_const _ (grassmannDiffAt_algebraMap hf),
    D.apply_smul_const _ (grassmannDiffAt_algebraMap hg)]

/-! #### Case `β = 2` (unitary) -/

theorem col_unitary_P (K₀ c d : ℕ) (i : Fin (DysonIndex.unitary.gamma2 * c))
    (k : Fin (DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).P i k).1) u = 0 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).P i k).1) =
      fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.1 ⟨0, by simp⟩ (Fin.cast (by simp) i) ⟨0, by simp⟩ : ℂ) +
          (-Complex.I) * (y.1 ⟨0, by simp⟩ (Fin.cast (by simp) i) ⟨1, by simp⟩ : ℂ)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar]
    congr 1
    simp only [dysonBosonicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finCongr_symm, finCongr_apply, one_mul, neg_mul, sub_eq_add_neg]
    have hk : Fin.cast (by simp) k = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma1) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hk]
  rw [heq, apply_complexLinComb _ 1 (-Complex.I)
      (diffAt_stepX .unitary c d _ _ _ u)
      (diffAt_stepX .unitary c d _ _ _ u),
    psOp_unitary_x0, psOp_unitary_x1]
  rw [one_smul, smul_smul, ← add_smul]
  convert zero_smul ℂ _
  ring_nf; rw [Complex.I_sq]; ring

theorem col_unitary_P_star (K₀ c d : ℕ) (j : Fin (DysonIndex.unitary.gamma2 * c))
    (k : Fin (DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).P j k).1) u =
      -superStar ((dysonStepRectSupermatrix .unitary K₀ c d u).Q j
        (Fin.cast (by simp) k)).1 := by
  have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).P j k).1) =
      fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.1 ⟨0, by simp⟩ (Fin.cast (by simp) j) ⟨0, by simp⟩ : ℂ) +
          Complex.I * (y.1 ⟨0, by simp⟩ (Fin.cast (by simp) j) ⟨1, by simp⟩ : ℂ)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann]
    congr 1
    simp only [dysonBosonicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, sub_neg_eq_add, one_mul]
    have hk : Fin.cast (by simp) k = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma1) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hk]
  rw [heq, apply_complexLinComb _ 1 Complex.I
      (diffAt_stepX .unitary c d _ _ _ u)
      (diffAt_stepX .unitary c d _ _ _ u),
    psOp_unitary_x0, psOp_unitary_x1]
  rw [one_smul, smul_smul, ← add_smul]
  have h1 : (1 / 2 : ℂ) + Complex.I * -(Complex.I / 2) = 1 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, one_smul]
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
    DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply,
    superStar_grassmannConjGen, neg_neg]
  congr 2; exact (fin_eq_zero_of_eq_one (by simp) _).symm

theorem col_unitary_Q (K₀ c d : ℕ) (i : Fin (DysonIndex.unitary.gamma2 * c))
    (l : Fin (DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).Q i l).1) u =
      -((dysonStepRectSupermatrix .unitary K₀ c d u).P i (Fin.cast (by simp) l)).1 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).Q i l).1) =
      fun _ ↦ grassmannConjGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply]
    have hl : Fin.cast (by simp) l = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma2) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hl]
  rw [heq, psOp_unitary_zetaConj]
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar, map_neg]
  congr 2
  simp only [dysonBosonicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
    ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
    finCongr_symm, finCongr_apply]
  have hl := (fin_eq_zero_of_eq_one (by simp)
    (Fin.cast (by simp : DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1 =
      DysonIndex.unitary.gamma1) (Fin.cast (by simp) l))).symm
  rw [hl]

theorem col_unitary_Q_adj (K₀ c d : ℕ) (j : Fin (DysonIndex.unitary.gamma2 * c))
    (l : Fin (DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ -superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).Q j l).1) u = 0 := by
  have heq : (fun y ↦ -superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).Q j l).1) =
      fun _ ↦ grassmannGen _ (rightZetaIdx .unitary K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) j)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddRightBlock_def,
      DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply,
      superStar_grassmannConjGen, neg_neg]
    have hl : Fin.cast (by simp) l = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma2) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hl]
  rw [heq, psOp_unitary_zeta]

theorem col_unitary_R (K₀ c d : ℕ) (i : Fin (DysonIndex.unitary.gamma1 * d))
    (k : Fin (DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).R i k).1) u = 0 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).R i k).1) =
      fun _ ↦ (-1 : ℂ) • grassmannConjGen _ (rightChiIdx .unitary K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply,
      Submodule.coe_neg, neg_one_smul]
    have hk : Fin.cast (by simp) k = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma1) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hk]
  rw [heq, (parisiSourlasOp .unitary K₀ c d).apply_smul_const _ (grassmannDiffAt_const _ u),
    psOp_unitary_chiConj, smul_zero]

theorem col_unitary_R_star (K₀ c d : ℕ) (j : Fin (DysonIndex.unitary.gamma1 * d))
    (k : Fin (DysonIndex.unitary.gamma2 * DysonIndex.unitary.gamma1))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).R j k).1) u =
      superStar ((dysonStepRectSupermatrix .unitary K₀ c d u).S j
        (Fin.cast (by simp) k)).1 := by
  have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).R j k).1) =
      fun _ ↦ grassmannGen _ (rightChiIdx .unitary K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) j)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply,
      Submodule.coe_neg, superStar_neg_elem, superStar_grassmannConjGen, neg_neg]
    have hk : Fin.cast (by simp) k = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma1) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hk]
  rw [heq, psOp_unitary_chi]
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar, superStar_algebraMap_grassmann]
  congr 1
  simp only [dysonFermionicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
    ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm,
    finCongr_apply, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, sub_neg_eq_add]
  have hk := (fin_eq_zero_of_eq_one (by simp)
    (Fin.cast (by simp : DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2 =
      DysonIndex.unitary.gamma2) (Fin.cast (by simp) k))).symm
  rw [hk]

theorem col_unitary_S (K₀ c d : ℕ) (i : Fin (DysonIndex.unitary.gamma1 * d))
    (l : Fin (DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).S i l).1) u =
      ((dysonStepRectSupermatrix .unitary K₀ c d u).R i (Fin.cast (by simp) l)).1 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .unitary K₀ c d y).S i l).1) =
      fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.2 ⟨0, by simp⟩ (Fin.cast (by simp) i) ⟨0, by simp⟩ : ℂ) +
          (-Complex.I) * (y.2 ⟨0, by simp⟩ (Fin.cast (by simp) i) ⟨1, by simp⟩ : ℂ)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar]
    congr 1
    simp only [dysonFermionicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finCongr_symm, finCongr_apply, one_mul, neg_mul, sub_eq_add_neg]
    have hl : Fin.cast (by simp) l = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma2) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hl]
  rw [heq, apply_complexLinComb _ 1 (-Complex.I)
      (diffAt_stepY .unitary c d _ _ _ u)
      (diffAt_stepY .unitary c d _ _ _ u),
    psOp_unitary_y0, psOp_unitary_y1]
  rw [one_smul, smul_smul, ← add_smul]
  have h1 : -(1 / 2 : ℂ) + (-Complex.I) * -(Complex.I / 2) = -1 := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [h1, neg_one_smul]
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
    DysonIndex.unitary_val, show ¬(2 = 1) by decide, ↓reduceDIte, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply,
    Submodule.coe_neg]
  congr 3; exact (fin_eq_zero_of_eq_one (by simp) _).symm

theorem col_unitary_S_star (K₀ c d : ℕ) (j : Fin (DysonIndex.unitary.gamma1 * d))
    (l : Fin (DysonIndex.unitary.gamma1 * DysonIndex.unitary.gamma2))
    (u : DysonStepBosonCoord .unitary c d) :
    (parisiSourlasOp .unitary K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).S j l).1) u = 0 := by
  have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .unitary K₀ c d y).S j l).1) =
      fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.2 ⟨0, by simp⟩ (Fin.cast (by simp) j) ⟨0, by simp⟩ : ℂ) +
          Complex.I * (y.2 ⟨0, by simp⟩ (Fin.cast (by simp) j) ⟨1, by simp⟩ : ℂ)) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann]
    congr 1
    simp only [dysonFermionicRectBlock_def, DysonIndex.unitary_val, show ¬(2 = 1) by decide,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finCongr_symm, finCongr_apply, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal,
      Complex.conj_I, neg_mul, sub_neg_eq_add, one_mul]
    have hl : Fin.cast (by simp) l = (⟨0, by simp⟩ : Fin DysonIndex.unitary.gamma2) :=
      fin_eq_zero_of_eq_one (by simp) _
    rw [hl]
  rw [heq, apply_complexLinComb _ 1 Complex.I
      (diffAt_stepY .unitary c d _ _ _ u)
      (diffAt_stepY .unitary c d _ _ _ u),
    psOp_unitary_y0, psOp_unitary_y1]
  rw [one_smul, smul_smul, ← add_smul]
  convert zero_smul ℂ _
  ring_nf; rw [Complex.I_sq]; ring

/-! #### Case `β = 1` (orthogonal) -/

/-- Column coupling coefficient (`1` for column `0`, `i` for column `1`) in the orthogonal
`β = 1` Parisi--Sourlas column-coupling identities. -/
@[expose] def orthColCoeff (k : Fin (DysonIndex.orthogonal.gamma2 * DysonIndex.orthogonal.gamma1)) :
    ℂ :=
  if k.1 = 0 then 1 else Complex.I

@[simp]
theorem orthColCoeff_zero :
    orthColCoeff ⟨0, by decide⟩ = 1 := rfl

/-- First fermionic column index for the orthogonal `β = 1` step supermatrix. -/
@[expose] def orthCol0 : Fin (DysonIndex.orthogonal.gamma1 * DysonIndex.orthogonal.gamma2) :=
  ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
    (finCongr (by simp))) (Sum.inl ⟨0, by simp⟩)

/-- Second fermionic column index for the orthogonal `β = 1` step supermatrix. -/
@[expose] def orthCol1 : Fin (DysonIndex.orthogonal.gamma1 * DysonIndex.orthogonal.gamma2) :=
  ((dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans
    (finCongr (by simp))) (Sum.inr ⟨0, by simp⟩)

private def orthRowSplit (d : ℕ) :
    Fin d ⊕ Fin d ≃ Fin (DysonIndex.orthogonal.gamma1 * d) :=
  (dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))

theorem orth_sum_ferm {M : Type*} [AddCommMonoid M]
    (f : Fin (DysonIndex.orthogonal.gamma1 * DysonIndex.orthogonal.gamma2) → M) :
    ∑ l, f l = f orthCol0 + f orthCol1 := by
  let e : Fin DysonIndex.orthogonal.gamma2 ⊕ Fin DysonIndex.orthogonal.gamma2 ≃
      Fin (DysonIndex.orthogonal.gamma1 * DysonIndex.orthogonal.gamma2) :=
    (dysonSplitEquiv DysonIndex.orthogonal.gamma2).trans (finCongr (by simp))
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
  have h1 : ∀ g : Fin DysonIndex.orthogonal.gamma2 → M,
      ∑ x, g x = g ⟨0, by simp⟩ := fun g ↦ by
    rw [Finset.sum_eq_single ⟨0, by simp⟩]
    · intro b _ hb; exact absurd (fin_eq_zero_of_eq_one (by simp) b) hb
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h1]; rfl

theorem col_orth_P (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma2 * c))
    (k : Fin (DysonIndex.orthogonal.gamma2 * DysonIndex.orthogonal.gamma1))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).P i k).1) u =
      orthColCoeff k • (-((dysonStepRectSupermatrix .orthogonal K₀ c d u).Q i orthCol1).1) := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).P i k).1) =
      fun y ↦ algebraMap ℂ _
        (y.1 (Fin.cast (by simp) k) (Fin.cast (by simp) i) ⟨0, by simp⟩ : ℂ) := by
    funext y
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, dysonBosonicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply]
  rw [heq, psOp_orth_x]
  simp only [orthColCoeff, orthCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    dysonOddRightBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply,
    Submodule.coe_neg, neg_neg, Fin.val_cast]

theorem col_orth_P_star_eq (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma2 * c))
    (k : Fin (DysonIndex.orthogonal.gamma2 * DysonIndex.orthogonal.gamma1))
    (y : DysonStepBosonCoord .orthogonal c d) :
    superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).P j k).1 =
      ((dysonStepRectSupermatrix .orthogonal K₀ c d y).P j k).1 := by
  simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
    coe_evenOfScalar, superStar_algebraMap_grassmann]
  congr 1
  simp only [dysonBosonicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Complex.star_def,
    Complex.conj_ofReal]

theorem col_orth_Q_adj0_eq (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma2 * c))
    (u : DysonStepBosonCoord .orthogonal c d) :
    -superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d u).Q j orthCol0).1 =
      -((dysonStepRectSupermatrix .orthogonal K₀ c d u).Q j orthCol1).1 := by
  simp only [orthCol0, orthCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
    dysonOddRightBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, Submodule.coe_neg,
    superStar_grassmannConjGen, neg_neg]

theorem col_orth_Q0 (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma2 * c))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q i orthCol0).1) u =
      -∑ k, orthColCoeff k • ((dysonStepRectSupermatrix .orthogonal K₀ c d u).P i k).1 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q i orthCol0).1) =
      fun _ ↦ grassmannConjGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [orthCol0, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply]
  rw [heq, psOp_orth_zetaConj, sum_fin_eq_two (by simp)]
  simp only [orthColCoeff, ↓reduceIte, one_ne_zero, one_smul, dysonStepRectSupermatrix_def,
    dysonRectSupermatrix_def, Matrix.map_apply, coe_evenOfScalar, ← algebraMap_mul_eq_smul,
    ← map_mul, ← map_add, ← map_neg]
  congr 1
  simp only [dysonBosonicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
    Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, finCongr_symm, finCongr_apply]
  rfl

theorem col_orth_Q1 (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma2 * c))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q i orthCol1).1) u = 0 := by
  have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q i orthCol1).1) =
      fun _ ↦ (-1 : ℂ) • grassmannGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) i)) := by
    funext y
    simp only [orthCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply,
      Submodule.coe_neg, neg_one_smul]
  rw [heq, (parisiSourlasOp .orthogonal K₀ c d).apply_smul_const _ (grassmannDiffAt_const _ u),
    psOp_orth_zeta, smul_zero]

theorem col_orth_Q_adj0 (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma2 * c))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ -superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q j orthCol0).1) u =
      0 := by
  have heq : (fun y ↦ -superStar
        ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q j orthCol0).1) =
      fun _ ↦ grassmannGen _ (rightZetaIdx .orthogonal K₀ c d ⟨0, by simp⟩
        (Fin.cast (by simp) j)) := by
    funext y
    simp only [orthCol0, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.of_apply, Equiv.symm_apply_apply, finCongr_symm, finCongr_apply,
      superStar_grassmannConjGen, neg_neg]
  rw [heq, psOp_orth_zeta]

theorem col_orth_Q_adj1 (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma2 * c))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ -superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q j orthCol1).1) u =
      -∑ k, orthColCoeff k •
        superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d u).P j k).1 := by
  have heq : (fun y ↦ -superStar
        ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q j orthCol1).1) =
      fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).Q j orthCol0).1 := by
    funext y
    simp only [orthCol0, orthCol1, dysonStepRectSupermatrix_def, dysonRectSupermatrix_def,
      dysonOddRightBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.of_apply, Equiv.symm_apply_apply, Submodule.coe_neg,
      superStar_neg_elem, superStar_grassmannGen, neg_neg]
  rw [heq, col_orth_Q0]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by rw [col_orth_P_star_eq]

theorem col_orth_R (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma1 * d))
    (k : Fin (DysonIndex.orthogonal.gamma2 * DysonIndex.orthogonal.gamma1))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R i k).1) u =
      orthColCoeff k • ((dysonStepRectSupermatrix .orthogonal K₀ c d u).S i orthCol1).1 := by
  cases hsi : (orthRowSplit d).symm i with
  | inl n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R i k).1) =
        fun _ ↦ (-1 : ℂ) • grassmannConjGen _
          (rightChiIdx .orthogonal K₀ c d (Fin.cast (by simp) k) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
        DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, Submodule.coe_neg, neg_one_smul, hsi]
    rw [heq, (parisiSourlasOp .orthogonal K₀ c d).apply_smul_const _ (grassmannDiffAt_const _ u),
      psOp_orth_chiConj]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [orthColCoeff, orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fin.val_cast, hsi, Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    split_ifs <;> ring
  | inr n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R i k).1) =
        fun _ ↦ grassmannGen _ (rightChiIdx .orthogonal K₀ c d (Fin.cast (by simp) k) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
        DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, hsi]
    rw [heq, psOp_orth_chi]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [orthColCoeff, orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fin.val_cast, hsi, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]

theorem col_orth_R_star (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma1 * d))
    (k : Fin (DysonIndex.orthogonal.gamma2 * DysonIndex.orthogonal.gamma1))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R j k).1) u =
      orthColCoeff k •
        superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d u).S j orthCol0).1 := by
  cases hsj : (orthRowSplit d).symm j with
  | inl n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inl n at hsj
    have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R j k).1) =
        fun _ ↦ grassmannGen _ (rightChiIdx .orthogonal K₀ c d (Fin.cast (by simp) k) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
        DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, hsj, Submodule.coe_neg,
        superStar_neg_elem, superStar_grassmannConjGen, neg_neg]
    rw [heq, psOp_orth_chi]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [orthColCoeff, orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fin.val_cast, hsj, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply,
      Complex.star_def, Complex.conj_conj]
  | inr n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inr n at hsj
    have heq : (fun y ↦ superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).R j k).1) =
        fun _ ↦ grassmannConjGen _
          (rightChiIdx .orthogonal K₀ c d (Fin.cast (by simp) k) n) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
        DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.of_apply, finCongr_symm, finCongr_apply, hsj, superStar_grassmannGen]
    rw [heq, psOp_orth_chiConj]
    simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
      coe_evenOfScalar, superStar_algebraMap_grassmann, ← algebraMap_mul_eq_smul, ← map_mul]
    congr 1
    simp only [orthColCoeff, orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val,
      ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Fin.val_cast, hsj, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.of_apply,
      Complex.star_def, map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    split_ifs <;> ring

theorem col_orth_S0 (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma1 * d))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol0).1) u =
      ∑ k, orthColCoeff k • ((dysonStepRectSupermatrix .orthogonal K₀ c d u).R i k).1 := by
  cases hsi : (orthRowSplit d).symm i with
  | inl n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            (-Complex.I) * (y.2 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi,
        Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply, Complex.star_def, map_add,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq, apply_complexLinComb _ 1 (-Complex.I)
        (diffAt_stepY .orthogonal c d _ _ _ u)
        (diffAt_stepY .orthogonal c d _ _ _ u),
      psOp_orth_y, psOp_orth_y]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : -(1 / 2 : ℂ) + (-Complex.I) * -(Complex.I / 2) = -1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, neg_one_smul, neg_add, sum_fin_eq_two (by simp)]
    simp only [orthColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsi,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Submodule.coe_neg, smul_neg]
    rfl
  | inr n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((-1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            (-Complex.I) * (y.2 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.of_apply]
      ring
    rw [heq, apply_complexLinComb _ (-1) (-Complex.I)
        (diffAt_stepY .orthogonal c d _ _ _ u)
        (diffAt_stepY .orthogonal c d _ _ _ u),
      psOp_orth_y, psOp_orth_y]
    simp only [smul_smul, ← add_smul]
    have h1 : (-1 : ℂ) * -(1 / 2) + (-Complex.I) * (Complex.I / 2) = 1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, one_smul, sum_fin_eq_two (by simp)]
    simp only [orthColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsi,
      Matrix.of_apply, finCongr_symm, finCongr_apply]
    rfl

private lemma psOp_orth_y23_sub_I_zero (K₀ c d : ℕ) (n : Fin d)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
          (-Complex.I) * (y.2 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ))) u = 0 := by
  rw [apply_complexLinComb _ 1 (-Complex.I)
      (diffAt_stepY .orthogonal c d _ _ _ u)
      (diffAt_stepY .orthogonal c d _ _ _ u),
    psOp_orth_y, psOp_orth_y]
  simp only [smul_smul, one_mul, ← add_smul]
  convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

private lemma psOp_orth_y01_add_I_zero (K₀ c d : ℕ) (n : Fin d)
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ algebraMap ℂ _
        ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
          Complex.I * (y.2 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ))) u = 0 := by
  rw [apply_complexLinComb _ 1 Complex.I
      (diffAt_stepY .orthogonal c d _ _ _ u)
      (diffAt_stepY .orthogonal c d _ _ _ u),
    psOp_orth_y, psOp_orth_y]
  simp only [smul_smul, one_mul, ← add_smul]
  convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

theorem col_orth_S1 (K₀ c d : ℕ) (i : Fin (DysonIndex.orthogonal.gamma1 * d))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol1).1) u = 0 := by
  cases hsi : (orthRowSplit d).symm i with
  | inl n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inl n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            (-Complex.I) * (y.2 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi,
        Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply, Complex.star_def, map_add,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq]; exact psOp_orth_y23_sub_I_zero K₀ c d n u
  | inr n =>
    change ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm i =
        Sum.inr n at hsi
    have heq : (fun y ↦ ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S i orthCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            Complex.I * (y.2 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar]
      congr 1
      simp only [orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsi,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, one_mul]
    rw [heq]; exact psOp_orth_y01_add_I_zero K₀ c d n u

theorem col_orth_S_star0 (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma1 * d))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol0).1) u =
      0 := by
  let ed : Fin d ⊕ Fin d ≃ Fin (DysonIndex.orthogonal.gamma1 * d) :=
    (dysonSplitEquiv d).trans (finCongr (by simp))
  cases hj : ed.symm j with
  | inl n =>
    have hsj : ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inl n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            Complex.I * (y.2 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj,
        Matrix.fromBlocks_apply₁₁, Matrix.map_apply, Matrix.of_apply, Complex.star_def,
        Complex.conj_conj, one_mul]
    rw [heq]; exact psOp_orth_y01_add_I_zero K₀ c d n u
  | inr n =>
    have hsj : ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inr n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol0).1) =
        fun y ↦ algebraMap ℂ _
          ((-1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            Complex.I * (y.2 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [orthCol0, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj,
        Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.of_apply, Complex.star_def,
        map_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq, apply_complexLinComb _ (-1) Complex.I
        (diffAt_stepY .orthogonal c d _ _ _ u)
        (diffAt_stepY .orthogonal c d _ _ _ u),
      psOp_orth_y, psOp_orth_y]
    simp only [smul_smul, ← add_smul]
    convert zero_smul ℂ _; ring_nf; rw [Complex.I_sq]; ring

theorem col_orth_S_star1 (K₀ c d : ℕ) (j : Fin (DysonIndex.orthogonal.gamma1 * d))
    (u : DysonStepBosonCoord .orthogonal c d) :
    (parisiSourlasOp .orthogonal K₀ c d).apply
      (fun y ↦ superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol1).1) u =
      -∑ k, orthColCoeff k •
        superStar ((dysonStepRectSupermatrix .orthogonal K₀ c d u).R j k).1 := by
  let ed : Fin d ⊕ Fin d ≃ Fin (DysonIndex.orthogonal.gamma1 * d) :=
    (dysonSplitEquiv d).trans (finCongr (by simp))
  cases hj : ed.symm j with
  | inl n =>
    have hsj : ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inl n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨2, by simp⟩ : ℂ) +
            Complex.I * (y.2 ⟨0, by simp⟩ n ⟨3, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj,
        Matrix.fromBlocks_apply₁₂, Matrix.map_apply, Matrix.of_apply, Complex.star_def,
        Complex.conj_conj, one_mul]
    rw [heq, apply_complexLinComb _ 1 Complex.I
        (diffAt_stepY .orthogonal c d _ _ _ u)
        (diffAt_stepY .orthogonal c d _ _ _ u),
      psOp_orth_y, psOp_orth_y]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : -(1 / 2 : ℂ) + Complex.I * (Complex.I / 2) = -1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, neg_one_smul, sum_fin_eq_two (by simp)]
    simp only [orthColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsj,
      Matrix.of_apply, finCongr_symm, finCongr_apply, Submodule.coe_neg,
      superStar_neg_elem, superStar_grassmannConjGen, neg_neg]
    rfl
  | inr n =>
    have hsj : ((dysonSplitEquiv d).trans (finCongr (by simp [DysonIndex.gamma1_def]))).symm j =
        Sum.inr n := hj
    have heq : (fun y ↦ superStar
          ((dysonStepRectSupermatrix .orthogonal K₀ c d y).S j orthCol1).1) =
        fun y ↦ algebraMap ℂ _
          ((1 : ℂ) * (y.2 ⟨0, by simp⟩ n ⟨0, by simp⟩ : ℂ) +
            (-Complex.I) * (y.2 ⟨0, by simp⟩ n ⟨1, by simp⟩ : ℂ)) := by
      funext y
      simp only [dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, Matrix.map_apply,
        coe_evenOfScalar, superStar_algebraMap_grassmann]
      congr 1
      simp only [orthCol1, dysonFermionicRectBlock_def, DysonIndex.orthogonal_val, ↓reduceDIte,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, hsj,
        Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Complex.star_def, map_add, map_mul,
        Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [heq, apply_complexLinComb _ 1 (-Complex.I)
        (diffAt_stepY .orthogonal c d _ _ _ u)
        (diffAt_stepY .orthogonal c d _ _ _ u),
      psOp_orth_y, psOp_orth_y]
    simp only [smul_smul, one_mul, ← add_smul]
    have h1 : -(1 / 2 : ℂ) + (-Complex.I) * -(Complex.I / 2) = -1 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [h1, neg_one_smul, sum_fin_eq_two (by simp)]
    simp only [orthColCoeff, ↓reduceIte, one_ne_zero, one_smul,
      dysonStepRectSupermatrix_def, dysonRectSupermatrix_def, dysonOddLeftBlock_def,
      DysonIndex.orthogonal_val, ↓reduceDIte, Matrix.reindex_apply, Matrix.submatrix_apply, hsj,
      Matrix.of_apply, finCongr_symm, finCongr_apply, superStar_grassmannGen]
    rfl

end PaperLib.ProbabilityTheory

end
