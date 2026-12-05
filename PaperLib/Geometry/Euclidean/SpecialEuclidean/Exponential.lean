/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lie.SpecialEuclidean.LieAlgebra
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Geometry.Lie.Adjoint.BanachDexp.Derivative
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal

/-!
# Matrix Exponential, Body and Spatial Twists, Moving-Frame Derivatives, and `dexp`

Under standard Lean axioms, this module develops the real Lie-group exponential map, body-fixed and
spatial twists along differentiable rigid trajectories, Euler's moving-frame screw derivative, and
the left- and right-trivialized exponential differentials $\mathrm{dexp}_{-\mathbf{X}}$ and
$\mathrm{dexp}_{\mathbf{X}}$ on $\mathrm{SE}(3, \mathbb{R})$ and $\mathfrak{se}(3, \mathbb{R})$.

## Main definitions

- `PaperLib.EuclideanGeometry.Screw.instNormedAddCommGroupReal`,
  `PaperLib.EuclideanGeometry.Screw.instNormedSpaceReal`,
  `PaperLib.EuclideanGeometry.Screw.toVecLinearIsometryEquiv`,
  `PaperLib.EuclideanGeometry.Screw.toVecCLE`: canonical Banach norm and continuous
  $\mathbb{R}$-linear equivalence `Screw ℝ ≃L[ℝ] (ScrewIdx → ℝ)`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp`: the exponential map
  $\exp_{\mathrm{SE}(3)} : \mathfrak{se}(3, \mathbb{R}) \to \mathrm{SE}(3, \mathbb{R})$.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.skewVee`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.DifferentiableAtSE3`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.bodyTwist`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.spatialTwist`: body-fixed and spatial twists of
  differentiable rigid motions.
- `PaperLib.EuclideanGeometry.Screw.dexpNegMatrix`,
  `PaperLib.EuclideanGeometry.Screw.dexpMatrix`,
  `PaperLib.EuclideanGeometry.Screw.dexpNeg`,
  `PaperLib.EuclideanGeometry.Screw.dexp`: left- and right-trivialized differentials of
  $\exp_{\mathrm{SE}(3)}$.

## Main results

- `PaperLib.EuclideanGeometry.SpecialEuclidean.toHomMatrix_se3Exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp_trans_eq_integral`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.se3Exp_add_smul`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.conj_se3Exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.AdMatrix_se3Exp`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.inv_toHomMatrix_mul_deriv`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.deriv_mul_inv_toHomMatrix`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.spatialTwist_eq_adjoint_bodyTwist`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.bodyTwist_mul`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.spatialTwist_mul`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.bodyTwist_mul_se3Exp_smul`.
- `PaperLib.EuclideanGeometry.SpecialEuclidean.deriv_AdMatrix`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.deriv_AdMatrix_inv`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.adjoint_inv_deriv_adjoint`.
- `PaperLib.EuclideanGeometry.Screw.dexp_eq_adjoint_dexpNeg`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.bodyTwist_se3Exp`,
  `PaperLib.EuclideanGeometry.SpecialEuclidean.spatialTwist_se3Exp`.

## References

- R. M. Murray, Z. Li, and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*,
  CRC Press, 1994, Ch. 2--3.
- J. M. Selig, *Geometric Fundamentals of Robotics*, 2nd ed., Monographs in Computer Science,
  Springer, New York, 2005 (`doi:10.1007/b138859`).
- J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics, vol. 218,
  Springer, New York, 2012 (`doi:10.1007/978-1-4419-9982-5`).
-/

public section

noncomputable section

open Matrix NormedSpace MeasureTheory EuclideanGeometry
open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.EuclideanGeometry

/-! ### Normed Space Structure on Real Screws and Entrywise Matrix Calculus -/

namespace Screw

open _root_.EuclideanGeometry.Screw

/-- Normed additive group structure on `Screw ℝ` induced isometrically from `ScrewIdx → ℝ`. -/
instance instNormedAddCommGroupReal : NormedAddCommGroup (Screw ℝ) :=
  NormedAddCommGroup.induced (Screw ℝ) (ScrewIdx → ℝ) (toVecLinearEquiv ℝ)
    (toVecLinearEquiv ℝ).injective

/-- Real normed vector space structure on `Screw ℝ`. -/
instance instNormedSpaceReal : NormedSpace ℝ (Screw ℝ) :=
  NormedSpace.induced ℝ (Screw ℝ) (ScrewIdx → ℝ) (toVecLinearEquiv ℝ)

@[simp, grind =]
lemma norm_toVec (X : Screw ℝ) : ‖X.toVec‖ = ‖X‖ :=
  rfl

/-- Isometric linear equivalence between `Screw ℝ` and `ScrewIdx → ℝ`. -/
def toVecLinearIsometryEquiv : Screw ℝ ≃ₗᵢ[ℝ] (ScrewIdx → ℝ) :=
  { toVecLinearEquiv ℝ with
    norm_map' := fun _ ↦ rfl }

/-- Continuous $\mathbb{R}$-linear equivalence between `Screw ℝ` and `ScrewIdx → ℝ`. -/
def toVecCLE : Screw ℝ ≃L[ℝ] (ScrewIdx → ℝ) :=
  toVecLinearIsometryEquiv.toContinuousLinearEquiv

@[simp, grind =]
lemma toVecCLE_apply (X : Screw ℝ) : toVecCLE X = X.toVec := by
  rfl

@[simp, grind =]
lemma toVecCLE_symm_apply (x : ScrewIdx → ℝ) : toVecCLE.symm x = ofVec x := by
  rfl

instance instFiniteDimensionalReal : FiniteDimensional ℝ (Screw ℝ) :=
  Module.Finite.equiv (toVecLinearEquiv ℝ).symm

instance instCompleteSpaceReal : CompleteSpace (Screw ℝ) :=
  FiniteDimensional.completeSpace ℝ (Screw ℝ)

/-- Continuous linear angular projection `X ↦ X.ang`. -/
def angCLM : Screw ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := ang
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Continuous linear translational projection `X ↦ X.lin`. -/
def linCLM : Screw ℝ →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := lin
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] lemma angCLM_apply (X : Screw ℝ) : angCLM X = X.ang := by rfl

@[simp, grind =] lemma linCLM_apply (X : Screw ℝ) : linCLM X = X.lin := by rfl

lemma hasDerivAt_iff_ang_lin {X : ℝ → Screw ℝ} {X' : Screw ℝ} {t : ℝ} :
    HasDerivAt X X' t ↔
      HasDerivAt (fun s ↦ (X s).ang) X'.ang t ∧
      HasDerivAt (fun s ↦ (X s).lin) X'.lin t := by
  constructor
  · intro h
    exact ⟨angCLM.hasFDerivAt.comp_hasDerivAt t h, linCLM.hasFDerivAt.comp_hasDerivAt t h⟩
  · rintro ⟨ha, hl⟩
    let ofAngCLM : (Fin 3 → ℝ) →L[ℝ] Screw ℝ := (ofAng ℝ).toContinuousLinearMap
    let ofLinCLM : (Fin 3 → ℝ) →L[ℝ] Screw ℝ := (ofLin ℝ).toContinuousLinearMap
    have hsum := (ofAngCLM.hasFDerivAt.comp_hasDerivAt t ha).fun_add
      (ofLinCLM.hasFDerivAt.comp_hasDerivAt t hl)
    simpa [ofAngCLM, ofLinCLM, ofAng_add_ofLin] using hsum

lemma differentiableAt_iff_ang_lin {X : ℝ → Screw ℝ} {t : ℝ} :
    DifferentiableAt ℝ X t ↔
      DifferentiableAt ℝ (fun s ↦ (X s).ang) t ∧
      DifferentiableAt ℝ (fun s ↦ (X s).lin) t := by
  constructor
  · intro h
    exact ⟨(hasDerivAt_iff_ang_lin.mp h.hasDerivAt).1.differentiableAt,
      (hasDerivAt_iff_ang_lin.mp h.hasDerivAt).2.differentiableAt⟩
  · rintro ⟨ha, hl⟩
    exact (hasDerivAt_iff_ang_lin
      (X' := ⟨deriv (fun s ↦ (X s).ang) t, deriv (fun s ↦ (X s).lin) t⟩).mpr
      ⟨ha.hasDerivAt, hl.hasDerivAt⟩).differentiableAt

lemma deriv_ang {X : ℝ → Screw ℝ} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    (deriv X t).ang = deriv (fun s ↦ (X s).ang) t :=
  (hasDerivAt_iff_ang_lin.mp hX.hasDerivAt).1.deriv.symm

lemma deriv_lin {X : ℝ → Screw ℝ} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    (deriv X t).lin = deriv (fun s ↦ (X s).lin) t :=
  (hasDerivAt_iff_ang_lin.mp hX.hasDerivAt).2.deriv.symm

lemma hasDerivAt_toVec {X : ℝ → Screw ℝ} {X' : Screw ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s).toVec) X'.toVec t :=
  toVecCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hX

lemma deriv_toVec {X : ℝ → Screw ℝ} {t : ℝ} (hX : DifferentiableAt ℝ X t) :
    (deriv X t).toVec = deriv (fun s ↦ (X s).toVec) t :=
  (hasDerivAt_toVec hX.hasDerivAt).deriv.symm

end Screw

/-! ### Entrywise Differentiation Helpers for Finite Real Matrices and Vectors -/

namespace SpecialEuclidean

open _root_.EuclideanGeometry.SpecialEuclidean

section MatrixCalc

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- Continuous linear map reading entry `(i, j)` of a finite real matrix. -/
def matrixEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp, grind =]
lemma matrixEntryCLM_apply {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n)
    (M : Matrix m n ℝ) : matrixEntryCLM i j M = M i j := by
  rfl

/-- Continuous linear map placing a scalar at entry `(i, j)` of a finite real matrix. -/
def matrixSingleCLM {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) : ℝ →L[ℝ] Matrix m n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ Matrix.single i j c
      map_add' := fun a b ↦ by
        ext r s
        by_cases h : i = r ∧ j = s <;> simp [Matrix.single, h]
      map_smul' := fun a b ↦ by
        ext r s
        by_cases h : i = r ∧ j = s <;> simp [Matrix.single, h] }

@[simp, grind =]
lemma matrixSingleCLM_apply {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (i : m) (j : n) (c : ℝ) : matrixSingleCLM i j c = Matrix.single i j c := by
  rfl

lemma hasDerivAt_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} :
    HasDerivAt M M' t ↔ ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  constructor
  · intro h i j
    exact (matrixEntryCLM i j).hasFDerivAt.comp_hasDerivAt t h
  · classical
    intro h
    have hsum : HasDerivAt
        (fun s ↦ ∑ i : m, ∑ j : n, matrixSingleCLM i j (M s i j))
        (∑ i : m, ∑ j : n, matrixSingleCLM i j (M' i j)) t :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (matrixSingleCLM i j).hasFDerivAt.comp_hasDerivAt t (h i j)
    have hfn : (fun s ↦ ∑ i : m, ∑ j : n, matrixSingleCLM i j (M s i j)) = M := by
      ext s r c
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    have hval : (∑ i : m, ∑ j : n, matrixSingleCLM i j (M' i j)) = M' := by
      ext r c
      simp [Matrix.sum_apply, Matrix.single, ite_and]
    rwa [hfn, hval] at hsum

lemma differentiableAt_matrix_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {t : ℝ} :
    DifferentiableAt ℝ M t ↔ ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t := by
  constructor
  · intro h i j
    exact ((hasDerivAt_matrix_iff.mp h.hasDerivAt) i j).differentiableAt
  · intro h
    exact (hasDerivAt_matrix_iff.mpr fun i j ↦ (h i j).hasDerivAt).differentiableAt

lemma deriv_matrix_apply {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {t : ℝ} (hM : DifferentiableAt ℝ M t) (i : m) (j : n) :
    deriv M t i j = deriv (fun s ↦ M s i j) t :=
  ((hasDerivAt_matrix_iff.mp hM.hasDerivAt) i j).deriv.symm

lemma hasDerivAt_transpose {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ} (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t := by
  rw [hasDerivAt_matrix_iff]
  intro i j
  simpa using (hasDerivAt_matrix_iff.mp hM) j i

lemma deriv_transpose {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {t : ℝ} (hM : DifferentiableAt ℝ M t) :
    deriv (fun s ↦ (M s)ᵀ) t = (deriv M t)ᵀ :=
  (hasDerivAt_transpose hM.hasDerivAt).deriv

lemma hasDerivAt_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {v : ℝ → (n → ℝ)} {v' : n → ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ M s *ᵥ v s) (M' *ᵥ v t + M t *ᵥ v') t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, M s i j * v s j)
      (∑ j : n, (M' i j * v t j + M t i j * v' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_matrix_iff.mp hM) i j).fun_mul
      ((hasDerivAt_pi.mp hv) j)
  simpa [Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using hsum

lemma differentiableAt_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {v : ℝ → (n → ℝ)} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (fun s ↦ M s *ᵥ v s) t :=
  (hasDerivAt_mulVec hM.hasDerivAt hv.hasDerivAt).differentiableAt

lemma deriv_mulVec {m n : Type*} [Fintype m] [Fintype n]
    {M : ℝ → Matrix m n ℝ} {v : ℝ → (n → ℝ)} {t : ℝ}
    (hM : DifferentiableAt ℝ M t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ M s *ᵥ v s) t = deriv M t *ᵥ v t + M t *ᵥ deriv v t :=
  (hasDerivAt_mulVec hM.hasDerivAt hv.hasDerivAt).deriv

lemma hasDerivAt_dotProduct {n : Type*} [Fintype n]
    {u v : ℝ → (n → ℝ)} {u' v' : n → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ v s) (u' ⬝ᵥ v t + u t ⬝ᵥ v') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ j : n, u s j * v s j)
      (∑ j : n, (u' j * v t j + u t j * v' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ ((hasDerivAt_pi.mp hu) j).fun_mul
      ((hasDerivAt_pi.mp hv) j)
  simpa [dotProduct, Finset.sum_add_distrib] using hsum

lemma differentiableAt_dotProduct {n : Type*} [Fintype n]
    {u v : ℝ → (n → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (fun s ↦ u s ⬝ᵥ v s) t :=
  (hasDerivAt_dotProduct hu.hasDerivAt hv.hasDerivAt).differentiableAt

lemma deriv_dotProduct {n : Type*} [Fintype n]
    {u v : ℝ → (n → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ u s ⬝ᵥ v s) t = deriv u t ⬝ᵥ v t + u t ⬝ᵥ deriv v t :=
  (hasDerivAt_dotProduct hu.hasDerivAt hv.hasDerivAt).deriv

lemma hasDerivAt_cross {u v : ℝ → (Fin 3 → ℝ)} {u' v' : Fin 3 → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ u s ⨯₃ v s) (u' ⨯₃ v t + u t ⨯₃ v') t := by
  let crossCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (TauCeti.crossProductMatrix ℝ).toContinuousLinearMap
  have hM : HasDerivAt (fun s ↦ crossCLM (u s)) (crossCLM u') t :=
    crossCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hmv := hasDerivAt_mulVec hM hv
  simpa [crossCLM, TauCeti.crossProductMatrix_mulVec] using hmv

lemma differentiableAt_cross {u v : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    DifferentiableAt ℝ (fun s ↦ u s ⨯₃ v s) t :=
  (hasDerivAt_cross hu.hasDerivAt hv.hasDerivAt).differentiableAt

lemma deriv_cross {u v : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ u s ⨯₃ v s) t = deriv u t ⨯₃ v t + u t ⨯₃ deriv v t :=
  (hasDerivAt_cross hu.hasDerivAt hv.hasDerivAt).deriv

end MatrixCalc

/-! ### Real Exponential Map on $\mathfrak{se}(3, \mathbb{R})$ -/

section ExponentialMap

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Cross-product matrices belong to $\mathfrak{so}(3, \mathbb{R})$. -/
lemma crossProductMatrix_mem_so (ω : Fin 3 → ℝ) :
    TauCeti.crossProductMatrix ℝ ω ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ := by
  rw [LieAlgebra.Orthogonal.mem_so]
  exact TauCeti.transpose_crossProductMatrix ω

/-- Power formula for homogeneous hat matrices for $k \ge 1$:
$\widehat{\mathbf{X}}^{n + 1} = \begin{psmallmatrix}
\widetilde{\boldsymbol{\omega}}^{n + 1} & \widetilde{\boldsymbol{\omega}}^n \mathbf{v} \\
\mathbf{0}^T & 0 \end{psmallmatrix}$. -/
lemma hatMatrix_pow_succ (X : Screw ℝ) (n : ℕ) :
    (Screw.hatMatrix ℝ X) ^ (n + 1) =
      Matrix.fromBlocks ((TauCeti.crossProductMatrix ℝ X.ang) ^ (n + 1))
        (colUnit (((TauCeti.crossProductMatrix ℝ X.ang) ^ n) *ᵥ X.lin)) 0 0 := by
  induction n with
  | zero =>
    simp [Screw.hatMatrix_apply_def]
  | succ m ih =>
    rw [pow_succ (Screw.hatMatrix ℝ X) (m + 1), ih, Screw.hatMatrix_apply_def,
      Matrix.fromBlocks_multiply]
    simp [pow_succ, mul_colUnit]

/-- Screw exponential map $\exp_{\mathrm{SE}(3)} : \mathfrak{se}(3, \mathbb{R}) \to
\mathrm{SE}(3, \mathbb{R})$. -/
def se3Exp (X : Screw ℝ) : SpecialEuclidean ℝ where
  rot := ⟨exp (TauCeti.crossProductMatrix ℝ X.ang),
    Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (crossProductMatrix_mem_so X.ang)⟩
  trans := (oneSubExpNegDivSelf ℝ (-TauCeti.crossProductMatrix ℝ X.ang)) *ᵥ X.lin

@[simp, grind =]
lemma se3Exp_rotMat (X : Screw ℝ) :
    (se3Exp X).rotMat = exp (TauCeti.crossProductMatrix ℝ X.ang) := by
  rfl

lemma se3Exp_trans (X : Screw ℝ) :
    (se3Exp X).trans =
      (oneSubExpNegDivSelf ℝ (-TauCeti.crossProductMatrix ℝ X.ang)) *ᵥ X.lin := by
  rfl

/-- Integral representation of the translational component of $\exp_{\mathrm{SE}(3)}(\mathbf{X})$:
$\bigl(\int_0^1 \exp(s\widetilde{\boldsymbol{\omega}})\,ds\bigr)\mathbf{v}$. -/
theorem se3Exp_trans_eq_integral (X : Screw ℝ) :
    (se3Exp X).trans =
      (∫ s in (0 : ℝ)..1, exp (s • TauCeti.crossProductMatrix ℝ X.ang)) *ᵥ X.lin := by
  rw [se3Exp_trans, oneSubExpNegDivSelf_eq_integral_exp, neg_neg]

@[simp, grind =]
lemma se3Exp_zero : se3Exp 0 = 1 := by
  refine ext_rotMat ?_ ?_
  · simp [se3Exp_rotMat]
  · simp [se3Exp_trans]

/-- Homogeneous exponential identity:
$\Phi_{\mathrm{hom}}(\exp_{\mathrm{SE}(3)}(\mathbf{X})) = \exp(\widehat{\mathbf{X}})$. -/
theorem toHomMatrix_se3Exp (X : Screw ℝ) :
    (se3Exp X).toHomMatrix = exp (Screw.hatMatrix ℝ X) := by
  set W := TauCeti.crossProductMatrix ℝ X.ang
  have hsumH : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ k) := by
    simpa [expSeries_apply_eq] using (expSeries_hasSum_exp (𝕂 := ℝ) (Screw.hatMatrix ℝ X)).summable
  ext idx₁ idx₂
  have hentry :
      exp (Screw.hatMatrix ℝ X) idx₁ idx₂ =
        ∑' k : ℕ, ((k.factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ k) idx₁ idx₂ := by
    rw [exp_eq_tsum ℝ]
    exact (matrixEntryCLM idx₁ idx₂).map_tsum hsumH
  rw [hentry]
  cases idx₁ with
  | inl i =>
    cases idx₂ with
    | inl j =>
      have hsumW : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • W ^ k) := by
        simpa [expSeries_apply_eq] using (expSeries_hasSum_exp (𝕂 := ℝ) W).summable
      have hW : exp W i j = ∑' k : ℕ, ((k.factorial⁻¹ : ℝ) • W ^ k) i j := by
        rw [exp_eq_tsum ℝ]
        exact (matrixEntryCLM i j).map_tsum hsumW
      rw [toHomMatrix_def, Matrix.fromBlocks_apply₁₁, se3Exp_rotMat,
        ← show W = TauCeti.crossProductMatrix ℝ X.ang from rfl, hW]
      refine tsum_congr (α := ℝ) fun k ↦ ?_
      cases k with
      | zero => simp [Matrix.one_apply]
      | succ n => simp [hatMatrix_pow_succ, W]
    | inr u =>
      cases u
      have hsumE :
          Summable (fun k : ℕ ↦
            (((k.factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ k) (Sum.inl i) (Sum.inr ()))) :=
        hsumH.mapL (matrixEntryCLM (Sum.inl i) (Sum.inr ()))
      rw [hsumE.tsum_eq_zero_add]
      have h0 : (((0 : ℕ).factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ 0)
          (Sum.inl i) (Sum.inr ()) = 0 := by
        simp
      rw [h0, zero_add]
      let hmulCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap
          { toFun := fun M ↦ (M *ᵥ X.lin) i
            map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
            map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec] }
      have hsumQ := summable_oneSubExpNegDivSelf (𝕂 := ℝ) (-W)
      simp only [toHomMatrix_def, Matrix.fromBlocks_apply₁₂, colUnit_apply, se3Exp_trans,
        oneSubExpNegDivSelf_eq_tsum, neg_neg]
      rw [show ((∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • W ^ n) *ᵥ X.lin) i =
          hmulCLM (∑' n : ℕ, ((n + 1).factorial⁻¹ : ℝ) • W ^ n) from rfl,
        hmulCLM.map_tsum (by simpa [neg_neg] using hsumQ)]
      refine tsum_congr (α := ℝ) fun n ↦ ?_
      simp [hmulCLM, hatMatrix_pow_succ, W]
  | inr u =>
    cases u
    cases idx₂ with
    | inl j =>
      simp only [toHomMatrix_def, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      symm
      convert tsum_zero with k
      cases k with
      | zero => simp
      | succ n => simp [hatMatrix_pow_succ]
    | inr v =>
      cases v
      have hsumE :
          Summable (fun k : ℕ ↦
            (((k.factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ k) (Sum.inr ()) (Sum.inr ()))) :=
        hsumH.mapL (matrixEntryCLM (Sum.inr ()) (Sum.inr ()))
      rw [hsumE.tsum_eq_zero_add]
      simp only [toHomMatrix_def, Matrix.fromBlocks_apply₂₂, Matrix.one_apply_eq,
        Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
      have htail : (∑' n : ℕ,
          ((((n + 1).factorial⁻¹ : ℝ) • (Screw.hatMatrix ℝ X) ^ (n + 1))
            (Sum.inr ()) (Sum.inr ()))) = 0 := by
        convert tsum_zero with n
        simp [hatMatrix_pow_succ]
      rw [htail, add_zero]

/-- One-parameter subgroup property of $\exp_{\mathrm{SE}(3)}$:
$\exp_{\mathrm{SE}(3)}((s + t)\mathbf{X}) =
\exp_{\mathrm{SE}(3)}(s\mathbf{X})\exp_{\mathrm{SE}(3)}(t\mathbf{X})$. -/
theorem se3Exp_add_smul (s t : ℝ) (X : Screw ℝ) :
    se3Exp ((s + t) • X) = se3Exp (s • X) * se3Exp (t • X) := by
  apply toHomMatrix_injective
  rw [toHomMatrix_mul, toHomMatrix_se3Exp, toHomMatrix_se3Exp, toHomMatrix_se3Exp,
    add_smul, map_add]
  have hcomm : Commute (Screw.hatMatrix ℝ (s • X)) (Screw.hatMatrix ℝ (t • X)) := by
    rw [map_smul, map_smul]
    exact (Commute.refl (Screw.hatMatrix ℝ X)).smul_left s |>.smul_right t
  exact Matrix.exp_add_of_commute _ _ hcomm

@[simp, grind =]
theorem se3Exp_neg (X : Screw ℝ) : se3Exp (-X) = (se3Exp X)⁻¹ := by
  apply mul_left_cancel (a := se3Exp X)
  have h := se3Exp_add_smul 1 (-1) X
  simpa using h.symm.trans (by simp)

/-- Conjugation naturality $C\exp_{\mathrm{SE}(3)}(\mathbf{X})C^{-1} =
\exp_{\mathrm{SE}(3)}(\mathrm{Ad}_C \mathbf{X})$. -/
theorem conj_se3Exp (C : SpecialEuclidean ℝ) (X : Screw ℝ) :
    C * se3Exp X * C⁻¹ = se3Exp (C.adjoint X) := by
  apply toHomMatrix_injective
  rw [toHomMatrix_mul, toHomMatrix_mul, toHomMatrix_se3Exp, toHomMatrix_se3Exp,
    ← toHomMatrix_mul_hatMatrix_mul_inv]
  let u : (Matrix HomIdx HomIdx ℝ)ˣ :=
    ⟨C.toHomMatrix, C⁻¹.toHomMatrix, C.toHomMatrix_mul_inv, C.toHomMatrix_inv_mul⟩
  exact (Matrix.exp_units_conj u (Screw.hatMatrix ℝ X)).symm

/-- Continuous linear map embedding `ScrewIdx → ℝ` into $4 \times 4$ homogeneous matrices via
`Screw.hatMatrix ℝ ∘ Screw.ofVec`. -/
def vecToHatCLM : (Screw.ScrewIdx → ℝ) →L[ℝ] Matrix HomIdx HomIdx ℝ :=
  LinearMap.toContinuousLinearMap
    ((Screw.hatMatrix ℝ).comp (Screw.toVecLinearEquiv ℝ).symm.toLinearMap)

@[simp, grind =]
lemma vecToHatCLM_apply (x : Screw.ScrewIdx → ℝ) :
    vecToHatCLM x = Screw.hatMatrix ℝ (Screw.ofVec x) := by
  rfl

/-- Iterated action of `adMatrix X` intertwines with iterated homogeneous matrix commutator. -/
lemma vecToHatCLM_adMatrix_pow_mulVec (X Y : Screw ℝ) (k : ℕ) :
    vecToHatCLM (((Screw.adMatrix ℝ X) ^ k) *ᵥ Y.toVec) =
      ((TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) ^ k) (Screw.hatMatrix ℝ Y) := by
  induction k with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec]
    change vecToHatCLM (Screw.adMatrix ℝ X *ᵥ ((Screw.adMatrix ℝ X) ^ n *ᵥ Y.toVec)) =
      (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X))
        (((TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) ^ n) (Screw.hatMatrix ℝ Y))
    rw [← ih]
    set Z := Screw.ofVec (((Screw.adMatrix ℝ X) ^ n) *ᵥ Y.toVec)
    have hZ : ((Screw.adMatrix ℝ X) ^ n) *ᵥ Y.toVec = Z.toVec := (Screw.toVec_ofVec _).symm
    rw [hZ, ← Screw.toVec_lie, vecToHatCLM_apply, Screw.ofVec_toVec, vecToHatCLM_apply,
      Screw.ofVec_toVec, TauCeti.Lie.continuousCommutator_apply, Screw.hatMatrix_lie]

/-- Fundamental Lie-group / Lie-algebra adjoint exponential identity:
$\mathbf{Ad}_{\exp_{\mathrm{SE}(3)}(\mathbf{X})} = \exp(\mathbf{ad}_{\mathbf{X}})$. -/
theorem AdMatrix_se3Exp (X : Screw ℝ) :
    (se3Exp X).AdMatrix = exp (Screw.adMatrix ℝ X) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y ↦ ?_)
  set Y := Screw.ofVec y
  have hy : y = Y.toVec := (Screw.toVec_ofVec y).symm
  rw [hy, Matrix.toLin'_apply, Matrix.toLin'_apply, ← toVec_adjoint,
    ← Screw.toVec_ofVec (exp (Screw.adMatrix ℝ X) *ᵥ Y.toVec)]
  congr 1
  apply Screw.hatMatrix_injective (R := ℝ)
  rw [← toHomMatrix_mul_hatMatrix_mul_inv, toHomMatrix_se3Exp, ← se3Exp_neg,
    toHomMatrix_se3Exp, map_neg, ← TauCeti.Lie.exp_continuousCommutator_apply]
  let hmulCLM : Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ →L[ℝ] (Screw.ScrewIdx → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ Y.toVec
        map_add' := fun A B ↦ Matrix.add_mulVec A B Y.toVec
        map_smul' := fun c A ↦ Matrix.smul_mulVec c A Y.toVec }
  have hsumAd : Summable (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • (Screw.adMatrix ℝ X) ^ k) := by
    simpa [expSeries_apply_eq] using
      (expSeries_hasSum_exp (𝕂 := ℝ) (Screw.adMatrix ℝ X)).summable
  have hsumComm : Summable (fun k : ℕ ↦
      (k.factorial⁻¹ : ℝ) • (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) ^ k) := by
    simpa [expSeries_apply_eq] using
      (expSeries_hasSum_exp (𝕂 := ℝ)
        (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X))).summable
  have hlhs :
      Screw.hatMatrix ℝ (Screw.ofVec (exp (Screw.adMatrix ℝ X) *ᵥ Y.toVec)) =
        ∑' k : ℕ, vecToHatCLM (hmulCLM ((k.factorial⁻¹ : ℝ) • (Screw.adMatrix ℝ X) ^ k)) := by
    rw [← vecToHatCLM_apply, show exp (Screw.adMatrix ℝ X) *ᵥ Y.toVec =
        hmulCLM (exp (Screw.adMatrix ℝ X)) from rfl, exp_eq_tsum ℝ]
    exact (vecToHatCLM.comp hmulCLM).map_tsum hsumAd
  have hrhs :
      exp (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) (Screw.hatMatrix ℝ Y) =
        ∑' k : ℕ, ((k.factorial⁻¹ : ℝ) •
          (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) ^ k)
          (Screw.hatMatrix ℝ Y) := by
    rw [exp_eq_tsum ℝ]
    exact (ContinuousLinearMap.apply ℝ (Matrix HomIdx HomIdx ℝ) (Screw.hatMatrix ℝ Y)).map_tsum
      hsumComm
  rw [hlhs, hrhs]
  symm
  refine tsum_congr (α := Matrix HomIdx HomIdx ℝ) fun k ↦ ?_
  change vecToHatCLM (((k.factorial⁻¹ : ℝ) • (Screw.adMatrix ℝ X) ^ k) *ᵥ Y.toVec) =
    ((k.factorial⁻¹ : ℝ) •
      (TauCeti.Lie.continuousCommutator ℝ (Screw.hatMatrix ℝ X)) ^ k) (Screw.hatMatrix ℝ Y)
  rw [Matrix.smul_mulVec, map_smul, vecToHatCLM_adMatrix_pow_mulVec]
  rfl

end ExponentialMap

/-! ### Body and Spatial Twists, Moving-Frame Derivatives, and `dexp` Reconstruction -/

section TwistsAndDexp

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Linear vee extraction map $A^\vee = \frac{1}{2}(A_{2,1} - A_{1,2},\, A_{0,2} - A_{2,0},\,
A_{1,0} - A_{0,1})^T$ inverse to `TauCeti.crossProductMatrix ℝ` on skew-symmetric $3 \times 3$
matrices. -/
def skewVee (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2]

lemma skewVee_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    skewVee A = ![(A 2 1 - A 1 2) / 2, (A 0 2 - A 2 0) / 2, (A 1 0 - A 0 1) / 2] := by
  rfl

@[simp, grind =]
lemma skewVee_crossProductMatrix (u : Fin 3 → ℝ) :
    skewVee (TauCeti.crossProductMatrix ℝ u) = u := by
  ext i
  fin_cases i <;> simp [skewVee_def, TauCeti.crossProductMatrix_apply]

lemma crossProductMatrix_skewVee_of_skew {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    TauCeti.crossProductMatrix ℝ (skewVee A) = A := by
  have hentry : ∀ r s : Fin 3, A s r = -A r s := fun r s ↦ by
    simpa using congr_fun (congr_fun hA r) s
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [skewVee_def, TauCeti.crossProductMatrix_apply] <;>
    linarith [hentry 0 0, hentry 1 1, hentry 2 2, hentry 0 1, hentry 0 2, hentry 1 2]

/-- Componentwise differentiability of a rigid-motion trajectory $C : \mathbb{R} \to
\mathrm{SE}(3, \mathbb{R})$ at $t \in \mathbb{R}$. -/
def DifferentiableAtSE3 (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ (C s).rotMat) t ∧
  DifferentiableAt ℝ (fun s ↦ (C s).trans) t

lemma differentiableAtSE3_def (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) :
    DifferentiableAtSE3 C t ↔
      DifferentiableAt ℝ (fun s ↦ (C s).rotMat) t ∧
      DifferentiableAt ℝ (fun s ↦ (C s).trans) t :=
  Iff.rfl

/-- `DifferentiableAtSE3 C t` is equivalent to differentiability of the $4 \times 4$ homogeneous
curve `s ↦ (C s).toHomMatrix` at `t`. -/
lemma differentiableAt_toHomMatrix_iff {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} :
    DifferentiableAt ℝ (fun s ↦ (C s).toHomMatrix) t ↔ DifferentiableAtSE3 C t := by
  rw [differentiableAt_matrix_iff, differentiableAtSE3_def, differentiableAt_matrix_iff,
    differentiableAt_pi]
  constructor
  · intro h
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · simpa [toHomMatrix_def] using h (Sum.inl i) (Sum.inl j)
    · simpa [toHomMatrix_def] using h (Sum.inl i) (Sum.inr ())
  · rintro ⟨hR, hr⟩ idx₁ idx₂
    cases idx₁ with
    | inl i =>
      cases idx₂ with
      | inl j => simpa [toHomMatrix_def] using hR i j
      | inr u => cases u; simpa [toHomMatrix_def] using hr i
    | inr u =>
      cases u
      cases idx₂ with
      | inl j => simp [toHomMatrix_def]
      | inr v => cases v; simp [toHomMatrix_def]

lemma deriv_toHomMatrix {C : ℝ → SpecialEuclidean ℝ} {t : ℝ} (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s).toHomMatrix) t =
      Matrix.fromBlocks (deriv (fun s ↦ (C s).rotMat) t)
        (colUnit (deriv (fun s ↦ (C s).trans) t)) 0 0 := by
  have hHom : DifferentiableAt ℝ (fun s ↦ (C s).toHomMatrix) t :=
    differentiableAt_toHomMatrix_iff.mpr hC
  ext idx₁ idx₂
  rw [deriv_matrix_apply hHom]
  cases idx₁ with
  | inl i =>
    cases idx₂ with
    | inl j =>
      simp [toHomMatrix_def, deriv_matrix_apply hC.1 i j]
    | inr u =>
      cases u
      simp [toHomMatrix_def, ((hasDerivAt_pi.mp hC.2.hasDerivAt) i).deriv.symm]
  | inr u =>
    cases u
    cases idx₂ with
    | inl j => simp [toHomMatrix_def]
    | inr v => cases v; simp [toHomMatrix_def]

lemma DifferentiableAtSE3.mul {C₁ C₂ : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (h₁ : DifferentiableAtSE3 C₁ t) (h₂ : DifferentiableAtSE3 C₂ t) :
    DifferentiableAtSE3 (fun s ↦ C₁ s * C₂ s) t := by
  rw [← differentiableAt_toHomMatrix_iff]
  have h1 := differentiableAt_toHomMatrix_iff.mpr h₁
  have h2 := differentiableAt_toHomMatrix_iff.mpr h₂
  have hprod := (h1.hasDerivAt.fun_mul h2.hasDerivAt).differentiableAt
  simpa [toHomMatrix_mul] using hprod

lemma DifferentiableAtSE3.inv {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    DifferentiableAtSE3 (fun s ↦ (C s)⁻¹) t := by
  refine ⟨?_, ?_⟩
  · simpa [inv_rotMat] using (hasDerivAt_transpose hC.1.hasDerivAt).differentiableAt
  · have hmv := differentiableAt_mulVec
      (hasDerivAt_transpose hC.1.hasDerivAt).differentiableAt hC.2
    simpa [inv_trans] using hmv.fun_neg

/-- Body-fixed twist $\mathbf{V}^{\mathrm{b}}_C(t) =
((\mathbf{R}(t)^T\dot{\mathbf{R}}(t))^\vee,\; \mathbf{R}(t)^T\dot{\mathbf{r}}(t))$ along a curve
$C : \mathbb{R} \to \mathrm{SE}(3, \mathbb{R})$. -/
def bodyTwist (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) : Screw ℝ where
  ang := skewVee ((C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t)
  lin := (C t).rotMatᵀ *ᵥ deriv (fun s ↦ (C s).trans) t

/-- Spatial twist $\mathbf{V}^{\mathrm{s}}_C(t) =
((\dot{\mathbf{R}}(t)\mathbf{R}(t)^T)^\vee,\;
\dot{\mathbf{r}}(t) + \mathbf{r}(t) \times (\dot{\mathbf{R}}(t)\mathbf{R}(t)^T)^\vee)$ along a
curve $C : \mathbb{R} \to \mathrm{SE}(3, \mathbb{R})$. -/
def spatialTwist (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) : Screw ℝ where
  ang := skewVee (deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ)
  lin := deriv (fun s ↦ (C s).trans) t +
    (C t).trans ⨯₃ skewVee (deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ)

lemma bodyTwist_def (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) :
    bodyTwist C t =
      ⟨skewVee ((C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t),
       (C t).rotMatᵀ *ᵥ deriv (fun s ↦ (C s).trans) t⟩ := by
  rfl

lemma spatialTwist_def (C : ℝ → SpecialEuclidean ℝ) (t : ℝ) :
    spatialTwist C t =
      ⟨skewVee (deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ),
       deriv (fun s ↦ (C s).trans) t +
         (C t).trans ⨯₃ skewVee (deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ)⟩ := by
  rfl

/-- Along a differentiable trajectory in $\mathrm{SO}(3, \mathbb{R})$,
$\mathbf{R}(t)^T\dot{\mathbf{R}}(t)$ is skew-symmetric. -/
lemma transpose_rotMat_mul_deriv_skew {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    ((C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t)ᵀ =
      -((C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t) := by
  have hRT := hasDerivAt_transpose hC.1.hasDerivAt
  have hprod := hRT.fun_mul hC.1.hasDerivAt
  have hconst : (fun s ↦ (C s).rotMatᵀ * (C s).rotMat) =
      fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext s i j
    rw [(C s).transpose_mul_rotMat]
  rw [hconst] at hprod
  have hzero : (deriv (fun s ↦ (C s).rotMat) t)ᵀ * (C t).rotMat +
      (C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t = 0 :=
    hprod.unique (hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ))
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Along a differentiable trajectory in $\mathrm{SO}(3, \mathbb{R})$,
$\dot{\mathbf{R}}(t)\mathbf{R}(t)^T$ is skew-symmetric. -/
lemma deriv_rotMat_mul_transpose_skew {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    (deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ)ᵀ =
      -(deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ) := by
  have hRT := hasDerivAt_transpose hC.1.hasDerivAt
  have hprod := hC.1.hasDerivAt.fun_mul hRT
  have hconst : (fun s ↦ (C s).rotMat * (C s).rotMatᵀ) =
      fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext s i j
    rw [(C s).rotMat_mul_transpose]
  rw [hconst] at hprod
  have hzero : deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ +
      (C t).rotMat * (deriv (fun s ↦ (C s).rotMat) t)ᵀ = 0 :=
    hprod.unique (hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ))
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  exact eq_neg_of_add_eq_zero_right hzero

@[simp, grind =]
lemma crossProductMatrix_bodyTwist_ang {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    TauCeti.crossProductMatrix ℝ (bodyTwist C t).ang =
      (C t).rotMatᵀ * deriv (fun s ↦ (C s).rotMat) t :=
  crossProductMatrix_skewVee_of_skew (transpose_rotMat_mul_deriv_skew hC)

@[simp, grind =]
lemma crossProductMatrix_spatialTwist_ang {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    TauCeti.crossProductMatrix ℝ (spatialTwist C t).ang =
      deriv (fun s ↦ (C s).rotMat) t * (C t).rotMatᵀ :=
  crossProductMatrix_skewVee_of_skew (deriv_rotMat_mul_transpose_skew hC)

/-- Left-trivialized homogeneous twist equation:
$\Phi_{\mathrm{hom}}(C(t))^{-1}\frac{d}{dt}\Phi_{\mathrm{hom}}(C(t)) =
\widehat{\mathbf{V}^{\mathrm{b}}_C(t)}$. -/
theorem inv_toHomMatrix_mul_deriv {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    (C t)⁻¹.toHomMatrix * deriv (fun s ↦ (C s).toHomMatrix) t =
      Screw.hatMatrix ℝ (bodyTwist C t) := by
  rw [deriv_toHomMatrix hC, toHomMatrix_def, inv_rotMat, inv_trans, Screw.hatMatrix_apply_def,
    Matrix.fromBlocks_multiply, crossProductMatrix_bodyTwist_ang hC]
  congr 1
  · simp
  · simp [bodyTwist, mul_colUnit]
  · simp
  · simp

/-- Equivalent homogeneous derivative form
$\frac{d}{dt}\Phi_{\mathrm{hom}}(C(t)) =
\Phi_{\mathrm{hom}}(C(t))\widehat{\mathbf{V}^{\mathrm{b}}_C(t)}$. -/
theorem deriv_toHomMatrix_eq_mul_hatMatrix_bodyTwist {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s).toHomMatrix) t =
      (C t).toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C t) := by
  rw [← inv_toHomMatrix_mul_deriv hC, ← Matrix.mul_assoc, toHomMatrix_mul_inv, Matrix.one_mul]

/-- Right-trivialized homogeneous twist equation:
$\bigl(\frac{d}{dt}\Phi_{\mathrm{hom}}(C(t))\bigr)\Phi_{\mathrm{hom}}(C(t))^{-1} =
\widehat{\mathbf{V}^{\mathrm{s}}_C(t)}$. -/
theorem deriv_mul_inv_toHomMatrix {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s).toHomMatrix) t * (C t)⁻¹.toHomMatrix =
      Screw.hatMatrix ℝ (spatialTwist C t) := by
  rw [deriv_toHomMatrix hC, toHomMatrix_def, inv_rotMat, inv_trans, Screw.hatMatrix_apply_def,
    Matrix.fromBlocks_multiply, crossProductMatrix_spatialTwist_ang hC]
  congr 1
  · simp
  · have hω := crossProductMatrix_spatialTwist_ang hC
    have hcol : deriv (fun s ↦ (C s).rotMat) t * colUnit (-((C t).rotMatᵀ *ᵥ (C t).trans)) =
        colUnit ((C t).trans ⨯₃ (spatialTwist C t).ang) := by
      rw [mul_colUnit, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← hω,
        TauCeti.crossProductMatrix_mulVec, cross_anticomm]
    rw [Matrix.mul_one, hcol, ← colUnit_add, add_comm]
    rfl
  · simp
  · simp

/-- Adjoint transformation between body-fixed and spatial twists:
$\mathbf{V}^{\mathrm{s}}_C(t) = \mathrm{Ad}_{C(t)}(\mathbf{V}^{\mathrm{b}}_C(t))$. -/
theorem spatialTwist_eq_adjoint_bodyTwist {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    spatialTwist C t = (C t).adjoint (bodyTwist C t) := by
  apply Screw.hatMatrix_injective (R := ℝ)
  rw [← toHomMatrix_mul_hatMatrix_mul_inv, ← inv_toHomMatrix_mul_deriv hC,
    ← deriv_mul_inv_toHomMatrix hC, ← Matrix.mul_assoc, toHomMatrix_mul_inv, Matrix.one_mul]

/-- Body-fixed twist of a product trajectory $C_1(t)C_2(t)$:
$\mathbf{V}^{\mathrm{b}}_{C_1 C_2}(t) =
\mathrm{Ad}_{C_2(t)^{-1}}(\mathbf{V}^{\mathrm{b}}_{C_1}(t)) + \mathbf{V}^{\mathrm{b}}_{C_2}(t)$. -/
theorem bodyTwist_mul {C₁ C₂ : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (h₁ : DifferentiableAtSE3 C₁ t) (h₂ : DifferentiableAtSE3 C₂ t) :
    bodyTwist (fun s ↦ C₁ s * C₂ s) t =
      (C₂ t)⁻¹.adjoint (bodyTwist C₁ t) + bodyTwist C₂ t := by
  apply Screw.hatMatrix_injective (R := ℝ)
  have h1 := differentiableAt_toHomMatrix_iff.mpr h₁
  have h2 := differentiableAt_toHomMatrix_iff.mpr h₂
  have hmul : deriv (fun s ↦ (C₁ s * C₂ s).toHomMatrix) t =
      deriv (fun s ↦ (C₁ s).toHomMatrix) t * (C₂ t).toHomMatrix +
      (C₁ t).toHomMatrix * deriv (fun s ↦ (C₂ s).toHomMatrix) t := by
    simpa [toHomMatrix_mul] using (h1.hasDerivAt.fun_mul h2.hasDerivAt).deriv
  rw [← inv_toHomMatrix_mul_deriv (h₁.mul h₂), hmul, _root_.mul_inv_rev, toHomMatrix_mul,
    deriv_toHomMatrix_eq_mul_hatMatrix_bodyTwist h₁,
    deriv_toHomMatrix_eq_mul_hatMatrix_bodyTwist h₂, map_add,
    ← toHomMatrix_mul_hatMatrix_mul_inv, inv_inv]
  have hc₁ := (C₁ t).toHomMatrix_inv_mul
  have hc₂ := (C₂ t).toHomMatrix_inv_mul
  calc
    (C₂ t)⁻¹.toHomMatrix * (C₁ t)⁻¹.toHomMatrix *
        ((C₁ t).toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C₁ t) * (C₂ t).toHomMatrix +
          (C₁ t).toHomMatrix * ((C₂ t).toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C₂ t)))
      = (C₂ t)⁻¹.toHomMatrix * ((C₁ t)⁻¹.toHomMatrix * (C₁ t).toHomMatrix) *
          Screw.hatMatrix ℝ (bodyTwist C₁ t) * (C₂ t).toHomMatrix +
        (C₂ t)⁻¹.toHomMatrix * ((C₁ t)⁻¹.toHomMatrix * (C₁ t).toHomMatrix) *
          (C₂ t).toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C₂ t) := by
        noncomm_ring
    _ = (C₂ t)⁻¹.toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C₁ t) * (C₂ t).toHomMatrix +
        ((C₂ t)⁻¹.toHomMatrix * (C₂ t).toHomMatrix) * Screw.hatMatrix ℝ (bodyTwist C₂ t) := by
        rw [hc₁]
        noncomm_ring
    _ = (C₂ t)⁻¹.toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C₁ t) * (C₂ t).toHomMatrix +
        Screw.hatMatrix ℝ (bodyTwist C₂ t) := by
        rw [hc₂, Matrix.one_mul]

/-- Spatial twist of a product trajectory $C_1(t)C_2(t)$:
$\mathbf{V}^{\mathrm{s}}_{C_1 C_2}(t) =
\mathbf{V}^{\mathrm{s}}_{C_1}(t) + \mathrm{Ad}_{C_1(t)}(\mathbf{V}^{\mathrm{s}}_{C_2}(t))$. -/
theorem spatialTwist_mul {C₁ C₂ : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (h₁ : DifferentiableAtSE3 C₁ t) (h₂ : DifferentiableAtSE3 C₂ t) :
    spatialTwist (fun s ↦ C₁ s * C₂ s) t =
      spatialTwist C₁ t + (C₁ t).adjoint (spatialTwist C₂ t) := by
  rw [spatialTwist_eq_adjoint_bodyTwist (h₁.mul h₂), bodyTwist_mul h₁ h₂, map_add]
  simp only [adjoint_mul, adjoint_adjoint_inv, ← spatialTwist_eq_adjoint_bodyTwist h₁,
    ← spatialTwist_eq_adjoint_bodyTwist h₂]

/-- Differentiability of a one-parameter screw motion
$s \mapsto B\,\exp_{\mathrm{SE}(3)}(q(s)\mathbf{X}_0)$. -/
lemma differentiableAtSE3_mul_se3Exp_smul (B : SpecialEuclidean ℝ) (X₀ : Screw ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) :
    DifferentiableAtSE3 (fun s ↦ B * se3Exp (q s • X₀)) t := by
  rw [← differentiableAt_toHomMatrix_iff]
  have hcomp : HasDerivAt (fun s ↦ exp (q s • Screw.hatMatrix ℝ X₀))
      (deriv q t • (exp (q t • Screw.hatMatrix ℝ X₀) * Screw.hatMatrix ℝ X₀)) t :=
    (hasDerivAt_exp_smul_const (Screw.hatMatrix ℝ X₀) (q t)).scomp t hq.hasDerivAt
  have hexp := ((hasDerivAt_const t B.toHomMatrix).fun_mul hcomp).differentiableAt
  have heq : (fun s ↦ (B * se3Exp (q s • X₀)).toHomMatrix) =
      fun s ↦ B.toHomMatrix * exp (q s • Screw.hatMatrix ℝ X₀) := by
    ext s i j
    rw [toHomMatrix_mul, toHomMatrix_se3Exp, map_smul]
  rwa [heq]

/-- Body-fixed twist of a single-joint screw motion
$C(s) = B\,\exp_{\mathrm{SE}(3)}(q(s)\mathbf{X}_0)$ equals $\dot{q}(t)\mathbf{X}_0$. -/
theorem bodyTwist_mul_se3Exp_smul (B : SpecialEuclidean ℝ) (X₀ : Screw ℝ)
    {q : ℝ → ℝ} {t : ℝ} (hq : DifferentiableAt ℝ q t) :
    bodyTwist (fun s ↦ B * se3Exp (q s • X₀)) t = deriv q t • X₀ := by
  set C : ℝ → SpecialEuclidean ℝ := fun s ↦ B * se3Exp (q s • X₀)
  have hC : DifferentiableAtSE3 C t := differentiableAtSE3_mul_se3Exp_smul B X₀ hq
  apply Screw.hatMatrix_injective (R := ℝ)
  rw [← inv_toHomMatrix_mul_deriv hC]
  have hcomp : HasDerivAt (fun s ↦ exp (q s • Screw.hatMatrix ℝ X₀))
      (deriv q t • (exp (q t • Screw.hatMatrix ℝ X₀) * Screw.hatMatrix ℝ X₀)) t :=
    (hasDerivAt_exp_smul_const (Screw.hatMatrix ℝ X₀) (q t)).scomp t hq.hasDerivAt
  have hmul := (hasDerivAt_const t B.toHomMatrix).fun_mul hcomp
  have hexp : HasDerivAt (fun s ↦ (C s).toHomMatrix)
      ((C t).toHomMatrix * Screw.hatMatrix ℝ (deriv q t • X₀)) t := by
    have heq : (fun s ↦ (C s).toHomMatrix) =
        fun s ↦ B.toHomMatrix * exp (q s • Screw.hatMatrix ℝ X₀) := by
      ext s i j
      simp [C, toHomMatrix_mul, toHomMatrix_se3Exp, map_smul]
    rw [heq]
    convert hmul using 1
    simp [C, toHomMatrix_mul, toHomMatrix_se3Exp, map_smul, Matrix.mul_assoc,
      Algebra.mul_smul_comm]
  rw [hexp.deriv, ← Matrix.mul_assoc, toHomMatrix_inv_mul, Matrix.one_mul]

/-- Differentiability of `s ↦ (C s).AdMatrix` along a differentiable trajectory in
$\mathrm{SE}(3, \mathbb{R})$. -/
lemma differentiableAt_AdMatrix {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    DifferentiableAt ℝ (fun s ↦ (C s).AdMatrix) t := by
  let hcrossCLM : (Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (TauCeti.crossProductMatrix ℝ).toContinuousLinearMap
  have hcr : HasDerivAt (fun s ↦ TauCeti.crossProductMatrix ℝ (C s).trans)
      (TauCeti.crossProductMatrix ℝ (deriv (fun s ↦ (C s).trans) t)) t :=
    hcrossCLM.hasFDerivAt.comp_hasDerivAt t hC.2.hasDerivAt
  have h21 : DifferentiableAt ℝ
      (fun s ↦ TauCeti.crossProductMatrix ℝ (C s).trans * (C s).rotMat) t :=
    (hcr.fun_mul hC.1.hasDerivAt).differentiableAt
  rw [differentiableAt_matrix_iff]
  intro idx₁ idx₂
  cases idx₁ with
  | inl i =>
    cases idx₂ with
    | inl j => simpa [AdMatrix_def] using (differentiableAt_matrix_iff.mp hC.1) i j
    | inr j => simp [AdMatrix_def]
  | inr i =>
    cases idx₂ with
    | inl j => simpa [AdMatrix_def] using (differentiableAt_matrix_iff.mp h21) i j
    | inr j => simpa [AdMatrix_def] using (differentiableAt_matrix_iff.mp hC.1) i j

/-- Time derivative of the $6 \times 6$ adjoint matrix:
$\frac{d}{dt}\mathbf{Ad}_{C(t)} = \mathbf{Ad}_{C(t)}\mathbf{ad}_{\mathbf{V}^{\mathrm{b}}_C(t)}$. -/
theorem deriv_AdMatrix {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s).AdMatrix) t =
      (C t).AdMatrix * Screw.adMatrix ℝ (bodyTwist C t) := by
  refine Matrix.toLin'.injective (LinearMap.ext fun y ↦ ?_)
  set Y := Screw.ofVec y
  have hy : y = Y.toVec := (Screw.toVec_ofVec y).symm
  rw [hy, Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec,
    ← Screw.toVec_lie, ← toVec_adjoint]
  have hAd := (differentiableAt_AdMatrix hC).hasDerivAt
  have hHom := (differentiableAt_toHomMatrix_iff.mpr hC).hasDerivAt
  have hInv := (differentiableAt_toHomMatrix_iff.mpr hC.inv).hasDerivAt
  have hInvEq : deriv (fun s ↦ (C s)⁻¹.toHomMatrix) t =
      -(Screw.hatMatrix ℝ (bodyTwist C t) * (C t)⁻¹.toHomMatrix) := by
    have hprod := hInv.fun_mul hHom
    have hconst : (fun s ↦ (C s)⁻¹.toHomMatrix * (C s).toHomMatrix) = fun _ ↦ 1 := by
      ext s i j; rw [(C s).toHomMatrix_inv_mul]
    rw [hconst] at hprod
    have hz := hprod.unique (hasDerivAt_const t (1 : Matrix HomIdx HomIdx ℝ))
    rw [deriv_toHomMatrix_eq_mul_hatMatrix_bodyTwist hC, ← Matrix.mul_assoc,
      toHomMatrix_inv_mul, Matrix.one_mul] at hz
    calc
      deriv (fun s ↦ (C s)⁻¹.toHomMatrix) t
        = deriv (fun s ↦ (C s)⁻¹.toHomMatrix) t * ((C t).toHomMatrix * (C t)⁻¹.toHomMatrix) := by
            rw [toHomMatrix_mul_inv, Matrix.mul_one]
      _ = (deriv (fun s ↦ (C s)⁻¹.toHomMatrix) t * (C t).toHomMatrix) * (C t)⁻¹.toHomMatrix := by
            rw [Matrix.mul_assoc]
      _ = -(Screw.hatMatrix ℝ (bodyTwist C t)) * (C t)⁻¹.toHomMatrix := by
            rw [eq_neg_of_add_eq_zero_left hz]
      _ = -(Screw.hatMatrix ℝ (bodyTwist C t) * (C t)⁻¹.toHomMatrix) := by
            rw [Matrix.neg_mul]
  let hmulY : Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ →L[ℝ] Matrix HomIdx HomIdx ℝ :=
    vecToHatCLM.comp <|
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M *ᵥ Y.toVec
          map_add' := fun A B ↦ Matrix.add_mulVec A B Y.toVec
          map_smul' := fun c A ↦ Matrix.smul_mulVec c A Y.toVec }
  have hlhs : HasDerivAt (fun s ↦ hmulY (C s).AdMatrix)
      (hmulY (deriv (fun s ↦ (C s).AdMatrix) t)) t :=
    hmulY.hasFDerivAt.comp_hasDerivAt t hAd
  have hconj := ((hHom.fun_mul (hasDerivAt_const t (Screw.hatMatrix ℝ Y))).fun_mul hInv)
  have hfunEq : (fun s ↦ hmulY (C s).AdMatrix) =
      fun s ↦ (C s).toHomMatrix * Screw.hatMatrix ℝ Y * (C s)⁻¹.toHomMatrix := by
    ext s i j
    simp [hmulY, ← toVec_adjoint, toHomMatrix_mul_hatMatrix_mul_inv]
  rw [hfunEq] at hlhs
  have hhatEq := hlhs.unique hconj
  rw [deriv_toHomMatrix_eq_mul_hatMatrix_bodyTwist hC, hInvEq] at hhatEq
  simp only [mul_zero, add_zero] at hhatEq
  have hrhsHat :
      (C t).toHomMatrix * Screw.hatMatrix ℝ (bodyTwist C t) *
          Screw.hatMatrix ℝ Y * (C t)⁻¹.toHomMatrix +
        (C t).toHomMatrix * Screw.hatMatrix ℝ Y *
          -(Screw.hatMatrix ℝ (bodyTwist C t) * (C t)⁻¹.toHomMatrix) =
      Screw.hatMatrix ℝ ((C t).adjoint ⁅bodyTwist C t, Y⁆) := by
    rw [← toHomMatrix_mul_hatMatrix_mul_inv, Screw.hatMatrix_lie]
    noncomm_ring
  rw [hrhsHat] at hhatEq
  have hinj := Screw.hatMatrix_injective (R := ℝ) (by simpa [hmulY] using hhatEq)
  simpa using congrArg Screw.toVec hinj

/-- Spatial form of the adjoint derivative:
$\frac{d}{dt}\mathbf{Ad}_{C(t)} = \mathbf{ad}_{\mathbf{V}^{\mathrm{s}}_C(t)}\mathbf{Ad}_{C(t)}$. -/
theorem deriv_AdMatrix_eq_adMatrix_spatialTwist_mul {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s).AdMatrix) t =
      Screw.adMatrix ℝ (spatialTwist C t) * (C t).AdMatrix := by
  rw [deriv_AdMatrix hC, spatialTwist_eq_adjoint_bodyTwist hC,
    ← AdMatrix_mul_adMatrix_mul_inv, Matrix.mul_assoc, AdMatrix_inv_mul, Matrix.mul_one]

/-- Time derivative of the inverse $6 \times 6$ adjoint matrix:
$\frac{d}{dt}\mathbf{Ad}_{C(t)^{-1}} =
-\mathbf{ad}_{\mathbf{V}^{\mathrm{b}}_C(t)}\mathbf{Ad}_{C(t)^{-1}}$. -/
theorem deriv_AdMatrix_inv {C : ℝ → SpecialEuclidean ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) :
    deriv (fun s ↦ (C s)⁻¹.AdMatrix) t =
      -(Screw.adMatrix ℝ (bodyTwist C t) * (C t)⁻¹.AdMatrix) := by
  have hAd := (differentiableAt_AdMatrix hC).hasDerivAt
  have hAdInv := (differentiableAt_AdMatrix hC.inv).hasDerivAt
  have hprod := hAdInv.fun_mul hAd
  have hconst : (fun s ↦ (C s)⁻¹.AdMatrix * (C s).AdMatrix) = fun _ ↦ 1 := by
    ext s i j; rw [(C s).AdMatrix_inv_mul]
  rw [hconst] at hprod
  have hz := hprod.unique (hasDerivAt_const t (1 : Matrix Screw.ScrewIdx Screw.ScrewIdx ℝ))
  rw [deriv_AdMatrix hC, ← Matrix.mul_assoc, AdMatrix_inv_mul, Matrix.one_mul] at hz
  calc
    deriv (fun s ↦ (C s)⁻¹.AdMatrix) t
      = deriv (fun s ↦ (C s)⁻¹.AdMatrix) t * ((C t).AdMatrix * (C t)⁻¹.AdMatrix) := by
          rw [AdMatrix_mul_inv, Matrix.mul_one]
    _ = (deriv (fun s ↦ (C s)⁻¹.AdMatrix) t * (C t).AdMatrix) * (C t)⁻¹.AdMatrix := by
          rw [Matrix.mul_assoc]
    _ = -(Screw.adMatrix ℝ (bodyTwist C t)) * (C t)⁻¹.AdMatrix := by
          rw [eq_neg_of_add_eq_zero_left hz]
    _ = -(Screw.adMatrix ℝ (bodyTwist C t) * (C t)⁻¹.AdMatrix) := by
          rw [Matrix.neg_mul]

/-- Differentiability of a moving-frame screw `s ↦ (C s).adjoint (X s)`. -/
lemma differentiableAt_adjoint_screw {C : ℝ → SpecialEuclidean ℝ} {X : ℝ → Screw ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) (hX : DifferentiableAt ℝ X t) :
    DifferentiableAt ℝ (fun s ↦ (C s).adjoint (X s)) t := by
  have hmv := hasDerivAt_mulVec (differentiableAt_AdMatrix hC).hasDerivAt
    (Screw.hasDerivAt_toVec hX.hasDerivAt)
  have hcomp : HasDerivAt (fun s ↦ Screw.toVecCLE.symm ((C s).AdMatrix *ᵥ (X s).toVec))
      (Screw.toVecCLE.symm
        (deriv (fun s ↦ (C s).AdMatrix) t *ᵥ (X t).toVec +
          (C t).AdMatrix *ᵥ (deriv X t).toVec)) t :=
    Screw.toVecCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hmv
  have heq : (fun s ↦ Screw.toVecCLE.symm ((C s).AdMatrix *ᵥ (X s).toVec)) =
      fun s ↦ (C s).adjoint (X s) := by
    ext s i <;> simp [← toVec_adjoint]
  rw [← heq]
  exact hcomp.differentiableAt

/-- Euler's moving-frame screw derivative:
$\mathrm{Ad}_{C(t)^{-1}}\!\left(\frac{d}{dt}\bigl(\mathrm{Ad}_{C(t)}\mathbf{X}(t)\bigr)\right) =
\dot{\mathbf{X}}(t) + [\mathbf{V}^{\mathrm{b}}_C(t), \mathbf{X}(t)]$. -/
theorem adjoint_inv_deriv_adjoint {C : ℝ → SpecialEuclidean ℝ} {X : ℝ → Screw ℝ} {t : ℝ}
    (hC : DifferentiableAtSE3 C t) (hX : DifferentiableAt ℝ X t) :
    (C t)⁻¹.adjoint (deriv (fun s ↦ (C s).adjoint (X s)) t) =
      deriv X t + ⁅bodyTwist C t, X t⁆ := by
  have hmv := hasDerivAt_mulVec (differentiableAt_AdMatrix hC).hasDerivAt
    (Screw.hasDerivAt_toVec hX.hasDerivAt)
  have hcomp : HasDerivAt (fun s ↦ Screw.toVecCLE.symm ((C s).AdMatrix *ᵥ (X s).toVec))
      (Screw.toVecCLE.symm
        (deriv (fun s ↦ (C s).AdMatrix) t *ᵥ (X t).toVec +
          (C t).AdMatrix *ᵥ (deriv X t).toVec)) t :=
    Screw.toVecCLE.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hmv
  have heq : (fun s ↦ Screw.toVecCLE.symm ((C s).AdMatrix *ᵥ (X s).toVec)) =
      fun s ↦ (C s).adjoint (X s) := by
    ext s i <;> simp [← toVec_adjoint]
  rw [← heq, hcomp.deriv]
  apply Screw.toVec_injective
  simp only [Screw.toVecCLE_symm_apply, toVec_adjoint, Screw.toVec_ofVec, deriv_AdMatrix hC,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, AdMatrix_inv_mul, one_mulVec, Screw.toVec_add,
    Screw.toVec_lie, add_comm]
  rw [← Matrix.mul_assoc, AdMatrix_inv_mul, Matrix.one_mul]

end TwistsAndDexp

end SpecialEuclidean

namespace Screw

open _root_.EuclideanGeometry.Screw

section DexpOperators

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Left-trivialized exponential differential $6 \times 6$ matrix
$\mathbf{dexp}_{-\mathbf{X}} =
\sum_{k=0}^\infty \frac{(-1)^k}{(k + 1)!}\mathbf{ad}_{\mathbf{X}}^k$. -/
def dexpNegMatrix (X : Screw ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  oneSubExpNegDivSelf ℝ (adMatrix ℝ X)

/-- Right-trivialized exponential differential $6 \times 6$ matrix
$\mathbf{dexp}_{\mathbf{X}} = \sum_{k=0}^\infty \frac{1}{(k + 1)!}\mathbf{ad}_{\mathbf{X}}^k$. -/
def dexpMatrix (X : Screw ℝ) : Matrix ScrewIdx ScrewIdx ℝ :=
  oneSubExpNegDivSelf ℝ (-adMatrix ℝ X)

lemma dexpNegMatrix_def (X : Screw ℝ) :
    dexpNegMatrix X = oneSubExpNegDivSelf ℝ (adMatrix ℝ X) := by
  rfl

lemma dexpMatrix_def (X : Screw ℝ) :
    dexpMatrix X = oneSubExpNegDivSelf ℝ (-adMatrix ℝ X) := by
  rfl

@[simp, grind =] lemma dexpNegMatrix_zero : dexpNegMatrix 0 = 1 := by simp [dexpNegMatrix_def]

@[simp, grind =] lemma dexpMatrix_zero : dexpMatrix 0 = 1 := by simp [dexpMatrix_def]

lemma dexpMatrix_eq_dexpNegMatrix_neg (X : Screw ℝ) :
    dexpMatrix X = dexpNegMatrix (-X) := by
  simp [dexpMatrix_def, dexpNegMatrix_def]

/-- Integral representation $\mathbf{dexp}_{-\mathbf{X}} =
\int_0^1 \exp(-s\,\mathbf{ad}_{\mathbf{X}})\,ds$. -/
theorem dexpNegMatrix_eq_integral (X : Screw ℝ) :
    dexpNegMatrix X = ∫ s in (0 : ℝ)..1, exp (-(s • adMatrix ℝ X)) := by
  rw [dexpNegMatrix_def, oneSubExpNegDivSelf_eq_integral_exp]
  simp only [smul_neg]

/-- Integral representation $\mathbf{dexp}_{\mathbf{X}} =
\int_0^1 \exp(s\,\mathbf{ad}_{\mathbf{X}})\,ds$. -/
theorem dexpMatrix_eq_integral (X : Screw ℝ) :
    dexpMatrix X = ∫ s in (0 : ℝ)..1, exp (s • adMatrix ℝ X) := by
  rw [dexpMatrix_def, oneSubExpNegDivSelf_eq_integral_exp, neg_neg]

/-- Left-trivialized differential $\mathrm{dexp}_{-\mathbf{X}} :
\mathfrak{se}(3, \mathbb{R}) \toL[\mathbb{R}] \mathfrak{se}(3, \mathbb{R})$. -/
def dexpNeg (X : Screw ℝ) : Screw ℝ →L[ℝ] Screw ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ofVec (dexpNegMatrix X *ᵥ Y.toVec)
      map_add' := fun Y₁ Y₂ ↦ by
        apply toVec_injective
        simp [Matrix.mulVec_add]
      map_smul' := fun c Y ↦ by
        apply toVec_injective
        simp [Matrix.mulVec_smul] }

/-- Right-trivialized differential $\mathrm{dexp}_{\mathbf{X}} :
\mathfrak{se}(3, \mathbb{R}) \toL[\mathbb{R}] \mathfrak{se}(3, \mathbb{R})$. -/
def dexp (X : Screw ℝ) : Screw ℝ →L[ℝ] Screw ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y ↦ ofVec (dexpMatrix X *ᵥ Y.toVec)
      map_add' := fun Y₁ Y₂ ↦ by
        apply toVec_injective
        simp [Matrix.mulVec_add]
      map_smul' := fun c Y ↦ by
        apply toVec_injective
        simp [Matrix.mulVec_smul] }

lemma dexpNeg_apply_def (X Y : Screw ℝ) :
    dexpNeg X Y = ofVec (dexpNegMatrix X *ᵥ Y.toVec) := by
  rfl

lemma dexp_apply_def (X Y : Screw ℝ) :
    dexp X Y = ofVec (dexpMatrix X *ᵥ Y.toVec) := by
  rfl

@[simp, grind =]
lemma toVec_dexpNeg (X Y : Screw ℝ) :
    (dexpNeg X Y).toVec = dexpNegMatrix X *ᵥ Y.toVec := by
  change (ofVec (dexpNegMatrix X *ᵥ Y.toVec)).toVec = dexpNegMatrix X *ᵥ Y.toVec
  exact toVec_ofVec _

@[simp, grind =]
lemma toVec_dexp (X Y : Screw ℝ) :
    (dexp X Y).toVec = dexpMatrix X *ᵥ Y.toVec := by
  change (ofVec (dexpMatrix X *ᵥ Y.toVec)).toVec = dexpMatrix X *ᵥ Y.toVec
  exact toVec_ofVec _

@[simp, grind =]
lemma dexpNeg_zero (Y : Screw ℝ) : dexpNeg 0 Y = Y := by
  apply toVec_injective
  simp

@[simp, grind =]
lemma dexp_zero (Y : Screw ℝ) : dexp 0 Y = Y := by
  apply toVec_injective
  simp

/-- Adjoint intertwining between left- and right-trivialized exponential differentials:
$\mathbf{Ad}_{\exp_{\mathrm{SE}(3)}(\mathbf{X})}\mathbf{dexp}_{-\mathbf{X}} =
\mathbf{dexp}_{\mathbf{X}}$. -/
theorem AdMatrix_se3Exp_mul_dexpNegMatrix (X : Screw ℝ) :
    (SpecialEuclidean.se3Exp X).AdMatrix * dexpNegMatrix X = dexpMatrix X := by
  rw [SpecialEuclidean.AdMatrix_se3Exp, dexpNegMatrix_eq_integral, dexpMatrix_eq_integral]
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ exp (-(s • adMatrix ℝ X))) volume 0 1 :=
    Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 1
  let L := ContinuousLinearMap.mul ℝ (Matrix ScrewIdx ScrewIdx ℝ) (exp (adMatrix ℝ X))
  have hL : ∀ M : Matrix ScrewIdx ScrewIdx ℝ, exp (adMatrix ℝ X) * M = L M := fun _ ↦ rfl
  rw [hL, ← L.intervalIntegral_comp_comm hint]
  have hchg : (∫ s in (0 : ℝ)..1, L (exp (-(s • adMatrix ℝ X)))) =
      ∫ s in (0 : ℝ)..1, exp ((1 - s) • adMatrix ℝ X) := by
    apply intervalIntegral.integral_congr
    intro s _hs
    simp only [L, ContinuousLinearMap.mul_apply']
    have hcomm : Commute (adMatrix ℝ X) (-(s • adMatrix ℝ X)) :=
      (Commute.refl (adMatrix ℝ X)).smul_right s |>.neg_right
    rw [← exp_add_of_commute hcomm]
    congr 1
    module
  rw [hchg]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun u : ℝ ↦ exp (u • adMatrix ℝ X)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

/-- Operator intertwining $\mathrm{dexp}_{\mathbf{X}}(\mathbf{Y}) =
\mathrm{Ad}_{\exp_{\mathrm{SE}(3)}(\mathbf{X})}(\mathrm{dexp}_{-\mathbf{X}}(\mathbf{Y}))$. -/
theorem dexp_eq_adjoint_dexpNeg (X Y : Screw ℝ) :
    dexp X Y = (SpecialEuclidean.se3Exp X).adjoint (dexpNeg X Y) := by
  apply toVec_injective
  rw [toVec_dexp, SpecialEuclidean.toVec_adjoint, toVec_dexpNeg, Matrix.mulVec_mulVec,
    AdMatrix_se3Exp_mul_dexpNegMatrix]

/-- The Banach-algebra exponential differential factor on homogeneous $4 \times 4$ hat matrices
intertwines with `Screw.dexpNeg`. -/
lemma banachDexpFactor_hatMatrix (X Y : Screw ℝ) :
    TauCeti.Lie.banachDexpFactor (hatMatrix ℝ X) (hatMatrix ℝ Y) =
      hatMatrix ℝ (dexpNeg X Y) := by
  rw [TauCeti.Lie.banachDexpFactor_apply_eq_integral]
  let hmulY : Matrix ScrewIdx ScrewIdx ℝ →L[ℝ] Matrix SpecialEuclidean.HomIdx
      SpecialEuclidean.HomIdx ℝ :=
    SpecialEuclidean.vecToHatCLM.comp <|
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ M *ᵥ Y.toVec
          map_add' := fun A B ↦ Matrix.add_mulVec A B Y.toVec
          map_smul' := fun c A ↦ Matrix.smul_mulVec c A Y.toVec }
  have hint : IntervalIntegrable
      (fun s : ℝ ↦ exp (-(s • adMatrix ℝ X))) volume 0 1 :=
    Continuous.intervalIntegrable (μ := volume) (by fun_prop) 0 1
  have hrhs : hatMatrix ℝ (dexpNeg X Y) = hmulY (dexpNegMatrix X) := by
    simp [hmulY, dexpNeg_apply_def]
  rw [hrhs, dexpNegMatrix_eq_integral, ← hmulY.intervalIntegral_comp_comm hint]
  apply intervalIntegral.integral_congr
  intro s _hs
  dsimp only
  have h1 : -(s • hatMatrix ℝ X) = hatMatrix ℝ ((-s) • X) := by
    rw [map_smul, neg_smul]
  have h2 : s • hatMatrix ℝ X = hatMatrix ℝ (-((-s) • X)) := by
    simp
  have h3 : -(s • adMatrix ℝ X) = adMatrix ℝ ((-s) • X) := by
    rw [map_smul, neg_smul]
  rw [h1, h2, h3, ← SpecialEuclidean.toHomMatrix_se3Exp, ← SpecialEuclidean.toHomMatrix_se3Exp,
    SpecialEuclidean.se3Exp_neg, SpecialEuclidean.toHomMatrix_mul_hatMatrix_mul_inv,
    ← SpecialEuclidean.AdMatrix_se3Exp]
  simp [hmulY, ← SpecialEuclidean.toVec_adjoint]

end DexpOperators

end Screw

namespace SpecialEuclidean

open _root_.EuclideanGeometry.SpecialEuclidean

section DexpReconstruction

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] TauCeti.normedAlgebraRatOfReal

/-- Differentiability of `s ↦ se3Exp (X s)` for any differentiable screw curve
`X : ℝ → Screw ℝ`. -/
lemma differentiableAtSE3_se3Exp {X : ℝ → Screw ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) :
    DifferentiableAtSE3 (fun s ↦ se3Exp (X s)) t := by
  rw [← differentiableAt_toHomMatrix_iff]
  let hatCLM : Screw ℝ →L[ℝ] Matrix HomIdx HomIdx ℝ :=
    (Screw.hatMatrix ℝ).toContinuousLinearMap
  have hhat : HasDerivAt (fun s ↦ hatCLM (X s)) (hatCLM (deriv X t)) t :=
    hatCLM.hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt
  have hexp : HasDerivAt (fun s ↦ exp (hatCLM (X s)))
      ((TauCeti.expFDeriv ℝ (hatCLM (X t))) (hatCLM (deriv X t))) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (hatCLM (X t))).comp_hasDerivAt t hhat
  have heq : (fun s ↦ (se3Exp (X s)).toHomMatrix) = fun s ↦ exp (hatCLM (X s)) := by
    ext s i j
    exact congr_fun (congr_fun (toHomMatrix_se3Exp (X s)) i) j
  rw [heq]
  exact hexp.differentiableAt

/-- Left-trivialized kinematic twist reconstruction along
$C(s) = \exp_{\mathrm{SE}(3)}(\mathbf{X}(s))$:
$\mathbf{V}^{\mathrm{b}}_C(t) = \mathrm{dexp}_{-\mathbf{X}(t)}(\dot{\mathbf{X}}(t))$. -/
theorem bodyTwist_se3Exp {X : ℝ → Screw ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) :
    bodyTwist (fun s ↦ se3Exp (X s)) t = Screw.dexpNeg (X t) (deriv X t) := by
  set C : ℝ → SpecialEuclidean ℝ := fun s ↦ se3Exp (X s)
  have hC : DifferentiableAtSE3 C t := differentiableAtSE3_se3Exp hX
  apply Screw.hatMatrix_injective (R := ℝ)
  rw [← inv_toHomMatrix_mul_deriv hC]
  let hatCLM : Screw ℝ →L[ℝ] Matrix HomIdx HomIdx ℝ :=
    (Screw.hatMatrix ℝ).toContinuousLinearMap
  have hhat : HasDerivAt (fun s ↦ hatCLM (X s)) (hatCLM (deriv X t)) t :=
    hatCLM.hasFDerivAt.comp_hasDerivAt t hX.hasDerivAt
  have hexp : HasDerivAt (fun s ↦ exp (hatCLM (X s)))
      ((TauCeti.expFDeriv ℝ (hatCLM (X t))) (hatCLM (deriv X t))) t :=
    (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (hatCLM (X t))).comp_hasDerivAt t hhat
  have heq : (fun s ↦ (C s).toHomMatrix) = fun s ↦ exp (hatCLM (X s)) := by
    ext s i j
    exact congr_fun (congr_fun (toHomMatrix_se3Exp (X s)) i) j
  rw [heq, hexp.deriv, show hatCLM (X t) = Screw.hatMatrix ℝ (X t) from rfl,
    show hatCLM (deriv X t) = Screw.hatMatrix ℝ (deriv X t) from rfl,
    TauCeti.Lie.expFDeriv_apply_eq_exp_mul_banachDexpFactor,
    Screw.banachDexpFactor_hatMatrix, ← toHomMatrix_se3Exp,
    show se3Exp (X t) = C t from rfl, ← Matrix.mul_assoc, toHomMatrix_inv_mul, Matrix.one_mul]

/-- Right-trivialized kinematic twist reconstruction along
$C(s) = \exp_{\mathrm{SE}(3)}(\mathbf{X}(s))$:
$\mathbf{V}^{\mathrm{s}}_C(t) = \mathrm{dexp}_{\mathbf{X}(t)}(\dot{\mathbf{X}}(t))$. -/
theorem spatialTwist_se3Exp {X : ℝ → Screw ℝ} {t : ℝ}
    (hX : DifferentiableAt ℝ X t) :
    spatialTwist (fun s ↦ se3Exp (X s)) t = Screw.dexp (X t) (deriv X t) := by
  rw [spatialTwist_eq_adjoint_bodyTwist (differentiableAtSE3_se3Exp hX),
    bodyTwist_se3Exp hX, Screw.dexp_eq_adjoint_dexpNeg]

end DexpReconstruction

end SpecialEuclidean

end PaperLib.EuclideanGeometry
