/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import PaperLib.LinearAlgebra.Matrix.SymplecticEigenvalue.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Data.Sym.Card
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Symplectic Stiefel Manifold: Geometry, Witt Completion, and Tangent Space

This module develops geometric and differential structure for the real symplectic Stiefel
manifold `PaperLib.Matrix.symplecticStiefel m l ℝ` (from
`PaperLib.LinearAlgebra.Matrix.SymplecticEigenvalue.Basic`) and its `Fin`-indexed counterpart
`PaperLib.Matrix.spStiefelFinSet n k`, building on the canonical Poisson matrix
`PaperLib.Matrix.stdSymplecticJ` and symplectic left inverse `PaperLib.Matrix.symplecticLeftInv` in
`namespace PaperLib.Matrix`. Riemannian metrics, projections, and gradients are developed in
`PaperLib.Analysis.Matrix.SymplecticStiefel.Metric`.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.Matrix.finTwoMulEquivSum`, `PaperLib.Matrix.sympJFin`: canonical splitting
  `Fin (2 * n) ≃ Fin n ⊕ Fin n` and the `Fin (2 * n)`-indexed Poisson matrix reindexing
  `PaperLib.Matrix.stdSymplecticJ (Fin n) R`.
* `PaperLib.Matrix.sympInvFin`: `Fin`-indexed symplectic inverse
  `(sympJFin k R)ᵀ * Xᵀ * sympJFin n R`, reindexing `PaperLib.Matrix.symplecticLeftInv`.
* `PaperLib.Matrix.spStiefelFinSet`: `Fin`-indexed real symplectic Stiefel manifold over
  `Fin (2 * n) × Fin (2 * k)`, corresponding under reindexing to
  `PaperLib.Matrix.symplecticStiefel (Fin k) (Fin n) ℝ`.
* `PaperLib.Matrix.spTangentSubspace`, `PaperLib.Matrix.skewMatrixSubmodule`,
  `PaperLib.Matrix.spTangentConstraintLin`, `PaperLib.Matrix.spConstraintMap`,
  `PaperLib.Matrix.spConstraintFinMap`, `PaperLib.Matrix.spTangentConstraintFinLin`: tangent
  subspace, skew-symmetric codomain, and nonlinear/linearized constraint maps.

## Main results

* `PaperLib.Matrix.stdSymplecticJ_fin_real_eq_symplecticJ`,
  `PaperLib.Matrix.symplecticLeftInv_mul`,
  `PaperLib.Matrix.symplecticLeftInv_eq_inv_of_mem_symplecticGroup`: algebraic properties of
  `PaperLib.Matrix.stdSymplecticJ` and `PaperLib.Matrix.symplecticLeftInv` (complementing
  `PaperLib.LinearAlgebra.Matrix.SymplecticEigenvalue.Basic`).
* `PaperLib.Matrix.not_bddAbove_symplecticStiefel`, `PaperLib.Matrix.nonempty_spStiefelFinSet_iff`,
  `PaperLib.Matrix.exists_symplecticGroup_submatrix_eq_of_mem_symplecticStiefel`: Frobenius-norm
  unboundedness, `Fin`-indexed nonemptiness characterization, and symplectic Witt completion.
* `PaperLib.Matrix.mem_spTangentSubspace_iff_exists_symm`,
  `PaperLib.Matrix.surjective_spTangentConstraintLin`, `PaperLib.Matrix.finrank_spTangentSubspace`:
  orthogonal-complement tangent parametrization, constraint surjectivity, and dimension formula.
* `PaperLib.Matrix.isEmbeddedSubmanifold_symplecticStiefel`,
  `PaperLib.Matrix.exists_inducedManifold_symplecticStiefel`,
  `PaperLib.Matrix.submanifoldTangentSubspace_symplecticStiefel`,
  `PaperLib.Matrix.isEmbeddedSubmanifold_spStiefelFinSet`,
  `PaperLib.Matrix.exists_inducedManifold_spStiefelFinSet`: smooth embedded submanifold and induced
  `ChartedSpace`/`IsManifold` structures.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 2017,
  `doi:10.1093/oso/9780198794899.001.0001`.
* M. A. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  `doi:10.1007/3-7643-7575-2`.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, Cambridge University Press, 2012,
  `doi:10.1017/cbo9781139020411`.
* B. Gao, N. T. Son, P.-A. Absil, and T. Stykel, *Riemannian Optimization on the Symplectic
  Stiefel Manifold*, SIAM Journal on Optimization (2021), `doi:10.1137/20m1348522`.
* F. Sigrist and U. Suter, *Cross-Sections of Symplectic Stiefel Manifolds*, Transactions of the
  American Mathematical Society (1973), `doi:10.1090/s0002-9947-1973-0326728-8`.
* A. Edelman, T. A. Arias, and S. T. Smith, *The Geometry of Algorithms with Orthogonality
  Constraints*, SIAM Journal on Matrix Analysis and Applications (1998),
  `doi:10.1137/s0895479895290954`.
-/

public section

open _root_.Matrix

namespace PaperLib.Matrix

/-! ### 1. Canonical Poisson matrix `Matrix.stdSymplecticJ` and `Fin`-indexed counterparts -/

section StdSymplecticJ
variable (l : Type*) [DecidableEq l] (R : Type*) [CommRing R]

@[simp] theorem star_stdSymplecticJ [StarRing R] :
    star (stdSymplecticJ l R) = -stdSymplecticJ l R := by
  rw [stdSymplecticJ_eq_neg_J, star_neg, star_J, neg_neg]

section StdSymplecticJFintype
variable [Fintype l]
@[simp] theorem det_stdSymplecticJ : (stdSymplecticJ l R).det = 1 := by
  rw [stdSymplecticJ_eq_neg_J, det_neg, Fintype.card_sum, det_J, mul_one]
  exact Even.neg_one_pow (Even.add_self _)

theorem isUnit_stdSymplecticJ : IsUnit (stdSymplecticJ l R) :=
  ⟨⟨stdSymplecticJ l R, -stdSymplecticJ l R,
    by rw [mul_neg, stdSymplecticJ_mul_stdSymplecticJ, neg_neg],
    by rw [neg_mul, stdSymplecticJ_mul_stdSymplecticJ, neg_neg]⟩, rfl⟩

theorem stdSymplecticJ_inv : (stdSymplecticJ l R)⁻¹ = -stdSymplecticJ l R :=
  inv_eq_right_inv (by rw [mul_neg, stdSymplecticJ_mul_stdSymplecticJ, neg_neg])

theorem stdSymplecticJ_mem_unitaryGroup [StarRing R] :
    stdSymplecticJ l R ∈ unitaryGroup (l ⊕ l) R := by
  rw [mem_unitaryGroup_iff', star_stdSymplecticJ, neg_mul, stdSymplecticJ_mul_stdSymplecticJ,
    neg_neg]
variable {l R}
theorem mem_symplecticGroup_iff_stdSymplecticJ {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ A * stdSymplecticJ l R * Aᵀ = stdSymplecticJ l R := by
  rw [SymplecticGroup.mem_iff, stdSymplecticJ_eq_neg_J, mul_neg, neg_mul, neg_inj]

theorem mem_symplecticGroup_iff_stdSymplecticJ' {A : Matrix (l ⊕ l) (l ⊕ l) R} :
    A ∈ symplecticGroup l R ↔ Aᵀ * stdSymplecticJ l R * A = stdSymplecticJ l R := by
  rw [SymplecticGroup.mem_iff', stdSymplecticJ_eq_neg_J, mul_neg, neg_mul, neg_inj]
end StdSymplecticJFintype
end StdSymplecticJ

/-- Bridge between `Matrix.stdSymplecticJ (Fin n) ℝ` and `Matrix.symplecticJ n`. -/
theorem stdSymplecticJ_fin_real_eq_symplecticJ (n : ℕ) :
    stdSymplecticJ (Fin n) ℝ = symplecticJ n := by
  rw [stdSymplecticJ_def, symplecticJ_def]

@[simp] theorem map_stdSymplecticJ {l R S : Type*} [DecidableEq l] [CommRing R] [CommRing S]
    {F : Type*} [FunLike F R S] [RingHomClass F R S] (f : F) :
    (stdSymplecticJ l R).map f = stdSymplecticJ l S := by
  rw [stdSymplecticJ_eq_neg_J, Matrix.map_neg _ (map_neg f), map_J, ← stdSymplecticJ_eq_neg_J]

/-- Canonical equivalence `Fin (2 * n) ≃ Fin n ⊕ Fin n` splitting `(0..n-1)` and `(n..2n-1)`. -/
def finTwoMulEquivSum (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
  (finCongr (two_mul n)).trans finSumFinEquiv.symm

theorem finTwoMulEquivSum_def (n : ℕ) :
    finTwoMulEquivSum n = (finCongr (two_mul n)).trans finSumFinEquiv.symm := by
  rw [finTwoMulEquivSum]

@[simp, grind =] theorem finTwoMulEquivSum_symm_inl (n : ℕ) (i : Fin n) :
    (finTwoMulEquivSum n).symm (Sum.inl i) = Fin.cast (two_mul n).symm (Fin.castAdd n i) := by
  rw [finTwoMulEquivSum]; rfl

@[simp, grind =] theorem finTwoMulEquivSum_symm_inr (n : ℕ) (i : Fin n) :
    (finTwoMulEquivSum n).symm (Sum.inr i) = Fin.cast (two_mul n).symm (Fin.natAdd n i) := by
  rw [finTwoMulEquivSum]; rfl

@[simp, grind =] theorem finTwoMulEquivSum_apply_castAdd (n : ℕ) (i : Fin n) :
    finTwoMulEquivSum n (Fin.cast (two_mul n).symm (Fin.castAdd n i)) = Sum.inl i :=
  (finTwoMulEquivSum n).apply_symm_apply (Sum.inl i)

@[simp, grind =] theorem finTwoMulEquivSum_apply_addNat (n : ℕ) (i : Fin n) :
    finTwoMulEquivSum n (Fin.cast (two_mul n).symm (i.addNat n)) = Sum.inr i := by
  rw [← Fin.natAdd_eq_addNat]; exact (finTwoMulEquivSum n).apply_symm_apply (Sum.inr i)

section SympJFin
variable (n : ℕ) (R : Type*) [CommRing R]

/-- The canonical `2n × 2n` Poisson matrix on `Fin (2 * n)`. -/
def sympJFin : Matrix (Fin (2 * n)) (Fin (2 * n)) R :=
  (stdSymplecticJ (Fin n) R).reindex (finTwoMulEquivSum n).symm (finTwoMulEquivSum n).symm

theorem sympJFin_def : sympJFin n R =
    (stdSymplecticJ (Fin n) R).reindex (finTwoMulEquivSum n).symm (finTwoMulEquivSum n).symm := by
  rw [sympJFin]

theorem sympJFin_reindex :
    (sympJFin n R).reindex (finTwoMulEquivSum n) (finTwoMulEquivSum n) =
      stdSymplecticJ (Fin n) R := by
  simp [sympJFin_def]

@[simp, grind =] theorem sympJFin_submatrix :
    (sympJFin n R).submatrix (finTwoMulEquivSum n).symm (finTwoMulEquivSum n).symm =
      stdSymplecticJ (Fin n) R := by
  simpa [reindex_apply] using sympJFin_reindex n R

@[simp, grind =] theorem sympJFin_transpose : (sympJFin n R)ᵀ = -sympJFin n R := by
  rw [sympJFin_def, transpose_reindex, transpose_stdSymplecticJ, reindex_apply, submatrix_neg]; rfl

@[simp] theorem sympJFin_squared : sympJFin n R * sympJFin n R = -1 := by
  rw [sympJFin_def]
  change reindexRingEquiv R (finTwoMulEquivSum n).symm (stdSymplecticJ (Fin n) R) *
    reindexRingEquiv R (finTwoMulEquivSum n).symm (stdSymplecticJ (Fin n) R) = -1
  rw [← map_mul, stdSymplecticJ_mul_stdSymplecticJ, map_neg, map_one]

theorem sympJFin_mul_transpose : sympJFin n R * (sympJFin n R)ᵀ = 1 := by
  rw [sympJFin_transpose, mul_neg, sympJFin_squared, neg_neg]

theorem transpose_mul_sympJFin : (sympJFin n R)ᵀ * sympJFin n R = 1 := by
  rw [sympJFin_transpose, neg_mul, sympJFin_squared, neg_neg]

@[simp] theorem det_sympJFin : (sympJFin n R).det = 1 := by
  rw [sympJFin_def, reindex_apply, det_submatrix_equiv_self, det_stdSymplecticJ]

theorem isUnit_sympJFin : IsUnit (sympJFin n R) :=
  ⟨⟨sympJFin n R, -sympJFin n R, by rw [mul_neg, sympJFin_squared, neg_neg],
    by rw [neg_mul, sympJFin_squared, neg_neg]⟩, rfl⟩

theorem sympJFin_inv : (sympJFin n R)⁻¹ = -sympJFin n R :=
  inv_eq_right_inv (by rw [mul_neg, sympJFin_squared, neg_neg])

@[simp] theorem star_sympJFin [StarRing R] : star (sympJFin n R) = -sympJFin n R := by
  ext i j; rw [star_apply, Matrix.neg_apply, sympJFin_def, reindex_apply, submatrix_apply]
  simpa [star_apply, Equiv.symm_symm] using congrFun
    (congrFun (star_stdSymplecticJ (Fin n) R) (finTwoMulEquivSum n i)) (finTwoMulEquivSum n j)

theorem sympJFin_mem_unitaryGroup [StarRing R] :
    sympJFin n R ∈ unitaryGroup (Fin (2 * n)) R := by
  rw [mem_unitaryGroup_iff', star_sympJFin, neg_mul, sympJFin_squared, neg_neg]
end SympJFin

/-! ### 2. Symplectic inverse `Matrix.symplecticLeftInv` and `sympInvFin` -/

section SymplecticLeftInv

section SymplecticLeftInvProps
variable {l m p : Type*} [DecidableEq l] [DecidableEq m] [DecidableEq p]
  [Fintype l] [Fintype m] [Fintype p] {R : Type*} [CommRing R]

@[simp, grind =] theorem symplecticLeftInv_zero :
    symplecticLeftInv (0 : Matrix (l ⊕ l) (m ⊕ m) R) = 0 := by
  simp [symplecticLeftInv_def]

@[simp, grind =] theorem symplecticLeftInv_one :
    symplecticLeftInv (1 : Matrix (l ⊕ l) (l ⊕ l) R) = 1 := by
  simp [symplecticLeftInv_def]

@[simp] theorem symplecticLeftInv_add (X Y : Matrix (l ⊕ l) (m ⊕ m) R) :
    symplecticLeftInv (X + Y) = symplecticLeftInv X + symplecticLeftInv Y := by
  simp [symplecticLeftInv_def, transpose_add, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem symplecticLeftInv_neg (X : Matrix (l ⊕ l) (m ⊕ m) R) :
    symplecticLeftInv (-X) = -symplecticLeftInv X := by
  simp [symplecticLeftInv_def]

@[simp] theorem symplecticLeftInv_smul (c : R) (X : Matrix (l ⊕ l) (m ⊕ m) R) :
    symplecticLeftInv (c • X) = c • symplecticLeftInv X := by simp [symplecticLeftInv_def]

theorem symplecticLeftInv_mul (X : Matrix (l ⊕ l) (m ⊕ m) R) (Y : Matrix (m ⊕ m) (p ⊕ p) R) :
    symplecticLeftInv (X * Y) = symplecticLeftInv Y * symplecticLeftInv X := by
  rw [symplecticLeftInv_def, symplecticLeftInv_def, symplecticLeftInv_def, transpose_mul]
  calc (stdSymplecticJ p R)ᵀ * (Yᵀ * Xᵀ) * stdSymplecticJ l R
      = (stdSymplecticJ p R)ᵀ * Yᵀ *
          ((stdSymplecticJ m R * (stdSymplecticJ m R)ᵀ) * (Xᵀ * stdSymplecticJ l R)) := by
        rw [self_mul_transpose_stdSymplecticJ, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = ((stdSymplecticJ p R)ᵀ * Yᵀ * stdSymplecticJ m R) *
          ((stdSymplecticJ m R)ᵀ * Xᵀ * stdSymplecticJ l R) := by
        simp only [Matrix.mul_assoc]

@[simp, grind =] theorem symplecticLeftInv_symplecticLeftInv (X : Matrix (l ⊕ l) (m ⊕ m) R) :
    symplecticLeftInv (symplecticLeftInv X) = X := by
  rw [symplecticLeftInv_def, symplecticLeftInv_def, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, transpose_stdSymplecticJ l R]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (stdSymplecticJ l R), stdSymplecticJ_mul_stdSymplecticJ,
    Matrix.neg_mul, Matrix.one_mul, stdSymplecticJ_mul_stdSymplecticJ, Matrix.mul_neg,
    Matrix.mul_one, neg_neg]

theorem symplecticLeftInv_transpose (X : Matrix (l ⊕ l) (m ⊕ m) R) :
    symplecticLeftInv Xᵀ = (symplecticLeftInv X)ᵀ := by
  rw [symplecticLeftInv_def, symplecticLeftInv_def, transpose_mul, transpose_mul,
    transpose_transpose, transpose_transpose, Matrix.mul_assoc]

@[simp] theorem symplecticLeftInv_stdSymplecticJ :
    symplecticLeftInv (stdSymplecticJ l R) = -stdSymplecticJ l R := by
  rw [symplecticLeftInv_def, transpose_stdSymplecticJ]
  calc -stdSymplecticJ l R * -stdSymplecticJ l R * stdSymplecticJ l R
      = (stdSymplecticJ l R * stdSymplecticJ l R) * stdSymplecticJ l R := by simp
    _ = -stdSymplecticJ l R := by
        rw [stdSymplecticJ_mul_stdSymplecticJ, Matrix.neg_mul, Matrix.one_mul]

theorem symplecticLeftInv_eq_inv_of_mem_symplecticGroup {S : Matrix (l ⊕ l) (l ⊕ l) R}
    (hS : S ∈ symplecticGroup l R) : symplecticLeftInv S = S⁻¹ := by
  rw [symplecticLeftInv_def, transpose_stdSymplecticJ, stdSymplecticJ_eq_neg_J,
    SymplecticGroup.inv_eq_symplectic_inv S hS]
  simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]

end SymplecticLeftInvProps

/-- The `Fin`-indexed symplectic inverse `(sympJFin k R)ᵀ * Xᵀ * sympJFin n R`. -/
def sympInvFin {n k : ℕ} {R : Type*} [CommRing R] (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    Matrix (Fin (2 * k)) (Fin (2 * n)) R := (sympJFin k R)ᵀ * Xᵀ * sympJFin n R

theorem sympInvFin_def {n k : ℕ} {R : Type*} [CommRing R]
    (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    sympInvFin X = (sympJFin k R)ᵀ * Xᵀ * sympJFin n R := by rw [sympInvFin]

section SympInvFinProps

variable {n k r : ℕ} {R : Type*} [CommRing R]

theorem sympInvFin_reindex (X : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) R) :
    sympInvFin (X.reindex (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm) =
      (symplecticLeftInv X).reindex (finTwoMulEquivSum k).symm (finTwoMulEquivSum n).symm := by
  rw [sympInvFin_def, symplecticLeftInv_def, sympJFin_def, sympJFin_def, transpose_reindex,
    transpose_reindex, reindex_apply, reindex_apply, reindex_apply, reindex_apply,
    submatrix_mul_equiv, submatrix_mul_equiv]

@[simp, grind =] theorem sympInvFin_zero :
    sympInvFin (0 : Matrix (Fin (2 * n)) (Fin (2 * k)) R) = 0 := by simp [sympInvFin_def]

@[simp, grind =] theorem sympInvFin_one :
    sympInvFin (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) R) = 1 := by simp [sympInvFin_def]

@[simp] theorem sympInvFin_add (X Y : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    sympInvFin (X + Y) = sympInvFin X + sympInvFin Y := by
  simp [sympInvFin_def, transpose_add, Matrix.mul_add, Matrix.add_mul]

@[simp] theorem sympInvFin_neg (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    sympInvFin (-X) = -sympInvFin X := by simp [sympInvFin_def]

@[simp] theorem sympInvFin_smul (c : R) (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    sympInvFin (c • X) = c • sympInvFin X := by simp [sympInvFin_def]

theorem sympInvFin_mul (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R)
    (Y : Matrix (Fin (2 * k)) (Fin (2 * r)) R) :
    sympInvFin (X * Y) = sympInvFin Y * sympInvFin X := by
  rw [sympInvFin_def, sympInvFin_def, sympInvFin_def, transpose_mul]
  calc (sympJFin r R)ᵀ * (Yᵀ * Xᵀ) * sympJFin n R
      = (sympJFin r R)ᵀ * Yᵀ * ((sympJFin k R * (sympJFin k R)ᵀ) * (Xᵀ * sympJFin n R)) := by
        rw [sympJFin_mul_transpose, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = ((sympJFin r R)ᵀ * Yᵀ * sympJFin k R) * ((sympJFin k R)ᵀ * Xᵀ * sympJFin n R) := by
        simp only [Matrix.mul_assoc]

@[simp, grind =] theorem sympInvFin_sympInvFin (X : Matrix (Fin (2 * n)) (Fin (2 * k)) R) :
    sympInvFin (sympInvFin X) = X := by
  let X₀ := X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k)
  have hX : X = X₀.reindex (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm := by simp [X₀]
  rw [hX, sympInvFin_reindex, sympInvFin_reindex, symplecticLeftInv_symplecticLeftInv]

end SympInvFinProps

end SymplecticLeftInv

/-! ### 3. The symplectic Stiefel manifold `Matrix.symplecticStiefel` and `spStiefelFinSet` -/

section SymplecticStiefel

/-- The `Fin`-indexed real symplectic Stiefel manifold. -/
def spStiefelFinSet (n k : ℕ) : Set (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :=
  {X | Xᵀ * sympJFin n ℝ * X = sympJFin k ℝ}

theorem spStiefelFinSet_def (n k : ℕ) :
    spStiefelFinSet n k =
      {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ | Xᵀ * sympJFin n ℝ * X = sympJFin k ℝ} := by
  rw [spStiefelFinSet]

@[simp, grind =] theorem mem_spStiefelFinSet_iff {n k : ℕ}
    {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} :
    X ∈ spStiefelFinSet n k ↔ Xᵀ * sympJFin n ℝ * X = sympJFin k ℝ := by
  rw [spStiefelFinSet_def]; rfl

theorem mem_spStiefelFinSet_iff_reindex {n k : ℕ} {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} :
    X ∈ spStiefelFinSet n k ↔
      X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k) ∈
        symplecticStiefel (Fin k) (Fin n) ℝ := by
  rw [mem_spStiefelFinSet_iff, mem_symplecticStiefel_iff, reindex_apply, transpose_submatrix,
    ← sympJFin_reindex n ℝ, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    ← sympJFin_reindex k ℝ, reindex_apply]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    simpa only [submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id] using congrArg
      (fun M : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ ↦
        M.submatrix (finTwoMulEquivSum k) (finTwoMulEquivSum k)) h⟩

theorem sympInvFin_mul_eq_one_of_mem_spStiefelFinSet {n k : ℕ}
    {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} (hX : X ∈ spStiefelFinSet n k) :
    sympInvFin X * X = 1 := by
  calc sympInvFin X * X = (sympJFin k ℝ)ᵀ * (Xᵀ * sympJFin n ℝ * X) := by
        rw [sympInvFin_def]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mem_spStiefelFinSet_iff.mp hX, transpose_mul_sympJFin]

theorem isClosed_spStiefelFinSet (n k : ℕ) : IsClosed (spStiefelFinSet n k) :=
  isClosed_singleton.preimage
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

section SpProperties

variable {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l] [Fintype m]

theorem mul_symplecticLeftInv_isIdempotentElem_of_mem_symplecticStiefel
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ) :
    IsIdempotentElem (X * symplecticLeftInv X) := by
  rw [IsIdempotentElem]
  calc (X * symplecticLeftInv X) * (X * symplecticLeftInv X)
      = X * (symplecticLeftInv X * X) * symplecticLeftInv X := by
        simp only [Matrix.mul_assoc]
    _ = X * symplecticLeftInv X := by rw [symplecticLeftInv_mul_self hX, Matrix.mul_one]

theorem mul_mem_symplecticStiefel_of_mem_symplecticGroup {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    {S : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    (hS : S ∈ symplecticGroup m ℝ) : X * S ∈ symplecticStiefel m l ℝ :=
  mul_mem_symplecticStiefel hX (mem_symplecticStiefel_self_iff.mpr hS)

theorem mul_symplecticLeftInv_mul_right_of_mem_symplecticGroup (X : Matrix (l ⊕ l) (m ⊕ m) ℝ)
    {S : Matrix (m ⊕ m) (m ⊕ m) ℝ} (hS : S ∈ symplecticGroup m ℝ) :
    (X * S) * symplecticLeftInv (X * S) = X * symplecticLeftInv X := by
  have hSinv : S * S⁻¹ = 1 := by
    rw [← symplecticLeftInv_eq_inv_of_mem_symplecticGroup hS]
    exact self_mul_symplecticLeftInv_of_mem_symplecticGroup hS
  rw [symplecticLeftInv_mul, symplecticLeftInv_eq_inv_of_mem_symplecticGroup hS]
  calc X * S * (S⁻¹ * symplecticLeftInv X) = X * (S * S⁻¹) * symplecticLeftInv X := by
        simp only [Matrix.mul_assoc]
    _ = X * symplecticLeftInv X := by rw [hSinv, Matrix.mul_one]

omit [Fintype m] in
theorem posDef_transpose_mul_self_of_mem_symplecticStiefel [Finite m]
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ) :
    (Xᵀ * X).PosDef := by
  have := Fintype.ofFinite m
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    PosDef.conjTranspose_mul_self X (mulVec_injective_of_mem_symplecticStiefel hX)

theorem isUnit_transpose_mul_self_of_mem_symplecticStiefel {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) : IsUnit (Xᵀ * X) :=
  (posDef_transpose_mul_self_of_mem_symplecticStiefel hX).isUnit

theorem rank_eq_of_mem_symplecticStiefel {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) : X.rank = Fintype.card (m ⊕ m) := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj (mulVec_injective_of_mem_symplecticStiefel hX),
    Module.finrank_fintype_fun_eq_card]

end SpProperties

open scoped Matrix.Norms.Frobenius in
/-- For `[Nonempty m]` and `Fintype.card m ≤ Fintype.card l`, `Matrix.symplecticStiefel m l ℝ` is
unbounded in the Frobenius norm (`¬ BddAbove (norm '' symplecticStiefel m l ℝ)`). -/
theorem not_bddAbove_symplecticStiefel {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] [Nonempty m] (hcard : Fintype.card m ≤ Fintype.card l) :
    ¬ BddAbove (norm '' symplecticStiefel m l ℝ) := by
  rintro ⟨R, hR⟩
  obtain ⟨X, hX, hgt⟩ := exists_mem_symplecticStiefel_frobenius_norm_gt hcard R
  exact hgt.not_ge (hR ⟨X, hX, rfl⟩)

/-- `PaperLib.Matrix.spStiefelFinSet n k` is nonempty if and only if `k ≤ n`. -/
theorem nonempty_spStiefelFinSet_iff (n k : ℕ) : (spStiefelFinSet n k).Nonempty ↔ k ≤ n := by
  refine ⟨fun ⟨X, hX⟩ ↦ by
    simpa using card_le_of_mem_symplecticStiefel (mem_spStiefelFinSet_iff_reindex.mp hX),
    fun hkn ↦ ?_⟩
  obtain ⟨X₀, hX₀⟩ := (nonempty_symplecticStiefel_iff (k := Fin k) (n := Fin n) (R := ℝ)).mpr
    (by simpa using hkn)
  refine ⟨X₀.reindex (finTwoMulEquivSum n).symm (finTwoMulEquivSum k).symm, ?_⟩
  rw [mem_spStiefelFinSet_iff_reindex]; simpa using hX₀

/-- **Symplectic Witt completion**: any `X ∈ symplecticStiefel m l ℝ` together with an injection
`e : m ↪ l` extends to `S ∈ symplecticGroup l ℝ` with `S.submatrix id (Sum.map e e) = X`. -/
theorem exists_symplecticGroup_submatrix_eq_of_mem_symplecticStiefel {l m : Type*} [DecidableEq l]
    [DecidableEq m] [Fintype l] [Finite m] (e : m ↪ l) {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) :
    ∃ S ∈ symplecticGroup l ℝ, S.submatrix id (Sum.map e e) = X := by
  classical
  have := Fintype.ofFinite m
  let B := Matrix.toBilin' (J l ℝ)
  have hB_alt : B.IsAlt := fun u ↦ by
    rw [Matrix.toBilin'_apply', dotProduct, Fintype.sum_sum_type]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, J, Matrix.one_apply, mul_comm]
  have hB_nd : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.mpr (isUnit_det_J l ℝ).ne_zero
  let W := LinearMap.range X.mulVecLin
  let φ := LinearEquiv.ofInjective X.mulVecLin (mulVec_injective_of_mem_symplecticStiefel hX)
  have hBJ : ∀ u v : (m ⊕ m) → ℝ, B (φ u) (φ v) = u ⬝ᵥ (J m ℝ *ᵥ v) := fun u v ↦ by
    have hX_J : Xᵀ * J l ℝ * X = J m ℝ := mem_symplecticStiefel_iff_J.mp hX
    rw [show (φ u : (l ⊕ l) → ℝ) = X *ᵥ u from rfl, show (φ v : (l ⊕ l) → ℝ) = X *ᵥ v from rfl,
      Matrix.toBilin'_apply', ← vecMul_transpose X u, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, hX_J]
  have hW_nd : (B.restrict W).Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (B := B.restrict W)
      (fun x y h ↦ hB_alt.isRefl x y h)).2 fun z hz ↦ by
      have hu0 : J m ℝ *ᵥ φ.symm z = 0 := by
        ext j; have hj := hz (φ (Pi.single j 1))
        rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hj
        nth_rw 1 [← φ.apply_symm_apply z] at hj
        rw [hBJ, dotProduct_mulVec, dotProduct_single, mul_one,
          show J m ℝ = -(J m ℝ)ᵀ by rw [J_transpose, neg_neg], vecMul_neg, vecMul_transpose,
          Pi.neg_apply, neg_eq_zero] at hj
        exact hj
      rw [← φ.apply_symm_apply z, show φ.symm z = 0 from by simpa only [mulVec_mulVec,
        neg_J_mul_J, one_mulVec, mulVec_zero] using congrArg ((-J m ℝ) *ᵥ ·) hu0, map_zero]
  let Z := B.orthogonal W
  have hdisj : Disjoint W Z := Submodule.disjoint_def.mpr fun z hzW hzZ ↦ congrArg Subtype.val
    (hW_nd.2 ⟨z, hzW⟩ fun w ↦ (LinearMap.BilinForm.mem_orthogonal_iff.mp hzZ) w w.2)
  have hfin_W : Module.finrank ℝ W = 2 * Fintype.card m := by
    rw [← φ.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, two_mul]
  have hfin_Z : Module.finrank ℝ Z = 2 * Fintype.card l - 2 * Fintype.card m := by
    rw [LinearMap.BilinForm.finrank_orthogonal hB_nd W, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, two_mul, hfin_W]
  have hcompl : IsCompl W Z := ⟨hdisj, codisjoint_iff.mpr (Submodule.eq_top_of_finrank_eq (by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Z
    rw [hdisj.eq_bot, finrank_bot, add_zero, hfin_W, hfin_Z] at hsup
    have := card_le_of_mem_symplecticStiefel hX
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum]; omega))⟩
  have hZ_alt : (B.restrict Z).IsAlt := fun z ↦ hB_alt z
  have hZ_nd : (B.restrict Z).Nondegenerate :=
    (LinearMap.IsRefl.nondegenerate_iff_separatingLeft (B := B.restrict Z)
      (fun x y h ↦ hZ_alt.isRefl x y h)).2 fun z hz ↦ Subtype.ext (hB_nd.1 z.1 fun y ↦ by
      obtain ⟨w, hw, z', hz', rfl⟩ :=
        Submodule.mem_sup.mp (hcompl.sup_eq_top ▸ Submodule.mem_top (x := y))
      rw [map_add, hB_alt.eq_iff.mp ((LinearMap.BilinForm.mem_orthogonal_iff.mp z.2) w hw),
        zero_add]; exact hz ⟨z', hz'⟩)
  obtain ⟨r, b, hb⟩ := hZ_alt.exists_basis_toMatrix_eq_J hZ_nd
  let p := {x : l // x ∉ Set.range e}
  have hp_card : Fintype.card p + Fintype.card m = Fintype.card l := by
    have hsc := Fintype.card_congr (Equiv.Set.sumCompl (Set.range e))
    rw [Fintype.card_sum, Fintype.card_congr (Equiv.ofInjective e e.injective).symm, add_comm]
      at hsc
    simpa [p, Fintype.card_subtype] using hsc
  have hrp : r = Fintype.card p := by
    have := Module.finrank_eq_card_basis b
    rw [Fintype.card_sum, Fintype.card_fin, ← two_mul, hfin_Z] at this; omega
  let ep : p ≃ Fin r := Fintype.equivFinOfCardEq hrp.symm
  let el : m ⊕ p ≃ l := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl p)).trans
    (Equiv.Set.sumCompl (Set.range e))
  let e_sum : (m ⊕ m) ⊕ (Fin r ⊕ Fin r) ≃ l ⊕ l :=
    { toFun := Sum.elim (Sum.map (fun i ↦ el (Sum.inl i)) (fun i ↦ el (Sum.inl i)))
        (Sum.map (fun j ↦ el (Sum.inr (ep.symm j))) (fun j ↦ el (Sum.inr (ep.symm j))))
      invFun := Sum.elim
        (fun c ↦ match el.symm c with
          | Sum.inl i => Sum.inl (Sum.inl i) | Sum.inr j => Sum.inr (Sum.inl (ep j)))
        (fun c ↦ match el.symm c with
          | Sum.inl i => Sum.inl (Sum.inr i) | Sum.inr j => Sum.inr (Sum.inr (ep j)))
      left_inv := by rintro ((i | i) | (j | j)) <;> simp
      right_inv := by rintro (c | c) <;> cases h : el.symm c <;>
        simp [show c = el _ from (el.apply_symm_apply c).symm.trans (congrArg el h)] }
  let u : (m ⊕ m) ⊕ (Fin r ⊕ Fin r) → ((l ⊕ l) → ℝ) := Sum.elim X.col (fun x ↦ (b x : _))
  let S : Matrix (l ⊕ l) (l ⊕ l) ℝ := Matrix.of fun row col ↦ u (e_sum.symm col) row
  refine ⟨S, ?_, Matrix.ext fun row col ↦ ?_⟩
  · rw [SymplecticGroup.mem_iff']; ext c₁ c₂
    have hSc : ∀ c, S *ᵥ Pi.single c 1 = u (e_sum.symm c) := fun c ↦ by ext row; simp [S]
    have hdot : (Sᵀ * J l ℝ * S) c₁ c₂ = B (u (e_sum.symm c₁)) (u (e_sum.symm c₂)) := by
      calc (Sᵀ * J l ℝ * S) c₁ c₂
          = (Pi.single c₁ 1) ⬝ᵥ ((Sᵀ * J l ℝ * S) *ᵥ Pi.single c₂ 1) := by
            rw [single_dotProduct, one_mul, mulVec_single_one]; rfl
        _ = ((Pi.single c₁ 1) ᵥ* Sᵀ) ⬝ᵥ (J l ℝ *ᵥ (S *ᵥ Pi.single c₂ 1)) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
              vecMul_transpose, ← vecMul_transpose]
        _ = B (u (e_sum.symm c₁)) (u (e_sum.symm c₂)) := by
            rw [vecMul_transpose, hSc, hSc, Matrix.toBilin'_apply']
    have hJeq : J l ℝ c₁ c₂ = Sum.elim (fun x₀ ↦ Sum.elim (J m ℝ x₀) (fun _ ↦ 0))
        (fun x₁ ↦ Sum.elim (fun _ ↦ 0) (J (Fin r) ℝ x₁)) (e_sum.symm c₁) (e_sum.symm c₂) := by
      rw [← e_sum.apply_symm_apply c₁, ← e_sum.apply_symm_apply c₂]
      rcases e_sum.symm c₁ with ((i | i) | (j | j)) <;>
        rcases e_sum.symm c₂ with ((i' | i') | (j' | j')) <;>
        simp [e_sum, J, Matrix.one_apply, el.injective.eq_iff, ep.symm.injective.eq_iff]
    rw [hdot, hJeq]
    rcases e_sum.symm c₁ with x₁ | x₁ <;> rcases e_sum.symm c₂ with y₁ | y₁ <;>
      simp only [u, Sum.elim_inl, Sum.elim_inr]
    · have hcx : ∀ z, X.col z = (φ (Pi.single z 1) : (l ⊕ l) → ℝ) := fun z ↦ by
        ext row; change X row z = (X *ᵥ Pi.single z 1) row; rw [mulVec_single_one]; rfl
      rw [hcx x₁, hcx y₁, hBJ, single_dotProduct, one_mul, mulVec_single_one, col_apply]
    · exact (LinearMap.BilinForm.mem_orthogonal_iff.mp (b y₁).2) _
        ⟨Pi.single x₁ 1, by ext row; simp⟩
    · exact hB_alt.eq_iff.mp ((LinearMap.BilinForm.mem_orthogonal_iff.mp (b x₁).2) _
        ⟨Pi.single y₁ 1, by ext row; simp⟩)
    · simpa [LinearMap.BilinForm.toMatrix_apply] using congrFun (congrFun hb x₁) y₁
  · have hcol_eq : Sum.map e e col = e_sum (Sum.inl col) := by rcases col with i | i <;> rfl
    change S row (Sum.map e e col) = X row col; rw [hcol_eq]; simp [S, u]

/-- `Fin`-indexed symplectic Witt completion for `X ∈ spStiefelFinSet n k` with `k ≤ n`. -/
theorem exists_symplecticGroup_submatrix_eq_of_mem_spStiefelFinSet {n k : ℕ} (hkn : k ≤ n)
    {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} (hX : X ∈ spStiefelFinSet n k) :
    ∃ S ∈ symplecticGroup (Fin n) ℝ,
      S.submatrix id (Sum.map (Fin.castLE hkn) (Fin.castLE hkn)) =
        X.reindex (finTwoMulEquivSum n) (finTwoMulEquivSum k) :=
  exists_symplecticGroup_submatrix_eq_of_mem_symplecticStiefel
    (Fin.castLEEmb hkn) (mem_spStiefelFinSet_iff_reindex.mp hX)

end SymplecticStiefel

/-! ### 4. Tangent space, orthogonal-complement parametrization, and dimension -/

section TangentSpace

/-- The tangent space to `Matrix.symplecticStiefel m l ℝ` at `X`. -/
def spTangentSubspace {l m : Type*} [DecidableEq l] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : Submodule ℝ (Matrix (l ⊕ l) (m ⊕ m) ℝ) where
  carrier := {Z | Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z = 0}
  add_mem' {A B} hA hB := by
    change (A + B)ᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * (A + B) = 0
    have hA' : Aᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * A = 0 := hA
    have hB' : Bᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * B = 0 := hB
    rw [transpose_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add]
    calc _ = (Aᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * A) +
            (Bᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * B) := by abel
      _ = 0 := by rw [hA', hB', add_zero]
  zero_mem' := by
    change (0 : Matrix (l ⊕ l) (m ⊕ m) ℝ)ᵀ * stdSymplecticJ l ℝ * X + _ = 0; simp
  smul_mem' c {A} hA := by
    change (c • A)ᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * (c • A) = 0
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      show Aᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * A = 0 from hA, smul_zero]

theorem spTangentSubspace_def {l m : Type*} [DecidableEq l] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : (spTangentSubspace X : Set (Matrix (l ⊕ l) (m ⊕ m) ℝ)) =
      {Z | Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z = 0} := by
  rw [spTangentSubspace]; rfl

@[simp, grind =] theorem mem_spTangentSubspace_iff {l m : Type*} [DecidableEq l] [Fintype l]
    {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} :
    Z ∈ spTangentSubspace X ↔ Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z = 0 := by
  rw [spTangentSubspace]; rfl

/-- For `Z ∈ spTangentSubspace X`, `Xᵀ * stdSymplecticJ l ℝ * Z` is symmetric. -/
theorem isSymm_transpose_mul_sympJ_mul_of_mem_spTangent {l m : Type*} [DecidableEq l]
    [Fintype l] {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X) :
    (Xᵀ * stdSymplecticJ l ℝ * Z).IsSymm := by
  have htan := eq_neg_of_add_eq_zero_left (mem_spTangentSubspace_iff.mp hZ)
  calc (Xᵀ * stdSymplecticJ l ℝ * Z)ᵀ = -(Zᵀ * stdSymplecticJ l ℝ * X) := by
        simp [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = Xᵀ * stdSymplecticJ l ℝ * Z := by rw [htan, neg_neg]

/-- For `Z ∈ spTangentSubspace X`, `Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z` is symmetric. -/
theorem isSymm_transpose_mul_sympJ_transpose_mul_of_mem_spTangent {l m : Type*} [DecidableEq l]
    [Fintype l] {X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hZ : Z ∈ spTangentSubspace X) :
    (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z).IsSymm := by
  rw [transpose_stdSymplecticJ, Matrix.mul_neg, Matrix.neg_mul]
  exact (isSymm_transpose_mul_sympJ_mul_of_mem_spTangent hZ).neg

/-- Annihilation identity for the projected normal part of `Z` at
`X ∈ symplecticStiefel m l ℝ`. -/
theorem transpose_mul_sympJ_transpose_mul_self_mul {l m : Type*} [DecidableEq l]
    [DecidableEq m] [Fintype l] [Fintype m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) (Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Xᵀ * ((stdSymplecticJ l ℝ)ᵀ *
        (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z))) = 0 := by
  calc Xᵀ * ((stdSymplecticJ l ℝ)ᵀ *
          (Z - X * stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z)))
      = Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z -
          (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X) *
            (stdSymplecticJ m ℝ * (Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z)) := by
        simp only [Matrix.mul_sub, Matrix.mul_assoc]
    _ = 0 := by
        rw [show Xᵀ * (stdSymplecticJ l ℝ)ᵀ * X = -stdSymplecticJ m ℝ by
            rw [transpose_stdSymplecticJ, Matrix.mul_neg, Matrix.neg_mul,
              mem_symplecticStiefel_iff.mp hX],
          Matrix.neg_mul, ← Matrix.mul_assoc (stdSymplecticJ m ℝ),
          stdSymplecticJ_mul_stdSymplecticJ, Matrix.neg_mul, neg_neg, Matrix.one_mul, sub_self]

/-- Every `X ∈ symplecticStiefel m l ℝ` admits an orthonormal complement `X_perp`. -/
theorem exists_orthogonal_complement_of_mem_symplecticStiefel {l m : Type*} [DecidableEq l]
    [DecidableEq m] [Fintype l] [Fintype m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) :
    ∃ X_perp : Matrix (l ⊕ l) (Fin (Fintype.card (l ⊕ l) - Fintype.card (m ⊕ m))) ℝ,
      Xᵀ * X_perp = 0 ∧ X_perpᵀ * X_perp = 1 ∧
        Fintype.card (m ⊕ m) +
            Fintype.card (Fin (Fintype.card (l ⊕ l) - Fintype.card (m ⊕ m))) =
          Fintype.card (l ⊕ l) := by
  classical
  let RX := LinearMap.range X.toEuclideanLin
  have hfin_RX : Module.finrank ℝ RX = Fintype.card (m ⊕ m) := by
    rw [← X.rank_eq_finrank_range_toEuclideanLin, rank_eq_of_mem_symplecticStiefel hX]
  have hfin_orth : Module.finrank ℝ (RXᗮ) = Fintype.card (l ⊕ l) - Fintype.card (m ⊕ m) := by
    have := RX.finrank_add_finrank_orthogonal; rw [finrank_euclideanSpace, hfin_RX] at this; omega
  let d := Fintype.card (l ⊕ l) - Fintype.card (m ⊕ m)
  let b := (stdOrthonormalBasis ℝ (RXᗮ)).reindex (finCongr hfin_orth)
  let X_perp : Matrix (l ⊕ l) (Fin d) ℝ := Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (l ⊕ l)) i
  refine ⟨X_perp, ?_, ?_, ?_⟩
  · ext k j; rw [Matrix.mul_apply, Matrix.zero_apply]
    have hcol : WithLp.toLp 2 (X.col k) ∈ RX :=
      ⟨EuclideanSpace.single k 1, by ext i; simp [toLpLin_apply]⟩
    rw [← (Submodule.mem_orthogonal' _ _).mp (b j).2 _ hcol, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [X_perp, RCLike.inner_apply]
  · ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply,
      ← (orthonormal_iff_ite.mp b.orthonormal) j₁ j₂, Submodule.coe_inner, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [X_perp, RCLike.inner_apply]; ring
  · have := card_le_of_mem_symplecticStiefel hX
    simp only [Fintype.card_fin, Fintype.card_sum] at *; omega

/-- **Orthogonal complement projector identity**: `X * (Xᵀ * X)⁻¹ * Xᵀ + X_perp * X_perpᵀ = 1`. -/
theorem mul_transpose_mul_inv_add_complement_eq_one {l m p : Type*} [DecidableEq l]
    [DecidableEq m] [DecidableEq p] [Fintype l] [Fintype m] [Fintype p]
    {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : Function.Injective X.mulVec)
    {X_perp : Matrix (l ⊕ l) p ℝ} (hXO : Xᵀ * X_perp = 0) (hOO : X_perpᵀ * X_perp = 1)
    (hcard : Fintype.card (m ⊕ m) + Fintype.card p = Fintype.card (l ⊕ l)) :
    X * (Xᵀ * X)⁻¹ * Xᵀ + X_perp * X_perpᵀ = 1 := by
  have hPos : (Xᵀ * X).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self X hX
  let _ : Invertible (Xᵀ * X) := hPos.isUnit.invertible
  have hOX : X_perpᵀ * X = 0 := by
    rw [← transpose_transpose X, ← transpose_mul, hXO, transpose_zero]
  let P := (Xᵀ * X)⁻¹ * Xᵀ
  let M : Matrix (l ⊕ l) ((m ⊕ m) ⊕ p) ℝ := Matrix.of fun i j ↦ Sum.elim (X i) (X_perp i) j
  let N : Matrix ((m ⊕ m) ⊕ p) (l ⊕ l) ℝ :=
    Matrix.of fun j i ↦ Sum.elim (fun k ↦ P k i) (fun k ↦ X_perpᵀ k i) j
  have hNM : N * M = 1 := by
    ext j₁ j₂; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases j₁ with j₁ | j₁ <;> rcases j₂ with j₂ | j₂ <;>
      simp only [N, M, of_apply, Sum.elim_inl, Sum.elim_inr]
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (show P * X = 1 by rw [Matrix.mul_assoc, inv_mul_of_invertible]) j₁) j₂
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun
        (show P * X_perp = 0 by rw [Matrix.mul_assoc, hXO, Matrix.mul_zero]) j₁) j₂
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hOX j₁) j₂
    · simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hOO j₁) j₂
  let e : (m ⊕ m) ⊕ p ≃ l ⊕ l := Fintype.equivOfCardEq (by simpa [Fintype.card_sum] using hcard)
  have hM'N' : M.submatrix id e.symm * N.submatrix e.symm id = 1 := mul_eq_one_comm.mp <| by
    ext a b; rw [Matrix.mul_apply]; simp only [submatrix_apply, id_eq]
    simpa [Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using
      congrFun (congrFun hNM (e.symm a)) (e.symm b)
  ext a b; have h := congrFun (congrFun hM'N' a) b
  rw [Matrix.mul_apply] at h; simp only [submatrix_apply, id_eq] at h
  rw [e.symm.sum_comp (fun k ↦ M a k * N k b), Fintype.sum_sum_type] at h
  simpa [M, N, P, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_assoc] using h

/-- **Tangent space parametrization** via any orthogonal complement `X_perp`. -/
theorem mem_spTangentSubspace_iff_exists_symm {l m p : Type*} [DecidableEq l] [DecidableEq m]
    [DecidableEq p] [Fintype l] [Fintype m] [Fintype p] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) {X_perp : Matrix (l ⊕ l) p ℝ} (hXO : Xᵀ * X_perp = 0)
    (hOO : X_perpᵀ * X_perp = 1)
    (hcard : Fintype.card (m ⊕ m) + Fintype.card p = Fintype.card (l ⊕ l))
    (Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Z ∈ spTangentSubspace X ↔ ∃ (W : Matrix (m ⊕ m) (m ⊕ m) ℝ) (K : Matrix p (m ⊕ m) ℝ),
      W.IsSymm ∧ Z = X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K := by
  have hXJ : Xᵀ * stdSymplecticJ l ℝ * X = stdSymplecticJ m ℝ := mem_symplecticStiefel_iff.mp hX
  refine ⟨fun hZ ↦ ?_, fun ⟨W, K, hW, hZ⟩ ↦ ?_⟩
  · let W := Xᵀ * (stdSymplecticJ l ℝ)ᵀ * Z
    let K := X_perpᵀ * (stdSymplecticJ l ℝ)ᵀ * (Z - X * stdSymplecticJ m ℝ * W)
    refine ⟨W, K, isSymm_transpose_mul_sympJ_transpose_mul_of_mem_spTangent hZ, ?_⟩
    have hproj : (stdSymplecticJ l ℝ)ᵀ * (Z - X * stdSymplecticJ m ℝ * W) = X_perp * K := by
      have h1 := congrArg (· * ((stdSymplecticJ l ℝ)ᵀ * (Z - X * stdSymplecticJ m ℝ * W)))
        (mul_transpose_mul_inv_add_complement_eq_one
          (mulVec_injective_of_mem_symplecticStiefel hX) hXO hOO hcard)
      rw [Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc (X * (Xᵀ * X)⁻¹),
        transpose_mul_sympJ_transpose_mul_self_mul hX Z, Matrix.mul_zero, zero_add] at h1
      simpa [K, Matrix.mul_assoc] using h1.symm
    calc Z = X * stdSymplecticJ m ℝ * W +
            (stdSymplecticJ l ℝ * (stdSymplecticJ l ℝ)ᵀ) *
              (Z - X * stdSymplecticJ m ℝ * W) := by
          rw [self_mul_transpose_stdSymplecticJ, Matrix.one_mul, add_sub_cancel]
      _ = X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K := by
          rw [Matrix.mul_assoc (stdSymplecticJ l ℝ), hproj,
            ← Matrix.mul_assoc (stdSymplecticJ l ℝ) X_perp K]
  · subst hZ; rw [mem_spTangentSubspace_iff]
    have h1 : Xᵀ * stdSymplecticJ l ℝ *
        (X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K) = -W := by
      calc Xᵀ * stdSymplecticJ l ℝ *
            (X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K)
          = (Xᵀ * stdSymplecticJ l ℝ * X) * stdSymplecticJ m ℝ * W +
              Xᵀ * (stdSymplecticJ l ℝ * stdSymplecticJ l ℝ) * X_perp * K := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = (stdSymplecticJ m ℝ * stdSymplecticJ m ℝ) * W +
              (Xᵀ * (-1 : Matrix (l ⊕ l) (l ⊕ l) ℝ) * X_perp) * K := by
            rw [hXJ, stdSymplecticJ_mul_stdSymplecticJ l ℝ]
        _ = -W := by simp [Matrix.mul_neg, hXO]
    have htr := congrArg (fun M ↦ -Mᵀ) h1
    rw [transpose_neg, neg_neg, transpose_mul, transpose_mul, transpose_stdSymplecticJ,
      transpose_transpose, hW.eq] at htr
    rw [h1, show (X * stdSymplecticJ m ℝ * W + stdSymplecticJ l ℝ * X_perp * K)ᵀ *
        stdSymplecticJ l ℝ * X = W by
      simpa only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc] using htr,
      add_neg_cancel]

/-- The `R`-submodule of skew-symmetric `p × p` matrices `{A | Aᵀ = -A}`. -/
def skewMatrixSubmodule (p R : Type*) [CommRing R] : Submodule R (Matrix p p R) where
  carrier := {A | Aᵀ = -A}
  add_mem' {_ _} hA hB := by
    change (_ + _)ᵀ = -(_ + _)
    rw [transpose_add, show _ᵀ = -_ from hA, show _ᵀ = -_ from hB, neg_add]
  zero_mem' := by change (0 : Matrix p p R)ᵀ = -0; simp
  smul_mem' c {_} hA := by
    change (c • _)ᵀ = -(c • _); rw [transpose_smul, show _ᵀ = -_ from hA, smul_neg]

theorem skewMatrixSubmodule_def (p R : Type*) [CommRing R] :
    (skewMatrixSubmodule p R : Set (Matrix p p R)) = {A | Aᵀ = -A} := by
  rw [skewMatrixSubmodule]; rfl

@[simp, grind =] theorem mem_skewMatrixSubmodule_iff {p R : Type*} [CommRing R]
    {A : Matrix p p R} : A ∈ skewMatrixSubmodule p R ↔ Aᵀ = -A := by
  rw [skewMatrixSubmodule]; rfl

theorem mem_skewMatrixSubmodule_iff_isSkewSymm {p R : Type*} [CommRing R] {A : Matrix p p R} :
    A ∈ skewMatrixSubmodule p R ↔ A.IsSkewSymm := by
  rw [mem_skewMatrixSubmodule_iff, isSkewSymm_iff]

private def symmMatrixSubmodule (p R : Type*) [CommRing R] : Submodule R (Matrix p p R) where
  carrier := {A | A.IsSymm}; add_mem' hA hB := IsSymm.add hA hB
  zero_mem' := isSymm_zero; smul_mem' c _ hA := IsSymm.smul hA c

private theorem finrank_skewMatrixSubmodule (p : Type*) [Fintype p] :
    Module.finrank ℝ (skewMatrixSubmodule p ℝ) = Fintype.card p * (Fintype.card p - 1) / 2 := by
  classical
  let e : symmMatrixSubmodule p ℝ ≃ₗ[ℝ] (Sym2 p → ℝ) :=
    { toFun := fun A ↦ Sym2.lift ⟨fun i j ↦ A.1 i j, fun i j ↦ A.2.apply j i⟩
      invFun := fun f ↦ ⟨Matrix.of fun i j ↦ f s(i, j), IsSymm.ext fun i j ↦ by simp [Sym2.eq_swap]⟩
      left_inv := fun A ↦ Subtype.ext (Matrix.ext fun i j ↦ by simp)
      right_inv := fun f ↦ funext fun q ↦ by induction q using Sym2.ind with | _ i j => simp
      map_add' := fun A B ↦ funext fun q ↦ by induction q using Sym2.ind with | _ i j => simp
      map_smul' := fun c A ↦ funext fun q ↦ by induction q using Sym2.ind with | _ i j => simp }
  have hcompl : IsCompl (symmMatrixSubmodule p ℝ) (skewMatrixSubmodule p ℝ) :=
    ⟨Submodule.disjoint_def.mpr fun A hS hK ↦ Matrix.ext fun i j ↦ eq_zero_of_neg_eq
      (congrFun (congrFun (Eq.trans hS.symm hK) i) j).symm,
     codisjoint_iff.mpr (eq_top_iff.mpr fun M _ ↦ Submodule.mem_sup.mpr
      ⟨(1/2 : ℝ) • (M + Mᵀ), by
        change ((1 / 2 : ℝ) • (M + Mᵀ)).IsSymm
        rw [IsSymm, transpose_smul, transpose_add, transpose_transpose, add_comm],
       (1/2 : ℝ) • (M - Mᵀ), by rw [mem_skewMatrixSubmodule_iff, transpose_smul, transpose_sub,
         transpose_transpose, ← neg_sub, smul_neg], by ext i j; simp; ring⟩)⟩
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Module.finrank_self, smul_eq_mul, mul_one, Sym2.card, Nat.choose_two_right,
    Nat.add_sub_cancel, Module.finrank_matrix, Module.finrank_self, mul_one] at hsum
  obtain ⟨a, ha⟩ := Nat.even_mul_succ_self (Fintype.card p)
  obtain ⟨b, hb⟩ := Nat.even_mul_pred_self (Fintype.card p)
  have ha' : (Fintype.card p + 1) * Fintype.card p = 2 * a := by linarith
  have hb' : Fintype.card p * (Fintype.card p - 1) = 2 * b := by linarith
  rw [ha', Nat.mul_div_right _ (by decide)] at hsum
  rw [hb', Nat.mul_div_right _ (by decide)]
  rcases Nat.eq_zero_or_pos (Fintype.card p) with hp | hp
  · rw [hp] at ha' hb' hsum
    obtain rfl : a = 0 := by linarith
    obtain rfl : b = 0 := by linarith
    omega
  · have : 2 * (a + b) = 2 * (Fintype.card p * Fintype.card p) := by
      rw [mul_add, ← ha', ← hb']
      calc (Fintype.card p + 1) * Fintype.card p + Fintype.card p * (Fintype.card p - 1)
          = Fintype.card p * (Fintype.card p + (Fintype.card p - 1 + 1)) := by ring
        _ = 2 * (Fintype.card p * Fintype.card p) := by rw [Nat.sub_add_cancel hp]; ring
    omega

/-- The linearized symplectic Stiefel constraint map. -/
def spTangentConstraintLin {l m : Type*} [DecidableEq l] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    Matrix (l ⊕ l) (m ⊕ m) ℝ →ₗ[ℝ] skewMatrixSubmodule (m ⊕ m) ℝ where
  toFun Z := ⟨Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z, by
    rw [mem_skewMatrixSubmodule_iff, transpose_add, transpose_mul, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, transpose_stdSymplecticJ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_rev, add_comm]⟩
  map_add' A B := Subtype.ext <| by
    change (A + B)ᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * (A + B) =
      (Aᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * A) +
        (Bᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * B)
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c Z := Subtype.ext <| by
    change (c • Z)ᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * (c • Z) =
      c • (Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z)
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem spTangentConstraintLin_def {l m : Type*} [DecidableEq l] [Fintype l]
    (X Z : Matrix (l ⊕ l) (m ⊕ m) ℝ) : (spTangentConstraintLin X Z : Matrix (m ⊕ m) (m ⊕ m) ℝ) =
      Zᵀ * stdSymplecticJ l ℝ * X + Xᵀ * stdSymplecticJ l ℝ * Z := by
  rw [spTangentConstraintLin]; rfl

theorem ker_spTangentConstraintLin {l m : Type*} [DecidableEq l] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    LinearMap.ker (spTangentConstraintLin X) = spTangentSubspace X := by
  ext Z; simp [LinearMap.mem_ker, Subtype.ext_iff, spTangentConstraintLin_def]

theorem spTangentConstraintLin_rightInverse {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ} (hX : X ∈ symplecticStiefel m l ℝ)
    (A : skewMatrixSubmodule (m ⊕ m) ℝ) :
    spTangentConstraintLin X (-(1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * A.1)) = A := by
  apply Subtype.ext
  have h1 : Xᵀ * stdSymplecticJ l ℝ * (X * stdSymplecticJ m ℝ * A.1) = -A.1 := by
    calc Xᵀ * stdSymplecticJ l ℝ * (X * stdSymplecticJ m ℝ * A.1)
        = (Xᵀ * stdSymplecticJ l ℝ * X) * stdSymplecticJ m ℝ * A.1 := by
          simp only [Matrix.mul_assoc]
      _ = -A.1 := by
          rw [mem_symplecticStiefel_iff.mp hX, stdSymplecticJ_mul_stdSymplecticJ, Matrix.neg_mul,
            Matrix.one_mul]
  have h2 : (-A.1 * (-stdSymplecticJ m ℝ * Xᵀ)) * stdSymplecticJ l ℝ * X = -A.1 := by
    calc (-A.1 * (-stdSymplecticJ m ℝ * Xᵀ)) * stdSymplecticJ l ℝ * X
        = A.1 * stdSymplecticJ m ℝ * (Xᵀ * stdSymplecticJ l ℝ * X) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -A.1 := by
          rw [mem_symplecticStiefel_iff.mp hX, Matrix.mul_assoc, stdSymplecticJ_mul_stdSymplecticJ,
            Matrix.mul_neg, Matrix.mul_one]
  rw [spTangentConstraintLin_def, transpose_smul, transpose_mul, transpose_mul,
    transpose_stdSymplecticJ, mem_skewMatrixSubmodule_iff.mp A.2, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_add, h1, h2, ← two_smul ℝ (-A.1), smul_neg, neg_smul, smul_neg,
    neg_neg, smul_smul]
  norm_num

theorem surjective_spTangentConstraintLin {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Finite m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) :
    Function.Surjective (spTangentConstraintLin X) := by
  have := Fintype.ofFinite m
  exact fun A ↦
    ⟨-(1 / 2 : ℝ) • (X * stdSymplecticJ m ℝ * A.1), spTangentConstraintLin_rightInverse hX A⟩

/-- **Exact dimension of the symplectic Stiefel tangent space**. -/
theorem finrank_spTangentSubspace {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) :
    Module.finrank ℝ (spTangentSubspace X) =
      4 * Fintype.card l * Fintype.card m - Fintype.card m * (2 * Fintype.card m - 1) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (spTangentConstraintLin X)
  rw [LinearMap.range_eq_top.mpr (surjective_spTangentConstraintLin hX), finrank_top,
    ker_spTangentConstraintLin, finrank_skewMatrixSubmodule, Module.finrank_matrix,
    Fintype.card_sum, Fintype.card_sum, Module.finrank_self, mul_one,
    show (Fintype.card m + Fintype.card m) * (Fintype.card m + Fintype.card m - 1) / 2 =
      Fintype.card m * (2 * Fintype.card m - 1) by
        rw [← two_mul, mul_assoc, Nat.mul_div_right _ (by decide)],
    show (Fintype.card l + Fintype.card l) * (Fintype.card m + Fintype.card m) =
      4 * Fintype.card l * Fintype.card m by ring] at hrn
  have := card_le_of_mem_symplecticStiefel hX; omega

end TangentSpace

/-! ### 5. Smooth embedded submanifold structure -/

section EmbeddedSubmanifold

namespace SymplecticStiefel

open scoped Topology Matrix.Norms.Frobenius in
/-- Scoped `TopologicalSpace` instance on real matrices matching
`Matrix.frobeniusNormedAddCommGroup` at `instances` transparency (since
`instTopologicalSpaceMatrix._aux_1` is not `@[instance_reducible]`). -/
noncomputable abbrev instTopologicalSpaceMatrixFrobenius
    (a b : Type*) [Fintype a] [Fintype b] : TopologicalSpace (Matrix a b ℝ) :=
  (Matrix.frobeniusNormedAddCommGroup (m := a) (n := b) (α := ℝ)).toUniformSpace.toTopologicalSpace

attribute [scoped instance] instTopologicalSpaceMatrixFrobenius

end SymplecticStiefel

open scoped SymplecticStiefel

private lemma sympForm_sub_skew {a b : Type*} [Fintype a]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) (J₂ : Matrix b b ℝ) (hJ₂ : J₂ᵀ = -J₂)
    (X : Matrix a b ℝ) : Xᵀ * J₁ * X - J₂ ∈ skewMatrixSubmodule b ℝ := by
  rw [mem_skewMatrixSubmodule_iff, transpose_sub, transpose_mul, transpose_mul,
    transpose_transpose, hJ₁, hJ₂]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel

private lemma sympForm_bilin_skew {a b : Type*} [Fintype a]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) (A B : Matrix a b ℝ) :
    (1 / 2 : ℝ) • (Aᵀ * J₁ * B + Bᵀ * J₁ * A) ∈ skewMatrixSubmodule b ℝ := by
  rw [mem_skewMatrixSubmodule_iff, transpose_smul, transpose_add, transpose_mul,
    transpose_mul, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, hJ₁]
  simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, ← neg_add, smul_neg, add_comm]

private noncomputable def sympFormBilinFun {a b : Type*} [Fintype a]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) (A B : Matrix a b ℝ) : skewMatrixSubmodule b ℝ :=
  ⟨(1 / 2 : ℝ) • (Aᵀ * J₁ * B + Bᵀ * J₁ * A), sympForm_bilin_skew J₁ hJ₁ A B⟩

open scoped Matrix.Norms.Frobenius in
private lemma isBoundedBilinearMap_sympFormBilinFun {a b : Type*} [Fintype a] [Fintype b]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix a b ℝ × Matrix a b ℝ ↦ sympFormBilinFun J₁ hJ₁ p.1 p.2) where
  add_left x₁ x₂ y := Subtype.ext <| by
    simp only [sympFormBilinFun, Submodule.coe_add, transpose_add, Matrix.add_mul,
      Matrix.mul_add, smul_add]; abel_nf
  smul_left c x y := Subtype.ext <| by
    simp only [sympFormBilinFun, Submodule.coe_smul, transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, smul_comm c]
  add_right x y₁ y₂ := Subtype.ext <| by
    simp only [sympFormBilinFun, Submodule.coe_add, transpose_add, Matrix.mul_add,
      Matrix.add_mul, smul_add]; abel_nf
  smul_right c x y := Subtype.ext <| by
    simp only [sympFormBilinFun, Submodule.coe_smul, transpose_smul, Matrix.mul_smul,
      Matrix.smul_mul, ← smul_add, smul_comm c]
  bound := by
    refine ⟨‖J₁‖ + 1, by positivity, fun x y ↦ ?_⟩
    change ‖(1 / 2 : ℝ) • (xᵀ * J₁ * y + yᵀ * J₁ * x)‖ ≤ (‖J₁‖ + 1) * ‖x‖ * ‖y‖
    have hxy : ‖xᵀ * J₁ * y‖ ≤ ‖x‖ * ‖J₁‖ * ‖y‖ :=
      (Matrix.frobenius_norm_mul (xᵀ * J₁) y).trans
        (mul_le_mul_of_nonneg_right
          ((Matrix.frobenius_norm_mul xᵀ J₁).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
          (norm_nonneg y))
    have hyx : ‖yᵀ * J₁ * x‖ ≤ ‖y‖ * ‖J₁‖ * ‖x‖ :=
      (Matrix.frobenius_norm_mul (yᵀ * J₁) x).trans
        (mul_le_mul_of_nonneg_right
          ((Matrix.frobenius_norm_mul yᵀ J₁).trans_eq (by rw [Matrix.frobenius_norm_transpose]))
          (norm_nonneg x))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hadd := norm_add_le (xᵀ * J₁ * y) (yᵀ * J₁ * x)
    have hnx := norm_nonneg x
    have hny := norm_nonneg y
    nlinarith

open scoped Topology Matrix.Norms.Frobenius in
private lemma sympFormMap_contDiff {a b : Type*} [Fintype a] [Fintype b]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) (J₂ : Matrix b b ℝ) (hJ₂ : J₂ᵀ = -J₂) :
    ContDiff ℝ ⊤ (fun X : Matrix a b ℝ ↦
      (⟨Xᵀ * J₁ * X - J₂, sympForm_sub_skew J₁ hJ₁ J₂ hJ₂ X⟩ :
        skewMatrixSubmodule b ℝ)) := by
  let hB := isBoundedBilinearMap_sympFormBilinFun (b := b) J₁ hJ₁
  have heq : (fun X : Matrix a b ℝ ↦
      (⟨Xᵀ * J₁ * X - J₂, sympForm_sub_skew J₁ hJ₁ J₂ hJ₂ X⟩ :
        skewMatrixSubmodule b ℝ)) =
      fun X ↦ sympFormBilinFun J₁ hJ₁ X X - ⟨J₂, by rw [mem_skewMatrixSubmodule_iff, hJ₂]⟩ := by
    ext X i j
    simp only [sympFormBilinFun, Submodule.coe_sub, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  rw [heq]
  exact (hB.contDiff.comp (contDiff_id.prodMk contDiff_id)).sub contDiff_const

open scoped Topology Matrix.Norms.Frobenius Manifold in
private lemma sympFormMap_hasMFDerivAt {a b : Type*} [Fintype a] [Fintype b]
    (J₁ : Matrix a a ℝ) (hJ₁ : J₁ᵀ = -J₁) (J₂ : Matrix b b ℝ) (hJ₂ : J₂ᵀ = -J₂)
    (X : Matrix a b ℝ) (L : Matrix a b ℝ →ₗ[ℝ] skewMatrixSubmodule b ℝ)
    (hL : ∀ Z, (L Z : Matrix b b ℝ) = Zᵀ * J₁ * X + Xᵀ * J₁ * Z) :
    HasMFDerivAt 𝓘(ℝ, Matrix a b ℝ) 𝓘(ℝ, skewMatrixSubmodule b ℝ)
      (fun Y : Matrix a b ℝ ↦
        (⟨Yᵀ * J₁ * Y - J₂, sympForm_sub_skew J₁ hJ₁ J₂ hJ₂ Y⟩ :
          skewMatrixSubmodule b ℝ)) X L.toContinuousLinearMap := by
  let hB := isBoundedBilinearMap_sympFormBilinFun (b := b) J₁ hJ₁
  have heq : (fun Y : Matrix a b ℝ ↦
      (⟨Yᵀ * J₁ * Y - J₂, sympForm_sub_skew J₁ hJ₁ J₂ hJ₂ Y⟩ :
        skewMatrixSubmodule b ℝ)) =
      fun Y ↦ sympFormBilinFun J₁ hJ₁ Y Y - ⟨J₂, by rw [mem_skewMatrixSubmodule_iff, hJ₂]⟩ := by
    ext Y i j
    simp only [sympFormBilinFun, Submodule.coe_sub, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, smul_eq_mul]
    ring
  rw [heq]
  let dDiag : Matrix a b ℝ →L[ℝ] Matrix a b ℝ × Matrix a b ℝ :=
    (ContinuousLinearMap.id ℝ (Matrix a b ℝ)).prod (ContinuousLinearMap.id ℝ (Matrix a b ℝ))
  have hDiag : HasFDerivAt (fun Y : Matrix a b ℝ ↦ (Y, Y)) dDiag X :=
    (hasFDerivAt_id X).prodMk (hasFDerivAt_id X)
  have hB' : HasFDerivAt (fun Y : Matrix a b ℝ ↦ sympFormBilinFun J₁ hJ₁ Y Y)
      ((hB.deriv (X, X)).comp dDiag) X :=
    HasFDerivAt.comp (f := fun Y : Matrix a b ℝ ↦ (Y, Y)) X (hB.hasFDerivAt (X, X)) hDiag
  refine HasFDerivAt.hasMFDerivAt ((hB'.sub_const _).congr_fderiv ?_)
  ext Z i j
  rw [ContinuousLinearMap.comp_apply, IsBoundedBilinearMap.deriv_apply]
  simp only [dDiag, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    sympFormBilinFun, Submodule.coe_add, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    LinearMap.coe_toContinuousLinearMap']
  rw [hL Z]
  simp only [Matrix.add_apply]; ring

/-- The symplectic constraint map `X ↦ Xᵀ * stdSymplecticJ l ℝ * X - stdSymplecticJ m ℝ` valued in
`skewMatrixSubmodule (m ⊕ m) ℝ`, whose zero fiber is `Matrix.symplecticStiefel m l ℝ`. -/
def spConstraintMap {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) : skewMatrixSubmodule (m ⊕ m) ℝ :=
  ⟨Xᵀ * stdSymplecticJ l ℝ * X - stdSymplecticJ m ℝ, by
    rw [mem_skewMatrixSubmodule_iff, transpose_sub, transpose_mul, transpose_mul,
      transpose_transpose, transpose_stdSymplecticJ, transpose_stdSymplecticJ]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel⟩

theorem spConstraintMap_def {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l]
    (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    (spConstraintMap X : Matrix (m ⊕ m) (m ⊕ m) ℝ) =
      Xᵀ * stdSymplecticJ l ℝ * X - stdSymplecticJ m ℝ := by
  rw [spConstraintMap]

theorem preimage_zero_spConstraintMap {l m : Type*} [DecidableEq l] [DecidableEq m] [Fintype l] :
    (spConstraintMap (l := l) (m := m)) ⁻¹' {0} = symplecticStiefel m l ℝ := by
  ext X
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, spConstraintMap_def,
    Submodule.coe_zero, sub_eq_zero, mem_symplecticStiefel_iff]

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- `PaperLib.Matrix.spConstraintMap` is smooth (`C^∞`). -/
theorem contDiff_spConstraintMap {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] :
    ContDiff ℝ ⊤ (spConstraintMap (l := l) (m := m)) :=
  sympFormMap_contDiff (stdSymplecticJ l ℝ) (transpose_stdSymplecticJ l ℝ)
    (stdSymplecticJ m ℝ) (transpose_stdSymplecticJ m ℝ)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- The manifold Fréchet derivative of `spConstraintMap` at `X` is `spTangentConstraintLin X`. -/
theorem hasMFDerivAt_spConstraintMap {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] (X : Matrix (l ⊕ l) (m ⊕ m) ℝ) :
    HasMFDerivAt 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ) 𝓘(ℝ, skewMatrixSubmodule (m ⊕ m) ℝ)
      (spConstraintMap (l := l) (m := m)) X (spTangentConstraintLin X).toContinuousLinearMap :=
  sympFormMap_hasMFDerivAt (stdSymplecticJ l ℝ) (transpose_stdSymplecticJ l ℝ)
    (stdSymplecticJ m ℝ) (transpose_stdSymplecticJ m ℝ) X (spTangentConstraintLin X)
    (spTangentConstraintLin_def X)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- `0` is a regular value of `PaperLib.Matrix.spConstraintMap`. -/
theorem isRegularValue_spConstraintMap {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ)
      𝓘(ℝ, skewMatrixSubmodule (m ⊕ m) ℝ) (spConstraintMap (l := l) (m := m)) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro X hX
  rw [TauCeti.isRegularPoint_iff, (hasMFDerivAt_spConstraintMap X).mfderiv]
  exact surjective_spTangentConstraintLin
    ((preimage_zero_spConstraintMap (l := l) (m := m)) ▸ hX)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- **`Matrix.symplecticStiefel m l ℝ` is a `C^∞` embedded submanifold** of
`Matrix (l ⊕ l) (m ⊕ m) ℝ` of dimension
`4 * Fintype.card l * Fintype.card m - Fintype.card m * (2 * Fintype.card m - 1)`. -/
theorem isEmbeddedSubmanifold_symplecticStiefel (l m : Type*) [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ) ⊤
      (4 * Fintype.card l * Fintype.card m - Fintype.card m * (2 * Fintype.card m - 1))
      (symplecticStiefel m l ℝ) := by
  have hfinE : Module.finrank ℝ (Matrix (l ⊕ l) (m ⊕ m) ℝ) =
      4 * Fintype.card l * Fintype.card m := by
    rw [Module.finrank_matrix, Fintype.card_sum, Fintype.card_sum, Module.finrank_self, mul_one]
    ring
  have hfinF : Module.finrank ℝ (skewMatrixSubmodule (m ⊕ m) ℝ) =
      Fintype.card m * (2 * Fintype.card m - 1) := by
    rw [finrank_skewMatrixSubmodule, Fintype.card_sum, ← two_mul, mul_assoc,
      Nat.mul_div_right _ (by decide)]
  by_cases hcard : Fintype.card m ≤ Fintype.card l
  · have hdim : Module.finrank ℝ (skewMatrixSubmodule (m ⊕ m) ℝ) ≤
        Module.finrank ℝ (Matrix (l ⊕ l) (m ⊕ m) ℝ) := by
      rw [hfinF, hfinE]
      calc Fintype.card m * (2 * Fintype.card m - 1) ≤ Fintype.card m * (4 * Fintype.card l) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 4 * Fintype.card l * Fintype.card m := by ring
    have hreg := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ))
      (J := 𝓘(ℝ, skewMatrixSubmodule (m ⊕ m) ℝ)) (r := ⊤)
      le_top (contDiff_spConstraintMap (l := l) (m := m)).contMDiff
      BoundarylessManifold.isInteriorPoint
      (isRegularValue_spConstraintMap (l := l) (m := m)) hdim
    rwa [preimage_zero_spConstraintMap, hfinE, hfinF] at hreg
  · have hempty : symplecticStiefel m l ℝ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦
      hcard (card_le_of_mem_symplecticStiefel hX)
    rw [hempty]
    exact Manifold.isEmbeddedSubmanifold_empty _ ⊤ (by rw [hfinE]; omega)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- Induced `C^∞` `ChartedSpace` and `IsManifold` structure on `Matrix.symplecticStiefel m l ℝ`
with smooth-embedding inclusion into `Matrix (l ⊕ l) (m ⊕ m) ℝ`. -/
theorem exists_inducedManifold_symplecticStiefel (l m : Type*) [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] :
    ∃ C : ChartedSpace
        (Fin (4 * Fintype.card l * Fintype.card m -
          Fintype.card m * (2 * Fintype.card m - 1)) → ℝ)
        (symplecticStiefel m l ℝ),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (4 * Fintype.card l * Fintype.card m -
          Fintype.card m * (2 * Fintype.card m - 1)) → ℝ) ⊤ (symplecticStiefel m l ℝ) ∧
        Manifold.IsSmoothEmbedding
          𝓘(ℝ, Fin (4 * Fintype.card l * Fintype.card m -
            Fintype.card m * (2 * Fintype.card m - 1)) → ℝ)
          𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ) ⊤
          (Subtype.val : symplecticStiefel m l ℝ → Matrix (l ⊕ l) (m ⊕ m) ℝ) :=
  (isEmbeddedSubmanifold_symplecticStiefel l m).exists_inducedManifold_smoothEmbedding

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- Intrinsic submanifold tangent space of `Matrix.symplecticStiefel m l ℝ` at `X` coincides with
`PaperLib.Matrix.spTangentSubspace X` under `NormedSpace.fromTangentSpace X`. -/
theorem submanifoldTangentSubspace_symplecticStiefel {l m : Type*} [DecidableEq l] [DecidableEq m]
    [Fintype l] [Fintype m] {X : Matrix (l ⊕ l) (m ⊕ m) ℝ}
    (hX : X ∈ symplecticStiefel m l ℝ) :
    (Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ)
        (symplecticStiefel m l ℝ) X).map (NormedSpace.fromTangentSpace X).toLinearMap =
      spTangentSubspace X := by
  have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue
    (I := 𝓘(ℝ, Matrix (l ⊕ l) (m ⊕ m) ℝ))
    (J := 𝓘(ℝ, skewMatrixSubmodule (m ⊕ m) ℝ)) (r := ⊤)
    le_top (contDiff_spConstraintMap (l := l) (m := m)).contMDiff
    BoundarylessManifold.isInteriorPoint
    (isRegularValue_spConstraintMap (l := l) (m := m))
    (show X ∈ spConstraintMap ⁻¹' {0} by simpa [preimage_zero_spConstraintMap] using hX)
  rw [preimage_zero_spConstraintMap] at hker
  rw [hker]
  ext Z
  simp only [Submodule.mem_map, LinearMap.mem_ker]
  rw [(hasMFDerivAt_spConstraintMap X).mfderiv]
  constructor
  · rintro ⟨v, hv, hvZ⟩
    have hv' : (NormedSpace.fromTangentSpace X) v = Z := hvZ
    have hv0 : spTangentConstraintLin X Z = 0 := by
      rw [← hv']
      exact hv
    rw [← LinearMap.mem_ker, ker_spTangentConstraintLin] at hv0
    exact hv0
  · intro hZ
    refine ⟨(NormedSpace.fromTangentSpace X).symm Z, ?_,
      (NormedSpace.fromTangentSpace X).apply_symm_apply Z⟩
    change spTangentConstraintLin X ((NormedSpace.fromTangentSpace X)
      ((NormedSpace.fromTangentSpace X).symm Z)) = 0
    rw [ContinuousLinearEquiv.apply_symm_apply, ← LinearMap.mem_ker, ker_spTangentConstraintLin]
    exact hZ

/-- The `Fin`-indexed symplectic constraint map `X ↦ Xᵀ * sympJFin n ℝ * X - sympJFin k ℝ`
valued in `skewMatrixSubmodule (Fin (2 * k)) ℝ`. -/
def spConstraintFinMap {n k : ℕ} (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    skewMatrixSubmodule (Fin (2 * k)) ℝ :=
  ⟨Xᵀ * sympJFin n ℝ * X - sympJFin k ℝ, by
    rw [mem_skewMatrixSubmodule_iff, transpose_sub, transpose_mul, transpose_mul,
      transpose_transpose, sympJFin_transpose, sympJFin_transpose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel⟩

theorem spConstraintFinMap_def {n k : ℕ} (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    (spConstraintFinMap X : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) =
      Xᵀ * sympJFin n ℝ * X - sympJFin k ℝ := by rw [spConstraintFinMap]

theorem preimage_zero_spConstraintFinMap {n k : ℕ} :
    (spConstraintFinMap (n := n) (k := k)) ⁻¹' {0} = spStiefelFinSet n k := by
  ext X
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, spConstraintFinMap_def,
    Submodule.coe_zero, sub_eq_zero, mem_spStiefelFinSet_iff]

/-- The linearized `Fin`-indexed symplectic Stiefel constraint map. -/
def spTangentConstraintFinLin {n k : ℕ} (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ →ₗ[ℝ] skewMatrixSubmodule (Fin (2 * k)) ℝ where
  toFun Z := ⟨Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z, by
    rw [mem_skewMatrixSubmodule_iff, transpose_add, transpose_mul, transpose_mul, transpose_mul,
      transpose_mul, transpose_transpose, transpose_transpose, sympJFin_transpose]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, neg_add_rev, add_comm]⟩
  map_add' A B := Subtype.ext <| by
    change (A + B)ᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * (A + B) =
      (Aᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * A) +
        (Bᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * B)
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  map_smul' c Z := Subtype.ext <| by
    change (c • Z)ᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * (c • Z) =
      c • (Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z)
    rw [transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add]

theorem spTangentConstraintFinLin_def {n k : ℕ}
    (X Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    (spTangentConstraintFinLin X Z : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) =
      Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z := by
  rw [spTangentConstraintFinLin]; rfl

theorem surjective_spTangentConstraintFinLin {n k : ℕ}
    {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} (hX : X ∈ spStiefelFinSet n k) :
    Function.Surjective (spTangentConstraintFinLin X) := by
  intro A
  refine ⟨-(1 / 2 : ℝ) • (X * sympJFin k ℝ * A.1), Subtype.ext ?_⟩
  have h1 : Xᵀ * sympJFin n ℝ * (X * sympJFin k ℝ * A.1) = -A.1 := by
    calc Xᵀ * sympJFin n ℝ * (X * sympJFin k ℝ * A.1)
        = (Xᵀ * sympJFin n ℝ * X) * sympJFin k ℝ * A.1 := by simp only [Matrix.mul_assoc]
      _ = -A.1 := by rw [mem_spStiefelFinSet_iff.mp hX, sympJFin_squared, Matrix.neg_mul,
          Matrix.one_mul]
  have h2 : (-A.1 * (-sympJFin k ℝ * Xᵀ)) * sympJFin n ℝ * X = -A.1 := by
    calc (-A.1 * (-sympJFin k ℝ * Xᵀ)) * sympJFin n ℝ * X
        = A.1 * sympJFin k ℝ * (Xᵀ * sympJFin n ℝ * X) := by
          simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      _ = -A.1 := by rw [mem_spStiefelFinSet_iff.mp hX, Matrix.mul_assoc, sympJFin_squared,
          Matrix.mul_neg, Matrix.mul_one]
  rw [spTangentConstraintFinLin_def, transpose_smul, transpose_mul, transpose_mul,
    sympJFin_transpose, mem_skewMatrixSubmodule_iff.mp A.2, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, ← smul_add, h1, h2, ← two_smul ℝ (-A.1), smul_neg, neg_smul, smul_neg,
    neg_neg, smul_smul]
  norm_num

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- `PaperLib.Matrix.spConstraintFinMap` is smooth (`C^∞`). -/
theorem contDiff_spConstraintFinMap {n k : ℕ} :
    ContDiff ℝ ⊤ (spConstraintFinMap (n := n) (k := k)) :=
  sympFormMap_contDiff (sympJFin n ℝ) (sympJFin_transpose n ℝ) (sympJFin k ℝ)
    (sympJFin_transpose k ℝ)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- The manifold Fréchet derivative of `spConstraintFinMap` at `X` is
`spTangentConstraintFinLin X`. -/
theorem hasMFDerivAt_spConstraintFinMap {n k : ℕ}
    (X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    HasMFDerivAt 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ)
      𝓘(ℝ, skewMatrixSubmodule (Fin (2 * k)) ℝ)
      (spConstraintFinMap (n := n) (k := k)) X
      (spTangentConstraintFinLin X).toContinuousLinearMap :=
  sympFormMap_hasMFDerivAt (sympJFin n ℝ) (sympJFin_transpose n ℝ) (sympJFin k ℝ)
    (sympJFin_transpose k ℝ) X (spTangentConstraintFinLin X) (spTangentConstraintFinLin_def X)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- `0` is a regular value of `PaperLib.Matrix.spConstraintFinMap`. -/
theorem isRegularValue_spConstraintFinMap {n k : ℕ} :
    TauCeti.IsRegularValue 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ)
      𝓘(ℝ, skewMatrixSubmodule (Fin (2 * k)) ℝ) (spConstraintFinMap (n := n) (k := k)) 0 := by
  rw [TauCeti.isRegularValue_iff]
  intro X hX
  rw [TauCeti.isRegularPoint_iff, (hasMFDerivAt_spConstraintFinMap X).mfderiv]
  exact surjective_spTangentConstraintFinLin (preimage_zero_spConstraintFinMap ▸ hX)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- **`PaperLib.Matrix.spStiefelFinSet n k` is a `C^∞` embedded submanifold** of
`Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ` of dimension `4 * n * k - k * (2 * k - 1)`. -/
theorem isEmbeddedSubmanifold_spStiefelFinSet (n k : ℕ) :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) ⊤
      (4 * n * k - k * (2 * k - 1)) (spStiefelFinSet n k) := by
  have hfinE : Module.finrank ℝ (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) = 4 * n * k := by
    rw [Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
    ring
  have hfinF : Module.finrank ℝ (skewMatrixSubmodule (Fin (2 * k)) ℝ) = k * (2 * k - 1) := by
    rw [finrank_skewMatrixSubmodule, Fintype.card_fin, mul_assoc, Nat.mul_div_right _ (by decide)]
  by_cases hkn : k ≤ n
  · have hdim : Module.finrank ℝ (skewMatrixSubmodule (Fin (2 * k)) ℝ) ≤
        Module.finrank ℝ (Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) := by
      rw [hfinF, hfinE]
      calc k * (2 * k - 1) ≤ k * (4 * n) := Nat.mul_le_mul_left _ (by omega)
        _ = 4 * n * k := by ring
    have hreg := Manifold.isEmbeddedSubmanifold_preimage_regularValue
      (I := 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ))
      (J := 𝓘(ℝ, skewMatrixSubmodule (Fin (2 * k)) ℝ)) (r := ⊤)
      le_top (contDiff_spConstraintFinMap (n := n) (k := k)).contMDiff
      BoundarylessManifold.isInteriorPoint
      (isRegularValue_spConstraintFinMap (n := n) (k := k)) hdim
    rwa [preimage_zero_spConstraintFinMap, hfinE, hfinF] at hreg
  · have hempty : spStiefelFinSet n k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦
      hkn ((nonempty_spStiefelFinSet_iff n k).mp ⟨X, hX⟩)
    rw [hempty]
    exact Manifold.isEmbeddedSubmanifold_empty _ ⊤ (by rw [hfinE]; omega)

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- Induced `C^∞` `ChartedSpace` and `IsManifold` structure on `spStiefelFinSet n k` with
smooth-embedding inclusion into `Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ`. -/
theorem exists_inducedManifold_spStiefelFinSet (n k : ℕ) :
    ∃ C : ChartedSpace (Fin (4 * n * k - k * (2 * k - 1)) → ℝ) (spStiefelFinSet n k),
      let _ := C
      IsManifold 𝓘(ℝ, Fin (4 * n * k - k * (2 * k - 1)) → ℝ) ⊤ (spStiefelFinSet n k) ∧
        Manifold.IsSmoothEmbedding
          𝓘(ℝ, Fin (4 * n * k - k * (2 * k - 1)) → ℝ)
          𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) ⊤
          (Subtype.val : spStiefelFinSet n k → Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :=
  (isEmbeddedSubmanifold_spStiefelFinSet n k).exists_inducedManifold_smoothEmbedding

open scoped Topology Matrix.Norms.Frobenius Manifold in
/-- Membership in the intrinsic submanifold tangent space of `spStiefelFinSet n k` at `X`. -/
theorem mem_submanifoldTangentSubspace_spStiefelFinSet_iff {n k : ℕ}
    {X : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ} (hX : X ∈ spStiefelFinSet n k)
    (Z : Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ) :
    (NormedSpace.fromTangentSpace X).symm Z ∈
        Manifold.submanifoldTangentSubspace 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ)
          (spStiefelFinSet n k) X ↔
      Zᵀ * sympJFin n ℝ * X + Xᵀ * sympJFin n ℝ * Z = 0 := by
  have hker := Manifold.submanifoldTangentSubspace_preimage_regularValue
    (I := 𝓘(ℝ, Matrix (Fin (2 * n)) (Fin (2 * k)) ℝ))
    (J := 𝓘(ℝ, skewMatrixSubmodule (Fin (2 * k)) ℝ)) (r := ⊤)
    le_top (contDiff_spConstraintFinMap (n := n) (k := k)).contMDiff
    BoundarylessManifold.isInteriorPoint
    (isRegularValue_spConstraintFinMap (n := n) (k := k))
    (show X ∈ spConstraintFinMap ⁻¹' {0} by simpa [preimage_zero_spConstraintFinMap] using hX)
  rw [preimage_zero_spConstraintFinMap] at hker
  rw [hker, LinearMap.mem_ker, (hasMFDerivAt_spConstraintFinMap X).mfderiv]
  change spTangentConstraintFinLin X Z = 0 ↔ _
  simp [Subtype.ext_iff, spTangentConstraintFinLin_def]

end EmbeddedSubmanifold

end PaperLib.Matrix
