/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.AdditiveSchwarz

import PaperLib.NumericalAnalysis.FiniteElement.DualPrimal
import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Exact Additive Subspace-Correction Spectral Identity and Variational Constants

This module develops the exact finite-dimensional spectral identity for additive
subspace-correction (additive Schwarz) preconditioners with exact Galerkin local solvers
`A_i = I_iᵀ A I_i` and surjective subspace assembly `I = [I_1, ..., I_s]`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Subspace assembly and block local operators**: `PaperLib.Matrix.subspaceAssembly`,
   `PaperLib.Matrix.localOperator`, `PaperLib.Matrix.blockLocalOperator`, block-diagonal unit
   characterization and inversion (`PaperLib.Matrix.blockDiagonal'_inv_of_isUnit`), factorization
   of `Matrix.additiveSchwarzPrecondInv`, and positive definiteness.
2. **Variational constants**: `PaperLib.Matrix.subspaceDecompMinEnergy`,
   `PaperLib.Matrix.stableDecompConst` (`C_sd`), and `PaperLib.Matrix.overlapConst` (`C_ov`),
   with `BddBelow`/`BddAbove` and Rayleigh bounds.
3. **Exact subspace-correction identity**: minimum attainment via Pythagorean splitting, positive
   definiteness of `S_ad = A^{1/2} P_inv A^{1/2}`, spectral endpoints `λ_min(S_ad) = C_sd⁻¹`,
   `λ_max(S_ad) = C_ov`, `κ₂(S_ad) = C_sd * C_ov`, two-sided `A`-energy Rayleigh sandwich, and
   `1 ≤ C_ov ≤ |ι|`.

## Main definitions

* `PaperLib.Matrix.subspaceAssembly`: block row concatenation `[I_1, ..., I_s]`.
* `PaperLib.Matrix.localOperator`: Galerkin local operator `A_i = I_iᵀ A I_i`.
* `PaperLib.Matrix.blockLocalOperator`: block-diagonal local operator `diag_i(A_i)`.
* `PaperLib.Matrix.subspaceDecompMinEnergy`: minimal decomposition energy `inf_{I w = v} wᵀ D w`.
* `PaperLib.Matrix.stableDecompConst`: optimal stable-decomposition constant `C_sd`.
* `PaperLib.Matrix.overlapConst`: optimal overlap constant `C_ov`.

## Main results

* `PaperLib.Matrix.exactSchwarzPrecondInv_eq`, `PaperLib.Matrix.posDef_exactSchwarzPrecondInv`:
  block factorization `P_inv = I D⁻¹ Iᵀ` and positive definiteness.
* `PaperLib.Matrix.subspaceDecomp_pythagorean`, `PaperLib.Matrix.isLeast_subspaceDecompEnergy`,
  `PaperLib.Matrix.subspaceDecompMinEnergy_eq_dotProduct_inv`,
  `PaperLib.Matrix.exists_minimizer_subspaceDecompMinEnergy`: exact Pythagorean attainment of
  `subspaceDecompMinEnergy`.
* `PaperLib.Matrix.posDef_exactSchwarzSymm`, `PaperLib.Matrix.stableDecompConst_pos`,
  `PaperLib.Matrix.minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst`,
  `PaperLib.Matrix.maxEigenvalue_exactSchwarzSymm_eq_overlapConst`,
  `PaperLib.Matrix.spectralCond_exactSchwarzSymm_eq_mul`,
  `PaperLib.Matrix.rayleigh_exactSchwarzMatrix`: exact spectral endpoints and condition number.
* `PaperLib.Matrix.one_le_overlapConst`, `PaperLib.Matrix.overlapConst_le_card`:
  universal overlap constant bounds `1 ≤ C_ov ≤ |ι|`.

## References

* J. Xu, *Iterative Methods by Space Decomposition and Subspace Correction*, SIAM Review **34**
  (1992), no. 4, 581–613, `doi:10.1137/1034116`.
* M. Griebel and P. Oswald, *On the abstract theory of additive and multiplicative Schwarz
  algorithms*, Numerische Mathematik **70** (1995), 163–180, `doi:10.1007/s002110050115`.
* Y. Saad, *Iterative Methods for Sparse Linear Systems* (2003), Society for Industrial and
  Applied Mathematics, `doi:10.1137/1.9780898718003`.
* O. Axelsson, *Iterative Solution Methods* (1994), Cambridge University Press,
  `doi:10.1017/cbo9780511624100`.

## Tags

additive Schwarz, subspace correction, stable decomposition, overlap constant, preconditioning
-/

public section

open Matrix
open scoped MatrixOrder

namespace PaperLib.Matrix

/-! ### 1. Subspace Assembly and Block Local Operators -/

section AssemblyAndBlockLocal

section AssemblyDefs
variable {ι n K : Type*} {loc : ι → Type*}

/-- The **subspace assembly matrix** `I = [I_1, ..., I_s] : Matrix n (Σ i, loc i) K`. -/
@[expose] def subspaceAssembly (I : ∀ i : ι, Matrix n (loc i) K) : Matrix n (Σ i, loc i) K :=
  Matrix.of fun r ⟨i, c⟩ ↦ I i r c

/-- Definitional expansion of `PaperLib.Matrix.subspaceAssembly`. -/
theorem subspaceAssembly_def (I : ∀ i : ι, Matrix n (loc i) K) :
    subspaceAssembly I = Matrix.of fun r ⟨i, c⟩ ↦ I i r c := rfl

/-- Entrywise evaluation of `PaperLib.Matrix.subspaceAssembly`. -/
@[simp, grind =] theorem subspaceAssembly_apply (I : ∀ i : ι, Matrix n (loc i) K)
    (r : n) (ic : Σ i, loc i) : subspaceAssembly I r ic = I ic.1 r ic.2 := rfl

/-- Subspace assembly of zero local prolongation matrices vanishes. -/
@[simp, grind =] theorem subspaceAssembly_zero [Zero K] :
    subspaceAssembly (fun i ↦ (0 : Matrix n (loc i) K)) = 0 := by ext r ⟨_, _⟩; simp

/-- Subspace assembly over an empty subspace index type vanishes. -/
@[simp, grind =] theorem subspaceAssembly_empty [IsEmpty ι] [Zero K]
    (I : ∀ i : ι, Matrix n (loc i) K) :
    subspaceAssembly I = 0 := by ext r ic; exact isEmptyElim ic.1

end AssemblyDefs

section AssemblyAlgebra
variable {ι n K : Type*} {loc : ι → Type*}

/-- Action of `PaperLib.Matrix.subspaceAssembly`: `I *ᵥ w = ∑ i, I i *ᵥ (fun c ↦ w ⟨i, c⟩)`. -/
@[simp] theorem subspaceAssembly_mulVec [Fintype ι] [∀ i, Fintype (loc i)] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (w : (Σ i, loc i) → K) :
    subspaceAssembly I *ᵥ w = ∑ i, I i *ᵥ (fun c ↦ w ⟨i, c⟩) := by
  ext r; simp [mulVec, dotProduct, Fintype.sum_sigma]

/-- Block-coordinate formula for `(subspaceAssembly I)ᵀ *ᵥ v`. -/
theorem transpose_subspaceAssembly_mulVec_apply [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (v : n → K) (i : ι) (c : loc i) :
    ((subspaceAssembly I)ᵀ *ᵥ v) ⟨i, c⟩ = ((I i)ᵀ *ᵥ v) c := by simp [mulVec, dotProduct]

private lemma subspaceAssembly_mul_blockDiagonal'_apply [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (loc i)] [NonUnitalNonAssocSemiring K] (I : ∀ i : ι, Matrix n (loc i) K)
    (B : ∀ i, Matrix (loc i) (loc i) K) (r : n) (j : ι) (d : loc j) :
    (subspaceAssembly I * Matrix.blockDiagonal' B) r ⟨j, d⟩ = (I j * B j) r d := by
  rw [_root_.Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_eq_single j]
  · simp [_root_.Matrix.mul_apply]
  · intro i hij
    exact Finset.sum_eq_zero fun c _ ↦ by
      rw [Matrix.blockDiagonal'_apply_ne _ _ _ hij, mul_zero]

/-- Block congruence
`subspaceAssembly I * blockDiagonal' B * (subspaceAssembly I)ᵀ = ∑ i, I i * B i * (I i)ᵀ`. -/
@[simp] theorem subspaceAssembly_mul_blockDiagonal'_mul_transpose [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (loc i)] [NonUnitalSemiring K] (I : ∀ i : ι, Matrix n (loc i) K)
    (B : ∀ i, Matrix (loc i) (loc i) K) :
    subspaceAssembly I * Matrix.blockDiagonal' B * (subspaceAssembly I)ᵀ =
      ∑ i, I i * B i * (I i)ᵀ := by
  ext r s
  rw [_root_.Matrix.mul_apply (M := subspaceAssembly I * Matrix.blockDiagonal' B),
    Fintype.sum_sigma, _root_.Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [_root_.Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [subspaceAssembly_mul_blockDiagonal'_apply, transpose_apply, subspaceAssembly_apply]; rfl

end AssemblyAlgebra

section LocalOperators
variable {ι n K : Type*} {loc : ι → Type*}

/-- The Galerkin **local operator** `A_i = (I i)ᵀ * A * I i` on subspace `i`. -/
@[expose] def localOperator [Fintype n] [Semiring K] (I : ∀ i : ι, Matrix n (loc i) K)
    (A : Matrix n n K) (i : ι) : Matrix (loc i) (loc i) K := (I i)ᵀ * A * I i

/-- Definitional expansion of `PaperLib.Matrix.localOperator`. -/
theorem localOperator_def [Fintype n] [Semiring K] (I : ∀ i : ι, Matrix n (loc i) K)
    (A : Matrix n n K) (i : ι) : localOperator I A i = (I i)ᵀ * A * I i := rfl

/-- The local operator of zero prolongations vanishes. -/
@[simp, grind =] theorem localOperator_zero_left [Fintype n] [Semiring K]
    (A : Matrix n n K) (i : ι) :
    localOperator (fun j ↦ (0 : Matrix n (loc j) K)) A i = 0 := by simp [localOperator_def]

/-- The local operator of the zero ambient matrix vanishes. -/
@[simp, grind =] theorem localOperator_zero_mid [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (i : ι) :
    localOperator I (0 : Matrix n n K) i = 0 := by simp [localOperator_def]

/-- The local operator of the identity matrix equals the Gram matrix `(I i)ᵀ * I i`. -/
@[simp, grind =] theorem localOperator_one_mid [Fintype n] [DecidableEq n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (i : ι) :
    localOperator I (1 : Matrix n n K) i = (I i)ᵀ * I i := by simp [localOperator_def]

/-- Transpose of `PaperLib.Matrix.localOperator`. -/
theorem transpose_localOperator [Fintype n] [CommSemiring K] (I : ∀ i : ι, Matrix n (loc i) K)
    (A : Matrix n n K) (i : ι) : (localOperator I A i)ᵀ = localOperator I Aᵀ i := by
  rw [localOperator_def, localOperator_def, transpose_mul, transpose_mul, transpose_transpose,
    _root_.Matrix.mul_assoc]

/-- Symmetry of `PaperLib.Matrix.localOperator` when `A` is symmetric. -/
theorem isSymm_localOperator [Fintype n] [CommSemiring K] {I : ∀ i : ι, Matrix n (loc i) K}
    {A : Matrix n n K} (hA : A.IsSymm) (i : ι) : (localOperator I A i).IsSymm := by
  rw [IsSymm, transpose_localOperator, hA.eq]

/-- The **block-diagonal local operator** `D = blockDiagonal' (localOperator I A)`. -/
@[expose] def blockLocalOperator [DecidableEq ι] [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) :
    Matrix (Σ i, loc i) (Σ i, loc i) K := Matrix.blockDiagonal' (localOperator I A)

/-- Definitional expansion of `PaperLib.Matrix.blockLocalOperator`. -/
theorem blockLocalOperator_def [DecidableEq ι] [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) :
    blockLocalOperator I A = Matrix.blockDiagonal' (localOperator I A) := rfl

/-- Diagonal block entries of `PaperLib.Matrix.blockLocalOperator`. -/
@[simp, grind =] theorem blockLocalOperator_apply_eq [DecidableEq ι] [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) (i : ι) (a b : loc i) :
    blockLocalOperator I A ⟨i, a⟩ ⟨i, b⟩ = localOperator I A i a b :=
  Matrix.blockDiagonal'_apply_eq _ _ _ _

/-- Off-diagonal block entries of `PaperLib.Matrix.blockLocalOperator` vanish. -/
theorem blockLocalOperator_apply_ne [DecidableEq ι] [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) {i j : ι} (a : loc i) (b : loc j)
    (hij : i ≠ j) : blockLocalOperator I A ⟨i, a⟩ ⟨j, b⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne _ a b hij

/-- The block-diagonal local operator of zero prolongations vanishes. -/
@[simp, grind =] theorem blockLocalOperator_zero_left [DecidableEq ι] [Fintype n] [Semiring K]
    (A : Matrix n n K) :
    blockLocalOperator (fun i ↦ (0 : Matrix n (loc i) K)) A = 0 := by
  rw [blockLocalOperator_def, show localOperator (fun i ↦ (0 : Matrix n (loc i) K)) A = 0 from
    funext fun i ↦ localOperator_zero_left A i, Matrix.blockDiagonal'_zero]

/-- The block-diagonal local operator of the zero ambient matrix vanishes. -/
@[simp, grind =] theorem blockLocalOperator_zero_mid [DecidableEq ι] [Fintype n] [Semiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) : blockLocalOperator I (0 : Matrix n n K) = 0 := by
  rw [blockLocalOperator_def, show localOperator I (0 : Matrix n n K) = 0 from
    funext fun i ↦ localOperator_zero_mid I i, Matrix.blockDiagonal'_zero]

/-- The block-diagonal local operator over an empty subspace index type vanishes. -/
@[simp, grind =] theorem blockLocalOperator_empty [DecidableEq ι] [IsEmpty ι] [Fintype n]
    [Semiring K] (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) :
    blockLocalOperator I A = 0 := by ext ic _; exact isEmptyElim ic.1

/-- Transpose of `PaperLib.Matrix.blockLocalOperator`. -/
theorem transpose_blockLocalOperator [DecidableEq ι] [Fintype n] [CommSemiring K]
    (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K) :
    (blockLocalOperator I A)ᵀ = blockLocalOperator I Aᵀ := by
  rw [blockLocalOperator_def, blockLocalOperator_def, Matrix.blockDiagonal'_transpose]
  exact congrArg Matrix.blockDiagonal' (funext fun i ↦ transpose_localOperator I A i)

/-- Symmetry of `PaperLib.Matrix.blockLocalOperator` when `A` is symmetric. -/
theorem isSymm_blockLocalOperator [DecidableEq ι] [Fintype n] [CommSemiring K]
    {I : ∀ i : ι, Matrix n (loc i) K} {A : Matrix n n K} (hA : A.IsSymm) :
    (blockLocalOperator I A).IsSymm := by rw [IsSymm, transpose_blockLocalOperator, hA.eq]

end LocalOperators

section BlockQuadraticAndInv

private lemma dotProduct_mulVec_left {p q : Type*} [Fintype p] [Fintype q]
    (M : Matrix p q ℝ) (u : q → ℝ) (y : p → ℝ) : (M *ᵥ u) ⬝ᵥ y = u ⬝ᵥ (Mᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← transpose_transpose M, vecMul_transpose,
    transpose_transpose, dotProduct_comm]

/-- Energy expansion `w ⬝ᵥ (blockLocalOperator I A *ᵥ w) = ∑ i, (I i *ᵥ w_i) ⬝ᵥ A *ᵥ (I i *ᵥ w_i)`.
-/
theorem dotProduct_blockLocalOperator_mulVec {ι n : Type*} {loc : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [∀ i, Fintype (loc i)]
    (I : ∀ i : ι, Matrix n (loc i) ℝ) (A : Matrix n n ℝ) (w : (Σ i, loc i) → ℝ) :
    dotProduct w (blockLocalOperator I A *ᵥ w) =
      ∑ i, dotProduct (I i *ᵥ (fun c ↦ w ⟨i, c⟩)) (A *ᵥ (I i *ᵥ (fun c ↦ w ⟨i, c⟩))) := by
  rw [blockLocalOperator_def, dotProduct_blockDiagonal'_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localOperator_def, _root_.Matrix.mul_assoc, ← mulVec_mulVec, ← dotProduct_mulVec_left,
    ← mulVec_mulVec]

private lemma dotProduct_blockLocalOperator_mulVec_nonneg {ι n : Type*} {loc : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [∀ i, Fintype (loc i)]
    {A : Matrix n n ℝ} (hA : A.PosSemidef) (I : ∀ i : ι, Matrix n (loc i) ℝ)
    (w : (Σ i, loc i) → ℝ) : 0 ≤ dotProduct w (blockLocalOperator I A *ᵥ w) := by
  rw [dotProduct_blockLocalOperator_mulVec]
  exact Finset.sum_nonneg fun i _ ↦ by
    simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (I i *ᵥ (fun c ↦ w ⟨i, c⟩))

/-- `Matrix.blockDiagonal' M` is a unit iff every diagonal block `M i` is a unit. -/
theorem isUnit_blockDiagonal'_iff {ι K : Type*} {loc : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)] [CommRing K]
    (M : ∀ i, Matrix (loc i) (loc i) K) : IsUnit (Matrix.blockDiagonal' M) ↔ ∀ i, IsUnit (M i) := by
  simp only [_root_.Matrix.isUnit_iff_isUnit_det, _root_.Matrix.det_blockDiagonal', IsUnit.prod_iff,
    Finset.mem_univ, forall_true_left]

/-- Exact blockwise inverse `(Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (M i)⁻¹)`.
-/
theorem blockDiagonal'_inv_of_isUnit {ι K : Type*} {loc : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)] [CommRing K]
    {M : ∀ i, Matrix (loc i) (loc i) K} (hM : ∀ i, IsUnit (M i)) :
    (Matrix.blockDiagonal' M)⁻¹ = Matrix.blockDiagonal' (fun i ↦ (M i)⁻¹) := by
  refine _root_.Matrix.inv_eq_right_inv ?_
  rw [← Matrix.blockDiagonal'_mul, show (fun i ↦ M i * (M i)⁻¹) = 1 from funext fun i ↦
    _root_.Matrix.mul_nonsing_inv (M i) ((M i).isUnit_iff_isUnit_det.mp (hM i)),
    Matrix.blockDiagonal'_one]

/-- Block factorization of `additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A)`. -/
theorem exactSchwarzPrecondInv_eq {ι n K : Type*} {loc : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype n] [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)]
    [CommRing K] (I : ∀ i : ι, Matrix n (loc i) K) (A : Matrix n n K)
    (hloc : ∀ i, IsUnit (localOperator I A i)) :
    additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A) =
      subspaceAssembly I * (blockLocalOperator I A)⁻¹ * (subspaceAssembly I)ᵀ := by
  rw [blockLocalOperator_def, blockDiagonal'_inv_of_isUnit hloc,
    subspaceAssembly_mul_blockDiagonal'_mul_transpose, additiveSchwarzPrecondInv_def]
  simp only [transpose_transpose]

end BlockQuadraticAndInv

section PositiveDefiniteness
variable {ι n : Type*} {loc : ι → Type*}

/-- Positive definiteness of a local Galerkin operator `localOperator I A i` when `A` is positive
definite and `(I i).mulVec` is injective. -/
theorem posDef_localOperator [Fintype n] {i : ι} [Fintype (loc i)]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : Function.Injective (I i).mulVec) : (localOperator I A i).PosDef := by
  rw [localOperator_def]
  simpa only [transpose_transpose] using
    posDef_galerkinLocalMatrix hA (R_loc := (I i)ᵀ) (by rwa [transpose_transpose])

/-- Positive definiteness of a block-diagonal real matrix `Matrix.blockDiagonal' M` when every
diagonal block `M i` is positive definite. -/
theorem posDef_blockDiagonal' [Finite ι] [DecidableEq ι] [∀ i, Finite (loc i)]
    {M : ∀ i, Matrix (loc i) (loc i) ℝ} (hM : ∀ i, (M i).PosDef) :
    (Matrix.blockDiagonal' M).PosDef :=
  posDef_blockDiagonal'_iff.mpr hM

/-- Positive definiteness of `PaperLib.Matrix.blockLocalOperator I A` when `A.PosDef` and each
`(I i).mulVec` is injective. -/
theorem posDef_blockLocalOperator [Finite ι] [DecidableEq ι] [Fintype n] [∀ i, Fintype (loc i)]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec) : (blockLocalOperator I A).PosDef :=
  posDef_blockDiagonal'_iff.mpr fun i ↦ posDef_localOperator hA (hI_inj i)

/-- Over `ℝ`, surjectivity of `M.mulVec` implies injectivity of `M.vecMul`. -/
theorem vecMul_injective_of_mulVec_surjective {p q : Type*} [Fintype p] [Fintype q]
    {M : Matrix p q ℝ} (hM : Function.Surjective M.mulVec) : Function.Injective M.vecMul := by
  intro x y hxy
  rw [← sub_eq_zero]
  obtain ⟨w, hw⟩ := hM (x - y)
  have hzero : dotProduct (x - y) (x - y) = 0 := by
    calc dotProduct (x - y) (x - y)
        = dotProduct (x - y) (M *ᵥ w) := by rw [hw]
      _ = dotProduct ((x - y) ᵥ* M) w := dotProduct_mulVec (x - y) M w
      _ = 0 := by rw [sub_vecMul, sub_eq_zero.mpr hxy, zero_dotProduct]
  exact (dotProduct_star_self_eq_zero (v := x - y)).mp (by simpa only [star_trivial] using hzero)

/-- Positive definiteness of the exact additive Schwarz preconditioner inverse
`additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A)` when `A.PosDef`, each
`(I i).mulVec` is injective, and `(subspaceAssembly I).mulVec` is surjective. -/
theorem posDef_exactSchwarzPrecondInv [Fintype ι] [Fintype n] [∀ i, Fintype (loc i)]
    [∀ i, DecidableEq (loc i)] {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    (additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A)).PosDef := by
  classical
  have hD := posDef_blockLocalOperator hA hI_inj
  have hloc_unit : ∀ i, IsUnit (localOperator I A i) :=
    fun i ↦ (posDef_localOperator hA (hI_inj i)).isUnit
  rw [exactSchwarzPrecondInv_eq I A hloc_unit,
    show subspaceAssembly I * (blockLocalOperator I A)⁻¹ * (subspaceAssembly I)ᵀ =
      subspaceAssembly I * (blockLocalOperator I A)⁻¹ * (subspaceAssembly I)ᴴ by
        rw [conjTranspose_eq_transpose_of_trivial]]
  exact hD.inv.mul_mul_conjTranspose_same (vecMul_injective_of_mulVec_surjective hI_surj)

end PositiveDefiniteness

end AssemblyAndBlockLocal

/-! ### 2. Variational Constants `C_sd` and `C_ov` -/

section VariationalConstants
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
  [∀ i, Fintype (loc i)]

/-- Minimum block-local energy `inf { wᵀ D w | I w = v }` over subspace decompositions of `v`. -/
@[expose] noncomputable def subspaceDecompMinEnergy (I : ∀ i : ι, Matrix n (loc i) ℝ)
    (A : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ w : (Σ i, loc i) → ℝ,
    subspaceAssembly I *ᵥ w = v ∧ r = dotProduct w (blockLocalOperator I A *ᵥ w) }

/-- Definitional expansion of `PaperLib.Matrix.subspaceDecompMinEnergy`. -/
theorem subspaceDecompMinEnergy_def (I : ∀ i : ι, Matrix n (loc i) ℝ) (A : Matrix n n ℝ)
    (v : n → ℝ) : subspaceDecompMinEnergy I A v = sInf { r : ℝ | ∃ w : (Σ i, loc i) → ℝ,
      subspaceAssembly I *ᵥ w = v ∧ r = dotProduct w (blockLocalOperator I A *ᵥ w) } := rfl

/-- Optimal **stable-decomposition constant**
`C_sd = sup_{v ≠ 0} (inf_{I w = v} wᵀ D w) / (vᵀ A v)`. -/
@[expose] noncomputable def stableDecompConst (I : ∀ i : ι, Matrix n (loc i) ℝ)
    (A : Matrix n n ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = subspaceDecompMinEnergy I A v / dotProduct v (A *ᵥ v) }

/-- Definitional expansion of `PaperLib.Matrix.stableDecompConst`. -/
theorem stableDecompConst_def (I : ∀ i : ι, Matrix n (loc i) ℝ) (A : Matrix n n ℝ) :
    stableDecompConst I A = sSup { r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
      r = subspaceDecompMinEnergy I A v / dotProduct v (A *ᵥ v) } := rfl

/-- Optimal **overlap constant** `C_ov = sup_{w ≠ 0} ((I w)ᵀ A (I w)) / (wᵀ D w)`. -/
@[expose] noncomputable def overlapConst (I : ∀ i : ι, Matrix n (loc i) ℝ)
    (A : Matrix n n ℝ) : ℝ :=
  sSup { r : ℝ | ∃ w : (Σ i, loc i) → ℝ, w ≠ 0 ∧
    r = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) /
      dotProduct w (blockLocalOperator I A *ᵥ w) }

/-- Definitional expansion of `PaperLib.Matrix.overlapConst`. -/
theorem overlapConst_def (I : ∀ i : ι, Matrix n (loc i) ℝ) (A : Matrix n n ℝ) :
    overlapConst I A = sSup { r : ℝ | ∃ w : (Σ i, loc i) → ℝ, w ≠ 0 ∧
      r = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) /
        dotProduct w (blockLocalOperator I A *ᵥ w) } := rfl

/-- The feasible decomposition energy set is bounded below by `0` when `A.PosSemidef`. -/
theorem bddBelow_subspaceDecompEnergy {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (v : n → ℝ) :
    BddBelow { r : ℝ | ∃ w : (Σ i, loc i) → ℝ,
      subspaceAssembly I *ᵥ w = v ∧ r = dotProduct w (blockLocalOperator I A *ᵥ w) } :=
  ⟨0, fun _ ⟨w, _, hr⟩ ↦ hr ▸ dotProduct_blockLocalOperator_mulVec_nonneg hA I w⟩

/-- The feasible decomposition energy set is nonempty when `(subspaceAssembly I).mulVec` is
surjective. -/
theorem nonempty_subspaceDecompEnergy {I : ∀ i : ι, Matrix n (loc i) ℝ} (A : Matrix n n ℝ)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    Set.Nonempty { r : ℝ | ∃ w : (Σ i, loc i) → ℝ,
      subspaceAssembly I *ᵥ w = v ∧ r = dotProduct w (blockLocalOperator I A *ᵥ w) } := by
  obtain ⟨w, hw⟩ := hI_surj v; exact ⟨_, w, hw, rfl⟩

/-- Nonnegativity of `PaperLib.Matrix.subspaceDecompMinEnergy` when `A.PosSemidef`. -/
theorem subspaceDecompMinEnergy_nonneg {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (v : n → ℝ) : 0 ≤ subspaceDecompMinEnergy I A v := by
  rw [subspaceDecompMinEnergy_def]
  exact Real.sInf_nonneg fun r ⟨w, _, hr⟩ ↦ hr ▸ dotProduct_blockLocalOperator_mulVec_nonneg hA I w

/-- At `v = 0`, `PaperLib.Matrix.subspaceDecompMinEnergy` vanishes for positive semidefinite `A`. -/
theorem subspaceDecompMinEnergy_zero {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : subspaceDecompMinEnergy I A 0 = 0 := by
  rw [subspaceDecompMinEnergy_def]
  refine IsLeast.csInf_eq ⟨⟨0, mulVec_zero _, by simp⟩, fun r hr ↦ ?_⟩
  rcases hr with ⟨w, _, rfl⟩; exact dotProduct_blockLocalOperator_mulVec_nonneg hA I w

/-- Any feasible decomposition `subspaceAssembly I *ᵥ w = v` upper-bounds
`PaperLib.Matrix.subspaceDecompMinEnergy`. -/
theorem subspaceDecompMinEnergy_le_of_mulVec_eq {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {v : n → ℝ} {w : (Σ i, loc i) → ℝ} (hw : subspaceAssembly I *ᵥ w = v) :
    subspaceDecompMinEnergy I A v ≤ dotProduct w (blockLocalOperator I A *ᵥ w) :=
  csInf_le (bddBelow_subspaceDecompEnergy hA v) ⟨w, hw, rfl⟩

omit [DecidableEq ι] in
private lemma dotProduct_sum_mulVec_le_card_mul_sum {A : Matrix n n ℝ} (hA : A.PosSemidef)
    (u : ι → n → ℝ) : dotProduct (∑ i, u i) (A *ᵥ ∑ i, u i) ≤
      (Fintype.card ι : ℝ) * ∑ i, dotProduct (u i) (A *ᵥ u i) := by
  have hpair : ∀ i j : ι, 2 * dotProduct (u i) (A *ᵥ u j) ≤
      dotProduct (u i) (A *ᵥ u i) + dotProduct (u j) (A *ᵥ u j) := fun i j ↦ by
    have hnn : 0 ≤ dotProduct (u i - u j) (A *ᵥ (u i - u j)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg (u i - u j)
    rw [mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hA.isHermitian.isSymm.dotProduct_mulVec_comm (x := u j) (y := u i)] at hnn
    linarith
  have hsum : 2 * dotProduct (∑ i, u i) (A *ᵥ ∑ i, u i) ≤
      ∑ i, ∑ j, (dotProduct (u i) (A *ᵥ u i) + dotProduct (u j) (A *ᵥ u j)) := by
    rw [mulVec_sum, sum_dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [dotProduct_sum, Finset.mul_sum]; exact Finset.sum_le_sum fun j _ ↦ hpair i j
  have hrhs : ∑ i : ι, ∑ j : ι, (dotProduct (u i) (A *ᵥ u i) + dotProduct (u j) (A *ᵥ u j)) =
      2 * (Fintype.card ι : ℝ) * ∑ i, dotProduct (u i) (A *ᵥ u i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]; ring
  linarith

/-- The overlap ratio set is bounded above by `Fintype.card ι`. -/
theorem bddAbove_overlapRatio {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec) :
    BddAbove { r : ℝ | ∃ w : (Σ i, loc i) → ℝ, w ≠ 0 ∧
      r = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) /
        dotProduct w (blockLocalOperator I A *ᵥ w) } := by
  refine ⟨(Fintype.card ι : ℝ), fun _ ⟨w, hw, hr⟩ ↦ hr ▸ (div_le_iff₀ ?_).mpr ?_⟩
  · simpa only [star_trivial] using (posDef_blockLocalOperator hA hI_inj).dotProduct_mulVec_pos hw
  · rw [subspaceAssembly_mulVec, dotProduct_blockLocalOperator_mulVec]
    exact dotProduct_sum_mulVec_le_card_mul_sum hA.posSemidef _

/-- Nonnegativity of `PaperLib.Matrix.overlapConst` when `A` is positive semidefinite. -/
theorem overlapConst_nonneg {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosSemidef) : 0 ≤ overlapConst I A := by
  rw [overlapConst_def]
  exact Real.sSup_nonneg fun _ ⟨w, _, hr⟩ ↦ hr ▸ div_nonneg
    (by simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg _)
    (dotProduct_blockLocalOperator_mulVec_nonneg hA I w)

/-- Rayleigh upper bound for `PaperLib.Matrix.overlapConst`:
`(I *ᵥ w) ⬝ᵥ (A *ᵥ (I *ᵥ w)) ≤ overlapConst I A * (w ⬝ᵥ (D *ᵥ w))`. -/
theorem dotProduct_subspaceAssembly_le_overlapConst_mul {I : ∀ i : ι, Matrix n (loc i) ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (w : (Σ i, loc i) → ℝ) :
    dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) ≤
      overlapConst I A * dotProduct w (blockLocalOperator I A *ᵥ w) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hD_pos : 0 < dotProduct w (blockLocalOperator I A *ᵥ w) := by
      simpa only [star_trivial] using (posDef_blockLocalOperator hA hI_inj).dotProduct_mulVec_pos hw
    rw [← div_le_iff₀ hD_pos, overlapConst_def]
    exact le_csSup (bddAbove_overlapRatio hA hI_inj) ⟨w, hw, rfl⟩

/-- Upper bound on `PaperLib.Matrix.overlapConst` from a universal block-energy inequality. -/
theorem overlapConst_le_of_forall_dotProduct_le [Nonempty (Σ i, loc i)]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec) {C : ℝ}
    (hC : ∀ w : (Σ i, loc i) → ℝ,
      dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) ≤
        C * dotProduct w (blockLocalOperator I A *ᵥ w)) : overlapConst I A ≤ C := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty (Σ i, loc i)›
  let w₀ : (Σ i, loc i) → ℝ := Pi.single x₀ 1
  have hw₀ : w₀ ≠ 0 := fun h0 ↦ by simpa [w₀] using congrFun h0 x₀
  rw [overlapConst_def]
  refine csSup_le ⟨_, w₀, hw₀, rfl⟩ fun _ ⟨w, hw, hr⟩ ↦ hr ▸ (div_le_iff₀ ?_).mpr (hC w)
  simpa only [star_trivial] using (posDef_blockLocalOperator hA hI_inj).dotProduct_mulVec_pos hw

/-- Lower bound on `PaperLib.Matrix.overlapConst` from a single nonzero block vector `w`. -/
theorem le_overlapConst_of_dotProduct_ge {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    {w : (Σ i, loc i) → ℝ} (hw : w ≠ 0) {C : ℝ}
    (hC : C * dotProduct w (blockLocalOperator I A *ᵥ w) ≤
      dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w))) :
    C ≤ overlapConst I A := by
  have hD_pos : 0 < dotProduct w (blockLocalOperator I A *ᵥ w) := by
    simpa only [star_trivial] using (posDef_blockLocalOperator hA hI_inj).dotProduct_mulVec_pos hw
  exact ((le_div_iff₀ hD_pos).mpr hC).trans (by
    rw [overlapConst_def]; exact le_csSup (bddAbove_overlapRatio hA hI_inj) ⟨w, hw, rfl⟩)

/-- Upper overlap bound `C_ov ≤ Fintype.card ι` (the number of subspaces). -/
theorem overlapConst_le_card {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec) :
    overlapConst I A ≤ (Fintype.card ι : ℝ) := by
  by_cases hne : Nonempty (Σ i, loc i)
  · refine overlapConst_le_of_forall_dotProduct_le hA hI_inj fun w ↦ ?_
    rw [subspaceAssembly_mulVec, dotProduct_blockLocalOperator_mulVec]
    exact dotProduct_sum_mulVec_le_card_mul_sum hA.posSemidef _
  · have hEmpty : IsEmpty (Σ i, loc i) := not_nonempty_iff.mp hne
    have hset : { r : ℝ | ∃ w : (Σ i, loc i) → ℝ, w ≠ 0 ∧
        r = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) /
          dotProduct w (blockLocalOperator I A *ᵥ w) } = ∅ := by
      ext r; simp [Subsingleton.elim _ (0 : (Σ i, loc i) → ℝ)]
    rw [overlapConst_def, hset, Real.sSup_empty]; exact Nat.cast_nonneg _

end VariationalConstants

/-! ### 3. Exact Subspace-Correction Spectral Identity -/

section ExactSchwarzIdentity

private lemma nonempty_sigma_of_surjective {ι n : Type*} {loc : ι → Type*}
    [Fintype ι] [∀ i, Fintype (loc i)] [Nonempty n]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    Nonempty (Σ i, loc i) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  obtain ⟨w, hw⟩ := hI_surj (fun j ↦ if j = i₀ then 1 else 0)
  by_contra hne
  have hEmpty : IsEmpty (Σ i, loc i) := not_nonempty_iff.mp hne
  have hw0 : w = 0 := Subsingleton.elim w 0
  rw [hw0, mulVec_zero] at hw
  have hi₀ := congrFun hw i₀; simp at hi₀

section Attainment
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)]

/-- **Pythagorean identity for exact subspace decomposition**: for `subspaceAssembly I *ᵥ w = v`
and `w_* = D⁻¹ *ᵥ (Iᵀ *ᵥ (P_inv⁻¹ *ᵥ v))`, `subspaceAssembly I *ᵥ w_* = v` and
`w ⬝ᵥ (D *ᵥ w) = v ⬝ᵥ (P_inv⁻¹ *ᵥ v) + (w - w_*) ⬝ᵥ (D *ᵥ (w - w_*))`. -/
theorem subspaceDecomp_pythagorean {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ)
    {w : (Σ i, loc i) → ℝ} (hw : subspaceAssembly I *ᵥ w = v) :
    let P_inv := additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A)
    let w_star := (blockLocalOperator I A)⁻¹ *ᵥ ((subspaceAssembly I)ᵀ *ᵥ (P_inv⁻¹ *ᵥ v))
    subspaceAssembly I *ᵥ w_star = v ∧ dotProduct w (blockLocalOperator I A *ᵥ w) =
      dotProduct v (P_inv⁻¹ *ᵥ v) +
        dotProduct (w - w_star) (blockLocalOperator I A *ᵥ (w - w_star)) := by
  intro P_inv w_star
  have hD := posDef_blockLocalOperator hA hI_inj
  have hD_det : IsUnit (blockLocalOperator I A).det := (isUnit_iff_isUnit_det _).mp hD.isUnit
  have hP_det : IsUnit P_inv.det :=
    (isUnit_iff_isUnit_det _).mp (posDef_exactSchwarzPrecondInv hA hI_inj hI_surj).isUnit
  have hP_eq : P_inv = subspaceAssembly I * (blockLocalOperator I A)⁻¹ * (subspaceAssembly I)ᵀ :=
    exactSchwarzPrecondInv_eq I A fun i ↦ (posDef_localOperator hA (hI_inj i)).isUnit
  have hfeas : subspaceAssembly I *ᵥ w_star = v := by
    dsimp [w_star]
    rw [mulVec_mulVec, mulVec_mulVec, ← hP_eq, mulVec_mulVec, mul_nonsing_inv P_inv hP_det,
      one_mulVec]
  have hDw_star : blockLocalOperator I A *ᵥ w_star = (subspaceAssembly I)ᵀ *ᵥ (P_inv⁻¹ *ᵥ v) := by
    dsimp [w_star]; rw [mulVec_mulVec, mul_nonsing_inv (blockLocalOperator I A) hD_det, one_mulVec]
  have h_star : dotProduct w_star (blockLocalOperator I A *ᵥ w_star) =
      dotProduct v (P_inv⁻¹ *ᵥ v) := by
    rw [hDw_star, ← dotProduct_mulVec_left, hfeas, dotProduct_comm]
  have h_cross : dotProduct (w - w_star) (blockLocalOperator I A *ᵥ w_star) = 0 := by
    rw [hDw_star, ← dotProduct_mulVec_left, mulVec_sub, hw, hfeas, sub_self, zero_dotProduct]
  have h_cross2 : dotProduct w_star (blockLocalOperator I A *ᵥ (w - w_star)) = 0 := by
    rw [hD.isHermitian.isSymm.dotProduct_mulVec_comm, h_cross]
  refine ⟨hfeas, ?_⟩
  conv_lhs => rw [(add_sub_cancel w_star w).symm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, h_star, h_cross, h_cross2,
    add_zero, zero_add]

/-- Exact minimum attainment of `w ↦ w ⬝ᵥ (blockLocalOperator I A *ᵥ w)` over
`{ w | subspaceAssembly I *ᵥ w = v }` at `v ⬝ᵥ (P_inv⁻¹ *ᵥ v)`. -/
theorem isLeast_subspaceDecompEnergy {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    IsLeast { r : ℝ | ∃ w : (Σ i, loc i) → ℝ,
        subspaceAssembly I *ᵥ w = v ∧ r = dotProduct w (blockLocalOperator I A *ᵥ w) }
      (dotProduct v
        ((additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A))⁻¹ *ᵥ v)) := by
  have hD := posDef_blockLocalOperator hA hI_inj
  obtain ⟨_, hw_any⟩ := hI_surj v
  obtain ⟨hfeas, _⟩ := subspaceDecomp_pythagorean hA hI_inj hI_surj v hw_any
  let w_star := (blockLocalOperator I A)⁻¹ *ᵥ ((subspaceAssembly I)ᵀ *ᵥ
    ((additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A))⁻¹ *ᵥ v))
  have h_val : dotProduct w_star (blockLocalOperator I A *ᵥ w_star) = dotProduct v
      ((additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A))⁻¹ *ᵥ v) := by
    rw [(subspaceDecomp_pythagorean hA hI_inj hI_surj v hfeas).2, sub_self, mulVec_zero,
      dotProduct_zero, add_zero]
  refine ⟨⟨w_star, hfeas, h_val.symm⟩, fun r ⟨w, hw, hr⟩ ↦ ?_⟩
  rw [hr, (subspaceDecomp_pythagorean hA hI_inj hI_surj v hw).2]
  exact le_add_of_nonneg_right
    (by simpa only [star_trivial] using hD.posSemidef.dotProduct_mulVec_nonneg _)

/-- Exact closed-form evaluation `subspaceDecompMinEnergy I A v = v ⬝ᵥ (P_inv⁻¹ *ᵥ v)`. -/
theorem subspaceDecompMinEnergy_eq_dotProduct_inv {I : ∀ i : ι, Matrix n (loc i) ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    subspaceDecompMinEnergy I A v =
      dotProduct v ((additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A))⁻¹ *ᵥ v) :=
  (isLeast_subspaceDecompEnergy hA hI_inj hI_surj v).csInf_eq

end Attainment

section SymmPosDef
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [Fintype n] [DecidableEq n]
  [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)]

/-- Positive definiteness of `S_ad = A^{1/2} * P_inv * A^{1/2}`. -/
theorem posDef_exactSchwarzSymm {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    (additiveSchwarzSymmMatrix (fun i ↦ (I i)ᵀ) (localOperator I A) A).PosDef := by
  have hP_inv := posDef_exactSchwarzPrecondInv hA hI_inj hI_surj
  have hSA_unit : IsUnit (CFC.sqrt A) := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hSA_herm : (CFC.sqrt A).IsHermitian :=
    (_root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have heq : CFC.sqrt A * additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A) *
      CFC.sqrt A = (CFC.sqrt A)ᴴ *
        additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A) * CFC.sqrt A := by
    rw [hSA_herm.eq]
  rw [additiveSchwarzSymmMatrix_def, heq]
  exact hP_inv.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.mpr hSA_unit)

end SymmPosDef

section MinEnergyAttainmentNoDec
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
  [∀ i, Fintype (loc i)]

/-- Attainment of `PaperLib.Matrix.subspaceDecompMinEnergy` at an explicit feasible vector `w_*`.
-/
theorem exists_minimizer_subspaceDecompMinEnergy {I : ∀ i : ι, Matrix n (loc i) ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    ∃ w_star : (Σ i, loc i) → ℝ,
      subspaceAssembly I *ᵥ w_star = v ∧
        dotProduct w_star (blockLocalOperator I A *ᵥ w_star) = subspaceDecompMinEnergy I A v := by
  classical
  obtain ⟨⟨w_star, hw_feas, hw_eq⟩, _⟩ := isLeast_subspaceDecompEnergy hA hI_inj hI_surj v
  rw [← subspaceDecompMinEnergy_eq_dotProduct_inv hA hI_inj hI_surj v] at hw_eq
  exact ⟨w_star, hw_feas, hw_eq.symm⟩

/-- The stable-decomposition ratio set is bounded above. -/
theorem bddAbove_stableDecompRatio {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    BddAbove { r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
      r = subspaceDecompMinEnergy I A v / dotProduct v (A *ᵥ v) } := by
  by_cases hne : Nonempty n
  · classical
    have hP_inv := posDef_exactSchwarzPrecondInv hA hI_inj hI_surj
    refine ⟨hP_inv.inv.isHermitian.isSymm.maxEigenvalue / hA.isHermitian.isSymm.minEigenvalue, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hA_pos : 0 < dotProduct v (A *ᵥ v) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
    have hnum : subspaceDecompMinEnergy I A v ≤
        hP_inv.inv.isHermitian.isSymm.maxEigenvalue * dotProduct v v := by
      rw [subspaceDecompMinEnergy_eq_dotProduct_inv hA hI_inj hI_surj v]
      exact hP_inv.inv.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul v
    have hden := hA.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le v
    rw [div_le_div_iff₀ hA_pos hA.isSymm_minEigenvalue_pos]
    calc subspaceDecompMinEnergy I A v * hA.isHermitian.isSymm.minEigenvalue
        ≤ (hP_inv.inv.isHermitian.isSymm.maxEigenvalue * dotProduct v v) *
            hA.isHermitian.isSymm.minEigenvalue :=
          mul_le_mul_of_nonneg_right hnum hA.isSymm_minEigenvalue_pos.le
      _ = hP_inv.inv.isHermitian.isSymm.maxEigenvalue *
            (hA.isHermitian.isSymm.minEigenvalue * dotProduct v v) := by ring
      _ ≤ hP_inv.inv.isHermitian.isSymm.maxEigenvalue * dotProduct v (A *ᵥ v) :=
          mul_le_mul_of_nonneg_left hden hP_inv.inv.maxEigenvalue_pos.le
  · have hEmpty : IsEmpty n := not_nonempty_iff.mp hne
    have hset : { r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧
        r = subspaceDecompMinEnergy I A v / dotProduct v (A *ᵥ v) } = ∅ := by
      ext r; simp [Subsingleton.elim _ (0 : n → ℝ)]
    rw [hset]; exact bddAbove_empty

/-- Nonnegativity of `PaperLib.Matrix.stableDecompConst`. -/
theorem stableDecompConst_nonneg {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) : 0 ≤ stableDecompConst I A := by
  rw [stableDecompConst_def]
  exact Real.sSup_nonneg fun _ ⟨v, hv, hr⟩ ↦ hr ▸ div_nonneg
    (subspaceDecompMinEnergy_nonneg hA.posSemidef v)
    (by simpa only [star_trivial] using (hA.dotProduct_mulVec_pos hv).le)

/-- Rayleigh upper bound `subspaceDecompMinEnergy I A v ≤ stableDecompConst I A * (v ⬝ᵥ (A *ᵥ v))`.
-/
theorem subspaceDecompMinEnergy_le_stableDecompConst_mul {I : ∀ i : ι, Matrix n (loc i) ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    subspaceDecompMinEnergy I A v ≤ stableDecompConst I A * dotProduct v (A *ᵥ v) := by
  by_cases hv : v = 0
  · rw [hv, subspaceDecompMinEnergy_zero hA.posSemidef, mulVec_zero, dotProduct_zero, mul_zero]
  · have hA_pos : 0 < dotProduct v (A *ᵥ v) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
    rw [← div_le_iff₀ hA_pos, stableDecompConst_def]
    exact le_csSup (bddAbove_stableDecompRatio hA hI_inj hI_surj) ⟨v, hv, rfl⟩

/-- Upper bound on `PaperLib.Matrix.stableDecompConst` from a universal stable-decomposition
inequality. -/
theorem stableDecompConst_le_of_forall_le [Nonempty n] {I : ∀ i : ι, Matrix n (loc i) ℝ}
    {A : Matrix n n ℝ} (hA : A.PosDef) {C : ℝ}
    (hC : ∀ v : n → ℝ, subspaceDecompMinEnergy I A v ≤ C * dotProduct v (A *ᵥ v)) :
    stableDecompConst I A ≤ C := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let v₀ : n → ℝ := fun j ↦ if j = i₀ then 1 else 0
  have hv₀ : v₀ ≠ 0 := fun h0 ↦ by have := congrFun h0 i₀; simp [v₀] at this
  rw [stableDecompConst_def]
  refine csSup_le ⟨_, v₀, hv₀, rfl⟩ fun _ ⟨v, hv, hr⟩ ↦ hr ▸ (div_le_iff₀ ?_).mpr (hC v)
  simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv

/-- Lower bound on `PaperLib.Matrix.stableDecompConst` from a single nonzero vector `v`. -/
theorem le_stableDecompConst_of_ge {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) {v : n → ℝ} (hv : v ≠ 0)
    {C : ℝ} (hC : C * dotProduct v (A *ᵥ v) ≤ subspaceDecompMinEnergy I A v) :
    C ≤ stableDecompConst I A := by
  have hA_pos : 0 < dotProduct v (A *ᵥ v) := by
    simpa only [star_trivial] using hA.dotProduct_mulVec_pos hv
  exact ((le_div_iff₀ hA_pos).mpr hC).trans (by
    rw [stableDecompConst_def]
    exact le_csSup (bddAbove_stableDecompRatio hA hI_inj hI_surj) ⟨v, hv, rfl⟩)

/-- **Lower overlap bound**: `1 ≤ C_ov` on nonempty `n` with `A.PosDef`, injective `I i`, and
surjective `subspaceAssembly I`. -/
theorem one_le_overlapConst [Nonempty n] {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) : 1 ≤ overlapConst I A := by
  classical
  obtain ⟨⟨i₀, c₀⟩⟩ := nonempty_sigma_of_surjective hI_surj
  let w : (Σ i, loc i) → ℝ := Pi.single ⟨i₀, c₀⟩ 1
  have hw_ne : w ≠ 0 := fun h0 ↦ by simpa [w] using congrFun h0 ⟨i₀, c₀⟩
  have hbz : ∀ i, i ≠ i₀ → (fun c ↦ w ⟨i, c⟩) = 0 := fun i hi ↦ funext fun c ↦ by simp [w, hi]
  have hIw : subspaceAssembly I *ᵥ w = I i₀ *ᵥ (fun c ↦ w ⟨i₀, c⟩) := by
    rw [subspaceAssembly_mulVec]
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hbz i hi]) (by simp)
  have hDw : dotProduct w (blockLocalOperator I A *ᵥ w) =
      dotProduct (I i₀ *ᵥ (fun c ↦ w ⟨i₀, c⟩)) (A *ᵥ (I i₀ *ᵥ (fun c ↦ w ⟨i₀, c⟩))) := by
    rw [dotProduct_blockLocalOperator_mulVec]
    refine Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hbz i hi]) (by simp)
  refine le_overlapConst_of_dotProduct_ge hA hI_inj hw_ne ?_
  rw [hIw, hDw, one_mul]

end MinEnergyAttainmentNoDec

section SpectralEndpoints
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [∀ i, Fintype (loc i)] [∀ i, DecidableEq (loc i)]

private lemma isSymm_maxEigenvalue_congr {p : Type*} [Fintype p] {M N : Matrix p p ℝ}
    (hM : M.IsSymm) (hN : N.IsSymm) (h : M = N) : hM.maxEigenvalue = hN.maxEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_eq_sSup_rayleigh {p : Type*} [Fintype p] [Nonempty p]
    {M : Matrix p p ℝ} (hM : M.IsSymm) : hM.maxEigenvalue =
      sSup { r : ℝ | ∃ z : p → ℝ, z ≠ 0 ∧ r = dotProduct z (M *ᵥ z) / dotProduct z z } := by
  refine (IsGreatest.csSup_eq ?_).symm
  refine ⟨?_, fun _ ⟨z, hz, hr⟩ ↦ hr ▸ (div_le_iff₀ ?_).mpr
    (hM.dotProduct_mulVec_le_maxEigenvalue_mul z)⟩
  · obtain ⟨v, hv1, heig⟩ := hM.exists_unit_eigenvector_maxEigenvalue
    exact ⟨v, fun h0 ↦ by simp [h0] at hv1,
      by rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one, div_one]⟩
  · simpa only [star_trivial] using (dotProduct_self_star_pos_iff (v := z)).mpr hz

private lemma inv_sqrt_symm_real {p : Type*} [Fintype p] [DecidableEq p] (M : Matrix p p ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M ∧ (CFC.sqrt M)⁻¹ᵀ = (CFC.sqrt M)⁻¹ := by
  have htr : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (_root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  exact ⟨htr, by rw [transpose_nonsing_inv, htr]⟩

private lemma dotProduct_mulVec_self_of_symm_sq {p : Type*} [Fintype p]
    {S M : Matrix p p ℝ} (hS_tr : Sᵀ = S) (hS_sq : S * S = M) (v : p → ℝ) :
    dotProduct (S *ᵥ v) (S *ᵥ v) = dotProduct v (M *ᵥ v) := by
  rw [dotProduct_mulVec_left, hS_tr, mulVec_mulVec, hS_sq]

private lemma isSymm_self_mul_transpose_real {p q : Type*} [Fintype q] (B : Matrix p q ℝ) :
    (B * Bᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]

private lemma isSymm_transpose_mul_self_real {p q : Type*} [Fintype p] (B : Matrix p q ℝ) :
    (Bᵀ * B).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]

private lemma mulVec_ne_zero_of_isUnit_det {p : Type*} [Fintype p] [DecidableEq p]
    {S : Matrix p p ℝ} (hS : IsUnit S.det) {x : p → ℝ} (hx : x ≠ 0) :
    S *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
  have h1 := congrArg (S⁻¹ *ᵥ ·) h0
  rwa [mulVec_mulVec, nonsing_inv_mul S hS, one_mulVec, mulVec_zero] at h1

/-- **Smallest-eigenvalue identity**: `λ_min(S_ad) = C_sd⁻¹` and `0 < C_sd`. -/
theorem minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst [Nonempty n]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    (posDef_exactSchwarzSymm hA hI_inj hI_surj).isHermitian.isSymm.minEigenvalue =
        (stableDecompConst I A)⁻¹ ∧ 0 < stableDecompConst I A := by
  -- Step 1: Invert `S_ad = A^{1/2} P_inv A^{1/2}` to `A^{-1/2} P_inv⁻¹ A^{-1/2}`.
  have hS_pd := posDef_exactSchwarzSymm hA hI_inj hI_surj
  have hP_inv := posDef_exactSchwarzPrecondInv hA hI_inj hI_surj
  set P_inv := additiveSchwarzPrecondInv (fun i ↦ (I i)ᵀ) (localOperator I A)
  set SA := CFC.sqrt A
  set S_ad := additiveSchwarzSymmMatrix (fun i ↦ (I i)ᵀ) (localOperator I A) A
  have hSA_det : IsUnit SA.det :=
    (isUnit_iff_isUnit_det SA).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hP_det : IsUnit P_inv.det := (isUnit_iff_isUnit_det P_inv).mp hP_inv.isUnit
  have hSA_tr : SAᵀ = SA := (inv_sqrt_symm_real A).1
  have hS_inv : S_ad⁻¹ = SA⁻¹ * P_inv⁻¹ * SA⁻¹ := by
    refine _root_.Matrix.inv_eq_right_inv ?_
    rw [show S_ad = SA * P_inv * SA from additiveSchwarzSymmMatrix_def _ _ _]
    calc (SA * P_inv * SA) * (SA⁻¹ * P_inv⁻¹ * SA⁻¹)
        = SA * P_inv * (SA * SA⁻¹) * P_inv⁻¹ * SA⁻¹ := by simp only [_root_.Matrix.mul_assoc]
      _ = SA * (P_inv * P_inv⁻¹) * SA⁻¹ := by
          rw [mul_nonsing_inv SA hSA_det, _root_.Matrix.mul_one]
          simp only [_root_.Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv P_inv hP_det, _root_.Matrix.mul_one, mul_nonsing_inv SA hSA_det]
  -- Step 2: Relate the Rayleigh quotients of `S_ad⁻¹` (via `u = A^{1/2} v`) to `C_sd`.
  have hquad_Sinv : ∀ v : n → ℝ,
      dotProduct (SA *ᵥ v) (S_ad⁻¹ *ᵥ (SA *ᵥ v)) = dotProduct v (P_inv⁻¹ *ᵥ v) := fun v ↦
    calc dotProduct (SA *ᵥ v) (S_ad⁻¹ *ᵥ (SA *ᵥ v))
        = dotProduct (SA *ᵥ v) ((SA⁻¹ * P_inv⁻¹) *ᵥ (SA⁻¹ *ᵥ (SA *ᵥ v))) := by
            rw [hS_inv, ← mulVec_mulVec]
      _ = dotProduct (SA *ᵥ v) (SA⁻¹ *ᵥ (P_inv⁻¹ *ᵥ v)) := by
            rw [show SA⁻¹ *ᵥ (SA *ᵥ v) = v by
              rw [mulVec_mulVec, nonsing_inv_mul SA hSA_det, one_mulVec], ← mulVec_mulVec]
      _ = dotProduct v (SAᵀ *ᵥ (SA⁻¹ *ᵥ (P_inv⁻¹ *ᵥ v))) := dotProduct_mulVec_left SA v _
      _ = dotProduct v (P_inv⁻¹ *ᵥ v) := by
            rw [hSA_tr, mulVec_mulVec, mul_nonsing_inv SA hSA_det, one_mulVec]
  have hSA_sq : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hquad_A : ∀ v : n → ℝ, dotProduct (SA *ᵥ v) (SA *ᵥ v) = dotProduct v (A *ᵥ v) :=
    dotProduct_mulVec_self_of_symm_sq hSA_tr hSA_sq
  have hset_eq :
      { r : ℝ | ∃ v : n → ℝ, v ≠ 0 ∧ r = subspaceDecompMinEnergy I A v / dotProduct v (A *ᵥ v) } =
      { r : ℝ | ∃ u : n → ℝ, u ≠ 0 ∧ r = dotProduct u (S_ad⁻¹ *ᵥ u) / dotProduct u u } := by
    ext r; constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨SA *ᵥ v, mulVec_ne_zero_of_isUnit_det hSA_det hv, by
        rw [subspaceDecompMinEnergy_eq_dotProduct_inv hA hI_inj hI_surj v, hquad_Sinv v, hquad_A v]⟩
    · rintro ⟨u, hu, rfl⟩
      let v := SA⁻¹ *ᵥ u
      have hvu : SA *ᵥ v = u := by
        dsimp [v]; rw [mulVec_mulVec, mul_nonsing_inv SA hSA_det, one_mulVec]
      refine ⟨v, fun h0 ↦ hu (by rw [← hvu, h0, mulVec_zero]), ?_⟩
      rw [subspaceDecompMinEnergy_eq_dotProduct_inv hA hI_inj hI_surj v, ← hvu, hquad_Sinv v,
        hquad_A v]
  -- Step 3: Conclude `C_sd = λ_max(S_ad⁻¹) = λ_min(S_ad)⁻¹ > 0`.
  have hCsd_eq : stableDecompConst I A = (hS_pd.isHermitian.isSymm.minEigenvalue)⁻¹ := by
    rw [stableDecompConst_def, hset_eq,
      ← isSymm_maxEigenvalue_eq_sSup_rayleigh hS_pd.inv.isHermitian.isSymm,
      hS_pd.maxEigenvalue_inv]
  exact ⟨by rw [hCsd_eq, inv_inv],
    by rw [hCsd_eq]; exact inv_pos.mpr hS_pd.isSymm_minEigenvalue_pos⟩

/-- **Largest-eigenvalue identity**: `λ_max(S_ad) = C_ov`. -/
theorem maxEigenvalue_exactSchwarzSymm_eq_overlapConst [Nonempty n]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    (posDef_exactSchwarzSymm hA hI_inj hI_surj).isHermitian.isSymm.maxEigenvalue =
      overlapConst I A := by
  -- Step 1: Factor `S_ad = T Tᵀ` with `T = A^{1/2} I D^{-1/2}`.
  have hne_sigma : Nonempty (Σ i, loc i) := nonempty_sigma_of_surjective hI_surj
  have hS_pd := posDef_exactSchwarzSymm hA hI_inj hI_surj
  have hD := posDef_blockLocalOperator hA hI_inj
  set D := blockLocalOperator I A
  set SD := CFC.sqrt D
  set SA := CFC.sqrt A
  set T : Matrix n (Σ i, loc i) ℝ := SA * subspaceAssembly I * SD⁻¹
  have hSD_det : IsUnit SD.det :=
    (isUnit_iff_isUnit_det SD).mp (hD.isStrictlyPositive.isUnit_cfcSqrt D)
  have hSA_tr : SAᵀ = SA := (inv_sqrt_symm_real A).1
  have hSD_tr : SDᵀ = SD := (inv_sqrt_symm_real D).1
  have hSA_sq : SA * SA = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSD_sq : SD * SD = D := CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  have hloc_unit : ∀ i, IsUnit (localOperator I A i) :=
    fun i ↦ (posDef_localOperator hA (hI_inj i)).isUnit
  have hTT_eq : T * Tᵀ = additiveSchwarzSymmMatrix (fun i ↦ (I i)ᵀ) (localOperator I A) A := by
    dsimp [T]; rw [transpose_mul, transpose_mul, hSA_tr, (inv_sqrt_symm_real D).2]
    calc SA * subspaceAssembly I * SD⁻¹ * (SD⁻¹ * ((subspaceAssembly I)ᵀ * SA))
        = SA * (subspaceAssembly I * (SD⁻¹ * SD⁻¹) * (subspaceAssembly I)ᵀ) * SA := by
            simp only [_root_.Matrix.mul_assoc]
      _ = SA * (subspaceAssembly I * D⁻¹ * (subspaceAssembly I)ᵀ) * SA := by
            rw [← _root_.Matrix.mul_inv_rev, hSD_sq]
      _ = additiveSchwarzSymmMatrix (fun i ↦ (I i)ᵀ) (localOperator I A) A := by
            rw [← exactSchwarzPrecondInv_eq I A hloc_unit, additiveSchwarzSymmMatrix_def]
  -- Step 2: Identify the overlap Rayleigh set with the Rayleigh set of `Tᵀ T` via `z = D^{1/2} w`.
  have hset_eq :
      { r : ℝ | ∃ w : (Σ i, loc i) → ℝ, w ≠ 0 ∧
        r = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) /
          dotProduct w (D *ᵥ w) } =
      { r : ℝ | ∃ z : (Σ i, loc i) → ℝ, z ≠ 0 ∧
        r = dotProduct z ((Tᵀ * T) *ᵥ z) / dotProduct z z } := by
    have hnum_id : ∀ w : (Σ i, loc i) → ℝ,
        dotProduct (SD *ᵥ w) ((Tᵀ * T) *ᵥ (SD *ᵥ w)) =
          dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) := fun w ↦ by
      have hTw : T *ᵥ (SD *ᵥ w) = SA *ᵥ (subspaceAssembly I *ᵥ w) := by
        dsimp [T]; rw [mulVec_mulVec, _root_.Matrix.mul_assoc, mulVec_mulVec,
          nonsing_inv_mul SD hSD_det, _root_.Matrix.mul_one, ← mulVec_mulVec]
      calc dotProduct (SD *ᵥ w) ((Tᵀ * T) *ᵥ (SD *ᵥ w))
          = dotProduct (T *ᵥ (SD *ᵥ w)) (T *ᵥ (SD *ᵥ w)) := by
              rw [← mulVec_mulVec, ← dotProduct_mulVec_left]
        _ = dotProduct (SA *ᵥ (subspaceAssembly I *ᵥ w)) (SA *ᵥ (subspaceAssembly I *ᵥ w)) := by
            rw [hTw]
        _ = dotProduct (subspaceAssembly I *ᵥ w) (A *ᵥ (subspaceAssembly I *ᵥ w)) :=
            dotProduct_mulVec_self_of_symm_sq hSA_tr hSA_sq (subspaceAssembly I *ᵥ w)
    have hden_id : ∀ w : (Σ i, loc i) → ℝ,
        dotProduct (SD *ᵥ w) (SD *ᵥ w) = dotProduct w (D *ᵥ w) :=
      dotProduct_mulVec_self_of_symm_sq hSD_tr hSD_sq
    ext r; constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨SD *ᵥ w, mulVec_ne_zero_of_isUnit_det hSD_det hw, by rw [hnum_id w, hden_id w]⟩
    · rintro ⟨z, hz, rfl⟩
      let w := SD⁻¹ *ᵥ z
      have hwz : SD *ᵥ w = z := by
        dsimp [w]; rw [mulVec_mulVec, mul_nonsing_inv SD hSD_det, one_mulVec]
      refine ⟨w, fun h0 ↦ hz (by rw [← hwz, h0, mulVec_zero]), ?_⟩
      rw [← hwz, hnum_id w, hden_id w]
  -- Step 3: Conclude `λ_max(S_ad) = λ_max(T Tᵀ) = λ_max(Tᵀ T) = C_ov`.
  rw [isSymm_maxEigenvalue_congr hS_pd.isHermitian.isSymm (isSymm_self_mul_transpose_real T)
      hTT_eq.symm, maxEigenvalue_mul_transpose_self_eq T (isSymm_self_mul_transpose_real T)
      (isSymm_transpose_mul_self_real T),
    isSymm_maxEigenvalue_eq_sSup_rayleigh (isSymm_transpose_mul_self_real T),
    ← hset_eq, overlapConst_def]

/-- **Exact spectral condition number identity**: `κ₂(S_ad) = C_sd * C_ov`. -/
theorem spectralCond_exactSchwarzSymm_eq_mul [Nonempty n]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) :
    (posDef_exactSchwarzSymm hA hI_inj hI_surj).spectralCond =
      stableDecompConst I A * overlapConst I A := by
  have ⟨hmin, _⟩ := minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst hA hI_inj hI_surj
  have hmax := maxEigenvalue_exactSchwarzSymm_eq_overlapConst hA hI_inj hI_surj
  rw [PosDef.spectralCond_def, hmin, hmax, div_inv_eq_mul, mul_comm]

end SpectralEndpoints

section RayleighNoDec
variable {ι n : Type*} {loc : ι → Type*} [Fintype ι] [DecidableEq ι] [Fintype n]
  [∀ i, Fintype (loc i)]

/-- Strict positivity `0 < stableDecompConst I A` under `A.PosDef`, injective local prolongations,
and surjective assembly on nonempty `n`. -/
theorem stableDecompConst_pos [Nonempty n] {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ}
    (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) : 0 < stableDecompConst I A := by
  classical
  exact (minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst hA hI_inj hI_surj).2

/-- **Exact two-sided `A`-energy Rayleigh sandwich** for the additive Schwarz operator `P_ad`:
`C_sd⁻¹ (vᵀ A v) ≤ vᵀ A P_ad v ≤ C_ov (vᵀ A v)` for every `v : n → ℝ`. -/
theorem rayleigh_exactSchwarzMatrix [Nonempty n] [∀ i, DecidableEq (loc i)]
    {I : ∀ i : ι, Matrix n (loc i) ℝ} {A : Matrix n n ℝ} (hA : A.PosDef)
    (hI_inj : ∀ i, Function.Injective (I i).mulVec)
    (hI_surj : Function.Surjective (subspaceAssembly I).mulVec) (v : n → ℝ) :
    let P_ad := additiveSchwarzMatrix (fun i ↦ (I i)ᵀ) (localOperator I A) A
    (stableDecompConst I A)⁻¹ * dotProduct v (A *ᵥ v) ≤ dotProduct v ((A * P_ad) *ᵥ v) ∧
      dotProduct v ((A * P_ad) *ᵥ v) ≤ overlapConst I A * dotProduct v (A *ᵥ v) := by
  intro P_ad
  classical
  have hS_pd := posDef_exactSchwarzSymm hA hI_inj hI_surj
  have ⟨hmin, _⟩ := minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst hA hI_inj hI_surj
  have hmax := maxEigenvalue_exactSchwarzSymm_eq_overlapConst hA hI_inj hI_surj
  have ⟨h1, h2⟩ := dotProduct_mulVec_additiveSchwarzSymmMatrix_sqrt
    (fun i ↦ (I i)ᵀ) (localOperator I A) hA.posSemidef v
  rw [← h1, ← h2, ← hmin, ← hmax]
  exact ⟨hS_pd.isHermitian.isSymm.minEigenvalue_mul_dotProduct_le _,
    hS_pd.isHermitian.isSymm.dotProduct_mulVec_le_maxEigenvalue_mul _⟩

end RayleighNoDec

end ExactSchwarzIdentity

/-! ### 4. Concrete Non-Orthogonal `Fin 2` Witness (Private) -/

section Witness

private def exactWitnessI : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ
  | 0 => Matrix.of fun r _ ↦ if r = 0 then (1 : ℝ) else 0
  | 1 => Matrix.of fun _ _ ↦ (1 : ℝ)

private lemma exactWitnessI_injective (i : Fin 2) :
    Function.Injective (exactWitnessI i).mulVec := by
  intro u v huv; ext k; fin_cases k; fin_cases i
  · simpa [exactWitnessI, mulVec, dotProduct] using congrFun huv 0
  · simpa [exactWitnessI, mulVec, dotProduct] using congrFun huv 0

private lemma exactWitnessI_surjective :
    Function.Surjective (subspaceAssembly exactWitnessI).mulVec := by
  intro v
  refine ⟨fun ⟨i, _⟩ ↦ if i = 0 then v 0 - v 1 else v 1, ?_⟩
  rw [subspaceAssembly_mulVec, Fin.sum_univ_two]
  ext r; fin_cases r <;> simp [exactWitnessI, mulVec, dotProduct]

private lemma exactWitness_symmMatrix_eq :
    additiveSchwarzSymmMatrix (fun i ↦ (exactWitnessI i)ᵀ)
        (localOperator exactWitnessI (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (3 / 2 : ℝ) else (1 / 2 : ℝ) := by
  have hloc0 : localOperator exactWitnessI (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 1 := by
    rw [localOperator_one_mid]
    ext a b; fin_cases a; fin_cases b; simp [exactWitnessI, _root_.Matrix.mul_apply]
  have hloc1 : localOperator exactWitnessI (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 =
      Matrix.of fun _ _ ↦ (2 : ℝ) := by
    rw [localOperator_one_mid]
    ext a b; fin_cases a; fin_cases b; simp [exactWitnessI, _root_.Matrix.mul_apply]
  have hinv1 : (Matrix.of fun (_ _ : Fin 1) ↦ (2 : ℝ))⁻¹ = Matrix.of fun _ _ ↦ (1 / 2 : ℝ) :=
    _root_.Matrix.inv_eq_right_inv
      (by ext a b; fin_cases a; fin_cases b; simp [_root_.Matrix.mul_apply])
  rw [additiveSchwarzSymmMatrix_def, CFC.sqrt_one, _root_.Matrix.one_mul,
    _root_.Matrix.mul_one, additiveSchwarzPrecondInv_def, Fin.sum_univ_two, hloc0, hloc1,
    inv_one, hinv1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [exactWitnessI, _root_.Matrix.mul_apply]; norm_num

private theorem exists_exactSchwarz_witness_fin_two :
    ∃ (I : Fin 2 → Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ)
      (hA : A.PosDef) (hI_inj : ∀ i, Function.Injective (I i).mulVec)
      (hI_surj : Function.Surjective (subspaceAssembly I).mulVec),
      let hS_pd := posDef_exactSchwarzSymm hA hI_inj hI_surj
      stableDecompConst I A = 2 + Real.sqrt 2 ∧ overlapConst I A = 1 + Real.sqrt 2 / 2 ∧
      1 < overlapConst I A ∧ overlapConst I A < 2 ∧
      hS_pd.isHermitian.isSymm.minEigenvalue = 1 - Real.sqrt 2 / 2 ∧
      hS_pd.isHermitian.isSymm.maxEigenvalue = 1 + Real.sqrt 2 / 2 ∧
      hS_pd.spectralCond = 3 + 2 * Real.sqrt 2 := by
  refine ⟨exactWitnessI, 1, PosDef.one, exactWitnessI_injective, exactWitnessI_surjective, ?_⟩
  dsimp only
  -- Step 1: Evaluate the quadratic form of `S_ad` on `Fin 2`.
  have hS_pd := posDef_exactSchwarzSymm PosDef.one exactWitnessI_injective exactWitnessI_surjective
  have hS_sym := hS_pd.isHermitian.isSymm
  have hS_eq := exactWitness_symmMatrix_eq
  have hquad : ∀ x : Fin 2 → ℝ, dotProduct x (additiveSchwarzSymmMatrix
      (fun i ↦ (exactWitnessI i)ᵀ) (localOperator exactWitnessI 1) 1 *ᵥ x) =
      (3 / 2 : ℝ) * (x 0) ^ 2 + x 0 * x 1 + (1 / 2 : ℝ) * (x 1) ^ 2 := fun x ↦ by
    rw [hS_eq]; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpos2 : 0 < 2 * (1 + Real.sqrt 2) := by positivity
  -- Step 2: Pin `λ_min(S_ad) = 1 - √2 / 2` and `λ_max(S_ad) = 1 + √2 / 2`.
  have hmin_ge : 1 - Real.sqrt 2 / 2 ≤ hS_sym.minEigenvalue := by
    refine hS_sym.le_minEigenvalue_of_forall_dotProduct_le fun x ↦ ?_
    rw [hquad x]; simp only [dotProduct, Fin.sum_univ_two]
    have hid : 2 * (1 + Real.sqrt 2) * (((3 / 2 : ℝ) * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2) -
        (1 - Real.sqrt 2 / 2) * (x 0 * x 0 + x 1 * x 1)) =
        ((1 + Real.sqrt 2) * x 0 + x 1) ^ 2 := by nlinarith [hsqrt2]
    nlinarith [sq_nonneg ((1 + Real.sqrt 2) * x 0 + x 1), hpos2]
  have hmin_le : hS_sym.minEigenvalue ≤ 1 - Real.sqrt 2 / 2 := by
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then (1 : ℝ) else -(1 + Real.sqrt 2)
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this
    have heig : additiveSchwarzSymmMatrix (fun i ↦ (exactWitnessI i)ᵀ)
        (localOperator exactWitnessI 1) 1 *ᵥ v = (1 - Real.sqrt 2 / 2) • v := by
      rw [hS_eq]; ext i
      fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [hsqrt2]
    exact (hS_sym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).1
  have hmax_le : hS_sym.maxEigenvalue ≤ 1 + Real.sqrt 2 / 2 := by
    refine hS_sym.maxEigenvalue_le_of_forall_le_dotProduct fun x ↦ ?_
    rw [hquad x]; simp only [dotProduct, Fin.sum_univ_two]
    have hid : 2 * (1 + Real.sqrt 2) * ((1 + Real.sqrt 2 / 2) * (x 0 * x 0 + x 1 * x 1) -
        ((3 / 2 : ℝ) * x 0 ^ 2 + x 0 * x 1 + 1 / 2 * x 1 ^ 2)) =
        (x 0 - (1 + Real.sqrt 2) * x 1) ^ 2 := by nlinarith [hsqrt2]
    nlinarith [sq_nonneg (x 0 - (1 + Real.sqrt 2) * x 1), hpos2]
  have hmax_ge : 1 + Real.sqrt 2 / 2 ≤ hS_sym.maxEigenvalue := by
    let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 + Real.sqrt 2 else (1 : ℝ)
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num [v] at this
    have heig : additiveSchwarzSymmMatrix (fun i ↦ (exactWitnessI i)ᵀ)
        (localOperator exactWitnessI 1) 1 *ᵥ v = (1 + Real.sqrt 2 / 2) • v := by
      rw [hS_eq]; ext i
      fin_cases i <;> simp [v, mulVec, dotProduct, Fin.sum_univ_two] <;> nlinarith [hsqrt2]
    exact (hS_sym.eigenvalue_mem_Icc_of_mulVec_eq_smul hv_ne heig).2
  -- Step 3: Deduce `C_sd`, `C_ov`, and `κ₂(S_ad)` from the spectral identity.
  have hmin_eq := le_antisymm hmin_le hmin_ge
  have hmax_eq := le_antisymm hmax_le hmax_ge
  have ⟨hmin_id, hCsd_pos⟩ :=
    minEigenvalue_exactSchwarzSymm_eq_inv_stableDecompConst PosDef.one exactWitnessI_injective
      exactWitnessI_surjective
  have hmax_id := maxEigenvalue_exactSchwarzSymm_eq_overlapConst PosDef.one exactWitnessI_injective
    exactWitnessI_surjective
  have hcond_id := spectralCond_exactSchwarzSymm_eq_mul PosDef.one exactWitnessI_injective
    exactWitnessI_surjective
  have hCsd_eq : stableDecompConst exactWitnessI 1 = 2 + Real.sqrt 2 := by
    have h := congrArg (stableDecompConst exactWitnessI 1 * ·) (hmin_id.symm.trans hmin_eq)
    rw [mul_inv_cancel₀ hCsd_pos.ne'] at h; nlinarith [hsqrt2]
  have hCov_eq : overlapConst exactWitnessI 1 = 1 + Real.sqrt 2 / 2 := hmax_id.symm.trans hmax_eq
  have hsqrt2_lt2 : Real.sqrt 2 < 2 := by nlinarith [hsqrt2]
  have hcond_eq : hS_pd.spectralCond = 3 + 2 * Real.sqrt 2 := by
    rw [hcond_id, hCsd_eq, hCov_eq]; nlinarith [hsqrt2]
  exact ⟨hCsd_eq, hCov_eq, by rw [hCov_eq]; linarith, by rw [hCov_eq]; linarith,
    hmin_eq, hmax_eq, hcond_eq⟩

end Witness

end PaperLib.Matrix
