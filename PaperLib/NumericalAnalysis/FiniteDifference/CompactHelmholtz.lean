/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Singer–Turkel Compact Modified Helmholtz Operators and 3D DST-I Spectral Theory

This module develops reusable three-dimensional finite-difference matrix infrastructure on top of
`PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`, verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Three-dimensional Kronecker Dirichlet operators and orthonormal DST-I diagonalization**:
   directional second-difference operators, the 3D 7-point Dirichlet discrete Laplacian, the
   Singer–Turkel fourth-order cross-derivative operator, and the orthonormal 3D DST-I matrix,
   together with pairwise commutativity and simultaneous DST-I spectral diagonalization.
2. **Singer–Turkel cubic symbol and compact Modified Helmholtz operators**:
   the multilinear symbol `S(a, b, c) = a + b + c - (ab + bc + ca) / 6`, its sharp bounds
   `0 ≤ S(a, b, c) ≤ 16 / 3` on `[0, 4]³` (strict positivity on `(0, 4]³`), and the compact 3D
   operators `P₁` (`Matrix.compactHelmholtzLeftOp`) and `P₂` (`Matrix.compactHelmholtzRightOp`),
   proving unconditional symmetric positive definiteness of `P₁` and `-P₂` for all `h ≠ 0` and
   `h_τ ≠ 0`, exact two-sided scaled `ℓ²` operator-norm estimates, and the unconditional
   contraction bound `‖P₁⁻¹ * P₂‖ ≤ 1`.
3. **Sharpness and attainment witnesses**:
   attainment of `S(4, 4, 0) = 16 / 3`, interior positivity at `(2, 2, 2)`, and a concrete `r = 2`
   CFL sharpness witness refuting `1 < 1 + 2 / r² - r² / 6` while maintaining
   `‖(h_τ² / 24) • P₁‖ ≥ 3 / 2`.

## Main definitions

* `Matrix.dirichletSecondDiff1D`: negative scaled 1D Dirichlet second-difference operator
  `D₂ = -(1 / h²) • T_m`.
* `Matrix.dirichletSecondDiffX`, `Matrix.dirichletSecondDiffY`, `Matrix.dirichletSecondDiffZ`:
  three-dimensional Kronecker directional second-difference matrices.
* `Matrix.dirichletLaplacian3D`: 3D 7-point Dirichlet discrete Laplacian `Δ_h = Dₓₓ + Dᵧᵧ + D_zz`.
* `Matrix.dirichletCrossOp3D`: Singer–Turkel fourth-order cross-derivative operator
  `Υ_h = D_zz D_xx + D_yy D_zz + D_xx D_yy`.
* `Matrix.dstThreeMatrix`: orthonormal 3D DST-I matrix `Q₃ = Q_{nx} ⊗ₖ Q_{ny} ⊗ₖ Q_{nz}`.
* `Matrix.singerTurkelSymbol`: Singer–Turkel cubic symbol `S(a, b, c)`.
* `Matrix.compactHelmholtzLeftOp`, `Matrix.compactHelmholtzRightOp`: left and right Singer–Turkel
  compact Modified Helmholtz operators `P₁` and `P₂`.
* `Matrix.compactHelmholtzLeftEig`, `Matrix.compactHelmholtzRightEig`: exact 3D DST-I eigenvalues
  of `P₁` and `-P₂`.

## Main results

* `Matrix.dstThreeMatrix_mul_self`, `Matrix.dstThreeMatrix_inv`,
  `Matrix.dirichletLaplacian3D_eq_dstThreeMatrix_mul_diagonal`,
  `Matrix.dirichletCrossOp3D_eq_dstThreeMatrix_mul_diagonal`:
  3D DST-I involution and simultaneous spectral diagonalization of `Δ_h` and `Υ_h`.
* `Matrix.singerTurkelSymbol_nonneg`, `Matrix.singerTurkelSymbol_pos`,
  `Matrix.singerTurkelSymbol_le`: sharp bounds `0 ≤ S(a, b, c) ≤ 16 / 3` on `[0, 4]³`.
* `Matrix.posDef_compactHelmholtzLeftOp`, `Matrix.posDef_neg_compactHelmholtzRightOp`:
  unconditional symmetric positive definiteness of `P₁` and `-P₂` for all `h ≠ 0, h_τ ≠ 0`.
* `Matrix.l2_opNorm_compactHelmholtzRightOp_bounds`,
  `Matrix.l2_opNorm_compactHelmholtzLeftOp_bounds`,
  `Matrix.l2_opNorm_compactHelmholtzLeftOp_inv_mul_le`,
  `Matrix.l2_opNorm_compactHelmholtzLeftOp_inv_mul_ge`:
  two-sided scaled `ℓ²` operator-norm bounds and unconditional contraction `‖P₁⁻¹ * P₂‖ ≤ 1`.
* `Matrix.singerTurkelSymbol_four_four_zero`, `Matrix.compactHelmholtz_cfl_two_sharpness`:
  attainment and CFL threshold sharpness witnesses.

## References

* R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial Differential Equations*,
  SIAM, 2007, `doi:10.1137/1.9780898717839`.
* B. Gustafsson, *High Order Difference Methods for Time Dependent PDE*, Springer, 2007,
  `doi:10.1007/978-3-540-74993-6`.
* I. Singer and E. Turkel, *High-order finite difference methods for the Helmholtz equation*,
  Comput. Methods Appl. Mech. Engrg., 1998, `doi:10.1016/s0045-7825(98)00023-1`.
* I. Singer and E. Turkel, *Sixth-order accurate finite difference schemes for the Helmholtz
  equation*, J. Comput. Acoust., 2006, `doi:10.1142/s0218396x06003050`.
-/

public section

open scoped BigOperators Kronecker Matrix.Norms.L2Operator

namespace Matrix

/-! ### 1. Three-Dimensional Kronecker Dirichlet Operators and Orthonormal DST-I -/

section ThreeDimKroneckerDirichlet

/-- Negative scaled 1D Dirichlet second-difference operator `D₂ = -(1 / h²) • T_m` on `Fin m`. -/
@[expose] noncomputable def dirichletSecondDiff1D (m : ℕ) (h : ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  (-(1 / h ^ 2)) • poissonTridiag m

/-- Definitional unfolding of `Matrix.dirichletSecondDiff1D`. -/
theorem dirichletSecondDiff1D_def (m : ℕ) (h : ℝ) :
    dirichletSecondDiff1D m h = (-(1 / h ^ 2)) • poissonTridiag m :=
  rfl

/-- Entry formula for `Matrix.dirichletSecondDiff1D`. -/
@[simp, grind =]
theorem dirichletSecondDiff1D_apply (m : ℕ) (h : ℝ) (i j : Fin m) :
    dirichletSecondDiff1D m h i j = -(1 / h ^ 2) * poissonTridiag m i j :=
  rfl

/-- `Matrix.dirichletSecondDiff1D m h` is symmetric. -/
theorem isSymm_dirichletSecondDiff1D (m : ℕ) (h : ℝ) : (dirichletSecondDiff1D m h).IsSymm :=
  (isSymm_poissonTridiag m).smul _

/-- Exact 1D DST-I diagonalization of `Matrix.dirichletSecondDiff1D`. -/
theorem dirichletSecondDiff1D_eq_dstOneMatrix_mul_diagonal (m : ℕ) (h : ℝ) :
    dirichletSecondDiff1D m h =
      dstOneMatrix m * diagonal (fun k ↦ -(1 / h ^ 2) * poissonTridiagEig m k) *
        dstOneMatrix m := by
  rw [dirichletSecondDiff1D_def, poissonTridiag_eq_dstOneMatrix_mul_diagonal,
    ← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  rfl

/-- Three-dimensional `x`-direction second-difference matrix `D₂(nx) ⊗ₖ 1_ny ⊗ₖ 1_nz`. -/
@[expose] noncomputable def dirichletSecondDiffX (h : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  dirichletSecondDiff1D nx h ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ
    (1 : Matrix (Fin nz) (Fin nz) ℝ)

/-- Definitional unfolding of `Matrix.dirichletSecondDiffX`. -/
theorem dirichletSecondDiffX_def (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffX h nx ny nz =
      dirichletSecondDiff1D nx h ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ
        (1 : Matrix (Fin nz) (Fin nz) ℝ) :=
  rfl

/-- Three-dimensional `y`-direction second-difference matrix `1_nx ⊗ₖ D₂(ny) ⊗ₖ 1_nz`. -/
@[expose] noncomputable def dirichletSecondDiffY (h : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ dirichletSecondDiff1D ny h ⊗ₖ
    (1 : Matrix (Fin nz) (Fin nz) ℝ)

/-- Definitional unfolding of `Matrix.dirichletSecondDiffY`. -/
theorem dirichletSecondDiffY_def (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffY h nx ny nz =
      (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ dirichletSecondDiff1D ny h ⊗ₖ
        (1 : Matrix (Fin nz) (Fin nz) ℝ) :=
  rfl

/-- Three-dimensional `z`-direction second-difference matrix `1_nx ⊗ₖ 1_ny ⊗ₖ D₂(nz)`. -/
@[expose] noncomputable def dirichletSecondDiffZ (h : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ
    dirichletSecondDiff1D nz h

/-- Definitional unfolding of `Matrix.dirichletSecondDiffZ`. -/
theorem dirichletSecondDiffZ_def (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffZ h nx ny nz =
      (1 : Matrix (Fin nx) (Fin nx) ℝ) ⊗ₖ (1 : Matrix (Fin ny) (Fin ny) ℝ) ⊗ₖ
        dirichletSecondDiff1D nz h :=
  rfl

/-- Three-dimensional 7-point Dirichlet discrete Laplacian `Δ_h = Dₓₓ + Dᵧᵧ + D_zz`. -/
@[expose] noncomputable def dirichletLaplacian3D (h : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  dirichletSecondDiffX h nx ny nz + dirichletSecondDiffY h nx ny nz +
    dirichletSecondDiffZ h nx ny nz

/-- Definitional unfolding of `Matrix.dirichletLaplacian3D`. -/
theorem dirichletLaplacian3D_def (h : ℝ) (nx ny nz : ℕ) :
    dirichletLaplacian3D h nx ny nz =
      dirichletSecondDiffX h nx ny nz + dirichletSecondDiffY h nx ny nz +
        dirichletSecondDiffZ h nx ny nz :=
  rfl

/-- Singer–Turkel fourth-order cross-derivative operator `Υ_h = D_zz D_xx + D_yy D_zz + D_xx D_yy`.
-/
@[expose] noncomputable def dirichletCrossOp3D (h : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  dirichletSecondDiffZ h nx ny nz * dirichletSecondDiffX h nx ny nz +
    dirichletSecondDiffY h nx ny nz * dirichletSecondDiffZ h nx ny nz +
    dirichletSecondDiffX h nx ny nz * dirichletSecondDiffY h nx ny nz

/-- Definitional unfolding of `Matrix.dirichletCrossOp3D`. -/
theorem dirichletCrossOp3D_def (h : ℝ) (nx ny nz : ℕ) :
    dirichletCrossOp3D h nx ny nz =
      dirichletSecondDiffZ h nx ny nz * dirichletSecondDiffX h nx ny nz +
        dirichletSecondDiffY h nx ny nz * dirichletSecondDiffZ h nx ny nz +
        dirichletSecondDiffX h nx ny nz * dirichletSecondDiffY h nx ny nz :=
  rfl

/-- Orthonormal 3D DST-I matrix `Q₃ = Q_{nx} ⊗ₖ Q_{ny} ⊗ₖ Q_{nz}` on `(Fin nx × Fin ny) × Fin nz`.
-/
@[expose] noncomputable def dstThreeMatrix (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  dstOneMatrix nx ⊗ₖ dstOneMatrix ny ⊗ₖ dstOneMatrix nz

/-- Definitional unfolding of `Matrix.dstThreeMatrix`. -/
theorem dstThreeMatrix_def (nx ny nz : ℕ) :
    dstThreeMatrix nx ny nz = dstOneMatrix nx ⊗ₖ dstOneMatrix ny ⊗ₖ dstOneMatrix nz :=
  rfl

/-- `Matrix.dstThreeMatrix nx ny nz` is symmetric. -/
theorem isSymm_dstThreeMatrix (nx ny nz : ℕ) : (dstThreeMatrix nx ny nz).IsSymm := by
  rw [IsSymm, dstThreeMatrix_def, transpose_kronecker, transpose_kronecker,
    (isSymm_dstOneMatrix nx).eq, (isSymm_dstOneMatrix ny).eq, (isSymm_dstOneMatrix nz).eq]

/-- `Matrix.dstThreeMatrix nx ny nz` is an involution: `Q₃ * Q₃ = 1`. -/
@[simp]
theorem dstThreeMatrix_mul_self (nx ny nz : ℕ) :
    dstThreeMatrix nx ny nz * dstThreeMatrix nx ny nz = 1 := by
  rw [dstThreeMatrix_def, ← mul_kronecker_mul, ← mul_kronecker_mul, dstOneMatrix_mul_self,
    dstOneMatrix_mul_self, dstOneMatrix_mul_self, one_kronecker_one, one_kronecker_one]

/-- `Matrix.dstThreeMatrix nx ny nz` is invertible (`IsUnit`). -/
theorem isUnit_dstThreeMatrix (nx ny nz : ℕ) : IsUnit (dstThreeMatrix nx ny nz) :=
  ⟨⟨dstThreeMatrix nx ny nz, dstThreeMatrix nx ny nz,
    dstThreeMatrix_mul_self nx ny nz, dstThreeMatrix_mul_self nx ny nz⟩, rfl⟩

/-- `Matrix.dstThreeMatrix nx ny nz` equals its own inverse. -/
@[simp]
theorem dstThreeMatrix_inv (nx ny nz : ℕ) :
    (dstThreeMatrix nx ny nz)⁻¹ = dstThreeMatrix nx ny nz :=
  inv_eq_right_inv (dstThreeMatrix_mul_self nx ny nz)

private lemma one_eq_dstOneMatrix_mul_diagonal_mul (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) ℝ) =
      dstOneMatrix m * diagonal (fun _ ↦ (1 : ℝ)) * dstOneMatrix m := by
  rw [diagonal_one, Matrix.mul_one, dstOneMatrix_mul_self]

private lemma diagonal_kron3 {m n p : Type*} [DecidableEq m] [DecidableEq n] [DecidableEq p]
    (a : m → ℝ) (b : n → ℝ) (c : p → ℝ) :
    diagonal a ⊗ₖ diagonal b ⊗ₖ diagonal c =
      diagonal (fun ijk : (m × n) × p ↦ a ijk.1.1 * b ijk.1.2 * c ijk.2) := by
  rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]

private lemma dstThree_conj_diagonal_kron3 {nx ny nz : ℕ}
    {Ax : Matrix (Fin nx) (Fin nx) ℝ} {By : Matrix (Fin ny) (Fin ny) ℝ}
    {Cz : Matrix (Fin nz) (Fin nz) ℝ}
    {dx : Fin nx → ℝ} {dy : Fin ny → ℝ} {dz : Fin nz → ℝ}
    (hx : Ax = dstOneMatrix nx * diagonal dx * dstOneMatrix nx)
    (hy : By = dstOneMatrix ny * diagonal dy * dstOneMatrix ny)
    (hz : Cz = dstOneMatrix nz * diagonal dz * dstOneMatrix nz) :
    Ax ⊗ₖ By ⊗ₖ Cz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦ dx k.1.1 * dy k.1.2 * dz k.2) *
        dstThreeMatrix nx ny nz := by
  rw [hx, hy, hz, dstThreeMatrix_def]
  simp only [mul_kronecker_mul]
  rw [diagonal_kron3]

private lemma dstThree_conj_mul {nx ny nz : ℕ} (d₁ d₂ : (Fin nx × Fin ny) × Fin nz → ℝ) :
    (dstThreeMatrix nx ny nz * diagonal d₁ * dstThreeMatrix nx ny nz) *
        (dstThreeMatrix nx ny nz * diagonal d₂ * dstThreeMatrix nx ny nz) =
      dstThreeMatrix nx ny nz * diagonal (fun k ↦ d₁ k * d₂ k) * dstThreeMatrix nx ny nz := by
  calc (dstThreeMatrix nx ny nz * diagonal d₁ * dstThreeMatrix nx ny nz) *
        (dstThreeMatrix nx ny nz * diagonal d₂ * dstThreeMatrix nx ny nz)
      = dstThreeMatrix nx ny nz * (diagonal d₁ * ((dstThreeMatrix nx ny nz *
          dstThreeMatrix nx ny nz) * (diagonal d₂ * dstThreeMatrix nx ny nz))) := by
        simp only [Matrix.mul_assoc]
    _ = dstThreeMatrix nx ny nz * (diagonal d₁ * (diagonal d₂ * dstThreeMatrix nx ny nz)) := by
        rw [dstThreeMatrix_mul_self, Matrix.one_mul]
    _ = dstThreeMatrix nx ny nz * diagonal (fun k ↦ d₁ k * d₂ k) * dstThreeMatrix nx ny nz := by
        rw [← diagonal_mul_diagonal]
        simp only [Matrix.mul_assoc]

private lemma dstThree_conj_add {nx ny nz : ℕ} (d₁ d₂ : (Fin nx × Fin ny) × Fin nz → ℝ) :
    (dstThreeMatrix nx ny nz * diagonal d₁ * dstThreeMatrix nx ny nz) +
        (dstThreeMatrix nx ny nz * diagonal d₂ * dstThreeMatrix nx ny nz) =
      dstThreeMatrix nx ny nz * diagonal (fun k ↦ d₁ k + d₂ k) * dstThreeMatrix nx ny nz := by
  rw [← Matrix.add_mul, ← Matrix.mul_add, diagonal_add]

private lemma dstThree_conj_smul {nx ny nz : ℕ} (c : ℝ) (d : (Fin nx × Fin ny) × Fin nz → ℝ) :
    c • (dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz) =
      dstThreeMatrix nx ny nz * diagonal (fun k ↦ c * d k) * dstThreeMatrix nx ny nz := by
  rw [← smul_mul_assoc, ← mul_smul_comm, ← diagonal_smul]
  rfl

private lemma dstThree_conj_neg {nx ny nz : ℕ} (d : (Fin nx × Fin ny) × Fin nz → ℝ) :
    -(dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz) =
      dstThreeMatrix nx ny nz * diagonal (fun k ↦ -d k) * dstThreeMatrix nx ny nz := by
  rw [← Matrix.neg_mul, ← Matrix.mul_neg, diagonal_neg]

private lemma one_eq_dstThree_conj (nx ny nz : ℕ) :
    (1 : Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ) =
      dstThreeMatrix nx ny nz * diagonal (fun _ ↦ (1 : ℝ)) * dstThreeMatrix nx ny nz := by
  rw [diagonal_one, Matrix.mul_one, dstThreeMatrix_mul_self]

private lemma l2_opNorm_dstThree_conj {nx ny nz : ℕ}
    (d : (Fin nx × Fin ny) × Fin nz → ℝ) :
    ‖dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz‖ = ‖d‖ := by
  let Q := dstThreeMatrix nx ny nz
  have hQmem : Q ∈ unitaryGroup ((Fin nx × Fin ny) × Fin nz) ℝ := by
    rw [mem_unitaryGroup_iff]
    change Q * Qᴴ = 1
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_dstThreeMatrix nx ny nz).eq,
      dstThreeMatrix_mul_self]
  let U : unitaryGroup ((Fin nx × Fin ny) × Fin nz) ℝ := ⟨Q, hQmem⟩
  change ‖(U : Matrix _ _ ℝ) * diagonal d * (U : Matrix _ _ ℝ)‖ = ‖d‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]

private lemma posDef_dstThree_conj {nx ny nz : ℕ} {d : (Fin nx × Fin ny) × Fin nz → ℝ}
    (hd : ∀ k, 0 < d k) :
    (dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz).PosDef := by
  have hQ_inj : Function.Injective (dstThreeMatrix nx ny nz).mulVec := fun x y hxy ↦ by
    have hmul := congrArg (dstThreeMatrix nx ny nz).mulVec hxy
    simpa only [mulVec_mulVec, dstThreeMatrix_mul_self, one_mulVec] using hmul
  have hgram := (PosDef.diagonal hd).conjTranspose_mul_mul_same hQ_inj
  simpa only [conjTranspose_eq_transpose_of_trivial,
    (isSymm_dstThreeMatrix nx ny nz).eq] using hgram

/-- 3D DST-I spectral diagonalization of `Matrix.dirichletSecondDiffX`. -/
theorem dirichletSecondDiffX_eq_dstThreeMatrix_mul_diagonal (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffX h nx ny nz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦
          -(1 / h ^ 2) * poissonTridiagEig nx k.1.1) *
        dstThreeMatrix nx ny nz := by
  rw [dirichletSecondDiffX_def]
  simpa only [mul_one] using dstThree_conj_diagonal_kron3
    (dirichletSecondDiff1D_eq_dstOneMatrix_mul_diagonal nx h)
    (one_eq_dstOneMatrix_mul_diagonal_mul ny)
    (one_eq_dstOneMatrix_mul_diagonal_mul nz)

/-- 3D DST-I spectral diagonalization of `Matrix.dirichletSecondDiffY`. -/
theorem dirichletSecondDiffY_eq_dstThreeMatrix_mul_diagonal (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffY h nx ny nz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦
          -(1 / h ^ 2) * poissonTridiagEig ny k.1.2) *
        dstThreeMatrix nx ny nz := by
  rw [dirichletSecondDiffY_def]
  simpa only [one_mul, mul_one] using dstThree_conj_diagonal_kron3
    (one_eq_dstOneMatrix_mul_diagonal_mul nx)
    (dirichletSecondDiff1D_eq_dstOneMatrix_mul_diagonal ny h)
    (one_eq_dstOneMatrix_mul_diagonal_mul nz)

/-- 3D DST-I spectral diagonalization of `Matrix.dirichletSecondDiffZ`. -/
theorem dirichletSecondDiffZ_eq_dstThreeMatrix_mul_diagonal (h : ℝ) (nx ny nz : ℕ) :
    dirichletSecondDiffZ h nx ny nz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦
          -(1 / h ^ 2) * poissonTridiagEig nz k.2) *
        dstThreeMatrix nx ny nz := by
  rw [dirichletSecondDiffZ_def]
  simpa only [one_mul] using dstThree_conj_diagonal_kron3
    (one_eq_dstOneMatrix_mul_diagonal_mul nx)
    (one_eq_dstOneMatrix_mul_diagonal_mul ny)
    (dirichletSecondDiff1D_eq_dstOneMatrix_mul_diagonal nz h)

/-- Pairwise commutativity of `dirichletSecondDiffX` and `dirichletSecondDiffY`. -/
theorem dirichletSecondDiffX_mul_dirichletSecondDiffY_comm (h : ℝ) (nx ny nz : ℕ) :
    Commute (dirichletSecondDiffX h nx ny nz) (dirichletSecondDiffY h nx ny nz) := by
  rw [Commute, SemiconjBy, dirichletSecondDiffX_def, dirichletSecondDiffY_def]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Pairwise commutativity of `dirichletSecondDiffY` and `dirichletSecondDiffZ`. -/
theorem dirichletSecondDiffY_mul_dirichletSecondDiffZ_comm (h : ℝ) (nx ny nz : ℕ) :
    Commute (dirichletSecondDiffY h nx ny nz) (dirichletSecondDiffZ h nx ny nz) := by
  rw [Commute, SemiconjBy, dirichletSecondDiffY_def, dirichletSecondDiffZ_def]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Pairwise commutativity of `dirichletSecondDiffZ` and `dirichletSecondDiffX`. -/
theorem dirichletSecondDiffZ_mul_dirichletSecondDiffX_comm (h : ℝ) (nx ny nz : ℕ) :
    Commute (dirichletSecondDiffZ h nx ny nz) (dirichletSecondDiffX h nx ny nz) := by
  rw [Commute, SemiconjBy, dirichletSecondDiffZ_def, dirichletSecondDiffX_def]
  simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

/-- Symmetry of `Matrix.dirichletLaplacian3D`. -/
theorem isSymm_dirichletLaplacian3D (h : ℝ) (nx ny nz : ℕ) :
    (dirichletLaplacian3D h nx ny nz).IsSymm := by
  have hx : (dirichletSecondDiffX h nx ny nz).IsSymm := by
    simp only [IsSymm, dirichletSecondDiffX_def, transpose_kronecker,
      (isSymm_dirichletSecondDiff1D nx h).eq, isSymm_one.eq]
  have hy : (dirichletSecondDiffY h nx ny nz).IsSymm := by
    simp only [IsSymm, dirichletSecondDiffY_def, transpose_kronecker,
      (isSymm_dirichletSecondDiff1D ny h).eq, isSymm_one.eq]
  have hz : (dirichletSecondDiffZ h nx ny nz).IsSymm := by
    simp only [IsSymm, dirichletSecondDiffZ_def, transpose_kronecker,
      (isSymm_dirichletSecondDiff1D nz h).eq, isSymm_one.eq]
  exact (hx.add hy).add hz

private lemma neg_kronecker_left {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    -(A ⊗ₖ B) = (-A) ⊗ₖ B := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

private lemma neg_kronecker_right {m n : Type*} (A : Matrix m m ℝ) (B : Matrix n n ℝ) :
    -(A ⊗ₖ B) = A ⊗ₖ (-B) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp

/-- Negating `Matrix.dirichletLaplacian3D` yields `kroneckerSum3` of `dirichletLaplacian1D`. -/
theorem neg_dirichletLaplacian3D_eq_kroneckerSum3 (h : ℝ) (nx ny nz : ℕ) :
    -(dirichletLaplacian3D h nx ny nz) =
      kroneckerSum3 (dirichletLaplacian1D nx h) (dirichletLaplacian1D ny h)
        (dirichletLaplacian1D nz h) := by
  have h1D : ∀ m : ℕ, -dirichletSecondDiff1D m h = dirichletLaplacian1D m h := fun m ↦ by
    rw [dirichletSecondDiff1D_def, dirichletLaplacian1D_def, ← neg_smul, neg_neg]
  rw [dirichletLaplacian3D_def, dirichletSecondDiffX_def, dirichletSecondDiffY_def,
    dirichletSecondDiffZ_def, kroneckerSum3_def, kroneckerSum_def, kroneckerSum_def,
    neg_add, neg_add, neg_kronecker_left, neg_kronecker_left, neg_kronecker_left,
    neg_kronecker_right, neg_kronecker_right, h1D, h1D, h1D, add_kronecker, one_kronecker_one]

/-- Exact 3D DST-I spectral diagonalization of `Matrix.dirichletLaplacian3D`. -/
theorem dirichletLaplacian3D_eq_dstThreeMatrix_mul_diagonal (h : ℝ) (nx ny nz : ℕ) :
    dirichletLaplacian3D h nx ny nz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦
          -(1 / h ^ 2) * (poissonTridiagEig nx k.1.1 + poissonTridiagEig ny k.1.2 +
            poissonTridiagEig nz k.2)) *
        dstThreeMatrix nx ny nz := by
  rw [dirichletLaplacian3D_def,
    dirichletSecondDiffX_eq_dstThreeMatrix_mul_diagonal,
    dirichletSecondDiffY_eq_dstThreeMatrix_mul_diagonal,
    dirichletSecondDiffZ_eq_dstThreeMatrix_mul_diagonal,
    dstThree_conj_add, dstThree_conj_add]
  exact congrArg
    (fun d ↦ dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz)
    (funext fun k ↦ by ring)

/-- Exact 3D DST-I spectral diagonalization of `Matrix.dirichletCrossOp3D`. -/
theorem dirichletCrossOp3D_eq_dstThreeMatrix_mul_diagonal (h : ℝ) (nx ny nz : ℕ) :
    dirichletCrossOp3D h nx ny nz =
      dstThreeMatrix nx ny nz *
        diagonal (fun k : (Fin nx × Fin ny) × Fin nz ↦
          (1 / h ^ 4) * (poissonTridiagEig nz k.2 * poissonTridiagEig nx k.1.1 +
            poissonTridiagEig ny k.1.2 * poissonTridiagEig nz k.2 +
            poissonTridiagEig nx k.1.1 * poissonTridiagEig ny k.1.2)) *
        dstThreeMatrix nx ny nz := by
  rw [dirichletCrossOp3D_def,
    dirichletSecondDiffX_eq_dstThreeMatrix_mul_diagonal,
    dirichletSecondDiffY_eq_dstThreeMatrix_mul_diagonal,
    dirichletSecondDiffZ_eq_dstThreeMatrix_mul_diagonal,
    dstThree_conj_mul, dstThree_conj_mul, dstThree_conj_mul,
    dstThree_conj_add, dstThree_conj_add]
  exact congrArg
    (fun d ↦ dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz)
    (funext fun k ↦ by ring)

/-- Symmetry of `Matrix.dirichletCrossOp3D`. -/
theorem isSymm_dirichletCrossOp3D (h : ℝ) (nx ny nz : ℕ) :
    (dirichletCrossOp3D h nx ny nz).IsSymm := by
  rw [dirichletCrossOp3D_eq_dstThreeMatrix_mul_diagonal, IsSymm, transpose_mul, transpose_mul,
    (isSymm_dstThreeMatrix nx ny nz).eq, diagonal_transpose, Matrix.mul_assoc]

end ThreeDimKroneckerDirichlet

/-! ### 2. Singer–Turkel Cubic Symbol and Compact Modified Helmholtz Operators -/

section SingerTurkelAndHelmholtz

/-- The Singer–Turkel cubic symbol `S(a, b, c) = a + b + c - (a b + b c + c a) / 6`. -/
@[expose] noncomputable def singerTurkelSymbol (a b c : ℝ) : ℝ :=
  a + b + c - (a * b + b * c + c * a) / 6

/-- Definitional unfolding of `Matrix.singerTurkelSymbol`. -/
theorem singerTurkelSymbol_def (a b c : ℝ) :
    singerTurkelSymbol a b c = a + b + c - (a * b + b * c + c * a) / 6 :=
  rfl

/-- Evaluation at `(0, 0, 0)`. -/
@[simp, grind =]
theorem singerTurkelSymbol_zero : singerTurkelSymbol 0 0 0 = 0 := by
  rw [singerTurkelSymbol_def]; norm_num

/-- Cyclic multilinear factorization `S(a, b, c) = a (1 - b / 6) + b (1 - c / 6) + c (1 - a / 6)`.
-/
theorem singerTurkelSymbol_eq_factor (a b c : ℝ) :
    singerTurkelSymbol a b c = a * (1 - b / 6) + b * (1 - c / 6) + c * (1 - a / 6) := by
  rw [singerTurkelSymbol_def]; ring

/-- Nonnegativity of `Matrix.singerTurkelSymbol` on `[0, 4]³`. -/
theorem singerTurkelSymbol_nonneg {a b c : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4)
    (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    0 ≤ singerTurkelSymbol a b c := by
  rw [singerTurkelSymbol_eq_factor]
  have ha1 : 0 ≤ 1 - a / 6 := by linarith
  have hb1 : 0 ≤ 1 - b / 6 := by linarith
  have hc1 : 0 ≤ 1 - c / 6 := by linarith
  positivity

/-- Strict positivity of `Matrix.singerTurkelSymbol` on `(0, 4]³`. -/
theorem singerTurkelSymbol_pos {a b c : ℝ} (ha0 : 0 < a) (ha4 : a ≤ 4)
    (hb0 : 0 < b) (hb4 : b ≤ 4) (hc0 : 0 < c) (hc4 : c ≤ 4) :
    0 < singerTurkelSymbol a b c := by
  rw [singerTurkelSymbol_eq_factor]
  have ha1 : 0 < 1 - a / 6 := by linarith
  have hb1 : 0 < 1 - b / 6 := by linarith
  have hc1 : 0 < 1 - c / 6 := by linarith
  positivity

private lemma affine_le_max_zero_four {p q x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    x * p + q ≤ max q (4 * p + q) := by
  by_cases hp : 0 ≤ p
  · exact le_max_of_le_right (by nlinarith)
  · exact le_max_of_le_left (by nlinarith)

/-- Sharp upper bound `singerTurkelSymbol a b c ≤ 16 / 3` on `[0, 4]³` (attained at `(4, 4, 0)`).
-/
theorem singerTurkelSymbol_le {a b c : ℝ} (ha0 : 0 ≤ a) (ha4 : a ≤ 4)
    (hb0 : 0 ≤ b) (hb4 : b ≤ 4) (hc0 : 0 ≤ c) (hc4 : c ≤ 4) :
    singerTurkelSymbol a b c ≤ 16 / 3 := by
  -- Reduce sequentially to the vertices `{0, 4}³` using affinity in each coordinate.
  have hc_step : singerTurkelSymbol a b c ≤
      max (singerTurkelSymbol a b 0) (singerTurkelSymbol a b 4) := by
    have hlin : singerTurkelSymbol a b c =
        c * (1 - (a + b) / 6) + (a + b - a * b / 6) := by
      rw [singerTurkelSymbol_def]; ring
    rw [hlin]
    exact (affine_le_max_zero_four hc0 hc4).trans_eq (by
      rw [singerTurkelSymbol_def, singerTurkelSymbol_def]; congr 1 <;> ring)
  have hxy : ∀ z : ℝ, 0 ≤ z → z ≤ 4 → singerTurkelSymbol a b z ≤ 16 / 3 := fun z hz0 hz4 ↦ by
    have hb_step : singerTurkelSymbol a b z ≤
        max (singerTurkelSymbol a 0 z) (singerTurkelSymbol a 4 z) := by
      have hlin : singerTurkelSymbol a b z =
          b * (1 - (a + z) / 6) + (a + z - a * z / 6) := by
        rw [singerTurkelSymbol_def]; ring
      rw [hlin]
      exact (affine_le_max_zero_four hb0 hb4).trans_eq (by
        rw [singerTurkelSymbol_def, singerTurkelSymbol_def]; congr 1 <;> ring)
    refine hb_step.trans (max_le ?_ ?_)
    · have hlin : singerTurkelSymbol a 0 z = a * (1 - z / 6) + z := by
        rw [singerTurkelSymbol_def]; ring
      rw [hlin]
      refine (affine_le_max_zero_four ha0 ha4).trans (max_le ?_ ?_) <;> linarith
    · have hlin : singerTurkelSymbol a 4 z = a * (1 / 3 - z / 6) + (4 + z / 3) := by
        rw [singerTurkelSymbol_def]; ring
      rw [hlin]
      refine (affine_le_max_zero_four ha0 ha4).trans (max_le ?_ ?_) <;> linarith
  exact hc_step.trans (max_le (hxy 0 le_rfl (by norm_num)) (hxy 4 (by norm_num) le_rfl))

/-- Singer–Turkel left compact Modified Helmholtz operator
`P₁ = -(Δ_h + (h² / 6) Υ_h) + (24 / h_τ²) (1 + 2 / r²)` with `r = h_τ / h`. -/
@[expose] noncomputable def compactHelmholtzLeftOp (h hTau : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  -(dirichletLaplacian3D h nx ny nz + (h ^ 2 / 6) • dirichletCrossOp3D h nx ny nz) +
    ((24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2)) • 1

/-- Definitional unfolding of `Matrix.compactHelmholtzLeftOp`. -/
theorem compactHelmholtzLeftOp_def (h hTau : ℝ) (nx ny nz : ℕ) :
    compactHelmholtzLeftOp h hTau nx ny nz =
      -(dirichletLaplacian3D h nx ny nz + (h ^ 2 / 6) • dirichletCrossOp3D h nx ny nz) +
        ((24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2)) • 1 :=
  rfl

/-- Singer–Turkel right compact Modified Helmholtz operator
`P₂ = (24 / h_τ²) (-1 - 2 / r² - (h² / 12) Δ_h)` with `r = h_τ / h`. -/
@[expose] noncomputable def compactHelmholtzRightOp (h hTau : ℝ) (nx ny nz : ℕ) :
    Matrix ((Fin nx × Fin ny) × Fin nz) ((Fin nx × Fin ny) × Fin nz) ℝ :=
  (24 / hTau ^ 2) •
    (-1 - (2 / (hTau / h) ^ 2) • 1 - (h ^ 2 / 12) • dirichletLaplacian3D h nx ny nz)

/-- Definitional unfolding of `Matrix.compactHelmholtzRightOp`. -/
theorem compactHelmholtzRightOp_def (h hTau : ℝ) (nx ny nz : ℕ) :
    compactHelmholtzRightOp h hTau nx ny nz =
      (24 / hTau ^ 2) •
        (-1 - (2 / (hTau / h) ^ 2) • 1 - (h ^ 2 / 12) • dirichletLaplacian3D h nx ny nz) :=
  rfl

/-- The `k`-th 3D DST-I eigenvalue of `Matrix.compactHelmholtzLeftOp`. -/
@[expose] noncomputable def compactHelmholtzLeftEig (h hTau : ℝ) (nx ny nz : ℕ)
    (k : (Fin nx × Fin ny) × Fin nz) : ℝ :=
  (24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2 +
    ((hTau / h) ^ 2 / 24) * singerTurkelSymbol (poissonTridiagEig nx k.1.1)
      (poissonTridiagEig ny k.1.2) (poissonTridiagEig nz k.2))

/-- Definitional unfolding of `Matrix.compactHelmholtzLeftEig`. -/
theorem compactHelmholtzLeftEig_def (h hTau : ℝ) (nx ny nz : ℕ)
    (k : (Fin nx × Fin ny) × Fin nz) :
    compactHelmholtzLeftEig h hTau nx ny nz k =
      (24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2 +
        ((hTau / h) ^ 2 / 24) * singerTurkelSymbol (poissonTridiagEig nx k.1.1)
          (poissonTridiagEig ny k.1.2) (poissonTridiagEig nz k.2)) :=
  rfl

/-- The `k`-th 3D DST-I eigenvalue of `-Matrix.compactHelmholtzRightOp`. -/
@[expose] noncomputable def compactHelmholtzRightEig (h hTau : ℝ) (nx ny nz : ℕ)
    (k : (Fin nx × Fin ny) × Fin nz) : ℝ :=
  (24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2 -
    (poissonTridiagEig nx k.1.1 + poissonTridiagEig ny k.1.2 + poissonTridiagEig nz k.2) / 12)

/-- Definitional unfolding of `Matrix.compactHelmholtzRightEig`. -/
theorem compactHelmholtzRightEig_def (h hTau : ℝ) (nx ny nz : ℕ)
    (k : (Fin nx × Fin ny) × Fin nz) :
    compactHelmholtzRightEig h hTau nx ny nz k =
      (24 / hTau ^ 2) * (1 + 2 / (hTau / h) ^ 2 -
        (poissonTridiagEig nx k.1.1 + poissonTridiagEig ny k.1.2 +
          poissonTridiagEig nz k.2) / 12) :=
  rfl

private lemma poissonTridiagEig_lt_four (m : ℕ) (k : Fin m) :
    poissonTridiagEig m k < 4 := by
  rw [poissonTridiagEig_eq_two_sub_two_cos]
  have hcos : -1 < Real.cos (((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1)) := by
    have hgt : 0 < ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) := by positivity
    have hlt : ((k.1 + 1 : ℝ) * Real.pi) / ((m : ℝ) + 1) < Real.pi := by
      rw [div_lt_iff₀ (by positivity)]
      have hk : (k.1 : ℝ) + 1 < (m : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.isLt
      nlinarith [Real.pi_pos]
    have hinj := Real.strictAntiOn_cos ⟨hgt.le, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    simpa only [Real.cos_pi] using hinj
  linarith

private lemma compactHelmholtzLeftEig_bounds (h : ℝ) {hTau : ℝ} (ht : hTau ≠ 0)
    (nx ny nz : ℕ) (k : (Fin nx × Fin ny) × Fin nz) :
    let r := hTau / h
    1 + 2 / r ^ 2 ≤ (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k ∧
      (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k ≤
        1 + 2 / r ^ 2 + 2 * r ^ 2 / 9 := by
  let a := poissonTridiagEig nx k.1.1
  let b := poissonTridiagEig ny k.1.2
  let c := poissonTridiagEig nz k.2
  have ha0 : 0 ≤ a := (poissonTridiagEig_pos nx k.1.1).le
  have hb0 : 0 ≤ b := (poissonTridiagEig_pos ny k.1.2).le
  have hc0 : 0 ≤ c := (poissonTridiagEig_pos nz k.2).le
  have ha4 : a ≤ 4 := (poissonTridiagEig_lt_four nx k.1.1).le
  have hb4 : b ≤ 4 := (poissonTridiagEig_lt_four ny k.1.2).le
  have hc4 : c ≤ 4 := (poissonTridiagEig_lt_four nz k.2).le
  have hS_lo : 0 ≤ singerTurkelSymbol a b c := singerTurkelSymbol_nonneg ha0 ha4 hb0 hb4 hc0 hc4
  have hS_hi : singerTurkelSymbol a b c ≤ 16 / 3 :=
    singerTurkelSymbol_le ha0 ha4 hb0 hb4 hc0 hc4
  have hsimp : (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k =
      1 + 2 / (hTau / h) ^ 2 + ((hTau / h) ^ 2 / 24) * singerTurkelSymbol a b c := by
    dsimp only [a, b, c]
    rw [compactHelmholtzLeftEig_def]
    have ht2 : hTau ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp
  rw [hsimp]
  have hr2 : 0 ≤ (hTau / h) ^ 2 / 24 := by positivity
  refine ⟨by linarith [mul_nonneg hr2 hS_lo], ?_⟩
  have hmul : ((hTau / h) ^ 2 / 24) * singerTurkelSymbol a b c ≤
      ((hTau / h) ^ 2 / 24) * (16 / 3) :=
    mul_le_mul_of_nonneg_left hS_hi hr2
  linarith

private lemma compactHelmholtzRightEig_bounds (h : ℝ) {hTau : ℝ} (ht : hTau ≠ 0)
    (nx ny nz : ℕ) (k : (Fin nx × Fin ny) × Fin nz) :
    let r := hTau / h
    2 / r ^ 2 < (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k ∧
      (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k < 1 + 2 / r ^ 2 := by
  let a := poissonTridiagEig nx k.1.1
  let b := poissonTridiagEig ny k.1.2
  let c := poissonTridiagEig nz k.2
  have ha0 : 0 < a := poissonTridiagEig_pos nx k.1.1
  have hb0 : 0 < b := poissonTridiagEig_pos ny k.1.2
  have hc0 : 0 < c := poissonTridiagEig_pos nz k.2
  have ha4 : a < 4 := poissonTridiagEig_lt_four nx k.1.1
  have hb4 : b < 4 := poissonTridiagEig_lt_four ny k.1.2
  have hc4 : c < 4 := poissonTridiagEig_lt_four nz k.2
  have hsimp : (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k =
      1 + 2 / (hTau / h) ^ 2 - (a + b + c) / 12 := by
    dsimp only [a, b, c]
    rw [compactHelmholtzRightEig_def]
    have ht2 : hTau ^ 2 ≠ 0 := pow_ne_zero 2 ht
    field_simp
  rw [hsimp]
  exact ⟨by linarith, by linarith⟩

private lemma compactHelmholtzLeftEig_pos (h : ℝ) {hTau : ℝ} (ht : hTau ≠ 0) (nx ny nz : ℕ)
    (k : (Fin nx × Fin ny) × Fin nz) :
    0 < compactHelmholtzLeftEig h hTau nx ny nz k := by
  have hlo := (compactHelmholtzLeftEig_bounds h ht nx ny nz k).1
  have hscaled : 0 < (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k :=
    lt_of_lt_of_le (by positivity) hlo
  exact pos_of_mul_pos_right hscaled (by positivity)

private lemma compactHelmholtzRightEig_pos {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) (k : (Fin nx × Fin ny) × Fin nz) :
    0 < compactHelmholtzRightEig h hTau nx ny nz k := by
  have hlo := (compactHelmholtzRightEig_bounds h ht nx ny nz k).1
  have hscaled : 0 < (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k :=
    lt_trans (by positivity) hlo
  exact pos_of_mul_pos_right hscaled (by positivity)

/-- 3D DST-I spectral diagonalization of `Matrix.compactHelmholtzLeftOp` for `h ≠ 0, h_τ ≠ 0`. -/
theorem compactHelmholtzLeftOp_eq_dstThreeMatrix_mul_diagonal {h hTau : ℝ} (hh : h ≠ 0)
    (ht : hTau ≠ 0) (nx ny nz : ℕ) :
    compactHelmholtzLeftOp h hTau nx ny nz =
      dstThreeMatrix nx ny nz * diagonal (compactHelmholtzLeftEig h hTau nx ny nz) *
        dstThreeMatrix nx ny nz := by
  rw [compactHelmholtzLeftOp_def,
    dirichletLaplacian3D_eq_dstThreeMatrix_mul_diagonal,
    dirichletCrossOp3D_eq_dstThreeMatrix_mul_diagonal,
    dstThree_conj_smul, dstThree_conj_add, dstThree_conj_neg,
    one_eq_dstThree_conj, dstThree_conj_smul, dstThree_conj_add]
  refine congrArg
    (fun d ↦ dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz)
    (funext fun k ↦ ?_)
  rw [compactHelmholtzLeftEig_def, singerTurkelSymbol_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have ht2 : hTau ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp
  ring

/-- 3D DST-I spectral diagonalization of `-Matrix.compactHelmholtzRightOp` for `h ≠ 0, h_τ ≠ 0`.
-/
theorem neg_compactHelmholtzRightOp_eq_dstThreeMatrix_mul_diagonal {h hTau : ℝ} (hh : h ≠ 0)
    (ht : hTau ≠ 0) (nx ny nz : ℕ) :
    -(compactHelmholtzRightOp h hTau nx ny nz) =
      dstThreeMatrix nx ny nz * diagonal (compactHelmholtzRightEig h hTau nx ny nz) *
        dstThreeMatrix nx ny nz := by
  rw [compactHelmholtzRightOp_def,
    dirichletLaplacian3D_eq_dstThreeMatrix_mul_diagonal,
    one_eq_dstThree_conj]
  simp only [sub_eq_add_neg, dstThree_conj_smul, dstThree_conj_neg, dstThree_conj_add]
  refine congrArg
    (fun d ↦ dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz)
    (funext fun k ↦ ?_)
  rw [compactHelmholtzRightEig_def]
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh
  have ht2 : hTau ^ 2 ≠ 0 := pow_ne_zero 2 ht
  field_simp
  ring

/-- Symmetry of `Matrix.compactHelmholtzLeftOp`. -/
theorem isSymm_compactHelmholtzLeftOp (h hTau : ℝ) (nx ny nz : ℕ) :
    (compactHelmholtzLeftOp h hTau nx ny nz).IsSymm :=
  ((isSymm_dirichletLaplacian3D h nx ny nz).add
    ((isSymm_dirichletCrossOp3D h nx ny nz).smul _)).neg.add (isSymm_one.smul _)

/-- Symmetry of `Matrix.compactHelmholtzRightOp`. -/
theorem isSymm_compactHelmholtzRightOp (h hTau : ℝ) (nx ny nz : ℕ) :
    (compactHelmholtzRightOp h hTau nx ny nz).IsSymm :=
  ((isSymm_one.neg.sub (isSymm_one.smul _)).sub
    ((isSymm_dirichletLaplacian3D h nx ny nz).smul _)).smul _

/-- Unconditional symmetric positive definiteness of `Matrix.compactHelmholtzLeftOp` (`P₁`) for
all `h ≠ 0` and `h_τ ≠ 0`. -/
theorem posDef_compactHelmholtzLeftOp {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0) (nx ny nz : ℕ) :
    (compactHelmholtzLeftOp h hTau nx ny nz).PosDef := by
  rw [compactHelmholtzLeftOp_eq_dstThreeMatrix_mul_diagonal hh ht]
  exact posDef_dstThree_conj (compactHelmholtzLeftEig_pos h ht nx ny nz)

/-- Unconditional symmetric positive definiteness of `-Matrix.compactHelmholtzRightOp` (`-P₂`) for
all `h ≠ 0` and `h_τ ≠ 0`. -/
theorem posDef_neg_compactHelmholtzRightOp {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) : (-(compactHelmholtzRightOp h hTau nx ny nz)).PosDef := by
  rw [neg_compactHelmholtzRightOp_eq_dstThreeMatrix_mul_diagonal hh ht]
  exact posDef_dstThree_conj (compactHelmholtzRightEig_pos hh ht nx ny nz)

/-- Two-sided operator-norm estimate for `(h_τ² / 24) • compactHelmholtzRightOp` when
`[NeZero nx] [NeZero ny] [NeZero nz]` and `h ≠ 0, h_τ ≠ 0` (`r = h_τ / h`). -/
theorem l2_opNorm_compactHelmholtzRightOp_bounds {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz] :
    let r := hTau / h
    2 / r ^ 2 ≤ ‖(hTau ^ 2 / 24) • compactHelmholtzRightOp h hTau nx ny nz‖ ∧
      ‖(hTau ^ 2 / 24) • compactHelmholtzRightOp h hTau nx ny nz‖ ≤ 1 + 2 / r ^ 2 := by
  have hneg : ‖(hTau ^ 2 / 24) • compactHelmholtzRightOp h hTau nx ny nz‖ =
      ‖(hTau ^ 2 / 24) • (-(compactHelmholtzRightOp h hTau nx ny nz))‖ := by
    rw [smul_neg, norm_neg]
  rw [hneg, neg_compactHelmholtzRightOp_eq_dstThreeMatrix_mul_diagonal hh ht,
    dstThree_conj_smul, l2_opNorm_dstThree_conj]
  let k0 : (Fin nx × Fin ny) × Fin nz :=
    ((⟨0, NeZero.pos nx⟩, ⟨0, NeZero.pos ny⟩), ⟨0, NeZero.pos nz⟩)
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_⟩
  · have hb := compactHelmholtzRightEig_bounds h ht nx ny nz k0
    have hnn : 0 ≤ (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k0 :=
      le_trans (by positivity) hb.1.le
    have hle := norm_le_pi_norm
      (fun k ↦ (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k) k0
    rw [Real.norm_of_nonneg hnn] at hle
    exact hb.1.le.trans hle
  · have hb := compactHelmholtzRightEig_bounds h ht nx ny nz k
    have hnn : 0 ≤ (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k :=
      le_trans (by positivity) hb.1.le
    rw [Real.norm_of_nonneg hnn]
    exact hb.2.le

/-- Two-sided operator-norm estimate for `(h_τ² / 24) • compactHelmholtzLeftOp` when
`[NeZero nx] [NeZero ny] [NeZero nz]` and `h ≠ 0, h_τ ≠ 0` (`r = h_τ / h`), using the sharp
bound `1 + 2 / r² ≤ ‖(h_τ² / 24) • P₁‖ ≤ 1 + 2 / r² + 2 r² / 9`. -/
theorem l2_opNorm_compactHelmholtzLeftOp_bounds {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz] :
    let r := hTau / h
    1 + 2 / r ^ 2 ≤ ‖(hTau ^ 2 / 24) • compactHelmholtzLeftOp h hTau nx ny nz‖ ∧
      ‖(hTau ^ 2 / 24) • compactHelmholtzLeftOp h hTau nx ny nz‖ ≤
        1 + 2 / r ^ 2 + 2 * r ^ 2 / 9 := by
  rw [compactHelmholtzLeftOp_eq_dstThreeMatrix_mul_diagonal hh ht, dstThree_conj_smul,
    l2_opNorm_dstThree_conj]
  let k0 : (Fin nx × Fin ny) × Fin nz :=
    ((⟨0, NeZero.pos nx⟩, ⟨0, NeZero.pos ny⟩), ⟨0, NeZero.pos nz⟩)
  refine ⟨?_, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ ?_⟩
  · have hb := compactHelmholtzLeftEig_bounds h ht nx ny nz k0
    have hnn : 0 ≤ (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k0 :=
      le_trans (by positivity) hb.1
    have hle := norm_le_pi_norm
      (fun k ↦ (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k) k0
    rw [Real.norm_of_nonneg hnn] at hle
    exact hb.1.trans hle
  · have hb := compactHelmholtzLeftEig_bounds h ht nx ny nz k
    have hnn : 0 ≤ (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k :=
      le_trans (by positivity) hb.1
    rw [Real.norm_of_nonneg hnn]
    exact hb.2

private lemma compactHelmholtzLeftOp_inv_eq {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) :
    (compactHelmholtzLeftOp h hTau nx ny nz)⁻¹ =
      dstThreeMatrix nx ny nz * diagonal (fun k ↦ (compactHelmholtzLeftEig h hTau nx ny nz k)⁻¹) *
        dstThreeMatrix nx ny nz := by
  rw [compactHelmholtzLeftOp_eq_dstThreeMatrix_mul_diagonal hh ht]
  refine Matrix.inv_eq_right_inv ?_
  rw [dstThree_conj_mul]
  have hdiag : (fun k ↦ compactHelmholtzLeftEig h hTau nx ny nz k *
      (compactHelmholtzLeftEig h hTau nx ny nz k)⁻¹) = fun _ ↦ 1 :=
    funext fun k ↦ mul_inv_cancel₀ (compactHelmholtzLeftEig_pos h ht nx ny nz k).ne'
  rw [hdiag, ← one_eq_dstThree_conj]

private lemma compactHelmholtzLeftOp_inv_mul_neg_rightOp_eq {h hTau : ℝ} (hh : h ≠ 0)
    (ht : hTau ≠ 0) (nx ny nz : ℕ) :
    (compactHelmholtzLeftOp h hTau nx ny nz)⁻¹ * (-(compactHelmholtzRightOp h hTau nx ny nz)) =
      dstThreeMatrix nx ny nz *
        diagonal (fun k ↦
          compactHelmholtzRightEig h hTau nx ny nz k /
            compactHelmholtzLeftEig h hTau nx ny nz k) *
        dstThreeMatrix nx ny nz := by
  rw [compactHelmholtzLeftOp_inv_eq hh ht,
    neg_compactHelmholtzRightOp_eq_dstThreeMatrix_mul_diagonal hh ht, dstThree_conj_mul]
  refine congrArg
    (fun d ↦ dstThreeMatrix nx ny nz * diagonal d * dstThreeMatrix nx ny nz)
    (funext fun k ↦ by ring)

/-- Unconditional contraction estimate: for ALL `h ≠ 0` and `h_τ ≠ 0`,
`‖(compactHelmholtzLeftOp h hTau nx ny nz)⁻¹ * compactHelmholtzRightOp h hTau nx ny nz‖ ≤ 1`. -/
theorem l2_opNorm_compactHelmholtzLeftOp_inv_mul_le {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) :
    ‖(compactHelmholtzLeftOp h hTau nx ny nz)⁻¹ * compactHelmholtzRightOp h hTau nx ny nz‖ ≤ 1 := by
  rw [← norm_neg, ← mul_neg, compactHelmholtzLeftOp_inv_mul_neg_rightOp_eq hh ht,
    l2_opNorm_dstThree_conj]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ ?_
  have hbL := compactHelmholtzLeftEig_bounds h ht nx ny nz k
  have hbR := compactHelmholtzRightEig_bounds h ht nx ny nz k
  have hL_pos : 0 < (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k :=
    lt_of_lt_of_le (by positivity) hbL.1
  have hR_pos : 0 < (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k :=
    lt_trans (by positivity) hbR.1
  rw [← mul_div_mul_left _ _ (show (hTau ^ 2 / 24 : ℝ) ≠ 0 by positivity),
    Real.norm_of_nonneg (div_nonneg hR_pos.le hL_pos.le), div_le_one hL_pos]
  linarith [hbL.1, hbR.2]

/-- Spectral lower bound on the amplification operator
`‖P₁⁻¹ * P₂‖ ≥ (2 / r²) / (1 + 2 / r² + 2 r² / 9)`
for `[NeZero nx] [NeZero ny] [NeZero nz]` and `h ≠ 0, h_τ ≠ 0`. -/
theorem l2_opNorm_compactHelmholtzLeftOp_inv_mul_ge {h hTau : ℝ} (hh : h ≠ 0) (ht : hTau ≠ 0)
    (nx ny nz : ℕ) [NeZero nx] [NeZero ny] [NeZero nz] :
    let r := hTau / h
    (2 / r ^ 2) / (1 + 2 / r ^ 2 + 2 * r ^ 2 / 9) ≤
      ‖(compactHelmholtzLeftOp h hTau nx ny nz)⁻¹ * compactHelmholtzRightOp h hTau nx ny nz‖ := by
  rw [← norm_neg, ← mul_neg, compactHelmholtzLeftOp_inv_mul_neg_rightOp_eq hh ht,
    l2_opNorm_dstThree_conj]
  let k0 : (Fin nx × Fin ny) × Fin nz :=
    ((⟨0, NeZero.pos nx⟩, ⟨0, NeZero.pos ny⟩), ⟨0, NeZero.pos nz⟩)
  have hbL := compactHelmholtzLeftEig_bounds h ht nx ny nz k0
  have hbR := compactHelmholtzRightEig_bounds h ht nx ny nz k0
  have hL_pos : 0 < (hTau ^ 2 / 24) * compactHelmholtzLeftEig h hTau nx ny nz k0 :=
    lt_of_lt_of_le (by positivity) hbL.1
  have hR_pos : 0 < (hTau ^ 2 / 24) * compactHelmholtzRightEig h hTau nx ny nz k0 :=
    lt_trans (by positivity) hbR.1
  have hle := norm_le_pi_norm
    (fun k ↦ compactHelmholtzRightEig h hTau nx ny nz k /
      compactHelmholtzLeftEig h hTau nx ny nz k) k0
  rw [← mul_div_mul_left _ _ (show (hTau ^ 2 / 24 : ℝ) ≠ 0 by positivity),
    Real.norm_of_nonneg (div_nonneg hR_pos.le hL_pos.le)] at hle
  exact (div_le_div₀ (by positivity) hbR.1.le hL_pos hbL.2).trans hle

end SingerTurkelAndHelmholtz

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Attainment of the sharp Singer–Turkel maximum: `singerTurkelSymbol 4 4 0 = 16 / 3`, and strict
positivity at the interior triple `(2, 2, 2)`. -/
theorem singerTurkelSymbol_four_four_zero :
    singerTurkelSymbol 4 4 0 = 16 / 3 ∧ 0 < singerTurkelSymbol 2 2 2 := by
  refine ⟨?_, singerTurkelSymbol_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)⟩
  rw [singerTurkelSymbol_def]
  norm_num

/-- Sharpness witness for the unconditional Helmholtz CFL range: at `r = 2 < √(3 + √21)`, one has
`1 + 2 / r² - r² / 6 ≤ 1` (so the weaker bound `1 < 1 + 2 / r² - r² / 6` fails), yet
`‖(h_τ² / 24) • compactHelmholtzLeftOp 1 2 1 1 1‖ ≥ 1 + 2 / 2² = 3 / 2 > 1`. -/
theorem compactHelmholtz_cfl_two_sharpness :
    (2 : ℝ) < Real.sqrt (3 + Real.sqrt 21) ∧
      (1 : ℝ) + 2 / (2 : ℝ) ^ 2 - (2 : ℝ) ^ 2 / 6 ≤ 1 ∧
      (3 / 2 : ℝ) ≤ ‖((2 : ℝ) ^ 2 / 24) • compactHelmholtzLeftOp 1 2 1 1 1‖ := by
  have hsqrt : (2 : ℝ) < Real.sqrt (3 + Real.sqrt 21) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have h1 : (1 : ℝ) < Real.sqrt 21 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  refine ⟨hsqrt, by norm_num, ?_⟩
  have hbounds := (l2_opNorm_compactHelmholtzLeftOp_bounds (h := 1) (hTau := 2)
    (by norm_num) (by norm_num) 1 1 1).1
  norm_num at hbounds ⊢
  exact hbounds

end Witnesses

end Matrix
