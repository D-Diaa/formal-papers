module

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.LinearAlgebra.Matrix.MatrixSpectral
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.LinearAlgebra.Matrix.IsDiag

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Rectangular Frobenius Spaces, Hadamard's Log-Determinant Inequality, and Spectral–Nuclear Cones

This module develops the real Hilbert space of rectangular matrices equipped with the Frobenius
inner product, Hadamard's strict log-determinant inequality and diagonal rigidity on symmetric
positive-definite matrices, and the primal–dual proper-cone geometry of the spectral-norm and
nuclear-norm epigraph cones:

1. **Rectangular Frobenius matrix Hilbert space**: `PaperLib.Matrix.RectFrobenius m n` with linear
   equivalence `PaperLib.Matrix.RectFrobenius.ofMatrix`, homeomorphism
   `PaperLib.Matrix.RectFrobenius.toMatrixHomeomorph`, trace and entrywise inner-product/norm
   formulas, and left/right orthogonal invariance (`PaperLib.Matrix.RectFrobenius.orthogonalCongr`).
2. **Hadamard's positive-definite log-determinant inequality**:
   `PaperLib.Matrix.PosDef.log_det_le_sum_log_diag`, `PaperLib.Matrix.PosDef.det_le_prod_diag`,
   diagonal equality characterizations `PaperLib.Matrix.PosDef.log_det_eq_sum_log_diag_iff` and
   `PaperLib.Matrix.PosDef.det_eq_prod_diag_iff`, and a concrete `Fin 2` strict-inequality witness
   `PaperLib.Matrix.exists_posDef_log_det_lt_sum_log_diag_fin_two`.
3. **Spectral-norm and nuclear-norm proper cones**: `PaperLib.ProperCone.spectralNormCone` and
   `PaperLib.ProperCone.nuclearNormCone` in `WithLp 2 (ℝ × PaperLib.Matrix.RectFrobenius m n)`,
   salience, solidity, regularity, exact Hilbert dual reciprocity
   (`PaperLib.ProperCone.innerDual_spectralNormCone`,
   `PaperLib.ProperCone.innerDual_nuclearNormCone`), topological interiors, rectangular
   singular-value sum formulas for `d₁ ≤ d₂`, and a `Fin 2 × Fin 3` cone-separation witness.

## Main definitions

- `PaperLib.Matrix.RectFrobenius`, `PaperLib.Matrix.RectFrobenius.ofMatrix`,
  `PaperLib.Matrix.RectFrobenius.toMatrixHomeomorph`,
  `PaperLib.Matrix.RectFrobenius.orthogonalCongr`.
- `PaperLib.ProperCone.spectralNormCone`, `PaperLib.ProperCone.nuclearNormCone`.

## Main results

- `PaperLib.Matrix.RectFrobenius.inner_eq_trace_transpose_mul`,
  `PaperLib.Matrix.RectFrobenius.inner_eq_sum`,
  `PaperLib.Matrix.RectFrobenius.norm_sq_eq_trace_transpose_mul_self`,
  `PaperLib.Matrix.RectFrobenius.norm_sq_eq_sum_sq`,
  `PaperLib.Matrix.RectFrobenius.norm_eq_frobNorm`.
- `PaperLib.Matrix.PosDef.log_det_le_sum_log_diag`, `PaperLib.Matrix.PosDef.det_le_prod_diag`,
  `PaperLib.Matrix.PosDef.log_det_eq_sum_log_diag_iff`,
  `PaperLib.Matrix.PosDef.det_eq_prod_diag_iff`,
  `PaperLib.Matrix.exists_posDef_log_det_lt_sum_log_diag_fin_two`.
- `PaperLib.ProperCone.isRegular_spectralNormCone`,
  `PaperLib.ProperCone.isRegular_nuclearNormCone`,
  `PaperLib.ProperCone.innerDual_spectralNormCone`,
  `PaperLib.ProperCone.innerDual_nuclearNormCone`,
  `PaperLib.ProperCone.mem_interior_spectralNormCone_iff`,
  `PaperLib.ProperCone.mem_interior_nuclearNormCone_iff`.
- `PaperLib.Matrix.nuclearNorm_eq_sum_card_left_singularValues`,
  `PaperLib.Matrix.nuclearNorm_fin_eq_sum_castLE_singularValues`,
  `PaperLib.Matrix.FullSVD.IsFullSVD.nuclearNorm_eq_sum_fin_left`,
  `PaperLib.Matrix.CompactSVD.IsOrderedThinSVD.nuclearNorm_eq_sum_fin_left`,
  `PaperLib.ProperCone.spectralNormCone_ne_nuclearNormCone_fin_two_three`.

## References

- Roger A. Horn and Charles R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press,
  2013, DOI `10.1017/cbo9781139020411`, ISBN `978-0-521-54823-6`.
- Rajendra Bhatia, *Matrix Analysis*, Springer New York, 1997,
  DOI `10.1007/978-1-4612-0653-8`, ISBN `9781461268574`.
- Stephen P. Boyd and Lieven Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  DOI `10.1017/cbo9780511804441`, ISBN `978-0-521-83378-3`.
- Lieven Vandenberghe and Stephen Boyd, "Semidefinite Programming", *SIAM Review* 38(1), 1996,
  49–95, DOI `10.1137/1038003`.
-/

public section

open scoped InnerProductSpace _root_.Matrix

namespace PaperLib.Matrix

open _root_.Matrix

/-! ### 1. Rectangular Frobenius matrix Hilbert space -/

/-- The real vector space of rectangular `m × n` matrices $M_{m \times n}(\mathbb{R})$, equipped
(when `[Fintype m] [Fintype n]`) with the Frobenius inner product
`⟪A, B⟫_ℝ = (A.toMatrixᵀ * B.toMatrix).trace = ∑ i, ∑ j, A.toMatrix i j * B.toMatrix i j` and
Frobenius norm `‖A‖ = PaperLib.Matrix.frobNorm A.toMatrix`. -/
@[ext]
structure RectFrobenius (m n : Type*) where
  /-- Underlying `m × n` real matrix. -/
  toMatrix : _root_.Matrix m n ℝ

namespace RectFrobenius

section Algebraic
variable {m n : Type*}

/-- `PaperLib.Matrix.RectFrobenius.toMatrix` is injective. -/
theorem toMatrix_injective : Function.Injective (toMatrix (m := m) (n := n)) :=
  fun ⟨_⟩ ⟨_⟩ h ↦ congrArg mk h

@[simp, grind =]
lemma toMatrix_inj {A B : RectFrobenius m n} : A.toMatrix = B.toMatrix ↔ A = B :=
  toMatrix_injective.eq_iff

/-- Zero rectangular matrix in `PaperLib.Matrix.RectFrobenius m n`. -/
instance instZero : Zero (RectFrobenius m n) := ⟨⟨0⟩⟩

/-- Entrywise addition on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instAdd : Add (RectFrobenius m n) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩

/-- Entrywise negation on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instNeg : Neg (RectFrobenius m n) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩

/-- Entrywise subtraction on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instSub : Sub (RectFrobenius m n) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩

/-- Natural-number scalar multiplication on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instSMulNat : SMul ℕ (RectFrobenius m n) := ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩

/-- Integer scalar multiplication on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instSMulInt : SMul ℤ (RectFrobenius m n) := ⟨fun k A ↦ ⟨k • A.toMatrix⟩⟩

/-- Real scalar multiplication on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instSMulReal : SMul ℝ (RectFrobenius m n) := ⟨fun r A ↦ ⟨r • A.toMatrix⟩⟩

@[simp, grind =] lemma toMatrix_zero : (0 : RectFrobenius m n).toMatrix = 0 := rfl

@[simp, grind =] lemma toMatrix_neg (A : RectFrobenius m n) : (-A).toMatrix = -A.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_add (A B : RectFrobenius m n) : (A + B).toMatrix = A.toMatrix + B.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_sub (A B : RectFrobenius m n) : (A - B).toMatrix = A.toMatrix - B.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_nsmul (k : ℕ) (A : RectFrobenius m n) : (k • A).toMatrix = k • A.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_zsmul (k : ℤ) (A : RectFrobenius m n) : (k • A).toMatrix = k • A.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_smul (r : ℝ) (A : RectFrobenius m n) : (r • A).toMatrix = r • A.toMatrix := rfl

/-- Additive commutative group structure on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instAddCommGroup : AddCommGroup (RectFrobenius m n) :=
  Function.Injective.addCommGroup toMatrix toMatrix_injective
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Real module structure on `PaperLib.Matrix.RectFrobenius m n`. -/
instance instModuleReal : Module ℝ (RectFrobenius m n) :=
  Function.Injective.module ℝ ⟨⟨toMatrix, rfl⟩, fun _ _ ↦ rfl⟩ toMatrix_injective
    fun _ _ ↦ rfl

@[simp, grind =]
lemma toMatrix_eq_zero_iff {A : RectFrobenius m n} : A.toMatrix = 0 ↔ A = 0 :=
  ⟨fun h ↦ toMatrix_injective h, fun h ↦ h ▸ rfl⟩

/-- Canonical `ℝ`-linear equivalence between `Matrix m n ℝ` and
`PaperLib.Matrix.RectFrobenius m n`. -/
@[expose] def ofMatrix : _root_.Matrix m n ℝ ≃ₗ[ℝ] RectFrobenius m n where
  toFun M := ⟨M⟩
  invFun A := A.toMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional formula for `PaperLib.Matrix.RectFrobenius.ofMatrix`. -/
lemma ofMatrix_def (M : _root_.Matrix m n ℝ) : ofMatrix M = ⟨M⟩ := rfl

/-- Definitional formula for `PaperLib.Matrix.RectFrobenius.ofMatrix.symm`. -/
lemma ofMatrix_symm_def (A : RectFrobenius m n) : ofMatrix.symm A = A.toMatrix := rfl

@[simp, grind =]
lemma toMatrix_ofMatrix (M : _root_.Matrix m n ℝ) : (ofMatrix M).toMatrix = M := rfl

@[simp, grind =] lemma ofMatrix_toMatrix (A : RectFrobenius m n) : ofMatrix A.toMatrix = A := rfl

@[simp, grind =] lemma ofMatrix_symm_apply (A : RectFrobenius m n) : ofMatrix.symm A = A.toMatrix :=
  rfl

/-- When the row index type `m` is empty, `PaperLib.Matrix.RectFrobenius m n` is a subsingleton. -/
@[expose] instance instSubsingletonLeft [IsEmpty m] : Subsingleton (RectFrobenius m n) :=
  ⟨fun _ _ ↦ RectFrobenius.ext (_root_.Matrix.ext fun i ↦ isEmptyElim i)⟩

/-- When the column index type `n` is empty, `PaperLib.Matrix.RectFrobenius m n` is a
subsingleton. -/
@[expose] instance instSubsingletonRight [IsEmpty n] : Subsingleton (RectFrobenius m n) :=
  ⟨fun _ _ ↦ RectFrobenius.ext (_root_.Matrix.ext fun _ j ↦ isEmptyElim j)⟩

/-- When both `m` and `n` are nonempty, `PaperLib.Matrix.RectFrobenius m n` is nontrivial. -/
@[expose] instance instNontrivial [Nonempty m] [Nonempty n] : Nontrivial (RectFrobenius m n) := by
  obtain ⟨i₀⟩ := ‹Nonempty m›
  obtain ⟨j₀⟩ := ‹Nonempty n›
  refine ⟨⟨ofMatrix (_root_.Matrix.of fun _ _ ↦ 1), 0, fun h ↦ ?_⟩⟩
  have h10 : (1 : ℝ) = 0 := by
    simpa using congrFun (congrFun (congrArg toMatrix h) i₀) j₀
  exact one_ne_zero h10

/-- For finite `m` and `n`, `PaperLib.Matrix.RectFrobenius m n` is finite-dimensional over `ℝ`. -/
@[expose] instance instFiniteDimensional [Finite m] [Finite n] :
    FiniteDimensional ℝ (RectFrobenius m n) :=
  Module.Finite.equiv ofMatrix

end Algebraic

section Frobenius
variable {m n : Type*} [Fintype m] [Fintype n]

open scoped _root_.Matrix.Norms.Frobenius in
/-- Normed additive commutative group structure on `PaperLib.Matrix.RectFrobenius m n` induced by
the Frobenius norm `Matrix.frobeniusNormedAddCommGroup` on `Matrix m n ℝ`. -/
noncomputable instance instNormedAddCommGroup :
    NormedAddCommGroup (RectFrobenius m n) :=
  NormedAddCommGroup.induced (RectFrobenius m n) (_root_.Matrix m n ℝ)
    ofMatrix.symm.toLinearMap.toAddMonoidHom toMatrix_injective

open scoped _root_.Matrix.Norms.Frobenius in
/-- Real inner product space structure on `PaperLib.Matrix.RectFrobenius m n` induced by
`Matrix.frobeniusInnerProductSpace`, with `⟪A, B⟫_ℝ = (A.toMatrixᵀ * B.toMatrix).trace`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℝ (RectFrobenius m n) where
  norm_smul_le r A := norm_smul_le r A.toMatrix
  inner A B := inner ℝ A.toMatrix B.toMatrix
  norm_sq_eq_re_inner A := InnerProductSpace.norm_sq_eq_re_inner A.toMatrix
  conj_inner_symm A B := InnerProductSpace.conj_inner_symm A.toMatrix B.toMatrix
  add_left A B C := InnerProductSpace.add_left A.toMatrix B.toMatrix C.toMatrix
  smul_left A B r := _root_.Matrix.frobenius_inner_smul_left r A.toMatrix B.toMatrix

/-- Finite-dimensional completeness of `PaperLib.Matrix.RectFrobenius m n`. -/
@[expose] instance instCompleteSpace : CompleteSpace (RectFrobenius m n) :=
  FiniteDimensional.completeSpace ℝ (RectFrobenius m n)

/-- Continuity of `PaperLib.Matrix.RectFrobenius.toMatrix : RectFrobenius m n → Matrix m n ℝ`. -/
@[fun_prop]
theorem continuous_toMatrix : Continuous (toMatrix (m := m) (n := n)) :=
  LinearMap.continuous_of_finiteDimensional ofMatrix.symm.toLinearMap

/-- Continuity of `PaperLib.Matrix.RectFrobenius.ofMatrix : Matrix m n ℝ → RectFrobenius m n`. -/
@[fun_prop]
theorem continuous_ofMatrix : Continuous (ofMatrix (m := m) (n := n)) :=
  continuous_induced_rng.mpr continuous_id

/-- Continuity of each matrix coordinate `A ↦ A.toMatrix i j` on
`PaperLib.Matrix.RectFrobenius m n`. -/
@[fun_prop]
theorem continuous_toMatrix_apply (i : m) (j : n) :
    Continuous fun A : RectFrobenius m n ↦ A.toMatrix i j :=
  ((continuous_apply j).comp (continuous_apply i)).comp continuous_toMatrix

/-- Canonical homeomorphism between `PaperLib.Matrix.RectFrobenius m n` and `Matrix m n ℝ`
(equipped with the product topology). -/
@[expose] def toMatrixHomeomorph : RectFrobenius m n ≃ₜ _root_.Matrix m n ℝ where
  toFun := toMatrix
  invFun := ofMatrix
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_toMatrix
  continuous_invFun := continuous_ofMatrix

/-- Definitional formula for `PaperLib.Matrix.RectFrobenius.toMatrixHomeomorph`. -/
lemma toMatrixHomeomorph_def (A : RectFrobenius m n) : toMatrixHomeomorph A = A.toMatrix := rfl

@[simp, grind =]
lemma toMatrixHomeomorph_apply (A : RectFrobenius m n) : toMatrixHomeomorph A = A.toMatrix := rfl

@[simp, grind =]
lemma toMatrixHomeomorph_symm_apply (M : _root_.Matrix m n ℝ) :
    toMatrixHomeomorph.symm M = ofMatrix M := rfl

open scoped _root_.Matrix.Norms.Frobenius in
/-- The Frobenius inner product on `PaperLib.Matrix.RectFrobenius m n` equals
`(A.toMatrixᵀ * B.toMatrix).trace`. -/
theorem inner_eq_trace_transpose_mul (A B : RectFrobenius m n) :
    ⟪A, B⟫_ℝ = (A.toMatrixᵀ * B.toMatrix).trace := by
  change ⟪A.toMatrix, B.toMatrix⟫_ℝ = (A.toMatrixᵀ * B.toMatrix).trace
  rw [_root_.Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    _root_.Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Dual trace expression `⟪A, B⟫_ℝ = (A.toMatrix * B.toMatrixᵀ).trace`. -/
theorem inner_eq_trace_mul_transpose (A B : RectFrobenius m n) :
    ⟪A, B⟫_ℝ = (A.toMatrix * B.toMatrixᵀ).trace := by
  rw [inner_eq_trace_transpose_mul, ← _root_.Matrix.trace_transpose (A.toMatrixᵀ * B.toMatrix),
    _root_.Matrix.transpose_mul, _root_.Matrix.transpose_transpose, _root_.Matrix.trace_mul_comm]

open scoped _root_.Matrix.Norms.Frobenius in
/-- The Frobenius inner product on `PaperLib.Matrix.RectFrobenius m n` equals the entrywise sum
`∑ i, ∑ j, A.toMatrix i j * B.toMatrix i j`. -/
theorem inner_eq_sum (A B : RectFrobenius m n) :
    ⟪A, B⟫_ℝ = ∑ i, ∑ j, A.toMatrix i j * B.toMatrix i j :=
  _root_.Matrix.frobenius_real_inner_eq_sum_mul A.toMatrix B.toMatrix

/-- Squared Frobenius norm on `PaperLib.Matrix.RectFrobenius m n` as
`(A.toMatrixᵀ * A.toMatrix).trace`. -/
theorem norm_sq_eq_trace_transpose_mul_self (A : RectFrobenius m n) :
    ‖A‖ ^ 2 = (A.toMatrixᵀ * A.toMatrix).trace := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace_transpose_mul]

/-- Squared Frobenius norm on `PaperLib.Matrix.RectFrobenius m n` as the sum of squared entries. -/
theorem norm_sq_eq_sum_sq (A : RectFrobenius m n) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, A.toMatrix i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_sum]
  simp only [sq]

/-- Frobenius norm on `PaperLib.Matrix.RectFrobenius m n` as
`√(A.toMatrixᵀ * A.toMatrix).trace`. -/
theorem norm_eq_sqrt_trace_transpose_mul_self (A : RectFrobenius m n) :
    ‖A‖ = √(A.toMatrixᵀ * A.toMatrix).trace := by
  rw [← A.norm_sq_eq_trace_transpose_mul_self, Real.sqrt_sq (norm_nonneg A)]

/-- Frobenius norm on `PaperLib.Matrix.RectFrobenius m n` as
`√(∑ i, ∑ j, A.toMatrix i j ^ 2)`. -/
theorem norm_eq_sqrt_sum_sq (A : RectFrobenius m n) :
    ‖A‖ = √(∑ i, ∑ j, A.toMatrix i j ^ 2) := by
  rw [← A.norm_sq_eq_sum_sq, Real.sqrt_sq (norm_nonneg A)]

open scoped _root_.Matrix.Norms.Frobenius in
/-- The norm on `PaperLib.Matrix.RectFrobenius m n` equals `PaperLib.Matrix.frobNorm` of the
underlying matrix. -/
theorem norm_eq_frobNorm (A : RectFrobenius m n) :
    ‖A‖ = frobNorm A.toMatrix :=
  (frobNorm_eq_frobenius_norm A.toMatrix).symm

/-- Left multiplication by a column-orthonormal matrix `U` (`Uᵀ * U = 1`) preserves the Frobenius
inner product. -/
theorem inner_ofMatrix_mul_left {p : Type*} [Fintype p] [DecidableEq m]
    {U : _root_.Matrix p m ℝ} (hU : Uᵀ * U = 1) (A B : RectFrobenius m n) :
    ⟪ofMatrix (U * A.toMatrix), ofMatrix (U * B.toMatrix)⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [inner_eq_trace_transpose_mul, inner_eq_trace_transpose_mul, toMatrix_ofMatrix,
    toMatrix_ofMatrix, _root_.Matrix.transpose_mul]
  calc (A.toMatrixᵀ * Uᵀ * (U * B.toMatrix)).trace
      = (A.toMatrixᵀ * (Uᵀ * U) * B.toMatrix).trace := by simp only [_root_.Matrix.mul_assoc]
    _ = (A.toMatrixᵀ * B.toMatrix).trace := by rw [hU, _root_.Matrix.mul_one]

/-- Left multiplication by a column-orthonormal matrix `U` (`Uᵀ * U = 1`) preserves the Frobenius
norm. -/
theorem norm_ofMatrix_mul_left {p : Type*} [Fintype p] [DecidableEq m]
    {U : _root_.Matrix p m ℝ} (hU : Uᵀ * U = 1) (A : RectFrobenius m n) :
    ‖ofMatrix (U * A.toMatrix)‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_ofMatrix_mul_left hU]

/-- Right multiplication by a row-orthonormal matrix `V` (`V * Vᵀ = 1`) preserves the Frobenius
inner product. -/
theorem inner_ofMatrix_mul_right {q : Type*} [Fintype q] [DecidableEq n]
    {V : _root_.Matrix n q ℝ} (hV : V * Vᵀ = 1) (A B : RectFrobenius m n) :
    ⟪ofMatrix (A.toMatrix * V), ofMatrix (B.toMatrix * V)⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [inner_eq_trace_transpose_mul, inner_eq_trace_transpose_mul, toMatrix_ofMatrix,
    toMatrix_ofMatrix, _root_.Matrix.transpose_mul]
  calc (Vᵀ * A.toMatrixᵀ * (B.toMatrix * V)).trace
      = (V * (Vᵀ * A.toMatrixᵀ * B.toMatrix)).trace := by
          rw [← _root_.Matrix.mul_assoc, _root_.Matrix.trace_mul_comm]
    _ = (V * Vᵀ * (A.toMatrixᵀ * B.toMatrix)).trace := by simp only [_root_.Matrix.mul_assoc]
    _ = (A.toMatrixᵀ * B.toMatrix).trace := by rw [hV, _root_.Matrix.one_mul]

/-- Right multiplication by a row-orthonormal matrix `V` (`V * Vᵀ = 1`) preserves the Frobenius
norm. -/
theorem norm_ofMatrix_mul_right {q : Type*} [Fintype q] [DecidableEq n]
    {V : _root_.Matrix n q ℝ} (hV : V * Vᵀ = 1) (A : RectFrobenius m n) :
    ‖ofMatrix (A.toMatrix * V)‖ = ‖A‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_ofMatrix_mul_right hV]

/-- Right multiplication by `Vᵀ` for a column-orthonormal matrix `V` (`Vᵀ * V = 1`) preserves the
Frobenius inner product. -/
theorem inner_ofMatrix_mul_transpose_right {q : Type*} [Fintype q] [DecidableEq q]
    {V : _root_.Matrix n q ℝ} (hV : Vᵀ * V = 1) (A B : RectFrobenius m q) :
    ⟪ofMatrix (A.toMatrix * Vᵀ), ofMatrix (B.toMatrix * Vᵀ)⟫_ℝ = ⟪A, B⟫_ℝ :=
  inner_ofMatrix_mul_right (by simpa only [_root_.Matrix.transpose_transpose] using hV) A B

/-- Right multiplication by `Vᵀ` for a column-orthonormal matrix `V` (`Vᵀ * V = 1`) preserves the
Frobenius norm. -/
theorem norm_ofMatrix_mul_transpose_right {q : Type*} [Fintype q] [DecidableEq q]
    {V : _root_.Matrix n q ℝ} (hV : Vᵀ * V = 1) (A : RectFrobenius m q) :
    ‖ofMatrix (A.toMatrix * Vᵀ)‖ = ‖A‖ :=
  norm_ofMatrix_mul_right (by simpa only [_root_.Matrix.transpose_transpose] using hV) A

/-- Two-sided orthogonal multiplication `(U, V) ↦ (A ↦ U A Vᵀ)` as a linear isometric equivalence
on `PaperLib.Matrix.RectFrobenius m n`. -/
@[expose] noncomputable def orthogonalCongr [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.orthogonalGroup m ℝ) (V : _root_.Matrix.orthogonalGroup n ℝ) :
    RectFrobenius m n ≃ₗᵢ[ℝ] RectFrobenius m n where
  toFun A := ofMatrix (U.1 * A.toMatrix * V.1ᵀ)
  invFun A := ofMatrix (U.1ᵀ * A.toMatrix * V.1)
  left_inv A := by
    have hU : U.1ᵀ * U.1 = 1 := (_root_.Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
    have hV : V.1ᵀ * V.1 = 1 := (_root_.Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
    have hmat : U.1ᵀ * (U.1 * A.toMatrix * V.1ᵀ) * V.1 = A.toMatrix := by
      calc U.1ᵀ * (U.1 * A.toMatrix * V.1ᵀ) * V.1
          = (U.1ᵀ * U.1) * A.toMatrix * (V.1ᵀ * V.1) := by simp only [_root_.Matrix.mul_assoc]
        _ = A.toMatrix := by rw [hU, hV, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
    exact RectFrobenius.ext hmat
  right_inv A := by
    have hU : U.1 * U.1ᵀ = 1 := (_root_.Matrix.mem_orthogonalGroup_iff m ℝ).mp U.2
    have hV : V.1 * V.1ᵀ = 1 := (_root_.Matrix.mem_orthogonalGroup_iff n ℝ).mp V.2
    have hmat : U.1 * (U.1ᵀ * A.toMatrix * V.1) * V.1ᵀ = A.toMatrix := by
      calc U.1 * (U.1ᵀ * A.toMatrix * V.1) * V.1ᵀ
          = (U.1 * U.1ᵀ) * A.toMatrix * (V.1 * V.1ᵀ) := by simp only [_root_.Matrix.mul_assoc]
        _ = A.toMatrix := by rw [hU, hV, _root_.Matrix.one_mul, _root_.Matrix.mul_one]
    exact RectFrobenius.ext hmat
  map_add' A B := RectFrobenius.ext (by simp [_root_.Matrix.mul_add, _root_.Matrix.add_mul])
  map_smul' r A := RectFrobenius.ext (by simp [_root_.Matrix.mul_smul, _root_.Matrix.smul_mul])
  norm_map' A := by
    have hU : U.1ᵀ * U.1 = 1 := (_root_.Matrix.mem_orthogonalGroup_iff' m ℝ).mp U.2
    have hV : V.1ᵀ * V.1 = 1 := (_root_.Matrix.mem_orthogonalGroup_iff' n ℝ).mp V.2
    calc ‖ofMatrix (U.1 * A.toMatrix * V.1ᵀ)‖
        = ‖ofMatrix ((ofMatrix (U.1 * A.toMatrix)).toMatrix * V.1ᵀ)‖ := rfl
      _ = ‖ofMatrix (U.1 * A.toMatrix)‖ := norm_ofMatrix_mul_transpose_right hV _
      _ = ‖A‖ := norm_ofMatrix_mul_left hU A

/-- Definitional formula for `PaperLib.Matrix.RectFrobenius.orthogonalCongr`. -/
lemma orthogonalCongr_def [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.orthogonalGroup m ℝ) (V : _root_.Matrix.orthogonalGroup n ℝ)
    (A : RectFrobenius m n) :
    orthogonalCongr U V A = ofMatrix (U.1 * A.toMatrix * V.1ᵀ) := rfl

@[simp, grind =]
lemma toMatrix_orthogonalCongr [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.orthogonalGroup m ℝ) (V : _root_.Matrix.orthogonalGroup n ℝ)
    (A : RectFrobenius m n) :
    (orthogonalCongr U V A).toMatrix = U.1 * A.toMatrix * V.1ᵀ := rfl

@[simp, grind =]
lemma toMatrix_orthogonalCongr_symm [DecidableEq m] [DecidableEq n]
    (U : _root_.Matrix.orthogonalGroup m ℝ) (V : _root_.Matrix.orthogonalGroup n ℝ)
    (A : RectFrobenius m n) :
    ((orthogonalCongr U V).symm A).toMatrix = U.1ᵀ * A.toMatrix * V.1 := rfl

end Frobenius

end RectFrobenius

/-! ### 2. Hadamard's positive-definite log-determinant inequality and diagonal rigidity -/

section HadamardPosDef
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Diagonal-normalized congruence helper `X = D * S * D` with `D = diagonal (S i i)^{-1/2}` for a
symmetric positive-definite matrix `S`. -/
private lemma exists_diag_normalized_congruence {S : _root_.Matrix n n ℝ} (hS : S.PosDef) :
    ∃ X : _root_.Matrix n n ℝ, X.PosDef ∧ X.trace = Fintype.card n ∧
      S.det = X.det * ∏ i : n, S i i ∧
      Real.log S.det = Real.log X.det + ∑ i : n, Real.log (S i i) ∧ (X = 1 ↔ S.IsDiag) := by
  let d : n → ℝ := fun i ↦ (√(S i i))⁻¹
  let D : _root_.Matrix n n ℝ := _root_.Matrix.diagonal d
  let X : _root_.Matrix n n ℝ := D * S * D
  have hd_pos : ∀ i : n, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr hS.diag_pos)
  have hD_inj : Function.Injective D.vecMul := by
    intro u v huv
    ext i
    have hi : (u ᵥ* D) i = (v ᵥ* D) i := congrFun huv i
    simp only [D, _root_.Matrix.vecMul_diagonal] at hi
    exact mul_right_cancel₀ (hd_pos i).ne' hi
  have hD_conj : Dᴴ = D := by
    rw [_root_.Matrix.conjTranspose_eq_transpose_of_trivial, _root_.Matrix.diagonal_transpose]
  have hX_pd : X.PosDef := by
    simpa only [X, hD_conj] using hS.mul_mul_conjTranspose_same hD_inj
  have hX_entry : ∀ i j : n, X i j = d i * S i j * d j := by
    intro i j
    simp only [X, D, _root_.Matrix.diagonal_mul, _root_.Matrix.mul_diagonal]
  have hX_diag : ∀ i : n, X i i = 1 := by
    intro i
    rw [hX_entry]
    have hrt : √(S i i) ≠ 0 := (Real.sqrt_pos.mpr hS.diag_pos).ne'
    calc d i * S i i * d i
        = (√(S i i))⁻¹ * (√(S i i) * √(S i i)) * (√(S i i))⁻¹ := by
            dsimp [d]; rw [Real.mul_self_sqrt hS.diag_pos.le]
      _ = ((√(S i i))⁻¹ * √(S i i)) * (√(S i i) * (√(S i i))⁻¹) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hrt, mul_inv_cancel₀ hrt, mul_one]
  have hX_tr : X.trace = Fintype.card n := by
    simp [_root_.Matrix.trace, hX_diag]
  have hdetD_sq : D.det * D.det = (∏ i : n, S i i)⁻¹ := by
    rw [_root_.Matrix.det_diagonal, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [d]
    rw [← mul_inv, Real.mul_self_sqrt hS.diag_pos.le]
  have hprod_pos : 0 < ∏ i : n, S i i := Finset.prod_pos fun _ _ ↦ hS.diag_pos
  have hdetS : S.det = X.det * ∏ i : n, S i i := by
    have hdetX : X.det = (D.det * D.det) * S.det := by
      simp only [X, _root_.Matrix.det_mul]; ring
    rw [hdetX, hdetD_sq, mul_comm _ S.det, mul_assoc, inv_mul_cancel₀ hprod_pos.ne', mul_one]
  have hlog : Real.log S.det = Real.log X.det + ∑ i : n, Real.log (S i i) := by
    rw [hdetS, Real.log_mul hX_pd.det_pos.ne' hprod_pos.ne',
      Real.log_prod fun _ _ ↦ hS.diag_pos.ne']
  have hdiag_iff : X = 1 ↔ S.IsDiag := by
    refine ⟨fun hX1 i j hij ↦ ?_, fun hSd ↦ ?_⟩
    · have h0 : X i j = 0 := by rw [hX1, _root_.Matrix.one_apply_ne hij]
      rw [hX_entry, mul_assoc] at h0
      rcases mul_eq_zero.mp h0 with hdi | hrem
      · exact False.elim ((hd_pos i).ne' hdi)
      · exact (mul_eq_zero.mp hrem).resolve_right (hd_pos j).ne'
    · ext i j
      by_cases hij : i = j
      · subst hij; rw [hX_diag, _root_.Matrix.one_apply_eq]
      · rw [hX_entry, hSd hij, mul_zero, zero_mul, _root_.Matrix.one_apply_ne hij]
  exact ⟨X, hX_pd, hX_tr, hdetS, hlog, hdiag_iff⟩

/-- **Hadamard's positive-definite log-determinant inequality**: for every symmetric
positive-definite matrix `S : Matrix n n ℝ`, `Real.log S.det ≤ ∑ i, Real.log (S i i)` (where every
diagonal entry satisfies `0 < S i i` by `Matrix.PosDef.diag_pos`). -/
theorem PosDef.log_det_le_sum_log_diag {S : _root_.Matrix n n ℝ} (hS : S.PosDef) :
    Real.log S.det ≤ ∑ i : n, Real.log (S i i) := by
  obtain ⟨X, hX_pd, hX_tr, _, hlog, _⟩ := exists_diag_normalized_congruence hS
  linarith [_root_.Matrix.log_det_le_trace_sub_card hX_pd]

/-- **Hadamard's positive-definite determinant inequality**: for every symmetric positive-definite
matrix `S : Matrix n n ℝ`, `S.det ≤ ∏ i, S i i`. -/
theorem PosDef.det_le_prod_diag {S : _root_.Matrix n n ℝ} (hS : S.PosDef) :
    S.det ≤ ∏ i : n, S i i := by
  have hprod_pos : 0 < ∏ i : n, S i i := Finset.prod_pos fun _ _ ↦ hS.diag_pos
  rw [← Real.log_le_log_iff hS.det_pos hprod_pos, Real.log_prod fun _ _ ↦ hS.diag_pos.ne']
  exact PosDef.log_det_le_sum_log_diag hS

/-- **Hadamard log-determinant diagonal rigidity**: for `S : Matrix n n ℝ` positive definite,
`Real.log S.det = ∑ i, Real.log (S i i)` holds if and only if `S` is diagonal (`S.IsDiag`). -/
theorem PosDef.log_det_eq_sum_log_diag_iff {S : _root_.Matrix n n ℝ} (hS : S.PosDef) :
    Real.log S.det = ∑ i : n, Real.log (S i i) ↔ S.IsDiag := by
  obtain ⟨X, hX_pd, hX_tr, _, hlog, hdiag_iff⟩ := exists_diag_normalized_congruence hS
  rw [← hdiag_iff, ← _root_.Matrix.log_det_eq_trace_sub_card_iff hX_pd, hX_tr, sub_self]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Hadamard determinant diagonal rigidity**: for `S : Matrix n n ℝ` positive definite,
`S.det = ∏ i, S i i` holds if and only if `S` is diagonal (`S.IsDiag`). -/
theorem PosDef.det_eq_prod_diag_iff {S : _root_.Matrix n n ℝ} (hS : S.PosDef) :
    S.det = ∏ i : n, S i i ↔ S.IsDiag := by
  have hprod_pos : 0 < ∏ i : n, S i i := Finset.prod_pos fun _ _ ↦ hS.diag_pos
  rw [← PosDef.log_det_eq_sum_log_diag_iff hS, ← Real.log_prod fun _ _ ↦ hS.diag_pos.ne']
  exact (Real.log_injOn_pos.eq_iff hS.det_pos hprod_pos).symm

/-- Strict Hadamard log-determinant inequality for non-diagonal positive-definite matrices. -/
theorem PosDef.log_det_lt_sum_log_diag_of_not_isDiag {S : _root_.Matrix n n ℝ}
    (hS : S.PosDef) (hnd : ¬ S.IsDiag) :
    Real.log S.det < ∑ i : n, Real.log (S i i) :=
  lt_of_le_of_ne (PosDef.log_det_le_sum_log_diag hS)
    (mt (PosDef.log_det_eq_sum_log_diag_iff hS).mp hnd)

/-- Strict Hadamard determinant inequality for non-diagonal positive-definite matrices. -/
theorem PosDef.det_lt_prod_diag_of_not_isDiag {S : _root_.Matrix n n ℝ}
    (hS : S.PosDef) (hnd : ¬ S.IsDiag) :
    S.det < ∏ i : n, S i i :=
  lt_of_le_of_ne (PosDef.det_le_prod_diag hS) (mt (PosDef.det_eq_prod_diag_iff hS).mp hnd)

/-- Concrete `Fin 2` non-diagonal positive-definite witness (`[[2, 1], [1, 2]]`) exhibiting strict
inequality in Hadamard's determinant and log-determinant bounds (`3 < 4` and `ln 3 < 2 ln 2`). -/
theorem exists_posDef_log_det_lt_sum_log_diag_fin_two :
    ∃ S : _root_.Matrix (Fin 2) (Fin 2) ℝ,
      S.PosDef ∧ ¬ S.IsDiag ∧
        S.det < ∏ i : Fin 2, S i i ∧
        Real.log S.det < ∑ i : Fin 2, Real.log (S i i) := by
  let S : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦ if i = j then 2 else 1
  have hSymm : S.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S]
  have hS : S.PosDef := by
    refine _root_.Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h0; push Not at h0
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2])
    have hquad : star x ⬝ᵥ (S *ᵥ x) = (x 0 + x 1) ^ 2 + x 0 ^ 2 + x 1 ^ 2 := by
      simp only [S, star_trivial, dotProduct, _root_.Matrix.mulVec, Fin.sum_univ_two,
        _root_.Matrix.of_apply]
      norm_num; ring
    rw [hquad]
    rcases hne with h0 | h1 <;> positivity
  have hnd : ¬ S.IsDiag := by
    intro hd
    have h01 : S 0 1 = 0 := hd (by decide : (0 : Fin 2) ≠ 1)
    norm_num [S] at h01
  exact ⟨S, hS, hnd, PosDef.det_lt_prod_diag_of_not_isDiag hS hnd,
    PosDef.log_det_lt_sum_log_diag_of_not_isDiag hS hnd⟩

end HadamardPosDef

/-! ### 3. Spectral-norm continuity and rectangular singular-value sum formulas -/

section SpectralAndRectangularSVD

section MaxSingularValueProps
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- Negation invariance of `PaperLib.Matrix.maxSingularValue`. -/
private theorem maxSingularValue_neg (A : _root_.Matrix m n ℝ) :
    maxSingularValue (-A) = maxSingularValue A := by
  simpa using maxSingularValue_smul (-1 : ℝ) A

/-- Subadditivity (triangle inequality) of `PaperLib.Matrix.maxSingularValue`. -/
private theorem maxSingularValue_add_le (A B : _root_.Matrix m n ℝ) :
    maxSingularValue (A + B) ≤ maxSingularValue A + maxSingularValue B := by
  rw [maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm, maxSingularValue_eq_opNorm,
    map_add, map_add]
  exact norm_add_le _ _

/-- Reverse triangle inequality for `PaperLib.Matrix.maxSingularValue`. -/
theorem abs_maxSingularValue_sub_maxSingularValue_le (A B : _root_.Matrix m n ℝ) :
    |maxSingularValue A - maxSingularValue B| ≤ maxSingularValue (A - B) := by
  have h1 := maxSingularValue_add_le (B - A) A
  rw [sub_add_cancel, show B - A = -(A - B) by abel, maxSingularValue_neg] at h1
  have h2 := maxSingularValue_add_le (A - B) B
  rw [sub_add_cancel] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Continuity of `PaperLib.Matrix.maxSingularValue` on `Matrix m n ℝ`. -/
@[fun_prop]
theorem continuous_maxSingularValue : Continuous (maxSingularValue (m := m) (n := n)) := by
  let L : _root_.Matrix m n ℝ →ₗ[ℝ] (EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp
      (_root_.Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).toLinearMap
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have heq : (maxSingularValue (m := m) (n := n)) = fun A ↦ ‖L A‖ :=
    funext fun A ↦ maxSingularValue_eq_opNorm A
  rw [heq]
  exact continuous_norm.comp hL

end MaxSingularValueProps

/-- Row-cardinality singular-value sum formula: for any finite index types `m` and `n`,
`R.nuclearNorm` equals the sum of the first `|m|` singular values of `Rᵀ.toEuclideanLin`. -/
theorem nuclearNorm_eq_sum_card_left_transpose_singularValues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (R : _root_.Matrix m n ℝ) :
    R.nuclearNorm = ∑ i : Fin (Fintype.card m), Rᵀ.toEuclideanLin.singularValues i := by
  rw [← _root_.Matrix.nuclearNorm_transpose R, _root_.Matrix.nuclearNorm_eq_sum_singularValues]

/-- Row-cardinality singular-value sum formula: for any finite index types `m` and `n`,
`R.nuclearNorm` equals the sum of the first `|m|` singular values of `R.toEuclideanLin`. -/
theorem nuclearNorm_eq_sum_card_left_singularValues
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (R : _root_.Matrix m n ℝ) :
    R.nuclearNorm = ∑ i : Fin (Fintype.card m), R.toEuclideanLin.singularValues i := by
  classical
  have hadj : Rᵀ.toEuclideanLin.singularValues = R.toEuclideanLin.singularValues := by
    rw [← _root_.Matrix.conjTranspose_eq_transpose_of_trivial,
      _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [nuclearNorm_eq_sum_card_left_transpose_singularValues, hadj]

/-- For `R : Matrix (Fin d₁) (Fin d₂) ℝ`, `R.nuclearNorm` equals
`∑ i : Fin d₁, (Matrix.toEuclideanLin Rᵀ).singularValues i`. -/
theorem nuclearNorm_fin_eq_sum_transpose_singularValues {d₁ d₂ : ℕ}
    (R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ) :
    R.nuclearNorm = ∑ i : Fin d₁, (_root_.Matrix.toEuclideanLin Rᵀ).singularValues i := by
  rw [← _root_.Matrix.nuclearNorm_transpose R, _root_.Matrix.nuclearNorm_eq_sum_singularValues]
  exact Finset.sum_equiv (finCongr (Fintype.card_fin d₁)) (fun _ ↦ by simp) (fun _ _ ↦ rfl)

/-- For `R : Matrix (Fin d₁) (Fin d₂) ℝ`, `R.nuclearNorm` equals
`∑ i : Fin d₁, (Matrix.toEuclideanLin R).singularValues i`. -/
theorem nuclearNorm_fin_eq_sum_singularValues_left {d₁ d₂ : ℕ}
    (R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ) :
    R.nuclearNorm = ∑ i : Fin d₁, (_root_.Matrix.toEuclideanLin R).singularValues i := by
  have hadj : (_root_.Matrix.toEuclideanLin Rᵀ).singularValues =
      (_root_.Matrix.toEuclideanLin R).singularValues := by
    rw [← _root_.Matrix.conjTranspose_eq_transpose_of_trivial,
      _root_.Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [nuclearNorm_fin_eq_sum_transpose_singularValues, hadj]

/-- When `d₁ ≤ d₂`, `R.nuclearNorm` for `R : Matrix (Fin d₁) (Fin d₂) ℝ` equals the sum over
`i : Fin d₁` of `(Matrix.toEuclideanLin R).singularValues (Fin.castLE hd i)`. -/
theorem nuclearNorm_fin_eq_sum_castLE_singularValues {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ) :
    R.nuclearNorm =
      ∑ i : Fin d₁, (_root_.Matrix.toEuclideanLin R).singularValues (Fin.castLE hd i) :=
  nuclearNorm_fin_eq_sum_singularValues_left R

/-- The nuclear norm of a matrix with a full SVD `D` equals the sum of its `min d₁ d₂` singular
values. -/
theorem FullSVD.IsFullSVD.nuclearNorm_eq {d₁ d₂ : ℕ} {D : _root_.Matrix.FullSVD d₁ d₂}
    {R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ} (hD : D.IsFullSVD R) :
    R.nuclearNorm = ∑ i : Fin (min d₁ d₂), D.s i :=
  hD.toOrderedThinSVD.1.nuclearNorm_eq

/-- When `d₁ ≤ d₂`, the nuclear norm of `R : Matrix (Fin d₁) (Fin d₂) ℝ` with ordered thin SVD `D`
equals the sum of its `d₁` singular values indexed over `Fin d₁`. -/
theorem CompactSVD.IsOrderedThinSVD.nuclearNorm_eq_sum_fin_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {D : _root_.Matrix.CompactSVD d₁ d₂ (min d₁ d₂)} {R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ}
    (hD : D.IsOrderedThinSVD R) :
    R.nuclearNorm = ∑ i : Fin d₁, D.s (Fin.cast (Nat.min_eq_left hd).symm i) := by
  rw [hD.1.nuclearNorm_eq]
  exact Finset.sum_equiv (finCongr (Nat.min_eq_left hd)) (fun _ ↦ by simp) (fun _ _ ↦ by simp)

/-- When `d₁ ≤ d₂`, the nuclear norm of `R : Matrix (Fin d₁) (Fin d₂) ℝ` with full SVD `D` equals
the sum of its `d₁` singular values indexed over `Fin d₁`. -/
theorem FullSVD.IsFullSVD.nuclearNorm_eq_sum_fin_left {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    {D : _root_.Matrix.FullSVD d₁ d₂} {R : _root_.Matrix (Fin d₁) (Fin d₂) ℝ} (hD : D.IsFullSVD R) :
    R.nuclearNorm = ∑ i : Fin d₁, D.s (Fin.cast (Nat.min_eq_left hd).symm i) :=
  CompactSVD.IsOrderedThinSVD.nuclearNorm_eq_sum_fin_left hd hD.toOrderedThinSVD

end SpectralAndRectangularSVD

end PaperLib.Matrix

/-! ### 4. Spectral-norm and nuclear-norm proper cones and primal–dual reciprocity -/

namespace PaperLib.ProperCone

open PaperLib.Matrix

section EpigraphHelpers

private lemma prodLp_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.ofLp.1 = y.ofLp.1) (h₂ : x.ofLp.2 = y.ofLp.2) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

private lemma isSalient_of_epigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : _root_.ProperCone ℝ (WithLp 2 (ℝ × E))} {φ : E → ℝ}
    (hmem : ∀ x : WithLp 2 (ℝ × E), x ∈ K ↔ φ x.ofLp.2 ≤ x.ofLp.1)
    (hnonneg : ∀ v : E, 0 ≤ φ v)
    (hneg : ∀ v : E, φ (-v) = φ v)
    (heq0 : ∀ v : E, φ v = 0 → v = 0) :
    K.IsSalient := by
  rw [_root_.ProperCone.isSalient_iff]
  intro x hx hnx
  rw [hmem] at hx hnx
  simp only [WithLp.ofLp_neg, Prod.snd_neg, Prod.fst_neg, hneg] at hnx
  have hfst : x.ofLp.1 = 0 := by linarith [hnonneg x.ofLp.2]
  have hφ0 : φ x.ofLp.2 = 0 := le_antisymm (hx.trans_eq hfst) (hnonneg x.ofLp.2)
  exact prodLp_ext hfst (heq0 x.ofLp.2 hφ0)

private lemma mem_interior_epigraph_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : _root_.ProperCone ℝ (WithLp 2 (ℝ × E))} {φ : E → ℝ}
    (hmem : ∀ x : WithLp 2 (ℝ × E), x ∈ K ↔ φ x.ofLp.2 ≤ x.ofLp.1)
    (hcont : Continuous φ)
    {x : WithLp 2 (ℝ × E)} :
    x ∈ interior (K : Set (WithLp 2 (ℝ × E))) ↔ φ x.ofLp.2 < x.ofLp.1 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    let δ : WithLp 2 (ℝ × E) := WithLp.toLp 2 (r / 2, 0)
    have hsub : x - δ ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, WithLp.norm_toLp_fst,
        Real.norm_of_nonneg (by positivity)]
      linarith)
    rw [hmem] at hsub
    simp only [δ, WithLp.ofLp_sub, Prod.snd_sub, Prod.fst_sub, sub_zero] at hsub
    linarith
  · refine mem_interior.mpr ⟨{w : WithLp 2 (ℝ × E) | φ w.ofLp.2 < w.ofLp.1},
      fun w hw ↦ (hmem w).mpr (le_of_lt hw), ?_, hx⟩
    exact isOpen_lt
      (hcont.comp (WithLp.sndL 2 ℝ ℝ E).continuous)
      (WithLp.fstL 2 ℝ ℝ E).continuous

private lemma isSolid_of_epigraph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : _root_.ProperCone ℝ (WithLp 2 (ℝ × E))} {φ : E → ℝ}
    (hint : ∀ x : WithLp 2 (ℝ × E),
      x ∈ interior (K : Set (WithLp 2 (ℝ × E))) ↔ φ x.ofLp.2 < x.ofLp.1)
    (h0 : φ 0 = 0) :
    K.IsSolid := by
  rw [_root_.ProperCone.isSolid_iff]
  refine ⟨WithLp.toLp 2 (1, 0), (hint _).mpr ?_⟩
  simp [h0]

end EpigraphHelpers

section SpectralNuclearExplicit
variable (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n]

/-- The *spectral-norm cone*
$\mathcal{K}_{\mathrm{op}}(m, n) = \{(u, W) \in \mathbb{R} \times \mathcal{M}_F(m, n) :
\lVert W \rVert_{\mathrm{op}} \le u\}$, defined as a proper cone in
`WithLp 2 (ℝ × PaperLib.Matrix.RectFrobenius m n)`. -/
@[expose] noncomputable def spectralNormCone :
    _root_.ProperCone ℝ (WithLp 2 (ℝ × RectFrobenius m n)) where
  carrier := {x | maxSingularValue x.ofLp.2.toMatrix ≤ x.ofLp.1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Prod.snd_add, Prod.fst_add,
      RectFrobenius.toMatrix_add] at ha hb ⊢
    exact (PaperLib.Matrix.maxSingularValue_add_le a.ofLp.2.toMatrix b.ofLp.2.toMatrix).trans
      (add_le_add ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change maxSingularValue (c.1 • a.ofLp.2).toMatrix ≤ c.1 * a.ofLp.1
    rw [RectFrobenius.toMatrix_smul, maxSingularValue_smul, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' :=
    isClosed_le
      (continuous_maxSingularValue.comp
        (RectFrobenius.continuous_toMatrix.comp
          (WithLp.sndL 2 ℝ ℝ (RectFrobenius m n)).continuous))
      (WithLp.fstL 2 ℝ ℝ (RectFrobenius m n)).continuous

/-- Definitional carrier equality for `PaperLib.ProperCone.spectralNormCone m n`. -/
lemma spectralNormCone_def :
    (spectralNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      {x | maxSingularValue x.ofLp.2.toMatrix ≤ x.ofLp.1} := rfl

/-- The *nuclear-norm cone*
$\mathcal{K}_{\mathrm{nuc}}(m, n) = \{(p, R) \in \mathbb{R} \times \mathcal{M}_F(m, n) :
\lVert R \rVert_\ast \le p\}$, defined as a proper cone in
`WithLp 2 (ℝ × PaperLib.Matrix.RectFrobenius m n)`. -/
@[expose] noncomputable def nuclearNormCone :
    _root_.ProperCone ℝ (WithLp 2 (ℝ × RectFrobenius m n)) where
  carrier := {y | y.ofLp.2.toMatrix.nuclearNorm ≤ y.ofLp.1}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Prod.snd_add, Prod.fst_add,
      RectFrobenius.toMatrix_add] at ha hb ⊢
    exact (_root_.Matrix.nuclearNorm_add_le a.ofLp.2.toMatrix b.ofLp.2.toMatrix).trans
      (add_le_add ha hb)
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change (c.1 • a.ofLp.2).toMatrix.nuclearNorm ≤ c.1 * a.ofLp.1
    rw [RectFrobenius.toMatrix_smul, _root_.Matrix.nuclearNorm_smul, abs_of_nonneg c.2]
    exact mul_le_mul_of_nonneg_left ha c.2
  isClosed' :=
    isClosed_le
      (_root_.Matrix.continuous_nuclearNorm.comp
        (RectFrobenius.continuous_toMatrix.comp
          (WithLp.sndL 2 ℝ ℝ (RectFrobenius m n)).continuous))
      (WithLp.fstL 2 ℝ ℝ (RectFrobenius m n)).continuous

/-- Definitional carrier equality for `PaperLib.ProperCone.nuclearNormCone m n`. -/
lemma nuclearNormCone_def :
    (nuclearNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      {y | y.ofLp.2.toMatrix.nuclearNorm ≤ y.ofLp.1} := rfl

end SpectralNuclearExplicit

section SpectralNuclearProps
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

@[simp, grind =]
lemma mem_spectralNormCone_iff {x : WithLp 2 (ℝ × RectFrobenius m n)} :
    x ∈ spectralNormCone m n ↔ maxSingularValue x.ofLp.2.toMatrix ≤ x.ofLp.1 := .rfl

@[simp, grind =]
lemma mem_nuclearNormCone_iff {y : WithLp 2 (ℝ × RectFrobenius m n)} :
    y ∈ nuclearNormCone m n ↔ y.ofLp.2.toMatrix.nuclearNorm ≤ y.ofLp.1 := .rfl

/-- `PaperLib.ProperCone.spectralNormCone m n` is salient. -/
theorem isSalient_spectralNormCone : (spectralNormCone m n).IsSalient :=
  isSalient_of_epigraph (φ := fun W : RectFrobenius m n ↦ maxSingularValue W.toMatrix)
    (fun _ ↦ .rfl) (fun W ↦ maxSingularValue_nonneg W.toMatrix)
    (fun W ↦ by simp [RectFrobenius.toMatrix_neg, PaperLib.Matrix.maxSingularValue_neg])
    (fun W h0 ↦ RectFrobenius.toMatrix_eq_zero_iff.mp
      ((maxSingularValue_eq_zero_iff W.toMatrix).mp h0))

/-- `PaperLib.ProperCone.nuclearNormCone m n` is salient. -/
theorem isSalient_nuclearNormCone : (nuclearNormCone m n).IsSalient :=
  isSalient_of_epigraph (φ := fun R : RectFrobenius m n ↦ R.toMatrix.nuclearNorm)
    (fun _ ↦ .rfl) (fun R ↦ R.toMatrix.nuclearNorm_nonneg) (fun R ↦ by simp)
    (fun R h0 ↦ RectFrobenius.toMatrix_eq_zero_iff.mp
      (_root_.Matrix.nuclearNorm_eq_zero_iff.mp h0))

/-- Membership characterization for the interior of `PaperLib.ProperCone.spectralNormCone m n`. -/
@[simp, grind =]
theorem mem_interior_spectralNormCone_iff {x : WithLp 2 (ℝ × RectFrobenius m n)} :
    x ∈ interior (spectralNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) ↔
      maxSingularValue x.ofLp.2.toMatrix < x.ofLp.1 :=
  mem_interior_epigraph_iff (φ := fun W : RectFrobenius m n ↦ maxSingularValue W.toMatrix)
    (fun _ ↦ .rfl)
    (continuous_maxSingularValue.comp RectFrobenius.continuous_toMatrix)

/-- Membership characterization for the topological interior of
`PaperLib.ProperCone.nuclearNormCone m n`. -/
@[simp, grind =]
theorem mem_interior_nuclearNormCone_iff {y : WithLp 2 (ℝ × RectFrobenius m n)} :
    y ∈ interior (nuclearNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) ↔
      y.ofLp.2.toMatrix.nuclearNorm < y.ofLp.1 :=
  mem_interior_epigraph_iff (φ := fun R : RectFrobenius m n ↦ R.toMatrix.nuclearNorm)
    (fun _ ↦ .rfl)
    (_root_.Matrix.continuous_nuclearNorm.comp RectFrobenius.continuous_toMatrix)

/-- `PaperLib.ProperCone.spectralNormCone m n` is solid. -/
theorem isSolid_spectralNormCone : (spectralNormCone m n).IsSolid :=
  isSolid_of_epigraph (φ := fun W : RectFrobenius m n ↦ maxSingularValue W.toMatrix)
    (fun _ ↦ mem_interior_spectralNormCone_iff) (by simp)

/-- `PaperLib.ProperCone.nuclearNormCone m n` is solid. -/
theorem isSolid_nuclearNormCone : (nuclearNormCone m n).IsSolid :=
  isSolid_of_epigraph (φ := fun R : RectFrobenius m n ↦ R.toMatrix.nuclearNorm)
    (fun _ ↦ mem_interior_nuclearNormCone_iff) (by simp)

/-- `PaperLib.ProperCone.spectralNormCone m n` is regular (both salient and solid). -/
theorem isRegular_spectralNormCone : (spectralNormCone m n).IsRegular :=
  _root_.ProperCone.isRegular_iff.mpr ⟨isSalient_spectralNormCone, isSolid_spectralNormCone⟩

/-- `PaperLib.ProperCone.nuclearNormCone m n` is regular (both salient and solid). -/
theorem isRegular_nuclearNormCone : (nuclearNormCone m n).IsRegular :=
  _root_.ProperCone.isRegular_iff.mpr ⟨isSalient_nuclearNormCone, isSolid_nuclearNormCone⟩

variable (m n)

/-- Explicit set formula for the topological interior of
`PaperLib.ProperCone.spectralNormCone m n`. -/
theorem interior_spectralNormCone :
    interior (spectralNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      {x | maxSingularValue x.ofLp.2.toMatrix < x.ofLp.1} := by
  ext x; exact mem_interior_spectralNormCone_iff

/-- Explicit set formula for the topological interior of
`PaperLib.ProperCone.nuclearNormCone m n`. -/
theorem interior_nuclearNormCone :
    interior (nuclearNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      {y | y.ofLp.2.toMatrix.nuclearNorm < y.ofLp.1} := by
  ext y; exact mem_interior_nuclearNormCone_iff

/-- **Exact Hilbert dual cone of the spectral-norm cone**: the inner dual cone of
`PaperLib.ProperCone.spectralNormCone m n` in `WithLp 2 (ℝ × PaperLib.Matrix.RectFrobenius m n)`
equals `PaperLib.ProperCone.nuclearNormCone m n`. -/
@[simp]
theorem innerDual_spectralNormCone :
    _root_.ProperCone.innerDual
        (spectralNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      nuclearNormCone m n := by
  open scoped _root_.Matrix.Norms.L2Operator in
  ext y
  simp only [_root_.ProperCone.mem_innerDual, SetLike.mem_coe, mem_spectralNormCone_iff,
    mem_nuclearNormCone_iff]
  refine ⟨fun hy ↦ ?_, fun hy x hx ↦ ?_⟩
  · obtain ⟨G, hG_norm, hG_tr⟩ := _root_.Matrix.exists_polar_factor_trace_eq y.ofLp.2.toMatrix
    let z : WithLp 2 (ℝ × RectFrobenius m n) :=
      WithLp.toLp 2 (1, RectFrobenius.ofMatrix (-G))
    have hz : maxSingularValue z.ofLp.2.toMatrix ≤ z.ofLp.1 := by
      simp only [z, RectFrobenius.toMatrix_ofMatrix, maxSingularValue_eq_l2OpNorm, norm_neg]
      exact hG_norm
    have hpair : 0 ≤ ⟪z, y⟫_ℝ := hy hz
    rw [WithLp.prod_inner_apply] at hpair
    simp only [z, RCLike.inner_apply, conj_trivial, mul_one,
      RectFrobenius.inner_eq_trace_transpose_mul, RectFrobenius.toMatrix_ofMatrix,
      _root_.Matrix.transpose_neg, _root_.Matrix.neg_mul, _root_.Matrix.trace_neg, hG_tr] at hpair
    linarith
  · change 0 ≤ ⟪x, y⟫_ℝ
    rw [WithLp.prod_inner_apply, RectFrobenius.inner_eq_trace_transpose_mul]
    simp only [RCLike.inner_apply, conj_trivial]
    have hholder :
        |(x.ofLp.2.toMatrixᵀ * y.ofLp.2.toMatrix).trace| ≤
          maxSingularValue x.ofLp.2.toMatrix * y.ofLp.2.toMatrix.nuclearNorm := by
      rw [maxSingularValue_eq_l2OpNorm]
      exact _root_.Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm
        x.ofLp.2.toMatrix y.ofLp.2.toMatrix
    have htr :
        -(maxSingularValue x.ofLp.2.toMatrix * y.ofLp.2.toMatrix.nuclearNorm) ≤
          (x.ofLp.2.toMatrixᵀ * y.ofLp.2.toMatrix).trace :=
      (abs_le.mp hholder).1
    have hmul :
        maxSingularValue x.ofLp.2.toMatrix * y.ofLp.2.toMatrix.nuclearNorm ≤
          x.ofLp.1 * y.ofLp.1 :=
      mul_le_mul hx hy y.ofLp.2.toMatrix.nuclearNorm_nonneg
        ((maxSingularValue_nonneg x.ofLp.2.toMatrix).trans hx)
    linarith [mul_comm y.ofLp.1 x.ofLp.1]

/-- **Exact Hilbert dual cone of the nuclear-norm cone**: the inner dual cone of
`PaperLib.ProperCone.nuclearNormCone m n` in `WithLp 2 (ℝ × PaperLib.Matrix.RectFrobenius m n)`
equals `PaperLib.ProperCone.spectralNormCone m n`. -/
@[simp]
theorem innerDual_nuclearNormCone :
    _root_.ProperCone.innerDual
        (nuclearNormCone m n : Set (WithLp 2 (ℝ × RectFrobenius m n))) =
      spectralNormCone m n := by
  rw [← innerDual_spectralNormCone m n, _root_.ProperCone.innerDual_innerDual]

end SpectralNuclearProps

section SeparationWitness

/-- Concrete `Fin 2 × Fin 3` witness strictly separating `PaperLib.ProperCone.spectralNormCone` from
`PaperLib.ProperCone.nuclearNormCone`: for the rectangular partial isometry
`W = [[1, 0, 0], [0, 1, 0]]`, `maxSingularValue W ≤ 1` while `W.nuclearNorm = 2`, so `(3 / 2, W)`
lies in the interior of `spectralNormCone (Fin 2) (Fin 3)` yet outside
`nuclearNormCone (Fin 2) (Fin 3)`. -/
theorem exists_mem_interior_spectralNormCone_not_mem_nuclearNormCone_fin_two_three :
    ∃ z : WithLp 2 (ℝ × RectFrobenius (Fin 2) (Fin 3)),
      z ∈ interior (spectralNormCone (Fin 2) (Fin 3) : Set _) ∧
        z ∉ nuclearNormCone (Fin 2) (Fin 3) := by
  open scoped _root_.Matrix.Norms.L2Operator in
  let W : _root_.Matrix (Fin 2) (Fin 3) ℝ :=
    _root_.Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0
  have hWWt : W * Wᵀ = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;> simp [W, _root_.Matrix.mul_apply, Fin.sum_univ_three]
  have hV : (Wᵀ)ᵀ * Wᵀ = 1 := by simpa only [_root_.Matrix.transpose_transpose] using hWWt
  have hW_op : maxSingularValue W ≤ 1 := by
    rw [maxSingularValue_eq_l2OpNorm]
    simpa only [_root_.Matrix.one_mul, _root_.Matrix.transpose_transpose] using
      _root_.Matrix.l2_opNorm_mul_transpose_le_one_of_transpose_mul_self
        (U := (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ)) (V := Wᵀ) (by simp) hV
  have hW_nuc : W.nuclearNorm = 2 := by
    have hsvd : W = (1 : _root_.Matrix (Fin 2) (Fin 2) ℝ) *
        _root_.Matrix.diagonal (fun _ : Fin 2 ↦ (1 : ℝ)) * (Wᵀ)ᵀ := by
      simp [_root_.Matrix.diagonal_one]
    conv_lhs => rw [hsvd]
    rw [_root_.Matrix.nuclearNorm_of_svd (by simp) hV (fun _ ↦ zero_le_one)]
    norm_num
  let z : WithLp 2 (ℝ × RectFrobenius (Fin 2) (Fin 3)) :=
    WithLp.toLp 2 (3 / 2, RectFrobenius.ofMatrix W)
  refine ⟨z, ?_, ?_⟩
  · rw [mem_interior_spectralNormCone_iff]
    simp only [z, RectFrobenius.toMatrix_ofMatrix]
    linarith
  · rw [mem_nuclearNormCone_iff]
    simp only [z, RectFrobenius.toMatrix_ofMatrix, hW_nuc]
    norm_num

/-- In dimension `Fin 2 × Fin 3`, `PaperLib.ProperCone.spectralNormCone` and
`PaperLib.ProperCone.nuclearNormCone` are distinct proper cones. -/
theorem spectralNormCone_ne_nuclearNormCone_fin_two_three :
    spectralNormCone (Fin 2) (Fin 3) ≠ nuclearNormCone (Fin 2) (Fin 3) := by
  intro heq
  obtain ⟨z, hz_int, hz_not⟩ :=
    exists_mem_interior_spectralNormCone_not_mem_nuclearNormCone_fin_two_three
  exact hz_not (heq ▸ interior_subset hz_int)

end SeparationWitness

end PaperLib.ProperCone
