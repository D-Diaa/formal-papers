module

public import PaperLib.LinearAlgebra.Tensor.TensorNorm.Spectral
public import PaperLib.Probability.Concentration.RidgeLeverage
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Ellipsoidal Matrix Norms, Tensor `D`-Eigenvalues, and Induced `(2, D)`-Norms

Theory of symmetric positive definite matrix square roots, analytical properties of ellipsoidal
vector norms `Matrix.ellipsoidNorm` (extending `Probability.Concentration.RidgeLeverage`),
ellipsoidal unit spheres `PaperLib.CubicTensor.dUnitSphere`, generalized tensor `D`-eigenpairs
`PaperLib.CubicTensor.IsDEigenpair`, congruent Z-eigenpair reductions via
`PaperLib.CubicTensor.dTransform`, induced `(2, D)`-norms `PaperLib.TensorNorm.Tensor1M.l2DNorm`,
and doubly-ellipsoidal operator norms `PaperLib.TensorNorm.Tensor1M.ellipsoidInducedNorm` under
standard Lean axioms.

## Main declarations

* `PaperLib.Matrix.PosSemidef.cfcSqrt_mul_self`,
  `PaperLib.Matrix.PosSemidef.eq_cfcSqrt_of_mul_self`,
  `PaperLib.Matrix.PosDef.cfcSqrt_posDef`, `PaperLib.Matrix.PosDef.isSymm_cfcSqrt`,
  `PaperLib.Matrix.PosDef.transpose_cfcSqrt`, `PaperLib.Matrix.PosDef.cfcSqrt_mul_self`,
  `PaperLib.Matrix.PosDef.eq_cfcSqrt_of_mul_self`,
  `PaperLib.Matrix.PosDef.posDef_inv_cfcSqrt`, `PaperLib.Matrix.PosDef.isSymm_inv_cfcSqrt`,
  `PaperLib.Matrix.PosDef.transpose_inv_cfcSqrt`,
  `PaperLib.Matrix.PosDef.cfcSqrt_mul_inv_cfcSqrt`,
  `PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt`,
  `PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_self_mul_inv_cfcSqrt`: properties and uniqueness of
  `CFC.sqrt D` and `(CFC.sqrt D)⁻¹`.
* `PaperLib.Matrix.ellipsoidNorm_nonneg`, `PaperLib.Matrix.ellipsoidNorm_eq_zero_iff`,
  `PaperLib.Matrix.norm_toSeminormedAddCommGroup`, `PaperLib.Matrix.norm_toNormedAddCommGroup`,
  `PaperLib.Matrix.norm_e2_cfcSqrt_mulVec`, `PaperLib.Matrix.ellipsoidNorm_add_le`,
  `PaperLib.Matrix.ellipsoidNorm_parallelogram`, `PaperLib.Matrix.ellipsoidLinearEquiv`: norm
  axioms and isometric equivalence of `Matrix.ellipsoidNorm` with the Euclidean norm via
  `CFC.sqrt D`, triangle inequality, bridge to `Matrix.toNormedAddCommGroup`, and parallelogram
  law.
* `PaperLib.CubicTensor.dUnitSphere`, `PaperLib.CubicTensor.dUnitSphereEquiv`,
  `PaperLib.CubicTensor.IsDEigenpair`, `PaperLib.CubicTensor.IsDEigenvalue`,
  `PaperLib.CubicTensor.dEigenvalueSet`, `PaperLib.CubicTensor.maxDEigenvalue`,
  `PaperLib.CubicTensor.minDEigenvalue`, `PaperLib.CubicTensor.dTransform`: ellipsoidal unit
  sphere, tensor `D`-eigenpairs, `D`-spectrum, congruent tensor transformation, operator
  factorization, and bijective equivalence with Z-eigenpairs
  (`PaperLib.CubicTensor.isDEigenpair_iff_isZEigenpair_dTransform`,
  `PaperLib.CubicTensor.dEigenvalueSet_eq_zEigenvalueSet_dTransform`,
  `PaperLib.CubicTensor.exists_max_isDEigenpair`,
  `PaperLib.CubicTensor.maxDEigenvalue_eq_sSup_dUnitSphere`,
  `PaperLib.CubicTensor.homogForm_le_maxDEigenvalue_mul_dotProduct_mulVec_pow`).
* `PaperLib.TensorNorm.Tensor1M.dCovTransform`, `PaperLib.TensorNorm.Tensor1M.l2DNorm`,
  `PaperLib.TensorNorm.Tensor1M.dTransform_symmSquare`,
  `PaperLib.TensorNorm.Tensor1M.vecContract_dTransform_symmSquare`,
  `PaperLib.TensorNorm.Tensor1M.l2DNorm_sq_eq_maxDEigenvalue`,
  `PaperLib.TensorNorm.Tensor1M.l2DNorm_eq_sqrt_maxDEigenvalue`,
  `PaperLib.TensorNorm.Tensor1M.ellipsoidInducedNorm`: induced `(2, D)`-norm and
  doubly-ellipsoidal norm on `(1, m)`-tensors, supremum and `inducedNorm` characterizations,
  tensor-square congruence, partial-symmetry contraction, and variational `D`-eigenvalue formula.
* `PaperLib.Matrix.anisotropicDiagTwo`, `PaperLib.TensorNorm.Tensor1M.identitySliceTensor`:
  explicit `Fin 2` anisotropic positive definite witness (`D = diag(1, 4)`, `B⁰ = I₂`) with
  `D`-eigenpairs `(1, ![1, 0])` and `(1 / 16, ![0, 1 / 2])` and exact norm `B.l2DNorm D = 1`.
-/

public section

open scoped Matrix MatrixOrder
open PaperLib.TensorNorm

/-! ### Section 1: SPD matrix square root and ellipsoidal vector norm -/

namespace PaperLib.Matrix

section CfcSqrtFin

variable {n : ℕ}

private lemma transpose_cfcSqrt_fin (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt D)ᵀ = CFC.sqrt D := by
  have hh := (_root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  rwa [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial] at hh

/-- For a real positive semidefinite matrix `D`, `CFC.sqrt D * CFC.sqrt D = D`. -/
theorem PosSemidef.cfcSqrt_mul_self {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef) :
    CFC.sqrt D * CFC.sqrt D = D :=
  CFC.sqrt_mul_sqrt_self D (_root_.Matrix.nonneg_iff_posSemidef.mpr hD)

private lemma PosSemidef.transpose_cfcSqrt_mul_self {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) : (CFC.sqrt D)ᵀ * CFC.sqrt D = D := by
  rw [transpose_cfcSqrt_fin, PosSemidef.cfcSqrt_mul_self hD]

/-- Uniqueness of the positive semidefinite square root: if `S` is positive semidefinite and
`S * S = D`, then `S = CFC.sqrt D`. -/
theorem PosSemidef.eq_cfcSqrt_of_mul_self {D S : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hsq : S * S = D) : S = CFC.sqrt D :=
  (CFC.sqrt_unique hsq (_root_.Matrix.nonneg_iff_posSemidef.mpr hS)).symm

/-- For a real positive definite matrix `D`, `CFC.sqrt D` is positive definite. -/
theorem PosDef.cfcSqrt_posDef {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    (CFC.sqrt D).PosDef :=
  _root_.Matrix.isStrictlyPositive_iff_posDef.mp
    ((_root_.Matrix.isStrictlyPositive_iff_posDef.mpr hD).sqrt D)

/-- For a real positive definite matrix `D`, `CFC.sqrt D` is symmetric. -/
theorem PosDef.isSymm_cfcSqrt {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    (CFC.sqrt D).IsSymm := by
  have hh := (PosDef.cfcSqrt_posDef hD).isHermitian
  rwa [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial] at hh

/-- For a real positive definite matrix `D`, `(CFC.sqrt D)ᵀ = CFC.sqrt D`. -/
theorem PosDef.transpose_cfcSqrt {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    (CFC.sqrt D)ᵀ = CFC.sqrt D := (PosDef.isSymm_cfcSqrt hD).eq

/-- For a real positive definite matrix `D`, `CFC.sqrt D * CFC.sqrt D = D`. -/
theorem PosDef.cfcSqrt_mul_self {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    CFC.sqrt D * CFC.sqrt D = D := PosSemidef.cfcSqrt_mul_self hD.posSemidef

/-- Uniqueness of the positive definite square root: if `S` is positive definite and `S * S = D`,
then `S = CFC.sqrt D`. -/
theorem PosDef.eq_cfcSqrt_of_mul_self {D S : _root_.Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hsq : S * S = D) : S = CFC.sqrt D :=
  PosSemidef.eq_cfcSqrt_of_mul_self hS.posSemidef hsq

end CfcSqrtFin

section CfcSqrtDec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posDef_isUnit_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    IsUnit (CFC.sqrt D) :=
  (_root_.Matrix.isStrictlyPositive_iff_posDef.mp
    ((_root_.Matrix.isStrictlyPositive_iff_posDef.mpr hD).sqrt D)).isUnit

/-- For a real positive definite matrix `D`, `(CFC.sqrt D)⁻¹` is positive definite. -/
theorem PosDef.posDef_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    ((CFC.sqrt D)⁻¹).PosDef :=
  (_root_.Matrix.isStrictlyPositive_iff_posDef.mp
    ((_root_.Matrix.isStrictlyPositive_iff_posDef.mpr hD).sqrt D)).inv

/-- For a real positive definite matrix `D`, `(CFC.sqrt D)⁻¹` is symmetric. -/
theorem PosDef.isSymm_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    ((CFC.sqrt D)⁻¹).IsSymm := by
  have hh := (PosDef.posDef_inv_cfcSqrt hD).isHermitian
  rwa [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial] at hh

/-- For a real positive definite matrix `D`, `((CFC.sqrt D)⁻¹)ᵀ = (CFC.sqrt D)⁻¹`. -/
theorem PosDef.transpose_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    ((CFC.sqrt D)⁻¹)ᵀ = (CFC.sqrt D)⁻¹ := (PosDef.isSymm_inv_cfcSqrt hD).eq

/-- For a real positive definite matrix `D`, `CFC.sqrt D * (CFC.sqrt D)⁻¹ = 1`. -/
theorem PosDef.cfcSqrt_mul_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    CFC.sqrt D * (CFC.sqrt D)⁻¹ = 1 :=
  _root_.Matrix.mul_nonsing_inv (CFC.sqrt D)
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_cfcSqrt hD))

/-- For a real positive definite matrix `D`, `(CFC.sqrt D)⁻¹ * CFC.sqrt D = 1`. -/
theorem PosDef.inv_cfcSqrt_mul_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    (CFC.sqrt D)⁻¹ * CFC.sqrt D = 1 :=
  _root_.Matrix.nonsing_inv_mul (CFC.sqrt D)
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (posDef_isUnit_cfcSqrt hD))

/-- Congruence normalization identity `(CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ = 1` for `D.PosDef`. -/
theorem PosDef.inv_cfcSqrt_mul_self_mul_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef) :
    (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹ = 1 := by
  have hsq : CFC.sqrt D * CFC.sqrt D = D :=
    CFC.sqrt_mul_sqrt_self D (_root_.Matrix.nonneg_iff_posSemidef.mpr hD.posSemidef)
  calc (CFC.sqrt D)⁻¹ * D * (CFC.sqrt D)⁻¹
      = (CFC.sqrt D)⁻¹ * (CFC.sqrt D * CFC.sqrt D) * (CFC.sqrt D)⁻¹ := by rw [hsq]
    _ = ((CFC.sqrt D)⁻¹ * CFC.sqrt D) * (CFC.sqrt D * (CFC.sqrt D)⁻¹) := by
          simp only [_root_.Matrix.mul_assoc]
    _ = 1 := by
          rw [PosDef.inv_cfcSqrt_mul_cfcSqrt hD, PosDef.cfcSqrt_mul_inv_cfcSqrt hD, one_mul]

private lemma PosDef.cfcSqrt_mulVec_inv_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef)
    (y : ι → ℝ) : CFC.sqrt D *ᵥ ((CFC.sqrt D)⁻¹ *ᵥ y) = y := by
  rw [_root_.Matrix.mulVec_mulVec, PosDef.cfcSqrt_mul_inv_cfcSqrt hD, _root_.Matrix.one_mulVec]

private lemma PosDef.inv_cfcSqrt_mulVec_cfcSqrt {D : _root_.Matrix ι ι ℝ} (hD : D.PosDef)
    (x : ι → ℝ) : (CFC.sqrt D)⁻¹ *ᵥ (CFC.sqrt D *ᵥ x) = x := by
  rw [_root_.Matrix.mulVec_mulVec, PosDef.inv_cfcSqrt_mul_cfcSqrt hD, _root_.Matrix.one_mulVec]

end CfcSqrtDec

section EllipsoidNorm

/-- `Matrix.ellipsoidNorm` is always nonnegative. -/
theorem ellipsoidNorm_nonneg {n : Type*} [Fintype n] (D : _root_.Matrix n n ℝ) (v : n → ℝ) :
    0 ≤ D.ellipsoidNorm v := Real.sqrt_nonneg _

@[simp] theorem ellipsoidNorm_neg {n : Type*} [Fintype n] (D : _root_.Matrix n n ℝ) (v : n → ℝ) :
    D.ellipsoidNorm (-v) = D.ellipsoidNorm v := by
  simp [_root_.Matrix.ellipsoidNorm_def, _root_.Matrix.mulVec_neg]

/-- Positive homogeneity `D.ellipsoidNorm (c • v) = |c| * D.ellipsoidNorm v` under real scalar
multiplication. -/
theorem ellipsoidNorm_smul {n : Type*} [Fintype n] (D : _root_.Matrix n n ℝ) (c : ℝ) (v : n → ℝ) :
    D.ellipsoidNorm (c • v) = |c| * D.ellipsoidNorm v := by
  rw [_root_.Matrix.ellipsoidNorm_def, _root_.Matrix.ellipsoidNorm_def, _root_.Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Definiteness of `Matrix.ellipsoidNorm` when `D.PosDef`: `D.ellipsoidNorm v = 0 ↔ v = 0`. -/
theorem ellipsoidNorm_eq_zero_iff {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ}
    (hD : D.PosDef) (v : n → ℝ) : D.ellipsoidNorm v = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hv ↦ by subst hv; exact _root_.Matrix.ellipsoidNorm_zero D⟩
  by_contra hv
  have hpos : 0 < v ⬝ᵥ (D *ᵥ v) := by simpa using hD.dotProduct_mulVec_pos hv
  exact (Real.sqrt_pos.mpr hpos).ne' h0

/-- Positivity of `Matrix.ellipsoidNorm` on nonzero vectors when `D.PosDef`. -/
theorem ellipsoidNorm_pos_iff {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ} (hD : D.PosDef)
    (v : n → ℝ) : 0 < D.ellipsoidNorm v ↔ v ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (ellipsoidNorm_nonneg D v), not_iff_not,
    ellipsoidNorm_eq_zero_iff hD]

/-- For the identity matrix on `Fin n`, `ellipsoidNorm` agrees with `‖Tensor1M.e2 n x‖`. -/
@[simp] theorem ellipsoidNorm_one_eq_norm_e2 {n : ℕ} (x : Fin n → ℝ) :
    (1 : _root_.Matrix (Fin n) (Fin n) ℝ).ellipsoidNorm x = ‖Tensor1M.e2 n x‖ := by
  rw [_root_.Matrix.ellipsoidNorm_def, _root_.Matrix.one_mulVec, ← Tensor1M.norm_e2_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Bridge between `Matrix.toSeminormedAddCommGroup` and `Matrix.ellipsoidNorm` (`D.PosSemidef`). -/
theorem norm_toSeminormedAddCommGroup {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ}
    (hD : D.PosSemidef) (x : n → ℝ) :
    @Norm.norm _ (D.toSeminormedAddCommGroup hD).toNorm x = D.ellipsoidNorm x := by
  change Real.sqrt (RCLike.re ((D *ᵥ x) ⬝ᵥ star x)) = Real.sqrt (x ⬝ᵥ (D *ᵥ x))
  simp [dotProduct_comm]

/-- Bridge between `Matrix.toNormedAddCommGroup` and `Matrix.ellipsoidNorm` (`D.PosDef`). -/
theorem norm_toNormedAddCommGroup {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ}
    (hD : D.PosDef) (x : n → ℝ) :
    @Norm.norm _ (D.toNormedAddCommGroup hD).toNorm x = D.ellipsoidNorm x :=
  norm_toSeminormedAddCommGroup hD.posSemidef x

/-- Isometric equivalence on `Fin n → ℝ`: for `D.PosSemidef`,
`‖Tensor1M.e2 n (CFC.sqrt D *ᵥ x)‖ = D.ellipsoidNorm x`. -/
theorem norm_e2_cfcSqrt_mulVec {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosSemidef)
    (x : Fin n → ℝ) : ‖Tensor1M.e2 n (CFC.sqrt D *ᵥ x)‖ = D.ellipsoidNorm x := by
  have hsq : ‖Tensor1M.e2 n (CFC.sqrt D *ᵥ x)‖ ^ 2 = x ⬝ᵥ (D *ᵥ x) := by
    calc ‖Tensor1M.e2 n (CFC.sqrt D *ᵥ x)‖ ^ 2
        = (CFC.sqrt D *ᵥ x) ⬝ᵥ (CFC.sqrt D *ᵥ x) := Tensor1M.norm_e2_sq n _
      _ = x ⬝ᵥ ((CFC.sqrt D)ᵀ *ᵥ (CFC.sqrt D *ᵥ x)) := by
            rw [_root_.Matrix.dotProduct_mulVec, ← _root_.Matrix.mulVec_transpose, dotProduct_comm]
      _ = x ⬝ᵥ (((CFC.sqrt D)ᵀ * CFC.sqrt D) *ᵥ x) := by rw [_root_.Matrix.mulVec_mulVec]
      _ = x ⬝ᵥ (D *ᵥ x) := by rw [PosSemidef.transpose_cfcSqrt_mul_self hD]
  rw [_root_.Matrix.ellipsoidNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- Inverse isometric identity: for `D.PosDef`,
`D.ellipsoidNorm ((CFC.sqrt D)⁻¹ *ᵥ y) = ‖Tensor1M.e2 n y‖`. -/
theorem ellipsoidNorm_inv_cfcSqrt_mulVec {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (y : Fin n → ℝ) :
    D.ellipsoidNorm ((CFC.sqrt D)⁻¹ *ᵥ y) = ‖Tensor1M.e2 n y‖ := by
  rw [← norm_e2_cfcSqrt_mulVec hD.posSemidef, PosDef.cfcSqrt_mulVec_inv_cfcSqrt hD]

/-- Triangle inequality for `Matrix.ellipsoidNorm` under `D.PosSemidef`. -/
theorem ellipsoidNorm_add_le_of_posSemidef {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ}
    (hD : D.PosSemidef) (x y : n → ℝ) :
    D.ellipsoidNorm (x + y) ≤ D.ellipsoidNorm x + D.ellipsoidNorm y := by
  let inst : SeminormedAddCommGroup (n → ℝ) := D.toSeminormedAddCommGroup hD
  simpa only [← norm_toSeminormedAddCommGroup hD] using
    @norm_add_le (n → ℝ) inst.toSeminormedAddGroup x y

/-- Triangle inequality for `Matrix.ellipsoidNorm` under `D.PosDef`. -/
theorem ellipsoidNorm_add_le {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ} (hD : D.PosDef)
    (x y : n → ℝ) : D.ellipsoidNorm (x + y) ≤ D.ellipsoidNorm x + D.ellipsoidNorm y :=
  ellipsoidNorm_add_le_of_posSemidef hD.posSemidef x y

/-- Parallelogram law for `Matrix.ellipsoidNorm` under `D.PosSemidef`. -/
theorem ellipsoidNorm_parallelogram {n : Type*} [Fintype n] {D : _root_.Matrix n n ℝ}
    (hD : D.PosSemidef) (x y : n → ℝ) :
    D.ellipsoidNorm (x + y) ^ 2 + D.ellipsoidNorm (x - y) ^ 2 =
      2 * (D.ellipsoidNorm x ^ 2 + D.ellipsoidNorm y ^ 2) := by
  simp only [_root_.Matrix.ellipsoidNorm_sq hD, _root_.Matrix.mulVec_add, _root_.Matrix.mulVec_sub,
    add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
  ring

/-- Canonical linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)` induced by
`CFC.sqrt D` for `D.PosDef`, pulling the Euclidean norm back to `D.ellipsoidNorm`. -/
noncomputable def ellipsoidLinearEquiv {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := Tensor1M.e2 n (CFC.sqrt D *ᵥ x)
  map_add' x y := by rw [_root_.Matrix.mulVec_add, map_add]
  map_smul' c x := by rw [_root_.Matrix.mulVec_smul, map_smul]; rfl
  invFun y := (CFC.sqrt D)⁻¹ *ᵥ (Tensor1M.e2 n).symm y
  left_inv x := by simp [PosDef.inv_cfcSqrt_mulVec_cfcSqrt hD]
  right_inv y := by simp [PosDef.cfcSqrt_mulVec_inv_cfcSqrt hD]

@[simp] theorem ellipsoidLinearEquiv_apply {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (x : Fin n → ℝ) :
    ellipsoidLinearEquiv hD x = Tensor1M.e2 n (CFC.sqrt D *ᵥ x) := by rfl

@[simp] theorem ellipsoidLinearEquiv_symm_apply {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (y : EuclideanSpace ℝ (Fin n)) :
    (ellipsoidLinearEquiv hD).symm y = (CFC.sqrt D)⁻¹ *ᵥ (Tensor1M.e2 n).symm y := by rfl

/-- Norm preservation: `‖ellipsoidLinearEquiv hD x‖ = D.ellipsoidNorm x`. -/
theorem norm_ellipsoidLinearEquiv {n : ℕ} {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x : Fin n → ℝ) : ‖ellipsoidLinearEquiv hD x‖ = D.ellipsoidNorm x := by
  rw [ellipsoidLinearEquiv_apply]
  exact norm_e2_cfcSqrt_mulVec hD.posSemidef x

end EllipsoidNorm

end PaperLib.Matrix

/-! ### Section 2: Ellipsoidal unit sphere and tensor `D`-eigenpairs -/

namespace PaperLib.CubicTensor

section DUnitSphere

variable {n : ℕ}

/-- Ellipsoidal unit sphere `{x : Fin n → ℝ | x ⬝ᵥ (D *ᵥ x) = 1}` associated with `D`. -/
def dUnitSphere (D : _root_.Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) := {x | x ⬝ᵥ (D *ᵥ x) = 1}

theorem dUnitSphere_def (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    dUnitSphere D = {x : Fin n → ℝ | x ⬝ᵥ (D *ᵥ x) = 1} := by rfl

@[simp, grind =] theorem mem_dUnitSphere_iff {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} : x ∈ dUnitSphere D ↔ x ⬝ᵥ (D *ᵥ x) = 1 := by rfl

@[simp] theorem dUnitSphere_one :
    dUnitSphere (1 : _root_.Matrix (Fin n) (Fin n) ℝ) = _root_.CubicTensor.l2UnitSphere n := by
  ext x; simp [mem_dUnitSphere_iff, _root_.CubicTensor.mem_l2UnitSphere_iff]

/-- Every vector on `dUnitSphere D` is nonzero. -/
theorem ne_zero_of_mem_dUnitSphere {D : _root_.Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : x ∈ dUnitSphere D) : x ≠ 0 := by
  intro h0; rw [mem_dUnitSphere_iff, h0] at hx; simp at hx

/-- `dUnitSphere D` is symmetric under negation. -/
theorem neg_mem_dUnitSphere {D : _root_.Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ}
    (hx : x ∈ dUnitSphere D) : -x ∈ dUnitSphere D := by
  rw [mem_dUnitSphere_iff] at hx ⊢; simpa [_root_.Matrix.mulVec_neg] using hx

/-- `D.ellipsoidNorm x = 1` if and only if `x ∈ dUnitSphere D`. -/
theorem ellipsoidNorm_eq_one_iff_mem_dUnitSphere (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : D.ellipsoidNorm x = 1 ↔ x ∈ dUnitSphere D := by
  rw [_root_.Matrix.ellipsoidNorm_def, mem_dUnitSphere_iff, Real.sqrt_eq_one]

/-- Under `D.PosSemidef`, `CFC.sqrt D *ᵥ x ∈ l2UnitSphere n ↔ x ∈ dUnitSphere D`. -/
theorem cfcSqrt_mulVec_mem_l2UnitSphere_iff {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosSemidef) {x : Fin n → ℝ} :
    CFC.sqrt D *ᵥ x ∈ _root_.CubicTensor.l2UnitSphere n ↔ x ∈ dUnitSphere D := by
  rw [_root_.CubicTensor.mem_l2UnitSphere_iff, ← Tensor1M.norm_e2_eq_one_iff,
    PaperLib.Matrix.norm_e2_cfcSqrt_mulVec hD, ellipsoidNorm_eq_one_iff_mem_dUnitSphere]

/-- Under `D.PosDef`, `(CFC.sqrt D)⁻¹ *ᵥ y ∈ dUnitSphere D ↔ y ∈ l2UnitSphere n`. -/
theorem inv_cfcSqrt_mulVec_mem_dUnitSphere_iff {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) {y : Fin n → ℝ} :
    (CFC.sqrt D)⁻¹ *ᵥ y ∈ dUnitSphere D ↔ y ∈ _root_.CubicTensor.l2UnitSphere n := by
  rw [← cfcSqrt_mulVec_mem_l2UnitSphere_iff hD.posSemidef,
    _root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.cfcSqrt_mul_inv_cfcSqrt hD,
    _root_.Matrix.one_mulVec]

/-- Bijection between `dUnitSphere D` and `l2UnitSphere n` via `CFC.sqrt D` and `(CFC.sqrt D)⁻¹`
for `D.PosDef`. -/
noncomputable def dUnitSphereEquiv {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    dUnitSphere D ≃ _root_.CubicTensor.l2UnitSphere n where
  toFun x := ⟨CFC.sqrt D *ᵥ x.1, (cfcSqrt_mulVec_mem_l2UnitSphere_iff hD.posSemidef).mpr x.2⟩
  invFun y := ⟨(CFC.sqrt D)⁻¹ *ᵥ y.1, (inv_cfcSqrt_mulVec_mem_dUnitSphere_iff hD).mpr y.2⟩
  left_inv x := Subtype.ext <| by
    dsimp only
    rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD,
      _root_.Matrix.one_mulVec]
  right_inv y := Subtype.ext <| by
    dsimp only
    rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.cfcSqrt_mul_inv_cfcSqrt hD,
      _root_.Matrix.one_mulVec]

@[simp] theorem coe_dUnitSphereEquiv_apply {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (x : dUnitSphere D) : (dUnitSphereEquiv hD x : Fin n → ℝ) = CFC.sqrt D *ᵥ x.1 := by rfl

@[simp] theorem coe_dUnitSphereEquiv_symm_apply {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (y : _root_.CubicTensor.l2UnitSphere n) :
    ((dUnitSphereEquiv hD).symm y : Fin n → ℝ) = (CFC.sqrt D)⁻¹ *ᵥ y.1 := by rfl

private lemma image_inv_cfcSqrt_l2UnitSphere {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) :
    (fun y ↦ (CFC.sqrt D)⁻¹ *ᵥ y) '' _root_.CubicTensor.l2UnitSphere n = dUnitSphere D := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; exact (inv_cfcSqrt_mulVec_mem_dUnitSphere_iff hD).mpr hy
  · intro hx
    refine ⟨CFC.sqrt D *ᵥ x, (cfcSqrt_mulVec_mem_l2UnitSphere_iff hD.posSemidef).mpr hx, ?_⟩
    dsimp only
    rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD,
      _root_.Matrix.one_mulVec]

/-- `dUnitSphere D` is closed in `Fin n → ℝ`. -/
theorem isClosed_dUnitSphere (D : _root_.Matrix (Fin n) (Fin n) ℝ) : IsClosed (dUnitSphere D) := by
  have hcont : Continuous (fun x : Fin n → ℝ ↦ x ⬝ᵥ (D *ᵥ x)) := by
    change Continuous fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i * ∑ j : Fin n, D i j * x j
    fun_prop
  rw [dUnitSphere_def]
  exact isClosed_singleton.preimage hcont

/-- `dUnitSphere D` is compact when `D.PosDef`. -/
theorem isCompact_dUnitSphere {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    IsCompact (dUnitSphere D) := by
  rw [← image_inv_cfcSqrt_l2UnitSphere hD]
  refine (_root_.CubicTensor.isCompact_l2UnitSphere n).image ?_
  change Continuous fun y : Fin n → ℝ ↦ fun i : Fin n ↦ ∑ j : Fin n, (CFC.sqrt D)⁻¹ i j * y j
  fun_prop

/-- `dUnitSphere D` is nonempty whenever `0 < n` and `D.PosDef`. -/
theorem nonempty_dUnitSphere (hn : 0 < n) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    (dUnitSphere D).Nonempty := by
  rw [← image_inv_cfcSqrt_l2UnitSphere hD]
  exact (_root_.CubicTensor.nonempty_l2UnitSphere hn).image _

end DUnitSphere

section DEigenvalue

variable {m n : ℕ}

/-- `(lam, x)` is a tensor `D`-eigenpair of `(A, D)` if `x ⬝ᵥ (D *ᵥ x) = 1` and
`A.vecContract x = lam • (D *ᵥ x)`. -/
def IsDEigenpair (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (x : Fin n → ℝ) : Prop :=
  x ⬝ᵥ (D *ᵥ x) = 1 ∧ A.vecContract x = lam • (D *ᵥ x)

theorem isDEigenpair_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (x : Fin n → ℝ) :
    IsDEigenpair A D lam x = (x ⬝ᵥ (D *ᵥ x) = 1 ∧ A.vecContract x = lam • (D *ᵥ x)) := by rfl

@[simp, grind =] theorem isDEigenpair_iff (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsDEigenpair A D lam x ↔ x ⬝ᵥ (D *ᵥ x) = 1 ∧ A.vecContract x = lam • (D *ᵥ x) := by rfl

theorem IsDEigenpair.dotProduct_mulVec_eq_one {A : _root_.CubicTensor m n ℝ}
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsDEigenpair A D lam x) : x ⬝ᵥ (D *ᵥ x) = 1 := ((isDEigenpair_iff ..).mp h).1

theorem IsDEigenpair.vecContract_eq {A : _root_.CubicTensor m n ℝ}
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsDEigenpair A D lam x) : A.vecContract x = lam • (D *ᵥ x) :=
  ((isDEigenpair_iff ..).mp h).2

theorem IsDEigenpair.mem_dUnitSphere {A : _root_.CubicTensor m n ℝ}
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsDEigenpair A D lam x) : x ∈ dUnitSphere D :=
  mem_dUnitSphere_iff.mpr h.dotProduct_mulVec_eq_one

theorem IsDEigenpair.ne_zero {A : _root_.CubicTensor m n ℝ}
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsDEigenpair A D lam x) : x ≠ 0 :=
  ne_zero_of_mem_dUnitSphere h.mem_dUnitSphere

/-- Evaluating `A.homogForm` at a `D`-eigenvector yields `lam` when `0 < m`. -/
theorem IsDEigenpair.homogForm_eq (hm : 0 < m) {A : _root_.CubicTensor m n ℝ}
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {x : Fin n → ℝ}
    (h : IsDEigenpair A D lam x) : A.homogForm x = lam := by
  rw [← _root_.CubicTensor.dotProduct_vecContract hm, h.vecContract_eq, dotProduct_smul,
    h.dotProduct_mulVec_eq_one, smul_eq_mul, mul_one]

/-- For `D = 1`, `IsDEigenpair` coincides with `IsZEigenpair`. -/
theorem isDEigenpair_one_iff (A : _root_.CubicTensor m n ℝ) (lam : ℝ) (x : Fin n → ℝ) :
    IsDEigenpair A 1 lam x ↔ A.IsZEigenpair lam x := by
  simp [isDEigenpair_iff, _root_.CubicTensor.isZEigenpair_iff]

/-- `lam` is a `D`-eigenvalue of `(A, D)` if there exists `x` with `IsDEigenpair A D lam x`. -/
def IsDEigenvalue (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, IsDEigenpair A D lam x

theorem isDEigenvalue_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) : IsDEigenvalue A D lam = ∃ x : Fin n → ℝ, IsDEigenpair A D lam x := by rfl

@[grind =] theorem isDEigenvalue_iff (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    IsDEigenvalue A D lam ↔ ∃ x : Fin n → ℝ, IsDEigenpair A D lam x := by rfl

/-- For `D = 1`, `IsDEigenvalue` coincides with `IsZEigenvalue`. -/
theorem isDEigenvalue_one_iff (A : _root_.CubicTensor m n ℝ) (lam : ℝ) :
    IsDEigenvalue A 1 lam ↔ A.IsZEigenvalue lam := by
  simp [isDEigenvalue_iff, _root_.CubicTensor.isZEigenvalue_iff]

/-- The set `{lam | IsDEigenvalue A D lam}` of all real `D`-eigenvalues of `(A, D)`. -/
def dEigenvalueSet (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {lam | IsDEigenvalue A D lam}

theorem dEigenvalueSet_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    dEigenvalueSet A D = {lam | IsDEigenvalue A D lam} := by rfl

@[simp, grind =] theorem mem_dEigenvalueSet_iff (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) :
    lam ∈ dEigenvalueSet A D ↔ IsDEigenvalue A D lam := by rfl

@[simp] theorem dEigenvalueSet_one (A : _root_.CubicTensor m n ℝ) :
    dEigenvalueSet A 1 = A.zEigenvalueSet := by ext lam; simp [isDEigenvalue_one_iff]

/-- Maximum `D`-eigenvalue `sSup (dEigenvalueSet A D)` of `(A, D)`. -/
noncomputable def maxDEigenvalue (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (dEigenvalueSet A D)

theorem maxDEigenvalue_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    maxDEigenvalue A D = sSup (dEigenvalueSet A D) := by rfl

/-- Minimum `D`-eigenvalue `sInf (dEigenvalueSet A D)` of `(A, D)`. -/
noncomputable def minDEigenvalue (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (dEigenvalueSet A D)

theorem minDEigenvalue_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    minDEigenvalue A D = sInf (dEigenvalueSet A D) := by rfl

@[simp] theorem maxDEigenvalue_one (A : _root_.CubicTensor m n ℝ) :
    maxDEigenvalue A 1 = A.maxZEigenvalue := by
  rw [maxDEigenvalue_def, dEigenvalueSet_one, _root_.CubicTensor.maxZEigenvalue_def]

@[simp] theorem minDEigenvalue_one (A : _root_.CubicTensor m n ℝ) :
    minDEigenvalue A 1 = A.minZEigenvalue := by
  rw [minDEigenvalue_def, dEigenvalueSet_one, _root_.CubicTensor.minZEigenvalue_def]

/-- Congruent cubic tensor `A.allModeMatrixProd (((CFC.sqrt D)⁻¹)ᵀ)` reducing the `D`-eigenproblem
of `(A, D)` to the standard Z-eigenproblem. -/
noncomputable def dTransform (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    _root_.CubicTensor m n ℝ := A.allModeMatrixProd (((CFC.sqrt D)⁻¹)ᵀ)

theorem dTransform_def (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    dTransform A D = A.allModeMatrixProd (((CFC.sqrt D)⁻¹)ᵀ) := by rfl

@[simp, grind =] theorem dTransform_apply (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (idx : Fin m → Fin n) :
    dTransform A D idx =
      ∑ jdx : Fin m → Fin n, A jdx * ∏ k : Fin m, (((CFC.sqrt D)⁻¹)ᵀ) (idx k) (jdx k) := by rfl

/-- `PaperLib.CubicTensor.dTransform` preserves tensor symmetry. -/
theorem IsSymmetric.dTransform {A : _root_.CubicTensor m n ℝ} (hA : A.IsSymmetric)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) : (dTransform A D).IsSymmetric := by
  rw [dTransform_def]
  exact hA.allModeMatrixProd _

/-- By symmetry of `(CFC.sqrt D)⁻¹`, `dTransform A D = A.allModeMatrixProd ((CFC.sqrt D)⁻¹)`. -/
theorem dTransform_eq_allModeMatrixProd_inv (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    dTransform A D = A.allModeMatrixProd ((CFC.sqrt D)⁻¹) := by
  have htr : (CFC.sqrt D)ᵀ = CFC.sqrt D := by
    have hh := (_root_.Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
    rwa [_root_.Matrix.IsHermitian, _root_.Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [dTransform_def, _root_.Matrix.transpose_nonsing_inv, htr]

@[simp] theorem dTransform_one (A : _root_.CubicTensor m n ℝ) : dTransform A 1 = A := by
  rw [dTransform_def, CFC.sqrt_one, inv_one, _root_.Matrix.transpose_one,
    _root_.CubicTensor.allModeMatrixProd_one]

/-- Homogeneous form factorization
`(dTransform A D).homogForm y = A.homogForm ((CFC.sqrt D)⁻¹ *ᵥ y)`. -/
theorem homogForm_dTransform (A : _root_.CubicTensor m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    (dTransform A D).homogForm y = A.homogForm ((CFC.sqrt D)⁻¹ *ᵥ y) := by
  rw [dTransform_def, _root_.CubicTensor.homogForm_allModeMatrixProd,
    _root_.Matrix.transpose_transpose]

/-- Operator factorization `(dTransform A D).vecContract y =
((CFC.sqrt D)⁻¹)ᵀ *ᵥ A.vecContract ((CFC.sqrt D)⁻¹ *ᵥ y)` when `0 < m`. -/
theorem vecContract_dTransform_transpose (hm : 0 < m) (A : _root_.CubicTensor m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (dTransform A D).vecContract y =
      ((CFC.sqrt D)⁻¹)ᵀ *ᵥ A.vecContract ((CFC.sqrt D)⁻¹ *ᵥ y) := by
  rw [dTransform_def, _root_.CubicTensor.vecContract_allModeMatrixProd hm,
    _root_.Matrix.transpose_transpose]

/-- Simplified operator factorization `(dTransform A D).vecContract y =
(CFC.sqrt D)⁻¹ *ᵥ A.vecContract ((CFC.sqrt D)⁻¹ *ᵥ y)` when `0 < m` and `D.PosDef`. -/
theorem vecContract_dTransform (hm : 0 < m) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (A : _root_.CubicTensor m n ℝ) (y : Fin n → ℝ) :
    (dTransform A D).vecContract y =
      (CFC.sqrt D)⁻¹ *ᵥ A.vecContract ((CFC.sqrt D)⁻¹ *ᵥ y) := by
  rw [vecContract_dTransform_transpose hm, PaperLib.Matrix.PosDef.transpose_inv_cfcSqrt hD]

/-- Exact bijection between `D`-eigenpairs of `(A, D)` and Z-eigenpairs of `dTransform A D` under
`y = CFC.sqrt D *ᵥ x` (`0 < m`, `D.PosDef`). -/
theorem isDEigenpair_iff_isZEigenpair_dTransform (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ) (lam : ℝ)
    (x : Fin n → ℝ) :
    IsDEigenpair A D lam x ↔ (dTransform A D).IsZEigenpair lam (CFC.sqrt D *ᵥ x) := by
  have hinv_mulVec (z : Fin n → ℝ) : (CFC.sqrt D)⁻¹ *ᵥ (CFC.sqrt D *ᵥ z) = z := by
    rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD,
      _root_.Matrix.one_mulVec]
  rw [isDEigenpair_iff, _root_.CubicTensor.isZEigenpair_iff, ← mem_dUnitSphere_iff,
    ← _root_.CubicTensor.mem_l2UnitSphere_iff, cfcSqrt_mulVec_mem_l2UnitSphere_iff hD.posSemidef,
    vecContract_dTransform hm hD, hinv_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc (CFC.sqrt D)⁻¹ *ᵥ A.vecContract x
        = (CFC.sqrt D)⁻¹ *ᵥ (lam • ((CFC.sqrt D * CFC.sqrt D) *ᵥ x)) := by
            rw [h, PaperLib.Matrix.PosDef.cfcSqrt_mul_self hD]
      _ = lam • (((CFC.sqrt D)⁻¹ * CFC.sqrt D) *ᵥ (CFC.sqrt D *ᵥ x)) := by
            rw [_root_.Matrix.mulVec_smul, ← _root_.Matrix.mulVec_mulVec,
              _root_.Matrix.mulVec_mulVec]
      _ = lam • (CFC.sqrt D *ᵥ x) := by
            rw [PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD, _root_.Matrix.one_mulVec]
  · calc A.vecContract x
        = CFC.sqrt D *ᵥ ((CFC.sqrt D)⁻¹ *ᵥ A.vecContract x) := by
            rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.cfcSqrt_mul_inv_cfcSqrt hD,
              _root_.Matrix.one_mulVec]
      _ = CFC.sqrt D *ᵥ (lam • (CFC.sqrt D *ᵥ x)) := by rw [h]
      _ = lam • (D *ᵥ x) := by
            rw [_root_.Matrix.mulVec_smul, _root_.Matrix.mulVec_mulVec,
              PaperLib.Matrix.PosDef.cfcSqrt_mul_self hD]

/-- Inverse bijection between Z-eigenpairs of `dTransform A D` and `D`-eigenpairs of `(A, D)` under
`x = (CFC.sqrt D)⁻¹ *ᵥ y` (`0 < m`, `D.PosDef`). -/
theorem isZEigenpair_dTransform_iff_isDEigenpair (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ) (lam : ℝ)
    (y : Fin n → ℝ) :
    (dTransform A D).IsZEigenpair lam y ↔ IsDEigenpair A D lam ((CFC.sqrt D)⁻¹ *ᵥ y) := by
  rw [isDEigenpair_iff_isZEigenpair_dTransform hm hD,
    _root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.cfcSqrt_mul_inv_cfcSqrt hD,
    _root_.Matrix.one_mulVec]

/-- Equivalence of `D`-eigenvalues of `(A, D)` and Z-eigenvalues of `dTransform A D`
(`0 < m`, `D.PosDef`). -/
theorem isDEigenvalue_iff_isZEigenvalue_dTransform (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ)
    (lam : ℝ) :
    IsDEigenvalue A D lam ↔ (dTransform A D).IsZEigenvalue lam := by
  rw [isDEigenvalue_iff, _root_.CubicTensor.isZEigenvalue_iff]
  exact
    ⟨fun ⟨x, hx⟩ ↦ ⟨CFC.sqrt D *ᵥ x,
      (isDEigenpair_iff_isZEigenpair_dTransform hm hD A lam x).mp hx⟩,
     fun ⟨y, hy⟩ ↦
       ⟨(CFC.sqrt D)⁻¹ *ᵥ y, (isZEigenpair_dTransform_iff_isDEigenpair hm hD A lam y).mp hy⟩⟩

/-- Exact spectral equality `dEigenvalueSet A D = (dTransform A D).zEigenvalueSet` (`0 < m`,
`D.PosDef`). -/
theorem dEigenvalueSet_eq_zEigenvalueSet_dTransform (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ) :
    dEigenvalueSet A D = (dTransform A D).zEigenvalueSet := by
  ext lam
  rw [mem_dEigenvalueSet_iff, _root_.CubicTensor.mem_zEigenvalueSet_iff]
  exact isDEigenvalue_iff_isZEigenvalue_dTransform hm hD A lam

/-- Equality `maxDEigenvalue A D = (dTransform A D).maxZEigenvalue` (`0 < m`, `D.PosDef`). -/
theorem maxDEigenvalue_eq_maxZEigenvalue_dTransform (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ) :
    maxDEigenvalue A D = (dTransform A D).maxZEigenvalue := by
  rw [maxDEigenvalue_def, dEigenvalueSet_eq_zEigenvalueSet_dTransform hm hD,
    _root_.CubicTensor.maxZEigenvalue_def]

/-- Equality `minDEigenvalue A D = (dTransform A D).minZEigenvalue` (`0 < m`, `D.PosDef`). -/
theorem minDEigenvalue_eq_minZEigenvalue_dTransform (hm : 0 < m)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (A : _root_.CubicTensor m n ℝ) :
    minDEigenvalue A D = (dTransform A D).minZEigenvalue := by
  rw [minDEigenvalue_def, dEigenvalueSet_eq_zEigenvalueSet_dTransform hm hD,
    _root_.CubicTensor.minZEigenvalue_def]

/-- Compactness of `A.zEigenvalueSet` when `0 < m`. -/
theorem isCompact_zEigenvalueSet (hm : 0 < m) (A : _root_.CubicTensor m n ℝ) :
    IsCompact A.zEigenvalueSet := by
  let E : Set (ℝ × (Fin n → ℝ)) := {p | p.2 ⬝ᵥ p.2 = 1 ∧ A.vecContract p.2 = p.1 • p.2}
  have hcont_form : Continuous A.homogForm := by
    change Continuous fun x : Fin n → ℝ ↦ ∑ idx : Fin m → Fin n, A idx * ∏ k : Fin m, x (idx k)
    fun_prop
  have hcont_vc : Continuous A.vecContract := by
    refine continuous_pi fun i ↦ ?_
    have hflt (x : Fin n → ℝ) : A.vecContract x i =
        ∑ idx ∈ Finset.univ.filter (fun idx : Fin m → Fin n ↦ idx ⟨0, hm⟩ = i),
          A idx * ∏ k ∈ Finset.univ.erase ⟨0, hm⟩, x (idx k) := by
      rw [_root_.CubicTensor.vecContract_apply_of_pos hm, ← Finset.sum_filter]
    simp_rw [hflt]
    fun_prop
  have hcont_dot : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ p.2 ⬝ᵥ p.2) := by
    change Continuous fun p : ℝ × (Fin n → ℝ) ↦ ∑ i : Fin n, p.2 i * p.2 i
    fun_prop
  have hclosed : IsClosed E :=
    (isClosed_eq hcont_dot continuous_const).inter
      (isClosed_eq (hcont_vc.comp continuous_snd) (continuous_fst.smul continuous_snd))
  have hK : IsCompact ((A.homogForm '' _root_.CubicTensor.l2UnitSphere n) ×ˢ
      _root_.CubicTensor.l2UnitSphere n) :=
    ((_root_.CubicTensor.isCompact_l2UnitSphere n).image hcont_form).prod
      (_root_.CubicTensor.isCompact_l2UnitSphere n)
  have hsub : E ⊆ (A.homogForm '' _root_.CubicTensor.l2UnitSphere n) ×ˢ
      _root_.CubicTensor.l2UnitSphere n := by
    rintro ⟨lam, x⟩ hx
    have hpair : A.IsZEigenpair lam x := hx
    exact ⟨⟨x, hpair.mem_l2UnitSphere, hpair.homogForm_eq hm⟩, hpair.mem_l2UnitSphere⟩
  have himg : A.zEigenvalueSet = Prod.fst '' E := by
    ext lam; exact ⟨fun ⟨x, hx⟩ ↦ ⟨(lam, x), hx, rfl⟩, fun ⟨⟨_, x⟩, hx, rfl⟩ ↦ ⟨x, hx⟩⟩
  rw [himg]
  exact (hK.of_isClosed_subset hclosed hsub).image continuous_fst

/-- Compactness of `dEigenvalueSet A D` when `0 < m` and `D.PosDef`. -/
theorem isCompact_dEigenvalueSet (hm : 0 < m) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (A : _root_.CubicTensor m n ℝ) : IsCompact (dEigenvalueSet A D) := by
  rw [dEigenvalueSet_eq_zEigenvalueSet_dTransform hm hD]
  exact isCompact_zEigenvalueSet hm (dTransform A D)

/-- Nonemptiness of `dEigenvalueSet A D` for symmetric tensors of order `m ≥ 1`, `0 < n`, and
`D.PosDef`. -/
theorem dEigenvalueSet_nonempty (hm : 1 ≤ m) (hn : 0 < n) {A : _root_.CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    (dEigenvalueSet A D).Nonempty := by
  rw [dEigenvalueSet_eq_zEigenvalueSet_dTransform hm hD]
  exact _root_.CubicTensor.zEigenvalueSet_nonempty_pos hm hn (IsSymmetric.dTransform hA D)

/-- `maxDEigenvalue A D` belongs to `dEigenvalueSet A D` for symmetric tensors of order `m ≥ 1`,
`0 < n`, and `D.PosDef`. -/
theorem maxDEigenvalue_mem_dEigenvalueSet (hm : 1 ≤ m) (hn : 0 < n) {A : _root_.CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    maxDEigenvalue A D ∈ dEigenvalueSet A D := by
  rw [maxDEigenvalue_eq_maxZEigenvalue_dTransform hm hD,
    dEigenvalueSet_eq_zEigenvalueSet_dTransform hm hD]
  exact _root_.CubicTensor.maxZEigenvalue_mem_zEigenvalueSet_pos hm hn
    (IsSymmetric.dTransform hA D)

/-- Variational supremum formula `maxDEigenvalue A D = sSup (A.homogForm '' dUnitSphere D)` for
symmetric tensors of order `m ≥ 1`, `0 < n`, and `D.PosDef`. -/
theorem maxDEigenvalue_eq_sSup_dUnitSphere (hm : 1 ≤ m) (hn : 0 < n) {A : _root_.CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    maxDEigenvalue A D = sSup (A.homogForm '' dUnitSphere D) := by
  rw [maxDEigenvalue_eq_maxZEigenvalue_dTransform hm hD,
    _root_.CubicTensor.maxZEigenvalue_eq_sSup_l2UnitSphere_pos hm hn (IsSymmetric.dTransform hA D)]
  congr 1; rw [← image_inv_cfcSqrt_l2UnitSphere hD, ← Set.image_comp]
  exact Set.image_congr fun y _ ↦ homogForm_dTransform A D y

/-- Existence of a maximum `D`-eigenpair `x ∈ dUnitSphere D` attaining `maxDEigenvalue A D` for
symmetric tensors of order `m ≥ 1`, `0 < n`, and `D.PosDef`. -/
theorem exists_max_isDEigenpair (hm : 1 ≤ m) (hn : 0 < n) {A : _root_.CubicTensor m n ℝ}
    (hA : A.IsSymmetric) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) :
    ∃ x ∈ dUnitSphere D, IsDEigenpair A D (maxDEigenvalue A D) x ∧
      ∀ y ∈ dUnitSphere D, A.homogForm y ≤ A.homogForm x := by
  obtain ⟨x, hx⟩ :=
    (isDEigenvalue_iff ..).mp
      ((mem_dEigenvalueSet_iff ..).mp (maxDEigenvalue_mem_dEigenvalueSet hm hn hA hD))
  refine ⟨x, hx.mem_dUnitSphere, hx, fun y hy ↦ ?_⟩
  rw [hx.homogForm_eq hm, maxDEigenvalue_eq_maxZEigenvalue_dTransform hm hD]
  have hy' : CFC.sqrt D *ᵥ y ∈ _root_.CubicTensor.l2UnitSphere n :=
    (cfcSqrt_mulVec_mem_l2UnitSphere_iff hD.posSemidef).mpr hy
  have hform : (dTransform A D).homogForm (CFC.sqrt D *ᵥ y) = A.homogForm y := by
    rw [homogForm_dTransform, _root_.Matrix.mulVec_mulVec,
      PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD, _root_.Matrix.one_mulVec]
  rw [← hform]
  exact _root_.CubicTensor.homogForm_le_maxZEigenvalue_of_mem_l2UnitSphere_pos hm hn
    (IsSymmetric.dTransform hA D) hy'

/-- Homogeneous degree-`m` ellipsoidal upper bound
`A.homogForm x ≤ maxDEigenvalue A D * (x ⬝ᵥ (D *ᵥ x)) ^ (m / 2)` for symmetric tensors of even
order `m ≥ 2`, `0 < n`, and `D.PosDef`. -/
theorem homogForm_le_maxDEigenvalue_mul_dotProduct_mulVec_pow (hm_even : Even m) (hm : 2 ≤ m)
    (hn : 0 < n) {A : _root_.CubicTensor m n ℝ} (hA : A.IsSymmetric)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (x : Fin n → ℝ) :
    A.homogForm x ≤ maxDEigenvalue A D * (x ⬝ᵥ (D *ᵥ x)) ^ (m / 2) := by
  have hform : A.homogForm x = (dTransform A D).homogForm (CFC.sqrt D *ᵥ x) := by
    rw [homogForm_dTransform, _root_.Matrix.mulVec_mulVec,
      PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD, _root_.Matrix.one_mulVec]
  have hdot : (CFC.sqrt D *ᵥ x) ⬝ᵥ (CFC.sqrt D *ᵥ x) = x ⬝ᵥ (D *ᵥ x) := by
    rw [← Tensor1M.norm_e2_sq, PaperLib.Matrix.norm_e2_cfcSqrt_mulVec hD.posSemidef,
      _root_.Matrix.ellipsoidNorm_sq hD.posSemidef]
  rw [hform, maxDEigenvalue_eq_maxZEigenvalue_dTransform (by omega) hD, ← hdot]
  exact _root_.CubicTensor.homogForm_le_maxZEigenvalue_mul_dotProduct_pow hm_even hm hn
    (IsSymmetric.dTransform hA D) _

end DEigenvalue

end PaperLib.CubicTensor

/-! ### Section 3: Induced `(2, D)`-norm and doubly-ellipsoidal norm on `Tensor1M` -/

namespace PaperLib.TensorNorm

namespace Tensor1M

section L2DNorm

variable {d m n : ℕ}

/-- Covariant congruent transform `B.allModeCovProd (((CFC.sqrt D)⁻¹)ᵀ)` of a real `(1, m)`-tensor
`B` with respect to `D`. -/
noncomputable def dCovTransform (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    Tensor1M d m n ℝ := B.allModeCovProd (((CFC.sqrt D)⁻¹)ᵀ)

theorem dCovTransform_def (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    B.dCovTransform D = B.allModeCovProd (((CFC.sqrt D)⁻¹)ᵀ) := by rfl

theorem dCovTransform_slice (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (i : Fin d) : B.dCovTransform D i = PaperLib.CubicTensor.dTransform (B i) D := by
  rw [dCovTransform_def, allModeCovProd_slice, PaperLib.CubicTensor.dTransform_def]

@[simp, grind =] theorem dCovTransform_apply (B : Tensor1M d m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (i : Fin d) (idx : Fin m → Fin n) :
    B.dCovTransform D i idx =
      ∑ jdx : Fin m → Fin n, B i jdx * ∏ k : Fin m, (((CFC.sqrt D)⁻¹)ᵀ) (idx k) (jdx k) := by
  rw [dCovTransform_def, allModeCovProd_apply]

@[simp] theorem dCovTransform_one (B : Tensor1M d m n ℝ) : B.dCovTransform 1 = B := by
  rw [dCovTransform_def, CFC.sqrt_one, inv_one, _root_.Matrix.transpose_one, allModeCovProd_one]

/-- `Tensor1M.dCovTransform` preserves covariant symmetry. -/
theorem IsCovSymmetric.dCovTransform {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) : (B.dCovTransform D).IsCovSymmetric := by
  rw [dCovTransform_def]
  exact hB.allModeCovProd _

/-- Vector contraction `(B.dCovTransform D).contractVec y =
B.contractVec ((CFC.sqrt D)⁻¹ *ᵥ y)`. -/
theorem contractVec_dCovTransform (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ)
    (y : Fin n → ℝ) :
    (B.dCovTransform D).contractVec y = B.contractVec ((CFC.sqrt D)⁻¹ *ᵥ y) := by
  rw [dCovTransform_def, contractVec_allModeCovProd, _root_.Matrix.transpose_transpose]

/-- Matrix contraction `(B.dCovTransform D).contractMat y =
B.contractMat ((CFC.sqrt D)⁻¹ *ᵥ y) * (CFC.sqrt D)⁻¹` when `0 < m`. -/
theorem contractMat_dCovTransform (hm : 0 < m) (B : Tensor1M d m n ℝ)
    (D : _root_.Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (B.dCovTransform D).contractMat y =
      B.contractMat ((CFC.sqrt D)⁻¹ *ᵥ y) * (CFC.sqrt D)⁻¹ := by
  rw [dCovTransform_def, contractMat_allModeCovProd hm, _root_.Matrix.transpose_transpose]

/-- Induced `(2, D)`-norm `(B.dCovTransform D).l2Norm` of a real `(1, m)`-tensor `B`. -/
noncomputable def l2DNorm (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (B.dCovTransform D).l2Norm

theorem l2DNorm_def (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    B.l2DNorm D = (B.dCovTransform D).l2Norm := by rfl

/-- `Tensor1M.l2DNorm` is always nonnegative. -/
theorem l2DNorm_nonneg (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ B.l2DNorm D := by
  rw [l2DNorm_def]; exact l2Norm_nonneg _

@[simp] theorem l2DNorm_one (B : Tensor1M d m n ℝ) : B.l2DNorm 1 = B.l2Norm := by
  rw [l2DNorm_def, dCovTransform_one]

@[simp] theorem l2DNorm_zero_left (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (0 : Tensor1M d m n ℝ).l2DNorm D = 0 := by
  have h0 : (0 : Tensor1M d m n ℝ).dCovTransform D = 0 := by ext i idx; simp [dCovTransform_apply]
  rw [l2DNorm_def, h0, l2Norm_zero]

/-- Triangle inequality for `Tensor1M.l2DNorm`. -/
theorem l2DNorm_add_le (B C : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (B + C).l2DNorm D ≤ B.l2DNorm D + C.l2DNorm D := by
  have hadd : (B + C).dCovTransform D = B.dCovTransform D + C.dCovTransform D := by
    ext i idx; simp [dCovTransform_apply, add_mul, Finset.sum_add_distrib]
  rw [l2DNorm_def, l2DNorm_def, l2DNorm_def, hadd]; exact l2Norm_add_le _ _

/-- Positive homogeneity of `Tensor1M.l2DNorm` under real scalar multiplication. -/
theorem l2DNorm_smul (c : ℝ) (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (c • B).l2DNorm D = ‖c‖ * B.l2DNorm D := by
  have hsmul : (c • B).dCovTransform D = c • B.dCovTransform D := by
    ext i idx; simp [dCovTransform_apply, mul_assoc, ← Finset.mul_sum]
  rw [l2DNorm_def, hsmul, l2Norm_smul, ← l2DNorm_def]

@[simp] theorem l2DNorm_neg (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (-B).l2DNorm D = B.l2DNorm D := by simpa using l2DNorm_smul (-1 : ℝ) B D

/-- Coordinate-bridge identity
`B.l2DNorm D = B.inducedNorm (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD)` for `D.PosDef`. -/
theorem l2DNorm_eq_inducedNorm {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (B : Tensor1M d m n ℝ) :
    B.l2DNorm D = B.inducedNorm (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) := by
  rw [l2DNorm_def, l2Norm_eq_sSup, inducedNorm_eq_sSup]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, contractVec_dCovTransform,
    PaperLib.Matrix.norm_ellipsoidLinearEquiv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(CFC.sqrt D)⁻¹ *ᵥ y, by rwa [PaperLib.Matrix.ellipsoidNorm_inv_cfcSqrt_mulVec hD], rfl⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨CFC.sqrt D *ᵥ x, ?_, ?_⟩
    · rwa [PaperLib.Matrix.norm_e2_cfcSqrt_mulVec hD.posSemidef]
    · rw [_root_.Matrix.mulVec_mulVec, PaperLib.Matrix.PosDef.inv_cfcSqrt_mul_cfcSqrt hD,
        _root_.Matrix.one_mulVec]

/-- Unit-ball supremum characterization `B.l2DNorm D =
sSup {‖e2 d (B.contractVec x)‖ | D.ellipsoidNorm x ≤ 1}` for `D.PosDef`. -/
theorem l2DNorm_eq_sSup {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (B : Tensor1M d m n ℝ) :
    B.l2DNorm D =
      sSup { ‖e2 d (B.contractVec x)‖ | (x : Fin n → ℝ) (_ : D.ellipsoidNorm x ≤ 1) } := by
  rw [l2DNorm_eq_inducedNorm hD, inducedNorm_eq_sSup]
  simp_rw [PaperLib.Matrix.norm_ellipsoidLinearEquiv]

/-- Bridge between `B.l2DNorm D` and `B.inducedNorm` when `Fin n → ℝ` is equipped with
`D.toNormedAddCommGroup hD`. -/
theorem l2DNorm_eq_inducedNorm_toNormedAddCommGroup {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (B : Tensor1M d m n ℝ) :
    let instNorm : NormedAddCommGroup (Fin n → ℝ) := D.toNormedAddCommGroup hD
    let instSpace : @NormedSpace ℝ (Fin n → ℝ) _ instNorm.toSeminormedAddCommGroup :=
      @InnerProductSpace.toNormedSpace ℝ (Fin n → ℝ) _
        (D.toSeminormedAddCommGroup hD.posSemidef) (D.toInnerProductSpace hD.posSemidef)
    B.l2DNorm D = @Tensor1M.inducedNorm d m n (EuclideanSpace ℝ (Fin d)) (Fin n → ℝ)
      _ _ instNorm instSpace (e2 d) (LinearEquiv.refl ℝ (Fin n → ℝ)) B := by
  intro instNorm instSpace
  rw [l2DNorm_eq_sSup hD,
    @inducedNorm_eq_sSup d m n (EuclideanSpace ℝ (Fin d)) (Fin n → ℝ) _ _ instNorm instSpace
      (e2 d) (LinearEquiv.refl ℝ (Fin n → ℝ)) B]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, LinearEquiv.refl_apply,
    PaperLib.Matrix.norm_toNormedAddCommGroup hD]

/-- Sharp homogeneous bound `‖e2 d (B.contractVec x)‖ ≤ B.l2DNorm D * (D.ellipsoidNorm x) ^ m`
for `D.PosDef`. -/
theorem norm_contractVec_le_l2DNorm {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    ‖e2 d (B.contractVec x)‖ ≤ B.l2DNorm D * (D.ellipsoidNorm x) ^ m := by
  rw [l2DNorm_eq_inducedNorm hD, ← PaperLib.Matrix.norm_ellipsoidLinearEquiv hD x]
  exact norm_contractVec_le_inducedNorm (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) B x

/-- Ellipsoidal unit-ball bound: if `D.ellipsoidNorm x ≤ 1`, then
`‖e2 d (B.contractVec x)‖ ≤ B.l2DNorm D` (`D.PosDef`). -/
theorem norm_contractVec_le_l2DNorm_of_ellipsoidNorm_le_one {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (B : Tensor1M d m n ℝ) {x : Fin n → ℝ} (hx : D.ellipsoidNorm x ≤ 1) :
    ‖e2 d (B.contractVec x)‖ ≤ B.l2DNorm D := by
  rw [l2DNorm_eq_inducedNorm hD]
  refine norm_contractVec_le_inducedNorm_of_norm_le_one (e2 d)
    (PaperLib.Matrix.ellipsoidLinearEquiv hD) B ?_
  rwa [PaperLib.Matrix.norm_ellipsoidLinearEquiv]

/-- Upper bound on `B.l2DNorm D` from a homogeneous bound
`‖e2 d (B.contractVec x)‖ ≤ C * (D.ellipsoidNorm x) ^ m` (`D.PosDef`). -/
theorem l2DNorm_le_of_bound {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (B : Tensor1M d m n ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hB : ∀ x : Fin n → ℝ, ‖e2 d (B.contractVec x)‖ ≤ C * (D.ellipsoidNorm x) ^ m) :
    B.l2DNorm D ≤ C := by
  rw [l2DNorm_eq_inducedNorm hD]
  refine inducedNorm_le_of_bound (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) B hC fun x ↦ ?_
  rw [PaperLib.Matrix.norm_ellipsoidLinearEquiv]; exact hB x

/-- Upper bound on `B.l2DNorm D` from a uniform bound on `{x | D.ellipsoidNorm x ≤ 1}`
(`D.PosDef`). -/
theorem l2DNorm_le_of_unit_bound {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef)
    (B : Tensor1M d m n ℝ) {C : ℝ}
    (hB : ∀ x : Fin n → ℝ, D.ellipsoidNorm x ≤ 1 → ‖e2 d (B.contractVec x)‖ ≤ C) :
    B.l2DNorm D ≤ C := by
  rw [l2DNorm_eq_inducedNorm hD]
  refine inducedNorm_le_of_unit_bound (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) B
    fun x hx ↦ ?_
  rw [PaperLib.Matrix.norm_ellipsoidLinearEquiv] at hx; exact hB x hx

/-- Ellipsoidal unit-sphere attainment: when `0 < n` and `D.PosDef`, there exists
`x ∈ PaperLib.CubicTensor.dUnitSphere D` attaining `‖e2 d (B.contractVec x)‖ = B.l2DNorm D`. -/
theorem exists_mem_dUnitSphere_l2DNorm (hn : 0 < n) {D : _root_.Matrix (Fin n) (Fin n) ℝ}
    (hD : D.PosDef) (B : Tensor1M d m n ℝ) :
    ∃ x ∈ PaperLib.CubicTensor.dUnitSphere D, ‖e2 d (B.contractVec x)‖ = B.l2DNorm D := by
  cases m with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := PaperLib.CubicTensor.nonempty_dUnitSphere hn hD
    have hconst (x : Fin n → ℝ) : B.contractVec x = B.contractVec x₀ := by
      funext i
      simp only [contractVec_apply, _root_.CubicTensor.homogForm_def, Finset.univ_eq_empty,
        Finset.prod_empty, mul_one]
    refine ⟨x₀, hx₀, le_antisymm ?_ ?_⟩
    · exact norm_contractVec_le_l2DNorm_of_ellipsoidNorm_le_one hD B
        ((PaperLib.CubicTensor.ellipsoidNorm_eq_one_iff_mem_dUnitSphere D x₀).mpr hx₀).le
    · refine l2DNorm_le_of_unit_bound hD B fun x _ ↦ ?_; rw [hconst x]
  | succ k =>
    obtain ⟨x, hx1, hx⟩ := exists_coord_norm_eq_one_inducedNorm (e2 d)
      (PaperLib.Matrix.ellipsoidLinearEquiv hD) B (Nat.succ_pos k) hn
    rw [PaperLib.Matrix.norm_ellipsoidLinearEquiv,
      PaperLib.CubicTensor.ellipsoidNorm_eq_one_iff_mem_dUnitSphere] at hx1
    exact ⟨x, hx1, hx.trans (l2DNorm_eq_inducedNorm hD B).symm⟩

/-- Definiteness of `Tensor1M.l2DNorm` under covariant symmetry and `D.PosDef`:
`B.l2DNorm D = 0 ↔ B = 0`. -/
theorem l2DNorm_eq_zero_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) : B.l2DNorm D = 0 ↔ B = 0 := by
  rw [l2DNorm_eq_inducedNorm hD]
  exact inducedNorm_eq_zero_iff (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) hB

/-- Positivity of `Tensor1M.l2DNorm` on nonzero covariantly symmetric tensors when `D.PosDef`. -/
theorem l2DNorm_pos_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) : 0 < B.l2DNorm D ↔ B ≠ 0 := by
  rw [l2DNorm_eq_inducedNorm hD]
  exact inducedNorm_pos_iff (e2 d) (PaperLib.Matrix.ellipsoidLinearEquiv hD) hB

end L2DNorm

section SpectralAndDoublyEllipsoidal

variable {d m n : ℕ}

/-- All-mode covariant congruence commutes with `Tensor1M.symmSquare`:
`(B.symmSquare).allModeMatrixProd M = (B.allModeCovProd M).symmSquare`. -/
theorem allModeMatrixProd_symmSquare (B : Tensor1M d m n ℝ)
    (M : _root_.Matrix (Fin n) (Fin n) ℝ) :
    (B.symmSquare).allModeMatrixProd M = (B.allModeCovProd M).symmSquare := by
  have hsymm :
      ((B.symmSquare).allModeMatrixProd M - (B.allModeCovProd M).symmSquare).IsSymmetric :=
    _root_.CubicTensor.isSymmetric_sub ((B.isSymmetric_symmSquare).allModeMatrixProd M)
      (B.allModeCovProd M).isSymmetric_symmSquare
  refine sub_eq_zero.mp
    (PaperLib.CubicTensor.IsSymmetric.eq_zero_of_forall_homogForm_eq_zero hsymm fun x ↦ ?_)
  rw [_root_.CubicTensor.homogForm_sub, _root_.CubicTensor.homogForm_allModeMatrixProd,
    homogForm_symmSquare_eq_norm_sq, homogForm_symmSquare_eq_norm_sq, contractVec_allModeCovProd,
    sub_self]

/-- Tensor-square compatibility
`PaperLib.CubicTensor.dTransform B.symmSquare D = (B.dCovTransform D).symmSquare`. -/
theorem dTransform_symmSquare (B : Tensor1M d m n ℝ) (D : _root_.Matrix (Fin n) (Fin n) ℝ) :
    PaperLib.CubicTensor.dTransform B.symmSquare D = (B.dCovTransform D).symmSquare := by
  rw [PaperLib.CubicTensor.dTransform_def, dCovTransform_def]
  exact allModeMatrixProd_symmSquare B (((CFC.sqrt D)⁻¹)ᵀ)

/-- Partial-symmetry contraction for `(2, D)`-power iteration: when `0 < m` and `B.IsCovSymmetric`,
`(PaperLib.CubicTensor.dTransform B.symmSquare D).vecContract y` equals
`((CFC.sqrt D)⁻¹)ᵀ *ᵥ ((B.contractMat ((CFC.sqrt D)⁻¹ *ᵥ y))ᵀ *ᵥ
B.contractVec ((CFC.sqrt D)⁻¹ *ᵥ y))`. -/
theorem vecContract_dTransform_symmSquare_transpose (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) (D : _root_.Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (PaperLib.CubicTensor.dTransform B.symmSquare D).vecContract y =
      ((CFC.sqrt D)⁻¹)ᵀ *ᵥ
        ((B.contractMat ((CFC.sqrt D)⁻¹ *ᵥ y))ᵀ *ᵥ B.contractVec ((CFC.sqrt D)⁻¹ *ᵥ y)) := by
  rw [PaperLib.CubicTensor.vecContract_dTransform_transpose (by omega : 0 < 2 * m),
    vecContract_symmSquare hm hB]

/-- Simplified partial-symmetry contraction for `(2, D)`-power iteration (`0 < m`, `D.PosDef`,
`B.IsCovSymmetric`). -/
theorem vecContract_dTransform_symmSquare (hm : 0 < m) {B : Tensor1M d m n ℝ}
    (hB : B.IsCovSymmetric) {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (y : Fin n → ℝ) :
    (PaperLib.CubicTensor.dTransform B.symmSquare D).vecContract y =
      (CFC.sqrt D)⁻¹ *ᵥ
        ((B.contractMat ((CFC.sqrt D)⁻¹ *ᵥ y))ᵀ *ᵥ B.contractVec ((CFC.sqrt D)⁻¹ *ᵥ y)) := by
  rw [vecContract_dTransform_symmSquare_transpose hm hB,
    PaperLib.Matrix.PosDef.transpose_inv_cfcSqrt hD]

/-- Spectral characterization of the squared `(2, D)`-norm:
`(B.l2DNorm D) ^ 2 = PaperLib.CubicTensor.maxDEigenvalue B.symmSquare D` when `0 < m`, `0 < n`,
and `D.PosDef`. -/
theorem l2DNorm_sq_eq_maxDEigenvalue (hm : 0 < m) (hn : 0 < n)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (B : Tensor1M d m n ℝ) :
    (B.l2DNorm D) ^ 2 = PaperLib.CubicTensor.maxDEigenvalue B.symmSquare D := by
  rw [l2DNorm_def, l2Norm_sq_eq_maxZEigenvalue hm hn, ← dTransform_symmSquare,
    PaperLib.CubicTensor.maxDEigenvalue_eq_maxZEigenvalue_dTransform (by omega : 0 < 2 * m) hD]

/-- Spectral characterization
`B.l2DNorm D = Real.sqrt (PaperLib.CubicTensor.maxDEigenvalue B.symmSquare D)` when `0 < m`,
`0 < n`, and `D.PosDef`. -/
theorem l2DNorm_eq_sqrt_maxDEigenvalue (hm : 0 < m) (hn : 0 < n)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (B : Tensor1M d m n ℝ) :
    B.l2DNorm D = Real.sqrt (PaperLib.CubicTensor.maxDEigenvalue B.symmSquare D) := by
  rw [← l2DNorm_sq_eq_maxDEigenvalue hm hn hD B, Real.sqrt_sq (l2DNorm_nonneg B D)]

/-- Congruent Z-eigenvalue formula
`B.l2DNorm D = Real.sqrt ((PaperLib.CubicTensor.dTransform B.symmSquare D).maxZEigenvalue)` when
`0 < m`, `0 < n`, and `D.PosDef`. -/
theorem l2DNorm_eq_sqrt_maxZEigenvalue_dTransform (hm : 0 < m) (hn : 0 < n)
    {D : _root_.Matrix (Fin n) (Fin n) ℝ} (hD : D.PosDef) (B : Tensor1M d m n ℝ) :
    B.l2DNorm D = Real.sqrt ((PaperLib.CubicTensor.dTransform B.symmSquare D).maxZEigenvalue) := by
  rw [l2DNorm_eq_sqrt_maxDEigenvalue hm hn hD,
    PaperLib.CubicTensor.maxDEigenvalue_eq_maxZEigenvalue_dTransform (by omega : 0 < 2 * m) hD]

/-- Doubly-ellipsoidal induced operator norm `(B.postMulMatrix (CFC.sqrt DA)).l2DNorm DB`
measuring `sup_{DB.ellipsoidNorm x ≤ 1} DA.ellipsoidNorm (B.contractVec x)`. -/
noncomputable def ellipsoidInducedNorm (B : Tensor1M d m n ℝ) (DA : _root_.Matrix (Fin d) (Fin d) ℝ)
    (DB : _root_.Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (B.postMulMatrix (CFC.sqrt DA)).l2DNorm DB

theorem ellipsoidInducedNorm_def (B : Tensor1M d m n ℝ) (DA : _root_.Matrix (Fin d) (Fin d) ℝ)
    (DB : _root_.Matrix (Fin n) (Fin n) ℝ) :
    B.ellipsoidInducedNorm DA DB = (B.postMulMatrix (CFC.sqrt DA)).l2DNorm DB := by rfl

/-- `Tensor1M.ellipsoidInducedNorm` is always nonnegative. -/
theorem ellipsoidInducedNorm_nonneg (B : Tensor1M d m n ℝ) (DA : _root_.Matrix (Fin d) (Fin d) ℝ)
    (DB : _root_.Matrix (Fin n) (Fin n) ℝ) : 0 ≤ B.ellipsoidInducedNorm DA DB := by
  rw [ellipsoidInducedNorm_def]; exact l2DNorm_nonneg _ _

@[simp] theorem ellipsoidInducedNorm_one_left (B : Tensor1M d m n ℝ)
    (DB : _root_.Matrix (Fin n) (Fin n) ℝ) : B.ellipsoidInducedNorm 1 DB = B.l2DNorm DB := by
  rw [ellipsoidInducedNorm_def, CFC.sqrt_one, postMulMatrix_one]

/-- Coordinate-bridge identity `B.ellipsoidInducedNorm DA DB =
B.inducedNorm (PaperLib.Matrix.ellipsoidLinearEquiv hDA)
(PaperLib.Matrix.ellipsoidLinearEquiv hDB)` when `DA.PosDef` and `DB.PosDef`. -/
theorem ellipsoidInducedNorm_eq_inducedNorm {DA : _root_.Matrix (Fin d) (Fin d) ℝ}
    {DB : _root_.Matrix (Fin n) (Fin n) ℝ} (hDA : DA.PosDef) (hDB : DB.PosDef)
    (B : Tensor1M d m n ℝ) :
    B.ellipsoidInducedNorm DA DB =
      B.inducedNorm (PaperLib.Matrix.ellipsoidLinearEquiv hDA)
        (PaperLib.Matrix.ellipsoidLinearEquiv hDB) := by
  rw [ellipsoidInducedNorm_def, l2DNorm_eq_sSup hDB, inducedNorm_eq_sSup]
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, contractVec_postMulMatrix,
    PaperLib.Matrix.norm_e2_cfcSqrt_mulVec hDA.posSemidef,
    PaperLib.Matrix.norm_ellipsoidLinearEquiv]

/-- Supremum characterization `B.ellipsoidInducedNorm DA DB =
sSup {DA.ellipsoidNorm (B.contractVec x) | DB.ellipsoidNorm x ≤ 1}` when `DA.PosDef` and
`DB.PosDef`. -/
theorem ellipsoidInducedNorm_eq_sSup {DA : _root_.Matrix (Fin d) (Fin d) ℝ}
    {DB : _root_.Matrix (Fin n) (Fin n) ℝ} (hDA : DA.PosDef) (hDB : DB.PosDef)
    (B : Tensor1M d m n ℝ) :
    B.ellipsoidInducedNorm DA DB =
      sSup { DA.ellipsoidNorm (B.contractVec x) | (x : Fin n → ℝ) (_ : DB.ellipsoidNorm x ≤ 1) } :=
  by
  rw [ellipsoidInducedNorm_eq_inducedNorm hDA hDB, inducedNorm_eq_sSup]
  simp_rw [PaperLib.Matrix.norm_ellipsoidLinearEquiv]

/-- Sharp doubly-ellipsoidal contraction bound
`DA.ellipsoidNorm (B.contractVec x) ≤ B.ellipsoidInducedNorm DA DB * (DB.ellipsoidNorm x) ^ m`
when `DA.PosDef` and `DB.PosDef`. -/
theorem ellipsoidNorm_contractVec_le_ellipsoidInducedNorm {DA : _root_.Matrix (Fin d) (Fin d) ℝ}
    {DB : _root_.Matrix (Fin n) (Fin n) ℝ} (hDA : DA.PosDef) (hDB : DB.PosDef)
    (B : Tensor1M d m n ℝ) (x : Fin n → ℝ) :
    DA.ellipsoidNorm (B.contractVec x) ≤
      B.ellipsoidInducedNorm DA DB * (DB.ellipsoidNorm x) ^ m := by
  rw [ellipsoidInducedNorm_eq_inducedNorm hDA hDB,
    ← PaperLib.Matrix.norm_ellipsoidLinearEquiv hDA,
    ← PaperLib.Matrix.norm_ellipsoidLinearEquiv hDB x]
  exact norm_contractVec_le_inducedNorm (PaperLib.Matrix.ellipsoidLinearEquiv hDA)
    (PaperLib.Matrix.ellipsoidLinearEquiv hDB) B x

/-- Definiteness of `Tensor1M.ellipsoidInducedNorm` under covariant symmetry and `DA.PosDef`,
`DB.PosDef`: `B.ellipsoidInducedNorm DA DB = 0 ↔ B = 0`. -/
theorem ellipsoidInducedNorm_eq_zero_iff {B : Tensor1M d m n ℝ} (hB : B.IsCovSymmetric)
    {DA : _root_.Matrix (Fin d) (Fin d) ℝ} {DB : _root_.Matrix (Fin n) (Fin n) ℝ} (hDA : DA.PosDef)
    (hDB : DB.PosDef) : B.ellipsoidInducedNorm DA DB = 0 ↔ B = 0 := by
  rw [ellipsoidInducedNorm_eq_inducedNorm hDA hDB]
  exact inducedNorm_eq_zero_iff (PaperLib.Matrix.ellipsoidLinearEquiv hDA)
    (PaperLib.Matrix.ellipsoidLinearEquiv hDB) hB

end SpectralAndDoublyEllipsoidal

end Tensor1M

end PaperLib.TensorNorm

/-! ### Section 4: Anisotropic `Fin 2` witness -/

namespace PaperLib.Matrix

/-- Anisotropic `2 × 2` symmetric positive definite diagonal matrix `diag(1, 4)` on `Fin 2`. -/
def anisotropicDiagTwo : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.diagonal ![(1 : ℝ), 4]

theorem anisotropicDiagTwo_def : anisotropicDiagTwo = _root_.Matrix.diagonal ![(1 : ℝ), 4] := by
  rfl

@[simp] theorem anisotropicDiagTwo_apply (i j : Fin 2) :
    anisotropicDiagTwo i j = _root_.Matrix.diagonal ![(1 : ℝ), 4] i j := by rfl

/-- `PaperLib.Matrix.anisotropicDiagTwo` is positive definite. -/
theorem posDef_anisotropicDiagTwo : anisotropicDiagTwo.PosDef := by
  rw [anisotropicDiagTwo_def]
  exact _root_.Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

/-- Explicit positive definite square root `CFC.sqrt anisotropicDiagTwo = diag(1, 2)`, proved via
uniqueness of the positive semidefinite square root. -/
theorem cfcSqrt_anisotropicDiagTwo :
    CFC.sqrt anisotropicDiagTwo = _root_.Matrix.diagonal ![(1 : ℝ), 2] := by
  symm
  refine PosSemidef.eq_cfcSqrt_of_mul_self
    (_root_.Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num) ?_
  rw [anisotropicDiagTwo_def, _root_.Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> norm_num

end PaperLib.Matrix

namespace PaperLib.TensorNorm

namespace Tensor1M

section FinTwoExample

/-- `(1, 2)`-tensor on `Fin 2` with single slice `I₂` (`CubicTensor.identity 2 2`). -/
def identitySliceTensor : Tensor1M 1 2 2 ℝ := fun _ ↦ _root_.CubicTensor.identity 2 2

theorem identitySliceTensor_def :
    identitySliceTensor = fun (_ : Fin 1) ↦ _root_.CubicTensor.identity 2 2 := by rfl

@[simp, grind =] theorem identitySliceTensor_apply (i : Fin 1) :
    identitySliceTensor i = _root_.CubicTensor.identity 2 2 := by rfl

/-- `identitySliceTensor` is covariantly symmetric. -/
theorem isCovSymmetric_identitySliceTensor : identitySliceTensor.IsCovSymmetric := by
  rw [isCovSymmetric_iff]
  exact fun _ ↦ (_root_.CubicTensor.isDiagonal_identity 2 2).isSymmetric

private lemma contractVec_identitySliceTensor (x : Fin 2 → ℝ) :
    identitySliceTensor.contractVec x = ![x 0 ^ 2 + x 1 ^ 2] := by
  funext i; fin_cases i
  rw [contractVec_apply, identitySliceTensor_apply, _root_.CubicTensor.identity_def,
    _root_.CubicTensor.homogForm_diagonal (by decide), Fin.sum_univ_two]
  simp

private lemma vecContract_symmSquare_identitySliceTensor (x : Fin 2 → ℝ) :
    (identitySliceTensor.symmSquare).vecContract x = (x 0 ^ 2 + x 1 ^ 2) • x := by
  rw [vecContract_symmSquare (by decide) isCovSymmetric_identitySliceTensor x,
    contractVec_identitySliceTensor]
  funext j
  rw [_root_.Matrix.mulVec, dotProduct, Fin.sum_univ_one, _root_.Matrix.transpose_apply,
    contractMat_apply, identitySliceTensor_apply,
      _root_.CubicTensor.vecContract_identity (by decide),
    _root_.CubicTensor.powVec_one_exp]
  simp [mul_comm]

/-- Explicit principal `D`-eigenpair `(1, ![1, 0])` of `(identitySliceTensor.symmSquare,
PaperLib.Matrix.anisotropicDiagTwo)`. -/
theorem isDEigenpair_symmSquare_identitySliceTensor_e0 :
    PaperLib.CubicTensor.IsDEigenpair identitySliceTensor.symmSquare
      PaperLib.Matrix.anisotropicDiagTwo 1 ![1, 0] := by
  rw [PaperLib.CubicTensor.isDEigenpair_iff, vecContract_symmSquare_identitySliceTensor]
  constructor
  · simp [PaperLib.Matrix.anisotropicDiagTwo_def, _root_.Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_two]
  · funext j
    fin_cases j <;> simp [PaperLib.Matrix.anisotropicDiagTwo_def, _root_.Matrix.mulVec_diagonal]

/-- Explicit minor-axis `D`-eigenpair `(1 / 16, ![0, 1 / 2])` of `(identitySliceTensor.symmSquare,
PaperLib.Matrix.anisotropicDiagTwo)`. -/
theorem isDEigenpair_symmSquare_identitySliceTensor_e1 :
    PaperLib.CubicTensor.IsDEigenpair identitySliceTensor.symmSquare
      PaperLib.Matrix.anisotropicDiagTwo (1 / 16) ![0, 1 / 2] := by
  rw [PaperLib.CubicTensor.isDEigenpair_iff, vecContract_symmSquare_identitySliceTensor]
  constructor
  · simp [PaperLib.Matrix.anisotropicDiagTwo_def, _root_.Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_two]
    norm_num
  · funext j
    (fin_cases j <;> simp [PaperLib.Matrix.anisotropicDiagTwo_def, _root_.Matrix.mulVec_diagonal])
    norm_num

/-- Exact `(2, D)`-norm `identitySliceTensor.l2DNorm PaperLib.Matrix.anisotropicDiagTwo = 1`. -/
theorem l2DNorm_identitySliceTensor_anisotropicDiagTwo :
    identitySliceTensor.l2DNorm PaperLib.Matrix.anisotropicDiagTwo = 1 := by
  have hD := PaperLib.Matrix.posDef_anisotropicDiagTwo
  have hnorm (x : Fin 2 → ℝ) :
      ‖e2 1 (identitySliceTensor.contractVec x)‖ = x 0 ^ 2 + x 1 ^ 2 := by
    have hnn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
    refine (sq_eq_sq₀ (norm_nonneg _) hnn).mp ?_
    rw [norm_e2_sq, contractVec_identitySliceTensor, dotProduct, Fin.sum_univ_one]
    simp [sq]
  refine le_antisymm ?_ ?_
  · refine l2DNorm_le_of_unit_bound hD identitySliceTensor fun x hx ↦ ?_
    have hquad : x 0 ^ 2 + 4 * x 1 ^ 2 ≤ 1 := by
      have hsq := pow_le_pow_left₀ (PaperLib.Matrix.ellipsoidNorm_nonneg _ _) hx 2
      rw [_root_.Matrix.ellipsoidNorm_sq hD.posSemidef] at hsq
      simpa [PaperLib.Matrix.anisotropicDiagTwo_def, _root_.Matrix.mulVec_diagonal, dotProduct,
        Fin.sum_univ_two, sq, mul_assoc, mul_left_comm] using hsq
    rw [hnorm x]; nlinarith [sq_nonneg (x 1)]
  · have hx0 : PaperLib.Matrix.anisotropicDiagTwo.ellipsoidNorm ![1, 0] ≤ 1 := by
      have h1 : PaperLib.Matrix.anisotropicDiagTwo.ellipsoidNorm ![1, 0] = 1 :=
        (PaperLib.CubicTensor.ellipsoidNorm_eq_one_iff_mem_dUnitSphere _ _).mpr
          isDEigenpair_symmSquare_identitySliceTensor_e0.mem_dUnitSphere
      exact h1.le
    have hle := norm_contractVec_le_l2DNorm_of_ellipsoidNorm_le_one hD identitySliceTensor hx0
    rw [hnorm ![1, 0]] at hle; norm_num at hle; exact hle

/-- Exact maximum `D`-eigenvalue `PaperLib.CubicTensor.maxDEigenvalue
identitySliceTensor.symmSquare PaperLib.Matrix.anisotropicDiagTwo = 1`. -/
theorem maxDEigenvalue_symmSquare_identitySliceTensor :
    PaperLib.CubicTensor.maxDEigenvalue identitySliceTensor.symmSquare
      PaperLib.Matrix.anisotropicDiagTwo = 1 := by
  rw [← l2DNorm_sq_eq_maxDEigenvalue (by decide) (by decide)
      PaperLib.Matrix.posDef_anisotropicDiagTwo,
    l2DNorm_identitySliceTensor_anisotropicDiagTwo, one_pow]

/-- At the minor-axis `D`-unit vector `![0, 1 / 2]`, the Euclidean contraction norm is `1 / 4`,
strictly below `identitySliceTensor.l2DNorm PaperLib.Matrix.anisotropicDiagTwo = 1`. -/
theorem norm_contractVec_identitySliceTensor_e1 :
    ![0, (1 / 2 : ℝ)] ∈ PaperLib.CubicTensor.dUnitSphere PaperLib.Matrix.anisotropicDiagTwo ∧
      ‖e2 1 (identitySliceTensor.contractVec ![0, 1 / 2])‖ = 1 / 4 ∧
      ‖e2 1 (identitySliceTensor.contractVec ![0, 1 / 2])‖ <
        identitySliceTensor.l2DNorm PaperLib.Matrix.anisotropicDiagTwo := by
  have hmem :
      ![0, (1 / 2 : ℝ)] ∈ PaperLib.CubicTensor.dUnitSphere PaperLib.Matrix.anisotropicDiagTwo :=
    isDEigenpair_symmSquare_identitySliceTensor_e1.mem_dUnitSphere
  have hval : ‖e2 1 (identitySliceTensor.contractVec ![0, 1 / 2])‖ = 1 / 4 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_e2_sq, contractVec_identitySliceTensor, dotProduct, Fin.sum_univ_one]
    norm_num
  exact ⟨hmem, hval, by rw [hval, l2DNorm_identitySliceTensor_anisotropicDiagTwo]; norm_num⟩

end FinTwoExample

end Tensor1M

end PaperLib.TensorNorm
