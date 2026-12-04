module

public import PaperLib.Analysis.Matrix.GeneralizedSpectrum

import PaperLib.Analysis.Matrix.CongruenceDiag

/-!
# Metric Adjoints, Galerkin Operators, and Symmetric Matrix Pencil Functional Calculus

For real square matrices over a finite index type `n`, this module develops the `M`-metric adjoint
`weightedAdjoint M B = M⁻¹ * Bᵀ * M`, the Galerkin operator representation
`galerkinMatrix M S = M⁻¹ * S` of a stiffness/bilinear matrix `S` with respect to a mass/metric
matrix `M`, `M`-weighted self-adjointness `IsWeightedSelfAdjoint M B`, and the basis-independent
spectral functional calculus `pencilFun f K M` for symmetric matrix pencils `(K, M)` with
`K.IsSymm` and `M.PosDef`.

## Main declarations

- **Metric adjoint, Galerkin representation, and `M`-self-adjointness**:
  `Matrix.weightedAdjoint`, `Matrix.weightedAdjoint_def`, `Matrix.weightedAdjoint_apply`,
  `Matrix.weightedAdjoint_one`, `Matrix.weightedAdjoint_zero`, `Matrix.weightedAdjoint_add`,
  `Matrix.weightedAdjoint_sub`, `Matrix.weightedAdjoint_neg`, `Matrix.weightedAdjoint_smul`,
  `Matrix.weightedAdjoint_mul`, `Matrix.weightedAdjoint_pow`,
  `Matrix.weightedAdjoint_weightedAdjoint`, `Matrix.transpose_weightedAdjoint_mul`,
  `Matrix.dotProduct_mulVec_weightedAdjoint`, `Matrix.eq_weightedAdjoint_iff`,
  `Matrix.PosDef.eq_weightedAdjoint_iff`, `Matrix.galerkinMatrix`, `Matrix.galerkinMatrix_def`,
  `Matrix.galerkinMatrix_apply`, `Matrix.mul_galerkinMatrix`, `Matrix.mulVec_galerkinMatrix`,
  `Matrix.mulVec_col_galerkinMatrix`, `Matrix.dotProduct_mulVec_galerkinMatrix`,
  `Matrix.single_dotProduct_mulVec_galerkinMatrix_single`, `Matrix.weightedAdjoint_galerkinMatrix`,
  `Matrix.IsWeightedSelfAdjoint`, `Matrix.isWeightedSelfAdjoint_def`,
  `Matrix.isWeightedSelfAdjoint_iff`, `Matrix.isWeightedSelfAdjoint_iff_isSymm_mul`,
  `Matrix.isWeightedSelfAdjoint_iff_isSymm_mul_inv`,
  `Matrix.isWeightedSelfAdjoint_iff_dotProduct_mulVec`,
  `Matrix.isWeightedSelfAdjoint_galerkinMatrix_iff`, `Matrix.isWeightedSelfAdjoint_one`,
  `Matrix.isWeightedSelfAdjoint_zero`, `Matrix.IsWeightedSelfAdjoint.add`,
  `Matrix.IsWeightedSelfAdjoint.sub`, `Matrix.IsWeightedSelfAdjoint.neg`,
  `Matrix.IsWeightedSelfAdjoint.smul`, `Matrix.IsWeightedSelfAdjoint.pow`,
  `Matrix.IsWeightedSelfAdjoint.mul_of_commute`, `Matrix.isWeightedSelfAdjoint_mul_iff_commute`.
- **Basis-independent symmetric pencil functional calculus**:
  `Matrix.pencilFun`, `Matrix.pencilFun_def`, `Matrix.pencilFun_of_not_isSymm`,
  `Matrix.pencilFun_of_not_posDef`, `Matrix.pencilFun_mulVec_of_mulVec_eq`,
  `Matrix.IsPencilEigenpair.pencilFun_mulVec`, `Matrix.IsPencilEigenbasis.pencilFun_mul_eq`,
  `Matrix.IsPencilEigenbasis.pencilFun_eq`, `Matrix.pencilFun_zero`, `Matrix.pencilFun_one`,
  `Matrix.pencilFun_const`, `Matrix.pencilFun_id`, `Matrix.pencilFun_add`, `Matrix.pencilFun_sub`,
  `Matrix.pencilFun_neg`, `Matrix.pencilFun_smul`, `Matrix.pencilFun_mul`, `Matrix.pencilFun_comm`,
  `Matrix.pencilFun_pow`, `Matrix.pencilFun_sum`.
- **Resolvent and inverse-power bridges**:
  `Matrix.IsPencilEigenbasis.isUnit_add_smul`, `Matrix.IsPencilEigenbasis.inv_add_smul_eq`,
  `Matrix.IsPencilEigenbasis.inv_add_smul_mul_eq_pencilFun`,
  `Matrix.inv_add_smul_mul_eq_pencilFun_of_posDef_add`,
  `Matrix.isUnit_and_inv_add_smul_mul_eq_pencilFun_of_posDef`,
  `Matrix.inv_add_smul_mul_eq_pencilFun_of_posDef`, `Matrix.inv_mul_eq_pencilFun`,
  `Matrix.inv_mul_pow_eq_pencilFun`, `Matrix.commute_inv_add_smul_mul_inv_mul_pow_of_posDef_add`,
  `Matrix.commute_inv_add_smul_mul_inv_mul_pow`.
- **Metric self-adjointness, spectral positivity of `pencilFun f K M * M⁻¹`, weighted norm bounds,
  and `Fin 2` witnesses**:
  `Matrix.isWeightedSelfAdjoint_pencilFun`, `Matrix.isSymm_pencilFun_mul_inv`,
  `Matrix.IsPencilEigenbasis.pencilFun_mul_inv_eq`,
  `Matrix.IsPencilEigenbasis.posSemidef_pencilFun_mul_inv_iff`,
  `Matrix.IsPencilEigenbasis.posSemidef_pencilFun_mul_inv`,
  `Matrix.IsPencilEigenbasis.posDef_pencilFun_mul_inv_iff`,
  `Matrix.IsPencilEigenbasis.posDef_pencilFun_mul_inv`,
  `Matrix.IsPencilEigenbasis.weightedNorm_sq_eq_sum`,
  `Matrix.IsPencilEigenbasis.weightedNorm_sq_pencilFun_mulVec`,
  `Matrix.IsPencilEigenbasis.weightedNorm_pencilFun_mulVec_le`,
  `Matrix.IsPencilEigenbasis.weightedNorm_pencilFun_sub_mulVec_le`,
  `Matrix.IsPencilEigenbasis.weightedNorm_pencilFun_sub_toEuclideanLin_le`,
  `Matrix.pencilFun_fin_two_witness`, `Matrix.not_isWeightedSelfAdjoint_fin_two_witness`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Matrix

open PaperLib.Matrix (IsPencilEigenbasis IsPencilEigenpair isPencilEigenbasis_iff)

private lemma posDef_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.PosDef) : M.IsSymm := by
  rw [IsSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hM.isHermitian.eq

private lemma dotProduct_transpose_mulVec_eq {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    (x y : n → ℝ) : x ⬝ᵥ (Aᵀ *ᵥ y) = (A *ᵥ x) ⬝ᵥ y := by
  simp only [mulVec, dotProduct, transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mulVec_single_dotProduct_single {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (i j : n) : (A *ᵥ Pi.single j 1) ⬝ᵥ Pi.single i 1 = A i j := by
  simp [mulVec, dotProduct, Pi.single_apply]

/-! ### 1. Metric Adjoint, Galerkin Representation, and `M`-Weighted Self-Adjointness -/

section MetricAdjoint

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `M`-metric adjoint `M⁻¹ * Bᵀ * M` of a real square matrix `B` with respect to `M`. -/
def weightedAdjoint (M B : Matrix n n ℝ) : Matrix n n ℝ := M⁻¹ * Bᵀ * M

/-- Unfolded definition of `Matrix.weightedAdjoint`. -/
theorem weightedAdjoint_def (M B : Matrix n n ℝ) : weightedAdjoint M B = M⁻¹ * Bᵀ * M := by rfl

@[simp, grind =] theorem weightedAdjoint_apply (M B : Matrix n n ℝ) (i j : n) :
    weightedAdjoint M B i j = (M⁻¹ * Bᵀ * M) i j := by rfl

/-- When `IsUnit M`, the `M`-metric adjoint of `1` is `1`. -/
@[simp] theorem weightedAdjoint_one {M : Matrix n n ℝ} (hM : IsUnit M) :
    weightedAdjoint M 1 = 1 := by
  rw [weightedAdjoint_def, transpose_one, Matrix.mul_one,
    nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)]

@[simp, grind =] theorem weightedAdjoint_zero (M : Matrix n n ℝ) : weightedAdjoint M 0 = 0 := by
  simp [weightedAdjoint_def]

@[simp, grind =] theorem weightedAdjoint_one_left (B : Matrix n n ℝ) :
    weightedAdjoint 1 B = Bᵀ := by simp [weightedAdjoint_def]

/-- Additivity of `Matrix.weightedAdjoint` in the operator argument. -/
theorem weightedAdjoint_add (M A B : Matrix n n ℝ) :
    weightedAdjoint M (A + B) = weightedAdjoint M A + weightedAdjoint M B := by
  simp only [weightedAdjoint_def, transpose_add, Matrix.mul_add, Matrix.add_mul]

/-- Negation equivariance of `Matrix.weightedAdjoint`. -/
theorem weightedAdjoint_neg (M B : Matrix n n ℝ) :
    weightedAdjoint M (-B) = -weightedAdjoint M B := by
  simp only [weightedAdjoint_def, transpose_neg, Matrix.mul_neg, Matrix.neg_mul]

/-- Subtraction preservation of `Matrix.weightedAdjoint`. -/
theorem weightedAdjoint_sub (M A B : Matrix n n ℝ) :
    weightedAdjoint M (A - B) = weightedAdjoint M A - weightedAdjoint M B := by
  simp only [weightedAdjoint_def, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]

/-- Scalar linearity of `Matrix.weightedAdjoint`. -/
theorem weightedAdjoint_smul (M : Matrix n n ℝ) (c : ℝ) (B : Matrix n n ℝ) :
    weightedAdjoint M (c • B) = c • weightedAdjoint M B := by
  simp only [weightedAdjoint_def, transpose_smul, Matrix.mul_smul, Matrix.smul_mul]

/-- Anti-multiplicativity of `Matrix.weightedAdjoint` when `IsUnit M`. -/
theorem weightedAdjoint_mul {M : Matrix n n ℝ} (hM : IsUnit M) (A B : Matrix n n ℝ) :
    weightedAdjoint M (A * B) = weightedAdjoint M B * weightedAdjoint M A := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  calc weightedAdjoint M (A * B)
    _ = M⁻¹ * Bᵀ * (M * M⁻¹) * Aᵀ * M := by
        rw [weightedAdjoint_def, transpose_mul, mul_nonsing_inv M hM_det, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = weightedAdjoint M B * weightedAdjoint M A := by
        simp only [weightedAdjoint_def, Matrix.mul_assoc]

/-- Power compatibility `weightedAdjoint M (B ^ r) = (weightedAdjoint M B) ^ r` when `IsUnit M`. -/
theorem weightedAdjoint_pow {M : Matrix n n ℝ} (hM : IsUnit M) (B : Matrix n n ℝ) (r : ℕ) :
    weightedAdjoint M (B ^ r) = weightedAdjoint M B ^ r := by
  induction r with
  | zero => rw [pow_zero, pow_zero, weightedAdjoint_one hM]
  | succ r ih => rw [pow_succ, weightedAdjoint_mul hM, ih, ← pow_succ']

/-- Intertwining identity `(weightedAdjoint M B)ᵀ * M = M * B` for symmetric invertible `M`. -/
theorem transpose_weightedAdjoint_mul {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    (B : Matrix n n ℝ) : (weightedAdjoint M B)ᵀ * M = M * B := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [weightedAdjoint_def, transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv,
    hMsym.eq, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul M hM_det, Matrix.mul_one]

/-- Involution law `weightedAdjoint M (weightedAdjoint M B) = B` when `M.IsSymm` and `IsUnit M`. -/
theorem weightedAdjoint_weightedAdjoint {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    (B : Matrix n n ℝ) : weightedAdjoint M (weightedAdjoint M B) = B := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [weightedAdjoint_def, Matrix.mul_assoc, transpose_weightedAdjoint_mul hMsym hM B,
    ← Matrix.mul_assoc, nonsing_inv_mul M hM_det, Matrix.one_mul]

/-- **Exact `M`-inner product adjointness** when `M.IsSymm` and `IsUnit M`:
`u ⬝ᵥ (M *ᵥ (B *ᵥ v)) = (weightedAdjoint M B *ᵥ u) ⬝ᵥ (M *ᵥ v)`. -/
theorem dotProduct_mulVec_weightedAdjoint {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    (B : Matrix n n ℝ) (u v : n → ℝ) :
    u ⬝ᵥ (M *ᵥ (B *ᵥ v)) = (weightedAdjoint M B *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
  calc u ⬝ᵥ (M *ᵥ (B *ᵥ v))
    _ = u ⬝ᵥ ((M * B) *ᵥ v) := by rw [mulVec_mulVec]
    _ = u ⬝ᵥ (((weightedAdjoint M B)ᵀ * M) *ᵥ v) := by
        rw [← transpose_weightedAdjoint_mul hMsym hM B]
    _ = (weightedAdjoint M B *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
        rw [← mulVec_mulVec, dotProduct_transpose_mulVec_eq]

/-- **Uniqueness characterization of `weightedAdjoint M B`** via the `M`-bilinear pairing for
symmetric invertible `M`. -/
theorem eq_weightedAdjoint_iff {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    {B B' : Matrix n n ℝ} :
    B' = weightedAdjoint M B ↔ ∀ u v, u ⬝ᵥ (M *ᵥ (B *ᵥ v)) = (B' *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  refine ⟨fun h u v ↦ h ▸ dotProduct_mulVec_weightedAdjoint hMsym hM B u v, fun hall ↦ ?_⟩
  ext i j
  have hpair := (hall (Pi.single j 1) (M⁻¹ *ᵥ Pi.single i 1)).symm.trans
    (dotProduct_mulVec_weightedAdjoint hMsym hM B (Pi.single j 1) (M⁻¹ *ᵥ Pi.single i 1))
  rw [mulVec_mulVec, mul_nonsing_inv M hM_det, one_mulVec, mulVec_single_dotProduct_single,
    mulVec_single_dotProduct_single] at hpair
  exact hpair

/-- **Uniqueness characterization of `weightedAdjoint M B`** for positive-definite `M`. -/
theorem PosDef.eq_weightedAdjoint_iff {M : Matrix n n ℝ} (hM : M.PosDef) {B B' : Matrix n n ℝ} :
    B' = weightedAdjoint M B ↔ ∀ u v, u ⬝ᵥ (M *ᵥ (B *ᵥ v)) = (B' *ᵥ u) ⬝ᵥ (M *ᵥ v) :=
  Matrix.eq_weightedAdjoint_iff (posDef_isSymm hM) hM.isUnit

/-- The Galerkin operator matrix `M⁻¹ * S` representing a bilinear/stiffness matrix `S` with
respect to a mass/metric matrix `M`. -/
def galerkinMatrix (M S : Matrix n n ℝ) : Matrix n n ℝ := M⁻¹ * S

/-- Unfolded definition of `Matrix.galerkinMatrix`. -/
theorem galerkinMatrix_def (M S : Matrix n n ℝ) : galerkinMatrix M S = M⁻¹ * S := by rfl

@[simp, grind =] theorem galerkinMatrix_apply (M S : Matrix n n ℝ) (i j : n) :
    galerkinMatrix M S i j = (M⁻¹ * S) i j := by rfl

@[simp, grind =] theorem galerkinMatrix_zero (M : Matrix n n ℝ) : galerkinMatrix M 0 = 0 := by
  simp [galerkinMatrix_def]

/-- Additivity of `Matrix.galerkinMatrix` in the stiffness/bilinear matrix `S`. -/
theorem galerkinMatrix_add (M S T : Matrix n n ℝ) :
    galerkinMatrix M (S + T) = galerkinMatrix M S + galerkinMatrix M T := by
  simp only [galerkinMatrix_def, Matrix.mul_add]

/-- Scalar linearity of `Matrix.galerkinMatrix` in `S`. -/
theorem galerkinMatrix_smul (M : Matrix n n ℝ) (c : ℝ) (S : Matrix n n ℝ) :
    galerkinMatrix M (c • S) = c • galerkinMatrix M S := by
  simp only [galerkinMatrix_def, Matrix.mul_smul]

/-- When `IsUnit M`, `galerkinMatrix M M = 1`. -/
@[simp] theorem galerkinMatrix_self {M : Matrix n n ℝ} (hM : IsUnit M) : galerkinMatrix M M = 1 :=
  nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM)

/-- Left multiplication by `M` recovers `S` from `galerkinMatrix M S` when `IsUnit M`. -/
@[simp] theorem mul_galerkinMatrix {M : Matrix n n ℝ} (hM : IsUnit M) (S : Matrix n n ℝ) :
    M * galerkinMatrix M S = S := by
  rw [galerkinMatrix_def, ← Matrix.mul_assoc,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp hM), Matrix.one_mul]

/-- Matrix-vector action `M *ᵥ (galerkinMatrix M S *ᵥ v) = S *ᵥ v` when `IsUnit M`. -/
theorem mulVec_galerkinMatrix {M : Matrix n n ℝ} (hM : IsUnit M) (S : Matrix n n ℝ) (v : n → ℝ) :
    M *ᵥ (galerkinMatrix M S *ᵥ v) = S *ᵥ v := by
  rw [mulVec_mulVec, mul_galerkinMatrix hM]

/-- Column recovery `M *ᵥ (galerkinMatrix M S).col j = S.col j` when `IsUnit M`. -/
@[simp]
theorem mulVec_col_galerkinMatrix {M : Matrix n n ℝ} (hM : IsUnit M) (S : Matrix n n ℝ) (j : n) :
    M *ᵥ (galerkinMatrix M S).col j = S.col j := by
  ext i; simpa only [Matrix.mul_apply, mulVec, dotProduct, col_apply] using
    congr_fun₂ (mul_galerkinMatrix hM S) i j

/-- Exact `M`-bilinear form representation `u ⬝ᵥ (M *ᵥ (galerkinMatrix M S *ᵥ v)) = u ⬝ᵥ (S *ᵥ v)`
for invertible `M`. -/
theorem dotProduct_mulVec_galerkinMatrix {M : Matrix n n ℝ} (hM : IsUnit M) (S : Matrix n n ℝ)
    (u v : n → ℝ) : u ⬝ᵥ (M *ᵥ (galerkinMatrix M S *ᵥ v)) = u ⬝ᵥ (S *ᵥ v) := by
  rw [mulVec_galerkinMatrix hM]

/-- **Bilinear entry recovery** `(Pi.single i 1) ⬝ᵥ (M *ᵥ (galerkinMatrix M S *ᵥ Pi.single j 1)) =
S i j` for invertible `M`. -/
theorem single_dotProduct_mulVec_galerkinMatrix_single {M : Matrix n n ℝ} (hM : IsUnit M)
    (S : Matrix n n ℝ) (i j : n) :
    Pi.single i 1 ⬝ᵥ (M *ᵥ (galerkinMatrix M S *ᵥ Pi.single j 1)) = S i j := by simp [hM]

/-- **Metric adjoint of a Galerkin operator:** when `M.IsSymm` and `IsUnit M`,
`weightedAdjoint M (galerkinMatrix M S) = galerkinMatrix M Sᵀ`. -/
theorem weightedAdjoint_galerkinMatrix {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    (S : Matrix n n ℝ) :
    weightedAdjoint M (galerkinMatrix M S) = galerkinMatrix M Sᵀ := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [weightedAdjoint_def, galerkinMatrix_def, galerkinMatrix_def, transpose_mul,
    transpose_nonsing_inv, hMsym.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul M hM_det, Matrix.mul_one]

/-- `IsWeightedSelfAdjoint M B` states that `B` equals its `M`-metric adjoint
`weightedAdjoint M B = B`. -/
def IsWeightedSelfAdjoint (M B : Matrix n n ℝ) : Prop := weightedAdjoint M B = B

/-- Unfolded definition of `Matrix.IsWeightedSelfAdjoint`. -/
theorem isWeightedSelfAdjoint_def (M B : Matrix n n ℝ) :
    IsWeightedSelfAdjoint M B = (weightedAdjoint M B = B) := by rfl

@[simp, grind =]
theorem isWeightedSelfAdjoint_iff {M B : Matrix n n ℝ} :
    IsWeightedSelfAdjoint M B ↔ weightedAdjoint M B = B := by rfl

/-- When `M.IsSymm` and `IsUnit M`, `IsWeightedSelfAdjoint M B ↔ (M * B).IsSymm`. -/
theorem isWeightedSelfAdjoint_iff_isSymm_mul {M : Matrix n n ℝ} (hMsym : M.IsSymm) (hM : IsUnit M)
    {B : Matrix n n ℝ} : IsWeightedSelfAdjoint M B ↔ (M * B).IsSymm := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [isWeightedSelfAdjoint_iff, IsSymm, transpose_mul, hMsym.eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Bᵀ * M
      _ = (M * M⁻¹) * (Bᵀ * M) := by rw [mul_nonsing_inv M hM_det, Matrix.one_mul]
      _ = M * weightedAdjoint M B := by simp only [weightedAdjoint_def, Matrix.mul_assoc]
      _ = M * B := by rw [h]
  · rw [weightedAdjoint_def, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
      nonsing_inv_mul M hM_det, Matrix.one_mul]

/-- When `M.IsSymm` and `IsUnit M`, `IsWeightedSelfAdjoint M B ↔ (B * M⁻¹).IsSymm`. -/
theorem isWeightedSelfAdjoint_iff_isSymm_mul_inv {M : Matrix n n ℝ} (hMsym : M.IsSymm)
    (hM : IsUnit M) {B : Matrix n n ℝ} : IsWeightedSelfAdjoint M B ↔ (B * M⁻¹).IsSymm := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hM
  rw [isWeightedSelfAdjoint_iff, IsSymm, transpose_mul, transpose_nonsing_inv, hMsym.eq]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc M⁻¹ * Bᵀ
      _ = weightedAdjoint M B * M⁻¹ := by
          rw [weightedAdjoint_def, Matrix.mul_assoc, mul_nonsing_inv M hM_det, Matrix.mul_one]
      _ = B * M⁻¹ := by rw [h]
  · rw [weightedAdjoint_def, h, Matrix.mul_assoc, nonsing_inv_mul M hM_det, Matrix.mul_one]

/-- `M`-inner product symmetry characterization of `IsWeightedSelfAdjoint M B` when `M.IsSymm` and
`IsUnit M`. -/
theorem isWeightedSelfAdjoint_iff_dotProduct_mulVec {M : Matrix n n ℝ} (hMsym : M.IsSymm)
    (hM : IsUnit M) {B : Matrix n n ℝ} :
    IsWeightedSelfAdjoint M B ↔ ∀ u v, u ⬝ᵥ (M *ᵥ (B *ᵥ v)) = (B *ᵥ u) ⬝ᵥ (M *ᵥ v) := by
  rw [isWeightedSelfAdjoint_iff, eq_comm, eq_weightedAdjoint_iff hMsym hM]

/-- A Galerkin matrix `galerkinMatrix M S` is `M`-self-adjoint iff `S` is symmetric (for symmetric
invertible `M`). -/
theorem isWeightedSelfAdjoint_galerkinMatrix_iff {M : Matrix n n ℝ} (hMsym : M.IsSymm)
    (hM : IsUnit M) {S : Matrix n n ℝ} :
    IsWeightedSelfAdjoint M (galerkinMatrix M S) ↔ S.IsSymm := by
  rw [isWeightedSelfAdjoint_iff_isSymm_mul hMsym hM, mul_galerkinMatrix hM]

/-- `1` is `M`-self-adjoint whenever `IsUnit M`. -/
theorem isWeightedSelfAdjoint_one {M : Matrix n n ℝ} (hM : IsUnit M) :
    IsWeightedSelfAdjoint M 1 := weightedAdjoint_one hM

/-- The zero matrix is `M`-self-adjoint for every matrix `M`. -/
theorem isWeightedSelfAdjoint_zero (M : Matrix n n ℝ) : IsWeightedSelfAdjoint M 0 :=
  weightedAdjoint_zero M

/-- Closure of `IsWeightedSelfAdjoint M` under matrix addition. -/
theorem IsWeightedSelfAdjoint.add {M A B : Matrix n n ℝ} (hA : IsWeightedSelfAdjoint M A)
    (hB : IsWeightedSelfAdjoint M B) : IsWeightedSelfAdjoint M (A + B) := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_add, hA, hB]

/-- Closure of `IsWeightedSelfAdjoint M` under negation. -/
theorem IsWeightedSelfAdjoint.neg {M B : Matrix n n ℝ} (hB : IsWeightedSelfAdjoint M B) :
    IsWeightedSelfAdjoint M (-B) := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_neg, hB]

/-- Closure of `IsWeightedSelfAdjoint M` under matrix subtraction. -/
theorem IsWeightedSelfAdjoint.sub {M A B : Matrix n n ℝ} (hA : IsWeightedSelfAdjoint M A)
    (hB : IsWeightedSelfAdjoint M B) : IsWeightedSelfAdjoint M (A - B) := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_sub, hA, hB]

/-- Closure of `IsWeightedSelfAdjoint M` under real scalar multiplication. -/
theorem IsWeightedSelfAdjoint.smul {M B : Matrix n n ℝ} (hB : IsWeightedSelfAdjoint M B) (c : ℝ) :
    IsWeightedSelfAdjoint M (c • B) := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_smul, hB]

/-- Closure of `IsWeightedSelfAdjoint M` under natural powers when `IsUnit M`. -/
theorem IsWeightedSelfAdjoint.pow {M B : Matrix n n ℝ} (hM : IsUnit M)
    (hB : IsWeightedSelfAdjoint M B) (r : ℕ) : IsWeightedSelfAdjoint M (B ^ r) := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_pow hM, isWeightedSelfAdjoint_iff.mp hB]

/-- Two `M`-self-adjoint matrices have an `M`-self-adjoint product iff they commute (when
`IsUnit M`). -/
theorem isWeightedSelfAdjoint_mul_iff_commute {M A B : Matrix n n ℝ} (hM : IsUnit M)
    (hA : IsWeightedSelfAdjoint M A) (hB : IsWeightedSelfAdjoint M B) :
    IsWeightedSelfAdjoint M (A * B) ↔ Commute A B := by
  rw [isWeightedSelfAdjoint_iff, weightedAdjoint_mul hM, isWeightedSelfAdjoint_iff.mp hA,
    isWeightedSelfAdjoint_iff.mp hB, Commute, SemiconjBy, eq_comm]

/-- Closure of `IsWeightedSelfAdjoint M` under commuting products when `IsUnit M`. -/
theorem IsWeightedSelfAdjoint.mul_of_commute {M A B : Matrix n n ℝ} (hM : IsUnit M)
    (hA : IsWeightedSelfAdjoint M A) (hB : IsWeightedSelfAdjoint M B) (hcomm : Commute A B) :
    IsWeightedSelfAdjoint M (A * B) :=
  (isWeightedSelfAdjoint_mul_iff_commute hM hA hB).mpr hcomm

end MetricAdjoint

/-! ### 2. Basis-Independent Symmetric Pencil Functional Calculus (`Matrix.pencilFun`) -/

section PencilFun

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Spectral functional calculus `f(M⁻¹ K)` of a symmetric matrix pencil `(K, M)` over `ℝ`: when
`K.IsSymm` and `M.PosDef`, evaluates `V * diagonal (f ∘ d) * Vᵀ * M` in an `M`-orthonormal pencil
eigenbasis `(V, d)` of `(K, M)` (independent of the choice of eigenbasis by
`Matrix.IsPencilEigenbasis.pencilFun_eq`), and returns `0` otherwise. -/
noncomputable def pencilFun (f : ℝ → ℝ) (K M : Matrix n n ℝ) : Matrix n n ℝ :=
  have := Classical.propDecidable (K.IsSymm ∧ M.PosDef)
  if h : K.IsSymm ∧ M.PosDef then
    let V := (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis h.2 h.1).choose
    let d := (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis h.2 h.1).choose_spec.choose
    V * diagonal (f ∘ d) * Vᵀ * M
  else 0

/-- Unfolded definition of `Matrix.pencilFun`. -/
theorem pencilFun_def (f : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun f K M =
      have := Classical.propDecidable (K.IsSymm ∧ M.PosDef)
      if h : K.IsSymm ∧ M.PosDef then
        let V := (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis h.2 h.1).choose
        let d := (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis h.2 h.1).choose_spec.choose
        V * diagonal (f ∘ d) * Vᵀ * M
      else 0 := by rfl

private lemma pencilFun_of_not (f : ℝ → ℝ) {K M : Matrix n n ℝ} (hKM : ¬ (K.IsSymm ∧ M.PosDef)) :
    pencilFun f K M = 0 := by classical simp [pencilFun_def, hKM]

/-- Outside `K.IsSymm`, `pencilFun f K M` evaluates to `0`. -/
theorem pencilFun_of_not_isSymm (f : ℝ → ℝ) {K : Matrix n n ℝ} (hK : ¬ K.IsSymm)
    (M : Matrix n n ℝ) : pencilFun f K M = 0 :=
  pencilFun_of_not f fun h ↦ hK h.1

/-- Outside `M.PosDef`, `pencilFun f K M` evaluates to `0`. -/
theorem pencilFun_of_not_posDef (f : ℝ → ℝ) (K : Matrix n n ℝ) {M : Matrix n n ℝ}
    (hM : ¬ M.PosDef) : pencilFun f K M = 0 :=
  pencilFun_of_not f fun h ↦ hM h.2

private lemma mul_diagonal_comp_mulVec_of_eigenbasis {K M V : Matrix n n ℝ} {d : n → ℝ}
    (hVd : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) {μ : ℝ} {w : n → ℝ}
    (hw : K *ᵥ w = μ • (M *ᵥ w)) :
    (V * diagonal (f ∘ d) * Vᵀ * M) *ᵥ w = f μ • w := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp hVd.isUnit_right
  have hVVM : V * Vᵀ * M = 1 := by rw [← hVd.inv_right_eq, nonsing_inv_mul M hM_det]
  set c : n → ℝ := Vᵀ *ᵥ (M *ᵥ w)
  have hVc : V *ᵥ c = w := by
    calc V *ᵥ (Vᵀ *ᵥ (M *ᵥ w))
      _ = (V * Vᵀ * M) *ᵥ w := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = w := by rw [hVVM, one_mulVec]
  have hcoord : ∀ i : n, (d i - μ) * c i = 0 := fun i ↦ by
    have hci : c i = (fun k ↦ V k i) ⬝ᵥ (M *ᵥ w) := rfl
    have h1 : (fun k ↦ V k i) ⬝ᵥ (K *ᵥ w) = μ * c i := by
      rw [hw, dotProduct_smul, smul_eq_mul, hci]
    have h2 : (fun k ↦ V k i) ⬝ᵥ (K *ᵥ w) = d i * c i := by
      calc (fun k ↦ V k i) ⬝ᵥ (K *ᵥ w)
        _ = (K *ᵥ fun k ↦ V k i) ⬝ᵥ w := by
            conv_lhs => rw [← hVd.isSymm_left.eq]
            exact dotProduct_transpose_mulVec_eq K (fun k ↦ V k i) w
        _ = d i * ((M *ᵥ fun k ↦ V k i) ⬝ᵥ w) := by
            rw [hVd.mulVec_col i, smul_dotProduct, smul_eq_mul]
        _ = d i * c i := by
            rw [← dotProduct_transpose_mulVec_eq M (fun k ↦ V k i) w, hVd.isSymm_right.eq, hci]
    linarith
  have hdiag : diagonal (f ∘ d) *ᵥ c = f μ • c := by
    ext i
    rw [mulVec_diagonal, Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rcases mul_eq_zero.mp (hcoord i) with hdi | hci
    · rw [sub_eq_zero.mp hdi]
    · rw [hci, mul_zero, mul_zero]
  calc (V * diagonal (f ∘ d) * Vᵀ * M) *ᵥ w
    _ = V *ᵥ (diagonal (f ∘ d) *ᵥ c) := by simp only [c, mulVec_mulVec, Matrix.mul_assoc]
    _ = f μ • w := by rw [hdiag, mulVec_smul, hVc]

/-- **Action of `pencilFun` on generalized eigenvectors:** if `K.IsSymm`, `M.PosDef`, and
`K *ᵥ v = μ • (M *ᵥ v)`, then `pencilFun f K M *ᵥ v = f μ • v`. -/
theorem pencilFun_mulVec_of_mulVec_eq {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef)
    (f : ℝ → ℝ) {μ : ℝ} {v : n → ℝ} (hv : K *ᵥ v = μ • (M *ᵥ v)) :
    pencilFun f K M *ᵥ v = f μ • v := by
  classical
  have hKM : K.IsSymm ∧ M.PosDef := ⟨hK, hM⟩
  have hdef : pencilFun f K M =
      (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK).choose *
        diagonal (f ∘ (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK).choose_spec.choose) *
        (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK).chooseᵀ * M := by
    simp [pencilFun_def, hK, hM]
  rw [hdef]
  exact mul_diagonal_comp_mulVec_of_eigenbasis
    (PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1).choose_spec.choose_spec.1 f hv

/-- Action of `pencilFun` on a `Matrix.IsPencilEigenpair`. -/
theorem IsPencilEigenpair.pencilFun_mulVec {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef)
    {μ : ℝ} {v : n → ℝ} (hv : IsPencilEigenpair K M μ v) (f : ℝ → ℝ) :
    pencilFun f K M *ᵥ v = f μ • v :=
  pencilFun_mulVec_of_mulVec_eq hK hM f hv.mulVec_eq

/-- Intertwining identity `pencilFun f K M * V = V * diagonal (f ∘ d)` in any `M`-orthonormal
pencil eigenbasis `IsPencilEigenbasis K M V d`. -/
theorem IsPencilEigenbasis.pencilFun_mul_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    pencilFun f K M * V = V * diagonal (f ∘ d) := by
  ext i j
  rw [mul_diagonal]
  have hcol := congrFun
    (pencilFun_mulVec_of_mulVec_eq h.isSymm_left h.posDef_right f (h.mulVec_col j)) i
  simpa only [Matrix.mul_apply, mulVec, dotProduct, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm (f (d j))] using hcol

/-- **Basis independence of `pencilFun`:** for *any* `M`-orthonormal pencil eigenbasis `(V, d)`
satisfying `IsPencilEigenbasis K M V d`, `pencilFun f K M = V * diagonal (f ∘ d) * Vᵀ * M`. -/
theorem IsPencilEigenbasis.pencilFun_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    pencilFun f K M = V * diagonal (f ∘ d) * Vᵀ * M := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp h.isUnit_right
  have hVVM : V * Vᵀ * M = 1 := by rw [← h.inv_right_eq, nonsing_inv_mul M hM_det]
  calc pencilFun f K M
    _ = (pencilFun f K M * V) * Vᵀ * M := by
        conv_lhs => rw [← Matrix.mul_one (pencilFun f K M), ← hVVM]
        simp only [Matrix.mul_assoc]
    _ = V * diagonal (f ∘ d) * Vᵀ * M := by rw [IsPencilEigenbasis.pencilFun_mul_eq h f]

@[simp, grind =]
theorem pencilFun_zero (K M : Matrix n n ℝ) : pencilFun (fun _ ↦ 0) K M = 0 := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    rw [IsPencilEigenbasis.pencilFun_eq hVd]; simp [Function.comp_def]
  · exact pencilFun_of_not _ hKM

/-- Unitality of `pencilFun`: `pencilFun (fun _ ↦ 1) K M = 1` when `K.IsSymm` and `M.PosDef`. -/
@[simp]
theorem pencilFun_one {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef) :
    pencilFun (fun _ ↦ 1) K M = 1 := by
  obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK
  rw [IsPencilEigenbasis.pencilFun_eq hVd, show (fun _ : ℝ ↦ (1 : ℝ)) ∘ d = fun _ ↦ 1 by rfl,
    diagonal_one, Matrix.mul_one, ← hVd.inv_right_eq,
    nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit)]

/-- Scalar-constant rule `pencilFun (fun _ ↦ c) K M = c • 1` when `K.IsSymm` and `M.PosDef`. -/
theorem pencilFun_const {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef) (c : ℝ) :
    pencilFun (fun _ ↦ c) K M = c • 1 := by
  obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK
  have hcomp : (fun _ : ℝ ↦ c) ∘ d = c • fun _ ↦ (1 : ℝ) := by ext; simp
  rw [IsPencilEigenbasis.pencilFun_eq hVd, hcomp, diagonal_smul, diagonal_one, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, ← hVd.inv_right_eq,
    nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit)]

/-- Identity-function law `pencilFun id K M = M⁻¹ * K` when `K.IsSymm` and `M.PosDef`. -/
@[simp]
theorem pencilFun_id {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef) :
    pencilFun id K M = M⁻¹ * K := by
  obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK
  rw [IsPencilEigenbasis.pencilFun_eq hVd id, Function.id_comp]
  conv_rhs => rw [hVd.eq_mul_diagonal_mul_transpose]
  simp only [← Matrix.mul_assoc, nonsing_inv_mul M ((isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mul]

/-- Additivity of `pencilFun` in the scalar function `f`. -/
theorem pencilFun_add (f g : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ f x + g x) K M = pencilFun f K M + pencilFun g K M := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    rw [IsPencilEigenbasis.pencilFun_eq hVd, IsPencilEigenbasis.pencilFun_eq hVd,
      IsPencilEigenbasis.pencilFun_eq hVd,
      show (fun x ↦ f x + g x) ∘ d = fun i ↦ (f ∘ d) i + (g ∘ d) i by rfl,
      ← diagonal_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  · simp only [pencilFun_of_not _ hKM, add_zero]

/-- Scalar homogeneity of `pencilFun` in the scalar function `f`. -/
theorem pencilFun_smul (c : ℝ) (f : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ c * f x) K M = c • pencilFun f K M := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    rw [IsPencilEigenbasis.pencilFun_eq hVd, IsPencilEigenbasis.pencilFun_eq hVd,
      show (fun x ↦ c * f x) ∘ d = c • (f ∘ d) by rfl,
      diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  · simp only [pencilFun_of_not _ hKM, smul_zero]

/-- Negation compatibility of `pencilFun`. -/
theorem pencilFun_neg (f : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ -f x) K M = -pencilFun f K M := by
  simpa only [neg_one_mul, neg_one_smul] using pencilFun_smul (-1) f K M

/-- Subtraction compatibility of `pencilFun`. -/
theorem pencilFun_sub (f g : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ f x - g x) K M = pencilFun f K M - pencilFun g K M := by
  simp only [sub_eq_add_neg, pencilFun_add, pencilFun_neg]

/-- **Multiplicativity of `pencilFun`:**
`pencilFun (fun x ↦ f x * g x) K M = pencilFun f K M * pencilFun g K M`. -/
theorem pencilFun_mul (f g : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ f x * g x) K M = pencilFun f K M * pencilFun g K M := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    have hVMV : Vᵀ * M * V = 1 := (isPencilEigenbasis_iff.mp hVd).1
    rw [IsPencilEigenbasis.pencilFun_eq hVd, IsPencilEigenbasis.pencilFun_eq hVd,
      IsPencilEigenbasis.pencilFun_eq hVd]
    calc V * diagonal ((fun x ↦ f x * g x) ∘ d) * Vᵀ * M
      _ = V * (diagonal (f ∘ d) * diagonal (g ∘ d)) * Vᵀ * M := by
          rw [diagonal_mul_diagonal]; rfl
      _ = V * diagonal (f ∘ d) * (Vᵀ * M * V) * diagonal (g ∘ d) * Vᵀ * M := by
          rw [hVMV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (V * diagonal (f ∘ d) * Vᵀ * M) * (V * diagonal (g ∘ d) * Vᵀ * M) := by
          simp only [Matrix.mul_assoc]
  · simp only [pencilFun_of_not _ hKM, Matrix.mul_zero]

/-- **Commutativity of all spectral pencil functions** for fixed `(K, M)`:
`pencilFun f K M * pencilFun g K M = pencilFun g K M * pencilFun f K M`. -/
theorem pencilFun_comm (f g : ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun f K M * pencilFun g K M = pencilFun g K M * pencilFun f K M := by
  rw [← pencilFun_mul, ← pencilFun_mul]
  congr 1; ext x; exact mul_comm (f x) (g x)

/-- Natural-power law `(pencilFun f K M) ^ r = pencilFun (fun x ↦ (f x) ^ r) K M` when `K.IsSymm`
and `M.PosDef`. -/
theorem pencilFun_pow {K M : Matrix n n ℝ} (hK : K.IsSymm) (hM : M.PosDef) (f : ℝ → ℝ) (r : ℕ) :
    pencilFun f K M ^ r = pencilFun (fun x ↦ f x ^ r) K M := by
  induction r with
  | zero => simp only [pow_zero, pencilFun_one hK hM]
  | succ r ih => rw [pow_succ, ih, ← pencilFun_mul]; congr 1

/-- Finite-sum linearity `pencilFun (fun x ↦ ∑ j ∈ s, g j x) K M = ∑ j ∈ s, pencilFun (g j) K M`. -/
theorem pencilFun_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (K M : Matrix n n ℝ) :
    pencilFun (fun x ↦ ∑ j ∈ s, g j x) K M = ∑ j ∈ s, pencilFun (g j) K M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, pencilFun_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [pencilFun_add, ih]

end PencilFun

/-! ### 3. Exact Resolvent and Inverse-Power Functional Calculus Bridges -/

section ResolventBridges

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma transpose_mul_add_smul_mul_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (z : ℝ) :
    Vᵀ * (K + z • M) * V = diagonal (fun i ↦ d i + z) := by
  rcases isPencilEigenbasis_iff.mp h with ⟨hVMV, hVKV⟩
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hVKV, hVMV]
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma mul_add_smul_eq_one {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {z : ℝ} (hz : ∀ i, d i + z ≠ 0) :
    (V * diagonal (fun i ↦ (d i + z)⁻¹) * Vᵀ) * (K + z • M) = 1 := by
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp h.isUnit
  have hdiag : diagonal (fun i ↦ (d i + z)⁻¹) * diagonal (fun i ↦ d i + z) = 1 := by
    rw [diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j <;> simp [hij, hz, Matrix.one_apply]
  calc (V * diagonal (fun i ↦ (d i + z)⁻¹) * Vᵀ) * (K + z • M)
    _ = (V * (diagonal (fun i ↦ (d i + z)⁻¹) * (Vᵀ * (K + z • M) * V))) * V⁻¹ := by
        simp only [Matrix.mul_assoc, mul_nonsing_inv V hV_det, Matrix.mul_one]
    _ = 1 := by rw [transpose_mul_add_smul_mul_eq h z, hdiag, Matrix.mul_one,
        mul_nonsing_inv V hV_det]

/-- **Exact shifted-pencil inverse formula**
`(K + z • M)⁻¹ = V * diagonal (fun i ↦ (d i + z)⁻¹) * Vᵀ` under `IsPencilEigenbasis K M V d`
whenever `∀ i, d i + z ≠ 0`. -/
theorem IsPencilEigenbasis.inv_add_smul_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {z : ℝ} (hz : ∀ i, d i + z ≠ 0) :
    (K + z • M)⁻¹ = V * diagonal (fun i ↦ (d i + z)⁻¹) * Vᵀ :=
  inv_eq_left_inv (mul_add_smul_eq_one h hz)

/-- Invertibility `IsUnit (K + z • M)` under `IsPencilEigenbasis K M V d` whenever
`∀ i, d i + z ≠ 0`. -/
theorem IsPencilEigenbasis.isUnit_add_smul {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {z : ℝ} (hz : ∀ i, d i + z ≠ 0) :
    IsUnit (K + z • M) := by
  have hdet := congrArg Matrix.det (mul_add_smul_eq_one h hz)
  rw [det_mul, det_one] at hdet
  exact (isUnit_iff_isUnit_det (K + z • M)).mpr
    (IsUnit.of_mul_eq_one (V * diagonal (fun i ↦ (d i + z)⁻¹) * Vᵀ).det
      (by linear_combination hdet))

/-- **Shifted resolvent functional calculus bridge** under `IsPencilEigenbasis K M V d` and
`∀ i, d i + z ≠ 0`: `(K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M`. -/
theorem IsPencilEigenbasis.inv_add_smul_mul_eq_pencilFun {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {z : ℝ} (hz : ∀ i, d i + z ≠ 0) :
    (K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M := by
  rw [IsPencilEigenbasis.inv_add_smul_eq h hz, IsPencilEigenbasis.pencilFun_eq h]; rfl

/-- **Basis-free shifted resolvent bridge** when `K.IsSymm`, `M.PosDef`, and `(K + z • M).PosDef`:
`(K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M`. -/
theorem inv_add_smul_mul_eq_pencilFun_of_posDef_add {K M : Matrix n n ℝ} (hK : K.IsSymm)
    (hM : M.PosDef) {z : ℝ} (hKMz : (K + z • M).PosDef) :
    (K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M := by
  obtain ⟨V, d, hVd, hV⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hM hK
  have hpos : ∀ i, 0 < d i + z :=
    (posDef_iff_forall_pos_of_congruence_diag hV (transpose_mul_add_smul_mul_eq hVd z)).mp hKMz
  exact IsPencilEigenbasis.inv_add_smul_mul_eq_pencilFun hVd fun i ↦ (hpos i).ne'

/-- When `K.PosDef`, `M.PosDef`, and `0 ≤ z`, `K + z • M` is invertible and satisfies
`(K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M`. -/
theorem isUnit_and_inv_add_smul_mul_eq_pencilFun_of_posDef {K M : Matrix n n ℝ} (hK : K.PosDef)
    (hM : M.PosDef) {z : ℝ} (hz : 0 ≤ z) :
    IsUnit (K + z • M) ∧ (K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M := by
  have hKMz : (K + z • M).PosDef := hK.add_posSemidef (hM.posSemidef.smul hz)
  exact ⟨hKMz.isUnit, inv_add_smul_mul_eq_pencilFun_of_posDef_add (posDef_isSymm hK) hM hKMz⟩

/-- Shifted resolvent identity `(K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M` for
`K.PosDef`, `M.PosDef`, and `0 ≤ z`. -/
theorem inv_add_smul_mul_eq_pencilFun_of_posDef {K M : Matrix n n ℝ} (hK : K.PosDef)
    (hM : M.PosDef) {z : ℝ} (hz : 0 ≤ z) :
    (K + z • M)⁻¹ * M = pencilFun (fun x ↦ (x + z)⁻¹) K M :=
  (isUnit_and_inv_add_smul_mul_eq_pencilFun_of_posDef hK hM hz).2

/-- Exact inverse bridge `K⁻¹ * M = pencilFun (fun x ↦ x⁻¹) K M` for `K.PosDef` and `M.PosDef`. -/
theorem inv_mul_eq_pencilFun {K M : Matrix n n ℝ} (hK : K.PosDef) (hM : M.PosDef) :
    K⁻¹ * M = pencilFun (fun x ↦ x⁻¹) K M := by
  simpa only [zero_smul, add_zero] using inv_add_smul_mul_eq_pencilFun_of_posDef hK hM le_rfl

/-- **Inverse-power functional calculus bridge:** when `K.PosDef` and `M.PosDef`,
`(K⁻¹ * M) ^ r = pencilFun (fun x ↦ (x⁻¹) ^ r) K M` for every `r : ℕ`. -/
theorem inv_mul_pow_eq_pencilFun {K M : Matrix n n ℝ} (hK : K.PosDef) (hM : M.PosDef) (r : ℕ) :
    (K⁻¹ * M) ^ r = pencilFun (fun x ↦ (x⁻¹) ^ r) K M := by
  rw [inv_mul_eq_pencilFun hK hM, pencilFun_pow (posDef_isSymm hK) hM]

/-- **Commutation of shifted resolvent and inverse powers** when `K.PosDef`, `M.PosDef`, and
`(K + z • M).PosDef`: `Commute ((K + z • M)⁻¹ * M) ((K⁻¹ * M) ^ r)`. -/
theorem commute_inv_add_smul_mul_inv_mul_pow_of_posDef_add {K M : Matrix n n ℝ} (hK : K.PosDef)
    (hM : M.PosDef) {z : ℝ} (hKMz : (K + z • M).PosDef) (r : ℕ) :
    Commute ((K + z • M)⁻¹ * M) ((K⁻¹ * M) ^ r) := by
  rw [Commute, SemiconjBy, inv_add_smul_mul_eq_pencilFun_of_posDef_add (posDef_isSymm hK) hM hKMz,
    inv_mul_pow_eq_pencilFun hK hM]
  exact pencilFun_comm _ _ K M

/-- **Commutation of shifted resolvent and inverse powers** for `K.PosDef`, `M.PosDef`, and
`0 ≤ z`. -/
theorem commute_inv_add_smul_mul_inv_mul_pow {K M : Matrix n n ℝ} (hK : K.PosDef) (hM : M.PosDef)
    {z : ℝ} (hz : 0 ≤ z) (r : ℕ) :
    Commute ((K + z • M)⁻¹ * M) ((K⁻¹ * M) ^ r) :=
  commute_inv_add_smul_mul_inv_mul_pow_of_posDef_add hK hM
    (hK.add_posSemidef (hM.posSemidef.smul hz)) r

end ResolventBridges

/-! ### 4. `M`-Self-Adjointness, Congruence Positivity, and `M`-Weighted Spectral Norm Bounds -/

section SelfAdjointAndNormBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Exact congruence factorization** `pencilFun f K M * M⁻¹ = V * diagonal (f ∘ d) * Vᵀ` in any
`M`-orthonormal pencil eigenbasis `IsPencilEigenbasis K M V d`. -/
theorem IsPencilEigenbasis.pencilFun_mul_inv_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    pencilFun f K M * M⁻¹ = V * diagonal (f ∘ d) * Vᵀ := by
  rw [IsPencilEigenbasis.pencilFun_eq h f, Matrix.mul_assoc _ M M⁻¹,
    mul_nonsing_inv M ((isUnit_iff_isUnit_det M).mp h.isUnit_right), Matrix.mul_one]

/-- Every spectral pencil operator `pencilFun f K M` is `M`-self-adjoint. -/
theorem isWeightedSelfAdjoint_pencilFun (f : ℝ → ℝ) (K M : Matrix n n ℝ) :
    IsWeightedSelfAdjoint M (pencilFun f K M) := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    rw [isWeightedSelfAdjoint_iff_isSymm_mul_inv (posDef_isSymm hKM.2) hKM.2.isUnit,
      IsPencilEigenbasis.pencilFun_mul_inv_eq hVd f, IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · rw [pencilFun_of_not _ hKM]
    exact isWeightedSelfAdjoint_zero M

/-- Euclidean symmetry `(pencilFun f K M * M⁻¹).IsSymm` for all `f`, `K`, and `M`. -/
theorem isSymm_pencilFun_mul_inv (f : ℝ → ℝ) (K M : Matrix n n ℝ) :
    (pencilFun f K M * M⁻¹).IsSymm := by
  by_cases hKM : K.IsSymm ∧ M.PosDef
  · obtain ⟨V, d, hVd, -⟩ := PaperLib.Matrix.PosDef.exists_isPencilEigenbasis hKM.2 hKM.1
    rw [IsPencilEigenbasis.pencilFun_mul_inv_eq hVd f, IsSymm, transpose_mul, transpose_mul,
      transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · rw [pencilFun_of_not _ hKM, Matrix.zero_mul]
    exact isSymm_zero

private lemma isUnit_transpose_inv {V : Matrix n n ℝ} (hV_det : IsUnit V.det) :
    IsUnit (V⁻¹)ᵀ := by
  have hmul : V.det * ((V⁻¹)ᵀ).det = 1 := by
    rw [det_transpose, ← det_mul, mul_nonsing_inv V hV_det, det_one]
  exact (isUnit_iff_isUnit_det _).mpr (IsUnit.of_mul_eq_one_right V.det hmul)

private lemma conj_inv_pencilFun_mul_inv_eq {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    ((V⁻¹)ᵀ)ᵀ * (pencilFun f K M * M⁻¹) * (V⁻¹)ᵀ = diagonal (f ∘ d) := by
  have hV_det : IsUnit V.det := (isUnit_iff_isUnit_det V).mp h.isUnit
  calc ((V⁻¹)ᵀ)ᵀ * (pencilFun f K M * M⁻¹) * (V⁻¹)ᵀ
    _ = (V⁻¹ * V) * diagonal (f ∘ d) * (Vᵀ * (V⁻¹)ᵀ) := by
        rw [transpose_transpose, IsPencilEigenbasis.pencilFun_mul_inv_eq h f]
        simp only [Matrix.mul_assoc]
    _ = diagonal (f ∘ d) := by
        rw [nonsing_inv_mul V hV_det, Matrix.one_mul, ← transpose_mul,
          nonsing_inv_mul V hV_det, transpose_one, Matrix.mul_one]

/-- Under `IsPencilEigenbasis K M V d`, `(pencilFun f K M * M⁻¹).PosSemidef ↔ ∀ i, 0 ≤ f (d i)`. -/
theorem IsPencilEigenbasis.posSemidef_pencilFun_mul_inv_iff {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    (pencilFun f K M * M⁻¹).PosSemidef ↔ ∀ i, 0 ≤ f (d i) :=
  posSemidef_iff_forall_nonneg_of_congruence_diag
    (isUnit_transpose_inv ((isUnit_iff_isUnit_det V).mp h.isUnit))
    (conj_inv_pencilFun_mul_inv_eq h f)

/-- If `IsPencilEigenbasis K M V d` and `∀ i, 0 ≤ f (d i)`, then
`(pencilFun f K M * M⁻¹).PosSemidef`. -/
theorem IsPencilEigenbasis.posSemidef_pencilFun_mul_inv {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {f : ℝ → ℝ} (hf : ∀ i, 0 ≤ f (d i)) :
    (pencilFun f K M * M⁻¹).PosSemidef :=
  (IsPencilEigenbasis.posSemidef_pencilFun_mul_inv_iff h f).mpr hf

/-- Under `IsPencilEigenbasis K M V d`, `(pencilFun f K M * M⁻¹).PosDef ↔ ∀ i, 0 < f (d i)`. -/
theorem IsPencilEigenbasis.posDef_pencilFun_mul_inv_iff {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) :
    (pencilFun f K M * M⁻¹).PosDef ↔ ∀ i, 0 < f (d i) :=
  posDef_iff_forall_pos_of_congruence_diag
    (isUnit_transpose_inv ((isUnit_iff_isUnit_det V).mp h.isUnit))
    (conj_inv_pencilFun_mul_inv_eq h f)

/-- If `IsPencilEigenbasis K M V d` and `∀ i, 0 < f (d i)`, then
`(pencilFun f K M * M⁻¹).PosDef`. -/
theorem IsPencilEigenbasis.posDef_pencilFun_mul_inv {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {f : ℝ → ℝ} (hf : ∀ i, 0 < f (d i)) :
    (pencilFun f K M * M⁻¹).PosDef :=
  (IsPencilEigenbasis.posDef_pencilFun_mul_inv_iff h f).mpr hf

private lemma inner_toEuclideanLin_ofLp (M : Matrix n n ℝ) (u : n → ℝ) :
    ⟪WithLp.toLp 2 u, M.toEuclideanLin (WithLp.toLp 2 u)⟫_ℝ = u ⬝ᵥ (M *ᵥ u) := by
  simpa only [toEuclideanCLM_apply] using
    inner_toEuclideanCLM M (WithLp.toLp 2 u) (WithLp.toLp 2 u)

private lemma dotProduct_mulVec_col_coord {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (c : n → ℝ) :
    (V *ᵥ c) ⬝ᵥ (M *ᵥ (V *ᵥ c)) = ∑ i : n, c i ^ 2 := by
  have hVMV : Vᵀ * M * V = 1 := (isPencilEigenbasis_iff.mp h).1
  calc (V *ᵥ c) ⬝ᵥ (M *ᵥ (V *ᵥ c))
    _ = c ⬝ᵥ (Vᵀ *ᵥ (M *ᵥ (V *ᵥ c))) := (dotProduct_transpose_mulVec_eq V c (M *ᵥ (V *ᵥ c))).symm
    _ = c ⬝ᵥ ((Vᵀ * M * V) *ᵥ c) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = c ⬝ᵥ c := by rw [hVMV, one_mulVec]
    _ = ∑ i : n, c i ^ 2 := by simp only [dotProduct, sq]

/-- **Modal Parseval identity** in `IsPencilEigenbasis K M V d`:
`weightedNorm M (WithLp.toLp 2 v) ^ 2 = ∑ i, ((Vᵀ *ᵥ (M *ᵥ v)) i) ^ 2`. -/
theorem IsPencilEigenbasis.weightedNorm_sq_eq_sum {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (v : n → ℝ) :
    weightedNorm M (WithLp.toLp 2 v) ^ 2 = ∑ i : n, ((Vᵀ *ᵥ (M *ᵥ v)) i) ^ 2 := by
  have hM_det : IsUnit M.det := (isUnit_iff_isUnit_det M).mp h.isUnit_right
  have hVc : V *ᵥ (Vᵀ *ᵥ (M *ᵥ v)) = v := by
    rw [mulVec_mulVec, mulVec_mulVec, ← h.inv_right_eq, nonsing_inv_mul M hM_det, one_mulVec]
  rw [weightedNorm_sq_of_posSemidef h.posDef_right.posSemidef, inner_toEuclideanLin_ofLp]
  conv_lhs => rw [← hVc]
  exact dotProduct_mulVec_col_coord h (Vᵀ *ᵥ (M *ᵥ v))

/-- **Exact squared `M`-weighted norm of `pencilFun f K M *ᵥ v`** in an eigenbasis `(V, d)`:
`weightedNorm M (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) ^ 2 =
∑ i, f (d i) ^ 2 * ((Vᵀ *ᵥ (M *ᵥ v)) i) ^ 2`. -/
theorem IsPencilEigenbasis.weightedNorm_sq_pencilFun_mulVec {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) (f : ℝ → ℝ) (v : n → ℝ) :
    weightedNorm M (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) ^ 2 =
      ∑ i : n, f (d i) ^ 2 * ((Vᵀ *ᵥ (M *ᵥ v)) i) ^ 2 := by
  rw [weightedNorm_sq_of_posSemidef h.posDef_right.posSemidef, inner_toEuclideanLin_ofLp,
    IsPencilEigenbasis.pencilFun_eq h f]
  have hact : (V * diagonal (f ∘ d) * Vᵀ * M) *ᵥ v =
      V *ᵥ (diagonal (f ∘ d) *ᵥ (Vᵀ *ᵥ (M *ᵥ v))) := by
    simp only [mulVec_mulVec, Matrix.mul_assoc]
  rw [hact, dotProduct_mulVec_col_coord h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mulVec_diagonal, Function.comp_apply, mul_pow]

/-- **`M`-weighted operator norm bound for `pencilFun f K M`:** if `IsPencilEigenbasis K M V d` and
`∀ i, |f (d i)| ≤ C`, then
`weightedNorm M (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) ≤ C * weightedNorm M (WithLp.toLp 2 v)`. -/
theorem IsPencilEigenbasis.weightedNorm_pencilFun_mulVec_le {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {f : ℝ → ℝ} {C : ℝ} (hf : ∀ i, |f (d i)| ≤ C) (v : n → ℝ) :
    weightedNorm M (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) ≤
      C * weightedNorm M (WithLp.toLp 2 v) := by
  rcases isEmpty_or_nonempty n with hE | hne
  · rw [Subsingleton.elim (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) 0,
      Subsingleton.elim (WithLp.toLp 2 v) 0, weightedNorm_zero, mul_zero]
  · obtain ⟨i₀⟩ := hne
    have hC : 0 ≤ C := (abs_nonneg (f (d i₀))).trans (hf i₀)
    have hsq : weightedNorm M (WithLp.toLp 2 (pencilFun f K M *ᵥ v)) ^ 2 ≤
        (C * weightedNorm M (WithLp.toLp 2 v)) ^ 2 := by
      rw [IsPencilEigenbasis.weightedNorm_sq_pencilFun_mulVec h f v, mul_pow,
        IsPencilEigenbasis.weightedNorm_sq_eq_sum h v, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hfi : f (d i) ^ 2 ≤ C ^ 2 := sq_le_sq.mpr (by rw [abs_of_nonneg hC]; exact hf i)
      exact mul_le_mul_of_nonneg_right hfi (sq_nonneg _)
    exact le_of_sq_le_sq hsq (mul_nonneg hC (weightedNorm_nonneg M _))

/-- **`M`-weighted spectral error bound for `pencilFun f K M - pencilFun g K M`:** if
`IsPencilEigenbasis K M V d` and `∀ i, |f (d i) - g (d i)| ≤ C`, then for every `v : n → ℝ`,
`weightedNorm M (WithLp.toLp 2 ((pencilFun f K M - pencilFun g K M) *ᵥ v)) ≤
C * weightedNorm M (WithLp.toLp 2 v)`. -/
theorem IsPencilEigenbasis.weightedNorm_pencilFun_sub_mulVec_le {K M V : Matrix n n ℝ} {d : n → ℝ}
    (h : IsPencilEigenbasis K M V d) {f g : ℝ → ℝ} {C : ℝ} (hfg : ∀ i, |f (d i) - g (d i)| ≤ C)
    (v : n → ℝ) :
    weightedNorm M (WithLp.toLp 2 ((pencilFun f K M - pencilFun g K M) *ᵥ v)) ≤
      C * weightedNorm M (WithLp.toLp 2 v) := by
  rw [← pencilFun_sub]
  exact IsPencilEigenbasis.weightedNorm_pencilFun_mulVec_le h hfg v

/-- `EuclideanSpace` formulation of `IsPencilEigenbasis.weightedNorm_pencilFun_sub_mulVec_le`. -/
theorem IsPencilEigenbasis.weightedNorm_pencilFun_sub_toEuclideanLin_le {K M V : Matrix n n ℝ}
    {d : n → ℝ} (h : IsPencilEigenbasis K M V d) {f g : ℝ → ℝ} {C : ℝ}
    (hfg : ∀ i, |f (d i) - g (d i)| ≤ C) (x : EuclideanSpace ℝ n) :
    weightedNorm M ((pencilFun f K M - pencilFun g K M).toEuclideanLin x) ≤
      C * weightedNorm M x :=
  IsPencilEigenbasis.weightedNorm_pencilFun_sub_mulVec_le h hfg x.ofLp

end SelfAdjointAndNormBounds

/-! ### 5. Nontrivial `Fin 2` Positive and Negative Witnesses -/

section Witnesses

/-- **Two-dimensional non-scalar positive-definite coupled pencil witness** on `Fin 2`:
`K = [[2, -2], [-2, 5]]` and `M = [[1, -1], [-1, 2]]` have `M`-orthonormal eigenbasis
`V = [[1, 1], [0, 1]]` with distinct eigenvalues `d = ![2, 3]`, non-Euclidean-symmetric yet
`M`-self-adjoint generator `pencilFun id K M = [[2, 1], [0, 3]]`, and exact resolvent bridge at
`z = 1`. -/
theorem pencilFun_fin_two_witness :
    let K : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 5 else -2
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
    let V : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
    let d : Fin 2 → ℝ := ![2, 3]
    Nontrivial (Fin 2) ∧ K 0 1 ≠ 0 ∧ M 0 1 ≠ 0 ∧ K.PosDef ∧ M.PosDef ∧
      IsPencilEigenbasis K M V d ∧
      IsWeightedSelfAdjoint M (pencilFun id K M) ∧
      ¬ (pencilFun id K M).IsSymm ∧
      pencilFun (fun x ↦ x ^ 2) K M *ᵥ ![1, 0] = ![4, 0] ∧
      pencilFun (fun x ↦ x ^ 2) K M *ᵥ ![1, 1] = ![9, 9] ∧
      (K + (1 : ℝ) • M)⁻¹ * M = pencilFun (fun x ↦ (x + 1)⁻¹) K M := by
  dsimp only
  set K : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 2 else if i = 1 ∧ j = 1 then 5 else -2
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
  set V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
  set d : Fin 2 → ℝ := ![2, 3]
  have hVd : IsPencilEigenbasis K M V d :=
    isPencilEigenbasis_iff.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;>
            simp [V, M, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num,
       by ext i j; fin_cases i <;> fin_cases j <;>
            simp [V, K, d, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num⟩
  have hM : M.PosDef := hVd.posDef_right
  have hK : K.PosDef := hVd.posDef_iff.mpr fun j ↦ by fin_cases j <;> simp [d]
  have hcol0 : (fun i : Fin 2 ↦ V i 0) = ![1, 0] := by ext i; fin_cases i <;> simp [V]
  have hcol1 : (fun i : Fin 2 ↦ V i 1) = ![1, 1] := by ext i; fin_cases i <;> simp [V]
  refine ⟨inferInstance, by simp [K], by simp [M], hK, hM, hVd,
    isWeightedSelfAdjoint_pencilFun id K M, ?_, ?_, ?_,
    inv_add_smul_mul_eq_pencilFun_of_posDef hK hM zero_le_one⟩
  · intro hsym
    have h01 := congr_fun₂ hsym.eq 1 0
    rw [transpose_apply, IsPencilEigenbasis.pencilFun_eq hVd id] at h01
    simp only [V, M, d, Function.id_comp, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      transpose_apply, diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h01
    norm_num at h01
  · have hact := IsPencilEigenpair.pencilFun_mulVec (posDef_isSymm hK) hM
      (hVd.isPencilEigenpair 0) (fun x ↦ x ^ 2)
    rw [hcol0] at hact
    rw [hact]; ext i; fin_cases i <;> simp [d]; norm_num
  · have hact := IsPencilEigenpair.pencilFun_mulVec (posDef_isSymm hK) hM
      (hVd.isPencilEigenpair 1) (fun x ↦ x ^ 2)
    rw [hcol1] at hact
    rw [hact]; ext i; fin_cases i <;> simp [d] <;> norm_num

/-- **Two-dimensional negative witness for `IsWeightedSelfAdjoint`:** for the coupled
positive-definite metric `M = [[1, -1], [-1, 2]]` on `Fin 2`, the Euclidean-symmetric projection
`diagonal ![1, 0]` is *not* `M`-self-adjoint, whereas `galerkinMatrix M (diagonal ![1, 0])` is. -/
theorem not_isWeightedSelfAdjoint_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
    let P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    Nontrivial (Fin 2) ∧ M.PosDef ∧ P.IsSymm ∧ ¬ IsWeightedSelfAdjoint M P ∧
      IsWeightedSelfAdjoint M (galerkinMatrix M P) := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then 2 else -1
  set P : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  set V : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 0 else 1
  have hVd : IsPencilEigenbasis M M V ![1, 1] :=
    isPencilEigenbasis_iff.mpr
      ⟨by ext i j; fin_cases i <;> fin_cases j <;>
            simp [V, M, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num,
       by ext i j; fin_cases i <;> fin_cases j <;>
            simp [V, M, Matrix.mul_apply, Fin.sum_univ_two, Function.swap]; norm_num⟩
  have hM : M.PosDef := hVd.posDef_right
  have hPsym : P.IsSymm := isSymm_diagonal ![1, 0]
  refine ⟨inferInstance, hM, hPsym, ?_,
    (isWeightedSelfAdjoint_galerkinMatrix_iff (posDef_isSymm hM) hM.isUnit).mpr hPsym⟩
  rw [isWeightedSelfAdjoint_iff_isSymm_mul (posDef_isSymm hM) hM.isUnit]
  intro hsym
  have h01 := congr_fun₂ hsym.eq 0 1
  simp [M, P, Matrix.mul_apply, Fin.sum_univ_two] at h01

end Witnesses

end Matrix
