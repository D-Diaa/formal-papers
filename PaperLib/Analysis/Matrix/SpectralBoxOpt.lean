module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.HermitianSpectralCount
import PaperLib.Analysis.Matrix.SpectralPartition.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Spectral Box Semidefinite Optimization and Positive-Definite Congruence

This module develops trace-linear semidefinite optimization over Löwner matrix intervals
`[0, S] = {M | 0 ≤ M ≤ S}` and `[0, 1] = {P | 0 ≤ P ≤ 1}` on real symmetric matrices
`Matrix n n ℝ` (`Matrix.PosSemidef`, `Matrix.PosDef`, `Matrix.IsHermitian`).

1. **Positive-definite square-root congruence on `[0, S]`**: for `S : Matrix n n ℝ` with
   `hS : S.PosDef`, `sqrtCongr S P = CFC.sqrt S * P * CFC.sqrt S` and
   `invSqrtCongr S M = (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹` induce a rank-preserving bijection
   between `loewnerBox 1` and `loewnerBox S`, transporting trace objectives via
   `tr(V * sqrtCongr S P) = tr(sqrtCongr S (2⁻¹ • (V + Vᵀ)) * P)` for symmetric `P` and
   preserving global minimizers as well as minimum-rank minimizers.
2. **Spectral negative-eigenspace projection and box minimization `min_{0 ≤ P ≤ 1} tr(B P)`**:
   for real symmetric `B : Matrix n n ℝ` (`hB : B.IsHermitian`), the orthogonal projection
   `negEigenProj B hB` onto the strictly negative eigenspace of `B` is symmetric, idempotent,
   feasible in `loewnerBox 1`, attains the global minimum trace
   `∑ i, min (hB.eigenvalues i) 0`, and has rank equal to `#{i | hB.eigenvalues i < 0}`.
   Complementary slackness shows every optimal feasible `P` satisfies
   `(P - negEigenProj B hB).PosSemidef` and `(negEigenProj B hB).rank ≤ P.rank`, with
   equality iff `P = negEigenProj B hB`, yielding eigenbasis independence of `negEigenProj`.
3. **Domain-authentic `Fin 2` witnesses**: non-diagonal and positive-definite congruence
   witnesses contrasting a strict-slack suboptimal competitor against a higher-rank optimal
   competitor.

## Main declarations

- `Matrix.loewnerBox`, `Matrix.sqrtCongr`, `Matrix.invSqrtCongr`,
  `Matrix.PosDef.sqrtCongrLinearEquiv`, `Matrix.PosDef.loewnerBoxEquiv`,
  `Matrix.PosDef.posSemidef_sqrtCongr_iff`, `Matrix.PosDef.posSemidef_sub_sqrtCongr_iff`,
  `Matrix.PosDef.rank_sqrtCongr`, `Matrix.trace_mul_sqrtCongr`,
  `Matrix.trace_mul_sqrtCongr_of_isSymm`, `Matrix.trace_mul_sqrtCongr_of_isHermitian`,
  `Matrix.PosDef.isLeast_trace_loewnerBox_iff`,
  `Matrix.PosDef.isMinimizer_sqrtCongr_loewnerBox_iff`,
  `Matrix.PosDef.isMinRankMinimizer_sqrtCongr_loewnerBox_iff`,
  `Matrix.PosDef.unique_minRankMinimizer_sqrtCongr_loewnerBox_iff`.
- `Matrix.negEigenProj`, `Matrix.negEigenProj_eq_conj_diagonal`,
  `Matrix.isHermitian_negEigenProj`, `Matrix.isSymm_negEigenProj`,
  `Matrix.posSemidef_negEigenProj`, `Matrix.posSemidef_one_sub_negEigenProj`,
  `Matrix.negEigenProj_mul_negEigenProj`, `Matrix.isStarProjection_negEigenProj`,
  `Matrix.trace_mul_negEigenProj`, `Matrix.trace_mul_negEigenProj_eq_sum_filter`,
  `Matrix.rank_negEigenProj`, `Matrix.sum_min_eigenvalues_zero_le_trace_mul`,
  `Matrix.sum_min_eigenvalues_zero_nonpos`, `Matrix.sum_min_eigenvalues_zero_eq_zero_iff`,
  `Matrix.sum_min_eigenvalues_zero_lt_zero_iff`, `Matrix.isLeast_trace_loewnerBox_one`,
  `Matrix.trace_mul_eq_sum_min_eigenvalues_zero_iff`,
  `Matrix.posSemidef_sub_negEigenProj_of_trace_eq`, `Matrix.rank_negEigenProj_le_of_trace_eq`,
  `Matrix.rank_le_rank_negEigenProj_iff_eq`, `Matrix.rank_eq_rank_negEigenProj_iff_eq`,
  `Matrix.negEigenProj_eq_sum_orthonormalBasis`, `Matrix.PosDef.loewnerBox_minimization_char`.
- `Matrix.exists_spectral_box_opt_witness_fin_two`,
  `Matrix.exists_posDef_box_opt_witness_fin_two`.
-/

@[expose] public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder

namespace Matrix

/-! ### 1. Positive-Definite Square-Root Congruence on the Löwner Box `[0, S]` -/

section SquareRootCongruence

/-- The Löwner matrix interval `[0, S] = {M : Matrix n n ℝ | M.PosSemidef ∧ (S - M).PosSemidef}`. -/
def loewnerBox {n : Type*} (S : Matrix n n ℝ) : Set (Matrix n n ℝ) :=
  {M | M.PosSemidef ∧ (S - M).PosSemidef}

/-- Definitional expansion of `Matrix.loewnerBox`. -/
theorem loewnerBox_def {n : Type*} (S : Matrix n n ℝ) :
    loewnerBox S = {M | M.PosSemidef ∧ (S - M).PosSemidef} := rfl

@[simp, grind =]
theorem mem_loewnerBox_iff {n : Type*} (S M : Matrix n n ℝ) :
    M ∈ loewnerBox S ↔ M.PosSemidef ∧ (S - M).PosSemidef := Iff.rfl

/-- Characterization of `Matrix.loewnerBox S` via the Loewner partial order `0 ≤ M ∧ M ≤ S`. -/
theorem mem_loewnerBox_iff_le {n : Type*} (S M : Matrix n n ℝ) :
    M ∈ loewnerBox S ↔ 0 ≤ M ∧ M ≤ S := by
  rw [mem_loewnerBox_iff, nonneg_iff_posSemidef, le_iff]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Symmetric square-root congruence map `P ↦ CFC.sqrt S * P * CFC.sqrt S`. -/
def sqrtCongr (S P : Matrix n n ℝ) : Matrix n n ℝ := CFC.sqrt S * P * CFC.sqrt S

/-- Definitional expansion of `Matrix.sqrtCongr`. -/
theorem sqrtCongr_def (S P : Matrix n n ℝ) :
    sqrtCongr S P = CFC.sqrt S * P * CFC.sqrt S := rfl

@[simp, grind =]
theorem sqrtCongr_zero (S : Matrix n n ℝ) : sqrtCongr S 0 = 0 := by simp [sqrtCongr_def]

@[simp, grind =]
theorem sqrtCongr_add (S A B : Matrix n n ℝ) :
    sqrtCongr S (A + B) = sqrtCongr S A + sqrtCongr S B := by
  simp [sqrtCongr_def, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =]
theorem sqrtCongr_sub (S A B : Matrix n n ℝ) :
    sqrtCongr S (A - B) = sqrtCongr S A - sqrtCongr S B := by
  simp [sqrtCongr_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =]
theorem sqrtCongr_neg (S A : Matrix n n ℝ) : sqrtCongr S (-A) = -sqrtCongr S A := by
  simp [sqrtCongr_def]

@[simp, grind =]
theorem sqrtCongr_smul (S : Matrix n n ℝ) (c : ℝ) (A : Matrix n n ℝ) :
    sqrtCongr S (c • A) = c • sqrtCongr S A := by simp [sqrtCongr_def]

@[simp, grind =]
theorem sqrtCongr_transpose (S P : Matrix n n ℝ) : (sqrtCongr S P)ᵀ = sqrtCongr S Pᵀ := by
  have hT : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  simp [sqrtCongr_def, Matrix.mul_assoc, hT]

/-- `Matrix.sqrtCongr S` preserves symmetry (`IsHermitian`). -/
theorem isHermitian_sqrtCongr (S : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    (sqrtCongr S P).IsHermitian := isHermitian_sqrt_mul_mul_sqrt S hP

/-- `Matrix.sqrtCongr S` preserves symmetry (`IsSymm`). -/
theorem isSymm_sqrtCongr (S : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (sqrtCongr S P).IsSymm := by rw [IsSymm, sqrtCongr_transpose, hP.eq]

/-- `Matrix.sqrtCongr S` preserves positive semidefiniteness. -/
theorem posSemidef_sqrtCongr (S : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (sqrtCongr S P).PosSemidef := by
  have hconj : (CFC.sqrt S)ᴴ = CFC.sqrt S :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  simpa only [sqrtCongr_def, hconj] using hP.mul_mul_conjTranspose_same (CFC.sqrt S)

/-- Inverse square-root congruence map `M ↦ (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹`. -/
def invSqrtCongr (S M : Matrix n n ℝ) : Matrix n n ℝ :=
  (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹

/-- Definitional expansion of `Matrix.invSqrtCongr`. -/
theorem invSqrtCongr_def (S M : Matrix n n ℝ) :
    invSqrtCongr S M = (CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹ := rfl

@[simp, grind =]
theorem invSqrtCongr_zero (S : Matrix n n ℝ) : invSqrtCongr S 0 = 0 := by simp [invSqrtCongr_def]

@[simp, grind =]
theorem invSqrtCongr_add (S A B : Matrix n n ℝ) :
    invSqrtCongr S (A + B) = invSqrtCongr S A + invSqrtCongr S B := by
  simp [invSqrtCongr_def, Matrix.mul_add, Matrix.add_mul]

@[simp, grind =]
theorem invSqrtCongr_sub (S A B : Matrix n n ℝ) :
    invSqrtCongr S (A - B) = invSqrtCongr S A - invSqrtCongr S B := by
  simp [invSqrtCongr_def, Matrix.mul_sub, Matrix.sub_mul]

@[simp, grind =]
theorem invSqrtCongr_neg (S A : Matrix n n ℝ) : invSqrtCongr S (-A) = -invSqrtCongr S A := by
  simp [invSqrtCongr_def]

@[simp, grind =]
theorem invSqrtCongr_smul (S : Matrix n n ℝ) (c : ℝ) (A : Matrix n n ℝ) :
    invSqrtCongr S (c • A) = c • invSqrtCongr S A := by simp [invSqrtCongr_def]

@[simp, grind =]
theorem invSqrtCongr_transpose (S M : Matrix n n ℝ) :
    (invSqrtCongr S M)ᵀ = invSqrtCongr S Mᵀ := by
  have hT : ((CFC.sqrt S)⁻¹)ᵀ = (CFC.sqrt S)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, ← conjTranspose_eq_transpose_of_trivial]
    exact congrArg (·⁻¹) (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  simp [invSqrtCongr_def, Matrix.mul_assoc, hT]

/-- `Matrix.invSqrtCongr S` preserves positive semidefiniteness. -/
theorem posSemidef_invSqrtCongr (S : Matrix n n ℝ) {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    (invSqrtCongr S M).PosSemidef := by
  have hconj : ((CFC.sqrt S)⁻¹)ᴴ = (CFC.sqrt S)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv,
      ← conjTranspose_eq_transpose_of_trivial]
    exact congrArg (·⁻¹) (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  simpa only [invSqrtCongr_def, hconj] using hM.mul_mul_conjTranspose_same (CFC.sqrt S)⁻¹

namespace PosDef

/-- For positive-definite `S`, `CFC.sqrt S` is a unit in `Matrix n n ℝ`. -/
theorem isUnit_cfcSqrt {S : Matrix n n ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S) :=
  (isStrictlyPositive_iff_posDef.mpr hS).isUnit_cfcSqrt S

private lemma cfcSqrt_mul_inv {S : Matrix n n ℝ} (hS : S.PosDef) :
    CFC.sqrt S * (CFC.sqrt S)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_cfcSqrt)

private lemma inv_cfcSqrt_mul {S : Matrix n n ℝ} (hS : S.PosDef) :
    (CFC.sqrt S)⁻¹ * CFC.sqrt S = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_cfcSqrt)

private lemma isUnit_det_cfcSqrt {S : Matrix n n ℝ} (hS : S.PosDef) : IsUnit (CFC.sqrt S).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit_cfcSqrt

private lemma isUnit_det_inv_cfcSqrt {S : Matrix n n ℝ} (hS : S.PosDef) :
    IsUnit ((CFC.sqrt S)⁻¹).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_nonsing_inv_iff.mpr hS.isUnit_cfcSqrt)

@[simp, grind =]
theorem sqrtCongr_one {S : Matrix n n ℝ} (hS : S.PosDef) : sqrtCongr S 1 = S := by
  rw [sqrtCongr_def, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]

@[simp, grind =]
theorem invSqrtCongr_sqrtCongr {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    invSqrtCongr S (sqrtCongr S P) = P := by
  calc (CFC.sqrt S)⁻¹ * (CFC.sqrt S * P * CFC.sqrt S) * (CFC.sqrt S)⁻¹
      = ((CFC.sqrt S)⁻¹ * CFC.sqrt S) * P * (CFC.sqrt S * (CFC.sqrt S)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = P := by rw [hS.inv_cfcSqrt_mul, hS.cfcSqrt_mul_inv, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem sqrtCongr_invSqrtCongr {S : Matrix n n ℝ} (hS : S.PosDef) (M : Matrix n n ℝ) :
    sqrtCongr S (invSqrtCongr S M) = M := by
  calc CFC.sqrt S * ((CFC.sqrt S)⁻¹ * M * (CFC.sqrt S)⁻¹) * CFC.sqrt S
      = (CFC.sqrt S * (CFC.sqrt S)⁻¹) * M * ((CFC.sqrt S)⁻¹ * CFC.sqrt S) := by
        simp only [Matrix.mul_assoc]
    _ = M := by rw [hS.cfcSqrt_mul_inv, hS.inv_cfcSqrt_mul, Matrix.one_mul, Matrix.mul_one]

@[simp, grind =]
theorem invSqrtCongr_self {S : Matrix n n ℝ} (hS : S.PosDef) : invSqrtCongr S S = 1 := by
  calc invSqrtCongr S S = invSqrtCongr S (sqrtCongr S 1) := by rw [hS.sqrtCongr_one]
    _ = 1 := hS.invSqrtCongr_sqrtCongr 1

/-- For positive-definite `S`, `Matrix.sqrtCongr S` is injective. -/
theorem sqrtCongr_injective {S : Matrix n n ℝ} (hS : S.PosDef) : Function.Injective (sqrtCongr S) :=
  Function.LeftInverse.injective hS.invSqrtCongr_sqrtCongr

/-- For positive-definite `S`, `Matrix.invSqrtCongr S` is injective. -/
theorem invSqrtCongr_injective {S : Matrix n n ℝ} (hS : S.PosDef) :
    Function.Injective (invSqrtCongr S) :=
  Function.LeftInverse.injective hS.sqrtCongr_invSqrtCongr

/-- Symmetric square-root congruence as a real linear equivalence on `Matrix n n ℝ`. -/
def sqrtCongrLinearEquiv {S : Matrix n n ℝ} (hS : S.PosDef) :
    Matrix n n ℝ ≃ₗ[ℝ] Matrix n n ℝ where
  toFun := sqrtCongr S
  invFun := invSqrtCongr S
  left_inv := hS.invSqrtCongr_sqrtCongr
  right_inv := hS.sqrtCongr_invSqrtCongr
  map_add' := sqrtCongr_add S
  map_smul' := sqrtCongr_smul S

@[simp]
theorem sqrtCongrLinearEquiv_apply {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    hS.sqrtCongrLinearEquiv P = sqrtCongr S P := rfl

@[simp]
theorem sqrtCongrLinearEquiv_symm_apply {S : Matrix n n ℝ} (hS : S.PosDef) (M : Matrix n n ℝ) :
    hS.sqrtCongrLinearEquiv.symm M = invSqrtCongr S M := rfl

/-- Positive semidefiniteness is invariant under `sqrtCongr S` for positive-definite `S`. -/
theorem posSemidef_sqrtCongr_iff {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    (sqrtCongr S P).PosSemidef ↔ P.PosSemidef :=
  ⟨fun h ↦ by simpa only [hS.invSqrtCongr_sqrtCongr] using posSemidef_invSqrtCongr S h,
    posSemidef_sqrtCongr S⟩

/-- Positive semidefiniteness is invariant under `invSqrtCongr S` for positive-definite `S`. -/
theorem posSemidef_invSqrtCongr_iff {S : Matrix n n ℝ} (hS : S.PosDef) (M : Matrix n n ℝ) :
    (invSqrtCongr S M).PosSemidef ↔ M.PosSemidef :=
  ⟨fun h ↦ by simpa only [hS.sqrtCongr_invSqrtCongr] using posSemidef_sqrtCongr S h,
    posSemidef_invSqrtCongr S⟩

/-- Symmetry (`IsHermitian`) is invariant under `sqrtCongr S` for positive-definite `S`. -/
theorem isHermitian_sqrtCongr_iff {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    (sqrtCongr S P).IsHermitian ↔ P.IsHermitian := by
  refine ⟨fun h ↦ ?_, isHermitian_sqrtCongr S⟩
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have htr : (sqrtCongr S P)ᵀ = sqrtCongr S P := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.eq
  rw [sqrtCongr_transpose] at htr
  exact hS.sqrtCongr_injective htr

/-- Upper Löwner box bound equivalence: `(S - sqrtCongr S P).PosSemidef ↔ (1 - P).PosSemidef`. -/
theorem posSemidef_sub_sqrtCongr_iff {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    (S - sqrtCongr S P).PosSemidef ↔ (1 - P).PosSemidef := by
  rw [show S - sqrtCongr S P = sqrtCongr S (1 - P) by rw [sqrtCongr_sub, hS.sqrtCongr_one],
    hS.posSemidef_sqrtCongr_iff]

/-- Inverse upper Löwner box bound equivalence:
`(1 - invSqrtCongr S M).PosSemidef ↔ (S - M).PosSemidef`. -/
theorem posSemidef_one_sub_invSqrtCongr_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (M : Matrix n n ℝ) : (1 - invSqrtCongr S M).PosSemidef ↔ (S - M).PosSemidef := by
  rw [show 1 - invSqrtCongr S M = invSqrtCongr S (S - M) by
    rw [invSqrtCongr_sub, hS.invSqrtCongr_self], hS.posSemidef_invSqrtCongr_iff]

/-- Congruence by `CFC.sqrt S` preserves matrix rank when `S` is positive definite. -/
theorem rank_sqrtCongr {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    (sqrtCongr S P).rank = P.rank := by
  rw [sqrtCongr_def, rank_mul_eq_left_of_isUnit_det _ _ hS.isUnit_det_cfcSqrt,
    rank_mul_eq_right_of_isUnit_det _ _ hS.isUnit_det_cfcSqrt]

/-- Inverse congruence by `(CFC.sqrt S)⁻¹` preserves matrix rank when `S` is positive
definite. -/
theorem rank_invSqrtCongr {S : Matrix n n ℝ} (hS : S.PosDef) (M : Matrix n n ℝ) :
    (invSqrtCongr S M).rank = M.rank := by
  rw [invSqrtCongr_def, rank_mul_eq_left_of_isUnit_det _ _ hS.isUnit_det_inv_cfcSqrt,
    rank_mul_eq_right_of_isUnit_det _ _ hS.isUnit_det_inv_cfcSqrt]

end PosDef

/-- Trace congruence identity `(V * sqrtCongr S P).trace = (sqrtCongr S V * P).trace`. -/
theorem trace_mul_sqrtCongr (S V P : Matrix n n ℝ) :
    (V * sqrtCongr S P).trace = (sqrtCongr S V * P).trace := by
  calc (V * (CFC.sqrt S * P * CFC.sqrt S)).trace
      = ((V * CFC.sqrt S * P) * CFC.sqrt S).trace := by simp only [Matrix.mul_assoc]
    _ = (CFC.sqrt S * (V * CFC.sqrt S * P)).trace := trace_mul_comm _ _
    _ = ((CFC.sqrt S * V * CFC.sqrt S) * P).trace := by simp only [Matrix.mul_assoc]

private lemma trace_transpose_mul_sqrtCongr (S V P : Matrix n n ℝ) (hP : Pᵀ = P) :
    (Vᵀ * sqrtCongr S P).trace = (V * sqrtCongr S P).trace := by
  calc (Vᵀ * sqrtCongr S P).trace
      = ((Vᵀ * sqrtCongr S P)ᵀ).trace := (trace_transpose _).symm
    _ = (sqrtCongr S P * V).trace := by
        rw [transpose_mul, sqrtCongr_transpose, hP, transpose_transpose]
    _ = (V * sqrtCongr S P).trace := trace_mul_comm _ _

/-- Symmetrized trace congruence identity for real symmetric (`IsSymm`) matrices `P`. -/
theorem trace_mul_sqrtCongr_of_isSymm (S V : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P.IsSymm) :
    (V * sqrtCongr S P).trace = (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace := by
  rw [← trace_mul_sqrtCongr, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add,
    trace_transpose_mul_sqrtCongr S V P hP.eq, ← two_mul, smul_eq_mul]
  ring

/-- Symmetrized trace congruence identity for real symmetric (`IsHermitian`) matrices `P`. -/
theorem trace_mul_sqrtCongr_of_isHermitian (S V : Matrix n n ℝ) {P : Matrix n n ℝ}
    (hP : P.IsHermitian) :
    (V * sqrtCongr S P).trace = (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace :=
  trace_mul_sqrtCongr_of_isSymm S V
    (by simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using hP.eq)

/-- Symmetrized trace identity expressed via `invSqrtCongr S M` for positive-definite `S` and
Hermitian `M`. -/
theorem PosDef.trace_mul_eq_trace_symm_invSqrtCongr {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    (V * M).trace = (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * invSqrtCongr S M).trace := by
  have hinv : (invSqrtCongr S M).IsHermitian :=
    (hS.isHermitian_sqrtCongr_iff _).mp (by simpa [hS.sqrtCongr_invSqrtCongr] using hM)
  calc (V * M).trace
      = (V * sqrtCongr S (invSqrtCongr S M)).trace := by rw [hS.sqrtCongr_invSqrtCongr]
    _ = (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * invSqrtCongr S M).trace :=
        trace_mul_sqrtCongr_of_isHermitian S V hinv

namespace PosDef

/-- `sqrtCongr S P ∈ loewnerBox S` if and only if `P ∈ loewnerBox 1`. -/
theorem sqrtCongr_mem_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef) (P : Matrix n n ℝ) :
    sqrtCongr S P ∈ loewnerBox S ↔ P ∈ loewnerBox 1 := by
  rw [mem_loewnerBox_iff, mem_loewnerBox_iff, hS.posSemidef_sqrtCongr_iff,
    hS.posSemidef_sub_sqrtCongr_iff]

/-- `invSqrtCongr S M ∈ loewnerBox 1` if and only if `M ∈ loewnerBox S`. -/
theorem invSqrtCongr_mem_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef) (M : Matrix n n ℝ) :
    invSqrtCongr S M ∈ loewnerBox 1 ↔ M ∈ loewnerBox S := by
  rw [← hS.sqrtCongr_mem_loewnerBox_iff, hS.sqrtCongr_invSqrtCongr]

/-- Bijection between `loewnerBox 1` and `loewnerBox S` induced by `sqrtCongr S`. -/
def loewnerBoxEquiv {S : Matrix n n ℝ} (hS : S.PosDef) :
    loewnerBox (1 : Matrix n n ℝ) ≃ loewnerBox S where
  toFun P := ⟨sqrtCongr S P.1, (hS.sqrtCongr_mem_loewnerBox_iff P.1).mpr P.2⟩
  invFun M := ⟨invSqrtCongr S M.1, (hS.invSqrtCongr_mem_loewnerBox_iff M.1).mpr M.2⟩
  left_inv P := Subtype.ext (hS.invSqrtCongr_sqrtCongr P.1)
  right_inv M := Subtype.ext (hS.sqrtCongr_invSqrtCongr M.1)

@[simp]
theorem loewnerBoxEquiv_apply {S : Matrix n n ℝ} (hS : S.PosDef)
    (P : loewnerBox (1 : Matrix n n ℝ)) :
    (hS.loewnerBoxEquiv P : Matrix n n ℝ) = sqrtCongr S P.1 := rfl

@[simp]
theorem loewnerBoxEquiv_symm_apply {S : Matrix n n ℝ} (hS : S.PosDef) (M : loewnerBox S) :
    (hS.loewnerBoxEquiv.symm M : Matrix n n ℝ) = invSqrtCongr S M.1 := rfl

/-- `hS.loewnerBoxEquiv` preserves matrix rank. -/
theorem rank_loewnerBoxEquiv {S : Matrix n n ℝ} (hS : S.PosDef)
    (P : loewnerBox (1 : Matrix n n ℝ)) :
    (hS.loewnerBoxEquiv P : Matrix n n ℝ).rank = (P : Matrix n n ℝ).rank :=
  hS.rank_sqrtCongr P.1

/-- On `loewnerBox 1`, `(V * sqrtCongr S P).trace` equals
`(sqrtCongr S (2⁻¹ • (V + Vᵀ)) * P).trace`. -/
theorem trace_mul_mem_loewnerBox_eq {S : Matrix n n ℝ} (_hS : S.PosDef) (V : Matrix n n ℝ)
    {P : Matrix n n ℝ} (hP : P ∈ loewnerBox 1) :
    (V * sqrtCongr S P).trace = (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace :=
  trace_mul_sqrtCongr_of_isHermitian S V hP.1.isHermitian

/-- Equivalence of lower bounds for trace-linear objectives over `loewnerBox S` and
`loewnerBox 1`. -/
theorem forall_mem_loewnerBox_le_trace_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) (c : ℝ) :
    (∀ M ∈ loewnerBox S, c ≤ (V * M).trace) ↔
      (∀ P ∈ loewnerBox 1, c ≤ (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace) := by
  refine ⟨fun h P hP ↦ ?_, fun h M hM ↦ ?_⟩
  · rw [← hS.trace_mul_mem_loewnerBox_eq V hP]
    exact h _ ((hS.sqrtCongr_mem_loewnerBox_iff P).mpr hP)
  · have hinv : invSqrtCongr S M ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
    have htr := h (invSqrtCongr S M) hinv
    rwa [← hS.trace_mul_mem_loewnerBox_eq V hinv, hS.sqrtCongr_invSqrtCongr] at htr

/-- Equivalence of least objective values over `loewnerBox S` and `loewnerBox 1`. -/
theorem isLeast_trace_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) (c : ℝ) :
    IsLeast ((fun M ↦ (V * M).trace) '' loewnerBox S) c ↔
      IsLeast ((fun P ↦ (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace) '' loewnerBox 1) c := by
  constructor
  · rintro ⟨⟨M, hM, rfl⟩, hlb⟩
    have hinv : invSqrtCongr S M ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
    refine ⟨⟨invSqrtCongr S M, hinv, ?_⟩, ?_⟩
    · dsimp only; rw [← hS.trace_mul_mem_loewnerBox_eq V hinv, hS.sqrtCongr_invSqrtCongr]
    · rintro _ ⟨P, hP, rfl⟩; dsimp only; rw [← hS.trace_mul_mem_loewnerBox_eq V hP]
      exact hlb ⟨sqrtCongr S P, (hS.sqrtCongr_mem_loewnerBox_iff P).mpr hP, rfl⟩
  · rintro ⟨⟨P, hP, rfl⟩, hlb⟩
    refine ⟨⟨sqrtCongr S P, (hS.sqrtCongr_mem_loewnerBox_iff P).mpr hP,
      hS.trace_mul_mem_loewnerBox_eq V hP⟩, ?_⟩
    rintro _ ⟨M, hM, rfl⟩
    have hinv : invSqrtCongr S M ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
    have hle := hlb ⟨invSqrtCongr S M, hinv, rfl⟩
    dsimp only at hle ⊢
    rwa [← hS.trace_mul_mem_loewnerBox_eq V hinv, hS.sqrtCongr_invSqrtCongr] at hle

/-- Preservation of global minimizers under `sqrtCongr S` between `loewnerBox 1` and
`loewnerBox S`. -/
theorem isMinimizer_sqrtCongr_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P ∈ loewnerBox 1) :
    (∀ M ∈ loewnerBox S, (V * sqrtCongr S P).trace ≤ (V * M).trace) ↔
      (∀ Q ∈ loewnerBox 1,
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace ≤
          (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * Q).trace) := by
  rw [hS.forall_mem_loewnerBox_le_trace_iff, hS.trace_mul_mem_loewnerBox_eq V hP]

/-- Preservation of minimum-rank global minimizers under `sqrtCongr S` between `loewnerBox 1`
and `loewnerBox S`. -/
theorem isMinRankMinimizer_sqrtCongr_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P ∈ loewnerBox 1) :
    ((∀ M ∈ loewnerBox S, (V * sqrtCongr S P).trace ≤ (V * M).trace) ∧
      ∀ M ∈ loewnerBox S,
        (V * M).trace = (V * sqrtCongr S P).trace → (sqrtCongr S P).rank ≤ M.rank) ↔
      ((∀ Q ∈ loewnerBox 1,
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace ≤
          (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * Q).trace) ∧
      ∀ Q ∈ loewnerBox 1,
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * Q).trace =
          (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace → P.rank ≤ Q.rank) := by
  rw [hS.isMinimizer_sqrtCongr_loewnerBox_iff V hP]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ htr ↦ ?_, fun h M hM htr ↦ ?_⟩
  · have htr' : (V * sqrtCongr S Q).trace = (V * sqrtCongr S P).trace := by
      rw [hS.trace_mul_mem_loewnerBox_eq V hQ, hS.trace_mul_mem_loewnerBox_eq V hP, htr]
    simpa only [hS.rank_sqrtCongr] using
      h (sqrtCongr S Q) ((hS.sqrtCongr_mem_loewnerBox_iff Q).mpr hQ) htr'
  · have hinv : invSqrtCongr S M ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
    have htr' : (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * invSqrtCongr S M).trace =
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace := by
      rw [← hS.trace_mul_mem_loewnerBox_eq V hinv, hS.sqrtCongr_invSqrtCongr,
        ← hS.trace_mul_mem_loewnerBox_eq V hP, htr]
    simpa only [hS.rank_sqrtCongr, hS.rank_invSqrtCongr] using h (invSqrtCongr S M) hinv htr'

/-- Preservation of unique minimum-rank optimality under `sqrtCongr S` between `loewnerBox 1`
and `loewnerBox S`. -/
theorem unique_minRankMinimizer_sqrtCongr_loewnerBox_iff {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ) {P : Matrix n n ℝ} (hP : P ∈ loewnerBox 1) :
    (∀ M ∈ loewnerBox S,
      (V * M).trace = (V * sqrtCongr S P).trace →
        M.rank ≤ (sqrtCongr S P).rank → M = sqrtCongr S P) ↔
      (∀ Q ∈ loewnerBox 1,
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * Q).trace =
          (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace →
            Q.rank ≤ P.rank → Q = P) := by
  refine ⟨fun h Q hQ htr hrk ↦ ?_, fun h M hM htr hrk ↦ ?_⟩
  · have htr' : (V * sqrtCongr S Q).trace = (V * sqrtCongr S P).trace := by
      rw [hS.trace_mul_mem_loewnerBox_eq V hQ, hS.trace_mul_mem_loewnerBox_eq V hP, htr]
    exact hS.sqrtCongr_injective
      (h (sqrtCongr S Q) ((hS.sqrtCongr_mem_loewnerBox_iff Q).mpr hQ) htr'
        (by simpa only [hS.rank_sqrtCongr] using hrk))
  · have hinv : invSqrtCongr S M ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
    have htr' : (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * invSqrtCongr S M).trace =
        (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ)) * P).trace := by
      rw [← hS.trace_mul_mem_loewnerBox_eq V hinv, hS.sqrtCongr_invSqrtCongr,
        ← hS.trace_mul_mem_loewnerBox_eq V hP, htr]
    have heq := h (invSqrtCongr S M) hinv htr'
      (by simpa only [hS.rank_invSqrtCongr, hS.rank_sqrtCongr] using hrk)
    simpa only [hS.sqrtCongr_invSqrtCongr] using congrArg (sqrtCongr S) heq

end PosDef

end SquareRootCongruence

/-! ### 2. Spectral Negative-Eigenspace Projection and Box Minimization -/

section SpectralBoxMinimization

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma unitary_mul_transpose_self {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix n n ℝ) * (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_mul_star_self hB.eigenvectorUnitary

private lemma unitary_transpose_mul_self {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * (hB.eigenvectorUnitary : Matrix n n ℝ) = 1 := by
  simpa [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
    Unitary.coe_star_mul_self hB.eigenvectorUnitary

private lemma isUnit_det_eigenvectorUnitary {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    IsUnit (hB.eigenvectorUnitary : Matrix n n ℝ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp
    ⟨⟨(hB.eigenvectorUnitary : Matrix n n ℝ), (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ,
      unitary_mul_transpose_self hB, unitary_transpose_mul_self hB⟩, rfl⟩

private lemma isUnit_det_transpose_eigenvectorUnitary {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    IsUnit ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ).det := by
  rw [det_transpose]; exact isUnit_det_eigenvectorUnitary hB

private lemma spectral_eq_unitary_mul_diagonal {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B = (hB.eigenvectorUnitary : Matrix n n ℝ) * diagonal hB.eigenvalues *
      (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hB.spectral_theorem

/-- Orthogonal projection onto the strictly negative eigenspace of a real symmetric matrix `B`. -/
def negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) : Matrix n n ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i < 0),
    vecMulVec (hB.eigenvectorBasis i).ofLp (hB.eigenvectorBasis i).ofLp

/-- Definitional formula for `Matrix.negEigenProj`. -/
theorem negEigenProj_def (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    negEigenProj B hB =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i < 0),
        vecMulVec (hB.eigenvectorBasis i).ofLp (hB.eigenvectorBasis i).ofLp := rfl

/-- Spectral diagonalization of `Matrix.negEigenProj B hB` in `hB.eigenvectorUnitary`. -/
theorem negEigenProj_eq_conj_diagonal (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    negEigenProj B hB =
      (hB.eigenvectorUnitary : Matrix n n ℝ) *
        diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then (1 : ℝ) else 0) *
        (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  ext a b
  rw [negEigenProj_def, Matrix.sum_apply, Matrix.mul_apply]
  simp only [mul_diagonal, transpose_apply, IsHermitian.eigenvectorUnitary_apply,
    vecMulVec_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_filter]

@[simp, grind =]
theorem transpose_eigenvectorUnitary_mul_negEigenProj_mul_eigenvectorUnitary
    (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * negEigenProj B hB *
        (hB.eigenvectorUnitary : Matrix n n ℝ) =
      diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then (1 : ℝ) else 0) := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  rw [negEigenProj_eq_conj_diagonal]
  calc Uᵀ * (U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then (1 : ℝ) else 0) * Uᵀ) * U
      = (Uᵀ * U) * diagonal (fun i ↦ if hB.eigenvalues i < 0 then (1 : ℝ) else 0) *
          (Uᵀ * U) := by simp only [Matrix.mul_assoc]
    _ = diagonal (fun i ↦ if hB.eigenvalues i < 0 then (1 : ℝ) else 0) := by
        rw [unitary_transpose_mul_self hB, Matrix.one_mul, Matrix.mul_one]

/-- `Matrix.negEigenProj B hB` is Hermitian. -/
theorem isHermitian_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (negEigenProj B hB).IsHermitian := by
  rw [negEigenProj_eq_conj_diagonal, ← conjTranspose_eq_transpose_of_trivial]
  exact isHermitian_conjTranspose_mul_mul _ (isHermitian_diagonal _)

/-- `Matrix.negEigenProj B hB` is symmetric (`IsSymm`). -/
theorem isSymm_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (negEigenProj B hB).IsSymm := by
  simpa [IsSymm, conjTranspose_eq_transpose_of_trivial] using (isHermitian_negEigenProj B hB).eq

/-- `Matrix.negEigenProj B hB` is positive semidefinite. -/
theorem posSemidef_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (negEigenProj B hB).PosSemidef := by
  rw [negEigenProj_eq_conj_diagonal, ← conjTranspose_eq_transpose_of_trivial]
  refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i ↦ ?_) _
  split_ifs <;> norm_num

/-- `1 - Matrix.negEigenProj B hB` is positive semidefinite. -/
theorem posSemidef_one_sub_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (1 - negEigenProj B hB).PosSemidef := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  have hsub : 1 - negEigenProj B hB =
      U * diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then (0 : ℝ) else 1) * Uᵀ := by
    rw [negEigenProj_eq_conj_diagonal]
    calc (1 : Matrix n n ℝ) - U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * Uᵀ
        = U * (1 - diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0)) * Uᵀ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_mul_transpose_self hB]
      _ = U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then (0 : ℝ) else 1) * Uᵀ := by
          congr 2; ext i j
          by_cases hij : i = j
          · subst hij; simp only [Matrix.sub_apply, one_apply_eq, diagonal_apply_eq]
            split_ifs <;> norm_num
          · simp [hij]
  rw [hsub, ← conjTranspose_eq_transpose_of_trivial]
  refine PosSemidef.mul_mul_conjTranspose_same (posSemidef_diagonal_iff.mpr fun i ↦ ?_) _
  split_ifs <;> norm_num

/-- `Matrix.negEigenProj B hB` lies in `loewnerBox 1`. -/
theorem negEigenProj_mem_loewnerBox (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    negEigenProj B hB ∈ loewnerBox 1 :=
  (mem_loewnerBox_iff _ _).mpr ⟨posSemidef_negEigenProj B hB, posSemidef_one_sub_negEigenProj B hB⟩

/-- Idempotence of `Matrix.negEigenProj B hB`. -/
@[simp, grind =]
theorem negEigenProj_mul_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    negEigenProj B hB * negEigenProj B hB = negEigenProj B hB := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  let d : n → ℝ := fun i ↦ if hB.eigenvalues i < 0 then 1 else 0
  have hd : diagonal d * diagonal d = diagonal d := by
    rw [diagonal_mul_diagonal]; congr 1; ext i; dsimp [d]; split_ifs <;> norm_num
  rw [negEigenProj_eq_conj_diagonal]
  calc (U * diagonal d * Uᵀ) * (U * diagonal d * Uᵀ)
      = U * (diagonal d * (Uᵀ * U) * diagonal d) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * diagonal d * Uᵀ := by rw [unitary_transpose_mul_self hB, Matrix.mul_one, hd]

/-- `Matrix.negEigenProj B hB` is an orthogonal projection (`IsStarProjection`). -/
theorem isStarProjection_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    IsStarProjection (negEigenProj B hB) :=
  ⟨negEigenProj_mul_negEigenProj B hB, (isHermitian_negEigenProj B hB).isSelfAdjoint⟩

/-- `B` and `Matrix.negEigenProj B hB` commute. -/
theorem mul_negEigenProj_comm (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    B * negEigenProj B hB = negEigenProj B hB * B := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := unitary_transpose_mul_self hB
  conv_lhs => arg 1; rw [spectral_eq_unitary_mul_diagonal hB]
  conv_lhs => arg 2; rw [negEigenProj_eq_conj_diagonal]
  conv_rhs => arg 1; rw [negEigenProj_eq_conj_diagonal]
  conv_rhs => arg 2; rw [spectral_eq_unitary_mul_diagonal hB]
  have hdiag :
      diagonal (fun i ↦ hB.eigenvalues i * if hB.eigenvalues i < 0 then (1 : ℝ) else 0) =
        diagonal (fun i ↦ (if hB.eigenvalues i < 0 then (1 : ℝ) else 0) * hB.eigenvalues i) := by
    congr 1; ext i; ring
  calc (U * diagonal hB.eigenvalues * Uᵀ) *
          (U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * Uᵀ)
      = U * (diagonal hB.eigenvalues * (Uᵀ * U) *
          diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0)) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * (Uᵀ * U) *
          diagonal hB.eigenvalues) * Uᵀ := by
        rw [hUTU, Matrix.mul_one, Matrix.mul_one, diagonal_mul_diagonal,
          diagonal_mul_diagonal, hdiag]
    _ = (U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * Uᵀ) *
          (U * diagonal hB.eigenvalues * Uᵀ) := by
        simp only [Matrix.mul_assoc]

/-- `(B * negEigenProj B hB).trace = ∑ i, min (hB.eigenvalues i) 0`. -/
@[simp, grind =]
theorem trace_mul_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (B * negEigenProj B hB).trace = ∑ i : n, min (hB.eigenvalues i) 0 := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  have hUTU : Uᵀ * U = 1 := unitary_transpose_mul_self hB
  conv_lhs => arg 1; arg 1; rw [spectral_eq_unitary_mul_diagonal hB]
  conv_lhs => arg 1; arg 2; rw [negEigenProj_eq_conj_diagonal]
  have hdiag :
      diagonal (fun i ↦ hB.eigenvalues i * if hB.eigenvalues i < 0 then (1 : ℝ) else 0) =
        diagonal (fun i ↦ min (hB.eigenvalues i) 0) := by
    congr 1; ext i
    split_ifs with hi
    · simp [min_eq_left hi.le]
    · simp [min_eq_right (le_of_not_gt hi)]
  have hprod :
      (U * diagonal hB.eigenvalues * Uᵀ) *
          (U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * Uᵀ) =
        U * diagonal (fun i ↦ min (hB.eigenvalues i) 0) * Uᵀ := by
    calc (U * diagonal hB.eigenvalues * Uᵀ) *
            (U * diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0) * Uᵀ)
        = U * (diagonal hB.eigenvalues * (Uᵀ * U) *
            diagonal (fun i ↦ if hB.eigenvalues i < 0 then 1 else 0)) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i ↦ min (hB.eigenvalues i) 0) * Uᵀ := by
          rw [hUTU, Matrix.mul_one, diagonal_mul_diagonal, hdiag]
  rw [hprod, trace_mul_comm, ← Matrix.mul_assoc, hUTU, Matrix.one_mul, trace_diagonal]

/-- `(B * negEigenProj B hB).trace` equals the sum of strictly negative eigenvalues of `B`. -/
theorem trace_mul_negEigenProj_eq_sum_filter (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (B * negEigenProj B hB).trace =
      ∑ i ∈ Finset.univ.filter (fun i : n ↦ hB.eigenvalues i < 0), hB.eigenvalues i := by
  rw [trace_mul_negEigenProj, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hi
  · exact min_eq_left hi.le
  · exact min_eq_right (le_of_not_gt hi)

/-- `(negEigenProj B hB).rank` equals the number of strictly negative eigenvalues of `B`. -/
@[simp, grind =]
theorem rank_negEigenProj (B : Matrix n n ℝ) (hB : B.IsHermitian) :
    (negEigenProj B hB).rank =
      (Finset.univ.filter (fun i : n ↦ hB.eigenvalues i < 0)).card := by
  rw [negEigenProj_eq_conj_diagonal,
    rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_transpose_eigenvectorUnitary hB),
    rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_eigenvectorUnitary hB),
    rank_diagonal, Fintype.card_subtype]
  congr 1; ext i; simp

/-- Eigenbasis trace identity: `(B * P).trace = ∑ i, hB.eigenvalues i * (Uᵀ * P * U) i i`. -/
theorem trace_mul_eq_sum_eigenvalues_mul_diag {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (P : Matrix n n ℝ) :
    (B * P).trace =
      ∑ i : n, hB.eigenvalues i *
        ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * P *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  conv_lhs => arg 1; arg 1; rw [spectral_eq_unitary_mul_diagonal hB]
  calc ((U * diagonal hB.eigenvalues * Uᵀ) * P).trace
      = (U * (diagonal hB.eigenvalues * (Uᵀ * P))).trace := by simp only [Matrix.mul_assoc]
    _ = (diagonal hB.eigenvalues * (Uᵀ * P * U)).trace := by
        rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
    _ = ∑ i : n, hB.eigenvalues i * (Uᵀ * P * U) i i := by
        simp only [Matrix.trace, Matrix.diag, diagonal_mul]

private lemma posSemidef_unitary_conj_of_posSemidef {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {M : Matrix n n ℝ} (hM : M.PosSemidef) :
    ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * M *
      (hB.eigenvectorUnitary : Matrix n n ℝ)).PosSemidef := by
  have hconj : ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ)ᴴ =
      (hB.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  simpa only [hconj] using hM.mul_mul_conjTranspose_same (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ

private lemma posSemidef_one_sub_unitary_conj {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (h1P : (1 - P).PosSemidef) :
    (1 - (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * P *
      (hB.eigenvectorUnitary : Matrix n n ℝ)).PosSemidef := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  rw [show 1 - Uᵀ * P * U = Uᵀ * (1 - P) * U by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, unitary_transpose_mul_self hB]]
  exact posSemidef_unitary_conj_of_posSemidef hB h1P

private lemma min_le_mul_of_mem_Icc (a x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : min a 0 ≤ a * x := by
  rcases le_total a 0 with ha | ha
  · rw [min_eq_left ha]; nlinarith
  · rw [min_eq_right ha]; exact mul_nonneg ha hx0

/-- **Global optimality inequality for spectral box minimization**: for every real symmetric
`B` and feasible `P` (`P.PosSemidef` and `(1 - P).PosSemidef`),
`∑ i, min (hB.eigenvalues i) 0 ≤ (B * P).trace`. -/
theorem sum_min_eigenvalues_zero_le_trace_mul {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    ∑ i : n, min (hB.eigenvalues i) 0 ≤ (B * P).trace := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  let F : Matrix n n ℝ := Uᵀ * P * U
  have hF_psd : F.PosSemidef := posSemidef_unitary_conj_of_posSemidef hB hP
  have h1F_psd : (1 - F).PosSemidef := posSemidef_one_sub_unitary_conj hB h1P
  rw [trace_mul_eq_sum_eigenvalues_mul_diag hB P]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiag : 0 ≤ (1 - F) i i := h1F_psd.diag_nonneg
  rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] at hdiag
  exact min_le_mul_of_mem_Icc (hB.eigenvalues i) (F i i) hF_psd.diag_nonneg hdiag

/-- The optimal spectral trace value `∑ i, min (hB.eigenvalues i) 0` is nonpositive. -/
theorem sum_min_eigenvalues_zero_nonpos {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∑ i : n, min (hB.eigenvalues i) 0 ≤ 0 :=
  Finset.sum_nonpos fun _ _ ↦ min_le_right _ _

/-- `∑ i, min (hB.eigenvalues i) 0 = 0` if and only if `B` is positive semidefinite. -/
theorem sum_min_eigenvalues_zero_eq_zero_iff {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∑ i : n, min (hB.eigenvalues i) 0 = 0 ↔ B.PosSemidef := by
  rw [Finset.sum_eq_zero_iff_of_nonpos (fun _ _ ↦ min_le_right _ _),
    hB.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp

/-- `∑ i, min (hB.eigenvalues i) 0 < 0` if and only if `B` has a strictly negative eigenvalue. -/
theorem sum_min_eigenvalues_zero_lt_zero_iff {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    ∑ i : n, min (hB.eigenvalues i) 0 < 0 ↔ ∃ i : n, hB.eigenvalues i < 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (sum_min_eigenvalues_zero_nonpos hB), ne_eq,
    sum_min_eigenvalues_zero_eq_zero_iff, hB.posSemidef_iff_eigenvalues_nonneg, Pi.le_def]
  simp

/-- `negEigenProj B hB` achieves the minimum trace over `loewnerBox 1`. -/
theorem trace_mul_negEigenProj_le_trace_mul {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    (B * negEigenProj B hB).trace ≤ (B * P).trace := by
  rw [trace_mul_negEigenProj]
  exact sum_min_eigenvalues_zero_le_trace_mul hB hP h1P

/-- `∑ i, min (hB.eigenvalues i) 0` is the least value of `P ↦ (B * P).trace` on `loewnerBox 1`. -/
theorem isLeast_trace_loewnerBox_one {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    IsLeast ((fun P ↦ (B * P).trace) '' loewnerBox 1) (∑ i : n, min (hB.eigenvalues i) 0) := by
  refine ⟨⟨negEigenProj B hB, negEigenProj_mem_loewnerBox B hB, trace_mul_negEigenProj B hB⟩, ?_⟩
  rintro _ ⟨P, ⟨hP, h1P⟩, rfl⟩
  exact sum_min_eigenvalues_zero_le_trace_mul hB hP h1P

private lemma mul_eq_min_iff_of_mem_Icc (a x : ℝ) :
    a * x = min a 0 ↔ (a < 0 → x = 1) ∧ (0 < a → x = 0) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [min_eq_left ha.le]
    refine ⟨fun h ↦ ⟨fun _ ↦ mul_left_cancel₀ ha.ne (by simpa using h),
      fun hgt ↦ (lt_asymm ha hgt).elim⟩, fun h ↦ by rw [h.1 ha, mul_one]⟩
  · simp
  · rw [min_eq_right ha.le]
    refine ⟨fun h ↦ ⟨fun hlt ↦ (lt_asymm ha hlt).elim,
      fun _ ↦ (mul_eq_zero.mp h).resolve_left ha.ne'⟩, fun h ↦ by rw [h.2 ha, mul_zero]⟩

/-- **Complementary slackness for spectral box minimization**: for feasible `P` (`P.PosSemidef`
and `(1 - P).PosSemidef`), `(B * P).trace = ∑ i, min (hB.eigenvalues i) 0` holds iff
`F := Uᵀ * P * U` satisfies `F i i = 1` when `hB.eigenvalues i < 0` and `F i i = 0` when
`0 < hB.eigenvalues i`. -/
theorem trace_mul_eq_sum_min_eigenvalues_zero_iff {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef) :
    (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0 ↔
      (∀ i : n, hB.eigenvalues i < 0 →
        ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * P *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i = 1) ∧
      (∀ i : n, 0 < hB.eigenvalues i →
        ((hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ * P *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i = 0) := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  let F : Matrix n n ℝ := Uᵀ * P * U
  have hF_psd : F.PosSemidef := posSemidef_unitary_conj_of_posSemidef hB hP
  have h1F_psd : (1 - F).PosSemidef := posSemidef_one_sub_unitary_conj hB h1P
  have hmem : ∀ i ∈ Finset.univ, 0 ≤ F i i ∧ F i i ≤ 1 := fun i _ ↦ by
    have hdiag : 0 ≤ (1 - F) i i := h1F_psd.diag_nonneg
    rw [Matrix.sub_apply, Matrix.one_apply_eq, sub_nonneg] at hdiag
    exact ⟨hF_psd.diag_nonneg, hdiag⟩
  rw [trace_mul_eq_sum_eigenvalues_mul_diag hB P]
  have hsum_iff :
      (∑ i ∈ Finset.univ, hB.eigenvalues i * F i i =
        ∑ i ∈ Finset.univ, min (hB.eigenvalues i) 0) ↔
      (∀ i ∈ Finset.univ, hB.eigenvalues i * F i i = min (hB.eigenvalues i) 0) := by
    rw [eq_comm, Finset.sum_eq_sum_iff_of_le (fun i hi ↦
      min_le_mul_of_mem_Icc (hB.eigenvalues i) (F i i) (hmem i hi).1 (hmem i hi).2)]
    exact forall₂_congr fun i _ ↦ eq_comm
  change (∑ i ∈ Finset.univ, hB.eigenvalues i * F i i =
    ∑ i ∈ Finset.univ, min (hB.eigenvalues i) 0) ↔ _
  rw [hsum_iff]
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨hneg, hpos⟩ i _ ↦ ?_⟩
  · exact ((mul_eq_min_iff_of_mem_Icc _ _).mp (h i (Finset.mem_univ i))).1 hi
  · exact ((mul_eq_min_iff_of_mem_Icc _ _).mp (h i (Finset.mem_univ i))).2 hi
  · exact (mul_eq_min_iff_of_mem_Icc _ _).mpr ⟨hneg i, hpos i⟩

private lemma unitary_conj_sub_negEigenProj {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    let U : Matrix n n ℝ := hB.eigenvectorUnitary
    let F : Matrix n n ℝ := Uᵀ * P * U
    let Dneg : Matrix n n ℝ := diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then 1 else 0)
    let χ : n → ℝ := fun i ↦ if hB.eigenvalues i < 0 then 0 else 1
    F - Dneg = diagonal χ * F * diagonal χ := by
  intro U F Dneg χ
  have h1F_psd : (1 - F).PosSemidef := posSemidef_one_sub_unitary_conj hB h1P
  have hcs := (trace_mul_eq_sum_min_eigenvalues_zero_iff hB hP h1P).mp hopt
  ext i j
  change F i j - Dneg i j = (diagonal χ * F * diagonal χ) i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hi : hB.eigenvalues i < 0
  · have hFi : F i i = 1 := hcs.1 i hi
    have h1Fij : (1 - F) i j = 0 :=
      h1F_psd.eq_zero_of_apply_self_eq_zero_left (by simp [F, hFi])
    simp only [χ, hi, ↓reduceIte, zero_mul]
    by_cases hij : i = j
    · subst hij; simp [Dneg, hi, hFi]
    · simp only [Matrix.sub_apply, one_apply_ne hij, zero_sub, neg_eq_zero] at h1Fij
      simp [Dneg, hij, h1Fij]
  · by_cases hj : hB.eigenvalues j < 0
    · have hFj : F j j = 1 := hcs.1 j hj
      have h1Fij : (1 - F) i j = 0 :=
        h1F_psd.eq_zero_of_apply_self_eq_zero_right (by simp [F, hFj])
      simp only [χ, hj, ↓reduceIte, mul_zero]
      by_cases hij : i = j
      · subst hij; exact (hi hj).elim
      · simp only [Matrix.sub_apply, one_apply_ne hij, zero_sub, neg_eq_zero] at h1Fij
        simp [Dneg, hij, h1Fij]
    · have hD : Dneg i j = 0 := by
        by_cases hij : i = j
        · subst hij; simp [Dneg, hi]
        · simp [Dneg, hij]
      simp [χ, hi, hj, hD]

/-- **Löwner domination of optimal solutions**: every optimal feasible `P` satisfies
`(P - negEigenProj B hB).PosSemidef`. -/
theorem posSemidef_sub_negEigenProj_of_trace_eq {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    (P - negEigenProj B hB).PosSemidef := by
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  let F : Matrix n n ℝ := Uᵀ * P * U
  let Dneg : Matrix n n ℝ := diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then 1 else 0)
  let χ : n → ℝ := fun i ↦ if hB.eigenvalues i < 0 then 0 else 1
  have hF_psd : F.PosSemidef := posSemidef_unitary_conj_of_posSemidef hB hP
  have hFD_psd : (F - Dneg).PosSemidef := by
    rw [unitary_conj_sub_negEigenProj hB hP h1P hopt]
    have hconj : (diagonal χ)ᴴ = diagonal χ := by
      rw [conjTranspose_eq_transpose_of_trivial, diagonal_transpose]
    simpa only [hconj] using hF_psd.mul_mul_conjTranspose_same (diagonal χ)
  have hsub : P - negEigenProj B hB = U * (F - Dneg) * Uᵀ := by
    rw [negEigenProj_eq_conj_diagonal]
    calc P - U * Dneg * Uᵀ
        = (U * Uᵀ) * P * (U * Uᵀ) - U * Dneg * Uᵀ := by
          rw [unitary_mul_transpose_self hB, Matrix.one_mul, Matrix.mul_one]
      _ = U * (F - Dneg) * Uᵀ := by
          simp only [F, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hsub, ← conjTranspose_eq_transpose_of_trivial]
  exact hFD_psd.mul_mul_conjTranspose_same U

/-- Every optimal feasible `P` satisfies `negEigenProj B hB ≤ P` in the Loewner order. -/
theorem negEigenProj_le_of_trace_eq {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    negEigenProj B hB ≤ P := posSemidef_sub_negEigenProj_of_trace_eq hB hP h1P hopt

/-- Every optimal feasible `P` satisfies `(negEigenProj B hB).rank ≤ P.rank`. -/
theorem rank_negEigenProj_le_of_trace_eq {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    (negEigenProj B hB).rank ≤ P.rank := by
  have hrange : LinearMap.range (negEigenProj B hB).toEuclideanLin ≤
      LinearMap.range P.toEuclideanLin :=
    (posSemidef_negEigenProj B hB).range_toEuclideanLin_le_of_le
      (negEigenProj_le_of_trace_eq hB hP h1P hopt)
  rw [rank_eq_finrank_range_toEuclideanLin, rank_eq_finrank_range_toEuclideanLin]
  exact Submodule.finrank_mono hrange

/-- **Unique minimum-rank optimality**: among optimal feasible solutions `P`,
`P.rank ≤ (negEigenProj B hB).rank ↔ P = negEigenProj B hB`. -/
theorem rank_le_rank_negEigenProj_iff_eq {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    P.rank ≤ (negEigenProj B hB).rank ↔ P = negEigenProj B hB := by
  refine ⟨fun hrk ↦ ?_, fun heq ↦ by rw [heq]⟩
  let Pstar : Matrix n n ℝ := negEigenProj B hB
  have hPstar_psd : Pstar.PosSemidef := posSemidef_negEigenProj B hB
  have hrange_eq : LinearMap.range Pstar.toEuclideanLin = LinearMap.range P.toEuclideanLin :=
    Submodule.eq_of_le_of_finrank_le
      (hPstar_psd.range_toEuclideanLin_le_of_le (negEigenProj_le_of_trace_eq hB hP h1P hopt))
      (by simpa only [← rank_eq_finrank_range_toEuclideanLin] using hrk)
  have hker_eq : LinearMap.ker Pstar.toEuclideanLin = LinearMap.ker P.toEuclideanLin :=
    (hPstar_psd.isHermitian.range_toEuclideanLin_eq_iff_ker_eq hP.isHermitian).mp hrange_eq
  let U : Matrix n n ℝ := hB.eigenvectorUnitary
  let F : Matrix n n ℝ := Uᵀ * P * U
  let Dneg : Matrix n n ℝ := diagonal (fun i : n ↦ if hB.eigenvalues i < 0 then 1 else 0)
  have h1F_psd : (1 - F).PosSemidef := posSemidef_one_sub_unitary_conj hB h1P
  have hcs := (trace_mul_eq_sum_min_eigenvalues_zero_iff hB hP h1P).mp hopt
  have hF_eq : F = Dneg := by
    ext i j
    by_cases hj : hB.eigenvalues j < 0
    · have hFj : F j j = 1 := hcs.1 j hj
      have h1Fij : (1 - F) i j = 0 :=
        h1F_psd.eq_zero_of_apply_self_eq_zero_right (by simp [F, hFj])
      by_cases hij : i = j
      · subst hij; simp [Dneg, hj, hFj]
      · simp only [Matrix.sub_apply, one_apply_ne hij, zero_sub, neg_eq_zero] at h1Fij
        simp [Dneg, hij, h1Fij]
    · have hv_kerP : hB.eigenvectorBasis j ∈ LinearMap.ker Pstar.toEuclideanLin := by
        rw [LinearMap.mem_ker]
        apply PiLp.ext fun k ↦ ?_
        have hPcol : Pstar *ᵥ (hB.eigenvectorBasis j).ofLp = 0 := by
          dsimp only [Pstar]
          rw [← hB.eigenvectorUnitary_mulVec j, mulVec_mulVec, negEigenProj_eq_conj_diagonal]
          have hprod : (U * Dneg * Uᵀ) * U = U * Dneg := by
            rw [Matrix.mul_assoc, unitary_transpose_mul_self hB, Matrix.mul_one]
          rw [hprod, ← mulVec_mulVec, diagonal_mulVec_single]
          simp [hj]
        simpa [toEuclideanLin, toLpLin_apply] using congrFun hPcol k
      have hPcol' : P *ᵥ (hB.eigenvectorBasis j).ofLp = 0 := by
        have hker := hker_eq ▸ hv_kerP
        rw [LinearMap.mem_ker] at hker
        ext k
        simpa [toEuclideanLin, toLpLin_apply] using
          congrArg (fun z : EuclideanSpace ℝ n ↦ z k) hker
      have hFij : F i j = 0 := by
        have hcol : F *ᵥ Pi.single j (1 : ℝ) = 0 := by
          calc (Uᵀ * P * U) *ᵥ Pi.single j (1 : ℝ)
              = (Uᵀ * (P * U)) *ᵥ Pi.single j (1 : ℝ) := by rw [Matrix.mul_assoc]
            _ = Uᵀ *ᵥ (P *ᵥ (U *ᵥ Pi.single j (1 : ℝ))) := by
                rw [← mulVec_mulVec, ← mulVec_mulVec]
            _ = 0 := by rw [hB.eigenvectorUnitary_mulVec j, hPcol', mulVec_zero]
        simpa [mulVec_single_one] using congrFun hcol i
      have hDij : Dneg i j = 0 := by by_cases hij : i = j <;> simp [Dneg, hij, hj]
      rw [hFij, hDij]
  calc P = (U * Uᵀ) * P * (U * Uᵀ) := by
          rw [unitary_mul_transpose_self hB, Matrix.one_mul, Matrix.mul_one]
    _ = U * F * Uᵀ := by simp only [F, Matrix.mul_assoc]
    _ = Pstar := by rw [hF_eq, ← negEigenProj_eq_conj_diagonal B hB]

/-- Rank-equality characterization of `Matrix.negEigenProj B hB` among optimal solutions. -/
theorem rank_eq_rank_negEigenProj_iff_eq {B : Matrix n n ℝ} (hB : B.IsHermitian)
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (h1P : (1 - P).PosSemidef)
    (hopt : (B * P).trace = ∑ i : n, min (hB.eigenvalues i) 0) :
    P.rank = (negEigenProj B hB).rank ↔ P = negEigenProj B hB :=
  ⟨fun heq ↦ (rank_le_rank_negEigenProj_iff_eq hB hP h1P hopt).mp heq.le,
    fun heq ↦ by rw [heq]⟩

omit [DecidableEq n] in
private lemma vecMulVec_ofLp_mulVec_ofLp (u v : EuclideanSpace ℝ n) :
    vecMulVec u.ofLp u.ofLp *ᵥ v.ofLp = ⟪u, v⟫_ℝ • u.ofLp := by
  ext a
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

omit [DecidableEq n] in
private lemma trace_vecMulVec_ofLp (u : EuclideanSpace ℝ n) :
    (vecMulVec u.ofLp u.ofLp).trace = ⟪u, u⟫_ℝ := by
  rw [trace_vecMulVec]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]

omit [DecidableEq n] in
private lemma mul_vecMulVec_ofLp (B : Matrix n n ℝ) (u : EuclideanSpace ℝ n) :
    B * vecMulVec u.ofLp u.ofLp = vecMulVec (B *ᵥ u.ofLp) u.ofLp := by
  ext a b
  simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]

private lemma sum_vecMulVec_orthonormalBasis_eq_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n)) :
    ∑ i : ι, vecMulVec (b i).ofLp (b i).ofLp = 1 := by
  refine Matrix.toEuclideanLin.injective (b.toBasis.ext fun j ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis]
  apply PiLp.ext fun k ↦ ?_
  have hmul : ∑ i : ι, vecMulVec (b i).ofLp (b i).ofLp *ᵥ (b j).ofLp = (b j).ofLp := by
    simp_rw [vecMulVec_ofLp_mulVec_ofLp]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [b.orthonormal.2 hij, zero_smul])
      (fun hj ↦ (hj (Finset.mem_univ j)).elim),
      inner_self_eq_norm_sq_to_K, b.orthonormal.1 j]
    simp only [one_pow, map_one, one_smul]
  simpa [toEuclideanLin, toLpLin_apply, sum_mulVec] using congrFun hmul k

open Polynomial in
/-- Any orthonormal eigenbasis `b` of `B` with eigenvalues `μ` has the same eigenvalue multiset
as `hB.eigenvalues`. -/
theorem multiset_eigenvalues_eq_of_orthonormalBasis {ι : Type*} [Fintype ι]
    {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n)) (μ : ι → ℝ)
    (hb : ∀ i : ι, B.toEuclideanLin (b i) = μ i • b i) :
    Multiset.map μ Finset.univ.val = Multiset.map hB.eigenvalues Finset.univ.val := by
  classical
  have hmat : LinearMap.toMatrix b.toBasis b.toBasis B.toEuclideanLin = diagonal μ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hb j, map_smul,
      diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have hchar_b : B.charpoly = ∏ i : ι, (X - C (μ i)) := by
    calc B.charpoly
        = (B.toLin (EuclideanSpace.basisFun n ℝ).toBasis
            (EuclideanSpace.basisFun n ℝ).toBasis).charpoly :=
          (Matrix.charpoly_toLin B (EuclideanSpace.basisFun n ℝ).toBasis).symm
      _ = B.toEuclideanLin.charpoly := by rw [← toEuclideanLin_eq_toLin_orthonormal]
      _ = (LinearMap.toMatrix b.toBasis b.toBasis B.toEuclideanLin).charpoly :=
          (LinearMap.charpoly_toMatrix B.toEuclideanLin b.toBasis).symm
      _ = (diagonal μ).charpoly := by rw [hmat]
      _ = ∏ i : ι, (X - C (μ i)) := charpoly_diagonal μ
  have hchar_B : B.charpoly = ∏ j : n, (X - C (hB.eigenvalues j)) := by
    simpa using hB.charpoly_eq
  have hroots_b : B.charpoly.roots = Multiset.map μ Finset.univ.val := by
    rw [hchar_b, roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (μ i))]
    simp [Multiset.bind_singleton]
  have hroots_B : B.charpoly.roots = Multiset.map hB.eigenvalues Finset.univ.val := by
    rw [hchar_B, roots_prod _ Finset.univ
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (hB.eigenvalues j))]
    simp [Multiset.bind_singleton]
  exact hroots_b.symm.trans hroots_B

omit [DecidableEq n] in
private lemma posSemidef_sum_vecMulVec_filter {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n)) (t : Finset ι) :
    (∑ i ∈ t, vecMulVec (b i).ofLp (b i).ofLp).PosSemidef :=
  Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
    fun i _ ↦ by simpa only [star_trivial] using posSemidef_vecMulVec_star_self (b i).ofLp

/-- **Eigenbasis independence of `Matrix.negEigenProj`**: for any orthonormal eigenbasis `b` of
`B` (`B.toEuclideanLin (b i) = μ i • b i`), the filter sum
`∑ i ∈ Finset.univ.filter (fun i ↦ μ i < 0), vecMulVec (b i).ofLp (b i).ofLp` equals
`negEigenProj B hB`. -/
theorem negEigenProj_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι]
    {B : Matrix n n ℝ} (hB : B.IsHermitian)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ n)) (μ : ι → ℝ)
    (hb : ∀ i : ι, B.toEuclideanLin (b i) = μ i • b i) :
    (∑ i ∈ Finset.univ.filter (fun i : ι ↦ μ i < 0),
      vecMulVec (b i).ofLp (b i).ofLp) = negEigenProj B hB := by
  classical
  let s : Finset ι := Finset.univ.filter (fun i : ι ↦ μ i < 0)
  let Pb : Matrix n n ℝ := ∑ i ∈ s, vecMulVec (b i).ofLp (b i).ofLp
  have hPb_psd : Pb.PosSemidef := posSemidef_sum_vecMulVec_filter b s
  have h1Pb_eq : 1 - Pb =
      ∑ i ∈ Finset.univ.filter (fun i : ι ↦ ¬ μ i < 0),
        vecMulVec (b i).ofLp (b i).ofLp := by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ μ i < 0)
      (fun i ↦ vecMulVec (b i).ofLp (b i).ofLp)
    rw [sum_vecMulVec_orthonormalBasis_eq_one b] at hsplit
    exact sub_eq_of_eq_add' hsplit.symm
  have h1Pb_psd : (1 - Pb).PosSemidef := h1Pb_eq ▸ posSemidef_sum_vecMulVec_filter b _
  have hmul_b : ∀ i : ι, B * vecMulVec (b i).ofLp (b i).ofLp =
      μ i • vecMulVec (b i).ofLp (b i).ofLp := fun i ↦ by
    have hBi : B *ᵥ (b i).ofLp = μ i • (b i).ofLp := by
      simpa [toEuclideanLin, toLpLin_apply] using
        congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp) (hb i)
    rw [mul_vecMulVec_ofLp, hBi, smul_vecMulVec]
  have htr_b : ∀ i : ι, (B * vecMulVec (b i).ofLp (b i).ofLp).trace = μ i := fun i ↦ by
    rw [hmul_b i, trace_smul, trace_vecMulVec_ofLp]
    simp only [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, one_pow, map_one,
      smul_eq_mul, mul_one]
  have hmult := multiset_eigenvalues_eq_of_orthonormalBasis hB b μ hb
  have hopt : (B * Pb).trace = ∑ j : n, min (hB.eigenvalues j) 0 := by
    have hsum_b : (B * Pb).trace =
        (Multiset.map (fun t : ℝ ↦ min t 0) (Multiset.map μ Finset.univ.val)).sum := by
      rw [Finset.mul_sum, trace_sum]
      simp_rw [htr_b, s, Finset.sum_filter]
      have hite : (∑ i : ι, if μ i < 0 then μ i else 0) = ∑ i : ι, min (μ i) 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs with hi
        · exact (min_eq_left hi.le).symm
        · exact (min_eq_right (le_of_not_gt hi)).symm
      rw [hite, Multiset.map_map]; rfl
    have hsum_B :
        (Multiset.map (fun t : ℝ ↦ min t 0) (Multiset.map hB.eigenvalues Finset.univ.val)).sum =
          ∑ j : n, min (hB.eigenvalues j) 0 := by
      rw [Multiset.map_map]; rfl
    rw [hsum_b, hmult, hsum_B]
  have hstar : IsStarProjection Pb := by
    have heq : Pb = ∑ k : s, vecMulVec (b k.1).ofLp (star (b k.1).ofLp) := by
      simpa [star_trivial] using (Finset.sum_coe_sort s
        (fun i ↦ vecMulVec (b i).ofLp (b i).ofLp)).symm
    rw [heq]
    exact isStarProjection_sum_vecMulVec
      (b.orthonormal.comp (fun k : s ↦ k.1) Subtype.val_injective)
  have hrk_b : Pb.rank = s.card := by
    have htr_rk := isStarProjection_trace_eq_rank hstar
    have htr_card : Pb.trace = (s.card : ℝ) := by
      rw [trace_sum]
      have h1 : ∀ i : ι, (vecMulVec (b i).ofLp (b i).ofLp).trace = 1 := fun i ↦ by
        rw [trace_vecMulVec_ofLp]
        simp only [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i, one_pow, map_one]
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [htr_card] at htr_rk
    exact Nat.cast_injective htr_rk.symm
  have hcard_eq : (Finset.univ.filter (fun i : ι ↦ μ i < 0)).card =
      (Finset.univ.filter (fun j : n ↦ hB.eigenvalues j < 0)).card := by
    have hfilt : (Multiset.filter (· < 0) (Multiset.map μ Finset.univ.val)).card =
        (Multiset.filter (· < 0) (Multiset.map hB.eigenvalues Finset.univ.val)).card := by
      rw [hmult]
    have hcard : (Finset.filter ((fun x : ℝ ↦ x < 0) ∘ μ) Finset.univ).card =
        (Finset.filter ((fun x : ℝ ↦ x < 0) ∘ hB.eigenvalues) Finset.univ).card := by
      simpa only [Multiset.filter_map, ← Finset.filter_val, Multiset.card_map,
        Finset.card_val] using hfilt
    convert hcard <;> rfl
  have hrk_le : Pb.rank ≤ (negEigenProj B hB).rank := by
    rw [hrk_b]
    change (Finset.univ.filter (fun i : ι ↦ μ i < 0)).card ≤ (negEigenProj B hB).rank
    rw [hcard_eq, rank_negEigenProj]
  exact (rank_le_rank_negEigenProj_iff_eq hB hPb_psd h1Pb_psd hopt).mp hrk_le

end SpectralBoxMinimization

/-! ### 3. General Positive-Definite Box Synthesis and `Fin 2` Witnesses -/

section SynthesisAndWitnesses

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Complete spectral characterization of positive-definite Löwner box minimization**:
for `S : Matrix n n ℝ` (`hS : S.PosDef`) and any cost `V : Matrix n n ℝ`, setting
`B := sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ))` (`hB : B.IsHermitian`) and
`Mstar := sqrtCongr S (negEigenProj B hB)`, `Mstar ∈ loewnerBox S` attains the global minimum
trace `∑ i, min (hB.eigenvalues i) 0`, and every optimal `M ∈ loewnerBox S` satisfies
`(M - Mstar).PosSemidef`, `Mstar.rank ≤ M.rank`, and `M.rank ≤ Mstar.rank ↔ M = Mstar`. -/
theorem PosDef.loewnerBox_minimization_char {S : Matrix n n ℝ} (hS : S.PosDef)
    (V : Matrix n n ℝ)
    (hB : (sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ))).IsHermitian :=
      isHermitian_sqrtCongr S (by
        rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_add,
          transpose_transpose, add_comm])) :
    let B := sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ))
    let Mstar := sqrtCongr S (negEigenProj B hB)
    Mstar ∈ loewnerBox S ∧
      (V * Mstar).trace = ∑ i : n, min (hB.eigenvalues i) 0 ∧
      (∀ M ∈ loewnerBox S, (V * Mstar).trace ≤ (V * M).trace) ∧
      (∀ M ∈ loewnerBox S, (V * M).trace = (V * Mstar).trace →
        (M - Mstar).PosSemidef ∧ Mstar.rank ≤ M.rank ∧ (M.rank ≤ Mstar.rank ↔ M = Mstar)) := by
  intro B Mstar
  have hPstar_mem : negEigenProj B hB ∈ loewnerBox 1 := negEigenProj_mem_loewnerBox B hB
  have hMstar_mem : Mstar ∈ loewnerBox S :=
    (hS.sqrtCongr_mem_loewnerBox_iff (negEigenProj B hB)).mpr hPstar_mem
  have htr_star : (V * Mstar).trace = ∑ i : n, min (hB.eigenvalues i) 0 := by
    rw [hS.trace_mul_mem_loewnerBox_eq V hPstar_mem, trace_mul_negEigenProj B hB]
  have hmin : ∀ M ∈ loewnerBox S, (V * Mstar).trace ≤ (V * M).trace := by
    rw [hS.isMinimizer_sqrtCongr_loewnerBox_iff V hPstar_mem]
    exact fun Q hQ ↦ trace_mul_negEigenProj_le_trace_mul hB hQ.1 hQ.2
  refine ⟨hMstar_mem, htr_star, hmin, fun M hM hopt ↦ ?_⟩
  let Q : Matrix n n ℝ := invSqrtCongr S M
  have hQ : Q ∈ loewnerBox 1 := (hS.invSqrtCongr_mem_loewnerBox_iff M).mpr hM
  have hopt' : (B * Q).trace = ∑ i : n, min (hB.eigenvalues i) 0 := by
    rw [← hS.trace_mul_mem_loewnerBox_eq V hQ, hS.sqrtCongr_invSqrtCongr, hopt, htr_star]
  have hdiff_psd : (M - Mstar).PosSemidef := by
    rw [show M - Mstar = sqrtCongr S (Q - negEigenProj B hB) by
      rw [sqrtCongr_sub, hS.sqrtCongr_invSqrtCongr], hS.posSemidef_sqrtCongr_iff]
    exact posSemidef_sub_negEigenProj_of_trace_eq hB hQ.1 hQ.2 hopt'
  have hrk_le : Mstar.rank ≤ M.rank := by
    simpa only [Mstar, Q, hS.rank_sqrtCongr, hS.rank_invSqrtCongr] using
      rank_negEigenProj_le_of_trace_eq hB hQ.1 hQ.2 hopt'
  have hrk_iff : M.rank ≤ Mstar.rank ↔ M = Mstar := by
    have hiff := rank_le_rank_negEigenProj_iff_eq hB hQ.1 hQ.2 hopt'
    have hinj : Q = negEigenProj B hB ↔ M = Mstar := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · simpa only [Q, Mstar, hS.sqrtCongr_invSqrtCongr] using congrArg (sqrtCongr S) h
      · simpa only [Q, Mstar, hS.invSqrtCongr_sqrtCongr] using congrArg (invSqrtCongr S) h
    simpa only [Mstar, Q, hS.rank_sqrtCongr, hS.rank_invSqrtCongr] using hiff.trans hinj
  exact ⟨hdiff_psd, hrk_le, hrk_iff⟩

private lemma inv_sqrt_two_mul_self : ((√2)⁻¹ : ℝ) * (√2)⁻¹ = 2⁻¹ := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  calc (√2)⁻¹ * (√2)⁻¹ = (√2 * √2)⁻¹ := (mul_inv _ _).symm
    _ = 2⁻¹ := by rw [h2]

private noncomputable def finTwoDiagOrthoBasis :
    OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(√2)⁻¹, (√2)⁻¹], WithLp.toLp 2 ![(√2)⁻¹, -(√2)⁻¹]]
  have hon : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [v] <;> rw [PiLp.inner_apply] <;>
      simp [Fin.sum_univ_two, inv_sqrt_two_mul_self] <;> norm_num
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin]
  OrthonormalBasis.mk hon hsp

private lemma finTwoDiagOrthoBasis_apply (i : Fin 2) :
    (finTwoDiagOrthoBasis i).ofLp =
      ![((√2)⁻¹ : ℝ), if i = 0 then (√2)⁻¹ else -(√2)⁻¹] := by
  fin_cases i <;> simp [finTwoDiagOrthoBasis, OrthonormalBasis.coe_mk]

private lemma negEigenProj_finTwo_witness_eq :
    let B : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; -1, -1]
    have hB : B.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B]
    negEigenProj B hB = !![(2 : ℝ)⁻¹, 2⁻¹; 2⁻¹, 2⁻¹] ∧
      (∃ i₀ i₁ : Fin 2, hB.eigenvalues i₀ = -2 ∧ hB.eigenvalues i₁ = 0) := by
  intro B hB
  let b := finTwoDiagOrthoBasis
  let μ : Fin 2 → ℝ := ![-2, 0]
  have hb : ∀ i : Fin 2, B.toEuclideanLin (b i) = μ i • b i := by
    intro i
    change (B.toLpLin 2 2) (b i) = μ i • b i
    rw [toLpLin_apply]
    apply PiLp.ext fun k ↦ ?_
    rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases k <;> simp [B, b, μ, finTwoDiagOrthoBasis_apply] <;> ring
  have hproj : negEigenProj B hB =
      ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ μ i < 0),
        vecMulVec (b i).ofLp (b i).ofLp :=
    (negEigenProj_eq_sum_orthonormalBasis hB b μ hb).symm
  have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ μ i < 0) = {0} := by
    ext i; fin_cases i <;> simp [μ]
  have hmat : negEigenProj B hB = !![(2 : ℝ)⁻¹, 2⁻¹; 2⁻¹, 2⁻¹] := by
    rw [hproj, hfilt, Finset.sum_singleton]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [b, vecMulVec_apply, finTwoDiagOrthoBasis_apply, inv_sqrt_two_mul_self]
  have hmult := multiset_eigenvalues_eq_of_orthonormalBasis hB b μ hb
  have hmem_neg : (-2 : ℝ) ∈ Multiset.map hB.eigenvalues Finset.univ.val := by
    rw [← hmult]; exact Multiset.mem_map.mpr ⟨(0 : Fin 2), Finset.mem_univ (0 : Fin 2), rfl⟩
  have hmem_zero : (0 : ℝ) ∈ Multiset.map hB.eigenvalues Finset.univ.val := by
    rw [← hmult]; exact Multiset.mem_map.mpr ⟨(1 : Fin 2), Finset.mem_univ (1 : Fin 2), rfl⟩
  obtain ⟨i₀, -, hi₀⟩ := Multiset.mem_map.mp hmem_neg
  obtain ⟨i₁, -, hi₁⟩ := Multiset.mem_map.mp hmem_zero
  exact ⟨hmat, ⟨i₀, i₁, hi₀, hi₁⟩⟩

/-- **Domain-authentic `Fin 2` witness on `[0, 1]`**: for `B = !![-1, -1; -1, -1]`,
`Pstar := negEigenProj B hB = !![2⁻¹, 2⁻¹; 2⁻¹, 2⁻¹]` attains minimum trace `-2` with rank `1`,
while `Pslack := 2⁻¹ • 1` has strict slack (`Pslack.PosDef`, `(1 - Pslack).PosDef`) and trace
`-1 > -2`, and `Phi := 1` attains trace `-2` with `(Phi - Pstar).PosSemidef` and rank `2`. -/
theorem exists_spectral_box_opt_witness_fin_two :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.IsHermitian)
      (Pslack Phi : Matrix (Fin 2) (Fin 2) ℝ),
      (∃ i₀ i₁ : Fin 2, hB.eigenvalues i₀ = -2 ∧ hB.eigenvalues i₁ = 0) ∧
      negEigenProj B hB ∈ loewnerBox 1 ∧
      (B * negEigenProj B hB).trace = -2 ∧
      (negEigenProj B hB).rank = 1 ∧
      Pslack.PosDef ∧ (1 - Pslack).PosDef ∧
      (B * negEigenProj B hB).trace < (B * Pslack).trace ∧
      Phi ∈ loewnerBox 1 ∧
      (B * Phi).trace = (B * negEigenProj B hB).trace ∧
      (Phi - negEigenProj B hB).PosSemidef ∧
      (negEigenProj B hB).rank < Phi.rank ∧ Phi ≠ negEigenProj B hB := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![-1, -1; -1, -1]
  have hB : B.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [B]
  obtain ⟨hPstar, heigs⟩ := negEigenProj_finTwo_witness_eq
  change negEigenProj B hB = !![(2 : ℝ)⁻¹, 2⁻¹; 2⁻¹, 2⁻¹] at hPstar
  change ∃ i₀ i₁ : Fin 2, hB.eigenvalues i₀ = -2 ∧ hB.eigenvalues i₁ = 0 at heigs
  let Pslack : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • 1
  let Phi : Matrix (Fin 2) (Fin 2) ℝ := 1
  have htr_star : (B * negEigenProj B hB).trace = -2 := by
    rw [hPstar]; simp [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hrk_star : (negEigenProj B hB).rank = 1 := by
    have htr_rk := isStarProjection_trace_eq_rank (isStarProjection_negEigenProj B hB)
    have htr_p : (negEigenProj B hB).trace = (1 : ℕ) := by
      rw [hPstar]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    exact Nat.cast_injective (htr_rk.symm.trans htr_p)
  have hslack_pd : Pslack.PosDef := PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have h1slack_pd : (1 - Pslack).PosDef := by
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) - Pslack = (2 : ℝ)⁻¹ • 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Pslack] <;> norm_num]
    exact PosDef.one.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have htr_slack : (B * negEigenProj B hB).trace < (B * Pslack).trace := by
    have hs : (B * Pslack).trace = -1 := by
      simp [B, Pslack, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    linarith
  have hhi_mem : Phi ∈ loewnerBox 1 :=
    (mem_loewnerBox_iff _ _).mpr ⟨PosDef.one.posSemidef, by simpa [Phi] using PosSemidef.zero⟩
  have htr_hi : (B * Phi).trace = (B * negEigenProj B hB).trace := by
    have h1 : (B * Phi).trace = -2 := by
      simp [B, Phi, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    linarith
  have hdiff_psd : (Phi - negEigenProj B hB).PosSemidef :=
    posSemidef_sub_negEigenProj_of_trace_eq hB hhi_mem.1 hhi_mem.2
      (htr_hi.trans (trace_mul_negEigenProj B hB))
  have hrk_hi : (negEigenProj B hB).rank < Phi.rank := by
    have h1 : Phi.rank = 2 := by simp [Phi, rank_one]
    omega
  exact ⟨B, hB, Pslack, Phi, heigs, negEigenProj_mem_loewnerBox B hB, htr_star, hrk_star,
    hslack_pd, h1slack_pd, htr_slack, hhi_mem, htr_hi, hdiff_psd, hrk_hi,
    fun h ↦ lt_irrefl _ (h ▸ hrk_hi)⟩

/-- **Domain-authentic `Fin 2` witness on `[0, S]`**: for `S = diagonal ![4, 9]` and
non-symmetric `V = !![-4⁻¹, -3⁻¹; 0, -9⁻¹]`, `Mstar = !![2, 3; 3, 9 / 2]` attains minimum trace
`-2` with rank `1`, while `Mslack = 2⁻¹ • S` has strict slack (`Mslack.PosDef`,
`(S - Mslack).PosDef`) and trace `-1 > -2`, and `Mhi = S` attains trace `-2` with
`(Mhi - Mstar).PosSemidef` and rank `2`. -/
theorem exists_posDef_box_opt_witness_fin_two :
    ∃ (S V Mstar Mslack Mhi : Matrix (Fin 2) (Fin 2) ℝ),
      S.PosDef ∧
      Mstar ∈ loewnerBox S ∧
      Mstar = !![2, 3; 3, 9 / 2] ∧
      (V * Mstar).trace = -2 ∧
      Mstar.rank = 1 ∧
      Mslack.PosDef ∧ (S - Mslack).PosDef ∧
      (V * Mstar).trace < (V * Mslack).trace ∧
      Mhi ∈ loewnerBox S ∧
      (V * Mhi).trace = (V * Mstar).trace ∧
      (Mhi - Mstar).PosSemidef ∧
      Mstar.rank < Mhi.rank ∧ Mhi ≠ Mstar := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4, 9]
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![-(4 : ℝ)⁻¹, -(3 : ℝ)⁻¹; 0, -(9 : ℝ)⁻¹]
  have hS : S.PosDef := posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hsqrtS : CFC.sqrt S = diagonal ![2, 3] := by
    have hR_psd : (diagonal (![2, 3] : Fin 2 → ℝ)).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
    rw [CFC.sqrt_eq_iff S (diagonal ![2, 3]) hS.posSemidef.nonneg hR_psd.nonneg]
    ext i j; fin_cases i <;> fin_cases j <;> simp [S] <;> norm_num
  let B : Matrix (Fin 2) (Fin 2) ℝ := sqrtCongr S ((2 : ℝ)⁻¹ • (V + Vᵀ))
  have hVT : Vᵀ = !![-(4 : ℝ)⁻¹, 0; -(3 : ℝ)⁻¹, -(9 : ℝ)⁻¹] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hB_eq : B = !![-1, -1; -1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, sqrtCongr_def, hsqrtS, hVT, V, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hB : B.IsHermitian := by rw [hB_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  obtain ⟨hPstar0, -⟩ := negEigenProj_finTwo_witness_eq
  have hPstar : negEigenProj B hB = !![(2 : ℝ)⁻¹, 2⁻¹; 2⁻¹, 2⁻¹] := by
    have hsubst : ∀ (M₁ M₂ : Matrix (Fin 2) (Fin 2) ℝ) (h₁ : M₁.IsHermitian)
        (h₂ : M₂.IsHermitian), M₁ = M₂ → negEigenProj M₁ h₁ = negEigenProj M₂ h₂ := by
      rintro M₁ M₂ h₁ h₂ rfl; rfl
    exact (hsubst _ _ hB _ hB_eq).trans hPstar0
  let Mstar : Matrix (Fin 2) (Fin 2) ℝ := sqrtCongr S (negEigenProj B hB)
  have hMstar_eq : Mstar = !![2, 3; 3, 9 / 2] := by
    dsimp only [Mstar]; rw [sqrtCongr_def, hsqrtS, hPstar]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hsynth := hS.loewnerBox_minimization_char V hB
  change Mstar ∈ loewnerBox S ∧ (V * Mstar).trace = ∑ i : Fin 2, min (hB.eigenvalues i) 0 ∧
    (∀ M ∈ loewnerBox S, (V * Mstar).trace ≤ (V * M).trace) ∧
    (∀ M ∈ loewnerBox S, (V * M).trace = (V * Mstar).trace →
      (M - Mstar).PosSemidef ∧ Mstar.rank ≤ M.rank ∧ (M.rank ≤ Mstar.rank ↔ M = Mstar)) at hsynth
  have htr_star : (V * Mstar).trace = -2 := by
    rw [hMstar_eq]
    simp [V, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hrk_star : Mstar.rank = 1 := by
    dsimp only [Mstar]; rw [hS.rank_sqrtCongr]
    have htr_rk := isStarProjection_trace_eq_rank (isStarProjection_negEigenProj B hB)
    have htr_p : (negEigenProj B hB).trace = (1 : ℕ) := by
      rw [hPstar]; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
    exact Nat.cast_injective (htr_rk.symm.trans htr_p)
  let Mslack : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ)⁻¹ • S
  have hslack_pd : Mslack.PosDef := hS.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have h1slack_pd : (S - Mslack).PosDef := by
    rw [show S - Mslack = (2 : ℝ)⁻¹ • S by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Mslack, S] <;> norm_num]
    exact hS.smul (by norm_num : (0 : ℝ) < 2⁻¹)
  have htr_slack : (V * Mstar).trace < (V * Mslack).trace := by
    have hs : (V * Mslack).trace = -1 := by
      simp [V, Mslack, S, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    linarith
  let Mhi : Matrix (Fin 2) (Fin 2) ℝ := S
  have hhi_mem : Mhi ∈ loewnerBox S :=
    (mem_loewnerBox_iff _ _).mpr ⟨hS.posSemidef, by simp [Mhi, PosSemidef.zero]⟩
  have htr_hi : (V * Mhi).trace = (V * Mstar).trace := by
    have h1 : (V * Mhi).trace = -2 := by
      simp [V, Mhi, S, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    linarith
  obtain ⟨hdiff_psd, -, -⟩ := hsynth.2.2.2 Mhi hhi_mem htr_hi
  have hrk_hi : Mstar.rank < Mhi.rank := by
    have h1 : Mhi.rank = 2 := by simpa [Mhi] using rank_of_isUnit S hS.isUnit
    omega
  exact ⟨S, V, Mstar, Mslack, Mhi, hS, hsynth.1, hMstar_eq, htr_star, hrk_star,
    hslack_pd, h1slack_pd, htr_slack, hhi_mem, htr_hi, hdiff_psd, hrk_hi,
    fun h ↦ lt_irrefl _ (h ▸ hrk_hi)⟩

end SynthesisAndWitnesses

end Matrix
