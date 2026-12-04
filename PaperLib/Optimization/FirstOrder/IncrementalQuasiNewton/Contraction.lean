module

public import PaperLib.Optimization.FirstOrder.QuasiNewton
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Incremental Quasi-Newton (IQN): Dennis–Moré BFGS Contraction and Secant Perturbation Bounds

Frobenius and weighted Frobenius BFGS contraction theory over finite index types `ι`
(`[Fintype ι] [DecidableEq ι]`), establishing the exact-secant Dennis–Moré Frobenius contraction,
rank-one secant perturbation bounds, Lipschitz-Hessian Taylor remainder estimates, and the
corrected Mokhtari–Eisen–Ribeiro one-step BFGS matrix-error inequality.

## Main declarations

* **Frobenius, weighted Frobenius, and inverse square root**: `Optimization.frobNorm`,
  `Optimization.frobNorm_def`, `Optimization.frobNorm_sq`, `Optimization.frobNorm_nonneg`,
  `Optimization.frobNorm_eq_frobenius_norm`, `Optimization.frobNorm_add_le`,
  `Optimization.frobNorm_sub_le`, `Optimization.frobNorm_smul`, `Optimization.frobNorm_vecMulVec`,
  `Optimization.frobNorm_unitary_conj`, `Optimization.l2_opNorm_toEuclideanCLM_le_frobNorm`,
  `Optimization.frobNorm_mul_le`, `Optimization.weightedFrobNorm`,
  `Optimization.weightedFrobNorm_def`, `Optimization.weightedFrobNorm_nonneg`,
  `Optimization.weightedFrobNorm_triangle`, `Optimization.weightedFrobNorm_eq_zero_iff`,
  `Optimization.invSqrtMat`, `Optimization.invSqrtMat_def`, `Optimization.posDef_invSqrtMat`,
  `Optimization.isSymm_invSqrtMat`, `Optimization.invSqrtMat_mul_self`,
  `Optimization.inv_invSqrtMat_mul_self`, `Optimization.invSqrtMat_mul_H_mul_invSqrtMat`,
  `Optimization.norm_toEuclideanCLM_invSqrtMat_sq_le`,
  `Optimization.posDef_of_weightedFrobNorm_sub_lt_one`.
* **Householder unitary alignment**: `Optimization.exists_unitary_mulVec_eq`.
* **Exact-secant Dennis–Moré BFGS contraction**: `Optimization.frobNorm_bfgsUpdate_sub_one_sq_le`,
  `Optimization.frobNorm_bfgsUpdate_sub_one_le`.
* **Secant perturbation and Mokhtari Lemma 1**: `Optimization.frobNorm_secantRankOneDiff_le`,
  `Optimization.norm_grad_sub_hess_mul_le`, `Optimization.weightedFrobNorm_bfgsUpdate_sub_le`,
  `Optimization.weightedFrobNorm_bfgsUpdate_sub_le_of_weightedFrobNorm_lt`.
* **Concrete `Fin 2` witnesses**:
  `Optimization.exists_finTwo_weightedFrobNorm_contraction_witness`,
  `Optimization.finTwo_bfgsUpdate_spectral_sharpness_witness`,
  `Optimization.exists_finTwo_bfgsUpdate_spectral_sharpness_refutation`.
-/

@[expose] public section

open Matrix

namespace Optimization

private lemma mulVec_dotProduct_mulVec {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x y : ι → ℝ) : (A *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Aᵀ *ᵥ y) := by
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]

private lemma quad_symm_mul {ι : Type*} [Fintype ι] (M B : Matrix ι ι ℝ) (hM : M.IsSymm)
    (v : ι → ℝ) : v ⬝ᵥ ((M * B * M) *ᵥ v) = (M *ᵥ v) ⬝ᵥ (B *ᵥ (M *ᵥ v)) := by
  rw [← mulVec_mulVec v (M * B) M, ← mulVec_mulVec (M *ᵥ v) M B, dotProduct_mulVec,
    ← mulVec_transpose, hM.eq]

private lemma quad_pos_c {ι : Type*} [Fintype ι] {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ (H *ᵥ x) := by
  simpa only [star_trivial] using hH.dotProduct_mulVec_pos hx

private lemma dotProduct_self_nonneg_c {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne {ι : Type*} [Fintype ι] {x : ι → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  have hne : ∃ i : ι, x i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (funext hall)
  obtain ⟨i₀, hi₀⟩ := hne
  have hsingle : (x i₀) ^ 2 ≤ x ⬝ᵥ x := by
    simpa only [dotProduct, sq] using
      Finset.single_le_sum (f := fun i : ι ↦ x i * x i)
        (fun i _ ↦ mul_self_nonneg (x i)) (Finset.mem_univ i₀)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hsingle

private lemma norm_sq_eq_dotProduct {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq]

private lemma norm_eq_sqrt_dotProduct {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖ = Real.sqrt (x.ofLp ⬝ᵥ x.ofLp) := by
  rw [← norm_sq_eq_dotProduct x, Real.sqrt_sq (norm_nonneg x)]

private lemma abs_dotProduct_le_sqrt {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsq : |u ⬝ᵥ v| ^ 2 ≤ (Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (dotProduct_self_nonneg_c u),
      Real.sq_sqrt (dotProduct_self_nonneg_c v)]
    simpa only [dotProduct, ← sq] using hcs
  exact (sq_le_sq₀ (abs_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp hsq

/-! ### 1. Frobenius Norm, Weighted Frobenius Norm, and Inverse Square Root -/

section NormsAndInvSqrt

section FrobNorm

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Explicit real **Frobenius norm** `‖A‖_F = √(∑ i j, (A i j)^2)`. -/
noncomputable def frobNorm (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

/-- Definitional unfolding of `Optimization.frobNorm`. -/
theorem frobNorm_def (A : Matrix m n ℝ) :
    frobNorm A = Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2) := rfl

/-- Nonnegativity of `Optimization.frobNorm`. -/
@[simp]
theorem frobNorm_nonneg (A : Matrix m n ℝ) : 0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

/-- Exact squared identity for `Optimization.frobNorm`. -/
@[simp, grind =]
theorem frobNorm_sq (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
  rw [frobNorm_def, Real.sq_sqrt (by positivity)]

open scoped Matrix.Norms.Frobenius in
/-- Bridge from `Optimization.frobNorm` to Mathlib's scoped `Matrix.Norms.Frobenius` norm. -/
theorem frobNorm_eq_frobenius_norm (A : Matrix m n ℝ) :
    frobNorm A = ‖A‖ := by
  rw [frobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

@[simp, grind =]
theorem frobNorm_zero : frobNorm (0 : Matrix m n ℝ) = 0 := by simp [frobNorm_def]

@[simp, grind =]
theorem frobNorm_neg (A : Matrix m n ℝ) : frobNorm (-A) = frobNorm A := by simp [frobNorm_def]

@[simp, grind =]
theorem frobNorm_transpose (A : Matrix m n ℝ) : frobNorm Aᵀ = frobNorm A := by
  rw [frobNorm_def, frobNorm_def, Finset.sum_comm]
  simp only [Matrix.transpose_apply]

/-- Zero characterization `frobNorm A = 0 ↔ A = 0`. -/
@[simp]
theorem frobNorm_eq_zero_iff (A : Matrix m n ℝ) : frobNorm A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, norm_eq_zero]

/-- Positivity of `frobNorm A` for nonzero matrices `A ≠ 0`. -/
theorem frobNorm_pos_of_ne {A : Matrix m n ℝ} (hA : A ≠ 0) : 0 < frobNorm A :=
  lt_of_le_of_ne (frobNorm_nonneg A) (Ne.symm (mt (frobNorm_eq_zero_iff A).mp hA))

/-- Triangle inequality for `Optimization.frobNorm`. -/
theorem frobNorm_add_le (A B : Matrix m n ℝ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using norm_add_le A B

/-- Subtraction triangle inequality for `Optimization.frobNorm`. -/
theorem frobNorm_sub_le (A B : Matrix m n ℝ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg, ← frobNorm_neg B]
  exact frobNorm_add_le A (-B)

/-- Scalar homogeneity of `Optimization.frobNorm`. -/
@[simp, grind =]
theorem frobNorm_smul (c : ℝ) (A : Matrix m n ℝ) :
    frobNorm (c • A) = |c| * frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm, Real.norm_eq_abs] using norm_smul c A

/-- Exact Frobenius norm of a rank-one outer product `Matrix.vecMulVec u v`. -/
@[simp, grind =]
theorem frobNorm_vecMulVec (u : m → ℝ) (v : n → ℝ) :
    frobNorm (Matrix.vecMulVec u v) = Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [frobNorm_def, ← Real.sqrt_mul (dotProduct_self_nonneg_c u)]
  congr 1
  simp only [Matrix.vecMulVec_apply, mul_pow, dotProduct, Finset.sum_mul, Finset.mul_sum, ← sq]
  exact Finset.sum_comm

/-- Submultiplicativity of `Optimization.frobNorm`. -/
theorem frobNorm_mul_le (A : Matrix l m ℝ) (B : Matrix m n ℝ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using Matrix.frobenius_norm_mul A B

/-- Frobenius Cauchy–Schwarz bound for matrix-vector multiplication. -/
theorem dotProduct_mulVec_self_le_frobNorm_sq_mul (A : Matrix m n ℝ) (v : n → ℝ) :
    (A *ᵥ v) ⬝ᵥ (A *ᵥ v) ≤ frobNorm A ^ 2 * (v ⬝ᵥ v) := by
  rw [frobNorm_sq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [mulVec, dotProduct, ← sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) v

/-- Frobenius norm of the identity matrix. -/
theorem frobNorm_one [DecidableEq n] :
    frobNorm (1 : Matrix n n ℝ) = Real.sqrt (Fintype.card n : ℝ) := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm, RCLike.ofReal_real_eq_id] using
    Matrix.frobenius_norm_one (𝕜 := ℝ) (n := n)

end FrobNorm

section FrobSquareAndOpNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left unitary invariance of `Optimization.frobNorm`. -/
theorem frobNorm_unitary_mul {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) : frobNorm (Q * A) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using Matrix.frobenius_norm_unitary_mul ⟨Q, hQ⟩ A

/-- Right unitary invariance of `Optimization.frobNorm`. -/
theorem frobNorm_mul_unitary {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) : frobNorm (A * Q) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobNorm_eq_frobenius_norm] using Matrix.frobenius_norm_mul_unitary A ⟨Q, hQ⟩

/-- Orthogonal conjugation invariance of `Optimization.frobNorm`. -/
theorem frobNorm_unitary_conj {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ)
    (A : Matrix ι ι ℝ) : frobNorm (Q * A * Qᵀ) = frobNorm A := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobNorm_eq_frobenius_norm, frobNorm_eq_frobenius_norm,
    ← Matrix.conjTranspose_eq_transpose_of_trivial Q]
  exact Matrix.frobenius_norm_unitary_conj ⟨Q, hQ⟩ A

/-- Operator norm of `Matrix.toEuclideanCLM A` is bounded by `frobNorm A`. -/
theorem l2_opNorm_toEuclideanCLM_le_frobNorm (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ ≤ frobNorm A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  rw [mul_pow, norm_sq_eq_dotProduct, norm_sq_eq_dotProduct, Matrix.ofLp_toEuclideanCLM]
  exact dotProduct_mulVec_self_le_frobNorm_sq_mul A x.ofLp

end FrobSquareAndOpNorm

section WeightedFrob

variable {ι : Type*} [Fintype ι]

/-- **Weighted Frobenius norm** `‖A‖_M = ‖M A M‖_F`. -/
noncomputable def weightedFrobNorm (M A : Matrix ι ι ℝ) : ℝ :=
  frobNorm (M * A * M)

/-- Definitional unfolding of `Optimization.weightedFrobNorm`. -/
theorem weightedFrobNorm_def (M A : Matrix ι ι ℝ) :
    weightedFrobNorm M A = frobNorm (M * A * M) := rfl

/-- Nonnegativity of `Optimization.weightedFrobNorm`. -/
@[simp]
theorem weightedFrobNorm_nonneg (M A : Matrix ι ι ℝ) : 0 ≤ weightedFrobNorm M A :=
  frobNorm_nonneg _

@[simp, grind =]
theorem weightedFrobNorm_zero (M : Matrix ι ι ℝ) : weightedFrobNorm M 0 = 0 := by
  simp [weightedFrobNorm_def]

@[simp, grind =]
theorem weightedFrobNorm_neg (M A : Matrix ι ι ℝ) :
    weightedFrobNorm M (-A) = weightedFrobNorm M A := by
  simp [weightedFrobNorm_def]

@[simp, grind =]
theorem weightedFrobNorm_smul (M : Matrix ι ι ℝ) (c : ℝ) (A : Matrix ι ι ℝ) :
    weightedFrobNorm M (c • A) = |c| * weightedFrobNorm M A := by
  simp [weightedFrobNorm_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Triangle inequality for `Optimization.weightedFrobNorm`. -/
theorem weightedFrobNorm_triangle (M A B : Matrix ι ι ℝ) :
    weightedFrobNorm M (A + B) ≤ weightedFrobNorm M A + weightedFrobNorm M B := by
  rw [weightedFrobNorm_def, weightedFrobNorm_def, weightedFrobNorm_def, Matrix.mul_add,
    Matrix.add_mul]
  exact frobNorm_add_le _ _

/-- Definiteness of `Optimization.weightedFrobNorm` for positive definite weights `M`. -/
theorem weightedFrobNorm_eq_zero_iff {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (A : Matrix ι ι ℝ) : weightedFrobNorm M A = 0 ↔ A = 0 := by
  classical
  rw [weightedFrobNorm_def, frobNorm_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
  calc A = M⁻¹ * (M * A * M) * M⁻¹ := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul M hunit, Matrix.one_mul,
          Matrix.mul_assoc, mul_nonsing_inv M hunit, Matrix.mul_one]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul]

end WeightedFrob

section InvSqrt

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Symmetric inverse square root `H_*^{-1/2} = CFC.sqrt H_*⁻¹` of a real matrix. -/
noncomputable def invSqrtMat (H : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  CFC.sqrt H⁻¹

/-- Definitional unfolding of `Optimization.invSqrtMat`. -/
theorem invSqrtMat_def (H : Matrix ι ι ℝ) : invSqrtMat H = CFC.sqrt H⁻¹ := rfl

@[simp, grind =]
theorem invSqrtMat_one : invSqrtMat (1 : Matrix ι ι ℝ) = 1 := by
  rw [invSqrtMat_def, inv_one, CFC.sqrt_one]

/-- Symmetry of `Optimization.invSqrtMat H` for any matrix `H`. -/
theorem isSymm_invSqrtMat (H : Matrix ι ι ℝ) : (invSqrtMat H).IsSymm := by
  rw [invSqrtMat_def]
  exact (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H⁻¹)).isHermitian.isSymm

/-- Square identity `invSqrtMat H * invSqrtMat H = H⁻¹` for positive definite `H`. -/
theorem invSqrtMat_mul_self {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    invSqrtMat H * invSqrtMat H = H⁻¹ := by
  rw [invSqrtMat_def]
  exact CFC.sqrt_mul_sqrt_self H⁻¹ hH.inv.posSemidef.nonneg

/-- Positive definiteness of `Optimization.invSqrtMat H` when `H.PosDef`. -/
theorem posDef_invSqrtMat {H : Matrix ι ι ℝ} (hH : H.PosDef) : (invSqrtMat H).PosDef := by
  have hps : (invSqrtMat H).PosSemidef := Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg H⁻¹)
  have hdet_sq : (invSqrtMat H).det * (invSqrtMat H).det = H⁻¹.det := by
    rw [← Matrix.det_mul, invSqrtMat_mul_self hH]
  have hdet_ne : (invSqrtMat H).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_sq
    exact hH.inv.det_pos.ne' hdet_sq.symm
  exact hps.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne))

/-- Inverse square identity `(invSqrtMat H)⁻¹ * (invSqrtMat H)⁻¹ = H` for positive definite `H`. -/
theorem inv_invSqrtMat_mul_self {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    (invSqrtMat H)⁻¹ * (invSqrtMat H)⁻¹ = H := by
  set M := invSqrtMat H
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
  have hH_unit : IsUnit H.det := isUnit_iff_ne_zero.mpr hH.det_pos.ne'
  have hleft : (M⁻¹ * M⁻¹) * H⁻¹ = 1 := by
    calc (M⁻¹ * M⁻¹) * H⁻¹ = M⁻¹ * M⁻¹ * (M * M) := by rw [invSqrtMat_mul_self hH]
      _ = M⁻¹ * (M⁻¹ * M) * M := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul M hM_unit, Matrix.mul_one, nonsing_inv_mul M hM_unit]
  calc M⁻¹ * M⁻¹ = (M⁻¹ * M⁻¹) * (H⁻¹ * H) := by rw [nonsing_inv_mul H hH_unit, Matrix.mul_one]
    _ = ((M⁻¹ * M⁻¹) * H⁻¹) * H := by simp only [Matrix.mul_assoc]
    _ = H := by rw [hleft, Matrix.one_mul]

/-- Fundamental congruence identity `invSqrtMat H * H * invSqrtMat H = 1`. -/
theorem invSqrtMat_mul_H_mul_invSqrtMat {H : Matrix ι ι ℝ} (hH : H.PosDef) :
    invSqrtMat H * H * invSqrtMat H = 1 := by
  set M := invSqrtMat H
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
  calc M * H * M = M * (M⁻¹ * M⁻¹) * M := by rw [inv_invSqrtMat_mul_self hH]
    _ = (M * M⁻¹) * (M⁻¹ * M) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv M hM_unit, nonsing_inv_mul M hM_unit, Matrix.mul_one]

/-- Operator-norm square bound `‖Matrix.toEuclideanCLM (invSqrtMat H)‖^2 ≤ 1 / μ` when
`μ I ⪯ H`. -/
theorem norm_toEuclideanCLM_invSqrtMat_sq_le {H : Matrix ι ι ℝ} (hH : H.PosDef)
    {μ : ℝ} (hμ : 0 < μ) (hlo : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H *ᵥ v)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (invSqrtMat H)‖ ^ 2 ≤ 1 / μ := by
  set M := invSqrtMat H
  have hM_sym : M.IsSymm := isSymm_invSqrtMat H
  have hM_bd : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ Real.sqrt (1 / μ) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))).mp ?_
    rw [mul_pow, Real.sq_sqrt (one_div_nonneg.mpr hμ.le), norm_sq_eq_dotProduct,
      norm_sq_eq_dotProduct, Matrix.ofLp_toEuclideanCLM]
    set u : ι → ℝ := M *ᵥ x.ofLp
    have hu_quad : u ⬝ᵥ (H *ᵥ u) = x.ofLp ⬝ᵥ x.ofLp := by
      rw [show u = M *ᵥ x.ofLp from rfl, ← quad_symm_mul M H hM_sym x.ofLp,
        invSqrtMat_mul_H_mul_invSqrtMat hH, one_mulVec]
    have hmu_u := hlo u
    rw [hu_quad] at hmu_u
    rw [one_div, inv_mul_eq_div, le_div_iff₀' hμ]
    linarith
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ^ 2 ≤ Real.sqrt (1 / μ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hM_bd 2
    _ = 1 / μ := Real.sq_sqrt (one_div_nonneg.mpr hμ.le)

/-- Positive definiteness and Loewner lower bound `(1 - δ) H ⪯ B` from
`weightedFrobNorm (invSqrtMat H) (B - H) ≤ δ < 1`. -/
theorem posDef_of_weightedFrobNorm_sub_lt_one {H B : Matrix ι ι ℝ} (hH : H.PosDef)
    (hB_sym : B.IsSymm) {δ : ℝ} (hδ : weightedFrobNorm (invSqrtMat H) (B - H) ≤ δ)
    (hδ1 : δ < 1) :
    B.PosDef ∧ ∀ v : ι → ℝ, (1 - δ) * (v ⬝ᵥ (H *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v) := by
  set M := invSqrtMat H
  have hM_sym : M.IsSymm := isSymm_invSqrtMat H
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr (posDef_invSqrtMat hH).det_pos.ne'
  have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM_sym.eq]
  have hfrob : frobNorm (M * B * M - 1) ≤ δ := by
    have hmat : M * B * M - 1 = M * (B - H) * M := by
      rw [Matrix.mul_sub, Matrix.sub_mul, invSqrtMat_mul_H_mul_invSqrtMat hH]
    simpa only [hmat, weightedFrobNorm_def] using hδ
  have hδ0 : 0 ≤ δ := (frobNorm_nonneg _).trans hfrob
  have hlo : ∀ v : ι → ℝ, (1 - δ) * (v ⬝ᵥ (H *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v) := fun v ↦ by
    let w : ι → ℝ := M⁻¹ *ᵥ v
    have hnorm_w : w ⬝ᵥ w = v ⬝ᵥ (H *ᵥ v) := by
      rw [show w = M⁻¹ *ᵥ v from rfl, mulVec_dotProduct_mulVec, hMinv_sym.eq, mulVec_mulVec,
        inv_invSqrtMat_mul_self hH]
    have hMBM : w ⬝ᵥ ((M * B * M) *ᵥ w) = v ⬝ᵥ (B *ᵥ v) := by
      rw [show w = M⁻¹ *ᵥ v from rfl, mulVec_dotProduct_mulVec, hMinv_sym.eq, mulVec_mulVec,
        mulVec_mulVec]
      have hconj : M⁻¹ * (M * B * M) * M⁻¹ = B := by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv M hM_unit, Matrix.mul_one, ← Matrix.mul_assoc,
          nonsing_inv_mul M hM_unit, Matrix.one_mul]
      rw [hconj]
    have hquad_w : w ⬝ᵥ ((M * B * M - 1) *ᵥ w) = v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (H *ᵥ v) := by
      rw [sub_mulVec, dotProduct_sub, one_mulVec, hMBM, hnorm_w]
    have hnorm2 : Real.sqrt (((M * B * M - 1) *ᵥ w) ⬝ᵥ ((M * B * M - 1) *ᵥ w)) ≤
        δ * Real.sqrt (w ⬝ᵥ w) := by
      have hsq : ((M * B * M - 1) *ᵥ w) ⬝ᵥ ((M * B * M - 1) *ᵥ w) ≤ δ ^ 2 * (w ⬝ᵥ w) :=
        (dotProduct_mulVec_self_le_frobNorm_sq_mul (M * B * M - 1) w).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frobNorm_nonneg _) hfrob 2)
            (dotProduct_self_nonneg_c w))
      calc Real.sqrt (((M * B * M - 1) *ᵥ w) ⬝ᵥ ((M * B * M - 1) *ᵥ w))
          ≤ Real.sqrt (δ ^ 2 * (w ⬝ᵥ w)) := Real.sqrt_le_sqrt hsq
        _ = δ * Real.sqrt (w ⬝ᵥ w) := by
            rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0]
    have hcs : |w ⬝ᵥ ((M * B * M - 1) *ᵥ w)| ≤ δ * (w ⬝ᵥ w) := by
      calc |w ⬝ᵥ ((M * B * M - 1) *ᵥ w)|
          ≤ Real.sqrt (w ⬝ᵥ w) *
              Real.sqrt (((M * B * M - 1) *ᵥ w) ⬝ᵥ ((M * B * M - 1) *ᵥ w)) :=
            abs_dotProduct_le_sqrt _ _
        _ ≤ Real.sqrt (w ⬝ᵥ w) * (δ * Real.sqrt (w ⬝ᵥ w)) :=
            mul_le_mul_of_nonneg_left hnorm2 (Real.sqrt_nonneg _)
        _ = δ * (w ⬝ᵥ w) := by
            rw [mul_left_comm, ← sq, Real.sq_sqrt (dotProduct_self_nonneg_c _)]
    rw [hquad_w, hnorm_w] at hcs; linarith [(abs_le.mp hcs).1]
  refine ⟨PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hB_sym) fun v hv ↦ ?_, hlo⟩
  rw [star_trivial]; exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hδ1) (quad_pos_c hH hv)) (hlo v)

end InvSqrt

end NormsAndInvSqrt

/-! ### 2. Householder Unitary Alignment -/

section Householder

/-- **Householder unitary alignment**: for any two unit vectors `u, v : EuclideanSpace ℝ ι`, there
exists an orthogonal matrix `Q ∈ Matrix.unitaryGroup ι ℝ` with `Q *ᵥ u.ofLp = v.ofLp`. -/
theorem exists_unitary_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : EuclideanSpace ℝ ι) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ Q : Matrix ι ι ℝ, Q ∈ Matrix.unitaryGroup ι ℝ ∧ Q *ᵥ u.ofLp = v.ofLp := by
  by_cases huv : u = v
  · exact ⟨1, Submonoid.one_mem _, by rw [one_mulVec, huv]⟩
  · let w : ι → ℝ := u.ofLp - v.ofLp
    have hw_ne : w ≠ 0 := fun h0 ↦ huv (WithLp.ofLp_injective 2 (sub_eq_zero.mp h0))
    have hww_pos : 0 < w ⬝ᵥ w := dotProduct_self_pos_of_ne hw_ne
    let r : ℝ := Real.sqrt (w ⬝ᵥ w)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hww_pos
    let n : ι → ℝ := (1 / r) • w
    have hnn : n ⬝ᵥ n = 1 := by
      simp only [n, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hr_sq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww_pos.le
      field_simp [hr_pos.ne']; exact hr_sq.symm
    let Q : Matrix ι ι ℝ := 1 - (2 : ℝ) • Matrix.vecMulVec n n
    have hQ_sym : Q.IsSymm := by
      refine IsSymm.ext fun i j ↦ ?_
      simp only [Q, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, eq_comm]
      ring
    have hQ_mem : Q ∈ Matrix.unitaryGroup ι ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      have hstar : star Q = Q := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hQ_sym.eq]
      rw [hstar]
      have hvv_sq : Matrix.vecMulVec n n * Matrix.vecMulVec n n = Matrix.vecMulVec n n := by
        rw [vecMulVec_mul_vecMulVec, hnn, one_smul]
      ext i j
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, hvv_sq, Matrix.sub_apply, Matrix.one_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hu, one_pow]
    have hvv : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hv, one_pow]
    have hwu : w ⬝ᵥ u.ofLp = (1 / 2 : ℝ) * (w ⬝ᵥ w) := by
      have h1 : w ⬝ᵥ u.ofLp = 1 - v.ofLp ⬝ᵥ u.ofLp := by simp only [w, sub_dotProduct, huu]
      have h2 : w ⬝ᵥ w = 2 * (1 - v.ofLp ⬝ᵥ u.ofLp) := by
        simp only [w, sub_dotProduct, dotProduct_sub, huu, hvv, dotProduct_comm u.ofLp v.ofLp]
        ring
      rw [h1, h2]; ring
    have hQu : Q *ᵥ u.ofLp = v.ofLp := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
      have hcoef : (2 * (n ⬝ᵥ u.ofLp)) • n = w := by
        rw [smul_smul]
        have hc : 2 * (n ⬝ᵥ u.ofLp) * (1 / r) = 1 := by
          simp only [n, smul_dotProduct, smul_eq_mul, hwu]
          have hr_sq : r ^ 2 = w ⬝ᵥ w := Real.sq_sqrt hww_pos.le
          field_simp [hr_pos.ne']
          exact hr_sq.symm
        rw [hc, one_smul]
      rw [hcoef]
      simp only [w]; abel
    exact ⟨Q, hQ_mem, hQu⟩

end Householder

/-! ### 3. Exact-Secant Dennis–Moré BFGS Frobenius Contraction -/

section ExactSecantContraction

private lemma bfgsUpdate_smul_smul {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ)
    {c : ℝ} (hc : c ≠ 0) (s y : ι → ℝ) :
    bfgsUpdate B (c • s) (c • y) = bfgsUpdate B s y := by
  ext i j
  simp only [bfgsUpdate_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    Pi.smul_apply]
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  field_simp [hc2]

private lemma mat_mul_vecMulVec_mul_transpose {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    A * Matrix.vecMulVec u u * Aᵀ = Matrix.vecMulVec (A *ᵥ u) (A *ᵥ u) := by
  ext i j
  rw [Matrix.vecMulVec_apply]
  calc (A * Matrix.vecMulVec u u * Aᵀ) i j
      = ∑ k, (∑ l, A i l * (u l * u k)) * A j k := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply]
    _ = ∑ l, (A i l * u l) * ∑ k, (A j k * u k) := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = (A *ᵥ u) i * (A *ᵥ u) j := by simp only [mulVec, dotProduct, Finset.sum_mul]

private lemma unitary_conj_bfgsUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {Q : Matrix ι ι ℝ} (hQ : Q ∈ Matrix.unitaryGroup ι ℝ) (s y : ι → ℝ) :
    Q * bfgsUpdate B s y * Qᵀ = bfgsUpdate (Q * B * Qᵀ) (Q *ᵥ s) (Q *ᵥ y) := by
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ
  have hQBs : (Q * B * Qᵀ) *ᵥ (Q *ᵥ s) = Q *ᵥ (B *ᵥ s) := by
    rw [← mulVec_mulVec (Q *ᵥ s) (Q * B) Qᵀ, mulVec_mulVec s Qᵀ Q, hQtQ, one_mulVec,
      ← mulVec_mulVec]
  have hsBs : (Q *ᵥ s) ⬝ᵥ (Q *ᵥ (B *ᵥ s)) = s ⬝ᵥ (B *ᵥ s) := by
    rw [mulVec_dotProduct_mulVec, mulVec_mulVec, hQtQ, one_mulVec]
  have hys : (Q *ᵥ y) ⬝ᵥ (Q *ᵥ s) = y ⬝ᵥ s := by
    rw [mulVec_dotProduct_mulVec, mulVec_mulVec, hQtQ, one_mulVec]
  rw [bfgsUpdate_def, bfgsUpdate_def, hQBs, hsBs, hys, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, mat_mul_vecMulVec_mul_transpose Q (B *ᵥ s),
    mat_mul_vecMulVec_mul_transpose Q y]

private lemma symm_conj_bfgsUpdate {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M B : Matrix ι ι ℝ} (hM_sym : M.IsSymm) (hM_det : M.det ≠ 0) (s y : ι → ℝ) :
    M * bfgsUpdate B s y * M = bfgsUpdate (M * B * M) (M⁻¹ *ᵥ s) (M *ᵥ y) := by
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMM_inv : M * M⁻¹ = 1 := mul_nonsing_inv M hM_unit
  have hMinvM : M⁻¹ * M = 1 := nonsing_inv_mul M hM_unit
  have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM_sym.eq]
  have hMBs : (M * B * M) *ᵥ (M⁻¹ *ᵥ s) = M *ᵥ (B *ᵥ s) := by
    rw [← mulVec_mulVec (M⁻¹ *ᵥ s) (M * B) M, mulVec_mulVec s M M⁻¹, hMM_inv, one_mulVec,
      ← mulVec_mulVec]
  have hsBs : (M⁻¹ *ᵥ s) ⬝ᵥ (M *ᵥ (B *ᵥ s)) = s ⬝ᵥ (B *ᵥ s) := by
    rw [mulVec_dotProduct_mulVec, hMinv_sym.eq, mulVec_mulVec, hMinvM, one_mulVec]
  have hys : (M *ᵥ y) ⬝ᵥ (M⁻¹ *ᵥ s) = y ⬝ᵥ s := by
    rw [mulVec_dotProduct_mulVec, hM_sym.eq, mulVec_mulVec, hMM_inv, one_mulVec]
  have hrank : ∀ u : ι → ℝ,
      M * Matrix.vecMulVec u u * M = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ u) := fun u ↦ by
    rw [← mat_mul_vecMulVec_mul_transpose M u, hM_sym.eq]
  rw [bfgsUpdate_def, bfgsUpdate_def, hMBs, hsBs, hys, Matrix.mul_add, Matrix.mul_sub,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, hrank (B *ᵥ s), hrank y]

private lemma scalar_bfgs_contraction_ineq {lam₀ a x : ℝ}
    (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1) (ha : -1 ≤ a) (hx : 0 ≤ x) :
    (lam₀ / 4) * (a ^ 2 + (1 + a) * x) ≤ (a + x) ^ 2 + 2 * lam₀ * x := by
  let K : ℝ := (2 - lam₀ / 4) * a + 7 * lam₀ / 4
  have hdiff : (a + x) ^ 2 + 2 * lam₀ * x - (lam₀ / 4) * (a ^ 2 + (1 + a) * x) =
      (1 - lam₀ / 4) * a ^ 2 + K * x + x ^ 2 := by
    dsimp only [K]; ring
  rw [← sub_nonneg, hdiff]
  by_cases hK : 0 ≤ K
  · have h1 : 0 ≤ (1 - lam₀ / 4) * a ^ 2 := mul_nonneg (by linarith) (sq_nonneg a)
    have h2 : 0 ≤ K * x := mul_nonneg hK hx
    have h3 : 0 ≤ x ^ 2 := sq_nonneg x
    linarith
  · push Not at hK
    have hcomp : (1 - lam₀ / 4) * a ^ 2 + K * x + x ^ 2 =
        (x + K / 2) ^ 2 + ((1 - lam₀ / 4) * a ^ 2 - K ^ 2 / 4) := by ring
    rw [hcomp]
    let q : ℝ → ℝ := fun t ↦ lam₀ * t ^ 2 + (112 - 14 * lam₀) * t + 49 * lam₀
    have h64 : 64 * ((1 - lam₀ / 4) * a ^ 2 - K ^ 2 / 4) = -lam₀ * q a := by
      dsimp only [K, q]; ring
    have hden_pos : 0 < 8 - lam₀ := by linarith
    let a₀ : ℝ := -7 * lam₀ / (8 - lam₀)
    have ha_lt_a₀ : a < a₀ := by
      have hK_eq : K = ((8 - lam₀) * a + 7 * lam₀) / 4 := by dsimp only [K]; ring
      rw [hK_eq] at hK
      have hlt : (8 - lam₀) * a + 7 * lam₀ < 0 := by linarith
      dsimp only [a₀]
      rw [lt_div_iff₀ hden_pos]
      linarith
    have ha₀_ge : -1 ≤ a₀ := by
      dsimp only [a₀]; rw [le_div_iff₀ hden_pos]; linarith
    have hq_diff : q a₀ - q a = (a₀ - a) * (lam₀ * (a₀ + a) + 112 - 14 * lam₀) := by
      dsimp only [q]; ring
    have hq_inc : q a ≤ q a₀ := by
      have h1 : 0 ≤ a₀ - a := sub_nonneg.mpr ha_lt_a₀.le
      have h2 : 0 ≤ lam₀ * (a₀ + a) + 112 - 14 * lam₀ := by nlinarith
      linarith [mul_nonneg h1 h2]
    have hKa₀ : (2 - lam₀ / 4) * a₀ + 7 * lam₀ / 4 = 0 := by
      dsimp only [a₀]; field_simp [hden_pos.ne']; ring
    have hqa₀_id : -lam₀ * q a₀ = 64 * ((1 - lam₀ / 4) * a₀ ^ 2 - ((2 - lam₀ / 4) * a₀ +
        7 * lam₀ / 4) ^ 2 / 4) := by dsimp only [q]; ring
    have hqa₀_nonpos : q a₀ ≤ 0 := by
      rw [hKa₀, zero_pow (by norm_num), zero_div, sub_zero] at hqa₀_id
      have hpos_rhs : 0 ≤ 64 * ((1 - lam₀ / 4) * a₀ ^ 2) :=
        mul_nonneg (by norm_num) (mul_nonneg (by linarith) (sq_nonneg _))
      nlinarith
    have hqa_nonpos : q a ≤ 0 := hq_inc.trans hqa₀_nonpos
    have hrem : 0 ≤ (1 - lam₀ / 4) * a ^ 2 - K ^ 2 / 4 := by
      have hpos : 0 ≤ lam₀ * (-q a) := mul_nonneg hlam₀_pos.le (neg_nonneg.mpr hqa_nonpos)
      linarith
    linarith [sq_nonneg (x + K / 2)]

private lemma frobNorm_bfgsUpdate_sub_one_sq_le_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB_sym : B.IsSymm)
    {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1)
    (hmin : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v)) (i₀ : ι) :
    let e : ι → ℝ := Pi.single i₀ (1 : ℝ)
    frobNorm (bfgsUpdate B e e - 1) ^ 2 ≤
      frobNorm (B - 1) ^ 2 - (lam₀ / 4) * (((B - 1) *ᵥ e) ⬝ᵥ ((B - 1) *ᵥ e)) := by
  intro e
  set A : Matrix ι ι ℝ := B - 1
  have hA_sym : A.IsSymm := hB_sym.sub Matrix.isSymm_one
  have hB_eq : B = 1 + A := by simp [A]
  let a : ℝ := A i₀ i₀
  let p : ℝ := 1 + a
  have hee : e ⬝ᵥ e = 1 := by simp [e]
  have heBe : e ⬝ᵥ (B *ᵥ e) = p := by
    simp only [e, p, a, A, dotProduct, mulVec, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
      Matrix.sub_apply, Matrix.one_apply_eq]
    ring
  have hp_ge : lam₀ ≤ p := by have hv := hmin e; rwa [hee, heBe, mul_one] at hv
  have hp_pos : 0 < p := lt_of_lt_of_le hlam₀_pos hp_ge
  let S : Finset ι := Finset.univ.erase i₀
  let r : ι → ℝ := fun i ↦ if i = i₀ then 0 else A i i₀
  let R : ℝ := ∑ i ∈ S, (r i) ^ 2
  have hR_nonneg : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAe_dot : (A *ᵥ e) ⬝ᵥ (A *ᵥ e) = a ^ 2 + R := by
    have hmul : ∀ i, (A *ᵥ e) i = A i i₀ := fun i ↦ by simp [e, mulVec, dotProduct, Pi.single_apply]
    simp only [dotProduct, hmul]
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ A i i₀ * A i i₀) (Finset.mem_univ i₀)]
    congr 1
    · simp [a, sq]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [r, Finset.ne_of_mem_erase hi, sq]
  let C : Matrix ι ι ℝ := bfgsUpdate B e e - 1
  have hC_i₀ : ∀ j : ι, C i₀ j = 0 := by
    intro j
    have hBe_j : (B *ᵥ e) j = B j i₀ := by simp [e, mulVec, dotProduct, Pi.single_apply]
    have hBe_i₀ : (B *ᵥ e) i₀ = p := by
      simp [e, p, a, A, mulVec, dotProduct, Pi.single_apply, Matrix.sub_apply, Matrix.one_apply_eq]
    by_cases hj : j = i₀
    · subst hj
      simp only [C, Matrix.sub_apply, bfgsUpdate_apply, heBe, hee, hBe_i₀, Matrix.one_apply_eq, e,
        Pi.single_eq_same, div_one, one_mul]
      rw [show B j j = p by simp [p, a, A]]; field_simp [hp_pos.ne']; ring
    · simp only [C, Matrix.sub_apply, bfgsUpdate_apply, heBe, hee, hBe_i₀, hBe_j,
        Matrix.one_apply_ne (Ne.symm hj), e, Pi.single_eq_same, Pi.single_eq_of_ne hj,
        mul_zero, div_one, sub_zero]
      rw [hB_sym.apply j i₀]; field_simp [hp_pos.ne']; ring
  have hC_j₀ : ∀ i : ι, C i i₀ = 0 := fun i ↦ by
    have hC_sym : C.IsSymm := (isSymm_bfgsUpdate hB_sym e e).sub Matrix.isSymm_one
    have hij : C i i₀ = C i₀ i := by simpa using hC_sym.apply i₀ i
    rw [hij, hC_i₀ i]
  have hC_SS : ∀ i ∈ S, ∀ j ∈ S, C i j = A i j - r i * r j / p := by
    intro i hi j hj
    have hi0 : i ≠ i₀ := Finset.ne_of_mem_erase hi
    have hj0 : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hBi : (B *ᵥ e) i = r i := by simp [e, r, A, hi0, mulVec, dotProduct, Pi.single_apply]
    have hBj : (B *ᵥ e) j = r j := by simp [e, r, A, hj0, mulVec, dotProduct, Pi.single_apply]
    simp only [C, Matrix.sub_apply, bfgsUpdate_apply, heBe, hee, hBi, hBj, e,
      Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hj0, mul_zero, add_zero, A]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.one_apply_eq]; ring
    · simp only [Matrix.one_apply_ne hij]; ring
  let q_r : ℝ := ∑ i ∈ S, ∑ j ∈ S, A i j * r i * r j
  have hA_frob : frobNorm A ^ 2 = a ^ 2 + 2 * R + ∑ i ∈ S, ∑ j ∈ S, (A i j) ^ 2 := by
    rw [frobNorm_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrow0 : ∑ j : ι, (A i₀ j) ^ 2 = a ^ 2 + R := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      refine congrArg (a ^ 2 + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      have hsym : A i₀ j = A j i₀ := by simpa using hA_sym.apply j i₀
      rw [hsym]; simp [r, Finset.ne_of_mem_erase hj]
    have hrows : ∑ i ∈ S, ∑ j : ι, (A i j) ^ 2 = R + ∑ i ∈ S, ∑ j ∈ S, (A i j) ^ 2 := by
      have hsplit : ∀ i ∈ S, ∑ j : ι, (A i j) ^ 2 = (r i) ^ 2 + ∑ j ∈ S, (A i j) ^ 2 := fun i hi ↦
        by rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
           simp [r, Finset.ne_of_mem_erase hi, S]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    rw [hrow0, hrows]; ring
  have hC_frob : frobNorm C ^ 2 =
      (∑ i ∈ S, ∑ j ∈ S, (A i j) ^ 2) - (2 / p) * q_r + R ^ 2 / p ^ 2 := by
    rw [frobNorm_sq, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrow0 : ∑ j : ι, (C i₀ j) ^ 2 = 0 := by simp [hC_i₀]
    have hrows : ∑ i ∈ S, ∑ j : ι, (C i j) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (A i j - r i * r j / p) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hC_j₀ i,
        zero_pow (by norm_num), zero_add]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [hC_SS i hi j hj]
    have hexp : ∑ i ∈ S, ∑ j ∈ S, (A i j - r i * r j / p) ^ 2 =
        (∑ i ∈ S, ∑ j ∈ S, (A i j) ^ 2) - (2 / p) * q_r +
          (∑ i ∈ S, ∑ j ∈ S, (r i) ^ 2 * (r j) ^ 2 / p ^ 2) := by
      have hterm : ∀ i ∈ S, ∀ j ∈ S, (A i j - r i * r j / p) ^ 2 =
          (A i j) ^ 2 - (2 / p) * (A i j * r i * r j) + (r i) ^ 2 * (r j) ^ 2 / p ^ 2 :=
        fun _ _ _ _ ↦ by field_simp [hp_pos.ne']; ring
      dsimp only [q_r]
      simp_rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hterm i hi j hj,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hR2 : ∑ i ∈ S, ∑ j ∈ S, (r i) ^ 2 * (r j) ^ 2 / p ^ 2 = R ^ 2 / p ^ 2 := by
      simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [R]; ring
    rw [hrow0, zero_add, hrows, hexp, hR2]
  have hquad_fn : ∀ t : ℝ, t ^ 2 * (p - lam₀) + 2 * t * R + ((1 - lam₀) * R + q_r) ≥ 0 := by
    intro t
    let v : ι → ℝ := t • e + r
    have hv_norm : v ⬝ᵥ v = t ^ 2 + R := by
      have her : e ⬝ᵥ r = 0 := by simp [e, r]
      have hre : r ⬝ᵥ e = 0 := by rw [dotProduct_comm, her]
      have hrr : r ⬝ᵥ r = R := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hr0 : r i₀ * r i₀ = 0 := by simp [r]
        rw [hr0, zero_add]
        exact Finset.sum_congr rfl fun i _ ↦ (sq (r i)).symm
      simp only [v, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, her, hre, hrr, hee]; ring
    have hvAv : v ⬝ᵥ (A *ᵥ v) = t ^ 2 * a + 2 * t * R + q_r := by
      have hAe_r : r ⬝ᵥ (A *ᵥ e) = R := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : r i₀ * (A *ᵥ e) i₀ = 0 := by simp [r]
        have hS : ∑ i ∈ S, r i * (A *ᵥ e) i = R := Finset.sum_congr rfl fun i hi ↦ by
          have hAi : (A *ᵥ e) i = r i := by
            simp [e, r, Finset.ne_of_mem_erase hi, mulVec, dotProduct, Pi.single_apply]
          rw [hAi, sq]
        rw [h0, zero_add, hS]
      have heAr : e ⬝ᵥ (A *ᵥ r) = R := by
        rw [dotProduct_comm, mulVec_dotProduct_mulVec, hA_sym.eq, hAe_r]
      have hrAr : r ⬝ᵥ (A *ᵥ r) = q_r := by
        simp only [dotProduct, mulVec]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0 : r i₀ * ∑ j, A i₀ j * r j = 0 := by simp [r]
        rw [h0, zero_add]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have h0j : r i * (A i i₀ * r i₀) = 0 := by simp [r]
        rw [h0j, zero_add]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      have heAe : e ⬝ᵥ (A *ᵥ e) = a := by simp [e, a, mulVec_single]
      simp only [v, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, heAe, heAr, hAe_r, hrAr]
      ring
    have hv_B : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ v + v ⬝ᵥ (A *ᵥ v) := by
      rw [hB_eq, add_mulVec, one_mulVec, dotProduct_add]
    have hmin_v := hmin v
    rw [hv_B, hv_norm, hvAv] at hmin_v
    linarith
  have hgap : frobNorm A ^ 2 - frobNorm C ^ 2 ≥ (a + R / p) ^ 2 + 2 * lam₀ * (R / p) := by
    rw [hA_frob, hC_frob]
    by_cases hR0 : R = 0
    · have hr0 : ∀ i ∈ S, r i = 0 := fun i hi ↦ sq_eq_zero_iff.mp
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (r k)) |>.mp hR0 i hi)
      have hqr0 : q_r = 0 :=
        Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hr0 i hi]
      rw [hR0, hqr0]; simp only [zero_div, mul_zero, add_zero, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]; linarith
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      have hp_gt : lam₀ < p := by
        refine lt_of_le_of_ne hp_ge fun heq ↦ ?_
        have hbad := hquad_fn (-((1 - lam₀) * R + q_r + 1) / (2 * R))
        rw [← heq, sub_self, mul_zero, zero_add] at hbad
        have h2R : 2 * R ≠ 0 := by positivity
        field_simp [h2R] at hbad; linarith
      have hpm_pos : 0 < p - lam₀ := sub_pos.mpr hp_gt
      have hmin_t := hquad_fn (-R / (p - lam₀))
      have hsimp : (-R / (p - lam₀)) ^ 2 * (p - lam₀) + 2 * (-R / (p - lam₀)) * R =
          -(R ^ 2 / (p - lam₀)) := by field_simp [hpm_pos.ne']; ring
      rw [hsimp] at hmin_t
      have hqr_bound : R ^ 2 / (p - lam₀) - (1 - lam₀) * R ≤ q_r := by linarith
      have hqr_mul : (2 / p) * (R ^ 2 / (p - lam₀) - (1 - lam₀) * R) ≤ (2 / p) * q_r :=
        mul_le_mul_of_nonneg_left hqr_bound (by positivity)
      have hid : a ^ 2 + 2 * R + (2 / p) * (R ^ 2 / (p - lam₀) - (1 - lam₀) * R) -
          R ^ 2 / p ^ 2 =
          (a + R / p) ^ 2 + 2 * lam₀ * (R / p) + 2 * lam₀ * R ^ 2 / (p ^ 2 * (p - lam₀)) := by
        have hp_eq : p = 1 + a := rfl
        field_simp [hp_pos.ne', hpm_pos.ne']; rw [hp_eq]; ring
      have hextra : 0 ≤ 2 * lam₀ * R ^ 2 / (p ^ 2 * (p - lam₀)) := by positivity
      linarith
  have hscal := scalar_bfgs_contraction_ineq hlam₀_pos hlam₀_le (by linarith : -1 ≤ a)
    (div_nonneg hR_nonneg hp_pos.le)
  have hprod_eq : (1 + a) * (R / p) = R := by
    have hp_eq : p = 1 + a := rfl
    rw [← hp_eq]; field_simp [hp_pos.ne']
  rw [hprod_eq] at hscal
  rw [hAe_dot]
  change frobNorm C ^ 2 ≤ frobNorm A ^ 2 - lam₀ / 4 * (a ^ 2 + R)
  linarith

/-- **Exact-secant Dennis–Moré BFGS Frobenius contraction (squared form)**:
for `B_hat` positive definite with `lam₀ I ⪯ B_hat` (`0 < lam₀ ≤ 1`) and `s_hat ≠ 0`,
`‖bfgsUpdate B_hat s_hat s_hat - 1‖_F^2 ≤ ‖B_hat - 1‖_F^2 -
(lam₀ / 4) ‖(B_hat - 1) s_hat‖^2 / ‖s_hat‖^2`. -/
theorem frobNorm_bfgsUpdate_sub_one_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1)
    (hmin : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B_hat *ᵥ v))
    {s_hat : ι → ℝ} (hs : s_hat ≠ 0) :
    frobNorm (bfgsUpdate B_hat s_hat s_hat - 1) ^ 2 ≤
      frobNorm (B_hat - 1) ^ 2 -
        (lam₀ / 4) * (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) / (s_hat ⬝ᵥ s_hat) := by
  have hss_pos : 0 < s_hat ⬝ᵥ s_hat := dotProduct_self_pos_of_ne hs
  let r : ℝ := Real.sqrt (s_hat ⬝ᵥ s_hat)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hss_pos
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 ((1 / r) • s_hat)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_eq_sqrt_dotProduct]
    have huu : u.ofLp ⬝ᵥ u.ofLp = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      have hr2 : r ^ 2 = s_hat ⬝ᵥ s_hat := Real.sq_sqrt hss_pos.le
      field_simp [hr_pos.ne']; exact hr2.symm
    rw [huu, Real.sqrt_one]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  obtain ⟨Q, hQ_mem, hQu⟩ := exists_unitary_mulVec_eq u e hu_norm he_norm
  have he_ofLp : e.ofLp = Pi.single i₀ (1 : ℝ) := by simp [e]
  have hQQt : Q * Qᵀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff.mp hQ_mem
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.mem_unitaryGroup_iff'.mp hQ_mem
  let B_tilde : Matrix ι ι ℝ := Q * B_hat * Qᵀ
  have hB_tilde_sym : B_tilde.IsSymm := by
    refine IsSymm.ext fun i j ↦ ?_
    simp only [B_tilde, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hsym : B_hat l k = B_hat k l := by simpa using hB.isHermitian.isSymm.apply k l
    rw [hsym]; ring
  have hB_tilde_min : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B_tilde *ᵥ v) := fun v ↦ by
    have hQtv : (Qᵀ *ᵥ v) ⬝ᵥ (Qᵀ *ᵥ v) = v ⬝ᵥ v := by
      rw [mulVec_dotProduct_mulVec, transpose_transpose, mulVec_mulVec, hQQt, one_mulVec]
    have hquad : v ⬝ᵥ (B_tilde *ᵥ v) = (Qᵀ *ᵥ v) ⬝ᵥ (B_hat *ᵥ (Qᵀ *ᵥ v)) := by
      rw [show B_tilde = Q * B_hat * Qᵀ from rfl, ← mulVec_mulVec v (Q * B_hat) Qᵀ,
        ← mulVec_mulVec (Qᵀ *ᵥ v) Q B_hat, mulVec_dotProduct_mulVec, transpose_transpose]
    rw [hquad, ← hQtv]
    exact hmin (Qᵀ *ᵥ v)
  have hsingle :=
    frobNorm_bfgsUpdate_sub_one_sq_le_single hB_tilde_sym hlam₀_pos hlam₀_le hB_tilde_min i₀
  dsimp only at hsingle
  rw [← he_ofLp, ← hQu] at hsingle
  have hf_lhs : frobNorm (bfgsUpdate B_tilde (Q *ᵥ u.ofLp) (Q *ᵥ u.ofLp) - 1) =
      frobNorm (bfgsUpdate B_hat s_hat s_hat - 1) := by
    have h1 : bfgsUpdate B_tilde (Q *ᵥ u.ofLp) (Q *ᵥ u.ofLp) - 1 =
        Q * (bfgsUpdate B_hat u.ofLp u.ofLp - 1) * Qᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt,
        unitary_conj_bfgsUpdate B_hat hQ_mem u.ofLp u.ofLp]
    rw [h1, frobNorm_unitary_conj hQ_mem,
      show u.ofLp = (1 / r) • s_hat from rfl,
      bfgsUpdate_smul_smul B_hat (one_div_ne_zero hr_pos.ne')]
  have hf_norm : frobNorm (B_tilde - 1) = frobNorm (B_hat - 1) := by
    have h1 : B_tilde - 1 = Q * (B_hat - 1) * Qᵀ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt]
    rw [h1, frobNorm_unitary_conj hQ_mem]
  have hf_vec : ((B_tilde - 1) *ᵥ (Q *ᵥ u.ofLp)) ⬝ᵥ ((B_tilde - 1) *ᵥ (Q *ᵥ u.ofLp)) =
      (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) / (s_hat ⬝ᵥ s_hat) := by
    have h1 : (B_tilde - 1) *ᵥ (Q *ᵥ u.ofLp) = Q *ᵥ ((B_hat - 1) *ᵥ u.ofLp) := by
      rw [show B_tilde - 1 = Q * (B_hat - 1) * Qᵀ by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQQt],
        ← mulVec_mulVec (Q *ᵥ u.ofLp) (Q * (B_hat - 1)) Qᵀ, mulVec_mulVec u.ofLp Qᵀ Q, hQtQ,
        one_mulVec, ← mulVec_mulVec]
    rw [h1, mulVec_dotProduct_mulVec, mulVec_mulVec, hQtQ, one_mulVec]
    simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have hr2 : r ^ 2 = s_hat ⬝ᵥ s_hat := Real.sq_sqrt hss_pos.le
    field_simp [hr_pos.ne', hss_pos.ne']; rw [← hr2]; ring
  rw [hf_lhs, hf_norm, hf_vec] at hsingle
  simpa only [mul_div_assoc'] using hsingle

/-- **Exact-secant Dennis–Moré BFGS Frobenius contraction (cosine form)**:
`‖bfgsUpdate B_hat s_hat s_hat - 1‖_F ≤ √(1 - (lam₀ / 4) θ^2) ‖B_hat - 1‖_F`. -/
theorem frobNorm_bfgsUpdate_sub_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {B_hat : Matrix ι ι ℝ} (hB : B_hat.PosDef)
    {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1)
    (hmin : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B_hat *ᵥ v))
    {s_hat : ι → ℝ} (hs : s_hat ≠ 0) :
    let θ : ℝ :=
      if B_hat = 1 then 0
      else Real.sqrt (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) /
        (frobNorm (B_hat - 1) * Real.sqrt (s_hat ⬝ᵥ s_hat))
    frobNorm (bfgsUpdate B_hat s_hat s_hat - 1) ≤
      Real.sqrt (1 - (lam₀ / 4) * θ ^ 2) * frobNorm (B_hat - 1) := by
  intro θ
  by_cases hB1 : B_hat = 1
  · subst hB1
    have hupd1 : bfgsUpdate (1 : Matrix ι ι ℝ) s_hat s_hat = 1 := by
      have hss : s_hat ⬝ᵥ s_hat ≠ 0 := (dotProduct_self_pos_of_ne hs).ne'
      ext i j
      simp only [bfgsUpdate_apply, one_mulVec]
      ring
    simp only [hupd1, sub_self, frobNorm_zero, mul_zero, le_rfl]
  · have hE_ne : B_hat - 1 ≠ 0 := sub_ne_zero.mpr hB1
    have hE_pos : 0 < frobNorm (B_hat - 1) := frobNorm_pos_of_ne hE_ne
    have hss_pos : 0 < s_hat ⬝ᵥ s_hat := dotProduct_self_pos_of_ne hs
    have hθ_eq : θ = Real.sqrt (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) /
        (frobNorm (B_hat - 1) * Real.sqrt (s_hat ⬝ᵥ s_hat)) := by
      dsimp only [θ]; split_ifs; rfl
    have hcs := dotProduct_mulVec_self_le_frobNorm_sq_mul (B_hat - 1) s_hat
    have hθ_sq : θ ^ 2 =
        (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) /
          (frobNorm (B_hat - 1) ^ 2 * (s_hat ⬝ᵥ s_hat)) := by
      rw [hθ_eq, div_pow, mul_pow,
        Real.sq_sqrt (dotProduct_self_nonneg_c ((B_hat - 1) *ᵥ s_hat)), Real.sq_sqrt hss_pos.le]
    have hθ_sq_le : θ ^ 2 ≤ 1 := by
      rw [hθ_sq, div_le_one (mul_pos (sq_pos_of_pos hE_pos) hss_pos)]
      exact hcs
    have hrad_nonneg : 0 ≤ 1 - (lam₀ / 4) * θ ^ 2 := by
      have h1 : (lam₀ / 4) * θ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg θ]
      linarith
    have hsq_id : (Real.sqrt (1 - (lam₀ / 4) * θ ^ 2) * frobNorm (B_hat - 1)) ^ 2 =
        frobNorm (B_hat - 1) ^ 2 -
          (lam₀ / 4) * (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) / (s_hat ⬝ᵥ s_hat) := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg, hθ_sq]
      field_simp [hE_pos.ne', hss_pos.ne']
    have hsq_le := frobNorm_bfgsUpdate_sub_one_sq_le hB hlam₀_pos hlam₀_le hmin hs
    rw [← hsq_id] at hsq_le
    exact (sq_le_sq₀ (frobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (frobNorm_nonneg _))).mp hsq_le

end ExactSecantContraction

/-! ### 4. Secant Perturbation Bound and Mokhtari Lemma 1 -/

section PerturbationAndMokhtari

private lemma frobNorm_add4_le {m n : Type*} [Fintype m] [Fintype n]
    (A B C D : Matrix m n ℝ) :
    frobNorm (A + B + C + D) ≤ frobNorm A + frobNorm B + frobNorm C + frobNorm D := by
  have h1 := frobNorm_add_le (A + B + C) D
  have h2 := frobNorm_add_le (A + B) C
  have h3 := frobNorm_add_le A B
  linarith

private lemma frobNorm_inv_mul_vecMulVec_le {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} {d d_lo : ℝ} (hd_lo : 0 < d_lo) (hd : d_lo ≤ d) :
    frobNorm ((1 / d) • Matrix.vecMulVec a b) ≤
      (Real.sqrt (a ⬝ᵥ a) * Real.sqrt (b ⬝ᵥ b)) / d_lo := by
  have hd_pos : 0 < d := lt_of_lt_of_le hd_lo hd
  rw [frobNorm_smul, frobNorm_vecMulVec, abs_of_pos (one_div_pos.mpr hd_pos),
    one_div, inv_mul_eq_div]
  exact div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) le_rfl hd_lo hd

/-- **Rank-one secant perturbation bound**: if `‖y_hat - s_hat‖ ≤ η ‖s_hat‖` with `0 ≤ η < 1 / 3`
and `s_hat ≠ 0`, then `y_hat ⬝ᵥ s_hat > 0` and
`‖(y_hat ⊗ y_hat)/(y_hat ⬝ᵥ s_hat) - (s_hat ⊗ s_hat)/(s_hat ⬝ᵥ s_hat)‖_F ≤ 5 η`. -/
theorem frobNorm_secantRankOneDiff_le {ι : Type*} [Fintype ι] {s_hat y_hat : ι → ℝ}
    (hs : s_hat ≠ 0) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η < 1 / 3)
    (hpert : Real.sqrt ((y_hat - s_hat) ⬝ᵥ (y_hat - s_hat)) ≤ η * Real.sqrt (s_hat ⬝ᵥ s_hat)) :
    0 < y_hat ⬝ᵥ s_hat ∧
      frobNorm ((1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec y_hat y_hat -
        (1 / (s_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat s_hat) ≤ 5 * η := by
  let e : ι → ℝ := y_hat - s_hat
  have hy_eq : y_hat = s_hat + e := by simp only [e]; abel
  have hss_pos : 0 < s_hat ⬝ᵥ s_hat := dotProduct_self_pos_of_ne hs
  let r : ℝ := Real.sqrt (s_hat ⬝ᵥ s_hat)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hss_pos
  have hr2 : r ^ 2 = s_hat ⬝ᵥ s_hat := Real.sq_sqrt hss_pos.le
  have hr_mul : r * r = s_hat ⬝ᵥ s_hat := by rw [← sq, hr2]
  have he_norm : Real.sqrt (e ⬝ᵥ e) ≤ η * r := hpert
  have hes_abs : |e ⬝ᵥ s_hat| ≤ η * (s_hat ⬝ᵥ s_hat) := by
    calc |e ⬝ᵥ s_hat| ≤ Real.sqrt (e ⬝ᵥ e) * r := abs_dotProduct_le_sqrt e s_hat
      _ ≤ (η * r) * r := mul_le_mul_of_nonneg_right he_norm hr_pos.le
      _ = η * (s_hat ⬝ᵥ s_hat) := by rw [mul_assoc, hr_mul]
  have hys_ge : (1 - η) * (s_hat ⬝ᵥ s_hat) ≤ y_hat ⬝ᵥ s_hat := by
    rw [hy_eq, add_dotProduct]
    linarith [(abs_le.mp hes_abs).1]
  have h1η_pos : 0 < 1 - η := by linarith
  have hden_pos : 0 < (1 - η) * (s_hat ⬝ᵥ s_hat) := mul_pos h1η_pos hss_pos
  have hys_pos : 0 < y_hat ⬝ᵥ s_hat := lt_of_lt_of_le hden_pos hys_ge
  refine ⟨hys_pos, ?_⟩
  let T₁ : Matrix ι ι ℝ :=
    (1 / (y_hat ⬝ᵥ s_hat) - 1 / (s_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat s_hat
  let T₂ : Matrix ι ι ℝ := (1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat e
  let T₃ : Matrix ι ι ℝ := (1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec e s_hat
  let T₄ : Matrix ι ι ℝ := (1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec e e
  have hsplit : (1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec y_hat y_hat -
      (1 / (s_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat s_hat = T₁ + T₂ + T₃ + T₄ := by
    ext i j
    simp only [T₁, T₂, T₃, T₄, hy_eq, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hT₁ : frobNorm T₁ ≤ η / (1 - η) := by
    rw [frobNorm_smul, frobNorm_vecMulVec, hr_mul]
    have hcoeff : 1 / (y_hat ⬝ᵥ s_hat) - 1 / (s_hat ⬝ᵥ s_hat) =
        -(e ⬝ᵥ s_hat) / ((y_hat ⬝ᵥ s_hat) * (s_hat ⬝ᵥ s_hat)) := by
      have hsum : y_hat ⬝ᵥ s_hat = s_hat ⬝ᵥ s_hat + e ⬝ᵥ s_hat := by rw [hy_eq, add_dotProduct]
      field_simp [hys_pos.ne', hss_pos.ne']; rw [hsum]; ring
    rw [hcoeff, abs_div, abs_neg, abs_of_pos (mul_pos hys_pos hss_pos)]
    calc (|e ⬝ᵥ s_hat| / ((y_hat ⬝ᵥ s_hat) * (s_hat ⬝ᵥ s_hat))) * (s_hat ⬝ᵥ s_hat)
        = |e ⬝ᵥ s_hat| / (y_hat ⬝ᵥ s_hat) := by field_simp [hys_pos.ne', hss_pos.ne']
      _ ≤ (η * (s_hat ⬝ᵥ s_hat)) / ((1 - η) * (s_hat ⬝ᵥ s_hat)) :=
          div_le_div₀ (mul_nonneg hη0 hss_pos.le) hes_abs hden_pos hys_ge
      _ = η / (1 - η) := by field_simp [h1η_pos.ne', hss_pos.ne']
  have hT₂ : frobNorm T₂ ≤ η / (1 - η) := by
    refine (frobNorm_inv_mul_vecMulVec_le hden_pos hys_ge).trans ?_
    calc (r * Real.sqrt (e ⬝ᵥ e)) / ((1 - η) * (s_hat ⬝ᵥ s_hat))
        ≤ (r * (η * r)) / ((1 - η) * (s_hat ⬝ᵥ s_hat)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_norm hr_pos.le) hden_pos.le
      _ = η / (1 - η) := by rw [mul_left_comm, hr_mul]; field_simp [h1η_pos.ne', hss_pos.ne']
  have hT₃ : frobNorm T₃ ≤ η / (1 - η) := by
    refine (frobNorm_inv_mul_vecMulVec_le hden_pos hys_ge).trans ?_
    calc (Real.sqrt (e ⬝ᵥ e) * r) / ((1 - η) * (s_hat ⬝ᵥ s_hat))
        ≤ ((η * r) * r) / ((1 - η) * (s_hat ⬝ᵥ s_hat)) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he_norm hr_pos.le) hden_pos.le
      _ = η / (1 - η) := by rw [mul_assoc, hr_mul]; field_simp [h1η_pos.ne', hss_pos.ne']
  have hT₄ : frobNorm T₄ ≤ η ^ 2 / (1 - η) := by
    refine (frobNorm_inv_mul_vecMulVec_le hden_pos hys_ge).trans ?_
    calc (Real.sqrt (e ⬝ᵥ e) * Real.sqrt (e ⬝ᵥ e)) / ((1 - η) * (s_hat ⬝ᵥ s_hat))
        ≤ ((η * r) * (η * r)) / ((1 - η) * (s_hat ⬝ᵥ s_hat)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul he_norm he_norm (Real.sqrt_nonneg _) (mul_nonneg hη0 hr_pos.le))
            hden_pos.le
      _ = η ^ 2 / (1 - η) := by
          rw [show (η * r) * (η * r) = η ^ 2 * (r * r) by ring, hr_mul]
          field_simp [h1η_pos.ne', hss_pos.ne']
  have hsum_le : frobNorm (T₁ + T₂ + T₃ + T₄) ≤ (3 * η + η ^ 2) / (1 - η) := by
    have htri := frobNorm_add4_le T₁ T₂ T₃ T₄
    have h4 : frobNorm T₁ + frobNorm T₂ + frobNorm T₃ + frobNorm T₄ ≤
        η / (1 - η) + η / (1 - η) + η / (1 - η) + η ^ 2 / (1 - η) := by linarith
    linarith [show η / (1 - η) + η / (1 - η) + η / (1 - η) + η ^ 2 / (1 - η) =
      (3 * η + η ^ 2) / (1 - η) by ring]
  have hfive : (3 * η + η ^ 2) / (1 - η) ≤ 5 * η := by rw [div_le_iff₀ h1η_pos]; nlinarith
  rw [hsplit]
  exact hsum_le.trans hfive

/-- **Lipschitz-Hessian Taylor gradient-difference bound**: if `gradF` has derivative
`Matrix.toEuclideanCLM (hessF x)` everywhere and `hessF` is `L₂`-Lipschitz in the Euclidean
operator norm, then `‖gradF z' - gradF z - Matrix.toEuclideanCLM (hessF ω_*) (z' - z)‖ ≤
L₂ * max ‖z' - ω_*‖ ‖z - ω_*‖ * ‖z' - z‖`. -/
theorem norm_grad_sub_hess_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {gradF : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {hessF : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {L₂ : ℝ}
    (hderiv : ∀ x, HasFDerivAt gradF (Matrix.toEuclideanCLM (𝕜 := ℝ) (hessF x)) x)
    (hLip : ∀ x y, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessF x - hessF y)‖ ≤ L₂ * ‖x - y‖)
    (z z' ω_star : EuclideanSpace ℝ ι) :
    ‖gradF z' - gradF z - Matrix.toEuclideanCLM (𝕜 := ℝ) (hessF ω_star) (z' - z)‖ ≤
      L₂ * max ‖z' - ω_star‖ ‖z - ω_star‖ * ‖z' - z‖ := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · have hzz : z' = z := Subsingleton.elim z' z
    simp [hzz]
  · obtain ⟨i₀⟩ := hne
    have hL₂_nonneg : 0 ≤ L₂ := by
      let x₀ : EuclideanSpace ℝ ι := 0
      let y₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
      have h1 : ‖x₀ - y₀‖ = 1 := by simp [x₀, y₀]
      have h0 := hLip x₀ y₀
      rw [h1, mul_one] at h0
      exact (norm_nonneg _).trans h0
    let s : Set (EuclideanSpace ℝ ι) := segment ℝ z z'
    have hs_conv : Convex ℝ s := convex_segment z z'
    have hbound : ∀ x ∈ s,
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (hessF x) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (hessF ω_star)‖ ≤
        L₂ * max ‖z' - ω_star‖ ‖z - ω_star‖ := by
      intro x hx
      rw [← map_sub]
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hx
      have hx_dist : ‖(a • z + b • z') - ω_star‖ ≤ max ‖z' - ω_star‖ ‖z - ω_star‖ := by
        have hid : (a • z + b • z') - ω_star = a • (z - ω_star) + b • (z' - ω_star) := by
          calc (a • z + b • z') - ω_star
              = (a • z + b • z') - (a + b) • ω_star := by rw [hab, one_smul]
            _ = a • (z - ω_star) + b • (z' - ω_star) := by rw [add_smul]; module
        rw [hid]
        calc ‖a • (z - ω_star) + b • (z' - ω_star)‖
            ≤ ‖a • (z - ω_star)‖ + ‖b • (z' - ω_star)‖ := norm_add_le _ _
          _ = a * ‖z - ω_star‖ + b * ‖z' - ω_star‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * max ‖z' - ω_star‖ ‖z - ω_star‖ + b * max ‖z' - ω_star‖ ‖z - ω_star‖ :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
          _ = max ‖z' - ω_star‖ ‖z - ω_star‖ := by rw [← add_mul, hab, one_mul]
      exact (hLip _ ω_star).trans (mul_le_mul_of_nonneg_left hx_dist hL₂_nonneg)
    exact hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x _ ↦ (hderiv x).hasFDerivWithinAt) hbound
      (left_mem_segment ℝ z z') (right_mem_segment ℝ z z')

/-- **Repaired Mokhtari–Eisen–Ribeiro Lemma 1**: under `μ I ⪯ H_*`, `lam₀ H_* ⪯ B`
(`0 < lam₀ ≤ 1`), secant approximation `‖y - H_* s‖ ≤ L₂ σ ‖s‖` (`s = z' - z ≠ 0`,
`σ = max ‖z' - ω_*‖ ‖z - ω_*‖`), and `σ < μ / (3 L₂)`, we have `0 < y ⬝ᵥ s` and
`‖bfgsUpdate B s y - H_*‖_M ≤ √(1 - (lam₀ / 4) θ^2) ‖B - H_*‖_M + (5 L₂ / μ) σ`
for `M = invSqrtMat H_*`. -/
theorem weightedFrobNorm_bfgsUpdate_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_star B : Matrix ι ι ℝ} (hH : H_star.PosDef)
    {μ : ℝ} (hμ : 0 < μ) (hH_lo : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H_star *ᵥ v))
    (hB : B.PosDef)
    {lam₀ : ℝ} (hlam₀_pos : 0 < lam₀) (hlam₀_le : lam₀ ≤ 1)
    (hB_lo : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ (H_star *ᵥ v)) ≤ v ⬝ᵥ (B *ᵥ v))
    {z z' ω_star y : EuclideanSpace ℝ ι}
    (hs : z' - z ≠ 0) {L₂ : ℝ} (hL₂ : 0 < L₂)
    (hy : ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star (z' - z)‖ ≤
      L₂ * max ‖z' - ω_star‖ ‖z - ω_star‖ * ‖z' - z‖)
    (hσ : max ‖z' - ω_star‖ ‖z - ω_star‖ < μ / (3 * L₂)) :
    let s : EuclideanSpace ℝ ι := z' - z
    let σ : ℝ := max ‖z' - ω_star‖ ‖z - ω_star‖
    let θ : ℝ :=
      if B = H_star then 0
      else Real.sqrt (((B - H_star) *ᵥ s.ofLp) ⬝ᵥ (H_star⁻¹ *ᵥ ((B - H_star) *ᵥ s.ofLp))) /
        (weightedFrobNorm (invSqrtMat H_star) (B - H_star) *
          Real.sqrt (s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp)))
    0 < y.ofLp ⬝ᵥ s.ofLp ∧
      weightedFrobNorm (invSqrtMat H_star) (bfgsUpdate B s.ofLp y.ofLp - H_star) ≤
        Real.sqrt (1 - (lam₀ / 4) * θ ^ 2) *
          weightedFrobNorm (invSqrtMat H_star) (B - H_star) + (5 * L₂ / μ) * σ := by
  intro s σ θ
  have hne : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    exact hs (Subsingleton.elim _ _)
  set M : Matrix ι ι ℝ := invSqrtMat H_star
  have hM_sym : M.IsSymm := isSymm_invSqrtMat H_star
  have hM_pd : M.PosDef := posDef_invSqrtMat hH
  have hM_det : M.det ≠ 0 := hM_pd.det_pos.ne'
  have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
  have hMH : M * H_star * M = 1 := invSqrtMat_mul_H_mul_invSqrtMat hH
  have hMinv_sym : M⁻¹.IsSymm := by rw [IsSymm, transpose_nonsing_inv, hM_sym.eq]
  set B_hat : Matrix ι ι ℝ := M * B * M
  set s_hat : ι → ℝ := M⁻¹ *ᵥ s.ofLp
  set y_hat : ι → ℝ := M *ᵥ y.ofLp
  have hs_ofLp_ne : s.ofLp ≠ 0 := fun h0 ↦ hs (WithLp.ofLp_injective 2 h0)
  have hs_hat_ne : s_hat ≠ 0 := by
    intro h0
    have hmul : M *ᵥ (M⁻¹ *ᵥ s.ofLp) = 0 := by
      rw [show M⁻¹ *ᵥ s.ofLp = s_hat from rfl, h0, mulVec_zero]
    rw [mulVec_mulVec, mul_nonsing_inv M hM_unit, one_mulVec] at hmul
    exact hs_ofLp_ne hmul
  have hB_hat_pd : B_hat.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (IsSymm.ext fun i j ↦ ?_)) fun v hv ↦ ?_
    · simp only [B_hat, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      have hB_sym : B l k = B k l := by simpa using hB.isHermitian.isSymm.apply k l
      rw [hM_sym.apply i l, hB_sym, hM_sym.apply k j]; ring
    · rw [star_trivial, show B_hat = M * B * M from rfl, quad_symm_mul M B hM_sym v]
      refine quad_pos_c hB fun h0 ↦ hv ?_
      have h1 : M⁻¹ *ᵥ (M *ᵥ v) = 0 := by rw [h0, mulVec_zero]
      rwa [mulVec_mulVec, nonsing_inv_mul M hM_unit, one_mulVec] at h1
  have hB_hat_min : ∀ v : ι → ℝ, lam₀ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B_hat *ᵥ v) := fun v ↦ by
    have hMv_quad : (M *ᵥ v) ⬝ᵥ (H_star *ᵥ (M *ᵥ v)) = v ⬝ᵥ v := by
      rw [← quad_symm_mul M H_star hM_sym v, hMH, one_mulVec]
    rw [← hMv_quad, show B_hat = M * B * M from rfl, quad_symm_mul M B hM_sym v]
    exact hB_lo (M *ᵥ v)
  have hy_hat_sub : y_hat - s_hat = M *ᵥ (y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star s).ofLp := by
    have hMinv_eq : M⁻¹ = M * H_star := by
      calc M⁻¹ = 1 * M⁻¹ := (Matrix.one_mul _).symm
        _ = (M * H_star * M) * M⁻¹ := by rw [hMH]
        _ = M * H_star * (M * M⁻¹) := by simp only [Matrix.mul_assoc]
        _ = M * H_star := by rw [mul_nonsing_inv M hM_unit, Matrix.mul_one]
    simp only [y_hat, s_hat, hMinv_eq, mulVec_mulVec, WithLp.ofLp_sub, Matrix.ofLp_toEuclideanCLM,
      mulVec_sub]
  have hs_hat_sq : s_hat ⬝ᵥ s_hat = s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp) := by
    rw [show s_hat = M⁻¹ *ᵥ s.ofLp from rfl, mulVec_dotProduct_mulVec, hMinv_sym.eq,
      mulVec_mulVec, inv_invSqrtMat_mul_self hH]
  have hsqrt_s_hat : Real.sqrt μ * ‖s‖ ≤ Real.sqrt (s_hat ⬝ᵥ s_hat) := by
    rw [norm_eq_sqrt_dotProduct, ← Real.sqrt_mul hμ.le, hs_hat_sq]
    exact Real.sqrt_le_sqrt (hH_lo s.ofLp)
  have hM_op : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ ≤ Real.sqrt (1 / μ) := by
    have hsq := norm_toEuclideanCLM_invSqrtMat_sq_le hH hμ hH_lo
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans_eq (Real.sq_sqrt (one_div_nonneg.mpr hμ.le)).symm)
  let η : ℝ := (L₂ / μ) * σ
  have hσ_nonneg : 0 ≤ σ := le_trans (norm_nonneg _) (le_max_left _ _)
  have hη_nonneg : 0 ≤ η := mul_nonneg (div_nonneg hL₂.le hμ.le) hσ_nonneg
  have hη_lt : η < 1 / 3 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hμ]
    calc L₂ * σ < L₂ * (μ / (3 * L₂)) := mul_lt_mul_of_pos_left hσ hL₂
      _ = (1 / 3) * μ := by field_simp [hL₂.ne']
  have hpert : Real.sqrt ((y_hat - s_hat) ⬝ᵥ (y_hat - s_hat)) ≤ η * Real.sqrt (s_hat ⬝ᵥ s_hat) := by
    have hlhs_eq : Real.sqrt ((y_hat - s_hat) ⬝ᵥ (y_hat - s_hat)) =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star s)‖ := by
      rw [norm_eq_sqrt_dotProduct, Matrix.ofLp_toEuclideanCLM, hy_hat_sub]
    rw [hlhs_eq]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M (y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star s)‖
        ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ *
            ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star s‖ :=
          (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm _
      _ ≤ Real.sqrt (1 / μ) * (L₂ * σ * ‖s‖) :=
          mul_le_mul hM_op hy (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = (L₂ / μ * σ) * (Real.sqrt μ * ‖s‖) := by
          have hsqrt_id : Real.sqrt (1 / μ) = 1 / Real.sqrt μ := by
            rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
          rw [hsqrt_id]
          field_simp [(Real.sqrt_pos.mpr hμ).ne']; rw [Real.sq_sqrt hμ.le]; ring
      _ ≤ η * Real.sqrt (s_hat ⬝ᵥ s_hat) := mul_le_mul_of_nonneg_left hsqrt_s_hat hη_nonneg
  obtain ⟨hys_hat_pos, hpert_norm⟩ := frobNorm_secantRankOneDiff_le hs_hat_ne hη_nonneg hη_lt hpert
  have hys_eq : y_hat ⬝ᵥ s_hat = y.ofLp ⬝ᵥ s.ofLp := by
    rw [show y_hat = M *ᵥ y.ofLp from rfl, show s_hat = M⁻¹ *ᵥ s.ofLp from rfl,
      mulVec_dotProduct_mulVec, hM_sym.eq, mulVec_mulVec, mul_nonsing_inv M hM_unit, one_mulVec]
  rw [hys_eq] at hys_hat_pos
  refine ⟨hys_hat_pos, ?_⟩
  have hconj_sub : M * (bfgsUpdate B s.ofLp y.ofLp - H_star) * M =
      (bfgsUpdate B_hat s_hat s_hat - 1) +
        ((1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec y_hat y_hat -
          (1 / (s_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat s_hat) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, symm_conj_bfgsUpdate hM_sym hM_det s.ofLp y.ofLp, hMH]
    ext i j
    simp only [bfgsUpdate_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  have htri : weightedFrobNorm M (bfgsUpdate B s.ofLp y.ofLp - H_star) ≤
      frobNorm (bfgsUpdate B_hat s_hat s_hat - 1) +
        frobNorm ((1 / (y_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec y_hat y_hat -
          (1 / (s_hat ⬝ᵥ s_hat)) • Matrix.vecMulVec s_hat s_hat) := by
    rw [weightedFrobNorm_def, hconj_sub]; exact frobNorm_add_le _ _
  have hB_hat_eq_iff : B_hat = 1 ↔ B = H_star := by
    refine ⟨fun h1 ↦ ?_, fun hBH ↦ by rw [show B_hat = M * B * M from rfl, hBH, hMH]⟩
    calc B = M⁻¹ * (M * B * M) * M⁻¹ := by
          rw [← Matrix.mul_assoc M⁻¹ (M * B) M, ← Matrix.mul_assoc M⁻¹ M B,
            nonsing_inv_mul M hM_unit, Matrix.one_mul, Matrix.mul_assoc B M M⁻¹,
            mul_nonsing_inv M hM_unit, Matrix.mul_one]
      _ = M⁻¹ * 1 * M⁻¹ := by rw [show M * B * M = B_hat from rfl, h1]
      _ = H_star := by rw [Matrix.mul_one, inv_invSqrtMat_mul_self hH]
  have hnum_eq : ((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat) =
      ((B - H_star) *ᵥ s.ofLp) ⬝ᵥ (H_star⁻¹ *ᵥ ((B - H_star) *ᵥ s.ofLp)) := by
    have hvec : (B_hat - 1) *ᵥ s_hat = M *ᵥ ((B - H_star) *ᵥ s.ofLp) := by
      have hBm1 : B_hat - 1 = M * (B - H_star) * M := by rw [Matrix.mul_sub, Matrix.sub_mul, hMH]
      rw [hBm1, ← mulVec_mulVec s_hat (M * (B - H_star)) M,
        show s_hat = M⁻¹ *ᵥ s.ofLp from rfl, mulVec_mulVec s.ofLp M M⁻¹,
        mul_nonsing_inv M hM_unit, one_mulVec, ← mulVec_mulVec]
    have hMM : M * M = H_star⁻¹ := invSqrtMat_mul_self hH
    rw [hvec, mulVec_dotProduct_mulVec, hM_sym.eq, mulVec_mulVec, hMM]
  have hden_eq : frobNorm (B_hat - 1) = weightedFrobNorm M (B - H_star) := by
    rw [weightedFrobNorm_def, Matrix.mul_sub, Matrix.sub_mul, hMH]
  have hθ_match : θ =
      (if B_hat = 1 then 0
        else Real.sqrt (((B_hat - 1) *ᵥ s_hat) ⬝ᵥ ((B_hat - 1) *ᵥ s_hat)) /
          (frobNorm (B_hat - 1) * Real.sqrt (s_hat ⬝ᵥ s_hat))) := by
    simp only [θ, hB_hat_eq_iff, hnum_eq, hden_eq, hs_hat_sq, show invSqrtMat H_star = M from rfl]
  have hcontr := frobNorm_bfgsUpdate_sub_one_le hB_hat_pd hlam₀_pos hlam₀_le hB_hat_min hs_hat_ne
  rw [← hθ_match, hden_eq] at hcontr
  have h5η : 5 * η = (5 * L₂ / μ) * σ := by dsimp only [η]; ring
  linarith [hpert_norm, hcontr, htri]

/-- **Corollary of Mokhtari Lemma 1 under weighted Frobenius ball `< 1`**: if
`weightedFrobNorm (invSqrtMat H_*) (B - H_*) ≤ δ < 1` and `B.IsSymm`, then `lam₀ = 1 - δ`
applies automatically. -/
theorem weightedFrobNorm_bfgsUpdate_sub_le_of_weightedFrobNorm_lt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H_star B : Matrix ι ι ℝ} (hH : H_star.PosDef) (hB_sym : B.IsSymm)
    {μ : ℝ} (hμ : 0 < μ) (hH_lo : ∀ v : ι → ℝ, μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (H_star *ᵥ v))
    {δ : ℝ} (hδ : weightedFrobNorm (invSqrtMat H_star) (B - H_star) ≤ δ) (hδ1 : δ < 1)
    {z z' ω_star y : EuclideanSpace ℝ ι}
    (hs : z' - z ≠ 0) {L₂ : ℝ} (hL₂ : 0 < L₂)
    (hy : ‖y - Matrix.toEuclideanCLM (𝕜 := ℝ) H_star (z' - z)‖ ≤
      L₂ * max ‖z' - ω_star‖ ‖z - ω_star‖ * ‖z' - z‖)
    (hσ : max ‖z' - ω_star‖ ‖z - ω_star‖ < μ / (3 * L₂)) :
    let s : EuclideanSpace ℝ ι := z' - z
    let σ : ℝ := max ‖z' - ω_star‖ ‖z - ω_star‖
    let θ : ℝ :=
      if B = H_star then 0
      else Real.sqrt (((B - H_star) *ᵥ s.ofLp) ⬝ᵥ (H_star⁻¹ *ᵥ ((B - H_star) *ᵥ s.ofLp))) /
        (weightedFrobNorm (invSqrtMat H_star) (B - H_star) *
          Real.sqrt (s.ofLp ⬝ᵥ (H_star *ᵥ s.ofLp)))
    0 < y.ofLp ⬝ᵥ s.ofLp ∧
      weightedFrobNorm (invSqrtMat H_star) (bfgsUpdate B s.ofLp y.ofLp - H_star) ≤
        Real.sqrt (1 - ((1 - δ) / 4) * θ ^ 2) *
          weightedFrobNorm (invSqrtMat H_star) (B - H_star) + (5 * L₂ / μ) * σ := by
  obtain ⟨hB_pd, hB_lo⟩ := posDef_of_weightedFrobNorm_sub_lt_one hH hB_sym hδ hδ1
  exact weightedFrobNorm_bfgsUpdate_sub_le hH hμ hH_lo hB_pd (sub_pos.mpr hδ1)
    (sub_le_self 1 ((weightedFrobNorm_nonneg _ _).trans hδ)) hB_lo hs hL₂ hy hσ

end PerturbationAndMokhtari

/-! ### 5. Concrete `Fin 2` Witnesses -/

section ConcreteWitnesses

private lemma finTwo_symm_posDef {a b : ℝ} (hsum : 0 < a + b) (hdiff : 0 < a - b) :
    (Matrix.of ![![a, b], ![b, a]]).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (IsSymm.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl))
    fun v hv ↦ ?_
  rw [star_trivial]
  have hpos_sum : 0 < (v 0) ^ 2 + (v 1) ^ 2 := by
    by_contra hle; push Not at hle
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  have hq : v ⬝ᵥ (Matrix.of ![![a, b], ![b, a]] *ᵥ v) =
      ((a + b) * (v 0 + v 1) ^ 2 + (a - b) * (v 0 - v 1) ^ 2) / 2 := by
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  rw [hq]
  have hid : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * ((v 0) ^ 2 + (v 1) ^ 2) := by ring
  rcases eq_or_lt_of_le (sq_nonneg (v 0 + v 1)) with hs0 | hs_pos
  · have hd0 : 0 < (v 0 - v 1) ^ 2 := by linarith
    nlinarith [mul_pos hdiff hd0]
  · nlinarith [mul_pos hsum hs_pos, mul_nonneg hdiff.le (sq_nonneg (v 0 - v 1))]

/-- Positive non-diagonal contraction witness in `Fin 2`: with non-diagonal positive definite
`H_* = ![![5/2, -3/2], ![-3/2, 5/2]]`, `invSqrtMat H_* = ![![3/4, 1/4], ![1/4, 3/4]]`,
non-diagonal positive definite `B = ![![17/8, -7/8], ![-7/8, 17/8]]`, `s = ![3/4, 1/4]`, and
perturbed non-exact secant `y = ![3/2, -3/8] ≠ H_* *ᵥ s`, we have `0 < y ⬝ᵥ s` and strict
contraction `weightedFrobNorm (invSqrtMat H_*) (bfgsUpdate B s y - H_*) <
weightedFrobNorm (invSqrtMat H_*) (B - H_*)`. -/
theorem exists_finTwo_weightedFrobNorm_contraction_witness :
    let H_star : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5 / 2, -3 / 2], ![-3 / 2, 5 / 2]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![17 / 8, -7 / 8], ![-7 / 8, 17 / 8]]
    let s : Fin 2 → ℝ := ![3 / 4, 1 / 4]
    let y : Fin 2 → ℝ := ![3 / 2, -3 / 8]
    H_star 0 1 ≠ 0 ∧ B 0 1 ≠ 0 ∧ H_star.PosDef ∧ B.PosDef ∧
      invSqrtMat H_star = M ∧ y ≠ H_star *ᵥ s ∧ 0 < y ⬝ᵥ s ∧
      weightedFrobNorm (invSqrtMat H_star) (bfgsUpdate B s y - H_star) <
        weightedFrobNorm (invSqrtMat H_star) (B - H_star) := by
  intro H_star M B s y
  have hH_pd : H_star.PosDef := finTwo_symm_posDef (by norm_num) (by norm_num)
  have hB_pd : B.PosDef := finTwo_symm_posDef (by norm_num) (by norm_num)
  have hM_pd : M.PosDef := finTwo_symm_posDef (by norm_num) (by norm_num)
  have hMM : H_star * (M * M) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [H_star, M, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hinvSqrt : invSqrtMat H_star = M := by
    open scoped MatrixOrder in
    rw [invSqrtMat_def, Matrix.inv_eq_right_inv hMM]
    have hMM_nn : (0 : Matrix (Fin 2) (Fin 2) ℝ) ≤ M * M := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, hM_pd.isHermitian.isSymm.eq] using
        (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
    exact (CFC.sqrt_eq_iff (M * M) M hMM_nn hM_pd.posSemidef.nonneg).mpr rfl
  have hy_ne : y ≠ H_star *ᵥ s := fun h0 ↦ by
    have h1 := congr_fun h0 1
    norm_num [y, H_star, s, mulVec, dotProduct, Fin.sum_univ_two] at h1
  have hlt : weightedFrobNorm (invSqrtMat H_star) (bfgsUpdate B s y - H_star) <
      weightedFrobNorm (invSqrtMat H_star) (B - H_star) := by
    rw [hinvSqrt, weightedFrobNorm_def, weightedFrobNorm_def, frobNorm_def, frobNorm_def]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hsBs : s ⬝ᵥ (B *ᵥ s) = 1 := by norm_num [s, B, dotProduct, mulVec, Fin.sum_univ_two]
    have hys_val : y ⬝ᵥ s = 33 / 32 := by norm_num [y, s, dotProduct, Fin.sum_univ_two]
    have hBs0 : (B *ᵥ s) 0 = 11 / 8 := by norm_num [B, s, mulVec, dotProduct, Fin.sum_univ_two]
    have hBs1 : (B *ᵥ s) 1 = -1 / 8 := by norm_num [B, s, mulVec, dotProduct, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, Matrix.mul_apply, Matrix.sub_apply, bfgsUpdate_apply,
      hsBs, hys_val, hBs0, hBs1]
    norm_num [M, B, H_star, y]
  exact ⟨by norm_num [H_star], by norm_num [B], hH_pd, hB_pd, hinvSqrt, hy_ne,
    by norm_num [y, s, dotProduct, Fin.sum_univ_two], hlt⟩

/-- **Spectral lower-bound sharpness witness**: for `0 < ε < 1 / 4`,
`B ε = ![![1 / 2, √(1 / 4 - ε)], ![√(1 / 4 - ε), 1 / 2]]` and `s = ![1, 0]` satisfy
`B ε.PosDef`, `frobNorm (B ε - 1) = √(1 - 2 ε)`, `θ^2 = 1 / 2`, and
`frobNorm (bfgsUpdate (B ε) s s - 1) = 1 - 2 ε`. -/
theorem finTwo_bfgsUpdate_spectral_sharpness_witness {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    let r : ℝ := Real.sqrt (1 / 4 - ε)
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, r], ![r, 1 / 2]]
    let s : Fin 2 → ℝ := ![1, 0]
    let θ : ℝ :=
      if B = 1 then 0
      else Real.sqrt (((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s)) /
        (frobNorm (B - 1) * Real.sqrt (s ⬝ᵥ s))
    B.PosDef ∧ s ≠ 0 ∧ frobNorm (B - 1) = Real.sqrt (1 - 2 * ε) ∧ θ ^ 2 = 1 / 2 ∧
      frobNorm (bfgsUpdate B s s - 1) = 1 - 2 * ε := by
  intro r B s θ
  have hr2 : r ^ 2 = 1 / 4 - ε := Real.sq_sqrt (by linarith)
  have hr_lt : r < 1 / 2 := by nlinarith [Real.sqrt_nonneg (1 / 4 - ε)]
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hB_pd : B.PosDef := finTwo_symm_posDef (by linarith) (by linarith)
  have hs_ne : s ≠ 0 := fun h0 ↦ by have h := congr_fun h0 0; simp [s] at h
  have hB00 : B 0 0 = 1 / 2 := rfl
  have hB01 : B 0 1 = r := rfl
  have hB10 : B 1 0 = r := rfl
  have hB11 : B 1 1 = 1 / 2 := rfl
  have hB_frob : frobNorm (B - 1) = Real.sqrt (1 - 2 * ε) := by
    rw [frobNorm_def]; congr 1
    simp only [Fin.sum_univ_two, Matrix.sub_apply, hB00, hB01, hB10, hB11,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0)]
    linarith [hr2]
  have hB_ne1 : B ≠ 1 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 0) 0; norm_num [hB00] at h00
  have hss : s ⬝ᵥ s = 1 := by simp [s, dotProduct, Fin.sum_univ_two]
  have hθ_sq : θ ^ 2 = 1 / 2 := by
    have hBe_sq : ((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s) = 1 / 2 - ε := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.sub_apply, hB00, hB10,
        Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        s, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
      linarith [hr2]
    have hE_sq : frobNorm (B - 1) ^ 2 = 1 - 2 * ε := by rw [hB_frob, Real.sq_sqrt (by linarith)]
    have hθ_eq : θ = Real.sqrt (((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s)) /
        (frobNorm (B - 1) * Real.sqrt (s ⬝ᵥ s)) := by
      dsimp only [θ]; split_ifs with h
      · exact (hB_ne1 h).elim
      · rfl
    rw [hθ_eq, div_pow, mul_pow, Real.sq_sqrt (by linarith), hBe_sq, hE_sq, hss,
      Real.sq_sqrt zero_le_one]
    have h12ε : 1 - 2 * ε ≠ 0 := by linarith
    field_simp [h12ε]
  have hupd_frob : frobNorm (bfgsUpdate B s s - 1) = 1 - 2 * ε := by
    have hsBs : s ⬝ᵥ (B *ᵥ s) = 1 / 2 := by
      simp [s, dotProduct, mulVec, Fin.sum_univ_two, hB00, hB10]
    have hBs0 : (B *ᵥ s) 0 = 1 / 2 := by simp [s, mulVec, dotProduct, Fin.sum_univ_two, hB00]
    have hBs1 : (B *ᵥ s) 1 = r := by simp [s, mulVec, dotProduct, Fin.sum_univ_two, hB10]
    rw [frobNorm_def]
    have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ((bfgsUpdate B s s - 1) i j) ^ 2 = (1 - 2 * ε) ^ 2 := by
      simp only [Fin.sum_univ_two, Matrix.sub_apply, bfgsUpdate_apply, hsBs, hss, hBs0, hBs1,
        hB00, hB01, hB10, hB11, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        s, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsub : r * r = 1 / 4 - ε := by rw [← sq, hr2]
      calc (1 / 2 - 1 / (1 / 2) * (1 / 2 * (1 / 2)) + 1 / 1 * (1 * 1) - 1) ^ 2 +
              (r - 1 / (1 / 2) * (1 / 2 * r) + 1 / 1 * (1 * 0) - 0) ^ 2 +
            ((r - 1 / (1 / 2) * (r * (1 / 2)) + 1 / 1 * (0 * 1) - 0) ^ 2 +
              (1 / 2 - 1 / (1 / 2) * (r * r) + 1 / 1 * (0 * 0) - 1) ^ 2)
          = (1 / 2 - 2 * (1 / 4 - ε) - 1) ^ 2 := by rw [hsub]; ring
        _ = (1 - 2 * ε) ^ 2 := by ring
    rw [hsum, Real.sqrt_sq (by linarith)]
  exact ⟨hB_pd, hs_ne, hB_frob, hθ_sq, hupd_frob⟩

/-- **Refutation of any spectral-bound-free contraction rate `α > 0`**: for every `α > 0`, there
exist `B : Matrix (Fin 2) (Fin 2) ℝ` (`B.PosDef`) and `s ≠ 0` such that
`√(1 - α θ^2) ‖B - 1‖_F < ‖bfgsUpdate B s s - 1‖_F`. -/
theorem exists_finTwo_bfgsUpdate_spectral_sharpness_refutation {α : ℝ} (hα : 0 < α) :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (s : Fin 2 → ℝ),
      B.PosDef ∧ s ≠ 0 ∧
        let θ : ℝ :=
          if B = 1 then 0
          else Real.sqrt (((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s)) /
            (frobNorm (B - 1) * Real.sqrt (s ⬝ᵥ s))
        Real.sqrt (1 - α * θ ^ 2) * frobNorm (B - 1) < frobNorm (bfgsUpdate B s s - 1) := by
  let ε : ℝ := min (1 / 8) (α / 8)
  have hε0 : 0 < ε := lt_min (by norm_num) (by linarith)
  have hε1 : ε < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_α : ε ≤ α / 8 := min_le_right _ _
  let r : ℝ := Real.sqrt (1 / 4 - ε)
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, r], ![r, 1 / 2]]
  let s : Fin 2 → ℝ := ![1, 0]
  obtain ⟨hB_pd, hs_ne, hB_frob, hθ_sq, hupd_frob⟩ :=
    finTwo_bfgsUpdate_spectral_sharpness_witness hε0 hε1
  refine ⟨B, s, hB_pd, hs_ne, ?_⟩
  change Real.sqrt (1 - α * _) * frobNorm (B - 1) < frobNorm (bfgsUpdate B s s - 1)
  have hθ' : (if B = 1 then 0
      else Real.sqrt (((B - 1) *ᵥ s) ⬝ᵥ ((B - 1) *ᵥ s)) /
        (frobNorm (B - 1) * Real.sqrt (s ⬝ᵥ s))) ^ 2 = 1 / 2 := hθ_sq
  rw [hθ', hB_frob, hupd_frob]
  have h12ε_pos : 0 < 1 - 2 * ε := by linarith
  by_cases hα2 : 1 - α * (1 / 2) ≤ 0
  · rw [Real.sqrt_eq_zero'.mpr hα2, zero_mul]; exact h12ε_pos
  · push Not at hα2
    have hsqrt_lt : Real.sqrt (1 - α * (1 / 2)) < Real.sqrt (1 - 2 * ε) :=
      Real.sqrt_lt_sqrt hα2.le (by linarith)
    calc Real.sqrt (1 - α * (1 / 2)) * Real.sqrt (1 - 2 * ε)
        < Real.sqrt (1 - 2 * ε) * Real.sqrt (1 - 2 * ε) :=
          mul_lt_mul_of_pos_right hsqrt_lt (Real.sqrt_pos.mpr h12ε_pos)
      _ = 1 - 2 * ε := Real.mul_self_sqrt h12ε_pos.le

end ConcreteWitnesses

end Optimization
