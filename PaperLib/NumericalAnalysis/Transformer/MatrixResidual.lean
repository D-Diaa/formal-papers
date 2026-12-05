module

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.Matrix.FrobeniusOperatorNorm
public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.SpecialFunctions.Softmax

/-!
# Matrix-Column Residual Transformers, Diamond-Free Frobenius Bounds, and Softmax Lipschitzity

Formalizes diamond-free matrix Frobenius and vector Euclidean norms, entrywise matrix activations
(including ReLU), column-wise softmax and its `1`-Lipschitz regularity on `EuclideanSpace`,
column-broadcast vector bias matrices, Euclidean norm clipping, and matrix-column residual
Transformer blocks (`ResidualAttnHead`, `ResidualMultiHeadAttn`, `ResidualFFNLayer`,
`ResidualTransformerBlock`, `RawMatrixTransformer`, and `MatrixTransformer`).

## Main declarations

* Diamond-free norms: `NeuralNetwork.vecL2Norm`, `NeuralNetwork.matFrobNorm`,
  `NeuralNetwork.matFrobNorm_eq_norm`, `NeuralNetwork.matFrobNorm_mul_le`,
  `NeuralNetwork.matFrobNorm_mul_le_opNorm_left`, `NeuralNetwork.matFrobNorm_mul_le_opNorm_right`,
  `NeuralNetwork.matFrobNorm_sq_eq_sum_row`, `NeuralNetwork.matFrobNorm_sq_eq_sum_col`,
  `NeuralNetwork.abs_apply_le_matFrobNorm`.
* Matrix activations & column softmax: `NeuralNetwork.matrixEntryMap`,
  `NeuralNetwork.matrixRelu`, `NeuralNetwork.matFrobNorm_matrixRelu_sub_le`,
  `NeuralNetwork.matFrobNorm_matrixRelu_le`, `NeuralNetwork.matrixColSoftmax`,
  `NeuralNetwork.lipschitzWith_one_softmax`, `NeuralNetwork.matFrobNorm_matrixColSoftmax_sub_le`,
  `NeuralNetwork.matFrobNorm_matrixColSoftmax_le`, `NeuralNetwork.softmaxJacobianMatrix`,
  `NeuralNetwork.matFrobNorm_softmaxJacobianMatrix_sq_le`.
* Broadcast bias & clipping: `NeuralNetwork.replicateColVec`,
  `NeuralNetwork.matFrobNorm_replicateColVec`, `NeuralNetwork.clipEuclideanNorm`,
  `NeuralNetwork.norm_clipEuclideanNorm_le`,
  `NeuralNetwork.norm_clipEuclideanNorm_sub_le_of_norm_le`,
  `NeuralNetwork.lipschitzWith_one_clipEuclideanNorm`.
* Residual Transformer architectures: `NeuralNetwork.ResidualAttnHead`,
  `NeuralNetwork.ResidualMultiHeadAttn`, `NeuralNetwork.ResidualFFNLayer`,
  `NeuralNetwork.ResidualTransformerBlock`, `NeuralNetwork.RawMatrixTransformer`,
  `NeuralNetwork.MatrixTransformer`, `NeuralNetwork.IsInRawTransformerClass`,
  `NeuralNetwork.RawTransformerClass`.
* Witnesses: `NeuralNetwork.matrixTransformer_witness`,
  `NeuralNetwork.softmax_fin3_uniform_witness`.
-/

public section

noncomputable section

open scoped BigOperators Matrix NNReal RealInnerProductSpace

namespace NeuralNetwork

/-! ### 1. Diamond-Free Vector L2 and Matrix Frobenius Norms -/

section Norms

/-- Explicit Euclidean $\ell^2$ norm `‖WithLp.toLp 2 v‖` on finite real vectors `n → ℝ`. -/
def vecL2Norm {n : Type*} [Fintype n] (v : n → ℝ) : ℝ := ‖WithLp.toLp 2 v‖

lemma vecL2Norm_def {n : Type*} [Fintype n] (v : n → ℝ) :
    vecL2Norm v = ‖WithLp.toLp 2 v‖ := by rfl

@[simp, grind =]
lemma vecL2Norm_apply {n : Type*} [Fintype n] (v : n → ℝ) :
    vecL2Norm v = ‖WithLp.toLp 2 v‖ := by rfl

/-- Nonnegativity of `vecL2Norm`. -/
theorem vecL2Norm_nonneg {n : Type*} [Fintype n] (v : n → ℝ) : 0 ≤ vecL2Norm v := by
  rw [vecL2Norm_def]; exact norm_nonneg _

/-- Explicit diamond-free Frobenius norm `Real.sqrt (∑ i, ∑ j, A i j ^ 2)` on `Matrix m n ℝ`. -/
def matFrobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2)

lemma matFrobNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A = Real.sqrt (∑ i : m, ∑ j : n, A i j ^ 2) := by rfl

/-- The Frobenius norm `matFrobNorm A` is always nonnegative. -/
theorem matFrobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ matFrobNorm A := Real.sqrt_nonneg _

/-- Squared Frobenius norm identity `matFrobNorm A ^ 2 = ∑ i, ∑ j, A i j ^ 2`. -/
theorem matFrobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [matFrobNorm_def, Real.sq_sqrt]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem matFrobNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    matFrobNorm (0 : Matrix m n ℝ) = 0 := by simp [matFrobNorm_def]

/-- `matFrobNorm A = 0` if and only if `A = 0`. -/
theorem matFrobNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A = 0 ↔ A = 0 := by
  rw [← sq_eq_zero_iff (a := matFrobNorm A), matFrobNorm_sq]
  constructor
  · intro h
    have hi : ∀ i : m, ∑ j : n, A i j ^ 2 = 0 := fun i ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h i (Finset.mem_univ i)
    ext i j
    exact sq_eq_zero_iff.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hi i) j (Finset.mem_univ j)
  · rintro rfl; simp

@[simp, grind =]
theorem matFrobNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm (-A) = matFrobNorm A := by simp [matFrobNorm_def]

@[simp, grind =]
theorem matFrobNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℝ) (A : Matrix m n ℝ) :
    matFrobNorm (c • A) = |c| * matFrobNorm A := by
  rw [matFrobNorm_def, matFrobNorm_def]
  have hsum : (∑ i : m, ∑ j : n, (c • A) i j ^ 2) = c ^ 2 * ∑ i : m, ∑ j : n, A i j ^ 2 := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

@[simp, grind =]
theorem matFrobNorm_transpose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm Aᵀ = matFrobNorm A := by
  rw [matFrobNorm_def, matFrobNorm_def, Finset.sum_comm]
  simp only [Matrix.transpose_apply]

/-- Frobenius norm of the identity matrix equals `Real.sqrt (Fintype.card m)`. -/
theorem matFrobNorm_one {m : Type*} [Fintype m] [DecidableEq m] :
    matFrobNorm (1 : Matrix m m ℝ) = Real.sqrt (Fintype.card m) := by
  rw [matFrobNorm_def]
  congr 1
  calc ∑ i : m, ∑ j : m, (1 : Matrix m m ℝ) i j ^ 2
      = ∑ i : m, (1 : ℝ) := Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply]
    _ = (Fintype.card m : ℝ) := by simp

/-- Submultiplicativity: `matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B`. -/
theorem matFrobNorm_mul_le {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix k n ℝ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * matFrobNorm B := by
  rw [← sq_le_sq₀ (matFrobNorm_nonneg _) (mul_nonneg (matFrobNorm_nonneg _) (matFrobNorm_nonneg _)),
    mul_pow, matFrobNorm_sq, matFrobNorm_sq, matFrobNorm_sq]
  have hB : ∑ j : n, ∑ r : k, B r j ^ 2 = ∑ r : k, ∑ j : n, B r j ^ 2 := Finset.sum_comm
  calc ∑ i : m, ∑ j : n, (A * B) i j ^ 2
      = ∑ i : m, ∑ j : n, (∑ r : k, A i r * B r j) ^ 2 := by simp only [Matrix.mul_apply]
    _ ≤ ∑ i : m, ∑ j : n, (∑ r : k, A i r ^ 2) * (∑ r : k, B r j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r ↦ A i r) (fun r ↦ B r j)
    _ = (∑ i : m, ∑ r : k, A i r ^ 2) * (∑ r : k, ∑ j : n, B r j ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← hB, Finset.mul_sum]

end Norms

section FrobeniusBridge

attribute [local instance] Matrix.frobeniusNormedAddCommGroup

/-- Under `Matrix.frobeniusNormedAddCommGroup`, `matFrobNorm A = ‖A‖`. -/
theorem matFrobNorm_eq_norm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A = ‖A‖ := by
  rw [matFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [sq_abs]

/-- Triangle inequality for `matFrobNorm`. -/
theorem matFrobNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobNorm (A + B) ≤ matFrobNorm A + matFrobNorm B := by
  simpa only [matFrobNorm_eq_norm] using norm_add_le A B

/-- Subtraction triangle inequality for `matFrobNorm`. -/
theorem matFrobNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobNorm (A - B) ≤ matFrobNorm A + matFrobNorm B := by
  simpa only [matFrobNorm_eq_norm] using norm_sub_le A B

/-- Symmetry of `matFrobNorm (A - B)`. -/
theorem matFrobNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    matFrobNorm (A - B) = matFrobNorm (B - A) := by
  simpa only [matFrobNorm_eq_norm] using norm_sub_rev A B

/-- Finite-sum triangle inequality for `matFrobNorm`. -/
theorem matFrobNorm_sum_le {ι m n : Type*} [Fintype m] [Fintype n]
    (s : Finset ι) (f : ι → Matrix m n ℝ) :
    matFrobNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, matFrobNorm (f k) := by
  simpa only [matFrobNorm_eq_norm] using norm_sum_le s f

/-- Squared `matFrobNorm` decomposed as the sum of squared Euclidean row norms. -/
theorem matFrobNorm_sq_eq_sum_row {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = ∑ i : m, ‖WithLp.toLp 2 (A i)‖ ^ 2 := by
  simpa only [matFrobNorm_eq_norm] using Matrix.frobenius_norm_sq_eq_sum_row A

/-- Squared `matFrobNorm` decomposed as the sum of squared Euclidean column norms. -/
theorem matFrobNorm_sq_eq_sum_col {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm A ^ 2 = ∑ j : n, ‖WithLp.toLp 2 (fun i : m ↦ A i j)‖ ^ 2 := by
  simpa only [matFrobNorm_eq_norm] using Matrix.frobenius_norm_sq_eq_sum_col A

/-- Every entry of `A` has absolute value bounded by `matFrobNorm A`. -/
theorem abs_apply_le_matFrobNorm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ matFrobNorm A := by
  simpa only [matFrobNorm_eq_norm, Real.norm_eq_abs] using Matrix.norm_apply_le_frobenius_norm A i j

/-- Left Euclidean operator-norm bound on `matFrobNorm (A * B)`. -/
theorem matFrobNorm_mul_le_opNorm_left {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) :
    matFrobNorm (A * B) ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * matFrobNorm B := by
  simpa only [matFrobNorm_eq_norm] using Matrix.frobenius_norm_mul_le_opNorm_mul_frobenius A B

/-- Right Euclidean operator-norm bound on `matFrobNorm (A * B)`. -/
theorem matFrobNorm_mul_le_opNorm_right {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n n ℝ) :
    matFrobNorm (A * B) ≤ matFrobNorm A * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
  simpa only [matFrobNorm_eq_norm] using Matrix.frobenius_norm_mul_le_frobenius_mul_opNorm A B

end FrobeniusBridge

/-! ### 2. Entrywise Matrix Activations and Column-Wise Softmax -/

section MatrixActivations

/-- Entrywise application of a scalar map `σ : ℝ → ℝ` to a real matrix `A : Matrix m n ℝ`. -/
def matrixEntryMap {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ σ (A i j)

lemma matrixEntryMap_def {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) :
    matrixEntryMap σ A = Matrix.of fun i j ↦ σ (A i j) := by rfl

@[simp, grind =]
lemma matrixEntryMap_apply {m n : Type*} (σ : ℝ → ℝ) (A : Matrix m n ℝ) (i : m) (j : n) :
    matrixEntryMap σ A i j = σ (A i j) := by rfl

/-- If `σ` is `K`-Lipschitz on `ℝ`, then `matrixEntryMap σ` is `K`-Lipschitz in `matFrobNorm`. -/
theorem matFrobNorm_matrixEntryMap_sub_le {m n : Type*} [Fintype m] [Fintype n]
    {σ : ℝ → ℝ} {K : ℝ≥0} (hσ : LipschitzWith K σ) (A B : Matrix m n ℝ) :
    matFrobNorm (matrixEntryMap σ A - matrixEntryMap σ B) ≤ (K : ℝ) * matFrobNorm (A - B) := by
  rw [← sq_le_sq₀ (matFrobNorm_nonneg _) (mul_nonneg K.coe_nonneg (matFrobNorm_nonneg _)),
    mul_pow, matFrobNorm_sq, matFrobNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : |σ (A i j) - σ (B i j)| ≤ (K : ℝ) * |A i j - B i j| := by
    simpa [Real.dist_eq] using hσ.dist_le_mul (A i j) (B i j)
  have hsq : (σ (A i j) - σ (B i j)) ^ 2 ≤ ((K : ℝ) * |A i j - B i j|) ^ 2 := by
    rw [← sq_abs (σ (A i j) - σ (B i j))]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  simpa [matrixEntryMap_apply, mul_pow, sq_abs] using hsq

/-- Entrywise ReLU activation on real matrices. -/
def matrixRelu {m n : Type*} (A : Matrix m n ℝ) : Matrix m n ℝ := matrixEntryMap Real.relu A

lemma matrixRelu_def {m n : Type*} (A : Matrix m n ℝ) :
    matrixRelu A = matrixEntryMap Real.relu A := by rfl

@[simp, grind =]
lemma matrixRelu_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) :
    matrixRelu A i j = Real.relu (A i j) := by rfl

@[simp, grind =]
theorem matrixRelu_zero {m n : Type*} : matrixRelu (0 : Matrix m n ℝ) = 0 := by ext i j; simp

/-- `matrixRelu` is `1`-Lipschitz in `matFrobNorm`. -/
theorem matFrobNorm_matrixRelu_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) :
    matFrobNorm (matrixRelu A - matrixRelu B) ≤ matFrobNorm (A - B) := by
  simpa [matrixRelu_def] using matFrobNorm_matrixEntryMap_sub_le Real.lipschitzWith_relu A B

/-- `matrixRelu` is norm-nonincreasing in `matFrobNorm`. -/
theorem matFrobNorm_matrixRelu_le {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    matFrobNorm (matrixRelu A) ≤ matFrobNorm A := by
  simpa [matrixRelu_zero] using matFrobNorm_matrixRelu_sub_le A 0

/-- Column-wise softmax on `Matrix (Fin m) (Fin n) ℝ`, normalizing each column over `Fin m`. -/
def matrixColSoftmax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ PaperLib.InformationTheory.softmax (fun r ↦ A r j) i

lemma matrixColSoftmax_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixColSoftmax A =
      Matrix.of fun i j ↦ PaperLib.InformationTheory.softmax (fun r ↦ A r j) i := by rfl

@[simp, grind =]
lemma matrixColSoftmax_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    matrixColSoftmax A i j = PaperLib.InformationTheory.softmax (fun r ↦ A r j) i := by rfl

/-- Every entry of `matrixColSoftmax A` is nonnegative. -/
theorem matrixColSoftmax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : 0 ≤ matrixColSoftmax A i j := by
  rw [matrixColSoftmax_apply]; exact PaperLib.InformationTheory.softmax_nonneg _ i

/-- Every entry of `matrixColSoftmax A` is at most `1`. -/
theorem matrixColSoftmax_le_one {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : matrixColSoftmax A i j ≤ 1 := by
  rw [matrixColSoftmax_apply]; exact PaperLib.InformationTheory.softmax_le_one _ i

/-- Each column of `matrixColSoftmax A` sums to `1` when `0 < m`. -/
theorem sum_matrixColSoftmax_col {m n : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : ∑ i : Fin m, matrixColSoftmax A i j = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  simp only [matrixColSoftmax_apply]
  exact PaperLib.InformationTheory.sum_softmax _

/-- `PaperLib.InformationTheory.softmax` is `1`-Lipschitz on `EuclideanSpace ℝ ι`. -/
theorem lipschitzWith_one_softmax_type {ι : Type*} [Fintype ι] :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (PaperLib.InformationTheory.softmax x.ofLp)) := by
  have hsm :
      (fun x : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 (PaperLib.InformationTheory.softmax x.ofLp)) =
      fun x : EuclideanSpace ℝ ι ↦
        WithLp.toLp 2 ((Finset.univ : Finset ι).softmax x.ofLp) := by
    ext x i; simp [PaperLib.InformationTheory.softmax_apply, Finset.softmax_apply]
  rw [hsm]; exact Finset.lipschitzWith_softmax_euclidean

/-- `PaperLib.InformationTheory.softmax` is `1`-Lipschitz on `EuclideanSpace ℝ (Fin m)`. -/
theorem lipschitzWith_one_softmax {m : ℕ} :
    LipschitzWith 1
      (fun x : EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (PaperLib.InformationTheory.softmax x.ofLp)) :=
  lipschitzWith_one_softmax_type

/-- Column-wise softmax is `1`-Lipschitz in `matFrobNorm`. -/
theorem matFrobNorm_matrixColSoftmax_sub_le {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm (matrixColSoftmax A - matrixColSoftmax B) ≤ matFrobNorm (A - B) := by
  rw [← sq_le_sq₀ (matFrobNorm_nonneg _) (matFrobNorm_nonneg _),
    matFrobNorm_sq_eq_sum_col, matFrobNorm_sq_eq_sum_col]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let colA : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ A i j)
  let colB : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ B i j)
  have hcol :
      WithLp.toLp 2 (fun i : Fin m ↦ (matrixColSoftmax A - matrixColSoftmax B) i j) =
        WithLp.toLp 2 (PaperLib.InformationTheory.softmax colA.ofLp) -
          WithLp.toLp 2 (PaperLib.InformationTheory.softmax colB.ofLp) := by
    ext i; simp [matrixColSoftmax_apply, colA, colB]
  have hdiff : WithLp.toLp 2 (fun i : Fin m ↦ (A - B) i j) = colA - colB := by
    ext i; simp [colA, colB]
  rw [hcol, hdiff]
  have hlip := lipschitzWith_one_softmax.dist_le_mul colA colB
  simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hlip
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

/-- Frobenius norm bound `matFrobNorm (matrixColSoftmax A) ≤ Real.sqrt n`. -/
theorem matFrobNorm_matrixColSoftmax_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm (matrixColSoftmax A) ≤ Real.sqrt n := by
  rw [← sq_le_sq₀ (matFrobNorm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg n),
    matFrobNorm_sq, Finset.sum_comm]
  calc ∑ j : Fin n, ∑ i : Fin m, matrixColSoftmax A i j ^ 2
      ≤ ∑ j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          by_cases hm : 0 < m
          · calc ∑ i : Fin m, matrixColSoftmax A i j ^ 2
                ≤ ∑ i : Fin m, matrixColSoftmax A i j := Finset.sum_le_sum fun i _ ↦ by
                    have h0 := matrixColSoftmax_nonneg A i j
                    have h1 := matrixColSoftmax_le_one A i j
                    nlinarith
              _ = 1 := sum_matrixColSoftmax_col hm A j
          · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm; subst hm0; simp
    _ = n := by simp

/-- Explicit Jacobian matrix `diag(p) - p pᵀ` of softmax at probability vector `p : Fin m → ℝ`. -/
def softmaxJacobianMatrix {m : ℕ} (p : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (if i = j then p i else 0) - p i * p j

lemma softmaxJacobianMatrix_def {m : ℕ} (p : Fin m → ℝ) :
    softmaxJacobianMatrix p = Matrix.of fun i j ↦ (if i = j then p i else 0) - p i * p j := by
  rfl

@[simp, grind =]
lemma softmaxJacobianMatrix_apply {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) :
    softmaxJacobianMatrix p i j = (if i = j then p i else 0) - p i * p j := by rfl

/-- Coordinatewise action of `softmaxJacobianMatrix p` on `h` equals
`p i * (h i - ∑ j, p j * h j)`. -/
theorem softmaxJacobianMatrix_mulVec_apply {m : ℕ} (p h : Fin m → ℝ) (i : Fin m) :
    (softmaxJacobianMatrix p *ᵥ h) i = p i * (h i - ∑ j : Fin m, p j * h j) := by
  rw [Matrix.mulVec_apply_eq_sum]
  simp only [softmaxJacobianMatrix_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    mul_assoc, ← Finset.mul_sum, mul_sub]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Squared Frobenius norm of `softmaxJacobianMatrix p` is at most `1 / 4` on the simplex. -/
theorem matFrobNorm_softmaxJacobianMatrix_sq_le {m : ℕ} {p : Fin m → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i : Fin m, p i = 1) :
    matFrobNorm (softmaxJacobianMatrix p) ^ 2 ≤ 1 / 4 := by
  rw [matFrobNorm_sq]
  have hrow : ∀ i : Fin m, ∑ j : Fin m, softmaxJacobianMatrix p i j ^ 2 =
      p i ^ 2 * (1 - 2 * p i + ∑ j : Fin m, p j ^ 2) := fun i ↦ by
    have hsplit : ∀ j : Fin m, softmaxJacobianMatrix p i j ^ 2 =
        (if i = j then p i ^ 2 - 2 * p i ^ 3 else 0) + p i ^ 2 * p j ^ 2 := fun j ↦ by
      rw [softmaxJacobianMatrix_apply]; by_cases hij : i = j <;> simp [hij] <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Finset.mul_sum]
    ring
  have hsum : ∑ i : Fin m, ∑ j : Fin m, softmaxJacobianMatrix p i j ^ 2 =
      ∑ i : Fin m, p i ^ 2 - 2 * ∑ i : Fin m, p i ^ 3 + (∑ i : Fin m, p i ^ 2) ^ 2 := by
    simp_rw [hrow]
    have hterm : ∀ i : Fin m, p i ^ 2 * (1 - 2 * p i + ∑ j : Fin m, p j ^ 2) =
        p i ^ 2 - 2 * p i ^ 3 + p i ^ 2 * (∑ j : Fin m, p j ^ 2) := fun i ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, sq]
  have hcs : (∑ i : Fin m, p i ^ 2) ^ 2 ≤ ∑ i : Fin m, p i ^ 3 := by
    have hdiff : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, p i * p j * (p i - p j) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
        mul_nonneg (mul_nonneg (hp0 i) (hp0 j)) (sq_nonneg _)
    have hswap : ∑ i : Fin m, ∑ j : Fin m, p j * p i ^ 3 =
        (∑ j : Fin m, p j) * (∑ i : Fin m, p i ^ 3) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have hexp : ∀ i j : Fin m, p i * p j * (p i - p j) ^ 2 =
        p j * p i ^ 3 - 2 * (p i ^ 2 * p j ^ 2) + p i * p j ^ 3 := fun i j ↦ by ring
    have hid : ∑ i : Fin m, ∑ j : Fin m, p i * p j * (p i - p j) ^ 2 =
        2 * ((∑ j : Fin m, p j) * (∑ i : Fin m, p i ^ 3) - (∑ i : Fin m, p i ^ 2) ^ 2) := by
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hswap,
        ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    rw [hid, hp1, one_mul] at hdiff; linarith
  have hbound : ∑ i : Fin m, p i ^ 2 - ∑ i : Fin m, p i ^ 3 ≤ 1 / 4 := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ i : Fin m, (p i ^ 2 - p i ^ 3)
        ≤ ∑ i : Fin m, (1 / 4 : ℝ) * p i := Finset.sum_le_sum fun i _ ↦ by
            nlinarith [hp0 i, sq_nonneg (p i - 1 / 2)]
      _ = 1 / 4 := by rw [← Finset.mul_sum, hp1, mul_one]
  linarith

end MatrixActivations

/-! ### 3. Column-Broadcast Bias Matrix and Euclidean Norm Clipping -/

section BiasAndClipping

/-- Replicates a vector `b : Fin D → ℝ` across all `N` columns as a `Matrix (Fin D) (Fin N) ℝ`. -/
def replicateColVec {D N : ℕ} (b : Fin D → ℝ) : Matrix (Fin D) (Fin N) ℝ :=
  Matrix.of fun i _ ↦ b i

lemma replicateColVec_def {D N : ℕ} (b : Fin D → ℝ) :
    replicateColVec (N := N) b = Matrix.of fun i _ ↦ b i := by rfl

@[simp, grind =]
lemma replicateColVec_apply {D N : ℕ} (b : Fin D → ℝ) (i : Fin D) (j : Fin N) :
    replicateColVec (N := N) b i j = b i := by rfl

@[simp, grind =]
theorem replicateColVec_zero {D N : ℕ} : replicateColVec (D := D) (N := N) 0 = 0 := by
  ext i j; simp

/-- Frobenius norm of `replicateColVec b` equals `Real.sqrt N * ‖WithLp.toLp 2 b‖`. -/
theorem matFrobNorm_replicateColVec {D N : ℕ} (b : Fin D → ℝ) :
    matFrobNorm (replicateColVec (N := N) b) = Real.sqrt N * ‖WithLp.toLp 2 b‖ := by
  rw [← sq_eq_sq₀ (matFrobNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    matFrobNorm_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N), EuclideanSpace.norm_sq_eq]
  simp only [replicateColVec_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  rw [← Finset.mul_sum, mul_comm]

/-- Frobenius norm of `replicateColVec b` in terms of `vecL2Norm b`. -/
theorem matFrobNorm_replicateColVec_eq {D N : ℕ} (b : Fin D → ℝ) :
    matFrobNorm (replicateColVec (N := N) b) = Real.sqrt N * vecL2Norm b :=
  matFrobNorm_replicateColVec b

/-- Euclidean norm clipping onto the closed ball of radius `R` around the origin. -/
def clipEuclideanNorm {κ : Type*} [Fintype κ] (R : ℝ) (x : EuclideanSpace ℝ κ) :
    EuclideanSpace ℝ κ :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma clipEuclideanNorm_def {κ : Type*} [Fintype κ] (R : ℝ) (x : EuclideanSpace ℝ κ) :
    clipEuclideanNorm R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

/-- When `‖x‖ ≤ R`, `clipEuclideanNorm R x = x`. -/
theorem clipEuclideanNorm_eq_self {κ : Type*} [Fintype κ] {R : ℝ}
    {x : EuclideanSpace ℝ κ} (hx : ‖x‖ ≤ R) : clipEuclideanNorm R x = x := by
  simp only [clipEuclideanNorm_def, hx, ite_true]

/-- When `R < ‖x‖`, `clipEuclideanNorm R x = (R / ‖x‖) • x`. -/
theorem clipEuclideanNorm_eq_smul {κ : Type*} [Fintype κ] {R : ℝ}
    {x : EuclideanSpace ℝ κ} (hx : R < ‖x‖) : clipEuclideanNorm R x = (R / ‖x‖) • x := by
  simp only [clipEuclideanNorm_def, not_le.mpr hx, ite_false]

@[simp, grind =]
theorem clipEuclideanNorm_zero {κ : Type*} [Fintype κ] {R : ℝ} (hR : 0 ≤ R) :
    clipEuclideanNorm R (0 : EuclideanSpace ℝ κ) = 0 :=
  clipEuclideanNorm_eq_self (by simpa using hR)

/-- Clipped vectors have Euclidean norm at most `R` whenever `0 ≤ R`. -/
theorem norm_clipEuclideanNorm_le {κ : Type*} [Fintype κ] {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ κ) : ‖clipEuclideanNorm R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · rwa [clipEuclideanNorm_eq_self hx]
  · have hxgt : R < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hxgt
    rw [clipEuclideanNorm_eq_smul hxgt, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hxpos.le), div_mul_cancel₀ _ hxpos.ne']

/-- Projection-nonexpansiveness toward any `y` with `‖y‖ ≤ R`:
`‖clipEuclideanNorm R x - y‖ ≤ ‖x - y‖`. -/
theorem norm_clipEuclideanNorm_sub_le_of_norm_le {κ : Type*} [Fintype κ] {R : ℝ}
    {y : EuclideanSpace ℝ κ} (hy : ‖y‖ ≤ R) (x : EuclideanSpace ℝ κ) :
    ‖clipEuclideanNorm R x - y‖ ≤ ‖x - y‖ := by
  have hR : 0 ≤ R := (norm_nonneg y).trans hy
  by_cases hx : ‖x‖ ≤ R
  · rw [clipEuclideanNorm_eq_self hx]
  · have hxgt : R < ‖x‖ := lt_of_not_ge hx
    have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hxgt
    rw [clipEuclideanNorm_eq_smul hxgt, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hxpos.le), div_mul_cancel₀ _ hxpos.ne', real_inner_smul_left]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * R :=
      (real_inner_le_norm x y).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg x))
    have hineq : (1 - R / ‖x‖) * ⟪x, y⟫ ≤ (‖x‖ - R) * R :=
      (mul_le_mul_of_nonneg_left hcs (sub_nonneg.mpr ((div_le_one hxpos).mpr hxgt.le))).trans_eq
        (by field_simp [hxpos.ne'])
    nlinarith [sq_nonneg (‖x‖ - R)]

/-- `clipEuclideanNorm R` is `1`-Lipschitz whenever `0 ≤ R`. -/
theorem lipschitzWith_one_clipEuclideanNorm {κ : Type*} [Fintype κ] {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (clipEuclideanNorm (κ := κ) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  by_cases hx : ‖x‖ ≤ R
  · rw [clipEuclideanNorm_eq_self hx, norm_sub_rev]
    simpa only [norm_sub_rev] using norm_clipEuclideanNorm_sub_le_of_norm_le hx y
  · by_cases hy : ‖y‖ ≤ R
    · rw [clipEuclideanNorm_eq_self hy]; exact norm_clipEuclideanNorm_sub_le_of_norm_le hy x
    · have hxgt : R < ‖x‖ := lt_of_not_ge hx
      have hygt : R < ‖y‖ := lt_of_not_ge hy
      have hxpos : 0 < ‖x‖ := lt_of_le_of_lt hR hxgt
      have hypos : 0 < ‖y‖ := lt_of_le_of_lt hR hygt
      rw [clipEuclideanNorm_eq_smul hxgt, clipEuclideanNorm_eq_smul hygt,
        ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hR hxpos.le), abs_of_nonneg (div_nonneg hR hypos.le),
        div_mul_cancel₀ _ hxpos.ne', div_mul_cancel₀ _ hypos.ne',
        real_inner_smul_left, real_inner_smul_right]
      have hratio : 0 ≤ 1 - (R / ‖x‖) * (R / ‖y‖) := sub_nonneg.mpr <|
        (mul_le_mul ((div_le_one hxpos).mpr hxgt.le) ((div_le_one hypos).mpr hygt.le)
          (div_nonneg hR hypos.le) zero_le_one).trans_eq (one_mul 1)
      have hineq : (1 - (R / ‖x‖) * (R / ‖y‖)) * ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ - R ^ 2 :=
        (mul_le_mul_of_nonneg_left (real_inner_le_norm x y) hratio).trans_eq
          (by field_simp [hxpos.ne', hypos.ne'])
      nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

end BiasAndClipping

/-! ### 4. Matrix-Column Residual Transformer Blocks and Architecture Classes -/

section ResidualBlocks

private lemma sum_embed_lt_eq {M : Type*} [AddCommMonoid M] {D d : ℕ} (h : d ≤ D)
    (f : Fin d → M) :
    (∑ i : Fin D, if hi : i.val < d then f ⟨i.val, hi⟩ else 0) = ∑ i : Fin d, f i := by
  let e : Fin d ↪ Fin D := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  have hsub : Finset.univ.map e ⊆ Finset.univ := Finset.subset_univ _
  have hvanish : ∀ i ∈ (Finset.univ : Finset (Fin D)), i ∉ Finset.univ.map e →
      (if hi : i.val < d then f ⟨i.val, hi⟩ else 0) = 0 := fun i _ hi ↦ by
    have hge : ¬ i.val < d := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, rfl⟩)
    simp [hge]
  rw [← Finset.sum_subset hsub hvanish, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [e]

/-- Single matrix-column self-attention head with `D × D` query, key, and value matrices. -/
@[ext]
structure ResidualAttnHead (D : ℕ) where
  /-- Query projection matrix `Q ∈ ℝ^{D × D}`. -/
  query : Matrix (Fin D) (Fin D) ℝ
  /-- Key projection matrix `K ∈ ℝ^{D × D}`. -/
  key : Matrix (Fin D) (Fin D) ℝ
  /-- Value projection matrix `V ∈ ℝ^{D × D}`. -/
  value : Matrix (Fin D) (Fin D) ℝ

namespace ResidualAttnHead

/-- Zero attention head with all parameter matrices equal to `0`. -/
def zero (D : ℕ) : ResidualAttnHead D := ⟨0, 0, 0⟩

@[simp, grind =] lemma zero_query (D : ℕ) : (zero D).query = 0 := by rfl

@[simp, grind =] lemma zero_key (D : ℕ) : (zero D).key = 0 := by rfl

@[simp, grind =] lemma zero_value (D : ℕ) : (zero D).value = 0 := by rfl

/-- Evaluation of a single attention head on `Y : Matrix (Fin D) (Fin N) ℝ`:
`H.value * Y * σ ((H.query * Y)ᵀ * (H.key * Y))`. -/
def eval {D : ℕ} (H : ResidualAttnHead D) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : Matrix (Fin D) (Fin N) ℝ :=
  H.value * Y * σ ((H.query * Y)ᵀ * (H.key * Y))

lemma eval_def {D : ℕ} (H : ResidualAttnHead D) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    H.eval σ Y = H.value * Y * σ ((H.query * Y)ᵀ * (H.key * Y)) := by rfl

@[simp, grind =]
theorem eval_zero {D N : ℕ} (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (zero D).eval σ Y = 0 := by simp [eval_def]

/-- Frobenius parameter-norm bound `B` on the query, key, and value matrices of a head. -/
def HasParamBound {D : ℕ} (H : ResidualAttnHead D) (B : ℝ) : Prop :=
  matFrobNorm H.query ≤ B ∧ matFrobNorm H.key ≤ B ∧ matFrobNorm H.value ≤ B

lemma hasParamBound_def {D : ℕ} (H : ResidualAttnHead D) (B : ℝ) :
    H.HasParamBound B =
      (matFrobNorm H.query ≤ B ∧ matFrobNorm H.key ≤ B ∧ matFrobNorm H.value ≤ B) := by rfl

@[simp, grind =]
lemma hasParamBound_iff {D : ℕ} (H : ResidualAttnHead D) (B : ℝ) :
    H.HasParamBound B ↔
      matFrobNorm H.query ≤ B ∧ matFrobNorm H.key ≤ B ∧ matFrobNorm H.value ≤ B := by
  exact Iff.rfl

/-- The zero head satisfies `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_zero {D : ℕ} {B : ℝ} (hB : 0 ≤ B) : (zero D).HasParamBound B := by
  simp [hasParamBound_iff, hB]

/-- Monotonicity of `ResidualAttnHead.HasParamBound` in `B`. -/
theorem hasParamBound_mono {D : ℕ} {H : ResidualAttnHead D} {B₁ B₂ : ℝ}
    (hH : H.HasParamBound B₁) (hB : B₁ ≤ B₂) : H.HasParamBound B₂ := by
  rw [hasParamBound_iff] at hH ⊢
  exact ⟨hH.1.trans hB, hH.2.1.trans hB, hH.2.2.trans hB⟩

/-- Frobenius norm bound for a single attention head under `matrixColSoftmax`. -/
theorem matFrobNorm_eval_matrixColSoftmax_le {D N : ℕ} {H : ResidualAttnHead D} {B : ℝ}
    (hH : H.HasParamBound B) (Y : Matrix (Fin D) (Fin N) ℝ) :
    matFrobNorm (H.eval matrixColSoftmax Y) ≤ B * matFrobNorm Y * Real.sqrt N := by
  rw [eval_def]; rw [hasParamBound_iff] at hH
  have hvy : matFrobNorm (H.value * Y) ≤ B * matFrobNorm Y :=
    (matFrobNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hH.2.2 (matFrobNorm_nonneg _))
  exact (matFrobNorm_mul_le _ _).trans (mul_le_mul hvy (matFrobNorm_matrixColSoftmax_le _)
    (matFrobNorm_nonneg _)
    (mul_nonneg ((matFrobNorm_nonneg _).trans hH.2.2) (matFrobNorm_nonneg _)))

end ResidualAttnHead

/-- Multi-head self-attention layer with residual skip connection:
`A.eval σ Y = Y + ∑ m : Fin M, (A.heads m).eval σ Y`. -/
@[ext]
structure ResidualMultiHeadAttn (D M : ℕ) where
  /-- Family of `M` self-attention heads. -/
  heads : Fin M → ResidualAttnHead D

namespace ResidualMultiHeadAttn

/-- Zero multi-head attention layer whose every head is `ResidualAttnHead.zero D`. -/
def zero (D M : ℕ) : ResidualMultiHeadAttn D M := ⟨fun _ ↦ ResidualAttnHead.zero D⟩

@[simp, grind =]
lemma zero_heads (D M : ℕ) (m : Fin M) : (zero D M).heads m = ResidualAttnHead.zero D := by rfl

/-- Evaluation of a residual multi-head attention layer on `Y : Matrix (Fin D) (Fin N) ℝ`. -/
def eval {D M : ℕ} (A : ResidualMultiHeadAttn D M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : Matrix (Fin D) (Fin N) ℝ :=
  Y + ∑ m : Fin M, (A.heads m).eval σ Y

lemma eval_def {D M : ℕ} (A : ResidualMultiHeadAttn D M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    A.eval σ Y = Y + ∑ m : Fin M, (A.heads m).eval σ Y := by rfl

@[simp, grind =]
theorem eval_zero {D M N : ℕ} (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (zero D M).eval σ Y = Y := by simp [eval_def]

@[simp, grind =]
theorem eval_zero_heads {D N : ℕ} (A : ResidualMultiHeadAttn D 0)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : A.eval σ Y = Y := by simp [eval_def]

/-- Uniform parameter-norm bound `B` across all `M` heads. -/
def HasParamBound {D M : ℕ} (A : ResidualMultiHeadAttn D M) (B : ℝ) : Prop :=
  ∀ m : Fin M, (A.heads m).HasParamBound B

lemma hasParamBound_def {D M : ℕ} (A : ResidualMultiHeadAttn D M) (B : ℝ) :
    A.HasParamBound B = ∀ m : Fin M, (A.heads m).HasParamBound B := by rfl

@[simp, grind =]
lemma hasParamBound_iff {D M : ℕ} (A : ResidualMultiHeadAttn D M) (B : ℝ) :
    A.HasParamBound B ↔ ∀ m : Fin M, (A.heads m).HasParamBound B := by exact Iff.rfl

/-- The zero multi-head attention layer satisfies `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_zero {D M : ℕ} {B : ℝ} (hB : 0 ≤ B) : (zero D M).HasParamBound B :=
  fun _ ↦ ResidualAttnHead.hasParamBound_zero hB

/-- Monotonicity of `ResidualMultiHeadAttn.HasParamBound` in `B`. -/
theorem hasParamBound_mono {D M : ℕ} {A : ResidualMultiHeadAttn D M} {B₁ B₂ : ℝ}
    (hA : A.HasParamBound B₁) (hB : B₁ ≤ B₂) : A.HasParamBound B₂ := by
  rw [hasParamBound_iff] at hA ⊢
  exact fun m ↦ ResidualAttnHead.hasParamBound_mono (hA m) hB

/-- Zero-pads an `M'`-head attention layer to `M` heads whenever `M' ≤ M`. -/
def padHeads {D M' M : ℕ} (_h : M' ≤ M) (A : ResidualMultiHeadAttn D M') :
    ResidualMultiHeadAttn D M where
  heads m := if hm : m.val < M' then A.heads ⟨m.val, hm⟩ else ResidualAttnHead.zero D

lemma padHeads_def {D M' M : ℕ} (h : M' ≤ M) (A : ResidualMultiHeadAttn D M') :
    A.padHeads h =
      ⟨fun m ↦ if hm : m.val < M' then A.heads ⟨m.val, hm⟩ else ResidualAttnHead.zero D⟩ := by
  rfl

@[simp, grind =]
lemma padHeads_heads {D M' M : ℕ} (h : M' ≤ M) (A : ResidualMultiHeadAttn D M') (m : Fin M) :
    (A.padHeads h).heads m =
      if hm : m.val < M' then A.heads ⟨m.val, hm⟩ else ResidualAttnHead.zero D := by rfl

/-- Padding with zero heads leaves evaluation invariant. -/
theorem eval_padHeads {D M' M N : ℕ} (h : M' ≤ M) (A : ResidualMultiHeadAttn D M')
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (A.padHeads h).eval σ Y = A.eval σ Y := by
  rw [eval_def, eval_def]
  congr 1
  have hterm : ∀ m : Fin M, ((A.padHeads h).heads m).eval σ Y =
      if hm : m.val < M' then (A.heads ⟨m.val, hm⟩).eval σ Y else 0 := fun m ↦ by
    rw [padHeads_heads]; split_ifs <;> simp
  simp_rw [hterm]
  exact sum_embed_lt_eq h fun m ↦ (A.heads m).eval σ Y

/-- Padding with zero heads preserves `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_padHeads {D M' M : ℕ} (h : M' ≤ M) {A : ResidualMultiHeadAttn D M'}
    {B : ℝ} (hB : 0 ≤ B) (hA : A.HasParamBound B) : (A.padHeads h).HasParamBound B := by
  rw [hasParamBound_iff] at hA ⊢
  intro m; rw [padHeads_heads]; split_ifs with hm
  · exact hA ⟨m.val, hm⟩
  · exact ResidualAttnHead.hasParamBound_zero hB

/-- Frobenius norm bound for residual multi-head attention under `matrixColSoftmax`. -/
theorem matFrobNorm_eval_matrixColSoftmax_le {D M N : ℕ} {A : ResidualMultiHeadAttn D M} {B : ℝ}
    (hA : A.HasParamBound B) (Y : Matrix (Fin D) (Fin N) ℝ) :
    matFrobNorm (A.eval matrixColSoftmax Y) ≤
      (1 + (M : ℝ) * B * Real.sqrt N) * matFrobNorm Y := by
  rw [eval_def]; rw [hasParamBound_iff] at hA
  have hheads : ∑ m : Fin M, matFrobNorm ((A.heads m).eval matrixColSoftmax Y) ≤
      (M : ℝ) * (B * matFrobNorm Y * Real.sqrt N) :=
    (Finset.sum_le_sum fun m _ ↦
      ResidualAttnHead.matFrobNorm_eval_matrixColSoftmax_le (hA m) Y).trans_eq (by simp)
  have hsum := (matFrobNorm_sum_le Finset.univ fun m ↦ (A.heads m).eval matrixColSoftmax Y).trans
    hheads
  calc matFrobNorm (Y + ∑ m : Fin M, (A.heads m).eval matrixColSoftmax Y)
      ≤ matFrobNorm Y + matFrobNorm (∑ m : Fin M, (A.heads m).eval matrixColSoftmax Y) :=
          matFrobNorm_add_le _ _
    _ ≤ matFrobNorm Y + (M : ℝ) * (B * matFrobNorm Y * Real.sqrt N) := by linarith
    _ = (1 + (M : ℝ) * B * Real.sqrt N) * matFrobNorm Y := by ring

end ResidualMultiHeadAttn

/-- Residual two-layer ReLU feed-forward block on matrix-column token representations:
`L.eval Y = Y + L.W2 * matrixRelu (L.W1 * Y + replicateColVec L.b2) + replicateColVec L.b1`. -/
@[ext]
structure ResidualFFNLayer (D d_ff : ℕ) where
  /-- First linear weight matrix `W₁ ∈ ℝ^{d_ff × D}`. -/
  W1 : Matrix (Fin d_ff) (Fin D) ℝ
  /-- Second linear weight matrix `W₂ ∈ ℝ^{D × d_ff}`. -/
  W2 : Matrix (Fin D) (Fin d_ff) ℝ
  /-- Outer residual bias vector `b₁ ∈ ℝ^D` broadcast across columns. -/
  b1 : Fin D → ℝ
  /-- Hidden bias vector `b₂ ∈ ℝ^{d_ff}` broadcast across columns. -/
  b2 : Fin d_ff → ℝ

namespace ResidualFFNLayer

/-- Zero residual FFN layer with all weight matrices and bias vectors equal to `0`. -/
def zero (D d_ff : ℕ) : ResidualFFNLayer D d_ff := ⟨0, 0, 0, 0⟩

@[simp, grind =] lemma zero_W1 (D d_ff : ℕ) : (zero D d_ff).W1 = 0 := by rfl

@[simp, grind =] lemma zero_W2 (D d_ff : ℕ) : (zero D d_ff).W2 = 0 := by rfl

@[simp, grind =] lemma zero_b1 (D d_ff : ℕ) : (zero D d_ff).b1 = 0 := by rfl

@[simp, grind =] lemma zero_b2 (D d_ff : ℕ) : (zero D d_ff).b2 = 0 := by rfl

/-- Evaluation of a residual ReLU FFN layer on `Y : Matrix (Fin D) (Fin N) ℝ`:
`Y + L.W2 * matrixRelu (L.W1 * Y + replicateColVec L.b2) + replicateColVec L.b1`. -/
def eval {D d_ff : ℕ} (L : ResidualFFNLayer D d_ff) {N : ℕ} (Y : Matrix (Fin D) (Fin N) ℝ) :
    Matrix (Fin D) (Fin N) ℝ :=
  Y + L.W2 * matrixRelu (L.W1 * Y + replicateColVec L.b2) + replicateColVec L.b1

lemma eval_def {D d_ff : ℕ} (L : ResidualFFNLayer D d_ff) {N : ℕ}
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    L.eval Y = Y + L.W2 * matrixRelu (L.W1 * Y + replicateColVec L.b2) + replicateColVec L.b1 := by
  rfl

@[simp, grind =]
theorem eval_zero {D d_ff N : ℕ} (Y : Matrix (Fin D) (Fin N) ℝ) :
    (zero D d_ff).eval Y = Y := by simp [eval_def]

/-- Norm bound `B` on `W1`, `W2` (`matFrobNorm`) and `b1`, `b2` (`vecL2Norm`). -/
def HasParamBound {D d_ff : ℕ} (L : ResidualFFNLayer D d_ff) (B : ℝ) : Prop :=
  matFrobNorm L.W1 ≤ B ∧ matFrobNorm L.W2 ≤ B ∧ vecL2Norm L.b1 ≤ B ∧ vecL2Norm L.b2 ≤ B

lemma hasParamBound_def {D d_ff : ℕ} (L : ResidualFFNLayer D d_ff) (B : ℝ) :
    L.HasParamBound B =
      (matFrobNorm L.W1 ≤ B ∧ matFrobNorm L.W2 ≤ B ∧ vecL2Norm L.b1 ≤ B ∧ vecL2Norm L.b2 ≤ B) := by
  rfl

@[simp, grind =]
lemma hasParamBound_iff {D d_ff : ℕ} (L : ResidualFFNLayer D d_ff) (B : ℝ) :
    L.HasParamBound B ↔
      matFrobNorm L.W1 ≤ B ∧ matFrobNorm L.W2 ≤ B ∧ vecL2Norm L.b1 ≤ B ∧ vecL2Norm L.b2 ≤ B := by
  exact Iff.rfl

/-- The zero FFN layer satisfies `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_zero {D d_ff : ℕ} {B : ℝ} (hB : 0 ≤ B) : (zero D d_ff).HasParamBound B := by
  simp [hasParamBound_iff, hB]

/-- Monotonicity of `ResidualFFNLayer.HasParamBound` in `B`. -/
theorem hasParamBound_mono {D d_ff : ℕ} {L : ResidualFFNLayer D d_ff} {B₁ B₂ : ℝ}
    (hL : L.HasParamBound B₁) (hB : B₁ ≤ B₂) : L.HasParamBound B₂ := by
  rw [hasParamBound_iff] at hL ⊢
  exact ⟨hL.1.trans hB, hL.2.1.trans hB, hL.2.2.1.trans hB, hL.2.2.2.trans hB⟩

/-- Zero-pads an FFN layer of hidden width `d_ff ≤ D` into width `D`. -/
def embedFFN {D d_ff : ℕ} (_h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) :
    ResidualFFNLayer D D where
  W1 := Matrix.of fun i j ↦ if hi : i.val < d_ff then L.W1 ⟨i.val, hi⟩ j else 0
  W2 := Matrix.of fun i j ↦ if hj : j.val < d_ff then L.W2 i ⟨j.val, hj⟩ else 0
  b1 := L.b1
  b2 := fun i ↦ if hi : i.val < d_ff then L.b2 ⟨i.val, hi⟩ else 0

lemma embedFFN_def {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) :
    L.embedFFN h =
      ⟨Matrix.of fun i j ↦ if hi : i.val < d_ff then L.W1 ⟨i.val, hi⟩ j else 0,
       Matrix.of fun i j ↦ if hj : j.val < d_ff then L.W2 i ⟨j.val, hj⟩ else 0,
       L.b1,
       fun i ↦ if hi : i.val < d_ff then L.b2 ⟨i.val, hi⟩ else 0⟩ := by rfl

@[simp, grind =]
lemma embedFFN_W1 {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) (i j : Fin D) :
    (L.embedFFN h).W1 i j = if hi : i.val < d_ff then L.W1 ⟨i.val, hi⟩ j else 0 := by rfl

@[simp, grind =]
lemma embedFFN_W2 {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) (i j : Fin D) :
    (L.embedFFN h).W2 i j = if hj : j.val < d_ff then L.W2 i ⟨j.val, hj⟩ else 0 := by rfl

@[simp, grind =]
lemma embedFFN_b1 {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) :
    (L.embedFFN h).b1 = L.b1 := by rfl

@[simp, grind =]
lemma embedFFN_b2 {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff) (i : Fin D) :
    (L.embedFFN h).b2 i = if hi : i.val < d_ff then L.b2 ⟨i.val, hi⟩ else 0 := by rfl

/-- Zero-padding the hidden dimension via `embedFFN` preserves evaluation identically. -/
theorem eval_embedFFN {D d_ff N : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (L.embedFFN h).eval Y = L.eval Y := by
  rw [eval_def, eval_def]
  congr 1; congr 1; ext r c
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hterm : ∀ k : Fin D,
      (L.embedFFN h).W2 r k *
          matrixRelu ((L.embedFFN h).W1 * Y + replicateColVec (L.embedFFN h).b2) k c =
        if hk : k.val < d_ff then
          L.W2 r ⟨k.val, hk⟩ *
            matrixRelu (L.W1 * Y + replicateColVec L.b2) ⟨k.val, hk⟩ c
        else 0 := fun k ↦ by
    by_cases hk : k.val < d_ff
    · simp only [hk, dite_true, embedFFN_W2, matrixRelu_apply, Matrix.add_apply,
        Matrix.mul_apply, replicateColVec_apply, embedFFN_W1, embedFFN_b2]
    · simp [hk]
  simp_rw [hterm]
  exact sum_embed_lt_eq h fun k ↦
    L.W2 r k * matrixRelu (L.W1 * Y + replicateColVec L.b2) k c

/-- Zero-padding the hidden dimension preserves all four parameter norms exactly. -/
theorem hasParamBound_embedFFN {D d_ff : ℕ} (h : d_ff ≤ D) (L : ResidualFFNLayer D d_ff)
    (B : ℝ) : (L.embedFFN h).HasParamBound B ↔ L.HasParamBound B := by
  have hW1 : matFrobNorm (L.embedFFN h).W1 = matFrobNorm L.W1 := by
    rw [matFrobNorm_def, matFrobNorm_def]; congr 1
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin d_ff)))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hcol : ∀ i : Fin D, ((L.embedFFN h).W1 i j) ^ 2 =
        if hi : i.val < d_ff then (L.W1 ⟨i.val, hi⟩ j) ^ 2 else 0 := fun i ↦ by
      rw [embedFFN_W1]; split_ifs <;> simp
    simp_rw [hcol]; exact sum_embed_lt_eq h fun i ↦ L.W1 i j ^ 2
  have hW2 : matFrobNorm (L.embedFFN h).W2 = matFrobNorm L.W2 := by
    rw [matFrobNorm_def, matFrobNorm_def]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : ∀ j : Fin D, ((L.embedFFN h).W2 i j) ^ 2 =
        if hj : j.val < d_ff then (L.W2 i ⟨j.val, hj⟩) ^ 2 else 0 := fun j ↦ by
      rw [embedFFN_W2]; split_ifs <;> simp
    simp_rw [hrow]; exact sum_embed_lt_eq h fun j ↦ L.W2 i j ^ 2
  have hb2 : vecL2Norm (L.embedFFN h).b2 = vecL2Norm L.b2 := by
    rw [← sq_eq_sq₀ (vecL2Norm_nonneg _) (vecL2Norm_nonneg _)]
    simp only [vecL2Norm_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    have hvec : ∀ i : Fin D, ((L.embedFFN h).b2 i) ^ 2 =
        if hi : i.val < d_ff then (L.b2 ⟨i.val, hi⟩) ^ 2 else 0 := fun i ↦ by
      rw [embedFFN_b2]; split_ifs <;> simp
    simp_rw [hvec]; exact sum_embed_lt_eq h fun i ↦ L.b2 i ^ 2
  rw [hasParamBound_iff, hasParamBound_iff, hW1, hW2, embedFFN_b1, hb2]

/-- Frobenius norm bound on `L.eval Y` under `L.HasParamBound B`. -/
theorem matFrobNorm_eval_le {D d_ff N : ℕ} {L : ResidualFFNLayer D d_ff} {B : ℝ}
    (hL : L.HasParamBound B) (Y : Matrix (Fin D) (Fin N) ℝ) :
    matFrobNorm (L.eval Y) ≤
      matFrobNorm Y + B * (B * matFrobNorm Y + Real.sqrt N * B) + Real.sqrt N * B := by
  rw [eval_def]; rw [hasParamBound_iff] at hL
  have hb1 : matFrobNorm (replicateColVec (N := N) L.b1) ≤ Real.sqrt N * B := by
    rw [matFrobNorm_replicateColVec_eq]
    exact mul_le_mul_of_nonneg_left hL.2.2.1 (Real.sqrt_nonneg _)
  have hb2 : matFrobNorm (replicateColVec (N := N) L.b2) ≤ Real.sqrt N * B := by
    rw [matFrobNorm_replicateColVec_eq]
    exact mul_le_mul_of_nonneg_left hL.2.2.2 (Real.sqrt_nonneg _)
  have hW1Y : matFrobNorm (L.W1 * Y) ≤ B * matFrobNorm Y :=
    (matFrobNorm_mul_le L.W1 Y).trans (mul_le_mul_of_nonneg_right hL.1 (matFrobNorm_nonneg _))
  have hrelu : matFrobNorm (matrixRelu (L.W1 * Y + replicateColVec (N := N) L.b2)) ≤
      B * matFrobNorm Y + Real.sqrt N * B :=
    (matFrobNorm_matrixRelu_le _).trans ((matFrobNorm_add_le _ _).trans (add_le_add hW1Y hb2))
  have hhid : matFrobNorm (L.W2 * matrixRelu (L.W1 * Y + replicateColVec (N := N) L.b2)) ≤
      B * (B * matFrobNorm Y + Real.sqrt N * B) :=
    (matFrobNorm_mul_le _ _).trans
      (mul_le_mul hL.2.1 hrelu (matFrobNorm_nonneg _) ((matFrobNorm_nonneg L.W2).trans hL.2.1))
  exact (matFrobNorm_add_le _ _).trans
    (add_le_add ((matFrobNorm_add_le _ _).trans (add_le_add le_rfl hhid)) hb1)

/-- Lipschitz bound on `L.eval` in `matFrobNorm`. -/
theorem matFrobNorm_eval_sub_le {D d_ff N : ℕ} (L : ResidualFFNLayer D d_ff)
    (Y₁ Y₂ : Matrix (Fin D) (Fin N) ℝ) :
    matFrobNorm (L.eval Y₁ - L.eval Y₂) ≤
      (1 + matFrobNorm L.W2 * matFrobNorm L.W1) * matFrobNorm (Y₁ - Y₂) := by
  rw [eval_def, eval_def]
  have hdiff :
      Y₁ + L.W2 * matrixRelu (L.W1 * Y₁ + replicateColVec L.b2) + replicateColVec L.b1 -
        (Y₂ + L.W2 * matrixRelu (L.W1 * Y₂ + replicateColVec L.b2) + replicateColVec L.b1) =
      (Y₁ - Y₂) + L.W2 * (matrixRelu (L.W1 * Y₁ + replicateColVec L.b2) -
          matrixRelu (L.W1 * Y₂ + replicateColVec L.b2)) := by
    rw [Matrix.mul_sub]; abel
  have harg :
      L.W1 * Y₁ + replicateColVec (N := N) L.b2 -
          (L.W1 * Y₂ + replicateColVec (N := N) L.b2) = L.W1 * (Y₁ - Y₂) := by
    rw [Matrix.mul_sub]; abel
  have hrelu : matFrobNorm (matrixRelu (L.W1 * Y₁ + replicateColVec L.b2) -
        matrixRelu (L.W1 * Y₂ + replicateColVec L.b2)) ≤
      matFrobNorm L.W1 * matFrobNorm (Y₁ - Y₂) :=
    (matFrobNorm_matrixRelu_sub_le _ _).trans <| by rw [harg]; exact matFrobNorm_mul_le _ _
  rw [hdiff]
  calc matFrobNorm ((Y₁ - Y₂) + L.W2 * _)
      ≤ matFrobNorm (Y₁ - Y₂) + matFrobNorm (L.W2 * _) := matFrobNorm_add_le _ _
    _ ≤ matFrobNorm (Y₁ - Y₂) + matFrobNorm L.W2 * (matFrobNorm L.W1 * matFrobNorm (Y₁ - Y₂)) :=
        add_le_add le_rfl ((matFrobNorm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left hrelu (matFrobNorm_nonneg _)))
    _ = (1 + matFrobNorm L.W2 * matFrobNorm L.W1) * matFrobNorm (Y₁ - Y₂) := by ring

end ResidualFFNLayer

/-- Single matrix-column residual Transformer block: multi-head attention followed by FFN. -/
@[ext]
structure ResidualTransformerBlock (D d_ff M : ℕ) where
  /-- Residual multi-head self-attention sublayer. -/
  attn : ResidualMultiHeadAttn D M
  /-- Residual feed-forward sublayer. -/
  ffn : ResidualFFNLayer D d_ff

namespace ResidualTransformerBlock

/-- Zero residual Transformer block acting as the identity map. -/
def zero (D d_ff M : ℕ) : ResidualTransformerBlock D d_ff M :=
  ⟨ResidualMultiHeadAttn.zero D M, ResidualFFNLayer.zero D d_ff⟩

@[simp, grind =]
lemma zero_attn (D d_ff M : ℕ) : (zero D d_ff M).attn = ResidualMultiHeadAttn.zero D M := by rfl

@[simp, grind =]
lemma zero_ffn (D d_ff M : ℕ) : (zero D d_ff M).ffn = ResidualFFNLayer.zero D d_ff := by rfl

/-- Evaluation of a residual Transformer block: `blk.ffn.eval (blk.attn.eval σ Y)`. -/
def eval {D d_ff M : ℕ} (blk : ResidualTransformerBlock D d_ff M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : Matrix (Fin D) (Fin N) ℝ :=
  blk.ffn.eval (blk.attn.eval σ Y)

lemma eval_def {D d_ff M : ℕ} (blk : ResidualTransformerBlock D d_ff M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : blk.eval σ Y = blk.ffn.eval (blk.attn.eval σ Y) := by rfl

@[simp, grind =]
theorem eval_zero {D d_ff M N : ℕ} (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (zero D d_ff M).eval σ Y = Y := by simp [eval_def]

/-- Parameter-norm bound `B` on both attention and FFN sublayers. -/
def HasParamBound {D d_ff M : ℕ} (blk : ResidualTransformerBlock D d_ff M) (B : ℝ) : Prop :=
  blk.attn.HasParamBound B ∧ blk.ffn.HasParamBound B

lemma hasParamBound_def {D d_ff M : ℕ} (blk : ResidualTransformerBlock D d_ff M) (B : ℝ) :
    blk.HasParamBound B = (blk.attn.HasParamBound B ∧ blk.ffn.HasParamBound B) := by rfl

@[simp, grind =]
lemma hasParamBound_iff {D d_ff M : ℕ} (blk : ResidualTransformerBlock D d_ff M) (B : ℝ) :
    blk.HasParamBound B ↔ blk.attn.HasParamBound B ∧ blk.ffn.HasParamBound B := by exact Iff.rfl

/-- The zero block satisfies `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_zero {D d_ff M : ℕ} {B : ℝ} (hB : 0 ≤ B) :
    (zero D d_ff M).HasParamBound B := by
  rw [hasParamBound_iff]
  exact ⟨ResidualMultiHeadAttn.hasParamBound_zero hB, ResidualFFNLayer.hasParamBound_zero hB⟩

/-- Monotonicity of `ResidualTransformerBlock.HasParamBound` in `B`. -/
theorem hasParamBound_mono {D d_ff M : ℕ} {blk : ResidualTransformerBlock D d_ff M} {B₁ B₂ : ℝ}
    (hblk : blk.HasParamBound B₁) (hB : B₁ ≤ B₂) : blk.HasParamBound B₂ := by
  rw [hasParamBound_iff] at hblk ⊢
  exact ⟨ResidualMultiHeadAttn.hasParamBound_mono hblk.1 hB,
    ResidualFFNLayer.hasParamBound_mono hblk.2 hB⟩

/-- Zero-pads a block of width `d_ff ≤ D` and `M' ≤ M` heads into width `D` and `M` heads. -/
def embedBlock {D d_ff M' M : ℕ} (hd : d_ff ≤ D) (hM : M' ≤ M)
    (blk : ResidualTransformerBlock D d_ff M') : ResidualTransformerBlock D D M where
  attn := blk.attn.padHeads hM
  ffn := blk.ffn.embedFFN hd

lemma embedBlock_def {D d_ff M' M : ℕ} (hd : d_ff ≤ D) (hM : M' ≤ M)
    (blk : ResidualTransformerBlock D d_ff M') :
    blk.embedBlock hd hM = ⟨blk.attn.padHeads hM, blk.ffn.embedFFN hd⟩ := by rfl

/-- Zero-padding a Transformer block preserves evaluation identically. -/
theorem eval_embedBlock {D d_ff M' M N : ℕ} (hd : d_ff ≤ D) (hM : M' ≤ M)
    (blk : ResidualTransformerBlock D d_ff M')
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (blk.embedBlock hd hM).eval σ Y = blk.eval σ Y := by
  rw [eval_def, eval_def, embedBlock_def]
  dsimp only
  rw [ResidualMultiHeadAttn.eval_padHeads, ResidualFFNLayer.eval_embedFFN]

/-- Zero-padding a Transformer block preserves `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_embedBlock {D d_ff M' M : ℕ} (hd : d_ff ≤ D) (hM : M' ≤ M)
    {blk : ResidualTransformerBlock D d_ff M'} {B : ℝ} (hB : 0 ≤ B)
    (hblk : blk.HasParamBound B) : (blk.embedBlock hd hM).HasParamBound B := by
  rw [hasParamBound_iff] at hblk ⊢; rw [embedBlock_def]
  exact ⟨ResidualMultiHeadAttn.hasParamBound_padHeads hM hB hblk.1,
    (ResidualFFNLayer.hasParamBound_embedFFN hd blk.ffn B).mpr hblk.2⟩

end ResidualTransformerBlock

/-- Stacked residual Transformer network (`blocks : List (ResidualTransformerBlock D D M)`) on
`D × N` matrix-column token representations. -/
@[ext]
structure RawMatrixTransformer (D M : ℕ) where
  /-- Ordered list of residual Transformer blocks applied sequentially from head to tail. -/
  blocks : List (ResidualTransformerBlock D D M)

namespace RawMatrixTransformer

/-- Empty (depth-`0`) residual Transformer acting as the identity map. -/
def empty (D M : ℕ) : RawMatrixTransformer D M := ⟨[]⟩

@[simp, grind =] lemma empty_blocks (D M : ℕ) : (empty D M).blocks = [] := by rfl

/-- Number of residual Transformer blocks. -/
def depth {D M : ℕ} (T : RawMatrixTransformer D M) : ℕ := T.blocks.length

lemma depth_def {D M : ℕ} (T : RawMatrixTransformer D M) : T.depth = T.blocks.length := by rfl

@[simp, grind =] lemma depth_empty (D M : ℕ) : (empty D M).depth = 0 := by rfl

/-- Sequential evaluation of a stacked residual Transformer on `Y : Matrix (Fin D) (Fin N) ℝ`. -/
def eval {D M : ℕ} (T : RawMatrixTransformer D M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : Matrix (Fin D) (Fin N) ℝ :=
  T.blocks.foldl (fun Z blk ↦ blk.eval σ Z) Y

lemma eval_def {D M : ℕ} (T : RawMatrixTransformer D M) {N : ℕ}
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    T.eval σ Y = T.blocks.foldl (fun Z blk ↦ blk.eval σ Z) Y := by rfl

@[simp, grind =]
theorem eval_empty {D M N : ℕ} (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (empty D M).eval σ Y = Y := by rfl

@[simp, grind =]
theorem eval_nil {D M N : ℕ} (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (⟨[]⟩ : RawMatrixTransformer D M).eval σ Y = Y := by rfl

@[simp, grind =]
theorem eval_cons {D M N : ℕ} (blk : ResidualTransformerBlock D D M)
    (blks : List (ResidualTransformerBlock D D M))
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    (⟨blk :: blks⟩ : RawMatrixTransformer D M).eval σ Y =
      (⟨blks⟩ : RawMatrixTransformer D M).eval σ (blk.eval σ Y) := by rfl

/-- Uniform parameter-norm bound `B` across every block in the stack. -/
def HasParamBound {D M : ℕ} (T : RawMatrixTransformer D M) (B : ℝ) : Prop :=
  ∀ blk ∈ T.blocks, blk.HasParamBound B

lemma hasParamBound_def {D M : ℕ} (T : RawMatrixTransformer D M) (B : ℝ) :
    T.HasParamBound B = ∀ blk ∈ T.blocks, blk.HasParamBound B := by rfl

@[simp, grind =]
lemma hasParamBound_iff {D M : ℕ} (T : RawMatrixTransformer D M) (B : ℝ) :
    T.HasParamBound B ↔ ∀ blk ∈ T.blocks, blk.HasParamBound B := by exact Iff.rfl

/-- The empty stack satisfies `HasParamBound B` for every `B`. -/
theorem hasParamBound_empty (D M : ℕ) (B : ℝ) : (empty D M).HasParamBound B := by
  simp [hasParamBound_iff]

/-- Monotonicity of `RawMatrixTransformer.HasParamBound` in `B`. -/
theorem hasParamBound_mono {D M : ℕ} {T : RawMatrixTransformer D M} {B₁ B₂ : ℝ}
    (hT : T.HasParamBound B₁) (hB : B₁ ≤ B₂) : T.HasParamBound B₂ := by
  rw [hasParamBound_iff] at hT ⊢
  exact fun blk hmem ↦ ResidualTransformerBlock.hasParamBound_mono (hT blk hmem) hB

/-- Sequential concatenation of two `RawMatrixTransformer` stacks: applies `T₁` then `T₂`. -/
def append {D M : ℕ} (T₁ T₂ : RawMatrixTransformer D M) : RawMatrixTransformer D M :=
  ⟨T₁.blocks ++ T₂.blocks⟩

lemma append_def {D M : ℕ} (T₁ T₂ : RawMatrixTransformer D M) :
    T₁.append T₂ = ⟨T₁.blocks ++ T₂.blocks⟩ := by rfl

@[simp, grind =]
theorem depth_append {D M : ℕ} (T₁ T₂ : RawMatrixTransformer D M) :
    (T₁.append T₂).depth = T₁.depth + T₂.depth := by simp [depth_def, append_def]

@[simp, grind =]
theorem eval_append {D M N : ℕ} (T₁ T₂ : RawMatrixTransformer D M)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    (T₁.append T₂).eval σ Y = T₂.eval σ (T₁.eval σ Y) := by
  simp [eval_def, append_def, List.foldl_append]

/-- `HasParamBound B` splits conjunctively across `append`. -/
theorem hasParamBound_append_iff {D M : ℕ} (T₁ T₂ : RawMatrixTransformer D M) (B : ℝ) :
    (T₁.append T₂).HasParamBound B ↔ T₁.HasParamBound B ∧ T₂.HasParamBound B := by
  simp only [hasParamBound_iff, append_def, List.mem_append]; aesop

/-- Composition `T₂.comp T₁` applying `T₁` first and `T₂` second. -/
def comp {D M : ℕ} (T₂ T₁ : RawMatrixTransformer D M) : RawMatrixTransformer D M :=
  T₁.append T₂

lemma comp_def {D M : ℕ} (T₂ T₁ : RawMatrixTransformer D M) :
    T₂.comp T₁ = T₁.append T₂ := by rfl

@[simp, grind =]
theorem depth_comp {D M : ℕ} (T₂ T₁ : RawMatrixTransformer D M) :
    (T₂.comp T₁).depth = T₂.depth + T₁.depth := by rw [comp_def, depth_append, add_comm]

@[simp, grind =]
theorem eval_comp {D M N : ℕ} (T₂ T₁ : RawMatrixTransformer D M)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) :
    (T₂.comp T₁).eval σ Y = T₂.eval σ (T₁.eval σ Y) := by rw [comp_def, eval_append]

/-- `HasParamBound B` splits conjunctively across `comp`. -/
theorem hasParamBound_comp_iff {D M : ℕ} (T₂ T₁ : RawMatrixTransformer D M) (B : ℝ) :
    (T₂.comp T₁).HasParamBound B ↔ T₂.HasParamBound B ∧ T₁.HasParamBound B := by
  rw [comp_def, hasParamBound_append_iff, and_comm]

/-- Zero-pads every block from `M'` heads to `M` heads (`M' ≤ M`). -/
def padHeads {D M' M : ℕ} (h : M' ≤ M) (T : RawMatrixTransformer D M') :
    RawMatrixTransformer D M :=
  ⟨T.blocks.map (ResidualTransformerBlock.embedBlock le_rfl h)⟩

lemma padHeads_def {D M' M : ℕ} (h : M' ≤ M) (T : RawMatrixTransformer D M') :
    T.padHeads h = ⟨T.blocks.map (ResidualTransformerBlock.embedBlock le_rfl h)⟩ := by rfl

@[simp, grind =]
theorem depth_padHeads {D M' M : ℕ} (h : M' ≤ M) (T : RawMatrixTransformer D M') :
    (T.padHeads h).depth = T.depth := by simp [depth_def, padHeads_def]

/-- `padHeads` preserves evaluation identically. -/
theorem eval_padHeads {D M' M N : ℕ} (h : M' ≤ M) (T : RawMatrixTransformer D M')
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (T.padHeads h).eval σ Y = T.eval σ Y := by
  rcases T with ⟨blks⟩
  induction blks generalizing Y with
  | nil => rfl
  | cons blk rest ih =>
      simp only [padHeads_def, List.map_cons, eval_cons, ResidualTransformerBlock.eval_embedBlock]
      exact ih (blk.eval σ Y)

/-- `padHeads` preserves `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_padHeads {D M' M : ℕ} (h : M' ≤ M) {T : RawMatrixTransformer D M'}
    {B : ℝ} (hB : 0 ≤ B) (hT : T.HasParamBound B) : (T.padHeads h).HasParamBound B := by
  rw [hasParamBound_iff] at hT ⊢
  intro blk hmem; rw [padHeads_def, List.mem_map] at hmem
  obtain ⟨blk₀, hblk₀, rfl⟩ := hmem
  exact ResidualTransformerBlock.hasParamBound_embedBlock le_rfl h hB (hT blk₀ hblk₀)

/-- Pads a stack of depth `≤ L` to exact depth `L` by appending zero blocks. -/
def padDepth {D M : ℕ} (L : ℕ) (T : RawMatrixTransformer D M) : RawMatrixTransformer D M :=
  T.append ⟨List.replicate (L - T.depth) (ResidualTransformerBlock.zero D D M)⟩

lemma padDepth_def {D M : ℕ} (L : ℕ) (T : RawMatrixTransformer D M) :
    T.padDepth L =
      T.append ⟨List.replicate (L - T.depth) (ResidualTransformerBlock.zero D D M)⟩ := by rfl

/-- `padDepth L` achieves exact depth `L` whenever `T.depth ≤ L`. -/
theorem depth_padDepth {D M : ℕ} {L : ℕ} {T : RawMatrixTransformer D M} (hL : T.depth ≤ L) :
    (T.padDepth L).depth = L := by
  simp only [padDepth_def, depth_def, append_def, List.length_append, List.length_replicate]
  exact Nat.add_sub_of_le (by simpa only [depth_def] using hL)

/-- `padDepth L` preserves evaluation identically. -/
theorem eval_padDepth {D M N : ℕ} (L : ℕ) (T : RawMatrixTransformer D M)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (Y : Matrix (Fin D) (Fin N) ℝ) : (T.padDepth L).eval σ Y = T.eval σ Y := by
  rw [padDepth_def, eval_append]
  have hrep : ∀ k : ℕ, ∀ Z : Matrix (Fin D) (Fin N) ℝ,
      (⟨List.replicate k (ResidualTransformerBlock.zero D D M)⟩ :
        RawMatrixTransformer D M).eval σ Z = Z := by
    intro k Z; induction k generalizing Z with
    | zero => rfl
    | succ k ih =>
        rw [List.replicate_succ, eval_cons, ResidualTransformerBlock.eval_zero]; exact ih Z
  exact hrep (L - T.depth) (T.eval σ Y)

/-- `padDepth L` preserves `HasParamBound B` whenever `0 ≤ B`. -/
theorem hasParamBound_padDepth {D M : ℕ} (L : ℕ) {T : RawMatrixTransformer D M} {B : ℝ}
    (hB : 0 ≤ B) (hT : T.HasParamBound B) : (T.padDepth L).HasParamBound B := by
  rw [padDepth_def, hasParamBound_append_iff]
  refine ⟨hT, fun blk hmem ↦ ?_⟩
  rw [List.mem_replicate] at hmem; rw [hmem.2]
  exact ResidualTransformerBlock.hasParamBound_zero hB

end RawMatrixTransformer

/-- Membership predicate for the unclipped matrix-column residual Transformer class
`\mathcal{T}(D, L, M, B)` over sequence-length-polymorphic functions `f`. -/
def IsInRawTransformerClass (D L M : ℕ) (B : ℝ)
    (σ : ∀ {N}, Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : ∀ {N}, Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) : Prop :=
  ∃ T : RawMatrixTransformer D M,
    T.depth ≤ L ∧ T.HasParamBound B ∧ ∀ {N} (Y : Matrix (Fin D) (Fin N) ℝ), T.eval σ Y = f Y

lemma isInRawTransformerClass_def (D L M : ℕ) (B : ℝ)
    (σ : ∀ {N}, Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : ∀ {N}, Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) :
    IsInRawTransformerClass D L M B σ f =
      ∃ T : RawMatrixTransformer D M, T.depth ≤ L ∧ T.HasParamBound B ∧
        ∀ {N} (Y : Matrix (Fin D) (Fin N) ℝ), T.eval σ Y = f Y := by rfl

@[simp, grind =]
lemma isInRawTransformerClass_iff (D L M : ℕ) (B : ℝ)
    (σ : ∀ {N}, Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : ∀ {N}, Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) :
    IsInRawTransformerClass D L M B σ f ↔
      ∃ T : RawMatrixTransformer D M, T.depth ≤ L ∧ T.HasParamBound B ∧
        ∀ {N} (Y : Matrix (Fin D) (Fin N) ℝ), T.eval σ Y = f Y := by exact Iff.rfl

/-- Composition of two members of `IsInRawTransformerClass` adds depths `L₁ + L₂`. -/
theorem isInRawTransformerClass_comp {D L₁ L₂ M : ℕ} {B : ℝ}
    {σ : ∀ {N}, Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f₁ f₂ : ∀ {N}, Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ}
    (hf₁ : IsInRawTransformerClass D L₁ M B σ f₁)
    (hf₂ : IsInRawTransformerClass D L₂ M B σ f₂) :
    IsInRawTransformerClass D (L₁ + L₂) M B σ (fun Y ↦ f₂ (f₁ Y)) := by
  rw [isInRawTransformerClass_iff] at hf₁ hf₂ ⊢
  obtain ⟨T₁, hL₁, hB₁, hev₁⟩ := hf₁; obtain ⟨T₂, hL₂, hB₂, hev₂⟩ := hf₂
  refine ⟨T₁.append T₂, ?_,
    (RawMatrixTransformer.hasParamBound_append_iff T₁ T₂ B).mpr ⟨hB₁, hB₂⟩, fun Y ↦ ?_⟩
  · rw [RawMatrixTransformer.depth_append]; exact Nat.add_le_add hL₁ hL₂
  · rw [RawMatrixTransformer.eval_append, hev₁, hev₂]

/-- Monotonicity of `IsInRawTransformerClass` in depth `L`, head count `M`, and `B` (`0 ≤ B`). -/
theorem isInRawTransformerClass_mono {D L₁ L₂ M₁ M₂ : ℕ} {B₁ B₂ : ℝ}
    {σ : ∀ {N}, Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ}
    {f : ∀ {N}, Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ}
    (hL : L₁ ≤ L₂) (hM : M₁ ≤ M₂) (hB : B₁ ≤ B₂) (hB₂ : 0 ≤ B₂)
    (hf : IsInRawTransformerClass D L₁ M₁ B₁ σ f) :
    IsInRawTransformerClass D L₂ M₂ B₂ σ f := by
  rw [isInRawTransformerClass_iff] at hf ⊢
  obtain ⟨T, hTL, hTB, hev⟩ := hf
  refine ⟨T.padHeads hM, ?_, ?_, fun Y ↦ ?_⟩
  · rw [RawMatrixTransformer.depth_padHeads]; exact hTL.trans hL
  · exact RawMatrixTransformer.hasParamBound_padHeads hM hB₂
      (RawMatrixTransformer.hasParamBound_mono hTB hB)
  · rw [RawMatrixTransformer.eval_padHeads, hev]

/-- Fixed-sequence-length raw residual Transformer class `\mathcal{T}_N(D, L, M, B)`. -/
def RawTransformerClass (D L M N : ℕ) (B : ℝ)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) : Prop :=
  ∃ T : RawMatrixTransformer D M, T.depth ≤ L ∧ T.HasParamBound B ∧ T.eval σ = f

lemma rawTransformerClass_def (D L M N : ℕ) (B : ℝ)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) :
    RawTransformerClass D L M N B σ f =
      ∃ T : RawMatrixTransformer D M, T.depth ≤ L ∧ T.HasParamBound B ∧ T.eval σ = f := by rfl

@[simp, grind =]
lemma rawTransformerClass_iff (D L M N : ℕ) (B : ℝ)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (f : Matrix (Fin D) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ) :
    RawTransformerClass D L M N B σ f ↔
      ∃ T : RawMatrixTransformer D M, T.depth ≤ L ∧ T.HasParamBound B ∧ T.eval σ = f := by
  exact Iff.rfl

/-- Full matrix-column Transformer model `T(D, L, M, B, R)` with encoder, raw residual stack,
Euclidean readout, and output norm clipping radius. -/
structure MatrixTransformer (D M d N : ℕ) where
  /-- Input encoding map lifting `d × N` data matrices to `D × N` hidden states. -/
  enc : Matrix (Fin d) (Fin N) ℝ → Matrix (Fin D) (Fin N) ℝ
  /-- Residual Transformer block stack. -/
  raw : RawMatrixTransformer D M
  /-- Readout map projecting `D × N` hidden states into `EuclideanSpace ℝ (Fin N × Fin d)`. -/
  readout : Matrix (Fin D) (Fin N) ℝ → EuclideanSpace ℝ (Fin N × Fin d)
  /-- Euclidean clipping radius `R ≥ 0`. -/
  clipRadius : ℝ

namespace MatrixTransformer

/-- Unclipped output `T.readout (T.raw.eval σ (T.enc X))` of a `MatrixTransformer`. -/
def evalUnclipped {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  T.readout (T.raw.eval σ (T.enc X))

lemma evalUnclipped_def {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    T.evalUnclipped σ X = T.readout (T.raw.eval σ (T.enc X)) := by rfl

/-- Clipped output `clipEuclideanNorm T.clipRadius (T.evalUnclipped σ X)`. -/
def eval {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) : EuclideanSpace ℝ (Fin N × Fin d) :=
  clipEuclideanNorm T.clipRadius (T.evalUnclipped σ X)

lemma eval_def {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) :
    T.eval σ X = clipEuclideanNorm T.clipRadius (T.evalUnclipped σ X) := by rfl

/-- Architecture bound predicate for class `\mathcal{T}(D, L, M, B, R)`: depth at most `L`,
parameter norms at most `B`, and nonnegative clipping radius at most `R`. -/
def HasArchitectureBound {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (L : ℕ) (B R : ℝ) : Prop :=
  T.raw.depth ≤ L ∧ T.raw.HasParamBound B ∧ 0 ≤ T.clipRadius ∧ T.clipRadius ≤ R

lemma hasArchitectureBound_def {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (L : ℕ) (B R : ℝ) :
    T.HasArchitectureBound L B R =
      (T.raw.depth ≤ L ∧ T.raw.HasParamBound B ∧ 0 ≤ T.clipRadius ∧ T.clipRadius ≤ R) := by rfl

@[simp, grind =]
lemma hasArchitectureBound_iff {D M d N : ℕ} (T : MatrixTransformer D M d N)
    (L : ℕ) (B R : ℝ) :
    T.HasArchitectureBound L B R ↔
      T.raw.depth ≤ L ∧ T.raw.HasParamBound B ∧ 0 ≤ T.clipRadius ∧ T.clipRadius ≤ R := by
  exact Iff.rfl

/-- Monotonicity of `MatrixTransformer.HasArchitectureBound` in `(L, B, R)`. -/
theorem hasArchitectureBound_mono {D M d N : ℕ} {T : MatrixTransformer D M d N}
    {L₁ L₂ : ℕ} {B₁ B₂ R₁ R₂ : ℝ} (hT : T.HasArchitectureBound L₁ B₁ R₁)
    (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) (hR : R₁ ≤ R₂) : T.HasArchitectureBound L₂ B₂ R₂ := by
  rw [hasArchitectureBound_iff] at hT ⊢
  exact ⟨hT.1.trans hL, RawMatrixTransformer.hasParamBound_mono hT.2.1 hB, hT.2.2.1,
    hT.2.2.2.trans hR⟩

/-- Every `MatrixTransformer` satisfying `HasArchitectureBound L B R` has output norm `≤ R`. -/
theorem norm_eval_le {D M d N : ℕ} {T : MatrixTransformer D M d N} {L : ℕ} {B R : ℝ}
    (hT : T.HasArchitectureBound L B R)
    (σ : Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (X : Matrix (Fin d) (Fin N) ℝ) : ‖T.eval σ X‖ ≤ R := by
  rw [eval_def]; rw [hasArchitectureBound_iff] at hT
  exact (norm_clipEuclideanNorm_le hT.2.2.1 _).trans hT.2.2.2

end MatrixTransformer

end ResidualBlocks

/-! ### 5. Non-Vacuity and Softmax Jacobian Sharpness Witnesses -/

section Witnesses

/-- Nontrivial `D = 2, M = 1, L = 1, N = 2` residual Transformer witness with nonzero `Q`, `K`,
`V`, `W₁`, `W₂`, satisfying `HasArchitectureBound 1 2 1`, membership in `IsInRawTransformerClass`,
and active Euclidean norm clipping at radius `R = 1`. -/
theorem matrixTransformer_witness :
    ∃ (T : MatrixTransformer 2 1 2 2) (blk : ResidualTransformerBlock 2 2 1)
      (X : Matrix (Fin 2) (Fin 2) ℝ),
      T.raw = ⟨[blk]⟩ ∧ blk.attn.heads 0 ≠ ResidualAttnHead.zero 2 ∧
      (blk.attn.heads 0).query ≠ 0 ∧ (blk.attn.heads 0).key ≠ 0 ∧ (blk.attn.heads 0).value ≠ 0 ∧
      blk.ffn.W1 ≠ 0 ∧ blk.ffn.W2 ≠ 0 ∧ T.HasArchitectureBound 1 2 1 ∧
      IsInRawTransformerClass 2 1 1 2 matrixColSoftmax (fun Y ↦ T.raw.eval matrixColSoftmax Y) ∧
      1 < ‖T.evalUnclipped matrixColSoftmax X‖ ∧ ‖T.eval matrixColSoftmax X‖ = 1 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := 1
  let K : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := 1
  let H : ResidualAttnHead 2 := ⟨Q, K, V⟩
  let A : ResidualMultiHeadAttn 2 1 := ⟨fun _ ↦ H⟩
  let b1 : Fin 2 → ℝ := ![1, 0]; let b2 : Fin 2 → ℝ := ![0, 1]
  let ffn : ResidualFFNLayer 2 2 := ⟨1, 1, b1, b2⟩
  let blk : ResidualTransformerBlock 2 2 1 := ⟨A, ffn⟩
  let raw : RawMatrixTransformer 2 1 := ⟨[blk]⟩
  let T : MatrixTransformer 2 1 2 2 :=
    ⟨id, raw, fun Y ↦ WithLp.toLp 2 fun p ↦ Y p.1 p.2, 1⟩
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; exact Real.sqrt_le_sqrt (by norm_num)
  have hQ_ne : Q ≠ 0 := fun h ↦ by
    simpa [Q] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have hK_ne : K ≠ 0 := fun h ↦ by
    simpa [K] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  have hH_ne : H ≠ ResidualAttnHead.zero 2 := fun h ↦ hQ_ne (congrArg ResidualAttnHead.query h)
  have hQ_norm : matFrobNorm Q ≤ 2 := by
    simpa [Q] using (matFrobNorm_one (m := Fin 2)).trans_le hsqrt2
  have hK_norm : matFrobNorm K ≤ 2 := by
    have hK_eq : matFrobNorm K = Real.sqrt 2 := by
      rw [matFrobNorm_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num [K]
    exact hK_eq.le.trans hsqrt2
  have hb1_norm : vecL2Norm b1 ≤ 2 := by
    rw [← sq_le_sq₀ (vecL2Norm_nonneg _) (by norm_num), vecL2Norm_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; norm_num [b1]
  have hb2_norm : vecL2Norm b2 ≤ 2 := by
    rw [← sq_le_sq₀ (vecL2Norm_nonneg _) (by norm_num), vecL2Norm_def, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]; norm_num [b2]
  have hraw_bd : raw.HasParamBound 2 := by
    intro b hb; simp only [raw, List.mem_singleton] at hb; rw [hb]
    exact ⟨fun _ ↦ ⟨hQ_norm, hK_norm, hQ_norm⟩, hQ_norm, hQ_norm, hb1_norm, hb2_norm⟩
  have hT_bd : T.HasArchitectureBound 1 2 1 :=
    ⟨by simp [T, raw, RawMatrixTransformer.depth_def], hraw_bd, by norm_num [T], by norm_num [T]⟩
  have hraw_cls : IsInRawTransformerClass 2 1 1 2 matrixColSoftmax
      (fun Y ↦ T.raw.eval matrixColSoftmax Y) :=
    ⟨raw, by simp [raw, RawMatrixTransformer.depth_def], hraw_bd, fun _ ↦ rfl⟩
  have hY1_ge : 1 ≤ (A.eval matrixColSoftmax X) 0 0 := by
    rw [ResidualMultiHeadAttn.eval_def, Fin.sum_univ_one, Matrix.add_apply,
      ResidualAttnHead.eval_def]
    have hS00 : 0 ≤ (V * X * matrixColSoftmax ((Q * X)ᵀ * (K * X))) 0 0 := by
      simpa [Q, V, X] using matrixColSoftmax_nonneg ((Q * X)ᵀ * (K * X)) 0 0
    have hX00 : X 0 0 = 1 := rfl
    linarith
  have hY2_ge : 2 ≤ (T.raw.eval matrixColSoftmax (T.enc X)) 0 0 := by
    have heval : T.raw.eval matrixColSoftmax (T.enc X) =
        blk.ffn.eval (A.eval matrixColSoftmax X) := by
      dsimp only [T, raw]; rw [RawMatrixTransformer.eval_cons, RawMatrixTransformer.eval_nil]; rfl
    rw [heval, ResidualFFNLayer.eval_def, Matrix.add_apply, Matrix.add_apply]
    have hrelu_nn : 0 ≤ (ffn.W2 * matrixRelu
        (ffn.W1 * A.eval matrixColSoftmax X + replicateColVec (N := 2) ffn.b2) :
        Matrix (Fin 2) (Fin 2) ℝ) 0 0 := by
      have hW2 : ffn.W2 = 1 := rfl
      rw [hW2, Matrix.one_mul, matrixRelu_apply]; exact Real.relu_nonneg _
    have hb10 : replicateColVec (N := 2) ffn.b1 0 0 = 1 := by simp [ffn, b1]
    linarith
  have hunclip_gt : 1 < ‖T.evalUnclipped matrixColSoftmax X‖ := by
    have hcomp := PiLp.norm_apply_le (T.evalUnclipped matrixColSoftmax X) ((0 : Fin 2), (0 : Fin 2))
    have hval : (T.evalUnclipped matrixColSoftmax X) ((0 : Fin 2), (0 : Fin 2)) =
        (T.raw.eval matrixColSoftmax (T.enc X)) 0 0 := rfl
    rw [hval, Real.norm_eq_abs] at hcomp; linarith [hY2_ge.trans (le_abs_self _)]
  have hclip_eq : ‖T.eval matrixColSoftmax X‖ = 1 := by
    rw [MatrixTransformer.eval_def, clipEuclideanNorm_eq_smul (by simpa [T] using hunclip_gt)]
    have hpos : 0 < ‖T.evalUnclipped matrixColSoftmax X‖ := by linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by norm_num [T]) hpos.le)]
    have hr : T.clipRadius = 1 := rfl
    rw [hr, div_mul_cancel₀ _ hpos.ne']
  exact ⟨T, blk, X, rfl, hH_ne, hQ_ne, hK_ne, hQ_ne, hQ_ne, hQ_ne, hT_bd, hraw_cls,
    hunclip_gt, hclip_eq⟩

/-- Explicit `Fin 3` uniform softmax Jacobian witness at `p = ![1/3, 1/3, 1/3]`:
`matFrobNorm (softmaxJacobianMatrix p) ^ 2 = 2 / 9 > 1 / 9 = (∑ i, p i ^ 2) ^ 2` while
`matFrobNorm (softmaxJacobianMatrix p) ^ 2 ≤ 1`. -/
theorem softmax_fin3_uniform_witness :
    let p : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    p = PaperLib.InformationTheory.softmax (0 : Fin 3 → ℝ) ∧
    matFrobNorm (softmaxJacobianMatrix p) ^ 2 = 2 / 9 ∧
    (∑ i : Fin 3, p i ^ 2) ^ 2 = 1 / 9 ∧
    (∑ i : Fin 3, p i ^ 2) ^ 2 < matFrobNorm (softmaxJacobianMatrix p) ^ 2 ∧
    matFrobNorm (softmaxJacobianMatrix p) ^ 2 ≤ 1 := by
  intro p
  have hp_sm : p = PaperLib.InformationTheory.softmax (0 : Fin 3 → ℝ) := by
    ext i; fin_cases i <;> simp [p, PaperLib.InformationTheory.softmax_apply]
  have hnorm_sq : matFrobNorm (softmaxJacobianMatrix p) ^ 2 = 2 / 9 := by
    rw [matFrobNorm_sq, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three,
      Fin.sum_univ_three]
    norm_num [softmaxJacobianMatrix_apply, p]
  have hsum_sq : (∑ i : Fin 3, p i ^ 2) ^ 2 = 1 / 9 := by
    rw [Fin.sum_univ_three]; norm_num [p]
  refine ⟨hp_sm, hnorm_sq, hsum_sq, ?_, ?_⟩ <;> linarith

end Witnesses

end NeuralNetwork
