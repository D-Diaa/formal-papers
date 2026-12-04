module

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Residual Softmax Attention and Transformer Blocks

Matrix-valued residual multi-head softmax attention, row-wise two-layer ReLU feed-forward
sublayers, residual transformer blocks, and depth-`L` residual transformer stacks acting on token
matrices `Z : Matrix (Fin N) (Fin dE) ℝ`.

## Main definitions

* `NeuralNetwork.rowSoftmax`: row-wise unit-temperature softmax on `N × N` real matrices.
* `NeuralNetwork.matrixMaxNorm`: entrywise maximum-absolute-value norm (`ℓ^∞` matrix norm).
* `NeuralNetwork.ResidualMHAHead`, `NeuralNetwork.ResidualMHA`: single-head and multi-head
  scaled dot-product softmax attention with square projections `Q, K, V`.
* `NeuralNetwork.RowwiseReLUFFN`: row-wise two-layer ReLU feed-forward sublayer.
* `NeuralNetwork.ResidualSoftmaxBlock`, `NeuralNetwork.ResidualTransformer`: residual
  attention-plus-FFN blocks and their `L`-fold sequential composition via `Fin.foldl`.
* `ParamBounded`: entrywise bound `|entry| ≤ B` on every weight matrix and bias vector.

## Main results

* Row-stochasticity, uniform zero-matrix identity, and continuity of `rowSoftmax`.
* Subadditivity, submultiplicativity (`matrixMaxNorm_mul_le`), and row-stochastic contraction
  (`matrixMaxNorm_rowStochastic_mul_le`) of `matrixMaxNorm`.
* Uniform token averaging when `Q = 0`, zero-parameter vanishing / identity identities, and
  depth-`0` / depth-`(L + 1)` recursion formulas.
* Quantitative hidden-state max-norm growth bounds under `ParamBounded B`.
* Continuity of every sublayer, block, and `L`-layer stack, and Borel measurability of
  `ResidualTransformer.eval`.
-/

open scoped Matrix BigOperators

public section

namespace NeuralNetwork

/-! ### Row-wise Softmax -/

/-- Apply the unit-temperature softmax map independently to every row of an `N × N` matrix. -/
noncomputable def rowSoftmax {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ PaperLib.InformationTheory.softmax (A i) j

/-- Definitional expansion of `rowSoftmax`. -/
lemma rowSoftmax_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    rowSoftmax A = Matrix.of fun i j ↦ PaperLib.InformationTheory.softmax (A i) j := by rfl

/-- Entrywise evaluation of `rowSoftmax`. -/
@[simp, grind =]
lemma rowSoftmax_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rowSoftmax A i j = PaperLib.InformationTheory.softmax (A i) j := by rfl

/-- Every entry of `rowSoftmax A` is nonnegative. -/
theorem rowSoftmax_nonneg {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 ≤ rowSoftmax A i j :=
  PaperLib.InformationTheory.softmax_nonneg (A i) j

/-- Every entry of `rowSoftmax A` is strictly positive when `N ≠ 0`. -/
theorem rowSoftmax_pos {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    0 < rowSoftmax A i j :=
  PaperLib.InformationTheory.softmax_pos (A i) j

/-- Every entry of `rowSoftmax A` is at most `1`. -/
theorem rowSoftmax_le_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (i j : Fin N) :
    rowSoftmax A i j ≤ 1 :=
  PaperLib.InformationTheory.softmax_le_one (A i) j

/-- Each row of `rowSoftmax A` sums to `1` when `N ≠ 0`. -/
theorem sum_rowSoftmax {N : ℕ} [NeZero N] (A : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    ∑ j : Fin N, rowSoftmax A i j = 1 :=
  PaperLib.InformationTheory.sum_softmax (A i)

/-- The row-wise softmax of the zero matrix has every entry equal to `N⁻¹`. -/
theorem rowSoftmax_zero {N : ℕ} (i j : Fin N) :
    rowSoftmax (0 : Matrix (Fin N) (Fin N) ℝ) i j = (N : ℝ)⁻¹ := by
  simp [rowSoftmax_apply, PaperLib.InformationTheory.softmax_apply]

/-- Row-wise softmax is continuous on `Matrix (Fin N) (Fin N) ℝ` whenever `N ≠ 0`. -/
theorem continuous_rowSoftmax {N : ℕ} [NeZero N] : Continuous (rowSoftmax (N := N)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have hfn :
      (fun A : Matrix (Fin N) (Fin N) ℝ ↦ rowSoftmax A i j) =
        fun A ↦ Real.exp (A i j) / ∑ j' : Fin N, Real.exp (A i j') := by
    ext A
    rw [rowSoftmax_apply, PaperLib.InformationTheory.softmax_apply]
  rw [hfn]
  refine Continuous.div
    (Real.continuous_exp.comp ((continuous_apply j).comp (continuous_apply i)))
    (by fun_prop)
    fun A ↦ ne_of_gt (Finset.sum_pos (fun j' _ ↦ Real.exp_pos (A i j')) Finset.univ_nonempty)

/-! ### Entrywise Matrix Max-Norm -/

/-- Entrywise maximum absolute value (`ℓ^∞` norm) of a finite real matrix. -/
noncomputable def matrixMaxNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) : ℝ :=
  ↑(Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊)

/-- Definitional expansion of `matrixMaxNorm`. -/
lemma matrixMaxNorm_def {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    matrixMaxNorm A = ↑(Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊) := by rfl

/-- The entrywise matrix max-norm is always nonnegative. -/
theorem matrixMaxNorm_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℝ) :
    0 ≤ matrixMaxNorm A := by
  rw [matrixMaxNorm_def]
  exact NNReal.coe_nonneg _

/-- The entrywise max-norm of the zero matrix is `0`. -/
@[simp]
theorem matrixMaxNorm_zero {ι κ : Type*} [Fintype ι] [Fintype κ] :
    matrixMaxNorm (0 : Matrix ι κ ℝ) = 0 := by
  simp [matrixMaxNorm_def]

/-- Every matrix entry is bounded in absolute value by `matrixMaxNorm`. -/
theorem abs_entry_le_matrixMaxNorm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (i : ι) (j : κ) : |A i j| ≤ matrixMaxNorm A := by
  rw [matrixMaxNorm_def, ← Real.norm_eq_abs, ← coe_nnNorm]
  exact_mod_cast Finset.le_sup (f := fun p : ι × κ ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

/-- For `B ≥ 0`, `matrixMaxNorm A ≤ B` iff every entry satisfies `|A i j| ≤ B`. -/
theorem matrixMaxNorm_le_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) {B : ℝ} (hB : 0 ≤ B) :
    matrixMaxNorm A ≤ B ↔ ∀ i j, |A i j| ≤ B := by
  constructor
  · intro hA i j
    exact (abs_entry_le_matrixMaxNorm A i j).trans hA
  · intro h
    rw [matrixMaxNorm_def]
    have hsup : (Finset.univ.sup fun p : ι × κ ↦ ‖A p.1 p.2‖₊) ≤ ⟨B, hB⟩ := by
      refine Finset.sup_le fun p _ ↦ NNReal.coe_le_coe.mp ?_
      change |(A p.1 p.2)| ≤ B
      exact h p.1 p.2
    exact NNReal.coe_le_coe.mpr hsup

/-- Triangle inequality for `matrixMaxNorm`. -/
theorem matrixMaxNorm_add_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A B : Matrix ι κ ℝ) :
    matrixMaxNorm (A + B) ≤ matrixMaxNorm A + matrixMaxNorm B := by
  rw [matrixMaxNorm_le_iff _ (add_nonneg (matrixMaxNorm_nonneg A) (matrixMaxNorm_nonneg B))]
  intro i j
  exact (abs_add_le (A i j) (B i j)).trans
    (add_le_add (abs_entry_le_matrixMaxNorm A i j) (abs_entry_le_matrixMaxNorm B i j))

/-- Finite-sum triangle inequality for `matrixMaxNorm`. -/
theorem matrixMaxNorm_sum_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix ι κ ℝ) :
    matrixMaxNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, matrixMaxNorm (f a) := by
  rw [matrixMaxNorm_le_iff _ (Finset.sum_nonneg fun a _ ↦ matrixMaxNorm_nonneg (f a))]
  intro i j
  rw [Matrix.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ ↦ abs_entry_le_matrixMaxNorm (f a) i j)

/-- Submultiplicative max-norm bound for matrix multiplication. -/
theorem matrixMaxNorm_mul_le {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) :
    matrixMaxNorm (A * B) ≤ (n : ℝ) * matrixMaxNorm A * matrixMaxNorm B := by
  have hnn : 0 ≤ (n : ℝ) * matrixMaxNorm A * matrixMaxNorm B :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (matrixMaxNorm_nonneg A))
      (matrixMaxNorm_nonneg B)
  rw [matrixMaxNorm_le_iff _ hnn]
  intro i j
  rw [Matrix.mul_apply]
  calc
    |∑ k : Fin n, A i k * B k j| ≤ ∑ k : Fin n, |A i k * B k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |A i k| * |B k j| := by simp_rw [abs_mul]
    _ ≤ ∑ _k : Fin n, matrixMaxNorm A * matrixMaxNorm B :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul (abs_entry_le_matrixMaxNorm A i k)
          (abs_entry_le_matrixMaxNorm B k j) (abs_nonneg _) (matrixMaxNorm_nonneg A)
    _ = (n : ℝ) * matrixMaxNorm A * matrixMaxNorm B := by simp [mul_assoc]

/-- Left multiplication by a row-stochastic matrix is nonexpansive in `matrixMaxNorm`. -/
theorem matrixMaxNorm_rowStochastic_mul_le {m n p : ℕ}
    {W : Matrix (Fin m) (Fin n) ℝ} (hW_nonneg : ∀ i k, 0 ≤ W i k)
    (hW_sum : ∀ i, ∑ k : Fin n, W i k = 1) (X : Matrix (Fin n) (Fin p) ℝ) :
    matrixMaxNorm (W * X) ≤ matrixMaxNorm X := by
  rw [matrixMaxNorm_le_iff _ (matrixMaxNorm_nonneg X)]
  intro i j
  rw [Matrix.mul_apply]
  calc
    |∑ k : Fin n, W i k * X k j| ≤ ∑ k : Fin n, |W i k * X k j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, W i k * |X k j| :=
      Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg (hW_nonneg i k)]
    _ ≤ ∑ k : Fin n, W i k * matrixMaxNorm X :=
      Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (abs_entry_le_matrixMaxNorm X k j) (hW_nonneg i k)
    _ = (∑ k : Fin n, W i k) * matrixMaxNorm X := by rw [← Finset.sum_mul]
    _ = matrixMaxNorm X := by rw [hW_sum i, one_mul]

/-! ### Residual Multi-Head Softmax Attention -/

/-- Single square-projection attention head with weight matrices `Q, K, V`. -/
@[ext]
structure ResidualMHAHead (dE : ℕ) where
  /-- Query projection matrix. -/
  Q : Matrix (Fin dE) (Fin dE) ℝ
  /-- Key projection matrix. -/
  K : Matrix (Fin dE) (Fin dE) ℝ
  /-- Value projection matrix. -/
  V : Matrix (Fin dE) (Fin dE) ℝ

namespace ResidualMHAHead

/-- Zero attention head with `Q = K = V = 0`. -/
instance instZero (dE : ℕ) : Zero (ResidualMHAHead dE) := ⟨⟨0, 0, 0⟩⟩

/-- Query matrix of the zero attention head is `0`. -/
@[simp] lemma zero_Q (dE : ℕ) : (0 : ResidualMHAHead dE).Q = 0 := by rfl

/-- Key matrix of the zero attention head is `0`. -/
@[simp] lemma zero_K (dE : ℕ) : (0 : ResidualMHAHead dE).K = 0 := by rfl

/-- Value matrix of the zero attention head is `0`. -/
@[simp] lemma zero_V (dE : ℕ) : (0 : ResidualMHAHead dE).V = 0 := by rfl

/-- Attention weight matrix `rowSoftmax ((1 / √dE) • (Z * Q * (Z * K)ᵀ))`. -/
noncomputable def attnWeights {N dE : ℕ} (h : ResidualMHAHead dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  rowSoftmax ((1 / Real.sqrt (dE : ℝ)) • (Z * h.Q * (Z * h.K)ᵀ))

/-- Definitional expansion of `ResidualMHAHead.attnWeights`. -/
lemma attnWeights_def {N dE : ℕ} (h : ResidualMHAHead dE) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    h.attnWeights Z = rowSoftmax ((1 / Real.sqrt (dE : ℝ)) • (Z * h.Q * (Z * h.K)ᵀ)) := by rfl

/-- Entrywise expansion of `ResidualMHAHead.attnWeights`. -/
@[simp]
lemma attnWeights_apply {N dE : ℕ} (h : ResidualMHAHead dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i j : Fin N) :
    h.attnWeights Z i j =
      PaperLib.InformationTheory.softmax
        (((Real.sqrt (dE : ℝ))⁻¹ • (Z * h.Q * (Z * h.K)ᵀ)) i) j := by
  simp [attnWeights_def, one_div]

/-- Single-head attention output `attnWeights Z * (Z * V)`. -/
noncomputable def eval {N dE : ℕ} (h : ResidualMHAHead dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  h.attnWeights Z * (Z * h.V)

/-- Definitional expansion of `ResidualMHAHead.eval`. -/
lemma eval_def {N dE : ℕ} (h : ResidualMHAHead dE) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    h.eval Z = h.attnWeights Z * (Z * h.V) := by rfl

/-- Entrywise expansion of `ResidualMHAHead.eval`. -/
lemma eval_apply {N dE : ℕ} (h : ResidualMHAHead dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    h.eval Z i j = (h.attnWeights Z * (Z * h.V)) i j := by rfl

/-- Entrywise parameter bound `|entry| ≤ B` for `Q`, `K`, and `V`. -/
def ParamBounded {dE : ℕ} (h : ResidualMHAHead dE) (B : ℝ) : Prop :=
  (∀ i j, |h.Q i j| ≤ B) ∧ (∀ i j, |h.K i j| ≤ B) ∧ (∀ i j, |h.V i j| ≤ B)

/-- Definitional expansion of `ResidualMHAHead.ParamBounded`. -/
lemma paramBounded_def {dE : ℕ} (h : ResidualMHAHead dE) (B : ℝ) :
    h.ParamBounded B =
      ((∀ i j, |h.Q i j| ≤ B) ∧ (∀ i j, |h.K i j| ≤ B) ∧ (∀ i j, |h.V i j| ≤ B)) := by rfl

/-- Characterization of `ResidualMHAHead.ParamBounded`. -/
@[simp]
lemma paramBounded_iff {dE : ℕ} (h : ResidualMHAHead dE) (B : ℝ) :
    h.ParamBounded B ↔
      (∀ i j, |h.Q i j| ≤ B) ∧ (∀ i j, |h.K i j| ≤ B) ∧ (∀ i j, |h.V i j| ≤ B) := by rfl

/-- When `Q = 0`, the attention weight matrix is uniform with every entry equal to `N⁻¹`. -/
theorem attnWeights_of_Q_eq_zero {N dE : ℕ} {h : ResidualMHAHead dE} (hQ : h.Q = 0)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i j : Fin N) :
    h.attnWeights Z i j = (N : ℝ)⁻¹ := by
  rw [attnWeights_def, hQ, Matrix.mul_zero, Matrix.zero_mul, smul_zero]
  exact rowSoftmax_zero i j

/-- When `Q = 0`, single-head attention uniformly averages the rows of `Z * V`. -/
theorem eval_of_Q_eq_zero {N dE : ℕ} {h : ResidualMHAHead dE} (hQ : h.Q = 0)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    h.eval Z i j = (N : ℝ)⁻¹ * ∑ k : Fin N, (Z * h.V) k j := by
  rw [eval_def, Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [attnWeights_of_Q_eq_zero hQ Z i k]

/-- When `V = 0`, single-head attention evaluates to `0`. -/
theorem eval_of_V_eq_zero {N dE : ℕ} {h : ResidualMHAHead dE} (hV : h.V = 0)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : h.eval Z = 0 := by
  rw [eval_def, hV, Matrix.mul_zero, Matrix.mul_zero]

/-- Max-norm bound on a single attention head output under `ParamBounded B`. -/
theorem matrixMaxNorm_eval_le {N dE : ℕ} [NeZero N] {h : ResidualMHAHead dE} {B : ℝ}
    (hB : 0 ≤ B) (hh : h.ParamBounded B) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    matrixMaxNorm (h.eval Z) ≤ (dE : ℝ) * B * matrixMaxNorm Z := by
  rw [eval_def]
  have hW_nn : ∀ i k, 0 ≤ h.attnWeights Z i k := fun i k ↦ by
    rw [attnWeights_def]; exact rowSoftmax_nonneg _ i k
  have hW_sum : ∀ i, ∑ k : Fin N, h.attnWeights Z i k = 1 := fun i ↦ by
    rw [attnWeights_def]; exact sum_rowSoftmax _ i
  have hV : matrixMaxNorm h.V ≤ B := (matrixMaxNorm_le_iff h.V hB).2 hh.2.2
  calc
    matrixMaxNorm (h.attnWeights Z * (Z * h.V))
        ≤ matrixMaxNorm (Z * h.V) :=
          matrixMaxNorm_rowStochastic_mul_le hW_nn hW_sum (Z * h.V)
    _ ≤ (dE : ℝ) * matrixMaxNorm Z * matrixMaxNorm h.V := matrixMaxNorm_mul_le Z h.V
    _ ≤ (dE : ℝ) * matrixMaxNorm Z * B :=
          mul_le_mul_of_nonneg_left hV
            (mul_nonneg (Nat.cast_nonneg dE) (matrixMaxNorm_nonneg Z))
    _ = (dE : ℝ) * B * matrixMaxNorm Z := by ring

/-- Attention weights depend continuously on `Z` whenever `N ≠ 0`. -/
theorem continuous_attnWeights {N dE : ℕ} [NeZero N] (h : ResidualMHAHead dE) :
    Continuous (h.attnWeights (N := N)) := by
  have hfn :
      (h.attnWeights (N := N)) =
        fun Z ↦ rowSoftmax ((1 / Real.sqrt (dE : ℝ)) • (Z * h.Q * (Z * h.K)ᵀ)) :=
    funext fun Z ↦ attnWeights_def h Z
  rw [hfn]
  have hQ : Continuous (fun Z : Matrix (Fin N) (Fin dE) ℝ ↦ Z * h.Q) :=
    continuous_id.matrix_mul continuous_const
  have hK : Continuous (fun Z : Matrix (Fin N) (Fin dE) ℝ ↦ (Z * h.K)ᵀ) :=
    (continuous_id.matrix_mul continuous_const).matrix_transpose
  exact continuous_rowSoftmax.comp ((hQ.matrix_mul hK).const_smul (1 / Real.sqrt (dE : ℝ)))

/-- Single-head attention output depends continuously on `Z` whenever `N ≠ 0`. -/
theorem continuous_eval {N dE : ℕ} [NeZero N] (h : ResidualMHAHead dE) :
    Continuous (h.eval (N := N)) := by
  have hfn : (h.eval (N := N)) = fun Z ↦ h.attnWeights Z * (Z * h.V) :=
    funext fun Z ↦ eval_def h Z
  rw [hfn]
  exact (h.continuous_attnWeights (N := N)).matrix_mul
    (continuous_id.matrix_mul continuous_const)

end ResidualMHAHead

/-- Multi-head attention layer summing `M` independent `ResidualMHAHead dE` heads. -/
@[ext]
structure ResidualMHA (M dE : ℕ) where
  /-- Family of `M` attention heads. -/
  heads : Fin M → ResidualMHAHead dE

namespace ResidualMHA

/-- Zero multi-head attention layer with every head equal to `0`. -/
instance instZero (M dE : ℕ) : Zero (ResidualMHA M dE) := ⟨⟨fun _ ↦ 0⟩⟩

/-- Every head of the zero multi-head attention layer is `0`. -/
@[simp] lemma zero_heads (M dE : ℕ) (m : Fin M) : (0 : ResidualMHA M dE).heads m = 0 := by rfl

/-- Multi-head attention evaluation `∑ m, (mha.heads m).eval Z`. -/
noncomputable def eval {N M dE : ℕ} (mha : ResidualMHA M dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  ∑ m : Fin M, (mha.heads m).eval Z

/-- Definitional expansion of `ResidualMHA.eval`. -/
lemma eval_def {N M dE : ℕ} (mha : ResidualMHA M dE) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    mha.eval Z = ∑ m : Fin M, (mha.heads m).eval Z := by rfl

/-- Entrywise expansion of `ResidualMHA.eval`. -/
lemma eval_apply {N M dE : ℕ} (mha : ResidualMHA M dE)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    mha.eval Z i j = ∑ m : Fin M, (mha.heads m).eval Z i j := by
  rw [eval_def, Matrix.sum_apply]

/-- Entrywise parameter bound `|entry| ≤ B` across all `M` attention heads. -/
def ParamBounded {M dE : ℕ} (mha : ResidualMHA M dE) (B : ℝ) : Prop :=
  ∀ m : Fin M, (mha.heads m).ParamBounded B

/-- Definitional expansion of `ResidualMHA.ParamBounded`. -/
lemma paramBounded_def {M dE : ℕ} (mha : ResidualMHA M dE) (B : ℝ) :
    mha.ParamBounded B = ∀ m : Fin M, (mha.heads m).ParamBounded B := by rfl

/-- Characterization of `ResidualMHA.ParamBounded`. -/
lemma paramBounded_iff {M dE : ℕ} (mha : ResidualMHA M dE) (B : ℝ) :
    mha.ParamBounded B ↔ ∀ m : Fin M, (mha.heads m).ParamBounded B := by rfl

/-- Evaluating the zero multi-head attention layer yields the zero matrix. -/
@[simp]
theorem eval_zero {N M dE : ℕ} (Z : Matrix (Fin N) (Fin dE) ℝ) :
    (0 : ResidualMHA M dE).eval Z = 0 := by
  rw [eval_def]
  exact Finset.sum_eq_zero fun _ _ ↦ ResidualMHAHead.eval_of_V_eq_zero (ResidualMHAHead.zero_V dE) Z

/-- Max-norm bound on multi-head attention output under `ParamBounded B`. -/
theorem matrixMaxNorm_eval_le {N M dE : ℕ} [NeZero N] {mha : ResidualMHA M dE} {B : ℝ}
    (hB : 0 ≤ B) (hmha : mha.ParamBounded B) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    matrixMaxNorm (mha.eval Z) ≤ (M : ℝ) * (dE : ℝ) * B * matrixMaxNorm Z := by
  rw [eval_def]
  calc
    matrixMaxNorm (∑ m : Fin M, (mha.heads m).eval Z)
        ≤ ∑ m : Fin M, matrixMaxNorm ((mha.heads m).eval Z) :=
          matrixMaxNorm_sum_le Finset.univ _
    _ ≤ ∑ _m : Fin M, (dE : ℝ) * B * matrixMaxNorm Z :=
          Finset.sum_le_sum fun m _ ↦
            (mha.heads m).matrixMaxNorm_eval_le hB (hmha m) Z
    _ = (M : ℝ) * (dE : ℝ) * B * matrixMaxNorm Z := by simp [mul_assoc]

/-- Multi-head attention evaluation is continuous whenever `N ≠ 0`. -/
theorem continuous_eval {N M dE : ℕ} [NeZero N] (mha : ResidualMHA M dE) :
    Continuous (mha.eval (N := N)) := by
  have hfn : (mha.eval (N := N)) = fun Z ↦ ∑ m : Fin M, (mha.heads m).eval Z :=
    funext fun Z ↦ eval_def mha Z
  rw [hfn]
  have hhead : ∀ m : Fin M, Continuous ((mha.heads m).eval (N := N)) := fun m ↦
    (mha.heads m).continuous_eval (N := N)
  fun_prop

end ResidualMHA

/-! ### Row-wise Two-Layer ReLU Feed-Forward Sublayer -/

/-- Row-wise two-layer ReLU feed-forward network acting independently on each token row. -/
@[ext]
structure RowwiseReLUFFN (dE dFFN : ℕ) where
  /-- First linear weight matrix (`dE × dFFN`). -/
  W1 : Matrix (Fin dE) (Fin dFFN) ℝ
  /-- Second linear weight matrix (`dFFN × dE`). -/
  W2 : Matrix (Fin dFFN) (Fin dE) ℝ
  /-- Hidden-layer bias vector. -/
  b1 : Fin dFFN → ℝ
  /-- Output-layer bias vector. -/
  b2 : Fin dE → ℝ

namespace RowwiseReLUFFN

/-- Zero feed-forward network with all weights and biases equal to `0`. -/
instance instZero (dE dFFN : ℕ) : Zero (RowwiseReLUFFN dE dFFN) := ⟨⟨0, 0, 0, 0⟩⟩

/-- First weight matrix of the zero FFN is `0`. -/
@[simp] lemma zero_W1 (dE dFFN : ℕ) : (0 : RowwiseReLUFFN dE dFFN).W1 = 0 := by rfl

/-- Second weight matrix of the zero FFN is `0`. -/
@[simp] lemma zero_W2 (dE dFFN : ℕ) : (0 : RowwiseReLUFFN dE dFFN).W2 = 0 := by rfl

/-- Hidden bias vector of the zero FFN is `0`. -/
@[simp] lemma zero_b1 (dE dFFN : ℕ) : (0 : RowwiseReLUFFN dE dFFN).b1 = 0 := by rfl

/-- Output bias vector of the zero FFN is `0`. -/
@[simp] lemma zero_b2 (dE dFFN : ℕ) : (0 : RowwiseReLUFFN dE dFFN).b2 = 0 := by rfl

/-- Evaluate a `RowwiseReLUFFN` on a token matrix `Z : Matrix (Fin N) (Fin dE) ℝ`. -/
def eval {N dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  Matrix.of (fun i k ↦ relu ((Z * ffn.W1) i k + ffn.b1 k)) * ffn.W2 +
    Matrix.of (fun _ j ↦ ffn.b2 j)

/-- Definitional expansion of `RowwiseReLUFFN.eval`. -/
lemma eval_def {N dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    ffn.eval Z =
      Matrix.of (fun i k ↦ relu ((Z * ffn.W1) i k + ffn.b1 k)) * ffn.W2 +
        Matrix.of (fun _ j ↦ ffn.b2 j) := by rfl

/-- Entrywise expansion of `RowwiseReLUFFN.eval`. -/
lemma eval_apply {N dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    ffn.eval Z i j =
      (Matrix.of (fun r k ↦ relu ((Z * ffn.W1) r k + ffn.b1 k)) * ffn.W2) i j +
        ffn.b2 j := by rfl

/-- Entrywise parameter bound `|entry| ≤ B` for `W1`, `W2`, `b1`, and `b2`. -/
def ParamBounded {dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN) (B : ℝ) : Prop :=
  (∀ i k, |ffn.W1 i k| ≤ B) ∧ (∀ k j, |ffn.W2 k j| ≤ B) ∧
    (∀ k, |ffn.b1 k| ≤ B) ∧ (∀ j, |ffn.b2 j| ≤ B)

/-- Definitional expansion of `RowwiseReLUFFN.ParamBounded`. -/
lemma paramBounded_def {dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN) (B : ℝ) :
    ffn.ParamBounded B =
      ((∀ i k, |ffn.W1 i k| ≤ B) ∧ (∀ k j, |ffn.W2 k j| ≤ B) ∧
        (∀ k, |ffn.b1 k| ≤ B) ∧ (∀ j, |ffn.b2 j| ≤ B)) := by rfl

/-- Characterization of `RowwiseReLUFFN.ParamBounded`. -/
@[simp]
lemma paramBounded_iff {dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN) (B : ℝ) :
    ffn.ParamBounded B ↔
      (∀ i k, |ffn.W1 i k| ≤ B) ∧ (∀ k j, |ffn.W2 k j| ≤ B) ∧
        (∀ k, |ffn.b1 k| ≤ B) ∧ (∀ j, |ffn.b2 j| ≤ B) := by rfl

/-- Evaluating the zero row-wise ReLU FFN yields the zero matrix. -/
@[simp]
theorem eval_zero {N dE dFFN : ℕ} (Z : Matrix (Fin N) (Fin dE) ℝ) :
    (0 : RowwiseReLUFFN dE dFFN).eval Z = 0 := by
  ext i j
  simp [eval_def]

/-- Max-norm bound on `RowwiseReLUFFN.eval` under `ParamBounded B`. -/
theorem matrixMaxNorm_eval_le {N dE dFFN : ℕ} {ffn : RowwiseReLUFFN dE dFFN} {B : ℝ}
    (hB : 0 ≤ B) (hffn : ffn.ParamBounded B) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    matrixMaxNorm (ffn.eval Z) ≤
      (dFFN : ℝ) * B * ((dE : ℝ) * B * matrixMaxNorm Z + B) + B := by
  rw [eval_def]
  set U : Matrix (Fin N) (Fin dFFN) ℝ :=
    Matrix.of fun i k ↦ relu ((Z * ffn.W1) i k + ffn.b1 k)
  set C : Matrix (Fin N) (Fin dE) ℝ := Matrix.of fun _ j ↦ ffn.b2 j
  have hW1 : matrixMaxNorm ffn.W1 ≤ B := (matrixMaxNorm_le_iff ffn.W1 hB).2 hffn.1
  have hW2 : matrixMaxNorm ffn.W2 ≤ B := (matrixMaxNorm_le_iff ffn.W2 hB).2 hffn.2.1
  have hC : matrixMaxNorm C ≤ B := (matrixMaxNorm_le_iff C hB).2 fun _ j ↦ hffn.2.2.2 j
  have hUrhs : 0 ≤ (dE : ℝ) * B * matrixMaxNorm Z + B :=
    add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg dE) hB) (matrixMaxNorm_nonneg Z)) hB
  have hU : matrixMaxNorm U ≤ (dE : ℝ) * B * matrixMaxNorm Z + B := by
    rw [matrixMaxNorm_le_iff U hUrhs]
    intro i k
    have hrelu_le : |relu ((Z * ffn.W1) i k + ffn.b1 k)| ≤ |(Z * ffn.W1) i k + ffn.b1 k| := by
      rw [abs_of_nonneg (relu_nonneg _), relu_def]
      exact max_le (le_abs_self _) (abs_nonneg _)
    calc
      |U i k| ≤ |(Z * ffn.W1) i k + ffn.b1 k| := hrelu_le
      _ ≤ |(Z * ffn.W1) i k| + |ffn.b1 k| := abs_add_le _ _
      _ ≤ matrixMaxNorm (Z * ffn.W1) + B :=
            add_le_add (abs_entry_le_matrixMaxNorm (Z * ffn.W1) i k) (hffn.2.2.1 k)
      _ ≤ (dE : ℝ) * matrixMaxNorm Z * matrixMaxNorm ffn.W1 + B := by
            have := matrixMaxNorm_mul_le Z ffn.W1; linarith
      _ ≤ (dE : ℝ) * matrixMaxNorm Z * B + B := by
            have h1 := mul_le_mul_of_nonneg_left hW1
              (mul_nonneg (Nat.cast_nonneg dE) (matrixMaxNorm_nonneg Z))
            linarith
      _ = (dE : ℝ) * B * matrixMaxNorm Z + B := by ring
  have hUW2 :
      matrixMaxNorm (U * ffn.W2) ≤
        (dFFN : ℝ) * B * ((dE : ℝ) * B * matrixMaxNorm Z + B) := by
    calc
      matrixMaxNorm (U * ffn.W2)
          ≤ (dFFN : ℝ) * matrixMaxNorm U * matrixMaxNorm ffn.W2 := matrixMaxNorm_mul_le U ffn.W2
      _ ≤ (dFFN : ℝ) * ((dE : ℝ) * B * matrixMaxNorm Z + B) * B :=
            mul_le_mul (mul_le_mul_of_nonneg_left hU (Nat.cast_nonneg dFFN)) hW2
              (matrixMaxNorm_nonneg ffn.W2) (mul_nonneg (Nat.cast_nonneg dFFN) hUrhs)
      _ = (dFFN : ℝ) * B * ((dE : ℝ) * B * matrixMaxNorm Z + B) := by ring
  exact (matrixMaxNorm_add_le (U * ffn.W2) C).trans (add_le_add hUW2 hC)

/-- Row-wise ReLU FFN evaluation is continuous in the input token matrix `Z`. -/
theorem continuous_eval {N dE dFFN : ℕ} (ffn : RowwiseReLUFFN dE dFFN) :
    Continuous (ffn.eval (N := N)) := by
  have hfn :
      (ffn.eval (N := N)) =
        fun Z ↦
          Matrix.of (fun i k ↦ relu ((Z * ffn.W1) i k + ffn.b1 k)) * ffn.W2 +
            Matrix.of (fun _ j ↦ ffn.b2 j) :=
    funext fun Z ↦ eval_def ffn Z
  rw [hfn]
  have hrelu_cont : Continuous relu := by
    have hEq : relu = fun x : ℝ ↦ max x 0 := funext relu_def
    rw [hEq]; exact continuous_id.max continuous_const
  have hZW1 : Continuous (fun Z : Matrix (Fin N) (Fin dE) ℝ ↦ Z * ffn.W1) :=
    continuous_id.matrix_mul continuous_const
  have hhidden :
      Continuous
        (fun Z : Matrix (Fin N) (Fin dE) ℝ ↦
          Matrix.of fun i k ↦ relu ((Z * ffn.W1) i k + ffn.b1 k)) :=
    continuous_pi fun i ↦ continuous_pi fun k ↦
      hrelu_cont.comp
        ((((continuous_apply k).comp (continuous_apply i)).comp hZW1).add continuous_const)
  exact (hhidden.matrix_mul continuous_const).add continuous_const

end RowwiseReLUFFN

/-! ### Residual Transformer Block and Stack -/

/-- Residual transformer block combining multi-head softmax attention and a row-wise ReLU FFN,
each wrapped in a residual skip connection. -/
@[ext]
structure ResidualSoftmaxBlock (M dE dFFN : ℕ) where
  /-- Multi-head self-attention sublayer. -/
  mha : ResidualMHA M dE
  /-- Row-wise two-layer ReLU feed-forward sublayer. -/
  ffn : RowwiseReLUFFN dE dFFN

namespace ResidualSoftmaxBlock

/-- Zero transformer block whose attention and FFN parameters are all `0`. -/
instance instZero (M dE dFFN : ℕ) : Zero (ResidualSoftmaxBlock M dE dFFN) := ⟨⟨0, 0⟩⟩

/-- Attention sublayer of the zero transformer block is `0`. -/
@[simp] lemma zero_mha (M dE dFFN : ℕ) : (0 : ResidualSoftmaxBlock M dE dFFN).mha = 0 := by rfl

/-- FFN sublayer of the zero transformer block is `0`. -/
@[simp] lemma zero_ffn (M dE dFFN : ℕ) : (0 : ResidualSoftmaxBlock M dE dFFN).ffn = 0 := by rfl

/-- Attention residual state `H = Z + mha.eval Z`. -/
noncomputable def attnResidual {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  Z + blk.mha.eval Z

/-- Definitional expansion of `ResidualSoftmaxBlock.attnResidual`. -/
lemma attnResidual_def {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : blk.attnResidual Z = Z + blk.mha.eval Z := by rfl

/-- Entrywise expansion of `ResidualSoftmaxBlock.attnResidual`. -/
lemma attnResidual_apply {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    blk.attnResidual Z i j = Z i j + blk.mha.eval Z i j := by rfl

/-- Full block evaluation `H + ffn.eval H` where `H = Z + mha.eval Z`. -/
noncomputable def eval {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  let H := blk.attnResidual Z
  H + blk.ffn.eval H

/-- Definitional expansion of `ResidualSoftmaxBlock.eval`. -/
lemma eval_def {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) :
    blk.eval Z = blk.attnResidual Z + blk.ffn.eval (blk.attnResidual Z) := by rfl

/-- Entrywise expansion of `ResidualSoftmaxBlock.eval`. -/
lemma eval_apply {N M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    blk.eval Z i j = blk.attnResidual Z i j + blk.ffn.eval (blk.attnResidual Z) i j := by rfl

/-- Entrywise parameter bound `|entry| ≤ B` on both sublayers. -/
def ParamBounded {M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN) (B : ℝ) : Prop :=
  blk.mha.ParamBounded B ∧ blk.ffn.ParamBounded B

/-- Definitional expansion of `ResidualSoftmaxBlock.ParamBounded`. -/
lemma paramBounded_def {M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN) (B : ℝ) :
    blk.ParamBounded B = (blk.mha.ParamBounded B ∧ blk.ffn.ParamBounded B) := by rfl

/-- Characterization of `ResidualSoftmaxBlock.ParamBounded`. -/
lemma paramBounded_iff {M dE dFFN : ℕ} (blk : ResidualSoftmaxBlock M dE dFFN) (B : ℝ) :
    blk.ParamBounded B ↔ blk.mha.ParamBounded B ∧ blk.ffn.ParamBounded B := by rfl

/-- Evaluating the zero residual transformer block acts as the identity map. -/
@[simp]
theorem eval_zero {N M dE dFFN : ℕ} (Z : Matrix (Fin N) (Fin dE) ℝ) :
    (0 : ResidualSoftmaxBlock M dE dFFN).eval Z = Z := by
  simp [eval_def, attnResidual_def]

/-- Max-norm bound on the intermediate attention residual state `H = Z + mha.eval Z`. -/
theorem matrixMaxNorm_attnResidual_le {N M dE dFFN : ℕ} [NeZero N]
    {blk : ResidualSoftmaxBlock M dE dFFN} {B : ℝ}
    (hB : 0 ≤ B) (hblk : blk.ParamBounded B) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    matrixMaxNorm (blk.attnResidual Z) ≤ (1 + (M : ℝ) * (dE : ℝ) * B) * matrixMaxNorm Z := by
  rw [attnResidual_def]
  have hmha := blk.mha.matrixMaxNorm_eval_le hB hblk.1 Z
  have hadd := matrixMaxNorm_add_le Z (blk.mha.eval Z)
  linarith

/-- Max-norm hidden-state growth bound across a full residual transformer block. -/
theorem matrixMaxNorm_eval_le {N M dE dFFN : ℕ} [NeZero N]
    {blk : ResidualSoftmaxBlock M dE dFFN} {B : ℝ}
    (hB : 0 ≤ B) (hblk : blk.ParamBounded B) (Z : Matrix (Fin N) (Fin dE) ℝ) :
    matrixMaxNorm (blk.eval Z) ≤
      (1 + (dFFN : ℝ) * (dE : ℝ) * B ^ 2) * (1 + (M : ℝ) * (dE : ℝ) * B) *
          matrixMaxNorm Z +
        (dFFN : ℝ) * B ^ 2 + B := by
  rw [eval_def]
  set H := blk.attnResidual Z
  have hH := blk.matrixMaxNorm_attnResidual_le hB hblk Z
  have hffn := blk.ffn.matrixMaxNorm_eval_le hB hblk.2 H
  have hadd := matrixMaxNorm_add_le H (blk.ffn.eval H)
  have hcoeff : 0 ≤ 1 + (dFFN : ℝ) * (dE : ℝ) * B ^ 2 := by positivity
  calc
    matrixMaxNorm (H + blk.ffn.eval H)
        ≤ (1 + (dFFN : ℝ) * (dE : ℝ) * B ^ 2) * matrixMaxNorm H +
            (dFFN : ℝ) * B ^ 2 + B := by linarith
    _ ≤ (1 + (dFFN : ℝ) * (dE : ℝ) * B ^ 2) *
            ((1 + (M : ℝ) * (dE : ℝ) * B) * matrixMaxNorm Z) +
          (dFFN : ℝ) * B ^ 2 + B := by gcongr
    _ = (1 + (dFFN : ℝ) * (dE : ℝ) * B ^ 2) * (1 + (M : ℝ) * (dE : ℝ) * B) *
            matrixMaxNorm Z +
          (dFFN : ℝ) * B ^ 2 + B := by ring

/-- The attention residual map `Z ↦ Z + mha.eval Z` is continuous whenever `N ≠ 0`. -/
theorem continuous_attnResidual {N M dE dFFN : ℕ} [NeZero N]
    (blk : ResidualSoftmaxBlock M dE dFFN) :
    Continuous (blk.attnResidual (N := N)) := by
  have hfn : (blk.attnResidual (N := N)) = fun Z ↦ Z + blk.mha.eval Z :=
    funext fun Z ↦ attnResidual_def blk Z
  rw [hfn]
  exact continuous_id.add (blk.mha.continuous_eval (N := N))

/-- Full residual transformer block evaluation is continuous whenever `N ≠ 0`. -/
theorem continuous_eval {N M dE dFFN : ℕ} [NeZero N]
    (blk : ResidualSoftmaxBlock M dE dFFN) :
    Continuous (blk.eval (N := N)) := by
  have hfn :
      (blk.eval (N := N)) =
        fun Z ↦ blk.attnResidual Z + blk.ffn.eval (blk.attnResidual Z) :=
    funext fun Z ↦ eval_def blk Z
  rw [hfn]
  have hH := blk.continuous_attnResidual (N := N)
  exact hH.add ((blk.ffn.continuous_eval (N := N)).comp hH)

end ResidualSoftmaxBlock

/-- An `L`-layer residual transformer stacking `L` blocks sequentially. -/
@[ext]
structure ResidualTransformer (M dE dFFN L : ℕ) where
  /-- Indexed family of `L` blocks, applied in order `0, 1, …, L - 1`. -/
  blocks : Fin L → ResidualSoftmaxBlock M dE dFFN

namespace ResidualTransformer

/-- Zero `L`-layer transformer with every block equal to `0`. -/
instance instZero (M dE dFFN L : ℕ) : Zero (ResidualTransformer M dE dFFN L) :=
  ⟨⟨fun _ ↦ 0⟩⟩

/-- Every block of the zero transformer is `0`. -/
@[simp]
lemma zero_blocks (M dE dFFN L : ℕ) (l : Fin L) :
    (0 : ResidualTransformer M dE dFFN L).blocks l = 0 := by rfl

/-- Evaluate an `L`-layer residual transformer by left-folding blocks `0, 1, …, L - 1`. -/
noncomputable def eval {N M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : Matrix (Fin N) (Fin dE) ℝ :=
  Fin.foldl L (fun acc l ↦ (tf.blocks l).eval acc) Z

/-- Definitional expansion of `ResidualTransformer.eval`. -/
lemma eval_def {N M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L)
    (Z : Matrix (Fin N) (Fin dE) ℝ) :
    tf.eval Z = Fin.foldl L (fun acc l ↦ (tf.blocks l).eval acc) Z := by rfl

/-- Entrywise expansion of `ResidualTransformer.eval`. -/
lemma eval_apply {N M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L)
    (Z : Matrix (Fin N) (Fin dE) ℝ) (i : Fin N) (j : Fin dE) :
    tf.eval Z i j = Fin.foldl L (fun acc l ↦ (tf.blocks l).eval acc) Z i j := by rfl

/-- Entrywise parameter bound `|entry| ≤ B` across all `L` transformer blocks. -/
def ParamBounded {M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L) (B : ℝ) : Prop :=
  ∀ l : Fin L, (tf.blocks l).ParamBounded B

/-- Definitional expansion of `ResidualTransformer.ParamBounded`. -/
lemma paramBounded_def {M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L) (B : ℝ) :
    tf.ParamBounded B = ∀ l : Fin L, (tf.blocks l).ParamBounded B := by rfl

/-- Characterization of `ResidualTransformer.ParamBounded`. -/
lemma paramBounded_iff {M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN L) (B : ℝ) :
    tf.ParamBounded B ↔ ∀ l : Fin L, (tf.blocks l).ParamBounded B := by rfl

/-- A depth-`0` residual transformer acts as the identity map. -/
@[simp]
theorem eval_zero_depth {N M dE dFFN : ℕ} (tf : ResidualTransformer M dE dFFN 0)
    (Z : Matrix (Fin N) (Fin dE) ℝ) : tf.eval Z = Z := by
  rw [eval_def, Fin.foldl_zero]

/-- Depth-`(L + 1)` evaluation applies the last block to the output of the first `L` blocks. -/
theorem eval_succ {N M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN (L + 1))
    (Z : Matrix (Fin N) (Fin dE) ℝ) :
    tf.eval Z =
      (tf.blocks (Fin.last L)).eval
        ((ResidualTransformer.mk (fun l : Fin L ↦ tf.blocks l.castSucc)).eval Z) := by
  rw [eval_def, eval_def, Fin.foldl_succ_last]

/-- Depth-`(L + 1)` evaluation first applies block `0`, then the remaining `L` blocks. -/
theorem eval_succ_zero {N M dE dFFN L : ℕ} (tf : ResidualTransformer M dE dFFN (L + 1))
    (Z : Matrix (Fin N) (Fin dE) ℝ) :
    tf.eval Z =
      (ResidualTransformer.mk (fun l : Fin L ↦ tf.blocks l.succ)).eval
        ((tf.blocks 0).eval Z) := by
  rw [eval_def, eval_def, Fin.foldl_succ]

/-- The zero `L`-layer residual transformer acts as the identity map for every depth `L`. -/
@[simp]
theorem eval_zero {N M dE dFFN L : ℕ} (Z : Matrix (Fin N) (Fin dE) ℝ) :
    (0 : ResidualTransformer M dE dFFN L).eval Z = Z := by
  induction L with
  | zero => exact eval_zero_depth 0 Z
  | succ L ih =>
    rw [eval_succ]
    have hinit :
        ResidualTransformer.mk
          (fun l : Fin L ↦ (0 : ResidualTransformer M dE dFFN (L + 1)).blocks l.castSucc) =
          (0 : ResidualTransformer M dE dFFN L) := by
      ext l : 2; rfl
    rw [hinit, ih, zero_blocks, ResidualSoftmaxBlock.eval_zero]

/-- Every `L`-layer residual transformer evaluation map is continuous whenever `N ≠ 0`. -/
theorem continuous_eval {N M dE dFFN L : ℕ} [NeZero N]
    (tf : ResidualTransformer M dE dFFN L) : Continuous (tf.eval (N := N)) := by
  induction L with
  | zero =>
    have hfn : (tf.eval (N := N)) = id := funext fun Z ↦ eval_zero_depth tf Z
    rw [hfn]; exact continuous_id
  | succ L ih =>
    let tfInit : ResidualTransformer M dE dFFN L := ⟨fun l ↦ tf.blocks l.castSucc⟩
    have hfn : (tf.eval (N := N)) = fun Z ↦ (tf.blocks (Fin.last L)).eval (tfInit.eval Z) :=
      funext fun Z ↦ eval_succ tf Z
    rw [hfn]
    exact ((tf.blocks (Fin.last L)).continuous_eval (N := N)).comp (ih tfInit)

/-- Every `L`-layer residual transformer evaluation map is Borel measurable whenever `N ≠ 0`. -/
theorem measurable_eval {N M dE dFFN L : ℕ} [NeZero N]
    (tf : ResidualTransformer M dE dFFN L) : Measurable (tf.eval (N := N)) :=
  (tf.continuous_eval (N := N)).measurable

end ResidualTransformer

end NeuralNetwork
