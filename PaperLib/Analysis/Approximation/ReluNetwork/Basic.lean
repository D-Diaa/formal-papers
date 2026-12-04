module

public import PaperLib.Analysis.Approximation.BarronRidge
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Card

/-!
# Deep ReLU Neural Networks: Core Parameters, Evaluation, and Row-Zeroing

Develops the core reusable infrastructure for deep feedforward ReLU neural networks following
Schmidt-Hieber (2020) and Lee–Kwon–Chae (2022):

1. **Vector ReLU activation (`reluVec`)**: coordinatewise shifted activation
   `z ↦ (Real.relu (z i - v i))_i` on `Fin r → ℝ`, continuity, and `1`-Lipschitz bounds in
   both the state `z` and shift `v` with respect to the supremum metric.
2. **Architectures, parameters, and evaluation (`Params`, `layerEval`, `eval`)**: parameter tuples
   with depth `L`, width profile `p : Fin (L + 2) → ℕ`, weight matrices `W_j`, and hidden shifts
   `v_j`; forward evaluation via `Fin.induction` with `0`-layer linear and `(L + 1)`-layer
   inductive decompositions (`initParams`, `tailParams`), continuity, explicit supremum-metric
   Lipschitz constants (`matrixOpNorm`, `evalLipschitz`), and box bounds (`layerBoxBound`,
   `abs_eval_le`).
3. **Sparsity, weight bounds, and function classes (`matrixSparsity`, `vecSparsity`,
   `hiddenSparsity`, `totalSparsity`, `IsWeightBounded`, `networkClass`, `totalNetworkClass`)**:
   entrywise $\ell^0$ counts, $\ell^\infty$ parameter bounds, bounded/unbounded ReLU network
   classes, and the row-zeroing lemma (`exists_params_eq_eval_totalSparsity_le`) bounding total
   sparsity by `(p 0 + 1) * s` when `1 ≤ L`.

## Main declarations

* `ReluNetwork.reluVec`, `ReluNetwork.continuous_reluVec`, `ReluNetwork.lipschitzWith_reluVec`,
  `ReluNetwork.lipschitzWith_reluVec_shift`.
* `ReluNetwork.Params`, `ReluNetwork.zeroParams`, `ReluNetwork.layerEval`, `ReluNetwork.eval`,
  `ReluNetwork.eval_zero`, `ReluNetwork.eval_succ`, `ReluNetwork.eval_tail`,
  `ReluNetwork.continuous_eval`, `ReluNetwork.matrixOpNorm`, `ReluNetwork.evalLipschitz`,
  `ReluNetwork.lipschitzWith_eval`, `ReluNetwork.layerBoxBound`, `ReluNetwork.abs_eval_le`.
* `ReluNetwork.matrixSparsity`, `ReluNetwork.vecSparsity`, `ReluNetwork.hiddenSparsity`,
  `ReluNetwork.totalSparsity`, `ReluNetwork.IsWeightBounded`, `ReluNetwork.networkClass`,
  `ReluNetwork.totalNetworkClass`, `ReluNetwork.unboundedNetworkClass`,
  `ReluNetwork.exists_params_eq_eval_totalSparsity_le`,
  `ReluNetwork.networkClass_subset_totalNetworkClass`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace ReluNetwork

/-! ### 1. Dimension Transport and Block Matrix Primitives -/

section Helpers

/-- Transport a real vector across a provably equal `Fin` dimension. -/
def castVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) : Fin n → ℝ :=
  v ∘ Fin.cast h.symm

@[simp, grind =] theorem castVec_apply {m n : ℕ} (h : m = n) (v : Fin m → ℝ) (i : Fin n) :
    castVec h v i = v (Fin.cast h.symm i) := rfl

@[simp] theorem castVec_rfl {m : ℕ} (v : Fin m → ℝ) : castVec rfl v = v := rfl

theorem castVec_castVec {m n k : ℕ} (h₁ : m = n) (h₂ : n = k) (v : Fin m → ℝ) :
    castVec h₂ (castVec h₁ v) = castVec (h₁.trans h₂) v := rfl

/-- Transport a real matrix across provably equal `Fin` row and column dimensions. -/
def castMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) : Matrix (Fin m₂) (Fin n₂) ℝ :=
  Matrix.of fun i k ↦ W (Fin.cast hm.symm i) (Fin.cast hn.symm k)

@[simp, grind =] theorem castMatrix_apply {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (i : Fin m₂) (k : Fin n₂) :
    castMatrix hm hn W i k = W (Fin.cast hm.symm i) (Fin.cast hn.symm k) := rfl

theorem castMatrix_mulVec_castVec {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₁ → ℝ) :
    (castMatrix hm hn W).mulVec (castVec hn v) = castVec hm (W.mulVec v) := by
  ext i
  simp only [Matrix.mulVec_apply_eq_sum, castMatrix_apply, castVec_apply]
  exact Fintype.sum_equiv (Fin.castOrderIso hn.symm).toEquiv _ _ fun _ ↦ rfl

theorem castMatrix_mulVec {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) (v : Fin n₂ → ℝ) :
    (castMatrix hm hn W).mulVec v = castVec hm (W.mulVec (castVec hn.symm v)) := by
  simpa [castVec_castVec, castVec_rfl] using castMatrix_mulVec_castVec hm hn W (castVec hn.symm v)

/-- Vertical stacking of two matrices with the same number of columns. -/
def stackMatrix {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin n) ℝ :=
  Matrix.of (Fin.addCases (fun i k ↦ A i k) (fun i k ↦ B i k))

theorem stackMatrix_mulVec {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (v : Fin n → ℝ) :
    (stackMatrix A B).mulVec v = Fin.append (A.mulVec v) (B.mulVec v) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [stackMatrix, Matrix.mulVec_apply_eq_sum]

@[simp, grind =] theorem stackMatrix_apply_left {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₁) (k : Fin n) :
    stackMatrix A B (Fin.castAdd m₂ i) k = A i k := by
  simp [stackMatrix]

@[simp, grind =] theorem stackMatrix_apply_right {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) (i : Fin m₂) (k : Fin n) :
    stackMatrix A B (Fin.natAdd m₁ i) k = B i k := by
  simp [stackMatrix]

/-- Horizontal concatenation of two matrices with the same number of rows. -/
def rowConcatMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) : Matrix (Fin m) (Fin (n₁ + n₂)) ℝ :=
  Matrix.of (fun i ↦ Fin.addCases (A i) (B i))

theorem rowConcatMatrix_mulVec {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    (rowConcatMatrix A B).mulVec (Fin.append u v) = A.mulVec u + B.mulVec v := by
  ext i
  simp only [Pi.add_apply, Matrix.mulVec_apply_eq_sum, rowConcatMatrix, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by simp

@[simp, grind =] theorem rowConcatMatrix_apply_left {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (k : Fin n₁) :
    rowConcatMatrix A B i (Fin.castAdd n₂ k) = A i k := by
  simp [rowConcatMatrix]

@[simp, grind =] theorem rowConcatMatrix_apply_right {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) (i : Fin m) (k : Fin n₂) :
    rowConcatMatrix A B i (Fin.natAdd n₁ k) = B i k := by
  simp [rowConcatMatrix]

/-- Block-diagonal matrix with blocks `A` and `B`. -/
def blockDiagMatrix {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) : Matrix (Fin (m₁ + m₂)) (Fin (n₁ + n₂)) ℝ :=
  Matrix.of (Fin.addCases (fun i ↦ Fin.addCases (A i) (fun _ ↦ 0))
    (fun i ↦ Fin.addCases (fun _ ↦ 0) (B i)))

theorem blockDiagMatrix_mulVec {m₁ m₂ n₁ n₂ : ℕ} (A : Matrix (Fin m₁) (Fin n₁) ℝ)
    (B : Matrix (Fin m₂) (Fin n₂) ℝ) (u : Fin n₁ → ℝ) (v : Fin n₂ → ℝ) :
    (blockDiagMatrix A B).mulVec (Fin.append u v) = Fin.append (A.mulVec u) (B.mulVec v) := by
  ext i
  refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;>
    simp [blockDiagMatrix, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_add]

@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₁) (k : Fin n₁) :
    blockDiagMatrix A B (Fin.castAdd m₂ i) (Fin.castAdd n₂ k) = A i k := by
  simp [blockDiagMatrix]

@[simp, grind =] theorem blockDiagMatrix_apply_castAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₁) (k : Fin n₂) :
    blockDiagMatrix A B (Fin.castAdd m₂ i) (Fin.natAdd n₁ k) = 0 := by
  simp [blockDiagMatrix]

@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_castAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₂) (k : Fin n₁) :
    blockDiagMatrix A B (Fin.natAdd m₁ i) (Fin.castAdd n₂ k) = 0 := by
  simp [blockDiagMatrix]

@[simp, grind =] theorem blockDiagMatrix_apply_natAdd_natAdd {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ)
    (i : Fin m₂) (k : Fin n₂) :
    blockDiagMatrix A B (Fin.natAdd m₁ i) (Fin.natAdd n₁ k) = B i k := by
  simp [blockDiagMatrix]

end Helpers

/-! ### 2. Vector ReLU Activation -/

section ReluVec

/-- Coordinatewise shifted ReLU activation `z ↦ (Real.relu (z i - v i))_i` on `Fin r → ℝ`. -/
def reluVec {r : ℕ} (v z : Fin r → ℝ) : Fin r → ℝ := fun i ↦ Real.relu (z i - v i)

/-- Definitional expansion of `ReluNetwork.reluVec`. -/
theorem reluVec_def {r : ℕ} (v z : Fin r → ℝ) :
    reluVec v z = fun i ↦ Real.relu (z i - v i) := rfl

@[simp, grind =] theorem reluVec_apply {r : ℕ} (v z : Fin r → ℝ) (i : Fin r) :
    reluVec v z i = Real.relu (z i - v i) := rfl

/-- Every coordinate of `reluVec v z` is nonnegative. -/
theorem reluVec_nonneg {r : ℕ} (v z : Fin r → ℝ) (i : Fin r) : 0 ≤ reluVec v z i :=
  Real.relu_nonneg _

/-- Identity representation `reluVec 0 z - reluVec 0 (-z) = z`. -/
theorem reluVec_sub_reluVec_neg {r : ℕ} (z : Fin r → ℝ) :
    reluVec 0 z - reluVec 0 (-z) = z := by
  ext i; simp [Real.relu_sub_relu_neg]

/-- `reluVec` commutes with vector concatenation `Fin.append`. -/
theorem reluVec_append {r₁ r₂ : ℕ} (v₁ z₁ : Fin r₁ → ℝ) (v₂ z₂ : Fin r₂ → ℝ) :
    reluVec (Fin.append v₁ v₂) (Fin.append z₁ z₂) =
      Fin.append (reluVec v₁ z₁) (reluVec v₂ z₂) := by
  ext i; refine Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) i

theorem reluVec_castVec {m n : ℕ} (h : m = n) (v z : Fin m → ℝ) :
    reluVec (castVec h v) (castVec h z) = castVec h (reluVec v z) := rfl

/-- Coordinatewise Lipschitz bound
`|reluVec v₁ z₁ i - reluVec v₂ z₂ i| ≤ |z₁ i - z₂ i| + |v₁ i - v₂ i|`. -/
theorem abs_reluVec_sub_le {r : ℕ} (v₁ v₂ z₁ z₂ : Fin r → ℝ) (i : Fin r) :
    |reluVec v₁ z₁ i - reluVec v₂ z₂ i| ≤ |z₁ i - z₂ i| + |v₁ i - v₂ i| := by
  rw [reluVec_apply, reluVec_apply]
  refine (Real.abs_relu_sub_relu_le _ _).trans ?_
  rw [show (z₁ i - v₁ i) - (z₂ i - v₂ i) = (z₁ i - z₂ i) + (v₂ i - v₁ i) by ring]
  exact (abs_add_le _ _).trans_eq (by rw [abs_sub_comm (v₂ i) (v₁ i)])

/-- Supremum-metric distance bound
`dist (reluVec v₁ z₁) (reluVec v₂ z₂) ≤ dist z₁ z₂ + dist v₁ v₂`. -/
theorem dist_reluVec_le {r : ℕ} (v₁ v₂ z₁ z₂ : Fin r → ℝ) :
    dist (reluVec v₁ z₁) (reluVec v₂ z₂) ≤ dist z₁ z₂ + dist v₁ v₂ := by
  refine (dist_pi_le_iff (add_nonneg dist_nonneg dist_nonneg)).mpr fun i ↦ ?_
  rw [Real.dist_eq]
  exact (abs_reluVec_sub_le v₁ v₂ z₁ z₂ i).trans <| add_le_add
    (by simpa [Real.dist_eq] using dist_le_pi_dist z₁ z₂ i)
    (by simpa [Real.dist_eq] using dist_le_pi_dist v₁ v₂ i)

/-- `reluVec v` is `1`-Lipschitz with respect to the supremum metric on `Fin r → ℝ`. -/
theorem lipschitzWith_reluVec {r : ℕ} (v : Fin r → ℝ) : LipschitzWith 1 (reluVec v) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by simpa using dist_reluVec_le v v z₁ z₂

/-- As a function of the shift vector `v`, `v ↦ reluVec v z` is `1`-Lipschitz on `Fin r → ℝ`. -/
theorem lipschitzWith_reluVec_shift {r : ℕ} (z : Fin r → ℝ) :
    LipschitzWith 1 (fun v ↦ reluVec v z) :=
  LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ by simpa using dist_reluVec_le v₁ v₂ z z

/-- Joint continuity of `(v, z) ↦ reluVec v z`. -/
@[fun_prop] theorem continuous_reluVec_uncurry {r : ℕ} :
    Continuous (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ reluVec p.1 p.2) := by
  rw [show (fun p : (Fin r → ℝ) × (Fin r → ℝ) ↦ reluVec p.1 p.2) =
      fun p i ↦ Real.relu (p.2 i - p.1 i) from rfl]
  refine continuous_pi fun i ↦ Real.continuous_relu.comp ?_
  exact (continuous_apply i |>.comp continuous_snd).sub
    (continuous_apply i |>.comp continuous_fst)

/-- Continuity of `reluVec v` for fixed shift `v`. -/
@[fun_prop] theorem continuous_reluVec {r : ℕ} (v : Fin r → ℝ) : Continuous (reluVec v) :=
  (lipschitzWith_reluVec v).continuous

end ReluVec

/-! ### 3. Parameters, Layer Evaluation, and Network Evaluation -/

section ParametersAndEval

/-- Parameters of a depth-`L` feedforward ReLU neural network with layer width profile
`p : Fin (L + 2) → ℕ`. `L = 0` corresponds to a purely linear map `W₀ z`, while `L ≥ 1` gives
`W_L ∘ reluVec v_L ∘ W_{L-1} ∘ ... ∘ W_1 ∘ reluVec v_1 ∘ W_0`. -/
@[ext]
structure Params (L : ℕ) (p : Fin (L + 2) → ℕ) where
  /-- Layer weight matrices `W_j ∈ ℝ^{p_{j+1} × p_j}` for `j : Fin (L + 1)`. -/
  weights : (j : Fin (L + 1)) → Matrix (Fin (p j.succ)) (Fin (p j.castSucc)) ℝ
  /-- Hidden-layer shift vectors `v_{j+1} ∈ ℝ^{p_{j+1}}` for `j : Fin L`. -/
  shifts : (j : Fin L) → Fin (p j.succ.castSucc) → ℝ

/-- All-zero parameter tuple of depth `L` and architecture `p`. -/
def zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Params L p where
  weights _ := 0
  shifts _ := 0

@[simp, grind =] theorem zeroParams_weights (L : ℕ) (p : Fin (L + 2) → ℕ) :
    (zeroParams L p).weights = 0 := rfl

@[simp, grind =] theorem zeroParams_shifts (L : ℕ) (p : Fin (L + 2) → ℕ) :
    (zeroParams L p).shifts = 0 := rfl

/-- Canonical `Inhabited` instance for `Params L p`, witnessed by `zeroParams L p`. -/
instance instInhabitedParams (L : ℕ) (p : Fin (L + 2) → ℕ) : Inhabited (Params L p) :=
  ⟨zeroParams L p⟩

/-- Forward pre-activation evaluation through layer `j : Fin (L + 1)`, defined by `Fin.induction`
on `j` (`0 ↦ W_0 z`, `j.succ ↦ W_{j+1} (reluVec v_{j+1} prev)`). -/
def layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) : Fin (p j.succ) → ℝ :=
  Fin.induction
    (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
    (fun z ↦ (θ.weights 0).mulVec z)
    (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z)))
    j z

/-- Definitional equation for `ReluNetwork.layerEval`. -/
theorem layerEval_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval θ j z = Fin.induction
      (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
      (fun z ↦ (θ.weights 0).mulVec z)
      (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z)))
      j z := rfl

@[simp, grind =] theorem layerEval_zero {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (z : Fin (p 0) → ℝ) :
    layerEval θ 0 z = (θ.weights 0).mulVec z := by
  rw [layerEval_def]
  exact congrFun (Fin.induction_zero
    (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
    (fun z ↦ (θ.weights 0).mulVec z)
    (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z)))) z

@[simp, grind =] theorem layerEval_succ {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin L) (z : Fin (p 0) → ℝ) :
    layerEval θ j.succ z =
      (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (layerEval θ j.castSucc z)) := by
  rw [layerEval_def]
  exact congrFun (Fin.induction_succ
    (motive := fun j : Fin (L + 1) ↦ (Fin (p 0) → ℝ) → (Fin (p j.succ) → ℝ))
    (fun z ↦ (θ.weights 0).mulVec z)
    (fun j prev z ↦ (θ.weights j.succ).mulVec (reluVec (θ.shifts j) (prev z))) j) z

theorem layerEval_congr_idx {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    {j₁ j₂ : Fin (L + 1)} (hj : j₁ = j₂) (z : Fin (p 0) → ℝ) :
    layerEval θ j₁ z = castVec (by rw [hj]) (layerEval θ j₂ z) := by
  subst hj; rfl

/-- Full forward evaluation `eval θ : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)`. -/
def eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (z : Fin (p 0) → ℝ) :
    Fin (p (Fin.last (L + 1))) → ℝ :=
  layerEval θ (Fin.last L) z

/-- Definitional equation for `ReluNetwork.eval`. -/
theorem eval_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (z : Fin (p 0) → ℝ) :
    eval θ z = layerEval θ (Fin.last L) z := rfl

/-- Evaluation of a `0`-hidden-layer network reduces to the single linear map `W₀ z`. -/
theorem eval_zero {p : Fin 2 → ℕ} (θ : Params 0 p) (z : Fin (p 0) → ℝ) :
    eval θ z = (θ.weights 0).mulVec z := by
  rw [eval_def]; exact layerEval_zero θ z

@[simp, grind =] theorem eval_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) (z : Fin (p 0) → ℝ) :
    eval (zeroParams L p) z = 0 := by
  rw [eval_def]
  suffices h : ∀ j : Fin (L + 1), layerEval (zeroParams L p) j z = 0 from h (Fin.last L)
  refine Fin.induction ?_ ?_
  · rw [layerEval_zero]
    change (0 : Matrix (Fin (p _)) (Fin (p _)) ℝ).mulVec z = 0
    exact Matrix.zero_mulVec z
  · intro j ih
    rw [layerEval_succ, ih]
    change (0 : Matrix (Fin (p _)) (Fin (p _)) ℝ).mulVec _ = 0
    exact Matrix.zero_mulVec _

/-- Prefix truncation removing the final output layer of a depth-`(L + 1)` parameter tuple. -/
def initParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) :
    Params L (fun j ↦ p j.castSucc) where
  weights j := θ.weights j.castSucc
  shifts j := θ.shifts j.castSucc

@[simp, grind =] theorem initParams_weights {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) : (initParams θ).weights j = θ.weights j.castSucc := rfl

@[simp, grind =] theorem initParams_shifts {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin L) : (initParams θ).shifts j = θ.shifts j.castSucc := rfl

private lemma layerEval_initParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval (initParams θ) j z = layerEval θ j.castSucc z := by
  induction j using Fin.induction with
  | zero =>
    have h1 := layerEval_zero (initParams θ) (castVec rfl z)
    have h2 := layerEval_zero θ z
    change layerEval (initParams θ) 0 z = layerEval θ 0 z
    exact h1.trans (h2.symm ▸ rfl)
  | succ j ih =>
    have h1 : layerEval (initParams θ) j.succ z =
        ((initParams θ).weights j.succ).mulVec
          (reluVec ((initParams θ).shifts j) (layerEval (initParams θ) j.castSucc z)) :=
      layerEval_succ (initParams θ) j z
    have h2 : layerEval θ j.castSucc.succ z =
        (θ.weights j.castSucc.succ).mulVec
          (reluVec (θ.shifts j.castSucc) (layerEval θ j.castSucc.castSucc z)) :=
      layerEval_succ θ j.castSucc z
    change layerEval (initParams θ) j.succ z = layerEval θ j.castSucc.succ z
    rw [h1, h2, ih]; rfl

/-- Inductive step decomposition peeling off the final affine layer of a depth-`(L + 1)`
network. -/
theorem eval_succ {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) (z : Fin (p 0) → ℝ) :
    eval θ z =
      (θ.weights (Fin.last (L + 1))).mulVec
        (reluVec (θ.shifts (Fin.last L)) (eval (initParams θ) z)) := by
  change layerEval θ (Fin.last L).succ z = _
  rw [layerEval_succ]
  congr 2
  exact (layerEval_initParams θ (Fin.last L) z).symm

/-- Suffix truncation removing the first linear+ReLU layer of a depth-`(L + 1)` parameter
tuple. -/
def tailParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) :
    Params L (fun j ↦ p j.succ) where
  weights j := θ.weights j.succ
  shifts j := θ.shifts j.succ

private lemma layerEval_tailParams {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p)
    (j : Fin (L + 1)) (z : Fin (p 0) → ℝ) :
    layerEval (tailParams θ) j (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) =
      layerEval θ j.succ z := by
  induction j using Fin.induction with
  | zero =>
    have h0 : layerEval θ (0 : Fin (L + 1)).succ z =
        (θ.weights (0 : Fin (L + 1)).succ).mulVec
          (reluVec (θ.shifts 0) (layerEval θ (0 : Fin (L + 1)).castSucc z)) :=
      layerEval_succ θ 0 z
    have hc : layerEval θ (0 : Fin (L + 1)).castSucc z = (θ.weights 0).mulVec z := by
      change layerEval θ 0 z = _
      exact layerEval_zero θ z
    rw [h0, hc, layerEval_zero]; rfl
  | succ j ih =>
    rw [layerEval_succ, ih, layerEval_succ]; rfl

/-- Front-layer decomposition peeling off the first linear map and ReLU activation of a
depth-`(L + 1)` network. -/
theorem eval_tail {L : ℕ} {p : Fin (L + 3) → ℕ} (θ : Params (L + 1) p) (z : Fin (p 0) → ℝ) :
    eval θ z = eval (tailParams θ) (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) := by
  rw [eval_def, eval_def]; exact (layerEval_tailParams θ (Fin.last L) z).symm

/-- Row `ℓ¹` operator norm (`ℓ^∞ → ℓ^∞` operator norm) `max_i ∑_k |W i k|` of a real matrix. -/
def matrixOpNorm {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℝ≥0 :=
  Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖W i k‖₊

/-- Definitional equation for `ReluNetwork.matrixOpNorm`. -/
theorem matrixOpNorm_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixOpNorm W = Finset.univ.sup fun i : Fin m ↦ ∑ k : Fin n, ‖W i k‖₊ := rfl

/-- Left multiplication by `W` is `matrixOpNorm W`-Lipschitz for the supremum metric. -/
theorem lipschitzWith_mulVec {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    LipschitzWith (matrixOpNorm W) W.mulVec := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  refine (dist_pi_le_iff (mul_nonneg (matrixOpNorm W).2 dist_nonneg)).mpr fun i ↦ ?_
  rw [Real.dist_eq, Matrix.mulVec_apply_eq_sum, Matrix.mulVec_apply_eq_sum,
    ← Finset.sum_sub_distrib]
  have hsum : |∑ k : Fin n, (W i k * x k - W i k * y k)| ≤
      ∑ k : Fin n, |W i k| * dist x y := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using dist_le_pi_dist x y k) (abs_nonneg _)
  have hrow : (∑ k : Fin n, |W i k|) ≤ (matrixOpNorm W : ℝ) := by
    have hsup : (∑ k : Fin n, ‖W i k‖₊) ≤ matrixOpNorm W :=
      Finset.le_sup (f := fun i' : Fin m ↦ ∑ k : Fin n, ‖W i' k‖₊) (Finset.mem_univ i)
    have hcast : ((∑ k : Fin n, ‖W i k‖₊ : ℝ≥0) : ℝ) ≤ (matrixOpNorm W : ℝ) := hsup
    simpa [Real.norm_eq_abs] using hcast
  calc |∑ k : Fin n, (W i k * x k - W i k * y k)|
      ≤ ∑ k : Fin n, |W i k| * dist x y := hsum
    _ = (∑ k : Fin n, |W i k|) * dist x y := by rw [Finset.sum_mul]
    _ ≤ (matrixOpNorm W : ℝ) * dist x y := mul_le_mul_of_nonneg_right hrow dist_nonneg

/-- Explicit product of layer `ℓ^∞ → ℓ^∞` operator norms bounding the Lipschitz constant of
`eval θ`. -/
def evalLipschitz {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℝ≥0 :=
  ∏ j : Fin (L + 1), matrixOpNorm (θ.weights j)

/-- Definitional equation for `ReluNetwork.evalLipschitz`. -/
theorem evalLipschitz_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    evalLipschitz θ = ∏ j : Fin (L + 1), matrixOpNorm (θ.weights j) := rfl

private lemma finset_Iic_succ_eq {n : ℕ} (j : Fin n) :
    Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
  ext a; have ha := a.isLt; have hj := j.isLt
  simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.val_succ,
    Fin.val_castSucc, Fin.ext_iff]
  omega

/-- Each prefix `layerEval θ j` is Lipschitz with constant equal to the prefix product of
`matrixOpNorm (θ.weights k)` over `k ≤ j`. -/
theorem lipschitzWith_layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) :
    LipschitzWith (∏ k ∈ Finset.Iic j, matrixOpNorm (θ.weights k)) (layerEval θ j) := by
  induction j using Fin.induction with
  | zero =>
    have h0 : Finset.Iic (0 : Fin (L + 1)) = {0} := by
      ext a; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val,
        Fin.val_zero]; omega
    rw [h0, Finset.prod_singleton, show layerEval θ 0 = (θ.weights 0).mulVec from
      funext (layerEval_zero θ)]
    exact lipschitzWith_mulVec (θ.weights 0)
  | succ j ih =>
    have heq : layerEval θ j.succ =
        (θ.weights j.succ).mulVec ∘ (reluVec (θ.shifts j)) ∘ layerEval θ j.castSucc :=
      funext (layerEval_succ θ j)
    have hnot : j.succ ∉ Finset.Iic j.castSucc := by
      simp [Finset.mem_Iic, Fin.le_iff_val_le_val]
    have hprod : (∏ k ∈ Finset.Iic j.succ, matrixOpNorm (θ.weights k)) =
        matrixOpNorm (θ.weights j.succ) *
          (1 * ∏ k ∈ Finset.Iic j.castSucc, matrixOpNorm (θ.weights k)) := by
      rw [one_mul, finset_Iic_succ_eq, Finset.prod_insert hnot]
    rw [heq, hprod]
    exact (lipschitzWith_mulVec (θ.weights j.succ)).comp
      ((lipschitzWith_reluVec (θ.shifts j)).comp ih)

/-- `eval θ` is `evalLipschitz θ`-Lipschitz for the supremum metric on `Fin _ → ℝ`. -/
theorem lipschitzWith_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    LipschitzWith (evalLipschitz θ) (eval θ) := by
  have huniv : Finset.Iic (Fin.last L) = Finset.univ := by
    ext a; simp [Finset.mem_Iic, Fin.le_last]
  have heq : eval θ = layerEval θ (Fin.last L) := funext (eval_def θ)
  rw [evalLipschitz_def, heq, ← huniv]
  exact lipschitzWith_layerEval θ (Fin.last L)

/-- Continuity of `layerEval θ j` on `Fin (p 0) → ℝ`. -/
@[fun_prop] theorem continuous_layerEval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p)
    (j : Fin (L + 1)) : Continuous (layerEval θ j) :=
  (lipschitzWith_layerEval θ j).continuous

/-- Continuity of ReLU deep neural network evaluation `eval θ`. -/
@[fun_prop] theorem continuous_eval {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    Continuous (eval θ) :=
  (lipschitzWith_eval θ).continuous

/-- Recursive layer-wise pointwise magnitude bound for networks with weight bound `B` on an
input box `∀ k, |z k| ≤ R`. -/
def layerBoxBound (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) (j : Fin (L + 1)) : ℝ :=
  Fin.induction (motive := fun _ : Fin (L + 1) ↦ ℝ) ((p 0 : ℝ) * B * R)
    (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B)) j

/-- Definitional equation for `ReluNetwork.layerBoxBound`. -/
theorem layerBoxBound_def (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) (j : Fin (L + 1)) :
    layerBoxBound L p B R j = Fin.induction (motive := fun _ : Fin (L + 1) ↦ ℝ)
      ((p 0 : ℝ) * B * R)
      (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B)) j := rfl

@[simp, grind =] theorem layerBoxBound_zero (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ) :
    layerBoxBound L p B R 0 = (p 0 : ℝ) * B * R := by
  rw [layerBoxBound_def]
  exact Fin.induction_zero (motive := fun _ : Fin (L + 1) ↦ ℝ) ((p 0 : ℝ) * B * R)
    (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B))

@[simp, grind =] theorem layerBoxBound_succ (L : ℕ) (p : Fin (L + 2) → ℕ) (B R : ℝ)
    (j : Fin L) :
    layerBoxBound L p B R j.succ =
      (p j.succ.castSucc : ℝ) * B * (layerBoxBound L p B R j.castSucc + B) := by
  rw [layerBoxBound_def]
  exact Fin.induction_succ (motive := fun _ : Fin (L + 1) ↦ ℝ) ((p 0 : ℝ) * B * R)
    (fun j prev ↦ (p j.succ.castSucc : ℝ) * B * (prev + B)) j

private lemma abs_mulVec_le_of_entry_bound {m n : ℕ} {W : Matrix (Fin m) (Fin n) ℝ}
    {v : Fin n → ℝ} {B _M : ℝ} (hB : 0 ≤ B) (_hM : 0 ≤ _M)
    (hW : ∀ i k, |W i k| ≤ B) (hv : ∀ k, |v k| ≤ _M) (i : Fin m) :
    |W.mulVec v i| ≤ (n : ℝ) * B * _M := by
  rw [Matrix.mulVec_apply_eq_sum]
  calc |∑ k : Fin n, W i k * v k|
      ≤ ∑ k : Fin n, |W i k * v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |W i k| * |v k| := by simp [abs_mul]
    _ ≤ ∑ _k : Fin n, B * _M := Finset.sum_le_sum fun k _ ↦
        mul_le_mul (hW i k) (hv k) (abs_nonneg _) hB
    _ = (n : ℝ) * B * _M := by simp [mul_assoc]

end ParametersAndEval

/-! ### 4. Sparsity, Weight Bounds, and Function Classes -/

section SparsityAndClasses

/-- Number of nonzero entries `|W|₀` of a real matrix `W`. -/
def matrixSparsity {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ({idx : Fin m × Fin n | W idx.1 idx.2 ≠ 0}).ncard

/-- Definitional equation for `ReluNetwork.matrixSparsity`. -/
theorem matrixSparsity_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W = ({idx : Fin m × Fin n | W idx.1 idx.2 ≠ 0}).ncard := rfl

/-- Number of nonzero entries `|v|₀` of a real vector `v`. -/
def vecSparsity {r : ℕ} (v : Fin r → ℝ) : ℕ := ({i : Fin r | v i ≠ 0}).ncard

/-- Definitional equation for `ReluNetwork.vecSparsity`. -/
theorem vecSparsity_def {r : ℕ} (v : Fin r → ℝ) :
    vecSparsity v = ({i : Fin r | v i ≠ 0}).ncard := rfl

@[simp, grind =] theorem matrixSparsity_zero (m n : ℕ) :
    matrixSparsity (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [matrixSparsity_def]

@[simp, grind =] theorem vecSparsity_zero (r : ℕ) :
    vecSparsity (0 : Fin r → ℝ) = 0 := by simp [vecSparsity_def]

@[simp, grind =] theorem matrixSparsity_neg {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity (-W) = matrixSparsity W := by simp [matrixSparsity_def]

@[simp, grind =] theorem vecSparsity_neg {r : ℕ} (v : Fin r → ℝ) :
    vecSparsity (-v) = vecSparsity v := by simp [vecSparsity_def]

/-- Row-sum decomposition `matrixSparsity W = ∑ i, vecSparsity (W i)`. -/
theorem matrixSparsity_eq_sum_rows {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W = ∑ i : Fin m, vecSparsity (W i) := by
  classical
  have hfin : matrixSparsity W =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ W p.1 p.2 ≠ 0).card := by
    rw [matrixSparsity_def, ← Set.ncard_coe_finset]; congr 1; ext p; simp
  have hrow : ∀ i : Fin m, vecSparsity (W i) =
      (Finset.univ.filter fun k : Fin n ↦ W i k ≠ 0).card := by
    intro i; rw [vecSparsity_def, ← Set.ncard_coe_finset]; congr 1; ext k; simp
  rw [hfin]; simp_rw [hrow]; rw [← Finset.card_sigma]
  refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) (fun p hp ↦ by simpa using hp)
    (fun p₁ _ p₂ _ h ↦ by cases p₁; cases p₂; cases h; rfl) (fun q hq ↦ ⟨(q.1, q.2), ?_, rfl⟩)
  simpa using hq

/-- Upper bound `matrixSparsity W ≤ m * n`. -/
theorem matrixSparsity_le {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity W ≤ m * n := by
  rw [matrixSparsity_def]; exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)

/-- Upper bound `vecSparsity v ≤ r`. -/
theorem vecSparsity_le {r : ℕ} (v : Fin r → ℝ) : vecSparsity v ≤ r := by
  rw [vecSparsity_def]; exact (Set.ncard_le_ncard (Set.subset_univ _)).trans_eq (by simp)

/-- Vector sparsity splits additively under `Fin.append`. -/
theorem vecSparsity_append {r₁ r₂ : ℕ} (u : Fin r₁ → ℝ) (v : Fin r₂ → ℝ) :
    vecSparsity (Fin.append u v) = vecSparsity u + vecSparsity v := by
  classical
  have hinj1 : Function.Injective (Fin.castAdd r₂ : Fin r₁ → Fin (r₁ + r₂)) :=
    Fin.castAdd_injective r₁ r₂
  have hinj2 : Function.Injective (Fin.natAdd r₁ : Fin r₂ → Fin (r₁ + r₂)) :=
    Fin.natAdd_injective r₂ r₁
  have hne : ∀ (a : Fin r₁) (b : Fin r₂), Fin.castAdd r₂ a ≠ Fin.natAdd r₁ b := fun a b h ↦ by
    have hv := congrArg Fin.val h; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  have heq : {i : Fin (r₁ + r₂) | Fin.append u v i ≠ 0} =
      (Fin.castAdd r₂ '' {i : Fin r₁ | u i ≠ 0}) ∪
        (Fin.natAdd r₁ '' {j : Fin r₂ | v j ≠ 0}) := by
    ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simp [hinj1.eq_iff, (hne i₁ _).symm]
    · constructor
      · rintro hi; exact Or.inr ⟨i₂, by simpa using hi, rfl⟩
      · rintro (⟨i₁, _, h⟩ | ⟨j, hj, h⟩)
        · exact absurd h (hne i₁ i₂)
        · obtain rfl := hinj2 h; simpa using hj
  have hdisj : Disjoint (Fin.castAdd r₂ '' {i : Fin r₁ | u i ≠ 0})
      (Fin.natAdd r₁ '' {j : Fin r₂ | v j ≠ 0}) := by
    rw [Set.disjoint_left]; rintro _ ⟨i₁, _, rfl⟩ ⟨i₂, _, h⟩; exact hne i₁ i₂ h.symm
  rw [vecSparsity_def, heq, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ hinj1, Set.ncard_image_of_injective _ hinj2]; rfl

theorem matrixSparsity_castMatrix {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (W : Matrix (Fin m₁) (Fin n₁) ℝ) :
    matrixSparsity (castMatrix hm hn W) = matrixSparsity W := by
  let e : Fin m₁ × Fin n₁ ≃ Fin m₂ × Fin n₂ :=
    Equiv.prodCongr (Fin.castOrderIso hm).toEquiv (Fin.castOrderIso hn).toEquiv
  have him : {idx : Fin m₂ × Fin n₂ | castMatrix hm hn W idx.1 idx.2 ≠ 0} =
      e '' {idx : Fin m₁ × Fin n₁ | W idx.1 idx.2 ≠ 0} := by
    ext ⟨i, k⟩; constructor
    · intro hik; exact ⟨(Fin.cast hm.symm i, Fin.cast hn.symm k), hik, by ext <;> rfl⟩
    · rintro ⟨⟨i₁, k₁⟩, hik, h⟩
      have hi : i = Fin.cast hm i₁ := by simpa [e] using congrArg Prod.fst h.symm
      have hk : k = Fin.cast hn k₁ := by simpa [e] using congrArg Prod.snd h.symm
      simpa [castMatrix_apply, hi, hk] using hik
  rw [matrixSparsity_def, him, Set.ncard_image_of_injective _ e.injective, matrixSparsity_def]

theorem vecSparsity_castVec {m n : ℕ} (h : m = n) (v : Fin m → ℝ) :
    vecSparsity (castVec h v) = vecSparsity v := by
  have him : {i : Fin n | castVec h v i ≠ 0} = Fin.cast h '' {i : Fin m | v i ≠ 0} := by
    ext i; constructor
    · intro hi; exact ⟨Fin.cast h.symm i, hi, by ext; simp⟩
    · rintro ⟨_, hi₁, rfl⟩; exact hi₁
  rw [vecSparsity_def, him, Set.ncard_image_of_injective _ (Fin.cast_injective h), vecSparsity_def]

theorem matrixSparsity_smul_le {m n : ℕ} (c : ℝ) (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixSparsity (c • W) ≤ matrixSparsity W := by
  rw [matrixSparsity_def, matrixSparsity_def]
  refine Set.ncard_le_ncard fun ⟨i, k⟩ hik ↦ ?_
  simp only [Set.mem_ofPred_eq, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff] at hik ⊢
  exact hik.2

theorem matrixSparsity_stackMatrix {m₁ m₂ n : ℕ} (A : Matrix (Fin m₁) (Fin n) ℝ)
    (B : Matrix (Fin m₂) (Fin n) ℝ) :
    matrixSparsity (stackMatrix A B) = matrixSparsity A + matrixSparsity B := by
  rw [matrixSparsity_eq_sum_rows, Fin.sum_univ_add, matrixSparsity_eq_sum_rows,
    matrixSparsity_eq_sum_rows]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · rw [show (stackMatrix A B) (Fin.castAdd m₂ i) = A i by ext k; simp [stackMatrix]]
  · rw [show (stackMatrix A B) (Fin.natAdd m₁ i) = B i by ext k; simp [stackMatrix]]

theorem matrixSparsity_rowConcatMatrix {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (B : Matrix (Fin m) (Fin n₂) ℝ) :
    matrixSparsity (rowConcatMatrix A B) = matrixSparsity A + matrixSparsity B := by
  rw [matrixSparsity_eq_sum_rows, matrixSparsity_eq_sum_rows, matrixSparsity_eq_sum_rows,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : (rowConcatMatrix A B) i = Fin.append (A i) (B i) := by
    ext k; refine Fin.addCases (fun _ ↦ by simp [rowConcatMatrix])
      (fun _ ↦ by simp [rowConcatMatrix]) k
  rw [hrow, vecSparsity_append]

theorem matrixSparsity_blockDiagMatrix {m₁ m₂ n₁ n₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin n₁) ℝ) (B : Matrix (Fin m₂) (Fin n₂) ℝ) :
    matrixSparsity (blockDiagMatrix A B) = matrixSparsity A + matrixSparsity B := by
  rw [matrixSparsity_eq_sum_rows, Fin.sum_univ_add, matrixSparsity_eq_sum_rows,
    matrixSparsity_eq_sum_rows]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
  · have hrow : (blockDiagMatrix A B) (Fin.castAdd m₂ i) = Fin.append (A i) 0 := by
      ext k; refine Fin.addCases (fun _ ↦ by simp [blockDiagMatrix])
        (fun _ ↦ by simp [blockDiagMatrix]) k
    rw [hrow, vecSparsity_append, vecSparsity_zero, add_zero]
  · have hrow : (blockDiagMatrix A B) (Fin.natAdd m₁ i) = Fin.append 0 (B i) := by
      ext k; refine Fin.addCases (fun _ ↦ by simp [blockDiagMatrix])
        (fun _ ↦ by simp [blockDiagMatrix]) k
    rw [hrow, vecSparsity_append, vecSparsity_zero, zero_add]

theorem matrixSparsity_one (m : ℕ) :
    matrixSparsity (1 : Matrix (Fin m) (Fin m) ℝ) = m := by
  rw [matrixSparsity_eq_sum_rows]
  have hrow : ∀ i : Fin m, vecSparsity ((1 : Matrix (Fin m) (Fin m) ℝ) i) = 1 := fun i ↦ by
    have hs : {k : Fin m | (1 : Matrix (Fin m) (Fin m) ℝ) i k ≠ 0} = {i} := by
      ext k; simp [Matrix.one_apply, eq_comm]
    rw [vecSparsity_def, hs, Set.ncard_singleton]
  simp [hrow]

/-- Hidden-layer sparsity `∑_{j=1}^L (|W_j|₀ + |v_j|₀)`, excluding the input weight matrix `W₀`.
Matches Lee–Kwon–Chae (2022) and Schmidt-Hieber (2020) Eq. (3). -/
def hiddenSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℕ :=
  ∑ j : Fin L, (matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j))

/-- Definitional equation for `ReluNetwork.hiddenSparsity`. -/
theorem hiddenSparsity_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    hiddenSparsity θ =
      ∑ j : Fin L, (matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j)) := rfl

@[simp, grind =] theorem hiddenSparsity_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) :
    hiddenSparsity (zeroParams L p) = 0 := by simp [hiddenSparsity_def]

@[simp, grind =] theorem hiddenSparsity_zero {p : Fin 2 → ℕ} (θ : Params 0 p) :
    hiddenSparsity θ = 0 := by simp [hiddenSparsity_def]

/-- Total parameter sparsity `|W₀|₀ + hiddenSparsity θ` across all weight matrices and shifts. -/
def totalSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) : ℕ :=
  matrixSparsity (θ.weights 0) + hiddenSparsity θ

/-- Definitional equation for `ReluNetwork.totalSparsity`. -/
theorem totalSparsity_def {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    totalSparsity θ = matrixSparsity (θ.weights 0) + hiddenSparsity θ := rfl

@[simp, grind =] theorem totalSparsity_zeroParams (L : ℕ) (p : Fin (L + 2) → ℕ) :
    totalSparsity (zeroParams L p) = 0 := by
  rw [totalSparsity_def, hiddenSparsity_zeroParams, add_zero]
  exact matrixSparsity_zero _ _

/-- `hiddenSparsity θ ≤ totalSparsity θ`. -/
theorem hiddenSparsity_le_totalSparsity {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) :
    hiddenSparsity θ ≤ totalSparsity θ := Nat.le_add_left _ _

/-- Entrywise `ℓ^∞` bound on all weights and shifts of `θ`: every entry of `W_j` and `v_j` has
absolute value at most `B`. -/
def IsWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (B : ℝ) : Prop :=
  (∀ j i k, |θ.weights j i k| ≤ B) ∧ (∀ j i, |θ.shifts j i| ≤ B)

/-- Unfolding lemma for `ReluNetwork.IsWeightBounded`. -/
theorem isWeightBounded_iff {L : ℕ} {p : Fin (L + 2) → ℕ} (θ : Params L p) (B : ℝ) :
    IsWeightBounded θ B ↔ (∀ j i k, |θ.weights j i k| ≤ B) ∧ (∀ j i, |θ.shifts j i| ≤ B) :=
  Iff.rfl

/-- `IsWeightBounded` is monotone in `B`. -/
theorem IsWeightBounded.mono {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B₁ B₂ : ℝ}
    (hθ : IsWeightBounded θ B₁) (hB : B₁ ≤ B₂) : IsWeightBounded θ B₂ :=
  ⟨fun j i k ↦ (hθ.1 j i k).trans hB, fun j i ↦ (hθ.2 j i).trans hB⟩

/-- Zero parameters are weight-bounded for every `B ≥ 0`. -/
theorem isWeightBounded_zeroParams {L : ℕ} {p : Fin (L + 2) → ℕ} {B : ℝ} (hB : 0 ≤ B) :
    IsWeightBounded (zeroParams L p) B :=
  ⟨fun _ _ _ ↦ by simpa using hB, fun _ _ ↦ by simpa using hB⟩

private lemma layerBoxBound_nonneg (L : ℕ) (p : Fin (L + 2) → ℕ) {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (j : Fin (L + 1)) : 0 ≤ layerBoxBound L p B R j := by
  induction j using Fin.induction with
  | zero => rw [layerBoxBound_zero]; positivity
  | succ j ih => rw [layerBoxBound_succ]; exact mul_nonneg (by positivity) (add_nonneg ih hB)

/-- Layerwise box magnitude bound `|layerEval θ j z i| ≤ layerBoxBound L p B R j` when
`IsWeightBounded θ B` (`0 ≤ B`) and `∀ k, |z k| ≤ R` (`0 ≤ R`). -/
theorem abs_layerEval_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hθ : IsWeightBounded θ B) {z : Fin (p 0) → ℝ}
    (hz : ∀ k, |z k| ≤ R) (j : Fin (L + 1)) (i : Fin (p j.succ)) :
    |layerEval θ j z i| ≤ layerBoxBound L p B R j := by
  induction j using Fin.induction with
  | zero =>
    rw [layerEval_zero, layerBoxBound_zero]
    exact abs_mulVec_le_of_entry_bound hB hR (hθ.1 0) hz i
  | succ j ih =>
    rw [layerEval_succ, layerBoxBound_succ]
    have hprev : ∀ k, |layerEval θ j.castSucc z k| ≤ layerBoxBound L p B R j.castSucc :=
      fun k ↦ ih k
    have hbox0 := layerBoxBound_nonneg L p hB hR j.castSucc
    have hrel : ∀ k, |reluVec (θ.shifts j) (layerEval θ j.castSucc z) k| ≤
        layerBoxBound L p B R j.castSucc + B := fun k ↦ by
      rw [reluVec_apply, abs_of_nonneg (Real.relu_nonneg _)]
      exact (Real.relu_le_abs _).trans
        ((abs_sub _ _).trans (add_le_add (hprev k) (hθ.2 j k)))
    exact abs_mulVec_le_of_entry_bound hB (add_nonneg hbox0 hB) (hθ.1 j.succ) hrel i

private lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closed-form uniform box bound `|eval θ z i| ≤ (R + L * B) * ∏ j, max (p j.castSucc * B) 1`
valid for every architecture `p`, every `B ≥ 0`, and every `R ≥ 0`. -/
theorem abs_eval_le {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p} {B R : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hθ : IsWeightBounded θ B) {z : Fin (p 0) → ℝ}
    (hz : ∀ k, |z k| ≤ R) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i| ≤
      (R + (L : ℝ) * B) * ∏ j : Fin (L + 1), max ((p j.castSucc : ℝ) * B) 1 := by
  have hbound : ∀ j : Fin (L + 1), layerBoxBound L p B R j ≤
      (R + (j.val : ℝ) * B) * ∏ k ∈ Finset.Iic j, max ((p k.castSucc : ℝ) * B) 1 := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have h0 : Finset.Iic (0 : Fin (L + 1)) = {0} := by
        ext a; simp only [Finset.mem_Iic, Finset.mem_singleton, Fin.ext_iff, Fin.le_iff_val_le_val,
          Fin.val_zero]; omega
      rw [layerBoxBound_zero, h0, Finset.prod_singleton]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      have hp0 : (p 0 : ℝ) * B ≤ max ((p (0 : Fin (L + 1)).castSucc : ℝ) * B) 1 :=
        le_max_left _ _
      calc (p 0 : ℝ) * B * R
          ≤ max ((p (0 : Fin (L + 1)).castSucc : ℝ) * B) 1 * R :=
            mul_le_mul_of_nonneg_right hp0 hR
        _ = R * max ((p (0 : Fin (L + 1)).castSucc : ℝ) * B) 1 := mul_comm _ _
    | succ j ih =>
      rw [layerBoxBound_succ]
      set P : ℝ := ∏ k ∈ Finset.Iic j.castSucc, max ((p k.castSucc : ℝ) * B) 1
      have hP1 : 1 ≤ P := one_le_finset_prod_real _ _ fun _ _ ↦ le_max_right _ _
      have hBP : B ≤ B * P := le_mul_of_one_le_right hB hP1
      have hadd : layerBoxBound L p B R j.castSucc + B ≤ (R + (j.succ.val : ℝ) * B) * P := by
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        rw [show (j.castSucc.val : ℝ) = (j.val : ℝ) by simp] at ih; linarith
      have hnot : j.succ ∉ Finset.Iic j.castSucc := by
        simp [Finset.mem_Iic, Fin.le_iff_val_le_val]
      rw [finset_Iic_succ_eq, Finset.prod_insert hnot]
      calc (p j.succ.castSucc : ℝ) * B * (layerBoxBound L p B R j.castSucc + B)
          ≤ max ((p j.succ.castSucc : ℝ) * B) 1 * ((R + (j.succ.val : ℝ) * B) * P) :=
            mul_le_mul (le_max_left _ _) hadd
              (add_nonneg (layerBoxBound_nonneg L p hB hR j.castSucc) hB)
              (le_trans zero_le_one (le_max_right _ _))
        _ = (R + (j.succ.val : ℝ) * B) * (max ((p j.succ.castSucc : ℝ) * B) 1 * P) := by ring
  have hfin := (abs_layerEval_le hB hR hθ hz (Fin.last L) i).trans (hbound (Fin.last L))
  have huniv : Finset.Iic (Fin.last L) = Finset.univ := by
    ext a; simp [Finset.mem_Iic, Fin.le_last]
  rw [eval_def]; simpa [huniv] using hfin

/-- Simplified box bound for `B = 1` and positive layer widths `0 < p j.castSucc`. -/
theorem abs_eval_le_of_isWeightBounded_one {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {R : ℝ} (hR : 0 ≤ R) (hθ : IsWeightBounded θ 1) (hp : ∀ j : Fin (L + 1), 0 < p j.castSucc)
    {z : Fin (p 0) → ℝ} (hz : ∀ k, |z k| ≤ R) (i : Fin (p (Fin.last (L + 1)))) :
    |eval θ z i| ≤ (R + (L : ℝ)) * ∏ j : Fin (L + 1), (p j.castSucc : ℝ) := by
  have h := abs_eval_le zero_le_one hR hθ hz i
  have hprod : ∀ j : Fin (L + 1), max ((p j.castSucc : ℝ) * 1) 1 = (p j.castSucc : ℝ) := fun j ↦ by
    rw [mul_one, max_eq_left]; exact_mod_cast hp j
  simp only [mul_one] at h hprod
  simpa [hprod] using h

/-- Lipschitz bound on `eval θ` for weight-bounded networks (`IsWeightBounded θ B`, `0 ≤ B`):
`eval θ` is Lipschitz with constant `∏ j, (p j.castSucc : ℝ≥0) * ⟨B, hB⟩`. -/
theorem lipschitzWith_eval_of_isWeightBounded {L : ℕ} {p : Fin (L + 2) → ℕ} {θ : Params L p}
    {B : ℝ} (hB : 0 ≤ B) (hθ : IsWeightBounded θ B) :
    LipschitzWith (∏ j : Fin (L + 1), (p j.castSucc : ℝ≥0) * ⟨B, hB⟩) (eval θ) := by
  refine (lipschitzWith_eval θ).weaken ?_
  rw [evalLipschitz_def]
  refine Finset.prod_le_prod fun j _ ↦ Finset.sup_le fun i _ ↦ ?_
  have hle : (∑ k : Fin (p j.castSucc), ‖θ.weights j i k‖₊) ≤
      (p j.castSucc : ℝ≥0) * ⟨B, hB⟩ := by
    have hsum : (∑ k : Fin (p j.castSucc), ‖θ.weights j i k‖₊) ≤
        ∑ _k : Fin (p j.castSucc), Real.toNNReal B := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal B hB, coe_nnNorm, Real.norm_eq_abs]
      exact hθ.1 j i k
    refine hsum.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1; ext; exact Real.coe_toNNReal B hB
  exact hle

/-- The class `D(L, p, s, F)` of ReLU deep neural network functions with entrywise parameter
bound `1`, hidden sparsity `hiddenSparsity θ ≤ s`, and uniform output bound `‖f‖_∞ ≤ F`. -/
def networkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p,
    eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F}

/-- Definitional equation for `ReluNetwork.networkClass`. -/
theorem networkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    networkClass L p s F = {f | ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F} := rfl

@[simp, grind =] theorem mem_networkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ networkClass L p s F ↔ ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F := Iff.rfl

/-- Total-sparsity ReLU network class with `totalSparsity θ ≤ s` (counting `W₀` as well). -/
def totalNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p,
    eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F}

/-- Definitional equation for `ReluNetwork.totalNetworkClass`. -/
theorem totalNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    totalNetworkClass L p s F = {f | ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F} := rfl

@[simp, grind =] theorem mem_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ totalNetworkClass L p s F ↔ ∃ θ : Params L p,
      eval θ = f ∧ IsWeightBounded θ 1 ∧ totalSparsity θ ≤ s ∧ ∀ z i, |f z i| ≤ F := Iff.rfl

/-- Unbounded ReLU network class `D(L, p, s, ∞)` without the global `L^∞` output cap. -/
def unboundedNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) :
    Set ((Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) :=
  {f | ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s}

/-- Definitional equation for `ReluNetwork.unboundedNetworkClass`. -/
theorem unboundedNetworkClass_def (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) :
    unboundedNetworkClass L p s =
      {f | ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s} := rfl

@[simp, grind =] theorem mem_unboundedNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ}
    {f : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)} :
    f ∈ unboundedNetworkClass L p s ↔
      ∃ θ : Params L p, eval θ = f ∧ IsWeightBounded θ 1 ∧ hiddenSparsity θ ≤ s := Iff.rfl

/-- Every function in `totalNetworkClass` belongs to `networkClass`. -/
theorem totalNetworkClass_subset_networkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    totalNetworkClass L p s F ⊆ networkClass L p s F := by
  rintro f ⟨θ, rfl, hbd, hsp, hF⟩
  exact ⟨θ, rfl, hbd, (hiddenSparsity_le_totalSparsity θ).trans hsp, hF⟩

/-- Every function in `networkClass` belongs to `unboundedNetworkClass`. -/
theorem networkClass_subset_unboundedNetworkClass (L : ℕ) (p : Fin (L + 2) → ℕ) (s : ℕ) (F : ℝ) :
    networkClass L p s F ⊆ unboundedNetworkClass L p s := by
  rintro f ⟨θ, rfl, hbd, hsp, _⟩; exact ⟨θ, rfl, hbd, hsp⟩

/-- Monotonicity of `networkClass` in `s` and `F`. -/
theorem networkClass_mono {L : ℕ} {p : Fin (L + 2) → ℕ} {s₁ s₂ : ℕ} {F₁ F₂ : ℝ}
    (hs : s₁ ≤ s₂) (hF : F₁ ≤ F₂) :
    networkClass L p s₁ F₁ ⊆ networkClass L p s₂ F₂ := by
  rintro f ⟨θ, rfl, hbd, hsp, hbound⟩
  exact ⟨θ, rfl, hbd, hsp.trans hs, fun z i ↦ (hbound z i).trans hF⟩

/-- The zero function belongs to `networkClass L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_networkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈ networkClass L p s F :=
  ⟨zeroParams L p, funext (eval_zeroParams L p), isWeightBounded_zeroParams zero_le_one,
    by simp, fun _ _ ↦ by simpa using hF⟩

/-- The zero function belongs to `totalNetworkClass L p s F` whenever `0 ≤ F`. -/
theorem zero_mem_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ} (hF : 0 ≤ F) :
    (0 : (Fin (p 0) → ℝ) → (Fin (p (Fin.last (L + 1))) → ℝ)) ∈ totalNetworkClass L p s F :=
  ⟨zeroParams L p, funext (eval_zeroParams L p), isWeightBounded_zeroParams zero_le_one,
    by simp, fun _ _ ↦ by simpa using hF⟩

end SparsityAndClasses

/-! ### 5. Row-Zeroing Total-Sparsity Lemma -/

section RowZeroing

/-- **Row-zeroing lemma**: for `1 ≤ L`, any weight-bounded parameter tuple `θ : Params L p` with
`hiddenSparsity θ ≤ s` can be replaced (without changing `eval θ`, the weight bound `B ≥ 0`, or
the hidden layers) by `θ' : Params L p` whose input matrix `W₀'` vanishes on every row `k`
corresponding to an all-zero column of `W₁`. Consequently `|W₀'|₀ ≤ p₀ * |W₁|₀` and
`totalSparsity θ' ≤ (p₀ + 1) * s`. -/
theorem exists_params_eq_eval_totalSparsity_le {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {B : ℝ}
    (hL : 1 ≤ L) (hB : 0 ≤ B) {θ : Params L p} (hθ : IsWeightBounded θ B)
    (hs : hiddenSparsity θ ≤ s) :
    ∃ θ' : Params L p,
      eval θ' = eval θ ∧
      IsWeightBounded θ' B ∧
      hiddenSparsity θ' ≤ hiddenSparsity θ ∧
      matrixSparsity (θ'.weights 0) ≤ p 0 * matrixSparsity (θ.weights 1) ∧
      totalSparsity θ' ≤ (p 0 + 1) * s := by
  classical
  cases L with
  | zero => exact absurd hL (by decide)
  | succ L' =>
    let W₀' : Matrix (Fin (p (0 : Fin (L' + 2)).succ)) (Fin (p (0 : Fin (L' + 2)).castSucc)) ℝ :=
      Matrix.of fun k l ↦
        if ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0
        then θ.weights 0 k l else 0
    let θ' : Params (L' + 1) p :=
      { weights := Fin.cases W₀' fun j : Fin (L' + 1) ↦ θ.weights j.succ
        shifts := θ.shifts }
    have hW0_eq : θ'.weights 0 = W₀' := rfl
    have heval : eval θ' = eval θ := by
      ext z i
      rw [eval_tail, eval_tail]
      have htail : tailParams θ' = tailParams θ := by
        ext j r c
        · exact congrFun (congrFun rfl r) c
        · rfl
      rw [htail]
      have hmul : (θ.weights 1).mulVec (reluVec (θ.shifts 0) ((θ'.weights 0).mulVec z)) =
          (θ.weights 1).mulVec (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z)) := by
        ext r
        simp only [Matrix.mulVec_apply_eq_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : ∃ i' : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i' k ≠ 0
        · have hkrow : ((θ'.weights 0).mulVec z) k = ((θ.weights 0).mulVec z) k := by
            rw [hW0_eq]
            change ∑ l, W₀' k l * z l = ∑ l, θ.weights 0 k l * z l
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            change (if ∃ i, θ.weights 1 i k ≠ 0 then θ.weights 0 k l else 0) * z l = _
            split_ifs
            · rfl
            · exact absurd hk (by assumption)
          exact congrArg (fun t ↦ θ.weights 1 r k * Real.relu (t - θ.shifts 0 k)) hkrow
        · have hzero : θ.weights 1 r k = 0 := by by_contra hne; exact hk ⟨r, hne⟩
          simp [hzero]
      cases L' with
      | zero => rw [eval_zero, eval_zero]; exact congrFun hmul i
      | succ L'' =>
        rw [eval_tail, eval_tail]
        have harg : reluVec ((tailParams θ).shifts 0) (((tailParams θ).weights 0).mulVec
              (reluVec (θ'.shifts 0) ((θ'.weights 0).mulVec z))) =
            reluVec ((tailParams θ).shifts 0) (((tailParams θ).weights 0).mulVec
              (reluVec (θ.shifts 0) ((θ.weights 0).mulVec z))) :=
          congrArg (reluVec ((tailParams θ).shifts 0)) hmul
        exact congrFun (congrArg (eval (tailParams (tailParams θ))) harg) i
    have hbd' : IsWeightBounded θ' B := by
      refine ⟨fun j r c ↦ ?_, hθ.2⟩
      refine Fin.cases (fun r' c' ↦ ?_) (fun j' r' c' ↦ hθ.1 j'.succ r' c') j r c
      simp only [hW0_eq, W₀', Matrix.of_apply]
      split_ifs
      · exact hθ.1 0 r' c'
      · simpa using hB
    have hhid' : hiddenSparsity θ' = hiddenSparsity θ := by simp [hiddenSparsity_def, θ']
    have hrow0 : matrixSparsity (θ'.weights 0) ≤ p 0 * matrixSparsity (θ.weights 1) := by
      let active : Finset (Fin (p (0 : Fin (L' + 2)).succ)) :=
        Finset.univ.filter fun k ↦ ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0
      have hW0_sp : matrixSparsity (θ'.weights 0) ≤ active.card * p 0 := by
        rw [hW0_eq, matrixSparsity_eq_sum_rows]
        calc ∑ k : Fin (p (0 : Fin (L' + 2)).succ), vecSparsity (W₀' k)
            ≤ ∑ k : Fin (p (0 : Fin (L' + 2)).succ), if k ∈ active then p 0 else 0 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              split_ifs with hk
              · exact vecSparsity_le _
              · have hzero : W₀' k = 0 := by
                  ext l; simp only [W₀', Matrix.of_apply, Pi.zero_apply, ite_eq_right_iff]
                  intro hex; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hex⟩) hk
                rw [hzero, vecSparsity_zero]
          _ = active.card * p 0 := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul]
      have hact_le : active.card ≤ matrixSparsity (θ.weights 1) := by
        rw [matrixSparsity_def]
        have hcol : ∀ k ∈ active, ∃ i : Fin (p (1 : Fin (L' + 2)).succ), θ.weights 1 i k ≠ 0 :=
          fun k hk ↦ (Finset.mem_filter.mp hk).2
        choose idx hidx using hcol
        let emb : {k // k ∈ active} →
            Fin (p (1 : Fin (L' + 2)).succ) × Fin (p (1 : Fin (L' + 2)).castSucc) :=
          fun k ↦ (idx k.1 k.2, k.1)
        have hinj : Function.Injective emb := fun ⟨k₁, _⟩ ⟨k₂, _⟩ h ↦
          Subtype.ext (congrArg Prod.snd h)
        have hsub : (Finset.image emb Finset.univ).card ≤
            ({q : Fin (p (1 : Fin (L' + 2)).succ) × Fin (p (1 : Fin (L' + 2)).castSucc) |
              θ.weights 1 q.1 q.2 ≠ 0}).ncard := by
          rw [← Set.ncard_coe_finset]
          refine Set.ncard_le_ncard ?_
          rintro ⟨i, k⟩ hik
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and,
            Subtype.exists, emb] at hik
          rcases hik with ⟨k', hk', heq⟩
          have heq1 : idx k' hk' = i := congrArg Prod.fst heq
          have heq2 : (k' : Fin (p (1 : Fin (L' + 2)).castSucc)) = k := congrArg Prod.snd heq
          subst heq1 heq2
          exact hidx k' hk'
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe] at hsub
        exact hsub
      calc matrixSparsity (θ'.weights 0)
          ≤ active.card * p 0 := hW0_sp
        _ = p 0 * active.card := mul_comm _ _
        _ ≤ p 0 * matrixSparsity (θ.weights 1) := Nat.mul_le_mul_left _ hact_le
    have hW1_le : matrixSparsity (θ.weights 1) ≤ hiddenSparsity θ := by
      have h0 : (0 : Fin (L' + 1)).succ = 1 := rfl
      have hsingle := Finset.single_le_sum
        (f := fun j : Fin (L' + 1) ↦ matrixSparsity (θ.weights j.succ) + vecSparsity (θ.shifts j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (0 : Fin (L' + 1)))
      rw [hiddenSparsity_def]
      exact (Nat.le_add_right _ _).trans (by simpa [h0] using hsingle)
    have htot : totalSparsity θ' ≤ (p 0 + 1) * s := by
      rw [totalSparsity_def, hhid']
      calc matrixSparsity (θ'.weights 0) + hiddenSparsity θ
          ≤ p 0 * matrixSparsity (θ.weights 1) + hiddenSparsity θ := Nat.add_le_add_right hrow0 _
        _ ≤ p 0 * s + s := Nat.add_le_add (Nat.mul_le_mul_left _ (hW1_le.trans hs)) hs
        _ = (p 0 + 1) * s := by ring
    exact ⟨θ', heval, hbd', hhid'.le, hrow0, htot⟩

/-- For `1 ≤ L`, every function in `networkClass L p s F` lies in
`totalNetworkClass L p ((p 0 + 1) * s) F`. -/
theorem networkClass_subset_totalNetworkClass {L : ℕ} {p : Fin (L + 2) → ℕ} {s : ℕ} {F : ℝ}
    (hL : 1 ≤ L) :
    networkClass L p s F ⊆ totalNetworkClass L p ((p 0 + 1) * s) F := by
  rintro f ⟨θ, rfl, hbd, hsp, hF⟩
  obtain ⟨θ', heval, hbd', _, _, htot⟩ :=
    exists_params_eq_eval_totalSparsity_le hL zero_le_one hbd hsp
  exact ⟨θ', heval, hbd', htot, fun z i ↦ heval ▸ hF z i⟩

end RowZeroing

end ReluNetwork
