module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum

/-!
# Rational-Weight ReLU Multilayer Perceptrons

This module develops exact rational-arithmetic feedforward ReLU multilayer perceptrons extending
the canonical real neural network hierarchy (`NeuralNetwork.AffineLayer`, `NeuralNetwork.ANNChain`,
`NeuralNetwork.ANN`, and `NeuralNetwork.relu`). It provides rational ReLU activation, threshold
step functions, rational affine layers, layer chains, bundled rational ReLU MLPs, faithful
embeddings into real `ANN` objects preserving evaluation and structural invariants, and a concrete
2-layer XOR witness. All results are proved under standard Lean axioms.

## Main declarations

- `NeuralNetwork.ratRelu`, `NeuralNetwork.ratRelu_nonneg`, `NeuralNetwork.ratRelu_of_nonneg`,
  `NeuralNetwork.ratRelu_of_nonpos`, `NeuralNetwork.ratCast_ratRelu`: exact rational ReLU
  activation `max 0 x` and its compatibility with `NeuralNetwork.relu` under the rational-to-real
  cast.
- `NeuralNetwork.thresholdStep`, `NeuralNetwork.thresholdStepBool`: rational nonnegative threshold
  functions outputting `Fin 2` and `Bool` respectively, with equivalence characterizations.
- `NeuralNetwork.RatAffineLayer`, `NeuralNetwork.RatAffineLayer.eval`,
  `NeuralNetwork.RatAffineLayer.paramCount`, `NeuralNetwork.RatAffineLayer.toAffineLayer`,
  `NeuralNetwork.RatAffineLayer.eval_toAffineLayer`: rational affine layers and their exact cast
  to `NeuralNetwork.AffineLayer`.
- `NeuralNetwork.RatANNChain`, `NeuralNetwork.RatANNChain.length`,
  `NeuralNetwork.RatANNChain.hiddenLength`, `NeuralNetwork.RatANNChain.dims`,
  `NeuralNetwork.RatANNChain.paramCount`, `NeuralNetwork.RatANNChain.realize`,
  `NeuralNetwork.RatANNChain.toANNChain`, `NeuralNetwork.RatANNChain.realize_toANNChain`:
  nonempty chains of rational affine layers with hidden ReLU activations and faithful embedding
  into `NeuralNetwork.ANNChain`.
- `NeuralNetwork.RatReLUMLP`, `NeuralNetwork.RatReLUMLP.eval`,
  `NeuralNetwork.RatReLUMLP.length`, `NeuralNetwork.RatReLUMLP.hiddenLength`,
  `NeuralNetwork.RatReLUMLP.dims`, `NeuralNetwork.RatReLUMLP.paramCount`,
  `NeuralNetwork.RatReLUMLP.evalBinary`, `NeuralNetwork.RatReLUMLP.evalBinary_eq_true_iff`,
  `NeuralNetwork.RatReLUMLP.evalBinary_eq_false_iff`, `NeuralNetwork.RatReLUMLP.toANN`,
  `NeuralNetwork.RatReLUMLP.eval_toANN`: bundled rational ReLU multilayer perceptrons with binary
  threshold classification and exact embedding into `NeuralNetwork.ANN`.
- `NeuralNetwork.xorRatMLP`, `NeuralNetwork.xorRatMLP_length`, `NeuralNetwork.xorRatMLP_dims`,
  `NeuralNetwork.xorRatMLP_evalBinary`: concrete 2-layer `RatReLUMLP 2 1` computing Boolean XOR on
  all inputs in `Fin 2 → Bool`.
-/

public section

namespace NeuralNetwork

/-! ### Rational ReLU Activation and Threshold Step Functions -/

section ActivationAndThreshold

/-- Exact rational rectified linear unit (ReLU) activation `x ↦ max 0 x`. -/
def ratRelu (x : ℚ) : ℚ :=
  max 0 x

/-- Definitional unfolding of `NeuralNetwork.ratRelu`. -/
lemma ratRelu_def (x : ℚ) : ratRelu x = max 0 x := by rfl

/-- `ratRelu 0 = 0`. -/
@[simp, grind =]
lemma ratRelu_zero : ratRelu 0 = 0 := by
  rw [ratRelu_def, max_self]

/-- `ratRelu x` is always nonnegative. -/
lemma ratRelu_nonneg (x : ℚ) : 0 ≤ ratRelu x := by
  rw [ratRelu_def]
  exact le_max_left 0 x

/-- On nonnegative rationals, `ratRelu` acts as the identity. -/
lemma ratRelu_of_nonneg {x : ℚ} (hx : 0 ≤ x) : ratRelu x = x := by
  rw [ratRelu_def]
  exact max_eq_right hx

/-- On nonpositive rationals, `ratRelu` vanishes. -/
lemma ratRelu_of_nonpos {x : ℚ} (hx : x ≤ 0) : ratRelu x = 0 := by
  rw [ratRelu_def]
  exact max_eq_left hx

/-- Casting `ratRelu x` to `ℝ` coincides with `NeuralNetwork.relu` applied to `(x : ℝ)`. -/
theorem ratCast_ratRelu (x : ℚ) : (ratRelu x : ℝ) = NeuralNetwork.relu (x : ℝ) := by
  rw [ratRelu_def, NeuralNetwork.relu_def, Rat.cast_max, Rat.cast_zero, max_comm]

/-- Rational nonnegative threshold function mapping `x ≥ 0` to `1 : Fin 2` and `x < 0` to
`0 : Fin 2`. -/
def thresholdStep (x : ℚ) : Fin 2 :=
  if 0 ≤ x then 1 else 0

/-- Definitional unfolding of `NeuralNetwork.thresholdStep`. -/
lemma thresholdStep_def (x : ℚ) : thresholdStep x = if 0 ≤ x then 1 else 0 := by rfl

/-- `thresholdStep x = 1` if and only if `0 ≤ x`. -/
@[simp, grind =]
lemma thresholdStep_eq_one_iff (x : ℚ) : thresholdStep x = 1 ↔ 0 ≤ x := by
  rw [thresholdStep_def]
  split_ifs with h <;> simp [h]

/-- `thresholdStep x = 0` if and only if `x < 0`. -/
@[simp, grind =]
lemma thresholdStep_eq_zero_iff (x : ℚ) : thresholdStep x = 0 ↔ x < 0 := by
  rw [thresholdStep_def]
  split_ifs with h
  · simp [not_lt.mpr h]
  · simp [lt_of_not_ge h]

/-- If `0 ≤ x`, then `thresholdStep x = 1`. -/
lemma thresholdStep_of_nonneg {x : ℚ} (hx : 0 ≤ x) : thresholdStep x = 1 :=
  (thresholdStep_eq_one_iff x).mpr hx

/-- If `x < 0`, then `thresholdStep x = 0`. -/
lemma thresholdStep_of_neg {x : ℚ} (hx : x < 0) : thresholdStep x = 0 :=
  (thresholdStep_eq_zero_iff x).mpr hx

/-- Boolean rational nonnegative threshold function returning `true` iff `0 ≤ x`. -/
def thresholdStepBool (x : ℚ) : Bool :=
  decide (0 ≤ x)

/-- Definitional unfolding of `NeuralNetwork.thresholdStepBool`. -/
lemma thresholdStepBool_def (x : ℚ) : thresholdStepBool x = decide (0 ≤ x) := by rfl

/-- `thresholdStepBool x = true` if and only if `0 ≤ x`. -/
@[simp, grind =]
lemma thresholdStepBool_eq_true_iff (x : ℚ) : thresholdStepBool x = true ↔ 0 ≤ x := by
  rw [thresholdStepBool_def, decide_eq_true_eq]

/-- `thresholdStepBool x = false` if and only if `x < 0`. -/
@[simp, grind =]
lemma thresholdStepBool_eq_false_iff (x : ℚ) : thresholdStepBool x = false ↔ x < 0 := by
  rw [thresholdStepBool_def, decide_eq_false_iff_not, not_le]

/-- Compatibility between `Fin 2`-valued and `Bool`-valued rational threshold functions. -/
lemma thresholdStep_eq_ite_thresholdStepBool (x : ℚ) :
    thresholdStep x = if thresholdStepBool x then 1 else 0 := by
  rw [thresholdStep_def, thresholdStepBool_def]
  by_cases h : 0 ≤ x <;> simp [h]

end ActivationAndThreshold

/-! ### Rational Affine Layers -/

section RatAffineLayer

/-- A single rational affine layer mapping `ℚ^inDim` to `ℚ^outDim` via
`x ↦ weight *ᵥ x + bias`. -/
@[ext]
structure RatAffineLayer (inDim outDim : ℕ) where
  /-- Rational weight matrix `W ∈ ℚ^{outDim × inDim}`. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℚ
  /-- Rational bias vector `b ∈ ℚ^{outDim}`. -/
  bias : Fin outDim → ℚ

namespace RatAffineLayer

/-- Evaluates a rational affine layer `L` at `x : Fin m → ℚ` via `L.weight *ᵥ x + L.bias`. -/
def eval {m n : ℕ} (L : RatAffineLayer m n) (x : Fin m → ℚ) : Fin n → ℚ :=
  L.weight.mulVec x + L.bias

/-- Definitional unfolding of `NeuralNetwork.RatAffineLayer.eval`. -/
lemma eval_def {m n : ℕ} (L : RatAffineLayer m n) (x : Fin m → ℚ) :
    L.eval x = L.weight.mulVec x + L.bias := by rfl

/-- Coordinate evaluation of a rational affine layer. -/
@[simp, grind =]
lemma eval_apply {m n : ℕ} (L : RatAffineLayer m n) (x : Fin m → ℚ) (i : Fin n) :
    L.eval x i = (L.weight.mulVec x) i + L.bias i := by rfl

/-- Number of scalar parameters `outDim * (inDim + 1)` stored in a `RatAffineLayer inDim outDim`. -/
def paramCount {m n : ℕ} : RatAffineLayer m n → ℕ
  | _ => n * (m + 1)

/-- Definitional unfolding of `NeuralNetwork.RatAffineLayer.paramCount`. -/
lemma paramCount_def {m n : ℕ} (L : RatAffineLayer m n) : L.paramCount = n * (m + 1) := by rfl

/-- Simplification of `RatAffineLayer.paramCount`. -/
@[simp, grind =]
lemma paramCount_eq {m n : ℕ} (L : RatAffineLayer m n) : L.paramCount = n * (m + 1) := by rfl

/-- Embeds a rational affine layer into a real `NeuralNetwork.AffineLayer` by casting every weight
and bias entry from `ℚ` to `ℝ`. -/
def toAffineLayer {m n : ℕ} (L : RatAffineLayer m n) : AffineLayer m n where
  weight := L.weight.map (Rat.cast : ℚ → ℝ)
  bias := fun i ↦ (L.bias i : ℝ)

/-- Definitional unfolding of `NeuralNetwork.RatAffineLayer.toAffineLayer`. -/
lemma toAffineLayer_def {m n : ℕ} (L : RatAffineLayer m n) :
    L.toAffineLayer = ⟨L.weight.map (Rat.cast : ℚ → ℝ), fun i ↦ (L.bias i : ℝ)⟩ := by rfl

/-- Weight entries of `L.toAffineLayer` are real casts of the entries of `L.weight`. -/
@[simp, grind =]
lemma weight_toAffineLayer {m n : ℕ} (L : RatAffineLayer m n) (i : Fin n) (j : Fin m) :
    L.toAffineLayer.weight i j = (L.weight i j : ℝ) := by rfl

/-- Bias entries of `L.toAffineLayer` are real casts of the entries of `L.bias`. -/
@[simp, grind =]
lemma bias_toAffineLayer {m n : ℕ} (L : RatAffineLayer m n) (i : Fin n) :
    L.toAffineLayer.bias i = (L.bias i : ℝ) := by rfl

/-- Casting a rational affine layer to `ℝ` preserves its parameter count. -/
@[simp, grind =]
lemma paramCount_toAffineLayer {m n : ℕ} (L : RatAffineLayer m n) :
    L.toAffineLayer.paramCount = L.paramCount := by rfl

/-- Rational affine layer evaluation commutes with the rational-to-real cast. -/
theorem eval_toAffineLayer {m n : ℕ} (L : RatAffineLayer m n) (x : Fin m → ℚ) (i : Fin n) :
    (L.eval x i : ℝ) = L.toAffineLayer.eval (fun j ↦ (x j : ℝ)) i := by
  rw [eval_apply, AffineLayer.eval_apply, bias_toAffineLayer, Rat.cast_add]
  simp only [Matrix.mulVec, dotProduct, weight_toAffineLayer, Rat.cast_sum, Rat.cast_mul]

end RatAffineLayer

end RatAffineLayer

/-! ### Chains of Rational Affine Layers -/

section RatANNChain

/-- A nonempty chain of dimension-compatible rational affine layers mapping `ℚ^m` to `ℚ^n`. -/
inductive RatANNChain : ℕ → ℕ → Type
  /-- A single-layer rational network consisting of one affine transformation. -/
  | single {m n : ℕ} (layer : RatAffineLayer m n) : RatANNChain m n
  /-- Prepending a rational affine layer `head : ℚ^m → ℚ^k` before a chain
  `tail : ℚ^k → ℚ^n`. -/
  | cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) : RatANNChain m n

namespace RatANNChain

/-- Number of affine transformations (depth `L ≥ 1`) in a `RatANNChain`. -/
def length : {m n : ℕ} → RatANNChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.length`. -/
lemma length_def {m n : ℕ} (c : RatANNChain m n) :
    c.length =
      match c with
      | single _ => 1
      | cons _ tail => tail.length + 1 := by
  cases c <;> rfl

/-- A single-layer chain has length `1`. -/
@[simp, grind =]
lemma length_single {m n : ℕ} (L : RatAffineLayer m n) :
    (single L).length = 1 := by rfl

/-- Prepending a layer increments the chain length by `1`. -/
@[simp, grind =]
lemma length_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) :
    (cons head tail).length = tail.length + 1 := by rfl

/-- Every `RatANNChain` has length at least `1`. -/
lemma one_le_length {m n : ℕ} (c : RatANNChain m n) : 1 ≤ c.length := by
  cases c <;> simp

/-- Every `RatANNChain` has strictly positive length. -/
lemma length_pos {m n : ℕ} (c : RatANNChain m n) : 0 < c.length :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one c.one_le_length

/-- Number of hidden layers `L - 1` in a `RatANNChain`. -/
def hiddenLength {m n : ℕ} (c : RatANNChain m n) : ℕ :=
  c.length - 1

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.hiddenLength`. -/
lemma hiddenLength_def {m n : ℕ} (c : RatANNChain m n) :
    c.hiddenLength = c.length - 1 := by rfl

/-- A single-layer chain has `0` hidden layers. -/
@[simp, grind =]
lemma hiddenLength_single {m n : ℕ} (L : RatAffineLayer m n) :
    (single L).hiddenLength = 0 := by rfl

/-- A cons chain `cons head tail` has `tail.length` hidden layers. -/
@[simp, grind =]
lemma hiddenLength_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) :
    (cons head tail).hiddenLength = tail.length := by rfl

/-- Dimension tuple `[l₀, l₁, …, l_L]` of a `RatANNChain`. -/
def dims : {m n : ℕ} → RatANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.dims`. -/
lemma dims_def {m n : ℕ} (c : RatANNChain m n) :
    c.dims =
      match c with
      | @single m n _ => [m, n]
      | @cons m _ _ _ tail => m :: tail.dims := by
  cases c <;> rfl

/-- The dimension list of a single-layer chain is `[m, n]`. -/
@[simp, grind =]
lemma dims_single {m n : ℕ} (L : RatAffineLayer m n) :
    (single L).dims = [m, n] := by rfl

/-- The dimension list of `cons head tail` prepends `m` to `tail.dims`. -/
@[simp, grind =]
lemma dims_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) :
    (cons head tail).dims = m :: tail.dims := by rfl

/-- The length of `c.dims` is `c.length + 1`. -/
@[simp, grind =]
lemma length_dims {m n : ℕ} (c : RatANNChain m n) :
    c.dims.length = c.length + 1 := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp [ih]

/-- Total number of rational scalar parameters across all layers of a `RatANNChain`. -/
def paramCount : {m n : ℕ} → RatANNChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head tail => head.paramCount + tail.paramCount

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.paramCount`. -/
lemma paramCount_def {m n : ℕ} (c : RatANNChain m n) :
    c.paramCount =
      match c with
      | single L => L.paramCount
      | cons head tail => head.paramCount + tail.paramCount := by
  cases c <;> rfl

/-- The parameter count of a single-layer chain is that layer's parameter count. -/
@[simp, grind =]
lemma paramCount_single {m n : ℕ} (L : RatAffineLayer m n) :
    (single L).paramCount = L.paramCount := by rfl

/-- The parameter count of `cons head tail` is the sum of head and tail parameter counts. -/
@[simp, grind =]
lemma paramCount_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) :
    (cons head tail).paramCount = head.paramCount + tail.paramCount := by rfl

/-- Exact rational ReLU realization `ℚ^m → ℚ^n` of a `RatANNChain`, applying `ratRelu`
coordinatewise after every hidden affine layer and the identity after the final output layer. -/
def realize {m n : ℕ} : RatANNChain m n → (Fin m → ℚ) → (Fin n → ℚ)
  | single L, x => L.eval x
  | cons head tail, x => tail.realize fun j ↦ ratRelu (head.eval x j)

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.realize`. -/
lemma realize_def {m n : ℕ} (c : RatANNChain m n) (x : Fin m → ℚ) :
    c.realize x =
      match c with
      | single L => L.eval x
      | cons head tail => tail.realize fun j ↦ ratRelu (head.eval x j) := by
  cases c <;> rfl

/-- Realization of a single-layer rational chain is affine evaluation. -/
@[simp, grind =]
lemma realize_single {m n : ℕ} (L : RatAffineLayer m n) (x : Fin m → ℚ) :
    (single L).realize x = L.eval x := by rfl

/-- Realization of `cons head tail` applies `head`, then coordinatewise `ratRelu`, then `tail`. -/
@[simp, grind =]
lemma realize_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n)
    (x : Fin m → ℚ) :
    (cons head tail).realize x = tail.realize fun j ↦ ratRelu (head.eval x j) := by rfl

/-- Embeds a `RatANNChain m n` into a real `NeuralNetwork.ANNChain m n` layerwise. -/
def toANNChain : {m n : ℕ} → RatANNChain m n → ANNChain m n
  | _, _, single L => ANNChain.single L.toAffineLayer
  | _, _, cons head tail => ANNChain.cons head.toAffineLayer tail.toANNChain

/-- Definitional unfolding of `NeuralNetwork.RatANNChain.toANNChain`. -/
lemma toANNChain_def {m n : ℕ} (c : RatANNChain m n) :
    c.toANNChain =
      match c with
      | single L => ANNChain.single L.toAffineLayer
      | cons head tail => ANNChain.cons head.toAffineLayer tail.toANNChain := by
  cases c <;> rfl

/-- Embedding of a single-layer chain. -/
@[simp, grind =]
lemma toANNChain_single {m n : ℕ} (L : RatAffineLayer m n) :
    (single L).toANNChain = ANNChain.single L.toAffineLayer := by rfl

/-- Embedding of a cons chain. -/
@[simp, grind =]
lemma toANNChain_cons {m k n : ℕ} (head : RatAffineLayer m k) (tail : RatANNChain k n) :
    (cons head tail).toANNChain = ANNChain.cons head.toAffineLayer tail.toANNChain := by rfl

/-- Embedding into `ANNChain` preserves chain length. -/
@[simp, grind =]
lemma length_toANNChain {m n : ℕ} (c : RatANNChain m n) :
    c.toANNChain.length = c.length := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp [ih]

/-- Embedding into `ANNChain` preserves hidden-layer count. -/
@[simp, grind =]
lemma hiddenLength_toANNChain {m n : ℕ} (c : RatANNChain m n) :
    c.toANNChain.hiddenLength = c.hiddenLength := by
  rw [ANNChain.hiddenLength_def, hiddenLength_def, length_toANNChain]

/-- Embedding into `ANNChain` preserves the dimension list. -/
@[simp, grind =]
lemma dims_toANNChain {m n : ℕ} (c : RatANNChain m n) :
    c.toANNChain.dims = c.dims := by
  induction c with
  | single L => rfl
  | cons head tail ih =>
    simp [ih]

/-- Embedding into `ANNChain` preserves the parameter count. -/
@[simp, grind =]
lemma paramCount_toANNChain {m n : ℕ} (c : RatANNChain m n) :
    c.toANNChain.paramCount = c.paramCount := by
  induction c with
  | single L =>
    simp [RatAffineLayer.paramCount_eq]
  | cons head tail ih =>
    simp [ih, RatAffineLayer.paramCount_eq]

/-- Rational ReLU realization commutes with the rational-to-real embedding into `ANNChain`. -/
theorem realize_toANNChain {m n : ℕ} (c : RatANNChain m n) (x : Fin m → ℚ) (i : Fin n) :
    (c.realize x i : ℝ) =
      c.toANNChain.realize NeuralNetwork.relu (fun j ↦ (x j : ℝ)) i := by
  induction c with
  | single L =>
    simpa using L.eval_toAffineLayer x i
  | cons head tail ih =>
    rw [realize_cons, toANNChain_cons, ANNChain.realize_cons, ih]
    congr 1
    funext j
    rw [multidimAct_apply, ratCast_ratRelu, head.eval_toAffineLayer]

end RatANNChain

end RatANNChain

/-! ### Bundled Rational ReLU Multilayer Perceptrons -/

section RatReLUMLP

/-- A bundled rational-weight ReLU multilayer perceptron mapping `ℚ^inDim` to `ℚ^outDim`. -/
@[ext]
structure RatReLUMLP (inDim outDim : ℕ) where
  /-- Nonempty sequence of rational affine layers. -/
  chain : RatANNChain inDim outDim

namespace RatReLUMLP

/-- Evaluates a rational ReLU MLP on a rational input vector `x : Fin m → ℚ`. -/
def eval {m n : ℕ} (N : RatReLUMLP m n) (x : Fin m → ℚ) : Fin n → ℚ :=
  N.chain.realize x

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.eval`. -/
lemma eval_def {m n : ℕ} (N : RatReLUMLP m n) (x : Fin m → ℚ) :
    N.eval x = N.chain.realize x := by rfl

/-- Coordinate evaluation of a rational ReLU MLP. -/
@[simp, grind =]
lemma eval_apply {m n : ℕ} (N : RatReLUMLP m n) (x : Fin m → ℚ) (i : Fin n) :
    N.eval x i = N.chain.realize x i := by rfl

/-- Evaluation of a `RatReLUMLP` built from a chain `c` reduces to `c.realize`. -/
@[simp, grind =]
lemma eval_mk {m n : ℕ} (c : RatANNChain m n) (x : Fin m → ℚ) :
    (mk c).eval x = c.realize x := by rfl

/-- Depth (number of affine layers) of a `RatReLUMLP`. -/
def length {m n : ℕ} (N : RatReLUMLP m n) : ℕ :=
  N.chain.length

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.length`. -/
lemma length_def {m n : ℕ} (N : RatReLUMLP m n) : N.length = N.chain.length := by rfl

/-- Depth of a `RatReLUMLP` built from a chain `c` reduces to `c.length`. -/
@[simp, grind =]
lemma length_mk {m n : ℕ} (c : RatANNChain m n) : (mk c).length = c.length := by rfl

/-- Number of hidden layers of a `RatReLUMLP`. -/
def hiddenLength {m n : ℕ} (N : RatReLUMLP m n) : ℕ :=
  N.chain.hiddenLength

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.hiddenLength`. -/
lemma hiddenLength_def {m n : ℕ} (N : RatReLUMLP m n) :
    N.hiddenLength = N.chain.hiddenLength := by rfl

/-- Hidden-layer count of a `RatReLUMLP` built from a chain `c` reduces to `c.hiddenLength`. -/
@[simp, grind =]
lemma hiddenLength_mk {m n : ℕ} (c : RatANNChain m n) :
    (mk c).hiddenLength = c.hiddenLength := by rfl

/-- Dimension tuple of a `RatReLUMLP`. -/
def dims {m n : ℕ} (N : RatReLUMLP m n) : List ℕ :=
  N.chain.dims

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.dims`. -/
lemma dims_def {m n : ℕ} (N : RatReLUMLP m n) : N.dims = N.chain.dims := by rfl

/-- Dimension tuple of a `RatReLUMLP` built from a chain `c` reduces to `c.dims`. -/
@[simp, grind =]
lemma dims_mk {m n : ℕ} (c : RatANNChain m n) : (mk c).dims = c.dims := by rfl

/-- Total rational parameter count of a `RatReLUMLP`. -/
def paramCount {m n : ℕ} (N : RatReLUMLP m n) : ℕ :=
  N.chain.paramCount

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.paramCount`. -/
lemma paramCount_def {m n : ℕ} (N : RatReLUMLP m n) :
    N.paramCount = N.chain.paramCount := by rfl

/-- Parameter count of a `RatReLUMLP` built from a chain `c` reduces to `c.paramCount`. -/
@[simp, grind =]
lemma paramCount_mk {m n : ℕ} (c : RatANNChain m n) : (mk c).paramCount = c.paramCount := by rfl

/-- Binary Boolean classification computed by a scalar-output `RatReLUMLP n 1` on `Fin n → Bool`,
encoding `true ↦ 1`, `false ↦ 0` and thresholding output coordinate `0` at `0`. -/
def evalBinary {n : ℕ} (N : RatReLUMLP n 1) (x : Fin n → Bool) : Bool :=
  thresholdStepBool (N.eval (fun i ↦ if x i then 1 else 0) 0)

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.evalBinary`. -/
lemma evalBinary_def {n : ℕ} (N : RatReLUMLP n 1) (x : Fin n → Bool) :
    N.evalBinary x = thresholdStepBool (N.eval (fun i ↦ if x i then 1 else 0) 0) := by rfl

/-- `N.evalBinary x = true` iff the scalar output on the `{0, 1}`-encoded input is nonnegative. -/
@[simp, grind =]
lemma evalBinary_eq_true_iff {n : ℕ} (N : RatReLUMLP n 1) (x : Fin n → Bool) :
    N.evalBinary x = true ↔ 0 ≤ N.eval (fun i ↦ if x i then 1 else 0) 0 := by
  rw [evalBinary_def, thresholdStepBool_eq_true_iff]

/-- `N.evalBinary x = false` iff the scalar output on the `{0, 1}`-encoded input is negative. -/
@[simp, grind =]
lemma evalBinary_eq_false_iff {n : ℕ} (N : RatReLUMLP n 1) (x : Fin n → Bool) :
    N.evalBinary x = false ↔ N.eval (fun i ↦ if x i then 1 else 0) 0 < 0 := by
  rw [evalBinary_def, thresholdStepBool_eq_false_iff]

/-- Embeds a `RatReLUMLP m n` into the canonical real `NeuralNetwork.ANN` carrier. -/
@[expose] def toANN {m n : ℕ} (N : RatReLUMLP m n) : ANN :=
  ⟨m, n, N.chain.toANNChain⟩

/-- Definitional unfolding of `NeuralNetwork.RatReLUMLP.toANN`. -/
lemma toANN_def {m n : ℕ} (N : RatReLUMLP m n) :
    N.toANN = ⟨m, n, N.chain.toANNChain⟩ := by rfl

/-- Input dimension of `N.toANN` equals `m`. -/
@[simp, grind =]
lemma inDim_toANN {m n : ℕ} (N : RatReLUMLP m n) : N.toANN.inDim = m := by rfl

/-- Output dimension of `N.toANN` equals `n`. -/
@[simp, grind =]
lemma outDim_toANN {m n : ℕ} (N : RatReLUMLP m n) : N.toANN.outDim = n := by rfl

/-- Underlying layer chain of `N.toANN` equals `N.chain.toANNChain`. -/
@[simp, grind =]
lemma chain_toANN {m n : ℕ} (N : RatReLUMLP m n) : N.toANN.chain = N.chain.toANNChain := by rfl

/-- Embedding into `ANN` preserves depth. -/
@[simp, grind =]
lemma length_toANN {m n : ℕ} (N : RatReLUMLP m n) : N.toANN.length = N.length := by
  rw [toANN_def, ANN.length_mk, RatANNChain.length_toANNChain, length_def]

/-- Embedding into `ANN` preserves hidden-layer count. -/
@[simp, grind =]
lemma hiddenLength_toANN {m n : ℕ} (N : RatReLUMLP m n) :
    N.toANN.hiddenLength = N.hiddenLength := by
  rw [toANN_def, ANN.hiddenLength_mk, RatANNChain.hiddenLength_toANNChain, hiddenLength_def]

/-- Embedding into `ANN` preserves the dimension tuple. -/
@[simp, grind =]
lemma dims_toANN {m n : ℕ} (N : RatReLUMLP m n) : N.toANN.dims = N.dims := by
  rw [toANN_def, ANN.dims_mk, RatANNChain.dims_toANNChain, dims_def]

/-- Embedding into `ANN` preserves the total parameter count. -/
@[simp, grind =]
lemma paramCount_toANN {m n : ℕ} (N : RatReLUMLP m n) :
    N.toANN.paramCount = N.paramCount := by
  rw [toANN_def, ANN.paramCount_mk, RatANNChain.paramCount_toANNChain, paramCount_def]

/-- Evaluation of a `RatReLUMLP` commutes with the rational-to-real embedding into `ANN`. -/
theorem eval_toANN {m n : ℕ} (N : RatReLUMLP m n) (x : Fin m → ℚ) (i : Fin n) :
    (N.eval x i : ℝ) =
      N.toANN.realize NeuralNetwork.relu (fun j ↦ (x j : ℝ)) i := by
  rw [eval_apply]
  exact N.chain.realize_toANNChain x i

end RatReLUMLP

end RatReLUMLP

/-! ### Concrete Non-Vacuity Witness: 2-Layer ReLU MLP for XOR -/

section Witness

/-- Hidden rational affine layer `(x₀, x₁) ↦ (x₀ + x₁, x₀ + x₁ - 1)` for the 2-layer XOR MLP. -/
def xorHiddenLayer : RatAffineLayer 2 2 where
  weight := Matrix.of ![![1, 1], ![1, 1]]
  bias := ![0, -1]

/-- Definitional unfolding of `NeuralNetwork.xorHiddenLayer`. -/
lemma xorHiddenLayer_def :
    xorHiddenLayer = ⟨Matrix.of ![![1, 1], ![1, 1]], ![0, -1]⟩ := by rfl

/-- Output rational affine layer `(h₀, h₁) ↦ h₀ - 2 h₁ - 1/2` for the 2-layer XOR MLP. -/
def xorOutputLayer : RatAffineLayer 2 1 where
  weight := Matrix.of ![![1, -2]]
  bias := ![-1 / 2]

/-- Definitional unfolding of `NeuralNetwork.xorOutputLayer`. -/
lemma xorOutputLayer_def :
    xorOutputLayer = ⟨Matrix.of ![![1, -2]], ![-1 / 2]⟩ := by rfl

/-- Concrete 2-layer rational ReLU MLP of architecture `[2, 2, 1]` computing Boolean XOR. -/
def xorRatMLP : RatReLUMLP 2 1 :=
  ⟨RatANNChain.cons xorHiddenLayer (RatANNChain.single xorOutputLayer)⟩

/-- Definitional unfolding of `NeuralNetwork.xorRatMLP`. -/
lemma xorRatMLP_def :
    xorRatMLP = ⟨RatANNChain.cons xorHiddenLayer (RatANNChain.single xorOutputLayer)⟩ := by rfl

/-- `xorRatMLP` has depth `2`. -/
theorem xorRatMLP_length : xorRatMLP.length = 2 := by
  rw [RatReLUMLP.length_def, xorRatMLP_def]
  rfl

/-- `xorRatMLP` has dimension tuple `[2, 2, 1]`. -/
theorem xorRatMLP_dims : xorRatMLP.dims = [2, 2, 1] := by
  rw [RatReLUMLP.dims_def, xorRatMLP_def]
  rfl

/-- On every 2-bit Boolean input `x : Fin 2 → Bool`, `xorRatMLP.evalBinary x` equals
`xor (x 0) (x 1)`. -/
theorem xorRatMLP_evalBinary (x : Fin 2 → Bool) :
    xorRatMLP.evalBinary x = xor (x 0) (x 1) := by
  rw [RatReLUMLP.evalBinary_def, thresholdStepBool_def, xorRatMLP_def, RatReLUMLP.eval_apply,
    RatANNChain.realize_cons, RatANNChain.realize_single]
  have h01 : ∀ (a b : Bool),
      xorOutputLayer.eval
        (fun j ↦ ratRelu (xorHiddenLayer.eval
          (fun i ↦ if (if i = 0 then a else b) then 1 else 0) j)) 0 =
      if xor a b then (1 / 2 : ℚ) else (-1 / 2 : ℚ) := by
    intro a b
    cases a <;> cases b <;>
      simp [xorOutputLayer_def, xorHiddenLayer_def, RatAffineLayer.eval_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, ratRelu_def] <;>
      norm_num
  have hx : (fun i : Fin 2 ↦ if x i then (1 : ℚ) else 0) =
      fun i ↦ if (if i = 0 then x 0 else x 1) then 1 else 0 := by
    funext i
    fin_cases i <;> rfl
  rw [hx, h01 (x 0) (x 1)]
  cases x 0 <;> cases x 1 <;> norm_num

end Witness

end NeuralNetwork
