module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Artificial Neural Network Architecture and Realizations

This module establishes the foundational definitions of feedforward artificial neural networks
(ANNs) with affine layers, their structural invariants (input/output dimensions, layer count,
hidden-layer counts and widths, dimension tuples, parameter counts, and positive-dimension
predicates), coordinatewise multidimensional activation maps, and network realizations on both
coordinate spaces `Fin d → ℝ` and Euclidean spaces `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- `NeuralNetwork.castVec`: dimension-equality transport between `Fin n → ℝ` and `Fin m → ℝ`.
- `NeuralNetwork.multidimAct`, `NeuralNetwork.continuous_multidimAct`: coordinatewise
  multidimensional activation map `x ↦ (a (x i))_i` and its continuity.
- `NeuralNetwork.AffineLayer`, `NeuralNetwork.AffineLayer.paramCount`,
  `NeuralNetwork.AffineLayer.eval`, `NeuralNetwork.AffineLayer.continuous_eval`,
  `NeuralNetwork.AffineLayer.comp`, `NeuralNetwork.AffineLayer.eval_comp`,
  `NeuralNetwork.AffineLayer.comp_assoc`, `NeuralNetwork.AffineLayer.cast`:
  affine transformations `x ↦ W x + B` between finite-dimensional real coordinate spaces.
- `NeuralNetwork.ANNChain`: nonempty inductively chained sequence of compatible affine layers
  with invariants `length`, `hiddenLength`, `hiddenDim`, `dims`, `dimAt`, `paramCount`,
  `HasPosDims`, `layerAt`, `cast`, `realize`, and `continuous_realize`.
- `NeuralNetwork.ANN`: bundled artificial neural network with `inDim`, `outDim`, `chain`,
  `ANN.single`, `ANN.length`, `ANN.hiddenLength`, `ANN.hiddenDim`, `ANN.dims`, `ANN.dimAt`,
  `ANN.paramCount`, `ANN.HasPosDims`, `ANN.layerAt`, `ANN.realize`, `ANN.realizeAt`,
  `ANN.continuous_realize`, `ANN.continuous_realizeAt`, `ANN.realizeEuclidVec`,
  `ANN.continuous_realizeEuclidVec`, `ANN.realizeEuclidScalar`,
  `ANN.continuous_realizeEuclidScalar`.
- Dimension-invariance and non-vacuity theorems: `ANN.dims_eq_ofFn_dimAt`,
  `ANN.paramCount_eq_sum_dimAt`, `ANN.inDim_eq_of_dims_eq`, `ANN.outDim_eq_of_dims_eq`,
  `ANN.length_eq_of_dims_eq`, `ANN.dimAt_eq_of_dims_eq`, `ANN.paramCount_eq_of_dims_eq`,
  `ANN.exists_hasPosDims`, `ANN.exists_not_hasPosDims`.
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Dimension Casts and Multidimensional Activations -/

section CastAndActivation

/-- Transport a coordinate vector along a dimension equality `h : m = n`. -/
def castVec {m n : ℕ} (h : m = n) (x : Fin n → ℝ) : Fin m → ℝ :=
  fun i ↦ x (i.cast h)

lemma castVec_def {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    castVec h x = fun i ↦ x (i.cast h) := rfl

@[simp, grind =]
lemma castVec_apply {m n : ℕ} (h : m = n) (x : Fin n → ℝ) (i : Fin m) :
    castVec h x i = x (i.cast h) := rfl

@[simp, grind =]
lemma castVec_rfl {n : ℕ} (x : Fin n → ℝ) : castVec rfl x = x := rfl

@[simp, grind =]
lemma castVec_castVec {l m n : ℕ} (h₁ : l = m) (h₂ : m = n) (x : Fin n → ℝ) :
    castVec h₁ (castVec h₂ x) = castVec (h₁.trans h₂) x := rfl

@[simp, grind =]
lemma castVec_zero {m n : ℕ} (h : m = n) : castVec h (0 : Fin n → ℝ) = 0 := rfl

@[simp, grind =]
lemma castVec_add {m n : ℕ} (h : m = n) (x y : Fin n → ℝ) :
    castVec h (x + y) = castVec h x + castVec h y := rfl

@[simp, grind =]
lemma castVec_smul {m n : ℕ} (h : m = n) (c : ℝ) (x : Fin n → ℝ) :
    castVec h (c • x) = c • castVec h x := rfl

lemma castVec_eq_rec {m n : ℕ} (h : m = n) (x : Fin n → ℝ) : castVec h x = h ▸ x := by
  subst h; rfl

lemma castVec_injective {m n : ℕ} (h : m = n) : Function.Injective (castVec h) := by
  subst h; exact Function.injective_id

/-- Dimension transport `castVec h` is continuous on `Fin n → ℝ`. -/
theorem continuous_castVec {m n : ℕ} (h : m = n) : Continuous (castVec h) :=
  continuous_pi fun i ↦ continuous_apply (i.cast h)

/-- Coordinatewise `d`-dimensional version of a scalar activation function `a : ℝ → ℝ`,
mapping `x ↦ (a (x i))_i`. -/
def multidimAct (a : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ a (x i)

lemma multidimAct_def (a : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) :
    multidimAct a x = fun i ↦ a (x i) := rfl

@[simp, grind =]
lemma multidimAct_apply (a : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    multidimAct a x i = a (x i) := rfl

@[simp, grind =]
lemma multidimAct_id {d : ℕ} (x : Fin d → ℝ) : multidimAct id x = x := rfl

@[simp, grind =]
lemma multidimAct_comp (a b : ℝ → ℝ) {d : ℕ} (x : Fin d → ℝ) :
    multidimAct (a ∘ b) x = multidimAct a (multidimAct b x) := rfl

@[simp, grind =]
lemma castVec_multidimAct (a : ℝ → ℝ) {m n : ℕ} (h : m = n) (x : Fin n → ℝ) :
    castVec h (multidimAct a x) = multidimAct a (castVec h x) := rfl

/-- If `a : ℝ → ℝ` is continuous, then its coordinatewise `d`-dimensional activation
`multidimAct a` is continuous on `Fin d → ℝ`. -/
theorem continuous_multidimAct {a : ℝ → ℝ} (ha : Continuous a) {d : ℕ} :
    Continuous (multidimAct a (d := d)) :=
  continuous_pi fun i ↦ ha.comp (continuous_apply i)

end CastAndActivation

/-! ### Affine Layers -/

section AffineLayer

/-- A single affine layer of a feedforward neural network mapping `ℝ^inDim` to `ℝ^outDim`
via `x ↦ weight *ᵥ x + bias`. -/
@[ext]
structure AffineLayer (inDim outDim : ℕ) where
  /-- Weight matrix `W ∈ ℝ^{outDim × inDim}`. -/
  weight : Matrix (Fin outDim) (Fin inDim) ℝ
  /-- Bias vector `B ∈ ℝ^{outDim}`. -/
  bias : Fin outDim → ℝ

namespace AffineLayer

/-- Number of scalar parameters `outDim * (inDim + 1)` stored in an `AffineLayer inDim outDim`. -/
def paramCount {m n : ℕ} : AffineLayer m n → ℕ
  | _ => n * (m + 1)

@[simp, grind =]
lemma paramCount_eq {m n : ℕ} (L : AffineLayer m n) : L.paramCount = n * (m + 1) := rfl

/-- Affine map `x ↦ L.weight *ᵥ x + L.bias` realized by an `AffineLayer`. -/
def eval {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) : Fin n → ℝ :=
  L.weight.mulVec x + L.bias

lemma eval_def {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    L.eval x = L.weight.mulVec x + L.bias := rfl

@[simp, grind =]
lemma eval_apply {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) (i : Fin n) :
    L.eval x i = (L.weight.mulVec x) i + L.bias i := rfl

/-- Every affine layer defines a continuous map `(Fin m → ℝ) → (Fin n → ℝ)`. -/
theorem continuous_eval {m n : ℕ} (L : AffineLayer m n) : Continuous L.eval := by
  refine continuous_pi fun i ↦ ?_
  change Continuous fun x : Fin m → ℝ ↦ (∑ j : Fin m, L.weight i j * x j) + L.bias i
  fun_prop

/-- Composition of compatible affine layers `L₂ ∘ L₁`, with weight `L₂.weight * L₁.weight`
and bias `L₂.weight *ᵥ L₁.bias + L₂.bias`. -/
def comp {m k n : ℕ} (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) : AffineLayer m n where
  weight := L₂.weight * L₁.weight
  bias := L₂.weight.mulVec L₁.bias + L₂.bias

@[simp, grind =]
lemma weight_comp {m k n : ℕ} (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) :
    (L₂.comp L₁).weight = L₂.weight * L₁.weight := rfl

@[simp, grind =]
lemma bias_comp {m k n : ℕ} (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) :
    (L₂.comp L₁).bias = L₂.weight.mulVec L₁.bias + L₂.bias := rfl

/-- Evaluation of a composed affine layer equals composition of evaluations. -/
@[simp, grind =]
theorem eval_comp {m k n : ℕ} (L₂ : AffineLayer k n) (L₁ : AffineLayer m k) (x : Fin m → ℝ) :
    (L₂.comp L₁).eval x = L₂.eval (L₁.eval x) := by
  simp [eval, comp, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Composition of affine layers is associative. -/
theorem comp_assoc {m k l n : ℕ}
    (L₃ : AffineLayer l n) (L₂ : AffineLayer k l) (L₁ : AffineLayer m k) :
    (L₃.comp L₂).comp L₁ = L₃.comp (L₂.comp L₁) := by
  ext i j
  · simp [Matrix.mul_assoc]
  · simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Transport an `AffineLayer` along dimension equalities `hm : m = m'` and `hn : n = n'`. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : AffineLayer m n) :
    AffineLayer m' n' :=
  hm ▸ hn ▸ L

@[simp, grind =]
lemma cast_rfl {m n : ℕ} (L : AffineLayer m n) : L.cast rfl rfl = L := rfl

@[simp, grind =]
lemma cast_cast {m n m' n' m'' n'' : ℕ}
    (hm : m = m') (hn : n = n') (hm' : m' = m'') (hn' : n' = n'') (L : AffineLayer m n) :
    (L.cast hm hn).cast hm' hn' = L.cast (hm.trans hm') (hn.trans hn') := by
  subst hm; subst hn; subst hm'; subst hn'; rfl

@[simp, grind =]
lemma eval_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : AffineLayer m n)
    (x : Fin m' → ℝ) :
    (L.cast hm hn).eval x = castVec hn.symm (L.eval (castVec hm x)) := by
  subst hm; subst hn; rfl

@[simp, grind =]
lemma weight_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : AffineLayer m n)
    (i : Fin n') (j : Fin m') :
    (L.cast hm hn).weight i j = L.weight (i.cast hn.symm) (j.cast hm.symm) := by
  subst hm; subst hn; rfl

@[simp, grind =]
lemma bias_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : AffineLayer m n)
    (i : Fin n') :
    (L.cast hm hn).bias i = L.bias (i.cast hn.symm) := by
  subst hm; subst hn; rfl

end AffineLayer

end AffineLayer

/-! ### Nonempty Chains of Affine Layers -/

section ANNChain

/-- A nonempty chain of dimension-compatible affine layers mapping `ℝ^m` to `ℝ^n`. -/
inductive ANNChain : ℕ → ℕ → Type
  /-- A single-layer network consisting of one affine transformation. -/
  | single {m n : ℕ} (layer : AffineLayer m n) : ANNChain m n
  /-- Prepending an affine layer `head : ℝ^m → ℝ^k` before a chain `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) : ANNChain m n

namespace ANNChain

/-- Number of affine transformations (depth / length `L ≥ 1`) in an `ANNChain`. -/
def length : {m n : ℕ} → ANNChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

@[simp, grind =]
lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl

@[simp, grind =]
lemma length_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).length = tail.length + 1 := rfl

lemma one_le_length {m n : ℕ} (c : ANNChain m n) : 1 ≤ c.length := by
  cases c with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

lemma length_pos {m n : ℕ} (c : ANNChain m n) : 0 < c.length := c.one_le_length

/-- Number of hidden layers `L - 1` of an `ANNChain`. -/
def hiddenLength {m n : ℕ} (c : ANNChain m n) : ℕ := c.length - 1

lemma hiddenLength_def {m n : ℕ} (c : ANNChain m n) : c.hiddenLength = c.length - 1 := rfl

@[simp, grind =]
lemma hiddenLength_single {m n : ℕ} (L : AffineLayer m n) : (single L).hiddenLength = 0 := rfl

@[simp, grind =]
lemma hiddenLength_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).hiddenLength = tail.length := rfl

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of an `ANNChain`. -/
def dims : {m n : ℕ} → ANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =]
lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl

@[simp, grind =]
lemma dims_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).dims = m :: tail.dims := rfl

@[simp, grind =]
lemma length_dims {m n : ℕ} (c : ANNChain m n) : c.dims.length = c.length + 1 := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [ih]

lemma two_le_length_dims {m n : ℕ} (c : ANNChain m n) : 2 ≤ c.dims.length := by
  have h := c.one_le_length; rw [length_dims]; omega

lemma dims_ne_nil {m n : ℕ} (c : ANNChain m n) : c.dims ≠ [] := by
  cases c <;> simp

lemma head_dims {m n : ℕ} (c : ANNChain m n) : c.dims.head c.dims_ne_nil = m := by
  cases c <;> rfl

lemma getLast_dims {m n : ℕ} (c : ANNChain m n) : c.dims.getLast c.dims_ne_nil = n := by
  induction c with
  | single _ => rfl
  | cons _ tail ih => simp [dims_cons, List.getLast_cons tail.dims_ne_nil, ih]

/-- List of hidden-layer dimensions `[l₁, ..., l_{L-1}]` of an `ANNChain`. -/
def hiddenDim {m n : ℕ} (c : ANNChain m n) : List ℕ := c.dims.tail.dropLast

lemma hiddenDim_def {m n : ℕ} (c : ANNChain m n) : c.hiddenDim = c.dims.tail.dropLast := rfl

@[simp, grind =]
lemma hiddenDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).hiddenDim = [] := rfl

@[simp, grind =]
lemma hiddenDim_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).hiddenDim = tail.dims.dropLast := rfl

@[simp, grind =]
lemma length_hiddenDim {m n : ℕ} (c : ANNChain m n) : c.hiddenDim.length = c.hiddenLength := by
  rw [hiddenDim_def, List.length_dropLast, List.length_tail, length_dims, hiddenLength_def]
  omega

/-- Dimension `l_k` at level `k` of an `ANNChain`, returning `0` when `k > c.length`. -/
def dimAt {m n : ℕ} (c : ANNChain m n) (k : ℕ) : ℕ :=
  go k c
where
  /-- Recursive helper computing the dimension at level `k` of a layer chain. -/
  go : ℕ → {m n : ℕ} → ANNChain m n → ℕ
    | 0, m, _, _ => m
    | k + 1, _, n, single _ => if k = 0 then n else 0
    | k + 1, _, _, cons _ tail => go k tail

lemma dimAt_eq_getD {m n : ℕ} (c : ANNChain m n) (k : ℕ) : c.dimAt k = c.dims.getD k 0 := by
  induction c generalizing k with
  | single _ =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl
  | cons _ tail ih =>
    cases k with
    | zero => rfl
    | succ k' => exact ih k'

@[simp, grind =]
lemma dimAt_zero {m n : ℕ} (c : ANNChain m n) : c.dimAt 0 = m := rfl

@[simp, grind =]
lemma dimAt_single_one {m n : ℕ} (L : AffineLayer m n) : (single L).dimAt 1 = n := rfl

@[simp, grind =]
lemma dimAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) (i : ℕ) :
    (cons head tail).dimAt (i + 1) = tail.dimAt i := rfl

@[simp, grind =]
lemma dimAt_length {m n : ℕ} (c : ANNChain m n) : c.dimAt c.length = n := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simpa using ih

lemma dimAt_eq_zero_of_gt {m n : ℕ} (c : ANNChain m n) {k : ℕ} (hk : c.length < k) :
    c.dimAt k = 0 := by
  rw [dimAt_eq_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [length_dims]; omega)]
  rfl

/-- The dimension tuple `c.dims` is given by `List.ofFn` of `c.dimAt` on `Fin (c.length + 1)`. -/
theorem dims_eq_ofFn_dimAt {m n : ℕ} (c : ANNChain m n) :
    c.dims = List.ofFn (fun k : Fin (c.length + 1) ↦ c.dimAt k) := by
  induction c with
  | single _ => simp [List.ofFn_succ]
  | cons _ tail ih =>
    rw [dims_cons, length_cons, List.ofFn_succ]
    simp [ih]

/-- Total scalar parameter count `∑_{k=1}^L l_k (l_{k-1} + 1)` of an `ANNChain`. -/
def paramCount : {m n : ℕ} → ANNChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head tail => head.paramCount + tail.paramCount

@[simp, grind =]
lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl

@[simp, grind =]
lemma paramCount_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).paramCount = k * (m + 1) + tail.paramCount := rfl

/-- Parameter count equals `∑ k ∈ Finset.range c.length, c.dimAt (k + 1) * (c.dimAt k + 1)`. -/
theorem paramCount_eq_sum_dimAt {m n : ℕ} (c : ANNChain m n) :
    c.paramCount = ∑ k ∈ Finset.range c.length, c.dimAt (k + 1) * (c.dimAt k + 1) := by
  induction c with
  | single L => simp
  | cons head tail ih =>
    rw [paramCount_cons, length_cons, Finset.sum_range_succ', add_comm]
    simp [ih]

/-- Predicate asserting that every layer dimension `l_k` in `c.dims` is strictly positive. -/
def HasPosDims {m n : ℕ} (c : ANNChain m n) : Prop :=
  ∀ d ∈ c.dims, 0 < d

lemma hasPosDims_def {m n : ℕ} (c : ANNChain m n) : c.HasPosDims ↔ ∀ d ∈ c.dims, 0 < d :=
  Iff.rfl

@[simp, grind =]
lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by
  simp [HasPosDims]

@[simp, grind =]
lemma hasPosDims_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).HasPosDims ↔ 0 < m ∧ tail.HasPosDims := by
  simp [HasPosDims]

/-- A chain has positive dimensions iff `0 < c.dimAt k` for all `k ≤ c.length`. -/
theorem hasPosDims_iff {m n : ℕ} (c : ANNChain m n) :
    c.HasPosDims ↔ ∀ k ≤ c.length, 0 < c.dimAt k := by
  induction c with
  | single L =>
    rw [hasPosDims_single]
    constructor
    · rintro ⟨hm, hn⟩ k hk
      simp only [length_single] at hk
      match k with
      | 0 => exact hm
      | 1 => exact hn
      | _ + 2 => omega
    · intro h
      exact ⟨h 0 (Nat.zero_le _), h 1 le_rfl⟩
  | cons head tail ih =>
    rw [hasPosDims_cons, ih]
    constructor
    · rintro ⟨hm, htail⟩ k hk
      cases k with
      | zero => exact hm
      | succ k' => exact htail k' (by simp at hk; omega)
    · intro h
      refine ⟨h 0 (Nat.zero_le _), fun k hk ↦ ?_⟩
      exact h (k + 1) (by simp; omega)

lemma inDim_pos_of_hasPosDims {m n : ℕ} {c : ANNChain m n} (h : c.HasPosDims) : 0 < m :=
  (c.hasPosDims_iff.mp h) 0 (Nat.zero_le _)

lemma outDim_pos_of_hasPosDims {m n : ℕ} {c : ANNChain m n} (h : c.HasPosDims) : 0 < n := by
  simpa using (c.hasPosDims_iff.mp h) c.length le_rfl

/-- Extract the `j`-th affine layer of `c` as an `AffineLayer (c.dimAt j) (c.dimAt (j + 1))`.
For `j ≥ c.length`, `c.dimAt (j + 1) = 0` and this returns the unique zero layer. -/
def layerAt : {m n : ℕ} → (c : ANNChain m n) → (j : ℕ) →
    AffineLayer (c.dimAt j) (c.dimAt (j + 1))
  | _, _, single L, 0 => L
  | _, _, single _, _ + 1 => ⟨0, 0⟩
  | _, _, cons head _, 0 => head
  | _, _, cons _ tail, j + 1 => tail.layerAt j

@[simp, grind =]
lemma layerAt_single_zero {m n : ℕ} (L : AffineLayer m n) : (single L).layerAt 0 = L := rfl

@[simp, grind =]
lemma layerAt_cons_zero {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) :
    (cons head tail).layerAt 0 = head := rfl

@[simp, grind =]
lemma layerAt_cons_succ {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n) (j : ℕ) :
    (cons head tail).layerAt (j + 1) = tail.layerAt j := rfl

/-- Transport an `ANNChain` along endpoint dimension equalities `hm : m = m'` and `hn : n = n'`. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) : ANNChain m' n' :=
  hm ▸ hn ▸ c

@[simp, grind =]
lemma cast_rfl {m n : ℕ} (c : ANNChain m n) : c.cast rfl rfl = c := rfl

@[simp, grind =]
lemma cast_cast {m n m' n' m'' n'' : ℕ}
    (hm : m = m') (hn : n = n') (hm' : m' = m'') (hn' : n' = n'') (c : ANNChain m n) :
    (c.cast hm hn).cast hm' hn' = c.cast (hm.trans hm') (hn.trans hn') := by
  subst hm; subst hn; subst hm'; subst hn'; rfl

@[simp, grind =]
lemma length_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).length = c.length := by subst hm; subst hn; rfl

@[simp, grind =]
lemma dims_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).dims = c.dims := by subst hm; subst hn; rfl

@[simp, grind =]
lemma dimAt_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) (k : ℕ) :
    (c.cast hm hn).dimAt k = c.dimAt k := by subst hm; subst hn; rfl

@[simp, grind =]
lemma paramCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).paramCount = c.paramCount := by subst hm; subst hn; rfl

@[simp, grind =]
lemma hasPosDims_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n) :
    (c.cast hm hn).HasPosDims ↔ c.HasPosDims := by subst hm; subst hn; rfl

/-- Realization `ℝ^m → ℝ^n` of an `ANNChain` with scalar activation function `a : ℝ → ℝ`.
The activation `multidimAct a` is applied after every affine layer except the final output layer. -/
def realize {m n : ℕ} : ANNChain m n → (ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, _, x => L.eval x
  | cons head tail, a, x => tail.realize a (multidimAct a (head.eval x))

@[simp, grind =]
lemma realize_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).realize a x = L.eval x := rfl

@[simp, grind =]
lemma realize_cons {m k n : ℕ} (head : AffineLayer m k) (tail : ANNChain k n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).realize a x = tail.realize a (multidimAct a (head.eval x)) := rfl

@[simp, grind =]
lemma realize_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m' → ℝ) :
    (c.cast hm hn).realize a x = castVec hn.symm (c.realize a (castVec hm x)) := by
  subst hm; subst hn; rfl

/-- For every continuous activation `a : ℝ → ℝ`, the realization `c.realize a` is continuous. -/
theorem continuous_realize {m n : ℕ} (c : ANNChain m n) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (c.realize a) := by
  induction c with
  | single L => exact L.continuous_eval
  | cons head tail ih =>
    exact ih.comp ((continuous_multidimAct ha).comp head.continuous_eval)

end ANNChain

end ANNChain

/-! ### Bundled Artificial Neural Networks -/

section ANN

/-- A feedforward artificial neural network bundling its input dimension `inDim`, output
dimension `outDim`, and nonempty chain of compatible affine layers `chain`. -/
@[ext]
structure ANN where
  /-- Input dimension `l₀`. -/
  inDim : ℕ
  /-- Output dimension `l_L`. -/
  outDim : ℕ
  /-- Sequence of affine layers mapping `ℝ^inDim` to `ℝ^outDim`. -/
  chain : ANNChain inDim outDim

namespace ANN

/-- Construct a single-layer ANN from an `AffineLayer m n`. -/
def single {m n : ℕ} (L : AffineLayer m n) : ANN :=
  ⟨m, n, ANNChain.single L⟩

@[simp, grind =]
lemma inDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).inDim = m := rfl

@[simp, grind =]
lemma outDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).outDim = n := rfl

@[simp, grind =]
lemma chain_single {m n : ℕ} (L : AffineLayer m n) : (single L).chain = ANNChain.single L := rfl

/-- Number of affine transformations (depth / length `L ≥ 1`) of an `ANN`. -/
def length (Φ : ANN) : ℕ := Φ.chain.length

@[simp, grind =]
lemma length_mk (m n : ℕ) (c : ANNChain m n) : (ANN.mk m n c).length = c.length := rfl

@[simp, grind =]
lemma length_single {m n : ℕ} (L : AffineLayer m n) : (single L).length = 1 := rfl

/-- Every ANN has at least one affine layer (`1 ≤ Φ.length`). -/
theorem one_le_length (Φ : ANN) : 1 ≤ Φ.length := Φ.chain.one_le_length

lemma length_pos (Φ : ANN) : 0 < Φ.length := Φ.one_le_length

/-- Number of hidden layers `Φ.length - 1` of an `ANN`. -/
def hiddenLength (Φ : ANN) : ℕ := Φ.chain.hiddenLength

lemma hiddenLength_def (Φ : ANN) : Φ.hiddenLength = Φ.length - 1 := rfl

@[simp, grind =]
lemma hiddenLength_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).hiddenLength = c.hiddenLength := rfl

@[simp, grind =]
lemma hiddenLength_single {m n : ℕ} (L : AffineLayer m n) : (single L).hiddenLength = 0 := rfl

/-- Dimension tuple `[l₀, l₁, ..., l_L]` of an `ANN`. -/
def dims (Φ : ANN) : List ℕ := Φ.chain.dims

@[simp, grind =]
lemma dims_mk (m n : ℕ) (c : ANNChain m n) : (ANN.mk m n c).dims = c.dims := rfl

@[simp, grind =]
lemma dims_single {m n : ℕ} (L : AffineLayer m n) : (single L).dims = [m, n] := rfl

@[simp, grind =]
lemma length_dims (Φ : ANN) : Φ.dims.length = Φ.length + 1 := Φ.chain.length_dims

/-- Every ANN has a dimension tuple of length at least `2`. -/
theorem two_le_length_dims (Φ : ANN) : 2 ≤ Φ.dims.length := Φ.chain.two_le_length_dims

lemma dims_ne_nil (Φ : ANN) : Φ.dims ≠ [] := Φ.chain.dims_ne_nil

/-- List of hidden-layer dimensions `[l₁, ..., l_{L-1}]` of an `ANN`. -/
def hiddenDim (Φ : ANN) : List ℕ := Φ.chain.hiddenDim

lemma hiddenDim_def (Φ : ANN) : Φ.hiddenDim = Φ.dims.tail.dropLast := rfl

@[simp, grind =]
lemma hiddenDim_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).hiddenDim = c.hiddenDim := rfl

@[simp, grind =]
lemma hiddenDim_single {m n : ℕ} (L : AffineLayer m n) : (single L).hiddenDim = [] := rfl

@[simp, grind =]
lemma length_hiddenDim (Φ : ANN) : Φ.hiddenDim.length = Φ.hiddenLength :=
  Φ.chain.length_hiddenDim

/-- Dimension `l_k` at level `k` of an `ANN`, returning `0` when `k > Φ.length`. -/
def dimAt (Φ : ANN) (k : ℕ) : ℕ := Φ.chain.dimAt k

lemma dimAt_def (Φ : ANN) (k : ℕ) : Φ.dimAt k = Φ.dims.getD k 0 :=
  Φ.chain.dimAt_eq_getD k

@[simp, grind =]
lemma dimAt_mk (m n : ℕ) (c : ANNChain m n) (k : ℕ) :
    (ANN.mk m n c).dimAt k = c.dimAt k := rfl

@[simp, grind =]
lemma dimAt_zero (Φ : ANN) : Φ.dimAt 0 = Φ.inDim := Φ.chain.dimAt_zero

@[simp, grind =]
lemma dimAt_length (Φ : ANN) : Φ.dimAt Φ.length = Φ.outDim := Φ.chain.dimAt_length

lemma dimAt_eq_zero_of_gt (Φ : ANN) {k : ℕ} (hk : Φ.length < k) : Φ.dimAt k = 0 :=
  Φ.chain.dimAt_eq_zero_of_gt hk

/-- The dimension tuple `Φ.dims` equals `List.ofFn (fun k : Fin (Φ.length + 1) ↦ Φ.dimAt k)`. -/
theorem dims_eq_ofFn_dimAt (Φ : ANN) :
    Φ.dims = List.ofFn (fun k : Fin (Φ.length + 1) ↦ Φ.dimAt k) :=
  Φ.chain.dims_eq_ofFn_dimAt

lemma dims_of_length_eq_one {Φ : ANN} (hL : Φ.length = 1) :
    Φ.dims = [Φ.inDim, Φ.outDim] := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single _ => rfl
  | cons _ tail =>
    have := tail.one_le_length
    simp only [length_mk, ANNChain.length_cons] at hL
    omega

lemma dims_of_length_eq_two {Φ : ANN} (hL : Φ.length = 2) :
    Φ.dims = [Φ.inDim, Φ.dimAt 1, Φ.outDim] := by
  rcases Φ with ⟨m, n, c⟩
  cases c with
  | single _ => simp only [length_mk, ANNChain.length_single] at hL; omega
  | cons _ tail =>
    cases tail with
    | single _ => rfl
    | cons _ tail' =>
      have := tail'.one_le_length
      simp only [length_mk, ANNChain.length_cons] at hL
      omega

/-- Total scalar parameter count `∑_{k=1}^L l_k (l_{k-1} + 1)` of an `ANN`. -/
def paramCount (Φ : ANN) : ℕ := Φ.chain.paramCount

@[simp, grind =]
lemma paramCount_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).paramCount = c.paramCount := rfl

@[simp, grind =]
lemma paramCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).paramCount = n * (m + 1) := rfl

/-- Parameter count equals `∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1)`. -/
theorem paramCount_eq_sum_dimAt (Φ : ANN) :
    Φ.paramCount = ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1) :=
  Φ.chain.paramCount_eq_sum_dimAt

/-- Predicate asserting that every layer dimension in `Φ.dims` is strictly positive. -/
def HasPosDims (Φ : ANN) : Prop := Φ.chain.HasPosDims

lemma hasPosDims_def (Φ : ANN) : Φ.HasPosDims ↔ ∀ d ∈ Φ.dims, 0 < d := Iff.rfl

@[simp, grind =]
lemma hasPosDims_mk (m n : ℕ) (c : ANNChain m n) :
    (ANN.mk m n c).HasPosDims ↔ c.HasPosDims := Iff.rfl

@[simp, grind =]
lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := ANNChain.hasPosDims_single L

/-- An ANN has positive dimensions iff `0 < Φ.dimAt k` for all `k ≤ Φ.length`. -/
theorem hasPosDims_iff (Φ : ANN) : Φ.HasPosDims ↔ ∀ k ≤ Φ.length, 0 < Φ.dimAt k :=
  Φ.chain.hasPosDims_iff

lemma inDim_pos_of_hasPosDims {Φ : ANN} (h : Φ.HasPosDims) : 0 < Φ.inDim :=
  Φ.chain.inDim_pos_of_hasPosDims h

lemma outDim_pos_of_hasPosDims {Φ : ANN} (h : Φ.HasPosDims) : 0 < Φ.outDim :=
  Φ.chain.outDim_pos_of_hasPosDims h

/-- Extract the `j`-th affine layer of `Φ` as an `AffineLayer (Φ.dimAt j) (Φ.dimAt (j + 1))`. -/
def layerAt (Φ : ANN) (j : ℕ) : AffineLayer (Φ.dimAt j) (Φ.dimAt (j + 1)) :=
  Φ.chain.layerAt j

@[simp, grind =]
lemma layerAt_mk (m n : ℕ) (c : ANNChain m n) (j : ℕ) :
    (ANN.mk m n c).layerAt j = c.layerAt j := rfl

/-! #### Invariance Under Equality of Dimension Tuples -/

/-- Equal dimension tuples imply equal layer counts. -/
theorem length_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.length = Φ₂.length := by
  have hlen := congrArg List.length h
  rw [length_dims, length_dims] at hlen
  exact Nat.succ.inj hlen

/-- Equal dimension tuples imply equal level-`k` dimensions for all `k`. -/
theorem dimAt_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) (k : ℕ) :
    Φ₁.dimAt k = Φ₂.dimAt k := by
  rw [dimAt_def, dimAt_def, h]

/-- Equal dimension tuples imply equal input dimensions. -/
theorem inDim_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.inDim = Φ₂.inDim := by
  rw [← dimAt_zero Φ₁, ← dimAt_zero Φ₂]
  exact dimAt_eq_of_dims_eq h 0

/-- Equal dimension tuples imply equal output dimensions. -/
theorem outDim_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.outDim = Φ₂.outDim := by
  rw [← dimAt_length Φ₁, ← dimAt_length Φ₂, length_eq_of_dims_eq h]
  exact dimAt_eq_of_dims_eq h Φ₂.length

/-- Equal dimension tuples imply equal parameter counts. -/
theorem paramCount_eq_of_dims_eq {Φ₁ Φ₂ : ANN} (h : Φ₁.dims = Φ₂.dims) :
    Φ₁.paramCount = Φ₂.paramCount := by
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, length_eq_of_dims_eq h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dimAt_eq_of_dims_eq h (k + 1), dimAt_eq_of_dims_eq h k]

/-! #### Realizations on Coordinate and Euclidean Spaces -/

/-- Realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of an `ANN` with activation `a`. -/
def realize (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  Φ.chain.realize a x

@[simp, grind =]
lemma realize_mk (m n : ℕ) (c : ANNChain m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (ANN.mk m n c).realize a x = c.realize a x := rfl

@[simp, grind =]
lemma realize_single {m n : ℕ} (L : AffineLayer m n) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (single L).realize a x = L.eval x := rfl

/-- For every continuous activation `a : ℝ → ℝ`, `Φ.realize a` is continuous. -/
theorem continuous_realize (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) :
    Continuous (Φ.realize a) :=
  Φ.chain.continuous_realize ha

/-- Dimension-transported realization `(Fin m → ℝ) → (Fin n → ℝ)` of an `ANN` along
`hin : Φ.inDim = m` and `hout : Φ.outDim = n`. -/
def realizeAt (Φ : ANN) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) : Fin n → ℝ :=
  castVec hout.symm (Φ.realize a (castVec hin x))

lemma realizeAt_def (Φ : ANN) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    Φ.realizeAt a hin hout x = castVec hout.symm (Φ.realize a (castVec hin x)) := rfl

@[simp, grind =]
lemma realizeAt_rfl (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeAt a rfl rfl x = Φ.realize a x := rfl

@[simp, grind =]
lemma realizeAt_apply (Φ : ANN) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) (i : Fin n) :
    Φ.realizeAt a hin hout x i = Φ.realize a (castVec hin x) (i.cast hout.symm) := rfl

/-- For every continuous activation `a : ℝ → ℝ`, `Φ.realizeAt a hin hout` is continuous. -/
theorem continuous_realizeAt (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) :
    Continuous (Φ.realizeAt a hin hout) :=
  (continuous_castVec hout.symm).comp ((Φ.continuous_realize ha).comp (continuous_castVec hin))

/-- Vector realization on `EuclideanSpace ℝ (Fin d)` of an `ANN` with `Φ.inDim = d` and
`Φ.outDim = d`. -/
def realizeEuclidVec (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp)

lemma realizeEuclidVec_def (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidVec a hin hout x = WithLp.toLp 2 (Φ.realizeAt a hin hout x.ofLp) := rfl

@[simp, grind =]
lemma ofLp_realizeEuclidVec (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) :
    (Φ.realizeEuclidVec a hin hout x).ofLp = Φ.realizeAt a hin hout x.ofLp := rfl

lemma realizeEuclidVec_apply (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    Φ.realizeEuclidVec a hin hout x i = Φ.realizeAt a hin hout x.ofLp i := rfl

/-- For every continuous activation `a : ℝ → ℝ`, `Φ.realizeEuclidVec a hin hout` is continuous. -/
theorem continuous_realizeEuclidVec (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Continuous (Φ.realizeEuclidVec a hin hout) :=
  (PiLp.continuous_toLp 2 _).comp
    ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _))

/-- Scalar realization `EuclideanSpace ℝ (Fin d) → ℝ` of an `ANN` with `Φ.inDim = d` and
`Φ.outDim = 1`. -/
def realizeEuclidScalar (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ.realizeAt a hin hout x.ofLp 0

lemma realizeEuclidScalar_def (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalar a hin hout x = Φ.realizeAt a hin hout x.ofLp 0 := rfl

@[simp, grind =]
lemma realizeEuclidScalar_apply (Φ : ANN) (a : ℝ → ℝ) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.realizeEuclidScalar a hin hout x = Φ.realizeAt a hin hout x.ofLp 0 := rfl

/-- For every continuous activation `a : ℝ → ℝ`, `Φ.realizeEuclidScalar a hin hout` is
continuous. -/
theorem continuous_realizeEuclidScalar (Φ : ANN) {a : ℝ → ℝ} (ha : Continuous a) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    Continuous (Φ.realizeEuclidScalar a hin hout) :=
  (continuous_apply (0 : Fin 1)).comp
    ((Φ.continuous_realizeAt ha hin hout).comp (PiLp.continuous_ofLp 2 _))

/-! #### Non-Vacuity and Negative Witnesses for `HasPosDims` -/

/-- Non-vacuity witness: there exists a nontrivial depth-2 ANN (`ℝ² → ℝ³ → ℝ²`) with strictly
positive layer dimensions. -/
theorem exists_hasPosDims :
    ∃ Φ : ANN, Φ.inDim = 2 ∧ Φ.outDim = 2 ∧ Φ.length = 2 ∧ Φ.HasPosDims := by
  refine ⟨⟨2, 2, ANNChain.cons ⟨0, 0⟩ (ANNChain.single ⟨0, 0⟩ : ANNChain 3 2)⟩,
    rfl, rfl, rfl, ?_⟩
  simp

/-- Negative witness: there exists a nontrivial depth-2 ANN (`ℝ² → ℝ⁰ → ℝ²`) failing
`HasPosDims` due to a zero-width hidden layer. -/
theorem exists_not_hasPosDims :
    ∃ Φ : ANN, Φ.inDim = 2 ∧ Φ.outDim = 2 ∧ Φ.length = 2 ∧ ¬ Φ.HasPosDims := by
  refine ⟨⟨2, 2, ANNChain.cons ⟨0, 0⟩ (ANNChain.single ⟨0, 0⟩ : ANNChain 0 2)⟩,
    rfl, rfl, rfl, ?_⟩
  simp

end ANN

end ANN

end NeuralNetwork
