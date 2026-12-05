module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Composition
public import PaperLib.NumericalAnalysis.NeuralNetwork.Parallelization
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Linear Operations, ReLU Identity Networks, and Equal-Depth Sums of ANNs

This module develops the elementary algebraic and analytic operations on feedforward artificial
neural networks (`NeuralNetwork.ANN`):

1. **Single-layer affine, vector-shift, and matrix networks**: `ANN.affineANN`, `ANN.vectorANN`,
   `ANN.matrixANN`, and `ANN.scalarMul`, together with their dimension tuples, parameter counts,
   left/right composition laws, and realizations.
2. **Rectifier (ReLU) activation and identity representations**: `NeuralNetwork.relu`, its basic
   algebraic, Lipschitz, measurability, and continuity properties, the 1D and `d`-dimensional
   depth-2 ReLU identity networks `ANN.idRelu₁` and `ANN.idRelu`, and iterated ReLU identity
   networks `ANN.idReluIter` / depth-extension `ANN.extendDepth`.
3. **Block summation, block replication, and equal-depth sums**: `ANN.sumMatrix`, `ANN.sumANN`,
   `ANN.extensionMatrix`, `ANN.extensionANN`, `ANN.sumSameLength`, `ANN.linearCombSameLength`,
   and `ANN.linearCombRelu`, with exact dimension formulas, positivity preservation, parameter
   bounds, and realization theorems.

## Main declarations

- Single-layer networks and scalar multiplication:
  `NeuralNetwork.ANN.affineANN`, `NeuralNetwork.ANN.vectorANN`, `NeuralNetwork.ANN.matrixANN`,
  `NeuralNetwork.ANN.scalarMul`, `NeuralNetwork.ANN.comp₃`,
  `NeuralNetwork.ANN.dims_vectorANN_comp`, `NeuralNetwork.ANN.realize_vectorANN_comp`,
  `NeuralNetwork.ANN.dims_comp_vectorANN`, `NeuralNetwork.ANN.realize_comp_vectorANN`,
  `NeuralNetwork.ANN.dims_matrixANN_comp`, `NeuralNetwork.ANN.realize_matrixANN_comp`,
  `NeuralNetwork.ANN.dims_comp_matrixANN`, `NeuralNetwork.ANN.realize_comp_matrixANN`,
  `NeuralNetwork.ANN.dims_scalarMul`, `NeuralNetwork.ANN.realize_scalarMul`,
  `NeuralNetwork.ANN.realizeAt_scalarMul`.
- ReLU activation and identity networks:
  `NeuralNetwork.relu`, `NeuralNetwork.relu_sub_relu_neg`, `NeuralNetwork.lipschitzWith_relu`,
  `NeuralNetwork.continuous_relu`, `NeuralNetwork.measurable_relu`,
  `NeuralNetwork.ANN.idRelu₁`, `NeuralNetwork.ANN.idRelu`, `NeuralNetwork.ANN.dims_idRelu`,
  `NeuralNetwork.ANN.paramCount_idRelu`, `NeuralNetwork.ANN.paramCount_idRelu_le`,
  `NeuralNetwork.ANN.realize_idRelu`, `NeuralNetwork.ANN.realizeEuclidVec_idRelu`,
  `NeuralNetwork.ANN.idReluIter`, `NeuralNetwork.ANN.extendDepth`.
- Block summation, replication, and equal-depth sums:
  `NeuralNetwork.ANN.sumMatrix`, `NeuralNetwork.ANN.sumANN`, `NeuralNetwork.ANN.realize_sumANN`,
  `NeuralNetwork.ANN.extensionMatrix`, `NeuralNetwork.ANN.extensionANN`,
  `NeuralNetwork.ANN.realize_extensionANN`, `NeuralNetwork.ANN.sumSameLength`,
  `NeuralNetwork.ANN.dims_sumSameLength`, `NeuralNetwork.ANN.realize_sumSameLength`,
  `NeuralNetwork.ANN.paramCount_sumSameLength_le`, `NeuralNetwork.ANN.linearCombSameLength`,
  `NeuralNetwork.ANN.realize_linearCombSameLength`, `NeuralNetwork.ANN.linearCombRelu`,
  `NeuralNetwork.ANN.realize_linearCombRelu`.
-/

@[expose] public section

namespace NeuralNetwork

/-! ### Three-Fold Composition Helper -/

namespace ANN

/-- Three-fold serial composition `Φ₁ • Φ₂ • Φ₃ := (Φ₁ • Φ₂) • Φ₃` of dimension-compatible
artificial neural networks. -/
def comp₃ (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) : ANN :=
  (Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃

lemma comp₃_def (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃ = (Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃ := rfl

lemma comp₃_eq_comp_comp (Φ₁ Φ₂ Φ₃ : ANN)
    (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃ = Φ₁.comp (Φ₂.comp Φ₃ h₂₃) h₁₂ :=
  comp_assoc Φ₁ Φ₂ Φ₃ h₁₂ h₂₃

@[simp, grind =]
lemma inDim_comp₃ (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    (comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃).inDim = Φ₃.inDim := rfl

@[simp, grind =]
lemma outDim_comp₃ (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    (comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃).outDim = Φ₁.outDim := rfl

@[simp, grind =]
lemma length_comp₃ (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) :
    (comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃).length = Φ₁.length + Φ₂.length + Φ₃.length - 2 := by
  have h1 := Φ₁.one_le_length
  have h2 := Φ₂.one_le_length
  have h3 := Φ₃.one_le_length
  have h12 := length_comp Φ₁ Φ₂ h₁₂
  have h123 := length_comp (Φ₁.comp Φ₂ h₁₂) Φ₃ h₂₃
  change ((Φ₁.comp Φ₂ h₁₂).comp Φ₃ h₂₃).length = _
  omega

@[simp, grind =]
lemma realize_comp₃ (Φ₁ Φ₂ Φ₃ : ANN) (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim)
    (a : ℝ → ℝ) (x : Fin Φ₃.inDim → ℝ) :
    (comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃).realize a x =
      Φ₁.realize a (castVec h₁₂ (Φ₂.realize a (castVec h₂₃ (Φ₃.realize a x)))) :=
  (realize_comp (Φ₁.comp Φ₂ h₁₂) Φ₃ h₂₃ a x).trans
    (realize_comp Φ₁ Φ₂ h₁₂ a (castVec h₂₃ (Φ₃.realize a x)))

/-- Dimension-transported realization of a three-fold serial composition. -/
theorem realizeAt_comp₃ (Φ₁ Φ₂ Φ₃ : ANN)
    (h₁₂ : Φ₁.inDim = Φ₂.outDim) (h₂₃ : Φ₂.inDim = Φ₃.outDim) (a : ℝ → ℝ)
    {d₀ d₁ d₂ d₃ : ℕ} (hin₃ : Φ₃.inDim = d₀) (hout₃ : Φ₃.outDim = d₁)
    (hin₂ : Φ₂.inDim = d₁) (hout₂ : Φ₂.outDim = d₂)
    (hin₁ : Φ₁.inDim = d₂) (hout₁ : Φ₁.outDim = d₃) (x : Fin d₀ → ℝ) :
    (comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃).realizeAt a hin₃ hout₁ x =
      Φ₁.realizeAt a hin₁ hout₁
        (Φ₂.realizeAt a hin₂ hout₂ (Φ₃.realizeAt a hin₃ hout₃ x)) :=
  congrArg (castVec hout₁.symm) (realize_comp₃ Φ₁ Φ₂ Φ₃ h₁₂ h₂₃ a (castVec hin₃ x))

/-! ### Single-Layer Affine, Vector-Shift, Matrix, and Scalar-Multiplication ANNs -/

/-- Single-layer affine ANN `x ↦ W *ᵥ x + B` from `ℝ^n` to `ℝ^m`. -/
def affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) : ANN :=
  single ⟨W, B⟩

lemma affineANN_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    affineANN W B = single ⟨W, B⟩ := rfl

@[simp, grind =] lemma inDim_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    (affineANN W B).inDim = n := rfl

@[simp, grind =] lemma outDim_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    (affineANN W B).outDim = m := rfl

@[simp, grind =] lemma length_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    (affineANN W B).length = 1 := rfl

@[simp, grind =] lemma dims_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ) :
    (affineANN W B).dims = [n, m] := rfl

@[simp, grind =] lemma paramCount_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).paramCount = m * (n + 1) := rfl

@[simp, grind =] lemma hasPosDims_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (B : Fin m → ℝ) : (affineANN W B).HasPosDims ↔ 0 < n ∧ 0 < m :=
  hasPosDims_single ⟨W, B⟩

@[simp, grind =] lemma realize_affineANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (B : Fin m → ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) : (affineANN W B).realize a x = W.mulVec x + B := rfl

/-- Single-layer vector-shift ANN `x ↦ x + B` on `ℝ^n` with weight `1` and bias `B`. -/
def vectorANN {n : ℕ} (B : Fin n → ℝ) : ANN :=
  affineANN (1 : Matrix (Fin n) (Fin n) ℝ) B

lemma vectorANN_def {n : ℕ} (B : Fin n → ℝ) :
    vectorANN B = affineANN (1 : Matrix (Fin n) (Fin n) ℝ) B := rfl

@[simp, grind =] lemma inDim_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).inDim = n := rfl

@[simp, grind =] lemma outDim_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).outDim = n := rfl

@[simp, grind =] lemma length_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).length = 1 := rfl

@[simp, grind =] lemma dims_vectorANN {n : ℕ} (B : Fin n → ℝ) : (vectorANN B).dims = [n, n] := rfl

@[simp, grind =] lemma paramCount_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).paramCount = n * (n + 1) := rfl

@[simp, grind =] lemma hasPosDims_vectorANN {n : ℕ} (B : Fin n → ℝ) :
    (vectorANN B).HasPosDims ↔ 0 < n := by simp [vectorANN]

/-- Realization of `ANN.vectorANN B`: `x ↦ x + B` for every scalar activation `a`. -/
@[simp, grind =] theorem realize_vectorANN {n : ℕ} (B : Fin n → ℝ) (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (vectorANN B).realize a x = x + B := by simp [vectorANN]

/-- Postcomposing `Φ` with `vectorANN B` preserves the dimension tuple `Φ.dims`. -/
@[grind =] theorem dims_vectorANN_comp {n : ℕ} (B : Fin n → ℝ) (Φ : ANN)
    (h : (vectorANN B).inDim = Φ.outDim) : ((vectorANN B).comp Φ h).dims = Φ.dims := by
  rw [dims_comp, dims_vectorANN]
  have hlast : Φ.dims.getLast Φ.dims_ne_nil = n := Φ.chain.getLast_dims.trans h.symm
  simpa [hlast] using List.dropLast_append_getLast Φ.dims_ne_nil

@[simp, grind =] lemma dimAt_vectorANN_comp {n : ℕ} (B : Fin n → ℝ) (Φ : ANN)
    (h : (vectorANN B).inDim = Φ.outDim) (k : ℕ) :
    ((vectorANN B).comp Φ h).dimAt k = Φ.dimAt k :=
  dimAt_eq_of_dims_eq (dims_vectorANN_comp B Φ h) k

@[simp, grind =] lemma paramCount_vectorANN_comp {n : ℕ} (B : Fin n → ℝ) (Φ : ANN)
    (h : (vectorANN B).inDim = Φ.outDim) :
    ((vectorANN B).comp Φ h).paramCount = Φ.paramCount :=
  paramCount_eq_of_dims_eq (dims_vectorANN_comp B Φ h)

/-- Realization of `(vectorANN B).comp Φ h`: adds `B` to the output of `Φ`. -/
@[grind =]
theorem realize_vectorANN_comp {n : ℕ} (B : Fin n → ℝ) (Φ : ANN)
    (h : (vectorANN B).inDim = Φ.outDim) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ((vectorANN B).comp Φ h).realize a x = castVec (m := n) h (Φ.realize a x) + B :=
  (realize_comp (vectorANN B) Φ h a x).trans
    (realize_vectorANN B a (castVec (m := n) h (Φ.realize a x)))

/-- Precomposing `Φ` with `vectorANN B` preserves the dimension tuple `Φ.dims`. -/
@[grind =]
theorem dims_comp_vectorANN (Φ : ANN) {n : ℕ} (B : Fin n → ℝ)
    (h : Φ.inDim = (vectorANN B).outDim) :
    (Φ.comp (vectorANN B) h).dims = Φ.dims := by
  rw [dims_comp, dims_vectorANN]
  have hhead : Φ.dims.head Φ.dims_ne_nil = n :=
    Φ.chain.head_dims.trans h
  simpa [hhead] using List.cons_head_tail Φ.dims_ne_nil

@[simp, grind =]
lemma dimAt_comp_vectorANN (Φ : ANN) {n : ℕ} (B : Fin n → ℝ)
    (h : Φ.inDim = (vectorANN B).outDim) (k : ℕ) :
    (Φ.comp (vectorANN B) h).dimAt k = Φ.dimAt k :=
  dimAt_eq_of_dims_eq (dims_comp_vectorANN Φ B h) k

@[simp, grind =]
lemma paramCount_comp_vectorANN (Φ : ANN) {n : ℕ} (B : Fin n → ℝ)
    (h : Φ.inDim = (vectorANN B).outDim) :
    (Φ.comp (vectorANN B) h).paramCount = Φ.paramCount :=
  paramCount_eq_of_dims_eq (dims_comp_vectorANN Φ B h)

/-- Realization of `Φ.comp (vectorANN B) h`: shifts the input of `Φ` by `B`. -/
@[simp, grind =]
theorem realize_comp_vectorANN (Φ : ANN) {n : ℕ} (B : Fin n → ℝ)
    (h : Φ.inDim = (vectorANN B).outDim) (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (Φ.comp (vectorANN B) h).realize a x = Φ.realize a (castVec h (x + B)) := by
  exact (realize_comp Φ (vectorANN B) h a x).trans
    (congrArg (fun v ↦ Φ.realize a (castVec h v)) (realize_vectorANN B a x))

/-- Single-layer linear (matrix) ANN `x ↦ W *ᵥ x` from `ℝ^n` to `ℝ^m` with zero bias. -/
def matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) : ANN :=
  affineANN W 0

lemma matrixANN_def {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    matrixANN W = affineANN W 0 := rfl

@[simp, grind =] lemma inDim_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).inDim = n := rfl

@[simp, grind =] lemma outDim_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).outDim = m := rfl

@[simp, grind =] lemma length_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).length = 1 := rfl

@[simp, grind =] lemma dims_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).dims = [n, m] := rfl

@[simp, grind =] lemma paramCount_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).paramCount = m * (n + 1) := rfl

@[simp, grind =] lemma hasPosDims_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    (matrixANN W).HasPosDims ↔ 0 < n ∧ 0 < m := hasPosDims_affineANN W 0

/-- Realization of `ANN.matrixANN W`: `x ↦ W *ᵥ x` for every scalar activation `a`. -/
@[simp, grind =] theorem realize_matrixANN {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) : (matrixANN W).realize a x = W.mulVec x := by simp [matrixANN]

/-- Postcomposing `Φ` with `matrixANN W` replaces the output dimension entry of `Φ.dims` by `m`. -/
theorem dims_matrixANN_comp {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (Φ : ANN)
    (h : (matrixANN W).inDim = Φ.outDim) : ((matrixANN W).comp Φ h).dims = Φ.dims.dropLast ++ [m] :=
  by simp [dims_comp]

/-- Realization of `(matrixANN W).comp Φ h`: applies `W` to the output of `Φ`. -/
@[grind =] theorem realize_matrixANN_comp {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (Φ : ANN)
    (h : (matrixANN W).inDim = Φ.outDim) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ((matrixANN W).comp Φ h).realize a x = W.mulVec (castVec h (Φ.realize a x)) := by
  rw [realize_comp]
  exact realize_matrixANN W a (castVec h (Φ.realize a x))

/-- Precomposing `Φ` with `matrixANN W` replaces the input dimension entry of `Φ.dims` by `n`. -/
theorem dims_comp_matrixANN (Φ : ANN) {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (h : Φ.inDim = (matrixANN W).outDim) : (Φ.comp (matrixANN W) h).dims = n :: Φ.dims.tail := by
  simp [dims_comp]

/-- Realization of `Φ.comp (matrixANN W) h`: applies `W` to the input of `Φ`. -/
@[simp, grind =] theorem realize_comp_matrixANN (Φ : ANN) {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ)
    (h : Φ.inDim = (matrixANN W).outDim) (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (Φ.comp (matrixANN W) h).realize a x = Φ.realize a (castVec h (W.mulVec x)) :=
  (realize_comp Φ (matrixANN W) h a x).trans
    (congrArg (fun v ↦ Φ.realize a (castVec h v)) (realize_matrixANN W a x))

/-- Scalar multiplication `λ ⊛ Φ := (matrixANN (λ • 1)) • Φ` of an artificial neural network. -/
def scalarMul (r : ℝ) (Φ : ANN) : ANN :=
  (matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))).comp Φ (inDim_matrixANN _)

lemma scalarMul_def (r : ℝ) (Φ : ANN) :
    scalarMul r Φ =
      (matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))).comp Φ (inDim_matrixANN _) :=
  rfl

@[simp, grind =] lemma inDim_scalarMul (r : ℝ) (Φ : ANN) : (scalarMul r Φ).inDim = Φ.inDim := rfl

@[simp, grind =] lemma outDim_scalarMul (r : ℝ) (Φ : ANN) : (scalarMul r Φ).outDim = Φ.outDim := rfl

@[simp, grind =] lemma length_scalarMul (r : ℝ) (Φ : ANN) : (scalarMul r Φ).length = Φ.length := by
  rw [scalarMul_def, length_comp, length_matrixANN]; omega

/-- Scalar multiplication preserves the dimension tuple `Φ.dims`. -/
@[simp, grind =] theorem dims_scalarMul (r : ℝ) (Φ : ANN) : (scalarMul r Φ).dims = Φ.dims := by
  rw [scalarMul_def, dims_matrixANN_comp]
  have hlast : Φ.dims.getLast Φ.dims_ne_nil = Φ.outDim := Φ.chain.getLast_dims
  simpa [hlast] using List.dropLast_append_getLast Φ.dims_ne_nil

@[simp, grind =] lemma dimAt_scalarMul (r : ℝ) (Φ : ANN) (k : ℕ) :
    (scalarMul r Φ).dimAt k = Φ.dimAt k := dimAt_eq_of_dims_eq (dims_scalarMul r Φ) k

@[simp, grind =] lemma paramCount_scalarMul (r : ℝ) (Φ : ANN) :
    (scalarMul r Φ).paramCount = Φ.paramCount := paramCount_eq_of_dims_eq (dims_scalarMul r Φ)

@[simp, grind =] lemma hasPosDims_scalarMul (r : ℝ) (Φ : ANN) :
    (scalarMul r Φ).HasPosDims ↔ Φ.HasPosDims := by
  rw [hasPosDims_def, dims_scalarMul, ← hasPosDims_def]

/-- Realization of `ANN.scalarMul r Φ`: multiplies the output of `Φ` by `r`. -/
@[simp, grind =] theorem realize_scalarMul (r : ℝ) (Φ : ANN) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    (scalarMul r Φ).realize a x = r • Φ.realize a x := by
  change ((matrixANN (r • (1 : Matrix (Fin Φ.outDim) (Fin Φ.outDim) ℝ))).comp Φ
    (inDim_matrixANN _)).realize a x = _
  rw [realize_matrixANN_comp, Matrix.smul_mulVec, Matrix.one_mulVec]
  rfl

/-- Dimension-transported realization of `ANN.scalarMul r Φ`. -/
@[simp, grind =] theorem realizeAt_scalarMul (r : ℝ) (Φ : ANN) (a : ℝ → ℝ) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    (scalarMul r Φ).realizeAt a hin hout x = r • Φ.realizeAt a hin hout x :=
  (congrArg (castVec hout.symm) (realize_scalarMul r Φ a (castVec hin x))).trans
    (castVec_smul hout.symm r (Φ.realize a (castVec hin x)))

end ANN

/-! ### ReLU Activation and Identity Networks -/

section ReLU

/-- Rectifier (ReLU) scalar activation function `relu x = max x 0`. -/
def relu (x : ℝ) : ℝ := max x 0

lemma relu_def (x : ℝ) : relu x = max x 0 := rfl

@[simp, grind =] lemma relu_zero : relu 0 = 0 := max_self 0

lemma relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_right x 0

lemma relu_eq_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_left hx

lemma relu_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_right hx

/-- Fundamental identity `relu x - relu (-x) = x` decomposing every real number into its
positive and negative parts. -/
@[simp, grind =] theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  unfold relu
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx), zero_sub, neg_neg]

/-- Positive homogeneity of ReLU: `relu (c * x) = c * relu x` for `0 ≤ c`. -/
theorem relu_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : relu (c * x) = c * relu x := by
  unfold relu; rw [mul_max_of_nonneg _ _ hc, mul_zero]

/-- ReLU is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_relu : LipschitzWith 1 relu := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, relu]
  exact abs_max_sub_max_le_abs x y 0

/-- ReLU is continuous on `ℝ`. -/
theorem continuous_relu : Continuous relu := lipschitzWith_relu.continuous

/-- ReLU is Borel measurable on `ℝ`. -/
theorem measurable_relu : Measurable relu := continuous_relu.measurable

end ReLU

namespace ANN

/-- First affine layer of the 1D depth-2 ReLU identity network, mapping `x ↦ (x, -x)`. -/
def idRelu₁Layer₁ : AffineLayer 1 2 where
  weight := Matrix.of fun i _ ↦ if i = (0 : Fin 2) then (1 : ℝ) else (-1 : ℝ)
  bias := 0

/-- Second affine layer of the 1D depth-2 ReLU identity network, mapping `(u, v) ↦ u - v`. -/
def idRelu₁Layer₂ : AffineLayer 2 1 where
  weight := Matrix.of fun _ j ↦ if j = (0 : Fin 2) then (1 : ℝ) else (-1 : ℝ)
  bias := 0

/-- 1D depth-2 ReLU identity network `I₁` with dimension tuple `[1, 2, 1]`, realizing `id` on
`ℝ¹` under `relu`. -/
def idRelu₁ : ANN :=
  ANN.mk 1 1 (ANNChain.cons idRelu₁Layer₁ (ANNChain.single idRelu₁Layer₂))

@[simp, grind =] lemma inDim_idRelu₁ : idRelu₁.inDim = 1 := rfl

@[simp, grind =] lemma outDim_idRelu₁ : idRelu₁.outDim = 1 := rfl

@[simp, grind =] lemma length_idRelu₁ : idRelu₁.length = 2 := rfl

@[simp, grind =] lemma dims_idRelu₁ : idRelu₁.dims = [1, 2, 1] := rfl

@[simp, grind =] lemma dimAt_idRelu₁_one : idRelu₁.dimAt 1 = 2 := rfl

@[simp, grind =] lemma paramCount_idRelu₁ : idRelu₁.paramCount = 7 := rfl

/-- Realization of `ANN.idRelu₁` under `relu` is the identity map on `Fin 1 → ℝ`. -/
@[simp, grind =]
theorem realize_idRelu₁ (x : Fin 1 → ℝ) : idRelu₁.realize relu x = x := by
  ext i
  fin_cases i
  simp only [idRelu₁, realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    idRelu₁Layer₁, idRelu₁Layer₂, AffineLayer.eval_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply, Pi.zero_apply,
    add_zero, multidimAct_apply, Fin.isValue, ↓reduceIte, one_mul, Fin.one_eq_zero_iff,
    Nat.reduceEqDiff, neg_mul]
  rw [← sub_eq_add_neg, relu_sub_relu_neg]
  rfl

/-- `d`-dimensional depth-2 ReLU identity network `I_d = P_d(I₁, ..., I₁)` with dimension tuple
`[d, 2 * d, d]`. -/
def idRelu (d : ℕ) : ANN :=
  parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)

lemma idRelu_def (d : ℕ) :
    idRelu d = parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) := rfl

@[simp, grind =] lemma inDim_idRelu (d : ℕ) : (idRelu d).inDim = d := Nat.mul_one d

@[simp, grind =] lemma outDim_idRelu (d : ℕ) : (idRelu d).outDim = d := Nat.mul_one d

@[simp, grind =] lemma length_idRelu (d : ℕ) : (idRelu d).length = 2 :=
  length_parallelizeConstInOut (by decide : 1 ≤ 2) 1 1 _ _ _ _

@[simp, grind =] lemma dimAt_idRelu_one (d : ℕ) : (idRelu d).dimAt 1 = 2 * d := by
  have h := dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 1 1 2
    (fun _ : Fin d ↦ idRelu₁) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (by decide : 1 ≤ 2) (fun _ ↦ rfl)
  simpa [idRelu, Nat.mul_comm] using h

@[simp, grind =] lemma dimAt_idRelu_two (d : ℕ) : (idRelu d).dimAt 2 = d := by
  have h := (idRelu d).dimAt_length
  rwa [length_idRelu, outDim_idRelu] at h

/-- Dimension tuple of the `d`-dimensional ReLU identity network: `[d, 2 * d, d]`. -/
@[simp, grind =] theorem dims_idRelu (d : ℕ) : (idRelu d).dims = [d, 2 * d, d] := by
  rw [dims_of_length_eq_two (length_idRelu d), inDim_idRelu, dimAt_idRelu_one, outDim_idRelu]

/-- Exact parameter count of `ANN.idRelu d`: `4 * d^2 + 3 * d`. -/
@[simp, grind =] theorem paramCount_idRelu (d : ℕ) : (idRelu d).paramCount = 4 * d ^ 2 + 3 * d := by
  rw [paramCount_eq_sum_dimAt, length_idRelu, Finset.sum_range_succ, Finset.sum_range_one]
  rw [dimAt_zero, inDim_idRelu, dimAt_idRelu_one, dimAt_idRelu_two]
  ring

/-- Quadratic parameter count upper bound for `ANN.idRelu d`: `P(I_d) ≤ 7 * d^2`. -/
theorem paramCount_idRelu_le (d : ℕ) : (idRelu d).paramCount ≤ 7 * d ^ 2 := by
  rw [paramCount_idRelu]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · nlinarith

/-- For every `d > 0`, `ANN.idRelu d` has strictly positive layer dimensions. -/
theorem hasPosDims_idRelu {d : ℕ} (hd : 0 < d) : (idRelu d).HasPosDims := by
  rw [hasPosDims_def, dims_idRelu]
  intro l hl
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> omega

/-- Realization of `ANN.idRelu d` under `relu` is the identity map on `ℝ^d`. -/
@[simp, grind =] theorem realize_idRelu (d : ℕ) (x : Fin d → ℝ) :
    (idRelu d).realizeAt relu (inDim_idRelu d) (outDim_idRelu d) x = x := by
  have hcast : castVec (Nat.mul_one d) x = concatVec (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k) := by
    ext idx
    obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
    fin_cases i
    rw [castVec_apply, concatVec_apply]
    congr 1; apply Fin.ext; simp [finProdFinEquiv_apply_val]
  have hpar := realize_parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) relu (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)
  ext k
  have hidx : k.cast (Nat.mul_one d).symm = finProdFinEquiv (k, (0 : Fin 1)) := by
    apply Fin.ext; simp [finProdFinEquiv_apply_val]
  have hstep : (idRelu d).realizeAt relu (inDim_idRelu d) (outDim_idRelu d) x k =
      concatVec (fun j : Fin d ↦ idRelu₁.realizeAt relu rfl rfl (fun _ : Fin 1 ↦ x j))
        (finProdFinEquiv (k, (0 : Fin 1))) :=
    (congrFun ((congrArg ((parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idRelu₁)
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)).realize relu) hcast).trans hpar)
      (k.cast (Nat.mul_one d).symm)).trans
      (congrArg (concatVec fun j : Fin d ↦
        idRelu₁.realizeAt relu (inDim_idRelu₁) (outDim_idRelu₁) (fun _ : Fin 1 ↦ x j)) hidx)
  exact hstep.trans ((concatVec_apply _ k (0 : Fin 1)).trans
    (congrFun (realize_idRelu₁ (fun _ : Fin 1 ↦ x k)) (0 : Fin 1)))

/-- Euclidean vector realization of `ANN.idRelu d` under `relu` is the identity on
`EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =] theorem realizeEuclidVec_idRelu (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    (idRelu d).realizeEuclidVec relu (inDim_idRelu d) (outDim_idRelu d) x = x := by
  ext i; simp [realizeEuclidVec_def]

/-- Auxiliary `ANNChain` builder for the `k`-fold iterated ReLU identity network of depth `k + 1`
on `ℝ^d`. -/
def idReluIterChain (d : ℕ) : ℕ → ANNChain d d
  | 0 => ANNChain.single ⟨(1 : Matrix (Fin d) (Fin d) ℝ), 0⟩
  | k + 1 => ((idRelu d).chain.cast (inDim_idRelu d) (outDim_idRelu d)).comp (idReluIterChain d k)

/-- `k`-fold iterated ReLU identity network of depth `k + 1` on `ℝ^d` (`k = 0` is `matrixANN 1`,
and `k + 1` composes `idRelu d` with `idReluIter d k`). -/
def idReluIter (d k : ℕ) : ANN := ANN.mk d d (idReluIterChain d k)

@[simp, grind =] lemma inDim_idReluIter (d k : ℕ) : (idReluIter d k).inDim = d := rfl

@[simp, grind =] lemma outDim_idReluIter (d k : ℕ) : (idReluIter d k).outDim = d := rfl

lemma idReluIter_zero (d : ℕ) : idReluIter d 0 = matrixANN (1 : Matrix (Fin d) (Fin d) ℝ) := rfl

lemma idReluIter_succ (d k : ℕ) :
    idReluIter d (k + 1) =
      ANN.mk d d
        (((idRelu d).chain.cast (inDim_idRelu d) (outDim_idRelu d)).comp (idReluIterChain d k)) :=
  rfl

/-- Depth of `ANN.idReluIter d k` equals `k + 1`. -/
@[simp, grind =] theorem length_idReluIter (d : ℕ) : ∀ k : ℕ, (idReluIter d k).length = k + 1
  | 0 => rfl
  | k + 1 => by
    have hlen_id : (idRelu d).chain.length = 2 := length_idRelu d
    have ih : (idReluIterChain d k).length = k + 1 := length_idReluIter d k
    simp only [idReluIter_succ, length_mk, ANNChain.length_comp, ANNChain.length_cast, hlen_id, ih]
    omega

/-- Hidden widths of `ANN.idReluIter d k`: `2 * d` for `0 < i < k + 1`, and `d` at `0` and
`k + 1`. -/
theorem dimAt_idReluIter (d : ℕ) :
    ∀ (k i : ℕ), i ≤ k + 1 →
      (idReluIter d k).dimAt i = if i = 0 ∨ i = k + 1 then d else 2 * d
  | 0, i, hi => by
    match i with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => omega
  | k + 1, i, hi => by
    have ih_len : (idReluIterChain d k).length = k + 1 := length_idReluIter d k
    rw [idReluIter_succ, dimAt_mk, ANNChain.dimAt_comp, ih_len]
    by_cases hlt : i < k + 1
    · rw [ite_eq_left hlt]
      by_cases hi0 : i = 0
      · subst hi0; simp
      · have ih := dimAt_idReluIter d k i (by omega)
        have hne : ¬ (i = 0 ∨ i = k + 1) := by omega
        have hne' : ¬ (i = 0 ∨ i = k + 2) := by omega
        simpa [idReluIter, hne, hne'] using ih
    · rw [ite_eq_right hlt, ANNChain.dimAt_cast]
      by_cases heq : i = k + 1
      · subst heq
        have hsub : k + 1 + 1 - (k + 1) = 1 := by omega
        rw [hsub, ite_eq_right (by omega)]
        exact dimAt_idRelu_one d
      · have hi2 : i = k + 2 := by omega
        subst hi2
        have hsub : k + 2 + 1 - (k + 1) = 2 := by omega
        rw [hsub, ite_eq_left (Or.inr rfl)]
        exact dimAt_idRelu_two d

/-- For `d > 0`, `ANN.idReluIter d k` has strictly positive dimensions. -/
theorem hasPosDims_idReluIter {d : ℕ} (hd : 0 < d) (k : ℕ) : (idReluIter d k).HasPosDims := by
  rw [hasPosDims_iff]
  intro i hi
  rw [length_idReluIter] at hi
  rw [dimAt_idReluIter d k i hi]
  split_ifs <;> omega

/-- Realization of `ANN.idReluIter d k` under `relu` is the identity on `ℝ^d`. -/
@[simp, grind =]
theorem realize_idReluIter (d : ℕ) :
    ∀ (k : ℕ) (x : Fin d → ℝ), (idReluIter d k).realize relu x = x
  | 0, x => by
    change (matrixANN (1 : Matrix (Fin d) (Fin d) ℝ)).realize relu x = x
    rw [realize_matrixANN, Matrix.one_mulVec]
  | k + 1, x => by
    have ih : (idReluIterChain d k).realize relu x = x := realize_idReluIter d k x
    change (((idRelu d).chain.cast (inDim_idRelu d) (outDim_idRelu d)).comp
      (idReluIterChain d k)).realize relu x = x
    rw [ANNChain.realize_comp, ih, ANNChain.realize_cast]
    exact realize_idRelu d x

/-- Extend a network `Φ` of depth `L` to target depth `L' ≥ L` by postcomposing with
`idReluIter Φ.outDim (L' - Φ.length)`. -/
def extendDepth (Φ : ANN) (L' : ℕ) : ANN :=
  (idReluIter Φ.outDim (L' - Φ.length)).comp Φ (inDim_idReluIter Φ.outDim (L' - Φ.length))

lemma extendDepth_def (Φ : ANN) (L' : ℕ) :
    extendDepth Φ L' =
      (idReluIter Φ.outDim (L' - Φ.length)).comp Φ (inDim_idReluIter Φ.outDim (L' - Φ.length)) :=
  rfl

@[simp, grind =]
lemma inDim_extendDepth (Φ : ANN) (L' : ℕ) : (extendDepth Φ L').inDim = Φ.inDim := rfl

@[simp, grind =]
lemma outDim_extendDepth (Φ : ANN) (L' : ℕ) : (extendDepth Φ L').outDim = Φ.outDim := rfl

/-- Depth of `ANN.extendDepth Φ L'` equals `L'` whenever `Φ.length ≤ L'`. -/
theorem length_extendDepth (Φ : ANN) {L' : ℕ} (hL : Φ.length ≤ L') :
    (extendDepth Φ L').length = L' := by
  rw [extendDepth_def, length_comp, length_idReluIter]
  omega

/-- `ANN.extendDepth Φ L'` preserves strictly positive dimensions. -/
theorem hasPosDims_extendDepth {Φ : ANN} (hΦ : Φ.HasPosDims) (L' : ℕ) :
    (extendDepth Φ L').HasPosDims :=
  hasPosDims_comp _ (hasPosDims_idReluIter (outDim_pos_of_hasPosDims hΦ) _) hΦ

/-- Under `relu`, `ANN.extendDepth Φ L'` realizes the exact same function as `Φ`. -/
@[simp, grind =]
theorem realize_extendDepth (Φ : ANN) (L' : ℕ) (x : Fin Φ.inDim → ℝ) :
    (extendDepth Φ L').realize relu x = Φ.realize relu x := by
  change ((idReluIter Φ.outDim (L' - Φ.length)).comp Φ
    (inDim_idReluIter Φ.outDim (L' - Φ.length))).realize relu x = _
  rw [realize_comp]
  exact realize_idReluIter Φ.outDim (L' - Φ.length) (Φ.realize relu x)

/-! ### Block Summation, Block Replication, and Equal-Depth Sums -/

/-- Horizontal block-identity matrix `[I_m, I_m, ..., I_m] ∈ ℝ^{m × (n m)}` summing `n` blocks of
size `m`. -/
def sumMatrix (m n : ℕ) : Matrix (Fin m) (Fin (n * m)) ℝ :=
  Matrix.of fun i idx ↦ if (finProdFinEquiv.symm idx).2 = i then 1 else 0

/-- Vertical block-identity matrix `[I_m, I_m, ..., I_m]ᵀ ∈ ℝ^{(n m) × m}` replicating a vector
of size `m` into `n` identical blocks. -/
def extensionMatrix (m n : ℕ) : Matrix (Fin (n * m)) (Fin m) ℝ :=
  Matrix.of fun idx j ↦ if (finProdFinEquiv.symm idx).2 = j then 1 else 0

lemma extensionMatrix_eq_transpose_sumMatrix (m n : ℕ) :
    extensionMatrix m n = (sumMatrix m n).transpose := rfl

lemma sumMatrix_eq_transpose_extensionMatrix (m n : ℕ) :
    sumMatrix m n = (extensionMatrix m n).transpose := rfl

/-- Multiplying `x : Fin (n * m) → ℝ` by `sumMatrix m n` sums its `n` blocks. -/
@[simp, grind =]
theorem mulVec_sumMatrix (m n : ℕ) (x : Fin (n * m) → ℝ) :
    (sumMatrix m n).mulVec x = ∑ k : Fin n, blockVec x k := by
  ext i
  simp only [Matrix.mulVec, dotProduct, sumMatrix, Matrix.of_apply, Finset.sum_apply,
    blockVec_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- Multiplying `x : Fin m → ℝ` by `extensionMatrix m n` replicates `x` across `n` blocks. -/
@[simp, grind =]
theorem mulVec_extensionMatrix (m n : ℕ) (x : Fin m → ℝ) :
    (extensionMatrix m n).mulVec x = concatVec (fun _ : Fin n ↦ x) := by
  ext idx
  obtain ⟨⟨k, i⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [Matrix.mulVec, dotProduct, concatVec_apply]
  simp only [extensionMatrix, Matrix.of_apply, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Single-layer block-summation ANN `S_{m, n} = matrixANN (sumMatrix m n)` from `ℝ^{n m}` to
`ℝ^m`. -/
def sumANN (m n : ℕ) : ANN :=
  matrixANN (sumMatrix m n)

lemma sumANN_def (m n : ℕ) : sumANN m n = matrixANN (sumMatrix m n) := rfl

@[simp, grind =] lemma inDim_sumANN (m n : ℕ) : (sumANN m n).inDim = n * m := rfl

@[simp, grind =] lemma outDim_sumANN (m n : ℕ) : (sumANN m n).outDim = m := rfl

@[simp, grind =] lemma length_sumANN (m n : ℕ) : (sumANN m n).length = 1 := rfl

@[simp, grind =] lemma dims_sumANN (m n : ℕ) : (sumANN m n).dims = [n * m, m] := rfl

/-- Realization of `ANN.sumANN m n`: sums the `n` blocks of its input vector. -/
@[simp, grind =] theorem realize_sumANN (m n : ℕ) (a : ℝ → ℝ) (x : Fin (n * m) → ℝ) :
    (sumANN m n).realize a x = ∑ k : Fin n, blockVec x k := by
  change (matrixANN (sumMatrix m n)).realize a x = _
  rw [realize_matrixANN, mulVec_sumMatrix]

lemma realize_sumANN_concatVec (m n : ℕ) (a : ℝ → ℝ) (x : Fin n → Fin m → ℝ) :
    (sumANN m n).realize a (concatVec x) = ∑ k : Fin n, x k := by simp

/-- Realization of left composition `(sumANN m n).comp Φ h`. -/
@[grind =] theorem realize_sumANN_comp (m n : ℕ) (Φ : ANN) (h : (sumANN m n).inDim = Φ.outDim)
    (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ((sumANN m n).comp Φ h).realize a x =
      ∑ k : Fin n, blockVec (castVec (h.trans rfl : n * m = Φ.outDim) (Φ.realize a x)) k := by
  rw [realize_comp]
  exact realize_sumANN m n a (castVec h (Φ.realize a x))

/-- Realization of right composition `Φ.comp (sumANN Φ.inDim n) h`. -/
@[simp, grind =] theorem realize_comp_sumANN (n : ℕ) (Φ : ANN)
    (h : Φ.inDim = (sumANN Φ.inDim n).outDim) (a : ℝ → ℝ) (x : Fin (n * Φ.inDim) → ℝ) :
    (Φ.comp (sumANN Φ.inDim n) h).realize a x = Φ.realize a (∑ k : Fin n, blockVec x k) :=
  (realize_comp Φ (sumANN Φ.inDim n) h a x).trans
    (congrArg (fun v ↦ Φ.realize a (castVec h v)) (realize_sumANN Φ.inDim n a x))

/-- Single-layer block-replication ANN `T_{m, n} = matrixANN (extensionMatrix m n)` from `ℝ^m`
to `ℝ^{n m}`. -/
def extensionANN (m n : ℕ) : ANN :=
  matrixANN (extensionMatrix m n)

lemma extensionANN_def (m n : ℕ) : extensionANN m n = matrixANN (extensionMatrix m n) := rfl

@[simp, grind =] lemma inDim_extensionANN (m n : ℕ) : (extensionANN m n).inDim = m := rfl

@[simp, grind =] lemma outDim_extensionANN (m n : ℕ) : (extensionANN m n).outDim = n * m := rfl

@[simp, grind =] lemma length_extensionANN (m n : ℕ) : (extensionANN m n).length = 1 := rfl

@[simp, grind =] lemma dims_extensionANN (m n : ℕ) : (extensionANN m n).dims = [m, n * m] := rfl

/-- Realization of `ANN.extensionANN m n`: replicates its input `n` times. -/
@[simp, grind =]
theorem realize_extensionANN (m n : ℕ) (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (extensionANN m n).realize a x = concatVec (fun _ : Fin n ↦ x) := by
  change (matrixANN (extensionMatrix m n)).realize a x = _
  rw [realize_matrixANN, mulVec_extensionMatrix]

/-- Realization of left composition `(extensionANN Φ.outDim n).comp Φ h`. -/
@[grind =]
theorem realize_extensionANN_comp (n : ℕ) (Φ : ANN)
    (h : (extensionANN Φ.outDim n).inDim = Φ.outDim) (a : ℝ → ℝ) (x : Fin Φ.inDim → ℝ) :
    ((extensionANN Φ.outDim n).comp Φ h).realize a x =
      concatVec (fun _ : Fin n ↦ Φ.realize a x) := by
  rw [realize_comp]
  exact realize_extensionANN Φ.outDim n a (castVec h (Φ.realize a x))

/-- Realization of right composition `Φ.comp (extensionANN m n) h`. -/
@[simp, grind =]
theorem realize_comp_extensionANN (m n : ℕ) (Φ : ANN) (h : Φ.inDim = (extensionANN m n).outDim)
    (a : ℝ → ℝ) (x : Fin m → ℝ) :
    (Φ.comp (extensionANN m n) h).realize a x =
      Φ.realize a (castVec h (concatVec (fun _ : Fin n ↦ x))) :=
  (realize_comp Φ (extensionANN m n) h a x).trans
    (congrArg (fun v ↦ Φ.realize a (castVec h v)) (realize_extensionANN m n a x))

section EqualDepthSums

variable {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
  (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)

/-- Equal-depth sum `⨁_{k=0}^{n-1} Φ_k := S_{m, n} • (P_n(Φ_0, ..., Φ_{n-1}) • T_{d, n})` of
`n` artificial neural networks sharing depth `L`, input dimension `d`, and output dimension `m`. -/
def sumSameLength : ANN :=
  (sumANN m n).comp
    ((parallelizeConstInOut L d m Φ hL hin hout).comp (extensionANN d n)
      (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
    (by rw [inDim_sumANN, outDim_comp, outDim_parallelizeConstInOut])

lemma sumSameLength_def :
    sumSameLength L m d Φ hL hin hout =
      (sumANN m n).comp
        ((parallelizeConstInOut L d m Φ hL hin hout).comp (extensionANN d n)
          (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
        (by rw [inDim_sumANN, outDim_comp, outDim_parallelizeConstInOut]) := rfl

@[simp, grind =] lemma inDim_sumSameLength :
    (sumSameLength L m d Φ hL hin hout).inDim = d := rfl

@[simp, grind =] lemma outDim_sumSameLength :
    (sumSameLength L m d Φ hL hin hout).outDim = m := rfl

/-- Depth of `ANN.sumSameLength L m d Φ` equals `L` whenever `1 ≤ L`. -/
@[simp, grind =] theorem length_sumSameLength (hpos : 1 ≤ L) :
    (sumSameLength L m d Φ hL hin hout).length = L := by
  rw [sumSameLength_def, length_comp, length_comp, length_sumANN, length_extensionANN,
    length_parallelizeConstInOut hpos]
  omega

/-- Hidden-layer width of `ANN.sumSameLength` at interior level `1 ≤ i < L`:
`∑ k : Fin n, (Φ k).dimAt i`. -/
theorem dimAt_sumSameLength_of_lt {i : ℕ} (hi0 : 1 ≤ i) (hiL : i < L) :
    (sumSameLength L m d Φ hL hin hout).dimAt i = ∑ k : Fin n, (Φ k).dimAt i := by
  have hpos : 1 ≤ L := by omega
  rw [sumSameLength_def, dimAt_comp]
  have hlen_mid : ((parallelizeConstInOut L d m Φ hL hin hout).comp (extensionANN d n)
      (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])).length = L := by
    rw [length_comp, length_extensionANN, length_parallelizeConstInOut hpos]; omega
  rw [hlen_mid, ite_eq_left hiL, dimAt_comp, length_extensionANN, ite_eq_right (by omega)]
  rw [show i + 1 - 1 = i by omega]
  exact dimAt_parallelizeConstInOut hpos d m Φ hL hin hout (by omega)

/-- Full dimension tuple of `ANN.sumSameLength L m d Φ`:
`[d, ∑ k, (Φ k).dimAt 1, ..., ∑ k, (Φ k).dimAt (L - 1), m]`. -/
theorem dims_sumSameLength (hpos : 1 ≤ L) :
    (sumSameLength L m d Φ hL hin hout).dims =
      List.ofFn (fun k : Fin (L + 1) ↦
        if k.val = 0 then d else if k.val = L then m else ∑ j : Fin n, (Φ j).dimAt k.val) := by
  rw [dims_eq_ofFn_dimAt]
  have hlen := length_sumSameLength L m d Φ hL hin hout hpos
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_ofFn]
  split_ifs with h0 hL'
  · subst h0; simp
  · rw [← hlen] at hL'; simp [hL']
  · simp only [List.length_ofFn] at hi₂
    exact dimAt_sumSameLength_of_lt L m d Φ hL hin hout (by omega) (by omega)

/-- If `n > 0` and every `Φ k` has strictly positive dimensions, then `sumSameLength` has strictly
positive dimensions. -/
theorem hasPosDims_sumSameLength (hn : 0 < n) (hpos : ∀ k, (Φ k).HasPosDims) :
    (sumSameLength L m d Φ hL hin hout).HasPosDims := by
  have k₀ : Fin n := ⟨0, hn⟩
  have hL1 : 1 ≤ L := hL k₀ ▸ (Φ k₀).one_le_length
  rw [hasPosDims_iff]
  intro i hi
  rw [length_sumSameLength L m d Φ hL hin hout hL1] at hi
  by_cases hi0 : i = 0
  · subst hi0; simpa [hin k₀] using inDim_pos_of_hasPosDims (hpos k₀)
  · by_cases hiL : i = L
    · have hdim_L : (sumSameLength L m d Φ hL hin hout).dimAt L = m := by
        have h := (sumSameLength L m d Φ hL hin hout).dimAt_length
        rwa [length_sumSameLength L m d Φ hL hin hout hL1, outDim_sumSameLength] at h
      rw [hiL, hdim_L]; simpa [hout k₀] using outDim_pos_of_hasPosDims (hpos k₀)
    · rw [dimAt_sumSameLength_of_lt L m d Φ hL hin hout (by omega) (by omega)]
      have hk₀ : 0 < (Φ k₀).dimAt i :=
        ((Φ k₀).hasPosDims_iff.mp (hpos k₀)) i (by rw [hL k₀]; omega)
      exact lt_of_lt_of_le hk₀
        (Finset.single_le_sum (f := fun k ↦ (Φ k).dimAt i) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ k₀))

/-- Realization of `ANN.sumSameLength L m d Φ` equals the pointwise sum of realizations
`∑ k : Fin n, (Φ k).realizeAt a (hin k) (hout k) x`. -/
@[simp, grind =] theorem realize_sumSameLength (a : ℝ → ℝ) (x : Fin d → ℝ) :
    (sumSameLength L m d Φ hL hin hout).realize a x =
      ∑ k : Fin n, (Φ k).realizeAt a (hin k) (hout k) x := by
  have h1 := realize_sumANN_comp m n
    ((parallelizeConstInOut L d m Φ hL hin hout).comp (extensionANN d n)
      (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]))
    (by rw [inDim_sumANN, outDim_comp, outDim_parallelizeConstInOut]) a x
  have h2 := realize_comp_extensionANN d n (parallelizeConstInOut L d m Φ hL hin hout)
    (by rw [inDim_parallelizeConstInOut, outDim_extensionANN]) a x
  have h23 : ((parallelizeConstInOut L d m Φ hL hin hout).comp (extensionANN d n)
      (by rw [inDim_parallelizeConstInOut, outDim_extensionANN])).realize a x =
      concatVec (fun k : Fin n ↦ (Φ k).realizeAt a (hin k) (hout k) x) :=
    h2.trans (realize_parallelizeConstInOut L d m Φ hL hin hout a (fun _ : Fin n ↦ x))
  refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact (congrArg (fun v ↦ blockVec v k) h23).trans (blockVec_concatVec _ k)

/-- Dimension-transported realization of `ANN.sumSameLength L m d Φ`. -/
theorem realizeAt_sumSameLength (a : ℝ → ℝ)
    (hinS : (sumSameLength L m d Φ hL hin hout).inDim = d)
    (houtS : (sumSameLength L m d Φ hL hin hout).outDim = m) (x : Fin d → ℝ) :
    (sumSameLength L m d Φ hL hin hout).realizeAt a hinS houtS x =
      ∑ k : Fin n, (Φ k).realizeAt a (hin k) (hout k) x := by
  simp [realizeAt_def]

/-- Parameter count bound for `ANN.sumSameLength` when every constituent network has the same
levelwise widths as a reference network `Φ₀`: `P(⨁ Φ_k) ≤ n^2 * P(Φ₀)`. -/
theorem paramCount_sumSameLength_le (hn : 1 ≤ n) (Φ₀ : ANN)
    (hL₀ : Φ₀.length = L) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = m)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (sumSameLength L m d Φ hL hin hout).paramCount ≤ n ^ 2 * Φ₀.paramCount := by
  have hpos : 1 ≤ L := hL₀ ▸ Φ₀.one_le_length
  set S := sumSameLength L m d Φ hL hin hout with hSdef
  have hS_len : S.length = L := length_sumSameLength L m d Φ hL hin hout hpos
  have hS_dim_le : ∀ j ≤ L, S.dimAt j ≤ n * Φ₀.dimAt j := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0; rw [dimAt_zero, hSdef, inDim_sumSameLength, dimAt_zero, hin₀]
      exact Nat.le_mul_of_pos_left d (by omega)
    · by_cases hjL : j = L
      · subst hjL
        rw [← hS_len, dimAt_length, hSdef, outDim_sumSameLength, hS_len, ← hL₀, dimAt_length,
          hout₀]
        exact Nat.le_mul_of_pos_left m (by omega)
      · rw [hSdef, dimAt_sumSameLength_of_lt L m d Φ hL hin hout (by omega) (by omega)]
        simp [hdim]
  rw [paramCount_eq_sum_dimAt, paramCount_eq_sum_dimAt, hS_len, hL₀, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have h1 := hS_dim_le (k + 1) (by omega); have h2 := hS_dim_le k (by omega)
  have h3 : S.dimAt k + 1 ≤ n * (Φ₀.dimAt k + 1) := by
    calc S.dimAt k + 1 ≤ n * Φ₀.dimAt k + n := Nat.add_le_add h2 hn
      _ = n * (Φ₀.dimAt k + 1) := by ring
  calc S.dimAt (k + 1) * (S.dimAt k + 1)
      ≤ (n * Φ₀.dimAt (k + 1)) * (n * (Φ₀.dimAt k + 1)) := Nat.mul_le_mul h1 h3
    _ = n ^ 2 * (Φ₀.dimAt (k + 1) * (Φ₀.dimAt k + 1)) := by ring

/-- Weighted linear combination `⨁_{k=0}^{n-1} (c_k ⊛ Φ_k)` of equal-depth ANNs sharing input
dimension `d` and output dimension `m`. -/
def linearCombSameLength (c : Fin n → ℝ) : ANN :=
  sumSameLength L m d (fun k ↦ scalarMul (c k) (Φ k))
    (fun k ↦ by rw [length_scalarMul, hL k])
    (fun k ↦ by rw [inDim_scalarMul, hin k])
    (fun k ↦ by rw [outDim_scalarMul, hout k])

@[simp, grind =] lemma inDim_linearCombSameLength (c : Fin n → ℝ) :
    (linearCombSameLength L m d Φ hL hin hout c).inDim = d := rfl

@[simp, grind =] lemma outDim_linearCombSameLength (c : Fin n → ℝ) :
    (linearCombSameLength L m d Φ hL hin hout c).outDim = m := rfl

@[simp, grind =] lemma length_linearCombSameLength (hpos : 1 ≤ L) (c : Fin n → ℝ) :
    (linearCombSameLength L m d Φ hL hin hout c).length = L :=
  length_sumSameLength L m d _ _ _ _ hpos

/-- Realization of `ANN.linearCombSameLength`: weighted sum
`∑ k : Fin n, c k • (Φ k).realizeAt a (hin k) (hout k) x`. -/
@[simp, grind =] theorem realize_linearCombSameLength (c : Fin n → ℝ) (a : ℝ → ℝ)
    (x : Fin d → ℝ) :
    (linearCombSameLength L m d Φ hL hin hout c).realize a x =
      ∑ k : Fin n, c k • (Φ k).realizeAt a (hin k) (hout k) x := by
  have h1 := realize_sumSameLength L m d (fun k ↦ scalarMul (c k) (Φ k))
    (fun k ↦ by rw [length_scalarMul, hL k])
    (fun k ↦ by rw [inDim_scalarMul, hin k])
    (fun k ↦ by rw [outDim_scalarMul, hout k]) a x
  refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact realizeAt_scalarMul (c k) (Φ k) a (hin k) (hout k) x

/-- Parameter count bound for `ANN.linearCombSameLength` when every `Φ k` shares the levelwise
widths of `Φ₀`: `P(⨁ (c_k ⊛ Φ_k)) ≤ n^2 * P(Φ₀)`. -/
theorem paramCount_linearCombSameLength_le (hn : 1 ≤ n) (c : Fin n → ℝ) (Φ₀ : ANN)
    (hL₀ : Φ₀.length = L) (hin₀ : Φ₀.inDim = d) (hout₀ : Φ₀.outDim = m)
    (hdim : ∀ k j, (Φ k).dimAt j = Φ₀.dimAt j) :
    (linearCombSameLength L m d Φ hL hin hout c).paramCount ≤ n ^ 2 * Φ₀.paramCount :=
  paramCount_sumSameLength_le L m d _ _ _ _ hn Φ₀ hL₀ hin₀ hout₀
    (fun k j ↦ by rw [dimAt_scalarMul, hdim k j])

end EqualDepthSums

section HeterogeneousReluLinearComb

variable {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → ANN)
  (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)

/-- General linear combination of heterogeneous-depth ReLU networks sharing input dimension `d`
and output dimension `m`, extending each network to `L = max 1 (sup_k (Φ k).length)`. -/
def linearCombRelu : ANN :=
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  linearCombSameLength L m d (fun k ↦ extendDepth (Φ k) L)
    (fun k ↦ length_extendDepth (Φ k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _)))
    (fun k ↦ by rw [inDim_extendDepth, hin k])
    (fun k ↦ by rw [outDim_extendDepth, hout k]) c

@[simp, grind =] lemma inDim_linearCombRelu :
    (linearCombRelu m d c Φ hin hout).inDim = d := rfl

@[simp, grind =] lemma outDim_linearCombRelu :
    (linearCombRelu m d c Φ hin hout).outDim = m := rfl

/-- Depth of `ANN.linearCombRelu m d c Φ` equals `max 1 (sup_k (Φ k).length)`. -/
theorem length_linearCombRelu :
    (linearCombRelu m d c Φ hin hout).length =
      max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length)) := by
  unfold linearCombRelu
  exact length_linearCombSameLength _ m d _ _ _ _ (le_max_left _ _) c

/-- Under `relu`, `ANN.linearCombRelu` realizes the weighted sum of arbitrary-depth networks
sharing input dimension `d` and output dimension `m`. -/
@[simp, grind =] theorem realize_linearCombRelu (x : Fin d → ℝ) :
    (linearCombRelu m d c Φ hin hout).realize relu x =
      ∑ k : Fin n, c k • (Φ k).realizeAt relu (hin k) (hout k) x := by
  let L := max 1 (Finset.univ.sup (fun k : Fin n ↦ (Φ k).length))
  have h1 := realize_linearCombSameLength L m d (fun k ↦ extendDepth (Φ k) L)
    (fun k ↦ length_extendDepth (Φ k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _)))
    (fun k ↦ by rw [inDim_extendDepth, hin k])
    (fun k ↦ by rw [outDim_extendDepth, hout k]) c relu x
  refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  exact congrArg (c k • ·)
    (congrArg (castVec (hout k).symm) (realize_extendDepth (Φ k) L (castVec (hin k) x)))

end HeterogeneousReluLinearComb

end ANN
end NeuralNetwork
