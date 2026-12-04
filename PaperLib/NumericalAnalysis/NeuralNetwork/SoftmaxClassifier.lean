module

public import PaperLib.InformationTheory.Entropy.Softmax.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.NumericalAnalysis.NeuralNetwork.PseudoDimension
public import PaperLib.Probability.EmpiricalProcess.Generalization

/-!
# ReLU--Softmax Neural Network Classifiers, Argmax, and Cross-Entropy Loss

Finite-width, finite-depth feedforward ReLU neural network classifiers with Softmax output layers
built on `NeuralNetwork.ANN`, `NeuralNetwork.relu`, and `PaperLib.InformationTheory.softmax`:
maximum layer width bounds, deterministic argmax classification (with invariance under Softmax and
the half-gap indicator inequality), cross-entropy loss, width--depth bounded hypothesis classes
with countable pointwise-dense separability, and a `[Nontrivial]` non-vacuity witness under
standard Lean axioms.

## Main declarations

- `NeuralNetwork.ANN.maxWidth`, `NeuralNetwork.ANN.paramCount_le_of_maxWidth_le`:
  maximum layer dimension across `Φ.dims` and the quadratic-in-width parameter count bound.
- `NeuralNetwork.ANN.realizeSoftmax`:
  ReLU neural network realization composed with `PaperLib.InformationTheory.softmax`, together with
  positivity, simplex normalization, continuity, and parameter continuity.
- `NeuralNetwork.argmaxClass`, `NeuralNetwork.argmaxClass_softmax`,
  `NeuralNetwork.le_half_of_argmaxClass_ne`,
  `NeuralNetwork.half_mul_indicator_argmaxClass_ne_le_one_sub`,
  `NeuralNetwork.measurable_argmaxClass`:
  deterministic argmax classifier on `Fin m → ℝ` (`0 < m`), invariance under Softmax, the
  universal $1/2$ upper bound on misclassified probability coordinates, and Borel measurability.
- `NeuralNetwork.crossEntropyLoss`, `NeuralNetwork.one_sub_le_crossEntropyLoss`,
  `NeuralNetwork.crossEntropyLoss_softmax_eq`:
  negative log-likelihood loss $-\ln(p_y)$ and its elementary inequality $1 - p_y \le -\ln(p_y)$.
- `NeuralNetwork.reluLogitClass`, `NeuralNetwork.reluSoftmaxClass`,
  `NeuralNetwork.reluSoftmaxComponentClass`,
  `NeuralNetwork.hasCountablePointwiseDense_reluSoftmaxComponentClass`:
  width--depth bounded ReLU logit, ReLU--Softmax, and component hypothesis classes with countable
  pointwise-dense separability.
- `NeuralNetwork.exists_reluSoftmaxClassifier_witness`:
  explicit 2-layer ReLU--Softmax classifier witness in `reluSoftmaxClass 2 2 2 2`.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators

namespace NeuralNetwork

/-! ### 1. Maximum Layer Width Bound -/
namespace ANN

/-- Maximum layer dimension $\max_{0 \le k \le L} l_k$ across `Φ.dims`. -/
def maxWidth (Φ : ANN) : ℕ :=
  Φ.dims.foldr max 0

/-- Definitional expansion of `ANN.maxWidth`. -/
lemma maxWidth_def (Φ : ANN) : Φ.maxWidth = Φ.dims.foldr max 0 := by
  unfold maxWidth; rfl

private lemma foldr_max_le_iff (l : List ℕ) (W : ℕ) :
    l.foldr max 0 ≤ W ↔ ∀ d ∈ l, d ≤ W := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp, ih]

/-- For a single affine layer, `maxWidth` is `max m n`. -/
@[simp] lemma maxWidth_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxWidth = max m n := by
  simp [maxWidth_def]

/-- `Φ.maxWidth ≤ W` iff every dimension in `Φ.dims` is at most `W`. -/
theorem maxWidth_le_iff (Φ : ANN) (W : ℕ) :
    Φ.maxWidth ≤ W ↔ ∀ d ∈ Φ.dims, d ≤ W :=
  foldr_max_le_iff Φ.dims W

/-- Every dimension occurring in `Φ.dims` is at most `Φ.maxWidth`. -/
theorem le_maxWidth_of_mem_dims (Φ : ANN) {d : ℕ} (hd : d ∈ Φ.dims) :
    d ≤ Φ.maxWidth :=
  (maxWidth_le_iff Φ Φ.maxWidth).mp le_rfl d hd

/-- Every level dimension `Φ.dimAt k` is at most `Φ.maxWidth`. -/
theorem dimAt_le_maxWidth (Φ : ANN) (k : ℕ) : Φ.dimAt k ≤ Φ.maxWidth := by
  by_cases hk : k ≤ Φ.length
  · rw [dimAt_def]
    have hlt : k < Φ.dims.length := by rw [length_dims]; omega
    have hmem : Φ.dims.getD k 0 ∈ Φ.dims := by
      rw [List.getD_eq_getElem _ _ hlt]
      exact List.getElem_mem hlt
    exact le_maxWidth_of_mem_dims Φ hmem
  · rw [dimAt_eq_zero_of_gt Φ (by omega)]
    exact Nat.zero_le _

/-- The input dimension is at most `Φ.maxWidth`. -/
theorem inDim_le_maxWidth (Φ : ANN) : Φ.inDim ≤ Φ.maxWidth := by
  simpa [dimAt_zero] using dimAt_le_maxWidth Φ 0

/-- The output dimension is at most `Φ.maxWidth`. -/
theorem outDim_le_maxWidth (Φ : ANN) : Φ.outDim ≤ Φ.maxWidth := by
  simpa [dimAt_length] using dimAt_le_maxWidth Φ Φ.length

/-- Parameter count bound: if `Φ.maxWidth ≤ W`, then `Φ.paramCount ≤ Φ.length * (W * (W + 1))`. -/
theorem paramCount_le_of_maxWidth_le (Φ : ANN) {W : ℕ} (hW : Φ.maxWidth ≤ W) :
    Φ.paramCount ≤ Φ.length * (W * (W + 1)) := by
  rw [paramCount_eq_sum_dimAt]
  calc ∑ k ∈ Finset.range Φ.length, Φ.dimAt (k + 1) * (Φ.dimAt k + 1)
      ≤ ∑ _k ∈ Finset.range Φ.length, W * (W + 1) := by
        refine Finset.sum_le_sum fun k _ ↦ Nat.mul_le_mul
          ((dimAt_le_maxWidth Φ (k + 1)).trans hW)
          (Nat.add_le_add_right ((dimAt_le_maxWidth Φ k).trans hW) 1)
    _ = Φ.length * (W * (W + 1)) := by simp

/-! ### 2. ReLU--Softmax Neural Network Realization -/

/-- Realization of a ReLU neural network `Φ` with `PaperLib.InformationTheory.softmax` output
layer. -/
def realizeSoftmax (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  PaperLib.InformationTheory.softmax (Φ.realizeAt relu hin hout x)

/-- Definitional expansion of `ANN.realizeSoftmax`. -/
lemma realizeSoftmax_def (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m)
    (x : Fin n → ℝ) :
    Φ.realizeSoftmax hin hout x =
      PaperLib.InformationTheory.softmax (Φ.realizeAt relu hin hout x) := by
  unfold realizeSoftmax; rfl

/-- Componentwise expansion of `ANN.realizeSoftmax`. -/
@[simp] lemma realizeSoftmax_apply (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m)
    (x : Fin n → ℝ) (y : Fin m) :
    Φ.realizeSoftmax hin hout x y =
      PaperLib.InformationTheory.softmax (Φ.realizeAt relu hin hout x) y := by
  unfold realizeSoftmax; rfl

/-- Every coordinate of `Φ.realizeSoftmax` is nonnegative. -/
theorem realizeSoftmax_nonneg (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m)
    (x : Fin n → ℝ) (y : Fin m) :
    0 ≤ Φ.realizeSoftmax hin hout x y :=
  PaperLib.InformationTheory.softmax_nonneg _ y

/-- When `0 < m`, every coordinate of `Φ.realizeSoftmax` is strictly positive. -/
theorem realizeSoftmax_pos (Φ : ANN) {n m : ℕ} (hm : 0 < m) (hin : Φ.inDim = n)
    (hout : Φ.outDim = m) (x : Fin n → ℝ) (y : Fin m) :
    0 < Φ.realizeSoftmax hin hout x y := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact PaperLib.InformationTheory.softmax_pos _ y

/-- Every coordinate of `Φ.realizeSoftmax` is at most `1`. -/
theorem realizeSoftmax_le_one (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m)
    (x : Fin n → ℝ) (y : Fin m) :
    Φ.realizeSoftmax hin hout x y ≤ 1 :=
  PaperLib.InformationTheory.softmax_le_one _ y

/-- When `0 < m`, the coordinates of `Φ.realizeSoftmax` sum to `1`. -/
theorem sum_realizeSoftmax (Φ : ANN) {n m : ℕ} (hm : 0 < m) (hin : Φ.inDim = n)
    (hout : Φ.outDim = m) (x : Fin n → ℝ) :
    ∑ y : Fin m, Φ.realizeSoftmax hin hout x y = 1 := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  exact PaperLib.InformationTheory.sum_softmax _

private lemma continuous_softmax_fin {m : ℕ} :
    Continuous (PaperLib.InformationTheory.softmax : (Fin m → ℝ) → Fin m → ℝ) := by
  rw [continuous_pi_iff]
  intro y
  have hfun : (fun z : Fin m → ℝ ↦ PaperLib.InformationTheory.softmax z y) =
      fun z ↦ Real.exp (z y) / ∑ y' : Fin m, Real.exp (z y') := by
    funext z; exact PaperLib.InformationTheory.softmax_apply z y
  rw [hfun]
  have hne : ∀ z : Fin m → ℝ, ∑ y' : Fin m, Real.exp (z y') ≠ 0 := fun z ↦ by
    have : Nonempty (Fin m) := ⟨y⟩
    exact (PaperLib.InformationTheory.partitionFun_pos 1 z).ne' |> fun h ↦ by
      simpa [PaperLib.InformationTheory.partitionFun_def] using h
  exact (Real.continuous_exp.comp (continuous_apply y)).div (by fun_prop) hne

private lemma continuous_relu_local : Continuous relu := by
  have hfun : relu = fun x : ℝ ↦ max x 0 := funext relu_def
  rw [hfun]
  exact continuous_id.max continuous_const

/-- Continuity of `x ↦ Φ.realizeSoftmax hin hout x`. -/
theorem continuous_realizeSoftmax (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m) :
    Continuous (Φ.realizeSoftmax hin hout) :=
  continuous_softmax_fin.comp (Φ.continuous_realizeAt continuous_relu_local hin hout)

/-- Borel measurability of `x ↦ Φ.realizeSoftmax hin hout x`. -/
theorem measurable_realizeSoftmax (Φ : ANN) {n m : ℕ} (hin : Φ.inDim = n) (hout : Φ.outDim = m) :
    Measurable (Φ.realizeSoftmax hin hout) :=
  (continuous_realizeSoftmax Φ hin hout).measurable

private lemma continuous_affine_eval_ofParams {d₁ d₂ : ℕ} :
    Continuous (fun p : (Fin (d₂ * (d₁ + 1)) → ℝ) × (Fin d₁ → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2) := by
  rw [continuous_pi_iff]
  intro i
  have hfun : (fun p : (Fin (d₂ * (d₁ + 1)) → ℝ) × (Fin d₁ → ℝ) ↦
      (AffineLayer.ofParams p.1).eval p.2 i) = fun p ↦
      (∑ j : Fin d₁, p.1 (finProdFinEquiv (i, j.castSucc)) * p.2 j) +
        p.1 (finProdFinEquiv (i, Fin.last d₁)) := by
    funext p; exact AffineLayer.eval_ofParams_apply p.1 p.2 i
  rw [hfun]
  fun_prop

private lemma continuous_chain_realize_ofParams :
    ∀ {d₁ d₂ : ℕ} (c₀ : ANNChain d₁ d₂),
      Continuous (fun p : (Fin c₀.paramCount → ℝ) × (Fin d₁ → ℝ) ↦
        (c₀.ofParams p.1).realize relu p.2)
  | _, _, ANNChain.single L₀ => by
    have hfun : (fun p : (Fin (ANNChain.single L₀).paramCount → ℝ) × _ ↦
        ((ANNChain.single L₀).ofParams p.1).realize relu p.2) =
        fun p ↦ (AffineLayer.ofParams p.1).eval p.2 := by
      funext p; simp [ANNChain.ofParams_single, ANNChain.realize_single]
    rw [hfun]
    exact continuous_affine_eval_ofParams
  | d₁, d₂, ANNChain.cons head₀ tail₀ => by
    have hfun : (fun p : (Fin (ANNChain.cons head₀ tail₀).paramCount → ℝ) × (Fin d₁ → ℝ) ↦
        ((ANNChain.cons head₀ tail₀).ofParams p.1).realize relu p.2) =
        fun p ↦ (tail₀.ofParams (fun q ↦ p.1 (Fin.natAdd _ q))).realize relu
          (multidimAct relu ((AffineLayer.ofParams
            (fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q))).eval p.2)) := by
      funext p
      simp [ANNChain.ofParams_cons, ANNChain.realize_cons]
    rw [hfun]
    have hhead : Continuous (fun p : (Fin (ANNChain.cons head₀ tail₀).paramCount → ℝ) ×
        (Fin d₁ → ℝ) ↦ (AffineLayer.ofParams
          (fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q))).eval p.2) := by
      have harg : Continuous (fun p : (Fin (ANNChain.cons head₀ tail₀).paramCount → ℝ) ×
          (Fin d₁ → ℝ) ↦ ((fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q)), p.2)) :=
        (continuous_pi fun q ↦ (continuous_apply _).comp continuous_fst).prodMk continuous_snd
      exact continuous_affine_eval_ofParams.comp harg
    have hact : Continuous (fun p : (Fin (ANNChain.cons head₀ tail₀).paramCount → ℝ) ×
        (Fin d₁ → ℝ) ↦ multidimAct relu ((AffineLayer.ofParams
          (fun q ↦ p.1 (Fin.castAdd tail₀.paramCount q))).eval p.2)) :=
      (continuous_multidimAct continuous_relu_local).comp hhead
    have htail_param : Continuous (fun p : (Fin (ANNChain.cons head₀ tail₀).paramCount → ℝ) ×
        (Fin d₁ → ℝ) ↦ fun q : Fin tail₀.paramCount ↦ p.1 (Fin.natAdd _ q)) :=
      continuous_pi fun q ↦ (continuous_apply _).comp continuous_fst
    exact (continuous_chain_realize_ofParams tail₀).comp (htail_param.prodMk hact)

/-- Continuity of the Softmax output in the flattened network parameters `θ` for fixed input `x`
and class label `y`. -/
theorem continuous_realizeSoftmax_param (Φ₀ : ANN) {n m : ℕ} (hin : Φ₀.inDim = n)
    (hout : Φ₀.outDim = m) (x : Fin n → ℝ) (y : Fin m) :
    Continuous (fun θ : Fin Φ₀.chain.paramCount → ℝ ↦
      PaperLib.InformationTheory.softmax
        (castVec hout.symm ((Φ₀.chain.ofParams θ).realize relu (castVec hin x))) y) := by
  have h1 : Continuous (fun θ : Fin Φ₀.chain.paramCount → ℝ ↦
      (Φ₀.chain.ofParams θ).realize relu (castVec hin x)) :=
    (continuous_chain_realize_ofParams Φ₀.chain).comp (continuous_id.prodMk continuous_const)
  exact ((continuous_apply y).comp continuous_softmax_fin).comp
    ((continuous_castVec hout.symm).comp h1)

end ANN

/-! ### 3. Deterministic Argmax Classifier -/
section ArgmaxClass

/-- Deterministic argmax classifier on `Fin m → ℝ` (`0 < m`): the smallest index `i : Fin m`
achieving the maximum value `Finset.univ.sup' _ v`. -/
def argmaxClass {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) : Fin m :=
  let hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  let M : ℝ := Finset.univ.sup' hne v
  let S : Finset (Fin m) := Finset.univ.filter (fun i ↦ v i = M)
  have hS : S.Nonempty := by
    obtain ⟨i, hi, hvi⟩ := Finset.exists_mem_eq_sup' hne v
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hvi.symm⟩⟩
  S.min' hS

/-- Definitional expansion of `argmaxClass`. -/
lemma argmaxClass_def {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    argmaxClass hm v =
      (Finset.univ.filter (fun i : Fin m ↦
        v i = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) v)).min'
        (by
          obtain ⟨i, hi, hvi⟩ := Finset.exists_mem_eq_sup'
            (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) v
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, hvi.symm⟩⟩) := by
  unfold argmaxClass; rfl

/-- The value at `argmaxClass hm v` equals the maximum over `Fin m`. -/
theorem apply_argmaxClass_eq_sup' {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    v (argmaxClass hm v) =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) v := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter (fun i : Fin m ↦
      v i = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) v))
    (by
      obtain ⟨i, hi, hvi⟩ := Finset.exists_mem_eq_sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)) v
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hvi.symm⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

/-- Every coordinate of `v` is at most `v (argmaxClass hm v)`. -/
theorem le_apply_argmaxClass {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (j : Fin m) :
    v j ≤ v (argmaxClass hm v) := by
  rw [apply_argmaxClass_eq_sup' hm v]
  exact Finset.le_sup' v (Finset.mem_univ j)

/-- Any index attaining the maximum value is at least `argmaxClass hm v`. -/
theorem argmaxClass_le_of_eq_max {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) {i : Fin m}
    (hi : ∀ j : Fin m, v j ≤ v i) : argmaxClass hm v ≤ i := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hm)
  have hmax : v i = Finset.univ.sup' hne v :=
    le_antisymm (Finset.le_sup' v (Finset.mem_univ i))
      ((Finset.sup'_le_iff hne v).mpr fun j _ ↦ hi j)
  exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmax⟩)

/-- Characterization of `argmaxClass hm v = i`: `i` maximizes `v`, and every strictly smaller index
has a strictly smaller value. -/
theorem argmaxClass_eq_iff {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) :
    argmaxClass hm v = i ↔ (∀ j : Fin m, v j ≤ v i) ∧ ∀ j : Fin m, j < i → v j < v i := by
  constructor
  · rintro rfl
    refine ⟨le_apply_argmaxClass hm v, fun j hj ↦ lt_of_le_of_ne (le_apply_argmaxClass hm v j) ?_⟩
    intro heq
    have hle : argmaxClass hm v ≤ j := argmaxClass_le_of_eq_max hm v fun k ↦
      (le_apply_argmaxClass hm v k).trans heq.symm.le
    exact not_lt_of_ge hle hj
  · rintro ⟨hmax, hlt⟩
    refine le_antisymm (argmaxClass_le_of_eq_max hm v hmax) ?_
    by_contra hnot
    have hlt' : argmaxClass hm v < i := lt_of_not_ge hnot
    have := hlt (argmaxClass hm v) hlt'
    linarith [le_apply_argmaxClass hm v i]

/-- If `i` is the strict unique maximizer of `v`, then `argmaxClass hm v = i`. -/
theorem argmaxClass_eq_of_strict_max {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) {i : Fin m}
    (hstrict : ∀ j : Fin m, j ≠ i → v j < v i) : argmaxClass hm v = i :=
  (argmaxClass_eq_iff hm v i).mpr
    ⟨fun j ↦ by
      by_cases h : j = i
      · simp [h]
      · exact (hstrict j h).le,
     fun j hj ↦ hstrict j (ne_of_lt hj)⟩

/-- Softmax preserves the deterministic argmax classifier:
`argmaxClass hm (PaperLib.InformationTheory.softmax v) = argmaxClass hm v`. -/
theorem argmaxClass_softmax {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    argmaxClass hm (PaperLib.InformationTheory.softmax v) = argmaxClass hm v := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hZ : 0 < ∑ y' : Fin m, Real.exp (v y') := by
    simpa [PaperLib.InformationTheory.partitionFun_def] using
      PaperLib.InformationTheory.partitionFun_pos 1 v
  rw [argmaxClass_eq_iff]
  have hchar := (argmaxClass_eq_iff hm v (argmaxClass hm v)).mp rfl
  refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [PaperLib.InformationTheory.softmax_apply, PaperLib.InformationTheory.softmax_apply]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (hchar.1 j)) hZ.le
  · rw [PaperLib.InformationTheory.softmax_apply, PaperLib.InformationTheory.softmax_apply]
    exact div_lt_div_of_pos_right (Real.exp_lt_exp.mpr (hchar.2 j hj)) hZ

/-- For any probability vector `p` on `Fin m`, if `argmaxClass hm p ≠ y` then `p y ≤ 1 / 2`. -/
theorem le_half_of_argmaxClass_ne {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hnn : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin m, p i = 1) {y : Fin m}
    (hne : argmaxClass hm p ≠ y) : p y ≤ 1 / 2 := by
  have hle : p y ≤ p (argmaxClass hm p) := le_apply_argmaxClass hm p y
  have hpair : p y + p (argmaxClass hm p) ≤ ∑ i : Fin m, p i := by
    have hsub : ({y, argmaxClass hm p} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
    calc p y + p (argmaxClass hm p)
        = ∑ i ∈ ({y, argmaxClass hm p} : Finset (Fin m)), p i := by
          rw [Finset.sum_pair hne.symm]
      _ ≤ ∑ i : Fin m, p i := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnn i
  linarith

/-- Universal indicator--probability gap bound for any probability vector `p` on `Fin m`:
`(1 / 2) * 1(argmaxClass hm p ≠ y) ≤ 1 - p y`. -/
theorem half_mul_indicator_argmaxClass_ne_le_one_sub {m : ℕ} (hm : 0 < m) {p : Fin m → ℝ}
    (hnn : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin m, p i = 1) (y : Fin m) :
    (1 / 2 : ℝ) * (if argmaxClass hm p ≠ y then (1 : ℝ) else 0) ≤ 1 - p y := by
  split_ifs with hne
  · rw [mul_one]
    linarith [le_half_of_argmaxClass_ne hm hnn hsum hne]
  · rw [mul_zero]
    have hpy : p y ≤ 1 := by
      have := Finset.single_le_sum (fun i _ ↦ hnn i) (Finset.mem_univ y)
      linarith
    linarith

/-- Borel measurability of the deterministic argmax classifier `argmaxClass hm`. -/
theorem measurable_argmaxClass {m : ℕ} (hm : 0 < m) :
    Measurable (argmaxClass hm) := by
  refine measurable_to_countable' fun i ↦ ?_
  have hpre : (argmaxClass hm) ⁻¹' {i} =
      (⋂ j : Fin m, {v : Fin m → ℝ | v j ≤ v i}) ∩
      (⋂ j ∈ {j : Fin m | j < i}, {v : Fin m → ℝ | v j < v i}) := by
    ext v
    simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_ofPred_eq,
      argmaxClass_eq_iff]
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · exact MeasurableSet.iInter fun j ↦
      measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)
  · exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)

end ArgmaxClass

/-! ### 4. Cross-Entropy Loss -/
section CrossEntropy

/-- Categorical cross-entropy loss $-\ln(p_y)$ of a probability vector `p : Fin m → ℝ` at label
`y : Fin m`. -/
def crossEntropyLoss {m : ℕ} (p : Fin m → ℝ) (y : Fin m) : ℝ :=
  -Real.log (p y)

/-- Definitional expansion of `crossEntropyLoss`. -/
lemma crossEntropyLoss_def {m : ℕ} (p : Fin m → ℝ) (y : Fin m) :
    crossEntropyLoss p y = -Real.log (p y) := by
  unfold crossEntropyLoss; rfl

/-- Evaluation rule for `crossEntropyLoss`. -/
@[simp] lemma crossEntropyLoss_apply {m : ℕ} (p : Fin m → ℝ) (y : Fin m) :
    crossEntropyLoss p y = -Real.log (p y) := by
  unfold crossEntropyLoss; rfl

/-- Cross-entropy loss is nonnegative when `p y ∈ (0, 1]`. -/
theorem crossEntropyLoss_nonneg {m : ℕ} {p : Fin m → ℝ} {y : Fin m}
    (hpos : 0 < p y) (hle : p y ≤ 1) : 0 ≤ crossEntropyLoss p y := by
  rw [crossEntropyLoss_def, neg_nonneg]
  exact Real.log_nonpos hpos.le hle

/-- Elementary upper bound `1 - p y ≤ crossEntropyLoss p y` whenever `p y ∈ (0, 1]`. -/
theorem one_sub_le_crossEntropyLoss {m : ℕ} {p : Fin m → ℝ} {y : Fin m}
    (hpos : 0 < p y) : 1 - p y ≤ crossEntropyLoss p y := by
  rw [crossEntropyLoss_def]
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Explicit log-partition expression for the cross-entropy loss of a Softmax vector. -/
theorem crossEntropyLoss_softmax_eq {m : ℕ} (hm : 0 < m) (z : Fin m → ℝ) (y : Fin m) :
    crossEntropyLoss (PaperLib.InformationTheory.softmax z) y =
      PaperLib.InformationTheory.logPartition 1 z - z y := by
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  rw [crossEntropyLoss_def, PaperLib.InformationTheory.log_softmax]
  ring

/-- Joint Borel measurability of `crossEntropyLoss` on `(Fin m → ℝ) × Fin m`. -/
theorem measurable_crossEntropyLoss {m : ℕ} :
    Measurable (fun q : (Fin m → ℝ) × Fin m ↦ crossEntropyLoss q.1 q.2) := by
  have hfun : (fun q : (Fin m → ℝ) × Fin m ↦ crossEntropyLoss q.1 q.2) =
      fun q ↦ -Real.log (q.1 q.2) := by
    funext q; exact crossEntropyLoss_def q.1 q.2
  rw [hfun]
  have heval : Measurable (fun q : (Fin m → ℝ) × Fin m ↦ q.1 q.2) :=
    measurable_from_prod_countable_left fun y ↦ measurable_pi_apply y
  exact (Real.measurable_log.comp heval).neg

end CrossEntropy

/-! ### 5. Width--Depth Bounded ReLU Hypothesis Classes -/
section HypothesisClasses

/-- Class of ReLU neural network logit functions `(Fin n → ℝ) → Fin m → ℝ` with maximum layer
width at most `W` and depth (`length`) at most `D`. -/
def reluLogitClass (n m W D : ℕ) : Set ((Fin n → ℝ) → Fin m → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
    Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeAt relu hin hout}

/-- Definitional expansion of `reluLogitClass`. -/
lemma reluLogitClass_def (n m W D : ℕ) :
    reluLogitClass n m W D =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
        Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeAt relu hin hout} := by
  unfold reluLogitClass; rfl

/-- Membership characterization for `reluLogitClass`. -/
@[simp] theorem mem_reluLogitClass_iff {n m W D : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} :
    f ∈ reluLogitClass n m W D ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
        Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeAt relu hin hout := by
  rw [reluLogitClass_def]; rfl

/-- Class of ReLU--Softmax neural networks `(Fin n → ℝ) → Fin m → ℝ` with maximum layer width
at most `W` and depth at most `D`. -/
def reluSoftmaxClass (n m W D : ℕ) : Set ((Fin n → ℝ) → Fin m → ℝ) :=
  {f | ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
    Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeSoftmax hin hout}

/-- Definitional expansion of `reluSoftmaxClass`. -/
lemma reluSoftmaxClass_def (n m W D : ℕ) :
    reluSoftmaxClass n m W D =
      {f | ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
        Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeSoftmax hin hout} := by
  unfold reluSoftmaxClass; rfl

/-- Membership characterization for `reluSoftmaxClass`. -/
@[simp] theorem mem_reluSoftmaxClass_iff {n m W D : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ} :
    f ∈ reluSoftmaxClass n m W D ↔
      ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
        Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧ f = Φ.realizeSoftmax hin hout := by
  rw [reluSoftmaxClass_def]; rfl

/-- Componentwise hypothesis class `{(x, y) ↦ F(x)_y | F ∈ reluSoftmaxClass n m W D}`. -/
def reluSoftmaxComponentClass (n m W D : ℕ) : Set (((Fin n → ℝ) × Fin m) → ℝ) :=
  {h | ∃ f ∈ reluSoftmaxClass n m W D, h = fun p ↦ f p.1 p.2}

/-- Definitional expansion of `reluSoftmaxComponentClass`. -/
lemma reluSoftmaxComponentClass_def (n m W D : ℕ) :
    reluSoftmaxComponentClass n m W D =
      {h | ∃ f ∈ reluSoftmaxClass n m W D, h = fun p ↦ f p.1 p.2} := by
  unfold reluSoftmaxComponentClass; rfl

/-- Membership characterization for `reluSoftmaxComponentClass`. -/
@[simp] theorem mem_reluSoftmaxComponentClass_iff {n m W D : ℕ}
    {h : ((Fin n → ℝ) × Fin m) → ℝ} :
    h ∈ reluSoftmaxComponentClass n m W D ↔
      ∃ f ∈ reluSoftmaxClass n m W D, h = fun p ↦ f p.1 p.2 := by
  rw [reluSoftmaxComponentClass_def]; rfl

/-- `reluLogitClass n m W D` is nonempty whenever `n ≤ W`, `m ≤ W`, and `1 ≤ D`. -/
theorem nonempty_reluLogitClass {n m W D : ℕ} (hn : n ≤ W) (hm : m ≤ W) (hD : 1 ≤ D) :
    (reluLogitClass n m W D).Nonempty := by
  let L : AffineLayer n m := ⟨0, 0⟩
  let Φ : ANN := ANN.single L
  exact ⟨Φ.realizeAt relu rfl rfl, Φ, rfl, rfl,
    by simp [Φ, max_le_iff, hn, hm], by simpa [Φ] using hD, rfl⟩

/-- `reluSoftmaxClass n m W D` is nonempty whenever `n ≤ W`, `m ≤ W`, and `1 ≤ D`. -/
theorem nonempty_reluSoftmaxClass {n m W D : ℕ} (hn : n ≤ W) (hm : m ≤ W) (hD : 1 ≤ D) :
    (reluSoftmaxClass n m W D).Nonempty := by
  let L : AffineLayer n m := ⟨0, 0⟩
  let Φ : ANN := ANN.single L
  exact ⟨Φ.realizeSoftmax rfl rfl, Φ, rfl, rfl,
    by simp [Φ, max_le_iff, hn, hm], by simpa [Φ] using hD, rfl⟩

/-- `reluSoftmaxClass n m W D` is the Softmax image of `reluLogitClass n m W D`. -/
theorem reluSoftmaxClass_eq_softmax_image_reluLogitClass (n m W D : ℕ) :
    reluSoftmaxClass n m W D =
      (fun g x ↦ PaperLib.InformationTheory.softmax (g x)) '' reluLogitClass n m W D := by
  ext f
  simp only [mem_reluSoftmaxClass_iff, mem_image, mem_reluLogitClass_iff]
  constructor
  · rintro ⟨Φ, hin, hout, hW, hD, rfl⟩
    exact ⟨Φ.realizeAt relu hin hout, ⟨Φ, hin, hout, hW, hD, rfl⟩, rfl⟩
  · rintro ⟨g, ⟨Φ, hin, hout, hW, hD, rfl⟩, rfl⟩
    exact ⟨Φ, hin, hout, hW, hD, rfl⟩

/-- Every function in `reluSoftmaxComponentClass n m W D` takes values in `[0, 1]`. -/
theorem mem_Icc_of_mem_reluSoftmaxComponentClass {n m W D : ℕ}
    {h : ((Fin n → ℝ) × Fin m) → ℝ} (hh : h ∈ reluSoftmaxComponentClass n m W D)
    (p : (Fin n → ℝ) × Fin m) : h p ∈ Icc (0 : ℝ) 1 := by
  rcases hh with ⟨f, ⟨Φ, hin, hout, _, _, rfl⟩, rfl⟩
  exact ⟨Φ.realizeSoftmax_nonneg hin hout p.1 p.2, Φ.realizeSoftmax_le_one hin hout p.1 p.2⟩

/-- When `0 < m`, every function in `reluSoftmaxComponentClass n m W D` is strictly positive. -/
theorem pos_of_mem_reluSoftmaxComponentClass {n m W D : ℕ} (hm : 0 < m)
    {h : ((Fin n → ℝ) × Fin m) → ℝ} (hh : h ∈ reluSoftmaxComponentClass n m W D)
    (p : (Fin n → ℝ) × Fin m) : 0 < h p := by
  rcases hh with ⟨f, ⟨Φ, hin, hout, _, _, rfl⟩, rfl⟩
  exact Φ.realizeSoftmax_pos hm hin hout p.1 p.2

/-- Every network in `reluSoftmaxClass n m W D` is continuous. -/
theorem continuous_of_mem_reluSoftmaxClass {n m W D : ℕ} {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : f ∈ reluSoftmaxClass n m W D) : Continuous f := by
  rcases hf with ⟨Φ, hin, hout, _, _, rfl⟩
  exact Φ.continuous_realizeSoftmax hin hout

/-- Every function in `reluSoftmaxComponentClass n m W D` is Borel measurable. -/
theorem measurable_of_mem_reluSoftmaxComponentClass {n m W D : ℕ}
    {h : ((Fin n → ℝ) × Fin m) → ℝ} (hh : h ∈ reluSoftmaxComponentClass n m W D) :
    Measurable h := by
  rcases hh with ⟨f, hf, rfl⟩
  refine measurable_from_prod_countable_left fun y ↦ ?_
  exact (continuous_apply y).measurable.comp (continuous_of_mem_reluSoftmaxClass hf).measurable

private def validDimsSet (n m W D : ℕ) : Set (List ℕ) :=
  {dims | ∃ (Φ : ANN), Φ.inDim = n ∧ Φ.outDim = m ∧ Φ.maxWidth ≤ W ∧ Φ.length ≤ D ∧
    Φ.dims = dims}

private lemma finite_validDimsSet (n m W D : ℕ) : (validDimsSet n m W D).Finite := by
  let B : Set (List ℕ) :=
    ⋃ k ∈ Finset.range (D + 2),
      (fun f : Fin k → Fin (W + 1) ↦ List.ofFn (fun i ↦ (f i : ℕ))) '' Set.univ
  have hB : B.Finite :=
    (Finset.range (D + 2)).finite_toSet.biUnion fun _ _ ↦ (Set.finite_univ.image _)
  refine hB.subset ?_
  rintro dims ⟨Φ, _, _, hW, hD, rfl⟩
  refine Set.mem_iUnion₂.mpr ⟨Φ.length + 1, Finset.mem_range.mpr (by omega), ?_⟩
  refine ⟨fun i : Fin (Φ.length + 1) ↦
    ⟨Φ.dimAt i, Nat.lt_succ_of_le ((Φ.dimAt_le_maxWidth i).trans hW)⟩, Set.mem_univ _, ?_⟩
  simpa using Φ.dims_eq_ofFn_dimAt.symm

private def archComponentClass (n m : ℕ) (dims : List ℕ) : Set (((Fin n → ℝ) × Fin m) → ℝ) :=
  {h | ∃ (Φ : ANN) (hin : Φ.inDim = n) (hout : Φ.outDim = m),
    Φ.dims = dims ∧ h = fun p ↦ Φ.realizeSoftmax hin hout p.1 p.2}

private lemma hasCountablePointwiseDense_archComponentClass (n m : ℕ) (dims : List ℕ) :
    ProbabilityTheory.HasCountablePointwiseDense (archComponentClass n m dims) := by
  by_cases hne : (archComponentClass n m dims).Nonempty
  · rcases hne with ⟨_, Φ₀, hin₀, hout₀, hdims₀, _⟩
    let paramMap : (Fin Φ₀.chain.paramCount → ℝ) → ((Fin n → ℝ) × Fin m) → ℝ :=
      fun θ p ↦ PaperLib.InformationTheory.softmax
        (castVec hout₀.symm ((Φ₀.chain.ofParams θ).realize relu (castVec hin₀ p.1))) p.2
    have himg : archComponentClass n m dims = paramMap '' Set.univ := by
      ext h
      constructor
      · rintro ⟨Φ, hin, hout, hdims, rfl⟩
        have hdims_eq : Φ.dims = Φ₀.dims := hdims.trans hdims₀.symm
        have hc_eq : (Φ.chain.cast (hin.trans hin₀.symm) (hout.trans hout₀.symm)).dims =
            Φ₀.chain.dims := by
          rcases Φ with ⟨_, _, c⟩
          rcases Φ₀ with ⟨_, _, c₀⟩
          simpa using hdims_eq
        obtain ⟨θ, hθ⟩ := ANNChain.exists_ofParams_eq_of_dims_eq Φ₀.chain
          (Φ.chain.cast (hin.trans hin₀.symm) (hout.trans hout₀.symm)) hc_eq
        refine ⟨θ, Set.mem_univ _, ?_⟩
        funext p
        rcases Φ with ⟨_, _, c⟩
        have hvec : castVec hout₀.symm
            ((Φ₀.chain.ofParams θ).realize relu (castVec hin₀ p.1)) =
            castVec hout.symm (c.realize relu (castVec hin p.1)) := by
          rw [hθ, ANNChain.realize_cast, castVec_castVec, castVec_castVec]
        simpa only [paramMap, ANN.realizeSoftmax_apply, ANN.realizeAt_def, ANN.realize_mk] using
          congrArg (fun v ↦ PaperLib.InformationTheory.softmax v p.2) hvec
      · rintro ⟨θ, _, rfl⟩
        let Φ : ANN := ⟨Φ₀.inDim, Φ₀.outDim, Φ₀.chain.ofParams θ⟩
        refine ⟨Φ, hin₀, hout₀, ?_, ?_⟩
        · rcases Φ₀ with ⟨in₀, out₀, c₀⟩
          simpa [Φ, ANN.dims_mk, ANNChain.dims_ofParams] using hdims₀
        · funext p; rfl
    rw [himg]
    exact ProbabilityTheory.hasCountablePointwiseDense_image_of_continuous Set.univ paramMap
      fun p ↦ Φ₀.continuous_realizeSoftmax_param hin₀ hout₀ p.1 p.2
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ProbabilityTheory.hasCountablePointwiseDense_empty

/-- Countable pointwise-dense separability of `reluSoftmaxComponentClass n m W D`. -/
theorem hasCountablePointwiseDense_reluSoftmaxComponentClass (n m W D : ℕ) :
    ProbabilityTheory.HasCountablePointwiseDense (reluSoftmaxComponentClass n m W D) := by
  have hunion : reluSoftmaxComponentClass n m W D =
      ⋃ dims ∈ validDimsSet n m W D, archComponentClass n m dims := by
    ext h
    simp only [mem_reluSoftmaxComponentClass_iff, mem_reluSoftmaxClass_iff, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨Φ, hin, hout, hW, hD, rfl⟩, rfl⟩
      exact ⟨Φ.dims, ⟨Φ, hin, hout, hW, hD, rfl⟩, ⟨Φ, hin, hout, rfl, rfl⟩⟩
    · rintro ⟨dims, ⟨Φ₀, hin₀, hout₀, hW₀, hD₀, rfl⟩, ⟨Φ, hin, hout, hdims, rfl⟩⟩
      have hlen : Φ.length = Φ₀.length := ANN.length_eq_of_dims_eq hdims
      have hmax : Φ.maxWidth = Φ₀.maxWidth := by simp [ANN.maxWidth_def, hdims]
      exact ⟨Φ.realizeSoftmax hin hout, ⟨Φ, hin, hout, hmax ▸ hW₀, hlen ▸ hD₀, rfl⟩, rfl⟩
  rw [hunion]
  have hfin := finite_validDimsSet n m W D
  refine Set.Finite.induction_on (s := validDimsSet n m W D) hfin ?_ ?_
  · simp [ProbabilityTheory.hasCountablePointwiseDense_empty]
  · intro dims s _ _ ih
    rw [Set.biUnion_insert]
    exact (hasCountablePointwiseDense_archComponentClass n m dims).union ih

end HypothesisClasses

/-! ### 6. Non-Vacuity Witness -/
section Witnesses

/-- Explicit 2-layer ReLU--Softmax classifier witness in `reluSoftmaxClass 2 2 2 2` demonstrating
strict positivity, exact argmax classification, and positive finite cross-entropy loss. -/
theorem exists_reluSoftmaxClassifier_witness :
    ∃ f ∈ reluSoftmaxClass 2 2 2 2,
      let x : Fin 2 → ℝ := ![1, 0]
      (∀ y : Fin 2, 0 < f x y) ∧
      (∑ y : Fin 2, f x y = 1) ∧
      argmaxClass (by decide : 0 < 2) (f x) = (0 : Fin 2) ∧
      0 < crossEntropyLoss (f x) (0 : Fin 2) := by
  let L₁ : AffineLayer 2 2 := ⟨1, 0⟩
  let L₂ : AffineLayer 2 2 := ⟨1, 0⟩
  let Φ : ANN := ⟨2, 2, ANNChain.cons L₁ (ANNChain.single L₂)⟩
  have hW : Φ.maxWidth ≤ 2 := by decide
  have hD : Φ.length ≤ 2 := by decide
  refine ⟨Φ.realizeSoftmax rfl rfl, ⟨Φ, rfl, rfl, hW, hD, rfl⟩, ?_⟩
  let x : Fin 2 → ℝ := ![1, 0]
  have hlogit : Φ.realizeAt relu rfl rfl x = x := by
    ext i
    fin_cases i <;>
      simp [Φ, L₁, L₂, ANN.realize_mk, ANNChain.realize_cons,
        ANNChain.realize_single, AffineLayer.eval_apply, multidimAct_apply, relu_def, x]
  have hpos : ∀ y : Fin 2, 0 < Φ.realizeSoftmax rfl rfl x y :=
    Φ.realizeSoftmax_pos (by decide : 0 < 2) rfl rfl x
  have hsum : ∑ y : Fin 2, Φ.realizeSoftmax rfl rfl x y = 1 :=
    Φ.sum_realizeSoftmax (by decide : 0 < 2) rfl rfl x
  have harg : argmaxClass (by decide : 0 < 2) (Φ.realizeSoftmax rfl rfl x) = (0 : Fin 2) := by
    rw [ANN.realizeSoftmax_def, argmaxClass_softmax, hlogit]
    refine argmaxClass_eq_of_strict_max (by decide : 0 < 2) x fun j hj ↦ ?_
    fin_cases j
    · exact absurd rfl hj
    · norm_num [x]
  have hce : 0 < crossEntropyLoss (Φ.realizeSoftmax rfl rfl x) (0 : Fin 2) := by
    rw [crossEntropyLoss_def, neg_pos]
    refine Real.log_neg (hpos 0) ?_
    have hlt1 : Φ.realizeSoftmax rfl rfl x 0 <
        Φ.realizeSoftmax rfl rfl x 0 + Φ.realizeSoftmax rfl rfl x 1 :=
      lt_add_of_pos_right _ (hpos 1)
    have hsum2 : Φ.realizeSoftmax rfl rfl x 0 + Φ.realizeSoftmax rfl rfl x 1 = 1 := by
      simpa [Fin.sum_univ_two] using hsum
    linarith
  exact ⟨hpos, hsum, harg, hce⟩

end Witnesses

end NeuralNetwork
