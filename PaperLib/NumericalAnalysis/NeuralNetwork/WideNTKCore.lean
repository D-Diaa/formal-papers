module

public import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Core Definitions, Smoothness, and Ball Bounds for Wide Neural Tangent Kernels

Under standard Lean axioms, this module defines NTK-parameterized deep feedforward neural
networks, smoothness of forward evaluations, empirical Neural Tangent Kernels, backward adjoint
sensitivity vectors, initial layer-regularity predicates, explicit closed-form polynomial bounds,
and the standard Gaussian initialization measure:

1. **NTK-parameterized feedforward networks (`namespace NeuralNetwork`)**:
   - `NTKLayer`, `NTKParamSpace`, `ntkPreAct`, `ntkLayerEval`, `ntkHidden`, `ntkEval`.
   - `contDiff_ntkHidden`, `contDiff_ntkEval`, `contDiff_ntkEval_param`.
   - `ntkGrad`, `ntkTangentKernel`, `isSymm_ntkTangentKernel`, `posSemidef_ntkTangentKernel`.
2. **Minimum width, backward adjoints, and closed-form bounds**:
   - `minHiddenWidth`, `ntkBackHidden`, `ntkAdjPre`, `ntkBackVec`, `IsNTKWellConditioned`.
   - `ntkHessianBoundBalanced`, `ntkHessianBound`, `ntkGradBoundBalanced`, `ntkGradBound`.
3. **Standard Gaussian initialization measure**:
   - `stdGaussianNTK`, `isProbabilityMeasure_stdGaussianNTK`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace NeuralNetwork

/-! ### 1. NTK-Parameterized Feedforward Neural Network and Tangent Kernel -/

section NTKArchitecture

/-- Parameter storage for a single NTK-parameterized layer from `m` inputs to `n` outputs,
combining weight entries `Fin n × Fin m` and bias entries `Fin n` with the `ℓ²` product norm. -/
abbrev NTKLayer (m n : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin n × Fin m) × EuclideanSpace ℝ (Fin n))

namespace NTKLayer

/-- Weight matrix `W ∈ ℝ^{n × m}` of an `NTKLayer m n`. -/
def weight {m n : ℕ} (layer : NTKLayer m n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ layer.ofLp.1 (i, j)

/-- Bias vector `b ∈ ℝ^n` of an `NTKLayer m n`. -/
def bias {m n : ℕ} (layer : NTKLayer m n) : EuclideanSpace ℝ (Fin n) :=
  layer.ofLp.2

/-- Construct an `NTKLayer m n` from a weight matrix `W` and bias vector `b`. -/
def mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    NTKLayer m n :=
  WithLp.toLp 2 (WithLp.toLp 2 (fun p : Fin n × Fin m ↦ W p.1 p.2), b)

@[simp, grind =]
theorem weight_mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (mk W b).weight = W := rfl

@[simp, grind =]
theorem bias_mk {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    (mk W b).bias = b := rfl

@[simp, grind =]
theorem weight_toLp {m n : ℕ} (w : EuclideanSpace ℝ (Fin n × Fin m))
    (b : EuclideanSpace ℝ (Fin n)) :
    NTKLayer.weight (WithLp.toLp 2 (w, b)) = Matrix.of fun i j ↦ w (i, j) := rfl

@[simp, grind =]
theorem bias_toLp {m n : ℕ} (w : EuclideanSpace ℝ (Fin n × Fin m))
    (b : EuclideanSpace ℝ (Fin n)) :
    NTKLayer.bias (WithLp.toLp 2 (w, b)) = b := rfl

@[simp]
theorem weight_zero (m n : ℕ) : (0 : NTKLayer m n).weight = 0 := rfl

@[simp]
theorem bias_zero (m n : ℕ) : (0 : NTKLayer m n).bias = 0 := rfl

@[simp]
theorem weight_add {m n : ℕ} (x y : NTKLayer m n) :
    (x + y).weight = x.weight + y.weight := rfl

@[simp]
theorem bias_add {m n : ℕ} (x y : NTKLayer m n) :
    (x + y).bias = x.bias + y.bias := rfl

@[simp]
theorem weight_sub {m n : ℕ} (x y : NTKLayer m n) :
    (x - y).weight = x.weight - y.weight := rfl

@[simp]
theorem bias_sub {m n : ℕ} (x y : NTKLayer m n) :
    (x - y).bias = x.bias - y.bias := rfl

@[simp]
theorem weight_neg {m n : ℕ} (x : NTKLayer m n) :
    (-x).weight = -x.weight := rfl

@[simp]
theorem bias_neg {m n : ℕ} (x : NTKLayer m n) :
    (-x).bias = -x.bias := rfl

@[simp]
theorem weight_smul {m n : ℕ} (c : ℝ) (x : NTKLayer m n) :
    (c • x).weight = c • x.weight := rfl

@[simp]
theorem bias_smul {m n : ℕ} (c : ℝ) (x : NTKLayer m n) :
    (c • x).bias = c • x.bias := rfl

@[ext]
theorem ext {m n : ℕ} {x y : NTKLayer m n}
    (hw : x.weight = y.weight) (hb : x.bias = y.bias) : x = y := by
  apply WithLp.ofLp_injective 2
  ext1
  · ext ⟨i, j⟩
    exact congrFun (congrFun hw i) j
  · exact hb

end NTKLayer

/-- Full parameter space of an `L`-layer NTK-parameterized neural network with layer dimensions
`d : Fin (L + 1) → ℕ`. -/
abbrev NTKParamSpace {L : ℕ} (d : Fin (L + 1) → ℕ) : Type :=
  PiLp 2 (fun l : Fin L ↦ NTKLayer (d l.castSucc) (d l.succ))

/-- NTK-scaled affine pre-activation `z_i = ((m : ℝ)⁻¹).sqrt * (∑ j, W_{ij} h_j + b_i)`. -/
def ntkPreAct {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    ((m : ℝ)⁻¹).sqrt * (∑ j : Fin m, layer.weight i j * h j + layer.bias i)

theorem ntkPreAct_def {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) :
    ntkPreAct layer h = WithLp.toLp 2 fun i : Fin n ↦
      ((m : ℝ)⁻¹).sqrt * (∑ j : Fin m, layer.weight i j * h j + layer.bias i) := rfl

@[simp, grind =]
theorem ntkPreAct_apply {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    ntkPreAct layer h i =
      ((m : ℝ)⁻¹).sqrt * (∑ j : Fin m, layer.weight i j * h j + layer.bias i) := rfl

/-- Single NTK layer evaluation `h ↦ ρ(ntkPreAct layer h)` applied coordinatewise. -/
def ntkLayerEval (ρ : ℝ → ℝ) {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ ρ (ntkPreAct layer h i)

theorem ntkLayerEval_def (ρ : ℝ → ℝ) {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) :
    ntkLayerEval ρ layer h =
      WithLp.toLp 2 fun i : Fin n ↦ ρ (ntkPreAct layer h i) := rfl

@[simp, grind =]
theorem ntkLayerEval_apply (ρ : ℝ → ℝ) {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    ntkLayerEval ρ layer h i =
      ρ (((m : ℝ)⁻¹).sqrt * (∑ j : Fin m, layer.weight i j * h j + layer.bias i)) := rfl

/-- Hidden feature vector at layer `l : Fin (L + 1)` of the NTK-parameterized network, where
`l = 0` is the input `x`, hidden layers `1 ≤ l < L` apply `ntkLayerEval ρ`, and the output layer
`l = L` is linear (`ntkPreAct`). -/
def ntkHidden (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l)) :=
  Fin.induction x
    (fun (i : Fin L) (hprev : EuclideanSpace ℝ (Fin (d i.castSucc))) ↦
      if i.val + 1 < L then ntkLayerEval ρ (θ i) hprev else ntkPreAct (θ i) hprev)
    l

@[simp, grind =]
theorem ntkHidden_zero (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkHidden ρ d θ x 0 = x :=
  Fin.induction_zero (motive := fun l : Fin (L + 1) ↦ EuclideanSpace ℝ (Fin (d l))) x _

@[simp]
theorem ntkHidden_succ (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ntkHidden ρ d θ x i.succ =
      if i.val + 1 < L then ntkLayerEval ρ (θ i) (ntkHidden ρ d θ x i.castSucc)
      else ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) :=
  Fin.induction_succ (motive := fun l : Fin (L + 1) ↦ EuclideanSpace ℝ (Fin (d l))) x _ i

theorem ntkHidden_succ_of_lt (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin L) (hi : i.val + 1 < L) :
    ntkHidden ρ d θ x i.succ =
      ntkLayerEval ρ (θ i) (ntkHidden ρ d θ x i.castSucc) := by
  rw [ntkHidden_succ]
  split_ifs
  rfl

theorem ntkHidden_succ_of_eq (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin L) (hi : i.val + 1 = L) :
    ntkHidden ρ d θ x i.succ =
      ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) := by
  rw [ntkHidden_succ]
  split_ifs
  · omega
  · rfl

/-- Scalar output of an NTK-parameterized neural network with linear output layer `L`. -/
def ntkEval (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) : ℝ :=
  if h : 0 < d (Fin.last L) then ntkHidden ρ d θ x (Fin.last L) ⟨0, h⟩ else 0

theorem ntkEval_def (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkEval ρ d θ x =
      if h : 0 < d (Fin.last L) then ntkHidden ρ d θ x (Fin.last L) ⟨0, h⟩ else 0 := rfl

@[simp, grind =]
theorem ntkEval_eq_of_pos (ρ : ℝ → ℝ) {L : ℕ} {d : Fin (L + 1) → ℕ}
    (h : 0 < d (Fin.last L)) (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkEval ρ d θ x = ntkHidden ρ d θ x (Fin.last L) ⟨0, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem contDiff_ntkPreAct {m n : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun p : NTKLayer m n × EuclideanSpace ℝ (Fin m) ↦
      ntkPreAct p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i : Fin n ↦ ?_)
  simp only [NTKLayer.weight, NTKLayer.bias, Matrix.of_apply]
  have hw : ContDiff ℝ k (fun p : NTKLayer m n × EuclideanSpace ℝ (Fin m) ↦
      p.1.ofLp.1) :=
    contDiff_fst.comp ((WithLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
  have hb : ContDiff ℝ k (fun p : NTKLayer m n × EuclideanSpace ℝ (Fin m) ↦
      p.1.ofLp.2) :=
    contDiff_snd.comp ((WithLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
  have hx : ContDiff ℝ k (fun p : NTKLayer m n × EuclideanSpace ℝ (Fin m) ↦
      p.2.ofLp) :=
    (PiLp.contDiff_ofLp (p := 2)).comp contDiff_snd
  refine contDiff_const.mul ((ContDiff.sum fun j _ ↦ ?_).add ?_)
  · exact ((contDiff_apply ℝ (fun _ : Fin n × Fin m ↦ ℝ) (i, j)).comp
        ((PiLp.contDiff_ofLp (p := 2)).comp hw)).mul
      ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) j).comp hx)
  · exact (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp hb)

theorem contDiff_ntkLayerEval {ρ : ℝ → ℝ} {m n : ℕ} {k : WithTop ℕ∞}
    (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k (fun p : NTKLayer m n × EuclideanSpace ℝ (Fin m) ↦
      ntkLayerEval ρ p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i : Fin n ↦ ?_)
  exact hρ.comp ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp
    ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_ntkPreAct))

/-- Smoothness (`ContDiff ℝ k`) of all hidden representations `ntkHidden ρ d θ x l` jointly in
`(θ, x)` whenever the activation `ρ` is `ContDiff ℝ k`. -/
theorem contDiff_ntkHidden {ρ : ℝ → ℝ} {L : ℕ} (d : Fin (L + 1) → ℕ)
    {k : WithTop ℕ∞} (hρ : ContDiff ℝ k ρ) (l : Fin (L + 1)) :
    ContDiff ℝ k (fun p : NTKParamSpace d × EuclideanSpace ℝ (Fin (d 0)) ↦
      ntkHidden ρ d p.1 p.2 l) := by
  induction l using Fin.induction with
  | zero =>
    exact contDiffOn_univ.mp (contDiff_snd.contDiffOn.congr fun p _ ↦
      ntkHidden_zero ρ d p.1 p.2)
  | succ i ih =>
    have hlayer : ContDiff ℝ k
        (fun p : NTKParamSpace d × EuclideanSpace ℝ (Fin (d 0)) ↦ p.1 i) :=
      (contDiff_apply ℝ (fun l : Fin L ↦ NTKLayer (d l.castSucc) (d l.succ)) i).comp
        ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)
    by_cases hi : i.val + 1 < L
    · exact contDiffOn_univ.mp
        (((contDiff_ntkLayerEval hρ).comp (hlayer.prodMk ih)).contDiffOn.congr
          fun p _ ↦ ntkHidden_succ_of_lt ρ d p.1 p.2 i hi)
    · have hieq : i.val + 1 = L := by omega
      exact contDiffOn_univ.mp
        ((contDiff_ntkPreAct.comp (hlayer.prodMk ih)).contDiffOn.congr
          fun p _ ↦ ntkHidden_succ_of_eq ρ d p.1 p.2 i hieq)

/-- Smoothness (`ContDiff ℝ k`) of the scalar NTK network output `ntkEval ρ d θ x` jointly in
`(θ, x)` whenever the activation `ρ` is `ContDiff ℝ k`. -/
theorem contDiff_ntkEval {ρ : ℝ → ℝ} {L : ℕ} (d : Fin (L + 1) → ℕ)
    {k : WithTop ℕ∞} (hρ : ContDiff ℝ k ρ) :
    ContDiff ℝ k (fun p : NTKParamSpace d × EuclideanSpace ℝ (Fin (d 0)) ↦
      ntkEval ρ d p.1 p.2) := by
  by_cases h : 0 < d (Fin.last L)
  · exact contDiffOn_univ.mp
      (((contDiff_apply ℝ (fun _ : Fin (d (Fin.last L)) ↦ ℝ) ⟨0, h⟩).comp
        ((PiLp.contDiff_ofLp (p := 2)).comp
          (contDiff_ntkHidden d hρ (Fin.last L)))).contDiffOn.congr
        fun p _ ↦ ntkEval_eq_of_pos ρ h p.1 p.2)
  · exact contDiffOn_univ.mp (contDiff_const.contDiffOn.congr
      fun p _ ↦ dite_eq_right_of_eq_false (eq_false h))

/-- Smoothness (`ContDiff ℝ k`) of `θ ↦ ntkEval ρ d θ x` for a fixed input `x`. -/
theorem contDiff_ntkEval_param {ρ : ℝ → ℝ} {L : ℕ} (d : Fin (L + 1) → ℕ)
    {k : WithTop ℕ∞} (hρ : ContDiff ℝ k ρ) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ContDiff ℝ k (fun θ : NTKParamSpace d ↦ ntkEval ρ d θ x) :=
  (contDiff_ntkEval d hρ).comp (contDiff_id.prodMk contDiff_const)

/-- Parameter gradient `∇_θ f(θ, x) ∈ NTKParamSpace d` defined via the Riesz isomorphism
`(InnerProductSpace.toDual ℝ (NTKParamSpace d)).symm`. -/
def ntkGrad (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) : NTKParamSpace d :=
  (InnerProductSpace.toDual ℝ (NTKParamSpace d)).symm
    (fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ)

theorem ntkGrad_def (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkGrad ρ d θ x = (InnerProductSpace.toDual ℝ (NTKParamSpace d)).symm
      (fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ) := rfl

@[simp]
theorem inner_ntkGrad_left (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (v : NTKParamSpace d) :
    ⟪ntkGrad ρ d θ x, v⟫ = fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ v := by
  rw [ntkGrad_def, InnerProductSpace.toDual_symm_apply]

@[simp]
theorem norm_ntkGrad (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ‖ntkGrad ρ d θ x‖ = ‖fderiv ℝ (fun ϑ ↦ ntkEval ρ d ϑ x) θ‖ := by
  rw [ntkGrad_def, LinearIsometryEquiv.norm_map]

/-- Empirical Neural Tangent Kernel (NTK) Gram matrix
`K_{ij}(θ) = ⟪ntkGrad ρ d θ (xs i), ntkGrad ρ d θ (xs j)⟫` on `N` sample points `xs`. -/
def ntkTangentKernel (ρ : ℝ → ℝ) {L N : ℕ} (d : Fin (L + 1) → ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (d 0))) (θ : NTKParamSpace d) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪ntkGrad ρ d θ (xs i), ntkGrad ρ d θ (xs j)⟫

theorem ntkTangentKernel_def (ρ : ℝ → ℝ) {L N : ℕ} (d : Fin (L + 1) → ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (d 0))) (θ : NTKParamSpace d) :
    ntkTangentKernel ρ d xs θ =
      Matrix.of fun i j ↦ ⟪ntkGrad ρ d θ (xs i), ntkGrad ρ d θ (xs j)⟫ := rfl

@[simp, grind =]
theorem ntkTangentKernel_apply (ρ : ℝ → ℝ) {L N : ℕ} (d : Fin (L + 1) → ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (d 0))) (θ : NTKParamSpace d) (i j : Fin N) :
    ntkTangentKernel ρ d xs θ i j = ⟪ntkGrad ρ d θ (xs i), ntkGrad ρ d θ (xs j)⟫ := rfl

/-- The empirical Neural Tangent Kernel matrix is symmetric. -/
theorem isSymm_ntkTangentKernel (ρ : ℝ → ℝ) {L N : ℕ} (d : Fin (L + 1) → ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (d 0))) (θ : NTKParamSpace d) :
    (ntkTangentKernel ρ d xs θ).IsSymm := by
  ext i j
  simp [real_inner_comm]

/-- The empirical Neural Tangent Kernel matrix is positive semidefinite. -/
theorem posSemidef_ntkTangentKernel (ρ : ℝ → ℝ) {L N : ℕ} (d : Fin (L + 1) → ℕ)
    (xs : Fin N → EuclideanSpace ℝ (Fin (d 0))) (θ : NTKParamSpace d) :
    (ntkTangentKernel ρ d xs θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isSymm_ntkTangentKernel ρ d xs θ) fun v ↦ ?_
  have hsum : star v ⬝ᵥ (ntkTangentKernel ρ d xs θ *ᵥ v) =
      ‖∑ i : Fin N, v i • ntkGrad ρ d θ (xs i)‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), sum_inner]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, inner_sum,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real, RCLike.re_to_real,
      ntkTangentKernel_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  exact sq_nonneg _

end NTKArchitecture

/-! ### 2. Deterministic Wide-NTK Hessian Bound and Kernel Perturbation Stability -/

section DeterministicStability

/-! #### 2.1 Norm helpers and minimum hidden width -/

lemma norm_ofLp_fst_le {m n : ℕ} (layer : NTKLayer m n) :
    ‖layer.ofLp.1‖ ≤ ‖layer‖ := by
  have hsq : ‖layer.ofLp.1‖ ^ 2 ≤ ‖layer‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_right (sq_nonneg _)
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2

lemma norm_bias_le {m n : ℕ} (layer : NTKLayer m n) :
    ‖layer.bias‖ ≤ ‖layer‖ := by
  have hsq : ‖layer.bias‖ ^ 2 ≤ ‖layer‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact le_add_of_nonneg_left (sq_nonneg _)
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2

private lemma trace_transpose_mul_weight_eq {m n : ℕ} (layer : NTKLayer m n) :
    (layer.weightᵀ * layer.weight).trace = ‖layer.ofLp.1‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    NTKLayer.weight, Matrix.of_apply, sq]
  exact Finset.sum_comm

lemma opNorm_weight_le {m n : ℕ} (layer : NTKLayer m n) :
    ‖layer.weight.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖layer‖ := by
  calc ‖layer.weight.toEuclideanLin.toContinuousLinearMap‖
      ≤ Real.sqrt (layer.weightᵀ * layer.weight).trace :=
        TauCeti.Probability.l2_opNorm_le_sqrt_trace_transpose_mul layer.weight
    _ = ‖layer.ofLp.1‖ := by
        rw [trace_transpose_mul_weight_eq, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖layer‖ := norm_ofLp_fst_le layer

lemma opNorm_transpose_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖Mᵀ.toEuclideanLin.toContinuousLinearMap‖ =
      ‖M.toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  open scoped Matrix.Norms.L2Operator in
  simpa [Matrix.l2_opNorm_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.l2_opNorm_conjTranspose M

lemma toEuclideanLin_weight_add_bias_eq {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) :
    ntkPreAct layer h =
      ((m : ℝ)⁻¹).sqrt • (layer.weight.toEuclideanLin.toContinuousLinearMap h + layer.bias) := by
  ext i
  simp [ntkPreAct_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_add]

lemma norm_ntkPreAct_le {m n : ℕ} (layer : NTKLayer m n)
    (h : EuclideanSpace ℝ (Fin m)) :
    ‖ntkPreAct layer h‖ ≤
      ((m : ℝ)⁻¹).sqrt *
        (‖layer.weight.toEuclideanLin.toContinuousLinearMap‖ * ‖h‖ + ‖layer.bias‖) := by
  rw [toEuclideanLin_weight_add_bias_eq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  exact (norm_add_le _ _).trans
    (add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl)

lemma norm_toLp_comp_le {n : ℕ} {ρ : ℝ → ℝ} {B₀ B₁ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hρ : ∀ t : ℝ, |ρ t| ≤ B₀ + B₁ * |t|)
    (z : EuclideanSpace ℝ (Fin n)) :
    ‖(WithLp.toLp 2 fun i : Fin n ↦ ρ (z i) : EuclideanSpace ℝ (Fin n))‖ ≤
      B₀ * Real.sqrt n + B₁ * ‖z‖ := by
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ : Fin n ↦ B₀
  let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ B₁ * |z i|
  have hnorm_le : ‖(WithLp.toLp 2 fun i : Fin n ↦ ρ (z i) : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖u + v‖ := by
    have hsq : ‖(WithLp.toLp 2 fun i : Fin n ↦ ρ (z i) : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤
        ‖u + v‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, PiLp.add_apply]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hi : |ρ (z i)| ≤ B₀ + B₁ * |z i| := hρ (z i)
      have hnn : 0 ≤ B₀ + B₁ * |z i| := by positivity
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    exact abs_le_of_sq_le_sq' hsq (norm_nonneg _) |>.2
  have hu : ‖u‖ = B₀ * Real.sqrt n := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Finset.sum_const, nsmul_eq_mul, Real.sqrt_sq hB₀, mul_comm]
  have hv : ‖v‖ = B₁ * ‖z‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp only [v, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg B₁), Real.sqrt_sq hB₁]
  exact hnorm_le.trans ((norm_add_le u v).trans_eq (by rw [hu, hv]))

lemma abs_sub_le_of_deriv_bound {ρ : ℝ → ℝ} {B₁ : ℝ}
    (hdiff : Differentiable ℝ ρ) (hB₁ : ∀ t, |deriv ρ t| ≤ B₁) (a b : ℝ) :
    |ρ a - ρ b| ≤ B₁ * |a - b| := by
  simpa [Real.dist_eq, Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ ↦ hdiff.differentiableAt)
      (fun t _ ↦ by simpa [Real.norm_eq_abs] using hB₁ t)
      (mem_univ b) (mem_univ a)

/-- Minimum width `d l` across all hidden layers `0 < l.val < L`. Returns `0` when `L ≤ 1`. -/
def minHiddenWidth {L : ℕ} (d : Fin (L + 1) → ℕ) : ℕ :=
  if h : (Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L).Nonempty then
    (Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L).inf' h d
  else 0

theorem minHiddenWidth_def {L : ℕ} (d : Fin (L + 1) → ℕ) :
    minHiddenWidth d =
      if h : (Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L).Nonempty then
        (Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L).inf' h d
      else 0 := rfl

theorem minHiddenWidth_pos {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) : 0 < minHiddenWidth d := by
  let s := Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L
  have h1 : (⟨1, by omega⟩ : Fin (L + 1)) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.one_pos, by simp; omega⟩
  have hne : s.Nonempty := ⟨⟨1, by omega⟩, h1⟩
  rw [minHiddenWidth_def, dite_eq_left_of_eq_true (eq_true hne)]
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' hne d
  rw [hl₀]
  exact hd l₀

theorem minHiddenWidth_le {L : ℕ} {d : Fin (L + 1) → ℕ}
    (l : Fin (L + 1)) (h0 : 0 < l.val) (hl : l.val < L) :
    minHiddenWidth d ≤ d l := by
  let s := Finset.univ.filter fun l : Fin (L + 1) ↦ 0 < l.val ∧ l.val < L
  have hmem : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, hl⟩
  have hne : s.Nonempty := ⟨l, hmem⟩
  rw [minHiddenWidth_def, dite_eq_left_of_eq_true (eq_true hne)]
  exact Finset.inf'_le d hmem

theorem minHiddenWidth_le_max_layer {L : ℕ} (hL : 2 ≤ L) (d : Fin (L + 1) → ℕ)
    (l : Fin L) : minHiddenWidth d ≤ max (d l.castSucc) (d l.succ) := by
  by_cases h0 : l.val = 0
  · have hl1 : 0 < l.succ.val := by simp
    have hl2 : l.succ.val < L := by simp; omega
    exact (minHiddenWidth_le l.succ hl1 hl2).trans (le_max_right _ _)
  · have hl1 : 0 < l.castSucc.val := by simp; omega
    have hl2 : l.castSucc.val < L := by simp
    exact (minHiddenWidth_le l.castSucc hl1 hl2).trans (le_max_left _ _)

/-! #### 2.2 Backward adjoint sensitivity vectors and `IsNTKWellConditioned` -/

/-- Backward hidden-state sensitivity vector `∂f / ∂h^{(l)}` defined by reverse induction on
`l : Fin (L + 1)`. -/
def ntkBackHidden (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin (L + 1)) : EuclideanSpace ℝ (Fin (d l)) :=
  Fin.reverseInduction
    (WithLp.toLp 2 fun r : Fin (d (Fin.last L)) ↦ if r.val = 0 then (1 : ℝ) else 0)
    (fun (i : Fin L) (next : EuclideanSpace ℝ (Fin (d i.succ))) ↦
      WithLp.toLp 2 fun j : Fin (d i.castSucc) ↦
        ((d i.castSucc : ℝ)⁻¹).sqrt *
          ∑ r : Fin (d i.succ), (θ i).weight r j *
            if i.val + 1 < L then
              deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) * next r
            else next r)
    l

@[simp]
theorem ntkBackHidden_last (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkBackHidden ρ d θ x (Fin.last L) =
      WithLp.toLp 2 fun r : Fin (d (Fin.last L)) ↦ if r.val = 0 then (1 : ℝ) else 0 :=
  Fin.reverseInduction_last

@[simp]
theorem ntkBackHidden_castSucc (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (i : Fin L) :
    ntkBackHidden ρ d θ x i.castSucc =
      WithLp.toLp 2 fun j : Fin (d i.castSucc) ↦
        ((d i.castSucc : ℝ)⁻¹).sqrt *
          ∑ r : Fin (d i.succ), (θ i).weight r j *
            if i.val + 1 < L then
              deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
                ntkBackHidden ρ d θ x i.succ r
            else ntkBackHidden ρ d θ x i.succ r :=
  Fin.reverseInduction_castSucc i

/-- Backward pre-activation adjoint vector `∂f / ∂z^{(i+1)} ∈ ℝ^{d_{i+1}}` for layer `i : Fin L`. -/
def ntkAdjPre (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin L) : EuclideanSpace ℝ (Fin (d i.succ)) :=
  WithLp.toLp 2 fun r : Fin (d i.succ) ↦
    if i.val + 1 < L then
      deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
        ntkBackHidden ρ d θ x i.succ r
    else ntkBackHidden ρ d θ x i.succ r

@[simp, grind =]
theorem ntkAdjPre_apply (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin L) (r : Fin (d i.succ)) :
    ntkAdjPre ρ d θ x i r =
      if i.val + 1 < L then
        deriv ρ (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc) r) *
          ntkBackHidden ρ d θ x i.succ r
      else ntkBackHidden ρ d θ x i.succ r := rfl

theorem ntkBackHidden_castSucc_eq_transpose_mulVec (ρ : ℝ → ℝ) {L : ℕ}
    (d : Fin (L + 1) → ℕ) (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (i : Fin L) :
    ntkBackHidden ρ d θ x i.castSucc =
      ((d i.castSucc : ℝ)⁻¹).sqrt •
        (θ i).weightᵀ.toEuclideanLin.toContinuousLinearMap (ntkAdjPre ρ d θ x i) := by
  ext j
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, ntkAdjPre_apply]

/-- Backward hidden-layer adjoint sensitivity vector at layer `l : Fin L` (equal to
`∂f / ∂h^{(l)}` for hidden layers `0 < l`, and `0` at the input index `l = 0`). -/
def ntkBackVec (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin L) : EuclideanSpace ℝ (Fin (d l.castSucc)) :=
  if l.val = 0 then 0 else ntkBackHidden ρ d θ x l.castSucc

theorem ntkBackVec_def (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (l : Fin L) :
    ntkBackVec ρ d θ x l =
      if l.val = 0 then 0 else ntkBackHidden ρ d θ x l.castSucc := rfl

@[simp]
theorem ntkBackVec_zero (ρ : ℝ → ℝ) {L : ℕ} (hL : 0 < L) (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) :
    ntkBackVec ρ d θ x ⟨0, hL⟩ = 0 := rfl

theorem ntkBackVec_of_pos (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (l : Fin L) (hl : 0 < l.val) :
    ntkBackVec ρ d θ x l = ntkBackHidden ρ d θ x l.castSucc := by
  rw [ntkBackVec_def, ite_eq_right fun h ↦ False.elim (by omega)]

/-- Initial layer-regularity predicate requiring layer spectral/bias norm bounds
`‖W₀^{(l)}‖₂, ‖b₀^{(l)}‖₂ ≤ Λ₀ √(max d_l d_{l+1})` and backward `ℓ^∞` sensitivity bounds
`‖ntkBackVec ρ d θ₀ x l‖_∞ ≤ γ₀ / √(minHiddenWidth d)`. -/
def IsNTKWellConditioned (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ₀ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0)))
    (Λ₀ γ₀ : ℝ) : Prop :=
  (∀ l : Fin L,
    ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
    ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ))) ∧
  (∀ l : Fin L, ‖(ntkBackVec ρ d θ₀ x l).ofLp‖ ≤ γ₀ / Real.sqrt (minHiddenWidth d))

theorem isNTKWellConditioned_def (ρ : ℝ → ℝ) {L : ℕ} (d : Fin (L + 1) → ℕ)
    (θ₀ : NTKParamSpace d) (x : EuclideanSpace ℝ (Fin (d 0))) (Λ₀ γ₀ : ℝ) :
    IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀ ↔
      (∀ l : Fin L,
        ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
          Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
        ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ))) ∧
      (∀ l : Fin L, ‖(ntkBackVec ρ d θ₀ x l).ofLp‖ ≤ γ₀ / Real.sqrt (minHiddenWidth d)) :=
  Iff.rfl

/-! #### 2.3 Forward and backward norm bounds on parameter balls -/

/-- Recursive forward hidden-layer norm factor `H_k` on parameter balls of radius `R` around an
initialization bounded by `Λ₀` (`Λ = Λ₀ + R`). -/
def ntkHiddenFactor (κ B₀ B₁ Bₓ Λ : ℝ) : ℕ → ℝ
  | 0 => Bₓ
  | k + 1 => Bₓ + B₀ + (B₁ * Λ * κ + 1) * (ntkHiddenFactor κ B₀ B₁ Bₓ Λ k + 1)

theorem ntkHiddenFactor_def (κ B₀ B₁ Bₓ Λ : ℝ) :
    ntkHiddenFactor κ B₀ B₁ Bₓ Λ = fun n ↦ match n with
      | 0 => Bₓ
      | k + 1 => Bₓ + B₀ + (B₁ * Λ * κ + 1) * (ntkHiddenFactor κ B₀ B₁ Bₓ Λ k + 1) := by
  ext n; cases n <;> rfl

@[simp]
theorem ntkHiddenFactor_zero (κ B₀ B₁ Bₓ Λ : ℝ) :
    ntkHiddenFactor κ B₀ B₁ Bₓ Λ 0 = Bₓ := rfl

@[simp]
theorem ntkHiddenFactor_succ (κ B₀ B₁ Bₓ Λ : ℝ) (k : ℕ) :
    ntkHiddenFactor κ B₀ B₁ Bₓ Λ (k + 1) =
      Bₓ + B₀ + (B₁ * Λ * κ + 1) * (ntkHiddenFactor κ B₀ B₁ Bₓ Λ k + 1) := rfl

lemma ntkHiddenFactor_nonneg {κ B₀ B₁ Bₓ Λ : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBₓ : 0 ≤ Bₓ) (hΛ : 0 ≤ Λ) :
    ∀ k : ℕ, 0 ≤ ntkHiddenFactor κ B₀ B₁ Bₓ Λ k
  | 0 => hBₓ
  | k + 1 => by
    have ih := ntkHiddenFactor_nonneg hκ hB₀ hB₁ hBₓ hΛ k
    rw [ntkHiddenFactor_succ]
    positivity

lemma ntkHiddenFactor_succ_ge {κ B₀ B₁ Bₓ Λ : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBₓ : 0 ≤ Bₓ) (hΛ : 0 ≤ Λ) (k : ℕ) :
    ntkHiddenFactor κ B₀ B₁ Bₓ Λ k ≤ ntkHiddenFactor κ B₀ B₁ Bₓ Λ (k + 1) := by
  have hk := ntkHiddenFactor_nonneg hκ hB₀ hB₁ hBₓ hΛ k
  have hmul : 0 ≤ B₁ * Λ * κ := by positivity
  rw [ntkHiddenFactor_succ]
  nlinarith

lemma ntkHiddenFactor_mono {κ B₀ B₁ Bₓ Λ : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBₓ : 0 ≤ Bₓ) (hΛ : 0 ≤ Λ)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ntkHiddenFactor κ B₀ B₁ Bₓ Λ k₁ ≤ ntkHiddenFactor κ B₀ B₁ Bₓ Λ k₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (ntkHiddenFactor_succ_ge hκ hB₀ hB₁ hBₓ hΛ _)

/-- Recursive perturbation bound for layer pre-activations `‖z^{(k)}(θ) - z^{(k)}(θ₀)‖` on
`Metric.closedBall θ₀ R`. -/
def ntkPreActDiffBound (κ B₁ Λ₀ R Hmax : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => R * (Hmax + 1) + (Λ₀ * κ * B₁ + 1) * ntkPreActDiffBound κ B₁ Λ₀ R Hmax k

theorem ntkPreActDiffBound_def (κ B₁ Λ₀ R Hmax : ℝ) :
    ntkPreActDiffBound κ B₁ Λ₀ R Hmax = fun n ↦ match n with
      | 0 => 0
      | k + 1 => R * (Hmax + 1) + (Λ₀ * κ * B₁ + 1) * ntkPreActDiffBound κ B₁ Λ₀ R Hmax k := by
  ext n; cases n <;> rfl

@[simp]
theorem ntkPreActDiffBound_zero (κ B₁ Λ₀ R Hmax : ℝ) :
    ntkPreActDiffBound κ B₁ Λ₀ R Hmax 0 = 0 := rfl

@[simp]
theorem ntkPreActDiffBound_succ (κ B₁ Λ₀ R Hmax : ℝ) (k : ℕ) :
    ntkPreActDiffBound κ B₁ Λ₀ R Hmax (k + 1) =
      R * (Hmax + 1) + (Λ₀ * κ * B₁ + 1) * ntkPreActDiffBound κ B₁ Λ₀ R Hmax k := rfl

lemma ntkPreActDiffBound_nonneg {κ B₁ Λ₀ R Hmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ₀ : 0 ≤ Λ₀) (hR : 0 ≤ R) (hH : 0 ≤ Hmax) :
    ∀ k : ℕ, 0 ≤ ntkPreActDiffBound κ B₁ Λ₀ R Hmax k
  | 0 => le_rfl
  | k + 1 => by
    have ih := ntkPreActDiffBound_nonneg hκ hB₁ hΛ₀ hR hH k
    rw [ntkPreActDiffBound_succ]
    positivity

lemma ntkPreActDiffBound_mono {κ B₁ Λ₀ R Hmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ₀ : 0 ≤ Λ₀) (hR : 0 ≤ R) (hH : 0 ≤ Hmax)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ntkPreActDiffBound κ B₁ Λ₀ R Hmax k₁ ≤ ntkPreActDiffBound κ B₁ Λ₀ R Hmax k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hnn := ntkPreActDiffBound_nonneg hκ hB₁ hΛ₀ hR hH m
    have hmul : 0 ≤ Λ₀ * κ * B₁ := by positivity
    rw [ntkPreActDiffBound_succ]
    nlinarith

/-- Recursive backward pre-activation adjoint `ℓ²` norm bound `G_k` at depth `L - 1 - l` from the
output layer. -/
def ntkAdjNormBound (κ B₁ Λ : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (B₁ * Λ * κ + 1) * ntkAdjNormBound κ B₁ Λ k

theorem ntkAdjNormBound_def (κ B₁ Λ : ℝ) :
    ntkAdjNormBound κ B₁ Λ = fun n ↦ match n with
      | 0 => 1
      | k + 1 => (B₁ * Λ * κ + 1) * ntkAdjNormBound κ B₁ Λ k := by
  ext n; cases n <;> rfl

@[simp]
theorem ntkAdjNormBound_zero (κ B₁ Λ : ℝ) : ntkAdjNormBound κ B₁ Λ 0 = 1 := rfl

@[simp]
theorem ntkAdjNormBound_succ (κ B₁ Λ : ℝ) (k : ℕ) :
    ntkAdjNormBound κ B₁ Λ (k + 1) = (B₁ * Λ * κ + 1) * ntkAdjNormBound κ B₁ Λ k := rfl

lemma ntkAdjNormBound_nonneg {κ B₁ Λ : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ : 0 ≤ Λ) :
    ∀ k : ℕ, 0 ≤ ntkAdjNormBound κ B₁ Λ k
  | 0 => zero_le_one
  | k + 1 => by
    have ih := ntkAdjNormBound_nonneg hκ hB₁ hΛ k
    rw [ntkAdjNormBound_succ]
    positivity

lemma ntkAdjNormBound_mono {κ B₁ Λ : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ : 0 ≤ Λ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ntkAdjNormBound κ B₁ Λ k₁ ≤ ntkAdjNormBound κ B₁ Λ k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hnn := ntkAdjNormBound_nonneg hκ hB₁ hΛ m
    have hmul : 0 ≤ B₁ * Λ * κ := by positivity
    rw [ntkAdjNormBound_succ]
    nlinarith

/-- Recursive backward pre-activation adjoint perturbation numerator at depth `L - 1 - l` from
the output layer, divided by `√(minHiddenWidth d)`. -/
def ntkAdjDiffBound (κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 =>
    B₂ * Zdiff * γ₀ +
      (B₁ * Λ₀ * κ + 1) * ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k +
      B₁ * R * Gmax

theorem ntkAdjDiffBound_def (κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ) :
    ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax = fun n ↦ match n with
      | 0 => 0
      | k + 1 =>
        B₂ * Zdiff * γ₀ +
          (B₁ * Λ₀ * κ + 1) * ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k +
          B₁ * R * Gmax := by
  ext n; cases n <;> rfl

@[simp]
theorem ntkAdjDiffBound_zero (κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ) :
    ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax 0 = 0 := rfl

@[simp]
theorem ntkAdjDiffBound_succ (κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ) (k : ℕ) :
    ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax (k + 1) =
      B₂ * Zdiff * γ₀ +
        (B₁ * Λ₀ * κ + 1) * ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k +
        B₁ * R * Gmax := rfl

lemma ntkAdjDiffBound_nonneg {κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀)
    (hR : 0 ≤ R) (hZ : 0 ≤ Zdiff) (hG : 0 ≤ Gmax) :
    ∀ k : ℕ, 0 ≤ ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k
  | 0 => le_rfl
  | k + 1 => by
    have ih := ntkAdjDiffBound_nonneg hκ hB₁ hB₂ hΛ₀ hγ₀ hR hZ hG k
    rw [ntkAdjDiffBound_succ]
    positivity

lemma ntkAdjDiffBound_mono {κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀)
    (hR : 0 ≤ R) (hZ : 0 ≤ Zdiff) (hG : 0 ≤ Gmax) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k₁ ≤
      ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hnn := ntkAdjDiffBound_nonneg hκ hB₁ hB₂ hΛ₀ hγ₀ hR hZ hG m
    have hmul : 0 ≤ B₁ * Λ₀ * κ := by positivity
    have hadd : 0 ≤ B₂ * Zdiff * γ₀ + B₁ * R * Gmax := by positivity
    rw [ntkAdjDiffBound_succ]
    nlinarith

/-- Recursive norm bound on the directional first derivative `‖D_θ h^{(k)}(θ, x)[w]‖` along
unit directions `‖w‖ ≤ 1`. -/
def ntkD1Bound (κ B₁ Λ Hmax : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => B₁ * (Hmax + 1) + (B₁ * Λ * κ + 1) * ntkD1Bound κ B₁ Λ Hmax k

theorem ntkD1Bound_def (κ B₁ Λ Hmax : ℝ) :
    ntkD1Bound κ B₁ Λ Hmax = fun n ↦ match n with
      | 0 => 0
      | k + 1 => B₁ * (Hmax + 1) + (B₁ * Λ * κ + 1) * ntkD1Bound κ B₁ Λ Hmax k := by
  ext n; cases n <;> rfl

@[simp]
theorem ntkD1Bound_zero (κ B₁ Λ Hmax : ℝ) : ntkD1Bound κ B₁ Λ Hmax 0 = 0 := rfl

@[simp]
theorem ntkD1Bound_succ (κ B₁ Λ Hmax : ℝ) (k : ℕ) :
    ntkD1Bound κ B₁ Λ Hmax (k + 1) =
      B₁ * (Hmax + 1) + (B₁ * Λ * κ + 1) * ntkD1Bound κ B₁ Λ Hmax k := rfl

lemma ntkD1Bound_nonneg {κ B₁ Λ Hmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ : 0 ≤ Λ) (hH : 0 ≤ Hmax) :
    ∀ k : ℕ, 0 ≤ ntkD1Bound κ B₁ Λ Hmax k
  | 0 => le_rfl
  | k + 1 => by
    have ih := ntkD1Bound_nonneg hκ hB₁ hΛ hH k
    rw [ntkD1Bound_succ]
    positivity

lemma ntkD1Bound_mono {κ B₁ Λ Hmax : ℝ}
    (hκ : 0 ≤ κ) (hB₁ : 0 ≤ B₁) (hΛ : 0 ≤ Λ) (hH : 0 ≤ Hmax) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    ntkD1Bound κ B₁ Λ Hmax k₁ ≤ ntkD1Bound κ B₁ Λ Hmax k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    have hnn := ntkD1Bound_nonneg hκ hB₁ hΛ hH m
    have hmul : 0 ≤ B₁ * Λ * κ := by positivity
    rw [ntkD1Bound_succ]
    nlinarith

/-- Explicit closed-form nonnegative polynomial numerator for the balanced-width NTK second
Fréchet derivative bound `‖D²_θ f(θ, x)‖ ≤ ntkHessianBoundBalanced / √(minHiddenWidth d)`. -/
def ntkHessianBoundBalanced (L : ℕ) (κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) : ℝ :=
  let Λ := Λ₀ + R
  let Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ Λ L
  let Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
  let Gmax := ntkAdjNormBound κ B₁ Λ L
  let Gdiff := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax L
  let Binf := γ₀ + Λ₀ * κ * Gdiff + R * Gmax
  let D1max := ntkD1Bound κ B₁ Λ Hmax L
  let Z1max := Hmax + 1 + Λ * κ * D1max
  (L : ℝ) * (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2)

theorem ntkHessianBoundBalanced_def (L : ℕ) (κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) :
    ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R =
      let Λ := Λ₀ + R
      let Hmax := ntkHiddenFactor κ B₀ B₁ Bₓ Λ L
      let Zdiff := ntkPreActDiffBound κ B₁ Λ₀ R Hmax L
      let Gmax := ntkAdjNormBound κ B₁ Λ L
      let Gdiff := ntkAdjDiffBound κ B₁ B₂ Λ₀ γ₀ R Zdiff Gmax L
      let Binf := γ₀ + Λ₀ * κ * Gdiff + R * Gmax
      let D1max := ntkD1Bound κ B₁ Λ Hmax L
      let Z1max := Hmax + 1 + Λ * κ * D1max
      (L : ℝ) * (2 * Gmax * D1max + B₂ * Binf * Z1max ^ 2) := rfl

/-- Explicit closed-form nonnegative polynomial numerator for the equal-hidden-width NTK second
Fréchet derivative bound `‖D²_θ f(θ, x)‖ ≤ ntkHessianBound L B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / √m`. -/
def ntkHessianBound (L : ℕ) (B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) : ℝ :=
  ntkHessianBoundBalanced L 1 B₀ B₁ B₂ Bₓ Λ₀ γ₀ R

theorem ntkHessianBound_def (L : ℕ) (B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) :
    ntkHessianBound L B₀ B₁ B₂ Bₓ Λ₀ γ₀ R =
      ntkHessianBoundBalanced L 1 B₀ B₁ B₂ Bₓ Λ₀ γ₀ R := rfl

theorem ntkHessianBoundBalanced_nonneg (L : ℕ) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBₓ : 0 ≤ Bₓ)
    (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀) (hR : 0 ≤ R) :
    0 ≤ ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R := by
  dsimp [ntkHessianBoundBalanced]
  have hΛ : 0 ≤ Λ₀ + R := by positivity
  have hH := ntkHiddenFactor_nonneg hκ hB₀ hB₁ hBₓ hΛ L
  have hZ := ntkPreActDiffBound_nonneg hκ hB₁ hΛ₀ hR hH L
  have hG := ntkAdjNormBound_nonneg hκ hB₁ hΛ L
  have hGd := ntkAdjDiffBound_nonneg hκ hB₁ hB₂ hΛ₀ hγ₀ hR hZ hG L
  have hD1 := ntkD1Bound_nonneg hκ hB₁ hΛ hH L
  positivity

theorem ntkHessianBound_nonneg (L : ℕ) {B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBₓ : 0 ≤ Bₓ)
    (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀) (hR : 0 ≤ R) :
    0 ≤ ntkHessianBound L B₀ B₁ B₂ Bₓ Λ₀ γ₀ R :=
  ntkHessianBoundBalanced_nonneg L zero_le_one hB₀ hB₁ hB₂ hBₓ hΛ₀ hγ₀ hR

lemma sqrt_max_div_sqrt_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    Real.sqrt (max (a : ℝ) b) / Real.sqrt a ≤ Real.sqrt b := by
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have ha_pos : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by positivity)
  rw [div_le_iff₀ ha_pos, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rcases le_total (a : ℝ) b with hab | hab
  · rw [max_eq_right hab]
    exact le_mul_of_one_le_right (by positivity) ha1
  · rw [max_eq_left hab]
    exact le_mul_of_one_le_left (by positivity) hb1

lemma sqrt_max_div_sqrt_le_of_balanced {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) {κ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (i : Fin L) (hi0 : 0 < i.val) (hi1 : i.val + 1 < L) :
    Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc) ≤
      Real.sqrt κ := by
  have ha_pos : 0 < Real.sqrt (d i.castSucc) := Real.sqrt_pos.mpr (by exact_mod_cast hd _)
  rw [div_le_iff₀ ha_pos, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h1 : (d i.castSucc : ℝ) ≤ κ * d i.castSucc :=
    le_mul_of_one_le_left (by positivity) hκ
  have h2 : (d i.succ : ℝ) ≤ κ * d i.castSucc := by
    have hs := hbal i.succ (by simp) (by simp; omega)
    have hm : (minHiddenWidth d : ℝ) ≤ d i.castSucc := by
      exact_mod_cast minHiddenWidth_le i.castSucc (by simp; omega) (by simp)
    exact hs.trans (mul_le_mul_of_nonneg_left hm (by positivity))
  rcases le_total (d i.castSucc : ℝ) (d i.succ) with h | h
  · rw [max_eq_right h]; exact h2
  · rw [max_eq_left h]; exact h1

lemma opNorm_weight_sub_le {L : ℕ} {d : Fin (L + 1) → ℕ}
    {θ θ₀ : NTKParamSpace d} {R : ℝ} (hθ : θ ∈ Metric.closedBall θ₀ R) (l : Fin L) :
    ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤ R := by
  have h1 : ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖θ l - θ₀ l‖ :=
    opNorm_weight_le (θ l - θ₀ l)
  have h2 : ‖θ l - θ₀ l‖ ≤ ‖θ - θ₀‖ := PiLp.norm_apply_le (θ - θ₀) l
  have h3 : ‖θ - θ₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  exact h1.trans (h2.trans h3)

lemma norm_bias_sub_le {L : ℕ} {d : Fin (L + 1) → ℕ}
    {θ θ₀ : NTKParamSpace d} {R : ℝ} (hθ : θ ∈ Metric.closedBall θ₀ R) (l : Fin L) :
    ‖(θ l - θ₀ l).bias‖ ≤ R := by
  have h1 : ‖(θ l - θ₀ l).bias‖ ≤ ‖θ l - θ₀ l‖ := norm_bias_le (θ l - θ₀ l)
  have h2 : ‖θ l - θ₀ l‖ ≤ ‖θ - θ₀‖ := PiLp.norm_apply_le (θ - θ₀) l
  have h3 : ‖θ - θ₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  exact h1.trans (h2.trans h3)

lemma opNorm_weight_ball_le {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) {θ θ₀ : NTKParamSpace d} {Λ₀ R : ℝ}
    (hΛ : ∀ l : Fin L, ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hθ : θ ∈ Metric.closedBall θ₀ R) (l : Fin L) :
    ‖(θ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
      (Λ₀ + R) * Real.sqrt (max (d l.castSucc) (d l.succ)) := by
  have heq : (θ l).weight.toEuclideanLin.toContinuousLinearMap =
      (θ₀ l).weight.toEuclideanLin.toContinuousLinearMap +
      (θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap := by
    ext v i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have htri : ‖(θ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ +
      ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ := by
    calc ‖(θ l).weight.toEuclideanLin.toContinuousLinearMap‖
        = ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap +
            (θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ :=
          congrArg norm heq
      _ ≤ ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ +
            ‖(θ l - θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ :=
          norm_add_le _ _
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) := by
    have hpos : (1 : ℝ) ≤ max (d l.castSucc : ℝ) (d l.succ) :=
      le_trans (by exact_mod_cast hd l.castSucc) (le_max_left _ _)
    exact Real.one_le_sqrt.mpr hpos
  have hsub := opNorm_weight_sub_le hθ l
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hsub
  have hsum : ‖(θ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) + R :=
    htri.trans (add_le_add (hΛ l) hsub)
  have hmul : R ≤ R * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) :=
    le_mul_of_one_le_right hR_nn hsq1
  calc ‖(θ l).weight.toEuclideanLin.toContinuousLinearMap‖
      ≤ Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) +
          R * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) := add_le_add le_rfl hmul |>.trans' hsum
    _ = (Λ₀ + R) * Real.sqrt (max (d l.castSucc) (d l.succ)) := by ring

lemma norm_bias_ball_le {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) {θ θ₀ : NTKParamSpace d} {Λ₀ R : ℝ}
    (hb : ∀ l : Fin L, ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hθ : θ ∈ Metric.closedBall θ₀ R) (l : Fin L) :
    ‖(θ l).bias‖ ≤ (Λ₀ + R) * Real.sqrt (max (d l.castSucc) (d l.succ)) := by
  have heq : (θ l).bias = (θ₀ l).bias + (θ l - θ₀ l).bias := by
    ext i; simp
  have htri : ‖(θ l).bias‖ ≤ ‖(θ₀ l).bias‖ + ‖(θ l - θ₀ l).bias‖ := by
    calc ‖(θ l).bias‖
        = ‖(θ₀ l).bias + (θ l - θ₀ l).bias‖ := congrArg norm heq
      _ ≤ ‖(θ₀ l).bias‖ + ‖(θ l - θ₀ l).bias‖ := norm_add_le _ _
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) := by
    have hpos : (1 : ℝ) ≤ max (d l.castSucc : ℝ) (d l.succ) :=
      le_trans (by exact_mod_cast hd l.castSucc) (le_max_left _ _)
    exact Real.one_le_sqrt.mpr hpos
  have hsub := norm_bias_sub_le hθ l
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hsub
  have hsum : ‖(θ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) + R :=
    htri.trans (add_le_add (hb l) hsub)
  have hmul : R ≤ R * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) :=
    le_mul_of_one_le_right hR_nn hsq1
  calc ‖(θ l).bias‖
      ≤ Λ₀ * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) +
          R * Real.sqrt (max (d l.castSucc : ℝ) (d l.succ)) := add_le_add le_rfl hmul |>.trans' hsum
    _ = (Λ₀ + R) * Real.sqrt (max (d l.castSucc) (d l.succ)) := by ring

lemma norm_ntkHidden_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) {κ B₀ B₁ Bₓ Λ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hdiff : Differentiable ℝ ρ) (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁)
    {θ θ₀ : NTKParamSpace d}
    (hΛ : ∀ l : Fin L,
      ‖(θ₀ l).weight.toEuclideanLin.toContinuousLinearMap‖ ≤
        Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)) ∧
      ‖(θ₀ l).bias‖ ≤ Λ₀ * Real.sqrt (max (d l.castSucc) (d l.succ)))
    (hθ : θ ∈ Metric.closedBall θ₀ R)
    {x : EuclideanSpace ℝ (Fin (d 0))} (hx : ‖x‖ ≤ Bₓ) :
    ∀ l : Fin (L + 1), l.val < L →
      ‖ntkHidden ρ d θ x l‖ ≤ ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) l.val * Real.sqrt (d l) := by
  intro l hl
  have hL_pos : 0 < L := lt_of_le_of_lt (Nat.zero_le _) hl
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hBₓ_nn : 0 ≤ Bₓ := (norm_nonneg _).trans hx
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ
  have hΛ_nn : 0 ≤ Λ₀ + R := by
    let l0 : Fin L := ⟨0, hL_pos⟩
    have h0 := opNorm_weight_ball_le hd (fun l ↦ (hΛ l).1) hθ l0
    have hsq_pos : 0 < Real.sqrt (max (d l0.castSucc : ℝ) (d l0.succ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hd l0.castSucc) (le_max_left _ _))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h0) hsq_pos
  have hρ_bound : ∀ t : ℝ, |ρ t| ≤ B₀ + B₁ * |t| := fun t ↦ by
    have hsub := abs_sub_le_of_deriv_bound hdiff hB₁ t 0
    rw [sub_zero] at hsub
    have htri : |ρ t| ≤ |ρ 0| + |ρ t - ρ 0| := by
      simpa [sub_eq_add_neg, add_comm] using abs_add_le (ρ 0) (ρ t - ρ 0)
    linarith
  induction l using Fin.induction with
  | zero =>
    rw [ntkHidden_zero]
    have h1 : (1 : ℝ) ≤ Real.sqrt (d 0) := Real.one_le_sqrt.mpr (by exact_mod_cast hd 0)
    exact hx.trans (le_mul_of_one_le_right hBₓ_nn h1)
  | succ i ih =>
    rw [Fin.val_succ] at hl ⊢
    rw [ntkHidden_succ_of_lt ρ d θ x i hl]
    have ih' := ih (Nat.lt_of_succ_lt hl)
    have hW := opNorm_weight_ball_le hd (fun l ↦ (hΛ l).1) hθ i
    have hb := norm_bias_ball_le hd (fun l ↦ (hΛ l).2) hθ i
    have hz_le : ‖ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc)‖ ≤
        (Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
          Real.sqrt (d i.succ) := by
      have hpre := norm_ntkPreAct_le (θ i) (ntkHidden ρ d θ x i.castSucc)
      have hdi_pos : (0 : ℝ) < Real.sqrt (d i.castSucc) :=
        Real.sqrt_pos.mpr (by exact_mod_cast hd i.castSucc)
      rw [Real.sqrt_inv, inv_mul_eq_div] at hpre
      by_cases hi0 : i.val = 0
      · have hhi0 : ‖ntkHidden ρ d θ x i.castSucc‖ ≤ Bₓ := by
          have hic : i.castSucc = 0 := by ext; exact hi0
          rw [hic, ntkHidden_zero]; exact hx
        have hnum : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
              ‖ntkHidden ρ d θ x i.castSucc‖ + ‖(θ i).bias‖ ≤
            (Λ₀ + R) * (Bₓ + 1) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) := by
          have h1 : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
                ‖ntkHidden ρ d θ x i.castSucc‖ ≤
              (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * Bₓ :=
            mul_le_mul hW hhi0 (norm_nonneg _) (by positivity)
          linarith
        have hstep1 : (‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
              ‖ntkHidden ρ d θ x i.castSucc‖ + ‖(θ i).bias‖) / Real.sqrt (d i.castSucc) ≤
            (Λ₀ + R) * (Bₓ + 1) *
              (Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc)) := by
          have hrw : (Λ₀ + R) * (Bₓ + 1) *
                (Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc)) =
              ((Λ₀ + R) * (Bₓ + 1) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ))) /
                Real.sqrt (d i.castSucc) := by ring
          rw [hrw, div_le_div_iff_of_pos_right hdi_pos]
          exact hnum
        have hratio := sqrt_max_div_sqrt_le (hd i.castSucc) (hd i.succ)
        have hstep2 : (Λ₀ + R) * (Bₓ + 1) * Real.sqrt (d i.succ) ≤
            (Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
              Real.sqrt (d i.succ) := by
          rw [hi0, ntkHiddenFactor_zero]
          have h1 : (Λ₀ + R) * (Bₓ + 1) ≤ (Λ₀ + R) * κ * (Bₓ + 1) := by
            calc (Λ₀ + R) * (Bₓ + 1)
                = (Λ₀ + R) * 1 * (Bₓ + 1) := by ring
              _ ≤ (Λ₀ + R) * κ * (Bₓ + 1) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hκ hΛ_nn) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        exact hpre.trans (hstep1.trans
          ((mul_le_mul_of_nonneg_left hratio (by positivity)).trans hstep2))
      · have hi0_pos : 0 < i.val := Nat.pos_of_ne_zero hi0
        have hratio := sqrt_max_div_sqrt_le_of_balanced hd hκ hbal i hi0_pos hl
        have hdi_succ : (d i.castSucc : ℝ) ≤ κ * d i.succ := by
          have hs := hbal i.castSucc (by simp only [Fin.val_castSucc]; exact hi0_pos) (by simp)
          have hm : (minHiddenWidth d : ℝ) ≤ d i.succ := by
            exact_mod_cast minHiddenWidth_le i.succ (by simp)
              (by simp only [Fin.val_succ]; exact hl)
          exact hs.trans (mul_le_mul_of_nonneg_left hm hκ_nn)
        have hsqrt_le : Real.sqrt κ * Real.sqrt (d i.castSucc) ≤ κ * Real.sqrt (d i.succ) := by
          rw [← Real.sqrt_mul hκ_nn]
          calc Real.sqrt (κ * d i.castSucc)
              ≤ Real.sqrt (κ * (κ * d i.succ)) := Real.sqrt_le_sqrt
                (mul_le_mul_of_nonneg_left hdi_succ hκ_nn)
            _ = Real.sqrt (κ ^ 2 * d i.succ) := by ring_nf
            _ = κ * Real.sqrt (d i.succ) := by
                rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ_nn]
        have h1di : (1 : ℝ) ≤ Real.sqrt (d i.castSucc) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast hd i.castSucc)
        have hHf := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn i.val
        have hnum : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
              ‖ntkHidden ρ d θ x i.castSucc‖ + ‖(θ i).bias‖ ≤
            (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) *
              ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) := by
          have h1 : ‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
                ‖ntkHidden ρ d θ x i.castSucc‖ ≤
              (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) *
                (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val * Real.sqrt (d i.castSucc)) :=
            mul_le_mul hW ih' (norm_nonneg _) (by positivity)
          have h2 : ‖(θ i).bias‖ ≤
              (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) *
                Real.sqrt (d i.castSucc) := by
            calc ‖(θ i).bias‖
                ≤ (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) := hb
              _ = (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) * 1 := by ring
              _ ≤ (Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) *
                    Real.sqrt (d i.castSucc) :=
                  mul_le_mul_of_nonneg_left h1di (by positivity)
          linarith
        have hstep1 : (‖(θ i).weight.toEuclideanLin.toContinuousLinearMap‖ *
              ‖ntkHidden ρ d θ x i.castSucc‖ + ‖(θ i).bias‖) / Real.sqrt (d i.castSucc) ≤
            (Λ₀ + R) * (Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) / Real.sqrt (d i.castSucc)) *
              ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) := by
          have hrw : (Λ₀ + R) * (Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) /
                Real.sqrt (d i.castSucc)) *
                ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) =
              ((Λ₀ + R) * Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) *
                ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc))) /
                Real.sqrt (d i.castSucc) := by ring
          rw [hrw, div_le_div_iff_of_pos_right hdi_pos]
          exact hnum
        have hstep2 : (Λ₀ + R) * Real.sqrt κ *
              ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) ≤
            (Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
              Real.sqrt (d i.succ) := by
          have hrw1 : (Λ₀ + R) * Real.sqrt κ *
                ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) =
              (Λ₀ + R) * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
                (Real.sqrt κ * Real.sqrt (d i.castSucc)) := by ring
          have hrw2 : (Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
                Real.sqrt (d i.succ) =
              (Λ₀ + R) * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
                (κ * Real.sqrt (d i.succ)) := by ring
          rw [hrw1, hrw2]
          exact mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        have hstep1b : (Λ₀ + R) * (Real.sqrt (max (d i.castSucc : ℝ) (d i.succ)) /
              Real.sqrt (d i.castSucc)) *
              ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) ≤
            (Λ₀ + R) * Real.sqrt κ *
              ((ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) * Real.sqrt (d i.castSucc)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hratio hΛ_nn) (by positivity)
        exact hpre.trans (hstep1.trans (hstep1b.trans hstep2))
    have hcomp := norm_toLp_comp_le hB₀_nn hB₁_nn hρ_bound
      (ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc))
    have hHf := ntkHiddenFactor_nonneg hκ_nn hB₀_nn hB₁_nn hBₓ_nn hΛ_nn i.val
    have hmul : B₁ * ‖ntkPreAct (θ i) (ntkHidden ρ d θ x i.castSucc)‖ ≤
        B₁ * ((Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
          Real.sqrt (d i.succ)) :=
      mul_le_mul_of_nonneg_left hz_le hB₁_nn
    have hpoly : B₀ + B₁ * ((Λ₀ + R) * κ *
          (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1)) ≤
        Bₓ + B₀ + (B₁ * (Λ₀ + R) * κ + 1) *
          (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) := by
      linarith
    have hfin : B₀ * Real.sqrt (d i.succ) +
          B₁ * ((Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
            Real.sqrt (d i.succ)) ≤
        (Bₓ + B₀ + (B₁ * (Λ₀ + R) * κ + 1) *
          (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1)) * Real.sqrt (d i.succ) := by
      have hrw : B₀ * Real.sqrt (d i.succ) +
            B₁ * ((Λ₀ + R) * κ * (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1) *
              Real.sqrt (d i.succ)) =
          (B₀ + B₁ * ((Λ₀ + R) * κ *
            (ntkHiddenFactor κ B₀ B₁ Bₓ (Λ₀ + R) i.val + 1))) * Real.sqrt (d i.succ) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_right hpoly (Real.sqrt_nonneg _)
    exact hcomp.trans ((add_le_add le_rfl hmul).trans hfin)

/-- Explicit closed-form nonnegative polynomial bound on `‖ntkGrad ρ d θ₀ x‖` under
balanced hidden widths `d l ≤ κ * minHiddenWidth d`. -/
def ntkGradBoundBalanced (L : ℕ) (κ B₀ B₁ Bₓ Λ₀ : ℝ) : ℝ :=
  (L : ℝ) * ntkAdjNormBound κ B₁ Λ₀ L * (ntkHiddenFactor κ B₀ B₁ Bₓ Λ₀ L + 1)

theorem ntkGradBoundBalanced_def (L : ℕ) (κ B₀ B₁ Bₓ Λ₀ : ℝ) :
    ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀ =
      (L : ℝ) * ntkAdjNormBound κ B₁ Λ₀ L * (ntkHiddenFactor κ B₀ B₁ Bₓ Λ₀ L + 1) := rfl

/-- Explicit closed-form nonnegative polynomial bound on `‖ntkGrad ρ d θ₀ x‖` under equal
hidden widths. -/
def ntkGradBound (L : ℕ) (B₀ B₁ Bₓ Λ₀ : ℝ) : ℝ :=
  ntkGradBoundBalanced L 1 B₀ B₁ Bₓ Λ₀

theorem ntkGradBound_def (L : ℕ) (B₀ B₁ Bₓ Λ₀ : ℝ) :
    ntkGradBound L B₀ B₁ Bₓ Λ₀ = ntkGradBoundBalanced L 1 B₀ B₁ Bₓ Λ₀ := rfl

theorem ntkGradBoundBalanced_nonneg (L : ℕ) {κ B₀ B₁ Bₓ Λ₀ : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBₓ : 0 ≤ Bₓ) (hΛ₀ : 0 ≤ Λ₀) :
    0 ≤ ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀ := by
  dsimp [ntkGradBoundBalanced]
  have hG := ntkAdjNormBound_nonneg hκ hB₁ hΛ₀ L
  have hH := ntkHiddenFactor_nonneg hκ hB₀ hB₁ hBₓ hΛ₀ L
  positivity

theorem ntkGradBound_nonneg (L : ℕ) {B₀ B₁ Bₓ Λ₀ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hBₓ : 0 ≤ Bₓ) (hΛ₀ : 0 ≤ Λ₀) :
    0 ≤ ntkGradBound L B₀ B₁ Bₓ Λ₀ :=
  ntkGradBoundBalanced_nonneg L zero_le_one hB₀ hB₁ hBₓ hΛ₀

/-- Explicit closed-form NTK Rayleigh perturbation bound on `Metric.closedBall θ₀ R` for
balanced hidden widths `d l ≤ κ * minHiddenWidth d` with `m = minHiddenWidth d`. -/
def ntkKernelPerturbBalanced (L N : ℕ) (κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) (m : ℕ) : ℝ :=
  let Δ := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R * R / Real.sqrt m
  let G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
  (N : ℝ) * Δ * (2 * G₀ + Δ)

theorem ntkKernelPerturbBalanced_def (L N : ℕ) (κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) (m : ℕ) :
    ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m =
      let Δ := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R * R / Real.sqrt m
      let G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
      (N : ℝ) * Δ * (2 * G₀ + Δ) := rfl

/-- Explicit closed-form NTK Rayleigh perturbation bound on `Metric.closedBall θ₀ R` for equal
hidden widths `m = minHiddenWidth d`. -/
def ntkKernelPerturb (L N : ℕ) (B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) (m : ℕ) : ℝ :=
  ntkKernelPerturbBalanced L N 1 B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m

theorem ntkKernelPerturb_def (L N : ℕ) (B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ) (m : ℕ) :
    ntkKernelPerturb L N B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m =
      ntkKernelPerturbBalanced L N 1 B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m := rfl

theorem ntkKernelPerturbBalanced_nonneg (L N : ℕ) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBₓ : 0 ≤ Bₓ)
    (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀) (hR : 0 ≤ R) (m : ℕ) :
    0 ≤ ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m := by
  dsimp [ntkKernelPerturbBalanced]
  have hH := ntkHessianBoundBalanced_nonneg L hκ hB₀ hB₁ hB₂ hBₓ hΛ₀ hγ₀ hR
  have hG := ntkGradBoundBalanced_nonneg L hκ hB₀ hB₁ hBₓ hΛ₀
  positivity

end DeterministicStability

/-! ### 3. Standard Gaussian Initialization Measure -/

section GaussianMeasure

/-- Standard Gaussian initialization measure on `NTKParamSpace d`, with independent `N(0, 1)`
entries across all layer weights and biases. -/
def stdGaussianNTK {L : ℕ} (d : Fin (L + 1) → ℕ) : Measure (NTKParamSpace d) :=
  ProbabilityTheory.stdGaussian (NTKParamSpace d)

instance isProbabilityMeasure_stdGaussianNTK {L : ℕ} (d : Fin (L + 1) → ℕ) :
    IsProbabilityMeasure (stdGaussianNTK d) :=
  ProbabilityTheory.isProbabilityMeasure_stdGaussian

end GaussianMeasure

end NeuralNetwork
