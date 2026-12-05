module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Kolmogorov–Arnold Network Architectures, B-Spline Layers, and MLP Embeddings

This module develops reusable infrastructure under standard Lean axioms for Kolmogorov–Arnold
Networks (KANs), their calculus and smoothness theory, Cox–de Boor B-spline and finite-basis
parameterizations, canonical realization-preserving embeddings of feedforward multilayer
perceptrons (MLPs), and canonical bridges to `PaperLib.NeuralNetwork.KANLayer`,
`PaperLib.NeuralNetwork.ScaledKANLayer`, and `PaperLib.NeuralNetwork.KANChain`
(`PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.Basic`):

1. **Univariate edge-activated KAN layers (`PaperLib.NeuralNetwork.KANLayer`, aliased as
   `PaperLib.KolmogorovArnold.KANLayer`)**: post-activations `postAct`, zero-input evaluation,
   continuity, `C^k` smoothness, and the Jacobian Fréchet derivative extending the shared layer
   vector-space and evaluation API in `Basic`.
2. **Multi-layer KAN chains (`KANChain`) and bundled `KAN`**: unscaled chains indexed by `(m, n)`
   (matching `NeuralNetwork.ANNChain` with value-level `dims`, endomorphic `comp`, and strict
   associativity—distinct from the type-level hidden-width-indexed scaled residual
   `PaperLib.NeuralNetwork.KANChain : ℕ → ℕ → List ℕ → Type`), invariants `length`, `dims`,
   `dimAt`, `edgeCount`, realizations, two-layer (`[n, 2n + 1, 1]`) and four-layer nested sums, and
   deep regularity and chain rules.
3. **B-spline KAN layers and parametric basis architectures (`BasisKANArch`)**: `bsplineKANLayer`
   and `bsplineClampedKANLayer` with parameter linearity and partition-of-unity constant
   reproduction, plus multi-layer `BasisKANArch` flattened over `EuclideanSpace ℝ (Fin P)`, proving
   joint `C^k` smoothness in `(θ, x)`, parameter Fréchet differentiability, and evolutionary
   parameter chain rules along time-differentiable curves `t ↦ θ t`.
4. **Embeddings of feedforward MLPs into KANs**: depth-preserving `kanOfAlternatingMLP`, exact
   all-dimension `kanOfAffineLayer` / `kanOfANNChain` / `kanOfANN` via linear and diagonal KAN
   layers, and strict single-layer expressivity separation against `NeuralNetwork.AffineLayer`.
5. **Bridge to `PaperLib.NeuralNetwork` KAN carriers**: direct sharing of
   `PaperLib.NeuralNetwork.KANLayer` via `toScaledKANLayer`/`toKANLayer`, canonical chain embedding
   `KANChain.toNeuralChain`, forgetful projection `KANChain.ofNeuralChain`, equivalence
   `KANChain.equivUnscaledNeuralChain` against `IsUnscaledNeuralChain`, and strict separation
   witness `exists_neuralKANChain_eval_ne_ofNeuralChain`.

## Main definitions

- `PaperLib.KolmogorovArnold.KANLayer` (alias for `PaperLib.NeuralNetwork.KANLayer`),
  `PaperLib.NeuralNetwork.KANLayer.postAct`.
- `PaperLib.KolmogorovArnold.KANChain`, `PaperLib.KolmogorovArnold.KANChain.comp`,
  `PaperLib.KolmogorovArnold.KANChain.realize`, `PaperLib.KolmogorovArnold.KANChain.realizeEuclid`,
  `PaperLib.KolmogorovArnold.KANChain.realizeScalar`, `PaperLib.KolmogorovArnold.KANChain.twoLayer`,
  `PaperLib.KolmogorovArnold.KAN`.
- `PaperLib.KolmogorovArnold.bsplineKANLayer`, `PaperLib.KolmogorovArnold.bsplineClampedKANLayer`,
  `PaperLib.KolmogorovArnold.BasisKANArch`, `PaperLib.KolmogorovArnold.BasisKANArch.paramCount`,
  `PaperLib.KolmogorovArnold.BasisKANArch.toKANChain`,
  `PaperLib.KolmogorovArnold.BasisKANArch.realizeEuclid`.
- `PaperLib.NeuralNetwork.KANLayer.ofMatrix`, `PaperLib.NeuralNetwork.KANLayer.ofLinearAct`,
  `PaperLib.NeuralNetwork.KANLayer.ofDiag`, `PaperLib.KolmogorovArnold.MatrixChain`,
  `PaperLib.KolmogorovArnold.kanOfAlternatingMLP`, `PaperLib.KolmogorovArnold.kanOfAffineLayer`,
  `PaperLib.KolmogorovArnold.kanOfANNChain`, `PaperLib.KolmogorovArnold.kanOfANN`.
- `PaperLib.KolmogorovArnold.KANChain.hiddenDims`,
  `PaperLib.KolmogorovArnold.KANChain.toNeuralChain`,
  `PaperLib.KolmogorovArnold.KANChain.ofNeuralChain`,
  `PaperLib.KolmogorovArnold.IsUnscaledNeuralChain`,
  `PaperLib.KolmogorovArnold.KANChain.equivUnscaledNeuralChain`.

## Main results

- `PaperLib.NeuralNetwork.KANLayer.continuous_eval`,
  `PaperLib.NeuralNetwork.KANLayer.contDiff_eval`,
  `PaperLib.NeuralNetwork.KANLayer.hasFDerivAt_eval`.
- `PaperLib.KolmogorovArnold.KANChain.realizeScalar_twoLayer`,
  `PaperLib.KolmogorovArnold.KANChain.realizeScalar_fourLayer`.
- `PaperLib.KolmogorovArnold.bsplineClampedKANLayer_const_coeff_eval`,
  `PaperLib.KolmogorovArnold.BasisKANArch.contDiff_realizeEuclid_uncurry`,
  `PaperLib.KolmogorovArnold.BasisKANArch.differentiable_realizeEuclid_param`,
  `PaperLib.KolmogorovArnold.BasisKANArch.hasFDerivAt_realizeEuclid_paramCurve`,
  `PaperLib.KolmogorovArnold.BasisKANArch.hasDerivAt_realizeEuclid_paramCurve`.
- `PaperLib.KolmogorovArnold.realize_kanOfANN`,
  `PaperLib.KolmogorovArnold.exists_kanLayer_ne_affineLayer`,
  `PaperLib.KolmogorovArnold.exists_neuralKANChain_eval_ne_ofNeuralChain`.

## References

- Z. Liu, M. Tegmark, P. Ma, W. Matusik, and Y. Wang, *Kolmogorov–Arnold Networks Meet Science*,
  Physical Review X (2025), `doi:10.1103/4t7t-v19l`.
- C. de Boor, *A Practical Guide to Splines*, Springer-Verlag, New York (1978),
  `doi:10.1007/978-1-4612-6333-3`.
- L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press (2007),
  `doi:10.1017/cbo9780511618994`.
- A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica (1999),
  `doi:10.1017/s0962492900002919`.

## Tags

Kolmogorov–Arnold networks, B-splines, neural networks, Fréchet calculus, MLP embedding
-/

public section

namespace PaperLib

/-! ### 1. Univariate Edge-Activated KAN Layers -/

namespace NeuralNetwork.KANLayer

/-- Post-activation matrix `x̃_{j, i} = L.edgeAct j i (x i)` of a `KANLayer` at input `x`. -/
@[expose] def postAct {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) (j : Fin n) (i : Fin m) : ℝ :=
  L.edgeAct j i (x i)

lemma postAct_def {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) :
    L.postAct x = fun j i ↦ L.edgeAct j i (x i) := rfl

@[grind =] lemma postAct_apply {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ)
    (j : Fin n) (i : Fin m) : L.postAct x j i = L.edgeAct j i (x i) := rfl

lemma eval_eq_sum_postAct {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) (j : Fin n) :
    L.eval x j = ∑ i : Fin m, L.postAct x j i := rfl

@[simp, grind =] lemma eval_of_inDim_zero {n : ℕ} (L : KANLayer 0 n) (x : Fin 0 → ℝ) :
    L.eval x = 0 := by ext j; simp

/-! #### Continuity, Smoothness, and Jacobian Fréchet Derivative of `KANLayer` -/

/-- If every edge activation `L.edgeAct j i` is continuous, then `L.eval` is continuous. -/
theorem continuous_eval {m n : ℕ} {L : KANLayer m n}
    (hL : ∀ j i, Continuous (L.edgeAct j i)) : Continuous L.eval :=
  HasContinuous.continuous_eval hL

/-- If every edge activation `L.edgeAct j i` is continuous, then `L.evalEuclid` is continuous. -/
theorem continuous_evalEuclid {m n : ℕ} {L : KANLayer m n}
    (hL : ∀ j i, Continuous (L.edgeAct j i)) : Continuous L.evalEuclid :=
  HasContinuous.continuous_evalEuclid hL

/-- If every edge activation `L.edgeAct j i` is `ContDiff ℝ k`, then `L.eval` is
`ContDiff ℝ k`. -/
theorem contDiff_eval {m n : ℕ} {L : KANLayer m n} {k : WithTop ℕ∞}
    (hL : ∀ j i, ContDiff ℝ k (L.edgeAct j i)) : ContDiff ℝ k L.eval :=
  HasContDiff.contDiff_eval hL

/-- If every edge activation `L.edgeAct j i` is `ContDiff ℝ k`, then `L.evalEuclid` is
`ContDiff ℝ k`. -/
theorem contDiff_evalEuclid {m n : ℕ} {L : KANLayer m n} {k : WithTop ℕ∞}
    (hL : ∀ j i, ContDiff ℝ k (L.edgeAct j i)) : ContDiff ℝ k L.evalEuclid :=
  HasContDiff.contDiff_evalEuclid hL

/-- Explicit Fréchet derivative of `KANLayer.eval`: if each univariate edge `L.edgeAct j i` has
scalar derivative `d j i` at `x i`, then `L.eval` has Fréchet derivative at `x` given by the
continuous linear map associated to the Jacobian matrix `Matrix.of (fun j i ↦ d j i)`. -/
theorem hasFDerivAt_eval {m n : ℕ} {L : KANLayer m n} {x : Fin m → ℝ}
    {d : Fin n → Fin m → ℝ} (hd : ∀ j i, HasDerivAt (L.edgeAct j i) (d j i) (x i)) :
    HasFDerivAt L.eval
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun j i ↦ d j i))) x := by
  rw [hasFDerivAt_pi']; intro j
  have hsum := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) ↦
    (hd j i).hasFDerivAt.comp x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin m ↦ ℝ) i x)
  rw [show (fun y : Fin m → ℝ ↦ L.eval y j) =
      ∑ i : Fin m, (L.edgeAct j i ∘ fun f : Fin m → ℝ ↦ f i) from by ext y; simp]
  exact hsum.congr_fderiv (by ext v; simp [Matrix.mulVec, dotProduct, mul_comm])

/-- Pointwise differentiability of `KANLayer.eval` when each edge `L.edgeAct j i` is differentiable
at `x i`. -/
theorem differentiableAt_eval {m n : ℕ} {L : KANLayer m n} {x : Fin m → ℝ}
    (hL : ∀ j i, DifferentiableAt ℝ (L.edgeAct j i) (x i)) : DifferentiableAt ℝ L.eval x :=
  (L.hasFDerivAt_eval fun j i ↦ (hL j i).hasDerivAt).differentiableAt

/-- Global Fréchet differentiability of `KANLayer.eval` when every edge activation is
differentiable on `ℝ`. -/
theorem differentiable_eval {m n : ℕ} {L : KANLayer m n}
    (hL : ∀ j i, Differentiable ℝ (L.edgeAct j i)) : Differentiable ℝ L.eval :=
  fun x ↦ L.differentiableAt_eval fun j i ↦ hL j i (x i)

/-- Global Fréchet differentiability of `KANLayer.evalEuclid` when every edge activation is
differentiable on `ℝ`. -/
theorem differentiable_evalEuclid {m n : ℕ} {L : KANLayer m n}
    (hL : ∀ j i, Differentiable ℝ (L.edgeAct j i)) : Differentiable ℝ L.evalEuclid :=
  ((PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 1)).differentiable one_ne_zero).comp
    ((L.differentiable_eval hL).comp
      ((PiLp.contDiff_ofLp (𝕜 := ℝ) (p := 2) (n := 1)).differentiable one_ne_zero))

/-- Explicit Jacobian matrix-vector formula for `fderiv ℝ L.eval x` when each edge `L.edgeAct j i`
is differentiable at `x i`. -/
theorem fderiv_eval_apply {m n : ℕ} {L : KANLayer m n} {x v : Fin m → ℝ}
    (hL : ∀ j i, DifferentiableAt ℝ (L.edgeAct j i) (x i)) :
    fderiv ℝ L.eval x v = (Matrix.of fun j i ↦ deriv (L.edgeAct j i) (x i)).mulVec v := by
  rw [(L.hasFDerivAt_eval fun j i ↦ (hL j i).hasDerivAt).fderiv]; rfl

end NeuralNetwork.KANLayer

namespace KolmogorovArnold

/-- Alias for the shared unscaled Kolmogorov–Arnold network layer
`PaperLib.NeuralNetwork.KANLayer`. -/
abbrev KANLayer := PaperLib.NeuralNetwork.KANLayer

/-! ### 2. Multi-Layer KAN Chains and Bundled KAN Networks -/

section KANChain

/-- A nonempty chain of unscaled `KANLayer`s mapping `ℝ^m` to `ℝ^n`, indexed only by endpoint
widths `(m, n)` with value-level `dims` (distinct from the type-level hidden-width-indexed
scaled residual `PaperLib.NeuralNetwork.KANChain : ℕ → ℕ → List ℕ → Type`). -/
inductive KANChain : ℕ → ℕ → Type
  /-- A single-layer KAN consisting of one edge-activated `KANLayer`. -/
  | single {m n : ℕ} (layer : KANLayer m n) : KANChain m n
  /-- Prepending a first layer `head : KANLayer m k` before a chain `tail : KANChain k n`. -/
  | cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) : KANChain m n

namespace KANChain

/-- Depth (number of `KANLayer`s `L ≥ 1`) of a `KANChain`. -/
@[expose] def length : {m n : ℕ} → KANChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n : ℕ} (L : KANLayer m n) : (single L).length = 1 := rfl

@[simp, grind =] lemma length_cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) :
    (cons head tail).length = tail.length + 1 := rfl

lemma one_le_length {m n : ℕ} (c : KANChain m n) : 1 ≤ c.length := by
  cases c with
  | single _ => exact le_rfl
  | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

lemma length_pos {m n : ℕ} (c : KANChain m n) : 0 < c.length := c.one_le_length

/-- Layer width tuple `[n₀, n₁, ..., n_L]` of a `KANChain`. -/
@[expose] def dims : {m n : ℕ} → KANChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =] lemma dims_single {m n : ℕ} (L : KANLayer m n) : (single L).dims = [m, n] := rfl

@[simp, grind =] lemma dims_cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) :
    (cons head tail).dims = m :: tail.dims := rfl

@[simp, grind =] lemma length_dims {m n : ℕ} (c : KANChain m n) :
    c.dims.length = c.length + 1 := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]

lemma dims_ne_nil {m n : ℕ} (c : KANChain m n) : c.dims ≠ [] := by cases c <;> simp

/-- Width `n_k` at level `k` of a `KANChain`, returning `0` when `k > c.length`. -/
@[expose] def dimAt {m n : ℕ} (c : KANChain m n) (k : ℕ) : ℕ := go k c
where
  /-- Recursive helper computing the width at level `k` of a `KANChain`. -/
  go : ℕ → {m n : ℕ} → KANChain m n → ℕ
    | 0, m, _, _ => m
    | k + 1, _, n, single _ => if k = 0 then n else 0
    | k + 1, _, _, cons _ tail => go k tail

lemma dimAt_eq_getD {m n : ℕ} (c : KANChain m n) (k : ℕ) : c.dimAt k = c.dims.getD k 0 := by
  induction c generalizing k with
  | single _ => match k with | 0 | 1 | _ + 2 => rfl
  | cons _ tail ih => cases k with | zero => rfl | succ k' => exact ih k'

@[simp, grind =] lemma dimAt_zero {m n : ℕ} (c : KANChain m n) : c.dimAt 0 = m := rfl

@[simp, grind =] lemma dimAt_single_one {m n : ℕ} (L : KANLayer m n) : (single L).dimAt 1 = n := rfl

@[simp, grind =] lemma dimAt_cons_succ {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n)
    (i : ℕ) : (cons head tail).dimAt (i + 1) = tail.dimAt i := rfl

@[simp, grind =] lemma dimAt_length {m n : ℕ} (c : KANChain m n) : c.dimAt c.length = n := by
  induction c with | single _ => rfl | cons _ _ ih => simpa using ih

/-- Width tuple `c.dims` recovered via `List.ofFn` of `c.dimAt` on `Fin (c.length + 1)`. -/
theorem dims_eq_ofFn_dimAt {m n : ℕ} (c : KANChain m n) :
    c.dims = List.ofFn (fun k : Fin (c.length + 1) ↦ c.dimAt k) := by
  induction c with
  | single _ => simp [List.ofFn_succ]
  | cons _ tail ih => rw [dims_cons, length_cons, List.ofFn_succ]; simp [ih]

/-- Total number of univariate edge functions `∑_{l=0}^{L-1} n_{l+1} * n_l` in a `KANChain`. -/
@[expose] def edgeCount : {m n : ℕ} → KANChain m n → ℕ
  | m, n, single _ => n * m
  | m, _, @cons _ k _ _ tail => k * m + tail.edgeCount

@[simp, grind =] lemma edgeCount_single {m n : ℕ} (L : KANLayer m n) :
    (single L).edgeCount = n * m := rfl

@[simp, grind =] lemma edgeCount_cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n) :
    (cons head tail).edgeCount = k * m + tail.edgeCount := rfl

/-- Total edge count equals `∑ k ∈ Finset.range c.length, c.dimAt (k + 1) * c.dimAt k`. -/
theorem edgeCount_eq_sum_dimAt {m n : ℕ} (c : KANChain m n) :
    c.edgeCount = ∑ k ∈ Finset.range c.length, c.dimAt (k + 1) * c.dimAt k := by
  induction c with
  | single _ => simp
  | cons _ tail ih => rw [edgeCount_cons, length_cons, Finset.sum_range_succ', add_comm]; simp [ih]

/-- Sequential composition `c₁.comp c₂` of compatible KAN chains `c₂ : KANChain m k` followed by
`c₁ : KANChain k n`, concatenating their layer sequences. -/
@[expose] def comp {m k n : ℕ} (c₁ : KANChain k n) : KANChain m k → KANChain m n
  | single L₂ => cons L₂ c₁
  | cons head₂ tail₂ => cons head₂ (c₁.comp tail₂)

@[simp, grind =] lemma comp_single {m k n : ℕ} (c₁ : KANChain k n) (L₂ : KANLayer m k) :
    c₁.comp (single L₂) = cons L₂ c₁ := rfl

@[simp, grind =] lemma comp_cons {m r k n : ℕ} (c₁ : KANChain k n) (head₂ : KANLayer m r)
    (tail₂ : KANChain r k) : c₁.comp (cons head₂ tail₂) = cons head₂ (c₁.comp tail₂) := rfl

@[simp, grind =] lemma length_comp {m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k) :
    (c₁.comp c₂).length = c₂.length + c₁.length := by
  induction c₂ with | single _ => simp [add_comm] | cons _ _ ih => simp [ih, add_right_comm]

@[simp, grind =] lemma edgeCount_comp {m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k) :
    (c₁.comp c₂).edgeCount = c₂.edgeCount + c₁.edgeCount := by
  induction c₂ with | single _ => rfl | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] lemma dims_comp {m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k) :
    (c₁.comp c₂).dims = c₂.dims.dropLast ++ c₁.dims := by
  induction c₂ with
  | single _ => rfl
  | cons _ tail ih =>
    rw [comp_cons, dims_cons, dims_cons, List.dropLast_cons_of_ne_nil tail.dims_ne_nil,
      List.cons_append, ih]

/-- Associativity of sequential `KANChain` composition. -/
theorem comp_assoc {l m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k) (c₃ : KANChain l m) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₃ with | single _ => rfl | cons _ _ ih => simp [ih]

/-! #### Forward Realizations and Nested-Sum Identities -/

/-- Forward realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `KANChain` obtained by composing the
successive layer maps `KANLayer.eval`. -/
@[expose] def realize {m n : ℕ} : KANChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | single L, x => L.eval x
  | cons head tail, x => tail.realize (head.eval x)

@[simp, grind =] lemma realize_single {m n : ℕ} (L : KANLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := rfl

@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : KANLayer m k) (tail : KANChain k n)
    (x : Fin m → ℝ) : (cons head tail).realize x = tail.realize (head.eval x) := rfl

/-- Realization of a composed `KANChain` equals the composition of realizations. -/
@[simp, grind =] theorem realize_comp {m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k)
    (x : Fin m → ℝ) : (c₁.comp c₂).realize x = c₁.realize (c₂.realize x) := by
  induction c₂ with | single _ => rfl | cons _ _ ih => simp [ih]

/-- Forward realization of a `KANChain` between Euclidean spaces `EuclideanSpace ℝ (Fin m)` and
`EuclideanSpace ℝ (Fin n)`. -/
@[expose] def realizeEuclid {m n : ℕ} (c : KANChain m n)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (c.realize x.ofLp)

lemma realizeEuclid_def {m n : ℕ} (c : KANChain m n) (x : EuclideanSpace ℝ (Fin m)) :
    c.realizeEuclid x = WithLp.toLp 2 (c.realize x.ofLp) := rfl

@[simp, grind =] lemma ofLp_realizeEuclid {m n : ℕ} (c : KANChain m n)
    (x : EuclideanSpace ℝ (Fin m)) : (c.realizeEuclid x).ofLp = c.realize x.ofLp := rfl

@[simp, grind =] lemma realizeEuclid_comp {m k n : ℕ} (c₁ : KANChain k n) (c₂ : KANChain m k)
    (x : EuclideanSpace ℝ (Fin m)) :
    (c₁.comp c₂).realizeEuclid x = c₁.realizeEuclid (c₂.realizeEuclid x) := by ext j; simp

/-- Scalar readout `(Fin m → ℝ) → ℝ` of a single-output chain `c : KANChain m 1`. -/
@[expose] def realizeScalar {m : ℕ} (c : KANChain m 1) (x : Fin m → ℝ) : ℝ := c.realize x 0

lemma realizeScalar_def {m : ℕ} (c : KANChain m 1) :
    c.realizeScalar = fun x ↦ c.realize x 0 := rfl

@[grind =] lemma realizeScalar_apply {m : ℕ} (c : KANChain m 1) (x : Fin m → ℝ) :
    c.realizeScalar x = c.realize x 0 := rfl

/-- Two-layer KAN chain constructor `cons inner (single outer)` of shape `[m, h, n]`. -/
@[expose] def twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) : KANChain m n :=
  cons inner (single outer)

lemma twoLayer_def {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) :
    twoLayer inner outer = cons inner (single outer) := rfl

@[simp, grind =] lemma length_twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) :
    (twoLayer inner outer).length = 2 := rfl

@[simp, grind =] lemma dims_twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) :
    (twoLayer inner outer).dims = [m, h, n] := rfl

@[simp, grind =] lemma edgeCount_twoLayer {m h n : ℕ} (inner : KANLayer m h)
    (outer : KANLayer h n) : (twoLayer inner outer).edgeCount = h * m + n * h := rfl

@[simp, grind =] lemma realize_twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n)
    (x : Fin m → ℝ) : (twoLayer inner outer).realize x = outer.eval (inner.eval x) := rfl

/-- Nested-sum formula for a two-layer scalar KAN `twoLayer inner outer : KANChain m 1`,
recovering the classical Kolmogorov–Arnold representation formula when `h = 2 * m + 1`. -/
theorem realizeScalar_twoLayer {m h : ℕ} (inner : KANLayer m h) (outer : KANLayer h 1)
    (x : Fin m → ℝ) :
    (twoLayer inner outer).realizeScalar x =
      ∑ q : Fin h, outer.edgeAct 0 q (∑ p : Fin m, inner.edgeAct q p (x p)) := rfl

/-- Explicit four-layer nested-sum expansion for a scalar KAN chain
`cons L₀ (cons L₁ (cons L₂ (single L₃))) : KANChain n₀ 1` of shape `[n₀, n₁, n₂, n₃, 1]`. -/
theorem realizeScalar_fourLayer {n₀ n₁ n₂ n₃ : ℕ}
    (L₀ : KANLayer n₀ n₁) (L₁ : KANLayer n₁ n₂) (L₂ : KANLayer n₂ n₃) (L₃ : KANLayer n₃ 1)
    (x : Fin n₀ → ℝ) :
    (cons L₀ (cons L₁ (cons L₂ (single L₃)))).realizeScalar x =
      ∑ i₃ : Fin n₃, L₃.edgeAct 0 i₃
        (∑ i₂ : Fin n₂, L₂.edgeAct i₃ i₂
          (∑ i₁ : Fin n₁, L₁.edgeAct i₂ i₁
            (∑ i₀ : Fin n₀, L₀.edgeAct i₁ i₀ (x i₀)))) := rfl

/-! #### Regularity Predicates and Deep Chain Calculus on `KANChain` -/

/-- Predicate asserting that every univariate edge function in a `KANChain` is continuous. -/
@[expose] def AllContinuous : {m n : ℕ} → KANChain m n → Prop
  | _, _, single L => ∀ j i, Continuous (L.edgeAct j i)
  | _, _, cons head tail => (∀ j i, Continuous (head.edgeAct j i)) ∧ tail.AllContinuous

lemma allContinuous_single {m n : ℕ} (L : KANLayer m n) :
    (single L).AllContinuous ↔ ∀ j i, Continuous (L.edgeAct j i) := Iff.rfl

lemma allContinuous_cons {m k n : ℕ} (head : KANLayer m k)
    (tail : KANChain k n) :
    (cons head tail).AllContinuous ↔
      (∀ j i, Continuous (head.edgeAct j i)) ∧ tail.AllContinuous := Iff.rfl

lemma allContinuous_twoLayer {m h n : ℕ} (inner : KANLayer m h)
    (outer : KANLayer h n) :
    (twoLayer inner outer).AllContinuous ↔
      (∀ j i, Continuous (inner.edgeAct j i)) ∧ (∀ j i, Continuous (outer.edgeAct j i)) := Iff.rfl

lemma allContinuous_comp {m k n : ℕ} {c₁ : KANChain k n} (hc₁ : c₁.AllContinuous) :
    ∀ {c₂ : KANChain m k}, c₂.AllContinuous → (c₁.comp c₂).AllContinuous
  | single _, hc₂ => ⟨hc₂, hc₁⟩
  | cons _ _, hc₂ => ⟨hc₂.1, allContinuous_comp hc₁ hc₂.2⟩

/-- If `c.AllContinuous` holds, then `c.realize` is continuous. -/
theorem continuous_realize {m n : ℕ} {c : KANChain m n} (hc : c.AllContinuous) :
    Continuous c.realize := by
  induction c with
  | single L => exact L.continuous_eval hc
  | cons head tail ih => exact (ih hc.2).comp (head.continuous_eval hc.1)

/-- If `c.AllContinuous` holds, then `c.realizeEuclid` is continuous. -/
theorem continuous_realizeEuclid {m n : ℕ} {c : KANChain m n} (hc : c.AllContinuous) :
    Continuous c.realizeEuclid :=
  (PiLp.continuous_toLp 2 _).comp ((c.continuous_realize hc).comp (PiLp.continuous_ofLp 2 _))

/-- If `c.AllContinuous` holds on `c : KANChain m 1`, then `c.realizeScalar` is continuous. -/
theorem continuous_realizeScalar {m : ℕ} {c : KANChain m 1} (hc : c.AllContinuous) :
    Continuous c.realizeScalar :=
  (continuous_apply (0 : Fin 1)).comp (c.continuous_realize hc)

/-- Predicate asserting that every univariate edge function in a `KANChain` is `ContDiff ℝ k`. -/
@[expose] def AllContDiff (k : WithTop ℕ∞) : {m n : ℕ} → KANChain m n → Prop
  | _, _, single L => ∀ j i, ContDiff ℝ k (L.edgeAct j i)
  | _, _, cons head tail => (∀ j i, ContDiff ℝ k (head.edgeAct j i)) ∧ tail.AllContDiff k

lemma allContDiff_single {m n : ℕ} (k : WithTop ℕ∞) (L : KANLayer m n) :
    (single L).AllContDiff k ↔ ∀ j i, ContDiff ℝ k (L.edgeAct j i) := Iff.rfl

lemma allContDiff_cons {m r n : ℕ} (k : WithTop ℕ∞) (head : KANLayer m r)
    (tail : KANChain r n) :
    (cons head tail).AllContDiff k ↔
      (∀ j i, ContDiff ℝ k (head.edgeAct j i)) ∧ tail.AllContDiff k := Iff.rfl

lemma allContDiff_twoLayer {m h n : ℕ} (k : WithTop ℕ∞)
    (inner : KANLayer m h) (outer : KANLayer h n) :
    (twoLayer inner outer).AllContDiff k ↔
      (∀ j i, ContDiff ℝ k (inner.edgeAct j i)) ∧
        (∀ j i, ContDiff ℝ k (outer.edgeAct j i)) := Iff.rfl

lemma allContDiff_comp {m r n : ℕ} {k : WithTop ℕ∞} {c₁ : KANChain r n}
    (hc₁ : c₁.AllContDiff k) : ∀ {c₂ : KANChain m r}, c₂.AllContDiff k → (c₁.comp c₂).AllContDiff k
  | single _, hc₂ => ⟨hc₂, hc₁⟩
  | cons _ _, hc₂ => ⟨hc₂.1, allContDiff_comp hc₁ hc₂.2⟩

/-- If `c.AllContDiff k` holds, then `c.realize` is `ContDiff ℝ k`. -/
theorem contDiff_realize {m n : ℕ} {c : KANChain m n} {k : WithTop ℕ∞}
    (hc : c.AllContDiff k) : ContDiff ℝ k c.realize := by
  induction c with
  | single L => exact L.contDiff_eval hc
  | cons head tail ih => exact (ih hc.2).comp (head.contDiff_eval hc.1)

/-- If `c.AllContDiff k` holds, then `c.realizeEuclid` is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid {m n : ℕ} {c : KANChain m n} {k : WithTop ℕ∞}
    (hc : c.AllContDiff k) : ContDiff ℝ k c.realizeEuclid :=
  (PiLp.contDiff_toLp (p := 2)).comp ((c.contDiff_realize hc).comp (PiLp.contDiff_ofLp (p := 2)))

/-- If `c.AllContDiff k` holds on `c : KANChain m 1`, then `c.realizeScalar` is `ContDiff ℝ k`. -/
theorem contDiff_realizeScalar {m : ℕ} {c : KANChain m 1} {k : WithTop ℕ∞}
    (hc : c.AllContDiff k) : ContDiff ℝ k c.realizeScalar :=
  (contDiff_apply ℝ (fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).comp (c.contDiff_realize hc)

/-- Predicate asserting that every univariate edge function in a `KANChain` is differentiable on
`ℝ`. -/
@[expose] def AllDifferentiable : {m n : ℕ} → KANChain m n → Prop
  | _, _, single L => ∀ j i, Differentiable ℝ (L.edgeAct j i)
  | _, _, cons head tail => (∀ j i, Differentiable ℝ (head.edgeAct j i)) ∧ tail.AllDifferentiable

lemma allDifferentiable_single {m n : ℕ} (L : KANLayer m n) :
    (single L).AllDifferentiable ↔ ∀ j i, Differentiable ℝ (L.edgeAct j i) := Iff.rfl

lemma allDifferentiable_cons {m k n : ℕ} (head : KANLayer m k)
    (tail : KANChain k n) :
    (cons head tail).AllDifferentiable ↔
      (∀ j i, Differentiable ℝ (head.edgeAct j i)) ∧ tail.AllDifferentiable := Iff.rfl

lemma allDifferentiable_twoLayer {m h n : ℕ} (inner : KANLayer m h)
    (outer : KANLayer h n) :
    (twoLayer inner outer).AllDifferentiable ↔
      (∀ j i, Differentiable ℝ (inner.edgeAct j i)) ∧
        (∀ j i, Differentiable ℝ (outer.edgeAct j i)) := Iff.rfl

lemma AllContDiff.allDifferentiable {m n : ℕ} {c : KANChain m n} {k : WithTop ℕ∞}
    (hk : k ≠ 0) (hc : c.AllContDiff k) : c.AllDifferentiable := by
  induction c with
  | single _ => exact fun j i ↦ (hc j i).differentiable hk
  | cons _ _ ih => exact ⟨fun j i ↦ (hc.1 j i).differentiable hk, ih hc.2⟩

/-- If `c.AllDifferentiable` holds, then `c.realize` is Fréchet differentiable everywhere. -/
theorem differentiable_realize {m n : ℕ} {c : KANChain m n} (hc : c.AllDifferentiable) :
    Differentiable ℝ c.realize := by
  induction c with
  | single L => exact L.differentiable_eval hc
  | cons head tail ih => exact (ih hc.2).comp (head.differentiable_eval hc.1)

/-- If `c.AllDifferentiable` holds, then `c.realizeEuclid` is Fréchet differentiable everywhere. -/
theorem differentiable_realizeEuclid {m n : ℕ} {c : KANChain m n} (hc : c.AllDifferentiable) :
    Differentiable ℝ c.realizeEuclid :=
  ((PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 1)).differentiable one_ne_zero).comp
    ((c.differentiable_realize hc).comp
      ((PiLp.contDiff_ofLp (𝕜 := ℝ) (p := 2) (n := 1)).differentiable one_ne_zero))

/-- Layer-prepending Fréchet chain rule on `KANChain`: combining the Jacobian of `head` at `x`
with a Fréchet derivative `D_tail` of `tail.realize` at `head.eval x`. -/
theorem hasFDerivAt_realize_cons {m k n : ℕ} {head : KANLayer m k} {tail : KANChain k n}
    {x : Fin m → ℝ} {d : Fin k → Fin m → ℝ} {D_tail : (Fin k → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hd : ∀ j i, HasDerivAt (head.edgeAct j i) (d j i) (x i))
    (htail : HasFDerivAt tail.realize D_tail (head.eval x)) :
    HasFDerivAt (cons head tail).realize
      (D_tail.comp (LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun j i ↦ d j i))))
      x :=
  htail.comp x (head.hasFDerivAt_eval hd)

end KANChain

/-- Bundled Kolmogorov–Arnold Network storing its input dimension `inDim`, output dimension
`outDim`, and nonempty `KANChain` of edge-activated layers. -/
@[ext]
structure KAN where
  /-- Input dimension `n₀`. -/
  inDim : ℕ
  /-- Output dimension `n_L`. -/
  outDim : ℕ
  /-- Underlying nonempty chain of KAN layers mapping `ℝ^inDim` to `ℝ^outDim`. -/
  chain : KANChain inDim outDim

namespace KAN

/-- Single-layer bundled `KAN` built from `L : KANLayer m n`. -/
@[expose] def single {m n : ℕ} (L : KANLayer m n) : KAN := ⟨m, n, KANChain.single L⟩

/-- Two-layer bundled `KAN` of shape `[m, h, n]`. -/
@[expose] def twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) : KAN :=
  ⟨m, n, KANChain.twoLayer inner outer⟩

/-- Depth (number of `KANLayer`s `L ≥ 1`) of a bundled `KAN`. -/
@[expose] def length (Φ : KAN) : ℕ := Φ.chain.length

/-- Width tuple `[n₀, n₁, ..., n_L]` of a bundled `KAN`. -/
@[expose] def dims (Φ : KAN) : List ℕ := Φ.chain.dims

/-- Width `n_k` at level `k` of a bundled `KAN`. -/
@[expose] def dimAt (Φ : KAN) (k : ℕ) : ℕ := Φ.chain.dimAt k

/-- Total number of univariate edge activations in a bundled `KAN`. -/
@[expose] def edgeCount (Φ : KAN) : ℕ := Φ.chain.edgeCount

/-- Coordinatewise realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a bundled `KAN`. -/
@[expose] def realize (Φ : KAN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ := Φ.chain.realize x

/-- Euclidean realization `EuclideanSpace ℝ (Fin Φ.inDim) → EuclideanSpace ℝ (Fin Φ.outDim)` of a
bundled `KAN`. -/
@[expose] def realizeEuclid (Φ : KAN)
    (x : EuclideanSpace ℝ (Fin Φ.inDim)) : EuclideanSpace ℝ (Fin Φ.outDim) :=
  Φ.chain.realizeEuclid x

@[simp, grind =] lemma length_mk (m n : ℕ) (c : KANChain m n) : (KAN.mk m n c).length = c.length :=
  rfl

@[simp, grind =] lemma dims_mk (m n : ℕ) (c : KANChain m n) : (KAN.mk m n c).dims = c.dims := rfl

@[simp, grind =] lemma dimAt_mk (m n : ℕ) (c : KANChain m n) (k : ℕ) :
    (KAN.mk m n c).dimAt k = c.dimAt k := rfl

@[simp, grind =] lemma edgeCount_mk (m n : ℕ) (c : KANChain m n) :
    (KAN.mk m n c).edgeCount = c.edgeCount := rfl

@[simp, grind =] lemma realize_mk (m n : ℕ) (c : KANChain m n) (x : Fin m → ℝ) :
    (KAN.mk m n c).realize x = c.realize x := rfl

@[simp, grind =] lemma realizeEuclid_mk (m n : ℕ) (c : KANChain m n)
    (x : EuclideanSpace ℝ (Fin m)) : (KAN.mk m n c).realizeEuclid x = c.realizeEuclid x := rfl

@[simp, grind =] lemma dims_twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) :
    (twoLayer inner outer).dims = [m, h, n] := rfl

@[simp, grind =] lemma length_twoLayer {m h n : ℕ} (inner : KANLayer m h) (outer : KANLayer h n) :
    (twoLayer inner outer).length = 2 := rfl

/-- Predicate asserting that all edge activations in `Φ : KAN` are continuous. -/
@[expose] def AllContinuous (Φ : KAN) : Prop := Φ.chain.AllContinuous

/-- Predicate asserting that all edge activations in `Φ : KAN` are `ContDiff ℝ k`. -/
@[expose] def AllContDiff (k : WithTop ℕ∞) (Φ : KAN) : Prop := Φ.chain.AllContDiff k

/-- Predicate asserting that all edge activations in `Φ : KAN` are differentiable on `ℝ`. -/
@[expose] def AllDifferentiable (Φ : KAN) : Prop := Φ.chain.AllDifferentiable

/-- Continuity of `Φ.realize` when all edge activations of `Φ` are continuous. -/
theorem continuous_realize {Φ : KAN} (hΦ : Φ.AllContinuous) : Continuous Φ.realize :=
  Φ.chain.continuous_realize hΦ

/-- Continuity of `Φ.realizeEuclid` when all edge activations of `Φ` are continuous. -/
theorem continuous_realizeEuclid {Φ : KAN} (hΦ : Φ.AllContinuous) : Continuous Φ.realizeEuclid :=
  Φ.chain.continuous_realizeEuclid hΦ

/-- `C^k` smoothness of `Φ.realize` when all edge activations of `Φ` are `ContDiff ℝ k`. -/
theorem contDiff_realize {Φ : KAN} {k : WithTop ℕ∞} (hΦ : Φ.AllContDiff k) :
    ContDiff ℝ k Φ.realize := Φ.chain.contDiff_realize hΦ

/-- `C^k` smoothness of `Φ.realizeEuclid` when all edge activations of `Φ` are `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid {Φ : KAN} {k : WithTop ℕ∞} (hΦ : Φ.AllContDiff k) :
    ContDiff ℝ k Φ.realizeEuclid := Φ.chain.contDiff_realizeEuclid hΦ

/-- Fréchet differentiability of `Φ.realize` when all edge activations of `Φ` are differentiable. -/
theorem differentiable_realize {Φ : KAN} (hΦ : Φ.AllDifferentiable) :
    Differentiable ℝ Φ.realize := Φ.chain.differentiable_realize hΦ

/-- Fréchet differentiability of `Φ.realizeEuclid` when all edge activations of `Φ` are
differentiable. -/
theorem differentiable_realizeEuclid {Φ : KAN} (hΦ : Φ.AllDifferentiable) :
    Differentiable ℝ Φ.realizeEuclid := Φ.chain.differentiable_realizeEuclid hΦ

end KAN

end KANChain

/-! ### 3. B-Spline KAN Layers and Multi-Layer Parametric Basis KAN Architectures -/

section BSplineAndBasisKAN

/-- KAN layer whose univariate edge functions are linear combinations of Cox–de Boor B-splines
`BSpline.basis knots deg b.1` with control coefficients `coeff : Fin n → Fin m → Fin B → ℝ`. -/
@[expose] noncomputable def bsplineKANLayer (knots : ℕ → ℝ) (deg : ℕ) {m n B : ℕ}
    (coeff : Fin n → Fin m → Fin B → ℝ) : KANLayer m n where
  edgeAct j i t := ∑ b : Fin B, coeff j i b * BSpline.basis knots deg b.1 t

lemma bsplineKANLayer_def (knots : ℕ → ℝ) (deg : ℕ) {m n B : ℕ}
    (coeff : Fin n → Fin m → Fin B → ℝ) :
    bsplineKANLayer knots deg coeff =
      ⟨fun j i t ↦ ∑ b : Fin B, coeff j i b * BSpline.basis knots deg b.1 t⟩ := rfl

@[simp, grind =] lemma bsplineKANLayer_edgeAct (knots : ℕ → ℝ) (deg : ℕ) {m n B : ℕ}
    (coeff : Fin n → Fin m → Fin B → ℝ) (j : Fin n) (i : Fin m) (t : ℝ) :
    (bsplineKANLayer knots deg coeff).edgeAct j i t =
      ∑ b : Fin B, coeff j i b * BSpline.basis knots deg b.1 t := rfl

/-- Zero control coefficients yield the zero `KANLayer` in `bsplineKANLayer`. -/
@[simp, grind =] theorem bsplineKANLayer_zero (knots : ℕ → ℝ) (deg m n B : ℕ) :
    bsplineKANLayer knots deg (0 : Fin n → Fin m → Fin B → ℝ) = 0 := by ext j i t; simp

/-- Additivity of `bsplineKANLayer` in the control-coefficient tensor. -/
@[simp, grind =] theorem bsplineKANLayer_add (knots : ℕ → ℝ) (deg : ℕ) {m n B : ℕ}
    (c₁ c₂ : Fin n → Fin m → Fin B → ℝ) :
    bsplineKANLayer knots deg (c₁ + c₂) =
      bsplineKANLayer knots deg c₁ + bsplineKANLayer knots deg c₂ := by
  ext j i t; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `bsplineKANLayer` in the control-coefficient tensor. -/
@[simp, grind =] theorem bsplineKANLayer_smul (knots : ℕ → ℝ) (deg : ℕ) {m n B : ℕ}
    (r : ℝ) (coeff : Fin n → Fin m → Fin B → ℝ) :
    bsplineKANLayer knots deg (r • coeff) = r • bsplineKANLayer knots deg coeff := by
  ext j i t; simp [mul_assoc, Finset.mul_sum]

/-- Partition-of-unity constant reproduction for `bsplineKANLayer` on the half-open knot span
`Set.Ico (knots deg) (knots (nCtrl + 1))`. -/
theorem bsplineKANLayer_const_coeff_eval {knots : ℕ → ℝ} (hk : Monotone knots)
    {deg nCtrl m n : ℕ} (hdeg : deg ≤ nCtrl) (C : Fin n → Fin m → ℝ)
    {x : Fin m → ℝ} (hx : ∀ i, x i ∈ Set.Ico (knots deg) (knots (nCtrl + 1))) (j : Fin n) :
    (bsplineKANLayer knots deg (B := nCtrl + 1) (fun j' i' _ ↦ C j' i')).eval x j =
      ∑ i : Fin m, C j i := by
  rw [NeuralNetwork.KANLayer.eval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bsplineKANLayer_edgeAct, ← Finset.mul_sum,
    BSpline.sum_basis_fin_eq_one hk hdeg (hx i), mul_one]

/-- KAN layer parameterized by right-endpoint clamped Cox–de Boor B-splines
`BSpline.clampedBasis knots deg nCtrl b.1` over `nCtrl + 1` control coefficients per edge. -/
@[expose] noncomputable def bsplineClampedKANLayer (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (coeff : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) : KANLayer m n where
  edgeAct j i t := ∑ b : Fin (nCtrl + 1), coeff j i b * BSpline.clampedBasis knots deg nCtrl b.1 t

lemma bsplineClampedKANLayer_def (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (coeff : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) :
    bsplineClampedKANLayer knots deg nCtrl coeff =
      ⟨fun j i t ↦
        ∑ b : Fin (nCtrl + 1), coeff j i b * BSpline.clampedBasis knots deg nCtrl b.1 t⟩ := rfl

@[simp, grind =] lemma bsplineClampedKANLayer_edgeAct (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (coeff : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) (j : Fin n) (i : Fin m) (t : ℝ) :
    (bsplineClampedKANLayer knots deg nCtrl coeff).edgeAct j i t =
      ∑ b : Fin (nCtrl + 1), coeff j i b * BSpline.clampedBasis knots deg nCtrl b.1 t := rfl

/-- Zero control coefficients yield the zero `KANLayer` in `bsplineClampedKANLayer`. -/
@[simp, grind =] theorem bsplineClampedKANLayer_zero (knots : ℕ → ℝ) (deg nCtrl m n : ℕ) :
    bsplineClampedKANLayer knots deg nCtrl (0 : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) = 0 := by
  ext j i t; simp

/-- Additivity of `bsplineClampedKANLayer` in the control-coefficient tensor. -/
@[simp, grind =] theorem bsplineClampedKANLayer_add (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (c₁ c₂ : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) :
    bsplineClampedKANLayer knots deg nCtrl (c₁ + c₂) =
      bsplineClampedKANLayer knots deg nCtrl c₁ +
        bsplineClampedKANLayer knots deg nCtrl c₂ := by
  ext j i t; simp [add_mul, Finset.sum_add_distrib]

/-- Scalar-multiplication homogeneity of `bsplineClampedKANLayer` in the control-coefficient
tensor. -/
@[simp, grind =] theorem bsplineClampedKANLayer_smul (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (r : ℝ) (coeff : Fin n → Fin m → Fin (nCtrl + 1) → ℝ) :
    bsplineClampedKANLayer knots deg nCtrl (r • coeff) =
      r • bsplineClampedKANLayer knots deg nCtrl coeff := by
  ext j i t; simp [mul_assoc, Finset.mul_sum]

/-- Closed-interval partition-of-unity constant reproduction for `bsplineClampedKANLayer`: when
each edge `(j, i)` has constant control coefficients `b ↦ C j i` and every coordinate `x i` lies in
`Set.Icc (knots deg) (knots (nCtrl + 1))`, edge `(j, i)` evaluates to `C j i` and neuron `j` sums
to `∑ i, C j i`. -/
theorem bsplineClampedKANLayer_const_coeff_eval {knots : ℕ → ℝ} (hk : Monotone knots)
    {deg nCtrl m n : ℕ} (hdeg : deg ≤ nCtrl) (hk_lt : knots deg < knots (nCtrl + 1))
    (C : Fin n → Fin m → ℝ) {x : Fin m → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (knots deg) (knots (nCtrl + 1))) (j : Fin n) :
    (bsplineClampedKANLayer knots deg nCtrl (fun j' i' _ ↦ C j' i')).eval x j =
      ∑ i : Fin m, C j i := by
  rw [NeuralNetwork.KANLayer.eval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bsplineClampedKANLayer_edgeAct, ← Finset.mul_sum,
    BSpline.sum_clampedBasis_fin_eq_one hk hdeg hk_lt (hx i), mul_one]

/-- Specialization of `bsplineClampedKANLayer_const_coeff_eval` to clamped uniform knots
`BSpline.clampedUniformKnot nCtrl deg a b` on the closed box `x i ∈ Set.Icc a b`. -/
theorem bsplineUniformClampedKANLayer_const_coeff_eval {deg nCtrl m n : ℕ} (hdeg : deg ≤ nCtrl)
    {a b : ℝ} (hab : a < b) (C : Fin n → Fin m → ℝ) {x : Fin m → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (j : Fin n) :
    (bsplineClampedKANLayer (BSpline.clampedUniformKnot nCtrl deg a b) deg nCtrl
      (fun j' i' _ ↦ C j' i')).eval x j = ∑ i : Fin m, C j i := by
  rw [NeuralNetwork.KANLayer.eval_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bsplineClampedKANLayer_edgeAct, ← Finset.mul_sum,
    BSpline.sum_clampedBasis_clampedUniformKnot_eq_one hdeg hab (hx i), mul_one]

/-! #### Flattened Multi-Layer Parametric Basis KAN Architectures (`BasisKANArch`) -/

/-- Row-major flattened parameter index `(j, i, b) ↦ (j * m + i) * B + b` in `Fin (n * m * B)`
for a parametric KAN layer with input width `m`, output width `n`, and `B` basis functions. -/
@[expose] def paramLayerIdx {m n B : ℕ} (j : Fin n) (i : Fin m) (b : Fin B) : Fin (n * m * B) :=
  ⟨(j.1 * m + i.1) * B + b.1, by
    have hij : j.1 * m + i.1 + 1 ≤ n * m := by nlinarith [i.2, j.2]
    nlinarith [b.2]⟩

lemma val_paramLayerIdx {m n B : ℕ} (j : Fin n) (i : Fin m) (b : Fin B) :
    (paramLayerIdx j i b).1 = (j.1 * m + i.1) * B + b.1 := rfl

/-- Single KAN layer parameterized by a univariate basis family `basis : Fin B → ℝ → ℝ` and a
flattened Euclidean parameter vector `θ : EuclideanSpace ℝ (Fin (n * m * B))`. -/
@[expose] def paramLayer {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * m * B))) : KANLayer m n where
  edgeAct j i t := ∑ b : Fin B, θ (paramLayerIdx j i b) * basis b t

lemma paramLayer_def {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * m * B))) :
    paramLayer basis θ = ⟨fun j i t ↦ ∑ b : Fin B, θ (paramLayerIdx j i b) * basis b t⟩ := rfl

@[simp, grind =] lemma paramLayer_edgeAct {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * m * B))) (j : Fin n) (i : Fin m) (t : ℝ) :
    (paramLayer basis θ).edgeAct j i t = ∑ b : Fin B, θ (paramLayerIdx j i b) * basis b t := rfl

/-- When `basis b = BSpline.clampedBasis knots deg nCtrl b.1`, `paramLayer` agrees identically with
`bsplineClampedKANLayer` applied to the unflattened coefficient tensor. -/
theorem paramLayer_clampedBasis_eq (knots : ℕ → ℝ) (deg nCtrl : ℕ) {m n : ℕ}
    (θ : EuclideanSpace ℝ (Fin (n * m * (nCtrl + 1)))) :
    paramLayer (fun b : Fin (nCtrl + 1) ↦ BSpline.clampedBasis knots deg nCtrl b.1) θ =
      bsplineClampedKANLayer knots deg nCtrl (fun j i b ↦ θ (paramLayerIdx j i b)) := rfl

/-- Extract the leading `P₁`-parameter block from `θ : EuclideanSpace ℝ (Fin (P₁ + P₂))`. -/
@[expose] def splitParamLeft {P₁ P₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (P₁ + P₂))) : EuclideanSpace ℝ (Fin P₁) :=
  WithLp.toLp 2 (fun p : Fin P₁ ↦ θ (Fin.castAdd P₂ p))

/-- Extract the trailing `P₂`-parameter block from `θ : EuclideanSpace ℝ (Fin (P₁ + P₂))`. -/
@[expose] def splitParamRight {P₁ P₂ : ℕ}
    (θ : EuclideanSpace ℝ (Fin (P₁ + P₂))) : EuclideanSpace ℝ (Fin P₂) :=
  WithLp.toLp 2 (fun p : Fin P₂ ↦ θ (Fin.natAdd P₁ p))

private lemma contDiff_splitParamLeft {P₁ P₂ : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (splitParamLeft (P₁ := P₁) (P₂ := P₂)) :=
  (PiLp.contDiff_toLp (p := 2)).comp <| contDiff_pi.mpr fun p ↦
    (contDiff_apply ℝ (fun _ : Fin (P₁ + P₂) ↦ ℝ) (Fin.castAdd P₂ p)).comp
      (PiLp.contDiff_ofLp (p := 2))

private lemma contDiff_splitParamRight {P₁ P₂ : ℕ} {k : WithTop ℕ∞} :
    ContDiff ℝ k (splitParamRight (P₁ := P₁) (P₂ := P₂)) :=
  (PiLp.contDiff_toLp (p := 2)).comp <| contDiff_pi.mpr fun p ↦
    (contDiff_apply ℝ (fun _ : Fin (P₁ + P₂) ↦ ℝ) (Fin.natAdd P₁ p)).comp
      (PiLp.contDiff_ofLp (p := 2))

/-- Multi-layer parametric univariate-basis KAN architecture mapping `ℝ^m` to `ℝ^n`, where each
layer specifies a finite univariate basis family `basis : Fin B → ℝ → ℝ` on its edges. -/
inductive BasisKANArch : ℕ → ℕ → Type
  /-- Single-layer parametric KAN architecture with basis `basis : Fin B → ℝ → ℝ`. -/
  | single {m n B : ℕ} (basis : Fin B → ℝ → ℝ) : BasisKANArch m n
  /-- Prepending a parametric KAN layer with basis `basis : Fin B → ℝ → ℝ` before `tail`. -/
  | cons {m r n B : ℕ} (basis : Fin B → ℝ → ℝ) (tail : BasisKANArch r n) : BasisKANArch m n

namespace BasisKANArch

/-- Total number of scalar basis coefficients across all layers of a `BasisKANArch`. -/
@[expose] def paramCount : {m n : ℕ} → BasisKANArch m n → ℕ
  | m, n, @single _ _ B _ => n * m * B
  | m, _, @cons _ r _ B _ tail => r * m * B + tail.paramCount

@[simp, grind =] lemma paramCount_single {m n B : ℕ} (basis : Fin B → ℝ → ℝ) :
    (single (m := m) (n := n) basis).paramCount = n * m * B := rfl

@[simp, grind =] lemma paramCount_cons {m r n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (tail : BasisKANArch r n) :
    (cons (m := m) basis tail).paramCount = r * m * B + tail.paramCount := rfl

/-- Depth (number of layers) of a `BasisKANArch`. -/
@[expose] def length : {m n : ℕ} → BasisKANArch m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

@[simp, grind =] lemma length_single {m n B : ℕ} (basis : Fin B → ℝ → ℝ) :
    (single (m := m) (n := n) basis).length = 1 := rfl

@[simp, grind =] lemma length_cons {m r n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (tail : BasisKANArch r n) : (cons (m := m) basis tail).length = tail.length + 1 := rfl

/-- Instantiate a concrete `KANChain m n` from `arch : BasisKANArch m n` and a flattened Euclidean
parameter vector `θ : EuclideanSpace ℝ (Fin arch.paramCount)`. -/
@[expose] def toKANChain : {m n : ℕ} → (arch : BasisKANArch m n) →
    EuclideanSpace ℝ (Fin arch.paramCount) → KANChain m n
  | _, _, single basis, θ => KANChain.single (paramLayer basis θ)
  | _, _, cons basis tail, θ =>
      KANChain.cons (paramLayer basis (splitParamLeft θ)) (tail.toKANChain (splitParamRight θ))

@[simp, grind =] lemma toKANChain_single {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * m * B))) :
    (single (m := m) (n := n) basis).toKANChain θ = KANChain.single (paramLayer basis θ) := rfl

@[simp, grind =] lemma length_toKANChain {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) :
    (arch.toKANChain θ).length = arch.length := by
  induction arch with
  | single _ => rfl
  | cons _ _ ih => simp [toKANChain, ih]

/-- Coordinatewise realization `(Fin n → ℝ)` of `arch : BasisKANArch m n` at parameter `θ` and
spatial input `x : Fin m → ℝ`. -/
@[expose] def realize {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) : Fin n → ℝ :=
  (arch.toKANChain θ).realize x

lemma realize_def {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) :
    arch.realize θ x = (arch.toKANChain θ).realize x := rfl

@[simp, grind =] lemma realize_single {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin (n * m * B))) (x : Fin m → ℝ) :
    (single (m := m) (n := n) basis).realize θ x = (paramLayer basis θ).eval x := rfl

/-- Euclidean-valued realization `EuclideanSpace ℝ (Fin n)` of `arch : BasisKANArch m n` at
parameter vector `θ : EuclideanSpace ℝ (Fin arch.paramCount)` and input `x : Fin m → ℝ`. -/
@[expose] def realizeEuclid {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (arch.realize θ x)

lemma realizeEuclid_def {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) :
    arch.realizeEuclid θ x = WithLp.toLp 2 (arch.realize θ x) := rfl

@[simp, grind =] lemma ofLp_realizeEuclid {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) :
    (arch.realizeEuclid θ x).ofLp = arch.realize θ x := rfl

lemma realizeEuclid_apply {m n : ℕ} (arch : BasisKANArch m n)
    (θ : EuclideanSpace ℝ (Fin arch.paramCount)) (x : Fin m → ℝ) (j : Fin n) :
    arch.realizeEuclid θ x j = arch.realize θ x j := rfl

/-- Zero parameters in a single-layer `BasisKANArch` realize the identically zero function. -/
@[simp, grind =] theorem realizeEuclid_single_zero {m n B : ℕ} (basis : Fin B → ℝ → ℝ)
    (x : Fin m → ℝ) : (single (m := m) (n := n) basis).realizeEuclid 0 x = 0 := by
  ext j; change (paramLayer basis 0).eval x j = 0; simp

/-- Predicate asserting that every univariate basis function in every layer of `arch` is
`ContDiff ℝ k`. -/
@[expose] def AllContDiff (k : WithTop ℕ∞) : {m n : ℕ} → BasisKANArch m n → Prop
  | _, _, single basis => ∀ b, ContDiff ℝ k (basis b)
  | _, _, cons basis tail => (∀ b, ContDiff ℝ k (basis b)) ∧ tail.AllContDiff k

lemma allContDiff_single {m n B : ℕ} (k : WithTop ℕ∞) (basis : Fin B → ℝ → ℝ) :
    (single (m := m) (n := n) basis).AllContDiff k ↔ ∀ b, ContDiff ℝ k (basis b) := Iff.rfl

lemma allContDiff_cons {m r n B : ℕ} (k : WithTop ℕ∞)
    (basis : Fin B → ℝ → ℝ) (tail : BasisKANArch r n) :
    (cons (m := m) basis tail).AllContDiff k ↔
      (∀ b, ContDiff ℝ k (basis b)) ∧ tail.AllContDiff k := Iff.rfl

/-- Predicate asserting that every univariate basis function in every layer of `arch` is
differentiable on `ℝ`. -/
@[expose] def AllDifferentiable : {m n : ℕ} → BasisKANArch m n → Prop
  | _, _, single basis => ∀ b, Differentiable ℝ (basis b)
  | _, _, cons basis tail => (∀ b, Differentiable ℝ (basis b)) ∧ tail.AllDifferentiable

lemma allDifferentiable_single {m n B : ℕ} (basis : Fin B → ℝ → ℝ) :
    (single (m := m) (n := n) basis).AllDifferentiable ↔ ∀ b, Differentiable ℝ (basis b) :=
  Iff.rfl

lemma allDifferentiable_cons {m r n B : ℕ}
    (basis : Fin B → ℝ → ℝ) (tail : BasisKANArch r n) :
    (cons (m := m) basis tail).AllDifferentiable ↔
      (∀ b, Differentiable ℝ (basis b)) ∧ tail.AllDifferentiable := Iff.rfl

lemma AllContDiff.allDifferentiable {m n : ℕ} {arch : BasisKANArch m n} {k : WithTop ℕ∞}
    (hk : k ≠ 0) (h : arch.AllContDiff k) : arch.AllDifferentiable := by
  induction arch with
  | single _ => exact fun b ↦ (h b).differentiable hk
  | cons _ _ ih => exact ⟨fun b ↦ (h.1 b).differentiable hk, ih h.2⟩

private lemma contDiff_paramLayer_uncurry (m n : ℕ) {B : ℕ} {basis : Fin B → ℝ → ℝ}
    {k : WithTop ℕ∞} (hbasis : ∀ b, ContDiff ℝ k (basis b)) :
    ContDiff ℝ k (fun p : EuclideanSpace ℝ (Fin (n * m * B)) × (Fin m → ℝ) ↦
      (paramLayer basis p.1).eval p.2) := by
  refine contDiff_pi.mpr fun j ↦ ?_
  simp only [NeuralNetwork.KANLayer.eval_apply, paramLayer_edgeAct]
  refine ContDiff.sum fun i _ ↦ ContDiff.sum fun b _ ↦
    ((contDiff_apply ℝ (fun _ : Fin (n * m * B) ↦ ℝ) (paramLayerIdx j i b)).comp
      ((PiLp.contDiff_ofLp (p := 2)).comp contDiff_fst)).mul
      ((hbasis b).comp ((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp contDiff_snd))

/-- Joint `C^k` smoothness of `Function.uncurry arch.realize` in `(θ, x)` whenever every basis
function in `arch` is `ContDiff ℝ k`. -/
theorem contDiff_realize_uncurry {m n : ℕ} {arch : BasisKANArch m n} {k : WithTop ℕ∞}
    (harch : arch.AllContDiff k) : ContDiff ℝ k (Function.uncurry arch.realize) := by
  induction arch with
  | @single m₀ n₀ _ _ => exact contDiff_paramLayer_uncurry m₀ n₀ harch
  | @cons m₀ r₀ _ _ basis _ ih =>
    exact (ih harch.2).comp ((contDiff_splitParamRight.comp contDiff_fst).prodMk
      ((contDiff_paramLayer_uncurry m₀ r₀ harch.1).comp
        ((contDiff_splitParamLeft.comp contDiff_fst).prodMk contDiff_snd)))

/-- Joint `C^k` smoothness of `Function.uncurry arch.realizeEuclid` in `(θ, x)` whenever every
basis function in `arch` is `ContDiff ℝ k`. -/
theorem contDiff_realizeEuclid_uncurry {m n : ℕ} {arch : BasisKANArch m n} {k : WithTop ℕ∞}
    (harch : arch.AllContDiff k) : ContDiff ℝ k (Function.uncurry arch.realizeEuclid) :=
  (PiLp.contDiff_toLp (p := 2)).comp (arch.contDiff_realize_uncurry harch)

/-- Smoothness `ContDiff ℝ k` of `θ ↦ arch.realizeEuclid θ x` with respect to parameters `θ` at any
fixed spatial coordinate `x : Fin m → ℝ`. -/
theorem contDiff_realizeEuclid_param {m n : ℕ} {arch : BasisKANArch m n} {k : WithTop ℕ∞}
    (harch : arch.AllContDiff k) (x : Fin m → ℝ) :
    ContDiff ℝ k (fun θ ↦ arch.realizeEuclid θ x) :=
  (arch.contDiff_realizeEuclid_uncurry harch).comp (contDiff_id.prodMk contDiff_const)

private lemma differentiable_paramLayer_uncurry (m n : ℕ) {B : ℕ} {basis : Fin B → ℝ → ℝ}
    (hbasis : ∀ b, Differentiable ℝ (basis b)) :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin (n * m * B)) × (Fin m → ℝ) ↦
      (paramLayer basis p.1).eval p.2) := by
  rw [differentiable_pi]; intro j; simp only [NeuralNetwork.KANLayer.eval_apply, paramLayer_edgeAct]
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun b _ ↦ ?_
  have hθ := ((contDiff_apply ℝ (fun _ : Fin (n * m * B) ↦ ℝ) (paramLayerIdx j i b)).comp
    ((PiLp.contDiff_ofLp (p := 2)).comp
      (contDiff_fst (E := EuclideanSpace ℝ (Fin (n * m * B))) (F := Fin m → ℝ) (n := 1)))
    ).differentiable one_ne_zero
  have hx := (hbasis b).comp (((contDiff_apply ℝ (fun _ : Fin m ↦ ℝ) i).comp
    (contDiff_snd (E := EuclideanSpace ℝ (Fin (n * m * B))) (F := Fin m → ℝ) (n := 1))
    ).differentiable one_ne_zero)
  exact hθ.mul hx

private lemma differentiable_splitParamLeft {P₁ P₂ : ℕ} :
    Differentiable ℝ (splitParamLeft (P₁ := P₁) (P₂ := P₂)) :=
  (contDiff_splitParamLeft (k := 1)).differentiable one_ne_zero

private lemma differentiable_splitParamRight {P₁ P₂ : ℕ} :
    Differentiable ℝ (splitParamRight (P₁ := P₁) (P₂ := P₂)) :=
  (contDiff_splitParamRight (k := 1)).differentiable one_ne_zero

/-- Joint Fréchet differentiability of `Function.uncurry arch.realize` in `(θ, x)` whenever every
basis function in `arch` is differentiable on `ℝ`. -/
theorem differentiable_realize_uncurry {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) : Differentiable ℝ (Function.uncurry arch.realize) := by
  induction arch with
  | @single m₀ n₀ _ _ => exact differentiable_paramLayer_uncurry m₀ n₀ harch
  | @cons m₀ r₀ _ _ basis _ ih =>
    have hhead := differentiable_paramLayer_uncurry m₀ r₀ harch.1
    exact (ih harch.2).comp fun q ↦
      (differentiable_splitParamRight.comp differentiable_fst q).prodMk
        ((hhead.comp fun r ↦
          (differentiable_splitParamLeft.comp differentiable_fst r).prodMk
            (differentiable_snd r)) q)

/-- Joint Fréchet differentiability of `Function.uncurry arch.realizeEuclid` in `(θ, x)` whenever
every basis function in `arch` is differentiable on `ℝ`. -/
theorem differentiable_realizeEuclid_uncurry {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) :
    Differentiable ℝ (Function.uncurry arch.realizeEuclid) :=
  ((PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 1)).differentiable one_ne_zero).comp
    (arch.differentiable_realize_uncurry harch)

/-- Fréchet differentiability of `θ ↦ arch.realizeEuclid θ x` with respect to the flattened
parameter vector `θ` whenever `arch.AllDifferentiable` holds. -/
theorem differentiable_realizeEuclid_param {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) (x : Fin m → ℝ) :
    Differentiable ℝ (fun θ ↦ arch.realizeEuclid θ x) :=
  (arch.differentiable_realizeEuclid_uncurry harch).comp
    fun _ ↦ differentiableAt_id.prodMk (differentiableAt_const x)

/-- Evolutionary parameter chain rule (`HasFDerivAt` form) along a Fréchet-differentiable parameter
curve `θ : ℝ → EuclideanSpace ℝ (Fin arch.paramCount)`. -/
theorem hasFDerivAt_realizeEuclid_paramCurve {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) {θ : ℝ → EuclideanSpace ℝ (Fin arch.paramCount)}
    {Dθ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin arch.paramCount)} {t : ℝ}
    (hθ : HasFDerivAt θ Dθ t) (x : Fin m → ℝ) :
    HasFDerivAt (fun s ↦ arch.realizeEuclid (θ s) x)
      ((fderiv ℝ (fun θ₀ ↦ arch.realizeEuclid θ₀ x) (θ t)).comp Dθ) t :=
  (arch.differentiable_realizeEuclid_param harch x (θ t)).hasFDerivAt.comp t hθ

/-- Evolutionary parameter chain rule (`HasDerivAt` form): along any time-differentiable parameter
curve `t ↦ θ t` with `HasDerivAt θ θ' t`, if `arch.AllDifferentiable` holds, then the time
derivative of `s ↦ arch.realizeEuclid (θ s) x` at `t` equals the parameter Jacobian
`fderiv ℝ (fun θ₀ ↦ arch.realizeEuclid θ₀ x) (θ t)` applied to `θ'`. -/
theorem hasDerivAt_realizeEuclid_paramCurve {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) {θ : ℝ → EuclideanSpace ℝ (Fin arch.paramCount)}
    {θ' : EuclideanSpace ℝ (Fin arch.paramCount)} {t : ℝ}
    (hθ : HasDerivAt θ θ' t) (x : Fin m → ℝ) :
    HasDerivAt (fun s ↦ arch.realizeEuclid (θ s) x)
      ((fderiv ℝ (fun θ₀ ↦ arch.realizeEuclid θ₀ x) (θ t)) θ') t :=
  (arch.differentiable_realizeEuclid_param harch x (θ t)).hasFDerivAt.comp_hasDerivAt t hθ

/-- Evolutionary parameter chain rule (`deriv` form): along a differentiable parameter trajectory
`θ : ℝ → EuclideanSpace ℝ (Fin arch.paramCount)` at time `t`,
`deriv (fun s ↦ arch.realizeEuclid (θ s) x) t = J_θ(θ t) (deriv θ t)`. -/
theorem deriv_realizeEuclid_paramCurve {m n : ℕ} {arch : BasisKANArch m n}
    (harch : arch.AllDifferentiable) {θ : ℝ → EuclideanSpace ℝ (Fin arch.paramCount)} {t : ℝ}
    (hθ : DifferentiableAt ℝ θ t) (x : Fin m → ℝ) :
    deriv (fun s ↦ arch.realizeEuclid (θ s) x) t =
      (fderiv ℝ (fun θ₀ ↦ arch.realizeEuclid θ₀ x) (θ t)) (deriv θ t) :=
  (arch.hasDerivAt_realizeEuclid_paramCurve harch hθ.hasDerivAt x).deriv

end BasisKANArch

/-- Non-vacuity witness for clamped cubic B-spline KAN layers on `[0, 1]²`: using the degree-`3`
clamped uniform knot sequence with `5` basis functions per edge on `[0, 1]`, constant unit
coefficients reproduce `x ↦ (2 : ℝ)` across `[0, 1]²` while at `1 / 4` the leading spline basis
function is strictly positive. -/
private theorem exists_cubic_bspline_kan_witness :
    ∃ (knots : ℕ → ℝ) (L : KANLayer 2 1),
      Monotone knots ∧
      (∀ x : Fin 2 → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → L.eval x 0 = 2) ∧
      0 < BSpline.clampedBasis knots 3 4 0 (1 / 4) := by
  let knots := BSpline.clampedUniformKnot 4 3 0 1
  let L : KANLayer 2 1 := bsplineClampedKANLayer knots 3 4 (fun _ _ _ ↦ 1)
  have hcub := BSpline.exists_cubic_bspline_witness
  refine ⟨knots, L, hcub.1, fun x hx ↦ ?_, hcub.2.2.2.2.2.2.2.2.2⟩
  have heval := bsplineUniformClampedKANLayer_const_coeff_eval (m := 2) (n := 1)
    (by decide : 3 ≤ 4) zero_lt_one (fun _ _ ↦ (1 : ℝ)) hx 0
  simpa [L, knots] using heval

end BSplineAndBasisKAN

/-! ### 4. Canonical Embeddings of Feedforward MLPs into KANs -/

end KolmogorovArnold

namespace NeuralNetwork.KANLayer

/-- Linear KAN layer `x ↦ W *ᵥ x` with univariate edge functions `edgeAct j i t = W j i * t`. -/
@[expose] def ofMatrix {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : KANLayer m n :=
  ⟨fun j i t ↦ W j i * t⟩

lemma ofMatrix_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    ofMatrix W = ⟨fun j i t ↦ W j i * t⟩ := rfl

@[simp, grind =] lemma ofMatrix_edgeAct {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (j : Fin n) (i : Fin m) (t : ℝ) : (ofMatrix W).edgeAct j i t = W j i * t := rfl

/-- Evaluating `KANLayer.ofMatrix W` equals matrix-vector multiplication `W.mulVec x`. -/
@[simp, grind =] theorem eval_ofMatrix {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (x : Fin m → ℝ) :
    (ofMatrix W).eval x = W.mulVec x := by ext j; simp [Matrix.mulVec, dotProduct]

/-- Post-activation linear KAN layer `x ↦ W *ᵥ (multidimAct σ x)` with univariate edge functions
`edgeAct j i t = W j i * σ t`. -/
@[expose] def ofLinearAct {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ → ℝ) : KANLayer m n :=
  ⟨fun j i t ↦ W j i * σ t⟩

lemma ofLinearAct_def {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ → ℝ) :
    ofLinearAct W σ = ⟨fun j i t ↦ W j i * σ t⟩ := rfl

@[simp, grind =] lemma ofLinearAct_edgeAct {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ → ℝ)
    (j : Fin n) (i : Fin m) (t : ℝ) : (ofLinearAct W σ).edgeAct j i t = W j i * σ t := rfl

@[simp, grind =] lemma ofLinearAct_id {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    ofLinearAct W id = ofMatrix W := rfl

/-- Evaluating `KANLayer.ofLinearAct W σ` equals `W.mulVec (NeuralNetwork.multidimAct σ x)`. -/
@[simp, grind =] theorem eval_ofLinearAct {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (ofLinearAct W σ).eval x = W.mulVec (_root_.NeuralNetwork.multidimAct σ x) := by
  ext j; simp [Matrix.mulVec, dotProduct]

/-- Diagonal KAN layer `x ↦ (f j (x j))_j` on `ℝ^d` with
`edgeAct j i t = if j = i then f j t else 0`. Works uniformly for every dimension `d : ℕ`,
including `d = 0`. -/
@[expose] def ofDiag {d : ℕ} (f : Fin d → ℝ → ℝ) : KANLayer d d :=
  ⟨fun j i t ↦ if j = i then f j t else 0⟩

lemma ofDiag_def {d : ℕ} (f : Fin d → ℝ → ℝ) :
    ofDiag f = ⟨fun j i t ↦ if j = i then f j t else 0⟩ := rfl

@[simp, grind =] lemma ofDiag_edgeAct {d : ℕ} (f : Fin d → ℝ → ℝ) (j i : Fin d) (t : ℝ) :
    (ofDiag f).edgeAct j i t = if j = i then f j t else 0 := rfl

/-- Evaluating `KANLayer.ofDiag f` applies `f j` coordinatewise to `x j` for all `d : ℕ`. -/
@[simp, grind =] theorem eval_ofDiag {d : ℕ} (f : Fin d → ℝ → ℝ) (x : Fin d → ℝ) :
    (ofDiag f).eval x = fun j ↦ f j (x j) := by ext j; simp

end NeuralNetwork.KANLayer

namespace KolmogorovArnold

section MLPEmbedding

/-- Nonempty chain of dimension-compatible weight matrices representing a bias-free alternating
linear-nonlinear MLP `(W_{L-1} ∘ σ ∘ W_{L-2} ∘ σ ∘ ⋯ ∘ W_1 ∘ σ ∘ W_0) x`. -/
inductive MatrixChain : ℕ → ℕ → Type
  /-- Single linear readout matrix `W₀ : Matrix (Fin n) (Fin m) ℝ`. -/
  | single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) : MatrixChain m n
  /-- Prepending a weight matrix `head : Matrix (Fin k) (Fin m) ℝ` before `tail`. -/
  | cons {m k n : ℕ} (head : Matrix (Fin k) (Fin m) ℝ) (tail : MatrixChain k n) : MatrixChain m n

namespace MatrixChain

/-- Depth (number of weight matrices) of a `MatrixChain`. -/
@[expose] def length : {m n : ℕ} → MatrixChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1

/-- Width tuple `[n₀, n₁, ..., n_L]` of a `MatrixChain`. -/
@[expose] def dims : {m n : ℕ} → MatrixChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims

@[simp, grind =] lemma length_dims {m n : ℕ} (c : MatrixChain m n) :
    c.dims.length = c.length + 1 := by
  induction c with | single _ => rfl | cons _ _ ih => simp [dims, length, ih]

/-- Forward realization `(W_{L-1} ∘ σ ∘ ⋯ ∘ W_1 ∘ σ ∘ W_0) x` of a `MatrixChain` with scalar
activation `σ : ℝ → ℝ`. -/
@[expose] def realize {m n : ℕ} : MatrixChain m n → (ℝ → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  | single W, _, x => W.mulVec x
  | cons head tail, σ, x =>
      tail.realize σ (_root_.NeuralNetwork.multidimAct σ (head.mulVec x))

@[simp, grind =] lemma realize_single {m n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) (σ : ℝ → ℝ)
    (x : Fin m → ℝ) : (single W).realize σ x = W.mulVec x := rfl

@[simp, grind =] lemma realize_cons {m k n : ℕ} (head : Matrix (Fin k) (Fin m) ℝ)
    (tail : MatrixChain k n) (σ : ℝ → ℝ) (x : Fin m → ℝ) :
    (cons head tail).realize σ x =
      tail.realize σ (_root_.NeuralNetwork.multidimAct σ (head.mulVec x)) := rfl

end MatrixChain

/-- Convert every matrix `W` in a `MatrixChain` to the post-activation layer
`NeuralNetwork.KANLayer.ofLinearAct W σ`. -/
@[expose] def kanOfPostActMatrices {m n : ℕ} (σ : ℝ → ℝ) : MatrixChain m n → KANChain m n
  | MatrixChain.single W => KANChain.single (NeuralNetwork.KANLayer.ofLinearAct W σ)
  | MatrixChain.cons head tail =>
      KANChain.cons (NeuralNetwork.KANLayer.ofLinearAct head σ) (kanOfPostActMatrices σ tail)

private lemma realize_kanOfPostActMatrices {m n : ℕ} (σ : ℝ → ℝ) (c : MatrixChain m n)
    (y : Fin m → ℝ) :
    (kanOfPostActMatrices σ c).realize y =
      c.realize σ (_root_.NeuralNetwork.multidimAct σ y) := by
  induction c with
  | single _ => simp [kanOfPostActMatrices]
  | cons _ _ ih => simp [kanOfPostActMatrices, ih]

private lemma dims_kanOfPostActMatrices {m n : ℕ} (σ : ℝ → ℝ) (c : MatrixChain m n) :
    (kanOfPostActMatrices σ c).dims = c.dims := by
  induction c with
  | single _ => rfl
  | cons _ _ ih => simp [kanOfPostActMatrices, MatrixChain.dims, ih]

/-- Depth- and width-preserving embedding of an alternating linear-nonlinear `MatrixChain` into a
`KANChain` of identical dimension tuple `[n₀, n₁, ..., n_L]`. -/
@[expose] def kanOfAlternatingMLP {m n : ℕ} : MatrixChain m n → (ℝ → ℝ) → KANChain m n
  | MatrixChain.single W, _ => KANChain.single (NeuralNetwork.KANLayer.ofMatrix W)
  | MatrixChain.cons head tail, σ =>
      KANChain.cons (NeuralNetwork.KANLayer.ofMatrix head) (kanOfPostActMatrices σ tail)

@[simp, grind =] lemma dims_kanOfAlternatingMLP {m n : ℕ} (c : MatrixChain m n) (σ : ℝ → ℝ) :
    (kanOfAlternatingMLP c σ).dims = c.dims := by
  cases c with
  | single _ => rfl
  | cons _ _ => simp [kanOfAlternatingMLP, MatrixChain.dims, dims_kanOfPostActMatrices]

@[simp, grind =] lemma length_kanOfAlternatingMLP {m n : ℕ} (c : MatrixChain m n) (σ : ℝ → ℝ) :
    (kanOfAlternatingMLP c σ).length = c.length := by
  have h := congrArg List.length (dims_kanOfAlternatingMLP c σ)
  rw [KANChain.length_dims, MatrixChain.length_dims] at h; exact Nat.succ.inj h

/-- Exact realization preservation for `kanOfAlternatingMLP`: for every `MatrixChain`, scalar
activation `σ : ℝ → ℝ`, and input `x`, `(kanOfAlternatingMLP c σ).realize x = c.realize σ x`. -/
@[simp, grind =] theorem realize_kanOfAlternatingMLP {m n : ℕ} (c : MatrixChain m n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) : (kanOfAlternatingMLP c σ).realize x = c.realize σ x := by
  cases c with
  | single _ => simp [kanOfAlternatingMLP]
  | cons _ _ => simp [kanOfAlternatingMLP, realize_kanOfPostActMatrices]

/-- Exact KAN chain representation of a single `NeuralNetwork.AffineLayer m n` (`x ↦ W x + B`)
via `NeuralNetwork.KANLayer.ofMatrix L.weight` followed by the diagonal shift
`NeuralNetwork.KANLayer.ofDiag (t ↦ t + B j)`. Works uniformly for all `m, n : ℕ`, including
`m = 0` and `n = 0`. -/
@[expose] def kanOfAffineLayer {m n : ℕ} (L : _root_.NeuralNetwork.AffineLayer m n) :
    KANChain m n :=
  KANChain.twoLayer (NeuralNetwork.KANLayer.ofMatrix L.weight)
    (NeuralNetwork.KANLayer.ofDiag fun j t ↦ t + L.bias j)

lemma kanOfAffineLayer_def {m n : ℕ} (L : _root_.NeuralNetwork.AffineLayer m n) :
    kanOfAffineLayer L =
      KANChain.twoLayer (NeuralNetwork.KANLayer.ofMatrix L.weight)
        (NeuralNetwork.KANLayer.ofDiag fun j t ↦ t + L.bias j) := rfl

/-- Exact realization preservation for `kanOfAffineLayer` across all dimensions `m, n : ℕ`. -/
@[simp, grind =] theorem realize_kanOfAffineLayer {m n : ℕ}
    (L : _root_.NeuralNetwork.AffineLayer m n) (x : Fin m → ℝ) :
    (kanOfAffineLayer L).realize x = L.eval x := by
  ext j; simp [kanOfAffineLayer]

/-- Exact embedding of any `NeuralNetwork.ANNChain m n` with activation `a : ℝ → ℝ` into a
`KANChain m n` of depth `2 * c.length`, valid for all `m, n : ℕ` (including `0`). -/
@[expose] def kanOfANNChain {m n : ℕ} : _root_.NeuralNetwork.ANNChain m n → (ℝ → ℝ) → KANChain m n
  | _root_.NeuralNetwork.ANNChain.single L, _ => kanOfAffineLayer L
  | _root_.NeuralNetwork.ANNChain.cons head tail, a =>
      KANChain.cons (NeuralNetwork.KANLayer.ofMatrix head.weight)
        (KANChain.cons (NeuralNetwork.KANLayer.ofDiag fun j t ↦ a (t + head.bias j))
          (kanOfANNChain tail a))

@[simp, grind =] lemma length_kanOfANNChain {m n : ℕ} (c : _root_.NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) : (kanOfANNChain c a).length = 2 * c.length := by
  induction c with | single _ => rfl | cons _ _ ih => simp [kanOfANNChain, ih]; omega

/-- Exact realization preservation for `kanOfANNChain` across all layer dimensions `m, n : ℕ`. -/
@[simp, grind =] theorem realize_kanOfANNChain {m n : ℕ} (c : _root_.NeuralNetwork.ANNChain m n)
    (a : ℝ → ℝ) (x : Fin m → ℝ) : (kanOfANNChain c a).realize x = c.realize a x := by
  induction c with
  | single _ => simp [kanOfANNChain]
  | cons head _ ih =>
    have hdiag : (fun j : Fin _ ↦ a ((head.weight.mulVec x) j + head.bias j)) =
        _root_.NeuralNetwork.multidimAct a (head.eval x) := by ext j; simp
    simp [kanOfANNChain, hdiag, ih]

/-- Bundled `KAN` embedding of an arbitrary feedforward `NeuralNetwork.ANN` with activation
`a : ℝ → ℝ`. -/
@[expose] def kanOfANN (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ) : KAN :=
  ⟨Φ.inDim, Φ.outDim, kanOfANNChain Φ.chain a⟩

lemma kanOfANN_def (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ) :
    kanOfANN Φ a = ⟨Φ.inDim, Φ.outDim, kanOfANNChain Φ.chain a⟩ := rfl

@[simp, grind =] lemma inDim_kanOfANN (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ) :
    (kanOfANN Φ a).inDim = Φ.inDim := rfl

@[simp, grind =] lemma outDim_kanOfANN (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ) :
    (kanOfANN Φ a).outDim = Φ.outDim := rfl

@[simp, grind =] lemma length_kanOfANN (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ) :
    (kanOfANN Φ a).length = 2 * Φ.length := by
  rcases Φ with ⟨m, n, c⟩; exact length_kanOfANNChain c a

/-- Exact realization equivalence `(kanOfANN Φ a).realize x = Φ.realize a x` for every
`Φ : NeuralNetwork.ANN` (including networks with zero-width layers), every activation `a : ℝ → ℝ`,
and every input `x : Fin Φ.inDim → ℝ`. -/
@[simp, grind =] theorem realize_kanOfANN (Φ : _root_.NeuralNetwork.ANN) (a : ℝ → ℝ)
    (x : Fin Φ.inDim → ℝ) : (kanOfANN Φ a).realize x = Φ.realize a x := by
  rcases Φ with ⟨m, n, c⟩; exact realize_kanOfANNChain c a x

/-- Smoothness preservation of `kanOfANN`: if `a : ℝ → ℝ` is `ContDiff ℝ k`, then `kanOfANN Φ a`
satisfies `KAN.AllContDiff k`. -/
theorem allContDiff_kanOfANN (Φ : _root_.NeuralNetwork.ANN) {k : WithTop ℕ∞} {a : ℝ → ℝ}
    (ha : ContDiff ℝ k a) : (kanOfANN Φ a).AllContDiff k := by
  rcases Φ with ⟨m, n, c⟩; change (kanOfANNChain c a).AllContDiff k
  induction c with
  | single L =>
    refine ⟨fun _ _ ↦ contDiff_const.mul contDiff_id, fun j i ↦ ?_⟩
    change ContDiff ℝ k (fun t : ℝ ↦ if j = i then t + L.bias j else 0)
    by_cases hji : j = i <;> simp only [hji, ↓reduceIte]
    · exact contDiff_id.add contDiff_const
    · exact contDiff_const
  | cons head _ ih =>
    refine ⟨fun _ _ ↦ contDiff_const.mul contDiff_id, ⟨fun j i ↦ ?_, ih⟩⟩
    change ContDiff ℝ k (fun t : ℝ ↦ if j = i then a (t + head.bias j) else 0)
    by_cases hji : j = i <;> simp only [hji, ↓reduceIte]
    · exact ha.comp (contDiff_id.add contDiff_const)
    · exact contDiff_const

/-- Strict single-layer expressivity separation: there exists a smooth `KANLayer 2 1`
(`x ↦ x₀² + x₁²`) whose evaluation map differs from `A.eval` for every single
`NeuralNetwork.AffineLayer 2 1`. -/
theorem exists_kanLayer_ne_affineLayer :
    ∃ L : KANLayer 2 1,
      (∀ j i, ContDiff ℝ ⊤ (L.edgeAct j i)) ∧
      ∀ A : _root_.NeuralNetwork.AffineLayer 2 1, L.eval ≠ A.eval := by
  refine ⟨⟨fun _ _ t ↦ t ^ 2⟩, fun _ _ ↦ contDiff_id.pow 2, fun A hEq ↦ ?_⟩
  let ePos : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let eNeg : Fin 2 → ℝ := fun i ↦ if i = 0 then -1 else 0
  have h0 := congrFun (congrFun hEq 0) 0
  have hPos := congrFun (congrFun hEq ePos) 0
  have hNeg := congrFun (congrFun hEq eNeg) 0
  simp only [NeuralNetwork.KANLayer.eval_apply, _root_.NeuralNetwork.AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply, mul_zero, add_zero, zero_add,
    ePos, eNeg, Fin.isValue, ↓reduceIte, mul_one, mul_neg] at h0 hPos hNeg
  norm_num at h0 hPos hNeg; linarith

end MLPEmbedding

/-! ### 5. Bridge to `PaperLib.NeuralNetwork` KAN Carriers -/

section NeuralKANBridge

/-- Hidden-layer width list `[n₁, ..., n_{L-1}]` of a `KANChain m n`. -/
@[expose] def KANChain.hiddenDims : {m n : ℕ} → KANChain m n → List ℕ
  | _, _, .single _ => []
  | _, _, @KANChain.cons _ k _ _ tail => k :: tail.hiddenDims

lemma KANChain.dims_eq_hiddenDims {m n : ℕ} (c : KANChain m n) :
    c.dims = m :: (c.hiddenDims ++ [n]) := by
  induction c with | single _ => rfl | cons _ _ ih => simp [KANChain.hiddenDims, ih]

/-- Embed an unscaled `KANChain m n` into `PaperLib.NeuralNetwork.KANChain m n c.hiddenDims`. -/
@[expose] def KANChain.toNeuralChain : {m n : ℕ} → (c : KANChain m n) →
    NeuralNetwork.KANChain m n c.hiddenDims
  | _, _, .single L => NeuralNetwork.KANChain.single L.toScaledKANLayer
  | _, _, .cons head tail =>
      NeuralNetwork.KANChain.cons head.toScaledKANLayer tail.toNeuralChain

@[simp, grind =] theorem KANChain.eval_toNeuralChain {m n : ℕ} (c : KANChain m n)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) : c.toNeuralChain.eval σ x = c.realize x := by
  induction c with
  | single L => exact L.toScaledKANLayer_eval σ x
  | cons head tail ih =>
    exact (ih (head.toScaledKANLayer.eval σ x)).trans
      (congrArg tail.realize (head.toScaledKANLayer_eval σ x))

@[simp, grind =] theorem KANChain.evalEuclid_toNeuralChain {m n : ℕ} (c : KANChain m n)
    (σ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    c.toNeuralChain.evalEuclid σ x = c.realizeEuclid x := by
  ext j; simp [NeuralNetwork.KANChain.evalEuclid_def, KANChain.realizeEuclid_def]

@[simp, grind =] theorem KANChain.archDims_toNeuralChain {m n : ℕ} (c : KANChain m n) :
    c.toNeuralChain.archDims = c.dims := by
  simp [NeuralNetwork.KANChain.archDims_def, KANChain.dims_eq_hiddenDims]

theorem KANChain.hasContinuous_toNeuralChain_iff {m n : ℕ} (c : KANChain m n) :
    c.toNeuralChain.HasContinuous ↔ c.AllContinuous := by
  induction c with | single _ => exact Iff.rfl | cons _ _ ih => exact Iff.and Iff.rfl ih

theorem KANChain.hasContDiff_toNeuralChain_iff {m n : ℕ} (c : KANChain m n)
    (r : WithTop ℕ∞) : c.toNeuralChain.HasContDiff r ↔ c.AllContDiff r := by
  induction c with | single _ => exact Iff.rfl | cons _ _ ih => exact Iff.and Iff.rfl ih

/-- A two-layer `[n, 2n + 1, 1]` KAN embeds onto
`PaperLib.NeuralNetwork.kanSuperpositionChain`. -/
theorem KANChain.toNeuralChain_twoLayer_kanSuperposition {n : ℕ}
    (inner : Fin (2 * n + 1) → Fin n → ℝ → ℝ) (outer : Fin (2 * n + 1) → ℝ → ℝ) :
    (KANChain.twoLayer ⟨inner⟩ ⟨fun _ h ↦ outer h⟩).toNeuralChain =
      NeuralNetwork.kanSuperpositionChain inner outer := rfl

/-- Forget scaling and residual weights to map any `PaperLib.NeuralNetwork.KANChain` to
`KANChain`. -/
@[expose] def KANChain.ofNeuralChain {m n : ℕ} :
    {hs : List ℕ} → NeuralNetwork.KANChain m n hs → KANChain m n
  | _, .single L => KANChain.single L.toKANLayer
  | _, .cons L rest => KANChain.cons L.toKANLayer (ofNeuralChain rest)

@[simp, grind =] theorem KANChain.ofNeuralChain_toNeuralChain {m n : ℕ} (c : KANChain m n) :
    KANChain.ofNeuralChain c.toNeuralChain = c := by
  induction c with | single _ => rfl | cons _ _ ih => simp [toNeuralChain, ofNeuralChain, ih]

@[simp, grind =] theorem KANChain.hiddenDims_ofNeuralChain {m n : ℕ} {hs : List ℕ}
    (C : NeuralNetwork.KANChain m n hs) : (KANChain.ofNeuralChain C).hiddenDims = hs := by
  induction C with | single _ => rfl | cons _ _ ih => simp [ofNeuralChain, hiddenDims, ih]

@[simp, grind =] theorem KANChain.ofNeuralChain_comp {m k n : ℕ} {hs₁ hs₂ : List ℕ}
    (C₂ : NeuralNetwork.KANChain k n hs₂) (C₁ : NeuralNetwork.KANChain m k hs₁) :
    KANChain.ofNeuralChain (C₂.comp C₁) =
      (KANChain.ofNeuralChain C₂).comp (KANChain.ofNeuralChain C₁) := by
  induction C₁ with | single _ => rfl | cons _ _ ih => simp [ofNeuralChain, ih]

/-- Predicate characterizing unscaled `PaperLib.NeuralNetwork.KANChain`s (`scale = 1`,
`baseWeight = 0`). -/
@[expose] def IsUnscaledNeuralChain :
    {dIn dOut : ℕ} → {hs : List ℕ} → NeuralNetwork.KANChain dIn dOut hs → Prop
  | _, _, _, .single L => L.scale = Matrix.of (fun _ _ ↦ 1) ∧ L.baseWeight = 0
  | _, _, _, .cons L rest =>
      (L.scale = Matrix.of (fun _ _ ↦ 1) ∧ L.baseWeight = 0) ∧ IsUnscaledNeuralChain rest

theorem KANChain.isUnscaled_toNeuralChain {m n : ℕ} (c : KANChain m n) :
    IsUnscaledNeuralChain c.toNeuralChain := by
  induction c with | single _ => exact ⟨rfl, rfl⟩ | cons _ _ ih => exact ⟨⟨rfl, rfl⟩, ih⟩

theorem KANChain.realize_ofNeuralChain_of_isUnscaled {m n : ℕ} {hs : List ℕ}
    {C : NeuralNetwork.KANChain m n hs} (hC : IsUnscaledNeuralChain C)
    (σ : ℝ → ℝ) (x : Fin m → ℝ) : (KANChain.ofNeuralChain C).realize x = C.eval σ x := by
  induction C with
  | single L =>
    simpa [ofNeuralChain] using
      (NeuralNetwork.ScaledKANLayer.eval_eq_toKANLayer_eval σ L hC.1 hC.2 x).symm
  | cons L rest ih =>
    have hL := NeuralNetwork.ScaledKANLayer.eval_eq_toKANLayer_eval σ L hC.1.1 hC.1.2 x
    simpa [ofNeuralChain, hL] using ih hC.2 (L.toKANLayer.eval x)

private lemma neuralCons_heq {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ} (h : hs₁ = hs₂)
    (L : NeuralNetwork.ScaledKANLayer dIn dMid) {r₁ : NeuralNetwork.KANChain dMid dOut hs₁}
    {r₂ : NeuralNetwork.KANChain dMid dOut hs₂} (hr : HEq r₁ r₂) :
    HEq (NeuralNetwork.KANChain.cons L r₁) (NeuralNetwork.KANChain.cons L r₂) := by
  subst h; cases eq_of_heq hr; rfl

private lemma toNeuralChain_ofNeuralChain_heq {m n : ℕ} {hs : List ℕ}
    {C : NeuralNetwork.KANChain m n hs} (hC : IsUnscaledNeuralChain C) :
    HEq (KANChain.ofNeuralChain C).toNeuralChain C := by
  induction C with
  | single L => rcases L with ⟨_, _, _⟩; obtain ⟨rfl, rfl⟩ := hC; rfl
  | cons L rest ih =>
    rcases L with ⟨_, _, _⟩; obtain ⟨⟨rfl, rfl⟩, hrest⟩ := hC
    exact neuralCons_heq (KANChain.hiddenDims_ofNeuralChain rest) _ (ih hrest)

private lemma neuralCastHidden_heq {dIn dOut : ℕ} {hs hs' : List ℕ} (h : hs = hs')
    (C : NeuralNetwork.KANChain dIn dOut hs) : HEq (C.castHidden h) C := by subst h; rfl

theorem KANChain.toNeuralChain_ofNeuralChain_of_isUnscaled {m n : ℕ} {hs : List ℕ}
    {C : NeuralNetwork.KANChain m n hs} (hC : IsUnscaledNeuralChain C) :
    (KANChain.ofNeuralChain C).toNeuralChain.castHidden (KANChain.hiddenDims_ofNeuralChain C) =
      C :=
  eq_of_heq ((neuralCastHidden_heq _ _).trans (toNeuralChain_ofNeuralChain_heq hC))

private lemma neuralSubtype_heq {m n : ℕ} {hs₁ hs₂ : List ℕ} (h : hs₁ = hs₂)
    {C₁ : NeuralNetwork.KANChain m n hs₁} {C₂ : NeuralNetwork.KANChain m n hs₂}
    (hC : HEq C₁ C₂) {p₁ : IsUnscaledNeuralChain C₁} {p₂ : IsUnscaledNeuralChain C₂} :
    HEq (⟨C₁, p₁⟩ : { C : NeuralNetwork.KANChain m n hs₁ // IsUnscaledNeuralChain C })
      (⟨C₂, p₂⟩ : { C : NeuralNetwork.KANChain m n hs₂ // IsUnscaledNeuralChain C }) := by
  subst h; cases eq_of_heq hC; rfl

/-- Bijection between `KANChain m n` and unscaled `PaperLib.NeuralNetwork.KANChain m n hs`
bundles. -/
@[expose] def KANChain.equivUnscaledNeuralChain {m n : ℕ} :
    KANChain m n ≃
      (hs : List ℕ) × { C : NeuralNetwork.KANChain m n hs // IsUnscaledNeuralChain C } where
  toFun c := ⟨c.hiddenDims, ⟨c.toNeuralChain, c.isUnscaled_toNeuralChain⟩⟩
  invFun p := KANChain.ofNeuralChain p.2.1
  left_inv c := KANChain.ofNeuralChain_toNeuralChain c
  right_inv p := by
    rcases p with ⟨hs, ⟨C, hC⟩⟩
    exact Sigma.ext (KANChain.hiddenDims_ofNeuralChain C)
      (neuralSubtype_heq (KANChain.hiddenDims_ofNeuralChain C) (toNeuralChain_ofNeuralChain_heq hC))

/-- Strict expressivity separation: `PaperLib.NeuralNetwork.KANChain` carries scaling/residual
structure forgotten by `KANChain.ofNeuralChain`. -/
theorem exists_neuralKANChain_eval_ne_ofNeuralChain {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    (σ : ℝ → ℝ) :
    ∃ C : NeuralNetwork.KANChain m n [],
      C.eval σ ≠ (KANChain.ofNeuralChain C).realize ∧
        ∃ C₁ C₂ : NeuralNetwork.KANChain m n [],
          C₁ ≠ C₂ ∧ KANChain.ofNeuralChain C₁ = KANChain.ofNeuralChain C₂ := by
  obtain ⟨L, _, _, hne⟩ := NeuralNetwork.not_forall_postSumScale_eq_eval hm hn σ
  let headScale : NeuralNetwork.KANChain m n [] → Matrix (Fin n) (Fin m) ℝ | .single M => M.scale
  refine ⟨.single L, fun hEq ↦ hne ⟨fun _ ↦ 1, fun x ↦ ?_⟩,
    .single 0, .single ⟨0, Matrix.of (fun _ _ ↦ 1), 0⟩, fun h ↦ ?_, rfl⟩
  · ext j; have hx := congrFun (congrFun hEq x).symm j
    dsimp [KANChain.ofNeuralChain] at hx; simpa using hx
  · have h01 : (0 : ℝ) = 1 :=
      congr_fun (congr_fun (congrArg headScale h) ⟨0, hn⟩) ⟨0, by omega⟩
    norm_num at h01

end NeuralKANBridge

end KolmogorovArnold

end PaperLib
