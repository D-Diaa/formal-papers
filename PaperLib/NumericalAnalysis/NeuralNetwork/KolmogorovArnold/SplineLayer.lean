module

public import PaperLib.NumericalAnalysis.Approximation.BSpline
public import PaperLib.NumericalAnalysis.NeuralNetwork.KolmogorovArnold.Basic
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Clamped B-Spline KAN Parameterizations and Piecewise-Linear Kink Expressivity

This module develops the spline-theoretic parameterization, parameter-count algebra, partition of
unity, local-support perturbation invariance, and piecewise-linear kink expressivity of
Kolmogorov–Arnold edge-activation networks (`KANLayer`, `ScaledKANLayer`, `KANChain`), together
with the derivative-continuity rigidity of smooth `Real.tanh`-activated perceptron networks
(`NeuralNetwork.ANN`):

1. **Univariate clamped B-spline edge activations and KAN constructors**:
   `bsplineEdgeAct`, `bsplineEdgeActLinearMap`, `uniformBSplineEdgeAct`,
   `heteroBSplineKANLayer`, `bsplineKANLayer`, `uniformBSplineKANLayer`,
   `bsplineScaledKANLayer`, `uniformBSplineScaledKANLayer`, `BSplineChainParams`,
   `bsplineKANChain`, and `uniformBSplineKANChain`.
2. **Exact parameter-count algebra**:
   `kanHeteroSplineParams`, `kanUniformSplineParams`, `kanScaledLayerParams`, `kanChainParams`,
   `kanArchParams`, `KANChain.uniformParamCount`, uniform reduction, scale/residual decomposition,
   architecture-list bridge `kanArchParams_eq_kanChainParams`, serial composition additivity
   `kanChainParams_append_cons` / `KANChain.uniformParamCount_comp`, monotonicity in `G` and `k`,
   and concrete benchmark evaluations (`1050`, `1750`, `980`) on `[2, 5, 5, 5, 2]`.
3. **Partition-of-unity constant reproduction, `ℓ^∞` stability, and local support**:
   closed-interval partition of unity `sum_clampedBasis_kan_eq_one`, constant reproduction
   `bsplineEdgeAct_const` and `uniformBSplineEdgeAct_const`, maximum-modulus and convex-hull
   bounds `abs_bsplineEdgeAct_le`, `abs_uniformBSplineEdgeAct_le`, `bsplineEdgeAct_mem_Icc`,
   `uniformBSplineEdgeAct_mem_Icc`, and compact local-support invariance of coefficient
   perturbations outside `[knots p₀, knots (p₀ + k + 1)]` (`bsplineEdgeAct_eq_of_eq_off_single`
   and `bsplineEdgeAct_eq_of_eq_off_single_Ico`).
4. **Piecewise-linear (`k = 1`) kink expressivity versus smooth `tanh`-MLP rigidity**:
   explicit two-span clamped knot grid `twoSpanClampedKnots a xInt b`, closed-form hat evaluations
   on `[a, xInt]` and `[xInt, b]`, piecewise-affine kink realization `kinkBSplineEdgeAct` and
   `kinkKANChain` with `ContinuousOn` across `[a, b]`, exact one-sided derivatives `sLeft` and
   `sRight` (`derivJump_kinkBSplineEdgeAct` equal to `sRight - sLeft ≠ 0`), non-differentiability
   at `xInt` when `sLeft ≠ sRight`, and impossibility of exact agreement on `[a, b]` with any
   `Real.tanh`-activated perceptron `NeuralNetwork.ANN`
   (`not_forall_mem_Icc_annScalarRealizeTanh_eq_kink` and `kan_kink_vs_smooth_tanh_ann`).

## Main definitions

* `PaperLib.NeuralNetwork.bsplineEdgeAct`, `PaperLib.NeuralNetwork.bsplineEdgeActLinearMap`,
  `PaperLib.NeuralNetwork.uniformBSplineEdgeAct`, `PaperLib.NeuralNetwork.heteroBSplineKANLayer`,
  `PaperLib.NeuralNetwork.bsplineKANLayer`, `PaperLib.NeuralNetwork.uniformBSplineKANLayer`,
  `PaperLib.NeuralNetwork.bsplineScaledKANLayer`,
  `PaperLib.NeuralNetwork.uniformBSplineScaledKANLayer`,
  `PaperLib.NeuralNetwork.BSplineChainParams`, `PaperLib.NeuralNetwork.BSplineChainParams.comp`,
  `PaperLib.NeuralNetwork.bsplineKANChain`, `PaperLib.NeuralNetwork.uniformBSplineKANChain`
* `PaperLib.NeuralNetwork.kanHeteroSplineParams`, `PaperLib.NeuralNetwork.kanUniformSplineParams`,
  `PaperLib.NeuralNetwork.kanScaledLayerParams`, `PaperLib.NeuralNetwork.kanChainParams`,
  `PaperLib.NeuralNetwork.kanArchParams`, `PaperLib.NeuralNetwork.KANChain.uniformParamCount`
* `PaperLib.NeuralNetwork.twoSpanClampedKnots`, `PaperLib.NeuralNetwork.kinkBSplineCoeff`,
  `PaperLib.NeuralNetwork.kinkBSplineEdgeAct`, `PaperLib.NeuralNetwork.kinkKANChain`,
  `PaperLib.NeuralNetwork.annScalarRealizeTanh`

## Main results

* `PaperLib.NeuralNetwork.kanArchParams_eq_kanChainParams`,
  `PaperLib.NeuralNetwork.kanChainParams_append_cons`,
  `PaperLib.NeuralNetwork.KANChain.uniformParamCount_comp`
* `PaperLib.NeuralNetwork.sum_clampedBasis_kan_eq_one`,
  `PaperLib.NeuralNetwork.bsplineEdgeAct_const`,
  `PaperLib.NeuralNetwork.uniformBSplineEdgeAct_const`,
  `PaperLib.NeuralNetwork.abs_bsplineEdgeAct_le`,
  `PaperLib.NeuralNetwork.abs_uniformBSplineEdgeAct_le`,
  `PaperLib.NeuralNetwork.bsplineEdgeAct_mem_Icc`,
  `PaperLib.NeuralNetwork.uniformBSplineEdgeAct_mem_Icc`,
  `PaperLib.NeuralNetwork.clampedBasis_eq_zero_of_notMem_Icc`,
  `PaperLib.NeuralNetwork.bsplineEdgeAct_congr_of_mem_Icc`,
  `PaperLib.NeuralNetwork.bsplineEdgeAct_eq_of_eq_off_single`,
  `PaperLib.NeuralNetwork.bsplineEdgeAct_eq_of_eq_off_single_Ico`
* `PaperLib.NeuralNetwork.continuousOn_kinkBSplineEdgeAct`,
  `PaperLib.NeuralNetwork.hasDerivWithinAt_kinkBSplineEdgeAct_Iic`,
  `PaperLib.NeuralNetwork.hasDerivWithinAt_kinkBSplineEdgeAct_Ici`,
  `PaperLib.NeuralNetwork.derivJump_kinkBSplineEdgeAct`,
  `PaperLib.NeuralNetwork.not_differentiableAt_kinkBSplineEdgeAct`,
  `PaperLib.NeuralNetwork.differentiable_annScalarRealizeTanh`,
  `PaperLib.NeuralNetwork.continuous_deriv_annScalarRealizeTanh`,
  `PaperLib.NeuralNetwork.derivJump_annScalarRealizeTanh_eq_zero`,
  `PaperLib.NeuralNetwork.not_forall_mem_Icc_annScalarRealizeTanh_eq_kink`,
  `PaperLib.NeuralNetwork.kan_kink_vs_smooth_tanh_ann`

## References

* C. de Boor, *A Practical Guide to Splines*, Springer-Verlag, New York, 1978,
  `doi:10.1007/978-1-4612-6333-3`.
* L. L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press, 2007,
  `doi:10.1017/cbo9780511618994`.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica (1999),
  `doi:10.1017/s0962492900002919`.
* Z. Liu, M. Tegmark, P. Ma, W. Matusik, and Y. Wang, *Kolmogorov–Arnold Networks Meet Science*,
  Physical Review X (2025), `doi:10.1103/4t7t-v19l`.

## Tags

Kolmogorov–Arnold network, KAN, B-spline, Cox–de Boor, partition of unity, local support, kink,
tanh
-/

public section

namespace PaperLib.NeuralNetwork

/-! ### 1. Univariate Clamped B-Spline Edge Activations and KAN Layer/Chain Constructors -/

section BSplineConstructors

/-- Univariate clamped Cox–de Boor B-spline edge activation
`ϕ(x) = ∑ p : Fin (G + k), coeff p * B_{p, k}(x)` of grid size `G` and spline degree `k` over a
knot sequence `knots : ℕ → ℝ`. -/
@[expose] noncomputable def bsplineEdgeAct (knots : ℕ → ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ)
    (x : ℝ) : ℝ :=
  ∑ p : Fin (G + k), coeff p * BSpline.clampedBasis knots k (G + k - 1) p.1 x

lemma bsplineEdgeAct_def (knots : ℕ → ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ) :
    bsplineEdgeAct knots G k coeff =
      fun x ↦ ∑ p : Fin (G + k), coeff p * BSpline.clampedBasis knots k (G + k - 1) p.1 x := rfl

@[grind =] lemma bsplineEdgeAct_apply (knots : ℕ → ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ)
    (x : ℝ) : bsplineEdgeAct knots G k coeff x =
      ∑ p : Fin (G + k), coeff p * BSpline.clampedBasis knots k (G + k - 1) p.1 x := rfl

/-- Vanishing of `bsplineEdgeAct` at zero control coefficients. -/
@[grind =] theorem bsplineEdgeAct_zero (knots : ℕ → ℝ) (G k : ℕ) (x : ℝ) :
    bsplineEdgeAct knots G k 0 x = 0 := by simp [bsplineEdgeAct_apply]

/-- Pointwise additivity of `bsplineEdgeAct` in the spline control coefficients. -/
theorem bsplineEdgeAct_add (knots : ℕ → ℝ) (G k : ℕ) (c₁ c₂ : Fin (G + k) → ℝ) (x : ℝ) :
    bsplineEdgeAct knots G k (c₁ + c₂) x =
      bsplineEdgeAct knots G k c₁ x + bsplineEdgeAct knots G k c₂ x := by
  simp [bsplineEdgeAct_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `bsplineEdgeAct` in the spline control coefficients. -/
theorem bsplineEdgeAct_smul (knots : ℕ → ℝ) (G k : ℕ) (α : ℝ) (c : Fin (G + k) → ℝ) (x : ℝ) :
    bsplineEdgeAct knots G k (α • c) x = α * bsplineEdgeAct knots G k c x := by
  simp [bsplineEdgeAct_apply, mul_assoc, ← Finset.mul_sum]

/-- Pointwise negation of `bsplineEdgeAct` in the spline control coefficients. -/
@[grind =] theorem bsplineEdgeAct_neg (knots : ℕ → ℝ) (G k : ℕ) (c : Fin (G + k) → ℝ)
    (x : ℝ) : bsplineEdgeAct knots G k (-c) x = -bsplineEdgeAct knots G k c x := by
  simp [bsplineEdgeAct_apply]

/-- Pointwise subtraction of `bsplineEdgeAct` in the spline control coefficients. -/
theorem bsplineEdgeAct_sub (knots : ℕ → ℝ) (G k : ℕ) (c₁ c₂ : Fin (G + k) → ℝ) (x : ℝ) :
    bsplineEdgeAct knots G k (c₁ - c₂) x =
      bsplineEdgeAct knots G k c₁ x - bsplineEdgeAct knots G k c₂ x := by
  rw [sub_eq_add_neg, bsplineEdgeAct_add, bsplineEdgeAct_neg, sub_eq_add_neg]

/-- Bundled `ℝ`-linear map `coeff ↦ bsplineEdgeAct knots G k coeff` from control vectors to
real univariate functions. -/
@[expose] noncomputable def bsplineEdgeActLinearMap (knots : ℕ → ℝ) (G k : ℕ) :
    (Fin (G + k) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun coeff := bsplineEdgeAct knots G k coeff
  map_add' c₁ c₂ := funext (bsplineEdgeAct_add knots G k c₁ c₂)
  map_smul' α c := funext (bsplineEdgeAct_smul knots G k α c)

@[simp, grind =] lemma bsplineEdgeActLinearMap_apply (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin (G + k) → ℝ) (x : ℝ) :
    bsplineEdgeActLinearMap knots G k coeff x = bsplineEdgeAct knots G k coeff x := rfl

/-- Univariate clamped B-spline edge activation over the uniform clamped knot grid on `[a, b]`
with `G` knot spans and degree `k`. -/
@[expose] noncomputable def uniformBSplineEdgeAct (a b : ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ)
    (x : ℝ) : ℝ :=
  bsplineEdgeAct (BSpline.clampedUniformKnot (G + k - 1) k a b) G k coeff x

lemma uniformBSplineEdgeAct_def (a b : ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ) :
    uniformBSplineEdgeAct a b G k coeff =
      bsplineEdgeAct (BSpline.clampedUniformKnot (G + k - 1) k a b) G k coeff := rfl

lemma uniformBSplineEdgeAct_apply (a b : ℝ) (G k : ℕ) (coeff : Fin (G + k) → ℝ) (x : ℝ) :
    uniformBSplineEdgeAct a b G k coeff x =
      bsplineEdgeAct (BSpline.clampedUniformKnot (G + k - 1) k a b) G k coeff x := rfl

@[simp, grind =] theorem uniformBSplineEdgeAct_zero (a b : ℝ) (G k : ℕ) (x : ℝ) :
    uniformBSplineEdgeAct a b G k 0 x = 0 :=
  bsplineEdgeAct_zero _ G k x

/-- Additivity of `uniformBSplineEdgeAct` in the spline control coefficients. -/
theorem uniformBSplineEdgeAct_add (a b : ℝ) (G k : ℕ) (c₁ c₂ : Fin (G + k) → ℝ) (x : ℝ) :
    uniformBSplineEdgeAct a b G k (c₁ + c₂) x =
      uniformBSplineEdgeAct a b G k c₁ x + uniformBSplineEdgeAct a b G k c₂ x :=
  bsplineEdgeAct_add _ G k c₁ c₂ x

/-- Scalar homogeneity of `uniformBSplineEdgeAct` in the spline control coefficients. -/
theorem uniformBSplineEdgeAct_smul (a b : ℝ) (G k : ℕ) (α : ℝ) (c : Fin (G + k) → ℝ) (x : ℝ) :
    uniformBSplineEdgeAct a b G k (α • c) x = α * uniformBSplineEdgeAct a b G k c x :=
  bsplineEdgeAct_smul _ G k α c x

/-- Heterogeneous unscaled B-spline `KANLayer` allowing edge-specific knot sequences `knots j i`,
grid sizes `G j i`, and spline degrees `k j i`. -/
@[expose] noncomputable def heteroBSplineKANLayer {nIn nOut : ℕ}
    (knots : Fin nOut → Fin nIn → ℕ → ℝ) (G k : Fin nOut → Fin nIn → ℕ)
    (coeff : (j : Fin nOut) → (i : Fin nIn) → Fin (G j i + k j i) → ℝ) :
    KANLayer nIn nOut where
  edgeAct j i := bsplineEdgeAct (knots j i) (G j i) (k j i) (coeff j i)

@[simp, grind =] lemma heteroBSplineKANLayer_edgeAct {nIn nOut : ℕ}
    (knots : Fin nOut → Fin nIn → ℕ → ℝ) (G k : Fin nOut → Fin nIn → ℕ)
    (coeff : (j : Fin nOut) → (i : Fin nIn) → Fin (G j i + k j i) → ℝ)
    (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (heteroBSplineKANLayer knots G k coeff).edgeAct j i t =
      bsplineEdgeAct (knots j i) (G j i) (k j i) (coeff j i) t := rfl

/-- Unscaled `KANLayer` whose edges share a knot sequence `knots`, grid size `G`, and degree `k`. -/
@[expose] noncomputable def bsplineKANLayer {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ) : KANLayer nIn nOut where
  edgeAct j i := bsplineEdgeAct knots G k (coeff j i)

@[simp, grind =] lemma bsplineKANLayer_edgeAct {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ) (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (bsplineKANLayer knots G k coeff).edgeAct j i t = bsplineEdgeAct knots G k (coeff j i) t := rfl

/-- Unscaled `KANLayer` parameterized on the uniform clamped knot grid on `[a, b]`. -/
@[expose] noncomputable def uniformBSplineKANLayer {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ) : KANLayer nIn nOut where
  edgeAct j i := uniformBSplineEdgeAct a b G k (coeff j i)

@[simp, grind =] lemma uniformBSplineKANLayer_edgeAct {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ) (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (uniformBSplineKANLayer a b G k coeff).edgeAct j i t =
      uniformBSplineEdgeAct a b G k (coeff j i) t := rfl

/-- Scaled residual `ScaledKANLayer` with clamped B-spline edge activations over `knots`. -/
@[expose] noncomputable def bsplineScaledKANLayer {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) : ScaledKANLayer nIn nOut where
  edgeAct j i := bsplineEdgeAct knots G k (coeff j i)
  scale := scale
  baseWeight := baseWeight

@[simp, grind =] lemma bsplineScaledKANLayer_edgeAct {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (bsplineScaledKANLayer knots G k coeff scale baseWeight).edgeAct j i t =
      bsplineEdgeAct knots G k (coeff j i) t := rfl

@[simp, grind =] lemma bsplineScaledKANLayer_scale {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) :
    (bsplineScaledKANLayer knots G k coeff scale baseWeight).scale = scale := rfl

@[simp, grind =] lemma bsplineScaledKANLayer_baseWeight {nIn nOut : ℕ} (knots : ℕ → ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) :
    (bsplineScaledKANLayer knots G k coeff scale baseWeight).baseWeight = baseWeight := rfl

/-- Scaled residual `ScaledKANLayer` parameterized on the uniform clamped knot grid on `[a, b]`. -/
@[expose] noncomputable def uniformBSplineScaledKANLayer {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) : ScaledKANLayer nIn nOut where
  edgeAct j i := uniformBSplineEdgeAct a b G k (coeff j i)
  scale := scale
  baseWeight := baseWeight

@[simp, grind =] lemma uniformBSplineScaledKANLayer_edgeAct {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) (j : Fin nOut) (i : Fin nIn) (t : ℝ) :
    (uniformBSplineScaledKANLayer a b G k coeff scale baseWeight).edgeAct j i t =
      uniformBSplineEdgeAct a b G k (coeff j i) t := rfl

@[simp, grind =] lemma uniformBSplineScaledKANLayer_scale {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) :
    (uniformBSplineScaledKANLayer a b G k coeff scale baseWeight).scale = scale := rfl

@[simp, grind =] lemma uniformBSplineScaledKANLayer_baseWeight {nIn nOut : ℕ} (a b : ℝ) (G k : ℕ)
    (coeff : Fin nOut → Fin nIn → Fin (G + k) → ℝ)
    (scale baseWeight : Matrix (Fin nOut) (Fin nIn) ℝ) :
    (uniformBSplineScaledKANLayer a b G k coeff scale baseWeight).baseWeight = baseWeight := rfl

/-- Dimension-typed multi-layer trainable parameter bundle (spline coefficients, scaling matrices,
and residual base-weight matrices) for a uniform `(G, k)` B-spline `KANChain`. -/
inductive BSplineChainParams (G k : ℕ) : ℕ → ℕ → List ℕ → Type
  /-- Single-layer B-spline parameter tuple on `[dIn, dOut]`. -/
  | single {dIn dOut : ℕ} (coeff : Fin dOut → Fin dIn → Fin (G + k) → ℝ)
      (scale baseWeight : Matrix (Fin dOut) (Fin dIn) ℝ) :
      BSplineChainParams G k dIn dOut []
  /-- Prepending a hidden-layer B-spline parameter tuple before a tail parameter chain. -/
  | cons {dIn dMid dOut : ℕ} {hs : List ℕ} (coeff : Fin dMid → Fin dIn → Fin (G + k) → ℝ)
      (scale baseWeight : Matrix (Fin dMid) (Fin dIn) ℝ)
      (rest : BSplineChainParams G k dMid dOut hs) :
      BSplineChainParams G k dIn dOut (dMid :: hs)

/-- Serial concatenation of compatible `BSplineChainParams` tuples. -/
@[expose] def BSplineChainParams.comp {G k dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (P₂ : BSplineChainParams G k dMid dOut hs₂) :
    BSplineChainParams G k dIn dMid hs₁ → BSplineChainParams G k dIn dOut (hs₁ ++ dMid :: hs₂)
  | .single coeff scale baseWeight => .cons coeff scale baseWeight P₂
  | .cons coeff scale baseWeight rest => .cons coeff scale baseWeight (P₂.comp rest)

/-- Realize a `BSplineChainParams` bundle into a `KANChain` over an arbitrary knot sequence. -/
@[expose] noncomputable def bsplineKANChain {G k dIn dOut : ℕ} {hs : List ℕ} (knots : ℕ → ℝ) :
    BSplineChainParams G k dIn dOut hs → KANChain dIn dOut hs
  | .single coeff scale baseWeight =>
      .single (bsplineScaledKANLayer knots G k coeff scale baseWeight)
  | .cons coeff scale baseWeight rest =>
      .cons (bsplineScaledKANLayer knots G k coeff scale baseWeight) (bsplineKANChain knots rest)

/-- Realize a `BSplineChainParams` bundle into a `KANChain` on the uniform clamped knot grid on
`[a, b]`. -/
@[expose] noncomputable def uniformBSplineKANChain {G k dIn dOut : ℕ} {hs : List ℕ} (a b : ℝ)
    (P : BSplineChainParams G k dIn dOut hs) : KANChain dIn dOut hs :=
  bsplineKANChain (BSpline.clampedUniformKnot (G + k - 1) k a b) P

@[simp, grind =] theorem bsplineKANChain_comp {G k dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (knots : ℕ → ℝ) (P₂ : BSplineChainParams G k dMid dOut hs₂)
    (P₁ : BSplineChainParams G k dIn dMid hs₁) :
    bsplineKANChain knots (P₂.comp P₁) =
      (bsplineKANChain knots P₂).comp (bsplineKANChain knots P₁) := by
  induction P₁ with
  | single _ _ _ => rfl
  | cons _ _ _ _ ih => simp [BSplineChainParams.comp, bsplineKANChain, ih]

@[simp, grind =] theorem uniformBSplineKANChain_comp {G k dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (a b : ℝ) (P₂ : BSplineChainParams G k dMid dOut hs₂)
    (P₁ : BSplineChainParams G k dIn dMid hs₁) :
    uniformBSplineKANChain a b (P₂.comp P₁) =
      (uniformBSplineKANChain a b P₂).comp (uniformBSplineKANChain a b P₁) :=
  bsplineKANChain_comp _ P₂ P₁

end BSplineConstructors

/-! ### 2. Exact Parameter-Count Algebra -/

section ParameterCounts

/-- Heterogeneous B-spline coefficient count `∑ i, ∑ j, (G_{j,i} + k_{j,i})` for a single KAN
layer with input width `nIn` and output width `nOut`. -/
@[expose] def kanHeteroSplineParams {nIn nOut : ℕ} (G k : Fin nOut → Fin nIn → ℕ) : ℕ :=
  ∑ i : Fin nIn, ∑ j : Fin nOut, (G j i + k j i)

lemma kanHeteroSplineParams_def {nIn nOut : ℕ} (G k : Fin nOut → Fin nIn → ℕ) :
    kanHeteroSplineParams G k = ∑ i : Fin nIn, ∑ j : Fin nOut, (G j i + k j i) := rfl

/-- Output-first summation order for `kanHeteroSplineParams`. -/
theorem kanHeteroSplineParams_eq_sum_out_in {nIn nOut : ℕ} (G k : Fin nOut → Fin nIn → ℕ) :
    kanHeteroSplineParams G k = ∑ j : Fin nOut, ∑ i : Fin nIn, (G j i + k j i) :=
  Finset.sum_comm

/-- Uniform spline coefficient count `nIn * nOut * (G + k)` for a single KAN layer. -/
@[expose] def kanUniformSplineParams (nIn nOut G k : ℕ) : ℕ := nIn * nOut * (G + k)

lemma kanUniformSplineParams_def (nIn nOut G k : ℕ) :
    kanUniformSplineParams nIn nOut G k = nIn * nOut * (G + k) := rfl

/-- When all edges share constant grid size `G` and spline degree `k`, `kanHeteroSplineParams`
reduces to `kanUniformSplineParams nIn nOut G k`. -/
@[simp] theorem kanHeteroSplineParams_const (nIn nOut G k : ℕ) :
    kanHeteroSplineParams (nIn := nIn) (nOut := nOut) (fun _ _ ↦ G) (fun _ _ ↦ k) =
      kanUniformSplineParams nIn nOut G k := by
  simp [kanHeteroSplineParams, kanUniformSplineParams, Nat.mul_assoc]

/-- Full trainable parameter count `nIn * nOut * (G + k + 2)` of a uniform scaled residual B-spline
KAN layer (`G + k` spline coefficients plus `1` scale and `1` residual weight per edge). -/
@[expose] def kanScaledLayerParams (nIn nOut G k : ℕ) : ℕ := nIn * nOut * (G + k + 2)

lemma kanScaledLayerParams_def (nIn nOut G k : ℕ) :
    kanScaledLayerParams nIn nOut G k = nIn * nOut * (G + k + 2) := rfl

/-- Decomposition of `kanScaledLayerParams` into spline coefficients, scale factors, and residual
base weights. -/
theorem kanScaledLayerParams_eq_spline_add_scale_add_base (nIn nOut G k : ℕ) :
    kanScaledLayerParams nIn nOut G k =
      kanUniformSplineParams nIn nOut G k + nIn * nOut + nIn * nOut := by
  simp only [kanScaledLayerParams, kanUniformSplineParams]
  ring

/-- Monotonicity of `kanScaledLayerParams` in the grid size `G`. -/
theorem kanScaledLayerParams_mono_grid {nIn nOut G₁ G₂ k : ℕ} (hG : G₁ ≤ G₂) :
    kanScaledLayerParams nIn nOut G₁ k ≤ kanScaledLayerParams nIn nOut G₂ k :=
  Nat.mul_le_mul_left (nIn * nOut) (by omega)

/-- Monotonicity of `kanScaledLayerParams` in the spline degree `k`. -/
theorem kanScaledLayerParams_mono_degree {nIn nOut G k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kanScaledLayerParams nIn nOut G k₁ ≤ kanScaledLayerParams nIn nOut G k₂ :=
  Nat.mul_le_mul_left (nIn * nOut) (by omega)

/-- Total trainable parameter count of a multi-layer uniform `(G, k)` scaled residual KAN chain
over architecture `(dIn, dOut, hs)`. -/
@[expose] def kanChainParams (dIn dOut : ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], G, k => kanScaledLayerParams dIn dOut G k
  | dMid :: rest, G, k => kanScaledLayerParams dIn dMid G k + kanChainParams dMid dOut rest G k

@[simp, grind =] lemma kanChainParams_nil (dIn dOut G k : ℕ) :
    kanChainParams dIn dOut [] G k = kanScaledLayerParams dIn dOut G k := rfl

@[simp, grind =] lemma kanChainParams_cons (dIn dMid dOut : ℕ) (rest : List ℕ) (G k : ℕ) :
    kanChainParams dIn dOut (dMid :: rest) G k =
      kanScaledLayerParams dIn dMid G k + kanChainParams dMid dOut rest G k := rfl

/-- Full width-list form `∑ ℓ, d_ℓ d_{ℓ+1} (G + k + 2)` of the uniform KAN parameter count over
an architecture list `[d_0, d_1, ..., d_L]`. -/
@[expose] def kanArchParams : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | [_], _, _ => 0
  | d₀ :: d₁ :: rest, G, k =>
      kanScaledLayerParams d₀ d₁ G k + kanArchParams (d₁ :: rest) G k

@[simp, grind =] lemma kanArchParams_nil (G k : ℕ) : kanArchParams [] G k = 0 := rfl

@[simp, grind =] lemma kanArchParams_singleton (d G k : ℕ) : kanArchParams [d] G k = 0 := rfl

@[simp, grind =] lemma kanArchParams_cons_cons (d₀ d₁ : ℕ) (rest : List ℕ) (G k : ℕ) :
    kanArchParams (d₀ :: d₁ :: rest) G k =
      kanScaledLayerParams d₀ d₁ G k + kanArchParams (d₁ :: rest) G k := rfl

/-- Exact agreement between the architecture-list parameter count `kanArchParams` on
`dIn :: (hs ++ [dOut])` and the inductive chain parameter count `kanChainParams dIn dOut hs`. -/
@[simp, grind =] theorem kanArchParams_eq_kanChainParams (dIn dOut : ℕ) (hs : List ℕ) (G k : ℕ) :
    kanArchParams (dIn :: (hs ++ [dOut])) G k = kanChainParams dIn dOut hs G k := by
  induction hs generalizing dIn with
  | nil => simp
  | cons dMid rest ih => simp [ih]

/-- Additivity of `kanChainParams` under hidden-width concatenation `hs₁ ++ dMid :: hs₂`. -/
@[simp, grind =] theorem kanChainParams_append_cons (dIn dMid dOut : ℕ) (hs₁ hs₂ : List ℕ)
    (G k : ℕ) :
    kanChainParams dIn dOut (hs₁ ++ dMid :: hs₂) G k =
      kanChainParams dIn dMid hs₁ G k + kanChainParams dMid dOut hs₂ G k := by
  induction hs₁ generalizing dIn with
  | nil => rfl
  | cons d₁ rest ih => simp [ih, Nat.add_assoc]

/-- Uniform `(G, k)` trainable parameter count attached to a typed `KANChain`. -/
@[expose] def KANChain.uniformParamCount {dIn dOut : ℕ} {hs : List ℕ} (_ : KANChain dIn dOut hs)
    (G k : ℕ) : ℕ :=
  kanChainParams dIn dOut hs G k

lemma KANChain.uniformParamCount_def {dIn dOut : ℕ} {hs : List ℕ} (C : KANChain dIn dOut hs)
    (G k : ℕ) : C.uniformParamCount G k = kanChainParams dIn dOut hs G k := rfl

/-- `KANChain.uniformParamCount` agrees with `kanArchParams` applied to `C.archDims`. -/
theorem KANChain.uniformParamCount_eq_kanArchParams {dIn dOut : ℕ} {hs : List ℕ}
    (C : KANChain dIn dOut hs) (G k : ℕ) :
    C.uniformParamCount G k = kanArchParams C.archDims G k := by
  rw [KANChain.archDims_def, kanArchParams_eq_kanChainParams, KANChain.uniformParamCount_def]

/-- Exact additivity of `KANChain.uniformParamCount` under serial chain composition `C₂.comp C₁`. -/
@[simp, grind =] theorem KANChain.uniformParamCount_comp {dIn dMid dOut : ℕ} {hs₁ hs₂ : List ℕ}
    (C₂ : KANChain dMid dOut hs₂) (C₁ : KANChain dIn dMid hs₁) (G k : ℕ) :
    (C₂.comp C₁).uniformParamCount G k =
      C₁.uniformParamCount G k + C₂.uniformParamCount G k :=
  kanChainParams_append_cons dIn dMid dOut hs₁ hs₂ G k

/-- Monotonicity of `kanChainParams` in the grid size `G`. -/
theorem kanChainParams_mono_grid (dIn dOut : ℕ) (hs : List ℕ) {G₁ G₂ : ℕ} (hG : G₁ ≤ G₂)
    (k : ℕ) : kanChainParams dIn dOut hs G₁ k ≤ kanChainParams dIn dOut hs G₂ k := by
  induction hs generalizing dIn with
  | nil => exact kanScaledLayerParams_mono_grid hG
  | cons dMid rest ih => exact Nat.add_le_add (kanScaledLayerParams_mono_grid hG) (ih dMid)

/-- Monotonicity of `kanChainParams` in the spline degree `k`. -/
theorem kanChainParams_mono_degree (dIn dOut : ℕ) (hs : List ℕ) (G : ℕ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : kanChainParams dIn dOut hs G k₁ ≤ kanChainParams dIn dOut hs G k₂ := by
  induction hs generalizing dIn with
  | nil => exact kanScaledLayerParams_mono_degree hk
  | cons dMid rest ih => exact Nat.add_le_add (kanScaledLayerParams_mono_degree hk) (ih dMid)

/-- Benchmark parameter count on architecture `[2, 5, 5, 5, 2]` with `G = 10` and `k = 3`:
`70 * (10 + 3 + 2) = 1050`. -/
theorem kanChainParams_two_five_ten_three :
    kanChainParams 2 2 [5, 5, 5] 10 3 = 1050 := rfl

/-- Benchmark parameter count on architecture `[2, 5, 5, 5, 2]` with `G = 20` and `k = 3`:
`70 * (20 + 3 + 2) = 1750`. -/
theorem kanChainParams_two_five_twenty_three :
    kanChainParams 2 2 [5, 5, 5] 20 3 = 1750 := rfl

/-- Benchmark parameter count on architecture `[2, 5, 5, 5, 2]` with `G = 10` and `k = 2`:
`70 * (10 + 2 + 2) = 980`. -/
theorem kanChainParams_two_five_ten_two :
    kanChainParams 2 2 [5, 5, 5] 10 2 = 980 := rfl

end ParameterCounts

/-! ### 3. Partition-of-Unity Constant Reproduction, `ℓ^∞` Stability, and Local Support -/

section PartitionAndLocality

/-- Closed-interval partition of unity for the `G + k` clamped B-spline basis functions of grid
size `G ≥ 1` and degree `k` on `[knots k, knots (G + k)]`. -/
theorem sum_clampedBasis_kan_eq_one {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) (hk_lt : knots k < knots (G + k)) {x : ℝ}
    (hx : x ∈ Set.Icc (knots k) (knots (G + k))) :
    ∑ p : Fin (G + k), BSpline.clampedBasis knots k (G + k - 1) p.1 x = 1 := by
  have hGk : G + k = (G + k - 1) + 1 := by omega
  have hcast :
      (∑ p : Fin (G + k), BSpline.clampedBasis knots k (G + k - 1) p.1 x) =
        ∑ i : Fin ((G + k - 1) + 1), BSpline.clampedBasis knots k (G + k - 1) i.1 x :=
    Equiv.sum_comp (finCongr hGk)
      (fun i : Fin ((G + k - 1) + 1) ↦ BSpline.clampedBasis knots k (G + k - 1) i.1 x)
  rw [hcast]
  exact BSpline.sum_clampedBasis_fin_eq_one hk (by omega)
    (by simpa [← hGk] using hk_lt) (by simpa [← hGk] using hx)

/-- Exact constant reproduction for `bsplineEdgeAct` on `[knots k, knots (G + k)]`. -/
theorem bsplineEdgeAct_const {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ} (hG : 1 ≤ G)
    (hk_lt : knots k < knots (G + k)) (c : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (knots k) (knots (G + k))) :
    bsplineEdgeAct knots G k (fun _ ↦ c) x = c := by
  rw [bsplineEdgeAct_apply, ← Finset.mul_sum, sum_clampedBasis_kan_eq_one hk hG hk_lt hx, mul_one]

/-- Exact constant reproduction for `uniformBSplineEdgeAct` on `Set.Icc a b` when `1 ≤ G` and
`a < b`. -/
theorem uniformBSplineEdgeAct_const {a b : ℝ} (hab : a < b) {G k : ℕ} (hG : 1 ≤ G) (c : ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    uniformBSplineEdgeAct a b G k (fun _ ↦ c) x = c := by
  let u := BSpline.clampedUniformKnot (G + k - 1) k a b
  have hu_mono : Monotone u := BSpline.monotone_clampedUniformKnot (G + k - 1) k hab.le
  have huk : u k = a := BSpline.clampedUniformKnot_of_le (G + k - 1) k a b le_rfl
  have huGk : u (G + k) = b :=
    BSpline.clampedUniformKnot_of_ge (by omega : k ≤ G + k - 1) a b (by omega)
  exact bsplineEdgeAct_const hu_mono hG (by rwa [huk, huGk]) c (by rwa [huk, huGk])

/-- Layer-level constant reproduction: when edge `(j, i)` uses constant control vector `C j i`
on `[a, b]^nIn`, `uniformBSplineKANLayer` evaluates to row sums `∑ i, C j i`. -/
theorem uniformBSplineKANLayer_eval_const {nIn nOut : ℕ} {a b : ℝ} (hab : a < b) {G k : ℕ}
    (hG : 1 ≤ G) (C : Fin nOut → Fin nIn → ℝ) {x : Fin nIn → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc a b) (j : Fin nOut) :
    (uniformBSplineKANLayer a b G k (fun j i _ ↦ C j i)).eval x j = ∑ i, C j i := by
  simp only [KANLayer.eval_apply, uniformBSplineKANLayer_edgeAct]
  exact Finset.sum_congr rfl fun i _ ↦ uniformBSplineEdgeAct_const hab hG (C j i) (hx i)

/-- Convex-combination interval bound `m ≤ bsplineEdgeAct ≤ M` on `[knots k, knots (G + k)]`. -/
theorem bsplineEdgeAct_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ} (hG : 1 ≤ G)
    (hk_lt : knots k < knots (G + k)) {coeff : Fin (G + k) → ℝ} {m M : ℝ}
    (hm : ∀ p, m ≤ coeff p) (hM : ∀ p, coeff p ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc (knots k) (knots (G + k))) :
    bsplineEdgeAct knots G k coeff x ∈ Set.Icc m M := by
  have hpart := sum_clampedBasis_kan_eq_one hk hG hk_lt hx
  refine ⟨?_, ?_⟩
  · calc
      m = m * ∑ p : Fin (G + k), BSpline.clampedBasis knots k (G + k - 1) p.1 x := by
            rw [hpart, mul_one]
      _ = ∑ p : Fin (G + k), m * BSpline.clampedBasis knots k (G + k - 1) p.1 x :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ p : Fin (G + k), coeff p * BSpline.clampedBasis knots k (G + k - 1) p.1 x :=
            Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_right (hm p) (BSpline.clampedBasis_nonneg hk k (G + k - 1) p.1 x)
  · calc
      ∑ p : Fin (G + k), coeff p * BSpline.clampedBasis knots k (G + k - 1) p.1 x
          ≤ ∑ p : Fin (G + k), M * BSpline.clampedBasis knots k (G + k - 1) p.1 x :=
            Finset.sum_le_sum fun p _ ↦
              mul_le_mul_of_nonneg_right (hM p) (BSpline.clampedBasis_nonneg hk k (G + k - 1) p.1 x)
      _ = M * ∑ p : Fin (G + k), BSpline.clampedBasis knots k (G + k - 1) p.1 x :=
            (Finset.mul_sum _ _ _).symm
      _ = M := by rw [hpart, mul_one]

/-- Convex-combination interval bound `m ≤ uniformBSplineEdgeAct ≤ M` on `Set.Icc a b`. -/
theorem uniformBSplineEdgeAct_mem_Icc {a b : ℝ} (hab : a < b) {G k : ℕ} (hG : 1 ≤ G)
    {coeff : Fin (G + k) → ℝ} {m M : ℝ} (hm : ∀ p, m ≤ coeff p) (hM : ∀ p, coeff p ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    uniformBSplineEdgeAct a b G k coeff x ∈ Set.Icc m M := by
  let u := BSpline.clampedUniformKnot (G + k - 1) k a b
  have hu_mono : Monotone u := BSpline.monotone_clampedUniformKnot (G + k - 1) k hab.le
  have huk : u k = a := BSpline.clampedUniformKnot_of_le (G + k - 1) k a b le_rfl
  have huGk : u (G + k) = b :=
    BSpline.clampedUniformKnot_of_ge (by omega : k ≤ G + k - 1) a b (by omega)
  exact bsplineEdgeAct_mem_Icc hu_mono hG (by rwa [huk, huGk]) hm hM (by rwa [huk, huGk])

/-- Maximum-modulus (`ℓ^∞`) stability bound `|bsplineEdgeAct knots G k coeff x| ≤ M` on
`[knots k, knots (G + k)]` whenever `∀ p, |coeff p| ≤ M`. -/
theorem abs_bsplineEdgeAct_le {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ} (hG : 1 ≤ G)
    (hk_lt : knots k < knots (G + k)) {coeff : Fin (G + k) → ℝ} {M : ℝ}
    (hM : ∀ p, |coeff p| ≤ M) {x : ℝ} (hx : x ∈ Set.Icc (knots k) (knots (G + k))) :
    |bsplineEdgeAct knots G k coeff x| ≤ M := by
  have hmem := bsplineEdgeAct_mem_Icc hk hG hk_lt (fun p ↦ (abs_le.mp (hM p)).1)
    (fun p ↦ (abs_le.mp (hM p)).2) hx
  exact abs_le.mpr hmem

/-- Maximum-modulus (`ℓ^∞`) stability bound `|uniformBSplineEdgeAct a b G k coeff x| ≤ M` on
`Set.Icc a b` whenever `1 ≤ G`, `a < b`, and `∀ p, |coeff p| ≤ M`. -/
theorem abs_uniformBSplineEdgeAct_le {a b : ℝ} (hab : a < b) {G k : ℕ} (hG : 1 ≤ G)
    {coeff : Fin (G + k) → ℝ} {M : ℝ} (hM : ∀ p, |coeff p| ≤ M) {x : ℝ}
    (hx : x ∈ Set.Icc a b) :
    |uniformBSplineEdgeAct a b G k coeff x| ≤ M :=
  abs_le.mpr (uniformBSplineEdgeAct_mem_Icc hab hG
    (fun p ↦ (abs_le.mp (hM p)).1) (fun p ↦ (abs_le.mp (hM p)).2) hx)

/-- Compact closed-support vanishing of `BSpline.clampedBasis`: for `Monotone knots`, `1 ≤ G`,
and `p : Fin (G + k)`, `BSpline.clampedBasis knots k (G + k - 1) p.1 x = 0` outside
`Set.Icc (knots p.1) (knots (p.1 + k + 1))`. -/
theorem clampedBasis_eq_zero_of_notMem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) (p : Fin (G + k)) {x : ℝ}
    (hx : x ∉ Set.Icc (knots p.1) (knots (p.1 + k + 1))) :
    BSpline.clampedBasis knots k (G + k - 1) p.1 x = 0 := by
  have hGk : (G + k - 1) + 1 = G + k := by omega
  rw [BSpline.clampedBasis_def, hGk]
  split_ifs with hend hp
  · exfalso
    apply hx
    rw [hend.1]
    exact ⟨hk (by omega), hk (by omega)⟩
  · rfl
  · exact BSpline.basis_eq_zero_of_notMem hk (fun hmem ↦ hx ⟨hmem.1, hmem.2.le⟩)

/-- Local-support congruence on closed knot spans: `bsplineEdgeAct` at `x` depends only on those
coefficients `coeff p` whose support `Set.Icc (knots p.1) (knots (p.1 + k + 1))` contains `x`. -/
theorem bsplineEdgeAct_congr_of_mem_Icc {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) {c₁ c₂ : Fin (G + k) → ℝ} {x : ℝ}
    (hc : ∀ p : Fin (G + k), x ∈ Set.Icc (knots p.1) (knots (p.1 + k + 1)) → c₁ p = c₂ p) :
    bsplineEdgeAct knots G k c₁ x = bsplineEdgeAct knots G k c₂ x := by
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hmem : x ∈ Set.Icc (knots p.1) (knots (p.1 + k + 1))
  · rw [hc p hmem]
  · rw [clampedBasis_eq_zero_of_notMem_Icc hk hG p hmem, mul_zero, mul_zero]

/-- Half-open local-support congruence away from the clamped right endpoint `knots (G + k)`. -/
theorem bsplineEdgeAct_congr_of_mem_Ico {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) {c₁ c₂ : Fin (G + k) → ℝ} {x : ℝ} (hx_ne : x ≠ knots (G + k))
    (hc : ∀ p : Fin (G + k), x ∈ Set.Ico (knots p.1) (knots (p.1 + k + 1)) → c₁ p = c₂ p) :
    bsplineEdgeAct knots G k c₁ x = bsplineEdgeAct knots G k c₂ x := by
  have hGk : (G + k - 1) + 1 = G + k := by omega
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hcb : BSpline.clampedBasis knots k (G + k - 1) p.1 x = BSpline.basis knots k p.1 x :=
    BSpline.clampedBasis_eq_basis_of_ne knots k (G + k - 1) p.1 (by rwa [hGk])
  rw [hcb]
  by_cases hmem : x ∈ Set.Ico (knots p.1) (knots (p.1 + k + 1))
  · rw [hc p hmem]
  · rw [BSpline.basis_eq_zero_of_notMem hk hmem, mul_zero, mul_zero]

/-- Single-coefficient local-support invariance: modifying a single control coefficient at `p₀`
leaves `bsplineEdgeAct` unchanged at every `x` with `x < knots p₀.1 ∨ knots (p₀.1 + k + 1) < x`. -/
theorem bsplineEdgeAct_eq_of_eq_off_single {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) {c₁ c₂ : Fin (G + k) → ℝ} (p₀ : Fin (G + k))
    (hc : ∀ p, p ≠ p₀ → c₁ p = c₂ p) {x : ℝ}
    (hx : x < knots p₀.1 ∨ knots (p₀.1 + k + 1) < x) :
    bsplineEdgeAct knots G k c₁ x = bsplineEdgeAct knots G k c₂ x := by
  refine bsplineEdgeAct_congr_of_mem_Icc hk hG fun p hp ↦ ?_
  by_cases hp₀ : p = p₀
  · subst hp₀
    rcases hx with hlt | hgt
    · linarith [hp.1]
    · linarith [hp.2]
  · exact hc p hp₀

/-- Half-open single-coefficient local-support invariance away from `knots (G + k)`. -/
theorem bsplineEdgeAct_eq_of_eq_off_single_Ico {knots : ℕ → ℝ} (hk : Monotone knots) {G k : ℕ}
    (hG : 1 ≤ G) {c₁ c₂ : Fin (G + k) → ℝ} (p₀ : Fin (G + k))
    (hc : ∀ p, p ≠ p₀ → c₁ p = c₂ p) {x : ℝ} (hx_ne : x ≠ knots (G + k))
    (hx : x ∉ Set.Ico (knots p₀.1) (knots (p₀.1 + k + 1))) :
    bsplineEdgeAct knots G k c₁ x = bsplineEdgeAct knots G k c₂ x :=
  bsplineEdgeAct_congr_of_mem_Ico hk hG hx_ne fun p hp ↦
    if hp₀ : p = p₀ then False.elim (hx (hp₀ ▸ hp)) else hc p hp₀

end PartitionAndLocality

/-! ### 4. Piecewise-Linear Kink Expressivity Versus Smooth `tanh`-MLP Rigidity -/

section KinkVsSmoothMLP

/-- Two-span (`G = 2`), degree-`1` (`k = 1`) clamped knot sequence `[a, a, xInt, b, b, ...]` on
`[a, b]` with interior breakpoint `xInt`. -/
@[expose] def twoSpanClampedKnots (a xInt b : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => a
  | 2 => xInt
  | _ + 3 => b

@[simp, grind =] lemma twoSpanClampedKnots_zero (a xInt b : ℝ) :
    twoSpanClampedKnots a xInt b 0 = a := rfl

@[simp, grind =] lemma twoSpanClampedKnots_one (a xInt b : ℝ) :
    twoSpanClampedKnots a xInt b 1 = a := rfl

@[simp, grind =] lemma twoSpanClampedKnots_two (a xInt b : ℝ) :
    twoSpanClampedKnots a xInt b 2 = xInt := rfl

@[simp, grind =] lemma twoSpanClampedKnots_add_three (a xInt b : ℝ) (j : ℕ) :
    twoSpanClampedKnots a xInt b (j + 3) = b := rfl

/-- Monotonicity of `twoSpanClampedKnots a xInt b` when `a ≤ xInt ≤ b`. -/
theorem monotone_twoSpanClampedKnots {a xInt b : ℝ} (ha : a ≤ xInt) (hb : xInt ≤ b) :
    Monotone (twoSpanClampedKnots a xInt b) := by
  intro i j hij
  match i, j with
  | 0, 0 | 0, 1 | 1, 1 | 2, 2 | _ + 3, _ + 3 => exact le_rfl
  | 0, 2 | 1, 2 => exact ha
  | 0, _ + 3 | 1, _ + 3 => exact ha.trans hb
  | 2, _ + 3 => exact hb
  | _ + 1, 0 | _ + 2, 1 | _ + 3, 2 => omega

/-- First clamped hat basis function `B_{0,1}` on `[a, xInt]` equals `(xInt - x) / (xInt - a)`. -/
theorem clampedBasis_twoSpan_zero_of_mem_Icc_left {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc a xInt) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 0 x = (xInt - x) / (xInt - a) := by
  let t := twoSpanClampedKnots a xInt b
  have hx_lt_b : x < t 3 := hx.2.trans_lt hb
  rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 0 hx_lt_b, BSpline.basis_succ_apply,
    BSpline.basis_zero_apply, BSpline.basis_zero_apply]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · simp [t]
  · have hne : xInt ≠ a := ha.ne'
    simp [t, hx.1, hx_lt, hne]

/-- Middle clamped hat basis function `B_{1,1}` on `[a, xInt]` equals `(x - a) / (xInt - a)`. -/
theorem clampedBasis_twoSpan_one_of_mem_Icc_left {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc a xInt) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 1 x = (x - a) / (xInt - a) := by
  let t := twoSpanClampedKnots a xInt b
  have hx_lt_b : x < t 3 := hx.2.trans_lt hb
  rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 1 hx_lt_b, BSpline.basis_succ_apply,
    BSpline.basis_zero_apply, BSpline.basis_zero_apply]
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    have hne₁ : xInt - a ≠ 0 := sub_ne_zero.mpr ha.ne'
    have hne₂ : b - xInt ≠ 0 := sub_ne_zero.mpr hb.ne'
    simp [t, hb, hb.ne', div_self hne₁, div_self hne₂]
  · have hne : xInt ≠ a := ha.ne'
    have hnot : ¬ xInt ≤ x := not_le.mpr hx_lt
    simp [t, hx.1, hx_lt, hne, hnot]

/-- Third clamped hat basis function `B_{2,1}` vanishes on `[a, xInt]`. -/
theorem clampedBasis_twoSpan_two_of_mem_Icc_left {a xInt b : ℝ}
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc a xInt) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 2 x = 0 := by
  let t := twoSpanClampedKnots a xInt b
  have hx_lt_b : x < t 3 := hx.2.trans_lt hb
  rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 2 hx_lt_b, BSpline.basis_succ_apply,
    BSpline.basis_zero_apply, BSpline.basis_zero_apply]
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]; simp [t]
  · simp [t, not_le.mpr hx_lt]

/-- First clamped hat basis function `B_{0,1}` vanishes on `[xInt, b]`. -/
theorem clampedBasis_twoSpan_zero_of_mem_Icc_right {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc xInt b) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 0 x = 0 := by
  let t := twoSpanClampedKnots a xInt b
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    have hlt : t 1 < t 3 := ha.trans hb
    simpa [t] using BSpline.clampedBasis_right (k := t) (p := 1) (n := 2) hlt 0
  · rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 0 hx_lt, BSpline.basis_succ_apply,
      BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    simp [t, not_lt.mpr hx.1]

/-- Middle clamped hat basis function `B_{1,1}` on `[xInt, b]` equals `(b - x) / (b - xInt)`. -/
theorem clampedBasis_twoSpan_one_of_mem_Icc_right {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc xInt b) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 1 x = (b - x) / (b - xInt) := by
  let t := twoSpanClampedKnots a xInt b
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    have hlt : t 1 < t 3 := ha.trans hb
    simpa [t] using BSpline.clampedBasis_right (k := t) (p := 1) (n := 2) hlt 1
  · rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 1 hx_lt, BSpline.basis_succ_apply,
      BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have hba : b ≠ xInt := hb.ne'
    simp [t, not_lt.mpr hx.1, hx.1, hx_lt, hba]

/-- Third clamped hat basis function `B_{2,1}` on `[xInt, b]` equals `(x - xInt) / (b - xInt)`. -/
theorem clampedBasis_twoSpan_two_of_mem_Icc_right {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) {x : ℝ} (hx : x ∈ Set.Icc xInt b) :
    BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 2 x = (x - xInt) / (b - xInt) := by
  let t := twoSpanClampedKnots a xInt b
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · rw [hx_eq]
    have hlt : t 1 < t 3 := ha.trans hb
    have hne : b - xInt ≠ 0 := sub_ne_zero.mpr hb.ne'
    rw [div_self hne]
    simpa [t] using BSpline.clampedBasis_right (k := t) (p := 1) (n := 2) hlt 2
  · rw [BSpline.clampedBasis_eq_basis_of_lt t 1 2 2 hx_lt, BSpline.basis_succ_apply,
      BSpline.basis_zero_apply, BSpline.basis_zero_apply]
    have hba : b ≠ xInt := hb.ne'
    simp [t, hx.1, hx_lt, hba]

/-- Control-coefficient triple realizing interface value `v₀` at `xInt`, left slope `sLeft` on
`[a, xInt]`, and right slope `sRight` on `[xInt, b]`. -/
@[expose] def kinkBSplineCoeff (a xInt b v₀ sLeft sRight : ℝ) : Fin 3 → ℝ
  | 0 => v₀ - sLeft * (xInt - a)
  | 1 => v₀
  | 2 => v₀ + sRight * (b - xInt)

@[simp, grind =] lemma kinkBSplineCoeff_zero (a xInt b v₀ sLeft sRight : ℝ) :
    kinkBSplineCoeff a xInt b v₀ sLeft sRight 0 = v₀ - sLeft * (xInt - a) := rfl

@[simp, grind =] lemma kinkBSplineCoeff_one (a xInt b v₀ sLeft sRight : ℝ) :
    kinkBSplineCoeff a xInt b v₀ sLeft sRight 1 = v₀ := rfl

@[simp, grind =] lemma kinkBSplineCoeff_two (a xInt b v₀ sLeft sRight : ℝ) :
    kinkBSplineCoeff a xInt b v₀ sLeft sRight 2 = v₀ + sRight * (b - xInt) := rfl

/-- Single-edge clamped degree-`1` B-spline activation with interior knot `xInt` and control
coefficients `kinkBSplineCoeff a xInt b v₀ sLeft sRight`. -/
@[expose] noncomputable def kinkBSplineEdgeAct (a xInt b v₀ sLeft sRight : ℝ) (x : ℝ) : ℝ :=
  bsplineEdgeAct (twoSpanClampedKnots a xInt b) 2 1 (kinkBSplineCoeff a xInt b v₀ sLeft sRight) x

lemma kinkBSplineEdgeAct_def (a xInt b v₀ sLeft sRight : ℝ) :
    kinkBSplineEdgeAct a xInt b v₀ sLeft sRight =
      bsplineEdgeAct (twoSpanClampedKnots a xInt b) 2 1
        (kinkBSplineCoeff a xInt b v₀ sLeft sRight) := rfl

/-- Exact affine formula `v₀ + sLeft * (x - xInt)` for `kinkBSplineEdgeAct` on `Set.Icc a xInt`. -/
theorem kinkBSplineEdgeAct_of_mem_Icc_left {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) {x : ℝ} (hx : x ∈ Set.Icc a xInt) :
    kinkBSplineEdgeAct a xInt b v₀ sLeft sRight x = v₀ + sLeft * (x - xInt) := by
  rw [kinkBSplineEdgeAct, bsplineEdgeAct_apply, Fin.sum_univ_three]
  change kinkBSplineCoeff a xInt b v₀ sLeft sRight 0 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 0 x +
      kinkBSplineCoeff a xInt b v₀ sLeft sRight 1 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 1 x +
      kinkBSplineCoeff a xInt b v₀ sLeft sRight 2 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 2 x =
    v₀ + sLeft * (x - xInt)
  rw [clampedBasis_twoSpan_zero_of_mem_Icc_left ha hb hx,
    clampedBasis_twoSpan_one_of_mem_Icc_left ha hb hx,
    clampedBasis_twoSpan_two_of_mem_Icc_left hb hx]
  simp only [kinkBSplineCoeff_zero, kinkBSplineCoeff_one, mul_zero, add_zero]
  have hne : xInt - a ≠ 0 := sub_ne_zero.mpr ha.ne'
  field_simp
  ring

/-- Exact affine formula `v₀ + sRight * (x - xInt)` for `kinkBSplineEdgeAct` on
`Set.Icc xInt b`. -/
theorem kinkBSplineEdgeAct_of_mem_Icc_right {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) {x : ℝ} (hx : x ∈ Set.Icc xInt b) :
    kinkBSplineEdgeAct a xInt b v₀ sLeft sRight x = v₀ + sRight * (x - xInt) := by
  rw [kinkBSplineEdgeAct, bsplineEdgeAct_apply, Fin.sum_univ_three]
  change kinkBSplineCoeff a xInt b v₀ sLeft sRight 0 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 0 x +
      kinkBSplineCoeff a xInt b v₀ sLeft sRight 1 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 1 x +
      kinkBSplineCoeff a xInt b v₀ sLeft sRight 2 *
        BSpline.clampedBasis (twoSpanClampedKnots a xInt b) 1 2 2 x =
    v₀ + sRight * (x - xInt)
  rw [clampedBasis_twoSpan_zero_of_mem_Icc_right ha hb hx,
    clampedBasis_twoSpan_one_of_mem_Icc_right ha hb hx,
    clampedBasis_twoSpan_two_of_mem_Icc_right ha hb hx]
  simp only [kinkBSplineCoeff_one, kinkBSplineCoeff_two, mul_zero, zero_add]
  have hne : b - xInt ≠ 0 := sub_ne_zero.mpr hb.ne'
  field_simp
  ring

/-- Value at the interior breakpoint `xInt`: `kinkBSplineEdgeAct ... xInt = v₀`. -/
@[simp] theorem kinkBSplineEdgeAct_at_interior {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    kinkBSplineEdgeAct a xInt b v₀ sLeft sRight xInt = v₀ := by
  simpa using kinkBSplineEdgeAct_of_mem_Icc_left ha hb v₀ sLeft sRight ⟨ha.le, le_rfl⟩

/-- Continuity of `kinkBSplineEdgeAct` across the entire closed interval `Set.Icc a b`. -/
theorem continuousOn_kinkBSplineEdgeAct {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    ContinuousOn (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) (Set.Icc a b) := by
  let g : ℝ → ℝ := fun x ↦
    v₀ + ((sRight + sLeft) / 2) * (x - xInt) + ((sRight - sLeft) / 2) * |x - xInt|
  have hg : Continuous g := by fun_prop
  refine hg.continuousOn.congr fun x hx ↦ ?_
  by_cases hle : x ≤ xInt
  · rw [kinkBSplineEdgeAct_of_mem_Icc_left ha hb v₀ sLeft sRight ⟨hx.1, hle⟩]
    simp only [g, abs_of_nonpos (sub_nonpos.mpr hle)]
    ring
  · have hge : xInt ≤ x := le_of_not_ge hle
    rw [kinkBSplineEdgeAct_of_mem_Icc_right ha hb v₀ sLeft sRight ⟨hge, hx.2⟩]
    simp only [g, abs_of_nonneg (sub_nonneg.mpr hge)]
    ring

/-- Every two-span degree-`1` clamped B-spline edge activation is continuous across `[a, b]`. -/
theorem continuousOn_bsplineEdgeAct_twoSpan {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (coeff : Fin 3 → ℝ) :
    ContinuousOn (bsplineEdgeAct (twoSpanClampedKnots a xInt b) 2 1 coeff) (Set.Icc a b) := by
  let sL := (coeff 1 - coeff 0) / (xInt - a)
  let sR := (coeff 2 - coeff 1) / (b - xInt)
  have heq : kinkBSplineCoeff a xInt b (coeff 1) sL sR = coeff := by
    ext p
    match p with
    | ⟨0, _⟩ =>
      change coeff 1 - sL * (xInt - a) = coeff 0
      have hne : xInt - a ≠ 0 := sub_ne_zero.mpr ha.ne'
      simp only [sL]; field_simp; ring
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ =>
      change coeff 1 + sR * (b - xInt) = coeff 2
      have hne : b - xInt ≠ 0 := sub_ne_zero.mpr hb.ne'
      simp only [sR]; field_simp; ring
  rw [← heq, ← kinkBSplineEdgeAct_def]
  exact continuousOn_kinkBSplineEdgeAct ha hb (coeff 1) sL sR

/-- Left derivative `sLeft` of `kinkBSplineEdgeAct` at the interior knot `xInt`. -/
theorem hasDerivWithinAt_kinkBSplineEdgeAct_Iic {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    HasDerivWithinAt (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) sLeft
      (Set.Iic xInt) xInt := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ v₀ + sLeft * (x - xInt)) sLeft
      (Set.Iic xInt) xInt := by
    simpa using
      (((hasDerivAt_id' xInt).sub_const xInt).const_mul sLeft |>.const_add v₀).hasDerivWithinAt
  have hmem : Set.Ioo a b ∩ Set.Iic xInt ∈ nhdsWithin xInt (Set.Iic xInt) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds ha hb)) self_mem_nhdsWithin
  have hev : kinkBSplineEdgeAct a xInt b v₀ sLeft sRight =ᶠ[nhdsWithin xInt (Set.Iic xInt)]
      fun x : ℝ ↦ v₀ + sLeft * (x - xInt) :=
    Filter.eventuallyEq_of_mem hmem fun x hx ↦
      kinkBSplineEdgeAct_of_mem_Icc_left ha hb v₀ sLeft sRight ⟨hx.1.1.le, hx.2⟩
  exact hlin.congr_of_eventuallyEq hev (by simp [kinkBSplineEdgeAct_at_interior ha hb])

/-- Right derivative `sRight` of `kinkBSplineEdgeAct` at the interior knot `xInt`. -/
theorem hasDerivWithinAt_kinkBSplineEdgeAct_Ici {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    HasDerivWithinAt (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) sRight
      (Set.Ici xInt) xInt := by
  have hlin : HasDerivWithinAt (fun x : ℝ ↦ v₀ + sRight * (x - xInt)) sRight
      (Set.Ici xInt) xInt := by
    simpa using
      (((hasDerivAt_id' xInt).sub_const xInt).const_mul sRight |>.const_add v₀).hasDerivWithinAt
  have hmem : Set.Ioo a b ∩ Set.Ici xInt ∈ nhdsWithin xInt (Set.Ici xInt) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioo_mem_nhds ha hb)) self_mem_nhdsWithin
  have hev : kinkBSplineEdgeAct a xInt b v₀ sLeft sRight =ᶠ[nhdsWithin xInt (Set.Ici xInt)]
      fun x : ℝ ↦ v₀ + sRight * (x - xInt) :=
    Filter.eventuallyEq_of_mem hmem fun x hx ↦
      kinkBSplineEdgeAct_of_mem_Icc_right ha hb v₀ sLeft sRight ⟨hx.2, hx.1.2.le⟩
  exact hlin.congr_of_eventuallyEq hev (by simp [kinkBSplineEdgeAct_at_interior ha hb])

/-- Value of the left `derivWithin` of `kinkBSplineEdgeAct` at `xInt`. -/
@[simp] theorem derivWithin_kinkBSplineEdgeAct_Iic {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    derivWithin (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) (Set.Iic xInt) xInt = sLeft :=
  (hasDerivWithinAt_kinkBSplineEdgeAct_Iic ha hb v₀ sLeft sRight).derivWithin
    (uniqueDiffOn_Iic xInt xInt Set.self_mem_Iic)

/-- Value of the right `derivWithin` of `kinkBSplineEdgeAct` at `xInt`. -/
@[simp] theorem derivWithin_kinkBSplineEdgeAct_Ici {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    derivWithin (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) (Set.Ici xInt) xInt = sRight :=
  (hasDerivWithinAt_kinkBSplineEdgeAct_Ici ha hb v₀ sLeft sRight).derivWithin
    (uniqueDiffOn_Ici xInt xInt Set.self_mem_Ici)

/-- Exact derivative jump `sRight - sLeft` of `kinkBSplineEdgeAct` across `xInt`. -/
theorem derivJump_kinkBSplineEdgeAct {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ sLeft sRight : ℝ) :
    derivWithin (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) (Set.Ici xInt) xInt -
      derivWithin (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) (Set.Iic xInt) xInt =
        sRight - sLeft := by
  rw [derivWithin_kinkBSplineEdgeAct_Ici ha hb, derivWithin_kinkBSplineEdgeAct_Iic ha hb]

/-- Whenever `sLeft ≠ sRight`, `kinkBSplineEdgeAct` is not differentiable at `xInt`. -/
theorem not_differentiableAt_kinkBSplineEdgeAct {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ : ℝ) {sLeft sRight : ℝ} (hs : sLeft ≠ sRight) :
    ¬ DifferentiableAt ℝ (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) xInt := by
  intro hdiff
  have hL : deriv (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) xInt = sLeft :=
    (uniqueDiffOn_Iic xInt xInt Set.self_mem_Iic).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      (hasDerivWithinAt_kinkBSplineEdgeAct_Iic ha hb v₀ sLeft sRight)
  have hR : deriv (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) xInt = sRight :=
    (uniqueDiffOn_Ici xInt xInt Set.self_mem_Ici).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt
      (hasDerivWithinAt_kinkBSplineEdgeAct_Ici ha hb v₀ sLeft sRight)
  exact hs (hL.symm.trans hR)

/-- Single-layer B-spline `KANChain 1 1 []` realizing `kinkBSplineEdgeAct`. -/
@[expose] noncomputable def kinkKANChain (a xInt b v₀ sLeft sRight : ℝ) : KANChain 1 1 [] :=
  KANChain.single
    (bsplineScaledKANLayer (twoSpanClampedKnots a xInt b) 2 1
      (fun _ _ ↦ kinkBSplineCoeff a xInt b v₀ sLeft sRight) (Matrix.of fun _ _ ↦ 1) 0)

@[simp, grind =] theorem kinkKANChain_evalTanh (a xInt b v₀ sLeft sRight : ℝ) (σ : ℝ → ℝ)
    (v : Fin 1 → ℝ) :
    (kinkKANChain a xInt b v₀ sLeft sRight).evalTanh σ v 0 =
      kinkBSplineEdgeAct a xInt b v₀ sLeft sRight (v 0) := by
  simp [kinkKANChain, kinkBSplineEdgeAct]

/-- One-dimensional scalar realization `ℝ → ℝ` of a `Real.tanh`-activated perceptron
`NeuralNetwork.ANN` with `Φ.inDim = 1` and `Φ.outDim = 1`. -/
@[expose] noncomputable def annScalarRealizeTanh (Φ : _root_.NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) : ℝ :=
  Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0

lemma annScalarRealizeTanh_def (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) (x : ℝ) :
    annScalarRealizeTanh Φ hin hout x = Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 := rfl

@[grind =] lemma annScalarRealizeTanh_apply (Φ : _root_.NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    annScalarRealizeTanh Φ hin hout x = Φ.realizeAt Real.tanh hin hout (fun _ ↦ x) 0 := rfl

/-- Agreement between `annScalarRealizeTanh` and `ANN.realizeEuclidScalar` on `EuclideanSpace`. -/
theorem annScalarRealizeTanh_eq_realizeEuclidScalar (Φ : _root_.NeuralNetwork.ANN)
    (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    annScalarRealizeTanh Φ hin hout x =
      Φ.realizeEuclidScalar Real.tanh hin hout (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) := by
  simp [annScalarRealizeTanh]

/-- Every `Real.tanh`-activated scalar perceptron realization belongs to `C^∞(ℝ, ℝ)`. -/
theorem contDiff_annScalarRealizeTanh (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) {r : WithTop ℕ∞} : ContDiff ℝ r (annScalarRealizeTanh Φ hin hout) := by
  have hEmb : ContDiff ℝ r (fun x : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun _ ↦ contDiff_fun_id)
  have hFun : annScalarRealizeTanh Φ hin hout =
      fun x : ℝ ↦ Φ.realizeEuclidScalar Real.tanh hin hout (WithLp.toLp 2 (fun _ : Fin 1 ↦ x)) :=
    funext (annScalarRealizeTanh_eq_realizeEuclidScalar Φ hin hout)
  rw [hFun]
  exact (Φ.contDiff_realizeEuclidScalar_tanh hin hout).comp hEmb

/-- Every `Real.tanh`-activated scalar perceptron realization is everywhere differentiable. -/
theorem differentiable_annScalarRealizeTanh (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) : Differentiable ℝ (annScalarRealizeTanh Φ hin hout) :=
  (contDiff_annScalarRealizeTanh (r := 1) Φ hin hout).differentiable one_ne_zero

/-- Every `Real.tanh`-activated scalar perceptron realization has a globally continuous derivative
`deriv (annScalarRealizeTanh Φ hin hout)` on `ℝ`. -/
theorem continuous_deriv_annScalarRealizeTanh (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) : Continuous (deriv (annScalarRealizeTanh Φ hin hout)) :=
  (contDiff_annScalarRealizeTanh (r := 1) Φ hin hout).continuous_deriv le_rfl

/-- Left and right one-sided derivatives of `annScalarRealizeTanh` coincide everywhere, giving
zero derivative jump across every point `x₀ : ℝ`. -/
theorem derivJump_annScalarRealizeTanh_eq_zero (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1)
    (hout : Φ.outDim = 1) (x₀ : ℝ) :
    derivWithin (annScalarRealizeTanh Φ hin hout) (Set.Ici x₀) x₀ -
      derivWithin (annScalarRealizeTanh Φ hin hout) (Set.Iic x₀) x₀ = 0 := by
  have hd := (differentiable_annScalarRealizeTanh Φ hin hout x₀).hasDerivAt
  have hR : derivWithin (annScalarRealizeTanh Φ hin hout) (Set.Ici x₀) x₀ =
      deriv (annScalarRealizeTanh Φ hin hout) x₀ :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici x₀ x₀ Set.self_mem_Ici)
  have hL : derivWithin (annScalarRealizeTanh Φ hin hout) (Set.Iic x₀) x₀ =
      deriv (annScalarRealizeTanh Φ hin hout) x₀ :=
    hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Iic x₀ x₀ Set.self_mem_Iic)
  rw [hR, hL, sub_self]

/-- Every `Real.tanh`-activated Euclidean vector perceptron realization is globally
differentiable. -/
theorem differentiable_annRealizeEuclidVec_tanh (Φ : _root_.NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Differentiable ℝ (Φ.realizeEuclidVec Real.tanh hin hout) :=
  (Φ.contDiff_realizeEuclidVec_tanh (k := 1) hin hout).differentiable one_ne_zero

/-- Every `Real.tanh`-activated Euclidean vector perceptron realization has a globally continuous
Fréchet derivative. -/
theorem continuous_fderiv_annRealizeEuclidVec_tanh (Φ : _root_.NeuralNetwork.ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = d) :
    Continuous (fderiv ℝ (Φ.realizeEuclidVec Real.tanh hin hout)) :=
  (Φ.contDiff_realizeEuclidVec_tanh (k := 1) hin hout).continuous_fderiv one_ne_zero

/-- Impossibility of exact kink realization by a `Real.tanh`-activated perceptron
`NeuralNetwork.ANN`: whenever `a < xInt < b` and `sLeft ≠ sRight`, no
`Φ : NeuralNetwork.ANN` with `Φ.inDim = 1` and `Φ.outDim = 1` can agree with
`kinkBSplineEdgeAct a xInt b v₀ sLeft sRight` throughout `Set.Icc a b`. -/
theorem not_forall_mem_Icc_annScalarRealizeTanh_eq_kink {a xInt b : ℝ} (ha : a < xInt)
    (hb : xInt < b) (v₀ : ℝ) {sLeft sRight : ℝ} (hs : sLeft ≠ sRight)
    (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ¬ ∀ x ∈ Set.Icc a b,
        annScalarRealizeTanh Φ hin hout x =
          kinkBSplineEdgeAct a xInt b v₀ sLeft sRight x := by
  intro heq
  have hev : kinkBSplineEdgeAct a xInt b v₀ sLeft sRight =ᶠ[nhds xInt]
      annScalarRealizeTanh Φ hin hout :=
    Filter.eventuallyEq_of_mem (Ioo_mem_nhds ha hb) fun x hx ↦
      (heq x ⟨hx.1.le, hx.2.le⟩).symm
  have hdiff : DifferentiableAt ℝ (kinkBSplineEdgeAct a xInt b v₀ sLeft sRight) xInt :=
    ((differentiable_annScalarRealizeTanh Φ hin hout xInt).hasDerivAt.congr_of_eventuallyEq
      hev).differentiableAt
  exact not_differentiableAt_kinkBSplineEdgeAct ha hb v₀ hs hdiff

/-- Combined expressivity-separation theorem between clamped degree-`1` B-spline KAN layers and
smooth `Real.tanh`-activated perceptron networks on `[a, b]` across an interior interface `xInt`
with distinct slopes `sLeft ≠ sRight`. -/
theorem kan_kink_vs_smooth_tanh_ann {a xInt b : ℝ} (ha : a < xInt) (hb : xInt < b)
    (v₀ : ℝ) {sLeft sRight : ℝ} (hs : sLeft ≠ sRight) (σ : ℝ → ℝ) :
    ∃ C : KANChain 1 1 [],
      ContinuousOn (fun x ↦ C.evalTanh σ (fun _ ↦ x) 0) (Set.Icc a b) ∧
        (∀ x ∈ Set.Icc a xInt, C.evalTanh σ (fun _ ↦ x) 0 = v₀ + sLeft * (x - xInt)) ∧
        (∀ x ∈ Set.Icc xInt b, C.evalTanh σ (fun _ ↦ x) 0 = v₀ + sRight * (x - xInt)) ∧
        derivWithin (fun x ↦ C.evalTanh σ (fun _ ↦ x) 0) (Set.Ici xInt) xInt -
          derivWithin (fun x ↦ C.evalTanh σ (fun _ ↦ x) 0) (Set.Iic xInt) xInt =
            sRight - sLeft ∧
        sRight - sLeft ≠ 0 ∧
        ∀ (Φ : _root_.NeuralNetwork.ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
          ¬ ∀ x ∈ Set.Icc a b,
              annScalarRealizeTanh Φ hin hout x = C.evalTanh σ (fun _ ↦ x) 0 := by
  refine ⟨kinkKANChain a xInt b v₀ sLeft sRight, ?_⟩
  simp only [kinkKANChain_evalTanh]
  exact ⟨continuousOn_kinkBSplineEdgeAct ha hb v₀ sLeft sRight,
    fun x hx ↦ kinkBSplineEdgeAct_of_mem_Icc_left ha hb v₀ sLeft sRight hx,
    fun x hx ↦ kinkBSplineEdgeAct_of_mem_Icc_right ha hb v₀ sLeft sRight hx,
    derivJump_kinkBSplineEdgeAct ha hb v₀ sLeft sRight,
    sub_ne_zero.mpr hs.symm,
    fun Φ hin hout ↦ not_forall_mem_Icc_annScalarRealizeTanh_eq_kink ha hb v₀ hs Φ hin hout⟩

end KinkVsSmoothMLP

end PaperLib.NeuralNetwork
