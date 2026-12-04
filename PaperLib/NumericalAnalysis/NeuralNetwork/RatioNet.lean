/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Ratio Neural Networks and Hard-Constraint Boundary Trial Functions

This module develops foundational theory for rational neural networks
(`PaperLib.NeuralNetwork.RatioNet`) and Leibniz-annihilating boundary trial functions
(`PaperLib.NeuralNetwork.boundaryTrial`) used in physics-informed differential equation solvers,
all proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ratio Neural Networks (`PaperLib.NeuralNetwork.RatioNet`)**: multi-input, multi-output
   fractional networks whose `i`-th output coordinate is the ratio
   `y_i(x) = (∏_{r=1}^p L^{(1)}_r(x)_i) / (∏_{s=1}^q L^{(2)}_s(x)_i)` of products of affine
   layer outputs, together with parameter counts, dimension-transported and Euclidean realizations,
   1D scalar specializations, `C^k` smoothness (`ContDiffAt` / `ContDiffOn`) on the open
   non-vanishing denominator locus, exact 1D split rational representability, and a sharp degree-2
   irreducible quadratic representation obstruction (`x^2 + 1`).
2. **Hard-Constraint Boundary Trial Functions (`PaperLib.NeuralNetwork.boundaryMultiplier`,
   `PaperLib.NeuralNetwork.boundaryTrial`)**: boundary-vanishing polynomial multipliers
   `(x - a)^{M_a} (b - x)^{M_b}` and trial ansatzes
   `y^{trial}(x) = u(x) (x - a)^{M_a} (b - x)^{M_b} + g(x)`, with `C^k` smoothness transfer,
   general Leibniz-rule boundary derivative preservation for all derivative orders `k < M_a` at `a`
   and `k < M_b` at `b`, exact boundary-exponent failure formulas at `k = M_a` and `k = M_b`, and
   collocation zero-loss equivalence with `NeuralNetwork.physicsLoss`.

## Main definitions

- **Ratio Neural Networks**:
  `PaperLib.NeuralNetwork.RatioNet`, `PaperLib.NeuralNetwork.RatioNet.paramCount`,
  `PaperLib.NeuralNetwork.RatioNet.HasPosDims`, `PaperLib.NeuralNetwork.RatioNet.numEval`,
  `PaperLib.NeuralNetwork.RatioNet.denEval`, `PaperLib.NeuralNetwork.RatioNet.eval`,
  `PaperLib.NeuralNetwork.RatioNet.evalAt`, `PaperLib.NeuralNetwork.RatioNet.evalEuclidVec`,
  `PaperLib.NeuralNetwork.RatioNet.evalEuclidScalar`, `PaperLib.NeuralNetwork.RatioNet.scalar1D`,
  `PaperLib.NeuralNetwork.RatioNet.evalScalar`, `PaperLib.NeuralNetwork.RatioNet.constant`,
  `PaperLib.NeuralNetwork.RatioNet.numPoly1D`, `PaperLib.NeuralNetwork.RatioNet.denPoly1D`.
- **Hard-Constraint Boundary Trial Functions**:
  `PaperLib.NeuralNetwork.boundaryMultiplier`, `PaperLib.NeuralNetwork.boundaryTrial`.

## Main results

- **Smoothness and 1D rational expressivity**:
  `PaperLib.NeuralNetwork.RatioNet.denEval_ne_zero_iff`,
  `PaperLib.NeuralNetwork.RatioNet.contDiff_numEval`,
  `PaperLib.NeuralNetwork.RatioNet.contDiff_denEval`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffAt_eval`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffOn_eval`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffAt_evalEuclidVec`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffAt_evalEuclidScalar`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffAt_evalScalar`,
  `PaperLib.NeuralNetwork.RatioNet.contDiffOn_evalScalar`,
  `PaperLib.NeuralNetwork.RatioNet.evalScalar_eq_scalar1D`,
  `PaperLib.NeuralNetwork.RatioNet.evalScalar_scalar1D_eq_poly`,
  `PaperLib.NeuralNetwork.RatioNet.exists_scalar1D_eq_rational_split`,
  `PaperLib.NeuralNetwork.RatioNet.not_exists_scalar1D_eq_one_add_sq`,
  `PaperLib.NeuralNetwork.RatioNet.not_exists_evalScalar_eq_one_add_sq`.
- **Boundary trial regularity and Leibniz derivative preservation**:
  `PaperLib.NeuralNetwork.contDiff_boundaryMultiplier`,
  `PaperLib.NeuralNetwork.contDiffAt_boundaryTrial`,
  `PaperLib.NeuralNetwork.contDiffOn_boundaryTrial`,
  `PaperLib.NeuralNetwork.contDiff_boundaryTrial`,
  `PaperLib.NeuralNetwork.iteratedDeriv_pow_sub_self`,
  `PaperLib.NeuralNetwork.iteratedDeriv_sub_pow_self`,
  `PaperLib.NeuralNetwork.iteratedDeriv_mul_pow_sub_eq_zero`,
  `PaperLib.NeuralNetwork.iteratedDeriv_mul_sub_pow_eq_zero`,
  `PaperLib.NeuralNetwork.iteratedDeriv_boundaryTrial_left`,
  `PaperLib.NeuralNetwork.iteratedDeriv_boundaryTrial_right`,
  `PaperLib.NeuralNetwork.iteratedDeriv_boundaryTrial_left_eq_at_exponent`,
  `PaperLib.NeuralNetwork.iteratedDeriv_boundaryTrial_left_ne_at_exponent`,
  `PaperLib.NeuralNetwork.iteratedDeriv_boundaryTrial_right_eq_at_exponent`,
  `PaperLib.NeuralNetwork.physicsLoss_boundaryTrial_eq_zero_iff`.

## References

- N. Boullé, Y. Nakatsukasa, and A. Townsend, *Rational neural networks*, NeurIPS 2020,
  `doi:10.17863/cam.92936`.
- M. Telgarsky, *Neural networks and rational functions*, ICML 2017, `arXiv:1706.03301`,
  `doi:10.48550/arxiv.1706.03301`.
- J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  `doi:10.1007/978-0-387-21738-3`, `ISBN 978-0-387-21738-3`.

## Tags

rational neural networks, physics-informed neural networks, boundary trial functions, Leibniz rule
-/

public section

open scoped BigOperators

section
open NeuralNetwork

namespace PaperLib.NeuralNetwork

/-! ### Ratio Neural Network Architecture and Realizations -/

section RatioNetArchitecture

/-- A rational neural network (`RatioNet`) mapping `ℝ^inDim` to `ℝ^outDim` whose `i`-th output
coordinate is the quotient of a product of `numFactors` affine-layer coordinates by a product of
`denFactors` affine-layer coordinates. -/
@[ext]
structure RatioNet where
  /-- Input space dimension. -/
  inDim : ℕ
  /-- Output space dimension. -/
  outDim : ℕ
  /-- Number of affine factors in the numerator product. -/
  numFactors : ℕ
  /-- Number of affine factors in the denominator product. -/
  denFactors : ℕ
  /-- Numerator affine layers `L^{(1)}_r : ℝ^inDim → ℝ^outDim`. -/
  numLayers : Fin numFactors → AffineLayer inDim outDim
  /-- Denominator affine layers `L^{(2)}_s : ℝ^inDim → ℝ^outDim`. -/
  denLayers : Fin denFactors → AffineLayer inDim outDim

namespace RatioNet

/-- Total number of scalar weights and biases stored in a `RatioNet`. -/
@[expose]
def paramCount (Φ : RatioNet) : ℕ :=
  (Φ.numFactors + Φ.denFactors) * (Φ.outDim * (Φ.inDim + 1))

@[grind =]
lemma paramCount_eq (Φ : RatioNet) :
    Φ.paramCount = (Φ.numFactors + Φ.denFactors) * (Φ.outDim * (Φ.inDim + 1)) := rfl

/-- Predicate asserting that both input and output dimensions of `Φ` are strictly positive. -/
@[expose]
def HasPosDims (Φ : RatioNet) : Prop :=
  0 < Φ.inDim ∧ 0 < Φ.outDim

@[grind =]
lemma hasPosDims_iff (Φ : RatioNet) : Φ.HasPosDims ↔ 0 < Φ.inDim ∧ 0 < Φ.outDim := Iff.rfl

/-- Numerator product `∏ r, (Φ.numLayers r).eval x i` of a `RatioNet` at input `x` and output
index `i`. -/
@[expose]
def numEval (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) : ℝ :=
  ∏ r : Fin Φ.numFactors, (Φ.numLayers r).eval x i

/-- Denominator product `∏ s, (Φ.denLayers s).eval x i` of a `RatioNet` at input `x` and output
index `i`. -/
@[expose]
def denEval (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) : ℝ :=
  ∏ s : Fin Φ.denFactors, (Φ.denLayers s).eval x i

/-- Coordinate realization `Φ.numEval x i / Φ.denEval x i` of a `RatioNet`. On the zero locus
`Φ.denEval x i = 0`, real division totalizes to `0`. -/
@[expose]
noncomputable def eval (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) : ℝ :=
  Φ.numEval x i / Φ.denEval x i

@[grind =]
lemma eval_eq_div (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    Φ.eval x i =
      (∏ r : Fin Φ.numFactors, (Φ.numLayers r).eval x i) /
        (∏ s : Fin Φ.denFactors, (Φ.denLayers s).eval x i) := rfl

/-- The denominator product `Φ.denEval x i` is nonzero if and only if every individual
denominator factor `(Φ.denLayers s).eval x i` is nonzero. -/
theorem denEval_ne_zero_iff (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    Φ.denEval x i ≠ 0 ↔ ∀ s : Fin Φ.denFactors, (Φ.denLayers s).eval x i ≠ 0 := by
  simp [denEval, Finset.prod_ne_zero_iff]

/-- Dimension-transported realization of a `RatioNet` along `hin : Φ.inDim = m` and
`hout : Φ.outDim = n`. -/
@[expose]
noncomputable def evalAt (Φ : RatioNet) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : Fin m → ℝ) (i : Fin n) : ℝ :=
  Φ.eval (castVec hin x) (i.cast hout.symm)

@[simp, grind =]
lemma evalAt_rfl (Φ : RatioNet) (x : Fin Φ.inDim → ℝ) (i : Fin Φ.outDim) :
    Φ.evalAt rfl rfl x i = Φ.eval x i := rfl

/-- Euclidean vector realization `(EuclideanSpace ℝ (Fin m)) → (EuclideanSpace ℝ (Fin n))` of a
`RatioNet`. -/
@[expose]
noncomputable def evalEuclidVec (Φ : RatioNet) {m n : ℕ} (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm (Φ.evalAt hin hout x.ofLp)

lemma ofLp_evalEuclidVec (Φ : RatioNet) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) :
    (Φ.evalEuclidVec hin hout x).ofLp = Φ.evalAt hin hout x.ofLp := rfl

@[simp, grind =]
lemma evalEuclidVec_apply (Φ : RatioNet) {m n : ℕ} (hin : Φ.inDim = m) (hout : Φ.outDim = n)
    (x : EuclideanSpace ℝ (Fin m)) (i : Fin n) :
    Φ.evalEuclidVec hin hout x i = Φ.evalAt hin hout x.ofLp i := rfl

/-- Euclidean scalar realization `(EuclideanSpace ℝ (Fin d)) → ℝ` of a scalar-output `RatioNet`. -/
@[expose]
noncomputable def evalEuclidScalar (Φ : RatioNet) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Φ.evalAt hin hout x.ofLp 0

@[grind =]
lemma evalEuclidScalar_eq (Φ : RatioNet) {d : ℕ} (hin : Φ.inDim = d) (hout : Φ.outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    Φ.evalEuclidScalar hin hout x = Φ.eval (castVec hin x.ofLp) (Fin.cast hout.symm 0) := rfl

lemma evalEuclidScalar_eq_evalEuclidVec (Φ : RatioNet) {d : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) (x : EuclideanSpace ℝ (Fin d)) :
    Φ.evalEuclidScalar hin hout x = Φ.evalEuclidVec hin hout x 0 := rfl

/-- Canonical univariate (`1D → 1D`) `RatioNet` with `p` numerator affine factors `w₁ r * x + b₁ r`
and `q` denominator affine factors `w₂ s * x + b₂ s`. -/
@[expose]
def scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) : RatioNet where
  inDim := 1
  outDim := 1
  numFactors := p
  denFactors := q
  numLayers r := ⟨Matrix.of fun _ _ ↦ w₁ r, fun _ ↦ b₁ r⟩
  denLayers s := ⟨Matrix.of fun _ _ ↦ w₂ s, fun _ ↦ b₂ s⟩

@[simp, grind =] lemma inDim_scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).inDim = 1 := rfl

@[simp, grind =] lemma outDim_scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).outDim = 1 := rfl

@[simp, grind =] lemma numFactors_scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).numFactors = p := rfl

@[simp, grind =] lemma denFactors_scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).denFactors = q := rfl

/-- Input dimension of `RatioNet.scalar1D` is `1 ≠ 0`. -/
instance instNeZeroInDimScalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    NeZero (scalar1D w₁ b₁ w₂ b₂).inDim := ⟨Nat.one_ne_zero⟩

/-- Output dimension of `RatioNet.scalar1D` is `1 ≠ 0`. -/
instance instNeZeroOutDimScalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) :
    NeZero (scalar1D w₁ b₁ w₂ b₂).outDim := ⟨Nat.one_ne_zero⟩

/-- Scalar real evaluation `ℝ → ℝ` of a `1D → 1D` `RatioNet`. -/
@[expose]
noncomputable def evalScalar (Φ : RatioNet) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : ℝ :=
  Φ.evalAt hin hout (fun _ ↦ x) 0

/-- Exact evaluation formula for `RatioNet.scalar1D` as a rational product of real affine forms. -/
@[simp, grind =]
theorem evalScalar_scalar1D {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) (x : ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).evalScalar rfl rfl x =
      (∏ r : Fin p, (w₁ r * x + b₁ r)) / (∏ s : Fin q, (w₂ s * x + b₂ s)) := by
  simp [evalScalar, evalAt_rfl, eval_eq_div, scalar1D, AffineLayer.eval_apply, Matrix.mulVec,
    dotProduct]

/-- Constant `RatioNet` mapping every input in `ℝ^d` to `c : Fin m → ℝ`. -/
@[expose]
def constant {d m : ℕ} (c : Fin m → ℝ) : RatioNet where
  inDim := d
  outDim := m
  numFactors := 1
  denFactors := 0
  numLayers _ := ⟨0, c⟩
  denLayers s := Fin.elim0 s

@[simp, grind =] lemma inDim_constant {d m : ℕ} (c : Fin m → ℝ) :
    (constant (d := d) c).inDim = d := rfl

@[simp, grind =] lemma outDim_constant {d m : ℕ} (c : Fin m → ℝ) :
    (constant (d := d) c).outDim = m := rfl

@[simp, grind =] lemma numFactors_constant {d m : ℕ} (c : Fin m → ℝ) :
    (constant (d := d) c).numFactors = 1 := rfl

@[simp, grind =] lemma denFactors_constant {d m : ℕ} (c : Fin m → ℝ) :
    (constant (d := d) c).denFactors = 0 := rfl

/-- Constant evaluation property: `(RatioNet.constant c).eval x i = c i` for every input `x`. -/
@[simp, grind =]
theorem eval_constant {d m : ℕ} (c : Fin m → ℝ) (x : Fin d → ℝ) (i : Fin m) :
    (constant c).eval x i = c i := by
  simp [eval_eq_div, constant, AffineLayer.eval_apply]

end RatioNet

end RatioNetArchitecture

/-! ### Smoothness (`ContDiff`) of Ratio Net Realizations -/

section RatioNetSmoothness

namespace RatioNet

/-- The numerator product `x ↦ Φ.numEval x i` of any `RatioNet` is `ContDiff ℝ k` on
`Fin Φ.inDim → ℝ` for every regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_numEval (Φ : RatioNet) (i : Fin Φ.outDim) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : Fin Φ.inDim → ℝ ↦ Φ.numEval x i) := by
  simpa [numEval] using contDiff_prod fun r _ ↦
    (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp (Φ.numLayers r).contDiff_eval

/-- The denominator product `x ↦ Φ.denEval x i` of any `RatioNet` is `ContDiff ℝ k` on
`Fin Φ.inDim → ℝ` for every regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_denEval (Φ : RatioNet) (i : Fin Φ.outDim) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : Fin Φ.inDim → ℝ ↦ Φ.denEval x i) := by
  simpa [denEval] using contDiff_prod fun s _ ↦
    (contDiff_apply ℝ (fun _ : Fin Φ.outDim ↦ ℝ) i).comp (Φ.denLayers s).contDiff_eval

/-- At every point `x₀` where the denominator product `Φ.denEval x₀ i` is nonzero, the `RatioNet`
coordinate map `x ↦ Φ.eval x i` is `ContDiffAt ℝ k` for every regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffAt_eval (Φ : RatioNet) (i : Fin Φ.outDim) {k : WithTop ℕ∞}
    {x₀ : Fin Φ.inDim → ℝ} (hden : Φ.denEval x₀ i ≠ 0) :
    ContDiffAt ℝ k (fun x : Fin Φ.inDim → ℝ ↦ Φ.eval x i) x₀ :=
  (Φ.contDiff_numEval i).contDiffAt.div (Φ.contDiff_denEval i).contDiffAt hden

/-- On the open non-vanishing denominator locus `{x | Φ.denEval x i ≠ 0}`, the `RatioNet`
coordinate map `x ↦ Φ.eval x i` is `ContDiffOn ℝ k` for every `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffOn_eval (Φ : RatioNet) (i : Fin Φ.outDim) {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun x : Fin Φ.inDim → ℝ ↦ Φ.eval x i) {x | Φ.denEval x i ≠ 0} :=
  fun _ hx ↦ (Φ.contDiffAt_eval i hx).contDiffWithinAt

/-- At any Euclidean input `x₀` where every output coordinate denominator of `Φ` is nonzero, the
Euclidean vector realization `Φ.evalEuclidVec hin hout` is `ContDiffAt ℝ k` for every
`k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffAt_evalEuclidVec (Φ : RatioNet) {m n : ℕ} (hin : Φ.inDim = m)
    (hout : Φ.outDim = n) {k : WithTop ℕ∞} {x₀ : EuclideanSpace ℝ (Fin m)}
    (hden : ∀ i : Fin n, Φ.denEval (castVec hin x₀.ofLp) (i.cast hout.symm) ≠ 0) :
    ContDiffAt ℝ k (Φ.evalEuclidVec hin hout) x₀ := by
  have hcast : ContDiffAt ℝ k (fun x : EuclideanSpace ℝ (Fin m) ↦ castVec hin x.ofLp) x₀ :=
    (contDiff_castVec hin).contDiffAt.comp x₀ (PiLp.contDiff_ofLp (p := 2)).contDiffAt
  have heval : ContDiffAt ℝ k (Φ.evalAt hin hout ∘ fun x : EuclideanSpace ℝ (Fin m) ↦ x.ofLp)
      x₀ := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    exact (Φ.contDiffAt_eval (i.cast hout.symm) (hden i)).comp x₀ hcast
  exact (PiLp.contDiff_toLp (p := 2)).contDiffAt.comp x₀ heval

/-- At any Euclidean input `x₀` where the scalar denominator of `Φ.evalEuclidScalar hin hout` is
nonzero, `Φ.evalEuclidScalar hin hout` is `ContDiffAt ℝ k` for every `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffAt_evalEuclidScalar (Φ : RatioNet) {d : ℕ} (hin : Φ.inDim = d)
    (hout : Φ.outDim = 1) {k : WithTop ℕ∞} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hden : Φ.denEval (castVec hin x₀.ofLp) (Fin.cast hout.symm 0) ≠ 0) :
    ContDiffAt ℝ k (Φ.evalEuclidScalar hin hout) x₀ := by
  have hcast : ContDiffAt ℝ k (fun x : EuclideanSpace ℝ (Fin d) ↦ castVec hin x.ofLp) x₀ :=
    (contDiff_castVec hin).contDiffAt.comp x₀ (PiLp.contDiff_ofLp (p := 2)).contDiffAt
  exact (Φ.contDiffAt_eval (Fin.cast hout.symm 0) hden).comp x₀ hcast

/-- At any scalar point `x₀ : ℝ` where the denominator of `Φ.evalScalar hin hout` is nonzero,
`Φ.evalScalar hin hout` is `ContDiffAt ℝ k` for every `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffAt_evalScalar (Φ : RatioNet) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    {k : WithTop ℕ∞} {x₀ : ℝ}
    (hden : Φ.denEval (castVec hin (fun _ ↦ x₀)) (Fin.cast hout.symm 0) ≠ 0) :
    ContDiffAt ℝ k (Φ.evalScalar hin hout) x₀ := by
  have hcast : ContDiff ℝ k (fun x : ℝ ↦ castVec hin (fun _ : Fin 1 ↦ x)) :=
    contDiff_pi.mpr fun _ ↦ contDiff_id
  exact (Φ.contDiffAt_eval (Fin.cast hout.symm 0) hden).comp x₀ hcast.contDiffAt

/-- On the open non-vanishing denominator locus, `Φ.evalScalar hin hout` is `ContDiffOn ℝ k`
for every regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiffOn_evalScalar (Φ : RatioNet) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (Φ.evalScalar hin hout)
      {x : ℝ | Φ.denEval (castVec hin (fun _ ↦ x)) (Fin.cast hout.symm 0) ≠ 0} :=
  fun _ hx ↦ (Φ.contDiffAt_evalScalar hin hout hx).contDiffWithinAt

end RatioNet

end RatioNetSmoothness

/-! ### Polynomial Representation and Rational Expressivity in 1D -/

section RatioNetPolynomials

open Polynomial

namespace RatioNet

/-- Univariate numerator polynomial `∏ r, (w₁ r * X + b₁ r) ∈ ℝ[X]` associated with a 1D
`RatioNet`. -/
@[expose]
noncomputable def numPoly1D {p : ℕ} (w₁ b₁ : Fin p → ℝ) : ℝ[X] :=
  ∏ r : Fin p, (C (w₁ r) * X + C (b₁ r))

/-- Univariate denominator polynomial `∏ s, (w₂ s * X + b₂ s) ∈ ℝ[X]` associated with a 1D
`RatioNet`. -/
@[expose]
noncomputable def denPoly1D {q : ℕ} (w₂ b₂ : Fin q → ℝ) : ℝ[X] :=
  ∏ s : Fin q, (C (w₂ s) * X + C (b₂ s))

/-- Every `1D → 1D` `RatioNet` agrees pointwise on `ℝ` with a canonical `RatioNet.scalar1D`
network of the same factor counts. -/
theorem evalScalar_eq_scalar1D (Φ : RatioNet) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) :
    ∃ (w₁ b₁ : Fin Φ.numFactors → ℝ) (w₂ b₂ : Fin Φ.denFactors → ℝ),
      ∀ x : ℝ, Φ.evalScalar hin hout x =
        (scalar1D w₁ b₁ w₂ b₂).evalScalar rfl rfl x := by
  let i₀ : Fin Φ.outDim := Fin.cast hout.symm 0
  let j₀ : Fin Φ.inDim := Fin.cast hin.symm 0
  refine ⟨fun r ↦ (Φ.numLayers r).weight i₀ j₀, fun r ↦ (Φ.numLayers r).bias i₀,
    fun s ↦ (Φ.denLayers s).weight i₀ j₀, fun s ↦ (Φ.denLayers s).bias i₀, fun x ↦ ?_⟩
  have hsum : ∀ (L : AffineLayer Φ.inDim Φ.outDim),
      L.eval (castVec hin (fun _ ↦ x)) i₀ = L.weight i₀ j₀ * x + L.bias i₀ := by
    intro L
    have huniv : (Finset.univ : Finset (Fin Φ.inDim)) = {j₀} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have hj := j.isLt
      have hj₀ := j₀.isLt
      omega
    simp [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, huniv, castVec_apply]
  rw [evalScalar_scalar1D]
  simp only [evalScalar, evalAt, eval, numEval, denEval]
  congr 1 <;> refine Finset.prod_congr rfl fun _ _ ↦ hsum _

/-- The scalar evaluation of `RatioNet.scalar1D w₁ b₁ w₂ b₂` at `x : ℝ` equals the quotient of
polynomial evaluations `(numPoly1D w₁ b₁).eval x / (denPoly1D w₂ b₂).eval x`. -/
theorem evalScalar_scalar1D_eq_poly {p q : ℕ} (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ) (x : ℝ) :
    (scalar1D w₁ b₁ w₂ b₂).evalScalar rfl rfl x =
      (numPoly1D w₁ b₁).eval x / (denPoly1D w₂ b₂).eval x := by
  rw [evalScalar_scalar1D, numPoly1D, denPoly1D, eval_prod, eval_prod]
  simp only [eval_add, eval_mul, eval_C, eval_X]

/-- **Exact split-rational representability**: every rational function whose numerator and
denominator split into real linear factors is identically realized everywhere on `ℝ` by a
1D `RatioNet`. -/
theorem exists_scalar1D_eq_rational_split (c₁ c₂ : ℝ) {p q : ℕ}
    (α : Fin p → ℝ) (β : Fin q → ℝ) :
    ∃ Φ : RatioNet, ∃ (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.numFactors = p + 1 ∧ Φ.denFactors = q + 1 ∧
      ∀ x : ℝ, Φ.evalScalar hin hout x =
        (c₁ * ∏ r : Fin p, (x - α r)) / (c₂ * ∏ s : Fin q, (x - β s)) := by
  let w₁ : Fin (p + 1) → ℝ := Fin.cases 0 (fun _ ↦ 1)
  let b₁ : Fin (p + 1) → ℝ := Fin.cases c₁ (fun r ↦ -α r)
  let w₂ : Fin (q + 1) → ℝ := Fin.cases 0 (fun _ ↦ 1)
  let b₂ : Fin (q + 1) → ℝ := Fin.cases c₂ (fun s ↦ -β s)
  refine ⟨scalar1D w₁ b₁ w₂ b₂, rfl, rfl, rfl, rfl, fun x ↦ ?_⟩
  rw [evalScalar_scalar1D, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [w₁, b₁, w₂, b₂, sub_eq_add_neg]

/-- **Algebraic representation obstruction for single-channel Ratio Nets**: no 1D `RatioNet`
can agree with the irreducible quadratic `x^2 + 1` on any nonempty open interval `(a, b)`.
Indeed, clearing denominators yields `numPoly1D = (X^2 + 1) * denPoly1D` in `ℝ[X]`, forcing the
complex root `I` of `X^2 + 1` to annihilate a real linear factor `w₁ r * X + b₁ r` and hence the
entire numerator. -/
theorem not_exists_scalar1D_eq_one_add_sq {a b : ℝ} (hab : a < b) :
    ¬ ∃ (p q : ℕ) (w₁ b₁ : Fin p → ℝ) (w₂ b₂ : Fin q → ℝ),
      ∀ x ∈ Set.Ioo a b, (scalar1D w₁ b₁ w₂ b₂).evalScalar rfl rfl x = x ^ 2 + 1 := by
  rintro ⟨p, q, w₁, b₁, w₂, b₂, hEq⟩
  let P : ℝ[X] := numPoly1D w₁ b₁
  let Q : ℝ[X] := denPoly1D w₂ b₂
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_Ioo.mpr hab
    have h0 := hEq x₀ hx₀
    rw [evalScalar_scalar1D_eq_poly, show Q.eval x₀ = 0 by simp [Q, hQ0], div_zero] at h0
    nlinarith [sq_nonneg x₀]
  have hsub_zero : P - (X ^ 2 + 1) * Q = 0 := by
    refine eq_zero_of_infinite_isRoot _ ?_
    have hinf : (Set.Ioo a b \ (Q.roots.toFinset : Set ℝ)).Infinite :=
      (Set.Ioo_infinite hab).sdiff Q.roots.toFinset.finite_toSet
    refine hinf.mono fun x hx ↦ ?_
    have hxIoo : x ∈ Set.Ioo a b := hx.1
    have hxQ : Q.eval x ≠ 0 :=
      fun hqx ↦ hx.2 (Multiset.mem_toFinset.mpr ((mem_roots hQ_ne).mpr hqx))
    have hval := hEq x hxIoo
    rw [evalScalar_scalar1D_eq_poly] at hval
    have hmul : P.eval x = (x ^ 2 + 1) * Q.eval x := (div_eq_iff hxQ).mp hval
    simp [P, Q, hmul]
  have hPQ : P = (X ^ 2 + 1) * Q := sub_eq_zero.mp hsub_zero
  have hmap := congrArg (Polynomial.eval Complex.I ∘ Polynomial.map (algebraMap ℝ ℂ)) hPQ
  have hI_sq : Complex.I ^ 2 + 1 = 0 := by simp
  have hP_I : (P.map (algebraMap ℝ ℂ)).eval Complex.I = 0 := by
    simpa [hI_sq] using hmap
  have hprod_I :
      ∏ r : Fin p, ((w₁ r : ℂ) * Complex.I + (b₁ r : ℂ)) = 0 := by
    simpa [P, numPoly1D, Polynomial.map_prod, eval_prod] using hP_I
  rw [Finset.prod_eq_zero_iff] at hprod_I
  obtain ⟨r₀, _, hr₀⟩ := hprod_I
  have hw0 : w₁ r₀ = 0 := by
    have him := congrArg Complex.im hr₀
    simpa using him
  have hb0 : b₁ r₀ = 0 := by
    have hre := congrArg Complex.re hr₀
    simpa [hw0] using hre
  have hP0 : P = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    simp [hw0, hb0]
  rw [hP0, zero_eq_mul] at hPQ
  rcases hPQ with hquad | hQ0
  · have hev := congrArg (Polynomial.eval (0 : ℝ)) hquad
    simp at hev
  · exact hQ_ne hQ0

/-- **Arbitrary-network quadratic obstruction**: no `RatioNet` with `Φ.inDim = 1` and
`Φ.outDim = 1` agrees with `x^2 + 1` on any nonempty open interval `(a, b)`. -/
theorem not_exists_evalScalar_eq_one_add_sq {a b : ℝ} (hab : a < b) :
    ¬ ∃ (Φ : RatioNet) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      ∀ x ∈ Set.Ioo a b, Φ.evalScalar hin hout x = x ^ 2 + 1 := by
  rintro ⟨Φ, hin, hout, hEq⟩
  obtain ⟨w₁, b₁, w₂, b₂, hscalar⟩ := Φ.evalScalar_eq_scalar1D hin hout
  exact not_exists_scalar1D_eq_one_add_sq hab
    ⟨Φ.numFactors, Φ.denFactors, w₁, b₁, w₂, b₂, fun x hx ↦ (hscalar x).symm.trans (hEq x hx)⟩

end RatioNet

end RatioNetPolynomials

/-! ### Hard-Constraint Boundary Trial Functions and Leibniz Calculus -/

section BoundaryTrial

/-- Boundary-vanishing polynomial multiplier `(x - a)^{M_a} * (b - x)^{M_b}` enforcing
homogeneous derivative conditions at the interval endpoints `a` and `b`. -/
@[expose]
def boundaryMultiplier (a b : ℝ) (Ma Mb : ℕ) (x : ℝ) : ℝ :=
  (x - a) ^ Ma * (b - x) ^ Mb

@[simp, grind =]
lemma boundaryMultiplier_self_left (a b : ℝ) {Ma : ℕ} (hMa : 0 < Ma) (Mb : ℕ) :
    boundaryMultiplier a b Ma Mb a = 0 := by
  simp [boundaryMultiplier, zero_pow hMa.ne']

@[simp, grind =]
lemma boundaryMultiplier_self_right (a b : ℝ) (Ma : ℕ) {Mb : ℕ} (hMb : 0 < Mb) :
    boundaryMultiplier a b Ma Mb b = 0 := by
  simp [boundaryMultiplier, zero_pow hMb.ne']

/-- Hard-constrained trial function `u(x) * (x - a)^{M_a} * (b - x)^{M_b} + g(x)` combining a
free approximant `u` with a boundary-interpolating function `g`. -/
@[expose]
def boundaryTrial (a b : ℝ) (Ma Mb : ℕ) (u g : ℝ → ℝ) (x : ℝ) : ℝ :=
  u x * boundaryMultiplier a b Ma Mb x + g x

@[simp, grind =]
lemma boundaryTrial_self_left (a b : ℝ) {Ma : ℕ} (hMa : 0 < Ma) (Mb : ℕ) (u g : ℝ → ℝ) :
    boundaryTrial a b Ma Mb u g a = g a := by
  simp [boundaryTrial, hMa]

@[simp, grind =]
lemma boundaryTrial_self_right (a b : ℝ) (Ma : ℕ) {Mb : ℕ} (hMb : 0 < Mb) (u g : ℝ → ℝ) :
    boundaryTrial a b Ma Mb u g b = g b := by
  simp [boundaryTrial, hMb]

/-- The polynomial boundary multiplier `boundaryMultiplier a b Ma Mb` is `ContDiff ℝ k` for every
regularity order `k : WithTop ℕ∞`. -/
@[fun_prop]
theorem contDiff_boundaryMultiplier (a b : ℝ) (Ma Mb : ℕ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (boundaryMultiplier a b Ma Mb) :=
  ((contDiff_id.sub contDiff_const).pow Ma).mul ((contDiff_const.sub contDiff_id).pow Mb)

/-- If `u` and `g` are `ContDiffAt ℝ k` at `x₀`, then so is `boundaryTrial a b Ma Mb u g`. -/
@[fun_prop]
theorem contDiffAt_boundaryTrial (a b : ℝ) (Ma Mb : ℕ) {u g : ℝ → ℝ} {k : WithTop ℕ∞}
    {x₀ : ℝ} (hu : ContDiffAt ℝ k u x₀) (hg : ContDiffAt ℝ k g x₀) :
    ContDiffAt ℝ k (boundaryTrial a b Ma Mb u g) x₀ :=
  (hu.mul (contDiff_boundaryMultiplier a b Ma Mb).contDiffAt).add hg

/-- If `u` and `g` are `ContDiffOn ℝ k` on `s`, then so is `boundaryTrial a b Ma Mb u g`. -/
@[fun_prop]
theorem contDiffOn_boundaryTrial (a b : ℝ) (Ma Mb : ℕ) {u g : ℝ → ℝ} {k : WithTop ℕ∞}
    {s : Set ℝ} (hu : ContDiffOn ℝ k u s) (hg : ContDiffOn ℝ k g s) :
    ContDiffOn ℝ k (boundaryTrial a b Ma Mb u g) s :=
  (hu.mul (contDiff_boundaryMultiplier a b Ma Mb).contDiffOn).add hg

/-- If `u` and `g` are `ContDiff ℝ k`, then so is `boundaryTrial a b Ma Mb u g`. -/
@[fun_prop]
theorem contDiff_boundaryTrial (a b : ℝ) (Ma Mb : ℕ) {u g : ℝ → ℝ} {k : WithTop ℕ∞}
    (hu : ContDiff ℝ k u) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (boundaryTrial a b Ma Mb u g) :=
  (hu.mul (contDiff_boundaryMultiplier a b Ma Mb)).add hg

/-- Exact `k`-th derivative of `(x - a)^M` at `x = a`: `M!` when `k = M`, and `0` otherwise. -/
theorem iteratedDeriv_pow_sub_self (k M : ℕ) (a : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ (x - a) ^ M) a = if k = M then (M.factorial : ℝ) else 0 := by
  have hshift : (fun x : ℝ ↦ (x - a) ^ M) = fun x : ℝ ↦ (fun z : ℝ ↦ z ^ M) (-a + x) := by
    ext x; ring_nf
  rw [hshift, iteratedDeriv_comp_const_add k (fun z : ℝ ↦ z ^ M) (-a)]
  simpa [neg_add_cancel] using (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := k) (m := M))

/-- Exact `k`-th derivative of `(b - x)^M` at `x = b`: `(-1)^k * M!` when `k = M`, and `0`
otherwise. -/
theorem iteratedDeriv_sub_pow_self (k M : ℕ) (b : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ (b - x) ^ M) b =
      (-1 : ℝ) ^ k * if k = M then (M.factorial : ℝ) else 0 := by
  have hneg : (fun x : ℝ ↦ (b - x) ^ M) = fun x : ℝ ↦ (fun z : ℝ ↦ (b + z) ^ M) (-x) := by
    ext x; ring_nf
  rw [hneg, iteratedDeriv_comp_neg k (fun z : ℝ ↦ (b + z) ^ M) b,
    iteratedDeriv_comp_const_add k (fun z : ℝ ↦ z ^ M) b]
  simpa [smul_eq_mul, add_neg_cancel] using
    congrArg ((-1 : ℝ) ^ k * ·) (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := k) (m := M))

/-- By the general Leibniz rule, multiplying any `C^k` function `f` by `(x - a)^M` annihilates
all derivatives of order `k < M` at `x = a`. -/
theorem iteratedDeriv_mul_pow_sub_eq_zero {f : ℝ → ℝ} {a : ℝ} {k M : ℕ}
    (hkM : k < M) (hf : ContDiffAt ℝ k f a) :
    iteratedDeriv k (fun x ↦ f x * (x - a) ^ M) a = 0 := by
  have hpow : ContDiffAt ℝ k (fun x : ℝ ↦ (x - a) ^ M) a :=
    ((contDiff_id.sub contDiff_const).pow M).contDiffAt
  rw [iteratedDeriv_fun_mul hf hpow]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hne : k - i ≠ M := by omega
  simp [iteratedDeriv_pow_sub_self (k - i) M a, hne]

/-- By the general Leibniz rule, multiplying any `C^k` function `f` by `(b - x)^M` annihilates
all derivatives of order `k < M` at `x = b`. -/
theorem iteratedDeriv_mul_sub_pow_eq_zero {f : ℝ → ℝ} {b : ℝ} {k M : ℕ}
    (hkM : k < M) (hf : ContDiffAt ℝ k f b) :
    iteratedDeriv k (fun x ↦ f x * (b - x) ^ M) b = 0 := by
  have hpow : ContDiffAt ℝ k (fun x : ℝ ↦ (b - x) ^ M) b :=
    ((contDiff_const.sub contDiff_id).pow M).contDiffAt
  rw [iteratedDeriv_fun_mul hf hpow]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hne : k - i ≠ M := by omega
  simp [iteratedDeriv_sub_pow_self (k - i) M b, hne]

private lemma iteratedDeriv_boundaryTrial_left_eq (a b : ℝ) (k Ma Mb : ℕ)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ k u a) (hg : ContDiffAt ℝ k g a) :
    iteratedDeriv k (boundaryTrial a b Ma Mb u g) a =
      iteratedDeriv k g a +
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (fun x ↦ u x * (b - x) ^ Mb) a *
            (if k - i = Ma then (Ma.factorial : ℝ) else 0) := by
  have hprod : ContDiffAt ℝ k (fun x ↦ u x * (b - x) ^ Mb) a :=
    hu.mul ((contDiff_const.sub contDiff_id).pow Mb).contDiffAt
  have hpow : ContDiffAt ℝ k (fun x : ℝ ↦ (x - a) ^ Ma) a :=
    ((contDiff_id.sub contDiff_const).pow Ma).contDiffAt
  have hrewrite :
      (fun x ↦ u x * boundaryMultiplier a b Ma Mb x + g x) =
        fun x ↦ (u x * (b - x) ^ Mb) * (x - a) ^ Ma + g x := by
    ext x; simp only [boundaryMultiplier]; ring
  change iteratedDeriv k (fun x ↦ u x * boundaryMultiplier a b Ma Mb x + g x) a = _
  rw [hrewrite, iteratedDeriv_fun_add (hprod.mul hpow) hg, iteratedDeriv_fun_mul hprod hpow,
    add_comm]
  simp only [iteratedDeriv_pow_sub_self]

private lemma iteratedDeriv_boundaryTrial_right_eq (a b : ℝ) (k Ma Mb : ℕ)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ k u b) (hg : ContDiffAt ℝ k g b) :
    iteratedDeriv k (boundaryTrial a b Ma Mb u g) b =
      iteratedDeriv k g b +
        ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i (fun x ↦ u x * (x - a) ^ Ma) b *
            ((-1 : ℝ) ^ (k - i) * if k - i = Mb then (Mb.factorial : ℝ) else 0) := by
  have hprod : ContDiffAt ℝ k (fun x ↦ u x * (x - a) ^ Ma) b :=
    hu.mul ((contDiff_id.sub contDiff_const).pow Ma).contDiffAt
  have hpow : ContDiffAt ℝ k (fun x : ℝ ↦ (b - x) ^ Mb) b :=
    ((contDiff_const.sub contDiff_id).pow Mb).contDiffAt
  have hrewrite :
      (fun x ↦ u x * boundaryMultiplier a b Ma Mb x + g x) =
        fun x ↦ (u x * (x - a) ^ Ma) * (b - x) ^ Mb + g x := by
    ext x; simp only [boundaryMultiplier]; ring
  change iteratedDeriv k (fun x ↦ u x * boundaryMultiplier a b Ma Mb x + g x) b = _
  rw [hrewrite, iteratedDeriv_fun_add (hprod.mul hpow) hg, iteratedDeriv_fun_mul hprod hpow,
    add_comm]
  simp only [iteratedDeriv_sub_pow_self]

/-- **Left-endpoint boundary preservation**: if `k < M_a` (i.e. `M_a ≥ k + 1`) and both `u` and `g`
are `ContDiffAt ℝ k` at `a`, then `boundaryTrial a b M_a M_b u g` matches the `k`-th derivative
of `g` at `a`. -/
theorem iteratedDeriv_boundaryTrial_left (a b : ℝ) {k Ma Mb : ℕ} (hkMa : k < Ma)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ k u a) (hg : ContDiffAt ℝ k g a) :
    iteratedDeriv k (boundaryTrial a b Ma Mb u g) a = iteratedDeriv k g a := by
  rw [iteratedDeriv_boundaryTrial_left_eq a b k Ma Mb hu hg, Finset.sum_eq_zero, add_zero]
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hne : k - i ≠ Ma := by omega
  simp [hne]

/-- **Right-endpoint boundary preservation**: if `k < M_b` (i.e. `M_b ≥ k + 1`) and both `u` and `g`
are `ContDiffAt ℝ k` at `b`, then `boundaryTrial a b M_a M_b u g` matches the `k`-th derivative
of `g` at `b`. -/
theorem iteratedDeriv_boundaryTrial_right (a b : ℝ) {k Ma Mb : ℕ} (hkMb : k < Mb)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ k u b) (hg : ContDiffAt ℝ k g b) :
    iteratedDeriv k (boundaryTrial a b Ma Mb u g) b = iteratedDeriv k g b := by
  rw [iteratedDeriv_boundaryTrial_right_eq a b k Ma Mb hu hg, Finset.sum_eq_zero, add_zero]
  intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hne : k - i ≠ Mb := by omega
  simp [hne]

/-- **Exact left-endpoint derivative at the multiplier exponent `k = M_a`**:
`iteratedDeriv M_a (boundaryTrial a b M_a M_b u g) a =
  iteratedDeriv M_a g a + M_a! * (b - a)^{M_b} * u a`.
In particular, choosing `M_a` equal to the highest boundary derivative order `d_a` fails to
preserve `g^{(d_a)}(a)` whenever `a ≠ b` and `u a ≠ 0`. -/
theorem iteratedDeriv_boundaryTrial_left_eq_at_exponent (a b : ℝ) (Ma Mb : ℕ)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ Ma u a) (hg : ContDiffAt ℝ Ma g a) :
    iteratedDeriv Ma (boundaryTrial a b Ma Mb u g) a =
      iteratedDeriv Ma g a + (Ma.factorial : ℝ) * (b - a) ^ Mb * u a := by
  rw [iteratedDeriv_boundaryTrial_left_eq a b Ma Ma Mb hu hg, Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      ↓reduceIte]
    ring
  · intro i hi hi0
    have hiMa : i ≤ Ma := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : Ma - i ≠ Ma := by omega
    simp [hne]
  · simp

/-- **Sharpness of the exponent strict inequality `k < M_a`**: at `k = M_a`, whenever `a ≠ b` and
`u a ≠ 0`, `boundaryTrial a b M_a M_b u g` fails to preserve `g^{(M_a)}(a)`. -/
theorem iteratedDeriv_boundaryTrial_left_ne_at_exponent {a b : ℝ} (hab : a ≠ b) (Ma Mb : ℕ)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ Ma u a) (hg : ContDiffAt ℝ Ma g a) (hua : u a ≠ 0) :
    iteratedDeriv Ma (boundaryTrial a b Ma Mb u g) a ≠ iteratedDeriv Ma g a := by
  rw [iteratedDeriv_boundaryTrial_left_eq_at_exponent a b Ma Mb hu hg]
  have hfac : (Ma.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero Ma)
  have hba : (b - a) ^ Mb ≠ 0 := pow_ne_zero Mb (sub_ne_zero.mpr hab.symm)
  intro h
  have hzero : (Ma.factorial : ℝ) * (b - a) ^ Mb * u a = 0 := by linarith
  rcases mul_eq_zero.mp hzero with hmul | hu0
  · rcases mul_eq_zero.mp hmul with hf | hb
    · exact hfac hf
    · exact hba hb
  · exact hua hu0

/-- **Exact right-endpoint derivative at the multiplier exponent `k = M_b`**:
`iteratedDeriv M_b (boundaryTrial a b M_a M_b u g) b =
  iteratedDeriv M_b g b + (-1)^{M_b} * M_b! * (b - a)^{M_a} * u b`. -/
theorem iteratedDeriv_boundaryTrial_right_eq_at_exponent (a b : ℝ) (Ma Mb : ℕ)
    {u g : ℝ → ℝ} (hu : ContDiffAt ℝ Mb u b) (hg : ContDiffAt ℝ Mb g b) :
    iteratedDeriv Mb (boundaryTrial a b Ma Mb u g) b =
      iteratedDeriv Mb g b + (-1 : ℝ) ^ Mb * (Mb.factorial : ℝ) * (b - a) ^ Ma * u b := by
  rw [iteratedDeriv_boundaryTrial_right_eq a b Mb Ma Mb hu hg, Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      ↓reduceIte]
    ring
  · intro i hi hi0
    have hiMb : i ≤ Mb := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : Mb - i ≠ Mb := by omega
    simp [hne]
  · simp

/-- **Hard-constrained collocation loss characterization**: on any nonempty finite collocation
grid `pts : ι → ℝ`, if `u` and `g` are `C^k` at `a` and `b` with `k < M_a` and `k < M_b`, then
vanishing of `physicsLoss D 0 pts (boundaryTrial a b M_a M_b u g)` holds if and only if
`boundaryTrial a b M_a M_b u g` solves `D y (pts i) = 0` at every collocation point while
automatically matching `g^{(k)}(a)` and `g^{(k)}(b)`. -/
theorem physicsLoss_boundaryTrial_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : (ℝ → ℝ) → ℝ → ℝ) (pts : ι → ℝ) (a b : ℝ) {k Ma Mb : ℕ}
    (hkMa : k < Ma) (hkMb : k < Mb) {u g : ℝ → ℝ}
    (hua : ContDiffAt ℝ k u a) (hga : ContDiffAt ℝ k g a)
    (hub : ContDiffAt ℝ k u b) (hgb : ContDiffAt ℝ k g b) :
    physicsLoss D 0 pts (boundaryTrial a b Ma Mb u g) = 0 ↔
      (∀ i : ι, D (boundaryTrial a b Ma Mb u g) (pts i) = 0) ∧
      iteratedDeriv k (boundaryTrial a b Ma Mb u g) a = iteratedDeriv k g a ∧
      iteratedDeriv k (boundaryTrial a b Ma Mb u g) b = iteratedDeriv k g b := by
  rw [physicsLoss_eq_zero_iff]
  simp [iteratedDeriv_boundaryTrial_left a b hkMa hua hga,
    iteratedDeriv_boundaryTrial_right a b hkMb hub hgb]

end BoundaryTrial

end PaperLib.NeuralNetwork

end
