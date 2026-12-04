module

public import PaperLib.NumericalAnalysis.NeuralNetwork.ReluArithmetic
public import PaperLib.NumericalAnalysis.NeuralNetwork.TanhApproximation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Rational Activation Functions and Rational Neural Network Architectures

This module formalizes univariate rational activation functions
(`NeuralNetwork.RationalActivation`) and feedforward rational neural network layers, chains, and
bundled architectures (`NeuralNetwork.RationalLayer`, `NeuralNetwork.RationalANNChain`,
`NeuralNetwork.RationalANN`) under standard Lean axioms:

1. **Univariate rational activations (`NeuralNetwork.RationalActivation`)**: pairs of real
   polynomials `numPoly` (degree `≤ numDeg`) and `denPoly` (degree `≤ denDeg`) with evaluation
   `eval x = numPoly.eval x / denPoly.eval x`, non-vanishing predicate `PoleFreeOn`, parameter
   count `numDeg + denDeg + 2`, degree bound `max numDeg denDeg`, canonical instances (`ofPoly`,
   `recipSq`, `scaledRecipSq`, `universalCubeRecip`, `doubleAngle`, `idAct`, `sqAct`, `recipAct`,
   `powInvAct`), `C^∞` regularity (`contDiffOn_eval`), quotient derivatives (`hasDerivAt_eval`),
   and quantitative Lipschitz bounds on compact intervals (`exists_lipschitzOn_eval_Icc`).
2. **Sparse affine parameter counts and rational layers**: nonzero weight-and-bias counting
   (`NeuralNetwork.AffineLayer.nonzeroParamCount`, imported from `TanhApproximation`) bounded by
   dense parameter counts, together with `NeuralNetwork.RationalLayer`, shared-activation layers,
   affine precomposition `prependAffine`, dimension transport `cast`, and `ContDiffAt` regularity.
3. **Rational chains and bundled networks (`NeuralNetwork.RationalANNChain`,
   `NeuralNetwork.RationalANN`)**: nonempty chains terminating in an output `AffineLayer`,
   structural invariants (`length`, `hiddenLength`, `dims`, `hiddenDim`, `dimAt`,
   `maxHiddenWidth`, `maxNumDeg`, `maxDenDeg`, `maxActDeg`, `affineParamCount`, `actParamCount`,
   `paramCount`, `nonzeroAffineParamCount`, `nonzeroParamCount`, `HasPosDims`), forward
   non-vanishing (`WellDefinedAt`, `WellDefinedOn`), `C^∞` smoothness (`contDiffOn_realize`),
   affine constructors (`single`, `affine`, `scalarAffine`), and conversion `ofANN` from `ANN`s.

## Main declarations

- **Univariate rational activations**: `NeuralNetwork.RationalActivation`,
  `NeuralNetwork.RationalActivation.numPoly`, `NeuralNetwork.RationalActivation.denPoly`,
  `NeuralNetwork.RationalActivation.eval`, `NeuralNetwork.RationalActivation.PoleFreeOn`,
  `NeuralNetwork.RationalActivation.paramCount`, `NeuralNetwork.RationalActivation.degreeBound`,
  `NeuralNetwork.RationalActivation.ofPoly`, `NeuralNetwork.RationalActivation.recipSq`,
  `NeuralNetwork.RationalActivation.scaledRecipSq`,
  `NeuralNetwork.RationalActivation.universalCubeRecip`,
  `NeuralNetwork.RationalActivation.doubleAngle`, `NeuralNetwork.RationalActivation.idAct`,
  `NeuralNetwork.RationalActivation.sqAct`, `NeuralNetwork.RationalActivation.recipAct`,
  `NeuralNetwork.RationalActivation.powInvAct`,
  `NeuralNetwork.RationalActivation.contDiffAt_eval`,
  `NeuralNetwork.RationalActivation.contDiffOn_eval`,
  `NeuralNetwork.RationalActivation.derivEval`,
  `NeuralNetwork.RationalActivation.hasDerivAt_eval`,
  `NeuralNetwork.RationalActivation.lipschitzOnWith_eval_Icc_of_le`,
  `NeuralNetwork.RationalActivation.exists_lipschitzOn_eval_Icc`.
- **Rational layers, chains, and bundled networks**:
  `NeuralNetwork.AffineLayer.nonzeroParamCount_one_zero`, `NeuralNetwork.RationalLayer`,
  `NeuralNetwork.RationalLayer.shared`, `NeuralNetwork.RationalLayer.eval`,
  `NeuralNetwork.RationalLayer.WellDefinedAt`, `NeuralNetwork.RationalLayer.paramCount`,
  `NeuralNetwork.RationalLayer.nonzeroParamCount`, `NeuralNetwork.RationalLayer.prependAffine`,
  `NeuralNetwork.RationalANNChain`, `NeuralNetwork.RationalANN`,
  `NeuralNetwork.RationalANN.single`, `NeuralNetwork.RationalANN.affine`,
  `NeuralNetwork.RationalANN.scalarAffine`, `NeuralNetwork.RationalANN.nonzeroParamCount`,
  `NeuralNetwork.RationalANN.nonzeroParamCount_le_paramCount`,
  `NeuralNetwork.RationalANN.WellDefinedOn`, `NeuralNetwork.RationalANN.realize`,
  `NeuralNetwork.RationalANN.realizeAt`, `NeuralNetwork.RationalANN.realizeScalar`,
  `NeuralNetwork.RationalANN.contDiffOn_realize`, `NeuralNetwork.RationalANN.ofANN`.
-/

public section

open scoped BigOperators NNReal

namespace NeuralNetwork

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private lemma contDiff_poly_eval (p : Polynomial ℝ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (fun x : ℝ ↦ p.eval x) := by
  have hfun : (fun x : ℝ ↦ p.eval x) =
      fun x : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i :=
    funext fun x ↦ p.eval_eq_sum_range x
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

/-! ### Univariate Rational Activation Functions -/

section UnivariateRationalActivation

/-- A univariate rational activation function `x ↦ P(x) / Q(x)` represented by explicit
numerator and denominator degree bounds and coefficient arrays. -/
@[ext]
structure RationalActivation where
  /-- Degree bound `d_P` of the numerator polynomial. -/
  numDeg : ℕ
  /-- Degree bound `d_Q` of the denominator polynomial. -/
  denDeg : ℕ
  /-- Numerator polynomial coefficients `a_0, ..., a_{d_P}`. -/
  numCoeff : Fin (numDeg + 1) → ℝ
  /-- Denominator polynomial coefficients `b_0, ..., b_{d_Q}`. -/
  denCoeff : Fin (denDeg + 1) → ℝ

namespace RationalActivation

/-- Numerator polynomial `∑_{i=0}^{d_P} a_i X^i ∈ ℝ[X]` of a `RationalActivation`. -/
noncomputable def numPoly (r : RationalActivation) : Polynomial ℝ :=
  ∑ i : Fin (r.numDeg + 1), Polynomial.C (r.numCoeff i) * Polynomial.X ^ (i : ℕ)

/-- Denominator polynomial `∑_{i=0}^{d_Q} b_i X^i ∈ ℝ[X]` of a `RationalActivation`. -/
noncomputable def denPoly (r : RationalActivation) : Polynomial ℝ :=
  ∑ i : Fin (r.denDeg + 1), Polynomial.C (r.denCoeff i) * Polynomial.X ^ (i : ℕ)

lemma numPoly_def (r : RationalActivation) :
    r.numPoly =
      ∑ i : Fin (r.numDeg + 1), Polynomial.C (r.numCoeff i) * Polynomial.X ^ (i : ℕ) := by rfl
lemma denPoly_def (r : RationalActivation) :
    r.denPoly =
      ∑ i : Fin (r.denDeg + 1), Polynomial.C (r.denCoeff i) * Polynomial.X ^ (i : ℕ) := by rfl

@[grind =] lemma eval_numPoly (r : RationalActivation) (x : ℝ) :
    r.numPoly.eval x = ∑ i : Fin (r.numDeg + 1), r.numCoeff i * x ^ (i : ℕ) := by
  rw [numPoly, eval_finset_sum]; simp

@[grind =] lemma eval_denPoly (r : RationalActivation) (x : ℝ) :
    r.denPoly.eval x = ∑ i : Fin (r.denDeg + 1), r.denCoeff i * x ^ (i : ℕ) := by
  rw [denPoly, eval_finset_sum]; simp

/-- The natural degree of `r.numPoly` is at most `r.numDeg`. -/
theorem natDegree_numPoly_le (r : RationalActivation) : r.numPoly.natDegree ≤ r.numDeg :=
  Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
    le_trans (Polynomial.natDegree_C_mul_X_pow_le (r.numCoeff i) (i : ℕ))
      (Nat.lt_succ_iff.mp i.isLt)

/-- The natural degree of `r.denPoly` is at most `r.denDeg`. -/
theorem natDegree_denPoly_le (r : RationalActivation) : r.denPoly.natDegree ≤ r.denDeg :=
  Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
    le_trans (Polynomial.natDegree_C_mul_X_pow_le (r.denCoeff i) (i : ℕ))
      (Nat.lt_succ_iff.mp i.isLt)

/-- Real scalar evaluation `x ↦ r.numPoly.eval x / r.denPoly.eval x`. -/
noncomputable def eval (r : RationalActivation) (x : ℝ) : ℝ :=
  r.numPoly.eval x / r.denPoly.eval x

lemma eval_def (r : RationalActivation) (x : ℝ) :
    r.eval x = r.numPoly.eval x / r.denPoly.eval x := by rfl

/-- Predicate asserting that `r.denPoly` has no zeros on `s : Set ℝ`. -/
def PoleFreeOn (r : RationalActivation) (s : Set ℝ) : Prop :=
  ∀ x ∈ s, r.denPoly.eval x ≠ 0

lemma poleFreeOn_def (r : RationalActivation) (s : Set ℝ) :
    r.PoleFreeOn s ↔ ∀ x ∈ s, r.denPoly.eval x ≠ 0 := by rfl
lemma PoleFreeOn.mono {r : RationalActivation} {s t : Set ℝ}
    (hp : r.PoleFreeOn t) (hst : s ⊆ t) : r.PoleFreeOn s := fun x hx ↦ hp x (hst hx)

/-- Total number of stored scalar parameters `r.numDeg + r.denDeg + 2`. -/
def paramCount (r : RationalActivation) : ℕ := r.numDeg + r.denDeg + 2

@[simp, grind =] lemma paramCount_eq (r : RationalActivation) :
    r.paramCount = r.numDeg + r.denDeg + 2 := by rfl
lemma two_le_paramCount (r : RationalActivation) : 2 ≤ r.paramCount := by
  rw [paramCount_eq]; omega

/-- Maximum degree bound `max r.numDeg r.denDeg` of a `RationalActivation`. -/
def degreeBound (r : RationalActivation) : ℕ := max r.numDeg r.denDeg

@[simp, grind =] lemma degreeBound_eq (r : RationalActivation) :
    r.degreeBound = max r.numDeg r.denDeg := by rfl
lemma natDegree_numPoly_le_degreeBound (r : RationalActivation) :
    r.numPoly.natDegree ≤ r.degreeBound := le_trans r.natDegree_numPoly_le (le_max_left _ _)
lemma natDegree_denPoly_le_degreeBound (r : RationalActivation) :
    r.denPoly.natDegree ≤ r.degreeBound := le_trans r.natDegree_denPoly_le (le_max_right _ _)

/-- Embed any real polynomial `p : ℝ[X]` as a `RationalActivation` with denominator `1`. -/
noncomputable def ofPoly (p : Polynomial ℝ) : RationalActivation where
  numDeg := p.natDegree; denDeg := 0; numCoeff i := p.coeff i; denCoeff _ := 1
@[simp, grind =] lemma numDeg_ofPoly (p : Polynomial ℝ) : (ofPoly p).numDeg = p.natDegree := by
  rfl
@[simp, grind =] lemma denDeg_ofPoly (p : Polynomial ℝ) : (ofPoly p).denDeg = 0 := by rfl
/-- The numerator polynomial of `ofPoly p` equals `p`. -/
@[simp, grind =] theorem numPoly_ofPoly (p : Polynomial ℝ) : (ofPoly p).numPoly = p := by
  unfold numPoly ofPoly; dsimp only
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  exact (Polynomial.as_sum_range_C_mul_X_pow p).symm
/-- The denominator polynomial of `ofPoly p` equals `1`. -/
@[simp, grind =] theorem denPoly_ofPoly (p : Polynomial ℝ) : (ofPoly p).denPoly = 1 := by
  unfold denPoly ofPoly; simp
/-- Evaluating `ofPoly p` agrees everywhere with `p.eval`. -/
@[simp, grind =] theorem eval_ofPoly (p : Polynomial ℝ) (x : ℝ) :
    (ofPoly p).eval x = p.eval x := by simp [eval_def]
/-- Every polynomial activation `ofPoly p` is pole-free on every subset `s ⊆ ℝ`. -/
theorem poleFreeOn_ofPoly (p : Polynomial ℝ) (s : Set ℝ) : (ofPoly p).PoleFreeOn s := by
  intro x _; simp

/-- Pole-free rational activation `x ↦ 1 / (x^2 + η^2)` of degree `(0, 2)`. -/
def recipSq (η : ℝ) : RationalActivation where
  numDeg := 0; denDeg := 2; numCoeff := ![1]; denCoeff := ![η ^ 2, 0, 1]
@[simp, grind =] lemma numDeg_recipSq (η : ℝ) : (recipSq η).numDeg = 0 := by rfl
@[simp, grind =] lemma denDeg_recipSq (η : ℝ) : (recipSq η).denDeg = 2 := by rfl
@[simp, grind =] lemma eval_denPoly_recipSq (η x : ℝ) :
    (recipSq η).denPoly.eval x = x ^ 2 + η ^ 2 := by
  rw [eval_denPoly]; unfold recipSq; dsimp only; rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two, Matrix.cons_val_zero, pow_zero, mul_one,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul,
    add_zero, one_mul]; ring
/-- Evaluation formula `(recipSq η).eval x = 1 / (x^2 + η^2)`. -/
@[simp, grind =] theorem eval_recipSq (η x : ℝ) : (recipSq η).eval x = 1 / (x ^ 2 + η ^ 2) := by
  rw [eval_def, eval_denPoly_recipSq, eval_numPoly]; unfold recipSq; simp
/-- Whenever `η ≠ 0`, `recipSq η` is pole-free on any `s ⊆ ℝ`. -/
theorem poleFreeOn_recipSq {η : ℝ} (hη : η ≠ 0) (s : Set ℝ) : (recipSq η).PoleFreeOn s := by
  intro x _; rw [eval_denPoly_recipSq]; positivity
/-- Positive witness: `recipSq 1` is pole-free on all of `ℝ`. -/
theorem poleFreeOn_recipSq_one_univ : (recipSq 1).PoleFreeOn Set.univ :=
  poleFreeOn_recipSq one_ne_zero Set.univ

/-- Scaled inverse-quadratic activation `x ↦ η^2 / (x^2 + η^2)` of degree `(0, 2)`, mapping
`ℝ` into `[0, 1]`. -/
def scaledRecipSq (η : ℝ) : RationalActivation where
  numDeg := 0; denDeg := 2; numCoeff := ![η ^ 2]; denCoeff := ![η ^ 2, 0, 1]
@[simp, grind =] lemma numDeg_scaledRecipSq (η : ℝ) : (scaledRecipSq η).numDeg = 0 := by rfl
@[simp, grind =] lemma denDeg_scaledRecipSq (η : ℝ) : (scaledRecipSq η).denDeg = 2 := by rfl
@[simp, grind =] lemma eval_denPoly_scaledRecipSq (η x : ℝ) :
    (scaledRecipSq η).denPoly.eval x = x ^ 2 + η ^ 2 := by
  rw [eval_denPoly]; unfold scaledRecipSq; dsimp only; rw [Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two, Matrix.cons_val_zero, pow_zero, mul_one,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, zero_mul,
    add_zero, one_mul]; ring
/-- Evaluation formula `(scaledRecipSq η).eval x = η^2 / (x^2 + η^2)`. -/
@[simp, grind =] theorem eval_scaledRecipSq (η x : ℝ) :
    (scaledRecipSq η).eval x = η ^ 2 / (x ^ 2 + η ^ 2) := by
  rw [eval_def, eval_denPoly_scaledRecipSq, eval_numPoly]; unfold scaledRecipSq; simp
/-- Whenever `η ≠ 0`, `scaledRecipSq η` is pole-free on any `s ⊆ ℝ`. -/
theorem poleFreeOn_scaledRecipSq {η : ℝ} (hη : η ≠ 0) (s : Set ℝ) :
    (scaledRecipSq η).PoleFreeOn s := by
  intro x _; rw [eval_denPoly_scaledRecipSq]; positivity
lemma eval_scaledRecipSq_nonneg (η x : ℝ) : 0 ≤ (scaledRecipSq η).eval x := by
  rw [eval_scaledRecipSq]; positivity
lemma eval_scaledRecipSq_le_one (η x : ℝ) : (scaledRecipSq η).eval x ≤ 1 := by
  rw [eval_scaledRecipSq]; exact div_le_one_of_le₀ (by linarith [sq_nonneg x]) (by positivity)
/-- For every `η, x : ℝ`, `(scaledRecipSq η).eval x` lies in `[0, 1]`. -/
theorem eval_scaledRecipSq_mem_Icc (η x : ℝ) :
    (scaledRecipSq η).eval x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨eval_scaledRecipSq_nonneg η x, eval_scaledRecipSq_le_one η x⟩

/-- Universal rational activation `x ↦ (x^3 + x^2 - 1) / x` of degree `(3, 1)`. -/
def universalCubeRecip : RationalActivation where
  numDeg := 3; denDeg := 1; numCoeff := ![-1, 0, 1, 1]; denCoeff := ![0, 1]
@[simp, grind =] lemma numDeg_universalCubeRecip : universalCubeRecip.numDeg = 3 := by rfl
@[simp, grind =] lemma denDeg_universalCubeRecip : universalCubeRecip.denDeg = 1 := by rfl
@[simp, grind =] lemma eval_denPoly_universalCubeRecip (x : ℝ) :
    universalCubeRecip.denPoly.eval x = x := by
  rw [eval_denPoly]; unfold universalCubeRecip; dsimp only; rw [Fin.sum_univ_two]; simp
/-- Evaluation formula `universalCubeRecip.eval x = (x^3 + x^2 - 1) / x`. -/
@[simp, grind =] theorem eval_universalCubeRecip (x : ℝ) :
    universalCubeRecip.eval x = (x ^ 3 + x ^ 2 - 1) / x := by
  rw [eval_def, eval_denPoly_universalCubeRecip, eval_numPoly]
  unfold universalCubeRecip; dsimp only; rw [Fin.sum_univ_four]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two, h3, Matrix.cons_val_zero, pow_zero,
    mul_one, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons,
    Matrix.head_cons, zero_mul, add_zero, one_mul]; ring
/-- `universalCubeRecip` is pole-free on `s` iff `0 ∉ s`. -/
theorem poleFreeOn_universalCubeRecip_iff (s : Set ℝ) :
    universalCubeRecip.PoleFreeOn s ↔ (0 : ℝ) ∉ s := by
  simp only [PoleFreeOn, eval_denPoly_universalCubeRecip]
  exact ⟨fun h h0 ↦ h 0 h0 rfl, fun h x hx h0 ↦ h (h0 ▸ hx)⟩
/-- Negative witness: `universalCubeRecip` is not pole-free on `Set.univ`. -/
theorem not_poleFreeOn_universalCubeRecip_univ :
    ¬ universalCubeRecip.PoleFreeOn Set.univ := by rw [poleFreeOn_universalCubeRecip_iff]; simp

/-- Bounded globally pole-free rational activation `x ↦ 2 * x / (1 + x^2)` of degree `(1, 2)`. -/
def doubleAngle : RationalActivation where
  numDeg := 1; denDeg := 2; numCoeff := ![0, 2]; denCoeff := ![1, 0, 1]
@[simp, grind =] lemma numDeg_doubleAngle : doubleAngle.numDeg = 1 := by rfl
@[simp, grind =] lemma denDeg_doubleAngle : doubleAngle.denDeg = 2 := by rfl
@[simp, grind =] lemma eval_denPoly_doubleAngle (x : ℝ) :
    doubleAngle.denPoly.eval x = 1 + x ^ 2 := by
  rw [eval_denPoly]; unfold doubleAngle; dsimp only; rw [Fin.sum_univ_three]; simp
/-- Evaluation formula `doubleAngle.eval x = 2 * x / (1 + x^2)`. -/
@[simp, grind =] theorem eval_doubleAngle (x : ℝ) :
    doubleAngle.eval x = 2 * x / (1 + x ^ 2) := by
  rw [eval_def, eval_denPoly_doubleAngle, eval_numPoly]
  unfold doubleAngle; dsimp only; rw [Fin.sum_univ_two]; simp
/-- `doubleAngle` is pole-free on every subset `s ⊆ ℝ`. -/
theorem poleFreeOn_doubleAngle (s : Set ℝ) : doubleAngle.PoleFreeOn s := by
  intro x _; rw [eval_denPoly_doubleAngle]; positivity

/-- Identity rational activation `x ↦ x` of numerator degree `1` and denominator degree `0`. -/
def idAct : RationalActivation where
  numDeg := 1; denDeg := 0; numCoeff := ![0, 1]; denCoeff := ![1]
@[simp, grind =] lemma numDeg_idAct : idAct.numDeg = 1 := by rfl
@[simp, grind =] lemma denDeg_idAct : idAct.denDeg = 0 := by rfl
@[simp, grind =] lemma eval_denPoly_idAct (x : ℝ) : idAct.denPoly.eval x = 1 := by
  rw [eval_denPoly]; unfold idAct; simp
/-- Evaluation formula `idAct.eval x = x`. -/
@[simp, grind =] theorem eval_idAct (x : ℝ) : idAct.eval x = x := by
  rw [eval_def, eval_denPoly_idAct, eval_numPoly]; unfold idAct; dsimp only
  rw [Fin.sum_univ_two]; simp
/-- `idAct` is pole-free on every subset `s ⊆ ℝ`. -/
theorem poleFreeOn_idAct (s : Set ℝ) : idAct.PoleFreeOn s := by
  intro x _; rw [eval_denPoly_idAct]; exact one_ne_zero
instance : Inhabited RationalActivation := ⟨idAct⟩

/-- Squaring rational activation `x ↦ x^2` of numerator degree `2` and denominator degree `0`. -/
def sqAct : RationalActivation where
  numDeg := 2; denDeg := 0; numCoeff := ![0, 0, 1]; denCoeff := ![1]
@[simp, grind =] lemma numDeg_sqAct : sqAct.numDeg = 2 := by rfl
@[simp, grind =] lemma denDeg_sqAct : sqAct.denDeg = 0 := by rfl
@[simp, grind =] lemma eval_denPoly_sqAct (x : ℝ) : sqAct.denPoly.eval x = 1 := by
  rw [eval_denPoly]; unfold sqAct; simp
/-- Evaluation formula `sqAct.eval x = x^2`. -/
@[simp, grind =] theorem eval_sqAct (x : ℝ) : sqAct.eval x = x ^ 2 := by
  rw [eval_def, eval_denPoly_sqAct, eval_numPoly]; unfold sqAct; dsimp only
  rw [Fin.sum_univ_three]; simp
/-- `sqAct` is pole-free on every subset `s ⊆ ℝ`. -/
theorem poleFreeOn_sqAct (s : Set ℝ) : sqAct.PoleFreeOn s := by
  intro x _; rw [eval_denPoly_sqAct]; exact one_ne_zero

/-- Reciprocal rational activation `x ↦ 1 / x` of numerator degree `0` and denominator
degree `1`. -/
def recipAct : RationalActivation where
  numDeg := 0; denDeg := 1; numCoeff := ![1]; denCoeff := ![0, 1]
@[simp, grind =] lemma numDeg_recipAct : recipAct.numDeg = 0 := by rfl
@[simp, grind =] lemma denDeg_recipAct : recipAct.denDeg = 1 := by rfl
@[simp, grind =] lemma eval_denPoly_recipAct (x : ℝ) : recipAct.denPoly.eval x = x := by
  rw [eval_denPoly]; unfold recipAct; dsimp only; rw [Fin.sum_univ_two]; simp
/-- Evaluation formula `recipAct.eval x = 1 / x`. -/
@[simp, grind =] theorem eval_recipAct (x : ℝ) : recipAct.eval x = 1 / x := by
  rw [eval_def, eval_denPoly_recipAct, eval_numPoly]; unfold recipAct; simp
lemma poleFreeOn_recipAct_iff (s : Set ℝ) : recipAct.PoleFreeOn s ↔ (0 : ℝ) ∉ s := by
  simp only [PoleFreeOn, eval_denPoly_recipAct]
  exact ⟨fun h h0 ↦ h 0 h0 rfl, fun h x hx h0 ↦ h (h0 ▸ hx)⟩
/-- `recipAct` is pole-free on `{x : ℝ | x ≠ 0}`. -/
theorem poleFreeOn_recipAct : recipAct.PoleFreeOn {x : ℝ | x ≠ 0} := by
  intro x hx; rw [eval_denPoly_recipAct]; exact hx

/-- Reciprocal-power rational activation `x ↦ 1 / x^k` of degree `(0, k)`. -/
def powInvAct (k : ℕ) : RationalActivation where
  numDeg := 0; denDeg := k; numCoeff := ![1]; denCoeff i := if i = Fin.last k then 1 else 0
@[simp, grind =] lemma numDeg_powInvAct (k : ℕ) : (powInvAct k).numDeg = 0 := by rfl
@[simp, grind =] lemma denDeg_powInvAct (k : ℕ) : (powInvAct k).denDeg = k := by rfl
@[simp, grind =] lemma eval_denPoly_powInvAct (k : ℕ) (x : ℝ) :
    (powInvAct k).denPoly.eval x = x ^ k := by
  rw [eval_denPoly]; unfold powInvAct; dsimp only; simp
/-- Evaluation formula `(powInvAct k).eval x = 1 / x^k`. -/
@[simp, grind =] theorem eval_powInvAct (k : ℕ) (x : ℝ) :
    (powInvAct k).eval x = 1 / x ^ k := by
  rw [eval_def, eval_denPoly_powInvAct, eval_numPoly]; unfold powInvAct; simp
/-- For every `k : ℕ`, `powInvAct k` is pole-free on `{x : ℝ | x ≠ 0}`. -/
theorem poleFreeOn_powInvAct (k : ℕ) : (powInvAct k).PoleFreeOn {x : ℝ | x ≠ 0} := by
  intro x hx; rw [eval_denPoly_powInvAct]; exact pow_ne_zero k hx

/-- At every point `x` where `r.denPoly.eval x ≠ 0`, `r.eval` is `ContDiffAt ℝ k` for every
regularity order `k : WithTop ℕ∞`. -/
theorem contDiffAt_eval {r : RationalActivation} {k : WithTop ℕ∞} {x : ℝ}
    (hx : r.denPoly.eval x ≠ 0) : ContDiffAt ℝ k r.eval x :=
  (contDiff_poly_eval r.numPoly k).contDiffAt.div (contDiff_poly_eval r.denPoly k).contDiffAt hx

/-- On any open set `s ⊆ ℝ` where `r` is pole-free, `r.eval` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_eval {r : RationalActivation} {s : Set ℝ}
    (hp : r.PoleFreeOn s) (hs : IsOpen s) : ContDiffOn ℝ ⊤ r.eval s :=
  hs.contDiffOn_iff.mpr fun x hx ↦ r.contDiffAt_eval (hp x hx)

/-- Formal quotient-rule derivative expression `(P' Q - P Q') / Q^2` for `r.eval`. -/
noncomputable def derivEval (r : RationalActivation) (x : ℝ) : ℝ :=
  (r.numPoly.derivative.eval x * r.denPoly.eval x -
    r.numPoly.eval x * r.denPoly.derivative.eval x) / (r.denPoly.eval x) ^ 2

lemma derivEval_def (r : RationalActivation) (x : ℝ) :
    r.derivEval x = (r.numPoly.derivative.eval x * r.denPoly.eval x -
      r.numPoly.eval x * r.denPoly.derivative.eval x) / (r.denPoly.eval x) ^ 2 := by rfl

/-- At every point where `r.denPoly.eval x ≠ 0`, `r.eval` has derivative `r.derivEval x`. -/
theorem hasDerivAt_eval {r : RationalActivation} {x : ℝ} (hx : r.denPoly.eval x ≠ 0) :
    HasDerivAt r.eval (r.derivEval x) x :=
  (r.numPoly.hasDerivAt x).div (r.denPoly.hasDerivAt x) hx

/-- Quantitative Lipschitz bound on `Set.Icc a b` given an explicit uniform bound `C` on
`|r.derivEval x|`. -/
theorem lipschitzOnWith_eval_Icc_of_le {r : RationalActivation} {a b : ℝ} {C : ℝ≥0}
    (hp : r.PoleFreeOn (Set.Icc a b)) (hC : ∀ x ∈ Set.Icc a b, |r.derivEval x| ≤ C) :
    LipschitzOnWith C r.eval (Set.Icc a b) :=
  (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx ↦ (r.hasDerivAt_eval (hp x hx)).hasDerivWithinAt) (fun x hx ↦ hC x hx)

/-- On any compact interval `Set.Icc a b` where `r` is pole-free, `r.eval` is Lipschitz
continuous. -/
theorem exists_lipschitzOn_eval_Icc {r : RationalActivation} {a b : ℝ}
    (hp : r.PoleFreeOn (Set.Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K r.eval (Set.Icc a b) := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, by simp [Set.Icc_eq_empty_of_lt hab]⟩
  · have hcont : ContinuousOn (fun x ↦ ‖r.derivEval x‖₊) (Set.Icc a b) := by
      refine ContinuousOn.nnNorm (ContinuousOn.div ?_ ?_ fun x hx ↦ pow_ne_zero 2 (hp x hx))
      · exact (((contDiff_poly_eval r.numPoly.derivative 0).continuous.mul
          (contDiff_poly_eval r.denPoly 0).continuous).sub
          ((contDiff_poly_eval r.numPoly 0).continuous.mul
          (contDiff_poly_eval r.denPoly.derivative 0).continuous)).continuousOn
      · exact ((contDiff_poly_eval r.denPoly 0).continuous.pow 2).continuousOn
    obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hab) hcont
    exact ⟨‖r.derivEval x₀‖₊,
      lipschitzOnWith_eval_Icc_of_le hp fun x hx ↦ isMaxOn_iff.mp hx₀ x hx⟩

end RationalActivation

end UnivariateRationalActivation

/-! ### Sparse Parameter Counts on Affine Layers and Rational Layers -/

section SparseAffineAndRationalLayers

namespace AffineLayer

@[simp, grind =] lemma nonzeroParamCount_one_zero (n : ℕ) :
    (⟨1, 0⟩ : AffineLayer n n).nonzeroParamCount = n := by
  simp [nonzeroParamCount_def, nnzWeight_def, nnzBias_zero, Matrix.one_apply, apply_ite,
    nzInd_of_ne_zero]

end AffineLayer

/-- A layer of a rational neural network mapping `ℝ^inDim` to `ℝ^outDim` via an affine
transformation followed by coordinatewise univariate rational activations `act i`. -/
@[ext]
structure RationalLayer (inDim outDim : ℕ) where
  /-- Underlying affine transformation `x ↦ W *ᵥ x + B`. -/
  affine : AffineLayer inDim outDim
  /-- Per-neuron rational activation functions indexed by `Fin outDim`. -/
  act : Fin outDim → RationalActivation

namespace RationalLayer

/-- Construct a `RationalLayer` sharing a single rational activation `r` across all neurons. -/
def shared {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation) : RationalLayer m n :=
  ⟨L, fun _ ↦ r⟩

@[simp, grind =] lemma affine_shared {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation) :
    (shared L r).affine = L := by rfl
@[simp, grind =] lemma act_shared {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation)
    (i : Fin n) : (shared L r).act i = r := by rfl

/-- Evaluate a `RationalLayer` at `x : Fin m → ℝ` and coordinate `i : Fin n`. -/
noncomputable def eval {m n : ℕ} (L : RationalLayer m n) (x : Fin m → ℝ) (i : Fin n) : ℝ :=
  (L.act i).eval (L.affine.eval x i)

lemma eval_def {m n : ℕ} (L : RationalLayer m n) (x : Fin m → ℝ) (i : Fin n) :
    L.eval x i = (L.act i).eval (L.affine.eval x i) := by rfl
@[simp, grind =] lemma eval_shared {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation)
    (x : Fin m → ℝ) : (shared L r).eval x = multidimAct r.eval (L.eval x) := by rfl

/-- Predicate asserting that every neuron's denominator polynomial is nonzero at
`L.affine.eval x`. -/
def WellDefinedAt {m n : ℕ} (L : RationalLayer m n) (x : Fin m → ℝ) : Prop :=
  ∀ i : Fin n, (L.act i).denPoly.eval (L.affine.eval x i) ≠ 0

lemma wellDefinedAt_def {m n : ℕ} (L : RationalLayer m n) (x : Fin m → ℝ) :
    L.WellDefinedAt x ↔ ∀ i : Fin n, (L.act i).denPoly.eval (L.affine.eval x i) ≠ 0 := by rfl
@[simp, grind =] lemma wellDefinedAt_shared {m n : ℕ} (L : AffineLayer m n)
    (r : RationalActivation) (x : Fin m → ℝ) :
    (shared L r).WellDefinedAt x ↔ ∀ i : Fin n, r.denPoly.eval (L.eval x i) ≠ 0 := by rfl

/-- Number of dense affine parameters `n * (m + 1)` in a `RationalLayer m n`. -/
def affineParamCount {m n : ℕ} (L : RationalLayer m n) : ℕ := L.affine.paramCount
/-- Total number of rational-activation parameters across all `n` neurons of `L`. -/
def actParamCount {m n : ℕ} (L : RationalLayer m n) : ℕ := ∑ i : Fin n, (L.act i).paramCount
/-- Total dense scalar parameter count `L.affineParamCount + L.actParamCount`. -/
def paramCount {m n : ℕ} (L : RationalLayer m n) : ℕ := L.affineParamCount + L.actParamCount
/-- Count of nonzero affine weights and biases in `L`. -/
noncomputable def nonzeroAffineParamCount {m n : ℕ} (L : RationalLayer m n) : ℕ :=
  L.affine.nonzeroParamCount
/-- Sparse parameter count `L.nonzeroAffineParamCount + L.actParamCount` of `L`. -/
noncomputable def nonzeroParamCount {m n : ℕ} (L : RationalLayer m n) : ℕ :=
  L.nonzeroAffineParamCount + L.actParamCount
/-- Maximum numerator degree across all neurons of `L`. -/
def maxNumDeg {m n : ℕ} (L : RationalLayer m n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (L.act i).numDeg
/-- Maximum denominator degree across all neurons of `L`. -/
def maxDenDeg {m n : ℕ} (L : RationalLayer m n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (L.act i).denDeg
/-- Maximum activation degree `max (numDeg, denDeg)` across all neurons of `L`. -/
def maxActDeg {m n : ℕ} (L : RationalLayer m n) : ℕ :=
  Finset.univ.sup fun i : Fin n ↦ (L.act i).degreeBound

@[simp, grind =] lemma affineParamCount_eq {m n : ℕ} (L : RationalLayer m n) :
    L.affineParamCount = n * (m + 1) := L.affine.paramCount_eq
lemma actParamCount_def {m n : ℕ} (L : RationalLayer m n) :
    L.actParamCount = ∑ i : Fin n, (L.act i).paramCount := by rfl
lemma paramCount_def {m n : ℕ} (L : RationalLayer m n) :
    L.paramCount = L.affineParamCount + L.actParamCount := by rfl
lemma nonzeroAffineParamCount_def {m n : ℕ} (L : RationalLayer m n) :
    L.nonzeroAffineParamCount = L.affine.nonzeroParamCount := by rfl
lemma nonzeroParamCount_def {m n : ℕ} (L : RationalLayer m n) :
    L.nonzeroParamCount = L.nonzeroAffineParamCount + L.actParamCount := by rfl
lemma maxNumDeg_def {m n : ℕ} (L : RationalLayer m n) :
    L.maxNumDeg = Finset.univ.sup fun i : Fin n ↦ (L.act i).numDeg := by rfl
lemma maxDenDeg_def {m n : ℕ} (L : RationalLayer m n) :
    L.maxDenDeg = Finset.univ.sup fun i : Fin n ↦ (L.act i).denDeg := by rfl
lemma maxActDeg_def {m n : ℕ} (L : RationalLayer m n) :
    L.maxActDeg = Finset.univ.sup fun i : Fin n ↦ (L.act i).degreeBound := by rfl

lemma numDeg_act_le_maxNumDeg {m n : ℕ} (L : RationalLayer m n) (i : Fin n) :
    (L.act i).numDeg ≤ L.maxNumDeg :=
  Finset.le_sup (f := fun j : Fin n ↦ (L.act j).numDeg) (Finset.mem_univ i)
lemma denDeg_act_le_maxDenDeg {m n : ℕ} (L : RationalLayer m n) (i : Fin n) :
    (L.act i).denDeg ≤ L.maxDenDeg :=
  Finset.le_sup (f := fun j : Fin n ↦ (L.act j).denDeg) (Finset.mem_univ i)
lemma degreeBound_act_le_maxActDeg {m n : ℕ} (L : RationalLayer m n) (i : Fin n) :
    (L.act i).degreeBound ≤ L.maxActDeg :=
  Finset.le_sup (f := fun j : Fin n ↦ (L.act j).degreeBound) (Finset.mem_univ i)

lemma two_mul_le_actParamCount {m n : ℕ} (L : RationalLayer m n) :
    2 * n ≤ L.actParamCount := by
  rw [actParamCount_def]
  calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, (L.act i).paramCount :=
        Finset.sum_le_sum fun i _ ↦ (L.act i).two_le_paramCount

@[simp, grind =] lemma actParamCount_shared {m n : ℕ} (L : AffineLayer m n)
    (r : RationalActivation) : (shared L r).actParamCount = n * r.paramCount := by
  simp [actParamCount]
@[simp, grind =] lemma nonzeroAffineParamCount_shared {m n : ℕ} (L : AffineLayer m n)
    (r : RationalActivation) :
    (shared L r).nonzeroAffineParamCount = L.nonzeroParamCount := by rfl

theorem nonzeroAffineParamCount_le_affineParamCount {m n : ℕ} (L : RationalLayer m n) :
    L.nonzeroAffineParamCount ≤ L.affineParamCount := L.affine.nonzeroParamCount_le_paramCount

/-- The sparse parameter count of `L` is bounded by `L.paramCount`. -/
theorem nonzeroParamCount_le_paramCount {m n : ℕ} (L : RationalLayer m n) :
    L.nonzeroParamCount ≤ L.paramCount :=
  Nat.add_le_add L.nonzeroAffineParamCount_le_affineParamCount le_rfl

lemma maxActDeg_eq_max {m n : ℕ} (L : RationalLayer m n) :
    L.maxActDeg = max L.maxNumDeg L.maxDenDeg := by
  refine le_antisymm (Finset.sup_le fun i _ ↦ max_le
    (le_trans (L.numDeg_act_le_maxNumDeg i) (le_max_left _ _))
    (le_trans (L.denDeg_act_le_maxDenDeg i) (le_max_right _ _))) ?_
  exact max_le
    (Finset.sup_le fun i _ ↦ le_trans (le_max_left _ _) (L.degreeBound_act_le_maxActDeg i))
    (Finset.sup_le fun i _ ↦ le_trans (le_max_right _ _) (L.degreeBound_act_le_maxActDeg i))

lemma maxNumDeg_shared_of_pos {m n : ℕ} (hn : 0 < n) (L : AffineLayer m n)
    (r : RationalActivation) : (shared L r).maxNumDeg = r.numDeg :=
  le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin n ↦ r.numDeg) (Finset.mem_univ ⟨0, hn⟩))

lemma maxDenDeg_shared_of_pos {m n : ℕ} (hn : 0 < n) (L : AffineLayer m n)
    (r : RationalActivation) : (shared L r).maxDenDeg = r.denDeg :=
  le_antisymm (Finset.sup_le fun _ _ ↦ le_rfl)
    (Finset.le_sup (f := fun _ : Fin n ↦ r.denDeg) (Finset.mem_univ ⟨0, hn⟩))

lemma maxNumDeg_shared_le {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation) :
    (shared L r).maxNumDeg ≤ r.numDeg := Finset.sup_le fun _ _ ↦ le_rfl
lemma maxDenDeg_shared_le {m n : ℕ} (L : AffineLayer m n) (r : RationalActivation) :
    (shared L r).maxDenDeg ≤ r.denDeg := Finset.sup_le fun _ _ ↦ le_rfl
@[simp, grind =] lemma maxDenDeg_shared_zero {m n : ℕ} (L : AffineLayer m n)
    {r : RationalActivation} (hr : r.denDeg = 0) : (shared L r).maxDenDeg = 0 :=
  Nat.eq_zero_of_le_zero (hr ▸ maxDenDeg_shared_le L r)

/-- Precompose a `RationalLayer k n` with an `AffineLayer m k`. -/
def prependAffine {m k n : ℕ} (L₁ : RationalLayer k n) (L₂ : AffineLayer m k) :
    RationalLayer m n := ⟨L₁.affine.comp L₂, L₁.act⟩

@[simp, grind =] lemma affine_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).affine = L₁.affine.comp L₂ := by rfl
@[simp, grind =] lemma act_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).act = L₁.act := by rfl
@[simp, grind =] lemma eval_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) (x : Fin m → ℝ) :
    (L₁.prependAffine L₂).eval x = L₁.eval (L₂.eval x) := by
  ext i
  change (L₁.act i).eval ((L₁.affine.comp L₂).eval x i) = _
  rw [AffineLayer.eval_comp]; rfl
@[simp, grind =] lemma wellDefinedAt_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) (x : Fin m → ℝ) :
    (L₁.prependAffine L₂).WellDefinedAt x ↔ L₁.WellDefinedAt (L₂.eval x) := by
  simp only [WellDefinedAt, prependAffine, AffineLayer.eval_comp]
@[simp, grind =] lemma actParamCount_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).actParamCount = L₁.actParamCount := by rfl
@[simp, grind =] lemma nonzeroAffineParamCount_prependAffine {m k n : ℕ}
    (L₁ : RationalLayer k n) (L₂ : AffineLayer m k) :
    (L₁.prependAffine L₂).nonzeroAffineParamCount = (L₁.affine.comp L₂).nonzeroParamCount := by
  rfl
@[simp, grind =] lemma maxNumDeg_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).maxNumDeg = L₁.maxNumDeg := by rfl
@[simp, grind =] lemma maxDenDeg_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).maxDenDeg = L₁.maxDenDeg := by rfl
@[simp, grind =] lemma maxActDeg_prependAffine {m k n : ℕ} (L₁ : RationalLayer k n)
    (L₂ : AffineLayer m k) : (L₁.prependAffine L₂).maxActDeg = L₁.maxActDeg := by rfl

/-- Transport a `RationalLayer` along dimension equalities `hm : m = m'` and `hn : n = n'`. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (L : RationalLayer m n) :
    RationalLayer m' n' := hm ▸ hn ▸ L

@[simp, grind =] lemma eval_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : RationalLayer m n) (x : Fin m' → ℝ) :
    (L.cast hm hn).eval x = castVec hn.symm (L.eval (castVec hm x)) := by subst hm; subst hn; rfl
@[simp, grind =] lemma wellDefinedAt_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (L : RationalLayer m n) (x : Fin m' → ℝ) :
    (L.cast hm hn).WellDefinedAt x ↔ L.WellDefinedAt (castVec hm x) := by subst hm; subst hn; rfl

/-- At every point `x` where `L.WellDefinedAt x`, `L.eval` is `ContDiffAt ℝ k`. -/
theorem contDiffAt_eval {m n : ℕ} (L : RationalLayer m n) {k : WithTop ℕ∞}
    {x : Fin m → ℝ} (hx : L.WellDefinedAt x) : ContDiffAt ℝ k L.eval x :=
  contDiffAt_pi.mpr fun i ↦ ((L.act i).contDiffAt_eval (hx i)).comp x
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).comp L.affine.contDiff_eval).contDiffAt

end RationalLayer

end SparseAffineAndRationalLayers

/-! ### Rational Neural Network Chains and Bundled Architectures -/

section RationalChainsAndBundledANN

/-- A nonempty chain of dimension-compatible rational layers terminating in an output affine
layer, mapping `ℝ^m` to `ℝ^n`. -/
inductive RationalANNChain : ℕ → ℕ → Type
  /-- A single-layer network consisting of one output affine transformation. -/
  | single {m n : ℕ} (layer : AffineLayer m n) : RationalANNChain m n
  /-- Prepending a rational hidden layer `head : ℝ^m → ℝ^k` before a chain `tail : ℝ^k → ℝ^n`. -/
  | cons {m k n : ℕ} (head : RationalLayer m k) (tail : RationalANNChain k n) :
      RationalANNChain m n

namespace RationalANNChain

/-- Number of affine transformations (depth / length `L ≥ 1`) in a `RationalANNChain`. -/
def length : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single _ => 1
  | _, _, cons _ tail => tail.length + 1
@[simp, grind =] lemma length_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).length = 1 := by rfl
@[simp, grind =] lemma length_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).length = t.length + 1 := by rfl
theorem one_le_length {m n : ℕ} (c : RationalANNChain m n) : 1 ≤ c.length := by
  cases c with | single _ => exact le_rfl | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- Number of hidden rational layers `L - 1` of a `RationalANNChain`. -/
def hiddenLength {m n : ℕ} (c : RationalANNChain m n) : ℕ := c.length - 1
lemma hiddenLength_def {m n : ℕ} (c : RationalANNChain m n) :
    c.hiddenLength = c.length - 1 := by rfl
@[simp, grind =] lemma hiddenLength_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).hiddenLength = 0 := by rfl
@[simp, grind =] lemma hiddenLength_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).hiddenLength = t.length := by rfl

/-- Layer dimension tuple `[l₀, l₁, ..., l_L]` of a `RationalANNChain`. -/
def dims : {m n : ℕ} → RationalANNChain m n → List ℕ
  | m, n, single _ => [m, n]
  | m, _, cons _ tail => m :: tail.dims
@[simp, grind =] lemma dims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).dims = [m, n] := by rfl
@[simp, grind =] lemma dims_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).dims = m :: t.dims := by rfl
@[simp, grind =] lemma length_dims {m n : ℕ} (c : RationalANNChain m n) :
    c.dims.length = c.length + 1 := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ih]

/-- List of hidden-layer dimensions `[l₁, ..., l_{L-1}]` of a `RationalANNChain`. -/
def hiddenDim {m n : ℕ} (c : RationalANNChain m n) : List ℕ := c.dims.tail.dropLast
lemma hiddenDim_def {m n : ℕ} (c : RationalANNChain m n) :
    c.hiddenDim = c.dims.tail.dropLast := by rfl

/-- Dimension `l_k` at level `k` of a `RationalANNChain`, returning `0` when `k > c.length`. -/
def dimAt {m n : ℕ} (c : RationalANNChain m n) (k : ℕ) : ℕ := go k c where
  /-- Recursive helper computing the dimension at level `k` of a rational layer chain. -/
  go : ℕ → {m n : ℕ} → RationalANNChain m n → ℕ
    | 0, m, _, _ => m
    | k + 1, _, n, single _ => if k = 0 then n else 0
    | k + 1, _, _, cons _ tail => go k tail
lemma dimAt_eq_getD {m n : ℕ} (c : RationalANNChain m n) (k : ℕ) :
    c.dimAt k = c.dims.getD k 0 := by
  induction c generalizing k with
  | single _ => match k with | 0 => rfl | 1 => rfl | _ + 2 => rfl
  | cons _ tail ih => cases k with | zero => rfl | succ k' => exact ih k'
@[simp, grind =] lemma dimAt_zero {m n : ℕ} (c : RationalANNChain m n) : c.dimAt 0 = m := by rfl
@[simp, grind =] lemma dimAt_single_one {m n : ℕ} (L : AffineLayer m n) :
    (single L).dimAt 1 = n := by rfl
@[simp, grind =] lemma dimAt_single_add_two {m n : ℕ} (L : AffineLayer m n) (k : ℕ) :
    (single L).dimAt (k + 2) = 0 := by rfl
@[simp, grind =] lemma dimAt_cons_succ {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) (i : ℕ) : (cons h t).dimAt (i + 1) = t.dimAt i := by rfl
@[simp, grind =] lemma dimAt_length {m n : ℕ} (c : RationalANNChain m n) :
    c.dimAt c.length = n := by
  induction c with | single _ => rfl | cons _ _ ih => simpa using ih

/-- Maximum hidden width among all hidden layers `1 ≤ k < c.length`. -/
def maxHiddenWidth {m n : ℕ} (c : RationalANNChain m n) : ℕ :=
  (Finset.Ico 1 c.length).sup c.dimAt
lemma maxHiddenWidth_def {m n : ℕ} (c : RationalANNChain m n) :
    c.maxHiddenWidth = (Finset.Ico 1 c.length).sup c.dimAt := by rfl
lemma dimAt_le_maxHiddenWidth {m n : ℕ} (c : RationalANNChain m n) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k < c.length) : c.dimAt k ≤ c.maxHiddenWidth :=
  Finset.le_sup (f := c.dimAt) (Finset.mem_Ico.mpr ⟨hk₁, hk₂⟩)
lemma maxHiddenWidth_le_iff {m n : ℕ} (c : RationalANNChain m n) {w : ℕ} :
    c.maxHiddenWidth ≤ w ↔ ∀ k, 1 ≤ k → k < c.length → c.dimAt k ≤ w := by
  simp [maxHiddenWidth, Finset.sup_le_iff]
@[simp, grind =] lemma maxHiddenWidth_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxHiddenWidth = 0 := by simp [maxHiddenWidth]
@[simp, grind =] lemma maxHiddenWidth_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).maxHiddenWidth = max k t.maxHiddenWidth := by
  have ht := t.one_le_length
  apply le_antisymm
  · rw [maxHiddenWidth_le_iff]; intro i hi₁ hi₂
    match i, hi₁, hi₂ with
    | 0, hi₁, _ => omega
    | 1, _, _ => exact le_max_left k t.maxHiddenWidth
    | j + 2, _, hi₂ =>
      exact le_trans (t.dimAt_le_maxHiddenWidth (by omega) (by simp at hi₂; omega))
        (le_max_right k t.maxHiddenWidth)
  · refine max_le ((cons h t).dimAt_le_maxHiddenWidth le_rfl (by simp; omega)) ?_
    rw [maxHiddenWidth_le_iff]; intro i hi₁ hi₂
    exact (cons h t).dimAt_le_maxHiddenWidth (k := i + 1) (by omega) (by simp; omega)

/-- Maximum numerator degree across all hidden layers of `c`. -/
def maxNumDeg : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single _ => 0
  | _, _, cons head tail => max head.maxNumDeg tail.maxNumDeg
/-- Maximum denominator degree across all hidden layers of `c`. -/
def maxDenDeg : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single _ => 0
  | _, _, cons head tail => max head.maxDenDeg tail.maxDenDeg
/-- Maximum activation degree across all hidden layers of `c`. -/
def maxActDeg : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single _ => 0
  | _, _, cons head tail => max head.maxActDeg tail.maxActDeg
@[simp, grind =] lemma maxNumDeg_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxNumDeg = 0 := by rfl
@[simp, grind =] lemma maxNumDeg_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).maxNumDeg = max h.maxNumDeg t.maxNumDeg := by rfl
@[simp, grind =] lemma maxDenDeg_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxDenDeg = 0 := by rfl
@[simp, grind =] lemma maxDenDeg_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).maxDenDeg = max h.maxDenDeg t.maxDenDeg := by rfl
@[simp, grind =] lemma maxActDeg_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).maxActDeg = 0 := by rfl
@[simp, grind =] lemma maxActDeg_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).maxActDeg = max h.maxActDeg t.maxActDeg := by rfl
lemma maxActDeg_eq_max {m n : ℕ} (c : RationalANNChain m n) :
    c.maxActDeg = max c.maxNumDeg c.maxDenDeg := by
  induction c with
  | single _ => rfl
  | cons head _ ih =>
    rw [maxActDeg_cons, maxNumDeg_cons, maxDenDeg_cons, head.maxActDeg_eq_max, ih]; omega

/-- Total dense affine parameter count of a `RationalANNChain`. -/
def affineParamCount : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single L => L.paramCount
  | _, _, cons head tail => head.affineParamCount + tail.affineParamCount
/-- Total rational-activation parameter count across hidden neurons of a `RationalANNChain`. -/
def actParamCount : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single _ => 0
  | _, _, cons head tail => head.actParamCount + tail.actParamCount
/-- Total dense parameter count `c.affineParamCount + c.actParamCount` of a `RationalANNChain`. -/
def paramCount {m n : ℕ} (c : RationalANNChain m n) : ℕ := c.affineParamCount + c.actParamCount
/-- Total count of nonzero affine weights and biases across all layers of a `RationalANNChain`. -/
noncomputable def nonzeroAffineParamCount : {m n : ℕ} → RationalANNChain m n → ℕ
  | _, _, single L => L.nonzeroParamCount
  | _, _, cons head tail => head.nonzeroAffineParamCount + tail.nonzeroAffineParamCount
/-- Total sparse parameter count `c.nonzeroAffineParamCount + c.actParamCount`. -/
noncomputable def nonzeroParamCount {m n : ℕ} (c : RationalANNChain m n) : ℕ :=
  c.nonzeroAffineParamCount + c.actParamCount
lemma paramCount_def {m n : ℕ} (c : RationalANNChain m n) :
    c.paramCount = c.affineParamCount + c.actParamCount := by rfl
lemma nonzeroParamCount_def {m n : ℕ} (c : RationalANNChain m n) :
    c.nonzeroParamCount = c.nonzeroAffineParamCount + c.actParamCount := by rfl
@[simp, grind =] lemma affineParamCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).affineParamCount = n * (m + 1) := L.paramCount_eq
@[simp, grind =] lemma affineParamCount_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) :
    (cons h t).affineParamCount = h.affineParamCount + t.affineParamCount := by rfl
@[simp, grind =] lemma actParamCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).actParamCount = 0 := by rfl
@[simp, grind =] lemma actParamCount_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) :
    (cons h t).actParamCount = h.actParamCount + t.actParamCount := by rfl
@[simp, grind =] lemma nonzeroAffineParamCount_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).nonzeroAffineParamCount = L.nonzeroParamCount := by rfl
@[simp, grind =] lemma nonzeroAffineParamCount_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) :
    (cons h t).nonzeroAffineParamCount =
      h.nonzeroAffineParamCount + t.nonzeroAffineParamCount := by rfl
theorem nonzeroAffineParamCount_le_affineParamCount {m n : ℕ} (c : RationalANNChain m n) :
    c.nonzeroAffineParamCount ≤ c.affineParamCount := by
  induction c with
  | single L => exact L.nonzeroParamCount_le_paramCount
  | cons head _ ih => exact Nat.add_le_add head.nonzeroAffineParamCount_le_affineParamCount ih
/-- The sparse parameter count of `c` is at most `c.paramCount`. -/
theorem nonzeroParamCount_le_paramCount {m n : ℕ} (c : RationalANNChain m n) :
    c.nonzeroParamCount ≤ c.paramCount :=
  Nat.add_le_add c.nonzeroAffineParamCount_le_affineParamCount le_rfl

/-- Predicate asserting that every layer dimension `l_k` in `c.dims` is strictly positive. -/
def HasPosDims {m n : ℕ} (c : RationalANNChain m n) : Prop := ∀ d ∈ c.dims, 0 < d
lemma hasPosDims_def {m n : ℕ} (c : RationalANNChain m n) :
    c.HasPosDims ↔ ∀ d ∈ c.dims, 0 < d := by rfl
@[simp, grind =] lemma hasPosDims_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).HasPosDims ↔ 0 < m ∧ 0 < n := by simp [HasPosDims]
@[simp, grind =] lemma hasPosDims_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) : (cons h t).HasPosDims ↔ 0 < m ∧ t.HasPosDims := by
  simp [HasPosDims]

theorem hasPosDims_iff {m n : ℕ} (c : RationalANNChain m n) :
    c.HasPosDims ↔ ∀ k ≤ c.length, 0 < c.dimAt k := by
  induction c with
  | single _ =>
    rw [hasPosDims_single]
    refine ⟨fun ⟨hm, hn⟩ k hk ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_le _), h 1 le_rfl⟩⟩
    match k with | 0 => exact hm | 1 => exact hn | _ + 2 => simp at hk
  | cons _ tail ih =>
    rw [hasPosDims_cons, ih]
    refine ⟨fun ⟨hm, ht⟩ k hk ↦ ?_, fun h ↦ ⟨h 0 (Nat.zero_le _), fun k hk ↦
      h (k + 1) (Nat.succ_le_succ hk)⟩⟩
    cases k with | zero => exact hm | succ k' => exact ht k' (Nat.succ_le_succ_iff.mp hk)

lemma inDim_pos_of_hasPosDims {m n : ℕ} {c : RationalANNChain m n} (h : c.HasPosDims) : 0 < m :=
  (c.hasPosDims_iff.mp h) 0 (Nat.zero_le _)
lemma outDim_pos_of_hasPosDims {m n : ℕ} {c : RationalANNChain m n} (h : c.HasPosDims) :
    0 < n := by
  simpa using (c.hasPosDims_iff.mp h) c.length le_rfl

/-- Transport a `RationalANNChain` along endpoint dimension equalities. -/
def cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n') (c : RationalANNChain m n) :
    RationalANNChain m' n' := hm ▸ hn ▸ c
@[simp, grind =] lemma cast_rfl {m n : ℕ} (c : RationalANNChain m n) :
    c.cast rfl rfl = c := by rfl
@[simp, grind =] lemma length_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).length = c.length := by subst hm; subst hn; rfl
@[simp, grind =] lemma hiddenLength_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).hiddenLength = c.hiddenLength := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma dims_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).dims = c.dims := by subst hm; subst hn; rfl
@[simp, grind =] lemma dimAt_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) (k : ℕ) : (c.cast hm hn).dimAt k = c.dimAt k := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma maxNumDeg_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).maxNumDeg = c.maxNumDeg := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma maxDenDeg_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).maxDenDeg = c.maxDenDeg := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma maxActDeg_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).maxActDeg = c.maxActDeg := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma affineParamCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).affineParamCount = c.affineParamCount := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma actParamCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).actParamCount = c.actParamCount := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma paramCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).paramCount = c.paramCount := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma nonzeroParamCount_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).nonzeroParamCount = c.nonzeroParamCount := by
  subst hm; subst hn; rfl
@[simp, grind =] lemma hasPosDims_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) : (c.cast hm hn).HasPosDims ↔ c.HasPosDims := by
  subst hm; subst hn; rfl

/-- Realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `RationalANNChain`. -/
noncomputable def realize : {m n : ℕ} → RationalANNChain m n → (Fin m → ℝ) → (Fin n → ℝ)
  | _, _, single L, x => L.eval x
  | _, _, cons head tail, x => tail.realize (head.eval x)
@[simp, grind =] lemma realize_single {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (single L).realize x = L.eval x := by rfl
@[simp, grind =] lemma realize_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) (x : Fin m → ℝ) :
    (cons h t).realize x = t.realize (h.eval x) := by rfl
@[simp, grind =] lemma realize_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) (x : Fin m' → ℝ) :
    (c.cast hm hn).realize x = castVec hn.symm (c.realize (castVec hm x)) := by
  subst hm; subst hn; rfl
/-- Scalar realization `ℝ → ℝ` of a `RationalANNChain 1 1`. -/
noncomputable def realizeScalar (c : RationalANNChain 1 1) (x : ℝ) : ℝ := c.realize (fun _ ↦ x) 0
lemma realizeScalar_def (c : RationalANNChain 1 1) (x : ℝ) :
    c.realizeScalar x = c.realize (fun _ ↦ x) 0 := by rfl

/-- Inductive forward-propagation denominator non-vanishing predicate at `x : Fin m → ℝ`. -/
def WellDefinedAt : {m n : ℕ} → RationalANNChain m n → (Fin m → ℝ) → Prop
  | _, _, single _, _ => True
  | _, _, cons head tail, x => head.WellDefinedAt x ∧ tail.WellDefinedAt (head.eval x)
@[simp, grind =] lemma wellDefinedAt_single {m n : ℕ} (L : AffineLayer m n) (x : Fin m → ℝ) :
    (single L).WellDefinedAt x ↔ True := by rfl
@[simp, grind =] lemma wellDefinedAt_cons {m k n : ℕ} (h : RationalLayer m k)
    (t : RationalANNChain k n) (x : Fin m → ℝ) :
    (cons h t).WellDefinedAt x ↔ h.WellDefinedAt x ∧ t.WellDefinedAt (h.eval x) := by rfl
@[simp, grind =] lemma wellDefinedAt_cast {m n m' n' : ℕ} (hm : m = m') (hn : n = n')
    (c : RationalANNChain m n) (x : Fin m' → ℝ) :
    (c.cast hm hn).WellDefinedAt x ↔ c.WellDefinedAt (castVec hm x) := by subst hm; subst hn; rfl
/-- Predicate asserting that `c` is pole-free along forward propagation for every `x ∈ s`. -/
def WellDefinedOn {m n : ℕ} (c : RationalANNChain m n) (s : Set (Fin m → ℝ)) : Prop :=
  ∀ x ∈ s, c.WellDefinedAt x
lemma wellDefinedOn_def {m n : ℕ} (c : RationalANNChain m n) (s : Set (Fin m → ℝ)) :
    c.WellDefinedOn s ↔ ∀ x ∈ s, c.WellDefinedAt x := by rfl
lemma WellDefinedOn.mono {m n : ℕ} {c : RationalANNChain m n} {s t : Set (Fin m → ℝ)}
    (hw : c.WellDefinedOn t) (hst : s ⊆ t) : c.WellDefinedOn s := fun x hx ↦ hw x (hst hx)

/-- At every point `x` where `c.WellDefinedAt x`, `c.realize` is `ContDiffAt ℝ k`. -/
theorem contDiffAt_realize {m n : ℕ} (c : RationalANNChain m n) {k : WithTop ℕ∞}
    {x : Fin m → ℝ} (hx : c.WellDefinedAt x) : ContDiffAt ℝ k c.realize x := by
  induction c with
  | single L => exact L.contDiff_eval.contDiffAt
  | cons head _ ih =>
    rw [wellDefinedAt_cons] at hx; exact (ih hx.2).comp x (head.contDiffAt_eval hx.1)
/-- On any open set `s` where `c.WellDefinedOn s`, `c.realize` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_realize {m n : ℕ} (c : RationalANNChain m n)
    {s : Set (Fin m → ℝ)} (hw : c.WellDefinedOn s) (hs : IsOpen s) :
    ContDiffOn ℝ ⊤ c.realize s :=
  hs.contDiffOn_iff.mpr fun x hx ↦ c.contDiffAt_realize (hw x hx)

/-- Convert a standard `ANNChain` into a `RationalANNChain` with shared activation `r`. -/
def ofANNChain : {m n : ℕ} → ANNChain m n → RationalActivation → RationalANNChain m n
  | _, _, ANNChain.single L, _ => single L
  | _, _, ANNChain.cons head tail, r => cons (RationalLayer.shared head r) (ofANNChain tail r)
@[simp, grind =] lemma length_ofANNChain {m n : ℕ} (c : ANNChain m n) (r : RationalActivation) :
    (ofANNChain c r).length = c.length := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofANNChain, ih]
@[simp, grind =] lemma dims_ofANNChain {m n : ℕ} (c : ANNChain m n) (r : RationalActivation) :
    (ofANNChain c r).dims = c.dims := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofANNChain, ih]
@[simp, grind =] lemma dimAt_ofANNChain {m n : ℕ} (c : ANNChain m n)
    (r : RationalActivation) (k : ℕ) : (ofANNChain c r).dimAt k = c.dimAt k := by
  rw [dimAt_eq_getD, ANNChain.dimAt_eq_getD, dims_ofANNChain]
@[simp, grind =] lemma affineParamCount_ofANNChain {m n : ℕ} (c : ANNChain m n)
    (r : RationalActivation) : (ofANNChain c r).affineParamCount = c.paramCount := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofANNChain, ih]
lemma maxNumDeg_ofANNChain_le {m n : ℕ} (c : ANNChain m n) (r : RationalActivation) :
    (ofANNChain c r).maxNumDeg ≤ r.numDeg := by
  induction c with
  | single _ => simp [ofANNChain]
  | cons head _ ih => exact max_le (RationalLayer.maxNumDeg_shared_le head r) ih
lemma maxDenDeg_ofANNChain_le {m n : ℕ} (c : ANNChain m n) (r : RationalActivation) :
    (ofANNChain c r).maxDenDeg ≤ r.denDeg := by
  induction c with
  | single _ => simp [ofANNChain]
  | cons head _ ih => exact max_le (RationalLayer.maxDenDeg_shared_le head r) ih
@[simp, grind =] theorem realize_ofANNChain {m n : ℕ} (c : ANNChain m n) (r : RationalActivation)
    (x : Fin m → ℝ) : (ofANNChain c r).realize x = c.realize r.eval x := by
  induction c with | single _ => rfl | cons _ _ ih => simp [ofANNChain, ih]
private lemma wellDefinedAt_ofANNChain_univ :
    ∀ {m n : ℕ} (c : ANNChain m n) {r : RationalActivation},
      r.PoleFreeOn Set.univ → ∀ x, (ofANNChain c r).WellDefinedAt x
  | _, _, ANNChain.single _, _, _, _ => trivial
  | _, _, ANNChain.cons head tail, _, hr, x =>
    ⟨fun i ↦ hr (head.eval x i) (Set.mem_univ _), wellDefinedAt_ofANNChain_univ tail hr _⟩
theorem wellDefinedOn_ofANNChain {m n : ℕ} (c : ANNChain m n) {r : RationalActivation}
    (hr : r.PoleFreeOn Set.univ) (s : Set (Fin m → ℝ)) :
    (ofANNChain c r).WellDefinedOn s := fun x _ ↦ wellDefinedAt_ofANNChain_univ c hr x

end RationalANNChain

/-- A feedforward rational artificial neural network bundling its input dimension `inDim`,
output dimension `outDim`, and nonempty chain `chain` of rational hidden layers followed by an
output affine layer. -/
@[ext]
structure RationalANN where
  /-- Input space dimension `l₀`. -/
  inDim : ℕ
  /-- Output space dimension `l_L`. -/
  outDim : ℕ
  /-- Nonempty sequence of rational hidden layers followed by an output affine layer. -/
  chain : RationalANNChain inDim outDim

namespace RationalANN

/-- Construct a single-layer `RationalANN` from an `AffineLayer m n`. -/
@[expose] def single {m n : ℕ} (L : AffineLayer m n) : RationalANN :=
  ⟨m, n, RationalANNChain.single L⟩
/-- Alias for `RationalANN.single` constructing an affine `RationalANN`. -/
@[expose] def affine {m n : ℕ} (L : AffineLayer m n) : RationalANN := single L
/-- Scalar affine `RationalANN` realizing `x ↦ a * x + b` from `ℝ¹` to `ℝ¹`. -/
@[expose] def scalarAffine (a b : ℝ) : RationalANN :=
  affine ⟨Matrix.of fun (_ _ : Fin 1) ↦ a, fun _ ↦ b⟩

/-- Number of affine transformations (depth / length `L ≥ 1`) of a `RationalANN`. -/
def length (Φ : RationalANN) : ℕ := Φ.chain.length
/-- Number of hidden rational layers `Φ.length - 1` of a `RationalANN`. -/
def hiddenLength (Φ : RationalANN) : ℕ := Φ.chain.hiddenLength
/-- Dimension tuple `[l₀, l₁, ..., l_L]` of a `RationalANN`. -/
def dims (Φ : RationalANN) : List ℕ := Φ.chain.dims
/-- List of hidden-layer dimensions `[l₁, ..., l_{L-1}]` of a `RationalANN`. -/
def hiddenDim (Φ : RationalANN) : List ℕ := Φ.chain.hiddenDim
/-- Dimension `l_k` at level `k` of a `RationalANN`, returning `0` when `k > Φ.length`. -/
def dimAt (Φ : RationalANN) (k : ℕ) : ℕ := Φ.chain.dimAt k
/-- Maximum hidden width among all hidden layers `1 ≤ k < Φ.length` of a `RationalANN`. -/
def maxHiddenWidth (Φ : RationalANN) : ℕ := Φ.chain.maxHiddenWidth
/-- Maximum numerator degree across all hidden layers of `Φ`. -/
def maxNumDeg (Φ : RationalANN) : ℕ := Φ.chain.maxNumDeg
/-- Maximum denominator degree across all hidden layers of `Φ`. -/
def maxDenDeg (Φ : RationalANN) : ℕ := Φ.chain.maxDenDeg
/-- Maximum activation degree across all hidden layers of `Φ`. -/
def maxActDeg (Φ : RationalANN) : ℕ := Φ.chain.maxActDeg
/-- Total dense affine parameter count of a `RationalANN`. -/
def affineParamCount (Φ : RationalANN) : ℕ := Φ.chain.affineParamCount
/-- Total rational-activation parameter count of a `RationalANN`. -/
def actParamCount (Φ : RationalANN) : ℕ := Φ.chain.actParamCount
/-- Total dense parameter count `Φ.affineParamCount + Φ.actParamCount` of a `RationalANN`. -/
def paramCount (Φ : RationalANN) : ℕ := Φ.chain.paramCount
/-- Count of nonzero affine weights and biases across all layers of `Φ`. -/
noncomputable def nonzeroAffineParamCount (Φ : RationalANN) : ℕ :=
  Φ.chain.nonzeroAffineParamCount
/-- Total sparse parameter count `Φ.nonzeroAffineParamCount + Φ.actParamCount` of `Φ`. -/
noncomputable def nonzeroParamCount (Φ : RationalANN) : ℕ := Φ.chain.nonzeroParamCount
/-- Predicate asserting that every layer dimension in `Φ.dims` is strictly positive. -/
def HasPosDims (Φ : RationalANN) : Prop := Φ.chain.HasPosDims
/-- Pointwise forward-propagation non-vanishing predicate for `Φ` at `x : Fin Φ.inDim → ℝ`. -/
def WellDefinedAt (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) : Prop := Φ.chain.WellDefinedAt x
/-- Domain-wide forward-propagation non-vanishing predicate for `Φ` on `s`. -/
def WellDefinedOn (Φ : RationalANN) (s : Set (Fin Φ.inDim → ℝ)) : Prop := Φ.chain.WellDefinedOn s
/-- Realization `(Fin Φ.inDim → ℝ) → (Fin Φ.outDim → ℝ)` of a `RationalANN`. -/
noncomputable def realize (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) : Fin Φ.outDim → ℝ :=
  Φ.chain.realize x
/-- Dimension-transported realization `(Fin m → ℝ) → (Fin n → ℝ)` of a `RationalANN`. -/
noncomputable def realizeAt (Φ : RationalANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) : Fin n → ℝ :=
  castVec hout.symm (Φ.realize (castVec hin x))
/-- Scalar real evaluation `ℝ → ℝ` of a `1D → 1D` `RationalANN`. -/
noncomputable def realizeScalar (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1)
    (x : ℝ) : ℝ :=
  Φ.realizeAt hin hout (fun _ ↦ x) 0

@[simp, grind =] lemma length_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).length = c.length := by rfl
@[simp, grind =] lemma hiddenLength_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).hiddenLength = c.hiddenLength := by rfl
@[simp, grind =] lemma dims_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).dims = c.dims := by rfl
@[simp, grind =] lemma hiddenDim_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).hiddenDim = c.hiddenDim := by rfl
@[simp, grind =] lemma dimAt_mk (m n : ℕ) (c : RationalANNChain m n) (k : ℕ) :
    (RationalANN.mk m n c).dimAt k = c.dimAt k := by rfl
@[simp, grind =] lemma maxHiddenWidth_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).maxHiddenWidth = c.maxHiddenWidth := by rfl
@[simp, grind =] lemma maxNumDeg_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).maxNumDeg = c.maxNumDeg := by rfl
@[simp, grind =] lemma maxDenDeg_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).maxDenDeg = c.maxDenDeg := by rfl
@[simp, grind =] lemma maxActDeg_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).maxActDeg = c.maxActDeg := by rfl
@[simp, grind =] lemma affineParamCount_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).affineParamCount = c.affineParamCount := by rfl
@[simp, grind =] lemma actParamCount_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).actParamCount = c.actParamCount := by rfl
@[simp, grind =] lemma paramCount_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).paramCount = c.paramCount := by rfl
@[simp, grind =] lemma nonzeroAffineParamCount_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).nonzeroAffineParamCount = c.nonzeroAffineParamCount := by rfl
@[simp, grind =] lemma nonzeroParamCount_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).nonzeroParamCount = c.nonzeroParamCount := by rfl
@[simp, grind =] lemma hasPosDims_mk (m n : ℕ) (c : RationalANNChain m n) :
    (RationalANN.mk m n c).HasPosDims ↔ c.HasPosDims := by rfl
@[simp, grind =] lemma wellDefinedAt_mk (m n : ℕ) (c : RationalANNChain m n) (x : Fin m → ℝ) :
    (RationalANN.mk m n c).WellDefinedAt x ↔ c.WellDefinedAt x := by rfl
@[simp, grind =] lemma wellDefinedOn_mk (m n : ℕ) (c : RationalANNChain m n)
    (s : Set (Fin m → ℝ)) :
    (RationalANN.mk m n c).WellDefinedOn s ↔ c.WellDefinedOn s := by rfl
@[simp, grind =] lemma realize_mk (m n : ℕ) (c : RationalANNChain m n) (x : Fin m → ℝ) :
    (RationalANN.mk m n c).realize x = c.realize x := by rfl

lemma length_def (Φ : RationalANN) : Φ.length = Φ.chain.length := by rfl
lemma hiddenLength_def (Φ : RationalANN) : Φ.hiddenLength = Φ.length - 1 := by rfl
lemma dims_def (Φ : RationalANN) : Φ.dims = Φ.chain.dims := by rfl
lemma hiddenDim_def (Φ : RationalANN) : Φ.hiddenDim = Φ.chain.hiddenDim := by rfl
lemma dimAt_def (Φ : RationalANN) (k : ℕ) : Φ.dimAt k = Φ.chain.dimAt k := by rfl
lemma maxHiddenWidth_def (Φ : RationalANN) :
    Φ.maxHiddenWidth = (Finset.Ico 1 Φ.length).sup Φ.dimAt := by rfl
lemma maxNumDeg_def (Φ : RationalANN) : Φ.maxNumDeg = Φ.chain.maxNumDeg := by rfl
lemma maxDenDeg_def (Φ : RationalANN) : Φ.maxDenDeg = Φ.chain.maxDenDeg := by rfl
lemma maxActDeg_def (Φ : RationalANN) : Φ.maxActDeg = Φ.chain.maxActDeg := by rfl
lemma affineParamCount_def (Φ : RationalANN) :
    Φ.affineParamCount = Φ.chain.affineParamCount := by rfl
lemma actParamCount_def (Φ : RationalANN) : Φ.actParamCount = Φ.chain.actParamCount := by rfl
lemma paramCount_def (Φ : RationalANN) :
    Φ.paramCount = Φ.affineParamCount + Φ.actParamCount := by rfl
lemma nonzeroAffineParamCount_def (Φ : RationalANN) :
    Φ.nonzeroAffineParamCount = Φ.chain.nonzeroAffineParamCount := by rfl
lemma nonzeroParamCount_def (Φ : RationalANN) :
    Φ.nonzeroParamCount = Φ.nonzeroAffineParamCount + Φ.actParamCount := by rfl
lemma hasPosDims_def (Φ : RationalANN) : Φ.HasPosDims ↔ Φ.chain.HasPosDims := by rfl
lemma wellDefinedAt_def (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) :
    Φ.WellDefinedAt x ↔ Φ.chain.WellDefinedAt x := by rfl
lemma wellDefinedOn_def (Φ : RationalANN) (s : Set (Fin Φ.inDim → ℝ)) :
    Φ.WellDefinedOn s ↔ ∀ x ∈ s, Φ.WellDefinedAt x := by rfl
lemma realize_def (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) :
    Φ.realize x = Φ.chain.realize x := by rfl
lemma realizeAt_def (Φ : RationalANN) {m n : ℕ}
    (hin : Φ.inDim = m) (hout : Φ.outDim = n) (x : Fin m → ℝ) :
    Φ.realizeAt hin hout x = castVec hout.symm (Φ.realize (castVec hin x)) := by rfl
lemma realizeScalar_def (Φ : RationalANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1) (x : ℝ) :
    Φ.realizeScalar hin hout x = Φ.realizeAt hin hout (fun _ ↦ x) 0 := by rfl

theorem one_le_length (Φ : RationalANN) : 1 ≤ Φ.length := Φ.chain.one_le_length
@[simp, grind =] lemma dimAt_zero (Φ : RationalANN) : Φ.dimAt 0 = Φ.inDim := Φ.chain.dimAt_zero
@[simp, grind =] lemma dimAt_length (Φ : RationalANN) : Φ.dimAt Φ.length = Φ.outDim :=
  Φ.chain.dimAt_length
lemma dimAt_le_maxHiddenWidth (Φ : RationalANN) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k < Φ.length) :
    Φ.dimAt k ≤ Φ.maxHiddenWidth := Φ.chain.dimAt_le_maxHiddenWidth hk₁ hk₂
lemma maxHiddenWidth_le_iff (Φ : RationalANN) {w : ℕ} :
    Φ.maxHiddenWidth ≤ w ↔ ∀ k, 1 ≤ k → k < Φ.length → Φ.dimAt k ≤ w :=
  Φ.chain.maxHiddenWidth_le_iff
lemma maxActDeg_eq_max (Φ : RationalANN) :
    Φ.maxActDeg = max Φ.maxNumDeg Φ.maxDenDeg := Φ.chain.maxActDeg_eq_max
theorem nonzeroAffineParamCount_le_affineParamCount (Φ : RationalANN) :
    Φ.nonzeroAffineParamCount ≤ Φ.affineParamCount :=
  Φ.chain.nonzeroAffineParamCount_le_affineParamCount

/-- The sparse parameter count of `Φ` is bounded by `Φ.paramCount`. -/
theorem nonzeroParamCount_le_paramCount (Φ : RationalANN) :
    Φ.nonzeroParamCount ≤ Φ.paramCount := Φ.chain.nonzeroParamCount_le_paramCount

theorem hasPosDims_iff (Φ : RationalANN) : Φ.HasPosDims ↔ ∀ k ≤ Φ.length, 0 < Φ.dimAt k :=
  Φ.chain.hasPosDims_iff
lemma inDim_pos_of_hasPosDims {Φ : RationalANN} (h : Φ.HasPosDims) : 0 < Φ.inDim :=
  Φ.chain.inDim_pos_of_hasPosDims h
lemma outDim_pos_of_hasPosDims {Φ : RationalANN} (h : Φ.HasPosDims) : 0 < Φ.outDim :=
  Φ.chain.outDim_pos_of_hasPosDims h
lemma WellDefinedOn.mono {Φ : RationalANN} {s t : Set (Fin Φ.inDim → ℝ)}
    (hw : Φ.WellDefinedOn t) (hst : s ⊆ t) : Φ.WellDefinedOn s :=
  RationalANNChain.WellDefinedOn.mono hw hst

@[simp, grind =] lemma inDim_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).inDim = m := by rfl
@[simp, grind =] lemma outDim_single {m n : ℕ} (L : AffineLayer m n) :
    (single L).outDim = n := by rfl
@[simp, grind =] lemma inDim_affine {m n : ℕ} (L : AffineLayer m n) :
    (affine L).inDim = m := by rfl
@[simp, grind =] lemma outDim_affine {m n : ℕ} (L : AffineLayer m n) :
    (affine L).outDim = n := by rfl
@[simp, grind =] lemma inDim_scalarAffine (a b : ℝ) : (scalarAffine a b).inDim = 1 := by rfl
@[simp, grind =] lemma outDim_scalarAffine (a b : ℝ) : (scalarAffine a b).outDim = 1 := by rfl
@[simp, grind =] lemma realizeAt_rfl (Φ : RationalANN) (x : Fin Φ.inDim → ℝ) :
    Φ.realizeAt rfl rfl x = Φ.realize x := by rfl
@[simp, grind =] lemma length_scalarAffine (a b : ℝ) : (scalarAffine a b).length = 1 := by rfl
@[simp, grind =] lemma hiddenLength_scalarAffine (a b : ℝ) :
    (scalarAffine a b).hiddenLength = 0 := by rfl
@[simp, grind =] lemma paramCount_scalarAffine (a b : ℝ) :
    (scalarAffine a b).paramCount = 2 := by rfl
@[simp] lemma wellDefinedOn_scalarAffine (a b : ℝ) (s : Set (Fin 1 → ℝ)) :
    (scalarAffine a b).WellDefinedOn s := fun _ _ ↦ trivial

/-- Scalar affine networks evaluate to `a * x + b`. -/
@[simp, grind =] theorem realizeScalar_scalarAffine (a b : ℝ)
    (hin : (scalarAffine a b).inDim = 1) (hout : (scalarAffine a b).outDim = 1) (x : ℝ) :
    (scalarAffine a b).realizeScalar hin hout x = a * x + b := by
  simp [realizeScalar, realizeAt, scalarAffine, affine, single, Matrix.mulVec, dotProduct]

/-- At every point `x` where `Φ.WellDefinedAt x`, `Φ.realize` is `ContDiffAt ℝ k`. -/
theorem contDiffAt_realize (Φ : RationalANN) {k : WithTop ℕ∞}
    {x : Fin Φ.inDim → ℝ} (hx : Φ.WellDefinedAt x) : ContDiffAt ℝ k Φ.realize x :=
  Φ.chain.contDiffAt_realize hx

/-- On any open set `s` where `Φ.WellDefinedOn s`, `Φ.realize` is `ContDiffOn ℝ ⊤`. -/
theorem contDiffOn_realize (Φ : RationalANN) {s : Set (Fin Φ.inDim → ℝ)}
    (hw : Φ.WellDefinedOn s) (hs : IsOpen s) : ContDiffOn ℝ ⊤ Φ.realize s :=
  Φ.chain.contDiffOn_realize hw hs

/-- Convert any standard `ANN` into a `RationalANN` equipped with shared activation `r`. -/
@[expose] def ofANN (Φ : ANN) (r : RationalActivation) : RationalANN :=
  ⟨Φ.inDim, Φ.outDim, RationalANNChain.ofANNChain Φ.chain r⟩

@[simp, grind =] lemma inDim_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).inDim = Φ.inDim := by rfl
@[simp, grind =] lemma outDim_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).outDim = Φ.outDim := by rfl
@[simp, grind =] lemma length_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).length = Φ.length := RationalANNChain.length_ofANNChain Φ.chain r
@[simp, grind =] lemma hiddenLength_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).hiddenLength = Φ.hiddenLength := by
  rw [hiddenLength_def, length_ofANN, ANN.hiddenLength_def]
@[simp, grind =] lemma dims_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).dims = Φ.dims := RationalANNChain.dims_ofANNChain Φ.chain r
@[simp, grind =] lemma dimAt_ofANN (Φ : ANN) (r : RationalActivation) (k : ℕ) :
    (ofANN Φ r).dimAt k = Φ.dimAt k := RationalANNChain.dimAt_ofANNChain Φ.chain r k
@[simp, grind =] lemma affineParamCount_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).affineParamCount = Φ.paramCount :=
  RationalANNChain.affineParamCount_ofANNChain Φ.chain r
@[simp, grind =] lemma maxHiddenWidth_ofANN (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).maxHiddenWidth = Φ.maxHiddenWidth := by
  rw [maxHiddenWidth_def, ANN.maxHiddenWidth_def, length_ofANN]
  exact Finset.sup_congr rfl fun k _ ↦ dimAt_ofANN Φ r k

/-- Exact maximum numerator degree of `ofANN Φ r` when `Φ.HasPosDims`. -/
theorem maxNumDeg_ofANN (Φ : ANN) (r : RationalActivation) (hpos : Φ.HasPosDims) :
    (ofANN Φ r).maxNumDeg = if Φ.hiddenLength = 0 then 0 else r.numDeg := by
  rw [ANN.hasPosDims_iff] at hpos; rcases Φ with ⟨m, n, c⟩; cases c with
  | single _ => rfl
  | cons head tail =>
    rename_i k
    have hk : 0 < k := by simpa using hpos 1 (by simp)
    have hne : (ANN.mk m n (ANNChain.cons head tail)).hiddenLength ≠ 0 := by
      have := tail.one_le_length; simp [ANN.hiddenLength_def]; omega
    split_ifs with h0
    · exact (hne h0).elim
    · change max (RationalLayer.shared head r).maxNumDeg _ = r.numDeg
      rw [RationalLayer.maxNumDeg_shared_of_pos hk head r]
      exact max_eq_left (RationalANNChain.maxNumDeg_ofANNChain_le tail r)

/-- Exact maximum denominator degree of `ofANN Φ r` when `Φ.HasPosDims`. -/
theorem maxDenDeg_ofANN (Φ : ANN) (r : RationalActivation) (hpos : Φ.HasPosDims) :
    (ofANN Φ r).maxDenDeg = if Φ.hiddenLength = 0 then 0 else r.denDeg := by
  rw [ANN.hasPosDims_iff] at hpos; rcases Φ with ⟨m, n, c⟩; cases c with
  | single _ => rfl
  | cons head tail =>
    rename_i k
    have hk : 0 < k := by simpa using hpos 1 (by simp)
    have hne : (ANN.mk m n (ANNChain.cons head tail)).hiddenLength ≠ 0 := by
      have := tail.one_le_length; simp [ANN.hiddenLength_def]; omega
    split_ifs with h0
    · exact (hne h0).elim
    · change max (RationalLayer.shared head r).maxDenDeg _ = r.denDeg
      rw [RationalLayer.maxDenDeg_shared_of_pos hk head r]
      exact max_eq_left (RationalANNChain.maxDenDeg_ofANNChain_le tail r)

private lemma actParamCount_ofANNChain_le :
    ∀ {m n : ℕ} (c : ANNChain m n) (r : RationalActivation),
      (RationalANNChain.ofANNChain c r).actParamCount ≤ c.paramCount * r.paramCount
  | _, _, ANNChain.single _, _ => by simp [RationalANNChain.ofANNChain]
  | m, _, ANNChain.cons (k := k) _ tail, r => by
    have ih := actParamCount_ofANNChain_le tail r
    simp only [RationalANNChain.ofANNChain, RationalANNChain.actParamCount_cons,
      RationalLayer.actParamCount_shared, ANNChain.paramCount_cons]
    calc k * r.paramCount + (RationalANNChain.ofANNChain tail r).actParamCount
        ≤ k * (m + 1) * r.paramCount + tail.paramCount * r.paramCount :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right k (Nat.succ_pos m))) ih
      _ = (k * (m + 1) + tail.paramCount) * r.paramCount := by ring

/-- Upper bound `(ofANN Φ r).paramCount ≤ Φ.paramCount * (r.paramCount + 1)`. -/
theorem paramCount_ofANN_le (Φ : ANN) (r : RationalActivation) :
    (ofANN Φ r).paramCount ≤ Φ.paramCount * (r.paramCount + 1) := by
  rw [paramCount_def, affineParamCount_ofANN]
  calc Φ.paramCount + (ofANN Φ r).actParamCount
      ≤ Φ.paramCount + Φ.paramCount * r.paramCount :=
        Nat.add_le_add_left (actParamCount_ofANNChain_le Φ.chain r) _
    _ = Φ.paramCount * (r.paramCount + 1) := by ring

/-- Realization of `ofANN Φ r` agrees with `Φ.realize r.eval`. -/
@[simp, grind =] theorem realize_ofANN (Φ : ANN) (r : RationalActivation)
    (x : Fin Φ.inDim → ℝ) : (ofANN Φ r).realize x = Φ.realize r.eval x :=
  RationalANNChain.realize_ofANNChain Φ.chain r x

/-- Any `ANN` converted with a globally pole-free activation `r` is well-defined on `s`. -/
theorem wellDefinedOn_ofANN (Φ : ANN) {r : RationalActivation}
    (hr : r.PoleFreeOn Set.univ) (s : Set (Fin Φ.inDim → ℝ)) :
    (ofANN Φ r).WellDefinedOn s :=
  RationalANNChain.wellDefinedOn_ofANNChain Φ.chain hr s

end RationalANN

end RationalChainsAndBundledANN

end NeuralNetwork
