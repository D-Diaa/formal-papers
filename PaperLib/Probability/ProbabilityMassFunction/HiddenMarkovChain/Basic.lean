/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.MeasureTheory.MeasurableSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite-State Hidden Markov Chains, Filtrations, and Nonlinear Filtering

This module provides general, paper-independent definitions and foundational lemmas for
discrete-time finite-state, finite-alphabet hidden Markov models
(`PaperLib.ProbabilityTheory.HiddenMarkovChain`) on canonical `Mathlib` and `PaperLib` carriers,
proved under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.measureApply`, `PaperLib.ProbabilityTheory.measureVar`,
  `PaperLib.ProbabilityTheory.colAt`: finite state-space expectation pairing, variance, and
  matrix column extraction.
- `PaperLib.ProbabilityTheory.latticeCoord`, `PaperLib.ProbabilityTheory.latticeAvg`,
  `PaperLib.ProbabilityTheory.latticeCoeff`: simplex/lattice basis coordinates, mean component,
  and slope coordinates.
- `PaperLib.ProbabilityTheory.HiddenMarkovChain`: finite-state, finite-alphabet hidden Markov
  model pairing a prior (`ProbabilityTheory.IsProbDist`), a row-stochastic transition matrix
  (`Matrix.rowStochastic`), and row-stochastic emissions on `Fin (m + 1)`.
- `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsPush`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.emitDrift`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.stateVarOp`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsNoiseCov`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryPosEmit`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryNegEmit`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryObsVar`: observation pushforward, emission
  drift, state-increment variance operator, observation-noise covariance, and binary
  specializations.
- `PaperLib.ProbabilityTheory.obsHistory`, `PaperLib.ProbabilityTheory.obsFiltration`,
  `PaperLib.ProbabilityTheory.hmmFiltration`, `PaperLib.ProbabilityTheory.stepMidSigma`,
  `PaperLib.ProbabilityTheory.IsHMMRealization`: observation histories, observation and joint
  filtrations, and filtered HMM realizations.
- `PaperLib.ProbabilityTheory.posteriorMeasure`, `PaperLib.ProbabilityTheory.posteriorApply`,
  `PaperLib.ProbabilityTheory.nextTokenPred`, `PaperLib.ProbabilityTheory.stateMartingaleInc`,
  `PaperLib.ProbabilityTheory.obsMartingaleInc`: conditional nonlinear filter posterior,
  next-token predictor, and state/observation martingale increments.
- `PaperLib.ProbabilityTheory.unnormForward`, `PaperLib.ProbabilityTheory.prefixPathProb`,
  `PaperLib.ProbabilityTheory.pathProb`, `PaperLib.ProbabilityTheory.pathPosteriorAt`,
  `PaperLib.ProbabilityTheory.pathPosterior`: sample-path forward filtering recursions and
  conditional path posteriors.

## Main results

- `PaperLib.ProbabilityTheory.measureApply_add_right`,
  `PaperLib.ProbabilityTheory.measureApply_smul_right`,
  `PaperLib.ProbabilityTheory.measureApply_nonneg`,
  `PaperLib.ProbabilityTheory.measureVar_nonneg`: linearity, monotonicity, and variance
  nonnegativity for finite distribution pairings.
- `PaperLib.ProbabilityTheory.HiddenMarkovChain.nonempty_state`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.prior_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.sum_prior`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.trans_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.sum_trans`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.emit_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.sum_emit`: basic nonnegativity and normalization
  properties of `HiddenMarkovChain`.
- `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsPush_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.sum_obsPush`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.isProbDist_obsPush`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.stateVarOp_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryPosEmit_add_binaryNegEmit`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryObsVar_nonneg`: semantic pushforward,
  state-variance nonnegativity, and binary emission/variance properties.
- `PaperLib.ProbabilityTheory.swapBoolHiddenMarkovChain`,
  `PaperLib.ProbabilityTheory.exists_hiddenMarkovChain_fin_two`,
  `PaperLib.ProbabilityTheory.not_hiddenMarkovChain_zero_prior`: explicit positive $2$-state,
  $2$-symbol witness and zero-prior refutation.
- `PaperLib.ProbabilityTheory.measurable_obsHistory`,
  `PaperLib.ProbabilityTheory.obsFiltration_zero`,
  `PaperLib.ProbabilityTheory.obsFiltration_le_hmmFiltration`,
  `PaperLib.ProbabilityTheory.stepMidSigma_le`: observation history measurability and filtration
  boundary and inclusion properties.
- `PaperLib.ProbabilityTheory.HiddenMarkovChain.unnormForward_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.prefixPathProb_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.pathProb_nonneg`,
  `PaperLib.ProbabilityTheory.HiddenMarkovChain.pathPosteriorAt_nonneg`: nonnegativity of
  sample-path forward filtering weights, path probabilities, and path posteriors.

## References

- Y. Ephraim and N. Merhav, *Hidden Markov processes*, IEEE Transactions on Information Theory
  48 (2002), 1518–1569, doi:10.1109/tit.2002.1003838.
- R. Douc, É. Moulines, P. Priouret, and P. Soulier, *Markov Chains*, Springer, Cham, 2018,
  doi:10.1007/978-3-319-97704-1.
- W. Zucchini, I. L. MacDonald, and R. Langrock, *Hidden Markov Models for Time Series*,
  Chapman and Hall/CRC, 2017, doi:10.1201/b20790.
- J. R. Norris, *Markov Chains*, Cambridge Series in Statistical and Probabilistic Mathematics 2,
  Cambridge University Press, 1997, doi:10.1017/cbo9780511810633.

## Tags

hidden Markov chain, filtration, nonlinear filtering, forward algorithm, martingale increment
-/

open MeasureTheory ProbabilityTheory Matrix BigOperators

public section

namespace PaperLib.ProbabilityTheory

/-! ### Finite distribution functionals and lattice coordinates -/

section PairingAndLattice

/-- Pairing `ρ(f) = ∑ x, ρ(x) f(x)` between a weight function `ρ : S → ℝ` and `f : S → ℝ`
on a finite type `S`. -/
@[expose] def measureApply {S : Type*} [Fintype S] (ρ f : S → ℝ) : ℝ :=
  ∑ x : S, ρ x * f x

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.measureApply`. -/
theorem measureApply_apply {S : Type*} [Fintype S] (ρ f : S → ℝ) :
    measureApply ρ f = ∑ x : S, ρ x * f x := rfl

/-- Additivity of `PaperLib.ProbabilityTheory.measureApply` in its observable argument. -/
theorem measureApply_add_right {S : Type*} [Fintype S] (ρ f g : S → ℝ) :
    measureApply ρ (fun x ↦ f x + g x) = measureApply ρ f + measureApply ρ g := by
  simp only [measureApply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `PaperLib.ProbabilityTheory.measureApply` in its observable argument. -/
theorem measureApply_smul_right {S : Type*} [Fintype S] (ρ : S → ℝ) (c : ℝ) (f : S → ℝ) :
    measureApply ρ (fun x ↦ c * f x) = c * measureApply ρ f := by
  simp only [measureApply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- Nonnegativity of `PaperLib.ProbabilityTheory.measureApply` for nonnegative weights and
observables. -/
theorem measureApply_nonneg {S : Type*} [Fintype S] {ρ f : S → ℝ}
    (hρ : ∀ x, 0 ≤ ρ x) (hf : ∀ x, 0 ≤ f x) : 0 ≤ measureApply ρ f :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hρ x) (hf x)

/-- Conditional variance `ρ(f^2) - ρ(f)^2` of `f : S → ℝ` under `ρ : S → ℝ`. -/
@[expose] def measureVar {S : Type*} [Fintype S] (ρ f : S → ℝ) : ℝ :=
  measureApply ρ (fun x ↦ f x ^ 2) - measureApply ρ f ^ 2

/-- Coordinate sum formula for `PaperLib.ProbabilityTheory.measureVar`. -/
theorem measureVar_apply {S : Type*} [Fintype S] (ρ f : S → ℝ) :
    measureVar ρ f = (∑ x : S, ρ x * f x ^ 2) - (∑ x : S, ρ x * f x) ^ 2 := rfl

/-- Variance `measureVar ρ f` is nonnegative whenever `ρ` is a probability distribution. -/
theorem measureVar_nonneg {S : Type*} [Fintype S] {ρ : S → ℝ} (hρ : IsProbDist ρ) (f : S → ℝ) :
    0 ≤ measureVar ρ f := by
  let m := measureApply ρ f
  have hsum : ∑ x : S, ρ x * (f x - m) ^ 2 = measureVar ρ f := by
    have h1 : ∀ x : S, ρ x * (f x - m) ^ 2 = ρ x * f x ^ 2 - 2 * m * (ρ x * f x) + m ^ 2 * ρ x :=
      fun x ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hρ.sum_eq_one, measureVar_apply]
    change (∑ x : S, ρ x * f x ^ 2) - 2 * m * m + m ^ 2 * 1 =
      (∑ x : S, ρ x * f x ^ 2) - m ^ 2
    ring
  rw [← hsum]
  exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hρ.nonneg x) (sq_nonneg _)

/-- The `x`-th column `v(:, x) : Fin m → ℝ` of a matrix `v : Matrix (Fin m) S ℝ`. -/
@[expose] def colAt {S : Type*} {m : ℕ} (v : Matrix (Fin m) S ℝ) (x : S) : Fin m → ℝ :=
  fun i ↦ v i x

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.colAt`. -/
theorem colAt_apply {S : Type*} {m : ℕ} (v : Matrix (Fin m) S ℝ) (x : S) (i : Fin m) :
    colAt v x i = v i x := rfl

/-- Lattice coordinate map `e : Fin (m + 1) → Fin m → ℝ` sending `0` to `-1` in every coordinate
and `i.succ` (`1 ≤ i ≤ m`) to the `i`-th standard basis vector. -/
@[expose] def latticeCoord (m : ℕ) (z : Fin (m + 1)) : Fin m → ℝ :=
  Fin.cases (fun _ ↦ (-1 : ℝ)) (fun i j ↦ if j = i then (1 : ℝ) else 0) z

/-- Value of `PaperLib.ProbabilityTheory.latticeCoord` at index `0`. -/
@[simp]
theorem latticeCoord_zero (m : ℕ) (j : Fin m) :
    latticeCoord m 0 j = -1 := rfl

/-- Value of `PaperLib.ProbabilityTheory.latticeCoord` at successor index `i.succ`. -/
theorem latticeCoord_succ (m : ℕ) (i j : Fin m) :
    latticeCoord m i.succ j = if j = i then 1 else 0 := rfl

/-- Mean component `(m + 1)⁻¹ ∑ z, s(z)` in the lattice coordinate decomposition of
`s : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def latticeAvg {m : ℕ} (s : Fin (m + 1) → ℝ) : ℝ :=
  ((m : ℝ) + 1)⁻¹ * ∑ z : Fin (m + 1), s z

/-- Slope vector `s(i + 1) - latticeAvg s` in the lattice coordinate decomposition of
`s : Fin (m + 1) → ℝ`. -/
@[expose] noncomputable def latticeCoeff {m : ℕ} (s : Fin (m + 1) → ℝ) : Fin m → ℝ :=
  fun i ↦ s i.succ - latticeAvg s

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.latticeCoeff`. -/
theorem latticeCoeff_apply {m : ℕ} (s : Fin (m + 1) → ℝ) (i : Fin m) :
    latticeCoeff s i = s i.succ - latticeAvg s := rfl

end PairingAndLattice

/-! ### Finite-state, finite-observation Hidden Markov Model -/

/-- A discrete-time finite-state, finite-vocabulary hidden Markov model on state space `S` and
alphabet `Fin (m + 1)`: `prior` is a probability distribution (`ProbabilityTheory.IsProbDist`),
`trans ∈ Matrix.rowStochastic ℝ S`, and every row of `emit` is a probability distribution. -/
@[ext]
structure HiddenMarkovChain (S : Type*) [Fintype S] [DecidableEq S] (m : ℕ) where
  /-- Initial state distribution on `S`. -/
  prior : S → ℝ
  /-- Proof that `prior` is a probability distribution on `S`. -/
  prior_isProbDist : IsProbDist prior
  /-- State Markov transition matrix. -/
  trans : Matrix S S ℝ
  /-- Proof that `trans` is row stochastic. -/
  trans_mem_rowStochastic : trans ∈ Matrix.rowStochastic ℝ S
  /-- State-to-symbol emission matrix of size `|S| × (m + 1)`. -/
  emit : Matrix S (Fin (m + 1)) ℝ
  /-- Proof that every row of `emit` is a probability distribution on `Fin (m + 1)`. -/
  emit_row_isProbDist : ∀ x : S, IsProbDist (emit x)

namespace HiddenMarkovChain

section Basic
variable {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}

/-- A `HiddenMarkovChain` forces its finite state space `S` to be nonempty. -/
theorem nonempty_state (H : HiddenMarkovChain S m) : Nonempty S :=
  H.prior_isProbDist.nonempty

/-- Every entry of `H.prior` is nonnegative. -/
theorem prior_nonneg (H : HiddenMarkovChain S m) (x : S) : 0 ≤ H.prior x :=
  H.prior_isProbDist.nonneg x

/-- The initial state distribution `H.prior` sums to `1`. -/
@[simp]
theorem sum_prior (H : HiddenMarkovChain S m) : ∑ x : S, H.prior x = 1 :=
  H.prior_isProbDist.sum_eq_one

/-- Every entry of the transition matrix `H.trans` is nonnegative. -/
theorem trans_nonneg (H : HiddenMarkovChain S m) (x y : S) : 0 ≤ H.trans x y :=
  Matrix.nonneg_of_mem_rowStochastic H.trans_mem_rowStochastic

/-- Each row of the transition matrix `H.trans` sums to `1`. -/
@[simp]
theorem sum_trans (H : HiddenMarkovChain S m) (x : S) : ∑ y : S, H.trans x y = 1 :=
  Matrix.sum_row_of_mem_rowStochastic H.trans_mem_rowStochastic x

/-- Every entry of the emission matrix `H.emit` is nonnegative. -/
theorem emit_nonneg (H : HiddenMarkovChain S m) (x : S) (z : Fin (m + 1)) : 0 ≤ H.emit x z :=
  (H.emit_row_isProbDist x).nonneg z

/-- Each row of the emission matrix `H.emit` sums to `1`. -/
@[simp]
theorem sum_emit (H : HiddenMarkovChain S m) (x : S) : ∑ z : Fin (m + 1), H.emit x z = 1 :=
  (H.emit_row_isProbDist x).sum_eq_one

/-- Observation pushforward `(ρ C)(z) = ∑ x, ρ(x) C(x, z)` mapping a measure on `S` to a measure
on `Fin (m + 1)`. -/
@[expose] def obsPush (H : HiddenMarkovChain S m) (ρ : S → ℝ) (z : Fin (m + 1)) : ℝ :=
  ∑ x : S, ρ x * H.emit x z

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsPush`. -/
theorem obsPush_apply (H : HiddenMarkovChain S m) (ρ : S → ℝ) (z : Fin (m + 1)) :
    H.obsPush ρ z = ∑ x : S, ρ x * H.emit x z := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsPush` for nonnegative
state weights. -/
theorem obsPush_nonneg (H : HiddenMarkovChain S m) {ρ : S → ℝ} (hρ : ∀ x, 0 ≤ ρ x)
    (z : Fin (m + 1)) : 0 ≤ H.obsPush ρ z :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (hρ x) (H.emit_nonneg x z)

/-- Total mass preservation for `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsPush`. -/
theorem sum_obsPush (H : HiddenMarkovChain S m) (ρ : S → ℝ) :
    ∑ z : Fin (m + 1), H.obsPush ρ z = ∑ x : S, ρ x := by
  simp only [obsPush]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum, H.sum_emit, mul_one]

/-- The observation pushforward of a probability distribution is a probability distribution on
`Fin (m + 1)`. -/
theorem isProbDist_obsPush (H : HiddenMarkovChain S m) {ρ : S → ℝ} (hρ : IsProbDist ρ) :
    IsProbDist (H.obsPush ρ) :=
  isProbDist_iff.mpr ⟨H.obsPush_nonneg hρ.nonneg, (H.sum_obsPush ρ).trans hρ.sum_eq_one⟩

/-- Lattice emission drift vector `c(x)_i = C(x, i + 1) - C(x, 0)` for `x : S` and `i : Fin m`. -/
@[expose] def emitDrift (H : HiddenMarkovChain S m) (x : S) : Fin m → ℝ :=
  fun i ↦ H.emit x i.succ - H.emit x 0

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.emitDrift`. -/
theorem emitDrift_apply (H : HiddenMarkovChain S m) (x : S) (i : Fin m) :
    H.emitDrift x i = H.emit x i.succ - H.emit x 0 := rfl

/-- Conditional state-increment variance operator
`(Γ f)(x) = ∑ y, A(x, y) f(y)^2 - ((A f)(x))^2`. -/
@[expose] def stateVarOp (H : HiddenMarkovChain S m) (f : S → ℝ) (x : S) : ℝ :=
  (∑ y : S, H.trans x y * f y ^ 2) - (H.trans *ᵥ f) x ^ 2

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.stateVarOp`. -/
theorem stateVarOp_apply (H : HiddenMarkovChain S m) (f : S → ℝ) (x : S) :
    H.stateVarOp f x = (∑ y : S, H.trans x y * f y ^ 2) - (H.trans *ᵥ f) x ^ 2 := rfl

/-- Nonnegativity of `PaperLib.ProbabilityTheory.HiddenMarkovChain.stateVarOp` at every state. -/
theorem stateVarOp_nonneg (H : HiddenMarkovChain S m) (f : S → ℝ) (x : S) :
    0 ≤ H.stateVarOp f x := by
  have hrow : IsProbDist (H.trans x) := isProbDist_iff.mpr ⟨H.trans_nonneg x, H.sum_trans x⟩
  have hvar := measureVar_nonneg hrow f
  simpa only [stateVarOp, measureVar, measureApply, Matrix.mulVec, dotProduct] using hvar

/-- Conditional observation-noise covariance matrix
`R(x) = diag(c(x)) + C(x, 0) (I + 1 1ᵀ) - c(x) c(x)ᵀ`. -/
@[expose] def obsNoiseCov (H : HiddenMarkovChain S m) (x : S) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (H.emitDrift x) +
    H.emit x 0 • ((1 : Matrix (Fin m) (Fin m) ℝ) + Matrix.of (fun _ _ ↦ (1 : ℝ))) -
    Matrix.vecMulVec (H.emitDrift x) (H.emitDrift x)

/-- Entrywise evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.obsNoiseCov`. -/
theorem obsNoiseCov_apply (H : HiddenMarkovChain S m) (x : S) (i j : Fin m) :
    H.obsNoiseCov x i j =
      (if i = j then H.emitDrift x i else 0) +
        H.emit x 0 * ((if i = j then 1 else 0) + 1) -
        H.emitDrift x i * H.emitDrift x j := by
  simp only [obsNoiseCov, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Matrix.vecMulVec_apply]

/-- Binary-HMM positive emission probability `C(x, 1)` for `m = 1`. -/
@[expose] def binaryPosEmit (H₁ : HiddenMarkovChain S 1) (x : S) : ℝ :=
  H₁.emit x 1

/-- Evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryPosEmit`. -/
theorem binaryPosEmit_apply (H₁ : HiddenMarkovChain S 1) (x : S) :
    binaryPosEmit H₁ x = H₁.emit x 1 := rfl

/-- Binary-HMM negative emission probability `C(x, 0)` for `m = 1`. -/
@[expose] def binaryNegEmit (H₁ : HiddenMarkovChain S 1) (x : S) : ℝ :=
  H₁.emit x 0

/-- Evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryNegEmit`. -/
theorem binaryNegEmit_apply (H₁ : HiddenMarkovChain S 1) (x : S) :
    binaryNegEmit H₁ x = H₁.emit x 0 := rfl

/-- In a binary HMM (`m = 1`), the positive and negative emission probabilities at state `x` sum
to `1`. -/
theorem binaryPosEmit_add_binaryNegEmit (H₁ : HiddenMarkovChain S 1) (x : S) :
    H₁.binaryPosEmit x + H₁.binaryNegEmit x = 1 := by
  have hsum := H₁.sum_emit x
  rw [Fin.sum_univ_two, add_comm] at hsum
  exact hsum

/-- Binary-HMM scalar observation variance `1 - c(x)^2` for `m = 1`. -/
@[expose] def binaryObsVar (H₁ : HiddenMarkovChain S 1) (x : S) : ℝ :=
  1 - H₁.emitDrift x 0 ^ 2

/-- Evaluation of `PaperLib.ProbabilityTheory.HiddenMarkovChain.binaryObsVar`. -/
theorem binaryObsVar_apply (H₁ : HiddenMarkovChain S 1) (x : S) :
    binaryObsVar H₁ x = 1 - H₁.emitDrift x 0 ^ 2 := rfl

/-- In a binary HMM (`m = 1`), the scalar observation variance `binaryObsVar H₁ x` is
nonnegative. -/
theorem binaryObsVar_nonneg (H₁ : HiddenMarkovChain S 1) (x : S) :
    0 ≤ H₁.binaryObsVar x := by
  have h0 : 0 ≤ H₁.emit x 0 := H₁.emit_nonneg x 0
  have h1 : 0 ≤ H₁.emit x 1 := H₁.emit_nonneg x 1
  have hsum := H₁.sum_emit x
  rw [Fin.sum_univ_two] at hsum
  have hsq : (1 : ℝ) = (H₁.emit x 0 + H₁.emit x 1) ^ 2 := by rw [hsum, one_pow]
  have hprod : 1 - (H₁.emit x 1 - H₁.emit x 0) ^ 2 = 4 * H₁.emit x 0 * H₁.emit x 1 := by
    calc
      1 - (H₁.emit x 1 - H₁.emit x 0) ^ 2
        = (H₁.emit x 0 + H₁.emit x 1) ^ 2 - (H₁.emit x 1 - H₁.emit x 0) ^ 2 := by rw [← hsq]
      _ = 4 * H₁.emit x 0 * H₁.emit x 1 := by ring
  rw [binaryObsVar_apply, emitDrift_apply, Fin.succ_zero_eq_one, hprod]
  exact mul_nonneg (mul_nonneg (by norm_num) h0) h1

end Basic

end HiddenMarkovChain

/-! ### Non-vacuity and negative witnesses for `HiddenMarkovChain` -/

section Witnesses

/-- Concrete $2$-state, $2$-symbol symmetric hidden Markov chain on `Fin 2`. -/
@[expose] noncomputable def swapBoolHiddenMarkovChain : HiddenMarkovChain (Fin 2) 1 where
  prior := ![1 / 2, 1 / 2]
  prior_isProbDist := by
    rw [isProbDist_iff, Fin.sum_univ_two]
    exact ⟨fun x ↦ by fin_cases x <;> norm_num, by norm_num⟩
  trans := Matrix.of ![![2 / 3, 1 / 3], ![1 / 3, 2 / 3]]
  trans_mem_rowStochastic := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  emit := Matrix.of ![![1 / 4, 3 / 4], ![3 / 4, 1 / 4]]
  emit_row_isProbDist := fun x ↦ by
    rw [isProbDist_iff, Fin.sum_univ_two]
    fin_cases x <;> exact ⟨fun z ↦ by fin_cases z <;> norm_num, by norm_num⟩

/-- Existence of a non-degenerate $2$-state, $2$-symbol hidden Markov chain with strictly positive
transition and emission entries. -/
theorem exists_hiddenMarkovChain_fin_two :
    ∃ H : HiddenMarkovChain (Fin 2) 1,
      (∀ x y : Fin 2, 0 < H.trans x y) ∧ (∀ x z : Fin 2, 0 < H.emit x z) := by
  refine ⟨swapBoolHiddenMarkovChain, ?_, ?_⟩
  · intro x y
    fin_cases x <;> fin_cases y <;> norm_num [swapBoolHiddenMarkovChain]
  · intro x z
    fin_cases x <;> fin_cases z <;> norm_num [swapBoolHiddenMarkovChain]

/-- The identically zero prior does not form a valid `HiddenMarkovChain` on `Fin 2`. -/
theorem not_hiddenMarkovChain_zero_prior :
    ¬ ∃ H : HiddenMarkovChain (Fin 2) 1, H.prior = 0 := by
  rintro ⟨H, h0⟩
  have hsum := H.sum_prior
  simp only [h0, Pi.zero_apply, Finset.sum_const_zero, zero_ne_one] at hsum

end Witnesses

/-! ### Filtrations, HMM realizations, nonlinear filter, and martingale increments -/

section FiltrationsAndFilter

/-- Observation history `(Z₁(ω), …, Zₜ(ω)) : Fin t → Fin (m + 1)` up to discrete time `t`. -/
@[expose] def obsHistory {Ω : Type*} {m : ℕ} (Z : ℕ → Ω → Fin (m + 1)) (t : ℕ) (ω : Ω) :
    Fin t → Fin (m + 1) :=
  fun s ↦ Z (s.1 + 1) ω

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.obsHistory`. -/
theorem obsHistory_apply {Ω : Type*} {m : ℕ} (Z : ℕ → Ω → Fin (m + 1)) (t : ℕ) (ω : Ω)
    (s : Fin t) :
    obsHistory Z t ω s = Z (s.1 + 1) ω := rfl

/-- Measurability of the observation history map `obsHistory Z t` when each `Z s` is measurable. -/
@[fun_prop]
theorem measurable_obsHistory {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) :
    Measurable (obsHistory Z t) :=
  Measurable.of_eval fun s ↦ hZ (s.1 + 1)

/-- Observation filtration `𝒵ₜ = σ(Z₁, …, Zₜ)` with `𝒵₀ = ⊥`, assuming each `Z s` is
measurable. -/
@[expose] def obsFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {m : ℕ}
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) : Filtration ℕ mΩ where
  seq t := ⨆ s ∈ Finset.Icc 1 t, MeasurableSpace.comap (Z s) inferInstance
  mono' _ _ hle := biSup_mono fun _ hs ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1, (Finset.mem_Icc.mp hs).2.trans hle⟩
  le' _ := iSup₂_le fun s _ ↦ (hZ s).comap_le

/-- Evaluation of `PaperLib.ProbabilityTheory.obsFiltration` at discrete time `t`. -/
theorem obsFiltration_apply {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) :
    obsFiltration Z hZ t = ⨆ s ∈ Finset.Icc 1 t, MeasurableSpace.comap (Z s) inferInstance :=
  rfl

/-- At time `0`, `PaperLib.ProbabilityTheory.obsFiltration` equals `⊥`. -/
@[simp]
theorem obsFiltration_zero {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) :
    obsFiltration Z hZ 0 = ⊥ := by
  change (⨆ s ∈ Finset.Icc 1 0, MeasurableSpace.comap (Z s) inferInstance) = ⊥
  simp only [Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.notMem_empty, iSup_false, iSup_bot]

/-- Full canonical HMM filtration `ℱₜ = σ(X₀, Z₁, X₁, …, Zₜ, Xₜ)`. -/
@[expose] def hmmFiltration {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {m : ℕ}
    (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hX : ∀ s, Measurable (X s)) (hZ : ∀ s, Measurable (Z s)) : Filtration ℕ mΩ where
  seq t :=
    (⨆ s ∈ Finset.Iic t, MeasurableSpace.comap (X s) inferInstance) ⊔ obsFiltration Z hZ t
  mono' _ _ hle := sup_le_sup
    (biSup_mono fun _ hs ↦ Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hs).trans hle))
    ((obsFiltration Z hZ).mono hle)
  le' t := sup_le (iSup₂_le fun s _ ↦ (hX s).comap_le) ((obsFiltration Z hZ).le t)

/-- Evaluation of `PaperLib.ProbabilityTheory.hmmFiltration` at discrete time `t`. -/
theorem hmmFiltration_apply {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {m : ℕ}
    (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hX : ∀ s, Measurable (X s)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) :
    hmmFiltration X Z hX hZ t =
      (⨆ s ∈ Finset.Iic t, MeasurableSpace.comap (X s) inferInstance) ⊔ obsFiltration Z hZ t :=
  rfl

/-- The observation filtration `obsFiltration Z hZ t` is contained in
`hmmFiltration X Z hX hZ t`. -/
theorem obsFiltration_le_hmmFiltration {Ω S : Type*} [MeasurableSpace Ω]
    [MeasurableSpace S] {m : ℕ} (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hX : ∀ s, Measurable (X s)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) :
    obsFiltration Z hZ t ≤ hmmFiltration X Z hX hZ t :=
  le_sup_right

/-- Intermediate sigma-algebra `𝒢_{t+1} = ℱₜ ⊔ 𝒵_{t+1}` used for conditional state-increment
moments. -/
@[expose, instance_reducible]
def stepMidSigma {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {m : ℕ}
    (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hX : ∀ s, Measurable (X s)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) : MeasurableSpace Ω :=
  hmmFiltration X Z hX hZ t ⊔ obsFiltration Z hZ (t + 1)

/-- `stepMidSigma X Z hX hZ t` is a sub-sigma-algebra of `mΩ`. -/
theorem stepMidSigma_le {Ω S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace S] {m : ℕ}
    (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hX : ∀ s, Measurable (X s)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) :
    stepMidSigma X Z hX hZ t ≤ mΩ :=
  sup_le ((hmmFiltration X Z hX hZ).le t) ((obsFiltration Z hZ).le (t + 1))

/-- Predicate asserting that `(X, Z)` on probability space `(Ω, P)` realizes the graphical model
`HMM(μ, A, C)`: `X₀ ~ μ` and given `ℱₜ`, `(X_{t+1}, Z_{t+1})` has joint conditional law
`A(Xₜ, x') C(Xₜ, z)`. -/
structure IsHMMRealization {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] {m : ℕ}
    (H : HiddenMarkovChain S m) (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1)) : Prop where
  /-- Measurability of state coordinates `Xₜ`. -/
  measurable_state : ∀ t, Measurable (X t)
  /-- Measurability of observation coordinates `Zₜ`. -/
  measurable_obs : ∀ t, Measurable (Z t)
  /-- Initial distribution `P(X₀ = x) = μ(x)`. -/
  init_prob : ∀ x : S, P.real (X 0 ⁻¹' {x}) = H.prior x
  /-- One-step graphical-model transition/emission law given `ℱₜ`:
  `P(X_{t+1} = x', Z_{t+1} = z | ℱₜ) = A(Xₜ, x') C(Xₜ, z)` `P`-a.s. -/
  step_condExp : ∀ (t : ℕ) (x' : S) (z : Fin (m + 1)),
    P[fun ω ↦ if X (t + 1) ω = x' ∧ Z (t + 1) ω = z then (1 : ℝ) else 0 |
        hmmFiltration X Z measurable_state measurable_obs t] =ᵐ[P]
      fun ω ↦ H.trans (X t ω) x' * H.emit (X t ω) z

/-- Nonlinear filter posterior `πₜ(ω)(x) = E[1_{Xₜ = x} | 𝒵ₜ](ω)`. -/
@[expose] noncomputable def posteriorMeasure {Ω S : Type*} [MeasurableSpace Ω] [DecidableEq S]
    {m : ℕ} (P : Measure Ω) (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hZ : ∀ s, Measurable (Z s)) (t : ℕ) (ω : Ω) (x : S) : ℝ :=
  P[fun ω' ↦ if X t ω' = x then (1 : ℝ) else 0 | obsFiltration Z hZ t] ω

/-- Random-function pairing `πₜ(F)(ω) = ∑ x, πₜ(ω)(x) F(ω)(x)`. -/
@[expose] noncomputable def posteriorApply {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {m : ℕ} (P : Measure Ω) (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hZ : ∀ s, Measurable (Z s)) (t : ℕ) (F : Ω → S → ℝ) (ω : Ω) : ℝ :=
  measureApply (posteriorMeasure P X Z hZ t ω) (F ω)

/-- Coordinate sum formula for `PaperLib.ProbabilityTheory.posteriorApply`. -/
theorem posteriorApply_apply {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    {m : ℕ} (P : Measure Ω) (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (hZ : ∀ s, Measurable (Z s)) (t : ℕ) (F : Ω → S → ℝ) (ω : Ω) :
    posteriorApply P X Z hZ t F ω = ∑ x : S, posteriorMeasure P X Z hZ t ω x * F ω x := rfl

/-- Next-token conditional prediction `pₜ(ω)(z) = (πₜ(ω) C)(z)`. -/
@[expose] noncomputable def nextTokenPred {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [DecidableEq S] {m : ℕ} (H : HiddenMarkovChain S m) (P : Measure Ω) (X : ℕ → Ω → S)
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) (ω : Ω)
    (z : Fin (m + 1)) : ℝ :=
  H.obsPush (posteriorMeasure P X Z hZ t ω) z

/-- Coordinate sum formula for `PaperLib.ProbabilityTheory.nextTokenPred`. -/
theorem nextTokenPred_apply {Ω S : Type*} [MeasurableSpace Ω] [Fintype S] [DecidableEq S]
    {m : ℕ} (H : HiddenMarkovChain S m) (P : Measure Ω) (X : ℕ → Ω → S)
    (Z : ℕ → Ω → Fin (m + 1)) (hZ : ∀ s, Measurable (Z s)) (t : ℕ) (ω : Ω)
    (z : Fin (m + 1)) :
    nextTokenPred H P X Z hZ t ω z = ∑ x : S, posteriorMeasure P X Z hZ t ω x * H.emit x z :=
  rfl

/-- State martingale increment `f(X_{t+1}(ω)) - (A f)(Xₜ(ω))`. -/
@[expose] def stateMartingaleInc {Ω S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (H : HiddenMarkovChain S m) (X : ℕ → Ω → S) (t : ℕ) (f : S → ℝ) (ω : Ω) : ℝ :=
  f (X (t + 1) ω) - (H.trans *ᵥ f) (X t ω)

/-- Evaluation of `PaperLib.ProbabilityTheory.stateMartingaleInc`. -/
theorem stateMartingaleInc_apply {Ω S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (H : HiddenMarkovChain S m) (X : ℕ → Ω → S) (t : ℕ) (f : S → ℝ) (ω : Ω) :
    stateMartingaleInc H X t f ω = f (X (t + 1) ω) - (H.trans *ᵥ f) (X t ω) := rfl

/-- Observation martingale increment `e(Z_{t+1}(ω)) - c(Xₜ(ω))`. -/
@[expose] def obsMartingaleInc {Ω S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (H : HiddenMarkovChain S m) (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (t : ℕ) (ω : Ω) : Fin m → ℝ :=
  latticeCoord m (Z (t + 1) ω) - H.emitDrift (X t ω)

/-- Coordinate evaluation of `PaperLib.ProbabilityTheory.obsMartingaleInc`. -/
theorem obsMartingaleInc_apply {Ω S : Type*} [Fintype S] [DecidableEq S] {m : ℕ}
    (H : HiddenMarkovChain S m) (X : ℕ → Ω → S) (Z : ℕ → Ω → Fin (m + 1))
    (t : ℕ) (ω : Ω) (i : Fin m) :
    obsMartingaleInc H X Z t ω i = latticeCoord m (Z (t + 1) ω) i - H.emitDrift (X t ω) i := rfl

end FiltrationsAndFilter

/-! ### Sample-path forward filter -/

section SamplePathForwardFilter

/-- Unnormalized forward joint distribution `αₜ(x) = P(Xₜ = x, Z₁ = z₁, …, Zₜ = zₜ)` along a
fixed observation path `z : Fin T → Fin (m + 1)`. -/
@[expose] def unnormForward {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) : ℕ → S → ℝ
  | 0 => H.prior
  | t + 1 =>
      if ht : t < T then
        fun x' ↦ ∑ x : S, unnormForward H z t x * H.emit x (z ⟨t, ht⟩) * H.trans x x'
      else fun _ ↦ 0

/-- Initial value `unnormForward H z 0 = H.prior`. -/
@[simp]
theorem unnormForward_zero {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) :
    unnormForward H z 0 = H.prior := rfl

/-- Step recursion `unnormForward H z (t + 1)` for `t < T`. -/
theorem unnormForward_succ_of_lt {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) {t : ℕ} (ht : t < T) (x' : S) :
    unnormForward H z (t + 1) x' =
      ∑ x : S, unnormForward H z t x * H.emit x (z ⟨t, ht⟩) * H.trans x x' := by
  simp only [unnormForward, ht, ↓reduceDIte]

/-- Pointwise nonnegativity of the unnormalized forward vector `unnormForward H z t x`. -/
theorem HiddenMarkovChain.unnormForward_nonneg {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) :
    ∀ t : ℕ, ∀ x : S, 0 ≤ unnormForward H z t x
  | 0, x => H.prior_nonneg x
  | t + 1, x' => by
      by_cases ht : t < T
      · rw [unnormForward_succ_of_lt H z ht x']
        exact Finset.sum_nonneg fun x _ ↦ mul_nonneg
          (mul_nonneg (HiddenMarkovChain.unnormForward_nonneg H z t x)
            (H.emit_nonneg x (z ⟨t, ht⟩)))
          (H.trans_nonneg x x')
      · simp only [unnormForward, ht, ↓reduceDIte, le_refl]

/-- Sample-path prefix probability `P(Z₁ = z₁, …, Zₜ = zₜ) = ∑ x, αₜ(x)` up to step `t`. -/
@[expose] def prefixPathProb {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) (t : ℕ) : ℝ :=
  ∑ x : S, unnormForward H z t x

/-- Nonnegativity of `PaperLib.ProbabilityTheory.prefixPathProb`. -/
theorem HiddenMarkovChain.prefixPathProb_nonneg {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) (t : ℕ) :
    0 ≤ prefixPathProb H z t :=
  Finset.sum_nonneg fun x _ ↦ H.unnormForward_nonneg z t x

/-- Full sample-path probability `P(Z = z)` for `z : Fin T → Fin (m + 1)`. -/
@[expose] def pathProb {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) : ℝ :=
  prefixPathProb H z T

/-- Nonnegativity of `PaperLib.ProbabilityTheory.pathProb`. -/
theorem HiddenMarkovChain.pathProb_nonneg {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) :
    0 ≤ pathProb H z :=
  H.prefixPathProb_nonneg z T

/-- Sample-path conditional measure `πₜ^{(z)}(x) = P(Xₜ = x | Z₁ = z₁, …, Zₜ = zₜ)`
(using `0 / 0 = 0`). -/
@[expose] noncomputable def pathPosteriorAt {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) (t : ℕ) (x : S) : ℝ :=
  unnormForward H z t x / prefixPathProb H z t

/-- Nonnegativity of `PaperLib.ProbabilityTheory.pathPosteriorAt`. -/
theorem HiddenMarkovChain.pathPosteriorAt_nonneg {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) (t : ℕ) (x : S) :
    0 ≤ pathPosteriorAt H z t x :=
  div_nonneg (H.unnormForward_nonneg z t x) (H.prefixPathProb_nonneg z t)

/-- Tuple of sample-path conditional measures `[π₁^{(z)}, …, π_T^{(z)}]`. -/
@[expose] noncomputable def pathPosterior {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) : Fin T → S → ℝ :=
  fun t ↦ pathPosteriorAt H z (t.1 + 1)

/-- Evaluation of `PaperLib.ProbabilityTheory.pathPosterior` at step `t : Fin T`. -/
theorem pathPosterior_apply {S : Type*} [Fintype S] [DecidableEq S] {m T : ℕ}
    (H : HiddenMarkovChain S m) (z : Fin T → Fin (m + 1)) (t : Fin T) :
    pathPosterior H z t = pathPosteriorAt H z (t.1 + 1) := rfl

end SamplePathForwardFilter

end PaperLib.ProbabilityTheory
