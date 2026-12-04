/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumericalAnalysis.FloatingPoint.LogQuantization
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.DistributedGradientTracking.Network
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity

/-!
# Quantized Distributed Gradient Tracking Trajectories and Conservation Laws

Discrete-time and continuous-time quantized distributed gradient tracking dynamics over balanced
real weight matrices `W` (with any scalar consensus gain absorbed into `W`), exact gradient-tracking
sum conservation invariants under arbitrary zero-sum consensus messages, specializations to state
quantization and difference quantization, and the componentwise Euclidean logarithmic quantizer
lift under standard Lean axioms:

1. **Discrete-time quantized gradient-tracking trajectories**:
   `PaperLib.Optimization.DistributedGradientTracking.qgtStepX`,
   `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ`,
   `PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory` (using a single pairwise
   consensus message operator `msg : E → E → E` on both channels), state-quantized message
   operator `PaperLib.Optimization.DistributedGradientTracking.stateMsg` and trajectory
   `PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory`, and difference-quantized
   message operator `PaperLib.Optimization.DistributedGradientTracking.diffMsg` and trajectory
   `PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory`.
2. **Discrete-time gradient conservation laws**:
   general tracking-defect invariance `sum_qgtTrajectory_z_sub_grad`, primal-sum evolution
   `sum_qgtTrajectory_fst_succ`, state-quantized gradient conservation
   `sum_qgtStateTrajectory_z_eq_sum_grad`, zero-initialized state-quantized conservation
   `sum_qgtStateTrajectory_zero_init`, and odd-quantizer symmetric-graph difference-quantized
   gradient conservation `sum_qgtDiffTrajectory_z_eq_sum_grad`.
3. **Continuous-time quantized gradient-tracking ODE conservation**:
   `PaperLib.Optimization.DistributedGradientTracking.IsContQuantizedGradientTracking` (modeling
   classical everywhere-differentiable solutions on all of `ℝ` with a single state quantizer `q`),
   tracking-defect invariance `sum_cont_z_sub_grad_eq`, exact conservation
   `sum_cont_z_eq_sum_grad`, and primal-sum derivative `hasDerivAt_sum_cont_x`.
4. **Componentwise Euclidean logarithmic quantizer lift**:
   `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`, zero fixed point
   `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_zero`, odd symmetry
   `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_neg`, and relative Euclidean
   error bound `PaperLib.Optimization.DistributedGradientTracking.norm_vecLogQuantize_sub_le`.

## Main declarations

- `PaperLib.Optimization.DistributedGradientTracking.qgtStepX`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStepX_def`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStepX_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ_def`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory_def`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory_succ`.
- `PaperLib.Optimization.DistributedGradientTracking.stateMsg`,
  `PaperLib.Optimization.DistributedGradientTracking.stateMsg_def`,
  `PaperLib.Optimization.DistributedGradientTracking.stateMsg_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.diffMsg`,
  `PaperLib.Optimization.DistributedGradientTracking.diffMsg_def`,
  `PaperLib.Optimization.DistributedGradientTracking.diffMsg_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory_def`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory_def`,
  `PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory_apply`.
- `PaperLib.Optimization.DistributedGradientTracking.sum_qgtTrajectory_z_sub_grad`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_qgtTrajectory_fst_succ`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_qgtStateTrajectory_z_eq_sum_grad`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_qgtStateTrajectory_zero_init`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_qgtDiffTrajectory_z_eq_sum_grad`.
- `PaperLib.Optimization.DistributedGradientTracking.IsContQuantizedGradientTracking`,
  `PaperLib.Optimization.DistributedGradientTracking.isContQuantizedGradientTracking_def`,
  `PaperLib.Optimization.DistributedGradientTracking.isContQuantizedGradientTracking_iff`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_cont_z_sub_grad_eq`,
  `PaperLib.Optimization.DistributedGradientTracking.sum_cont_z_eq_sum_grad`,
  `PaperLib.Optimization.DistributedGradientTracking.hasDerivAt_sum_cont_x`.
- `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`,
  `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_def`,
  `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_apply`,
  `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_zero`,
  `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize_neg`,
  `PaperLib.Optimization.DistributedGradientTracking.norm_vecLogQuantize_sub_le`.
-/

public section

namespace PaperLib.Optimization.DistributedGradientTracking

/-! ### 1. Discrete-Time Quantized Gradient-Tracking Trajectories -/

section DiscreteTrajectory

/-- One primal update step of discrete-time quantized distributed gradient tracking with real weight
matrix `W` (absorbing any scalar consensus gain), single pairwise consensus message `msg`, step
size `α`, primal state `x`, and tracker `z`. -/
@[expose]
def qgtStepX {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (x z : V → E) (i : V) : E :=
  x i + ∑ j : V, W i j • msg (x i) (x j) - α • z i

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.qgtStepX`. -/
lemma qgtStepX_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (x z : V → E) :
    qgtStepX W msg α x z = fun i ↦ x i + ∑ j : V, W i j • msg (x i) (x j) - α • z i :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.DistributedGradientTracking.qgtStepX`. -/
@[simp, grind =]
lemma qgtStepX_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (x z : V → E) (i : V) :
    qgtStepX W msg α x z i = x i + ∑ j : V, W i j • msg (x i) (x j) - α • z i :=
  rfl

/-- One tracker update step of discrete-time quantized distributed gradient tracking with real
weight matrix `W` (absorbing any scalar consensus gain), single pairwise consensus message `msg`,
local gradient maps `g`, consecutive primal states `x` and `xNext`, and current tracker `z`. -/
@[expose]
def qgtStepZ {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (g : V → E → E)
    (x xNext z : V → E) (i : V) : E :=
  z i + ∑ j : V, W i j • msg (z i) (z j) + (g i (xNext i) - g i (x i))

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ`. -/
lemma qgtStepZ_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (g : V → E → E) (x xNext z : V → E) :
    qgtStepZ W msg g x xNext z =
      fun i ↦ z i + ∑ j : V, W i j • msg (z i) (z j) + (g i (xNext i) - g i (x i)) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.DistributedGradientTracking.qgtStepZ`. -/
@[simp, grind =]
lemma qgtStepZ_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (g : V → E → E)
    (x xNext z : V → E) (i : V) :
    qgtStepZ W msg g x xNext z i =
      z i + ∑ j : V, W i j • msg (z i) (z j) + (g i (xNext i) - g i (x i)) :=
  rfl

/-- Discrete-time quantized distributed gradient-tracking trajectory `(x^t, z^t)_{t ∈ ℕ}`
generated by real weight matrix `W` (absorbing any consensus gain), single pairwise consensus
message `msg`, step size `α`, local gradients `g`, and initial states `(x₀, z₀)`. -/
@[expose]
def qgtTrajectory {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) : ℕ → (V → E) × (V → E)
  | 0 => (x₀, z₀)
  | t + 1 =>
    let st := qgtTrajectory W msg α g x₀ z₀ t
    let xNext := qgtStepX W msg α st.1 st.2
    (xNext, qgtStepZ W msg g st.1 xNext st.2)

/-- Definitional recursion formula for
`PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory`. -/
lemma qgtTrajectory_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) :
    qgtTrajectory W msg α g x₀ z₀ =
      Nat.rec (x₀, z₀) (fun _ st ↦
        let xNext := qgtStepX W msg α st.1 st.2
        (xNext, qgtStepZ W msg g st.1 xNext st.2)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [qgtTrajectory, ih]

/-- Initial value at `t = 0` of
`PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory`. -/
@[simp, grind =]
lemma qgtTrajectory_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) :
    qgtTrajectory W msg α g x₀ z₀ 0 = (x₀, z₀) :=
  rfl

/-- One-step recursion at `t + 1` of
`PaperLib.Optimization.DistributedGradientTracking.qgtTrajectory`. -/
@[simp, grind =]
lemma qgtTrajectory_succ {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) (t : ℕ) :
    qgtTrajectory W msg α g x₀ z₀ (t + 1) =
      let st := qgtTrajectory W msg α g x₀ z₀ t
      let xNext := qgtStepX W msg α st.1 st.2
      (xNext, qgtStepZ W msg g st.1 xNext st.2) :=
  rfl

/-- State-quantized pairwise consensus message `q v - q u` induced by a quantizer `q : E → E`. -/
@[expose]
def stateMsg {E : Type*} [Sub E] (q : E → E) (u v : E) : E :=
  q v - q u

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.stateMsg`. -/
lemma stateMsg_def {E : Type*} [Sub E] (q : E → E) :
    stateMsg q = fun u v ↦ q v - q u :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.DistributedGradientTracking.stateMsg`. -/
@[simp, grind =]
lemma stateMsg_apply {E : Type*} [Sub E] (q : E → E) (u v : E) :
    stateMsg q u v = q v - q u :=
  rfl

/-- Difference-quantized pairwise consensus message `q (v - u)` induced by a quantizer
`q : E → E`. -/
@[expose]
def diffMsg {E : Type*} [Sub E] (q : E → E) (u v : E) : E :=
  q (v - u)

/-- Definitional unfolding of `PaperLib.Optimization.DistributedGradientTracking.diffMsg`. -/
lemma diffMsg_def {E : Type*} [Sub E] (q : E → E) :
    diffMsg q = fun u v ↦ q (v - u) :=
  rfl

/-- Pointwise evaluation of `PaperLib.Optimization.DistributedGradientTracking.diffMsg`. -/
@[simp, grind =]
lemma diffMsg_apply {E : Type*} [Sub E] (q : E → E) (u v : E) :
    diffMsg q u v = q (v - u) :=
  rfl

/-- State-quantized distributed gradient-tracking trajectory (`msg = stateMsg q`). -/
@[expose]
def qgtStateTrajectory {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) : ℕ → (V → E) × (V → E) :=
  qgtTrajectory W (stateMsg q) α g x₀ z₀

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory`. -/
lemma qgtStateTrajectory_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) :
    qgtStateTrajectory W q α g x₀ z₀ = qgtTrajectory W (stateMsg q) α g x₀ z₀ :=
  rfl

/-- Pointwise evaluation of
`PaperLib.Optimization.DistributedGradientTracking.qgtStateTrajectory`. -/
@[simp, grind =]
lemma qgtStateTrajectory_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) (t : ℕ) :
    qgtStateTrajectory W q α g x₀ z₀ t = qgtTrajectory W (stateMsg q) α g x₀ z₀ t :=
  rfl

/-- Difference-quantized distributed gradient-tracking trajectory (`msg = diffMsg q`). -/
@[expose]
def qgtDiffTrajectory {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) : ℕ → (V → E) × (V → E) :=
  qgtTrajectory W (diffMsg q) α g x₀ z₀

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory`. -/
lemma qgtDiffTrajectory_def {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) :
    qgtDiffTrajectory W q α g x₀ z₀ = qgtTrajectory W (diffMsg q) α g x₀ z₀ :=
  rfl

/-- Pointwise evaluation of
`PaperLib.Optimization.DistributedGradientTracking.qgtDiffTrajectory`. -/
@[simp, grind =]
lemma qgtDiffTrajectory_apply {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (x₀ z₀ : V → E) (t : ℕ) :
    qgtDiffTrajectory W q α g x₀ z₀ t = qgtTrajectory W (diffMsg q) α g x₀ z₀ t :=
  rfl

end DiscreteTrajectory

/-! ### 2. Exact Discrete-Time Gradient-Tracking Conservation Laws -/

section DiscreteConservation

private lemma sum_weighted_stateMsg_eq_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (q : E → E)
    (u : V → E) :
    ∑ i : V, ∑ j : V, W i j • stateMsg q (u i) (u j) = 0 := by
  simpa only [stateMsg_apply] using sum_weighted_diff_eq_zero hW (fun i ↦ q (u i))

private lemma sum_weighted_diffMsg_eq_zero {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    {W : V → V → ℝ} (hsym : ∀ i j : V, W i j = W j i) {q : E → E}
    (hq : ∀ v : E, q (-v) = -q v) (u : V → E) :
    ∑ i : V, ∑ j : V, W i j • diffMsg q (u i) (u j) = 0 := by
  let S : E := ∑ i : V, ∑ j : V, W i j • q (u j - u i)
  have hS_neg : S = -S := by
    calc S
        = ∑ j : V, ∑ i : V, W i j • q (u j - u i) := Finset.sum_comm
      _ = ∑ i : V, ∑ j : V, W j i • q (u i - u j) := rfl
      _ = ∑ i : V, ∑ j : V, W i j • (-q (u j - u i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsym j i, show u i - u j = -(u j - u i) by abel, hq]
      _ = -S := by
            simp only [smul_neg, Finset.sum_neg_distrib, S]
  have h2 : (2 : ℝ) • S = 0 := by
    rw [two_smul]
    nth_rw 2 [hS_neg]
    exact add_neg_cancel S
  rcases smul_eq_zero.mp h2 with h20 | h0
  · exact absurd h20 (by norm_num)
  · simpa only [diffMsg_apply] using h0

/-- General tracking-defect conservation law: whenever the pairwise consensus message `msg`
satisfies `∑ i, ∑ j, W i j • msg (u i) (u j) = 0` for all `u`, the total tracking defect
`∑ i, z_i^t - ∑ i, g_i(x_i^t)` is invariant across all iterations `t : ℕ`. -/
theorem sum_qgtTrajectory_z_sub_grad {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E) (x₀ z₀ : V → E)
    (hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • msg (u i) (u j) = 0) (t : ℕ) :
    ∑ i : V, (qgtTrajectory W msg α g x₀ z₀ t).2 i -
        ∑ i : V, g i ((qgtTrajectory W msg α g x₀ z₀ t).1 i) =
      ∑ i : V, z₀ i - ∑ i : V, g i (x₀ i) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    set st := qgtTrajectory W msg α g x₀ z₀ t
    set xNext := qgtStepX W msg α st.1 st.2
    have hz_sum :
        ∑ i : V, qgtStepZ W msg g st.1 xNext st.2 i =
          ∑ i : V, st.2 i + ∑ i : V, g i (xNext i) - ∑ i : V, g i (st.1 i) := by
      simp_rw [qgtStepZ_apply, Finset.sum_add_distrib, hmsg st.2, add_zero, Finset.sum_sub_distrib]
      abel
    change ∑ i : V, qgtStepZ W msg g st.1 xNext st.2 i - ∑ i : V, g i (xNext i) =
      ∑ i : V, z₀ i - ∑ i : V, g i (x₀ i)
    rw [hz_sum]
    have hstep :
        ∑ i : V, st.2 i + ∑ i : V, g i (xNext i) - ∑ i : V, g i (st.1 i) -
            ∑ i : V, g i (xNext i) =
          ∑ i : V, st.2 i - ∑ i : V, g i (st.1 i) := by
      abel
    rw [hstep, ih]

/-- Primal-sum evolution under any zero-sum pairwise consensus message `msg`:
`∑ i, x_i^{t+1} = ∑ i, x_i^t - α • ∑ i, z_i^t` for all `t : ℕ`. -/
theorem sum_qgtTrajectory_fst_succ {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (msg : E → E → E) (α : ℝ) (g : V → E → E) (x₀ z₀ : V → E)
    (hmsg : ∀ u : V → E, ∑ i : V, ∑ j : V, W i j • msg (u i) (u j) = 0) (t : ℕ) :
    ∑ i : V, (qgtTrajectory W msg α g x₀ z₀ (t + 1)).1 i =
      ∑ i : V, (qgtTrajectory W msg α g x₀ z₀ t).1 i -
        α • ∑ i : V, (qgtTrajectory W msg α g x₀ z₀ t).2 i := by
  set st := qgtTrajectory W msg α g x₀ z₀ t
  change ∑ i : V, qgtStepX W msg α st.1 st.2 i = ∑ i : V, st.1 i - α • ∑ i : V, st.2 i
  simp_rw [qgtStepX_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib, hmsg st.1, add_zero,
    ← Finset.smul_sum]

/-- Exact gradient-tracking conservation under state quantization: for any quantizer `q : E → E`,
any real matrix `W` with balanced row and column sums (`∀ i, ∑ j, W i j = ∑ j, W j i`), and
gradient initialization `z₀ i = g i (x₀ i)`, the tracker sum equals the total gradient
`∑ i, z_i^t = ∑ i, g_i(x_i^t)` for all `t : ℕ`. -/
theorem sum_qgtStateTrajectory_z_eq_sum_grad {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E) (x₀ : V → E)
    (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (t : ℕ) :
    ∑ i : V, (qgtStateTrajectory W q α g x₀ (fun i ↦ g i (x₀ i)) t).2 i =
      ∑ i : V, g i ((qgtStateTrajectory W q α g x₀ (fun i ↦ g i (x₀ i)) t).1 i) := by
  have hinv := sum_qgtTrajectory_z_sub_grad W (stateMsg q) α g x₀ (fun i ↦ g i (x₀ i))
    (sum_weighted_stateMsg_eq_zero hW q) t
  rw [sub_self] at hinv
  exact sub_eq_zero.mp hinv

/-- Zero-initialized state-quantized gradient-tracking conservation: when `z₀ = 0` and `W` has
balanced row and column sums (`∀ i, ∑ j, W i j = ∑ j, W j i`),
`∑ i, z_i^t = ∑ i, g_i(x_i^t) - ∑ i, g_i(x₀ i)` and
`∑ i, x_i^{t+1} = ∑ i, x_i^t - α • ∑ i, z_i^t` for all `t : ℕ`. -/
theorem sum_qgtStateTrajectory_zero_init {V E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]
    (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E) (x₀ : V → E)
    (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i) (t : ℕ) :
    ∑ i : V, (qgtStateTrajectory W q α g x₀ 0 t).2 i =
        ∑ i : V, g i ((qgtStateTrajectory W q α g x₀ 0 t).1 i) - ∑ i : V, g i (x₀ i) ∧
      ∑ i : V, (qgtStateTrajectory W q α g x₀ 0 (t + 1)).1 i =
        ∑ i : V, (qgtStateTrajectory W q α g x₀ 0 t).1 i -
          α • ∑ i : V, (qgtStateTrajectory W q α g x₀ 0 t).2 i := by
  refine ⟨?_, ?_⟩
  · have hinv := sum_qgtTrajectory_z_sub_grad W (stateMsg q) α g x₀ 0
      (sum_weighted_stateMsg_eq_zero hW q) t
    simp only [Pi.zero_apply, Finset.sum_const_zero, zero_sub] at hinv
    exact sub_eq_iff_eq_add.mp hinv |>.trans (by abel)
  · exact sum_qgtTrajectory_fst_succ W (stateMsg q) α g x₀ 0
      (sum_weighted_stateMsg_eq_zero hW q) t

/-- Exact gradient-tracking conservation under difference quantization: when `W` is symmetric
(`∀ i j, W i j = W j i`), `q` is odd (`∀ u, q (-u) = -q u`), and `z₀ i = g i (x₀ i)`, the
tracker sum equals the total gradient `∑ i, z_i^t = ∑ i, g_i(x_i^t)` for all `t : ℕ`. -/
theorem sum_qgtDiffTrajectory_z_eq_sum_grad {V E : Type*} [Fintype V] [AddCommGroup E]
    [Module ℝ E] (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E) (x₀ : V → E)
    (hsym : ∀ i j : V, W i j = W j i) (hq : ∀ u : E, q (-u) = -q u) (t : ℕ) :
    ∑ i : V, (qgtDiffTrajectory W q α g x₀ (fun i ↦ g i (x₀ i)) t).2 i =
      ∑ i : V, g i ((qgtDiffTrajectory W q α g x₀ (fun i ↦ g i (x₀ i)) t).1 i) := by
  have hinv := sum_qgtTrajectory_z_sub_grad W (diffMsg q) α g x₀ (fun i ↦ g i (x₀ i))
    (sum_weighted_diffMsg_eq_zero hsym hq) t
  rw [sub_self] at hinv
  exact sub_eq_zero.mp hinv

end DiscreteConservation

/-! ### 3. Continuous-Time Quantized Gradient-Tracking ODE Conservation -/

section ContinuousConservation

/-- Continuous-time state-quantized distributed gradient-tracking ODE system modeling classical
everywhere-differentiable solutions on all of `ℝ`: at every time `t : ℝ` and vertex `i : V`, `x i`
has derivative `∑ j, W i j • (q (x j t) - q (x i t)) - α • z i t` and `z i` has derivative
`∑ j, W i j • (q (z j t) - q (z i t)) + dg i t`, where `dg i t` is the time derivative of
`s ↦ g i (x i s)` at `t` (with any scalar consensus gain absorbed into `W`). -/
@[expose]
def IsContQuantizedGradientTracking {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (dg : V → ℝ → E) (x z : V → ℝ → E) : Prop :=
  ∀ (t : ℝ) (i : V),
    HasDerivAt (x i) (∑ j : V, W i j • (q (x j t) - q (x i t)) - α • z i t) t ∧
    HasDerivAt (z i) (∑ j : V, W i j • (q (z j t) - q (z i t)) + dg i t) t ∧
    HasDerivAt (fun s ↦ g i (x i s)) (dg i t) t

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.IsContQuantizedGradientTracking`. -/
lemma isContQuantizedGradientTracking_def {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (dg : V → ℝ → E) (x z : V → ℝ → E) :
    IsContQuantizedGradientTracking W q α g dg x z =
      (∀ (t : ℝ) (i : V),
        HasDerivAt (x i) (∑ j : V, W i j • (q (x j t) - q (x i t)) - α • z i t) t ∧
        HasDerivAt (z i) (∑ j : V, W i j • (q (z j t) - q (z i t)) + dg i t) t ∧
        HasDerivAt (fun s ↦ g i (x i s)) (dg i t) t) :=
  rfl

/-- Characterization of
`PaperLib.Optimization.DistributedGradientTracking.IsContQuantizedGradientTracking`. -/
@[grind =]
lemma isContQuantizedGradientTracking_iff {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (W : V → V → ℝ) (q : E → E) (α : ℝ) (g : V → E → E)
    (dg : V → ℝ → E) (x z : V → ℝ → E) :
    IsContQuantizedGradientTracking W q α g dg x z ↔
      ∀ (t : ℝ) (i : V),
        HasDerivAt (x i) (∑ j : V, W i j • (q (x j t) - q (x i t)) - α • z i t) t ∧
        HasDerivAt (z i) (∑ j : V, W i j • (q (z j t) - q (z i t)) + dg i t) t ∧
        HasDerivAt (fun s ↦ g i (x i s)) (dg i t) t :=
  Iff.rfl

/-- Continuous-time gradient-tracking conservation law: along any classical solution `(x, z)` on
`ℝ` of the continuous-time state-quantized gradient-tracking ODE over a real matrix `W` with
balanced row and column sums (`∀ i, ∑ j, W i j = ∑ j, W j i`), the total tracking defect
`∑ i, z i t - ∑ i, g i (x i t)` is constant across all `t : ℝ`. -/
theorem sum_cont_z_sub_grad_eq {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i)
    {q : E → E} {α : ℝ} {g : V → E → E} {dg : V → ℝ → E} {x z : V → ℝ → E}
    (htraj : IsContQuantizedGradientTracking W q α g dg x z) (t : ℝ) :
    ∑ i : V, z i t - ∑ i : V, g i (x i t) = ∑ i : V, z i 0 - ∑ i : V, g i (x i 0) := by
  let φ : ℝ → E := fun s ↦ ∑ i : V, z i s - ∑ i : V, g i (x i s)
  have hφ : ∀ s : ℝ, HasDerivAt φ 0 s := fun s ↦ by
    have hz : HasDerivAt (fun r ↦ ∑ i : V, z i r) (∑ i : V, dg i s) s := by
      have hsum : HasDerivAt (fun r ↦ ∑ i : V, z i r)
          (∑ i : V, (∑ j : V, W i j • (q (z j s) - q (z i s)) + dg i s)) s := by
        convert HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
          (htraj s i).2.1 using 1
        ext r
        simp
      have hdz :
          ∑ i : V, (∑ j : V, W i j • (q (z j s) - q (z i s)) + dg i s) = ∑ i : V, dg i s := by
        rw [Finset.sum_add_distrib, sum_weighted_diff_eq_zero hW (fun i ↦ q (z i s)), zero_add]
      exact hdz ▸ hsum
    have hg : HasDerivAt (fun r ↦ ∑ i : V, g i (x i r)) (∑ i : V, dg i s) s := by
      convert HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset V)) ↦
        (htraj s i).2.2 using 1
      ext r
      simp
    convert hz.sub hg using 1
    simp [sub_self]
  exact is_const_of_deriv_eq_zero (fun s ↦ (hφ s).differentiableAt) (fun s ↦ (hφ s).deriv) t 0

/-- Exact continuous-time gradient-tracking conservation: along any classical solution `(x, z)` on
`ℝ` of the continuous-time state-quantized gradient-tracking ODE over a matrix `W` with balanced
row and column sums (`∀ i, ∑ j, W i j = ∑ j, W j i`), if the initial tracker sum matches the
initial gradient sum (`∑ i, z i 0 = ∑ i, g i (x i 0)`), then `∑ i, z i t = ∑ i, g i (x i t)` for
all `t : ℝ`. -/
theorem sum_cont_z_eq_sum_grad {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i)
    {q : E → E} {α : ℝ} {g : V → E → E} {dg : V → ℝ → E} {x z : V → ℝ → E}
    (htraj : IsContQuantizedGradientTracking W q α g dg x z)
    (hinit : ∑ i : V, z i 0 = ∑ i : V, g i (x i 0)) (t : ℝ) :
    ∑ i : V, z i t = ∑ i : V, g i (x i t) := by
  have hinv := sum_cont_z_sub_grad_eq hW htraj t
  rw [hinit, sub_self] at hinv
  exact sub_eq_zero.mp hinv

/-- Continuous-time primal-sum evolution law: along any classical solution `(x, z)` on `ℝ` of the
continuous-time state-quantized gradient-tracking ODE over a matrix `W` with balanced row and
column sums (`∀ i, ∑ j, W i j = ∑ j, W j i`), the network primal sum `s ↦ ∑ i, x i s` has
derivative `-α • ∑ i, z i t` at every `t : ℝ`. -/
theorem hasDerivAt_sum_cont_x {V E : Type*} [Fintype V] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : V → V → ℝ} (hW : ∀ i : V, ∑ j : V, W i j = ∑ j : V, W j i)
    {q : E → E} {α : ℝ} {g : V → E → E} {dg : V → ℝ → E} {x z : V → ℝ → E}
    (htraj : IsContQuantizedGradientTracking W q α g dg x z) (t : ℝ) :
    HasDerivAt (fun s ↦ ∑ i : V, x i s) (-α • ∑ i : V, z i t) t := by
  have hsum : HasDerivAt (fun s ↦ ∑ i : V, x i s)
      (∑ i : V, (∑ j : V, W i j • (q (x j t) - q (x i t)) - α • z i t)) t := by
    convert HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset V)) ↦ (htraj t i).1 using 1
    ext s
    simp
  have hdx :
      ∑ i : V, (∑ j : V, W i j • (q (x j t) - q (x i t)) - α • z i t) =
        -α • ∑ i : V, z i t := by
    rw [Finset.sum_sub_distrib, sum_weighted_diff_eq_zero hW (fun i ↦ q (x i t)), zero_sub,
      ← Finset.smul_sum, neg_smul]
  exact hdx ▸ hsum

example :
    ∃ (W : Fin 2 → Fin 2 → ℝ) (q : ℝ → ℝ) (α : ℝ) (g : Fin 2 → ℝ → ℝ)
      (dg x z : Fin 2 → ℝ → ℝ),
      (∀ i : Fin 2, ∑ j : Fin 2, W i j = ∑ j : Fin 2, W j i) ∧
      IsContQuantizedGradientTracking W q α g dg x z ∧
      (∀ t : ℝ, ∑ i : Fin 2, z i t = ∑ i : Fin 2, g i (x i t)) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ ∑ i : Fin 2, x i s) (-α • ∑ i : Fin 2, z i t) t) := by
  let W : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
  let g : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then 0 else -2
  let dg : Fin 2 → ℝ → ℝ := fun _ _ ↦ 0
  let x : Fin 2 → ℝ → ℝ := fun _ t ↦ t
  let z : Fin 2 → ℝ → ℝ := fun _ _ ↦ -1
  have hW : ∀ i : Fin 2, ∑ j : Fin 2, W i j = ∑ j : Fin 2, W j i := fun i ↦ by
    fin_cases i <;> simp [W]
  have htraj : IsContQuantizedGradientTracking W id 1 g dg x z := by
    intro t i
    refine ⟨?_, ?_, ?_⟩
    · simpa [W, x, z] using hasDerivAt_id' t
    · simpa [W, z, dg] using hasDerivAt_const t (-1 : ℝ)
    · simpa [g, dg] using hasDerivAt_const t (g i (x i t))
  refine ⟨W, id, 1, g, dg, x, z, hW, htraj, ?_, ?_⟩
  · exact sum_cont_z_eq_sum_grad hW htraj (by simp [z, g])
  · exact hasDerivAt_sum_cont_x hW htraj

end ContinuousConservation

/-! ### 4. Componentwise Euclidean Logarithmic Quantizer Lift -/

section EuclideanLogQuantize

/-- Componentwise logarithmic quantizer on `EuclideanSpace ℝ (Fin d)` with log-domain step size
`ρ : ℝ`. -/
@[expose]
noncomputable def vecLogQuantize (d : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k ↦ NumericalAnalysis.logQuantize ρ (x k))

/-- Definitional unfolding of
`PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`. -/
lemma vecLogQuantize_def (d : ℕ) (ρ : ℝ) :
    vecLogQuantize d ρ = fun x : EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun k ↦ NumericalAnalysis.logQuantize ρ (x k)) :=
  rfl

/-- Coordinatewise evaluation of
`PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`. -/
@[simp, grind =]
lemma vecLogQuantize_apply (d : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    vecLogQuantize d ρ x k = NumericalAnalysis.logQuantize ρ (x k) :=
  rfl

/-- Zero is a fixed point of
`PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`. -/
@[simp, grind =]
lemma vecLogQuantize_zero (d : ℕ) (ρ : ℝ) :
    vecLogQuantize d ρ 0 = 0 := by
  ext k
  simp

/-- Odd symmetry of `PaperLib.Optimization.DistributedGradientTracking.vecLogQuantize`:
`vecLogQuantize d ρ (-x) = -vecLogQuantize d ρ x`. -/
theorem vecLogQuantize_neg (d : ℕ) (ρ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    vecLogQuantize d ρ (-x) = -vecLogQuantize d ρ x := by
  ext k
  rw [PiLp.neg_apply, vecLogQuantize_apply, vecLogQuantize_apply, PiLp.neg_apply,
    NumericalAnalysis.logQuantize_neg]

/-- Euclidean (`ℓ²`) relative sector error bound for `vecLogQuantize d ρ` with `0 < ρ`:
`‖vecLogQuantize d ρ x - x‖ ≤ (Real.exp (ρ / 2) - 1) * ‖x‖`. -/
theorem norm_vecLogQuantize_sub_le (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖vecLogQuantize d ρ x - x‖ ≤ (Real.exp (ρ / 2) - 1) * ‖x‖ := by
  have hsq :
      ‖vecLogQuantize d ρ x - x‖ ^ 2 ≤ ((Real.exp (ρ / 2) - 1) * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    simpa only [PiLp.sub_apply, vecLogQuantize_apply] using
      NumericalAnalysis.sq_logQuantize_sub_le hρ (x k)
  have hnonneg : 0 ≤ (Real.exp (ρ / 2) - 1) * ‖x‖ :=
    mul_nonneg (sub_nonneg.mpr (Real.one_le_exp (half_pos hρ).le)) (norm_nonneg x)
  exact (sq_le_sq₀ (norm_nonneg _) hnonneg).mp hsq

end EuclideanLogQuantize

end PaperLib.Optimization.DistributedGradientTracking
