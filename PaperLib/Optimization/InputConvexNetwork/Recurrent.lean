module

public import PaperLib.Optimization.InputConvexNetwork.Basic

/-!
# Input Convex Recurrent Neural Networks and Unrolled ReLU Epigraph Tightness

Reusable optimization infrastructure for many-to-one input convex recurrent neural networks
(ICRNNs): architectural definition with unconstrained input and skip weights, recursive state
evaluation, global input convexity and monotonicity, unrolled ReLU linear programming (LP) epigraph
reformulation, slack-tightening optimality exactness (including additive analytical objective
terms), and nontrivial `Fin 2` witnesses.

## Main declarations

- **Many-to-one ICRNN architecture**: `Optimization.Icrnn`, `Optimization.Icrnn.evalState`,
  `Optimization.Icrnn.eval`, `Optimization.Icrnn.evalScalar`,
  `Optimization.Icrnn.epigraphVarCount`, `Optimization.Icrnn.epigraphIneqCount`,
  `Optimization.Icrnn.IsNonnegWeights`, `Optimization.Icrnn.IsNonnegInputWeights`.
- **ICRNN convexity, monotonicity, and composition**: `Optimization.Icrnn.convexOn_evalState`,
  `Optimization.Icrnn.convexOn_eval`, `Optimization.Icrnn.convexOn_eval_relu`,
  `Optimization.Icrnn.convexOn_evalScalar`, `Optimization.Icrnn.convexOn_evalScalar_relu`,
  `Optimization.Icrnn.monotone_evalState`, `Optimization.Icrnn.monotone_eval`,
  `Optimization.Icrnn.convexOn_eval_comp`.
- **Unrolled ReLU LP epigraph reformulation and tightness**:
  `Optimization.Icrnn.epigraphOutput`, `Optimization.Icrnn.IsEpigraphState`,
  `Optimization.Icrnn.IsEpigraphFeasible`, `Optimization.Icrnn.IsExactReluState`,
  `Optimization.Icrnn.epigraphSet`, `Optimization.Icrnn.isExactReluState_evalState`,
  `Optimization.Icrnn.isExactReluState_iff_eq_evalState`,
  `Optimization.Icrnn.isEpigraphState_evalState`, `Optimization.Icrnn.isEpigraphFeasible_eval`,
  `Optimization.Icrnn.convex_epigraphSet`, `Optimization.Icrnn.evalState_le_of_isEpigraphState`,
  `Optimization.Icrnn.eval_le_of_isEpigraphFeasible`,
  `Optimization.Icrnn.evalScalar_le_of_isEpigraphFeasible`,
  `Optimization.Icrnn.epigraph_lp_tightness_add`, `Optimization.Icrnn.epigraph_lp_tightness`,
  `Optimization.Icrnn.epigraph_lp_isMinOn_add_iff`, `Optimization.Icrnn.epigraph_lp_isMinOn_iff`,
  `Optimization.Icrnn.epigraph_lp_exists_isMinOn_iff`.
- **Nontrivial `Fin 2` witnesses**: `Optimization.exists_icrnn_isNonnegWeights_fin2`,
  `Optimization.exists_icrnn_not_isNonnegWeights_not_convex_fin2`,
  `Optimization.exists_icrnn_isNonnegInputWeights_fin2`,
  `Optimization.exists_icrnn_not_isNonnegInputWeights_fin2`,
  `Optimization.exists_icrnn_isEpigraphFeasible_fin2`,
  `Optimization.exists_icrnn_not_isEpigraphFeasible_fin2`.
-/

@[expose] public section

open Matrix

namespace Optimization

/-! ### 1. Many-to-One Input Convex Recurrent Neural Network (`Icrnn`) -/

/-- A many-to-one input convex recurrent neural network (ICRNN) parameter bundle processing an
input sequence of length `T` with per-step input dimension `nIn`, recurrent hidden state dimension
`nHid`, and output dimension `nOut`. Starting from `h_0 = 0`, the hidden state evolves by
`h_{t+1} = σ(W_h h_t + W_x x_t + b_h)` and the final output is
`y = W_y h_T + ∑ t, S_t x_t + b_y`. Nonnegativity constraints on `W_h`, `W_y` (and optionally
`W_x`, `S_t`) are modeled separately via `Icrnn.IsNonnegWeights` and
`Icrnn.IsNonnegInputWeights`. -/
@[ext]
structure Icrnn (T nIn nHid nOut : ℕ) where
  /-- Recurrent hidden-to-hidden weight matrix `W_h`. -/
  recWeight : Matrix (Fin nHid) (Fin nHid) ℝ
  /-- Input-to-hidden weight matrix `W_x`. -/
  inWeight : Matrix (Fin nHid) (Fin nIn) ℝ
  /-- Recurrent hidden-layer bias vector `b_h`. -/
  hidBias : Fin nHid → ℝ
  /-- Final hidden-to-output weight matrix `W_y`. -/
  outWeight : Matrix (Fin nOut) (Fin nHid) ℝ
  /-- Per-step direct input-to-output skip matrices `S_t` for `t : Fin T`. -/
  skipWeight : Fin T → Matrix (Fin nOut) (Fin nIn) ℝ
  /-- Output-layer bias vector `b_y`. -/
  outBias : Fin nOut → ℝ

namespace Icrnn

section BasicAPI

variable {T nIn nHid nOut : ℕ}

/-- Forward evaluation of the recurrent hidden states `h_0, …, h_T` of an `Icrnn` under scalar
activation `σ`, starting from `h_0 = 0` and updating via
`h_{t+1} = σ(W_h h_t + W_x x_t + b_h)`. -/
def evalState (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) :
    Fin (T + 1) → Fin nHid → ℝ :=
  Fin.induction
    0
    (fun t h i ↦ σ ((net.recWeight *ᵥ h + net.inWeight *ᵥ x t + net.hidBias) i))

@[simp, grind =]
theorem evalState_zero (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) :
    net.evalState σ x 0 = 0 :=
  Fin.induction_zero ..

@[simp, grind =]
theorem evalState_succ (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ)
    (t : Fin T) (i : Fin nHid) :
    net.evalState σ x t.succ i =
      σ ((net.recWeight *ᵥ net.evalState σ x t.castSucc +
        net.inWeight *ᵥ x t + net.hidBias) i) := by
  rw [evalState, Fin.induction_succ]
  rfl

/-- Many-to-one forward pass of an `Icrnn` under scalar activation `σ`:
`W_y h_T + ∑ t, S_t x_t + b_y`. -/
def eval (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) : Fin nOut → ℝ :=
  net.outWeight *ᵥ net.evalState σ x (Fin.last T) +
    ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias

theorem eval_def (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) :
    net.eval σ x =
      net.outWeight *ᵥ net.evalState σ x (Fin.last T) +
        ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias :=
  rfl

@[simp, grind =]
theorem eval_apply (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ)
    (j : Fin nOut) :
    net.eval σ x j =
      (net.outWeight *ᵥ net.evalState σ x (Fin.last T) +
        ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias) j :=
  rfl

/-- Scalar evaluation of a single-output `Icrnn` (`nOut = 1`). -/
def evalScalar (net : Icrnn T nIn nHid 1) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) : ℝ :=
  net.eval σ x 0

theorem evalScalar_def (net : Icrnn T nIn nHid 1) (σ : ℝ → ℝ) (x : Fin T → Fin nIn → ℝ) :
    net.evalScalar σ x = net.eval σ x 0 :=
  rfl

/-- Number of auxiliary hidden-state variables `h_1, …, h_T` in the unrolled epigraph LP
reformulation of an `Icrnn`, scaling bilinearly as `T * nHid` in sequence length and hidden
state dimension. -/
def epigraphVarCount (_ : Icrnn T nIn nHid nOut) : ℕ :=
  T * nHid

theorem epigraphVarCount_def (net : Icrnn T nIn nHid nOut) :
    net.epigraphVarCount = T * nHid :=
  rfl

/-- Number of linear ReLU epigraph inequalities (`h_{t+1} ≥ a_{t+1}` and `h_{t+1} ≥ 0`) in the
unrolled epigraph LP reformulation of an `Icrnn`, scaling as `2 * T * nHid`. -/
def epigraphIneqCount (_ : Icrnn T nIn nHid nOut) : ℕ :=
  2 * T * nHid

theorem epigraphIneqCount_def (net : Icrnn T nIn nHid nOut) :
    net.epigraphIneqCount = 2 * T * nHid :=
  rfl

/-- Recurrent and output hidden weights `W_h` and `W_y` are entrywise nonnegative, while the
input weights `W_x` and skip weights `S_t` remain unconstrained. -/
def IsNonnegWeights (net : Icrnn T nIn nHid nOut) : Prop :=
  (∀ i j, 0 ≤ net.recWeight i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)

theorem isNonnegWeights_def (net : Icrnn T nIn nHid nOut) :
    net.IsNonnegWeights =
      ((∀ i j, 0 ≤ net.recWeight i j) ∧ (∀ i j, 0 ≤ net.outWeight i j)) :=
  rfl

@[simp, grind =]
theorem isNonnegWeights_iff (net : Icrnn T nIn nHid nOut) :
    net.IsNonnegWeights ↔
      (∀ i j, 0 ≤ net.recWeight i j) ∧ (∀ i j, 0 ≤ net.outWeight i j) :=
  Iff.rfl

/-- Input-to-hidden matrix `W_x` and all per-step skip matrices `S_t` are entrywise
nonnegative. -/
def IsNonnegInputWeights (net : Icrnn T nIn nHid nOut) : Prop :=
  (∀ i j, 0 ≤ net.inWeight i j) ∧ (∀ t i j, 0 ≤ net.skipWeight t i j)

theorem isNonnegInputWeights_def (net : Icrnn T nIn nHid nOut) :
    net.IsNonnegInputWeights =
      ((∀ i j, 0 ≤ net.inWeight i j) ∧ (∀ t i j, 0 ≤ net.skipWeight t i j)) :=
  rfl

@[simp, grind =]
theorem isNonnegInputWeights_iff (net : Icrnn T nIn nHid nOut) :
    net.IsNonnegInputWeights ↔
      (∀ i j, 0 ≤ net.inWeight i j) ∧ (∀ t i j, 0 ≤ net.skipWeight t i j) :=
  Iff.rfl

end BasicAPI

/-! ### 2. ICRNN Convexity, Monotonicity, and Composition Theorems -/

section ConvexityAndMonotonicity

variable {T nIn nHid nOut : ℕ}

private lemma mulVec_linear_comb {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (a b : ℝ) (u v : n → ℝ) (i : m) :
    (M *ᵥ (a • u + b • v)) i = a * (M *ᵥ u) i + b * (M *ᵥ v) i := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma sum_skip_linear_comb (S : Fin T → Matrix (Fin nOut) (Fin nIn) ℝ)
    (a b : ℝ) (x y : Fin T → Fin nIn → ℝ) (j : Fin nOut) :
    (∑ t : Fin T, S t *ᵥ (a • x + b • y) t) j =
      a * (∑ t : Fin T, S t *ᵥ x t) j + b * (∑ t : Fin T, S t *ᵥ y t) j := by
  simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ mulVec_linear_comb (S t) a b (x t) (y t) j

/-- Every hidden state coordinate `h_t,i` of an `Icrnn` with nonnegative recurrent weights and a
globally convex, nondecreasing activation `σ` is convex as a function of the full input sequence
`x : Fin T → Fin nIn → ℝ`. -/
theorem convexOn_evalState (net : Icrnn T nIn nHid nOut) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (t : Fin (T + 1)) (i : Fin nHid) :
    ConvexOn ℝ Set.univ (fun x ↦ net.evalState σ x t i) := by
  induction t using Fin.induction generalizing i with
  | zero =>
    simpa only [evalState_zero, Pi.zero_apply] using convexOn_const (0 : ℝ) convex_univ
  | succ t ih =>
    have hpre : ConvexOn ℝ Set.univ
        (fun x ↦ (net.recWeight *ᵥ net.evalState σ x t.castSucc +
          net.inWeight *ᵥ x t + net.hidBias) i) := by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hrec := (convexOn_mulVec convex_univ hW.1 ih i).2
        (Set.mem_univ x) (Set.mem_univ y) ha hb hab
      have hin := mulVec_linear_comb net.inWeight a b (x t) (y t) i
      have hbias : net.hidBias i = a * net.hidBias i + b * net.hidBias i := by
        rw [← add_mul, hab, one_mul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hrec ⊢
      linarith
    have hcomp := convexOn_comp_monotone hσ_conv hσ_mono hpre
    simpa only [Function.comp_def, ← evalState_succ] using hcomp

/-- Every output coordinate of an `Icrnn` with nonnegative recurrent and output weights and a
globally convex, nondecreasing activation `σ` is globally convex in the input sequence `x`. -/
theorem convexOn_eval (net : Icrnn T nIn nHid nOut) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval σ x j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hout := (convexOn_mulVec convex_univ hW.2
    (net.convexOn_evalState hW hσ_conv hσ_mono (Fin.last T)) j).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  have hskip := sum_skip_linear_comb net.skipWeight a b x y j
  have hbias : net.outBias j = a * net.outBias j + b * net.outBias j := by
    rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul] at hout
  change (net.outWeight *ᵥ net.evalState σ (a • x + b • y) (Fin.last T)) j +
      (∑ t : Fin T, net.skipWeight t *ᵥ (a • x + b • y) t) j + net.outBias j ≤
    a * ((net.outWeight *ᵥ net.evalState σ x (Fin.last T)) j +
      (∑ t : Fin T, net.skipWeight t *ᵥ x t) j + net.outBias j) +
    b * ((net.outWeight *ᵥ net.evalState σ y (Fin.last T)) j +
      (∑ t : Fin T, net.skipWeight t *ᵥ y t) j + net.outBias j)
  linarith

/-- Every output coordinate of a ReLU `Icrnn` with nonnegative recurrent and output weights is
globally convex in the input sequence `x`. -/
theorem convexOn_eval_relu (net : Icrnn T nIn nHid nOut)
    (hW : net.IsNonnegWeights) (j : Fin nOut) :
    ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu x j) :=
  net.convexOn_eval hW convexOn_relu Real.relu_mono j

/-- A single-output `Icrnn` with nonnegative recurrent and output weights and convex nondecreasing
activation `σ` defines a globally convex scalar function of the input sequence `x`. -/
theorem convexOn_evalScalar (net : Icrnn T nIn nHid 1) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ) :
    ConvexOn ℝ Set.univ (net.evalScalar σ) :=
  net.convexOn_eval hW hσ_conv hσ_mono 0

/-- A single-output ReLU `Icrnn` with nonnegative recurrent and output weights defines a globally
convex scalar function of the input sequence `x`. -/
theorem convexOn_evalScalar_relu (net : Icrnn T nIn nHid 1) (hW : net.IsNonnegWeights) :
    ConvexOn ℝ Set.univ (net.evalScalar Real.relu) :=
  net.convexOn_eval_relu hW 0

/-- Every hidden state `h_t` of an `Icrnn` with nonnegative recurrent and input weights and
nondecreasing activation `σ` is coordinatewise monotone in the input sequence `x`. -/
theorem monotone_evalState (net : Icrnn T nIn nHid nOut) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights) (hσ_mono : Monotone σ)
    (t : Fin (T + 1)) :
    Monotone (fun x ↦ net.evalState σ x t) := by
  induction t using Fin.induction with
  | zero =>
    intro u v _ i
    simp only [evalState_zero, Pi.zero_apply, le_rfl]
  | succ t ih =>
    intro u v huv i
    simp only [evalState_succ, Pi.add_apply]
    exact hσ_mono (add_le_add
      (add_le_add (mulVec_mono_of_nonneg hW.1 (ih huv) i)
        (mulVec_mono_of_nonneg hS.1 (huv t) i)) le_rfl)

/-- An `Icrnn` with nonnegative recurrent, output, input, and skip weights and nondecreasing
activation `σ` is coordinatewise monotone in the input sequence `x`. -/
theorem monotone_eval (net : Icrnn T nIn nHid nOut) {σ : ℝ → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights) (hσ_mono : Monotone σ) :
    Monotone (net.eval σ) := fun u v huv j ↦ by
  simp only [eval_apply, Pi.add_apply, Finset.sum_apply]
  refine add_le_add (add_le_add
    (mulVec_mono_of_nonneg hW.2 (net.monotone_evalState hW hS hσ_mono (Fin.last T) huv) j) ?_)
    le_rfl
  exact Finset.sum_le_sum fun t _ ↦ mulVec_mono_of_nonneg (hS.2 t) (huv t) j

/-- Composition of a monotone `Icrnn` (nonnegative recurrent, output, input, and skip weights,
convex nondecreasing activation `σ`) with any coordinatewise convex sequence map
`g : E → Fin T → Fin nIn → ℝ` on a convex set `s` is coordinatewise convex on `s`. -/
theorem convexOn_eval_comp {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (net : Icrnn T nIn nHid nOut) {σ : ℝ → ℝ} {s : Set E} {g : E → Fin T → Fin nIn → ℝ}
    (hW : net.IsNonnegWeights) (hS : net.IsNonnegInputWeights)
    (hσ_conv : ConvexOn ℝ Set.univ σ) (hσ_mono : Monotone σ)
    (hs : Convex ℝ s) (hg : ∀ t r, ConvexOn ℝ s (fun e ↦ g e t r)) (j : Fin nOut) :
    ConvexOn ℝ s (fun e ↦ net.eval σ (g e) j) := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hle : g (a • x + b • y) ≤ a • g x + b • g y :=
    fun t r ↦ (hg t r).2 hx hy ha hb hab
  exact (net.monotone_eval hW hS hσ_mono hle j).trans
    ((net.convexOn_eval hW hσ_conv hσ_mono j).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab)

end ConvexityAndMonotonicity

/-! ### 3. Unrolled ReLU LP Epigraph Reformulation and Tightness -/

section EpigraphLP

variable {T nIn nHid nOut : ℕ}

/-- Linear output expression `W_y h_T + ∑ t, S_t x_t + b_y` associated with an input sequence `x`
and unrolled hidden-state trajectory `h`. -/
def epigraphOutput (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) : Fin nOut → ℝ :=
  net.outWeight *ᵥ h (Fin.last T) + ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias

theorem epigraphOutput_def (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.epigraphOutput x h =
      net.outWeight *ᵥ h (Fin.last T) + ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias :=
  rfl

@[simp, grind =]
theorem epigraphOutput_apply (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) (j : Fin nOut) :
    net.epigraphOutput x h j =
      (net.outWeight *ᵥ h (Fin.last T) + ∑ t : Fin T, net.skipWeight t *ᵥ x t + net.outBias) j :=
  rfl

/-- Evaluating `epigraphOutput` along the exact forward hidden trajectory recovers `eval`. -/
theorem epigraphOutput_evalState (net : Icrnn T nIn nHid nOut) (σ : ℝ → ℝ)
    (x : Fin T → Fin nIn → ℝ) :
    net.epigraphOutput x (net.evalState σ x) = net.eval σ x :=
  rfl

/-- Linear epigraph relaxation of the unrolled ReLU recurrent transitions: `h_0 = 0`,
`W_h h_t + W_x x_t + b_h ≤ h_{t+1}`, and `0 ≤ h_{t+1}` for all `t : Fin T`. -/
def IsEpigraphState (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) : Prop :=
  h 0 = 0 ∧
    (∀ (t : Fin T) (i : Fin nHid),
      (net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i ≤ h t.succ i) ∧
    (∀ (t : Fin T) (i : Fin nHid), 0 ≤ h t.succ i)

theorem isEpigraphState_def (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.IsEpigraphState x h =
      (h 0 = 0 ∧
        (∀ (t : Fin T) (i : Fin nHid),
          (net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i ≤ h t.succ i) ∧
        (∀ (t : Fin T) (i : Fin nHid), 0 ≤ h t.succ i)) :=
  rfl

@[simp, grind =]
theorem isEpigraphState_iff (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.IsEpigraphState x h ↔
      h 0 = 0 ∧
        (∀ (t : Fin T) (i : Fin nHid),
          (net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i ≤ h t.succ i) ∧
        (∀ (t : Fin T) (i : Fin nHid), 0 ≤ h t.succ i) :=
  Iff.rfl

/-- Feasibility predicate for the unrolled ReLU LP epigraph reformulation of an `Icrnn`:
`h` satisfies the epigraph state inequalities and `y = net.epigraphOutput x h`. -/
def IsEpigraphFeasible (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) (y : Fin nOut → ℝ) : Prop :=
  net.IsEpigraphState x h ∧ y = net.epigraphOutput x h

theorem isEpigraphFeasible_def (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) (y : Fin nOut → ℝ) :
    net.IsEpigraphFeasible x h y = (net.IsEpigraphState x h ∧ y = net.epigraphOutput x h) :=
  rfl

@[simp, grind =]
theorem isEpigraphFeasible_iff (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) (y : Fin nOut → ℝ) :
    net.IsEpigraphFeasible x h y ↔ net.IsEpigraphState x h ∧ y = net.epigraphOutput x h :=
  Iff.rfl

/-- Exact unrolled ReLU state equations: `h_0 = 0` and
`h_{t+1,i} = Real.relu ((W_h h_t + W_x x_t + b_h)_i)` at every step `t : Fin T`. -/
def IsExactReluState (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) : Prop :=
  h 0 = 0 ∧
    ∀ (t : Fin T) (i : Fin nHid),
      h t.succ i =
        Real.relu ((net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i)

theorem isExactReluState_def (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.IsExactReluState x h =
      (h 0 = 0 ∧
        ∀ (t : Fin T) (i : Fin nHid),
          h t.succ i =
            Real.relu ((net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i)) :=
  rfl

@[simp, grind =]
theorem isExactReluState_iff (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.IsExactReluState x h ↔
      h 0 = 0 ∧
        ∀ (t : Fin T) (i : Fin nHid),
          h t.succ i =
            Real.relu ((net.recWeight *ᵥ h t.castSucc + net.inWeight *ᵥ x t + net.hidBias) i) :=
  Iff.rfl

/-- Feasible set of the unrolled ReLU LP epigraph reformulation of an `Icrnn` over input
constraint set `S`. -/
def epigraphSet (net : Icrnn T nIn nHid nOut) (S : Set (Fin T → Fin nIn → ℝ)) :
    Set ((Fin T → Fin nIn → ℝ) × (Fin (T + 1) → Fin nHid → ℝ) × (Fin nOut → ℝ)) :=
  {p | p.1 ∈ S ∧ net.IsEpigraphFeasible p.1 p.2.1 p.2.2}

theorem epigraphSet_def (net : Icrnn T nIn nHid nOut) (S : Set (Fin T → Fin nIn → ℝ)) :
    net.epigraphSet S = {p | p.1 ∈ S ∧ net.IsEpigraphFeasible p.1 p.2.1 p.2.2} :=
  rfl

@[simp, grind =]
theorem mem_epigraphSet_iff (net : Icrnn T nIn nHid nOut) (S : Set (Fin T → Fin nIn → ℝ))
    (p : (Fin T → Fin nIn → ℝ) × (Fin (T + 1) → Fin nHid → ℝ) × (Fin nOut → ℝ)) :
    p ∈ net.epigraphSet S ↔ p.1 ∈ S ∧ net.IsEpigraphFeasible p.1 p.2.1 p.2.2 :=
  Iff.rfl

/-- The forward ReLU hidden trajectory satisfies `IsExactReluState`. -/
theorem isExactReluState_evalState (net : Icrnn T nIn nHid nOut) (x : Fin T → Fin nIn → ℝ) :
    net.IsExactReluState x (net.evalState Real.relu x) :=
  ⟨net.evalState_zero Real.relu x, fun t i ↦ net.evalState_succ Real.relu x t i⟩

/-- A state trajectory `h` satisfies the exact unrolled ReLU equations if and only if it coincides
with `net.evalState Real.relu x`. -/
theorem isExactReluState_iff_eq_evalState (net : Icrnn T nIn nHid nOut)
    (x : Fin T → Fin nIn → ℝ) (h : Fin (T + 1) → Fin nHid → ℝ) :
    net.IsExactReluState x h ↔ h = net.evalState Real.relu x := by
  constructor
  · intro hexact
    funext t
    induction t using Fin.induction with
    | zero =>
      rw [hexact.1, net.evalState_zero]
    | succ t ih =>
      funext i
      rw [hexact.2 t i, ih, net.evalState_succ]
  · rintro rfl
    exact net.isExactReluState_evalState x

/-- The forward ReLU hidden trajectory is feasible for the unrolled epigraph state constraints. -/
theorem isEpigraphState_evalState (net : Icrnn T nIn nHid nOut) (x : Fin T → Fin nIn → ℝ) :
    net.IsEpigraphState x (net.evalState Real.relu x) := by
  refine ⟨net.evalState_zero Real.relu x, fun t i ↦ ?_, fun t i ↦ ?_⟩
  · rw [net.evalState_succ, Real.relu_def]
    exact le_max_right 0 _
  · rw [net.evalState_succ]
    exact Real.relu_nonneg _

/-- The forward ReLU pass `(x, evalState Real.relu x, eval Real.relu x)` is feasible for the
unrolled LP epigraph reformulation. -/
theorem isEpigraphFeasible_eval (net : Icrnn T nIn nHid nOut) (x : Fin T → Fin nIn → ℝ) :
    net.IsEpigraphFeasible x (net.evalState Real.relu x) (net.eval Real.relu x) :=
  ⟨net.isEpigraphState_evalState x, rfl⟩

/-- The unrolled LP epigraph feasible set `net.epigraphSet S` is convex whenever the input
constraint set `S` is convex (requiring no sign constraints on the weights). -/
theorem convex_epigraphSet (net : Icrnn T nIn nHid nOut)
    {S : Set (Fin T → Fin nIn → ℝ)} (hS : Convex ℝ S) :
    Convex ℝ (net.epigraphSet S) := by
  rintro ⟨x₁, h₁, y₁⟩ ⟨hx₁, ⟨h₁0, h₁pre, h₁nn⟩, hy₁⟩
    ⟨x₂, h₂, y₂⟩ ⟨hx₂, ⟨h₂0, h₂pre, h₂nn⟩, hy₂⟩ a b ha hb hab
  dsimp only at hx₁ h₁0 h₁pre h₁nn hy₁ hx₂ h₂0 h₂pre h₂nn hy₂
  refine ⟨hS hx₁ hx₂ ha hb hab, ⟨?_, ?_, ?_⟩, ?_⟩
  · funext i
    simp [h₁0, h₂0]
  · intro t i
    have hrec := mulVec_linear_comb net.recWeight a b (h₁ t.castSucc) (h₂ t.castSucc) i
    have hin := mulVec_linear_comb net.inWeight a b (x₁ t) (x₂ t) i
    have hbias : net.hidBias i = a * net.hidBias i + b * net.hidBias i := by
      rw [← add_mul, hab, one_mul]
    have h1 := mul_le_mul_of_nonneg_left (h₁pre t i) ha
    have h2 := mul_le_mul_of_nonneg_left (h₂pre t i) hb
    simp only [Pi.add_apply] at h1 h2
    change (net.recWeight *ᵥ (a • h₁ t.castSucc + b • h₂ t.castSucc)) i +
        (net.inWeight *ᵥ (a • x₁ t + b • x₂ t)) i + net.hidBias i ≤
      a * h₁ t.succ i + b * h₂ t.succ i
    linarith
  · intro t i
    simp only [Prod.smul_snd, Prod.snd_add, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (h₁nn t i)) (mul_nonneg hb (h₂nn t i))
  · funext j
    have hout := mulVec_linear_comb net.outWeight a b (h₁ (Fin.last T)) (h₂ (Fin.last T)) j
    have hskip := sum_skip_linear_comb net.skipWeight a b x₁ x₂ j
    have hy1j := congrFun hy₁ j
    have hy2j := congrFun hy₂ j
    simp only [epigraphOutput_apply, Pi.add_apply] at hy1j hy2j
    change a * y₁ j + b * y₂ j =
      (net.outWeight *ᵥ (a • h₁ (Fin.last T) + b • h₂ (Fin.last T))) j +
        (∑ t : Fin T, net.skipWeight t *ᵥ (a • x₁ + b • x₂) t) j + net.outBias j
    rw [hy1j, hy2j, hout, hskip]
    linear_combination net.outBias j * hab

/-- Slack-tightening dominance for recurrent hidden states: if `net.IsNonnegWeights` and `h` is
epigraph-feasible for input `x`, then `net.evalState Real.relu x t i ≤ h t i` at every step `t`
and hidden unit `i`. -/
theorem evalState_le_of_isEpigraphState (net : Icrnn T nIn nHid nOut)
    (hW : net.IsNonnegWeights)
    {x : Fin T → Fin nIn → ℝ} {h : Fin (T + 1) → Fin nHid → ℝ}
    (hstate : net.IsEpigraphState x h) (t : Fin (T + 1)) (i : Fin nHid) :
    net.evalState Real.relu x t i ≤ h t i := by
  induction t using Fin.induction generalizing i with
  | zero =>
    rw [net.evalState_zero, hstate.1]
  | succ t ih =>
    rw [net.evalState_succ, Real.relu_def]
    refine max_le (hstate.2.2 t i) ?_
    have hrec : (net.recWeight *ᵥ net.evalState Real.relu x t.castSucc) i ≤
        (net.recWeight *ᵥ h t.castSucc) i :=
      mulVec_mono_of_nonneg hW.1 ih i
    have hpre := hstate.2.1 t i
    simp only [Pi.add_apply] at hpre ⊢
    linarith

/-- Slack-tightening dominance for outputs: if `net.IsNonnegWeights` and `(x, h, y)` is
epigraph-feasible, then `net.eval Real.relu x j ≤ y j` for every output coordinate `j`. -/
theorem eval_le_of_isEpigraphFeasible (net : Icrnn T nIn nHid nOut)
    (hW : net.IsNonnegWeights)
    {x : Fin T → Fin nIn → ℝ} {h : Fin (T + 1) → Fin nHid → ℝ} {y : Fin nOut → ℝ}
    (hfeas : net.IsEpigraphFeasible x h y) (j : Fin nOut) :
    net.eval Real.relu x j ≤ y j := by
  rw [hfeas.2, epigraphOutput_apply, eval_apply]
  have hout : (net.outWeight *ᵥ net.evalState Real.relu x (Fin.last T)) j ≤
      (net.outWeight *ᵥ h (Fin.last T)) j :=
    mulVec_mono_of_nonneg hW.2 (net.evalState_le_of_isEpigraphState hW hfeas.1 (Fin.last T)) j
  simp only [Pi.add_apply]
  linarith

/-- Scalar specialization of `eval_le_of_isEpigraphFeasible` for a single-output `Icrnn`. -/
theorem evalScalar_le_of_isEpigraphFeasible (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights)
    {x : Fin T → Fin nIn → ℝ} {h : Fin (T + 1) → Fin nHid → ℝ} {y : Fin 1 → ℝ}
    (hfeas : net.IsEpigraphFeasible x h y) :
    net.evalScalar Real.relu x ≤ y 0 :=
  net.eval_le_of_isEpigraphFeasible hW hfeas 0

/-- Tightness of the unrolled ReLU LP epigraph reformulation for a single-output `Icrnn` combined
with an arbitrary analytical objective term `g(x)` and positive weight `lam > 0`: at any LP
minimizer `(x₀, h₀, y₀)` over `net.epigraphSet S`, the surrogate output matches the exact forward
pass (`y₀ 0 = net.evalScalar Real.relu x₀` and `y₀ = net.eval Real.relu x₀`), the tightened
forward-pass trajectory `(x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀)` is an exact
ReLU optimal solution of the LP, and `x₀` minimizes `fun x ↦ g x + lam * net.evalScalar Real.relu x`
over `S`. -/
theorem epigraph_lp_tightness_add (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) {S : Set (Fin T → Fin nIn → ℝ)}
    (g : (Fin T → Fin nIn → ℝ) → ℝ) {lam : ℝ} (hlam : 0 < lam)
    {x₀ : Fin T → Fin nIn → ℝ} {h₀ : Fin (T + 1) → Fin nHid → ℝ} {y₀ : Fin 1 → ℝ}
    (hmem : (x₀, h₀, y₀) ∈ net.epigraphSet S)
    (hmin : IsMinOn (fun p ↦ g p.1 + lam * p.2.2 0) (net.epigraphSet S) (x₀, h₀, y₀)) :
    y₀ 0 = net.evalScalar Real.relu x₀ ∧
    y₀ = net.eval Real.relu x₀ ∧
    net.IsExactReluState x₀ (net.evalState Real.relu x₀) ∧
    IsMinOn (fun p ↦ g p.1 + lam * p.2.2 0) (net.epigraphSet S)
      (x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀) ∧
    IsMinOn (fun x ↦ g x + lam * net.evalScalar Real.relu x) S x₀ := by
  have htight_mem : (x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀) ∈
      net.epigraphSet S :=
    ⟨hmem.1, net.isEpigraphFeasible_eval x₀⟩
  have hle_obj : g x₀ + lam * y₀ 0 ≤ g x₀ + lam * net.evalScalar Real.relu x₀ :=
    hmin htight_mem
  have hle_y : y₀ 0 ≤ net.evalScalar Real.relu x₀ :=
    le_of_mul_le_mul_left (by linarith) hlam
  have hge_y : net.evalScalar Real.relu x₀ ≤ y₀ 0 :=
    net.evalScalar_le_of_isEpigraphFeasible hW hmem.2
  have hy0 : y₀ 0 = net.evalScalar Real.relu x₀ := le_antisymm hle_y hge_y
  have hy : y₀ = net.eval Real.relu x₀ := by
    funext j
    fin_cases j
    exact hy0
  refine ⟨hy0, hy, net.isExactReluState_evalState x₀, ?_, ?_⟩
  · intro p hp
    have hstep := hmin hp
    change g x₀ + lam * net.eval Real.relu x₀ 0 ≤ g p.1 + lam * p.2.2 0
    rw [← evalScalar_def, ← hy0]
    exact hstep
  · intro x hx
    have hxmem : (x, net.evalState Real.relu x, net.eval Real.relu x) ∈ net.epigraphSet S :=
      ⟨hx, net.isEpigraphFeasible_eval x⟩
    have hstep : g x₀ + lam * y₀ 0 ≤ g x + lam * net.evalScalar Real.relu x := hmin hxmem
    change g x₀ + lam * net.evalScalar Real.relu x₀ ≤ g x + lam * net.evalScalar Real.relu x
    rw [← hy0]
    exact hstep

/-- Tightness of the unrolled ReLU LP epigraph reformulation for direct minimization of a positively
weighted single-output `Icrnn`: every optimal LP solution `(x₀, h₀, y₀)` over `net.epigraphSet S`
satisfies `y₀ 0 = net.evalScalar Real.relu x₀` and `y₀ = net.eval Real.relu x₀`, the tightened
forward pass `(x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀)` is an exact ReLU optimal
solution of the LP, and `x₀` minimizes `fun x ↦ lam * net.evalScalar Real.relu x` on `S`. -/
theorem epigraph_lp_tightness (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) {S : Set (Fin T → Fin nIn → ℝ)}
    {lam : ℝ} (hlam : 0 < lam)
    {x₀ : Fin T → Fin nIn → ℝ} {h₀ : Fin (T + 1) → Fin nHid → ℝ} {y₀ : Fin 1 → ℝ}
    (hmem : (x₀, h₀, y₀) ∈ net.epigraphSet S)
    (hmin : IsMinOn (fun p ↦ lam * p.2.2 0) (net.epigraphSet S) (x₀, h₀, y₀)) :
    y₀ 0 = net.evalScalar Real.relu x₀ ∧
    y₀ = net.eval Real.relu x₀ ∧
    net.IsExactReluState x₀ (net.evalState Real.relu x₀) ∧
    IsMinOn (fun p ↦ lam * p.2.2 0) (net.epigraphSet S)
      (x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀) ∧
    IsMinOn (fun x ↦ lam * net.evalScalar Real.relu x) S x₀ := by
  have hmin0 : IsMinOn (fun p ↦ (0 : ℝ) + lam * p.2.2 0) (net.epigraphSet S) (x₀, h₀, y₀) := by
    simpa only [zero_add] using hmin
  simpa only [zero_add] using
    net.epigraph_lp_tightness_add hW (fun _ ↦ 0) hlam hmem hmin0

/-- Minimizer equivalence between minimizing `g x + lam * net.evalScalar Real.relu x` over `S`
and minimizing `g p.1 + lam * p.2.2 0` over the unrolled epigraph set `net.epigraphSet S` at the
forward-pass lift `(x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀)`, for `0 ≤ lam`. -/
theorem epigraph_lp_isMinOn_add_iff (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) (S : Set (Fin T → Fin nIn → ℝ))
    (g : (Fin T → Fin nIn → ℝ) → ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x₀ : Fin T → Fin nIn → ℝ) :
    IsMinOn (fun x ↦ g x + lam * net.evalScalar Real.relu x) S x₀ ↔
      IsMinOn (fun p ↦ g p.1 + lam * p.2.2 0) (net.epigraphSet S)
        (x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀) := by
  constructor
  · intro hmin p hp
    have hdom := net.evalScalar_le_of_isEpigraphFeasible hW hp.2
    have hstep : g x₀ + lam * net.evalScalar Real.relu x₀ ≤
        g p.1 + lam * net.evalScalar Real.relu p.1 := hmin hp.1
    change g x₀ + lam * net.evalScalar Real.relu x₀ ≤ g p.1 + lam * p.2.2 0
    have hmul : lam * net.evalScalar Real.relu p.1 ≤ lam * p.2.2 0 :=
      mul_le_mul_of_nonneg_left hdom hlam
    linarith
  · intro hmin x hx
    have hxmem : (x, net.evalState Real.relu x, net.eval Real.relu x) ∈ net.epigraphSet S :=
      ⟨hx, net.isEpigraphFeasible_eval x⟩
    exact hmin hxmem

/-- Minimizer equivalence between minimizing `lam * net.evalScalar Real.relu x` over `S` and
minimizing `lam * p.2.2 0` over `net.epigraphSet S` at the forward-pass lift
`(x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀)`, for `0 ≤ lam`. -/
theorem epigraph_lp_isMinOn_iff (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) (S : Set (Fin T → Fin nIn → ℝ))
    {lam : ℝ} (hlam : 0 ≤ lam) (x₀ : Fin T → Fin nIn → ℝ) :
    IsMinOn (fun x ↦ lam * net.evalScalar Real.relu x) S x₀ ↔
      IsMinOn (fun p ↦ lam * p.2.2 0) (net.epigraphSet S)
        (x₀, net.evalState Real.relu x₀, net.eval Real.relu x₀) := by
  simpa only [zero_add] using net.epigraph_lp_isMinOn_add_iff hW S (fun _ ↦ 0) hlam x₀

/-- Existential minimizer equivalence: for `x₀ ∈ S` and `0 ≤ lam`, `x₀` minimizes
`fun x ↦ lam * net.evalScalar Real.relu x` on `S` if and only if there exist epigraph variables
`(h₀, y₀)` such that `(x₀, h₀, y₀)` minimizes `fun p ↦ lam * p.2.2 0` on `net.epigraphSet S`. -/
theorem epigraph_lp_exists_isMinOn_iff (net : Icrnn T nIn nHid 1)
    (hW : net.IsNonnegWeights) {S : Set (Fin T → Fin nIn → ℝ)}
    {lam : ℝ} (hlam : 0 ≤ lam) {x₀ : Fin T → Fin nIn → ℝ} (hx₀ : x₀ ∈ S) :
    IsMinOn (fun x ↦ lam * net.evalScalar Real.relu x) S x₀ ↔
      ∃ h₀ y₀, (x₀, h₀, y₀) ∈ net.epigraphSet S ∧
        IsMinOn (fun p ↦ lam * p.2.2 0) (net.epigraphSet S) (x₀, h₀, y₀) := by
  constructor
  · intro hmin
    exact ⟨net.evalState Real.relu x₀, net.eval Real.relu x₀,
      ⟨hx₀, net.isEpigraphFeasible_eval x₀⟩,
      (net.epigraph_lp_isMinOn_iff hW S hlam x₀).mp hmin⟩
  · rintro ⟨h₀, y₀, hmem, hmin⟩ x hx
    have hdom := net.evalScalar_le_of_isEpigraphFeasible hW hmem.2
    have hxmem : (x, net.evalState Real.relu x, net.eval Real.relu x) ∈ net.epigraphSet S :=
      ⟨hx, net.isEpigraphFeasible_eval x⟩
    have hstep : lam * y₀ 0 ≤ lam * net.evalScalar Real.relu x := hmin hxmem
    have hmul : lam * net.evalScalar Real.relu x₀ ≤ lam * y₀ 0 :=
      mul_le_mul_of_nonneg_left hdom hlam
    exact hmul.trans hstep

end EpigraphLP

end Icrnn

/-! ### 4. Nontrivial `Fin 2` Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def witnessI2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

private lemma witnessI2_nonneg (i j : Fin 2) : 0 ≤ witnessI2 i j := by
  simp only [witnessI2, Matrix.of_apply]
  split_ifs <;> norm_num

private def witnessIdIcrnn : Icrnn 2 2 2 2 :=
  { recWeight := witnessI2
    inWeight := witnessI2
    hidBias := 0
    outWeight := witnessI2
    skipWeight := fun _ ↦ 0
    outBias := 0 }

/-- Nontrivial positive witness for `Icrnn.IsNonnegWeights` on `T = 2, nIn = 2, nHid = 2,
nOut = 2`, exhibiting nonzero ReLU evaluation, global convexity, and bilinear epigraph complexity
counts `4` and `8`. -/
theorem exists_icrnn_isNonnegWeights_fin2 :
    ∃ net : Icrnn 2 2 2 2,
      net.IsNonnegWeights ∧
      net.eval Real.relu (fun _ i : Fin 2 ↦ if i = 0 then 1 else 2) ≠ 0 ∧
      ConvexOn ℝ Set.univ (fun x ↦ net.eval Real.relu x 0) ∧
      net.epigraphVarCount = 4 ∧
      net.epigraphIneqCount = 8 := by
  have hW : witnessIdIcrnn.IsNonnegWeights := ⟨witnessI2_nonneg, witnessI2_nonneg⟩
  refine ⟨witnessIdIcrnn, hW, ?_, witnessIdIcrnn.convexOn_eval_relu hW 0, rfl, rfl⟩
  intro h0
  have hcoord : witnessIdIcrnn.eval Real.relu (fun _ i : Fin 2 ↦ if i = 0 then 1 else 2) 0 = 0 :=
    congrFun h0 0
  rw [Icrnn.eval_apply, show Fin.last 2 = (1 : Fin 2).succ from rfl] at hcoord
  simp only [witnessIdIcrnn, witnessI2, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue,
    show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
    Icrnn.evalState_succ, Icrnn.evalState_zero] at hcoord
  norm_num [Real.relu_def] at hcoord

/-- Sharpness witness on `T = 2, nIn = 2, nHid = 2, nOut = 1`: violating `Icrnn.IsNonnegWeights`
via a negative output weight yields a ReLU `Icrnn` whose scalar output is strictly non-convex on
`(Fin 2 → Fin 2 → ℝ)` AND whose unrolled ReLU epigraph LP is unbounded below on `Set.univ` (hence
admits no minimizer). -/
theorem exists_icrnn_not_isNonnegWeights_not_convex_fin2 :
    ∃ net : Icrnn 2 2 2 1,
      ¬ net.IsNonnegWeights ∧
      ¬ ConvexOn ℝ Set.univ (net.evalScalar Real.relu) ∧
      (∀ M : ℝ, ∃ p ∈ net.epigraphSet Set.univ, p.2.2 0 < M) ∧
      (∀ p ∈ net.epigraphSet Set.univ,
        ¬ IsMinOn (fun q ↦ q.2.2 0) (net.epigraphSet Set.univ) p) := by
  let Wout : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then -1 else 0
  let net : Icrnn 2 2 2 1 :=
    { recWeight := witnessI2
      inWeight := witnessI2
      hidBias := 0
      outWeight := Wout
      skipWeight := fun _ ↦ 0
      outBias := 0 }
  have heval : ∀ x : Fin 2 → Fin 2 → ℝ,
      net.evalScalar Real.relu x = -Real.relu (Real.relu (x 0 0) + x 1 0) := fun x ↦ by
    rw [Icrnn.evalScalar_def, Icrnn.eval_apply, show Fin.last 2 = (1 : Fin 2).succ from rfl]
    simp only [net, witnessI2, Wout, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      Icrnn.evalState_succ, Icrnn.evalState_zero]
    simp
  have hunbdd : ∀ M : ℝ, ∃ p ∈ net.epigraphSet Set.univ, p.2.2 0 < M := fun M ↦ by
    let c : ℝ := max 0 (1 - M)
    let h : Fin 3 → Fin 2 → ℝ := fun t i ↦ if t = Fin.last 2 ∧ i = 0 then c else 0
    have hc0 : 0 ≤ c := le_max_left 0 (1 - M)
    have hstate : net.IsEpigraphState 0 h := by
      refine ⟨?_, ?_, ?_⟩
      · funext i
        simp [h, Fin.last]
      · intro t i
        fin_cases t <;> fin_cases i <;>
          simp [net, witnessI2, h, c, Matrix.mulVec, dotProduct, Fin.last]
      · intro t i
        fin_cases t <;> fin_cases i <;> simp [h, Fin.last, hc0]
    refine ⟨(0, h, net.epigraphOutput 0 h), ⟨Set.mem_univ 0, hstate, rfl⟩, ?_⟩
    have hout : net.epigraphOutput 0 h 0 = -c := by
      simp [Icrnn.epigraphOutput_apply, net, Wout, h, Matrix.mulVec, dotProduct]
    dsimp only
    rw [hout]
    linarith [le_max_right (0 : ℝ) (1 - M)]
  refine ⟨net, ?_, ?_, hunbdd, ?_⟩
  · intro hW
    have hneg : (0 : ℝ) ≤ net.outWeight 0 0 := hW.2 0 0
    simp only [net, Wout, Matrix.of_apply, Fin.isValue, ↓reduceIte] at hneg
    norm_num at hneg
  · intro hconv
    let x : Fin 2 → Fin 2 → ℝ := fun t i ↦ if t = 1 ∧ i = 0 then -1 else 0
    let y : Fin 2 → Fin 2 → ℝ := fun t i ↦ if t = 1 ∧ i = 0 then 1 else 0
    have hineq := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [heval, smul_eq_mul, Pi.add_apply, Pi.smul_apply, x, y, Fin.isValue] at hineq
    norm_num [Real.relu_def] at hineq
  · intro p _ hmin
    obtain ⟨q, hq, hlt⟩ := hunbdd (p.2.2 0)
    exact not_lt_of_ge (hmin hq) hlt

/-- Positive witness for `Icrnn.IsNonnegInputWeights` on `T = 2, nIn = 2, nHid = 2, nOut = 2`. -/
theorem exists_icrnn_isNonnegInputWeights_fin2 :
    ∃ net : Icrnn 2 2 2 2, net.IsNonnegInputWeights :=
  ⟨⟨witnessI2, witnessI2, 0, witnessI2, fun _ ↦ witnessI2, 0⟩,
    ⟨witnessI2_nonneg, fun _ ↦ witnessI2_nonneg⟩⟩

/-- Negative witness for `Icrnn.IsNonnegInputWeights` on `T = 2, nIn = 2, nHid = 2, nOut = 2`. -/
theorem exists_icrnn_not_isNonnegInputWeights_fin2 :
    ∃ net : Icrnn 2 2 2 2, ¬ net.IsNonnegInputWeights := by
  let negI2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then -1 else 0
  refine ⟨⟨0, negI2, 0, 0, fun _ ↦ 0, 0⟩, fun h ↦ ?_⟩
  have h00 := h.1 0 0
  simp only [negI2, Matrix.of_apply, Fin.isValue, ↓reduceIte] at h00
  norm_num at h00

/-- Positive witness for `Icrnn.IsEpigraphFeasible`, `Icrnn.IsEpigraphState`, and
`Icrnn.IsExactReluState` on `T = 2, nIn = 2, nHid = 2, nOut = 2`, together with a strictly slack
epigraph-feasible state showing that `IsEpigraphState` strictly relaxes `IsExactReluState`. -/
theorem exists_icrnn_isEpigraphFeasible_fin2 :
    ∃ (net : Icrnn 2 2 2 2) (x : Fin 2 → Fin 2 → ℝ)
      (hExact hSlack : Fin 3 → Fin 2 → ℝ) (yExact ySlack : Fin 2 → ℝ),
      net.IsEpigraphFeasible x hExact yExact ∧
      net.IsExactReluState x hExact ∧
      yExact ≠ 0 ∧
      net.IsEpigraphFeasible x hSlack ySlack ∧
      ¬ net.IsExactReluState x hSlack ∧
      yExact 0 < ySlack 0 := by
  let x : Fin 2 → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0
  let hExact := witnessIdIcrnn.evalState Real.relu x
  let yExact := witnessIdIcrnn.eval Real.relu x
  let hSlack : Fin 3 → Fin 2 → ℝ := fun t i ↦
    if t = Fin.last 2 ∧ i = 0 then hExact t i + 1 else hExact t i
  let ySlack := witnessIdIcrnn.epigraphOutput x hSlack
  have hExact_state : witnessIdIcrnn.IsEpigraphState x hExact :=
    witnessIdIcrnn.isEpigraphState_evalState x
  have hSlack_state : witnessIdIcrnn.IsEpigraphState x hSlack := by
    refine ⟨?_, ?_, ?_⟩
    · funext i
      have h0 : hExact 0 i = 0 := congrFun hExact_state.1 i
      simp [hSlack, Fin.last, h0]
    · intro t i
      have hle := hExact_state.2.1 t i
      have hprev : hSlack t.castSucc = hExact t.castSucc := by
        funext j
        have hne : t.castSucc ≠ Fin.last 2 := (Fin.castSucc_lt_last t).ne
        dsimp only [hSlack]
        exact ite_eq_right fun hc ↦ absurd hc.1 hne
      rw [hprev]
      dsimp only [hSlack]
      split_ifs
      · linarith
      · exact hle
    · intro t i
      have hnn := hExact_state.2.2 t i
      dsimp only [hSlack]
      split_ifs
      · linarith
      · exact hnn
  have hyExact0 : yExact 0 = 2 := by
    dsimp only [yExact]
    rw [Icrnn.eval_apply, show Fin.last 2 = (1 : Fin 2).succ from rfl]
    simp only [witnessIdIcrnn, witnessI2, x, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Pi.add_apply, Pi.zero_apply, Matrix.zero_apply, Fin.sum_univ_two, Fin.isValue,
      show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl,
      show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl,
      Icrnn.evalState_succ, Icrnn.evalState_zero]
    norm_num [Real.relu_def]
  have hySlack0 : ySlack 0 = yExact 0 + 1 := by
    dsimp only [ySlack, yExact]
    rw [Icrnn.epigraphOutput_apply, Icrnn.eval_apply]
    simp [witnessIdIcrnn, witnessI2, hSlack, hExact, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨witnessIdIcrnn, x, hExact, hSlack, yExact, ySlack,
    witnessIdIcrnn.isEpigraphFeasible_eval x, witnessIdIcrnn.isExactReluState_evalState x, ?_,
    ⟨hSlack_state, rfl⟩, ?_, by linarith⟩
  · intro h0
    have h00 : yExact 0 = 0 := congrFun h0 0
    linarith
  · intro hex
    have heq := (witnessIdIcrnn.isExactReluState_iff_eq_evalState x hSlack).mp hex
    have hlast : hSlack (Fin.last 2) 0 = hExact (Fin.last 2) 0 :=
      congrFun (congrFun heq (Fin.last 2)) 0
    simp only [hSlack, and_self, ↓reduceIte] at hlast
    linarith

/-- Negative witness for `Icrnn.IsEpigraphState` and `Icrnn.IsEpigraphFeasible` on
`T = 2, nIn = 2, nHid = 2, nOut = 2` when a hidden state takes a negative value. -/
theorem exists_icrnn_not_isEpigraphFeasible_fin2 :
    ∃ (net : Icrnn 2 2 2 2) (x : Fin 2 → Fin 2 → ℝ)
      (h : Fin 3 → Fin 2 → ℝ) (y : Fin 2 → ℝ),
      ¬ net.IsEpigraphState x h ∧ ¬ net.IsEpigraphFeasible x h y := by
  let h : Fin 3 → Fin 2 → ℝ := fun t i ↦ if t = (0 : Fin 2).succ ∧ i = 0 then -1 else 0
  have hnot : ¬ witnessIdIcrnn.IsEpigraphState 0 h := fun hs ↦ by
    have hnn := hs.2.2 0 0
    simp only [h, and_self, ↓reduceIte] at hnn
    norm_num at hnn
  exact ⟨witnessIdIcrnn, 0, h, 0, hnot, fun hf ↦ hnot hf.1⟩

end Witnesses

end Optimization
