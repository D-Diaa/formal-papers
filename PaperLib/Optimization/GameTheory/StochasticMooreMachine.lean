/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.GameTheory.Bimatrix.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stochastic Moore Machines in Repeated Normal-Form Games

This module formalizes finite-state **Stochastic Moore Machines** interacting in repeated two-player
normal-form games (`Cslib.GameTheory.BimatrixGame`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

A Stochastic Moore Machine over finite decision-state space `Q`, own action space `Act`, and
opponent action space `OppAct` equips each state `q : Q` with a Moore output action
`output q : Act`, an initial state distribution `initDist : Q → ℝ`, and a Markov state transition
kernel `transProb : Q → OppAct → Q → ℝ` whose rows `transProb q b` are probability distributions
on `Q`.

We also formalize the factored specialization `FactoredStochasticMooreMachine` parameterized by a
primary transition `nextNode : Q → OppAct → Q`, retention probability `stayProb q b ∈ [0, 1]`, and
opponent-action-conditioned exploration distribution `exploreDist : OppAct → Q → ℝ`, together with
its canonical embedding `toStochasticMooreMachine` and factored one-step update identity
`stepStateDist_eq_factored`.

For two interacting machines `M₁` and `M₂`, we formalize both:
1. The **true joint Markov chain** on `Q₁ × Q₂` (`jointInitDist`, `jointTransProb`, `jointStep`,
   `jointStateDist`) with marginals (`marginal₁`, `marginal₂`) and joint stage payoffs
   (`jointStagePayoff₁`, `jointStagePayoff₂`).
2. The **decoupled mean-field approximation** on `(Q₁ → ℝ) × (Q₂ → ℝ)` (`meanFieldStep`,
   `meanFieldStateDist`), which updates each player's marginal distribution against the opponent's
   emitted marginal strategy. We prove exact agreement of the one-step marginals and stage payoffs
   on product distributions (`marginal₁_jointStep_prod`, `marginal₂_jointStep_prod`,
   `jointStagePayoff₁_prod`, `jointStagePayoff₂_prod`) and exact agreement at all horizons for
   stationary reactive machines (`jointStateDist_stationary_reactive`,
   `meanFieldStateDist_stationary_reactive`).

## Main definitions

* `PaperLib.Optimization.GameTheory.StochasticMooreMachine`: universe-polymorphic finite-state
  Stochastic Moore Machine over `(Q, Act, OppAct)` with an arbitrary Markov transition kernel
  `transProb : Q → OppAct → Q → ℝ`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.deterministic`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.reactive`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stationaryReactive`: canonical
  constructors for deterministic Moore automata, reactive stochastic strategies, and stationary
  reactive embeddings of mixed strategies.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.emitStrategy`: mixed action strategy on
  `Act` induced by a state distribution on `Q`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stepStateDist`: one-step Markov update of
  the state distribution against an opponent mixed strategy.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stagePayoff₁`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stagePayoff₂`: state-factored expected
  stage payoffs against an opponent mixed strategy.
* `PaperLib.Optimization.GameTheory.FactoredStochasticMooreMachine`: factored specialization
  `(nextNode, stayProb, exploreDist)` and its embedding `toStochasticMooreMachine`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.meanFieldStep`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.meanFieldStateDist`: decoupled
  mean-field product-marginal evolution of two interacting Stochastic Moore Machines.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointInitDist`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointTransProb`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointStep`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointStateDist`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.marginal₁`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.marginal₂`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointStagePayoff₁`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.jointStagePayoff₂`: true joint Markov
  evolution on `Q₁ × Q₂`, state marginals, and joint expected stage payoffs.

## Main results

* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.transProb_nonneg`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.sum_transProb_eq_one`: entrywise
  nonnegativity and unit row sums of `transProb`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isMixedStrategy_emitStrategy`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.emitStrategy_of_equiv`: simplex
  invariance of emitted strategies and explicit inversion under state-action bijections.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isMixedStrategy_stepStateDist`: simplex
  invariance of the one-step state distribution update.
* `PaperLib.Optimization.GameTheory.FactoredStochasticMooreMachine.isMixedStrategy_transProb`,
  `PaperLib.Optimization.GameTheory.FactoredStochasticMooreMachine.stepStateDist_eq_factored`:
  Markov kernel validity and factored single-pass decomposition for
  `FactoredStochasticMooreMachine`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stagePayoff₁_eq_payoff₁`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.stagePayoff₂_eq_payoff₂`: identity
  between state-factored stage payoffs and `Cslib.GameTheory.BimatrixGame.payoff₁` / `payoff₂`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isMixedStrategy_meanFieldStateDist`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isMixedStrategy_jointStateDist`:
  simplex invariance of `K`-step mean-field and joint Markov state distributions.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.marginal₁_jointStep_prod`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.marginal₂_jointStep_prod`: one-step
  marginal agreement between the joint Markov step on a product distribution and `stepStateDist`.
* `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isNash_meanField_of_reactive`,
  `PaperLib.Optimization.GameTheory.StochasticMooreMachine.isNash_joint_of_reactive`: stationary
  reactive machines encoding a Nash equilibrium `(x, y)` maintain constant product distributions,
  emit `(x, y)` at every horizon `K`, and achieve the Nash equilibrium payoffs under both
  mean-field and true joint Markov dynamics.

## References

* E. F. Moore, *Gedanken-experiments on Sequential Machines*, Automata Studies, Annals of
  Mathematics Studies **34**, Princeton University Press, pp. 129–153 (1956),
  ISBN 978-0-691-07916-5.
* A. Paz, *Introduction to Probabilistic Automata*, Academic Press, New York (1971),
  ISBN 978-0-12-547650-8.
* M. J. Osborne and A. Rubinstein, *A Course in Game Theory*, MIT Press, Cambridge, MA (1994),
  Chapter 9, ISBN 978-0-262-65040-3.
-/

public section

open Cslib.GameTheory Matrix

namespace PaperLib.Optimization.GameTheory

section Core

universe u v w

/-- A finite-state **Stochastic Moore Machine** over state space `Q`, own action space `Act`, and
opponent action space `OppAct`. Starting from initial state distribution `initDist`, each state
`q : Q` emits deterministic Moore output `output q : Act` and, upon observing opponent action
`b : OppAct`, transitions to the next state according to the Markov kernel row `transProb q b`. -/
@[ext]
structure StochasticMooreMachine (Q : Type u) (Act : Type v) (OppAct : Type w)
    [Fintype Q] [Fintype Act] where
  /-- Initial probability distribution over decision states `Q`. -/
  initDist : Q → ℝ
  /-- Moore output action emitted at each decision state `q : Q`. -/
  output : Q → Act
  /-- Markov state transition kernel from `q` to `q'` upon observing opponent action `b`. -/
  transProb : Q → OppAct → Q → ℝ
  /-- The initial state distribution is a valid probability distribution on `Q`. -/
  isMixedStrategy_initDist : IsMixedStrategy initDist
  /-- Each `(q, b)` row of `transProb` is a valid probability distribution on `Q`. -/
  isMixedStrategy_transProb : ∀ q b, IsMixedStrategy (transProb q b)

namespace StochasticMooreMachine

variable {Q : Type u} {Act : Type v} {OppAct : Type w} [Fintype Q] [Fintype Act]

/-- Every transition probability entry is nonnegative. -/
theorem transProb_nonneg (M : StochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) (q' : Q) : 0 ≤ M.transProb q b q' :=
  (M.isMixedStrategy_transProb q b).nonneg q'

/-- Transition probabilities from `(q, b)` sum to `1` over `q' : Q`. -/
theorem sum_transProb_eq_one (M : StochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) : ∑ q', M.transProb q b q' = 1 :=
  (M.isMixedStrategy_transProb q b).sum_eq_one

/-- Construct a deterministic Moore automaton starting at state `q₀` with transition `step`. -/
noncomputable def deterministic [DecidableEq Q] (q₀ : Q) (out : Q → Act)
    (step : Q → OppAct → Q) : StochasticMooreMachine Q Act OppAct where
  initDist := Pi.single q₀ 1
  output := out
  transProb q b := Pi.single (step q b) 1
  isMixedStrategy_initDist := isMixedStrategy_single q₀
  isMixedStrategy_transProb q b := isMixedStrategy_single (step q b)

/-- Construct a reactive (memory-one) Stochastic Moore Machine whose transition rows depend only on
the opponent action `b : OppAct`. -/
def reactive (init : Q → ℝ) (hinit : IsMixedStrategy init) (out : Q → Act)
    (trans : OppAct → Q → ℝ) (htrans : ∀ b, IsMixedStrategy (trans b)) :
    StochasticMooreMachine Q Act OppAct where
  initDist := init
  output := out
  transProb _ b := trans b
  isMixedStrategy_initDist := hinit
  isMixedStrategy_transProb _ b := htrans b

/-- Construct a stationary reactive Stochastic Moore Machine encoding a mixed strategy `x : Act → ℝ`
via a state-action equivalence `e : Q ≃ Act`. -/
def stationaryReactive (e : Q ≃ Act) (x : Act → ℝ) (hx : IsMixedStrategy x) :
    StochasticMooreMachine Q Act OppAct :=
  let u₀ : Q → ℝ := fun q ↦ x (e q)
  have hu₀ : IsMixedStrategy u₀ :=
    isMixedStrategy_iff.mpr ⟨fun q ↦ hx.nonneg (e q), (e.sum_comp x).trans hx.sum_eq_one⟩
  reactive u₀ hu₀ e (fun _ ↦ u₀) (fun _ ↦ hu₀)

noncomputable instance instInhabited [Inhabited Q] [Inhabited Act] :
    Inhabited (StochasticMooreMachine Q Act OppAct) := by
  classical
  exact ⟨deterministic default (fun _ ↦ default) (fun q _ ↦ q)⟩

/-- Mixed action strategy on `Act` emitted by `M` when its state distribution is `u : Q → ℝ`. -/
def emitStrategy [DecidableEq Act] (M : StochasticMooreMachine Q Act OppAct)
    (u : Q → ℝ) : Act → ℝ :=
  fun a ↦ ∑ q, if M.output q = a then u q else 0

/-- Emitted action probabilities are nonnegative whenever `u` is nonnegative. -/
theorem emitStrategy_nonneg [DecidableEq Act] (M : StochasticMooreMachine Q Act OppAct)
    {u : Q → ℝ} (hu : ∀ q, 0 ≤ u q) (a : Act) : 0 ≤ M.emitStrategy u a := by
  refine Finset.sum_nonneg fun q _ ↦ ?_
  split_ifs
  · exact hu q
  · exact le_rfl

/-- The sum of emitted action probabilities equals the sum of state probabilities. -/
theorem sum_emitStrategy [DecidableEq Act] (M : StochasticMooreMachine Q Act OppAct)
    (u : Q → ℝ) : ∑ a, M.emitStrategy u a = ∑ q, u q := by
  unfold emitStrategy
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- If `u` is a probability distribution on `Q`, then `M.emitStrategy u` is a valid mixed strategy
on `Act`. -/
theorem isMixedStrategy_emitStrategy [DecidableEq Act] (M : StochasticMooreMachine Q Act OppAct)
    {u : Q → ℝ} (hu : IsMixedStrategy u) : IsMixedStrategy (M.emitStrategy u) :=
  isMixedStrategy_iff.mpr
    ⟨M.emitStrategy_nonneg hu.nonneg, (M.sum_emitStrategy u).trans hu.sum_eq_one⟩

/-- When `output` is a bijection `e : Q ≃ Act`, the emitted mixed strategy at `a` equals
`u (e.symm a)`. -/
theorem emitStrategy_of_equiv [DecidableEq Act] (M : StochasticMooreMachine Q Act OppAct)
    (e : Q ≃ Act) (hout : M.output = e) (u : Q → ℝ) (a : Act) :
    M.emitStrategy u a = u (e.symm a) := by
  classical
  unfold emitStrategy
  rw [hout]
  have hcongr : (∑ q : Q, if e q = a then u q else 0) =
      ∑ q : Q, if q = e.symm a then u q else 0 := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : q = e.symm a
    · subst h; simp
    · have hne : e q ≠ a := fun heq ↦ h (e.eq_symm_apply.mpr heq)
      simp [h, hne]
  rw [hcongr]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- One-step state-distribution update of `M` from state distribution `u : Q → ℝ` against opponent
action distribution `y : OppAct → ℝ`. -/
def stepStateDist [Fintype OppAct] (M : StochasticMooreMachine Q Act OppAct)
    (u : Q → ℝ) (y : OppAct → ℝ) : Q → ℝ :=
  fun q' ↦ ∑ q, ∑ b, u q * y b * M.transProb q b q'

/-- `stepStateDist` preserves probability distributions (`IsMixedStrategy`). -/
theorem isMixedStrategy_stepStateDist [Fintype OppAct]
    (M : StochasticMooreMachine Q Act OppAct) {u : Q → ℝ} {y : OppAct → ℝ}
    (hu : IsMixedStrategy u) (hy : IsMixedStrategy y) :
    IsMixedStrategy (M.stepStateDist u y) := by
  refine isMixedStrategy_iff.mpr ⟨fun q' ↦ ?_, ?_⟩
  · refine Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    exact mul_nonneg (mul_nonneg (hu.nonneg q) (hy.nonneg b)) (M.transProb_nonneg q b q')
  · unfold stepStateDist
    calc
      ∑ q', ∑ q, ∑ b, u q * y b * M.transProb q b q'
          = ∑ q, ∑ q', ∑ b, u q * y b * M.transProb q b q' := Finset.sum_comm
      _ = ∑ q, ∑ b, ∑ q', u q * y b * M.transProb q b q' :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ q, ∑ b, u q * y b * (∑ q', M.transProb q b q') := by
            refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ q, ∑ b, u q * y b := by
            simp only [M.sum_transProb_eq_one, mul_one]
      _ = (∑ q, u q) * (∑ b, y b) := (Finset.sum_mul_sum _ _ _ _).symm
      _ = 1 := by rw [hu.sum_eq_one, hy.sum_eq_one, mul_one]

/-- State-factored expected stage payoff for the row player in `G : BimatrixGame Act OppAct`. -/
def stagePayoff₁ [Fintype OppAct] (G : BimatrixGame Act OppAct)
    (M : StochasticMooreMachine Q Act OppAct) (u : Q → ℝ) (y : OppAct → ℝ) : ℝ :=
  ∑ q, u q * (∑ b, G.A (M.output q) b * y b)

/-- State-factored expected stage payoff for the column player in `G : BimatrixGame OppAct Act`. -/
def stagePayoff₂ [Fintype OppAct] (G : BimatrixGame OppAct Act)
    (M : StochasticMooreMachine Q Act OppAct) (v : Q → ℝ) (x : OppAct → ℝ) : ℝ :=
  ∑ q, v q * (∑ a, x a * G.B a (M.output q))

/-- The state-factored row stage payoff equals `BimatrixGame.payoff₁` at `M.emitStrategy u`. -/
theorem stagePayoff₁_eq_payoff₁ [DecidableEq Act] [Fintype OppAct]
    (G : BimatrixGame Act OppAct) (M : StochasticMooreMachine Q Act OppAct)
    (u : Q → ℝ) (y : OppAct → ℝ) :
    M.stagePayoff₁ G u y = G.payoff₁ (M.emitStrategy u) y := by
  rw [G.payoff₁_eq_dotProduct]
  unfold stagePayoff₁ emitStrategy dotProduct mulVec
  calc
    ∑ q, u q * (∑ b, G.A (M.output q) b * y b)
        = ∑ q, ∑ a, (if M.output q = a then u q else 0) * (∑ b, G.A a b * y b) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ a, ∑ q, (if M.output q = a then u q else 0) * (∑ b, G.A a b * y b) :=
          Finset.sum_comm
    _ = ∑ a, (∑ q, if M.output q = a then u q else 0) * (∑ b, G.A a b * y b) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]

/-- The state-factored column stage payoff equals `BimatrixGame.payoff₂` at `M.emitStrategy v`. -/
theorem stagePayoff₂_eq_payoff₂ [DecidableEq Act] [Fintype OppAct]
    (G : BimatrixGame OppAct Act) (M : StochasticMooreMachine Q Act OppAct)
    (v : Q → ℝ) (x : OppAct → ℝ) :
    M.stagePayoff₂ G v x = G.payoff₂ x (M.emitStrategy v) := by
  rw [G.payoff₂_eq_dotProduct]
  unfold stagePayoff₂ emitStrategy dotProduct vecMul
  calc
    ∑ q, v q * (∑ a, x a * G.B a (M.output q))
        = ∑ q, ∑ b, (if M.output q = b then v q else 0) * (∑ a, x a * G.B a b) := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = ∑ b, ∑ q, (if M.output q = b then v q else 0) * (∑ a, x a * G.B a b) :=
          Finset.sum_comm
    _ = ∑ b, (∑ q, if M.output q = b then v q else 0) * (∑ a, x a * G.B a b) := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_mul]

end StochasticMooreMachine

end Core

section Factored

universe u v w

/-- A **factored Stochastic Moore Machine** over state space `Q`, own action space `Act`, and
opponent action space `OppAct`. Each decision state `q : Q` emits `output q : Act` and, upon
observing opponent action `b : OppAct`, transitions to `nextNode q b` with probability
`stayProb q b ∈ [0, 1]` and samples from the state-independent distribution `exploreDist b` with
probability `1 - stayProb q b`. -/
@[ext]
structure FactoredStochasticMooreMachine (Q : Type u) (Act : Type v) (OppAct : Type w)
    [Fintype Q] [Fintype Act] where
  /-- Initial probability distribution over decision states `Q`. -/
  initDist : Q → ℝ
  /-- Moore output action emitted at each decision state `q : Q`. -/
  output : Q → Act
  /-- Primary deterministic successor state for `(q, b) : Q × OppAct`. -/
  nextNode : Q → OppAct → Q
  /-- Probability in `[0, 1]` of following `nextNode q b` at `(q, b)`. -/
  stayProb : Q → OppAct → ℝ
  /-- Opponent-action-conditioned stochastic exploration distribution on `Q`. -/
  exploreDist : OppAct → Q → ℝ
  /-- The initial state distribution is a valid probability distribution on `Q`. -/
  isMixedStrategy_initDist : IsMixedStrategy initDist
  /-- Retention probabilities are nonnegative. -/
  stayProb_nonneg : ∀ q b, 0 ≤ stayProb q b
  /-- Retention probabilities are at most `1`. -/
  stayProb_le_one : ∀ q b, stayProb q b ≤ 1
  /-- Each row of `exploreDist` is a valid probability distribution on `Q`. -/
  isMixedStrategy_exploreDist : ∀ b, IsMixedStrategy (exploreDist b)

namespace FactoredStochasticMooreMachine

variable {Q : Type u} {Act : Type v} {OppAct : Type w} [Fintype Q] [Fintype Act]

/-- Factored Markov transition probability from `q` to `q'` upon observing opponent action `b`. -/
def transProb [DecidableEq Q] (F : FactoredStochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) (q' : Q) : ℝ :=
  (if F.nextNode q b = q' then F.stayProb q b else 0) +
    (1 - F.stayProb q b) * F.exploreDist b q'

/-- Every factored transition probability entry is nonnegative. -/
theorem transProb_nonneg [DecidableEq Q] (F : FactoredStochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) (q' : Q) : 0 ≤ F.transProb q b q' := by
  unfold transProb
  have h1 : 0 ≤ if F.nextNode q b = q' then F.stayProb q b else 0 := by
    split_ifs
    · exact F.stayProb_nonneg q b
    · exact le_rfl
  have h2 : 0 ≤ (1 - F.stayProb q b) * F.exploreDist b q' :=
    mul_nonneg (sub_nonneg.mpr (F.stayProb_le_one q b))
      ((F.isMixedStrategy_exploreDist b).nonneg q')
  exact add_nonneg h1 h2

/-- Factored transition probabilities from `(q, b)` sum to `1` over `q' : Q`. -/
theorem sum_transProb_eq_one [DecidableEq Q] (F : FactoredStochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) : ∑ q', F.transProb q b q' = 1 := by
  unfold transProb
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    (F.isMixedStrategy_exploreDist b).sum_eq_one, mul_one, add_sub_cancel]

/-- Each `(q, b)` row of `F.transProb` is a valid probability distribution on `Q`. -/
theorem isMixedStrategy_transProb [DecidableEq Q] (F : FactoredStochasticMooreMachine Q Act OppAct)
    (q : Q) (b : OppAct) : IsMixedStrategy (F.transProb q b) :=
  isMixedStrategy_iff.mpr ⟨F.transProb_nonneg q b, F.sum_transProb_eq_one q b⟩

/-- View a `FactoredStochasticMooreMachine` as a general `StochasticMooreMachine`. -/
def toStochasticMooreMachine [DecidableEq Q] (F : FactoredStochasticMooreMachine Q Act OppAct) :
    StochasticMooreMachine Q Act OppAct where
  initDist := F.initDist
  output := F.output
  transProb := F.transProb
  isMixedStrategy_initDist := F.isMixedStrategy_initDist
  isMixedStrategy_transProb := F.isMixedStrategy_transProb

@[simp]
theorem toStochasticMooreMachine_initDist [DecidableEq Q]
    (F : FactoredStochasticMooreMachine Q Act OppAct) :
    F.toStochasticMooreMachine.initDist = F.initDist := by
  unfold toStochasticMooreMachine
  rfl

@[simp]
theorem toStochasticMooreMachine_output [DecidableEq Q]
    (F : FactoredStochasticMooreMachine Q Act OppAct) :
    F.toStochasticMooreMachine.output = F.output := by
  unfold toStochasticMooreMachine
  rfl

@[simp]
theorem toStochasticMooreMachine_transProb [DecidableEq Q]
    (F : FactoredStochasticMooreMachine Q Act OppAct) :
    F.toStochasticMooreMachine.transProb = F.transProb := by
  unfold toStochasticMooreMachine
  rfl

noncomputable instance instInhabited [Inhabited Q] [Inhabited Act] :
    Inhabited (FactoredStochasticMooreMachine Q Act OppAct) := by
  classical
  exact ⟨{
    initDist := Pi.single default 1
    output := fun _ ↦ default
    nextNode := fun q _ ↦ q
    stayProb := fun _ _ ↦ 1
    exploreDist := fun _ ↦ Pi.single default 1
    isMixedStrategy_initDist := isMixedStrategy_single default
    stayProb_nonneg := fun _ _ ↦ zero_le_one
    stayProb_le_one := fun _ _ ↦ le_rfl
    isMixedStrategy_exploreDist := fun _ ↦ isMixedStrategy_single default
  }⟩

/-- Factored form of `stepStateDist` for `F.toStochasticMooreMachine`, decomposing the state update
into a direct retention pass over `Q × OppAct` and an exploration matrix-vector product over
`OppAct × Q`. -/
theorem stepStateDist_eq_factored [DecidableEq Q] [Fintype OppAct]
    (F : FactoredStochasticMooreMachine Q Act OppAct) (u : Q → ℝ) (y : OppAct → ℝ) (q' : Q) :
    F.toStochasticMooreMachine.stepStateDist u y q' =
      (∑ q, ∑ b, if F.nextNode q b = q' then u q * y b * F.stayProb q b else 0) +
        ∑ b, (∑ q, u q * y b * (1 - F.stayProb q b)) * F.exploreDist b q' := by
  unfold StochasticMooreMachine.stepStateDist
  rw [toStochasticMooreMachine_transProb]
  unfold transProb
  have hsplit : ∀ (q : Q) (b : OppAct),
      u q * y b * ((if F.nextNode q b = q' then F.stayProb q b else 0) +
          (1 - F.stayProb q b) * F.exploreDist b q') =
        (if F.nextNode q b = q' then u q * y b * F.stayProb q b else 0) +
          (u q * y b * (1 - F.stayProb q b)) * F.exploreDist b q' := by
    intro q b
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]

end FactoredStochasticMooreMachine

end Factored

section TwoPlayer

universe u₁ u₂ v₁ v₂

variable {Q₁ : Type u₁} {Q₂ : Type u₂} {Act₁ : Type v₁} {Act₂ : Type v₂}
  [Fintype Q₁] [Fintype Q₂] [Fintype Act₁] [Fintype Act₂]

namespace StochasticMooreMachine

/-! ### Decoupled Mean-Field Product-Marginal Evolution -/

/-- One-step decoupled mean-field update of independent state marginals `(u, v)` for two
interacting Stochastic Moore Machines, updating each machine against the opponent's emitted
marginal strategy. -/
def meanFieldStep [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (uv : (Q₁ → ℝ) × (Q₂ → ℝ)) :
    (Q₁ → ℝ) × (Q₂ → ℝ) :=
  let x := M₁.emitStrategy uv.1
  let y := M₂.emitStrategy uv.2
  (M₁.stepStateDist uv.1 y, M₂.stepStateDist uv.2 x)

/-- First marginal of `meanFieldStep`. -/
@[simp]
theorem meanFieldStep_fst [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (uv : (Q₁ → ℝ) × (Q₂ → ℝ)) :
    (meanFieldStep M₁ M₂ uv).1 = M₁.stepStateDist uv.1 (M₂.emitStrategy uv.2) := by
  unfold meanFieldStep
  rfl

/-- Second marginal of `meanFieldStep`. -/
@[simp]
theorem meanFieldStep_snd [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (uv : (Q₁ → ℝ) × (Q₂ → ℝ)) :
    (meanFieldStep M₁ M₂ uv).2 = M₂.stepStateDist uv.2 (M₁.emitStrategy uv.1) := by
  unfold meanFieldStep
  rfl

/-- Decoupled mean-field state-distribution pair after `K` iterations from
`(M₁.initDist, M₂.initDist)`. -/
def meanFieldStateDist [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) : (Q₁ → ℝ) × (Q₂ → ℝ) :=
  (meanFieldStep M₁ M₂)^[K] (M₁.initDist, M₂.initDist)

@[simp]
theorem meanFieldStateDist_zero [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) :
    meanFieldStateDist M₁ M₂ 0 = (M₁.initDist, M₂.initDist) := by
  unfold meanFieldStateDist
  rfl

/-- Recurrence relation for `meanFieldStateDist` at step `K + 1`. -/
theorem meanFieldStateDist_succ [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) :
    meanFieldStateDist M₁ M₂ (K + 1) = meanFieldStep M₁ M₂ (meanFieldStateDist M₁ M₂ K) :=
  Function.iterate_succ_apply' (meanFieldStep M₁ M₂) K (M₁.initDist, M₂.initDist)

/-- Both components of `meanFieldStateDist M₁ M₂ K` remain valid probability distributions on `Q₁`
and `Q₂` for every horizon `K : ℕ`. -/
theorem isMixedStrategy_meanFieldStateDist [DecidableEq Act₁] [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) :
    IsMixedStrategy (meanFieldStateDist M₁ M₂ K).1 ∧
      IsMixedStrategy (meanFieldStateDist M₁ M₂ K).2 := by
  induction K with
  | zero =>
    rw [meanFieldStateDist_zero]
    exact ⟨M₁.isMixedStrategy_initDist, M₂.isMixedStrategy_initDist⟩
  | succ k ih =>
    rw [meanFieldStateDist_succ]
    exact ⟨M₁.isMixedStrategy_stepStateDist ih.1 (M₂.isMixedStrategy_emitStrategy ih.2),
      M₂.isMixedStrategy_stepStateDist ih.2 (M₁.isMixedStrategy_emitStrategy ih.1)⟩

/-- Stationary reactive machines `stationaryReactive e₁ x hx` and `stationaryReactive e₂ y hy`
maintain constant decoupled mean-field state distributions `(x ∘ e₁, y ∘ e₂)` across all horizons
`K : ℕ`. -/
theorem meanFieldStateDist_stationary_reactive [DecidableEq Act₁] [DecidableEq Act₂]
    {x : Act₁ → ℝ} {y : Act₂ → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (e₁ : Q₁ ≃ Act₁) (e₂ : Q₂ ≃ Act₂) (K : ℕ) :
    meanFieldStateDist (stationaryReactive (OppAct := Act₂) e₁ x hx)
      (stationaryReactive (OppAct := Act₁) e₂ y hy) K =
      (fun q ↦ x (e₁ q), fun q ↦ y (e₂ q)) := by
  let u₀ : Q₁ → ℝ := fun q ↦ x (e₁ q)
  let v₀ : Q₂ → ℝ := fun q ↦ y (e₂ q)
  have hu₀ : IsMixedStrategy u₀ :=
    isMixedStrategy_iff.mpr ⟨fun q ↦ hx.nonneg (e₁ q), (e₁.sum_comp x).trans hx.sum_eq_one⟩
  have hv₀ : IsMixedStrategy v₀ :=
    isMixedStrategy_iff.mpr ⟨fun q ↦ hy.nonneg (e₂ q), (e₂.sum_comp y).trans hy.sum_eq_one⟩
  set M₁ : StochasticMooreMachine Q₁ Act₁ Act₂ := stationaryReactive e₁ x hx
  set M₂ : StochasticMooreMachine Q₂ Act₂ Act₁ := stationaryReactive e₂ y hy
  have hstep₁ : ∀ {w : Act₂ → ℝ}, IsMixedStrategy w → M₁.stepStateDist u₀ w = u₀ := by
    intro w hw
    ext q'
    change (∑ q, ∑ b, u₀ q * w b * u₀ q') = u₀ q'
    have hsum : (∑ q, ∑ b, u₀ q * w b * u₀ q') =
        ((∑ q, u₀ q) * (∑ b, w b)) * u₀ q' := by
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_mul_sum]
    rw [hsum, hu₀.sum_eq_one, hw.sum_eq_one, one_mul, one_mul]
  have hstep₂ : ∀ {w : Act₁ → ℝ}, IsMixedStrategy w → M₂.stepStateDist v₀ w = v₀ := by
    intro w hw
    ext q'
    change (∑ q, ∑ a, v₀ q * w a * v₀ q') = v₀ q'
    have hsum : (∑ q, ∑ a, v₀ q * w a * v₀ q') =
        ((∑ q, v₀ q) * (∑ a, w a)) * v₀ q' := by
      simp_rw [← Finset.sum_mul]
      rw [Finset.sum_mul_sum]
    rw [hsum, hv₀.sum_eq_one, hw.sum_eq_one, one_mul, one_mul]
  induction K with
  | zero =>
    rw [meanFieldStateDist_zero]
    rfl
  | succ k ih =>
    rw [meanFieldStateDist_succ, ih]
    exact Prod.ext (hstep₁ (M₂.isMixedStrategy_emitStrategy hv₀))
      (hstep₂ (M₁.isMixedStrategy_emitStrategy hu₀))

/-- If `(x, y)` is a Nash equilibrium of `G : BimatrixGame Act₁ Act₂`, then stationary reactive
Stochastic Moore Machines over `Q₁ ≃ Act₁` and `Q₂ ≃ Act₂` emit `(x, y)` from the decoupled
mean-field state distributions `meanFieldStateDist M₁ M₂ K` and realize the Nash equilibrium at
every horizon `K : ℕ`. -/
theorem isNash_meanField_of_reactive [DecidableEq Act₁] [DecidableEq Act₂]
    {G : BimatrixGame Act₁ Act₂} {x : Act₁ → ℝ} {y : Act₂ → ℝ}
    (hNash : G.IsNash x y) (e₁ : Q₁ ≃ Act₁) (e₂ : Q₂ ≃ Act₂) (K : ℕ) :
    let hx := (BimatrixGame.isNash_iff.mp hNash).1.isMixedStrategy
    let hy := (BimatrixGame.isNash_iff.mp hNash).2.isMixedStrategy
    let M₁ := stationaryReactive (OppAct := Act₂) e₁ x hx
    let M₂ := stationaryReactive (OppAct := Act₁) e₂ y hy
    let uv := meanFieldStateDist M₁ M₂ K
    M₁.emitStrategy uv.1 = x ∧ M₂.emitStrategy uv.2 = y ∧
      G.IsNash (M₁.emitStrategy uv.1) (M₂.emitStrategy uv.2) := by
  intro hx hy M₁ M₂ uv
  have huv : uv = (fun q ↦ x (e₁ q), fun q ↦ y (e₂ q)) :=
    meanFieldStateDist_stationary_reactive hx hy e₁ e₂ K
  have hx_eq : M₁.emitStrategy uv.1 = x := by
    rw [huv]
    ext a
    rw [M₁.emitStrategy_of_equiv e₁ rfl (fun q ↦ x (e₁ q)) a]
    simp
  have hy_eq : M₂.emitStrategy uv.2 = y := by
    rw [huv]
    ext b
    rw [M₂.emitStrategy_of_equiv e₂ rfl (fun q ↦ y (e₂ q)) b]
    simp
  exact ⟨hx_eq, hy_eq, hx_eq.symm ▸ hy_eq.symm ▸ hNash⟩

/-! ### True Joint Markov Evolution on `Q₁ × Q₂` -/

/-- Initial product distribution on `Q₁ × Q₂` induced by independent initialization of `M₁` and
`M₂`. -/
def jointInitDist (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) : Q₁ × Q₂ → ℝ :=
  fun q ↦ M₁.initDist q.1 * M₂.initDist q.2

/-- `jointInitDist M₁ M₂` is a valid probability distribution on `Q₁ × Q₂`. -/
theorem isMixedStrategy_jointInitDist (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) :
    IsMixedStrategy (jointInitDist M₁ M₂) := by
  refine isMixedStrategy_iff.mpr ⟨fun q ↦ ?_, ?_⟩
  · exact mul_nonneg (M₁.isMixedStrategy_initDist.nonneg q.1)
      (M₂.isMixedStrategy_initDist.nonneg q.2)
  · unfold jointInitDist
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
      M₁.isMixedStrategy_initDist.sum_eq_one, M₂.isMixedStrategy_initDist.sum_eq_one, mul_one]

/-- Joint Markov transition kernel on `Q₁ × Q₂` for two interacting Stochastic Moore Machines: at
joint state `q = (q₁, q₂)`, `M₁` observes `M₂.output q₂` and `M₂` observes `M₁.output q₁`,
transitioning conditionally independently to `q' = (q₁', q₂')`. -/
def jointTransProb (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (q q' : Q₁ × Q₂) : ℝ :=
  M₁.transProb q.1 (M₂.output q.2) q'.1 * M₂.transProb q.2 (M₁.output q.1) q'.2

/-- Every entry of `jointTransProb` is nonnegative. -/
theorem jointTransProb_nonneg (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (q q' : Q₁ × Q₂) :
    0 ≤ jointTransProb M₁ M₂ q q' :=
  mul_nonneg (M₁.transProb_nonneg q.1 (M₂.output q.2) q'.1)
    (M₂.transProb_nonneg q.2 (M₁.output q.1) q'.2)

/-- Transition probabilities from `q : Q₁ × Q₂` sum to `1` over `q' : Q₁ × Q₂`. -/
theorem sum_jointTransProb_eq_one (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (q : Q₁ × Q₂) :
    ∑ q', jointTransProb M₁ M₂ q q' = 1 := by
  unfold jointTransProb
  rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum,
    M₁.sum_transProb_eq_one, M₂.sum_transProb_eq_one, mul_one]

/-- Each row `jointTransProb M₁ M₂ q` is a valid probability distribution on `Q₁ × Q₂`. -/
theorem isMixedStrategy_jointTransProb (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (q : Q₁ × Q₂) :
    IsMixedStrategy (jointTransProb M₁ M₂ q) :=
  isMixedStrategy_iff.mpr ⟨jointTransProb_nonneg M₁ M₂ q, sum_jointTransProb_eq_one M₁ M₂ q⟩

/-- True one-step Markov transition operator on joint state distributions `Q₁ × Q₂ → ℝ`. -/
def jointStep (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (w : Q₁ × Q₂ → ℝ) : Q₁ × Q₂ → ℝ :=
  fun q' ↦ ∑ q, w q * jointTransProb M₁ M₂ q q'

/-- `jointStep` preserves probability distributions (`IsMixedStrategy`) on `Q₁ × Q₂`. -/
theorem isMixedStrategy_jointStep (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) {w : Q₁ × Q₂ → ℝ} (hw : IsMixedStrategy w) :
    IsMixedStrategy (jointStep M₁ M₂ w) := by
  refine isMixedStrategy_iff.mpr ⟨fun q' ↦ ?_, ?_⟩
  · refine Finset.sum_nonneg fun q _ ↦ ?_
    exact mul_nonneg (hw.nonneg q) (jointTransProb_nonneg M₁ M₂ q q')
  · unfold jointStep
    calc
      ∑ q', ∑ q, w q * jointTransProb M₁ M₂ q q'
          = ∑ q, ∑ q', w q * jointTransProb M₁ M₂ q q' := Finset.sum_comm
      _ = ∑ q, w q * ∑ q', jointTransProb M₁ M₂ q q' := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = ∑ q, w q := by
            simp only [sum_jointTransProb_eq_one, mul_one]
      _ = 1 := hw.sum_eq_one

/-- Exact joint state distribution on `Q₁ × Q₂` after `K` steps of interaction starting from
`jointInitDist M₁ M₂`. -/
def jointStateDist (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) : Q₁ × Q₂ → ℝ :=
  (jointStep M₁ M₂)^[K] (jointInitDist M₁ M₂)

@[simp]
theorem jointStateDist_zero (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) :
    jointStateDist M₁ M₂ 0 = jointInitDist M₁ M₂ := by
  unfold jointStateDist
  rfl

/-- Recurrence relation for `jointStateDist` at step `K + 1`. -/
theorem jointStateDist_succ (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) :
    jointStateDist M₁ M₂ (K + 1) = jointStep M₁ M₂ (jointStateDist M₁ M₂ K) :=
  Function.iterate_succ_apply' (jointStep M₁ M₂) K (jointInitDist M₁ M₂)

/-- `jointStateDist M₁ M₂ K` is a valid probability distribution on `Q₁ × Q₂` for every horizon
`K : ℕ`. -/
theorem isMixedStrategy_jointStateDist (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (K : ℕ) :
    IsMixedStrategy (jointStateDist M₁ M₂ K) := by
  induction K with
  | zero =>
    rw [jointStateDist_zero]
    exact isMixedStrategy_jointInitDist M₁ M₂
  | succ k ih =>
    rw [jointStateDist_succ]
    exact isMixedStrategy_jointStep M₁ M₂ ih

section Marginals

omit [Fintype Q₁] [Fintype Act₁] [Fintype Act₂] in
/-- First marginal state distribution on `Q₁` of a joint distribution `w : Q₁ × Q₂ → ℝ`. -/
def marginal₁ (w : Q₁ × Q₂ → ℝ) : Q₁ → ℝ :=
  fun q₁ ↦ ∑ q₂, w (q₁, q₂)

omit [Fintype Q₂] [Fintype Act₁] [Fintype Act₂] in
/-- Second marginal state distribution on `Q₂` of a joint distribution `w : Q₁ × Q₂ → ℝ`. -/
def marginal₂ (w : Q₁ × Q₂ → ℝ) : Q₂ → ℝ :=
  fun q₂ ↦ ∑ q₁, w (q₁, q₂)

omit [Fintype Act₁] [Fintype Act₂] in
/-- `marginal₁` preserves probability distributions (`IsMixedStrategy`). -/
theorem isMixedStrategy_marginal₁ {w : Q₁ × Q₂ → ℝ} (hw : IsMixedStrategy w) :
    IsMixedStrategy (marginal₁ w) := by
  refine isMixedStrategy_iff.mpr ⟨fun q₁ ↦ Finset.sum_nonneg fun q₂ _ ↦ hw.nonneg (q₁, q₂), ?_⟩
  unfold marginal₁
  rw [← Fintype.sum_prod_type]
  exact hw.sum_eq_one

omit [Fintype Act₁] [Fintype Act₂] in
/-- `marginal₂` preserves probability distributions (`IsMixedStrategy`). -/
theorem isMixedStrategy_marginal₂ {w : Q₁ × Q₂ → ℝ} (hw : IsMixedStrategy w) :
    IsMixedStrategy (marginal₂ w) := by
  refine isMixedStrategy_iff.mpr ⟨fun q₂ ↦ Finset.sum_nonneg fun q₁ _ ↦ hw.nonneg (q₁, q₂), ?_⟩
  unfold marginal₂
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact hw.sum_eq_one

omit [Fintype Q₁] [Fintype Act₁] [Fintype Act₂] in
/-- First marginal of a product distribution `u × v` when `∑ q₂, v q₂ = 1`. -/
theorem marginal₁_prod {u : Q₁ → ℝ} {v : Q₂ → ℝ} (hv : ∑ q₂, v q₂ = 1) :
    marginal₁ (fun q : Q₁ × Q₂ ↦ u q.1 * v q.2) = u := by
  ext q₁
  dsimp [marginal₁]
  rw [← Finset.mul_sum, hv, mul_one]

omit [Fintype Q₂] [Fintype Act₁] [Fintype Act₂] in
/-- Second marginal of a product distribution `u × v` when `∑ q₁, u q₁ = 1`. -/
theorem marginal₂_prod {u : Q₁ → ℝ} {v : Q₂ → ℝ} (hu : ∑ q₁, u q₁ = 1) :
    marginal₂ (fun q : Q₁ × Q₂ ↦ u q.1 * v q.2) = v := by
  ext q₂
  dsimp [marginal₂]
  rw [← Finset.sum_mul, hu, one_mul]

end Marginals

/-- Exact expected stage payoff of player 1 under a joint state distribution `w : Q₁ × Q₂ → ℝ`. -/
def jointStagePayoff₁ (G : BimatrixGame Act₁ Act₂) (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (w : Q₁ × Q₂ → ℝ) : ℝ :=
  ∑ q : Q₁ × Q₂, w q * G.A (M₁.output q.1) (M₂.output q.2)

/-- Exact expected stage payoff of player 2 under a joint state distribution `w : Q₁ × Q₂ → ℝ`. -/
def jointStagePayoff₂ (G : BimatrixGame Act₁ Act₂) (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂)
    (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁) (w : Q₁ × Q₂ → ℝ) : ℝ :=
  ∑ q : Q₁ × Q₂, w q * G.B (M₁.output q.1) (M₂.output q.2)

/-- On a product state distribution `u × v`, `jointStagePayoff₁` coincides with the state-factored
stage payoff `M₁.stagePayoff₁ G u (M₂.emitStrategy v)`. -/
theorem jointStagePayoff₁_prod [DecidableEq Act₂] (G : BimatrixGame Act₁ Act₂)
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂) (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁)
    (u : Q₁ → ℝ) (v : Q₂ → ℝ) :
    jointStagePayoff₁ G M₁ M₂ (fun q ↦ u q.1 * v q.2) =
      M₁.stagePayoff₁ G u (M₂.emitStrategy v) := by
  unfold jointStagePayoff₁ stagePayoff₁ emitStrategy
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  calc
    ∑ q₂, u q₁ * v q₂ * G.A (M₁.output q₁) (M₂.output q₂)
        = u q₁ * ∑ q₂, v q₂ * G.A (M₁.output q₁) (M₂.output q₂) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ ↦ by ring
    _ = u q₁ * ∑ q₂, ∑ b, if M₂.output q₂ = b then G.A (M₁.output q₁) b * v q₂ else 0 := by
          congr 1
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_comm]
    _ = u q₁ * ∑ b, G.A (M₁.output q₁) b * ∑ q₂, (if M₂.output q₂ = b then v q₂ else 0) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₂ _ ↦ by split_ifs <;> simp

/-- On a product state distribution `u × v`, `jointStagePayoff₂` coincides with the state-factored
stage payoff `M₂.stagePayoff₂ G v (M₁.emitStrategy u)`. -/
theorem jointStagePayoff₂_prod [DecidableEq Act₁] (G : BimatrixGame Act₁ Act₂)
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂) (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁)
    (u : Q₁ → ℝ) (v : Q₂ → ℝ) :
    jointStagePayoff₂ G M₁ M₂ (fun q ↦ u q.1 * v q.2) =
      M₂.stagePayoff₂ G v (M₁.emitStrategy u) := by
  unfold jointStagePayoff₂ stagePayoff₂ emitStrategy
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  calc
    ∑ q₁, u q₁ * v q₂ * G.B (M₁.output q₁) (M₂.output q₂)
        = v q₂ * ∑ q₁, u q₁ * G.B (M₁.output q₁) (M₂.output q₂) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q₁ _ ↦ by ring
    _ = v q₂ * ∑ q₁, ∑ a, (if M₁.output q₁ = a then u q₁ else 0) * G.B a (M₂.output q₂) := by
          congr 1
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    _ = v q₂ * ∑ a, (∑ q₁, if M₁.output q₁ = a then u q₁ else 0) * G.B a (M₂.output q₂) := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]

/-- The first marginal of a one-step joint Markov update from a product distribution `u × v` equals
the one-step marginal update `M₁.stepStateDist u (M₂.emitStrategy v)`. -/
theorem marginal₁_jointStep_prod [DecidableEq Act₂]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂) (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁)
    (u : Q₁ → ℝ) (v : Q₂ → ℝ) :
    marginal₁ (jointStep M₁ M₂ (fun q ↦ u q.1 * v q.2)) =
      M₁.stepStateDist u (M₂.emitStrategy v) := by
  ext q₁'
  unfold marginal₁ jointStep jointTransProb stepStateDist emitStrategy
  calc
    ∑ q₂', ∑ q : Q₁ × Q₂,
        u q.1 * v q.2 *
          (M₁.transProb q.1 (M₂.output q.2) q₁' * M₂.transProb q.2 (M₁.output q.1) q₂')
        = ∑ q : Q₁ × Q₂, ∑ q₂',
            (u q.1 * v q.2 * M₁.transProb q.1 (M₂.output q.2) q₁') *
              M₂.transProb q.2 (M₁.output q.1) q₂' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q₂' _ ↦ by ring
    _ = ∑ q : Q₁ × Q₂, u q.1 * v q.2 * M₁.transProb q.1 (M₂.output q.2) q₁' := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.mul_sum, M₂.sum_transProb_eq_one, mul_one]
    _ = ∑ q₁, ∑ q₂, u q₁ * v q₂ * M₁.transProb q₁ (M₂.output q₂) q₁' := Fintype.sum_prod_type _
    _ = ∑ q₁, ∑ q₂, ∑ b,
          u q₁ * (if M₂.output q₂ = b then v q₂ else 0) * M₁.transProb q₁ b q₁' := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
          simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte]
    _ = ∑ q₁, ∑ b,
          u q₁ * (∑ q₂, if M₂.output q₂ = b then v q₂ else 0) * M₁.transProb q₁ b q₁' := by
          refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]

/-- The second marginal of a one-step joint Markov update from a product distribution `u × v` equals
the one-step marginal update `M₂.stepStateDist v (M₁.emitStrategy u)`. -/
theorem marginal₂_jointStep_prod [DecidableEq Act₁]
    (M₁ : StochasticMooreMachine Q₁ Act₁ Act₂) (M₂ : StochasticMooreMachine Q₂ Act₂ Act₁)
    (u : Q₁ → ℝ) (v : Q₂ → ℝ) :
    marginal₂ (jointStep M₁ M₂ (fun q ↦ u q.1 * v q.2)) =
      M₂.stepStateDist v (M₁.emitStrategy u) := by
  ext q₂'
  unfold marginal₂ jointStep jointTransProb stepStateDist emitStrategy
  calc
    ∑ q₁', ∑ q : Q₁ × Q₂,
        u q.1 * v q.2 *
          (M₁.transProb q.1 (M₂.output q.2) q₁' * M₂.transProb q.2 (M₁.output q.1) q₂')
        = ∑ q : Q₁ × Q₂, ∑ q₁',
            (u q.1 * v q.2 * M₂.transProb q.2 (M₁.output q.1) q₂') *
              M₁.transProb q.1 (M₂.output q.2) q₁' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun q₁' _ ↦ by ring
    _ = ∑ q : Q₁ × Q₂, u q.1 * v q.2 * M₂.transProb q.2 (M₁.output q.1) q₂' := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← Finset.mul_sum, M₁.sum_transProb_eq_one, mul_one]
    _ = ∑ q₂, ∑ q₁, u q₁ * v q₂ * M₂.transProb q₂ (M₁.output q₁) q₂' := by
          rw [Fintype.sum_prod_type (f := fun q : Q₁ × Q₂ ↦
            u q.1 * v q.2 * M₂.transProb q.2 (M₁.output q.1) q₂'), Finset.sum_comm]
    _ = ∑ q₂, ∑ q₁, ∑ a,
          v q₂ * (if M₁.output q₁ = a then u q₁ else 0) * M₂.transProb q₂ a q₂' := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun q₁ _ ↦ ?_
          simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, mul_comm (u q₁) (v q₂)]
    _ = ∑ q₂, ∑ a,
          v q₂ * (∑ q₁, if M₁.output q₁ = a then u q₁ else 0) * M₂.transProb q₂ a q₂' := by
          refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]

/-- Stationary reactive machines `stationaryReactive e₁ x hx` and `stationaryReactive e₂ y hy`
maintain the exact product distribution `(q₁, q₂) ↦ x (e₁ q₁) * y (e₂ q₂)` under the true joint
Markov evolution at every horizon `K : ℕ`. -/
theorem jointStateDist_stationary_reactive
    {x : Act₁ → ℝ} {y : Act₂ → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y)
    (e₁ : Q₁ ≃ Act₁) (e₂ : Q₂ ≃ Act₂) (K : ℕ) :
    jointStateDist (stationaryReactive (OppAct := Act₂) e₁ x hx)
      (stationaryReactive (OppAct := Act₁) e₂ y hy) K =
      fun q ↦ x (e₁ q.1) * y (e₂ q.2) := by
  let u₀ : Q₁ → ℝ := fun q ↦ x (e₁ q)
  let v₀ : Q₂ → ℝ := fun q ↦ y (e₂ q)
  have hu₀ : IsMixedStrategy u₀ :=
    isMixedStrategy_iff.mpr ⟨fun q ↦ hx.nonneg (e₁ q), (e₁.sum_comp x).trans hx.sum_eq_one⟩
  have hv₀ : IsMixedStrategy v₀ :=
    isMixedStrategy_iff.mpr ⟨fun q ↦ hy.nonneg (e₂ q), (e₂.sum_comp y).trans hy.sum_eq_one⟩
  set M₁ : StochasticMooreMachine Q₁ Act₁ Act₂ := stationaryReactive e₁ x hx
  set M₂ : StochasticMooreMachine Q₂ Act₂ Act₁ := stationaryReactive e₂ y hy
  have hstep : jointStep M₁ M₂ (fun q ↦ u₀ q.1 * v₀ q.2) = fun q ↦ u₀ q.1 * v₀ q.2 := by
    ext q'
    unfold jointStep jointTransProb
    have htrans : ∀ q : Q₁ × Q₂,
        M₁.transProb q.1 (M₂.output q.2) q'.1 * M₂.transProb q.2 (M₁.output q.1) q'.2 =
          u₀ q'.1 * v₀ q'.2 := fun _ ↦ rfl
    simp_rw [htrans, ← Finset.sum_mul]
    rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, hu₀.sum_eq_one, hv₀.sum_eq_one, mul_one,
      one_mul]
  induction K with
  | zero =>
    rw [jointStateDist_zero]
    rfl
  | succ k ih =>
    rw [jointStateDist_succ, ih, hstep]

/-- If `(x, y)` is a Nash equilibrium of `G : BimatrixGame Act₁ Act₂`, then under the true joint
Markov evolution `jointStateDist M₁ M₂ K`, stationary reactive machines over `Q₁ ≃ Act₁` and
`Q₂ ≃ Act₂` maintain marginals emitting `(x, y)`, realize the Nash equilibrium, and achieve the
equilibrium expected stage payoffs at every horizon `K : ℕ`. -/
theorem isNash_joint_of_reactive [DecidableEq Act₁] [DecidableEq Act₂]
    {G : BimatrixGame Act₁ Act₂} {x : Act₁ → ℝ} {y : Act₂ → ℝ}
    (hNash : G.IsNash x y) (e₁ : Q₁ ≃ Act₁) (e₂ : Q₂ ≃ Act₂) (K : ℕ) :
    let hx := (BimatrixGame.isNash_iff.mp hNash).1.isMixedStrategy
    let hy := (BimatrixGame.isNash_iff.mp hNash).2.isMixedStrategy
    let M₁ := stationaryReactive (OppAct := Act₂) e₁ x hx
    let M₂ := stationaryReactive (OppAct := Act₁) e₂ y hy
    let w := jointStateDist M₁ M₂ K
    M₁.emitStrategy (marginal₁ w) = x ∧ M₂.emitStrategy (marginal₂ w) = y ∧
      G.IsNash (M₁.emitStrategy (marginal₁ w)) (M₂.emitStrategy (marginal₂ w)) ∧
      jointStagePayoff₁ G M₁ M₂ w = G.payoff₁ x y ∧
      jointStagePayoff₂ G M₁ M₂ w = G.payoff₂ x y := by
  intro hx hy M₁ M₂ w
  have hu₀ : ∑ q₁, x (e₁ q₁) = 1 := (e₁.sum_comp x).trans hx.sum_eq_one
  have hv₀ : ∑ q₂, y (e₂ q₂) = 1 := (e₂.sum_comp y).trans hy.sum_eq_one
  have hw : w = fun q ↦ x (e₁ q.1) * y (e₂ q.2) :=
    jointStateDist_stationary_reactive hx hy e₁ e₂ K
  have hm₁ : marginal₁ w = fun q₁ ↦ x (e₁ q₁) := by
    rw [hw]
    exact marginal₁_prod (u := fun q₁ ↦ x (e₁ q₁)) (v := fun q₂ ↦ y (e₂ q₂)) hv₀
  have hm₂ : marginal₂ w = fun q₂ ↦ y (e₂ q₂) := by
    rw [hw]
    exact marginal₂_prod (u := fun q₁ ↦ x (e₁ q₁)) (v := fun q₂ ↦ y (e₂ q₂)) hu₀
  have hx_eq : M₁.emitStrategy (marginal₁ w) = x := by
    rw [hm₁]
    ext a
    rw [M₁.emitStrategy_of_equiv e₁ rfl (fun q ↦ x (e₁ q)) a]
    simp
  have hy_eq : M₂.emitStrategy (marginal₂ w) = y := by
    rw [hm₂]
    ext b
    rw [M₂.emitStrategy_of_equiv e₂ rfl (fun q ↦ y (e₂ q)) b]
    simp
  have hm₁_emit : M₁.emitStrategy (fun q₁ ↦ x (e₁ q₁)) = x := by
    ext a
    rw [M₁.emitStrategy_of_equiv e₁ rfl (fun q ↦ x (e₁ q)) a]
    simp
  have hm₂_emit : M₂.emitStrategy (fun q₂ ↦ y (e₂ q₂)) = y := by
    ext b
    rw [M₂.emitStrategy_of_equiv e₂ rfl (fun q ↦ y (e₂ q)) b]
    simp
  have hp₁ : jointStagePayoff₁ G M₁ M₂ w = G.payoff₁ x y := by
    rw [hw, jointStagePayoff₁_prod (u := fun q₁ ↦ x (e₁ q₁)) (v := fun q₂ ↦ y (e₂ q₂)),
      M₁.stagePayoff₁_eq_payoff₁, hm₁_emit, hm₂_emit]
  have hp₂ : jointStagePayoff₂ G M₁ M₂ w = G.payoff₂ x y := by
    rw [hw, jointStagePayoff₂_prod (u := fun q₁ ↦ x (e₁ q₁)) (v := fun q₂ ↦ y (e₂ q₂)),
      M₂.stagePayoff₂_eq_payoff₂, hm₁_emit, hm₂_emit]
  exact ⟨hx_eq, hy_eq, hx_eq.symm ▸ hy_eq.symm ▸ hNash, hp₁, hp₂⟩

end StochasticMooreMachine

end TwoPlayer

end PaperLib.Optimization.GameTheory
