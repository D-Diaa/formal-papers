/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Two-Player Bayesian Stackelberg Games and Equilibrium Values

This module develops the mathematical model of finite two-player Bayesian Stackelberg games,
behavioral and correlated leader commitments, follower best-response sets, optimistic (strong) and
pessimistic (weak) Stackelberg values, behavioral–correlated equivalence, trivial-action base cases,
and tie-breaking separation under standard Lean axioms.

## Main definitions

* `PaperLib.GameTheory.BayesianGame`: finite two-player Bayesian game over a linearly ordered
  field `K` with joint prior `prior` and payoffs `leaderPayoff`, `followerPayoff`.
* `PaperLib.GameTheory.BayesianGame.IsUnitBounded`: payoff normalization in `[0, 1]`.
* `PaperLib.GameTheory.BayesianGame.HasOneSidedFollowerTypes`: one-sided incomplete information
  (`Fintype.card ΘA = 1`).
* `PaperLib.GameTheory.BayesianGame.toReal`: embedding of a rational Bayesian game into `ℝ`.
* `PaperLib.GameTheory.BehavioralPolicy`, `PaperLib.GameTheory.CorrelatedPolicy`: behavioral and
  correlated leader commitment spaces on `Convexity.StdSimplex`.
* `PaperLib.GameTheory.condLeaderPayoff`, `PaperLib.GameTheory.interimFollowerPayoff`,
  `PaperLib.GameTheory.followerBestResponses`, `PaperLib.GameTheory.followerBestResponseRules`,
  `PaperLib.GameTheory.expectedLeaderPayoff`: prior-weighted interim payoffs and best-response sets.
* `PaperLib.GameTheory.StackelbergTieBreak`, `PaperLib.GameTheory.optStackelbergValue`,
  `PaperLib.GameTheory.pessStackelbergValue`, `PaperLib.GameTheory.stackelbergValue`: optimistic and
  pessimistic Stackelberg values.
* `PaperLib.GameTheory.corrCondLeaderPayoff`, `PaperLib.GameTheory.corrInterimFollowerPayoff`,
  `PaperLib.GameTheory.corrOptStackelbergValue`, `PaperLib.GameTheory.corrPessStackelbergValue`:
  correlated Stackelberg payoffs and values.

## Main results

* `PaperLib.GameTheory.followerBestResponses_nonempty`,
  `PaperLib.GameTheory.sSup_expectedLeaderPayoff_eq_sum_sup'`,
  `PaperLib.GameTheory.sInf_expectedLeaderPayoff_eq_sum_inf'`: nonemptiness and typewise
  decomposition of inner Stackelberg best-response optimization.
* `PaperLib.GameTheory.pessStackelbergValue_le_optStackelbergValue`,
  `PaperLib.GameTheory.zero_le_pessStackelbergValue_of_isUnitBounded`,
  `PaperLib.GameTheory.optStackelbergValue_le_one_of_isUnitBounded`: ordering and `[0, 1]` bounds.
* `PaperLib.GameTheory.corrOptStackelbergValue_eq_optStackelbergValue`,
  `PaperLib.GameTheory.corrPessStackelbergValue_eq_pessStackelbergValue`: behavioral–correlated
  Stackelberg value equivalence.
* `PaperLib.GameTheory.stackelbergValue_eq_of_card_followerActions_eq_one`,
  `PaperLib.GameTheory.stackelbergValue_eq_of_card_leaderActions_eq_one`: single-action base cases.
* `PaperLib.GameTheory.tieBreakSeparationGame`,
  `PaperLib.GameTheory.tieBreakSeparationGame_values`: unit-bounded one-sided separation witness
  with `0 = V_pess < V_opt = 1`.

## References

* [Y. Mansour, M. Mohri, J. Schneider, and B. Sivan, *Strategizing against learners in Bayesian
  games*, Proceedings of Thirty Fifth Conference on Learning Theory (COLT 2022), PMLR 178,
  5221–5252][MansourMohriSchneiderSivan2022]
* [V. Conitzer and T. Sandholm, *Computing the optimal strategy to commit to*, Proceedings of the
  7th ACM Conference on Electronic Commerce (EC 2006), 82–90,
  doi:10.1145/1134707.1134717][ConitzerSandholm2006]
-/

public section

namespace PaperLib.GameTheory

open scoped BigOperators

section BayesianGameDef

/-- A **finite two-player Bayesian game** over a linearly ordered field `K`, with leader type set
`ΘA`, follower type set `ΘB`, leader action set `A`, follower action set `B`, joint prior
distribution `prior`, and payoff functions `leaderPayoff` and `followerPayoff`. -/
@[ext]
structure BayesianGame (K : Type*) (ΘA ΘB A B : Type*)
    [Fintype ΘA] [Fintype ΘB] [Field K] [LinearOrder K] where
  /-- Joint prior probability `p(θ_A, θ_B)` over type profiles. -/
  prior : ΘA → ΘB → K
  /-- Leader (optimizer) payoff function `u_A(θ_A, θ_B, a, b)`. -/
  leaderPayoff : ΘA → ΘB → A → B → K
  /-- Follower payoff function `u_B(θ_A, θ_B, a, b)`. -/
  followerPayoff : ΘA → ΘB → A → B → K
  /-- Nonnegativity of the joint prior. -/
  prior_nonneg : ∀ θA θB, 0 ≤ prior θA θB
  /-- Total prior probability equals `1`. -/
  sum_prior_eq_one : ∑ θA : ΘA, ∑ θB : ΘB, prior θA θB = 1

namespace BayesianGame

variable {K : Type*} {ΘA ΘB A B : Type*} [Fintype ΘA] [Fintype ΘB]

/-- A Bayesian game is **unit-bounded** if all payoffs for both players lie in `[0, 1]`. -/
@[expose]
def IsUnitBounded [Field K] [LinearOrder K] (G : BayesianGame K ΘA ΘB A B) : Prop :=
  (∀ θA θB a b, 0 ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ 1) ∧
    (∀ θA θB a b, 0 ≤ G.followerPayoff θA θB a b ∧ G.followerPayoff θA θB a b ≤ 1)

/-- Characterization of unit-boundedness. -/
theorem isUnitBounded_iff [Field K] [LinearOrder K] (G : BayesianGame K ΘA ΘB A B) :
    G.IsUnitBounded ↔
      (∀ θA θB a b, 0 ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ 1) ∧
        (∀ θA θB a b, 0 ≤ G.followerPayoff θA θB a b ∧ G.followerPayoff θA θB a b ≤ 1) := by rfl

/-- A Bayesian game has **one-sided follower types** when the leader has a single type
(`Fintype.card ΘA = 1`). -/
@[expose]
def HasOneSidedFollowerTypes [Field K] [LinearOrder K] (_G : BayesianGame K ΘA ΘB A B) : Prop :=
  Fintype.card ΘA = 1

/-- Characterization of one-sided follower types. -/
theorem hasOneSidedFollowerTypes_iff [Field K] [LinearOrder K]
    (G : BayesianGame K ΘA ΘB A B) :
    G.HasOneSidedFollowerTypes ↔ Fintype.card ΘA = 1 := by rfl

/-- Canonical embedding of a rational Bayesian game into `ℝ` via `Rat.cast`. -/
@[expose]
def toReal (G : BayesianGame ℚ ΘA ΘB A B) : BayesianGame ℝ ΘA ΘB A B where
  prior θA θB := (G.prior θA θB : ℝ)
  leaderPayoff θA θB a b := (G.leaderPayoff θA θB a b : ℝ)
  followerPayoff θA θB a b := (G.followerPayoff θA θB a b : ℝ)
  prior_nonneg θA θB := Rat.cast_nonneg.mpr (G.prior_nonneg θA θB)
  sum_prior_eq_one := by
    have h := congrArg (Rat.cast (K := ℝ)) G.sum_prior_eq_one
    simpa only [Rat.cast_sum, Rat.cast_one] using h

@[simp]
theorem toReal_prior (G : BayesianGame ℚ ΘA ΘB A B) (θA : ΘA) (θB : ΘB) :
    G.toReal.prior θA θB = (G.prior θA θB : ℝ) := rfl

@[simp]
theorem toReal_leaderPayoff (G : BayesianGame ℚ ΘA ΘB A B) (θA : ΘA) (θB : ΘB) (a : A) (b : B) :
    G.toReal.leaderPayoff θA θB a b = (G.leaderPayoff θA θB a b : ℝ) := rfl

@[simp]
theorem toReal_followerPayoff (G : BayesianGame ℚ ΘA ΘB A B) (θA : ΘA) (θB : ΘB) (a : A)
    (b : B) : G.toReal.followerPayoff θA θB a b = (G.followerPayoff θA θB a b : ℝ) := rfl

/-- Rational unit-boundedness is preserved by `toReal`. -/
theorem IsUnitBounded.toReal {G : BayesianGame ℚ ΘA ΘB A B} (h : G.IsUnitBounded) :
    G.toReal.IsUnitBounded := by
  refine ⟨fun θA θB a b ↦ ?_, fun θA θB a b ↦ ?_⟩
  · have ⟨h0, h1⟩ := h.1 θA θB a b
    exact ⟨Rat.cast_nonneg.mpr h0, by simpa using Rat.cast_le.mpr h1⟩
  · have ⟨h0, h1⟩ := h.2 θA θB a b
    exact ⟨Rat.cast_nonneg.mpr h0, by simpa using Rat.cast_le.mpr h1⟩

/-- One-sidedness is preserved by `toReal`. -/
theorem HasOneSidedFollowerTypes.toReal {G : BayesianGame ℚ ΘA ΘB A B}
    (h : G.HasOneSidedFollowerTypes) : G.toReal.HasOneSidedFollowerTypes :=
  h

end BayesianGame

end BayesianGameDef

section PoliciesAndValues

variable {ΘA ΘB A B : Type*}

/-- A **behavioral leader policy** assigns a mixed strategy in `Convexity.StdSimplex ℝ A` to each
leader type `θ_A : ΘA`. -/
abbrev BehavioralPolicy (ΘA A : Type*) := ΘA → Convexity.StdSimplex ℝ A

/-- A **correlated leader policy** is a probability distribution in
`Convexity.StdSimplex ℝ (ΘA → A)` over deterministic leader policies `ΘA → A`. -/
abbrev CorrelatedPolicy (ΘA A : Type*) := Convexity.StdSimplex ℝ (ΘA → A)

/-- Tie-breaking rule for Stackelberg follower best responses: `optimistic` (strong Stackelberg,
leader-favorable tie-breaking) or `pessimistic` (weak Stackelberg, leader-adversarial
tie-breaking). -/
inductive StackelbergTieBreak : Type
  | optimistic
  | pessimistic
  deriving DecidableEq

/-- Construct a simplex point on a finite type from nonnegative weights summing to `1`. -/
private noncomputable def simplexOfFun {S : Type*} [Fintype S] (x : S → ℝ)
    (hnn : ∀ s, 0 ≤ x s) (hsum : ∑ s, x s = 1) : Convexity.StdSimplex ℝ S where
  weights := Finsupp.equivFunOnFinite.symm x
  nonneg s := by simpa using hnn s
  total := by simpa [Finsupp.sum_fintype] using hsum

@[simp]
private theorem simplexOfFun_weights {S : Type*} [Fintype S] (x : S → ℝ)
    (hnn : ∀ s, 0 ≤ x s) (hsum : ∑ s, x s = 1) (s : S) :
    (simplexOfFun x hnn hsum).weights s = x s := rfl

section Behavioral

variable [Fintype ΘA] [Fintype ΘB] [Fintype A]

/-- Prior-weighted interim payoff `U_A^cond(θ_B, π, b)` to the leader given follower type `θ_B`,
behavioral policy `π`, and follower action `b`. -/
noncomputable def condLeaderPayoff (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) (b : B) : ℝ :=
  ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a b

/-- Unfolding equation for `condLeaderPayoff`. -/
theorem condLeaderPayoff_eq (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) (b : B) :
    condLeaderPayoff G θB π b =
      ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a b := by rfl

/-- Prior-weighted interim payoff `U_B(θ_B, π, b)` to follower type `θ_B` given behavioral policy
`π` and follower action `b`. -/
noncomputable def interimFollowerPayoff (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) (b : B) : ℝ :=
  ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (π θA).weights a * G.followerPayoff θA θB a b

/-- Unfolding equation for `interimFollowerPayoff`. -/
theorem interimFollowerPayoff_eq (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) (b : B) :
    interimFollowerPayoff G θB π b =
      ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (π θA).weights a * G.followerPayoff θA θB a b := by rfl

/-- Follower best-response set `BR_B(θ_B, π)` of type `θ_B` against behavioral policy `π`. -/
def followerBestResponses (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) : Set B :=
  {b : B | ∀ b' : B, interimFollowerPayoff G θB π b' ≤ interimFollowerPayoff G θB π b}

/-- Characterization of membership in `followerBestResponses`. -/
theorem mem_followerBestResponses_iff (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (π : BehavioralPolicy ΘA A) (b : B) :
    b ∈ followerBestResponses G θB π ↔
      ∀ b' : B, interimFollowerPayoff G θB π b' ≤ interimFollowerPayoff G θB π b := by rfl

/-- Set `BR_B^all(π)` of follower best-response rules `β : ΘB → B` against behavioral policy `π`. -/
def followerBestResponseRules (G : BayesianGame ℝ ΘA ΘB A B) (π : BehavioralPolicy ΘA A) :
    Set (ΘB → B) :=
  {β : ΘB → B | ∀ θB : ΘB, β θB ∈ followerBestResponses G θB π}

/-- Characterization of membership in `followerBestResponseRules`. -/
theorem mem_followerBestResponseRules_iff (G : BayesianGame ℝ ΘA ΘB A B)
    (π : BehavioralPolicy ΘA A) (β : ΘB → B) :
    β ∈ followerBestResponseRules G π ↔
      ∀ θB : ΘB, β θB ∈ followerBestResponses G θB π := by rfl

/-- Expected payoff `U_A(π, β)` to the leader under behavioral policy `π` and follower response
rule `β : ΘB → B`. -/
noncomputable def expectedLeaderPayoff (G : BayesianGame ℝ ΘA ΘB A B)
    (π : BehavioralPolicy ΘA A) (β : ΘB → B) : ℝ :=
  ∑ θB : ΘB, condLeaderPayoff G θB π (β θB)

/-- Unfolding equation for `expectedLeaderPayoff`. -/
theorem expectedLeaderPayoff_eq (G : BayesianGame ℝ ΘA ΘB A B)
    (π : BehavioralPolicy ΘA A) (β : ΘB → B) :
    expectedLeaderPayoff G π β = ∑ θB : ΘB, condLeaderPayoff G θB π (β θB) := by rfl

/-- **Optimistic (strong) Stackelberg value** `V_Stack^opt(G)` for the optimizer in `G`. -/
noncomputable def optStackelbergValue (G : BayesianGame ℝ ΘA ΘB A B) : ℝ :=
  ⨆ π : BehavioralPolicy ΘA A, sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)

/-- **Pessimistic (weak) Stackelberg value** `V_Stack^pess(G)` for the optimizer in `G`. -/
noncomputable def pessStackelbergValue (G : BayesianGame ℝ ΘA ΘB A B) : ℝ :=
  ⨆ π : BehavioralPolicy ΘA A, sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)

/-- Stackelberg value parameterized by tie-breaking mode `mode : StackelbergTieBreak`. -/
@[expose]
noncomputable def stackelbergValue (mode : StackelbergTieBreak)
    (G : BayesianGame ℝ ΘA ΘB A B) : ℝ :=
  match mode with
  | .optimistic => optStackelbergValue G
  | .pessimistic => pessStackelbergValue G

@[simp]
theorem stackelbergValue_optimistic (G : BayesianGame ℝ ΘA ΘB A B) :
    stackelbergValue .optimistic G = optStackelbergValue G := rfl

@[simp]
theorem stackelbergValue_pessimistic (G : BayesianGame ℝ ΘA ΘB A B) :
    stackelbergValue .pessimistic G = pessStackelbergValue G := rfl

end Behavioral

section Correlated

variable [Fintype ΘA] [Fintype ΘB] [Fintype (ΘA → A)]

/-- Correlated prior-weighted interim leader payoff `U_A^corr(θ_B, μ, b)`. -/
noncomputable def corrCondLeaderPayoff (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (μ : CorrelatedPolicy ΘA A) (b : B) : ℝ :=
  ∑ f : ΘA → A, μ.weights f * ∑ θA : ΘA, G.prior θA θB * G.leaderPayoff θA θB (f θA) b

/-- Correlated prior-weighted interim follower payoff `U_B^corr(θ_B, μ, b)`. -/
noncomputable def corrInterimFollowerPayoff (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (μ : CorrelatedPolicy ΘA A) (b : B) : ℝ :=
  ∑ f : ΘA → A, μ.weights f * ∑ θA : ΘA, G.prior θA θB * G.followerPayoff θA θB (f θA) b

/-- Correlated follower best-response set `BR_B^corr(θ_B, μ)`. -/
def corrFollowerBestResponses (G : BayesianGame ℝ ΘA ΘB A B) (θB : ΘB)
    (μ : CorrelatedPolicy ΘA A) : Set B :=
  {b : B | ∀ b' : B, corrInterimFollowerPayoff G θB μ b' ≤ corrInterimFollowerPayoff G θB μ b}

/-- Correlated follower best-response rule set `BR_B^{corr,all}(μ)`. -/
def corrFollowerBestResponseRules (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) :
    Set (ΘB → B) :=
  {β : ΘB → B | ∀ θB : ΘB, β θB ∈ corrFollowerBestResponses G θB μ}

/-- Correlated expected leader payoff `U_A^corr(μ, β)`. -/
noncomputable def corrExpectedLeaderPayoff (G : BayesianGame ℝ ΘA ΘB A B)
    (μ : CorrelatedPolicy ΘA A) (β : ΘB → B) : ℝ :=
  ∑ θB : ΘB, corrCondLeaderPayoff G θB μ (β θB)

/-- Correlated optimistic Stackelberg value `V_Stack^{opt,corr}(G)`. -/
noncomputable def corrOptStackelbergValue (G : BayesianGame ℝ ΘA ΘB A B) : ℝ :=
  ⨆ μ : CorrelatedPolicy ΘA A,
    sSup ((corrExpectedLeaderPayoff G μ) '' corrFollowerBestResponseRules G μ)

/-- Correlated pessimistic Stackelberg value `V_Stack^{pess,corr}(G)`. -/
noncomputable def corrPessStackelbergValue (G : BayesianGame ℝ ΘA ΘB A B) : ℝ :=
  ⨆ μ : CorrelatedPolicy ΘA A,
    sInf ((corrExpectedLeaderPayoff G μ) '' corrFollowerBestResponseRules G μ)

end Correlated

private theorem exists_leaderPayoff_bounds [Fintype ΘA] [Fintype ΘB] [Finite A] [Finite B]
    [Nonempty ΘA] [Nonempty ΘB] [Nonempty A] [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B) :
    ∃ m M : ℝ, ∀ θA θB a b, m ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ M := by
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  refine ⟨Finset.univ.inf' Finset.univ_nonempty (fun q : ΘA × ΘB × A × B ↦
      G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2),
    Finset.univ.sup' Finset.univ_nonempty (fun q : ΘA × ΘB × A × B ↦
      G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2), fun θA θB a b ↦ ?_⟩
  exact ⟨Finset.inf'_le (fun q : ΘA × ΘB × A × B ↦ G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (θA, θB, a, b)),
    Finset.le_sup' (fun q : ΘA × ΘB × A × B ↦ G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (θA, θB, a, b))⟩

section BasicProperties

variable [Fintype ΘA] [Fintype ΘB] [Fintype A]

/-- For every behavioral policy `π` and follower type `θ_B`, `followerBestResponses G θB π` is
nonempty when `B` is finite and nonempty. -/
theorem followerBestResponses_nonempty [Finite B] [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B)
    (θB : ΘB) (π : BehavioralPolicy ΘA A) : (followerBestResponses G θB π).Nonempty := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨b, _, hb⟩ := Finset.exists_max_image Finset.univ (interimFollowerPayoff G θB π)
    Finset.univ_nonempty
  exact ⟨b, fun b' ↦ hb b' (Finset.mem_univ b')⟩

/-- For every behavioral policy `π`, `followerBestResponseRules G π` is nonempty when `B` is
finite and nonempty. -/
theorem followerBestResponseRules_nonempty [Finite B] [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B)
    (π : BehavioralPolicy ΘA A) : (followerBestResponseRules G π).Nonempty := by
  choose β hβ using fun θB ↦ followerBestResponses_nonempty G θB π
  exact ⟨β, hβ⟩

/-- Typewise decomposition of the optimistic inner supremum:
`⨆_{β ∈ BR_B^all(π)} U_A(π, β) = ∑ θ_B, max_{b ∈ BR_B(θ_B, π)} U_A^cond(θ_B, π, b)`. -/
theorem sSup_expectedLeaderPayoff_eq_sum_sup' [Fintype B] [Nonempty B]
    (G : BayesianGame ℝ ΘA ΘB A B) (π : BehavioralPolicy ΘA A)
    [∀ θB, DecidablePred (· ∈ followerBestResponses G θB π)] :
    sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
      ∑ θB : ΘB,
        (Finset.univ.filter (· ∈ followerBestResponses G θB π)).sup'
          (by
            obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
          (condLeaderPayoff G θB π) := by
  have hne : ∀ θB : ΘB,
      (Finset.univ.filter (· ∈ followerBestResponses G θB π)).Nonempty := fun θB ↦ by
    obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let M : ΘB → ℝ := fun θB ↦
    (Finset.univ.filter (· ∈ followerBestResponses G θB π)).sup' (hne θB) (condLeaderPayoff G θB π)
  have hmem_upper : ∀ θB, ∃ b ∈ followerBestResponses G θB π, condLeaderPayoff G θB π b = M θB := by
    intro θB
    obtain ⟨b, hbmem, hbeq⟩ :=
      Finset.exists_mem_eq_sup' (hne θB) (condLeaderPayoff G θB π)
    exact ⟨b, (Finset.mem_filter.mp hbmem).2, hbeq.symm⟩
  choose βopt hβopt_mem hβopt_eq using hmem_upper
  have h_att : ∑ θB, M θB ∈ (expectedLeaderPayoff G π) '' followerBestResponseRules G π := by
    refine ⟨βopt, hβopt_mem, ?_⟩
    simp only [expectedLeaderPayoff, hβopt_eq]
  have h_le : ∀ x ∈ (expectedLeaderPayoff G π) '' followerBestResponseRules G π,
      x ≤ ∑ θB, M θB := by
    rintro x ⟨β, hβ, rfl⟩
    refine Finset.sum_le_sum fun θB _ ↦ ?_
    exact Finset.le_sup' (condLeaderPayoff G θB π)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (β θB), hβ θB⟩)
  exact le_antisymm (csSup_le ⟨_, h_att⟩ h_le)
    (le_csSup ⟨∑ θB, M θB, h_le⟩ h_att)

/-- Typewise decomposition of the pessimistic inner infimum:
`⨅_{β ∈ BR_B^all(π)} U_A(π, β) = ∑ θ_B, min_{b ∈ BR_B(θ_B, π)} U_A^cond(θ_B, π, b)`. -/
theorem sInf_expectedLeaderPayoff_eq_sum_inf' [Fintype B] [Nonempty B]
    (G : BayesianGame ℝ ΘA ΘB A B) (π : BehavioralPolicy ΘA A)
    [∀ θB, DecidablePred (· ∈ followerBestResponses G θB π)] :
    sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
      ∑ θB : ΘB,
        (Finset.univ.filter (· ∈ followerBestResponses G θB π)).inf'
          (by
            obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
          (condLeaderPayoff G θB π) := by
  have hne : ∀ θB : ΘB,
      (Finset.univ.filter (· ∈ followerBestResponses G θB π)).Nonempty := fun θB ↦ by
    obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩
  let m : ΘB → ℝ := fun θB ↦
    (Finset.univ.filter (· ∈ followerBestResponses G θB π)).inf' (hne θB) (condLeaderPayoff G θB π)
  have hmem_lower : ∀ θB, ∃ b ∈ followerBestResponses G θB π, condLeaderPayoff G θB π b = m θB := by
    intro θB
    obtain ⟨b, hbmem, hbeq⟩ :=
      Finset.exists_mem_eq_inf' (hne θB) (condLeaderPayoff G θB π)
    exact ⟨b, (Finset.mem_filter.mp hbmem).2, hbeq.symm⟩
  choose βmin hβmin_mem hβmin_eq using hmem_lower
  have h_att : ∑ θB, m θB ∈ (expectedLeaderPayoff G π) '' followerBestResponseRules G π := by
    refine ⟨βmin, hβmin_mem, ?_⟩
    simp only [expectedLeaderPayoff, hβmin_eq]
  have h_ge : ∀ x ∈ (expectedLeaderPayoff G π) '' followerBestResponseRules G π,
      ∑ θB, m θB ≤ x := by
    rintro x ⟨β, hβ, rfl⟩
    refine Finset.sum_le_sum fun θB _ ↦ ?_
    exact Finset.inf'_le (condLeaderPayoff G θB π)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (β θB), hβ θB⟩)
  exact le_antisymm (csInf_le ⟨∑ θB, m θB, h_ge⟩ h_att)
    (le_csInf ⟨_, h_att⟩ h_ge)

private theorem expectedLeaderPayoff_bounds_of_forall (G : BayesianGame ℝ ΘA ΘB A B)
    {m M : ℝ} (hle : ∀ θA θB a b, m ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ M)
    (π : BehavioralPolicy ΘA A) (β : ΘB → B) :
    m ≤ expectedLeaderPayoff G π β ∧ expectedLeaderPayoff G π β ≤ M := by
  have h_inner_lo : ∀ θA θB,
      m ≤ ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB) := fun θA θB ↦ by
    calc
      m = ∑ a : A, (π θA).weights a * m := by
          rw [← Finset.sum_mul, (π θA).total_of_fintype, one_mul]
      _ ≤ ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB) := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hle θA θB a (β θB)).1 ((π θA).weights_nonneg a)
  have h_inner_hi : ∀ θA θB,
      ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB) ≤ M := fun θA θB ↦ by
    calc
      ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB)
        ≤ ∑ a : A, (π θA).weights a * M := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (hle θA θB a (β θB)).2 ((π θA).weights_nonneg a)
      _ = M := by rw [← Finset.sum_mul, (π θA).total_of_fintype, one_mul]
  have hlo : m ≤ expectedLeaderPayoff G π β := by
    calc
      m = ∑ θA : ΘA, ∑ θB : ΘB, G.prior θA θB * m := by
          simp only [← Finset.sum_mul, G.sum_prior_eq_one, one_mul]
      _ ≤ ∑ θA : ΘA, ∑ θB : ΘB,
            G.prior θA θB * ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB) := by
          refine Finset.sum_le_sum fun θA _ ↦ Finset.sum_le_sum fun θB _ ↦
            mul_le_mul_of_nonneg_left (h_inner_lo θA θB) (G.prior_nonneg θA θB)
      _ = expectedLeaderPayoff G π β := by
          rw [Finset.sum_comm]; rfl
  have hhi : expectedLeaderPayoff G π β ≤ M := by
    calc
      expectedLeaderPayoff G π β
        = ∑ θA : ΘA, ∑ θB : ΘB,
            G.prior θA θB * ∑ a : A, (π θA).weights a * G.leaderPayoff θA θB a (β θB) := by
          rw [Finset.sum_comm]; rfl
      _ ≤ ∑ θA : ΘA, ∑ θB : ΘB, G.prior θA θB * M := by
          refine Finset.sum_le_sum fun θA _ ↦ Finset.sum_le_sum fun θB _ ↦
            mul_le_mul_of_nonneg_left (h_inner_hi θA θB) (G.prior_nonneg θA θB)
      _ = M := by simp only [← Finset.sum_mul, G.sum_prior_eq_one, one_mul]
  exact ⟨hlo, hhi⟩

/-- Global minimum-to-maximum payoff bounds for `expectedLeaderPayoff`. -/
theorem expectedLeaderPayoff_bounds [Fintype B] [Nonempty ΘA] [Nonempty ΘB] [Nonempty A]
    [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B) (π : BehavioralPolicy ΘA A) (β : ΘB → B) :
    (Finset.univ.inf' Finset.univ_nonempty fun q : ΘA × ΘB × A × B ↦
        G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2) ≤ expectedLeaderPayoff G π β ∧
      expectedLeaderPayoff G π β ≤
        (Finset.univ.sup' Finset.univ_nonempty fun q : ΘA × ΘB × A × B ↦
          G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  refine expectedLeaderPayoff_bounds_of_forall G (fun θA θB a b ↦ ⟨?_, ?_⟩) π β
  · exact Finset.inf'_le (fun q : ΘA × ΘB × A × B ↦ G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (θA, θB, a, b))
  · exact Finset.le_sup' (fun q : ΘA × ΘB × A × B ↦ G.leaderPayoff q.1 q.2.1 q.2.2.1 q.2.2.2)
      (Finset.mem_univ (θA, θB, a, b))

/-- Helper: every behavioral policy `π` yields inner infimum `≤` inner supremum and both are
bounded by any uniform bounds `[m, M]` on `G.leaderPayoff`. -/
private theorem inner_stackelberg_bounds [Finite B] [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B)
    {m M : ℝ} (hle : ∀ θA θB a b, m ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ M)
    (π : BehavioralPolicy ΘA A) :
    m ≤ sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) ∧
      sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) ≤
        sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) ∧
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) ≤ M := by
  obtain ⟨β₀, hβ₀⟩ := followerBestResponseRules_nonempty G π
  have hne : ((expectedLeaderPayoff G π) '' followerBestResponseRules G π).Nonempty :=
    ⟨expectedLeaderPayoff G π β₀, β₀, hβ₀, rfl⟩
  have hbdd_lo : BddBelow ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) :=
    ⟨m, by rintro _ ⟨β, _, rfl⟩; exact (expectedLeaderPayoff_bounds_of_forall G hle π β).1⟩
  have hbdd_hi : BddAbove ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) :=
    ⟨M, by rintro _ ⟨β, _, rfl⟩; exact (expectedLeaderPayoff_bounds_of_forall G hle π β).2⟩
  refine ⟨le_csInf hne (by
      rintro _ ⟨β, _, rfl⟩
      exact (expectedLeaderPayoff_bounds_of_forall G hle π β).1),
    ?_, csSup_le hne (by
      rintro _ ⟨β, _, rfl⟩
      exact (expectedLeaderPayoff_bounds_of_forall G hle π β).2)⟩
  calc
    sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)
      ≤ expectedLeaderPayoff G π β₀ := csInf_le hbdd_lo ⟨β₀, hβ₀, rfl⟩
    _ ≤ sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) :=
      le_csSup hbdd_hi ⟨β₀, hβ₀, rfl⟩

/-- Pessimistic Stackelberg value is always at most optimistic Stackelberg value. -/
theorem pessStackelbergValue_le_optStackelbergValue [Finite B] [Nonempty ΘA] [Nonempty ΘB]
    [Nonempty A] [Nonempty B] (G : BayesianGame ℝ ΘA ΘB A B) :
    pessStackelbergValue G ≤ optStackelbergValue G := by
  obtain ⟨m, M, hle⟩ := exists_leaderPayoff_bounds G
  have hbdd : BddAbove (Set.range fun π : BehavioralPolicy ΘA A ↦
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)) :=
    ⟨M, by rintro _ ⟨π, rfl⟩; exact (inner_stackelberg_bounds G hle π).2.2⟩
  refine ciSup_le fun π ↦ (inner_stackelberg_bounds G hle π).2.1.trans (le_ciSup hbdd π)

/-- Lower bound for `pessStackelbergValue G` from an explicit leader policy `π` whose payoff under
every follower best-response rule `β ∈ followerBestResponseRules G π` is at least `c`. -/
theorem le_pessStackelbergValue_of_forall [Finite B] [Nonempty ΘA] [Nonempty ΘB]
    [Nonempty A] [Nonempty B] {G : BayesianGame ℝ ΘA ΘB A B} {c : ℝ}
    (π : BehavioralPolicy ΘA A)
    (hπ : ∀ β ∈ followerBestResponseRules G π, c ≤ expectedLeaderPayoff G π β) :
    c ≤ pessStackelbergValue G := by
  obtain ⟨m, M, hle⟩ := exists_leaderPayoff_bounds G
  have hbdd : BddAbove (Set.range fun π' : BehavioralPolicy ΘA A ↦
      sInf ((expectedLeaderPayoff G π') '' followerBestResponseRules G π')) :=
    ⟨M, by
      rintro _ ⟨π', rfl⟩
      exact (inner_stackelberg_bounds G hle π').2.1.trans (inner_stackelberg_bounds G hle π').2.2⟩
  have hinner : c ≤ sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) := by
    refine le_csInf ?_ ?_
    · obtain ⟨β₀, hβ₀⟩ := followerBestResponseRules_nonempty G π
      exact ⟨expectedLeaderPayoff G π β₀, β₀, hβ₀, rfl⟩
    · rintro _ ⟨β, hβ, rfl⟩
      exact hπ β hβ
  exact hinner.trans (le_ciSup hbdd π)

/-- Upper bound for `optStackelbergValue G` from a uniform bound on the optimistic inner supremum
over all behavioral leader policies. -/
theorem optStackelbergValue_le_of_forall [Nonempty A] {G : BayesianGame ℝ ΘA ΘB A B} {c : ℝ}
    (hc : ∀ π : BehavioralPolicy ΘA A,
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) ≤ c) :
    optStackelbergValue G ≤ c := by
  have : Nonempty (BehavioralPolicy ΘA A) :=
    ⟨fun _ ↦ Convexity.StdSimplex.single (Classical.arbitrary A)⟩
  exact ciSup_le hc

/-- For a unit-bounded game, `0 ≤ pessStackelbergValue G`. -/
theorem zero_le_pessStackelbergValue_of_isUnitBounded [Finite B] [Nonempty A] [Nonempty B]
    {G : BayesianGame ℝ ΘA ΘB A B} (hunit : G.IsUnitBounded) :
    0 ≤ pessStackelbergValue G := by
  let π₀ : BehavioralPolicy ΘA A := fun _ ↦ Convexity.StdSimplex.single (Classical.arbitrary A)
  have hle : ∀ θA θB a b, (0 : ℝ) ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ 1 :=
    hunit.1
  have hbdd : BddAbove (Set.range fun π : BehavioralPolicy ΘA A ↦
      sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)) :=
    ⟨1, by
      rintro _ ⟨π, rfl⟩
      exact (inner_stackelberg_bounds G hle π).2.1.trans (inner_stackelberg_bounds G hle π).2.2⟩
  exact (inner_stackelberg_bounds G hle π₀).1.trans (le_ciSup hbdd π₀)

/-- For a unit-bounded game, `optStackelbergValue G ≤ 1`. -/
theorem optStackelbergValue_le_one_of_isUnitBounded [Finite B] [Nonempty A] [Nonempty B]
    {G : BayesianGame ℝ ΘA ΘB A B} (hunit : G.IsUnitBounded) :
    optStackelbergValue G ≤ 1 := by
  have hle : ∀ θA θB a b, (0 : ℝ) ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ 1 :=
    hunit.1
  exact ciSup_le fun π ↦ (inner_stackelberg_bounds G hle π).2.2

/-- Unit-bounded Stackelberg values lie in `[0, 1]` for both tie-breaking modes. -/
theorem stackelbergValue_mem_Icc_of_isUnitBounded [Finite B] [Nonempty ΘA] [Nonempty ΘB]
    [Nonempty A] [Nonempty B] {G : BayesianGame ℝ ΘA ΘB A B} (hunit : G.IsUnitBounded)
    (mode : StackelbergTieBreak) :
    0 ≤ stackelbergValue mode G ∧ stackelbergValue mode G ≤ 1 := by
  cases mode with
  | optimistic =>
    exact ⟨(zero_le_pessStackelbergValue_of_isUnitBounded hunit).trans
      (pessStackelbergValue_le_optStackelbergValue G),
      optStackelbergValue_le_one_of_isUnitBounded hunit⟩
  | pessimistic =>
    exact ⟨zero_le_pessStackelbergValue_of_isUnitBounded hunit,
      (pessStackelbergValue_le_optStackelbergValue G).trans
        (optStackelbergValue_le_one_of_isUnitBounded hunit)⟩

end BasicProperties

section CorrelatedEquivalence

/-- Marginal behavioral policy `π_μ(θ_A)(a) := ∑_{f : f(θ_A) = a} μ(f)` associated with a
correlated leader policy `μ`. -/
noncomputable def marginalPolicy [DecidableEq A] [Finite A] [Fintype (ΘA → A)]
    (μ : CorrelatedPolicy ΘA A) : BehavioralPolicy ΘA A := fun θA ↦
  let _ := Fintype.ofFinite A
  simplexOfFun (fun a ↦ ∑ f : ΘA → A with f θA = a, μ.weights f)
    (fun a ↦ Finset.sum_nonneg fun f _ ↦ μ.weights_nonneg f)
    (by
      have hpart :
          ∑ a : A, ∑ f : ΘA → A with f θA = a, μ.weights f = ∑ f : ΘA → A, μ.weights f := by
        rw [← Finset.sum_fiberwise Finset.univ (fun f : ΘA → A ↦ f θA) μ.weights]
      rw [hpart, μ.total_of_fintype])

@[simp]
theorem marginalPolicy_weights [DecidableEq A] [Finite A] [Fintype (ΘA → A)]
    (μ : CorrelatedPolicy ΘA A) (θA : ΘA) (a : A) :
    (marginalPolicy μ θA).weights a = ∑ f : ΘA → A with f θA = a, μ.weights f := by
  simp [marginalPolicy]

/-- Product correlated policy `μ_π(f) := ∏ θ_A, π(θ_A)(f(θ_A))` induced by a behavioral leader
policy `π`. -/
noncomputable def productCorrelatedPolicy [Finite ΘA] [Finite A] [Finite (ΘA → A)]
    (π : BehavioralPolicy ΘA A) : CorrelatedPolicy ΘA A :=
  let _ := Fintype.ofFinite ΘA
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite (ΘA → A)
  simplexOfFun (fun f : ΘA → A ↦ ∏ θA : ΘA, (π θA).weights (f θA))
    (fun f ↦ Finset.prod_nonneg fun θA _ ↦ (π θA).weights_nonneg (f θA))
    (by
      classical
      have h := (Fintype.prod_sum (fun θA a ↦ (π θA).weights a)).symm
      simp only [(π _).total_of_fintype, Finset.prod_const_one] at h
      convert h)

@[simp]
theorem productCorrelatedPolicy_weights [Fintype ΘA] [Finite A] [Finite (ΘA → A)]
    (π : BehavioralPolicy ΘA A) (f : ΘA → A) :
    (productCorrelatedPolicy π).weights f = ∏ θA : ΘA, (π θA).weights (f θA) := by
  simp only [productCorrelatedPolicy, simplexOfFun_weights]
  convert rfl

private theorem corr_sum_eq_cond_marginal [Fintype ΘA] [Fintype ΘB] [Fintype A]
    [DecidableEq A] [Fintype (ΘA → A)]
    (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) (θB : ΘB) (b : B)
    (u : ΘA → ΘB → A → B → ℝ) :
    ∑ f : ΘA → A, μ.weights f * ∑ θA : ΘA, G.prior θA θB * u θA θB (f θA) b =
      ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (marginalPolicy μ θA).weights a * u θA θB a b := by
  calc
    ∑ f : ΘA → A, μ.weights f * ∑ θA : ΘA, G.prior θA θB * u θA θB (f θA) b
      = ∑ f : ΘA → A, ∑ θA : ΘA, G.prior θA θB * (μ.weights f * u θA θB (f θA) b) := by
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun θA _ ↦ by ring
    _ = ∑ θA : ΘA, ∑ f : ΘA → A, G.prior θA θB * (μ.weights f * u θA θB (f θA) b) :=
        Finset.sum_comm
    _ = ∑ θA : ΘA, G.prior θA θB * ∑ f : ΘA → A, μ.weights f * u θA θB (f θA) b := by
        refine Finset.sum_congr rfl fun θA _ ↦ by rw [← Finset.mul_sum]
    _ = ∑ θA : ΘA, G.prior θA θB * ∑ a : A, (marginalPolicy μ θA).weights a * u θA θB a b := by
        refine Finset.sum_congr rfl fun θA _ ↦ ?_
        congr 1
        rw [← Finset.sum_fiberwise Finset.univ (fun f : ΘA → A ↦ f θA)
          (fun f ↦ μ.weights f * u θA θB (f θA) b)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [marginalPolicy_weights, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f hf ↦ ?_
        rw [(Finset.mem_filter.mp hf).2]

/-- `corrCondLeaderPayoff G θB μ b = condLeaderPayoff G θB (marginalPolicy μ) b`. -/
theorem corrCondLeaderPayoff_eq_condLeaderPayoff_marginalPolicy [Fintype ΘA] [Fintype ΘB]
    [Fintype A] [DecidableEq A] [Fintype (ΘA → A)]
    (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) (θB : ΘB) (b : B) :
    corrCondLeaderPayoff G θB μ b = condLeaderPayoff G θB (marginalPolicy μ) b :=
  corr_sum_eq_cond_marginal G μ θB b G.leaderPayoff

/-- `corrInterimFollowerPayoff G θB μ b = interimFollowerPayoff G θB (marginalPolicy μ) b`. -/
theorem corrInterimFollowerPayoff_eq_interimFollowerPayoff_marginalPolicy [Fintype ΘA]
    [Fintype ΘB] [Fintype A] [DecidableEq A] [Fintype (ΘA → A)]
    (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) (θB : ΘB) (b : B) :
    corrInterimFollowerPayoff G θB μ b = interimFollowerPayoff G θB (marginalPolicy μ) b :=
  corr_sum_eq_cond_marginal G μ θB b G.followerPayoff

/-- Correlated best-response sets equal behavioral best-response sets of the marginal policy. -/
theorem corrFollowerBestResponses_eq_marginalPolicy [Fintype ΘA] [Fintype ΘB] [Fintype A]
    [DecidableEq A] [Fintype (ΘA → A)]
    (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) (θB : ΘB) :
    corrFollowerBestResponses G θB μ = followerBestResponses G θB (marginalPolicy μ) := by
  ext b
  simp only [corrFollowerBestResponses, followerBestResponses, Set.mem_ofPred_eq,
    corrInterimFollowerPayoff_eq_interimFollowerPayoff_marginalPolicy G]

/-- Correlated expected leader payoff equals expected leader payoff of the marginal policy. -/
theorem corrExpectedLeaderPayoff_eq_marginalPolicy [Fintype ΘA] [Fintype ΘB] [Fintype A]
    [DecidableEq A] [Fintype (ΘA → A)]
    (G : BayesianGame ℝ ΘA ΘB A B) (μ : CorrelatedPolicy ΘA A) (β : ΘB → B) :
    corrExpectedLeaderPayoff G μ β = expectedLeaderPayoff G (marginalPolicy μ) β := by
  simp only [corrExpectedLeaderPayoff, expectedLeaderPayoff,
    corrCondLeaderPayoff_eq_condLeaderPayoff_marginalPolicy G]

/-- Every behavioral policy `π` is the marginal policy of `productCorrelatedPolicy π`. -/
theorem marginalPolicy_productCorrelatedPolicy [DecidableEq A] [Finite ΘA] [Finite A]
    [Fintype (ΘA → A)] (π : BehavioralPolicy ΘA A) :
    marginalPolicy (productCorrelatedPolicy π) = π := by
  classical
  have := Fintype.ofFinite ΘA
  have := Fintype.ofFinite A
  ext θA a
  simp only [marginalPolicy_weights, productCorrelatedPolicy_weights]
  let e : {f : ΘA → A // f θA = a} ≃ ({θ' : ΘA // θ' ≠ θA} → A) :=
    { toFun := fun ⟨f, _⟩ θ' ↦ f θ'.1
      invFun := fun g ↦ ⟨fun θ' ↦ if h : θ' = θA then a else g ⟨θ', h⟩, by simp⟩
      left_inv := fun ⟨f, hf⟩ ↦ Subtype.ext <| funext fun θ' ↦ by
        by_cases h : θ' = θA
        · subst h; simp [hf]
        · simp [h]
      right_inv := fun g ↦ funext fun ⟨θ', hne⟩ ↦ by simp [hne] }
  have hsum :
      (∑ f : ΘA → A with f θA = a, ∏ θ' : ΘA, (π θ').weights (f θ')) =
        ∑ p : {f : ΘA → A // f θA = a},
          (π θA).weights a * ∏ θ' : {θ' : ΘA // θ' ≠ θA}, (π θ'.1).weights (p.1 θ'.1) := by
    rw [← Finset.sum_coe_sort (Finset.univ.filter (fun f : ΘA → A ↦ f θA = a))
      (fun f ↦ ∏ θ' : ΘA, (π θ').weights (f θ'))]
    let eSub : {f : ΘA → A // f ∈ Finset.univ.filter (fun f : ΘA → A ↦ f θA = a)} ≃
        {f : ΘA → A // f θA = a} :=
      Equiv.subtypeEquivRight fun f ↦ by simp
    rw [Fintype.sum_equiv eSub _ (fun p ↦ (π θA).weights a *
        ∏ θ' : {θ' : ΘA // θ' ≠ θA}, (π θ'.1).weights (p.1 θ'.1)) (fun ⟨f, hf⟩ ↦ ?_)]
    have hfa : f θA = a := (Finset.mem_filter.mp hf).2
    rw [← Finset.mul_prod_erase Finset.univ (fun θ' : ΘA ↦ (π θ').weights (f θ'))
      (Finset.mem_univ θA), hfa]
    congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase θA) (fun θ' ↦ (π θ').weights (f θ'))]
    let eErase : {θ' : ΘA // θ' ∈ Finset.univ.erase θA} ≃ {θ' : ΘA // θ' ≠ θA} :=
      Equiv.subtypeEquivRight fun θ' ↦ by simp
    exact Fintype.prod_equiv eErase _ _ fun _ ↦ rfl
  rw [hsum, ← Finset.mul_sum]
  have hprod :
      (∑ p : {f : ΘA → A // f θA = a},
          ∏ θ' : {θ' : ΘA // θ' ≠ θA}, (π θ'.1).weights (p.1 θ'.1)) =
        ∏ θ' : {θ' : ΘA // θ' ≠ θA}, ∑ a' : A, (π θ'.1).weights a' := by
    rw [Fintype.sum_equiv e
      (fun p ↦ ∏ θ' : {θ' : ΘA // θ' ≠ θA}, (π θ'.1).weights (p.1 θ'.1))
      (fun g ↦ ∏ θ' : {θ' : ΘA // θ' ≠ θA}, (π θ'.1).weights (g θ'))
      (fun _ ↦ rfl)]
    exact (Fintype.prod_sum (fun θ' : {θ' : ΘA // θ' ≠ θA} ↦ fun a' : A ↦
      (π θ'.1).weights a')).symm
  rw [hprod]
  simp only [(π _).total_of_fintype, Finset.prod_const_one, mul_one]

/-- **Behavioral–correlated equivalence (optimistic)**: correlated leader commitments achieve the
exact same optimistic Stackelberg value as behavioral commitments. -/
theorem corrOptStackelbergValue_eq_optStackelbergValue [Fintype ΘA] [Fintype ΘB] [Fintype A]
    [Fintype (ΘA → A)] [Finite B] [Nonempty ΘA] [Nonempty ΘB] [Nonempty A] [Nonempty B]
    (G : BayesianGame ℝ ΘA ΘB A B) :
    corrOptStackelbergValue G = optStackelbergValue G := by
  classical
  obtain ⟨m, M, hle⟩ := exists_leaderPayoff_bounds G
  have hinner : ∀ μ : CorrelatedPolicy ΘA A,
      sSup ((corrExpectedLeaderPayoff G μ) '' corrFollowerBestResponseRules G μ) =
        sSup ((expectedLeaderPayoff G (marginalPolicy μ)) ''
          followerBestResponseRules G (marginalPolicy μ)) := fun μ ↦ by
    have hrules : corrFollowerBestResponseRules G μ =
        followerBestResponseRules G (marginalPolicy μ) := by
      ext β
      simp only [corrFollowerBestResponseRules, followerBestResponseRules, Set.mem_ofPred_eq,
        corrFollowerBestResponses_eq_marginalPolicy]
    rw [hrules]
    congr 1
    ext x
    simp only [Set.mem_image, corrExpectedLeaderPayoff_eq_marginalPolicy]
  have hbdd_beh : BddAbove (Set.range fun π : BehavioralPolicy ΘA A ↦
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)) :=
    ⟨M, by rintro _ ⟨π, rfl⟩; exact (inner_stackelberg_bounds G hle π).2.2⟩
  have hbdd_corr : BddAbove (Set.range fun μ : CorrelatedPolicy ΘA A ↦
      sSup ((expectedLeaderPayoff G (marginalPolicy μ)) ''
        followerBestResponseRules G (marginalPolicy μ))) :=
    ⟨M, by rintro _ ⟨μ, rfl⟩; exact (inner_stackelberg_bounds G hle (marginalPolicy μ)).2.2⟩
  simp only [corrOptStackelbergValue, hinner, optStackelbergValue]
  refine le_antisymm
    (ciSup_le fun μ ↦ le_ciSup_of_le hbdd_beh (marginalPolicy μ) le_rfl)
    (ciSup_le fun π ↦ le_ciSup_of_le hbdd_corr (productCorrelatedPolicy π) ?_)
  rw [marginalPolicy_productCorrelatedPolicy]

/-- **Behavioral–correlated equivalence (pessimistic)**: correlated leader commitments achieve the
exact same pessimistic Stackelberg value as behavioral commitments. -/
theorem corrPessStackelbergValue_eq_pessStackelbergValue [Fintype ΘA] [Fintype ΘB] [Fintype A]
    [Fintype (ΘA → A)] [Finite B] [Nonempty ΘA] [Nonempty ΘB] [Nonempty A] [Nonempty B]
    (G : BayesianGame ℝ ΘA ΘB A B) :
    corrPessStackelbergValue G = pessStackelbergValue G := by
  classical
  obtain ⟨m, M, hle⟩ := exists_leaderPayoff_bounds G
  have hinner : ∀ μ : CorrelatedPolicy ΘA A,
      sInf ((corrExpectedLeaderPayoff G μ) '' corrFollowerBestResponseRules G μ) =
        sInf ((expectedLeaderPayoff G (marginalPolicy μ)) ''
          followerBestResponseRules G (marginalPolicy μ)) := fun μ ↦ by
    have hrules : corrFollowerBestResponseRules G μ =
        followerBestResponseRules G (marginalPolicy μ) := by
      ext β
      simp only [corrFollowerBestResponseRules, followerBestResponseRules, Set.mem_ofPred_eq,
        corrFollowerBestResponses_eq_marginalPolicy]
    rw [hrules]
    congr 1
    ext x
    simp only [Set.mem_image, corrExpectedLeaderPayoff_eq_marginalPolicy]
  have hbdd_beh : BddAbove (Set.range fun π : BehavioralPolicy ΘA A ↦
      sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π)) :=
    ⟨M, by
      rintro _ ⟨π, rfl⟩
      exact (inner_stackelberg_bounds G hle π).2.1.trans (inner_stackelberg_bounds G hle π).2.2⟩
  have hbdd_corr : BddAbove (Set.range fun μ : CorrelatedPolicy ΘA A ↦
      sInf ((expectedLeaderPayoff G (marginalPolicy μ)) ''
        followerBestResponseRules G (marginalPolicy μ))) :=
    ⟨M, by
      rintro _ ⟨μ, rfl⟩
      exact (inner_stackelberg_bounds G hle (marginalPolicy μ)).2.1.trans
        (inner_stackelberg_bounds G hle (marginalPolicy μ)).2.2⟩
  simp only [corrPessStackelbergValue, hinner, pessStackelbergValue]
  refine le_antisymm
    (ciSup_le fun μ ↦ le_ciSup_of_le hbdd_beh (marginalPolicy μ) le_rfl)
    (ciSup_le fun π ↦ le_ciSup_of_le hbdd_corr (productCorrelatedPolicy π) ?_)
  rw [marginalPolicy_productCorrelatedPolicy]

end CorrelatedEquivalence

section BaseCases

variable [Fintype ΘA] [Fintype ΘB] [Fintype A] [Fintype B]

/-- **Single-action follower base case**: when `B` has cardinality `1` (with unique action `b₀`),
every follower action equals `b₀`, `BR_B(θ_B, π) = {b₀}`, and both Stackelberg values equal
`∑ θ_A, max_a ∑ θ_B, p(θ_A, θ_B) u_A(θ_A, θ_B, a, b₀)`. -/
theorem stackelbergValue_eq_of_card_followerActions_eq_one [Nonempty A]
    (G : BayesianGame ℝ ΘA ΘB A B) (hB : Fintype.card B = 1) (b₀ : B) :
    pessStackelbergValue G =
      ∑ θA : ΘA, Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀) ∧
    optStackelbergValue G =
      ∑ θA : ΘA, Finset.univ.sup' Finset.univ_nonempty
        (fun a : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀) := by
  have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.mp hB.le
  have hb_eq : ∀ b : B, b = b₀ := fun b ↦ Subsingleton.elim b b₀
  have hrules : ∀ π : BehavioralPolicy ΘA A,
      followerBestResponseRules G π = {fun _ ↦ b₀} := fun π ↦ by
    ext β
    simp only [followerBestResponseRules, followerBestResponses, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    constructor
    · intro _; funext θB; exact hb_eq (β θB)
    · intro h θB b'
      rw [h, hb_eq b']
  have hpayoff : ∀ π : BehavioralPolicy ΘA A,
      expectedLeaderPayoff G π (fun _ ↦ b₀) =
        ∑ θA : ΘA, ∑ a : A, (π θA).weights a *
          ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀ := fun π ↦ by
    simp only [expectedLeaderPayoff, condLeaderPayoff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θA _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun θB _ ↦ by ring
  have hinner : ∀ π : BehavioralPolicy ΘA A,
      (expectedLeaderPayoff G π) '' followerBestResponseRules G π =
        {∑ θA : ΘA, ∑ a : A, (π θA).weights a *
          ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀} := fun π ↦ by
    rw [hrules π, Set.image_singleton, hpayoff π]
  let V : ℝ := ∑ θA : ΘA, Finset.univ.sup' Finset.univ_nonempty
    (fun a : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀)
  have h_le : ∀ π : BehavioralPolicy ΘA A,
      ∑ θA : ΘA, ∑ a : A, (π θA).weights a *
        ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀ ≤ V := fun π ↦ by
    refine Finset.sum_le_sum fun θA _ ↦ ?_
    calc
      ∑ a : A, (π θA).weights a * ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀
        ≤ ∑ a : A, (π θA).weights a * Finset.univ.sup' Finset.univ_nonempty
            (fun a' : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a' b₀) := by
          refine Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun a' : A ↦
                ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a' b₀) (Finset.mem_univ a))
              ((π θA).weights_nonneg a)
      _ = Finset.univ.sup' Finset.univ_nonempty
            (fun a' : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a' b₀) := by
          rw [← Finset.sum_mul, (π θA).total_of_fintype, one_mul]
  have h_att : ∃ π : BehavioralPolicy ΘA A,
      ∑ θA : ΘA, ∑ a : A, (π θA).weights a *
        ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀ = V := by
    have hex : ∀ θA : ΘA, ∃ a ∈ (Finset.univ : Finset A),
        (∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀) =
          Finset.univ.sup' Finset.univ_nonempty
            (fun a' : A ↦ ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a' b₀) :=
      fun θA ↦ (Finset.exists_mem_eq_sup' Finset.univ_nonempty _).imp fun _ h ↦
        ⟨h.1, h.2.symm⟩
    choose aopt _ haopt using hex
    refine ⟨fun θA ↦ Convexity.StdSimplex.single (aopt θA), ?_⟩
    refine Finset.sum_congr rfl fun θA _ ↦ ?_
    classical
    have hsw : ∀ x : A,
        (Convexity.StdSimplex.single (aopt θA) : Convexity.StdSimplex ℝ A).weights x =
          if aopt θA = x then (1 : ℝ) else 0 := fun x ↦ by
      simp [Convexity.StdSimplex.single, Finsupp.single_apply]
    simp only [hsw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      haopt θA]
  obtain ⟨πopt, hπopt⟩ := h_att
  have hs : ∀ π : BehavioralPolicy ΘA A,
      sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
        ∑ θA : ΘA, ∑ a : A, (π θA).weights a *
          ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀ ∧
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
        ∑ θA : ΘA, ∑ a : A, (π θA).weights a *
          ∑ θB : ΘB, G.prior θA θB * G.leaderPayoff θA θB a b₀ := fun π ↦ by
    rw [hinner π, csInf_singleton, csSup_singleton]; exact ⟨rfl, rfl⟩
  constructor
  · simp only [pessStackelbergValue, fun π ↦ (hs π).1]
    exact le_antisymm (ciSup_le h_le) (le_ciSup_of_le ⟨V, by rintro _ ⟨π, rfl⟩; exact h_le π⟩
      πopt hπopt.ge)
  · simp only [optStackelbergValue, fun π ↦ (hs π).2]
    exact le_antisymm (ciSup_le h_le) (le_ciSup_of_le ⟨V, by rintro _ ⟨π, rfl⟩; exact h_le π⟩
      πopt hπopt.ge)

/-- **Single-action leader base case**: when `A` has cardinality `1` (with unique action `a₀`),
`π₀(θ_A) := δ_{a₀}` is the unique behavioral policy and both Stackelberg values reduce to the
inner extremum over `BR_B(θ_B, π₀)`. -/
theorem stackelbergValue_eq_of_card_leaderActions_eq_one [Nonempty B]
    (G : BayesianGame ℝ ΘA ΘB A B) (hA : Fintype.card A = 1) (a₀ : A)
    [∀ θB, DecidablePred (· ∈ followerBestResponses G θB
      (fun _ : ΘA ↦ Convexity.StdSimplex.single a₀))] :
    optStackelbergValue G =
      ∑ θB : ΘB,
        (Finset.univ.filter (· ∈ followerBestResponses G θB
          (fun _ : ΘA ↦ Convexity.StdSimplex.single a₀))).sup'
          (by
            obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB
              (fun _ ↦ Convexity.StdSimplex.single a₀)
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
          (fun b ↦ ∑ θA : ΘA, G.prior θA θB * G.leaderPayoff θA θB a₀ b) ∧
    pessStackelbergValue G =
      ∑ θB : ΘB,
        (Finset.univ.filter (· ∈ followerBestResponses G θB
          (fun _ : ΘA ↦ Convexity.StdSimplex.single a₀))).inf'
          (by
            obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB
              (fun _ ↦ Convexity.StdSimplex.single a₀)
            exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩)
          (fun b ↦ ∑ θA : ΘA, G.prior θA θB * G.leaderPayoff θA θB a₀ b) := by
  have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp hA.le
  have ha_eq : ∀ a : A, a = a₀ := fun a ↦ Subsingleton.elim a a₀
  let π₀ : BehavioralPolicy ΘA A := fun _ ↦ Convexity.StdSimplex.single a₀
  have : Nonempty (BehavioralPolicy ΘA A) := ⟨π₀⟩
  have hπ_uniq : ∀ π : BehavioralPolicy ΘA A, π = π₀ := fun π ↦ by
    funext θA
    apply Convexity.StdSimplex.ext
    ext a
    rw [ha_eq a]
    have h1 := (π θA).total_of_fintype
    have h2 : ∑ x : A, (π θA).weights x = (π θA).weights a₀ := by
      rw [Finset.sum_eq_single a₀]
      · intro x _ hne; exact absurd (ha_eq x) hne
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [h2] at h1
    rw [h1]
    simp [π₀, Convexity.StdSimplex.single]
  have hcond : ∀ θB b, condLeaderPayoff G θB π₀ b =
      ∑ θA : ΘA, G.prior θA θB * G.leaderPayoff θA θB a₀ b := fun θB b ↦ by
    simp only [condLeaderPayoff, π₀]
    refine Finset.sum_congr rfl fun θA _ ↦ ?_
    congr 1
    classical
    have hsw : ∀ x : A, (Convexity.StdSimplex.single a₀ : Convexity.StdSimplex ℝ A).weights x =
        if a₀ = x then (1 : ℝ) else 0 := fun x ↦ by
      simp [Convexity.StdSimplex.single, Finsupp.single_apply]
    simp only [hsw, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hopt_const : ∀ π : BehavioralPolicy ΘA A,
      sSup ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
        sSup ((expectedLeaderPayoff G π₀) '' followerBestResponseRules G π₀) := fun π ↦ by
    rw [hπ_uniq π]
  have hpess_const : ∀ π : BehavioralPolicy ΘA A,
      sInf ((expectedLeaderPayoff G π) '' followerBestResponseRules G π) =
        sInf ((expectedLeaderPayoff G π₀) '' followerBestResponseRules G π₀) := fun π ↦ by
    rw [hπ_uniq π]
  constructor
  · rw [optStackelbergValue, iSup_congr hopt_const, ciSup_const,
      sSup_expectedLeaderPayoff_eq_sum_sup' G π₀]
    refine Finset.sum_congr rfl fun θB _ ↦ ?_
    exact Finset.sup'_congr (by
      obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π₀
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩) rfl (fun b _ ↦ hcond θB b)
  · rw [pessStackelbergValue, iSup_congr hpess_const, ciSup_const,
      sInf_expectedLeaderPayoff_eq_sum_inf' G π₀]
    refine Finset.sum_congr rfl fun θB _ ↦ ?_
    exact Finset.inf'_congr (by
      obtain ⟨b, hb⟩ := followerBestResponses_nonempty G θB π₀
      exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩⟩) rfl (fun b _ ↦ hcond θB b)

/-- Explicit `1 × 1 × 1 × 2` unit-bounded rational Bayesian game demonstrating strict separation
between pessimistic (`0`) and optimistic (`1`) Stackelberg values. -/
def tieBreakSeparationGame : BayesianGame ℚ Unit Unit Unit (Fin 2) where
  prior _ _ := 1
  leaderPayoff _ _ _ b := if b = 0 then 0 else 1
  followerPayoff _ _ _ _ := 0
  prior_nonneg _ _ := by norm_num
  sum_prior_eq_one := by simp

theorem tieBreakSeparationGame_isUnitBounded : tieBreakSeparationGame.IsUnitBounded := by
  refine ⟨fun _ _ _ b ↦ ?_, fun _ _ _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  fin_cases b <;> norm_num [tieBreakSeparationGame]

theorem tieBreakSeparationGame_hasOneSidedFollowerTypes :
    tieBreakSeparationGame.HasOneSidedFollowerTypes := by
  simp [BayesianGame.HasOneSidedFollowerTypes]

theorem tieBreakSeparationGame_values :
    pessStackelbergValue tieBreakSeparationGame.toReal = 0 ∧
      optStackelbergValue tieBreakSeparationGame.toReal = 1 := by
  classical
  have h := stackelbergValue_eq_of_card_leaderActions_eq_one tieBreakSeparationGame.toReal
    (by simp : Fintype.card Unit = 1) ()
  have hbr : ∀ b : Fin 2, b ∈ followerBestResponses tieBreakSeparationGame.toReal ()
      (fun _ : Unit ↦ Convexity.StdSimplex.single ()) := fun b b' ↦ by
    simp [interimFollowerPayoff, tieBreakSeparationGame]
  constructor
  · rw [h.2]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      BayesianGame.toReal_prior, BayesianGame.toReal_leaderPayoff, tieBreakSeparationGame,
      Rat.cast_one, one_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero]
    have h0 : (0 : Fin 2) ∈ Finset.univ.filter (· ∈ followerBestResponses
        tieBreakSeparationGame.toReal () (fun _ : Unit ↦ Convexity.StdSimplex.single ())) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hbr 0⟩
    refine le_antisymm ?_ ?_
    · calc
        _ ≤ (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) :=
            Finset.inf'_le (fun b : Fin 2 ↦ if b = 0 then (0 : ℝ) else 1) h0
        _ = 0 := by simp
    · refine Finset.le_inf' _ _ fun b _ ↦ ?_
      fin_cases b <;> norm_num
  · rw [h.1]
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
      BayesianGame.toReal_prior, BayesianGame.toReal_leaderPayoff, tieBreakSeparationGame,
      Rat.cast_one, one_mul, apply_ite (Rat.cast (K := ℝ)), Rat.cast_zero]
    have h1 : (1 : Fin 2) ∈ Finset.univ.filter (· ∈ followerBestResponses
        tieBreakSeparationGame.toReal () (fun _ : Unit ↦ Convexity.StdSimplex.single ())) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ 1, hbr 1⟩
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun b _ ↦ ?_
      fin_cases b <;> norm_num
    · calc
        (1 : ℝ) = (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) := by simp
        _ ≤ _ :=
          Finset.le_sup' (fun b : Fin 2 ↦ if b = 0 then (0 : ℝ) else 1) h1

end BaseCases

end PoliciesAndValues

end PaperLib.GameTheory
