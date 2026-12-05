/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Complexity.Classes.Promise.Basic
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
public import PaperLib.Computability.Complexity.FiveOccSAT
public import PaperLib.Optimization.GameTheory.BayesianStackelberg.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rational Bayesian Games, Binary Encodings, Gap Problems, and Stackelberg Reduction

This module defines canonical rational finite two-player Bayesian games (`RatBayesianGame`), their
injective prefix-free binary encoding (`encRatBayesianGame`) via row-major lexicographic payoff
and prior tables over `Turing.MultiTapeTM.encNat` and `Turing.MultiTapeTM.encRat`, the
Stackelberg value gap promise problems (`gapStackelberg`, `gapStackelbergUnitOneSided`,
`gapStackelbergThresh`, and `gapStackelbergThreshUnitOneSided`), and the polynomial-time
gap-preserving reduction `φ ↦ reductionGame δ φ` from CNF formulas to canonical rational games
with one leader type (`T_A = 1`), three follower actions (`N = 3`), and payoffs in `[0, 1] ∩ ℚ`
([Mansour, Mohri, Schneider, and Sivan, Theorem 14][MansourMohriSchneiderSivan2022]), together with
the `E3SAT-5` variable-clause counting lemma and polynomial-time computability certificate under
standard Lean axioms.

## Main definitions

* `PaperLib.GameTheory.RatBayesianGame`: canonical `Fin`-indexed rational two-player Bayesian
  game with nonempty type and action spaces `Fin (tA + 1)`, `Fin (tB + 1)`, `Fin (mA + 1)`,
  `Fin (nB + 1)`.
* `PaperLib.GameTheory.RatBayesianGame.toBayesianGame`,
  `PaperLib.GameTheory.RatBayesianGame.toRealGame`,
  `PaperLib.GameTheory.RatBayesianGame.stackelbergValue`: conversion to `BayesianGame` and real
  Stackelberg values.
* `PaperLib.GameTheory.RatBayesianGame.IsUnitBounded`,
  `PaperLib.GameTheory.RatBayesianGame.HasOneSidedFollowerTypes`,
  `PaperLib.GameTheory.RatBayesianGame.HasThreeFollowerActions`: structural subclasses.
* `PaperLib.GameTheory.RatBayesianGameRepr`, `PaperLib.GameTheory.encRatBayesianGameRepr`,
  `PaperLib.GameTheory.encRatBayesianGame`,
  `PaperLib.GameTheory.encRatBayesianGameWithThresh`: injective prefix-free binary encodings.
* `PaperLib.GameTheory.gapStackelberg`, `PaperLib.GameTheory.gapStackelbergUnitOneSided`,
  `PaperLib.GameTheory.gapStackelbergThresh`,
  `PaperLib.GameTheory.gapStackelbergThreshUnitOneSided`: Stackelberg value gap promise problems.
* `PaperLib.GameTheory.trivialZeroGame`: the `1 × 1 × 1 × 3` zero-payoff rational Bayesian game.
* `PaperLib.GameTheory.reductionGame`: the gap-preserving polynomial-time reduction `φ ↦ G_φ`.

## Main results

* `PaperLib.GameTheory.RatBayesianGame.toRepr_injective`: injectivity of the row-major tuple
  representation on `RatBayesianGame`.
* `PaperLib.GameTheory.mem_yes_gapStackelberg`, `PaperLib.GameTheory.mem_no_gapStackelberg`,
  `PaperLib.GameTheory.mem_yes_gapStackelbergThresh`,
  `PaperLib.GameTheory.mem_no_gapStackelbergThresh`: exact membership characterizations.
* `PaperLib.GameTheory.fiveOcc_distinctVars_card_and_bound`: variable-clause identity
  `5 n_φ = 3 m_φ` and `5 |B|` union bound for nonempty `E3SAT-5` formulas.
* `PaperLib.GameTheory.trivialZeroGame_stackelbergValue`: `trivialZeroGame` has Stackelberg
  value `0`.
* `PaperLib.GameTheory.reductionGame_isUnitBounded`,
  `PaperLib.GameTheory.reductionGame_hasOneSidedFollowerTypes`,
  `PaperLib.GameTheory.reductionGame_hasThreeFollowerActions`: structural invariants of `G_φ`.
* `PaperLib.GameTheory.computableInPolyTime_reductionGame`: `φ ↦ G_φ` is computable in
  deterministic polynomial time relative to `encCNF` and `encRatBayesianGame`.

## References

* [Y. Mansour, M. Mohri, J. Schneider, and B. Sivan, *Strategizing against learners in Bayesian
  games*, Proceedings of Thirty Fifth Conference on Learning Theory (COLT 2022), PMLR 178,
  5221–5252, Theorem 14][MansourMohriSchneiderSivan2022]
* [U. Feige, *A threshold of ln n for approximating set cover*, J. ACM 45 (1998), no. 4,
  634–652, Proposition 2.1.2, doi:10.1145/285055.285059][Feige1998]
-/

public section

namespace PaperLib.GameTheory

open scoped BigOperators
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM PaperLib.Complexity

/-- A **canonical rational two-player Bayesian game** with type sets `Fin (leaderTypesMinusOne + 1)`
and `Fin (followerTypesMinusOne + 1)`, action sets `Fin (leaderActionsMinusOne + 1)` and
`Fin (followerActionsMinusOne + 1)`, rational joint prior `prior`, and rational payoff tables
`leaderPayoff` and `followerPayoff`. -/
@[ext]
structure RatBayesianGame where
  /-- Leader type count minus one (`t_A`, so `T_A = t_A + 1`). -/
  leaderTypesMinusOne : ℕ
  /-- Follower type count minus one (`t_B`, so `T_B = t_B + 1`). -/
  followerTypesMinusOne : ℕ
  /-- Leader action count minus one (`m_A`, so `M = m_A + 1`). -/
  leaderActionsMinusOne : ℕ
  /-- Follower action count minus one (`n_B`, so `N = n_B + 1`). -/
  followerActionsMinusOne : ℕ
  /-- Joint rational prior `p(θ_A, θ_B)`. -/
  prior : Fin (leaderTypesMinusOne + 1) → Fin (followerTypesMinusOne + 1) → ℚ
  /-- Rational leader payoff `u_A(θ_A, θ_B, a, b)`. -/
  leaderPayoff : Fin (leaderTypesMinusOne + 1) → Fin (followerTypesMinusOne + 1) →
    Fin (leaderActionsMinusOne + 1) → Fin (followerActionsMinusOne + 1) → ℚ
  /-- Rational follower payoff `u_B(θ_A, θ_B, a, b)`. -/
  followerPayoff : Fin (leaderTypesMinusOne + 1) → Fin (followerTypesMinusOne + 1) →
    Fin (leaderActionsMinusOne + 1) → Fin (followerActionsMinusOne + 1) → ℚ
  /-- Nonnegativity of the rational joint prior. -/
  prior_nonneg : ∀ θA θB, 0 ≤ prior θA θB
  /-- Total prior mass equals `1`. -/
  sum_prior_eq_one : ∑ θA, ∑ θB, prior θA θB = 1

namespace RatBayesianGame

/-- View a `RatBayesianGame` as a `BayesianGame ℚ`. -/
@[expose]
def toBayesianGame (G : RatBayesianGame) :
    BayesianGame ℚ (Fin (G.leaderTypesMinusOne + 1)) (Fin (G.followerTypesMinusOne + 1))
      (Fin (G.leaderActionsMinusOne + 1)) (Fin (G.followerActionsMinusOne + 1)) where
  prior := G.prior
  leaderPayoff := G.leaderPayoff
  followerPayoff := G.followerPayoff
  prior_nonneg := G.prior_nonneg
  sum_prior_eq_one := G.sum_prior_eq_one

/-- View a `RatBayesianGame` as a real `BayesianGame ℝ`. -/
@[expose]
def toRealGame (G : RatBayesianGame) :
    BayesianGame ℝ (Fin (G.leaderTypesMinusOne + 1)) (Fin (G.followerTypesMinusOne + 1))
      (Fin (G.leaderActionsMinusOne + 1)) (Fin (G.followerActionsMinusOne + 1)) :=
  G.toBayesianGame.toReal

/-- Real prior of `G.toRealGame` is the rational cast of `G.prior`. -/
@[simp]
theorem toRealGame_prior (G : RatBayesianGame) (θA : Fin (G.leaderTypesMinusOne + 1))
    (θB : Fin (G.followerTypesMinusOne + 1)) :
    G.toRealGame.prior θA θB = (G.prior θA θB : ℝ) :=
  rfl

/-- Real leader payoff of `G.toRealGame` is the rational cast of `G.leaderPayoff`. -/
@[simp]
theorem toRealGame_leaderPayoff (G : RatBayesianGame) (θA : Fin (G.leaderTypesMinusOne + 1))
    (θB : Fin (G.followerTypesMinusOne + 1)) (a : Fin (G.leaderActionsMinusOne + 1))
    (b : Fin (G.followerActionsMinusOne + 1)) :
    G.toRealGame.leaderPayoff θA θB a b = (G.leaderPayoff θA θB a b : ℝ) :=
  rfl

/-- Real follower payoff of `G.toRealGame` is the rational cast of `G.followerPayoff`. -/
@[simp]
theorem toRealGame_followerPayoff (G : RatBayesianGame) (θA : Fin (G.leaderTypesMinusOne + 1))
    (θB : Fin (G.followerTypesMinusOne + 1)) (a : Fin (G.leaderActionsMinusOne + 1))
    (b : Fin (G.followerActionsMinusOne + 1)) :
    G.toRealGame.followerPayoff θA θB a b = (G.followerPayoff θA θB a b : ℝ) :=
  rfl

/-- Stackelberg value of `G` under tie-breaking rule `mode`. -/
noncomputable def stackelbergValue (mode : StackelbergTieBreak) (G : RatBayesianGame) : ℝ :=
  PaperLib.GameTheory.stackelbergValue mode G.toRealGame

/-- A canonical rational Bayesian game is **unit-bounded** if all payoffs lie in `[0, 1]`. -/
def IsUnitBounded (G : RatBayesianGame) : Prop :=
  G.toBayesianGame.IsUnitBounded

/-- Equivalently, `G.IsUnitBounded` iff all rational leader and follower payoffs lie in `[0, 1]`. -/
theorem isUnitBounded_iff (G : RatBayesianGame) :
    G.IsUnitBounded ↔
      (∀ θA θB a b, 0 ≤ G.leaderPayoff θA θB a b ∧ G.leaderPayoff θA θB a b ≤ 1) ∧
        (∀ θA θB a b, 0 ≤ G.followerPayoff θA θB a b ∧ G.followerPayoff θA θB a b ≤ 1) :=
  G.toBayesianGame.isUnitBounded_iff

/-- A canonical rational Bayesian game has **one-sided follower types** when `t_A = 0`
(`T_A = 1`). -/
def HasOneSidedFollowerTypes (G : RatBayesianGame) : Prop :=
  G.leaderTypesMinusOne = 0

/-- Equivalently, `G.HasOneSidedFollowerTypes` iff `G.toBayesianGame.HasOneSidedFollowerTypes`. -/
theorem hasOneSidedFollowerTypes_iff (G : RatBayesianGame) :
    G.HasOneSidedFollowerTypes ↔ G.toBayesianGame.HasOneSidedFollowerTypes := by
  rw [BayesianGame.hasOneSidedFollowerTypes_iff, Fintype.card_fin]
  dsimp [HasOneSidedFollowerTypes]
  exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Direct characterization of `G.HasOneSidedFollowerTypes` as `G.leaderTypesMinusOne = 0`. -/
theorem hasOneSidedFollowerTypes_eq_iff (G : RatBayesianGame) :
    G.HasOneSidedFollowerTypes ↔ G.leaderTypesMinusOne = 0 := by rfl

/-- A canonical rational Bayesian game has **three follower actions** when `n_B = 2` (`N = 3`). -/
def HasThreeFollowerActions (G : RatBayesianGame) : Prop :=
  G.followerActionsMinusOne = 2

/-- Direct characterization of `G.HasThreeFollowerActions` as `G.followerActionsMinusOne = 2`. -/
theorem hasThreeFollowerActions_iff (G : RatBayesianGame) :
    G.HasThreeFollowerActions ↔ G.followerActionsMinusOne = 2 := by rfl

/-- Unfolding equation for `RatBayesianGame.stackelbergValue`. -/
theorem stackelbergValue_eq (mode : StackelbergTieBreak) (G : RatBayesianGame) :
    G.stackelbergValue mode = PaperLib.GameTheory.stackelbergValue mode G.toRealGame := by rfl

/-- Unit-bounded Stackelberg values of a `RatBayesianGame` lie in `[0, 1]`. -/
theorem stackelbergValue_mem_Icc_of_isUnitBounded {G : RatBayesianGame} (h : G.IsUnitBounded)
    (mode : StackelbergTieBreak) :
    0 ≤ G.stackelbergValue mode ∧ G.stackelbergValue mode ≤ 1 :=
  PaperLib.GameTheory.stackelbergValue_mem_Icc_of_isUnitBounded h.toReal mode

end RatBayesianGame

/-- Flat tuple type representing a canonical rational Bayesian game:
`((t_A, t_B, m_A, n_B), (L_p, L_A, L_B))`. -/
abbrev RatBayesianGameRepr : Type :=
  (ℕ × ℕ × ℕ × ℕ) × (List ℚ × List ℚ × List ℚ)

private lemma getD_flatMap_range_const {β : Type*} (n m : ℕ) (f : ℕ → List β)
    (hf : ∀ i < n, (f i).length = m) (d : β) {i j : ℕ} (hi : i < n) (hj : j < m) :
    ((List.range n).flatMap f).getD (i * m + j) d = (f i).getD j d := by
  have haux : ∀ (k : ℕ) (off : ℕ) (f : ℕ → List β),
      (∀ r < k, (f r).length = m) →
      ∀ r j, r < k → j < m → ((List.range k).flatMap f).getD (r * m + j) d = (f r).getD j d := by
    intro k
    induction k with
    | zero => intro _ _ _ _ _ hr _; omega
    | succ k ih =>
      intro off f hlen r j hr hj
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      have hf0 : (f 0).length = m := hlen 0 (Nat.zero_lt_succ k)
      rcases r with _ | r
      · simp only [Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by omega)]
      · have hge : (f 0).length ≤ (r + 1) * m + j := by
          rw [hf0, Nat.add_mul, Nat.one_mul]; omega
        simp only [List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right hge, hf0]
        have hidx : (r + 1) * m + j - m = r * m + j := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hidx]
        have ih' := ih (off + 1) (fun t ↦ f (t + 1)) (fun t ht ↦ hlen (t + 1) (by omega)) r j
          (by omega) hj
        simpa only [List.getD_eq_getElem?_getD, Function.comp_def] using ih'
  exact haux n 0 f hf i j hi hj

private lemma getD_map_range {α : Type*} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

private lemma length_flatMap_range_const {β : Type*} (n m : ℕ) (f : ℕ → List β)
    (hf : ∀ i < n, (f i).length = m) :
    ((List.range n).flatMap f).length = n * m := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.length_append, hf 0 (Nat.zero_lt_succ n),
      List.flatMap_map, ih (fun i ↦ f (i + 1)) (fun i hi ↦ hf (i + 1) (by omega)),
      Nat.succ_mul, Nat.add_comm]

namespace RatBayesianGame

/-- Row-major prior list `L_p` of length `(t_A + 1) * (t_B + 1)`. -/
@[expose]
def priorList (G : RatBayesianGame) : List ℚ :=
  (List.range (G.leaderTypesMinusOne + 1)).flatMap fun θA ↦
    (List.range (G.followerTypesMinusOne + 1)).map fun θB ↦
      if hA : θA < G.leaderTypesMinusOne + 1 then
        if hB : θB < G.followerTypesMinusOne + 1 then
          G.prior ⟨θA, hA⟩ ⟨θB, hB⟩
        else 0
      else 0

/-- Row-major payoff list for a 4-dimensional payoff table `u(θ_A, θ_B, a, b)`. -/
@[expose]
def payoffTableList (tA tB mA nB : ℕ)
    (u : Fin (tA + 1) → Fin (tB + 1) → Fin (mA + 1) → Fin (nB + 1) → ℚ) : List ℚ :=
  (List.range (tA + 1)).flatMap fun θA ↦
    (List.range (tB + 1)).flatMap fun θB ↦
      (List.range (mA + 1)).flatMap fun a ↦
        (List.range (nB + 1)).map fun b ↦
          if hA : θA < tA + 1 then
            if hB : θB < tB + 1 then
              if ha : a < mA + 1 then
                if hb : b < nB + 1 then
                  u ⟨θA, hA⟩ ⟨θB, hB⟩ ⟨a, ha⟩ ⟨b, hb⟩
                else 0
              else 0
            else 0
          else 0

/-- Row-major flat tuple representation `((t_A, t_B, m_A, n_B), (L_p, L_A, L_B))` of `G`. -/
@[expose]
def toRepr (G : RatBayesianGame) : RatBayesianGameRepr :=
  ((G.leaderTypesMinusOne, G.followerTypesMinusOne, G.leaderActionsMinusOne,
      G.followerActionsMinusOne),
    (G.priorList,
      payoffTableList G.leaderTypesMinusOne G.followerTypesMinusOne G.leaderActionsMinusOne
        G.followerActionsMinusOne G.leaderPayoff,
      payoffTableList G.leaderTypesMinusOne G.followerTypesMinusOne G.leaderActionsMinusOne
        G.followerActionsMinusOne G.followerPayoff))

/-- Unfolding equation for `RatBayesianGame.priorList`. -/
theorem priorList_eq (G : RatBayesianGame) :
    G.priorList =
      (List.range (G.leaderTypesMinusOne + 1)).flatMap fun θA ↦
        (List.range (G.followerTypesMinusOne + 1)).map fun θB ↦
          if hA : θA < G.leaderTypesMinusOne + 1 then
            if hB : θB < G.followerTypesMinusOne + 1 then
              G.prior ⟨θA, hA⟩ ⟨θB, hB⟩
            else 0
          else 0 := by rfl

/-- Unfolding equation for `RatBayesianGame.payoffTableList`. -/
theorem payoffTableList_eq (tA tB mA nB : ℕ)
    (u : Fin (tA + 1) → Fin (tB + 1) → Fin (mA + 1) → Fin (nB + 1) → ℚ) :
    payoffTableList tA tB mA nB u =
      (List.range (tA + 1)).flatMap fun θA ↦
        (List.range (tB + 1)).flatMap fun θB ↦
          (List.range (mA + 1)).flatMap fun a ↦
            (List.range (nB + 1)).map fun b ↦
              if hA : θA < tA + 1 then
                if hB : θB < tB + 1 then
                  if ha : a < mA + 1 then
                    if hb : b < nB + 1 then
                      u ⟨θA, hA⟩ ⟨θB, hB⟩ ⟨a, ha⟩ ⟨b, hb⟩
                    else 0
                  else 0
                else 0
              else 0 := by
  rfl

/-- Unfolding equation for `RatBayesianGame.toRepr`. -/
theorem toRepr_eq (G : RatBayesianGame) :
    G.toRepr =
      ((G.leaderTypesMinusOne, G.followerTypesMinusOne, G.leaderActionsMinusOne,
          G.followerActionsMinusOne),
        (G.priorList,
          payoffTableList G.leaderTypesMinusOne G.followerTypesMinusOne G.leaderActionsMinusOne
            G.followerActionsMinusOne G.leaderPayoff,
          payoffTableList G.leaderTypesMinusOne G.followerTypesMinusOne G.leaderActionsMinusOne
            G.followerActionsMinusOne G.followerPayoff)) := by rfl

private theorem getD_priorList (G : RatBayesianGame) (θA : Fin (G.leaderTypesMinusOne + 1))
    (θB : Fin (G.followerTypesMinusOne + 1)) :
    G.priorList.getD (θA.val * (G.followerTypesMinusOne + 1) + θB.val) 0 = G.prior θA θB := by
  unfold priorList
  rw [getD_flatMap_range_const (G.leaderTypesMinusOne + 1) (G.followerTypesMinusOne + 1) _
    (fun _ _ ↦ by simp) 0 θA.isLt θB.isLt,
    getD_map_range _ _ 0 θB.isLt]
  simp [θA.isLt, θB.isLt]

private theorem getD_payoffTableList (tA tB mA nB : ℕ)
    (u : Fin (tA + 1) → Fin (tB + 1) → Fin (mA + 1) → Fin (nB + 1) → ℚ)
    (θA : Fin (tA + 1)) (θB : Fin (tB + 1)) (a : Fin (mA + 1)) (b : Fin (nB + 1)) :
    (payoffTableList tA tB mA nB u).getD
      (((θA.val * (tB + 1) + θB.val) * (mA + 1) + a.val) * (nB + 1) + b.val) 0 =
      u θA θB a b := by
  unfold payoffTableList
  have hlenB : ∀ i < tA + 1,
      ((List.range (tB + 1)).flatMap fun θB' ↦
        (List.range (mA + 1)).flatMap fun a' ↦
          (List.range (nB + 1)).map fun b' ↦
            if hA : i < tA + 1 then if hB : θB' < tB + 1 then if ha : a' < mA + 1 then
              if hb : b' < nB + 1 then u ⟨i, hA⟩ ⟨θB', hB⟩ ⟨a', ha⟩ ⟨b', hb⟩ else 0 else 0
              else 0 else 0).length = (tB + 1) * ((mA + 1) * (nB + 1)) := by
    intro i _
    refine length_flatMap_range_const (tB + 1) ((mA + 1) * (nB + 1)) _ fun _ _ ↦ ?_
    exact length_flatMap_range_const (mA + 1) (nB + 1) _ fun _ _ ↦ by simp
  have hlenA : ∀ j < tB + 1,
      ((List.range (mA + 1)).flatMap fun a' ↦
        (List.range (nB + 1)).map fun b' ↦
          if hA : θA.val < tA + 1 then if hB : j < tB + 1 then if ha : a' < mA + 1 then
            if hb : b' < nB + 1 then u ⟨θA.val, hA⟩ ⟨j, hB⟩ ⟨a', ha⟩ ⟨b', hb⟩ else 0 else 0
            else 0 else 0).length = (mA + 1) * (nB + 1) := fun _ _ ↦
    length_flatMap_range_const (mA + 1) (nB + 1) _ fun _ _ ↦ by simp
  have hidx1 : ((θA.val * (tB + 1) + θB.val) * (mA + 1) + a.val) * (nB + 1) + b.val =
      θA.val * ((tB + 1) * ((mA + 1) * (nB + 1))) +
        (θB.val * ((mA + 1) * (nB + 1)) + (a.val * (nB + 1) + b.val)) := by ring
  have hb1 : θB.val * ((mA + 1) * (nB + 1)) + (a.val * (nB + 1) + b.val) <
      (tB + 1) * ((mA + 1) * (nB + 1)) := by
    have ha_lt : a.val * (nB + 1) + b.val < (mA + 1) * (nB + 1) := by
      calc
        a.val * (nB + 1) + b.val < a.val * (nB + 1) + (nB + 1) := Nat.add_lt_add_left b.isLt _
        _ = (a.val + 1) * (nB + 1) := by ring
        _ ≤ (mA + 1) * (nB + 1) := Nat.mul_le_mul_right _ a.isLt
    calc
      θB.val * ((mA + 1) * (nB + 1)) + (a.val * (nB + 1) + b.val)
        < θB.val * ((mA + 1) * (nB + 1)) + (mA + 1) * (nB + 1) := Nat.add_lt_add_left ha_lt _
      _ = (θB.val + 1) * ((mA + 1) * (nB + 1)) := by ring
      _ ≤ (tB + 1) * ((mA + 1) * (nB + 1)) := Nat.mul_le_mul_right _ θB.isLt
  have hb2 : a.val * (nB + 1) + b.val < (mA + 1) * (nB + 1) := by
    calc
      a.val * (nB + 1) + b.val < a.val * (nB + 1) + (nB + 1) := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * (nB + 1) := by ring
      _ ≤ (mA + 1) * (nB + 1) := Nat.mul_le_mul_right _ a.isLt
  rw [hidx1,
    getD_flatMap_range_const (tA + 1) ((tB + 1) * ((mA + 1) * (nB + 1))) _ hlenB 0 θA.isLt hb1,
    getD_flatMap_range_const (tB + 1) ((mA + 1) * (nB + 1)) _ hlenA 0 θB.isLt hb2,
    getD_flatMap_range_const (mA + 1) (nB + 1) _ (fun _ _ ↦ by simp) 0 a.isLt b.isLt,
    getD_map_range (nB + 1) _ 0 b.isLt]
  simp [θA.isLt, θB.isLt, a.isLt, b.isLt]

/-- The row-major tuple representation `RatBayesianGame.toRepr` is injective. -/
theorem toRepr_injective : Function.Injective toRepr := by
  intro G₁ G₂ h
  rcases G₁ with ⟨tA₁, tB₁, mA₁, nB₁, p₁, uA₁, uB₁, hp₁, hs₁⟩
  rcases G₂ with ⟨tA₂, tB₂, mA₂, nB₂, p₂, uA₂, uB₂, hp₂, hs₂⟩
  simp only [toRepr, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl⟩, hprior, hleader, hfollower⟩ := h
  congr 1
  · funext θA θB
    have h1 := getD_priorList ⟨tA₁, tB₁, mA₁, nB₁, p₁, uA₁, uB₁, hp₁, hs₁⟩ θA θB
    have h2 := getD_priorList ⟨tA₁, tB₁, mA₁, nB₁, p₂, uA₂, uB₂, hp₂, hs₂⟩ θA θB
    dsimp only at h1 h2
    rw [← h1, ← h2, hprior]
  · funext θA θB a b
    have h1 := getD_payoffTableList tA₁ tB₁ mA₁ nB₁ uA₁ θA θB a b
    have h2 := getD_payoffTableList tA₁ tB₁ mA₁ nB₁ uA₂ θA θB a b
    rw [← h1, ← h2, hleader]
  · funext θA θB a b
    have h1 := getD_payoffTableList tA₁ tB₁ mA₁ nB₁ uB₁ θA θB a b
    have h2 := getD_payoffTableList tA₁ tB₁ mA₁ nB₁ uB₂ θA θB a b
    rw [← h1, ← h2, hfollower]

end RatBayesianGame

/-- Prefix-free binary encoding of `RatBayesianGameRepr` built from `encNat`, `encRat`,
`encList`, and `encPair`. -/
@[expose]
def encRatBayesianGameRepr : RatBayesianGameRepr ↪ List Bool :=
  encPair (encPair encNat (encPair encNat (encPair encNat encNat)))
    (encPair (encList encRat) (encPair (encList encRat) (encList encRat)))

/-- **Canonical prefix-free binary encoding** of a rational two-player Bayesian game. -/
@[expose]
def encRatBayesianGame : RatBayesianGame ↪ List Bool :=
  Function.Embedding.trans ⟨RatBayesianGame.toRepr, RatBayesianGame.toRepr_injective⟩
    encRatBayesianGameRepr

/-- Canonical prefix-free binary encoding of a game-threshold pair `(G, V)`. -/
@[expose]
def encRatBayesianGameWithThresh : (RatBayesianGame × ℚ) ↪ List Bool :=
  encPair encRatBayesianGame encRat

theorem encRatBayesianGame_apply (G : RatBayesianGame) :
    encRatBayesianGame G = encRatBayesianGameRepr G.toRepr := rfl

section GapProblems

/-- **Unit-normalized Stackelberg gap promise problem** `GapStackelberg^∘(1, 1 - ε)`:
yes-instances have `V_Stack^∘(G) ≥ 1`, and no-instances have `V_Stack^∘(G) ≤ 1 - ε` and `ε > 0`. -/
noncomputable def gapStackelberg (mode : StackelbergTieBreak) (ε : ℝ) :
    PromiseProblem RatBayesianGame :=
  PromiseProblem.gapMax (RatBayesianGame.stackelbergValue mode) (fun _ ↦ 1) (fun _ ↦ 1 - ε)

/-- Restricted unit-normalized Stackelberg gap promise problem
`GapStackelberg_{unit,1S}^∘(1, 1 - ε)` over unit-bounded games with one-sided follower types
(`t_A = 0`) and three follower actions (`n_B = 2`). -/
noncomputable def gapStackelbergUnitOneSided (mode : StackelbergTieBreak) (ε : ℝ) :
    PromiseProblem RatBayesianGame :=
  (gapStackelberg mode ε).restrict
    {G | G.IsUnitBounded ∧ G.HasOneSidedFollowerTypes ∧ G.HasThreeFollowerActions}

/-- **Thresholded Stackelberg gap promise problem** `GapStackelbergThresh^∘(ε)` over pairs
`(G, V)` with `V > 0`: yes-instances satisfy `V_Stack^∘(G) ≥ V`, and no-instances satisfy
`V_Stack^∘(G) ≤ (1 - ε) * V` and `ε > 0`. -/
noncomputable def gapStackelbergThresh (mode : StackelbergTieBreak) (ε : ℝ) :
    PromiseProblem (RatBayesianGame × ℚ) :=
  (PromiseProblem.gapMax (fun p : RatBayesianGame × ℚ ↦ p.1.stackelbergValue mode)
    (fun p ↦ (p.2 : ℝ)) (fun p ↦ (1 - ε) * (p.2 : ℝ))).restrict {p | 0 < p.2}

/-- Restricted thresholded Stackelberg gap promise problem over unit-bounded, one-sided,
three-follower-action rational games. -/
noncomputable def gapStackelbergThreshUnitOneSided (mode : StackelbergTieBreak) (ε : ℝ) :
    PromiseProblem (RatBayesianGame × ℚ) :=
  (gapStackelbergThresh mode ε).restrict
    {p | p.1.IsUnitBounded ∧ p.1.HasOneSidedFollowerTypes ∧ p.1.HasThreeFollowerActions}

/-- Membership characterization for yes-instances of `gapStackelberg`. -/
theorem mem_yes_gapStackelberg {mode : StackelbergTieBreak} {ε : ℝ} {G : RatBayesianGame} :
    G ∈ (gapStackelberg mode ε).yes ↔ 1 ≤ G.stackelbergValue mode :=
  Iff.rfl

/-- Membership characterization for no-instances of `gapStackelberg`. -/
theorem mem_no_gapStackelberg {mode : StackelbergTieBreak} {ε : ℝ} {G : RatBayesianGame} :
    G ∈ (gapStackelberg mode ε).no ↔ G.stackelbergValue mode ≤ 1 - ε ∧ 0 < ε := by
  simp only [gapStackelberg, PromiseProblem.mem_no_gapMax]
  constructor
  · rintro ⟨hle, hlt⟩; exact ⟨hle, by linarith⟩
  · rintro ⟨hle, hpos⟩; exact ⟨hle, by linarith⟩

/-- Membership characterization for yes-instances of `gapStackelbergThresh`. -/
theorem mem_yes_gapStackelbergThresh {mode : StackelbergTieBreak} {ε : ℝ}
    {p : RatBayesianGame × ℚ} :
    p ∈ (gapStackelbergThresh mode ε).yes ↔ (p.2 : ℝ) ≤ p.1.stackelbergValue mode ∧ 0 < p.2 :=
  Iff.rfl

/-- Membership characterization for no-instances of `gapStackelbergThresh`. -/
theorem mem_no_gapStackelbergThresh {mode : StackelbergTieBreak} {ε : ℝ}
    {p : RatBayesianGame × ℚ} :
    p ∈ (gapStackelbergThresh mode ε).no ↔
      p.1.stackelbergValue mode ≤ (1 - ε) * (p.2 : ℝ) ∧ 0 < ε ∧ 0 < p.2 := by
  simp only [gapStackelbergThresh, PromiseProblem.no_restrict, Set.mem_inter_iff,
    PromiseProblem.mem_no_gapMax, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hle, hlt⟩, hp⟩
    have hp_real : (0 : ℝ) < (p.2 : ℝ) := Rat.cast_pos.mpr hp
    have hε : 0 < ε := by nlinarith
    exact ⟨hle, hε, hp⟩
  · rintro ⟨hle, hε, hp⟩
    have hp_real : (0 : ℝ) < (p.2 : ℝ) := Rat.cast_pos.mpr hp
    exact ⟨⟨hle, by nlinarith⟩, hp⟩

/-- Membership characterization for yes-instances of `gapStackelbergUnitOneSided`. -/
theorem mem_yes_gapStackelbergUnitOneSided {mode : StackelbergTieBreak} {ε : ℝ}
    {G : RatBayesianGame} :
    G ∈ (gapStackelbergUnitOneSided mode ε).yes ↔
      1 ≤ G.stackelbergValue mode ∧
        G.IsUnitBounded ∧ G.HasOneSidedFollowerTypes ∧ G.HasThreeFollowerActions := by
  simp [gapStackelbergUnitOneSided, mem_yes_gapStackelberg]

/-- Membership characterization for no-instances of `gapStackelbergUnitOneSided`. -/
theorem mem_no_gapStackelbergUnitOneSided {mode : StackelbergTieBreak} {ε : ℝ}
    {G : RatBayesianGame} :
    G ∈ (gapStackelbergUnitOneSided mode ε).no ↔
      (G.stackelbergValue mode ≤ 1 - ε ∧ 0 < ε) ∧
        G.IsUnitBounded ∧ G.HasOneSidedFollowerTypes ∧ G.HasThreeFollowerActions := by
  simp [gapStackelbergUnitOneSided, mem_no_gapStackelberg]

/-- Membership characterization for yes-instances of `gapStackelbergThreshUnitOneSided`. -/
theorem mem_yes_gapStackelbergThreshUnitOneSided {mode : StackelbergTieBreak} {ε : ℝ}
    {p : RatBayesianGame × ℚ} :
    p ∈ (gapStackelbergThreshUnitOneSided mode ε).yes ↔
      ((p.2 : ℝ) ≤ p.1.stackelbergValue mode ∧ 0 < p.2) ∧
        p.1.IsUnitBounded ∧ p.1.HasOneSidedFollowerTypes ∧ p.1.HasThreeFollowerActions := by
  simp [gapStackelbergThreshUnitOneSided, mem_yes_gapStackelbergThresh]

/-- Membership characterization for no-instances of `gapStackelbergThreshUnitOneSided`. -/
theorem mem_no_gapStackelbergThreshUnitOneSided {mode : StackelbergTieBreak} {ε : ℝ}
    {p : RatBayesianGame × ℚ} :
    p ∈ (gapStackelbergThreshUnitOneSided mode ε).no ↔
      (p.1.stackelbergValue mode ≤ (1 - ε) * (p.2 : ℝ) ∧ 0 < ε ∧ 0 < p.2) ∧
        p.1.IsUnitBounded ∧ p.1.HasOneSidedFollowerTypes ∧ p.1.HasThreeFollowerActions := by
  simp [gapStackelbergThreshUnitOneSided, mem_no_gapStackelbergThresh]

end GapProblems

section FiveOccCounts

private lemma sum_map_count_vars {V : Type*} [DecidableEq V] (ψ : CNF V) (v : V) :
    (ψ.map fun c ↦ (c.map Prod.fst).count v).sum = ψ.vars.count v := by
  induction ψ with
  | nil => rfl
  | cons c rest ih => simp [CNF.vars, List.map_append, List.count_append, ih]

private lemma sum_count_eq_length_of_nodup {α : Type*} [DecidableEq α] :
    ∀ (L : List α) (xs : List α), L.Nodup → (∀ x ∈ xs, x ∈ L) →
      (L.map fun x ↦ xs.count x).sum = xs.length := by
  intro L xs hnodup hmem
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hy : y ∈ L := hmem y List.mem_cons_self
    have hys : ∀ x ∈ ys, x ∈ L := fun x hx ↦ hmem x (List.mem_cons_of_mem y hx)
    have hstep : (L.map fun x ↦ (y :: ys).count x).sum =
        (L.map fun x ↦ if x = y then 1 else 0).sum + (L.map fun x ↦ ys.count x).sum := by
      clear ih hys hy hnodup hmem
      induction L with
      | nil => simp
      | cons a rest ihL =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons,
          List.sum_cons, ihL]
        simp only [List.count_cons, beq_iff_eq]
        by_cases ha : a = y
        · subst ha; simp only [ite_true]; omega
        · have ha' : y ≠ a := fun h ↦ ha h.symm
          simp only [ha, ha', ↓reduceIte]; omega
    have hind : (L.map fun x ↦ if x = y then 1 else 0).sum = 1 := by
      clear hys hstep ih hmem
      induction L with
      | nil => exact False.elim (List.not_mem_nil hy)
      | cons a rest ihL =>
        rw [List.nodup_cons] at hnodup
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.1 hy with rfl | hyrest
        · have hrest0 : (rest.map fun x ↦ if x = y then 1 else 0).sum = 0 := by
            have hz : rest.map (fun x ↦ if x = y then 1 else 0) = List.replicate rest.length 0 :=
              List.ext_getElem (by simp) fun k hk _ ↦ by
                have hk' : k < rest.length := by simpa using hk
                have hne : rest[k] ≠ y := fun h ↦ hnodup.1 (h ▸ List.getElem_mem hk')
                simp [hne]
            rw [hz, List.sum_replicate, smul_eq_mul, mul_zero]
          simp [hrest0]
        · have hay : a ≠ y := fun h ↦ hnodup.1 (h ▸ hyrest)
          simp [hay, ihL hnodup.2 hyrest]
    rw [hstep, hind, ih hys, List.length_cons, add_comm]

/-- **Variable–clause count identity and occurrence bound** for nonempty `E3SAT-5` formulas:
1. `n_φ ≥ 1` and `5 n_φ = 3 m_φ`, where `n_φ = (CNF.distinctVars φ).length` and `m_φ = φ.length`.
2. For any variable-index subset `B ⊆ Fin n_φ`, at most `5 |B|` clauses contain a variable in
   `{(CNF.distinctVars φ)[i] | i ∈ B}`. -/
theorem fiveOcc_distinctVars_card_and_bound {φ : CNF ℕ}
    (h5 : IsExactThreeSATFiveOcc φ) (hne : 0 < φ.length) :
    (0 < (CNF.distinctVars φ).length ∧ 5 * (CNF.distinctVars φ).length = 3 * φ.length) ∧
      ∀ B : Finset (Fin (CNF.distinctVars φ).length),
        (Finset.univ.filter fun j : Fin φ.length ↦
          ∃ i ∈ B, ∃ l ∈ φ[j.val], l.1 = (CNF.distinctVars φ)[i.val]).card ≤ 5 * B.card := by
  have h5_iff := (isExactThreeSATFiveOcc_iff.mp h5)
  have hlen_vars : φ.vars.length = 3 * φ.length := by
    rw [CNF.length_vars]
    have hmap : φ.map List.length = List.replicate φ.length 3 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        have hi' : i < φ.length := by simpa using hi
        simp only [List.getElem_map, List.getElem_replicate]
        exact (h5_iff.1 (φ[i]) (List.getElem_mem hi')).length_eq
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_comm]
  have hsum : ((CNF.distinctVars φ).map fun v ↦ φ.vars.count v).sum = φ.vars.length :=
    sum_count_eq_length_of_nodup (CNF.distinctVars φ) φ.vars (CNF.nodup_distinctVars φ)
      fun v hv ↦ CNF.mem_distinctVars.mpr hv
  have hmap5 : ((CNF.distinctVars φ).map fun v ↦ φ.vars.count v) =
      List.replicate (CNF.distinctVars φ).length 5 :=
    List.ext_getElem (by simp) fun i hi _ ↦ by
      have hi' : i < (CNF.distinctVars φ).length := by simpa using hi
      simp only [List.getElem_map, List.getElem_replicate]
      exact h5_iff.2 _ (CNF.mem_distinctVars.mp (List.getElem_mem hi'))
  rw [hmap5, List.sum_replicate, smul_eq_mul, mul_comm, hlen_vars] at hsum
  have hn_pos : 0 < (CNF.distinctVars φ).length := by omega
  refine ⟨⟨hn_pos, hsum⟩, fun B ↦ ?_⟩
  have hsub : (Finset.univ.filter fun j : Fin φ.length ↦
      ∃ i ∈ B, ∃ l ∈ φ[j.val], l.1 = (CNF.distinctVars φ)[i.val]) ⊆
      B.biUnion fun i ↦ Finset.univ.filter fun j : Fin φ.length ↦
        ∃ l ∈ φ[j.val], l.1 = (CNF.distinctVars φ)[i.val] := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨i, hi, hl⟩ := hj.2
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hl⟩⟩
  refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
  calc
    ∑ i ∈ B, (Finset.univ.filter fun j : Fin φ.length ↦
        ∃ l ∈ φ[j.val], l.1 = (CNF.distinctVars φ)[i.val]).card
      ≤ ∑ _i ∈ B, 5 := Finset.sum_le_sum fun i _ ↦ ?_
    _ = 5 * B.card := by simp [mul_comm]
  let v := (CNF.distinctVars φ)[i.val]
  have hv_cnt : φ.vars.count v = 5 :=
    h5_iff.2 v (CNF.mem_distinctVars.mp (List.getElem_mem i.isLt))
  have hsum_map : ∀ (ψ : CNF ℕ),
      ∑ j : Fin ψ.length, (ψ[j.val].map Prod.fst).count v =
        (ψ.map fun c ↦ (c.map Prod.fst).count v).sum := by
    intro ψ
    induction ψ with
    | nil => simp
    | cons c rest ih => simp [Fin.sum_univ_succ, ih]
  have hsum_j : ∑ j : Fin φ.length, (φ[j.val].map Prod.fst).count v = 5 := by
    rw [hsum_map, sum_map_count_vars, hv_cnt]
  rw [← hsum_j]
  calc
    (Finset.univ.filter fun j : Fin φ.length ↦ ∃ l ∈ φ[j.val], l.1 = v).card
      = ∑ j ∈ Finset.univ.filter (fun j : Fin φ.length ↦ ∃ l ∈ φ[j.val], l.1 = v), 1 := by simp
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin φ.length ↦ ∃ l ∈ φ[j.val], l.1 = v),
          (φ[j.val].map Prod.fst).count v := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Finset.mem_filter] at hj
        obtain ⟨l, hl, hlv⟩ := hj.2
        exact List.count_pos_iff.mpr (List.mem_map.mpr ⟨l, hl, hlv⟩)
    _ ≤ ∑ j : Fin φ.length, (φ[j.val].map Prod.fst).count v :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

end FiveOccCounts

section Reduction

/-- Trivial `1 × 1 × 1 × 3` zero-payoff canonical rational Bayesian game used as the degenerate
reduction target and non-vacuity no-instance witness. -/
def trivialZeroGame : RatBayesianGame where
  leaderTypesMinusOne := 0
  followerTypesMinusOne := 0
  leaderActionsMinusOne := 0
  followerActionsMinusOne := 2
  prior _ _ := 1
  leaderPayoff _ _ _ _ := 0
  followerPayoff _ _ _ _ := 0
  prior_nonneg _ _ := zero_le_one
  sum_prior_eq_one := by simp

theorem trivialZeroGame_isUnitBounded : trivialZeroGame.IsUnitBounded := by
  rw [RatBayesianGame.isUnitBounded_iff]
  exact ⟨fun _ _ _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ _ _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩

theorem trivialZeroGame_hasOneSidedFollowerTypes : trivialZeroGame.HasOneSidedFollowerTypes := by
  rw [RatBayesianGame.hasOneSidedFollowerTypes_eq_iff]; rfl

theorem trivialZeroGame_hasThreeFollowerActions : trivialZeroGame.HasThreeFollowerActions := by
  rw [RatBayesianGame.hasThreeFollowerActions_iff]; rfl

theorem trivialZeroGame_stackelbergValue (mode : StackelbergTieBreak) :
    trivialZeroGame.stackelbergValue mode = 0 := by
  rw [RatBayesianGame.stackelbergValue_eq]
  have hge := (RatBayesianGame.stackelbergValue_mem_Icc_of_isUnitBounded
    trivialZeroGame_isUnitBounded mode).1
  rw [RatBayesianGame.stackelbergValue_eq] at hge
  refine le_antisymm ?_ hge
  have hle_opt : optStackelbergValue trivialZeroGame.toRealGame ≤ 0 := by
    refine optStackelbergValue_le_of_forall fun π ↦ ?_
    refine csSup_le ?_ ?_
    · obtain ⟨β₀, hβ₀⟩ := followerBestResponseRules_nonempty trivialZeroGame.toRealGame π
      exact ⟨expectedLeaderPayoff trivialZeroGame.toRealGame π β₀, β₀, hβ₀, rfl⟩
    · rintro _ ⟨β, _, rfl⟩
      rw [expectedLeaderPayoff_eq]
      refine Finset.sum_nonpos fun θB _ ↦ ?_
      rw [condLeaderPayoff_eq]
      refine Finset.sum_nonpos fun θA _ ↦ ?_
      have hz : ∑ a, (π θA).weights a * trivialZeroGame.toRealGame.leaderPayoff θA θB a (β θB) =
          0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        rw [RatBayesianGame.toRealGame_leaderPayoff]
        simp [trivialZeroGame]
      rw [hz, mul_zero]
  cases mode with
  | optimistic => exact hle_opt
  | pessimistic =>
    exact (pessStackelbergValue_le_optStackelbergValue trivialZeroGame.toRealGame).trans hle_opt

private lemma sum_prior_nontrivial {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ∑ k ∈ Finset.range (n + m - 1 + 1),
      (if k < n then (9 : ℚ) / (10 * n) else (1 : ℚ) / (10 * m)) = 1 := by
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + m), Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range n,
      (if k < n then (9 : ℚ) / (10 * n) else (1 : ℚ) / (10 * m)) = (9 : ℚ) / 10 := by
    have hcong : ∑ k ∈ Finset.range n,
        (if k < n then (9 : ℚ) / (10 * n) else (1 : ℚ) / (10 * m)) =
        ∑ _k ∈ Finset.range n, (9 : ℚ) / (10 * n) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hcong, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp
  have h2 : ∑ k ∈ Finset.range m,
      (if n + k < n then (9 : ℚ) / (10 * n) else (1 : ℚ) / (10 * m)) = (1 : ℚ) / 10 := by
    have hcong : ∑ k ∈ Finset.range m,
        (if n + k < n then (9 : ℚ) / (10 * n) else (1 : ℚ) / (10 * m)) =
        ∑ _k ∈ Finset.range m, (1 : ℚ) / (10 * m) :=
      Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hcong, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  rw [h1, h2]
  norm_num

/-- **Gap-preserving reduction `φ ↦ G_φ`** mapping a `CNF ℕ` formula to a canonical rational
two-player Bayesian game with one leader type (`t_A = 0`) and three follower actions (`n_B = 2`),
parameterized by rational gap parameter `δ`. -/
def reductionGame (δ : ℚ) (φ : CNF ℕ) : RatBayesianGame where
  leaderTypesMinusOne := 0
  followerTypesMinusOne :=
    if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 0
    else (CNF.distinctVars φ).length + φ.length - 1
  leaderActionsMinusOne :=
    if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 0
    else 2 * (CNF.distinctVars φ).length - 1
  followerActionsMinusOne := 2
  prior _ θB :=
    if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 1
    else if θB.val < (CNF.distinctVars φ).length then
      (9 : ℚ) / (10 * (CNF.distinctVars φ).length)
    else (1 : ℚ) / (10 * φ.length)
  leaderPayoff _ θB _ b :=
    if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 0
    else if θB.val < (CNF.distinctVars φ).length then (if b.val < 2 then 1 else 0)
    else (if b.val = 0 then 1 else 0)
  followerPayoff _ θB a b :=
    if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 0
    else
      let τ : ℚ := (1 - δ) / ((CNF.distinctVars φ).length : ℚ)
      if θB.val < (CNF.distinctVars φ).length then
        if (b.val = 0 ∧ a.val = 2 * θB.val) ∨ (b.val = 1 ∧ a.val = 2 * θB.val + 1) then 1
        else if b.val = 2 then τ else 0
      else
        if b.val = 0 ∧ ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈
            φ.getD (θB.val - (CNF.distinctVars φ).length) [] then 1
        else if b.val = 2 then τ else 0
  prior_nonneg _ θB := by split_ifs <;> positivity
  sum_prior_eq_one := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rw [Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦
        if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then (1 : ℚ)
        else if k < (CNF.distinctVars φ).length then
          (9 : ℚ) / (10 * (CNF.distinctVars φ).length)
        else (1 : ℚ) / (10 * φ.length))]
    by_cases h : (CNF.distinctVars φ).length = 0 ∨ φ.length = 0
    · simp only [h, ↓reduceIte]; norm_num
    · have hn : 0 < (CNF.distinctVars φ).length := Nat.pos_of_ne_zero fun h0 ↦ h (Or.inl h0)
      have hm : 0 < φ.length := Nat.pos_of_ne_zero fun h0 ↦ h (Or.inr h0)
      have hite :
          (if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then 0
            else (CNF.distinctVars φ).length + φ.length - 1) =
          (CNF.distinctVars φ).length + φ.length - 1 := by simp only [h, ↓reduceIte]
      rw [hite]
      have hcong :
          ∑ x ∈ Finset.range ((CNF.distinctVars φ).length + φ.length - 1 + 1),
            (if (CNF.distinctVars φ).length = 0 ∨ φ.length = 0 then (1 : ℚ)
              else if x < (CNF.distinctVars φ).length then
                (9 : ℚ) / (10 * (CNF.distinctVars φ).length)
              else (1 : ℚ) / (10 * φ.length)) =
          ∑ x ∈ Finset.range ((CNF.distinctVars φ).length + φ.length - 1 + 1),
            (if x < (CNF.distinctVars φ).length then
              (9 : ℚ) / (10 * (CNF.distinctVars φ).length)
            else (1 : ℚ) / (10 * φ.length)) :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [h, ↓reduceIte]
      rw [hcong]
      exact sum_prior_nontrivial hn hm

theorem reductionGame_hasOneSidedFollowerTypes (δ : ℚ) (φ : CNF ℕ) :
    (reductionGame δ φ).HasOneSidedFollowerTypes := by
  rw [RatBayesianGame.hasOneSidedFollowerTypes_eq_iff]; rfl

theorem reductionGame_hasThreeFollowerActions (δ : ℚ) (φ : CNF ℕ) :
    (reductionGame δ φ).HasThreeFollowerActions := by
  rw [RatBayesianGame.hasThreeFollowerActions_iff]; rfl

theorem reductionGame_isUnitBounded {δ : ℚ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (φ : CNF ℕ) :
    (reductionGame δ φ).IsUnitBounded := by
  rw [RatBayesianGame.isUnitBounded_iff]
  by_cases h : (CNF.distinctVars φ).length = 0 ∨ φ.length = 0
  · refine ⟨fun _ _ _ _ ↦ ?_, fun _ _ _ _ ↦ ?_⟩
    · simp only [reductionGame, h, ↓reduceIte]; norm_num
    · simp only [reductionGame, h, ↓reduceIte]; norm_num
  · have hn : (1 : ℚ) ≤ ((CNF.distinctVars φ).length : ℚ) := by
      have : 1 ≤ (CNF.distinctVars φ).length := Nat.pos_of_ne_zero fun h0 ↦ h (Or.inl h0)
      exact_mod_cast this
    have hτ0 : (0 : ℚ) ≤ (1 - δ) / ((CNF.distinctVars φ).length : ℚ) :=
      div_nonneg (by linarith) (by linarith)
    have hτ1 : (1 - δ) / ((CNF.distinctVars φ).length : ℚ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    refine ⟨fun _ θB _ b ↦ ?_, fun _ θB a b ↦ ?_⟩
    · simp only [reductionGame, h, ↓reduceIte]
      by_cases hθB : θB.val < (CNF.distinctVars φ).length
      · simp only [hθB, ↓reduceIte]
        by_cases hb : b.val < 2 <;> simp [hb]
      · simp only [hθB, ↓reduceIte]
        by_cases hb : b.val = 0 <;> simp [hb]
    · simp only [reductionGame, h, ↓reduceIte]
      by_cases hθB : θB.val < (CNF.distinctVars φ).length
      · simp only [hθB, ↓reduceIte]
        by_cases h1 : (b.val = 0 ∧ a.val = 2 * θB.val) ∨ (b.val = 1 ∧ a.val = 2 * θB.val + 1)
        · simp only [h1, ↓reduceIte]; norm_num
        · simp only [h1, ↓reduceIte]
          by_cases hb2 : b.val = 2
          · simp [hb2, hτ0, hτ1]
          · simp [hb2]
      · simp only [hθB, ↓reduceIte]
        by_cases h1 : b.val = 0 ∧ ((CNF.distinctVars φ).getD (a.val / 2) 0,
            decide (a.val % 2 = 0)) ∈ φ.getD (θB.val - (CNF.distinctVars φ).length) []
        · simp only [h1]; norm_num
        · simp only [h1]
          by_cases hb2 : b.val = 2
          · simp [hb2, hτ0, hτ1]
          · simp [hb2]

theorem reductionGame_nontrivial_dims {δ : ℚ} {φ : CNF ℕ}
    (hn : 0 < (CNF.distinctVars φ).length) (hm : 0 < φ.length) :
    (reductionGame δ φ).leaderTypesMinusOne = 0 ∧
      (reductionGame δ φ).followerTypesMinusOne + 1 = (CNF.distinctVars φ).length + φ.length ∧
      (reductionGame δ φ).leaderActionsMinusOne + 1 = 2 * (CNF.distinctVars φ).length ∧
      (reductionGame δ φ).followerActionsMinusOne = 2 := by
  have hcond : ¬ ((CNF.distinctVars φ).length = 0 ∨ φ.length = 0) := by omega
  simp only [reductionGame, hcond, ↓reduceIte]
  refine ⟨trivial, by omega, by omega, trivial⟩

theorem reductionGame_toReal_nontrivial {δ : ℚ} {φ : CNF ℕ}
    (hn : 0 < (CNF.distinctVars φ).length) (hm : 0 < φ.length) :
    let G := (reductionGame δ φ).toRealGame
    (∀ θA θB, G.prior θA θB =
        if θB.val < (CNF.distinctVars φ).length then
          (9 : ℝ) / (10 * (CNF.distinctVars φ).length)
        else (1 : ℝ) / (10 * φ.length)) ∧
      (∀ θA θB a b, G.leaderPayoff θA θB a b =
        if θB.val < (CNF.distinctVars φ).length then (if b.val < 2 then (1 : ℝ) else 0)
        else (if b.val = 0 then (1 : ℝ) else 0)) ∧
      (∀ θA θB a b, G.followerPayoff θA θB a b =
        let τ : ℝ := (1 - (δ : ℝ)) / (CNF.distinctVars φ).length
        if θB.val < (CNF.distinctVars φ).length then
          if (b.val = 0 ∧ a.val = 2 * θB.val) ∨ (b.val = 1 ∧ a.val = 2 * θB.val + 1) then
            (1 : ℝ)
          else if b.val = 2 then τ else 0
        else
          if b.val = 0 ∧ ((CNF.distinctVars φ).getD (a.val / 2) 0, decide (a.val % 2 = 0)) ∈
              φ.getD (θB.val - (CNF.distinctVars φ).length) [] then (1 : ℝ)
          else if b.val = 2 then τ else 0) := by
  have hcond : ¬ ((CNF.distinctVars φ).length = 0 ∨ φ.length = 0) := by omega
  intro G
  refine ⟨fun θA θB ↦ ?_, fun θA θB a b ↦ ?_, fun θA θB a b ↦ ?_⟩
  · dsimp only [G]
    rw [RatBayesianGame.toRealGame_prior]
    simp only [reductionGame, hcond, ↓reduceIte, apply_ite (Rat.cast (K := ℝ))]
    push_cast
    rfl
  · dsimp only [G]
    rw [RatBayesianGame.toRealGame_leaderPayoff]
    simp only [reductionGame, hcond, ↓reduceIte, apply_ite (Rat.cast (K := ℝ)), Rat.cast_one,
      Rat.cast_zero]
  · dsimp only [G]
    rw [RatBayesianGame.toRealGame_followerPayoff]
    simp only [reductionGame, hcond, ↓reduceIte, apply_ite (Rat.cast (K := ℝ))]
    push_cast
    rfl

end Reduction

section PolyTime

private noncomputable def ntPriorList (φ : CNF ℕ) : List ℚ :=
  (List.range 1).flatMap fun _ ↦
    (List.range ((CNF.distinctVars φ).length + φ.length)).map fun θB ↦
      if decide (θB < (CNF.distinctVars φ).length) then
        (9 : ℚ) / (10 * ((CNF.distinctVars φ).length : ℚ))
      else (1 : ℚ) / (10 * (φ.length : ℚ))

private noncomputable def ntLeaderPayoffList (φ : CNF ℕ) : List ℚ :=
  (List.range 1).flatMap fun _ ↦
    (List.range ((CNF.distinctVars φ).length + φ.length)).flatMap fun θB ↦
      (List.range (2 * (CNF.distinctVars φ).length)).flatMap fun _ ↦
        (List.range 3).map fun b ↦
          if decide (θB < (CNF.distinctVars φ).length) then (if decide (b < 2) then 1 else 0)
          else (if decide (b = 0) then 1 else 0)

private noncomputable def ntFollowerPayoffList (δ : ℚ) (φ : CNF ℕ) : List ℚ :=
  (List.range 1).flatMap fun _ ↦
    (List.range ((CNF.distinctVars φ).length + φ.length)).flatMap fun θB ↦
      (List.range (2 * (CNF.distinctVars φ).length)).flatMap fun a ↦
        (List.range 3).map fun b ↦
          let τ : ℚ := (1 - δ) / ((CNF.distinctVars φ).length : ℚ)
          if decide (θB < (CNF.distinctVars φ).length) then
            if (decide (b = 0) && decide (a = 2 * θB)) ||
                (decide (b = 1) && decide (a = 2 * θB + 1)) then 1
            else if decide (b = 2) then τ else 0
          else
            if decide (b = 0) &&
                decide (((CNF.distinctVars φ).getD (a / 2) 0, decide (a % 2 = 0)) ∈
                  φ.getD (θB - (CNF.distinctVars φ).length) []) then 1
            else if decide (b = 2) then τ else 0

private noncomputable def reductionReprExplicit (δ : ℚ) (φ : CNF ℕ) : RatBayesianGameRepr :=
  if decide ((CNF.distinctVars φ).length = 0 ∨ φ.length = 0) then trivialZeroGame.toRepr
  else
    ((0, (CNF.distinctVars φ).length + φ.length - 1, 2 * (CNF.distinctVars φ).length - 1, 2),
      (ntPriorList φ, ntLeaderPayoffList φ, ntFollowerPayoffList δ φ))

private lemma flatMap_congr_mem {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g :=
  congrArg List.flatten (List.map_congr_left h)

private lemma toRepr_reductionGame_eq (δ : ℚ) (φ : CNF ℕ) :
    (reductionGame δ φ).toRepr = reductionReprExplicit δ φ := by
  unfold reductionReprExplicit
  by_cases h : (CNF.distinctVars φ).length = 0 ∨ φ.length = 0
  · simp only [↓reduceIte, RatBayesianGame.toRepr_eq, RatBayesianGame.priorList_eq,
      RatBayesianGame.payoffTableList_eq, reductionGame, trivialZeroGame, h, Nat.zero_add]
    rfl
  · have hdec : decide ((CNF.distinctVars φ).length = 0 ∨ φ.length = 0) = false :=
      decide_eq_false h
    simp only [hdec, Bool.false_eq_true, ↓reduceIte]
    have hn : 0 < (CNF.distinctVars φ).length := Nat.pos_of_ne_zero fun h0 ↦ h (Or.inl h0)
    have hm : 0 < φ.length := Nat.pos_of_ne_zero fun h0 ↦ h (Or.inr h0)
    have htB : (CNF.distinctVars φ).length + φ.length - 1 + 1 =
        (CNF.distinctVars φ).length + φ.length := by omega
    have hmA : 2 * (CNF.distinctVars φ).length - 1 + 1 = 2 * (CNF.distinctVars φ).length := by
      omega
    rw [RatBayesianGame.toRepr_eq, RatBayesianGame.priorList_eq,
      RatBayesianGame.payoffTableList_eq, RatBayesianGame.payoffTableList_eq]
    simp only [reductionGame, h, ↓reduceIte, htB, hmA, Nat.zero_add]
    refine congrArg (Prod.mk _) (congrArg₂ Prod.mk ?_ (congrArg₂ Prod.mk ?_ ?_))
    · rw [ntPriorList]
      refine flatMap_congr_mem fun θA hθA ↦ ?_
      have hA : θA < 1 := List.mem_range.mp hθA
      refine List.map_congr_left fun θB hθB ↦ ?_
      have hB : θB < (CNF.distinctVars φ).length + φ.length := List.mem_range.mp hθB
      simp [hA, hB]
    · rw [ntLeaderPayoffList]
      refine flatMap_congr_mem fun θA hθA ↦ ?_
      have hA : θA < 1 := List.mem_range.mp hθA
      refine flatMap_congr_mem fun θB hθB ↦ ?_
      have hB : θB < (CNF.distinctVars φ).length + φ.length := List.mem_range.mp hθB
      refine flatMap_congr_mem fun a ha ↦ ?_
      have ha' : a < 2 * (CNF.distinctVars φ).length := List.mem_range.mp ha
      refine List.map_congr_left fun b hb ↦ ?_
      have hb' : b < 3 := List.mem_range.mp hb
      simp [hA, hB, ha', hb']
    · rw [ntFollowerPayoffList]
      refine flatMap_congr_mem fun θA hθA ↦ ?_
      have hA : θA < 1 := List.mem_range.mp hθA
      refine flatMap_congr_mem fun θB hθB ↦ ?_
      have hB : θB < (CNF.distinctVars φ).length + φ.length := List.mem_range.mp hθB
      refine flatMap_congr_mem fun a ha ↦ ?_
      have ha' : a < 2 * (CNF.distinctVars φ).length := List.mem_range.mp ha
      refine List.map_congr_left fun b hb ↦ ?_
      have hb' : b < 3 := List.mem_range.mp hb
      simp [hA, hB, ha', hb']

private theorem computableInPolyTime_numDistinctVars :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ (CNF.distinctVars φ).length) encCNF encUnary :=
  (ComputableInPolyTime.length_list encNat).comp (CNF.computableInPolyTime_distinctVars encNat)

private theorem computableInPolyTime_numClauses :
    ComputableInPolyTime (fun φ : CNF ℕ ↦ φ.length) encCNF encUnary :=
  CNF.computableInPolyTime_length ComputableInPolyTime.id'

private theorem computableInPolyTime_range_varPlusClause :
    ComputableInPolyTime
      (fun p : CNF ℕ × ℕ ↦ List.range ((CNF.distinctVars p.1).length + p.1.length))
      (encPair encCNF encUnary) (encList encUnary) :=
  ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_add'
      (computableInPolyTime_numDistinctVars.comp
        (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
      (computableInPolyTime_numClauses.comp
        (ComputableInPolyTime.fst' ComputableInPolyTime.id')))

private theorem computableInPolyTime_range_twoMulVar :
    ComputableInPolyTime
      (fun p : (CNF ℕ × ℕ) × ℕ ↦ List.range (2 * (CNF.distinctVars p.1.1).length))
      (encPair (encPair encCNF encUnary) encUnary) (encList encUnary) :=
  ComputableInPolyTime.range.comp
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (computableInPolyTime_numDistinctVars.comp
        (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id'))))

private theorem computableInPolyTime_ntPriorList :
    ComputableInPolyTime ntPriorList encCNF (encList encRat) := by
  unfold ntPriorList
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 1)) ?_
  refine ComputableInPolyTime.mapWithInput computableInPolyTime_range_varPlusClause ?_
  have hφ : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.1.1)
      (encPair (encPair encCNF encUnary) encUnary) encCNF :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hθB : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.2)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hn : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ (CNF.distinctVars p.1.1).length)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    computableInPolyTime_numDistinctVars.comp hφ
  have hm : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦ p.1.1.length)
      (encPair (encPair encCNF encUnary) encUnary) encUnary :=
    computableInPolyTime_numClauses.comp hφ
  have hcond : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦
      decide (p.2 < (CNF.distinctVars p.1.1).length))
      (encPair (encPair encCNF encUnary) encUnary) encBool :=
    ComputableInPolyTime.unary_lt' hθB hn
  have hbr1 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦
      (9 : ℚ) / (10 * ((CNF.distinctVars p.1.1).length : ℚ)))
      (encPair (encPair encCNF encUnary) encUnary) encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 9)
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 10)
        (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn)))
  have hbr2 : ComputableInPolyTime (fun p : (CNF ℕ × ℕ) × ℕ ↦
      (1 : ℚ) / (10 * (p.1.1.length : ℚ)))
      (encPair (encPair encCNF encUnary) encUnary) encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 10)
        (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hm)))
  exact ComputableInPolyTime.ite hcond hbr1 hbr2

private theorem computableInPolyTime_ntLeaderPayoffList :
    ComputableInPolyTime ntLeaderPayoffList encCNF (encList encRat) := by
  unfold ntLeaderPayoffList
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 1)) ?_
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_range_varPlusClause ?_
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_range_twoMulVar ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  have hφ : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary) encCNF :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have hθB : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
      encUnary :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have hb : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
      encUnary :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hn : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ (CNF.distinctVars p.1.1.1.1).length)
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
      encUnary :=
    computableInPolyTime_numDistinctVars.comp hφ
  have hb0 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 0))
      (encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary)
      encBool :=
    ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_to_binary.comp hb)
      (ComputableInPolyTime.const 0)
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hθB hn)
    (ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hb (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))
    (ComputableInPolyTime.ite hb0 (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 0))

private theorem computableInPolyTime_ntFollowerPayoffList (δ : ℚ) :
    ComputableInPolyTime (ntFollowerPayoffList δ) encCNF (encList encRat) := by
  unfold ntFollowerPayoffList
  refine ComputableInPolyTime.flatMapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 1)) ?_
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_range_varPlusClause ?_
  refine ComputableInPolyTime.flatMapWithInput computableInPolyTime_range_twoMulVar ?_
  refine ComputableInPolyTime.mapWithInput
    (ComputableInPolyTime.const (encOut := encList encUnary) (List.range 3)) ?_
  let encCtx := encPair (encPair (encPair (encPair encCNF encUnary) encUnary) encUnary) encUnary
  have hφ : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.1.1)
      encCtx encCNF :=
    ComputableInPolyTime.fst' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' (ComputableInPolyTime.fst' ComputableInPolyTime.id')))
  have hθB : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.1.2)
      encCtx encUnary :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.fst'
      (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
  have ha : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2)
      encCtx encUnary :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.fst' ComputableInPolyTime.id')
  have hb : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2)
      encCtx encUnary :=
    ComputableInPolyTime.snd' ComputableInPolyTime.id'
  have hn : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ (CNF.distinctVars p.1.1.1.1).length)
      encCtx encUnary :=
    computableInPolyTime_numDistinctVars.comp hφ
  have hτ : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        (1 - δ) / ((CNF.distinctVars p.1.1.1.1).length : ℚ)) encCtx encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 - δ))
      (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hn))
  have hb_bin : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.2)
      encCtx encNat :=
    ComputableInPolyTime.unary_to_binary.comp hb
  have ha_bin : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2)
      encCtx encNat :=
    ComputableInPolyTime.unary_to_binary.comp ha
  have hb0 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 0))
      encCtx encBool :=
    ComputableInPolyTime.decide_eq' hb_bin (ComputableInPolyTime.const 0)
  have hb1 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 1))
      encCtx encBool :=
    ComputableInPolyTime.decide_eq' hb_bin (ComputableInPolyTime.const 1)
  have hb2 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.2 = 2))
      encCtx encBool :=
    ComputableInPolyTime.decide_eq' hb_bin (ComputableInPolyTime.const 2)
  have ha_eq0 : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.1.2 = 2 * p.1.1.2)) encCtx encBool :=
    ComputableInPolyTime.decide_eq' ha_bin
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hθB))
  have ha_eq1 : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.1.2 = 2 * p.1.1.2 + 1)) encCtx encBool :=
    ComputableInPolyTime.decide_eq' ha_bin
      (ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hθB)
          (ComputableInPolyTime.const 1)))
  have hvar_cond : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        (decide (p.2 = 0) && decide (p.1.2 = 2 * p.1.1.2)) ||
          (decide (p.2 = 1) && decide (p.1.2 = 2 * p.1.1.2 + 1)))
      encCtx encBool :=
    ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_and' hb0 ha_eq0)
      (ComputableInPolyTime.bool_and' hb1 ha_eq1)
  have hdiv2 : ComputableInPolyTime (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ p.1.2 / 2)
      encCtx encNat :=
    ComputableInPolyTime.binary_div.comp (ha_bin.prod (ComputableInPolyTime.const 2))
  have hmod2 : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦ decide (p.1.2 % 2 = 0)) encCtx encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.binary_mod.comp (ha_bin.prod (ComputableInPolyTime.const 2)))
      (ComputableInPolyTime.const 0)
  have hlit : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        ((CNF.distinctVars p.1.1.1.1).getD (p.1.2 / 2) 0, decide (p.1.2 % 2 = 0)))
      encCtx (encPair encNat encBool) :=
    (ComputableInPolyTime.listGetD_binary 0
      ((CNF.computableInPolyTime_distinctVars encNat).comp hφ) hdiv2).prod hmod2
  have hclause : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        p.1.1.1.1.getD (p.1.1.2 - (CNF.distinctVars p.1.1.1.1).length) [])
      encCtx (encClause encNat) :=
    ComputableInPolyTime.listGetDWithInput hφ (ComputableInPolyTime.unary_sub' hθB hn) []
  have hmem : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (((CNF.distinctVars p.1.1.1.1).getD (p.1.2 / 2) 0, decide (p.1.2 % 2 = 0)) ∈
          p.1.1.1.1.getD (p.1.1.2 - (CNF.distinctVars p.1.1.1.1).length) []))
      encCtx encBool :=
    ComputableInPolyTime.decide_mem hclause hlit
  have hcl_cond : ComputableInPolyTime
      (fun p : (((CNF ℕ × ℕ) × ℕ) × ℕ) × ℕ ↦
        decide (p.2 = 0) &&
          decide (((CNF.distinctVars p.1.1.1.1).getD (p.1.2 / 2) 0, decide (p.1.2 % 2 = 0)) ∈
            p.1.1.1.1.getD (p.1.1.2 - (CNF.distinctVars p.1.1.1.1).length) []))
      encCtx encBool :=
    ComputableInPolyTime.bool_and' hb0 hmem
  exact ComputableInPolyTime.ite (ComputableInPolyTime.unary_lt' hθB hn)
    (ComputableInPolyTime.ite hvar_cond (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.ite hb2 hτ (ComputableInPolyTime.const 0)))
    (ComputableInPolyTime.ite hcl_cond (ComputableInPolyTime.const 1)
      (ComputableInPolyTime.ite hb2 hτ (ComputableInPolyTime.const 0)))

/-- **Polynomial-time computability of `reductionGame`**: for any fixed rational `δ`,
`φ ↦ reductionGame δ φ` is computable in deterministic polynomial time relative to `encCNF` and
`encRatBayesianGame`. -/
theorem computableInPolyTime_reductionGame (δ : ℚ) :
    ComputableInPolyTime (reductionGame δ) encCNF encRatBayesianGame := by
  have hrepr : ComputableInPolyTime (reductionReprExplicit δ) encCNF encRatBayesianGameRepr := by
    unfold reductionReprExplicit
    have hn := computableInPolyTime_numDistinctVars
    have hm := computableInPolyTime_numClauses
    have hc : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ decide ((CNF.distinctVars φ).length = 0 ∨ φ.length = 0))
        encCNF encBool := by
      have h1 : ComputableInPolyTime
          (fun φ : CNF ℕ ↦ decide ((CNF.distinctVars φ).length = 0)) encCNF encBool :=
        ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_to_binary.comp hn)
          (ComputableInPolyTime.const 0)
      have h2 : ComputableInPolyTime (fun φ : CNF ℕ ↦ decide (φ.length = 0)) encCNF encBool :=
        ComputableInPolyTime.decide_eq' (ComputableInPolyTime.unary_to_binary.comp hm)
          (ComputableInPolyTime.const 0)
      simpa only [Bool.decide_or] using ComputableInPolyTime.bool_or' h1 h2
    have hdims : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (0, (CNF.distinctVars φ).length + φ.length - 1,
          2 * (CNF.distinctVars φ).length - 1, 2))
        encCNF (encPair encNat (encPair encNat (encPair encNat encNat))) :=
      (ComputableInPolyTime.const 0).prod
        ((ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.unary_add' hn hm)
              (ComputableInPolyTime.const 1))).prod
          ((ComputableInPolyTime.unary_to_binary.comp
              (ComputableInPolyTime.unary_sub'
                (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hn)
                (ComputableInPolyTime.const 1))).prod
            (ComputableInPolyTime.const 2)))
    have htabs : ComputableInPolyTime
        (fun φ : CNF ℕ ↦ (ntPriorList φ, ntLeaderPayoffList φ, ntFollowerPayoffList δ φ))
        encCNF (encPair (encList encRat) (encPair (encList encRat) (encList encRat))) :=
      computableInPolyTime_ntPriorList.prod
        (computableInPolyTime_ntLeaderPayoffList.prod (computableInPolyTime_ntFollowerPayoffList δ))
    exact ComputableInPolyTime.ite hc (ComputableInPolyTime.const trivialZeroGame.toRepr)
      (hdims.prod htabs)
  exact hrepr.of_enc_eq fun φ ↦ by
    rw [encRatBayesianGame_apply, toRepr_reductionGame_eq]

end PolyTime

end PaperLib.GameTheory
