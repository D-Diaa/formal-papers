/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Interval Storage Market Clearing and Virtual Linking Bids

This module defines the parameter records, decision schedules, objective functions, participant
surpluses, feasibility and optimality predicates, primal-dual price equilibria, and inter-storage
update models for single-interval energy market clearing with non-merchant storage and Virtual
Linking Bids (VLB), together with foundational surplus decompositions, cumulative-sum storage
evolution characterizations, reduced-form equivalences, KKT optimality sufficiency theorems,
horizon prefix/suffix splitting, and a non-degenerate equilibrium witness. All declarations are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Optimization.MarketInstance`, `Optimization.BasicSchedule`, `Optimization.socialWelfareObj`,
  `Optimization.penalizedMarketObj`, `Optimization.loadSurplus`, `Optimization.genSurplus`,
  `Optimization.basicStorageSurplus`, `Optimization.StorageEvolution`,
  `Optimization.IsBasicFeasible`, `Optimization.IsSplitFeasible`,
  `Optimization.IsBasicOptimal`, `Optimization.IsSplitOptimal`,
  `Optimization.IsPenalizedOptimal`: market instance parameters, physical dispatch schedules,
  objectives, surpluses, and feasibility/optimality predicates for the initial, split, and
  penalized market-clearing formulations.
- `Optimization.VlbTranche`, `Optimization.VlbSchedule`,
  `Optimization.VlbSchedule.totalInterDisch`, `Optimization.VlbSchedule.totalInterEnergy`,
  `Optimization.VlbSchedule.totalEnergy`, `Optimization.VlbSchedule.netCharge`,
  `Optimization.VlbSchedule.toBasicSchedule`, `Optimization.mkVlbScheduleFromFlows`,
  `Optimization.vlbObj`, `Optimization.IsVlbFeasible`, `Optimization.IsVlbOptimal`,
  `Optimization.IsVlbReducedFeasible`, `Optimization.NoSimultaneousChargeDischarge`: Virtual Linking
  Bids tranche parameters, decomposed intra- and inter-storage schedules, reduced cumulative-sum
  flow characterization, and simultaneous charge/discharge exclusion predicate.
- `Optimization.IsSplitPriceEquilibrium`, `Optimization.IsVlbPriceEquilibrium`,
  `Optimization.IsSplitPriceEquilibrium.isSplitOptimal`,
  `Optimization.IsVlbPriceEquilibrium.isVlbOptimal`: uniform-price primal-dual market equilibria and
  KKT sufficiency theorems.
- `Optimization.UpdateSplit`, `Optimization.localProfit`, `Optimization.IsUpdateFeasible`,
  `Optimization.IsUpdateOptimal`: inter-storage valuation update problem.
- `Optimization.MarketInstance.takeLeft`, `Optimization.MarketInstance.takeRight`,
  `Optimization.BasicSchedule.takeLeft`, `Optimization.BasicSchedule.takeRight`,
  `Optimization.socialWelfareObj_split`, `Optimization.IsSplitPriceEquilibrium.restrict_two`:
  multi-period horizon prefix/suffix splitting and equilibrium restriction.
- `Optimization.MarketInstance.exists_nonneg_splitPriceEquilibrium`: unconditional non-degenerate
  concrete witness inhabiting `IsSplitPriceEquilibrium`, `IsVlbPriceEquilibrium`,
  `NoSimultaneousChargeDischarge`, and `IsUpdateOptimal` with `0 < M.dt`, `0 < M.storageCap`,
  `∀ t, 0 < lam t`, and `0 < socialWelfareObj M xSplit`.
-/

namespace Optimization

@[expose] public section

/-! ### 1. Market instance and basic/split/penalized schedules -/

/-- Parameters of a single-interval energy market with one idealized non-merchant storage system.
Time periods are indexed by `Fin T` (representing `1, ..., T`), loads by `L`, and generators by
`G`. -/
@[ext]
structure MarketInstance (T : ℕ) (L G : Type*) where
  /-- Duration `Δt` of each time period (in hours). -/
  dt : ℝ
  /-- Marginal utility `U_{lt}` of load `l` in period `t`. -/
  loadUtility : L → Fin T → ℝ
  /-- Maximum consumption `D̄_{lt}` of load `l` in period `t`. -/
  loadMax : L → Fin T → ℝ
  /-- Marginal generation cost `C_{gt}` of generator `g` in period `t`. -/
  genCost : G → Fin T → ℝ
  /-- Maximum generation `P̄_{gt}` of generator `g` in period `t`. -/
  genMax : G → Fin T → ℝ
  /-- Maximum storage state of energy `Ē`. -/
  storageCap : ℝ
  /-- Initial state of energy `E^{init}` at the start of the market interval. -/
  eInit : ℝ
  /-- Target final state of energy `E^{end}` at the end of the market interval. -/
  eEnd : ℝ

/-- Decision vector for the initial, split, and penalized single-interval market-clearing models. -/
@[ext]
structure BasicSchedule (T : ℕ) (L G : Type*) where
  /-- Accepted quantity `d_{lt}` for load `l` at period `t`. -/
  d : L → Fin T → ℝ
  /-- Accepted quantity `p_{gt}` for generator `g` at period `t`. -/
  p : G → Fin T → ℝ
  /-- Storage state of energy `e_t` at the end of period `t`. -/
  e : Fin T → ℝ
  /-- Storage net charge `p_t^C` at period `t` (negative indicates discharge). -/
  pC : Fin T → ℝ

section BasicModel
variable {T : ℕ} {L G : Type*} [Fintype L] [Fintype G]

/-- Social welfare objective `Δt ∑_t (∑_l U_{lt} d_{lt} - ∑_g C_{gt} p_{gt})`. -/
def socialWelfareObj (M : MarketInstance T L G) (x : BasicSchedule T L G) : ℝ :=
  M.dt * ∑ t : Fin T,
    ((∑ l : L, M.loadUtility l t * x.d l t) - ∑ g : G, M.genCost g t * x.p g t)

lemma socialWelfareObj_def (M : MarketInstance T L G) (x : BasicSchedule T L G) :
    socialWelfareObj M x =
      M.dt * ∑ t : Fin T,
        ((∑ l : L, M.loadUtility l t * x.d l t) - ∑ g : G, M.genCost g t * x.p g t) := by rfl

/-- Penalized market-clearing objective with end-of-horizon penalty cost `S^{end} e_T`.
When `T = 0`, the terminal state term is `0`. -/
def penalizedMarketObj (M : MarketInstance T L G) (sEnd : ℝ) (x : BasicSchedule T L G) : ℝ :=
  socialWelfareObj M x - if hT : 0 < T then sEnd * x.e ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ else 0

lemma penalizedMarketObj_def (M : MarketInstance T L G) (sEnd : ℝ) (x : BasicSchedule T L G) :
    penalizedMarketObj M sEnd x =
      socialWelfareObj M x -
        if hT : 0 < T then sEnd * x.e ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ else 0 := by rfl

end BasicModel

section BasicSurplus
variable {T : ℕ} {L G : Type*}

/-- Total load surplus `Δt ∑_t ∑_l (U_{lt} - λ_t) d_{lt}` under uniform market prices `λ`. -/
def loadSurplus [Fintype L] (M : MarketInstance T L G) (lam : Fin T → ℝ) (d : L → Fin T → ℝ) : ℝ :=
  M.dt * ∑ t : Fin T, ∑ l : L, (M.loadUtility l t - lam t) * d l t

lemma loadSurplus_def [Fintype L] (M : MarketInstance T L G) (lam : Fin T → ℝ) (d : L → Fin T → ℝ) :
    loadSurplus M lam d = M.dt * ∑ t : Fin T, ∑ l : L, (M.loadUtility l t - lam t) * d l t := by rfl

/-- Total generator surplus `Δt ∑_t ∑_g (λ_t - C_{gt}) p_{gt}` under uniform market prices `λ`. -/
def genSurplus [Fintype G] (M : MarketInstance T L G) (lam : Fin T → ℝ) (p : G → Fin T → ℝ) : ℝ :=
  M.dt * ∑ t : Fin T, ∑ g : G, (lam t - M.genCost g t) * p g t

lemma genSurplus_def [Fintype G] (M : MarketInstance T L G) (lam : Fin T → ℝ) (p : G → Fin T → ℝ) :
    genSurplus M lam p = M.dt * ∑ t : Fin T, ∑ g : G, (lam t - M.genCost g t) * p g t := by rfl

/-- Surplus (net payment received) of the storage system `-Δt ∑_t λ_t p_t^C` for net charging
schedule `p^C` under uniform prices `λ`. -/
def basicStorageSurplus (dt : ℝ) (lam : Fin T → ℝ) (pC : Fin T → ℝ) : ℝ :=
  -(dt * ∑ t : Fin T, lam t * pC t)

lemma basicStorageSurplus_def (dt : ℝ) (lam : Fin T → ℝ) (pC : Fin T → ℝ) :
    basicStorageSurplus dt lam pC = -(dt * ∑ t : Fin T, lam t * pC t) := by rfl

end BasicSurplus

section StorageEvolutionSec
variable {T : ℕ}

/-- Storage state-of-energy evolution equation for period `t`:
`e_0 = eInit + pC_0 * dt` and `e_{k+1} = e_k + pC_{k+1} * dt`. -/
def StorageEvolution (eInit dt : ℝ) (e pC : Fin T → ℝ) : Prop :=
  ∀ t : Fin T,
    if t.val = 0 then e t = eInit + pC t * dt
    else e t = e ⟨t.val - 1, by omega⟩ + pC t * dt

lemma storageEvolution_def (eInit dt : ℝ) (e pC : Fin T → ℝ) :
    StorageEvolution eInit dt e pC =
      (∀ t : Fin T,
        if t.val = 0 then e t = eInit + pC t * dt
        else e t = e ⟨t.val - 1, by omega⟩ + pC t * dt) := by rfl

@[simp, grind =]
lemma storageEvolution_iff {eInit dt : ℝ} {e pC : Fin T → ℝ} :
    StorageEvolution eInit dt e pC ↔
      ∀ t : Fin T,
        if t.val = 0 then e t = eInit + pC t * dt
        else e t = e ⟨t.val - 1, by omega⟩ + pC t * dt := by rfl

end StorageEvolutionSec

section BasicPredicates
variable {T : ℕ} {L G : Type*} [Fintype L] [Fintype G]

/-- Primal feasibility for the initial single-interval market-clearing model. -/
structure IsBasicFeasible (M : MarketInstance T L G) (x : BasicSchedule T L G) : Prop where
  /-- Energy balance `∑_l d_{lt} + p_t^C - ∑_g p_{gt} = 0` at every period `t`. -/
  energyBal : ∀ t : Fin T, (∑ l : L, x.d l t) + x.pC t - ∑ g : G, x.p g t = 0
  /-- Generator lower bound `0 ≤ p_{gt}`. -/
  genNonneg : ∀ g : G, ∀ t : Fin T, 0 ≤ x.p g t
  /-- Generator upper bound `p_{gt} ≤ P̄_{gt}`. -/
  genLeMax : ∀ g : G, ∀ t : Fin T, x.p g t ≤ M.genMax g t
  /-- Load lower bound `0 ≤ d_{lt}`. -/
  loadNonneg : ∀ l : L, ∀ t : Fin T, 0 ≤ x.d l t
  /-- Load upper bound `d_{lt} ≤ D̄_{lt}`. -/
  loadLeMax : ∀ l : L, ∀ t : Fin T, x.d l t ≤ M.loadMax l t
  /-- Storage lower bound `0 ≤ e_t`. -/
  storageNonneg : ∀ t : Fin T, 0 ≤ x.e t
  /-- Storage upper bound `e_t ≤ Ē`. -/
  storageLeCap : ∀ t : Fin T, x.e t ≤ M.storageCap
  /-- State-of-energy evolution from `eInit`. -/
  storageEvol : StorageEvolution M.eInit M.dt x.e x.pC

/-- Primal feasibility for the split market-clearing model with terminal level constraint
`e_T = E^{end}`. -/
def IsSplitFeasible (M : MarketInstance T L G) (x : BasicSchedule T L G) : Prop :=
  IsBasicFeasible M x ∧
    ∀ hT : 0 < T, x.e ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = M.eEnd

lemma isSplitFeasible_def (M : MarketInstance T L G) (x : BasicSchedule T L G) :
    IsSplitFeasible M x =
      (IsBasicFeasible M x ∧
        ∀ hT : 0 < T, x.e ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = M.eEnd) := by rfl

@[simp, grind =]
lemma isSplitFeasible_iff {M : MarketInstance T L G} {x : BasicSchedule T L G} :
    IsSplitFeasible M x ↔
      IsBasicFeasible M x ∧
        ∀ hT : 0 < T, x.e ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = M.eEnd := by rfl

/-- Primal optimality for the initial single-interval market-clearing model. -/
def IsBasicOptimal (M : MarketInstance T L G) (x : BasicSchedule T L G) : Prop :=
  IsBasicFeasible M x ∧ ∀ x', IsBasicFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x

lemma isBasicOptimal_def (M : MarketInstance T L G) (x : BasicSchedule T L G) :
    IsBasicOptimal M x =
      (IsBasicFeasible M x ∧
        ∀ x', IsBasicFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x) := by rfl

@[simp, grind =]
lemma isBasicOptimal_iff {M : MarketInstance T L G} {x : BasicSchedule T L G} :
    IsBasicOptimal M x ↔
      IsBasicFeasible M x ∧
        ∀ x', IsBasicFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x := by rfl

/-- Primal optimality for the split market-clearing model with `e_T = E^{end}`. -/
def IsSplitOptimal (M : MarketInstance T L G) (x : BasicSchedule T L G) : Prop :=
  IsSplitFeasible M x ∧ ∀ x', IsSplitFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x

lemma isSplitOptimal_def (M : MarketInstance T L G) (x : BasicSchedule T L G) :
    IsSplitOptimal M x =
      (IsSplitFeasible M x ∧
        ∀ x', IsSplitFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x) := by rfl

@[simp, grind =]
lemma isSplitOptimal_iff {M : MarketInstance T L G} {x : BasicSchedule T L G} :
    IsSplitOptimal M x ↔
      IsSplitFeasible M x ∧
        ∀ x', IsSplitFeasible M x' → socialWelfareObj M x' ≤ socialWelfareObj M x := by rfl

/-- Primal optimality for the penalized market-clearing model (`socialWelfareObj - sEnd * e_T`).
-/
def IsPenalizedOptimal (M : MarketInstance T L G) (sEnd : ℝ) (x : BasicSchedule T L G) : Prop :=
  IsBasicFeasible M x ∧
    ∀ x', IsBasicFeasible M x' →
      penalizedMarketObj M sEnd x' ≤ penalizedMarketObj M sEnd x

lemma isPenalizedOptimal_def (M : MarketInstance T L G) (sEnd : ℝ) (x : BasicSchedule T L G) :
    IsPenalizedOptimal M sEnd x =
      (IsBasicFeasible M x ∧
        ∀ x', IsBasicFeasible M x' →
          penalizedMarketObj M sEnd x' ≤ penalizedMarketObj M sEnd x) := by rfl

@[simp, grind =]
lemma isPenalizedOptimal_iff {M : MarketInstance T L G} {sEnd : ℝ} {x : BasicSchedule T L G} :
    IsPenalizedOptimal M sEnd x ↔
      IsBasicFeasible M x ∧
        ∀ x', IsBasicFeasible M x' →
          penalizedMarketObj M sEnd x' ≤ penalizedMarketObj M sEnd x := by rfl

end BasicPredicates

/-! ### 2. Market clearing with Virtual Linking Bids (VLB) -/

/-- Inter-storage tranches available at the beginning of a market interval, indexed by `V`. -/
@[ext]
structure VlbTranche (V : Type*) where
  /-- Saved charging price `S_v` for tranche `v`. -/
  price : V → ℝ
  /-- Initial stored energy `E_v^{init}` available at price `S_v`. -/
  eInit : V → ℝ

/-- Decision vector for the Virtual Linking Bids (VLB) market-clearing model. -/
@[ext]
structure VlbSchedule (T : ℕ) (L G V : Type*) where
  /-- Accepted quantity `d_{lt}` for load `l` at period `t`. -/
  d : L → Fin T → ℝ
  /-- Accepted quantity `p_{gt}` for generator `g` at period `t`. -/
  p : G → Fin T → ℝ
  /-- Intra-storage state of energy `e_t^a` at the end of period `t`. -/
  eIntra : Fin T → ℝ
  /-- Intra-storage net charge `p_t^{C,a}` at period `t` (may be negative). -/
  pIntra : Fin T → ℝ
  /-- Inter-storage state of energy `e_{vt}^e` for tranche `v` at the end of period `t`. -/
  eInter : V → Fin T → ℝ
  /-- Inter-storage discharge `p_{vt}^{D,e}` from tranche `v` at period `t`. -/
  pInter : V → Fin T → ℝ

section VlbScheduleHelpers
variable {T : ℕ} {L G V : Type*} [Fintype V]

/-- Total inter-storage discharge `∑_v p_{vt}^{D,e}` at period `t`. -/
def VlbSchedule.totalInterDisch (x : VlbSchedule T L G V) (t : Fin T) : ℝ :=
  ∑ v : V, x.pInter v t

lemma VlbSchedule.totalInterDisch_def (x : VlbSchedule T L G V) (t : Fin T) :
    x.totalInterDisch t = ∑ v : V, x.pInter v t := by rfl

/-- Total inter-storage state of energy `∑_v e_{vt}^e` at period `t`. -/
def VlbSchedule.totalInterEnergy (x : VlbSchedule T L G V) (t : Fin T) : ℝ :=
  ∑ v : V, x.eInter v t

lemma VlbSchedule.totalInterEnergy_def (x : VlbSchedule T L G V) (t : Fin T) :
    x.totalInterEnergy t = ∑ v : V, x.eInter v t := by rfl

/-- Combined physical state of energy `e_t^a + ∑_v e_{vt}^e` at period `t`. -/
def VlbSchedule.totalEnergy (x : VlbSchedule T L G V) (t : Fin T) : ℝ :=
  x.eIntra t + x.totalInterEnergy t

lemma VlbSchedule.totalEnergy_def (x : VlbSchedule T L G V) (t : Fin T) :
    x.totalEnergy t = x.eIntra t + x.totalInterEnergy t := by rfl

/-- Combined physical net charge `p_t^{C,a} - ∑_v p_{vt}^{D,e}` at period `t`. -/
def VlbSchedule.netCharge (x : VlbSchedule T L G V) (t : Fin T) : ℝ :=
  x.pIntra t - x.totalInterDisch t

lemma VlbSchedule.netCharge_def (x : VlbSchedule T L G V) (t : Fin T) :
    x.netCharge t = x.pIntra t - x.totalInterDisch t := by rfl

/-- Project a VLB schedule to the underlying physical `BasicSchedule` by combining intra- and
inter-storage states and flows. -/
def VlbSchedule.toBasicSchedule (x : VlbSchedule T L G V) : BasicSchedule T L G where
  d := x.d
  p := x.p
  e := x.totalEnergy
  pC := x.netCharge

@[simp, grind =]
lemma VlbSchedule.toBasicSchedule_d (x : VlbSchedule T L G V) :
    x.toBasicSchedule.d = x.d := by rfl

@[simp, grind =]
lemma VlbSchedule.toBasicSchedule_p (x : VlbSchedule T L G V) :
    x.toBasicSchedule.p = x.p := by rfl

@[simp, grind =]
lemma VlbSchedule.toBasicSchedule_e (x : VlbSchedule T L G V) :
    x.toBasicSchedule.e = x.totalEnergy := by rfl

@[simp, grind =]
lemma VlbSchedule.toBasicSchedule_pC (x : VlbSchedule T L G V) :
    x.toBasicSchedule.pC = x.netCharge := by rfl

end VlbScheduleHelpers

section VlbFlows
variable {T : ℕ} {L G V : Type*}

/-- Reconstruct a full `VlbSchedule` from flow variables by setting `eIntra` and `eInter` to their
cumulative-sum formulas. -/
def mkVlbScheduleFromFlows (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) : VlbSchedule T L G V where
  d := d
  p := p
  eIntra t := (∑ i : Fin T with i ≤ t, pIntra i) * M.dt
  pIntra := pIntra
  eInter v t := B.eInit v - (∑ i : Fin T with i ≤ t, pInter v i) * M.dt
  pInter := pInter

@[simp, grind =]
lemma mkVlbScheduleFromFlows_d (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).d = d := by rfl

@[simp, grind =]
lemma mkVlbScheduleFromFlows_p (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).p = p := by rfl

@[simp, grind =]
lemma mkVlbScheduleFromFlows_eIntra (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) (t : Fin T) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).eIntra t =
      (∑ i : Fin T with i ≤ t, pIntra i) * M.dt := by rfl

@[simp, grind =]
lemma mkVlbScheduleFromFlows_pIntra (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).pIntra = pIntra := by rfl

@[simp, grind =]
lemma mkVlbScheduleFromFlows_eInter (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) (v : V) (t : Fin T) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).eInter v t =
      B.eInit v - (∑ i : Fin T with i ≤ t, pInter v i) * M.dt := by rfl

@[simp, grind =]
lemma mkVlbScheduleFromFlows_pInter (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) :
    (mkVlbScheduleFromFlows M B d p pIntra pInter).pInter = pInter := by rfl

end VlbFlows

section VlbPredicates
variable {T : ℕ} {L G V : Type*} [Fintype L] [Fintype G] [Fintype V]

/-- VLB market-clearing objective:
`Δt ∑_t (∑_l U_{lt} d_{lt} - ∑_g C_{gt} p_{gt} - ∑_v S_v p_{vt}^{D,e})`. -/
def vlbObj (M : MarketInstance T L G) (B : VlbTranche V) (x : VlbSchedule T L G V) : ℝ :=
  M.dt * ∑ t : Fin T,
    ((∑ l : L, M.loadUtility l t * x.d l t) -
      (∑ g : G, M.genCost g t * x.p g t) -
      ∑ v : V, B.price v * x.pInter v t)

lemma vlbObj_def (M : MarketInstance T L G) (B : VlbTranche V) (x : VlbSchedule T L G V) :
    vlbObj M B x =
      M.dt * ∑ t : Fin T,
        ((∑ l : L, M.loadUtility l t * x.d l t) -
          (∑ g : G, M.genCost g t * x.p g t) -
          ∑ v : V, B.price v * x.pInter v t) := by rfl

/-- Primal feasibility for the VLB market-clearing model. -/
structure IsVlbFeasible (M : MarketInstance T L G) (B : VlbTranche V)
    (x : VlbSchedule T L G V) : Prop where
  /-- Energy balance: `∑_l d_{lt} + p_t^{C,a} - ∑_g p_{gt} - ∑_v p_{vt}^{D,e} = 0`. -/
  energyBal : ∀ t : Fin T,
    (∑ l : L, x.d l t) + x.pIntra t - (∑ g : G, x.p g t) - ∑ v : V, x.pInter v t = 0
  /-- Generator lower bound `0 ≤ p_{gt}`. -/
  genNonneg : ∀ g : G, ∀ t : Fin T, 0 ≤ x.p g t
  /-- Generator upper bound `p_{gt} ≤ P̄_{gt}`. -/
  genLeMax : ∀ g : G, ∀ t : Fin T, x.p g t ≤ M.genMax g t
  /-- Load lower bound `0 ≤ d_{lt}`. -/
  loadNonneg : ∀ l : L, ∀ t : Fin T, 0 ≤ x.d l t
  /-- Load upper bound `d_{lt} ≤ D̄_{lt}`. -/
  loadLeMax : ∀ l : L, ∀ t : Fin T, x.d l t ≤ M.loadMax l t
  /-- Intra-storage evolution starting from `0`. -/
  intraEvol : StorageEvolution 0 M.dt x.eIntra x.pIntra
  /-- Terminal intra-storage nonnegativity `e_T^a ≥ 0`. -/
  intraEndNonneg : ∀ hT : 0 < T, 0 ≤ x.eIntra ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
  /-- Inter-storage evolution starting from `E_v^{init}` with discharge `-p_{vt}^{D,e}`. -/
  interEvol : ∀ v : V, StorageEvolution (B.eInit v) M.dt (x.eInter v) (fun t ↦ -(x.pInter v t))
  /-- Combined storage lower bound `0 ≤ e_t^a + ∑_v e_{vt}^e`. -/
  totalNonneg : ∀ t : Fin T, 0 ≤ x.totalEnergy t
  /-- Combined storage upper bound `e_t^a + ∑_v e_{vt}^e ≤ Ē`. -/
  totalLeCap : ∀ t : Fin T, x.totalEnergy t ≤ M.storageCap
  /-- Inter-storage energy nonnegativity `0 ≤ e_{vt}^e`. -/
  interEnergyNonneg : ∀ v : V, ∀ t : Fin T, 0 ≤ x.eInter v t
  /-- Inter-storage discharge nonnegativity `0 ≤ p_{vt}^{D,e}`. -/
  interDischNonneg : ∀ v : V, ∀ t : Fin T, 0 ≤ x.pInter v t
  /-- Terminal combined storage lower bound `e_T^a + ∑_v e_{vT}^e ≥ E^{end}`. -/
  endGeTarget : ∀ hT : 0 < T, M.eEnd ≤ x.totalEnergy ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩

/-- Primal optimality for the VLB market-clearing model. -/
def IsVlbOptimal (M : MarketInstance T L G) (B : VlbTranche V)
    (x : VlbSchedule T L G V) : Prop :=
  IsVlbFeasible M B x ∧ ∀ x', IsVlbFeasible M B x' → vlbObj M B x' ≤ vlbObj M B x

lemma isVlbOptimal_def (M : MarketInstance T L G) (B : VlbTranche V) (x : VlbSchedule T L G V) :
    IsVlbOptimal M B x =
      (IsVlbFeasible M B x ∧ ∀ x', IsVlbFeasible M B x' → vlbObj M B x' ≤ vlbObj M B x) := by rfl

@[simp, grind =]
lemma isVlbOptimal_iff {M : MarketInstance T L G} {B : VlbTranche V} {x : VlbSchedule T L G V} :
    IsVlbOptimal M B x ↔
      IsVlbFeasible M B x ∧ ∀ x', IsVlbFeasible M B x' → vlbObj M B x' ≤ vlbObj M B x := by rfl

/-- Reduced VLB feasibility obtained by eliminating `e_t^a` and `e_{vt}^e` via cumulative sums
and replacing `e_{vt}^e ≥ 0` for all `t` by the terminal inequality `e_{vT}^e ≥ 0`. Works for
arbitrary `Δt ≥ 0`. -/
structure IsVlbReducedFeasible (M : MarketInstance T L G) (B : VlbTranche V)
    (d : L → Fin T → ℝ) (p : G → Fin T → ℝ) (pIntra : Fin T → ℝ)
    (pInter : V → Fin T → ℝ) : Prop where
  /-- Energy balance `∑_l d_{lt} + p_t^{C,a} - ∑_g p_{gt} - ∑_v p_{vt}^{D,e} = 0`. -/
  energyBal : ∀ t : Fin T,
    (∑ l : L, d l t) + pIntra t - (∑ g : G, p g t) - ∑ v : V, pInter v t = 0
  /-- Generator lower bound `0 ≤ p_{gt}`. -/
  genNonneg : ∀ g : G, ∀ t : Fin T, 0 ≤ p g t
  /-- Generator upper bound `p_{gt} ≤ P̄_{gt}`. -/
  genLeMax : ∀ g : G, ∀ t : Fin T, p g t ≤ M.genMax g t
  /-- Load lower bound `0 ≤ d_{lt}`. -/
  loadNonneg : ∀ l : L, ∀ t : Fin T, 0 ≤ d l t
  /-- Load upper bound `d_{lt} ≤ D̄_{lt}`. -/
  loadLeMax : ∀ l : L, ∀ t : Fin T, d l t ≤ M.loadMax l t
  /-- Terminal intra-storage nonnegativity `(∑_i p_i^{C,a}) * Δt ≥ 0`. -/
  intraSumNonneg : 0 < T → 0 ≤ (∑ i : Fin T, pIntra i) * M.dt
  /-- Combined storage bounds `0 ≤ e_t^a + ∑_v e_{vt}^e ≤ Ē` at every period `t`. -/
  totalBounds : ∀ t : Fin T,
    0 ≤ (∑ i : Fin T with i ≤ t, pIntra i) * M.dt +
      ∑ v : V, (B.eInit v - (∑ i : Fin T with i ≤ t, pInter v i) * M.dt) ∧
    (∑ i : Fin T with i ≤ t, pIntra i) * M.dt +
      ∑ v : V, (B.eInit v - (∑ i : Fin T with i ≤ t, pInter v i) * M.dt) ≤ M.storageCap
  /-- Nonnegativity of inter-storage discharge `0 ≤ p_{vt}^{D,e}`. -/
  interDischNonneg : ∀ v : V, ∀ t : Fin T, 0 ≤ pInter v t
  /-- Terminal inter-storage nonnegativity `E_v^{init} - (∑_i p_{vi}^{D,e}) * Δt ≥ 0`. -/
  interEndNonneg : ∀ v : V, 0 < T → 0 ≤ B.eInit v - (∑ i : Fin T, pInter v i) * M.dt
  /-- Terminal combined storage lower bound `E^{end} ≤ e_T^a + ∑_v e_{vT}^e`. -/
  endGeTarget : 0 < T →
    M.eEnd ≤ (∑ i : Fin T, pIntra i) * M.dt +
      ∑ v : V, (B.eInit v - (∑ i : Fin T, pInter v i) * M.dt)

end VlbPredicates

section NoSimultDef
variable {T : ℕ} {L G V : Type*} [Fintype V]

/-- Predicate expressing that the intra-storage does not strictly charge while the inter-storage
strictly discharges at any period `t`. -/
def NoSimultaneousChargeDischarge (x : VlbSchedule T L G V) : Prop :=
  ∀ t : Fin T, 0 < x.pIntra t → x.totalInterDisch t = 0

lemma noSimultaneousChargeDischarge_def (x : VlbSchedule T L G V) :
    NoSimultaneousChargeDischarge x =
      (∀ t : Fin T, 0 < x.pIntra t → x.totalInterDisch t = 0) := by rfl

@[simp, grind =]
lemma noSimultaneousChargeDischarge_iff {x : VlbSchedule T L G V} :
    NoSimultaneousChargeDischarge x ↔
      ∀ t : Fin T, 0 < x.pIntra t → x.totalInterDisch t = 0 := by rfl

end NoSimultDef

/-! ### 3. Market-clearing price equilibria and inter-storage update LP -/

section PriceEquilibria
variable {T : ℕ} {L G V : Type*} [Fintype L] [Fintype G] [Fintype V]

/-- Primal-dual market-clearing equilibrium for the split model with uniform prices `λ_t`
(dual variables of energy balance).

A price vector `λ` together with a split-feasible schedule `x` is a market equilibrium if:
- every load maximizes its individual surplus `(U_{lt} - λ_t) d_{lt}` over `[0, D̄_{lt}]`;
- every generator maximizes its individual surplus `(λ_t - C_{gt}) p_{gt}` over `[0, P̄_{gt}]`;
- the storage maximizes its net payment `-Δt ∑_t λ_t p_t^C` over all feasible storage trajectories
  satisfying `0 ≤ e_t ≤ Ē`, evolution from `E^{init}`, and `e_T = E^{end}`. -/
structure IsSplitPriceEquilibrium (M : MarketInstance T L G) (x : BasicSchedule T L G)
    (lam : Fin T → ℝ) : Prop where
  /-- Primal feasibility of `x` in the split market clearing. -/
  feasible : IsSplitFeasible M x
  /-- Individual optimality of every load `l` at each period `t`. -/
  loadOpt : ∀ l : L, ∀ t : Fin T, ∀ d' : ℝ, 0 ≤ d' → d' ≤ M.loadMax l t →
    (M.loadUtility l t - lam t) * d' ≤ (M.loadUtility l t - lam t) * x.d l t
  /-- Individual optimality of every generator `g` at each period `t`. -/
  genOpt : ∀ g : G, ∀ t : Fin T, ∀ p' : ℝ, 0 ≤ p' → p' ≤ M.genMax g t →
    (lam t - M.genCost g t) * p' ≤ (lam t - M.genCost g t) * x.p g t
  /-- Storage optimality with respect to uniform prices `λ`. -/
  storageOpt : ∀ e' pC' : Fin T → ℝ,
    (∀ t, 0 ≤ e' t) → (∀ t, e' t ≤ M.storageCap) →
    StorageEvolution M.eInit M.dt e' pC' →
    (∀ hT : 0 < T, e' ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ = M.eEnd) →
    -(M.dt * ∑ t : Fin T, lam t * pC' t) ≤ -(M.dt * ∑ t : Fin T, lam t * x.pC t)

/-- Primal-dual market-clearing equilibrium for the VLB model with uniform prices `λ_t`
(dual variables of energy balance).

Under uniform prices `λ`, a VLB-feasible schedule `x` is a market equilibrium if:
- every load maximizes `(U_{lt} - λ_t) d_{lt}` over `[0, D̄_{lt}]`;
- every generator maximizes `(λ_t - C_{gt}) p_{gt}` over `[0, P̄_{gt}]`;
- the VLB storage system (intra- and inter-storage jointly) maximizes its VLB surplus
  `Δt ∑_t (∑_v (λ_t - S_v) p_{vt}^{D,e} - λ_t p_t^{C,a})` over all storage-feasible
  trajectories. -/
structure IsVlbPriceEquilibrium (M : MarketInstance T L G) (B : VlbTranche V)
    (x : VlbSchedule T L G V) (lam : Fin T → ℝ) : Prop where
  /-- Primal feasibility of `x` in the VLB model. -/
  feasible : IsVlbFeasible M B x
  /-- Individual optimality of every load `l` at each period `t`. -/
  loadOpt : ∀ l : L, ∀ t : Fin T, ∀ d' : ℝ, 0 ≤ d' → d' ≤ M.loadMax l t →
    (M.loadUtility l t - lam t) * d' ≤ (M.loadUtility l t - lam t) * x.d l t
  /-- Individual optimality of every generator `g` at each period `t`. -/
  genOpt : ∀ g : G, ∀ t : Fin T, ∀ p' : ℝ, 0 ≤ p' → p' ≤ M.genMax g t →
    (lam t - M.genCost g t) * p' ≤ (lam t - M.genCost g t) * x.p g t
  /-- Joint VLB storage optimality with respect to uniform prices `λ`. -/
  storageOpt : ∀ (eIntra' pIntra' : Fin T → ℝ) (eInter' pInter' : V → Fin T → ℝ),
    StorageEvolution 0 M.dt eIntra' pIntra' →
    (∀ hT : 0 < T, 0 ≤ eIntra' ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) →
    (∀ v : V, StorageEvolution (B.eInit v) M.dt (eInter' v) (fun t ↦ -(pInter' v t))) →
    (∀ t : Fin T, 0 ≤ eIntra' t + ∑ v : V, eInter' v t) →
    (∀ t : Fin T, eIntra' t + ∑ v : V, eInter' v t ≤ M.storageCap) →
    (∀ v : V, ∀ t : Fin T, 0 ≤ eInter' v t) →
    (∀ v : V, ∀ t : Fin T, 0 ≤ pInter' v t) →
    (∀ hT : 0 < T, M.eEnd ≤ eIntra' ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ +
      ∑ v : V, eInter' v ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) →
    M.dt * ∑ t : Fin T, ((∑ v : V, (lam t - B.price v) * pInter' v t) - lam t * pIntra' t) ≤
    M.dt * ∑ t : Fin T, ((∑ v : V, (lam t - B.price v) * x.pInter v t) - lam t * x.pIntra t)

end PriceEquilibria

/-- Decision vector `(p^{C,loc}, p^{C,mov})` for the inter-storage valuation update problem. -/
@[ext]
structure UpdateSplit (T : ℕ) where
  /-- Local intra-storage quantity `p_t^{C,loc}` balanced within the interval. -/
  pLoc : Fin T → ℝ
  /-- Moved quantity `p_t^{C,mov}` added to inter-storage with price `λ_t^*`. -/
  pMov : Fin T → ℝ

section UpdatePredicates
variable {T : ℕ}

/-- Local storage profit `-Δt ∑_t λ_t^* p_t^{C,loc}` in the update optimization objective. -/
def localProfit (dt : ℝ) (lam pLoc : Fin T → ℝ) : ℝ :=
  -(dt * ∑ t : Fin T, lam t * pLoc t)

lemma localProfit_def (dt : ℝ) (lam pLoc : Fin T → ℝ) :
    localProfit dt lam pLoc = -(dt * ∑ t : Fin T, lam t * pLoc t) := by rfl

/-- Feasibility for the inter-storage update linear program given optimal market prices `λ^*` and
optimal intra-storage schedule `p^{C,a*}`. -/
structure IsUpdateFeasible (lam pIntra : Fin T → ℝ) (u : UpdateSplit T) : Prop where
  /-- Nonnegative local profit: `-∑_t λ_t^* p_t^{C,loc} ≥ 0`. -/
  localProfitNonneg : 0 ≤ -(∑ t : Fin T, lam t * u.pLoc t)
  /-- Zero net local quantity: `∑_t p_t^{C,loc} = 0`. -/
  localBal : ∑ t : Fin T, u.pLoc t = 0
  /-- Decomposition of intra-storage flow: `p_t^{C,loc} + p_t^{C,mov} = p_t^{C,a*}`. -/
  totalEq : ∀ t : Fin T, u.pLoc t + u.pMov t = pIntra t
  /-- Discharge periods remain purely local: `p_t^{C,a*} ≤ 0 → p_t^{C,loc} = p_t^{C,a*}`. -/
  dischLocal : ∀ t : Fin T, pIntra t ≤ 0 → u.pLoc t = pIntra t
  /-- Charge periods have nonnegative local part: `0 < p_t^{C,a*} → 0 ≤ p_t^{C,loc}`. -/
  chargeLocNonneg : ∀ t : Fin T, 0 < pIntra t → 0 ≤ u.pLoc t
  /-- Moved quantities are nonnegative: `0 ≤ p_t^{C,mov}`. -/
  movNonneg : ∀ t : Fin T, 0 ≤ u.pMov t

/-- Optimality for the inter-storage update linear program: minimizing local profit
`-Δt ∑_t λ_t^* p_t^{C,loc}` subject to update feasibility. -/
def IsUpdateOptimal (dt : ℝ) (lam pIntra : Fin T → ℝ) (u : UpdateSplit T) : Prop :=
  IsUpdateFeasible lam pIntra u ∧
    ∀ u', IsUpdateFeasible lam pIntra u' → localProfit dt lam u.pLoc ≤ localProfit dt lam u'.pLoc

lemma isUpdateOptimal_def (dt : ℝ) (lam pIntra : Fin T → ℝ) (u : UpdateSplit T) :
    IsUpdateOptimal dt lam pIntra u =
      (IsUpdateFeasible lam pIntra u ∧
        ∀ u', IsUpdateFeasible lam pIntra u' →
          localProfit dt lam u.pLoc ≤ localProfit dt lam u'.pLoc) := by rfl

@[simp, grind =]
lemma isUpdateOptimal_iff {dt : ℝ} {lam pIntra : Fin T → ℝ} {u : UpdateSplit T} :
    IsUpdateOptimal dt lam pIntra u ↔
      IsUpdateFeasible lam pIntra u ∧
        ∀ u', IsUpdateFeasible lam pIntra u' →
          localProfit dt lam u.pLoc ≤ localProfit dt lam u'.pLoc := by rfl

end UpdatePredicates

end
public section

/-! ### 4. Surplus decompositions, storage evolution sums, reduced VLB, and KKT sufficiency -/

section FoundationalTheorems
variable {T : ℕ} {L G V : Type*} [Fintype L] [Fintype G]

/-- Under the energy balance constraint `∑_l d_{lt} + p_t^C - ∑_g p_{gt} = 0`, the social welfare
equals the sum of load surplus, generator surplus, and storage surplus. -/
theorem socialWelfareObj_eq_sum_surpluses (M : MarketInstance T L G) (x : BasicSchedule T L G)
    (lam : Fin T → ℝ)
    (hbal : ∀ t : Fin T, (∑ l : L, x.d l t) + x.pC t - ∑ g : G, x.p g t = 0) :
    socialWelfareObj M x =
      loadSurplus M lam x.d + genSurplus M lam x.p + basicStorageSurplus M.dt lam x.pC := by
  rw [socialWelfareObj_def, loadSurplus_def, genSurplus_def, basicStorageSurplus_def]
  have hsum :
      ∑ t : Fin T, ((∑ l : L, M.loadUtility l t * x.d l t) - ∑ g : G, M.genCost g t * x.p g t) =
      (∑ t : Fin T, ∑ l : L, (M.loadUtility l t - lam t) * x.d l t) +
      (∑ t : Fin T, ∑ g : G, (lam t - M.genCost g t) * x.p g t) -
      ∑ t : Fin T, lam t * x.pC t := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hl : ∑ l : L, (M.loadUtility l t - lam t) * x.d l t =
        (∑ l : L, M.loadUtility l t * x.d l t) - lam t * ∑ l : L, x.d l t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hg : ∑ g : G, (lam t - M.genCost g t) * x.p g t =
        lam t * (∑ g : G, x.p g t) - ∑ g : G, M.genCost g t * x.p g t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have ht := hbal t
    rw [hl, hg]
    linear_combination lam t * ht
  rw [hsum]
  ring

/-- Explicit cumulative-sum formula for `StorageEvolution`:
`e_t = eInit + (∑_{i ≤ t} pC_i) * dt`. -/
theorem StorageEvolution.eq_sum {eInit dt : ℝ} {e pC : Fin T → ℝ}
    (he : StorageEvolution eInit dt e pC) (t : Fin T) :
    e t = eInit + (∑ i : Fin T with i ≤ t, pC i) * dt := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    have h0 := (storageEvolution_iff.mp he) ⟨0, hk⟩
    simp only [↓reduceIte] at h0
    have hfilt : (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_singleton, h0]
  | succ k ih =>
    have hsucc := (storageEvolution_iff.mp he) ⟨k + 1, hk⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel] at hsucc
    have hfilt : (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨k + 1, hk⟩) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨k, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnotmem : (⟨k + 1, hk⟩ : Fin T) ∉
        (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨k, by omega⟩) := by
      simp [Fin.le_iff_val_le_val]
    rw [hfilt, Finset.sum_insert hnotmem, add_mul, hsucc, ih (by omega)]
    ring

/-- Conversely, defining `e_t = eInit + (∑_{i ≤ t} pC_i) * dt` satisfies `StorageEvolution`. -/
theorem storageEvolution_of_eq_sum {eInit dt : ℝ} {e pC : Fin T → ℝ}
    (hsum : ∀ t : Fin T, e t = eInit + (∑ i : Fin T with i ≤ t, pC i) * dt) :
    StorageEvolution eInit dt e pC := by
  rw [storageEvolution_iff]
  intro t
  split_ifs with ht
  · have hfilt : (Finset.univ.filter fun i : Fin T ↦ i ≤ t) = {t} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    rw [hsum t, hfilt, Finset.sum_singleton]
  · have hfilt : (Finset.univ.filter fun i : Fin T ↦ i ≤ t) =
        insert t (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨t.val - 1, by omega⟩) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_iff_val_le_val, Fin.ext_iff]
      omega
    have hnotmem : t ∉ (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨t.val - 1, by omega⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val]
      omega
    rw [hsum t, hsum ⟨t.val - 1, by omega⟩, hfilt, Finset.sum_insert hnotmem, add_mul]
    ring

variable [Fintype V]

/-- VLB objective decomposes into physical social welfare minus virtual bid costs. -/
theorem vlbObj_eq_socialWelfare_sub (M : MarketInstance T L G) (B : VlbTranche V)
    (x : VlbSchedule T L G V) :
    vlbObj M B x =
      socialWelfareObj M x.toBasicSchedule -
        M.dt * ∑ v : V, B.price v * ∑ t : Fin T, x.pInter v t := by
  rw [vlbObj_def, socialWelfareObj_def]
  simp only [VlbSchedule.toBasicSchedule_d, VlbSchedule.toBasicSchedule_p]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hsum :
      ∑ v : V, ∑ t : Fin T, B.price v * x.pInter v t =
      ∑ v : V, B.price v * ∑ t : Fin T, x.pInter v t :=
    Finset.sum_congr rfl fun v _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hsum, mul_sub]

/-- Explicit cumulative-sum expression for intra-storage state of energy:
`e_t^a = (∑_{i ≤ t} p_i^{C,a}) * Δt`. -/
theorem IsVlbFeasible.eIntra_eq {M : MarketInstance T L G} {B : VlbTranche V}
    {x : VlbSchedule T L G V} (hx : IsVlbFeasible M B x) (t : Fin T) :
    x.eIntra t = (∑ i : Fin T with i ≤ t, x.pIntra i) * M.dt := by
  simpa using hx.intraEvol.eq_sum t

/-- Explicit cumulative-sum expression for inter-storage state of energy:
`e_{vt}^e = E_v^{init} - (∑_{i ≤ t} p_{vi}^{D,e}) * Δt`. -/
theorem IsVlbFeasible.eInter_eq {M : MarketInstance T L G} {B : VlbTranche V}
    {x : VlbSchedule T L G V} (hx : IsVlbFeasible M B x) (v : V) (t : Fin T) :
    x.eInter v t = B.eInit v - (∑ i : Fin T with i ≤ t, x.pInter v i) * M.dt := by
  have h := (hx.interEvol v).eq_sum t
  simp only [Finset.sum_neg_distrib, neg_mul] at h
  linarith

/-- Any VLB-feasible schedule projects to a basic-feasible physical schedule when
`M.eInit = ∑ v, B.eInit v`. -/
theorem IsVlbFeasible.isBasicFeasible_toBasic {M : MarketInstance T L G} {B : VlbTranche V}
    {x : VlbSchedule T L G V} (hx : IsVlbFeasible M B x) (hinit : M.eInit = ∑ v : V, B.eInit v) :
    IsBasicFeasible M x.toBasicSchedule where
  energyBal t := by
    have h := hx.energyBal t
    simp only [VlbSchedule.toBasicSchedule_d, VlbSchedule.toBasicSchedule_p,
      VlbSchedule.toBasicSchedule_pC, VlbSchedule.netCharge_def, VlbSchedule.totalInterDisch_def]
    linarith
  genNonneg g t := by simpa using hx.genNonneg g t
  genLeMax g t := by simpa using hx.genLeMax g t
  loadNonneg l t := by simpa using hx.loadNonneg l t
  loadLeMax l t := by simpa using hx.loadLeMax l t
  storageNonneg t := by simpa using hx.totalNonneg t
  storageLeCap t := by simpa using hx.totalLeCap t
  storageEvol := by
    refine storageEvolution_of_eq_sum fun t ↦ ?_
    simp only [VlbSchedule.toBasicSchedule_e, VlbSchedule.toBasicSchedule_pC,
      VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, VlbSchedule.netCharge_def,
      VlbSchedule.totalInterDisch_def]
    rw [hx.eIntra_eq t]
    have hInter : ∑ v : V, x.eInter v t =
        (∑ v : V, B.eInit v) -
          (∑ i : Fin T with i ≤ t, ∑ v : V, x.pInter v i) * M.dt := by
      have h1 : ∑ v : V, x.eInter v t =
          ∑ v : V, (B.eInit v - (∑ i : Fin T with i ≤ t, x.pInter v i) * M.dt) :=
        Finset.sum_congr rfl fun v _ ↦ hx.eInter_eq v t
      rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_comm]
    rw [hInter, hinit, Finset.sum_sub_distrib, sub_mul]
    ring

/-- Exact equivalence between the full VLB model and the reduced flow formulation for any `Δt ≥ 0`.
-/
theorem isVlbFeasible_iff_reduced {M : MarketInstance T L G} {B : VlbTranche V}
    (hdt : 0 ≤ M.dt) (x : VlbSchedule T L G V) :
    IsVlbFeasible M B x ↔
      IsVlbReducedFeasible M B x.d x.p x.pIntra x.pInter ∧
        x = mkVlbScheduleFromFlows M B x.d x.p x.pIntra x.pInter := by
  have hlast_filt : ∀ hT : 0 < T,
      (Finset.univ.filter fun i : Fin T ↦ i ≤ ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩) =
      Finset.univ := fun _ ↦ by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.le_iff_val_le_val]
    exact Nat.le_sub_one_of_lt i.isLt
  constructor
  · intro hx
    refine ⟨⟨hx.energyBal, hx.genNonneg, hx.genLeMax, hx.loadNonneg, hx.loadLeMax, ?_, ?_,
        hx.interDischNonneg, ?_, ?_⟩, ?_⟩
    · intro hT
      have h := hx.intraEndNonneg hT
      rw [hx.eIntra_eq, hlast_filt hT] at h
      exact h
    · intro t
      have h1 := hx.totalNonneg t
      have h2 := hx.totalLeCap t
      simp only [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def] at h1 h2
      rw [hx.eIntra_eq t] at h1 h2
      have hcongr : ∑ v : V, x.eInter v t =
          ∑ v : V, (B.eInit v - (∑ i : Fin T with i ≤ t, x.pInter v i) * M.dt) :=
        Finset.sum_congr rfl fun v _ ↦ hx.eInter_eq v t
      rw [hcongr] at h1 h2
      exact ⟨h1, h2⟩
    · intro v hT
      have h := hx.interEnergyNonneg v ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩
      rw [hx.eInter_eq, hlast_filt hT] at h
      exact h
    · intro hT
      have h := hx.endGeTarget hT
      simp only [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def] at h
      rw [hx.eIntra_eq, hlast_filt hT] at h
      have hcongr : ∑ v : V, x.eInter v ⟨T - 1, Nat.sub_lt hT Nat.one_pos⟩ =
          ∑ v : V, (B.eInit v - (∑ i : Fin T, x.pInter v i) * M.dt) :=
        Finset.sum_congr rfl fun v _ ↦ by rw [hx.eInter_eq, hlast_filt hT]
      rw [hcongr] at h
      exact h
    · ext x1 x2
      · simp
      · simp
      · rw [mkVlbScheduleFromFlows_eIntra]; exact hx.eIntra_eq x1
      · simp
      · rw [mkVlbScheduleFromFlows_eInter]; exact hx.eInter_eq x1 x2
      · simp
  · rintro ⟨hred, hx_eq⟩
    have heIntra : ∀ t, x.eIntra t = (∑ i : Fin T with i ≤ t, x.pIntra i) * M.dt := fun t ↦ by
      conv_lhs => rw [hx_eq]
      rw [mkVlbScheduleFromFlows_eIntra]
    have heInter : ∀ v t, x.eInter v t =
        B.eInit v - (∑ i : Fin T with i ≤ t, x.pInter v i) * M.dt := fun v t ↦ by
      conv_lhs => rw [hx_eq]
      rw [mkVlbScheduleFromFlows_eInter]
    refine ⟨hred.energyBal, hred.genNonneg, hred.genLeMax, hred.loadNonneg, hred.loadLeMax, ?_,
      ?_, ?_, ?_, ?_, ?_, hred.interDischNonneg, ?_⟩
    · exact storageEvolution_of_eq_sum fun t ↦ by rw [heIntra t, zero_add]
    · intro hT
      rw [heIntra, hlast_filt hT]
      exact hred.intraSumNonneg hT
    · intro v
      exact storageEvolution_of_eq_sum fun t ↦ by
        rw [heInter v t]
        simp only [Finset.sum_neg_distrib, neg_mul]
        ring
    · intro t
      simp only [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, heIntra, heInter]
      exact (hred.totalBounds t).1
    · intro t
      simp only [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, heIntra, heInter]
      exact (hred.totalBounds t).2
    · intro v t
      have hT : 0 < T := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 t
      have hsub : (∑ i : Fin T with i ≤ t, x.pInter v i) ≤ ∑ i : Fin T, x.pInter v i :=
        Finset.sum_le_univ_sum_of_nonneg fun i ↦ hred.interDischNonneg v i
      have hmul : (∑ i : Fin T with i ≤ t, x.pInter v i) * M.dt ≤
          (∑ i : Fin T, x.pInter v i) * M.dt :=
        mul_le_mul_of_nonneg_right hsub hdt
      have hend := hred.interEndNonneg v hT
      rw [heInter v t]
      linarith
    · intro hT
      simp only [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, heIntra, heInter,
        hlast_filt hT]
      exact hred.endGeTarget hT

/-- Constructing a full `VlbSchedule` from a reduced-feasible flow yields a VLB-feasible schedule
for any `Δt ≥ 0`. -/
theorem IsVlbReducedFeasible.isVlbFeasible {M : MarketInstance T L G} {B : VlbTranche V}
    {d : L → Fin T → ℝ} {p : G → Fin T → ℝ} {pIntra : Fin T → ℝ} {pInter : V → Fin T → ℝ}
    (hdt : 0 ≤ M.dt) (hred : IsVlbReducedFeasible M B d p pIntra pInter) :
    IsVlbFeasible M B (mkVlbScheduleFromFlows M B d p pIntra pInter) :=
  (isVlbFeasible_iff_reduced hdt (mkVlbScheduleFromFlows M B d p pIntra pInter)).mpr
    ⟨by simpa using hred, by simp⟩

/-- Any split market price equilibrium certifies primal optimality of `x` in the split model
(when `Δt ≥ 0`). -/
theorem IsSplitPriceEquilibrium.isSplitOptimal {M : MarketInstance T L G}
    {x : BasicSchedule T L G} {lam : Fin T → ℝ} (hdt : 0 ≤ M.dt)
    (heq : IsSplitPriceEquilibrium M x lam) :
    IsSplitOptimal M x := by
  rw [isSplitOptimal_iff]
  refine ⟨heq.feasible, fun x' hx' ↦ ?_⟩
  rw [isSplitFeasible_iff] at hx'
  rw [socialWelfareObj_eq_sum_surpluses M x' lam hx'.1.energyBal,
    socialWelfareObj_eq_sum_surpluses M x lam (isSplitFeasible_iff.mp heq.feasible).1.energyBal]
  have hload : loadSurplus M lam x'.d ≤ loadSurplus M lam x.d := by
    rw [loadSurplus_def, loadSurplus_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)
      hdt
    exact heq.loadOpt l t (x'.d l t) (hx'.1.loadNonneg l t) (hx'.1.loadLeMax l t)
  have hgen : genSurplus M lam x'.p ≤ genSurplus M lam x.p := by
    rw [genSurplus_def, genSurplus_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun g _ ↦ ?_)
      hdt
    exact heq.genOpt g t (x'.p g t) (hx'.1.genNonneg g t) (hx'.1.genLeMax g t)
  have hstor : basicStorageSurplus M.dt lam x'.pC ≤ basicStorageSurplus M.dt lam x.pC := by
    rw [basicStorageSurplus_def, basicStorageSurplus_def]
    exact heq.storageOpt x'.e x'.pC hx'.1.storageNonneg hx'.1.storageLeCap hx'.1.storageEvol hx'.2
  linarith

/-- VLB objective decomposes into load surplus, generator surplus, and VLB storage surplus under
the VLB energy balance constraint. -/
theorem vlbObj_eq_sum_surpluses (M : MarketInstance T L G) (B : VlbTranche V)
    (x : VlbSchedule T L G V) (lam : Fin T → ℝ)
    (hbal : ∀ t : Fin T,
      (∑ l : L, x.d l t) + x.pIntra t - (∑ g : G, x.p g t) - ∑ v : V, x.pInter v t = 0) :
    vlbObj M B x =
      loadSurplus M lam x.d + genSurplus M lam x.p +
        M.dt * ∑ t : Fin T,
          ((∑ v : V, (lam t - B.price v) * x.pInter v t) - lam t * x.pIntra t) := by
  rw [vlbObj_def, loadSurplus_def, genSurplus_def]
  have hsum :
      ∑ t : Fin T, ((∑ l : L, M.loadUtility l t * x.d l t) - (∑ g : G, M.genCost g t * x.p g t) -
        ∑ v : V, B.price v * x.pInter v t) =
      (∑ t : Fin T, ∑ l : L, (M.loadUtility l t - lam t) * x.d l t) +
      (∑ t : Fin T, ∑ g : G, (lam t - M.genCost g t) * x.p g t) +
      ∑ t : Fin T, ((∑ v : V, (lam t - B.price v) * x.pInter v t) - lam t * x.pIntra t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hl : ∑ l : L, (M.loadUtility l t - lam t) * x.d l t =
        (∑ l : L, M.loadUtility l t * x.d l t) - lam t * ∑ l : L, x.d l t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hg : ∑ g : G, (lam t - M.genCost g t) * x.p g t =
        lam t * (∑ g : G, x.p g t) - ∑ g : G, M.genCost g t * x.p g t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have hv : ∑ v : V, (lam t - B.price v) * x.pInter v t =
        lam t * (∑ v : V, x.pInter v t) - ∑ v : V, B.price v * x.pInter v t := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have ht := hbal t
    rw [hl, hg, hv]
    linear_combination lam t * ht
  rw [hsum]
  ring

/-- Any VLB price equilibrium certifies primal optimality of `x` in the VLB model (when `Δt ≥ 0`).
-/
theorem IsVlbPriceEquilibrium.isVlbOptimal {M : MarketInstance T L G} {B : VlbTranche V}
    {x : VlbSchedule T L G V} {lam : Fin T → ℝ} (hdt : 0 ≤ M.dt)
    (heq : IsVlbPriceEquilibrium M B x lam) :
    IsVlbOptimal M B x := by
  rw [isVlbOptimal_iff]
  refine ⟨heq.feasible, fun x' hx' ↦ ?_⟩
  rw [vlbObj_eq_sum_surpluses M B x' lam hx'.energyBal,
    vlbObj_eq_sum_surpluses M B x lam heq.feasible.energyBal]
  have hload : loadSurplus M lam x'.d ≤ loadSurplus M lam x.d := by
    rw [loadSurplus_def, loadSurplus_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun l _ ↦ ?_)
      hdt
    exact heq.loadOpt l t (x'.d l t) (hx'.loadNonneg l t) (hx'.loadLeMax l t)
  have hgen : genSurplus M lam x'.p ≤ genSurplus M lam x.p := by
    rw [genSurplus_def, genSurplus_def]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun g _ ↦ ?_)
      hdt
    exact heq.genOpt g t (x'.p g t) (hx'.genNonneg g t) (hx'.genLeMax g t)
  have hstor := heq.storageOpt x'.eIntra x'.pIntra x'.eInter x'.pInter
    hx'.intraEvol hx'.intraEndNonneg hx'.interEvol
    (fun t ↦ by simpa [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def] using
      hx'.totalNonneg t)
    (fun t ↦ by simpa [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def] using
      hx'.totalLeCap t)
    hx'.interEnergyNonneg hx'.interDischNonneg
    (fun hT ↦ by simpa [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def] using
      hx'.endGeTarget hT)
  linarith

end FoundationalTheorems

/-! ### 5. Horizon prefix/suffix splitting -/

section HorizonSplitting
variable {T₁ T₂ : ℕ} {L G : Type*}

/-- Left prefix market instance on the first `T₁` periods of a `(T₁ + T₂)`-period instance, with
terminal storage target set to `eEnd₁`. -/
@[expose] def MarketInstance.takeLeft (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) :
    MarketInstance T₁ L G where
  dt := M.dt
  loadUtility l t := M.loadUtility l (Fin.castAdd T₂ t)
  loadMax l t := M.loadMax l (Fin.castAdd T₂ t)
  genCost g t := M.genCost g (Fin.castAdd T₂ t)
  genMax g t := M.genMax g (Fin.castAdd T₂ t)
  storageCap := M.storageCap
  eInit := M.eInit
  eEnd := eEnd₁

@[simp, grind =] lemma MarketInstance.takeLeft_dt (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) :
    (M.takeLeft eEnd₁).dt = M.dt := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_loadUtility
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) (l : L) (t : Fin T₁) :
    (M.takeLeft eEnd₁).loadUtility l t = M.loadUtility l (Fin.castAdd T₂ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_loadMax
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) (l : L) (t : Fin T₁) :
    (M.takeLeft eEnd₁).loadMax l t = M.loadMax l (Fin.castAdd T₂ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_genCost
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) (g : G) (t : Fin T₁) :
    (M.takeLeft eEnd₁).genCost g t = M.genCost g (Fin.castAdd T₂ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_genMax
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) (g : G) (t : Fin T₁) :
    (M.takeLeft eEnd₁).genMax g t = M.genMax g (Fin.castAdd T₂ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_storageCap
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) :
    (M.takeLeft eEnd₁).storageCap = M.storageCap := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_eInit
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) :
    (M.takeLeft eEnd₁).eInit = M.eInit := by rfl

@[simp, grind =] lemma MarketInstance.takeLeft_eEnd
    (M : MarketInstance (T₁ + T₂) L G) (eEnd₁ : ℝ) :
    (M.takeLeft eEnd₁).eEnd = eEnd₁ := by rfl

/-- Right suffix market instance on the last `T₂` periods of a `(T₁ + T₂)`-period instance, with
initial storage level set to `eInit₂`. -/
@[expose] def MarketInstance.takeRight (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) :
    MarketInstance T₂ L G where
  dt := M.dt
  loadUtility l t := M.loadUtility l (Fin.natAdd T₁ t)
  loadMax l t := M.loadMax l (Fin.natAdd T₁ t)
  genCost g t := M.genCost g (Fin.natAdd T₁ t)
  genMax g t := M.genMax g (Fin.natAdd T₁ t)
  storageCap := M.storageCap
  eInit := eInit₂
  eEnd := M.eEnd

@[simp, grind =] lemma MarketInstance.takeRight_dt (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) :
    (M.takeRight eInit₂).dt = M.dt := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_loadUtility
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) (l : L) (t : Fin T₂) :
    (M.takeRight eInit₂).loadUtility l t = M.loadUtility l (Fin.natAdd T₁ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_loadMax
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) (l : L) (t : Fin T₂) :
    (M.takeRight eInit₂).loadMax l t = M.loadMax l (Fin.natAdd T₁ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_genCost
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) (g : G) (t : Fin T₂) :
    (M.takeRight eInit₂).genCost g t = M.genCost g (Fin.natAdd T₁ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_genMax
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) (g : G) (t : Fin T₂) :
    (M.takeRight eInit₂).genMax g t = M.genMax g (Fin.natAdd T₁ t) := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_storageCap
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) :
    (M.takeRight eInit₂).storageCap = M.storageCap := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_eInit
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) :
    (M.takeRight eInit₂).eInit = eInit₂ := by rfl

@[simp, grind =] lemma MarketInstance.takeRight_eEnd
    (M : MarketInstance (T₁ + T₂) L G) (eInit₂ : ℝ) :
    (M.takeRight eInit₂).eEnd = M.eEnd := by rfl

/-- Left `T₁`-period restriction of a basic schedule on `T₁ + T₂` periods. -/
@[expose] def BasicSchedule.takeLeft (x : BasicSchedule (T₁ + T₂) L G) : BasicSchedule T₁ L G where
  d l t := x.d l (Fin.castAdd T₂ t)
  p g t := x.p g (Fin.castAdd T₂ t)
  e t := x.e (Fin.castAdd T₂ t)
  pC t := x.pC (Fin.castAdd T₂ t)

@[simp, grind =]
lemma BasicSchedule.takeLeft_d (x : BasicSchedule (T₁ + T₂) L G) (l : L) (t : Fin T₁) :
    x.takeLeft.d l t = x.d l (Fin.castAdd T₂ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeLeft_p (x : BasicSchedule (T₁ + T₂) L G) (g : G) (t : Fin T₁) :
    x.takeLeft.p g t = x.p g (Fin.castAdd T₂ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeLeft_e (x : BasicSchedule (T₁ + T₂) L G) (t : Fin T₁) :
    x.takeLeft.e t = x.e (Fin.castAdd T₂ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeLeft_pC (x : BasicSchedule (T₁ + T₂) L G) (t : Fin T₁) :
    x.takeLeft.pC t = x.pC (Fin.castAdd T₂ t) := by rfl

/-- Right `T₂`-period restriction of a basic schedule on `T₁ + T₂` periods. -/
@[expose] def BasicSchedule.takeRight (x : BasicSchedule (T₁ + T₂) L G) : BasicSchedule T₂ L G where
  d l t := x.d l (Fin.natAdd T₁ t)
  p g t := x.p g (Fin.natAdd T₁ t)
  e t := x.e (Fin.natAdd T₁ t)
  pC t := x.pC (Fin.natAdd T₁ t)

@[simp, grind =]
lemma BasicSchedule.takeRight_d (x : BasicSchedule (T₁ + T₂) L G) (l : L) (t : Fin T₂) :
    x.takeRight.d l t = x.d l (Fin.natAdd T₁ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeRight_p (x : BasicSchedule (T₁ + T₂) L G) (g : G) (t : Fin T₂) :
    x.takeRight.p g t = x.p g (Fin.natAdd T₁ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeRight_e (x : BasicSchedule (T₁ + T₂) L G) (t : Fin T₂) :
    x.takeRight.e t = x.e (Fin.natAdd T₁ t) := by rfl

@[simp, grind =]
lemma BasicSchedule.takeRight_pC (x : BasicSchedule (T₁ + T₂) L G) (t : Fin T₂) :
    x.takeRight.pC t = x.pC (Fin.natAdd T₁ t) := by rfl

/-- Social welfare over `T₁ + T₂` periods splits additively into the left `T₁` and right `T₂`
sub-interval social welfares. -/
theorem socialWelfareObj_split [Fintype L] [Fintype G]
    (M : MarketInstance (T₁ + T₂) L G) (x : BasicSchedule (T₁ + T₂) L G)
    (eEnd₁ eInit₂ : ℝ) :
    socialWelfareObj M x =
      socialWelfareObj (M.takeLeft eEnd₁) x.takeLeft +
        socialWelfareObj (M.takeRight eInit₂) x.takeRight := by
  simp only [socialWelfareObj_def, MarketInstance.takeLeft_dt,
    MarketInstance.takeLeft_loadUtility, MarketInstance.takeLeft_genCost,
    MarketInstance.takeRight_dt, MarketInstance.takeRight_loadUtility,
    MarketInstance.takeRight_genCost, BasicSchedule.takeLeft_d, BasicSchedule.takeLeft_p,
    BasicSchedule.takeRight_d, BasicSchedule.takeRight_p, Fin.sum_univ_add, mul_add]

private lemma storageEvolution_spliceLeft {M : MarketInstance (T₁ + T₂) L G}
    {x : BasicSchedule (T₁ + T₂) L G} (hT₁ : 0 < T₁)
    (hevol : StorageEvolution M.eInit M.dt x.e x.pC)
    {e' pC' : Fin T₁ → ℝ}
    (hev' : StorageEvolution M.eInit M.dt e' pC')
    (hend' : e' ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ =
      x.e (Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩)) :
    StorageEvolution M.eInit M.dt
      (fun s : Fin (T₁ + T₂) ↦ if hs : s.val < T₁ then e' ⟨s.val, hs⟩ else x.e s)
      (fun s : Fin (T₁ + T₂) ↦ if hs : s.val < T₁ then pC' ⟨s.val, hs⟩ else x.pC s) := by
  rw [storageEvolution_iff] at hevol hev' ⊢
  intro s
  by_cases hs : s.val < T₁
  · have ht := hev' ⟨s.val, hs⟩
    by_cases ht0 : s.val = 0
    · simp only [ht0, ↓reduceIte] at ht
      simp only [ht0, ↓reduceIte, dite_eq_left hT₁]
      exact ht
    · have hprev_lt : s.val - 1 < T₁ := by omega
      have ht' : (⟨s.val, hs⟩ : Fin T₁).val ≠ 0 := ht0
      simp only [ht', ↓reduceIte] at ht
      simp only [ht0, ↓reduceIte, dite_eq_left hs, dite_eq_left hprev_lt]
      exact ht
  · have hspos : s.val ≠ 0 := by omega
    have hxs := hevol s
    simp only [hspos, ↓reduceIte, dite_eq_right hs] at hxs ⊢
    by_cases hprev_lt : s.val - 1 < T₁
    · have hprev_idx : s.val - 1 = T₁ - 1 := by omega
      have hprev_eq : (⟨s.val - 1, hprev_lt⟩ : Fin T₁) =
          ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := Fin.ext hprev_idx
      have hprev_eq' : (⟨s.val - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := Fin.ext hprev_idx
      rw [dite_eq_left hprev_lt, hprev_eq, hend']
      rw [hprev_eq'] at hxs
      exact hxs
    · rw [dite_eq_right hprev_lt]
      exact hxs

private lemma storageEvolution_spliceRight {M : MarketInstance (T₁ + T₂) L G}
    {x : BasicSchedule (T₁ + T₂) L G} (hT₁ : 0 < T₁)
    (hevol : StorageEvolution M.eInit M.dt x.e x.pC)
    {e' pC' : Fin T₂ → ℝ}
    (hev' : StorageEvolution
      (x.e (Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩)) M.dt e' pC') :
    StorageEvolution M.eInit M.dt
      (fun s : Fin (T₁ + T₂) ↦
        if hs : s.val < T₁ then x.e s else e' ⟨s.val - T₁, by omega⟩)
      (fun s : Fin (T₁ + T₂) ↦
        if hs : s.val < T₁ then x.pC s else pC' ⟨s.val - T₁, by omega⟩) := by
  rw [storageEvolution_iff] at hevol hev' ⊢
  intro s
  by_cases hs : s.val < T₁
  · have hxs := hevol s
    by_cases hs0 : s.val = 0
    · simp only [hs0, ↓reduceIte] at hxs
      simp only [hs0, ↓reduceIte, dite_eq_left hT₁]
      exact hxs
    · have hprev_lt : s.val - 1 < T₁ := by omega
      simp only [hs0, ↓reduceIte, dite_eq_left hs, dite_eq_left hprev_lt] at hxs ⊢
      exact hxs
  · have hspos : s.val ≠ 0 := by omega
    have ht := hev' ⟨s.val - T₁, by omega⟩
    simp only [hspos, ↓reduceIte, dite_eq_right hs]
    by_cases ht0 : s.val - T₁ = 0
    · have hidx : (⟨s.val - T₁, by omega⟩ : Fin T₂) = ⟨0, by omega⟩ := Fin.ext ht0
      simp only [ht0, ↓reduceIte] at ht
      have hprev_lt : s.val - 1 < T₁ := by omega
      have hprev_eq' : (⟨s.val - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := Fin.ext (by simp; omega)
      rw [dite_eq_left hprev_lt, hprev_eq', hidx]
      exact ht
    · have ht0' : (⟨s.val - T₁, by omega⟩ : Fin T₂).val ≠ 0 := ht0
      simp only [ht0', ↓reduceIte] at ht
      have hprev_nlt : ¬ (s.val - 1 < T₁) := by omega
      have hprev_eq : (⟨s.val - 1 - T₁, by omega⟩ : Fin T₂) =
          ⟨s.val - T₁ - 1, by omega⟩ := Fin.ext (by simp; omega)
      rw [dite_eq_right hprev_nlt, hprev_eq]
      exact ht

/-- Restricting a `(T₁ + T₂)`-period split price equilibrium `(x, lam)` to left and right
subintervals with boundary target/initial storage equal to `x.e (T₁ - 1)` produces split price
equilibria on both subintervals (assuming `0 < T₁`), preserving optimal social welfare. -/
theorem IsSplitPriceEquilibrium.restrict_two [Fintype L] [Fintype G]
    {M : MarketInstance (T₁ + T₂) L G} {x : BasicSchedule (T₁ + T₂) L G}
    {lam : Fin (T₁ + T₂) → ℝ} (hT₁ : 0 < T₁)
    (heq : IsSplitPriceEquilibrium M x lam) :
    let eMid := x.e (Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩)
    IsSplitPriceEquilibrium (M.takeLeft eMid) x.takeLeft (fun t ↦ lam (Fin.castAdd T₂ t)) ∧
    IsSplitPriceEquilibrium (M.takeRight eMid) x.takeRight (fun t ↦ lam (Fin.natAdd T₁ t)) := by
  intro eMid
  have hfeas := (isSplitFeasible_iff.mp heq.feasible).1
  have hend_full := (isSplitFeasible_iff.mp heq.feasible).2
  have hevol := hfeas.storageEvol
  have hev1 : StorageEvolution M.eInit M.dt x.takeLeft.e x.takeLeft.pC := by
    rw [storageEvolution_iff]
    intro t
    have ht := (storageEvolution_iff.mp hevol) (Fin.castAdd T₂ t)
    simp only [BasicSchedule.takeLeft_e, BasicSchedule.takeLeft_pC]
    by_cases ht0 : t.val = 0
    · simp only [Fin.val_castAdd, ht0, ↓reduceIte] at ht ⊢; exact ht
    · have hcast : (⟨(Fin.castAdd T₂ t).val - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.castAdd T₂ ⟨t.val - 1, by omega⟩ := by ext; simp
      have ht' : (Fin.castAdd T₂ t).val ≠ 0 := by simpa [Fin.val_castAdd] using ht0
      simp only [ht', ↓reduceIte, hcast] at ht; simpa [ht0] using ht
  have hev2 : StorageEvolution eMid M.dt x.takeRight.e x.takeRight.pC := by
    rw [storageEvolution_iff]
    intro t
    have ht := (storageEvolution_iff.mp hevol) (Fin.natAdd T₁ t)
    have htpos : (Fin.natAdd T₁ t).val ≠ 0 := by simp only [Fin.val_natAdd]; omega
    simp only [htpos, ↓reduceIte] at ht
    simp only [BasicSchedule.takeRight_e, BasicSchedule.takeRight_pC]
    by_cases ht0 : t.val = 0
    · have hprev : (⟨(Fin.natAdd T₁ t).val - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.castAdd T₂ ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := by ext; simp [ht0]
      simp only [ht0, ↓reduceIte]; rw [hprev] at ht; exact ht
    · have hprev : (⟨(Fin.natAdd T₁ t).val - 1, by omega⟩ : Fin (T₁ + T₂)) =
          Fin.natAdd T₁ ⟨t.val - 1, by omega⟩ := by ext; simp; omega
      simp only [ht0, ↓reduceIte]; rw [hprev] at ht; exact ht
  have hleft_feas : IsSplitFeasible (M.takeLeft eMid) x.takeLeft := by
    rw [isSplitFeasible_iff]
    refine ⟨⟨fun t ↦ hfeas.energyBal (Fin.castAdd T₂ t),
      fun g t ↦ hfeas.genNonneg g (Fin.castAdd T₂ t),
      fun g t ↦ hfeas.genLeMax g (Fin.castAdd T₂ t),
      fun l t ↦ hfeas.loadNonneg l (Fin.castAdd T₂ t),
      fun l t ↦ hfeas.loadLeMax l (Fin.castAdd T₂ t),
      fun t ↦ hfeas.storageNonneg (Fin.castAdd T₂ t),
      fun t ↦ hfeas.storageLeCap (Fin.castAdd T₂ t), hev1⟩, fun _ ↦ rfl⟩
  have hright_feas : IsSplitFeasible (M.takeRight eMid) x.takeRight := by
    rw [isSplitFeasible_iff]
    refine ⟨⟨fun t ↦ hfeas.energyBal (Fin.natAdd T₁ t),
      fun g t ↦ hfeas.genNonneg g (Fin.natAdd T₁ t),
      fun g t ↦ hfeas.genLeMax g (Fin.natAdd T₁ t),
      fun l t ↦ hfeas.loadNonneg l (Fin.natAdd T₁ t),
      fun l t ↦ hfeas.loadLeMax l (Fin.natAdd T₁ t),
      fun t ↦ hfeas.storageNonneg (Fin.natAdd T₁ t),
      fun t ↦ hfeas.storageLeCap (Fin.natAdd T₁ t), hev2⟩, ?_⟩
    intro hT₂
    have hTsum : 0 < T₁ + T₂ := lt_of_lt_of_le hT₂ (Nat.le_add_left T₂ T₁)
    have hlast : Fin.natAdd T₁ ⟨T₂ - 1, Nat.sub_lt hT₂ Nat.one_pos⟩ =
        ⟨T₁ + T₂ - 1, Nat.sub_lt hTsum Nat.one_pos⟩ := by ext; simp; omega
    have h := hend_full hTsum
    simpa [BasicSchedule.takeRight_e, MarketInstance.takeRight_eEnd, hlast] using h
  refine ⟨⟨hleft_feas, fun l t d' hd0 hdM ↦ heq.loadOpt l (Fin.castAdd T₂ t) d' hd0 hdM,
      fun g t p' hp0 hpM ↦ heq.genOpt g (Fin.castAdd T₂ t) p' hp0 hpM, ?_⟩,
    ⟨hright_feas, fun l t d' hd0 hdM ↦ heq.loadOpt l (Fin.natAdd T₁ t) d' hd0 hdM,
      fun g t p' hp0 hpM ↦ heq.genOpt g (Fin.natAdd T₁ t) p' hp0 hpM, ?_⟩⟩
  · intro e' pC' he0 heC hev' hend'
    simp only [MarketInstance.takeLeft_dt, MarketInstance.takeLeft_eInit,
      MarketInstance.takeLeft_storageCap, MarketInstance.takeLeft_eEnd] at heC hev' hend' ⊢
    let eFull : Fin (T₁ + T₂) → ℝ := fun s ↦
      if hs : s.val < T₁ then e' ⟨s.val, hs⟩ else x.e s
    let pCFull : Fin (T₁ + T₂) → ℝ := fun s ↦
      if hs : s.val < T₁ then pC' ⟨s.val, hs⟩ else x.pC s
    have hst := heq.storageOpt eFull pCFull
      (fun s ↦ by by_cases hs : s.val < T₁ <;> simp [eFull, hs, he0, hfeas.storageNonneg])
      (fun s ↦ by by_cases hs : s.val < T₁ <;> simp [eFull, hs, heC, hfeas.storageLeCap])
      (storageEvolution_spliceLeft hT₁ hevol hev' (hend' hT₁))
      (fun hTsum ↦ by
        rcases eq_or_ne T₂ 0 with rfl | hT₂0
        · have hlt : T₁ + 0 - 1 < T₁ := by omega
          have h1 : (⟨T₁ + 0 - 1, hlt⟩ : Fin T₁) =
              ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := Fin.ext (by simp)
          have h3 : (⟨T₁ + 0 - 1, Nat.sub_lt hTsum Nat.one_pos⟩ : Fin (T₁ + 0)) =
              Fin.castAdd 0 ⟨T₁ - 1, Nat.sub_lt hT₁ Nat.one_pos⟩ := Fin.ext (by simp)
          dsimp only [eFull]; rw [dite_eq_left hlt, h1, hend' hT₁]; dsimp only [eMid]; rw [← h3]
          exact hend_full hTsum
        · have hn : ¬ (T₁ + T₂ - 1 < T₁) := by omega
          dsimp only [eFull]; rw [dite_eq_right hn]; exact hend_full hTsum)
    have hL : ∀ t : Fin T₁, pCFull (Fin.castAdd T₂ t) = pC' t := fun t ↦ by
      simp [pCFull, Fin.castAdd]
    have hR : ∀ t : Fin T₂, pCFull (Fin.natAdd T₁ t) = x.pC (Fin.natAdd T₁ t) := fun t ↦ by
      have hn : ¬ (T₁ + t.val < T₁) := by omega
      simp [pCFull, hn]
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hst
    simp only [hL, hR, mul_add] at hst
    simp only [BasicSchedule.takeLeft_pC]
    linarith
  · intro e' pC' he0 heC hev' hend'
    simp only [MarketInstance.takeRight_dt, MarketInstance.takeRight_eInit,
      MarketInstance.takeRight_storageCap, MarketInstance.takeRight_eEnd] at heC hev' hend' ⊢
    let eFull : Fin (T₁ + T₂) → ℝ := fun s ↦
      if hs : s.val < T₁ then x.e s else e' ⟨s.val - T₁, by omega⟩
    let pCFull : Fin (T₁ + T₂) → ℝ := fun s ↦
      if hs : s.val < T₁ then x.pC s else pC' ⟨s.val - T₁, by omega⟩
    have hst := heq.storageOpt eFull pCFull
      (fun s ↦ by by_cases hs : s.val < T₁ <;> simp [eFull, hs, hfeas.storageNonneg, he0])
      (fun s ↦ by by_cases hs : s.val < T₁ <;> simp [eFull, hs, hfeas.storageLeCap, heC])
      (storageEvolution_spliceRight hT₁ hevol hev')
      (fun hTsum ↦ by
        rcases eq_or_ne T₂ 0 with rfl | hT₂0
        · have hlt : T₁ + 0 - 1 < T₁ := by omega
          dsimp only [eFull]; rw [dite_eq_left hlt]; exact hend_full hTsum
        · have hT₂ : 0 < T₂ := Nat.pos_of_ne_zero hT₂0
          have hn : ¬ (T₁ + T₂ - 1 < T₁) := by omega
          have hlast : (⟨T₁ + T₂ - 1 - T₁, by omega⟩ : Fin T₂) =
              ⟨T₂ - 1, Nat.sub_lt hT₂ Nat.one_pos⟩ := Fin.ext (by simp; omega)
          dsimp only [eFull]; rw [dite_eq_right hn, hlast]; exact hend' hT₂)
    have hL : ∀ t : Fin T₁, pCFull (Fin.castAdd T₂ t) = x.pC (Fin.castAdd T₂ t) := fun t ↦ by
      simp [pCFull, Fin.castAdd]
    have hR : ∀ t : Fin T₂, pCFull (Fin.natAdd T₁ t) = pC' t := fun t ↦ by
      have hn : ¬ (T₁ + t.val < T₁) := by omega
      simp [pCFull, hn]
    rw [Fin.sum_univ_add, Fin.sum_univ_add] at hst
    simp only [hL, hR, mul_add] at hst
    simp only [BasicSchedule.takeRight_pC]
    linarith

end HorizonSplitting

/-! ### 6. Non-degenerate market equilibrium witness -/

section Witness

/-- Concrete non-degenerate two-period witness inhabiting `IsSplitPriceEquilibrium`,
`IsVlbPriceEquilibrium`, `NoSimultaneousChargeDischarge`, and `IsUpdateOptimal` with `Δt = 1`,
storage capacity `Ē = 1`, charging in period `0`, and discharging in period `1`. -/
theorem MarketInstance.exists_nonneg_splitPriceEquilibrium :
    ∃ (M : MarketInstance 2 (Fin 1) (Fin 1)) (B : VlbTranche (Fin 1))
      (xSplit : BasicSchedule 2 (Fin 1) (Fin 1)) (xVlb : VlbSchedule 2 (Fin 1) (Fin 1) (Fin 1))
      (lam : Fin 2 → ℝ) (u : UpdateSplit 2),
      0 < M.dt ∧ 0 < M.storageCap ∧ (∀ t : Fin 2, 0 < lam t) ∧
      IsSplitPriceEquilibrium M xSplit lam ∧ IsVlbPriceEquilibrium M B xVlb lam ∧
      NoSimultaneousChargeDischarge xVlb ∧ IsUpdateOptimal M.dt lam xVlb.pIntra u ∧
      xVlb.toBasicSchedule = xSplit ∧ 0 < socialWelfareObj M xSplit := by
  let M : MarketInstance 2 (Fin 1) (Fin 1) :=
    { dt := 1, loadUtility := fun _ t ↦ if t = 0 then 2 else 10
      loadMax := fun _ t ↦ if t = 0 then 0 else 1, genCost := fun _ t ↦ if t = 0 then 2 else 9
      genMax := fun _ _ ↦ 2, storageCap := 1, eInit := 0, eEnd := 0 }
  let B : VlbTranche (Fin 1) := ⟨fun _ ↦ 2, fun _ ↦ 0⟩
  let xSplit : BasicSchedule 2 (Fin 1) (Fin 1) :=
    { d := fun _ t ↦ if t = 0 then 0 else 1, p := fun _ t ↦ if t = 0 then 1 else 0
      e := fun t ↦ if t = 0 then 1 else 0, pC := fun t ↦ if t = 0 then 1 else -1 }
  let xVlb : VlbSchedule 2 (Fin 1) (Fin 1) (Fin 1) :=
    { d := fun _ t ↦ if t = 0 then 0 else 1, p := fun _ t ↦ if t = 0 then 1 else 0
      eIntra := fun t ↦ if t = 0 then 1 else 0, pIntra := fun t ↦ if t = 0 then 1 else -1
      eInter := fun _ _ ↦ 0, pInter := fun _ _ ↦ 0 }
  let lam : Fin 2 → ℝ := fun t ↦ if t = 0 then 2 else 9
  let u : UpdateSplit 2 := ⟨fun t ↦ if t = 0 then 1 else -1, fun _ ↦ 0⟩
  refine ⟨M, B, xSplit, xVlb, lam, u, by norm_num [M], by norm_num [M],
    fun t ↦ by fin_cases t <;> norm_num [lam], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨⟨fun t ↦ by fin_cases t <;> norm_num [M, xSplit],
        fun g t ↦ by fin_cases g; fin_cases t <;> norm_num [xSplit],
        fun g t ↦ by fin_cases g; fin_cases t <;> norm_num [M, xSplit],
        fun l t ↦ by fin_cases l; fin_cases t <;> norm_num [xSplit],
        fun l t ↦ by fin_cases l; fin_cases t <;> norm_num [M, xSplit],
        fun t ↦ by fin_cases t <;> norm_num [xSplit],
        fun t ↦ by fin_cases t <;> norm_num [M, xSplit],
        fun t ↦ by fin_cases t <;> norm_num [M, xSplit]⟩, fun _ ↦ by norm_num [M, xSplit]⟩,
      fun l t d' hd0 hdM ↦ by
        fin_cases l; fin_cases t <;> dsimp only [M, xSplit, lam] at hdM ⊢ <;>
          norm_num at hdM <;> norm_num; linarith,
      fun g t p' hp0 hpM ↦ by
        fin_cases g; fin_cases t <;> dsimp only [M, xSplit, lam] <;> norm_num,
      fun e' pC' he0 heC hev' hend' ↦ by
        have h0 := hev' 0; have h1 := hev' 1; have hend0 := hend' (by decide)
        have h00 := he0 0; have h0C := heC 0
        change e' 0 = 0 + pC' 0 * 1 at h0; change e' 1 = e' 0 + pC' 1 * 1 at h1
        change e' 1 = 0 at hend0; change e' 0 ≤ 1 at h0C
        simp only [Fin.sum_univ_two, Fin.isValue, M, xSplit, lam]; norm_num; linarith⟩
  · refine ⟨⟨fun t ↦ by fin_cases t <;> norm_num [xVlb],
        fun g t ↦ by fin_cases g; fin_cases t <;> norm_num [xVlb],
        fun g t ↦ by fin_cases g; fin_cases t <;> norm_num [M, xVlb],
        fun l t ↦ by fin_cases l; fin_cases t <;> norm_num [xVlb],
        fun l t ↦ by fin_cases l; fin_cases t <;> norm_num [M, xVlb],
        fun t ↦ by fin_cases t <;> norm_num [M, xVlb], fun _ ↦ by norm_num [xVlb],
        fun v t ↦ by fin_cases v; fin_cases t <;> norm_num [M, B, xVlb],
        fun t ↦ by fin_cases t <;>
          simp [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, xVlb],
        fun t ↦ by fin_cases t <;>
          simp [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, M, xVlb],
        fun v t ↦ by fin_cases v; fin_cases t <;> norm_num [xVlb],
        fun v t ↦ by fin_cases v; fin_cases t <;> norm_num [xVlb],
        fun _ ↦ by simp [VlbSchedule.totalEnergy_def, VlbSchedule.totalInterEnergy_def, M, xVlb]⟩,
      fun l t d' hd0 hdM ↦ by
        fin_cases l; fin_cases t <;> dsimp only [M, xVlb, lam] at hdM ⊢ <;>
          norm_num at hdM <;> norm_num; linarith,
      fun g t p' hp0 hpM ↦ by
        fin_cases g; fin_cases t <;> dsimp only [M, xVlb, lam] <;> norm_num,
      fun eIntra' pIntra' eInter' pInter' hevI' hIend' hevE' _ htotC heE_nn hpE_nn _ ↦ by
        have hI0 := hevI' 0; have hI1 := hevI' 1
        have hE0 := hevE' 0 0; have hE1 := hevE' 0 1; have hC0 := htotC 0
        have hE01 := heE_nn 0 1; have hp0 := hpE_nn 0 0; have hp1 := hpE_nn 0 1
        have hIend0 := hIend' (by decide)
        change eIntra' 0 = 0 + pIntra' 0 * 1 at hI0; change eIntra' 1 =
          eIntra' 0 + pIntra' 1 * 1 at hI1
        change eInter' 0 0 = 0 + -pInter' 0 0 * 1 at hE0
        change eInter' 0 1 = eInter' 0 0 + -pInter' 0 1 * 1 at hE1
        simp only [Fin.sum_univ_one] at hC0
        change eIntra' 0 + eInter' 0 0 ≤ 1 at hC0
        change 0 ≤ eInter' 0 1 at hE01; change 0 ≤ eIntra' 1 at hIend0
        simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, M, B, xVlb, lam]
        norm_num; linarith⟩
  · intro t _; fin_cases t <;> simp [VlbSchedule.totalInterDisch_def, xVlb]
  · refine ⟨⟨by norm_num [Fin.sum_univ_two, lam, u], by norm_num [Fin.sum_univ_two, u],
        fun t ↦ by fin_cases t <;> norm_num [xVlb, u],
        fun t ht ↦ by fin_cases t <;> dsimp only [xVlb, u] at ht ⊢,
        fun t ht ↦ by
          fin_cases t <;> dsimp only [xVlb, u] at ht ⊢
          · norm_num
          · norm_num at ht,
        fun t ↦ by fin_cases t <;> norm_num [u]⟩,
      fun u' hu' ↦ by
        have h0 := hu'.totalEq 0; have h1 := hu'.totalEq 1
        have hd1 := hu'.dischLocal 1 (by norm_num [xVlb]); have hm0 := hu'.movNonneg 0
        rw [localProfit_def, localProfit_def]
        simp only [Fin.sum_univ_two, Fin.isValue, M, xVlb, lam, u] at h0 h1 hd1 ⊢
        norm_num at h0 h1 hd1 ⊢; linarith⟩
  · ext l t
    · simp [xVlb, xSplit]
    · simp [xVlb, xSplit]
    · fin_cases l <;>
        simp [VlbSchedule.toBasicSchedule_e, VlbSchedule.totalEnergy_def,
          VlbSchedule.totalInterEnergy_def, xVlb, xSplit]
    · fin_cases l <;>
        simp [VlbSchedule.toBasicSchedule_pC, VlbSchedule.netCharge_def,
          VlbSchedule.totalInterDisch_def, xVlb, xSplit]
  · norm_num [socialWelfareObj_def, Fin.sum_univ_two, M, xSplit]

end Witness

end

end Optimization
