/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.EReal.Operations

import Mathlib.Data.EReal.Inv
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FinCases

/-!
# Directed Routing Networks, Time-Window Sets, and Two-Stage Stochastic Routing

Foundational carriers and basic structural results for capacitated vehicle routing with time windows
(`VRPTW`) and finite-scenario two-stage stochastic time-window assignment vehicle routing
(`TWAVRP`) over a directed graph on depot `none` and customer vertices `some i` (`i : C`), all
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.VehicleRouting.RoutingNetwork`: deterministic operational parameters on
  `Digraph (Option C)` (depot window, vehicle capacity, arc transportation costs, arc travel
  times, customer demands, and customer service times), together with
  `PaperLib.VehicleRouting.RoutingNetwork.serviceTimeExt`.
- `PaperLib.VehicleRouting.TimeWindowSet`: feasible endogenous time-window set for a customer,
  either continuous (fixed-width subintervals of an exogenous window) or discrete (a nonempty finite
  sequence of candidate windows with strictly increasing lower and upper endpoints), together with
  `IsContinuous`, `IsDiscrete`, `exogWindow`, `IsFeasible`, and `maxWidth`.
- `PaperLib.VehicleRouting.chainArcs`, `PaperLib.VehicleRouting.routeArcs`,
  `PaperLib.VehicleRouting.routeCost`, `PaperLib.VehicleRouting.routeSetCost`,
  `PaperLib.VehicleRouting.routeDemand`, `PaperLib.VehicleRouting.RouteUsesGraphArcs`,
  `PaperLib.VehicleRouting.IsElementaryRoute`, `PaperLib.VehicleRouting.IsRouteSetFor`,
  `PaperLib.VehicleRouting.RouteArrivalFeasible`, `PaperLib.VehicleRouting.arrivalTimeSet`,
  `PaperLib.VehicleRouting.feasibleRouteSets`, and `PaperLib.VehicleRouting.vrptwOptVal`: route
  primitives, arrival-time polytopes, and deterministic `VRPTW` optimal value.
- `PaperLib.VehicleRouting.TwavrpProblem`: finite-scenario sample-average two-stage stochastic
  time-window assignment vehicle routing instance, together with `exogWindows`,
  `IsFeasibleAssignment`, `PaperLib.VehicleRouting.expectedRoutingCost`, `IsFeasibleSolution`,
  `optVal`, and `conceptualOptVal`.

## Main results

- `PaperLib.VehicleRouting.TimeWindowSet.isContinuous_or_isDiscrete`,
  `PaperLib.VehicleRouting.TimeWindowSet.not_isContinuous_and_isDiscrete`,
  `PaperLib.VehicleRouting.TimeWindowSet.mem_continuous_iff`,
  `PaperLib.VehicleRouting.TimeWindowSet.mem_continuous_iff_exists`,
  `PaperLib.VehicleRouting.TimeWindowSet.le_exogWindow_of_mem`,
  `PaperLib.VehicleRouting.TimeWindowSet.length_le_maxWidth`,
  `PaperLib.VehicleRouting.TimeWindowSet.exists_mem_length_eq_maxWidth`,
  `PaperLib.VehicleRouting.TimeWindowSet.nonempty_mem`: structural properties and membership
  characterizations of continuous and discrete time-window sets.
- `PaperLib.VehicleRouting.arrivalTimeSet_mono`,
  `PaperLib.VehicleRouting.feasibleRouteSets_mono`,
  `PaperLib.VehicleRouting.le_vrptwOptVal`,
  `PaperLib.VehicleRouting.vrptwOptVal_anti`, `PaperLib.VehicleRouting.finite_isRouteSetFor`,
  `PaperLib.VehicleRouting.finite_feasibleRouteSets`,
  `PaperLib.VehicleRouting.exists_optimal_routeSet`,
  `PaperLib.VehicleRouting.vrptwOptVal_ne_top_iff`: monotonicity, lower bounds, finiteness of valid
  and feasible route sets for finite `C`, and attainment of `VRPTW`.
- `PaperLib.VehicleRouting.TwavrpProblem.nonempty_scenarios`,
  `PaperLib.VehicleRouting.TwavrpProblem.le_exogWindows_of_feasible`,
  `PaperLib.VehicleRouting.expectedRoutingCost_eq_sum`,
  `PaperLib.VehicleRouting.expectedRoutingCost_nonneg`,
  `PaperLib.VehicleRouting.TwavrpProblem.optVal_le_of_feasible`,
  `PaperLib.VehicleRouting.TwavrpProblem.le_optVal`,
  `PaperLib.VehicleRouting.TwavrpProblem.optVal_nonneg`,
  `PaperLib.VehicleRouting.TwavrpProblem.conceptualOptVal_le_of_feasible`,
  `PaperLib.VehicleRouting.TwavrpProblem.le_conceptualOptVal`,
  `PaperLib.VehicleRouting.TwavrpProblem.conceptualOptVal_nonneg`,
  `PaperLib.VehicleRouting.TwavrpProblem.conceptualOptVal_le_optVal`,
  `PaperLib.VehicleRouting.exists_nondegenerate_twavrp_solution`: basic properties of `TWAVRP`
  instances, objective bounds and comparison, and non-degeneracy witness.

## References

* [M. Aigner, *Combinatorial theory*][aigner1997] (1997), Classics in Mathematics, Chapter I,
  doi:10.1007/978-3-642-59101-3, ISBN 3-540-61787-6, MR1434477.
* [S. P. Boyd and L. Vandenberghe, *Convex Optimization*][boydVandenberghe2004] (2004), Cambridge
  University Press, Ch. 2 & Ch. 4, ISBN 978-0-521-83378-3.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), Graduate Texts in Mathematics 173, Ch. 1 & Ch.
  10, doi:10.1007/978-3-662-70107-2.

## Tags

vehicle routing, time windows, stochastic optimization, directed graph, polytope
-/

public section

namespace PaperLib.VehicleRouting

/-- Deterministic operational realization for a single scenario on depot `none` and customers
`some i` (`i : C`), over a directed graph `Digraph (Option C)`. -/
@[ext]
structure RoutingNetwork (C : Type*) where
  /-- Underlying directed graph `G = (V, A)` on `V = {0} ∪ V_C`. -/
  graph : Digraph (Option C)
  /-- Depot operating time window `[e_0, ℓ_0]`. -/
  depotWindow : NonemptyInterval ℝ
  /-- Common vehicle capacity `Q ≥ 0`. -/
  capacity : ℝ
  /-- Nonnegativity of vehicle capacity. -/
  capacity_nonneg : 0 ≤ capacity
  /-- Arc transportation cost `c_{ij} ≥ 0`. -/
  cost : Option C → Option C → ℝ
  /-- Nonnegativity of arc costs. -/
  cost_nonneg : ∀ u v, 0 ≤ cost u v
  /-- Arc travel time `t_{ij} ≥ 0`. -/
  travelTime : Option C → Option C → ℝ
  /-- Nonnegativity of arc travel times. -/
  travelTime_nonneg : ∀ u v, 0 ≤ travelTime u v
  /-- Customer demand `q_i ≥ 0`. -/
  demand : C → ℝ
  /-- Nonnegativity of customer demands. -/
  demand_nonneg : ∀ i, 0 ≤ demand i
  /-- Customer service time `u_i ≥ 0`. -/
  serviceTime : C → ℝ
  /-- Nonnegativity of customer service times. -/
  serviceTime_nonneg : ∀ i, 0 ≤ serviceTime i

/-- Service time extended to all vertices `Option C`, with `0` at the depot `none`. -/
def RoutingNetwork.serviceTimeExt {C : Type*} (θ : RoutingNetwork C) : Option C → ℝ
  | none => 0
  | some i => θ.serviceTime i

/-- Extended service time at the depot `none` is `0`. -/
@[simp]
theorem RoutingNetwork.serviceTimeExt_none {C : Type*} (θ : RoutingNetwork C) :
    θ.serviceTimeExt none = 0 := by rfl

/-- Extended service time at a customer `some i` equals `θ.serviceTime i`. -/
@[simp]
theorem RoutingNetwork.serviceTimeExt_some {C : Type*} (θ : RoutingNetwork C) (i : C) :
    θ.serviceTimeExt (some i) = θ.serviceTime i := by rfl

/-- Extended service times are nonnegative at every vertex. -/
theorem RoutingNetwork.serviceTimeExt_nonneg {C : Type*} (θ : RoutingNetwork C) (v : Option C) :
    0 ≤ θ.serviceTimeExt v := by
  cases v with
  | none => simp
  | some i => exact θ.serviceTime_nonneg i

/-- Feasible endogenous time-window set for a customer, either continuous (all subintervals of an
exogenous window `[e, ℓ]` of fixed width `w`) or discrete (a nonempty finite list of candidate
windows with strictly increasing lower and upper endpoints). -/
inductive TimeWindowSet where
  /-- Continuous time-window set `{[y, y + w] | e ≤ y ≤ ℓ - w}` with `0 ≤ w ≤ ℓ - e`. -/
  | continuous (exog : NonemptyInterval ℝ) (width : ℝ)
      (width_nonneg : 0 ≤ width) (width_le : width ≤ exog.length)
  /-- Discrete time-window set `{[y̲_1, ȳ_1], ..., [y̲_N, ȳ_N]}` with strictly increasing lower
  and upper endpoints (no candidate interval contained in another). -/
  | discrete (windows : List (NonemptyInterval ℝ))
      (nonempty : windows ≠ [])
      (fst_strictMono : windows.Pairwise (fun I J ↦ I.fst < J.fst))
      (snd_strictMono : windows.Pairwise (fun I J ↦ I.snd < J.snd))

namespace TimeWindowSet

/-- Predicate asserting that a customer's feasible time-window set is continuous. -/
def IsContinuous : TimeWindowSet → Prop
  | continuous _ _ _ _ => True
  | discrete _ _ _ _ => False

/-- Predicate asserting that a customer's feasible time-window set is discrete. -/
def IsDiscrete : TimeWindowSet → Prop
  | continuous _ _ _ _ => False
  | discrete _ _ _ _ => True

/-- Every continuous `TimeWindowSet` satisfies `IsContinuous`. -/
@[simp]
theorem isContinuous_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).IsContinuous := trivial

/-- No discrete `TimeWindowSet` satisfies `IsContinuous`. -/
@[simp]
theorem not_isContinuous_discrete (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    ¬ (discrete ws hne hf hs).IsContinuous := id

/-- Every discrete `TimeWindowSet` satisfies `IsDiscrete`. -/
@[simp]
theorem isDiscrete_discrete (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).IsDiscrete := trivial

/-- No continuous `TimeWindowSet` satisfies `IsDiscrete`. -/
@[simp]
theorem not_isDiscrete_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : ¬ (continuous exog w hw hle).IsDiscrete := id

/-- Every `TimeWindowSet` is either continuous or discrete. -/
theorem isContinuous_or_isDiscrete (tw : TimeWindowSet) : tw.IsContinuous ∨ tw.IsDiscrete := by
  cases tw with
  | continuous _ _ _ _ => exact Or.inl trivial
  | discrete _ _ _ _ => exact Or.inr trivial

/-- No `TimeWindowSet` is simultaneously continuous and discrete. -/
theorem not_isContinuous_and_isDiscrete (tw : TimeWindowSet) :
    ¬ (tw.IsContinuous ∧ tw.IsDiscrete) := by
  cases tw <;> simp

/-- For a nonempty list of intervals with strictly increasing lower endpoints, the first lower
endpoint is at most the last upper endpoint. -/
theorem head_fst_le_getLast_snd {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) :
    (ws.head hne).fst ≤ (ws.getLast hne).snd := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a tl =>
    cases tl with
    | nil => exact a.fst_le_snd
    | cons b rest =>
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hmem : (b :: rest).getLast hne' ∈ b :: rest := List.getLast_mem hne'
      have hlt : a.fst < ((b :: rest).getLast hne').fst := (List.pairwise_cons.mp hf).1 _ hmem
      have hle : ((b :: rest).getLast hne').fst ≤ ((b :: rest).getLast hne').snd :=
        ((b :: rest).getLast hne').fst_le_snd
      rw [List.head_cons, List.getLast_cons hne']
      exact le_trans hlt.le hle

/-- Exogenous time window `[e_i, ℓ_i]` spanning a customer's feasible time-window set. For a
discrete set this equals `[y̲_{1}, ȳ_{N}]`. -/
def exogWindow : TimeWindowSet → NonemptyInterval ℝ
  | continuous exog _ _ _ => exog
  | discrete ws hne hf _ =>
      ⟨((ws.head hne).fst, (ws.getLast hne).snd), head_fst_le_getLast_snd hne hf⟩

/-- The exogenous window of a continuous `TimeWindowSet` equals its underlying interval `exog`. -/
@[simp]
theorem exogWindow_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).exogWindow = exog := by rfl

/-- The lower endpoint of the exogenous window of a discrete `TimeWindowSet` is
`(ws.head hne).fst`. -/
@[simp]
theorem exogWindow_discrete_fst (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).exogWindow.fst = (ws.head hne).fst := by rfl

/-- The upper endpoint of the exogenous window of a discrete `TimeWindowSet` is
`(ws.getLast hne).snd`. -/
@[simp]
theorem exogWindow_discrete_snd (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) :
    (discrete ws hne hf hs).exogWindow.snd = (ws.getLast hne).snd := by rfl

/-- Membership predicate `I ∈ tw` for a candidate endogenous time window. -/
def IsFeasible (tw : TimeWindowSet) (I : NonemptyInterval ℝ) : Prop :=
  match tw with
  | continuous exog w _ _ => I ≤ exog ∧ I.length = w
  | discrete ws _ _ _ => I ∈ ws

instance instMembership : Membership (NonemptyInterval ℝ) TimeWindowSet where
  mem tw I := tw.IsFeasible I

/-- Membership in a `TimeWindowSet` coincides with `IsFeasible`. -/
theorem mem_iff_isFeasible (tw : TimeWindowSet) (I : NonemptyInterval ℝ) :
    I ∈ tw ↔ tw.IsFeasible I := by rfl

/-- Membership characterization for a continuous `TimeWindowSet`. -/
theorem mem_continuous_iff (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) (I : NonemptyInterval ℝ) :
    I ∈ continuous exog w hw hle ↔ I ≤ exog ∧ I.length = w := by rfl

/-- Membership characterization for a discrete `TimeWindowSet`. -/
@[simp]
theorem mem_discrete_iff (ws : List (NonemptyInterval ℝ)) (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst))
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) (I : NonemptyInterval ℝ) :
    I ∈ discrete ws hne hf hs ↔ I ∈ ws := by rfl

/-- Characterization of continuous feasible windows in the endpoint form `[y, y + w]` with
`e ≤ y ≤ ℓ - w`. -/
theorem mem_continuous_iff_exists (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) (I : NonemptyInterval ℝ) :
    I ∈ continuous exog w hw hle ↔
      ∃ y : ℝ, exog.fst ≤ y ∧ y ≤ exog.snd - w ∧ I.fst = y ∧ I.snd = y + w := by
  rw [mem_continuous_iff]
  constructor
  · rintro ⟨hI, hlen⟩
    have hle' : exog.fst ≤ I.fst ∧ I.snd ≤ exog.snd := NonemptyInterval.le_def.mp hI
    have hsub : I.snd - I.fst = w := hlen
    refine ⟨I.fst, hle'.1, by linarith, rfl, by linarith⟩
  · rintro ⟨y, h1, h2, hfst, hsnd⟩
    refine ⟨NonemptyInterval.le_def.mpr ⟨by linarith, by linarith⟩, ?_⟩
    change I.snd - I.fst = w
    linarith

private theorem head_fst_le_of_mem {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hf : ws.Pairwise (fun I J ↦ I.fst < J.fst)) {I : NonemptyInterval ℝ} (hI : I ∈ ws) :
    (ws.head hne).fst ≤ I.fst := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a tl =>
    rw [List.mem_cons] at hI
    rcases hI with rfl | hmem
    · exact le_rfl
    · exact ((List.pairwise_cons.mp hf).1 I hmem).le

private theorem le_getLast_snd_of_mem {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ [])
    (hs : ws.Pairwise (fun I J ↦ I.snd < J.snd)) {I : NonemptyInterval ℝ} (hI : I ∈ ws) :
    I.snd ≤ (ws.getLast hne).snd := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      rw [List.mem_singleton] at hI
      subst hI
      exact le_rfl
    | cons b rest =>
      have hne' : b :: rest ≠ [] := List.cons_ne_nil b rest
      rw [List.mem_cons] at hI
      rw [List.getLast_cons hne']
      rcases hI with rfl | hmem
      · have hlast : (b :: rest).getLast hne' ∈ b :: rest := List.getLast_mem hne'
        exact ((List.pairwise_cons.mp hs).1 _ hlast).le
      · exact ih hne' (List.pairwise_cons.mp hs).2 hmem

/-- Every feasible endogenous window is contained in the customer's exogenous time window. -/
theorem le_exogWindow_of_mem {tw : TimeWindowSet} {I : NonemptyInterval ℝ} (hI : I ∈ tw) :
    I ≤ tw.exogWindow := by
  cases tw with
  | continuous exog w hw hle => exact (mem_continuous_iff _ _ _ _ _).mp hI |>.1
  | discrete ws hne hf hs =>
    have hI' : I ∈ ws := (mem_discrete_iff ws hne hf hs I).mp hI
    exact NonemptyInterval.le_def.mpr
      ⟨head_fst_le_of_mem hne hf hI', le_getLast_snd_of_mem hne hs hI'⟩

/-- Maximum width of a customer's feasible time windows: `w` in the continuous setting and
`max_{I ∈ ws} (I.snd - I.fst)` in the discrete setting. -/
def maxWidth : TimeWindowSet → ℝ
  | continuous _ w _ _ => w
  | discrete ws _ _ _ => ws.foldr (fun I acc ↦ max I.length acc) 0

/-- The maximum width of a continuous `TimeWindowSet` equals its fixed width `w`. -/
@[simp]
theorem maxWidth_continuous (exog : NonemptyInterval ℝ) (w : ℝ) (hw : 0 ≤ w)
    (hle : w ≤ exog.length) : (continuous exog w hw hle).maxWidth = w := by rfl

private theorem foldr_max_nonneg (ws : List (NonemptyInterval ℝ)) :
    0 ≤ ws.foldr (fun I acc ↦ max I.length acc) 0 := by
  induction ws with
  | nil => exact le_rfl
  | cons a tl ih => exact le_trans ih (le_max_right _ _)

private theorem length_le_foldr_max {ws : List (NonemptyInterval ℝ)} {I : NonemptyInterval ℝ}
    (hI : I ∈ ws) : I.length ≤ ws.foldr (fun J acc ↦ max J.length acc) 0 := by
  induction ws with
  | nil => cases hI
  | cons a tl ih =>
    rw [List.mem_cons] at hI
    rcases hI with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

private theorem exists_length_eq_foldr_max {ws : List (NonemptyInterval ℝ)} (hne : ws ≠ []) :
    ∃ I ∈ ws, I.length = ws.foldr (fun J acc ↦ max J.length acc) 0 := by
  induction ws with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil =>
      refine ⟨a, List.mem_singleton_self a, ?_⟩
      rw [List.foldr_cons, List.foldr_nil]
      exact (max_eq_left a.length_nonneg).symm
    | cons b rest =>
      rcases ih (List.cons_ne_nil b rest) with ⟨J, hJ, hJeq⟩
      by_cases h : a.length ≤ (b :: rest).foldr (fun K acc ↦ max K.length acc) 0
      · refine ⟨J, List.mem_cons_of_mem a hJ, ?_⟩
        rw [List.foldr_cons, max_eq_right h, hJeq]
      · refine ⟨a, List.mem_cons_self, ?_⟩
        rw [List.foldr_cons, max_eq_left (le_of_not_ge h)]

/-- The maximum width of any `TimeWindowSet` is nonnegative. -/
theorem maxWidth_nonneg (tw : TimeWindowSet) : 0 ≤ tw.maxWidth := by
  cases tw with
  | continuous _ _ hw _ => exact hw
  | discrete ws _ _ _ => exact foldr_max_nonneg ws

/-- The length of every feasible endogenous window is at most `maxWidth`. -/
theorem length_le_maxWidth {tw : TimeWindowSet} {I : NonemptyInterval ℝ} (hI : I ∈ tw) :
    I.length ≤ tw.maxWidth := by
  cases tw with
  | continuous exog w hw hle => exact ((mem_continuous_iff exog w hw hle I).mp hI).2.le
  | discrete ws hne hf hs =>
    exact length_le_foldr_max ((mem_discrete_iff ws hne hf hs I).mp hI)

/-- Every `TimeWindowSet` is inhabited by a feasible window attaining `maxWidth`. -/
theorem exists_mem_length_eq_maxWidth (tw : TimeWindowSet) :
    ∃ I : NonemptyInterval ℝ, I ∈ tw ∧ I.length = tw.maxWidth := by
  cases tw with
  | continuous exog w hw hle =>
    refine ⟨⟨(exog.fst, exog.fst + w), by linarith⟩, ?_, ?_⟩
    · rw [mem_continuous_iff]
      refine ⟨NonemptyInterval.le_def.mpr ⟨le_rfl, ?_⟩, ?_⟩
      · have hlen : w ≤ exog.snd - exog.fst := hle
        linarith
      · change exog.fst + w - exog.fst = w
        ring
    · change exog.fst + w - exog.fst = w
      ring
  | discrete ws hne hf hs =>
    rcases exists_length_eq_foldr_max hne with ⟨I, hI, hlen⟩
    exact ⟨I, (mem_discrete_iff ws hne hf hs I).mpr hI, hlen⟩

/-- Every `TimeWindowSet` contains at least one feasible endogenous window. -/
theorem nonempty_mem (tw : TimeWindowSet) : ∃ I : NonemptyInterval ℝ, I ∈ tw :=
  let ⟨I, hI, _⟩ := tw.exists_mem_length_eq_maxWidth
  ⟨I, hI⟩

end TimeWindowSet

/-- Finite-scenario sample-average two-stage stochastic Time Window Assignment Vehicle Routing
Problem (`TWAVRP`) with customer index type `C` and finite scenario index type `S`. -/
@[ext]
structure TwavrpProblem (C S : Type*) [Fintype S] where
  /-- Feasible endogenous time-window set `TW_i` for each customer `i ∈ C`. -/
  windows : C → TimeWindowSet
  /-- Operational parameters `θ_s` for each scenario `s ∈ S`. -/
  scenarios : S → RoutingNetwork C
  /-- Positive scenario probabilities `p_s > 0`. -/
  prob : S → ℝ
  /-- Strict positivity of scenario probabilities. -/
  prob_pos : ∀ s, 0 < prob s
  /-- Scenario probabilities sum to one. -/
  sum_prob : ∑ s, prob s = 1

/-- Every `TwavrpProblem` has at least one scenario, since scenario probabilities sum to `1`. -/
theorem TwavrpProblem.nonempty_scenarios {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    Nonempty S := by
  by_contra h
  have hempty : IsEmpty S := not_nonempty_iff.mp h
  have hsum : ∑ s : S, P.prob s = 1 := P.sum_prob
  rw [Finset.univ_eq_empty_iff.mpr hempty, Finset.sum_empty] at hsum
  linarith

/-- Vector of exogenous time windows spanning each customer's feasible time-window set. -/
def TwavrpProblem.exogWindows {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    C → NonemptyInterval ℝ :=
  fun i ↦ (P.windows i).exogWindow

/-- Pointwise evaluation of `TwavrpProblem.exogWindows`. -/
theorem TwavrpProblem.exogWindows_apply {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (i : C) :
    P.exogWindows i = (P.windows i).exogWindow := by rfl

/-- Feasibility of an endogenous time-window assignment `τ i ∈ P.windows i` for all `i : C`. -/
def TwavrpProblem.IsFeasibleAssignment {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) : Prop :=
  ∀ i : C, τ i ∈ P.windows i

/-- Unfolding characterization of `TwavrpProblem.IsFeasibleAssignment`. -/
theorem TwavrpProblem.isFeasibleAssignment_iff {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) :
    P.IsFeasibleAssignment τ ↔ ∀ i : C, τ i ∈ P.windows i := by rfl

/-- Every feasible time-window assignment is pointwise contained in the exogenous windows. -/
theorem TwavrpProblem.le_exogWindows_of_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    {τ : C → NonemptyInterval ℝ} (hτ : P.IsFeasibleAssignment τ) :
    τ ≤ P.exogWindows :=
  fun i ↦ TimeWindowSet.le_exogWindow_of_mem (hτ i)

/-! ### Routes, Costs, Arrival-Time Polytope, and Deterministic `VRPTW` -/

/-- Auxiliary arc list from a current customer `prev` through remaining customers `rest` and back
to the depot `none`. -/
def chainArcs {C : Type*} : C → List C → List (Option C × Option C)
  | prev, [] => [(some prev, none)]
  | prev, next :: rest => (some prev, some next) :: chainArcs next rest

/-- Evaluation of `chainArcs` on an empty tail. -/
@[simp]
theorem chainArcs_nil {C : Type*} (prev : C) :
    chainArcs prev [] = [(some prev, none)] := by rfl

/-- Evaluation of `chainArcs` on a nonempty tail. -/
@[simp]
theorem chainArcs_cons {C : Type*} (prev next : C) (rest : List C) :
    chainArcs prev (next :: rest) = (some prev, some next) :: chainArcs next rest := by rfl

/-- Directed arcs traversed by a vehicle route `(r₁, ..., rₙ)`, starting and ending at the depot
`none`. -/
def routeArcs {C : Type*} : List C → List (Option C × Option C)
  | [] => []
  | c :: cs => (none, some c) :: chainArcs c cs

/-- Directed arc list of the empty route `[]`. -/
@[simp]
theorem routeArcs_nil {C : Type*} : routeArcs ([] : List C) = [] := by rfl

/-- Evaluation of `routeArcs` on a nonempty route. -/
theorem routeArcs_cons {C : Type*} (c : C) (cs : List C) :
    routeArcs (c :: cs) = (none, some c) :: chainArcs c cs := by rfl

/-- Directed arc list of a single-customer route `[c]`. -/
@[simp]
theorem routeArcs_singleton {C : Type*} (c : C) :
    routeArcs [c] = [(none, some c), (some c, none)] := by rfl

/-- Transportation cost of a single route, summing `θ.cost` over `routeArcs r`. -/
def routeCost {C : Type*} (θ : RoutingNetwork C) (r : List C) : ℝ :=
  ((routeArcs r).map (fun e ↦ θ.cost e.1 e.2)).sum

/-- Definitional expansion of `routeCost`. -/
theorem routeCost_def {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    routeCost θ r = ((routeArcs r).map (fun e ↦ θ.cost e.1 e.2)).sum := by rfl

/-- Transportation cost of the empty route `[]` is `0`. -/
@[simp]
theorem routeCost_nil {C : Type*} (θ : RoutingNetwork C) : routeCost θ [] = 0 := by rfl

/-- Route transportation cost is nonnegative. -/
theorem routeCost_nonneg {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    0 ≤ routeCost θ r := by
  unfold routeCost
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨e, _, rfl⟩
    exact θ.cost_nonneg e.1 e.2

/-- Total transportation cost of a route set, summing `routeCost` over its routes. -/
def routeSetCost {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) : ℝ :=
  (R.map (routeCost θ)).sum

/-- Total transportation cost of the empty route set `[]` is `0`. -/
@[simp]
theorem routeSetCost_nil {C : Type*} (θ : RoutingNetwork C) : routeSetCost θ [] = 0 := by rfl

/-- Additivity of `routeSetCost` under route insertion `r :: R`. -/
@[simp]
theorem routeSetCost_cons {C : Type*} (θ : RoutingNetwork C) (r : List C) (R : List (List C)) :
    routeSetCost θ (r :: R) = routeCost θ r + routeSetCost θ R := by rfl

/-- Total transportation cost of any route set is nonnegative. -/
theorem routeSetCost_nonneg {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) :
    0 ≤ routeSetCost θ R := by
  unfold routeSetCost
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩
    exact routeCost_nonneg θ r

/-- Total customer demand served by a single route. -/
def routeDemand {C : Type*} (θ : RoutingNetwork C) (r : List C) : ℝ :=
  (r.map θ.demand).sum

/-- Total demand of the empty route `[]` is `0`. -/
@[simp]
theorem routeDemand_nil {C : Type*} (θ : RoutingNetwork C) : routeDemand θ [] = 0 := by rfl

/-- Additivity of `routeDemand` under customer insertion `c :: cs`. -/
@[simp]
theorem routeDemand_cons {C : Type*} (θ : RoutingNetwork C) (c : C) (cs : List C) :
    routeDemand θ (c :: cs) = θ.demand c + routeDemand θ cs := by rfl

/-- Total demand served by any route is nonnegative. -/
theorem routeDemand_nonneg {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    0 ≤ routeDemand θ r := by
  unfold routeDemand
  exact List.sum_nonneg fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨c, _, rfl⟩
    exact θ.demand_nonneg c

/-- Predicate asserting that every arc traversed by route `r` exists in `θ.graph`. -/
def RouteUsesGraphArcs {C : Type*} (θ : RoutingNetwork C) (r : List C) : Prop :=
  ∀ e ∈ routeArcs r, θ.graph.Adj e.1 e.2

/-- Characterization of `RouteUsesGraphArcs`. -/
theorem routeUsesGraphArcs_iff {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    RouteUsesGraphArcs θ r ↔ ∀ e ∈ routeArcs r, θ.graph.Adj e.1 e.2 := by rfl

/-- Elementary capacity-feasible route in `θ.graph`: nonempty, visiting no customer twice, using
valid arcs, and obeying vehicle capacity `θ.capacity`. -/
def IsElementaryRoute {C : Type*} (θ : RoutingNetwork C) (r : List C) : Prop :=
  r ≠ [] ∧ r.Nodup ∧ RouteUsesGraphArcs θ r ∧ routeDemand θ r ≤ θ.capacity

/-- Characterization of `IsElementaryRoute`. -/
theorem isElementaryRoute_iff {C : Type*} (θ : RoutingNetwork C) (r : List C) :
    IsElementaryRoute θ r ↔
      r ≠ [] ∧ r.Nodup ∧ RouteUsesGraphArcs θ r ∧ routeDemand θ r ≤ θ.capacity := by rfl

/-- Valid route set `R` for `θ`: each route is elementary and capacity-feasible, routes are
pairwise disjoint, and the visited customers are precisely those with strictly positive demand. -/
def IsRouteSetFor {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) : Prop :=
  (∀ r ∈ R, IsElementaryRoute θ r) ∧
  R.flatten.Nodup ∧
  (∀ i : C, i ∈ R.flatten ↔ 0 < θ.demand i)

/-- Characterization of `IsRouteSetFor`. -/
theorem isRouteSetFor_iff {C : Type*} (θ : RoutingNetwork C) (R : List (List C)) :
    IsRouteSetFor θ R ↔
      (∀ r ∈ R, IsElementaryRoute θ r) ∧
      R.flatten.Nodup ∧
      (∀ i : C, i ∈ R.flatten ↔ 0 < θ.demand i) := by rfl

private theorem nodup_of_nonempty_flatten_nodup {C : Type*} :
    ∀ {R : List (List C)}, (∀ r ∈ R, r ≠ []) → R.flatten.Nodup → R.Nodup
  | [], _, _ => List.nodup_nil
  | r :: tl, hne, hflat => by
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_nonempty_flatten_nodup
      (fun s hs ↦ hne s (List.mem_cons_of_mem r hs)) (List.nodup_append.mp hflat).2.1⟩
    intro hr_mem
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil r (hne r List.mem_cons_self)
    have hc_tl : c ∈ tl.flatten := List.mem_flatten.mpr ⟨r, hr_mem, hc⟩
    exact (List.nodup_append.mp hflat).2.2 c hc c hc_tl rfl

/-- The list of routes in any valid route set has no duplicate routes. -/
theorem IsRouteSetFor.nodup {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    (hR : IsRouteSetFor θ R) : R.Nodup :=
  nodup_of_nonempty_flatten_nodup (fun r hr ↦ (hR.1 r hr).1) hR.2.1

/-- If some customer has strictly positive demand, every valid route set is nonempty. -/
theorem IsRouteSetFor.nonempty_of_exists_pos_demand {C : Type*} {θ : RoutingNetwork C}
    {R : List (List C)} (hR : IsRouteSetFor θ R) (hpos : ∃ i : C, 0 < θ.demand i) :
    R ≠ [] := by
  rcases hpos with ⟨i, hi⟩
  intro hnil
  subst hnil
  have hmem := (hR.2.2 i).mpr hi
  rw [List.flatten_nil] at hmem
  exact List.not_mem_nil hmem

/-- Arrival-time feasibility constraints along a single route `r`:
1. departure from the depot: `e_0 + t_{0, r_1} ≤ a_{r_1}`,
2. consecutive customer transitions: `a_{r_l} + t_{r_l, r_{l+1}} + u_{r_l} ≤ a_{r_{l+1}}`,
3. return to the depot: `a_{r_n} ≤ ℓ_0 - t_{r_n, 0} - u_{r_n}`. -/
def RouteArrivalFeasible {C : Type*} (θ : RoutingNetwork C) (r : List C) (a : C → ℝ) : Prop :=
  match r with
  | [] => True
  | c :: cs =>
    θ.depotWindow.fst + θ.travelTime none (some c) ≤ a c ∧
    (c :: cs).IsChain
      (fun u v ↦ a u + θ.travelTime (some u) (some v) + θ.serviceTime u ≤ a v) ∧
    a ((c :: cs).getLast (List.cons_ne_nil c cs)) ≤
      θ.depotWindow.snd - θ.travelTime (some ((c :: cs).getLast (List.cons_ne_nil c cs))) none -
        θ.serviceTime ((c :: cs).getLast (List.cons_ne_nil c cs))

/-- Every arrival-time vector is arrival-feasible along the empty route `[]`. -/
@[simp]
theorem routeArrivalFeasible_nil {C : Type*} (θ : RoutingNetwork C) (a : C → ℝ) :
    RouteArrivalFeasible θ [] a := trivial

/-- Characterization of arrival-time feasibility along a single-customer route `[c]`. -/
theorem routeArrivalFeasible_singleton {C : Type*} (θ : RoutingNetwork C) (c : C)
    (a : C → ℝ) :
    RouteArrivalFeasible θ [c] a ↔
      θ.depotWindow.fst + θ.travelTime none (some c) ≤ a c ∧
      a c ≤ θ.depotWindow.snd - θ.travelTime (some c) none - θ.serviceTime c := by
  simp [RouteArrivalFeasible]

/-- Index characterization of arrival-time feasibility along a nonempty route `c :: cs`. -/
theorem routeArrivalFeasible_cons_iff_getElem {C : Type*} (θ : RoutingNetwork C) (c : C)
    (cs : List C) (a : C → ℝ) :
    RouteArrivalFeasible θ (c :: cs) a ↔
      θ.depotWindow.fst + θ.travelTime none (some c) ≤ a c ∧
      (∀ (k : ℕ) (hk : k + 1 < (c :: cs).length),
        a (c :: cs)[k] + θ.travelTime (some (c :: cs)[k]) (some (c :: cs)[k + 1]) +
          θ.serviceTime (c :: cs)[k] ≤ a (c :: cs)[k + 1]) ∧
      a ((c :: cs).getLast (List.cons_ne_nil c cs)) ≤
        θ.depotWindow.snd -
          θ.travelTime (some ((c :: cs).getLast (List.cons_ne_nil c cs))) none -
          θ.serviceTime ((c :: cs).getLast (List.cons_ne_nil c cs)) := by
  simp [RouteArrivalFeasible, List.isChain_iff_getElem]

/-- Arrival-time feasible polytope `X(R, τ; θ)`: nonnegative arrival times `a : C → ℝ` satisfying
`a i ∈ τ i` for all `i : C` and all route arrival inequalities along every route in `R`. -/
def arrivalTimeSet {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    (τ : C → NonemptyInterval ℝ) : Set (C → ℝ) :=
  { a | (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ τ i) ∧ (∀ r ∈ R, RouteArrivalFeasible θ r a) }

/-- Membership characterization of `arrivalTimeSet`. -/
theorem mem_arrivalTimeSet_iff {C : Type*} {θ : RoutingNetwork C} {R : List (List C)}
    {τ : C → NonemptyInterval ℝ} {a : C → ℝ} :
    a ∈ arrivalTimeSet θ R τ ↔
      (∀ i, 0 ≤ a i) ∧ (∀ i, a i ∈ τ i) ∧ (∀ r ∈ R, RouteArrivalFeasible θ r a) := by rfl

/-- Widening time windows monotonically enlarges the arrival-time feasible set. -/
@[gcongr]
theorem arrivalTimeSet_mono {C : Type*} (θ : RoutingNetwork C) (R : List (List C))
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    arrivalTimeSet θ R τ₁ ⊆ arrivalTimeSet θ R τ₂ := by
  intro a ha
  refine ⟨ha.1, fun i ↦ ?_, ha.2.2⟩
  exact (NonemptyInterval.coe_subset_coe.mpr (h i)) (ha.2.1 i)

/-- Family of feasible route sets for time-window vector `τ` and operational parameters `θ`. -/
def feasibleRouteSets {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    Set (List (List C)) :=
  { R | IsRouteSetFor θ R ∧ (arrivalTimeSet θ R τ).Nonempty }

/-- Membership characterization of `feasibleRouteSets`. -/
theorem mem_feasibleRouteSets_iff {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} {R : List (List C)} :
    R ∈ feasibleRouteSets θ τ ↔ IsRouteSetFor θ R ∧ (arrivalTimeSet θ R τ).Nonempty := by rfl

/-- Widening time windows monotonically enlarges the family of feasible route sets. -/
@[gcongr]
theorem feasibleRouteSets_mono {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    feasibleRouteSets θ τ₁ ⊆ feasibleRouteSets θ τ₂ :=
  fun _ ⟨hR, hne⟩ ↦ ⟨hR, hne.mono (arrivalTimeSet_mono θ _ h)⟩

/-- Optimal value `VRPTW(τ; θ)` in `EReal` (`⊤` when infeasible). -/
noncomputable def vrptwOptVal {C : Type*} (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) : EReal :=
  sInf ((fun R ↦ (routeSetCost θ R : EReal)) '' feasibleRouteSets θ τ)

/-- The `VRPTW` optimal value is bounded above by the cost of every feasible route set. -/
theorem vrptwOptVal_le_of_mem {C : Type*} {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ}
    {R : List (List C)} (hR : R ∈ feasibleRouteSets θ τ) :
    vrptwOptVal θ τ ≤ (routeSetCost θ R : EReal) :=
  sInf_le ⟨R, hR, rfl⟩

/-- Lower bound characterization for `vrptwOptVal`: any `v : EReal` bounding every feasible route
set cost from below also bounds `vrptwOptVal θ τ` from below. -/
theorem le_vrptwOptVal {C : Type*} {θ : RoutingNetwork C} {τ : C → NonemptyInterval ℝ}
    {v : EReal} (h : ∀ R ∈ feasibleRouteSets θ τ, v ≤ (routeSetCost θ R : EReal)) :
    v ≤ vrptwOptVal θ τ := by
  apply le_sInf
  rintro _ ⟨R, hR, rfl⟩
  exact h R hR

/-- The `VRPTW` optimal value is always nonnegative. -/
theorem vrptwOptVal_nonneg {C : Type*} (θ : RoutingNetwork C) (τ : C → NonemptyInterval ℝ) :
    0 ≤ vrptwOptVal θ τ :=
  le_vrptwOptVal fun R _ ↦ EReal.coe_nonneg.mpr (routeSetCost_nonneg θ R)

/-- Widening time windows cannot increase the `VRPTW` optimal value. -/
@[gcongr]
theorem vrptwOptVal_anti {C : Type*} (θ : RoutingNetwork C)
    {τ₁ τ₂ : C → NonemptyInterval ℝ} (h : τ₁ ≤ τ₂) :
    vrptwOptVal θ τ₂ ≤ vrptwOptVal θ τ₁ :=
  sInf_le_sInf (Set.image_mono (feasibleRouteSets_mono θ h))

/-- When no feasible route set exists, `vrptwOptVal` equals `⊤`. -/
theorem vrptwOptVal_eq_top_of_empty {C : Type*} {θ : RoutingNetwork C}
    {τ : C → NonemptyInterval ℝ} (h : feasibleRouteSets θ τ = ∅) :
    vrptwOptVal θ τ = ⊤ := by
  simp [vrptwOptVal, h]

/-! ### Finiteness of Feasible Route Sets and Attainment of `VRPTW` -/

private theorem length_le_card_of_nodup {C : Type*} [Fintype C] {l : List C} (hl : l.Nodup) :
    l.length ≤ Fintype.card C := by
  classical
  have h1 : l.toFinset.card = l.length := List.toFinset_card_of_nodup hl
  rw [← h1]
  exact Finset.card_le_univ _

private theorem routeSet_length_le_card {C : Type*} [Fintype C] {R : List (List C)}
    (hne : ∀ r ∈ R, r ≠ []) (hflat : R.flatten.Nodup) :
    R.length ≤ Fintype.card C := by
  have hlen : R.length ≤ R.flatten.length := by
    induction R with
    | nil => simp
    | cons r tl ih =>
      simp only [List.length_cons, List.flatten_cons, List.length_append]
      have hr : 1 ≤ r.length := List.length_pos_of_ne_nil (hne r List.mem_cons_self)
      have htl := ih (fun s hs ↦ hne s (List.mem_cons_of_mem r hs))
        (List.nodup_append.mp hflat).2.1
      omega
  exact le_trans hlen (length_le_card_of_nodup hflat)

/-- For a finite customer type `C`, the family of all valid route sets of `θ` is finite. -/
theorem finite_isRouteSetFor {C : Type*} [Finite C] (θ : RoutingNetwork C) :
    { R : List (List C) | IsRouteSetFor θ R }.Finite := by
  have : Fintype C := Fintype.ofFinite C
  let S₁ : Set (List C) := { r : List C | r.length ≤ Fintype.card C }
  have hS₁ : S₁.Finite := List.finite_length_le C (Fintype.card C)
  have : Finite S₁ := hS₁.to_subtype
  have hS₂ : ((List.map Subtype.val) '' { L : List S₁ | L.length ≤ Fintype.card C }).Finite :=
    (List.finite_length_le S₁ (Fintype.card C)).image _
  refine hS₂.subset fun R hR ↦ ?_
  have hR_len : R.length ≤ Fintype.card C :=
    routeSet_length_le_card (fun r hr ↦ (hR.1 r hr).1) hR.2.1
  have hr_mem : ∀ r ∈ R, r ∈ S₁ := fun r hr ↦ length_le_card_of_nodup (hR.1 r hr).2.1
  exact ⟨R.attachWith (· ∈ S₁) hr_mem, by simpa using hR_len, by simp⟩

/-- For a finite customer type `C`, the set of feasible route sets `feasibleRouteSets θ τ` is
finite. -/
theorem finite_feasibleRouteSets {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    (feasibleRouteSets θ τ).Finite :=
  (finite_isRouteSetFor θ).subset fun _ hR ↦ hR.1

/-- Attainment of `VRPTW(τ; θ)`: whenever `feasibleRouteSets θ τ` is nonempty, there exists an
optimal route set `R ∈ feasibleRouteSets θ τ` whose cost equals `vrptwOptVal θ τ`. -/
theorem exists_optimal_routeSet {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) (hne : (feasibleRouteSets θ τ).Nonempty) :
    ∃ R : List (List C), R ∈ feasibleRouteSets θ τ ∧
      vrptwOptVal θ τ = (routeSetCost θ R : EReal) := by
  obtain ⟨R, hR, hmin⟩ := Set.exists_min_image (feasibleRouteSets θ τ)
    (fun R ↦ (routeSetCost θ R : EReal)) (finite_feasibleRouteSets θ τ) hne
  exact ⟨R, hR, le_antisymm (vrptwOptVal_le_of_mem hR) (le_vrptwOptVal hmin)⟩

/-- For finite `C`, `vrptwOptVal θ τ ≠ ⊤` if and only if `feasibleRouteSets θ τ` is nonempty. -/
theorem vrptwOptVal_ne_top_iff {C : Type*} [Finite C] (θ : RoutingNetwork C)
    (τ : C → NonemptyInterval ℝ) :
    vrptwOptVal θ τ ≠ ⊤ ↔ (feasibleRouteSets θ τ).Nonempty := by
  constructor
  · intro hne
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne (vrptwOptVal_eq_top_of_empty hempty)
  · intro hne
    obtain ⟨R, _, hEq⟩ := exists_optimal_routeSet θ τ hne
    rw [hEq]
    exact EReal.coe_ne_top _

/-! ### Two-Stage Stochastic `TWAVRP` Feasibility and Optimal Value -/

/-- Expected routing cost `∑_{s ∈ S} p_s · routeSetCost (P.scenarios s) (R s)` of a scenario
family of route sets. -/
def expectedRoutingCost {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) : ℝ :=
  ∑ s : S, P.prob s * routeSetCost (P.scenarios s) (R s)

/-- Finite-sum expansion of `expectedRoutingCost`. -/
theorem expectedRoutingCost_eq_sum {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    expectedRoutingCost P R = ∑ s : S, P.prob s * routeSetCost (P.scenarios s) (R s) := by rfl

/-- Expected routing cost is nonnegative. -/
theorem expectedRoutingCost_nonneg {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (R : S → List (List C)) :
    0 ≤ expectedRoutingCost P R :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (P.prob_pos s).le (routeSetCost_nonneg _ _)

/-- Feasibility of a joint `TWAVRP` solution `(τ, R)` consisting of a feasible time-window
assignment `τ` and a feasible route set `R s` in every scenario `s : S`. -/
def TwavrpProblem.IsFeasibleSolution {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) (R : S → List (List C)) : Prop :=
  P.IsFeasibleAssignment τ ∧ ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ

/-- Unfolding characterization of `TwavrpProblem.IsFeasibleSolution`. -/
theorem TwavrpProblem.isFeasibleSolution_iff {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    (τ : C → NonemptyInterval ℝ) (R : S → List (List C)) :
    P.IsFeasibleSolution τ R ↔
      P.IsFeasibleAssignment τ ∧ ∀ s : S, R s ∈ feasibleRouteSets (P.scenarios s) τ := by rfl

/-- Optimal objective value of the joint deterministic-equivalent `TWAVRP` formulation in `EReal`
(`⊤` when infeasible). -/
noncomputable def TwavrpProblem.optVal {C S : Type*} [Fintype S] (P : TwavrpProblem C S) : EReal :=
  sInf { v : EReal | ∃ τ R, P.IsFeasibleSolution τ R ∧ v = (expectedRoutingCost P R : EReal) }

/-- The joint `TWAVRP` optimal value is bounded above by the expected cost of every feasible
solution. -/
theorem TwavrpProblem.optVal_le_of_feasible {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    {τ : C → NonemptyInterval ℝ} {R : S → List (List C)} (h : P.IsFeasibleSolution τ R) :
    P.optVal ≤ (expectedRoutingCost P R : EReal) :=
  sInf_le ⟨τ, R, h, rfl⟩

/-- Lower bound characterization for `TwavrpProblem.optVal`. -/
theorem TwavrpProblem.le_optVal {C S : Type*} [Fintype S] (P : TwavrpProblem C S) {v : EReal}
    (h : ∀ τ R, P.IsFeasibleSolution τ R → v ≤ (expectedRoutingCost P R : EReal)) :
    v ≤ P.optVal := by
  apply le_sInf
  rintro _ ⟨τ, R, hsol, rfl⟩
  exact h τ R hsol

/-- The joint `TWAVRP` optimal value is nonnegative. -/
theorem TwavrpProblem.optVal_nonneg {C S : Type*} [Fintype S] (P : TwavrpProblem C S) :
    0 ≤ P.optVal :=
  P.le_optVal fun _ R _ ↦ EReal.coe_nonneg.mpr (expectedRoutingCost_nonneg P R)

/-- Optimal objective value of the conceptual sample-average `TWAVRP` formulation
`inf_{τ ∈ TW} ∑_{s ∈ S} p_s · VRPTW(τ; θ_s)` in `EReal`. -/
noncomputable def TwavrpProblem.conceptualOptVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) : EReal :=
  sInf { v : EReal | ∃ τ, P.IsFeasibleAssignment τ ∧
    v = ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ }

/-- The conceptual `TWAVRP` optimal value is bounded above by the expected `VRPTW` value of every
feasible time-window assignment. -/
theorem TwavrpProblem.conceptualOptVal_le_of_feasible {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) {τ : C → NonemptyInterval ℝ} (hτ : P.IsFeasibleAssignment τ) :
    P.conceptualOptVal ≤ ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ :=
  sInf_le ⟨τ, hτ, rfl⟩

/-- Lower bound characterization for `TwavrpProblem.conceptualOptVal`. -/
theorem TwavrpProblem.le_conceptualOptVal {C S : Type*} [Fintype S] (P : TwavrpProblem C S)
    {v : EReal}
    (h : ∀ τ, P.IsFeasibleAssignment τ →
      v ≤ ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ) :
    v ≤ P.conceptualOptVal := by
  apply le_sInf
  rintro _ ⟨τ, hτ, rfl⟩
  exact h τ hτ

/-- The conceptual `TWAVRP` optimal value is nonnegative. -/
theorem TwavrpProblem.conceptualOptVal_nonneg {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) :
    0 ≤ P.conceptualOptVal :=
  P.le_conceptualOptVal fun _ _ ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (EReal.coe_nonneg.mpr (P.prob_pos s).le) (vrptwOptVal_nonneg _ _)

/-- The conceptual `TWAVRP` optimal value is always at most the joint optimal value. -/
theorem TwavrpProblem.conceptualOptVal_le_optVal {C S : Type*} [Fintype S]
    (P : TwavrpProblem C S) :
    P.conceptualOptVal ≤ P.optVal := by
  refine P.le_optVal fun τ R hsol ↦ (P.conceptualOptVal_le_of_feasible hsol.1).trans ?_
  calc
    ∑ s : S, (P.prob s : EReal) * vrptwOptVal (P.scenarios s) τ
      ≤ ∑ s : S, (P.prob s : EReal) * (routeSetCost (P.scenarios s) (R s) : EReal) :=
        Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (vrptwOptVal_le_of_mem (hsol.2 s))
            (EReal.coe_nonneg.mpr (P.prob_pos s).le)
    _ = (expectedRoutingCost P R : EReal) := by
        let coeHom : ℝ →+ EReal := ⟨⟨(↑), EReal.coe_zero⟩, EReal.coe_add⟩
        have hsum : ∀ (f : S → ℝ), (∑ s : S, (f s : EReal)) = ((∑ s : S, f s : ℝ) : EReal) :=
          fun f ↦ (map_sum coeHom f Finset.univ).symm
        simp only [← EReal.coe_mul, hsum, expectedRoutingCost_eq_sum]

/-- Non-vacuity witness: there exists a non-degenerate two-customer `TwavrpProblem` combining a
continuous time-window set and a two-option discrete time-window set, with positive demands,
positive travel and service times, a two-customer elementary route, and a feasible joint solution
with finite optimal value. -/
theorem exists_nondegenerate_twavrp_solution :
    ∃ (P : TwavrpProblem (Fin 2) Unit) (τ : Fin 2 → NonemptyInterval ℝ)
      (R : Unit → List (List (Fin 2))),
      (P.windows 0).IsContinuous ∧ (P.windows 1).IsDiscrete ∧
      P.IsFeasibleSolution τ R ∧ P.optVal ≠ ⊤ := by
  -- Step 1: Construct a two-customer complete digraph routing network and hybrid time windows.
  let θ : RoutingNetwork (Fin 2) :=
    { graph := ⟨fun u v ↦ u ≠ v⟩
      depotWindow := ⟨(0, 10), by norm_num⟩
      capacity := 2
      capacity_nonneg := by norm_num
      cost := fun _ _ ↦ 1
      cost_nonneg := fun _ _ ↦ by norm_num
      travelTime := fun _ _ ↦ 1
      travelTime_nonneg := fun _ _ ↦ by norm_num
      demand := fun _ ↦ 1
      demand_nonneg := fun _ ↦ by norm_num
      serviceTime := fun _ ↦ 1
      serviceTime_nonneg := fun _ ↦ by norm_num }
  let w0 : TimeWindowSet :=
    .continuous ⟨(0, 10), by norm_num⟩ 4 (by norm_num) (by change (4 : ℝ) ≤ 10 - 0; norm_num)
  let I1 : NonemptyInterval ℝ := ⟨(0, 3), by norm_num⟩
  let I2 : NonemptyInterval ℝ := ⟨(5, 9), by norm_num⟩
  let w1 : TimeWindowSet :=
    .discrete [I1, I2] (by simp)
      (by simp [I1, I2]) (by simp [I1, I2]; norm_num)
  let P : TwavrpProblem (Fin 2) Unit :=
    { windows := fun i ↦ if i = 0 then w0 else w1
      scenarios := fun _ ↦ θ
      prob := fun _ ↦ 1
      prob_pos := fun _ ↦ by norm_num
      sum_prob := by simp }
  let τ : Fin 2 → NonemptyInterval ℝ :=
    fun i ↦ if i = 0 then ⟨(0, 4), by norm_num⟩ else I2
  let R : Unit → List (List (Fin 2)) := fun _ ↦ [[0, 1]]
  -- Step 2: Verify joint time-window, capacity, graph, and arrival-time feasibility.
  have hfeas : P.IsFeasibleSolution τ R := by
    refine ⟨?_, ?_⟩
    · intro i
      fin_cases i
      · change τ 0 ∈ w0
        rw [TimeWindowSet.mem_continuous_iff]
        refine ⟨NonemptyInterval.le_def.mpr ⟨by simp [τ], by simp only [τ]; norm_num⟩, ?_⟩
        change (τ 0).snd - (τ 0).fst = 4
        simp [τ]
      · simp [P, τ, w1]
    · intro _
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro r hr
        simp only [R, List.mem_singleton] at hr
        subst hr
        refine ⟨by simp, by decide, ?_, ?_⟩
        · intro e he
          simp only [routeArcs, chainArcs, List.mem_cons, List.not_mem_nil, or_false] at he
          rcases he with rfl | rfl | rfl <;> simp [P, θ]
        · simp only [routeDemand, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            add_zero, P, θ]
          norm_num
      · simp [R]
      · intro i
        fin_cases i <;> simp [R, P, θ]
      · refine ⟨fun i ↦ if i = 0 then 1 else 5, ?_, ?_, ?_⟩
        · intro i
          fin_cases i <;> norm_num
        · intro i
          fin_cases i
          · exact NonemptyInterval.mem_def.mpr ⟨by simp [τ], by simp [τ]⟩
          · exact NonemptyInterval.mem_def.mpr ⟨by simp [τ, I2], by simp only [τ, I2]; norm_num⟩
        · intro r hr
          simp only [R, List.mem_singleton] at hr
          subst hr
          refine ⟨?_, ?_, ?_⟩
          · simp [P, θ]
          · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, P, θ]
            norm_num
          · simp only [P, θ]
            norm_num
  -- Step 3: Conclude non-degeneracy and finiteness of `P.optVal`.
  refine ⟨P, τ, R, ?_, ?_, hfeas, ?_⟩
  · simp [P, w0]
  · simp [P, w1]
  · intro htop
    have hle := P.optVal_le_of_feasible hfeas
    rw [htop] at hle
    exact (EReal.coe_ne_top _) (top_le_iff.mp hle)

end PaperLib.VehicleRouting
