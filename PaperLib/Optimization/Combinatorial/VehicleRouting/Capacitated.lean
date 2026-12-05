module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Sym.Sym2

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Capacitated Vehicle Routing Problem: Carriers, Feasibility, and Invariances

Foundational data structures, closed-loop route representations, symmetric-difference solution
distance, capacity-feasibility and fixed-fleet optimality predicates, existence and finiteness
theorems, and route-reversal, route-permutation, and empty-route invariances for the Capacitated
Vehicle Routing Problem (CVRP) over a general customer index type `ι`, proved under standard Lean
axioms.

## Main definitions

- **Instance, route, and solution carriers**: `PaperLib.VehicleRouting.CVRP.Instance`,
  `PaperLib.VehicleRouting.CVRP.Route`, `PaperLib.VehicleRouting.CVRP.Solution`,
  `PaperLib.VehicleRouting.CVRP.Solution.numRoutes`,
  `PaperLib.VehicleRouting.CVRP.Solution.customers`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsAdmissible`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsMetric`,
  `PaperLib.VehicleRouting.CVRP.routeVertices`.
- **Edge sets and solution distance**: `PaperLib.VehicleRouting.CVRP.pairEdges`,
  `PaperLib.VehicleRouting.CVRP.routeEdges`, `PaperLib.VehicleRouting.CVRP.routeEdgeSet`,
  `PaperLib.VehicleRouting.CVRP.solutionEdgeSet`, `PaperLib.VehicleRouting.CVRP.solutionDist`.
- **Costs, feasibility, and optimality**: `PaperLib.VehicleRouting.CVRP.pairCost`,
  `PaperLib.VehicleRouting.CVRP.Instance.routeDemand`,
  `PaperLib.VehicleRouting.CVRP.Instance.routeCost`,
  `PaperLib.VehicleRouting.CVRP.Instance.totalCost`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsRouteCapFeasible`,
  `PaperLib.VehicleRouting.CVRP.IsRoutePartition`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFeasible`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFixedFleetFeasible`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsOptimal`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFixedFleetOptimal`,
  `PaperLib.VehicleRouting.CVRP.Instance.excessViolation`.
- **Canonical constructions**: `PaperLib.VehicleRouting.CVRP.singletonRoutesSolution`,
  `PaperLib.VehicleRouting.CVRP.dropEmptyRoutes`.

## Main results

- **Solution distance pseudometric**: `PaperLib.VehicleRouting.CVRP.solutionDist_self`,
  `PaperLib.VehicleRouting.CVRP.solutionDist_comm`,
  `PaperLib.VehicleRouting.CVRP.solutionDist_eq_zero_iff`,
  `PaperLib.VehicleRouting.CVRP.solutionDist_triangle`.
- **Costs and excess violation**: `PaperLib.VehicleRouting.CVRP.Instance.routeCost_reverse`,
  `PaperLib.VehicleRouting.CVRP.Instance.routeCost_nonneg`,
  `PaperLib.VehicleRouting.CVRP.Instance.totalCost_nonneg`,
  `PaperLib.VehicleRouting.CVRP.Instance.excessViolation_eq_zero_iff`,
  `PaperLib.VehicleRouting.CVRP.Instance.isFeasible_iff_excessViolation_eq_zero`.
- **Existence, bounds, and finiteness**:
  `PaperLib.VehicleRouting.CVRP.isFeasible_singletonRoutesSolution`,
  `PaperLib.VehicleRouting.CVRP.exists_isFeasible_iff`,
  `PaperLib.VehicleRouting.CVRP.totalDemand_le_card_mul_capacity`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFeasible.length_customers_eq`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFeasible.numRoutes_le`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFeasible.length_route_le`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsFeasible.set_finite`,
  `PaperLib.VehicleRouting.CVRP.exists_isOptimal_of_exists_isFeasible`,
  `PaperLib.VehicleRouting.CVRP.exists_isFixedFleetOptimal_of_exists`,
  `PaperLib.VehicleRouting.CVRP.Instance.IsAdmissible.exists_isOptimal`.
- **Reversal, permutation, and empty-route invariances**:
  `PaperLib.VehicleRouting.CVRP.solutionEdgeSet_reverse_route`,
  `PaperLib.VehicleRouting.CVRP.solutionEdgeSet_reverse_all`,
  `PaperLib.VehicleRouting.CVRP.solutionEdgeSet_perm`,
  `PaperLib.VehicleRouting.CVRP.Instance.totalCost_perm`,
  `PaperLib.VehicleRouting.CVRP.Instance.isFeasible_perm`,
  `PaperLib.VehicleRouting.CVRP.solutionEdgeSet_dropEmptyRoutes`,
  `PaperLib.VehicleRouting.CVRP.totalCost_dropEmptyRoutes`,
  `PaperLib.VehicleRouting.CVRP.isFeasible_dropEmptyRoutes_of_partition`.

## References

- Paolo Toth and Daniele Vigo, *Models, relaxations and exact approaches for the capacitated
  vehicle routing problem*, Discrete Applied Mathematics (2002),
  doi:10.1016/s0166-218x(01)00351-1.
- Jens Lysgaard, Adam N. Letchford, and Richard Eglese, *A new branch-and-cut algorithm for the
  capacitated vehicle routing problem*, Mathematical Programming (2004),
  doi:10.1007/s10107-003-0481-8.
-/

public section

open scoped symmDiff

namespace PaperLib.VehicleRouting.CVRP

private lemma list_sum_nonneg : ∀ {l : List ℝ}, (∀ x ∈ l, 0 ≤ x) → 0 ≤ l.sum
  | [], _ => le_rfl
  | x :: _, h =>
    add_nonneg (h x List.mem_cons_self) (list_sum_nonneg fun y hy ↦ h y (List.mem_cons_of_mem x hy))

/-! ### CVRP instances, routes, solutions, and admissibility -/

/-- A CVRP instance over customer index type `ι` with depot `none : Option ι`. -/
@[ext] structure Instance (ι : Type*) where
  /-- Homogeneous vehicle capacity. -/
  capacity : ℝ
  /-- Customer demand function. -/
  demand : ι → ℝ
  /-- Pairwise travel cost on `Option ι` (`none` denotes the depot). -/
  dist : Option ι → Option ι → ℝ

/-- A single vehicle route as an ordered list of visited customers. -/
abbrev Route (ι : Type*) := List ι

/-- A CVRP candidate solution represented as a list of vehicle routes. -/
@[ext] structure Solution (ι : Type*) where
  /-- Ordered list of vehicle routes forming the solution. -/
  routes : List (Route ι)

section Core
variable {ι : Type*}
/-- Number of routes in a CVRP solution. -/
@[expose] def Solution.numRoutes (s : Solution ι) : ℕ := s.routes.length

/-- Flat list of customer visits across all routes of a CVRP solution. -/
@[expose] def Solution.customers (s : Solution ι) : List ι := s.routes.flatten

/-- Membership in `s.customers` holds iff customer `i` appears in some route of `s`. -/
theorem Solution.mem_customers {s : Solution ι} {i : ι} :
    i ∈ s.customers ↔ ∃ r ∈ s.routes, i ∈ r := by simp [Solution.customers]

/-- Standard admissibility conditions on a CVRP instance. -/
class Instance.IsAdmissible (I : Instance ι) : Prop where
  /-- Vehicle capacity is nonnegative. -/
  capacity_nonneg : 0 ≤ I.capacity
  /-- Every customer has nonnegative demand. -/
  demand_nonneg : ∀ i, 0 ≤ I.demand i
  /-- Every customer demand does not exceed vehicle capacity. -/
  demand_le_capacity : ∀ i, I.demand i ≤ I.capacity
  /-- Edge weights are nonnegative. -/
  dist_nonneg : ∀ u v, 0 ≤ I.dist u v
  /-- Edge weights are symmetric. -/
  dist_symm : ∀ u v, I.dist u v = I.dist v u
  /-- Self-distances are zero. -/
  dist_self : ∀ u, I.dist u u = 0

/-- A metric CVRP instance satisfies `Instance.IsAdmissible` and the triangle inequality. -/
class Instance.IsMetric (I : Instance ι) : Prop extends I.IsAdmissible where
  /-- Triangle inequality for travel costs. -/
  dist_triangle : ∀ u v w, I.dist u w ≤ I.dist u v + I.dist v w

/-- Closed-loop vertex sequence of a route `r`, starting and ending at the depot `none`. -/
@[expose] def routeVertices (r : Route ι) : List (Option ι) := none :: r.map some ++ [none]
end Core

/-! ### Closed-loop vertices, undirected edges, and solution distance -/

section PairEdges
variable {α : Type*}
/-- List of undirected consecutive pairs along a vertex list. -/
@[expose] def pairEdges : List α → List (Sym2 α)
  | [] | [_] => []
  | a :: b :: rest => s(a, b) :: pairEdges (b :: rest)

/-- `pairEdges` of the empty list is empty. -/
@[simp] theorem pairEdges_nil : pairEdges ([] : List α) = [] := rfl

/-- `pairEdges` of a singleton list is empty. -/
@[simp] theorem pairEdges_singleton (a : α) : pairEdges [a] = [] := rfl

/-- `pairEdges` on a list of length at least two prepends `s(a, b)`. -/
@[simp] theorem pairEdges_cons_cons (a b : α) (l : List α) :
    pairEdges (a :: b :: l) = s(a, b) :: pairEdges (b :: l) := rfl

/-- Splitting `pairEdges` across a shared junction vertex `x`. -/
theorem pairEdges_append_cons (l₁ : List α) (x : α) (l₂ : List α) :
    pairEdges (l₁ ++ x :: l₂) = pairEdges (l₁ ++ [x]) ++ pairEdges (x :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons a rest ih => cases rest with | nil => simp | cons b rest' => exact congrArg _ ih

/-- An edge lies in `pairEdges l` iff its endpoints appear consecutively in `l`. -/
theorem mem_pairEdges_iff {l : List α} {e : Sym2 α} :
    e ∈ pairEdges l ↔ ∃ (xs ys : List α) (a b : α), l = xs ++ a :: b :: ys ∧ e = s(a, b) := by
  induction l with
  | nil => simp
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [pairEdges_singleton, List.not_mem_nil, false_iff, not_exists]
      intro xs ys a b ⟨heq, _⟩; have := congrArg List.length heq; simp at this; omega
    | cons v rest' =>
      rw [pairEdges_cons_cons, List.mem_cons, ih]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨xs, ys, a, b, hrest, rfl⟩)
        · exact ⟨[], rest', u, v, rfl, rfl⟩
        · exact ⟨u :: xs, ys, a, b, by simp [hrest], rfl⟩
      · rintro ⟨xs, ys, a, b, heq, rfl⟩
        cases xs with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, rfl, _⟩; exact Or.inl rfl
        | cons w xs' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          exact Or.inr ⟨xs', ys, a, b, heq.2, rfl⟩
end PairEdges

section SolutionEdges
variable {ι : Type*}
/-- List of undirected edges traversed by a route `r` (empty if `r` is empty). -/
@[expose] def routeEdges (r : Route ι) : List (Sym2 (Option ι)) :=
  if r.isEmpty then [] else pairEdges (routeVertices r)
variable [DecidableEq ι]
/-- Finite set of undirected edges traversed by a route `r`. -/
@[expose] def routeEdgeSet (r : Route ι) : Finset (Sym2 (Option ι)) := (routeEdges r).toFinset

/-- Finite set of undirected edges occurring in at least one route of solution `s`. -/
@[expose] def solutionEdgeSet (s : Solution ι) : Finset (Sym2 (Option ι)) :=
  (s.routes.flatMap routeEdges).toFinset

/-- Symmetric-difference edge distance `|E^{s₁} ∆ E^{s₂}|` between two solutions. -/
@[expose] def solutionDist (s₁ s₂ : Solution ι) : ℕ :=
  (solutionEdgeSet s₁ ∆ solutionEdgeSet s₂).card

/-- Distance from any solution to itself is zero. -/
@[simp] theorem solutionDist_self (s : Solution ι) : solutionDist s s = 0 := by simp [solutionDist]

/-- `solutionDist` is symmetric. -/
theorem solutionDist_comm (s₁ s₂ : Solution ι) : solutionDist s₁ s₂ = solutionDist s₂ s₁ := by
  simp [solutionDist, symmDiff_comm]

/-- `solutionDist s₁ s₂ = 0` iff `s₁` and `s₂` have identical edge sets. -/
theorem solutionDist_eq_zero_iff {s₁ s₂ : Solution ι} :
    solutionDist s₁ s₂ = 0 ↔ solutionEdgeSet s₁ = solutionEdgeSet s₂ := by
  simp [solutionDist, Finset.card_eq_zero]

/-- Triangle inequality for `solutionDist`. -/
theorem solutionDist_triangle (s₁ s₂ s₃ : Solution ι) :
    solutionDist s₁ s₃ ≤ solutionDist s₁ s₂ + solutionDist s₂ s₃ :=
  (Finset.card_le_card
    (symmDiff_triangle (solutionEdgeSet s₁) (solutionEdgeSet s₂) (solutionEdgeSet s₃))).trans
    (Finset.card_union_le _ _)
end SolutionEdges

/-! ### Route demands, route costs, total costs, feasibility, and optimality -/

section PairCost
variable {α : Type*}
/-- Sum of `d` over consecutive pairs in a vertex list. -/
@[expose] def pairCost (d : α → α → ℝ) : List α → ℝ
  | [] | [_] => 0
  | a :: b :: rest => d a b + pairCost d (b :: rest)

/-- `pairCost` of the empty list is zero. -/
@[simp] theorem pairCost_nil (d : α → α → ℝ) : pairCost d [] = 0 := rfl

/-- `pairCost` of a singleton list is zero. -/
@[simp] theorem pairCost_singleton (d : α → α → ℝ) (a : α) : pairCost d [a] = 0 := rfl

/-- `pairCost` on a list of length at least two adds `d a b` to the tail cost. -/
@[simp] theorem pairCost_cons_cons (d : α → α → ℝ) (a b : α) (l : List α) :
    pairCost d (a :: b :: l) = d a b + pairCost d (b :: l) := rfl

/-- Splitting `pairCost` across a shared junction vertex `x`. -/
theorem pairCost_append_cons (d : α → α → ℝ) (l₁ : List α) (x : α) (l₂ : List α) :
    pairCost d (l₁ ++ x :: l₂) = pairCost d (l₁ ++ [x]) + pairCost d (x :: l₂) := by
  induction l₁ with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      change d a b + pairCost d ((b :: rest') ++ x :: l₂) =
        (d a b + pairCost d ((b :: rest') ++ [x])) + pairCost d (x :: l₂)
      rw [ih]; ring

/-- `pairCost` of appending two non-empty vertex lists includes the bridge cost. -/
theorem pairCost_append (d : α → α → ℝ) {l₁ l₂ : List α} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    pairCost d (l₁ ++ l₂) = pairCost d l₁ + d (l₁.getLast h₁) (l₂.head h₂) + pairCost d l₂ := by
  induction l₁ with
  | nil => exact absurd rfl h₁
  | cons a rest ih =>
    cases l₂ with
    | nil => exact absurd rfl h₂
    | cons y ys =>
      cases rest with
      | nil => simp
      | cons b rest' =>
        have hne : b :: rest' ≠ [] := List.cons_ne_nil _ _
        change d a b + pairCost d ((b :: rest') ++ y :: ys) =
          (d a b + pairCost d (b :: rest')) +
            d ((a :: b :: rest').getLast h₁) ((y :: ys).head h₂) + pairCost d (y :: ys)
        rw [ih hne, List.getLast_cons hne]; ring

/-- `pairCost` is nonnegative whenever `d` is pointwise nonnegative. -/
theorem pairCost_nonneg {d : α → α → ℝ} (hd : ∀ x y, 0 ≤ d x y) : ∀ l, 0 ≤ pairCost d l
  | [] | [_] => le_rfl
  | a :: b :: rest => add_nonneg (hd a b) (pairCost_nonneg hd (b :: rest))

/-- Reversing a vertex list preserves `pairCost` whenever `d` is symmetric. -/
theorem pairCost_reverse {d : α → α → ℝ} (hsym : ∀ x y, d x y = d y x) (l : List α) :
    pairCost d l.reverse = pairCost d l := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b rest' =>
      have hne : (b :: rest').reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
      rw [List.reverse_cons, pairCost_append d hne (List.cons_ne_nil _ _), ih]
      simp [hsym, add_comm]
end PairCost

section CostsAndPredicates
variable {ι : Type*}
/-- Total customer demand served by route `r` in instance `I`. -/
@[expose] def Instance.routeDemand (I : Instance ι) (r : Route ι) : ℝ := (r.map I.demand).sum

/-- Total closed-loop travel cost of route `r` in instance `I` (zero if `r` is empty). -/
@[expose] def Instance.routeCost (I : Instance ι) (r : Route ι) : ℝ :=
  if r.isEmpty then 0 else pairCost I.dist (routeVertices r)

/-- Marginal depot-insertion cost relating `I.routeCost (a :: b :: r)` and
`I.routeCost (b :: r)`. -/
theorem Instance.routeCost_cons_cons (I : Instance ι) (a b : ι) (r : Route ι) :
    I.routeCost (a :: b :: r) =
      I.dist none (some a) + I.dist (some a) (some b) - I.dist none (some b) +
        I.routeCost (b :: r) := by
  simp only [Instance.routeCost, routeVertices, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
    List.map_cons, List.cons_append, pairCost_cons_cons]; ring

/-- Reversing a route preserves its closed-loop cost on any admissible instance. -/
theorem Instance.routeCost_reverse (I : Instance ι) [I.IsAdmissible] (r : Route ι) :
    I.routeCost r.reverse = I.routeCost r := by
  cases r with
  | nil => rfl
  | cons a rest =>
    have hne : (a :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
    have hrev : routeVertices (a :: rest).reverse = (routeVertices (a :: rest)).reverse := by
      simp [routeVertices, List.map_reverse, List.reverse_append]
    simp only [Instance.routeCost, List.isEmpty_eq_false_iff.mpr hne, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, hrev]
    exact pairCost_reverse Instance.IsAdmissible.dist_symm _

/-- Route cost is nonnegative on any admissible instance. -/
theorem Instance.routeCost_nonneg (I : Instance ι) [I.IsAdmissible] (r : Route ι) :
    0 ≤ I.routeCost r := by
  rw [Instance.routeCost]; split_ifs
  · exact le_rfl
  · exact pairCost_nonneg Instance.IsAdmissible.dist_nonneg _

/-- Total objective cost of a solution `s`, equal to the sum of its route costs. -/
@[expose] def Instance.totalCost (I : Instance ι) (s : Solution ι) : ℝ :=
  (s.routes.map I.routeCost).sum

/-- Total solution cost is nonnegative on any admissible instance. -/
theorem Instance.totalCost_nonneg (I : Instance ι) [I.IsAdmissible] (s : Solution ι) :
    0 ≤ I.totalCost s :=
  list_sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; exact I.routeCost_nonneg r

/-- Capacity feasibility of a single route `r` in instance `I`. -/
@[expose] def Instance.IsRouteCapFeasible (I : Instance ι) (r : Route ι) : Prop :=
  I.routeDemand r ≤ I.capacity

/-- Route capacity feasibility holds iff `I.routeDemand r ≤ I.capacity`. -/
theorem Instance.isRouteCapFeasible_iff (I : Instance ι) (r : Route ι) :
    I.IsRouteCapFeasible r ↔ I.routeDemand r ≤ I.capacity := Iff.rfl

/-- Partition condition: every customer appears once in `s.customers` (`Nodup` and exhaustive). -/
@[expose] def IsRoutePartition (s : Solution ι) : Prop :=
  s.customers.Nodup ∧ ∀ i, i ∈ s.customers

/-- Characterization of `IsRoutePartition`. -/
theorem isRoutePartition_iff (s : Solution ι) :
    IsRoutePartition s ↔ s.customers.Nodup ∧ ∀ i, i ∈ s.customers := Iff.rfl

/-- Feasibility of `s` for `I`: non-empty routes, customer partition, and route capacity bounds. -/
@[expose] def Instance.IsFeasible (I : Instance ι) (s : Solution ι) : Prop :=
  (∀ r ∈ s.routes, r ≠ []) ∧ IsRoutePartition s ∧ ∀ r ∈ s.routes, I.IsRouteCapFeasible r

/-- Characterization of `Instance.IsFeasible`. -/
theorem Instance.isFeasible_iff (I : Instance ι) (s : Solution ι) :
    I.IsFeasible s ↔
      (∀ r ∈ s.routes, r ≠ []) ∧ IsRoutePartition s ∧ ∀ r ∈ s.routes, I.IsRouteCapFeasible r :=
  Iff.rfl

/-- Fixed-fleet feasibility of a CVRP solution `s` using exactly `m` vehicles. -/
@[expose] def Instance.IsFixedFleetFeasible (I : Instance ι) (m : ℕ) (s : Solution ι) : Prop :=
  I.IsFeasible s ∧ s.numRoutes = m

/-- Characterization of `Instance.IsFixedFleetFeasible`. -/
theorem Instance.isFixedFleetFeasible_iff (I : Instance ι) (m : ℕ) (s : Solution ι) :
    I.IsFixedFleetFeasible m s ↔ I.IsFeasible s ∧ s.numRoutes = m := Iff.rfl

/-- Global optimality of a feasible CVRP solution `s` with respect to `I.totalCost`. -/
@[expose] def Instance.IsOptimal (I : Instance ι) (s : Solution ι) : Prop :=
  I.IsFeasible s ∧ ∀ s', I.IsFeasible s' → I.totalCost s ≤ I.totalCost s'

/-- Characterization of `Instance.IsOptimal`. -/
theorem Instance.isOptimal_iff (I : Instance ι) (s : Solution ι) :
    I.IsOptimal s ↔ I.IsFeasible s ∧ ∀ s', I.IsFeasible s' → I.totalCost s ≤ I.totalCost s' :=
  Iff.rfl

/-- Global optimality among `m`-route feasible solutions for instance `I`. -/
@[expose] def Instance.IsFixedFleetOptimal (I : Instance ι) (m : ℕ) (s : Solution ι) : Prop :=
  I.IsFixedFleetFeasible m s ∧ ∀ s', I.IsFixedFleetFeasible m s' → I.totalCost s ≤ I.totalCost s'

/-- Characterization of `Instance.IsFixedFleetOptimal`. -/
theorem Instance.isFixedFleetOptimal_iff (I : Instance ι) (m : ℕ) (s : Solution ι) :
    I.IsFixedFleetOptimal m s ↔
      I.IsFixedFleetFeasible m s ∧
        ∀ s', I.IsFixedFleetFeasible m s' → I.totalCost s ≤ I.totalCost s' := Iff.rfl

/-- Total vehicle capacity violation `∑ r ∈ s.routes, max 0 (I.routeDemand r - I.capacity)`. -/
@[expose] def Instance.excessViolation (I : Instance ι) (s : Solution ι) : ℝ :=
  (s.routes.map fun r ↦ max 0 (I.routeDemand r - I.capacity)).sum

/-- Excess capacity violation is always nonnegative. -/
theorem Instance.excessViolation_nonneg (I : Instance ι) (s : Solution ι) :
    0 ≤ I.excessViolation s :=
  list_sum_nonneg fun _ hx ↦ by
    rcases List.mem_map.mp hx with ⟨r, _, rfl⟩; exact le_max_left 0 _

/-- Excess capacity violation equals zero iff every route is capacity-feasible. -/
theorem Instance.excessViolation_eq_zero_iff (I : Instance ι) (s : Solution ι) :
    I.excessViolation s = 0 ↔ ∀ r ∈ s.routes, I.IsRouteCapFeasible r := by
  rcases s with ⟨rs⟩; induction rs with
  | nil => simp [Instance.excessViolation]
  | cons r rs ih =>
    simp only [Instance.excessViolation, List.map_cons, List.sum_cons, List.mem_cons,
      forall_eq_or_imp, Instance.isRouteCapFeasible_iff] at ih ⊢
    have hn : 0 ≤ (rs.map fun r ↦ max 0 (I.routeDemand r - I.capacity)).sum :=
      I.excessViolation_nonneg ⟨rs⟩
    rw [add_eq_zero_iff_of_nonneg (le_max_left _ _) hn, max_eq_left_iff, sub_nonpos, ih]

/-- Feasibility is equivalent to non-empty routes, customer partition, and zero excess capacity
violation. -/
theorem Instance.isFeasible_iff_excessViolation_eq_zero (I : Instance ι) (s : Solution ι) :
    I.IsFeasible s ↔
      (∀ r ∈ s.routes, r ≠ []) ∧ IsRoutePartition s ∧ I.excessViolation s = 0 := by
  rw [Instance.isFeasible_iff, I.excessViolation_eq_zero_iff]
end CostsAndPredicates

/-! ### Existence and finiteness of feasible and optimal solutions -/

private lemma flatten_map_singleton {α : Type*} (l : List α) : (l.map fun i ↦ [i]).flatten = l := by
  induction l with | nil => rfl | cons a rest ih => simp [ih]

private lemma sum_map_flatten {α : Type*} (f : α → ℝ) (ll : List (List α)) :
    (ll.flatten.map f).sum = (ll.map fun l ↦ (l.map f).sum).sum := by
  induction ll with
  | nil => rfl
  | cons l rest ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

/-- Canonical CVRP solution assigning each customer `i : ι` to its own singleton route `[i]`. -/
@[expose] noncomputable def singletonRoutesSolution (ι : Type*) [Fintype ι] : Solution ι :=
  ⟨Finset.univ.toList.map fun i ↦ [i]⟩

/-- `singletonRoutesSolution` is feasible whenever every individual customer demand does not exceed
vehicle capacity. -/
theorem isFeasible_singletonRoutesSolution {ι : Type*} [Fintype ι] (I : Instance ι)
    (hdem : ∀ i, I.demand i ≤ I.capacity) : I.IsFeasible (singletonRoutesSolution ι) := by
  rw [Instance.isFeasible_iff, isRoutePartition_iff, singletonRoutesSolution,
    Solution.customers, flatten_map_singleton]
  refine ⟨?_, ⟨Finset.nodup_toList _, fun i ↦ Finset.mem_toList.mpr (Finset.mem_univ i)⟩, ?_⟩
  · intro r hr; rcases List.mem_map.mp hr with ⟨i, _, rfl⟩; exact List.cons_ne_nil i []
  · intro r hr
    rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
    simpa [Instance.isRouteCapFeasible_iff, Instance.routeDemand] using hdem i

/-- A feasible CVRP solution exists whenever every customer's demand is at most vehicle capacity. -/
theorem exists_isFeasible_of_demand_le {ι : Type*} [Finite ι] (I : Instance ι)
    (hdem : ∀ i, I.demand i ≤ I.capacity) : ∃ s, I.IsFeasible s := by
  cases nonempty_fintype ι
  exact ⟨singletonRoutesSolution ι, isFeasible_singletonRoutesSolution I hdem⟩

/-- Under nonnegative customer demands, a feasible CVRP solution exists iff every customer demand is
at most vehicle capacity. -/
theorem exists_isFeasible_iff {ι : Type*} [Finite ι] (I : Instance ι) (hdem : ∀ i, 0 ≤ I.demand i) :
    (∃ s, I.IsFeasible s) ↔ ∀ i, I.demand i ≤ I.capacity := by
  refine ⟨?_, exists_isFeasible_of_demand_le I⟩
  rintro ⟨s, hs⟩ i
  rcases Solution.mem_customers.mp (hs.2.1.2 i) with ⟨r, hr, hir⟩
  have hle : I.demand i ≤ (r.map I.demand).sum := by
    clear hr; induction r with
    | nil => cases hir
    | cons x xs ih =>
      rcases List.mem_cons.mp hir with rfl | hxs
      · exact le_add_of_nonneg_right (list_sum_nonneg fun y hy ↦ by
          rcases List.mem_map.mp hy with ⟨z, _, rfl⟩; exact hdem z)
      · exact le_add_of_nonneg_of_le (hdem x) (ih hxs)
  exact hle.trans (hs.2.2 r hr)

private lemma isRoutePartition_toFinset_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Solution ι} (h : IsRoutePartition s) : s.customers.toFinset = Finset.univ :=
  Finset.eq_univ_iff_forall.mpr fun i ↦ List.mem_toFinset.mpr (h.2 i)

/-- Total customer demand in any feasible CVRP solution is bounded above by the number of routes
times vehicle capacity. -/
theorem totalDemand_le_card_mul_capacity {ι : Type*} [Fintype ι] (I : Instance ι)
    {s : Solution ι} (hs : I.IsFeasible s) :
    ∑ i : ι, I.demand i ≤ (s.numRoutes : ℝ) * I.capacity := by
  classical
  rw [← isRoutePartition_toFinset_univ hs.2.1, List.sum_toFinset I.demand hs.2.1.1,
    Solution.customers, sum_map_flatten]
  have hle : ∀ l : List (Route ι), (∀ r ∈ l, I.routeDemand r ≤ I.capacity) →
      (l.map fun r ↦ (r.map I.demand).sum).sum ≤ (l.length : ℝ) * I.capacity := by
    intro l; induction l with
    | nil => simp
    | cons r rs ih =>
      intro h; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one]
      have h1 : (r.map I.demand).sum ≤ I.capacity := h r List.mem_cons_self
      have h2 := ih fun r' hr' ↦ h r' (List.mem_cons_of_mem r hr'); linarith
  exact hle s.routes hs.2.2

/-- The flattened customer list of any feasible CVRP solution has length `Fintype.card ι`. -/
theorem Instance.IsFeasible.length_customers_eq {ι : Type*} [Fintype ι] {I : Instance ι}
    {s : Solution ι} (hs : I.IsFeasible s) : s.customers.length = Fintype.card ι := by
  classical
  rw [← List.toFinset_card_of_nodup hs.2.1.1, isRoutePartition_toFinset_univ hs.2.1,
    Finset.card_univ]

private lemma list_length_le_flatten {α : Type*} :
    ∀ {ll : List (List α)}, (∀ l ∈ ll, l ≠ []) → ll.length ≤ ll.flatten.length
  | [], _ => le_rfl
  | l :: ls, h => by
    simp only [List.length_cons, List.flatten_cons, List.length_append]
    have h1 := List.length_pos_of_ne_nil (h l List.mem_cons_self)
    have h2 := list_length_le_flatten fun l' hl' ↦ h l' (List.mem_cons_of_mem l hl'); omega

private lemma mem_length_le_flatten {α : Type*} {r : List α} :
    ∀ {ll : List (List α)}, r ∈ ll → r.length ≤ ll.flatten.length
  | [], h => nomatch h
  | x :: xs, h => by
    simp only [List.flatten_cons, List.length_append]
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Nat.le_add_right _ _
    · exact (mem_length_le_flatten hxs).trans (Nat.le_add_left _ _)

/-- Every feasible CVRP solution uses at most `Fintype.card ι` routes. -/
theorem Instance.IsFeasible.numRoutes_le {ι : Type*} [Fintype ι] {I : Instance ι}
    {s : Solution ι} (hs : I.IsFeasible s) : s.numRoutes ≤ Fintype.card ι := by
  rw [Solution.numRoutes, ← hs.length_customers_eq, Solution.customers]
  exact list_length_le_flatten hs.1

/-- Every individual route in a feasible CVRP solution visits at most `Fintype.card ι` customers. -/
theorem Instance.IsFeasible.length_route_le {ι : Type*} [Fintype ι] {I : Instance ι}
    {s : Solution ι} (hs : I.IsFeasible s) {r : Route ι} (hr : r ∈ s.routes) :
    r.length ≤ Fintype.card ι := by
  rw [← hs.length_customers_eq, Solution.customers]; exact mem_length_le_flatten hr

/-- On any finite customer type, the set of feasible CVRP solutions is finite. -/
theorem Instance.IsFeasible.set_finite {ι : Type*} [Finite ι] (I : Instance ι) :
    {s : Solution ι | I.IsFeasible s}.Finite := by
  cases nonempty_fintype ι
  let RSet := {r : Route ι | r.length ≤ Fintype.card ι}
  have : Finite RSet := (List.finite_length_le ι _).to_subtype
  refine ((List.finite_length_le RSet (Fintype.card ι)).image
    fun rs : List RSet ↦ (⟨rs.map Subtype.val⟩ : Solution ι)).subset fun s hs ↦ ?_
  refine ⟨s.routes.attach.map fun r ↦ ⟨r.1, hs.length_route_le r.2⟩, ?_,
    by ext; simp [Function.comp_def]⟩
  simp only [Set.mem_ofPred_eq, List.length_map, List.length_attach]; exact hs.numRoutes_le

/-- Whenever a CVRP instance admits a feasible solution on a finite customer set, it attains a
globally optimal solution minimizing `I.totalCost`. -/
theorem exists_isOptimal_of_exists_isFeasible {ι : Type*} [Finite ι] {I : Instance ι}
    (hfeas : ∃ s, I.IsFeasible s) : ∃ s, I.IsOptimal s :=
  Set.exists_min_image _ I.totalCost (Instance.IsFeasible.set_finite I) hfeas

/-- Whenever a CVRP instance admits a feasible solution using `m` routes on a finite customer set,
it attains an optimal `m`-route solution minimizing `I.totalCost`. -/
theorem exists_isFixedFleetOptimal_of_exists {ι : Type*} [Finite ι] {I : Instance ι}
    {m : ℕ} (hfeas : ∃ s, I.IsFixedFleetFeasible m s) : ∃ s, I.IsFixedFleetOptimal m s :=
  Set.exists_min_image {s : Solution ι | I.IsFixedFleetFeasible m s} I.totalCost
    ((Instance.IsFeasible.set_finite I).subset fun _ hs ↦ hs.1) hfeas

/-- Every admissible CVRP instance on a finite customer set admits an optimal solution. -/
theorem Instance.IsAdmissible.exists_isOptimal {ι : Type*} [Finite ι] (I : Instance ι)
    [I.IsAdmissible] : ∃ s, I.IsOptimal s :=
  exists_isOptimal_of_exists_isFeasible
    (exists_isFeasible_of_demand_le I Instance.IsAdmissible.demand_le_capacity)

/-! ### Edge-set, route-order, and empty-route invariances -/

/-- Reversing a vertex list reverses its undirected consecutive edge list. -/
theorem pairEdges_reverse {α : Type*} (l : List α) :
    pairEdges l.reverse = (pairEdges l).reverse := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      cases rest' with
      | nil => simp [pairEdges_cons_cons, pairEdges_singleton, Sym2.eq_swap]
      | cons c rest'' =>
        have hrev : (b :: c :: rest'').reverse = (c :: rest'').reverse ++ [b] := by simp
        rw [List.reverse_cons, hrev, List.append_assoc, List.cons_append, List.nil_append,
          pairEdges_append_cons, ← hrev, ih]
        simp [pairEdges_cons_cons, Sym2.eq_swap]

section Invariances
variable {ι : Type*}
/-- Reversing a route reverses its closed-loop edge list. -/
theorem routeEdges_reverse (r : Route ι) : routeEdges r.reverse = (routeEdges r).reverse := by
  cases r with
  | nil => rfl
  | cons a rest =>
    have hne : (a :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil _ _)
    have hrev : routeVertices (a :: rest).reverse = (routeVertices (a :: rest)).reverse := by
      simp [routeVertices, List.map_reverse, List.reverse_append]
    simp only [routeEdges, List.isEmpty_eq_false_iff.mpr hne, List.isEmpty_cons,
      Bool.false_eq_true, ↓reduceIte, hrev, pairEdges_reverse]

/-- Reversing a route preserves its undirected edge set. -/
@[simp] theorem routeEdgeSet_reverse [DecidableEq ι] (r : Route ι) :
    routeEdgeSet r.reverse = routeEdgeSet r := by ext e; simp [routeEdgeSet, routeEdges_reverse]

/-- Reversing a single route inside a solution preserves `solutionEdgeSet`. -/
theorem solutionEdgeSet_reverse_route [DecidableEq ι] (rs₁ : List (Route ι)) (r : Route ι)
    (rs₂ : List (Route ι)) :
    solutionEdgeSet ⟨rs₁ ++ r.reverse :: rs₂⟩ = solutionEdgeSet ⟨rs₁ ++ r :: rs₂⟩ := by
  ext e; simp [solutionEdgeSet, routeEdges_reverse]

/-- Reversing every route in a solution preserves `solutionEdgeSet`. -/
theorem solutionEdgeSet_reverse_all [DecidableEq ι] (rs : List (Route ι)) :
    solutionEdgeSet ⟨rs.map List.reverse⟩ = solutionEdgeSet ⟨rs⟩ := by
  ext e; simp only [solutionEdgeSet, List.mem_toFinset, List.mem_flatMap, List.mem_map]
  exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, he⟩ ↦ ⟨r, hr, by simpa [routeEdges_reverse] using he⟩,
    fun ⟨r, hr, he⟩ ↦ ⟨r.reverse, ⟨r, hr, rfl⟩, by simpa [routeEdges_reverse] using he⟩⟩

/-- Permuting the list of routes in a solution preserves `solutionEdgeSet`. -/
theorem solutionEdgeSet_perm [DecidableEq ι] {rs₁ rs₂ : List (Route ι)} (h : rs₁.Perm rs₂) :
    solutionEdgeSet ⟨rs₁⟩ = solutionEdgeSet ⟨rs₂⟩ := by ext e; simp [solutionEdgeSet, h.mem_iff]

/-- Permuting the list of routes in a solution preserves `I.totalCost`. -/
theorem Instance.totalCost_perm (I : Instance ι) {rs₁ rs₂ : List (Route ι)} (h : rs₁.Perm rs₂) :
    I.totalCost ⟨rs₁⟩ = I.totalCost ⟨rs₂⟩ := (h.map I.routeCost).sum_eq

/-- Permuting the list of routes in a solution preserves `I.excessViolation`. -/
theorem Instance.excessViolation_perm (I : Instance ι) {rs₁ rs₂ : List (Route ι)}
    (h : rs₁.Perm rs₂) : I.excessViolation ⟨rs₁⟩ = I.excessViolation ⟨rs₂⟩ :=
  (h.map fun r ↦ max 0 (I.routeDemand r - I.capacity)).sum_eq

/-- Permuting the list of routes in a solution preserves `IsRoutePartition`. -/
theorem isRoutePartition_perm {rs₁ rs₂ : List (Route ι)} (h : rs₁.Perm rs₂) :
    IsRoutePartition ⟨rs₁⟩ ↔ IsRoutePartition ⟨rs₂⟩ :=
  have hf : rs₁.flatten.Perm rs₂.flatten := by simpa [List.flatMap_id] using h.flatMap_right id
  and_congr hf.nodup_iff (forall_congr' fun _ ↦ hf.mem_iff)

/-- Permuting the list of routes in a solution preserves `I.IsFeasible`. -/
theorem Instance.isFeasible_perm (I : Instance ι) {rs₁ rs₂ : List (Route ι)} (h : rs₁.Perm rs₂) :
    I.IsFeasible ⟨rs₁⟩ ↔ I.IsFeasible ⟨rs₂⟩ :=
  have hm {P : Route ι → Prop} : (∀ r ∈ rs₁, P r) ↔ ∀ r ∈ rs₂, P r :=
    ⟨fun f r hr ↦ f r (h.mem_iff.mpr hr), fun f r hr ↦ f r (h.mem_iff.mp hr)⟩
  and_congr hm (and_congr (isRoutePartition_perm h) hm)

/-- Permuting the routes of the first solution preserves `solutionDist`. -/
theorem solutionDist_perm_left [DecidableEq ι] {rs₁ rs₂ : List (Route ι)} (h : rs₁.Perm rs₂)
    (s : Solution ι) : solutionDist ⟨rs₁⟩ s = solutionDist ⟨rs₂⟩ s := by
  simp [solutionDist, solutionEdgeSet_perm h]

/-- Permuting the routes of the second solution preserves `solutionDist`. -/
theorem solutionDist_perm_right [DecidableEq ι] (s : Solution ι) {rs₁ rs₂ : List (Route ι)}
    (h : rs₁.Perm rs₂) : solutionDist s ⟨rs₁⟩ = solutionDist s ⟨rs₂⟩ := by
  simp [solutionDist, solutionEdgeSet_perm h]

/-- Inserting an empty route at any position preserves `solutionEdgeSet`. -/
theorem routeEdgeSet_empty_add [DecidableEq ι] (rs₁ rs₂ : List (Route ι)) :
    solutionEdgeSet ⟨rs₁ ++ [] :: rs₂⟩ = solutionEdgeSet ⟨rs₁ ++ rs₂⟩ := by
      simp [solutionEdgeSet, routeEdges]

/-- Prepending an empty route preserves `solutionEdgeSet`. -/
theorem solutionEdgeSet_cons_nil [DecidableEq ι] (rs : List (Route ι)) :
    solutionEdgeSet ⟨[] :: rs⟩ = solutionEdgeSet ⟨rs⟩ := routeEdgeSet_empty_add [] rs

/-- Inserting an empty route at any position preserves `I.totalCost`. -/
theorem totalCost_empty_add (I : Instance ι) (rs₁ rs₂ : List (Route ι)) :
    I.totalCost ⟨rs₁ ++ [] :: rs₂⟩ = I.totalCost ⟨rs₁ ++ rs₂⟩ := by
      simp [Instance.totalCost, Instance.routeCost]

/-- Prepending an empty route preserves `I.totalCost`. -/
theorem totalCost_cons_nil (I : Instance ι) (rs : List (Route ι)) :
    I.totalCost ⟨[] :: rs⟩ = I.totalCost ⟨rs⟩ := totalCost_empty_add I [] rs

/-- Inserting an empty route at any position preserves `I.excessViolation` when `0 ≤ I.capacity`. -/
theorem excessViolation_empty_add (I : Instance ι) (hcap : 0 ≤ I.capacity)
    (rs₁ rs₂ : List (Route ι)) :
    I.excessViolation ⟨rs₁ ++ [] :: rs₂⟩ = I.excessViolation ⟨rs₁ ++ rs₂⟩ := by
  simp [Instance.excessViolation, Instance.routeDemand, max_eq_left (neg_nonpos.mpr hcap)]

/-- Prepending an empty route preserves `I.excessViolation` when `0 ≤ I.capacity`. -/
theorem excessViolation_cons_nil (I : Instance ι) (hcap : 0 ≤ I.capacity) (rs : List (Route ι)) :
    I.excessViolation ⟨[] :: rs⟩ = I.excessViolation ⟨rs⟩ := excessViolation_empty_add I hcap [] rs

/-- Inserting an empty route at any position preserves `IsRoutePartition`. -/
theorem isRoutePartition_empty_add (rs₁ rs₂ : List (Route ι)) :
    IsRoutePartition ⟨rs₁ ++ [] :: rs₂⟩ ↔ IsRoutePartition ⟨rs₁ ++ rs₂⟩ := by
      simp [isRoutePartition_iff, Solution.customers]

/-- Prepending an empty route preserves `IsRoutePartition`. -/
theorem isRoutePartition_cons_nil (rs : List (Route ι)) :
    IsRoutePartition ⟨[] :: rs⟩ ↔ IsRoutePartition ⟨rs⟩ := isRoutePartition_empty_add [] rs

/-- Inserting an empty route into the first solution preserves `solutionDist`. -/
theorem solutionDist_empty_add_left [DecidableEq ι] (rs₁ rs₂ : List (Route ι)) (s : Solution ι) :
    solutionDist ⟨rs₁ ++ [] :: rs₂⟩ s = solutionDist ⟨rs₁ ++ rs₂⟩ s := by
      simp [solutionDist, routeEdgeSet_empty_add]

/-- Inserting an empty route into the second solution preserves `solutionDist`. -/
theorem solutionDist_empty_add_right [DecidableEq ι] (s : Solution ι) (rs₁ rs₂ : List (Route ι)) :
    solutionDist s ⟨rs₁ ++ [] :: rs₂⟩ = solutionDist s ⟨rs₁ ++ rs₂⟩ := by
      simp [solutionDist, routeEdgeSet_empty_add]

/-- Prepending an empty route to the left solution preserves `solutionDist`. -/
@[simp] theorem solutionDist_cons_nil_left [DecidableEq ι] (rs : List (Route ι)) (s : Solution ι) :
    solutionDist ⟨[] :: rs⟩ s = solutionDist ⟨rs⟩ s := solutionDist_empty_add_left [] rs s

/-- Prepending an empty route to the right solution preserves `solutionDist`. -/
@[simp] theorem solutionDist_cons_nil_right [DecidableEq ι] (s : Solution ι) (rs : List (Route ι)) :
    solutionDist s ⟨[] :: rs⟩ = solutionDist s ⟨rs⟩ := solutionDist_empty_add_right s [] rs

/-- Removes all empty routes from a CVRP solution. -/
@[expose] def dropEmptyRoutes (s : Solution ι) : Solution ι := ⟨s.routes.filter fun r ↦ !r.isEmpty⟩

private lemma flatten_filter_nonempty {α : Type*} (rs : List (List α)) :
    (rs.filter fun r ↦ !r.isEmpty).flatten = rs.flatten := by
  induction rs with | nil => rfl | cons r rest ih => cases r <;> simp [ih]

/-- Removing empty routes preserves the customer list. -/
@[simp] theorem customers_dropEmptyRoutes (s : Solution ι) :
    (dropEmptyRoutes s).customers = s.customers := flatten_filter_nonempty s.routes

/-- Removing empty routes preserves `IsRoutePartition`. -/
theorem isRoutePartition_dropEmptyRoutes (s : Solution ι) :
    IsRoutePartition (dropEmptyRoutes s) ↔ IsRoutePartition s := by simp [isRoutePartition_iff]

/-- Removing empty routes preserves `solutionEdgeSet`. -/
@[simp] theorem solutionEdgeSet_dropEmptyRoutes [DecidableEq ι] (s : Solution ι) :
    solutionEdgeSet (dropEmptyRoutes s) = solutionEdgeSet s := by
  ext e; simp only [solutionEdgeSet, dropEmptyRoutes, List.mem_toFinset, List.mem_flatMap,
    List.mem_filter, Bool.not_eq_true']
  refine ⟨fun ⟨r, ⟨hr, _⟩, he⟩ ↦ ⟨r, hr, he⟩, fun ⟨r, hr, he⟩ ↦ ⟨r, ⟨hr, ?_⟩, he⟩⟩
  cases r with | nil => simp [routeEdges] at he | cons _ _ => rfl

private lemma sum_map_filter_nonempty {α : Type*} (f : List α → ℝ) (hf : f [] = 0) :
    ∀ rs : List (List α), ((rs.filter fun r ↦ !r.isEmpty).map f).sum = (rs.map f).sum
  | [] => rfl
  | [] :: rs => by simp [hf, sum_map_filter_nonempty f hf rs]
  | (a :: r) :: rs => by simp [sum_map_filter_nonempty f hf rs]

/-- Removing empty routes preserves `I.totalCost`. -/
@[simp] theorem totalCost_dropEmptyRoutes (I : Instance ι) (s : Solution ι) :
    I.totalCost (dropEmptyRoutes s) = I.totalCost s :=
      sum_map_filter_nonempty I.routeCost rfl s.routes

/-- Removing empty routes preserves `I.excessViolation` when `0 ≤ I.capacity`. -/
theorem excessViolation_dropEmptyRoutes (I : Instance ι) (hcap : 0 ≤ I.capacity) (s : Solution ι) :
    I.excessViolation (dropEmptyRoutes s) = I.excessViolation s :=
  sum_map_filter_nonempty (fun r ↦ max 0 (I.routeDemand r - I.capacity))
    (by simp [Instance.routeDemand, max_eq_left (neg_nonpos.mpr hcap)]) s.routes

/-- Removing empty routes preserves `solutionDist` in the first argument. -/
@[simp] theorem solutionDist_dropEmptyRoutes_left [DecidableEq ι] (s₁ s₂ : Solution ι) :
    solutionDist (dropEmptyRoutes s₁) s₂ = solutionDist s₁ s₂ := by simp [solutionDist]

/-- Removing empty routes preserves `solutionDist` in the second argument. -/
@[simp] theorem solutionDist_dropEmptyRoutes_right [DecidableEq ι] (s₁ s₂ : Solution ι) :
    solutionDist s₁ (dropEmptyRoutes s₂) = solutionDist s₁ s₂ := by simp [solutionDist]

/-- Any route partition whose routes all satisfy capacity becomes a feasible CVRP solution after
removing empty routes. -/
theorem isFeasible_dropEmptyRoutes_of_partition (I : Instance ι) {s : Solution ι}
    (hpart : IsRoutePartition s) (hcap : ∀ r ∈ s.routes, I.IsRouteCapFeasible r) :
    I.IsFeasible (dropEmptyRoutes s) :=
  ⟨fun _ hr ↦ List.isEmpty_eq_false_iff.mp ((Bool.not_eq_true' _).mp (List.mem_filter.mp hr).2),
    (isRoutePartition_dropEmptyRoutes s).mpr hpart, fun r hr ↦ hcap r (List.mem_filter.mp hr).1⟩
end Invariances

end PaperLib.VehicleRouting.CVRP
