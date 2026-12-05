module

public import PaperLib.Optimization.Combinatorial.VehicleRouting.Basic

/-!
# Successor-Variable Constraint-Programming Formulation and Path Equivalence

Successor-pointer Constraint Programming (CP) representation of Pickup-and-Delivery Problems with
Time Windows (PDPTW) over general request sets `R`, vehicle sets `K`, and time domains `τ`,
establishing the exact structural and duration-preserving equivalence between path-based route plans
(`RoutePlan` / `IsPathFeasible`) and Kilby–Shaw / OR-Tools successor assignments
(`CPAssignment` / `IsCPFeasible`), together with a subtour separation witness on zero-duration
networks.

## Main definitions

- **Successor carrier and vehicle encoding**: `PaperLib.VehicleRouting.CPAssignment` and
  `PaperLib.VehicleRouting.vehicleFinEquiv`.
- **Core propagation, standard VRP routing, and CP objective**:
  `PaperLib.VehicleRouting.IsCoreModelFeasible`, `PaperLib.VehicleRouting.IsStandardVRPRouting`,
  `PaperLib.VehicleRouting.IsCPFeasible`, and `PaperLib.VehicleRouting.cpTotalDuration`.
- **Conversions between route plans and CP assignments**: `PaperLib.VehicleRouting.traceNextChain`,
  `PaperLib.VehicleRouting.toRoutePlan`, `PaperLib.VehicleRouting.nextInRoute`,
  `PaperLib.VehicleRouting.assignedVehicle`, `PaperLib.VehicleRouting.toCPAssignment`, and
  `PaperLib.VehicleRouting.toCPAssignmentCanonical`.
- **Benchmark and subtour separation witnesses**: `PaperLib.VehicleRouting.benchmarkCPAssignment`,
  `PaperLib.VehicleRouting.subtourNetwork`, and `PaperLib.VehicleRouting.cyclicCPAssignment`.

## Main results

- **Structural invariants and monotonicity**:
  `PaperLib.VehicleRouting.IsCPFeasible.active_pickup_eq_dropoff`,
  `PaperLib.VehicleRouting.precedes_of_pos_step`, `PaperLib.VehicleRouting.cpTotalDuration_nonneg`,
  and `PaperLib.VehicleRouting.toCPAssignmentCanonical_eq_toCPAssignment_of_all_served`.
- **Path–CP equivalence and fleet-wide duration bounds**:
  `PaperLib.VehicleRouting.IsStandardVRPRouting.mem_toRoutePlan_routes_iff`,
  `PaperLib.VehicleRouting.IsStandardVRPRouting.totalRouteDuration_toRoutePlan`,
  `PaperLib.VehicleRouting.IsCPFeasible.toRoutePlan_isPathFeasible`,
  `PaperLib.VehicleRouting.IsPathFeasible.toRoutePlan_routes_toCPAssignmentCanonical`,
  `PaperLib.VehicleRouting.IsPathFeasible.toCPAssignment_isCPFeasible`,
  `PaperLib.VehicleRouting.IsPathFeasible.cpTotalDuration_toCPAssignmentCanonical`,
  `PaperLib.VehicleRouting.exists_isPathFeasible_served_iff_exists_isCPFeasible`,
  `PaperLib.VehicleRouting.exists_isPathFeasible_iff_exists_isCPFeasible`,
  `PaperLib.VehicleRouting.cpTotalDuration_le_card_mul_maxShift`, and
  `PaperLib.VehicleRouting.cpTotalDuration_le_card_mul_maxShift_int`.
- **Benchmark and subtour separation theorems**:
  `PaperLib.VehicleRouting.isCPFeasible_benchmarkCPAssignment`,
  `PaperLib.VehicleRouting.subtourNetwork_properties`,
  `PaperLib.VehicleRouting.isCoreModelFeasible_cyclicCPAssignment`,
  `PaperLib.VehicleRouting.not_isStandardVRPRouting_cyclicCPAssignment`, and
  `PaperLib.VehicleRouting.exists_isCoreModelFeasible_cyclic_not_isCPFeasible`.

## References

- Gerardo Berbeglia, Jean-François Cordeau, Irina Gribkovskaia, and Gilbert Laporte, *Static
  pickup and delivery problems: a classification scheme and survey*, TOP 15 (2007), 1–31,
  DOI `10.1007/s11750-007-0009-0`.
- Paolo Toth and Daniele Vigo, *Models, relaxations and exact approaches for the capacitated
  vehicle routing problem*, Discrete Applied Mathematics 123 (2002), 487–512,
  DOI `10.1016/s0166-218x(01)00351-1`.
-/

public section

namespace PaperLib.VehicleRouting

/-! ### Successor-pointer CP assignment carrier and optional-vehicle encoding -/

/-- A Constraint Programming (CP) successor-pointer assignment over request set `R`, vehicle set
`K`, and time type `τ`, recording each node's immediate successor `next`, activity flag `active`,
assigned vehicle `vehicle` (`none` for unvisited requests and end depots), service start `time`,
and arrival `load`. -/
@[ext] structure CPAssignment (R K τ : Type*) where
  /-- Immediate successor pointer (`next v = v` on unvisited requests and end depots). -/
  next : Node R K → Node R K
  /-- Boolean activity indicator (`true` on start depots and visited request nodes). -/
  active : Node R K → Bool
  /-- Assigned vehicle (`some k` on `startDepot k` and visited requests, `none` otherwise). -/
  vehicle : Node R K → Option K
  /-- Service start time at each node. -/
  time : Node R K → τ
  /-- Vehicle load upon arriving at each node (prior to adding `demand`). -/
  load : Node R K → ℤ

/-- Canonical equivalence `Option (Fin m) ≃ Fin (m + 1)` encoding an unassigned dummy vehicle
`none` as `0` and an assigned vehicle `some k` as `k.succ`. -/
@[expose] def vehicleFinEquiv (m : ℕ) : Option (Fin m) ≃ Fin (m + 1) where
  toFun | none => 0 | some k => k.succ
  invFun := Fin.cases none some
  left_inv | none => rfl | some _ => rfl
  right_inv y := Fin.cases rfl (fun _ ↦ rfl) y

section VehicleFinSimp
variable (m : ℕ)
@[simp, grind =] lemma vehicleFinEquiv_none : vehicleFinEquiv m none = 0 := rfl

@[simp, grind =] lemma vehicleFinEquiv_some (k : Fin m) :
    vehicleFinEquiv m (some k) = k.succ := rfl

@[simp, grind =] lemma vehicleFinEquiv_symm_zero : (vehicleFinEquiv m).symm 0 = none := rfl

@[simp, grind =] lemma vehicleFinEquiv_symm_succ (k : Fin m) :
    (vehicleFinEquiv m).symm k.succ = some k := rfl
end VehicleFinSimp

/-! ### Core resource-propagation constraints and standard VRP routing invariants -/

section FeasibilityPredicates
variable {R K τ : Type*}

/-- Core CP resource, pairing, window, and shift constraints on `(N, x)`:
time propagation along non-self non-end-depot `next` arcs, global time windows, admissible depot
departure times, route shift bounds, pickup–dropoff vehicle equality and time precedence, load
propagation along active arcs, global capacity bounds, and zero initial depot loads. -/
@[expose] def IsCoreModelFeasible [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : Prop :=
  (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
      x.time i + N.serviceTime i + N.travelTime i (x.next i) ≤ x.time (x.next i)) ∧
    (∀ v : Node R K, N.winStart v ≤ x.time v ∧ x.time v ≤ N.winEnd v) ∧
    (∀ k : K, x.time (.startDepot k) ∈ N.startTimes) ∧
    (∀ k : K, x.time (.endDepot k) - x.time (.startDepot k) ≤ N.maxShift) ∧
    (∀ r : R, x.vehicle (.pickup r) = x.vehicle (.dropoff r)) ∧
    (∀ r : R, x.time (.pickup r) ≤ x.time (.dropoff r)) ∧
    (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i → x.load i + N.demand i = x.load (x.next i)) ∧
    (∀ v : Node R K, 0 ≤ x.load v ∧ x.load v ≤ N.capacity) ∧ ∀ k : K, x.load (.startDepot k) = 0

lemma isCoreModelFeasible_def [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : IsCoreModelFeasible N x =
    ((∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
        x.time i + N.serviceTime i + N.travelTime i (x.next i) ≤ x.time (x.next i)) ∧
      (∀ v : Node R K, N.winStart v ≤ x.time v ∧ x.time v ≤ N.winEnd v) ∧
      (∀ k : K, x.time (.startDepot k) ∈ N.startTimes) ∧
      (∀ k : K, x.time (.endDepot k) - x.time (.startDepot k) ≤ N.maxShift) ∧
      (∀ r : R, x.vehicle (.pickup r) = x.vehicle (.dropoff r)) ∧
      (∀ r : R, x.time (.pickup r) ≤ x.time (.dropoff r)) ∧
      (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i → x.load i + N.demand i = x.load (x.next i)) ∧
      (∀ v : Node R K, 0 ≤ x.load v ∧ x.load v ≤ N.capacity) ∧
      ∀ k : K, x.load (.startDepot k) = 0) := rfl

@[grind =] lemma isCoreModelFeasible_iff [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : IsCoreModelFeasible N x ↔
    (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
        x.time i + N.serviceTime i + N.travelTime i (x.next i) ≤ x.time (x.next i)) ∧
      (∀ v : Node R K, N.winStart v ≤ x.time v ∧ x.time v ≤ N.winEnd v) ∧
      (∀ k : K, x.time (.startDepot k) ∈ N.startTimes) ∧
      (∀ k : K, x.time (.endDepot k) - x.time (.startDepot k) ≤ N.maxShift) ∧
      (∀ r : R, x.vehicle (.pickup r) = x.vehicle (.dropoff r)) ∧
      (∀ r : R, x.time (.pickup r) ≤ x.time (.dropoff r)) ∧
      (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i → x.load i + N.demand i = x.load (x.next i)) ∧
      (∀ v : Node R K, 0 ≤ x.load v ∧ x.load v ≤ N.capacity) ∧
      ∀ k : K, x.load (.startDepot k) = 0 := Iff.rfl

/-- Standard Kilby–Shaw / OR-Tools VRP structural routing constraints on `(N, x)`:
absorbing end depots, active origin depots, request self-loop iff inactive iff unassigned,
underlying digraph adjacency and non-origin targets on active transitions, `alldifferent`
injectivity of `next` on active outgoing nodes, vehicle conservation to matching end depots,
subtour acyclicity on active request nodes, and pickup-to-dropoff reachability along `next`. -/
@[expose] def IsStandardVRPRouting (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : Prop :=
  (∀ k : K, x.next (.endDepot k) = .endDepot k ∧ x.active (.endDepot k) = false ∧
      x.vehicle (.endDepot k) = none) ∧
    (∀ k : K, x.next (.startDepot k) ≠ .startDepot k ∧ x.active (.startDepot k) = true ∧
      x.vehicle (.startDepot k) = some k) ∧
    (∀ v : Node R K, v.isRequest →
      (x.active v = true ↔ x.next v ≠ v) ∧ (x.active v = true ↔ (x.vehicle v).isSome)) ∧
    (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
      N.graph.Adj i (x.next i) ∧ ¬ (x.next i).isStartDepot) ∧
    Set.InjOn x.next {i : Node R K | i.isStartDepot ∨ (i.isRequest ∧ x.active i = true)} ∧
    (∀ (i : Node R K) (k : K), (i = .startDepot k ∨ (i.isRequest ∧ x.vehicle i = some k)) →
      ((x.next i).isRequest ∧ x.vehicle (x.next i) = some k) ∨ x.next i = .endDepot k) ∧
    (∀ v : Node R K, v.isRequest → x.active v = true → ∀ n : ℕ, 1 ≤ n → (x.next^[n]) v ≠ v) ∧
    ∀ r : R, x.active (.pickup r) = true → ∃ n : ℕ, 1 ≤ n ∧ (x.next^[n]) (.pickup r) = .dropoff r

lemma isStandardVRPRouting_def (N : VRPNetwork R K τ) (x : CPAssignment R K τ) :
    IsStandardVRPRouting N x =
      ((∀ k : K, x.next (.endDepot k) = .endDepot k ∧ x.active (.endDepot k) = false ∧
          x.vehicle (.endDepot k) = none) ∧
        (∀ k : K, x.next (.startDepot k) ≠ .startDepot k ∧ x.active (.startDepot k) = true ∧
          x.vehicle (.startDepot k) = some k) ∧
        (∀ v : Node R K, v.isRequest →
          (x.active v = true ↔ x.next v ≠ v) ∧ (x.active v = true ↔ (x.vehicle v).isSome)) ∧
        (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
          N.graph.Adj i (x.next i) ∧ ¬ (x.next i).isStartDepot) ∧
        Set.InjOn x.next {i : Node R K | i.isStartDepot ∨ (i.isRequest ∧ x.active i = true)} ∧
        (∀ (i : Node R K) (k : K), (i = .startDepot k ∨ (i.isRequest ∧ x.vehicle i = some k)) →
          ((x.next i).isRequest ∧ x.vehicle (x.next i) = some k) ∨ x.next i = .endDepot k) ∧
        (∀ v : Node R K, v.isRequest → x.active v = true → ∀ n : ℕ, 1 ≤ n → (x.next^[n]) v ≠ v) ∧
        ∀ r : R, x.active (.pickup r) = true →
          ∃ n : ℕ, 1 ≤ n ∧ (x.next^[n]) (.pickup r) = .dropoff r) := rfl

@[grind =] lemma isStandardVRPRouting_iff (N : VRPNetwork R K τ) (x : CPAssignment R K τ) :
    IsStandardVRPRouting N x ↔
      (∀ k : K, x.next (.endDepot k) = .endDepot k ∧ x.active (.endDepot k) = false ∧
          x.vehicle (.endDepot k) = none) ∧
        (∀ k : K, x.next (.startDepot k) ≠ .startDepot k ∧ x.active (.startDepot k) = true ∧
          x.vehicle (.startDepot k) = some k) ∧
        (∀ v : Node R K, v.isRequest →
          (x.active v = true ↔ x.next v ≠ v) ∧ (x.active v = true ↔ (x.vehicle v).isSome)) ∧
        (∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
          N.graph.Adj i (x.next i) ∧ ¬ (x.next i).isStartDepot) ∧
        Set.InjOn x.next {i : Node R K | i.isStartDepot ∨ (i.isRequest ∧ x.active i = true)} ∧
        (∀ (i : Node R K) (k : K), (i = .startDepot k ∨ (i.isRequest ∧ x.vehicle i = some k)) →
          ((x.next i).isRequest ∧ x.vehicle (x.next i) = some k) ∨ x.next i = .endDepot k) ∧
        (∀ v : Node R K, v.isRequest → x.active v = true → ∀ n : ℕ, 1 ≤ n → (x.next^[n]) v ≠ v) ∧
        ∀ r : R, x.active (.pickup r) = true →
          ∃ n : ℕ, 1 ≤ n ∧ (x.next^[n]) (.pickup r) = .dropoff r := Iff.rfl

namespace IsStandardVRPRouting
variable {N : VRPNetwork R K τ} {x : CPAssignment R K τ}

/-- Every end depot is a fixed point of all iterates `x.next^[n]`. -/
theorem iterate_next_endDepot (h : IsStandardVRPRouting N x) (k : K) (n : ℕ) :
    (x.next^[n]) (.endDepot k) = .endDepot k := Function.iterate_fixed (h.1 k).1 n

/-- Under `IsStandardVRPRouting`, `¬ i.isEndDepot ∧ i ≠ x.next i` holds iff `i` is either a start
depot or an active request node. -/
theorem not_isEndDepot_and_ne_next_iff (h : IsStandardVRPRouting N x) (i : Node R K) :
    (¬ i.isEndDepot ∧ i ≠ x.next i) ↔
      (i.isStartDepot = true ∨ (i.isRequest = true ∧ x.active i)) := by
  cases i with
  | pickup _ | dropoff _ =>
    simp only [Node.isEndDepot_pickup, Node.isEndDepot_dropoff, Bool.false_eq_true,
      not_false_eq_true, true_and, Node.isStartDepot_pickup, Node.isStartDepot_dropoff,
      Node.isRequest_pickup, Node.isRequest_dropoff, false_or]
    exact ⟨fun hne ↦ ((h.2.2.1 _ rfl).1).mpr hne.symm, fun ha ↦ (((h.2.2.1 _ rfl).1).mp ha).symm⟩
  | startDepot k => simp [Ne.symm (h.2.1 k).1]
  | endDepot _ => simp
end IsStandardVRPRouting

/-- Full CP feasibility of a successor assignment `x` on `N`, combining `IsCoreModelFeasible` with
the standard VRP routing invariants `IsStandardVRPRouting`. -/
@[expose] def IsCPFeasible [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : Prop :=
  IsCoreModelFeasible N x ∧ IsStandardVRPRouting N x

lemma isCPFeasible_def [Add τ] [Sub τ] [LE τ] (N : VRPNetwork R K τ) (x : CPAssignment R K τ) :
    IsCPFeasible N x = (IsCoreModelFeasible N x ∧ IsStandardVRPRouting N x) := rfl

@[grind =] lemma isCPFeasible_iff [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (x : CPAssignment R K τ) :
    IsCPFeasible N x ↔ IsCoreModelFeasible N x ∧ IsStandardVRPRouting N x := Iff.rfl

/-- Under `IsCPFeasible`, pickup and dropoff nodes of any request `r` have equal `active` flags. -/
theorem IsCPFeasible.active_pickup_eq_dropoff [Add τ] [Sub τ] [LE τ]
    {N : VRPNetwork R K τ} {x : CPAssignment R K τ} (h : IsCPFeasible N x) (r : R) :
    x.active (.pickup r) = x.active (.dropoff r) := by
  rw [Bool.eq_iff_iff, (h.2.2.2.1 _ rfl).2, (h.2.2.2.1 _ rfl).2, h.1.2.2.2.2.1 r]

/-- When every active transition along an `n`-step `next`-chain (`1 ≤ n`) incurs strictly positive
combined service-plus-travel duration, `x.time` strictly increases along the chain, so
`x.time (.pickup r) ≤ x.time (.dropoff r)` rules out `.dropoff r` preceding `.pickup r`. -/
theorem precedes_of_pos_step [AddCommMonoid τ] [Sub τ] [LinearOrder τ] [IsOrderedCancelAddMonoid τ]
    {N : VRPNetwork R K τ} {x : CPAssignment R K τ} (hCore : IsCoreModelFeasible N x)
    (hPos : ∀ i : Node R K, ¬ i.isEndDepot → i ≠ x.next i →
      0 < N.serviceTime i + N.travelTime i (x.next i)) {r : R} {n : ℕ} (hn : 1 ≤ n)
    (hAct : ∀ j < n, ¬ ((x.next^[j]) (.dropoff r)).isEndDepot ∧
      (x.next^[j]) (.dropoff r) ≠ x.next ((x.next^[j]) (.dropoff r))) :
    (x.next^[n]) (.dropoff r) ≠ .pickup r := by
  have hlt : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      x.time (.dropoff r) < x.time ((x.next^[m]) (.dropoff r)) := by
    intro m hm hmn; induction m with
    | zero => omega
    | succ m ih =>
      let u := (x.next^[m]) (.dropoff r)
      have hst := hAct m (by omega)
      rw [Function.iterate_succ_apply']
      have hstrict : x.time u < x.time (x.next u) := by
        have h1 := add_lt_add_right (hPos u hst.1 hst.2) (x.time u)
        rw [add_zero, ← add_assoc] at h1; exact h1.trans_le (hCore.1 u hst.1 hst.2)
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · simpa [u] using hstrict
      · exact (ih hmpos (by omega)).trans hstrict
  exact fun heq ↦ not_lt_of_ge (hCore.2.2.2.2.2.1 r) (heq ▸ hlt n hn le_rfl)
end FeasibilityPredicates

/-! ### Fleet-wide CP total duration objective -/

section CPTotalDuration
variable {R K τ : Type*} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K] [AddCommMonoid τ]

/-- Total active service-plus-travel duration across all non-end-depot non-self-loop `next` arcs of
a CP assignment `x`. -/
@[expose] def cpTotalDuration (N : VRPNetwork R K τ) (x : CPAssignment R K τ) : τ :=
  ∑ i : Node R K,
    if ¬ i.isEndDepot ∧ i ≠ x.next i then N.serviceTime i + N.travelTime i (x.next i) else 0

lemma cpTotalDuration_def (N : VRPNetwork R K τ) (x : CPAssignment R K τ) :
    cpTotalDuration N x = ∑ i : Node R K,
      if ¬ i.isEndDepot ∧ i ≠ x.next i then N.serviceTime i + N.travelTime i (x.next i) else 0 :=
  rfl

/-- Under `IsWellPosedNetwork N`, `cpTotalDuration N x` is nonnegative for every assignment `x`. -/
theorem cpTotalDuration_nonneg [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (hN : IsWellPosedNetwork N) (x : CPAssignment R K τ) :
    0 ≤ cpTotalDuration N x := by
  rw [cpTotalDuration_def]; refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs
  · exact add_nonneg (hN.1 i) (hN.2.1 i (x.next i))
  · exact le_rfl
end CPTotalDuration

/-! ### Canonical conversions between `RoutePlan` and `CPAssignment` -/

section Conversions

private lemma map_range_succ_cons {α : Type*} (g : ℕ → α) :
    ∀ L : ℕ, (List.range (L + 1)).map g = g 0 :: (List.range L).map (fun j ↦ g (j + 1))
  | 0 => rfl
  | L + 1 => by
    rw [List.range_succ, List.map_append, map_range_succ_cons g L, List.range_succ,
      List.map_append]; rfl

private lemma isChain_map_range {α : Type*} (rel : α → α → Prop) (g : ℕ → α) :
    ∀ L : ℕ, ((List.range (L + 1)).map g).IsChain rel ↔ ∀ j < L, rel (g j) (g (j + 1))
  | 0 => by simp
  | L + 1 => by
    rw [map_range_succ_cons g (L + 1), map_range_succ_cons (fun j ↦ g (j + 1)) L,
      List.isChain_cons_cons, ← map_range_succ_cons (fun j ↦ g (j + 1)) L,
      isChain_map_range rel (fun j ↦ g (j + 1)) L]
    refine ⟨fun ⟨h0, hs⟩ j hj ↦ ?_, fun h ↦ ⟨h 0 (by omega), fun j hj ↦ h (j + 1) (by omega)⟩⟩
    rcases j with _ | j
    · exact h0
    · exact hs j (by omega)

/-- Follow `next` from `u` for at most `fuel` transitions, halting upon reaching `target`. -/
@[expose] def traceNextChain {V : Type*} [DecidableEq V] (next : V → V) (target : V) :
    ℕ → V → List V
  | 0, u => [u]
  | fuel + 1, u => if u = target then [u] else u :: traceNextChain next target fuel (next u)

@[simp, grind =] lemma traceNextChain_zero {V : Type*} [DecidableEq V]
    (next : V → V) (target u : V) : traceNextChain next target 0 u = [u] := rfl

@[simp, grind =] lemma traceNextChain_succ {V : Type*} [DecidableEq V]
    (next : V → V) (target : V) (fuel : ℕ) (u : V) : traceNextChain next target (fuel + 1) u =
      if u = target then [u] else u :: traceNextChain next target fuel (next u) := rfl

private lemma traceNextChain_eq_map_range {V : Type*} [DecidableEq V] {next : V → V}
    {target u : V} {L fuel : ℕ} (hL : (next^[L]) u = target)
    (hfirst : ∀ j < L, (next^[j]) u ≠ target) (hfuel : L ≤ fuel) :
    traceNextChain next target fuel u = (List.range (L + 1)).map (fun j ↦ (next^[j]) u) := by
  induction L generalizing fuel u with
  | zero => simp only [Function.iterate_zero, id_eq] at hL; cases fuel <;> simp [hL]
  | succ L ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have hu : u ≠ target := by simpa using hfirst 0 (Nat.zero_lt_succ L)
      have hL' : (next^[L]) (next u) = target := by rwa [← Function.iterate_succ_apply]
      have hfirst' : ∀ j < L, (next^[j]) (next u) ≠ target := fun j hj ↦ by
        rw [← Function.iterate_succ_apply]; exact hfirst (j + 1) (Nat.succ_lt_succ hj)
      simp only [traceNextChain_succ, hu, ↓reduceIte, ih hL' hfirst' (Nat.le_of_succ_le_succ hfuel),
        map_range_succ_cons (fun j ↦ (next^[j]) u) (L + 1), Function.iterate_zero, id_eq,
        Function.iterate_succ_apply]

/-- Extract a `RoutePlan` from a `CPAssignment` by tracing each vehicle `k`'s successor chain from
`startDepot k` until `endDepot k` (bounded by `|Node R K|`), preserving `time` and `load`. -/
@[expose] def toRoutePlan {R K τ : Type*} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    (x : CPAssignment R K τ) : RoutePlan R K τ where
  routes k := traceNextChain x.next (.endDepot k) (Fintype.card (Node R K)) (.startDepot k)
  time := x.time
  load := x.load

lemma toRoutePlan_def {R K τ : Type*} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    (x : CPAssignment R K τ) : toRoutePlan x =
      { routes := fun k ↦
          traceNextChain x.next (.endDepot k) (Fintype.card (Node R K)) (.startDepot k)
        time := x.time, load := x.load } := rfl

@[simp, grind =] lemma toRoutePlan_routes {R K τ : Type*} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (x : CPAssignment R K τ) (k : K) : (toRoutePlan x).routes k =
      traceNextChain x.next (.endDepot k) (Fintype.card (Node R K)) (.startDepot k) := rfl

@[simp, grind =] lemma toRoutePlan_time {R K τ : Type*} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (x : CPAssignment R K τ) : (toRoutePlan x).time = x.time := rfl

@[simp, grind =] lemma toRoutePlan_load {R K τ : Type*} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] (x : CPAssignment R K τ) : (toRoutePlan x).load = x.load := rfl

/-- Immediate successor of `u` along a vertex list `P`, returning `u` if `u` is absent or appears
only at the end of `P`. -/
@[expose] def nextInRoute {V : Type*} [DecidableEq V] : List V → V → V
  | [], u | [_], u => u
  | a :: b :: rest, u => if u = a then b else nextInRoute (b :: rest) u

@[simp, grind =] lemma nextInRoute_nil {V : Type*} [DecidableEq V] (u : V) :
    nextInRoute [] u = u := rfl

@[simp, grind =] lemma nextInRoute_singleton {V : Type*} [DecidableEq V] (a u : V) :
    nextInRoute [a] u = u := rfl

@[simp, grind =] lemma nextInRoute_cons_cons {V : Type*} [DecidableEq V]
    (a b : V) (rest : List V) (u : V) :
    nextInRoute (a :: b :: rest) u = if u = a then b else nextInRoute (b :: rest) u := rfl

private lemma nextInRoute_getElem {V : Type*} [DecidableEq V] {P : List V} (hnd : P.Nodup)
    {j : ℕ} (hj : j + 1 < P.length) : nextInRoute P P[j] = P[j + 1] := by
  induction P generalizing j with
  | nil => simp at hj
  | cons a tail ih =>
    cases tail with
    | nil => simp at hj
    | cons b rest =>
      rw [List.nodup_cons] at hnd
      cases j with
      | zero => simp
      | succ j =>
        have hj' : j + 1 < (b :: rest).length := Nat.lt_of_succ_lt_succ hj
        have hne : (a :: b :: rest)[j + 1] ≠ a := fun heq ↦
          hnd.1 (heq ▸ List.getElem_mem (by omega : j < (b :: rest).length))
        simp only [nextInRoute_cons_cons, hne, ↓reduceIte]
        exact ih hnd.2 hj'

/-- Vehicle index serving `v` in `plan` (`some k` if `v ∈ plan.routes k` for some `k`, else
`none`). -/
@[expose] noncomputable def assignedVehicle {R K τ : Type*} (plan : RoutePlan R K τ)
    (v : Node R K) : Option K := by
  classical exact if h : ∃ k : K, v ∈ plan.routes k then some h.choose else none

lemma assignedVehicle_eq_none_iff {R K τ : Type*} {plan : RoutePlan R K τ} {v : Node R K} :
    assignedVehicle plan v = none ↔ ∀ k : K, v ∉ plan.routes k := by
  classical simp [assignedVehicle]

lemma assignedVehicle_isSome_iff {R K τ : Type*} {plan : RoutePlan R K τ} {v : Node R K} :
    (assignedVehicle plan v).isSome = true ↔ ∃ k : K, v ∈ plan.routes k := by
  classical by_cases h : ∃ k : K, v ∈ plan.routes k <;> simp [assignedVehicle, h]

lemma assignedVehicle_eq_some_of_mem {R K τ : Type*} [DecidableEq R] [DecidableEq K]
    [Add τ] [Sub τ] [LE τ] {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}
    (hfeas : IsPathFeasible N plan) {v : Node R K} {k : K} (hv : v ∈ plan.routes k) :
    assignedVehicle plan v = some k := by
  classical
  have hex : ∃ k' : K, v ∈ plan.routes k' := ⟨k, hv⟩
  simp only [assignedVehicle, hex, ↓reduceDIte, Option.some.injEq]
  exact hfeas.eq_of_mem_routes hex.choose_spec hv

lemma assignedVehicle_eq_some_iff {R K τ : Type*} [DecidableEq R] [DecidableEq K]
    [Add τ] [Sub τ] [LE τ] {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}
    (hfeas : IsPathFeasible N plan) {v : Node R K} {k : K} :
    assignedVehicle plan v = some k ↔ v ∈ plan.routes k := by
  refine ⟨fun h ↦ ?_, assignedVehicle_eq_some_of_mem hfeas⟩
  classical
  by_cases hex : ∃ k' : K, v ∈ plan.routes k'
  · simp only [assignedVehicle, hex, ↓reduceDIte, Option.some.injEq] at h
    exact h ▸ hex.choose_spec
  · simp [assignedVehicle, hex] at h

/-- Convert a `RoutePlan` directly into a `CPAssignment`, retaining `plan.time` and `plan.load`
unchanged on all nodes. -/
@[expose] noncomputable def toCPAssignment {R K τ : Type*} [DecidableEq R] [DecidableEq K]
    (plan : RoutePlan R K τ) : CPAssignment R K τ where
  next
    | .startDepot k => nextInRoute (plan.routes k) (.startDepot k)
    | .endDepot k => .endDepot k
    | v => match assignedVehicle plan v with | some k => nextInRoute (plan.routes k) v | none => v
  active | .startDepot _ => true | .endDepot _ => false | v => (assignedVehicle plan v).isSome
  vehicle | .startDepot k => some k | .endDepot _ => none | v => assignedVehicle plan v
  time := plan.time
  load := plan.load

/-- Canonical network-aware conversion from `RoutePlan` to `CPAssignment` agreeing with
`toCPAssignment plan` on `next`, `active`, `vehicle`, and all visited/depot `time` and `load`
values, while clamping unvisited pickup times to `N.winStart`, unvisited dropoff times to
`N.winEnd`, and unvisited request loads to `0`. -/
@[expose] noncomputable def toCPAssignmentCanonical {R K τ : Type*} [DecidableEq R] [DecidableEq K]
    (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) : CPAssignment R K τ :=
  { toCPAssignment plan with
    time := fun v ↦ match v with
      | .pickup r =>
        if (assignedVehicle plan (.pickup r)).isSome then plan.time (.pickup r)
        else N.winStart (.pickup r)
      | .dropoff r =>
        if (assignedVehicle plan (.dropoff r)).isSome then plan.time (.dropoff r)
        else N.winEnd (.dropoff r)
      | v => plan.time v
    load := fun v ↦
      if v.isRequest then if (assignedVehicle plan v).isSome then plan.load v else 0
      else plan.load v }

section ToCPAssignmentSimp
variable {R K τ : Type*} [DecidableEq R] [DecidableEq K]
  (N : VRPNetwork R K τ) (plan : RoutePlan R K τ)
@[simp, grind =] lemma toCPAssignment_time : (toCPAssignment plan).time = plan.time := rfl

@[simp, grind =] lemma toCPAssignment_load : (toCPAssignment plan).load = plan.load := rfl

@[simp, grind =] lemma toCPAssignment_next_endDepot (k : K) :
    (toCPAssignment plan).next (.endDepot k) = .endDepot k := rfl

@[simp, grind =] lemma toCPAssignment_active_endDepot (k : K) :
    (toCPAssignment plan).active (.endDepot k) = false := rfl

@[simp, grind =] lemma toCPAssignment_vehicle_endDepot (k : K) :
    (toCPAssignment plan).vehicle (.endDepot k) = none := rfl

@[simp, grind =] lemma toCPAssignment_next_startDepot (k : K) :
    (toCPAssignment plan).next (.startDepot k) = nextInRoute (plan.routes k) (.startDepot k) := rfl

@[simp, grind =] lemma toCPAssignment_active_startDepot (k : K) :
    (toCPAssignment plan).active (.startDepot k) = true := rfl

@[simp, grind =] lemma toCPAssignment_vehicle_startDepot (k : K) :
    (toCPAssignment plan).vehicle (.startDepot k) = some k := rfl

@[simp, grind =] lemma toCPAssignmentCanonical_next :
    (toCPAssignmentCanonical N plan).next = (toCPAssignment plan).next := rfl

@[simp, grind =] lemma toCPAssignmentCanonical_active :
    (toCPAssignmentCanonical N plan).active = (toCPAssignment plan).active := rfl

@[simp, grind =] lemma toCPAssignmentCanonical_vehicle :
    (toCPAssignmentCanonical N plan).vehicle = (toCPAssignment plan).vehicle := rfl
end ToCPAssignmentSimp

private lemma toCPAssignment_of_isRequest {R K τ : Type*} [DecidableEq R] [DecidableEq K]
    (plan : RoutePlan R K τ) {v : Node R K} (hv : v.isRequest = true) :
    (toCPAssignment plan).vehicle v = assignedVehicle plan v ∧
      (toCPAssignment plan).active v = (assignedVehicle plan v).isSome ∧
      (toCPAssignment plan).next v = match assignedVehicle plan v with
        | some k => nextInRoute (plan.routes k) v | none => v := by
  obtain ⟨r, rfl⟩ | ⟨r, rfl⟩ := (Node.isRequest_eq_true_iff v).mp hv <;> exact ⟨rfl, rfl, rfl⟩

/-- When a path-feasible plan serves every request `r : R`, `toCPAssignmentCanonical N plan`
coincides identically with `toCPAssignment plan`. -/
theorem toCPAssignmentCanonical_eq_toCPAssignment_of_all_served
    {R K τ : Type*} [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (hfeas : IsPathFeasible N plan)
    (hall : ∀ r : R, ∃ k : K, Node.pickup r ∈ plan.routes k) :
    toCPAssignmentCanonical N plan = toCPAssignment plan := by
  have hdrop : ∀ r : R, ∃ k : K, Node.dropoff r ∈ plan.routes k := fun r ↦
    let ⟨k, hk⟩ := hall r; ⟨k, (hfeas.pickup_mem_iff_dropoff_mem r k).mp hk⟩
  ext v <;> cases v <;> simp [toCPAssignmentCanonical, assignedVehicle_isSome_iff, hall, hdrop]
end Conversions

/-! ### Direction 1: `IsCPFeasible` implies `IsPathFeasible` of `toRoutePlan` -/

section CPToPath

private lemma pathArcSum_append_singleton {V τ : Type*} [AddCommMonoid τ] (w : V → V → τ) :
    ∀ {P : List V} {a b : V}, P.getLast? = some a →
      pathArcSum w (P ++ [b]) = pathArcSum w P + w a b
  | [], _, _, ha => by simp at ha
  | [u], a, b, ha => by
    simp only [List.getLast?_singleton, Option.some.injEq] at ha; subst ha; simp [add_comm]
  | u :: v :: rest, a, b, ha => by
    rw [List.getLast?_cons_cons] at ha
    change w u v + pathArcSum w ((v :: rest) ++ [b]) = _
    rw [pathArcSum_append_singleton w ha, pathArcSum_cons_cons, add_assoc]

private lemma routeDuration_map_range {R K τ : Type*} [AddCommMonoid τ] (N : VRPNetwork R K τ)
    (f : ℕ → Node R K) : ∀ L : ℕ, routeDuration N ((List.range (L + 1)).map f) =
      ∑ j ∈ Finset.range L, (N.serviceTime (f j) + N.travelTime (f j) (f (j + 1)))
  | 0 => by simp [routeDuration_def]
  | L + 1 => by
    have hlast : ((List.range (L + 1)).map f).getLast? = some (f L) := by
      rw [List.getLast?_map, List.getLast?_range]; simp
    rw [List.range_succ, List.map_append, List.map_singleton, routeDuration_def,
      pathArcSum_append_singleton _ hlast, ← routeDuration_def, routeDuration_map_range N f L,
      Finset.sum_range_succ]

namespace IsStandardVRPRouting

section GeneralIterate
variable {R K τ : Type*} {N : VRPNetwork R K τ} {x : CPAssignment R K τ}

private lemma iterate_from_start_dichotomy (hStd : IsStandardVRPRouting N x) (k : K) :
    ∀ m : ℕ, 1 ≤ m →
      (((x.next^[m]) (.startDepot k)).isRequest = true ∧
        x.vehicle ((x.next^[m]) (.startDepot k)) = some k) ∨
        (x.next^[m]) (.startDepot k) = .endDepot k
  | 0, hm => by omega
  | 1, _ => hStd.2.2.2.2.2.1 _ k (Or.inl rfl)
  | m + 2, _ => by
    rcases hStd.iterate_from_start_dichotomy k (m + 1) (by omega) with hreq | hend
    · rw [Function.iterate_succ_apply']; exact hStd.2.2.2.2.2.1 _ k (Or.inr hreq)
    · rw [Function.iterate_succ_apply', hend, (hStd.1 k).1]; exact Or.inr rfl

private lemma iterate_from_req_dichotomy (hStd : IsStandardVRPRouting N x) {w : Node R K} {k : K}
    (hw : w.isRequest = true ∧ x.vehicle w = some k) :
    ∀ m : ℕ, (((x.next^[m]) w).isRequest = true ∧ x.vehicle ((x.next^[m]) w) = some k) ∨
      (x.next^[m]) w = .endDepot k
  | 0 => Or.inl hw
  | m + 1 => by
    rcases hStd.iterate_from_req_dichotomy hw m with hreq | hend
    · rw [Function.iterate_succ_apply']; exact hStd.2.2.2.2.2.1 _ k (Or.inr hreq)
    · rw [Function.iterate_succ_apply', hend, (hStd.1 k).1]; exact Or.inr rfl

private lemma route_prefix_inj_and_step (hStd : IsStandardVRPRouting N x) {k : K} {L : ℕ}
    (hL_eq : (x.next^[L]) (.startDepot k) = .endDepot k)
    (hL_min : ∀ j < L, (x.next^[j]) (.startDepot k) ≠ .endDepot k) :
    (∀ a ≤ L, ∀ b ≤ L, (x.next^[a]) (.startDepot k) = (x.next^[b]) (.startDepot k) → a = b) ∧
      ∀ j < L, ¬ ((x.next^[j]) (.startDepot k)).isEndDepot ∧
        (x.next^[j]) (.startDepot k) ≠ x.next ((x.next^[j]) (.startDepot k)) := by
  refine ⟨fun a ha b hb hab ↦ ?_, fun j hj ↦ ?_⟩
  · wlog hle : a ≤ b generalizing a b
    · exact (this b hb a ha hab.symm (by omega)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · rcases Nat.eq_zero_or_pos a with rfl | hapos
      · rw [Function.iterate_zero, id_eq] at hab
        rcases eq_or_lt_of_le hb with rfl | hbL
        · rw [hL_eq] at hab; simp at hab
        · rcases hStd.iterate_from_start_dichotomy k b (by omega) with ⟨hreq, _⟩ | hend
          · rw [← hab] at hreq; simp at hreq
          · exact absurd hend (hL_min b hbL)
      · rcases eq_or_lt_of_le hb with rfl | hbL
        · rw [hL_eq] at hab; exact absurd hab (hL_min a (by omega))
        · rcases hStd.iterate_from_start_dichotomy k a hapos with ⟨hreq, hveh⟩ | hend
          · have hact := ((hStd.2.2.1 _ hreq).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)
            have hiter : (x.next^[b - a]) ((x.next^[a]) (.startDepot k)) =
                (x.next^[a]) (.startDepot k) := by
              rw [← Function.iterate_add_apply, show b - a + a = b by omega, hab]
            exact absurd hiter (hStd.2.2.2.2.2.2.1 _ hreq hact (b - a) (by omega))
          · exact absurd hend (hL_min a (by omega))
  · rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · exact ⟨by simp, Ne.symm (hStd.2.1 k).1⟩
    · rcases hStd.iterate_from_start_dichotomy k j hjpos with ⟨hreq, hveh⟩ | hend
      · have hact := ((hStd.2.2.1 _ hreq).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)
        have hnotend : ¬ ((x.next^[j]) (.startDepot k)).isEndDepot := by
          obtain ⟨r, hr⟩ | ⟨r, hr⟩ := (Node.isRequest_eq_true_iff _).mp hreq <;> simp [hr]
        exact ⟨hnotend, (((hStd.2.2.1 _ hreq).1).mp hact).symm⟩
      · exact absurd hend (hL_min j hj)
end GeneralIterate

section FintypeIterate
variable {R K τ : Type*} [Fintype R] [Fintype K] {N : VRPNetwork R K τ} {x : CPAssignment R K τ}

/-- Under `IsStandardVRPRouting` on a finite network, each vehicle's `next`-chain from
`startDepot k` reaches `endDepot k` for the first time at a unique step `1 ≤ L < |Node R K|`. -/
theorem exists_first_endDepot (hStd : IsStandardVRPRouting N x) (k : K) :
    ∃ L : ℕ, 1 ≤ L ∧ L < Fintype.card (Node R K) ∧
      (x.next^[L]) (.startDepot k) = .endDepot k ∧
      ∀ j < L, (x.next^[j]) (.startDepot k) ≠ .endDepot k := by
  classical
  have hex : ∃ M : ℕ, (x.next^[M]) (.startDepot k) = .endDepot k := by
    by_contra hno; push Not at hno
    let f : Fin (Fintype.card (Node R K) + 1) → Node R K :=
      fun j ↦ (x.next^[j.1 + 1]) (.startDepot k)
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    wlog hlt : a.1 < b.1 generalizing a b
    · exact this b a hab.symm heq.symm (by omega)
    rcases hStd.iterate_from_start_dichotomy k (a.1 + 1) (by omega) with ⟨hreq, hveh⟩ | hend
    · have hact := ((hStd.2.2.1 _ hreq).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)
      have hiter : (x.next^[b.1 - a.1]) (f a) = f a := by
        dsimp only [f] at heq ⊢
        rw [← Function.iterate_add_apply, show b.1 - a.1 + (a.1 + 1) = b.1 + 1 by omega, heq]
      exact hStd.2.2.2.2.2.2.1 _ hreq hact (b.1 - a.1) (by omega) hiter
    · exact hno (a.1 + 1) hend
  let L := Nat.find hex
  have hL_eq : (x.next^[L]) (.startDepot k) = .endDepot k := Nat.find_spec hex
  have hL_min : ∀ j < L, (x.next^[j]) (.startDepot k) ≠ .endDepot k :=
    fun j hj ↦ Nat.find_min hex hj
  have hL_pos : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h0 | hp
    · simp [h0] at hL_eq
    · exact hp
  have hinj_le := (hStd.route_prefix_inj_and_step hL_eq hL_min).1
  have hcard := Fintype.card_le_of_injective
    (fun j : Fin (L + 1) ↦ (x.next^[j.1]) (.startDepot k))
    fun a b hab ↦ Fin.ext (hinj_le a.1 (Nat.lt_succ_iff.mp a.2) b.1 (Nat.lt_succ_iff.mp b.2) hab)
  rw [Fintype.card_fin] at hcard
  exact ⟨L, hL_pos, by omega, hL_eq, hL_min⟩
end FintypeIterate

section DecidableFintype
variable {R K τ : Type*} [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
  {N : VRPNetwork R K τ} {x : CPAssignment R K τ}

private lemma toRoutePlan_routes_eq_map_range {k : K} {L : ℕ}
    (hL_lt : L < Fintype.card (Node R K)) (hL_eq : (x.next^[L]) (.startDepot k) = .endDepot k)
    (hL_min : ∀ j < L, (x.next^[j]) (.startDepot k) ≠ .endDepot k) :
    (toRoutePlan x).routes k = (List.range (L + 1)).map (fun j ↦ (x.next^[j]) (.startDepot k)) :=
  traceNextChain_eq_map_range hL_eq hL_min (Nat.le_of_lt hL_lt)

private lemma mem_toRoutePlan_routes_cases (hStd : IsStandardVRPRouting N x) {u : Node R K}
    {k : K} (hu : u ∈ (toRoutePlan x).routes k) :
    u = .startDepot k ∨ u = .endDepot k ∨ (u.isRequest = true ∧ x.vehicle u = some k) := by
  obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
  rw [toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min, List.mem_map] at hu
  obtain ⟨j, hj, rfl⟩ := hu; rw [List.mem_range] at hj
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjL
    · exact Or.inr (Or.inl hL_eq)
    · exact (hStd.iterate_from_start_dichotomy k j hjpos).elim (Or.inr ∘ Or.inr)
        fun he ↦ absurd he (hL_min j hjL)

private def activeOutFinset (x : CPAssignment R K τ) : Finset (Node R K) :=
  Finset.univ.filter fun i ↦ i.isStartDepot || (i.isRequest && x.active i)

/-- Under `IsStandardVRPRouting`, a request node `v` belongs to `(toRoutePlan x).routes k` iff
`x.vehicle v = some k`. -/
theorem mem_toRoutePlan_routes_iff (hStd : IsStandardVRPRouting N x) {v : Node R K}
    (hv : v.isRequest = true) (k : K) : v ∈ (toRoutePlan x).routes k ↔ x.vehicle v = some k := by
  have hm_out : ∀ {i : Node R K},
      i ∈ activeOutFinset x ↔ i.isStartDepot = true ∨ (i.isRequest = true ∧ x.active i = true) := by
    intro i; simp [activeOutFinset, Bool.or_eq_true, Bool.and_eq_true]
  refine ⟨fun hm ↦ ?_, fun hveh ↦ ?_⟩
  · rcases hStd.mem_toRoutePlan_routes_cases hm with rfl | rfl | ⟨_, hv'⟩
    · simp at hv
    · simp at hv
    · exact hv'
  · let inSet : Finset (Node R K) :=
      Finset.univ.filter fun j ↦ j.isEndDepot || (j.isRequest && x.active j)
    have himg : (activeOutFinset x).image x.next = inSet := by
      have hsub : (activeOutFinset x).image x.next ⊆ inSet := fun j hj ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
        simp only [inSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
          Bool.and_eq_true]
        rcases hm_out.mp hi with hs | ⟨hr, ha⟩
        · obtain ⟨k₀, rfl⟩ := (Node.isStartDepot_eq_true_iff i).mp hs
          rcases hStd.2.2.2.2.2.1 _ k₀ (Or.inl rfl) with ⟨hr', hv'⟩ | he'
          · exact Or.inr ⟨hr', ((hStd.2.2.1 _ hr').2).mpr (Option.isSome_iff_exists.mpr ⟨k₀, hv'⟩)⟩
          · exact Or.inl (by simp [he'])
        · obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (((hStd.2.2.1 _ hr).2).mp ha)
          rcases hStd.2.2.2.2.2.1 _ k₀ (Or.inr ⟨hr, hk₀⟩) with ⟨hr', hv'⟩ | he'
          · exact Or.inr ⟨hr', ((hStd.2.2.1 _ hr').2).mpr (Option.isSome_iff_exists.mpr ⟨k₀, hv'⟩)⟩
          · exact Or.inl (by simp [he'])
      have hinj : Set.InjOn x.next (activeOutFinset x : Set (Node R K)) := fun a ha b hb hab ↦
        hStd.2.2.2.2.1 (hm_out.mp ha) (hm_out.mp hb) hab
      let reqS := Finset.univ.filter fun u : Node R K ↦ u.isRequest && x.active u
      let stS := Finset.univ.image (Node.startDepot (R := R) (K := K))
      let enS := Finset.univ.image (Node.endDepot (R := R) (K := K))
      have ho : activeOutFinset x = stS ∪ reqS := by
        ext u; cases u <;> simp [activeOutFinset, stS, reqS]
      have hi : inSet = enS ∪ reqS := by ext u; cases u <;> simp [inSet, enS, reqS]
      have hdo : Disjoint stS reqS := Finset.disjoint_left.mpr fun u hu ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu; simp [reqS]
      have hdi : Disjoint enS reqS := Finset.disjoint_left.mpr fun u hu ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hu; simp [reqS]
      have hcs : stS.card = Fintype.card K :=
        Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl
      have hce : enS.card = Fintype.card K :=
        Finset.card_image_of_injective _ fun _ _ h ↦ by cases h; rfl
      have hcard : (activeOutFinset x).card = inSet.card := by
        rw [ho, hi, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi, hcs, hce]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hcard])
    have step_back : ∀ u : Node R K, u.isRequest = true → x.active u = true →
        (∃ k₀ : K, x.next (.startDepot k₀) = u) ∨
          ∃ w : Node R K, w.isRequest = true ∧ x.active w = true ∧ x.next w = u := fun u hu ha ↦ by
      have hm : u ∈ (activeOutFinset x).image x.next := by rw [himg]; simp [inSet, hu, ha]
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hm
      rcases hm_out.mp hw with hs | ⟨hwr, hwa⟩
      · obtain ⟨k₀, rfl⟩ := (Node.isStartDepot_eq_true_iff w).mp hs; exact Or.inl ⟨k₀, rfl⟩
      · exact Or.inr ⟨w, hwr, hwa, rfl⟩
    have chain_back : ∀ m : ℕ, ∀ u : Node R K, u.isRequest = true → x.active u = true →
        (∃ (k₀ : K) (t : ℕ), 1 ≤ t ∧ (x.next^[t]) (.startDepot k₀) = u) ∨
          ∃ w : Node R K, w.isRequest = true ∧ x.active w = true ∧ (x.next^[m + 1]) w = u := by
      intro m; induction m with
      | zero =>
        exact fun u hu ha ↦ (step_back u hu ha).imp (fun ⟨k₀, hk₀⟩ ↦ ⟨k₀, 1, le_rfl, hk₀⟩) id
      | succ m ih =>
        intro u hu ha; rcases ih u hu ha with hf | ⟨w, hwr, hwa, hwu⟩
        · exact Or.inl hf
        · rcases step_back w hwr hwa with ⟨k₀, hk₀⟩ | ⟨z, hzr, hza, hzw⟩
          · exact Or.inl ⟨k₀, m + 2, by omega, by rw [Function.iterate_succ_apply, hk₀, hwu]⟩
          · exact Or.inr ⟨z, hzr, hza, by rw [Function.iterate_succ_apply, hzw, hwu]⟩
    have hact := ((hStd.2.2.1 _ hv).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)
    obtain ⟨k', t, ht1, ht_eq⟩ : ∃ (k₀ : K) (t : ℕ), 1 ≤ t ∧ (x.next^[t]) (.startDepot k₀) = v := by
      rcases chain_back (Fintype.card (Node R K)) v hv hact with hf | ⟨w, hwr, hwa, hwu⟩
      · exact hf
      · exfalso
        obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.mp (((hStd.2.2.1 _ hwr).2).mp hwa)
        let g : Fin (Fintype.card (Node R K) + 1) → Node R K := fun j ↦ (x.next^[j.1]) w
        obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm heq.symm (by omega)
        rcases hStd.iterate_from_req_dichotomy ⟨hwr, hk₀⟩ a.1 with ⟨har, hav⟩ | hae
        · have haa := ((hStd.2.2.1 _ har).2).mpr (Option.isSome_iff_exists.mpr ⟨k₀, hav⟩)
          have hiter : (x.next^[b.1 - a.1]) (g a) = g a := by
            dsimp only [g] at heq ⊢
            rw [← Function.iterate_add_apply, show b.1 - a.1 + a.1 = b.1 by omega, heq]
          exact hStd.2.2.2.2.2.2.1 _ har haa (b.1 - a.1) (by omega) hiter
        · have hve : (x.next^[Fintype.card (Node R K) + 1]) w = .endDepot k₀ := by
            rw [show Fintype.card (Node R K) + 1 =
              (Fintype.card (Node R K) + 1 - a.1) + a.1 by omega,
              Function.iterate_add_apply, hae, hStd.iterate_next_endDepot]
          rw [hwu] at hve; rw [hve] at hv; simp at hv
    have hk' : k' = k := by
      rcases hStd.iterate_from_start_dichotomy k' t ht1 with ⟨_, hveh'⟩ | hend
      · rw [ht_eq, hveh, Option.some.injEq] at hveh'; exact hveh'.symm
      · rw [ht_eq] at hend; rw [hend] at hv; simp at hv
    subst k'
    obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
    have htL : t < L := by
      by_contra hge
      have hve : (x.next^[t]) (.startDepot k) = .endDepot k := by
        rw [show t = (t - L) + L by omega, Function.iterate_add_apply, hL_eq,
          hStd.iterate_next_endDepot]
      rw [ht_eq] at hve; rw [hve] at hv; simp at hv
    rw [toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min]
    exact List.mem_map.mpr ⟨t, List.mem_range.mpr (by omega), ht_eq⟩

/-- Under `IsStandardVRPRouting`, a request node `v` belongs to some extracted vehicle route iff
`x.active v = true`. -/
theorem exists_mem_toRoutePlan_routes_iff (hStd : IsStandardVRPRouting N x) {v : Node R K}
    (hv : v.isRequest = true) : (∃ k : K, v ∈ (toRoutePlan x).routes k) ↔ x.active v = true := by
  simp_rw [hStd.mem_toRoutePlan_routes_iff hv, (hStd.2.2.1 _ hv).2, Option.isSome_iff_exists]

/-- Under `IsStandardVRPRouting`, each extracted route `(toRoutePlan x).routes k` is a simple
directed path in `N.graph` from `startDepot k` to `endDepot k`. -/
theorem isSimplePath_toRoutePlan_routes (hStd : IsStandardVRPRouting N x) (k : K) :
    IsSimplePath N.graph (.startDepot k) (.endDepot k) ((toRoutePlan x).routes k) := by
  obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
  obtain ⟨hinj_le, hstep⟩ := hStd.route_prefix_inj_and_step hL_eq hL_min
  rw [toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min, isSimplePath_iff]
  have hinj_on : ∀ a ∈ List.range (L + 1), ∀ b ∈ List.range (L + 1),
      (x.next^[a]) (.startDepot k) = (x.next^[b]) (.startDepot k) → a = b :=
    fun a ha b hb hab ↦ hinj_le a (by simp at ha; omega) b (by simp at hb; omega) hab
  refine ⟨by simp, List.Nodup.map_on hinj_on List.nodup_range, ?_, ?_, ?_⟩
  · rw [isChain_map_range]; intro j hj; rw [Function.iterate_succ_apply']
    exact (hStd.2.2.2.1 _ (hstep j hj).1 (hstep j hj).2).1
  · rw [List.head?_map, List.head?_range]; simp
  · rw [List.getLast?_map, List.getLast?_range]; simp [hL_eq]

/-- **Duration equivalence**: under `IsStandardVRPRouting`, the fleet-wide route duration of
`toRoutePlan x` equals the CP active-arc objective `cpTotalDuration N x`. -/
theorem totalRouteDuration_toRoutePlan [AddCommMonoid τ] (hStd : IsStandardVRPRouting N x) :
    totalRouteDuration N (toRoutePlan x) = cpTotalDuration N x := by
  let w : Node R K → τ := fun i ↦ N.serviceTime i + N.travelTime i (x.next i)
  let LOf : K → ℕ := fun k ↦ (hStd.exists_first_endDepot k).choose
  have hLOf : ∀ k : K, 1 ≤ LOf k ∧ LOf k < Fintype.card (Node R K) ∧
      (x.next^[LOf k]) (.startDepot k) = .endDepot k ∧
      ∀ j < LOf k, (x.next^[j]) (.startDepot k) ≠ .endDepot k :=
    fun k ↦ (hStd.exists_first_endDepot k).choose_spec
  let routeOut : K → Finset (Node R K) := fun k ↦
    (Finset.range (LOf k)).image (fun j ↦ (x.next^[j]) (.startDepot k))
  have hdur_k : ∀ k : K, routeDuration N ((toRoutePlan x).routes k) = ∑ i ∈ routeOut k, w i := by
    intro k
    obtain ⟨_, hL_lt, hL_eq, hL_min⟩ := hLOf k
    obtain ⟨hinj_le, _⟩ := hStd.route_prefix_inj_and_step hL_eq hL_min
    rw [toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min, routeDuration_map_range]
    have hinj : Set.InjOn (fun j ↦ (x.next^[j]) (.startDepot k)) (Finset.range (LOf k)) :=
      fun a ha b hb hab ↦ hinj_le a (Nat.le_of_lt (Finset.mem_range.mp ha)) b
        (Nat.le_of_lt (Finset.mem_range.mp hb)) hab
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w, Function.iterate_succ_apply']
  have hmem_ro : ∀ (k : K) (i : Node R K),
      i ∈ routeOut k ↔ i = .startDepot k ∨ (i.isRequest = true ∧ x.vehicle i = some k) := by
    intro k i; obtain ⟨hL1, hL_lt, hL_eq, hL_min⟩ := hLOf k
    simp only [routeOut, Finset.mem_image, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Or.inl rfl
      · exact (hStd.iterate_from_start_dichotomy k j hjpos).elim Or.inr
          fun he ↦ absurd he (hL_min j hj)
    · rintro (rfl | ⟨hireq, hiveh⟩)
      · exact ⟨0, hL1, rfl⟩
      · have hm := (hStd.mem_toRoutePlan_routes_iff hireq k).mpr hiveh
        rw [toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min, List.mem_map] at hm
        obtain ⟨j, hj, rfl⟩ := hm; rw [List.mem_range] at hj
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjL
        · rw [hL_eq] at hireq; simp at hireq
        · exact ⟨j, hjL, rfl⟩
  let univK : Finset K := Finset.univ
  have hdisj : (univK : Set K).PairwiseDisjoint routeOut := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
      have h₁ := (hmem_ro k₁ i).mp hi₁; have h₂ := (hmem_ro k₂ i).mp hi₂
      rcases h₁ with rfl | ⟨hr₁, hv₁⟩ <;> rcases h₂ with heq₂ | ⟨hr₂, hv₂⟩
      · cases heq₂; exact hne rfl
      · simp at hr₂
      · subst heq₂; simp at hr₁
      · exact hne (Option.some.inj (hv₁.symm.trans hv₂))
  have hbiUnion : univK.biUnion routeOut = activeOutFinset x := by
    ext i; simp only [univK, activeOutFinset, Finset.mem_biUnion, Finset.mem_univ,
      Finset.mem_filter, true_and, hmem_ro, Bool.or_eq_true, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, rfl | ⟨hreq, hveh⟩⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hreq, ((hStd.2.2.1 _ hreq).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)⟩
    · rintro (hs | ⟨hreq, hact⟩)
      · obtain ⟨k, rfl⟩ := (Node.isStartDepot_eq_true_iff i).mp hs; exact ⟨k, Or.inl rfl⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp (((hStd.2.2.1 _ hreq).2).mp hact)
        exact ⟨k, Or.inr ⟨hreq, hk⟩⟩
  rw [totalRouteDuration_def, show (Finset.univ : Finset K) = univK from rfl,
    Finset.sum_congr rfl (fun k _ ↦ hdur_k k), ← Finset.sum_biUnion hdisj, hbiUnion,
    cpTotalDuration_def, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [activeOutFinset, Finset.mem_filter, Finset.mem_univ, true_and, Bool.or_eq_true,
    Bool.and_eq_true, ← hStd.not_isEndDepot_and_ne_next_iff]
end DecidableFintype
end IsStandardVRPRouting

/-- **CP-to-Path Feasibility Theorem**: if `x` satisfies `IsCPFeasible N x`, then the extracted
route plan `toRoutePlan x` satisfies `IsPathFeasible N (toRoutePlan x)`. -/
theorem IsCPFeasible.toRoutePlan_isPathFeasible {R K τ : Type*} [Fintype R] [Fintype K]
    [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
    {N : VRPNetwork R K τ} {x : CPAssignment R K τ} (h : IsCPFeasible N x) :
    IsPathFeasible N (toRoutePlan x) := by
  obtain ⟨hCore, hStd⟩ := h; rw [isPathFeasible_iff]
  refine ⟨hStd.isSimplePath_toRoutePlan_routes, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
    obtain ⟨_, hstep⟩ := hStd.route_prefix_inj_and_step hL_eq hL_min
    have hsp := hStd.isSimplePath_toRoutePlan_routes k; rw [isTimeFeasibleRoute_iff]
    refine ⟨fun v _ ↦ hCore.2.1 v, ?_, fun s hs ↦ ?_, fun s t hs ht ↦ ?_⟩
    · rw [IsStandardVRPRouting.toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min,
        isChain_map_range]
      intro j hj; rw [Function.iterate_succ_apply']; exact hCore.1 _ (hstep j hj).1 (hstep j hj).2
    · rw [hsp.head?, Option.some.injEq] at hs; exact hs ▸ hCore.2.2.1 k
    · rw [hsp.head?, Option.some.injEq] at hs; rw [hsp.getLast?, Option.some.injEq] at ht
      exact hs ▸ ht ▸ hCore.2.2.2.1 k
  · obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
    obtain ⟨_, hstep⟩ := hStd.route_prefix_inj_and_step hL_eq hL_min
    have hsp := hStd.isSimplePath_toRoutePlan_routes k; rw [isLoadFeasibleRoute_iff]
    refine ⟨fun v _ ↦ hCore.2.2.2.2.2.2.2.1 v, fun s hs ↦ ?_, ?_⟩
    · rw [hsp.head?, Option.some.injEq] at hs; exact hs ▸ hCore.2.2.2.2.2.2.2.2 k
    · rw [IsStandardVRPRouting.toRoutePlan_routes_eq_map_range hL_lt hL_eq hL_min,
        isChain_map_range]
      intro j hj; rw [Function.iterate_succ_apply']
      exact hCore.2.2.2.2.2.2.1 _ (hstep j hj).1 (hstep j hj).2
  · intro v hv k₁ k₂ h₁ h₂
    rw [hStd.mem_toRoutePlan_routes_iff hv] at h₁ h₂; exact Option.some.inj (h₁.symm.trans h₂)
  · intro k k' hm
    rcases hStd.mem_toRoutePlan_routes_cases hm with h | h | ⟨hr, _⟩
    · cases h; rfl
    · cases h
    · simp at hr
  · intro k k' hm
    rcases hStd.mem_toRoutePlan_routes_cases hm with h | h | ⟨hr, _⟩
    · cases h
    · cases h; rfl
    · simp at hr
  · intro r k
    have hiff : Node.pickup r ∈ (toRoutePlan x).routes k ↔
        Node.dropoff r ∈ (toRoutePlan x).routes k := by
      rw [hStd.mem_toRoutePlan_routes_iff rfl, hStd.mem_toRoutePlan_routes_iff rfl,
        hCore.2.2.2.2.1 r]
    refine ⟨hiff, fun hpick ↦ ⟨?_, hCore.2.2.2.2.2.1 r⟩⟩
    obtain ⟨L, _, hL_lt, hL_eq, hL_min⟩ := hStd.exists_first_endDepot k
    have hnd := (hStd.isSimplePath_toRoutePlan_routes k).nodup
    have hroute := IsStandardVRPRouting.toRoutePlan_routes_eq_map_range (x := x) hL_lt hL_eq hL_min
    have hveh := (hStd.mem_toRoutePlan_routes_iff rfl k).mp hpick
    have hact := ((hStd.2.2.1 _ rfl).2).mpr (Option.isSome_iff_exists.mpr ⟨k, hveh⟩)
    obtain ⟨n, hn1, hn_eq⟩ := hStd.2.2.2.2.2.2.2 r hact
    rw [hroute] at hpick hnd ⊢
    obtain ⟨i, hi, hi_eq⟩ := List.mem_map.mp hpick; rw [List.mem_range] at hi
    have hinL : i + n < L := by
      by_contra hge
      have hve : (x.next^[i + n]) (.startDepot k) = .endDepot k := by
        rw [show i + n = (i + n - L) + L by omega, Function.iterate_add_apply, hL_eq,
          hStd.iterate_next_endDepot]
      have hd : (x.next^[i + n]) (.startDepot k) = .dropoff r := by
        rw [Nat.add_comm, Function.iterate_add_apply, hi_eq, hn_eq]
      rw [hd] at hve; cases hve
    have hgi : ((List.range (L + 1)).map (fun j ↦ (x.next^[j]) (.startDepot k)))[i]'(by
        simp; omega) = .pickup r := by simpa using hi_eq
    have hgin : ((List.range (L + 1)).map (fun j ↦ (x.next^[j]) (.startDepot k)))[i + n]'(by
        simp; omega) = .dropoff r := by
      simp [Nat.add_comm i n, Function.iterate_add_apply, hi_eq, hn_eq]
    rw [← hgi, ← hgin, List.Nodup.idxOf_getElem hnd, List.Nodup.idxOf_getElem hnd]; omega
end CPToPath

/-! ### Direction 2: `IsPathFeasible` implies `IsCPFeasible` of `toCPAssignmentCanonical` -/

section PathToCP
variable {R K τ : Type*} [DecidableEq R] [DecidableEq K]

private lemma getElem_congr_idx {α : Type*} (P : List α) {i j : ℕ} (hi : i < P.length)
    (hj : j < P.length) (h : i = j) : P[i] = P[j] := by subst h; rfl

namespace IsPathFeasible

section BasicPathStructure
variable [Add τ] [Sub τ] [LE τ] {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}

private lemma route_endpoints (hfeas : IsPathFeasible N plan) (k : K) :
    ∃ h2 : 2 ≤ (plan.routes k).length,
      (plan.routes k)[0]'(by omega) = .startDepot k ∧
        (plan.routes k)[(plan.routes k).length - 1]'(by omega) = .endDepot k := by
  have hp := hfeas.simplePath k; have hh := hp.head?; have hlast := hp.getLast?
  have h0 : ∃ hlen : 0 < (plan.routes k).length, (plan.routes k)[0] = .startDepot k := by
    match hP : plan.routes k with
    | [] => simp [hP] at hh
    | u :: rest => rw [hP, List.head?_cons, Option.some.injEq] at hh; exact ⟨by simp, hh⟩
  obtain ⟨hlen, hstart⟩ := h0
  rw [List.getLast?_eq_some_getLast hp.ne_nil, Option.some.injEq, List.getLast_eq_getElem] at hlast
  have h2 : 2 ≤ (plan.routes k).length := by
    by_contra hlt
    have heq := hstart.symm.trans
      ((getElem_congr_idx (plan.routes k) hlen (by omega) (by omega)).trans hlast)
    cases heq
  exact ⟨h2, hstart, hlast⟩

private lemma isRequest_getElem_of_between (hfeas : IsPathFeasible N plan) (k : K) {j : ℕ}
    (hj0 : 0 < j) (hjlast : j < (plan.routes k).length - 1) :
    ((plan.routes k)[j]'(by omega)).isRequest = true := by
  obtain ⟨h2, hstart, hend⟩ := hfeas.route_endpoints k
  have hnd := (hfeas.simplePath k).nodup
  have hmem : (plan.routes k)[j]'(by omega) ∈ plan.routes k := List.getElem_mem _
  match hv : (plan.routes k)[j]'(by omega) with
  | .pickup _ | .dropoff _ => rfl
  | .startDepot k' =>
    have hk' : k' = k := hfeas.2.2.2.2.1 k k' (hv ▸ hmem); subst k'
    have := (List.Nodup.getElem_inj_iff hnd).mp (hv.trans hstart.symm); omega
  | .endDepot k' =>
    have hk' : k' = k := hfeas.2.2.2.2.2.1 k k' (hv ▸ hmem); subst k'
    have := (List.Nodup.getElem_inj_iff hnd).mp (hv.trans hend.symm); omega

private lemma next_toCPAssignment_getElem (hfeas : IsPathFeasible N plan) (k : K) {j : ℕ}
    (hj : j + 1 < (plan.routes k).length) :
    (toCPAssignment plan).next ((plan.routes k)[j]'(by omega)) = (plan.routes k)[j + 1] := by
  have hnd := (hfeas.simplePath k).nodup
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · obtain ⟨_, hstart, _⟩ := hfeas.route_endpoints k
    have hnext := nextInRoute_getElem hnd hj; rw [hstart] at hnext ⊢; exact hnext
  · have hreq := hfeas.isRequest_getElem_of_between k hjpos (by omega)
    have hveh := assignedVehicle_eq_some_of_mem hfeas
      (List.getElem_mem (by omega) : (plan.routes k)[j] ∈ plan.routes k)
    rw [(toCPAssignment_of_isRequest plan hreq).2.2, hveh]
    exact nextInRoute_getElem hnd hj

private lemma iterate_next_toCPAssignment_getElem (hfeas : IsPathFeasible N plan) (k : K) {j : ℕ}
    (hj : j < (plan.routes k).length) (n : ℕ) :
    ((toCPAssignment plan).next^[n]) ((plan.routes k)[j]) =
      (plan.routes k)[min (j + n) ((plan.routes k).length - 1)]'(by omega) := by
  induction n with
  | zero => exact getElem_congr_idx (plan.routes k) hj (by omega) (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases lt_or_ge (j + n) ((plan.routes k).length - 1) with hlt | hge
    · rw [getElem_congr_idx (plan.routes k) (by omega) (by omega)
        (show min (j + n) ((plan.routes k).length - 1) = j + n by omega),
        hfeas.next_toCPAssignment_getElem k (by omega)]
      exact getElem_congr_idx (plan.routes k) (by omega) (by omega) (by omega)
    · obtain ⟨_, _, hend⟩ := hfeas.route_endpoints k
      have he1 := (getElem_congr_idx (plan.routes k) (by omega) (by omega)
        (show min (j + n) ((plan.routes k).length - 1) = (plan.routes k).length - 1 by omega)).trans
        hend
      have he2 := (getElem_congr_idx (plan.routes k) (by omega) (by omega)
        (show min (j + (n + 1)) ((plan.routes k).length - 1) =
          (plan.routes k).length - 1 by omega)).trans hend
      rw [he1, he2, toCPAssignment_next_endDepot]

private lemma idxOf_mem_of_isRequest (hfeas : IsPathFeasible N plan) {v : Node R K} {k : K}
    (hv : v.isRequest = true) (hmem : v ∈ plan.routes k) :
    0 < (plan.routes k).idxOf v ∧ (plan.routes k).idxOf v < (plan.routes k).length - 1 := by
  obtain ⟨h2, hstart, hend⟩ := hfeas.route_endpoints k
  have hlt := List.idxOf_lt_length_of_mem hmem
  have hget : (plan.routes k)[(plan.routes k).idxOf v] = v := List.getElem_idxOf hlt
  refine ⟨?_, ?_⟩
  · by_contra hz
    have hv0 := hget.symm.trans
      ((getElem_congr_idx (plan.routes k) hlt (by omega) (by omega)).trans hstart)
    rw [hv0] at hv; simp at hv
  · by_contra hl
    have hvl := hget.symm.trans
      ((getElem_congr_idx (plan.routes k) hlt (by omega) (by omega)).trans hend)
    rw [hvl] at hv; simp at hv

private lemma active_arc_iff_exists_route_idx (hfeas : IsPathFeasible N plan) (i : Node R K) :
    (¬ i.isEndDepot ∧ i ≠ (toCPAssignment plan).next i) ↔
      ∃ (k : K) (j : ℕ) (hj : j + 1 < (plan.routes k).length),
        (plan.routes k)[j]'(by omega) = i := by
  constructor
  · rintro ⟨hnotend, hne⟩
    by_cases hreq : i.isRequest = true
    · by_cases hex : ∃ k : K, i ∈ plan.routes k
      · obtain ⟨k, hk⟩ := hex; obtain ⟨_, hjl⟩ := hfeas.idxOf_mem_of_isRequest hreq hk
        exact ⟨k, (plan.routes k).idxOf i, by omega, List.getElem_idxOf (by omega)⟩
      · push Not at hex
        rw [(toCPAssignment_of_isRequest plan hreq).2.2, assignedVehicle_eq_none_iff.mpr hex] at hne
        exact absurd rfl hne
    · cases i with
      | pickup _ | dropoff _ => simp at hreq
      | endDepot _ => simp at hnotend
      | startDepot k =>
        obtain ⟨h2, hstart, _⟩ := hfeas.route_endpoints k; exact ⟨k, 0, by omega, hstart⟩
  · rintro ⟨k, j, hj, rfl⟩
    have hnd := (hfeas.simplePath k).nodup
    have hne : (plan.routes k)[j]'(by omega) ≠ (plan.routes k)[j + 1] := fun heq ↦ by
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; omega
    have hnotend : ¬ ((plan.routes k)[j]'(by omega)).isEndDepot := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · obtain ⟨_, hstart, _⟩ := hfeas.route_endpoints k; simp [hstart]
      · obtain ⟨r, hr⟩ | ⟨r, hr⟩ := (Node.isRequest_eq_true_iff _).mp
          (hfeas.isRequest_getElem_of_between k hjpos (by omega)) <;> · rw [hr]; simp
    exact ⟨hnotend, (hfeas.next_toCPAssignment_getElem k hj) ▸ hne⟩

/-- Every path-feasible `plan` induces standard VRP routing invariants on `toCPAssignment plan`. -/
theorem toCPAssignment_isStandardVRPRouting (hfeas : IsPathFeasible N plan) :
    IsStandardVRPRouting N (toCPAssignment plan) := by
  rw [isStandardVRPRouting_iff]
  refine ⟨fun k ↦ ⟨rfl, rfl, rfl⟩, fun k ↦ ?_, fun v hv ↦ ?_, fun i hend hne ↦ ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h2, hstart, _⟩ := hfeas.route_endpoints k
    have hnext := hfeas.next_toCPAssignment_getElem k (j := 0) (by omega)
    rw [hstart] at hnext; refine ⟨fun heq ↦ ?_, rfl, rfl⟩
    have := (List.Nodup.getElem_inj_iff (hfeas.simplePath k).nodup).mp
      (hnext.symm.trans (heq.trans hstart.symm)); omega
  · obtain ⟨hveh_eq, hact_eq, hnext_eq⟩ := toCPAssignment_of_isRequest plan hv
    rw [hveh_eq, hact_eq]; refine ⟨?_, Iff.rfl⟩; constructor
    · intro hact; obtain ⟨k, hk⟩ := assignedVehicle_isSome_iff.mp hact
      obtain ⟨_, hjl⟩ := hfeas.idxOf_mem_of_isRequest hv hk
      let j := (plan.routes k).idxOf v
      have hg : (plan.routes k)[j]'(by omega) = v := List.getElem_idxOf (by omega)
      have hn := hfeas.next_toCPAssignment_getElem k (j := j) (by omega)
      rw [hg] at hn; rw [hn]; intro heq
      have := (List.Nodup.getElem_inj_iff (hfeas.simplePath k).nodup).mp (heq.trans hg.symm); omega
    · intro hne; by_contra hnot
      rw [hnext_eq, Option.not_isSome_iff_eq_none.mp hnot] at hne; exact hne rfl
  · obtain ⟨k, j, hj, rfl⟩ := (hfeas.active_arc_iff_exists_route_idx i).mp ⟨hend, hne⟩
    rw [hfeas.next_toCPAssignment_getElem k hj]
    refine ⟨List.IsChain.getElem (hfeas.simplePath k).isChain j hj, ?_⟩
    rcases eq_or_lt_of_le (show j + 1 ≤ (plan.routes k).length - 1 by omega) with hlast | hmid
    · obtain ⟨_, _, hend'⟩ := hfeas.route_endpoints k
      rw [getElem_congr_idx (plan.routes k) hj (by omega) hlast, hend']; simp
    · obtain ⟨r, hr⟩ | ⟨r, hr⟩ := (Node.isRequest_eq_true_iff _).mp
        (hfeas.isRequest_getElem_of_between k (by omega) hmid) <;> · rw [hr]; simp
  · intro i₁ hi₁ i₂ hi₂ heq
    have harc : ∀ u : Node R K,
        (u.isStartDepot = true ∨ (u.isRequest = true ∧ (toCPAssignment plan).active u = true)) →
          ∃ (k : K) (j : ℕ) (hj : j + 1 < (plan.routes k).length),
            (plan.routes k)[j]'(by omega) = u := by
      rintro u (hs | ⟨hr, ha⟩)
      · obtain ⟨k, rfl⟩ := (Node.isStartDepot_eq_true_iff u).mp hs
        obtain ⟨h2, hst, _⟩ := hfeas.route_endpoints k; exact ⟨k, 0, by omega, hst⟩
      · rw [(toCPAssignment_of_isRequest plan hr).2.1] at ha
        obtain ⟨k, hk⟩ := assignedVehicle_isSome_iff.mp ha
        obtain ⟨_, hjl⟩ := hfeas.idxOf_mem_of_isRequest hr hk
        exact ⟨k, (plan.routes k).idxOf u, by omega, List.getElem_idxOf (by omega)⟩
    obtain ⟨k₁, j₁, hj₁, rfl⟩ := harc i₁ hi₁; obtain ⟨k₂, j₂, hj₂, rfl⟩ := harc i₂ hi₂
    rw [hfeas.next_toCPAssignment_getElem k₁ hj₁, hfeas.next_toCPAssignment_getElem k₂ hj₂] at heq
    have hk_eq : k₁ = k₂ := hfeas.eq_of_mem_routes (List.getElem_mem hj₁)
      (heq ▸ List.getElem_mem hj₂)
    subst hk_eq
    have := (List.Nodup.getElem_inj_iff (hfeas.simplePath k₁).nodup).mp heq
    exact getElem_congr_idx (plan.routes k₁) (by omega) (by omega) (by omega)
  · intro i k hi
    have hex : ∃ (j : ℕ) (hj : j + 1 < (plan.routes k).length),
        (plan.routes k)[j]'(by omega) = i := by
      rcases hi with rfl | ⟨hr, hv⟩
      · obtain ⟨h2, hs, _⟩ := hfeas.route_endpoints k; exact ⟨0, by omega, hs⟩
      · rw [(toCPAssignment_of_isRequest plan hr).1] at hv
        have hm := (assignedVehicle_eq_some_iff hfeas).mp hv
        obtain ⟨_, hjl⟩ := hfeas.idxOf_mem_of_isRequest hr hm
        exact ⟨(plan.routes k).idxOf i, by omega, List.getElem_idxOf (by omega)⟩
    obtain ⟨j, hj, rfl⟩ := hex; rw [hfeas.next_toCPAssignment_getElem k hj]
    rcases eq_or_lt_of_le (show j + 1 ≤ (plan.routes k).length - 1 by omega) with hlast | hmid
    · obtain ⟨_, _, hend⟩ := hfeas.route_endpoints k
      exact Or.inr ((getElem_congr_idx (plan.routes k) hj (by omega) hlast).trans hend)
    · have hreq := hfeas.isRequest_getElem_of_between k (by omega) hmid
      refine Or.inl ⟨hreq, ?_⟩; rw [(toCPAssignment_of_isRequest plan hreq).1]
      exact assignedVehicle_eq_some_of_mem hfeas (List.getElem_mem hj)
  · intro v hv hact n hn
    rw [(toCPAssignment_of_isRequest plan hv).2.1] at hact
    obtain ⟨k, hk⟩ := assignedVehicle_isSome_iff.mp hact
    obtain ⟨_, hjl⟩ := hfeas.idxOf_mem_of_isRequest hv hk
    let j := (plan.routes k).idxOf v
    have hg : (plan.routes k)[j]'(by omega) = v := List.getElem_idxOf (by omega)
    rw [← hg, hfeas.iterate_next_toCPAssignment_getElem k (by omega) n]; intro heq
    have := (List.Nodup.getElem_inj_iff (hfeas.simplePath k).nodup).mp heq; omega
  · intro r hact
    obtain ⟨k, hk⟩ := assignedVehicle_isSome_iff.mp hact
    have hdrop := (hfeas.pickup_mem_iff_dropoff_mem r k).mp hk
    have hlt := hfeas.idxOf_pickup_lt_idxOf_dropoff hk
    have hd_lt := List.idxOf_lt_length_of_mem hdrop
    let j₁ := (plan.routes k).idxOf (.pickup r); let j₂ := (plan.routes k).idxOf (.dropoff r)
    refine ⟨j₂ - j₁, by omega, ?_⟩
    have hg₁ : (plan.routes k)[j₁]'(by omega) = .pickup r := List.getElem_idxOf (by omega)
    rw [← hg₁, hfeas.iterate_next_toCPAssignment_getElem k (by omega) (j₂ - j₁)]
    exact (getElem_congr_idx (plan.routes k) (by omega) hd_lt (by omega)).trans
      (List.getElem_idxOf hd_lt)

/-- `toCPAssignmentCanonical N plan` satisfies `IsStandardVRPRouting` whenever `plan` is
path-feasible. -/
theorem toCPAssignmentCanonical_isStandardVRPRouting (hfeas : IsPathFeasible N plan) :
    IsStandardVRPRouting N (toCPAssignmentCanonical N plan) := by
  simpa [isStandardVRPRouting_iff] using hfeas.toCPAssignment_isStandardVRPRouting

/-- For any request node `v`, `(toCPAssignmentCanonical N plan).vehicle v = some k` iff
`v ∈ plan.routes k`. -/
theorem toCPAssignmentCanonical_vehicle_eq_some_iff (hfeas : IsPathFeasible N plan)
    {v : Node R K} (hv : v.isRequest = true) (k : K) :
    (toCPAssignmentCanonical N plan).vehicle v = some k ↔ v ∈ plan.routes k := by
  rw [toCPAssignmentCanonical_vehicle, (toCPAssignment_of_isRequest plan hv).1]
  exact assignedVehicle_eq_some_iff hfeas

/-- For any request node `v`, `(toCPAssignmentCanonical N plan).active v = true` iff `v` is
visited by some vehicle route of `plan`. -/
theorem toCPAssignmentCanonical_active_iff (_hfeas : IsPathFeasible N plan)
    {v : Node R K} (hv : v.isRequest = true) :
    (toCPAssignmentCanonical N plan).active v = true ↔ ∃ k : K, v ∈ plan.routes k := by
  rw [toCPAssignmentCanonical_active, (toCPAssignment_of_isRequest plan hv).2.1]
  exact assignedVehicle_isSome_iff

/-- Round-trip route recovery: applying `toRoutePlan` to `toCPAssignmentCanonical N plan` recovers
`plan.routes` identically for every vehicle `k`. -/
theorem toRoutePlan_routes_toCPAssignmentCanonical [Fintype R] [Fintype K]
    (hfeas : IsPathFeasible N plan) (k : K) :
    (toRoutePlan (toCPAssignmentCanonical N plan)).routes k = plan.routes k := by
  obtain ⟨h2, hstart, hend⟩ := hfeas.route_endpoints k
  have hnd := (hfeas.simplePath k).nodup
  let L := (plan.routes k).length - 1
  have hlen_le : (plan.routes k).length ≤ Fintype.card (Node R K) := hnd.length_le_card
  have hiter : ∀ (j : ℕ) (_ : j ≤ L),
      ((toCPAssignmentCanonical N plan).next^[j]) (.startDepot k) =
        (plan.routes k)[j]'(by omega) := fun j hj ↦ by
    rw [toCPAssignmentCanonical_next, ← hstart,
      hfeas.iterate_next_toCPAssignment_getElem k (by omega) j]
    exact getElem_congr_idx (plan.routes k) (by omega) (by omega) (by omega)
  have hL_eq : ((toCPAssignmentCanonical N plan).next^[L]) (.startDepot k) = .endDepot k :=
    (hiter L le_rfl).trans hend
  have hL_min : ∀ j < L, ((toCPAssignmentCanonical N plan).next^[j]) (.startDepot k) ≠
      .endDepot k := fun j hj heq ↦ by
    have := (List.Nodup.getElem_inj_iff hnd).mp
      ((hiter j (by omega)).symm.trans (heq.trans hend.symm)); omega
  rw [toRoutePlan_routes, traceNextChain_eq_map_range hL_eq hL_min (by omega)]
  refine List.ext_getElem (by simp; omega) fun j hj₁ _ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]; exact hiter j (by omega)
end BasicPathStructure

/-- **Path-to-CP Feasibility Theorem**: on a well-posed network with consistent time windows, every
path-feasible `plan` maps to a CP-feasible assignment `toCPAssignmentCanonical N plan`. -/
theorem toCPAssignment_isCPFeasible [Zero τ] [Add τ] [Sub τ] [Preorder τ]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (hWP : IsWellPosedNetwork N)
    (hWin : IsConsistentWindows N) (hfeas : IsPathFeasible N plan) :
    IsCPFeasible N (toCPAssignmentCanonical N plan) := by
  have htime_mem : ∀ {k : K} {v : Node R K}, v ∈ plan.routes k →
      (toCPAssignmentCanonical N plan).time v = plan.time v := by
    intro k v hv; cases v <;> simp [toCPAssignmentCanonical, assignedVehicle_isSome_iff.mpr ⟨k, hv⟩]
  have hload_mem : ∀ {k : K} {v : Node R K}, v ∈ plan.routes k →
      (toCPAssignmentCanonical N plan).load v = plan.load v := by
    intro k v hv; simp [toCPAssignmentCanonical, assignedVehicle_isSome_iff.mpr ⟨k, hv⟩]
  refine ⟨?_, hfeas.toCPAssignmentCanonical_isStandardVRPRouting⟩
  rw [isCoreModelFeasible_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hend hne
    obtain ⟨k, j, hj, rfl⟩ := (hfeas.active_arc_iff_exists_route_idx i).mp ⟨hend, hne⟩
    have hn : (toCPAssignmentCanonical N plan).next ((plan.routes k)[j]'(by omega)) =
        (plan.routes k)[j + 1] := hfeas.next_toCPAssignment_getElem k hj
    rw [hn, htime_mem (List.getElem_mem _), htime_mem (List.getElem_mem _)]
    exact List.IsChain.getElem (hfeas.timeFeasible k).2.1 j hj
  · intro v; cases v with
    | pickup r =>
      by_cases hex : ∃ k : K, Node.pickup r ∈ plan.routes k
      · obtain ⟨k, hk⟩ := hex; rw [htime_mem hk]; exact (hfeas.timeFeasible k).1 _ hk
      · have hn := Bool.eq_false_iff.mpr (mt assignedVehicle_isSome_iff.mp hex)
        simp only [toCPAssignmentCanonical, hn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, hWin.1 _⟩
    | dropoff r =>
      by_cases hex : ∃ k : K, Node.dropoff r ∈ plan.routes k
      · obtain ⟨k, hk⟩ := hex; rw [htime_mem hk]; exact (hfeas.timeFeasible k).1 _ hk
      · have hn := Bool.eq_false_iff.mpr (mt assignedVehicle_isSome_iff.mp hex)
        simp only [toCPAssignmentCanonical, hn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hWin.1 _, le_rfl⟩
    | startDepot k => exact (hfeas.timeFeasible k).1 _ (hfeas.simplePath k).start_mem
    | endDepot k => exact (hfeas.timeFeasible k).1 _ (hfeas.simplePath k).end_mem
  · exact fun k ↦ (hfeas.timeFeasible k).2.2.1 _ (hfeas.simplePath k).head?
  · exact fun k ↦ (hfeas.timeFeasible k).2.2.2 _ _
      (hfeas.simplePath k).head? (hfeas.simplePath k).getLast?
  · intro r; by_cases hex : ∃ k : K, Node.pickup r ∈ plan.routes k
    · obtain ⟨k, hk⟩ := hex; have hd := (hfeas.pickup_mem_iff_dropoff_mem r k).mp hk
      simp [toCPAssignment, assignedVehicle_eq_some_of_mem hfeas hk,
        assignedVehicle_eq_some_of_mem hfeas hd]
    · have hex_d : ¬ ∃ k : K, Node.dropoff r ∈ plan.routes k := fun ⟨k, hk⟩ ↦
        hex ⟨k, (hfeas.pickup_mem_iff_dropoff_mem r k).mpr hk⟩
      push Not at hex hex_d
      simp [toCPAssignment, assignedVehicle_eq_none_iff.mpr hex,
        assignedVehicle_eq_none_iff.mpr hex_d]
  · intro r; by_cases hex : ∃ k : K, Node.pickup r ∈ plan.routes k
    · obtain ⟨k, hk⟩ := hex; have hd := (hfeas.pickup_mem_iff_dropoff_mem r k).mp hk
      rw [htime_mem hk, htime_mem hd]; exact hfeas.time_pickup_le_time_dropoff hk
    · have hex_d : ¬ ∃ k : K, Node.dropoff r ∈ plan.routes k := fun ⟨k, hk⟩ ↦
        hex ⟨k, (hfeas.pickup_mem_iff_dropoff_mem r k).mpr hk⟩
      have hnp := Bool.eq_false_iff.mpr (mt assignedVehicle_isSome_iff.mp hex)
      have hnd := Bool.eq_false_iff.mpr (mt assignedVehicle_isSome_iff.mp hex_d)
      simp only [toCPAssignmentCanonical, hnp, hnd, Bool.false_eq_true, ↓reduceIte]; exact hWin.2 r
  · intro i hend hne
    obtain ⟨k, j, hj, rfl⟩ := (hfeas.active_arc_iff_exists_route_idx i).mp ⟨hend, hne⟩
    have hn : (toCPAssignmentCanonical N plan).next ((plan.routes k)[j]'(by omega)) =
        (plan.routes k)[j + 1] := hfeas.next_toCPAssignment_getElem k hj
    rw [hn, hload_mem (List.getElem_mem _), hload_mem (List.getElem_mem _)]
    exact List.IsChain.getElem (hfeas.loadFeasible k).2.2 j hj
  · intro v; by_cases hreq : v.isRequest = true
    · by_cases hex : ∃ k : K, v ∈ plan.routes k
      · obtain ⟨k, hk⟩ := hex; rw [hload_mem hk]; exact (hfeas.loadFeasible k).1 v hk
      · have hn := Bool.eq_false_iff.mpr (mt assignedVehicle_isSome_iff.mp hex)
        simp only [toCPAssignmentCanonical, hreq, hn, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_rfl, hWP.2.2.2.1⟩
    · cases v with
      | pickup _ | dropoff _ => simp at hreq
      | startDepot k => exact (hfeas.loadFeasible k).1 _ (hfeas.simplePath k).start_mem
      | endDepot k => exact (hfeas.loadFeasible k).1 _ (hfeas.simplePath k).end_mem
  · intro k; simpa [toCPAssignmentCanonical] using
      (hfeas.loadFeasible k).2.1 _ (hfeas.simplePath k).head?

/-- For any path-feasible `plan` on a finite network, `cpTotalDuration` of
`toCPAssignmentCanonical N plan` equals `totalRouteDuration N plan`. -/
theorem cpTotalDuration_toCPAssignmentCanonical [Fintype R] [Fintype K]
    [AddCommMonoid τ] [Sub τ] [LE τ] {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}
    (hfeas : IsPathFeasible N plan) :
    cpTotalDuration N (toCPAssignmentCanonical N plan) = totalRouteDuration N plan := by
  rw [← hfeas.toCPAssignmentCanonical_isStandardVRPRouting.totalRouteDuration_toRoutePlan,
    totalRouteDuration_def, totalRouteDuration_def]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [hfeas.toRoutePlan_routes_toCPAssignmentCanonical k]
end IsPathFeasible
end PathToCP

/-! ### Full Path–CP Equivalence and Fleet-Wide CP Shift Bounds -/

section EquivalenceAndBounds

/-- **Served-Request and Duration Level-Set Equivalence**: on a well-posed finite network with
consistent time windows, a path-feasible `RoutePlan` serving request indicator `served : R → Bool`
with total duration `D` exists if and only if a CP-feasible `CPAssignment` with
`x.active (.pickup r) = served r` and `cpTotalDuration N x = D` exists. -/
theorem exists_isPathFeasible_served_iff_exists_isCPFeasible {R K τ : Type*}
    [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K] [AddCommMonoid τ] [Sub τ] [Preorder τ]
    {N : VRPNetwork R K τ} (hWP : IsWellPosedNetwork N) (hWin : IsConsistentWindows N)
    (served : R → Bool) (D : τ) :
    (∃ plan : RoutePlan R K τ, IsPathFeasible N plan ∧
        (∀ r : R, (∃ k : K, Node.pickup r ∈ plan.routes k) ↔ served r = true) ∧
        totalRouteDuration N plan = D) ↔
      ∃ x : CPAssignment R K τ, IsCPFeasible N x ∧
        (∀ r : R, x.active (.pickup r) = served r) ∧ cpTotalDuration N x = D := by
  refine ⟨fun ⟨plan, hf, hs, hd⟩ ↦ ⟨toCPAssignmentCanonical N plan,
    hf.toCPAssignment_isCPFeasible hWP hWin, fun r ↦ ?_,
    hf.cpTotalDuration_toCPAssignmentCanonical.trans hd⟩,
    fun ⟨x, hf, hs, hd⟩ ↦ ⟨toRoutePlan x, hf.toRoutePlan_isPathFeasible, fun r ↦ ?_,
      hf.2.totalRouteDuration_toRoutePlan.trans hd⟩⟩
  · rw [Bool.eq_iff_iff, hf.toCPAssignmentCanonical_active_iff rfl, hs r]
  · rw [hf.2.exists_mem_toRoutePlan_routes_iff rfl, hs r]

/-- **Unindexed Path–CP Feasibility Equivalence**: on a well-posed finite network with consistent
time windows, a path-feasible `RoutePlan` exists iff a CP-feasible `CPAssignment` exists. -/
theorem exists_isPathFeasible_iff_exists_isCPFeasible {R K τ : Type*}
    [Finite R] [Finite K] [DecidableEq R] [DecidableEq K] [Zero τ] [Add τ] [Sub τ] [Preorder τ]
    {N : VRPNetwork R K τ} (hWP : IsWellPosedNetwork N) (hWin : IsConsistentWindows N) :
    (∃ plan : RoutePlan R K τ, IsPathFeasible N plan) ↔
      ∃ x : CPAssignment R K τ, IsCPFeasible N x := by
  let _ := Fintype.ofFinite R; let _ := Fintype.ofFinite K
  exact ⟨fun ⟨plan, hf⟩ ↦ ⟨toCPAssignmentCanonical N plan, hf.toCPAssignment_isCPFeasible hWP hWin⟩,
    fun ⟨x, hf⟩ ↦ ⟨toRoutePlan x, hf.toRoutePlan_isPathFeasible⟩⟩

/-- **Fleet-wide CP duration bound**: for any CP-feasible assignment `x` over an ordered additive
group time domain `τ`, `cpTotalDuration N x ≤ |K| • N.maxShift`. -/
theorem cpTotalDuration_le_card_mul_maxShift {R K τ : Type*}
    [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    [AddCommGroup τ] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} {x : CPAssignment R K τ} (h : IsCPFeasible N x) :
    cpTotalDuration N x ≤ Fintype.card K • N.maxShift := by
  rw [← h.2.totalRouteDuration_toRoutePlan]
  exact totalRouteDuration_le_card_mul_maxShift h.toRoutePlan_isPathFeasible

/-- Integer-time (`τ = ℤ`) specialization of `cpTotalDuration_le_card_mul_maxShift`. -/
theorem cpTotalDuration_le_card_mul_maxShift_int {R K : Type*}
    [Fintype R] [Fintype K] [DecidableEq R] [DecidableEq K]
    {N : VRPNetwork R K ℤ} {x : CPAssignment R K ℤ} (h : IsCPFeasible N x) :
    cpTotalDuration N x ≤ (Fintype.card K : ℤ) * N.maxShift := by
  simpa [nsmul_eq_mul] using cpTotalDuration_le_card_mul_maxShift h
end EquivalenceAndBounds

/-! ### Concrete PDPTW benchmark witness and zero-duration subtour separation witness -/

section Witnesses

/-- Canonical CP assignment induced by `benchmarkPlan` on `benchmarkNetwork`. -/
@[expose] noncomputable def benchmarkCPAssignment : CPAssignment (Fin 2) (Fin 2) ℤ :=
  toCPAssignmentCanonical benchmarkNetwork benchmarkPlan

/-- Positive non-vacuity witness: `benchmarkCPAssignment` is CP-feasible on `benchmarkNetwork`,
marks both requests active, and has `cpTotalDuration = 16`. -/
theorem isCPFeasible_benchmarkCPAssignment :
    IsCPFeasible benchmarkNetwork benchmarkCPAssignment ∧
      (∀ r : Fin 2, benchmarkCPAssignment.active (.pickup r) = true) ∧
      cpTotalDuration benchmarkNetwork benchmarkCPAssignment = 16 := by
  have hnet := benchmarkNetwork_properties; have hplan := isPathFeasible_benchmarkPlan
  exact ⟨hplan.1.toCPAssignment_isCPFeasible hnet.1 hnet.2.1,
    fun r ↦ (hplan.1.toCPAssignmentCanonical_active_iff rfl).mpr (hplan.2.1 r),
    hplan.1.cpTotalDuration_toCPAssignmentCanonical.trans hplan.2.2.2.2⟩

/-- Zero-service, zero-travel-time two-request, two-vehicle PDPTW network over `ℤ` with unit
request demands, capacity `2`, window `[0, 10]`, shift limit `10`, and bypass arcs enabled. -/
@[expose] def subtourNetwork : VRPNetwork (Fin 2) (Fin 2) ℤ where
  graph := standardArcDigraph true
  serviceTime _ := 0
  travelTime _ _ := 0
  winStart _ := 0
  winEnd _ := 10
  maxShift := 10
  demand | .pickup _ => 1 | .dropoff _ => -1 | _ => 0
  capacity := 2
  startTimes := {0}

/-- Detached 4-cycle CP assignment `pickup 0 → pickup 1 → dropoff 0 → dropoff 1 → pickup 0`
accompanied by empty-route depot bypasses `startDepot k → endDepot k`. -/
@[expose] def cyclicCPAssignment : CPAssignment (Fin 2) (Fin 2) ℤ where
  next
    | .pickup 0 => .pickup 1 | .pickup 1 => .dropoff 0
    | .dropoff 0 => .dropoff 1 | .dropoff 1 => .pickup 0
    | .startDepot k | .endDepot k => .endDepot k
  active | .endDepot _ => false | _ => true
  vehicle | .pickup _ | .dropoff _ => some 0 | .startDepot k => some k | .endDepot _ => none
  time _ := 0
  load | .pickup 1 | .dropoff 1 => 1 | .dropoff 0 => 2 | _ => 0

/-- `subtourNetwork` satisfies well-posedness, consistent windows, balanced demand, triangle
inequality, standard arc domain, and bypass arcs. -/
theorem subtourNetwork_properties :
    IsWellPosedNetwork subtourNetwork ∧ IsConsistentWindows subtourNetwork ∧
      IsBalancedDemand subtourNetwork ∧ IsTriangleTravelTime subtourNetwork ∧
      IsStandardArcDomain subtourNetwork.graph ∧ HasBypassArcs subtourNetwork.graph :=
  ⟨by rw [isWellPosedNetwork_iff]; decide, by rw [isConsistentWindows_iff]; decide,
    by rw [isBalancedDemand_iff]; decide, by rw [isTriangleTravelTime_iff]; decide,
    isStandardArcDomain_standardArcDigraph true, hasBypassArcs_standardArcDigraph⟩

/-- Despite containing a detached 4-cycle on the request nodes, `cyclicCPAssignment` satisfies all
nine propagation, window, pairing, shift, and capacity constraints of `IsCoreModelFeasible`. -/
theorem isCoreModelFeasible_cyclicCPAssignment :
    IsCoreModelFeasible subtourNetwork cyclicCPAssignment := by
  rw [isCoreModelFeasible_iff]
  refine ⟨fun i ↦ ?_, by decide, fun _ ↦ ?_, by decide, by decide, by decide, fun i ↦ ?_,
    by decide, by decide⟩
  · cases i <;> (rename_i a; fin_cases a) <;> simp [subtourNetwork, cyclicCPAssignment]
  · simp [subtourNetwork, cyclicCPAssignment]
  · cases i <;> (rename_i a; fin_cases a) <;> simp [subtourNetwork, cyclicCPAssignment]

/-- `cyclicCPAssignment` violates the subtour-elimination condition of `IsStandardVRPRouting`
because `(cyclicCPAssignment.next^[4]) (.pickup 0) = .pickup 0`. -/
theorem not_isStandardVRPRouting_cyclicCPAssignment :
    ¬ IsStandardVRPRouting subtourNetwork cyclicCPAssignment :=
  fun hStd ↦ hStd.2.2.2.2.2.2.1 (.pickup 0) rfl rfl 4 (by omega) rfl

/-- **Subtour Separation Theorem**: there exists a well-posed, window-consistent, balanced-demand
zero-duration `Fin 2` PDPTW network and a cyclic `CPAssignment` (`next (pickup 0) = pickup 1`,
`(next^[4]) (pickup 0) = pickup 0`) satisfying all nine `IsCoreModelFeasible` constraints while
violating `IsStandardVRPRouting` and `IsCPFeasible`. -/
theorem exists_isCoreModelFeasible_cyclic_not_isCPFeasible :
    ∃ (N : VRPNetwork (Fin 2) (Fin 2) ℤ) (x : CPAssignment (Fin 2) (Fin 2) ℤ),
      IsWellPosedNetwork N ∧ IsConsistentWindows N ∧ IsBalancedDemand N ∧
        (∀ v, N.serviceTime v = 0) ∧ (∀ u v, N.travelTime u v = 0) ∧
        x.next (.pickup 0) = .pickup 1 ∧ (x.next^[4]) (.pickup 0) = .pickup 0 ∧
        IsCoreModelFeasible N x ∧ ¬ IsStandardVRPRouting N x ∧ ¬ IsCPFeasible N x :=
  ⟨subtourNetwork, cyclicCPAssignment, subtourNetwork_properties.1, subtourNetwork_properties.2.1,
    subtourNetwork_properties.2.2.1, fun _ ↦ rfl, fun _ _ ↦ rfl, rfl, rfl,
    isCoreModelFeasible_cyclicCPAssignment, not_isStandardVRPRouting_cyclicCPAssignment,
    fun h ↦ not_isStandardVRPRouting_cyclicCPAssignment h.2⟩

end Witnesses
end PaperLib.VehicleRouting
