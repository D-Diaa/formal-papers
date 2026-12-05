module

public import TauCeti.Combinatorics.Digraph.ArrowWalk

import Mathlib.Tactic.Linarith

/-!
# Vehicle Routing Networks, Simple Directed Routes, and Resource Feasibility

Foundational carriers, node encodings, directed route predicates, arc-sum telescoping bounds, and
bypass-arc cardinality obstructions for Pickup-and-Delivery Problems with Time Windows (PDPTW) and
capacitated vehicle routing over general request sets `R`, vehicle sets `K`, and time domains `τ`.

## Main definitions

- **Nodes and encodings**: `PaperLib.VehicleRouting.Node`, `PaperLib.VehicleRouting.nodeSumEquiv`,
  `PaperLib.VehicleRouting.instFintypeNode`, `PaperLib.VehicleRouting.nodeFinEquiv`,
  `PaperLib.VehicleRouting.Node.isPickup`, `PaperLib.VehicleRouting.Node.isDropoff`,
  `PaperLib.VehicleRouting.Node.isRequest`, `PaperLib.VehicleRouting.Node.isStartDepot`,
  `PaperLib.VehicleRouting.Node.isEndDepot`, and `PaperLib.VehicleRouting.Node.isDepot`.
- **Simple paths, networks, plans, and feasibility**: `PaperLib.VehicleRouting.IsSimplePath`,
  `PaperLib.VehicleRouting.pathArcSum`, `PaperLib.VehicleRouting.VRPNetwork`,
  `PaperLib.VehicleRouting.RoutePlan`, `PaperLib.VehicleRouting.IsWellPosedNetwork`,
  `PaperLib.VehicleRouting.IsConsistentWindows`, `PaperLib.VehicleRouting.IsBalancedDemand`,
  `PaperLib.VehicleRouting.IsTriangleTravelTime`, `PaperLib.VehicleRouting.IsStandardArcDomain`,
  `PaperLib.VehicleRouting.HasBypassArcs`, `PaperLib.VehicleRouting.NoBypassArcs`,
  `PaperLib.VehicleRouting.standardArcDigraph`, `PaperLib.VehicleRouting.IsTimeFeasibleRoute`,
  `PaperLib.VehicleRouting.IsLoadFeasibleRoute`, `PaperLib.VehicleRouting.IsPathFeasible`,
  `PaperLib.VehicleRouting.routeDuration`, and `PaperLib.VehicleRouting.totalRouteDuration`.
- **Concrete PDPTW witnesses (`Fin 2` over `ℤ`)**: `PaperLib.VehicleRouting.benchmarkNetwork`,
  `PaperLib.VehicleRouting.benchmarkPlan`, `PaperLib.VehicleRouting.benchmarkTightCapNetwork`,
  `PaperLib.VehicleRouting.benchmarkNoBypassNetwork`, and
  `PaperLib.VehicleRouting.benchmarkSplitPlan`.

## Main results

- **Encodings and path equivalence**: `PaperLib.VehicleRouting.card_node`,
  `PaperLib.VehicleRouting.isSimplePath_iff_exists_arrowWalk_isPath`,
  `PaperLib.VehicleRouting.pathArcSum_nonneg`,
  `PaperLib.VehicleRouting.head_add_pathArcSum_le_getLast`, and
  `PaperLib.VehicleRouting.add_pathArcSum_le_of_isChain`.
- **Duration bounds and no-bypass obstruction**:
  `PaperLib.VehicleRouting.start_time_add_routeDuration_le_end_time`,
  `PaperLib.VehicleRouting.routeDuration_le_maxShift`,
  `PaperLib.VehicleRouting.totalRouteDuration_le_card_mul_maxShift`,
  `PaperLib.VehicleRouting.totalRouteDuration_le_card_mul_maxShift_int`,
  `PaperLib.VehicleRouting.exists_pickup_mem_of_noBypass`, and
  `PaperLib.VehicleRouting.not_exists_isPathFeasible_noBypass_of_card_lt`.
- **Concrete feasibility and sharpness theorems**:
  `PaperLib.VehicleRouting.benchmarkNetwork_properties`,
  `PaperLib.VehicleRouting.isPathFeasible_benchmarkPlan`,
  `PaperLib.VehicleRouting.not_exists_isLoadFeasibleRoute_benchmarkTightCapNetwork`,
  `PaperLib.VehicleRouting.not_isPathFeasible_benchmarkTightCapNetwork`,
  `PaperLib.VehicleRouting.isPathFeasible_benchmarkSplitPlan`, and
  `PaperLib.VehicleRouting.not_isPathFeasible_benchmarkNoBypassNetwork`.

## References

- Paolo Toth and Daniele Vigo, *Models, relaxations and exact approaches for the capacitated
  vehicle routing problem*, Discrete Applied Mathematics 123 (2002), 487–512,
  DOI `10.1016/s0166-218x(01)00351-1`.
- Gerardo Berbeglia, Jean-François Cordeau, Irina Gribkovskaia, and Gilbert Laporte, *Static
  pickup and delivery problems: a classification scheme and survey*, TOP 15 (2007), 1–31,
  DOI `10.1007/s11750-007-0009-0`.
- Jens Lysgaard, Adam N. Letchford, and Richard Eglese, *A new branch-and-cut algorithm for the
  capacitated vehicle routing problem*, Mathematical Programming 100 (2004), 423–445,
  DOI `10.1007/s10107-003-0481-8`.
-/

public section

namespace PaperLib.VehicleRouting

/-! ### Routing nodes, canonical equivalences, and Boolean node classifiers -/

/-- Nodes of a pickup-and-delivery vehicle routing network with request index type `R` and vehicle
index type `K`: pickup/dropoff nodes for each request and start/end depots for each vehicle. -/
inductive Node (R K : Type*) : Type _
  /-- Pickup node of request `r`. -/
  | pickup (r : R) : Node R K
  /-- Dropoff node of request `r`. -/
  | dropoff (r : R) : Node R K
  /-- Origin depot node of vehicle `k`. -/
  | startDepot (k : K) : Node R K
  /-- Destination depot node of vehicle `k`. -/
  | endDepot (k : K) : Node R K
  deriving DecidableEq

/-- Canonical equivalence between `Node R K` and the nested disjoint union `(R ⊕ R) ⊕ (K ⊕ K)`. -/
@[expose] def nodeSumEquiv (R K : Type*) : Node R K ≃ (R ⊕ R) ⊕ (K ⊕ K) where
  toFun
    | .pickup r => .inl (.inl r) | .dropoff r => .inl (.inr r)
    | .startDepot k => .inr (.inl k) | .endDepot k => .inr (.inr k)
  invFun
    | .inl (.inl r) => .pickup r | .inl (.inr r) => .dropoff r
    | .inr (.inl k) => .startDepot k | .inr (.inr k) => .endDepot k
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with (r | r) | (k | k) <;> rfl

section NodeSumSimp
variable {R K : Type*}
@[simp, grind =] lemma nodeSumEquiv_pickup (r : R) : nodeSumEquiv R K (.pickup r) = .inl (.inl r) :=
  rfl

@[simp, grind =] lemma nodeSumEquiv_dropoff (r : R) :
    nodeSumEquiv R K (.dropoff r) = .inl (.inr r) := rfl

@[simp, grind =] lemma nodeSumEquiv_startDepot (k : K) :
    nodeSumEquiv R K (.startDepot k) = .inr (.inl k) := rfl

@[simp, grind =] lemma nodeSumEquiv_endDepot (k : K) :
    nodeSumEquiv R K (.endDepot k) = .inr (.inr k) := rfl

@[simp, grind =] lemma nodeSumEquiv_symm_inl_inl (r : R) :
    (nodeSumEquiv R K).symm (.inl (.inl r)) = .pickup r := rfl

@[simp, grind =] lemma nodeSumEquiv_symm_inl_inr (r : R) :
    (nodeSumEquiv R K).symm (.inl (.inr r)) = .dropoff r := rfl

@[simp, grind =] lemma nodeSumEquiv_symm_inr_inl (k : K) :
    (nodeSumEquiv R K).symm (.inr (.inl k)) = .startDepot k := rfl

@[simp, grind =] lemma nodeSumEquiv_symm_inr_inr (k : K) :
    (nodeSumEquiv R K).symm (.inr (.inr k)) = .endDepot k := rfl
end NodeSumSimp

/-- Finite node set instance induced from `nodeSumEquiv` when `R` and `K` are finite. -/
instance instFintypeNode {R K : Type*} [Fintype R] [Fintype K] : Fintype (Node R K) :=
  Fintype.ofEquiv ((R ⊕ R) ⊕ (K ⊕ K)) (nodeSumEquiv R K).symm

/-- A routing network with `|R|` requests and `|K|` vehicles has `2 |R| + 2 |K|` nodes. -/
@[simp] theorem card_node (R K : Type*) [Fintype R] [Fintype K] :
    Fintype.card (Node R K) = 2 * Fintype.card R + 2 * Fintype.card K := by
  rw [Fintype.card_congr (nodeSumEquiv R K)]; simp only [Fintype.card_sum]; omega

/-- Standard block-indexed equivalence `Node (Fin n) (Fin m) ≃ Fin (2 * n + 2 * m)` mapping
`pickup i ↦ i`, `dropoff i ↦ n + i`, `startDepot k ↦ 2 * n + k`, `endDepot k ↦ 2 * n + m + k`. -/
@[expose] def nodeFinEquiv (n m : ℕ) : Node (Fin n) (Fin m) ≃ Fin (2 * n + 2 * m) where
  toFun
    | .pickup i => ⟨i.1, by omega⟩ | .dropoff i => ⟨n + i.1, by omega⟩
    | .startDepot k => ⟨2 * n + k.1, by omega⟩ | .endDepot k => ⟨2 * n + m + k.1, by omega⟩
  invFun x :=
    if h₁ : x.1 < n then .pickup ⟨x.1, h₁⟩
    else if h₂ : x.1 < 2 * n then .dropoff ⟨x.1 - n, by omega⟩
    else if h₃ : x.1 < 2 * n + m then .startDepot ⟨x.1 - 2 * n, by omega⟩
    else .endDepot ⟨x.1 - (2 * n + m), by omega⟩
  left_inv v := by
    rcases v with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨k, hk⟩ | ⟨k, hk⟩ <;> dsimp only <;> split_ifs <;>
      first | rfl | omega | (congr 1; ext; dsimp only; omega)
  right_inv x := by ext; dsimp only; split_ifs <;> dsimp only <;> omega

section NodeFinSimp
variable (n m : ℕ)
@[simp, grind =]
lemma nodeFinEquiv_pickup (i : Fin n) : nodeFinEquiv n m (.pickup i) = ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
lemma nodeFinEquiv_dropoff (i : Fin n) : nodeFinEquiv n m (.dropoff i) = ⟨n + i.1, by omega⟩ := rfl

@[simp, grind =] lemma nodeFinEquiv_startDepot (k : Fin m) :
    nodeFinEquiv n m (.startDepot k) = ⟨2 * n + k.1, by omega⟩ := rfl

@[simp, grind =] lemma nodeFinEquiv_endDepot (k : Fin m) :
    nodeFinEquiv n m (.endDepot k) = ⟨2 * n + m + k.1, by omega⟩ := rfl

@[simp] lemma nodeFinEquiv_symm_pickup {n m x : ℕ} (hx : x < n) (h : x < 2 * n + 2 * m) :
    (nodeFinEquiv n m).symm ⟨x, h⟩ = .pickup ⟨x, hx⟩ := (nodeFinEquiv n m).injective (by simp)

@[simp] lemma nodeFinEquiv_symm_dropoff {n m : ℕ} (i : Fin n) :
    (nodeFinEquiv n m).symm ⟨n + i.1, by omega⟩ = .dropoff i :=
  (nodeFinEquiv n m).symm_apply_apply (.dropoff i)

@[simp] lemma nodeFinEquiv_symm_startDepot {n m : ℕ} (k : Fin m) :
    (nodeFinEquiv n m).symm ⟨2 * n + k.1, by omega⟩ = .startDepot k :=
  (nodeFinEquiv n m).symm_apply_apply (.startDepot k)

@[simp] lemma nodeFinEquiv_symm_endDepot {n m : ℕ} (k : Fin m) :
    (nodeFinEquiv n m).symm ⟨2 * n + m + k.1, by omega⟩ = .endDepot k :=
  (nodeFinEquiv n m).symm_apply_apply (.endDepot k)
end NodeFinSimp

namespace Node
section Classifiers
variable {R K : Type*}

/-- Boolean test identifying pickup nodes `Node.pickup r`. -/
@[expose] def isPickup : Node R K → Bool | .pickup _ => true | _ => false

/-- Boolean test identifying dropoff nodes `Node.dropoff r`. -/
@[expose] def isDropoff : Node R K → Bool | .dropoff _ => true | _ => false

/-- Boolean test identifying customer request nodes (`pickup` or `dropoff`). -/
@[expose] def isRequest : Node R K → Bool | .pickup _ | .dropoff _ => true | _ => false

/-- Boolean test identifying origin depot nodes `Node.startDepot k`. -/
@[expose] def isStartDepot : Node R K → Bool | .startDepot _ => true | _ => false

/-- Boolean test identifying destination depot nodes `Node.endDepot k`. -/
@[expose] def isEndDepot : Node R K → Bool | .endDepot _ => true | _ => false

/-- Boolean test identifying depot nodes (`startDepot` or `endDepot`). -/
@[expose] def isDepot : Node R K → Bool | .startDepot _ | .endDepot _ => true | _ => false

@[simp, grind =] lemma isPickup_pickup (r : R) : isPickup (K := K) (pickup r) = true := rfl

@[simp, grind =] lemma isPickup_dropoff (r : R) : isPickup (K := K) (dropoff r) = false := rfl

@[simp, grind =] lemma isPickup_startDepot (k : K) : isPickup (R := R) (startDepot k) = false := rfl

@[simp, grind =] lemma isPickup_endDepot (k : K) : isPickup (R := R) (endDepot k) = false := rfl

@[simp, grind =] lemma isDropoff_pickup (r : R) : isDropoff (K := K) (pickup r) = false := rfl

@[simp, grind =] lemma isDropoff_dropoff (r : R) : isDropoff (K := K) (dropoff r) = true := rfl

@[simp, grind =] lemma isDropoff_startDepot (k : K) :
    isDropoff (R := R) (startDepot k) = false := rfl

@[simp, grind =] lemma isDropoff_endDepot (k : K) : isDropoff (R := R) (endDepot k) = false := rfl

@[simp, grind =] lemma isRequest_pickup (r : R) : isRequest (K := K) (pickup r) = true := rfl

@[simp, grind =] lemma isRequest_dropoff (r : R) : isRequest (K := K) (dropoff r) = true := rfl

@[simp, grind =] lemma isRequest_startDepot (k : K) :
    isRequest (R := R) (startDepot k) = false := rfl

@[simp, grind =] lemma isRequest_endDepot (k : K) : isRequest (R := R) (endDepot k) = false := rfl

@[simp, grind =] lemma isStartDepot_pickup (r : R) : isStartDepot (K := K) (pickup r) = false := rfl

@[simp, grind =] lemma isStartDepot_dropoff (r : R) :
    isStartDepot (K := K) (dropoff r) = false := rfl

@[simp, grind =] lemma isStartDepot_startDepot (k : K) :
    isStartDepot (R := R) (startDepot k) = true := rfl

@[simp, grind =] lemma isStartDepot_endDepot (k : K) :
    isStartDepot (R := R) (endDepot k) = false := rfl

@[simp, grind =] lemma isEndDepot_pickup (r : R) : isEndDepot (K := K) (pickup r) = false := rfl

@[simp, grind =] lemma isEndDepot_dropoff (r : R) : isEndDepot (K := K) (dropoff r) = false := rfl

@[simp, grind =] lemma isEndDepot_startDepot (k : K) :
    isEndDepot (R := R) (startDepot k) = false := rfl

@[simp, grind =] lemma isEndDepot_endDepot (k : K) : isEndDepot (R := R) (endDepot k) = true := rfl

@[simp, grind =] lemma isDepot_pickup (r : R) : isDepot (K := K) (pickup r) = false := rfl

@[simp, grind =] lemma isDepot_dropoff (r : R) : isDepot (K := K) (dropoff r) = false := rfl

@[simp, grind =] lemma isDepot_startDepot (k : K) : isDepot (R := R) (startDepot k) = true := rfl

@[simp, grind =] lemma isDepot_endDepot (k : K) : isDepot (R := R) (endDepot k) = true := rfl

/-- A node satisfies `isPickup` iff it has the form `Node.pickup r`. -/
theorem isPickup_eq_true_iff (v : Node R K) : v.isPickup = true ↔ ∃ r, v = .pickup r := by
  cases v <;> simp

/-- A node satisfies `isDropoff` iff it has the form `Node.dropoff r`. -/
theorem isDropoff_eq_true_iff (v : Node R K) : v.isDropoff = true ↔ ∃ r, v = .dropoff r := by
  cases v <;> simp

/-- A node satisfies `isRequest` iff it is either a pickup or a dropoff node. -/
theorem isRequest_eq_true_iff (v : Node R K) :
    v.isRequest = true ↔ (∃ r, v = .pickup r) ∨ (∃ r, v = .dropoff r) := by cases v <;> simp

/-- A node satisfies `isStartDepot` iff it has the form `Node.startDepot k`. -/
theorem isStartDepot_eq_true_iff (v : Node R K) :
    v.isStartDepot = true ↔ ∃ k, v = .startDepot k := by cases v <;> simp

/-- A node satisfies `isEndDepot` iff it has the form `Node.endDepot k`. -/
theorem isEndDepot_eq_true_iff (v : Node R K) :
    v.isEndDepot = true ↔ ∃ k, v = .endDepot k := by cases v <;> simp

/-- A node satisfies `isDepot` iff it is either a start depot or an end depot. -/
theorem isDepot_eq_true_iff (v : Node R K) :
    v.isDepot = true ↔ (∃ k, v = .startDepot k) ∨ (∃ k, v = .endDepot k) := by cases v <;> simp

/-- `isRequest` is the Boolean disjunction of `isPickup` and `isDropoff`. -/
theorem isRequest_eq_or (v : Node R K) : v.isRequest = (v.isPickup || v.isDropoff) := by
  cases v <;> rfl

/-- `isDepot` is the Boolean disjunction of `isStartDepot` and `isEndDepot`. -/
theorem isDepot_eq_or (v : Node R K) : v.isDepot = (v.isStartDepot || v.isEndDepot) := by
  cases v <;> rfl

/-- Request and depot nodes partition `Node R K`. -/
theorem isDepot_eq_not_isRequest (v : Node R K) : v.isDepot = !v.isRequest := by cases v <;> rfl

/-- A node is not an end depot iff it differs from `Node.endDepot k` for all `k`. -/
theorem not_isEndDepot_iff (v : Node R K) : ¬ v.isEndDepot ↔ ∀ k, v ≠ .endDepot k := by
  cases v <;> simp

/-- A node is not a start depot iff it differs from `Node.startDepot k` for all `k`. -/
theorem not_isStartDepot_iff (v : Node R K) : ¬ v.isStartDepot ↔ ∀ k, v ≠ .startDepot k := by
  cases v <;> simp

end Classifiers
end Node

/-! ### Simple directed paths and bridge to `TauCeti.ArrowWalk` -/

section SimplePath
variable {V : Type*}

/-- A list `P : List V` is a simple directed path from `u` to `v` in a digraph `D` when `P` is
nonempty, duplicate-free, forms a directed `D.Adj`-chain, starts at `u`, and ends at `v`. -/
@[expose] def IsSimplePath (D : Digraph V) (u v : V) (P : List V) : Prop :=
  P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧ P.head? = some u ∧ P.getLast? = some v

lemma isSimplePath_def (D : Digraph V) (u v : V) (P : List V) : IsSimplePath D u v P =
    (P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧ P.head? = some u ∧ P.getLast? = some v) := rfl

@[grind =] lemma isSimplePath_iff (D : Digraph V) (u v : V) (P : List V) :
    IsSimplePath D u v P ↔
      P ≠ [] ∧ P.Nodup ∧ P.IsChain D.Adj ∧ P.head? = some u ∧ P.getLast? = some v := Iff.rfl

namespace IsSimplePath
variable {D : Digraph V} {u v : V} {P : List V}
lemma ne_nil (h : IsSimplePath D u v P) : P ≠ [] := h.1

lemma nodup (h : IsSimplePath D u v P) : P.Nodup := h.2.1

lemma isChain (h : IsSimplePath D u v P) : P.IsChain D.Adj := h.2.2.1

lemma head? (h : IsSimplePath D u v P) : P.head? = some u := h.2.2.2.1

lemma getLast? (h : IsSimplePath D u v P) : P.getLast? = some v := h.2.2.2.2

/-- The start vertex `u` belongs to any simple path from `u` to `v`. -/
theorem start_mem (h : IsSimplePath D u v P) : u ∈ P := List.mem_of_head? h.head?

/-- The end vertex `v` belongs to any simple path from `u` to `v`. -/
theorem end_mem (h : IsSimplePath D u v P) : v ∈ P := List.mem_of_getLast? h.getLast?
end IsSimplePath

/-- Characterization of single-vertex simple paths. -/
lemma isSimplePath_singleton_iff (D : Digraph V) (u v x : V) :
    IsSimplePath D u v [x] ↔ x = u ∧ x = v := by simp [isSimplePath_iff]

/-- Characterization of two-vertex simple paths. -/
lemma isSimplePath_pair_iff (D : Digraph V) (u v x y : V) :
    IsSimplePath D u v [x, y] ↔ x ≠ y ∧ D.Adj x y ∧ x = u ∧ y = v := by simp [isSimplePath_iff]

/-- Equivalence between `IsSimplePath D u v P` and the existence of a simple directed walk
`p : TauCeti.ArrowWalk D.AdjHom u v` (`p.IsPath`) with vertex sequence `P`. -/
theorem isSimplePath_iff_exists_arrowWalk_isPath (D : Digraph V) (u v : V) (P : List V) :
    IsSimplePath D u v P ↔ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.IsPath ∧ p.vertices = P := by
  constructor
  · intro h
    let p := (D.arrowWalkEquiv u v).symm ⟨P, h.isChain, h.head?, h.getLast?⟩
    have hpv : p.vertices = P := Digraph.vertices_arrowWalkEquiv_symm_apply _
    exact ⟨p, by rw [TauCeti.ArrowWalk.isPath_def, hpv]; exact h.nodup, hpv⟩
  · rintro ⟨p, hp, rfl⟩
    have hq := (D.arrowWalkEquiv u v p).2
    rw [Digraph.arrowWalkEquiv_apply_coe] at hq
    rw [isSimplePath_iff]
    refine ⟨fun hnil ↦ ?_, (TauCeti.ArrowWalk.isPath_def p).mp hp, hq.1, hq.2.1, hq.2.2⟩
    simp [hnil] at hq
end SimplePath

/-! ### Weighted arc sums along vertex sequences and telescoping inequalities -/

section PathArcSum
variable {V τ : Type*} [AddCommMonoid τ]

/-- Sum of binary transition weights `w u v` along consecutive pairs of a vertex list `P`. -/
@[expose] def pathArcSum (w : V → V → τ) : List V → τ
  | [] | [_] => 0
  | u :: v :: rest => w u v + pathArcSum w (v :: rest)

@[simp, grind =] lemma pathArcSum_nil (w : V → V → τ) : pathArcSum w [] = 0 := rfl

@[simp, grind =] lemma pathArcSum_singleton (w : V → V → τ) (u : V) : pathArcSum w [u] = 0 := rfl

@[simp, grind =] lemma pathArcSum_cons_cons (w : V → V → τ) (u v : V) (rest : List V) :
    pathArcSum w (u :: v :: rest) = w u v + pathArcSum w (v :: rest) := rfl
end PathArcSum

section PathArcSumOrdered
variable {V τ : Type*} [AddCommMonoid τ] [Preorder τ] [IsOrderedAddMonoid τ]

/-- Nonnegativity of `pathArcSum w P` for globally nonnegative arc weights `0 ≤ w u v`. -/
theorem pathArcSum_nonneg {w : V → V → τ} (hw : ∀ u v, 0 ≤ w u v) (P : List V) :
    0 ≤ pathArcSum w P := by
  induction P with
  | nil => simp
  | cons u tail ih =>
    cases tail with | nil => simp | cons v _ => exact add_nonneg (hw u v) ih

/-- **Telescoping chain bound**: if `f a + w a b ≤ f b` holds along every consecutive pair of a
nonempty list `P`, then `f (P.head hne) + pathArcSum w P ≤ f (P.getLast hne)`. -/
theorem head_add_pathArcSum_le_getLast {f : V → τ} {w : V → V → τ} {P : List V} (hne : P ≠ [])
    (hchain : P.IsChain fun a b ↦ f a + w a b ≤ f b) :
    f (P.head hne) + pathArcSum w P ≤ f (P.getLast hne) := by
  induction P with
  | nil => exact absurd rfl hne
  | cons u tail ih =>
    cases tail with
    | nil => simp
    | cons v rest =>
      rw [List.isChain_cons_cons] at hchain
      have hne' : v :: rest ≠ [] := List.cons_ne_nil v rest
      calc f ((u :: v :: rest).head hne) + pathArcSum w (u :: v :: rest)
          = (f u + w u v) + pathArcSum w (v :: rest) := by simp [add_assoc]
        _ ≤ f v + pathArcSum w (v :: rest) := add_le_add_left hchain.1 _
        _ ≤ f ((v :: rest).getLast hne') := ih hne' hchain.2
        _ = f ((u :: v :: rest).getLast hne) := rfl

/-- Endpoint form of `head_add_pathArcSum_le_getLast` parameterized by `P.head? = some s` and
`P.getLast? = some t`. -/
theorem add_pathArcSum_le_of_isChain {f : V → τ} {w : V → V → τ} {P : List V} {s t : V}
    (hchain : P.IsChain fun a b ↦ f a + w a b ≤ f b)
    (hs : P.head? = some s) (ht : P.getLast? = some t) : f s + pathArcSum w P ≤ f t := by
  have hne : P ≠ [] := by intro hnil; simp [hnil] at hs
  have hs' : P.head hne = s := by rwa [List.head?_eq_some_head hne, Option.some.injEq] at hs
  have ht' : P.getLast hne = t := by
    rwa [List.getLast?_eq_some_getLast hne, Option.some.injEq] at ht
  rw [← hs', ← ht']; exact head_add_pathArcSum_le_getLast hne hchain
end PathArcSumOrdered

/-! ### Vehicle routing network and route plan carriers -/

/-- A pickup-and-delivery vehicle routing network with time windows, shift limit, integer node
demands, vehicle capacity, and admissible route start times over `R`, `K`, and time type `τ`. -/
@[ext] structure VRPNetwork (R K τ : Type*) where
  /-- Underlying directed graph on `Node R K`. -/
  graph : Digraph (Node R K)
  /-- Service duration incurred at each node. -/
  serviceTime : Node R K → τ
  /-- Directed travel time between pairs of nodes. -/
  travelTime : Node R K → Node R K → τ
  /-- Earliest admissible service start time at each node. -/
  winStart : Node R K → τ
  /-- Latest admissible service start time at each node. -/
  winEnd : Node R K → τ
  /-- Maximum total shift duration `time endDepot - time startDepot` per vehicle route. -/
  maxShift : τ
  /-- Net integer load change at each node (`> 0` at pickups, `< 0` at dropoffs, `0` at depots). -/
  demand : Node R K → ℤ
  /-- Maximum integer vehicle load capacity. -/
  capacity : ℤ
  /-- Admissible departure times at vehicle origin depots. -/
  startTimes : Set τ

/-- A multi-vehicle route plan assigning a node sequence to each vehicle `k : K`, together with
node service start times `time` and arrival vehicle loads `load`. -/
@[ext] structure RoutePlan (R K τ : Type*) where
  /-- Sequence of visited nodes for each vehicle `k : K`. -/
  routes : K → List (Node R K)
  /-- Service start time at each node. -/
  time : Node R K → τ
  /-- Vehicle load upon arriving at each node (prior to adding `demand`). -/
  load : Node R K → ℤ

/-! ### Network, arc-domain, and route feasibility predicates -/

section NetworkPredicates
variable {R K τ : Type*}

/-- A `VRPNetwork` is well-posed when service times, travel times, shift limit, and capacity are
nonnegative, pickup demands are positive, dropoff demands are negative, and depot demands vanish. -/
@[expose] def IsWellPosedNetwork [Zero τ] [LE τ] (N : VRPNetwork R K τ) : Prop :=
  (∀ v, 0 ≤ N.serviceTime v) ∧ (∀ u v, 0 ≤ N.travelTime u v) ∧ 0 ≤ N.maxShift ∧ 0 ≤ N.capacity ∧
    (∀ r, 0 < N.demand (.pickup r)) ∧ (∀ r, N.demand (.dropoff r) < 0) ∧
    (∀ k, N.demand (.startDepot k) = 0) ∧ ∀ k, N.demand (.endDepot k) = 0

lemma isWellPosedNetwork_def [Zero τ] [LE τ] (N : VRPNetwork R K τ) : IsWellPosedNetwork N =
    ((∀ v, 0 ≤ N.serviceTime v) ∧ (∀ u v, 0 ≤ N.travelTime u v) ∧ 0 ≤ N.maxShift ∧
      0 ≤ N.capacity ∧ (∀ r, 0 < N.demand (.pickup r)) ∧ (∀ r, N.demand (.dropoff r) < 0) ∧
      (∀ k, N.demand (.startDepot k) = 0) ∧ ∀ k, N.demand (.endDepot k) = 0) := rfl

@[grind =] lemma isWellPosedNetwork_iff [Zero τ] [LE τ] (N : VRPNetwork R K τ) :
    IsWellPosedNetwork N ↔ (∀ v, 0 ≤ N.serviceTime v) ∧ (∀ u v, 0 ≤ N.travelTime u v) ∧
      0 ≤ N.maxShift ∧ 0 ≤ N.capacity ∧ (∀ r, 0 < N.demand (.pickup r)) ∧
      (∀ r, N.demand (.dropoff r) < 0) ∧ (∀ k, N.demand (.startDepot k) = 0) ∧
      ∀ k, N.demand (.endDepot k) = 0 := Iff.rfl

/-- Time windows of `N` are consistent when every node window `[winStart v, winEnd v]` is nonempty
and every request's pickup window opens no later than its dropoff window closes. -/
@[expose] def IsConsistentWindows [LE τ] (N : VRPNetwork R K τ) : Prop :=
  (∀ v, N.winStart v ≤ N.winEnd v) ∧ ∀ r, N.winStart (.pickup r) ≤ N.winEnd (.dropoff r)

lemma isConsistentWindows_def [LE τ] (N : VRPNetwork R K τ) :
    IsConsistentWindows N = ((∀ v, N.winStart v ≤ N.winEnd v) ∧
      ∀ r, N.winStart (.pickup r) ≤ N.winEnd (.dropoff r)) := rfl

@[grind =] lemma isConsistentWindows_iff [LE τ] (N : VRPNetwork R K τ) :
    IsConsistentWindows N ↔ (∀ v, N.winStart v ≤ N.winEnd v) ∧
      ∀ r, N.winStart (.pickup r) ≤ N.winEnd (.dropoff r) := Iff.rfl

/-- Node demands are balanced when each dropoff demand negates its pickup demand and depot demands
vanish. -/
@[expose] def IsBalancedDemand (N : VRPNetwork R K τ) : Prop :=
  (∀ r, N.demand (.dropoff r) = -N.demand (.pickup r)) ∧
    (∀ k, N.demand (.startDepot k) = 0) ∧ ∀ k, N.demand (.endDepot k) = 0

lemma isBalancedDemand_def (N : VRPNetwork R K τ) :
    IsBalancedDemand N = ((∀ r, N.demand (.dropoff r) = -N.demand (.pickup r)) ∧
      (∀ k, N.demand (.startDepot k) = 0) ∧ ∀ k, N.demand (.endDepot k) = 0) := rfl

@[grind =] lemma isBalancedDemand_iff (N : VRPNetwork R K τ) :
    IsBalancedDemand N ↔ (∀ r, N.demand (.dropoff r) = -N.demand (.pickup r)) ∧
      (∀ k, N.demand (.startDepot k) = 0) ∧ ∀ k, N.demand (.endDepot k) = 0 := Iff.rfl

/-- Under `IsBalancedDemand N`, the pickup and dropoff demands of each request sum to zero. -/
theorem IsBalancedDemand.demand_pickup_add_dropoff {N : VRPNetwork R K τ}
    (h : IsBalancedDemand N) (r : R) : N.demand (.pickup r) + N.demand (.dropoff r) = 0 := by
  rw [h.1 r, add_neg_cancel]

/-- Travel times satisfy the directed triangle inequality. -/
@[expose] def IsTriangleTravelTime [Add τ] [LE τ] (N : VRPNetwork R K τ) : Prop :=
  ∀ u v w, N.travelTime u w ≤ N.travelTime u v + N.travelTime v w

lemma isTriangleTravelTime_def [Add τ] [LE τ] (N : VRPNetwork R K τ) :
    IsTriangleTravelTime N = (∀ u v w, N.travelTime u w ≤ N.travelTime u v + N.travelTime v w) :=
  rfl

@[grind =] lemma isTriangleTravelTime_iff [Add τ] [LE τ] (N : VRPNetwork R K τ) :
    IsTriangleTravelTime N ↔ ∀ u v w, N.travelTime u w ≤ N.travelTime u v + N.travelTime v w :=
  Iff.rfl

/-- A routing digraph `G` has a standard PDPTW arc domain when no arc leaves an end depot, no arc
enters a start depot, and any depot-to-depot bypass arc connects matching vehicle depots. -/
@[expose] def IsStandardArcDomain (G : Digraph (Node R K)) : Prop :=
  ∀ {u v}, G.Adj u v →
    ¬ u.isEndDepot ∧ ¬ v.isStartDepot ∧ ∀ k k', u = .startDepot k → v = .endDepot k' → k = k'

lemma isStandardArcDomain_def (G : Digraph (Node R K)) : IsStandardArcDomain G =
    (∀ {u v}, G.Adj u v → ¬ u.isEndDepot ∧ ¬ v.isStartDepot ∧
      ∀ k k', u = .startDepot k → v = .endDepot k' → k = k') := rfl

@[grind =] lemma isStandardArcDomain_iff (G : Digraph (Node R K)) : IsStandardArcDomain G ↔
    ∀ {u v}, G.Adj u v → ¬ u.isEndDepot ∧ ¬ v.isStartDepot ∧
      ∀ k k', u = .startDepot k → v = .endDepot k' → k = k' := Iff.rfl

/-- Every vehicle `k` has a direct empty-route bypass arc `startDepot k → endDepot k`. -/
@[expose] def HasBypassArcs (G : Digraph (Node R K)) : Prop :=
  ∀ k, G.Adj (.startDepot k) (.endDepot k)

lemma hasBypassArcs_def (G : Digraph (Node R K)) :
    HasBypassArcs G = (∀ k, G.Adj (.startDepot k) (.endDepot k)) := rfl

@[grind =] lemma hasBypassArcs_iff (G : Digraph (Node R K)) :
    HasBypassArcs G ↔ ∀ k, G.Adj (.startDepot k) (.endDepot k) := Iff.rfl

/-- No direct arc connects any `startDepot k` to any `endDepot k'`. -/
@[expose] def NoBypassArcs (G : Digraph (Node R K)) : Prop :=
  ∀ k k', ¬ G.Adj (.startDepot k) (.endDepot k')

lemma noBypassArcs_def (G : Digraph (Node R K)) :
    NoBypassArcs G = (∀ k k', ¬ G.Adj (.startDepot k) (.endDepot k')) := rfl

@[grind =] lemma noBypassArcs_iff (G : Digraph (Node R K)) :
    NoBypassArcs G ↔ ∀ k k', ¬ G.Adj (.startDepot k) (.endDepot k') := Iff.rfl

/-- Canonical loopless routing digraph on `Node R K` admitting all standard non-depot-violating
arcs and optionally including same-vehicle bypass arcs `startDepot k → endDepot k`. -/
@[expose] def standardArcDigraph (allowBypass : Bool) : Digraph (Node R K) where
  Adj u v := u ≠ v ∧ ¬ u.isEndDepot ∧ ¬ v.isStartDepot ∧
    ∀ k k', u = .startDepot k → v = .endDepot k' → allowBypass = true ∧ k = k'

@[simp, grind =] lemma standardArcDigraph_adj (allowBypass : Bool) (u v : Node R K) :
    (standardArcDigraph allowBypass).Adj u v ↔ u ≠ v ∧ ¬ u.isEndDepot ∧ ¬ v.isStartDepot ∧
      ∀ k k', u = .startDepot k → v = .endDepot k' → allowBypass = true ∧ k = k' := Iff.rfl

/-- `standardArcDigraph allowBypass` satisfies `IsStandardArcDomain` for both Boolean choices. -/
theorem isStandardArcDomain_standardArcDigraph (allowBypass : Bool) :
    IsStandardArcDomain (standardArcDigraph (R := R) (K := K) allowBypass) :=
  fun {_ _} h ↦ ⟨h.2.1, h.2.2.1, fun k k' hu hv ↦ (h.2.2.2 k k' hu hv).2⟩

/-- `standardArcDigraph true` contains every same-vehicle bypass arc `startDepot k → endDepot k`. -/
theorem hasBypassArcs_standardArcDigraph :
    HasBypassArcs (standardArcDigraph (R := R) (K := K) true) := by
  intro k; refine ⟨by simp, by simp, by simp, fun k₁ k₂ h₁ h₂ ↦ ⟨rfl, ?_⟩⟩; cases h₁; cases h₂; rfl

/-- `standardArcDigraph false` contains no depot-to-depot bypass arcs. -/
theorem noBypassArcs_standardArcDigraph :
    NoBypassArcs (standardArcDigraph (R := R) (K := K) false) :=
  fun k k' h ↦ Bool.false_ne_true (h.2.2.2 k k' rfl rfl).1
end NetworkPredicates

section RoutePredicates
variable {R K τ : Type*}

/-- Time feasibility of route `P` under schedule `time`: window membership, transition chains
`time u + serviceTime u + travelTime u v ≤ time v`, start time in `startTimes`, and shift bound. -/
@[expose] def IsTimeFeasibleRoute [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (P : List (Node R K)) (time : Node R K → τ) : Prop :=
  (∀ v ∈ P, N.winStart v ≤ time v ∧ time v ≤ N.winEnd v) ∧
    P.IsChain (fun u v ↦ time u + N.serviceTime u + N.travelTime u v ≤ time v) ∧
    (∀ s, P.head? = some s → time s ∈ N.startTimes) ∧
    ∀ s t, P.head? = some s → P.getLast? = some t → time t - time s ≤ N.maxShift

lemma isTimeFeasibleRoute_def [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (P : List (Node R K)) (time : Node R K → τ) :
    IsTimeFeasibleRoute N P time = ((∀ v ∈ P, N.winStart v ≤ time v ∧ time v ≤ N.winEnd v) ∧
      P.IsChain (fun u v ↦ time u + N.serviceTime u + N.travelTime u v ≤ time v) ∧
      (∀ s, P.head? = some s → time s ∈ N.startTimes) ∧
      ∀ s t, P.head? = some s → P.getLast? = some t → time t - time s ≤ N.maxShift) := rfl

@[grind =] lemma isTimeFeasibleRoute_iff [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (P : List (Node R K)) (time : Node R K → τ) :
    IsTimeFeasibleRoute N P time ↔ (∀ v ∈ P, N.winStart v ≤ time v ∧ time v ≤ N.winEnd v) ∧
      P.IsChain (fun u v ↦ time u + N.serviceTime u + N.travelTime u v ≤ time v) ∧
      (∀ s, P.head? = some s → time s ∈ N.startTimes) ∧
      ∀ s t, P.head? = some s → P.getLast? = some t → time t - time s ≤ N.maxShift := Iff.rfl

/-- Load feasibility of route `P` under arrival-load schedule `load`: loads in `[0, N.capacity]`,
zero initial load, and consecutive load transitions `load u + N.demand u = load v`. -/
@[expose] def IsLoadFeasibleRoute (N : VRPNetwork R K τ) (P : List (Node R K))
    (load : Node R K → ℤ) : Prop :=
  (∀ v ∈ P, 0 ≤ load v ∧ load v ≤ N.capacity) ∧
    (∀ s, P.head? = some s → load s = 0) ∧ P.IsChain (fun u v ↦ load u + N.demand u = load v)

lemma isLoadFeasibleRoute_def (N : VRPNetwork R K τ) (P : List (Node R K)) (load : Node R K → ℤ) :
    IsLoadFeasibleRoute N P load = ((∀ v ∈ P, 0 ≤ load v ∧ load v ≤ N.capacity) ∧
      (∀ s, P.head? = some s → load s = 0) ∧
      P.IsChain (fun u v ↦ load u + N.demand u = load v)) := rfl

@[grind =] lemma isLoadFeasibleRoute_iff (N : VRPNetwork R K τ) (P : List (Node R K))
    (load : Node R K → ℤ) : IsLoadFeasibleRoute N P load ↔
      (∀ v ∈ P, 0 ≤ load v ∧ load v ≤ N.capacity) ∧ (∀ s, P.head? = some s → load s = 0) ∧
        P.IsChain (fun u v ↦ load u + N.demand u = load v) := Iff.rfl

/-- Full multi-vehicle PDPTW path feasibility of `plan` on `N`: each vehicle `k` follows a
time-feasible, load-feasible simple `N.graph`-path `startDepot k → endDepot k`, request and depot
nodes belong to at most their assigned route, and each request's pickup and dropoff are paired on
the same vehicle with `pickup r` preceding `dropoff r` in both `idxOf` and `time`. -/
@[expose] def IsPathFeasible [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) : Prop :=
  (∀ k, IsSimplePath N.graph (.startDepot k) (.endDepot k) (plan.routes k)) ∧
    (∀ k, IsTimeFeasibleRoute N (plan.routes k) plan.time) ∧
    (∀ k, IsLoadFeasibleRoute N (plan.routes k) plan.load) ∧
    (∀ v, v.isRequest → ∀ k₁ k₂, v ∈ plan.routes k₁ → v ∈ plan.routes k₂ → k₁ = k₂) ∧
    (∀ k k', .startDepot k' ∈ plan.routes k → k' = k) ∧
    (∀ k k', .endDepot k' ∈ plan.routes k → k' = k) ∧ ∀ r k,
      (Node.pickup r ∈ plan.routes k ↔ Node.dropoff r ∈ plan.routes k) ∧
        (Node.pickup r ∈ plan.routes k →
          (plan.routes k).idxOf (.pickup r) < (plan.routes k).idxOf (.dropoff r) ∧
            plan.time (.pickup r) ≤ plan.time (.dropoff r))

lemma isPathFeasible_def [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) : IsPathFeasible N plan =
    ((∀ k, IsSimplePath N.graph (.startDepot k) (.endDepot k) (plan.routes k)) ∧
      (∀ k, IsTimeFeasibleRoute N (plan.routes k) plan.time) ∧
      (∀ k, IsLoadFeasibleRoute N (plan.routes k) plan.load) ∧
      (∀ v, v.isRequest → ∀ k₁ k₂, v ∈ plan.routes k₁ → v ∈ plan.routes k₂ → k₁ = k₂) ∧
      (∀ k k', .startDepot k' ∈ plan.routes k → k' = k) ∧
      (∀ k k', .endDepot k' ∈ plan.routes k → k' = k) ∧ ∀ r k,
        (Node.pickup r ∈ plan.routes k ↔ Node.dropoff r ∈ plan.routes k) ∧
          (Node.pickup r ∈ plan.routes k →
            (plan.routes k).idxOf (.pickup r) < (plan.routes k).idxOf (.dropoff r) ∧
              plan.time (.pickup r) ≤ plan.time (.dropoff r))) := rfl

@[grind =] lemma isPathFeasible_iff [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
    (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) : IsPathFeasible N plan ↔
    (∀ k, IsSimplePath N.graph (.startDepot k) (.endDepot k) (plan.routes k)) ∧
      (∀ k, IsTimeFeasibleRoute N (plan.routes k) plan.time) ∧
      (∀ k, IsLoadFeasibleRoute N (plan.routes k) plan.load) ∧
      (∀ v, v.isRequest → ∀ k₁ k₂, v ∈ plan.routes k₁ → v ∈ plan.routes k₂ → k₁ = k₂) ∧
      (∀ k k', .startDepot k' ∈ plan.routes k → k' = k) ∧
      (∀ k k', .endDepot k' ∈ plan.routes k → k' = k) ∧ ∀ r k,
        (Node.pickup r ∈ plan.routes k ↔ Node.dropoff r ∈ plan.routes k) ∧
          (Node.pickup r ∈ plan.routes k →
            (plan.routes k).idxOf (.pickup r) < (plan.routes k).idxOf (.dropoff r) ∧
              plan.time (.pickup r) ≤ plan.time (.dropoff r)) := Iff.rfl

namespace IsPathFeasible
variable [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]
  {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}

lemma simplePath (h : IsPathFeasible N plan) (k : K) :
    IsSimplePath N.graph (.startDepot k) (.endDepot k) (plan.routes k) := h.1 k

lemma timeFeasible (h : IsPathFeasible N plan) (k : K) :
    IsTimeFeasibleRoute N (plan.routes k) plan.time := h.2.1 k

lemma loadFeasible (h : IsPathFeasible N plan) (k : K) :
    IsLoadFeasibleRoute N (plan.routes k) plan.load := h.2.2.1 k

lemma pickup_mem_iff_dropoff_mem (h : IsPathFeasible N plan) (r : R) (k : K) :
    Node.pickup r ∈ plan.routes k ↔ Node.dropoff r ∈ plan.routes k := (h.2.2.2.2.2.2 r k).1

lemma idxOf_pickup_lt_idxOf_dropoff (h : IsPathFeasible N plan) {r : R} {k : K}
    (hr : Node.pickup r ∈ plan.routes k) :
    (plan.routes k).idxOf (.pickup r) < (plan.routes k).idxOf (.dropoff r) :=
  ((h.2.2.2.2.2.2 r k).2 hr).1

lemma time_pickup_le_time_dropoff (h : IsPathFeasible N plan) {r : R} {k : K}
    (hr : Node.pickup r ∈ plan.routes k) :
    plan.time (.pickup r) ≤ plan.time (.dropoff r) := ((h.2.2.2.2.2.2 r k).2 hr).2

/-- Under `IsPathFeasible`, every node `v : Node R K` belongs to at most one vehicle route. -/
theorem eq_of_mem_routes (h : IsPathFeasible N plan) {v : Node R K} {k₁ k₂ : K}
    (h₁ : v ∈ plan.routes k₁) (h₂ : v ∈ plan.routes k₂) : k₁ = k₂ := by
  cases v with
  | pickup r => exact h.2.2.2.1 (.pickup r) rfl k₁ k₂ h₁ h₂
  | dropoff r => exact h.2.2.2.1 (.dropoff r) rfl k₁ k₂ h₁ h₂
  | startDepot k => exact (h.2.2.2.2.1 k₁ k h₁).symm.trans (h.2.2.2.2.1 k₂ k h₂)
  | endDepot k => exact (h.2.2.2.2.2.1 k₁ k h₁).symm.trans (h.2.2.2.2.2.1 k₂ k h₂)
end IsPathFeasible
end RoutePredicates

/-! ### Route duration, shift-bound telescoping, and `NoBypassArcs` cardinality obstruction -/

section RouteDurationMonoid
variable {R K τ : Type*} [AddCommMonoid τ]

/-- Active service-plus-travel duration accumulated along consecutive arcs of a route `P`. -/
@[expose] def routeDuration (N : VRPNetwork R K τ) (P : List (Node R K)) : τ :=
  pathArcSum (fun u v ↦ N.serviceTime u + N.travelTime u v) P

lemma routeDuration_def (N : VRPNetwork R K τ) (P : List (Node R K)) :
    routeDuration N P = pathArcSum (fun u v ↦ N.serviceTime u + N.travelTime u v) P := rfl

@[simp, grind =] lemma routeDuration_nil (N : VRPNetwork R K τ) : routeDuration N [] = 0 := rfl

@[simp, grind =] lemma routeDuration_singleton (N : VRPNetwork R K τ) (v : Node R K) :
    routeDuration N [v] = 0 := rfl

@[simp, grind =] lemma routeDuration_cons_cons (N : VRPNetwork R K τ)
    (u v : Node R K) (rest : List (Node R K)) : routeDuration N (u :: v :: rest) =
      (N.serviceTime u + N.travelTime u v) + routeDuration N (v :: rest) := rfl

/-- Fleet-wide sum of active route durations across all vehicles `k : K`. -/
@[expose] def totalRouteDuration [Fintype K] (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) : τ :=
  ∑ k : K, routeDuration N (plan.routes k)

lemma totalRouteDuration_def [Fintype K] (N : VRPNetwork R K τ) (plan : RoutePlan R K τ) :
    totalRouteDuration N plan = ∑ k : K, routeDuration N (plan.routes k) := rfl

/-- Under `IsWellPosedNetwork N`, every route has nonnegative `routeDuration`. -/
theorem routeDuration_nonneg [Preorder τ] [IsOrderedAddMonoid τ] {N : VRPNetwork R K τ}
    (hN : IsWellPosedNetwork N) (P : List (Node R K)) : 0 ≤ routeDuration N P :=
  pathArcSum_nonneg (fun u v ↦ add_nonneg (hN.1 u) (hN.2.1 u v)) P

/-- Under `IsWellPosedNetwork N`, `totalRouteDuration N plan` is nonnegative. -/
theorem totalRouteDuration_nonneg [Fintype K] [Preorder τ] [IsOrderedAddMonoid τ]
    {N : VRPNetwork R K τ} (hN : IsWellPosedNetwork N) (plan : RoutePlan R K τ) :
    0 ≤ totalRouteDuration N plan :=
  Finset.sum_nonneg fun k _ ↦ routeDuration_nonneg hN (plan.routes k)
end RouteDurationMonoid

section RouteDurationGroup
variable {R K τ : Type*} [AddCommGroup τ] [Preorder τ] [IsOrderedAddMonoid τ]

/-- Along any time-feasible simple path from `u` to `v`, `time u + routeDuration N P ≤ time v`. -/
theorem start_time_add_routeDuration_le_end_time {N : VRPNetwork R K τ} {u v : Node R K}
    {P : List (Node R K)} {time : Node R K → τ} (hp : IsSimplePath N.graph u v P)
    (ht : IsTimeFeasibleRoute N P time) : time u + routeDuration N P ≤ time v :=
  add_pathArcSum_le_of_isChain (ht.2.1.imp fun _ _ hab ↦ by rwa [← add_assoc]) hp.head? hp.getLast?

/-- **Route shift-duration bound**: for any simple path `P` satisfying `IsTimeFeasibleRoute`, its
accumulated service-plus-travel duration `routeDuration N P` is at most `N.maxShift`. -/
theorem routeDuration_le_maxShift {N : VRPNetwork R K τ} {u v : Node R K} {P : List (Node R K)}
    {time : Node R K → τ} (hp : IsSimplePath N.graph u v P)
    (ht : IsTimeFeasibleRoute N P time) : routeDuration N P ≤ N.maxShift :=
  (le_sub_iff_add_le'.mpr (start_time_add_routeDuration_le_end_time hp ht)).trans
    (ht.2.2.2 u v hp.head? hp.getLast?)

/-- Every vehicle route in a path-feasible plan has `routeDuration` at most `N.maxShift`. -/
theorem IsPathFeasible.routeDuration_le_maxShift [DecidableEq R] [DecidableEq K]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (h : IsPathFeasible N plan) (k : K) :
    routeDuration N (plan.routes k) ≤ N.maxShift :=
  PaperLib.VehicleRouting.routeDuration_le_maxShift (h.simplePath k) (h.timeFeasible k)

/-- **Fleet-wide total duration bound**: for any path-feasible plan on a finite fleet `K`, the sum
of route durations across all vehicles is at most `|K| • N.maxShift`. -/
theorem totalRouteDuration_le_card_mul_maxShift [Fintype K] [DecidableEq R] [DecidableEq K]
    {N : VRPNetwork R K τ} {plan : RoutePlan R K τ} (h : IsPathFeasible N plan) :
    totalRouteDuration N plan ≤ Fintype.card K • N.maxShift := by
  calc totalRouteDuration N plan = ∑ k : K, routeDuration N (plan.routes k) := rfl
    _ ≤ ∑ _k : K, N.maxShift := Finset.sum_le_sum fun k _ ↦ h.routeDuration_le_maxShift k
    _ = Fintype.card K • N.maxShift := by simp
end RouteDurationGroup

/-- Integer-time (`τ = ℤ`) specialization of `totalRouteDuration_le_card_mul_maxShift`. -/
theorem totalRouteDuration_le_card_mul_maxShift_int {R K : Type*} [Fintype K]
    [DecidableEq R] [DecidableEq K] {N : VRPNetwork R K ℤ} {plan : RoutePlan R K ℤ}
    (h : IsPathFeasible N plan) :
    totalRouteDuration N plan ≤ (Fintype.card K : ℤ) * N.maxShift := by
  simpa [nsmul_eq_mul] using totalRouteDuration_le_card_mul_maxShift h

section NoBypassObstruction
variable {R K τ : Type*} [DecidableEq R] [DecidableEq K] [Add τ] [Sub τ] [LE τ]

/-- Under `IsStandardArcDomain` and `NoBypassArcs`, every vehicle route in a path-feasible plan
must visit at least one request pickup node. -/
theorem exists_pickup_mem_of_noBypass {N : VRPNetwork R K τ} {plan : RoutePlan R K τ}
    (hStd : IsStandardArcDomain N.graph) (hNo : NoBypassArcs N.graph)
    (hfeas : IsPathFeasible N plan) (k : K) : ∃ r : R, Node.pickup r ∈ plan.routes k := by
  have hp := hfeas.simplePath k
  have hhead := hp.head?; have hlast := hp.getLast?; have hchain := hp.isChain
  match hP : plan.routes k with
  | [] => simp [hP] at hhead
  | [u] =>
    simp only [hP, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
    cases hhead.symm.trans hlast
  | u :: v :: rest =>
    rw [hP, List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [hP, List.isChain_cons_cons] at hchain
    cases v with
    | pickup r => exact ⟨r, by simp⟩
    | dropoff r =>
      have hp_mem := (hfeas.pickup_mem_iff_dropoff_mem r k).mpr (by simp [hP])
      rw [hP] at hp_mem; exact ⟨r, hp_mem⟩
    | startDepot k' => exact absurd rfl (hStd hchain.1).2.1
    | endDepot k' => exact absurd hchain.1 (hNo k k')

/-- **No-bypass cardinality obstruction**: if `N.graph` has a standard arc domain with no
empty-route bypass arcs and `|R| < |K|`, then no path-feasible route plan exists. -/
theorem not_exists_isPathFeasible_noBypass_of_card_lt [Fintype R] [Fintype K]
    {N : VRPNetwork R K τ} (hStd : IsStandardArcDomain N.graph) (hNo : NoBypassArcs N.graph)
    (hcard : Fintype.card R < Fintype.card K) :
    ¬ ∃ plan : RoutePlan R K τ, IsPathFeasible N plan := by
  rintro ⟨plan, hfeas⟩
  have hex : ∀ k : K, ∃ r : R, Node.pickup r ∈ plan.routes k :=
    exists_pickup_mem_of_noBypass hStd hNo hfeas
  let f : K → R := fun k ↦ (hex k).choose
  have hf : ∀ k : K, Node.pickup (f k) ∈ plan.routes k := fun k ↦ (hex k).choose_spec
  have hinj : Function.Injective f := fun k₁ k₂ hfk ↦
    hfeas.eq_of_mem_routes (hf k₁) (hfk ▸ hf k₂)
  exact absurd (Fintype.card_le_of_injective f hinj) (by omega)
end NoBypassObstruction

/-! ### Concrete PDPTW benchmark network and witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Concrete two-request, two-vehicle PDPTW network over `ℤ` with unit request service times,
metric travel time `2`, capacity `2`, shift limit `20`, and bypass arcs enabled. -/
@[expose] def benchmarkNetwork : VRPNetwork (Fin 2) (Fin 2) ℤ where
  graph := standardArcDigraph true
  serviceTime | .pickup _ | .dropoff _ => 1 | _ => 0
  travelTime u v := if u = v then 0 else 2
  winStart | .pickup 1 => 7 | .dropoff 0 => 8 | .dropoff 1 => 10 | _ => 0
  winEnd | .pickup 0 => 5 | .pickup 1 => 10 | .dropoff 0 => 12 | .dropoff 1 => 16 | _ => 20
  maxShift := 20
  demand | .pickup _ => 1 | .dropoff _ => -1 | _ => 0
  capacity := 2
  startTimes := {0}

/-- Concrete PDPTW plan on `benchmarkNetwork`: vehicle `0` serves both requests with overlapping
rides and `2`-unit wait before `pickup 1`; vehicle `1` uses `startDepot 1 → endDepot 1`. -/
@[expose] def benchmarkPlan : RoutePlan (Fin 2) (Fin 2) ℤ where
  routes
    | 0 => [.startDepot 0, .pickup 0, .pickup 1, .dropoff 0, .dropoff 1, .endDepot 0]
    | 1 => [.startDepot 1, .endDepot 1]
  time
    | .pickup 0 | .endDepot 1 => 2 | .pickup 1 => 7 | .dropoff 0 => 10
    | .dropoff 1 => 13 | .endDepot 0 => 16 | _ => 0
  load | .pickup 1 | .dropoff 1 => 1 | .dropoff 0 => 2 | _ => 0

/-- `benchmarkNetwork` satisfies well-posedness, window consistency, balanced demand, triangle
inequality, standard arc domain, and bypass arcs. -/
theorem benchmarkNetwork_properties :
    IsWellPosedNetwork benchmarkNetwork ∧ IsConsistentWindows benchmarkNetwork ∧
      IsBalancedDemand benchmarkNetwork ∧ IsTriangleTravelTime benchmarkNetwork ∧
      IsStandardArcDomain benchmarkNetwork.graph ∧ HasBypassArcs benchmarkNetwork.graph :=
  ⟨by rw [isWellPosedNetwork_iff]; decide, by rw [isConsistentWindows_iff]; decide,
    by rw [isBalancedDemand_iff]; decide, by rw [isTriangleTravelTime_iff]; decide,
    isStandardArcDomain_standardArcDigraph true, hasBypassArcs_standardArcDigraph⟩

/-- Positive non-vacuity witness: `benchmarkPlan` is path-feasible on `benchmarkNetwork`, serves
both requests, has strict waiting slack `5 < 7`, and satisfies `totalRouteDuration = 16 ≤ 40`. -/
theorem isPathFeasible_benchmarkPlan :
    IsPathFeasible benchmarkNetwork benchmarkPlan ∧
      (∀ r, ∃ k, Node.pickup r ∈ benchmarkPlan.routes k) ∧
      benchmarkPlan.time (.pickup 0) + benchmarkNetwork.serviceTime (.pickup 0) +
        benchmarkNetwork.travelTime (.pickup 0) (.pickup 1) < benchmarkPlan.time (.pickup 1) ∧
      routeDuration benchmarkNetwork (benchmarkPlan.routes 0) = 14 ∧
      totalRouteDuration benchmarkNetwork benchmarkPlan = 16 := by
  refine ⟨?_, by decide, by decide, by decide, ?_⟩
  · rw [isPathFeasible_iff]
    refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, by decide, by decide, by decide, by decide⟩
    · rw [isSimplePath_iff]; fin_cases k <;> simp [benchmarkNetwork, benchmarkPlan]
    · rw [isTimeFeasibleRoute_iff]; fin_cases k <;> simp [benchmarkNetwork, benchmarkPlan]
    · rw [isLoadFeasibleRoute_iff]; fin_cases k <;> simp [benchmarkNetwork, benchmarkPlan]
  · have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [totalRouteDuration_def, huniv, Finset.sum_pair (by decide)]; decide

/-- Variant of `benchmarkNetwork` with tightened vehicle capacity `1` instead of `2`. -/
@[expose] def benchmarkTightCapNetwork : VRPNetwork (Fin 2) (Fin 2) ℤ :=
  { benchmarkNetwork with capacity := 1 }

/-- No arrival-load assignment `load` can make the overlapping route `benchmarkPlan.routes 0`
load-feasible on `benchmarkTightCapNetwork` at capacity `1`. -/
theorem not_exists_isLoadFeasibleRoute_benchmarkTightCapNetwork :
    ¬ ∃ load, IsLoadFeasibleRoute benchmarkTightCapNetwork (benchmarkPlan.routes 0) load := by
  rintro ⟨load, hbounds, hhead, hchain⟩
  have hs : load (.startDepot 0) = 0 := hhead (.startDepot 0) rfl
  have hcap : load (.dropoff 0) ≤ 1 := (hbounds (.dropoff 0) (by decide)).2
  simp only [benchmarkPlan, benchmarkTightCapNetwork, benchmarkNetwork,
    List.isChain_cons_cons, List.isChain_singleton, and_true] at hchain
  linarith [hchain.1, hchain.2.1, hchain.2.2.1]

/-- Negative capacity witness: `benchmarkTightCapNetwork` remains well-posed, yet `benchmarkPlan`
violates `IsPathFeasible` at capacity `1`. -/
theorem not_isPathFeasible_benchmarkTightCapNetwork :
    IsWellPosedNetwork benchmarkTightCapNetwork ∧
      ¬ IsPathFeasible benchmarkTightCapNetwork benchmarkPlan :=
  ⟨by rw [isWellPosedNetwork_iff]; decide, fun hfeas ↦
    not_exists_isLoadFeasibleRoute_benchmarkTightCapNetwork ⟨_, hfeas.loadFeasible 0⟩⟩

/-- Variant of `benchmarkNetwork` with bypass arcs removed (`standardArcDigraph false`). -/
@[expose] def benchmarkNoBypassNetwork : VRPNetwork (Fin 2) (Fin 2) ℤ :=
  { benchmarkNetwork with graph := standardArcDigraph false }

/-- Split two-vehicle plan on `benchmarkNoBypassNetwork` serving one request per vehicle. -/
@[expose] def benchmarkSplitPlan : RoutePlan (Fin 2) (Fin 2) ℤ where
  routes
    | 0 => [.startDepot 0, .pickup 0, .dropoff 0, .endDepot 0]
    | 1 => [.startDepot 1, .pickup 1, .dropoff 1, .endDepot 1]
  time
    | .pickup 0 => 2 | .dropoff 0 => 8 | .endDepot 0 => 11
    | .pickup 1 => 7 | .dropoff 1 => 10 | .endDepot 1 => 13 | _ => 0
  load | .dropoff _ => 1 | _ => 0

/-- At `|R| = |K| = 2`, `benchmarkSplitPlan` is path-feasible on `benchmarkNoBypassNetwork`,
showing sharpness of `|R| < |K|` in `not_exists_isPathFeasible_noBypass_of_card_lt`. -/
theorem isPathFeasible_benchmarkSplitPlan :
    IsPathFeasible benchmarkNoBypassNetwork benchmarkSplitPlan := by
  rw [isPathFeasible_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, by decide, by decide, by decide, by decide⟩
  · rw [isSimplePath_iff]
    fin_cases k <;> simp [benchmarkNoBypassNetwork, benchmarkNetwork, benchmarkSplitPlan]
  · rw [isTimeFeasibleRoute_iff]
    fin_cases k <;> simp [benchmarkNoBypassNetwork, benchmarkNetwork, benchmarkSplitPlan]
  · rw [isLoadFeasibleRoute_iff]
    fin_cases k <;> simp [benchmarkNoBypassNetwork, benchmarkNetwork, benchmarkSplitPlan]

/-- Negative `NoBypassArcs` witness: `benchmarkPlan` is infeasible on `benchmarkNoBypassNetwork`,
and for `Fin 1` request / `Fin 2` vehicles no path-feasible plan exists without bypass arcs. -/
theorem not_isPathFeasible_benchmarkNoBypassNetwork :
    NoBypassArcs benchmarkNoBypassNetwork.graph ∧
      ¬ IsPathFeasible benchmarkNoBypassNetwork benchmarkPlan ∧
      ∀ N : VRPNetwork (Fin 1) (Fin 2) ℤ,
        IsStandardArcDomain N.graph → NoBypassArcs N.graph → ¬ ∃ plan, IsPathFeasible N plan := by
  refine ⟨noBypassArcs_standardArcDigraph, fun hfeas ↦ ?_, fun N hStd hNo ↦
    not_exists_isPathFeasible_noBypass_of_card_lt hStd hNo (by simp)⟩
  have hp1 := (hfeas.simplePath 1).isChain
  simp [benchmarkPlan, benchmarkNoBypassNetwork] at hp1

end Witnesses
end PaperLib.VehicleRouting
