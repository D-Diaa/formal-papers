/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge
public import TauCeti.Combinatorics.Network.AugmentingPath
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.Residual
public import TauCeti.Combinatorics.Network.ShortestAugmentation

/-!
# Integer Maximum Flows and Minimum Cuts on Directed Multigraphs

This module develops integer-valued $s$-$t$ network flows on finite `DirectedMultigraph`s with
natural-number arc capacities, bridging the concrete multigraph interface of
`DirectedMultigraphBridge` with the quiver-flow theory of `TauCeti.Combinatorics.Network`.

## Main definitions

- `DirectedMultigraph.cutArcs`: the finset of arcs from a vertex set `P` to a vertex set `Q`.
- `DirectedMultigraph.cutWeightSum`: total arc weight across `D.cutArcs P Q`.
- `DirectedMultigraph.inflow`, `DirectedMultigraph.outflow`: total incoming and outgoing arc
  weights at a vertex.
- `DirectedMultigraph.IsIntFlow`: integer-valued $s$-$t$ flow predicate (`f e ≤ cap e` and flow
  conservation at every vertex `v ≠ s, t`).
- `DirectedMultigraph.intFlowValue`: net flow leaving the source `s`.
- `DirectedMultigraph.ResidualEdge`, `DirectedMultigraph.residualMultidigraph`: the residual
  directed multigraph of an integer flow `f` with respect to capacities `cap`.
- `DirectedMultigraph.IsIntFlow.toBoundedFlow`, `DirectedMultigraph.ofBoundedFlow`:
  value-preserving conversions between `IsIntFlow` and `TauCeti.BoundedFlow` over `ℤ`.

## Main results

- `DirectedMultigraph.IsIntFlow.value_eq_sink`: net flow leaving `s` equals net flow entering `t`.
- `DirectedMultigraph.cutWeightSum_sub_rev`: cut divergence identity over any vertex set `S`.
- `DirectedMultigraph.IsIntFlow.value_eq_cut_sub`: flow value equals forward minus backward flow
  across any $s$-$t$ cut.
- `DirectedMultigraph.IsIntFlow.value_le_cutCapacity`: weak max-flow min-cut duality.
- `DirectedMultigraph.IsIntFlow.value_eq_cutCapacity_iff`: complementary slackness at an $s$-$t$
  cut.
- `DirectedMultigraph.residualMultidigraph_reaches_iff_positiveReachable`: reachability in
  `D.residualMultidigraph cap f` coincides with `TauCeti.PositiveReachable` on the residual
  capacity assignment.
- `DirectedMultigraph.IsIntFlow.exists_strictly_larger_of_residual_reaches`,
  `DirectedMultigraph.IsIntFlow.isMax_and_exists_cut_of_not_residual_reaches`,
  `DirectedMultigraph.IsIntFlow.tfae_isMaximum`: augmenting-path characterization of maximum
  integer flows.
- `DirectedMultigraph.exists_intFlow_eq_cutCapacity`, `DirectedMultigraph.maxFlow_eq_minCut`:
  integral max-flow min-cut theorem on finite directed multigraphs (proved under standard Lean
  axioms).
-/

@[expose] public section

open Finset

namespace DirectedMultigraph

/-! ### Cut Arcs, Inflow, Outflow, and Integer Flows -/

section Definitions

variable {V E : Type*}

/-- The finset of arcs of `D` with source in `P` and target in `Q`. -/
def cutArcs [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) (P Q : Finset V) :
    Finset E :=
  Finset.univ.filter fun e ↦ D.src e ∈ P ∧ D.tgt e ∈ Q

theorem cutArcs_def [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) (P Q : Finset V) :
    D.cutArcs P Q = Finset.univ.filter fun e ↦ D.src e ∈ P ∧ D.tgt e ∈ Q := rfl

@[simp, grind =]
theorem mem_cutArcs [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (P Q : Finset V) (e : E) :
    e ∈ D.cutArcs P Q ↔ D.src e ∈ P ∧ D.tgt e ∈ Q := by
  simp [cutArcs_def]

/-- Total weight of arcs of `D` with source in `P` and target in `Q`. -/
def cutWeightSum [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (w : E → M) (P Q : Finset V) : M :=
  ∑ e ∈ D.cutArcs P Q, w e

theorem cutWeightSum_def [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (w : E → M) (P Q : Finset V) :
    D.cutWeightSum w P Q = ∑ e ∈ D.cutArcs P Q, w e := rfl

@[simp]
theorem cutWeightSum_zero [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (P Q : Finset V) :
    D.cutWeightSum (0 : E → M) P Q = 0 := by
  simp [cutWeightSum_def]

/-- `TauCeti.arrowSum` of `D.toAssignment w` from `P` to `Q` equals `D.cutWeightSum w P Q`. -/
theorem arrowSum_toAssignment_eq_cutWeightSum [Fintype E] [DecidableEq V] {M : Type*}
    [AddCommMonoid M] (D : DirectedMultigraph V E) (w : E → M) (P Q : Finset V) :
    TauCeti.arrowSum (D.toAssignment w) P Q = D.cutWeightSum w P Q := by
  rw [arrowSum_toAssignment, cutWeightSum_def, cutArcs_def]

/-- Total weight of arcs of `D` entering vertex `v`. -/
def inflow [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (f : E → M) (v : V) : M :=
  ∑ e ∈ D.inEdges v, f e

theorem inflow_def [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (f : E → M) (v : V) :
    D.inflow f v = ∑ e ∈ D.inEdges v, f e := rfl

@[simp]
theorem inflow_zero [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (v : V) :
    D.inflow (0 : E → M) v = 0 := by
  simp [inflow_def]

/-- Total weight of arcs of `D` leaving vertex `v`. -/
def outflow [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (f : E → M) (v : V) : M :=
  ∑ e ∈ D.outEdges v, f e

theorem outflow_def [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (f : E → M) (v : V) :
    D.outflow f v = ∑ e ∈ D.outEdges v, f e := rfl

@[simp]
theorem outflow_zero [Fintype E] [DecidableEq V] {M : Type*} [AddCommMonoid M]
    (D : DirectedMultigraph V E) (v : V) :
    D.outflow (0 : E → M) v = 0 := by
  simp [outflow_def]

/-- An integer-valued $s$-$t$ flow on `D` with capacity function `cap : E → ℕ` is an assignment
`f : E → ℕ` bounded above by `cap` and satisfying flow conservation at every internal vertex. -/
def IsIntFlow [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (s t : V) (cap f : E → ℕ) : Prop :=
  (∀ e, f e ≤ cap e) ∧ ∀ v, v ≠ s → v ≠ t → D.inflow f v = D.outflow f v

theorem isIntFlow_def [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (s t : V) (cap f : E → ℕ) :
    D.IsIntFlow s t cap f ↔
      (∀ e, f e ≤ cap e) ∧ ∀ v, v ≠ s → v ≠ t → D.inflow f v = D.outflow f v := Iff.rfl

/-- Capacity bound extracted from `D.IsIntFlow s t cap f`. -/
theorem IsIntFlow.le_cap [Fintype E] [DecidableEq V] {D : DirectedMultigraph V E}
    {s t : V} {cap f : E → ℕ} (hf : D.IsIntFlow s t cap f) (e : E) :
    f e ≤ cap e :=
  hf.1 e

/-- Flow conservation at an internal vertex extracted from `D.IsIntFlow s t cap f`. -/
theorem IsIntFlow.conserve [Fintype E] [DecidableEq V] {D : DirectedMultigraph V E}
    {s t : V} {cap f : E → ℕ} (hf : D.IsIntFlow s t cap f) {v : V} (hvs : v ≠ s) (hvt : v ≠ t) :
    D.inflow f v = D.outflow f v :=
  hf.2 v hvs hvt

/-- The zero edge assignment is an integer $s$-$t$ flow for any capacity function. -/
theorem isIntFlow_zero [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (s t : V) (cap : E → ℕ) :
    D.IsIntFlow s t cap 0 :=
  ⟨fun _ ↦ Nat.zero_le _, fun v _ _ ↦ by simp⟩

/-- Net integer flow leaving the source vertex `s`. -/
def intFlowValue [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (s : V) (f : E → ℕ) : ℤ :=
  (D.outflow (M := ℕ) f s : ℤ) - (D.inflow (M := ℕ) f s : ℤ)

theorem intFlowValue_def [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E)
    (s : V) (f : E → ℕ) :
    D.intFlowValue s f = (D.outflow (M := ℕ) f s : ℤ) - (D.inflow (M := ℕ) f s : ℤ) := rfl

@[simp]
theorem intFlowValue_zero [Fintype E] [DecidableEq V] (D : DirectedMultigraph V E) (s : V) :
    D.intFlowValue s 0 = 0 := by
  simp [intFlowValue_def]

/-- Residual edge type of `D` with respect to capacities `cap` and flow `f`: forward edges
`Sum.inl e` where `f e < cap e` and backward edges `Sum.inr e` where `0 < f e`. -/
abbrev ResidualEdge (_ : DirectedMultigraph V E) (cap f : E → ℕ) : Type _ :=
  {x : E ⊕ E // match x with | .inl e => f e < cap e | .inr e => 0 < f e}

/-- The residual directed multigraph associated to capacities `cap` and flow `f`. -/
def residualMultidigraph (D : DirectedMultigraph V E) (cap f : E → ℕ) :
    DirectedMultigraph V (D.ResidualEdge cap f) where
  src x := match x.1 with
    | .inl e => D.src e
    | .inr e => D.tgt e
  tgt x := match x.1 with
    | .inl e => D.tgt e
    | .inr e => D.src e

@[simp, grind =]
theorem residualMultidigraph_src_inl (D : DirectedMultigraph V E) (cap f : E → ℕ)
    (e : E) (h : f e < cap e) :
    (D.residualMultidigraph cap f).src ⟨Sum.inl e, h⟩ = D.src e := rfl

@[simp, grind =]
theorem residualMultidigraph_tgt_inl (D : DirectedMultigraph V E) (cap f : E → ℕ)
    (e : E) (h : f e < cap e) :
    (D.residualMultidigraph cap f).tgt ⟨Sum.inl e, h⟩ = D.tgt e := rfl

@[simp, grind =]
theorem residualMultidigraph_src_inr (D : DirectedMultigraph V E) (cap f : E → ℕ)
    (e : E) (h : 0 < f e) :
    (D.residualMultidigraph cap f).src ⟨Sum.inr e, h⟩ = D.tgt e := rfl

@[simp, grind =]
theorem residualMultidigraph_tgt_inr (D : DirectedMultigraph V E) (cap f : E → ℕ)
    (e : E) (h : 0 < f e) :
    (D.residualMultidigraph cap f).tgt ⟨Sum.inr e, h⟩ = D.src e := rfl

end Definitions

/-! ### Bridge to `TauCeti.BoundedFlow` and Cut Identities -/

section FlowBridgeAndCuts

variable {V E : Type*}

private lemma excessAt_toAssignment_nat [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (f : E → ℕ) (v : V) :
    TauCeti.excessAt (D.toAssignment fun e ↦ (f e : ℤ)) v =
      (D.inflow (M := ℕ) f v : ℤ) - (D.outflow (M := ℕ) f v : ℤ) := by
  rw [excessAt_toAssignment, inflow_def, outflow_def, Nat.cast_sum, Nat.cast_sum]

private lemma arrowSum_toAssignment_nat [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (w : E → ℕ) (P Q : Finset V) :
    TauCeti.arrowSum (D.toAssignment fun e ↦ (w e : ℤ)) P Q =
      (D.cutWeightSum (M := ℕ) w P Q : ℤ) := by
  rw [arrowSum_toAssignment_eq_cutWeightSum, cutWeightSum_def, cutWeightSum_def, Nat.cast_sum]

/-- Convert an integer $s$-$t$ flow on `D` into a `TauCeti.BoundedFlow` over `ℤ`. -/
def IsIntFlow.toBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) :
    TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t where
  toFun := D.toAssignment fun e ↦ (f e : ℤ)
  mem_Icc := ⟨fun _ _ _ ↦ Nat.cast_nonneg _, fun _ _ a ↦ Nat.cast_le.mpr (hf.le_cap a.1)⟩
  conserve v hvs hvt := by
    rw [excessAt_toAssignment_nat, hf.conserve hvs hvt, sub_self]

@[simp]
theorem IsIntFlow.toBoundedFlow_toFun [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) :
    hf.toBoundedFlow.toFun = D.toAssignment fun e ↦ (f e : ℤ) := rfl

/-- The `TauCeti.BoundedFlow.val` of `hf.toBoundedFlow` agrees with `D.intFlowValue s f`. -/
@[simp]
theorem IsIntFlow.toBoundedFlow_val [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) :
    hf.toBoundedFlow.val = D.intFlowValue s f := by
  have hsrc := hf.toBoundedFlow.excessAt_source
  rw [hf.toBoundedFlow_toFun, excessAt_toAssignment_nat] at hsrc
  rw [intFlowValue_def]
  omega

/-- Extract a natural-number edge assignment from an integral `TauCeti.BoundedFlow` on `D`. -/
def ofBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} {cap : E → ℕ}
    (g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t) : E → ℕ :=
  fun e ↦ (D.ofAssignment g.toFun e).toNat

private lemma toAssignment_ofBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} {cap : E → ℕ}
    (g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t) :
    (D.toAssignment fun e ↦ (D.ofBoundedFlow g e : ℤ)) = g.toFun := by
  funext u v ⟨e, hs, ht⟩
  subst hs
  subst ht
  simp only [toAssignment_apply, ofBoundedFlow, ofAssignment_apply]
  exact Int.toNat_of_nonneg (g.lower_le ⟨e, rfl, rfl⟩)

/-- Every integral `TauCeti.BoundedFlow` between `0` and `cap` yields an `IsIntFlow`. -/
theorem isIntFlow_ofBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} {cap : E → ℕ}
    (g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t) :
    D.IsIntFlow s t cap (D.ofBoundedFlow g) := by
  refine ⟨fun e ↦ ?_, fun v hvs hvt ↦ ?_⟩
  · have hle : (D.ofBoundedFlow g e : ℤ) ≤ (cap e : ℤ) := by
      have hnonneg : (0 : ℤ) ≤ g.toFun ⟨e, rfl, rfl⟩ := g.lower_le ⟨e, rfl, rfl⟩
      have hup : g.toFun ⟨e, rfl, rfl⟩ ≤ (cap e : ℤ) := g.le_upper ⟨e, rfl, rfl⟩
      simpa [ofBoundedFlow, ofAssignment_apply, Int.toNat_of_nonneg hnonneg] using hup
    exact Int.ofNat_le.mp hle
  · have hcons := g.conserve v hvs hvt
    rw [← toAssignment_ofBoundedFlow D g, excessAt_toAssignment_nat] at hcons
    omega

/-- `ofBoundedFlow` preserves flow value. -/
@[simp]
theorem intFlowValue_ofBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} {cap : E → ℕ}
    (g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t) :
    D.intFlowValue s (D.ofBoundedFlow g) = g.val := by
  have hsrc := g.excessAt_source
  rw [← toAssignment_ofBoundedFlow D g, excessAt_toAssignment_nat] at hsrc
  rw [intFlowValue_def]
  omega

/-- Net flow leaving the source `s` equals net flow entering the sink `t`. -/
theorem IsIntFlow.value_eq_sink [Finite V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hst : s ≠ t) (hf : D.IsIntFlow s t cap f) :
    D.intFlowValue s f = (D.inflow (M := ℕ) f t : ℤ) - (D.outflow (M := ℕ) f t : ℤ) := by
  classical
  let := Fintype.ofFinite V
  have hsum : ∑ v : V, ((D.inflow (M := ℕ) f v : ℤ) - (D.outflow (M := ℕ) f v : ℤ)) = 0 := by
    simpa only [excessAt_toAssignment_nat] using
      TauCeti.sum_excessAt (D.toAssignment fun e ↦ (f e : ℤ))
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at hsum
  have ht_mem : t ∈ Finset.univ.erase s := Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
  rw [← Finset.add_sum_erase _ _ ht_mem] at hsum
  have hrest : ∑ v ∈ (Finset.univ.erase s).erase t,
      ((D.inflow (M := ℕ) f v : ℤ) - (D.outflow (M := ℕ) f v : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvt : v ≠ t := (Finset.mem_erase.mp hv).1
    have hvs : v ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
    rw [hf.conserve hvs hvt, sub_self]
  rw [hrest, add_zero] at hsum
  rw [intFlowValue_def]
  omega

/-- Cut divergence identity: net flow leaving `S` equals the sum of net outflows over `S`. -/
theorem cutWeightSum_sub_rev [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (f : E → ℕ) (S : Finset V) :
    (D.cutWeightSum (M := ℕ) f S Sᶜ : ℤ) - (D.cutWeightSum (M := ℕ) f Sᶜ S : ℤ) =
      ∑ v ∈ S, ((D.outflow (M := ℕ) f v : ℤ) - (D.inflow (M := ℕ) f v : ℤ)) := by
  have h := TauCeti.sum_excessAt_eq_arrowSum_sub (D.toAssignment fun e ↦ (f e : ℤ)) S
  rw [arrowSum_toAssignment_nat, arrowSum_toAssignment_nat] at h
  have hneg : ∑ v ∈ S, ((D.outflow (M := ℕ) f v : ℤ) - (D.inflow (M := ℕ) f v : ℤ)) =
      - ∑ v ∈ S, TauCeti.excessAt (D.toAssignment fun e ↦ (f e : ℤ)) v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [excessAt_toAssignment_nat, neg_sub]
  rw [hneg, h, neg_sub]

/-- For any $s$-$t$ cut `(S, Sᶜ)`, the flow value equals forward flow minus backward flow across
the cut. -/
theorem IsIntFlow.value_eq_cut_sub [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    D.intFlowValue s f =
      (D.cutWeightSum (M := ℕ) f S Sᶜ : ℤ) - (D.cutWeightSum (M := ℕ) f Sᶜ S : ℤ) := by
  rw [cutWeightSum_sub_rev, intFlowValue_def]
  symm
  refine Finset.sum_eq_single_of_mem s hs fun v hv hvs ↦ ?_
  have hvt : v ≠ t := fun h ↦ ht (h ▸ hv)
  rw [hf.conserve hvs hvt, sub_self]

/-- Weak duality: the value of any integer $s$-$t$ flow is bounded above by the capacity of any
$s$-$t$ cut. -/
theorem IsIntFlow.value_le_cutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    D.intFlowValue s f ≤ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) := by
  rw [hf.value_eq_cut_sub hs ht]
  have hle : D.cutWeightSum (M := ℕ) f S Sᶜ ≤ D.cutWeightSum (M := ℕ) cap S Sᶜ :=
    Finset.sum_le_sum fun e _ ↦ hf.le_cap e
  omega

/-- Complementary slackness: an integer $s$-$t$ flow attains the capacity of an $s$-$t$ cut
`(S, Sᶜ)` if and only if every backward cut arc carries zero flow and every forward cut arc is
saturated. -/
theorem IsIntFlow.value_eq_cutCapacity_iff [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hf : D.IsIntFlow s t cap f) {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    D.intFlowValue s f = (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) ↔
      (∀ e ∈ D.cutArcs Sᶜ S, f e = 0) ∧ (∀ e ∈ D.cutArcs S Sᶜ, f e = cap e) := by
  rw [hf.value_eq_cut_sub hs ht]
  have hle : D.cutWeightSum (M := ℕ) f S Sᶜ ≤ D.cutWeightSum (M := ℕ) cap S Sᶜ :=
    Finset.sum_le_sum fun e _ ↦ hf.le_cap e
  have hiff :
      (D.cutWeightSum (M := ℕ) f S Sᶜ : ℤ) - (D.cutWeightSum (M := ℕ) f Sᶜ S : ℤ) =
          (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) ↔
        D.cutWeightSum (M := ℕ) f Sᶜ S = 0 ∧
          D.cutWeightSum (M := ℕ) f S Sᶜ = D.cutWeightSum (M := ℕ) cap S Sᶜ := by
    omega
  rw [hiff, cutWeightSum_def, cutWeightSum_def, cutWeightSum_def,
    Finset.sum_eq_zero_iff, Finset.sum_eq_sum_iff_of_le (fun e _ ↦ hf.le_cap e)]

end FlowBridgeAndCuts

/-! ### Residual Reachability Bridge -/

section ResidualReachability

variable {V E : Type*}

private lemma residual_adj_iff_positive_step (D : DirectedMultigraph V E) (cap f : E → ℕ)
    (x y : V) :
    (D.residualMultidigraph cap f).toDigraph.Adj x y ↔
      ∃ a : TauCeti.ResidualHom D.Arrow x y,
        0 < TauCeti.residualCapacity 0
          (D.toAssignment fun e ↦ (cap e : ℤ))
          (D.toAssignment fun e ↦ (f e : ℤ)) a := by
  rw [toDigraph_adj]
  constructor
  · rintro ⟨⟨e | e, h⟩, hs, ht⟩
    · refine ⟨Sum.inl ⟨e, hs, ht⟩, ?_⟩
      rw [TauCeti.residualCapacity_inl, toAssignment_apply, toAssignment_apply]
      exact sub_pos.mpr (Int.ofNat_lt.mpr h)
    · refine ⟨Sum.inr ⟨e, ht, hs⟩, ?_⟩
      rw [TauCeti.residualCapacity_inr, toAssignment_apply]
      change (0 : ℤ) < (f e : ℤ) - 0
      rw [sub_zero]
      exact Int.natCast_pos.mpr h
  · rintro ⟨⟨e, hs, ht⟩ | ⟨e, hs, ht⟩, hpos⟩
    · rw [TauCeti.residualCapacity_inl, toAssignment_apply, toAssignment_apply, sub_pos,
        Int.ofNat_lt] at hpos
      exact ⟨⟨Sum.inl e, hpos⟩, hs, ht⟩
    · rw [TauCeti.residualCapacity_inr, toAssignment_apply] at hpos
      have hpos' : (0 : ℤ) < (f e : ℤ) - 0 := hpos
      rw [sub_zero, Int.natCast_pos] at hpos'
      exact ⟨⟨Sum.inr e, hpos'⟩, ht, hs⟩

/-- Reachability in `D.residualMultidigraph cap f` coincides with `TauCeti.PositiveReachable`
for the corresponding integer residual capacity assignment. -/
theorem residualMultidigraph_reaches_iff_positiveReachable
    (D : DirectedMultigraph V E) (cap f : E → ℕ) (u v : V) :
    (D.residualMultidigraph cap f).Reaches u v ↔
      TauCeti.PositiveReachable
        (TauCeti.residualCapacity 0
          (D.toAssignment fun e ↦ (cap e : ℤ))
          (D.toAssignment fun e ↦ (f e : ℤ))) u v := by
  rw [reaches_def, TauCeti.positiveReachable_iff_reflTransGen]
  have hrel :
      (D.residualMultidigraph cap f).toDigraph.Adj =
        fun x y ↦ ∃ a : TauCeti.ResidualHom D.Arrow x y,
          0 < TauCeti.residualCapacity 0
            (D.toAssignment fun e ↦ (cap e : ℤ))
            (D.toAssignment fun e ↦ (f e : ℤ)) a := by
    funext x y
    exact propext (residual_adj_iff_positive_step D cap f x y)
  rw [hrel]

end ResidualReachability

/-! ### Augmenting Path Characterization and Max-Flow Min-Cut -/

section MaxFlowMinCut

variable {V E : Type*}

/-- If the sink `t` is reachable from `s` in the residual directed multigraph of `f`, then there
exists an integer $s$-$t$ flow with strictly larger value. -/
theorem IsIntFlow.exists_strictly_larger_of_residual_reaches [Finite V] [Fintype E]
    [DecidableEq V] {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hst : s ≠ t) (hf : D.IsIntFlow s t cap f)
    (hreach : (D.residualMultidigraph cap f).Reaches s t) :
    ∃ f' : E → ℕ, D.IsIntFlow s t cap f' ∧ D.intFlowValue s f < D.intFlowValue s f' := by
  classical
  let := Fintype.ofFinite V
  have hpos : TauCeti.PositiveReachable
      (TauCeti.residualCapacity 0
        (D.toAssignment fun e ↦ (cap e : ℤ)) hf.toBoundedFlow.toFun) s t := by
    rw [hf.toBoundedFlow_toFun]
    exact (residualMultidigraph_reaches_iff_positiveReachable D cap f s t).mp hreach
  obtain ⟨g, hlt⟩ :=
    TauCeti.BoundedFlow.exists_val_lt_of_positiveReachable hst hf.toBoundedFlow hpos
  refine ⟨D.ofBoundedFlow g, isIntFlow_ofBoundedFlow D g, ?_⟩
  simpa [hf.toBoundedFlow_val, intFlowValue_ofBoundedFlow] using hlt

/-- If `t` is not reachable from `s` in the residual directed multigraph of `f`, then `f` is a
maximum integer $s$-$t$ flow and there exists an $s$-$t$ cut whose capacity equals the value
of `f`. -/
theorem IsIntFlow.isMax_and_exists_cut_of_not_residual_reaches [Fintype V] [Fintype E]
    [DecidableEq V] {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hst : s ≠ t) (hf : D.IsIntFlow s t cap f)
    (hnreach : ¬ (D.residualMultidigraph cap f).Reaches s t) :
    (∀ g : E → ℕ, D.IsIntFlow s t cap g → D.intFlowValue s g ≤ D.intFlowValue s f) ∧
      ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧
        D.intFlowValue s f = (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) := by
  have hnpos : ¬ TauCeti.PositiveReachable
      (TauCeti.residualCapacity 0
        (D.toAssignment fun e ↦ (cap e : ℤ)) hf.toBoundedFlow.toFun) s t := by
    intro h
    rw [hf.toBoundedFlow_toFun] at h
    exact hnreach ((residualMultidigraph_reaches_iff_positiveReachable D cap f s t).mpr h)
  have hmax : hf.toBoundedFlow.IsMaximum :=
    (TauCeti.BoundedFlow.isMaximum_iff_not_positiveReachable hst hf.toBoundedFlow).mpr hnpos
  obtain ⟨S, hs, ht, hcut⟩ := hmax.exists_val_eq_cutBound hst
  rw [hf.toBoundedFlow_val, TauCeti.cutBound_zero_left, arrowSum_toAssignment_nat] at hcut
  refine ⟨fun g hg ↦ ?_, S, hs, ht, hcut⟩
  calc D.intFlowValue s g ≤ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) :=
        hg.value_le_cutCapacity hs ht
    _ = D.intFlowValue s f := hcut.symm

/-- Ford–Fulkerson equivalence for integer flows: maximality, absence of residual $s$-$t$
reachability, and existence of a saturating $s$-$t$ cut are equivalent. -/
theorem IsIntFlow.tfae_isMaximum [Fintype V] [Fintype E] [DecidableEq V]
    {D : DirectedMultigraph V E} {s t : V} {cap f : E → ℕ}
    (hst : s ≠ t) (hf : D.IsIntFlow s t cap f) :
    List.TFAE
      [∀ g : E → ℕ, D.IsIntFlow s t cap g → D.intFlowValue s g ≤ D.intFlowValue s f,
       ¬ (D.residualMultidigraph cap f).Reaches s t,
       ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧
         D.intFlowValue s f = (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ)] := by
  tfae_have 1 → 2 := by
    intro hmax hreach
    obtain ⟨f', hf', hlt⟩ := hf.exists_strictly_larger_of_residual_reaches hst hreach
    exact not_lt_of_ge (hmax f' hf') hlt
  tfae_have 2 → 3 := fun hnreach ↦
    (hf.isMax_and_exists_cut_of_not_residual_reaches hst hnreach).2
  tfae_have 3 → 1 := by
    rintro ⟨S, hs, ht, hcut⟩ g hg
    calc D.intFlowValue s g ≤ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) :=
          hg.value_le_cutCapacity hs ht
      _ = D.intFlowValue s f := hcut.symm
  tfae_finish

/-- Integral Max-Flow Min-Cut Theorem (existence form): for every finite directed multigraph `D`,
distinct terminals `s ≠ t`, and capacities `cap : E → ℕ`, there exist an integer $s$-$t$ flow `f`
and an $s$-$t$ cut `(S, Sᶜ)` whose flow value equals the cut capacity. -/
theorem exists_intFlow_eq_cutCapacity [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) (cap : E → ℕ) :
    ∃ (f : E → ℕ) (S : Finset V),
      D.IsIntFlow s t cap f ∧ s ∈ S ∧ t ∉ S ∧
      D.intFlowValue s f = (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) := by
  have hcap : (0 : TauCeti.Assignment D.Arrow ℤ) ≤ D.toAssignment fun e ↦ (cap e : ℤ) :=
    fun _ _ _ ↦ Nat.cast_nonneg _
  obtain ⟨g, S, hs, ht, hval⟩ := TauCeti.Flow.exists_val_eq_arrowSum hst hcap
  refine ⟨D.ofBoundedFlow g.toBoundedFlow, S, isIntFlow_ofBoundedFlow D g.toBoundedFlow,
    hs, ht, ?_⟩
  rw [intFlowValue_ofBoundedFlow, hval, arrowSum_toAssignment_nat]

/-- Integral Max-Flow Min-Cut Theorem (extremal form): the maximum value of an integer $s$-$t$
flow equals the minimum capacity of an $s$-$t$ cut. -/
theorem maxFlow_eq_minCut [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) (cap : E → ℕ) :
    ∃ m : ℤ,
      IsGreatest {v : ℤ | ∃ f : E → ℕ, D.IsIntFlow s t cap f ∧ D.intFlowValue s f = v} m ∧
      IsLeast
        {v : ℤ | ∃ S : Finset V, s ∈ S ∧ t ∉ S ∧ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) = v}
        m := by
  obtain ⟨f, S, hf, hs, ht, hcut⟩ := D.exists_intFlow_eq_cutCapacity hst cap
  refine ⟨D.intFlowValue s f, ⟨⟨f, hf, rfl⟩, ?_⟩, ⟨⟨S, hs, ht, hcut.symm⟩, ?_⟩⟩
  · rintro v ⟨g, hg, rfl⟩
    calc D.intFlowValue s g ≤ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) :=
          hg.value_le_cutCapacity hs ht
      _ = D.intFlowValue s f := hcut.symm
  · rintro v ⟨T, hsT, htT, rfl⟩
    exact hf.value_le_cutCapacity hsT htT

end MaxFlowMinCut

/-! ### Positive and Negative Witnesses -/

section Witnesses

private def witnessDigraph : DirectedMultigraph (Fin 4) (Fin 5) where
  src := ![0, 0, 0, 1, 2]
  tgt := ![1, 1, 2, 3, 3]

private def witnessCap : Fin 5 → ℕ := ![1, 1, 1, 1, 1]

private def witnessFlowSub : Fin 5 → ℕ := ![1, 0, 0, 1, 0]

private def witnessFlowOpt : Fin 5 → ℕ := ![1, 0, 1, 1, 1]

private def witnessFlowBadCons : Fin 5 → ℕ := ![1, 1, 0, 1, 0]

private def witnessFlowBadCap : Fin 5 → ℕ := ![2, 0, 0, 2, 0]

private lemma witness_isIntFlow_sub :
    witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowSub := by
  rw [isIntFlow_def]
  refine ⟨by decide, fun v hv0 hv3 ↦ ?_⟩
  fin_cases v
  · exact absurd rfl hv0
  · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
    decide
  · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
    decide
  · exact absurd rfl hv3

private lemma witness_intFlowValue_sub :
    witnessDigraph.intFlowValue 0 witnessFlowSub = 1 := by
  simp only [intFlowValue_def, inflow_def, outflow_def, inEdges_def, outEdges_def]
  decide

private lemma witness_isIntFlow_opt :
    witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowOpt := by
  rw [isIntFlow_def]
  refine ⟨by decide, fun v hv0 hv3 ↦ ?_⟩
  fin_cases v
  · exact absurd rfl hv0
  · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
    decide
  · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
    decide
  · exact absurd rfl hv3

private lemma witness_intFlowValue_opt :
    witnessDigraph.intFlowValue 0 witnessFlowOpt = 2 := by
  simp only [intFlowValue_def, inflow_def, outflow_def, inEdges_def, outEdges_def]
  decide

private lemma witness_cut_opt :
    (witnessDigraph.cutWeightSum (M := ℕ) witnessCap ({0, 1, 2} : Finset (Fin 4))
      ({0, 1, 2} : Finset (Fin 4))ᶜ : ℤ) = 2 := by
  simp only [cutWeightSum_def, cutArcs_def]
  decide

/-- Concrete finite directed multigraph on `Fin 4` with parallel arcs (`0, 1 : Fin 5` from `0` to
`1`) and unit capacities, witnessing a suboptimal flow with a residual $0$-$3$ path, a maximum
integer flow of value `2`, a matching minimum $0$-$3$ cut of capacity `2`, and absence of a
residual $0$-$3$ path at optimality. -/
theorem witness_intFlow_maxFlow_minCut :
    let D : DirectedMultigraph (Fin 4) (Fin 5) :=
      { src := ![0, 0, 0, 1, 2]
        tgt := ![1, 1, 2, 3, 3] }
    let cap : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
    let fSub : Fin 5 → ℕ := ![1, 0, 0, 1, 0]
    let fOpt : Fin 5 → ℕ := ![1, 0, 1, 1, 1]
    let S : Finset (Fin 4) := {0, 1, 2}
    D.IsIntFlow 0 3 cap fSub ∧ D.intFlowValue 0 fSub = 1 ∧
      (D.residualMultidigraph cap fSub).Reaches 0 3 ∧
      D.IsIntFlow 0 3 cap fOpt ∧ D.intFlowValue 0 fOpt = 2 ∧
      (0 : Fin 4) ∈ S ∧ (3 : Fin 4) ∉ S ∧ (D.cutWeightSum (M := ℕ) cap S Sᶜ : ℤ) = 2 ∧
      ¬ (D.residualMultidigraph cap fOpt).Reaches 0 3 ∧
      IsGreatest {v : ℤ | ∃ f : Fin 5 → ℕ, D.IsIntFlow 0 3 cap f ∧ D.intFlowValue 0 f = v} 2 ∧
      IsLeast
        {v : ℤ | ∃ T : Finset (Fin 4), 0 ∈ T ∧ 3 ∉ T ∧ (D.cutWeightSum (M := ℕ) cap T Tᶜ : ℤ) = v}
        2 := by
  change witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowSub ∧
    witnessDigraph.intFlowValue 0 witnessFlowSub = 1 ∧
    (witnessDigraph.residualMultidigraph witnessCap witnessFlowSub).Reaches 0 3 ∧
    witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowOpt ∧
    witnessDigraph.intFlowValue 0 witnessFlowOpt = 2 ∧
    (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) ∧
    (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) ∧
    (witnessDigraph.cutWeightSum (M := ℕ) witnessCap ({0, 1, 2} : Finset (Fin 4))
      ({0, 1, 2} : Finset (Fin 4))ᶜ : ℤ) = 2 ∧
    ¬ (witnessDigraph.residualMultidigraph witnessCap witnessFlowOpt).Reaches 0 3 ∧
    IsGreatest
      {v : ℤ | ∃ f : Fin 5 → ℕ,
        witnessDigraph.IsIntFlow 0 3 witnessCap f ∧ witnessDigraph.intFlowValue 0 f = v} 2 ∧
    IsLeast
      {v : ℤ | ∃ T : Finset (Fin 4), 0 ∈ T ∧ 3 ∉ T ∧
        (witnessDigraph.cutWeightSum (M := ℕ) witnessCap T Tᶜ : ℤ) = v} 2
  have hfSub := witness_isIntFlow_sub
  have hvSub := witness_intFlowValue_sub
  have hreachSub : (witnessDigraph.residualMultidigraph witnessCap witnessFlowSub).Reaches 0 3 := by
    have h02 : (witnessDigraph.residualMultidigraph witnessCap witnessFlowSub).Reaches 0 2 :=
      Reaches.single (⟨Sum.inl 2,
        by decide⟩ : witnessDigraph.ResidualEdge witnessCap witnessFlowSub)
    have h23 : (witnessDigraph.residualMultidigraph witnessCap witnessFlowSub).Reaches 2 3 :=
      Reaches.single (⟨Sum.inl 4,
        by decide⟩ : witnessDigraph.ResidualEdge witnessCap witnessFlowSub)
    exact h02.trans h23
  have hfOpt := witness_isIntFlow_opt
  have hvOpt := witness_intFlowValue_opt
  have h0S : (0 : Fin 4) ∈ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have h3S : (3 : Fin 4) ∉ ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hcut := witness_cut_opt
  have hmaxOpt : ∀ g : Fin 5 → ℕ, witnessDigraph.IsIntFlow 0 3 witnessCap g →
      witnessDigraph.intFlowValue 0 g ≤ witnessDigraph.intFlowValue 0 witnessFlowOpt := by
    intro g hg
    calc witnessDigraph.intFlowValue 0 g
        ≤ (witnessDigraph.cutWeightSum (M := ℕ) witnessCap ({0, 1, 2} : Finset (Fin 4))
            ({0, 1, 2} : Finset (Fin 4))ᶜ : ℤ) := hg.value_le_cutCapacity h0S h3S
      _ = witnessDigraph.intFlowValue 0 witnessFlowOpt := by rw [hcut, hvOpt]
  have hnreachOpt :
      ¬ (witnessDigraph.residualMultidigraph witnessCap witnessFlowOpt).Reaches 0 3 := by
    have htfae := (hfOpt.tfae_isMaximum (by decide)).out 1 2
    exact htfae.mp hmaxOpt
  refine ⟨hfSub, hvSub, hreachSub, hfOpt, hvOpt, h0S, h3S, hcut, hnreachOpt, ?_, ?_⟩
  · refine ⟨⟨witnessFlowOpt, hfOpt, hvOpt⟩, ?_⟩
    rintro v ⟨g, hg, rfl⟩
    simpa [hvOpt] using hmaxOpt g hg
  · refine ⟨⟨{0, 1, 2}, h0S, h3S, hcut⟩, ?_⟩
    rintro v ⟨T, h0T, h3T, rfl⟩
    simpa [hvOpt] using hfOpt.value_le_cutCapacity h0T h3T

/-- Negative sharpness witness on the same four-vertex network: an edge assignment violating flow
conservation at an internal vertex and another violating an arc capacity bound both fail
`DirectedMultigraph.IsIntFlow`. -/
theorem witness_not_isIntFlow :
    let D : DirectedMultigraph (Fin 4) (Fin 5) :=
      { src := ![0, 0, 0, 1, 2]
        tgt := ![1, 1, 2, 3, 3] }
    let cap : Fin 5 → ℕ := ![1, 1, 1, 1, 1]
    let fBadCons : Fin 5 → ℕ := ![1, 1, 0, 1, 0]
    let fBadCap : Fin 5 → ℕ := ![2, 0, 0, 2, 0]
    (∀ e, fBadCons e ≤ cap e) ∧ ¬ D.IsIntFlow 0 3 cap fBadCons ∧
      (∀ v, v ≠ 0 → v ≠ 3 → D.inflow fBadCap v = D.outflow fBadCap v) ∧
      ¬ D.IsIntFlow 0 3 cap fBadCap := by
  change (∀ e, witnessFlowBadCons e ≤ witnessCap e) ∧
    ¬ witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowBadCons ∧
    (∀ v, v ≠ 0 → v ≠ 3 →
      witnessDigraph.inflow witnessFlowBadCap v = witnessDigraph.outflow witnessFlowBadCap v) ∧
    ¬ witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowBadCap
  have hle : ∀ e, witnessFlowBadCons e ≤ witnessCap e := by decide
  have hnotCons : ¬ witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowBadCons := by
    intro h
    have h1 := h.conserve (v := 1) (by decide) (by decide)
    have hval :
        witnessDigraph.inflow witnessFlowBadCons 1 = 2 ∧
          witnessDigraph.outflow witnessFlowBadCons 1 = 1 := by
      simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
      decide
    omega
  have hcons : ∀ v, v ≠ 0 → v ≠ 3 →
      witnessDigraph.inflow witnessFlowBadCap v = witnessDigraph.outflow witnessFlowBadCap v := by
    intro v hv0 hv3
    fin_cases v
    · exact absurd rfl hv0
    · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
      decide
    · simp only [inflow_def, outflow_def, inEdges_def, outEdges_def]
      decide
    · exact absurd rfl hv3
  have hnotCap : ¬ witnessDigraph.IsIntFlow 0 3 witnessCap witnessFlowBadCap := by
    intro h
    have h0 := h.le_cap 0
    have hbad : ¬ (witnessFlowBadCap 0 ≤ witnessCap 0) := by decide
    exact hbad h0
  exact ⟨hle, hnotCons, hcons, hnotCap⟩

end Witnesses

end DirectedMultigraph
