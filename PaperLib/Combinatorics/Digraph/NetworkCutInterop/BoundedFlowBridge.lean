/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Network.IntegerMaxFlow
public import TauCeti.Combinatorics.Network.MinimumCut.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Network.Rounding

/-!
# Capacitated Network Flows, Terminal Minimum Cuts, and Multigraph Bridges

This module bridges the capacitated network flow framework of `TauCeti.Combinatorics.Network`
(`TauCeti.Network`, `TauCeti.Assignment`, `TauCeti.BoundedFlow`, `TauCeti.Flow`, `TauCeti.cutBound`,
and `TauCeti.TerminalCut.minimumValue`) with the directed multigraph cut-weight interface of
`PaperLib.Combinatorics.Network.IntegerMaxFlow` (`DirectedMultigraph.cutArcs`,
`DirectedMultigraph.cutWeightSum`, `DirectedMultigraph.IsIntFlow`, and
`DirectedMultigraph.intFlowValue`).

## Main definitions

- `Combinatorics.NetworkCutInterop.networkOfDirectedMultigraph`: constructs a zero-lower-bound
  `TauCeti.Network` from a `DirectedMultigraph` and nonnegative arc capacities.
- `Combinatorics.NetworkCutInterop.boundedNetworkOfDirectedMultigraph`: constructs a general
  lower/upper-bounded `TauCeti.Network` from a `DirectedMultigraph`.
- `Combinatorics.NetworkCutInterop.mapBoundedFlow`: functorial transport of a `TauCeti.BoundedFlow`
  along an order-preserving additive group homomorphism.
- `Combinatorics.NetworkCutInterop.isIntFlowEquivBoundedFlow`: value-preserving equivalence between
  `DirectedMultigraph.IsIntFlow` and integral `TauCeti.BoundedFlow`s for natural-number capacities.

## Main results

- `Combinatorics.NetworkCutInterop.cutBound_toAssignment`,
  `Combinatorics.NetworkCutInterop.cutBound_networkOfDirectedMultigraph`,
  `Combinatorics.NetworkCutInterop.iso_cutWeightSum`: exact cut-capacity transport and
  isomorphism invariance for `DirectedMultigraph.cutWeightSum`.
- `Combinatorics.NetworkCutInterop.boundedFlow_cutWeightSum_eq`,
  `Combinatorics.NetworkCutInterop.cutWeightSum_sub_compl_eq_sum_outflow_sub_inflow`:
  net-flux conservation across complementary vertex cuts.
- `Combinatorics.NetworkCutInterop.weakDuality_val_le_minimumValue`,
  `Combinatorics.NetworkCutInterop.weakDuality_flow_val_le_minimumValue`: weak max-flow/min-cut
  duality against `TauCeti.TerminalCut.minimumValue`.
- `Combinatorics.NetworkCutInterop.maxFlow_eq_terminalMinimumCut_iff`,
  `Combinatorics.NetworkCutInterop.tfae_boundedFlow_isMaximum_terminalCut`,
  `Combinatorics.NetworkCutInterop.boundedFlow_val_eq_cutWeightSum_iff`: residual augmenting-path
  optimality, complementary slackness, and strong max-flow/min-cut characterization.
- `Combinatorics.NetworkCutInterop.integralBoundedFlow_of_intCapacity`,
  `Combinatorics.NetworkCutInterop.exists_integral_rounding_boundedFlow`: integrality preservation
  for integer-valued capacities over linearly ordered rings and exact integer rounding.
- `Combinatorics.NetworkCutInterop.witness_boundedFlowMultigraphBridge`,
  `Combinatorics.NetworkCutInterop.witness_not_maximum_suboptimalFlow`: concrete positive and
  negative sharpness witnesses on a finite directed multigraph with parallel arcs.
-/

public section

open Finset

namespace Combinatorics.NetworkCutInterop

/-! ### Networks Induced by Directed Multigraphs and Cut-Weight Algebra -/

section NetworkConstruction

variable {V E K L : Type*}

/-- Construct a zero-lower-bound `TauCeti.Network` from a directed multigraph and nonnegative arc
capacities. -/
@[expose, reducible]
def networkOfDirectedMultigraph [Zero K] [LE K] (D : DirectedMultigraph V E)
    (cap : E → K) (hcap : ∀ e, 0 ≤ cap e) : TauCeti.Network K V :=
  TauCeti.Network.ofCapacity D.Arrow (D.toAssignment cap) (fun {_ _} a ↦ hcap a.1)

/-- The arrow family of `networkOfDirectedMultigraph` is `D.Arrow`. -/
@[simp]
theorem networkOfDirectedMultigraph_Hom [Zero K] [LE K] (D : DirectedMultigraph V E)
    (cap : E → K) (hcap : ∀ e, 0 ≤ cap e) :
    (networkOfDirectedMultigraph D cap hcap).Hom = D.Arrow := rfl

/-- The lower bound of `networkOfDirectedMultigraph` vanishes on every arrow. -/
@[simp]
theorem networkOfDirectedMultigraph_lower [Zero K] [LE K] (D : DirectedMultigraph V E)
    (cap : E → K) (hcap : ∀ e, 0 ≤ cap e) {u v : V} (a : D.Arrow u v) :
    (networkOfDirectedMultigraph D cap hcap).lower a = 0 := rfl

/-- The upper bound of `networkOfDirectedMultigraph` evaluates the arc capacity `cap`. -/
@[simp]
theorem networkOfDirectedMultigraph_upper [Zero K] [LE K] (D : DirectedMultigraph V E)
    (cap : E → K) (hcap : ∀ e, 0 ≤ cap e) {u v : V} (a : D.Arrow u v) :
    (networkOfDirectedMultigraph D cap hcap).upper a = cap a.1 := rfl

/-- Construct a general lower/upper-bounded `TauCeti.Network` from a directed multigraph and
ordered arc bounds `lo ≤ hi`. -/
@[expose, reducible]
def boundedNetworkOfDirectedMultigraph [LE K] (D : DirectedMultigraph V E)
    (lo hi : E → K) (hle : ∀ e, lo e ≤ hi e) : TauCeti.Network K V where
  Hom := D.Arrow
  lower := D.toAssignment lo
  upper := D.toAssignment hi
  lower_le_upper := fun {_ _} a ↦ hle a.1

/-- The arrow family of `boundedNetworkOfDirectedMultigraph` is `D.Arrow`. -/
@[simp]
theorem boundedNetworkOfDirectedMultigraph_Hom [LE K] (D : DirectedMultigraph V E)
    (lo hi : E → K) (hle : ∀ e, lo e ≤ hi e) :
    (boundedNetworkOfDirectedMultigraph D lo hi hle).Hom = D.Arrow := rfl

/-- The lower bound of `boundedNetworkOfDirectedMultigraph` evaluates `lo`. -/
@[simp]
theorem boundedNetworkOfDirectedMultigraph_lower [LE K] (D : DirectedMultigraph V E)
    (lo hi : E → K) (hle : ∀ e, lo e ≤ hi e) {u v : V} (a : D.Arrow u v) :
    (boundedNetworkOfDirectedMultigraph D lo hi hle).lower a = lo a.1 := rfl

/-- The upper bound of `boundedNetworkOfDirectedMultigraph` evaluates `hi`. -/
@[simp]
theorem boundedNetworkOfDirectedMultigraph_upper [LE K] (D : DirectedMultigraph V E)
    (lo hi : E → K) (hle : ∀ e, lo e ≤ hi e) {u v : V} (a : D.Arrow u v) :
    (boundedNetworkOfDirectedMultigraph D lo hi hle).upper a = hi a.1 := rfl

/-- Setting lower bounds to zero recovers `networkOfDirectedMultigraph`. -/
@[simp]
theorem boundedNetworkOfDirectedMultigraph_zero_left [Zero K] [LE K]
    (D : DirectedMultigraph V E) (cap : E → K) (hcap : ∀ e, 0 ≤ cap e) :
    boundedNetworkOfDirectedMultigraph D 0 cap hcap = networkOfDirectedMultigraph D cap hcap := rfl

/-- Pointwise monotonicity of upper bounds in `networkOfDirectedMultigraph`. -/
theorem networkOfDirectedMultigraph_upper_mono [Zero K] [Preorder K]
    (D : DirectedMultigraph V E) {cap₁ cap₂ : E → K}
    (h₁ : ∀ e, 0 ≤ cap₁ e) (h₂ : ∀ e, 0 ≤ cap₂ e) (hle : ∀ e, cap₁ e ≤ cap₂ e) :
    (networkOfDirectedMultigraph D cap₁ h₁).upper ≤
      (networkOfDirectedMultigraph D cap₂ h₂).upper :=
  fun _ _ a ↦ hle a.1

/-- Cut weight sums vanish when the source vertex set is empty. -/
@[simp]
theorem cutWeightSum_empty_left [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (Q : Finset V) :
    D.cutWeightSum w ∅ Q = 0 := by
  simp [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutArcs_def]

/-- Cut weight sums vanish when the target vertex set is empty. -/
@[simp]
theorem cutWeightSum_empty_right [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (P : Finset V) :
    D.cutWeightSum w P ∅ = 0 := by
  simp [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutArcs_def]

/-- Cut weight sums are additive in the arc weight function. -/
theorem cutWeightSum_add [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w₁ w₂ : E → K) (P Q : Finset V) :
    D.cutWeightSum (w₁ + w₂) P Q = D.cutWeightSum w₁ P Q + D.cutWeightSum w₂ P Q := by
  simp only [DirectedMultigraph.cutWeightSum_def, Pi.add_apply, Finset.sum_add_distrib]

/-- Cut weight sums respect subtraction of arc weight functions. -/
theorem cutWeightSum_sub [Fintype E] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V E) (w₁ w₂ : E → K) (P Q : Finset V) :
    D.cutWeightSum (w₁ - w₂) P Q = D.cutWeightSum w₁ P Q - D.cutWeightSum w₂ P Q := by
  simp only [DirectedMultigraph.cutWeightSum_def, Pi.sub_apply, Finset.sum_sub_distrib]

/-- Cut weight sums are monotone in the arc weight function. -/
theorem cutWeightSum_mono [Fintype E] [DecidableEq V] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] (D : DirectedMultigraph V E) {w₁ w₂ : E → K}
    (hle : ∀ e, w₁ e ≤ w₂ e) (P Q : Finset V) :
    D.cutWeightSum w₁ P Q ≤ D.cutWeightSum w₂ P Q :=
  Finset.sum_le_sum fun e _ ↦ hle e

/-- Nonnegative arc weights yield nonnegative cut weight sums. -/
theorem cutWeightSum_nonneg [Fintype E] [DecidableEq V] [AddCommMonoid K] [Preorder K]
    [IsOrderedAddMonoid K] (D : DirectedMultigraph V E) {w : E → K}
    (hw : ∀ e, 0 ≤ w e) (P Q : Finset V) :
    0 ≤ D.cutWeightSum w P Q :=
  Finset.sum_nonneg fun e _ ↦ hw e

/-- Additive homomorphisms commute with `DirectedMultigraph.cutWeightSum`. -/
theorem map_cutWeightSum [Fintype E] [DecidableEq V] [AddCommMonoid K] [AddCommMonoid L]
    {F : Type*} [FunLike F K L] [AddMonoidHomClass F K L]
    (φ : F) (D : DirectedMultigraph V E) (w : E → K) (P Q : Finset V) :
    φ (D.cutWeightSum w P Q) = D.cutWeightSum (fun e ↦ φ (w e)) P Q := by
  simp only [DirectedMultigraph.cutWeightSum_def, map_sum]

/-- Cut weight sums are additive over disjoint unions of source vertex sets. -/
theorem cutWeightSum_disjoint_union_left [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) {P₁ P₂ : Finset V} (hdisj : Disjoint P₁ P₂)
    (Q : Finset V) :
    D.cutWeightSum w (P₁ ∪ P₂) Q = D.cutWeightSum w P₁ Q + D.cutWeightSum w P₂ Q := by
  classical
  rw [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutWeightSum_def]
  have hcut : D.cutArcs (P₁ ∪ P₂) Q = D.cutArcs P₁ Q ∪ D.cutArcs P₂ Q := by
    ext e
    simp only [DirectedMultigraph.mem_cutArcs, Finset.mem_union]
    tauto
  have hd : Disjoint (D.cutArcs P₁ Q) (D.cutArcs P₂ Q) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Finset.disjoint_left.mp hdisj ((D.mem_cutArcs P₁ Q e).mp he₁).1
      ((D.mem_cutArcs P₂ Q e).mp he₂).1
  rw [hcut, Finset.sum_union hd]

/-- Cut weight sums are additive over disjoint unions of target vertex sets. -/
theorem cutWeightSum_disjoint_union_right [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (D : DirectedMultigraph V E) (w : E → K) (P : Finset V) {Q₁ Q₂ : Finset V}
    (hdisj : Disjoint Q₁ Q₂) :
    D.cutWeightSum w P (Q₁ ∪ Q₂) = D.cutWeightSum w P Q₁ + D.cutWeightSum w P Q₂ := by
  classical
  rw [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutWeightSum_def,
    DirectedMultigraph.cutWeightSum_def]
  have hcut : D.cutArcs P (Q₁ ∪ Q₂) = D.cutArcs P Q₁ ∪ D.cutArcs P Q₂ := by
    ext e
    simp only [DirectedMultigraph.mem_cutArcs, Finset.mem_union]
    tauto
  have hd : Disjoint (D.cutArcs P Q₁) (D.cutArcs P Q₂) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    exact Finset.disjoint_left.mp hdisj ((D.mem_cutArcs P Q₁ e).mp he₁).2
      ((D.mem_cutArcs P Q₂ e).mp he₂).2
  rw [hcut, Finset.sum_union hd]

/-- Directed multigraph isomorphisms transport `cutArcs` bijectively. -/
theorem iso_cutArcs_map {V' E' : Type*} [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    {D : DirectedMultigraph V E} {D' : DirectedMultigraph V' E'} (Φ : D.Iso D')
    (P Q : Finset V) :
    D'.cutArcs (P.map Φ.vertexEquiv.toEmbedding) (Q.map Φ.vertexEquiv.toEmbedding) =
      (D.cutArcs P Q).map Φ.edgeEquiv.toEmbedding := by
  ext e'
  simp only [DirectedMultigraph.mem_cutArcs, Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨⟨u, hu, hsu⟩, ⟨v, hv, htv⟩⟩
    refine ⟨Φ.edgeEquiv.symm e', ⟨?_, ?_⟩, Φ.edgeEquiv.apply_symm_apply e'⟩
    · have h1 : Φ.vertexEquiv (D.src (Φ.edgeEquiv.symm e')) = Φ.vertexEquiv u := by
        rw [← Φ.src_edgeEquiv, Φ.edgeEquiv.apply_symm_apply, hsu]
      exact Φ.vertexEquiv.injective h1 ▸ hu
    · have h2 : Φ.vertexEquiv (D.tgt (Φ.edgeEquiv.symm e')) = Φ.vertexEquiv v := by
        rw [← Φ.tgt_edgeEquiv, Φ.edgeEquiv.apply_symm_apply, htv]
      exact Φ.vertexEquiv.injective h2 ▸ hv
  · rintro ⟨e, ⟨hs, ht⟩, rfl⟩
    exact ⟨⟨D.src e, hs, (Φ.src_edgeEquiv e).symm⟩, ⟨D.tgt e, ht, (Φ.tgt_edgeEquiv e).symm⟩⟩

/-- Directed multigraph isomorphisms preserve `cutWeightSum`. -/
theorem iso_cutWeightSum {V' E' : Type*} [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    [AddCommMonoid K] {D : DirectedMultigraph V E} {D' : DirectedMultigraph V' E'}
    (Φ : D.Iso D') (w' : E' → K) (P Q : Finset V) :
    D'.cutWeightSum w' (P.map Φ.vertexEquiv.toEmbedding) (Q.map Φ.vertexEquiv.toEmbedding) =
      D.cutWeightSum (w' ∘ Φ.edgeEquiv) P Q := by
  rw [DirectedMultigraph.cutWeightSum_def, iso_cutArcs_map, Finset.sum_map,
    DirectedMultigraph.cutWeightSum_def]
  rfl

end NetworkConstruction

/-! ### Exact Cut-Capacity Transport and Net-Flux Conservation -/

section CutTransportAndFlux

variable {V E K : Type*}

/-- `TauCeti.cutBound` on multigraph edge assignments transports to the difference between forward
upper-bound cut weight and backward lower-bound cut weight. -/
@[simp]
theorem cutBound_toAssignment [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V E) (lo hi : E → K) (S : Finset V) :
    TauCeti.cutBound (D.toAssignment lo) (D.toAssignment hi) S =
      D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S := by
  rw [TauCeti.cutBound_def, D.arrowSum_toAssignment_eq_cutWeightSum,
    D.arrowSum_toAssignment_eq_cutWeightSum]

/-- `TauCeti.cutBound` on `boundedNetworkOfDirectedMultigraph` equals forward upper cut capacity
minus backward lower cut capacity. -/
theorem cutBound_boundedNetworkOfDirectedMultigraph [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V E) (lo hi : E → K)
    (hle : ∀ e, lo e ≤ hi e) (S : Finset V) :
    TauCeti.cutBound (boundedNetworkOfDirectedMultigraph D lo hi hle).lower
        (boundedNetworkOfDirectedMultigraph D lo hi hle).upper S =
      D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S :=
  cutBound_toAssignment D lo hi S

/-- `TauCeti.cutBound` on a zero-lower-bound multigraph assignment equals `D.cutWeightSum cap S Sᶜ`.
-/
theorem cutBound_zero_toAssignment_eq_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] (D : DirectedMultigraph V E) (cap : E → K) (S : Finset V) :
    TauCeti.cutBound (0 : TauCeti.Assignment D.Arrow K) (D.toAssignment cap) S =
      D.cutWeightSum cap S Sᶜ := by
  rw [TauCeti.cutBound_zero_left, D.arrowSum_toAssignment_eq_cutWeightSum]

/-- `TauCeti.cutBound` on `networkOfDirectedMultigraph` equals the outgoing `cutWeightSum`. -/
@[simp]
theorem cutBound_networkOfDirectedMultigraph [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V E) (cap : E → K)
    (hcap : ∀ e, 0 ≤ cap e) (S : Finset V) :
    TauCeti.cutBound (networkOfDirectedMultigraph D cap hcap).lower
        (networkOfDirectedMultigraph D cap hcap).upper S =
      D.cutWeightSum cap S Sᶜ :=
  cutBound_zero_toAssignment_eq_cutWeightSum D cap S

/-- Complementing the cut swaps forward and backward sets in `cutBound_networkOfDirectedMultigraph`.
-/
theorem cutBound_networkOfDirectedMultigraph_compl [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LE K] (D : DirectedMultigraph V E) (cap : E → K)
    (hcap : ∀ e, 0 ≤ cap e) (S : Finset V) :
    TauCeti.cutBound (networkOfDirectedMultigraph D cap hcap).lower
        (networkOfDirectedMultigraph D cap hcap).upper Sᶜ =
      D.cutWeightSum cap Sᶜ S := by
  rw [cutBound_networkOfDirectedMultigraph, compl_compl]

/-- General cut divergence identity over any additive commutative group `K`: net flux leaving `S`
equals the sum of vertex net outflows over `S`. -/
theorem cutWeightSum_sub_compl_eq_sum_outflow_sub_inflow [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] (D : DirectedMultigraph V E) (f : E → K) (S : Finset V) :
    D.cutWeightSum f S Sᶜ - D.cutWeightSum f Sᶜ S =
      ∑ v ∈ S, (D.outflow f v - D.inflow f v) := by
  have h := TauCeti.sum_excessAt_eq_arrowSum_sub (D.toAssignment f) S
  rw [D.arrowSum_toAssignment_eq_cutWeightSum, D.arrowSum_toAssignment_eq_cutWeightSum] at h
  have hsum :
      ∑ v ∈ S, (D.outflow f v - D.inflow f v) =
        -∑ v ∈ S, TauCeti.excessAt (D.toAssignment f) v := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [D.excessAt_toAssignment, D.inflow_def, D.outflow_def, neg_sub]
  rw [hsum, h, neg_sub]

/-- Global flux conservation: summing `outflow - inflow` over all vertices vanishes. -/
theorem sum_outflow_sub_inflow_univ [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K]
    (D : DirectedMultigraph V E) (f : E → K) :
    ∑ v : V, (D.outflow f v - D.inflow f v) = 0 := by
  have h := cutWeightSum_sub_compl_eq_sum_outflow_sub_inflow D f Finset.univ
  simp only [compl_univ, cutWeightSum_empty_right, cutWeightSum_empty_left, sub_self] at h
  exact h.symm

/-- **Net-flux conservation across terminal cuts.** For any `TauCeti.BoundedFlow` on a directed
multigraph and any vertex set `S` containing `s` and excluding `t`, the flow value equals the
forward cut weight sum minus the backward cut weight sum across `(S, Sᶜ)`. -/
theorem boundedFlow_cutWeightSum_eq [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [Preorder K] {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V}
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val = D.cutWeightSum (D.ofAssignment f.toFun) S Sᶜ -
      D.cutWeightSum (D.ofAssignment f.toFun) Sᶜ S := by
  have hassign : D.toAssignment (D.ofAssignment f.toFun) = f.toFun :=
    (D.assignmentEquiv K).apply_symm_apply f.toFun
  rw [f.val_eq_arrowSum_sub hs ht]
  conv_lhs => rw [← hassign]
  rw [D.arrowSum_toAssignment_eq_cutWeightSum, D.arrowSum_toAssignment_eq_cutWeightSum]

/-- Net flux across the complementary cut `(Sᶜ, S)` negates the bounded flow value. -/
theorem boundedFlow_cutWeightSum_compl_eq [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [Preorder K] {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V}
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    D.cutWeightSum (D.ofAssignment f.toFun) Sᶜ S -
        D.cutWeightSum (D.ofAssignment f.toFun) S Sᶜ = -f.val := by
  rw [boundedFlow_cutWeightSum_eq f hs ht, neg_sub]

/-- Net-flux conservation expressed via `TauCeti.TerminalCut.IsAdmissible`. -/
theorem boundedFlow_cutWeightSum_eq_of_isAdmissible [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [Preorder K] {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V}
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    {S : Finset V} (hS : TauCeti.TerminalCut.IsAdmissible {s} {t} S) :
    f.val = D.cutWeightSum (D.ofAssignment f.toFun) S Sᶜ -
      D.cutWeightSum (D.ofAssignment f.toFun) Sᶜ S := by
  obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS
  exact boundedFlow_cutWeightSum_eq f hs ht

/-- Pointwise weak duality for a bounded flow against an arbitrary separating cut `(S, Sᶜ)`. -/
theorem boundedFlow_val_le_cutWeightSum_sub [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [Preorder K] [AddLeftMono K] {D : DirectedMultigraph V E}
    {lo hi : E → K} {s t : V}
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val ≤ D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S := by
  simpa only [cutBound_toAssignment] using f.val_le_cutBound hs ht

/-- Pointwise weak duality for an ordinary `TauCeti.Flow` against an arbitrary separating cut. -/
theorem flow_val_le_cutWeightSum [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [Preorder K] [AddLeftMono K] {D : DirectedMultigraph V E}
    {cap : E → K} {s t : V} (f : TauCeti.Flow (D.toAssignment cap) s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val ≤ D.cutWeightSum cap S Sᶜ := by
  simpa only [D.arrowSum_toAssignment_eq_cutWeightSum] using f.val_le_arrowSum hs ht

end CutTransportAndFlux

/-! ### Weak Duality Against Terminal Minimum Cuts and Residual Optimality -/

section WeakAndStrongDuality

variable {V E K : Type*}

/-- **Weak duality for general networks.** For any `TauCeti.Network` and distinct terminals `s ≠ t`,
the value of every bounded `s`–`t` flow is bounded above by the terminal minimum cut value of
`TauCeti.cutBound N.lower N.upper`. -/
theorem weakDuality_network_val_le_minimumValue [Fintype V] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (N : TauCeti.Network K V) [∀ x y, Fintype (N.Hom x y)] {s t : V} (hst : s ≠ t)
    (f : N.BoundedFlow s t) :
    f.val ≤ TauCeti.TerminalCut.minimumValue (TauCeti.cutBound N.lower N.upper)
      (Finset.disjoint_singleton.mpr hst) := by
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum (TauCeti.cutBound N.lower N.upper)
    (Finset.disjoint_singleton.mpr hst)
  obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
  have hval :
      TauCeti.cutBound N.lower N.upper S =
        TauCeti.TerminalCut.minimumValue (TauCeti.cutBound N.lower N.upper)
          (Finset.disjoint_singleton.mpr hst) :=
    ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hS).2
  exact hval ▸ f.val_le_cutBound hs ht

/-- **Weak duality on directed multigraphs.** For distinct terminals `s ≠ t`, the value of any
`TauCeti.BoundedFlow` on `D` is at most the terminal minimum cut value of
`S ↦ D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S`. -/
theorem weakDuality_val_le_minimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    f.val ≤ TauCeti.TerminalCut.minimumValue
      (fun S ↦ D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S)
      (Finset.disjoint_singleton.mpr hst) := by
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum
    (fun S ↦ D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S)
    (Finset.disjoint_singleton.mpr hst)
  obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
  have hval :
      D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S =
        TauCeti.TerminalCut.minimumValue
          (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
          (Finset.disjoint_singleton.mpr hst) :=
    ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hS).2
  exact hval ▸ boundedFlow_val_le_cutWeightSum_sub f hs ht

/-- Weak duality for zero-lower-bound ordinary `TauCeti.Flow`s against `cutWeightSum` terminal
minimum cuts. -/
theorem weakDuality_flow_val_le_minimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {cap : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.Flow (D.toAssignment cap) s t) :
    f.val ≤ TauCeti.TerminalCut.minimumValue
      (fun S ↦ D.cutWeightSum cap S Sᶜ) (Finset.disjoint_singleton.mpr hst) := by
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum
    (fun S ↦ D.cutWeightSum cap S Sᶜ) (Finset.disjoint_singleton.mpr hst)
  obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
  have hval :
      D.cutWeightSum cap S Sᶜ =
        TauCeti.TerminalCut.minimumValue (fun T ↦ D.cutWeightSum cap T Tᶜ)
          (Finset.disjoint_singleton.mpr hst) :=
    ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hS).2
  exact hval ▸ flow_val_le_cutWeightSum f hs ht

/-- Weak duality phrased with `TauCeti.TerminalCut.pairMinimumValue`. -/
theorem weakDuality_flow_val_le_pairMinimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {cap : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.Flow (D.toAssignment cap) s t) :
    f.val ≤ TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) s t := by
  rw [TauCeti.TerminalCut.pairMinimumValue_of_ne _ hst]
  exact weakDuality_flow_val_le_minimumValue hst f

/-- **Complementary slackness.** A bounded `s`–`t` flow on `D` attains the cut bound of a separating
cut `(S, Sᶜ)` if and only if every forward cut arc is saturated at `hi` and every backward cut arc
sits at its lower bound `lo`. -/
theorem boundedFlow_val_eq_cutWeightSum_iff [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [PartialOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V}
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) :
    f.val = D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S ↔
      (∀ e ∈ D.cutArcs S Sᶜ, D.ofAssignment f.toFun e = hi e) ∧
      (∀ e ∈ D.cutArcs Sᶜ S, D.ofAssignment f.toFun e = lo e) := by
  rw [← cutBound_toAssignment, f.val_eq_cutBound_iff hs ht]
  constructor
  · intro h
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨hsrc, htgt⟩ := (D.mem_cutArcs S Sᶜ e).mp he
      have hz := h (D.src e) hsrc (D.tgt e) (Finset.mem_compl.mp htgt)
        (Sum.inl ⟨e, rfl, rfl⟩)
      rw [TauCeti.residualCapacity_inl, D.toAssignment_apply, sub_eq_zero] at hz
      exact hz.symm
    · obtain ⟨hsrc, htgt⟩ := (D.mem_cutArcs Sᶜ S e).mp he
      have hz := h (D.tgt e) htgt (D.src e) (Finset.mem_compl.mp hsrc)
        (Sum.inr ⟨e, rfl, rfl⟩)
      rw [TauCeti.residualCapacity_inr, D.toAssignment_apply, sub_eq_zero] at hz
      exact hz
  · rintro ⟨hfwd, hbwd⟩ v hv w hw a
    rcases a with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
    · rw [TauCeti.residualCapacity_inl, D.toAssignment_apply, sub_eq_zero]
      exact (hfwd e ((D.mem_cutArcs S Sᶜ e).mpr ⟨hv, Finset.mem_compl.mpr hw⟩)).symm
    · rw [TauCeti.residualCapacity_inr, D.toAssignment_apply, sub_eq_zero]
      exact hbwd e ((D.mem_cutArcs Sᶜ S e).mpr ⟨Finset.mem_compl.mpr hw, hv⟩)

/-- **Four-way optimality characterization.** For a bounded `s`–`t` flow on `D` between distinct
terminals `s ≠ t`, the following are equivalent:
1. `f` is maximum among all bounded `s`–`t` flows;
2. `t` is not positively reachable from `s` in the residual network of `f`;
3. there is a minimum terminal cut `S` separating `{s}` from `{t}` whose cut bound equals `f.val`;
4. `f.val` equals `TauCeti.TerminalCut.minimumValue` of the multigraph cut bound function. -/
theorem tfae_boundedFlow_isMaximum_terminalCut [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    List.TFAE
      [f.IsMaximum,
       ¬ TauCeti.PositiveReachable
           (TauCeti.residualCapacity (D.toAssignment lo) (D.toAssignment hi) f.toFun) s t,
       ∃ S : Finset V,
         TauCeti.TerminalCut.IsMinimum
           (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T) {s} {t} S ∧
         f.val = D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S,
       f.val = TauCeti.TerminalCut.minimumValue
         (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
         (Finset.disjoint_singleton.mpr hst)] := by
  tfae_have 1 → 2 := fun hmax ↦
    ((f.tfae_isMaximum hst).out 1 2).mp hmax
  tfae_have 2 → 3 := fun hnreach ↦ by
    obtain ⟨S, hs, ht, hcut⟩ := ((f.tfae_isMaximum hst).out 2 3).mp hnreach
    rw [cutBound_toAssignment] at hcut
    refine ⟨S, TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨hs, ht, fun T hsT htT ↦ ?_⟩, hcut⟩
    rw [← hcut]
    exact boundedFlow_val_le_cutWeightSum_sub f hsT htT
  tfae_have 3 → 4 := by
    rintro ⟨S, hSmin, hval⟩
    rw [hval]
    exact ((TauCeti.TerminalCut.isMinimum_iff_value_eq
      (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
      (Finset.disjoint_singleton.mpr hst)).mp hSmin).2
  tfae_have 4 → 1 := fun hval ↦ by
    obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum
      (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
      (Finset.disjoint_singleton.mpr hst)
    obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
    have hSeq :
        D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S =
          TauCeti.TerminalCut.minimumValue
            (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
            (Finset.disjoint_singleton.mpr hst) :=
      ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hS).2
    refine f.isMaximum_of_val_eq_cutBound hs ht ?_
    rw [cutBound_toAssignment, hval, ← hSeq]
  tfae_finish

/-- **Max-flow / terminal minimum-cut optimality criterion.** A bounded `s`–`t` flow between
distinct terminals is maximum if and only if its value equals the terminal minimum cut value of
the multigraph cut bound function. -/
theorem maxFlow_eq_terminalMinimumCut_iff [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    f.IsMaximum ↔
      f.val = TauCeti.TerminalCut.minimumValue
        (fun S ↦ D.cutWeightSum hi S Sᶜ - D.cutWeightSum lo Sᶜ S)
        (Finset.disjoint_singleton.mpr hst) :=
  (tfae_boundedFlow_isMaximum_terminalCut hst f).out 1 4

/-- Zero-lower-bound specialization of `maxFlow_eq_terminalMinimumCut_iff` for ordinary
`TauCeti.Flow`s. -/
theorem flow_isMaximum_iff_val_eq_minimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {cap : E → K} {s t : V} (hst : s ≠ t)
    (f : TauCeti.Flow (D.toAssignment cap) s t) :
    f.IsMaximum ↔
      f.val = TauCeti.TerminalCut.minimumValue
        (fun S ↦ D.cutWeightSum cap S Sᶜ) (Finset.disjoint_singleton.mpr hst) := by
  constructor
  · intro hf
    obtain ⟨S, hs, ht, hcut⟩ := hf.exists_val_eq_arrowSum hst
    rw [D.arrowSum_toAssignment_eq_cutWeightSum] at hcut
    refine le_antisymm (weakDuality_flow_val_le_minimumValue hst f) ?_
    rw [hcut]
    exact TauCeti.TerminalCut.minimumValue_le (fun T ↦ D.cutWeightSum cap T Tᶜ)
      (Finset.disjoint_singleton.mpr hst) (TauCeti.TerminalCut.isAdmissible_singleton.mpr ⟨hs, ht⟩)
  · intro hval
    obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum (fun T ↦ D.cutWeightSum cap T Tᶜ)
      (Finset.disjoint_singleton.mpr hst)
    obtain ⟨hs, ht⟩ := TauCeti.TerminalCut.isAdmissible_singleton.mp hS.admissible
    have hSeq :
        D.cutWeightSum cap S Sᶜ =
          TauCeti.TerminalCut.minimumValue (fun T ↦ D.cutWeightSum cap T Tᶜ)
            (Finset.disjoint_singleton.mpr hst) :=
      ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hS).2
    rw [← TauCeti.Flow.isMaximum_toBoundedFlow]
    refine f.toBoundedFlow.isMaximum_of_val_eq_cutBound hs ht ?_
    rw [cutBound_zero_toAssignment_eq_cutWeightSum, hval, ← hSeq]

/-- **Strong duality (bounded flows).** Whenever a feasible bounded `s`–`t` flow exists between
distinct terminals, there exists a maximum bounded `s`–`t` flow attaining the terminal minimum cut
value, together with a witnessing minimum terminal cut. -/
theorem exists_boundedFlow_val_eq_minimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V} (hst : s ≠ t)
    (f₀ : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    ∃ (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) (S : Finset V),
      f.IsMaximum ∧
      TauCeti.TerminalCut.IsMinimum
        (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T) {s} {t} S ∧
      f.val = TauCeti.TerminalCut.minimumValue
        (fun T ↦ D.cutWeightSum hi T Tᶜ - D.cutWeightSum lo Tᶜ T)
        (Finset.disjoint_singleton.mpr hst) := by
  obtain ⟨f, hf⟩ := f₀.exists_isMaximum
  obtain ⟨S, hSmin, -⟩ := ((tfae_boundedFlow_isMaximum_terminalCut hst f).out 1 3).mp hf
  exact ⟨f, S, hf, hSmin, (maxFlow_eq_terminalMinimumCut_iff hst f).mp hf⟩

/-- **Strong duality (ordinary flows).** For nonnegative capacities `cap : E → K` and distinct
terminals `s ≠ t`, there exists a maximum ordinary `s`–`t` flow attaining
`TauCeti.TerminalCut.pairMinimumValue (fun S ↦ D.cutWeightSum cap S Sᶜ) s t`. -/
theorem exists_flow_val_eq_minimumValue [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (D : DirectedMultigraph V E) {cap : E → K} (hcap : ∀ e, 0 ≤ cap e)
    {s t : V} (hst : s ≠ t) :
    ∃ (f : TauCeti.Flow (D.toAssignment cap) s t) (S : Finset V),
      f.IsMaximum ∧
      TauCeti.TerminalCut.IsMinimum (fun T ↦ D.cutWeightSum cap T Tᶜ) {s} {t} S ∧
      f.val = TauCeti.TerminalCut.pairMinimumValue (fun T ↦ D.cutWeightSum cap T Tᶜ) s t := by
  have hcap' : (0 : TauCeti.Assignment D.Arrow K) ≤ D.toAssignment cap := fun _ _ a ↦ hcap a.1
  obtain ⟨f, hf⟩ := TauCeti.Flow.exists_isMaximum (s := s) (t := t) hcap'
  have hval := (flow_isMaximum_iff_val_eq_minimumValue hst f).mp hf
  obtain ⟨S, hS⟩ := TauCeti.TerminalCut.exists_minimum
    (fun T ↦ D.cutWeightSum cap T Tᶜ) (Finset.disjoint_singleton.mpr hst)
  refine ⟨f, S, hf, hS, ?_⟩
  rw [TauCeti.TerminalCut.pairMinimumValue_of_ne _ hst, hval]

end WeakAndStrongDuality

/-! ### Functoriality and Integrality Preservation -/

section Integrality

variable {V E K L : Type*}

/-- Push a `TauCeti.BoundedFlow` forward along a monotone additive group homomorphism `φ : K →+ L`.
-/
def mapBoundedFlow [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K] [Preorder K]
    [AddCommGroup L] [Preorder L] {D : DirectedMultigraph V E}
    {lo hi : E → K} {s t : V} (φ : K →+ L) (hφ : Monotone φ)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    TauCeti.BoundedFlow (D.toAssignment (φ ∘ lo)) (D.toAssignment (φ ∘ hi)) s t where
  toFun := f.toFun.map φ
  mem_Icc := ⟨fun _ _ a ↦ hφ (f.lower_le a), fun _ _ a ↦ hφ (f.le_upper a)⟩
  conserve v hvs hvt := by
    rw [← TauCeti.map_excessAt φ f.toFun v, f.conserve v hvs hvt, map_zero]

@[simp]
theorem mapBoundedFlow_toFun [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K] [Preorder K]
    [AddCommGroup L] [Preorder L] {D : DirectedMultigraph V E}
    {lo hi : E → K} {s t : V} (φ : K →+ L) (hφ : Monotone φ)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    (mapBoundedFlow φ hφ f).toFun = f.toFun.map φ := by
  rfl

@[simp]
theorem mapBoundedFlow_val [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K] [Preorder K]
    [AddCommGroup L] [Preorder L] {D : DirectedMultigraph V E}
    {lo hi : E → K} {s t : V} (φ : K →+ L) (hφ : Monotone φ)
    (f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t) :
    (mapBoundedFlow φ hφ f).val = φ f.val := by
  rw [TauCeti.BoundedFlow.val_def, mapBoundedFlow_toFun, ← TauCeti.map_excessAt φ f.toFun t,
    ← TauCeti.BoundedFlow.val_def]

/-- Bidirectional equivalence between integer flows `DirectedMultigraph.IsIntFlow` and integral
`TauCeti.BoundedFlow`s for natural-number capacities `cap : E → ℕ`. -/
def isIntFlowEquivBoundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (s t : V) (cap : E → ℕ) :
    {f : E → ℕ // D.IsIntFlow s t cap f} ≃
      TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
        (D.toAssignment fun e ↦ (cap e : ℤ)) s t where
  toFun f := f.2.toBoundedFlow
  invFun g := ⟨D.ofBoundedFlow g, D.isIntFlow_ofBoundedFlow g⟩
  left_inv f := by
    ext e
    change (D.ofAssignment f.2.toBoundedFlow.toFun e).toNat = f.1 e
    rw [f.2.toBoundedFlow_toFun, D.ofAssignment_apply, D.toAssignment_apply]
    exact Int.toNat_natCast (f.1 e)
  right_inv g := by
    apply TauCeti.BoundedFlow.ext
    funext u v ⟨e, hs, ht⟩
    subst hs; subst ht
    rw [DirectedMultigraph.IsIntFlow.toBoundedFlow_toFun, DirectedMultigraph.toAssignment_apply]
    change ((D.ofAssignment g.toFun e).toNat : ℤ) = g.toFun ⟨e, rfl, rfl⟩
    rw [D.ofAssignment_apply]
    exact Int.toNat_of_nonneg (g.lower_le ⟨e, rfl, rfl⟩)

@[simp]
theorem isIntFlowEquivBoundedFlow_val [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (s t : V) (cap : E → ℕ)
    (f : {f : E → ℕ // D.IsIntFlow s t cap f}) :
    (isIntFlowEquivBoundedFlow D s t cap f).val = D.intFlowValue s f.1 := by
  exact f.2.toBoundedFlow_val

@[simp]
theorem isIntFlowEquivBoundedFlow_symm_val [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) (s t : V) (cap : E → ℕ)
    (g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ)
      (D.toAssignment fun e ↦ (cap e : ℤ)) s t) :
    D.intFlowValue s ((isIntFlowEquivBoundedFlow D s t cap).symm g).1 = g.val := by
  exact D.intFlowValue_ofBoundedFlow g

/-- **Integrality preservation for integer-valued capacities.** Over any linearly ordered ring `R`,
a finite directed multigraph with nonnegative integer capacities `cap : E → ℤ` admits a maximum
bounded `s`–`t` flow over `R` whose arc values are integer casts lying in `[0, cap e]`. -/
theorem integralBoundedFlow_of_intCapacity [Fintype V] [Fintype E] [DecidableEq V]
    {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (D : DirectedMultigraph V E) {s t : V} (cap : E → ℤ) (hcap : ∀ e, 0 ≤ cap e) :
    ∃ f : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow R)
        (D.toAssignment fun e ↦ (cap e : R)) s t,
      f.IsMaximum ∧
      ∀ e : E, ∃ z : ℤ, 0 ≤ z ∧ z ≤ cap e ∧ D.ofAssignment f.toFun e = (z : R) := by
  have hcapZ : (0 : TauCeti.Assignment D.Arrow ℤ) ≤ D.toAssignment cap := fun _ _ a ↦ hcap a.1
  obtain ⟨g, hgmax⟩ := TauCeti.Flow.exists_isMaximum (s := s) (t := t) hcapZ
  have hmono : Monotone (Int.castAddHom R) := fun a b hab ↦ Int.cast_mono hab
  let fR : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow R)
      (D.toAssignment fun e ↦ (cap e : R)) s t :=
    { toFun := g.toFun.map (Int.castAddHom R)
      mem_Icc := ⟨fun _ _ a ↦ by simpa using hmono (g.lower_le a),
        fun _ _ a ↦ by simpa using hmono (g.le_upper a)⟩
      conserve := fun v hvs hvt ↦ by
        rw [← TauCeti.map_excessAt (Int.castAddHom R) g.toFun v, g.conserve v hvs hvt, map_zero] }
  have hfR_val : fR.val = (g.val : R) := by
    rw [TauCeti.BoundedFlow.val_def]
    change TauCeti.excessAt (g.toFun.map (Int.castAddHom R)) t = (g.val : R)
    rw [← TauCeti.map_excessAt (Int.castAddHom R) g.toFun t, ← TauCeti.BoundedFlow.val_def]
    rfl
  refine ⟨fR, ?_, fun e ↦ ⟨D.ofAssignment g.toFun e, g.lower_le ⟨e, rfl, rfl⟩,
    g.le_upper ⟨e, rfl, rfl⟩, rfl⟩⟩
  by_cases hst : s = t
  · exact TauCeti.BoundedFlow.isMaximum_of_eq hst fR
  · obtain ⟨S, hs, ht, hcut⟩ := hgmax.exists_val_eq_arrowSum hst
    refine fR.isMaximum_of_val_eq_cutBound hs ht ?_
    rw [hfR_val, hcut, D.arrowSum_toAssignment_eq_cutWeightSum,
      cutBound_zero_toAssignment_eq_cutWeightSum]
    simpa only [Int.coe_castAddHom] using map_cutWeightSum (Int.castAddHom R) D cap S Sᶜ

/-- **Additive-subgroup integrality for bounded flows.** If lower bounds, upper bounds, and an
initial feasible bounded `s`–`t` flow on `D` all take values in an additive subgroup `H`, then there
exists a maximum bounded `s`–`t` flow whose edge values remain in `H`. -/
theorem exists_isMaximum_boundedFlow_mem_subgroup [Fintype V] [Fintype E] [DecidableEq V]
    [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    {D : DirectedMultigraph V E} {lo hi : E → K} {s t : V} (H : AddSubgroup K)
    (hlo : ∀ e, lo e ∈ H) (hhi : ∀ e, hi e ∈ H)
    (f₀ : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t)
    (hf₀ : ∀ e, D.ofAssignment f₀.toFun e ∈ H) :
    ∃ f : TauCeti.BoundedFlow (D.toAssignment lo) (D.toAssignment hi) s t,
      f.IsMaximum ∧ ∀ e : E, D.ofAssignment f.toFun e ∈ H := by
  obtain ⟨f, hfmax, hfH⟩ :=
    TauCeti.BoundedFlow.exists_isMaximum_mem (Q := D.Arrow)
      (lo := D.toAssignment lo) (hi := D.toAssignment hi) H
      (fun _ _ a ↦ hlo a.1) (fun _ _ a ↦ hhi a.1)
      f₀ (fun u v ⟨e, hs, ht⟩ ↦ by subst hs; subst ht; exact hf₀ e)
  exact ⟨f, hfmax, fun e ↦ hfH ⟨e, rfl, rfl⟩⟩

/-- **Exact integer rounding on directed multigraphs.** Any rational flow with integer capacities
and integer flow value `q` admits an integer-valued flow on `D` of the exact same value `q`. -/
theorem exists_integral_rounding_boundedFlow [Fintype V] [Fintype E] [DecidableEq V]
    (D : DirectedMultigraph V E) {cap : E → ℤ} {s t : V}
    (f : TauCeti.Flow (D.toAssignment fun e ↦ (cap e : ℚ)) s t) (q : ℤ) (hq : f.val = (q : ℚ)) :
    ∃ g : TauCeti.Flow (D.toAssignment cap) s t, g.val = q := by
  have hmap : (D.toAssignment cap).map (Int.castAddHom ℚ) =
      D.toAssignment fun e ↦ (cap e : ℚ) := rfl
  exact TauCeti.Flow.exists_integerRounding (cap := D.toAssignment cap) (hmap ▸ f) q hq

end Integrality

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def bridgeWitnessDigraph : DirectedMultigraph (Fin 4) (Fin 5) where
  src := ![0, 0, 0, 1, 2]
  tgt := ![1, 1, 2, 3, 3]

private def bridgeWitnessCap : Fin 5 → ℤ := ![2, 1, 2, 2, 2]

private def bridgeWitnessFlowOpt : Fin 5 → ℤ := ![2, 0, 2, 2, 2]

private def bridgeWitnessFlowSub : Fin 5 → ℤ := ![1, 0, 0, 1, 0]

private lemma bridgeWitnessCap_nonneg : ∀ e : Fin 5, 0 ≤ bridgeWitnessCap e := by
  intro e
  fin_cases e <;> decide

private def bridgeWitnessBoundedOpt :
    TauCeti.BoundedFlow (0 : TauCeti.Assignment bridgeWitnessDigraph.Arrow ℤ)
      (bridgeWitnessDigraph.toAssignment bridgeWitnessCap) 0 3 where
  toFun := bridgeWitnessDigraph.toAssignment bridgeWitnessFlowOpt
  mem_Icc := by
    constructor
    · intro u v ⟨e, _, _⟩
      change (0 : ℤ) ≤ bridgeWitnessFlowOpt e
      fin_cases e <;> decide
    · intro u v ⟨e, _, _⟩
      change bridgeWitnessFlowOpt e ≤ bridgeWitnessCap e
      fin_cases e <;> decide
  conserve := by
    intro v hv0 hv3
    rw [bridgeWitnessDigraph.excessAt_toAssignment]
    fin_cases v
    · exact absurd rfl hv0
    · decide
    · decide
    · exact absurd rfl hv3

private def bridgeWitnessBoundedSub :
    TauCeti.BoundedFlow (0 : TauCeti.Assignment bridgeWitnessDigraph.Arrow ℤ)
      (bridgeWitnessDigraph.toAssignment bridgeWitnessCap) 0 3 where
  toFun := bridgeWitnessDigraph.toAssignment bridgeWitnessFlowSub
  mem_Icc := by
    constructor
    · intro u v ⟨e, _, _⟩
      change (0 : ℤ) ≤ bridgeWitnessFlowSub e
      fin_cases e <;> decide
    · intro u v ⟨e, _, _⟩
      change bridgeWitnessFlowSub e ≤ bridgeWitnessCap e
      fin_cases e <;> decide
  conserve := by
    intro v hv0 hv3
    rw [bridgeWitnessDigraph.excessAt_toAssignment]
    fin_cases v
    · exact absurd rfl hv0
    · decide
    · decide
    · exact absurd rfl hv3

private lemma bridgeWitnessBoundedOpt_val : bridgeWitnessBoundedOpt.val = 4 := by
  rw [TauCeti.BoundedFlow.val_def]
  change TauCeti.excessAt (bridgeWitnessDigraph.toAssignment bridgeWitnessFlowOpt) 3 = 4
  rw [bridgeWitnessDigraph.excessAt_toAssignment]
  decide

private lemma bridgeWitnessBoundedSub_val : bridgeWitnessBoundedSub.val = 1 := by
  rw [TauCeti.BoundedFlow.val_def]
  change TauCeti.excessAt (bridgeWitnessDigraph.toAssignment bridgeWitnessFlowSub) 3 = 1
  rw [bridgeWitnessDigraph.excessAt_toAssignment]
  decide

private lemma bridgeWitnessCut_val :
    bridgeWitnessDigraph.cutWeightSum bridgeWitnessCap ({0, 1, 2} : Finset (Fin 4))
      ({0, 1, 2} : Finset (Fin 4))ᶜ = 4 := by
  rw [DirectedMultigraph.cutWeightSum_def, DirectedMultigraph.cutArcs_def]
  decide

private lemma bridgeWitness_minVal_eq_four :
    TauCeti.TerminalCut.minimumValue
      (fun T ↦ bridgeWitnessDigraph.cutWeightSum bridgeWitnessCap T Tᶜ)
      (Finset.disjoint_singleton.mpr (by decide : (0 : Fin 4) ≠ 3)) = 4 := by
  have hminS : TauCeti.TerminalCut.IsMinimum
      (fun T ↦ bridgeWitnessDigraph.cutWeightSum bridgeWitnessCap T Tᶜ)
      {0} {3} ({0, 1, 2} : Finset (Fin 4)) := by
    refine TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨by decide, by decide, ?_⟩
    intro T h0T h3T
    have hle := bridgeWitnessBoundedOpt.val_le_cutBound h0T h3T
    rw [bridgeWitnessBoundedOpt_val, cutBound_zero_toAssignment_eq_cutWeightSum] at hle
    rw [bridgeWitnessCut_val]
    exact hle
  rw [← ((TauCeti.TerminalCut.isMinimum_iff_value_eq _ _).mp hminS).2, bridgeWitnessCut_val]

/-- Concrete positive non-vacuity witness on a four-vertex, five-arc directed multigraph with
parallel arcs (`0, 1 : Fin 5` from `0` to `1`) and heterogeneous capacities `![2, 1, 2, 2, 2]`:
demonstrates `networkOfDirectedMultigraph`, net-flux conservation (`boundedFlow_cutWeightSum_eq`),
a maximum bounded flow of value `4`, a matching minimum terminal cut `{0, 1, 2}` of capacity `4`,
absence of a residual `0`–`3` path, and non-injectivity of arc endpoints. -/
theorem witness_boundedFlowMultigraphBridge :
    let D : DirectedMultigraph (Fin 4) (Fin 5) :=
      { src := ![0, 0, 0, 1, 2]
        tgt := ![1, 1, 2, 3, 3] }
    let cap : Fin 5 → ℤ := ![2, 1, 2, 2, 2]
    let hcap : ∀ e : Fin 5, 0 ≤ cap e := fun e ↦ by fin_cases e <;> decide
    let N := networkOfDirectedMultigraph D cap hcap
    let S : Finset (Fin 4) := {0, 1, 2}
    ∃ f : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ) (D.toAssignment cap) 0 3,
      N.upper ⟨(0 : Fin 5), rfl, rfl⟩ = 2 ∧
      f.val = 4 ∧
      TauCeti.cutBound N.lower N.upper S = 4 ∧
      f.IsMaximum ∧
      TauCeti.TerminalCut.IsMinimum (fun T ↦ D.cutWeightSum cap T Tᶜ) {0} {3} S ∧
      TauCeti.TerminalCut.minimumValue (fun T ↦ D.cutWeightSum cap T Tᶜ)
        (Finset.disjoint_singleton.mpr (by decide : (0 : Fin 4) ≠ 3)) = 4 ∧
      ¬ TauCeti.PositiveReachable
          (TauCeti.residualCapacity 0 (D.toAssignment cap) f.toFun) 0 3 ∧
      ¬ Function.Injective (fun e ↦ (D.src e, D.tgt e)) := by
  intro D cap hcap N S
  refine ⟨bridgeWitnessBoundedOpt, rfl, bridgeWitnessBoundedOpt_val, ?_, ?_, ?_,
    bridgeWitness_minVal_eq_four, ?_, ?_⟩
  · change TauCeti.cutBound
      (networkOfDirectedMultigraph bridgeWitnessDigraph bridgeWitnessCap
        bridgeWitnessCap_nonneg).lower
      (networkOfDirectedMultigraph bridgeWitnessDigraph bridgeWitnessCap
        bridgeWitnessCap_nonneg).upper S = 4
    rw [cutBound_networkOfDirectedMultigraph, bridgeWitnessCut_val]
  · refine bridgeWitnessBoundedOpt.isMaximum_of_val_eq_cutBound (S := S) (by decide) (by decide) ?_
    rw [bridgeWitnessBoundedOpt_val, cutBound_zero_toAssignment_eq_cutWeightSum,
      bridgeWitnessCut_val]
  · refine TauCeti.TerminalCut.isMinimum_singleton_iff.mpr
      ⟨by decide, by decide, fun T h0T h3T ↦ ?_⟩
    have hle := bridgeWitnessBoundedOpt.val_le_cutBound h0T h3T
    rw [bridgeWitnessBoundedOpt_val, cutBound_zero_toAssignment_eq_cutWeightSum] at hle
    change bridgeWitnessDigraph.cutWeightSum bridgeWitnessCap ({0, 1, 2} : Finset (Fin 4))
      ({0, 1, 2} : Finset (Fin 4))ᶜ ≤ _
    rw [bridgeWitnessCut_val]
    exact hle
  · have hmax : bridgeWitnessBoundedOpt.IsMaximum := by
      refine bridgeWitnessBoundedOpt.isMaximum_of_val_eq_cutBound (S := S)
        (by decide) (by decide) ?_
      rw [bridgeWitnessBoundedOpt_val, cutBound_zero_toAssignment_eq_cutWeightSum,
        bridgeWitnessCut_val]
    exact ((bridgeWitnessBoundedOpt.tfae_isMaximum (by decide)).out 1 2).mp hmax
  · intro h
    have : (0 : Fin 5) = 1 := h rfl
    simp at this

/-- Negative sharpness witness on the same four-vertex network: there exists a suboptimal bounded
`0`–`3` flow of value `1` strictly below the minimum cut value `4` that fails `IsMaximum` and
admits a positive-capacity residual augmenting path from `0` to `3`. -/
theorem witness_not_maximum_suboptimalFlow :
    let D : DirectedMultigraph (Fin 4) (Fin 5) :=
      { src := ![0, 0, 0, 1, 2]
        tgt := ![1, 1, 2, 3, 3] }
    let cap : Fin 5 → ℤ := ![2, 1, 2, 2, 2]
    ∃ g : TauCeti.BoundedFlow (0 : TauCeti.Assignment D.Arrow ℤ) (D.toAssignment cap) 0 3,
      g.val = 1 ∧
      g.val < TauCeti.TerminalCut.minimumValue (fun T ↦ D.cutWeightSum cap T Tᶜ)
        (Finset.disjoint_singleton.mpr (by decide : (0 : Fin 4) ≠ 3)) ∧
      ¬ g.IsMaximum ∧
      TauCeti.PositiveReachable
        (TauCeti.residualCapacity 0 (D.toAssignment cap) g.toFun) 0 3 := by
  intro D cap
  have hlt : bridgeWitnessBoundedSub.val < 4 := by
    rw [bridgeWitnessBoundedSub_val]
    decide
  have hnmax : ¬ bridgeWitnessBoundedSub.IsMaximum := by
    intro h
    have hle := (TauCeti.BoundedFlow.isMaximum_iff.mp h) bridgeWitnessBoundedOpt
    rw [bridgeWitnessBoundedSub_val, bridgeWitnessBoundedOpt_val] at hle
    omega
  have hreach : TauCeti.PositiveReachable
      (TauCeti.residualCapacity 0 (bridgeWitnessDigraph.toAssignment bridgeWitnessCap)
        bridgeWitnessBoundedSub.toFun) 0 3 := by
    by_contra hnr
    exact hnmax (((bridgeWitnessBoundedSub.tfae_isMaximum (by decide)).out 1 2).mpr hnr)
  exact ⟨bridgeWitnessBoundedSub, bridgeWitnessBoundedSub_val,
    bridgeWitness_minVal_eq_four ▸ hlt, hnmax, hreach⟩

end Witnesses

end Combinatorics.NetworkCutInterop
