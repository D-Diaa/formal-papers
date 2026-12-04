module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import TauCeti.Combinatorics.Graph.Matching.Network
public import TauCeti.Combinatorics.Hall.Deficiency

import PaperLib.Combinatorics.Hall.BipartiteMatching
import PaperLib.Combinatorics.Hall.CriticalSet
import PaperLib.Combinatorics.Hall.MasterMap
import PaperLib.Combinatorics.Hall.Multiplicity
import PaperLib.Combinatorics.Hall.Permutation
import PaperLib.Combinatorics.Network.BipartiteCoupling
import PaperLib.Combinatorics.TrianglePacking.HallMatching
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import TauCeti.Combinatorics.Graph.Delete
import TauCeti.Combinatorics.Graph.Matching.Hall
import TauCeti.Combinatorics.Graph.Matching.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Matching.OrdinaryHall
import TauCeti.Combinatorics.Graph.Matching.VertexCover
import TauCeti.Combinatorics.Graph.Simple
import TauCeti.Combinatorics.Graph.VertexCover.SimpleGraph
import TauCeti.Combinatorics.Network.AugmentingPath
import TauCeti.Combinatorics.Network.Nonnegative
import TauCeti.Combinatorics.Network.ShortestAugmentation
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Bipartite Matching Networks, Hall Deficiency, and Clique-Free Non-Neighbor Transversals

This module bridges capacitated bipartite flow networks (`Graph.bipartiteNetwork`), Hall
deficiency (`Finset.hallDeficiency`), vertex cover duality (`SimpleGraph.vertexCoverNum`), and
clique-free non-neighbor transversals in `SimpleGraph.between` and induced bipartite graphs,
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- **Large-capacity thresholds**:
  `Combinatorics.GraphMatchingKonigInterop.bipartiteLargeCapacity_excludesInteriorEdge`,
  `Combinatorics.GraphMatchingKonigInterop.bipartiteLargeCapacity_le_arrowSum_of_crossing`, and
  monotonicity/positivity lemmas for `Graph.bipartiteLargeCapacity`.
- **Cut-cover bijections and max-flow min-cut duality**:
  `Combinatorics.GraphMatchingKonigInterop.bipartiteNetwork_unitCut_vertexCover_equiv`,
  `Combinatorics.GraphMatchingKonigInterop.bipartiteNetworkSmallCutVertexCoverEquiv`,
  `Combinatorics.GraphMatchingKonigInterop.\
bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover`,
  and `Combinatorics.GraphMatchingKonigInterop.bipartiteNetwork_maxFlow_eq_minCoverWeight`.
- **Hall deficiency bridges**:
  `Combinatorics.GraphMatchingKonigInterop.bipartiteNeighborFinset`,
  `Combinatorics.GraphMatchingKonigInterop.bipartiteNetwork_minCut_eq_card_sub_hallDeficiency`, and
  `Combinatorics.GraphMatchingKonigInterop.simpleGraph_hallDeficiency_eq_card_sub_vertexCoverNum`.
- **Clique-free non-neighbor matching, Hall deficiency, and network flow bridges**:
  `Combinatorics.GraphMatchingKonigInterop.cliqueFree_nonneighborMatching_bound`,
  `Combinatorics.GraphMatchingKonigInterop.cliqueFree_nonAdj_hallDeficiency_eq_zero`,
  `Combinatorics.GraphMatchingKonigInterop.cliqueFree_nonAdj_bipartiteFlow_exists`, together with
  positive (`C₄`) and negative (`K₄`, `K₂`, star) sharpness witnesses.
-/

public section

open Finset Function
open scoped Graph

universe u v

namespace Combinatorics.GraphMatchingKonigInterop

section LargeCapacityThresholds

/-- `Fintype` instance for arrows of `Graph.bipartiteNetwork G L R b`. -/
noncomputable scoped instance instFintypeBipartiteNetworkHom
    {α : Type u} {β : Type v} {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} {b : V(G) → ℕ} {v w : V(G) ⊕ Bool} :
    Fintype ((Graph.bipartiteNetwork G L R b).Hom v w) :=
  inferInstanceAs (Fintype (TauCeti.AuxTerminalHom (G.BipartiteHom L) L R v w))

/-- `Fintype` instance for actual vertices of `Graph.ofSimpleGraph H`. -/
noncomputable scoped instance instFintypeVertexSetOfSimpleGraph
    {V : Type u} [Fintype V] (H : SimpleGraph V) :
    Fintype V(Graph.ofSimpleGraph H) :=
  Fintype.ofFinite V(Graph.ofSimpleGraph H)

/-- `Fintype` instance for actual edges of `Graph.ofSimpleGraph H`. -/
noncomputable scoped instance instFintypeEdgeSetOfSimpleGraph
    {V : Type u} [Fintype V] (H : SimpleGraph V) :
    Fintype E(Graph.ofSimpleGraph H) :=
  Fintype.ofFinite E(Graph.ofSimpleGraph H)

variable {α : Type u} {β : Type v}

/-- `Graph.bipartiteLargeCapacity L b` is strictly positive. -/
theorem bipartiteLargeCapacity_pos {G : Graph α β} (L : Finset V(G)) (b : V(G) → ℕ) :
    0 < Graph.bipartiteLargeCapacity L b := by
  rw [Graph.bipartiteLargeCapacity_def]; exact Int.natCast_pos.mpr (Nat.succ_pos _)

/-- `Graph.bipartiteLargeCapacity L b` is nonnegative. -/
theorem bipartiteLargeCapacity_nonneg {G : Graph α β} (L : Finset V(G)) (b : V(G) → ℕ) :
    0 ≤ Graph.bipartiteLargeCapacity L b := (bipartiteLargeCapacity_pos L b).le

/-- Under unit vertex capacities, `Graph.bipartiteLargeCapacity L (fun _ ↦ 1)` is `L.card + 1`. -/
@[simp] theorem bipartiteLargeCapacity_unit {G : Graph α β} (L : Finset V(G)) :
    Graph.bipartiteLargeCapacity L (fun _ ↦ 1) = ((L.card + 1 : ℕ) : ℤ) := by
  rw [Graph.bipartiteLargeCapacity_def]; simp

/-- Monotonicity of `Graph.bipartiteLargeCapacity` in the left vertex set and vertex weights. -/
theorem bipartiteLargeCapacity_mono {G : Graph α β} {L₁ L₂ : Finset V(G)} {b₁ b₂ : V(G) → ℕ}
    (hL : L₁ ⊆ L₂) (hb : ∀ v ∈ L₁, b₁ v ≤ b₂ v) :
    Graph.bipartiteLargeCapacity L₁ b₁ ≤ Graph.bipartiteLargeCapacity L₂ b₂ := by
  rw [Graph.bipartiteLargeCapacity_def, Graph.bipartiteLargeCapacity_def]
  exact_mod_cast Nat.add_le_add_right
    ((Finset.sum_le_sum hb).trans (Finset.sum_le_sum_of_subset hL)) 1

/-- Monotonicity of `Graph.bipartiteLargeCapacity` in the left vertex set. -/
theorem bipartiteLargeCapacity_mono_left {G : Graph α β} {L₁ L₂ : Finset V(G)} (b : V(G) → ℕ)
    (hL : L₁ ⊆ L₂) : Graph.bipartiteLargeCapacity L₁ b ≤ Graph.bipartiteLargeCapacity L₂ b :=
  bipartiteLargeCapacity_mono hL fun _ _ ↦ le_rfl

/-- Monotonicity of `Graph.bipartiteLargeCapacity` in the vertex capacity function. -/
theorem bipartiteLargeCapacity_mono_weight {G : Graph α β} (L : Finset V(G)) {b₁ b₂ : V(G) → ℕ}
    (hb : ∀ v ∈ L, b₁ v ≤ b₂ v) :
    Graph.bipartiteLargeCapacity L b₁ ≤ Graph.bipartiteLargeCapacity L b₂ :=
  bipartiteLargeCapacity_mono Subset.rfl hb

/-- Rewriting the upper-capacity cut sum of `Graph.bipartiteNetwork` as `bipartiteCapacity`. -/
@[simp] theorem arrowSum_bipartiteNetwork_upper_eq {G : Graph α β} [DecidableEq V(G)] [Fintype E(G)]
    (L R : Finset V(G)) (b : V(G) → ℕ) (S T : Finset (V(G) ⊕ Bool)) :
    TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S T =
      TauCeti.arrowSum (Graph.bipartiteCapacity L R b) S T := (rfl)

/-- A cut `S` of `Graph.bipartiteNetwork G L R b` with capacity below
`Graph.bipartiteLargeCapacity L b` cannot cross an interior edge `e : G.BipartiteHom L x y`. -/
theorem bipartiteLargeCapacity_excludesInteriorEdge
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    (L R : Finset V(G)) (b : V(G) → ℕ) {S : Finset (V(G) ⊕ Bool)}
    (hsmall : TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ <
      Graph.bipartiteLargeCapacity L b)
    {x y : V(G)} (e : G.BipartiteHom L x y) (hx : Sum.inl x ∈ S) : Sum.inl y ∈ S := by
  by_contra hy
  have hle := TauCeti.apply_le_arrowSum (Graph.bipartiteCapacity_nonneg L R b)
    hx (Finset.mem_compl.mpr hy) (TauCeti.AuxTerminalHom.original e)
  rw [Graph.bipartiteCapacity_original, ← arrowSum_bipartiteNetwork_upper_eq] at hle
  exact (not_lt_of_ge hle) hsmall

/-- Contrapositive: crossing an interior edge forces cut capacity ≥ `bipartiteLargeCapacity`. -/
theorem bipartiteLargeCapacity_le_arrowSum_of_crossing
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    (L R : Finset V(G)) (b : V(G) → ℕ) {S : Finset (V(G) ⊕ Bool)}
    {x y : V(G)} (e : G.BipartiteHom L x y) (hx : Sum.inl x ∈ S) (hy : Sum.inl y ∉ S) :
    Graph.bipartiteLargeCapacity L b ≤
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ := by
  by_contra! hlt; exact hy (bipartiteLargeCapacity_excludesInteriorEdge L R b hlt e hx)

/-- A cover `C` of weight `≤ ∑ v ∈ L, b v` induces a cut strictly below `bipartiteLargeCapacity`. -/
theorem bipartiteCoverSourceSide_arrowSum_lt_largeCapacity
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) {C : Finset V(G)}
    (hC : G.IsVertexCover (C : Set V(G))) (hweight : ∑ v ∈ C, b v ≤ ∑ v ∈ L, b v) :
    TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper
        (Graph.bipartiteCoverSourceSide L R C) (Graph.bipartiteCoverSourceSide L R C)ᶜ <
      Graph.bipartiteLargeCapacity L b := by
  rw [arrowSum_bipartiteNetwork_upper_eq,
    hC.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR b, Graph.bipartiteLargeCapacity_def]
  exact_mod_cast Nat.lt_succ_of_le hweight

end LargeCapacityThresholds

section CutCoverDuality

variable {α : Type u} {β : Type v}

/-- `Graph.bipartiteCoverSourceSide` inverts `Graph.bipartiteCutCover` on terminal cuts. -/
theorem bipartiteCoverSourceSide_bipartiteCutCover
    {G : Graph α β} {L R : Finset V(G)} (hLR : G.IsBipartition L R)
    {S : Finset (V(G) ⊕ Bool)} (hsource : Sum.inr false ∈ S) (hsink : Sum.inr true ∉ S) :
    Graph.bipartiteCoverSourceSide L R (Graph.bipartiteCutCover L R S) = S := by
  classical
  ext z; rcases z with x | t
  · simp only [Graph.inl_mem_bipartiteCoverSourceSide, Graph.mem_bipartiteCutCover]
    rcases hLR.mem_or_mem x with hxL | hxR
    · simp [hxL, Finset.disjoint_left.mp hLR.disjoint hxL]
    · simp [hxR, Finset.disjoint_right.mp hLR.disjoint hxR]
  · rw [Graph.inr_mem_bipartiteCoverSourceSide]; cases t <;> simp [hsource, hsink]

/-- `Graph.bipartiteCutCover` inverts `Graph.bipartiteCoverSourceSide` on finite vertex subsets. -/
theorem bipartiteCutCover_bipartiteCoverSourceSide
    {G : Graph α β} {L R : Finset V(G)} (hLR : G.IsBipartition L R) (C : Finset V(G)) :
    Graph.bipartiteCutCover L R (Graph.bipartiteCoverSourceSide L R C) = C := by
  ext x; simp only [Graph.mem_bipartiteCutCover, Graph.inl_mem_bipartiteCoverSourceSide]
  rcases hLR.mem_or_mem x with hxL | hxR
  · simp [hxL, Finset.disjoint_left.mp hLR.disjoint hxL]
  · simp [hxR, Finset.disjoint_right.mp hLR.disjoint hxR]

/-- Bijection between small terminal cuts of `Graph.bipartiteNetwork G L R b` and finite vertex
covers of `G` of weight at most `∑ v ∈ L, b v`. -/
noncomputable def bipartiteNetworkSmallCutVertexCoverEquiv
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L b} ≃
    {C : Finset V(G) // G.IsVertexCover (C : Set V(G)) ∧ ∑ v ∈ C, b v ≤ ∑ v ∈ L, b v} where
  toFun S := by
    have hsmall : TauCeti.arrowSum (Graph.bipartiteCapacity L R b) S.1 S.1ᶜ <
        Graph.bipartiteLargeCapacity L b :=
      (arrowSum_bipartiteNetwork_upper_eq L R b S.1 S.1ᶜ).symm.trans_lt S.2.2.2
    refine ⟨Graph.bipartiteCutCover L R S.1, hLR.isVertexCover_bipartiteCutCover b hsmall, ?_⟩
    have heq := hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover b S.2.1 S.2.2.1 hsmall
    have hltZ : ∑ x ∈ Graph.bipartiteCutCover L R S.1, (b x : ℤ) <
        ((∑ x ∈ L, b x) + 1 : ℕ) := by rw [← heq, ← Graph.bipartiteLargeCapacity_def]; exact hsmall
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hltZ)
  invFun C := ⟨Graph.bipartiteCoverSourceSide L R C.1, by simp, by simp,
    bipartiteCoverSourceSide_arrowSum_lt_largeCapacity hLR b C.2.1 C.2.2⟩
  left_inv S := Subtype.ext (bipartiteCoverSourceSide_bipartiteCutCover hLR S.2.1 S.2.2.1)
  right_inv C := Subtype.ext (bipartiteCutCover_bipartiteCoverSourceSide hLR C.1)

/-- Forward evaluation of `bipartiteNetworkSmallCutVertexCoverEquiv`. -/
@[simp] theorem bipartiteNetworkSmallCutVertexCoverEquiv_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (S : {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L b}) :
    (bipartiteNetworkSmallCutVertexCoverEquiv hLR b S : Finset V(G)) =
      Graph.bipartiteCutCover L R S.1 := (rfl)

/-- Inverse evaluation of `bipartiteNetworkSmallCutVertexCoverEquiv`. -/
@[simp] theorem bipartiteNetworkSmallCutVertexCoverEquiv_symm_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (C : {C : Finset V(G) // G.IsVertexCover (C : Set V(G)) ∧ ∑ v ∈ C, b v ≤ ∑ v ∈ L, b v}) :
    ((bipartiteNetworkSmallCutVertexCoverEquiv hLR b).symm C : Finset (V(G) ⊕ Bool)) =
      Graph.bipartiteCoverSourceSide L R C.1 := (rfl)

/-- `bipartiteNetworkSmallCutVertexCoverEquiv` preserves cut capacity as cover weight. -/
theorem arrowSum_bipartiteNetwork_smallCut_eq_sum
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (S : {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L b}) :
    TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S.1 S.1ᶜ =
      ∑ v ∈ (bipartiteNetworkSmallCutVertexCoverEquiv hLR b S : Finset V(G)), (b v : ℤ) := by
  have hsmall : TauCeti.arrowSum (Graph.bipartiteCapacity L R b) S.1 S.1ᶜ <
      Graph.bipartiteLargeCapacity L b :=
    (arrowSum_bipartiteNetwork_upper_eq L R b S.1 S.1ᶜ).symm.trans_lt S.2.2.2
  rw [arrowSum_bipartiteNetwork_upper_eq, bipartiteNetworkSmallCutVertexCoverEquiv_apply]
  exact hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover b S.2.1 S.2.2.1 hsmall

/-- Exact bijection between small unit-capacity cuts of `Graph.bipartiteNetwork G L R (fun _ ↦ 1)`
and finite vertex covers of `G` of cardinality at most `L.card`. -/
@[nolint defsWithUnderscore]
noncomputable def bipartiteNetwork_unitCut_vertexCover_equiv
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L (fun _ ↦ 1)} ≃
    {C : Finset V(G) // G.IsVertexCover (C : Set V(G)) ∧ C.card ≤ L.card} :=
  (bipartiteNetworkSmallCutVertexCoverEquiv hLR (fun _ ↦ 1)).trans
    (Equiv.subtypeEquivRight fun C ↦ by simp)

/-- Forward evaluation of `bipartiteNetwork_unitCut_vertexCover_equiv`. -/
@[simp] theorem bipartiteNetwork_unitCut_vertexCover_equiv_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R)
    (S : {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L (fun _ ↦ 1)}) :
    (bipartiteNetwork_unitCut_vertexCover_equiv hLR S : Finset V(G)) =
      Graph.bipartiteCutCover L R S.1 := (rfl)

/-- Inverse evaluation of `bipartiteNetwork_unitCut_vertexCover_equiv`. -/
@[simp] theorem bipartiteNetwork_unitCut_vertexCover_equiv_symm_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R)
    (C : {C : Finset V(G) // G.IsVertexCover (C : Set V(G)) ∧ C.card ≤ L.card}) :
    ((bipartiteNetwork_unitCut_vertexCover_equiv hLR).symm C : Finset (V(G) ⊕ Bool)) =
      Graph.bipartiteCoverSourceSide L R C.1 := (rfl)

/-- `bipartiteNetwork_unitCut_vertexCover_equiv` preserves cut capacity as cover cardinality. -/
theorem arrowSum_bipartiteNetwork_unitCut_eq_card
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R)
    (S : {S : Finset (V(G) ⊕ Bool) // Sum.inr false ∈ S ∧ Sum.inr true ∉ S ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ <
        Graph.bipartiteLargeCapacity L (fun _ ↦ 1)}) :
    TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S.1 S.1ᶜ =
      ((bipartiteNetwork_unitCut_vertexCover_equiv hLR S : Finset V(G)).card : ℤ) := by
  have hsmall : TauCeti.arrowSum (Graph.bipartiteCapacity L R (fun _ ↦ 1)) S.1 S.1ᶜ <
      Graph.bipartiteLargeCapacity L (fun _ ↦ 1) :=
    (arrowSum_bipartiteNetwork_upper_eq L R _ S.1 S.1ᶜ).symm.trans_lt S.2.2.2
  rw [arrowSum_bipartiteNetwork_upper_eq, bipartiteNetwork_unitCut_vertexCover_equiv_apply,
    hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover (fun _ ↦ 1) S.2.1 S.2.2.1 hsmall]
  simp

/-- Predicate asserting that `C` is a finite vertex cover minimizing `∑ v ∈ C, b v`. -/
def IsMinWeightVertexCover (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) : Prop :=
  G.IsVertexCover (C : Set V(G)) ∧
    ∀ C' : Finset V(G), G.IsVertexCover (C' : Set V(G)) → ∑ v ∈ C, b v ≤ ∑ v ∈ C', b v

/-- Definitional unfolding of `IsMinWeightVertexCover`. -/
theorem isMinWeightVertexCover_def (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) :
    IsMinWeightVertexCover G b C = (G.IsVertexCover (C : Set V(G)) ∧
      ∀ C' : Finset V(G), G.IsVertexCover (C' : Set V(G)) → ∑ v ∈ C, b v ≤ ∑ v ∈ C', b v) :=
  (rfl)

/-- Characterization of `IsMinWeightVertexCover`. -/
@[simp] theorem isMinWeightVertexCover_iff (G : Graph α β) (b : V(G) → ℕ) (C : Finset V(G)) :
    IsMinWeightVertexCover G b C ↔ G.IsVertexCover (C : Set V(G)) ∧
      ∀ C' : Finset V(G), G.IsVertexCover (C' : Set V(G)) → ∑ v ∈ C, b v ≤ ∑ v ∈ C', b v :=
  (Iff.rfl)

/-- A minimum-weight vertex cover is a vertex cover. -/
theorem IsMinWeightVertexCover.isVertexCover {G : Graph α β} {b : V(G) → ℕ} {C : Finset V(G)}
    (hC : IsMinWeightVertexCover G b C) : G.IsVertexCover (C : Set V(G)) := hC.1

/-- A minimum-weight vertex cover has weight at most any other finite vertex cover. -/
theorem IsMinWeightVertexCover.weight_le {G : Graph α β} {b : V(G) → ℕ} {C : Finset V(G)}
    (hC : IsMinWeightVertexCover G b C) {C' : Finset V(G)} (hC' : G.IsVertexCover (C' : Set V(G))) :
    ∑ v ∈ C, b v ≤ ∑ v ∈ C', b v := hC.2 C' hC'

/-- The minimum weight of a finite vertex cover of `G` with respect to vertex weights `b`. -/
noncomputable def minCoverWeight (G : Graph α β) (b : V(G) → ℕ) : ℕ :=
  sInf {w : ℕ | ∃ C : Finset V(G), G.IsVertexCover (C : Set V(G)) ∧ ∑ v ∈ C, b v = w}

/-- Definitional unfolding of `minCoverWeight`. -/
theorem minCoverWeight_def (G : Graph α β) (b : V(G) → ℕ) :
    minCoverWeight G b =
      sInf {w : ℕ | ∃ C : Finset V(G), G.IsVertexCover (C : Set V(G)) ∧ ∑ v ∈ C, b v = w} :=
  (rfl)

/-- On a bipartite multigraph, `minCoverWeight G b` characterizes `IsMinWeightVertexCover`. -/
theorem isMinWeightVertexCover_iff_sum_eq_minCoverWeight
    {G : Graph α β} {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (C : Finset V(G)) :
    IsMinWeightVertexCover G b C ↔
      G.IsVertexCover (C : Set V(G)) ∧ ∑ v ∈ C, b v = minCoverWeight G b := by
  have hWne : {w : ℕ | ∃ D : Finset V(G),
      G.IsVertexCover (D : Set V(G)) ∧ ∑ v ∈ D, b v = w}.Nonempty :=
    ⟨∑ v ∈ L, b v, L, hLR.isVertexCover_left, rfl⟩
  constructor
  · intro hC; obtain ⟨D, hD, hDw⟩ := Nat.sInf_mem hWne
    exact ⟨hC.1, le_antisymm ((hC.2 D hD).trans_eq hDw) (Nat.sInf_le ⟨C, hC.1, rfl⟩)⟩
  · rintro ⟨hC, hCw⟩; exact ⟨hC, fun D hD ↦ hCw ▸ Nat.sInf_le ⟨D, hD, rfl⟩⟩

/-- Existence of a minimum-weight vertex cover attaining `minCoverWeight G b`. -/
theorem exists_isMinWeightVertexCover
    {G : Graph α β} {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    ∃ C : Finset V(G), IsMinWeightVertexCover G b C ∧ ∑ v ∈ C, b v = minCoverWeight G b := by
  have hWne : {w : ℕ | ∃ D : Finset V(G),
      G.IsVertexCover (D : Set V(G)) ∧ ∑ v ∈ D, b v = w}.Nonempty :=
    ⟨∑ v ∈ L, b v, L, hLR.isVertexCover_left, rfl⟩
  obtain ⟨C, hC, hCw⟩ := Nat.sInf_mem hWne
  exact ⟨C, (isMinWeightVertexCover_iff_sum_eq_minCoverWeight hLR b C).mpr ⟨hC, hCw⟩, hCw⟩

private theorem arrowSum_lt_largeCapacity_of_isMinimum
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) {S : Finset (V(G) ⊕ Bool)}
    (hS : TauCeti.TerminalCut.IsMinimum
      (fun T ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper T Tᶜ)
      {Sum.inr false} {Sum.inr true} S) :
    TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ <
      Graph.bipartiteLargeCapacity L b := by
  rw [TauCeti.TerminalCut.isMinimum_singleton_iff] at hS
  exact (hS.2.2 (Graph.bipartiteCoverSourceSide L R L) (by simp) (by simp)).trans_lt
    (bipartiteCoverSourceSide_arrowSum_lt_largeCapacity hLR b hLR.isVertexCover_left le_rfl)

/-- Bijection between minimum terminal cuts of `Graph.bipartiteNetwork G L R b` and
minimum-weight vertex covers of `G`. -/
noncomputable def bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    {S : Finset (V(G) ⊕ Bool) // TauCeti.TerminalCut.IsMinimum
      (fun T ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper T Tᶜ)
      {Sum.inr false} {Sum.inr true} S} ≃
    {C : Finset V(G) // IsMinWeightVertexCover G b C} where
  toFun S := by
    have hSmin := TauCeti.TerminalCut.isMinimum_singleton_iff.mp S.2
    have hsmall : TauCeti.arrowSum (Graph.bipartiteCapacity L R b) S.1 S.1ᶜ <
        Graph.bipartiteLargeCapacity L b :=
      (arrowSum_bipartiteNetwork_upper_eq L R b S.1 S.1ᶜ).symm.trans_lt
        (arrowSum_lt_largeCapacity_of_isMinimum hLR b S.2)
    refine ⟨Graph.bipartiteCutCover L R S.1, hLR.isVertexCover_bipartiteCutCover b hsmall, ?_⟩
    intro C' hC'
    have hS_eq :=
      hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover b hSmin.1 hSmin.2.1 hsmall
    have hle := hSmin.2.2 (Graph.bipartiteCoverSourceSide L R C') (by simp) (by simp)
    rw [arrowSum_bipartiteNetwork_upper_eq, arrowSum_bipartiteNetwork_upper_eq, hS_eq,
      hC'.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR b] at hle
    exact_mod_cast hle
  invFun C := by
    refine ⟨Graph.bipartiteCoverSourceSide L R C.1,
      TauCeti.TerminalCut.isMinimum_singleton_iff.mpr ⟨by simp, by simp, fun T hTsrc hTsink ↦ ?_⟩⟩
    rw [arrowSum_bipartiteNetwork_upper_eq, arrowSum_bipartiteNetwork_upper_eq,
      C.2.1.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR b]
    by_cases hTsmall :
        TauCeti.arrowSum (Graph.bipartiteCapacity L R b) T Tᶜ < Graph.bipartiteLargeCapacity L b
    · rw [hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover b hTsrc hTsink hTsmall]
      exact_mod_cast C.2.2 (Graph.bipartiteCutCover L R T)
        (hLR.isVertexCover_bipartiteCutCover b hTsmall)
    · have hClarge : (∑ v ∈ C.1, (b v : ℤ)) < Graph.bipartiteLargeCapacity L b := by
        rw [Graph.bipartiteLargeCapacity_def]
        exact_mod_cast Nat.lt_succ_of_le (C.2.2 L hLR.isVertexCover_left)
      exact hClarge.le.trans (le_of_not_gt hTsmall)
  left_inv S := Subtype.ext (bipartiteCoverSourceSide_bipartiteCutCover hLR
    (TauCeti.TerminalCut.isMinimum_singleton_iff.mp S.2).1
    (TauCeti.TerminalCut.isMinimum_singleton_iff.mp S.2).2.1)
  right_inv C := Subtype.ext (bipartiteCutCover_bipartiteCoverSourceSide hLR C.1)

/-- Forward evaluation of `bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover`. -/
@[simp] theorem bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (S : {S : Finset (V(G) ⊕ Bool) // TauCeti.TerminalCut.IsMinimum
      (fun T ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper T Tᶜ)
      {Sum.inr false} {Sum.inr true} S}) :
    (bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover hLR b S : Finset V(G)) =
      Graph.bipartiteCutCover L R S.1 := (rfl)

/-- Inverse evaluation of `bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover`. -/
@[simp] theorem bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover_symm_apply
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    (C : {C : Finset V(G) // IsMinWeightVertexCover G b C}) :
    ((bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover hLR b).symm C :
      Finset (V(G) ⊕ Bool)) = Graph.bipartiteCoverSourceSide L R C.1 := (rfl)

/-- The minimum cut value of `Graph.bipartiteNetwork G L R b` equals `minCoverWeight G b`. -/
theorem bipartiteNetwork_minCut_eq_minCoverWeight
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R b).upper S Sᶜ)
        (Sum.inr false) (Sum.inr true) = (minCoverWeight G b : ℤ) := by
  obtain ⟨C, hCmin, hCw⟩ := exists_isMinWeightVertexCover hLR b
  let S := (bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover hLR b).symm ⟨C, hCmin⟩
  rw [S.2.pairMinimumValue_eq]
  simp only [S, bipartiteNetworkIsMinimumCutEquivIsMinWeightVertexCover_symm_apply,
    arrowSum_bipartiteNetwork_upper_eq,
    hCmin.isVertexCover.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR b]
  exact_mod_cast hCw

/-- Any maximum flow in `Graph.bipartiteNetwork G L R b` equals `minCoverWeight G b`. -/
theorem bipartiteNetwork_maxFlow_eq_minCoverWeight
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ)
    {f : TauCeti.Flow (Graph.bipartiteNetwork G L R b).upper (Sum.inr false) (Sum.inr true)}
    (hf : f.IsMaximum) : f.val = (minCoverWeight G b : ℤ) := by
  obtain ⟨S, hSsrc, hSsink, hvalS⟩ := hf.exists_val_eq_arrowSum (by simp)
  obtain ⟨C, hCmin, hCw⟩ := exists_isMinWeightVertexCover hLR b
  have hCwZ : ∑ x ∈ C, (b x : ℤ) = (minCoverWeight G b : ℤ) := by exact_mod_cast hCw
  have hle_min : f.val ≤ (minCoverWeight G b : ℤ) := by
    have hle := f.val_le_arrowSum (S := Graph.bipartiteCoverSourceSide L R C) (by simp) (by simp)
    rwa [arrowSum_bipartiteNetwork_upper_eq,
      hCmin.isVertexCover.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR b, hCwZ] at hle
  have hSsmall : TauCeti.arrowSum (Graph.bipartiteCapacity L R b) S Sᶜ <
      Graph.bipartiteLargeCapacity L b := by
    have hLlt : (minCoverWeight G b : ℤ) < Graph.bipartiteLargeCapacity L b := by
      rw [Graph.bipartiteLargeCapacity_def]
      exact_mod_cast Nat.lt_succ_of_le (hCw ▸ hCmin.weight_le hLR.isVertexCover_left)
    rw [← arrowSum_bipartiteNetwork_upper_eq, ← hvalS]; exact hle_min.trans_lt hLlt
  have hge_min : (minCoverWeight G b : ℤ) ≤ f.val := by
    rw [hvalS, arrowSum_bipartiteNetwork_upper_eq,
      hLR.arrowSum_bipartiteCapacity_eq_sum_bipartiteCutCover b hSsrc hSsink hSsmall, ← hCwZ]
    exact_mod_cast hCmin.weight_le (hLR.isVertexCover_bipartiteCutCover b hSsmall)
  exact le_antisymm hle_min hge_min

/-- Existence of a maximum integral flow in `Graph.bipartiteNetwork G L R b` attaining
`minCoverWeight G b`. -/
theorem bipartiteNetwork_exists_isMaximum_flow_eq_minCoverWeight
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    ∃ f : TauCeti.Flow (Graph.bipartiteNetwork G L R b).upper (Sum.inr false) (Sum.inr true),
      f.IsMaximum ∧ f.val = (minCoverWeight G b : ℤ) := by
  obtain ⟨f, hf⟩ := TauCeti.Flow.exists_isMaximum
    (cap := (Graph.bipartiteNetwork G L R b).upper) (s := Sum.inr false) (t := Sum.inr true)
    (fun x y e ↦ Graph.bipartiteCapacity_nonneg L R b x y e)
  exact ⟨f, hf, bipartiteNetwork_maxFlow_eq_minCoverWeight hLR b hf⟩

/-- Every integral flow in `Graph.bipartiteNetwork G L R b` is realized by a natural-valued
assignment on network arrows. -/
theorem bipartiteNetwork_flow_exists_nat_assignment
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    (L R : Finset V(G)) (b : V(G) → ℕ)
    (f : TauCeti.Flow (Graph.bipartiteNetwork G L R b).upper (Sum.inr false) (Sum.inr true)) :
    ∃ a : TauCeti.Assignment (Graph.bipartiteNetwork G L R b).Hom ℕ,
      ∀ ⦃x y⦄ (e : (Graph.bipartiteNetwork G L R b).Hom x y), (a e : ℤ) = f.toFun e :=
  ⟨f.natAssignment, fun _ _ e ↦ f.coe_natAssignment e⟩

end CutCoverDuality

section HallDeficiencyBridges

variable {α : Type u} {β : Type v}

/-- The finite set of right-side neighbors in `R` of a left vertex `v : L`. -/
noncomputable def bipartiteNeighborFinset (G : Graph α β) {L : Finset V(G)}
    (R : Finset V(G)) (v : L) : Finset V(G) := G.neighborsIn {v.1} R

/-- Definitional unfolding of `bipartiteNeighborFinset`. -/
theorem bipartiteNeighborFinset_def (G : Graph α β) {L : Finset V(G)}
    (R : Finset V(G)) (v : L) : bipartiteNeighborFinset G R v = G.neighborsIn {v.1} R := (rfl)

/-- Membership characterization for `bipartiteNeighborFinset`. -/
@[simp] theorem mem_bipartiteNeighborFinset (G : Graph α β) {L : Finset V(G)}
    (R : Finset V(G)) (v : L) (w : V(G)) :
    w ∈ bipartiteNeighborFinset G R v ↔ w ∈ R ∧ G.Adj v.1 w := by
  rw [bipartiteNeighborFinset_def, Graph.mem_neighborsIn]; simp

/-- Union of `bipartiteNeighborFinset G R` over `S : Finset L` equals
`G.neighborsIn (S.image Subtype.val) R`. -/
@[simp] theorem biUnion_bipartiteNeighborFinset_eq_neighborsIn
    {G : Graph α β} [DecidableEq V(G)] {L : Finset V(G)} (R : Finset V(G)) (S : Finset L) :
    S.biUnion (bipartiteNeighborFinset G R) = G.neighborsIn (S.image Subtype.val) R := by
  ext w; simp only [Finset.mem_biUnion, mem_bipartiteNeighborFinset, Graph.mem_neighborsIn,
    Finset.mem_image]
  exact ⟨fun ⟨v, hvS, hwR, hadj⟩ ↦ ⟨hwR, v.1, ⟨v, hvS, rfl⟩, hadj⟩,
    fun ⟨hwR, _, ⟨v, hvS, hvx⟩, hadj⟩ ↦ ⟨v, hvS, hwR, hvx ▸ hadj⟩⟩

/-- Hall deficiency of `bipartiteNeighborFinset G R` equals `sup_{T ⊆ L} (T.card - |N_R(T)|)`. -/
@[simp] theorem hallDeficiency_bipartiteNeighborFinset_eq
    (G : Graph α β) [DecidableEq V(G)] (L R : Finset V(G)) :
    Finset.hallDeficiency (bipartiteNeighborFinset G R : L → Finset V(G)) =
      L.powerset.sup fun T ↦ T.card - (G.neighborsIn T R).card := by
  classical
  rw [Finset.hallDeficiency_def]; refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun S _ ↦ ?_
    have hsub : S.image Subtype.val ∈ L.powerset := Finset.mem_powerset.mpr fun x hx ↦ by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
    rw [(Finset.card_image_of_injective S Subtype.val_injective).symm,
      biUnion_bipartiteNeighborFinset_eq_neighborsIn]
    exact Finset.le_sup (f := fun T ↦ T.card - (G.neighborsIn T R).card) hsub
  · refine Finset.sup_le fun T hT ↦ ?_
    let S : Finset L := T.subtype (· ∈ L)
    have himg : S.image Subtype.val = T := by
      ext x; simp only [S, Finset.mem_image, Finset.mem_subtype]
      exact ⟨fun ⟨v, hv, hvx⟩ ↦ hvx ▸ hv,
        fun hxT ↦ ⟨⟨x, (Finset.mem_powerset.mp hT) hxT⟩, hxT, rfl⟩⟩
    rw [← himg, Finset.card_image_of_injective S Subtype.val_injective,
      ← biUnion_bipartiteNeighborFinset_eq_neighborsIn]
    exact Finset.le_sup (f := fun U ↦ U.card - (U.biUnion (bipartiteNeighborFinset G R)).card)
      (Finset.mem_powerset.mpr (Finset.subset_univ S))

/-- On a bipartite multigraph, unit-capacity min cut, max flow, `L.card - hallDeficiency`, and
`G.toSimpleGraph.vertexCoverNum.toNat` coincide. -/
theorem bipartiteNetwork_minCut_eq_card_sub_hallDeficiency
    {G : Graph α β} [Fintype V(G)] [DecidableEq V(G)] [Fintype E(G)]
    {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ)
        (Sum.inr false) (Sum.inr true) =
      ((L.card -
        Finset.hallDeficiency (bipartiteNeighborFinset G R : L → Finset V(G)) : ℕ) : ℤ) ∧
    L.card - Finset.hallDeficiency (bipartiteNeighborFinset G R : L → Finset V(G)) =
      G.toSimpleGraph.vertexCoverNum.toNat ∧
    ∀ f : TauCeti.Flow (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper
        (Sum.inr false) (Sum.inr true), f.IsMaximum →
      f.val = TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ)
        (Sum.inr false) (Sum.inr true) := by
  classical
  let _ : G.Loopless := hLR.loopless
  let d : ℕ := Finset.hallDeficiency (bipartiteNeighborFinset G R : L → Finset V(G))
  have hgreatest := hLR.isGreatest_card_isMatching
  rw [← hallDeficiency_bipartiteNeighborFinset_eq G L R] at hgreatest
  obtain ⟨⟨M, hM, hMcard⟩, hMmax⟩ := hgreatest
  obtain ⟨x₀, hx₀, hx₀vc⟩ := hLR.exists_isCapacitatedMatching_sum_eq_vertexCoverNum
  let M₀ : Finset E(G) := Finset.univ.filter fun e ↦ x₀ e ≠ 0
  have hM₀_le : M₀.card ≤ L.card - d := hMmax ⟨M₀, hx₀.supportFinset_isMatching hLR.loopless, rfl⟩
  have hx₀_sum : ∑ e, x₀ e = M₀.card := hx₀.sum_eq_card_support
  have hxM := hM.isCapacitatedMatching_indicator
  have hxM_sum : ∑ e, ((M : Set E(G)).indicator (fun _ ↦ 1) e : ℕ) = M.card := by
    rw [Finset.sum_congr rfl fun e _ ↦ Set.indicator_apply (M : Set E(G)) (fun _ ↦ 1) e]
    simp [Finset.sum_ite_mem]
  have hvc_toNat : G.toSimpleGraph.vertexCoverNum.toNat = ∑ e, x₀ e := by
    rw [← hx₀vc, ENat.toNat_natCast]
  have hcard_eq_vc : L.card - d = G.toSimpleGraph.vertexCoverNum.toNat := by
    have hle1 : L.card - d ≤ G.toSimpleGraph.vertexCoverNum.toNat := by
      have hleM : (M.card : ℕ∞) ≤ (∑ e, x₀ e : ℕ) := by
        simpa [hxM_sum] using hxM.sum_le_vertexCoverNum.trans_eq hx₀vc.symm
      rw [hMcard] at hleM; rw [hvc_toNat]; exact_mod_cast hleM
    exact le_antisymm hle1 (by rw [hvc_toNat, hx₀_sum]; exact hM₀_le)
  have hflow_le : ∀ g : TauCeti.Flow (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper
      (Sum.inr false) (Sum.inr true), g.val ≤ ((L.card - d : ℕ) : ℤ) := fun g ↦ by
    let g' : TauCeti.Flow (Graph.bipartiteCapacity L R (fun _ ↦ 1))
        (Sum.inr false) (Sum.inr true) := g
    have hg_cap := hLR.isCapacitatedMatching_flowMatching g'
    have hle_m : (Finset.univ.filter fun e ↦ hLR.flowMatching g' e ≠ 0).card ≤ L.card - d :=
      hMmax ⟨_, hg_cap.supportFinset_isMatching hLR.loopless, rfl⟩
    change g'.val ≤ ((L.card - d : ℕ) : ℤ); rw [← hLR.sum_flowMatching_eq_val g']
    exact_mod_cast (by rw [hg_cap.sum_eq_card_support]; exact hle_m :
      ∑ e, hLR.flowMatching g' e ≤ L.card - d)
  obtain ⟨fmax, hfmax⟩ := TauCeti.Flow.exists_isMaximum
    (cap := (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper) (s := Sum.inr false)
    (t := Sum.inr true) (fun v w e ↦ Graph.bipartiteCapacity_nonneg L R (fun _ ↦ 1) v w e)
  let hfM' := hxM.toBipartiteFlow hLR
  let hfM : TauCeti.Flow (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper
      (Sum.inr false) (Sum.inr true) := hfM'
  have hfM_val : hfM.val = ((L.card - d : ℕ) : ℤ) := by
    change hfM'.val = _; rw [hxM.val_toBipartiteFlow hLR]; exact_mod_cast hxM_sum.trans hMcard
  have hfmax_eq : fmax.val = ((L.card - d : ℕ) : ℤ) :=
    le_antisymm (hflow_le fmax) (hfM_val ▸ TauCeti.Flow.isMaximum_iff.mp hfmax hfM)
  have hmin_eq_max : TauCeti.TerminalCut.pairMinimumValue
      (fun S ↦ TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S Sᶜ)
      (Sum.inr false) (Sum.inr true) = fmax.val := by
    rw [bipartiteNetwork_minCut_eq_minCoverWeight hLR (fun _ ↦ 1),
      bipartiteNetwork_maxFlow_eq_minCoverWeight hLR (fun _ ↦ 1) hfmax]
  refine ⟨hmin_eq_max.trans hfmax_eq, hcard_eq_vc, fun f hf ↦ ?_⟩
  rw [bipartiteNetwork_maxFlow_eq_minCoverWeight hLR (fun _ ↦ 1) hf,
    bipartiteNetwork_minCut_eq_minCoverWeight hLR (fun _ ↦ 1)]

/-- On a finite bipartite simple graph with parts `L` and `R`, the Hall deficiency of
`fun v : L ↦ H.neighborFinset v.1` equals `L.card - H.vertexCoverNum.toNat`. -/
theorem simpleGraph_hallDeficiency_eq_card_sub_vertexCoverNum
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Finset V} (hbip : H.IsBipartiteWith (L : Set V) (R : Set V)) :
    Finset.hallDeficiency (fun v : L ↦ H.neighborFinset v.1) = L.card - H.vertexCoverNum.toNat := by
  let G : Graph V (Sym2 V) := Graph.ofSimpleGraph H
  let lift : V ↪ V(G) := ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  let L' : Finset V(G) := L.map lift; let R₀' : Finset V(G) := (Finset.univ \ L).map lift
  have hmemL' : ∀ {x : V(G)}, x ∈ L' ↔ x.1 ∈ L := fun {x} ↦ by
    simp only [L', Finset.mem_map, lift]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
  have hmemR₀' : ∀ {x : V(G)}, x ∈ R₀' ↔ x.1 ∉ L := fun {x} ↦ by
    simp only [R₀', Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and, lift]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x.1, hx, Subtype.ext rfl⟩⟩
  have hLR' : G.IsBipartition L' R₀' := by
    refine ⟨Finset.disjoint_left.mpr fun x hxL hxR ↦ (hmemR₀'.mp hxR) (hmemL'.mp hxL),
      fun x ↦ by by_cases hx : x.1 ∈ L <;> [exact Or.inl (hmemL'.mpr hx);
        exact Or.inr (hmemR₀'.mpr hx)], @fun _ x y he ↦ ?_⟩
    rcases hbip.mem_of_adj ((Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he.adj) with h | h
    · exact Or.inl ⟨hmemL'.mpr h.1, hmemR₀'.mpr (Set.disjoint_right.mp hbip.disjoint h.2)⟩
    · exact Or.inr ⟨hmemR₀'.mpr (Set.disjoint_right.mp hbip.disjoint h.1), hmemL'.mpr h.2⟩
  let eL : L' ≃ L :=
    { toFun := fun v ↦ ⟨v.1.1, hmemL'.mp v.2⟩, invFun := fun v ↦ ⟨lift v.1, hmemL'.mpr v.2⟩,
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl), right_inv := fun _ ↦ Subtype.ext rfl }
  have hfun : bipartiteNeighborFinset G R₀' = fun v ↦ (H.neighborFinset (eL v).1).map lift := by
    funext v; ext z
    simp only [Finset.mem_map, mem_bipartiteNeighborFinset, hmemR₀',
      SimpleGraph.mem_neighborFinset, eL, lift, Subtype.ext_iff]
    exact ⟨fun ⟨_, hadj⟩ ↦ ⟨z.1, (Graph.ofSimpleGraph_adj_iff v.1.1 z.1).mp hadj, rfl⟩,
      fun ⟨_, hadj, haz⟩ ↦ ⟨haz ▸ Set.disjoint_right.mp hbip.disjoint
        (hbip.mem_of_mem_adj (hmemL'.mp v.2) hadj),
        (Graph.ofSimpleGraph_adj_iff v.1.1 z.1).mpr (haz ▸ hadj)⟩⟩
  have hdef_eq : Finset.hallDeficiency (bipartiteNeighborFinset G R₀' : L' → Finset V(G)) =
      Finset.hallDeficiency (fun v : L ↦ H.neighborFinset v.1) := by
    rw [hfun]; exact Finset.hallDeficiency_map_comp_equiv eL lift (fun v : L ↦ H.neighborFinset v.1)
  have hbridge := by
    let _ : Fintype V(G) := instFintypeVertexSetOfSimpleGraph H
    let _ : Fintype E(G) := instFintypeEdgeSetOfSimpleGraph H
    exact (bipartiteNetwork_minCut_eq_card_sub_hallDeficiency hLR').2.1
  rw [Finset.card_map, hdef_eq,
    SimpleGraph.vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso H)] at hbridge
  have hle : Finset.hallDeficiency (fun v : L ↦ H.neighborFinset v.1) ≤ L.card := by
    simpa using Finset.hallDeficiency_le_card (fun v : L ↦ H.neighborFinset v.1)
  omega

private lemma vertexCoverNum_toNat_le_left_card {V : Type u} {H : SimpleGraph V}
    {L R : Finset V} (hbip : H.IsBipartiteWith (L : Set V) (R : Set V)) :
    H.vertexCoverNum.toNat ≤ L.card := by
  classical
  have hGvc : (Graph.ofSimpleGraph H).IsVertexCover (Subtype.val ⁻¹' (L : Set V)) :=
    SimpleGraph.isVertexCover_ofSimpleGraph_preimage_iff.mpr fun _ _ hadj ↦
      (hbip.mem_of_adj hadj).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.2)
  have hvc := (SimpleGraph.isVertexCover_ofSimpleGraph_preimage_iff.mp hGvc).vertexCoverNum_le
  exact_mod_cast ENat.toNat_le_of_le_natCast (by simpa using hvc : H.vertexCoverNum ≤ (L.card : ℕ∞))

/-- Dual form of `simpleGraph_hallDeficiency_eq_card_sub_vertexCoverNum`:
`H.vertexCoverNum.toNat = L.card - hallDeficiency`. -/
theorem simpleGraph_vertexCoverNum_eq_card_sub_hallDeficiency
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Finset V} (hbip : H.IsBipartiteWith (L : Set V) (R : Set V)) :
    H.vertexCoverNum.toNat =
      L.card - Finset.hallDeficiency (fun v : L ↦ H.neighborFinset v.1) := by
  have hdef := simpleGraph_hallDeficiency_eq_card_sub_vertexCoverNum hbip
  have hle_vc := vertexCoverNum_toNat_le_left_card hbip; omega

/-- An integral unit-capacity flow on `Graph.ofSimpleGraph H` induces a `SimpleGraph.Subgraph H`
matching of cardinality `f.val` whose associated multigraph embeds into `Graph.ofSimpleGraph H`. -/
theorem simpleGraph_bipartite_unitFlow_to_matchingSubgraph
    {V : Type u} {H : SimpleGraph V}
    [Fintype V(Graph.ofSimpleGraph H)] [DecidableEq V(Graph.ofSimpleGraph H)]
    [Fintype E(Graph.ofSimpleGraph H)]
    {L R : Finset V(Graph.ofSimpleGraph H)} (hLR : (Graph.ofSimpleGraph H).IsBipartition L R)
    (f : TauCeti.Flow (Graph.bipartiteNetwork (Graph.ofSimpleGraph H) L R (fun _ ↦ 1)).upper
      (Sum.inr false) (Sum.inr true)) :
    ∃ M : H.Subgraph, M.IsMatching ∧ (M.edgeSet.ncard : ℤ) = f.val ∧
      ∃ K : Graph V (Sym2 V), K ≤ Graph.ofSimpleGraph H ∧ K.edgeSet = M.edgeSet := by
  classical
  let f' : TauCeti.Flow (Graph.bipartiteCapacity L R (fun _ ↦ 1))
      (Sum.inr false) (Sum.inr true) := f
  let x := hLR.flowMatching f'
  have hx : (Graph.ofSimpleGraph H).IsCapacitatedMatching (fun _ ↦ 1) x :=
    hLR.isCapacitatedMatching_flowMatching f'
  let M : H.Subgraph := H.matchingSubgraph {e | x e = 1}
  have hMmatch : M.IsMatching := (SimpleGraph.matchingSubgraph_isMatching_iff _).mpr
    (hx.isMatching_setOf_eq_one (G := Graph.ofSimpleGraph H))
  have hfin_eq : ({e | x e = 1} : Set E(Graph.ofSimpleGraph H)) =
      ↑(Finset.univ.filter fun e ↦ x e ≠ 0) := by
    ext e; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and]; have hle := hx.apply_le_one e; omega
  have hcard_eq : M.edgeSet.ncard = (Finset.univ.filter fun e ↦ x e ≠ 0).card := by
    rw [SimpleGraph.ncard_edgeSet_matchingSubgraph, hfin_eq, Set.ncard_coe_finset]
  have hsum : (∑ e, (x e : ℤ)) = ((Finset.univ.filter fun e ↦ x e ≠ 0).card : ℤ) := by
    exact_mod_cast hx.sum_eq_card_support
  refine ⟨M, hMmatch, ?_, M.toGraph, M.toGraph_le_ofSimpleGraph, M.edgeSet_toGraph⟩
  change (M.edgeSet.ncard : ℤ) = f'.val; rw [hcard_eq, ← hsum]; exact hLR.sum_flowMatching_eq_val f'

/-- A finite bipartite simple graph has a matching saturating `L` iff its Hall deficiency is `0`. -/
theorem simpleGraph_isBipartiteWith_exists_isMatching_iff_hallDeficiency_eq_zero
    {V : Type u} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {L R : Finset V} (hbip : H.IsBipartiteWith (L : Set V) (R : Set V)) :
    (∃ M : H.Subgraph, M.IsMatching ∧ (L : Set V) ⊆ M.verts) ↔
      Finset.hallDeficiency (fun v : L ↦ H.neighborFinset v.1) = 0 := by
  rw [hbip.exists_isMatching_iff_hall, Finset.hallDeficiency_eq_zero_iff]
  constructor
  · intro hHall S
    let T : Finset V := S.image Subtype.val
    have himg : S.biUnion (fun v : L ↦ H.neighborFinset v.1) = H.neighborsIn R T := by
      ext w; simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborsIn, Finset.mem_image, T]
      exact ⟨fun ⟨v, hvS, hadj⟩ ↦ ⟨hbip.mem_of_mem_adj v.2 hadj, v.1, ⟨v, hvS, rfl⟩, hadj⟩,
        fun ⟨_, _, ⟨v, hvS, hvx⟩, hadj⟩ ↦ ⟨v, hvS, hvx ▸ hadj⟩⟩
    rw [himg, ← Finset.card_image_of_injective S Subtype.val_injective]
    exact hHall T fun x hx ↦ by obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
  · intro hdef T hTL
    let S : Finset L := T.subtype (· ∈ L)
    have hcardS : S.card = T.card := Finset.card_bij (fun v _ ↦ v.1)
      (fun _ hv ↦ Finset.mem_subtype.mp hv) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, hTL hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)
    have himg : S.biUnion (fun v : L ↦ H.neighborFinset v.1) = H.neighborsIn R T := by
      ext w; simp only [Finset.mem_biUnion, SimpleGraph.mem_neighborFinset,
        SimpleGraph.mem_neighborsIn, Finset.mem_subtype, S]
      exact ⟨fun ⟨v, hvT, hadj⟩ ↦ ⟨hbip.mem_of_mem_adj v.2 hadj, v.1, hvT, hadj⟩,
        fun ⟨_, x, hxT, hadj⟩ ↦ ⟨⟨x, hTL hxT⟩, hxT, hadj⟩⟩
    rw [← hcardS, ← himg]; exact hdef S

/-- A `k`-fold Hall condition on `bipartiteNeighborFinset G R` yields a pairwise disjoint family
of `k`-element neighbor subsets on `L`. -/
theorem bipartite_k_fold_pairwiseDisjoint_of_hall
    {G : Graph α β} {L R : Finset V(G)} (k : ℕ)
    (hHall : ∀ S ⊆ L, k * S.card ≤ (G.neighborsIn S R).card) :
    ∃ V : L → Finset V(G), (Set.univ : Set L).PairwiseDisjoint V ∧
      (∀ v : L, V v ⊆ bipartiteNeighborFinset G R v) ∧ ∀ v : L, (V v).card = k := by
  classical
  obtain ⟨V, hVdisj, hVsub, hVcard⟩ :=
    (Finset.all_mul_card_le_biUnion_card_iff_exists_pairwiseDisjoint_subset_card_eq
      (S := Finset.univ) (bipartiteNeighborFinset G R) k).mp fun S _ ↦ by
      rw [biUnion_bipartiteNeighborFinset_eq_neighborsIn,
        ← Finset.card_image_of_injective S Subtype.val_injective]
      exact hHall (S.image Subtype.val) fun x hx ↦ by
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx; exact v.2
  exact ⟨V, by simpa using hVdisj, fun v ↦ hVsub v (Finset.mem_univ v),
    fun v ↦ hVcard v (Finset.mem_univ v)⟩

end HallDeficiencyBridges

section CliqueFreeNonNeighborBridge

variable {V : Type u}

/-- The finite set of vertices in `B` that are non-adjacent to `a ∈ A` in `H`. -/
noncomputable def nonAdjNeighborFinset (H : SimpleGraph V) (A B : Finset V) (a : A) : Finset V := by
  classical exact B.filter fun b ↦ ¬ H.Adj a.1 b

/-- Membership characterization for `nonAdjNeighborFinset`. -/
@[simp] theorem mem_nonAdjNeighborFinset (H : SimpleGraph V) (A B : Finset V) (a : A) (b : V) :
    b ∈ nonAdjNeighborFinset H A B a ↔ b ∈ B ∧ ¬ H.Adj a.1 b := by
  classical change b ∈ B.filter (fun b ↦ ¬ H.Adj a.1 b) ↔ b ∈ B ∧ ¬ H.Adj a.1 b; simp

/-- Every non-neighbor in `nonAdjNeighborFinset H A B a` belongs to `B`. -/
theorem nonAdjNeighborFinset_subset (H : SimpleGraph V) (A B : Finset V) (a : A) :
    nonAdjNeighborFinset H A B a ⊆ B := fun _ hb ↦
  ((mem_nonAdjNeighborFinset H A B a _).mp hb).1

/-- The induced bipartite non-adjacency simple graph between `A` and `B` inside `A ∪ B`. -/
def nonAdjBipartiteSimpleGraph [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    SimpleGraph ↥((A ∪ B : Finset V) : Set V) :=
  (Hᶜ.between (A : Set V) (B : Set V)).induce ((A ∪ B : Finset V) : Set V)

/-- Definitional unfolding of `nonAdjBipartiteSimpleGraph`. -/
theorem nonAdjBipartiteSimpleGraph_def [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    nonAdjBipartiteSimpleGraph H A B =
      (Hᶜ.between (A : Set V) (B : Set V)).induce ((A ∪ B : Finset V) : Set V) := (rfl)

/-- Adjacency characterization for `nonAdjBipartiteSimpleGraph`. -/
@[simp] theorem nonAdjBipartiteSimpleGraph_adj [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (u v : ↥((A ∪ B : Finset V) : Set V)) :
    (nonAdjBipartiteSimpleGraph H A B).Adj u v ↔
      u.1 ≠ v.1 ∧ ¬ H.Adj u.1 v.1 ∧ ((u.1 ∈ A ∧ v.1 ∈ B) ∨ (u.1 ∈ B ∧ v.1 ∈ A)) := by
  rw [nonAdjBipartiteSimpleGraph_def, SimpleGraph.induce_adj, SimpleGraph.between_adj,
    SimpleGraph.compl_adj]; tauto

/-- The induced non-adjacency bipartite multigraph on `A ∪ B`. -/
abbrev nonAdjBipartiteGraph [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    Graph ↥((A ∪ B : Finset V) : Set V) (Sym2 ↥((A ∪ B : Finset V) : Set V)) :=
  Graph.ofSimpleGraph (nonAdjBipartiteSimpleGraph H A B)

/-- Definitional unfolding of `nonAdjBipartiteGraph`. -/
theorem nonAdjBipartiteGraph_def [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    nonAdjBipartiteGraph H A B = Graph.ofSimpleGraph (nonAdjBipartiteSimpleGraph H A B) := (rfl)

/-- Left vertex side `A` inside `V(nonAdjBipartiteGraph H A B)`. -/
noncomputable def nonAdjLeftSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    Finset V(nonAdjBipartiteGraph H A B) := by
  classical exact Finset.univ.filter fun v ↦ v.1.1 ∈ A

/-- Right vertex side `B` inside `V(nonAdjBipartiteGraph H A B)`. -/
noncomputable def nonAdjRightSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    Finset V(nonAdjBipartiteGraph H A B) := by
  classical exact Finset.univ.filter fun v ↦ v.1.1 ∈ B

/-- Membership characterization for `nonAdjLeftSide`. -/
@[simp] theorem mem_nonAdjLeftSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (v : V(nonAdjBipartiteGraph H A B)) : v ∈ nonAdjLeftSide H A B ↔ v.1.1 ∈ A := by
  classical
  change v ∈ Finset.univ.filter (fun v : V(nonAdjBipartiteGraph H A B) ↦ v.1.1 ∈ A) ↔ v.1.1 ∈ A
  simp

/-- Membership characterization for `nonAdjRightSide`. -/
@[simp] theorem mem_nonAdjRightSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V)
    (v : V(nonAdjBipartiteGraph H A B)) : v ∈ nonAdjRightSide H A B ↔ v.1.1 ∈ B := by
  classical
  change v ∈ Finset.univ.filter (fun v : V(nonAdjBipartiteGraph H A B) ↦ v.1.1 ∈ B) ↔ v.1.1 ∈ B
  simp

/-- Cardinality of `nonAdjLeftSide H A B` equals `A.card`. -/
@[simp] theorem card_nonAdjLeftSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    (nonAdjLeftSide H A B).card = A.card := by
  refine Finset.card_bij (fun v _ ↦ v.1.1) (fun v hv ↦ (mem_nonAdjLeftSide H A B v).mp hv)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) fun a ha ↦ ?_
  exact ⟨⟨⟨a, Finset.mem_coe.mpr (Finset.mem_union_left B ha)⟩, Set.mem_univ _⟩,
    (mem_nonAdjLeftSide H A B _).mpr ha, rfl⟩

/-- Cardinality of `nonAdjRightSide H A B` equals `B.card`. -/
@[simp] theorem card_nonAdjRightSide [DecidableEq V] (H : SimpleGraph V) (A B : Finset V) :
    (nonAdjRightSide H A B).card = B.card := by
  refine Finset.card_bij (fun v _ ↦ v.1.1) (fun v hv ↦ (mem_nonAdjRightSide H A B v).mp hv)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) fun b hb ↦ ?_
  exact ⟨⟨⟨b, Finset.mem_coe.mpr (Finset.mem_union_right A hb)⟩, Set.mem_univ _⟩,
    (mem_nonAdjRightSide H A B _).mpr hb, rfl⟩

/-- When `A` and `B` are disjoint, `(nonAdjLeftSide H A B, nonAdjRightSide H A B)` is a
bipartition of `nonAdjBipartiteGraph H A B`. -/
theorem isBipartition_nonAdjBipartiteGraph [DecidableEq V] {H : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) :
    (nonAdjBipartiteGraph H A B).IsBipartition (nonAdjLeftSide H A B) (nonAdjRightSide H A B) := by
  refine ⟨Finset.disjoint_left.mpr fun v hvL hvR ↦ Finset.disjoint_left.mp hdisj
      ((mem_nonAdjLeftSide H A B v).mp hvL) ((mem_nonAdjRightSide H A B v).mp hvR),
    fun v ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp v.1.2) with hvA | hvB
      · exact Or.inl ((mem_nonAdjLeftSide H A B v).mpr hvA)
      · exact Or.inr ((mem_nonAdjRightSide H A B v).mpr hvB), @fun _ x y he ↦ ?_⟩
  have hadj := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he.adj
  rw [nonAdjBipartiteSimpleGraph_adj] at hadj
  rcases hadj.2.2 with ⟨hxA, hyB⟩ | ⟨hxB, hyA⟩
  · exact Or.inl ⟨(mem_nonAdjLeftSide H A B x).mpr hxA, (mem_nonAdjRightSide H A B y).mpr hyB⟩
  · exact Or.inr ⟨(mem_nonAdjRightSide H A B x).mpr hxB, (mem_nonAdjLeftSide H A B y).mpr hyA⟩

private lemma exists_isMatching_between_compl_of_injective
    {H : SimpleGraph V} {A B : Finset V} (hdisj : Disjoint A B) (f : A → B)
    (hfinj : Function.Injective f) (hfnadj : ∀ a : A, ¬ H.Adj a (f a)) :
    ∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set V) (B : Set V)),
      (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching := by
  refine ⟨{
    verts := (A : Set V) ∪ (Subtype.val '' Set.range f)
    Adj := fun v w ↦
      (∃ ha : v ∈ A, (f ⟨v, ha⟩ : V) = w) ∨ (∃ hb : w ∈ A, (f ⟨w, hb⟩ : V) = v)
    adj_sub := @fun v w hvw ↦ by
      rcases hvw with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      · exact ⟨⟨fun h ↦ Finset.disjoint_left.mp hdisj ha (h ▸ (f ⟨v, ha⟩).2), hfnadj ⟨v, ha⟩⟩,
          Or.inl ⟨ha, (f ⟨v, ha⟩).2⟩⟩
      · exact ⟨⟨fun h ↦ Finset.disjoint_left.mp hdisj hb (h.symm ▸ (f ⟨w, hb⟩).2),
          fun hadj ↦ hfnadj ⟨w, hb⟩ hadj.symm⟩, Or.inr ⟨(f ⟨w, hb⟩).2, hb⟩⟩
    edge_vert := @fun v w hvw ↦ by
      rcases hvw with ⟨ha, _⟩ | ⟨hb, rfl⟩
      · exact Or.inl ha
      · exact Or.inr ⟨f ⟨w, hb⟩, ⟨⟨w, hb⟩, rfl⟩, rfl⟩
    symm := ⟨fun _ _ hvw ↦ hvw.symm⟩ }, Set.subset_union_left, ?_, ?_⟩
  · rintro v (hvA | ⟨b, ⟨a, rfl⟩, rfl⟩); exacts [Or.inl hvA, Or.inr (f a).2]
  · rintro v (hvA | ⟨b, ⟨a, rfl⟩, rfl⟩)
    · refine ⟨(f ⟨v, hvA⟩ : V), Or.inl ⟨hvA, rfl⟩, ?_⟩
      rintro y (⟨_, rfl⟩ | ⟨hyA, hy⟩); · rfl
      · exact False.elim (Finset.disjoint_left.mp hdisj hvA (hy ▸ (f ⟨y, hyA⟩).2))
    · refine ⟨(a : V), Or.inr ⟨a.2, rfl⟩, ?_⟩
      rintro y (⟨hfa, _⟩ | ⟨hyA, hy⟩)
      · exact False.elim (Finset.disjoint_left.mp hdisj hfa (f a).2)
      · exact congrArg Subtype.val (hfinj (Subtype.ext hy))

/-- **Clique-free non-neighbor matching and edge bound in `Hᶜ.between`:**
Disjoint cliques `A, B` whose union is `(B.card + 1)`-clique-free admit a non-neighbor matching
covering `A`, with `A.card ≤ B.card` and the bipartite edge bound. -/
theorem cliqueFree_nonneighborMatching_bound {H : SimpleGraph V} {A B : Finset V}
    [DecidableRel H.Adj] (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    (∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set V) (B : Set V)),
      (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching) ∧ A.card ≤ B.card ∧
    ((A ×ˢ B).filter fun p ↦ H.Adj p.1 p.2).card + A.card ≤ A.card * B.card := by
  obtain ⟨f, hfinj, hfnadj⟩ :=
    SimpleGraph.exists_injective_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  exact ⟨exists_isMatching_between_compl_of_injective hdisj f hfinj hfnadj,
    Nat.lt_succ_iff.mp
      (SimpleGraph.card_lt_of_isClique_of_cliqueFreeOn hA Set.subset_union_left hfree),
    SimpleGraph.card_bipartiteEdges_add_le_mul_of_isClique_of_cliqueFreeOn hdisj hA hB hfree⟩

/-- Global `CliqueFree` corollary of `cliqueFree_nonneighborMatching_bound`. -/
theorem cliqueFree_nonneighborMatching_bound_of_cliqueFree {H : SimpleGraph V} {A B : Finset V}
    [DecidableRel H.Adj] (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFree (B.card + 1)) :
    (∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set V) (B : Set V)),
      (A : Set V) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set V) ∧ M.IsMatching) ∧ A.card ≤ B.card ∧
    ((A ×ˢ B).filter fun p ↦ H.Adj p.1 p.2).card + A.card ≤ A.card * B.card :=
  cliqueFree_nonneighborMatching_bound hdisj hA hB hfree.cliqueFreeOn

/-- Under disjointness and `(B.card + 1)`-clique-freeness on `A ∪ B`,
`Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 0`. -/
theorem cliqueFree_nonAdj_hallDeficiency_eq_zero {H : SimpleGraph V} {A B : Finset V}
    [DecidableEq V] (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 0 := by
  rw [Finset.hallDeficiency_eq_zero_iff_existsInjective]
  obtain ⟨f, hfinj, hfnadj⟩ :=
    SimpleGraph.exists_injective_not_adj_of_isClique_of_cliqueFreeOn hdisj hA hB hfree
  exact ⟨fun a ↦ (f a).1, fun a b hab ↦ hfinj (Subtype.ext hab),
    fun a ↦ (mem_nonAdjNeighborFinset H A B a (f a).1).mpr ⟨(f a).2, hfnadj a⟩⟩

/-- Under disjointness and `(B.card + 1)`-clique-freeness on `A ∪ B`, `nonAdjBipartiteGraph H A B`
admits a maximum integral flow of value `A.card` saturating `A`. -/
theorem cliqueFree_nonAdj_bipartiteFlow_exists {H : SimpleGraph V} {A B : Finset V}
    [DecidableEq V] (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ f : TauCeti.Flow
        (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
          (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper
        (Sum.inr false) (Sum.inr true),
      f.IsMaximum ∧ f.val = (A.card : ℤ) ∧
      ∀ (v : V(nonAdjBipartiteGraph H A B)) (hv : v ∈ nonAdjLeftSide H A B),
        f.toFun (show (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).Hom
            (Sum.inr false) (Sum.inl v) from
          @TauCeti.AuxTerminalHom.source _
            ((nonAdjBipartiteGraph H A B).BipartiteHom (nonAdjLeftSide H A B))
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) v hv) = 1 := by
  classical
  let G := nonAdjBipartiteGraph H A B
  let L := nonAdjLeftSide H A B; let R := nonAdjRightSide H A B
  have hLR : G.IsBipartition L R := isBipartition_nonAdjBipartiteGraph hdisj
  have hHall_nonAdj := (Finset.hallDeficiency_eq_zero_iff _).mp
    (cliqueFree_nonAdj_hallDeficiency_eq_zero hdisj hA hB hfree)
  have hHall_G : ∀ S ⊆ L, S.card ≤ (G.neighborsIn S R).card := by
    intro S hSL
    let liftA : A → V(G) := fun a ↦
      ⟨⟨a.1, Finset.mem_coe.mpr (Finset.mem_union_left B a.2)⟩, Set.mem_univ _⟩
    let S_A : Finset A := Finset.univ.filter fun a ↦ liftA a ∈ S
    have hcardS : S_A.card = S.card := by
      refine Finset.card_bij (fun a _ ↦ liftA a) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
        (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun x : V(G) ↦ x.1.1) h)) fun v hv ↦ ?_
      exact ⟨⟨v.1.1, (mem_nonAdjLeftSide H A B v).mp (hSL hv)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Subtype.ext (Subtype.ext rfl)⟩
    have hsub : S_A.biUnion (nonAdjNeighborFinset H A B) ⊆
        (G.neighborsIn S R).image (fun w : V(G) ↦ w.1.1) := by
      intro b hb; obtain ⟨a, haS, hba⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hbB, hnadj⟩ := (mem_nonAdjNeighborFinset H A B a b).mp hba
      let w : V(G) := ⟨⟨b, Finset.mem_coe.mpr (Finset.mem_union_right A hbB)⟩, Set.mem_univ _⟩
      have hadj : G.Adj (liftA a) w := by
        dsimp only [G, nonAdjBipartiteGraph]
        rw [Graph.ofSimpleGraph_adj_iff, nonAdjBipartiteSimpleGraph_adj]
        exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj a.2 (h ▸ hbB), hnadj, Or.inl ⟨a.2, hbB⟩⟩
      exact Finset.mem_image.mpr ⟨w, Graph.mem_neighborsIn.mpr
        ⟨(mem_nonAdjRightSide H A B w).mpr hbB, liftA a, (Finset.mem_filter.mp haS).2, hadj⟩,
        rfl⟩
    exact (hcardS.symm.le.trans (hHall_nonAdj S_A)).trans
      ((Finset.card_le_card hsub).trans Finset.card_image_le)
  obtain ⟨x, hx, hsat⟩ :=
    (hLR.exists_isCapacitatedMatching_saturating_left_iff (fun _ ↦ 1)).mpr (by simpa using hHall_G)
  let f' := hx.toBipartiteFlow hLR
  let f : TauCeti.Flow (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper
      (Sum.inr false) (Sum.inr true) := f'
  have hf_val : f.val = (A.card : ℤ) := by
    have hsum_x : ∑ e, (x e : ℤ) = (L.card : ℤ) := by
      rw [← hLR.sum_sum_incidentEdges_left (fun e ↦ (x e : ℤ))]
      calc ∑ v ∈ L, ∑ e ∈ G.incidentEdges {v}, (x e : ℤ) = ∑ _ ∈ L, (1 : ℤ) :=
            Finset.sum_congr rfl fun v hv ↦ by exact_mod_cast hsat v hv
        _ = (L.card : ℤ) := by simp
    change f'.val = (A.card : ℤ); rw [hx.val_toBipartiteFlow hLR, hsum_x]
    exact congrArg (Nat.cast (R := ℤ)) (card_nonAdjLeftSide H A B)
  have hf_max : f.IsMaximum := by
    rw [TauCeti.Flow.isMaximum_iff]; intro g
    have hle := g.val_le_arrowSum (S := Graph.bipartiteCoverSourceSide L R L) (by simp) (by simp)
    rw [arrowSum_bipartiteNetwork_upper_eq,
      hLR.isVertexCover_left.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR (fun _ ↦ 1)]
      at hle
    have hLcard : ∑ _ ∈ L, ((1 : ℕ) : ℤ) = (A.card : ℤ) := by simp [L, card_nonAdjLeftSide H A B]
    exact hle.trans_eq (hLcard.trans hf_val.symm)
  refine ⟨f, hf_max, hf_val, fun v hv ↦ ?_⟩
  change f'.toFun (TauCeti.AuxTerminalHom.source hv) = 1
  rw [hx.toBipartiteFlow_source hLR hv]; exact_mod_cast hsat v hv

/-- On `nonAdjBipartiteGraph H A B` with `H.CliqueFreeOn (A ∪ B) (B.card + 1)`, the unit-capacity
minimum cut and vertex cover number equal `A.card`. -/
theorem cliqueFree_nonAdj_bipartiteNetwork_minCut_eq_card {H : SimpleGraph V} {A B : Finset V}
    [DecidableEq V] (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    TauCeti.TerminalCut.pairMinimumValue
        (fun S ↦ TauCeti.arrowSum
          (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper S Sᶜ)
        (Sum.inr false) (Sum.inr true) = (A.card : ℤ) ∧
      (nonAdjBipartiteGraph H A B).toSimpleGraph.vertexCoverNum.toNat = A.card := by
  classical
  have hLR := isBipartition_nonAdjBipartiteGraph (H := H) hdisj
  obtain ⟨f, hfmax, hfval, _⟩ := cliqueFree_nonAdj_bipartiteFlow_exists hdisj hA hB hfree
  obtain ⟨hmin, hvc, hmax⟩ := bipartiteNetwork_minCut_eq_card_sub_hallDeficiency hLR
  have hmin_eq : TauCeti.TerminalCut.pairMinimumValue
      (fun S ↦ TauCeti.arrowSum (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
        (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper S Sᶜ)
      (Sum.inr false) (Sum.inr true) = (A.card : ℤ) := (hmax f hfmax).symm.trans hfval
  have h2 : (nonAdjLeftSide H A B).card - Finset.hallDeficiency (bipartiteNeighborFinset
      (nonAdjBipartiteGraph H A B) (nonAdjRightSide H A B) :
      nonAdjLeftSide H A B → Finset V(nonAdjBipartiteGraph H A B)) = A.card := by
    exact_mod_cast (hmin.symm.trans hmin_eq)
  exact ⟨hmin_eq, hvc.symm.trans h2⟩

/-- Balanced clique-free non-neighbor coupling: when `A.card = B.card`, disjoint cliques `A` and
`B` whose union is `(B.card + 1)`-clique-free admit an integer non-edge coupling with unit
marginals. -/
theorem cliqueFree_balanced_nonAdj_isEdgeSupportedCoupling {H : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hcard : A.card = B.card) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ f : A → B → ℤ, (∀ a b, 0 ≤ f a b) ∧ (∀ a b, H.Adj a.1 b.1 → f a b = 0) ∧
      (∀ a, ∑ b, f a b = 1) ∧ (∀ b, ∑ a, f a b = 1) := by
  classical
  have hHall := (Finset.hallDeficiency_eq_zero_iff _).mp
    (cliqueFree_nonAdj_hallDeficiency_eq_zero hdisj hA hB hfree)
  obtain ⟨f, hf, -⟩ := (TauCeti.exists_isEdgeSupportedCoupling_mem_iff
    (R := fun (a : A) (b : B) ↦ ¬ H.Adj a.1 b.1) (w₁ := fun _ ↦ (1 : ℤ))
    (w₂ := fun _ ↦ (1 : ℤ)) (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) ⊤
    (fun _ ↦ trivial) (fun _ ↦ trivial)).mpr ⟨by simp [hcard], fun S T hST ↦ by
      have hsub : S.biUnion (nonAdjNeighborFinset H A B) ⊆ T.image Subtype.val := by
        intro b hb; obtain ⟨a, haS, hba⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hbB, hnadj⟩ := (mem_nonAdjNeighborFinset H A B a b).mp hba
        exact Finset.mem_image.mpr ⟨⟨b, hbB⟩, hST a haS ⟨b, hbB⟩ hnadj, rfl⟩
      simpa using (hHall S).trans ((Finset.card_le_card hsub).trans Finset.card_image_le)⟩
  exact ⟨f, hf.nonneg, fun a b hadj ↦ hf.eq_zero_of_not_rel (not_not.mpr hadj),
    hf.sum_right, hf.sum_left⟩

/-- When `A.card = B.card`, disjoint cliques `A` and `B` with `(B.card + 1)`-clique-free union
admit a bijection `A ≃ B` avoiding all edges of `H`. -/
theorem cliqueFree_balanced_nonAdj_equiv_exists {H : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hcard : A.card = B.card) (hA : H.IsClique (A : Set V))
    (hB : H.IsClique (B : Set V)) (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ e : A ≃ B, ∀ a : A, ¬ H.Adj a.1 (e a).1 := by
  classical
  obtain ⟨e₀⟩ := Fintype.truncEquivOfCardEq (by simp [hcard] : Fintype.card B = Fintype.card A)
  let t : A → Finset A := fun a ↦ Finset.univ.filter fun a' : A ↦ ¬ H.Adj a.1 (e₀.symm a').1
  have hHall := (Finset.hallDeficiency_eq_zero_iff _).mp
    (cliqueFree_nonAdj_hallDeficiency_eq_zero hdisj hA hB hfree)
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.all_card_le_biUnion_card_iff_exists t).mp fun S ↦ by
    have hsub : S.biUnion (nonAdjNeighborFinset H A B) ⊆
        ((S.biUnion t).map e₀.symm.toEmbedding).image Subtype.val := by
      intro b hb; obtain ⟨a, haS, hba⟩ := Finset.mem_biUnion.mp hb
      obtain ⟨hbB, hnadj⟩ := (mem_nonAdjNeighborFinset H A B a b).mp hba
      refine Finset.mem_image.mpr ⟨⟨b, hbB⟩, Finset.mem_map.mpr
        ⟨e₀ ⟨b, hbB⟩, Finset.mem_biUnion.mpr ⟨a, haS, ?_⟩, e₀.symm_apply_apply _⟩, rfl⟩
      simp [t, hnadj]
    exact (hHall S).trans
      ((Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_map _).le))
  exact ⟨σ.trans e₀.symm, fun a ↦ by simpa [t] using hσ a⟩

/-- Master-map transversal characterization for non-neighbor matchings between disjoint cliques in
`Hᶜ.between (A : Set V) (B : Set V)`. -/
theorem cliqueFree_nonAdj_injOn_transversal {H : SimpleGraph V} {A B : Finset V}
    (hdisj : Disjoint A B) (hA : H.IsClique (A : Set V)) (hB : H.IsClique (B : Set V))
    (hfree : H.CliqueFreeOn (A ∪ B : Set V) (B.card + 1)) :
    ∃ m : V → V, (∀ a ∈ A, m a ∈ B ∧ (Hᶜ.between (A : Set V) (B : Set V)).Adj a (m a)) ∧
      Set.InjOn m (A : Set V) := by
  classical
  have hHall := (Finset.hallDeficiency_eq_zero_iff _).mp
    (cliqueFree_nonAdj_hallDeficiency_eq_zero hdisj hA hB hfree)
  obtain ⟨m, hm⟩ := (SimpleGraph.exists_isOneToRMasterMap_iff_hall
    (Hᶜ.between (A : Set V) (B : Set V)) A B 1).mpr fun S hSA ↦ by
      let S_A : Finset A := S.subtype (· ∈ A)
      have hcardS : S_A.card = S.card := Finset.card_bij (fun a _ ↦ a.1)
        (fun _ ha ↦ Finset.mem_subtype.mp ha) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, hSA hx⟩, Finset.mem_subtype.mpr hx, rfl⟩)
      have hsub : S_A.biUnion (nonAdjNeighborFinset H A B) ⊆
          (Hᶜ.between (A : Set V) (B : Set V)).neighborsIn B S := by
        intro b hb; obtain ⟨a, haS, hba⟩ := Finset.mem_biUnion.mp hb
        obtain ⟨hbB, hnadj⟩ := (mem_nonAdjNeighborFinset H A B a b).mp hba
        rw [SimpleGraph.mem_neighborsIn]; refine ⟨hbB, a.1, Finset.mem_subtype.mp haS, ?_⟩
        rw [SimpleGraph.between_adj, SimpleGraph.compl_adj]
        exact ⟨⟨fun h ↦ Finset.disjoint_left.mp hdisj a.2 (h ▸ hbB), hnadj⟩, Or.inl ⟨a.2, hbB⟩⟩
      calc S.card = S_A.card := hcardS.symm
        _ ≤ (S_A.biUnion (nonAdjNeighborFinset H A B)).card := hHall S_A
        _ ≤ ((Hᶜ.between (A : Set V) (B : Set V)).neighborsIn B S).card :=
          Finset.card_le_card hsub
        _ = 1 * ((Hᶜ.between (A : Set V) (B : Set V)).neighborsIn B S).card := (one_mul _).symm
  exact ⟨m, (SimpleGraph.isOneToRMasterMap_one_iff _ A B m).mp hm⟩

end CliqueFreeNonNeighborBridge

section Witnesses

private lemma fin_four_disjoint_zero_one_two_three :
    Disjoint ({0, 1} : Finset (Fin 4)) {2, 3} := by decide

private lemma fin_four_disjoint_zero_two_one_three :
    Disjoint ({0, 2} : Finset (Fin 4)) {1, 3} := by decide

/-- Positive and negative cut-capacity threshold witness on `K₂ = (⊤ : SimpleGraph (Fin 2))`. -/
theorem cutThreshold_witness_completeTwo :
    let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
    let L : Finset V(G) := {⟨(0 : Fin 2), Set.mem_univ _⟩}
    let R : Finset V(G) := {⟨(1 : Fin 2), Set.mem_univ _⟩}
    let S_small : Finset (V(G) ⊕ Bool) := {Sum.inr false}
    let S_cross : Finset (V(G) ⊕ Bool) := {Sum.inr false, Sum.inl ⟨(0 : Fin 2), Set.mem_univ _⟩}
    G.IsBipartition L R ∧
      TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S_small S_smallᶜ <
        Graph.bipartiteLargeCapacity L (fun _ ↦ 1) ∧
      G.IsVertexCover (Graph.bipartiteCutCover L R S_small : Set V(G)) ∧
      Graph.bipartiteLargeCapacity L (fun _ ↦ 1) ≤
        TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper S_cross S_crossᶜ ∧
      ¬ G.IsVertexCover (Graph.bipartiteCutCover L R S_cross : Set V(G)) := by
  classical
  let G := Graph.ofSimpleGraph (⊤ : SimpleGraph (Fin 2))
  let v₀ : V(G) := ⟨(0 : Fin 2), Set.mem_univ _⟩; let v₁ : V(G) := ⟨(1 : Fin 2), Set.mem_univ _⟩
  let L : Finset V(G) := {v₀}; let R : Finset V(G) := {v₁}
  let S_small : Finset (V(G) ⊕ Bool) := {Sum.inr false}
  let S_cross : Finset (V(G) ⊕ Bool) := {Sum.inr false, Sum.inl v₀}
  have hv01 : v₀ ≠ v₁ := fun h ↦ by cases congrArg Subtype.val h
  have hLR : G.IsBipartition L R := by
    refine ⟨by simp [L, R, hv01], fun ⟨x, _⟩ ↦ by fin_cases x <;> simp [L, R, v₀, v₁],
      @fun _ x y he ↦ ?_⟩
    have hne : x.1 ≠ y.1 := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he.adj
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp_all [L, R, v₀, v₁]
  have hsmall_eq : S_small = Graph.bipartiteCoverSourceSide L R L := by
    ext z; rcases z with ⟨x, hx⟩ | t
    · fin_cases x <;> simp [S_small, L, R, v₀, v₁, hv01, hv01.symm]
    · cases t <;> simp [S_small]
  have hlt : TauCeti.arrowSum (Graph.bipartiteNetwork G L R (fun _ ↦ 1)).upper
      S_small S_smallᶜ < Graph.bipartiteLargeCapacity L (fun _ ↦ 1) :=
    hsmall_eq ▸ bipartiteCoverSourceSide_arrowSum_lt_largeCapacity hLR (fun _ ↦ 1)
      hLR.isVertexCover_left le_rfl
  have hsmall_vc : G.IsVertexCover (Graph.bipartiteCutCover L R S_small : Set V(G)) :=
    hLR.isVertexCover_bipartiteCutCover (fun _ ↦ 1)
      (arrowSum_bipartiteNetwork_upper_eq L R _ S_small S_smallᶜ ▸ hlt)
  have hedge : G.IsLink s((0 : Fin 2), 1) v₀ v₁ := by simp [G, Graph.ofSimpleGraph, v₀, v₁]
  let e_hom : G.BipartiteHom L v₀ v₁ := ⟨⟨s(0, 1), hedge.edge_mem⟩, hedge, by simp [L]⟩
  have hge := bipartiteLargeCapacity_le_arrowSum_of_crossing L R (fun _ ↦ 1) (S := S_cross) e_hom
    (by simp [S_cross]) (by simp [S_cross, hv01.symm])
  have hnot_vc : ¬ G.IsVertexCover (Graph.bipartiteCutCover L R S_cross : Set V(G)) := fun hvc ↦ by
    rcases (Graph.isVertexCover_def.mp hvc) hedge with h0 | h1 <;>
      simp [S_cross, L, R, hv01, hv01.symm] at *
  exact ⟨hLR, hlt, hsmall_vc, hge, hnot_vc⟩

/-- Positive bipartite network, Hall deficiency, and clique-free non-neighbor flow witness on
`C₄` (`cycleGraph 4` on `Fin 4`). -/
theorem cycleGraph_four_bipartite_and_nonAdj_flow_witness :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    ∃ (H : SimpleGraph (Fin 4)) (_ : DecidableRel H.Adj),
      H.IsBipartiteWith (({0, 2} : Finset (Fin 4)) : Set (Fin 4))
        (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) ∧
      H.CliqueFree 3 ∧ H.IsClique (A : Set (Fin 4)) ∧ H.IsClique (B : Set (Fin 4)) ∧
      H.vertexCoverNum.toNat = 2 ∧
      Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 0 ∧
      (∃ f : TauCeti.Flow
          (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper
          (Sum.inr false) (Sum.inr true),
        f.IsMaximum ∧ f.val = 2) ∧
      ((A ×ˢ B).filter fun (p : Fin 4 × Fin 4) ↦ H.Adj p.1 p.2).card + A.card =
        A.card * B.card := by
  let H := SimpleGraph.cycleGraph 4; let instD : DecidableRel H.Adj := inferInstance; classical
  let A : Finset (Fin 4) := {0, 1}; let B : Finset (Fin 4) := {2, 3}
  have hbip : H.IsBipartiteWith (({0, 2} : Finset (Fin 4)) : Set (Fin 4))
      (({1, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
    refine ⟨Finset.disjoint_coe.mpr fin_four_disjoint_zero_two_one_three, fun v w hadj ↦ ?_⟩
    have hsum := TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj
    fin_cases v <;> fin_cases w <;> simp_all
  obtain ⟨hdisj, hA, hB, hfree', -, htight⟩ :=
    SimpleGraph.cycleGraph_four_nonEdge_matching_and_tight_edges
  have hfree : H.CliqueFree 3 := by simpa using hfree'
  have hfreeOn : H.CliqueFreeOn (A ∪ B : Set (Fin 4)) (B.card + 1) := hfree'.cliqueFreeOn
  have hmatch : ∃ M : H.Subgraph, M.IsMatching ∧
      (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) ⊆ M.verts := by
    refine ⟨{
      verts := Set.univ
      Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
      adj_sub := @fun u v huv ↦ by
        rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      edge_vert := @fun _ _ _ ↦ Set.mem_univ _
      symm := ⟨fun _ _ h ↦ by tauto⟩ }, fun v _ ↦ ?_, fun _ _ ↦ Set.mem_univ _⟩
    fin_cases v <;> [exact ⟨1, by simp, by simp⟩; exact ⟨0, by simp, by simp⟩;
      exact ⟨3, by simp, by simp⟩; exact ⟨2, by simp, by simp⟩]
  have hdef_bip :=
    (simpleGraph_isBipartiteWith_exists_isMatching_iff_hallDeficiency_eq_zero hbip).mp hmatch
  have hvc : H.vertexCoverNum.toNat = 2 := by
    have heq := simpleGraph_vertexCoverNum_eq_card_sub_hallDeficiency hbip
    rw [hdef_bip] at heq; simpa using heq
  obtain ⟨f, hfmax, hfval, _⟩ := cliqueFree_nonAdj_bipartiteFlow_exists hdisj hA hB hfreeOn
  exact ⟨H, instD, hbip, hfree, hA, hB, hvc,
    cliqueFree_nonAdj_hallDeficiency_eq_zero hdisj hA hB hfreeOn,
    ⟨f, hfmax, by simpa [A] using hfval⟩, by convert htight⟩

/-- Negative sharpness witness on `K₄ = (⊤ : SimpleGraph (Fin 4))`. -/
theorem completeGraph_four_not_cliqueFree_nonAdj_witness :
    let H : SimpleGraph (Fin 4) := ⊤
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    ¬ H.CliqueFree 3 ∧
      Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 2 ∧
      (¬ ∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set (Fin 4)) (B : Set (Fin 4))),
        (A : Set (Fin 4)) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set (Fin 4)) ∧ M.IsMatching) ∧
      ∀ f : TauCeti.Flow
          (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper
          (Sum.inr false) (Sum.inr true),
        f.val = 0 := by
  classical
  let H : SimpleGraph (Fin 4) := ⊤
  let A : Finset (Fin 4) := {0, 1}; let B : Finset (Fin 4) := {2, 3}
  have hnb_empty : ∀ a : A, nonAdjNeighborFinset H A B a = ∅ := fun a ↦ by
    ext b; simp only [mem_nonAdjNeighborFinset, Finset.notMem_empty, iff_false, not_and, not_not, H]
    exact fun hb h ↦ Finset.disjoint_left.mp fin_four_disjoint_zero_one_two_three a.2 (h ▸ hb)
  have hdef : Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 2 := by
    rw [show nonAdjNeighborFinset H A B = fun _ ↦ ∅ from funext hnb_empty,
      Finset.hallDeficiency_empty_family, Fintype.card_coe]; decide
  have hnomatch :
      ¬ ∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set (Fin 4)) (B : Set (Fin 4))),
        (A : Set (Fin 4)) ⊆ M.verts ∧ M.verts ⊆ (A ∪ B : Set (Fin 4)) ∧ M.IsMatching := by
    rintro ⟨M, hAM, _, hM⟩
    obtain ⟨w, hw, _⟩ := hM (hAM (by decide : (0 : Fin 4) ∈ (A : Set (Fin 4))))
    have hadj := M.adj_sub hw; rw [SimpleGraph.between_adj, SimpleGraph.compl_adj] at hadj
    exact hadj.1.2 hadj.1.1
  have hflow0 :
      ∀ f : TauCeti.Flow
          (Graph.bipartiteNetwork (nonAdjBipartiteGraph H A B)
            (nonAdjLeftSide H A B) (nonAdjRightSide H A B) (fun _ ↦ 1)).upper
          (Sum.inr false) (Sum.inr true), f.val = 0 := fun f ↦ by
    have hLR := isBipartition_nonAdjBipartiteGraph (H := H) fin_four_disjoint_zero_one_two_three
    have hvc_empty : (nonAdjBipartiteGraph H A B).IsVertexCover
        ((∅ : Finset V(nonAdjBipartiteGraph H A B)) : Set V(nonAdjBipartiteGraph H A B)) := by
      rw [Graph.isVertexCover_def]; intro e x y he; exfalso
      have hadj := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he.adj
      rw [nonAdjBipartiteSimpleGraph_adj] at hadj; exact hadj.2.1 hadj.1
    have hle := f.val_le_arrowSum
      (S := Graph.bipartiteCoverSourceSide (nonAdjLeftSide H A B) (nonAdjRightSide H A B) ∅)
      (by simp) (by simp)
    rw [arrowSum_bipartiteNetwork_upper_eq,
      hvc_empty.arrowSum_bipartiteCapacity_bipartiteCoverSourceSide hLR (fun _ ↦ 1)] at hle
    simp only [Finset.sum_empty] at hle; exact le_antisymm hle f.val_nonneg
  exact ⟨SimpleGraph.not_cliqueFree_completeGraph_four_three, hdef, hnomatch, hflow0⟩

/-- Weighted vertex-cover and edge-deletion sensitivity witness on `K₂`. -/
theorem weighted_cover_and_deleteEdges_witness_completeTwo :
    let H : SimpleGraph (Fin 2) := ⊤
    let G := Graph.ofSimpleGraph H
    ∃ b : V(G) → ℕ,
      b ⟨(0 : Fin 2), Set.mem_univ _⟩ = 2 ∧ b ⟨(1 : Fin 2), Set.mem_univ _⟩ = 1 ∧
      minCoverWeight G b = 1 ∧
      minCoverWeight (G.deleteEdges {s((0 : Fin 2), 1)}) (fun _ ↦ 1) = 0 := by
  classical
  let H : SimpleGraph (Fin 2) := ⊤; let G := Graph.ofSimpleGraph H
  let v₀ : V(G) := ⟨(0 : Fin 2), Set.mem_univ _⟩; let v₁ : V(G) := ⟨(1 : Fin 2), Set.mem_univ _⟩
  let L : Finset V(G) := {v₀}; let R : Finset V(G) := {v₁}
  let b : V(G) → ℕ := fun v ↦ (![2, 1] : Fin 2 → ℕ) v.1
  have hv01 : v₀ ≠ v₁ := fun h ↦ by cases congrArg Subtype.val h
  have hLR : G.IsBipartition L R := by
    refine ⟨by simp [L, R, hv01], fun ⟨x, _⟩ ↦ by fin_cases x <;> simp [L, R, v₀, v₁],
      @fun _ x y he ↦ ?_⟩
    have hne : x.1 ≠ y.1 := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he.adj
    rcases x with ⟨x, hx⟩; rcases y with ⟨y, hy⟩
    fin_cases x <;> fin_cases y <;> simp_all [L, R, v₀, v₁]
  have hbR : ∑ v ∈ R, b v = 1 := by simp [R, b, v₁]
  have hRmin : IsMinWeightVertexCover G b R := by
    refine ⟨hLR.isVertexCover_right, fun C' hC' ↦ ?_⟩
    have hedge : G.IsLink s((0 : Fin 2), 1) v₀ v₁ := by simp [G, Graph.ofSimpleGraph, H, v₀, v₁]
    rcases (Graph.isVertexCover_def.mp hC') hedge with h0 | h1
    · have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) h0
      have : b v₀ = 2 := by simp [b, v₀]
      omega
    · have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) h1
      have : b v₁ = 1 := by simp [b, v₁]
      omega
  have hmin1 : minCoverWeight G b = 1 := by
    have := (isMinWeightVertexCover_iff_sum_eq_minCoverWeight hLR b R).mp hRmin; omega
  have hdel := Graph.ofSimpleGraph_deleteEdges H {s((0 : Fin 2), 1)}
  have hvc_empty : (G.deleteEdges {s((0 : Fin 2), 1)}).IsVertexCover
      ((∅ : Finset V(G.deleteEdges {s((0 : Fin 2), 1)})) :
        Set V(G.deleteEdges {s((0 : Fin 2), 1)})) := by
    rw [Graph.isVertexCover_def]; intro e x y he; exfalso
    have he' : (Graph.ofSimpleGraph (H.deleteEdges {s((0 : Fin 2), 1)})).IsLink e x.1 y.1 := by
      dsimp only [G] at he; rwa [← hdel]
    have hadj := (Graph.ofSimpleGraph_adj_iff x.1 y.1).mp he'.adj
    rw [SimpleGraph.deleteEdges_adj] at hadj; rcases x with ⟨x, _⟩; rcases y with ⟨y, _⟩
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]
  have hmin0 : minCoverWeight (G.deleteEdges {s((0 : Fin 2), 1)}) (fun _ ↦ 1) = 0 := by
    have hle : minCoverWeight (G.deleteEdges {s((0 : Fin 2), 1)}) (fun _ ↦ 1) ≤ 0 := by
      rw [minCoverWeight_def]; exact Nat.sInf_le ⟨∅, hvc_empty, by simp⟩
    omega
  exact ⟨b, by simp [b], by simp [b], hmin1, hmin0⟩

/-- Negative sharpness witness on the star graph `K_{1,3}` on `Fin 4`. -/
theorem star_four_clique_sharpness_witness :
    let A : Finset (Fin 4) := {0, 1}
    let B : Finset (Fin 4) := {2, 3}
    ∃ H : SimpleGraph (Fin 4),
      H.IsClique (A : Set (Fin 4)) ∧ ¬ H.IsClique (B : Set (Fin 4)) ∧ H.CliqueFree 3 ∧
      Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 1 ∧
      H.IsBipartiteWith (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
        (({1} : Finset (Fin 4)) : Set (Fin 4)) ∧ H.vertexCoverNum.toNat = 1 := by
  classical
  let H := SimpleGraph.starGraph (1 : Fin 4)
  let A : Finset (Fin 4) := {0, 1}; let B : Finset (Fin 4) := {2, 3}
  have hA : H.IsClique (A : Set (Fin 4)) := by
    rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
    exact fun hne ↦ SimpleGraph.starGraph_adj.mpr ⟨hne, Or.inr rfl⟩
  have hnB : ¬ H.IsClique (B : Set (Fin 4)) := fun hB ↦ by
    have h23 := hB (by decide : (2 : Fin 4) ∈ (B : Set (Fin 4)))
      (by decide : (3 : Fin 4) ∈ (B : Set (Fin 4))) (by decide)
    rcases (SimpleGraph.starGraph_adj.mp h23).2 with h | h <;> exact absurd h (by decide)
  have hfree : H.CliqueFree 3 := fun t ht ↦ by
    rw [SimpleGraph.is3Clique_iff] at ht
    rcases ht with ⟨a, b, c, hab, hac, hbc, -⟩
    rw [SimpleGraph.starGraph_adj] at hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hdef_nonAdj : Finset.hallDeficiency (nonAdjNeighborFinset H A B) = 1 := by
    have hle : Finset.hallDeficiency (nonAdjNeighborFinset H A B) ≤ 1 := by
      rw [Finset.hallDeficiency_le_iff]; intro S
      by_cases h0 : (⟨0, by decide⟩ : A) ∈ S
      · have h2 : (2 : Fin 4) ∈ S.biUnion (nonAdjNeighborFinset H A B) := by
          refine Finset.mem_biUnion.mpr ⟨⟨0, by decide⟩, h0,
            (mem_nonAdjNeighborFinset ..).mpr ⟨by decide, fun hadj ↦ ?_⟩⟩
          rcases (SimpleGraph.starGraph_adj.mp hadj).2 with h | h <;> exact absurd h (by decide)
        have h1le := Finset.card_pos.mpr ⟨2, h2⟩
        have hScard : S.card ≤ 2 :=
          (Finset.card_le_univ S).trans_eq (by rw [Fintype.card_coe]; decide)
        omega
      · have hsub : S ⊆ ({⟨1, by decide⟩} : Finset A) := fun ⟨x, hxA⟩ hx ↦ by
          fin_cases x <;> first | exact absurd hx h0 | exact Finset.mem_singleton.mpr rfl |
            exact absurd hxA (by decide)
        have hScard := (Finset.card_le_card hsub).trans (by simp : ({⟨1,
          by decide⟩} : Finset A).card ≤ 1)
        omega
    have hsub := Finset.card_sub_card_biUnion_le_hallDeficiency
      (nonAdjNeighborFinset H A B) {⟨1, by decide⟩}
    have hbi : ({⟨1, by decide⟩} : Finset A).biUnion (nonAdjNeighborFinset H A B) = ∅ := by
      ext b; simp only [Finset.mem_biUnion, Finset.mem_singleton, mem_nonAdjNeighborFinset,
        exists_eq_left, Finset.notMem_empty, iff_false, not_and, not_not]
      exact fun hb ↦ SimpleGraph.starGraph_adj.mpr ⟨fun h1b ↦ by subst h1b; simp [B] at hb,
        Or.inl rfl⟩
    rw [hbi] at hsub
    have hge : 1 ≤ Finset.hallDeficiency (nonAdjNeighborFinset H A B) := by simpa using hsub
    omega
  have hbip : H.IsBipartiteWith (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4))
      (({1} : Finset (Fin 4)) : Set (Fin 4)) := by
    refine ⟨Finset.disjoint_coe.mpr (by decide), fun u v huv ↦ ?_⟩
    rw [SimpleGraph.starGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
  have hvc : H.vertexCoverNum.toNat = 1 := by
    have hle1 : H.vertexCoverNum ≤ (({1} : Finset (Fin 4)) : Set (Fin 4)).encard :=
      SimpleGraph.IsVertexCover.vertexCoverNum_le fun u v huv ↦ by
        rcases (SimpleGraph.starGraph_adj.mp huv).2 with rfl | rfl <;> simp
    have hge1 : 1 ≤ H.vertexCoverNum.toNat := by
      by_contra! h0
      have hvc0 : H.vertexCoverNum = 0 := by
        have hne : H.vertexCoverNum ≠ ⊤ := SimpleGraph.vertexCoverNum_ne_top_of_finite
        simpa [show H.vertexCoverNum.toNat = 0 by omega] using (ENat.natCast_toNat hne).symm
      rw [SimpleGraph.vertexCoverNum_eq_zero] at hvc0
      have hadj : H.Adj 1 0 := SimpleGraph.starGraph_adj.mpr ⟨by decide, Or.inl rfl⟩
      rw [hvc0] at hadj; exact hadj
    have hle1' : H.vertexCoverNum.toNat ≤ 1 :=
      ENat.toNat_le_of_le_natCast (by simpa using hle1 : H.vertexCoverNum ≤ (1 : ℕ∞))
    omega
  exact ⟨H, hA, hnB, hfree, hdef_nonAdj, hbip, hvc⟩

/-- Negative sharpness witness for `Disjoint A B` on `K₂ = (⊤ : SimpleGraph (Fin 2))`. -/
theorem completeGraph_two_disjoint_sharpness_witness :
    let H : SimpleGraph (Fin 2) := ⊤
    let A : Finset (Fin 2) := {0, 1}
    H.IsClique (A : Set (Fin 2)) ∧ H.CliqueFree (A.card + 1) ∧ ¬ Disjoint A A ∧
      ¬ ∃ M : SimpleGraph.Subgraph (Hᶜ.between (A : Set (Fin 2)) (A : Set (Fin 2))),
        (A : Set (Fin 2)) ⊆ M.verts ∧ M.verts ⊆ (A : Set (Fin 2)) ∧ M.IsMatching := by
  refine ⟨SimpleGraph.IsClique.top _, SimpleGraph.cliqueFree_of_card_lt (by decide), by decide,
    ?_⟩
  rintro ⟨M, hAM, _, hM⟩
  obtain ⟨w, hw, _⟩ := hM (hAM (by decide : (0 : Fin 2) ∈ (({0, 1} : Finset (Fin 2)) : Set _)))
  have hadj := M.adj_sub hw; rw [SimpleGraph.between_adj, SimpleGraph.compl_adj] at hadj
  exact hadj.1.2 hadj.1.1

end Witnesses

end Combinatorics.GraphMatchingKonigInterop
