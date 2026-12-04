module

public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Mean Orders of Subtrees in Graphs and Trees

This module defines subtree counts, total subtree orders, global and local (rooted) mean subtree
orders, local mean subtree excess, and edge-rooted variants on simple graphs, together with
basic positivity/cardinality bounds and graph-isomorphism invariance.

## Main declarations

- `SimpleGraph.subtreeCount`, `SimpleGraph.subtreeTotalOrder`, `SimpleGraph.meanSubtreeOrder`
- `SimpleGraph.rootedSubtreeCount`, `SimpleGraph.rootedSubtreeTotalOrder`,
  `SimpleGraph.localMeanSubtreeOrder`, `SimpleGraph.localMeanSubtreeExcess`
- `SimpleGraph.edgeRootedSubtreeCount`, `SimpleGraph.edgeRootedSubtreeTotalOrder`,
  `SimpleGraph.edgeLocalMeanSubtreeOrder`
- `SimpleGraph.one_le_rootedSubtreeCount`, `SimpleGraph.one_le_subtreeCount`,
  `SimpleGraph.IsTree.one_le_rootedSubtreeCount`, `SimpleGraph.IsTree.one_le_subtreeCount`,
  `SimpleGraph.one_le_localMeanSubtreeOrder`, `SimpleGraph.zero_le_localMeanSubtreeExcess`,
  `SimpleGraph.localMeanSubtreeOrder_le_card`, `SimpleGraph.one_le_meanSubtreeOrder`,
  `SimpleGraph.meanSubtreeOrder_le_card`
- `SimpleGraph.Iso.subtreeCount_eq`, `SimpleGraph.Iso.subtreeTotalOrder_eq`,
  `SimpleGraph.Iso.meanSubtreeOrder_eq`, `SimpleGraph.Iso.rootedSubtreeCount_eq`,
  `SimpleGraph.Iso.rootedSubtreeTotalOrder_eq`, `SimpleGraph.Iso.localMeanSubtreeOrder_eq`,
  `SimpleGraph.Iso.localMeanSubtreeExcess_eq`
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Subtree Counts, Total Orders, and Mean Orders -/

section SubtreeMeanDefs

variable {V : Type*}

/-- The number of subtrees of a simple graph `G` (equal to `0` if infinitely many). -/
noncomputable def subtreeCount (G : SimpleGraph V) : ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubtree}

/-- Definitional characterization of `SimpleGraph.subtreeCount`. -/
theorem subtreeCount_def (G : SimpleGraph V) :
    G.subtreeCount = Nat.card {H : G.Subgraph // H.IsSubtree} := rfl

private theorem finite_subgraph_of_finite [Finite V] (G : SimpleGraph V) : Finite G.Subgraph :=
  Finite.of_injective (fun H : G.Subgraph ↦ (H.verts, H.Adj)) fun H₁ H₂ h ↦ by
    cases H₁; cases H₂; cases h; rfl

attribute [local instance] finite_subgraph_of_finite

/-- The sum of vertex cardinalities over all subtrees of a finite simple graph `G`
(equal to `0` if infinitely many). -/
noncomputable def subtreeTotalOrder (G : SimpleGraph V) : ℕ := by
  classical
  exact if h : Finite {H : G.Subgraph // H.IsSubtree} then
    let _ : Fintype {H : G.Subgraph // H.IsSubtree} := Fintype.ofFinite _
    ∑ H : {H : G.Subgraph // H.IsSubtree}, Nat.card H.1.verts
  else 0

/-- The mean order (average number of vertices) of a subtree of `G`. -/
noncomputable def meanSubtreeOrder (G : SimpleGraph V) : ℝ :=
  (G.subtreeTotalOrder : ℝ) / (G.subtreeCount : ℝ)

/-- Definitional characterization of `SimpleGraph.meanSubtreeOrder`. -/
theorem meanSubtreeOrder_def (G : SimpleGraph V) :
    G.meanSubtreeOrder = (G.subtreeTotalOrder : ℝ) / (G.subtreeCount : ℝ) := rfl

/-- The number of subtrees of `G` containing the root vertex `r`. -/
noncomputable def rootedSubtreeCount (G : SimpleGraph V) (r : V) : ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts}

/-- Definitional characterization of `SimpleGraph.rootedSubtreeCount`. -/
theorem rootedSubtreeCount_def (G : SimpleGraph V) (r : V) :
    G.rootedSubtreeCount r = Nat.card {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := rfl

/-- The sum of vertex cardinalities over all subtrees of `G` containing `r`. -/
noncomputable def rootedSubtreeTotalOrder (G : SimpleGraph V) (r : V) : ℕ := by
  classical
  exact if h : Finite {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts} then
    let _ : Fintype {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts} := Fintype.ofFinite _
    ∑ H : {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts}, Nat.card H.1.verts
  else 0

/-- The local mean subtree order of `G` at `r`: the average vertex cardinality among subtrees of `G`
containing `r`. -/
noncomputable def localMeanSubtreeOrder (G : SimpleGraph V) (r : V) : ℝ :=
  (G.rootedSubtreeTotalOrder r : ℝ) / (G.rootedSubtreeCount r : ℝ)

/-- Definitional characterization of `SimpleGraph.localMeanSubtreeOrder`. -/
theorem localMeanSubtreeOrder_def (G : SimpleGraph V) (r : V) :
    G.localMeanSubtreeOrder r =
      (G.rootedSubtreeTotalOrder r : ℝ) / (G.rootedSubtreeCount r : ℝ) := rfl

/-- The local mean subtree excess of `G` at `r`, defined as `G.localMeanSubtreeOrder r - 1`. -/
noncomputable def localMeanSubtreeExcess (G : SimpleGraph V) (r : V) : ℝ :=
  G.localMeanSubtreeOrder r - 1

/-- Definitional characterization of `SimpleGraph.localMeanSubtreeExcess`. -/
theorem localMeanSubtreeExcess_def (G : SimpleGraph V) (r : V) :
    G.localMeanSubtreeExcess r = G.localMeanSubtreeOrder r - 1 := rfl

/-- The number of subtrees of `G` containing both `r` and `u`. -/
noncomputable def edgeRootedSubtreeCount (G : SimpleGraph V) (r u : V) : ℕ :=
  Nat.card {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts}

/-- Definitional characterization of `SimpleGraph.edgeRootedSubtreeCount`. -/
theorem edgeRootedSubtreeCount_def (G : SimpleGraph V) (r u : V) :
    G.edgeRootedSubtreeCount r u =
      Nat.card {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} := rfl

/-- The sum of vertex cardinalities over all subtrees of `G` containing both `r` and `u`. -/
noncomputable def edgeRootedSubtreeTotalOrder (G : SimpleGraph V) (r u : V) : ℕ := by
  classical
  exact if h : Finite {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} then
    let _ : Fintype {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts} :=
      Fintype.ofFinite _
    ∑ H : {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts}, Nat.card H.1.verts
  else 0

/-- The mean order of subtrees of `G` containing both `r` and `u`. -/
noncomputable def edgeLocalMeanSubtreeOrder (G : SimpleGraph V) (r u : V) : ℝ :=
  (G.edgeRootedSubtreeTotalOrder r u : ℝ) / (G.edgeRootedSubtreeCount r u : ℝ)

/-- Definitional characterization of `SimpleGraph.edgeLocalMeanSubtreeOrder`. -/
theorem edgeLocalMeanSubtreeOrder_def (G : SimpleGraph V) (r u : V) :
    G.edgeLocalMeanSubtreeOrder r u =
      (G.edgeRootedSubtreeTotalOrder r u : ℝ) / (G.edgeRootedSubtreeCount r u : ℝ) := rfl

private noncomputable def subgraphPredTotalOrder (G : SimpleGraph V)
    (P : G.Subgraph → Prop) : ℕ := by
  classical
  exact if h : Finite {H : G.Subgraph // P H} then
    let _ : Fintype {H : G.Subgraph // P H} := Fintype.ofFinite _
    ∑ H : {H : G.Subgraph // P H}, Nat.card H.1.verts
  else 0

private theorem subgraphPredTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (P : G.Subgraph → Prop)
    [Fintype {H : G.Subgraph // P H}] :
    subgraphPredTotalOrder G P = ∑ H : {H : G.Subgraph // P H}, Nat.card H.1.verts := by
  classical
  dsimp [subgraphPredTotalOrder]; split_ifs with h
  · rw [Subsingleton.elim (Fintype.ofFinite _) ‹_›]
  · exact (h inferInstance).elim

/-- Sum formula for `SimpleGraph.subtreeTotalOrder` on a finite graph. -/
theorem subtreeTotalOrder_eq_sum [Finite V] (G : SimpleGraph V)
    [Fintype {H : G.Subgraph // H.IsSubtree}] :
    G.subtreeTotalOrder = ∑ H : {H : G.Subgraph // H.IsSubtree}, Nat.card H.1.verts :=
  subgraphPredTotalOrder_eq_sum G _

/-- Sum formula for `SimpleGraph.rootedSubtreeTotalOrder` on a finite graph. -/
theorem rootedSubtreeTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (r : V)
    [Fintype {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts}] :
    G.rootedSubtreeTotalOrder r =
      ∑ H : {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts}, Nat.card H.1.verts :=
  subgraphPredTotalOrder_eq_sum G _

/-- Sum formula for `SimpleGraph.edgeRootedSubtreeTotalOrder` on a finite graph. -/
theorem edgeRootedSubtreeTotalOrder_eq_sum [Finite V] (G : SimpleGraph V) (r u : V)
    [Fintype {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts}] :
    G.edgeRootedSubtreeTotalOrder r u =
      ∑ H : {H : G.Subgraph // H.IsSubtree ∧ r ∈ H.verts ∧ u ∈ H.verts}, Nat.card H.1.verts :=
  subgraphPredTotalOrder_eq_sum G _

/-- On any finite simple graph `G`, every vertex `r` belongs to at least one subtree
(the singleton subtree `{r}`). -/
theorem one_le_rootedSubtreeCount [Finite V] (G : SimpleGraph V) (r : V) :
    1 ≤ G.rootedSubtreeCount r :=
  Nat.succ_le_of_lt (Nat.card_pos_iff.mpr
    ⟨⟨G.singletonSubgraph r, Subgraph.isSubtree_singletonSubgraph G r, by simp⟩, inferInstance⟩)

/-- Any nonempty finite simple graph has at least one subtree. -/
theorem one_le_subtreeCount [Finite V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.subtreeCount := by
  obtain ⟨r⟩ := ‹Nonempty V›
  exact Nat.succ_le_of_lt (Nat.card_pos_iff.mpr
    ⟨⟨G.singletonSubgraph r, Subgraph.isSubtree_singletonSubgraph G r⟩, inferInstance⟩)

/-- In a finite tree, `1 ≤ T.rootedSubtreeCount r`. -/
theorem IsTree.one_le_rootedSubtreeCount [Finite V] {T : SimpleGraph V}
    (_hT : T.IsTree) (r : V) : 1 ≤ T.rootedSubtreeCount r :=
  SimpleGraph.one_le_rootedSubtreeCount T r

/-- In a finite tree, `1 ≤ T.subtreeCount`. -/
theorem IsTree.one_le_subtreeCount [Finite V] {T : SimpleGraph V} (hT : T.IsTree) :
    1 ≤ T.subtreeCount :=
  have := hT.connected.nonempty; SimpleGraph.one_le_subtreeCount T

private theorem pred_mean_bounds [Finite V] (G : SimpleGraph V) (P : G.Subgraph → Prop)
    (hne : ∀ H : G.Subgraph, P H → H.verts.Nonempty) (hpos : 1 ≤ Nat.card {H : G.Subgraph // P H}) :
    1 ≤ (subgraphPredTotalOrder G P : ℝ) / (Nat.card {H : G.Subgraph // P H} : ℝ) ∧
    (subgraphPredTotalOrder G P : ℝ) / (Nat.card {H : G.Subgraph // P H} : ℝ) ≤ Nat.card V := by
  let _ : Fintype {H : G.Subgraph // P H} := Fintype.ofFinite _
  let _ : Fintype V := Fintype.ofFinite V
  rw [subgraphPredTotalOrder_eq_sum]
  refine ⟨?_, ?_⟩
  · rw [one_le_div (Nat.cast_pos.mpr hpos), Nat.cast_le, Nat.card_eq_fintype_card,
      ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun H _ ↦
      Nat.succ_le_of_lt (Nat.card_pos_iff.mpr ⟨(hne H.1 H.2).to_subtype, inferInstance⟩)
  · rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]; norm_cast
    rw [Nat.card_eq_fintype_card (α := {H : G.Subgraph // P H}), ← Finset.card_univ, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const (s := Finset.univ) (b := Nat.card V)]
    exact Finset.sum_le_sum fun H _ ↦
      (Nat.card_mono (Set.toFinite (Set.univ : Set V)) (Set.subset_univ H.1.verts)).trans_eq
        (by simp)

/-- For any finite simple graph `G` and vertex `r`, the local mean subtree order at `r` is at
least `1`. -/
theorem one_le_localMeanSubtreeOrder [Finite V] (G : SimpleGraph V) (r : V) :
    1 ≤ G.localMeanSubtreeOrder r :=
  (pred_mean_bounds G _ (fun _ h ↦ ⟨r, h.2⟩) (G.one_le_rootedSubtreeCount r)).1

/-- For any finite simple graph `G` and vertex `r`, `0 ≤ G.localMeanSubtreeExcess r`. -/
theorem zero_le_localMeanSubtreeExcess [Finite V] (G : SimpleGraph V) (r : V) :
    0 ≤ G.localMeanSubtreeExcess r := by
  rw [localMeanSubtreeExcess_def]; linarith [G.one_le_localMeanSubtreeOrder r]

/-- For any finite simple graph `G` and vertex `r`, the local mean subtree order at `r` is at
most `Nat.card V`. -/
theorem localMeanSubtreeOrder_le_card [Finite V] (G : SimpleGraph V) (r : V) :
    G.localMeanSubtreeOrder r ≤ Nat.card V :=
  (pred_mean_bounds G _ (fun _ h ↦ ⟨r, h.2⟩) (G.one_le_rootedSubtreeCount r)).2

@[simp]
theorem localMeanSubtreeExcess_add_one (G : SimpleGraph V) (r : V) :
    G.localMeanSubtreeExcess r + 1 = G.localMeanSubtreeOrder r := by
  rw [localMeanSubtreeExcess_def, sub_add_cancel]

@[simp]
theorem one_add_localMeanSubtreeExcess (G : SimpleGraph V) (r : V) :
    1 + G.localMeanSubtreeExcess r = G.localMeanSubtreeOrder r := by
  rw [localMeanSubtreeExcess_def, add_sub_cancel]

@[simp]
theorem subtreeCount_pos_iff [Finite V] [Nonempty V] (G : SimpleGraph V) :
    0 < G.subtreeCount ↔ True :=
  iff_of_true G.one_le_subtreeCount trivial

@[simp]
theorem rootedSubtreeCount_pos_iff [Finite V] (G : SimpleGraph V) (r : V) :
    0 < G.rootedSubtreeCount r ↔ True :=
  iff_of_true (G.one_le_rootedSubtreeCount r) trivial

/-- For any nonempty finite simple graph `G`, `1 ≤ G.meanSubtreeOrder`. -/
theorem one_le_meanSubtreeOrder [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.meanSubtreeOrder :=
  (pred_mean_bounds G _ (fun _ h ↦ h.nonempty_verts) G.one_le_subtreeCount).1

/-- For any nonempty finite simple graph `G`, `G.meanSubtreeOrder ≤ Nat.card V`. -/
theorem meanSubtreeOrder_le_card [Finite V] [Nonempty V] (G : SimpleGraph V) :
    G.meanSubtreeOrder ≤ Nat.card V :=
  (pred_mean_bounds G _ (fun _ h ↦ h.nonempty_verts) G.one_le_subtreeCount).2

end SubtreeMeanDefs

/-! ### 2. Graph Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def isoSubgraphEquiv (e : G ≃g H) : G.Subgraph ≃ H.Subgraph where
  toFun K :=
    { verts := e '' K.verts, Adj := fun a b ↦ K.Adj (e.symm a) (e.symm b)
      adj_sub := fun hab ↦ by have h := K.adj_sub hab; rw [← e.map_rel_iff] at h; simpa using h
      edge_vert := fun hab ↦ ⟨e.symm _, K.edge_vert hab, e.apply_symm_apply _⟩
      symm := ⟨fun _ _ hab ↦ K.adj_symm hab⟩ }
  invFun K' :=
    { verts := e.symm '' K'.verts, Adj := fun a b ↦ K'.Adj (e a) (e b)
      adj_sub := fun hab ↦ e.map_rel_iff.mp (K'.adj_sub hab)
      edge_vert := fun hab ↦ ⟨e _, K'.edge_vert hab, e.symm_apply_apply _⟩
      symm := ⟨fun _ _ hab ↦ K'.adj_symm hab⟩ }
  left_inv K := by ext x <;> simp
  right_inv K' := by ext y <;> simp

private def isoSubgraphCoeIso (e : G ≃g H) (K : G.Subgraph) :
    K.coe ≃g (isoSubgraphEquiv e K).coe where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.1, by obtain ⟨x, hx, hxy⟩ := y.2; rw [← hxy]; simpa using hx⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp }
  map_rel_iff' := fun {a b} ↦ by
    change K.Adj (e.symm (e a.1)) (e.symm (e b.1)) ↔ K.Adj a.1 b.1; simp

private theorem isoSubgraphEquiv_isSubtree_iff (e : G ≃g H) (K : G.Subgraph) :
    (isoSubgraphEquiv e K).IsSubtree ↔ K.IsSubtree :=
  (isoSubgraphCoeIso e K).isTree_iff.symm

private theorem subgraphPredTotalOrder_iso_eq (e : G ≃g H)
    {P : G.Subgraph → Prop} {Q : H.Subgraph → Prop}
    (hPQ : ∀ K : G.Subgraph, Q (isoSubgraphEquiv e K) ↔ P K) :
    subgraphPredTotalOrder G P = subgraphPredTotalOrder H Q := by
  let eSub : {K : G.Subgraph // P K} ≃ {K' : H.Subgraph // Q K'} :=
    Equiv.subtypeEquiv (isoSubgraphEquiv e) fun K ↦ (hPQ K).symm
  classical
  dsimp [subgraphPredTotalOrder]; split_ifs with hG hH hH
  · let _ : Fintype {K : G.Subgraph // P K} := Fintype.ofFinite _
    let _ : Fintype {K' : H.Subgraph // Q K'} := Fintype.ofFinite _
    exact Fintype.sum_equiv eSub _ _ fun K ↦
      (Nat.card_image_of_injective e.injective K.1.verts).symm
  · exact (hH (Finite.of_equiv _ eSub)).elim
  · exact (hG (Finite.of_equiv _ eSub.symm)).elim
  · rfl

/-- Graph isomorphisms preserve the total number of subtrees. -/
theorem Iso.subtreeCount_eq (e : G ≃g H) : G.subtreeCount = H.subtreeCount :=
  Nat.card_congr (Equiv.subtypeEquiv (isoSubgraphEquiv e)
    fun K ↦ (isoSubgraphEquiv_isSubtree_iff e K).symm)

/-- Graph isomorphisms preserve the sum of vertex cardinalities over all subtrees. -/
theorem Iso.subtreeTotalOrder_eq (e : G ≃g H) : G.subtreeTotalOrder = H.subtreeTotalOrder :=
  subgraphPredTotalOrder_iso_eq e (isoSubgraphEquiv_isSubtree_iff e)

/-- Graph isomorphisms preserve the global mean subtree order. -/
theorem Iso.meanSubtreeOrder_eq (e : G ≃g H) : G.meanSubtreeOrder = H.meanSubtreeOrder := by
  rw [meanSubtreeOrder_def, meanSubtreeOrder_def, e.subtreeTotalOrder_eq, e.subtreeCount_eq]

/-- Graph isomorphisms preserve the number of subtrees containing a root vertex `r`. -/
theorem Iso.rootedSubtreeCount_eq (e : G ≃g H) (r : V) :
    G.rootedSubtreeCount r = H.rootedSubtreeCount (e r) :=
  Nat.card_congr (Equiv.subtypeEquiv (isoSubgraphEquiv e) fun K ↦
    (and_congr (isoSubgraphEquiv_isSubtree_iff e K) e.injective.mem_set_image).symm)

/-- Graph isomorphisms preserve the sum of vertex cardinalities of subtrees containing `r`. -/
theorem Iso.rootedSubtreeTotalOrder_eq (e : G ≃g H) (r : V) :
    G.rootedSubtreeTotalOrder r = H.rootedSubtreeTotalOrder (e r) :=
  subgraphPredTotalOrder_iso_eq e fun K ↦
    and_congr (isoSubgraphEquiv_isSubtree_iff e K) e.injective.mem_set_image

/-- Graph isomorphisms preserve the local mean subtree order at `r`. -/
theorem Iso.localMeanSubtreeOrder_eq (e : G ≃g H) (r : V) :
    G.localMeanSubtreeOrder r = H.localMeanSubtreeOrder (e r) := by
  rw [localMeanSubtreeOrder_def, localMeanSubtreeOrder_def,
    e.rootedSubtreeTotalOrder_eq r, e.rootedSubtreeCount_eq r]

/-- Graph isomorphisms preserve the local mean subtree excess at `r`. -/
theorem Iso.localMeanSubtreeExcess_eq (e : G ≃g H) (r : V) :
    G.localMeanSubtreeExcess r = H.localMeanSubtreeExcess (e r) := by
  rw [localMeanSubtreeExcess_def, localMeanSubtreeExcess_def, e.localMeanSubtreeOrder_eq r]

end IsoInvariance

end SimpleGraph
