module

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Set.Card

/-!
# Unit Decomposition of Claw-Free Cubic Graphs

Develops the canonical decomposition of connected claw-free $3$-regular graphs $G \not\cong K_4$
into vertex-disjoint triangle units and diamond units, via the connected components of the
triangle-edge subgraph `SimpleGraph.triangleEdgeSubgraph`, together with general finite-graph
connectivity lemmas (`SimpleGraph.exists_nonCutVertex_maxDist_of_connected`,
`SimpleGraph.exists_nonCutVertex_of_connected`,
`SimpleGraph.exists_connectedPrefixOrder_of_connected`).

## Main declarations

- **Triangle-edge subgraph & units**: `SimpleGraph.triangleEdgeSubgraph`,
  `SimpleGraph.IsTriangleUnit`, `SimpleGraph.IsDiamondUnit`, `SimpleGraph.IsClawFreePortal`,
  `SimpleGraph.triangleUnitGraph` (with `_def` and `_adj`/`_iff` APIs).
- **Finite connected graph lemmas**: `SimpleGraph.exists_nonCutVertex_maxDist_of_connected`,
  `SimpleGraph.exists_nonCutVertex_of_connected`,
  `SimpleGraph.exists_connectedPrefixOrder_of_connected`.
- **Unit partition (`G` connected, claw-free, cubic, `G ≇ K₄`)**:
  `SimpleGraph.connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit`,
  `SimpleGraph.not_isTriangleUnit_and_isDiamondUnit`,
  `SimpleGraph.triangleUnit_portals_spec`, `SimpleGraph.diamondUnit_portals_spec`,
  `SimpleGraph.existsUnique_externalNeighbor_of_isClawFreePortal`,
  `SimpleGraph.externalNeighbor_isClawFreePortal`,
  `SimpleGraph.card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits`,
  `SimpleGraph.even_card_triangleUnits`, `SimpleGraph.connected_triangleUnitGraph`.
-/

public section

namespace SimpleGraph

/-! ### 1. Triangle-Edge Subgraph and Unit Predicates -/

section Definitions

variable {V : Type*}

/-- The spanning subgraph of `G` consisting of all edges that lie in at least one triangle of `G`.
-/
def triangleEdgeSubgraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj v w
  symm := ⟨fun _ _ ⟨huv, w, huw, hvw⟩ ↦ ⟨huv.symm, w, hvw, huw⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ G.loopless.irrefl _ h⟩

/-- Definitional expansion of `G.triangleEdgeSubgraph.Adj`. -/
theorem triangleEdgeSubgraph_def (G : SimpleGraph V) :
    G.triangleEdgeSubgraph.Adj = fun u v ↦ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj v w := by rfl

/-- Adjacency characterization in `G.triangleEdgeSubgraph`. -/
@[simp]
theorem triangleEdgeSubgraph_adj {G : SimpleGraph V} {u v : V} :
    G.triangleEdgeSubgraph.Adj u v ↔ G.Adj u v ∧ ∃ w, G.Adj u w ∧ G.Adj v w := by rfl

/-- Decidable adjacency instance for `G.triangleEdgeSubgraph` on a finite graph. -/
instance instDecidableRelTriangleEdgeSubgraphAdj [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] : DecidableRel G.triangleEdgeSubgraph.Adj :=
  fun _ _ ↦ decidable_of_iff' _ triangleEdgeSubgraph_adj

/-- A vertex subset `S` is a **triangle unit** of `G` if it consists of three pairwise adjacent
vertices. -/
def IsTriangleUnit (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} ∧
    G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

/-- Definitional expansion of `SimpleGraph.IsTriangleUnit`. -/
theorem isTriangleUnit_def (G : SimpleGraph V) (S : Set V) :
    G.IsTriangleUnit S =
      (∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by rfl

/-- Characterization of `SimpleGraph.IsTriangleUnit`. -/
theorem isTriangleUnit_iff {G : SimpleGraph V} {S : Set V} :
    G.IsTriangleUnit S ↔
      ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} ∧
        G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by rfl

/-- A vertex subset `S` is a **diamond unit** of `G` if it consists of four vertices forming an
induced diamond ($K_4 - e$) with nonadjacent portal pair `(p, q)`. -/
def IsDiamondUnit (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ p q a b : V, p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧
    S = {p, q, a, b} ∧ ¬ G.Adj p q ∧
    G.Adj p a ∧ G.Adj p b ∧ G.Adj q a ∧ G.Adj q b ∧ G.Adj a b

/-- Definitional expansion of `SimpleGraph.IsDiamondUnit`. -/
theorem isDiamondUnit_def (G : SimpleGraph V) (S : Set V) :
    G.IsDiamondUnit S =
      (∃ p q a b : V, p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧
        S = {p, q, a, b} ∧ ¬ G.Adj p q ∧
        G.Adj p a ∧ G.Adj p b ∧ G.Adj q a ∧ G.Adj q b ∧ G.Adj a b) := by rfl

/-- Characterization of `SimpleGraph.IsDiamondUnit`. -/
theorem isDiamondUnit_iff {G : SimpleGraph V} {S : Set V} :
    G.IsDiamondUnit S ↔
      ∃ p q a b : V, p ≠ q ∧ p ≠ a ∧ p ≠ b ∧ q ≠ a ∧ q ≠ b ∧ a ≠ b ∧
        S = {p, q, a, b} ∧ ¬ G.Adj p q ∧
        G.Adj p a ∧ G.Adj p b ∧ G.Adj q a ∧ G.Adj q b ∧ G.Adj a b := by rfl

/-- A vertex `x` is a **portal** of its unit if it has a neighbor in `G` outside its connected
component in `G.triangleEdgeSubgraph`. -/
def IsClawFreePortal (G : SimpleGraph V) (x : V) : Prop :=
  ∃ y, y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp ∧ G.Adj x y

/-- Definitional expansion of `SimpleGraph.IsClawFreePortal`. -/
theorem isClawFreePortal_def (G : SimpleGraph V) (x : V) :
    G.IsClawFreePortal x =
      (∃ y, y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp ∧ G.Adj x y) := by rfl

/-- Characterization of `SimpleGraph.IsClawFreePortal`. -/
theorem isClawFreePortal_iff {G : SimpleGraph V} {x : V} :
    G.IsClawFreePortal x ↔
      ∃ y, y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp ∧ G.Adj x y := by rfl

/-- The quotient graph of units of `G`, whose vertices are connected components of
`G.triangleEdgeSubgraph` and whose edges join distinct components linked by an edge of `G`. -/
def triangleUnitGraph (G : SimpleGraph V) :
    SimpleGraph G.triangleEdgeSubgraph.ConnectedComponent where
  Adj C₁ C₂ := C₁ ≠ C₂ ∧ ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, G.Adj u v
  symm := ⟨fun _ _ ⟨hne, u, hu, v, hv, hadj⟩ ↦ ⟨hne.symm, v, hv, u, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `G.triangleUnitGraph.Adj`. -/
theorem triangleUnitGraph_def (G : SimpleGraph V) :
    G.triangleUnitGraph.Adj = fun C₁ C₂ ↦
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, G.Adj u v := by rfl

/-- Adjacency characterization in `G.triangleUnitGraph`. -/
@[simp]
theorem triangleUnitGraph_adj {G : SimpleGraph V}
    {C₁ C₂ : G.triangleEdgeSubgraph.ConnectedComponent} :
    G.triangleUnitGraph.Adj C₁ C₂ ↔
      C₁ ≠ C₂ ∧ ∃ u ∈ C₁.supp, ∃ v ∈ C₂.supp, G.Adj u v := by rfl

end Definitions

/-! ### 2. General Finite Connected Graph Lemmas -/

section GeneralConnected

private lemma walk_lift_induce {U : Type*} {K : SimpleGraph U} {S : Set U}
    {u v : U} (p : K.Walk u v) (hp : ∀ w ∈ p.support, w ∈ S) :
    (K.induce S).Reachable ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩ := by
  induction p with
  | nil => exact Reachable.rfl
  | @cons a b c hab p' ih =>
    have ha : a ∈ S := hp a (Walk.start_mem_support _)
    have hp' : ∀ w ∈ p'.support, w ∈ S := fun w hw ↦ hp w (by simp [hw])
    have hadj : (K.induce S).Adj ⟨a, ha⟩ ⟨b, hp' b p'.start_mem_support⟩ := hab
    exact hadj.reachable.trans (ih hp')

/-- Every finite connected graph on at least two vertices has, for any prescribed root `r`, a
non-cut vertex `v ≠ r` attaining the maximum distance from `r`. -/
theorem exists_nonCutVertex_maxDist_of_connected {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : K.Connected) (hcard : 2 ≤ Fintype.card U) (r : U) :
    ∃ v : U, v ≠ r ∧ (∀ u : U, K.dist r u ≤ K.dist r v) ∧
      (K.induce {u : U | u ≠ v}).Connected := by
  classical
  obtain ⟨v, _, hvmax⟩ :=
    Finset.exists_max_image Finset.univ (fun u ↦ K.dist r u) ⟨r, Finset.mem_univ r⟩
  have hrv : r ≠ v := by
    intro heq
    subst heq
    have hne : ∃ w : U, w ≠ r := by
      by_contra hall
      push Not at hall
      have hsub : Subsingleton U := ⟨fun a b ↦ (hall a).trans (hall b).symm⟩
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
    obtain ⟨w, hwr⟩ := hne
    have hle : K.dist r w ≤ K.dist r r := hvmax w (Finset.mem_univ w)
    rw [K.dist_self] at hle
    have hzero : K.dist r w = 0 := Nat.eq_zero_of_le_zero hle
    have heq' := (K.dist_eq_zero_iff_eq_or_not_reachable).mp hzero
    exact hwr (heq'.resolve_right (not_not.mpr (hK r w))).symm
  refine ⟨v, hrv.symm, fun u ↦ hvmax u (Finset.mem_univ u),
    { preconnected := ?_, nonempty := ⟨⟨r, hrv⟩⟩ }⟩
  have hreach : ∀ u : {u : U | u ≠ v}, (K.induce {u : U | u ≠ v}).Reachable ⟨r, hrv⟩ u := by
    rintro ⟨u, huv⟩
    obtain ⟨p, hplen⟩ := (hK r u).exists_walk_length_eq_dist
    have hp : ∀ w ∈ p.support, w ≠ v := by
      intro w hw hweq
      rw [hweq] at hw
      have hsplit := congrArg Walk.length (p.take_spec hw)
      rw [Walk.length_append, hplen] at hsplit
      have htake : K.dist r v ≤ (p.takeUntil v hw).length := K.dist_le (p.takeUntil v hw)
      have hdrop : 1 ≤ (p.dropUntil v hw).length := by
        cases hq : p.dropUntil v hw with
        | nil => exact absurd rfl huv
        | cons _ _ => simp
      have hmax : K.dist r u ≤ K.dist r v := hvmax u (Finset.mem_univ u)
      omega
    exact walk_lift_induce p hp
  intro a b
  exact (hreach a).symm.trans (hreach b)

/-- Every finite connected graph on at least two vertices has a non-cut vertex, i.e., a vertex
whose removal leaves a connected induced subgraph. -/
theorem exists_nonCutVertex_of_connected {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : K.Connected) (hcard : 2 ≤ Fintype.card U) :
    ∃ v : U, (K.induce {u : U | u ≠ v}).Connected := by
  obtain ⟨r⟩ := hK.nonempty
  obtain ⟨v, _, _, hv⟩ := exists_nonCutVertex_maxDist_of_connected hK hcard r
  exact ⟨v, hv⟩

/-- Every finite connected graph admits an enumeration starting at any prescribed root `r` such
that every subsequent vertex is adjacent to some earlier vertex. -/
theorem exists_connectedPrefixOrder_of_connected {U : Type*} [Fintype U] {K : SimpleGraph U}
    (hK : K.Connected) (r : U) :
    ∃ e : Fin (Fintype.card U) ≃ U,
      e ⟨0, Fintype.card_pos_iff.mpr hK.nonempty⟩ = r ∧
      ∀ i : Fin (Fintype.card U), 0 < i.val →
        ∃ j : Fin (Fintype.card U), j.val < i.val ∧ K.Adj (e j) (e i) := by
  classical
  let e₀ : Fin (Fintype.card U) ≃ U := (Fintype.equivFin U).symm
  let π : Equiv.Perm (Fin (Fintype.card U)) := Tuple.sort (fun i ↦ K.dist r (e₀ i))
  let e : Fin (Fintype.card U) ≃ U := π.trans e₀
  have hmono : Monotone (fun i ↦ K.dist r (e i)) := Tuple.monotone_sort (fun i ↦ K.dist r (e₀ i))
  have hpos : 0 < Fintype.card U := Fintype.card_pos_iff.mpr hK.nonempty
  have : NeZero (Fintype.card U) := ⟨hpos.ne'⟩
  have he0 : e ⟨0, hpos⟩ = r := by
    have hle : K.dist r (e ⟨0, hpos⟩) ≤ K.dist r (e (e.symm r)) := hmono (Fin.zero_le _)
    rw [Equiv.apply_symm_apply, K.dist_self] at hle
    have hzero : K.dist r (e ⟨0, hpos⟩) = 0 := Nat.eq_zero_of_le_zero hle
    exact ((K.dist_eq_zero_iff_eq_or_not_reachable.mp hzero).resolve_right
      (not_not.mpr (hK r _))).symm
  refine ⟨e, he0, fun i hi ↦ ?_⟩
  have hne : e i ≠ r := by
    rw [← he0]
    exact e.injective.ne (Fin.ne_of_gt hi)
  obtain ⟨p, hplen⟩ := (hK (e i) r).exists_walk_length_eq_dist
  generalize hu : e i = u at p hplen hne
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ w _ hadj p' =>
    have hdw : K.dist r w < K.dist r (e i) := by
      have h1 : K.dist r w ≤ p'.reverse.length := K.dist_le p'.reverse
      have h2 : K.dist r u = K.dist u r := K.dist_comm
      rw [Walk.length_reverse] at h1
      rw [hu, h2, ← hplen, Walk.length_cons]
      omega
    refine ⟨e.symm w, ?_, ?_⟩
    · by_contra hge
      push Not at hge
      have hle : K.dist r (e i) ≤ K.dist r (e (e.symm w)) := hmono hge
      rw [Equiv.apply_symm_apply] at hle
      omega
    · rw [Equiv.apply_symm_apply]
      exact hadj.symm

end GeneralConnected

/-! ### 3. Unit Partition of Connected Claw-Free Cubic Graphs `G ≇ K₄` -/

section UnitPartition

private lemma ncard_three_set {V : Type*} {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Set V).ncard = 3 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac]),
    Set.ncard_insert_of_notMem (by simp [hbc]), Set.ncard_singleton]

private lemma ncard_four_set {V : Type*} {p q a b : V}
    (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b)
    (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b) :
    ({p, q, a, b} : Set V).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hpq, hpa, hpb]),
    ncard_three_set hqa hqb hab]

private lemma neighborSet_eq_triple_of_reg3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {v a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) :
    G.neighborSet v = {a, b, c} := by
  have hsub : ({a, b, c} : Set V) ⊆ G.neighborSet v := by
    intro x hx
    rcases hx with rfl | rfl | rfl <;> assumption
  exact (Set.eq_of_subset_of_ncard_le hsub
    (by rw [G.ncard_neighborSet v, hreg v, ncard_three_set hab hac hbc])
    (Set.toFinite _)).symm

private lemma existsUnique_third_neighbor_of_reg3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3) {v a b : V}
    (hab : a ≠ b) (hva : G.Adj v a) (hvb : G.Adj v b) :
    ∃! c, c ≠ a ∧ c ≠ b ∧ G.Adj v c := by
  classical
  let s : Finset V := G.neighborFinset v \ {a, b}
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (G.mem_neighborFinset v _).mpr ‹_›
  have hcard : s.card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, G.card_neighborFinset_eq_degree, hreg v,
      Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ x, x ∈ s ↔ x = c := fun x ↦ by rw [hc, Finset.mem_singleton]
  refine ⟨c, ?_, fun y hy ↦ ?_⟩
  · have hcs : c ∈ s := (hmem c).mpr rfl
    simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      G.mem_neighborFinset, not_or] at hcs
    exact ⟨hcs.2.1, hcs.2.2, hcs.1⟩
  · refine (hmem y).mp ?_
    simp only [s, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
      G.mem_neighborFinset, not_or]
    exact ⟨hy.2.2, hy.1, hy.2.1⟩

private lemma exists_triangle_at_of_clawFree_reg3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3) (v : V) :
    ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b := by
  have hnot := (isClawFree_iff G).mp hcf v (G.neighborFinset v)
    (by simp [SimpleGraph.coe_neighborFinset])
  rw [isNIndepSet_iff] at hnot
  have hcard : (G.neighborFinset v).card = 3 := by
    rw [G.card_neighborFinset_eq_degree, hreg v]
  have hnotind : ¬ G.IsIndepSet (G.neighborFinset v : Set V) := fun hind ↦ hnot ⟨hind, hcard⟩
  rw [SimpleGraph.IsIndepSet, Set.Pairwise] at hnotind
  push Not at hnotind
  obtain ⟨a, ha, b, hb, _, hab⟩ := hnotind
  exact ⟨a, b, (G.mem_neighborFinset v a).mp ha, (G.mem_neighborFinset v b).mp hb, hab⟩

private lemma walk_stays_in_closed_set {V : Type*} {H : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) {u v : V} (p : H.Walk u v) (hu : u ∈ S) :
    v ∈ S := by
  induction p with
  | nil => exact hu
  | cons hadj _ ih => exact ih (hclosed _ hu _ hadj)

private lemma supp_connectedComponentMk_eq_of_closed {V : Type*} {H : SimpleGraph V} {S : Set V}
    {v₀ : V} (hv₀ : v₀ ∈ S)
    (hreach : ∀ u ∈ S, H.Reachable v₀ u)
    (hclosed : ∀ u ∈ S, ∀ w, H.Adj u w → w ∈ S) :
    (H.connectedComponentMk v₀).supp = S := by
  ext x
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  exact ⟨fun ⟨p⟩ ↦ walk_stays_in_closed_set hclosed p.reverse hv₀, fun hx ↦ (hreach x hx).symm⟩

private lemma triangle_plus_common_neighbor_isDiamondUnit {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {x y z d : V} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (hd : d ∉ ({x, y, z} : Set V)) (hyd : G.Adj y d) (hzd : G.Adj z d) :
    G.IsDiamondUnit (G.triangleEdgeSubgraph.connectedComponentMk x).supp := by
  classical
  have hne_xy : x ≠ y := hxy.ne
  have hne_xz : x ≠ z := hxz.ne
  have hne_yz : y ≠ z := hyz.ne
  have hne_dx : d ≠ x := fun h ↦ hd (by simp [h])
  have hne_dy : d ≠ y := fun h ↦ hd (by simp [h])
  have hne_dz : d ≠ z := fun h ↦ hd (by simp [h])
  have hNy : G.neighborSet y = {x, z, d} :=
    neighborSet_eq_triple_of_reg3 hreg hne_xz hne_dx.symm hne_dz.symm hxy.symm hyz hyd
  have hNz : G.neighborSet z = {x, y, d} :=
    neighborSet_eq_triple_of_reg3 hreg hne_xy hne_dx.symm hne_dy.symm hxz.symm hyz.symm hzd
  have hnxd : ¬ G.Adj x d := by
    intro hxd
    have hNx : G.neighborSet x = {y, z, d} :=
      neighborSet_eq_triple_of_reg3 hreg hne_yz hne_dy.symm hne_dz.symm hxy hxz hxd
    have hNd : G.neighborSet d = {x, y, z} :=
      neighborSet_eq_triple_of_reg3 hreg hne_xy hne_xz hne_yz hxd.symm hyd.symm hzd.symm
    have hclosed : ∀ u ∈ ({x, y, z, d} : Set V), ∀ w, G.Adj u w → w ∈ ({x, y, z, d} : Set V) := by
      intro u hu w huw
      rcases hu with hu | hu | hu | hu <;> rw [hu] at huw
      · have hw : w ∈ G.neighborSet x := huw; rw [hNx] at hw; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw ⊢; tauto
      · have hw : w ∈ G.neighborSet y := huw; rw [hNy] at hw; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw ⊢; tauto
      · have hw : w ∈ G.neighborSet z := huw; rw [hNz] at hw; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw ⊢; tauto
      · have hw : w ∈ G.neighborSet d := huw; rw [hNd] at hw; simp only [Set.mem_insert_iff,
          Set.mem_singleton_iff] at hw ⊢; tauto
    have hall : ∀ v : V, v ∈ ({x, y, z, d} : Set V) := fun v ↦
      let ⟨p⟩ := hconn x v; walk_stays_in_closed_set hclosed p (by simp)
    let f : Fin 4 → V
      | 0 => x | 1 => y | 2 => z | 3 => d
    have hbij : Function.Bijective f := by
      refine ⟨fun i j hij ↦ ?_, fun v ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp only [f] at hij ⊢ <;>
          first | exact absurd hij hne_xy | exact absurd hij hne_xz |
            exact absurd hij hne_yz | exact absurd hij hne_dx | exact absurd hij hne_dy |
            exact absurd hij hne_dz | exact absurd hij.symm hne_xy |
            exact absurd hij.symm hne_xz | exact absurd hij.symm hne_yz |
            exact absurd hij.symm hne_dx | exact absurd hij.symm hne_dy |
            exact absurd hij.symm hne_dz
      · rcases hall v with rfl | rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    let e : completeGraph (Fin 4) ≃g G :=
      { toEquiv := Equiv.ofBijective f hbij
        map_rel_iff' := by
          intro i j
          simp only [Equiv.ofBijective_apply, top_adj]
          fin_cases i <;> fin_cases j <;> simp [f, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm,
            hxd, hxd.symm, hyd, hyd.symm, hzd, hzd.symm] }
    exact hneK4.false e.symm
  have hsupp : (G.triangleEdgeSubgraph.connectedComponentMk x).supp = {x, d, y, z} := by
    refine supp_connectedComponentMk_eq_of_closed (by simp) ?_ ?_
    · intro u hu
      have hxyT : G.triangleEdgeSubgraph.Adj x y := ⟨hxy, z, hxz, hyz⟩
      have hxzT : G.triangleEdgeSubgraph.Adj x z := ⟨hxz, y, hxy, hyz.symm⟩
      have hydT : G.triangleEdgeSubgraph.Adj y d := ⟨hyd, z, hyz, hzd.symm⟩
      rcases hu with hu | hu | hu | hu
      · rw [hu]
      · rw [hu]; exact hxyT.reachable.trans hydT.reachable
      · rw [hu]; exact hxyT.reachable
      · rw [hu]; exact hxzT.reachable
    · intro u hu w ⟨huw, t, hut, hwt⟩
      by_contra hw
      have hwy : w ≠ y := fun h ↦ hw (by simp [h])
      have hwz : w ≠ z := fun h ↦ hw (by simp [h])
      rcases hu with hu | hu | hu | hu <;> rw [hu] at huw hut
      · have hNx : G.neighborSet x = {y, z, w} :=
          neighborSet_eq_triple_of_reg3 hreg hne_yz hwy.symm hwz.symm hxy hxz huw
        have ht : t ∈ G.neighborSet x := hut
        rw [hNx] at ht
        rcases ht with ht | ht | ht <;> rw [ht] at hwt
        · have hw' : w ∈ G.neighborSet y := hwt.symm; rw [hNy] at hw'; simp_all
        · have hw' : w ∈ G.neighborSet z := hwt.symm; rw [hNz] at hw'; simp_all
        · exact G.loopless.irrefl w hwt
      · have hNd : G.neighborSet d = {y, z, w} :=
          neighborSet_eq_triple_of_reg3 hreg hne_yz hwy.symm hwz.symm hyd.symm hzd.symm huw
        have ht : t ∈ G.neighborSet d := hut
        rw [hNd] at ht
        rcases ht with ht | ht | ht <;> rw [ht] at hwt
        · have hw' : w ∈ G.neighborSet y := hwt.symm; rw [hNy] at hw'; simp_all
        · have hw' : w ∈ G.neighborSet z := hwt.symm; rw [hNz] at hw'; simp_all
        · exact G.loopless.irrefl w hwt
      · have hw' : w ∈ G.neighborSet y := huw; rw [hNy] at hw'; simp_all
      · have hw' : w ∈ G.neighborSet z := huw; rw [hNz] at hw'; simp_all
  exact ⟨x, d, y, z, hne_dx.symm, hne_xy, hne_xz, hne_dy, hne_dz, hne_yz, hsupp, hnxd,
    hxy, hxz, hyd.symm, hzd.symm, hyz⟩

/-- In a connected claw-free $3$-regular graph not isomorphic to $K_4$, every connected component
of `G.triangleEdgeSubgraph` is either a triangle unit or a diamond unit. -/
theorem connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    (C : G.triangleEdgeSubgraph.ConnectedComponent) :
    G.IsTriangleUnit C.supp ∨ G.IsDiamondUnit C.supp := by
  classical
  obtain ⟨a, ha⟩ := C.nonempty_supp
  rw [ConnectedComponent.mem_supp_iff] at ha
  subst ha
  obtain ⟨b, c, hab, hac, hbc⟩ := exists_triangle_at_of_clawFree_reg3 hcf hreg a
  by_cases hcommon : ∃ d ∉ ({a, b, c} : Set V),
      (G.Adj a d ∧ G.Adj b d) ∨ (G.Adj a d ∧ G.Adj c d) ∨ (G.Adj b d ∧ G.Adj c d)
  · right
    obtain ⟨d, hd, hcase⟩ := hcommon
    rcases hcase with ⟨had, hbd⟩ | ⟨had, hcd⟩ | ⟨hbd, hcd⟩
    · have heq : G.triangleEdgeSubgraph.connectedComponentMk a =
          G.triangleEdgeSubgraph.connectedComponentMk c :=
        ConnectedComponent.eq.mpr ⟨Walk.cons ⟨hac, b, hab, hbc.symm⟩ Walk.nil⟩
      rw [heq]
      exact triangle_plus_common_neighbor_isDiamondUnit hconn hreg hneK4 hac.symm hbc.symm hab
        (by intro h; apply hd; simp_all) had hbd
    · have heq : G.triangleEdgeSubgraph.connectedComponentMk a =
          G.triangleEdgeSubgraph.connectedComponentMk b :=
        ConnectedComponent.eq.mpr ⟨Walk.cons ⟨hab, c, hac, hbc⟩ Walk.nil⟩
      rw [heq]
      exact triangle_plus_common_neighbor_isDiamondUnit hconn hreg hneK4 hab.symm hbc hac
        (by intro h; apply hd; simp_all) had hcd
    · exact triangle_plus_common_neighbor_isDiamondUnit hconn hreg hneK4 hab hac hbc hd hbd hcd
  · left
    push Not at hcommon
    have hsupp : (G.triangleEdgeSubgraph.connectedComponentMk a).supp = {a, b, c} := by
      refine supp_connectedComponentMk_eq_of_closed (by simp) ?_ ?_
      · intro u hu
        have habT : G.triangleEdgeSubgraph.Adj a b := ⟨hab, c, hac, hbc⟩
        have hacT : G.triangleEdgeSubgraph.Adj a c := ⟨hac, b, hab, hbc.symm⟩
        rcases hu with hu | hu | hu
        · rw [hu]
        · rw [hu]; exact habT.reachable
        · rw [hu]; exact hacT.reachable
      · intro u hu w ⟨huw, t, hut, hwt⟩
        by_contra hw
        have hwa : w ≠ a := fun h ↦ hw (by simp [h])
        have hwb : w ≠ b := fun h ↦ hw (by simp [h])
        have hwc : w ≠ c := fun h ↦ hw (by simp [h])
        rcases hu with hu | hu | hu <;> rw [hu] at huw hut
        · have hNa := neighborSet_eq_triple_of_reg3 hreg hbc.ne hwb.symm hwc.symm hab hac huw
          have ht : t ∈ G.neighborSet a := hut
          rw [hNa] at ht
          rcases ht with ht | ht | ht <;> rw [ht] at hwt
          · exact (hcommon w hw).1 huw hwt.symm
          · exact (hcommon w hw).2.1 huw hwt.symm
          · exact G.loopless.irrefl w hwt
        · have hNb := neighborSet_eq_triple_of_reg3 hreg hac.ne hwa.symm hwc.symm hab.symm hbc huw
          have ht : t ∈ G.neighborSet b := hut
          rw [hNb] at ht
          rcases ht with ht | ht | ht <;> rw [ht] at hwt
          · exact (hcommon w hw).1 hwt.symm huw
          · exact (hcommon w hw).2.2 huw hwt.symm
          · exact G.loopless.irrefl w hwt
        · have hNc :=
            neighborSet_eq_triple_of_reg3 hreg hab.ne hwa.symm hwb.symm hac.symm hbc.symm huw
          have ht : t ∈ G.neighborSet c := hut
          rw [hNc] at ht
          rcases ht with ht | ht | ht <;> rw [ht] at hwt
          · exact (hcommon w hw).2.1 hwt.symm huw
          · exact (hcommon w hw).2.2 hwt.symm huw
          · exact G.loopless.irrefl w hwt
    exact ⟨a, b, c, hab.ne, hac.ne, hbc.ne, hsupp, hab, hac, hbc⟩

/-- No vertex subset can be both a triangle unit and a diamond unit (cardinalities $3 \ne 4$). -/
theorem not_isTriangleUnit_and_isDiamondUnit {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ¬ (G.IsTriangleUnit S ∧ G.IsDiamondUnit S) := by
  rintro ⟨⟨a, b, c, hab, hac, hbc, hS3, _⟩, ⟨p, q, u, v, hpq, hpu, hpv, hqu, hqv, huv, hS4, _⟩⟩
  have h3 : S.ncard = 3 := hS3 ▸ ncard_three_set hab hac hbc
  have h4 : S.ncard = 4 := hS4 ▸ ncard_four_set hpq hpu hpv hqu hqv huv
  omega

/-- Every vertex of a triangle unit in a $3$-regular graph has a unique external neighbor, its
open neighborhood consists of the other two vertices of the triangle together with that external
neighbor, and no external vertex is adjacent to two distinct vertices of the triangle. -/
theorem triangleUnit_portals_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    {C : G.triangleEdgeSubgraph.ConnectedComponent} (hT : G.IsTriangleUnit C.supp) :
    (∀ x ∈ C.supp, ∃! y, y ∉ C.supp ∧ G.Adj x y) ∧
    (∀ x ∈ C.supp, ∀ y, y ∉ C.supp → G.Adj x y →
      G.neighborSet x = (C.supp \ {x}) ∪ {y}) ∧
    (∀ x₁ ∈ C.supp, ∀ x₂ ∈ C.supp, ∀ y,
      y ∉ C.supp → G.Adj x₁ y → G.Adj x₂ y → x₁ = x₂) := by
  obtain ⟨a, b, c, hab, hac, hbc, hC, hab', hac', hbc'⟩ := hT
  have hother : ∀ x ∈ C.supp, ∃ u v, u ≠ v ∧ G.Adj x u ∧ G.Adj x v ∧
      C.supp \ {x} = {u, v} ∧ ∀ y, y ∉ C.supp ↔ y ≠ x ∧ y ≠ u ∧ y ≠ v := by
    intro x hx
    rw [hC] at hx ⊢
    rcases hx with rfl | rfl | rfl
    · refine ⟨b, c, hbc, hab', hac', ?_, fun y ↦ by simp⟩
      ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl | rfl, hzx⟩
        · exact absurd rfl hzx
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), hab.symm⟩
        · exact ⟨Or.inr (Or.inr rfl), hac.symm⟩
    · refine ⟨a, c, hac, hab'.symm, hbc', ?_, fun y ↦ ?_⟩
      · ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzx⟩
          · exact Or.inl rfl
          · exact absurd rfl hzx
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hab⟩
          · exact ⟨Or.inr (Or.inr rfl), hbc.symm⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
    · refine ⟨a, b, hab, hac'.symm, hbc'.symm, ?_, fun y ↦ ?_⟩
      · ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨rfl | rfl | rfl, hzx⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd rfl hzx
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, hac⟩
          · exact ⟨Or.inr (Or.inl rfl), hbc⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; tauto
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, v, huv, hxu, hxv, _, hmem⟩ := hother x hx
    obtain ⟨y, ⟨hyu, hyv, hxy⟩, huniq⟩ := existsUnique_third_neighbor_of_reg3 hreg huv hxu hxv
    refine ⟨y, ⟨(hmem y).mpr ⟨hxy.ne.symm, hyu, hyv⟩, hxy⟩, fun y' ⟨hy', hxy'⟩ ↦ ?_⟩
    have hne := (hmem y').mp hy'
    exact huniq y' ⟨hne.2.1, hne.2.2, hxy'⟩
  · intro x hx y hy hxy
    obtain ⟨u, v, huv, hxu, hxv, hdiff, hmem⟩ := hother x hx
    have hne := (hmem y).mp hy
    rw [hdiff, neighborSet_eq_triple_of_reg3 hreg huv hne.2.1.symm hne.2.2.symm hxu hxv hxy]
    ext z; simp; tauto
  · intro x₁ hx₁ x₂ hx₂ y hy hx₁y hx₂y
    by_contra hne
    have hadj12 : G.Adj x₁ x₂ := by
      rw [hC] at hx₁ hx₂
      rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hab'
      · exact hac'
      · exact hab'.symm
      · exact absurd rfl hne
      · exact hbc'
      · exact hac'.symm
      · exact hbc'.symm
      · exact absurd rfl hne
    have htri : G.triangleEdgeSubgraph.Adj x₁ y := ⟨hx₁y, x₂, hadj12, hx₂y.symm⟩
    have hyC : y ∈ C.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hx₁ ⊢
      rw [← hx₁]
      exact ConnectedComponent.eq.mpr htri.reachable.symm
    exact hy hyC

/-- In a claw-free $3$-regular graph, the two internal vertices `a, b` of a diamond unit
`{p, q, a, b}` have all their neighbors inside the unit, while each portal `p, q` has a unique
external neighbor, and those two external neighbors are distinct. -/
theorem diamondUnit_portals_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    {C : G.triangleEdgeSubgraph.ConnectedComponent} {p q a b : V}
    (hpq : p ≠ q) (hpa : p ≠ a) (hpb : p ≠ b) (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b)
    (hC : C.supp = {p, q, a, b}) (hnpq : ¬ G.Adj p q)
    (hpa' : G.Adj p a) (hpb' : G.Adj p b) (hqa' : G.Adj q a) (hqb' : G.Adj q b)
    (hab' : G.Adj a b) :
    G.neighborSet a = {p, q, b} ∧
    G.neighborSet b = {p, q, a} ∧
    (∃! p', p' ∉ C.supp ∧ G.Adj p p' ∧ G.neighborSet p = {a, b, p'}) ∧
    (∃! q', q' ∉ C.supp ∧ G.Adj q q' ∧ G.neighborSet q = {a, b, q'}) ∧
    (∀ p' q', p' ∉ C.supp → G.Adj p p' → q' ∉ C.supp → G.Adj q q' → p' ≠ q') := by
  have hNa : G.neighborSet a = {p, q, b} :=
    neighborSet_eq_triple_of_reg3 hreg hpq hpb hqb hpa'.symm hqa'.symm hab'
  have hNb : G.neighborSet b = {p, q, a} :=
    neighborSet_eq_triple_of_reg3 hreg hpq hpa hqa hpb'.symm hqb'.symm hab'.symm
  have hp_ext : ∃! p', p' ∉ C.supp ∧ G.Adj p p' ∧ G.neighborSet p = {a, b, p'} := by
    obtain ⟨p', ⟨hp'a, hp'b, hpp'⟩, huniq⟩ :=
      existsUnique_third_neighbor_of_reg3 hreg hab hpa' hpb'
    have hp'p : p' ≠ p := hpp'.ne.symm
    have hp'q : p' ≠ q := fun h ↦ hnpq (h ▸ hpp')
    have hp'not : p' ∉ C.supp := by rw [hC]; simp [hp'p, hp'q, hp'a, hp'b]
    refine ⟨p', ⟨hp'not, hpp',
      neighborSet_eq_triple_of_reg3 hreg hab hp'a.symm hp'b.symm hpa' hpb' hpp'⟩,
      fun y ⟨hynot, hpy, _⟩ ↦ ?_⟩
    rw [hC] at hynot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hynot
    exact huniq y ⟨hynot.2.2.1, hynot.2.2.2, hpy⟩
  have hq_ext : ∃! q', q' ∉ C.supp ∧ G.Adj q q' ∧ G.neighborSet q = {a, b, q'} := by
    obtain ⟨q', ⟨hq'a, hq'b, hqq'⟩, huniq⟩ :=
      existsUnique_third_neighbor_of_reg3 hreg hab hqa' hqb'
    have hq'q : q' ≠ q := hqq'.ne.symm
    have hq'p : q' ≠ p := fun h ↦ hnpq (h ▸ hqq').symm
    have hq'not : q' ∉ C.supp := by rw [hC]; simp [hq'p, hq'q, hq'a, hq'b]
    refine ⟨q', ⟨hq'not, hqq',
      neighborSet_eq_triple_of_reg3 hreg hab hq'a.symm hq'b.symm hqa' hqb' hqq'⟩,
      fun y ⟨hynot, hqy, _⟩ ↦ ?_⟩
    rw [hC] at hynot
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hynot
    exact huniq y ⟨hynot.2.2.1, hynot.2.2.2, hqy⟩
  refine ⟨hNa, hNb, hp_ext, hq_ext, fun p' q' hp'not hpp' hq'not hqq' heq ↦ ?_⟩
  subst heq
  obtain ⟨z, ⟨hzp, hzq, hp'z⟩, _⟩ :=
    existsUnique_third_neighbor_of_reg3 hreg hpq hpp'.symm hqq'.symm
  have hNp' : G.neighborSet p' = {p, q, z} :=
    neighborSet_eq_triple_of_reg3 hreg hpq hzp.symm hzq.symm hpp'.symm hqq'.symm hp'z
  have htri : ∃ u v, G.Adj p' u ∧ G.Adj p' v ∧ G.Adj u v :=
    exists_triangle_at_of_clawFree_reg3 hcf hreg p'
  obtain ⟨u, v, hp'u, hp'v, huv⟩ := htri
  have hu : u ∈ ({p, q, z} : Set V) := hNp' ▸ hp'u
  have hv : v ∈ ({p, q, z} : Set V) := hNp' ▸ hp'v
  have hNp : G.neighborSet p = {a, b, p'} := by
    obtain ⟨w, hw, huniq⟩ := hp_ext
    have hwp : p' = w := huniq p' ⟨hp'not, hpp',
      neighborSet_eq_triple_of_reg3 hreg hab (fun h ↦ hp'not (by rw [hC]; simp [h]))
        (fun h ↦ hp'not (by rw [hC]; simp [h])) hpa' hpb' hpp'⟩
    exact hwp ▸ hw.2.2
  have hNq : G.neighborSet q = {a, b, p'} := by
    obtain ⟨w, hw, huniq⟩ := hq_ext
    have hwp : p' = w := huniq p' ⟨hq'not, hqq',
      neighborSet_eq_triple_of_reg3 hreg hab (fun h ↦ hq'not (by rw [hC]; simp [h]))
        (fun h ↦ hq'not (by rw [hC]; simp [h])) hqa' hqb' hqq'⟩
    exact hwp ▸ hw.2.2
  have hzab : G.Adj p z ∨ G.Adj q z := by
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] at huv
    · exact absurd huv (G.loopless.irrefl p)
    · exact absurd huv hnpq
    · exact Or.inl huv
    · exact absurd huv.symm hnpq
    · exact absurd huv (G.loopless.irrefl q)
    · exact Or.inr huv
    · exact Or.inl huv.symm
    · exact Or.inr huv.symm
    · exact absurd huv (G.loopless.irrefl z)
  have hzp' : z ≠ p' := hp'z.ne.symm
  have hz_ab : z = a ∨ z = b := by
    rcases hzab with hpz | hqz
    · have hz : z ∈ ({a, b, p'} : Set V) := hNp ▸ hpz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr hz
      · exact absurd hz hzp'
    · have hz : z ∈ ({a, b, p'} : Set V) := hNq ▸ hqz
      rcases hz with hz | hz | hz
      · exact Or.inl hz
      · exact Or.inr hz
      · exact absurd hz hzp'
  rcases hz_ab with rfl | rfl
  · have hp'a : p' ∈ ({p, q, b} : Set V) := hNa ▸ hp'z.symm
    exact hp'not (by rw [hC]; rcases hp'a with rfl | rfl | rfl <;> simp)
  · have hp'b : p' ∈ ({p, q, a} : Set V) := hNb ▸ hp'z.symm
    exact hp'not (by rw [hC]; rcases hp'b with rfl | rfl | rfl <;> simp)

/-- Every portal vertex of a connected claw-free $3$-regular graph $G \not\cong K_4$ has a unique
neighbor outside its unit. -/
theorem existsUnique_externalNeighbor_of_isClawFreePortal {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    {x : V} (hx : G.IsClawFreePortal x) :
    ∃! y, y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp ∧ G.Adj x y := by
  set C := G.triangleEdgeSubgraph.connectedComponentMk x
  have hxC : x ∈ C.supp := by rw [ConnectedComponent.mem_supp_iff]
  rcases connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
      hconn hcf hreg hneK4 C with hT | hD
  · exact (triangleUnit_portals_spec hreg hT).1 x hxC
  · obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hC, hnpq,
      hpa', hpb', hqa', hqb', hab'⟩ := hD
    have hspec := diamondUnit_portals_spec hcf hreg hpq hpa hpb hqa hqb hab hC hnpq
      hpa' hpb' hqa' hqb' hab'
    rw [hC] at hxC
    rcases hxC with rfl | rfl | rfl | rfl
    · obtain ⟨p', ⟨hp'1, hp'2, _⟩, huniq⟩ := hspec.2.2.1
      refine ⟨p', ⟨hp'1, hp'2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, hy2, ?_⟩⟩
      exact neighborSet_eq_triple_of_reg3 hreg hab
        (fun h ↦ hy1 (by rw [hC]; simp [h])) (fun h ↦ hy1 (by rw [hC]; simp [h])) hpa' hpb' hy2
    · obtain ⟨q', ⟨hq'1, hq'2, _⟩, huniq⟩ := hspec.2.2.2.1
      refine ⟨q', ⟨hq'1, hq'2⟩, fun y ⟨hy1, hy2⟩ ↦ huniq y ⟨hy1, hy2, ?_⟩⟩
      exact neighborSet_eq_triple_of_reg3 hreg hab
        (fun h ↦ hy1 (by rw [hC]; simp [h])) (fun h ↦ hy1 (by rw [hC]; simp [h])) hqa' hqb' hy2
    · obtain ⟨y, hy1, hy2⟩ := hx
      have hy3 : y ∈ ({p, q, b} : Set V) := hspec.1 ▸ hy2
      exact absurd (by rw [hC]; rcases hy3 with rfl | rfl | rfl <;> simp) hy1
    · obtain ⟨y, hy1, hy2⟩ := hx
      have hy3 : y ∈ ({p, q, a} : Set V) := hspec.2.1 ▸ hy2
      exact absurd (by rw [hC]; rcases hy3 with rfl | rfl | rfl <;> simp) hy1

/-- Any external neighbor of a vertex `x` is itself a portal, and `x` lies outside its unit. -/
theorem externalNeighbor_isClawFreePortal {V : Type*} {G : SimpleGraph V} {x y : V}
    (hy : y ∉ (G.triangleEdgeSubgraph.connectedComponentMk x).supp) (hxy : G.Adj x y) :
    G.IsClawFreePortal y ∧ x ∉ (G.triangleEdgeSubgraph.connectedComponentMk y).supp := by
  have hx : x ∉ (G.triangleEdgeSubgraph.connectedComponentMk y).supp := by
    intro hxmem
    apply hy
    rw [ConnectedComponent.mem_supp_iff] at hxmem ⊢
    exact hxmem.symm
  exact ⟨⟨x, hx, hxy.symm⟩, hx⟩

/-- In a connected claw-free $3$-regular graph $G \not\cong K_4$, the number of vertices equals
$3t + 4d$, where $t$ is the number of triangle units and $d$ is the number of diamond units. -/
theorem card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    [DecidablePred fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
      G.IsTriangleUnit C.supp]
    [DecidablePred fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
      G.IsDiamondUnit C.supp] :
    Fintype.card V =
      3 * (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsTriangleUnit C.supp).card +
      4 * (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
        G.IsDiamondUnit C.supp).card := by
  classical
  have hpart : Fintype.card V =
      ∑ C : G.triangleEdgeSubgraph.ConnectedComponent,
        (Finset.univ.filter fun v : V ↦ G.triangleEdgeSubgraph.connectedComponentMk v =
          C).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := G.triangleEdgeSubgraph.connectedComponentMk) (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ C : G.triangleEdgeSubgraph.ConnectedComponent,
      (Finset.univ.filter fun v : V ↦ G.triangleEdgeSubgraph.connectedComponentMk v = C).card =
        C.supp.ncard := by
    intro C
    have hset : ((Finset.univ.filter fun v : V ↦
        G.triangleEdgeSubgraph.connectedComponentMk v = C) : Set V) = C.supp := by
      ext v; simp [ConnectedComponent.mem_supp_iff]
    rw [← Set.ncard_coe_finset, hset]
  let T : Finset G.triangleEdgeSubgraph.ConnectedComponent :=
    Finset.univ.filter fun C ↦ G.IsTriangleUnit C.supp
  let D : Finset G.triangleEdgeSubgraph.ConnectedComponent :=
    Finset.univ.filter fun C ↦ G.IsDiamondUnit C.supp
  have hdisj : Disjoint T D := by
    rw [Finset.disjoint_left]
    intro C hCT hCD
    exact not_isTriangleUnit_and_isDiamondUnit
      ⟨(Finset.mem_filter.mp hCT).2, (Finset.mem_filter.mp hCD).2⟩
  have hunion : T ∪ D = Finset.univ := by
    ext C
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, T, D]
    exact connectedComponent_triangleEdgeSubgraph_isTriangleUnit_or_isDiamondUnit
      hconn hcf hreg hneK4 C
  have hsumT : ∑ C ∈ T, C.supp.ncard = 3 * T.card := by
    have h3 : ∀ C ∈ T, C.supp.ncard = 3 := by
      intro C hCT
      obtain ⟨a, b, c, hab, hac, hbc, hS, _⟩ := (Finset.mem_filter.mp hCT).2
      exact hS ▸ ncard_three_set hab hac hbc
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsumD : ∑ C ∈ D, C.supp.ncard = 4 * D.card := by
    have h4 : ∀ C ∈ D, C.supp.ncard = 4 := by
      intro C hCD
      obtain ⟨p, q, a, b, hpq, hpa, hpb, hqa, hqb, hab, hS, _⟩ := (Finset.mem_filter.mp hCD).2
      exact hS ▸ ncard_four_set hpq hpa hpb hqa hqb hab
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
  calc Fintype.card V
      = ∑ C : G.triangleEdgeSubgraph.ConnectedComponent, C.supp.ncard := by
        rw [hpart]; simp_rw [hfib]
    _ = ∑ C ∈ T ∪ D, C.supp.ncard := by rw [hunion]
    _ = (∑ C ∈ T, C.supp.ncard) + ∑ C ∈ D, C.supp.ncard := Finset.sum_union hdisj
    _ = 3 * T.card + 4 * D.card := by rw [hsumT, hsumD]

/-- The number of triangle units in a connected claw-free $3$-regular graph $G \not\cong K_4$ is
even. -/
theorem even_card_triangleUnits {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected) (hcf : G.IsClawFree) (hreg : G.IsRegularOfDegree 3)
    (hneK4 : IsEmpty (G ≃g completeGraph (Fin 4)))
    [Fintype G.triangleEdgeSubgraph.ConnectedComponent]
    [DecidablePred fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
      G.IsTriangleUnit C.supp] :
    Even (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
      G.IsTriangleUnit C.supp).card := by
  classical
  have hhand := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    simp [hreg.degree_eq, mul_comm]
  rw [hsum] at hhand
  have hcard := card_eq_three_mul_triangleUnits_add_four_mul_diamondUnits
    hconn hcf hreg hneK4
  set t := (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
    G.IsTriangleUnit C.supp).card
  set d := (Finset.univ.filter fun C : G.triangleEdgeSubgraph.ConnectedComponent ↦
    G.IsDiamondUnit C.supp).card
  rw [Nat.even_iff]
  omega

/-- If `G` is connected, then its quotient graph of triangle-edge components
`G.triangleUnitGraph` is connected. -/
theorem connected_triangleUnitGraph {V : Type*} {G : SimpleGraph V} (hconn : G.Connected) :
    G.triangleUnitGraph.Connected where
  nonempty := ⟨G.triangleEdgeSubgraph.connectedComponentMk hconn.nonempty.some⟩
  preconnected := by
    intro C₁ C₂
    obtain ⟨u, hu⟩ := C₁.nonempty_supp
    obtain ⟨v, hv⟩ := C₂.nonempty_supp
    rw [ConnectedComponent.mem_supp_iff] at hu hv
    rw [← hu, ← hv]
    obtain ⟨p⟩ := hconn u v
    clear hu hv C₁ C₂
    induction p with
    | nil => exact Reachable.rfl
    | @cons a b c hab _ ih =>
      by_cases heq : G.triangleEdgeSubgraph.connectedComponentMk a =
          G.triangleEdgeSubgraph.connectedComponentMk b
      · rw [heq]; exact ih
      · have hadj : G.triangleUnitGraph.Adj
            (G.triangleEdgeSubgraph.connectedComponentMk a)
            (G.triangleEdgeSubgraph.connectedComponentMk b) :=
          ⟨heq, a, by rw [ConnectedComponent.mem_supp_iff],
            b, by rw [ConnectedComponent.mem_supp_iff], hab⟩
        exact hadj.reachable.trans ih

end UnitPartition

end SimpleGraph
