module

public import PaperLib.Combinatorics.GraphCurvature.SimpleCycle
public import PaperLib.Combinatorics.SimpleGraph.SeparationProfile.Defs
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.StarPartition
public import Mathlib.Basic.Real.Basic

/-!
# Krivelevich's Cycle-Expander Theorem

This module proves Krivelevich's vertex-expansion cycle theorem (Krivelevich, *Combinatorica*
39(1), 2019, Theorem 1): if `1 ≤ k`, `2 ≤ t`, and a finite simple graph `G` on more than `k`
vertices satisfies `(vertexBoundary G W).card ≥ t` for every vertex subset `W` of cardinality
between `k / 2` and `k` (equivalently `k ≤ 2 * W.card ∧ W.card ≤ k`), then `G` contains a simple
cycle of length at least `t + 1`.

The proof splits into two cases around `m = (k + 1) / 2`:
1. If every connected component of `G` has fewer than `m` vertices, greedy component batching via
   `PaperLib.Finset.exists_subset_biUnion_card_between` yields a union `W` of connected components
   with `m ≤ W.card ≤ 2 * (m - 1) ≤ k`, whose exterior vertex boundary is empty, contradicting
   `2 ≤ t`.
2. Otherwise, some connected component `C` has at least `m` vertices. Fixing a Trémaux (DFS)
   spanning tree `T` of `C` rooted at `r` (via `SimpleGraph.Connected.exists_isTremauxTree`),
   every edge `(a, b)` of `C` produces a simple cycle of length `T.dist a b + 1` unless
   `T.dist a b = 1`; thus absence of cycles of length `≥ t + 1` bounds `T.dist a b ≤ t - 1`.
   Choosing a vertex `v` of maximum depth in `(T, r)` whose sector has at least `m` vertices yields
   a subset `W` (either the full sector of `v` or a batched union of child sectors of `v`)
   satisfying `k ≤ 2 * W.card` and `W.card ≤ k` whose exterior boundary embeds into a strictly
   shorter segment of the root-to-`v` ancestor chain, forcing `(vertexBoundary G W).card ≤
   t - 1 < t`.

## Main declarations

- `PaperLib.Finset.exists_subset_biUnion_card_between`: greedy subset batching for finite unions of
  small sets.
- `PaperLib.SimpleGraph.connectedComponentFinset`,
  `PaperLib.SimpleGraph.vertexBoundary_eq_empty_of_forall_adj_mem`,
  `PaperLib.SimpleGraph.vertexBoundary_biUnion_connectedComponentFinset`: component finsets and
  vanishing vertex boundaries for adjacency-closed subsets and unions of connected components.
- `PaperLib.SimpleGraph.IsTree.subtreeVertexFinset`,
  `PaperLib.SimpleGraph.IsTree.card_biUnion_childrenFinset_subtreeVertexFinset`,
  `PaperLib.SimpleGraph.IsTree.isAncestor_or_isAncestor_of_isAncestor`,
  `PaperLib.SimpleGraph.IsTree.injOn_vertexLength_of_forall_isAncestor`: finite rooted-tree sector
  and ancestor-chain utilities.
- `PaperLib.SimpleGraph.dist_le_of_le_of_forall_isCycle_length_le`: spanning-tree distance bound in
  the absence of long simple cycles.
- `PaperLib.SimpleGraph.exists_isCycle_of_le_card_vertexBoundary`,
  `PaperLib.SimpleGraph.exists_isCycle_of_le_card_vertexBoundary_real`,
  `PaperLib.SimpleGraph.exists_simpleCycle_of_le_card_vertexBoundary`,
  `PaperLib.SimpleGraph.exists_simpleCycle_of_le_card_vertexBoundary_real`: Krivelevich's
  cycle-expander theorem in walk-cycle and `SimpleCycle` forms, with `ℕ` and `ℝ` lower bounds.
- `PaperLib.SimpleGraph.pathGraph_three_vertexBoundary_ge_one_and_isAcyclic`,
  `PaperLib.SimpleGraph.pathGraph_three_vacuous_large_k_and_isAcyclic`,
  `PaperLib.SimpleGraph.twoTrianglesGraph`,
  `PaperLib.SimpleGraph.twoTrianglesGraph_no_cycle_ge_four`: sharpness counterexamples for
  `2 ≤ t`, `k < Fintype.card V`, and the expansion bound.
-/

public section

/-! ### 1. Subset Batching and Component Boundaries -/

namespace PaperLib.Finset

open _root_.Finset

/-- If a finite family of subsets indexed by `s` each have cardinality strictly less than `m`
(`1 ≤ m`) while their union has cardinality at least `m`, then some subfamily `t ⊆ s` has union of
cardinality between `m` and `2 * (m - 1)`. -/
theorem exists_subset_biUnion_card_between {α β : Type*} [DecidableEq β]
    {s : Finset α} {f : α → Finset β} {m : ℕ} (hm : 1 ≤ m)
    (hsmall : ∀ a ∈ s, (f a).card < m) (hlarge : m ≤ (s.biUnion f).card) :
    ∃ t ⊆ s, m ≤ (t.biUnion f).card ∧ (t.biUnion f).card ≤ 2 * (m - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty, card_empty] at hlarge
    omega
  | @insert a s ha ih =>
    by_cases hs : m ≤ (s.biUnion f).card
    · obtain ⟨t, hts, hm_le, hle_two⟩ :=
        ih (fun x hx ↦ hsmall x (mem_insert_of_mem hx)) hs
      exact ⟨t, hts.trans (subset_insert a s), hm_le, hle_two⟩
    · refine ⟨insert a s, Subset.rfl, hlarge, ?_⟩
      have ha_lt : (f a).card < m := hsmall a (mem_insert_self a s)
      have hcard : ((insert a s).biUnion f).card ≤ (f a).card + (s.biUnion f).card := by
        rw [biUnion_insert]
        exact card_union_le (f a) (s.biUnion f)
      omega

end PaperLib.Finset

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

section ComponentBoundaries

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The finite vertex set of a connected component `C : G.ConnectedComponent`. -/
noncomputable def connectedComponentFinset (C : G.ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ C)

private theorem connectedComponentFinset_def (C : G.ConnectedComponent) :
    connectedComponentFinset G C = by
      classical
      exact Finset.univ.filter (· ∈ C) := by rfl

@[simp, grind =]
theorem mem_connectedComponentFinset_iff {C : G.ConnectedComponent} {v : V} :
    v ∈ connectedComponentFinset G C ↔ v ∈ C := by
  classical
  simp [connectedComponentFinset_def]

theorem card_connectedComponentFinset (C : G.ConnectedComponent) [Fintype C] :
    (connectedComponentFinset G C).card = Fintype.card C := by
  classical
  rw [connectedComponentFinset_def, ← Fintype.card_subtype]

theorem biUnion_connectedComponentFinset_eq_univ [DecidableEq V] [Fintype G.ConnectedComponent] :
    (Finset.univ : Finset G.ConnectedComponent).biUnion (connectedComponentFinset G) =
      (Finset.univ : Finset V) := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_connectedComponentFinset_iff, true_and,
    iff_true]
  exact ⟨G.connectedComponentMk v, rfl⟩

variable {G}

/-- An adjacency-closed vertex subset has empty exterior vertex boundary. -/
theorem vertexBoundary_eq_empty_of_forall_adj_mem {W : Finset V}
    (hclosed : ∀ u ∈ W, ∀ v : V, G.Adj u v → v ∈ W) :
    vertexBoundary G W = ∅ := by
  ext v
  simp only [mem_vertexBoundary_iff, Finset.notMem_empty, iff_false, not_and]
  rintro hv ⟨u, hu, huv⟩
  exact hv (hclosed u hu v huv)

/-- Any union of connected components of `G` has empty exterior vertex boundary. -/
theorem vertexBoundary_biUnion_connectedComponentFinset [DecidableEq V]
    (t : Finset G.ConnectedComponent) :
    vertexBoundary G (t.biUnion (connectedComponentFinset G)) = ∅ := by
  refine vertexBoundary_eq_empty_of_forall_adj_mem fun u hu v huv ↦ ?_
  rw [Finset.mem_biUnion] at hu ⊢
  obtain ⟨C, hCt, huC⟩ := hu
  rw [mem_connectedComponentFinset_iff] at huC
  exact ⟨C, hCt,
    (mem_connectedComponentFinset_iff G).mpr (C.mem_supp_of_adj_mem_supp huC huv)⟩

end ComponentBoundaries

/-! ### 2. Finite Rooted Tree Sector Finsets and Ancestor Chains -/

namespace IsTree

section SubtreeVertexFinset

variable {V : Type*} {G : SimpleGraph V}

/-- The finite set of descendants of `u` in a finite rooted tree `(G, o)`. -/
noncomputable def subtreeVertexFinset [Fintype V] (hG : G.IsTree) (o u : V) : Finset V := by
  classical
  exact Finset.univ.filter (· ∈ hG.sector o u)

private theorem subtreeVertexFinset_def [Fintype V] (hG : G.IsTree) (o u : V) :
    subtreeVertexFinset hG o u = by
      classical
      exact Finset.univ.filter (· ∈ hG.sector o u) := by rfl

@[simp, grind =]
theorem mem_subtreeVertexFinset_iff [Fintype V] (hG : G.IsTree) {o u v : V} :
    v ∈ subtreeVertexFinset hG o u ↔ v ∈ hG.sector o u := by
  classical
  simp [subtreeVertexFinset_def]

@[simp, norm_cast]
theorem coe_subtreeVertexFinset [Fintype V] (hG : G.IsTree) (o u : V) :
    (subtreeVertexFinset hG o u : Set V) = hG.sector o u := by
  ext v
  simp

theorem self_mem_subtreeVertexFinset [Fintype V] (hG : G.IsTree) (o u : V) :
    u ∈ subtreeVertexFinset hG o u :=
  (mem_subtreeVertexFinset_iff hG).mpr (hG.self_mem_sector o u)

@[simp]
theorem subtreeVertexFinset_root [Fintype V] (hG : G.IsTree) (o : V) :
    subtreeVertexFinset hG o o = Finset.univ := by
  ext v
  simp

/-- The union of the child sectors below `u` in a finite rooted tree equals
`subtreeVertexFinset hG o u` with `u` removed. -/
theorem biUnion_childrenFinset_subtreeVertexFinset [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (hG : G.IsTree) (o u : V) :
    (hG.childrenFinset o u).biUnion (subtreeVertexFinset hG o) =
      (subtreeVertexFinset hG o u).erase u := by
  ext v
  simp only [Finset.mem_biUnion, _root_.SimpleGraph.IsTree.mem_childrenFinset_iff,
    mem_subtreeVertexFinset_iff, Finset.mem_erase]
  constructor
  · rintro ⟨c, huc, hvc⟩
    refine ⟨?_, hG.isAncestor_trans huc.isAncestor hvc⟩
    rintro rfl
    exact hG.notMem_sector_of_isChild huc hvc
  · rintro ⟨hne, hv⟩
    obtain ⟨c, ⟨huc, hvc⟩, -⟩ :=
      (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := u) (v := v)).mp ⟨hv, hne⟩
    exact ⟨c, huc, hvc⟩

/-- The union of the child sectors below `u` has cardinality
`(subtreeVertexFinset hG o u).card - 1`. -/
theorem card_biUnion_childrenFinset_subtreeVertexFinset [Fintype V] [DecidableEq V]
    [G.LocallyFinite] (hG : G.IsTree) (o u : V) :
    ((hG.childrenFinset o u).biUnion (subtreeVertexFinset hG o)).card =
      (subtreeVertexFinset hG o u).card - 1 := by
  rw [biUnion_childrenFinset_subtreeVertexFinset hG,
    Finset.card_erase_of_mem (self_mem_subtreeVertexFinset hG o u)]

end SubtreeVertexFinset

section AncestorChain

variable {V : Type*} {G : SimpleGraph V}

/-- Two ancestors of a common vertex `z` in a rooted tree `(G, o)` are comparable under the
ancestor relation. -/
theorem isAncestor_or_isAncestor_of_isAncestor (hG : G.IsTree) {o u v z : V}
    (huz : hG.IsAncestor o u z) (hvz : hG.IsAncestor o v z) :
    hG.IsAncestor o u v ∨ hG.IsAncestor o v u := by
  classical
  have hsplit := hG.uniquePath_append_of_mem_support hvz
  have hu_supp : u ∈ (hG.uniquePath o z).support := huz
  rw [← hsplit, Walk.mem_support_append_iff] at hu_supp
  rcases hu_supp with huv | hvu
  · exact Or.inl huv
  · right
    have h1 := hG.isAncestor_iff_dist_add_dist_eq.mp huz
    have h2 := hG.isAncestor_iff_dist_add_dist_eq.mp hvz
    have h3 := hG.dist_add_dist_eq_of_mem_uniquePath_support hvu
    rw [hG.isAncestor_iff_dist_add_dist_eq]
    omega

/-- The root-depth function `G.vertexLength o` is injective on any set of ancestors of a fixed
vertex `v`. -/
theorem injOn_vertexLength_of_forall_isAncestor (hG : G.IsTree) (o v : V) (S : Set V)
    (hS : ∀ a ∈ S, hG.IsAncestor o a v) : Set.InjOn (G.vertexLength o) S := by
  intro a ha b hb heq
  by_contra hne
  rcases isAncestor_or_isAncestor_of_isAncestor hG (hS a ha) (hS b hb) with hab | hba
  · have hlt := hG.vertexLength_lt_of_isAncestor_ne hab hne
    omega
  · have hlt := hG.vertexLength_lt_of_isAncestor_ne hba (Ne.symm hne)
    omega

end AncestorChain

end IsTree

/-! ### 3. Spanning-Tree Distance Bound and Krivelevich's Cycle-Expander Theorem -/

section CycleExpander

/-- If a graph `H` has no simple cycle of length at least `t + 1` (`2 ≤ t`), then for any
spanning tree `T ≤ H` and any edge `H.Adj a b`, the tree distance `T.dist a b` is at most
`t - 1`. -/
theorem dist_le_of_le_of_forall_isCycle_length_le {U : Type*} {H T : SimpleGraph U}
    (hle : T ≤ H) (hT : T.IsTree) {t : ℕ} (ht : 2 ≤ t)
    (hno : ∀ (w : U) (c : H.Walk w w), c.IsCycle → c.length ≤ t)
    {a b : U} (hadj : H.Adj a b) : T.dist a b ≤ t - 1 := by
  classical
  let p : H.Walk a b := (hT.uniquePath a b).mapLe hle
  have hp_path : p.IsPath := (hT.uniquePath_isPath a b).mapLe hle
  have hp_len : p.length = T.dist a b := by
    simp [p, hT.uniquePath_length_eq_dist]
  by_cases he : s(b, a) ∈ p.edges
  · have hlen1 : p.length = 1 := hp_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ he)
    omega
  · let c : H.Walk b b := Walk.cons hadj.symm p
    have hc : c.IsCycle := (Walk.cons_isCycle_iff p hadj.symm).mpr ⟨hp_path, he⟩
    have hcyc_le : c.length ≤ t := hno b c hc
    have hclen : c.length = T.dist a b + 1 := by simp [c, hp_len]
    omega

/-- **Krivelevich's Cycle-Expander Theorem**: let `1 ≤ k` and `2 ≤ t`, and let `G` be a finite
simple graph on more than `k` vertices such that every subset `W` satisfying
`k ≤ 2 * W.card ∧ W.card ≤ k` has exterior vertex boundary of cardinality at least `t`. Then `G`
contains a simple cycle of length at least `t + 1`. -/
theorem exists_isCycle_of_le_card_vertexBoundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) (hcard : k < Fintype.card V)
    (hbd : ∀ W : Finset V, k ≤ 2 * W.card ∧ W.card ≤ k → t ≤ (vertexBoundary G W).card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ t + 1 ≤ c.length := by
  classical
  by_contra hno_ex
  push Not at hno_ex
  have hno : ∀ (u : V) (c : G.Walk u u), c.IsCycle → c.length ≤ t := fun u c hc ↦
    Nat.lt_succ_iff.mp (hno_ex u c hc)
  let m : ℕ := (k + 1) / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_le_k : m ≤ k := by omega
  have htwo_mul_m_sub : 2 * (m - 1) ≤ k := by omega
  by_cases hsmall : ∀ C : G.ConnectedComponent, (connectedComponentFinset G C).card < m
  · have hlarge : m ≤ ((Finset.univ : Finset G.ConnectedComponent).biUnion
        (connectedComponentFinset G)).card := by
      rw [biUnion_connectedComponentFinset_eq_univ, Finset.card_univ]
      omega
    obtain ⟨tC, _, hm_le_W, hW_le⟩ :=
      PaperLib.Finset.exists_subset_biUnion_card_between hm_pos (fun C _ ↦ hsmall C) hlarge
    let W : Finset V := tC.biUnion (connectedComponentFinset G)
    have hk_le_2W : k ≤ 2 * W.card := by
      change k ≤ 2 * (tC.biUnion (connectedComponentFinset G)).card
      omega
    have hW_le_k : W.card ≤ k := hW_le.trans htwo_mul_m_sub
    have hbd_empty : vertexBoundary G W = ∅ :=
      vertexBoundary_biUnion_connectedComponentFinset tC
    have hge_t := hbd W ⟨hk_le_2W, hW_le_k⟩
    rw [hbd_empty, Finset.card_empty] at hge_t
    omega
  · push Not at hsmall
    obtain ⟨C, hCm⟩ := hsmall
    let H : SimpleGraph C := C.toSimpleGraph
    have hH_conn : H.Connected := C.connected_toSimpleGraph
    obtain ⟨r⟩ := hH_conn.nonempty
    obtain ⟨T, hTrem⟩ := hH_conn.exists_isTremauxTree r
    let hT : T.IsTree := hTrem.isTree
    have hnoH : ∀ (w : C) (c : H.Walk w w), c.IsCycle → c.length ≤ t := by
      intro w c hc
      have hcmap : (c.map C.toSimpleGraph_hom).IsCycle := hc.map Subtype.val_injective
      exact (Walk.length_map C.toSimpleGraph_hom c).symm.trans_le
        (hno (C.toSimpleGraph_hom w) (c.map C.toSimpleGraph_hom) hcmap)
    let heavy : Finset C :=
      Finset.univ.filter (fun v ↦ m ≤ (IsTree.subtreeVertexFinset hT r v).card)
    have hr_heavy : r ∈ heavy := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ r, ?_⟩
      rw [IsTree.subtreeVertexFinset_root hT, Finset.card_univ, ← card_connectedComponentFinset G C]
      exact hCm
    obtain ⟨v, hv_heavy, hv_max⟩ := heavy.exists_max_image (T.vertexLength r) ⟨r, hr_heavy⟩
    have hv_m : m ≤ (IsTree.subtreeVertexFinset hT r v).card := (Finset.mem_filter.mp hv_heavy).2
    have hchild_small : ∀ c ∈ hT.childrenFinset r v,
      (IsTree.subtreeVertexFinset hT r c).card < m := by
      intro c hc
      have hvc : hT.IsChild r v c := (hT.mem_childrenFinset_iff).mp hc
      by_contra hbig
      have hc_heavy : c ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ c, Nat.le_of_not_lt hbig⟩
      have hle := hv_max c hc_heavy
      have hlen := hvc.vertexLength_eq
      omega
    have hbd_contra : ∀ (W_C : Finset C),
        k ≤ 2 * W_C.card → W_C.card ≤ k →
        (∀ z ∈ W_C, hT.IsAncestor r v z) →
        (∀ a : C, a ∉ W_C → ∀ z ∈ W_C, H.Adj a z →
          hT.IsAncestor r a v ∧ hT.IsAncestor r a z) →
        False := by
      intro W_C hk_le_2WC hWC_le_k hW_anc hW_ext
      let W : Finset V := W_C.map ⟨Subtype.val, Subtype.val_injective⟩
      have hW_card : W.card = W_C.card := Finset.card_map _
      have hW_mem : ∀ {x : C}, x.1 ∈ W ↔ x ∈ W_C := fun {x} ↦ by simp [W]
      have hge_t : t ≤ (vertexBoundary G W).card :=
        hbd W ⟨hW_card ▸ hk_le_2WC, hW_card ▸ hWC_le_k⟩
      have hsub_C : ∀ b ∈ vertexBoundary G W, b ∈ C.supp := by
        intro b hb
        obtain ⟨_, u, huW, hub⟩ := mem_vertexBoundary_iff.mp hb
        obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp huW
        exact C.mem_supp_of_adj_mem_supp x.2 hub
      let bdC : Finset C := Finset.univ.filter (fun a : C ↦ a.1 ∈ vertexBoundary G W)
      have hbd_card : (vertexBoundary G W).card ≤ bdC.card := by
        refine Finset.card_le_card_of_injOn (fun b ↦ ?_) ?_ ?_
        · exact if hb : b ∈ vertexBoundary G W then ⟨b, hsub_C b hb⟩ else r
        · intro b hb
          rw [Finset.mem_coe] at hb
          simp only [bdC, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, hb,
            ↓reduceDIte]
        · intro b₁ hb₁ b₂ hb₂ heq
          rw [Finset.mem_coe] at hb₁ hb₂
          simp only [hb₁, hb₂, ↓reduceDIte] at heq
          exact congrArg Subtype.val heq
      have hbdC_anc : ∀ a ∈ bdC, hT.IsAncestor r a v := by
        intro a ha
        have ha_bd := (Finset.mem_filter.mp ha).2
        obtain ⟨haW, u, huW, hua⟩ := mem_vertexBoundary_iff.mp ha_bd
        obtain ⟨z, hzW, rfl⟩ := Finset.mem_map.mp huW
        have ha_not_WC : a ∉ W_C := fun ha' ↦ haW (hW_mem.mpr ha')
        exact (hW_ext a ha_not_WC z hzW hua.symm).1
      have hinj :
          Set.InjOn (fun a : C ↦ T.vertexLength r v - T.vertexLength r a) (bdC : Set C) := by
        have hinj_len := IsTree.injOn_vertexLength_of_forall_isAncestor hT r v (bdC : Set C)
          (fun a ha ↦ hbdC_anc a ha)
        intro a₁ ha₁ a₂ ha₂ heq
        dsimp only at heq
        have h1 := hT.vertexLength_le_of_isAncestor (hbdC_anc a₁ ha₁)
        have h2 := hT.vertexLength_le_of_isAncestor (hbdC_anc a₂ ha₂)
        have hlen_eq : T.vertexLength r a₁ = T.vertexLength r a₂ := by omega
        exact hinj_len ha₁ ha₂ hlen_eq
      have hbdC_le : bdC.card ≤ t - 1 := by
        by_cases hv_in : v ∈ W_C
        · rw [← Finset.card_range (t - 1)]
          refine Finset.card_le_card_of_injOn
            (fun a ↦ T.vertexLength r v - T.vertexLength r a - 1) (fun a ha ↦ ?_) ?_
          · have ha_bd := (Finset.mem_filter.mp ha).2
            obtain ⟨haW, u, huW, hua⟩ := mem_vertexBoundary_iff.mp ha_bd
            obtain ⟨z, hzW, rfl⟩ := Finset.mem_map.mp huW
            have ha_not_WC : a ∉ W_C := fun ha' ↦ haW (hW_mem.mpr ha')
            obtain ⟨hav, haz⟩ := hW_ext a ha_not_WC z hzW hua.symm
            have hvz := hT.vertexLength_le_of_isAncestor (hW_anc z hzW)
            have hav_ne : a ≠ v := fun heq ↦ ha_not_WC (heq ▸ hv_in)
            have hlt_av := hT.vertexLength_lt_of_isAncestor_ne hav hav_ne
            have hdist := dist_le_of_le_of_forall_isCycle_length_le hTrem.le hT ht hnoH hua.symm
            have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp haz
            rw [Finset.mem_coe, Finset.mem_range]
            dsimp only
            rw [vertexLength_def, vertexLength_def] at hlt_av hvz ⊢
            omega
          · intro a₁ ha₁ a₂ ha₂ heq
            dsimp only at heq
            have ha₁_bd := (Finset.mem_filter.mp ha₁).2
            have ha₂_bd := (Finset.mem_filter.mp ha₂).2
            have ha₁W : a₁ ∉ W_C := fun ha' ↦
              (mem_vertexBoundary_iff.mp ha₁_bd).1 (hW_mem.mpr ha')
            have ha₂W : a₂ ∉ W_C := fun ha' ↦
              (mem_vertexBoundary_iff.mp ha₂_bd).1 (hW_mem.mpr ha')
            have hlt₁ := hT.vertexLength_lt_of_isAncestor_ne (hbdC_anc a₁ ha₁)
              (fun h ↦ ha₁W (h ▸ hv_in))
            have hlt₂ := hT.vertexLength_lt_of_isAncestor_ne (hbdC_anc a₂ ha₂)
              (fun h ↦ ha₂W (h ▸ hv_in))
            exact hinj ha₁ ha₂ (by dsimp only; omega)
        · rw [← Finset.card_range (t - 1)]
          refine Finset.card_le_card_of_injOn
            (fun a ↦ T.vertexLength r v - T.vertexLength r a) (fun a ha ↦ ?_) hinj
          have ha_bd := (Finset.mem_filter.mp ha).2
          obtain ⟨haW, u, huW, hua⟩ := mem_vertexBoundary_iff.mp ha_bd
          obtain ⟨z, hzW, rfl⟩ := Finset.mem_map.mp huW
          have ha_not_WC : a ∉ W_C := fun ha' ↦ haW (hW_mem.mpr ha')
          obtain ⟨hav, haz⟩ := hW_ext a ha_not_WC z hzW hua.symm
          have hz_ne_v : z ≠ v := fun heq ↦ hv_in (heq ▸ hzW)
          have hlt_vz := hT.vertexLength_lt_of_isAncestor_ne (hW_anc z hzW) (Ne.symm hz_ne_v)
          have hle_av := hT.vertexLength_le_of_isAncestor hav
          have hdist := dist_le_of_le_of_forall_isCycle_length_le hTrem.le hT ht hnoH hua.symm
          have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp haz
          rw [Finset.mem_coe, Finset.mem_range]
          dsimp only
          rw [vertexLength_def, vertexLength_def] at hlt_vz hle_av ⊢
          omega
      omega
    by_cases hsec_le : (IsTree.subtreeVertexFinset hT r v).card ≤ k
    · refine hbd_contra (IsTree.subtreeVertexFinset hT r v) (by omega) hsec_le
        (fun z hz ↦ (IsTree.mem_subtreeVertexFinset_iff hT).mp hz) (fun a ha z hz haz ↦ ?_)
      have hvz : hT.IsAncestor r v z := (IsTree.mem_subtreeVertexFinset_iff hT).mp hz
      have haz_anc : hT.IsAncestor r a z := by
        rcases hTrem.ancestor_or_ancestor haz with h | h
        · exact h
        · exact absurd
            ((IsTree.mem_subtreeVertexFinset_iff hT).mpr (hT.isAncestor_trans hvz h)) ha
      refine ⟨?_, haz_anc⟩
      rcases IsTree.isAncestor_or_isAncestor_of_isAncestor hT haz_anc hvz with h | h
      · exact h
      · exact absurd ((IsTree.mem_subtreeVertexFinset_iff hT).mpr h) ha
    · have hlarge : m ≤ ((hT.childrenFinset r v).biUnion (IsTree.subtreeVertexFinset hT r)).card :=
        by
          rw [IsTree.card_biUnion_childrenFinset_subtreeVertexFinset hT]
          omega
      obtain ⟨tC_ch, htC_sub, hm_le_WC, hWC_le⟩ :=
        PaperLib.Finset.exists_subset_biUnion_card_between hm_pos hchild_small hlarge
      let W_C : Finset C := tC_ch.biUnion (IsTree.subtreeVertexFinset hT r)
      refine hbd_contra W_C
        (by change k ≤ 2 * (tC_ch.biUnion (IsTree.subtreeVertexFinset hT r)).card; omega)
        (hWC_le.trans htwo_mul_m_sub) (fun z hz ↦ ?_) (fun a ha z hz haz ↦ ?_)
      · rw [Finset.mem_biUnion] at hz
        obtain ⟨c, hc_t, hzc⟩ := hz
        have hvc : hT.IsChild r v c := (hT.mem_childrenFinset_iff).mp (htC_sub hc_t)
        exact hT.isAncestor_trans hvc.isAncestor ((IsTree.mem_subtreeVertexFinset_iff hT).mp hzc)
      · rw [Finset.mem_biUnion] at hz
        obtain ⟨c, hc_t, hzc⟩ := hz
        have hvc : hT.IsChild r v c := (hT.mem_childrenFinset_iff).mp (htC_sub hc_t)
        have hzc_sec : z ∈ hT.sector r c := (IsTree.mem_subtreeVertexFinset_iff hT).mp hzc
        have haz_anc : hT.IsAncestor r a z := by
          rcases hTrem.ancestor_or_ancestor haz with h | h
          · exact h
          · exact absurd (Finset.mem_biUnion.mpr ⟨c, hc_t,
              (IsTree.mem_subtreeVertexFinset_iff hT).mpr (hT.isAncestor_trans hzc_sec h)⟩) ha
        refine ⟨?_, haz_anc⟩
        have hvz : hT.IsAncestor r v z := hT.isAncestor_trans hvc.isAncestor hzc_sec
        rcases IsTree.isAncestor_or_isAncestor_of_isAncestor hT haz_anc hvz with h | h
        · exact h
        · by_cases hav_eq : a = v
          · exact hav_eq ▸ hT.isAncestor_refl r v
          · obtain ⟨c', ⟨hvc', hac'⟩, -⟩ :=
              (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := v) (v := a)).mp ⟨h, hav_eq⟩
            have hzc' : z ∈ hT.sector r c' := hT.isAncestor_trans hac' haz_anc
            have hc_eq : c' = c := by
              by_contra hne
              exact Set.disjoint_left.mp
                (hT.disjoint_sector_of_isChild_ne hvc' hvc hne) hzc' hzc_sec
            exact absurd (Finset.mem_biUnion.mpr ⟨c, hc_t,
              (IsTree.mem_subtreeVertexFinset_iff hT).mpr (hc_eq ▸ hac')⟩) ha

/-- Real-premise variant of `PaperLib.SimpleGraph.exists_isCycle_of_le_card_vertexBoundary`
matching the half-threshold `(k : ℝ) / 2 ≤ (W.card : ℝ) ∧ W.card ≤ k`. -/
theorem exists_isCycle_of_le_card_vertexBoundary_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) (hcard : k < Fintype.card V)
    (hbd : ∀ W : Finset V,
      (k : ℝ) / 2 ≤ (W.card : ℝ) ∧ W.card ≤ k → t ≤ (vertexBoundary G W).card) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ t + 1 ≤ c.length := by
  refine exists_isCycle_of_le_card_vertexBoundary hk ht hcard fun W ⟨h1, h2⟩ ↦ ?_
  refine hbd W ⟨?_, h2⟩
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (by omega : k ≤ W.card * 2)

/-- `SimpleCycle` form of `PaperLib.SimpleGraph.exists_isCycle_of_le_card_vertexBoundary`. -/
theorem exists_simpleCycle_of_le_card_vertexBoundary {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) (hcard : k < Fintype.card V)
    (hbd : ∀ W : Finset V, k ≤ 2 * W.card ∧ W.card ≤ k → t ≤ (vertexBoundary G W).card) :
    ∃ γ : SimpleCycle G, t + 1 ≤ γ.length := by
  obtain ⟨_, c, hc, hlen⟩ := exists_isCycle_of_le_card_vertexBoundary hk ht hcard hbd
  exact ⟨SimpleCycle.ofWalk c hc, by simpa [SimpleCycle.length_ofWalk] using hlen⟩

/-- `SimpleCycle` form of `PaperLib.SimpleGraph.exists_isCycle_of_le_card_vertexBoundary_real`. -/
theorem exists_simpleCycle_of_le_card_vertexBoundary_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k t : ℕ} (hk : 1 ≤ k) (ht : 2 ≤ t) (hcard : k < Fintype.card V)
    (hbd : ∀ W : Finset V,
      (k : ℝ) / 2 ≤ (W.card : ℝ) ∧ W.card ≤ k → t ≤ (vertexBoundary G W).card) :
    ∃ γ : SimpleCycle G, t + 1 ≤ γ.length := by
  obtain ⟨_, c, hc, hlen⟩ := exists_isCycle_of_le_card_vertexBoundary_real hk ht hcard hbd
  exact ⟨SimpleCycle.ofWalk c hc, by simpa [SimpleCycle.length_ofWalk] using hlen⟩

end CycleExpander

/-! ### 4. Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

/- Positive witness on `K_5 = (⊤ : SimpleGraph (Fin 5))` with `k = 2` and `t = 3`: every subset
of size `1` or `2` has vertex boundary of size `5 - W.card ≥ 3`, yielding an unoriented simple
cycle of length at least `4`. -/
example :
    ∃ γ : SimpleCycle (⊤ : SimpleGraph (Fin 5)), 4 ≤ γ.length := by
  refine exists_simpleCycle_of_le_card_vertexBoundary (k := 2) (t := 3)
    (by decide) (by decide) (by decide) fun W ⟨h1, h2⟩ ↦ ?_
  have hne : W.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u, huW⟩ := hne
  have hsub : Wᶜ ⊆ vertexBoundary (⊤ : SimpleGraph (Fin 5)) W := by
    intro v hv
    rw [Finset.mem_compl] at hv
    rw [mem_vertexBoundary_iff]
    exact ⟨hv, u, huW, fun heq ↦ hv (heq ▸ huW)⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl, Fintype.card_fin] at hle
  omega

/- Positive witness on the `5`-cycle `cycleGraph 5` with `k = 2` and `t = 2`: every subset of
size `1` or `2` has vertex boundary of size at least `2`, yielding a simple cycle of length at
least `3`. -/
example :
    ∃ (u : Fin 5) (c : (cycleGraph 5).Walk u u), c.IsCycle ∧ 3 ≤ c.length := by
  refine exists_isCycle_of_le_card_vertexBoundary_real (k := 2) (t := 2)
    (by decide) (by decide) (by decide) fun W ⟨h1, h2⟩ ↦ ?_
  have h1' : 1 ≤ W.card := by
    have : (1 : ℝ) ≤ (W.card : ℝ) := by linarith
    exact_mod_cast this
  rcases (by omega : W.card = 1 ∨ W.card = 2) with hcard1 | hcard2
  · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard1
    have hsub : (cycleGraph 5).neighborFinset u ⊆ vertexBoundary (cycleGraph 5) {u} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      rw [mem_vertexBoundary_iff]
      exact ⟨by simpa using hx.ne', u, Finset.mem_singleton_self u, hx⟩
    have hdeg : ((cycleGraph 5).neighborFinset u).card = 2 := by
      rw [card_neighborFinset_eq_degree]
      exact cycleGraph_degree_three_le (n := 2)
    exact hdeg ▸ Finset.card_le_card hsub
  · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hcard2
    by_cases hadj : (cycleGraph 5).Adj u v
    · have hpair : ∀ x : Fin 5, 2 ≤ (vertexBoundary (cycleGraph 5) {x, x + 1}).card := by
        intro x
        have hsub : {x - 1, x + 2} ⊆ vertexBoundary (cycleGraph 5) {x, x + 1} := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rw [mem_vertexBoundary_iff]
          rcases hy with rfl | rfl
          · refine ⟨?_, x, Finset.mem_insert_self x _, ?_⟩
            · fin_cases x <;> decide
            · simp [cycleGraph_adj]
          · refine ⟨?_, x + 1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩
            · fin_cases x <;> decide
            · fin_cases x <;> decide
        have hne_pair : x - 1 ≠ x + 2 := by fin_cases x <;> decide
        have hcard_pair : ({x - 1, x + 2} : Finset (Fin 5)).card = 2 := Finset.card_pair hne_pair
        exact hcard_pair ▸ Finset.card_le_card hsub
      rcases (cycleGraph_adj.mp hadj) with hsub1 | hsub1
      · have heq : u = v + 1 := by rw [eq_add_of_sub_eq hsub1, add_comm]
        have hset : ({u, v} : Finset (Fin 5)) = {v, v + 1} := by rw [heq, Finset.pair_comm]
        rw [hset]
        exact hpair v
      · have heq : v = u + 1 := by rw [eq_add_of_sub_eq hsub1, add_comm]
        rw [heq]
        exact hpair u
    · have hsub : (cycleGraph 5).neighborFinset u ⊆ vertexBoundary (cycleGraph 5) {u, v} := by
        intro x hx
        rw [mem_neighborFinset] at hx
        rw [mem_vertexBoundary_iff]
        refine ⟨?_, u, Finset.mem_insert_self u _, hx⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx.ne', fun hxv ↦ hadj (hxv ▸ hx)⟩
      have hdeg : ((cycleGraph 5).neighborFinset u).card = 2 := by
        rw [card_neighborFinset_eq_degree]
        exact cycleGraph_degree_three_le (n := 2)
      exact hdeg ▸ Finset.card_le_card hsub

/-- Sharpness witness for `2 ≤ t`: the `3`-vertex path `pathGraph 3` satisfies `1 ≤ 2 < 3`, and
every subset `W` with `2 ≤ 2 * W.card ∧ W.card ≤ 2` has exterior boundary of cardinality at least
`1`, yet `pathGraph 3` is acyclic. -/
theorem pathGraph_three_vertexBoundary_ge_one_and_isAcyclic :
    (∀ W : Finset (Fin 3),
      2 ≤ 2 * W.card ∧ W.card ≤ 2 → 1 ≤ (vertexBoundary (pathGraph 3) W).card) ∧
      (pathGraph 3).IsAcyclic := by
  refine ⟨fun W ⟨h1, h2⟩ ↦ ?_, isAcyclic_pathGraph 3⟩
  have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
  have hWc_ne : Wᶜ.Nonempty := by
    rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]
    omega
  obtain ⟨u, hu⟩ := hW_ne
  obtain ⟨v, hv⟩ := hWc_ne
  obtain ⟨p⟩ := (connected_pathGraph_add_one 2) u v
  obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart (W : Set (Fin 3)) hu (by simpa using hv)
  have hmem : d.snd ∈ vertexBoundary (pathGraph 3) W :=
    mem_vertexBoundary_iff.mpr ⟨hd2, d.fst, hd1, d.adj⟩
  exact Finset.card_pos.mpr ⟨d.snd, hmem⟩

/-- Sharpness witness for `k < Fintype.card V`: on `pathGraph 3` with `k = 7` and `t = 2`, the
expansion premise holds vacuously for all `W : Finset (Fin 3)`, yet `pathGraph 3` is acyclic. -/
theorem pathGraph_three_vacuous_large_k_and_isAcyclic :
    (∀ W : Finset (Fin 3),
      7 ≤ 2 * W.card ∧ W.card ≤ 7 → 2 ≤ (vertexBoundary (pathGraph 3) W).card) ∧
      (pathGraph 3).IsAcyclic := by
  refine ⟨fun W ⟨h1, _⟩ ↦ ?_, isAcyclic_pathGraph 3⟩
  have hle : W.card ≤ 3 := by simpa using Finset.card_le_univ W
  omega

/-- Disjoint union `K_3 ⊔ K_3` on `Fin 2 × Fin 3` used as a sharpness witness when the
vertex-boundary lower bound fails on a component of size `k = 3`. -/
def twoTrianglesGraph : SimpleGraph (Fin 2 × Fin 3) where
  Adj x y := x.1 = y.1 ∧ x.2 ≠ y.2
  symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩

theorem twoTrianglesGraph_def :
    twoTrianglesGraph =
      { Adj := fun x y ↦ x.1 = y.1 ∧ x.2 ≠ y.2
        symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
        loopless := ⟨fun _ ⟨_, h2⟩ ↦ h2 rfl⟩ } := by rfl

@[simp, grind =]
theorem twoTrianglesGraph_adj {x y : Fin 2 × Fin 3} :
    twoTrianglesGraph.Adj x y ↔ x.1 = y.1 ∧ x.2 ≠ y.2 := by rfl

private lemma fst_eq_of_mem_support_twoTrianglesGraph {x y z : Fin 2 × Fin 3}
    (p : twoTrianglesGraph.Walk x y) (hz : z ∈ p.support) : z.1 = x.1 := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton] at hz
    exact congrArg Prod.fst hz
  | @cons a b c hab q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · rfl
    · exact (ih hzq).trans (twoTrianglesGraph_adj.mp hab).1.symm

/-- Sharpness witness for the expansion condition (`k = 3`, `t = 3`, `Fintype.card = 6`): the
disjoint union `twoTrianglesGraph` contains a `3`-element subset `{0} × Fin 3` with empty boundary
and admits no simple cycle of length at least `t + 1 = 4`. -/
theorem twoTrianglesGraph_no_cycle_ge_four :
    (∃ W : Finset (Fin 2 × Fin 3),
      3 ≤ 2 * W.card ∧ W.card ≤ 3 ∧ (vertexBoundary twoTrianglesGraph W).card = 0) ∧
      ∀ (u : Fin 2 × Fin 3) (c : twoTrianglesGraph.Walk u u), c.IsCycle → c.length ≤ 3 := by
  refine ⟨⟨Finset.univ.filter (fun x ↦ x.1 = 0), ?_, ?_, ?_⟩, ?_⟩
  · have hcard : (Finset.univ.filter (fun x : Fin 2 × Fin 3 ↦ x.1 = 0)).card = 3 := by decide
    omega
  · have hcard : (Finset.univ.filter (fun x : Fin 2 × Fin 3 ↦ x.1 = 0)).card = 3 := by decide
    omega
  · rw [vertexBoundary_eq_empty_of_forall_adj_mem, Finset.card_empty]
    intro x hx y hxy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (twoTrianglesGraph_adj.mp hxy).1.symm.trans hx
  · intro u c hc
    have htail_len : c.support.tail.length ≤ 3 := by
      have hcard_le : c.support.tail.toFinset.card ≤ 3 := by
        have h3 : (Finset.univ : Finset (Fin 3)).card = 3 := Fintype.card_fin 3
        refine (Finset.card_le_card_of_injOn Prod.snd
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
          fun a ha b hb heq ↦ ?_).trans_eq h3
        rw [Finset.mem_coe, List.mem_toFinset] at ha hb
        have ha1 : a.1 = u.1 :=
          fst_eq_of_mem_support_twoTrianglesGraph c (List.mem_of_mem_tail ha)
        have hb1 : b.1 = u.1 :=
          fst_eq_of_mem_support_twoTrianglesGraph c (List.mem_of_mem_tail hb)
        exact Prod.ext (ha1.trans hb1.symm) heq
      rwa [List.toFinset_card_of_nodup hc.support_nodup] at hcard_le
    rwa [List.length_tail, c.length_support, Nat.add_sub_cancel] at htail_len

end Witnesses

end PaperLib.SimpleGraph
