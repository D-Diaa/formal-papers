module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-!
# Layered Tree Decompositions of Simple Graphs

This module defines layered tree decompositions (`PaperLib.SimpleGraph.LayeredTreeDecomp`) and
proves under standard Lean axioms their closure under spanning subgraphs, graph isomorphisms,
cut-vertex gluing (`1`-sums with layer shifting), vertex-disjoint unions, and conversion to rooted
rose-tree decompositions (`PaperLib.SimpleGraph.BagRoseTree`).

## Main definitions

* `PaperLib.SimpleGraph.LayeredTreeDecomp`: a tree decomposition `(tree, bag)` of a simple graph
  `G` paired with a vertex layering `layer : V → ℕ` such that adjacent vertices lie in layers
  differing by at most `1` and each bag intersects each layer in at most `w` vertices.
* `PaperLib.SimpleGraph.BagRoseTree`: inductive rose tree carrying finite vertex bags together
  with `BagRoseTree.union`, `BagRoseTree.rootBag`, `BagRoseTree.AllNodes`, and
  `BagRoseTree.IsTreeDecomp`.

## Main results

* `PaperLib.SimpleGraph.LayeredTreeDecomp.ofLe`: spanning subgraphs inherit layered tree
  decompositions with unchanged layered width.
* `PaperLib.SimpleGraph.LayeredTreeDecomp.ofIso`: graph-isomorphism transport.
* `PaperLib.SimpleGraph.LayeredTreeDecomp.ofCardLeTwo`: base case for graphs on at most `2`
  vertices rooted at a prescribed vertex at layer `0`.
* `PaperLib.SimpleGraph.LayeredTreeDecomp.glueAtVertex`: `1`-sum gluing across a cut vertex
  with automatic layer shifting.
* `PaperLib.SimpleGraph.LayeredTreeDecomp.disjointUnion`: combining layered tree decompositions
  across vertex-disjoint subgraphs.
* `PaperLib.SimpleGraph.LayeredTreeDecomp.exists_bagRoseTree`: every finite layered tree
  decomposition converts to a valid `BagRoseTree` covering `Finset.univ`.

## References

* V. Dujmović, P. Morin, and D. R. Wood, "Layered Separators in Minor-Closed Graph Classes with
  Applications", *J. Combin. Theory Ser. B* **127** (2017), 111–147,
  `doi:10.1016/j.jctb.2017.05.006`.
-/

public section

namespace PaperLib.SimpleGraph

/-- A layered tree decomposition of a simple graph `G` of layered width at most `w` consists of a
tree `tree` on an index type `ι`, a family of vertex bags `bag : ι → Set V` covering all vertices
and edges with the running intersection property, and a layering `layer : V → ℕ` such that edges
cross at most one layer and each bag contains at most `w` vertices per layer. -/
structure LayeredTreeDecomp {V : Type*} (G : _root_.SimpleGraph V) (ι : Type*) (w : ℕ) where
  /-- Underlying decomposition tree. -/
  tree : _root_.SimpleGraph ι
  /-- The decomposition graph is a tree. -/
  isTree : tree.IsTree
  /-- Vertex bags indexed by tree nodes. -/
  bag : ι → Set V
  /-- Layer assignment of vertices. -/
  layer : V → ℕ
  /-- Every edge connects vertices whose layers differ by at most `1`. -/
  adj_layer : ∀ ⦃u v : V⦄, G.Adj u v → layer u ≤ layer v + 1 ∧ layer v ≤ layer u + 1
  /-- Every vertex belongs to at least one bag. -/
  cover_vert : ∀ v : V, ∃ t : ι, v ∈ bag t
  /-- Every edge has both endpoints in a common bag. -/
  cover_edge : ∀ ⦃u v : V⦄, G.Adj u v → ∃ t : ι, u ∈ bag t ∧ v ∈ bag t
  /-- Running intersection: the nodes containing any fixed vertex induce a connected subtree. -/
  running_inter : ∀ v : V, (tree.induce {t : ι | v ∈ bag t}).Preconnected
  /-- Every bag contains at most `w` vertices in any single layer. -/
  layered_width : ∀ (t : ι) (ℓ : ℕ), ({v : V | v ∈ bag t ∧ layer v = ℓ}).ncard ≤ w

namespace LayeredTreeDecomp

/-- Every spanning subgraph `G ≤ H` inherits a layered tree decomposition of `H` with the same
layered width and layering. -/
def ofLe {V ι : Type*} {G H : _root_.SimpleGraph V} {w : ℕ} (hle : G ≤ H)
    (D : LayeredTreeDecomp H ι w) : LayeredTreeDecomp G ι w where
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  layer := D.layer
  adj_layer := fun _ _ h ↦ D.adj_layer (hle h)
  cover_vert := D.cover_vert
  cover_edge := fun _ _ h ↦ D.cover_edge (hle h)
  running_inter := D.running_inter
  layered_width := D.layered_width

/-- `ofLe` preserves the vertex layering. -/
@[simp]
theorem ofLe_layer {V ι : Type*} {G H : _root_.SimpleGraph V} {w : ℕ} (hle : G ≤ H)
    (D : LayeredTreeDecomp H ι w) (v : V) : (D.ofLe hle).layer v = D.layer v := by rfl

/-- Widen the layered-width upper bound of a layered tree decomposition. -/
def mono {V ι : Type*} {G : _root_.SimpleGraph V} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂)
    (D : LayeredTreeDecomp G ι w₁) : LayeredTreeDecomp G ι w₂ where
  tree := D.tree
  isTree := D.isTree
  bag := D.bag
  layer := D.layer
  adj_layer := D.adj_layer
  cover_vert := D.cover_vert
  cover_edge := D.cover_edge
  running_inter := D.running_inter
  layered_width := fun t ℓ ↦ (D.layered_width t ℓ).trans hw

/-- `mono` preserves the vertex layering. -/
@[simp]
theorem mono_layer {V ι : Type*} {G : _root_.SimpleGraph V} {w₁ w₂ : ℕ} (hw : w₁ ≤ w₂)
    (D : LayeredTreeDecomp G ι w₁) (v : V) : (D.mono hw).layer v = D.layer v := by rfl

/-- Transport a layered tree decomposition along a graph isomorphism `G ≃g H`. -/
def ofIso {V W ι : Type*} {G : _root_.SimpleGraph V} {H : _root_.SimpleGraph W} {w : ℕ}
    (e : G ≃g H) (D : LayeredTreeDecomp G ι w) : LayeredTreeDecomp H ι w where
  tree := D.tree
  isTree := D.isTree
  bag t := e '' D.bag t
  layer y := D.layer (e.symm y)
  adj_layer := fun u v h ↦ D.adj_layer (e.symm.map_adj_iff.mpr h)
  cover_vert := fun y ↦ by
    obtain ⟨t, ht⟩ := D.cover_vert (e.symm y)
    exact ⟨t, e.symm y, ht, e.apply_symm_apply y⟩
  cover_edge := fun u v h ↦ by
    obtain ⟨t, hu, hv⟩ := D.cover_edge (e.symm.map_adj_iff.mpr h)
    exact ⟨t, ⟨e.symm u, hu, e.apply_symm_apply u⟩, ⟨e.symm v, hv, e.apply_symm_apply v⟩⟩
  running_inter := fun y ↦ by
    have hset : {t : ι | y ∈ e '' D.bag t} = {t : ι | e.symm y ∈ D.bag t} := by
      ext t
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa using hx,
        fun hx ↦ ⟨e.symm y, hx, e.apply_symm_apply y⟩⟩
    rw [hset]
    exact D.running_inter (e.symm y)
  layered_width := fun t ℓ ↦ by
    have hset : {y : W | y ∈ e '' D.bag t ∧ D.layer (e.symm y) = ℓ} =
        e '' {x : V | x ∈ D.bag t ∧ D.layer x = ℓ} := by
      ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hl⟩
        exact ⟨x, ⟨hx, by simpa using hl⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hl⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, by simpa using hl⟩
    rw [hset, Set.ncard_image_of_injective _ e.injective]
    exact D.layered_width t ℓ

/-- Trivial layered tree decomposition of layered width `1` on a subsingleton or 2-vertex graph
rooted at a chosen vertex `r` with `layer r = 0`. -/
noncomputable def ofCardLeTwo {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hcard : Nat.card V ≤ 2) (r : V) : LayeredTreeDecomp G PUnit 1 := by
  classical
  refine
    { tree := (⊥ : _root_.SimpleGraph PUnit)
      isTree := ⟨⟨fun a b ↦ by cases a; cases b; exact .refl _⟩, fun v p hp ↦ by
        cases p with
        | nil => exact hp.ne_nil rfl
        | cons h _ => cases h⟩
      bag := fun _ ↦ Set.univ
      layer := fun v ↦ if v = r then 0 else 1
      adj_layer := fun u v _ ↦ by split_ifs <;> omega
      cover_vert := fun _ ↦ ⟨PUnit.unit, Set.mem_univ _⟩
      cover_edge := fun _ _ _ ↦ ⟨PUnit.unit, Set.mem_univ _, Set.mem_univ _⟩
      running_inter := fun _ a b ↦ by
        rcases a with ⟨⟨⟩, _⟩; rcases b with ⟨⟨⟩, _⟩; exact .refl _
      layered_width := fun _ ℓ ↦ ?_ }
  by_cases h0 : ℓ = 0
  · subst h0
    have hsub : {v : V | v ∈ (Set.univ : Set V) ∧ (if v = r then 0 else 1) = 0} ⊆ {r} := by
      intro v ⟨_, hv⟩
      by_cases hvr : v = r
      · exact hvr
      · simp [hvr] at hv
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton r)).trans (by simp)
  · by_cases h1 : ℓ = 1
    · subst h1
      have hsub : {v : V | v ∈ (Set.univ : Set V) ∧ (if v = r then 0 else 1) = 1} ⊆ ({r}ᶜ) := by
        intro v ⟨_, hv⟩ hvr
        simp [Set.mem_singleton_iff.mp hvr] at hv
      have hle : ({r}ᶜ : Set V).ncard ≤ 1 := by
        have hsum : ({r} : Set V).ncard + ({r}ᶜ : Set V).ncard = Nat.card V := by
          rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite _) (Set.toFinite _),
            Set.union_compl_self, Set.ncard_univ]
        rw [Set.ncard_singleton] at hsum
        omega
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans hle
    · have hemp : {v : V | v ∈ (Set.univ : Set V) ∧ (if v = r then 0 else 1) = ℓ} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Set.mem_empty_iff_false,
          iff_false]
        split_ifs <;> omega
      rw [hemp]; simp

/-- The root vertex `r` has layer `0` in `ofCardLeTwo`. -/
theorem ofCardLeTwo_layer_root {V : Type*} [Finite V] (G : _root_.SimpleGraph V)
    (hcard : Nat.card V ≤ 2) (r : V) : (ofCardLeTwo G hcard r).layer r = 0 := by
  classical
  simp [ofCardLeTwo]

/-- Tree obtained by joining two disjoint trees `T₁` and `T₂` with a single bridge edge between
`t₁ : ι₁` and `t₂ : ι₂`. -/
private def bridgeTree {ι₁ ι₂ : Type*} (T₁ : _root_.SimpleGraph ι₁) (T₂ : _root_.SimpleGraph ι₂)
    (t₁ : ι₁) (t₂ : ι₂) : _root_.SimpleGraph (ι₁ ⊕ ι₂) where
  Adj
    | Sum.inl a, Sum.inl b => T₁.Adj a b
    | Sum.inr a, Sum.inr b => T₂.Adj a b
    | Sum.inl a, Sum.inr b => a = t₁ ∧ b = t₂
    | Sum.inr a, Sum.inl b => a = t₂ ∧ b = t₁
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact h.symm
    · exact ⟨h.2, h.1⟩
    · exact ⟨h.2, h.1⟩
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact T₁.loopless.irrefl a h
    · exact T₂.loopless.irrefl a h⟩

private lemma bridgeTree_isTree {ι₁ ι₂ : Type*} {T₁ : _root_.SimpleGraph ι₁}
    {T₂ : _root_.SimpleGraph ι₂} (h₁ : T₁.IsTree) (h₂ : T₂.IsTree) (t₁ : ι₁) (t₂ : ι₂) :
    (bridgeTree T₁ T₂ t₁ t₂).IsTree := by
  classical
  let B := bridgeTree T₁ T₂ t₁ t₂
  let emb₁ : T₁ →g B := ⟨Sum.inl, fun h ↦ h⟩
  let emb₂ : T₂ →g B := ⟨Sum.inr, fun h ↦ h⟩
  have hbridge : B.Adj (Sum.inl t₁) (Sum.inr t₂) := ⟨rfl, rfl⟩
  have : Nonempty (ι₁ ⊕ ι₂) := ⟨Sum.inl t₁⟩
  have hconn : B.Connected := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with x | x <;> rcases y with y | y
    · exact (h₁.connected.preconnected x y).map emb₁
    · exact ((h₁.connected.preconnected x t₁).map emb₁).trans
        (hbridge.reachable.trans ((h₂.connected.preconnected t₂ y).map emb₂))
    · exact ((h₂.connected.preconnected x t₂).map emb₂).trans
        (hbridge.symm.reachable.trans ((h₁.connected.preconnected t₁ y).map emb₁))
    · exact (h₂.connected.preconnected x y).map emb₂
  refine ⟨hconn, ?_⟩
  intro v p hp
  have hnot_cross : ∀ {u w : ι₁ ⊕ ι₂} (q : B.Walk u w), q.IsTrail →
      (∀ z ∈ q.support, ∃ a, z = Sum.inl a) ∨
      (∀ z ∈ q.support, ∃ b, z = Sum.inr b) ∨
      s(Sum.inl t₁, Sum.inr t₂) ∈ q.edges := by
    intro u w q
    induction q with
    | @nil u =>
      intro _
      rcases u with a | b
      · exact Or.inl (fun z hz ↦ ⟨a, by simpa using hz⟩)
      · exact Or.inr (Or.inl (fun z hz ↦ ⟨b, by simpa using hz⟩))
    | @cons x y z hxy rest ih =>
      intro htr
      rcases x with a | a <;> rcases y with b | b
      · rcases ih htr.of_cons with hL | hR | hE
        · exact Or.inl (fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨a, rfl⟩
            · exact hL w hw')
        · obtain ⟨c, hc⟩ := hR (Sum.inl b) rest.start_mem_support; cases hc
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hE))
      · obtain ⟨rfl, rfl⟩ := hxy
        exact Or.inr (Or.inr List.mem_cons_self)
      · obtain ⟨rfl, rfl⟩ := hxy
        exact Or.inr (Or.inr (by rw [Sym2.eq_swap]; exact List.mem_cons_self))
      · rcases ih htr.of_cons with hL | hR | hE
        · obtain ⟨c, hc⟩ := hL (Sum.inr b) rest.start_mem_support; cases hc
        · exact Or.inr (Or.inl (fun w hw ↦ by
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact ⟨a, rfl⟩
            · exact hR w hw'))
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ hE))
  have hcount_cross : ∀ {u w : ι₁ ⊕ ι₂} (q : B.Walk u w),
      (∀ a, u = Sum.inl a → ∀ b, w = Sum.inl b →
        (q.edges.count s(Sum.inl t₁, Sum.inr t₂)) % 2 = 0) ∧
      (∀ a, u = Sum.inr a → ∀ b, w = Sum.inr b →
        (q.edges.count s(Sum.inl t₁, Sum.inr t₂)) % 2 = 0) ∧
      (∀ a, u = Sum.inl a → ∀ b, w = Sum.inr b →
        (q.edges.count s(Sum.inl t₁, Sum.inr t₂)) % 2 = 1) ∧
      (∀ a, u = Sum.inr a → ∀ b, w = Sum.inl b →
        (q.edges.count s(Sum.inl t₁, Sum.inr t₂)) % 2 = 1) := by
    intro u w q
    induction q with
    | nil =>
      refine ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp,
        fun _ h1 _ h2 ↦ (by cases h1.symm.trans h2),
        fun _ h1 _ h2 ↦ (by cases h1.symm.trans h2)⟩
    | @cons x y z hxy rest ih =>
      rcases ih with ⟨hLL, hRR, hLR, hRL⟩
      rcases x with a | a <;> rcases y with b | b
      · have hc : (_root_.SimpleGraph.Walk.cons hxy rest).edges.count s(Sum.inl t₁, Sum.inr t₂) =
            rest.edges.count s(Sum.inl t₁, Sum.inr t₂) := by
          simp [_root_.SimpleGraph.Walk.edges_cons]
        refine ⟨fun _ _ c h3 ↦ (by rw [hc]; exact hLL b rfl c h3),
          fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; exact hLR b rfl c h3),
          fun _ h1 _ _ ↦ (by cases h1)⟩
      · have ha : a = t₁ := hxy.1
        have hb : b = t₂ := hxy.2
        have hc : (_root_.SimpleGraph.Walk.cons hxy rest).edges.count s(Sum.inl t₁, Sum.inr t₂) =
            rest.edges.count s(Sum.inl t₁, Sum.inr t₂) + 1 := by
          simp [_root_.SimpleGraph.Walk.edges_cons, ha, hb]
        refine ⟨fun _ _ c h3 ↦ (by rw [hc]; have := hRL t₂ (hb ▸ rfl) c h3; omega),
          fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; have := hRR t₂ (hb ▸ rfl) c h3; omega),
          fun _ h1 _ _ ↦ (by cases h1)⟩
      · have ha : a = t₂ := hxy.1
        have hb : b = t₁ := hxy.2
        have hc : (_root_.SimpleGraph.Walk.cons hxy rest).edges.count s(Sum.inl t₁, Sum.inr t₂) =
            rest.edges.count s(Sum.inl t₁, Sum.inr t₂) + 1 := by
          simp [_root_.SimpleGraph.Walk.edges_cons, ha, hb, Sym2.eq_swap]
        refine ⟨fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; have := hLR t₁ (hb ▸ rfl) c h3; omega),
          fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; have := hLL t₁ (hb ▸ rfl) c h3; omega)⟩
      · have hc : (_root_.SimpleGraph.Walk.cons hxy rest).edges.count s(Sum.inl t₁, Sum.inr t₂) =
            rest.edges.count s(Sum.inl t₁, Sum.inr t₂) := by
          simp [_root_.SimpleGraph.Walk.edges_cons]
        refine ⟨fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; exact hRR b rfl c h3),
          fun _ h1 _ _ ↦ (by cases h1),
          fun _ _ c h3 ↦ (by rw [hc]; exact hRL b rfl c h3)⟩
  rcases hnot_cross p hp.isTrail with hL | hR | hE
  · have hlift : ∀ {u w : ι₁ ⊕ ι₂} (q : B.Walk u w) (a b : ι₁), u = Sum.inl a → w = Sum.inl b →
        (∀ z ∈ q.support, ∃ c, z = Sum.inl c) →
        ∃ q' : T₁.Walk a b, q'.support.map Sum.inl = q.support ∧
          q'.edges.map (Sym2.map Sum.inl) = q.edges := by
      intro u w q
      induction q with
      | nil =>
        intro a b h1 h2 _; subst h1
        have hab : a = b := Sum.inl.inj h2; subst hab
        exact ⟨.nil, rfl, rfl⟩
      | @cons x y z hxy rest ih =>
        intro a b h1 h2 hall; subst h1; subst h2
        obtain ⟨c, rfl⟩ := hall y (List.mem_cons_of_mem _ rest.start_mem_support)
        obtain ⟨q', hsup, hedg⟩ := ih c b rfl rfl (fun w hw ↦ hall w (List.mem_cons_of_mem _ hw))
        have hxy' : T₁.Adj a c := hxy
        refine ⟨.cons hxy' q', ?_, ?_⟩
        · rw [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_cons,
            List.map_cons, hsup]
        · rw [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_cons,
            List.map_cons, hedg]; rfl
    obtain ⟨a, rfl⟩ := hL v p.start_mem_support
    obtain ⟨p', hsup, hedg⟩ := hlift p a a rfl rfl hL
    have hne : p' ≠ .nil := fun h ↦ hp.ne_nil (by
      have hlen := congrArg List.length hsup
      simp only [h, _root_.SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil,
        List.length_cons, List.length_nil] at hlen
      cases p with
      | nil => rfl
      | cons _ tl => simp at hlen)
    have hnd : p'.edges.Nodup := List.Nodup.of_map _ (hedg.symm ▸ hp.edges_nodup)
    have hsnd : p'.support.tail.Nodup := by
      have h1 := hp.support_nodup
      rw [← hsup, ← List.map_tail] at h1
      exact List.Nodup.of_map _ h1
    exact h₁.isAcyclic p' ⟨⟨⟨hnd⟩, hne⟩, hsnd⟩
  · have hlift : ∀ {u w : ι₁ ⊕ ι₂} (q : B.Walk u w) (a b : ι₂), u = Sum.inr a → w = Sum.inr b →
        (∀ z ∈ q.support, ∃ c, z = Sum.inr c) →
        ∃ q' : T₂.Walk a b, q'.support.map Sum.inr = q.support ∧
          q'.edges.map (Sym2.map Sum.inr) = q.edges := by
      intro u w q
      induction q with
      | nil =>
        intro a b h1 h2 _; subst h1
        have hab : a = b := Sum.inr.inj h2; subst hab
        exact ⟨.nil, rfl, rfl⟩
      | @cons x y z hxy rest ih =>
        intro a b h1 h2 hall; subst h1; subst h2
        obtain ⟨c, rfl⟩ := hall y (List.mem_cons_of_mem _ rest.start_mem_support)
        obtain ⟨q', hsup, hedg⟩ := ih c b rfl rfl (fun w hw ↦ hall w (List.mem_cons_of_mem _ hw))
        have hxy' : T₂.Adj a c := hxy
        refine ⟨.cons hxy' q', ?_, ?_⟩
        · rw [_root_.SimpleGraph.Walk.support_cons, _root_.SimpleGraph.Walk.support_cons,
            List.map_cons, hsup]
        · rw [_root_.SimpleGraph.Walk.edges_cons, _root_.SimpleGraph.Walk.edges_cons,
            List.map_cons, hedg]; rfl
    obtain ⟨a, rfl⟩ := hR v p.start_mem_support
    obtain ⟨p', hsup, hedg⟩ := hlift p a a rfl rfl hR
    have hne : p' ≠ .nil := fun h ↦ hp.ne_nil (by
      have hlen := congrArg List.length hsup
      simp only [h, _root_.SimpleGraph.Walk.support_nil, List.map_cons, List.map_nil,
        List.length_cons, List.length_nil] at hlen
      cases p with
      | nil => rfl
      | cons _ tl => simp at hlen)
    have hnd : p'.edges.Nodup := List.Nodup.of_map _ (hedg.symm ▸ hp.edges_nodup)
    have hsnd : p'.support.tail.Nodup := by
      have h1 := hp.support_nodup
      rw [← hsup, ← List.map_tail] at h1
      exact List.Nodup.of_map _ h1
    exact h₂.isAcyclic p' ⟨⟨⟨hnd⟩, hne⟩, hsnd⟩
  · have hcnt1 : p.edges.count s(Sum.inl t₁, Sum.inr t₂) = 1 :=
      List.count_eq_one_of_mem hp.edges_nodup hE
    have hmod : p.edges.count s(Sum.inl t₁, Sum.inr t₂) % 2 = 0 := by
      rcases v with a | a
      · exact (hcount_cross p).1 a rfl a rfl
      · exact (hcount_cross p).2.1 a rfl a rfl
    omega

/-- Glue layered tree decompositions of two subgraphs `G.induce V₁` and `G.induce V₂` across a
single cut vertex `w` (`V₁ ∩ V₂ = {w}`, `V₁ ∪ V₂ = univ`, no cross edges), shifting the layers of
`V₂` by `D₁.layer ⟨w, hw₁⟩` when `D₂.layer ⟨w, hw₂⟩ = 0`. -/
noncomputable def glueAtVertex {V ι₁ ι₂ : Type*} {G : _root_.SimpleGraph V} {w_width : ℕ}
    {V₁ V₂ : Set V} {w : V} (hw₁ : w ∈ V₁) (hw₂ : w ∈ V₂)
    (hcov : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno_cross : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂))
    (D₁ : LayeredTreeDecomp (G.induce V₁) ι₁ w_width)
    (D₂ : LayeredTreeDecomp (G.induce V₂) ι₂ w_width)
    (hroot₂ : D₂.layer ⟨w, hw₂⟩ = 0) :
    LayeredTreeDecomp G (ι₁ ⊕ ι₂) w_width := by
  classical
  let t₁ : ι₁ := (D₁.cover_vert ⟨w, hw₁⟩).choose
  have ht₁ : ⟨w, hw₁⟩ ∈ D₁.bag t₁ := (D₁.cover_vert ⟨w, hw₁⟩).choose_spec
  let t₂ : ι₂ := (D₂.cover_vert ⟨w, hw₂⟩).choose
  have ht₂ : ⟨w, hw₂⟩ ∈ D₂.bag t₂ := (D₂.cover_vert ⟨w, hw₂⟩).choose_spec
  let shift : ℕ := D₁.layer ⟨w, hw₁⟩
  let lay : V → ℕ := fun x ↦
    if hx : x ∈ V₁ then D₁.layer ⟨x, hx⟩
    else shift + D₂.layer ⟨x, (hcov ▸ Set.mem_univ x).resolve_left hx⟩
  have hlay₁ : ∀ x (hx : x ∈ V₁), lay x = D₁.layer ⟨x, hx⟩ := fun x hx ↦ by simp [lay, hx]
  have hlay₂ : ∀ x (hx : x ∈ V₂), lay x = shift + D₂.layer ⟨x, hx⟩ := fun x hx ↦ by
    by_cases hx1 : x ∈ V₁
    · have hxw : x = w := by
        have : x ∈ ({w} : Set V) := hinter ▸ ⟨hx1, hx⟩
        simpa using this
      subst hxw
      simp [lay, hx1, shift, hroot₂]
    · simp [lay, hx1]
  let B := bridgeTree D₁.tree D₂.tree t₁ t₂
  let bags : ι₁ ⊕ ι₂ → Set V := fun s ↦
    match s with
    | Sum.inl a => Subtype.val '' D₁.bag a
    | Sum.inr b => Subtype.val '' D₂.bag b
  refine
    { tree := B
      isTree := bridgeTree_isTree D₁.isTree D₂.isTree t₁ t₂
      bag := bags
      layer := lay
      adj_layer := fun u v huv ↦ by
        rcases hno_cross huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
        · rw [hlay₁ u hu1, hlay₁ v hv1]
          exact D₁.adj_layer (show (G.induce V₁).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from huv)
        · rw [hlay₂ u hu2, hlay₂ v hv2]
          have h := D₂.adj_layer (show (G.induce V₂).Adj ⟨u, hu2⟩ ⟨v, hv2⟩ from huv)
          omega
      cover_vert := fun v ↦ by
        rcases (hcov ▸ Set.mem_univ v) with hv1 | hv2
        · obtain ⟨a, ha⟩ := D₁.cover_vert ⟨v, hv1⟩
          exact ⟨Sum.inl a, ⟨v, hv1⟩, ha, rfl⟩
        · obtain ⟨b, hb⟩ := D₂.cover_vert ⟨v, hv2⟩
          exact ⟨Sum.inr b, ⟨v, hv2⟩, hb, rfl⟩
      cover_edge := fun u v huv ↦ by
        rcases hno_cross huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
        · obtain ⟨a, hu, hv⟩ := D₁.cover_edge (show (G.induce V₁).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from huv)
          exact ⟨Sum.inl a, ⟨⟨u, hu1⟩, hu, rfl⟩, ⟨⟨v, hv1⟩, hv, rfl⟩⟩
        · obtain ⟨b, hu, hv⟩ := D₂.cover_edge (show (G.induce V₂).Adj ⟨u, hu2⟩ ⟨v, hv2⟩ from huv)
          exact ⟨Sum.inr b, ⟨⟨u, hu2⟩, hu, rfl⟩, ⟨⟨v, hv2⟩, hv, rfl⟩⟩
      running_inter := fun v x y ↦ ?_
      layered_width := fun s ℓ ↦ ?_ }
  · have hmem₁ : ∀ a : ι₁, v ∈ bags (Sum.inl a) ↔ ∃ hv : v ∈ V₁, ⟨v, hv⟩ ∈ D₁.bag a := fun a ↦
      ⟨fun ⟨⟨u, hu⟩, hba, huv⟩ ↦ by subst huv; exact ⟨hu, hba⟩,
       fun ⟨hv, hba⟩ ↦ ⟨⟨v, hv⟩, hba, rfl⟩⟩
    have hmem₂ : ∀ b : ι₂, v ∈ bags (Sum.inr b) ↔ ∃ hv : v ∈ V₂, ⟨v, hv⟩ ∈ D₂.bag b := fun b ↦
      ⟨fun ⟨⟨u, hu⟩, hba, huv⟩ ↦ by subst huv; exact ⟨hu, hba⟩,
       fun ⟨hv, hba⟩ ↦ ⟨⟨v, hv⟩, hba, rfl⟩⟩
    let map₁ (hv : v ∈ V₁) :
        (D₁.tree.induce {a | ⟨v, hv⟩ ∈ D₁.bag a}) →g (B.induce {s | v ∈ bags s}) :=
      ⟨fun a ↦ ⟨Sum.inl a.1, (hmem₁ a.1).mpr ⟨hv, a.2⟩⟩, fun h ↦ h⟩
    let map₂ (hv : v ∈ V₂) :
        (D₂.tree.induce {b | ⟨v, hv⟩ ∈ D₂.bag b}) →g (B.induce {s | v ∈ bags s}) :=
      ⟨fun b ↦ ⟨Sum.inr b.1, (hmem₂ b.1).mpr ⟨hv, b.2⟩⟩, fun h ↦ h⟩
    rcases x with ⟨a | a, ha⟩ <;> rcases y with ⟨b | b, hb⟩
    · obtain ⟨hv, ha'⟩ := (hmem₁ a).mp ha
      obtain ⟨_, hb'⟩ := (hmem₁ b).mp hb
      exact (D₁.running_inter ⟨v, hv⟩ ⟨a, ha'⟩ ⟨b, hb'⟩).map (map₁ hv)
    · obtain ⟨hv1, ha'⟩ := (hmem₁ a).mp ha
      obtain ⟨hv2, hb'⟩ := (hmem₂ b).mp hb
      have hvw : v = w := by
        have : v ∈ ({w} : Set V) := hinter ▸ ⟨hv1, hv2⟩
        simpa using this
      subst hvw
      have h1 := (D₁.running_inter ⟨v, hv1⟩ ⟨a, ha'⟩ ⟨t₁, ht₁⟩).map (map₁ hv1)
      have h2 := (D₂.running_inter ⟨v, hv2⟩ ⟨t₂, ht₂⟩ ⟨b, hb'⟩).map (map₂ hv2)
      have hbr : (B.induce {s | v ∈ bags s}).Adj
          ⟨Sum.inl t₁, (hmem₁ t₁).mpr ⟨hv1, ht₁⟩⟩ ⟨Sum.inr t₂, (hmem₂ t₂).mpr ⟨hv2, ht₂⟩⟩ :=
        ⟨rfl, rfl⟩
      exact h1.trans (hbr.reachable.trans h2)
    · obtain ⟨hv2, ha'⟩ := (hmem₂ a).mp ha
      obtain ⟨hv1, hb'⟩ := (hmem₁ b).mp hb
      have hvw : v = w := by
        have : v ∈ ({w} : Set V) := hinter ▸ ⟨hv1, hv2⟩
        simpa using this
      subst hvw
      have h1 := (D₂.running_inter ⟨v, hv2⟩ ⟨a, ha'⟩ ⟨t₂, ht₂⟩).map (map₂ hv2)
      have h2 := (D₁.running_inter ⟨v, hv1⟩ ⟨t₁, ht₁⟩ ⟨b, hb'⟩).map (map₁ hv1)
      have hbr : (B.induce {s | v ∈ bags s}).Adj
          ⟨Sum.inr t₂, (hmem₂ t₂).mpr ⟨hv2, ht₂⟩⟩ ⟨Sum.inl t₁, (hmem₁ t₁).mpr ⟨hv1, ht₁⟩⟩ :=
        ⟨rfl, rfl⟩
      exact h1.trans (hbr.reachable.trans h2)
    · obtain ⟨hv, ha'⟩ := (hmem₂ a).mp ha
      obtain ⟨_, hb'⟩ := (hmem₂ b).mp hb
      exact (D₂.running_inter ⟨v, hv⟩ ⟨a, ha'⟩ ⟨b, hb'⟩).map (map₂ hv)
  · rcases s with a | b
    · have hset : {v : V | v ∈ bags (Sum.inl a) ∧ lay v = ℓ} =
          Subtype.val '' {u : V₁ | u ∈ D₁.bag a ∧ D₁.layer u = ℓ} := by
        ext v
        constructor
        · rintro ⟨⟨⟨u, hu⟩, hba, rfl⟩, hl⟩
          exact ⟨⟨u, hu⟩, ⟨hba, by rwa [hlay₁ u hu] at hl⟩, rfl⟩
        · rintro ⟨⟨u, hu⟩, ⟨hba, hl⟩, rfl⟩
          exact ⟨⟨⟨u, hu⟩, hba, rfl⟩, by rw [hlay₁ u hu, hl]⟩
      rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact D₁.layered_width a ℓ
    · by_cases hlt : ℓ < shift
      · have hemp : {v : V | v ∈ bags (Sum.inr b) ∧ lay v = ℓ} = ∅ := by
          ext v; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨⟨u, hu⟩, _, rfl⟩, hl⟩
          rw [hlay₂ u hu] at hl; omega
        rw [hemp]; simp
      · have hset : {v : V | v ∈ bags (Sum.inr b) ∧ lay v = ℓ} =
            Subtype.val '' {u : V₂ | u ∈ D₂.bag b ∧ D₂.layer u = ℓ - shift} := by
          ext v
          constructor
          · rintro ⟨⟨⟨u, hu⟩, hba, rfl⟩, hl⟩
            rw [hlay₂ u hu] at hl
            exact ⟨⟨u, hu⟩, ⟨hba, by omega⟩, rfl⟩
          · rintro ⟨⟨u, hu⟩, ⟨hba, hl⟩, rfl⟩
            exact ⟨⟨⟨u, hu⟩, hba, rfl⟩, by rw [hlay₂ u hu]; omega⟩
        rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
        exact D₂.layered_width b (ℓ - shift)

/-- The layer assignment of `glueAtVertex` agrees with `D₁.layer` on `V₁`. -/
theorem glueAtVertex_layer_left {V ι₁ ι₂ : Type*} {G : _root_.SimpleGraph V} {w_width : ℕ}
    {V₁ V₂ : Set V} {w : V} (hw₁ : w ∈ V₁) (hw₂ : w ∈ V₂)
    (hcov : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {w})
    (hno_cross : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂))
    (D₁ : LayeredTreeDecomp (G.induce V₁) ι₁ w_width)
    (D₂ : LayeredTreeDecomp (G.induce V₂) ι₂ w_width)
    (hroot₂ : D₂.layer ⟨w, hw₂⟩ = 0) {x : V} (hx : x ∈ V₁) :
    (glueAtVertex hw₁ hw₂ hcov hinter hno_cross D₁ D₂ hroot₂).layer x = D₁.layer ⟨x, hx⟩ := by
  classical
  simp [glueAtVertex, hx]

/-- Disjoint-union gluing of layered tree decompositions across two vertex-disjoint subgraphs
with no cross edges (preserving `layer` on `V₁` and `V₂`). -/
noncomputable def disjointUnion {V ι₁ ι₂ : Type*} {G : _root_.SimpleGraph V} {w : ℕ}
    {V₁ V₂ : Set V} (hcov : V₁ ∪ V₂ = Set.univ) (hdisj : Disjoint V₁ V₂)
    (hno_cross : ∀ ⦃u v : V⦄, G.Adj u v → (u ∈ V₁ ∧ v ∈ V₁) ∨ (u ∈ V₂ ∧ v ∈ V₂))
    (D₁ : LayeredTreeDecomp (G.induce V₁) ι₁ w)
    (D₂ : LayeredTreeDecomp (G.induce V₂) ι₂ w) :
    LayeredTreeDecomp G (ι₁ ⊕ ι₂) w := by
  classical
  let t₁ : ι₁ := D₁.isTree.connected.nonempty.some
  let t₂ : ι₂ := D₂.isTree.connected.nonempty.some
  let B := bridgeTree D₁.tree D₂.tree t₁ t₂
  let lay : V → ℕ := fun x ↦
    if hx : x ∈ V₁ then D₁.layer ⟨x, hx⟩
    else D₂.layer ⟨x, (hcov ▸ Set.mem_univ x).resolve_left hx⟩
  have hlay₁ : ∀ x (hx : x ∈ V₁), lay x = D₁.layer ⟨x, hx⟩ := fun x hx ↦ by simp [lay, hx]
  have hlay₂ : ∀ x (hx : x ∈ V₂), lay x = D₂.layer ⟨x, hx⟩ := fun x hx ↦ by
    have hnot : x ∉ V₁ := Set.disjoint_right.mp hdisj hx
    simp [lay, hnot]
  let bags : ι₁ ⊕ ι₂ → Set V := fun s ↦
    match s with
    | Sum.inl a => Subtype.val '' D₁.bag a
    | Sum.inr b => Subtype.val '' D₂.bag b
  refine
    { tree := B
      isTree := bridgeTree_isTree D₁.isTree D₂.isTree t₁ t₂
      bag := bags
      layer := lay
      adj_layer := fun u v huv ↦ by
        rcases hno_cross huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
        · rw [hlay₁ u hu1, hlay₁ v hv1]
          exact D₁.adj_layer (show (G.induce V₁).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from huv)
        · rw [hlay₂ u hu2, hlay₂ v hv2]
          exact D₂.adj_layer (show (G.induce V₂).Adj ⟨u, hu2⟩ ⟨v, hv2⟩ from huv)
      cover_vert := fun v ↦ by
        rcases (hcov ▸ Set.mem_univ v) with hv1 | hv2
        · obtain ⟨a, ha⟩ := D₁.cover_vert ⟨v, hv1⟩
          exact ⟨Sum.inl a, ⟨v, hv1⟩, ha, rfl⟩
        · obtain ⟨b, hb⟩ := D₂.cover_vert ⟨v, hv2⟩
          exact ⟨Sum.inr b, ⟨v, hv2⟩, hb, rfl⟩
      cover_edge := fun u v huv ↦ by
        rcases hno_cross huv with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
        · obtain ⟨a, hu, hv⟩ := D₁.cover_edge (show (G.induce V₁).Adj ⟨u, hu1⟩ ⟨v, hv1⟩ from huv)
          exact ⟨Sum.inl a, ⟨⟨u, hu1⟩, hu, rfl⟩, ⟨⟨v, hv1⟩, hv, rfl⟩⟩
        · obtain ⟨b, hu, hv⟩ := D₂.cover_edge (show (G.induce V₂).Adj ⟨u, hu2⟩ ⟨v, hv2⟩ from huv)
          exact ⟨Sum.inr b, ⟨⟨u, hu2⟩, hu, rfl⟩, ⟨⟨v, hv2⟩, hv, rfl⟩⟩
      running_inter := fun v x y ↦ ?_
      layered_width := fun s ℓ ↦ ?_ }
  · have hmem₁ : ∀ a : ι₁, v ∈ bags (Sum.inl a) ↔ ∃ hv : v ∈ V₁, ⟨v, hv⟩ ∈ D₁.bag a := fun a ↦
      ⟨fun ⟨⟨u, hu⟩, hba, huv⟩ ↦ by subst huv; exact ⟨hu, hba⟩,
       fun ⟨hv, hba⟩ ↦ ⟨⟨v, hv⟩, hba, rfl⟩⟩
    have hmem₂ : ∀ b : ι₂, v ∈ bags (Sum.inr b) ↔ ∃ hv : v ∈ V₂, ⟨v, hv⟩ ∈ D₂.bag b := fun b ↦
      ⟨fun ⟨⟨u, hu⟩, hba, huv⟩ ↦ by subst huv; exact ⟨hu, hba⟩,
       fun ⟨hv, hba⟩ ↦ ⟨⟨v, hv⟩, hba, rfl⟩⟩
    let map₁ (hv : v ∈ V₁) :
        (D₁.tree.induce {a | ⟨v, hv⟩ ∈ D₁.bag a}) →g (B.induce {s | v ∈ bags s}) :=
      ⟨fun a ↦ ⟨Sum.inl a.1, (hmem₁ a.1).mpr ⟨hv, a.2⟩⟩, fun h ↦ h⟩
    let map₂ (hv : v ∈ V₂) :
        (D₂.tree.induce {b | ⟨v, hv⟩ ∈ D₂.bag b}) →g (B.induce {s | v ∈ bags s}) :=
      ⟨fun b ↦ ⟨Sum.inr b.1, (hmem₂ b.1).mpr ⟨hv, b.2⟩⟩, fun h ↦ h⟩
    rcases x with ⟨a | a, ha⟩ <;> rcases y with ⟨b | b, hb⟩
    · obtain ⟨hv, ha'⟩ := (hmem₁ a).mp ha
      obtain ⟨_, hb'⟩ := (hmem₁ b).mp hb
      exact (D₁.running_inter ⟨v, hv⟩ ⟨a, ha'⟩ ⟨b, hb'⟩).map (map₁ hv)
    · obtain ⟨hv1, _⟩ := (hmem₁ a).mp ha
      obtain ⟨hv2, _⟩ := (hmem₂ b).mp hb
      exact (Set.disjoint_left.mp hdisj hv1 hv2).elim
    · obtain ⟨hv2, _⟩ := (hmem₂ a).mp ha
      obtain ⟨hv1, _⟩ := (hmem₁ b).mp hb
      exact (Set.disjoint_left.mp hdisj hv1 hv2).elim
    · obtain ⟨hv, ha'⟩ := (hmem₂ a).mp ha
      obtain ⟨_, hb'⟩ := (hmem₂ b).mp hb
      exact (D₂.running_inter ⟨v, hv⟩ ⟨a, ha'⟩ ⟨b, hb'⟩).map (map₂ hv)
  · rcases s with a | b
    · have hset : {v : V | v ∈ bags (Sum.inl a) ∧ lay v = ℓ} =
          Subtype.val '' {u : V₁ | u ∈ D₁.bag a ∧ D₁.layer u = ℓ} := by
        ext v
        constructor
        · rintro ⟨⟨⟨u, hu⟩, hba, rfl⟩, hl⟩
          exact ⟨⟨u, hu⟩, ⟨hba, by rwa [hlay₁ u hu] at hl⟩, rfl⟩
        · rintro ⟨⟨u, hu⟩, ⟨hba, hl⟩, rfl⟩
          exact ⟨⟨⟨u, hu⟩, hba, rfl⟩, by rw [hlay₁ u hu, hl]⟩
      rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact D₁.layered_width a ℓ
    · have hset : {v : V | v ∈ bags (Sum.inr b) ∧ lay v = ℓ} =
          Subtype.val '' {u : V₂ | u ∈ D₂.bag b ∧ D₂.layer u = ℓ} := by
        ext v
        constructor
        · rintro ⟨⟨⟨u, hu⟩, hba, rfl⟩, hl⟩
          exact ⟨⟨u, hu⟩, ⟨hba, by rwa [hlay₂ u hu] at hl⟩, rfl⟩
        · rintro ⟨⟨u, hu⟩, ⟨hba, hl⟩, rfl⟩
          exact ⟨⟨⟨u, hu⟩, hba, rfl⟩, by rw [hlay₂ u hu, hl]⟩
      rw [hset, Set.ncard_image_of_injective _ Subtype.val_injective]
      exact D₂.layered_width b ℓ

end LayeredTreeDecomp

/-! ### Conversion of Finite Layered Tree Decompositions to Rose Trees -/

/-- Inductive rose tree carrying finite vertex bags. -/
inductive BagRoseTree (α : Type*) where
  /-- A node labeled by a bag together with its list of child subtrees. -/
  | node : α → List (BagRoseTree α) → BagRoseTree α

namespace BagRoseTree

/-- Total number of nodes in a `BagRoseTree`. -/
@[expose]
def size {α : Type*} : BagRoseTree α → ℕ
  | .node _ cs => 1 + cs.foldr (fun c acc ↦ c.size + acc) 0

/-- Every child of a node has strictly smaller `size`. -/
theorem size_lt_of_mem_children {α : Type*} {B : α} {cs : List (BagRoseTree α)}
    {c : BagRoseTree α} (hc : c ∈ cs) : c.size < (BagRoseTree.node B cs).size := by
  have hle : ∀ (l : List (BagRoseTree α)), c ∈ l → c.size ≤ l.foldr (fun t acc ↦ t.size + acc) 0 :=
    by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a r ih =>
      intro h
      rcases List.mem_cons.mp h with rfl | hr
      · simp
      · have := ih hr; simp; omega
  have := hle cs hc
  simp [BagRoseTree.size]; omega

/-- Union of all bags occurring in a `BagRoseTree (Finset V)`. -/
@[expose]
def union {V : Type*} [DecidableEq V] : BagRoseTree (Finset V) → Finset V
  | .node B cs => B ∪ cs.foldr (fun c acc ↦ c.union ∪ acc) ∅

/-- Root bag of a `BagRoseTree`. -/
@[expose]
def rootBag {α : Type*} : BagRoseTree α → α
  | .node B _ => B

/-- Predicate holding at every node bag of a `BagRoseTree`. -/
@[expose]
def AllNodes {α : Type*} (P : α → Prop) : BagRoseTree α → Prop
  | .node B cs => P B ∧ ∀ c ∈ cs, c.AllNodes P

/-- Structural tree-decomposition predicate on a `BagRoseTree (Finset V)`. -/
@[expose]
def IsTreeDecomp {V : Type*} [DecidableEq V] (G : _root_.SimpleGraph V) :
    BagRoseTree (Finset V) → Prop
  | .node B cs =>
    (∀ c ∈ cs, c.IsTreeDecomp G) ∧
    (∀ c ∈ cs, ∀ u ∈ c.union \ B, ∀ v : V, G.Adj u v → v ∈ c.union) ∧
    (∀ c ∈ cs, c.union ∩ B ⊆ c.rootBag) ∧
    (∀ i : Fin cs.length, ∀ j : Fin cs.length, i ≠ j →
      Disjoint (cs[i].union \ B) (cs[j].union \ B))

@[simp]
theorem rootBag_node {α : Type*} (B : α) (cs : List (BagRoseTree α)) :
    (BagRoseTree.node B cs).rootBag = B :=
  rfl

@[simp]
theorem union_node {V : Type*} [DecidableEq V] (B : Finset V)
    (cs : List (BagRoseTree (Finset V))) :
    (BagRoseTree.node B cs).union = B ∪ cs.foldr (fun c acc ↦ c.union ∪ acc) ∅ := by
  rw [union]

/-- Characterization of `AllNodes` on a `BagRoseTree.node`. -/
theorem allNodes_node_iff {α : Type*} {P : α → Prop} {B : α} {cs : List (BagRoseTree α)} :
    (BagRoseTree.node B cs).AllNodes P ↔ P B ∧ ∀ c ∈ cs, c.AllNodes P := by
  rw [AllNodes]

/-- `AllNodes P` implies `P` at the root bag. -/
theorem AllNodes.root {α : Type*} {P : α → Prop} {T : BagRoseTree α} (h : T.AllNodes P) :
    P T.rootBag := by
  cases T with | node B cs => exact (allNodes_node_iff.mp h).1

/-- Characterization of `IsTreeDecomp` on a `BagRoseTree.node`. -/
theorem isTreeDecomp_node_iff {V : Type*} [DecidableEq V] {G : _root_.SimpleGraph V}
    {B : Finset V} {cs : List (BagRoseTree (Finset V))} :
    (BagRoseTree.node B cs).IsTreeDecomp G ↔
      (∀ c ∈ cs, c.IsTreeDecomp G) ∧
      (∀ c ∈ cs, ∀ u ∈ c.union \ B, ∀ v : V, G.Adj u v → v ∈ c.union) ∧
      (∀ c ∈ cs, c.union ∩ B ⊆ c.rootBag) ∧
      (∀ i : Fin cs.length, ∀ j : Fin cs.length, i ≠ j →
        Disjoint (cs[i].union \ B) (cs[j].union \ B)) := by
  rw [IsTreeDecomp]

/-- The root bag of a `BagRoseTree` is contained in its total union. -/
theorem rootBag_subset_union {V : Type*} [DecidableEq V] (T : BagRoseTree (Finset V)) :
    T.rootBag ⊆ T.union := by
  cases T with | node B cs => simp [rootBag]

end BagRoseTree

private lemma not_reachable_induce_erase_of_isTree {ι : Type*} [DecidableEq ι]
    {T : _root_.SimpleGraph ι} (hT : T.IsTree) {S : Finset ι} {u v₁ v₂ : ι}
    (hv₁ : v₁ ∈ S.erase u) (hv₂ : v₂ ∈ S.erase u) (huv₁ : T.Adj u v₁) (huv₂ : T.Adj u v₂)
    (hne : v₁ ≠ v₂) :
    ¬(T.induce ((S.erase u : Finset ι) : Set ι)).Reachable ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ := by
  intro hr
  obtain ⟨p⟩ := hr
  let q := p.toPath
  let φ : T.induce ((S.erase u : Finset ι) : Set ι) →g T := ⟨Subtype.val, fun h ↦ h⟩
  have hq_path : (q.1.map φ).IsPath :=
    (_root_.SimpleGraph.Walk.isPath_def _).mpr
      (by rw [_root_.SimpleGraph.Walk.support_map]
          exact q.2.support_nodup.map Subtype.val_injective)
  have hu_not_mem : u ∉ (q.1.map φ).support := by
    intro hm
    rw [_root_.SimpleGraph.Walk.support_map, List.mem_map] at hm
    obtain ⟨⟨x, hx⟩, _, hxu⟩ := hm
    exact (Finset.mem_erase.mp hx).1 hxu
  let p₁ : T.Walk v₁ u := (q.1.map φ).concat huv₂.symm
  have hp₁_path : p₁.IsPath := _root_.SimpleGraph.Walk.IsPath.concat hq_path hu_not_mem huv₂.symm
  let cyc : T.Walk u u := _root_.SimpleGraph.Walk.cons huv₁ p₁
  have hnot_in : s(u, v₁) ∉ p₁.edges := by
    intro hm
    simp only [p₁, _root_.SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hm
    rcases hm with hq_e | hlast
    · exact hu_not_mem (_root_.SimpleGraph.Walk.fst_mem_support_of_mem_edges _ hq_e)
    · rcases Sym2.eq_iff.mp hlast with ⟨huv2, _⟩ | ⟨_, hv1v2⟩
      · exact huv₂.ne huv2
      · exact hne hv1v2
  have hcyc : cyc.IsCycle :=
    ⟨⟨⟨List.nodup_cons.mpr ⟨hnot_in, hp₁_path.edges_nodup⟩⟩, by simp [cyc]⟩, hp₁_path.support_nodup⟩
  exact hT.isAcyclic cyc hcyc

private lemma walk_mem_boundary {ι : Type*} {T : _root_.SimpleGraph ι}
    {S : Finset ι} {u : ι} (hbdry : ∀ x ∈ S, ∀ y ∉ S, T.Adj x y → x = u)
    {a b : ι} (ha : a ∈ S) (hb : b ∉ S) (p : T.Walk a b) : u ∈ p.support := by
  classical
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy rest ih =>
    by_cases hy : y ∈ S
    · exact List.mem_cons_of_mem _ (ih hy hb)
    · have hxu : x = u := hbdry x ha y hy hxy
      subst hxu; exact List.mem_cons_self

private noncomputable def buildBagRoseTree {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {G : _root_.SimpleGraph V} {w : ℕ}
    (D : LayeredTreeDecomp G ι w)
    [∀ s : ι, DecidablePred (· ∈ D.bag s)] [DecidableRel D.tree.Adj]
    [∀ (T : Set ι) (a b : T), Decidable ((D.tree.induce T).Reachable a b)]
    (S : Finset ι) (u : ι) (_hu : u ∈ S) :
    BagRoseTree (Finset V) :=
  let B : Finset V := Finset.univ.filter (fun v ↦ v ∈ D.bag u)
  let S' : Finset ι := S.erase u
  let nbrs : List ι := (S'.filter (fun v ↦ D.tree.Adj u v)).toList
  let cs : List (BagRoseTree (Finset V)) := nbrs.attach.map fun ⟨v, hv⟩ ↦
    have hvS' : v ∈ S' := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
    let Sv : Finset ι := S'.filter (fun x ↦
      ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable ⟨v, hvS'⟩ ⟨x, hx⟩)
    have hvSv : v ∈ Sv := Finset.mem_filter.mpr ⟨hvS', hvS', .refl _⟩
    buildBagRoseTree D Sv v hvSv
  .node B cs
termination_by S.card
decreasing_by
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt (Finset.card_erase_lt_of_mem _hu)

private lemma buildBagRoseTree_spec {V ι : Type*} [Fintype V] [Fintype ι]
    [DecidableEq V] [DecidableEq ι] {G : _root_.SimpleGraph V} {w : ℕ}
    (D : LayeredTreeDecomp G ι w)
    [∀ s : ι, DecidablePred (· ∈ D.bag s)] [DecidableRel D.tree.Adj]
    [∀ (T : Set ι) (a b : T), Decidable ((D.tree.induce T).Reachable a b)] :
    ∀ (n : ℕ) (S : Finset ι) (u : ι) (hu : u ∈ S),
      S.card = n →
      (∀ x ∈ S, ∀ y ∉ S, D.tree.Adj x y → x = u) →
      (∀ (x : ι) (hx : x ∈ S), (D.tree.induce (S : Set ι)).Reachable ⟨u, hu⟩ ⟨x, hx⟩) →
      let T := buildBagRoseTree D S u hu
      T.rootBag = Finset.univ.filter (fun v ↦ v ∈ D.bag u) ∧
      T.union = Finset.univ.filter (fun v ↦ ∃ s ∈ S, v ∈ D.bag s) ∧
      T.IsTreeDecomp G ∧
      T.AllNodes (fun B ↦ ∀ ℓ : ℕ, (B.filter (fun b ↦ D.layer b = ℓ)).card ≤ w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S u hu hcard hbdry hconn
    let B : Finset V := Finset.univ.filter (fun v ↦ v ∈ D.bag u)
    let S' : Finset ι := S.erase u
    let nbrs : List ι := (S'.filter (fun v ↦ D.tree.Adj u v)).toList
    have hT_eq : buildBagRoseTree D S u hu =
        .node B (nbrs.attach.map fun ⟨v, hv⟩ ↦
          have hvS' : v ∈ S' := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
          let Sv : Finset ι := S'.filter (fun x ↦
            ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable ⟨v, hvS'⟩ ⟨x, hx⟩)
          have hvSv : v ∈ Sv := Finset.mem_filter.mpr ⟨hvS', hvS', .refl _⟩
          buildBagRoseTree D Sv v hvSv) := by
      unfold buildBagRoseTree
      rfl
    have hchild_prop : ∀ (v : ι) (hv : v ∈ nbrs),
        have hvS' : v ∈ S' := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
        let Sv : Finset ι := S'.filter (fun x ↦
          ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable ⟨v, hvS'⟩ ⟨x, hx⟩)
        have hvSv : v ∈ Sv := Finset.mem_filter.mpr ⟨hvS', hvS', .refl _⟩
        Sv.card < n ∧
        (∀ x ∈ Sv, ∀ y ∉ Sv, D.tree.Adj x y → x = v ∧ y = u) ∧
        (∀ (x : ι) (hx : x ∈ Sv), (D.tree.induce (Sv : Set ι)).Reachable ⟨v, hvSv⟩ ⟨x, hx⟩) := by
      intro v hv
      have hv_f := Finset.mem_filter.mp (Finset.mem_toList.mp hv)
      have hvS' : v ∈ S' := hv_f.1
      have huv : D.tree.Adj u v := hv_f.2
      let Sv : Finset ι := S'.filter (fun x ↦
        ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable ⟨v, hvS'⟩ ⟨x, hx⟩)
      have hvSv : v ∈ Sv := Finset.mem_filter.mpr ⟨hvS', hvS', .refl _⟩
      have hlt : Sv.card < n := by
        rw [← hcard]
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_lt
          (Finset.card_erase_lt_of_mem hu)
      have hbd : ∀ x ∈ Sv, ∀ y ∉ Sv, D.tree.Adj x y → x = v ∧ y = u := by
        intro x hx y hy hxy
        obtain ⟨hxS', _, hrvx⟩ := Finset.mem_filter.mp hx
        have hyS' : y ∉ S' := fun hy' ↦
          hy (Finset.mem_filter.mpr ⟨hy', hy',
            hrvx.trans (_root_.SimpleGraph.Adj.reachable
              (show (D.tree.induce (S' : Set ι)).Adj ⟨x, hxS'⟩ ⟨y, hy'⟩ from hxy))⟩)
        have hyu : y = u := by
          by_contra hynu
          have hyS : y ∉ S := fun hyS ↦ hyS' (Finset.mem_erase.mpr ⟨hynu, hyS⟩)
          have hxu : x = u := hbdry x (Finset.mem_of_mem_erase hxS') y hyS hxy
          exact (Finset.mem_erase.mp hxS').1 hxu
        subst hyu
        have hxv : x = v := by
          by_contra hxnv
          exact not_reachable_induce_erase_of_isTree D.isTree hvS' hxS' huv hxy.symm
            (Ne.symm hxnv) hrvx
        exact ⟨hxv, rfl⟩
      have hcn : ∀ (x : ι) (hx : x ∈ Sv),
          (D.tree.induce (Sv : Set ι)).Reachable ⟨v, hvSv⟩ ⟨x, hx⟩ := by
        intro x hx
        obtain ⟨hxS', _, hrvx⟩ := Finset.mem_filter.mp hx
        obtain ⟨p⟩ := hrvx
        have hlift : ∀ {a b : (S' : Set ι)} (q : (D.tree.induce (S' : Set ι)).Walk a b),
            (ha : a.1 ∈ Sv) → (hb : b.1 ∈ Sv) →
            (D.tree.induce (Sv : Set ι)).Reachable ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
          intro a b q
          induction q with
          | nil => intro _ _; exact .refl _
          | @cons a₁ a₂ b₁ h12 rest ihq =>
            intro ha₁ hb₁
            have ha₂ : a₂.1 ∈ Sv := by
              obtain ⟨_, _, hrva₁⟩ := Finset.mem_filter.mp ha₁
              exact Finset.mem_filter.mpr ⟨a₂.2, a₂.2, hrva₁.trans h12.reachable⟩
            exact (_root_.SimpleGraph.Adj.reachable
              (show (D.tree.induce (Sv : Set ι)).Adj ⟨a₁.1, ha₁⟩ ⟨a₂.1, ha₂⟩ from h12)).trans
              (ihq ha₂ hb₁)
        exact hlift p hvSv hx
      exact ⟨hlt, hbd, hcn⟩
    have hcovS' : ∀ (x : ι) (hxS' : x ∈ S'), ∃ (v : ι) (hv : v ∈ nbrs),
        (D.tree.induce (S' : Set ι)).Reachable
          ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hxS'⟩ := by
      intro x hxS'
      have hxS : x ∈ S := Finset.mem_of_mem_erase hxS'
      obtain ⟨p⟩ := hconn x hxS
      let q := p.toPath
      cases hq : q.1 with
      | nil =>
        exact ((Finset.mem_erase.mp hxS').1 rfl).elim
      | @cons a v₁ b hav rest =>
        have hv₁_ne_u : v₁.1 ≠ u := by
          intro heq
          have : v₁ = ⟨u, hu⟩ := Subtype.ext heq
          subst this; exact D.tree.loopless.irrefl u hav
        have hv₁S' : v₁.1 ∈ S' := Finset.mem_erase.mpr ⟨hv₁_ne_u, v₁.2⟩
        have hv₁nbr : v₁.1 ∈ nbrs := Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨hv₁S', hav⟩)
        have hu_not_rest : ⟨u, hu⟩ ∉ rest.support := by
          have hnd := q.2.support_nodup
          rw [hq, _root_.SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
          exact hnd.1
        have hlift : ∀ {c d : (S : Set ι)} (r : (D.tree.induce (S : Set ι)).Walk c d),
            ⟨u, hu⟩ ∉ r.support → (hc : c.1 ∈ S') → (hd : d.1 ∈ S') →
            (D.tree.induce (S' : Set ι)).Reachable ⟨c.1, hc⟩ ⟨d.1, hd⟩ := by
          intro c d r
          induction r with
          | nil => intro _ _ _; exact .refl _
          | @cons c₁ c₂ d₁ h12 tl ihr =>
            intro hnu hc₁ hd₁
            have hc₂ : c₂.1 ∈ S' := Finset.mem_erase.mpr
              ⟨fun heq ↦ hnu (List.mem_cons_of_mem _ (by
                have : c₂ = ⟨u, hu⟩ := Subtype.ext heq
                rw [← this]; exact tl.start_mem_support)), c₂.2⟩
            exact (_root_.SimpleGraph.Adj.reachable
              (show (D.tree.induce (S' : Set ι)).Adj ⟨c₁.1, hc₁⟩ ⟨c₂.1, hc₂⟩ from h12)).trans
              (ihr (fun hm ↦ hnu (List.mem_cons_of_mem _ hm)) hc₂ hd₁)
        exact ⟨v₁.1, hv₁nbr, hlift rest hu_not_rest hv₁S' hxS'⟩
    have hchild_ih : ∀ (v : ι) (hv : v ∈ nbrs),
        have hvS' : v ∈ S' := (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1
        let Sv : Finset ι := S'.filter (fun x ↦
          ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable ⟨v, hvS'⟩ ⟨x, hx⟩)
        have hvSv : v ∈ Sv := Finset.mem_filter.mpr ⟨hvS', hvS', .refl _⟩
        let Tv := buildBagRoseTree D Sv v hvSv
        Tv.rootBag = Finset.univ.filter (fun z ↦ z ∈ D.bag v) ∧
        Tv.union = Finset.univ.filter (fun z ↦ ∃ s ∈ Sv, z ∈ D.bag s) ∧
        Tv.IsTreeDecomp G ∧
        Tv.AllNodes (fun C ↦ ∀ ℓ : ℕ, (C.filter (fun b ↦ D.layer b = ℓ)).card ≤ w) := by
      intro v hv
      obtain ⟨hlt, hbd, hcn⟩ := hchild_prop v hv
      exact ih _ hlt _ v _ rfl (fun x hx y hy hxy ↦ (hbd x hx y hy hxy).1) hcn
    have hmem_foldr : ∀ (l : List (BagRoseTree (Finset V))) (z : V),
        z ∈ l.foldr (fun c acc ↦ c.union ∪ acc) ∅ ↔ ∃ c ∈ l, z ∈ c.union := by
      intro l z; induction l with | nil => simp | cons c r ihf => simp [ihf]
    have hBw : ∀ ℓ : ℕ, (B.filter (fun b ↦ D.layer b = ℓ)).card ≤ w := by
      intro ℓ
      have hcoe : ((B.filter (fun b ↦ D.layer b = ℓ) : Finset V) : Set V) =
          {v : V | v ∈ D.bag u ∧ D.layer v = ℓ} := by
        ext z; simp [B]
      rw [← Set.ncard_coe_finset, hcoe]
      exact D.layered_width u ℓ
    rw [hT_eq]
    refine ⟨rfl, ?_, ?_, ?_⟩
    · ext z
      simp only [BagRoseTree.union, Finset.mem_union, hmem_foldr, List.mem_map, List.mem_attach,
        true_and, Subtype.exists, Finset.mem_filter, Finset.mem_univ, B]
      constructor
      · rintro (hz | ⟨_, ⟨v, hv, rfl⟩, hzv⟩)
        · exact ⟨u, hu, hz⟩
        · rw [(hchild_ih v hv).2.1] at hzv
          obtain ⟨s, hsSv, hzs⟩ := (Finset.mem_filter.mp hzv).2
          exact ⟨s, Finset.mem_of_mem_erase (Finset.mem_filter.mp hsSv).1, hzs⟩
      · rintro ⟨s, hsS, hzs⟩
        by_cases hsu : s = u
        · subst hsu; exact Or.inl hzs
        · have hsS' : s ∈ S' := Finset.mem_erase.mpr ⟨hsu, hsS⟩
          obtain ⟨v, hv, hrv⟩ := hcovS' s hsS'
          right
          refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
          rw [(hchild_ih v hv).2.1]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, s,
            Finset.mem_filter.mpr ⟨hsS', hsS', hrv⟩, hzs⟩
    · unfold BagRoseTree.IsTreeDecomp
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro c hc
        obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hc
        exact (hchild_ih v hv).2.2.1
      · intro c hc z hz y hzy
        obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hzU, hznB⟩ := Finset.mem_sdiff.mp hz
        rw [(hchild_ih v hv).2.1] at hzU ⊢
        obtain ⟨s₁, hs₁Sv, hzs₁⟩ := (Finset.mem_filter.mp hzU).2
        obtain ⟨s₂, hzs₂, hys₂⟩ := D.cover_edge hzy
        by_cases hs₂Sv : s₂ ∈ S'.filter (fun x ↦
            ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
              ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hx⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, s₂, hs₂Sv, hys₂⟩
        · exfalso
          obtain ⟨p⟩ := D.running_inter z ⟨s₁, hzs₁⟩ ⟨s₂, hzs₂⟩
          let φ : D.tree.induce {t : ι | z ∈ D.bag t} →g D.tree := ⟨Subtype.val, fun h ↦ h⟩
          obtain ⟨_, hbd, _⟩ := hchild_prop v hv
          have hmem_u : u ∈ (p.map φ).support := by
            have hstep_out : ∀ {a b : ι} (q : D.tree.Walk a b),
                a ∈ S'.filter (fun x ↦
                  ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                    ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hx⟩) →
                b ∉ S'.filter (fun x ↦
                  ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                    ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hx⟩) →
                u ∈ q.support := by
              intro a b q
              induction q with
              | nil => intro ha hb; exact (hb ha).elim
              | @cons x₁ x₂ y₁ h12 tl ihw =>
                intro hx₁ hy₁
                by_cases hx₂ : x₂ ∈ S'.filter (fun x ↦
                    ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                      ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hx⟩)
                · exact List.mem_cons_of_mem _ (ihw hx₂ hy₁)
                · have hx₂u : x₂ = u := (hbd x₁ hx₁ x₂ hx₂ h12).2
                  subst hx₂u
                  exact List.mem_cons_of_mem _ tl.start_mem_support
            exact hstep_out (p.map φ) hs₁Sv hs₂Sv
          rw [_root_.SimpleGraph.Walk.support_map, List.mem_map] at hmem_u
          obtain ⟨⟨t, htz⟩, _, rfl⟩ := hmem_u
          exact hznB (Finset.mem_filter.mpr ⟨Finset.mem_univ z, htz⟩)
      · intro c hc z hz
        obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hc
        obtain ⟨hzU, hzB⟩ := Finset.mem_inter.mp hz
        rw [(hchild_ih v hv).2.1] at hzU
        rw [(hchild_ih v hv).1]
        obtain ⟨s₁, hs₁Sv, hzs₁⟩ := (Finset.mem_filter.mp hzU).2
        have hzu : z ∈ D.bag u := (Finset.mem_filter.mp hzB).2
        have hu_not_Sv : u ∉ S'.filter (fun x ↦
            ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
              ⟨v, (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).1⟩ ⟨x, hx⟩) :=
          fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
        obtain ⟨p⟩ := D.running_inter z ⟨s₁, hzs₁⟩ ⟨u, hzu⟩
        let φ : D.tree.induce {t : ι | z ∈ D.bag t} →g D.tree := ⟨Subtype.val, fun h ↦ h⟩
        obtain ⟨_, hbd, _⟩ := hchild_prop v hv
        have hv_mem : v ∈ (p.map φ).support :=
          walk_mem_boundary (fun x hx y hy hxy ↦ (hbd x hx y hy hxy).1) hs₁Sv hu_not_Sv (p.map φ)
        rw [_root_.SimpleGraph.Walk.support_map, List.mem_map] at hv_mem
        obtain ⟨⟨t, htz⟩, _, rfl⟩ := hv_mem
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, htz⟩
      · intro i j hij
        rw [Finset.disjoint_left]
        intro z hzi hzj
        have hi_lt : i.1 < nbrs.length := by simpa using i.2
        have hj_lt : j.1 < nbrs.length := by simpa using j.2
        let v₁ := nbrs[i.1]
        let v₂ := nbrs[j.1]
        have hv₁ : v₁ ∈ nbrs := List.getElem_mem hi_lt
        have hv₂ : v₂ ∈ nbrs := List.getElem_mem hj_lt
        have hv₁₂ : v₁ ≠ v₂ := by
          have hnd : nbrs.Nodup := Finset.nodup_toList _
          intro hEq
          exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hEq))
        obtain ⟨hziU, hznB⟩ := Finset.mem_sdiff.mp hzi
        obtain ⟨hzjU, _⟩ := Finset.mem_sdiff.mp hzj
        simp only [Fin.getElem_fin, List.getElem_map, List.getElem_attach] at hziU hzjU
        rw [(hchild_ih v₁ hv₁).2.1] at hziU
        rw [(hchild_ih v₂ hv₂).2.1] at hzjU
        obtain ⟨s₁, hs₁, hzs₁⟩ := (Finset.mem_filter.mp hziU).2
        obtain ⟨s₂, hs₂, hzs₂⟩ := (Finset.mem_filter.mp hzjU).2
        have hs₂_not_1 : s₂ ∉ S'.filter (fun x ↦
            ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
              ⟨v₁, (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).1⟩ ⟨x, hx⟩) := by
          intro h1
          obtain ⟨_, _, hr1⟩ := Finset.mem_filter.mp h1
          obtain ⟨_, _, hr2⟩ := Finset.mem_filter.mp hs₂
          exact not_reachable_induce_erase_of_isTree D.isTree
            (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).1
            (Finset.mem_filter.mp (Finset.mem_toList.mp hv₂)).1
            (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).2
            (Finset.mem_filter.mp (Finset.mem_toList.mp hv₂)).2
            hv₁₂ (hr1.trans hr2.symm)
        obtain ⟨p⟩ := D.running_inter z ⟨s₁, hzs₁⟩ ⟨s₂, hzs₂⟩
        let φ : D.tree.induce {t : ι | z ∈ D.bag t} →g D.tree := ⟨Subtype.val, fun h ↦ h⟩
        obtain ⟨_, hbd₁, _⟩ := hchild_prop v₁ hv₁
        have hu_mem : u ∈ (p.map φ).support := by
          have hstep_out : ∀ {a b : ι} (q : D.tree.Walk a b),
              a ∈ S'.filter (fun x ↦
                ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                  ⟨v₁, (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).1⟩ ⟨x, hx⟩) →
              b ∉ S'.filter (fun x ↦
                ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                  ⟨v₁, (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).1⟩ ⟨x, hx⟩) →
              u ∈ q.support := by
            intro a b q
            induction q with
            | nil => intro ha hb; exact (hb ha).elim
            | @cons x₁ x₂ y₁ h12 tl ihw =>
              intro hx₁ hy₁
              by_cases hx₂ : x₂ ∈ S'.filter (fun x ↦
                  ∃ hx : x ∈ S', (D.tree.induce (S' : Set ι)).Reachable
                    ⟨v₁, (Finset.mem_filter.mp (Finset.mem_toList.mp hv₁)).1⟩ ⟨x, hx⟩)
              · exact List.mem_cons_of_mem _ (ihw hx₂ hy₁)
              · have hx₂u : x₂ = u := (hbd₁ x₁ hx₁ x₂ hx₂ h12).2
                subst hx₂u
                exact List.mem_cons_of_mem _ tl.start_mem_support
          exact hstep_out (p.map φ) hs₁ hs₂_not_1
        rw [_root_.SimpleGraph.Walk.support_map, List.mem_map] at hu_mem
        obtain ⟨⟨t, htz⟩, _, rfl⟩ := hu_mem
        exact hznB (Finset.mem_filter.mpr ⟨Finset.mem_univ z, htz⟩)
    · unfold BagRoseTree.AllNodes
      refine ⟨hBw, fun c hc ↦ ?_⟩
      obtain ⟨⟨v, hv⟩, _, rfl⟩ := List.mem_map.mp hc
      exact (hchild_ih v hv).2.2.2

/-- Every finite layered tree decomposition of layered width `w` yields a valid `BagRoseTree`
covering `Finset.univ` whose bags each contain at most `w` vertices per layer. -/
theorem LayeredTreeDecomp.exists_bagRoseTree {V ι : Type*} [Fintype V] [Finite ι]
    [DecidableEq V] {G : _root_.SimpleGraph V} {w : ℕ} (D : LayeredTreeDecomp G ι w) :
    ∃ T : BagRoseTree (Finset V),
      T.union = Finset.univ ∧ T.IsTreeDecomp G ∧
      T.AllNodes (fun B ↦ ∀ ℓ : ℕ, (B.filter (fun b ↦ D.layer b = ℓ)).card ≤ w) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨r⟩ := D.isTree.connected.nonempty
  have hconn_univ : ∀ (x : ι) (_ : x ∈ (Finset.univ : Finset ι)),
      (D.tree.induce ((Finset.univ : Finset ι) : Set ι)).Reachable
        ⟨r, Finset.mem_univ r⟩ ⟨x, Finset.mem_univ x⟩ := fun x _ ↦ by
    obtain ⟨p⟩ := D.isTree.connected.preconnected r x
    let emb : D.tree →g D.tree.induce ((Finset.univ : Finset ι) : Set ι) :=
      ⟨fun t ↦ ⟨t, Finset.mem_univ t⟩, fun h ↦ h⟩
    exact ⟨p.map emb⟩
  obtain ⟨_, hunion, hvalid, hw_all⟩ :=
    buildBagRoseTree_spec D (Finset.univ : Finset ι).card Finset.univ r (Finset.mem_univ r) rfl
      (fun _ _ _ hy _ ↦ (hy (Finset.mem_univ _)).elim) hconn_univ
  refine ⟨buildBagRoseTree D Finset.univ r (Finset.mem_univ r), ?_, hvalid, hw_all⟩
  rw [hunion]; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact D.cover_vert v

end PaperLib.SimpleGraph
