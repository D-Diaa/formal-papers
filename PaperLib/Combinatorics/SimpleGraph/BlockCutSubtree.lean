module

public import PaperLib.Combinatorics.SimpleGraph.IntervalIndex.BlockMetric
public import Mathlib.Algebra.BigOperators.Finprod

import Mathlib.Basic.Finite.Sum
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Paths
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Fan

/-!
# Block--Cut Subtrees, Path Splicing, and Block Incidence Identities

This module develops reusable structural and combinatorial theory for the block--cut incidence
graph `SimpleGraph.blockCutGraph`, routing paths across blocks and cut vertices, characterizing
induced subgraphs on unions of blocks over subtrees, and establishing the Gallai--Harary
block-incidence identities on finite connected simple graphs:

1. **Single-block fan paths through prescribed vertices**: using the fan open-ear theorem
   `SimpleGraph.IsVertexConnected.exists_open_ear_through`, any two distinct vertices `u ≠ w` in a
   finite `2`-vertex-connected graph—and hence inside any block `B` of a finite simple graph—are
   joined by a simple path passing through any prescribed third vertex `v` (`v ∈ B` in the block
   setting, with the entire path staying inside `B`).
2. **Path splicing along block--cut paths**: given a simple path `q` between two block vertices
   `.inl B₁` and `.inl B₂` in `G.blockCutGraph`, any distinct endpoints `u ∈ B₁` and `w ∈ B₂`
   avoiding the intermediate cut vertices on `q`, and any target vertex `v` belonging to some block
   on `q`, splicing single-block paths across intermediate cut vertices produces a simple path in
   `G` from `u` to `w` passing through `v` and supported inside the blocks of `q`.
3. **Block-union carrier and path-closedness**: `SimpleGraph.blockUnion G T` takes the union of all
   blocks `.inl B ∈ T`. Whenever `T` induces a preconnected subgraph of `G.blockCutGraph`,
   `G.blockUnion T` is closed under all simple paths in `G`.
4. **Block-leaf subtrees and induced cut vertices**: `SimpleGraph.IsBlockLeafSubtree G T`
   characterizes nonempty connected subsets `T` of `G.blockCutGraph` in which every cut-vertex node
   `.inr c ∈ T` is incident to at least two distinct block nodes in `T`. For every block-leaf
   subtree `T`, `G.induce (G.blockUnion T)` is connected, and its cut vertices are precisely the
   cut vertices of `G` whose nodes lie in `T` (equivalently, vertices belonging to two distinct
   blocks in `T`).
5. **Leaf-block complements, missing leaf blocks, and Gallai--Harary identities**: path-closedness,
   connectedness, and cardinality `Nat.card V - B.ncard + 1` of the pruned complement
   `Set.univ \ (B \ {z})` of a leaf block; existence of an exterior leaf block outside any proper
   connected block--cut subset; and double-counting vertex--block incidences against edges of the
   block--cut tree to prove `∑ᶠ B : G.BlockVertex, ((B : Set V).ncard - 1) = Nat.card V - 1` and
   sharp linear bounds on block counts and total block sizes.
6. **Concrete finite examples**: explicit positive and negative examples on the five-vertex wedge
   of two triangles `SimpleGraph.triangleWedgeFin5`.

## Main declarations

* `SimpleGraph.IsVertexConnected.exists_isPath_mem_support_of_ne`,
  `SimpleGraph.IsBlock.exists_isPath_mem_support_of_ne`: simple paths between distinct vertices
  through a prescribed third vertex in `2`-vertex-connected graphs and inside blocks.
* `SimpleGraph.eq_cut_of_mem_block_tail_of_isPath`,
  `SimpleGraph.Walk.IsPath.exists_isPath_mem_support_of_blockCutGraph`: transition cut-vertex
  uniqueness and splicing simple paths along a simple path in `G.blockCutGraph`.
* `SimpleGraph.blockUnion`, `SimpleGraph.mem_blockUnion_iff`, `SimpleGraph.blockUnion_univ`,
  `SimpleGraph.Walk.IsPath.mem_blockUnion_of_preconnected`: block-union carrier and path-closedness.
* `SimpleGraph.IsBlockLeafSubtree`, `SimpleGraph.isBlockLeafSubtree_singleton_inl`,
  `SimpleGraph.isBlockLeafSubtree_univ`, `SimpleGraph.IsBlockLeafSubtree.exists_block`,
  `SimpleGraph.IsBlockLeafSubtree.connected_induce_blockUnion`,
  `SimpleGraph.IsBlockLeafSubtree.isCutVertex_induce_blockUnion_iff`,
  `SimpleGraph.IsBlockLeafSubtree.isCutVertex_induce_blockUnion_iff_exists_blocks`: block-leaf
  subtrees and intrinsic characterization of induced cut vertices.
* `SimpleGraph.IsLeafBlock.mem_compl_diff_of_isPath`,
  `SimpleGraph.IsLeafBlock.ncard_univ_diff_diff`,
  `SimpleGraph.IsLeafBlock.univ_diff_diff_ne_univ`,
  `SimpleGraph.IsLeafBlock.blockUnion_compl_singleton_eq`,
  `SimpleGraph.IsLeafBlock.connected_induce_univ_diff_diff`: pruned leaf-block complements.
* `SimpleGraph.exists_isCutVertex_iff`, `SimpleGraph.IsTree.exists_notMem_and_degree_eq_one`,
  `SimpleGraph.exists_isLeafBlock_notMem_of_blockUnion_ne_univ`: cut-vertex criterion and missing
  leaf block outside a proper subtree.
* `SimpleGraph.Connected.finsum_ncard_block_sub_one`,
  `SimpleGraph.Connected.finsum_ncard_block`,
  `SimpleGraph.Connected.natCard_blockVertex_le`,
  `SimpleGraph.Connected.natCard_blockVertex_le_pred`,
  `SimpleGraph.Connected.natCard_blockCutVertex_le`,
  `SimpleGraph.Connected.finsum_ncard_block_le_two_mul_sub_one`,
  `SimpleGraph.Connected.finsum_ncard_block_le_two_mul`: Gallai--Harary block-incidence and linear
  size identities.
* `SimpleGraph.triangleWedgeFin5` and worked examples on `Fin 5`.
-/

@[expose] public section

universe u

namespace SimpleGraph

open PaperLib.SimpleGraph (IsLeafBlock isLeafBlock_def isLeafBlock_iff_degree_blockCutGraph_eq_one)

/-! ### 1. Single-block fan paths through prescribed vertices -/

section FanPath

variable {V : Type u} {G : SimpleGraph V}

private lemma mem_of_mem_support_map_induce {S : Set V} {a b : S}
    {q : (G.induce S).Walk a b} {x : V}
    (hx : x ∈ (q.map (Embedding.induce S).toHom).support) : x ∈ S := by
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

private lemma mem_support_of_mem_support_map_induce {S : Set V} {a b x : S}
    {q : (G.induce S).Walk a b}
    (hx : x.1 ∈ (q.map (Embedding.induce S).toHom).support) : x ∈ q.support := by
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  exact Subtype.ext hyx ▸ hy

/-- In a `2`-vertex-connected simple graph on a finite vertex type, any two distinct vertices
`u ≠ w` are joined by a simple path passing through any prescribed vertex `v`. -/
theorem IsVertexConnected.exists_isPath_mem_support_of_ne [Finite V] (h2 : G.IsVertexConnected 2)
    {u w v : V} (huw : u ≠ w) :
    ∃ p : G.Walk u w, p.IsPath ∧ v ∈ p.support := by
  classical
  have hconn : G.Connected := (isVertexConnected_two_iff.mp h2).2.1
  rcases eq_or_ne v u with rfl | hvu
  · obtain ⟨q⟩ := hconn v w
    exact ⟨q.bypass, q.bypass_isPath, q.bypass.start_mem_support⟩
  rcases eq_or_ne v w with rfl | hvw
  · obtain ⟨q⟩ := hconn u v
    exact ⟨q.bypass, q.bypass_isPath, q.bypass.end_mem_support⟩
  let U : Finset V := {u, w}
  have hvU : v ∉ U := by simp [U, hvu, hvw]
  have hU2 : 2 ≤ U.card := by rw [Finset.card_pair huw]
  obtain ⟨u₀, u₁, R, hu₀, hu₁, hu₀₁, hR, hvR, -⟩ := h2.exists_open_ear_through hvU hU2
  simp only [U, Finset.mem_insert, Finset.mem_singleton] at hu₀ hu₁
  rcases hu₀ with rfl | rfl <;> rcases hu₁ with rfl | rfl
  · exact (hu₀₁ rfl).elim
  · exact ⟨R, hR, hvR⟩
  · exact ⟨R.reverse, hR.reverse, by simpa [Walk.support_reverse] using hvR⟩
  · exact (hu₀₁ rfl).elim

/-- Inside any block `B` of a finite simple graph `G`, any two distinct vertices `u, w ∈ B`
(`u ≠ w`) are joined by a simple path of `G` passing through any prescribed vertex `v ∈ B` and
staying entirely within `B`. -/
theorem IsBlock.exists_isPath_mem_support_of_ne [Finite V] {B : Set V} (hB : G.IsBlock B)
    {u w v : V} (hu : u ∈ B) (hw : w ∈ B) (hv : v ∈ B) (huw : u ≠ w) :
    ∃ p : G.Walk u w, p.IsPath ∧ v ∈ p.support ∧ ∀ x ∈ p.support, x ∈ B := by
  classical
  rcases eq_or_ne v u with rfl | hvu
  · obtain ⟨q⟩ := hB.connected.preconnected ⟨v, hu⟩ ⟨w, hw⟩
    refine ⟨q.bypass.map (Embedding.induce B).toHom, q.bypass_isPath.map Subtype.val_injective,
      Walk.start_mem_support _, fun _ hx ↦ mem_of_mem_support_map_induce hx⟩
  rcases eq_or_ne v w with rfl | hvw
  · obtain ⟨q⟩ := hB.connected.preconnected ⟨u, hu⟩ ⟨v, hw⟩
    refine ⟨q.bypass.map (Embedding.induce B).toHom, q.bypass_isPath.map Subtype.val_injective,
      Walk.end_mem_support _, fun _ hx ↦ mem_of_mem_support_map_induce hx⟩
  have hsub : ({u, w, v} : Set V) ⊆ B := by
    rintro x (rfl | rfl | rfl) <;> assumption
  have hcard : 3 ≤ B.encard := by
    have h3 : ({u, w, v} : Set V).encard = 3 :=
      Set.encard_eq_three.mpr ⟨u, w, v, huw, Ne.symm hvu, Ne.symm hvw, rfl⟩
    exact h3 ▸ Set.encard_le_encard hsub
  have h2 : (G.induce B).IsVertexConnected 2 := hB.isVertexConnected_two hcard
  have huw' : (⟨u, hu⟩ : B) ≠ ⟨w, hw⟩ := fun h ↦ huw (congrArg Subtype.val h)
  obtain ⟨q, hq, hvq⟩ := h2.exists_isPath_mem_support_of_ne (v := ⟨v, hv⟩) huw'
  refine ⟨q.map (Embedding.induce B).toHom, hq.map Subtype.val_injective, ?_,
    fun _ hx ↦ mem_of_mem_support_map_induce hx⟩
  have hsupp := Walk.support_map (Embedding.induce B).toHom q
  exact hsupp ▸ List.mem_map_of_mem (f := (Embedding.induce B).toHom) hvq

end FanPath

/-! ### 2. Block--cut path splicing -/

section PathSplicing

variable {V : Type u} {G : SimpleGraph V}

/-- Along a simple path `.inl B₁ — .inr c — .inl B' — ... — .inl B₂` in `G.blockCutGraph`, any
vertex `x` shared by `B₁` and a block `B` on the tail path `q'` equals the transition cut vertex
`c`. -/
theorem eq_cut_of_mem_block_tail_of_isPath {B₁ B' B₂ B : G.BlockVertex} {c : G.CutVertex}
    {h₁ : G.blockCutGraph.Adj (.inl B₁) (.inr c)}
    {h₂ : G.blockCutGraph.Adj (.inr c) (.inl B')}
    {q' : G.blockCutGraph.Walk (.inl B') (.inl B₂)}
    (hq : (Walk.cons h₁ (Walk.cons h₂ q')).IsPath)
    (hBq' : (.inl B : G.BlockCutVertex) ∈ q'.support)
    {x : V} (hxB₁ : x ∈ (B₁ : Set V)) (hxB : x ∈ (B : Set V)) :
    x = (c : V) := by
  have hnd := hq.support_nodup
  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
  have hB₁_notMem : (.inl B₁ : G.BlockCutVertex) ∉ q'.support := fun h ↦ hnd.1 (Or.inr h)
  have hB₁B : (B₁ : Set V) ≠ (B : Set V) := fun hEq ↦
    hB₁_notMem (Subtype.ext hEq ▸ hBq')
  let cx : G.CutVertex := ⟨x, B₁.2.isCutVertex_of_ne B.2 hB₁B hxB₁ hxB⟩
  have hadj₁ : G.blockCutGraph.Adj (.inl B₁) (.inr cx) :=
    (G.blockCutGraph_adj_block_cutVertex B₁ cx).mpr hxB₁
  have hadj₂ : G.blockCutGraph.Adj (.inr cx) (.inl B) :=
    (G.blockCutGraph_adj_cutVertex_block cx B).mpr hxB
  let r₁ : G.blockCutGraph.Walk (.inl B₁) (.inl B) := Walk.cons hadj₁ (Walk.cons hadj₂ .nil)
  have hr₁ : r₁.IsPath := by
    rw [Walk.isPath_def]
    simp only [r₁, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq, false_or, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    exact fun h ↦ hB₁B (congrArg Subtype.val h)
  have hq'Path : q'.IsPath := Walk.IsPath.of_cons (Walk.IsPath.of_cons hq)
  obtain ⟨q₁, _, hq₁, -, hq'_eq⟩ := hq'Path.mem_support_iff_exists_append.mp hBq'
  let r₂ : G.blockCutGraph.Walk (.inl B₁) (.inl B) := Walk.cons h₁ (Walk.cons h₂ q₁)
  have hr₂ : r₂.IsPath := by
    rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
    refine ⟨⟨hq₁, fun h ↦ hnd.2.1 ?_⟩, ?_⟩
    · rw [hq'_eq, Walk.mem_support_append_iff]
      exact Or.inl h
    · simp only [Walk.support_cons, List.mem_cons, reduceCtorEq, false_or]
      intro h
      apply hB₁_notMem
      rw [hq'_eq, Walk.mem_support_append_iff]
      exact Or.inl h
  have hr_eq : r₁ = r₂ :=
    Subtype.mk.inj ((G.blockCutGraph_isAcyclic.subsingleton_path (.inl B₁) (.inl B)).elim
      ⟨r₁, hr₁⟩ ⟨r₂, hr₂⟩)
  have hsnd : r₁.snd = r₂.snd := congrArg Walk.snd hr_eq
  simp only [r₁, r₂, Walk.snd_cons] at hsnd
  exact congrArg Subtype.val (Sum.inr.inj hsnd)

/-- **Block--cut path splicing.** Given a simple path `q` in `G.blockCutGraph` between two block
vertices `.inl B₁` and `.inl B₂`, distinct endpoints `u ∈ B₁` and `w ∈ B₂` avoiding every cut
vertex appearing on `q`, and a vertex `v` belonging to some block on `q`, there exists a simple
path `p` in `G` from `u` to `w` passing through `v` whose vertices all lie in blocks on `q`. -/
theorem Walk.IsPath.exists_isPath_mem_support_of_blockCutGraph [Finite V]
    {B₁ B₂ : G.BlockVertex} {q : G.blockCutGraph.Walk (.inl B₁) (.inl B₂)} (hq : q.IsPath)
    {u w v : V} (hu : u ∈ (B₁ : Set V)) (hw : w ∈ (B₂ : Set V)) (huw : u ≠ w)
    (hcut : ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ q.support → (c : V) ≠ u ∧ (c : V) ≠ w)
    (hv : ∃ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ q.support ∧ v ∈ (B : Set V)) :
    ∃ p : G.Walk u w, p.IsPath ∧ v ∈ p.support ∧
      ∀ x ∈ p.support, ∃ B : G.BlockVertex,
        (.inl B : G.BlockCutVertex) ∈ q.support ∧ x ∈ (B : Set V) := by
  classical
  suffices key : ∀ (n : ℕ) {x₁ x₂ : G.BlockCutVertex} (q : G.blockCutGraph.Walk x₁ x₂)
      {B₁ B₂ : G.BlockVertex}, x₁ = .inl B₁ → x₂ = .inl B₂ → q.length = n → q.IsPath →
      ∀ {u w v : V}, u ∈ (B₁ : Set V) → w ∈ (B₂ : Set V) → u ≠ w →
      (∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ q.support → (c : V) ≠ u ∧ (c : V) ≠ w) →
      (∃ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ q.support ∧ v ∈ (B : Set V)) →
      ∃ p : G.Walk u w, p.IsPath ∧ v ∈ p.support ∧
        ∀ x ∈ p.support, ∃ B : G.BlockVertex,
          (.inl B : G.BlockCutVertex) ∈ q.support ∧ x ∈ (B : Set V) from
    key q.length q rfl rfl rfl hq hu hw huw hcut hv
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro x₁ x₂ q B₁ B₂ hx₁ hx₂ hlen hq u w v hu hw huw hcut hv
    cases q with
    | nil =>
      subst hx₁
      obtain rfl : B₁ = B₂ := Sum.inl.inj hx₂
      obtain ⟨B, hB, hvB⟩ := hv
      simp only [Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hB
      obtain rfl : B = B₁ := hB
      obtain ⟨p, hp, hvp, hsub⟩ := B.2.exists_isPath_mem_support_of_ne hu hw hvB huw
      exact ⟨p, hp, hvp, fun x hx ↦ ⟨B, by simp, hsub x hx⟩⟩
    | @cons _ y _ h₁ q₁ =>
      subst hx₁
      rcases y with C | c
      · exact (G.not_blockCutGraph_adj_block_block B₁ C h₁).elim
      · cases q₁ with
        | nil => cases hx₂
        | @cons _ z _ h₂ q' =>
          subst hx₂
          rcases z with B' | c'
          · have hcB₁ : (c : V) ∈ (B₁ : Set V) :=
              (G.blockCutGraph_adj_block_cutVertex B₁ c).mp h₁
            have hcB' : (c : V) ∈ (B' : Set V) :=
              (G.blockCutGraph_adj_cutVertex_block c B').mp h₂
            have hc_ne : (c : V) ≠ u ∧ (c : V) ≠ w := hcut c (by simp)
            have hq'Path : q'.IsPath := Walk.IsPath.of_cons (Walk.IsPath.of_cons hq)
            have hnd := hq.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
            have hcut' : ∀ c' : G.CutVertex, (.inr c' : G.BlockCutVertex) ∈ q'.support →
                (c' : V) ≠ (c : V) ∧ (c' : V) ≠ w :=
              fun c' hc' ↦ ⟨fun hEq ↦ hnd.2.1 (Subtype.ext hEq ▸ hc'),
                (hcut c' (by simp [hc'])).2⟩
            have hlen' : q'.length < n := by
              rw [← hlen, Walk.length_cons, Walk.length_cons]
              omega
            obtain ⟨p₁, p₂, hp₁, hp₂, hvp, hsub₁, hsub₂⟩ :
                ∃ (p₁ : G.Walk u c) (p₂ : G.Walk c w),
                  p₁.IsPath ∧ p₂.IsPath ∧ (v ∈ p₁.support ∨ v ∈ p₂.support) ∧
                  (∀ x ∈ p₁.support, x ∈ (B₁ : Set V)) ∧
                  (∀ x ∈ p₂.support, ∃ B : G.BlockVertex,
                    (.inl B : G.BlockCutVertex) ∈ q'.support ∧ x ∈ (B : Set V)) := by
              by_cases hvB₁ : v ∈ (B₁ : Set V)
              · obtain ⟨p₁, hp₁, hvp₁, hsub₁⟩ :=
                  B₁.2.exists_isPath_mem_support_of_ne hu hcB₁ hvB₁ hc_ne.1.symm
                obtain ⟨p₂, hp₂, -, hsub₂⟩ :=
                  ih q'.length hlen' q' rfl rfl rfl hq'Path hcB' hw hc_ne.2 hcut'
                    ⟨B', q'.start_mem_support, hcB'⟩
                exact ⟨p₁, p₂, hp₁, hp₂, Or.inl hvp₁, hsub₁, hsub₂⟩
              · have hv' : ∃ B : G.BlockVertex,
                    (.inl B : G.BlockCutVertex) ∈ q'.support ∧ v ∈ (B : Set V) := by
                  obtain ⟨B, hBq, hvB⟩ := hv
                  simp only [Walk.support_cons, List.mem_cons, Sum.inl.injEq, reduceCtorEq,
                    false_or] at hBq
                  exact ⟨B, hBq.resolve_left (fun hEq ↦ hvB₁ (hEq ▸ hvB)), hvB⟩
                obtain ⟨p₁, hp₁, -, hsub₁⟩ :=
                  B₁.2.exists_isPath_mem_support_of_ne hu hcB₁ hu hc_ne.1.symm
                obtain ⟨p₂, hp₂, hvp₂, hsub₂⟩ :=
                  ih q'.length hlen' q' rfl rfl rfl hq'Path hcB' hw hc_ne.2 hcut' hv'
                exact ⟨p₁, p₂, hp₁, hp₂, Or.inr hvp₂, hsub₁, hsub₂⟩
            refine ⟨p₁.append p₂, ?_, (Walk.mem_support_append_iff p₁ p₂).mpr hvp, ?_⟩
            · refine (Walk.isPath_append p₁ p₂).mpr ⟨hp₁, hp₂.tail, fun x hx₁ hx₂ ↦ ?_⟩
              obtain ⟨B, hBq', hxB⟩ := hsub₂ x (List.mem_of_mem_tail hx₂)
              have hxc : x = (c : V) :=
                eq_cut_of_mem_block_tail_of_isPath hq hBq' (hsub₁ x hx₁) hxB
              exact hp₂.start_notMem_tail_support (hxc ▸ hx₂)
            · intro x hx
              rcases (Walk.mem_support_append_iff p₁ p₂).mp hx with hx | hx
              · exact ⟨B₁, by simp, hsub₁ x hx⟩
              · obtain ⟨B, hBq', hxB⟩ := hsub₂ x hx
                exact ⟨B, by simp [hBq'], hxB⟩
          · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c c' h₂).elim

end PathSplicing

/-! ### 3. Block-union carrier and path-closedness -/

section BlockUnion

variable {V : Type u} {G : SimpleGraph V}

/-- The union of all blocks of `G` whose block vertices belong to `T ⊆ G.BlockCutVertex`. -/
def blockUnion (G : SimpleGraph V) (T : Set G.BlockCutVertex) : Set V :=
  ⋃ (B : G.BlockVertex) (_ : (.inl B : G.BlockCutVertex) ∈ T), (B : Set V)

/-- Definitional unfolding of `SimpleGraph.blockUnion`. -/
theorem blockUnion_def (G : SimpleGraph V) (T : Set G.BlockCutVertex) :
    G.blockUnion T = ⋃ (B : G.BlockVertex) (_ : (.inl B : G.BlockCutVertex) ∈ T), (B : Set V) :=
  rfl

/-- Membership in `G.blockUnion T` holds iff `v` belongs to some block whose node lies in `T`. -/
theorem mem_blockUnion_iff {T : Set G.BlockCutVertex} {v : V} :
    v ∈ G.blockUnion T ↔
      ∃ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ T ∧ v ∈ (B : Set V) := by
  simp [blockUnion]

@[simp]
theorem blockUnion_empty (G : SimpleGraph V) : G.blockUnion ∅ = ∅ := by
  ext v
  simp [mem_blockUnion_iff]

@[simp]
theorem blockUnion_singleton_inl (G : SimpleGraph V) (B : G.BlockVertex) :
    G.blockUnion {(.inl B : G.BlockCutVertex)} = (B : Set V) := by
  ext v
  simp [mem_blockUnion_iff]

@[simp]
theorem blockUnion_singleton_inr (G : SimpleGraph V) (c : G.CutVertex) :
    G.blockUnion {(.inr c : G.BlockCutVertex)} = ∅ := by
  ext v
  simp [mem_blockUnion_iff]

/-- Monotonicity of `SimpleGraph.blockUnion` with respect to subset inclusion. -/
theorem blockUnion_mono {T₁ T₂ : Set G.BlockCutVertex} (h : T₁ ⊆ T₂) :
    G.blockUnion T₁ ⊆ G.blockUnion T₂ :=
  fun _ hv ↦ let ⟨B, hBT₁, hvB⟩ := mem_blockUnion_iff.mp hv
    mem_blockUnion_iff.mpr ⟨B, h hBT₁, hvB⟩

/-- Every block belonging to `T` is contained in `G.blockUnion T`. -/
theorem subset_blockUnion_of_mem {T : Set G.BlockCutVertex} {B : G.BlockVertex}
    (hB : (.inl B : G.BlockCutVertex) ∈ T) : (B : Set V) ⊆ G.blockUnion T :=
  fun _ hv ↦ mem_blockUnion_iff.mpr ⟨B, hB, hv⟩

@[simp]
theorem blockUnion_union (G : SimpleGraph V) (T₁ T₂ : Set G.BlockCutVertex) :
    G.blockUnion (T₁ ∪ T₂) = G.blockUnion T₁ ∪ G.blockUnion T₂ := by
  ext v
  simp [mem_blockUnion_iff, or_and_right, exists_or]

/-- The union of all blocks of `G` covers `Set.univ`. -/
@[simp]
theorem blockUnion_univ (G : SimpleGraph V) : G.blockUnion Set.univ = Set.univ := by
  ext v
  simp only [mem_blockUnion_iff, Set.mem_univ, true_and, iff_true]
  obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem v
  exact ⟨⟨B, hB⟩, hvB⟩

/-- Split a walk starting outside `T` and ending inside `T` at its first edge entering `T`. -/
private lemma exists_prefix_notMem_adj_mem {W : Type*} {H : SimpleGraph W} {T : Set W}
    {a b : W} (q : H.Walk a b) (ha : a ∉ T) (hb : b ∈ T) :
    ∃ x y : W, H.Adj x y ∧ ∃ q₀ : H.Walk a x,
      x ∉ T ∧ y ∈ T ∧ ∀ z ∈ q₀.support, z ∉ T := by
  induction q with
  | nil => exact (ha hb).elim
  | @cons u v _ h q' ih =>
    by_cases hv : v ∈ T
    · exact ⟨u, v, h, .nil, ha, hv, by simp [ha]⟩
    · obtain ⟨x, y, hadj, q₀, hx, hy, hq₀⟩ := ih hv hb
      refine ⟨x, y, hadj, Walk.cons h q₀, hx, hy, fun z hz ↦ ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      exact hz.elim (fun hzu ↦ hzu ▸ ha) (hq₀ z)

/-- **Path-closedness of preconnected block-unions.** If `T ⊆ G.BlockCutVertex` induces a
preconnected subgraph of `G.blockCutGraph`, then every simple path in `G` between two vertices of
`G.blockUnion T` stays entirely inside `G.blockUnion T`. -/
theorem Walk.IsPath.mem_blockUnion_of_preconnected {T : Set G.BlockCutVertex}
    (hT : (G.blockCutGraph.induce T).Preconnected) {u w : V}
    (hu : u ∈ G.blockUnion T) (hw : w ∈ G.blockUnion T) {p : G.Walk u w} (hp : p.IsPath)
    {v : V} (hv : v ∈ p.support) : v ∈ G.blockUnion T := by
  classical
  by_contra hvT
  obtain ⟨Bu, hBuT, huBu⟩ := mem_blockUnion_iff.mp hu
  obtain ⟨Bw, hBwT, hwBw⟩ := mem_blockUnion_iff.mp hw
  obtain ⟨Bv_set, hBv_blk, hvBv⟩ := G.exists_isBlock_mem v
  let Bv : G.BlockVertex := ⟨Bv_set, hBv_blk⟩
  have hBvT : (.inl Bv : G.BlockCutVertex) ∉ T := fun h ↦ hvT (mem_blockUnion_iff.mpr ⟨Bv, h, hvBv⟩)
  obtain ⟨p₁, p₂, -, -, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hv
  obtain ⟨q_vu⟩ := p₁.reverse.reachable.blockCutGraph_reachable_block_block Bv Bu hvBv huBu
  obtain ⟨x, y, hadj, q₀, hxT, hyT, hq₀⟩ := exists_prefix_notMem_adj_mem q_vu hBvT hBuT
  have hbridge : G.blockCutGraph.IsBridge s(x, y) :=
    isAcyclic_iff_forall_adj_isBridge.mp G.blockCutGraph_isAcyclic hadj
  have hmem_edges : ∀ {z : G.BlockCutVertex}, z ∈ T →
      ∀ r : G.blockCutGraph.Walk (.inl Bv) z, s(x, y) ∈ r.edges := by
    intro z hzT r
    obtain ⟨rT_ind⟩ := hT ⟨y, hyT⟩ ⟨z, hzT⟩
    have hxy_not_q₀ : s(x, y) ∉ q₀.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]
      exact fun he ↦ hq₀ y (q₀.snd_mem_support_of_mem_edges he) hyT
    let rT : G.blockCutGraph.Walk y z := (rT_ind.map (Embedding.induce T).toHom).copy rfl rfl
    have hxy_not_rT : s(x, y) ∉ rT.reverse.edges := by
      rw [Walk.edges_reverse, List.mem_reverse]
      intro he
      have hx_mem : x ∈ ((rT_ind.map (Embedding.induce T).toHom).copy rfl rfl).support :=
        rT.fst_mem_support_of_mem_edges he
      rw [Walk.support_copy] at hx_mem
      exact hxT (mem_of_mem_support_map_induce hx_mem)
    have hall := isBridge_iff_forall_walk_mem_edges.mp hbridge
      (q₀.reverse.append (r.append rT.reverse))
    rw [Walk.edges_append, List.mem_append, Walk.edges_append, List.mem_append] at hall
    rcases hall with h | h | h
    · exact (hxy_not_q₀ h).elim
    · exact h
    · exact (hxy_not_rT h).elim
  obtain ⟨c, hcU, hc_walk⟩ : ∃ c : G.CutVertex, (c : V) ∈ G.blockUnion T ∧
      ∀ {z : G.BlockCutVertex}, z ∈ T →
        ∀ r : G.blockCutGraph.Walk (.inl Bv) z, (.inr c : G.BlockCutVertex) ∈ r.support := by
    rcases x with Bx | cx <;> rcases y with By | cy
    · exact (G.not_blockCutGraph_adj_block_block Bx By hadj).elim
    · refine ⟨cy, ?_, fun hzT r ↦ r.snd_mem_support_of_mem_edges (hmem_edges hzT r)⟩
      obtain ⟨wT⟩ := hT ⟨.inr cy, hyT⟩ ⟨.inl Bu, hBuT⟩
      cases wT with
      | @cons _ t _ ht _ =>
        rcases ht_eq : t.1 with B₀ | c₀
        · have hadj' : G.blockCutGraph.Adj (.inr cy) (.inl B₀) := ht_eq ▸ induce_adj.mp ht
          exact mem_blockUnion_iff.mpr ⟨B₀, ht_eq ▸ t.2,
            (G.blockCutGraph_adj_cutVertex_block cy B₀).mp hadj'⟩
        · have hadj' : G.blockCutGraph.Adj (.inr cy) (.inr c₀) := ht_eq ▸ induce_adj.mp ht
          exact (G.not_blockCutGraph_adj_cutVertex_cutVertex cy c₀ hadj').elim
    · refine ⟨cx, mem_blockUnion_iff.mpr ⟨By, hyT,
          (G.blockCutGraph_adj_cutVertex_block cx By).mp hadj⟩,
        fun hzT r ↦ r.fst_mem_support_of_mem_edges (hmem_edges hzT r)⟩
    · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex cx cy hadj).elim
  have hvc : v ≠ (c : V) := fun hEq ↦ hvT (hEq ▸ hcU)
  have hc_p₁ : (c : V) ∈ p₁.support := by
    by_cases huc : u = (c : V)
    · exact huc ▸ p₁.start_mem_support
    · have h := (CutVertex.forall_mem_support_iff_blockCutGraph c Bv Bu hvBv huBu hvc huc).mpr
        (hc_walk hBuT) p₁.reverse
      simpa [Walk.support_reverse] using h
  have hc_p₂ : (c : V) ∈ p₂.support := by
    by_cases hwc : w = (c : V)
    · exact hwc ▸ p₂.end_mem_support
    · exact (CutVertex.forall_mem_support_iff_blockCutGraph c Bv Bw hvBv hwBw hvc hwc).mpr
        (hc_walk hBwT) p₂
  exact (hp_eq ▸ hp).ne_of_mem_support_of_append hvc.symm hc_p₁ hc_p₂ rfl

end BlockUnion

/-! ### 4. Block-leaf subtrees and induced cut-vertex characterization -/

section BlockLeafSubtree

variable {V : Type u} {G : SimpleGraph V}

/-- A subset `T ⊆ G.BlockCutVertex` is a *block-leaf subtree* of `G` if `T` is nonempty, induces a
connected subgraph of `G.blockCutGraph`, and every cut-vertex node `.inr c ∈ T` is incident to at
least two distinct block nodes `.inl B₁, .inl B₂ ∈ T`. -/
def IsBlockLeafSubtree (G : SimpleGraph V) (T : Set G.BlockCutVertex) : Prop :=
  T.Nonempty ∧ (G.blockCutGraph.induce T).Connected ∧
    ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ T →
      ∃ B₁ B₂ : G.BlockVertex, B₁ ≠ B₂ ∧
        (.inl B₁ : G.BlockCutVertex) ∈ T ∧ (.inl B₂ : G.BlockCutVertex) ∈ T ∧
        (c : V) ∈ (B₁ : Set V) ∧ (c : V) ∈ (B₂ : Set V)

/-- Definitional unfolding of `SimpleGraph.IsBlockLeafSubtree`. -/
theorem isBlockLeafSubtree_def (G : SimpleGraph V) (T : Set G.BlockCutVertex) :
    G.IsBlockLeafSubtree T ↔
      T.Nonempty ∧ (G.blockCutGraph.induce T).Connected ∧
        ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ T →
          ∃ B₁ B₂ : G.BlockVertex, B₁ ≠ B₂ ∧
            (.inl B₁ : G.BlockCutVertex) ∈ T ∧ (.inl B₂ : G.BlockCutVertex) ∈ T ∧
            (c : V) ∈ (B₁ : Set V) ∧ (c : V) ∈ (B₂ : Set V) :=
  Iff.rfl

/-- Every block-leaf subtree is nonempty. -/
theorem IsBlockLeafSubtree.nonempty {T : Set G.BlockCutVertex} (hT : G.IsBlockLeafSubtree T) :
    T.Nonempty :=
  hT.1

/-- Every block-leaf subtree induces a connected subgraph of `G.blockCutGraph`. -/
theorem IsBlockLeafSubtree.connected {T : Set G.BlockCutVertex} (hT : G.IsBlockLeafSubtree T) :
    (G.blockCutGraph.induce T).Connected :=
  hT.2.1

/-- Every singleton block node `{.inl B}` is a block-leaf subtree of `G`. -/
theorem isBlockLeafSubtree_singleton_inl (G : SimpleGraph V) (B : G.BlockVertex) :
    G.IsBlockLeafSubtree {(.inl B : G.BlockCutVertex)} := by
  refine ⟨Set.singleton_nonempty _, ?_, by simp⟩
  rw [G.blockCutGraph.induce_singleton_eq_top]
  exact Connected.of_subsingleton

/-- A singleton cut-vertex node `{.inr c}` is never a block-leaf subtree of `G`. -/
theorem not_isBlockLeafSubtree_singleton_inr (G : SimpleGraph V) (c : G.CutVertex) :
    ¬G.IsBlockLeafSubtree {(.inr c : G.BlockCutVertex)} := by
  intro hT
  obtain ⟨B₁, -, -, hB₁, -, -, -⟩ := hT.2.2 c (Set.mem_singleton _)
  simp at hB₁

/-- In a connected simple graph `G`, `Set.univ` is a block-leaf subtree of `G`. -/
theorem isBlockLeafSubtree_univ (hG : G.Connected) :
    G.IsBlockLeafSubtree Set.univ := by
  have hbc : G.blockCutGraph.Connected := blockCutGraph_connected_iff.mpr hG
  have : Nonempty G.BlockCutVertex := hbc.nonempty
  refine ⟨Set.univ_nonempty, ⟨fun x y ↦ ?_⟩, ?_⟩
  · obtain ⟨p⟩ := hbc x.1 y.1
    exact ⟨p.induce Set.univ fun _ _ ↦ Set.mem_univ _⟩
  · intro c _
    obtain ⟨B₁, B₂, hB₁, hB₂, hneB, hc₁, hc₂⟩ := c.2.exists_isBlock_ne
    exact ⟨⟨B₁, hB₁⟩, ⟨B₂, hB₂⟩, fun h ↦ hneB (congrArg Subtype.val h),
      Set.mem_univ _, Set.mem_univ _, hc₁, hc₂⟩

/-- Every block-leaf subtree contains at least one block vertex `.inl B`. -/
theorem IsBlockLeafSubtree.exists_block {T : Set G.BlockCutVertex} (hT : G.IsBlockLeafSubtree T) :
    ∃ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ T := by
  obtain ⟨x, hx⟩ := hT.1
  rcases x with B | c
  · exact ⟨B, hx⟩
  · obtain ⟨B₁, -, -, hB₁, -, -, -⟩ := hT.2.2 c hx
    exact ⟨B₁, hB₁⟩

/-- The block union of any block-leaf subtree is nonempty. -/
theorem IsBlockLeafSubtree.nonempty_blockUnion {T : Set G.BlockCutVertex}
    (hT : G.IsBlockLeafSubtree T) : (G.blockUnion T).Nonempty := by
  obtain ⟨B, hBT⟩ := hT.exists_block
  obtain ⟨u, huB⟩ := B.2.nonempty
  exact ⟨u, mem_blockUnion_iff.mpr ⟨B, hBT, huB⟩⟩

/-- For a block-leaf subtree `T`, a vertex `v : V` is a cut vertex of `G` with `.inr ⟨v, hv⟩ ∈ T`
if and only if `v` belongs to two distinct blocks in `T`. -/
theorem IsBlockLeafSubtree.exists_inr_mem_iff_exists_blocks {T : Set G.BlockCutVertex}
    (hT : G.IsBlockLeafSubtree T) (v : V) :
    (∃ hv : G.IsCutVertex v, (.inr ⟨v, hv⟩ : G.BlockCutVertex) ∈ T) ↔
      ∃ B₁ B₂ : G.BlockVertex, B₁ ≠ B₂ ∧
        (.inl B₁ : G.BlockCutVertex) ∈ T ∧ (.inl B₂ : G.BlockCutVertex) ∈ T ∧
        v ∈ (B₁ : Set V) ∧ v ∈ (B₂ : Set V) := by
  classical
  constructor
  · rintro ⟨hv, hcT⟩
    exact hT.2.2 ⟨v, hv⟩ hcT
  · rintro ⟨B₁, B₂, hne, hB₁T, hB₂T, hv₁, hv₂⟩
    have hne_set : (B₁ : Set V) ≠ (B₂ : Set V) := fun h ↦ hne (Subtype.ext h)
    have hv : G.IsCutVertex v := B₁.2.isCutVertex_of_ne B₂.2 hne_set hv₁ hv₂
    refine ⟨hv, ?_⟩
    let c : G.CutVertex := ⟨v, hv⟩
    have hadj₁ : G.blockCutGraph.Adj (.inl B₁) (.inr c) :=
      (G.blockCutGraph_adj_block_cutVertex B₁ c).mpr hv₁
    have hadj₂ : G.blockCutGraph.Adj (.inr c) (.inl B₂) :=
      (G.blockCutGraph_adj_cutVertex_block c B₂).mpr hv₂
    let r₁ : G.blockCutGraph.Walk (.inl B₁) (.inl B₂) := Walk.cons hadj₁ (Walk.cons hadj₂ .nil)
    have hr₁ : r₁.IsPath := by
      rw [Walk.isPath_def]
      simp [r₁, hne]
    obtain ⟨q⟩ := hT.2.1.preconnected ⟨.inl B₁, hB₁T⟩ ⟨.inl B₂, hB₂T⟩
    have hr₂ : (q.bypass.map (Embedding.induce T).toHom).IsPath :=
      q.bypass_isPath.map Subtype.val_injective
    have hr_eq : r₁ = q.bypass.map (Embedding.induce T).toHom :=
      Subtype.mk.inj ((G.blockCutGraph_isAcyclic.subsingleton_path (.inl B₁) (.inl B₂)).elim
        ⟨r₁, hr₁⟩ ⟨_, hr₂⟩)
    have hc_mem : (.inr c : G.BlockCutVertex) ∈
        (q.bypass.map (Embedding.induce T).toHom).support := by
      rw [← hr_eq]
      simp [r₁]
    exact mem_of_mem_support_map_induce hc_mem

private def subtreeNodeCarrier : G.BlockCutVertex → Set V
  | .inl B => (B : Set V)
  | .inr c => {(c : V)}

private lemma exists_walk_in_blockUnion_prop {T : Set G.BlockCutVertex} {P : V → Prop}
    (hstep : ∀ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ T →
      ∀ a z : V, a ∈ (B : Set V) → z ∈ (B : Set V) → P a → P z →
        ∃ p : G.Walk a z, ∀ y ∈ p.support, y ∈ (B : Set V) ∧ P y)
    (hcutP : ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ T → P c.1)
    {t t' : T} (q : (G.blockCutGraph.induce T).Walk t t') {B₀ : G.BlockVertex}
    {hB₀T : (.inl B₀ : G.BlockCutVertex) ∈ T} (ht' : t' = ⟨.inl B₀, hB₀T⟩) {z₀ : V}
    (hz₀ : z₀ ∈ (B₀ : Set V)) (hz₀P : P z₀)
    {a : V} (ha : a ∈ subtreeNodeCarrier t.1) (haP : P a) :
    ∃ p : G.Walk a z₀, ∀ y ∈ p.support, y ∈ G.blockUnion T ∧ P y := by
  induction q generalizing a with
  | nil =>
    subst ht'
    obtain ⟨p, hp⟩ := hstep B₀ hB₀T a z₀ ha hz₀ haP hz₀P
    exact ⟨p, fun y hy ↦ ⟨subset_blockUnion_of_mem hB₀T (hp y hy).1, (hp y hy).2⟩⟩
  | @cons u w _ hadj _ ih =>
    have hadj' : G.blockCutGraph.Adj u.1 w.1 := induce_adj.mp hadj
    rcases hu_eq : u.1 with Bu | cu <;> rcases hw_eq : w.1 with Bw | cw
    · rw [hu_eq, hw_eq] at hadj'
      exact (G.not_blockCutGraph_adj_block_block Bu Bw hadj').elim
    · rw [hu_eq, hw_eq] at hadj'
      rw [hu_eq] at ha
      have hBuT : (.inl Bu : G.BlockCutVertex) ∈ T := hu_eq ▸ u.2
      have hcwP : P cw.1 := hcutP cw (hw_eq ▸ w.2)
      obtain ⟨r, hr⟩ := hstep Bu hBuT a cw.1 ha
        ((G.blockCutGraph_adj_block_cutVertex Bu cw).mp hadj') haP hcwP
      obtain ⟨p', hp'⟩ := ih ht' (by rw [hw_eq]; exact Set.mem_singleton _) hcwP
      refine ⟨r.append p', fun y hy ↦ ?_⟩
      rcases (Walk.mem_support_append_iff r p').mp hy with hy | hy
      · exact ⟨subset_blockUnion_of_mem hBuT (hr y hy).1, (hr y hy).2⟩
      · exact hp' y hy
    · rw [hu_eq, hw_eq] at hadj'
      rw [hu_eq] at ha
      obtain rfl : a = (cu : V) := Set.mem_singleton_iff.mp ha
      exact ih ht' (by rw [hw_eq]; exact (G.blockCutGraph_adj_cutVertex_block cu Bw).mp hadj') haP
    · rw [hu_eq, hw_eq] at hadj'
      exact (G.not_blockCutGraph_adj_cutVertex_cutVertex cu cw hadj').elim

private lemma exists_walk_in_blockUnion_avoiding {T : Set G.BlockCutVertex} {t t' : T}
    (q : (G.blockCutGraph.induce T).Walk t t') {B₀ : G.BlockVertex}
    {hB₀T : (.inl B₀ : G.BlockCutVertex) ∈ T} (ht' : t' = ⟨.inl B₀, hB₀T⟩) {x z₀ : V}
    (hz₀ : z₀ ∈ (B₀ : Set V)) (hz₀x : z₀ ≠ x)
    (hcut_ne : ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ T → (c : V) ≠ x)
    {a : V} (ha : a ∈ subtreeNodeCarrier t.1) (hax : a ≠ x) :
    ∃ p : G.Walk a z₀, ∀ y ∈ p.support, y ∈ G.blockUnion T ∧ y ≠ x :=
  exists_walk_in_blockUnion_prop
    (fun B _ _ _ haB hzB haP hzP ↦
      exists_walk_forall_mem_support_mem_and_ne B.2.connected B.2.not_isCutVertex haB hzB haP hzP)
    hcut_ne q ht' hz₀ hz₀x ha hax

/-- For any block-leaf subtree `T`, the induced subgraph `G.induce (G.blockUnion T)` is
connected. -/
theorem IsBlockLeafSubtree.connected_induce_blockUnion {T : Set G.BlockCutVertex}
    (hT : G.IsBlockLeafSubtree T) : (G.induce (G.blockUnion T)).Connected := by
  have : Nonempty (G.blockUnion T) := hT.nonempty_blockUnion.to_subtype
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨Bu, hBuT, huBu⟩ := mem_blockUnion_iff.mp u.2
  obtain ⟨Bw, hBwT, hwBw⟩ := mem_blockUnion_iff.mp w.2
  obtain ⟨q⟩ := hT.2.1.preconnected ⟨.inl Bu, hBuT⟩ ⟨.inl Bw, hBwT⟩
  obtain ⟨p, hp⟩ := exists_walk_in_blockUnion_prop (P := fun _ ↦ True)
    (fun B _ a z haB hzB _ _ ↦
      let ⟨r⟩ := B.2.connected.preconnected ⟨a, haB⟩ ⟨z, hzB⟩
      ⟨r.map (Embedding.induce (B : Set V)).toHom,
        fun _ hy ↦ ⟨mem_of_mem_support_map_induce hy, trivial⟩⟩)
    (fun _ _ ↦ trivial) q rfl hwBw trivial huBu trivial
  exact ⟨p.induce (G.blockUnion T) fun y hy ↦ (hp y hy).1⟩

/-- For any block-leaf subtree `T` and `x : G.blockUnion T`, `x` is a cut vertex of
`G.induce (G.blockUnion T)` if and only if `x.1` belongs to two distinct blocks in `T`. -/
theorem IsBlockLeafSubtree.isCutVertex_induce_blockUnion_iff_exists_blocks
    {T : Set G.BlockCutVertex} (hT : G.IsBlockLeafSubtree T) (x : G.blockUnion T) :
    (G.induce (G.blockUnion T)).IsCutVertex x ↔
      ∃ B₁ B₂ : G.BlockVertex, B₁ ≠ B₂ ∧
        (.inl B₁ : G.BlockCutVertex) ∈ T ∧ (.inl B₂ : G.BlockCutVertex) ∈ T ∧
        x.1 ∈ (B₁ : Set V) ∧ x.1 ∈ (B₂ : Set V) := by
  classical
  constructor
  · intro hcut
    by_contra hno
    let x₀ : V := x.1
    obtain ⟨B₀, hB₀T, hxB₀⟩ := mem_blockUnion_iff.mp x.2
    have huniq : ∀ B : G.BlockVertex, (.inl B : G.BlockCutVertex) ∈ T →
        x₀ ∈ (B : Set V) → B = B₀ := by
      intro B hBT hxB
      by_contra hne
      exact hno ⟨B, B₀, hne, hBT, hB₀T, hxB, hxB₀⟩
    have hcut_ne : ∀ c : G.CutVertex, (.inr c : G.BlockCutVertex) ∈ T → (c : V) ≠ x₀ := by
      intro c hcT hcx
      obtain ⟨B₁, B₂, hne, hB₁T, hB₂T, hc₁, hc₂⟩ := hT.2.2 c hcT
      rw [hcx] at hc₁ hc₂
      exact hne ((huniq B₁ hB₁T hc₁).trans (huniq B₂ hB₂T hc₂).symm)
    by_cases hother : ∃ z₀ ∈ (B₀ : Set V), z₀ ≠ x₀
    · obtain ⟨z₀, hz₀B₀, hz₀x⟩ := hother
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
      obtain ⟨a, b, hax, hbx, -, hall⟩ := hcut
      obtain ⟨Ba, hBaT, haBa⟩ := mem_blockUnion_iff.mp a.2
      obtain ⟨Bb, hBbT, hbBb⟩ := mem_blockUnion_iff.mp b.2
      obtain ⟨qa⟩ := hT.2.1.preconnected ⟨.inl Ba, hBaT⟩ ⟨.inl B₀, hB₀T⟩
      obtain ⟨qb⟩ := hT.2.1.preconnected ⟨.inl Bb, hBbT⟩ ⟨.inl B₀, hB₀T⟩
      obtain ⟨pa, hpa⟩ := exists_walk_in_blockUnion_avoiding qa rfl hz₀B₀ hz₀x hcut_ne haBa
        (fun h ↦ hax (Subtype.ext h))
      obtain ⟨pb, hpb⟩ := exists_walk_in_blockUnion_avoiding qb rfl hz₀B₀ hz₀x hcut_ne hbBb
        (fun h ↦ hbx (Subtype.ext h))
      have hcomb : ∀ y ∈ (pa.append pb.reverse).support, y ∈ G.blockUnion T ∧ y ≠ x₀ := by
        intro y hy
        rcases (Walk.mem_support_append_iff pa pb.reverse).mp hy with hy | hy
        · exact hpa y hy
        · exact hpb y (by simpa [Walk.support_reverse] using hy)
      have hx_mem := hall ((pa.append pb.reverse).induce (G.blockUnion T)
        fun y hy ↦ (hcomb y hy).1)
      rw [Walk.support_induce, List.mem_attachWith] at hx_mem
      exact (hcomb x₀ hx_mem).2 rfl
    · push Not at hother
      have hB₀_eq : (B₀ : Set V) = {x₀} :=
        Set.eq_singleton_iff_unique_mem.mpr ⟨hxB₀, hother⟩
      have hiso : G.IsIsolated x₀ :=
        (G.isBlock_singleton_iff_isIsolated x₀).mp (hB₀_eq ▸ B₀.2)
      have hT_eq : T = {(.inl B₀ : G.BlockCutVertex)} := by
        ext t
        simp only [Set.mem_singleton_iff]
        refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hB₀T⟩
        obtain ⟨q⟩ := hT.2.1.preconnected ⟨.inl B₀, hB₀T⟩ ⟨t, ht⟩
        cases q with
        | nil => rfl
        | @cons _ w _ hadj _ =>
          have hadj' : G.blockCutGraph.Adj (.inl B₀) w.1 := induce_adj.mp hadj
          rcases hw : w.1 with Bw | cw
          · rw [hw] at hadj'
            exact (G.not_blockCutGraph_adj_block_block B₀ Bw hadj').elim
          · rw [hw] at hadj'
            have hcw : (cw : V) ∈ (B₀ : Set V) :=
              (G.blockCutGraph_adj_block_cutVertex B₀ cw).mp hadj'
            rw [hB₀_eq, Set.mem_singleton_iff] at hcw
            exact (cw.2.not_isIsolated (hcw ▸ hiso)).elim
      have hU_eq : G.blockUnion T = {x₀} := by
        rw [hT_eq, blockUnion_singleton_inl, hB₀_eq]
      rw [isCutVertex_iff_exists_forall_walk_mem_support] at hcut
      obtain ⟨a, -, hax, -, -, -⟩ := hcut
      have ha_mem : a.1 ∈ ({x₀} : Set V) := hU_eq ▸ a.2
      exact hax (Subtype.ext (Set.mem_singleton_iff.mp ha_mem))
  · rintro ⟨B₁, B₂, hne, hB₁T, hB₂T, hx₁, hx₂⟩
    have hne_set : (B₁ : Set V) ≠ (B₂ : Set V) := fun h ↦ hne (Subtype.ext h)
    obtain ⟨a, ha₁, hxa⟩ := B₁.2.exists_adj_of_ne B₂.2 hne_set hx₁ hx₂
    obtain ⟨b, hb₂, hxb⟩ := B₂.2.exists_adj_of_ne B₁.2 hne_set.symm hx₂ hx₁
    let aU : G.blockUnion T := ⟨a, subset_blockUnion_of_mem hB₁T ha₁⟩
    let bU : G.blockUnion T := ⟨b, subset_blockUnion_of_mem hB₂T hb₂⟩
    have hadj_xa : (G.induce (G.blockUnion T)).Adj x aU := induce_adj.mpr hxa
    have hadj_xb : (G.induce (G.blockUnion T)).Adj x bU := induce_adj.mpr hxb
    rw [isCutVertex_iff_exists_forall_walk_mem_support]
    refine ⟨aU, bU, hadj_xa.ne', hadj_xb.ne', hadj_xa.symm.reachable.trans hadj_xb.reachable,
      fun p ↦ mem_support_of_mem_support_map_induce
        (B₁.2.mem_support_of_ne B₂.2 hne_set hx₁ hx₂ ha₁ hb₂
          (p.map (Embedding.induce (G.blockUnion T)).toHom))⟩

/-- **Induced cut-vertex characterization on block-leaf subtrees.** For any block-leaf subtree `T`
of `G` and any `x : G.blockUnion T`, `x` is a cut vertex of `G.induce (G.blockUnion T)` if and only
if `x.1` is a cut vertex of `G` whose cut-vertex node lies in `T`. -/
theorem IsBlockLeafSubtree.isCutVertex_induce_blockUnion_iff
    {T : Set G.BlockCutVertex} (hT : G.IsBlockLeafSubtree T) (x : G.blockUnion T) :
    (G.induce (G.blockUnion T)).IsCutVertex x ↔
      ∃ hx : G.IsCutVertex x.1, (.inr ⟨x.1, hx⟩ : G.BlockCutVertex) ∈ T :=
  (hT.isCutVertex_induce_blockUnion_iff_exists_blocks x).trans
    (hT.exists_inr_mem_iff_exists_blocks x.1).symm

end BlockLeafSubtree

/-! ### 5. Leaf-block complements, missing leaf blocks, and Gallai--Harary identities -/

section LeafAndGallai

variable {V : Type u} {G : SimpleGraph V}

/-- Deleting the non-cut interior `B \ {z}` of a leaf block `B` with cut vertex `z ∈ B` yields a
proper subset of `Set.univ`. -/
theorem IsLeafBlock.univ_diff_diff_ne_univ {B : Set V} (hB : IsLeafBlock G B) {z : V}
    (hz : G.IsCutVertex z) (hzB : z ∈ B) : Set.univ \ (B \ {z}) ≠ Set.univ := by
  obtain ⟨y, hyB, hzy⟩ := hB.isBlock.exists_adj_of_not_isIsolated_mem hz.not_isIsolated hzB
  intro hEq
  have hy : y ∈ Set.univ := Set.mem_univ y
  rw [← hEq] at hy
  exact hy.2 ⟨hyB, hzy.ne'⟩

/-- Every leaf block of a finite graph has cardinality at least `2`. -/
theorem IsLeafBlock.two_le_ncard [Finite V] {B : Set V} (hB : IsLeafBlock G B) : 2 ≤ B.ncard := by
  obtain ⟨z, ⟨hz, hzB⟩, -⟩ := hB.existsUnique_cutVertex
  obtain ⟨y, hyB, hzy⟩ := hB.isBlock.exists_adj_of_not_isIsolated_mem hz.not_isIsolated hzB
  have hsub : ({z, y} : Set V) ⊆ B := by
    rintro x (rfl | rfl) <;> assumption
  have hpair : ({z, y} : Set V).ncard = 2 := Set.ncard_pair hzy.ne
  exact hpair ▸ Set.ncard_le_ncard hsub (Set.toFinite B)

/-- Every leaf block of a finite graph has strictly fewer vertices than `G`. -/
theorem IsLeafBlock.ncard_lt_natCard [Finite V] {B : Set V} (hB : IsLeafBlock G B) :
    B.ncard < Nat.card V := by
  obtain ⟨z, ⟨hz, hzB⟩, -⟩ := hB.existsUnique_cutVertex
  obtain ⟨B₁, B₂, hB₁, hB₂, hne, hz₁, hz₂⟩ := hz.exists_isBlock_ne
  obtain ⟨C, hC, hBC, hzC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B ∧ z ∈ C := by
    by_cases h : B₁ = B
    · exact ⟨B₂, hB₂, h ▸ hne.symm, hz₂⟩
    · exact ⟨B₁, hB₁, h, hz₁⟩
  obtain ⟨x, hxC, hzx⟩ := hC.exists_adj_of_ne hB.isBlock hBC hzC hzB
  have hxB : x ∉ B := fun hxB ↦ hBC (hC.eq_of_adj_mem hB.isBlock hzx hzC hxC hzB hxB)
  have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_of_subset (Set.subset_univ B) |>.mpr
    ⟨x, Set.mem_univ x, hxB⟩) (Set.toFinite Set.univ)
  rwa [Set.ncard_univ] at hlt

/-- **Path-closedness of a pruned leaf-block complement.** In a simple graph, every simple
path with endpoints in `Set.univ \ (B \ {z})` (where `B` is a leaf block with cut vertex `z ∈ B`)
stays entirely inside `Set.univ \ (B \ {z})`. -/
theorem IsLeafBlock.mem_compl_diff_of_isPath {B : Set V} (hB : IsLeafBlock G B)
    {z : V} (hz : G.IsCutVertex z) (hzB : z ∈ B) {u w : V}
    (hu : u ∈ Set.univ \ (B \ {z})) (hw : w ∈ Set.univ \ (B \ {z}))
    {p : G.Walk u w} (hp : p.IsPath) {v : V} (hv : v ∈ p.support) :
    v ∈ Set.univ \ (B \ {z}) := by
  classical
  refine ⟨Set.mem_univ v, ?_⟩
  rintro ⟨hvB, hvz⟩
  obtain ⟨p₁, p₂, -, -, hp_eq⟩ := hp.mem_support_iff_exists_append.mp hv
  have hz₁ : z ∈ p₁.support := by
    by_cases huB : u ∈ B
    · have huz : u = z := by_contra fun hne ↦ hu.2 ⟨huB, hne⟩
      exact huz ▸ p₁.start_mem_support
    · simpa [Walk.support_reverse] using
        hB.mem_support_of_mem_of_notMem hz hzB hvB huB p₁.reverse
  have hz₂ : z ∈ p₂.support := by
    by_cases hwB : w ∈ B
    · have hwz : w = z := by_contra fun hne ↦ hw.2 ⟨hwB, hne⟩
      exact hwz ▸ p₂.end_mem_support
    · exact hB.mem_support_of_mem_of_notMem hz hzB hvB hwB p₂
  exact (hp_eq ▸ hp).ne_of_mem_support_of_append (Ne.symm hvz) hz₁ hz₂ rfl

/-- On a finite vertex type, deleting `B \ {z}` from `Set.univ` leaves `Nat.card V - B.ncard + 1`
vertices. -/
theorem IsLeafBlock.ncard_univ_diff_diff [Finite V] {B : Set V} (hB : IsLeafBlock G B)
    {z : V} (hzB : z ∈ B) :
    (Set.univ \ (B \ {z})).ncard = Nat.card V - B.ncard + 1 := by
  have h2 : 2 ≤ B.ncard := SimpleGraph.IsLeafBlock.two_le_ncard hB
  have hlt : B.ncard < Nat.card V := SimpleGraph.IsLeafBlock.ncard_lt_natCard hB
  rw [Set.ncard_sdiff (Set.subset_univ _) (Set.toFinite _), Set.ncard_univ,
    Set.ncard_sdiff_singleton_of_mem hzB]
  omega

/-- Deleting a leaf block `.inl ⟨B, hB.isBlock⟩` from `G.BlockCutVertex` has block union equal to
`Set.univ \ (B \ {z})`. -/
theorem IsLeafBlock.blockUnion_compl_singleton_eq {B : Set V} (hB : IsLeafBlock G B)
    {z : V} (hz : G.IsCutVertex z) (hzB : z ∈ B) :
    G.blockUnion ({(.inl ⟨B, hB.isBlock⟩ : G.BlockCutVertex)}ᶜ) = Set.univ \ (B \ {z}) := by
  ext x
  simp only [mem_blockUnion_iff, Set.mem_compl_iff, Set.mem_singleton_iff, Sum.inl.injEq,
    Set.mem_sdiff, Set.mem_univ, true_and]
  constructor
  · rintro ⟨C, hCB, hxC⟩ ⟨hxB, hxz⟩
    have hCB_set : B ≠ (C : Set V) := fun hEq ↦ hCB (Subtype.ext hEq.symm)
    exact Set.disjoint_left.mp (hB.disjoint_diff_of_isBlock C.2 hCB_set hz hzB) ⟨hxB, hxz⟩ hxC
  · intro hx
    by_cases hxB : x ∈ B
    · have hxz : x = z := by_contra fun hne ↦ hx ⟨hxB, hne⟩
      subst hxz
      obtain ⟨B₁, B₂, hB₁, hB₂, hne, hz₁, hz₂⟩ := hz.exists_isBlock_ne
      by_cases h1 : B₁ = B
      · exact ⟨⟨B₂, hB₂⟩, fun hEq ↦ hne (h1.trans (congrArg Subtype.val hEq).symm), hz₂⟩
      · exact ⟨⟨B₁, hB₁⟩, fun hEq ↦ h1 (congrArg Subtype.val hEq), hz₁⟩
    · obtain ⟨C, hC, hxC⟩ := G.exists_isBlock_mem x
      refine ⟨⟨C, hC⟩, fun hEq ↦ ?_, hxC⟩
      have hCB : C = B := congrArg Subtype.val hEq
      exact hxB (hCB ▸ hxC)

/-- In a connected graph, deleting the non-cut interior `B \ {z}` of a leaf block `B` leaves
a connected induced subgraph. -/
theorem IsLeafBlock.connected_induce_univ_diff_diff (hG : G.Connected) {B : Set V}
    (hB : IsLeafBlock G B) {z : V} (hz : G.IsCutVertex z) (hzB : z ∈ B) :
    (G.induce (Set.univ \ (B \ {z}))).Connected := by
  classical
  let W : Set V := Set.univ \ (B \ {z})
  have : Nonempty W := ⟨⟨z, Set.mem_univ z, fun h ↦ h.2 rfl⟩⟩
  refine ⟨fun u w ↦ ?_⟩
  obtain ⟨q⟩ := hG u.1 w.1
  exact ⟨q.bypass.induce W fun v hv ↦
    SimpleGraph.IsLeafBlock.mem_compl_diff_of_isPath hB hz hzB u.2 w.2 q.bypass_isPath hv⟩

/-- A finite connected simple graph has a cut vertex if and only if it has at least `3` vertices
and is not `2`-vertex-connected. -/
theorem exists_isCutVertex_iff [Finite V] (hG : G.Connected) :
    (∃ c, G.IsCutVertex c) ↔ 3 ≤ Nat.card V ∧ ¬G.IsVertexConnected 2 := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨?_, fun h2 ↦ (isVertexConnected_two_iff.mp h2).2.2 c hc⟩
    obtain ⟨u, w, huc, hwc, -, hall⟩ := isCutVertex_iff_exists_forall_walk_mem_support.mp hc
    have huw : u ≠ w := by
      rintro rfl
      have hc_mem := hall .nil
      simp only [Walk.support_nil, List.mem_singleton] at hc_mem
      exact huc hc_mem.symm
    have hcard : ({u, w, c} : Set V).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [huw, huc]) (Set.toFinite _),
        Set.ncard_pair hwc]
    have hle := Set.ncard_le_ncard (Set.subset_univ ({u, w, c} : Set V)) (Set.toFinite Set.univ)
    rwa [hcard, Set.ncard_univ] at hle
  · rintro ⟨h3, hnot2⟩
    by_contra hnocut
    push Not at hnocut
    apply hnot2
    rw [isVertexConnected_two_iff, ENat.card_eq_coe_natCard]
    exact ⟨by exact_mod_cast h3, hG, hnocut⟩

/-- In a finite tree `H`, every nonempty proper subset `T ≠ Set.univ` inducing a connected subgraph
has an exterior vertex `ℓ ∉ T` of degree `1` in `H`. -/
theorem IsTree.exists_notMem_and_degree_eq_one {W : Type*} {H : SimpleGraph W} [Finite W]
    [H.LocallyFinite] (hH : H.IsTree) {T : Set W} (hTne : T.Nonempty)
    (hTconn : (H.induce T).Connected) (hTproper : T ≠ Set.univ) :
    ∃ ℓ, ℓ ∉ T ∧ H.degree ℓ = 1 := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨t₀, ht₀⟩ := hTne
  let uPath : ∀ x : W, H.Walk t₀ x := fun x ↦ (hH.connected t₀ x).some.bypass
  have huPath : ∀ x : W, (uPath x).IsPath := fun x ↦ (hH.connected t₀ x).some.bypass_isPath
  have hcompl_ne : (Tᶜ : Set W).toFinset.Nonempty :=
    Set.toFinset_nonempty.mpr (Set.nonempty_compl.mpr hTproper)
  obtain ⟨ℓ, hℓ_fin, hmax⟩ :=
    (Tᶜ : Set W).toFinset.exists_max_image (fun x ↦ (uPath x).length) hcompl_ne
  have hℓ : ℓ ∉ T := by simpa using hℓ_fin
  have ht₀ℓ : t₀ ≠ ℓ := fun hEq ↦ hℓ (hEq ▸ ht₀)
  cases hrev : (uPath ℓ).reverse with
  | nil => exact (ht₀ℓ rfl).elim
  | @cons _ u _ hadj q =>
    refine ⟨ℓ, hℓ, degree_eq_one_iff_existsUnique_adj.mpr ⟨u, hadj, fun y hy ↦ ?_⟩⟩
    by_cases hyp : y ∈ (uPath ℓ).support
    · obtain ⟨p₁, p₂, -, hp₂, hp_eq⟩ := (huPath ℓ).mem_support_iff_exists_append.mp hyp
      have hp₂_rev : p₂.reverse = hy.toWalk :=
        Subtype.mk.inj ((hH.isAcyclic.subsingleton_path ℓ y).elim
          ⟨p₂.reverse, hp₂.reverse⟩ ⟨hy.toWalk, hy.isPath_toWalk⟩)
      have hsnd : (uPath ℓ).reverse.snd = y := by
        rw [hp_eq, Walk.reverse_append, hp₂_rev]
        simp [Adj.toWalk]
      have hsnd' : (uPath ℓ).reverse.snd = u := by
        rw [hrev]
        simp
      exact hsnd.symm.trans hsnd'
    · let py : H.Walk t₀ y := (uPath ℓ).concat hy
      have hpy : py.IsPath := (huPath ℓ).concat hyp hy
      have hy_notMem : y ∉ T := by
        intro hyT
        obtain ⟨qT⟩ := hTconn.preconnected ⟨t₀, ht₀⟩ ⟨y, hyT⟩
        have hrT : (qT.bypass.map (Embedding.induce T).toHom).IsPath :=
          qT.bypass_isPath.map Subtype.val_injective
        have hEq : py = qT.bypass.map (Embedding.induce T).toHom :=
          Subtype.mk.inj ((hH.isAcyclic.subsingleton_path t₀ y).elim ⟨py, hpy⟩ ⟨_, hrT⟩)
        have hℓ_mem : ℓ ∈ (qT.bypass.map (Embedding.induce T).toHom).support := by
          rw [← hEq]
          change ℓ ∈ ((uPath ℓ).concat hy).support
          rw [Walk.support_concat, List.mem_append]
          exact Or.inl (uPath ℓ).end_mem_support
        exact hℓ (mem_of_mem_support_map_induce hℓ_mem)
      have hle := hmax y (by simpa using hy_notMem)
      have huniq_y : uPath y = py :=
        Subtype.mk.inj ((hH.isAcyclic.subsingleton_path t₀ y).elim ⟨uPath y, huPath y⟩ ⟨py, hpy⟩)
      rw [huniq_y] at hle
      have hlen_py : py.length = (uPath ℓ).length + 1 := Walk.length_concat _ _
      omega

private lemma degree_blockCutGraph_inr_ne_one (c : G.CutVertex)
    [Fintype ↑(G.blockCutGraph.neighborSet (.inr c))] :
    G.blockCutGraph.degree (.inr c) ≠ 1 := by
  intro hdeg
  rw [degree_eq_one_iff_existsUnique_adj] at hdeg
  obtain ⟨_, _, huniq⟩ := hdeg
  obtain ⟨B, C, hB, hC, hBC, hcB, hcC⟩ := c.2.exists_isBlock_ne
  have h1 : (Sum.inl ⟨B, hB⟩ : G.BlockCutVertex) = Sum.inl ⟨C, hC⟩ :=
    (huniq (.inl ⟨B, hB⟩) ((G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).mpr hcB)).trans
      (huniq (.inl ⟨C, hC⟩) ((G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hcC)).symm
  exact hBC (congrArg Subtype.val (Sum.inl.inj h1))

/-- **Missing leaf block outside a proper subtree.** In a finite connected simple graph `G`, if
`T ⊆ G.BlockCutVertex` is nonempty, induces a connected subgraph of `G.blockCutGraph`, and satisfies
`G.blockUnion T ≠ Set.univ`, then there exists a leaf block `B` of `G` with unique cut vertex
`z ∈ B` such that `.inl ⟨B, hB.isBlock⟩ ∉ T` and `Disjoint (B \ {z}) (G.blockUnion T)`. -/
theorem exists_isLeafBlock_notMem_of_blockUnion_ne_univ [Finite V] (hG : G.Connected)
    {T : Set G.BlockCutVertex} (hTne : T.Nonempty)
    (hTconn : (G.blockCutGraph.induce T).Connected) (hTproper : G.blockUnion T ≠ Set.univ) :
    ∃ (B : Set V) (z : V) (hB : IsLeafBlock G B),
      G.IsCutVertex z ∧ z ∈ B ∧ (.inl ⟨B, hB.isBlock⟩ : G.BlockCutVertex) ∉ T ∧
        Disjoint (B \ {z}) (G.blockUnion T) := by
  classical
  let _ : Fintype G.BlockCutVertex := Fintype.ofFinite _
  have hT_ne_univ : T ≠ Set.univ := by
    rintro rfl
    exact hTproper G.blockUnion_univ
  have htree : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hG
  obtain ⟨ℓ, hℓT, hdeg⟩ := htree.exists_notMem_and_degree_eq_one hTne hTconn hT_ne_univ
  rcases ℓ with B | c
  · have hleaf : IsLeafBlock G B.1 := isLeafBlock_iff_degree_blockCutGraph_eq_one.mpr hdeg
    obtain ⟨z, ⟨hz, hzB⟩, -⟩ := hleaf.existsUnique_cutVertex
    refine ⟨B.1, z, hleaf, hz, hzB, hℓT, Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨C, hCT, hxC⟩ := mem_blockUnion_iff.mp hx₂
    have hBC : B.1 ≠ C.1 := fun hEq ↦ hℓT (Subtype.ext hEq ▸ hCT)
    exact Set.disjoint_left.mp (hleaf.disjoint_diff_of_isBlock C.2 hBC hz hzB) hx₁ hxC
  · exact (degree_blockCutGraph_inr_ne_one c hdeg).elim

/-- **Gallai--Harary total block-size identity.** In a finite connected simple graph `G`, the sum
of `(B : Set V).ncard` over all blocks `B : G.BlockVertex` equals
`Nat.card V + Nat.card G.BlockVertex - 1`. -/
theorem Connected.finsum_ncard_block [Finite V] (hG : G.Connected) :
    (∑ᶠ B : G.BlockVertex, (B : Set V).ncard) =
      Nat.card V + Nat.card G.BlockVertex - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  let _ : Fintype G.CutVertex := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  have htree : G.blockCutGraph.IsTree := blockCutGraph_isTree_iff.mpr hG
  have hedge_tree : G.blockCutGraph.edgeFinset.card + 1 =
      Fintype.card G.BlockVertex + Fintype.card G.CutVertex := by
    rw [htree.card_edgeFinset]
    exact Fintype.card_sum
  let IncCut := Σ c : G.CutVertex, {B : G.BlockVertex // (c : V) ∈ (B : Set V)}
  have hbij_edge : Function.Bijective
      (fun p : IncCut ↦ (⟨s(.inr p.1, .inl p.2.1),
        (G.blockCutGraph_adj_cutVertex_block p.1 p.2.1).mpr p.2.2⟩ :
          G.blockCutGraph.edgeSet)) := by
    refine ⟨fun ⟨c₁, B₁, h₁⟩ ⟨c₂, B₂, h₂⟩ heq ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hs := Subtype.mk.inj heq
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hc, hB⟩ | ⟨hbad, -⟩
      · obtain rfl : c₁ = c₂ := Sum.inr.inj hc
        obtain rfl : B₁ = B₂ := Sum.inl.inj hB
        rfl
      · cases hbad
    · induction e using Sym2.ind with | _ x y => ?_
      rcases x with B | c <;> rcases y with C | d
      · exact (G.not_blockCutGraph_adj_block_block B C he).elim
      · exact ⟨⟨d, B, (G.blockCutGraph_adj_block_cutVertex B d).mp he⟩, Subtype.ext Sym2.eq_swap⟩
      · exact ⟨⟨c, C, (G.blockCutGraph_adj_cutVertex_block c C).mp he⟩, rfl⟩
      · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d he).elim
  have hcard_edge : G.blockCutGraph.edgeFinset.card = Fintype.card IncCut := by
    rw [← Fintype.card_coe G.blockCutGraph.edgeFinset,
      Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_edgeFinset)]
    exact (Fintype.card_of_bijective hbij_edge).symm
  have hfubini : (∑ B : G.BlockVertex, (B : Set V).ncard) =
      ∑ v : V, (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card := by
    calc (∑ B : G.BlockVertex, (B : Set V).ncard)
        = ∑ B : G.BlockVertex, (Finset.univ.filter fun v : V ↦ v ∈ (B : Set V)).card := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [Set.ncard_eq_toFinset_card']
          congr 1
          ext v
          simp
      _ = ∑ B : G.BlockVertex, ∑ v : V, if v ∈ (B : Set V) then 1 else 0 := by
          simp only [Finset.card_filter]
      _ = ∑ v : V, ∑ B : G.BlockVertex, if v ∈ (B : Set V) then 1 else 0 := Finset.sum_comm
      _ = ∑ v : V, (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card := by
          simp only [Finset.card_filter]
  have hnoncut_one : ∀ v : V, ¬G.IsCutVertex v →
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card = 1 := by
    intro v hv
    obtain ⟨B, ⟨hB, hvB⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hv
    rw [Finset.card_eq_one]
    refine ⟨⟨B, hB⟩, ?_⟩
    ext C
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hC ↦ Subtype.ext (huniq C.1 ⟨C.2, hC⟩), fun hEq ↦ hEq ▸ hvB⟩
  have hcut_sum : (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.IsCutVertex v),
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
      Fintype.card IncCut := by
    rw [Fintype.card_sigma]
    refine (Finset.sum_bij (fun v hv ↦ (⟨v, (Finset.mem_filter.mp hv).2⟩ : G.CutVertex))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun c _ ↦ ⟨c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
      (fun c _ ↦ ?_))
    exact (Fintype.card_subtype _).symm
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun v : V ↦ G.IsCutVertex v)
    (f := fun v : V ↦ (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card)).symm
  have hnot_sum : (∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v),
      (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
      Fintype.card V - Fintype.card G.CutVertex := by
    have h1 : (∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v),
        (Finset.univ.filter fun B : G.BlockVertex ↦ v ∈ (B : Set V)).card) =
        (Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v)).card := by
      calc _ = ∑ _v ∈ Finset.univ.filter (fun v : V ↦ ¬G.IsCutVertex v), 1 :=
            Finset.sum_congr rfl fun v hv ↦ hnoncut_one v (Finset.mem_filter.mp hv).2
        _ = _ := by simp
    rw [h1]
    have hpart := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
      (p := fun v : V ↦ G.IsCutVertex v) (f := fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hpart
    have hcut_card : (Finset.univ.filter fun v : V ↦ G.IsCutVertex v).card =
        Fintype.card G.CutVertex := (Fintype.card_subtype _).symm
    omega
  have hc_le_v : Fintype.card G.CutVertex ≤ Fintype.card V := Fintype.card_subtype_le _
  have hv_pos : 1 ≤ Fintype.card V := by
    have : Nonempty V := hG.nonempty
    exact Fintype.card_pos
  rw [hfubini, hsplit, hcut_sum, hnot_sum, ← hcard_edge,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  omega

/-- **Gallai--Harary excess block-size identity.** In a finite connected simple graph `G`,
`∑ᶠ B : G.BlockVertex, ((B : Set V).ncard - 1) = Nat.card V - 1`. -/
theorem Connected.finsum_ncard_block_sub_one [Finite V] (hG : G.Connected) :
    (∑ᶠ B : G.BlockVertex, ((B : Set V).ncard - 1)) = Nat.card V - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  have htot := hG.finsum_ncard_block
  rw [finsum_eq_sum_of_fintype] at htot ⊢
  have hpos_B : ∀ B : G.BlockVertex, 1 ≤ (B : Set V).ncard := fun B ↦
    (Set.ncard_pos (Set.toFinite _)).mpr B.2.nonempty
  have hadd : (∑ B : G.BlockVertex, ((B : Set V).ncard - 1)) + Fintype.card G.BlockVertex =
      ∑ B : G.BlockVertex, (B : Set V).ncard := by
    calc (∑ B : G.BlockVertex, ((B : Set V).ncard - 1)) + Fintype.card G.BlockVertex
        = ∑ B : G.BlockVertex, ((B : Set V).ncard - 1 + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ B : G.BlockVertex, (B : Set V).ncard :=
          Finset.sum_congr rfl fun B _ ↦ Nat.sub_add_cancel (hpos_B B)
  have hv_pos : 1 ≤ Nat.card V := by
    have : Nonempty V := hG.nonempty
    exact Nat.card_pos
  rw [Nat.card_eq_fintype_card (α := G.BlockVertex)] at htot
  omega

/-- In a finite nontrivial connected simple graph, the number of blocks is at most
`Nat.card V - 1`. -/
theorem Connected.natCard_blockVertex_le_pred [Finite V] [Nontrivial V] (hG : G.Connected) :
    Nat.card G.BlockVertex ≤ Nat.card V - 1 := by
  classical
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  have hex := hG.finsum_ncard_block_sub_one
  rw [finsum_eq_sum_of_fintype] at hex
  rw [← hex, Nat.card_eq_fintype_card (α := G.BlockVertex)]
  have h2 : ∀ B : G.BlockVertex, 1 ≤ (B : Set V).ncard - 1 := by
    intro B
    obtain ⟨v, hvB⟩ := B.2.nonempty
    have hnot_iso : ¬G.IsIsolated v := by
      obtain ⟨w, hvw⟩ := exists_ne v
      obtain ⟨p⟩ := hG v w
      cases p with
      | nil => exact (hvw rfl).elim
      | cons hadj _ => exact fun hiso ↦ hiso _ hadj
    obtain ⟨a, ha, b, hb, hab⟩ := B.2.nontrivial_of_not_isIsolated hvB hnot_iso
    have hcard2 : 2 ≤ (B : Set V).ncard :=
      (Set.one_lt_ncard_iff (Set.toFinite _)).mpr ⟨a, b, ha, hb, hab⟩
    omega
  calc Fintype.card G.BlockVertex
      = ∑ _B : G.BlockVertex, 1 := by simp
    _ ≤ ∑ B : G.BlockVertex, ((B : Set V).ncard - 1) := Finset.sum_le_sum fun B _ ↦ h2 B

/-- In any finite connected simple graph, `Nat.card G.BlockVertex ≤ Nat.card V`. -/
theorem Connected.natCard_blockVertex_le [Finite V] (hG : G.Connected) :
    Nat.card G.BlockVertex ≤ Nat.card V := by
  classical
  by_cases hnt : Nontrivial V
  · exact (hG.natCard_blockVertex_le_pred).trans (Nat.sub_le _ _)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    let _ : Fintype G.BlockVertex := Fintype.ofFinite _
    have : Subsingleton G.BlockVertex := ⟨fun B₁ B₂ ↦ by
      apply Subtype.ext
      obtain ⟨u, hu⟩ := B₁.2.nonempty
      obtain ⟨w, hw⟩ := B₂.2.nonempty
      ext x
      exact ⟨fun _ ↦ Subsingleton.elim w x ▸ hw, fun _ ↦ Subsingleton.elim u x ▸ hu⟩⟩
    have hv : 1 ≤ Nat.card V := by
      have : Nonempty V := hG.nonempty
      exact Nat.card_pos
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance |>.trans hv

/-- In any finite connected simple graph, `Nat.card G.BlockCutVertex ≤ 2 * Nat.card V`. -/
theorem Connected.natCard_blockCutVertex_le [Finite V] (hG : G.Connected) :
    Nat.card G.BlockCutVertex ≤ 2 * Nat.card V := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.BlockVertex := Fintype.ofFinite _
  let _ : Fintype G.CutVertex := Fintype.ofFinite _
  have hb : Nat.card G.BlockVertex ≤ Nat.card V := hG.natCard_blockVertex_le
  have hc : Nat.card G.CutVertex ≤ Nat.card V := by
    simpa [Nat.card_eq_fintype_card] using Fintype.card_subtype_le G.IsCutVertex
  have hsum : Nat.card G.BlockCutVertex = Nat.card G.BlockVertex + Nat.card G.CutVertex := by
    change Nat.card (G.BlockVertex ⊕ G.CutVertex) = _
    simp [Nat.card_eq_fintype_card]
  omega

/-- Sharp linear upper bound on total block sizes: in a finite connected simple graph `G`,
`∑ᶠ B : G.BlockVertex, (B : Set V).ncard ≤ 2 * Nat.card V - 1`. -/
theorem Connected.finsum_ncard_block_le_two_mul_sub_one [Finite V] (hG : G.Connected) :
    (∑ᶠ B : G.BlockVertex, (B : Set V).ncard) ≤ 2 * Nat.card V - 1 := by
  have htot := hG.finsum_ncard_block
  have hb := hG.natCard_blockVertex_le
  have hv : 1 ≤ Nat.card V := by
    have : Nonempty V := hG.nonempty
    exact Nat.card_pos
  omega

/-- Linear upper bound on total block sizes: in a finite connected simple graph `G`,
`∑ᶠ B : G.BlockVertex, (B : Set V).ncard ≤ 2 * Nat.card V`. -/
theorem Connected.finsum_ncard_block_le_two_mul [Finite V] (hG : G.Connected) :
    (∑ᶠ B : G.BlockVertex, (B : Set V).ncard) ≤ 2 * Nat.card V :=
  hG.finsum_ncard_block_le_two_mul_sub_one.trans (Nat.sub_le _ _)

end LeafAndGallai

/-! ### 6. Concrete nontrivial benchmark witnesses on `Fin 5` -/

section Witnesses

/-- The five-vertex wedge of two triangles `{0, 1, 2}` and `{2, 3, 4}` sharing the cut vertex
`2`. -/
def triangleWedgeFin5 : SimpleGraph (Fin 5) where
  Adj u v := u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun _ _ h ↦
    ⟨h.1.symm, h.2.elim (fun h1 ↦ Or.inl ⟨h1.2, h1.1⟩) (fun h2 ↦ Or.inr ⟨h2.2, h2.1⟩)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.triangleWedgeFin5`. -/
theorem triangleWedgeFin5_adj_def (u v : Fin 5) :
    triangleWedgeFin5.Adj u v ↔
      u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)) :=
  Iff.rfl

@[simp, grind =]
theorem triangleWedgeFin5_adj_iff {u v : Fin 5} :
    triangleWedgeFin5.Adj u v ↔
      u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1)) :=
  Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.triangleWedgeFin5`. -/
instance instDecidableRelTriangleWedgeFin5Adj : DecidableRel triangleWedgeFin5.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 ≤ 2 ∧ v.1 ≤ 2) ∨ (2 ≤ u.1 ∧ 2 ≤ v.1))))

/-- The five-vertex triangle wedge `SimpleGraph.triangleWedgeFin5` is connected. -/
theorem connected_triangleWedgeFin5 : triangleWedgeFin5.Connected := by
  have hreach2 : ∀ v : Fin 5, triangleWedgeFin5.Reachable v 2 := fun v ↦ by
    by_cases hv : v = 2
    · exact hv ▸ .rfl
    · have hadj : triangleWedgeFin5.Adj v 2 := by
        fin_cases v <;> simp_all
      exact hadj.reachable
  exact ⟨fun u v ↦ (hreach2 u).trans (hreach2 v).symm⟩

private lemma mem_support_two_of_triangleWedgeFin5 {a b : Fin 5} (ha : a.1 ≤ 2) (hb : 2 ≤ b.1)
    (p : triangleWedgeFin5.Walk a b) : (2 : Fin 5) ∈ p.support := by
  induction p with
  | @nil u =>
    have heq : u = 2 := Fin.ext (by omega)
    simp [heq]
  | @cons u v _ hadj _ ih =>
    by_cases hu : u = 2
    · simp [hu]
    · have hv_le : v.1 ≤ 2 := by
        rcases hadj.2 with h1 | h2
        · exact h1.2
        · omega
      exact List.mem_cons_of_mem _ (ih hv_le hb)

/-- `{0, 1, 2}` is a block of `SimpleGraph.triangleWedgeFin5`. -/
theorem isBlock_triangleWedgeFin5_left :
    triangleWedgeFin5.IsBlock ({0, 1, 2} : Set (Fin 5)) := by
  let B : Set (Fin 5) := {0, 1, 2}
  have htop : triangleWedgeFin5.induce B = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq, triangleWedgeFin5_adj_iff]
    fin_cases u <;> fin_cases v <;> simp_all [B]
  have h2 : (triangleWedgeFin5.induce B).IsVertexConnected 2 := by
    rw [htop, isVertexConnected_top_iff, ENat.card_coe_set_eq]
    have hcard : B.encard = 3 :=
      Set.encard_eq_three.mpr ⟨0, 1, 2, by decide, by decide, by decide, rfl⟩
    rw [hcard]
    norm_num
  obtain ⟨-, hconn, hcut⟩ := isVertexConnected_two_iff.mp h2
  refine isBlock_iff.mpr ⟨hconn, hcut, fun C hCconn hCcut hBC ↦ ?_⟩
  refine Set.Subset.antisymm hBC fun x hxC ↦ ?_
  by_contra hxB
  have hx_gt : 2 < x.1 := by fin_cases x <;> simp_all [B]
  have h0C : (0 : Fin 5) ∈ C := hBC (by simp)
  have h2C : (2 : Fin 5) ∈ C := hBC (by simp)
  apply hCcut ⟨2, h2C⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨⟨0, h0C⟩, ⟨x, hxC⟩, (fun h ↦ by have h0 := Subtype.mk.inj h; simp at h0),
    (fun h ↦ by have h0 := Subtype.mk.inj h; omega), hCconn.preconnected _ _, fun q ↦ ?_⟩
  exact mem_support_of_mem_support_map_induce
    (mem_support_two_of_triangleWedgeFin5 (a := 0) (b := x) (by decide) (by omega)
      (q.map (Embedding.induce C).toHom))

/-- `{2, 3, 4}` is a block of `SimpleGraph.triangleWedgeFin5`. -/
theorem isBlock_triangleWedgeFin5_right :
    triangleWedgeFin5.IsBlock ({2, 3, 4} : Set (Fin 5)) := by
  let B : Set (Fin 5) := {2, 3, 4}
  have htop : triangleWedgeFin5.induce B = ⊤ := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    simp only [induce_adj, top_adj, ne_eq, Subtype.mk.injEq, triangleWedgeFin5_adj_iff]
    fin_cases u <;> fin_cases v <;> simp_all [B]
  have h2 : (triangleWedgeFin5.induce B).IsVertexConnected 2 := by
    rw [htop, isVertexConnected_top_iff, ENat.card_coe_set_eq]
    have hcard : B.encard = 3 :=
      Set.encard_eq_three.mpr ⟨2, 3, 4, by decide, by decide, by decide, rfl⟩
    rw [hcard]
    norm_num
  obtain ⟨-, hconn, hcut⟩ := isVertexConnected_two_iff.mp h2
  refine isBlock_iff.mpr ⟨hconn, hcut, fun C hCconn hCcut hBC ↦ ?_⟩
  refine Set.Subset.antisymm hBC fun x hxC ↦ ?_
  by_contra hxB
  have hx_lt : x.1 < 2 := by fin_cases x <;> simp_all [B]
  have h2C : (2 : Fin 5) ∈ C := hBC (by simp)
  have h4C : (4 : Fin 5) ∈ C := hBC (by simp)
  apply hCcut ⟨2, h2C⟩
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  refine ⟨⟨x, hxC⟩, ⟨4, h4C⟩, (fun h ↦ by have h0 := Subtype.mk.inj h; omega),
    (fun h ↦ by have h0 := Subtype.mk.inj h; simp at h0), hCconn.preconnected _ _, fun q ↦ ?_⟩
  exact mem_support_of_mem_support_map_induce
    (mem_support_two_of_triangleWedgeFin5 (a := x) (b := 4) (by omega) (by decide)
      (q.map (Embedding.induce C).toHom))

/-- Exact classification of the blocks of `SimpleGraph.triangleWedgeFin5`. -/
theorem isBlock_triangleWedgeFin5_iff {B : Set (Fin 5)} :
    triangleWedgeFin5.IsBlock B ↔ B = {0, 1, 2} ∨ B = {2, 3, 4} := by
  refine ⟨fun hB ↦ ?_, ?_⟩
  · obtain ⟨v, hvB⟩ := hB.nonempty
    have hnot_iso : ¬triangleWedgeFin5.IsIsolated v := by
      by_cases hv : v = 2
      · subst hv
        exact fun hiso ↦ hiso 0 (by decide)
      · refine fun hiso ↦ hiso 2 ?_
        fin_cases v <;> simp_all
    obtain ⟨u, huB, huv⟩ := hB.exists_adj_of_not_isIsolated_mem hnot_iso hvB
    rcases huv.2 with ⟨hv2, hu2⟩ | ⟨hv2, hu2⟩
    · have hvL : v ∈ ({0, 1, 2} : Set (Fin 5)) := by fin_cases v <;> simp_all
      have huL : u ∈ ({0, 1, 2} : Set (Fin 5)) := by fin_cases u <;> simp_all
      exact Or.inl (hB.eq_of_adj_mem isBlock_triangleWedgeFin5_left huv hvB huB hvL huL)
    · have hvR : v ∈ ({2, 3, 4} : Set (Fin 5)) := by fin_cases v <;> simp_all
      have huR : u ∈ ({2, 3, 4} : Set (Fin 5)) := by fin_cases u <;> simp_all
      exact Or.inr (hB.eq_of_adj_mem isBlock_triangleWedgeFin5_right huv hvB huB hvR huR)
  · rintro (rfl | rfl)
    · exact isBlock_triangleWedgeFin5_left
    · exact isBlock_triangleWedgeFin5_right

private lemma left_ne_right_triangleWedgeFin5 :
    ({0, 1, 2} : Set (Fin 5)) ≠ ({2, 3, 4} : Set (Fin 5)) := by
  intro h
  have h0 : (0 : Fin 5) ∈ ({0, 1, 2} : Set (Fin 5)) := by simp
  rw [h] at h0
  simp at h0

/-- Vertex `2` is the unique cut vertex of `SimpleGraph.triangleWedgeFin5`. -/
theorem isCutVertex_triangleWedgeFin5_iff {v : Fin 5} :
    triangleWedgeFin5.IsCutVertex v ↔ v = 2 := by
  rw [isCutVertex_iff_exists_isBlock_ne]
  constructor
  · rintro ⟨B₁, B₂, hB₁, hB₂, hne, hv₁, hv₂⟩
    rcases isBlock_triangleWedgeFin5_iff.mp hB₁ with rfl | rfl <;>
      rcases isBlock_triangleWedgeFin5_iff.mp hB₂ with rfl | rfl
    · exact (hne rfl).elim
    · fin_cases v <;> simp_all
    · fin_cases v <;> simp_all
    · exact (hne rfl).elim
  · rintro rfl
    exact ⟨{0, 1, 2}, {2, 3, 4}, isBlock_triangleWedgeFin5_left, isBlock_triangleWedgeFin5_right,
      left_ne_right_triangleWedgeFin5, by simp, by simp⟩

/-- Both `{0, 1, 2}` and `{2, 3, 4}` are leaf blocks of `SimpleGraph.triangleWedgeFin5`. -/
theorem isLeafBlock_triangleWedgeFin5_left_and_right :
    IsLeafBlock triangleWedgeFin5 ({0, 1, 2} : Set (Fin 5)) ∧
      IsLeafBlock triangleWedgeFin5 ({2, 3, 4} : Set (Fin 5)) := by
  rw [isLeafBlock_def, isLeafBlock_def]
  exact ⟨⟨isBlock_triangleWedgeFin5_left, 2,
      ⟨isCutVertex_triangleWedgeFin5_iff.mpr rfl, by simp⟩,
      fun _ hc ↦ isCutVertex_triangleWedgeFin5_iff.mp hc.1⟩,
    ⟨isBlock_triangleWedgeFin5_right, 2,
      ⟨isCutVertex_triangleWedgeFin5_iff.mpr rfl, by simp⟩,
      fun _ hc ↦ isCutVertex_triangleWedgeFin5_iff.mp hc.1⟩⟩

/-- Positive benchmark for `Walk.IsPath.exists_isPath_mem_support_of_blockCutGraph`: splicing
across the cut vertex `2` produces a simple path in `triangleWedgeFin5` from `0` to `4` passing
through `1`. -/
theorem exists_isPath_triangleWedgeFin5_zero_four_through_one :
    ∃ p : triangleWedgeFin5.Walk 0 4, p.IsPath ∧ (1 : Fin 5) ∈ p.support := by
  let BL : triangleWedgeFin5.BlockVertex := ⟨{0, 1, 2}, isBlock_triangleWedgeFin5_left⟩
  let BR : triangleWedgeFin5.BlockVertex := ⟨{2, 3, 4}, isBlock_triangleWedgeFin5_right⟩
  let c2 : triangleWedgeFin5.CutVertex := ⟨2, isCutVertex_triangleWedgeFin5_iff.mpr rfl⟩
  have h1 : triangleWedgeFin5.blockCutGraph.Adj (.inl BL) (.inr c2) := by simp [BL, c2]
  have h2 : triangleWedgeFin5.blockCutGraph.Adj (.inr c2) (.inl BR) := by simp [BR, c2]
  let q : triangleWedgeFin5.blockCutGraph.Walk (.inl BL) (.inl BR) :=
    Walk.cons h1 (Walk.cons h2 .nil)
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp only [q, Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
      List.not_mem_nil, or_false, reduceCtorEq, Sum.inl.injEq, false_or, not_false_eq_true,
      List.nodup_nil, and_self, and_true]
    exact fun hEq ↦ left_ne_right_triangleWedgeFin5 (congrArg Subtype.val hEq)
  obtain ⟨p, hp, h1p, -⟩ := hq.exists_isPath_mem_support_of_blockCutGraph (u := 0) (w := 4)
    (v := 1) (by simp [BL]) (by simp [BR]) (by decide)
    (fun c _ ↦ by
      have hc2 : c.1 = 2 := isCutVertex_triangleWedgeFin5_iff.mp c.2
      rw [hc2]
      exact ⟨by decide, by decide⟩)
    ⟨BL, by simp [q], by simp [BL]⟩
  exact ⟨p, hp, h1p⟩

/-- Positive and negative benchmark for `IsBlockLeafSubtree` on `triangleWedgeFin5`:
1. The singleton block subtree `{.inl B_L}` is a block-leaf subtree whose induced block union has
   no cut vertices (even at `2`), while `exists_isLeafBlock_notMem_of_blockUnion_ne_univ` produces
   an exterior leaf block outside it.
2. The connected two-node subset `{.inl B_L, .inr c₂}` is *not* a block-leaf subtree. -/
theorem blockLeafSubtree_benchmark_triangleWedgeFin5 :
    let BL : triangleWedgeFin5.BlockVertex := ⟨{0, 1, 2}, isBlock_triangleWedgeFin5_left⟩
    let c2 : triangleWedgeFin5.CutVertex := ⟨2, isCutVertex_triangleWedgeFin5_iff.mpr rfl⟩
    triangleWedgeFin5.IsBlockLeafSubtree {(.inl BL : triangleWedgeFin5.BlockCutVertex)} ∧
      (∀ x : triangleWedgeFin5.blockUnion {(.inl BL : triangleWedgeFin5.BlockCutVertex)},
        ¬(triangleWedgeFin5.induce
          (triangleWedgeFin5.blockUnion
            {(.inl BL : triangleWedgeFin5.BlockCutVertex)})).IsCutVertex x) ∧
      ¬triangleWedgeFin5.IsBlockLeafSubtree
        {(.inl BL : triangleWedgeFin5.BlockCutVertex), .inr c2} := by
  intro BL c2
  have hT₁ := triangleWedgeFin5.isBlockLeafSubtree_singleton_inl BL
  refine ⟨hT₁, fun x hx ↦ ?_, fun hbad ↦ ?_⟩
  · obtain ⟨_, hmem⟩ := (hT₁.isCutVertex_induce_blockUnion_iff x).mp hx
    simp at hmem
  · obtain ⟨B₁, B₂, hne, hB₁, hB₂, -, -⟩ := hbad.2.2 c2 (by simp)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inl.injEq, reduceCtorEq,
      or_false] at hB₁ hB₂
    exact hne (hB₁.trans hB₂.symm)

/-- Explicit evaluation of the Gallai--Harary identities on `SimpleGraph.triangleWedgeFin5`:
`∑ᶠ B, (B.ncard - 1) = 4` and `∑ᶠ B, B.ncard = 6`. -/
theorem finsum_ncard_block_triangleWedgeFin5 :
    (∑ᶠ B : triangleWedgeFin5.BlockVertex, ((B : Set (Fin 5)).ncard - 1)) = 4 ∧
      (∑ᶠ B : triangleWedgeFin5.BlockVertex, (B : Set (Fin 5)).ncard) = 6 := by
  refine ⟨?_, ?_⟩
  · rw [connected_triangleWedgeFin5.finsum_ncard_block_sub_one, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · rw [connected_triangleWedgeFin5.finsum_ncard_block, Nat.card_eq_fintype_card, Fintype.card_fin]
    let BL : triangleWedgeFin5.BlockVertex := ⟨{0, 1, 2}, isBlock_triangleWedgeFin5_left⟩
    let BR : triangleWedgeFin5.BlockVertex := ⟨{2, 3, 4}, isBlock_triangleWedgeFin5_right⟩
    have hcard : Nat.card triangleWedgeFin5.BlockVertex = 2 := by
      classical
      let _ : Fintype triangleWedgeFin5.BlockVertex := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card]
      have huniv : (Finset.univ : Finset triangleWedgeFin5.BlockVertex) = {BL, BR} := by
        ext B
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases isBlock_triangleWedgeFin5_iff.mp B.2 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      have hne : BL ≠ BR := fun h ↦ left_ne_right_triangleWedgeFin5 (congrArg Subtype.val h)
      rw [← Finset.card_univ, huniv, Finset.card_pair hne]
    rw [hcard]

end Witnesses

end SimpleGraph
