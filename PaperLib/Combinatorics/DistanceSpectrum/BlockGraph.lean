module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic
public import PaperLib.Combinatorics.CactusGraph.Basic
public import PaperLib.Combinatorics.DistanceSpectrum.CofactorSum

import PaperLib.Combinatorics.DistanceSpectrum.Grafting
import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Uniform Block Graphs, Isometric Blocks, and Leaf-Block Decompositions

This module defines uniform block graphs (`SimpleGraph.IsUniformBlockGraph`) on top of the
canonical `PaperLib.SimpleGraph.IsBlockGraph` predicate, proves under standard Lean axioms that
every block of a simple graph is an isometric induced subgraph
(`SimpleGraph.IsBlock.dist_induce_eq`), establishes the leaf-block cut-vertex decomposition for
finite connected graphs with at least two blocks
(`SimpleGraph.Connected.exists_leaf_isBlock_decomp`), and evaluates the distance characteristic
polynomial, distance determinant, and distance cofactor sum of complete graphs (`⊤`).

## Main declarations

- **Uniform block graphs (`SimpleGraph`)**: `IsUniformBlockGraph`, `isUniformBlockGraph_def`,
  `isUniformBlockGraph_iff`, `IsUniformBlockGraph.isBlockGraph`, `IsUniformBlockGraph.ncard_eq`,
  `Iso.isUniformBlockGraph_iff`, `IsTree.isUniformBlockGraph_two`, `isUniformBlockGraph_top`.
- **Finite block sets & leaf-block decomposition (`SimpleGraph`)**: `blockFinset`,
  `card_blockFinset_eq_blockCount`, `IsBlock.dist_induce_eq`,
  `Connected.exists_leaf_isBlock_decomp`.
- **Complete-graph distance invariants (`SimpleGraph`)**: `distCharpoly_top`, `distDet_top`,
  `distCofactorSum_top`.
-/

public section

open scoped Matrix Polynomial

universe u

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Uniform Block Graphs -/

section UniformBlockGraphDefs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A simple graph `G` is a *`t`-uniform block graph* if `G` is a block graph and every block of
`G` has cardinality `t`. -/
def IsUniformBlockGraph (G : SimpleGraph V) (t : ℕ) : Prop :=
  IsBlockGraph G ∧ ∀ ⦃B : Set V⦄, G.IsBlock B → B.ncard = t

theorem isUniformBlockGraph_def (G : SimpleGraph V) (t : ℕ) :
    G.IsUniformBlockGraph t =
      (IsBlockGraph G ∧ ∀ ⦃B : Set V⦄, G.IsBlock B → B.ncard = t) := by rfl

@[simp, grind =] theorem isUniformBlockGraph_iff {t : ℕ} :
    G.IsUniformBlockGraph t ↔
      IsBlockGraph G ∧ ∀ ⦃B : Set V⦄, G.IsBlock B → B.ncard = t := by rfl

/-- Every `t`-uniform block graph is a block graph. -/
theorem IsUniformBlockGraph.isBlockGraph {t : ℕ} (hG : G.IsUniformBlockGraph t) :
    IsBlockGraph G := by exact hG.1

/-- Every block of a `t`-uniform block graph has cardinality `t`. -/
theorem IsUniformBlockGraph.ncard_eq {t : ℕ} (hG : G.IsUniformBlockGraph t) {B : Set V}
    (hB : G.IsBlock B) : B.ncard = t := by exact hG.2 hB

private lemma isUniformBlockGraph_of_iso (e : G ≃g H) {t : ℕ} (hG : G.IsUniformBlockGraph t) :
    H.IsUniformBlockGraph t := by
  refine ⟨(PaperLib.SimpleGraph.Iso.isBlockGraph_iff e).mpr hG.1, fun C hC ↦ ?_⟩
  rw [← Set.ncard_image_of_injective C e.symm.injective]
  exact hG.2 ((e.symm.isBlock_image_iff (B := C)).mpr hC)

/-- The `t`-uniform block-graph property is invariant under graph isomorphism. -/
theorem Iso.isUniformBlockGraph_iff (e : G ≃g H) (t : ℕ) :
    H.IsUniformBlockGraph t ↔ G.IsUniformBlockGraph t :=
  ⟨isUniformBlockGraph_of_iso e.symm, isUniformBlockGraph_of_iso e⟩

/-- Every tree on a nontrivial vertex type is a `2`-uniform block graph. -/
theorem IsTree.isUniformBlockGraph_two [Nontrivial V] (hG : G.IsTree) :
    G.IsUniformBlockGraph 2 := by
  refine ⟨PaperLib.SimpleGraph.IsTree.isBlockGraph hG, fun B hB ↦ ?_⟩
  obtain ⟨u, v, hadj, rfl⟩ :=
    hG.isAcyclic.exists_adj_pair_of_isBlock hB (hB.nontrivial_of_connected hG.connected)
  exact Set.ncard_pair hadj.ne

/-- On a nonempty finite vertex type `V`, the complete graph `⊤` is a `(Fintype.card V)`-uniform
block graph. -/
theorem isUniformBlockGraph_top [Fintype V] [Nonempty V] :
    (⊤ : SimpleGraph V).IsUniformBlockGraph (Fintype.card V) :=
  ⟨isBlockGraph_completeGraph, fun _ hB ↦ by
    rw [isBlock_completeGraph_iff.mp hB, Set.ncard_univ, Nat.card_eq_fintype_card]⟩

end UniformBlockGraphDefs

section BlockIsometricAndLeafDecomp

variable {V : Type u}

/-- The finite collection of vertex sets of blocks of a finite simple graph `G`. -/
noncomputable def blockFinset (G : SimpleGraph V) [Fintype V] : Finset (Finset V) :=
  by classical exact Finset.univ.powerset.filter fun B ↦ G.IsBlock (B : Set V)

theorem blockFinset_def [Fintype V] (G : SimpleGraph V) :
    G.blockFinset = by classical exact Finset.univ.powerset.filter fun B ↦ G.IsBlock (B : Set V) :=
  by rfl

@[simp, grind =] theorem mem_blockFinset_iff [Fintype V] {G : SimpleGraph V} {B : Finset V} :
    B ∈ G.blockFinset ↔ G.IsBlock (B : Set V) := by classical unfold blockFinset; simp

/-- The cardinality of `G.blockFinset` equals `G.blockCount`. -/
theorem card_blockFinset_eq_blockCount [Fintype V] (G : SimpleGraph V) :
    G.blockFinset.card = G.blockCount := by
  classical
  let e : ↑{B : Set V | G.IsBlock B} ≃ G.blockFinset :=
    { toFun := fun B ↦ ⟨B.1.toFinset, mem_blockFinset_iff.mpr ((Set.coe_toFinset B.1).symm ▸ B.2)⟩
      invFun := fun B ↦ ⟨(B.1 : Set V), mem_blockFinset_iff.mp B.2⟩
      left_inv := fun B ↦ Subtype.ext (Set.coe_toFinset B.1)
      right_inv := fun B ↦ Subtype.ext (by ext x; simp) }
  rw [blockCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Every block of a simple graph is an isometric induced subgraph with respect to shortest-path
distance `SimpleGraph.dist`. -/
theorem IsBlock.dist_induce_eq {G : SimpleGraph V} {B : Set V} (hB : G.IsBlock B) (u w : B) :
    (G.induce B).dist u w = G.dist u.1 w.1 := by
  have hreachB : (G.induce B).Reachable u w := hB.connected u w
  have hreachG : G.Reachable u.1 w.1 := hreachB.map (Embedding.induce B).toHom
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp_path, hp_len⟩ := hreachG.exists_path_of_dist
    have hconn : (G.induce (B ∪ {z | z ∈ p.support})).Connected :=
      induce_union_connected hB.connected.preconnected p.connected_induce_support.preconnected
        ⟨u.1, u.2, p.start_mem_support⟩
    have hcut := hp_path.not_isCutVertex_induce_union_support hB.connected hB.not_isCutVertex
      u.2 w.2
    have hEq : B = B ∪ {z | z ∈ p.support} := hB.eq_of_subset hconn hcut Set.subset_union_left
    have hsub : ∀ z ∈ p.support, z ∈ B := fun z hz ↦ by rw [hEq]; exact Or.inr hz
    let pB : (G.induce B).Walk u w := p.induce B hsub
    have hpB_len : pB.length = p.length := by
      rw [← Walk.length_map (Embedding.induce B).toHom pB]
      exact congrArg Walk.length (p.map_induce hsub)
    exact ((G.induce B).dist_le pB).trans (by rw [hpB_len, hp_len])
  · obtain ⟨q, hq⟩ := hreachB.exists_walk_length_eq_dist
    exact (G.dist_le (q.map (Embedding.induce B).toHom)).trans (by rw [Walk.length_map, hq])

private noncomputable def induceSubIso (G : SimpleGraph V) (S : Set V) (T : Set S) :
    (G.induce S).induce T ≃g G.induce (Subtype.val '' T) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (Subtype.ext
    (⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩ : Subtype.val '' T).2.choose_spec.2)
  right_inv y := Subtype.ext y.2.choose_spec.2
  map_rel_iff' := by simp

private lemma exists_walk_induce_le {G : SimpleGraph V} {S : Set V} {v : V} (hvS : v ∈ S)
    (hstep : ∀ a b : V, G.Adj a b → a ∈ S → b ∉ S → a = v) {x y : S} (p : G.Walk x.1 y.1) :
    ∃ q : (G.induce S).Walk x y, q.length ≤ p.length := by
  classical
  let f : V → S := fun z ↦ if hz : z ∈ S then ⟨z, hz⟩ else ⟨v, hvS⟩
  have hgen : ∀ {a b : V} (r : G.Walk a b),
      ∃ q : (G.induce S).Walk (f a) (f b), q.length ≤ r.length := fun r ↦ by
    induction r with
    | nil => exact ⟨Walk.nil, le_rfl⟩
    | @cons a b c hab _ ih =>
      obtain ⟨q, hq⟩ := ih
      by_cases ha : a ∈ S <;> by_cases hb : b ∈ S
      · have hfa : f a = ⟨a, ha⟩ := by simp [f, ha]
        have hfb : f b = ⟨b, hb⟩ := by simp [f, hb]
        exact ⟨Walk.cons (by rw [hfa, hfb]; exact hab) q,
          by rw [Walk.length_cons, Walk.length_cons]; exact Nat.add_le_add_right hq 1⟩
      · have hfab : f b = f a := by
          simp only [f, ha, hb, ↓reduceDIte]; exact Subtype.ext (hstep a b hab ha hb).symm
        exact ⟨q.copy hfab rfl, by rw [Walk.length_copy]; exact Nat.le_succ_of_le hq⟩
      · have hfab : f b = f a := by
          simp only [f, ha, hb, ↓reduceDIte]; exact Subtype.ext (hstep b a hab.symm hb ha)
        exact ⟨q.copy hfab rfl, by rw [Walk.length_copy]; exact Nat.le_succ_of_le hq⟩
      · have hfab : f b = f a := by simp [f, ha, hb]
        exact ⟨q.copy hfab rfl, by rw [Walk.length_copy]; exact Nat.le_succ_of_le hq⟩
  obtain ⟨q, hq⟩ := hgen p
  exact ⟨q.copy (by simp [f, x.2]) (by simp [f, y.2]), by rwa [Walk.length_copy]⟩

/-- **Leaf-Block Decomposition.** Every finite connected simple graph `G` with at least two blocks
admits a leaf block `B₀` containing a unique cut vertex `v` of `G` such that `V₁ = (V \ B₀) ∪ {v}`
satisfies `V₁ ∪ B₀ = univ`, `V₁ ∩ B₀ = {v}`, `G.induce V₁` is connected and isometric in `G`,
distances between `V₁` and `B₀` split additively through `v`, and the blocks of `G.induce V₁` push
forward bijectively to `G.blockFinset.erase B₀`. -/
theorem Connected.exists_leaf_isBlock_decomp [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (ht : 2 ≤ G.blockCount) :
    ∃ (B₀ : Finset V) (v : V),
      B₀ ∈ G.blockFinset ∧ G.IsCutVertex v ∧ v ∈ B₀ ∧
      (∀ w ∈ B₀, w ≠ v → ¬ G.IsCutVertex w) ∧
      ∃ V₁ : Finset V,
        V₁ ∪ B₀ = Finset.univ ∧ V₁ ∩ B₀ = {v} ∧ (G.induce (V₁ : Set V)).Connected ∧
        (∀ x y : V₁, (G.induce (V₁ : Set V)).dist x y = G.dist x.1 y.1) ∧
        (∀ x ∈ V₁, ∀ y ∈ B₀, G.dist x y = G.dist x v + G.dist v y) ∧
        (∀ C : Finset V₁, C ∈ (G.induce (V₁ : Set V)).blockFinset ↔
          C.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ G.blockFinset.erase B₀) := by
  classical
  have hcard2 : 1 < G.blockFinset.card := by rw [G.card_blockFinset_eq_blockCount]; omega
  obtain ⟨Ba, hBa, Bb, hBb, hBab⟩ := Finset.one_lt_card.mp hcard2
  have : Nontrivial G.BlockCutVertex :=
    ⟨⟨.inl ⟨Ba, mem_blockFinset_iff.mp hBa⟩, .inl ⟨Bb, mem_blockFinset_iff.mp hBb⟩,
      fun h ↦ hBab (Finset.coe_injective (congrArg Subtype.val (Sum.inl.inj h)))⟩⟩
  let _ : Fintype G.BlockCutVertex := Fintype.ofFinite _
  obtain ⟨xLeaf, _, _, hxDeg, -⟩ := (blockCutGraph_isTree_iff.mpr hG).exists_ne_and_degree_eq_one
  have hxBlock : ∃ Bv : G.BlockVertex, xLeaf = .inl Bv := by
    rcases xLeaf with Bv | cv
    · exact ⟨Bv, rfl⟩
    · exfalso; rw [degree_eq_one_iff_existsUnique_adj] at hxDeg; obtain ⟨_, _, huniq⟩ := hxDeg
      obtain ⟨D₁, D₂, hD₁, hD₂, hDne, hc₁, hc₂⟩ := cv.2.exists_isBlock_ne
      have hEq : (Sum.inl ⟨D₁, hD₁⟩ : G.BlockCutVertex) = .inl ⟨D₂, hD₂⟩ :=
        (huniq _ ((G.blockCutGraph_adj_cutVertex_block cv ⟨D₁, hD₁⟩).mpr hc₁)).trans
          (huniq _ ((G.blockCutGraph_adj_cutVertex_block cv ⟨D₂, hD₂⟩).mpr hc₂)).symm
      exact hDne (congrArg Subtype.val (Sum.inl.inj hEq))
  obtain ⟨Bv, rfl⟩ := hxBlock
  rw [degree_eq_one_iff_existsUnique_adj] at hxDeg; obtain ⟨yCut, hyAdj, hyUniq⟩ := hxDeg
  rcases yCut with C | ⟨v, hvCut⟩
  · exact (G.not_blockCutGraph_adj_block_block Bv C hyAdj).elim
  have hvBv : v ∈ Bv.1 := (G.blockCutGraph_adj_block_cutVertex Bv ⟨v, hvCut⟩).mp hyAdj
  let B₀ : Finset V := Bv.1.toFinset
  have hB₀_block : G.IsBlock (B₀ : Set V) := (Set.coe_toFinset Bv.1).symm ▸ Bv.2
  have hB₀_mem : B₀ ∈ G.blockFinset := mem_blockFinset_iff.mpr hB₀_block
  have hvB₀ : v ∈ B₀ := Set.mem_toFinset.mpr hvBv
  have hB₀_uniq : ∀ w ∈ B₀, w ≠ v → ¬ G.IsCutVertex w := fun w hw hwv hwCut ↦ hwv <| by
    have hEq := hyUniq (.inr ⟨w, hwCut⟩)
      ((G.blockCutGraph_adj_block_cutVertex Bv ⟨w, hwCut⟩).mpr (Set.mem_toFinset.mp hw))
    exact congrArg Subtype.val (Sum.inr.inj hEq)
  let V₁ : Finset V := insert v (Finset.univ \ B₀)
  have hvV₁ : v ∈ V₁ := Finset.mem_insert_self v _
  have hUnion : V₁ ∪ B₀ = Finset.univ := by ext z; simp [V₁]
  have hInter : V₁ ∩ B₀ = {v} := by ext z; by_cases hzv : z = v <;> simp [V₁, hzv, hvB₀]
  have hmemV₁_iff : ∀ z : V, z ∈ V₁ ↔ z = v ∨ z ∉ B₀ := fun z ↦ by simp [V₁]
  have hnotMemV₁_iff : ∀ z : V, z ∉ V₁ ↔ z ∈ B₀ ∧ z ≠ v := fun z ↦ by rw [hmemV₁_iff]; tauto
  have hstepV₁ : ∀ a b : V, G.Adj a b → a ∈ (V₁ : Set V) → b ∉ (V₁ : Set V) → a = v := by
    intro a b hab ha hb; obtain ⟨hbB₀, hbv⟩ := (hnotMemV₁_iff b).mp hb
    by_cases haB₀ : a ∈ B₀
    · exact ((hmemV₁_iff a).mp ha).resolve_right (by simpa using haB₀)
    · obtain ⟨D, hD, habD⟩ := hab.exists_isBlock_superset_pair
      have hDB₀ : D ≠ (B₀ : Set V) := fun hEq ↦ haB₀ (Finset.mem_coe.mp (hEq ▸ habD (by simp)))
      exact (hB₀_uniq b hbB₀ hbv (hD.isCutVertex_of_ne hB₀_block hDB₀ (habD (by simp)) hbB₀)).elim
  have hwalk_sep : ∀ {x y : V}, x ∈ V₁ → y ∈ B₀ → ∀ p : G.Walk x y, v ∈ p.support := by
    intro x y hx hy p; by_cases hyv : y = v
    · subst hyv; exact p.end_mem_support
    · exact walk_mem_support_of_cut_boundary (V₁ : Set V) v
        (fun a b hab ha hb ↦ Or.inl (hstepV₁ a b hab ha hb)) hx
        ((hnotMemV₁_iff y).mpr ⟨hy, hyv⟩) p
  have hdist_add : ∀ x ∈ V₁, ∀ y ∈ B₀, G.dist x y = G.dist x v + G.dist v y := fun x hx y hy ↦ by
    refine le_antisymm hG.dist_triangle ?_
    obtain ⟨p, hp⟩ := (hG x y).exists_walk_length_eq_dist
    have hvp : v ∈ p.support := hwalk_sep hx hy p
    have h1 : G.dist x v ≤ (p.takeUntil v hvp).length := G.dist_le _
    have h2 : G.dist v y ≤ (p.dropUntil v hvp).length := G.dist_le _
    have hlen : (p.takeUntil v hvp).length + (p.dropUntil v hvp).length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    omega
  let H := G.induce (V₁ : Set V)
  have hH_conn : H.Connected := by
    have : Nonempty V₁ := ⟨⟨v, hvV₁⟩⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨p⟩ := hG.preconnected x.1 y.1
    obtain ⟨q, _⟩ := exists_walk_induce_le (S := (V₁ : Set V)) hvV₁ hstepV₁ p
    exact q.reachable
  have hH_dist : ∀ x y : V₁, H.dist x y = G.dist x.1 y.1 := fun x y ↦ by
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := (hG x.1 y.1).exists_walk_length_eq_dist
      obtain ⟨q, hq⟩ := exists_walk_induce_le (S := (V₁ : Set V)) hvV₁ hstepV₁ p
      exact (H.dist_le q).trans (hq.trans hp.le)
    · obtain ⟨q, hq⟩ := (hH_conn x y).exists_walk_length_eq_dist
      exact (G.dist_le (q.map (Embedding.induce (V₁ : Set V)).toHom)).trans
        (by rw [Walk.length_map, hq])
  have hsub_B₀_of_not_sub_V₁ : ∀ {T : Set V}, (G.induce T).Connected →
      (∀ u, ¬ (G.induce T).IsCutVertex u) → ¬ (T ⊆ (V₁ : Set V)) → T ⊆ (B₀ : Set V) := by
    intro T hTconn hTcut hNotSub z hzT; by_contra hzNotB₀
    obtain ⟨y, hyT, hyNotV₁⟩ := Set.not_subset.mp hNotSub
    obtain ⟨hyB₀, hyv⟩ := (hnotMemV₁_iff y).mp hyNotV₁
    obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne hTconn hTcut hzT hyT
      (fun h ↦ hzNotB₀ (h ▸ hvB₀)) hyv
    exact (hp v (hwalk_sep ((hmemV₁_iff z).mpr (Or.inr hzNotB₀)) hyB₀ p)).2 rfl
  have hv_not_iso_H : ¬ H.IsIsolated ⟨v, hvV₁⟩ := by
    obtain ⟨D₁, D₂, hD₁, hD₂, hDne, hvD₁, hvD₂⟩ := hvCut.exists_isBlock_ne
    obtain ⟨D, hD, hDB₀, hvD⟩ : ∃ D, G.IsBlock D ∧ D ≠ (B₀ : Set V) ∧ v ∈ D :=
      if h1 : D₁ = (B₀ : Set V) then ⟨D₂, hD₂, fun h2 ↦ hDne (h1.trans h2.symm), hvD₂⟩
      else ⟨D₁, hD₁, h1, hvD₁⟩
    obtain ⟨u, huD, hvu⟩ := hD.exists_adj_of_ne hB₀_block hDB₀ hvD hvB₀
    have hDsubV₁ : D ⊆ (V₁ : Set V) := fun z hz ↦ by
      by_contra hNot; exact hDB₀ (hD.eq_of_subset hB₀_block.connected hB₀_block.not_isCutVertex
        (hsub_B₀_of_not_sub_V₁ hD.connected hD.not_isCutVertex (fun hSub ↦ hNot (hSub hz))))
    exact fun hIso ↦ hIso ⟨u, hDsubV₁ huD⟩ hvu
  refine ⟨B₀, v, hB₀_mem, hvCut, hvB₀, hB₀_uniq, V₁, hUnion, hInter, hH_conn, hH_dist, hdist_add,
    fun C ↦ ?_⟩
  let emb : V₁ ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have hImg : ((C.map emb : Finset V) : Set V) = Subtype.val '' (C : Set V₁) := by ext z; simp [emb]
  rw [mem_blockFinset_iff, Finset.mem_erase, mem_blockFinset_iff, hImg]
  constructor
  · intro hC
    let φ := G.induceSubIso (V₁ : Set V) (C : Set V₁)
    have hTconn : (G.induce (Subtype.val '' (C : Set V₁))).Connected :=
      φ.connected_iff.mp hC.connected
    have hTcut : ∀ u, ¬ (G.induce (Subtype.val '' (C : Set V₁))).IsCutVertex u := fun u ↦
      (φ.symm.isCutVertex_iff (v := u)).not.mp (hC.not_isCutVertex _)
    have hNotSubB₀ : ¬ (Subtype.val '' (C : Set V₁) ⊆ (B₀ : Set V)) := fun hSub ↦ by
      have hSubV : Subtype.val '' (C : Set V₁) ⊆ ({v} : Set V) := fun z hz ↦ by
        obtain ⟨⟨z', hz'V₁⟩, hz'C, rfl⟩ := hz
        have hzInter : z' ∈ V₁ ∩ B₀ := Finset.mem_inter.mpr ⟨hz'V₁, hSub ⟨_, hz'C, rfl⟩⟩
        rwa [hInter, Finset.mem_singleton] at hzInter
      obtain ⟨x₀, hx₀⟩ := hC.nonempty
      have hx₀V : x₀.1 ∈ ({v} : Set V) := hSubV ⟨x₀, hx₀, rfl⟩
      have hx₀Eq : x₀ = ⟨v, hvV₁⟩ := Subtype.ext (Set.mem_singleton_iff.mp hx₀V)
      have hCsingle : (C : Set V₁) = {⟨v, hvV₁⟩} := Set.Subset.antisymm
        (fun x hx ↦ Set.mem_singleton_iff.mpr
          (Subtype.ext (Set.mem_singleton_iff.mp (hSubV ⟨x, hx, rfl⟩))))
        (Set.singleton_subset_iff.mpr (hx₀Eq ▸ hx₀))
      exact hv_not_iso_H ((H.isBlock_singleton_iff_isIsolated ⟨v, hvV₁⟩).mp (hCsingle ▸ hC))
    refine ⟨fun hEq ↦ hNotSubB₀ (by rw [← hImg, hEq]), isBlock_iff.mpr ⟨hTconn, hTcut, ?_⟩⟩
    intro D hDconn hDcut hCD
    have hDsubV₁ : D ⊆ (V₁ : Set V) := by
      by_contra hNot; exact hNotSubB₀ (hCD.trans (hsub_B₀_of_not_sub_V₁ hDconn hDcut hNot))
    let S' : Set V₁ := Subtype.val ⁻¹' D
    have hS'img : Subtype.val '' S' = D := Set.ext fun z ↦
      ⟨fun ⟨_, hx, hxz⟩ ↦ hxz ▸ hx, fun hz ↦ ⟨⟨z, hDsubV₁ hz⟩, hz, rfl⟩⟩
    let ψ := G.induceSubIso (V₁ : Set V) S'
    have hS'conn : (H.induce S').Connected := ψ.symm.connected_iff.mp (hS'img ▸ hDconn)
    have hS'cut : ∀ u, ¬ (H.induce S').IsCutVertex u := fun u ↦
      (ψ.isCutVertex_iff (v := u)).not.mp ((hS'img ▸ hDcut) _)
    rw [← hS'img]
    exact congrArg (Subtype.val '' ·) (hC.eq_of_subset hS'conn hS'cut (fun x hx ↦ hCD ⟨x, hx, rfl⟩))
  · rintro ⟨_, hBlockG⟩
    let φ := G.induceSubIso (V₁ : Set V) (C : Set V₁)
    change (G.induce (V₁ : Set V)).IsBlock (C : Set V₁)
    refine isBlock_iff.mpr ⟨φ.symm.connected_iff.mp hBlockG.connected, fun u ↦ ?_,
      fun S' hS'conn hS'cut hCS' ↦ ?_⟩
    · exact (φ.isCutVertex_iff (v := u)).not.mp (hBlockG.not_isCutVertex _)
    · let ψ := G.induceSubIso (V₁ : Set V) S'
      have hDconn : (G.induce (Subtype.val '' S')).Connected := ψ.connected_iff.mp hS'conn
      have hDcut : ∀ u, ¬ (G.induce (Subtype.val '' S')).IsCutVertex u := fun u ↦
        (ψ.symm.isCutVertex_iff (v := u)).not.mp (hS'cut _)
      exact Set.image_injective.mpr Subtype.val_injective
        (hBlockG.eq_of_subset hDconn hDcut (Set.image_mono hCS'))

end BlockIsometricAndLeafDecomp

section CompleteGraphEval

variable {V : Type*}

private lemma distanceMatrix_top_eq (R : Type*) [CommRing R] [DecidableEq V] :
    (⊤ : SimpleGraph V).distanceMatrix R =
      (-1 : R) • (1 : Matrix V V R) + (1 : R) • Matrix.of fun _ _ ↦ (1 : R) := by
  ext u v; by_cases huv : u = v <;> simp [dist_top, huv]

variable [Fintype V] [Nonempty V]

private lemma det_smul_one_add_smul_ones {S : Type*} [CommRing S] [DecidableEq V] (a b : S) :
    (a • (1 : Matrix V V S) + b • Matrix.of fun _ _ ↦ (1 : S)).det =
      a ^ (Fintype.card V - 1) * (a + (Fintype.card V : S) * b) := by
  have h1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hDiag : a • (1 : Matrix V V S) = Matrix.diagonal fun _ : V ↦ a := by
    ext u v; by_cases h : u = v <;> simp [h]
  have hCof : (a • (1 : Matrix V V S)).cofactorSum =
      (Fintype.card V : S) * a ^ (Fintype.card V - 1) := by
    rw [Matrix.cofactorSum_def, hDiag, Matrix.adjugate_diagonal]
    have hRow : ∀ u : V, ∑ v : V,
        Matrix.diagonal (fun i : V ↦ ∏ _j ∈ Finset.univ.erase i, a) u v =
          a ^ (Fintype.card V - 1) := fun u ↦ by
      rw [Finset.sum_eq_single u (fun v _ hvu ↦ Matrix.diagonal_apply_ne _ hvu.symm)
        (fun hu ↦ (hu (Finset.mem_univ u)).elim), Matrix.diagonal_apply_eq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    rw [Finset.sum_congr rfl fun u _ ↦ hRow u, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpow : a ^ Fintype.card V = a ^ (Fintype.card V - 1) * a := by
    rw [← pow_succ, Nat.sub_add_cancel h1]
  rw [Matrix.det_add_smul_ones, Matrix.det_smul, Matrix.det_one, mul_one, hCof, hpow]; ring

/-- For the complete graph `⊤` on a nonempty finite vertex type `V`,
`p_{D(⊤)}(X) = (X + 1) ^ (|V| - 1) * (X - (|V| - 1))`. -/
theorem distCharpoly_top (R : Type*) [CommRing R] :
    (⊤ : SimpleGraph V).distCharpoly R =
      (Polynomial.X + 1) ^ (Fintype.card V - 1) *
        (Polynomial.X - Polynomial.C ((Fintype.card V : R) - 1)) := by
  classical
  rw [distCharpoly_eq_charpoly, Matrix.charpoly, Matrix.charmatrix, RingHom.mapMatrix_apply,
    distanceMatrix_top_eq R]
  have hMat : Matrix.scalar V (Polynomial.X : R[X]) -
      ((-1 : R) • (1 : Matrix V V R) + (1 : R) • Matrix.of fun _ _ ↦ (1 : R)).map
        (Polynomial.C : R →+* R[X]) =
      ((Polynomial.X : R[X]) + 1) • (1 : Matrix V V R[X]) +
        (-1 : R[X]) • Matrix.of fun _ _ ↦ (1 : R[X]) := by
    ext u v; by_cases huv : u = v <;> simp [Matrix.scalar_apply, huv]
  rw [hMat, det_smul_one_add_smul_ones]; congr 1
  simp only [map_sub, map_natCast, map_one]; ring

/-- For the complete graph `⊤` on a nonempty finite vertex type `V`,
`det D(⊤) = (-1) ^ (|V| - 1) * (|V| - 1)`. -/
theorem distDet_top (R : Type*) [CommRing R] :
    (⊤ : SimpleGraph V).distDet R =
      (-1 : R) ^ (Fintype.card V - 1) * ((Fintype.card V : R) - 1) := by
  classical rw [distDet_eq_det, distanceMatrix_top_eq R, det_smul_one_add_smul_ones]; ring

/-- For the complete graph `⊤` on a nonempty finite vertex type `V`,
`cof D(⊤) = (-1) ^ (|V| - 1) * |V|`. -/
theorem distCofactorSum_top (R : Type*) [CommRing R] :
    (⊤ : SimpleGraph V).distCofactorSum R =
      (-1 : R) ^ (Fintype.card V - 1) * (Fintype.card V : R) := by
  classical
  have h1 := Matrix.det_add_ones ((⊤ : SimpleGraph V).distanceMatrix R)
  rw [← distDet_eq_det, ← distCofactorSum_eq_cofactorSum, distDet_top R] at h1
  have hSum : (⊤ : SimpleGraph V).distanceMatrix R + (Matrix.of fun _ _ ↦ (1 : R)) =
      (-1 : R) • (1 : Matrix V V R) + (2 : R) • Matrix.of fun _ _ ↦ (1 : R) := by
    rw [distanceMatrix_top_eq R]; ext u v; simp; ring
  rw [hSum, det_smul_one_add_smul_ones] at h1; linear_combination -h1

end CompleteGraphEval

end SimpleGraph
