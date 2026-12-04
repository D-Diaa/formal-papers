module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.TreeLifting
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest

/-!
# Infinite Block-Cut Tree Decomposition and Reduction to 2-Connected Graphs

This module extends the block-cut tree decomposition to arbitrary (possibly infinite) connected
simple graphs via Zorn's lemma, proves that `G.blockCutGraph` with carrier bags `G.blockCutBag`
forms an `Aut(G)`-canonical, adhesion-`≤ 1`, tight-edge-separation tree decomposition whose
adhesion torsos are the induced subgraphs on individual blocks and cut vertices, and derives
the reduction under standard Lean axioms of `HasBoundedClosedWalkGenerator` from general locally
finite,
quasi-transitive, Wagner-planar graphs (optionally with at most one end) to 2-vertex-connected
ones.
-/

@[expose] public section

namespace SimpleGraph

universe u

section InfiniteBlocks

variable {V : Type u} {G : SimpleGraph V}

/-- In any simple graph (possibly infinite), every connected induced subgraph without cut vertices
is contained in a block. -/
theorem exists_isBlock_superset_infinite {B : Set V}
    (hconn : (G.induce B).Connected) (hcut : ∀ v, ¬ (G.induce B).IsCutVertex v) :
    ∃ C, G.IsBlock C ∧ B ⊆ C := by
  let S : Set (Set V) :=
    {C : Set V | (G.induce C).Connected ∧ ∀ v, ¬ (G.induce C).IsCutVertex v}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hch hne
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    · obtain ⟨C₀, hC₀⟩ := hne
      obtain ⟨v₀⟩ := (hcS hC₀).1.nonempty
      refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀.1, Set.subset_sUnion_of_mem hC₀ v₀.2⟩⟩⟩
      obtain ⟨C₁, hC₁, ha₁⟩ := Set.mem_sUnion.mp a.2
      obtain ⟨C₂, hC₂, hb₂⟩ := Set.mem_sUnion.mp b.2
      obtain ⟨C, hCc, haC, hbC⟩ : ∃ C ∈ c, a.1 ∈ C ∧ b.1 ∈ C := by
        rcases hch.total hC₁ hC₂ with hsub | hsub
        · exact ⟨C₂, hC₂, hsub ha₁, hb₂⟩
        · exact ⟨C₁, hC₁, ha₁, hsub hb₂⟩
      exact ((hcS hCc).1.preconnected ⟨a.1, haC⟩ ⟨b.1, hbC⟩).map
        (G.induceHomOfLE (Set.subset_sUnion_of_mem hCc)).toHom
    · apply not_isCutVertex_induce_of_exists_walk
      intro x hx a ha b hb hax hbx
      obtain ⟨C₁, hC₁, hx₁⟩ := Set.mem_sUnion.mp hx
      obtain ⟨C₂, hC₂, ha₂⟩ := Set.mem_sUnion.mp ha
      obtain ⟨C₃, hC₃, hb₃⟩ := Set.mem_sUnion.mp hb
      obtain ⟨C₁₂, hC₁₂, hx₁₂, ha₁₂⟩ : ∃ C ∈ c, x ∈ C ∧ a ∈ C := by
        rcases hch.total hC₁ hC₂ with hsub | hsub
        · exact ⟨C₂, hC₂, hsub hx₁, ha₂⟩
        · exact ⟨C₁, hC₁, hx₁, hsub ha₂⟩
      obtain ⟨C, hCc, hxC, haC, hbC⟩ : ∃ C ∈ c, x ∈ C ∧ a ∈ C ∧ b ∈ C := by
        rcases hch.total hC₁₂ hC₃ with hsub | hsub
        · exact ⟨C₃, hC₃, hsub hx₁₂, hsub ha₁₂, hb₃⟩
        · exact ⟨C₁₂, hC₁₂, hx₁₂, ha₁₂, hsub hb₃⟩
      obtain ⟨p, hp⟩ := exists_walk_forall_mem_support_mem_and_ne (hcS hCc).1 (hcS hCc).2
        haC hbC hax hbx
      exact ⟨p, fun y hy ↦ ⟨Set.subset_sUnion_of_mem hCc (hp y hy).1, (hp y hy).2⟩⟩
  obtain ⟨m, hBm, hm⟩ := zorn_subset_nonempty S hchain B ⟨hconn, hcut⟩
  refine ⟨m, isBlock_iff.mpr ⟨hm.prop.1, hm.prop.2, fun {C} hc hcu hsub ↦ ?_⟩, hBm⟩
  exact hm.eq_of_subset ⟨hc, hcu⟩ hsub

/-- Every vertex of an arbitrary simple graph belongs to a block. -/
theorem exists_isBlock_mem_infinite (G : SimpleGraph V) (v : V) :
    ∃ B, G.IsBlock B ∧ v ∈ B := by
  have hconn : (G.induce ({v} : Set V)).Connected := by
    rw [G.induce_singleton_eq_top]
    exact Connected.of_subsingleton
  obtain ⟨B, hB, hvB⟩ := exists_isBlock_superset_infinite hconn
    (G.not_isCutVertex_induce_singleton v)
  exact ⟨B, hB, hvB (Set.mem_singleton v)⟩

/-- Every edge of an arbitrary simple graph has both endpoints in some block. -/
theorem Adj.exists_isBlock_superset_pair_infinite {u v : V} (h : G.Adj u v) :
    ∃ B, G.IsBlock B ∧ ({u, v} : Set V) ⊆ B :=
  exists_isBlock_superset_infinite (G.induce_pair_connected_of_adj h)
    (G.not_isCutVertex_induce_pair u v)

/-- In an arbitrary simple graph, every cut vertex lies in two distinct blocks. -/
theorem IsCutVertex.exists_isBlock_ne_infinite {v : V} (h : G.IsCutVertex v) :
    ∃ B C, G.IsBlock B ∧ G.IsBlock C ∧ B ≠ C ∧ v ∈ B ∧ v ∈ C := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at h
  obtain ⟨u, w, huv, hwv, ⟨p⟩, hall⟩ := h
  have hnbr : ∀ {c : V}, G.Reachable c v → c ≠ v →
      ∃ a, G.Adj a v ∧ ∃ q : G.Walk c a, v ∉ q.support := by
    intro c hc hcv
    obtain ⟨p'⟩ := hc
    let S : Set V := {y | ∃ q : G.Walk c y, v ∉ q.support}
    have hcS : c ∈ S := ⟨Walk.nil, by simpa using hcv.symm⟩
    have hvS : v ∉ S := fun ⟨q, hq⟩ ↦ hq q.end_mem_support
    obtain ⟨d, -, ⟨q, hq⟩, hd⟩ := p'.exists_boundary_dart S hcS hvS
    refine ⟨d.fst, ?_, q, hq⟩
    by_cases hdv : d.snd = v
    · exact hdv ▸ d.adj
    · exact (hd ⟨q.concat d.adj, by simp [Walk.support_concat, hq, Ne.symm hdv]⟩).elim
  obtain ⟨a, hav, qa, hqa⟩ := hnbr ⟨p.takeUntil v (hall p)⟩ huv
  obtain ⟨b, hbv, qb, hqb⟩ := hnbr ⟨(p.dropUntil v (hall p)).reverse⟩ hwv
  obtain ⟨B, hB, havB⟩ := hav.exists_isBlock_superset_pair_infinite
  obtain ⟨C, hC, hbvC⟩ := hbv.exists_isBlock_superset_pair_infinite
  refine ⟨B, C, hB, hC, fun hBC ↦ ?_, havB (by simp), hbvC (by simp)⟩
  subst hBC
  obtain ⟨r, hr⟩ := exists_walk_forall_mem_support_mem_and_ne hB.connected hB.not_isCutVertex
    (havB (by simp)) (hbvC (by simp)) hav.ne hbv.ne
  have hv := hall ((qa.append r).append qb.reverse)
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hv
  rcases hv with (hv | hv) | hv
  · exact hqa hv
  · exact (hr v hv).2 rfl
  · exact hqb hv

end InfiniteBlocks

section IsoInvariance

variable {V W : Type u}

/-- Graph isomorphisms preserve cut vertices. -/
theorem Iso.isCutVertex {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} (hv : G.IsCutVertex v) : H.IsCutVertex (e v) := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv ⊢
  obtain ⟨u, w, huv, hwv, hreach, hall⟩ := hv
  refine ⟨e u, e w, e.injective.ne huv, e.injective.ne hwv, hreach.map e.toHom, fun p ↦ ?_⟩
  let q : G.Walk u w := (p.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply w)
  have hmem := hall q
  rw [Walk.support_copy, Walk.support_map] at hmem
  obtain ⟨z, hz, hze⟩ := List.mem_map.mp hmem
  have : z = e v := by simp [← hze]
  exact this ▸ hz

/-- Graph isomorphisms induce isomorphisms between induced subgraphs on image sets. -/
def Iso.induceImage {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (B : Set V) :
    G.induce B ≃g H.induce (e '' B) where
  toFun x := ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨e.symm y.1, by
    rcases y.2 with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_rel_iff' := e.map_rel_iff

/-- Graph isomorphisms preserve blocks under taking images. -/
theorem Iso.isBlock_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {B : Set V} (hB : G.IsBlock B) : H.IsBlock (e '' B) := by
  rw [isBlock_iff] at hB ⊢
  let eB : G.induce B ≃g H.induce (e '' B) := e.induceImage B
  refine ⟨eB.connected_iff.mp hB.1, fun w hw ↦ ?_, fun C hconnC hcutC hsub ↦ ?_⟩
  · exact hB.2.1 (eB.symm w) (eB.symm.isCutVertex hw)
  · let B' : Set V := e.symm '' C
    have hBB' : B ⊆ B' := fun x hx ↦ ⟨e x, hsub ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    let eC : H.induce C ≃g G.induce B' := e.symm.induceImage C
    have hconn' : (G.induce B').Connected := eC.connected_iff.mp hconnC
    have hcut' : ∀ v, ¬ (G.induce B').IsCutVertex v := fun v hv ↦
      hcutC (eC.symm v) (eC.symm.isCutVertex hv)
    have heq : B = B' := hB.2.2 hconn' hcut' hBB'
    ext y
    constructor
    · exact fun hy ↦ hsub hy
    · intro hyC
      have hsym : e.symm y ∈ B := heq ▸ ⟨y, hyC, rfl⟩
      exact ⟨e.symm y, hsym, e.apply_symm_apply y⟩

end IsoInvariance

section BlockCutTreeDecomposition

variable {V : Type u}

/-- The bag family of the block-cut tree decomposition: each block vertex carries its vertex set,
and each cut-vertex node carries its singleton `{c}`. -/
def blockCutBag (G : SimpleGraph V) : G.BlockCutVertex → Set V
  | .inl B => B.1
  | .inr c => {c.1}

@[simp] lemma blockCutBag_inl (G : SimpleGraph V) (B : G.BlockVertex) :
    G.blockCutBag (.inl B) = B.1 := rfl

@[simp] lemma blockCutBag_inr (G : SimpleGraph V) (c : G.CutVertex) :
    G.blockCutBag (.inr c) = {c.1} := rfl

/-- The canonical automorphism action of `G ≃g G` on `G.BlockCutVertex`. -/
@[instance_reducible]
def blockCutMulAction (G : SimpleGraph V) : MulAction (G ≃g G) G.BlockCutVertex where
  smul g t :=
    match t with
    | .inl B => .inl ⟨g '' B.1, g.isBlock_image B.2⟩
    | .inr c => .inr ⟨g c.1, g.isCutVertex c.2⟩
  one_smul t := by
    cases t with
    | inl B =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Set.image_id B.1
    | inr c => rfl
  mul_smul g₁ g₂ t := by
    cases t with
    | inl B =>
      apply congrArg Sum.inl
      apply Subtype.ext
      exact Set.image_comp (g₁ : V → V) (g₂ : V → V) B.1
    | inr c => rfl

/-- In any connected simple graph (possibly infinite), the block-cut graph is a tree. -/
theorem blockCutGraph_isTree_infinite {G : SimpleGraph V} (hconn : G.Connected) :
    G.blockCutGraph.IsTree := by
  refine ⟨(connected_iff _).mpr ⟨?_, ?_⟩, G.blockCutGraph_isAcyclic⟩
  · have hwalk_reach : ∀ {x y : V} (p : G.Walk x y) (B C : G.BlockVertex),
        x ∈ (B : Set V) → y ∈ (C : Set V) → G.blockCutGraph.Reachable (.inl B) (.inl C) := by
      intro x y p
      induction p with
      | nil =>
        intro B C hxB hyC
        exact G.blockCutGraph_reachable_block_block_of_mem B C hxB hyC
      | cons hadj q ih =>
        intro B C hxB hyC
        obtain ⟨D, hD, hpair⟩ := hadj.exists_isBlock_superset_pair_infinite
        exact (G.blockCutGraph_reachable_block_block_of_mem B ⟨D, hD⟩ hxB (hpair (by simp))).trans
          (ih ⟨D, hD⟩ C (hpair (by simp)) hyC)
    have hto_block : ∀ t : G.BlockCutVertex,
        ∃ B : G.BlockVertex, G.blockCutGraph.Reachable t (.inl B) := by
      rintro (B | c)
      · exact ⟨B, .refl _⟩
      · obtain ⟨B, hB, hcB⟩ := G.exists_isBlock_mem_infinite c.1
        have hadj : G.blockCutGraph.Adj (.inr c) (.inl ⟨B, hB⟩) :=
          (G.blockCutGraph_adj_cutVertex_block c ⟨B, hB⟩).2 hcB
        exact ⟨⟨B, hB⟩, hadj.reachable⟩
    intro x y
    obtain ⟨B, hxB⟩ := hto_block x
    obtain ⟨C, hyC⟩ := hto_block y
    obtain ⟨a, haB⟩ := B.2.nonempty
    obtain ⟨b, hbC⟩ := C.2.nonempty
    obtain ⟨p⟩ := hconn.preconnected a b
    exact hxB.trans ((hwalk_reach p B C haB hbC).trans hyC.symm)
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨B, hB, _⟩ := G.exists_isBlock_mem_infinite v₀
    exact ⟨.inl ⟨B, hB⟩⟩

/-- For any connected simple graph `G`, `(G.blockCutGraph, G.blockCutBag)` is a tree
decomposition of `G`. -/
theorem isTreeDecomposition_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsTreeDecomposition G.blockCutGraph G.blockCutBag := by
  refine ⟨blockCutGraph_isTree_infinite hconn, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨B, hB, hvB⟩ := G.exists_isBlock_mem_infinite v
    exact ⟨.inl ⟨B, hB⟩, hvB⟩
  · intro u v hadj
    obtain ⟨B, hB, hpair⟩ := hadj.exists_isBlock_superset_pair_infinite
    exact ⟨.inl ⟨B, hB⟩, hpair (by simp), hpair (by simp)⟩
  · intro v x y
    by_cases hv : G.IsCutVertex v
    · let c : G.CutVertex := ⟨v, hv⟩
      let vc : {t : G.BlockCutVertex // v ∈ G.blockCutBag t} := ⟨.inr c, Set.mem_singleton v⟩
      have hto : ∀ t : {t : G.BlockCutVertex // v ∈ G.blockCutBag t},
          (G.blockCutGraph.induce {t : G.BlockCutVertex | v ∈ G.blockCutBag t}).Reachable t vc := by
        rintro ⟨B | w, ht⟩
        · exact Adj.reachable ((G.blockCutGraph_adj_block_cutVertex B c).2 ht)
        · have hw : w = c := Subtype.ext (Set.mem_singleton_iff.mp ht).symm
          have hteq : (⟨.inr w, ht⟩ : {t : G.BlockCutVertex // v ∈ G.blockCutBag t}) = vc :=
            Subtype.ext (congrArg Sum.inr hw)
          rw [hteq]
      exact (hto x).trans (hto y).symm
    · have huniq : x = y := by
        rcases x with ⟨B | w, hx⟩ <;> rcases y with ⟨C | z, hy⟩
        · by_cases hBC : (B : Set V) = C
          · exact Subtype.ext (congrArg Sum.inl (Subtype.ext hBC))
          · exact (hv (B.2.isCutVertex_of_ne C.2 hBC hx hy)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hy).symm ▸ z.2)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hx).symm ▸ w.2)).elim
        · exact (hv ((Set.mem_singleton_iff.mp hx).symm ▸ w.2)).elim
      rw [huniq]

/-- The block-cut tree decomposition of a connected simple graph is `Aut(G)`-canonical. -/
theorem isCanonicalTreeDecomposition_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.IsCanonicalTreeDecomposition G.blockCutGraph G.blockCutBag := by
  let act := blockCutMulAction G
  refine ⟨isTreeDecomposition_blockCutGraph hconn, act, ⟨fun g x y ↦ ?_⟩, fun g t ↦ ?_⟩
  · rcases x with B | c <;> rcases y with C | d
    · exact iff_of_false (G.not_blockCutGraph_adj_block_block _ _)
        (G.not_blockCutGraph_adj_block_block _ _)
    · rw [G.blockCutGraph_adj_block_cutVertex]
      change G.blockCutGraph.Adj (Sum.inl _) (Sum.inr _) ↔ _
      rw [G.blockCutGraph_adj_block_cutVertex]
      exact g.injective.mem_set_image
    · rw [G.blockCutGraph_adj_cutVertex_block]
      change G.blockCutGraph.Adj (Sum.inr _) (Sum.inl _) ↔ _
      rw [G.blockCutGraph_adj_cutVertex_block]
      exact g.injective.mem_set_image
    · exact iff_of_false (G.not_blockCutGraph_adj_cutVertex_cutVertex _ _)
        (G.not_blockCutGraph_adj_cutVertex_cutVertex _ _)
  · cases t with
    | inl B => rfl
    | inr c =>
      change ({g c.1} : Set V) = (g : V → V) '' {c.1}
      exact (Set.image_singleton).symm

/-- Every adhesion of the block-cut tree decomposition is a singleton, hence has size at
most `1`. -/
theorem hasAdhesionLe_one_blockCutGraph (G : SimpleGraph V) :
    HasAdhesionLe G.blockCutGraph G.blockCutBag 1 := by
  rintro (B | c) (C | d) hadj
  · exact (G.not_blockCutGraph_adj_block_block B C hadj).elim
  · have hmem : d.1 ∈ B.1 := (G.blockCutGraph_adj_block_cutVertex B d).mp hadj
    have hinter : G.blockCutBag (.inl B) ∩ G.blockCutBag (.inr d) = {d.1} := by
      ext v
      simp only [blockCutBag_inl, blockCutBag_inr, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem, h⟩⟩
    rw [hinter]
    exact ⟨Set.finite_singleton d.1, by simp⟩
  · have hmem : c.1 ∈ C.1 := (G.blockCutGraph_adj_cutVertex_block c C).mp hadj
    have hinter : G.blockCutBag (.inr c) ∩ G.blockCutBag (.inl C) = {c.1} := by
      ext v
      simp only [blockCutBag_inr, blockCutBag_inl, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hmem⟩⟩
    rw [hinter]
    exact ⟨Set.finite_singleton c.1, by simp⟩
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d hadj).elim

/-- Every edge of the block-cut tree decomposition induces a tight separation of `G`. -/
theorem hasTightEdgeSeparations_blockCutGraph {G : SimpleGraph V} (hconn : G.Connected) :
    G.HasTightEdgeSeparations G.blockCutGraph G.blockCutBag := by
  have hTD := isTreeDecomposition_blockCutGraph hconn
  have htight_bc : ∀ (B : G.BlockVertex) (c : G.CutVertex), (c : V) ∈ (B : Set V) →
      G.IsTightSeparation
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 := by
    intro B c hcB
    have hadj : G.blockCutGraph.Adj (.inl B) (.inr c) :=
      (G.blockCutGraph_adj_block_cutVertex B c).mpr hcB
    have hsep := hTD.isSeparation_edgeSep hadj
    set S : Set V := (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∩
      (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2
    have hinter : S = {c.1} := by
      change (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∩
        (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 = {c.1}
      rw [hTD.edgeSep_inter_eq hadj]
      ext v
      simp only [blockCutBag_inl, blockCutBag_inr, Set.mem_inter_iff, Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hcB, h⟩⟩
    obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hcB₁, hcB₂⟩ := c.2.exists_isBlock_ne_infinite
    obtain ⟨C, hC, hCB, hcC⟩ : ∃ C, G.IsBlock C ∧ C ≠ B.1 ∧ c.1 ∈ C := by
      by_cases h1 : B₁ = B.1
      · exact ⟨B₂, hB₂, h1 ▸ hB₁₂.symm, hcB₂⟩
      · exact ⟨B₁, hB₁, h1, hcB₁⟩
    obtain ⟨u, huB, hcu⟩ := B.2.exists_adj_of_ne hC hCB.symm hcB hcC
    obtain ⟨w, hwC, hcw⟩ := hC.exists_adj_of_ne B.2 hCB hcC hcB
    have hu_notS : u ∉ S := by rw [hinter, Set.mem_singleton_iff]; exact hcu.ne'
    have hw_notS : w ∉ S := by rw [hinter, Set.mem_singleton_iff]; exact hcw.ne'
    have huA : u ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 :=
      Set.mem_biUnion (self_mem_treeSide _ _ _) huB
    have hC_side : (Sum.inl ⟨C, hC⟩ : G.BlockCutVertex) ∈
        treeSide G.blockCutGraph (.inr c) (.inl B) := by
      rw [mem_treeSide_iff]
      have hadjC : G.blockCutGraph.Adj (.inr c) (.inl ⟨C, hC⟩) :=
        (G.blockCutGraph_adj_cutVertex_block c ⟨C, hC⟩).mpr hcC
      refine reachable_deleteEdges_iff_exists_walk.mpr ⟨hadjC.toWalk, fun hm ↦ ?_⟩
      simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton,
        Sym2.eq_iff] at hm
      rcases hm with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hCB (congrArg Subtype.val (Sum.inl.inj hEq)).symm
      · cases hEq
    have hwB : w ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 :=
      Set.mem_biUnion hC_side hwC
    let C₁ : G.ComponentCompl S := G.componentComplMk hu_notS
    let C₂ : G.ComponentCompl S := G.componentComplMk hw_notS
    refine ⟨hsep, C₁, C₂, ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx_notS, hxeq⟩ := ComponentCompl.mem_supp_iff.mp hx
      obtain ⟨p⟩ := ConnectedComponent.exact hxeq
      let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      by_cases hxB : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2
      · obtain ⟨z, hz_supp, hz_S⟩ :=
          hsep.exists_mem_inter_of_walk huA hxB ((p.reverse.map ι).copy rfl rfl)
        rw [Walk.support_copy, Walk.support_map] at hz_supp
        obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
        exact (z'.2 hz_S).elim
      · have hxA : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 :=
          (show x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∪
            (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 from
              hsep.1.symm ▸ Set.mem_univ x).resolve_right hxB
        exact ⟨hxA, hxB⟩
    · intro x hx
      obtain ⟨hx_notS, hxeq⟩ := ComponentCompl.mem_supp_iff.mp hx
      obtain ⟨p⟩ := ConnectedComponent.exact hxeq
      let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      by_cases hxA : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1
      · obtain ⟨z, hz_supp, hz_S⟩ :=
          hsep.symm.exists_mem_inter_of_walk hwB hxA ((p.reverse.map ι).copy rfl rfl)
        rw [Walk.support_copy, Walk.support_map] at hz_supp
        obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
        exact (z'.2 ⟨hz_S.2, hz_S.1⟩).elim
      · have hxB : x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 :=
          (show x ∈ (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).1 ∪
            (edgeSep G.blockCutGraph G.blockCutBag (.inl B) (.inr c)).2 from
              hsep.1.symm ▸ Set.mem_univ x).resolve_left hxA
        exact ⟨hxB, hxA⟩
    · intro s hs
      have hsc : s = c.1 := Set.mem_singleton_iff.mp (hinter ▸ hs)
      exact ⟨u, G.componentComplMk_mem hu_notS, hsc ▸ hcu⟩
    · intro s hs
      have hsc : s = c.1 := Set.mem_singleton_iff.mp (hinter ▸ hs)
      exact ⟨w, G.componentComplMk_mem hw_notS, hsc ▸ hcw⟩
  rintro (B | c) (C | d) hadj
  · exact (G.not_blockCutGraph_adj_block_block B C hadj).elim
  · exact htight_bc B d ((G.blockCutGraph_adj_block_cutVertex B d).mp hadj)
  · exact (htight_bc C c ((G.blockCutGraph_adj_cutVertex_block c C).mp hadj)).symm
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex c d hadj).elim

/-- Because every adhesion of the block-cut tree decomposition has size `1`, its adhesion
supergraph coincides with `G`. -/
theorem adhesionSupergraph_blockCutGraph_eq (G : SimpleGraph V) :
    adhesionSupergraph G G.blockCutGraph G.blockCutBag = G := by
  ext u v
  simp only [adhesionSupergraph_adj, or_iff_left_iff_imp]
  rintro ⟨hne, a, c, hac, hu, hv⟩
  rcases a with B | d <;> rcases c with C | e
  · exact (G.not_blockCutGraph_adj_block_block B C hac).elim
  · exact (hne ((Set.mem_singleton_iff.mp hu.2).trans (Set.mem_singleton_iff.mp hv.2).symm)).elim
  · exact (hne ((Set.mem_singleton_iff.mp hu.1).trans (Set.mem_singleton_iff.mp hv.1).symm)).elim
  · exact (G.not_blockCutGraph_adj_cutVertex_cutVertex d e hac).elim

/-- Every adhesion torso of the block-cut tree decomposition is the induced subgraph on its bag. -/
theorem adhesionTorso_blockCutGraph_eq (G : SimpleGraph V) (t : G.BlockCutVertex) :
    adhesionTorso G G.blockCutGraph G.blockCutBag t = G.induce (G.blockCutBag t) := by
  ext u v
  rw [adhesionTorso_adj, ← adhesionSupergraph_adj, adhesionSupergraph_blockCutGraph_eq]
  rfl

end BlockCutTreeDecomposition

section ReductionToTwoConnected

variable {V : Type u}

/-- The induced subgraph on any connected component of `G` is connected. -/
theorem connected_induce_connectedComponent {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (G.induce C.supp).Connected := by
  induction C using ConnectedComponent.ind with
  | _ v₀ =>
    refine (connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨⟨v₀, rfl⟩⟩⟩
    obtain ⟨p⟩ := ConnectedComponent.exact (a.2.trans b.2.symm)
    have hreach : ∀ {x y : V} (q : G.Walk x y), (hx : x ∈ (G.connectedComponentMk v₀).supp) →
        (hy : y ∈ (G.connectedComponentMk v₀).supp) →
        (G.induce (G.connectedComponentMk v₀).supp).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact .refl _
      | @cons x w y hxw q' ih =>
        intro hx hy
        have hw : w ∈ (G.connectedComponentMk v₀).supp :=
          (ConnectedComponent.sound (Adj.reachable hxw.symm)).trans hx
        have hadj' : (G.induce (G.connectedComponentMk v₀).supp).Adj ⟨x, hx⟩ ⟨w, hw⟩ := hxw
        exact hadj'.reachable.trans (ih hw hy)
    exact hreach p a.2 b.2

/-- If `G` has at most one end, then every connected component of `G` has at most one end. -/
theorem HasAtMostOneEnd.induce_connectedComponent {G : SimpleGraph V}
    (h1 : G.HasAtMostOneEnd) (C : G.ConnectedComponent) :
    (G.induce C.supp).HasAtMostOneEnd := by
  classical
  intro S hS D₁ D₂ hinf₁ hinf₂
  let SG : Set V := Subtype.val '' S
  have hSGfin : SG.Finite := hS.image _
  let f : (Sᶜ : Set C.supp) → (SGᶜ : Set V) :=
    fun x ↦ ⟨x.1.1, fun h ↦ by rcases h with ⟨z, hzS, hzx⟩; exact x.2 (Subtype.ext hzx ▸ hzS)⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : (SGᶜ : Set V) ↦ z.1) h))
  let hfhom : (G.induce C.supp).induce Sᶜ →g G.induce SGᶜ :=
    { toFun := f, map_rel' := id }
  induction D₁ using ConnectedComponent.ind with
  | _ x₁ =>
    induction D₂ using ConnectedComponent.ind with
    | _ x₂ =>
      let E₁ := (G.induce SGᶜ).connectedComponentMk (f x₁)
      let E₂ := (G.induce SGᶜ).connectedComponentMk (f x₂)
      have hsub : ∀ x₀ : (Sᶜ : Set C.supp),
          f '' (((G.induce C.supp).induce Sᶜ).connectedComponentMk x₀).supp ⊆
            ((G.induce SGᶜ).connectedComponentMk (f x₀)).supp := by
        rintro x₀ _ ⟨y, hy, rfl⟩
        exact ConnectedComponent.sound ((ConnectedComponent.exact hy).map hfhom)
      have hE_eq : E₁ = E₂ := h1 SG hSGfin E₁ E₂
        ((hinf₁.image hfinj.injOn).mono (hsub x₁))
        ((hinf₂.image hfinj.injOn).mono (hsub x₂))
      obtain ⟨p⟩ := ConnectedComponent.exact hE_eq
      have hreach_sub : ∀ {a b : (SGᶜ : Set V)} (q : (G.induce SGᶜ).Walk a b),
          (ha : a.1 ∈ C.supp) → (hb : b.1 ∈ C.supp) →
          ((G.induce C.supp).induce Sᶜ).Reachable
            ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨⟨a.1, ha⟩, h, rfl⟩⟩
            ⟨⟨b.1, hb⟩, fun h ↦ b.2 ⟨⟨b.1, hb⟩, h, rfl⟩⟩ := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact .refl _
        | @cons a w b haw q' ih =>
          intro ha hb
          have hawG : G.Adj a.1 w.1 := haw
          have hw : w.1 ∈ C.supp := (ConnectedComponent.sound (Adj.reachable hawG.symm)).trans ha
          have hadj : ((G.induce C.supp).induce Sᶜ).Adj
              ⟨⟨a.1, ha⟩, fun h ↦ a.2 ⟨⟨a.1, ha⟩, h, rfl⟩⟩
              ⟨⟨w.1, hw⟩, fun h ↦ w.2 ⟨⟨w.1, hw⟩, h, rfl⟩⟩ := hawG
          exact hadj.reachable.trans (ih hw hb)
      exact ConnectedComponent.sound (hreach_sub p x₁.1.2 x₂.1.2)

private lemma hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (P : ∀ {W : Type u}, SimpleGraph W → Prop) (hP : P G)
    (hP_comp : ∀ C : G.ConnectedComponent, P G → P (G.induce C.supp))
    (hP_block : ∀ (C : G.ConnectedComponent) (B : (G.induce C.supp).BlockVertex),
      P (G.induce C.supp) → P ((G.induce C.supp).induce B.1))
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive → P H →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator := by
  classical
  refine hasBoundedClosedWalkGenerator_of_connectedComponents hqt fun C ↦ ?_
  let GC := G.induce C.supp
  let _ : GC.LocallyFinite := locallyFiniteInduce G C.supp
  have hconnC : GC.Connected := connected_induce_connectedComponent C
  have hqtC : GC.IsQuasiTransitive := isQuasiTransitive_induce_connectedComponent hqt C
  have hplanC : GC.IsWagnerPlanar :=
    hplan.of_isMinor (IsMinor.of_injective_of_adj Subtype.val_injective fun _ _ h ↦ h)
  have hPC : P GC := hP_comp C hP
  have hcan := isCanonicalTreeDecomposition_blockCutGraph hconnC
  have htight := hasTightEdgeSeparations_blockCutGraph hconnC
  have hadh := hasAdhesionLe_one_blockCutGraph GC
  have hfinFiber := hcan.1.finite_fiber_of_hasTightEdgeSeparations htight
  have hfinAdh : ∀ ⦃a c : GC.BlockCutVertex⦄, GC.blockCutGraph.Adj a c →
      (GC.blockCutBag a ∩ GC.blockCutBag c).Finite := fun _ _ h ↦ (hadh h).1
  have hneBag : ∀ t : GC.BlockCutVertex, (GC.blockCutBag t).Nonempty := by
    rintro (B | c)
    · exact B.2.nonempty
    · exact Set.singleton_nonempty c.1
  obtain ⟨hTD, act, hiso, hequiv⟩ := hcan
  let _ : MulAction (GC ≃g GC) GC.BlockCutVertex := act
  have : GC.blockCutGraph.IsIsometricAction (GC ≃g GC) := hiso
  refine IsCanonicalTreeDecomposition.hasBoundedClosedWalkGenerator_of_adhesionTorso
    hconnC hqtC ⟨hTD, act, hiso, hequiv⟩ hfinFiber hfinAdh hneBag fun t ↦ ?_
  have hqt_t : (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t).IsQuasiTransitive :=
    IsCanonicalTreeDecomposition.isQuasiTransitive_adhesionTorso hqtC hequiv hfinFiber t
  have hmin_t : IsMinor (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t) GC :=
    hTD.isMinor_adhesionTorso_of_adhesion_le_two htight hfinAdh
      (fun _ _ h ↦ (hadh h).2.trans (by decide)) t
  have hplan_t : (adhesionTorso GC GC.blockCutGraph GC.blockCutBag t).IsWagnerPlanar :=
    hplanC.of_isMinor hmin_t
  rw [adhesionTorso_blockCutGraph_eq] at hqt_t hplan_t ⊢
  cases t with
  | inr c =>
    have : Finite (GC.blockCutBag (.inr c)) := (Set.finite_singleton c.1).to_subtype
    exact hasBoundedClosedWalkGenerator_of_finite _
  | inl B =>
    let _ : (GC.induce (GC.blockCutBag (.inl B))).LocallyFinite :=
      locallyFiniteInduce GC (GC.blockCutBag (.inl B))
    by_cases h3 : (3 : ENat) ≤ B.1.encard
    · exact h2 (GC.blockCutBag (.inl B)) (GC.induce (GC.blockCutBag (.inl B)))
        (B.2.isVertexConnected_two h3) hplan_t hqt_t (hP_block C B hPC)
    · have hfinB : B.1.Finite :=
        Set.encard_lt_top_iff.mp ((lt_of_not_ge h3).trans (ENat.natCast_lt_top 3))
      have : Finite (GC.blockCutBag (.inl B)) := hfinB.to_subtype
      exact hasBoundedClosedWalkGenerator_of_finite _

/-- **Reduction to 2-vertex-connected blocks (general case)**: to prove
`HasBoundedClosedWalkGenerator` for a locally finite, quasi-transitive, Wagner-planar graph `G`,
it suffices to prove it for every 2-vertex-connected, locally finite, quasi-transitive,
Wagner-planar graph in the same universe. -/
theorem hasBoundedClosedWalkGenerator_of_forall_twoConnected (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux G hplan hqt (fun _ ↦ True) trivial
    (fun _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun W H _ h2H hp hq _ ↦ h2 W H h2H hp hq)

/-- **Reduction to 2-vertex-connected blocks (at-most-one-end case)**: preserves `HasAtMostOneEnd`
through both connected components and block-cut bags. -/
theorem hasBoundedClosedWalkGenerator_of_forall_twoConnected_oneEnd (G : SimpleGraph V)
    [G.LocallyFinite] (hplan : G.IsWagnerPlanar) (hqt : G.IsQuasiTransitive)
    (h1 : G.HasAtMostOneEnd)
    (h2 : ∀ (W : Type u) (H : SimpleGraph W) [H.LocallyFinite],
      H.IsVertexConnected 2 → H.IsWagnerPlanar → H.IsQuasiTransitive →
      H.HasAtMostOneEnd → H.HasBoundedClosedWalkGenerator) :
    G.HasBoundedClosedWalkGenerator :=
  hasBoundedClosedWalkGenerator_of_forall_twoConnected_aux G hplan hqt
    (fun H ↦ H.HasAtMostOneEnd) h1
    (fun C h ↦ h.induce_connectedComponent C)
    (fun C B h ↦ by
      have hconnC := connected_induce_connectedComponent C
      have hTD := isTreeDecomposition_blockCutGraph hconnC
      have htight := hasTightEdgeSeparations_blockCutGraph hconnC
      have h1t := hTD.hasAtMostOneEnd_adhesionTorso htight h (.inl B)
      rwa [adhesionTorso_blockCutGraph_eq] at h1t)
    h2

end ReductionToTwoConnected

end SimpleGraph
