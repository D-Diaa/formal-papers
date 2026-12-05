module

public import PaperLib.Combinatorics.SimpleGraph.ChainDecomposition
public import PaperLib.Combinatorics.SimpleGraph.CycleSpace
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing

/-!
# Feedback Edge Sets, the Two-Core, Leaf Peeling, and Chain Decomposition

Theory of feedback edge sets (`IsFeedbackEdgeSet`, `fesNum`), core vertices (`coreVerts`),
2-core and base graph (`twoCoreSet`, `baseGraph`), leaf-peeling induction
(`twoCoreSet_induction`), and chain decomposition of the 2-core under standard Lean axioms.

## Main declarations

* `SimpleGraph.IsFeedbackEdgeSet` (`_def`, `_iff`, `.subset_edgeSet`, `.isAcyclic_deleteEdges`,
  `isFeedbackEdgeSet_edgeSet`, `isFeedbackEdgeSet_empty_iff`, `.exists_mem_edges_of_isCycle`,
  `Iso.isFeedbackEdgeSet_iff`), `SimpleGraph.fesNum` (`_def`,
  `exists_finset_isFeedbackEdgeSet_card_eq_fesNum`, `fesNum_le_card_of_isFeedbackEdgeSet`,
  `Iso.fesNum_eq`, `fesNum_eq_cyclomaticNumber`, `fesNum_bot`, `fesNum_eq_zero_iff_isAcyclic`,
  `IsTree.fesNum_eq_zero`, `fesNum_add_card_verts`, `isUnicyclic_iff_connected_and_fesNum_eq_one`,
  `Connected.fesNum_add_card_verts`, `Connected.fesNum_eq`).
* `SimpleGraph.coreVerts` (`_def`, `mem_coreVerts_iff`, `Iso.mem_coreVerts_iff`,
  `Iso.card_coreVerts_eq`), `SimpleGraph.twoCoreSet` (`_def`, `mem_twoCoreSet_iff`,
  `twoCoreSet_bot`, `twoCoreSet_eq_empty_iff_isAcyclic`, `nonempty_twoCoreSet_iff_one_le_fesNum`,
  `twoCoreSet_eq_univ_iff`), `SimpleGraph.baseGraph` (`_def`, `baseGraph_adj`,
  `baseGraphEmbedding`, `exists_ne_adj_baseGraph`, `two_le_degree_baseGraph`, `Iso.baseGraphIso`,
  `Walk.IsCycle.mem_twoCoreSet_of_mem_support`, `Walk.IsPath.mem_twoCoreSet_of_mem_support`,
  `baseGraph_reachable_iff`, `Connected.baseGraph`, `baseGraph_dist_eq`,
  `baseGraphOfTwoCoreSetEqUnivIso`).
* `SimpleGraph.notMem_twoCoreSet_of_degree_le_one`, `SimpleGraph.notMem_twoCoreSet_of_mem_leaves`,
  `SimpleGraph.twoCoreSet_induce_compl_singleton`, `SimpleGraph.baseGraphInduceComplSingletonIso`,
  `SimpleGraph.exists_leaf_notMem_twoCoreSet`, `SimpleGraph.twoCoreSet_induction`,
  `SimpleGraph.Connected.fesNum_induce_compl_singleton_of_degree_eq_one`,
  `SimpleGraph.Connected.baseGraph_fesNum_eq`.
* `SimpleGraph.chainWalk_isTrail`, `SimpleGraph.disjoint_edges_chainWalk`,
  `SimpleGraph.existsUnique_mem_chainWalk_edges_of_mem_edgeSet`,
  `SimpleGraph.Connected.nonempty_coreVerts_baseGraph`,
  `SimpleGraph.Connected.card_coreVerts_baseGraph_le`,
  `SimpleGraph.Connected.exists_baseGraph_iso_chainGraph_fin`,
  `SimpleGraph.Connected.exists_baseGraph_iso_chainGraph`, and concrete witnesses
  `SimpleGraph.fesNum_and_twoCoreSet_pathGraph_three`,
  `SimpleGraph.completeGraph_fin_four_core_witness`,
  `SimpleGraph.attachLeaf_completeGraph_fin_four_witness`.
-/

public section

namespace SimpleGraph

/-! ### 1. Feedback Edge Sets and Feedback Edge Set Number (`fesNum`) -/
section FeedbackEdgeSet
variable {V W : Type*}
/-- An edge subset `F : Set (Sym2 V)` is a *feedback edge set* of `G` if `F ⊆ G.edgeSet` and
removing `F` from `G` leaves an acyclic graph (a forest). -/
def IsFeedbackEdgeSet (G : SimpleGraph V) (F : Set (Sym2 V)) : Prop :=
  F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic

/-- Definitional expansion of `SimpleGraph.IsFeedbackEdgeSet`. -/
theorem isFeedbackEdgeSet_def (G : SimpleGraph V) (F : Set (Sym2 V)) :
    G.IsFeedbackEdgeSet F ↔ F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic := Iff.rfl

/-- Characterization of `SimpleGraph.IsFeedbackEdgeSet`. -/
@[simp, grind =] theorem isFeedbackEdgeSet_iff {G : SimpleGraph V} {F : Set (Sym2 V)} :
    G.IsFeedbackEdgeSet F ↔ F ⊆ G.edgeSet ∧ (G.deleteEdges F).IsAcyclic := Iff.rfl

/-- Every feedback edge set of `G` is a subset of `G.edgeSet`. -/
theorem IsFeedbackEdgeSet.subset_edgeSet {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsFeedbackEdgeSet F) : F ⊆ G.edgeSet := hF.1

/-- Deleting a feedback edge set from `G` yields an acyclic graph. -/
theorem IsFeedbackEdgeSet.isAcyclic_deleteEdges {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsFeedbackEdgeSet F) : (G.deleteEdges F).IsAcyclic := hF.2

/-- The full edge set `G.edgeSet` is always a feedback edge set of `G`. -/
theorem isFeedbackEdgeSet_edgeSet (G : SimpleGraph V) : G.IsFeedbackEdgeSet G.edgeSet := by
  refine ⟨Set.Subset.rfl, ?_⟩; rw [deleteEdges_edgeSet, sdiff_self]; exact isAcyclic_bot

/-- The empty edge set is a feedback edge set of `G` if and only if `G` is acyclic. -/
theorem isFeedbackEdgeSet_empty_iff {G : SimpleGraph V} :
    G.IsFeedbackEdgeSet ∅ ↔ G.IsAcyclic := by simp

private def walkDeleteEdges {G : SimpleGraph V} {F : Set (Sym2 V)} :
    ∀ {u v : V} (p : G.Walk u v), (∀ e ∈ p.edges, e ∉ F) → (G.deleteEdges F).Walk u v
  | _, _, .nil, _ => .nil
  | _, _, .cons hadj q, hp =>
    Walk.cons (deleteEdges_adj.mpr ⟨hadj, fun hF ↦ hp _ (List.mem_cons_self ..) hF⟩)
      (walkDeleteEdges q fun e he ↦ hp e (List.mem_cons_of_mem _ he))

private lemma walkDeleteEdges_map {G : SimpleGraph V} {F : Set (Sym2 V)}
    {u v : V} (p : G.Walk u v) (hp : ∀ e ∈ p.edges, e ∉ F) :
    (walkDeleteEdges p hp).map (Hom.ofLE (deleteEdges_le F)) = p := by
  induction p with | nil => rfl | cons _ _ ih => simp [walkDeleteEdges, ih]

/-- Every feedback edge set of `G` contains at least one edge of every cycle in `G`. -/
theorem IsFeedbackEdgeSet.exists_mem_edges_of_isCycle {G : SimpleGraph V} {F : Set (Sym2 V)}
    (hF : G.IsFeedbackEdgeSet F) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    ∃ e ∈ c.edges, e ∈ F := by
  by_contra hno; push Not at hno; let c' : (G.deleteEdges F).Walk u u := walkDeleteEdges c hno
  have hc'_map : c'.map (Hom.ofLE (deleteEdges_le F)) = c := walkDeleteEdges_map c hno
  have h_edges_nodup := hc.edges_nodup; have h_supp_nodup := hc.support_nodup
  have h_not_nil := hc.not_nil; have hc'_cyc : c'.IsCycle := by
    rw [Walk.isCycle_def]
    have hsupp : c'.support = c.support := by simpa using congrArg Walk.support hc'_map
    have hedges : c'.edges = c.edges := by simpa using congrArg Walk.edges hc'_map
    refine ⟨⟨hedges ▸ h_edges_nodup⟩, fun hnil ↦ ?_, hsupp ▸ h_supp_nodup⟩
    rw [hnil] at hc'_map; exact h_not_nil (hc'_map ▸ Walk.Nil.nil)
  exact hF.2 c' hc'_cyc

private def deleteEdgesIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (F : Set (Sym2 V)) : G.deleteEdges F ≃g H.deleteEdges (Sym2.map e '' F) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v; simp only [RelIso.coe_fn_toEquiv, deleteEdges_adj, e.map_rel_iff]
    refine and_congr_right fun _ ↦ not_congr ⟨?_, fun hF ↦ ⟨s(u, v), hF, rfl⟩⟩
    rintro ⟨x, hxF, hxeq⟩; change Sym2.map e x = Sym2.map e s(u, v) at hxeq
    exact (Sym2.map.injective e.injective hxeq) ▸ hxF

/-- Graph isomorphisms preserve and reflect feedback edge sets. -/
theorem Iso.isFeedbackEdgeSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {F : Set (Sym2 V)} : H.IsFeedbackEdgeSet (Sym2.map e '' F) ↔ G.IsFeedbackEdgeSet F := by
  rw [SimpleGraph.isFeedbackEdgeSet_iff, SimpleGraph.isFeedbackEdgeSet_iff]
  refine and_congr ⟨fun hsub x hx ↦ ?_, ?_⟩ (deleteEdgesIso e F).isAcyclic_iff.symm
  · have hx' : Sym2.map e x ∈ H.edgeSet := hsub ⟨x, hx, rfl⟩
    induction x using Sym2.ind with | _ u v => exact e.map_rel_iff.mp hx'
  · rintro hsub _ ⟨x, hx, rfl⟩; have hxG : x ∈ G.edgeSet := hsub hx
    induction x using Sym2.ind with | _ u v => exact e.map_rel_iff.mpr hxG

/-- The *feedback edge set number* $\mathrm{fes}(G)$ of a finite simple graph `G`, defined as the
minimum cardinality of a finite feedback edge set of `G`. -/
noncomputable def fesNum (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ F : Finset (Sym2 V), G.IsFeedbackEdgeSet (F : Set (Sym2 V)) ∧ F.card = k}

/-- Definitional expansion of `SimpleGraph.fesNum`. -/
theorem fesNum_def (G : SimpleGraph V) :
    G.fesNum = sInf {k : ℕ | ∃ F : Finset (Sym2 V),
      G.IsFeedbackEdgeSet (F : Set (Sym2 V)) ∧ F.card = k} := by rfl

/-- Every finite simple graph admits a finite feedback edge set of cardinality `G.fesNum`. -/
theorem exists_finset_isFeedbackEdgeSet_card_eq_fesNum (G : SimpleGraph V) [Finite V] :
    ∃ F : Finset (Sym2 V), G.IsFeedbackEdgeSet (F : Set (Sym2 V)) ∧ F.card = G.fesNum := by
  classical
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ F : Finset (Sym2 V),
      G.IsFeedbackEdgeSet (F : Set (Sym2 V)) ∧ F.card = k}.Nonempty :=
    ⟨G.edgeFinset.card, G.edgeFinset, by rw [coe_edgeFinset]; exact G.isFeedbackEdgeSet_edgeSet,
      rfl⟩
  exact Nat.sInf_mem hne

/-- Any finite feedback edge set of `G` has cardinality at least `G.fesNum`. -/
theorem fesNum_le_card_of_isFeedbackEdgeSet {G : SimpleGraph V} {F : Finset (Sym2 V)}
    (hF : G.IsFeedbackEdgeSet (F : Set (Sym2 V))) : G.fesNum ≤ F.card := Nat.sInf_le ⟨F, hF, rfl⟩

/-- Graph isomorphisms preserve `fesNum`. -/
theorem Iso.fesNum_eq {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.fesNum = H.fesNum := by
  classical
  have heq :
      {k : ℕ | ∃ F : Finset (Sym2 V), G.IsFeedbackEdgeSet (F : Set (Sym2 V)) ∧ F.card = k} =
        {k : ℕ | ∃ F' : Finset (Sym2 W),
          H.IsFeedbackEdgeSet (F' : Set (Sym2 W)) ∧ F'.card = k} := by
    ext k; constructor
    · rintro ⟨F, hF, rfl⟩
      let emb : Sym2 V ↪ Sym2 W := ⟨Sym2.map e, Sym2.map.injective e.injective⟩
      have himg : ((F.map emb : Finset (Sym2 W)) : Set (Sym2 W)) =
          Sym2.map e '' (F : Set (Sym2 V)) := by ext x; simp [emb]
      exact ⟨F.map emb, himg ▸ e.isFeedbackEdgeSet_iff.mpr hF, Finset.card_map emb⟩
    · rintro ⟨F', hF', rfl⟩
      let emb : Sym2 W ↪ Sym2 V := ⟨Sym2.map e.symm, Sym2.map.injective e.symm.injective⟩
      have himg : ((F'.map emb : Finset (Sym2 V)) : Set (Sym2 V)) =
          Sym2.map e.symm '' (F' : Set (Sym2 W)) := by ext x; simp [emb]
      exact ⟨F'.map emb, himg ▸ e.symm.isFeedbackEdgeSet_iff.mpr hF', Finset.card_map emb⟩
  rw [fesNum_def, fesNum_def, heq]

private lemma card_connectedComponent_le_of_le {G₁ G₂ : SimpleGraph V} [Finite V]
    (hle : G₁ ≤ G₂) : Nat.card G₂.ConnectedComponent ≤ Nat.card G₁.ConnectedComponent := by
  have : Finite G₁.ConnectedComponent :=
    Finite.of_surjective G₁.connectedComponentMk Quot.exists_rep
  let f : G₁.ConnectedComponent → G₂.ConnectedComponent := fun c ↦
    Quot.liftOn c G₂.connectedComponentMk fun _ _ (h : G₁.Reachable _ _) ↦
      ConnectedComponent.sound (h.mono hle)
  refine Nat.card_le_card_of_surjective f fun c ↦ ?_
  obtain ⟨v, rfl⟩ := c.exists_rep; exact ⟨G₁.connectedComponentMk v, rfl⟩

private lemma fesNum_le_cyclomaticNumber_aux [Fintype V] :
    ∀ (n : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj], G.cyclomaticNumber = n → G.fesNum ≤ n
  | 0, G, _, h0 => by
    have hEmpty : G.IsFeedbackEdgeSet ((∅ : Finset (Sym2 V)) : Set (Sym2 V)) := by
      simpa using isFeedbackEdgeSet_empty_iff.mpr (cyclomaticNumber_eq_zero_iff_isAcyclic.mp h0)
    simpa using fesNum_le_card_of_isFeedbackEdgeSet hEmpty
  | n + 1, G, _, hn => by
    classical
    have hNotAcyc : ¬G.IsAcyclic := by rw [← cyclomaticNumber_eq_zero_iff_isAcyclic]; omega
    rw [isAcyclic_iff_forall_not_isCycle] at hNotAcyc; push Not at hNotAcyc
    obtain ⟨u, c, hc⟩ := hNotAcyc
    obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil c.edges (by simp [hc.not_nil])
    have heG : e ∈ G.edgeSet := c.edges_subset_edgeSet he_mem
    have hnb : ¬G.IsBridge e := fun hbr ↦ hbr.notMem_edges_of_isCycle hc he_mem
    have hdec := cyclomaticNumber_deleteEdges_singleton_of_not_isBridge heG hnb
    have hle' := fesNum_le_cyclomaticNumber_aux n (G.deleteEdges {e}) (by omega)
    obtain ⟨F', hF', hcard'⟩ := exists_finset_isFeedbackEdgeSet_card_eq_fesNum (G.deleteEdges {e})
    let F : Finset (Sym2 V) := insert e F'
    have hF_fes : G.IsFeedbackEdgeSet (F : Set (Sym2 V)) := by
      rw [isFeedbackEdgeSet_iff]; refine ⟨fun x hx ↦ ?_, ?_⟩
      · dsimp only [F] at hx; rw [Finset.coe_insert, Set.mem_insert_iff] at hx
        rcases hx with rfl | hx'
        · exact heG
        · exact edgeSet_mono (deleteEdges_le {e}) (hF'.1 hx')
      · have hdel : G.deleteEdges (F : Set (Sym2 V)) =
            (G.deleteEdges {e}).deleteEdges (F' : Set (Sym2 V)) := by
          ext a b; simp [F, deleteEdges_adj]
        exact hdel ▸ hF'.2
    have hcard_le : F.card ≤ F'.card + 1 := Finset.card_insert_le e F'
    have hfes_le : G.fesNum ≤ F.card := fesNum_le_card_of_isFeedbackEdgeSet hF_fes; omega

/-- The feedback edge set number of any finite simple graph equals its cyclomatic number. -/
theorem fesNum_eq_cyclomaticNumber (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.fesNum = G.cyclomaticNumber := by
  classical
  apply le_antisymm (fesNum_le_cyclomaticNumber_aux G.cyclomaticNumber G rfl)
  obtain ⟨F, hF, hcard⟩ := exists_finset_isFeedbackEdgeSet_card_eq_fesNum G
  let H := G.deleteEdges (F : Set (Sym2 V))
  have hH_zero : H.cyclomaticNumber = 0 := cyclomaticNumber_eq_zero_iff_isAcyclic.mpr hF.2
  have hH_id := H.cyclomaticNumber_add_card_verts; have hG_id := G.cyclomaticNumber_add_card_verts
  have hsub : F ⊆ G.edgeFinset := fun x hx ↦ mem_edgeFinset.mpr (hF.1 hx)
  have hedge : H.edgeFinset.card + F.card = G.edgeFinset.card := by
    have hsdiff : H.edgeFinset = G.edgeFinset \ F := by ext x; simp [H]
    exact hsdiff ▸ Finset.card_sdiff_add_card_eq_card hsub
  have hcomp : Nat.card G.ConnectedComponent ≤ Nat.card H.ConnectedComponent :=
    card_connectedComponent_le_of_le (deleteEdges_le (F : Set (Sym2 V)))
  omega

/-- The empty simple graph on any finite vertex type has feedback edge set number `0`. -/
@[simp, grind =] theorem fesNum_bot : (⊥ : SimpleGraph V).fesNum = 0 :=
  Nat.eq_zero_of_le_zero (fesNum_le_card_of_isFeedbackEdgeSet (F := ∅) (by simp))

/-- A finite simple graph has feedback edge set number `0` if and only if it is acyclic. -/
@[simp, grind =] theorem fesNum_eq_zero_iff_isAcyclic {G : SimpleGraph V} [Finite V] :
    G.fesNum = 0 ↔ G.IsAcyclic := by
  classical
  let _ := Fintype.ofFinite V
  rw [fesNum_eq_cyclomaticNumber, cyclomaticNumber_eq_zero_iff_isAcyclic]

/-- Every finite tree has feedback edge set number `0`. -/
theorem IsTree.fesNum_eq_zero {G : SimpleGraph V} [Finite V] (hT : G.IsTree) : G.fesNum = 0 :=
  fesNum_eq_zero_iff_isAcyclic.mpr hT.isAcyclic

/-- Fundamental edge-component-vertex identity for `fesNum`: `G.fesNum + |V| = |E(G)| + ω(G)`. -/
theorem fesNum_add_card_verts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.fesNum + Fintype.card V = G.edgeFinset.card + Nat.card G.ConnectedComponent := by
  rw [fesNum_eq_cyclomaticNumber, cyclomaticNumber_add_card_verts]

/-- A finite simple graph is unicyclic if and only if it is connected and has `fesNum = 1`. -/
theorem isUnicyclic_iff_connected_and_fesNum_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] : G.IsUnicyclic ↔ G.Connected ∧ G.fesNum = 1 := by
  rw [isUnicyclic_iff_connected_and_cyclomaticNumber_eq_one, fesNum_eq_cyclomaticNumber]

/-- For any finite connected simple graph `G`, `G.fesNum + |V| = |E(G)| + 1`. -/
theorem Connected.fesNum_add_card_verts {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) : G.fesNum + Fintype.card V = G.edgeFinset.card + 1 := by
  rw [fesNum_eq_cyclomaticNumber, hG.cyclomaticNumber_add_card_verts]

/-- For any finite connected simple graph `G`, `G.fesNum = |E(G)| + 1 - |V|`. -/
theorem Connected.fesNum_eq {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) : G.fesNum = G.edgeFinset.card + 1 - Fintype.card V := by
  rw [fesNum_eq_cyclomaticNumber, hG.cyclomaticNumber_eq]
end FeedbackEdgeSet

/-! ### 2. Core Vertices, 2-Core (`twoCoreSet`), Base Graph (`baseGraph`), and Leaf Peeling -/
section CoreVerts
variable {V W : Type*}
/-- The finset of *core vertices* (vertices of degree at least `3`) of a finite simple graph
`G`. -/
def coreVerts (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Finset V :=
  Finset.univ.filter fun v ↦ 3 ≤ G.degree v

/-- Definitional expansion of `SimpleGraph.coreVerts`. -/
theorem coreVerts_def (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.coreVerts = Finset.univ.filter fun v ↦ 3 ≤ G.degree v := by rfl

/-- Membership characterization for `SimpleGraph.coreVerts`. -/
@[simp, grind =] theorem mem_coreVerts_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} : v ∈ G.coreVerts ↔ 3 ≤ G.degree v := by simp [coreVerts]

/-- Graph isomorphisms preserve membership in `coreVerts`. -/
theorem Iso.mem_coreVerts_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) {v : V} :
    e v ∈ H.coreVerts ↔ v ∈ G.coreVerts := by simp [e.degree_eq]

/-- Graph isomorphisms preserve the number of core vertices. -/
theorem Iso.card_coreVerts_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.coreVerts.card = H.coreVerts.card :=
  Finset.card_bij (fun v _ ↦ e v) (fun _ hv ↦ e.mem_coreVerts_iff.mpr hv)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun w hw ↦ ⟨e.symm w, e.mem_coreVerts_iff.mp (by simpa using hw), e.apply_symm_apply w⟩)
end CoreVerts

section TwoCoreAndBaseGraph
variable {V W : Type*}
private lemma two_le_degree_of_adj_ne {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {u x y : V} (hx : G.Adj u x) (hy : G.Adj u y) (hxy : x ≠ y) : 2 ≤ G.degree u := by
  classical
  rw [← card_neighborFinset_eq_degree]
  refine (Finset.card_pair hxy).symm.trans_le (Finset.card_le_card fun z hz ↦ ?_)
  rw [mem_neighborFinset]; rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hx
  · exact Finset.mem_singleton.mp hz ▸ hy

private lemma walk_support_eq_cons {G : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b), w.support = a :: w.support.tail
  | _, _, .nil => rfl
  | _, _, .cons _ _ => rfl

/-- The *2-core vertex set* of a simple graph `G`: the set of vertices belonging to some finite
vertex subset whose induced subgraph gives every vertex at least two distinct neighbors. -/
def twoCoreSet (G : SimpleGraph V) : Set V := {v : V | ∃ U : Set V, U.Finite ∧
    (∀ u : U, ∃ w₁ w₂ : U, w₁ ≠ w₂ ∧ (G.induce U).Adj u w₁ ∧ (G.induce U).Adj u w₂) ∧ v ∈ U}

/-- Definitional expansion of `SimpleGraph.twoCoreSet`. -/
theorem twoCoreSet_def (G : SimpleGraph V) : G.twoCoreSet = {v : V | ∃ U : Set V, U.Finite ∧
      (∀ u : U, ∃ w₁ w₂ : U, w₁ ≠ w₂ ∧ (G.induce U).Adj u w₁ ∧ (G.induce U).Adj u w₂) ∧
      v ∈ U} := by rfl

/-- Membership characterization for `SimpleGraph.twoCoreSet`. -/
theorem mem_twoCoreSet_iff {G : SimpleGraph V} {v : V} :
    v ∈ G.twoCoreSet ↔ ∃ U : Set V, U.Finite ∧
      (∀ u : U, ∃ w₁ w₂ : U, w₁ ≠ w₂ ∧ (G.induce U).Adj u w₁ ∧ (G.induce U).Adj u w₂) ∧
      v ∈ U := Iff.rfl

/-- Classical decidability of membership in `G.twoCoreSet`, scoped to `SimpleGraph`, enabling
`Fintype` synthesis for `G.twoCoreSet` whenever `[Fintype V]` is available. -/
noncomputable scoped instance instDecidablePredMemTwoCoreSet (G : SimpleGraph V) :
    DecidablePred (· ∈ G.twoCoreSet) := Classical.decPred _

/-- The *base graph* (2-core subgraph) $G_b$ of a simple graph `G`, induced on `G.twoCoreSet`. -/
def baseGraph (G : SimpleGraph V) : SimpleGraph G.twoCoreSet := G.induce G.twoCoreSet

/-- Definitional expansion of `SimpleGraph.baseGraph`. -/
theorem baseGraph_def (G : SimpleGraph V) : G.baseGraph = G.induce G.twoCoreSet := by rfl

/-- Decidable adjacency on `G.baseGraph` inherited from `[DecidableRel G.Adj]`. -/
instance instDecidableRelBaseGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel G.baseGraph.Adj := fun u v ↦ inferInstanceAs (Decidable (G.Adj u.1 v.1))

/-- Adjacency in `G.baseGraph` is adjacency in `G` between the underlying vertices. -/
@[simp, grind =] theorem baseGraph_adj {G : SimpleGraph V} {u v : G.twoCoreSet} :
    G.baseGraph.Adj u v ↔ G.Adj u.1 v.1 := Iff.rfl

/-- Canonical induced-subgraph embedding `G.baseGraph ↪g G`. -/
def baseGraphEmbedding (G : SimpleGraph V) : G.baseGraph ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := Iff.rfl

/-- Underlying vertex action of `SimpleGraph.baseGraphEmbedding`. -/
@[simp, grind =] theorem baseGraphEmbedding_apply (G : SimpleGraph V) (u : G.twoCoreSet) :
    G.baseGraphEmbedding u = u.1 := by rfl

/-- The empty simple graph has empty 2-core vertex set. -/
@[simp, grind =] theorem twoCoreSet_bot : (⊥ : SimpleGraph V).twoCoreSet = ∅ := by
  ext v; simp only [mem_twoCoreSet_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨U, _, hU2, hvU⟩; obtain ⟨_, _, _, hadj, _⟩ := hU2 ⟨v, hvU⟩; exact hadj

/-- Every vertex in `G.twoCoreSet` has at least two distinct neighbors inside `G.baseGraph`. -/
theorem exists_ne_adj_baseGraph {G : SimpleGraph V} (u : G.twoCoreSet) :
    ∃ w₁ w₂ : G.twoCoreSet, w₁ ≠ w₂ ∧ G.baseGraph.Adj u w₁ ∧ G.baseGraph.Adj u w₂ := by
  obtain ⟨U, hUfin, hU2, huU⟩ := u.2; obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hU2 ⟨u.1, huU⟩
  exact ⟨⟨w₁.1, U, hUfin, hU2, w₁.2⟩, ⟨w₂.1, U, hUfin, hU2, w₂.2⟩,
    fun heq ↦ hne (Subtype.ext (Subtype.mk.inj heq)), hadj₁, hadj₂⟩

/-- Every vertex of `G.baseGraph` has degree at least `2`. -/
theorem two_le_degree_baseGraph {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (u : G.twoCoreSet) : 2 ≤ G.baseGraph.degree u := by
  obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := exists_ne_adj_baseGraph u
  exact two_le_degree_of_adj_ne hadj₁ hadj₂ hne

private lemma mem_twoCoreSet_map_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {v : V} (hv : v ∈ G.twoCoreSet) : e v ∈ H.twoCoreSet := by
  obtain ⟨U, hUfin, hU2, hvU⟩ := hv; refine ⟨e '' U, hUfin.image e, ?_, ⟨v, hvU, rfl⟩⟩
  rintro ⟨_, y, hyU, rfl⟩; obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hU2 ⟨y, hyU⟩
  exact ⟨⟨e w₁.1, w₁.1, w₁.2, rfl⟩, ⟨e w₂.1, w₂.1, w₂.2, rfl⟩,
    fun heq ↦ hne (Subtype.ext (e.injective (Subtype.mk.inj heq))),
    e.map_rel_iff.mpr hadj₁, e.map_rel_iff.mpr hadj₂⟩

/-- Graph isomorphisms map `twoCoreSet` onto `twoCoreSet`. -/
theorem Iso.mem_twoCoreSet_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {v : V} :
    e v ∈ H.twoCoreSet ↔ v ∈ G.twoCoreSet :=
  ⟨fun h ↦ by simpa using mem_twoCoreSet_map_iso e.symm h, mem_twoCoreSet_map_iso e⟩

/-- A graph isomorphism `G ≃g H` induces a canonical isomorphism `G.baseGraph ≃g H.baseGraph`. -/
def Iso.baseGraphIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.baseGraph ≃g H.baseGraph where
  toFun u := ⟨e u.1, e.mem_twoCoreSet_iff.mpr u.2⟩
  invFun w := ⟨e.symm w.1, e.symm.mem_twoCoreSet_iff.mpr w.2⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv w := Subtype.ext (e.apply_symm_apply w.1); map_rel_iff' := e.map_rel_iff

/-- Underlying vertex action of `Iso.baseGraphIso`. -/
@[simp, grind =] theorem Iso.baseGraphIso_apply_coe {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : G.twoCoreSet) : (e.baseGraphIso u).1 = e u.1 := by rfl

/-- Underlying vertex action of `(Iso.baseGraphIso).symm`. -/
@[simp, grind =] theorem Iso.baseGraphIso_symm_apply_coe {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : H.twoCoreSet) : (e.baseGraphIso.symm w).1 = e.symm w.1 := by rfl

/-- Every vertex on a cycle of `G` belongs to `G.twoCoreSet`. -/
theorem Walk.IsCycle.mem_twoCoreSet_of_mem_support {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : c.IsCycle) {z : V} (hz : z ∈ c.support) : z ∈ G.twoCoreSet := by
  classical
  refine ⟨{w : V | w ∈ c.support}, c.support.finite_toSet, fun u ↦ ?_, hz⟩
  let c' := c.rotate u.1 u.2; have hc' : c'.IsCycle := hc.rotate u.2
  have hmem_rot : ∀ {w : V}, w ∈ c'.support → w ∈ c.support := fun hw ↦ by
    rw [walk_support_eq_cons] at hw; rcases List.mem_cons.mp hw with rfl | htail
    · exact u.2
    · exact List.mem_of_mem_tail ((c.support_rotate u.1 u.2).mem_iff.mp htail)
  exact ⟨⟨c'.snd, hmem_rot (c'.getVert_mem_support 1)⟩,
    ⟨c'.penultimate, hmem_rot (c'.getVert_mem_support (c'.length - 1))⟩,
    fun heq ↦ hc'.snd_ne_penultimate (Subtype.mk.inj heq),
    c'.adj_snd hc'.not_nil, (c'.adj_penultimate hc'.not_nil).symm⟩

private lemma exists_two_adj_of_mem_isPath_support {G : SimpleGraph V} {u v z : V}
    {p : G.Walk u v} (hp : p.IsPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ∃ w₁ w₂ : V, w₁ ≠ w₂ ∧ w₁ ∈ p.support ∧ w₂ ∈ p.support ∧ G.Adj z w₁ ∧ G.Adj z w₂ := by
  induction p with
  | nil => exact (hzu (List.mem_singleton.mp hz)).elim
  | @cons a b c hab q ih =>
    rcases List.mem_cons.mp hz with rfl | hzq
    · exact (hzu rfl).elim
    · by_cases hzb : z = b
      · subst hzb
        cases q with
        | nil => exact (hzv rfl).elim
        | @cons _ d _ hbd r =>
          have had : a ≠ d := fun h ↦
            ((Walk.cons_isPath_iff hab _).mp hp).2 (by subst h; simp [Walk.support_cons])
          exact ⟨a, d, had, List.mem_cons_self ..,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ r.start_mem_support), hab.symm, hbd⟩
      · obtain ⟨w₁, w₂, hne, hw₁, hw₂, hadj₁, hadj₂⟩ := ih hp.of_cons hzq hzb hzv
        exact ⟨w₁, w₂, hne, List.mem_cons_of_mem _ hw₁, List.mem_cons_of_mem _ hw₂, hadj₁, hadj₂⟩

/-- **Path convexity of `twoCoreSet`**: every simple path in `G` with both endpoints in
`G.twoCoreSet` lies entirely inside `G.twoCoreSet`. -/
theorem Walk.IsPath.mem_twoCoreSet_of_mem_support {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (hu : u ∈ G.twoCoreSet) (hv : v ∈ G.twoCoreSet) {z : V}
    (hz : z ∈ p.support) : z ∈ G.twoCoreSet := by
  obtain ⟨U₁, hfin₁, h2₁, hu₁⟩ := hu; obtain ⟨U₂, hfin₂, h2₂, hv₂⟩ := hv
  let U : Set V := U₁ ∪ U₂ ∪ {w : V | w ∈ p.support}
  refine ⟨U, (hfin₁.union hfin₂).union p.support.finite_toSet, fun x ↦ ?_, Or.inr hz⟩
  by_cases hx₁ : x.1 ∈ U₁
  · obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := h2₁ ⟨x.1, hx₁⟩
    exact ⟨⟨w₁.1, Or.inl (Or.inl w₁.2)⟩, ⟨w₂.1, Or.inl (Or.inl w₂.2)⟩,
      fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), hadj₁, hadj₂⟩
  · by_cases hx₂ : x.1 ∈ U₂
    · obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := h2₂ ⟨x.1, hx₂⟩
      exact ⟨⟨w₁.1, Or.inl (Or.inr w₁.2)⟩, ⟨w₂.1, Or.inl (Or.inr w₂.2)⟩,
        fun h ↦ hne (Subtype.ext (Subtype.mk.inj h)), hadj₁, hadj₂⟩
    · have hxp : x.1 ∈ p.support :=
        x.2.elim (fun h ↦ h.elim (fun h1 ↦ (hx₁ h1).elim) (fun h2 ↦ (hx₂ h2).elim)) id
      obtain ⟨w₁, w₂, hne, hw₁, hw₂, hadj₁, hadj₂⟩ :=
        exists_two_adj_of_mem_isPath_support hp hxp (fun h ↦ hx₁ (h ▸ hu₁))
          (fun h ↦ hx₂ (h ▸ hv₂))
      exact ⟨⟨w₁, Or.inr hw₁⟩, ⟨w₂, Or.inr hw₂⟩, fun h ↦ hne (Subtype.mk.inj h), hadj₁, hadj₂⟩

private def walkToBaseGraph {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ G.twoCoreSet),
      G.baseGraph.Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | u, _, .cons (v := w) hadj q, hp =>
    have hq : ∀ z ∈ q.support, z ∈ G.twoCoreSet := fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)
    Walk.cons (show G.baseGraph.Adj ⟨u, hp u (List.mem_cons_self ..)⟩
      ⟨w, hq w q.start_mem_support⟩ from hadj) (walkToBaseGraph q hq)

private lemma walkToBaseGraph_length {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (hp : ∀ z ∈ p.support, z ∈ G.twoCoreSet),
      (walkToBaseGraph p hp).length = p.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ q, _ => by simp [walkToBaseGraph, walkToBaseGraph_length q]

/-- Two vertices of `G.twoCoreSet` are reachable in `G.baseGraph` if and only if they are
reachable in `G`. -/
theorem baseGraph_reachable_iff {G : SimpleGraph V} {u v : G.twoCoreSet} :
    G.baseGraph.Reachable u v ↔ G.Reachable u.1 v.1 :=
  ⟨fun h ↦ h.map ⟨Subtype.val, fun hadj ↦ hadj⟩, fun h ↦
    let ⟨p, hp⟩ := h.exists_isPath
    ⟨walkToBaseGraph p fun _ hz ↦ hp.mem_twoCoreSet_of_mem_support u.2 v.2 hz⟩⟩

/-- If `G` is connected and `G.twoCoreSet` is nonempty, then `G.baseGraph` is connected. -/
theorem Connected.baseGraph {G : SimpleGraph V} (hG : G.Connected) (hne : G.twoCoreSet.Nonempty) :
    G.baseGraph.Connected := have : Nonempty G.twoCoreSet := hne.to_subtype
  ⟨fun u v ↦ baseGraph_reachable_iff.mpr (hG u.1 v.1)⟩

/-- **Isometric embedding of `baseGraph`**: distances in `G.baseGraph` agree identically with
distances in `G`. -/
theorem baseGraph_dist_eq {G : SimpleGraph V} (u v : G.twoCoreSet) :
    G.baseGraph.dist u v = G.dist u.1 v.1 := by
  classical
  by_cases hr : G.Reachable u.1 v.1
  · apply le_antisymm
    · obtain ⟨p, hp_len⟩ := hr.exists_walk_length_eq_dist
      let qB := walkToBaseGraph p.bypass fun _ hz ↦
        p.bypass_isPath.mem_twoCoreSet_of_mem_support u.2 v.2 hz
      calc G.baseGraph.dist u v ≤ qB.length := G.baseGraph.dist_le qB
        _ = p.bypass.length := walkToBaseGraph_length p.bypass _
        _ ≤ G.dist u.1 v.1 := hp_len ▸ p.length_bypass_le_length
    · obtain ⟨qB, hqB_len⟩ := (baseGraph_reachable_iff.mpr hr).exists_walk_length_eq_dist
      let qG : G.Walk u.1 v.1 := qB.map ⟨Subtype.val, fun hadj ↦ hadj⟩
      calc G.dist u.1 v.1 ≤ qG.length := G.dist_le qG
        _ = qB.length := Walk.length_map _ _
        _ = G.baseGraph.dist u v := hqB_len
  · have hrB : ¬G.baseGraph.Reachable u v := fun h ↦ hr (baseGraph_reachable_iff.mp h)
    rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hrB]

/-- A simple graph has empty 2-core if and only if it is acyclic. -/
@[simp, grind =] theorem twoCoreSet_eq_empty_iff_isAcyclic {G : SimpleGraph V} :
    G.twoCoreSet = ∅ ↔ G.IsAcyclic := by
  refine ⟨fun hemp u c hc ↦ ?_, fun hAcyc ↦ ?_⟩
  · have hmem : u ∈ G.twoCoreSet := hc.mem_twoCoreSet_of_mem_support c.start_mem_support
    rwa [hemp] at hmem
  · ext v; simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨U, hUfin, hU2, hvU⟩
    classical
    let _ : Fintype U := hUfin.fintype; let K := G.induce U
    have hK0 : K.cyclomaticNumber = 0 :=
      cyclomaticNumber_eq_zero_iff_isAcyclic.mpr (hAcyc.induce U)
    have hKid := K.cyclomaticNumber_add_card_verts
    have : Nonempty K.ConnectedComponent := ⟨K.connectedComponentMk ⟨v, hvU⟩⟩
    have hcomp_pos : 1 ≤ Nat.card K.ConnectedComponent := Nat.card_pos
    have hdeg2 : ∀ u : U, 2 ≤ K.degree u := fun u ↦
      let ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hU2 u; two_le_degree_of_adj_ne hadj₁ hadj₂ hne
    have hhand := K.sum_degrees_eq_twice_card_edges
    have hsum_ge : 2 * Fintype.card U ≤ ∑ u : U, K.degree u := by
      calc 2 * Fintype.card U = ∑ _u : U, 2 := by simp [mul_comm]
        _ ≤ ∑ u : U, K.degree u := Finset.sum_le_sum fun u _ ↦ hdeg2 u
    omega

/-- On a finite simple graph, `G.twoCoreSet` is nonempty if and only if `1 ≤ G.fesNum`. -/
theorem nonempty_twoCoreSet_iff_one_le_fesNum {G : SimpleGraph V} [Finite V] :
    G.twoCoreSet.Nonempty ↔ 1 ≤ G.fesNum := by
  rw [Set.nonempty_iff_ne_empty, Ne, twoCoreSet_eq_empty_iff_isAcyclic,
    ← fesNum_eq_zero_iff_isAcyclic]; omega

/-- No vertex of degree at most `1` belongs to `G.twoCoreSet`. -/
theorem notMem_twoCoreSet_of_degree_le_one {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≤ 1) : v ∉ G.twoCoreSet := fun hv_mem ↦ by
  obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := exists_ne_adj_baseGraph ⟨v, hv_mem⟩
  have h2 := two_le_degree_of_adj_ne (G := G) (u := v) (baseGraph_adj.mp hadj₁)
    (baseGraph_adj.mp hadj₂) (fun h ↦ hne (Subtype.ext h))
  omega

/-- No leaf of `G` belongs to `G.twoCoreSet`. -/
theorem notMem_twoCoreSet_of_mem_leaves {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : v ∈ G.leaves) : v ∉ G.twoCoreSet :=
  notMem_twoCoreSet_of_degree_le_one (mem_leaves_iff.mp hv).le

/-- Deleting any vertex `v` of degree at most `1` leaves the 2-core vertex set invariant. -/
theorem twoCoreSet_induce_compl_singleton {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≤ 1) :
    (G.induce ({v}ᶜ : Set V)).twoCoreSet = Subtype.val ⁻¹' G.twoCoreSet := by
  ext x; simp only [Set.mem_preimage, mem_twoCoreSet_iff]; constructor
  · rintro ⟨U', hU'fin, hU'2, hxU'⟩
    refine ⟨Subtype.val '' U', hU'fin.image Subtype.val, ?_, ⟨x, hxU', rfl⟩⟩
    rintro ⟨_, y, hyU', rfl⟩; obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hU'2 ⟨y, hyU'⟩
    exact ⟨⟨w₁.1.1, w₁.1, w₁.2, rfl⟩, ⟨w₂.1.1, w₂.1, w₂.2, rfl⟩,
      fun heq ↦ hne (Subtype.ext (Subtype.ext (Subtype.mk.inj heq))), hadj₁, hadj₂⟩
  · rintro ⟨U, hUfin, hU2, hxU⟩
    have hv_not : v ∉ U := fun hvU ↦ notMem_twoCoreSet_of_degree_le_one hv ⟨U, hUfin, hU2, hvU⟩
    let U' : Set ({v}ᶜ : Set V) := Subtype.val ⁻¹' U
    refine ⟨U', hUfin.preimage Subtype.val_injective.injOn, fun y ↦ ?_, hxU⟩
    obtain ⟨w₁, w₂, hne, hadj₁, hadj₂⟩ := hU2 ⟨y.1.1, y.2⟩
    exact ⟨⟨⟨w₁.1, fun h ↦ hv_not (h ▸ w₁.2)⟩, w₁.2⟩,
      ⟨⟨w₂.1, fun h ↦ hv_not (h ▸ w₂.2)⟩, w₂.2⟩,
      fun heq ↦ hne (Subtype.ext (congrArg (fun z : U' ↦ z.1.1) heq)), hadj₁, hadj₂⟩

/-- Canonical graph isomorphism between the base graph after deleting a vertex `v` of degree at
most `1` and the original base graph `G.baseGraph`. -/
def baseGraphInduceComplSingletonIso {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {v : V} (hv : G.degree v ≤ 1) : (G.induce ({v}ᶜ : Set V)).baseGraph ≃g G.baseGraph where
  toFun u := ⟨u.1.1, (Set.ext_iff.mp (twoCoreSet_induce_compl_singleton hv) u.1).mp u.2⟩
  invFun w := ⟨⟨w.1, fun h ↦ notMem_twoCoreSet_of_degree_le_one hv (h ▸ w.2)⟩,
    (Set.ext_iff.mp (twoCoreSet_induce_compl_singleton hv) _).mpr w.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl); right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- Underlying vertex action of `baseGraphInduceComplSingletonIso`. -/
@[simp, grind =] theorem baseGraphInduceComplSingletonIso_apply_coe {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {v : V} (hv : G.degree v ≤ 1)
    (u : (G.induce ({v}ᶜ : Set V)).twoCoreSet) :
    (baseGraphInduceComplSingletonIso hv u).1 = u.1.1 := by rfl

/-- Underlying vertex action of `(baseGraphInduceComplSingletonIso).symm`. -/
@[simp, grind =] theorem baseGraphInduceComplSingletonIso_symm_apply_coe {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] {v : V} (hv : G.degree v ≤ 1) (w : G.twoCoreSet) :
    ((baseGraphInduceComplSingletonIso hv).symm w).1.1 = w.1 := by rfl

/-- Canonical isomorphism `G.baseGraph ≃g G` when `G.twoCoreSet = Set.univ`. -/
def baseGraphOfTwoCoreSetEqUnivIso {G : SimpleGraph V} (h : G.twoCoreSet = Set.univ) :
    G.baseGraph ≃g G where
  toFun u := u.1; invFun v := ⟨v, h.symm ▸ Set.mem_univ v⟩
  left_inv _ := Subtype.ext rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Underlying vertex action of `baseGraphOfTwoCoreSetEqUnivIso`. -/
@[simp, grind =] theorem baseGraphOfTwoCoreSetEqUnivIso_apply {G : SimpleGraph V}
    (h : G.twoCoreSet = Set.univ) (u : G.twoCoreSet) :
    baseGraphOfTwoCoreSetEqUnivIso h u = u.1 := by rfl

/-- Underlying vertex action of `(baseGraphOfTwoCoreSetEqUnivIso).symm`. -/
@[simp, grind =] theorem baseGraphOfTwoCoreSetEqUnivIso_symm_apply_coe {G : SimpleGraph V}
    (h : G.twoCoreSet = Set.univ) (v : V) :
    ((baseGraphOfTwoCoreSetEqUnivIso h).symm v).1 = v := by rfl

/-- On a finite simple graph `G`, `G.twoCoreSet = Set.univ` if and only if `G` has minimum degree
at least `2`. -/
theorem twoCoreSet_eq_univ_iff {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] :
    G.twoCoreSet = Set.univ ↔ ∀ v : V, 2 ≤ G.degree v := by
  refine ⟨fun h v ↦ ?_, fun hMin ↦ ?_⟩
  · let iso := baseGraphOfTwoCoreSetEqUnivIso h
    have hv : v ∈ G.twoCoreSet := h.symm ▸ Set.mem_univ v
    have h2 := two_le_degree_baseGraph ⟨v, hv⟩; rwa [← iso.degree_eq ⟨v, hv⟩] at h2
  · ext v; simp only [Set.mem_univ, iff_true, mem_twoCoreSet_iff]
    refine ⟨Set.univ, Set.finite_univ, fun u ↦ ?_, Set.mem_univ v⟩
    have hcard : 1 < (G.neighborFinset u.1).card := by
      rw [card_neighborFinset_eq_degree]; have := hMin u.1; omega
    obtain ⟨w₁, hw₁, w₂, hw₂, hne⟩ := Finset.one_lt_card.mp hcard
    exact ⟨⟨w₁, Set.mem_univ _⟩, ⟨w₂, Set.mem_univ _⟩, fun h ↦ hne (Subtype.mk.inj h),
      (mem_neighborFinset G u.1 w₁).mp hw₁, (mem_neighborFinset G u.1 w₂).mp hw₂⟩

/-- If `G` is finite, connected, has nonempty 2-core, and `G.twoCoreSet ≠ Set.univ`, then `G`
contains a degree-`1` leaf lying outside `G.twoCoreSet`. -/
theorem exists_leaf_notMem_twoCoreSet {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : G.Connected) (hne : G.twoCoreSet.Nonempty) (hUniv : G.twoCoreSet ≠ Set.univ) :
    ∃ ℓ ∈ G.leaves, ℓ ∉ G.twoCoreSet := by
  rw [Ne, twoCoreSet_eq_univ_iff] at hUniv; push Not at hUniv; obtain ⟨ℓ, hℓ_lt⟩ := hUniv
  have hNotAcyc : ¬G.IsAcyclic := fun h ↦ hne.ne_empty (twoCoreSet_eq_empty_iff_isAcyclic.mpr h)
  have hcard3 : 3 ≤ Fintype.card V := three_le_card_of_not_isAcyclic hNotAcyc
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u, hu_ne⟩ := exists_ne ℓ; obtain ⟨p⟩ := hG ℓ u
  have hp_ne : ¬p.Nil := Walk.not_nil_of_ne hu_ne.symm; have hpos : 1 ≤ G.degree ℓ := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨p.snd, (mem_neighborFinset G ℓ p.snd).mpr (p.adj_snd hp_ne)⟩
  have hdeg1 : G.degree ℓ = 1 := by omega
  exact ⟨ℓ, mem_leaves_iff.mpr hdeg1, notMem_twoCoreSet_of_degree_le_one hdeg1.le⟩

private lemma card_compl_singleton_add_one [Fintype V] [DecidableEq V] (ℓ : V) :
    Fintype.card ({ℓ}ᶜ : Set V) + 1 = Fintype.card V := by
  have hc := Fintype.card_subtype_compl (· = ℓ)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨ℓ⟩
  have heq : Fintype.card ({ℓ}ᶜ : Set V) = Fintype.card {v : V // ¬v = ℓ} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.mem_compl_singleton_iff)
  rw [Fintype.card_subtype_eq] at hc; rw [heq, hc]; omega

private lemma card_edgeFinset_induce_compl_singleton_of_degree_eq_one {G : SimpleGraph V}
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {ℓ : V} (hℓ : G.degree ℓ = 1) :
    (G.induce ({ℓ}ᶜ : Set V)).edgeFinset.card + 1 = G.edgeFinset.card := by
  obtain ⟨u, hℓu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓ
  let H := G.induce ({ℓ}ᶜ : Set V); let emb : Sym2 ({ℓ}ᶜ : Set V) ↪ Sym2 V :=
    ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
  have hpart : G.edgeFinset = insert s(ℓ, u) (H.edgeFinset.map emb) := by
    ext e
    simp only [Finset.mem_insert, Finset.mem_map, mem_edgeFinset, emb,
      Function.Embedding.coeFn_mk]
    induction e using Sym2.ind with | _ a b =>
      simp only [mem_edgeSet]; constructor
      · intro hab
        by_cases ha : a = ℓ
        · subst ha; exact Or.inl (by rw [huniq b hab])
        · by_cases hb : b = ℓ
          · subst hb; exact Or.inl (by rw [huniq a hab.symm, Sym2.eq_swap])
          · exact Or.inr ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hab, rfl⟩
      · rintro (heq | ⟨x, hx, hxeq⟩)
        · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hℓu; exact hℓu.symm]
        · induction x using Sym2.ind with | _ x₁ x₂ =>
            change s(x₁.1, x₂.1) = s(a, b) at hxeq
            rcases Sym2.eq_iff.mp hxeq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hx; exact hx.symm]
  have hnotmem : s(ℓ, u) ∉ H.edgeFinset.map emb := by
    simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]; rintro ⟨x, _, hx⟩
    induction x using Sym2.ind with | _ x₁ x₂ =>
      change s(x₁.1, x₂.1) = s(ℓ, u) at hx
      rcases Sym2.eq_iff.mp hx with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact x₁.2 h1; exact x₂.2 h2]
  rw [hpart, Finset.card_insert_of_notMem hnotmem, Finset.card_map]

/-- Deleting a degree-`1` leaf from a finite connected simple graph preserves `fesNum`. -/
theorem Connected.fesNum_induce_compl_singleton_of_degree_eq_one {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) {ℓ : V} (hℓ : G.degree ℓ = 1) :
    (G.induce ({ℓ}ᶜ : Set V)).fesNum = G.fesNum := by
  classical
  have hConn' := hG.induce_compl_singleton_of_degree_eq_one hℓ
  have h1 := hG.fesNum_add_card_verts; have h2 := hConn'.fesNum_add_card_verts
  have hedge := card_edgeFinset_induce_compl_singleton_of_degree_eq_one hℓ
  have hcard := card_compl_singleton_add_one ℓ; omega

/-- **Leaf-peeling induction** from the 2-core (`baseGraph`) to any finite connected simple graph
with nonempty 2-core: a property `P` holding when `twoCoreSet = Set.univ` and preserved across
attaching a degree-`1` leaf holds for all finite connected graphs with nonempty 2-core. -/
theorem twoCoreSet_induction.{u}
    {P : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.Connected → H.twoCoreSet.Nonempty → Prop}
    (hBase : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hConn : H.Connected) (hne : H.twoCoreSet.Nonempty),
      H.twoCoreSet = Set.univ → P W H hConn hne)
    (hStep : ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (hConn : H.Connected) (hne : H.twoCoreSet.Nonempty) (ℓ : W),
      H.degree ℓ = 1 → ℓ ∉ H.twoCoreSet →
      ∀ (hConn' : (H.induce ({ℓ}ᶜ : Set W)).Connected)
        (hne' : (H.induce ({ℓ}ᶜ : Set W)).twoCoreSet.Nonempty),
        P ({ℓ}ᶜ : Set W) (H.induce ({ℓ}ᶜ : Set W)) hConn' hne' → P W H hConn hne)
    {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hne : G.twoCoreSet.Nonempty) : P V G hG hne := by
  suffices ∀ (n : ℕ) (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj] (hConn : H.Connected) (hne' : H.twoCoreSet.Nonempty),
      Fintype.card W = n → P W H hConn hne' from this (Fintype.card V) V G hG hne rfl
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro W _ _ H _ hConn hne' hcard; by_cases hUniv : H.twoCoreSet = Set.univ
    · exact hBase W H hConn hne' hUniv
    · obtain ⟨ℓ, hℓ_mem, hℓ_not⟩ := exists_leaf_notMem_twoCoreSet hConn hne' hUniv
      have hℓ : H.degree ℓ = 1 := mem_leaves_iff.mp hℓ_mem
      have hConn_sub := hConn.induce_compl_singleton_of_degree_eq_one hℓ; have ⟨w₀, hw₀⟩ := hne'
      have hne_sub : (H.induce ({ℓ}ᶜ : Set W)).twoCoreSet.Nonempty :=
        ⟨⟨w₀, fun h ↦ hℓ_not (h ▸ hw₀)⟩,
          by rw [twoCoreSet_induce_compl_singleton hℓ.le]; exact hw₀⟩
      have hcard_lt : Fintype.card ({ℓ}ᶜ : Set W) < n := by
        have := card_compl_singleton_add_one ℓ; omega
      exact hStep W H hConn hne' ℓ hℓ hℓ_not hConn_sub hne_sub
        (ih _ hcard_lt ({ℓ}ᶜ : Set W) (H.induce ({ℓ}ᶜ : Set W)) hConn_sub hne_sub rfl)

/-- For every finite connected simple graph `G`, `G.baseGraph` has the same feedback edge set
number as `G`. -/
theorem Connected.baseGraph_fesNum_eq {G : SimpleGraph V} [Finite V] (hG : G.Connected) :
    G.baseGraph.fesNum = G.fesNum := by
  classical
  let _ := Fintype.ofFinite V
  by_cases h0 : G.fesNum = 0
  · have hAcyc : G.IsAcyclic := fesNum_eq_zero_iff_isAcyclic.mp h0
    have hBaseAcyc : G.baseGraph.IsAcyclic := baseGraph_def G ▸ hAcyc.induce G.twoCoreSet
    rw [h0, fesNum_eq_zero_iff_isAcyclic.mpr hBaseAcyc]
  · have hne : G.twoCoreSet.Nonempty := nonempty_twoCoreSet_iff_one_le_fesNum.mpr (by omega)
    refine twoCoreSet_induction
      (P := fun W _ _ H _ _ _ ↦ H.baseGraph.fesNum = H.fesNum)
      (fun _ _ _ _ _ _ _ hUniv ↦ (baseGraphOfTwoCoreSetEqUnivIso hUniv).fesNum_eq)
      (fun _ _ _ _ _ hConn _ _ hℓ _ _ _ ih ↦ ?_) G hG hne
    rw [← (baseGraphInduceComplSingletonIso hℓ.le).fesNum_eq, ih,
      hConn.fesNum_induce_compl_singleton_of_degree_eq_one hℓ]
end TwoCoreAndBaseGraph

/-! ### 3. Core-Vertex Bounds and Subdivided-Multigraph Decomposition of `baseGraph` -/
section CoreDecomposition
variable {V : Type*}
private lemma walk_mem_edges_iff_exists_getVert {W : Type*} {H : SimpleGraph W} :
    ∀ {u v : W} (w : H.Walk u v) (x : Sym2 W),
      x ∈ w.edges ↔ ∃ k < w.length, x = s(w.getVert k, w.getVert (k + 1))
  | _, _, .nil, x => by simp
  | _, _, .cons _ q, x => by
    simp only [Walk.edges_cons, List.mem_cons, Walk.length_cons]; constructor
    · rintro (rfl | hx)
      · exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · obtain ⟨k, hk, rfl⟩ := (walk_mem_edges_iff_exists_getVert q x).mp hx
        exact ⟨k + 1, Nat.succ_lt_succ hk, by simp⟩
    · rintro ⟨_ | k, hk, rfl⟩
      · exact Or.inl (by simp)
      · exact Or.inr ((walk_mem_edges_iff_exists_getVert q _).mpr
          ⟨k, Nat.lt_of_succ_lt_succ hk, by simp⟩)

private lemma exists_inr_mem_of_mem_chainWalk_edges {B E : Type*} {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) {e : E} (hlen2 : 2 ≤ len e) {x : Sym2 _}
    (hx : x ∈ (chainWalk hValid e).edges) : ∃ i : Fin (len e - 1), Sum.inr ⟨e, i⟩ ∈ x := by
  obtain ⟨k, hk, rfl⟩ := (walk_mem_edges_iff_exists_getVert (chainWalk hValid e) x).mp hx
  rw [chainWalk_length] at hk
  cases k with
  | zero =>
    refine ⟨⟨0, by omega⟩, Sym2.mem_iff.mpr (Or.inr ?_)⟩
    simpa using (chainWalk_getVert_of_pos_of_lt hValid e Nat.zero_lt_one (by omega)).symm
  | succ m =>
    refine ⟨⟨m, by omega⟩, Sym2.mem_iff.mpr (Or.inl ?_)⟩
    simpa using (chainWalk_getVert_of_pos_of_lt hValid e (Nat.zero_lt_succ m) hk).symm

private lemma eq_of_inr_mem_edgeSet_chainGraph {B E : Type*} {src dst : E → B} {len : E → ℕ}
    {x : Sym2 (B ⊕ Σ e : E, Fin (len e - 1))} (hx : x ∈ (chainGraph src dst len).edgeSet)
    {e₁ e₂ : E} {i₁ : Fin (len e₁ - 1)} {i₂ : Fin (len e₂ - 1)}
    (h₁ : Sum.inr ⟨e₁, i₁⟩ ∈ x) (h₂ : Sum.inr ⟨e₂, i₂⟩ ∈ x) : e₁ = e₂ := by
  induction x using Sym2.ind with | _ a b =>
    have hab : (chainGraph src dst len).Adj a b := hx
    rcases Sym2.mem_iff.mp h₁ with rfl | rfl <;> rcases Sym2.mem_iff.mp h₂ with h₂ | h₂
    · exact (Sigma.mk.inj_iff.mp (Sum.inr.inj h₂)).1.symm
    · subst h₂; exact ((chainGraph_adj_inr_inr src dst len _ _).mp hab).1
    · subst h₂; exact ((chainGraph_adj_inr_inr src dst len _ _).mp hab.symm).1
    · exact (Sigma.mk.inj_iff.mp (Sum.inr.inj h₂)).1.symm

/-- Every chain walk `chainWalk hValid e` in a valid simple subdivided multigraph is a trail
(simple path when `src e ≠ dst e`, simple cycle when `src e = dst e`). -/
theorem chainWalk_isTrail {B E : Type*} {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) (e : E) : (chainWalk hValid e).IsTrail := by
  by_cases heq : src e = dst e
  · exact (Walk.isTrail_copy (chainWalk hValid e) rfl (congrArg Sum.inl heq.symm)).mp
      (chainWalk_isCycle hValid e heq).isTrail
  · exact (chainWalk_isPath hValid e heq).isTrail

/-- Distinct chains `e₁ ≠ e₂` in `chainGraph src dst len` have edge-disjoint chain walks. -/
theorem disjoint_edges_chainWalk {B E : Type*} {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len) {e₁ e₂ : E} (hne : e₁ ≠ e₂)
    {x : Sym2 (B ⊕ Σ e : E, Fin (len e - 1))}
    (hx₁ : x ∈ (chainWalk hValid e₁).edges) (hx₂ : x ∈ (chainWalk hValid e₂).edges) : False := by
  have hx_edge : x ∈ (chainGraph src dst len).edgeSet :=
    (chainWalk hValid e₁).edges_subset_edgeSet hx₁
  have h1_pos := hValid.1 e₁; have h2_pos := hValid.1 e₂
  have hlen1_edge : ∀ {e : E}, len e = 1 → x ∈ (chainWalk hValid e).edges →
      x = s(Sum.inl (src e), Sum.inl (dst e)) := by
    intro e h1 hx
    obtain ⟨k, hk, rfl⟩ := (walk_mem_edges_iff_exists_getVert (chainWalk hValid e) x).mp hx
    rw [chainWalk_length, h1] at hk; obtain rfl : k = 0 := by omega
    have hl : (chainWalk hValid e).length = 1 := (chainWalk_length hValid e).trans h1
    have hend : (chainWalk hValid e).getVert 1 = Sum.inl (dst e) :=
      (congrArg (chainWalk hValid e).getVert hl.symm).trans (chainWalk hValid e).getVert_length
    rw [Walk.getVert_zero, hend]
  by_cases hl₁ : len e₁ = 1 <;> by_cases hl₂ : len e₂ = 1
  · let inlFn : B → B ⊕ Σ e : E, Fin (len e - 1) := Sum.inl
    have hsym : s(src e₁, dst e₁) = s(src e₂, dst e₂) :=
      Sym2.map.injective (Sum.inl_injective : Function.Injective inlFn)
        (by change Sym2.map inlFn _ = Sym2.map inlFn _
            exact (hlen1_edge hl₁ hx₁).symm.trans (hlen1_edge hl₂ hx₂))
    exact hValid.2.2 e₁ e₂ hne hl₁ hl₂ hsym
  · obtain ⟨i₂, hi₂⟩ := exists_inr_mem_of_mem_chainWalk_edges hValid (by omega) hx₂
    rw [hlen1_edge hl₁ hx₁, Sym2.mem_iff] at hi₂; rcases hi₂ with h | h <;> cases h
  · obtain ⟨i₁, hi₁⟩ := exists_inr_mem_of_mem_chainWalk_edges hValid (by omega) hx₁
    rw [hlen1_edge hl₂ hx₂, Sym2.mem_iff] at hi₁; rcases hi₁ with h | h <;> cases h
  · obtain ⟨i₁, hi₁⟩ := exists_inr_mem_of_mem_chainWalk_edges hValid (by omega) hx₁
    obtain ⟨i₂, hi₂⟩ := exists_inr_mem_of_mem_chainWalk_edges hValid (by omega) hx₂
    exact hne (eq_of_inr_mem_edgeSet_chainGraph hx_edge hi₁ hi₂)

private lemma exists_mem_chainWalk_edges_of_adj {B E : Type*} {src dst : E → B} {len : E → ℕ}
    (hValid : IsSimpleSubdivision src dst len)
    {a b : B ⊕ Σ e : E, Fin (len e - 1)} (hab : (chainGraph src dst len).Adj a b) :
    ∃ e : E, s(a, b) ∈ (chainWalk hValid e).edges := by
  have hget_inr : ∀ (e : E) (k : ℕ) (i : Fin (len e - 1)), 0 < k → k < len e → k - 1 = i.1 →
      (chainWalk hValid e).getVert k = Sum.inr ⟨e, i⟩ := fun e k i hk0 hklt hki ↦ by
    rw [chainWalk_getVert_of_pos_of_lt hValid e hk0 hklt]
    exact congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext hki)))
  have h_inl_inr : ∀ (u : B) (e : E) (i : Fin (len e - 1)),
      (chainGraph src dst len).Adj (Sum.inl u) (Sum.inr ⟨e, i⟩) →
        s(Sum.inl u, Sum.inr ⟨e, i⟩) ∈ (chainWalk hValid e).edges := by
    intro u e i h; rw [chainGraph_adj_inl_inr] at h; dsimp only at h
    have hi_lt : i.1 < len e - 1 := i.2; rcases h with ⟨rfl, hi0⟩ | ⟨rfl, hi_last⟩
    · refine (walk_mem_edges_iff_exists_getVert _ _).mpr ⟨0, by rw [chainWalk_length]; omega, ?_⟩
      rw [Walk.getVert_zero, hget_inr e 1 i Nat.zero_lt_one (by omega) hi0.symm]
    · refine (walk_mem_edges_iff_exists_getVert _ _).mpr
        ⟨len e - 1, by rw [chainWalk_length]; omega, ?_⟩
      have hlen_eq : len e - 1 + 1 = (chainWalk hValid e).length := by
        rw [chainWalk_length]; omega
      have hv_end : (chainWalk hValid e).getVert (len e - 1 + 1) = Sum.inl (dst e) :=
        (congrArg (chainWalk hValid e).getVert hlen_eq).trans (chainWalk hValid e).getVert_length
      rw [hget_inr e (len e - 1) i (by omega) (by omega) (by omega), hv_end, Sym2.eq_swap]
  rcases a with u | ⟨e₁, i₁⟩ <;> rcases b with v | ⟨e₂, i₂⟩
  · obtain ⟨_, e, hl1, hsym⟩ := hab
    refine ⟨e, (walk_mem_edges_iff_exists_getVert _ _).mpr
      ⟨0, by rw [chainWalk_length]; omega, ?_⟩⟩
    have hlen_eq : (1 : ℕ) = (chainWalk hValid e).length :=
      hl1.symm.trans (chainWalk_length hValid e).symm
    have hv1 : (chainWalk hValid e).getVert 1 = Sum.inl (dst e) :=
      (congrArg (chainWalk hValid e).getVert hlen_eq).trans (chainWalk hValid e).getVert_length
    let inlFn : B → B ⊕ Σ e' : E, Fin (len e' - 1) := Sum.inl
    have hmap : s(inlFn (src e), inlFn (dst e)) = s(inlFn u, inlFn v) := by
      simpa using congrArg (Sym2.map inlFn) hsym
    rw [Walk.getVert_zero, hv1]; exact hmap.symm
  · exact ⟨e₂, h_inl_inr u e₂ i₂ hab⟩
  · rw [Sym2.eq_swap]; exact ⟨e₁, h_inl_inr v e₁ i₁ hab.symm⟩
  · have h_inr_step : ∀ (e : E) (j₁ j₂ : Fin (len e - 1)), j₁.1 + 1 = j₂.1 →
        s((Sum.inr ⟨e, j₁⟩ : B ⊕ Σ e' : E, Fin (len e' - 1)), Sum.inr ⟨e, j₂⟩) ∈
          (chainWalk hValid e).edges := fun e j₁ j₂ hj ↦ by
      have hj₂ := j₂.2; refine (walk_mem_edges_iff_exists_getVert _ _).mpr
        ⟨j₁.1 + 1, by rw [chainWalk_length]; omega, ?_⟩
      rw [hget_inr e (j₁.1 + 1) j₁ (by omega) (by omega) (by omega),
        hget_inr e (j₁.1 + 2) j₂ (by omega) (by omega) (by omega)]
    obtain ⟨rfl, hij | hij⟩ := hab
    · exact ⟨e₁, h_inr_step e₁ i₁ i₂ hij⟩
    · rw [Sym2.eq_swap]; exact ⟨e₁, h_inr_step e₁ i₂ i₁ hij⟩

/-- Every edge of `chainGraph src dst len` belongs to the edge list of `chainWalk hValid e` for a
unique chain `e : E`. -/
theorem existsUnique_mem_chainWalk_edges_of_mem_edgeSet {B E : Type*} {src dst : E → B}
    {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len)
    {x : Sym2 (B ⊕ Σ e : E, Fin (len e - 1))} (hx : x ∈ (chainGraph src dst len).edgeSet) :
    ∃! e : E, x ∈ (chainWalk hValid e).edges := by
  induction x using Sym2.ind with | _ a b =>
    obtain ⟨e, he⟩ := exists_mem_chainWalk_edges_of_adj hValid hx; exact ⟨e, he, fun e' he' ↦ by
      by_contra hne; exact disjoint_edges_chainWalk hValid (Ne.symm hne) he he'⟩

private lemma card_loops_le_fesNum {B E : Type*} [Finite B] [Fintype E] [DecidableEq B]
    {src dst : E → B} {len : E → ℕ} (hValid : IsSimpleSubdivision src dst len) :
    (Finset.univ.filter fun e : E ↦ src e = dst e).card ≤ (chainGraph src dst len).fesNum := by
  classical
  let C := chainGraph src dst len
  obtain ⟨F, hF, hFcard⟩ := exists_finset_isFeedbackEdgeSet_card_eq_fesNum C
  let loops : Finset E := Finset.univ.filter fun e : E ↦ src e = dst e
  change loops.card ≤ C.fesNum
  by_cases hloops_ne : loops.Nonempty
  · obtain ⟨e₀, he₀⟩ := hloops_ne
    have hex : ∀ e ∈ loops, ∃ x ∈ F, x ∈ (chainWalk hValid e).edges := fun e he ↦ by
      have heq : src e = dst e := (Finset.mem_filter.mp he).2
      obtain ⟨x, hx_edges, hxF⟩ := hF.exists_mem_edges_of_isCycle (chainWalk_isCycle hValid e heq)
      rw [Walk.edges_copy] at hx_edges; exact ⟨x, hxF, hx_edges⟩
    choose pick hpickF hpickEdges using hex
    let fn : E → Sym2 (B ⊕ Σ e : E, Fin (len e - 1)) :=
      fun e ↦ if he : e ∈ loops then pick e he else pick e₀ he₀
    rw [← hFcard]; refine Finset.card_le_card_of_injOn fn
      (fun e he ↦ Finset.mem_coe.mpr (by
        have he' : e ∈ loops := Finset.mem_coe.mp he
        dsimp only [fn]; rw [dite_eq_left he']; exact hpickF e he'))
      (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
    have he₁' : e₁ ∈ loops := Finset.mem_coe.mp he₁
    have he₂' : e₂ ∈ loops := Finset.mem_coe.mp he₂
    dsimp only [fn] at heq; rw [dite_eq_left he₁', dite_eq_left he₂'] at heq; by_contra hne
    exact disjoint_edges_chainWalk hValid hne (hpickEdges e₁ he₁') (heq ▸ hpickEdges e₂ he₂')
  · rw [Finset.not_nonempty_iff_eq_empty.mp hloops_ne, Finset.card_empty]; exact Nat.zero_le _

/-- Every finite connected simple graph `G` with `2 ≤ G.fesNum` has at least one core vertex (of
degree at least `3`) in its base graph `G.baseGraph`. -/
theorem Connected.nonempty_coreVerts_baseGraph {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (hk : 2 ≤ G.fesNum) :
    G.baseGraph.coreVerts.Nonempty := by
  have hne : G.twoCoreSet.Nonempty := nonempty_twoCoreSet_iff_one_le_fesNum.mpr (by omega)
  have hBaseConn : G.baseGraph.Connected := hG.baseGraph hne
  have hBaseFes : G.baseGraph.fesNum = G.fesNum := hG.baseGraph_fesNum_eq
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall2 : ∀ u : G.twoCoreSet, G.baseGraph.degree u = 2 := fun u ↦ by
    have hge2 := two_le_degree_baseGraph u
    have hnot : u ∉ G.baseGraph.coreVerts := by simp [hemp]
    rw [mem_coreVerts_iff] at hnot; omega
  have hhand := G.baseGraph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : G.twoCoreSet, G.baseGraph.degree u = 2 * Fintype.card G.twoCoreSet := by
    calc ∑ u : G.twoCoreSet, G.baseGraph.degree u
        = ∑ _u : G.twoCoreSet, 2 := Finset.sum_congr rfl fun u _ ↦ hall2 u
      _ = 2 * Fintype.card G.twoCoreSet := by simp [mul_comm]
  have hUni : G.baseGraph.IsUnicyclic := isUnicyclic_iff.mpr ⟨hBaseConn, by omega⟩
  have h1 : G.baseGraph.fesNum = 1 := (isUnicyclic_iff_connected_and_fesNum_eq_one.mp hUni).2
  omega

/-- For any finite connected simple graph `G` with `2 ≤ G.fesNum`, the base graph `G.baseGraph`
has at most `2 * G.fesNum - 2` core vertices. -/
theorem Connected.card_coreVerts_baseGraph_le {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (hk : 2 ≤ G.fesNum) :
    G.baseGraph.coreVerts.card ≤ 2 * G.fesNum - 2 := by
  classical
  have hne : G.twoCoreSet.Nonempty := nonempty_twoCoreSet_iff_one_le_fesNum.mpr (by omega)
  have hBaseConn : G.baseGraph.Connected := hG.baseGraph hne
  have hBaseFes : G.baseGraph.fesNum = G.fesNum := hG.baseGraph_fesNum_eq
  have hId := hBaseConn.fesNum_add_card_verts
  have hhand := G.baseGraph.sum_degrees_eq_twice_card_edges; have hpt : ∀ u : G.twoCoreSet,
      2 + (if u ∈ G.baseGraph.coreVerts then 1 else 0) ≤ G.baseGraph.degree u := fun u ↦ by
    by_cases hu : u ∈ G.baseGraph.coreVerts
    · simp only [hu, ↓reduceIte]; exact mem_coreVerts_iff.mp hu
    · simp only [hu, ↓reduceIte, add_zero]; exact two_le_degree_baseGraph u
  have hsum_le : 2 * Fintype.card G.twoCoreSet + G.baseGraph.coreVerts.card ≤
      ∑ u : G.twoCoreSet, G.baseGraph.degree u := by
    calc 2 * Fintype.card G.twoCoreSet + G.baseGraph.coreVerts.card
        = (∑ _u : G.twoCoreSet, 2) +
            ∑ u : G.twoCoreSet, (if u ∈ G.baseGraph.coreVerts then 1 else 0) := by
          simp [mul_comm, Finset.sum_boole, coreVerts_def]
      _ = ∑ u : G.twoCoreSet, (2 + if u ∈ G.baseGraph.coreVerts then 1 else 0) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ u : G.twoCoreSet, G.baseGraph.degree u := Finset.sum_le_sum fun u _ ↦ hpt u
  omega

/-- Concrete `Fin`-indexed form of the base-graph chain decomposition: for every finite connected
simple graph `G` with `2 ≤ G.fesNum`, `G.baseGraph` is isomorphic to a connected simple subdivided
multigraph `chainGraph src dst len` on `Fin n` branch vertices (`n = G.baseGraph.coreVerts.card`)
and `Fin m` chains satisfying `1 ≤ n ≤ 2 * G.fesNum - 2`, `m = n + G.fesNum - 1 ≤ 3 * G.fesNum -
3`, and at most `G.fesNum` loop chains (`src e = dst e`). -/
theorem Connected.exists_baseGraph_iso_chainGraph_fin {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (hk : 2 ≤ G.fesNum) :
    ∃ (n m : ℕ) (src dst : Fin m → Fin n) (len : Fin m → ℕ)
      (φ : G.baseGraph ≃g chainGraph src dst len),
      IsSimpleSubdivision src dst len ∧
      φ '' (G.baseGraph.coreVerts : Set G.twoCoreSet) = Sum.inl '' Set.univ ∧
      n = G.baseGraph.coreVerts.card ∧ (1 ≤ n ∧ n ≤ 2 * G.fesNum - 2) ∧
      (m = n + G.fesNum - 1 ∧ m ≤ 3 * G.fesNum - 3) ∧
      (Finset.univ.filter fun e : Fin m ↦ src e = dst e).card ≤ G.fesNum := by
  classical
  have hne : G.twoCoreSet.Nonempty := nonempty_twoCoreSet_iff_one_le_fesNum.mpr (by omega)
  have hBaseConn : G.baseGraph.Connected := hG.baseGraph hne
  have hCoreNe : G.baseGraph.coreVerts.Nonempty := hG.nonempty_coreVerts_baseGraph hk
  have hCoreLe : G.baseGraph.coreVerts.card ≤ 2 * G.fesNum - 2 :=
    hG.card_coreVerts_baseGraph_le hk
  obtain ⟨u₀, hu₀⟩ := hCoreNe; obtain ⟨m, src₀, dst₀, len, hValid₀, hDeg₀, hChainConn₀, ⟨iso₀⟩⟩ :=
    exists_iso_chainGraph hBaseConn two_le_degree_baseGraph ⟨u₀, mem_coreVerts_iff.mp hu₀⟩
  let B₀ := {u : G.twoCoreSet // 3 ≤ G.baseGraph.degree u}; let n := G.baseGraph.coreVerts.card
  have hcardB₀ : Fintype.card B₀ = n := by
    dsimp only [B₀, n]; rw [coreVerts_def, Fintype.card_subtype]
  let eB : B₀ ≃ Fin n := Fintype.equivFinOfCardEq hcardB₀
  let src : Fin m → Fin n := fun e ↦ eB (src₀ e); let dst : Fin m → Fin n := fun e ↦ eB (dst₀ e)
  have hValid : IsSimpleSubdivision src dst len := by
    rw [isSimpleSubdivision_iff] at hValid₀ ⊢
    refine ⟨hValid₀.1, fun e heq ↦ hValid₀.2.1 e (eB.injective heq),
      fun e₁ e₂ hne' hl₁ hl₂ hsym ↦ hValid₀.2.2 e₁ e₂ hne' hl₁ hl₂ ?_⟩
    exact Sym2.map.injective eB.injective (by simpa [src, dst] using hsym)
  let reindexIso : chainGraph src₀ dst₀ len ≃g chainGraph src dst len :=
    { toEquiv := Equiv.sumCongr eB (Equiv.refl _)
      map_rel_iff' := by
        rintro (u | ⟨e₁, i₁⟩) (v | ⟨e₂, i₂⟩)
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, chainGraph_adj_inl_inl, ne_eq,
            eB.injective.eq_iff, src, dst]
          refine and_congr_right fun _ ↦ exists_congr fun e ↦ and_congr_right fun _ ↦ ?_
          exact ⟨fun h ↦ Sym2.map.injective eB.injective (by simpa using h),
            fun h ↦ by simpa using congrArg (Sym2.map eB) h⟩
        · simp [Equiv.sumCongr_apply, src, dst, eB.injective.eq_iff]
        · simp [Equiv.sumCongr_apply, src, dst, eB.injective.eq_iff]
        · simp [Equiv.sumCongr_apply] }
  let φ : G.baseGraph ≃g chainGraph src dst len := iso₀.trans reindexIso
  have hChainConn : (chainGraph src dst len).Connected := reindexIso.connected_iff.mp hChainConn₀
  have hDegInl : ∀ b : Fin n, 3 ≤ (chainGraph src dst len).degree (Sum.inl b) := fun b ↦ by
    have hdeg_b₀ : (chainGraph src₀ dst₀ len).degree (Sum.inl (eB.symm b)) =
        G.baseGraph.degree (eB.symm b).1 := by rw [degree_chainGraph_inl hValid₀, hDeg₀]
    have h3 : 3 ≤ G.baseGraph.degree (eB.symm b).1 := (eB.symm b).2
    have heq : reindexIso (Sum.inl (eB.symm b)) = Sum.inl b := by
      change Sum.inl (eB (eB.symm b)) = Sum.inl b; rw [eB.apply_symm_apply]
    have htr := reindexIso.degree_eq (Sum.inl (eB.symm b)); rw [heq] at htr; omega
  have hCoreImg : φ '' (G.baseGraph.coreVerts : Set G.twoCoreSet) = Sum.inl '' Set.univ := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, mem_coreVerts_iff, Set.mem_univ, true_and]
    rcases x with b | ⟨e, i⟩
    · refine ⟨fun _ ↦ ⟨b, rfl⟩, fun ⟨b', hb'⟩ ↦ ?_⟩
      cases hb'; refine ⟨φ.symm (Sum.inl b), ?_, φ.apply_symm_apply _⟩
      rw [← φ.degree_eq (φ.symm (Sum.inl b)), φ.apply_symm_apply]; exact hDegInl b
    · refine ⟨fun ⟨u, hu3, hφu⟩ ↦ ?_, fun ⟨_, hb⟩ ↦ by cases hb⟩
      have hdeg2 : (chainGraph src dst len).degree (φ u) = 2 := by
        rw [hφu, degree_chainGraph_inr hValid e i]
      rw [φ.degree_eq u] at hdeg2; omega
  have hChainFes : (chainGraph src dst len).fesNum = G.fesNum := by
    rw [← φ.fesNum_eq, hG.baseGraph_fesNum_eq]
  have hBranchId := card_edgeFinset_chainGraph_add_card_branch hValid
  have hChainId := hChainConn.fesNum_add_card_verts
  rw [Fintype.card_fin, Fintype.card_fin] at hBranchId
  have hm_eq : m = n + G.fesNum - 1 := by omega
  have hn_pos : 1 ≤ n := Finset.card_pos.mpr ⟨u₀, hu₀⟩
  exact ⟨n, m, src, dst, len, φ, hValid, hCoreImg, rfl, ⟨hn_pos, hCoreLe⟩,
    ⟨hm_eq, by omega⟩, hChainFes ▸ card_loops_le_fesNum hValid⟩

/-- **Subdivided-multigraph decomposition of the base graph**: for any finite connected simple
graph `G` with `2 ≤ G.fesNum`, there exist finite types `B E : Type` with decidable equality, maps
`src dst : E → B` and `len : E → ℕ`, and a graph isomorphism
`φ : G.baseGraph ≃g chainGraph src dst len` such that `(src, dst, len)` is a valid simple
subdivision, `φ` maps `G.baseGraph.coreVerts` bijectively onto `Sum.inl '' Set.univ`,
`1 ≤ |B| ≤ 2 * G.fesNum - 2`, `|E| = |B| + G.fesNum - 1 ≤ 3 * G.fesNum - 3`, and at most
`G.fesNum` chains are loop cycles (`src e = dst e`). -/
theorem Connected.exists_baseGraph_iso_chainGraph {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : G.Connected) (hk : 2 ≤ G.fesNum) :
    ∃ (B E : Type) (_ : Fintype B) (_ : Fintype E) (_ : DecidableEq B) (_ : DecidableEq E)
      (src dst : E → B) (len : E → ℕ) (φ : G.baseGraph ≃g chainGraph src dst len),
      IsSimpleSubdivision src dst len ∧
      Set.BijOn φ (G.baseGraph.coreVerts : Set G.twoCoreSet) (Sum.inl '' Set.univ) ∧
      Fintype.card B = G.baseGraph.coreVerts.card ∧
      (1 ≤ Fintype.card B ∧ Fintype.card B ≤ 2 * G.fesNum - 2) ∧
      (Fintype.card E = Fintype.card B + G.fesNum - 1 ∧ Fintype.card E ≤ 3 * G.fesNum - 3) ∧
      (Finset.univ.filter fun e : E ↦ src e = dst e).card ≤ G.fesNum := by
  obtain ⟨n, m, src, dst, len, φ, hValid, hCoreImg, hn_eq, hn_bounds, hm_bounds, hloops⟩ :=
    hG.exists_baseGraph_iso_chainGraph_fin hk
  refine ⟨Fin n, Fin m, inferInstance, inferInstance, inferInstance, inferInstance,
    src, dst, len, φ, hValid, ⟨fun u hu ↦ hCoreImg ▸ ⟨u, hu, rfl⟩, φ.injective.injOn, ?_⟩,
    by rw [Fintype.card_fin, hn_eq], by simpa [Fintype.card_fin] using hn_bounds,
    by simpa [Fintype.card_fin] using hm_bounds, hloops⟩
  intro x hx; rw [← hCoreImg] at hx; obtain ⟨u, hu, rfl⟩ := hx; exact ⟨u, hu, rfl⟩
end CoreDecomposition

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses

/-- `pathGraph 3` is acyclic, so its feedback edge set number is `0` and its 2-core is empty. -/
theorem fesNum_and_twoCoreSet_pathGraph_three :
    (pathGraph 3).fesNum = 0 ∧ (pathGraph 3).twoCoreSet = ∅ :=
  ⟨(isTree_pathGraph_add_one 2).fesNum_eq_zero,
    twoCoreSet_eq_empty_iff_isAcyclic.mpr (isTree_pathGraph_add_one 2).isAcyclic⟩

/-- `completeGraph (Fin 4)` (`K₄`) is connected with `fesNum = 3 ≥ 2`, full 2-core `Set.univ`, and
`4 = 2 * 3 - 2` core vertices, demonstrating joint inhabitation and upper-bound sharpness of
`Connected.card_coreVerts_baseGraph_le`. -/
theorem completeGraph_fin_four_core_witness :
    (completeGraph (Fin 4)).Connected ∧
      (completeGraph (Fin 4)).fesNum = 3 ∧ (completeGraph (Fin 4)).twoCoreSet = Set.univ ∧
      (completeGraph (Fin 4)).baseGraph.coreVerts.card = 4 := by
  have hUniv : (completeGraph (Fin 4)).twoCoreSet = Set.univ := by
    rw [twoCoreSet_eq_univ_iff]; intro v; decide +revert
  refine ⟨connected_top, ?_, hUniv, ?_⟩
  · rw [fesNum_eq_cyclomaticNumber, cyclomaticNumber_completeGraph_fin_four]
  · rw [(baseGraphOfTwoCoreSetEqUnivIso hUniv).card_coreVerts_eq]; decide

/-- Attaching a leaf to `completeGraph (Fin 4)` yields a connected graph with `fesNum = 3 ≥ 2` and
a proper nonempty 2-core (`twoCoreSet ≠ Set.univ`), inhabiting both the chain decomposition and
nontrivial leaf peeling simultaneously. -/
theorem attachLeaf_completeGraph_fin_four_witness :
    let G := (completeGraph (Fin 4)).adjoinLeaf 0
    G.Connected ∧ G.fesNum = 3 ∧ G.twoCoreSet.Nonempty ∧ G.twoCoreSet ≠ Set.univ := by
  intro G; have hConn : G.Connected := by
    refine ⟨fun x y ↦ ?_⟩; have hreach0 : ∀ z : Option (Fin 4), G.Reachable (some 0) z := fun
      | none => Adj.reachable (by simp [G])
      | some w => ((connected_top : (completeGraph (Fin 4)).Connected) 0 w).map
          ⟨Option.some, fun h ↦ h⟩
    exact (hreach0 x).symm.trans (hreach0 y)
  have hdeg_none : G.degree none = 1 := degree_attachLeaf_none (completeGraph (Fin 4)) 0
  have hIsoCompl : G.induce ({(none : Option (Fin 4))}ᶜ : Set (Option (Fin 4))) ≃g
      completeGraph (Fin 4) :=
    { toFun := fun x ↦ Option.get x.1 (Option.isSome_iff_ne_none.mpr x.2)
      invFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
      left_inv := fun ⟨x, hx⟩ ↦ by cases x with | none => exact (hx rfl).elim | some _ => rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        rintro ⟨none | _, ha⟩ ⟨none | _, hb⟩ <;>
          first | exact (ha rfl).elim | exact (hb rfl).elim | rfl }
  have hFes : G.fesNum = 3 := by
    rw [← hConn.fesNum_induce_compl_singleton_of_degree_eq_one hdeg_none,
      hIsoCompl.fesNum_eq, fesNum_eq_cyclomaticNumber, cyclomaticNumber_completeGraph_fin_four]
  exact ⟨hConn, hFes, nonempty_twoCoreSet_iff_one_le_fesNum.mpr (by omega),
    fun hU ↦ notMem_twoCoreSet_of_degree_le_one hdeg_none.le (hU ▸ Set.mem_univ none)⟩

end Witnesses
end SimpleGraph
