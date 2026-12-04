module

public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian

/-!
# Subtree Intersection Models, Helly Clique Subtrees, and Connecting Paths

This module develops subtree intersection models (`SimpleGraph.IsSubtreeModel`,
`SimpleGraph.HasSubtreeModel`) of arbitrary simple graphs `G : SimpleGraph V` in a host tree
`T : SimpleGraph I`, together with the induced clique-cover tree decomposition, path interception
and vertex separation, Helly's property for subtrees and maximal-clique subtrees, and minimal
connecting paths between disjoint subtrees:

1. **Subtree intersection models (`IsSubtreeModel`, `HasSubtreeModel`)**: an assignment
   `S : V → T.Subgraph` of subtrees of a tree `T` such that distinct vertices `u ≠ v` are
   adjacent in `G` iff `(S u).verts ∩ (S v).verts` is nonempty, with tree-isomorphism covariance,
   graph-isomorphism transport, induced subgraphs, and universe-small index reduction.
2. **Clique-cover tree decomposition, chordality, and path interception**: the cover map
   `subtreeCover S x = {v : V | x ∈ (S v).verts}` (`h.cover x`) forms a tree decomposition of
   `G` with clique bags, implying `G.IsChordal` and the path-interception / vertex-separation
   lemma along unique paths in `T`.
3. **Helly property and clique subtrees (`cliqueSubtree`)**: finite pairwise-intersecting families
   of subtrees of a tree have nonempty common intersection; for any finite clique `C`,
   `cliqueSubtree S C = ⨅ v ∈ C, S v` is nonempty (and a subtree when `C` is nonempty), and for
   maximal cliques `C` it maps surjectively to `C`-bags with pairwise disjoint vertex sets across
   distinct maximal cliques.
4. **Connecting paths between disjoint subtrees (`IsTree.connectingPath`)**: for disjoint subtrees
   `S₁, S₂` in `T`, there is a unique closest pair `(a, b) ∈ S₁.verts × S₂.verts` minimizing
   `T.dist a b`, equivalently lying on every `T`-path from `S₁` to `S₂`. The induced path subgraph
   `hT.connectingPath` meets `S₁` solely at `a` and `S₂` solely at `b`, minimizes connected
   joins `S₁ ⊔ S₂ ⊔ P`, and separates non-adjacent vertices of distinct maximal cliques `C₁, C₃`
   whenever `cliqueSubtree S C₂` meets the connecting path between `cliqueSubtree S C₁` and
   `cliqueSubtree S C₃`.
5. **Concrete positive and negative witnesses**: `pathGraph 3` admits a subtree model over
   `pathGraph 2`, whereas `cycleGraph 4` admits no subtree model because it is not chordal.

## Main declarations

* `SimpleGraph.IsSubtreeModel`, `SimpleGraph.HasSubtreeModel`, `SimpleGraph.subtreeCover`,
  `SimpleGraph.IsSubtreeModel.cover`
* `SimpleGraph.IsSubtreeModel.isTreeDecomposition`, `SimpleGraph.IsSubtreeModel.isChordal`,
  `SimpleGraph.IsSubtreeModel.subset_cover_of_mem_uniquePath`,
  `SimpleGraph.IsSubtreeModel.exists_mem_cover_of_walk`,
  `SimpleGraph.IsSubtreeModel.isVertexSep_cover_of_mem_uniquePath`
* `SimpleGraph.IsTree.iInter_verts_nonempty_of_isSubtree`,
  `SimpleGraph.IsTree.biInter_verts_nonempty_of_isSubtree`, `SimpleGraph.cliqueSubtree`,
  `SimpleGraph.IsSubtreeModel.nonempty_verts_cliqueSubtree_of_isClique`,
  `SimpleGraph.IsSubtreeModel.isSubtree_cliqueSubtree`,
  `SimpleGraph.IsSubtreeModel.cover_eq_of_mem_verts_cliqueSubtree`,
  `SimpleGraph.IsSubtreeModel.exists_cover_eq_of_maximal_isClique`,
  `SimpleGraph.IsSubtreeModel.disjoint_verts_cliqueSubtree_of_ne`
* `SimpleGraph.IsTree.existsUnique_closest_pair_of_disjoint`,
  `SimpleGraph.IsTree.connectingStart`, `SimpleGraph.IsTree.connectingEnd`,
  `SimpleGraph.IsTree.connectingPath`, `SimpleGraph.IsTree.isSubtree_sup_sup_connectingPath`,
  `SimpleGraph.IsTree.connectingPath_le_of_connected`,
  `SimpleGraph.IsSubtreeModel.isVertexSep_of_mem_verts_cliqueSubtree_connectingPath`
* `SimpleGraph.exists_isSubtreeModel_pathGraph_three`,
  `SimpleGraph.hasSubtreeModel_pathGraph_three`,
  `SimpleGraph.not_isSubtreeModel_cycleGraph_four`,
  `SimpleGraph.not_hasSubtreeModel_cycleGraph_four`
-/

public section

universe u v

namespace SimpleGraph

/-! ### 1. Subtree Intersection Models and Invariance -/

section SubtreeModels

variable {V : Type u} {W : Type*} {I : Type v} {J : Type*}
  {G : SimpleGraph V} {H : SimpleGraph W} {T : SimpleGraph I} {T' : SimpleGraph J}
  {S : V → T.Subgraph}

/-- `(T, S)` is a *subtree model* (or *subtree intersection model*) of `G` if `T` is a tree,
each `S v` is a subtree of `T`, and distinct vertices `u ≠ v` are adjacent in `G` iff
`(S u).verts ∩ (S v).verts` is nonempty. -/
def IsSubtreeModel (G : SimpleGraph V) (T : SimpleGraph I) (S : V → T.Subgraph) : Prop :=
  T.IsTree ∧ (∀ v : V, (S v).IsSubtree) ∧
    ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((S u).verts ∩ (S v).verts).Nonempty)

/-- Definitional expansion of `SimpleGraph.IsSubtreeModel`. -/
lemma isSubtreeModel_def (G : SimpleGraph V) (T : SimpleGraph I) (S : V → T.Subgraph) :
    G.IsSubtreeModel T S = (T.IsTree ∧ (∀ v : V, (S v).IsSubtree) ∧
      ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((S u).verts ∩ (S v).verts).Nonempty)) := by rfl

/-- Characterization of `SimpleGraph.IsSubtreeModel`. -/
@[simp, grind =]
theorem isSubtreeModel_iff {G : SimpleGraph V} {T : SimpleGraph I} {S : V → T.Subgraph} :
    G.IsSubtreeModel T S ↔ T.IsTree ∧ (∀ v : V, (S v).IsSubtree) ∧
      ∀ ⦃u v : V⦄, u ≠ v → (G.Adj u v ↔ ((S u).verts ∩ (S v).verts).Nonempty) := by rfl

/-- The underlying host graph of a subtree model is a tree. -/
theorem IsSubtreeModel.isTree (h : G.IsSubtreeModel T S) : T.IsTree := h.1

/-- Every vertex of `G` is represented by a subtree in a subtree model. -/
theorem IsSubtreeModel.isSubtree (h : G.IsSubtreeModel T S) (v : V) : (S v).IsSubtree :=
  h.2.1 v

/-- In a subtree model, distinct vertices `u ≠ v` are adjacent iff their subtrees intersect. -/
theorem IsSubtreeModel.adj_iff (h : G.IsSubtreeModel T S) {u v : V} (hne : u ≠ v) :
    G.Adj u v ↔ ((S u).verts ∩ (S v).verts).Nonempty :=
  h.2.2 hne

/-- Adjacent vertices in `G` have intersecting subtrees in any subtree model. -/
theorem IsSubtreeModel.inter_nonempty_of_adj (h : G.IsSubtreeModel T S) {u v : V}
    (hadj : G.Adj u v) : ((S u).verts ∩ (S v).verts).Nonempty :=
  (h.adj_iff hadj.ne).mp hadj

private lemma isSubtree_comap_iso {A B : Type*} {G₁ : SimpleGraph A} {G₂ : SimpleGraph B}
    {K : G₂.Subgraph} (hK : K.IsSubtree) (e : G₁ ≃g G₂) :
    (K.comap e.toHom).IsSubtree := by
  let φ : (K.comap e.toHom).coe ≃g K.coe :=
    { toFun := fun x ↦ ⟨e x.1, x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, by simp [e.apply_symm_apply, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := fun {x y} ↦ by
        change K.Adj (e x.1) (e y.1) ↔ G₁.Adj x.1 y.1 ∧ K.Adj (e x.1) (e y.1)
        exact ⟨fun hAdj ↦ ⟨e.map_adj_iff.mp (K.adj_sub hAdj), hAdj⟩, fun hAdj ↦ hAdj.2⟩ }
  exact φ.isTree_iff.mpr hK.isTree

/-- Pulling back a subtree model along a tree isomorphism `e : T' ≃g T` preserves
`IsSubtreeModel`. -/
theorem IsSubtreeModel.comap_treeIso (h : G.IsSubtreeModel T S) (e : T' ≃g T) :
    G.IsSubtreeModel T' (fun v ↦ (S v).comap e.toHom) := by
  refine ⟨e.isTree_iff.mpr h.isTree, fun v ↦ isSubtree_comap_iso (h.isSubtree v) e, ?_⟩
  intro u v hne
  rw [h.adj_iff hne]
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    exact ⟨e.symm x, by simp [e.apply_symm_apply, hx₁], by simp [e.apply_symm_apply, hx₂]⟩
  · rintro ⟨y, hy₁, hy₂⟩
    exact ⟨e y, hy₁, hy₂⟩

/-- Transporting a subtree model along a graph isomorphism `e : G ≃g H` yields a subtree model of
`H`. -/
theorem IsSubtreeModel.map_iso (h : G.IsSubtreeModel T S) (e : G ≃g H) :
    H.IsSubtreeModel T (fun w ↦ S (e.symm w)) := by
  refine ⟨h.isTree, fun w ↦ h.isSubtree (e.symm w), fun u v hne ↦ ?_⟩
  rw [← e.symm.map_adj_iff]
  exact h.adj_iff (e.symm.injective.ne hne)

/-- Restricting a subtree model of `G` to a subset `S₀ : Set V` yields a subtree model of
`G.induce S₀`. -/
theorem IsSubtreeModel.induce (h : G.IsSubtreeModel T S) (S₀ : Set V) :
    (G.induce S₀).IsSubtreeModel T (fun v : S₀ ↦ S v.1) := by
  refine ⟨h.isTree, fun v ↦ h.isSubtree v.1, fun u v hne ↦ ?_⟩
  exact h.adj_iff (Subtype.coe_ne_coe.mpr hne)

/-- A simple graph `G : SimpleGraph V` (`V : Type u`) *has a subtree model* if it admits a
subtree intersection model on some tree `T : SimpleGraph I` with `I : Type u`. -/
def HasSubtreeModel {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (I : Type u) (T : SimpleGraph I) (S : V → T.Subgraph), G.IsSubtreeModel T S

/-- Definitional expansion of `SimpleGraph.HasSubtreeModel`. -/
lemma hasSubtreeModel_def {V : Type u} (G : SimpleGraph V) :
    G.HasSubtreeModel =
      ∃ (I : Type u) (T : SimpleGraph I) (S : V → T.Subgraph), G.IsSubtreeModel T S := by rfl

/-- Characterization of `SimpleGraph.HasSubtreeModel`. -/
@[simp, grind =]
theorem hasSubtreeModel_iff {V : Type u} {G : SimpleGraph V} :
    G.HasSubtreeModel ↔
      ∃ (I : Type u) (T : SimpleGraph I) (S : V → T.Subgraph), G.IsSubtreeModel T S := by rfl

private lemma exists_small_subtreeModel {V : Type u} {I : Type v} {G : SimpleGraph V}
    {T : SimpleGraph I} {S : V → T.Subgraph} (h : G.IsSubtreeModel T S) :
    ∃ (J : Type u) (T' : SimpleGraph J) (S' : V → T'.Subgraph), G.IsSubtreeModel T' S' := by
  classical
  by_cases hV : Nonempty V
  · let τ : V → I := fun v ↦ Classical.choose (h.isSubtree v).nonempty_verts
    have hτ : ∀ v : V, τ v ∈ (S v).verts :=
      fun v ↦ Classical.choose_spec (h.isSubtree v).nonempty_verts
    let E : Type u := {p : V × V // p.1 ≠ p.2 ∧ G.Adj p.1 p.2}
    let η : E → I := fun e ↦ Classical.choose (h.inter_nonempty_of_adj e.2.2)
    have hη₁ : ∀ e : E, η e ∈ (S e.1.1).verts :=
      fun e ↦ (Classical.choose_spec (h.inter_nonempty_of_adj e.2.2)).1
    have hη₂ : ∀ e : E, η e ∈ (S e.1.2).verts :=
      fun e ↦ (Classical.choose_spec (h.inter_nonempty_of_adj e.2.2)).2
    let idxType : Type u := V ⊕ E
    let idxMap : idxType → I := Sum.elim τ η
    let A : Set I := Set.range idxMap
    obtain ⟨v₀⟩ := hV
    let a₀ : I := τ v₀
    have ha₀A : a₀ ∈ A := ⟨Sum.inl v₀, rfl⟩
    let Hsub : T.Subgraph := T.subtreeHull A
    have hH : Hsub.IsSubtree := h.isTree.isSubtree_subtreeHull ⟨a₀, ha₀A⟩
    have hA_sub : A ⊆ Hsub.verts := T.subset_verts_subtreeHull A
    have ha₀H : a₀ ∈ Hsub.verts := hA_sub ha₀A
    let coverFun : idxType × ℕ → Hsub.verts := fun sn ↦
      let w := (h.isTree.uniquePath a₀ (idxMap sn.1)).getVert sn.2
      if hw : w ∈ Hsub.verts then ⟨w, hw⟩ else ⟨a₀, ha₀H⟩
    have hsurj : Function.Surjective coverFun := by
      rintro ⟨x, hx⟩
      by_cases hA_nt : A.Nontrivial
      · have hx' : x ∈ (T.subtreeHull A).verts := hx
        rw [h.isTree.verts_subtreeHull_eq_biUnion_diff hA_nt ha₀A] at hx'
        simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff] at hx'
        obtain ⟨b, ⟨⟨s, rfl⟩, _⟩, hxb⟩ := hx'
        rw [h.isTree.mem_verts_pathSubgraph_iff, Walk.mem_support_iff_exists_getVert] at hxb
        obtain ⟨n, hgeq, _⟩ := hxb
        exact ⟨(s, n), by simp [coverFun, hgeq, hx]⟩
      · have hA_eq : A = {a₀} := Set.eq_singleton_iff_unique_mem.mpr
          ⟨ha₀A, fun _ hy ↦ (Set.not_nontrivial_iff.mp hA_nt) hy ha₀A⟩
        have hx_eq : x = a₀ := by
          have hx' : x ∈ (T.subtreeHull A).verts := hx
          rwa [hA_eq, verts_subtreeHull_singleton, Set.mem_singleton_iff] at hx'
        subst hx_eq
        have hw0 : (h.isTree.uniquePath a₀ (idxMap (Sum.inl v₀))).getVert 0 = a₀ := by simp
        exact ⟨(Sum.inl v₀, 0), by simp [coverFun, hw0, hx]⟩
    have : Small.{u} Hsub.verts := small_of_surjective hsurj
    let J : Type u := Shrink.{u} Hsub.verts
    let eJ : J ≃ Hsub.verts := (equivShrink Hsub.verts).symm
    let T' : SimpleGraph J := Hsub.coe.comap eJ
    let iso : T' ≃g Hsub.coe := { toEquiv := eJ, map_rel_iff' := Iff.rfl }
    let SvH : V → Hsub.coe.Subgraph := fun v ↦ (S v ⊓ Hsub).comap Hsub.hom
    have hSvH_sub (v : V) : (SvH v).IsSubtree := by
      have hinf_sub : (S v ⊓ Hsub).IsSubtree := by
        rw [← sInf_pair]
        refine Subgraph.isSubtree_sInf_of_forall_subset h.isTree.isAcyclic
          ⟨S v, by simp⟩ ?_ ⟨τ v, Set.mem_singleton _⟩ ?_
        · rintro K (rfl | rfl)
          · exact h.isSubtree v
          · exact hH
        · rintro K (rfl | rfl) _ hmem
          · rw [Set.mem_singleton_iff.mp hmem]; exact hτ v
          · rw [Set.mem_singleton_iff.mp hmem]; exact hA_sub ⟨Sum.inl v, rfl⟩
      let φ : (SvH v).coe ≃g (S v ⊓ Hsub).coe :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun y ↦ ⟨⟨y.1, y.2.2⟩, y.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {x y} ↦ by
            change (S v ⊓ Hsub).Adj x.1.1 y.1.1 ↔
              Hsub.coe.Adj x.1 y.1 ∧ (S v ⊓ Hsub).Adj x.1.1 y.1.1
            exact ⟨fun hAdj ↦ ⟨hAdj.2, hAdj⟩, fun hAdj ↦ hAdj.2⟩ }
      exact φ.isTree_iff.mpr hinf_sub.isTree
    let S' : V → T'.Subgraph := fun v ↦ (SvH v).comap iso.toHom
    refine ⟨J, T', S', iso.isTree_iff.mpr hH.isTree,
      fun v ↦ isSubtree_comap_iso (hSvH_sub v) iso, fun u v hne ↦ ?_⟩
    constructor
    · intro hadj
      let e : E := ⟨(u, v), hne, hadj⟩
      let z : Hsub.verts := ⟨η e, hA_sub ⟨Sum.inr e, rfl⟩⟩
      refine ⟨eJ.symm z, ?_, ?_⟩
      · change (eJ (eJ.symm z)).1 ∈ (S u).verts ∧ (eJ (eJ.symm z)).1 ∈ Hsub.verts
        rw [eJ.apply_symm_apply]
        exact ⟨hη₁ e, z.2⟩
      · change (eJ (eJ.symm z)).1 ∈ (S v).verts ∧ (eJ (eJ.symm z)).1 ∈ Hsub.verts
        rw [eJ.apply_symm_apply]
        exact ⟨hη₂ e, z.2⟩
    · rintro ⟨j, hj₁, hj₂⟩
      exact (h.adj_iff hne).mpr ⟨(eJ j).1, hj₁.1, hj₂.1⟩
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨PUnit.{u + 1}, ⊥, isEmptyElim, IsTree.of_subsingleton,
      isEmptyElim, fun {u} ↦ isEmptyElim u⟩

/-- Any subtree model of `G : SimpleGraph V` (`V : Type u`), even over a higher index universe
`I : Type v`, witnesses `G.HasSubtreeModel`. -/
theorem IsSubtreeModel.hasSubtreeModel {V : Type u} {I : Type v} {G : SimpleGraph V}
    {T : SimpleGraph I} {S : V → T.Subgraph} (h : G.IsSubtreeModel T S) : G.HasSubtreeModel :=
  exists_small_subtreeModel h

/-- Graph isomorphisms preserve `SimpleGraph.HasSubtreeModel`, even across vertex universes. -/
theorem Iso.hasSubtreeModel_iff {V : Type u} {W : Type v} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.HasSubtreeModel ↔ H.HasSubtreeModel :=
  ⟨fun ⟨_, _, _, h⟩ ↦ (h.map_iso e).hasSubtreeModel,
    fun ⟨_, _, _, h⟩ ↦ (h.map_iso e.symm).hasSubtreeModel⟩

end SubtreeModels

/-! ### 2. Clique-Cover Tree Decomposition, Chordality, and Path Interception -/

section CoverAndPathInterception

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {S : V → T.Subgraph}

/-- The *subtree cover* (or clique bag) at a host tree vertex `x : I`, consisting of all vertices
`v : V` whose assigned subtree `S v` contains `x`. -/
def subtreeCover (S : V → T.Subgraph) (x : I) : Set V :=
  {v : V | x ∈ (S v).verts}

/-- Definitional expansion of `SimpleGraph.subtreeCover`. -/
lemma subtreeCover_def (S : V → T.Subgraph) :
    subtreeCover S = fun x ↦ {v : V | x ∈ (S v).verts} := by rfl

/-- Membership characterization for `SimpleGraph.subtreeCover`. -/
@[simp, grind =]
theorem mem_subtreeCover_iff {S : V → T.Subgraph} {x : I} {v : V} :
    v ∈ subtreeCover S x ↔ x ∈ (S v).verts := by rfl

/-- The clique bag `h.cover x` associated to a subtree model `h : G.IsSubtreeModel T S` at
`x : I`. -/
def IsSubtreeModel.cover (_h : G.IsSubtreeModel T S) (x : I) : Set V :=
  subtreeCover S x

/-- Definitional expansion of `SimpleGraph.IsSubtreeModel.cover`. -/
lemma IsSubtreeModel.cover_def (h : G.IsSubtreeModel T S) : h.cover = subtreeCover S := by rfl

/-- Membership characterization for `SimpleGraph.IsSubtreeModel.cover`. -/
@[simp, grind =]
theorem IsSubtreeModel.mem_cover_iff (h : G.IsSubtreeModel T S) {x : I} {v : V} :
    v ∈ h.cover x ↔ x ∈ (S v).verts := by rfl

/-- Every bag `h.cover x` of a subtree model is a clique in `G`. -/
theorem IsSubtreeModel.isClique_cover (h : G.IsSubtreeModel T S) (x : I) :
    G.IsClique (h.cover x) := fun _ hu _ hv hne ↦
  (h.adj_iff hne).mpr ⟨x, hu, hv⟩

private lemma isSubtree_preconnected_induce {H : T.Subgraph} (hH : H.IsSubtree) :
    (T.induce H.verts).Preconnected := by
  intro a b
  obtain ⟨p⟩ := hH.connected a b
  let ι : H.coe →g T.induce H.verts :=
    { toFun := id, map_rel' := fun hadj ↦ H.adj_sub hadj }
  exact ⟨p.map ι⟩

/-- The bags `h.cover` over the host tree `T` form a tree decomposition of `G`. -/
theorem IsSubtreeModel.isTreeDecomposition (h : G.IsSubtreeModel T S) :
    G.IsTreeDecomposition T h.cover := by
  refine ⟨h.isTree, ?_, ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, IsSubtreeModel.mem_cover_iff, Set.mem_univ, iff_true]
    exact (h.isSubtree v).nonempty_verts
  · intro u v hadj
    exact h.inter_nonempty_of_adj hadj
  · intro v
    exact isSubtree_preconnected_induce (h.isSubtree v)

/-- Every graph admitting a subtree intersection model is chordal. -/
theorem IsSubtreeModel.isChordal (h : G.IsSubtreeModel T S) : G.IsChordal :=
  h.isTreeDecomposition.isChordal_of_forall_isClique h.isClique_cover

/-- Running-intersection path inclusion: if `x` lies on the unique path between `a` and `b` in
`T`, then `h.cover a ∩ h.cover b ⊆ h.cover x`. -/
theorem IsSubtreeModel.subset_cover_of_mem_uniquePath (h : G.IsSubtreeModel T S) {a b x : I}
    (hx : x ∈ (h.isTree.uniquePath a b).support) :
    h.cover a ∩ h.cover b ⊆ h.cover x := fun _ ⟨ha, hb⟩ ↦
  h.isTreeDecomposition.mem_bag_of_mem_uniquePath ha hb hx

/-- **Path Interception Lemma**: if `x` lies on the unique path between `a` and `b` in `T`, then
every walk in `G` from `u ∈ h.cover a` to `v ∈ h.cover b` meets `h.cover x`. -/
theorem IsSubtreeModel.exists_mem_cover_of_walk (h : G.IsSubtreeModel T S) {a b x : I}
    (hx : x ∈ (h.isTree.uniquePath a b).support) {u v : V} (hu : u ∈ h.cover a)
    (hv : v ∈ h.cover b) (p : G.Walk u v) :
    ∃ w ∈ p.support, w ∈ h.cover x :=
  h.isTreeDecomposition.exists_mem_bag_of_walk_of_mem_path hx hu hv p

/-- If `x` lies on the unique path between `a` and `b` in `T`, and `u ∈ h.cover a \ h.cover x`,
`v ∈ h.cover b \ h.cover x`, then `h.cover x` is a `u`–`v` vertex separator in `G`. -/
theorem IsSubtreeModel.isVertexSep_cover_of_mem_uniquePath (h : G.IsSubtreeModel T S) {a b x : I}
    (hx : x ∈ (h.isTree.uniquePath a b).support) {u v : V} (hu : u ∈ h.cover a)
    (hux : u ∉ h.cover x) (hv : v ∈ h.cover b) (hvx : v ∉ h.cover x) :
    G.IsVertexSep u v (h.cover x) :=
  ⟨hux, hvx, fun p ↦ h.exists_mem_cover_of_walk hx hu hv p⟩

end CoverAndPathInterception

/-! ### 3. Helly Property for Subtrees and Clique Subtrees -/

section HellyAndCliqueSubtrees

variable {V I A α : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {S : V → T.Subgraph}

/-- **Helly's Theorem for Subtrees (`[Finite A]` form)**: any finite pairwise-intersecting family
of subtrees of a tree `T` has nonempty common vertex intersection. -/
theorem IsTree.iInter_verts_nonempty_of_isSubtree [Finite A] (hT : T.IsTree)
    {F : A → T.Subgraph} (hsub : ∀ a : A, (F a).IsSubtree)
    (hinter : ∀ a b : A, ((F a).verts ∩ (F b).verts).Nonempty) :
    (⋂ a : A, (F a).verts).Nonempty :=
  hT.iInter_nonempty_of_preconnected (fun a ↦ isSubtree_preconnected_induce (hsub a)) hinter

/-- **Helly's Theorem for Subtrees (indexed-set form)**: any finite subset `C` indexing
pairwise-intersecting subtrees of a tree `T` has nonempty common vertex intersection. -/
theorem IsTree.biInter_verts_nonempty_of_isSubtree (hT : T.IsTree) {C : Set α} (hC : C.Finite)
    {F : α → T.Subgraph} (hsub : ∀ a ∈ C, (F a).IsSubtree)
    (hinter : ∀ a ∈ C, ∀ b ∈ C, ((F a).verts ∩ (F b).verts).Nonempty) :
    (⋂ a ∈ C, (F a).verts).Nonempty := by
  have : Finite C := hC.to_subtype
  obtain ⟨x, hx⟩ := hT.iInter_verts_nonempty_of_isSubtree (F := fun a : C ↦ F a.1)
    (fun a ↦ hsub a.1 a.2) (fun a b ↦ hinter a.1 a.2 b.1 b.2)
  refine ⟨x, Set.mem_iInter₂.mpr fun a ha ↦ ?_⟩
  exact Set.mem_iInter.mp hx ⟨a, ha⟩

/-- The *clique subtree* associated to a vertex subset `C : Set V` under `S : V → T.Subgraph`,
defined as the subgraph infimum `⨅ v ∈ C, S v`. -/
def cliqueSubtree (S : V → T.Subgraph) (C : Set V) : T.Subgraph :=
  ⨅ v ∈ C, S v

/-- Definitional expansion of `SimpleGraph.cliqueSubtree`. -/
lemma cliqueSubtree_def (S : V → T.Subgraph) (C : Set V) :
    cliqueSubtree S C = ⨅ v ∈ C, S v := by rfl

/-- A host tree vertex `x` lies in `cliqueSubtree S C` iff it belongs to `S v` for every
`v ∈ C`. -/
@[simp, grind =]
theorem mem_verts_cliqueSubtree_iff {S : V → T.Subgraph} {C : Set V} {x : I} :
    x ∈ (cliqueSubtree S C).verts ↔ ∀ v ∈ C, x ∈ (S v).verts := by
  simp [cliqueSubtree_def, Subgraph.verts_iInf]

/-- The clique subtree of `C` associated to a subtree model `h : G.IsSubtreeModel T S`. -/
def IsSubtreeModel.cliqueSubtree (_h : G.IsSubtreeModel T S) (C : Set V) : T.Subgraph :=
  SimpleGraph.cliqueSubtree S C

/-- Definitional expansion of `SimpleGraph.IsSubtreeModel.cliqueSubtree`. -/
lemma IsSubtreeModel.cliqueSubtree_def (h : G.IsSubtreeModel T S) (C : Set V) :
    h.cliqueSubtree C = SimpleGraph.cliqueSubtree S C := by rfl

/-- Membership characterization for `SimpleGraph.IsSubtreeModel.cliqueSubtree`. -/
@[simp, grind =]
theorem IsSubtreeModel.mem_verts_cliqueSubtree_iff (h : G.IsSubtreeModel T S) {C : Set V}
    {x : I} : x ∈ (h.cliqueSubtree C).verts ↔ ∀ v ∈ C, x ∈ (S v).verts := by
  rw [h.cliqueSubtree_def, SimpleGraph.mem_verts_cliqueSubtree_iff]

/-- Every vertex `x ∈ (cliqueSubtree S C).verts` has `C ⊆ subtreeCover S x`. -/
theorem subset_cover_of_mem_verts_cliqueSubtree {S : V → T.Subgraph} {C : Set V} {x : I}
    (hx : x ∈ (cliqueSubtree S C).verts) : C ⊆ subtreeCover S x :=
  mem_verts_cliqueSubtree_iff.mp hx

/-- Every vertex `x ∈ (cliqueSubtree S C).verts` satisfies `C ⊆ h.cover x`. -/
theorem IsSubtreeModel.subset_cover_of_mem_verts_cliqueSubtree (h : G.IsSubtreeModel T S)
    {C : Set V} {x : I} (hx : x ∈ (SimpleGraph.cliqueSubtree S C).verts) : C ⊆ h.cover x :=
  SimpleGraph.subset_cover_of_mem_verts_cliqueSubtree hx

/-- For every finite clique `C` of `G`, `(cliqueSubtree S C).verts` is nonempty. -/
theorem IsSubtreeModel.nonempty_verts_cliqueSubtree_of_isClique (h : G.IsSubtreeModel T S)
    {C : Set V} (hCfin : C.Finite) (hC : G.IsClique C) :
    (SimpleGraph.cliqueSubtree S C).verts.Nonempty := by
  have hinter : ∀ u ∈ C, ∀ v ∈ C, ((S u).verts ∩ (S v).verts).Nonempty := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      obtain ⟨x, hx⟩ := (h.isSubtree u).nonempty_verts
      exact ⟨x, hx, hx⟩
    · exact h.inter_nonempty_of_adj (hC hu hv huv)
  obtain ⟨x, hx⟩ := h.isTree.biInter_verts_nonempty_of_isSubtree hCfin
    (fun v _ ↦ h.isSubtree v) hinter
  exact ⟨x, SimpleGraph.mem_verts_cliqueSubtree_iff.mpr (Set.mem_iInter₂.mp hx)⟩

/-- For every nonempty finite clique `C` of `G`, `cliqueSubtree S C` is a subtree of `T`. -/
theorem IsSubtreeModel.isSubtree_cliqueSubtree (h : G.IsSubtreeModel T S) {C : Set V}
    (hCne : C.Nonempty) (hCfin : C.Finite) (hC : G.IsClique C) :
    (SimpleGraph.cliqueSubtree S C).IsSubtree := by
  have hne := h.nonempty_verts_cliqueSubtree_of_isClique hCfin hC
  have heq : SimpleGraph.cliqueSubtree S C = sInf (S '' C) := by
    rw [SimpleGraph.cliqueSubtree_def, sInf_image]
  rw [heq]
  refine Subgraph.isSubtree_sInf_of_forall_subset h.isTree.isAcyclic (hCne.image S) ?_ hne ?_
  · rintro _ ⟨v, _, rfl⟩
    exact h.isSubtree v
  · rintro _ ⟨v, hv, rfl⟩ x hx
    exact SimpleGraph.mem_verts_cliqueSubtree_iff.mp hx v hv

/-- Any vertex `x` lying in `cliqueSubtree S C` for an inclusion-maximal clique `C` has bag
`h.cover x = C`. -/
theorem IsSubtreeModel.cover_eq_of_mem_verts_cliqueSubtree (h : G.IsSubtreeModel T S) {C : Set V}
    (hC : Maximal G.IsClique C) {x : I} (hx : x ∈ (SimpleGraph.cliqueSubtree S C).verts) :
    h.cover x = C :=
  let hsub := h.subset_cover_of_mem_verts_cliqueSubtree hx
  Set.Subset.antisymm (hC.le_of_ge (h.isClique_cover x) hsub) hsub

/-- Every finite inclusion-maximal clique `C` of `G` appears as a bag `h.cover x` in any subtree
model. -/
theorem IsSubtreeModel.exists_cover_eq_of_maximal_isClique (h : G.IsSubtreeModel T S) {C : Set V}
    (hCfin : C.Finite) (hC : Maximal G.IsClique C) :
    ∃ x : I, h.cover x = C :=
  let ⟨x, hx⟩ := h.nonempty_verts_cliqueSubtree_of_isClique hCfin hC.prop
  ⟨x, h.cover_eq_of_mem_verts_cliqueSubtree hC hx⟩

/-- Distinct inclusion-maximal cliques of `G` have vertex-disjoint clique subtrees in `T`. -/
theorem IsSubtreeModel.disjoint_verts_cliqueSubtree_of_ne (h : G.IsSubtreeModel T S)
    {C₁ C₂ : Set V} (hC₁ : Maximal G.IsClique C₁) (hC₂ : Maximal G.IsClique C₂) (hne : C₁ ≠ C₂) :
    Disjoint (SimpleGraph.cliqueSubtree S C₁).verts (SimpleGraph.cliqueSubtree S C₂).verts :=
  Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    hne ((h.cover_eq_of_mem_verts_cliqueSubtree hC₁ hx₁).symm.trans
      (h.cover_eq_of_mem_verts_cliqueSubtree hC₂ hx₂))

/-- Any maximal clique distinct from another subset is nonempty. -/
theorem nonempty_of_maximal_isClique_of_ne {C₁ C₂ : Set V} (hC₁ : Maximal G.IsClique C₁)
    (hne : C₁ ≠ C₂) : C₁.Nonempty := by
  by_contra hEmpty
  rw [Set.not_nonempty_iff_eq_empty] at hEmpty
  have hC₂ne : C₂.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ hne (hEmpty.trans h.symm)
  obtain ⟨v, _⟩ := hC₂ne
  have hv_mem := hC₁.le_of_ge (isClique_singleton v)
    (hEmpty.symm ▸ Set.empty_subset {v}) (Set.mem_singleton v)
  rw [hEmpty] at hv_mem
  exact hv_mem

end HellyAndCliqueSubtrees

/-! ### 4. Connecting Paths Between Disjoint Subtrees and Clique Separators -/

section ConnectingPath

variable {V I : Type*} {G : SimpleGraph V} {T : SimpleGraph I} {S : V → T.Subgraph}

private lemma mem_uniquePath_left_of_dist_le (hT : T.IsTree) {S₁ : T.Subgraph}
    (h₁ : S₁.IsSubtree) {a b : I} (ha : a ∈ S₁.verts)
    (hmin : ∀ u ∈ S₁.verts, T.dist a b ≤ T.dist u b) {u : I} (hu : u ∈ S₁.verts) :
    a ∈ (hT.uniquePath u b).support := by
  let m : I := hT.median u a b
  have hm_ua : m ∈ (hT.pathSubgraph u a).verts :=
    (hT.mem_verts_pathSubgraph_iff).mpr (hT.median_mem_uniquePath_left u a b)
  have hm_S₁ : m ∈ S₁.verts := (hT.pathSubgraph_le_of_isSubtree h₁ hu ha).1 hm_ua
  have hadd : T.dist a m + T.dist m b = T.dist a b :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.median_mem_uniquePath_mid u a b)
  have hle : T.dist a b ≤ T.dist m b := hmin m hm_S₁
  have hzero : T.dist a m = 0 := by omega
  have ham : a = m := hT.connected.dist_eq_zero_iff.mp hzero
  rw [ham]
  exact hT.median_mem_uniquePath_right u a b

private lemma mem_uniquePath_right_of_dist_le (hT : T.IsTree) {S₂ : T.Subgraph}
    (h₂ : S₂.IsSubtree) {a b : I} (hb : b ∈ S₂.verts)
    (hmin : ∀ v ∈ S₂.verts, T.dist a b ≤ T.dist a v) {v : I} (hv : v ∈ S₂.verts) :
    b ∈ (hT.uniquePath a v).support := by
  let m : I := hT.median a b v
  have hm_bv : m ∈ (hT.pathSubgraph b v).verts :=
    (hT.mem_verts_pathSubgraph_iff).mpr (hT.median_mem_uniquePath_mid a b v)
  have hm_S₂ : m ∈ S₂.verts := (hT.pathSubgraph_le_of_isSubtree h₂ hb hv).1 hm_bv
  have hadd : T.dist a m + T.dist m b = T.dist a b :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support (hT.median_mem_uniquePath_left a b v)
  have hle : T.dist a b ≤ T.dist a m := hmin m hm_S₂
  have hzero : T.dist m b = 0 := by omega
  have hmb : m = b := hT.connected.dist_eq_zero_iff.mp hzero
  rw [← hmb]
  exact hT.median_mem_uniquePath_right a b v

/-- Equivalence between the distance-minimizing characterization and the all-paths
characterization of the closest pair `(a, b) ∈ S₁.verts × S₂.verts` between two disjoint
subtrees `S₁, S₂`. -/
theorem IsTree.closest_pair_iff_forall_mem_uniquePath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    {a b : I} (ha : a ∈ S₁.verts) (hb : b ∈ S₂.verts) :
    (∀ ⦃u v : I⦄, u ∈ S₁.verts → v ∈ S₂.verts → T.dist a b ≤ T.dist u v) ↔
      (∀ ⦃u v : I⦄, u ∈ S₁.verts → v ∈ S₂.verts →
        a ∈ (hT.uniquePath u v).support ∧ b ∈ (hT.uniquePath u v).support) := by
  constructor
  · intro hmin u v hu hv
    have ha_ub : a ∈ (hT.uniquePath u b).support :=
      mem_uniquePath_left_of_dist_le hT h₁ ha (fun u' hu' ↦ hmin hu' hb) hu
    have hb_av : b ∈ (hT.uniquePath a v).support :=
      mem_uniquePath_right_of_dist_le hT h₂ hb (fun v' hv' ↦ hmin ha hv') hv
    refine ⟨?_, ?_⟩
    · let m : I := hT.median u a v
      have hm_S₁ : m ∈ S₁.verts := (hT.pathSubgraph_le_of_isSubtree h₁ hu ha).1
        ((hT.mem_verts_pathSubgraph_iff).mpr (hT.median_mem_uniquePath_left u a v))
      have hm_av : m ∈ (hT.uniquePath a v).support := hT.median_mem_uniquePath_mid u a v
      rw [← hT.uniquePath_append_of_mem_support hb_av, Walk.mem_support_append_iff] at hm_av
      have hm_ab : m ∈ (hT.uniquePath a b).support := hm_av.elim id fun hm_bv ↦ by
        have hm_S₂ : m ∈ S₂.verts := (hT.pathSubgraph_le_of_isSubtree h₂ hb hv).1
          ((hT.mem_verts_pathSubgraph_iff).mpr hm_bv)
        exact (Set.disjoint_left.mp hdisj hm_S₁ hm_S₂).elim
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_ab
      have hle : T.dist a b ≤ T.dist m b := hmin hm_S₁ hb
      have ham : a = m := hT.connected.dist_eq_zero_iff.mp (by omega)
      rw [ham]
      exact hT.median_mem_uniquePath_right u a v
    · let m : I := hT.median u b v
      have hm_S₂ : m ∈ S₂.verts := (hT.pathSubgraph_le_of_isSubtree h₂ hb hv).1
        ((hT.mem_verts_pathSubgraph_iff).mpr (hT.median_mem_uniquePath_mid u b v))
      have hm_ub : m ∈ (hT.uniquePath u b).support := hT.median_mem_uniquePath_left u b v
      rw [← hT.uniquePath_append_of_mem_support ha_ub, Walk.mem_support_append_iff] at hm_ub
      have hm_ab : m ∈ (hT.uniquePath a b).support := hm_ub.elim (fun hm_ua ↦ by
        have hm_S₁ : m ∈ S₁.verts := (hT.pathSubgraph_le_of_isSubtree h₁ hu ha).1
          ((hT.mem_verts_pathSubgraph_iff).mpr hm_ua)
        exact (Set.disjoint_left.mp hdisj hm_S₁ hm_S₂).elim) id
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hm_ab
      have hle : T.dist a b ≤ T.dist a m := hmin ha hm_S₂
      have hmb : m = b := hT.connected.dist_eq_zero_iff.mp (by omega)
      rw [← hmb]
      exact hT.median_mem_uniquePath_right u b v
  · intro hpath u v hu hv
    obtain ⟨ha_uv, hb_uv⟩ := hpath hu hv
    have hadd₁ : T.dist u a + T.dist a v = T.dist u v :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support ha_uv
    rw [← hT.uniquePath_append_of_mem_support ha_uv, Walk.mem_support_append_iff] at hb_uv
    have hb_av : b ∈ (hT.uniquePath a v).support := hb_uv.elim (fun hb_ua ↦ by
      have hb_S₁ : b ∈ S₁.verts := (hT.pathSubgraph_le_of_isSubtree h₁ hu ha).1
        ((hT.mem_verts_pathSubgraph_iff).mpr hb_ua)
      exact (Set.disjoint_left.mp hdisj hb_S₁ hb).elim) id
    have hadd₂ : T.dist a b + T.dist b v = T.dist a v :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hb_av
    omega

/-- **Unique Closest-Pair Theorem for Disjoint Subtrees**: any two vertex-disjoint subtrees
`S₁, S₂` of a tree `T` admit a unique pair `(a, b) ∈ S₁.verts × S₂.verts` minimizing `T.dist a b`
(equivalently, lying on every unique `T`-path from `S₁.verts` to `S₂.verts`). -/
theorem IsTree.existsUnique_closest_pair_of_disjoint (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    ∃! p : I × I, p.1 ∈ S₁.verts ∧ p.2 ∈ S₂.verts ∧
      ∀ ⦃u v : I⦄, u ∈ S₁.verts → v ∈ S₂.verts → T.dist p.1 p.2 ≤ T.dist u v := by
  classical
  obtain ⟨u₀, hu₀⟩ := h₁.nonempty_verts
  obtain ⟨v₀, hv₀⟩ := h₂.nonempty_verts
  have hex : ∃ d : ℕ, ∃ u ∈ S₁.verts, ∃ v ∈ S₂.verts, T.dist u v = d :=
    ⟨T.dist u₀ v₀, u₀, hu₀, v₀, hv₀, rfl⟩
  let d : ℕ := Nat.find hex
  obtain ⟨a, ha, b, hb, hab⟩ := Nat.find_spec hex
  have hmin : ∀ ⦃u v : I⦄, u ∈ S₁.verts → v ∈ S₂.verts → T.dist a b ≤ T.dist u v :=
    fun u v hu hv ↦ hab.symm ▸ Nat.find_min' hex ⟨u, hu, v, hv, rfl⟩
  have hpath := (hT.closest_pair_iff_forall_mem_uniquePath h₁ h₂ hdisj ha hb).mp hmin
  refine ⟨(a, b), ⟨ha, hb, hmin⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hmin'⟩
  obtain ⟨ha_mem, hb_mem⟩ := hpath ha' hb'
  have hadd₁ : T.dist a' a + T.dist a b' = T.dist a' b' :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support ha_mem
  have hb_ab' : b ∈ (hT.uniquePath a b').support :=
    mem_uniquePath_right_of_dist_le hT h₂ hb (fun v' hv' ↦ hmin ha hv') hb'
  have hadd₂ : T.dist a b + T.dist b b' = T.dist a b' :=
    hT.dist_add_dist_eq_of_mem_uniquePath_support hb_ab'
  have hle : T.dist a' b' ≤ T.dist a b := hmin' ha hb
  have ha_eq : a' = a := hT.connected.dist_eq_zero_iff.mp (by omega)
  have hb_eq : b' = b := (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
  exact Prod.ext ha_eq hb_eq

/-- The unique endpoint in `S₁.verts` of the connecting path from `S₁` to `S₂`. -/
noncomputable def IsTree.connectingStart (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) : I :=
  (Classical.choose (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).1

/-- Definitional expansion of `SimpleGraph.IsTree.connectingStart`. -/
lemma IsTree.connectingStart_def (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingStart h₁ h₂ hdisj =
      (Classical.choose (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).1 := by rfl

/-- The unique endpoint in `S₂.verts` of the connecting path from `S₁` to `S₂`. -/
noncomputable def IsTree.connectingEnd (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) : I :=
  (Classical.choose (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).2

/-- Definitional expansion of `SimpleGraph.IsTree.connectingEnd`. -/
lemma IsTree.connectingEnd_def (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingEnd h₁ h₂ hdisj =
      (Classical.choose (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).2 := by rfl

/-- The unique minimal *connecting path* between two vertex-disjoint subtrees `S₁` and `S₂` in a
tree `T`. -/
noncomputable def IsTree.connectingPath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    T.Subgraph :=
  hT.pathSubgraph (hT.connectingStart h₁ h₂ hdisj) (hT.connectingEnd h₁ h₂ hdisj)

/-- Definitional expansion of `SimpleGraph.IsTree.connectingPath`. -/
lemma IsTree.connectingPath_def (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingPath h₁ h₂ hdisj =
      hT.pathSubgraph (hT.connectingStart h₁ h₂ hdisj)
        (hT.connectingEnd h₁ h₂ hdisj) := by rfl

/-- The connecting start vertex belongs to `S₁.verts`. -/
theorem IsTree.connectingStart_mem (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingStart h₁ h₂ hdisj ∈ S₁.verts :=
  (Classical.choose_spec (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).1.1

/-- The connecting end vertex belongs to `S₂.verts`. -/
theorem IsTree.connectingEnd_mem (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingEnd h₁ h₂ hdisj ∈ S₂.verts :=
  (Classical.choose_spec (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).1.2.1

/-- The connecting start and end vertices of disjoint subtrees are distinct. -/
theorem IsTree.connectingStart_ne_connectingEnd (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    hT.connectingStart h₁ h₂ hdisj ≠ hT.connectingEnd h₁ h₂ hdisj := fun heq ↦
  Set.disjoint_left.mp hdisj (hT.connectingStart_mem h₁ h₂ hdisj)
    (heq ▸ hT.connectingEnd_mem h₁ h₂ hdisj)

/-- The connecting start and end vertices minimize distance among all pairs in
`S₁.verts × S₂.verts`. -/
theorem IsTree.dist_connectingStart_connectingEnd_le (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    {u v : I} (hu : u ∈ S₁.verts) (hv : v ∈ S₂.verts) :
    T.dist (hT.connectingStart h₁ h₂ hdisj) (hT.connectingEnd h₁ h₂ hdisj) ≤ T.dist u v :=
  (Classical.choose_spec (hT.existsUnique_closest_pair_of_disjoint h₁ h₂ hdisj)).1.2.2 hu hv

/-- For any `u ∈ S₁.verts` and `v ∈ S₂.verts`, `connectingStart` lies on `hT.uniquePath u v`. -/
theorem IsTree.connectingStart_mem_uniquePath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    {u v : I} (hu : u ∈ S₁.verts) (hv : v ∈ S₂.verts) :
    hT.connectingStart h₁ h₂ hdisj ∈ (hT.uniquePath u v).support :=
  ((hT.closest_pair_iff_forall_mem_uniquePath h₁ h₂ hdisj
    (hT.connectingStart_mem h₁ h₂ hdisj) (hT.connectingEnd_mem h₁ h₂ hdisj)).mp
    (fun _ _ hu' hv' ↦ hT.dist_connectingStart_connectingEnd_le h₁ h₂ hdisj hu' hv') hu hv).1

/-- For any `u ∈ S₁.verts` and `v ∈ S₂.verts`, `connectingEnd` lies on `hT.uniquePath u v`. -/
theorem IsTree.connectingEnd_mem_uniquePath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    {u v : I} (hu : u ∈ S₁.verts) (hv : v ∈ S₂.verts) :
    hT.connectingEnd h₁ h₂ hdisj ∈ (hT.uniquePath u v).support :=
  ((hT.closest_pair_iff_forall_mem_uniquePath h₁ h₂ hdisj
    (hT.connectingStart_mem h₁ h₂ hdisj) (hT.connectingEnd_mem h₁ h₂ hdisj)).mp
    (fun _ _ hu' hv' ↦ hT.dist_connectingStart_connectingEnd_le h₁ h₂ hdisj hu' hv') hu hv).2

/-- Every connecting path in a tree is a subtree. -/
theorem IsTree.isSubtree_connectingPath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    (hT.connectingPath h₁ h₂ hdisj).IsSubtree :=
  hT.isSubtree_pathSubgraph _ _

/-- The connecting path between `S₁` and `S₂` meets `S₁.verts` solely at `connectingStart`. -/
@[simp]
theorem IsTree.verts_connectingPath_inter_left (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    (hT.connectingPath h₁ h₂ hdisj).verts ∩ S₁.verts = {hT.connectingStart h₁ h₂ hdisj} := by
  ext x
  refine ⟨fun ⟨hxP, hx₁⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    rw [hT.connectingPath_def, hT.mem_verts_pathSubgraph_iff] at hxP
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hxP
    have hle := hT.dist_connectingStart_connectingEnd_le h₁ h₂ hdisj hx₁
      (hT.connectingEnd_mem h₁ h₂ hdisj)
    exact (hT.connected.dist_eq_zero_iff.mp (by omega)).symm
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hT.left_mem_verts_pathSubgraph _ _, hT.connectingStart_mem h₁ h₂ hdisj⟩

/-- The connecting path between `S₁` and `S₂` meets `S₂.verts` solely at `connectingEnd`. -/
@[simp]
theorem IsTree.verts_connectingPath_inter_right (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    (hT.connectingPath h₁ h₂ hdisj).verts ∩ S₂.verts = {hT.connectingEnd h₁ h₂ hdisj} := by
  ext x
  refine ⟨fun ⟨hxP, hx₂⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    rw [hT.connectingPath_def, hT.mem_verts_pathSubgraph_iff] at hxP
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hxP
    have hle := hT.dist_connectingStart_connectingEnd_le h₁ h₂ hdisj
      (hT.connectingStart_mem h₁ h₂ hdisj) hx₂
    exact hT.connected.dist_eq_zero_iff.mp (by omega)
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨hT.right_mem_verts_pathSubgraph _ _, hT.connectingEnd_mem h₁ h₂ hdisj⟩

/-- For any `u ∈ S₁.verts` and `v ∈ S₂.verts`, `hT.connectingPath h₁ h₂ hdisj` is a subgraph of
`hT.pathSubgraph u v`. -/
theorem IsTree.connectingPath_le_pathSubgraph_of_mem (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    {u v : I} (hu : u ∈ S₁.verts) (hv : v ∈ S₂.verts) :
    hT.connectingPath h₁ h₂ hdisj ≤ hT.pathSubgraph u v :=
  hT.pathSubgraph_le_of_isSubtree (hT.isSubtree_pathSubgraph u v)
    ((hT.mem_verts_pathSubgraph_iff).mpr (hT.connectingStart_mem_uniquePath h₁ h₂ hdisj hu hv))
    ((hT.mem_verts_pathSubgraph_iff).mpr (hT.connectingEnd_mem_uniquePath h₁ h₂ hdisj hu hv))

/-- Adjoining `connectingPath` to `S₁ ⊔ S₂` produces a subtree of `T`. -/
theorem IsTree.isSubtree_sup_sup_connectingPath (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts) :
    (S₁ ⊔ S₂ ⊔ hT.connectingPath h₁ h₂ hdisj).IsSubtree := by
  let P := hT.connectingPath h₁ h₂ hdisj
  have hP := hT.isSubtree_connectingPath h₁ h₂ hdisj
  have ha₁ : hT.connectingStart h₁ h₂ hdisj ∈ S₁.verts := hT.connectingStart_mem h₁ h₂ hdisj
  have haP : hT.connectingStart h₁ h₂ hdisj ∈ P.verts := hT.left_mem_verts_pathSubgraph _ _
  have hbP : hT.connectingEnd h₁ h₂ hdisj ∈ P.verts := hT.right_mem_verts_pathSubgraph _ _
  have hb₂ : hT.connectingEnd h₁ h₂ hdisj ∈ S₂.verts := hT.connectingEnd_mem h₁ h₂ hdisj
  have hconn₁ : (S₁ ⊔ P).Connected :=
    Subgraph.connected_sup h₁.connected.preconnected hP.connected.preconnected ⟨_, ha₁, haP⟩
  have hconn₂ : ((S₁ ⊔ P) ⊔ S₂).Connected :=
    Subgraph.connected_sup hconn₁.preconnected h₂.connected.preconnected
      ⟨_, Or.inr hbP, hb₂⟩
  rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic, sup_right_comm]
  exact hconn₂

/-- Minimal property of the connecting path: any subgraph `P : T.Subgraph` whose union with
`S₁ ⊔ S₂` is connected must contain `hT.connectingPath h₁ h₂ hdisj`. -/
theorem IsTree.connectingPath_le_of_connected (hT : T.IsTree) {S₁ S₂ : T.Subgraph}
    (h₁ : S₁.IsSubtree) (h₂ : S₂.IsSubtree) (hdisj : Disjoint S₁.verts S₂.verts)
    (P : T.Subgraph) (hconn : (S₁ ⊔ S₂ ⊔ P).Connected) :
    hT.connectingPath h₁ h₂ hdisj ≤ P := by
  let Q := hT.connectingPath h₁ h₂ hdisj
  let a := hT.connectingStart h₁ h₂ hdisj
  let b := hT.connectingEnd h₁ h₂ hdisj
  have hH : (S₁ ⊔ S₂ ⊔ P).IsSubtree :=
    (Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic _).mpr hconn
  have haH : a ∈ (S₁ ⊔ S₂ ⊔ P).verts := Or.inl (Or.inl (hT.connectingStart_mem h₁ h₂ hdisj))
  have hbH : b ∈ (S₁ ⊔ S₂ ⊔ P).verts := Or.inl (Or.inr (hT.connectingEnd_mem h₁ h₂ hdisj))
  have hQle : Q ≤ S₁ ⊔ S₂ ⊔ P := hT.pathSubgraph_le_of_isSubtree hH haH hbH
  have hAdj : ∀ {u v : I}, Q.Adj u v → P.Adj u v := by
    intro u v hadj
    rcases hQle.2 hadj with (hS₁ | hS₂) | hP
    · have hu_eq : u = a := Set.mem_singleton_iff.mp
        (hT.verts_connectingPath_inter_left h₁ h₂ hdisj ▸ ⟨Q.edge_vert hadj, S₁.edge_vert hS₁⟩)
      have hv_eq : v = a := Set.mem_singleton_iff.mp
        (hT.verts_connectingPath_inter_left h₁ h₂ hdisj ▸
          ⟨Q.edge_vert hadj.symm, S₁.edge_vert hS₁.symm⟩)
      exact (hadj.ne (hu_eq.trans hv_eq.symm)).elim
    · have hu_eq : u = b := Set.mem_singleton_iff.mp
        (hT.verts_connectingPath_inter_right h₁ h₂ hdisj ▸ ⟨Q.edge_vert hadj, S₂.edge_vert hS₂⟩)
      have hv_eq : v = b := Set.mem_singleton_iff.mp
        (hT.verts_connectingPath_inter_right h₁ h₂ hdisj ▸
          ⟨Q.edge_vert hadj.symm, S₂.edge_vert hS₂.symm⟩)
      exact (hadj.ne (hu_eq.trans hv_eq.symm)).elim
    · exact hP
  refine ⟨fun w hw ↦ ?_, fun _ _ hadj ↦ hAdj hadj⟩
  have hQsub := hT.isSubtree_connectingPath h₁ h₂ hdisj
  have hne_ab : a ≠ b := hT.connectingStart_ne_connectingEnd h₁ h₂ hdisj
  obtain ⟨z, hz, hne⟩ : ∃ z ∈ Q.verts, z ≠ w := by
    by_cases hwa : w = a
    · exact ⟨b, hT.right_mem_verts_pathSubgraph _ _, hwa ▸ hne_ab.symm⟩
    · exact ⟨a, hT.left_mem_verts_pathSubgraph _ _, fun h ↦ hwa h.symm⟩
  obtain ⟨p⟩ := hQsub.connected ⟨w, hw⟩ ⟨z, hz⟩
  cases p with
  | nil => exact (hne rfl).elim
  | cons hadj _ => exact P.edge_vert (hAdj hadj)

/-- **Maximal-Clique Separator Lemma**: if `C₁, C₂, C₃` are maximal cliques with `C₁ ≠ C₂`,
`C₃ ≠ C₂`, and `cliqueSubtree S C₂` meets the connecting path between `cliqueSubtree S C₁` and
`cliqueSubtree S C₃`, then `C₂` separates some vertex `v₁ ∈ C₁ \ C₂` from some vertex
`v₃ ∈ C₃ \ C₂` in `G`. -/
theorem IsSubtreeModel.isVertexSep_of_mem_verts_cliqueSubtree_connectingPath
    (h : G.IsSubtreeModel T S) {C₁ C₂ C₃ : Set V}
    (hC₁ : Maximal G.IsClique C₁) (hC₂ : Maximal G.IsClique C₂) (hC₃ : Maximal G.IsClique C₃)
    (h₁₂ : C₁ ≠ C₂) (h₃₂ : C₃ ≠ C₂)
    {hS₁ : (SimpleGraph.cliqueSubtree S C₁).IsSubtree}
    {hS₃ : (SimpleGraph.cliqueSubtree S C₃).IsSubtree}
    {hdisj : Disjoint (SimpleGraph.cliqueSubtree S C₁).verts
      (SimpleGraph.cliqueSubtree S C₃).verts}
    {x : I}
    (hx : x ∈ (SimpleGraph.cliqueSubtree S C₂).verts ∩
      (h.isTree.connectingPath hS₁ hS₃ hdisj).verts) :
    ∃ v₁ ∈ C₁ \ C₂, ∃ v₃ ∈ C₃ \ C₂, G.IsVertexSep v₁ v₃ C₂ := by
  let a := h.isTree.connectingStart hS₁ hS₃ hdisj
  let b := h.isTree.connectingEnd hS₁ hS₃ hdisj
  have ha : a ∈ (SimpleGraph.cliqueSubtree S C₁).verts :=
    h.isTree.connectingStart_mem hS₁ hS₃ hdisj
  have hb : b ∈ (SimpleGraph.cliqueSubtree S C₃).verts :=
    h.isTree.connectingEnd_mem hS₁ hS₃ hdisj
  have hcov_a : h.cover a = C₁ := h.cover_eq_of_mem_verts_cliqueSubtree hC₁ ha
  have hcov_x : h.cover x = C₂ := h.cover_eq_of_mem_verts_cliqueSubtree hC₂ hx.1
  have hcov_b : h.cover b = C₃ := h.cover_eq_of_mem_verts_cliqueSubtree hC₃ hb
  have hx_path : x ∈ (h.isTree.uniquePath a b).support :=
    (h.isTree.mem_verts_pathSubgraph_iff).mp hx.2
  have hv₁_ex : ∃ v₁ ∈ C₁, v₁ ∉ C₂ := by
    by_contra! hall
    exact h₁₂ (Set.Subset.antisymm hall (hC₁.le_of_ge hC₂.prop hall))
  have hv₃_ex : ∃ v₃ ∈ C₃, v₃ ∉ C₂ := by
    by_contra! hall
    exact h₃₂ (Set.Subset.antisymm hall (hC₃.le_of_ge hC₂.prop hall))
  obtain ⟨v₁, hv₁C₁, hv₁C₂⟩ := hv₁_ex
  obtain ⟨v₃, hv₃C₃, hv₃C₂⟩ := hv₃_ex
  refine ⟨v₁, ⟨hv₁C₁, hv₁C₂⟩, v₃, ⟨hv₃C₃, hv₃C₂⟩, ?_⟩
  rw [← hcov_x]
  exact h.isVertexSep_cover_of_mem_uniquePath hx_path
    (hcov_a.symm ▸ hv₁C₁) (hcov_x.symm ▸ hv₁C₂)
    (hcov_b.symm ▸ hv₃C₃) (hcov_x.symm ▸ hv₃C₂)

/-- Non-adjacency corollary of `isVertexSep_of_mem_verts_cliqueSubtree_connectingPath`: under the
same hypotheses, there exist `v₁ ∈ C₁ \ C₂` and `v₃ ∈ C₃ \ C₂` with `¬ G.Adj v₁ v₃`. -/
theorem IsSubtreeModel.exists_not_adj_of_mem_verts_cliqueSubtree_connectingPath
    (h : G.IsSubtreeModel T S) {C₁ C₂ C₃ : Set V}
    (hC₁ : Maximal G.IsClique C₁) (hC₂ : Maximal G.IsClique C₂) (hC₃ : Maximal G.IsClique C₃)
    (h₁₂ : C₁ ≠ C₂) (h₃₂ : C₃ ≠ C₂)
    {hS₁ : (SimpleGraph.cliqueSubtree S C₁).IsSubtree}
    {hS₃ : (SimpleGraph.cliqueSubtree S C₃).IsSubtree}
    {hdisj : Disjoint (SimpleGraph.cliqueSubtree S C₁).verts
      (SimpleGraph.cliqueSubtree S C₃).verts}
    {x : I}
    (hx : x ∈ (SimpleGraph.cliqueSubtree S C₂).verts ∩
      (h.isTree.connectingPath hS₁ hS₃ hdisj).verts) :
    ∃ v₁ ∈ C₁ \ C₂, ∃ v₃ ∈ C₃ \ C₂, ¬ G.Adj v₁ v₃ :=
  let ⟨v₁, hv₁, v₃, hv₃, hsep⟩ :=
    h.isVertexSep_of_mem_verts_cliqueSubtree_connectingPath hC₁ hC₂ hC₃ h₁₂ h₃₂ hx
  ⟨v₁, hv₁, v₃, hv₃, hsep.not_adj⟩

end ConnectingPath

/-! ### 5. Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `pathGraph 3` admits an explicit subtree model on the `2`-vertex tree
`pathGraph 2`. -/
theorem exists_isSubtreeModel_pathGraph_three :
    ∃ S : Fin 3 → (pathGraph 2).Subgraph, (pathGraph 3).IsSubtreeModel (pathGraph 2) S := by
  let S : Fin 3 → (pathGraph 2).Subgraph := fun
    | 0 => (pathGraph 2).singletonSubgraph 0
    | 1 => ⊤
    | 2 => (pathGraph 2).singletonSubgraph 1
  have hT₂ : (pathGraph 2).IsTree := isTree_pathGraph.mpr (by decide)
  refine ⟨S, hT₂, fun v ↦ ?_, fun u v hne ↦ ?_⟩
  · fin_cases v
    · exact Subgraph.isSubtree_singletonSubgraph (pathGraph 2) 0
    · exact Subgraph.isSubtree_top_iff.mpr hT₂
    · exact Subgraph.isSubtree_singletonSubgraph (pathGraph 2) 1
  · fin_cases u <;> fin_cases v
    · exact absurd rfl hne
    · simp [S, pathGraph_adj]
    · simp [S, pathGraph_adj]
    · simp [S, pathGraph_adj]
    · exact absurd rfl hne
    · simp [S, pathGraph_adj]
    · simp [S, pathGraph_adj]
    · simp [S, pathGraph_adj]
    · exact absurd rfl hne

/-- `pathGraph 3` has a subtree intersection model. -/
theorem hasSubtreeModel_pathGraph_three : (pathGraph 3).HasSubtreeModel :=
  let ⟨_, hS⟩ := exists_isSubtreeModel_pathGraph_three
  hS.hasSubtreeModel

/-- Positive connecting-path witness: in `pathGraph 3`, the connecting path between the disjoint
singleton subtrees at `0` and `2` has vertex set `{0, 1, 2}`. -/
theorem verts_connectingPath_pathGraph_three :
    let hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
    let h₀ : ((pathGraph 3).singletonSubgraph (0 : Fin 3)).IsSubtree :=
      Subgraph.isSubtree_singletonSubgraph _ 0
    let h₂ : ((pathGraph 3).singletonSubgraph (2 : Fin 3)).IsSubtree :=
      Subgraph.isSubtree_singletonSubgraph _ 2
    let hdisj : Disjoint ((pathGraph 3).singletonSubgraph (0 : Fin 3)).verts
        ((pathGraph 3).singletonSubgraph (2 : Fin 3)).verts := by simp
    (hT.connectingPath h₀ h₂ hdisj).verts = {0, 1, 2} := by
  dsimp only
  let hT : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)
  let h₀ : ((pathGraph 3).singletonSubgraph (0 : Fin 3)).IsSubtree :=
    Subgraph.isSubtree_singletonSubgraph _ 0
  let h₂ : ((pathGraph 3).singletonSubgraph (2 : Fin 3)).IsSubtree :=
    Subgraph.isSubtree_singletonSubgraph _ 2
  let hdisj : Disjoint ((pathGraph 3).singletonSubgraph (0 : Fin 3)).verts
      ((pathGraph 3).singletonSubgraph (2 : Fin 3)).verts := by simp
  have ha : hT.connectingStart h₀ h₂ hdisj = 0 := by
    have hm := hT.connectingStart_mem h₀ h₂ hdisj
    simpa using hm
  have hb : hT.connectingEnd h₀ h₂ hdisj = 2 := by
    have hm := hT.connectingEnd_mem h₀ h₂ hdisj
    simpa using hm
  rw [hT.connectingPath_def, ha, hb]
  exact hT.verts_pathSubgraph_of_adj_common_neighbor (v₀ := 1)
    (by simp [pathGraph_adj]) (by simp [pathGraph_adj]) (by decide)

/-- Negative witness: `cycleGraph 4` admits no subtree intersection model over any tree. -/
theorem not_isSubtreeModel_cycleGraph_four {I : Type*} {T : SimpleGraph I}
    {S : Fin 4 → T.Subgraph} : ¬ (cycleGraph 4).IsSubtreeModel T S := fun h ↦
  not_isChordal_cycleGraph_four h.isChordal

/-- Negative witness: `cycleGraph 4` does not have a subtree model. -/
theorem not_hasSubtreeModel_cycleGraph_four : ¬ (cycleGraph 4).HasSubtreeModel := by
  rintro ⟨_, _, _, h⟩
  exact not_isChordal_cycleGraph_four h.isChordal

end Witnesses

end SimpleGraph
