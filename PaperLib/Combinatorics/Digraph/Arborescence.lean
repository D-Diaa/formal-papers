module

public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian

/-!
# Arborescences and Directed Path Vertex Sets

This module develops out-arborescences (`Digraph.IsArborescence`) and directed path vertex sets
(`Digraph.directedPathVerts`) on top of `PaperLib.Combinatorics.Digraph.OutForest`,
`PaperLib.Combinatorics.SimpleGraph.RootedTree`,
`PaperLib.Combinatorics.SimpleGraph.SubtreeHull`, and
`PaperLib.Combinatorics.StructuralDecomposition.TreeMedian`:

1. **Out-arborescences (`Digraph.IsArborescence`)**:
   an out-forest rooted at `r : V` from which every vertex is reachable, with projections
   (`isOutForest`, `reachable_from_root`, `isAcyclic`, `isOriented`, `isLoopless`,
   `isQuasiStronglyConnected`, `isSource_root`, `eq_of_isSource`, `root_unique`,
   `isTree_toSimpleGraphInclusive`), and digraph-isomorphism transport (`Iso.isArborescence_iff`,
   `IsArborescence.map_iso`, `IsArborescence.iso_iff`).
2. **Directed path vertex sets (`Digraph.directedPathVerts`)**:
   membership and nonemptiness characterizations, unique directed `TauCeti.ArrowWalk` and undirected
   `SimpleGraph.IsTree.uniquePath` / `SimpleGraph.IsTree.pathSubgraph` characterizations in
   `F.toSimpleGraphInclusive`, parent-arc characterization via `SimpleGraph.IsTree.treeParent`, and
   the tree-median intersection criterion `IsArborescence.directedPathVerts_inter_nonempty_iff`.
3. **Concrete positive and negative witnesses**:
   `Digraph.outStarFinThree` is an arborescence rooted at `0`, whereas `(⊥ : Digraph (Fin 2))` is
   an out-forest that fails to be an arborescence for every root.

## Main declarations

* `Digraph.IsArborescence`, `Digraph.isArborescence_def`, `Digraph.isArborescence_iff`,
  `Digraph.IsArborescence.isOutForest`, `Digraph.IsArborescence.reachable_from_root`,
  `Digraph.IsArborescence.isSource_root`, `Digraph.IsArborescence.eq_of_isSource`,
  `Digraph.IsArborescence.root_unique`, `Digraph.IsArborescence.isTree_toSimpleGraphInclusive`,
  `Digraph.Iso.isArborescence_iff`
* `Digraph.directedPathVerts`, `Digraph.directedPathVerts_def`,
  `Digraph.mem_directedPathVerts_iff`, `Digraph.directedPathVerts_nonempty_iff`,
  `Digraph.IsOutForest.mem_vertices_arrowWalk_iff`,
  `Digraph.IsArborescence.mem_support_uniquePath_iff`,
  `Digraph.directedPathVerts_eq_support_of_isArborescence`,
  `Digraph.IsArborescence.verts_pathSubgraph_eq_directedPathVerts`,
  `Digraph.IsArborescence.reflTransGen_iff_mem_uniquePath_root`,
  `Digraph.IsArborescence.adj_iff_treeParent`,
  `Digraph.IsArborescence.directedPathVerts_inter_nonempty_iff`
* `Digraph.isArborescence_outStarFinThree`, `Digraph.not_isArborescence_bot_fin_two`
-/

public section

open Relation SimpleGraph

universe u v

namespace Digraph

section Arborescence

variable {V : Type u} {W : Type v}

/-- A digraph `F` is an *out-arborescence* (or *arborescence*) rooted at `r : V` if `F` is an
out-forest and every vertex `v : V` is reachable from `r` along a directed walk in `F`. -/
def IsArborescence (F : Digraph V) (r : V) : Prop :=
  F.IsOutForest ∧ ∀ v : V, ReflTransGen F.Adj r v

/-- Definitional unfolding of `Digraph.IsArborescence`. -/
lemma isArborescence_def (F : Digraph V) (r : V) :
    F.IsArborescence r = (F.IsOutForest ∧ ∀ v : V, ReflTransGen F.Adj r v) := by
  unfold IsArborescence
  rfl

/-- Characterization of `Digraph.IsArborescence`. -/
@[simp, grind =]
theorem isArborescence_iff {F : Digraph V} {r : V} :
    F.IsArborescence r ↔ F.IsOutForest ∧ ∀ v : V, ReflTransGen F.Adj r v := by
  unfold IsArborescence
  rfl

/-- Every arborescence is an out-forest. -/
theorem IsArborescence.isOutForest {F : Digraph V} {r : V} (h : F.IsArborescence r) :
    F.IsOutForest :=
  h.1

/-- Every vertex in an arborescence rooted at `r` is reachable from `r`. -/
theorem IsArborescence.reachable_from_root {F : Digraph V} {r : V} (h : F.IsArborescence r)
    (v : V) : ReflTransGen F.Adj r v :=
  h.2 v

/-- Every arborescence is acyclic. -/
theorem IsArborescence.isAcyclic {F : Digraph V} {r : V} (h : F.IsArborescence r) :
    F.IsAcyclic :=
  h.isOutForest.isAcyclic

/-- Every arborescence is oriented (asymmetric). -/
theorem IsArborescence.isOriented {F : Digraph V} {r : V} (h : F.IsArborescence r) :
    F.IsOriented :=
  h.isOutForest.isOriented

/-- Every arborescence is loopless. -/
theorem IsArborescence.isLoopless {F : Digraph V} {r : V} (h : F.IsArborescence r) :
    F.IsLoopless :=
  h.isOutForest.isLoopless

/-- Every arborescence is quasi-strongly connected. -/
theorem IsArborescence.isQuasiStronglyConnected {F : Digraph V} {r : V}
    (h : F.IsArborescence r) : F.IsQuasiStronglyConnected :=
  isQuasiStronglyConnected_iff.mpr ⟨r, h.reachable_from_root⟩

/-- The root `r` of an arborescence is a source (has no incoming arcs). -/
theorem IsArborescence.isSource_root {F : Digraph V} {r : V} (h : F.IsArborescence r) :
    F.IsSource r := fun u hur ↦
  h.isAcyclic u (TransGen.head' hur (h.reachable_from_root u))

/-- In an arborescence rooted at `r`, any source must equal `r`. -/
theorem IsArborescence.eq_of_isSource {F : Digraph V} {r : V} (h : F.IsArborescence r) {s : V}
    (hs : F.IsSource s) : s = r :=
  (hs.eq_of_reflTransGen (h.reachable_from_root s)).symm

/-- The root of an arborescence is unique. -/
theorem IsArborescence.root_unique {F : Digraph V} {r₁ r₂ : V} (h₁ : F.IsArborescence r₁)
    (h₂ : F.IsArborescence r₂) : r₁ = r₂ :=
  h₂.eq_of_isSource h₁.isSource_root

/-- The inclusive underlying simple graph of any arborescence is an undirected tree. -/
theorem IsArborescence.isTree_toSimpleGraphInclusive {F : Digraph V} {r : V}
    (h : F.IsArborescence r) : F.toSimpleGraphInclusive.IsTree :=
  have : Nonempty V := ⟨r⟩
  ⟨⟨h.isQuasiStronglyConnected.preconnected⟩, h.isOutForest.isAcyclic_toSimpleGraphInclusive⟩

private lemma iso_reflTransGen_iff {F : Digraph V} {E : Digraph W} (φ : F.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen F.Adj u v := by
  constructor
  · intro h
    have hmap : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen F.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [RelIso.symm_apply_apply] using hmap h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms preserve and reflect `Digraph.IsArborescence`. -/
theorem Iso.isArborescence_iff {F : Digraph V} {E : Digraph W} (φ : F.Iso E) (r : V) :
    F.IsArborescence r ↔ E.IsArborescence (φ r) := by
  rw [Digraph.isArborescence_iff, Digraph.isArborescence_iff, φ.isOutForest_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨v, rfl⟩ := φ.surjective w
    exact (iso_reflTransGen_iff φ).mpr (h v)
  · exact (iso_reflTransGen_iff φ).mp (h (φ v))

/-- Transporting an arborescence along a digraph isomorphism. -/
theorem IsArborescence.map_iso {F : Digraph V} {E : Digraph W} {r : V} (h : F.IsArborescence r)
    (φ : F.Iso E) : E.IsArborescence (φ r) :=
  (φ.isArborescence_iff r).mp h

/-- Equivalence of `IsArborescence` across a digraph isomorphism. -/
theorem IsArborescence.iso_iff {F : Digraph V} {E : Digraph W} (φ : F.Iso E) (r : V) :
    F.IsArborescence r ↔ E.IsArborescence (φ r) :=
  φ.isArborescence_iff r

end Arborescence

section DirectedPathVerts

variable {V : Type u} {W : Type v}

/-- The set of vertices lying on directed paths from `top` to `bot` in a digraph `F`, namely
`{x : V | ReflTransGen F.Adj top x ∧ ReflTransGen F.Adj x bot}`. -/
def directedPathVerts (F : Digraph V) (top bot : V) : Set V :=
  {x : V | ReflTransGen F.Adj top x ∧ ReflTransGen F.Adj x bot}

/-- Definitional unfolding of `Digraph.directedPathVerts`. -/
lemma directedPathVerts_def (F : Digraph V) (top bot : V) :
    F.directedPathVerts top bot =
      {x : V | ReflTransGen F.Adj top x ∧ ReflTransGen F.Adj x bot} := by
  unfold directedPathVerts
  rfl

/-- Membership characterization for `Digraph.directedPathVerts`. -/
@[simp, grind =]
theorem mem_directedPathVerts_iff {F : Digraph V} {top bot x : V} :
    x ∈ F.directedPathVerts top bot ↔
      ReflTransGen F.Adj top x ∧ ReflTransGen F.Adj x bot := by
  unfold directedPathVerts
  rfl

/-- `F.directedPathVerts top bot` is nonempty if and only if `bot` is reachable from `top`. -/
theorem directedPathVerts_nonempty_iff {F : Digraph V} {top bot : V} :
    (F.directedPathVerts top bot).Nonempty ↔ ReflTransGen F.Adj top bot :=
  ⟨fun ⟨_, htx, hxb⟩ ↦ htx.trans hxb, fun h ↦ ⟨top, .refl, h⟩⟩

/-- When `bot` is reachable from `top`, `top` lies in `F.directedPathVerts top bot`. -/
theorem left_mem_directedPathVerts_of_reflTransGen {F : Digraph V} {top bot : V}
    (h : ReflTransGen F.Adj top bot) : top ∈ F.directedPathVerts top bot :=
  ⟨.refl, h⟩

/-- When `bot` is reachable from `top`, `bot` lies in `F.directedPathVerts top bot`. -/
theorem right_mem_directedPathVerts_of_reflTransGen {F : Digraph V} {top bot : V}
    (h : ReflTransGen F.Adj top bot) : bot ∈ F.directedPathVerts top bot :=
  ⟨h, .refl⟩

/-- In an acyclic digraph, `F.directedPathVerts v v = {v}`. -/
@[simp]
theorem directedPathVerts_self_of_isAcyclic {F : Digraph V} (h : F.IsAcyclic) (v : V) :
    F.directedPathVerts v v = {v} := by
  ext x
  simp only [Digraph.mem_directedPathVerts_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨hvx, hxv⟩ ↦ (h.eq_of_reflTransGen hvx hxv).symm,
    by rintro rfl; exact ⟨.refl, .refl⟩⟩

/-- Digraph isomorphisms preserve `directedPathVerts`. -/
theorem Iso.mem_directedPathVerts_iff {F : Digraph V} {E : Digraph W} (φ : F.Iso E)
    {top bot x : V} :
    φ x ∈ E.directedPathVerts (φ top) (φ bot) ↔ x ∈ F.directedPathVerts top bot := by
  simp only [Digraph.mem_directedPathVerts_iff, iso_reflTransGen_iff φ]

private lemma mem_directedPathVerts_of_mem_vertices {F : Digraph V} {u v x : V}
    (p : TauCeti.ArrowWalk F.AdjHom u v) (hx : x ∈ p.vertices) :
    x ∈ F.directedPathVerts u v := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.refl, .refl⟩
  | @cons w z q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hxq | rfl
    · obtain ⟨hux, hxw⟩ := ih hxq
      exact ⟨hux, hxw.tail e.down⟩
    · exact ⟨(nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩).tail e.down, .refl⟩

/-- In an out-forest, `F.directedPathVerts top bot` coincides with the vertex list of any directed
`TauCeti.ArrowWalk` from `top` to `bot`. -/
theorem IsOutForest.mem_vertices_arrowWalk_iff {F : Digraph V} (hF : F.IsOutForest)
    {top bot : V} (p : TauCeti.ArrowWalk F.AdjHom top bot) {x : V} :
    x ∈ p.vertices ↔ x ∈ F.directedPathVerts top bot := by
  refine ⟨mem_directedPathVerts_of_mem_vertices p, fun ⟨htx, hxb⟩ ↦ ?_⟩
  obtain ⟨p₁⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr htx
  obtain ⟨p₂⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr hxb
  rw [← hF.eq_of_arrowWalk (p₁.comp p₂) p, TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  exact Or.inr (@Quiver.Path.start_mem_vertices V ⟨F.AdjHom⟩ x bot p₂)

private def arrowWalkToSimpleWalk {F : Digraph V} (hloop : F.IsLoopless) :
    ∀ {u v : V} (p : TauCeti.ArrowWalk F.AdjHom u v),
      { w : F.toSimpleGraphInclusive.Walk u v // w.support = p.vertices }
  | _, _, .nil _ => ⟨.nil, by simp⟩
  | _, _, .cons q e =>
    let ⟨w, hw⟩ := arrowWalkToSimpleWalk hloop q
    have hadj : F.toSimpleGraphInclusive.Adj _ _ :=
      ⟨hloop.ne_of_adj e.down, .inl e.down⟩
    ⟨w.concat hadj, by
      rw [SimpleGraph.Walk.support_concat, ← List.concat_eq_append, hw,
        TauCeti.ArrowWalk.vertices_cons]⟩

private lemma arrowWalkToSimpleWalk_isPath {F : Digraph V} (hacyc : F.IsAcyclic)
    {u v : V} (p : TauCeti.ArrowWalk F.AdjHom u v) :
    (arrowWalkToSimpleWalk hacyc.isLoopless p).1.IsPath := by
  rw [SimpleGraph.Walk.isPath_def, (arrowWalkToSimpleWalk hacyc.isLoopless p).2]
  exact (TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)

/-- In an arborescence `(F, r)`, if `bot` is reachable from `top`, then
`F.directedPathVerts top bot` coincides with the vertex support of `hT.uniquePath top bot` in
`F.toSimpleGraphInclusive`. -/
theorem IsArborescence.mem_support_uniquePath_iff {F : Digraph V} {r : V}
    (hF : F.IsArborescence r) {top bot : V} (htb : ReflTransGen F.Adj top bot) {x : V} :
    x ∈ (hF.isTree_toSimpleGraphInclusive.uniquePath top bot).support ↔
      x ∈ F.directedPathVerts top bot := by
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr htb
  have hpath := arrowWalkToSimpleWalk_isPath hF.isAcyclic p
  have hu := hF.isTree_toSimpleGraphInclusive.uniquePath_eq_of_isPath hpath
  rw [← hu, (arrowWalkToSimpleWalk hF.isLoopless p).2]
  exact hF.isOutForest.mem_vertices_arrowWalk_iff p

/-- In an arborescence `(F, r)`, `F.directedPathVerts top bot` equals both the vertex support of the
unique directed `TauCeti.ArrowWalk` from `top` to `bot` and the vertex support of `uniquePath` in
`F.toSimpleGraphInclusive`. -/
theorem directedPathVerts_eq_support_of_isArborescence {F : Digraph V} {r : V}
    (hF : F.IsArborescence r) {top bot : V} (p : TauCeti.ArrowWalk F.AdjHom top bot) :
    F.directedPathVerts top bot = {x : V | x ∈ p.vertices} ∧
      F.directedPathVerts top bot =
        {x : V | x ∈ (hF.isTree_toSimpleGraphInclusive.uniquePath top bot).support} := by
  have htb : ReflTransGen F.Adj top bot := nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩
  refine ⟨Set.ext fun x ↦ (hF.isOutForest.mem_vertices_arrowWalk_iff p).symm,
    Set.ext fun x ↦ (hF.mem_support_uniquePath_iff htb).symm⟩

/-- In an arborescence `(F, r)`, the path subgraph from `top` to `bot` in
`F.toSimpleGraphInclusive` has vertex set `F.directedPathVerts top bot` whenever `top →* bot`. -/
theorem IsArborescence.verts_pathSubgraph_eq_directedPathVerts {F : Digraph V} {r : V}
    (hF : F.IsArborescence r) {top bot : V} (htb : ReflTransGen F.Adj top bot) :
    (hF.isTree_toSimpleGraphInclusive.pathSubgraph top bot).verts =
      F.directedPathVerts top bot := by
  ext x
  rw [hF.isTree_toSimpleGraphInclusive.mem_verts_pathSubgraph_iff]
  exact hF.mem_support_uniquePath_iff htb

/-- In an arborescence `(F, r)`, `u` reaches `v` in `F` if and only if `u` lies on the unique
root-to-`v` path in `F.toSimpleGraphInclusive`. -/
theorem IsArborescence.reflTransGen_iff_mem_uniquePath_root {F : Digraph V} {r : V}
    (hF : F.IsArborescence r) {u v : V} :
    ReflTransGen F.Adj u v ↔
      u ∈ (hF.isTree_toSimpleGraphInclusive.uniquePath r v).support := by
  rw [hF.mem_support_uniquePath_iff (hF.reachable_from_root v), Digraph.mem_directedPathVerts_iff]
  exact ⟨fun huv ↦ ⟨hF.reachable_from_root u, huv⟩, fun h ↦ h.2⟩

/-- In an arborescence `(F, r)`, `(u, c)` is an arc of `F` if and only if `c ≠ r` and `u` is the
parent of `c` in `F.toSimpleGraphInclusive` rooted at `r`. -/
theorem IsArborescence.adj_iff_treeParent {F : Digraph V} {r : V} (hF : F.IsArborescence r)
    {u c : V} :
    F.Adj u c ↔ c ≠ r ∧ hF.isTree_toSimpleGraphInclusive.treeParent r c = u := by
  let hT := hF.isTree_toSimpleGraphInclusive
  constructor
  · intro huc
    have hne_r : c ≠ r := fun hcr ↦ hF.isSource_root u (hcr ▸ huc)
    have hadj : F.toSimpleGraphInclusive.Adj u c := ⟨hF.isLoopless.ne_of_adj huc, .inl huc⟩
    have hanc : u ∈ (hT.uniquePath r c).support :=
      hF.reflTransGen_iff_mem_uniquePath_root.mp (.single huc)
    have hadd : F.toSimpleGraphInclusive.dist r u + F.toSimpleGraphInclusive.dist u c =
        F.toSimpleGraphInclusive.dist r c :=
      hT.dist_add_dist_eq_of_mem_uniquePath_support hanc
    have huc1 : F.toSimpleGraphInclusive.dist u c = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr hadj
    exact ⟨hne_r, (hT.treeParent_eq_iff hne_r).mpr
      (hT.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, by omega⟩)⟩
  · rintro ⟨hne_r, rfl⟩
    have hadj : F.toSimpleGraphInclusive.Adj (hT.treeParent r c) c := hT.adj_treeParent hne_r
    rcases hadj.2 with huc | hcu
    · exact huc
    · have hanc : c ∈ (hT.uniquePath r (hT.treeParent r c)).support :=
        hF.reflTransGen_iff_mem_uniquePath_root.mp (.single hcu)
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hanc
      have hstep := hT.vertexLength_treeParent_add_one hne_r
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hstep
      omega

/-- **Tree-median intersection criterion for directed paths**: in an arborescence `(F, r)` with
underlying tree `T := F.toSimpleGraphInclusive`, two directed paths from `top₁` to `bot₁` and
from `top₂` to `bot₂` intersect if and only if both `top₁` and `top₂` have root-distance at most
the root-distance of `hT.median r bot₁ bot₂`. -/
theorem IsArborescence.directedPathVerts_inter_nonempty_iff {F : Digraph V} {r : V}
    (hF : F.IsArborescence r) {top₁ bot₁ top₂ bot₂ : V}
    (h₁ : ReflTransGen F.Adj top₁ bot₁) (h₂ : ReflTransGen F.Adj top₂ bot₂) :
    (F.directedPathVerts top₁ bot₁ ∩ F.directedPathVerts top₂ bot₂).Nonempty ↔
      F.toSimpleGraphInclusive.dist r top₁ ≤
        F.toSimpleGraphInclusive.dist r
          (hF.isTree_toSimpleGraphInclusive.median r bot₁ bot₂) ∧
      F.toSimpleGraphInclusive.dist r top₂ ≤
        F.toSimpleGraphInclusive.dist r
          (hF.isTree_toSimpleGraphInclusive.median r bot₁ bot₂) := by
  let hT := hF.isTree_toSimpleGraphInclusive
  have hl₁ : hT.median r bot₁ bot₂ ∈ (hT.uniquePath r bot₁).support :=
    hT.median_mem_uniquePath_left r bot₁ bot₂
  have hl₂ : hT.median r bot₁ bot₂ ∈ (hT.uniquePath r bot₂).support :=
    hT.median_mem_uniquePath_right r bot₁ bot₂
  have hlb : hT.median r bot₁ bot₂ ∈ (hT.uniquePath bot₁ bot₂).support :=
    hT.median_mem_uniquePath_mid r bot₁ bot₂
  have hFl₁ : ReflTransGen F.Adj (hT.median r bot₁ bot₂) bot₁ :=
    hF.reflTransGen_iff_mem_uniquePath_root.mpr hl₁
  have hFl₂ : ReflTransGen F.Adj (hT.median r bot₁ bot₂) bot₂ :=
    hF.reflTransGen_iff_mem_uniquePath_root.mpr hl₂
  constructor
  · rintro ⟨x, ⟨ht₁x, hxb₁⟩, ⟨ht₂x, hxb₂⟩⟩
    have hdt₁ : F.toSimpleGraphInclusive.dist r top₁ ≤ F.toSimpleGraphInclusive.dist r x := by
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (hF.reflTransGen_iff_mem_uniquePath_root.mp ht₁x)
      omega
    have hdt₂ : F.toSimpleGraphInclusive.dist r top₂ ≤ F.toSimpleGraphInclusive.dist r x := by
      have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
        (hF.reflTransGen_iff_mem_uniquePath_root.mp ht₂x)
      omega
    have hxl : F.toSimpleGraphInclusive.dist r x ≤
        F.toSimpleGraphInclusive.dist r (hT.median r bot₁ bot₂) := by
      rcases hF.isOutForest.comparable_of_reflTransGen_right hxb₁ hFl₁ with hFxl | hFlx
      · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (hF.reflTransGen_iff_mem_uniquePath_root.mp hFxl)
        omega
      · have hrlx := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (hF.reflTransGen_iff_mem_uniquePath_root.mp hFlx)
        have hrx1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (hF.reflTransGen_iff_mem_uniquePath_root.mp hxb₁)
        have hrl1 := hT.dist_add_dist_eq_of_mem_uniquePath_support hl₁
        have hrx2 := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (hF.reflTransGen_iff_mem_uniquePath_root.mp hxb₂)
        have hrl2 := hT.dist_add_dist_eq_of_mem_uniquePath_support hl₂
        have h12 := hT.dist_add_dist_eq_of_mem_uniquePath_support hlb
        have htri : F.toSimpleGraphInclusive.dist bot₁ bot₂ ≤
            F.toSimpleGraphInclusive.dist bot₁ x + F.toSimpleGraphInclusive.dist x bot₂ :=
          hT.connected.dist_triangle
        rw [SimpleGraph.dist_comm (u := bot₁) (v := hT.median r bot₁ bot₂)] at h12
        rw [SimpleGraph.dist_comm (u := bot₁) (v := x)] at htri
        omega
    exact ⟨le_trans hdt₁ hxl, le_trans hdt₂ hxl⟩
  · rintro ⟨hd₁, hd₂⟩
    have hcomp : ∀ {top bot : V}, ReflTransGen F.Adj top bot →
        ReflTransGen F.Adj (hT.median r bot₁ bot₂) bot →
        F.toSimpleGraphInclusive.dist r top ≤
          F.toSimpleGraphInclusive.dist r (hT.median r bot₁ bot₂) →
        ReflTransGen F.Adj top (hT.median r bot₁ bot₂) := by
      intro top bot htb hlb_reach hdle
      rcases hF.isOutForest.comparable_of_reflTransGen_right htb hlb_reach with htl | hlt
      · exact htl
      · have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support
          (hF.reflTransGen_iff_mem_uniquePath_root.mp hlt)
        have hzero : F.toSimpleGraphInclusive.dist (hT.median r bot₁ bot₂) top = 0 := by omega
        obtain rfl : hT.median r bot₁ bot₂ = top := hT.connected.dist_eq_zero_iff.mp hzero
        exact .refl
    exact ⟨hT.median r bot₁ bot₂, ⟨hcomp h₁ hFl₁ hd₁, hFl₁⟩, ⟨hcomp h₂ hFl₂ hd₂, hFl₂⟩⟩

end DirectedPathVerts

section Witnesses

/-- Positive witness: `outStarFinThree` on `Fin 3` is an arborescence rooted at `0`. -/
theorem isArborescence_outStarFinThree : outStarFinThree.IsArborescence 0 := by
  refine ⟨isOutForest_outStarFinThree, fun v ↦ ?_⟩
  fin_cases v
  · exact .refl
  · exact .single (by simp)
  · exact .single (by simp)

/-- Negative witness: `(⊥ : Digraph (Fin 2))` is an out-forest yet is not an arborescence for any
choice of root `r`. -/
theorem not_isArborescence_bot_fin_two (r : Fin 2) :
    ¬ (⊥ : Digraph (Fin 2)).IsArborescence r := by
  intro h
  have hne : (0 : Fin 2) ≠ 1 := by decide
  have hreach : ∀ a b : Fin 2, ReflTransGen (⊥ : Digraph (Fin 2)).Adj a b → a = b := by
    intro a b hab
    cases hab with
    | refl => rfl
    | tail _ hbot => exact hbot.elim
  have hr0 := hreach r 0 (h.reachable_from_root 0)
  have hr1 := hreach r 1 (h.reachable_from_root 1)
  exact hne (hr0.symm.trans hr1)

end Witnesses

end Digraph
