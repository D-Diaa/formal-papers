module

public import PaperLib.Probability.GraphicalModel.DSeparation

import PaperLib.Probability.GraphicalModel.BayesianNetwork

/-!
# Directed Mixed Graphs, Ancestral Graphs, $m$-Separation, and Maximal Ancestral Graphs

Combinatorial and graphoid foundations of directed mixed graphs and directed ancestral graphs
(ancestral graphs without undirected lines) over arbitrary vertex types `V : Type*`, establishing
partial and topological orderings, Richardson–Spirtes $m$-separation, ancestral augmentation
(moralization), compositional graphoid and singleton-transitivity laws, ordered upward and downward
conditioning stability, inducing paths, maximal ancestral graphs, and DAG specialization.

## Main declarations

- `ProbabilityTheory.DirectedMixedGraph`, `ProbabilityTheory.DirectedMixedGraph.toDigraph`,
  `ProbabilityTheory.DirectedMixedGraph.skeleton`, `ProbabilityTheory.DirectedMixedGraph.HasHead`,
  `ProbabilityTheory.DirectedMixedGraph.IsCollider`, `ProbabilityTheory.DirectedMixedGraph.parents`,
  `ProbabilityTheory.DirectedMixedGraph.children`, `ProbabilityTheory.DirectedMixedGraph.ancestors`,
  `ProbabilityTheory.DirectedMixedGraph.ancestorsSet`,
  `ProbabilityTheory.DirectedMixedGraph.ancestralHull`,
  `ProbabilityTheory.DirectedMixedGraph.ancestorsPair`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestralSet`,
  `ProbabilityTheory.DirectedMixedGraph.induce`, `ProbabilityTheory.DirectedMixedGraph.IsAcyclic`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral`, `ProbabilityTheory.DirectedMixedGraph.IsDAG`
- `ProbabilityTheory.DirectedMixedGraph.minimalOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsCompatibleOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsTopologicalOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isCompatibleOrder_minimalOrder`,
  `ProbabilityTheory.DirectedMixedGraph.IsAcyclic.exists_isTopologicalOrder`
- `ProbabilityTheory.DirectedMixedGraph.IsConnectingWalk`,
  `ProbabilityTheory.DirectedMixedGraph.IsConnectingPath`,
  `ProbabilityTheory.DirectedMixedGraph.MSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsColliderWalk`,
  `ProbabilityTheory.DirectedMixedGraph.IsColliderPath`,
  `ProbabilityTheory.DirectedMixedGraph.augmentedGraph`,
  `IsAncestral.exists_isConnectingPath_iff_exists_isConnectingWalk`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mSeparated_iff_separates_augmented_induce`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isCompositionalGraphoid_mSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isSingletonTransitive_mSeparated`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mSeparated_insert_of_ancestor`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.mSeparated_erase_of_not_ancestor`
- `ProbabilityTheory.DirectedMixedGraph.IsInducingPath`,
  `ProbabilityTheory.DirectedMixedGraph.IsMaximal`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isMaximal_iff_mSeparated_ancestorsPair`,
  `ProbabilityTheory.DirectedMixedGraph.IsAncestral.isMaximal_iff_no_inducingPath`,
  `ProbabilityTheory.DirectedMixedGraph.IsDAG.isMaximal`,
  `ProbabilityTheory.DirectedMixedGraph.IsDAG.mSeparated_iff_dSeparated`
-/

@[expose] public section
open Function Relation
namespace ProbabilityTheory

/-! ### 1. Directed Mixed Graphs and Ancestral Graph Predicates -/

/-- A *directed mixed graph* on `V` consists of an asymmetric loopless directed graph
`toDigraph : Digraph V` (`u → v`) and a bidirected-arc simple graph `arc : SimpleGraph V`
(`u ↔ v`) with disjoint edge pairs. -/
@[ext] structure DirectedMixedGraph (V : Type*) where
  /-- The underlying directed graph `(V, →)` of `G`, forgetting bidirected arcs. -/
  toDigraph : Digraph V
  /-- Bidirected arc graph `u ↔ v`. -/
  arc : SimpleGraph V
  /-- Directed arrows are irreflexive (no self-loops). -/
  loopless_arrow : ∀ v, ¬ toDigraph.Adj v v
  /-- Directed arrows are asymmetric (`u → v` excludes `v → u`). -/
  antisymm_arrow : ∀ u v, toDigraph.Adj u v → ¬ toDigraph.Adj v u
  /-- Directed arrows and bidirected arcs do not overlap on the same pair of vertices. -/
  disjoint_arrow_arc : ∀ u v, toDigraph.Adj u v → ¬ arc.Adj u v

namespace DirectedMixedGraph
section BasicDefs
variable {V : Type*}

/-- Directed arrow relation `u → v`. -/
def arrow (G : DirectedMixedGraph V) (u v : V) : Prop := G.toDigraph.Adj u v
/-- Distinctness of endpoints of a directed arrow `G.arrow u v`. -/
theorem ne_of_arrow (G : DirectedMixedGraph V) {u v : V} (h : G.arrow u v) : u ≠ v :=
  fun heq ↦ G.loopless_arrow u (heq ▸ h)
/-- Bidirected adjacency `G.arc.Adj u v` excludes `G.arrow u v`. -/
theorem not_arrow_of_arc (G : DirectedMixedGraph V) {u v : V} (h : G.arc.Adj u v) :
    ¬ G.arrow u v := fun harr ↦ G.disjoint_arrow_arc u v harr h
lemma toDigraph_def (G : DirectedMixedGraph V) : G.toDigraph = ⟨G.arrow⟩ := rfl
@[simp, grind =] theorem toDigraph_adj (G : DirectedMixedGraph V) (u v : V) :
    G.toDigraph.Adj u v ↔ G.arrow u v := .rfl
/-- The underlying undirected *skeleton* of `G` (`u → v`, `v → u`, or `u ↔ v`). -/
def skeleton (G : DirectedMixedGraph V) : SimpleGraph V where
  Adj u v := G.arrow u v ∨ G.arrow v u ∨ G.arc.Adj u v
  symm := ⟨fun _ _ h ↦ h.elim (fun h₁ ↦ .inr (.inl h₁))
    fun h' ↦ h'.elim .inl fun h₂ ↦ .inr (.inr h₂.symm)⟩
  loopless := ⟨fun v h ↦ h.elim (G.loopless_arrow v)
    fun h' ↦ h'.elim (G.loopless_arrow v) (G.arc.loopless.irrefl v)⟩
lemma skeleton_def (G : DirectedMixedGraph V) :
    G.skeleton.Adj = fun u v ↦ G.arrow u v ∨ G.arrow v u ∨ G.arc.Adj u v := rfl
@[simp, grind =] theorem skeleton_adj (G : DirectedMixedGraph V) (u v : V) :
    G.skeleton.Adj u v ↔ G.arrow u v ∨ G.arrow v u ∨ G.arc.Adj u v := .rfl
/-- An edge between `u` and `v` in `G` has an *arrowhead* at `v` (`u *→ v`) if `u → v` or `u ↔ v`.
-/
def HasHead (G : DirectedMixedGraph V) (u v : V) : Prop := G.arrow u v ∨ G.arc.Adj u v
lemma hasHead_def (G : DirectedMixedGraph V) (u v : V) :
    G.HasHead u v = (G.arrow u v ∨ G.arc.Adj u v) := rfl
@[simp, grind =] theorem hasHead_iff {G : DirectedMixedGraph V} {u v : V} :
    G.HasHead u v ↔ G.arrow u v ∨ G.arc.Adj u v := .rfl
/-- Having an arrowhead `G.HasHead u v` implies `u ≠ v`. -/
theorem HasHead.ne {G : DirectedMixedGraph V} {u v : V} (h : G.HasHead u v) : u ≠ v :=
  h.elim G.ne_of_arrow SimpleGraph.Adj.ne
/-- Having an arrowhead `G.HasHead u v` implies skeleton adjacency `G.skeleton.Adj u v`. -/
theorem HasHead.skeleton_adj {G : DirectedMixedGraph V} {u v : V} (h : G.HasHead u v) :
    G.skeleton.Adj u v := h.elim .inl (fun harc ↦ .inr (.inr harc))
/-- If `u` and `v` are adjacent in `G.skeleton` without an arrowhead at `v`, then `v → u`. -/
theorem arrow_of_skeleton_adj_of_not_hasHead {G : DirectedMixedGraph V} {u v : V}
    (hadj : G.skeleton.Adj u v) (hnh : ¬ G.HasHead u v) : G.arrow v u :=
  hadj.elim (fun h ↦ (hnh (.inl h)).elim) fun h' ↦ h'.elim id fun h ↦ (hnh (.inr h)).elim
/-- If `u → v`, then the edge between `u` and `v` does not have an arrowhead at `u`. -/
theorem not_hasHead_of_arrow {G : DirectedMixedGraph V} {u v : V} (h : G.arrow u v) :
    ¬ G.HasHead v u :=
  fun hh ↦ hh.elim (G.antisymm_arrow u v h) fun harc ↦ G.disjoint_arrow_arc u v h harc.symm
/-- A triple `(u, v, w)` forms a *collider* at `v` in `G` if `u ≠ w`, `u *→ v`, and `w *→ v`. -/
def IsCollider (G : DirectedMixedGraph V) (u v w : V) : Prop :=
  G.HasHead u v ∧ G.HasHead w v ∧ u ≠ w
lemma isCollider_def (G : DirectedMixedGraph V) (u v w : V) :
    G.IsCollider u v w = (G.HasHead u v ∧ G.HasHead w v ∧ u ≠ w) := rfl
@[simp, grind =] theorem isCollider_iff {G : DirectedMixedGraph V} {u v w : V} :
    G.IsCollider u v w ↔ G.HasHead u v ∧ G.HasHead w v ∧ u ≠ w := .rfl
/-- The parent set $\mathrm{pa}_G(v) = \{u \in V : u \to v\}$ of `v` in `G`. -/
def parents (G : DirectedMixedGraph V) (v : V) : Set V := {u | G.arrow u v}
lemma parents_def (G : DirectedMixedGraph V) (v : V) : G.parents v = {u | G.arrow u v} := rfl
@[simp, grind =] theorem mem_parents_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.parents v ↔ G.arrow u v := .rfl
/-- The child set $\mathrm{ch}_G(v) = \{u \in V : v \to u\}$ of `v` in `G`. -/
def children (G : DirectedMixedGraph V) (v : V) : Set V := {u | G.arrow v u}
lemma children_def (G : DirectedMixedGraph V) (v : V) : G.children v = {u | G.arrow v u} := rfl
@[simp, grind =] theorem mem_children_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.children v ↔ G.arrow v u := .rfl
/-- The strict ancestor set $\mathrm{an}_G(v) = \{u \in V : u \to^+ v\}$ of `v` in `G`. -/
def ancestors (G : DirectedMixedGraph V) (v : V) : Set V := {u | TransGen G.arrow u v}
lemma ancestors_def (G : DirectedMixedGraph V) (v : V) :
    G.ancestors v = {u | TransGen G.arrow u v} := rfl
@[simp, grind =] theorem mem_ancestors_iff {G : DirectedMixedGraph V} {u v : V} :
    u ∈ G.ancestors v ↔ TransGen G.arrow u v := .rfl
/-- The strict ancestor set $\mathrm{an}_G(S) = \{u \in V : \exists v \in S,\, u \to^+ v\}$ of `S`.
-/
def ancestorsSet (G : DirectedMixedGraph V) (S : Set V) : Set V :=
  {u | ∃ v ∈ S, TransGen G.arrow u v}
lemma ancestorsSet_def (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestorsSet S = {u | ∃ v ∈ S, TransGen G.arrow u v} := rfl
@[simp, grind =] theorem mem_ancestorsSet_iff {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.ancestorsSet S ↔ ∃ v ∈ S, TransGen G.arrow u v := .rfl
/-- The reflexive ancestral hull $\mathrm{An}_G(S) = S \cup \mathrm{an}_G(S)$ of `S` in `G`. -/
def ancestralHull (G : DirectedMixedGraph V) (S : Set V) : Set V := S ∪ G.ancestorsSet S
lemma ancestralHull_def (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestralHull S = S ∪ G.ancestorsSet S := rfl
@[simp, grind =] theorem mem_ancestralHull_iff {G : DirectedMixedGraph V} {S : Set V} {u : V} :
    u ∈ G.ancestralHull S ↔ u ∈ S ∨ ∃ v ∈ S, TransGen G.arrow u v := .rfl
/-- The ancestral hull `G.ancestralHull S` coincides with `G.toDigraph.ancestralClosure S`. -/
theorem ancestralHull_eq_ancestralClosure (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestralHull S = G.toDigraph.ancestralClosure S := by
  ext u; simp only [mem_ancestralHull_iff, Digraph.mem_ancestralClosure_iff]
  refine ⟨fun h ↦ h.elim (fun huS ↦ ⟨u, huS, .refl⟩)
    fun ⟨v, hvS, huv⟩ ↦ ⟨v, hvS, huv.to_reflTransGen⟩, fun ⟨v, hvS, huv⟩ ↦ ?_⟩
  rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | htr
  exacts [.inl hvS, .inr ⟨v, hvS, htr⟩]
/-- Every subset `S` is contained in `G.ancestralHull S`. -/
theorem subset_ancestralHull (G : DirectedMixedGraph V) (S : Set V) : S ⊆ G.ancestralHull S :=
  Set.subset_union_left
/-- Monotonicity of `G.ancestralHull` with respect to subset inclusion. -/
theorem ancestralHull_mono {G : DirectedMixedGraph V} {S T : Set V} (h : S ⊆ T) :
    G.ancestralHull S ⊆ G.ancestralHull T := by
  rw [ancestralHull_eq_ancestralClosure, ancestralHull_eq_ancestralClosure]
  exact Digraph.ancestralClosure_mono h
@[simp] theorem ancestralHull_union (G : DirectedMixedGraph V) (S T : Set V) :
    G.ancestralHull (S ∪ T) = G.ancestralHull S ∪ G.ancestralHull T := by
  simp only [ancestralHull_eq_ancestralClosure, Digraph.ancestralClosure_union]
@[simp] theorem ancestralHull_empty (G : DirectedMixedGraph V) : G.ancestralHull ∅ = ∅ := by
  simp [ancestralHull_eq_ancestralClosure]
@[simp] theorem ancestralHull_idem (G : DirectedMixedGraph V) (S : Set V) :
    G.ancestralHull (G.ancestralHull S) = G.ancestralHull S := by
  simp only [ancestralHull_eq_ancestralClosure, Digraph.ancestralClosure_idem]
/-- Backward closure of `G.ancestralHull S` along directed arrows. -/
theorem mem_ancestralHull_of_arrow {G : DirectedMixedGraph V} {S : Set V} {u v : V}
    (huv : G.arrow u v) (hv : v ∈ G.ancestralHull S) : u ∈ G.ancestralHull S := by
  rw [ancestralHull_eq_ancestralClosure] at hv ⊢
  exact G.toDigraph.isAncestral_ancestralClosure S huv hv
/-- The pairwise strict-ancestor separator $(\mathrm{an}_G(i) \cup \mathrm{an}_G(j)) \setminus
\{i, j\}$ of `i` and `j` in `G`. -/
def ancestorsPair (G : DirectedMixedGraph V) (i j : V) : Set V :=
  (G.ancestors i ∪ G.ancestors j) \ {i, j}
lemma ancestorsPair_def (G : DirectedMixedGraph V) (i j : V) :
    G.ancestorsPair i j = (G.ancestors i ∪ G.ancestors j) \ {i, j} := rfl
@[simp, grind =] theorem mem_ancestorsPair_iff {G : DirectedMixedGraph V} {i j u : V} :
    u ∈ G.ancestorsPair i j ↔ (u ∈ G.ancestors i ∨ u ∈ G.ancestors j) ∧ u ≠ i ∧ u ≠ j := by
  simp [ancestorsPair, not_or]
/-- Symmetry of `G.ancestorsPair i j` in `i` and `j`. -/
theorem ancestorsPair_comm (G : DirectedMixedGraph V) (i j : V) :
    G.ancestorsPair i j = G.ancestorsPair j i := by
  ext u; simp [mem_ancestorsPair_iff, or_comm, and_comm]
/-- A subset `A ⊆ V` is *ancestral* in `G` if `u → v` and `v ∈ A` imply `u ∈ A`. -/
def IsAncestralSet (G : DirectedMixedGraph V) (A : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.arrow u v → v ∈ A → u ∈ A
lemma isAncestralSet_def (G : DirectedMixedGraph V) (A : Set V) :
    G.IsAncestralSet A = ∀ ⦃u v : V⦄, G.arrow u v → v ∈ A → u ∈ A := rfl
@[simp, grind =] theorem isAncestralSet_iff {G : DirectedMixedGraph V} {A : Set V} :
    G.IsAncestralSet A ↔ ∀ ⦃u v : V⦄, G.arrow u v → v ∈ A → u ∈ A := .rfl
/-- Bridge between `G.IsAncestralSet A` and `G.toDigraph.IsAncestral A`. -/
theorem isAncestralSet_iff_toDigraph {G : DirectedMixedGraph V} {A : Set V} :
    G.IsAncestralSet A ↔ G.toDigraph.IsAncestral A := .rfl
/-- For any subset `S ⊆ V`, `G.ancestralHull S` is an ancestral set in `G`. -/
theorem isAncestralSet_ancestralHull (G : DirectedMixedGraph V) (S : Set V) :
    G.IsAncestralSet (G.ancestralHull S) := by
  rw [isAncestralSet_iff_toDigraph, ancestralHull_eq_ancestralClosure]
  exact G.toDigraph.isAncestral_ancestralClosure S
/-- A subset `A` is ancestral in `G` if and only if `G.ancestralHull A = A`. -/
theorem isAncestralSet_iff_ancestralHull_eq {G : DirectedMixedGraph V} {A : Set V} :
    G.IsAncestralSet A ↔ G.ancestralHull A = A := by
  rw [isAncestralSet_iff_toDigraph, ancestralHull_eq_ancestralClosure,
    Digraph.isAncestral_iff_ancestralClosure_eq]
/-- The induced directed mixed subgraph `G[A]` on a vertex subset `A : Set V`. -/
def induce (G : DirectedMixedGraph V) (A : Set V) : DirectedMixedGraph A where
  toDigraph := ⟨fun u v ↦ G.arrow u.1 v.1⟩
  arc := G.arc.induce A
  loopless_arrow v := G.loopless_arrow v.1
  antisymm_arrow u v := G.antisymm_arrow u.1 v.1
  disjoint_arrow_arc u v := G.disjoint_arrow_arc u.1 v.1
lemma induce_def (G : DirectedMixedGraph V) (A : Set V) :
    G.induce A = ⟨⟨fun u v ↦ G.arrow u.1 v.1⟩, G.arc.induce A, fun v ↦ G.loopless_arrow v.1,
      fun u v ↦ G.antisymm_arrow u.1 v.1, fun u v ↦ G.disjoint_arrow_arc u.1 v.1⟩ := rfl
@[simp, grind =] theorem induce_arrow (G : DirectedMixedGraph V) (A : Set V) (u v : A) :
    (G.induce A).arrow u v ↔ G.arrow u.1 v.1 := .rfl
@[simp, grind =] theorem induce_arc_adj (G : DirectedMixedGraph V) (A : Set V) (u v : A) :
    (G.induce A).arc.Adj u v ↔ G.arc.Adj u.1 v.1 := .rfl
/-- Arrowheads in the induced subgraph `G.induce A` agree with those in `G`. -/
@[grind =] theorem induce_hasHead (G : DirectedMixedGraph V) (A : Set V) (u v : A) :
    (G.induce A).HasHead u v ↔ G.HasHead u.1 v.1 := .rfl
/-- Skeleton adjacency in the induced subgraph `G.induce A` agrees with that in `G`. -/
@[grind =] theorem induce_skeleton_adj (G : DirectedMixedGraph V) (A : Set V) (u v : A) :
    (G.induce A).skeleton.Adj u v ↔ G.skeleton.Adj u.1 v.1 := .rfl
/-- Canonical embedding of `(G.induce A).skeleton` into `G.skeleton`. -/
def induceSkeletonHom (G : DirectedMixedGraph V) (A : Set V) :
    (G.induce A).skeleton →g G.skeleton where
  toFun := Subtype.val
  map_rel' h := h
@[simp] theorem induceSkeletonHom_apply (G : DirectedMixedGraph V) (A : Set V) (u : A) :
    G.induceSkeletonHom A u = u.1 := rfl
private lemma transGen_of_induce {G : DirectedMixedGraph V} {A : Set V} {u v : A}
    (h : TransGen (G.induce A).arrow u v) : TransGen G.arrow u.1 v.1 := by
  induction h with
  | single hadj => exact .single hadj
  | tail _ hadj ih => exact ih.tail hadj
/-- A directed mixed graph `G` is *acyclic* if it has no directed cycles (`v →⁺ v`). -/
def IsAcyclic (G : DirectedMixedGraph V) : Prop := ∀ v : V, ¬ TransGen G.arrow v v
lemma isAcyclic_def (G : DirectedMixedGraph V) :
    G.IsAcyclic = ∀ v : V, ¬ TransGen G.arrow v v := rfl
@[simp, grind =] theorem isAcyclic_iff {G : DirectedMixedGraph V} :
    G.IsAcyclic ↔ ∀ v : V, ¬ TransGen G.arrow v v := .rfl
/-- Bridge between `G.IsAcyclic` and `G.toDigraph.IsAcyclic`. -/
theorem isAcyclic_iff_toDigraph {G : DirectedMixedGraph V} :
    G.IsAcyclic ↔ G.toDigraph.IsAcyclic := .rfl
/-- Converting `G.IsAcyclic` to `G.toDigraph.IsAcyclic`. -/
theorem IsAcyclic.toDigraph {G : DirectedMixedGraph V} (hG : G.IsAcyclic) :
    G.toDigraph.IsAcyclic := hG
/-- Induced subgraphs of an acyclic directed mixed graph are acyclic. -/
theorem IsAcyclic.induce {G : DirectedMixedGraph V} (hG : G.IsAcyclic) (A : Set V) :
    (G.induce A).IsAcyclic := fun v hv ↦ hG v.1 (transGen_of_induce hv)
/-- A directed mixed graph `G` is *ancestral* (a directed ancestral graph) if its directed part is
acyclic and no bidirected arc `u ↔ v` has `u ∈ G.ancestors v` (no almost-directed cycles). -/
def IsAncestral (G : DirectedMixedGraph V) : Prop :=
  G.IsAcyclic ∧ ∀ ⦃u v : V⦄, G.arc.Adj u v → u ∉ G.ancestors v
lemma isAncestral_def (G : DirectedMixedGraph V) :
    G.IsAncestral = (G.IsAcyclic ∧ ∀ ⦃u v : V⦄, G.arc.Adj u v → u ∉ G.ancestors v) := rfl
@[simp, grind =] theorem isAncestral_iff {G : DirectedMixedGraph V} :
    G.IsAncestral ↔ G.IsAcyclic ∧ ∀ ⦃u v : V⦄, G.arc.Adj u v → u ∉ G.ancestors v := .rfl
/-- Every ancestral directed mixed graph is acyclic. -/
theorem IsAncestral.isAcyclic {G : DirectedMixedGraph V} (hG : G.IsAncestral) : G.IsAcyclic :=
  hG.1
/-- In an ancestral graph, `G.HasHead u v` excludes `v ∈ G.ancestors u`. -/
theorem IsAncestral.not_mem_ancestors_of_hasHead {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {u v : V} (hh : G.HasHead u v) : v ∉ G.ancestors u := fun hvu ↦
  hh.elim (fun harr ↦ hG.1 v (hvu.tail harr)) (fun harc ↦ hG.2 harc.symm hvu)
/-- Induced subgraphs of an ancestral directed mixed graph are ancestral. -/
theorem IsAncestral.induce {G : DirectedMixedGraph V} (hG : G.IsAncestral) (A : Set V) :
    (G.induce A).IsAncestral :=
  ⟨hG.1.induce A, fun _ _ harc hanc ↦ hG.2 harc (transGen_of_induce hanc)⟩
/-- A directed mixed graph `G` is a *directed acyclic graph (DAG)* if it is acyclic and has no
bidirected arcs (`G.arc = ⊥`). -/
def IsDAG (G : DirectedMixedGraph V) : Prop := G.IsAcyclic ∧ G.arc = ⊥
lemma isDAG_def (G : DirectedMixedGraph V) : G.IsDAG = (G.IsAcyclic ∧ G.arc = ⊥) := rfl
@[simp, grind =] theorem isDAG_iff {G : DirectedMixedGraph V} :
    G.IsDAG ↔ G.IsAcyclic ∧ G.arc = ⊥ := .rfl
/-- Every DAG is an ancestral graph. -/
theorem IsDAG.isAncestral {G : DirectedMixedGraph V} (hG : G.IsDAG) : G.IsAncestral :=
  ⟨hG.1, fun _ _ harc ↦ by rw [hG.2] at harc; exact harc.elim⟩
end BasicDefs

/-! ### 2. Minimal Partial Order, Valid Orders, and Topological Orders -/

section Orderings
variable {V : Type*}

/-- The *minimal partial order* on an ancestral graph `G`, ordering vertices so that `u ≤ v` iff
`u = v` or `v ∈ G.ancestors u` (parents and ancestors are strictly *larger* than descendants). -/
@[instance_reducible]
def minimalOrder (G : DirectedMixedGraph V) (hG : G.IsAncestral) : PartialOrder V where
  le u v := u = v ∨ v ∈ G.ancestors u
  lt u v := v ∈ G.ancestors u
  le_refl _ := .inl rfl
  le_trans := fun _ _ _ hab hbc ↦ hab.elim (fun h ↦ h ▸ hbc) fun hab' ↦
    hbc.elim (fun h ↦ h ▸ .inr hab') fun hbc' ↦ .inr (hbc'.trans hab')
  lt_iff_le_not_ge := fun a _ ↦
    ⟨fun hba ↦ ⟨.inr hba, fun h ↦ h.elim (fun heq ↦ hG.1 a (heq ▸ hba))
      fun hab ↦ hG.1 a (hab.trans hba)⟩,
     fun ⟨hab, hnba⟩ ↦ hab.resolve_left fun heq ↦ hnba (.inl heq.symm)⟩
  le_antisymm := fun a _ hab hba ↦ hab.elim id fun hab' ↦
    hba.elim Eq.symm fun hba' ↦ (hG.1 a (hba'.trans hab')).elim
/-- Characterization of `≤` in `G.minimalOrder hG`. -/
theorem minimalOrder_le_iff {G : DirectedMixedGraph V} (hG : G.IsAncestral) {u v : V} :
    (G.minimalOrder hG).le u v ↔ u = v ∨ v ∈ G.ancestors u := .rfl
/-- Characterization of `<` in `G.minimalOrder hG`. -/
theorem minimalOrder_lt_iff {G : DirectedMixedGraph V} (hG : G.IsAncestral) {u v : V} :
    (G.minimalOrder hG).lt u v ↔ v ∈ G.ancestors u := .rfl
/-- A partial order `po` on `V` is a *compatible (valid) order* for `G` if every directed arrow
`i → j` satisfies `po.lt j i` (parents are strictly larger than children) and endpoints of any
bidirected arc `i ↔ j` are incomparable in `po`. -/
def IsCompatibleOrder (G : DirectedMixedGraph V) (po : PartialOrder V) : Prop :=
  (∀ ⦃i j : V⦄, G.arrow i j → po.lt j i) ∧
    (∀ ⦃i j : V⦄, G.arc.Adj i j → ¬ po.le i j ∧ ¬ po.le j i)
lemma isCompatibleOrder_def (G : DirectedMixedGraph V) (po : PartialOrder V) :
    G.IsCompatibleOrder po = ((∀ ⦃i j : V⦄, G.arrow i j → po.lt j i) ∧
      (∀ ⦃i j : V⦄, G.arc.Adj i j → ¬ po.le i j ∧ ¬ po.le j i)) := rfl
@[simp, grind =] theorem isCompatibleOrder_iff {G : DirectedMixedGraph V} {po : PartialOrder V} :
    G.IsCompatibleOrder po ↔
      (∀ ⦃i j : V⦄, G.arrow i j → po.lt j i) ∧
        (∀ ⦃i j : V⦄, G.arc.Adj i j → ¬ po.le i j ∧ ¬ po.le j i) := .rfl
/-- On any ancestral graph `G`, `G.minimalOrder hG` is a compatible partial order for `G`. -/
theorem IsAncestral.isCompatibleOrder_minimalOrder {G : DirectedMixedGraph V} (hG : G.IsAncestral) :
    G.IsCompatibleOrder (G.minimalOrder hG) :=
  ⟨fun _ _ hij ↦ .single hij, fun i j hij ↦
    ⟨fun h ↦ h.elim (fun heq ↦ G.arc.loopless.irrefl i (heq ▸ hij)) (hG.2 hij.symm),
     fun h ↦ h.elim (fun heq ↦ G.arc.loopless.irrefl j (heq ▸ hij)) (hG.2 hij)⟩⟩
/-- A linear order `lo` on `V` is a *topological order* for `G` if every directed arrow `i → j`
satisfies `lo.lt j i` (parents are strictly larger than children). -/
def IsTopologicalOrder (G : DirectedMixedGraph V) (lo : LinearOrder V) : Prop :=
  ∀ ⦃i j : V⦄, G.arrow i j → lo.lt j i
lemma isTopologicalOrder_def (G : DirectedMixedGraph V) (lo : LinearOrder V) :
    G.IsTopologicalOrder lo = ∀ ⦃i j : V⦄, G.arrow i j → lo.lt j i := rfl
@[simp, grind =] theorem isTopologicalOrder_iff {G : DirectedMixedGraph V} {lo : LinearOrder V} :
    G.IsTopologicalOrder lo ↔ ∀ ⦃i j : V⦄, G.arrow i j → lo.lt j i := .rfl
/-- Along a topological order `lo` of `G`, `i ∈ G.ancestors j` implies `lo.lt j i`. -/
theorem IsTopologicalOrder.lt_of_mem_ancestors {G : DirectedMixedGraph V} {lo : LinearOrder V}
    (hlo : G.IsTopologicalOrder lo) {i j : V} (hij : i ∈ G.ancestors j) : lo.lt j i := by
  induction hij with
  | single harr => exact hlo harr
  | tail _ harr ih => exact @lt_trans V lo.toPreorder _ _ _ (hlo harr) ih
/-- Every finite acyclic directed mixed graph admits a linear topological order in which parents
are strictly larger than children. -/
theorem IsAcyclic.exists_isTopologicalOrder [Finite V] {G : DirectedMixedGraph V}
    (hG : G.IsAcyclic) : ∃ lo : LinearOrder V, G.IsTopologicalOrder lo := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨σ, hσ⟩ := hG.toDigraph.exists_isTopologicalOrdering
  let f : V → (Fin (Fintype.card V))ᵒᵈ := fun v ↦ OrderDual.toDual (σ.symm v)
  refine ⟨LinearOrder.lift' f (OrderDual.toDual.injective.comp σ.symm.injective), fun _ _ hij ↦ ?_⟩
  exact (hG.toDigraph.isTopologicalOrdering_iff_adj_imp_lt.mp hσ) hij
end Orderings

/-! ### 3. Connecting Walks, Collider Paths, and Richardson–Spirtes Moralization -/

section MSeparationAndAugmented
variable {V : Type*}

private def IsInteriorConnecting (G : DirectedMixedGraph V) (C : Set V) {a b : V}
    (w : G.skeleton.Walk a b) : Prop :=
  ∀ k : ℕ, k + 1 < w.length →
    ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∈ G.ancestralHull C) ∧
    (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∉ C)

/-- A walk `w` in `G.skeleton` from `a` to `b` is an *$m$-connecting walk* given `C` if `a ∉ C`,
`b ∉ C`, every interior vertex with arrowheads from both neighbors lies in `G.ancestralHull C`,
and every other interior vertex lies outside `C`. -/
def IsConnectingWalk (G : DirectedMixedGraph V) (C : Set V) {a b : V}
    (w : G.skeleton.Walk a b) : Prop :=
  a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < w.length →
    ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∈ G.ancestralHull C) ∧
    (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
      w.getVert (k + 1) ∉ C)
lemma isConnectingWalk_def (G : DirectedMixedGraph V) (C : Set V) {a b : V}
    (w : G.skeleton.Walk a b) :
    G.IsConnectingWalk C w = (a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < w.length →
      ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        w.getVert (k + 1) ∈ G.ancestralHull C) ∧
      (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        w.getVert (k + 1) ∉ C)) := rfl
@[simp, grind =] theorem isConnectingWalk_iff {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} :
    G.IsConnectingWalk C w ↔ a ∉ C ∧ b ∉ C ∧ ∀ k : ℕ, k + 1 < w.length →
      ((G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        w.getVert (k + 1) ∈ G.ancestralHull C) ∧
      (¬ (G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
          G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) →
        w.getVert (k + 1) ∉ C) := .rfl
/-- An *$m$-connecting path* given `C` in `G` is a vertex-simple connecting walk (`p.IsPath`). -/
def IsConnectingPath (G : DirectedMixedGraph V) (C : Set V) {a b : V}
    (p : G.skeleton.Walk a b) : Prop := p.IsPath ∧ G.IsConnectingWalk C p
lemma isConnectingPath_def (G : DirectedMixedGraph V) (C : Set V) {a b : V}
    (p : G.skeleton.Walk a b) : G.IsConnectingPath C p = (p.IsPath ∧ G.IsConnectingWalk C p) := rfl
@[simp, grind =] theorem isConnectingPath_iff {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {p : G.skeleton.Walk a b} : G.IsConnectingPath C p ↔ p.IsPath ∧ G.IsConnectingWalk C p := .rfl
/-- Richardson–Spirtes *$m$-separation*: vertex sets `A` and `B` are $m$-separated given `C` in
`G` if no simple path `p` in `G.skeleton` from `a ∈ A` to `b ∈ B` is an $m$-connecting walk given
`C`. -/
def MSeparated (G : DirectedMixedGraph V) (A B C : Set V) : Prop :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ p : G.skeleton.Walk a b, p.IsPath → ¬ G.IsConnectingWalk C p
lemma mSeparated_def (G : DirectedMixedGraph V) (A B C : Set V) :
    G.MSeparated A B C = (∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B →
      ∀ p : G.skeleton.Walk a b, p.IsPath → ¬ G.IsConnectingWalk C p) := rfl
@[simp, grind =] theorem mSeparated_iff {G : DirectedMixedGraph V} {A B C : Set V} :
    G.MSeparated A B C ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B →
      ∀ p : G.skeleton.Walk a b, p.IsPath → ¬ G.IsConnectingWalk C p := .rfl

private lemma IsInteriorConnecting.reverse {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw : G.IsInteriorConnecting C w) :
    G.IsInteriorConnecting C w.reverse := by
  intro k hk; rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : w.reverse.getVert k = w.getVert (w.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : w.reverse.getVert (k + 1) = w.getVert (w.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse w (k + 2)]
  obtain ⟨hcol, hnon⟩ := hw (w.length - (k + 2)) (by omega)
  exact ⟨fun h ↦ hcol ⟨h.2, h.1⟩, fun h ↦ hnon fun hc ↦ h ⟨hc.2, hc.1⟩⟩
/-- Reversing an $m$-connecting walk given `C` preserves `IsConnectingWalk`. -/
theorem IsConnectingWalk.reverse {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw : G.IsConnectingWalk C w) : G.IsConnectingWalk C w.reverse :=
  ⟨hw.2.1, hw.1, IsInteriorConnecting.reverse hw.2.2⟩
/-- Reversing an $m$-connecting path given `C` preserves `IsConnectingPath`. -/
theorem IsConnectingPath.reverse {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {p : G.skeleton.Walk a b} (hp : G.IsConnectingPath C p) : G.IsConnectingPath C p.reverse :=
  ⟨hp.1.reverse, hp.2.reverse⟩
/-- Symmetry of `MSeparated` in its first two arguments. -/
@[symm] theorem MSeparated.symm {G : DirectedMixedGraph V} {A B C : Set V}
    (h : G.MSeparated A B C) : G.MSeparated B A C :=
  fun _ hb _ ha p hp hconn ↦ h ha hb p.reverse hp.reverse hconn.reverse
/-- Left monotonicity of `MSeparated`. -/
theorem MSeparated.mono_left {G : DirectedMixedGraph V} {A A' B C : Set V} (hA : A' ⊆ A)
    (h : G.MSeparated A B C) : G.MSeparated A' B C := fun _ ha _ hb p hp ↦ h (hA ha) hb p hp
/-- Right monotonicity of `MSeparated`. -/
theorem MSeparated.mono_right {G : DirectedMixedGraph V} {A B B' C : Set V} (hB : B' ⊆ B)
    (h : G.MSeparated A B C) : G.MSeparated A B' C := fun _ ha _ hb p hp ↦ h ha (hB hb) p hp

private lemma IsInteriorConnecting.take {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw : G.IsInteriorConnecting C w) (i : ℕ) :
    G.IsInteriorConnecting C (w.take i) := by
  intro k hk; rw [SimpleGraph.Walk.take_length] at hk
  have hkw : k + 1 < w.length := lt_of_lt_of_le hk (Nat.min_le_right _ _)
  simp only [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : k ≤ i),
    Nat.min_eq_right (by omega : k + 1 ≤ i), Nat.min_eq_right (by omega : k + 2 ≤ i)]
  exact hw k hkw

private lemma IsInteriorConnecting.drop {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw : G.IsInteriorConnecting C w) (j : ℕ) :
    G.IsInteriorConnecting C (w.drop j) := by
  intro k hk; rw [SimpleGraph.Walk.drop_length] at hk
  simp only [SimpleGraph.Walk.drop_getVert, show j + (k + 1) = j + k + 1 by omega,
    show j + (k + 2) = j + k + 2 by omega]
  exact hw (j + k) (by omega)

private lemma IsInteriorConnecting.copy {G : DirectedMixedGraph V} {C : Set V} {a b a' b' : V}
    {w : G.skeleton.Walk a b} (hw : G.IsInteriorConnecting C w) (ha : a = a') (hb : b = b') :
    G.IsInteriorConnecting C (w.copy ha hb) := by subst ha hb; exact hw

private lemma getVert_append_left {H : SimpleGraph V} {a x b : V} (p : H.Walk a x) (q : H.Walk x b)
    {i : ℕ} (hi : i ≤ p.length) : (p.append q).getVert i = p.getVert i := by
  simp only [SimpleGraph.Walk.getVert_append', hi, ↓reduceIte]

private lemma getVert_append_right {H : SimpleGraph V} {a x b : V} (p : H.Walk a x) (q : H.Walk x b)
    {i : ℕ} (hi : p.length ≤ i) : (p.append q).getVert i = q.getVert (i - p.length) := by
  have hnot : ¬ i < p.length := not_lt_of_ge hi
  simp only [SimpleGraph.Walk.getVert_append, hnot, ↓reduceIte]

private lemma isInteriorConnecting_append {G : DirectedMixedGraph V} {C : Set V} {a x b : V}
    {p : G.skeleton.Walk a x} {q : G.skeleton.Walk x b}
    (hp : G.IsInteriorConnecting C p) (hq : G.IsInteriorConnecting C q)
    (hmid : 0 < p.length → 0 < q.length →
      ((G.HasHead (p.getVert (p.length - 1)) x ∧ G.HasHead (q.getVert 1) x) →
        x ∈ G.ancestralHull C) ∧
      (¬ (G.HasHead (p.getVert (p.length - 1)) x ∧ G.HasHead (q.getVert 1) x) → x ∉ C)) :
    G.IsInteriorConnecting C (p.append q) := by
  intro k hk; rw [SimpleGraph.Walk.length_append] at hk
  rcases lt_trichotomy (k + 1) p.length with hlt | heq | hgt
  · rw [getVert_append_left p q (by omega), getVert_append_left p q (by omega),
      getVert_append_left p q (by omega)]; exact hp k hlt
  · have h0 : (p.append q).getVert k = p.getVert (p.length - 1) := by
      rw [show k = p.length - 1 by omega, getVert_append_left p q (by omega)]
    have h1 : (p.append q).getVert (k + 1) = x := by
      rw [heq, getVert_append_left p q le_rfl, SimpleGraph.Walk.getVert_length]
    have h2 : (p.append q).getVert (k + 2) = q.getVert 1 := by
      rw [show k + 2 = p.length + 1 by omega, getVert_append_right p q (by omega),
        Nat.add_sub_cancel_left]
    rw [h0, h1, h2]; exact hmid (by omega) (by omega)
  · let j := k - p.length
    have h1 : (p.append q).getVert (k + 1) = q.getVert (j + 1) := by
      rw [getVert_append_right p q (by omega)]; congr 1; omega
    have h2 : (p.append q).getVert (k + 2) = q.getVert (j + 2) := by
      rw [getVert_append_right p q (by omega)]; congr 1; omega
    rw [getVert_append_right p q (by omega), h1, h2]; exact hq j (by omega)

private lemma exists_lt_getVert_eq_of_not_isPath {H : SimpleGraph V} {a b : V} {p : H.Walk a b}
    (hnot : ¬ p.IsPath) : ∃ i j : ℕ, i < j ∧ j ≤ p.length ∧ p.getVert i = p.getVert j := by
  by_contra hno; push Not at hno; rw [SimpleGraph.Walk.isPath_def] at hnot
  refine hnot (List.nodup_iff_injective_get.mpr fun ⟨i, hi⟩ ⟨j, hj⟩ heq ↦ ?_)
  simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
  have hi' : i ≤ p.length := by have := p.length_support; omega
  have hj' : j ≤ p.length := by have := p.length_support; omega
  rcases lt_trichotomy i j with hlt | rfl | hgt
  exacts [(hno i j hlt hj' heq).elim, rfl, (hno j i hgt hi' heq.symm).elim]

private lemma head_propagation_between {G : DirectedMixedGraph V} {C : Set V} {a b : V}
    {w : G.skeleton.Walk a b} (hw : G.IsInteriorConnecting C w) :
    ∀ d : ℕ, ∀ s j : ℕ, j - s = d → 0 < s → s < j → j ≤ w.length →
      G.HasHead (w.getVert (s - 1)) (w.getVert s) →
      (TransGen G.arrow (w.getVert s) (w.getVert j) ∨
        (ReflTransGen G.arrow (w.getVert s) (w.getVert (j - 1)) ∧
          G.HasHead (w.getVert (j - 1)) (w.getVert j))) ∨
      w.getVert s ∈ G.ancestralHull C
  | 0, _, _, hd, _, hsj, _, _ => by omega
  | d + 1, s, j, hd, hs, hsj, hj, hprev => by
    have hadj := w.adj_getVert_succ (lt_of_lt_of_le hsj hj)
    by_cases hbwd : G.HasHead (w.getVert (s + 1)) (w.getVert s)
    · have hcol := (hw (s - 1) (by omega)).1
      rw [show s - 1 + 1 = s by omega, show s - 1 + 2 = s + 1 by omega] at hcol
      exact .inr (hcol ⟨hprev, hbwd⟩)
    · have hfwd : G.arrow (w.getVert s) (w.getVert (s + 1)) :=
        arrow_of_skeleton_adj_of_not_hasHead hadj.symm hbwd
      rcases eq_or_lt_of_le (by omega : s + 1 ≤ j) with heq | hlt
      · exact .inl (.inl (.single (heq ▸ hfwd)))
      · rcases head_propagation_between hw d (s + 1) j (by omega) (by omega) hlt hj
          (by simpa using (Or.inl hfwd : G.HasHead _ _)) with (htr | ⟨hrtg, hlast⟩) | hanc
        exacts [.inl (.inl (.head hfwd htr)), .inl (.inr ⟨.head hfwd hrtg, hlast⟩),
          .inr (mem_ancestralHull_of_arrow hfwd hanc)]

/-- **Loop erasure of $m$-connecting walks (pointwise form)**: in an ancestral graph `G`, every
$m$-connecting walk given `C` from `a` to `b` can be loop-erased to an $m$-connecting path given
`C` from `a` to `b`. -/
theorem IsAncestral.exists_isConnectingPath_of_isConnectingWalk {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {C : Set V} {a b : V} {w : G.skeleton.Walk a b}
    (hw : G.IsConnectingWalk C w) : ∃ p : G.skeleton.Walk a b, G.IsConnectingPath C p := by
  suffices ∀ n : ℕ, ∀ (w : G.skeleton.Walk a b), w.length = n →
      G.IsConnectingWalk C w → ∃ p : G.skeleton.Walk a b, G.IsConnectingPath C p from
    this w.length w rfl hw
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    by_cases hpath : w.IsPath
    · exact ⟨w, hpath, hw⟩
    obtain ⟨i, j, hij, hjle, hxeq⟩ := exists_lt_getVert_eq_of_not_isPath hpath
    let q_right : G.skeleton.Walk (w.getVert i) b := (w.drop j).copy hxeq.symm rfl
    let w' : G.skeleton.Walk a b := (w.take i).append q_right
    have hw'_len : w'.length < n := by
      simp only [w', q_right, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy,
        SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]; omega
    refine ih w'.length hw'_len w' rfl ⟨hw.1, hw.2.1, ?_⟩
    refine isInteriorConnecting_append (IsInteriorConnecting.take hw.2.2 i)
      (IsInteriorConnecting.copy (IsInteriorConnecting.drop hw.2.2 j) hxeq.symm rfl)
      fun hpos_l hpos_r ↦ ?_
    simp only [SimpleGraph.Walk.take_length, q_right, SimpleGraph.Walk.length_copy,
      SimpleGraph.Walk.drop_length] at hpos_l hpos_r
    have hleft_v : (w.take i).getVert ((w.take i).length - 1) = w.getVert (i - 1) := by
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega : i ≤ w.length),
        SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i - 1 ≤ i)]
    have hright_v : q_right.getVert 1 = w.getVert (j + 1) := by
      simp [q_right, SimpleGraph.Walk.drop_getVert]
    rw [hleft_v, hright_v]
    refine ⟨fun ⟨hin_l, _⟩ ↦ ?_, fun hnot_col ↦ ?_⟩
    · rcases head_propagation_between hw.2.2 (j - i) i j rfl (by omega) hij hjle hin_l with
        (htr | ⟨hrtg, hlast⟩) | hanc
      · exact (hG.1 (w.getVert i) (hxeq ▸ htr)).elim
      · rw [← hxeq] at hlast
        rcases reflTransGen_iff_eq_or_transGen.mp hrtg with heq_last | htr_last
        exacts [(hlast.ne heq_last).elim, (hG.not_mem_ancestors_of_hasHead hlast htr_last).elim]
      · exact hanc
    · by_cases hin_l : G.HasHead (w.getVert (i - 1)) (w.getVert i)
      · have hnon := (hw.2.2 (j - 1) (by omega)).2
        rw [show j - 1 + 1 = j by omega, show j - 1 + 2 = j + 1 by omega] at hnon
        exact hxeq ▸ hnon fun hc ↦ hnot_col ⟨hin_l, hxeq ▸ hc.2⟩
      · have hnon := (hw.2.2 (i - 1) (by omega)).2
        rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hnon
        exact hnon fun hc ↦ hin_l hc.1

/-- **Loop erasure equivalence**: in an ancestral graph `G`, an $m$-connecting path given `C`
between `A` and `B` exists if and only if an $m$-connecting walk given `C` between `A` and `B`
exists. -/
theorem IsAncestral.exists_isConnectingPath_iff_exists_isConnectingWalk {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {A B C : Set V} :
    (∃ a ∈ A, ∃ b ∈ B, ∃ p : G.skeleton.Walk a b, G.IsConnectingPath C p) ↔
      (∃ a ∈ A, ∃ b ∈ B, ∃ w : G.skeleton.Walk a b, G.IsConnectingWalk C w) :=
  ⟨fun ⟨a, ha, b, hb, p, hp⟩ ↦ ⟨a, ha, b, hb, p, hp.2⟩, fun ⟨a, ha, b, hb, _, hw⟩ ↦
    let ⟨p, hp⟩ := hG.exists_isConnectingPath_of_isConnectingWalk hw; ⟨a, ha, b, hb, p, hp⟩⟩

/-- Walk characterization of `MSeparated` in an ancestral graph. -/
theorem IsAncestral.mSeparated_iff_forall_not_isConnectingWalk {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {A B C : Set V} :
    G.MSeparated A B C ↔
      ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → ∀ w : G.skeleton.Walk a b, ¬ G.IsConnectingWalk C w :=
  ⟨fun h _ ha _ hb _ hw ↦
    let ⟨p, hp⟩ := hG.exists_isConnectingPath_of_isConnectingWalk hw; h ha hb p hp.1 hp.2,
    fun h _ ha _ hb p _ hp ↦ h ha hb p hp⟩

/-- A walk `w` in `G.skeleton` is a *collider walk* if it has length `≥ 1` and every interior
vertex receives arrowheads from both neighbors along `w`. -/
def IsColliderWalk (G : DirectedMixedGraph V) {u v : V} (w : G.skeleton.Walk u v) : Prop :=
  1 ≤ w.length ∧ ∀ k : ℕ, k + 1 < w.length →
    G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧ G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))
lemma isColliderWalk_def (G : DirectedMixedGraph V) {u v : V} (w : G.skeleton.Walk u v) :
    G.IsColliderWalk w = (1 ≤ w.length ∧ ∀ k : ℕ, k + 1 < w.length →
      G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1))) := rfl
@[simp, grind =] theorem isColliderWalk_iff {G : DirectedMixedGraph V} {u v : V}
    {w : G.skeleton.Walk u v} :
    G.IsColliderWalk w ↔ 1 ≤ w.length ∧ ∀ k : ℕ, k + 1 < w.length →
      G.HasHead (w.getVert k) (w.getVert (k + 1)) ∧
        G.HasHead (w.getVert (k + 2)) (w.getVert (k + 1)) := .rfl
/-- A *collider path* in `G` is a vertex-simple collider walk (`p.IsPath ∧ G.IsColliderWalk p`). -/
def IsColliderPath (G : DirectedMixedGraph V) {u v : V} (p : G.skeleton.Walk u v) : Prop :=
  p.IsPath ∧ G.IsColliderWalk p
lemma isColliderPath_def (G : DirectedMixedGraph V) {u v : V} (p : G.skeleton.Walk u v) :
    G.IsColliderPath p = (p.IsPath ∧ G.IsColliderWalk p) := rfl
@[simp, grind =] theorem isColliderPath_iff {G : DirectedMixedGraph V} {u v : V}
    {p : G.skeleton.Walk u v} : G.IsColliderPath p ↔ p.IsPath ∧ G.IsColliderWalk p := .rfl
/-- Reversing a collider walk yields a collider walk. -/
theorem IsColliderWalk.reverse {G : DirectedMixedGraph V} {u v : V} {w : G.skeleton.Walk u v}
    (hw : G.IsColliderWalk w) : G.IsColliderWalk w.reverse := by
  refine ⟨by simpa using hw.1, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_reverse] at hk
  have h0 : w.reverse.getVert k = w.getVert (w.length - (k + 2) + 2) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  have h1 : w.reverse.getVert (k + 1) = w.getVert (w.length - (k + 2) + 1) := by
    rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
  rw [h0, h1, SimpleGraph.Walk.getVert_reverse w (k + 2)]
  exact (hw.2 (w.length - (k + 2)) (by omega)).symm
/-- Reversing a collider path yields a collider path. -/
theorem IsColliderPath.reverse {G : DirectedMixedGraph V} {u v : V} {p : G.skeleton.Walk u v}
    (hp : G.IsColliderPath p) : G.IsColliderPath p.reverse := ⟨hp.1.reverse, hp.2.reverse⟩
/-- Every skeleton edge `G.skeleton.Adj u v` defines a length-1 collider path `hadj.toWalk`. -/
theorem isColliderPath_toWalk {G : DirectedMixedGraph V} {u v : V} (hadj : G.skeleton.Adj u v) :
    G.IsColliderPath hadj.toWalk :=
  ⟨SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hadj.ne]), le_rfl,
    fun _ hk ↦ by simp at hk⟩
/-- On any collider walk `w` of length `≥ 2`, every interior edge `1 ≤ k`, `k + 1 < w.length` is a
bidirected arc in `G`. -/
theorem IsColliderWalk.arc_of_interior {G : DirectedMixedGraph V} {u v : V}
    {w : G.skeleton.Walk u v} (hw : G.IsColliderWalk w) {k : ℕ} (hk1 : 1 ≤ k)
    (hk2 : k + 1 < w.length) : G.arc.Adj (w.getVert k) (w.getVert (k + 1)) := by
  have hh1 : G.HasHead (w.getVert (k + 1)) (w.getVert k) := by
    have hc := (hw.2 (k - 1) (by omega)).2
    rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hc
  exact ((hw.2 k hk2).1).elim (fun harr ↦ (not_hasHead_of_arrow harr hh1).elim) id
/-- Richardson's *augmented graph* `G.augmentedGraph`, an undirected simple graph joining distinct
vertices `u ≠ v` whenever there exists a collider path between `u` and `v` in `G`. -/
def augmentedGraph (G : DirectedMixedGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ p : G.skeleton.Walk u v, G.IsColliderPath p
  symm := ⟨fun _ _ ⟨hne, p, hp⟩ ↦ ⟨hne.symm, p.reverse, hp.reverse⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
lemma augmentedGraph_def (G : DirectedMixedGraph V) :
    G.augmentedGraph.Adj = fun u v ↦ u ≠ v ∧ ∃ p : G.skeleton.Walk u v, G.IsColliderPath p := rfl
@[simp, grind =] theorem augmentedGraph_adj (G : DirectedMixedGraph V) (u v : V) :
    G.augmentedGraph.Adj u v ↔ u ≠ v ∧ ∃ p : G.skeleton.Walk u v, G.IsColliderPath p := .rfl
/-- `G.skeleton` is a spanning subgraph of `G.augmentedGraph`. -/
theorem skeleton_le_augmentedGraph (G : DirectedMixedGraph V) : G.skeleton ≤ G.augmentedGraph :=
  fun _ _ hadj ↦ ⟨hadj.ne, hadj.toWalk, isColliderPath_toWalk hadj⟩
/-- Monotonicity of `augmentedGraph` along induced subgraphs. -/
theorem augmentedGraph_induce_mono {G : DirectedMixedGraph V} {A B : Set V} (hAB : A ⊆ B)
    {u v : A} (hadj : (G.induce A).augmentedGraph.Adj u v) :
    (G.induce B).augmentedGraph.Adj ⟨u.1, hAB u.2⟩ ⟨v.1, hAB v.2⟩ := by
  rcases hadj with ⟨hne, p, hp_path, hp_len, hp_col⟩
  let φ : (G.induce A).skeleton →g (G.induce B).skeleton := ⟨fun x ↦ ⟨x.1, hAB x.2⟩, fun h ↦ h⟩
  have hφ_inj : Injective φ := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : B → V) h)
  refine ⟨fun h ↦ hne (Subtype.ext (congrArg (Subtype.val : B → V) h)), p.map φ,
    hp_path.map hφ_inj, by simpa using hp_len, fun k hk ↦ ?_⟩
  rw [SimpleGraph.Walk.length_map] at hk; simp only [SimpleGraph.Walk.getVert_map]
  exact hp_col k hk

private def IsForwardWalk (G : DirectedMixedGraph V) {u v : V} (δ : G.skeleton.Walk u v) : Prop :=
  ∀ k < δ.length, G.arrow (δ.getVert k) (δ.getVert (k + 1))

private lemma isForwardWalk_cons {G : DirectedMixedGraph V} {u v w : V} (huv : G.arrow u v)
    {δ : G.skeleton.Walk v w} (hδ : G.IsForwardWalk δ) :
    G.IsForwardWalk (.cons (G.skeleton_adj u v |>.mpr (.inl huv)) δ) := by
  intro k hk; change k < δ.length + 1 at hk
  cases k with | zero => simpa using huv | succ k' => exact hδ k' (by omega)

private lemma isInteriorConnecting_of_isForwardWalk {G : DirectedMixedGraph V} {C : Set V}
    {u v : V} {δ : G.skeleton.Walk u v} (hδ : G.IsForwardWalk δ)
    (hnoC : ∀ x ∈ δ.support, x ∉ C) : G.IsInteriorConnecting C δ :=
  fun k hk ↦ ⟨fun hc ↦ (not_hasHead_of_arrow (hδ (k + 1) hk) hc.2).elim,
    fun _ ↦ hnoC _ (SimpleGraph.Walk.getVert_mem_support _ _)⟩

private lemma isInteriorConnecting_append_forward {G : DirectedMixedGraph V} {C : Set V}
    {a x b : V} {p : G.skeleton.Walk a x} {δ : G.skeleton.Walk x b}
    (hp : G.IsInteriorConnecting C p) (hδ : G.IsForwardWalk δ) (hnoC : ∀ z ∈ δ.support, z ∉ C) :
    G.IsInteriorConnecting C (p.append δ) := by
  refine isInteriorConnecting_append hp (isInteriorConnecting_of_isForwardWalk hδ hnoC)
    fun _ hpos ↦ ?_
  have hstep : G.arrow x (δ.getVert 1) := by simpa using hδ 0 hpos
  exact ⟨fun hc ↦ (not_hasHead_of_arrow hstep hc.2).elim, fun _ ↦ hnoC x δ.start_mem_support⟩

private lemma isInteriorConnecting_reverse_forward_append {G : DirectedMixedGraph V} {C : Set V}
    {a x b : V} {δ : G.skeleton.Walk x a} {q : G.skeleton.Walk x b}
    (hδ : G.IsForwardWalk δ) (hnoC : ∀ z ∈ δ.support, z ∉ C) (hq : G.IsInteriorConnecting C q) :
    G.IsInteriorConnecting C (δ.reverse.append q) := by
  refine isInteriorConnecting_append
    (IsInteriorConnecting.reverse (isInteriorConnecting_of_isForwardWalk hδ hnoC)) hq
    fun hpos _ ↦ ?_
  rw [SimpleGraph.Walk.length_reverse] at hpos
  have hstep : G.arrow x (δ.getVert 1) := by simpa using hδ 0 hpos
  rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.getVert_reverse,
    show δ.length - (δ.length - 1) = 1 by omega]
  exact ⟨fun hc ↦ (not_hasHead_of_arrow hstep hc.1).elim, fun _ ↦ hnoC x δ.start_mem_support⟩

private lemma exists_cAvoidingForward_of_mem_ancestralHull {G : DirectedMixedGraph V}
    {C S : Set V} {u : V} (huS : u ∈ G.ancestralHull S) (huC : u ∉ G.ancestralHull C) :
    ∃ s ∈ S, ∃ δ : G.skeleton.Walk u s, G.IsForwardWalk δ ∧ ∀ x ∈ δ.support, x ∉ C := by
  rw [ancestralHull_eq_ancestralClosure] at huS; obtain ⟨s, hsS, hus⟩ := huS
  induction hus using ReflTransGen.head_induction_on with
  | refl =>
    have hsC : s ∉ C := fun h ↦ huC (G.subset_ancestralHull C h)
    exact ⟨s, hsS, .nil, fun _ hk ↦ (Nat.not_lt_zero _ hk).elim, by simp [hsC]⟩
  | @head x y hxy _ ih =>
    have hxC : x ∉ C := fun h ↦ huC (G.subset_ancestralHull C h)
    obtain ⟨s, hs, δ, hδ, hnoC⟩ := ih fun hy ↦ huC (mem_ancestralHull_of_arrow hxy hy)
    refine ⟨s, hs, .cons (G.skeleton_adj x y |>.mpr (.inl hxy)) δ,
      isForwardWalk_cons hxy hδ, fun z hz ↦ ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ hxC) (hnoC z)

private lemma connectingWalk_right_mem_ancestralHull {G : DirectedMixedGraph V} {A B C : Set V}
    {a b : V} (hb : b ∈ B) {γ : G.skeleton.Walk a b} (hγ : G.IsInteriorConnecting C γ) :
    ∀ d : ℕ, ∀ j : ℕ, γ.length - j = d → j < γ.length →
      ¬ G.HasHead (γ.getVert (j + 1)) (γ.getVert j) →
      γ.getVert j ∈ G.ancestralHull (A ∪ B ∪ C)
  | 0, _, hd, hj, _ => by omega
  | d + 1, j, hd, hj, hnh => by
    have hfwd := arrow_of_skeleton_adj_of_not_hasHead (γ.adj_getVert_succ hj).symm hnh
    rcases eq_or_lt_of_le (by omega : j + 1 ≤ γ.length) with heq | hlt
    · have hbU : γ.getVert (j + 1) ∈ G.ancestralHull (A ∪ B ∪ C) := by
        rw [heq, SimpleGraph.Walk.getVert_length]
        exact G.subset_ancestralHull _ (Or.inl (Or.inr hb))
      exact mem_ancestralHull_of_arrow hfwd hbU
    · by_cases hbwd2 : G.HasHead (γ.getVert (j + 2)) (γ.getVert (j + 1))
      · exact mem_ancestralHull_of_arrow hfwd
          (ancestralHull_mono Set.subset_union_right ((hγ j hlt).1 ⟨.inl hfwd, hbwd2⟩))
      · exact mem_ancestralHull_of_arrow hfwd
          (connectingWalk_right_mem_ancestralHull hb hγ d (j + 1) (by omega) hlt hbwd2)

private lemma connectingWalk_getVert_mem_ancestralHull {G : DirectedMixedGraph V} {A B C : Set V}
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) {γ : G.skeleton.Walk a b} (hγ : G.IsConnectingWalk C γ)
    (i : ℕ) (hi : i ≤ γ.length) : γ.getVert i ∈ G.ancestralHull (A ∪ B ∪ C) := by
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · simpa using G.subset_ancestralHull (A ∪ B ∪ C) (Or.inl (Or.inl ha))
  rcases eq_or_lt_of_le hi with rfl | hilt
  · simpa using G.subset_ancestralHull (A ∪ B ∪ C) (Or.inl (Or.inr hb))
  by_cases hr : ¬ G.HasHead (γ.getVert (i + 1)) (γ.getVert i)
  · exact connectingWalk_right_mem_ancestralHull hb hγ.2.2 (γ.length - i) i rfl hilt hr
  push Not at hr
  by_cases hl : ¬ G.HasHead (γ.getVert (i - 1)) (γ.getVert i)
  · have hrev_nh :
        ¬ G.HasHead (γ.reverse.getVert (γ.length - i + 1)) (γ.reverse.getVert (γ.length - i)) := by
      rw [SimpleGraph.Walk.getVert_reverse, SimpleGraph.Walk.getVert_reverse,
        Nat.sub_sub_self hi, show γ.length - (γ.length - i + 1) = i - 1 by omega]; exact hl
    have hmem := connectingWalk_right_mem_ancestralHull (A := B) (B := A) (C := C) ha
      hγ.reverse.2.2 i (γ.length - i) (by rw [SimpleGraph.Walk.length_reverse]; omega)
      (by rw [SimpleGraph.Walk.length_reverse]; omega) hrev_nh
    rw [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self hi] at hmem
    refine ancestralHull_mono (fun x hx ↦ ?_) hmem
    rcases hx with (hxB | hxA) | hxC
    exacts [Or.inl (Or.inr hxB), Or.inl (Or.inl hxA), Or.inr hxC]
  push Not at hl
  have hcol := (hγ.2.2 (i - 1) (by omega)).1
  rw [show i - 1 + 1 = i by omega, show i - 1 + 2 = i + 1 by omega] at hcol
  exact ancestralHull_mono Set.subset_union_right (hcol ⟨hl, hr⟩)

private lemma path_getVert_ne {H : SimpleGraph V} {a b : V} {p : H.Walk a b} (hp : p.IsPath)
    {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length) (hne : i ≠ j) :
    p.getVert i ≠ p.getVert j := fun heq ↦
  hne (hp.getVert_injOn (by rw [Set.mem_ofPred_eq]; exact hi)
    (by rw [Set.mem_ofPred_eq]; exact hj) heq)

private lemma lift_subpath_induce {G : DirectedMixedGraph V} {U : Set V} {a b : V}
    (γ : G.skeleton.Walk a b) (hγ_path : γ.IsPath) (hvertU : ∀ k ≤ γ.length, γ.getVert k ∈ U)
    {i j : ℕ} (hij : i < j) (hj : j ≤ γ.length)
    (hcol : ∀ k, i < k → k < j →
      G.HasHead (γ.getVert (k - 1)) (γ.getVert k) ∧ G.HasHead (γ.getVert (k + 1)) (γ.getVert k)) :
    (G.induce U).augmentedGraph.Adj ⟨γ.getVert i, hvertU i (le_trans (le_of_lt hij) hj)⟩
      ⟨γ.getVert j, hvertU j hj⟩ := by
  have hne : (⟨γ.getVert i, hvertU i (le_trans (le_of_lt hij) hj)⟩ : U) ≠
      ⟨γ.getVert j, hvertU j hj⟩ := fun heq ↦
    path_getVert_ne hγ_path (le_trans (le_of_lt hij) hj) hj hij.ne (congrArg Subtype.val heq)
  refine ⟨hne, ?_⟩
  have hbuild : ∀ d : ℕ, ∀ s : ℕ, j - s = d → ∀ (hsj : s ≤ j),
      ∃ q : (G.induce U).skeleton.Walk ⟨γ.getVert s, hvertU s (le_trans hsj hj)⟩
          ⟨γ.getVert j, hvertU j hj⟩,
        q.length = j - s ∧ ∀ m ≤ j - s, (q.getVert m).1 = γ.getVert (s + m) := by
    intro d; induction d with
    | zero =>
      intro s hd hsj; obtain rfl : s = j := by omega
      exact ⟨.nil, by simp, fun m hm ↦ by cases m with | zero => rfl | succ => omega⟩
    | succ d ih =>
      intro s hd hsj; have hslt : s < j := by omega
      obtain ⟨q', hq'_len, hq'_vert⟩ := ih (s + 1) (by omega) (Nat.succ_le_of_lt hslt)
      have hadj : (G.induce U).skeleton.Adj ⟨γ.getVert s, hvertU s (le_trans hsj hj)⟩
          ⟨γ.getVert (s + 1), hvertU (s + 1) (le_trans (Nat.succ_le_of_lt hslt) hj)⟩ :=
        γ.adj_getVert_succ (lt_of_lt_of_le hslt hj)
      refine ⟨.cons hadj q', by simp [hq'_len]; omega, fun m hm ↦ ?_⟩
      cases m with
      | zero => simp
      | succ m' => simp only [SimpleGraph.Walk.getVert_cons_succ]; rw [hq'_vert m' (by omega)]
                   congr 1; omega
  obtain ⟨q, hq_len, hq_vert⟩ := hbuild (j - i) i rfl (le_of_lt hij)
  have hq_path : q.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, List.nodup_iff_injective_get]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    simp only [List.get_eq_getElem, SimpleGraph.Walk.support_getElem_eq_getVert] at heq
    have hm₁' : m₁ ≤ j - i := by have := q.length_support; omega
    have hm₂' : m₂ ≤ j - i := by have := q.length_support; omega
    have hv : γ.getVert (i + m₁) = γ.getVert (i + m₂) := by
      rw [← hq_vert m₁ hm₁', ← hq_vert m₂ hm₂', congrArg Subtype.val heq]
    have hinj := hγ_path.getVert_injOn (by rw [Set.mem_ofPred_eq]; omega)
      (by rw [Set.mem_ofPred_eq]; omega) hv
    exact Fin.ext (by omega : m₁ = m₂)
  refine ⟨q, hq_path, by omega, fun k hk ↦ ?_⟩; rw [hq_len] at hk
  simp only [induce_hasHead, hq_vert k (by omega), hq_vert (k + 1) (by omega),
    hq_vert (k + 2) (by omega)]
  simpa [Nat.add_assoc] using hcol (i + k + 1) (by omega) (by omega)

private lemma exists_augmentedWalk_avoiding_of_isConnectingPath {G : DirectedMixedGraph V}
    {A B C : Set V} {a b : V} (ha : a ∈ A) (hb : b ∈ B) {γ : G.skeleton.Walk a b}
    (hγ : G.IsConnectingPath C γ) :
    let U := G.ancestralHull (A ∪ B ∪ C)
    ∃ (haU : a ∈ U) (hbU : b ∈ U) (w : (G.induce U).augmentedGraph.Walk ⟨a, haU⟩ ⟨b, hbU⟩),
      ∀ u ∈ w.support, u.1 ∉ C := by
  intro U
  have hvertU : ∀ k ≤ γ.length, γ.getVert k ∈ U :=
    connectingWalk_getVert_mem_ancestralHull ha hb hγ.2
  let uVert : (k : ℕ) → k ≤ γ.length → U := fun k hk ↦ ⟨γ.getVert k, hvertU k hk⟩
  have hrec : ∀ d : ℕ, ∀ i : ℕ, (hi : i ≤ γ.length) → γ.length - i = d → γ.getVert i ∉ C →
      ∃ w : (G.induce U).augmentedGraph.Walk (uVert i hi) (uVert γ.length le_rfl),
        ∀ u ∈ w.support, u.1 ∉ C := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hd hiC
      rcases eq_or_lt_of_le hi with rfl | hilt
      · exact ⟨.nil, by simp [uVert, hγ.2.2.1]⟩
      classical
      have hex_next : ∃ j : ℕ, i < j ∧ j ≤ γ.length ∧ γ.getVert j ∉ C :=
        ⟨γ.length, hilt, le_rfl, by simpa using hγ.2.2.1⟩
      let j := Nat.find hex_next
      obtain ⟨hij, hjle, hjnotC⟩ := Nat.find_spec hex_next
      have hcol_sub : ∀ k, i < k → k < j →
          G.HasHead (γ.getVert (k - 1)) (γ.getVert k) ∧
            G.HasHead (γ.getVert (k + 1)) (γ.getVert k) := fun k hik hkj ↦ by
        have hkC : γ.getVert k ∈ C := by
          by_contra hkC; exact Nat.find_min hex_next hkj ⟨hik, le_trans (le_of_lt hkj) hjle, hkC⟩
        by_contra hnot
        have hnon := (hγ.2.2.2 (k - 1) (by omega)).2
        rw [show k - 1 + 1 = k by omega, show k - 1 + 2 = k + 1 by omega] at hnon
        exact hnon hnot hkC
      obtain ⟨w', hw'⟩ := ih (γ.length - j) (by omega) j hjle rfl hjnotC
      exact ⟨.cons (lift_subpath_induce γ hγ.1 hvertU hij hjle hcol_sub) w', fun u hu ↦ by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
        exact hu.elim (fun h ↦ h ▸ hiC) (hw' u)⟩
  obtain ⟨w, hw⟩ := hrec γ.length 0 (Nat.zero_le _) (Nat.sub_zero _) (by simpa using hγ.2.1)
  exact ⟨G.subset_ancestralHull _ (Or.inl (Or.inl ha)),
    G.subset_ancestralHull _ (Or.inl (Or.inr hb)),
    w.copy (Subtype.ext γ.getVert_zero) (Subtype.ext γ.getVert_length),
    fun u hu ↦ hw u (by simpa using hu)⟩

private lemma detour_or_glue {G : DirectedMixedGraph V} {A B C : Set V}
    {v : G.ancestralHull (A ∪ B ∪ C)} (hv_noC : v.1 ∉ C) (b₁ : V) (hb₁ : b₁ ∈ B)
    (γR : G.skeleton.Walk v.1 b₁) (hγR : G.IsConnectingWalk C γR) {u : V} (hu_noC : u ∉ C)
    (cL : G.skeleton.Walk u v.1) (hcL_int : G.IsInteriorConnecting C cL) :
    (∃ a' ∈ A, ∃ b' ∈ B, ∃ γ : G.skeleton.Walk a' b', G.IsConnectingWalk C γ) ∨
      (∃ b' ∈ B, ∃ γ : G.skeleton.Walk u b', G.IsConnectingWalk C γ) := by
  by_cases hvC : v.1 ∈ G.ancestralHull C
  · exact .inr ⟨b₁, hb₁, cL.append γR, hu_noC, hγR.2.1,
      isInteriorConnecting_append hcL_int hγR.2.2 fun _ _ ↦ ⟨fun _ ↦ hvC, fun _ ↦ hv_noC⟩⟩
  · by_cases hv_col : G.HasHead (cL.getVert (cL.length - 1)) v.1 ∧ G.HasHead (γR.getVert 1) v.1
    · have hv_mem : v.1 ∈ G.ancestralHull (A ∪ B ∪ C) := v.2
      simp only [ancestralHull_union, Set.mem_union] at hv_mem
      rcases hv_mem with (hvA | hvB) | hvC'
      · obtain ⟨a', ha', δA, hδA_fwd, hδA_noC⟩ :=
          exists_cAvoidingForward_of_mem_ancestralHull hvA hvC
        exact .inl ⟨a', ha', b₁, hb₁, δA.reverse.append γR, hδA_noC a' δA.end_mem_support,
          hγR.2.1, isInteriorConnecting_reverse_forward_append hδA_fwd hδA_noC hγR.2.2⟩
      · obtain ⟨b', hb', δB, hδB_fwd, hδB_noC⟩ :=
          exists_cAvoidingForward_of_mem_ancestralHull hvB hvC
        exact .inr ⟨b', hb', cL.append δB, hu_noC, hδB_noC b' δB.end_mem_support,
          isInteriorConnecting_append_forward hcL_int hδB_fwd hδB_noC⟩
      · exact (hvC hvC').elim
    · exact .inr ⟨b₁, hb₁, cL.append γR, hu_noC, hγR.2.1,
        isInteriorConnecting_append hcL_int hγR.2.2 fun _ _ ↦
          ⟨fun hc ↦ (hv_col hc).elim, fun _ ↦ hv_noC⟩⟩

private lemma map_induceSkeletonHom_getVert {G : DirectedMixedGraph V} {U : Set V} {x y : U}
    (w : (G.induce U).skeleton.Walk x y) (s : ℕ) :
    (w.map (G.induceSkeletonHom U)).getVert s = (w.getVert s).1 := by
  rw [SimpleGraph.Walk.getVert_map, induceSkeletonHom_apply]

private lemma colliderSubwalk_isInteriorConnecting {G : DirectedMixedGraph V} {U C : Set V}
    {x y : U} (c : (G.induce U).skeleton.Walk x y) (hc : (G.induce U).IsColliderWalk c)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ c.length)
    (hmid : ∀ m, i < m → m < j → (c.getVert m).1 ∈ G.ancestralHull C) :
    ∃ seg : G.skeleton.Walk (c.getVert i).1 (c.getVert j).1, G.IsInteriorConnecting C seg := by
  have hti : (c.take j).getVert i = c.getVert i := by
    rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right hij]
  let raw := ((c.take j).drop i).copy hti rfl
  let seg : G.skeleton.Walk (c.getVert i).1 (c.getVert j).1 := raw.map (G.induceSkeletonHom U)
  have hlen : seg.length = j - i := by
    change (raw.map (G.induceSkeletonHom U)).length = j - i
    rw [SimpleGraph.Walk.length_map]; dsimp only [raw]
    rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.drop_length,
      SimpleGraph.Walk.take_length, Nat.min_eq_left hj]
  refine ⟨seg, fun m hm ↦ ?_⟩; rw [hlen] at hm
  have hv : ∀ r ≤ j - i, seg.getVert r = (c.getVert (i + r)).1 := fun r hr ↦ by
    change (raw.map (G.induceSkeletonHom U)).getVert r = (c.getVert (i + r)).1
    rw [map_induceSkeletonHom_getVert]; dsimp only [raw]
    rw [SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.drop_getVert,
      SimpleGraph.Walk.take_getVert, Nat.min_eq_right (by omega : i + r ≤ j)]
  rw [hv m (by omega), hv (m + 1) (by omega), hv (m + 2) (by omega)]
  have hcm : G.HasHead (c.getVert (i + m)).1 (c.getVert (i + (m + 1))).1 ∧
      G.HasHead (c.getVert (i + (m + 2))).1 (c.getVert (i + (m + 1))).1 := by
    simpa [Nat.add_assoc] using hc.2 (i + m) (by omega)
  exact ⟨fun _ ↦ hmid (i + (m + 1)) (by omega) (by omega), fun hnot ↦ (hnot hcm).elim⟩

private lemma exists_connectingWalk_of_augmentedWalk {G : DirectedMixedGraph V}
    {A B C : Set V} {x y : G.ancestralHull (A ∪ B ∪ C)}
    (w : (G.induce (G.ancestralHull (A ∪ B ∪ C))).augmentedGraph.Walk x y)
    (hb : y.1 ∈ B) (hnoC : ∀ u ∈ w.support, u.1 ∉ C) :
    (∃ a' ∈ A, ∃ b' ∈ B, ∃ γ : G.skeleton.Walk a' b', G.IsConnectingWalk C γ) ∨
      (∃ b' ∈ B, ∃ γ : G.skeleton.Walk x.1 b', G.IsConnectingWalk C γ) := by
  induction w with
  | nil =>
    rename_i u
    exact .inr ⟨u.1, hb, .nil, hnoC u (by simp), hnoC u (by simp), fun _ hk ↦ by simp at hk⟩
  | @cons u v _ hadj rest ih =>
    have hu_noC : u.1 ∉ C := hnoC u (SimpleGraph.Walk.start_mem_support _)
    have hv_noC : v.1 ∉ C := hnoC v (List.mem_cons_of_mem u rest.start_mem_support)
    rcases ih hb (fun z hz ↦ hnoC z (List.mem_cons_of_mem u hz)) with hdone | ⟨b₁, hb₁, γR, hγR⟩
    · exact .inl hdone
    obtain ⟨_, c, _, hc_col⟩ := hadj
    by_cases hallC : ∀ k, k + 1 < c.length → (c.getVert (k + 1)).1 ∈ G.ancestralHull C
    · obtain ⟨seg, hseg⟩ := colliderSubwalk_isInteriorConnecting c hc_col (Nat.zero_le c.length)
        le_rfl fun m hm0 hmlt ↦ by
          simpa [show m - 1 + 1 = m by omega] using hallC (m - 1) (by omega)
      exact detour_or_glue hv_noC b₁ hb₁ γR hγR hu_noC
        (seg.copy (congrArg Subtype.val c.getVert_zero) (congrArg Subtype.val c.getVert_length))
        (hseg.copy _ _)
    · push Not at hallC; classical
      by_cases hexB : ∃ k : ℕ, k + 1 < c.length ∧
          (c.getVert (k + 1)).1 ∈ G.ancestralHull B \ G.ancestralHull C
      · let k₁ := Nat.find hexB
        have hk₁_spec := Nat.find_spec hexB
        have hk₁_lt : k₁ + 1 < c.length := hk₁_spec.1
        have hk₁_B : (c.getVert (k₁ + 1)).1 ∈ G.ancestralHull B := hk₁_spec.2.1
        have hk₁_notC : (c.getVert (k₁ + 1)).1 ∉ G.ancestralHull C := hk₁_spec.2.2
        have hk₁_min : ∀ k < k₁, (c.getVert (k + 1)).1 ∉ G.ancestralHull B \ G.ancestralHull C :=
          fun k hk hmem ↦ Nat.find_min hexB hk ⟨lt_trans (Nat.succ_lt_succ hk) hk₁_lt, hmem⟩
        obtain ⟨b', hb', δB, hδB_fwd, hδB_noC⟩ :=
          exists_cAvoidingForward_of_mem_ancestralHull hk₁_B hk₁_notC
        by_cases hprefC : ∀ k < k₁, (c.getVert (k + 1)).1 ∈ G.ancestralHull C
        · obtain ⟨pref, hpref⟩ := colliderSubwalk_isInteriorConnecting c hc_col (Nat.zero_le _)
            (le_of_lt hk₁_lt) fun m hm0 hmlt ↦ by
              simpa [show m - 1 + 1 = m by omega] using hprefC (m - 1) (by omega)
          let pref' := pref.copy (congrArg Subtype.val c.getVert_zero) rfl
          exact .inr ⟨b', hb', pref'.append δB, hu_noC, hδB_noC b' δB.end_mem_support,
            isInteriorConnecting_append_forward (hpref.copy _ _) hδB_fwd hδB_noC⟩
        · push Not at hprefC
          have hex_gap : ∃ d : ℕ, d < k₁ ∧ (c.getVert (k₁ - d)).1 ∉ G.ancestralHull C := by
            obtain ⟨k, hk, hnotC⟩ := hprefC
            refine ⟨k₁ - (k + 1), by omega, ?_⟩
            simpa [show k₁ - (k₁ - (k + 1)) = k + 1 by omega] using hnotC
          let d₀ := Nat.find hex_gap
          have hd₀_spec := Nat.find_spec hex_gap
          have hd₀_lt : d₀ < k₁ := hd₀_spec.1
          have hd₀_notC : (c.getVert (k₁ - d₀)).1 ∉ G.ancestralHull C := hd₀_spec.2
          let k₀ := k₁ - (d₀ + 1)
          have hk₀_eq : k₀ + 1 = k₁ - d₀ := by omega
          have hk₀_notC : (c.getVert (k₀ + 1)).1 ∉ G.ancestralHull C := hk₀_eq ▸ hd₀_notC
          have hk₀_A : (c.getVert (k₀ + 1)).1 ∈ G.ancestralHull A := by
            have hmem : (c.getVert (k₀ + 1)).1 ∈ G.ancestralHull (A ∪ B ∪ C) :=
              (c.getVert (k₀ + 1)).2
            simp only [ancestralHull_union, Set.mem_union] at hmem
            rcases hmem with (hA | hB) | hC
            exacts [hA, (hk₁_min k₀ (by omega) ⟨hB, hk₀_notC⟩).elim, (hk₀_notC hC).elim]
          obtain ⟨a', ha', δA, hδA_fwd, hδA_noC⟩ :=
            exists_cAvoidingForward_of_mem_ancestralHull hk₀_A hk₀_notC
          have hk₀_le : k₀ + 1 ≤ k₁ + 1 := by omega
          obtain ⟨seg, hseg⟩ := colliderSubwalk_isInteriorConnecting c hc_col hk₀_le
            (le_of_lt hk₁_lt) fun m hm1 hm2 ↦ by
              by_contra hout; exact Nat.find_min hex_gap (by omega : k₁ - m < d₀)
                ⟨by omega, by simpa [show k₁ - (k₁ - m) = m by omega] using hout⟩
          exact .inl ⟨a', ha', b', hb', (δA.reverse.append seg).append δB,
            hδA_noC a' δA.end_mem_support, hδB_noC b' δB.end_mem_support,
            isInteriorConnecting_append_forward
              (isInteriorConnecting_reverse_forward_append hδA_fwd hδA_noC hseg) hδB_fwd hδB_noC⟩
      · obtain ⟨k_wit, hk_wit_lt, hk_wit_notC⟩ := hallC
        have hex_rev : ∃ r : ℕ, r + 1 < c.reverse.length ∧
            (c.reverse.getVert (r + 1)).1 ∉ G.ancestralHull C := by
          refine ⟨c.length - (k_wit + 2), by rw [SimpleGraph.Walk.length_reverse]; omega, ?_⟩
          rw [SimpleGraph.Walk.getVert_reverse,
            show c.length - (c.length - (k_wit + 2) + 1) = k_wit + 1 by omega]; exact hk_wit_notC
        let r₀ := Nat.find hex_rev
        have hr₀_spec := Nat.find_spec hex_rev
        have hr₀_lt : r₀ + 1 < c.reverse.length := hr₀_spec.1
        have hr₀_notC : (c.reverse.getVert (r₀ + 1)).1 ∉ G.ancestralHull C := hr₀_spec.2
        have hzrA : (c.reverse.getVert (r₀ + 1)).1 ∈ G.ancestralHull A := by
          have hmem : (c.reverse.getVert (r₀ + 1)).1 ∈ G.ancestralHull (A ∪ B ∪ C) :=
            (c.reverse.getVert (r₀ + 1)).2
          simp only [ancestralHull_union, Set.mem_union] at hmem
          rcases hmem with (hA | hB) | hC
          · exact hA
          · exfalso; apply hexB
            have hr₀_lt_c : r₀ + 1 < c.length := by simpa using hr₀_lt
            refine ⟨c.length - (r₀ + 2), by omega, ?_⟩
            have heq_zr : c.getVert (c.length - (r₀ + 2) + 1) = c.reverse.getVert (r₀ + 1) := by
              rw [SimpleGraph.Walk.getVert_reverse]; congr 1; omega
            rw [heq_zr]; exact ⟨hB, hr₀_notC⟩
          · exact (hr₀_notC hC).elim
        obtain ⟨a', ha', δA, hδA_fwd, hδA_noC⟩ :=
          exists_cAvoidingForward_of_mem_ancestralHull hzrA hr₀_notC
        obtain ⟨suff_rev, hsuff_rev⟩ :=
          colliderSubwalk_isInteriorConnecting c.reverse hc_col.reverse
            (Nat.zero_le _) (le_of_lt hr₀_lt) fun m hm0 hmlt ↦ by
              by_contra hout
              exact Nat.find_min hex_rev (by omega : m - 1 < r₀)
                ⟨by omega, by simpa [show m - 1 + 1 = m by omega] using hout⟩
        let suff : G.skeleton.Walk (c.reverse.getVert (r₀ + 1)).1 v.1 :=
          (suff_rev.copy (congrArg Subtype.val c.reverse.getVert_zero) rfl).reverse
        have hcL_int : G.IsInteriorConnecting C (δA.reverse.append suff) :=
          isInteriorConnecting_reverse_forward_append hδA_fwd hδA_noC
            (IsInteriorConnecting.reverse (hsuff_rev.copy _ _))
        rcases detour_or_glue hv_noC b₁ hb₁ γR hγR (hδA_noC a' δA.end_mem_support)
            (δA.reverse.append suff) hcL_int with hdone | ⟨b', hb', γ, hγ⟩
        exacts [.inl hdone, .inl ⟨a', ha', b', hb', γ, hγ⟩]

/-- **Richardson–Spirtes ancestral-moralization equivalence**: in an ancestral graph `G`, subsets
`A` and `B` are $m$-separated given `C` if and only if `C` separates `A` from `B` in the augmented
graph `(G.induce (G.ancestralHull (A ∪ B ∪ C))).augmentedGraph`. -/
theorem IsAncestral.mSeparated_iff_separates_augmented_induce {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) (A B C : Set V) :
    G.MSeparated A B C ↔
      (G.induce (G.ancestralHull (A ∪ B ∪ C))).augmentedGraph.SetSeparates
        (Subtype.val ⁻¹' A) (Subtype.val ⁻¹' B) (Subtype.val ⁻¹' C) := by
  constructor
  · intro hMSep; rw [SimpleGraph.setSeparates_iff]; intro a ha b hb w
    by_contra hnoC; push Not at hnoC
    rcases exists_connectingWalk_of_augmentedWalk w hb hnoC with
      ⟨a', ha', b', hb', γ, hγ⟩ | ⟨b', hb', γ, hγ⟩
    · exact hG.mSeparated_iff_forall_not_isConnectingWalk.mp hMSep ha' hb' γ hγ
    · exact hG.mSeparated_iff_forall_not_isConnectingWalk.mp hMSep ha hb' γ hγ
  · intro hsep a ha b hb γ hγ_path hγ_conn
    obtain ⟨haU, hbU, w, hw⟩ :=
      exists_augmentedWalk_avoiding_of_isConnectingPath ha hb ⟨hγ_path, hγ_conn⟩
    obtain ⟨u, huw, huC⟩ := SimpleGraph.setSeparates_iff.mp hsep ha hb w
    exact hw u huw huC

/-! ### 4. Compositional Graphoid, Singleton Transitivity, and Stability Laws -/

private lemma exists_first_prefix_sdiff {G : DirectedMixedGraph V} {C S : Set V} {a x : V}
    {γ : G.skeleton.Walk a x} (hγ : G.IsConnectingPath C γ) (hxS : x ∈ S) :
    ∃ k : ℕ, k ≤ γ.length ∧ γ.getVert k ∈ S \ C ∧
      G.IsConnectingPath C (γ.take k) ∧ ∀ i < k, γ.getVert i ∉ S \ C := by
  classical
  have hex : ∃ k : ℕ, k ≤ γ.length ∧ γ.getVert k ∈ S \ C :=
    ⟨γ.length, le_rfl, γ.getVert_length.symm ▸ ⟨hxS, hγ.2.2.1⟩⟩
  let k := Nat.find hex
  obtain ⟨hkle, hkSC⟩ := Nat.find_spec hex
  exact ⟨k, hkle, hkSC, ⟨hγ.1.take k, hγ.2.1, hkSC.2, IsInteriorConnecting.take hγ.2.2.2 k⟩,
    fun i hi hmem ↦ Nat.find_min hex hi ⟨le_trans (le_of_lt hi) hkle, hmem⟩⟩

/-- **Compositional graphoid structure of $m$-separation**: on every ancestral graph `G`,
`G.MSeparated` satisfies all compositional graphoid axioms (triviality, symmetry, decomposition,
weak union, contraction, intersection, and composition). -/
theorem IsAncestral.isCompositionalGraphoid_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) : IsCompositionalGraphoid G.MSeparated := by
  rw [isCompositionalGraphoid_iff, isGraphoid_iff, isSemiGraphoid_iff]
  refine ⟨⟨⟨fun _ _ _ _ _ hb ↦ hb.elim, fun _ _ _ h ↦ h.symm,
    fun _ _ _ _ h ↦ h.mono_right Set.subset_union_left, ?_, ?_⟩, ?_⟩,
    fun _ _ _ _ hAB hAD _ ha _ hx p hp ↦ hx.elim (hAB ha · p hp) (hAD ha · p hp)⟩
  · intro A B D C h
    have heq : A ∪ (B ∪ D) ∪ C = A ∪ B ∪ (C ∪ D) := by ext; simp; tauto
    rw [hG.mSeparated_iff_separates_augmented_induce, ← heq]
    have hM := (hG.mSeparated_iff_separates_augmented_induce A (B ∪ D) C).mp h
    rw [Set.preimage_union] at hM ⊢
    exact (SimpleGraph.isCompositionalGraphoid_separates _).isSemiGraphoid.weak_union hM
  · intro A B D C hAB hAD a ha x hx γ hγ_path hγ_conn
    obtain ⟨k, hkle, ⟨hxBD, hxC⟩, hqk, hmin⟩ := exists_first_prefix_sdiff ⟨hγ_path, hγ_conn⟩ hx
    rcases hxBD with hxB | hxD
    · exact hAB ha hxB (γ.take k) hqk.1 hqk.2
    · by_cases hxB' : γ.getVert k ∈ B
      · exact hAB ha hxB' (γ.take k) hqk.1 hqk.2
      refine hAD ha hxD (γ.take k) hqk.1 ⟨fun haBC ↦ haBC.elim ?_ hqk.2.1,
        fun hyBC ↦ hyBC.elim hxB' hxC, fun m hm ↦ ⟨fun hcol ↦ ancestralHull_mono
          Set.subset_union_right ((hqk.2.2.2 m hm).1 hcol), fun hnc hmem ↦ ?_⟩⟩
      · intro haB
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
        · exact hxB' (by simpa using haB)
        · exact hmin 0 hkpos ⟨.inl (by simpa using haB), by simpa using hγ_conn.1⟩
      · have hnotC : (γ.take k).getVert (m + 1) ∉ C := (hqk.2.2.2 m hm).2 hnc
        refine hmem.elim (fun hmB ↦ ?_) hnotC
        rw [SimpleGraph.Walk.take_length, Nat.min_eq_left hkle] at hm
        rw [SimpleGraph.Walk.take_getVert, Nat.min_eq_right (le_of_lt hm)] at hmB hnotC
        exact hmin (m + 1) hm ⟨.inl hmB, hnotC⟩
  · intro A B D C hBD hAB hAD
    have h1 : A ∪ B ∪ (C ∪ D) = A ∪ (B ∪ D) ∪ C := by ext; simp; tauto
    have h2 : A ∪ D ∪ (C ∪ B) = A ∪ (B ∪ D) ∪ C := by ext; simp; tauto
    rw [hG.mSeparated_iff_separates_augmented_induce, Set.preimage_union]
    have hM1 := (hG.mSeparated_iff_separates_augmented_induce A B (C ∪ D)).mp hAB
    have hM2 := (hG.mSeparated_iff_separates_augmented_induce A D (C ∪ B)).mp hAD
    rw [h1, Set.preimage_union] at hM1; rw [h2, Set.preimage_union] at hM2
    exact (SimpleGraph.isCompositionalGraphoid_separates _).isGraphoid.intersection
      (hBD.preimage Subtype.val) hM1 hM2

/-- **Singleton transitivity of $m$-separation**: in an ancestral graph `G`, if `{i}` and `{j}` are
$m$-separated given `C` and also given `insert k C`, then `C` $m$-separates `{k}` from `{i}` or
from `{j}`. -/
theorem IsAncestral.isSingletonTransitive_mSeparated {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {i j k : V} {C : Set V} (h₁ : G.MSeparated {i} {j} C)
    (h₂ : G.MSeparated {i} {j} (insert k C)) :
    G.MSeparated {i} {k} C ∨ G.MSeparated {j} {k} C := by
  by_cases hiC : i ∈ C
  · exact .inl fun _ ha _ _ _ _ hc ↦ hc.1 (by rwa [Set.mem_singleton_iff.mp ha])
  by_cases hjC : j ∈ C
  · exact .inr fun _ ha _ _ _ _ hc ↦ hc.1 (by rwa [Set.mem_singleton_iff.mp ha])
  by_cases hkC : k ∈ C
  · exact .inl fun _ _ _ hb _ _ hc ↦ hc.2.1 (by rwa [Set.mem_singleton_iff.mp hb])
  by_cases hki : k = i
  · subst hki; exact .inr h₁.symm
  by_cases hkj : k = j
  · subst hkj; exact .inl h₁
  by_contra hnot; push Not at hnot; obtain ⟨hnik, hnjk⟩ := hnot
  by_cases hkU : k ∈ G.ancestralHull ({i} ∪ {j} ∪ C)
  · let U := G.ancestralHull ({i} ∪ {j} ∪ C)
    have hUik : G.ancestralHull ({i} ∪ {k} ∪ C) ⊆ U := by
      dsimp only [U]; rw [← G.ancestralHull_idem ({i} ∪ {j} ∪ C)]
      refine ancestralHull_mono fun x hx ↦ ?_
      rcases hx with (rfl | rfl) | hxC
      exacts [G.subset_ancestralHull _ (.inl (.inl rfl)), hkU, G.subset_ancestralHull _ (.inr hxC)]
    have hUjk : G.ancestralHull ({j} ∪ {k} ∪ C) ⊆ U := by
      dsimp only [U]; rw [← G.ancestralHull_idem ({i} ∪ {j} ∪ C)]
      refine ancestralHull_mono fun x hx ↦ ?_
      rcases hx with (rfl | rfl) | hxC
      exacts [G.subset_ancestralHull _ (.inl (.inr rfl)), hkU, G.subset_ancestralHull _ (.inr hxC)]
    rw [hG.mSeparated_iff_separates_augmented_induce, SimpleGraph.setSeparates_iff] at hnik hnjk
    push Not at hnik hnjk
    obtain ⟨ai, hai, ak₁, hak₁, w₁, hw₁⟩ := hnik
    obtain ⟨aj, haj, ak₂, hak₂, w₂, hw₂⟩ := hnjk
    let φ₁ : (G.induce (G.ancestralHull ({i} ∪ {k} ∪ C))).augmentedGraph →g
        (G.induce U).augmentedGraph :=
      ⟨fun x ↦ ⟨x.1, hUik x.2⟩, fun h ↦ augmentedGraph_induce_mono hUik h⟩
    let φ₂ : (G.induce (G.ancestralHull ({j} ∪ {k} ∪ C))).augmentedGraph →g
        (G.induce U).augmentedGraph :=
      ⟨fun x ↦ ⟨x.1, hUjk x.2⟩, fun h ↦ augmentedGraph_induce_mono hUjk h⟩
    have hkeq : φ₁ ak₁ = φ₂ ak₂ :=
      Subtype.ext ((Set.mem_singleton_iff.mp hak₁).trans (Set.mem_singleton_iff.mp hak₂).symm)
    let w := (w₁.map φ₁).append ((w₂.reverse.map φ₂).copy hkeq.symm rfl)
    obtain ⟨u, huw, huC⟩ := SimpleGraph.setSeparates_iff.mp
      ((hG.mSeparated_iff_separates_augmented_induce {i} {j} C).mp h₁) hai haj w
    rcases (SimpleGraph.Walk.mem_support_append_iff _ _).mp huw with hu1 | hu2
    · rw [SimpleGraph.Walk.support_map, List.mem_map] at hu1
      obtain ⟨z, hz, rfl⟩ := hu1; exact hw₁ z hz huC
    · rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hu2
      obtain ⟨z, hz, rfl⟩ := hu2
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      exact hw₂ z hz huC
  · rw [mSeparated_iff] at hnik hnjk; push Not at hnik hnjk
    obtain ⟨a₁, ha₁, b₁, hb₁, p₁, hp₁_path, hp₁_conn⟩ := hnik
    obtain ⟨a₂, ha₂, b₂, hb₂, p₂, hp₂_path, hp₂_conn⟩ := hnjk
    rw [Set.mem_singleton_iff] at ha₁ hb₁ ha₂ hb₂
    subst a₁ b₁ a₂ b₂
    let q₂ := p₂.reverse
    have hq₂_path : q₂.IsPath := hp₂_path.reverse
    have hq₂_conn : G.IsConnectingWalk C q₂ := hp₂_conn.reverse
    have hp₁_pos : 0 < p₁.length :=
      Nat.pos_of_ne_zero fun h0 ↦ hki (p₁.eq_of_length_eq_zero h0).symm
    have hq₂_pos : 0 < q₂.length := Nat.pos_of_ne_zero fun h0 ↦ hkj (q₂.eq_of_length_eq_zero h0)
    have hh1 : G.HasHead (p₁.getVert (p₁.length - 1)) k := by
      by_contra hnh
      have hrev_nh : ¬ G.HasHead (p₁.reverse.getVert 1) (p₁.reverse.getVert 0) := by
        simpa [SimpleGraph.Walk.getVert_reverse] using hnh
      have hmem := connectingWalk_right_mem_ancestralHull (A := ∅) (B := {i}) (C := C)
        (Set.mem_singleton i) hp₁_conn.reverse.2.2 p₁.reverse.length 0 (Nat.sub_zero _)
        (by simpa using hp₁_pos) hrev_nh
      rw [SimpleGraph.Walk.getVert_zero] at hmem
      exact hkU (ancestralHull_mono (by intro x hx; simp only [Set.mem_union,
        Set.mem_empty_iff_false, false_or, Set.mem_singleton_iff] at hx ⊢; tauto) hmem)
    have hh2 : G.HasHead (q₂.getVert 1) k := by
      by_contra hnh
      have hmem := connectingWalk_right_mem_ancestralHull (A := ∅) (B := {j}) (C := C)
        (Set.mem_singleton j) hq₂_conn.2.2 q₂.length 0 (Nat.sub_zero _) hq₂_pos
        (by simpa using hnh)
      rw [SimpleGraph.Walk.getVert_zero] at hmem
      exact hkU (ancestralHull_mono (by intro x hx; simp only [Set.mem_union,
        Set.mem_empty_iff_false, false_or, Set.mem_singleton_iff] at hx ⊢; tauto) hmem)
    have hlift : ∀ {u v : V} (r : G.skeleton.Walk u v), G.IsConnectingWalk C r →
        (∀ m, 0 < m → m < r.length → r.getVert m ≠ k) →
        G.IsInteriorConnecting (insert k C) r := fun r hr hnek m hm ↦
      ⟨fun hcol ↦ ancestralHull_mono (Set.subset_insert k C) ((hr.2.2 m hm).1 hcol),
       fun hnc hmem ↦ (Set.mem_insert_iff.mp hmem).elim (hnek (m + 1) (by omega) hm)
         ((hr.2.2 m hm).2 hnc)⟩
    have hp₁_int := hlift p₁ hp₁_conn fun m _ hmlt ↦ by
      simpa using path_getVert_ne hp₁_path (le_of_lt hmlt) le_rfl hmlt.ne
    have hq₂_int := hlift q₂ hq₂_conn fun m hm0 hmlt ↦ by
      simpa using path_getVert_ne hq₂_path (le_of_lt hmlt) (Nat.zero_le _) hm0.ne'
    have hfull : G.IsConnectingWalk (insert k C) (p₁.append q₂) :=
      ⟨fun h ↦ (Set.mem_insert_iff.mp h).elim (Ne.symm hki) hiC,
       fun h ↦ (Set.mem_insert_iff.mp h).elim (Ne.symm hkj) hjC,
       isInteriorConnecting_append hp₁_int hq₂_int fun _ _ ↦
         ⟨fun _ ↦ G.subset_ancestralHull _ (Set.mem_insert k C),
          fun hnc ↦ (hnc ⟨hh1, hh2⟩).elim⟩⟩
    exact hG.mSeparated_iff_forall_not_isConnectingWalk.mp h₂ rfl rfl (p₁.append q₂) hfull

private lemma IsAncestral.mSeparated_union_of_subset_ancestors {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {i j : V} {C S : Set V} (hS : S ⊆ G.ancestors i ∪ G.ancestors j)
    (hsep : G.MSeparated {i} {j} C) : G.MSeparated {i} {j} (C ∪ S) := by
  have hU : G.ancestralHull ({i} ∪ {j} ∪ (C ∪ S)) = G.ancestralHull ({i} ∪ {j} ∪ C) := by
    refine Set.Subset.antisymm ?_ (ancestralHull_mono (Set.union_subset_union_right _
      Set.subset_union_left))
    rw [← G.ancestralHull_idem ({i} ∪ {j} ∪ C)]; refine ancestralHull_mono fun x hx ↦ ?_
    rcases hx with (rfl | rfl) | (hxC | hxS)
    exacts [G.subset_ancestralHull _ (.inl (.inl rfl)), G.subset_ancestralHull _ (.inl (.inr rfl)),
      G.subset_ancestralHull _ (.inr hxC),
      (hS hxS).elim (fun hi ↦ .inr ⟨i, .inl (.inl rfl), hi⟩)
        (fun hj ↦ .inr ⟨j, .inl (.inr rfl), hj⟩)]
  rw [hG.mSeparated_iff_separates_augmented_induce, hU]
  exact ((hG.mSeparated_iff_separates_augmented_induce {i} {j} C).mp hsep).mono_sep
    (Set.preimage_mono Set.subset_union_left)

/-- **Ordered upward stability of $m$-separation**: in an ancestral graph `G`, inserting an ancestor
`k ∈ G.ancestors i ∪ G.ancestors j` into a separating set `C` preserves `G.MSeparated {i} {j}`. -/
theorem IsAncestral.mSeparated_insert_of_ancestor {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {i j k : V} {C : Set V} (hk : k ∈ G.ancestors i ∨ k ∈ G.ancestors j)
    (hsep : G.MSeparated {i} {j} C) : G.MSeparated {i} {j} (insert k C) := by
  rw [← Set.union_singleton]
  exact hG.mSeparated_union_of_subset_ancestors (Set.singleton_subset_iff.mpr hk) hsep

private lemma IsAncestral.mSeparated_sdiff_of_not_ancestor {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) {i j : V} {C K : Set V} (hiK : i ∉ K) (hjK : j ∉ K)
    (hK : ∀ k ∈ K, k ∉ G.ancestors i ∧ k ∉ G.ancestors j ∧ ∀ l ∈ C \ K, k ∉ G.ancestors l)
    (hsep : G.MSeparated {i} {j} C) : G.MSeparated {i} {j} (C \ K) := by
  let U' := G.ancestralHull ({i} ∪ {j} ∪ (C \ K))
  let U := G.ancestralHull ({i} ∪ {j} ∪ C)
  have hsub : U' ⊆ U := ancestralHull_mono (Set.union_subset_union_right _ Set.sdiff_subset)
  have hdisj : ∀ u ∈ U', u ∉ K := by
    rintro u (hu | ⟨v, hv, huv⟩) huK
    · rcases hu with (rfl | rfl) | ⟨-, huK'⟩; exacts [hiK huK, hjK huK, huK' huK]
    · rcases hv with (rfl | rfl) | hvCK
      exacts [(hK u huK).1 huv, (hK u huK).2.1 huv, (hK u huK).2.2 v hvCK huv]
  rw [hG.mSeparated_iff_separates_augmented_induce, SimpleGraph.setSeparates_iff]
  intro a ha b hb w
  let φ : (G.induce U').augmentedGraph →g (G.induce U).augmentedGraph :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun h ↦ augmentedGraph_induce_mono hsub h⟩
  obtain ⟨z, hzw, hzC⟩ := SimpleGraph.setSeparates_iff.mp
    ((hG.mSeparated_iff_separates_augmented_induce {i} {j} C).mp hsep) ha hb (w.map φ)
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hzw; obtain ⟨u, huw, rfl⟩ := hzw
  exact ⟨u, huw, hzC, hdisj u.1 u.2⟩

/-- **Ordered downward stability of $m$-separation**: in an ancestral graph `G`, erasing a vertex
`k ∉ {i, j}` that is not an ancestor of `i`, `j`, or any element of `C \ {k}` preserves
`G.MSeparated {i} {j}`. -/
theorem IsAncestral.mSeparated_erase_of_not_ancestor {G : DirectedMixedGraph V} (hG : G.IsAncestral)
    {i j k : V} {C : Set V} (hki : k ≠ i) (hkj : k ≠ j)
    (hanc_i : k ∉ G.ancestors i) (hanc_j : k ∉ G.ancestors j)
    (hanc_C : ∀ l ∈ C \ {k}, k ∉ G.ancestors l) (hsep : G.MSeparated {i} {j} C) :
    G.MSeparated {i} {j} (C \ {k}) :=
  hG.mSeparated_sdiff_of_not_ancestor (by simp [hki.symm]) (by simp [hkj.symm])
    (by rintro x rfl; exact ⟨hanc_i, hanc_j, hanc_C⟩) hsep
end MSeparationAndAugmented

/-! ### 5. Inducing Paths, Maximality, and Specialization to DAGs -/

section MaximalityAndDAG
variable {V : Type*}

/-- An *inducing path* between `a` and `b` in `G` is a simple path of length `≥ 1` in `G.skeleton`
whose every interior vertex is a collider lying in `G.ancestors a ∪ G.ancestors b`. -/
def IsInducingPath (G : DirectedMixedGraph V) {a b : V} (p : G.skeleton.Walk a b) : Prop :=
  p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
    G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
      G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
      p.getVert (k + 1) ∈ G.ancestors a ∪ G.ancestors b
lemma isInducingPath_def (G : DirectedMixedGraph V) {a b : V} (p : G.skeleton.Walk a b) :
    G.IsInducingPath p = (p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
      G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
        G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
        p.getVert (k + 1) ∈ G.ancestors a ∪ G.ancestors b) := rfl
@[simp, grind =] theorem isInducingPath_iff {G : DirectedMixedGraph V} {a b : V}
    {p : G.skeleton.Walk a b} :
    G.IsInducingPath p ↔ p.IsPath ∧ 1 ≤ p.length ∧ ∀ k : ℕ, k + 1 < p.length →
      G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
        G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1)) ∧
        p.getVert (k + 1) ∈ G.ancestors a ∪ G.ancestors b := .rfl
/-- A directed mixed graph `G` is *maximal* if every pair of distinct non-adjacent vertices `i ≠ j`
is $m$-separated by some subset `C ⊆ V` not containing `i` or `j`. -/
def IsMaximal (G : DirectedMixedGraph V) : Prop :=
  ∀ ⦃i j : V⦄, i ≠ j → ¬ G.skeleton.Adj i j → ∃ C : Set V, i ∉ C ∧ j ∉ C ∧ G.MSeparated {i} {j} C
lemma isMaximal_def (G : DirectedMixedGraph V) :
    G.IsMaximal = ∀ ⦃i j : V⦄, i ≠ j → ¬ G.skeleton.Adj i j →
      ∃ C : Set V, i ∉ C ∧ j ∉ C ∧ G.MSeparated {i} {j} C := rfl
@[simp, grind =] theorem isMaximal_iff {G : DirectedMixedGraph V} :
    G.IsMaximal ↔ ∀ ⦃i j : V⦄, i ≠ j → ¬ G.skeleton.Adj i j →
      ∃ C : Set V, i ∉ C ∧ j ∉ C ∧ G.MSeparated {i} {j} C := .rfl

/-- **Pairwise-ancestor separator characterization of maximality**: an ancestral graph `G` is
maximal if and only if every distinct non-adjacent pair `i, j` is $m$-separated by
`G.ancestorsPair i j`. -/
theorem IsAncestral.isMaximal_iff_mSeparated_ancestorsPair {G : DirectedMixedGraph V}
    (hG : G.IsAncestral) :
    G.IsMaximal ↔
      ∀ ⦃i j : V⦄, i ≠ j → ¬ G.skeleton.Adj i j → G.MSeparated {i} {j} (G.ancestorsPair i j) := by
  refine ⟨fun hmax i j hne hnadj ↦ ?_, fun h i j hne hnadj ↦
    ⟨G.ancestorsPair i j, by simp, by simp, h hne hnadj⟩⟩
  obtain ⟨C, hiC, hjC, hsep⟩ := hmax hne hnadj
  let K := C \ G.ancestorsPair i j
  have hCK : C \ K = C ∩ G.ancestorsPair i j := by ext x; simp [K]
  have hdown : G.MSeparated {i} {j} (C \ K) := by
    refine hG.mSeparated_sdiff_of_not_ancestor (fun h ↦ hiC h.1) (fun h ↦ hjC h.1) ?_ hsep
    rintro k ⟨hkC, hknot⟩
    have hki : k ≠ i := fun h ↦ hiC (h ▸ hkC)
    have hkj : k ≠ j := fun h ↦ hjC (h ▸ hkC)
    have hn_ij : k ∉ G.ancestors i ∧ k ∉ G.ancestors j := by
      rw [mem_ancestorsPair_iff] at hknot; tauto
    refine ⟨hn_ij.1, hn_ij.2, fun l hl hkl ↦ ?_⟩
    rw [hCK] at hl
    rcases (mem_ancestorsPair_iff.mp hl.2).1 with hli | hlj
    exacts [hn_ij.1 (hkl.trans hli), hn_ij.2 (hkl.trans hlj)]
  have hup := hG.mSeparated_union_of_subset_ancestors (S := G.ancestorsPair i j)
    (fun _ hx ↦ (mem_ancestorsPair_iff.mp hx).1) hdown
  have hEq : (C \ K) ∪ G.ancestorsPair i j = G.ancestorsPair i j := by ext x; simp [K]
  rwa [hEq] at hup

/-- For any distinct `i ≠ j`, `G.ancestorsPair i j` $m$-separates `{i}` and `{j}` if and only if
no inducing path connects `i` and `j` in `G`. -/
theorem mSeparated_ancestorsPair_iff_no_inducingPath (G : DirectedMixedGraph V) {i j : V}
    (hne : i ≠ j) :
    G.MSeparated {i} {j} (G.ancestorsPair i j) ↔
      ¬ ∃ p : G.skeleton.Walk i j, G.IsInducingPath p := by
  constructor
  · rintro hsep ⟨p, hp_path, _, hp_ind⟩
    refine hsep rfl rfl p hp_path ⟨by simp, by simp, fun k hk ↦ ?_⟩
    obtain ⟨hh1, hh2, hanc⟩ := hp_ind k hk
    have hv_ne_i := p.getVert_zero ▸ path_getVert_ne hp_path (le_of_lt hk) (Nat.zero_le _)
      (Nat.succ_ne_zero k)
    have hv_ne_j := p.getVert_length ▸ path_getVert_ne hp_path (le_of_lt hk) le_rfl hk.ne
    exact ⟨fun _ ↦ G.subset_ancestralHull _ (mem_ancestorsPair_iff.mpr ⟨hanc, hv_ne_i, hv_ne_j⟩),
      fun hnc ↦ (hnc ⟨hh1, hh2⟩).elim⟩
  · intro hno a ha b hb p hp_path hp_conn
    rcases Set.mem_singleton_iff.mp ha with rfl
    rcases Set.mem_singleton_iff.mp hb with rfl
    have hlen : 1 ≤ p.length := Nat.pos_of_ne_zero fun h0 ↦ hne (p.eq_of_length_eq_zero h0)
    refine hno ⟨p, hp_path, hlen, fun k hk ↦ ?_⟩
    have hv_mem := connectingWalk_getVert_mem_ancestralHull (A := {a}) (B := {b})
      (C := G.ancestorsPair a b) rfl rfl hp_conn (k + 1) (le_of_lt hk)
    have hv_ne_i := p.getVert_zero ▸ path_getVert_ne hp_path (le_of_lt hk) (Nat.zero_le _)
      (Nat.succ_ne_zero k)
    have hv_ne_j := p.getVert_length ▸ path_getVert_ne hp_path (le_of_lt hk) le_rfl hk.ne
    have hv_anc : p.getVert (k + 1) ∈ G.ancestors a ∪ G.ancestors b := by
      rcases hv_mem with hv | ⟨v, hv, htr⟩
      · simp only [Set.mem_union, Set.mem_singleton_iff, mem_ancestorsPair_iff] at hv
        rcases hv with (h1 | h2) | ⟨hanc, -, -⟩
        exacts [(hv_ne_i h1).elim, (hv_ne_j h2).elim, hanc]
      · simp only [Set.mem_union, Set.mem_singleton_iff, mem_ancestorsPair_iff] at hv
        rcases hv with (rfl | rfl) | ⟨hanc, -, -⟩
        exacts [.inl htr, .inr htr,
          hanc.elim (fun hi ↦ .inl (htr.trans hi)) (fun hj ↦ .inr (htr.trans hj))]
    have hv_pair : p.getVert (k + 1) ∈ G.ancestorsPair a b :=
      mem_ancestorsPair_iff.mpr ⟨hv_anc, hv_ne_i, hv_ne_j⟩
    have hcol : G.HasHead (p.getVert k) (p.getVert (k + 1)) ∧
        G.HasHead (p.getVert (k + 2)) (p.getVert (k + 1)) := by
      by_contra hnc; exact (hp_conn.2.2 k hk).2 hnc hv_pair
    exact ⟨hcol.1, hcol.2, hv_anc⟩

/-- **Inducing-path characterization of maximality**: an ancestral graph `G` is maximal if and only
if no inducing path connects any pair of distinct non-adjacent vertices. -/
theorem IsAncestral.isMaximal_iff_no_inducingPath {G : DirectedMixedGraph V} (hG : G.IsAncestral) :
    G.IsMaximal ↔
      ∀ ⦃i j : V⦄, i ≠ j → ¬ G.skeleton.Adj i j → ¬ ∃ p : G.skeleton.Walk i j, G.IsInducingPath p :=
  hG.isMaximal_iff_mSeparated_ancestorsPair.trans <|
    forall₂_congr fun _ _ ↦ imp_congr_right fun hne ↦ imp_congr_right fun _ ↦
      G.mSeparated_ancestorsPair_iff_no_inducingPath hne

/-- Every directed acyclic graph (`G.IsDAG`) is maximal. -/
theorem IsDAG.isMaximal {G : DirectedMixedGraph V} (hG : G.IsDAG) : G.IsMaximal := by
  rw [hG.isAncestral.isMaximal_iff_no_inducingPath]
  rintro i j _ hnadj ⟨p, _, hlen, hind⟩
  rcases eq_or_lt_of_le hlen with hlen1 | hlen2
  · have hadj : G.skeleton.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (i := 0) (by omega)
    rw [SimpleGraph.Walk.getVert_zero, hlen1, SimpleGraph.Walk.getVert_length] at hadj
    exact hnadj hadj
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlen2) with hlen2' | hlen3
    · obtain ⟨hh1, hh2, hanc⟩ := hind 0 (by omega)
      change G.HasHead (p.getVert 0) (p.getVert 1) at hh1
      change G.HasHead (p.getVert 2) (p.getVert 1) at hh2
      rw [SimpleGraph.Walk.getVert_zero] at hh1
      rw [show (2 : ℕ) = p.length by omega, SimpleGraph.Walk.getVert_length] at hh2
      have ha1 : G.arrow i (p.getVert 1) := hh1.resolve_right (by rw [hG.2]; exact id)
      have ha2 : G.arrow j (p.getVert 1) := hh2.resolve_right (by rw [hG.2]; exact id)
      rcases hanc with hi | hj
      exacts [hG.1 i (.head ha1 hi), hG.1 j (.head ha2 hj)]
    · have harc := IsColliderWalk.arc_of_interior ⟨hlen, fun k hk ↦
        ⟨(hind k hk).1, (hind k hk).2.1⟩⟩ le_rfl (by omega : 1 + 1 < p.length)
      rw [hG.2] at harc; exact harc

private def walkOfAdjIff {H₁ H₂ : SimpleGraph V} (h : ∀ u v, H₁.Adj u v ↔ H₂.Adj u v) :
    ∀ {a b : V}, H₁.Walk a b → H₂.Walk a b
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons ((h _ _).mp hadj) (walkOfAdjIff h rest)
private lemma walkOfAdjIff_length {H₁ H₂ : SimpleGraph V} (h : ∀ u v, H₁.Adj u v ↔ H₂.Adj u v)
    {a b : V} (p : H₁.Walk a b) : (walkOfAdjIff h p).length = p.length := by
  induction p <;> simp [walkOfAdjIff, *]
private lemma walkOfAdjIff_support {H₁ H₂ : SimpleGraph V} (h : ∀ u v, H₁.Adj u v ↔ H₂.Adj u v)
    {a b : V} (p : H₁.Walk a b) : (walkOfAdjIff h p).support = p.support := by
  induction p <;> simp [walkOfAdjIff, *]
private lemma walkOfAdjIff_getVert {H₁ H₂ : SimpleGraph V} (h : ∀ u v, H₁.Adj u v ↔ H₂.Adj u v)
    {a b : V} (p : H₁.Walk a b) (k : ℕ) : (walkOfAdjIff h p).getVert k = p.getVert k := by
  induction p generalizing k with | nil => rfl | cons _ _ ih => cases k <;> simp [walkOfAdjIff, ih]
/-- **DAG specialization**: on any DAG (`G.IsDAG`), $m$-separation in `G` coincides with Pearl's
$d$-separation in `G.toDigraph`. -/
theorem IsDAG.mSeparated_iff_dSeparated {G : DirectedMixedGraph V} (hG : G.IsDAG) (A B C : Set V) :
    G.MSeparated A B C ↔ G.toDigraph.DSeparated A B C := by
  have hadj : ∀ u v, G.skeleton.Adj u v ↔ G.toDigraph.toSimpleGraphInclusive.Adj u v := fun u v ↦ by
    simp only [skeleton_adj, hG.2, SimpleGraph.bot_adj, or_false, Digraph.toSimpleGraphInclusive,
      SimpleGraph.fromRel_adj, toDigraph_adj]
    exact ⟨fun h ↦ ⟨h.elim G.ne_of_arrow fun h' ↦ (G.ne_of_arrow h').symm, h⟩, fun h ↦ h.2⟩
  have hhead : ∀ u v, G.HasHead u v ↔ G.toDigraph.Adj u v := fun u v ↦ by simp [hasHead_iff, hG.2]
  have hhull := G.ancestralHull_eq_ancestralClosure C
  rw [mSeparated_iff, Digraph.dSeparated_iff]
  refine ⟨fun hM a ha b hb p hp ↦ ?_, fun hD a ha b hb p hp_path hp_conn ↦ ?_⟩
  · let q := walkOfAdjIff (fun u v ↦ (hadj u v).symm) p
    refine hM ha hb q
      (by rw [SimpleGraph.Walk.isPath_def, walkOfAdjIff_support]; exact hp.2.support_nodup)
      ⟨hp.1.1, hp.1.2.1, fun k hk ↦ ?_⟩
    rw [walkOfAdjIff_length] at hk; simp only [q, walkOfAdjIff_getVert, hhead, hhull]
    exact hp.1.2.2 k hk
  · let q := walkOfAdjIff hadj p
    refine hD ha hb q ⟨⟨hp_conn.1, hp_conn.2.1, fun k hk ↦ ?_⟩,
      by rw [SimpleGraph.Walk.isPath_def, walkOfAdjIff_support]; exact hp_path.support_nodup⟩
    rw [walkOfAdjIff_length] at hk; simp only [q, walkOfAdjIff_getVert, ← hhead, ← hhull]
    exact hp_conn.2.2 k hk
end MaximalityAndDAG
end DirectedMixedGraph
end ProbabilityTheory
