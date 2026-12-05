module

public import PaperLib.Combinatorics.Digraph.LabeledDigraph.Basic

/-!
# Edge-Labelled Directed Multigraphs: Arc Reversal, Arc-Induced Subgraphs, Cuts, and Partite Theory

This module extends `PaperLib.Combinatorics.Digraph.LabeledDigraph.Basic` with arc-reversal
duality, arc-induced subgraphs, directed vertex cuts, and $n$-partite and complete bipartite
decompositions of edge-labelled directed multigraphs (`PaperLib.Digraph.LabeledDigraph α L`):

1. **Arc reversal**: `reverse`, involutivity (`reverse_reverse`), invariance of looplessness,
   acyclicity, and weak connectedness, source-to-sink duality (`isSource_reverse_iff`), and
   isomorphism equivariance (`Iso.reverse`).
2. **Arc-induced subgraphs**: `arcInducedVerts`, `arcInduce`, subgraph monotonicity
   (`arcInduce_le`, `arcInduce_mono`), and preservation of looplessness, acyclicity, and
   finiteness (`IsLoopless.arcInduce`, `IsAcyclic.arcInduce`, `IsFinite.arcInduce`).
3. **Directed cuts `[X, Y]` and arc orientation**: `cutArcs`, symmetry (`cutArcs_comm`),
   `IsForwardArc`, `IsBackwardArc`, `CutForwardOnly`, `CutBackwardOnly`, disjointness
   characterizations, and reversal/commutation duality
   (`cutBackwardOnly_iff_reverse_cutForwardOnly`, `cutBackwardOnly_iff_comm_cutForwardOnly`).
4. **$n$-partite and complete bipartite multigraphs**: `IsNPartite`, `IsBipartiteParts`,
   `IsCompleteBipartite` (connectedness and oriented-cut adjacency characterizations),
   `IsInducedCompleteBipartite`, `IsArcInducedCompleteBipartite`, `ConsecutiveCutsOnly`, strict
   potential acyclicity criteria (`isAcyclic_of_consecutive_forward`,
   `isAcyclic_of_consecutive_backward`), and chained connectedness
   (`isConnected_of_consecutive_complete`).

## Main declarations

- `PaperLib.Digraph.LabeledDigraph.reverse`, `PaperLib.Digraph.LabeledDigraph.reverse_reverse`,
  `PaperLib.Digraph.LabeledDigraph.isLoopless_reverse_iff`,
  `PaperLib.Digraph.LabeledDigraph.isAcyclic_reverse_iff`,
  `PaperLib.Digraph.LabeledDigraph.isConnected_reverse_iff`,
  `PaperLib.Digraph.LabeledDigraph.isSource_reverse_iff`,
  `PaperLib.Digraph.LabeledDigraph.Iso.reverse`
- `PaperLib.Digraph.LabeledDigraph.arcInducedVerts`,
  `PaperLib.Digraph.LabeledDigraph.arcInduce`, `PaperLib.Digraph.LabeledDigraph.arcInduce_le`,
  `PaperLib.Digraph.LabeledDigraph.arcInduce_mono`,
  `PaperLib.Digraph.LabeledDigraph.IsLoopless.arcInduce`,
  `PaperLib.Digraph.LabeledDigraph.IsAcyclic.arcInduce`,
  `PaperLib.Digraph.LabeledDigraph.IsFinite.arcInduce`
- `PaperLib.Digraph.LabeledDigraph.cutArcs`, `PaperLib.Digraph.LabeledDigraph.cutArcs_comm`,
  `PaperLib.Digraph.LabeledDigraph.IsForwardArc`,
  `PaperLib.Digraph.LabeledDigraph.IsBackwardArc`,
  `PaperLib.Digraph.LabeledDigraph.isForwardArc_iff_of_disjoint`,
  `PaperLib.Digraph.LabeledDigraph.isBackwardArc_iff_of_disjoint`,
  `PaperLib.Digraph.LabeledDigraph.CutForwardOnly`,
  `PaperLib.Digraph.LabeledDigraph.CutBackwardOnly`,
  `PaperLib.Digraph.LabeledDigraph.cutForwardOnly_iff_of_disjoint`,
  `PaperLib.Digraph.LabeledDigraph.cutBackwardOnly_iff_of_disjoint`,
  `PaperLib.Digraph.LabeledDigraph.cutBackwardOnly_iff_reverse_cutForwardOnly`,
  `PaperLib.Digraph.LabeledDigraph.cutBackwardOnly_iff_comm_cutForwardOnly`
- `PaperLib.Digraph.LabeledDigraph.IsNPartite`,
  `PaperLib.Digraph.LabeledDigraph.IsBipartiteParts`,
  `PaperLib.Digraph.LabeledDigraph.IsCompleteBipartite`,
  `PaperLib.Digraph.LabeledDigraph.IsCompleteBipartite.isConnected`,
  `PaperLib.Digraph.LabeledDigraph.IsCompleteBipartite.adj_iff_of_cutForwardOnly`,
  `PaperLib.Digraph.LabeledDigraph.IsCompleteBipartite.adj_iff_of_cutBackwardOnly`,
  `PaperLib.Digraph.LabeledDigraph.IsInducedCompleteBipartite`,
  `PaperLib.Digraph.LabeledDigraph.IsArcInducedCompleteBipartite`,
  `PaperLib.Digraph.LabeledDigraph.ConsecutiveCutsOnly`,
  `PaperLib.Digraph.LabeledDigraph.isAcyclic_of_consecutive_forward`,
  `PaperLib.Digraph.LabeledDigraph.isAcyclic_of_consecutive_backward`,
  `PaperLib.Digraph.LabeledDigraph.isConnected_of_consecutive_complete`
-/

public section

open Function Relation Set

namespace PaperLib.Digraph.LabeledDigraph

/-! ### Arc reversal -/

section Reverse
variable {α L : Type*}

/-- The arc-reversed (converse) edge-labelled directed multigraph `G.reverse`, keeping the same
active vertex set and reversing the direction of every labelled arc while preserving its label. -/
@[expose] def reverse (G : LabeledDigraph α L) : LabeledDigraph α L where
  vertexSet := G.vertexSet
  arcSet := {e | G.HasArc e.2.1 e.1 e.2.2}
  tail_mem_of_hasArc _ _ _ h := G.head_mem_of_hasArc h
  head_mem_of_hasArc _ _ _ h := G.tail_mem_of_hasArc h

theorem reverse_def (G : LabeledDigraph α L) :
    G.reverse = ⟨G.vertexSet, {e | G.HasArc e.2.1 e.1 e.2.2},
      fun _ _ _ h ↦ G.head_mem_of_hasArc h, fun _ _ _ h ↦ G.tail_mem_of_hasArc h⟩ := rfl

/-- Arc reversal preserves the active vertex set. -/
@[simp, grind =]
theorem vertexSet_reverse (G : LabeledDigraph α L) : G.reverse.vertexSet = G.vertexSet := rfl

/-- An arc from `u` to `v` with label `l` exists in `G.reverse` iff the reversed arc exists
in `G`. -/
@[simp, grind =]
theorem hasArc_reverse (G : LabeledDigraph α L) (u v : α) (l : L) :
    G.reverse.HasArc u v l ↔ G.HasArc v u l := Iff.rfl

/-- Directed adjacency in `G.reverse` is the converse of directed adjacency in `G`. -/
@[simp, grind =]
theorem adj_reverse (G : LabeledDigraph α L) (u v : α) :
    G.reverse.Adj u v ↔ G.Adj v u := by
  simp only [adj_def, hasArc_reverse]

/-- Arc reversal is an involution on `LabeledDigraph α L`. -/
@[simp]
theorem reverse_reverse (G : LabeledDigraph α L) : G.reverse.reverse = G := rfl

/-- A labelled multigraph is loopless iff its arc reversal is loopless. -/
theorem isLoopless_reverse_iff (G : LabeledDigraph α L) :
    G.reverse.IsLoopless ↔ G.IsLoopless := by
  simp only [isLoopless_def, hasArc_reverse]

private lemma transGen_adj_reverse {G : LabeledDigraph α L} {u v : α}
    (ht : TransGen G.reverse.Adj u v) : TransGen G.Adj v u := by
  induction ht with
  | single hadj => exact .single ((adj_reverse G _ _).mp hadj)
  | tail _ hadj ih => exact .head ((adj_reverse G _ _).mp hadj) ih

/-- A labelled multigraph is directed acyclic iff its arc reversal is directed acyclic. -/
theorem isAcyclic_reverse_iff (G : LabeledDigraph α L) :
    G.reverse.IsAcyclic ↔ G.IsAcyclic := by
  simp only [isAcyclic_def]
  exact ⟨fun h u hc ↦ h u (transGen_adj_reverse (G := G.reverse) hc),
    fun h u hc ↦ h u (transGen_adj_reverse hc)⟩

private lemma reflTransGen_mono {β : Type*} {r p : β → β → Prop}
    (hrp : ∀ ⦃x y⦄, r x y → p x y) {u v : β} (h : ReflTransGen r u v) : ReflTransGen p u v := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (hrp step)

private lemma symmAdj_reverse_iff (G : LabeledDigraph α L) (u v : α) :
    G.reverse.SymmAdj u v ↔ G.SymmAdj u v := by
  simp only [symmAdj_def, adj_reverse]
  exact Or.comm

/-- A labelled multigraph is weakly connected iff its arc reversal is weakly connected. -/
theorem isConnected_reverse_iff (G : LabeledDigraph α L) :
    G.reverse.IsConnected ↔ G.IsConnected := by
  simp only [isConnected_def, vertexSet_reverse]
  exact ⟨fun ⟨hne, hc⟩ ↦ ⟨hne, fun _ hu _ hv ↦
    reflTransGen_mono (fun x y ↦ (symmAdj_reverse_iff G x y).mp) (hc hu hv)⟩,
   fun ⟨hne, hc⟩ ↦ ⟨hne, fun _ hu _ hv ↦
    reflTransGen_mono (fun x y ↦ (symmAdj_reverse_iff G x y).mpr) (hc hu hv)⟩⟩

/-- A vertex is a source in `G.reverse` iff it is an active vertex of `G` with no outgoing
arcs in `G`. -/
theorem isSource_reverse_iff (G : LabeledDigraph α L) (v : α) :
    G.reverse.IsSource v ↔ v ∈ G.vertexSet ∧ ∀ u l, ¬ G.HasArc v u l := by
  simp only [isSource_def, vertexSet_reverse, hasArc_reverse]

/-- An isomorphism `φ : G₁.Iso G₂` induces an isomorphism `G₁.reverse.Iso G₂.reverse` with the
same underlying vertex bijection. -/
@[expose] def Iso.reverse {β : Type*} {G₁ : LabeledDigraph α L} {G₂ : LabeledDigraph β L}
    (φ : G₁.Iso G₂) : G₁.reverse.Iso G₂.reverse where
  vertexEquiv := φ.vertexEquiv
  hasArc_iff {u v l} := φ.hasArc_iff (u := v) (v := u) (l := l)

end Reverse

/-! ### Arc-induced subgraphs -/

section ArcInduce
variable {α L : Type*}

/-- The active vertex set of the subgraph of `G` induced by an arc subset `E`, consisting of all
endpoints of arcs of `G` belonging to `E`. -/
@[expose] def arcInducedVerts (G : LabeledDigraph α L) (E : Set (α × α × L)) : Set α :=
  {x | ∃ u v l, G.HasArc u v l ∧ (u, v, l) ∈ E ∧ (x = u ∨ x = v)}

theorem arcInducedVerts_def (G : LabeledDigraph α L) (E : Set (α × α × L)) :
    G.arcInducedVerts E =
      {x | ∃ u v l, G.HasArc u v l ∧ (u, v, l) ∈ E ∧ (x = u ∨ x = v)} := rfl

@[grind =]
theorem mem_arcInducedVerts_iff {G : LabeledDigraph α L} {E : Set (α × α × L)} {x : α} :
    x ∈ G.arcInducedVerts E ↔ ∃ u v l, G.HasArc u v l ∧ (u, v, l) ∈ E ∧ (x = u ∨ x = v) :=
  Iff.rfl

/-- The subgraph of `G` induced by an arc set `E : Set (α × α × L)`, retaining the arcs of `G`
in `E` together with their incident endpoints. -/
@[expose] def arcInduce (G : LabeledDigraph α L) (E : Set (α × α × L)) : LabeledDigraph α L where
  vertexSet := G.arcInducedVerts E
  arcSet := G.arcSet ∩ E
  tail_mem_of_hasArc u v l h := ⟨u, v, l, h.1, h.2, Or.inl rfl⟩
  head_mem_of_hasArc u v l h := ⟨u, v, l, h.1, h.2, Or.inr rfl⟩

theorem arcInduce_def (G : LabeledDigraph α L) (E : Set (α × α × L)) :
    G.arcInduce E = ⟨G.arcInducedVerts E, G.arcSet ∩ E,
      fun u v l h ↦ ⟨u, v, l, h.1, h.2, Or.inl rfl⟩,
      fun u v l h ↦ ⟨u, v, l, h.1, h.2, Or.inr rfl⟩⟩ := rfl

/-- The active vertex set of `G.arcInduce E` is `G.arcInducedVerts E`. -/
@[simp, grind =]
theorem vertexSet_arcInduce (G : LabeledDigraph α L) (E : Set (α × α × L)) :
    (G.arcInduce E).vertexSet = G.arcInducedVerts E := rfl

/-- An arc belongs to `G.arcInduce E` iff it belongs to `G` and lies in `E`. -/
@[simp, grind =]
theorem hasArc_arcInduce (G : LabeledDigraph α L) (E : Set (α × α × L)) (u v : α) (l : L) :
    (G.arcInduce E).HasArc u v l ↔ G.HasArc u v l ∧ (u, v, l) ∈ E := Iff.rfl

/-- The arc set of `G.arcInduce E` is the intersection `G.arcSet ∩ E`. -/
@[simp, grind =]
theorem arcSet_arcInduce (G : LabeledDigraph α L) (E : Set (α × α × L)) :
    (G.arcInduce E).arcSet = G.arcSet ∩ E := rfl

/-- Every arc-induced subgraph of `G` is a subgraph of `G`. -/
theorem arcInduce_le (G : LabeledDigraph α L) (E : Set (α × α × L)) : G.arcInduce E ≤ G :=
  ⟨fun _ ⟨_, _, _, ha, _, hx⟩ ↦
    hx.elim (fun h ↦ h ▸ G.tail_mem_of_hasArc ha) (fun h ↦ h ▸ G.head_mem_of_hasArc ha),
    fun _ _ _ h ↦ h.1⟩

/-- Arc-induced subgraphs are monotone in both the ambient multigraph and the arc subset. -/
theorem arcInduce_mono {G₁ G₂ : LabeledDigraph α L} {E₁ E₂ : Set (α × α × L)}
    (hG : G₁ ≤ G₂) (hE : E₁ ⊆ E₂) : G₁.arcInduce E₁ ≤ G₂.arcInduce E₂ :=
  ⟨fun _ ⟨u, v, l, ha, he, hx⟩ ↦ ⟨u, v, l, hG.2 ha, hE he, hx⟩,
    fun _ _ _ ⟨ha, he⟩ ↦ ⟨hG.2 ha, hE he⟩⟩

/-- Any arc-induced subgraph of a loopless labelled multigraph is loopless. -/
theorem IsLoopless.arcInduce {G : LabeledDigraph α L} (hG : G.IsLoopless)
    (E : Set (α × α × L)) : (G.arcInduce E).IsLoopless := by
  rw [isLoopless_def] at hG ⊢
  exact fun u l ha ↦ hG u l ha.1

/-- Any arc-induced subgraph of an acyclic labelled multigraph is acyclic. -/
theorem IsAcyclic.arcInduce {G : LabeledDigraph α L} (hG : G.IsAcyclic)
    (E : Set (α × α × L)) : (G.arcInduce E).IsAcyclic :=
  hG.mono (G.arcInduce_le E)

/-- Any arc-induced subgraph of a finite labelled multigraph is finite. -/
theorem IsFinite.arcInduce {G : LabeledDigraph α L} (hG : G.IsFinite)
    (E : Set (α × α × L)) : (G.arcInduce E).IsFinite :=
  hG.mono (G.arcInduce_le E)

end ArcInduce

/-! ### Directed cuts `[X, Y]` and forward/backward arc orientation -/

section Cuts
variable {α L : Type*}

/-- The set of cut arcs of `G` between vertex subsets `X` and `Y`, consisting of all arcs in
`G.arcSet` with one endpoint in `X` and the other in `Y`. -/
@[expose] def cutArcs (G : LabeledDigraph α L) (X Y : Set α) : Set (α × α × L) :=
  {e ∈ G.arcSet | (e.1 ∈ X ∧ e.2.1 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2.1 ∈ X)}

theorem cutArcs_def (G : LabeledDigraph α L) (X Y : Set α) :
    G.cutArcs X Y = {e ∈ G.arcSet | (e.1 ∈ X ∧ e.2.1 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2.1 ∈ X)} := rfl

@[simp, grind =]
theorem mem_cutArcs_iff {G : LabeledDigraph α L} {X Y : Set α} {e : α × α × L} :
    e ∈ G.cutArcs X Y ↔ e ∈ G.arcSet ∧ ((e.1 ∈ X ∧ e.2.1 ∈ Y) ∨ (e.1 ∈ Y ∧ e.2.1 ∈ X)) :=
  Iff.rfl

/-- The cut arc set `G.cutArcs X Y` is symmetric in `X` and `Y`. -/
theorem cutArcs_comm (G : LabeledDigraph α L) (X Y : Set α) :
    G.cutArcs X Y = G.cutArcs Y X := by
  ext e; simp only [mem_cutArcs_iff]; tauto

/-- An arc `e` is a forward arc across `(X, Y)` when `e ∈ G.cutArcs X Y` and `e.2.1 ∈ Y`. -/
def IsForwardArc (G : LabeledDigraph α L) (X Y : Set α) (e : α × α × L) : Prop :=
  e ∈ G.cutArcs X Y ∧ e.2.1 ∈ Y

theorem isForwardArc_def (G : LabeledDigraph α L) (X Y : Set α) (e : α × α × L) :
    G.IsForwardArc X Y e ↔ e ∈ G.cutArcs X Y ∧ e.2.1 ∈ Y := Iff.rfl

/-- An arc `e` is a backward arc across `(X, Y)` when `e ∈ G.cutArcs X Y` and `e.2.1 ∉ Y`. -/
def IsBackwardArc (G : LabeledDigraph α L) (X Y : Set α) (e : α × α × L) : Prop :=
  e ∈ G.cutArcs X Y ∧ e.2.1 ∉ Y

theorem isBackwardArc_def (G : LabeledDigraph α L) (X Y : Set α) (e : α × α × L) :
    G.IsBackwardArc X Y e ↔ e ∈ G.cutArcs X Y ∧ e.2.1 ∉ Y := Iff.rfl

/-- When `X` and `Y` are disjoint, `e` is a forward arc across `(X, Y)` iff `e ∈ G.arcSet`
with tail in `X` and head in `Y`. -/
theorem isForwardArc_iff_of_disjoint {G : LabeledDigraph α L} {X Y : Set α}
    (hXY : Disjoint X Y) {e : α × α × L} :
    G.IsForwardArc X Y e ↔ e ∈ G.arcSet ∧ e.1 ∈ X ∧ e.2.1 ∈ Y := by
  refine ⟨fun ⟨⟨he, h⟩, hy⟩ ↦ ⟨he, ?_⟩, fun ⟨he, hx, hy⟩ ↦ ⟨⟨he, Or.inl ⟨hx, hy⟩⟩, hy⟩⟩
  rcases h with h | ⟨_, hx⟩
  · exact h
  · exact absurd hy (hXY.notMem_of_mem_left hx)

/-- When `X` and `Y` are disjoint, `e` is a backward arc across `(X, Y)` iff `e ∈ G.arcSet`
with tail in `Y` and head in `X`. -/
theorem isBackwardArc_iff_of_disjoint {G : LabeledDigraph α L} {X Y : Set α}
    (hXY : Disjoint X Y) {e : α × α × L} :
    G.IsBackwardArc X Y e ↔ e ∈ G.arcSet ∧ e.1 ∈ Y ∧ e.2.1 ∈ X := by
  refine ⟨fun ⟨⟨he, h⟩, hny⟩ ↦ ⟨he, ?_⟩,
    fun ⟨he, hy, hx⟩ ↦ ⟨⟨he, Or.inr ⟨hy, hx⟩⟩, hXY.notMem_of_mem_left hx⟩⟩
  rcases h with ⟨_, hy⟩ | h
  · exact absurd hy hny
  · exact h

/-- A cut `(X, Y)` is forward-only when every arc in `G.cutArcs X Y` has tail in `X` and head
in `Y`. -/
def CutForwardOnly (G : LabeledDigraph α L) (X Y : Set α) : Prop :=
  ∀ e ∈ G.cutArcs X Y, e.1 ∈ X ∧ e.2.1 ∈ Y

theorem cutForwardOnly_def (G : LabeledDigraph α L) (X Y : Set α) :
    G.CutForwardOnly X Y ↔ ∀ e ∈ G.cutArcs X Y, e.1 ∈ X ∧ e.2.1 ∈ Y := Iff.rfl

/-- A cut `(X, Y)` is backward-only when every arc in `G.cutArcs X Y` has tail in `Y` and head
in `X`. -/
def CutBackwardOnly (G : LabeledDigraph α L) (X Y : Set α) : Prop :=
  ∀ e ∈ G.cutArcs X Y, e.1 ∈ Y ∧ e.2.1 ∈ X

theorem cutBackwardOnly_def (G : LabeledDigraph α L) (X Y : Set α) :
    G.CutBackwardOnly X Y ↔ ∀ e ∈ G.cutArcs X Y, e.1 ∈ Y ∧ e.2.1 ∈ X := Iff.rfl

/-- When `X` and `Y` are disjoint, `G.CutForwardOnly X Y` holds iff every arc in `G.cutArcs X Y`
is a forward arc. -/
theorem cutForwardOnly_iff_of_disjoint {G : LabeledDigraph α L} {X Y : Set α}
    (hXY : Disjoint X Y) :
    G.CutForwardOnly X Y ↔ ∀ e ∈ G.cutArcs X Y, G.IsForwardArc X Y e :=
  ⟨fun h e he ↦ ⟨he, (h e he).2⟩,
    fun h e he ↦ ((isForwardArc_iff_of_disjoint hXY).mp (h e he)).2⟩

/-- When `X` and `Y` are disjoint, `G.CutBackwardOnly X Y` holds iff every arc in
`G.cutArcs X Y` is a backward arc. -/
theorem cutBackwardOnly_iff_of_disjoint {G : LabeledDigraph α L} {X Y : Set α}
    (hXY : Disjoint X Y) :
    G.CutBackwardOnly X Y ↔ ∀ e ∈ G.cutArcs X Y, G.IsBackwardArc X Y e :=
  ⟨fun h e he ↦ ⟨he, hXY.notMem_of_mem_left (h e he).2⟩,
    fun h e he ↦ ((isBackwardArc_iff_of_disjoint hXY).mp (h e he)).2⟩

private lemma mem_cutArcs_reverse_iff (G : LabeledDigraph α L) (X Y : Set α)
    (u v : α) (l : L) :
    (u, v, l) ∈ G.reverse.cutArcs X Y ↔ (v, u, l) ∈ G.cutArcs X Y := by
  simp only [mem_cutArcs_iff, mem_arcSet_iff, hasArc_reverse]
  tauto

/-- A cut `(X, Y)` is backward-only in `G` iff `(X, Y)` is forward-only in `G.reverse`. -/
theorem cutBackwardOnly_iff_reverse_cutForwardOnly (G : LabeledDigraph α L) (X Y : Set α) :
    G.CutBackwardOnly X Y ↔ G.reverse.CutForwardOnly X Y := by
  refine ⟨fun h ⟨u, v, l⟩ he ↦ ?_, fun h ⟨u, v, l⟩ he ↦ ?_⟩
  · have h' := h (v, u, l) ((mem_cutArcs_reverse_iff G X Y u v l).mp he)
    exact ⟨h'.2, h'.1⟩
  · have h' := h (v, u, l) ((mem_cutArcs_reverse_iff G X Y v u l).mpr he)
    exact ⟨h'.2, h'.1⟩

/-- A cut `(X, Y)` is backward-only in `G` iff the swapped cut `(Y, X)` is forward-only
in `G`. -/
theorem cutBackwardOnly_iff_comm_cutForwardOnly (G : LabeledDigraph α L) (X Y : Set α) :
    G.CutBackwardOnly X Y ↔ G.CutForwardOnly Y X := by
  rw [CutBackwardOnly, CutForwardOnly, cutArcs_comm]

end Cuts

/-! ### `n`-partite and complete bipartite edge-labelled digraphs -/

section Partite
variable {α L : Type*}

/-- An `n`-partite decomposition of `G` with non-empty pairwise disjoint parts `X : Fin n → Set α`
covering `G.vertexSet` such that every directed arc joins vertices in distinct parts. -/
structure IsNPartite {n : ℕ} (G : LabeledDigraph α L) (X : Fin n → Set α) : Prop where
  /-- Every part `X i` is non-empty. -/
  part_nonempty : ∀ i : Fin n, (X i).Nonempty
  /-- Distinct parts `X i` and `X j` are disjoint. -/
  pairwise_disjoint : Pairwise (Disjoint on X)
  /-- The union of the parts equals `G.vertexSet`. -/
  iUnion_eq_vertexSet : (⋃ i : Fin n, X i) = G.vertexSet
  /-- Every directed arc of `G` joins vertices in distinct parts. -/
  adj_diff_parts : ∀ ⦃u v : α⦄, G.Adj u v → ∃ i j : Fin n, i ≠ j ∧ u ∈ X i ∧ v ∈ X j

theorem isNPartite_def {n : ℕ} (G : LabeledDigraph α L) (X : Fin n → Set α) :
    G.IsNPartite X ↔
      (∀ i : Fin n, (X i).Nonempty) ∧ Pairwise (Disjoint on X) ∧
        (⋃ i : Fin n, X i) = G.vertexSet ∧
        ∀ ⦃u v : α⦄, G.Adj u v → ∃ i j : Fin n, i ≠ j ∧ u ∈ X i ∧ v ∈ X j :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Each part `X i` of an `n`-partite decomposition of `G` is a subset of `G.vertexSet`. -/
theorem IsNPartite.subset_vertexSet {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.IsNPartite X) (i : Fin n) : X i ⊆ G.vertexSet :=
  hG.iUnion_eq_vertexSet ▸ subset_iUnion X i

/-- A vertex belonging to both `X i` and `X j` in an `n`-partite decomposition forces `i = j`. -/
theorem IsNPartite.part_eq_of_mem {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.IsNPartite X) {i j : Fin n} {u : α} (hi : u ∈ X i) (hj : u ∈ X j) : i = j := by
  by_contra hij; exact (hG.pairwise_disjoint hij).notMem_of_mem_left hi hj

/-- Every active vertex of `G` belongs to a unique part of an `n`-partite decomposition. -/
theorem IsNPartite.existsUnique_part {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.IsNPartite X) {u : α} (hu : u ∈ G.vertexSet) : ∃! i : Fin n, u ∈ X i := by
  rw [← hG.iUnion_eq_vertexSet, mem_iUnion] at hu
  rcases hu with ⟨i, hi⟩
  exact ⟨i, hi, fun j hj ↦ hG.part_eq_of_mem hj hi⟩

/-- Every `n`-partite labelled multigraph is loopless. -/
theorem IsNPartite.isLoopless {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.IsNPartite X) : G.IsLoopless := by
  rw [isLoopless_def]
  intro u l ha
  rcases hG.adj_diff_parts ha.adj with ⟨i, j, hij, hui, huj⟩
  exact hij (hG.part_eq_of_mem hui huj)

/-- An `n`-partite decomposition of `G` is also an `n`-partite decomposition of `G.reverse`. -/
theorem IsNPartite.reverse {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.IsNPartite X) : G.reverse.IsNPartite X := by
  refine ⟨hG.part_nonempty, hG.pairwise_disjoint, hG.iUnion_eq_vertexSet, fun u v hadj ↦ ?_⟩
  rcases hG.adj_diff_parts ((adj_reverse G u v).mp hadj) with ⟨i, j, hij, hvi, huj⟩
  exact ⟨j, i, hij.symm, huj, hvi⟩

/-- A bipartite decomposition `(X, Y)` of `G` with non-empty disjoint parts covering `G.vertexSet`
such that every directed arc joins `X` and `Y`. -/
structure IsBipartiteParts (G : LabeledDigraph α L) (X Y : Set α) : Prop where
  /-- The left part `X` is non-empty. -/
  left_nonempty : X.Nonempty
  /-- The right part `Y` is non-empty. -/
  right_nonempty : Y.Nonempty
  /-- The two parts `X` and `Y` are disjoint. -/
  disjoint : Disjoint X Y
  /-- The union `X ∪ Y` equals `G.vertexSet`. -/
  union_eq_vertexSet : X ∪ Y = G.vertexSet
  /-- Every directed arc joins a vertex in `X` to a vertex in `Y` or vice versa. -/
  adj_between : ∀ ⦃u v : α⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X)

theorem isBipartiteParts_def (G : LabeledDigraph α L) (X Y : Set α) :
    G.IsBipartiteParts X Y ↔
      X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ X ∪ Y = G.vertexSet ∧
        ∀ ⦃u v : α⦄, G.Adj u v → (u ∈ X ∧ v ∈ Y) ∨ (u ∈ Y ∧ v ∈ X) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Bipartiteness is symmetric in the two vertex parts. -/
theorem IsBipartiteParts.symm {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsBipartiteParts X Y) : G.IsBipartiteParts Y X :=
  ⟨hG.right_nonempty, hG.left_nonempty, hG.disjoint.symm,
    (union_comm X Y).symm.trans hG.union_eq_vertexSet, fun _ _ hadj ↦ (hG.adj_between hadj).symm⟩

/-- A bipartite decomposition `(X, Y)` of `G` is also a bipartite decomposition of `G.reverse`. -/
theorem IsBipartiteParts.reverse {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsBipartiteParts X Y) : G.reverse.IsBipartiteParts X Y := by
  refine ⟨hG.left_nonempty, hG.right_nonempty, hG.disjoint, hG.union_eq_vertexSet,
    fun u v hadj ↦ ?_⟩
  rcases hG.adj_between ((adj_reverse G u v).mp hadj) with ⟨hv, hu⟩ | ⟨hv, hu⟩
  · exact Or.inr ⟨hu, hv⟩
  · exact Or.inl ⟨hu, hv⟩

/-- Every bipartite labelled multigraph is loopless. -/
theorem IsBipartiteParts.isLoopless {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsBipartiteParts X Y) : G.IsLoopless := by
  rw [isLoopless_def]
  intro u l ha
  rcases hG.adj_between ha.adj with ⟨huX, huY⟩ | ⟨huY, huX⟩
  · exact hG.disjoint.notMem_of_mem_left huX huY
  · exact hG.disjoint.notMem_of_mem_left huX huY

/-- Every active vertex of a bipartite multigraph belongs to `X` or `Y`. -/
theorem IsBipartiteParts.mem_or_mem {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsBipartiteParts X Y) {u : α} (hu : u ∈ G.vertexSet) : u ∈ X ∨ u ∈ Y :=
  (mem_union u X Y).mp (hG.union_eq_vertexSet.symm ▸ hu)

/-- A complete bipartite decomposition `(X, Y)` of `G`: a bipartite decomposition in which every
pair `(x, y) ∈ X × Y` has at least one directed arc between `x` and `y`. -/
structure IsCompleteBipartite (G : LabeledDigraph α L) (X Y : Set α) : Prop
    extends G.IsBipartiteParts X Y where
  /-- Every pair of vertices across `X` and `Y` is joined by at least one directed arc. -/
  complete : ∀ ⦃x y : α⦄, x ∈ X → y ∈ Y → G.Adj x y ∨ G.Adj y x

theorem isCompleteBipartite_def (G : LabeledDigraph α L) (X Y : Set α) :
    G.IsCompleteBipartite X Y ↔
      G.IsBipartiteParts X Y ∧ ∀ ⦃x y : α⦄, x ∈ X → y ∈ Y → G.Adj x y ∨ G.Adj y x :=
  ⟨fun h ↦ ⟨h.toIsBipartiteParts, h.complete⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Complete bipartiteness is symmetric in the two vertex parts. -/
theorem IsCompleteBipartite.symm {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsCompleteBipartite X Y) : G.IsCompleteBipartite Y X :=
  ⟨hG.toIsBipartiteParts.symm, fun _ _ hy hx ↦ (hG.complete hx hy).symm⟩

/-- A complete bipartite decomposition `(X, Y)` of `G` is also a complete bipartite decomposition
of `G.reverse`. -/
theorem IsCompleteBipartite.reverse {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsCompleteBipartite X Y) : G.reverse.IsCompleteBipartite X Y :=
  ⟨hG.toIsBipartiteParts.reverse, fun x y hx hy ↦ by
    simpa only [adj_reverse] using (hG.complete hx hy).symm⟩

/-- Every complete bipartite labelled multigraph is weakly connected. -/
theorem IsCompleteBipartite.isConnected {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsCompleteBipartite X Y) : G.IsConnected := by
  rcases hG.left_nonempty with ⟨x₀, hx₀⟩
  rcases hG.right_nonempty with ⟨y₀, hy₀⟩
  have hx₀V : x₀ ∈ G.vertexSet := hG.union_eq_vertexSet ▸ Or.inl hx₀
  have hto : ∀ u ∈ G.vertexSet, ReflTransGen G.SymmAdj u y₀ := by
    intro u hu
    rcases hG.mem_or_mem hu with huX | huY
    · exact .single ((symmAdj_def G u y₀).mpr (hG.complete huX hy₀))
    · exact .tail (.single ((symmAdj_def G u x₀).mpr (hG.complete hx₀ huY).symm))
        ((symmAdj_def G x₀ y₀).mpr (hG.complete hx₀ hy₀))
  have hfrom : ∀ v ∈ G.vertexSet, ReflTransGen G.SymmAdj y₀ v := by
    intro v hv
    rcases hG.mem_or_mem hv with hvX | hvY
    · exact .single ((symmAdj_def G y₀ v).mpr (hG.complete hvX hy₀).symm)
    · exact .tail (.single ((symmAdj_def G y₀ x₀).mpr (hG.complete hx₀ hy₀).symm))
        ((symmAdj_def G x₀ v).mpr (hG.complete hx₀ hvY))
  exact (isConnected_def G).mpr ⟨⟨x₀, hx₀V⟩, fun u hu v hv ↦ (hto u hu).trans (hfrom v hv)⟩

/-- In a complete bipartite multigraph on `(X, Y)` whose cut is forward-only, directed adjacency
from `u` to `v` holds iff `u ∈ X` and `v ∈ Y`. -/
theorem IsCompleteBipartite.adj_iff_of_cutForwardOnly {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsCompleteBipartite X Y) (hfwd : G.CutForwardOnly X Y) (u v : α) :
    G.Adj u v ↔ u ∈ X ∧ v ∈ Y := by
  refine ⟨fun hadj ↦ ?_, fun ⟨huX, hvY⟩ ↦ ?_⟩
  · rcases hG.adj_between hadj with h | ⟨huY, hvX⟩
    · exact h
    · rcases (adj_def G u v).mp hadj with ⟨l, ha⟩
      exact hfwd (u, v, l) ⟨ha, Or.inr ⟨huY, hvX⟩⟩
  · rcases hG.complete huX hvY with hadj | hadj
    · exact hadj
    · rcases (adj_def G v u).mp hadj with ⟨l, ha⟩
      have hvu := hfwd (v, u, l) ⟨ha, Or.inr ⟨hvY, huX⟩⟩
      exact absurd hvu.1 (hG.disjoint.notMem_of_mem_right hvY)

/-- In a complete bipartite multigraph on `(X, Y)` whose cut is backward-only, directed adjacency
from `u` to `v` holds iff `u ∈ Y` and `v ∈ X`. -/
theorem IsCompleteBipartite.adj_iff_of_cutBackwardOnly {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsCompleteBipartite X Y) (hbwd : G.CutBackwardOnly X Y) (u v : α) :
    G.Adj u v ↔ u ∈ Y ∧ v ∈ X :=
  hG.symm.adj_iff_of_cutForwardOnly ((cutBackwardOnly_iff_comm_cutForwardOnly G X Y).mp hbwd) u v

/-- A pair `(X, Y)` of disjoint vertex subsets of `G` induces a complete bipartite subgraph when
`X, Y ⊆ G.vertexSet` and `G.induce (X ∪ Y)` is complete bipartite on `(X, Y)`. -/
def IsInducedCompleteBipartite (G : LabeledDigraph α L) (X Y : Set α) : Prop :=
  X ⊆ G.vertexSet ∧ Y ⊆ G.vertexSet ∧ Disjoint X Y ∧ (G.induce (X ∪ Y)).IsCompleteBipartite X Y

theorem isInducedCompleteBipartite_iff (G : LabeledDigraph α L) (X Y : Set α) :
    G.IsInducedCompleteBipartite X Y ↔
      X ⊆ G.vertexSet ∧ Y ⊆ G.vertexSet ∧ Disjoint X Y ∧
        (G.induce (X ∪ Y)).IsCompleteBipartite X Y := Iff.rfl

/-- Inducing a complete bipartite subgraph is symmetric in `X` and `Y`. -/
theorem IsInducedCompleteBipartite.symm {G : LabeledDigraph α L} {X Y : Set α}
    (hG : G.IsInducedCompleteBipartite X Y) : G.IsInducedCompleteBipartite Y X := by
  refine ⟨hG.2.1, hG.1, hG.2.2.1.symm, ?_⟩
  rw [union_comm Y X]
  exact hG.2.2.2.symm

/-- A triple `(Y, Z, W)` of vertex sets satisfies `IsArcInducedCompleteBipartite` in `G` when
`W ⊆ Y`, `Y` and `Z` are disjoint subsets of `G.vertexSet`, and the cut-induced subgraph
`G.arcInduce (G.cutArcs Y Z)` has vertex set `W ∪ Z` and is complete bipartite on `(W, Z)`. -/
def IsArcInducedCompleteBipartite (G : LabeledDigraph α L) (Y Z W : Set α) : Prop :=
  W ⊆ Y ∧ Y ⊆ G.vertexSet ∧ Z ⊆ G.vertexSet ∧ Disjoint Y Z ∧
    (G.arcInduce (G.cutArcs Y Z)).vertexSet = W ∪ Z ∧
    (G.arcInduce (G.cutArcs Y Z)).IsCompleteBipartite W Z

theorem isArcInducedCompleteBipartite_iff (G : LabeledDigraph α L) (Y Z W : Set α) :
    G.IsArcInducedCompleteBipartite Y Z W ↔
      W ⊆ Y ∧ Y ⊆ G.vertexSet ∧ Z ⊆ G.vertexSet ∧ Disjoint Y Z ∧
        (G.arcInduce (G.cutArcs Y Z)).vertexSet = W ∪ Z ∧
        (G.arcInduce (G.cutArcs Y Z)).IsCompleteBipartite W Z := Iff.rfl

/-- Every arc of `G` lies in the cut between two consecutive parts `X i` and `X (i + 1)` of an
`n`-indexed family of vertex sets. -/
def ConsecutiveCutsOnly {n : ℕ} (G : LabeledDigraph α L) (X : Fin n → Set α) : Prop :=
  ∀ e ∈ G.arcSet, ∃ i : Fin (n - 1),
    e ∈ G.cutArcs (X ⟨i.1, by omega⟩) (X ⟨i.1 + 1, by omega⟩)

theorem consecutiveCutsOnly_def {n : ℕ} (G : LabeledDigraph α L) (X : Fin n → Set α) :
    G.ConsecutiveCutsOnly X ↔
      ∀ e ∈ G.arcSet, ∃ i : Fin (n - 1),
        e ∈ G.cutArcs (X ⟨i.1, by omega⟩) (X ⟨i.1 + 1, by omega⟩) := Iff.rfl

/-- Having arcs only across consecutive cuts is preserved under arc reversal. -/
theorem ConsecutiveCutsOnly.reverse {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hG : G.ConsecutiveCutsOnly X) : G.reverse.ConsecutiveCutsOnly X := by
  rintro ⟨u, v, l⟩ he
  rcases hG (v, u, l) he with ⟨i, hi⟩
  exact ⟨i, (mem_cutArcs_reverse_iff G _ _ u v l).mpr hi⟩

private noncomputable def partIndex {n : ℕ} (X : Fin n → Set α) (u : α) : ℕ := by
  classical exact if h : ∃ j : Fin n, u ∈ X j then (Classical.choose h).1 else 0

private lemma partIndex_eq {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hN : G.IsNPartite X) {u : α} {k : Fin n} (hu : u ∈ X k) :
    partIndex X u = k.1 := by
  dsimp only [partIndex]
  split_ifs with h
  · exact congrArg Fin.val (hN.part_eq_of_mem (Classical.choose_spec h) hu)
  · exact absurd ⟨k, hu⟩ h

/-- If `G` is `n`-partite with arcs only in consecutive cuts and every consecutive cut is
forward-only, then `G` is directed acyclic. -/
theorem isAcyclic_of_consecutive_forward {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hN : G.IsNPartite X) (hcuts : G.ConsecutiveCutsOnly X)
    (hfwd : ∀ i : Fin (n - 1),
      G.CutForwardOnly (X ⟨i.1, by omega⟩) (X ⟨i.1 + 1, by omega⟩)) :
    G.IsAcyclic := by
  refine isAcyclic_of_strict_pot ⟨partIndex X, fun u v l ha ↦ ?_⟩
  rcases hcuts (u, v, l) ha with ⟨i, hi⟩
  rcases hfwd i (u, v, l) hi with ⟨hu, hv⟩
  rw [partIndex_eq hN hu, partIndex_eq hN hv]
  exact Nat.lt_succ_self i.1

/-- If `G` is `n`-partite with arcs only in consecutive cuts and every consecutive cut is
backward-only, then `G` is directed acyclic. -/
theorem isAcyclic_of_consecutive_backward {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hN : G.IsNPartite X) (hcuts : G.ConsecutiveCutsOnly X)
    (hbwd : ∀ i : Fin (n - 1),
      G.CutBackwardOnly (X ⟨i.1, by omega⟩) (X ⟨i.1 + 1, by omega⟩)) :
    G.IsAcyclic :=
  (isAcyclic_reverse_iff G).mp
    (isAcyclic_of_consecutive_forward hN.reverse hcuts.reverse fun i ↦
      (cutBackwardOnly_iff_reverse_cutForwardOnly G _ _).mp (hbwd i))

private lemma reflTransGen_symmAdj_mono {H G : LabeledDigraph α L} (hle : H ≤ G) {u v : α}
    (h : ReflTransGen H.SymmAdj u v) : ReflTransGen G.SymmAdj u v :=
  reflTransGen_mono
    (fun _ _ hs ↦ (symmAdj_def G _ _).mpr
      (((symmAdj_def H _ _).mp hs).elim (fun ha ↦ Or.inl (Adj.mono hle ha))
        (fun ha ↦ Or.inr (Adj.mono hle ha))))
    h

private lemma reflTransGen_symmAdj_symm {G : LabeledDigraph α L} {u v : α}
    (h : ReflTransGen G.SymmAdj u v) : ReflTransGen G.SymmAdj v u := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head step.symm ih

/-- If `2 ≤ n`, `G` is `n`-partite on `X`, the first two parts induce a complete bipartite
subgraph, and every consecutive cut `[X m, X (m + 1)]` (`1 ≤ m`) is arc-induced complete
bipartite on `(χ m, X (m + 1))`, then `G` is weakly connected. -/
theorem isConnected_of_consecutive_complete {n : ℕ} {G : LabeledDigraph α L} {X : Fin n → Set α}
    (hn : 2 ≤ n) (hN : G.IsNPartite X)
    (h01 : G.IsInducedCompleteBipartite (X ⟨0, by omega⟩) (X ⟨1, by omega⟩))
    {χ : Fin n → Set α}
    (hstep : ∀ m : Fin n, 1 ≤ m.1 → (hm : m.1 + 1 < n) →
      G.IsArcInducedCompleteBipartite (X m) (X ⟨m.1 + 1, hm⟩) (χ m)) :
    G.IsConnected := by
  rcases hN.part_nonempty ⟨0, by omega⟩ with ⟨x₀, hx₀⟩
  have hreach : ∀ (k : ℕ) (hk : k < n) (v : α),
      v ∈ X ⟨k, hk⟩ → ReflTransGen G.SymmAdj x₀ v := by
    intro k
    induction k with
    | zero =>
      intro hk v hv
      have hx₀' : x₀ ∈ (G.induce (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)).vertexSet :=
        ⟨hN.subset_vertexSet _ hx₀, Or.inl hx₀⟩
      have hv' : v ∈ (G.induce (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)).vertexSet :=
        ⟨hN.subset_vertexSet _ hv, Or.inl hv⟩
      exact reflTransGen_symmAdj_mono (G.induce_le _)
        (((isConnected_def _).mp h01.2.2.2.isConnected).2 hx₀' hv')
    | succ k ih =>
      intro hk1 v hv
      cases k with
      | zero =>
        have hx₀' : x₀ ∈ (G.induce (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)).vertexSet :=
          ⟨hN.subset_vertexSet _ hx₀, Or.inl hx₀⟩
        have hv' : v ∈ (G.induce (X ⟨0, by omega⟩ ∪ X ⟨1, by omega⟩)).vertexSet :=
          ⟨hN.subset_vertexSet _ hv, Or.inr hv⟩
        exact reflTransGen_symmAdj_mono (G.induce_le _)
          (((isConnected_def _).mp h01.2.2.2.isConnected).2 hx₀' hv')
      | succ m =>
        have hs := hstep ⟨m + 1, by omega⟩ (Nat.le_add_left 1 m) hk1
        rcases hs.2.2.2.2.2.left_nonempty with ⟨w, hw⟩
        have hxw : ReflTransGen G.SymmAdj x₀ w := ih (by omega) w (hs.1 hw)
        let Hm := G.arcInduce (G.cutArcs (X ⟨m + 1, by omega⟩) (X ⟨m + 1 + 1, hk1⟩))
        have hwH : w ∈ Hm.vertexSet := hs.2.2.2.2.1 ▸ Or.inl hw
        have hvH : v ∈ Hm.vertexSet := hs.2.2.2.2.1 ▸ Or.inr hv
        have hwv : ReflTransGen G.SymmAdj w v :=
          reflTransGen_symmAdj_mono (G.arcInduce_le _)
            (((isConnected_def _).mp hs.2.2.2.2.2.isConnected).2 hwH hvH)
        exact hxw.trans hwv
  refine (isConnected_def G).mpr ⟨⟨x₀, hN.subset_vertexSet _ hx₀⟩, fun u hu v hv ↦ ?_⟩
  rw [← hN.iUnion_eq_vertexSet, mem_iUnion] at hu hv
  rcases hu with ⟨⟨ku, hku⟩, huX⟩
  rcases hv with ⟨⟨kv, hkv⟩, hvX⟩
  exact (reflTransGen_symmAdj_symm (hreach ku hku u huX)).trans (hreach kv hkv v hvX)

end Partite

end PaperLib.Digraph.LabeledDigraph
