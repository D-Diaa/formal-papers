module

public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Finite Graphs, Disjoint Unions, and Adjacency-Closed Metric Balls

Bundled finite simple graphs `PaperLib.SimpleGraph.FiniteGraph`, bounded vertex degree, finite and
indexed disjoint unions and replications, and invariance of distances, degrees, and closed
metric balls under adjacency-closed graph embeddings.

## Main declarations

- `PaperLib.SimpleGraph.Embedding`: `exists_walk_of_adj_closed`,
  `exists_eq_of_reachable_of_adj_closed`, `reachable_iff_of_adj_closed`,
  `edist_eq_of_adj_closed`, `dist_eq_of_adj_closed`, `degree_eq_of_adj_closed`,
  `mem_closedBallFinset_iff_of_adj_closed`, `closedBallFinset_map_of_adj_closed`,
  `exists_mem_closedBallFinset_of_adj_closed`, `closedBallIsoOfAdjClosed`.
- `PaperLib.SimpleGraph.FiniteGraph`: `FiniteGraph`, `ofSimpleGraph`, `card`, `IsIso`,
  `IsBoundedDegree`, `disjUnionGraph`, `disjUnion`, `sigmaGraph`, `sigma`, `finsetDisjUnion`,
  `replicateGraph`, `replicate`, degree preservation, `IsBoundedDegree` closure, component
  embeddings, and closed-ball equivalences.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Adjacency-Closed Embeddings and Closed Metric Balls -/
namespace Embedding
section AdjClosed
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private lemma exists_walk_copy_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) {u z : W} (p : H.Walk u z) {x : V}
    (hx : f x = u) :
    ∃ (y : V) (hy : f y = z) (q : G.Walk x y), q.map f.toHom = p.copy hx.symm hy.symm := by
  induction p generalizing x with
  | nil => subst hx; exact ⟨x, rfl, .nil, rfl⟩
  | cons hadj p' ih =>
    subst hx; obtain ⟨x', rfl⟩ := hclosed x _ hadj
    obtain ⟨y, hy, q', hq'⟩ := ih rfl; subst hy
    exact ⟨y, rfl, .cons (f.map_adj_iff.mp hadj) q', by simpa using hq'⟩

/-- Every walk in `H` between `f x` and `f y` under an adjacency-closed embedding `f : G ↪g H`
lifts to a walk in `G` from `x` to `y`. -/
theorem exists_walk_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) {x y : V} (p : H.Walk (f x) (f y)) :
    ∃ q : G.Walk x y, q.map f.toHom = p := by
  obtain ⟨y', hy', q, hq⟩ := exists_walk_copy_of_adj_closed f hclosed p rfl
  obtain rfl : y' = y := f.injective hy'; exact ⟨q, hq⟩

/-- Every vertex `z` reachable from `f x` in `H` under an adjacency-closed embedding `f : G ↪g H`
lies in the range of `f` and is reachable from `x` in `G`. -/
theorem exists_eq_of_reachable_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) {x : V} {z : W}
    (hr : H.Reachable (f x) z) : ∃ y : V, f y = z ∧ G.Reachable x y := by
  obtain ⟨p⟩ := hr; obtain ⟨y, hy, q, _⟩ := exists_walk_copy_of_adj_closed f hclosed p rfl
  exact ⟨y, hy, ⟨q⟩⟩

/-- An adjacency-closed graph embedding `f : G ↪g H` preserves and reflects reachability. -/
theorem reachable_iff_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x y : V) :
    H.Reachable (f x) (f y) ↔ G.Reachable x y :=
  ⟨fun ⟨p⟩ ↦ let ⟨q, _⟩ := exists_walk_of_adj_closed f hclosed p; ⟨q⟩,
    fun hr ↦ hr.map f.toHom⟩

/-- An adjacency-closed graph embedding `f : G ↪g H` preserves extended distance `edist`. -/
theorem edist_eq_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x y : V) :
    H.edist (f x) (f y) = G.edist x y := by
  refine le_antisymm (f.toHom.edist_le x y) ?_
  rw [edist_eq_sInf (G := H), le_sInf_iff]
  rintro _ ⟨p, rfl⟩; obtain ⟨q, rfl⟩ := exists_walk_of_adj_closed f hclosed p
  simpa using q.edist_le

/-- An adjacency-closed graph embedding `f : G ↪g H` preserves graph distance `dist`. -/
theorem dist_eq_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x y : V) :
    H.dist (f x) (f y) = G.dist x y := by
  simp only [SimpleGraph.dist, edist_eq_of_adj_closed f hclosed]

/-- An adjacency-closed graph embedding `f : G ↪g H` preserves vertex degrees. -/
theorem degree_eq_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V)
    [Fintype (G.neighborSet x)] [Fintype (H.neighborSet (f x))] :
    H.degree (f x) = G.degree x :=
  f.degree_eq_of_neighborSet_subset_range fun _ hv ↦ hclosed x _ hv

section Ball
variable [Fintype V] [Fintype W]

/-- An adjacency-closed embedding preserves and reflects closed-ball membership. -/
theorem mem_closedBallFinset_iff_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) {x y : V} {r : ℕ} :
    f y ∈ H.closedBallFinset (f x) r ↔ y ∈ G.closedBallFinset x r := by
  simp only [mem_closedBallFinset, edist_eq_of_adj_closed f hclosed]

/-- Under an adjacency-closed embedding `f : G ↪g H`, the image of `G.closedBallFinset x r`
equals `H.closedBallFinset (f x) r`. -/
theorem closedBallFinset_map_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ) :
    (G.closedBallFinset x r).map f.toEmbedding = H.closedBallFinset (f x) r := by
  ext z; rw [Finset.mem_map]
  refine ⟨fun ⟨y, hy, e⟩ ↦ e ▸ (mem_closedBallFinset_iff_of_adj_closed f hclosed).mpr hy,
    fun hz ↦ ?_⟩
  rw [mem_closedBallFinset] at hz
  have hreach : H.Reachable (f x) z :=
    reachable_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top r) hz)
  obtain ⟨y, rfl, _⟩ := exists_eq_of_reachable_of_adj_closed f hclosed hreach
  exact ⟨y, mem_closedBallFinset.mpr
    ((edist_eq_of_adj_closed f hclosed x y).symm.trans_le hz), rfl⟩

/-- Every vertex in `H.closedBallFinset (f x) r` has a preimage in `G.closedBallFinset x r`. -/
theorem exists_mem_closedBallFinset_of_adj_closed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) {x : V} {r : ℕ} {z : W}
    (hz : z ∈ H.closedBallFinset (f x) r) : ∃ y ∈ G.closedBallFinset x r, f y = z := by
  rw [← closedBallFinset_map_of_adj_closed f hclosed x r, Finset.mem_map] at hz; exact hz

/-- Canonical graph isomorphism between induced closed `r`-balls around `x` and `f x` induced by
an adjacency-closed graph embedding `f : G ↪g H`. -/
@[expose] noncomputable def closedBallIsoOfAdjClosed (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ) :
    G.induce (G.closedBallFinset x r : Set V) ≃g
      H.induce (H.closedBallFinset (f x) r : Set W) where
  toFun v := ⟨f v.1, (mem_closedBallFinset_iff_of_adj_closed f hclosed).mpr v.2⟩
  invFun w :=
    ⟨Classical.choose (exists_mem_closedBallFinset_of_adj_closed f hclosed w.2),
      (Classical.choose_spec (exists_mem_closedBallFinset_of_adj_closed f hclosed w.2)).1⟩
  left_inv v := Subtype.ext <| f.injective
    (Classical.choose_spec (exists_mem_closedBallFinset_of_adj_closed f hclosed
      ((mem_closedBallFinset_iff_of_adj_closed f hclosed).mpr v.2))).2
  right_inv w := Subtype.ext
    (Classical.choose_spec (exists_mem_closedBallFinset_of_adj_closed f hclosed w.2)).2
  map_rel_iff' := by intro u v; simp

theorem closedBallIsoOfAdjClosed_def (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ)
    (v : G.closedBallFinset x r) :
    closedBallIsoOfAdjClosed f hclosed x r v =
      ⟨f v.1, (mem_closedBallFinset_iff_of_adj_closed f hclosed).mpr v.2⟩ := rfl

@[simp↓, grind =] theorem closedBallIsoOfAdjClosed_apply (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ)
    (v : G.closedBallFinset x r) :
    (closedBallIsoOfAdjClosed f hclosed x r v : W) = f v.1 := rfl

/-- `PaperLib.SimpleGraph.Embedding.closedBallIsoOfAdjClosed` maps the ball center `x` to `f x`. -/
theorem closedBallIsoOfAdjClosed_center (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ) :
    closedBallIsoOfAdjClosed f hclosed x r ⟨x, G.self_mem_closedBallFinset x r⟩ =
      ⟨f x, H.self_mem_closedBallFinset (f x) r⟩ := rfl

@[simp↓, grind =] theorem closedBallIsoOfAdjClosed_symm_apply (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ) {y : V}
    (hy : f y ∈ (H.closedBallFinset (f x) r : Set W)) :
    ((closedBallIsoOfAdjClosed f hclosed x r).symm ⟨f y, hy⟩ : V) = y :=
  f.injective ((closedBallIsoOfAdjClosed_apply f hclosed x r _).symm.trans
    (congrArg Subtype.val
      ((closedBallIsoOfAdjClosed f hclosed x r).apply_symm_apply ⟨f y, hy⟩)))

/-- The inverse of `PaperLib.SimpleGraph.Embedding.closedBallIsoOfAdjClosed` maps `f x` back to
`x`. -/
theorem closedBallIsoOfAdjClosed_symm_center (f : G ↪g H)
    (hclosed : ∀ u v, H.Adj (f u) v → ∃ w, f w = v) (x : V) (r : ℕ) :
    (closedBallIsoOfAdjClosed f hclosed x r).symm ⟨f x, H.self_mem_closedBallFinset (f x) r⟩ =
      ⟨x, G.self_mem_closedBallFinset x r⟩ :=
  Subtype.ext (closedBallIsoOfAdjClosed_symm_apply f hclosed x r _)

end Ball
end AdjClosed
end Embedding

/-! ### Bundled Finite Graphs -/

/-- A finite simple graph bundling a finite vertex type `V`, decidable vertex equality, a
`SimpleGraph V`, and decidable adjacency. -/
structure FiniteGraph where
  /-- The vertex type of the finite graph. -/
  V : Type
  /-- Finiteness witness for the vertex type. -/
  [fintypeV : Fintype V]
  /-- Decidable equality witness for the vertex type. -/
  [decEqV : DecidableEq V]
  /-- The underlying simple graph on `V`. -/
  graph : SimpleGraph V
  /-- Decidability witness for graph adjacency. -/
  [decRel : DecidableRel graph.Adj]

attribute [instance] FiniteGraph.fintypeV FiniteGraph.decEqV FiniteGraph.decRel

namespace FiniteGraph
/-- Package a `SimpleGraph V` over a finite vertex type as a `FiniteGraph`. -/
@[expose] def ofSimpleGraph {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : FiniteGraph := ⟨V, G⟩

theorem ofSimpleGraph_def {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ofSimpleGraph G = ⟨V, G⟩ := rfl

/-- Number of vertices of a `FiniteGraph`. -/
@[expose] def card (G : FiniteGraph) : ℕ := Fintype.card G.V

theorem card_def (G : FiniteGraph) : G.card = Fintype.card G.V := rfl

@[simp, grind =] theorem card_ofSimpleGraph {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (ofSimpleGraph G).card = Fintype.card V := rfl

/-- Two `FiniteGraph`s are isomorphic when there is a graph isomorphism
`G₁.graph ≃g G₂.graph`. -/
@[expose] def IsIso (G₁ G₂ : FiniteGraph) : Prop := Nonempty (G₁.graph ≃g G₂.graph)

theorem isIso_def (G₁ G₂ : FiniteGraph) :
    G₁.IsIso G₂ = Nonempty (G₁.graph ≃g G₂.graph) := rfl

@[simp, grind =] theorem isIso_iff {G₁ G₂ : FiniteGraph} :
    G₁.IsIso G₂ ↔ Nonempty (G₁.graph ≃g G₂.graph) := Iff.rfl

/-- Lift an explicit graph isomorphism `G₁.graph ≃g G₂.graph` to `G₁.IsIso G₂`. -/
theorem IsIso.of_iso {G₁ G₂ : FiniteGraph} (e : G₁.graph ≃g G₂.graph) :
    G₁.IsIso G₂ := ⟨e⟩

/-- Reflexivity of `PaperLib.SimpleGraph.FiniteGraph.IsIso`. -/
@[refl] theorem IsIso.refl (G : FiniteGraph) : G.IsIso G := ⟨Iso.refl⟩

/-- Symmetry of `PaperLib.SimpleGraph.FiniteGraph.IsIso`. -/
@[symm] theorem IsIso.symm {G₁ G₂ : FiniteGraph} (h : G₁.IsIso G₂) : G₂.IsIso G₁ :=
  h.elim fun e ↦ ⟨e.symm⟩

/-- Transitivity of `PaperLib.SimpleGraph.FiniteGraph.IsIso`. -/
@[trans] theorem IsIso.trans {G₁ G₂ G₃ : FiniteGraph} (h₁ : G₁.IsIso G₂)
    (h₂ : G₂.IsIso G₃) : G₁.IsIso G₃ :=
  h₁.elim fun e₁ ↦ h₂.elim fun e₂ ↦ ⟨e₁.trans e₂⟩

/-- `PaperLib.SimpleGraph.FiniteGraph.IsIso` is an equivalence relation on `FiniteGraph`. -/
theorem IsIso.equivalence : Equivalence IsIso :=
  ⟨IsIso.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Isomorphic finite graphs have equal vertex counts. -/
theorem IsIso.card_eq {G₁ G₂ : FiniteGraph} (h : G₁.IsIso G₂) : G₁.card = G₂.card :=
  h.elim fun e ↦ e.card_eq

/-- A `FiniteGraph` has degree bounded by `D` when its vertex type is nonempty and every vertex
has degree at most `D`. -/
@[expose] def IsBoundedDegree (D : ℕ) (G : FiniteGraph) : Prop :=
  Nonempty G.V ∧ ∀ v : G.V, G.graph.degree v ≤ D

theorem isBoundedDegree_def (D : ℕ) (G : FiniteGraph) :
    IsBoundedDegree D G = (Nonempty G.V ∧ ∀ v : G.V, G.graph.degree v ≤ D) := rfl

@[grind =] theorem isBoundedDegree_iff {D : ℕ} {G : FiniteGraph} :
    IsBoundedDegree D G ↔ Nonempty G.V ∧ ∀ v : G.V, G.graph.degree v ≤ D := Iff.rfl

/-- A bounded-degree `FiniteGraph` has a nonempty vertex type. -/
theorem IsBoundedDegree.nonempty {D : ℕ} {G : FiniteGraph} (h : IsBoundedDegree D G) :
    Nonempty G.V := h.1

/-- A bounded-degree `FiniteGraph` has positive cardinality. -/
theorem IsBoundedDegree.card_pos {D : ℕ} {G : FiniteGraph} (h : IsBoundedDegree D G) :
    0 < G.card := Fintype.card_pos_iff.mpr h.1

/-- Every vertex of a `D`-bounded-degree `FiniteGraph` has degree at most `D`. -/
theorem IsBoundedDegree.degree_le {D : ℕ} {G : FiniteGraph} (h : IsBoundedDegree D G) (v : G.V) :
    G.graph.degree v ≤ D := h.2 v

/-- Degree bounds are monotone upward in `D`. -/
theorem IsBoundedDegree.mono {D₁ D₂ : ℕ} {G : FiniteGraph} (h : IsBoundedDegree D₁ G)
    (hD : D₁ ≤ D₂) : IsBoundedDegree D₂ G := ⟨h.1, fun v ↦ (h.2 v).trans hD⟩

/-- Bounded degree is invariant under `FiniteGraph.IsIso`. -/
theorem IsIso.isBoundedDegree_iff {G₁ G₂ : FiniteGraph} (hiso : G₁.IsIso G₂) (D : ℕ) :
    IsBoundedDegree D G₁ ↔ IsBoundedDegree D G₂ := by
  obtain ⟨e⟩ := hiso
  refine ⟨fun ⟨hne, hdeg⟩ ↦ ⟨e.toEquiv.nonempty_congr.mp hne, fun w ↦ ?_⟩,
    fun ⟨hne, hdeg⟩ ↦ ⟨e.toEquiv.nonempty_congr.mpr hne, fun v ↦ ?_⟩⟩
  · simpa [e.degree_eq] using hdeg (e.symm w)
  · simpa using hdeg (e v)

/-- There exists a finite graph on a nontrivial vertex type with degree bounded by `1`. -/
theorem exists_isBoundedDegree_nontrivial :
    ∃ G : FiniteGraph, Nontrivial G.V ∧ IsBoundedDegree 1 G :=
  ⟨⟨Fin 3, (⊥ : SimpleGraph (Fin 3))⟩, inferInstance,
    ⟨inferInstance, fun v ↦ by simp⟩⟩

/-- There exists a finite graph on a nontrivial vertex type whose degree is not bounded by `1`. -/
theorem exists_not_isBoundedDegree_nontrivial :
    ∃ G : FiniteGraph, Nontrivial G.V ∧ ¬ IsBoundedDegree 1 G :=
  ⟨⟨Fin 3, (⊤ : SimpleGraph (Fin 3))⟩, inferInstance,
    fun h ↦ by have hle := h.degree_le 0; simp at hle⟩

/-! ### Disjoint Unions and Replication -/

/-- Underlying `SimpleGraph` for the binary disjoint union of `G₁` and `G₂`. -/
@[expose] def disjUnionGraph (G₁ G₂ : FiniteGraph) : SimpleGraph (G₁.V ⊕ G₂.V) :=
  G₁.graph ⊕g G₂.graph

theorem disjUnionGraph_def (G₁ G₂ : FiniteGraph) :
    disjUnionGraph G₁ G₂ = G₁.graph ⊕g G₂.graph := rfl

/-- Decidable adjacency instance for `FiniteGraph.disjUnionGraph`. -/
instance instDecidableRelDisjUnionGraphAdj (G₁ G₂ : FiniteGraph) :
    DecidableRel (disjUnionGraph G₁ G₂).Adj
  | .inl u, .inl v => decidable_of_iff (G₁.graph.Adj u v) (Iff.symm sum_adj_inl)
  | .inr u, .inr v => decidable_of_iff (G₂.graph.Adj u v) (Iff.symm sum_adj_inr)
  | .inl u, .inr v => isFalse (not_adj_sum_inl_inr u v)
  | .inr u, .inl v => isFalse fun h ↦ not_adj_sum_inl_inr v u h.symm

/-- Binary disjoint union of two `FiniteGraph`s. -/
@[expose, reducible] def disjUnion (G₁ G₂ : FiniteGraph) : FiniteGraph where
  V := G₁.V ⊕ G₂.V
  graph := disjUnionGraph G₁ G₂

theorem disjUnion_def (G₁ G₂ : FiniteGraph) :
    G₁.disjUnion G₂ = ⟨G₁.V ⊕ G₂.V, disjUnionGraph G₁ G₂⟩ := rfl

@[simp, grind =] theorem card_disjUnion (G₁ G₂ : FiniteGraph) :
    (G₁.disjUnion G₂).card = G₁.card + G₂.card := Fintype.card_sum

@[simp↓, grind =] theorem disjUnion_adj_inl_inl (G₁ G₂ : FiniteGraph) (u v : G₁.V) :
    (G₁.disjUnion G₂).graph.Adj (.inl u) (.inl v) ↔ G₁.graph.Adj u v := sum_adj_inl

@[simp↓, grind =] theorem disjUnion_adj_inr_inr (G₁ G₂ : FiniteGraph) (u v : G₂.V) :
    (G₁.disjUnion G₂).graph.Adj (.inr u) (.inr v) ↔ G₂.graph.Adj u v := sum_adj_inr

@[simp↓, grind .] theorem not_disjUnion_adj_inl_inr (G₁ G₂ : FiniteGraph)
    (u : G₁.V) (v : G₂.V) :
    ¬ (G₁.disjUnion G₂).graph.Adj (.inl u) (.inr v) := not_adj_sum_inl_inr u v

@[simp↓, grind .] theorem not_disjUnion_adj_inr_inl (G₁ G₂ : FiniteGraph)
    (u : G₂.V) (v : G₁.V) :
    ¬ (G₁.disjUnion G₂).graph.Adj (.inr u) (.inl v) := by simp [disjUnionGraph]

/-- Underlying `SimpleGraph` for the sigma disjoint union of `G : ι → FiniteGraph`. -/
@[expose] def sigmaGraph {ι : Type*} (G : ι → FiniteGraph) : SimpleGraph (Σ i, (G i).V) where
  Adj x y := ∃ h : x.1 = y.1, (G y.1).graph.Adj (h ▸ x.2) y.2
  symm := ⟨by
    rintro ⟨i, u⟩ ⟨j, v⟩ ⟨h, hadj⟩; dsimp at h hadj; subst h
    exact ⟨rfl, hadj.symm⟩⟩
  loopless := ⟨fun x ⟨_, hadj⟩ ↦ (G x.1).graph.loopless.irrefl x.2 hadj⟩

theorem sigmaGraph_adj_def {ι : Type*} (G : ι → FiniteGraph) (x y : Σ i, (G i).V) :
    (sigmaGraph G).Adj x y = ∃ h : x.1 = y.1, (G y.1).graph.Adj (h ▸ x.2) y.2 := rfl

/-- Decidable adjacency instance for `FiniteGraph.sigmaGraph`. -/
instance instDecidableRelSigmaGraphAdj {ι : Type*} [DecidableEq ι] (G : ι → FiniteGraph) :
    DecidableRel (sigmaGraph G).Adj
  | ⟨i, u⟩, ⟨j, v⟩ =>
    if h : i = j then decidable_of_iff ((G j).graph.Adj (h ▸ u) v)
      ⟨fun hadj ↦ ⟨h, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    else isFalse fun ⟨hij, _⟩ ↦ h hij

section Sigma
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Disjoint union of a finite family `G : ι → FiniteGraph` over `Σ i, (G i).V`. -/
@[expose, reducible] def sigma (G : ι → FiniteGraph) : FiniteGraph where
  V := Σ i, (G i).V
  graph := sigmaGraph G

theorem sigma_def (G : ι → FiniteGraph) :
    FiniteGraph.sigma G = ⟨Σ i, (G i).V, sigmaGraph G⟩ := rfl

@[simp, grind =] theorem card_sigma (G : ι → FiniteGraph) :
    (FiniteGraph.sigma G).card = ∑ i : ι, (G i).card := Fintype.card_sigma

@[simp↓, grind =] theorem sigma_adj_mk_mk (G : ι → FiniteGraph) (i : ι) (u v : (G i).V) :
    (FiniteGraph.sigma G).graph.Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (G i).graph.Adj u v :=
  ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

@[simp↓, grind .] theorem not_sigma_adj_of_ne (G : ι → FiniteGraph) {i j : ι} (hij : i ≠ j)
    (u : (G i).V) (v : (G j).V) :
    ¬ (FiniteGraph.sigma G).graph.Adj ⟨i, u⟩ ⟨j, v⟩ := fun ⟨h, _⟩ ↦ hij h

end Sigma

/-- Finite-set indexed disjoint union of `G : α → FiniteGraph` over `S : Finset α`, indexed by
`Fin S.card` via `S.equivFin.symm`. -/
@[expose] noncomputable def finsetDisjUnion {α : Type*} (S : Finset α) (G : α → FiniteGraph) :
    FiniteGraph :=
  FiniteGraph.sigma fun i : Fin S.card ↦ G (S.equivFin.symm i).1

theorem finsetDisjUnion_def {α : Type*} (S : Finset α) (G : α → FiniteGraph) :
    finsetDisjUnion S G =
      FiniteGraph.sigma fun i : Fin S.card ↦ G (S.equivFin.symm i).1 := rfl

@[simp, grind =] theorem card_finsetDisjUnion {α : Type*} (S : Finset α)
    (G : α → FiniteGraph) :
    (finsetDisjUnion S G).card = ∑ x ∈ S, (G x).card := by
  rw [finsetDisjUnion_def, card_sigma,
    Fintype.sum_equiv S.equivFin.symm _ (fun x : S ↦ (G x.1).card) fun _ ↦ rfl]
  exact Finset.sum_coe_sort S fun x ↦ (G x).card

/-- Underlying `SimpleGraph` on `Fin k × G.V` consisting of `k` disjoint copies of `G`. -/
@[expose] def replicateGraph (k : ℕ) (G : FiniteGraph) : SimpleGraph (Fin k × G.V) where
  Adj u v := u.1 = v.1 ∧ G.graph.Adj u.2 v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.graph.loopless.irrefl _ h.2⟩

theorem replicateGraph_adj_def (k : ℕ) (G : FiniteGraph) (u v : Fin k × G.V) :
    (replicateGraph k G).Adj u v = (u.1 = v.1 ∧ G.graph.Adj u.2 v.2) := rfl

/-- Decidable adjacency instance for `FiniteGraph.replicateGraph`. -/
instance instDecidableRelReplicateGraphAdj (k : ℕ) (G : FiniteGraph) :
    DecidableRel (replicateGraph k G).Adj := fun _ _ ↦ instDecidableAnd

/-- Disjoint union of `k` identical copies of `G : FiniteGraph`. -/
@[expose, reducible] def replicate (k : ℕ) (G : FiniteGraph) : FiniteGraph where
  V := Fin k × G.V
  graph := replicateGraph k G

theorem replicate_def (k : ℕ) (G : FiniteGraph) :
    replicate k G = ⟨Fin k × G.V, replicateGraph k G⟩ := rfl

@[simp, grind =] theorem card_replicate (k : ℕ) (G : FiniteGraph) :
    (replicate k G).card = k * G.card := by
  rw [card_def, replicate_def]; simp [card_def]

@[simp↓, grind =] theorem replicate_adj (k : ℕ) (G : FiniteGraph) (u v : Fin k × G.V) :
    (replicate k G).graph.Adj u v ↔ u.1 = v.1 ∧ G.graph.Adj u.2 v.2 := Iff.rfl

/-! ### Component Embeddings, Degree Preservation, and Closed-Ball Equivalences -/

/-- Canonical embedding of `G₁` into the left summand of `G₁.disjUnion G₂`. -/
@[expose] def disjUnionInlEmb (G₁ G₂ : FiniteGraph) : G₁.graph ↪g (G₁.disjUnion G₂).graph where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := sum_adj_inl

theorem disjUnionInlEmb_def (G₁ G₂ : FiniteGraph) (v : G₁.V) :
    disjUnionInlEmb G₁ G₂ v = .inl v := rfl

@[simp↓, grind =] theorem disjUnionInlEmb_apply (G₁ G₂ : FiniteGraph) (v : G₁.V) :
    disjUnionInlEmb G₁ G₂ v = .inl v := rfl

/-- `disjUnionInlEmb G₁ G₂` is adjacency-closed in `G₁.disjUnion G₂`. -/
theorem disjUnionInlEmb_adj_closed (G₁ G₂ : FiniteGraph) :
    ∀ u v, (G₁.disjUnion G₂).graph.Adj (disjUnionInlEmb G₁ G₂ u) v →
      ∃ w, disjUnionInlEmb G₁ G₂ w = v
  | _, .inl v, _ => ⟨v, rfl⟩
  | u, .inr v, h => absurd h (not_disjUnion_adj_inl_inr G₁ G₂ u v)

/-- Canonical embedding of `G₂` into the right summand of `G₁.disjUnion G₂`. -/
@[expose] def disjUnionInrEmb (G₁ G₂ : FiniteGraph) : G₂.graph ↪g (G₁.disjUnion G₂).graph where
  toFun := Sum.inr
  inj' := Sum.inr_injective
  map_rel_iff' := sum_adj_inr

theorem disjUnionInrEmb_def (G₁ G₂ : FiniteGraph) (v : G₂.V) :
    disjUnionInrEmb G₁ G₂ v = .inr v := rfl

@[simp↓, grind =] theorem disjUnionInrEmb_apply (G₁ G₂ : FiniteGraph) (v : G₂.V) :
    disjUnionInrEmb G₁ G₂ v = .inr v := rfl

/-- `disjUnionInrEmb G₁ G₂` is adjacency-closed in `G₁.disjUnion G₂`. -/
theorem disjUnionInrEmb_adj_closed (G₁ G₂ : FiniteGraph) :
    ∀ u v, (G₁.disjUnion G₂).graph.Adj (disjUnionInrEmb G₁ G₂ u) v →
      ∃ w, disjUnionInrEmb G₁ G₂ w = v
  | u, .inl v, h => absurd h (not_disjUnion_adj_inr_inl G₁ G₂ u v)
  | _, .inr v, _ => ⟨v, rfl⟩

section SigmaEmb
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Canonical embedding of the `i`-th summand `G i` into `FiniteGraph.sigma G`. -/
@[expose] def sigmaEmb (G : ι → FiniteGraph) (i : ι) :
    (G i).graph ↪g (FiniteGraph.sigma G).graph where
  toEmbedding := ⟨fun v ↦ ⟨i, v⟩, fun _ _ h ↦ by cases h; rfl⟩
  map_rel_iff' := by
    intro a b; dsimp only; exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

theorem sigmaEmb_def (G : ι → FiniteGraph) (i : ι) (v : (G i).V) :
    sigmaEmb G i v = ⟨i, v⟩ := rfl

@[simp↓, grind =] theorem sigmaEmb_apply (G : ι → FiniteGraph) (i : ι) (v : (G i).V) :
    sigmaEmb G i v = ⟨i, v⟩ := rfl

/-- `sigmaEmb G i` is adjacency-closed in `FiniteGraph.sigma G`. -/
theorem sigmaEmb_adj_closed (G : ι → FiniteGraph) (i : ι) :
    ∀ u v, (FiniteGraph.sigma G).graph.Adj (sigmaEmb G i u) v →
      ∃ w, sigmaEmb G i w = v := by
  rintro u ⟨j, v⟩ h; by_cases hij : i = j
  · subst hij; exact ⟨v, rfl⟩
  · exact absurd h (not_sigma_adj_of_ne G hij u v)

end SigmaEmb

/-- Canonical embedding of `G` into the `i`-th copy inside `replicate k G`. -/
@[expose] def replicateEmb (k : ℕ) (G : FiniteGraph) (i : Fin k) :
    G.graph ↪g (replicate k G).graph where
  toEmbedding := ⟨fun v ↦ (i, v), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  map_rel_iff' := ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

theorem replicateEmb_def (k : ℕ) (G : FiniteGraph) (i : Fin k) (v : G.V) :
    replicateEmb k G i v = (i, v) := rfl

@[simp↓, grind =] theorem replicateEmb_apply (k : ℕ) (G : FiniteGraph) (i : Fin k) (v : G.V) :
    replicateEmb k G i v = (i, v) := rfl

/-- `replicateEmb k G i` is adjacency-closed in `replicate k G`. -/
theorem replicateEmb_adj_closed (k : ℕ) (G : FiniteGraph) (i : Fin k) :
    ∀ u v, (replicate k G).graph.Adj (replicateEmb k G i u) v →
      ∃ w, replicateEmb k G i w = v := by
  rintro u ⟨j, v⟩ ⟨hij, _⟩; rw [replicateEmb_apply] at hij; dsimp at hij; subst hij
  exact ⟨v, rfl⟩

/-- Vertex degree is preserved under left inclusion into `G₁.disjUnion G₂`. -/
@[simp↓] theorem degree_disjUnion_inl (G₁ G₂ : FiniteGraph) (v : G₁.V) :
    (G₁.disjUnion G₂).graph.degree (.inl v) = G₁.graph.degree v :=
  Embedding.degree_eq_of_adj_closed (disjUnionInlEmb G₁ G₂) (disjUnionInlEmb_adj_closed G₁ G₂) v

/-- Vertex degree is preserved under right inclusion into `G₁.disjUnion G₂`. -/
@[simp↓] theorem degree_disjUnion_inr (G₁ G₂ : FiniteGraph) (v : G₂.V) :
    (G₁.disjUnion G₂).graph.degree (.inr v) = G₂.graph.degree v :=
  Embedding.degree_eq_of_adj_closed (disjUnionInrEmb G₁ G₂) (disjUnionInrEmb_adj_closed G₁ G₂) v

/-- Vertex degree is preserved under component inclusion into `FiniteGraph.sigma G`. -/
@[simp↓] theorem degree_sigma {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → FiniteGraph)
    (i : ι) (v : (G i).V) : (FiniteGraph.sigma G).graph.degree ⟨i, v⟩ = (G i).graph.degree v :=
  Embedding.degree_eq_of_adj_closed (sigmaEmb G i) (sigmaEmb_adj_closed G i) v

/-- Vertex degree is preserved under copy inclusion into `replicate k G`. -/
@[simp↓] theorem degree_replicate (k : ℕ) (G : FiniteGraph) (i : Fin k) (v : G.V) :
    (replicate k G).graph.degree (i, v) = G.graph.degree v :=
  Embedding.degree_eq_of_adj_closed (replicateEmb k G i) (replicateEmb_adj_closed k G i) v

/-- Binary disjoint union preserves bounded degree `D`. -/
theorem IsBoundedDegree.disjUnion {D : ℕ} {G₁ G₂ : FiniteGraph}
    (h₁ : IsBoundedDegree D G₁) (h₂ : IsBoundedDegree D G₂) :
    IsBoundedDegree D (G₁.disjUnion G₂) :=
  ⟨⟨.inl h₁.nonempty.some⟩, fun
    | .inl u => by rw [degree_disjUnion_inl]; exact h₁.degree_le u
    | .inr u => by rw [degree_disjUnion_inr]; exact h₂.degree_le u⟩

/-- Nonempty finite indexed disjoint union preserves bounded degree `D`. -/
theorem IsBoundedDegree.sigma {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {D : ℕ}
    {G : ι → FiniteGraph} (h : ∀ i, IsBoundedDegree D (G i)) :
    IsBoundedDegree D (FiniteGraph.sigma G) :=
  ⟨⟨⟨Classical.arbitrary ι, (h _).nonempty.some⟩⟩, fun ⟨i, v⟩ ↦ by
    rw [degree_sigma]; exact (h i).degree_le v⟩

/-- Nonempty `Finset`-indexed disjoint union preserves bounded degree `D`. -/
theorem IsBoundedDegree.finsetDisjUnion {α : Type*} {S : Finset α} (hS : S.Nonempty)
    {D : ℕ} {G : α → FiniteGraph} (h : ∀ x ∈ S, IsBoundedDegree D (G x)) :
    IsBoundedDegree D (finsetDisjUnion S G) := by
  have : Nonempty (Fin S.card) := ⟨⟨0, hS.card_pos⟩⟩; rw [finsetDisjUnion_def]
  exact IsBoundedDegree.sigma fun i ↦ h (S.equivFin.symm i).1 (S.equivFin.symm i).2

/-- Positive-count replication preserves bounded degree `D`. -/
theorem IsBoundedDegree.replicate {k D : ℕ} (hk : 0 < k) {G : FiniteGraph}
    (h : IsBoundedDegree D G) : IsBoundedDegree D (replicate k G) :=
  ⟨⟨(⟨0, hk⟩, h.nonempty.some)⟩, fun ⟨_, v⟩ ↦ by
    rw [degree_replicate]; exact h.degree_le v⟩

/-- Closed-ball membership in `G₁` corresponds to closed-ball membership in
`G₁.disjUnion G₂`. -/
theorem mem_closedBall_disjUnion_inl {G₁ G₂ : FiniteGraph} {x y : G₁.V} {r : ℕ} :
    (.inl y : (G₁.disjUnion G₂).V) ∈
      (G₁.disjUnion G₂).graph.closedBallFinset (.inl x) r ↔
      y ∈ G₁.graph.closedBallFinset x r :=
  Embedding.mem_closedBallFinset_iff_of_adj_closed (disjUnionInlEmb G₁ G₂)
    (disjUnionInlEmb_adj_closed G₁ G₂)

/-- No vertex of `G₂` lies in a closed ball of `G₁.disjUnion G₂` centered in `G₁`. -/
theorem not_mem_closedBall_disjUnion_inl_inr {G₁ G₂ : FiniteGraph}
    {x : G₁.V} {z : G₂.V} {r : ℕ}
    (hz : (.inr z : (G₁.disjUnion G₂).V) ∈
      (G₁.disjUnion G₂).graph.closedBallFinset (.inl x) r) : False := by
  obtain ⟨_, _, hy⟩ := Embedding.exists_mem_closedBallFinset_of_adj_closed
    (disjUnionInlEmb G₁ G₂) (disjUnionInlEmb_adj_closed G₁ G₂) hz
  rw [disjUnionInlEmb_apply] at hy; cases hy

/-- Canonical equivalence between the closed `r`-ball around `x` in `G₁` and around `Sum.inl x`
in `G₁.disjUnion G₂`. -/
@[expose] def closedBallEquivDisjUnionInl (G₁ G₂ : FiniteGraph) (x : G₁.V) (r : ℕ) :
    G₁.graph.induce (G₁.graph.closedBallFinset x r : Set G₁.V) ≃g
      (G₁.disjUnion G₂).graph.induce
        ((G₁.disjUnion G₂).graph.closedBallFinset (.inl x) r :
          Set (G₁.disjUnion G₂).V) where
  toFun v := ⟨.inl v.1, mem_closedBall_disjUnion_inl.mpr v.2⟩
  invFun
    | ⟨.inl y, hy⟩ => ⟨y, mem_closedBall_disjUnion_inl.mp hy⟩
    | ⟨.inr _, hy⟩ => False.elim <| not_mem_closedBall_disjUnion_inl_inr hy
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, hy⟩ => False.elim <| not_mem_closedBall_disjUnion_inl_inr hy
  map_rel_iff' := by intro _ _; simp only [induce_adj]; exact sum_adj_inl

theorem closedBallEquivDisjUnionInl_def (G₁ G₂ : FiniteGraph) (x : G₁.V) (r : ℕ)
    (v : G₁.graph.closedBallFinset x r) :
    (G₁.closedBallEquivDisjUnionInl G₂ x r v : (G₁.disjUnion G₂).V) = .inl v.1 := rfl

@[simp↓] theorem closedBallEquivDisjUnionInl_apply (G₁ G₂ : FiniteGraph) (x : G₁.V)
    (r : ℕ) (v : G₁.graph.closedBallFinset x r) :
    (G₁.closedBallEquivDisjUnionInl G₂ x r v : (G₁.disjUnion G₂).V) = .inl v.1 := rfl

@[simp↓] theorem closedBallEquivDisjUnionInl_symm_apply (G₁ G₂ : FiniteGraph) (x : G₁.V)
    (r : ℕ) {y : G₁.V} (hy : (.inl y : (G₁.disjUnion G₂).V) ∈
      ((G₁.disjUnion G₂).graph.closedBallFinset (.inl x) r : Set (G₁.disjUnion G₂).V)) :
    ((G₁.closedBallEquivDisjUnionInl G₂ x r).symm ⟨.inl y, hy⟩ : G₁.V) = y := rfl

/-- `closedBallEquivDisjUnionInl` sends the ball center `x` to `Sum.inl x`. -/
theorem closedBallEquivDisjUnionInl_center (G₁ G₂ : FiniteGraph) (x : G₁.V) (r : ℕ) :
    G₁.closedBallEquivDisjUnionInl G₂ x r ⟨x, G₁.graph.self_mem_closedBallFinset x r⟩ =
      ⟨.inl x, (G₁.disjUnion G₂).graph.self_mem_closedBallFinset (.inl x) r⟩ := rfl

/-- The inverse of `closedBallEquivDisjUnionInl` sends `Sum.inl x` back to `x`. -/
theorem closedBallEquivDisjUnionInl_symm_center (G₁ G₂ : FiniteGraph) (x : G₁.V) (r : ℕ) :
    (G₁.closedBallEquivDisjUnionInl G₂ x r).symm
      ⟨.inl x, (G₁.disjUnion G₂).graph.self_mem_closedBallFinset (.inl x) r⟩ =
      ⟨x, G₁.graph.self_mem_closedBallFinset x r⟩ := rfl

/-- Closed-ball membership in `G₂` corresponds to closed-ball membership in
`G₁.disjUnion G₂`. -/
theorem mem_closedBall_disjUnion_inr {G₁ G₂ : FiniteGraph} {x y : G₂.V} {r : ℕ} :
    (.inr y : (G₁.disjUnion G₂).V) ∈
      (G₁.disjUnion G₂).graph.closedBallFinset (.inr x) r ↔
      y ∈ G₂.graph.closedBallFinset x r :=
  Embedding.mem_closedBallFinset_iff_of_adj_closed (disjUnionInrEmb G₁ G₂)
    (disjUnionInrEmb_adj_closed G₁ G₂)

/-- No vertex of `G₁` lies in a closed ball of `G₁.disjUnion G₂` centered in `G₂`. -/
theorem not_mem_closedBall_disjUnion_inr_inl {G₁ G₂ : FiniteGraph}
    {x : G₂.V} {z : G₁.V} {r : ℕ}
    (hz : (.inl z : (G₁.disjUnion G₂).V) ∈
      (G₁.disjUnion G₂).graph.closedBallFinset (.inr x) r) : False := by
  obtain ⟨_, _, hy⟩ := Embedding.exists_mem_closedBallFinset_of_adj_closed
    (disjUnionInrEmb G₁ G₂) (disjUnionInrEmb_adj_closed G₁ G₂) hz
  rw [disjUnionInrEmb_apply] at hy; cases hy

/-- Canonical equivalence between the closed `r`-ball around `x` in `G₂` and around `Sum.inr x`
in `G₁.disjUnion G₂`. -/
@[expose] def closedBallEquivDisjUnionInr (G₁ G₂ : FiniteGraph) (x : G₂.V) (r : ℕ) :
    G₂.graph.induce (G₂.graph.closedBallFinset x r : Set G₂.V) ≃g
      (G₁.disjUnion G₂).graph.induce
        ((G₁.disjUnion G₂).graph.closedBallFinset (.inr x) r :
          Set (G₁.disjUnion G₂).V) where
  toFun v := ⟨.inr v.1, mem_closedBall_disjUnion_inr.mpr v.2⟩
  invFun
    | ⟨.inl _, hy⟩ => False.elim <| not_mem_closedBall_disjUnion_inr_inl hy
    | ⟨.inr y, hy⟩ => ⟨y, mem_closedBall_disjUnion_inr.mp hy⟩
  left_inv _ := rfl
  right_inv
    | ⟨.inl _, hy⟩ => False.elim <| not_mem_closedBall_disjUnion_inr_inl hy
    | ⟨.inr _, _⟩ => rfl
  map_rel_iff' := by intro _ _; simp only [induce_adj]; exact sum_adj_inr

theorem closedBallEquivDisjUnionInr_def (G₁ G₂ : FiniteGraph) (x : G₂.V) (r : ℕ)
    (v : G₂.graph.closedBallFinset x r) :
    (G₁.closedBallEquivDisjUnionInr G₂ x r v : (G₁.disjUnion G₂).V) = .inr v.1 := rfl

@[simp↓] theorem closedBallEquivDisjUnionInr_apply (G₁ G₂ : FiniteGraph) (x : G₂.V)
    (r : ℕ) (v : G₂.graph.closedBallFinset x r) :
    (G₁.closedBallEquivDisjUnionInr G₂ x r v : (G₁.disjUnion G₂).V) = .inr v.1 := rfl

@[simp↓] theorem closedBallEquivDisjUnionInr_symm_apply (G₁ G₂ : FiniteGraph) (x : G₂.V)
    (r : ℕ) {y : G₂.V} (hy : (.inr y : (G₁.disjUnion G₂).V) ∈
      ((G₁.disjUnion G₂).graph.closedBallFinset (.inr x) r : Set (G₁.disjUnion G₂).V)) :
    ((G₁.closedBallEquivDisjUnionInr G₂ x r).symm ⟨.inr y, hy⟩ : G₂.V) = y := rfl

/-- `closedBallEquivDisjUnionInr` sends the ball center `x` to `Sum.inr x`. -/
theorem closedBallEquivDisjUnionInr_center (G₁ G₂ : FiniteGraph) (x : G₂.V) (r : ℕ) :
    G₁.closedBallEquivDisjUnionInr G₂ x r ⟨x, G₂.graph.self_mem_closedBallFinset x r⟩ =
      ⟨.inr x, (G₁.disjUnion G₂).graph.self_mem_closedBallFinset (.inr x) r⟩ := rfl

/-- The inverse of `closedBallEquivDisjUnionInr` sends `Sum.inr x` back to `x`. -/
theorem closedBallEquivDisjUnionInr_symm_center (G₁ G₂ : FiniteGraph) (x : G₂.V) (r : ℕ) :
    (G₁.closedBallEquivDisjUnionInr G₂ x r).symm
      ⟨.inr x, (G₁.disjUnion G₂).graph.self_mem_closedBallFinset (.inr x) r⟩ =
      ⟨x, G₂.graph.self_mem_closedBallFinset x r⟩ := rfl

section ClosedBallSigma
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Closed-ball membership in `G i` corresponds to closed-ball membership in
`FiniteGraph.sigma G`. -/
theorem mem_closedBall_sigma {G : ι → FiniteGraph} {i : ι} {x y : (G i).V} {r : ℕ} :
    (⟨i, y⟩ : (FiniteGraph.sigma G).V) ∈
      (FiniteGraph.sigma G).graph.closedBallFinset ⟨i, x⟩ r ↔
      y ∈ (G i).graph.closedBallFinset x r :=
  Embedding.mem_closedBallFinset_iff_of_adj_closed (sigmaEmb G i) (sigmaEmb_adj_closed G i)

/-- Every vertex in the closed ball around `⟨i, x⟩` in `FiniteGraph.sigma G` lies in the `i`-th
component. -/
theorem fst_eq_of_mem_closedBall_sigma {G : ι → FiniteGraph} {i : ι} {x : (G i).V}
    {r : ℕ} {z : (FiniteGraph.sigma G).V}
    (hz : z ∈ (FiniteGraph.sigma G).graph.closedBallFinset ⟨i, x⟩ r) : z.1 = i := by
  obtain ⟨_, _, hy⟩ := Embedding.exists_mem_closedBallFinset_of_adj_closed (sigmaEmb G i)
    (sigmaEmb_adj_closed G i) hz
  rw [sigmaEmb_apply] at hy; exact (congrArg Sigma.fst hy).symm

/-- Canonical equivalence between the closed `r`-ball around `x` in `G i` and around `⟨i, x⟩` in
`FiniteGraph.sigma G`. -/
@[expose] def closedBallEquivSigma (G : ι → FiniteGraph) (i : ι) (x : (G i).V) (r : ℕ) :
    (G i).graph.induce ((G i).graph.closedBallFinset x r : Set (G i).V) ≃g
      (FiniteGraph.sigma G).graph.induce
        ((FiniteGraph.sigma G).graph.closedBallFinset ⟨i, x⟩ r : Set (FiniteGraph.sigma G).V)
    where
  toFun v := ⟨⟨i, v.1⟩, mem_closedBall_sigma.mpr v.2⟩
  invFun w := if h : w.1.1 = i then ⟨h ▸ w.1.2, by
    rcases w with ⟨⟨j, y⟩, hw⟩; dsimp at h; subst h; exact mem_closedBall_sigma.mp hw⟩
    else False.elim <| h (fst_eq_of_mem_closedBall_sigma w.2)
  left_inv v := by
    dsimp only; split_ifs with h <;> [exact Subtype.ext (by simp); exact absurd rfl h]
  right_inv w := by
    rcases w with ⟨⟨j, _⟩, hw⟩
    obtain rfl : j = i := fst_eq_of_mem_closedBall_sigma hw
    dsimp only; split_ifs with h <;> [exact Subtype.ext (by simp); exact absurd rfl h]
  map_rel_iff' := by
    intro _ _; simp only [induce_adj]
    exact ⟨fun ⟨_, hadj⟩ ↦ hadj, fun hadj ↦ ⟨rfl, hadj⟩⟩

theorem closedBallEquivSigma_def (G : ι → FiniteGraph) (i : ι) (x : (G i).V) (r : ℕ)
    (v : (G i).graph.closedBallFinset x r) :
    (closedBallEquivSigma G i x r v : (FiniteGraph.sigma G).V) = ⟨i, v.1⟩ := rfl

@[simp↓] theorem closedBallEquivSigma_apply (G : ι → FiniteGraph) (i : ι) (x : (G i).V)
    (r : ℕ) (v : (G i).graph.closedBallFinset x r) :
    (closedBallEquivSigma G i x r v : (FiniteGraph.sigma G).V) = ⟨i, v.1⟩ := rfl

@[simp↓] theorem closedBallEquivSigma_symm_apply (G : ι → FiniteGraph) (i : ι) (x : (G i).V)
    (r : ℕ) {y : (G i).V} (hy : (⟨i, y⟩ : (FiniteGraph.sigma G).V) ∈
      ((FiniteGraph.sigma G).graph.closedBallFinset ⟨i, x⟩ r : Set (FiniteGraph.sigma G).V)) :
    ((closedBallEquivSigma G i x r).symm ⟨⟨i, y⟩, hy⟩ : (G i).V) = y := by
  have h := congrArg Subtype.val
    ((closedBallEquivSigma G i x r).apply_symm_apply ⟨⟨i, y⟩, hy⟩)
  rw [closedBallEquivSigma_apply] at h; exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- `closedBallEquivSigma` sends the ball center `x` to `⟨i, x⟩`. -/
theorem closedBallEquivSigma_center (G : ι → FiniteGraph) (i : ι) (x : (G i).V) (r : ℕ) :
    closedBallEquivSigma G i x r ⟨x, (G i).graph.self_mem_closedBallFinset x r⟩ =
      ⟨⟨i, x⟩, (FiniteGraph.sigma G).graph.self_mem_closedBallFinset ⟨i, x⟩ r⟩ := rfl

/-- The inverse of `closedBallEquivSigma` sends `⟨i, x⟩` back to `x`. -/
theorem closedBallEquivSigma_symm_center (G : ι → FiniteGraph) (i : ι) (x : (G i).V) (r : ℕ) :
    (closedBallEquivSigma G i x r).symm
      ⟨⟨i, x⟩, (FiniteGraph.sigma G).graph.self_mem_closedBallFinset ⟨i, x⟩ r⟩ =
      ⟨x, (G i).graph.self_mem_closedBallFinset x r⟩ :=
  Subtype.ext (closedBallEquivSigma_symm_apply G i x r _)

end ClosedBallSigma

/-- Closed-ball membership in `G` corresponds to closed-ball membership in `replicate k G`. -/
theorem mem_closedBall_replicate {k : ℕ} {G : FiniteGraph} {i : Fin k} {x y : G.V} {r : ℕ} :
    (i, y) ∈ (replicate k G).graph.closedBallFinset (i, x) r ↔
      y ∈ G.graph.closedBallFinset x r :=
  Embedding.mem_closedBallFinset_iff_of_adj_closed (replicateEmb k G i)
    (replicateEmb_adj_closed k G i)

/-- Every vertex in the closed ball around `(i, x)` in `replicate k G` lies in the `i`-th copy
and projects to the closed ball around `x` in `G`. -/
theorem eq_of_mem_closedBall_replicate {k : ℕ} {G : FiniteGraph} {i : Fin k} {x : G.V}
    {r : ℕ} {z : (replicate k G).V}
    (hz : z ∈ (replicate k G).graph.closedBallFinset (i, x) r) :
    z.1 = i ∧ z.2 ∈ G.graph.closedBallFinset x r := by
  obtain ⟨y, hy, hxy⟩ := Embedding.exists_mem_closedBallFinset_of_adj_closed
    (replicateEmb k G i) (replicateEmb_adj_closed k G i) hz
  rw [replicateEmb_apply] at hxy; subst hxy; exact ⟨rfl, hy⟩

/-- Canonical equivalence between the closed `r`-ball around `x` in `G` and around `(i, x)` in
`replicate k G`. -/
@[expose] def closedBallEquivReplicate (k : ℕ) (G : FiniteGraph) (i : Fin k) (x : G.V) (r : ℕ) :
    G.graph.induce (G.graph.closedBallFinset x r : Set G.V) ≃g
      (replicate k G).graph.induce
        ((replicate k G).graph.closedBallFinset (i, x) r : Set (replicate k G).V) where
  toFun v := ⟨(i, v.1), mem_closedBall_replicate.mpr v.2⟩
  invFun w := ⟨w.1.2, (eq_of_mem_closedBall_replicate w.2).2⟩
  left_inv _ := rfl
  right_inv w := by
    rcases w with ⟨⟨j, y⟩, hw⟩
    obtain rfl : j = i := (eq_of_mem_closedBall_replicate hw).1; rfl
  map_rel_iff' := by intro _ _; dsimp only; exact ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

theorem closedBallEquivReplicate_def (k : ℕ) (G : FiniteGraph) (i : Fin k) (x : G.V) (r : ℕ)
    (v : G.graph.closedBallFinset x r) :
    (closedBallEquivReplicate k G i x r v : (replicate k G).V) = (i, v.1) := rfl

@[simp↓] theorem closedBallEquivReplicate_apply (k : ℕ) (G : FiniteGraph) (i : Fin k) (x : G.V)
    (r : ℕ) (v : G.graph.closedBallFinset x r) :
    (closedBallEquivReplicate k G i x r v : (replicate k G).V) = (i, v.1) := rfl

@[simp↓] theorem closedBallEquivReplicate_symm_apply (k : ℕ) (G : FiniteGraph) (i : Fin k)
    (x : G.V) (r : ℕ) (w : (replicate k G).graph.closedBallFinset (i, x) r) :
    ((closedBallEquivReplicate k G i x r).symm w : G.V) = w.1.2 := rfl

/-- `closedBallEquivReplicate` sends the ball center `x` to `(i, x)`. -/
theorem closedBallEquivReplicate_center (k : ℕ) (G : FiniteGraph) (i : Fin k) (x : G.V)
    (r : ℕ) :
    closedBallEquivReplicate k G i x r ⟨x, G.graph.self_mem_closedBallFinset x r⟩ =
      ⟨(i, x), (replicate k G).graph.self_mem_closedBallFinset (i, x) r⟩ := rfl

/-- The inverse of `closedBallEquivReplicate` sends `(i, x)` back to `x`. -/
theorem closedBallEquivReplicate_symm_center (k : ℕ) (G : FiniteGraph) (i : Fin k) (x : G.V)
    (r : ℕ) :
    (closedBallEquivReplicate k G i x r).symm
      ⟨(i, x), (replicate k G).graph.self_mem_closedBallFinset (i, x) r⟩ =
      ⟨x, G.graph.self_mem_closedBallFinset x r⟩ := rfl

end FiniteGraph

end PaperLib.SimpleGraph
