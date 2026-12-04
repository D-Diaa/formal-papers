module

public import PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.PartialJoin
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Induced Subgraphs, Embeddings, Weak Subgraphs, and Partial Joins of Looped Graphs

This module extends `PaperLib.Combinatorics.SimpleGraph.LoopedGraph.Basic` and
`PaperLib.Combinatorics.SimpleGraph.PartialJoin` with induced embeddings (`↪l`), scoped
isomorphism notation (`≃l`), induced looped subgraphs (`LoopedGraph.induce`), the weak subgraph
relation (`LoopedGraph.IsSubgraph`), structural transfer lemmas for `LoopedGraph.Iso`, and partial
graph joins (`LoopedGraph.joinOver`).

## Main declarations

- `LoopedGraph.Embedding` (`↪l`): induced looped-graph embeddings (`RelEmbedding H.Adj G.Adj`),
  with `LoopedGraph.Embedding.toSimpleGraphEmbedding` and `LoopedGraph.Embedding.induce`.
- `LoopedGraph.induce`: induced looped subgraph on `s : Set V`.
- `LoopedGraph.IsSubgraph`: weak subgraph relation (`H.Adj u v → G.Adj u v`).
- `LoopedGraph.Iso.toEmbedding`, `LoopedGraph.Iso.connected_iff`,
  `LoopedGraph.Iso.cliqueFree_iff`, `LoopedGraph.Iso.isAcyclic_iff`,
  `LoopedGraph.Iso.loopSet_nonempty_iff`, `LoopedGraph.Iso.ofSimpleGraphIso`: structural transfer
  and construction API for `≃l`.
- `LoopedGraph.joinOver`, `LoopedGraph.joinOver_univ_eq_join`,
  `LoopedGraph.Embedding.joinOverInl`, `LoopedGraph.Embedding.joinOverInr`,
  `LoopedGraph.Iso.joinOverCongr`: partial graph joins of looped graphs.

## Formalization notes

None.
-/

public section

namespace PaperLib.SimpleGraph

open Function

namespace LoopedGraph

/-- Induced looped-graph embedding `H ↪l G`, i.e., a relation embedding `RelEmbedding H.Adj G.Adj`
preserving and reflecting both off-diagonal edges and self-loops. -/
abbrev Embedding {W V : Type*} (H : LoopedGraph W) (G : LoopedGraph V) : Type _ :=
  RelEmbedding H.Adj G.Adj

/-- Scoped infix notation `H ↪l G` for induced looped-graph embeddings. -/
scoped[PaperLib.SimpleGraph.LoopedGraph] infixr:25 " ↪l " => LoopedGraph.Embedding

/-- Scoped infix notation `H ≃l G` for looped-graph isomorphisms. -/
scoped[PaperLib.SimpleGraph.LoopedGraph] infixl:25 " ≃l " => LoopedGraph.Iso

namespace Embedding

variable {U V W : Type*}

theorem map_adj_iff {H : LoopedGraph W} {G : LoopedGraph V} (f : H ↪l G) {a b : W} :
    G.Adj (f a) (f b) ↔ H.Adj a b :=
  f.map_rel_iff

theorem mem_loopSet_iff {H : LoopedGraph W} {G : LoopedGraph V} (f : H ↪l G) {a : W} :
    f a ∈ G.loopSet ↔ a ∈ H.loopSet := by
  simp [f.map_rel_iff]

/-- Underlying simple-graph embedding `H.toSimpleGraph ↪g G.toSimpleGraph`. -/
@[expose]
def toSimpleGraphEmbedding {H : LoopedGraph W} {G : LoopedGraph V} (f : H ↪l G) :
    H.toSimpleGraph ↪g G.toSimpleGraph where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by
    intro a b
    simp [f.map_rel_iff, f.injective.eq_iff]

@[simp]
theorem toSimpleGraphEmbedding_apply {H : LoopedGraph W} {G : LoopedGraph V} (f : H ↪l G)
    (w : W) : f.toSimpleGraphEmbedding w = f w :=
  rfl

/-- Identity induced embedding on a looped graph. -/
protected abbrev refl (L : LoopedGraph V) : L ↪l L :=
  RelEmbedding.refl L.Adj

/-- Composition of induced looped-graph embeddings. -/
protected abbrev comp {L₁ : LoopedGraph U} {L₂ : LoopedGraph W} {L₃ : LoopedGraph V}
    (g : L₂ ↪l L₃) (f : L₁ ↪l L₂) : L₁ ↪l L₃ :=
  RelEmbedding.trans f g

/-- Construct an induced looped-graph embedding from a simple-graph embedding preserving and
reflecting loop-set membership. -/
@[expose]
def ofSimpleGraphEmbedding {H : SimpleGraph W} {G : SimpleGraph V} {S₁ : Set W} {S₂ : Set V}
    (f : H ↪g G) (hS : ∀ w, w ∈ S₁ ↔ f w ∈ S₂) : withLoops H S₁ ↪l withLoops G S₂ where
  toEmbedding := f.toEmbedding
  map_rel_iff' := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [hS]
    · simp [withLoops_adj_of_ne, hab, f.injective.ne hab, f.map_adj_iff]

@[simp]
theorem ofSimpleGraphEmbedding_apply {H : SimpleGraph W} {G : SimpleGraph V}
    {S₁ : Set W} {S₂ : Set V} (f : H ↪g G) (hS : ∀ w, w ∈ S₁ ↔ f w ∈ S₂) (w : W) :
    ofSimpleGraphEmbedding f hS w = f w :=
  rfl

end Embedding

section Induce

variable {V : Type*}

/-- The induced looped subgraph of `L` on a subset `s : Set V`, retaining both edges and
self-loops within `s`. -/
@[expose]
def induce (L : LoopedGraph V) (s : Set V) : LoopedGraph s where
  edgePairs := {p | L.Adj p.1.1 p.2.1}
  symm := ⟨fun _ _ h ↦ L.adj_symm h⟩

/-- Definitional expansion of adjacency in `LoopedGraph.induce`. -/
theorem induce_def (L : LoopedGraph V) (s : Set V) :
    (L.induce s).Adj = fun x y ↦ L.Adj x.1 y.1 :=
  rfl

@[simp, grind =]
theorem induce_adj (L : LoopedGraph V) (s : Set V) (x y : s) :
    (L.induce s).Adj x y ↔ L.Adj x.1 y.1 :=
  Iff.rfl

/-- Deleting self-loops commutes with taking induced subgraphs. -/
@[simp, grind =]
theorem toSimpleGraph_induce (L : LoopedGraph V) (s : Set V) :
    (L.induce s).toSimpleGraph = L.toSimpleGraph.induce s := by
  ext x y
  simp [Subtype.coe_inj]

/-- The loop set of `L.induce s` is the preimage `Subtype.val ⁻¹' L.loopSet`. -/
theorem loopSet_induce (L : LoopedGraph V) (s : Set V) :
    (L.induce s).loopSet = Subtype.val ⁻¹' L.loopSet :=
  rfl

/-- Canonical induced embedding `L.induce s ↪l L`. -/
@[expose]
def Embedding.induce (L : LoopedGraph V) (s : Set V) : L.induce s ↪l L where
  toEmbedding := Function.Embedding.subtype _
  map_rel_iff' := Iff.rfl

@[simp]
theorem Embedding.induce_apply (L : LoopedGraph V) (s : Set V) (x : s) :
    Embedding.induce L s x = x :=
  rfl

end Induce

section SubgraphOrder

variable {V : Type*}

/-- Weak subgraph relation on looped graphs over `V`: `H` is a subgraph of `G` when `H.Adj u v`
implies `G.Adj u v` for all `u, v : V`. -/
@[expose]
def IsSubgraph (H G : LoopedGraph V) : Prop :=
  ∀ ⦃u v : V⦄, H.Adj u v → G.Adj u v

/-- Definitional expansion of `LoopedGraph.IsSubgraph`. -/
theorem isSubgraph_def (H G : LoopedGraph V) :
    H.IsSubgraph G = (∀ ⦃u v : V⦄, H.Adj u v → G.Adj u v) :=
  rfl

@[grind =]
theorem isSubgraph_iff (H G : LoopedGraph V) :
    H.IsSubgraph G ↔ ∀ ⦃u v : V⦄, H.Adj u v → G.Adj u v :=
  Iff.rfl

/-- Weak subgraph inclusion decomposes into `H.toSimpleGraph ≤ G.toSimpleGraph` and
`H.loopSet ⊆ G.loopSet`. -/
theorem isSubgraph_iff_toSimpleGraph_le_and_loopSet_subset (H G : LoopedGraph V) :
    H.IsSubgraph G ↔ H.toSimpleGraph ≤ G.toSimpleGraph ∧ H.loopSet ⊆ G.loopSet := by
  constructor
  · intro h
    refine ⟨fun u v huv ↦ ⟨h huv.1, huv.2⟩, fun v hv ↦ h hv⟩
  · rintro ⟨hg, hl⟩ u v huv
    by_cases huv_eq : u = v
    · subst huv_eq; exact hl huv
    · exact (hg ⟨huv, huv_eq⟩).1

@[refl]
theorem IsSubgraph.refl (L : LoopedGraph V) : L.IsSubgraph L := fun _ _ h ↦ h

theorem IsSubgraph.trans {L₁ L₂ L₃ : LoopedGraph V}
    (h₁₂ : L₁.IsSubgraph L₂) (h₂₃ : L₂.IsSubgraph L₃) : L₁.IsSubgraph L₃ :=
  fun _ _ h ↦ h₂₃ (h₁₂ h)

theorem IsSubgraph.antisymm {L₁ L₂ : LoopedGraph V}
    (h₁₂ : L₁.IsSubgraph L₂) (h₂₁ : L₂.IsSubgraph L₁) : L₁ = L₂ := by
  ext u v
  exact ⟨fun h ↦ h₁₂ h, fun h ↦ h₂₁ h⟩

end SubgraphOrder

namespace Iso

variable {V V' W W' : Type*}

/-- Forget surjectivity to obtain an induced looped-graph embedding `L₁ ↪l L₂`. -/
abbrev toEmbedding {L₁ : LoopedGraph W} {L₂ : LoopedGraph V} (e : L₁ ≃l L₂) : L₁ ↪l L₂ :=
  e.toRelEmbedding

/-- Looped-graph isomorphisms preserve and reflect connectivity. -/
theorem connected_iff {L₁ : LoopedGraph W} {L₂ : LoopedGraph V} (e : L₁ ≃l L₂) :
    L₁.toSimpleGraph.Connected ↔ L₂.toSimpleGraph.Connected :=
  e.toSimpleGraphIso.connected_iff

/-- Looped-graph isomorphisms preserve and reflect `CliqueFree k`. -/
theorem cliqueFree_iff {L₁ : LoopedGraph W} {L₂ : LoopedGraph V} (e : L₁ ≃l L₂) (k : ℕ) :
    L₁.toSimpleGraph.CliqueFree k ↔ L₂.toSimpleGraph.CliqueFree k :=
  ⟨fun h ↦ h.comap ⟨e.symm.toSimpleGraphIso.toCopy⟩,
   fun h ↦ h.comap ⟨e.toSimpleGraphIso.toCopy⟩⟩

/-- Looped-graph isomorphisms preserve and reflect acyclicity. -/
theorem isAcyclic_iff {L₁ : LoopedGraph W} {L₂ : LoopedGraph V} (e : L₁ ≃l L₂) :
    L₁.toSimpleGraph.IsAcyclic ↔ L₂.toSimpleGraph.IsAcyclic :=
  e.toSimpleGraphIso.isAcyclic_iff

/-- Looped-graph isomorphisms preserve and reflect nonemptiness of loop sets. -/
theorem loopSet_nonempty_iff {L₁ : LoopedGraph W} {L₂ : LoopedGraph V} (e : L₁ ≃l L₂) :
    L₁.loopSet.Nonempty ↔ L₂.loopSet.Nonempty :=
  ⟨fun ⟨w, hw⟩ ↦ ⟨e w, e.mem_loopSet_iff.mpr hw⟩,
   fun ⟨v, hv⟩ ↦ ⟨e.symm v, by simpa using e.symm.mem_loopSet_iff.mpr hv⟩⟩

/-- Construct a looped-graph isomorphism from a simple-graph isomorphism preserving and reflecting
loop-set membership. -/
@[expose]
def ofSimpleGraphIso {G₁ : SimpleGraph W} {G₂ : SimpleGraph V} {S₁ : Set W} {S₂ : Set V}
    (e : G₁ ≃g G₂) (hS : ∀ w, w ∈ S₁ ↔ e w ∈ S₂) : withLoops G₁ S₁ ≃l withLoops G₂ S₂ where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro a b
    by_cases hab : a = b
    · subst hab; simp [hS]
    · simp [withLoops_adj_of_ne, hab, e.injective.ne hab, e.map_adj_iff]

@[simp]
theorem ofSimpleGraphIso_apply {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    {S₁ : Set W} {S₂ : Set V} (e : G₁ ≃g G₂) (hS : ∀ w, w ∈ S₁ ↔ e w ∈ S₂) (w : W) :
    ofSimpleGraphIso e hS w = e w :=
  rfl

@[simp]
theorem ofSimpleGraphIso_symm_apply {G₁ : SimpleGraph W} {G₂ : SimpleGraph V}
    {S₁ : Set W} {S₂ : Set V} (e : G₁ ≃g G₂) (hS : ∀ w, w ∈ S₁ ↔ e w ∈ S₂) (v : V) :
    (ofSimpleGraphIso e hS).symm v = e.symm v :=
  rfl

end Iso

section JoinOver

variable {V V' W W' : Type*} {L₁ : LoopedGraph V} {L₁' : LoopedGraph V'}
  {L₂ : LoopedGraph W} {L₂' : LoopedGraph W'}

/-- Partial graph join `L₁.joinOver A L₂` on `V ⊕ W`, preserving internal adjacencies and
self-loops of `L₁` and `L₂` and joining every vertex of `A ⊆ V` to every vertex of `W`. -/
@[expose]
def joinOver (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) : LoopedGraph (V ⊕ W) where
  edgePairs := {p | match p.1, p.2 with
    | .inl u, .inl v => L₁.Adj u v
    | .inr u, .inr v => L₂.Adj u v
    | .inl u, .inr _ => u ∈ A
    | .inr _, .inl v => v ∈ A}
  symm := ⟨by
    rintro (u | w) (v | z) h
    · exact L₁.adj_symm h
    · exact h
    · exact h
    · exact L₂.adj_symm h⟩

/-- Definitional expansion of adjacency in `LoopedGraph.joinOver`. -/
theorem joinOver_def (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    (L₁.joinOver A L₂).Adj = fun x y ↦ match x, y with
      | .inl u, .inl v => L₁.Adj u v
      | .inr u, .inr v => L₂.Adj u v
      | .inl u, .inr _ => u ∈ A
      | .inr _, .inl v => v ∈ A :=
  rfl

@[simp, grind =]
theorem joinOver_adj_inl {A : Set V} {u v : V} :
    (L₁.joinOver A L₂).Adj (.inl u) (.inl v) ↔ L₁.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inr {A : Set V} {u v : W} :
    (L₁.joinOver A L₂).Adj (.inr u) (.inr v) ↔ L₂.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inl_inr {A : Set V} {u : V} {w : W} :
    (L₁.joinOver A L₂).Adj (.inl u) (.inr w) ↔ u ∈ A :=
  Iff.rfl

@[simp, grind =]
theorem joinOver_adj_inr_inl {A : Set V} {w : W} {u : V} :
    (L₁.joinOver A L₂).Adj (.inr w) (.inl u) ↔ u ∈ A :=
  Iff.rfl

/-- Full case-split characterization of adjacency in `L₁.joinOver A L₂`. -/
@[grind =]
theorem joinOver_adj {A : Set V} {x y : V ⊕ W} :
    (L₁.joinOver A L₂).Adj x y ↔
      (∃ u v : V, x = .inl u ∧ y = .inl v ∧ L₁.Adj u v) ∨
      (∃ u v : W, x = .inr u ∧ y = .inr v ∧ L₂.Adj u v) ∨
      (∃ u : V, ∃ w : W, x = .inl u ∧ y = .inr w ∧ u ∈ A) ∨
      (∃ w : W, ∃ u : V, x = .inr w ∧ y = .inl u ∧ u ∈ A) := by
  cases x <;> cases y <;> simp

/-- Underlying simple graph of `L₁.joinOver A L₂`. -/
@[simp, grind =]
theorem toSimpleGraph_joinOver (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    (L₁.joinOver A L₂).toSimpleGraph = L₁.toSimpleGraph.joinOver A L₂.toSimpleGraph := by
  ext (u | w) (v | z) <;> simp

/-- Loop set of `L₁.joinOver A L₂`. -/
theorem loopSet_joinOver (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    (L₁.joinOver A L₂).loopSet = Sum.inl '' L₁.loopSet ∪ Sum.inr '' L₂.loopSet := by
  ext (u | w) <;> simp

/-- Loop-count additivity for partial joins of looped graphs on finite vertex types. -/
@[simp]
theorem ncard_loopSet_joinOver [Finite V] [Finite W]
    (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    (L₁.joinOver A L₂).loopSet.ncard = L₁.loopSet.ncard + L₂.loopSet.ncard := by
  have hdisj : Disjoint (Sum.inl '' L₁.loopSet : Set (V ⊕ W)) (Sum.inr '' L₂.loopSet) := by
    rw [Set.disjoint_left]; rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩; cases h
  rw [loopSet_joinOver, Set.ncard_union_eq hdisj,
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Partial join over `Set.univ` coincides with the complete join `LoopedGraph.join`. -/
@[simp]
theorem joinOver_univ_eq_join (L₁ : LoopedGraph V) (L₂ : LoopedGraph W) :
    L₁.joinOver Set.univ L₂ = L₁.join L₂ := by
  ext (u | w) (v | z) <;> simp

/-- Expresses `(withLoops G₁ S₁).joinOver A (withLoops G₂ S₂)` via `SimpleGraph.joinOver`. -/
theorem withLoops_joinOver (G₁ : SimpleGraph V) (S₁ A : Set V)
    (G₂ : SimpleGraph W) (S₂ : Set W) :
    (withLoops G₁ S₁).joinOver A (withLoops G₂ S₂) =
      withLoops (G₁.joinOver A G₂) (Sum.inl '' S₁ ∪ Sum.inr '' S₂) := by
  ext (u | w) (v | z) <;>
    simp [withLoops_adj]

/-- Canonical induced embedding of `L₁` into `L₁.joinOver A L₂`. -/
@[expose]
def Embedding.joinOverInl (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    L₁ ↪l L₁.joinOver A L₂ where
  toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem Embedding.joinOverInl_apply (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W)
    (u : V) : Embedding.joinOverInl L₁ A L₂ u = .inl u :=
  rfl

/-- Canonical induced embedding of `L₂` into `L₁.joinOver A L₂`. -/
@[expose]
def Embedding.joinOverInr (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W) :
    L₂ ↪l L₁.joinOver A L₂ where
  toEmbedding := ⟨Sum.inr, Sum.inr_injective⟩
  map_rel_iff' := Iff.rfl

@[simp]
theorem Embedding.joinOverInr_apply (L₁ : LoopedGraph V) (A : Set V) (L₂ : LoopedGraph W)
    (w : W) : Embedding.joinOverInr L₁ A L₂ w = .inr w :=
  rfl

/-- Isomorphisms on both factors matching the join subset induce an isomorphism of partial joins
of looped graphs. -/
@[expose]
def Iso.joinOverCongr {A : Set V} {A' : Set V'} (e₁ : L₁ ≃l L₁') (e₂ : L₂ ≃l L₂')
    (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') :
    L₁.joinOver A L₂ ≃l L₁'.joinOver A' L₂' where
  toEquiv := Equiv.sumCongr e₁.toEquiv e₂.toEquiv
  map_rel_iff' := by
    rintro (u | w) (v | z)
    · simp [e₁.map_adj_iff]
    · simp [hA]
    · simp [hA]
    · simp [e₂.map_adj_iff]

@[simp]
theorem Iso.joinOverCongr_apply_inl {A : Set V} {A' : Set V'} (e₁ : L₁ ≃l L₁')
    (e₂ : L₂ ≃l L₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (u : V) :
    Iso.joinOverCongr e₁ e₂ hA (.inl u) = .inl (e₁ u) :=
  rfl

@[simp]
theorem Iso.joinOverCongr_apply_inr {A : Set V} {A' : Set V'} (e₁ : L₁ ≃l L₁')
    (e₂ : L₂ ≃l L₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (w : W) :
    Iso.joinOverCongr e₁ e₂ hA (.inr w) = .inr (e₂ w) :=
  rfl

@[simp]
theorem Iso.joinOverCongr_symm_apply_inl {A : Set V} {A' : Set V'} (e₁ : L₁ ≃l L₁')
    (e₂ : L₂ ≃l L₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (u' : V') :
    (Iso.joinOverCongr e₁ e₂ hA).symm (.inl u') = .inl (e₁.symm u') :=
  rfl

@[simp]
theorem Iso.joinOverCongr_symm_apply_inr {A : Set V} {A' : Set V'} (e₁ : L₁ ≃l L₁')
    (e₂ : L₂ ≃l L₂') (hA : ∀ u, u ∈ A ↔ e₁ u ∈ A') (w' : W') :
    (Iso.joinOverCongr e₁ e₂ hA).symm (.inr w') = .inr (e₂.symm w') :=
  rfl

end JoinOver

section Benchmarks

/-- Concrete partial join on looped `C₄`: `(C₄)_{0} ∨_{0,2} K₁` is connected and triangle-free.
-/
theorem connected_and_cliqueFree_three_c4_singleton_joinOver :
    let L := (withLoops (_root_.SimpleGraph.cycleGraph 4) {0}).joinOver ({0, 2} : Set (Fin 4))
      (toLoopedGraph (⊥ : SimpleGraph (Fin 1)))
    L.toSimpleGraph.Connected ∧ L.toSimpleGraph.CliqueFree 3 := by
  simpa using _root_.SimpleGraph.connected_and_cliqueFree_three_cycleGraph_four_joinOver

/-- On `Fin 2`, `toLoopedGraph ⊤` is a strict weak subgraph of `withLoops ⊤ Set.univ`. -/
theorem isSubgraph_and_ne_toLoopedGraph_top_fin_two :
    (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).IsSubgraph
        (withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ) ∧
      toLoopedGraph (⊤ : SimpleGraph (Fin 2)) ≠
        withLoops (⊤ : SimpleGraph (Fin 2)) Set.univ := by
  refine ⟨fun u v h ↦ ?_, fun heq ↦ ?_⟩
  · have hne : u ≠ v := (toLoopedGraph_adj _ _ _).mp h |>.ne
    exact (withLoops_adj _ _ _ _).mpr (Or.inr hne)
  · have hmem : (0 : Fin 2) ∈ (toLoopedGraph (⊤ : SimpleGraph (Fin 2))).loopSet := by
      rw [heq]; simp
    simp at hmem

end Benchmarks

end LoopedGraph

end PaperLib.SimpleGraph
