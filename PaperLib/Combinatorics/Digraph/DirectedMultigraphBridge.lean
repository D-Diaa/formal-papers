/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.MatrixTree.OutArborescence
public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import TauCeti.Combinatorics.Network.Flow
public import TauCeti.Combinatorics.Network.Walk

/-!
# Bridge Between Directed Multigraphs, Simple Digraphs, and Network Flows

This module bridges three graph/network representations across `PaperLib` and `TauCeti`:

1. **Simple digraphs ↔ directed multigraphs**: `DirectedMultigraph.ofDigraph` (aliased as
   `Digraph.toDirectedMultigraph`) turns a `Digraph V` into a `DirectedMultigraph` whose edges are
   ordered pairs `(u, v)` satisfying `D.Adj u v`, preserving adjacency, looplessness, vertex
   degrees, and degree balance.
2. **Morphisms, submultidigraphs, and connectivity**: `DirectedMultigraph.Hom`,
   `DirectedMultigraph.Iso`, `DirectedMultigraph.deleteEdges`, `DirectedMultigraph.induce`,
   `DirectedMultigraph.IsStronglyConnected`, and `DirectedMultigraph.IsWeaklyConnected`,
   together with bridges to `Digraph.IsStronglyConnected` and `Graph.Connected`.
3. **Quiver arrow walks ↔ `DirectedWalk`**: `DirectedMultigraph.Arrow`, `totalArrowEquiv`,
   `ofDigraphArrowEquiv`, `DirectedWalk.toArrowWalk`, `ArrowWalk.toDirectedWalk`, and
   `directedWalkEquivArrowWalk`.
4. **Edge functions ↔ `TauCeti.Assignment` and flows**: `DirectedMultigraph.toAssignment`,
   `ofAssignment`, `assignmentEquiv`, `arrowSum_toAssignment`, `excessAt_toAssignment`,
   `isCirculation_toAssignment_iff`, and `cutBound_zero_toAssignment`.

## Main declarations

- `DirectedMultigraph.Hom`, `DirectedMultigraph.Iso`
- `DirectedMultigraph.ofDigraph`, `Digraph.toDirectedMultigraph`,
  `DirectedMultigraph.toDigraph_ofDigraph`, `DirectedMultigraph.isLoopless_ofDigraph_iff`,
  `DirectedMultigraph.outdeg_ofDigraph`, `DirectedMultigraph.indeg_ofDigraph`,
  `DirectedMultigraph.ofDigraph_isBalanced_iff`
- `DirectedMultigraph.Arrow`, `DirectedMultigraph.totalArrowEquiv`,
  `DirectedMultigraph.ofDigraphArrowEquiv`, `DirectedMultigraph.DirectedWalk.toArrowWalk`,
  `DirectedMultigraph.ArrowWalk.toDirectedWalk`, `DirectedMultigraph.directedWalkEquivArrowWalk`,
  `DirectedMultigraph.reaches_iff_nonempty_arrowWalk`
- `DirectedMultigraph.deleteEdges`, `DirectedMultigraph.induce`,
  `DirectedMultigraph.IsStronglyConnected`, `DirectedMultigraph.IsWeaklyConnected`,
  `DirectedMultigraph.isStronglyConnected_of_isBalanced_of_isWeaklyConnected`
- `DirectedMultigraph.toAssignment`, `DirectedMultigraph.ofAssignment`,
  `DirectedMultigraph.assignmentEquiv`, `DirectedMultigraph.arrowSum_toAssignment`,
  `DirectedMultigraph.excessAt_toAssignment`, `DirectedMultigraph.cutBound_zero_toAssignment`
-/

@[expose] public section

open Finset Function

namespace DirectedMultigraph

/-! ### Morphisms and Isomorphisms -/

section Morphisms

variable {V E V' E' V'' E'' : Type*}

/-- A homomorphism of directed multigraphs preserves sources and targets of edges. -/
@[ext]
structure Hom (G : DirectedMultigraph V E) (H : DirectedMultigraph V' E') where
  /-- Map on vertices. -/
  vertexFun : V → V'
  /-- Map on edges. -/
  edgeFun : E → E'
  /-- Compatibility with edge sources. -/
  src_edgeFun : ∀ e : E, H.src (edgeFun e) = vertexFun (G.src e)
  /-- Compatibility with edge targets. -/
  tgt_edgeFun : ∀ e : E, H.tgt (edgeFun e) = vertexFun (G.tgt e)

/-- The identity homomorphism of a directed multigraph. -/
@[simps]
def Hom.id (G : DirectedMultigraph V E) : G.Hom G where
  vertexFun := _root_.id
  edgeFun := _root_.id
  src_edgeFun _ := rfl
  tgt_edgeFun _ := rfl

/-- Composition of directed multigraph homomorphisms. -/
@[simps]
def Hom.comp {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'}
    {K : DirectedMultigraph V'' E''} (ψ : H.Hom K) (φ : G.Hom H) : G.Hom K where
  vertexFun := ψ.vertexFun ∘ φ.vertexFun
  edgeFun := ψ.edgeFun ∘ φ.edgeFun
  src_edgeFun e := by simp [ψ.src_edgeFun, φ.src_edgeFun]
  tgt_edgeFun e := by simp [ψ.tgt_edgeFun, φ.tgt_edgeFun]

/-- An isomorphism of directed multigraphs consists of vertex and edge bijections preserving
sources and targets. -/
@[ext]
structure Iso (G : DirectedMultigraph V E) (H : DirectedMultigraph V' E') where
  /-- Bijection on vertices. -/
  vertexEquiv : V ≃ V'
  /-- Bijection on edges. -/
  edgeEquiv : E ≃ E'
  /-- Compatibility with edge sources. -/
  src_edgeEquiv : ∀ e : E, H.src (edgeEquiv e) = vertexEquiv (G.src e)
  /-- Compatibility with edge targets. -/
  tgt_edgeEquiv : ∀ e : E, H.tgt (edgeEquiv e) = vertexEquiv (G.tgt e)

/-- The identity isomorphism of a directed multigraph. -/
@[simps]
def Iso.refl (G : DirectedMultigraph V E) : G.Iso G where
  vertexEquiv := Equiv.refl V
  edgeEquiv := Equiv.refl E
  src_edgeEquiv _ := rfl
  tgt_edgeEquiv _ := rfl

/-- The inverse of a directed multigraph isomorphism. -/
@[simps]
def Iso.symm {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'} (Φ : G.Iso H) :
    H.Iso G where
  vertexEquiv := Φ.vertexEquiv.symm
  edgeEquiv := Φ.edgeEquiv.symm
  src_edgeEquiv e' := by
    apply Φ.vertexEquiv.injective
    simpa using (Φ.src_edgeEquiv (Φ.edgeEquiv.symm e')).symm
  tgt_edgeEquiv e' := by
    apply Φ.vertexEquiv.injective
    simpa using (Φ.tgt_edgeEquiv (Φ.edgeEquiv.symm e')).symm

/-- Composition of directed multigraph isomorphisms. -/
@[simps]
def Iso.trans {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'}
    {K : DirectedMultigraph V'' E''} (Φ : G.Iso H) (Ψ : H.Iso K) : G.Iso K where
  vertexEquiv := Φ.vertexEquiv.trans Ψ.vertexEquiv
  edgeEquiv := Φ.edgeEquiv.trans Ψ.edgeEquiv
  src_edgeEquiv e := by simp [Ψ.src_edgeEquiv, Φ.src_edgeEquiv]
  tgt_edgeEquiv e := by simp [Ψ.tgt_edgeEquiv, Φ.tgt_edgeEquiv]

/-- View an isomorphism as a homomorphism. -/
@[simps]
def Iso.toHom {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'} (Φ : G.Iso H) :
    G.Hom H where
  vertexFun := Φ.vertexEquiv
  edgeFun := Φ.edgeEquiv
  src_edgeFun := Φ.src_edgeEquiv
  tgt_edgeFun := Φ.tgt_edgeEquiv

/-- An isomorphism preserves out-degrees. -/
theorem Iso.outdeg_eq [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'} (Φ : G.Iso H) (v : V) :
    H.outdeg (Φ.vertexEquiv v) = G.outdeg v := by
  simp only [outdeg_def, outEdges_def]
  refine Finset.card_bij (fun e' _ ↦ Φ.edgeEquiv.symm e') ?_ ?_ ?_
  · intro e' he'
    simp only [mem_filter, mem_univ, true_and] at he' ⊢
    exact Φ.vertexEquiv.injective (by simpa [← Φ.src_edgeEquiv] using he')
  · intro _ _ _ _ h
    exact Φ.edgeEquiv.symm.injective h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨Φ.edgeEquiv e, ?_, by simp⟩
    simp [mem_filter, Φ.src_edgeEquiv, he]

/-- An isomorphism preserves in-degrees. -/
theorem Iso.indeg_eq [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'} (Φ : G.Iso H) (v : V) :
    H.indeg (Φ.vertexEquiv v) = G.indeg v := by
  simp only [indeg_def, inEdges_def]
  refine Finset.card_bij (fun e' _ ↦ Φ.edgeEquiv.symm e') ?_ ?_ ?_
  · intro e' he'
    simp only [mem_filter, mem_univ, true_and] at he' ⊢
    exact Φ.vertexEquiv.injective (by simpa [← Φ.tgt_edgeEquiv] using he')
  · intro _ _ _ _ h
    exact Φ.edgeEquiv.symm.injective h
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    refine ⟨Φ.edgeEquiv e, ?_, by simp⟩
    simp [mem_filter, Φ.tgt_edgeEquiv, he]

/-- An isomorphism preserves degree balance. -/
theorem Iso.isBalanced_iff [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    {G : DirectedMultigraph V E} {H : DirectedMultigraph V' E'} (Φ : G.Iso H) :
    H.IsBalanced ↔ G.IsBalanced := by
  rw [H.isBalanced_iff, G.isBalanced_iff]
  refine ⟨fun h v ↦ ?_, fun h v' ↦ ?_⟩
  · rw [← Φ.indeg_eq v, ← Φ.outdeg_eq v]
    exact h (Φ.vertexEquiv v)
  · obtain ⟨v, rfl⟩ := Φ.vertexEquiv.surjective v'
    rw [Φ.indeg_eq v, Φ.outdeg_eq v]
    exact h v

end Morphisms

/-! ### Embedding Simple Digraphs into Directed Multigraphs -/

section OfDigraph

variable {V : Type*}

/-- View a simple `Digraph V` as a `DirectedMultigraph` whose edges are its directed arcs. -/
def ofDigraph (D : Digraph V) : DirectedMultigraph V {p : V × V // D.Adj p.1 p.2} where
  src a := a.1.1
  tgt a := a.1.2

/-- The source of an arc in `ofDigraph D` is its first coordinate. -/
@[simp, grind =]
theorem ofDigraph_src (D : Digraph V) (a : {p : V × V // D.Adj p.1 p.2}) :
    (ofDigraph D).src a = a.1.1 := rfl

/-- The target of an arc in `ofDigraph D` is its second coordinate. -/
@[simp, grind =]
theorem ofDigraph_tgt (D : Digraph V) (a : {p : V × V // D.Adj p.1 p.2}) :
    (ofDigraph D).tgt a = a.1.2 := rfl

/-- Taking the underlying simple digraph of `ofDigraph D` recovers `D`. -/
@[simp]
theorem toDigraph_ofDigraph (D : Digraph V) : (ofDigraph D).toDigraph = D := by
  ext u v
  simp [toDigraph_adj]

/-- `ofDigraph D` is loopless if and only if `D` is loopless. -/
@[simp]
theorem isLoopless_ofDigraph_iff (D : Digraph V) : (ofDigraph D).IsLoopless ↔ D.IsLoopless := by
  rw [isLoopless_def, Digraph.isLoopless_iff]
  constructor
  · intro h v hv
    exact h ⟨(v, v), hv⟩ rfl
  · rintro h ⟨⟨u, v⟩, huv⟩ (rfl : u = v)
    exact h u huv

/-- Out-degree in `ofDigraph D` agrees with `Digraph.outDegree`. -/
theorem outdeg_ofDigraph [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype {p : V × V // D.Adj p.1 p.2}] (v : V) :
    (ofDigraph D).outdeg v = D.outDegree v := by
  classical
  rw [outdeg_def, Digraph.outDegree_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ a.1.2) ?_ ?_ ?_
  · rintro ⟨⟨u, w⟩, h⟩ ha
    rw [mem_outEdges, ofDigraph_src] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ h⟩
  · rintro ⟨⟨u₁, w₁⟩, h₁⟩ ha₁ ⟨⟨u₂, w₂⟩, h₂⟩ ha₂ hw
    rw [mem_outEdges, ofDigraph_src] at ha₁ ha₂
    exact Subtype.ext (Prod.ext (ha₁.trans ha₂.symm) hw)
  · intro w hw
    rw [Finset.mem_filter] at hw
    exact ⟨⟨(v, w), hw.2⟩, (mem_outEdges _ _ _).mpr rfl, rfl⟩

/-- In-degree in `ofDigraph D` agrees with `Digraph.inDegree`. -/
theorem indeg_ofDigraph [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype {p : V × V // D.Adj p.1 p.2}] (v : V) :
    (ofDigraph D).indeg v = D.inDegree v := by
  classical
  rw [indeg_def, Digraph.inDegree_eq_card_filter]
  refine Finset.card_bij (fun a _ ↦ a.1.1) ?_ ?_ ?_
  · rintro ⟨⟨u, w⟩, h⟩ ha
    rw [mem_inEdges, ofDigraph_tgt] at ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha ▸ h⟩
  · rintro ⟨⟨u₁, w₁⟩, h₁⟩ ha₁ ⟨⟨u₂, w₂⟩, h₂⟩ ha₂ hu
    rw [mem_inEdges, ofDigraph_tgt] at ha₁ ha₂
    exact Subtype.ext (Prod.ext hu (ha₁.trans ha₂.symm))
  · intro u hu
    rw [Finset.mem_filter] at hu
    exact ⟨⟨(u, v), hu.2⟩, (mem_inEdges _ _ _).mpr rfl, rfl⟩

/-- `ofDigraph D` is balanced if and only if `D` is balanced. -/
theorem ofDigraph_isBalanced_iff [Fintype V] [DecidableEq V] (D : Digraph V)
    [Fintype {p : V × V // D.Adj p.1 p.2}] :
    (ofDigraph D).IsBalanced ↔ D.IsBalanced := by
  simp only [isBalanced_iff, Digraph.isBalanced_iff, indeg_ofDigraph, outdeg_ofDigraph]

end OfDigraph

end DirectedMultigraph

namespace Digraph

/-- Dot-notation alias viewing a simple `Digraph V` as a `DirectedMultigraph`. -/
abbrev toDirectedMultigraph {V : Type*} (D : Digraph V) :
    DirectedMultigraph V {p : V × V // D.Adj p.1 p.2} :=
  DirectedMultigraph.ofDigraph D

end Digraph

namespace DirectedMultigraph

/-! ### Arrows, Quiver Walks, and DirectedWalk Equivalence -/

section ArrowAndWalk

variable {V E : Type*}

/-- The arrow family `G.Arrow u v` of edges of `G` with source `u` and target `v`. -/
abbrev Arrow (G : DirectedMultigraph V E) (u v : V) : Type _ :=
  {e : E // G.src e = u ∧ G.tgt e = v}

/-- Equivalence between total arrows `(Σ u v, G.Arrow u v)` and edges `E`. -/
def totalArrowEquiv (G : DirectedMultigraph V E) : (Σ u v : V, G.Arrow u v) ≃ E where
  toFun a := a.2.2.1
  invFun e := ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩
  left_inv := by
    rintro ⟨u, v, ⟨e, rfl, rfl⟩⟩
    rfl
  right_inv _ := rfl

@[simp]
theorem totalArrowEquiv_apply (G : DirectedMultigraph V E) (a : Σ u v : V, G.Arrow u v) :
    G.totalArrowEquiv a = a.2.2.1 := rfl

@[simp]
theorem totalArrowEquiv_symm_apply (G : DirectedMultigraph V E) (e : E) :
    G.totalArrowEquiv.symm e = ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩ := rfl

/-- Arrows of `ofDigraph D` between `u` and `v` are equivalent to `D.AdjHom u v`. -/
def ofDigraphArrowEquiv (D : Digraph V) (u v : V) :
    (ofDigraph D).Arrow u v ≃ D.AdjHom u v where
  toFun a := ⟨by
    rcases a with ⟨⟨⟨u', v'⟩, h⟩, hs, ht⟩
    dsimp only [ofDigraph_src, ofDigraph_tgt] at hs ht
    subst hs; subst ht; exact h⟩
  invFun h := ⟨⟨(u, v), h.down⟩, rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨u', v'⟩, h⟩, hs, ht⟩
    dsimp only [ofDigraph_src, ofDigraph_tgt] at hs ht
    subst hs; subst ht
    rfl
  right_inv _ := rfl

theorem ofDigraphArrowEquiv_apply (D : Digraph V) {u v : V} (h : D.Adj u v) :
    ofDigraphArrowEquiv D u v ⟨⟨(u, v), h⟩, rfl, rfl⟩ = ⟨h⟩ := rfl

@[simp]
theorem ofDigraphArrowEquiv_symm_apply (D : Digraph V) {u v : V} (h : D.AdjHom u v) :
    ((ofDigraphArrowEquiv D u v).symm h).1 = ⟨(u, v), h.down⟩ := rfl

/-- Underlying-digraph adjacency holds iff there is at least one arrow from `u` to `v`. -/
theorem toDigraph_adj_iff_nonempty_arrow (G : DirectedMultigraph V E) (u v : V) :
    G.toDigraph.Adj u v ↔ Nonempty (G.Arrow u v) := by
  rw [toDigraph_adj]
  exact ⟨fun ⟨e, hs, ht⟩ ↦ ⟨⟨e, hs, ht⟩⟩, fun ⟨⟨e, hs, ht⟩⟩ ↦ ⟨e, hs, ht⟩⟩

/-- Associativity of `DirectedWalk.append`. -/
theorem DirectedWalk.append_assoc {G : DirectedMultigraph V E} {T : Finset E}
    {u v w z : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w)
    (r : G.DirectedWalk T w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons e he hs ht p ih => simp [ih]

/-- Convert a `G.DirectedWalk T u v` into a `TauCeti.ArrowWalk G.Arrow u v`. -/
def DirectedWalk.toArrowWalk {G : DirectedMultigraph V E} {T : Finset E} {u v : V} :
    G.DirectedWalk T u v → TauCeti.ArrowWalk G.Arrow u v
  | .nil _ => TauCeti.ArrowWalk.nil u
  | .cons e _ hs ht p =>
    ((TauCeti.ArrowWalk.nil _).cons ⟨e, hs, ht⟩).comp p.toArrowWalk

@[simp]
theorem DirectedWalk.toArrowWalk_nil {G : DirectedMultigraph V E} {T : Finset E} (u : V) :
    (DirectedWalk.nil (G := G) (T := T) u).toArrowWalk = TauCeti.ArrowWalk.nil u := rfl

@[simp]
theorem DirectedWalk.toArrowWalk_cons {G : DirectedMultigraph V E} {T : Finset E} {u v w : V}
    (e : E) (he : e ∈ T) (hs : G.src e = u) (ht : G.tgt e = v) (p : G.DirectedWalk T v w) :
    (DirectedWalk.cons e he hs ht p).toArrowWalk =
      ((TauCeti.ArrowWalk.nil _).cons ⟨e, hs, ht⟩).comp p.toArrowWalk := rfl

/-- `DirectedWalk.toArrowWalk` preserves walk concatenation. -/
@[simp]
theorem DirectedWalk.toArrowWalk_append {G : DirectedMultigraph V E} {T : Finset E}
    {u v w : V} (p : G.DirectedWalk T u v) (q : G.DirectedWalk T v w) :
    (p.append q).toArrowWalk = p.toArrowWalk.comp q.toArrowWalk := by
  induction p with
  | nil => exact (@Quiver.Path.nil_comp V ⟨G.Arrow⟩ _ _ q.toArrowWalk).symm
  | cons e he hs ht p ih =>
    rw [cons_append, toArrowWalk_cons, toArrowWalk_cons, ih]
    exact (@Quiver.Path.comp_assoc V ⟨G.Arrow⟩ _ _ _ _
      ((TauCeti.ArrowWalk.nil _).cons ⟨e, hs, ht⟩) p.toArrowWalk q.toArrowWalk).symm

/-- `DirectedWalk.toArrowWalk` preserves walk length. -/
@[simp]
theorem DirectedWalk.length_toArrowWalk {G : DirectedMultigraph V E} {T : Finset E}
    {u v : V} (p : G.DirectedWalk T u v) : p.toArrowWalk.length = p.length := by
  induction p with
  | nil => rfl
  | cons e he hs ht p ih =>
    let : Quiver V := ⟨G.Arrow⟩
    rw [toArrowWalk_cons, DirectedWalk.length_cons]
    change (Quiver.Path.comp ((TauCeti.ArrowWalk.nil _).cons ⟨e, hs, ht⟩) p.toArrowWalk).length =
      p.length + 1
    rw [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil]
    change 0 + 1 + p.toArrowWalk.length = p.length + 1
    omega

/-- Convert a `TauCeti.ArrowWalk G.Arrow u v` into a `DirectedWalk` over `Finset.univ`. -/
def ArrowWalk.toDirectedWalk [Fintype E] {G : DirectedMultigraph V E} {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk G.Arrow u v → G.DirectedWalk Finset.univ u v
  | _, @Quiver.Path.nil _ .(_) _ => DirectedWalk.nil _
  | _, @Quiver.Path.cons _ .(_) _ _ _ p a =>
    (ArrowWalk.toDirectedWalk p).append
      (DirectedWalk.cons a.1 (Finset.mem_univ a.1) a.2.1 a.2.2 (DirectedWalk.nil _))

@[simp]
theorem ArrowWalk.toDirectedWalk_nil [Fintype E] (G : DirectedMultigraph V E) (u : V) :
    ArrowWalk.toDirectedWalk (TauCeti.ArrowWalk.nil (Q := G.Arrow) u) =
      DirectedWalk.nil u := rfl

@[simp]
theorem ArrowWalk.toDirectedWalk_cons [Fintype E] {G : DirectedMultigraph V E} {u v w : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) (a : G.Arrow v w) :
    ArrowWalk.toDirectedWalk (p.cons a) =
      (ArrowWalk.toDirectedWalk p).append
        (DirectedWalk.cons a.1 (Finset.mem_univ a.1) a.2.1 a.2.2 (DirectedWalk.nil _)) := rfl

@[simp]
theorem ArrowWalk.toDirectedWalk_comp [Fintype E] {G : DirectedMultigraph V E} {u v w : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) (q : TauCeti.ArrowWalk G.Arrow v w) :
    ArrowWalk.toDirectedWalk (p.comp q) =
      (ArrowWalk.toDirectedWalk p).append (ArrowWalk.toDirectedWalk q) := by
  let : Quiver V := ⟨G.Arrow⟩
  induction q with
  | nil =>
    change ArrowWalk.toDirectedWalk p =
      (ArrowWalk.toDirectedWalk p).append
        (ArrowWalk.toDirectedWalk (TauCeti.ArrowWalk.nil (Q := G.Arrow) _))
    rw [toDirectedWalk_nil, DirectedWalk.append_nil]
  | cons q a ih =>
    change ArrowWalk.toDirectedWalk (Quiver.Path.comp p (q.cons a)) =
      (ArrowWalk.toDirectedWalk p).append (ArrowWalk.toDirectedWalk (q.cons a))
    rw [Quiver.Path.comp_cons, toDirectedWalk_cons, toDirectedWalk_cons, ih,
      DirectedWalk.append_assoc]

@[simp]
theorem DirectedWalk.toDirectedWalk_toArrowWalk [Fintype E] {G : DirectedMultigraph V E}
    {u v : V} (p : G.DirectedWalk Finset.univ u v) :
    ArrowWalk.toDirectedWalk p.toArrowWalk = p := by
  induction p with
  | nil => rw [toArrowWalk_nil, ArrowWalk.toDirectedWalk_nil]
  | cons e he hs ht p ih =>
    rw [toArrowWalk_cons, ArrowWalk.toDirectedWalk_comp, ih]
    rw [ArrowWalk.toDirectedWalk_cons, ArrowWalk.toDirectedWalk_nil, DirectedWalk.nil_append,
      DirectedWalk.cons_append, DirectedWalk.nil_append]

@[simp]
theorem ArrowWalk.toArrowWalk_toDirectedWalk [Fintype E] {G : DirectedMultigraph V E}
    {u v : V} (q : TauCeti.ArrowWalk G.Arrow u v) :
    (ArrowWalk.toDirectedWalk q).toArrowWalk = q := by
  let : Quiver V := ⟨G.Arrow⟩
  induction q with
  | nil =>
    change (ArrowWalk.toDirectedWalk (TauCeti.ArrowWalk.nil (Q := G.Arrow) _)).toArrowWalk =
      TauCeti.ArrowWalk.nil (Q := G.Arrow) _
    rw [toDirectedWalk_nil, DirectedWalk.toArrowWalk_nil]
  | cons q a ih =>
    rw [toDirectedWalk_cons, DirectedWalk.toArrowWalk_append, ih,
      DirectedWalk.toArrowWalk_cons, DirectedWalk.toArrowWalk_nil]
    change Quiver.Path.comp q
      (Quiver.Path.comp ((TauCeti.ArrowWalk.nil _).cons a) Quiver.Path.nil) = q.cons a
    rw [Quiver.Path.comp_nil, Quiver.Path.comp_cons, Quiver.Path.comp_nil]

/-- Equivalence between `G.DirectedWalk Finset.univ u v` and `TauCeti.ArrowWalk G.Arrow u v`. -/
def directedWalkEquivArrowWalk [Fintype E] (G : DirectedMultigraph V E) (u v : V) :
    G.DirectedWalk Finset.univ u v ≃ TauCeti.ArrowWalk G.Arrow u v where
  toFun p := p.toArrowWalk
  invFun q := ArrowWalk.toDirectedWalk q
  left_inv := DirectedWalk.toDirectedWalk_toArrowWalk
  right_inv := ArrowWalk.toArrowWalk_toDirectedWalk

@[simp]
theorem directedWalkEquivArrowWalk_apply [Fintype E] (G : DirectedMultigraph V E) {u v : V}
    (p : G.DirectedWalk Finset.univ u v) :
    G.directedWalkEquivArrowWalk u v p = p.toArrowWalk := rfl

@[simp]
theorem directedWalkEquivArrowWalk_symm_apply [Fintype E] (G : DirectedMultigraph V E)
    {u v : V} (q : TauCeti.ArrowWalk G.Arrow u v) :
    (G.directedWalkEquivArrowWalk u v).symm q = ArrowWalk.toDirectedWalk q := rfl

/-- Directed reachability in `G` holds iff there exists a quiver walk along `G.Arrow`. -/
theorem reaches_iff_nonempty_arrowWalk (G : DirectedMultigraph V E) (u v : V) :
    G.Reaches u v ↔ Nonempty (TauCeti.ArrowWalk G.Arrow u v) := by
  constructor
  · intro h
    rw [reaches_def] at h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨TauCeti.ArrowWalk.nil v⟩
    | @head a b hab _ ih =>
      rcases (toDigraph_adj G a b).mp hab with ⟨e, hs, ht⟩
      obtain ⟨w⟩ := ih
      exact ⟨((TauCeti.ArrowWalk.nil a).cons ⟨e, hs, ht⟩).comp w⟩
  · rintro ⟨w⟩
    induction w with
    | nil => exact Reaches.refl G u
    | cons _ a ih =>
      rcases a with ⟨e, rfl, rfl⟩
      exact ih.trans (Reaches.single e)

end ArrowAndWalk

/-! ### Edge Deletion, Induced Submultidigraphs, and Connectivity -/

section SubmultidigraphAndConnectivity

variable {V E : Type*}

/-- Delete an arbitrary set `F : Set E` of edges from `G`. -/
def deleteEdges (G : DirectedMultigraph V E) (F : Set E) :
    DirectedMultigraph V {e : E // e ∉ F} where
  src e := G.src e.1
  tgt e := G.tgt e.1

@[simp, grind =]
theorem deleteEdges_src (G : DirectedMultigraph V E) (F : Set E) (e : {e : E // e ∉ F}) :
    (G.deleteEdges F).src e = G.src e.1 := rfl

@[simp, grind =]
theorem deleteEdges_tgt (G : DirectedMultigraph V E) (F : Set E) (e : {e : E // e ∉ F}) :
    (G.deleteEdges F).tgt e = G.tgt e.1 := rfl

/-- Induced submultidigraph of `G` on a vertex subset `S : Set V`. -/
def induce (G : DirectedMultigraph V E) (S : Set V) :
    DirectedMultigraph S {e : E // G.src e ∈ S ∧ G.tgt e ∈ S} where
  src e := ⟨G.src e.1, e.2.1⟩
  tgt e := ⟨G.tgt e.1, e.2.2⟩

@[simp, grind =]
theorem induce_src (G : DirectedMultigraph V E) (S : Set V)
    (e : {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}) :
    ((G.induce S).src e).1 = G.src e.1 := rfl

@[simp, grind =]
theorem induce_tgt (G : DirectedMultigraph V E) (S : Set V)
    (e : {e : E // G.src e ∈ S ∧ G.tgt e ∈ S}) :
    ((G.induce S).tgt e).1 = G.tgt e.1 := rfl

/-- The underlying digraph of `G.induce S` is the induced digraph `G.toDigraph.induce S`. -/
@[simp]
theorem toDigraph_induce (G : DirectedMultigraph V E) (S : Set V) :
    (G.induce S).toDigraph = G.toDigraph.induce S := by
  ext u v
  simp only [toDigraph_adj, Digraph.induce_adj]
  constructor
  · rintro ⟨⟨e, _, _⟩, hs, ht⟩
    exact ⟨e, congrArg Subtype.val hs, congrArg Subtype.val ht⟩
  · rintro ⟨e, hs, ht⟩
    exact ⟨⟨e, hs ▸ u.2, ht ▸ v.2⟩, Subtype.ext hs, Subtype.ext ht⟩

/-- A directed multigraph `G` is strongly connected if its vertex type is nonempty and every
vertex reaches every other vertex along directed edges. -/
def IsStronglyConnected (G : DirectedMultigraph V E) : Prop :=
  Nonempty V ∧ ∀ u v : V, G.Reaches u v

theorem isStronglyConnected_def (G : DirectedMultigraph V E) :
    G.IsStronglyConnected ↔ Nonempty V ∧ ∀ u v : V, G.Reaches u v := Iff.rfl

/-- `G` is strongly connected iff `V` is nonempty and `G.toDigraph` is strongly connected. -/
theorem isStronglyConnected_iff_toDigraph (G : DirectedMultigraph V E) :
    G.IsStronglyConnected ↔ Nonempty V ∧ G.toDigraph.IsStronglyConnected := by
  simp only [isStronglyConnected_def, reaches_def,
    Digraph.isStronglyConnected_iff_forall_reflTransGen]

/-- Strong connectivity is invariant under reversing all edges. -/
@[simp]
theorem isStronglyConnected_reverse_iff (G : DirectedMultigraph V E) :
    G.reverse.IsStronglyConnected ↔ G.IsStronglyConnected := by
  simp only [isStronglyConnected_def, reaches_reverse_iff]
  exact ⟨fun ⟨hne, h⟩ ↦ ⟨hne, fun u v ↦ h v u⟩, fun ⟨hne, h⟩ ↦ ⟨hne, fun u v ↦ h v u⟩⟩

/-- A directed multigraph `G` is weakly connected if its underlying undirected multigraph
`G.toGraph` is connected. -/
def IsWeaklyConnected (G : DirectedMultigraph V E) : Prop :=
  G.toGraph.Connected

theorem isWeaklyConnected_def (G : DirectedMultigraph V E) :
    G.IsWeaklyConnected ↔ G.toGraph.Connected := Iff.rfl

private lemma toGraph_reachable_of_reflTransGen_incl {G : DirectedMultigraph V E} {u v : V}
    (h : Relation.ReflTransGen G.toDigraph.toSimpleGraphInclusive.Adj u v) :
    G.toGraph.Reachable u v := by
  induction h with
  | refl => exact Graph.Reachable.refl trivial
  | @tail x y _ hxy ih =>
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
    rcases hxy with ⟨_, h | h⟩
    · rcases (toDigraph_adj G x y).mp h with ⟨e, hs, ht⟩
      exact ih.trans
        (Graph.IsLink.reachable (e := e) ((toGraph_isLink G e x y).mpr (.inl ⟨hs, ht⟩)))
    · rcases (toDigraph_adj G y x).mp h with ⟨e, hs, ht⟩
      exact ih.trans
        (Graph.IsLink.reachable (e := e) ((toGraph_isLink G e x y).mpr (.inr ⟨hs, ht⟩)))

private lemma incl_reachable_of_toGraph_walk {G : DirectedMultigraph V E} {u v : V}
    (w : G.toGraph.Walk u v) : G.toDigraph.toSimpleGraphInclusive.Reachable u v := by
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z e h _ ih =>
    by_cases hxy : x = y
    · subst hxy; exact ih
    · have hadj : G.toDigraph.toSimpleGraphInclusive.Adj x y := by
        rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
        refine ⟨hxy, ?_⟩
        rcases (toGraph_isLink G e x y).mp h with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact .inl ((toDigraph_adj G x y).mpr ⟨e, hs, ht⟩)
        · exact .inr ((toDigraph_adj G y x).mpr ⟨e, hs, ht⟩)
      exact hadj.reachable.trans ih

/-- Reachability in `G.toGraph` coincides with reachability in
`G.toDigraph.toSimpleGraphInclusive`. -/
theorem toGraph_reachable_iff_toSimpleGraphInclusive_reachable
    (G : DirectedMultigraph V E) (u v : V) :
    G.toGraph.Reachable u v ↔ G.toDigraph.toSimpleGraphInclusive.Reachable u v := by
  constructor
  · intro h
    rcases Graph.reachable_def.mp h with ⟨_, ⟨w⟩⟩
    exact incl_reachable_of_toGraph_walk w
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    exact toGraph_reachable_of_reflTransGen_incl h

/-- `G` is weakly connected iff `V` is nonempty and `G.toDigraph.toSimpleGraphInclusive` is
connected. -/
theorem isWeaklyConnected_iff_toDigraph (G : DirectedMultigraph V E) :
    G.IsWeaklyConnected ↔ G.toDigraph.toSimpleGraphInclusive.Connected := by
  rw [isWeaklyConnected_def, Graph.connected_iff_forall_reachable, toGraph_vertexSet,
    SimpleGraph.connected_iff_exists_forall_reachable]
  constructor
  · rintro ⟨⟨x, _⟩, hreach⟩
    exact ⟨x, fun w ↦ (toGraph_reachable_iff_toSimpleGraphInclusive_reachable G x w).mp
      (hreach trivial trivial)⟩
  · rintro ⟨x, hreach⟩
    refine ⟨⟨x, trivial⟩, fun {u v} _ _ ↦
      (toGraph_reachable_iff_toSimpleGraphInclusive_reachable G u v).mpr
        ((hreach u).symm.trans (hreach v))⟩

/-- Weak connectivity is invariant under reversing all edges. -/
@[simp]
theorem isWeaklyConnected_reverse_iff (G : DirectedMultigraph V E) :
    G.reverse.IsWeaklyConnected ↔ G.IsWeaklyConnected := by
  simp only [isWeaklyConnected_def, toGraph_reverse]

/-- Every strongly connected directed multigraph is weakly connected. -/
theorem IsStronglyConnected.isWeaklyConnected {G : DirectedMultigraph V E}
    (h : G.IsStronglyConnected) : G.IsWeaklyConnected := by
  rcases h with ⟨hne, hreach⟩
  rw [isWeaklyConnected_iff_toDigraph]
  refine ⟨fun u v ↦ ?_⟩
  rw [← toGraph_reachable_iff_toSimpleGraphInclusive_reachable]
  have hr := (reaches_def G u v).mp (hreach u v)
  induction hr with
  | refl => exact Graph.Reachable.refl trivial
  | @tail x y _ hxy ih =>
    rcases (toDigraph_adj G x y).mp hxy with ⟨e, hs, ht⟩
    exact ih.trans (Graph.IsLink.reachable (e := e) ((toGraph_isLink G e x y).mpr (.inl ⟨hs, ht⟩)))

/-- Every balanced, weakly connected finite directed multigraph is strongly connected. -/
theorem isStronglyConnected_of_isBalanced_of_isWeaklyConnected [Finite V] [Fintype E]
    [DecidableEq V] {G : DirectedMultigraph V E} (hbal : G.IsBalanced)
    (hweak : G.IsWeaklyConnected) : G.IsStronglyConnected := by
  classical
  let := Fintype.ofFinite V
  have hconn := (isWeaklyConnected_iff_toDigraph G).mp hweak
  have hne : Nonempty V := hconn.nonempty
  refine ⟨hne, fun u v ↦ ?_⟩
  rw [reaches_def]
  have hreach : G.toDigraph.toSimpleGraphInclusive.Reachable u v := hconn.preconnected u v
  rw [SimpleGraph.reachable_iff_reflTransGen] at hreach
  induction hreach with
  | refl => exact Relation.ReflTransGen.refl
  | @tail x y _ hxy ih =>
    refine ih.trans ?_
    rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at hxy
    rcases hxy with ⟨_, hadj | hadj⟩
    · exact Relation.ReflTransGen.single hadj
    · -- In a balanced multigraph, reaching `x` from `y` implies reaching `y` from `x`.
      by_contra hnot
      let S : Finset V := Finset.univ.filter (fun z ↦ Relation.ReflTransGen G.toDigraph.Adj x z)
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
      have hyS : y ∉ S := by
        simp only [S, mem_filter, mem_univ, true_and]
        exact hnot
      have hclosed : ∀ e : E, G.src e ∈ S → G.tgt e ∈ S := by
        intro e heS
        simp only [S, mem_filter, mem_univ, true_and] at heS ⊢
        exact heS.trans (Relation.ReflTransGen.single ((toDigraph_adj G _ _).mpr ⟨e, rfl, rfl⟩))
      have hout_eq_zero : #{e : E | G.src e ∈ S ∧ G.tgt e ∉ S} = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _ ⟨hs, ht⟩
        exact ht (hclosed e hs)
      have hsum_out : ∑ w ∈ S, G.outdeg w = #{e : E | G.src e ∈ S} := by
        simp_rw [outdeg_def, outEdges_def, Finset.card_filter, Finset.sum_comm (s := S)]
        simp
      have hsum_in : ∑ w ∈ S, G.indeg w = #{e : E | G.tgt e ∈ S} := by
        simp_rw [indeg_def, inEdges_def, Finset.card_filter, Finset.sum_comm (s := S)]
        simp
      have hsum_eq : ∑ w ∈ S, G.outdeg w = ∑ w ∈ S, G.indeg w :=
        Finset.sum_congr rfl fun w _ ↦ ((isBalanced_iff G).mp hbal w).symm
      have hcard_split :
          #{e : E | G.src e ∈ S} =
            #{e : E | G.src e ∈ S ∧ G.tgt e ∈ S} + #{e : E | G.src e ∈ S ∧ G.tgt e ∉ S} := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.2 h₁.2)]
        congr 1
        ext e
        by_cases ht : G.tgt e ∈ S <;> simp [ht]
      have hcard_in_split :
          #{e : E | G.tgt e ∈ S} =
            #{e : E | G.src e ∈ S ∧ G.tgt e ∈ S} + #{e : E | G.src e ∉ S ∧ G.tgt e ∈ S} := by
        rw [← Finset.card_union_of_disjoint
          (Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂.1 h₁.1)]
        congr 1
        ext e
        by_cases hs : G.src e ∈ S <;> simp [hs]
      have hin_zero : #{e : E | G.src e ∉ S ∧ G.tgt e ∈ S} = 0 := by omega
      rcases (toDigraph_adj G y x).mp hadj with ⟨e, hse, hte⟩
      have hpos : 0 < #{e : E | G.src e ∉ S ∧ G.tgt e ∈ S} :=
        Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hse ▸ hyS, hte ▸ hxS⟩⟩
      omega

end SubmultidigraphAndConnectivity

/-! ### Edge Functions and `TauCeti` Network Assignments -/

section NetworkAssignment

variable {V E K : Type*}

/-- View an edge function `f : E → K` as a `TauCeti.Assignment G.Arrow K`. -/
def toAssignment (G : DirectedMultigraph V E) (f : E → K) : TauCeti.Assignment G.Arrow K :=
  fun _ _ a ↦ f a.1

/-- Recover an edge function `E → K` from a `TauCeti.Assignment G.Arrow K`. -/
def ofAssignment (G : DirectedMultigraph V E) (g : TauCeti.Assignment G.Arrow K) : E → K :=
  fun e ↦ g ⟨e, rfl, rfl⟩

@[simp]
theorem toAssignment_apply (G : DirectedMultigraph V E) (f : E → K) {u v : V}
    (a : G.Arrow u v) : G.toAssignment f a = f a.1 := rfl

@[simp]
theorem ofAssignment_apply (G : DirectedMultigraph V E) (g : TauCeti.Assignment G.Arrow K)
    (e : E) : G.ofAssignment g e = g ⟨e, rfl, rfl⟩ := rfl

/-- Equivalence between `E → K` and `TauCeti.Assignment G.Arrow K`. -/
def assignmentEquiv (G : DirectedMultigraph V E) (K : Type*) :
    (E → K) ≃ TauCeti.Assignment G.Arrow K where
  toFun := G.toAssignment
  invFun := G.ofAssignment
  left_inv f := rfl
  right_inv g := by
    funext u v ⟨e, hs, ht⟩
    subst hs; subst ht
    rfl

@[simp]
theorem assignmentEquiv_apply (G : DirectedMultigraph V E) (f : E → K) :
    G.assignmentEquiv K f = G.toAssignment f := rfl

@[simp]
theorem assignmentEquiv_symm_apply (G : DirectedMultigraph V E)
    (g : TauCeti.Assignment G.Arrow K) :
    (G.assignmentEquiv K).symm g = G.ofAssignment g := rfl

@[simp]
theorem toAssignment_zero [Zero K] (G : DirectedMultigraph V E) :
    G.toAssignment (0 : E → K) = 0 := rfl

@[simp]
theorem toAssignment_add [Add K] (G : DirectedMultigraph V E) (f g : E → K) :
    G.toAssignment (f + g) = G.toAssignment f + G.toAssignment g := rfl

@[simp]
theorem toAssignment_sub [Sub K] (G : DirectedMultigraph V E) (f g : E → K) :
    G.toAssignment (f - g) = G.toAssignment f - G.toAssignment g := rfl

@[simp]
theorem toAssignment_le_iff [Preorder K] (G : DirectedMultigraph V E) (f g : E → K) :
    G.toAssignment f ≤ G.toAssignment g ↔ f ≤ g := by
  constructor
  · intro h e
    exact h (G.src e) (G.tgt e) ⟨e, rfl, rfl⟩
  · intro h _ _ a
    exact h a.1

/-- The `TauCeti.arrowSum` of `G.toAssignment f` from `S` to `T` equals the sum of `f e` over
edges with source in `S` and target in `T`. -/
theorem arrowSum_toAssignment [Fintype E] [DecidableEq V] [AddCommMonoid K]
    (G : DirectedMultigraph V E) (f : E → K) (S T : Finset V) :
    TauCeti.arrowSum (G.toAssignment f) S T =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ∈ S ∧ G.tgt e ∈ T), f e := by
  classical
  rw [TauCeti.arrowSum_def, ← Finset.sum_product']
  have hsig :
      (∑ x ∈ S ×ˢ T, ∑ e : G.Arrow x.1 x.2, G.toAssignment f e) =
        ∑ p ∈ (S ×ˢ T).sigma (fun x ↦ (Finset.univ : Finset (G.Arrow x.1 x.2))),
          G.toAssignment f p.2 :=
    Finset.sum_sigma' (S ×ˢ T) (fun x ↦ (Finset.univ : Finset (G.Arrow x.1 x.2)))
      (fun _ e ↦ G.toAssignment f e)
  rw [hsig]
  refine Finset.sum_bij (fun p _ ↦ p.2.1) ?_ ?_ ?_ ?_
  · rintro ⟨⟨u, w⟩, ⟨e, hs, ht⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true] at hp
    dsimp only
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, by simpa [hs] using hp.1, by simpa [ht] using hp.2⟩
  · rintro ⟨⟨u₁, w₁⟩, ⟨e₁, hs₁, ht₁⟩⟩ _ ⟨⟨u₂, w₂⟩, ⟨e₂, hs₂, ht₂⟩⟩ _ h
    dsimp only at h
    subst h
    have hu : u₁ = u₂ := hs₁.symm.trans hs₂
    have hw : w₁ = w₂ := ht₁.symm.trans ht₂
    subst hu; subst hw
    rfl
  · intro e he
    rw [Finset.mem_filter] at he
    refine ⟨⟨⟨G.src e, G.tgt e⟩, ⟨e, rfl, rfl⟩⟩, ?_, rfl⟩
    simp [Finset.mem_sigma, Finset.mem_product, he.2.1, he.2.2]
  · intro _ _; rfl

/-- `TauCeti.excessAt (G.toAssignment f) v` equals incoming sum minus outgoing sum at `v`. -/
theorem excessAt_toAssignment [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K]
    (G : DirectedMultigraph V E) (f : E → K) (v : V) :
    TauCeti.excessAt (G.toAssignment f) v =
      (∑ e ∈ G.inEdges v, f e) - ∑ e ∈ G.outEdges v, f e := by
  rw [TauCeti.excessAt_eq_arrowSum_sub, arrowSum_toAssignment, arrowSum_toAssignment]
  congr 1
  · congr 1
    ext e
    simp [inEdges_def]
  · congr 1
    ext e
    simp [outEdges_def]

/-- Flow conservation (`TauCeti.IsCirculation`) for `G.toAssignment f` means incoming sum equals
outgoing sum at every vertex. -/
theorem isCirculation_toAssignment_iff [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K]
    (G : DirectedMultigraph V E) (f : E → K) :
    TauCeti.IsCirculation (G.toAssignment f) ↔
      ∀ v : V, ∑ e ∈ G.inEdges v, f e = ∑ e ∈ G.outEdges v, f e := by
  simp only [TauCeti.isCirculation_iff, excessAt_toAssignment, sub_eq_zero]

/-- For zero lower bounds, `TauCeti.cutBound 0 (G.toAssignment c) S` equals the sum of `c e` over
edges leaving `S`. -/
theorem cutBound_zero_toAssignment [Fintype V] [Fintype E] [DecidableEq V] [AddCommGroup K]
    (G : DirectedMultigraph V E) (c : E → K) (S : Finset V) :
    TauCeti.cutBound 0 (G.toAssignment c) S =
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ∈ S ∧ G.tgt e ∉ S), c e := by
  rw [TauCeti.cutBound_zero_left, arrowSum_toAssignment]
  congr 1
  ext e
  simp

end NetworkAssignment

/-! ### Non-Vacuity Witness -/

section Witness

/-- Concrete nontrivial directed multigraph on `Fin 3` with parallel edges (`0, 1 : Fin 5`), a
self-loop (`4 : Fin 5`), and unbalanced degrees (`outdeg 0 = 2 ≠ 1 = indeg 0`), demonstrating
strong and weak connectivity, non-looplessness, failure of degree balance, `arrowSum` over parallel
arcs, a nonzero circulation (`TauCeti.IsCirculation`), and non-injectivity of endpoint pairs. -/
theorem witness_parallel_loop_bridge :
    let G : DirectedMultigraph (Fin 3) (Fin 5) :=
      { src := ![0, 0, 1, 2, 2]
        tgt := ![1, 1, 2, 0, 2] }
    let f : Fin 5 → ℤ := ![1, 0, 1, 1, 2]
    G.IsStronglyConnected ∧ G.IsWeaklyConnected ∧ ¬ G.IsLoopless ∧ ¬ G.IsBalanced ∧
      G.outdeg 0 = 2 ∧ G.indeg 0 = 1 ∧
      TauCeti.arrowSum (G.toAssignment (fun _ ↦ (1 : ℤ))) {0} {1} = 2 ∧
      (TauCeti.IsCirculation (G.toAssignment f) ∧ f ≠ 0) ∧
      ¬ Function.Injective (fun e ↦ (G.src e, G.tgt e)) := by
  intro G f
  have hout0 : G.outdeg 0 = 2 := by decide
  have hin0 : G.indeg 0 = 1 := by decide
  have hnloop : ¬ G.IsLoopless := by
    intro h
    exact (isLoopless_def G).mp h 4 rfl
  have hbal : ¬ G.IsBalanced := by
    intro h
    have := (isBalanced_iff G).mp h 0
    omega
  have hstrong : G.IsStronglyConnected := by
    refine ⟨⟨0⟩, fun u v ↦ ?_⟩
    have h01 : G.Reaches 0 1 := Reaches.single (0 : Fin 5)
    have h12 : G.Reaches 1 2 := Reaches.single (2 : Fin 5)
    have h20 : G.Reaches 2 0 := Reaches.single (3 : Fin 5)
    fin_cases u <;> fin_cases v
    · exact Reaches.refl G 0
    · exact h01
    · exact h01.trans h12
    · exact h12.trans h20
    · exact Reaches.refl G 1
    · exact h12
    · exact h20
    · exact h20.trans h01
    · exact Reaches.refl G 2
  have hweak : G.IsWeaklyConnected := hstrong.isWeaklyConnected
  have hsum : TauCeti.arrowSum (G.toAssignment (fun _ ↦ (1 : ℤ))) {0} {1} = 2 := by
    rw [arrowSum_toAssignment]
    decide
  have hcirc : TauCeti.IsCirculation (G.toAssignment f) := by
    rw [isCirculation_toAssignment_iff]
    decide
  have hfnz : f ≠ 0 := by
    intro h
    have := congrFun h 0
    simp [f] at this
  have hninj : ¬ Function.Injective (fun e ↦ (G.src e, G.tgt e)) := by
    intro h
    have : (0 : Fin 5) = 1 := h rfl
    simp at this
  exact ⟨hstrong, hweak, hnloop, hbal, hout0, hin0, hsum, ⟨hcirc, hfnz⟩, hninj⟩

end Witness

end DirectedMultigraph
