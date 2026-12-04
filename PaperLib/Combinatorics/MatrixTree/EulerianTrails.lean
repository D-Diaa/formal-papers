/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge
public import PaperLib.Combinatorics.Digraph.Eulerian
public import PaperLib.Combinatorics.MatrixTree.Directed
public import PaperLib.Combinatorics.MatrixTree.Eulerian
public import Mathlib.Data.List.Rotate
public import Mathlib.Logic.Equiv.Fintype

/-!
# Directed Eulerian Multigraphs, Subdivision Reduction, and Cyclic Rotation Orbits

Develops directed walks, chained edge sequences, Eulerian trails, Clark's barycentric
arc-subdivision reduction to simple digraphs, the Euler–Hierholzer closed and open trail
characterizations, balanced reachability symmetry, edge-rooted Eulerian circuits, and cyclic
rotation orbit counting on directed multigraphs (`DirectedMultigraph V E`, parallel edges and
self-loops permitted), reusing `DirectedMultigraph.Arrow` and
`DirectedMultigraph.totalArrowEquiv` from
`PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge`.

## Main declarations

- `DirectedMultigraph.Walk`,
  `DirectedMultigraph.Walk.edgeList`, `DirectedMultigraph.Walk.edgeList_injective`,
  `DirectedMultigraph.IsWalkEdgeList`, `DirectedMultigraph.walkEquivEdgeList`,
  `DirectedMultigraph.reachesIn_univ_iff_nonempty_walk`
- `DirectedMultigraph.IsActive`, `DirectedMultigraph.isActive_iff_outdeg_add_indeg_pos`,
  `DirectedMultigraph.IsBalanced.indeg_eq_outdeg`, `DirectedMultigraph.IsEulerianTrail`,
  `DirectedMultigraph.IsEulerianTrail.length_eq_card`,
  `DirectedMultigraph.IsEulerianTrail.outdeg_add_ite_eq`, `DirectedMultigraph.EulerianTrail`
- `DirectedMultigraph.subdivide`, `DirectedMultigraph.subdivideArrowEquiv`,
  `DirectedMultigraph.subdivide_outDegree_inl`, `DirectedMultigraph.subdivide_inDegree_inl`,
  `DirectedMultigraph.subdivide_outDegree_inr`, `DirectedMultigraph.subdivide_inDegree_inr`,
  `DirectedMultigraph.subdivide_reachable_inl_iff`, `DirectedMultigraph.Walk.subdivideEquiv`,
  `DirectedMultigraph.eulerianTrailEquivSubdivide`
- `DirectedMultigraph.exists_closed_isEulerianTrail_iff`,
  `DirectedMultigraph.IsBalanced.reaches_iff_toGraph_reachable`,
  `DirectedMultigraph.IsBalanced.equivalence_nonempty_walk`,
  `DirectedMultigraph.exists_open_isEulerianTrail_iff`
- `DirectedMultigraph.EdgeRootedEulerianCircuit`, `DirectedMultigraph.ClosedEulerianTrail`,
  `DirectedMultigraph.closedEulerianTrailSetoid`, `DirectedMultigraph.EulerianCircuit`,
  `DirectedMultigraph.eulerianCircuitEquivEdgeRooted`,
  `DirectedMultigraph.eulerianTrailEquivSigmaOutEdges`,
  `DirectedMultigraph.card_eulerianTrail_eq_outdeg_mul`,
  `DirectedMultigraph.sum_card_eulerianTrail_eq_card_mul`,
  `DirectedMultigraph.closedEulerianTrailEquivCircuitProdFin`
-/

@[expose] public section

open scoped BigOperators Graph

namespace DirectedMultigraph

/-! ### Arrow Family, Directed Walks, and Chained Edge Sequences -/

section Walks
variable {V E : Type*}

/-- A directed walk from `s` to `t` in `G` along the arrow family `G.Arrow`. -/
abbrev Walk (G : DirectedMultigraph V E) (s t : V) : Type _ :=
  TauCeti.ArrowWalk G.Arrow s t

/-- Single-edge directed walk from `G.src e` to `G.tgt e`. -/
def Walk.single (G : DirectedMultigraph V E) (e : E) : G.Walk (G.src e) (G.tgt e) :=
  TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil (G.src e)) ⟨e, rfl, rfl⟩

/-- Prepend a single edge `e` from `s` to `u` onto a directed walk from `u` to `t`. -/
def Walk.prepend {G : DirectedMultigraph V E} {s u t : V} (e : E)
    (hs : G.src e = s) (ht : G.tgt e = u) (p : G.Walk u t) : G.Walk s t :=
  TauCeti.ArrowWalk.comp (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil s) ⟨e, hs, ht⟩) p

/-- Ordered list of edges traversed by a directed walk `p`. -/
def Walk.edgeList {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) : List E :=
  p.arrows.map (·.2.2.1)

/-- Definitional expansion of `DirectedMultigraph.Walk.edgeList`. -/
theorem Walk.edgeList_def {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) :
    Walk.edgeList p = p.arrows.map (·.2.2.1) := rfl

@[simp, grind =] theorem Walk.edgeList_nil {G : DirectedMultigraph V E} (s : V) :
    Walk.edgeList (TauCeti.ArrowWalk.nil s : G.Walk s s) = [] := by simp [Walk.edgeList]

@[simp, grind =] theorem Walk.edgeList_cons {G : DirectedMultigraph V E} {s u v : V}
    (p : G.Walk s u) (e : G.Arrow u v) :
    Walk.edgeList (TauCeti.ArrowWalk.cons p e) = Walk.edgeList p ++ [e.1] := by
  simp [Walk.edgeList]

@[simp, grind =] theorem Walk.edgeList_comp {G : DirectedMultigraph V E} {s u t : V}
    (p : G.Walk s u) (q : G.Walk u t) :
    Walk.edgeList (TauCeti.ArrowWalk.comp p q) = Walk.edgeList p ++ Walk.edgeList q := by
  simp [Walk.edgeList]

@[simp, grind =] theorem Walk.edgeList_single (G : DirectedMultigraph V E) (e : E) :
    Walk.edgeList (Walk.single G e) = [e] := by simp [Walk.single, Walk.edgeList]

@[simp, grind =] theorem Walk.edgeList_prepend {G : DirectedMultigraph V E} {s u t : V} (e : E)
    (hs : G.src e = s) (ht : G.tgt e = u) (p : G.Walk u t) :
    Walk.edgeList (Walk.prepend e hs ht p) = e :: Walk.edgeList p := by
  simp [Walk.prepend, Walk.edgeList]

@[simp, grind =] theorem Walk.length_edgeList {G : DirectedMultigraph V E} {s t : V}
    (p : G.Walk s t) : (Walk.edgeList p).length = p.length := by simp [Walk.edgeList]

@[simp] theorem Walk.edgeList_eq_nil_iff {G : DirectedMultigraph V E} {s t : V} {p : G.Walk s t} :
    Walk.edgeList p = [] ↔ p.length = 0 := by rw [← List.length_eq_zero_iff, Walk.length_edgeList]

/-- Duplicate-freeness of `Walk.edgeList p` coincides with duplicate-freeness of `p.arrows`. -/
theorem Walk.nodup_edgeList_iff {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) :
    (Walk.edgeList p).Nodup ↔ p.arrows.Nodup :=
  List.nodup_map_iff G.totalArrowEquiv.injective

/-- Membership of an edge `e` in `Walk.edgeList p` coincides with membership of its bundled arrow
in `p.arrows`. -/
theorem Walk.mem_edgeList_iff {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) (e : E) :
    e ∈ Walk.edgeList p ↔
      (⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩ : Σ u v, G.Arrow u v) ∈ p.arrows := by
  change e ∈ p.arrows.map G.totalArrowEquiv ↔ G.totalArrowEquiv.symm e ∈ p.arrows
  rw [List.mem_map]
  exact ⟨fun ⟨a, ha, he⟩ ↦ he ▸ G.totalArrowEquiv.symm_apply_apply a ▸ ha,
    fun ha ↦ ⟨G.totalArrowEquiv.symm e, ha, G.totalArrowEquiv.apply_symm_apply e⟩⟩

private theorem Walk.eq_of_edgeList_eq_aux {G : DirectedMultigraph V E} {s : V} :
    ∀ {t₁ t₂ : V} (p₁ : G.Walk s t₁) (p₂ : G.Walk s t₂),
      Walk.edgeList p₁ = Walk.edgeList p₂ → ∃ h : t₁ = t₂, h ▸ p₁ = p₂
  | _, _, @Quiver.Path.nil V ⟨G.Arrow⟩ _, @Quiver.Path.nil V ⟨G.Arrow⟩ _, _ => ⟨rfl, rfl⟩
  | _, _, @Quiver.Path.nil V ⟨G.Arrow⟩ _, @Quiver.Path.cons V ⟨G.Arrow⟩ _ _ _ p₂ e₂, h => by
      change Walk.edgeList (TauCeti.ArrowWalk.nil s) =
        Walk.edgeList (TauCeti.ArrowWalk.cons p₂ e₂) at h; simp at h
  | _, _, @Quiver.Path.cons V ⟨G.Arrow⟩ _ _ _ p₁ e₁, @Quiver.Path.nil V ⟨G.Arrow⟩ _, h => by
      change Walk.edgeList (TauCeti.ArrowWalk.cons p₁ e₁) =
        Walk.edgeList (TauCeti.ArrowWalk.nil s) at h; simp at h
  | _, _, @Quiver.Path.cons V ⟨G.Arrow⟩ _ _ _ p₁ e₁,
      @Quiver.Path.cons V ⟨G.Arrow⟩ _ _ _ p₂ e₂, h => by
      change Walk.edgeList (TauCeti.ArrowWalk.cons p₁ e₁) =
        Walk.edgeList (TauCeti.ArrowWalk.cons p₂ e₂) at h
      rw [Walk.edgeList_cons, Walk.edgeList_cons] at h
      have hlen : (Walk.edgeList p₁).length = (Walk.edgeList p₂).length := by
        have hc := congrArg List.length h
        simp only [List.length_append, List.length_singleton] at hc
        omega
      obtain ⟨hlist, he⟩ := List.append_inj h hlen
      have he_eq : e₁.1 = e₂.1 := by simpa using he
      obtain ⟨rfl, rfl⟩ := Walk.eq_of_edgeList_eq_aux p₁ p₂ hlist
      have ht : _ = _ := e₁.2.2.symm.trans (he_eq ▸ e₂.2.2)
      subst ht
      exact ⟨rfl, congrArg (TauCeti.ArrowWalk.cons p₁) (Subtype.ext he_eq)⟩

/-- Two directed walks between the same endpoints with equal edge lists are equal. -/
theorem Walk.edgeList_injective {G : DirectedMultigraph V E} {s t : V} :
    Function.Injective (Walk.edgeList (G := G) (s := s) (t := t)) := by
  intro p₁ p₂ h
  obtain ⟨h', hp⟩ := Walk.eq_of_edgeList_eq_aux p₁ p₂ h
  cases h'; exact hp

/-- Predicate characterizing lists `l : List E` that arise as the edge list of a directed walk
from `s` to `t` in `G`. -/
def IsWalkEdgeList (G : DirectedMultigraph V E) (s t : V) : List E → Prop
  | [] => s = t
  | e :: es =>
    G.src e = s ∧ (e :: es).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) ∧
      G.tgt ((e :: es).getLast (List.cons_ne_nil e es)) = t

@[simp, grind =] theorem isWalkEdgeList_nil (G : DirectedMultigraph V E) (s t : V) :
    G.IsWalkEdgeList s t [] ↔ s = t := Iff.rfl

@[simp, grind =] theorem isWalkEdgeList_cons (G : DirectedMultigraph V E) (s t : V) (e : E)
    (es : List E) :
    G.IsWalkEdgeList s t (e :: es) ↔
      G.src e = s ∧ (e :: es).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) ∧
        G.tgt ((e :: es).getLast (List.cons_ne_nil e es)) = t := Iff.rfl

/-- Computable decidability of `DirectedMultigraph.IsWalkEdgeList`. -/
instance instDecidableIsWalkEdgeList [DecidableEq V] (G : DirectedMultigraph V E) (s t : V) :
    ∀ l : List E, Decidable (G.IsWalkEdgeList s t l)
  | [] => inferInstanceAs (Decidable (s = t))
  | e :: es =>
    inferInstanceAs (Decidable (G.src e = s ∧
      (e :: es).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) ∧
        G.tgt ((e :: es).getLast (List.cons_ne_nil e es)) = t))

private theorem isWalkEdgeList_append_singleton {G : DirectedMultigraph V E} {s u v : V}
    {l : List E} (hl : G.IsWalkEdgeList s u l) {e : E} (hs : G.src e = u) (ht : G.tgt e = v) :
    G.IsWalkEdgeList s v (l ++ [e]) := by
  cases l with
  | nil =>
    simp only [isWalkEdgeList_nil] at hl; subst hl
    exact ⟨hs, List.isChain_singleton e, ht⟩
  | cons a as =>
    rcases hl with ⟨hsrc, hchain, hlast⟩
    refine ⟨hsrc, ?_, by simp [ht]⟩
    change ((a :: as) ++ [e]).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂)
    rw [List.isChain_append]
    refine ⟨hchain, List.isChain_singleton e, fun x hx y hy ↦ ?_⟩
    rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil a as),
      Option.some_inj] at hx
    rw [Option.mem_def, List.head?_cons, Option.some_inj] at hy
    rw [← hx, ← hy, hlast, hs]

/-- Every directed walk `p : G.Walk s t` has a valid chained edge list `Walk.edgeList p`. -/
theorem Walk.isWalkEdgeList {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) :
    G.IsWalkEdgeList s t (Walk.edgeList p) := by
  induction p with
  | nil =>
    change G.IsWalkEdgeList s s (Walk.edgeList (TauCeti.ArrowWalk.nil s)); simp
  | cons p e ih =>
    change G.IsWalkEdgeList s _ (Walk.edgeList (TauCeti.ArrowWalk.cons p e))
    rw [Walk.edgeList_cons]
    exact isWalkEdgeList_append_singleton ih e.2.1 e.2.2

/-- The initial edge of any nonempty walk from `s` to `t` has source `s`. -/
theorem Walk.src_head_edgeList {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t)
    (h : Walk.edgeList p ≠ []) : G.src ((Walk.edgeList p).head h) = s := by
  obtain ⟨e, es, hl⟩ := List.exists_cons_of_ne_nil h
  have hw := Walk.isWalkEdgeList p; rw [hl] at hw; simpa [hl] using hw.1

/-- The terminal edge of any nonempty walk from `s` to `t` has target `t`. -/
theorem Walk.tgt_getLast_edgeList {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t)
    (h : Walk.edgeList p ≠ []) : G.tgt ((Walk.edgeList p).getLast h) = t := by
  obtain ⟨e, es, hl⟩ := List.exists_cons_of_ne_nil h
  have hw := Walk.isWalkEdgeList p; rw [hl] at hw; simpa [hl] using hw.2.2

/-- Consecutive edges of `Walk.edgeList p` satisfy `G.tgt e₁ = G.src e₂`. -/
theorem Walk.isChain_edgeList {G : DirectedMultigraph V E} {s t : V} (p : G.Walk s t) :
    (Walk.edgeList p).IsChain (fun e₁ e₂ ↦ G.tgt e₁ = G.src e₂) := by
  have hw := Walk.isWalkEdgeList p
  cases hl : Walk.edgeList p with
  | nil => exact List.isChain_nil
  | cons e es => rw [hl] at hw; exact hw.2.1

/-- Construct a directed walk from any edge list satisfying `G.IsWalkEdgeList s t l`. -/
def Walk.ofEdgeList {G : DirectedMultigraph V E} :
    ∀ {s t : V} (l : List E), G.IsWalkEdgeList s t l → G.Walk s t
  | s, _, [], h => h ▸ TauCeti.ArrowWalk.nil s
  | s, _, [e], h => TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil s) ⟨e, h.1, h.2.2⟩
  | _, t, e₁ :: e₂ :: es, h =>
    have hw' : G.IsWalkEdgeList (G.tgt e₁) t (e₂ :: es) :=
      let hchain := List.isChain_cons_cons.mp h.2.1
      ⟨hchain.1.symm, hchain.2, h.2.2⟩
    Walk.prepend e₁ h.1 rfl (Walk.ofEdgeList (e₂ :: es) hw')

@[simp, grind =] theorem Walk.edgeList_ofEdgeList {G : DirectedMultigraph V E} :
    ∀ {s t : V} (l : List E) (h : G.IsWalkEdgeList s t l),
      Walk.edgeList (Walk.ofEdgeList l h) = l
  | _, _, [], h => by subst h; simp [Walk.ofEdgeList]
  | _, _, [e], _ => by simp [Walk.ofEdgeList, Walk.edgeList]
  | _, _, e₁ :: e₂ :: es, _ => by
    rw [Walk.ofEdgeList, Walk.edgeList_prepend]
    congr 1
    exact Walk.edgeList_ofEdgeList (e₂ :: es) _

/-- Canonical computable equivalence between directed walks `G.Walk s t` and chained edge lists
`{l : List E // G.IsWalkEdgeList s t l}`. -/
def walkEquivEdgeList (G : DirectedMultigraph V E) (s t : V) :
    G.Walk s t ≃ {l : List E // G.IsWalkEdgeList s t l} where
  toFun p := ⟨Walk.edgeList p, Walk.isWalkEdgeList p⟩
  invFun l := Walk.ofEdgeList l.1 l.2
  left_inv p := by
    exact Walk.edgeList_injective (Walk.edgeList_ofEdgeList _ (Walk.isWalkEdgeList p))
  right_inv l := by exact Subtype.ext (Walk.edgeList_ofEdgeList l.1 l.2)

@[simp, grind =] theorem walkEquivEdgeList_apply_coe (G : DirectedMultigraph V E) {s t : V}
    (p : G.Walk s t) : (G.walkEquivEdgeList s t p : List E) = Walk.edgeList p := rfl

@[simp, grind =] theorem edgeList_walkEquivEdgeList_symm (G : DirectedMultigraph V E) {s t : V}
    (l : {l : List E // G.IsWalkEdgeList s t l}) :
    Walk.edgeList ((G.walkEquivEdgeList s t).symm l) = l.1 :=
  Walk.edgeList_ofEdgeList l.1 l.2

/-- Every directed walk in `G` induces undirected reachability in `G.toGraph`. -/
theorem Walk.toGraph_reachable {G : DirectedMultigraph V E} {u v : V} (p : G.Walk u v) :
    G.toGraph.Reachable u v := by
  induction p with
  | nil => exact Graph.Reachable.refl (Set.mem_univ _)
  | cons _ e ih =>
    exact ih.trans (Graph.IsLink.reachable ((G.toGraph_isLink e.1 _ _).mpr (Or.inl e.2)))

/-- On a finite edge set, `G.ReachesIn Finset.univ u v` holds if and only if `G.Walk u v` is
nonempty. -/
theorem reachesIn_univ_iff_nonempty_walk [Fintype E] (G : DirectedMultigraph V E) (u v : V) :
    G.ReachesIn Finset.univ u v ↔ Nonempty (G.Walk u v) := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨TauCeti.ArrowWalk.nil u⟩
    | tail _ hstep ih =>
      rcases hstep with ⟨e, -, hs, ht⟩
      obtain ⟨p⟩ := ih
      exact ⟨TauCeti.ArrowWalk.cons p ⟨e, hs, ht⟩⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact ReachesIn.refl G Finset.univ u
    | @cons x y _ e ih =>
      exact ih.trans (Relation.ReflTransGen.single ⟨e.1, Finset.mem_univ e.1, e.2.1, e.2.2⟩)

end Walks

/-! ### Active Vertices, Degree Balance, and Directed Eulerian Trails -/

section EulerianTrails
variable {V E : Type*}

/-- A vertex `v` is active in `G` if at least one edge has `v` as source or target. -/
def IsActive (G : DirectedMultigraph V E) (v : V) : Prop :=
  ∃ e : E, G.src e = v ∨ G.tgt e = v

/-- Definitional expansion of `DirectedMultigraph.IsActive`. -/
theorem isActive_def (G : DirectedMultigraph V E) (v : V) :
    G.IsActive v ↔ ∃ e : E, G.src e = v ∨ G.tgt e = v := Iff.rfl

@[simp, grind =] theorem isActive_iff (G : DirectedMultigraph V E) (v : V) :
    G.IsActive v ↔ ∃ e : E, G.src e = v ∨ G.tgt e = v := Iff.rfl

/-- The source of any edge is an active vertex. -/
theorem IsActive.of_src (G : DirectedMultigraph V E) (e : E) : G.IsActive (G.src e) :=
  ⟨e, Or.inl rfl⟩

/-- The target of any edge is an active vertex. -/
theorem IsActive.of_tgt (G : DirectedMultigraph V E) (e : E) : G.IsActive (G.tgt e) :=
  ⟨e, Or.inr rfl⟩

/-- On a finite edge type, `v` is active if and only if `0 < G.outdeg v + G.indeg v`. -/
theorem isActive_iff_outdeg_add_indeg_pos [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    G.IsActive v ↔ 0 < G.outdeg v + G.indeg v := by
  rw [Nat.add_pos_iff_pos_or_pos, outdeg_def, indeg_def, Finset.card_pos, Finset.card_pos]
  simp [Finset.Nonempty, isActive_iff, exists_or]

/-- Computable decidability of `DirectedMultigraph.IsBalanced` on finite directed multigraphs. -/
instance instDecidableIsBalanced [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) : Decidable G.IsBalanced :=
  Fintype.decidableForallFintype

/-- In-degree equals out-degree at every vertex of a balanced directed multigraph. -/
theorem IsBalanced.indeg_eq_outdeg [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E}
    (hG : G.IsBalanced) (v : V) : G.indeg v = G.outdeg v := hG v

/-- Out-degree equals in-degree at every vertex of a balanced directed multigraph. -/
theorem IsBalanced.outdeg_eq_indeg [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E}
    (hG : G.IsBalanced) (v : V) : G.outdeg v = G.indeg v := (hG v).symm

/-- On a balanced directed multigraph, `v` is active if and only if `0 < G.outdeg v`. -/
theorem IsBalanced.isActive_iff_outdeg_pos [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsBalanced) (v : V) :
    G.IsActive v ↔ 0 < G.outdeg v := by
  rw [G.isActive_iff_outdeg_add_indeg_pos v, hG.indeg_eq_outdeg v]; omega

/-- On a balanced directed multigraph, `v` is active if and only if `0 < G.indeg v`. -/
theorem IsBalanced.isActive_iff_indeg_pos [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsBalanced) (v : V) :
    G.IsActive v ↔ 0 < G.indeg v := by
  rw [hG.isActive_iff_outdeg_pos v, hG.outdeg_eq_indeg v]

/-- A directed walk `p` from `s` to `t` is an Eulerian trail of `G` if its traversed edge list is
duplicate-free and contains every edge of `G`. -/
def IsEulerianTrail {s t : V} (G : DirectedMultigraph V E) (p : G.Walk s t) : Prop :=
  (Walk.edgeList p).Nodup ∧ ∀ e : E, e ∈ Walk.edgeList p

/-- Definitional expansion of `DirectedMultigraph.IsEulerianTrail`. -/
theorem isEulerianTrail_def {s t : V} (G : DirectedMultigraph V E) (p : G.Walk s t) :
    G.IsEulerianTrail p ↔ (Walk.edgeList p).Nodup ∧ ∀ e : E, e ∈ Walk.edgeList p := Iff.rfl

@[grind =] theorem isEulerianTrail_iff {s t : V} {G : DirectedMultigraph V E} {p : G.Walk s t} :
    G.IsEulerianTrail p ↔ (Walk.edgeList p).Nodup ∧ ∀ e : E, e ∈ Walk.edgeList p := Iff.rfl

/-- An Eulerian trail traverses no edge twice. -/
theorem IsEulerianTrail.nodup_edgeList {s t : V} {G : DirectedMultigraph V E}
    {p : G.Walk s t} (hp : G.IsEulerianTrail p) : (Walk.edgeList p).Nodup := hp.1

/-- An Eulerian trail traverses every edge of `G`. -/
theorem IsEulerianTrail.mem_edgeList {s t : V} {G : DirectedMultigraph V E}
    {p : G.Walk s t} (hp : G.IsEulerianTrail p) (e : E) : e ∈ Walk.edgeList p := hp.2 e

/-- An Eulerian trail traverses no bundled arrow twice. -/
theorem IsEulerianTrail.nodup_arrows {s t : V} {G : DirectedMultigraph V E}
    {p : G.Walk s t} (hp : G.IsEulerianTrail p) : p.arrows.Nodup :=
  (Walk.nodup_edgeList_iff p).mp hp.1

/-- On a finite edge type, every Eulerian trail has edge-list length equal to `Fintype.card E`. -/
theorem IsEulerianTrail.length_edgeList_eq_card [Fintype E] {s t : V}
    {G : DirectedMultigraph V E} {p : G.Walk s t} (hp : G.IsEulerianTrail p) :
    (Walk.edgeList p).length = Fintype.card E := by
  classical
  have huniv : (Walk.edgeList p).toFinset = Finset.univ := by ext e; simp [hp.mem_edgeList e]
  rw [← Finset.card_univ, ← huniv, List.toFinset_card_of_nodup hp.nodup_edgeList]

/-- On a finite edge type, every Eulerian trail has length equal to `Fintype.card E`. -/
theorem IsEulerianTrail.length_eq_card [Fintype E] {s t : V}
    {G : DirectedMultigraph V E} {p : G.Walk s t} (hp : G.IsEulerianTrail p) :
    p.length = Fintype.card E := by
  rw [← Walk.length_edgeList p, hp.length_edgeList_eq_card]

private theorem count_src_edgeList_add_ite_eq [DecidableEq V] {G : DirectedMultigraph V E}
    {s t : V} (p : G.Walk s t) (u : V) :
    ((Walk.edgeList p).map G.src).count u + (if u = t then 1 else 0) =
      ((Walk.edgeList p).map G.tgt).count u + (if u = s then 1 else 0) := by
  induction p with
  | nil =>
    change ((Walk.edgeList (TauCeti.ArrowWalk.nil s)).map G.src).count u + _ = _; simp
  | @cons x y p e ih =>
    change ((Walk.edgeList (TauCeti.ArrowWalk.cons p e)).map G.src).count u + _ = _
    rw [Walk.edgeList_cons, List.map_append, List.map_singleton, List.map_append,
      List.map_singleton, List.count_append, List.count_append, List.count_singleton,
      List.count_singleton, e.2.1, e.2.2]
    simp only [beq_iff_eq, eq_comm (b := u)]
    omega

private theorem card_filter_univ_eq_count_map [Fintype E] [DecidableEq V]
    {L : List E} (hL : L.Nodup) (hall : ∀ e : E, e ∈ L) (f : E → V) (u : V) :
    (Finset.univ.filter fun e : E ↦ f e = u).card = (L.map f).count u := by
  classical
  have huniv : L.toFinset = Finset.univ := by ext e; simp [hall e]
  have hfeq : L.toFinset.filter (fun e ↦ f e = u) = (L.filter fun e ↦ f e == u).toFinset := by
    ext e; simp [beq_iff_eq]
  have hlen : ∀ l : List E, (l.filter fun e ↦ f e == u).length = (l.map f).count u := by
    intro l; induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]; split_ifs <;> simp [ih]
  rw [← huniv, hfeq, List.toFinset_card_of_nodup (hL.filter _), hlen L]

/-- Degree identity along a directed Eulerian trail from `s` to `t`. -/
theorem IsEulerianTrail.outdeg_add_ite_eq [Fintype E] [DecidableEq V] {s t : V}
    {G : DirectedMultigraph V E} {p : G.Walk s t} (hp : G.IsEulerianTrail p) (u : V) :
    G.outdeg u + (if u = t then 1 else 0) = G.indeg u + (if u = s then 1 else 0) := by
  rw [outdeg_def, outEdges_def, indeg_def, inEdges_def,
    card_filter_univ_eq_count_map hp.nodup_edgeList hp.mem_edgeList G.src u,
    card_filter_univ_eq_count_map hp.nodup_edgeList hp.mem_edgeList G.tgt u]
  exact count_src_edgeList_add_ite_eq p u

/-- Every active vertex of `G` is reachable from `s` by a directed walk whenever `G` admits an
Eulerian trail starting at `s`. -/
theorem IsEulerianTrail.nonempty_walk_of_isActive {s t u : V} {G : DirectedMultigraph V E}
    {p : G.Walk s t} (hp : G.IsEulerianTrail p) (hu : G.IsActive u) :
    Nonempty (G.Walk s u) := by
  rcases hu with ⟨e, rfl | rfl⟩
  · obtain ⟨p₁, _, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows
      ((Walk.mem_edgeList_iff p e).mp (hp.mem_edgeList e))
    exact ⟨p₁⟩
  · obtain ⟨p₁, _, _⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows
      ((Walk.mem_edgeList_iff p e).mp (hp.mem_edgeList e))
    exact ⟨TauCeti.ArrowWalk.cons p₁ ⟨e, rfl, rfl⟩⟩

/-- Every active vertex of `G` is weakly reachable from `s` in `G.toGraph` whenever `G` admits an
Eulerian trail starting at `s`. -/
theorem IsEulerianTrail.toGraph_reachable_of_isActive {s t u : V} {G : DirectedMultigraph V E}
    {p : G.Walk s t} (hp : G.IsEulerianTrail p) (hu : G.IsActive u) :
    G.toGraph.Reachable s u := by
  obtain ⟨q⟩ := hp.nonempty_walk_of_isActive hu; exact Walk.toGraph_reachable q

/-- Bundled directed Eulerian trail from `s` to `t` in `G`. -/
@[ext]
structure EulerianTrail (G : DirectedMultigraph V E) (s t : V) where
  /-- Underlying directed walk from `s` to `t`. -/
  walk : G.Walk s t
  /-- Proof that `walk` traverses every edge of `G` without repetition. -/
  isEulerian : G.IsEulerianTrail walk

/-- Equivalence between `G.EulerianTrail s t` and `{p : G.Walk s t // G.IsEulerianTrail p}`. -/
def EulerianTrail.equivSubtype (G : DirectedMultigraph V E) (s t : V) :
    G.EulerianTrail s t ≃ {p : G.Walk s t // G.IsEulerianTrail p} where
  toFun c := ⟨c.walk, c.isEulerian⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two Eulerian trails between the same endpoints with equal edge lists are equal. -/
theorem EulerianTrail.edgeList_injective {G : DirectedMultigraph V E} {s t : V} :
    Function.Injective (fun c : G.EulerianTrail s t ↦ Walk.edgeList c.walk) :=
  fun _ _ h ↦ EulerianTrail.ext (Walk.edgeList_injective h)

/-- Construct an Eulerian trail from a duplicate-free chained edge list covering `E`. -/
def EulerianTrail.ofEdgeList {G : DirectedMultigraph V E} {s t : V} (l : List E)
    (hw : G.IsWalkEdgeList s t l) (hn : l.Nodup) (hm : ∀ e : E, e ∈ l) : G.EulerianTrail s t where
  walk := Walk.ofEdgeList l hw
  isEulerian := by rw [isEulerianTrail_iff, Walk.edgeList_ofEdgeList]; exact ⟨hn, hm⟩

@[simp, grind =] theorem EulerianTrail.edgeList_ofEdgeList {G : DirectedMultigraph V E} {s t : V}
    (l : List E) (hw : G.IsWalkEdgeList s t l) (hn : l.Nodup) (hm : ∀ e : E, e ∈ l) :
    Walk.edgeList (EulerianTrail.ofEdgeList l hw hn hm).walk = l :=
  Walk.edgeList_ofEdgeList l hw

/-- Equivalence between `G.EulerianTrail s t` and valid duplicate-free edge lists covering `E`. -/
def eulerianTrailEquivEdgeList (G : DirectedMultigraph V E) (s t : V) :
    G.EulerianTrail s t ≃
      {l : List E // G.IsWalkEdgeList s t l ∧ l.Nodup ∧ ∀ e : E, e ∈ l} where
  toFun c := ⟨Walk.edgeList c.walk, Walk.isWalkEdgeList c.walk, c.isEulerian.1, c.isEulerian.2⟩
  invFun l := EulerianTrail.ofEdgeList l.1 l.2.1 l.2.2.1 l.2.2.2
  left_inv c := by
    exact EulerianTrail.edgeList_injective (Walk.edgeList_ofEdgeList _ (Walk.isWalkEdgeList c.walk))
  right_inv l := by exact Subtype.ext (Walk.edgeList_ofEdgeList l.1 l.2.1)

/-- Transport an Eulerian trail along endpoint equalities without altering its edge list. -/
def EulerianTrail.castEndpoints {G : DirectedMultigraph V E} {s₁ t₁ s₂ t₂ : V}
    (hs : s₁ = s₂) (ht : t₁ = t₂) (c : G.EulerianTrail s₁ t₁) : G.EulerianTrail s₂ t₂ :=
  hs ▸ ht ▸ c

@[simp, grind =] theorem EulerianTrail.edgeList_castEndpoints {G : DirectedMultigraph V E}
    {s₁ t₁ s₂ t₂ : V} (hs : s₁ = s₂) (ht : t₁ = t₂) (c : G.EulerianTrail s₁ t₁) :
    Walk.edgeList (c.castEndpoints hs ht).walk = Walk.edgeList c.walk := by
  subst hs; subst ht; rfl

private theorem nodup_all_length_eq_card [Fintype E] {l : List E}
    (hn : l.Nodup) (hm : ∀ e : E, e ∈ l) : l.length = Fintype.card E := by
  classical
  have huniv : l.toFinset = Finset.univ := by ext e; simp [hm e]
  rw [← Finset.card_univ, ← huniv, List.toFinset_card_of_nodup hn]

/-- Computable equivalence between `G.EulerianTrail s t` and edge enumerations
`σ : Fin (Fintype.card E) ≃ E` whose induced list is a walk from `s` to `t`. -/
def eulerianTrailEquivFinEquiv [Fintype E] [DecidableEq E]
    (G : DirectedMultigraph V E) (s t : V) :
    G.EulerianTrail s t ≃
      {σ : Fin (Fintype.card E) ≃ E // G.IsWalkEdgeList s t (List.ofFn σ)} :=
  (G.eulerianTrailEquivEdgeList s t).trans
    { toFun := fun l ↦
        have hlen : l.1.length = Fintype.card E := by exact nodup_all_length_eq_card l.2.2.1 l.2.2.2
        ⟨{ toFun := fun i ↦ l.1[i.1]'(by omega)
           invFun := fun e ↦ ⟨l.1.idxOf e, by
             have hlt := List.idxOf_lt_length_iff.mpr (l.2.2.2 e); omega⟩
           left_inv := fun i ↦ by exact Fin.ext (l.2.2.1.idxOf_getElem i.1 (by omega))
           right_inv := fun e ↦ by
             exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (l.2.2.2 e)) },
          by
            have heq : (List.ofFn fun i : Fin (Fintype.card E) ↦ l.1[i.1]'(by omega)) = l.1 :=
              List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp)
            change G.IsWalkEdgeList s t
              (List.ofFn fun i : Fin (Fintype.card E) ↦ l.1[i.1]'(by omega))
            rw [heq]; exact l.2.1⟩
      invFun := fun σ ↦
        ⟨List.ofFn σ.1, σ.2, List.nodup_ofFn.mpr σ.1.injective,
          fun e ↦ List.mem_ofFn.mpr ⟨σ.1.symm e, σ.1.apply_symm_apply e⟩⟩
      left_inv := fun l ↦ by
        apply Subtype.ext
        have hlen := nodup_all_length_eq_card l.2.2.1 l.2.2.2
        exact List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp)
      right_inv := fun σ ↦ by apply Subtype.ext; apply Equiv.ext; intro i; simp }

/-- `List.ofFn` applied to the edge enumeration `(G.eulerianTrailEquivFinEquiv s t c).1`
recovers the walk edge list `Walk.edgeList c.walk`. -/
@[simp, grind =] theorem list_ofFn_eulerianTrailEquivFinEquiv [Fintype E] [DecidableEq E]
    {G : DirectedMultigraph V E} {s t : V} (c : G.EulerianTrail s t) :
    List.ofFn (G.eulerianTrailEquivFinEquiv s t c).1 = Walk.edgeList c.walk := by
  have h := congrArg (fun x : G.EulerianTrail s t ↦ Walk.edgeList x.walk)
    ((G.eulerianTrailEquivFinEquiv s t).symm_apply_apply c)
  simpa [eulerianTrailEquivFinEquiv, eulerianTrailEquivEdgeList] using h

/-- Finite type instance for directed Eulerian trails `G.EulerianTrail s t`. -/
instance instFintypeEulerianTrail [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (s t : V) : Fintype (G.EulerianTrail s t) :=
  Fintype.ofEquiv _ (G.eulerianTrailEquivFinEquiv s t).symm

/-- Finite type instance for subtypes `{p : G.Walk s t // G.IsEulerianTrail p}`. -/
instance instFintypeSubtypeIsEulerianTrail [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (s t : V) : Fintype {p : G.Walk s t // G.IsEulerianTrail p} :=
  Fintype.ofEquiv _ (EulerianTrail.equivSubtype G s t)

end EulerianTrails

/-! ### Clark's Barycentric Arc-Subdivision Reduction -/

section Subdivide
variable {V E : Type*}

/-- Barycentric arc-subdivision simple digraph on `V ⊕ E`, replacing each edge `e : E` by the two
arcs `Sum.inl (G.src e) → Sum.inr e` and `Sum.inr e → Sum.inl (G.tgt e)`. -/
def subdivide (G : DirectedMultigraph V E) : Digraph (V ⊕ E) where
  Adj
    | Sum.inl v, Sum.inr e => G.src e = v
    | Sum.inr e, Sum.inl w => G.tgt e = w
    | Sum.inl _, Sum.inl _ => False
    | Sum.inr _, Sum.inr _ => False

/-- Characterization of adjacency in `G.subdivide`. -/
theorem subdivide_adj_iff (G : DirectedMultigraph V E) (x y : V ⊕ E) :
    G.subdivide.Adj x y ↔
      (∃ v e, x = Sum.inl v ∧ y = Sum.inr e ∧ G.src e = v) ∨
        (∃ e w, x = Sum.inr e ∧ y = Sum.inl w ∧ G.tgt e = w) := by
  cases x <;> cases y <;> simp [subdivide, eq_comm]

@[simp, grind =] theorem subdivide_adj_inl_inr (G : DirectedMultigraph V E) (v : V) (e : E) :
    G.subdivide.Adj (Sum.inl v) (Sum.inr e) ↔ G.src e = v := Iff.rfl

@[simp, grind =] theorem subdivide_adj_inr_inl (G : DirectedMultigraph V E) (e : E) (w : V) :
    G.subdivide.Adj (Sum.inr e) (Sum.inl w) ↔ G.tgt e = w := Iff.rfl

@[simp] theorem subdivide_adj_inl_inl (G : DirectedMultigraph V E) (u v : V) :
    ¬ G.subdivide.Adj (Sum.inl u) (Sum.inl v) := id

@[simp] theorem subdivide_adj_inr_inr (G : DirectedMultigraph V E) (e₁ e₂ : E) :
    ¬ G.subdivide.Adj (Sum.inr e₁) (Sum.inr e₂) := id

/-- Computable decidability of adjacency in the subdivision digraph `G.subdivide`. -/
instance instDecidableRelSubdivideAdj [DecidableEq V] (G : DirectedMultigraph V E) :
    DecidableRel G.subdivide.Adj
  | Sum.inl v, Sum.inr e => inferInstanceAs (Decidable (G.src e = v))
  | Sum.inr e, Sum.inl w => inferInstanceAs (Decidable (G.tgt e = w))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- Canonical bijection between arrows of `G.subdivide` and `E × Bool`, sending
`Sum.inl (G.src e) → Sum.inr e` to `(e, true)` and `Sum.inr e → Sum.inl (G.tgt e)` to
`(e, false)`. -/
def subdivideArrowEquiv (G : DirectedMultigraph V E) :
    (Σ x y, G.subdivide.AdjHom x y) ≃ E × Bool where
  toFun
    | ⟨Sum.inl _, Sum.inr e, _⟩ => (e, true)
    | ⟨Sum.inr e, Sum.inl _, _⟩ => (e, false)
    | ⟨Sum.inl _, Sum.inl _, h⟩ => False.elim h.down
    | ⟨Sum.inr _, Sum.inr _, h⟩ => False.elim h.down
  invFun
    | (e, true) => ⟨Sum.inl (G.src e), Sum.inr e, ⟨rfl⟩⟩
    | (e, false) => ⟨Sum.inr e, Sum.inl (G.tgt e), ⟨rfl⟩⟩
  left_inv
    | ⟨Sum.inl _, Sum.inr _, h⟩ => by cases h.down; rfl
    | ⟨Sum.inr _, Sum.inl _, h⟩ => by cases h.down; rfl
    | ⟨Sum.inl _, Sum.inl _, h⟩ => False.elim h.down
    | ⟨Sum.inr _, Sum.inr _, h⟩ => False.elim h.down
  right_inv
    | (_, true) => rfl
    | (_, false) => rfl

/-- The barycentric subdivision of any directed multigraph is loopless. -/
@[simp] theorem subdivide_isLoopless (G : DirectedMultigraph V E) : G.subdivide.IsLoopless := by
  rintro (v | e) <;> simp

/-- Every edge-vertex `Sum.inr e` is active in `G.subdivide`. -/
@[simp] theorem subdivide_isActive_inr (G : DirectedMultigraph V E) (e : E) :
    G.subdivide.IsActive (Sum.inr e) := ⟨Sum.inl (G.tgt e), Or.inl rfl⟩

/-- A vertex `Sum.inl v` is active in `G.subdivide` if and only if `v` is active in `G`. -/
@[simp] theorem subdivide_isActive_inl_iff (G : DirectedMultigraph V E) (v : V) :
    G.subdivide.IsActive (Sum.inl v) ↔ G.IsActive v := by
  rw [Digraph.isActive_iff, isActive_iff]
  constructor
  · rintro ⟨w | e, h | h⟩
    · exact False.elim h
    · exact False.elim h
    · exact ⟨e, Or.inl h⟩
    · exact ⟨e, Or.inr h⟩
  · rintro ⟨e, h | h⟩
    · exact ⟨Sum.inr e, Or.inl h⟩
    · exact ⟨Sum.inr e, Or.inr h⟩

/-- Out-degree of `Sum.inl v` in `G.subdivide` equals `G.outdeg v`. -/
@[simp] theorem subdivide_outDegree_inl [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    G.subdivide.outDegree (Sum.inl v) = G.outdeg v := by
  have heq : Finset.univ.filter (G.subdivide.Adj (Sum.inl v)) =
      (G.outEdges v).map Function.Embedding.inr := by ext (u | e) <;> simp
  rw [Digraph.outDegree_eq_card_filter, heq, Finset.card_map, outdeg_def]

/-- In-degree of `Sum.inl v` in `G.subdivide` equals `G.indeg v`. -/
@[simp] theorem subdivide_inDegree_inl [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    G.subdivide.inDegree (Sum.inl v) = G.indeg v := by
  have heq : Finset.univ.filter (fun x ↦ G.subdivide.Adj x (Sum.inl v)) =
      (G.inEdges v).map Function.Embedding.inr := by ext (u | e) <;> simp
  rw [Digraph.inDegree_eq_card_filter, heq, Finset.card_map, indeg_def]

/-- Out-degree of every edge-vertex `Sum.inr e` in `G.subdivide` equals `1`. -/
@[simp] theorem subdivide_outDegree_inr [Fintype V] [Fintype E]
    (G : DirectedMultigraph V E) (e : E) :
    G.subdivide.outDegree (Sum.inr e) = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨Sum.inl (G.tgt e), ?_⟩
  ext (u | e') <;> simp [eq_comm]

/-- In-degree of every edge-vertex `Sum.inr e` in `G.subdivide` equals `1`. -/
@[simp] theorem subdivide_inDegree_inr [Fintype V] [Fintype E]
    (G : DirectedMultigraph V E) (e : E) :
    G.subdivide.inDegree (Sum.inr e) = 1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Finset.card_eq_one]
  refine ⟨Sum.inl (G.src e), ?_⟩
  ext (u | e') <;> simp [eq_comm]

/-- `G.subdivide` is balanced if and only if `G` is balanced. -/
@[simp] theorem subdivide_isBalanced_iff [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    G.subdivide.IsBalanced ↔ G.IsBalanced := by
  rw [Digraph.isBalanced_iff, DirectedMultigraph.isBalanced_iff]
  refine ⟨fun h v ↦ by simpa using h (Sum.inl v), ?_⟩
  rintro h (v | e) <;> simp [h]

/-- Undirected reachability between `Sum.inl u` and `Sum.inl w` in
`G.subdivide.toSimpleGraphInclusive` coincides with reachability between `u` and `w` in
`G.toGraph`. -/
theorem subdivide_reachable_inl_iff (G : DirectedMultigraph V E) (u w : V) :
    G.subdivide.toSimpleGraphInclusive.Reachable (Sum.inl u) (Sum.inl w) ↔
      G.toGraph.Reachable u w := by
  constructor
  · intro h
    let proj : V ⊕ E → V := Sum.elim id G.src
    suffices ∀ {x y : V ⊕ E}, G.subdivide.toSimpleGraphInclusive.Reachable x y →
        G.toGraph.Reachable (proj x) (proj y) from this h
    intro x y ⟨walk⟩
    induction walk with
    | nil => exact Graph.Reachable.refl (Set.mem_univ _)
    | @cons a b c hadj _ ih =>
      have hstep : G.toGraph.Reachable (proj a) (proj b) := by
        cases a with
        | inl v =>
          cases b with
          | inl _ => exfalso; rcases hadj.2 with h' | h' <;> exact h'
          | inr e =>
            rcases hadj.2 with hsrc | htgt
            · simp [proj, show G.src e = v from hsrc]
            · exact Graph.IsLink.reachable ((G.toGraph_isLink e v (G.src e)).mpr
                (Or.inr ⟨rfl, htgt⟩))
        | inr e =>
          cases b with
          | inl v =>
            rcases hadj.2 with htgt | hsrc
            · exact Graph.IsLink.reachable ((G.toGraph_isLink e (G.src e) v).mpr
                (Or.inl ⟨rfl, htgt⟩))
            · simp [proj, show G.src e = v from hsrc]
          | inr _ => exfalso; rcases hadj.2 with h' | h' <;> exact h'
      exact hstep.trans ih
  · intro h
    obtain ⟨-, ⟨walk⟩⟩ := Graph.reachable_def.mp h
    clear h
    induction walk with
    | nil => exact .refl _
    | @cons a b c e hlink _ ih =>
      have h1 : G.subdivide.toSimpleGraphInclusive.Adj (Sum.inl (G.src e)) (Sum.inr e) :=
        ⟨by simp, Or.inl rfl⟩
      have h2 : G.subdivide.toSimpleGraphInclusive.Adj (Sum.inr e) (Sum.inl (G.tgt e)) :=
        ⟨by simp, Or.inl rfl⟩
      rcases (G.toGraph_isLink e a b).mp hlink with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · subst hs; subst ht; exact (h1.reachable.trans h2.reachable).trans ih
      · subst hs; subst ht; exact (h2.symm.reachable.trans h1.symm.reachable).trans ih

/-- Active-vertex weak reachability from `Sum.inl s` in `G.subdivide` coincides with active-vertex
weak reachability from `s` in `G.toGraph`. -/
theorem subdivide_forall_isActive_reachable_iff (G : DirectedMultigraph V E) (s : V) :
    (∀ z : V ⊕ E, G.subdivide.IsActive z →
        G.subdivide.toSimpleGraphInclusive.Reachable (Sum.inl s) z) ↔
      ∀ u : V, G.IsActive u → G.toGraph.Reachable s u := by
  constructor
  · intro h u hu
    exact (G.subdivide_reachable_inl_iff s u).mp
      (h (Sum.inl u) ((G.subdivide_isActive_inl_iff u).mpr hu))
  · rintro h (u | e) hz
    · exact (G.subdivide_reachable_inl_iff s u).mpr
        (h u ((G.subdivide_isActive_inl_iff u).mp hz))
    · have hs_src : G.subdivide.toSimpleGraphInclusive.Reachable
          (Sum.inl s) (Sum.inl (G.src e)) :=
        (G.subdivide_reachable_inl_iff s (G.src e)).mpr (h (G.src e) (IsActive.of_src G e))
      exact hs_src.trans (SimpleGraph.Adj.reachable ⟨by simp, Or.inl rfl⟩)

/-- Subdivide a directed walk `p : G.Walk s t` into a directed walk from `Sum.inl s` to
`Sum.inl t` in `G.subdivide`. -/
def Walk.subdivide {G : DirectedMultigraph V E} {s : V} :
    ∀ {t : V}, G.Walk s t → TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t)
  | _, @Quiver.Path.nil V ⟨G.Arrow⟩ _ => TauCeti.ArrowWalk.nil (Sum.inl s)
  | _, @Quiver.Path.cons V ⟨G.Arrow⟩ _ u v p e =>
    have h₁ : G.subdivide.AdjHom (Sum.inl u) (Sum.inr e.1) := ⟨e.2.1⟩
    have h₂ : G.subdivide.AdjHom (Sum.inr e.1) (Sum.inl v) := ⟨e.2.2⟩
    TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.cons (Walk.subdivide p) h₁) h₂

@[simp, grind =] theorem Walk.subdivide_nil {G : DirectedMultigraph V E} (s : V) :
    Walk.subdivide (TauCeti.ArrowWalk.nil s : G.Walk s s) =
      TauCeti.ArrowWalk.nil (Sum.inl s) := rfl

@[simp, grind =] theorem Walk.subdivide_cons {G : DirectedMultigraph V E} {s u v : V}
    (p : G.Walk s u) (e : G.Arrow u v) :
    Walk.subdivide (TauCeti.ArrowWalk.cons p e) =
      TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons (Walk.subdivide p)
          (⟨e.2.1⟩ : G.subdivide.AdjHom (Sum.inl u) (Sum.inr e.1)))
        (⟨e.2.2⟩ : G.subdivide.AdjHom (Sum.inr e.1) (Sum.inl v)) := rfl

/-- Reconstruct a directed walk in `G` from a bounded-length walk between `V`-vertices in
`G.subdivide`. -/
def Walk.unsubdivideAux {G : DirectedMultigraph V E} {s : V} :
    ∀ (n : ℕ) {t : V} (q : TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t)),
      TauCeti.ArrowWalk.length q ≤ n → G.Walk s t
  | _, _, @Quiver.Path.nil (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _, _ => TauCeti.ArrowWalk.nil s
  | 0, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ _ _ q _, hlen =>
    False.elim (Nat.not_succ_le_zero (TauCeti.ArrowWalk.length q) hlen)
  | _ + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inl _) _ _ h₂, _ =>
    False.elim h₂.down
  | _ + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr _) _
      (@Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr _) _ _ h₁) _, _ =>
    False.elim h₁.down
  | n + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr e) _
      (@Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inl _) _ q₀ h₁) h₂, hlen =>
    have hlen₀ : TauCeti.ArrowWalk.length q₀ ≤ n := by
      change TauCeti.ArrowWalk.length q₀ + 1 + 1 ≤ n + 1 at hlen; omega
    TauCeti.ArrowWalk.cons (Walk.unsubdivideAux n q₀ hlen₀) ⟨e, h₁.down, h₂.down⟩

private theorem Walk.subdivide_unsubdivideAux {G : DirectedMultigraph V E} {s : V} :
    ∀ (n : ℕ) {t : V} (q : TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t))
      (hlen : TauCeti.ArrowWalk.length q ≤ n), Walk.subdivide (Walk.unsubdivideAux n q hlen) = q
  | n, _, @Quiver.Path.nil (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _, _ => by cases n <;> rfl
  | 0, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ _ _ q _, hlen =>
    False.elim (Nat.not_succ_le_zero (TauCeti.ArrowWalk.length q) hlen)
  | _ + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inl _) _ _ h₂, _ =>
    False.elim h₂.down
  | _ + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr _) _
      (@Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr _) _ _ h₁) _, _ =>
    False.elim h₁.down
  | n + 1, _, @Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inr _) _
      (@Quiver.Path.cons (V ⊕ E) ⟨G.subdivide.AdjHom⟩ _ (Sum.inl _) _ q₀ _) _, _ => by
    rw [Walk.unsubdivideAux, Walk.subdivide_cons, Walk.subdivide_unsubdivideAux n q₀]; rfl

private theorem Walk.unsubdivideAux_subdivide {G : DirectedMultigraph V E} {s t : V}
    (p : G.Walk s t) :
    ∀ (n : ℕ) (hlen : TauCeti.ArrowWalk.length (Walk.subdivide p) ≤ n),
      Walk.unsubdivideAux n (Walk.subdivide p) hlen = p := by
  induction p with
  | nil => intro n _; cases n <;> rfl
  | cons p e ih =>
    intro n hlen
    cases n with
    | zero =>
      have hq : TauCeti.ArrowWalk.length (Walk.subdivide (TauCeti.ArrowWalk.cons p e)) ≤ 0 := hlen
      rw [Walk.subdivide_cons] at hq
      exact False.elim (Nat.not_succ_le_zero _ hq)
    | succ n =>
      change Walk.unsubdivideAux (n + 1) (Walk.subdivide (TauCeti.ArrowWalk.cons p e)) hlen =
        TauCeti.ArrowWalk.cons p e
      dsimp [Walk.subdivide, Walk.unsubdivideAux]
      rw [ih n]; rfl

/-- Canonical computable equivalence between directed walks `G.Walk s t` and directed walks in
`G.subdivide` from `Sum.inl s` to `Sum.inl t`. -/
def Walk.subdivideEquiv (G : DirectedMultigraph V E) (s t : V) :
    G.Walk s t ≃ TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t) where
  toFun := Walk.subdivide
  invFun q := Walk.unsubdivideAux (TauCeti.ArrowWalk.length q) q le_rfl
  left_inv p := by exact Walk.unsubdivideAux_subdivide p _ le_rfl
  right_inv q := by exact Walk.subdivide_unsubdivideAux _ q le_rfl

@[simp, grind =] theorem Walk.subdivideEquiv_apply (G : DirectedMultigraph V E) {s t : V}
    (p : G.Walk s t) : Walk.subdivideEquiv G s t p = Walk.subdivide p := rfl

private theorem Walk.map_subdivideArrowEquiv_arrows {G : DirectedMultigraph V E} {s t : V}
    (p : G.Walk s t) :
    (Walk.subdivide p).arrows.map G.subdivideArrowEquiv =
      (Walk.edgeList p).flatMap (fun e ↦ [(e, true), (e, false)]) := by
  induction p with
  | nil =>
    change (Walk.subdivide (TauCeti.ArrowWalk.nil s)).arrows.map G.subdivideArrowEquiv = _; simp
  | @cons u v p e ih =>
    change (Walk.subdivide (TauCeti.ArrowWalk.cons p e)).arrows.map G.subdivideArrowEquiv =
      (Walk.edgeList (TauCeti.ArrowWalk.cons p e)).flatMap _
    rw [Walk.subdivide_cons, Walk.edgeList_cons, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_append, ih, List.flatMap_append]
    simp [subdivideArrowEquiv]

/-- `Walk.subdivide p` is an Eulerian trail of `G.subdivide` if and only if `p` is an Eulerian
trail of `G`. -/
theorem Walk.subdivide_isEulerianTrail_iff {G : DirectedMultigraph V E} {s t : V}
    (p : G.Walk s t) :
    G.subdivide.IsEulerianTrail (Walk.subdivide p) ↔ G.IsEulerianTrail p := by
  rw [Digraph.isEulerianTrail_iff, isEulerianTrail_iff]
  have hnodup_eq : (Walk.subdivide p).arrows.Nodup ↔
      ((Walk.subdivide p).arrows.map G.subdivideArrowEquiv).Nodup :=
    (List.nodup_map_iff G.subdivideArrowEquiv.injective).symm
  have hall_eq : (∀ a, a ∈ (Walk.subdivide p).arrows) ↔
      ∀ x : E × Bool, x ∈ (Walk.subdivide p).arrows.map G.subdivideArrowEquiv :=
    ⟨fun h x ↦ List.mem_map.mpr
      ⟨G.subdivideArrowEquiv.symm x, h _, G.subdivideArrowEquiv.apply_symm_apply x⟩,
      fun h a ↦ (List.mem_map_of_injective G.subdivideArrowEquiv.injective).mp
        (h (G.subdivideArrowEquiv a))⟩
  rw [hnodup_eq, hall_eq, Walk.map_subdivideArrowEquiv_arrows p]
  have hmem : ∀ (l : List E) (e : E) (b : Bool),
      (e, b) ∈ l.flatMap (fun e' ↦ [(e', true), (e', false)]) ↔ e ∈ l := by
    intro l e b; cases b <;> simp
  have hnodup : ∀ l : List E,
      (l.flatMap (fun e' ↦ [(e', true), (e', false)])).Nodup ↔ l.Nodup := by
    intro l; induction l with
    | nil => simp
    | cons e es ih =>
      rw [List.flatMap_cons, List.nodup_append, List.nodup_cons (l := es), ih]
      refine ⟨fun ⟨_, hes, hdisj⟩ ↦ ⟨fun he ↦
        hdisj (e, true) (by simp) (e, true) ((hmem es e true).mpr he) rfl, hes⟩,
        fun ⟨he, hes⟩ ↦ ⟨by simp, hes, ?_⟩⟩
      rintro ⟨e', b⟩ h1 _ h2 rfl
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact he ((hmem es e' b).mp h2)
  rw [hnodup]
  exact and_congr_right fun _ ↦
    ⟨fun h e ↦ (hmem _ e true).mp (h (e, true)), fun h ⟨e, b⟩ ↦ (hmem _ e b).mpr (h e)⟩

/-- Canonical computable bijection between `G.EulerianTrail s t` and directed Eulerian trails of
`G.subdivide` from `Sum.inl s` to `Sum.inl t`. -/
def eulerianTrailEquivSubdivide (G : DirectedMultigraph V E) (s t : V) :
    G.EulerianTrail s t ≃
      {q : TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t) //
        G.subdivide.IsEulerianTrail q} :=
  (EulerianTrail.equivSubtype G s t).trans
    ((Walk.subdivideEquiv G s t).subtypeEquiv
      fun p ↦ by exact (Walk.subdivide_isEulerianTrail_iff p).symm)

end Subdivide

/-! ### Euler–Hierholzer Characterizations and Balanced Reachability -/

section Characterizations
variable {V E : Type*}

/-- Closed directed Eulerian trail characterization on a finite directed multigraph: a closed
Eulerian trail based at `v` exists if and only if `G` is balanced and every active vertex is
weakly reachable from `v` in `G.toGraph`. -/
theorem exists_closed_isEulerianTrail_iff [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    (∃ p : G.Walk v v, G.IsEulerianTrail p) ↔
      G.IsBalanced ∧ ∀ u : V, G.IsActive u → G.toGraph.Reachable v u := by
  let _ : Fintype V := Fintype.ofFinite V
  have heq : (∃ p : G.Walk v v, G.IsEulerianTrail p) ↔
      (∃ q : TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl v) (Sum.inl v),
        G.subdivide.IsEulerianTrail q) :=
    (Walk.subdivideEquiv G v v).exists_congr fun p ↦ (Walk.subdivide_isEulerianTrail_iff p).symm
  rw [heq, G.subdivide.exists_closed_isEulerianTrail_iff (Sum.inl v),
    G.subdivide_isBalanced_iff, G.subdivide_forall_isActive_reachable_iff]

/-- Bundled `Nonempty (G.EulerianTrail v v)` form of `exists_closed_isEulerianTrail_iff`. -/
theorem nonempty_eulerianTrail_self_iff [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    Nonempty (G.EulerianTrail v v) ↔
      G.IsBalanced ∧ ∀ u : V, G.IsActive u → G.toGraph.Reachable v u := by
  rw [(EulerianTrail.equivSubtype G v v).nonempty_congr, nonempty_subtype,
    G.exists_closed_isEulerianTrail_iff v]

/-- On a balanced finite directed multigraph, directed reachability (`Nonempty (G.Walk u v)`)
coincides with weak undirected reachability `G.toGraph.Reachable u v`. -/
theorem IsBalanced.reaches_iff_toGraph_reachable [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsBalanced) {u v : V} :
    Nonempty (G.Walk u v) ↔ G.toGraph.Reachable u v := by
  let _ : Fintype V := Fintype.ofFinite V
  have hsub : G.subdivide.IsBalanced := (G.subdivide_isBalanced_iff).mpr hG
  rw [(Walk.subdivideEquiv G u v).nonempty_congr, Digraph.nonempty_arrowWalk_iff_reflTransGen,
    hsub.reflTransGen_iff_reachable, G.subdivide_reachable_inl_iff]

/-- `G.ReachesIn Finset.univ` version of `IsBalanced.reaches_iff_toGraph_reachable`. -/
theorem IsBalanced.reachesIn_univ_iff_toGraph_reachable [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsBalanced) {u v : V} :
    G.ReachesIn Finset.univ u v ↔ G.toGraph.Reachable u v := by
  rw [G.reachesIn_univ_iff_nonempty_walk, hG.reaches_iff_toGraph_reachable]

/-- Directed reachability on a balanced finite directed multigraph is an equivalence relation. -/
theorem IsBalanced.equivalence_nonempty_walk [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hG : G.IsBalanced) :
    Equivalence (fun u v : V ↦ Nonempty (G.Walk u v)) :=
  ⟨fun u ↦ ⟨TauCeti.ArrowWalk.nil u⟩,
    fun huv ↦ hG.reaches_iff_toGraph_reachable.mpr (hG.reaches_iff_toGraph_reachable.mp huv).symm,
    fun ⟨p⟩ ⟨q⟩ ↦ ⟨TauCeti.ArrowWalk.comp p q⟩⟩

/-- Open directed Eulerian trail characterization for distinct vertices `s ≠ t` on a finite
directed multigraph. -/
theorem exists_open_isEulerianTrail_iff [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    (∃ p : G.Walk s t, G.IsEulerianTrail p) ↔
      G.outdeg s = G.indeg s + 1 ∧ G.indeg t = G.outdeg t + 1 ∧
        (∀ v : V, v ≠ s → v ≠ t → G.indeg v = G.outdeg v) ∧
        ∀ u : V, G.IsActive u → G.toGraph.Reachable s u := by
  let _ : Fintype V := Fintype.ofFinite V
  have heq : (∃ p : G.Walk s t, G.IsEulerianTrail p) ↔
      (∃ q : TauCeti.ArrowWalk G.subdivide.AdjHom (Sum.inl s) (Sum.inl t),
        G.subdivide.IsEulerianTrail q) :=
    (Walk.subdivideEquiv G s t).exists_congr fun p ↦ (Walk.subdivide_isEulerianTrail_iff p).symm
  rw [heq, G.subdivide.exists_open_isEulerianTrail_iff (Sum.inl_injective.ne hst),
    G.subdivide_outDegree_inl, G.subdivide_inDegree_inl, G.subdivide_inDegree_inl,
    G.subdivide_outDegree_inl, G.subdivide_forall_isActive_reachable_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine ⟨fun h v hvs hvt ↦ by
    simpa using h (Sum.inl v) (Sum.inl_injective.ne hvs) (Sum.inl_injective.ne hvt), ?_⟩
  rintro h (v | e) hzs hzt
  · simpa using h v (fun hv ↦ hzs (congrArg Sum.inl hv)) (fun hv ↦ hzt (congrArg Sum.inl hv))
  · simp

/-- Bundled `Nonempty (G.EulerianTrail s t)` form of `exists_open_isEulerianTrail_iff`. -/
theorem nonempty_eulerianTrail_iff_of_ne [Finite V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) {s t : V} (hst : s ≠ t) :
    Nonempty (G.EulerianTrail s t) ↔
      G.outdeg s = G.indeg s + 1 ∧ G.indeg t = G.outdeg t + 1 ∧
        (∀ v : V, v ≠ s → v ≠ t → G.indeg v = G.outdeg v) ∧
        ∀ u : V, G.IsActive u → G.toGraph.Reachable s u := by
  rw [(EulerianTrail.equivSubtype G s t).nonempty_congr, nonempty_subtype,
    G.exists_open_isEulerianTrail_iff hst]

end Characterizations

/-! ### Edge-Rooted Circuits, Cyclic Rotation Equivalence, and Unrooted Eulerian Circuits -/

section Circuits
variable {V E : Type*}

/-- Closed directed Eulerian trail rooted at a prescribed initial edge `e₀ : E`. -/
@[ext]
structure EdgeRootedEulerianCircuit (G : DirectedMultigraph V E) (e₀ : E) where
  /-- Underlying closed Eulerian trail based at `G.src e₀`. -/
  toEulerianTrail : G.EulerianTrail (G.src e₀) (G.src e₀)
  /-- The initial edge of `toEulerianTrail` is `e₀`. -/
  head?_edgeList : (Walk.edgeList toEulerianTrail.walk).head? = some e₀

/-- Two `e₀`-rooted Eulerian circuits with equal edge lists are equal. -/
theorem EdgeRootedEulerianCircuit.edgeList_injective {G : DirectedMultigraph V E} {e₀ : E} :
    Function.Injective
      (fun C : G.EdgeRootedEulerianCircuit e₀ ↦ Walk.edgeList C.toEulerianTrail.walk) :=
  fun _ _ h ↦ EdgeRootedEulerianCircuit.ext (EulerianTrail.edgeList_injective h)

/-- Construct an `e₀`-rooted Eulerian circuit from a closed Eulerian edge list starting with
`e₀`. -/
def EdgeRootedEulerianCircuit.ofEdgeList {G : DirectedMultigraph V E} {e₀ : E} (l : List E)
    (hw : G.IsWalkEdgeList (G.src e₀) (G.src e₀) l) (hn : l.Nodup) (hm : ∀ e : E, e ∈ l)
    (hhd : l.head? = some e₀) : G.EdgeRootedEulerianCircuit e₀ where
  toEulerianTrail := EulerianTrail.ofEdgeList l hw hn hm
  head?_edgeList := by simpa using hhd

@[simp, grind =] theorem EdgeRootedEulerianCircuit.edgeList_ofEdgeList
    {G : DirectedMultigraph V E} {e₀ : E} (l : List E)
    (hw : G.IsWalkEdgeList (G.src e₀) (G.src e₀) l) (hn : l.Nodup)
    (hm : ∀ e : E, e ∈ l) (hhd : l.head? = some e₀) :
    Walk.edgeList (EdgeRootedEulerianCircuit.ofEdgeList l hw hn hm hhd).toEulerianTrail.walk =
      l :=
  EulerianTrail.edgeList_ofEdgeList l hw hn hm

/-- Equivalence between `G.EdgeRootedEulerianCircuit e₀` and closed Eulerian trails at `G.src e₀`
with initial edge `e₀`. -/
def edgeRootedEulerianCircuitEquivSubtype (G : DirectedMultigraph V E) (e₀ : E) :
    G.EdgeRootedEulerianCircuit e₀ ≃
      {c : G.EulerianTrail (G.src e₀) (G.src e₀) //
        (Walk.edgeList c.walk).head? = some e₀} where
  toFun C := ⟨C.toEulerianTrail, C.head?_edgeList⟩
  invFun c := ⟨c.1, c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `G.EdgeRootedEulerianCircuit e₀` and duplicate-free closed walk edge lists
covering `E` with head `e₀`. -/
def edgeRootedEulerianCircuitEquivEdgeList (G : DirectedMultigraph V E) (e₀ : E) :
    G.EdgeRootedEulerianCircuit e₀ ≃
      {l : List E // G.IsWalkEdgeList (G.src e₀) (G.src e₀) l ∧
        l.Nodup ∧ (∀ e : E, e ∈ l) ∧ l.head? = some e₀} where
  toFun C := ⟨Walk.edgeList C.toEulerianTrail.walk, Walk.isWalkEdgeList C.toEulerianTrail.walk,
    C.toEulerianTrail.isEulerian.1, C.toEulerianTrail.isEulerian.2, C.head?_edgeList⟩
  invFun l := EdgeRootedEulerianCircuit.ofEdgeList l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2
  left_inv C := by
    exact EdgeRootedEulerianCircuit.edgeList_injective
      (Walk.edgeList_ofEdgeList _ (Walk.isWalkEdgeList C.toEulerianTrail.walk))
  right_inv l := by exact Subtype.ext (Walk.edgeList_ofEdgeList l.1 l.2.1)

/-- Finite type instance for `e₀`-rooted directed Eulerian circuits
`G.EdgeRootedEulerianCircuit e₀`. -/
instance instFintypeEdgeRootedEulerianCircuit [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) (e₀ : E) : Fintype (G.EdgeRootedEulerianCircuit e₀) :=
  Fintype.ofEquiv _ (G.edgeRootedEulerianCircuitEquivSubtype e₀).symm

/-- Closed directed Eulerian trail with bundled base vertex. -/
abbrev ClosedEulerianTrail (G : DirectedMultigraph V E) : Type _ :=
  Σ v : V, G.EulerianTrail v v

private theorem isWalkEdgeList_rotate_one {G : DirectedMultigraph V E} {v : V} {e : E}
    {es : List E} (hw : G.IsWalkEdgeList v v (e :: es)) :
    let hne : es ++ [e] ≠ [] := by simp
    G.IsWalkEdgeList (G.src ((es ++ [e]).head hne)) (G.src ((es ++ [e]).head hne)) (es ++ [e]) := by
  intro hne
  rcases hw with ⟨hsrc, hchain, hlast⟩
  cases es with
  | nil => exact ⟨rfl, List.isChain_singleton e, hlast.trans hsrc.symm⟩
  | cons e₁ es' =>
    have hcc := List.isChain_cons_cons.mp hchain
    have hlast' : (e :: e₁ :: es').getLast (List.cons_ne_nil e _) =
        (e₁ :: es').getLast (List.cons_ne_nil e₁ es') := List.getLast_cons_cons
    refine ⟨rfl, ?_, ?_⟩
    · change ((e₁ :: es') ++ [e]).IsChain (fun a b ↦ G.tgt a = G.src b)
      rw [List.isChain_append]
      refine ⟨hcc.2, List.isChain_singleton e, fun x hx y hy ↦ ?_⟩
      rw [Option.mem_def, List.getLast?_eq_some_getLast (List.cons_ne_nil e₁ es'),
        Option.some_inj] at hx
      rw [Option.mem_def, List.head?_cons, Option.some_inj] at hy
      rw [← hx, ← hy, ← hlast', hlast, hsrc]
    · change G.tgt (((e₁ :: es') ++ [e]).getLast hne) = G.src e₁
      rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil e []), List.getLast_singleton]
      exact hcc.1

private theorem isWalkEdgeList_rotate {G : DirectedMultigraph V E} :
    ∀ (k : ℕ) {v : V} {l : List E} (hne : l ≠ []),
      G.IsWalkEdgeList v v l →
        G.IsWalkEdgeList
          (G.src ((l.rotate k).head (by simp [hne])))
          (G.src ((l.rotate k).head (by simp [hne]))) (l.rotate k)
  | 0, _, e :: _, _, hw => by simpa [hw.1] using hw
  | k + 1, _, e :: es, _, hw => by
    have hne1 : es ++ [e] ≠ [] := by simp
    simpa [List.rotate_cons_succ] using isWalkEdgeList_rotate k hne1 (isWalkEdgeList_rotate_one hw)

/-- Rotate a closed Eulerian trail by `k` steps along its edge list. -/
def ClosedEulerianTrail.rotate {G : DirectedMultigraph V E} (c : G.ClosedEulerianTrail)
    (k : ℕ) : G.ClosedEulerianTrail :=
  match hl : Walk.edgeList c.2.walk with
  | [] => c
  | e :: es =>
    let l' := (e :: es).rotate k
    have hne : e :: es ≠ [] := List.cons_ne_nil e es
    have hne' : l' ≠ [] := by simp [l']
    ⟨G.src (l'.head hne'), EulerianTrail.ofEdgeList l'
      (by exact isWalkEdgeList_rotate k hne (hl ▸ Walk.isWalkEdgeList c.2.walk))
      (by exact List.nodup_rotate.mpr (hl ▸ c.2.isEulerian.1))
      (fun a ↦ by exact List.mem_rotate.mpr (hl ▸ c.2.isEulerian.2 a))⟩

@[simp, grind =] theorem ClosedEulerianTrail.edgeList_rotate {G : DirectedMultigraph V E}
    (c : G.ClosedEulerianTrail) (k : ℕ) :
    Walk.edgeList (ClosedEulerianTrail.rotate c k).2.walk =
      (Walk.edgeList c.2.walk).rotate k := by
  dsimp [ClosedEulerianTrail.rotate]
  split
  · next hl => simp [hl]
  · next _ _ hl => simp [hl]

/-- Two nonempty closed Eulerian trails with identical edge lists are equal (including their base
vertices). -/
theorem ClosedEulerianTrail.eq_of_edgeList_eq {G : DirectedMultigraph V E}
    {c₁ c₂ : G.ClosedEulerianTrail} (hne : Walk.edgeList c₁.2.walk ≠ [])
    (h : Walk.edgeList c₁.2.walk = Walk.edgeList c₂.2.walk) : c₁ = c₂ := by
  rcases c₁ with ⟨v₁, t₁⟩
  rcases c₂ with ⟨v₂, t₂⟩
  have hv₁ : G.src ((Walk.edgeList t₁.walk).head hne) = v₁ := Walk.src_head_edgeList t₁.walk hne
  have hv₂ : G.src ((Walk.edgeList t₂.walk).head (h ▸ hne)) = v₂ :=
    Walk.src_head_edgeList t₂.walk (h ▸ hne)
  have hhd : (Walk.edgeList t₁.walk).head hne = (Walk.edgeList t₂.walk).head (h ▸ hne) := by
    apply Option.some_inj.mp
    rw [← List.head?_eq_some_head, ← List.head?_eq_some_head, h]
  have hv : v₁ = v₂ := hv₁.symm.trans (congrArg G.src hhd |>.trans hv₂)
  subst hv
  exact congrArg (Sigma.mk v₁) (EulerianTrail.edgeList_injective h)

/-- Cyclic rotation setoid on `G.ClosedEulerianTrail`, identifying closed Eulerian trails whose
edge lists are cyclic rotations of each other (`List.IsRotated`). -/
def closedEulerianTrailSetoid (G : DirectedMultigraph V E) : Setoid G.ClosedEulerianTrail :=
  Setoid.comap (fun c ↦ Walk.edgeList c.2.walk) (List.IsRotated.setoid E)

/-- Characterization of `G.closedEulerianTrailSetoid` via `List.IsRotated`. -/
theorem closedEulerianTrailSetoid_rel_iff (G : DirectedMultigraph V E)
    (c₁ c₂ : G.ClosedEulerianTrail) :
    G.closedEulerianTrailSetoid c₁ c₂ ↔
      Walk.edgeList c₁.2.walk ~r Walk.edgeList c₂.2.walk := Iff.rfl

/-- Computable decidability of cyclic rotation equivalence on `G.ClosedEulerianTrail`. -/
instance instDecidableRelClosedEulerianTrailSetoid [DecidableEq E]
    (G : DirectedMultigraph V E) : DecidableRel G.closedEulerianTrailSetoid.r :=
  fun c₁ c₂ ↦ List.isRotatedDecidable (Walk.edgeList c₁.2.walk) (Walk.edgeList c₂.2.walk)

/-- An unrooted directed Eulerian circuit of `G`, defined as an equivalence class of closed
directed Eulerian trails modulo cyclic rotation of edge sequences. -/
def EulerianCircuit (G : DirectedMultigraph V E) : Type _ :=
  Quotient G.closedEulerianTrailSetoid

/-- Finite type instance for unrooted directed Eulerian circuits `G.EulerianCircuit`. -/
instance instFintypeEulerianCircuit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : DirectedMultigraph V E) : Fintype G.EulerianCircuit :=
  Quotient.fintype G.closedEulerianTrailSetoid

private theorem eq_of_isRotated_of_nodup_of_head?_eq {l₁ l₂ : List E} {e₀ : E}
    (hrot : l₁ ~r l₂) (hn : l₁.Nodup) (h₁ : l₁.head? = some e₀) (h₂ : l₂.head? = some e₀) :
    l₁ = l₂ := by
  obtain ⟨k, hkle, rfl⟩ := List.isRotated_iff_mod.mp hrot
  rcases lt_or_eq_of_le hkle with hklt | rfl
  · have hpos : 0 < l₁.length := Nat.zero_le k |>.trans_lt hklt
    rw [List.head?_rotate hklt, List.getElem?_eq_getElem hklt] at h₂
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h₁
    have heq : l₁[k] = l₁[0] := (Option.some_inj.mp h₂).trans (Option.some_inj.mp h₁).symm
    have hk0 : k = 0 := hn.getElem_inj_iff.mp heq
    simp [hk0]
  · simp

/-- Rotate any closed Eulerian trail `c` so that `e₀` becomes its initial edge. -/
noncomputable def EdgeRootedEulerianCircuit.ofClosedTrail (G : DirectedMultigraph V E) (e₀ : E)
    (c : G.ClosedEulerianTrail) : G.EdgeRootedEulerianCircuit e₀ :=
  let _ := Classical.decEq E
  let l := Walk.edgeList c.2.walk
  let k := l.idxOf e₀
  let c' := ClosedEulerianTrail.rotate c k
  have hklt : k < l.length := by exact List.idxOf_lt_length_iff.mpr (c.2.isEulerian.2 e₀)
  have hhd : (Walk.edgeList c'.2.walk).head? = some e₀ := by
    rw [ClosedEulerianTrail.edgeList_rotate, List.head?_rotate hklt,
      List.getElem?_eq_getElem hklt, List.getElem_idxOf hklt]
  have hc1 : c'.1 = G.src e₀ := by
    have hne' : Walk.edgeList c'.2.walk ≠ [] := by intro hnil; simp [hnil] at hhd
    have hhead_eq : (Walk.edgeList c'.2.walk).head hne' = e₀ :=
      Option.some_inj.mp ((List.head?_eq_some_head hne').symm.trans hhd)
    rw [← Walk.src_head_edgeList c'.2.walk hne', hhead_eq]
  { toEulerianTrail := c'.2.castEndpoints hc1 hc1
    head?_edgeList := by simpa using hhd }

private theorem edgeList_ofClosedTrail (G : DirectedMultigraph V E) (e₀ : E)
    (c : G.ClosedEulerianTrail) :
    let _ := Classical.decEq E
    Walk.edgeList (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c).toEulerianTrail.walk =
      (Walk.edgeList c.2.walk).rotate ((Walk.edgeList c.2.walk).idxOf e₀) := by
  dsimp [EdgeRootedEulerianCircuit.ofClosedTrail]
  rw [EulerianTrail.edgeList_castEndpoints, ClosedEulerianTrail.edgeList_rotate]

/-- Canonical bijection between unrooted Eulerian circuits `G.EulerianCircuit` and `e₀`-rooted
Eulerian circuits `G.EdgeRootedEulerianCircuit e₀` for any edge `e₀ : E`. -/
noncomputable def eulerianCircuitEquivEdgeRooted (G : DirectedMultigraph V E) (e₀ : E) :
    G.EulerianCircuit ≃ G.EdgeRootedEulerianCircuit e₀ where
  toFun := Quotient.lift (EdgeRootedEulerianCircuit.ofClosedTrail G e₀) fun c₁ c₂ hrel ↦ by
    let _ := Classical.decEq E
    apply EdgeRootedEulerianCircuit.edgeList_injective
    have hl₁ : Walk.edgeList
        (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c₁).toEulerianTrail.walk ~r
        Walk.edgeList c₁.2.walk := by
      rw [edgeList_ofClosedTrail]; exact List.IsRotated.forall _ _
    have hl₂ : Walk.edgeList
        (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c₂).toEulerianTrail.walk ~r
        Walk.edgeList c₂.2.walk := by
      rw [edgeList_ofClosedTrail]; exact List.IsRotated.forall _ _
    exact eq_of_isRotated_of_nodup_of_head?_eq (hl₁.trans (hrel.trans hl₂.symm))
      (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c₁).toEulerianTrail.isEulerian.1
      (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c₁).head?_edgeList
      (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c₂).head?_edgeList
  invFun C := Quotient.mk G.closedEulerianTrailSetoid ⟨G.src e₀, C.toEulerianTrail⟩
  left_inv := Quotient.ind fun c ↦ by
    let _ := Classical.decEq E
    apply Quotient.sound
    change Walk.edgeList (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c).toEulerianTrail.walk ~r
      Walk.edgeList c.2.walk
    rw [edgeList_ofClosedTrail]; exact List.IsRotated.forall _ _
  right_inv C := by
    let _ := Classical.decEq E
    apply EdgeRootedEulerianCircuit.edgeList_injective
    have hrot : Walk.edgeList
        (EdgeRootedEulerianCircuit.ofClosedTrail G e₀
          ⟨G.src e₀, C.toEulerianTrail⟩).toEulerianTrail.walk ~r
        Walk.edgeList C.toEulerianTrail.walk := by
      rw [edgeList_ofClosedTrail]; exact List.IsRotated.forall _ _
    exact eq_of_isRotated_of_nodup_of_head?_eq hrot
      (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ _).toEulerianTrail.isEulerian.1
      (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ _).head?_edgeList C.head?_edgeList

/-- Every `e₀`-rooted Eulerian circuit space has the same cardinality as `G.EulerianCircuit`. -/
theorem card_eulerianCircuit_eq_card_edgeRooted [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] (G : DirectedMultigraph V E) (e₀ : E) :
    Fintype.card G.EulerianCircuit = Fintype.card (G.EdgeRootedEulerianCircuit e₀) :=
  Fintype.card_congr (G.eulerianCircuitEquivEdgeRooted e₀)

private theorem sigmaOutEdges_ext [Fintype E] [DecidableEq V] {G : DirectedMultigraph V E} {r : V}
    {p₁ p₂ : Σ e₀ : G.outEdges r, G.EdgeRootedEulerianCircuit e₀.1}
    (h : Walk.edgeList p₁.2.toEulerianTrail.walk = Walk.edgeList p₂.2.toEulerianTrail.walk) :
    p₁ = p₂ := by
  rcases p₁ with ⟨⟨e₁, he₁⟩, C₁⟩
  rcases p₂ with ⟨⟨e₂, _⟩, C₂⟩
  have he : e₁ = e₂ := by
    have hhd := congrArg List.head? h
    rw [C₁.head?_edgeList, C₂.head?_edgeList] at hhd
    exact Option.some_inj.mp hhd
  subst he
  exact congrArg (Sigma.mk (⟨e₁, he₁⟩ : G.outEdges r))
    (EdgeRootedEulerianCircuit.edgeList_injective h)

/-- Fiber decomposition of closed Eulerian trails based at `r` by their initial outgoing edge
`e₀ ∈ G.outEdges r` when `E` is nonempty. -/
def eulerianTrailEquivSigmaOutEdges [Fintype E] [DecidableEq V] [Nonempty E]
    (G : DirectedMultigraph V E) (r : V) :
    G.EulerianTrail r r ≃ Σ e₀ : G.outEdges r, G.EdgeRootedEulerianCircuit e₀.1 where
  toFun c :=
    have hne : Walk.edgeList c.walk ≠ [] :=
      List.ne_nil_of_mem (c.isEulerian.2 (Classical.arbitrary E))
    let e₀ := (Walk.edgeList c.walk).head hne
    have hsrc : G.src e₀ = r := Walk.src_head_edgeList c.walk hne
    Sigma.mk (⟨e₀, (G.mem_outEdges r e₀).mpr hsrc⟩ : G.outEdges r)
      { toEulerianTrail := c.castEndpoints hsrc.symm hsrc.symm
        head?_edgeList := by
          rw [EulerianTrail.edgeList_castEndpoints]
          exact List.head?_eq_some_head hne }
  invFun p :=
    have hsrc : G.src p.1.1 = r := (G.mem_outEdges r p.1.1).mp p.1.2
    p.2.toEulerianTrail.castEndpoints hsrc hsrc
  left_inv c := by apply EulerianTrail.edgeList_injective; simp
  right_inv p := by apply sigmaOutEdges_ext; simp

/-- For any vertex `r` of a finite directed multigraph with nonempty edge set, the number of
closed Eulerian trails based at `r` equals `G.outdeg r * Fintype.card G.EulerianCircuit`. -/
theorem card_eulerianTrail_eq_outdeg_mul [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] (G : DirectedMultigraph V E) (r : V) :
    Fintype.card (G.EulerianTrail r r) = G.outdeg r * Fintype.card G.EulerianCircuit := by
  rw [Fintype.card_congr (G.eulerianTrailEquivSigmaOutEdges r), Fintype.card_sigma]
  simp_rw [← G.card_eulerianCircuit_eq_card_edgeRooted]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, G.outdeg_def]

/-- Total count of vertex-rooted closed Eulerian trails across all base vertices equals
`Fintype.card E * Fintype.card G.EulerianCircuit` when `E` is nonempty. -/
theorem sum_card_eulerianTrail_eq_card_mul [Fintype V] [Fintype E] [DecidableEq V]
    [DecidableEq E] [Nonempty E] (G : DirectedMultigraph V E) :
    ∑ r : V, Fintype.card (G.EulerianTrail r r) =
      Fintype.card E * Fintype.card G.EulerianCircuit := by
  simp_rw [G.card_eulerianTrail_eq_outdeg_mul, ← Finset.sum_mul, G.sum_outdeg_eq_card]

/-- Free cyclic orbit decomposition: for any edge `e₀ : E` on a finite edge type, rotating
`e₀`-rooted Eulerian circuits by `k : Fin (Fintype.card E)` steps gives a bijection onto
`G.ClosedEulerianTrail`. -/
noncomputable def closedEulerianTrailEquivEdgeRootedProdFin [Fintype E]
    (G : DirectedMultigraph V E) (e₀ : E) :
    G.ClosedEulerianTrail ≃ G.EdgeRootedEulerianCircuit e₀ × Fin (Fintype.card E) where
  toFun c :=
    let j := @List.idxOf E (@instBEqOfDecidableEq E (Classical.decEq E)) e₀ (Walk.edgeList c.2.walk)
    (EdgeRootedEulerianCircuit.ofClosedTrail G e₀ c,
      ⟨(Fintype.card E - j) % Fintype.card E, Nat.mod_lt _ (Fintype.card_pos_iff.mpr ⟨e₀⟩)⟩)
  invFun := fun ⟨C, k⟩ ↦ ClosedEulerianTrail.rotate ⟨G.src e₀, C.toEulerianTrail⟩ k.1
  left_inv c := by
    let _ := Classical.decEq E
    dsimp only
    have hlen := c.2.isEulerian.length_edgeList_eq_card
    have hne : Walk.edgeList c.2.walk ≠ [] := List.ne_nil_of_mem (c.2.isEulerian.2 e₀)
    have hj : (Walk.edgeList c.2.walk).idxOf e₀ < Fintype.card E :=
      hlen ▸ List.idxOf_lt_length_iff.mpr (c.2.isEulerian.2 e₀)
    apply (ClosedEulerianTrail.eq_of_edgeList_eq hne ?_).symm
    rw [ClosedEulerianTrail.edgeList_rotate, edgeList_ofClosedTrail, ← hlen,
      ← List.length_rotate (Walk.edgeList c.2.walk) ((Walk.edgeList c.2.walk).idxOf e₀),
      List.rotate_mod, List.length_rotate, List.rotate_rotate,
      Nat.add_sub_of_le (hlen ▸ hj.le), List.rotate_length]
  right_inv := fun ⟨C, k⟩ ↦ by
    let _ := Classical.decEq E
    have hm_pos : 0 < Fintype.card E := Fintype.card_pos_iff.mpr ⟨e₀⟩
    have hlen : (Walk.edgeList C.toEulerianTrail.walk).length = Fintype.card E :=
      C.toEulerianTrail.isEulerian.length_edgeList_eq_card
    have hpos : 0 < (Walk.edgeList C.toEulerianTrail.walk).length := hlen.symm ▸ hm_pos
    have hl0 : (Walk.edgeList C.toEulerianTrail.walk)[0]'hpos = e₀ := by
      have h := C.head?_edgeList
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at h
      exact Option.some_inj.mp h
    have hidx : ((Walk.edgeList C.toEulerianTrail.walk).rotate k.1).idxOf e₀ =
        (Fintype.card E - k.1) % Fintype.card E := by
      have hlt : (Fintype.card E - k.1) % Fintype.card E <
          ((Walk.edgeList C.toEulerianTrail.walk).rotate k.1).length := by
        rw [List.length_rotate, hlen]; exact Nat.mod_lt _ hm_pos
      have hget : ((Walk.edgeList C.toEulerianTrail.walk).rotate k.1)[
          (Fintype.card E - k.1) % Fintype.card E]'hlt = e₀ := by
        rw [List.getElem_rotate]
        have hmod : ((Fintype.card E - k.1) % Fintype.card E + k.1) %
            (Walk.edgeList C.toEulerianTrail.walk).length = 0 := by
          rw [hlen, Nat.mod_add_mod, Nat.sub_add_cancel k.2.le, Nat.mod_self]
        simp only [hmod, hl0]
      have hidx' := (List.nodup_rotate.mpr C.toEulerianTrail.isEulerian.1).idxOf_getElem
        ((Fintype.card E - k.1) % Fintype.card E) hlt
      rwa [hget] at hidx'
    have hk_rec : (Fintype.card E - (Fintype.card E - k.1) % Fintype.card E) % Fintype.card E =
        k.1 := by
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm_pos hkpos), Nat.sub_sub_self k.2.le,
          Nat.mod_eq_of_lt k.2]
    refine Prod.ext ?_ (Fin.ext ?_)
    · apply EdgeRootedEulerianCircuit.edgeList_injective
      dsimp only
      rw [edgeList_ofClosedTrail, ClosedEulerianTrail.edgeList_rotate, hidx, List.rotate_rotate]
      rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
      · simp [hk0]
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm_pos hkpos), Nat.add_sub_of_le k.2.le, ← hlen,
          List.rotate_length]
    · dsimp only
      rw [ClosedEulerianTrail.edgeList_rotate, hidx, hk_rec]

/-- Free cyclic orbit decomposition identifying `G.ClosedEulerianTrail` with
`G.EulerianCircuit × Fin (Fintype.card E)` for any nonempty finite edge type. -/
noncomputable def closedEulerianTrailEquivCircuitProdFin [Fintype E]
    (G : DirectedMultigraph V E) (e₀ : E) :
    G.ClosedEulerianTrail ≃ G.EulerianCircuit × Fin (Fintype.card E) :=
  (G.closedEulerianTrailEquivEdgeRootedProdFin e₀).trans
    ((G.eulerianCircuitEquivEdgeRooted e₀).symm.prodCongr (Equiv.refl _))

end Circuits

/-! ### Concrete Witnesses on `Fin 2` -/

section Witnesses

private def parallelLoopMultigraph : DirectedMultigraph (Fin 2) (Fin 5) where
  src := ![0, 0, 1, 1, 0]
  tgt := ![1, 1, 0, 0, 0]

/-- Positive witness verifying balance, unrooted circuit count `4`, and vertex-rooted closed trail
counts `12` at `0` and `8` at `1` on a two-vertex multigraph with parallel arcs and a self-loop. -/
theorem witness_parallel_loop_eulerian :
    ∃ G : DirectedMultigraph (Fin 2) (Fin 5),
      G.IsBalanced ∧ ¬ G.IsLoopless ∧
        Fintype.card G.EulerianCircuit = 4 ∧
        Fintype.card (G.EulerianTrail 0 0) = 12 ∧
        Fintype.card (G.EulerianTrail 1 1) = 8 := by
  have h0 : Fintype.card (parallelLoopMultigraph.EulerianTrail 0 0) = 12 := by decide
  have hd : parallelLoopMultigraph.outdeg 0 = 3 := by decide
  have hmul := parallelLoopMultigraph.card_eulerianTrail_eq_outdeg_mul 0
  rw [h0, hd] at hmul
  exact ⟨parallelLoopMultigraph, by decide, fun h ↦ h 4 rfl, by omega, h0, by decide⟩

private def openTrailMultigraph : DirectedMultigraph (Fin 2) (Fin 4) where
  src := ![0, 0, 1, 0]
  tgt := ![1, 1, 0, 0]

/-- Sharpness witness verifying that deleting one return arc leaves `4` open Eulerian trails from
`0` to `1` and zero closed Eulerian trails at every vertex. -/
theorem witness_open_trail_not_closed :
    ∃ G : DirectedMultigraph (Fin 2) (Fin 4),
      ¬ G.IsBalanced ∧
        Fintype.card (G.EulerianTrail 0 1) = 4 ∧
        IsEmpty (G.EulerianTrail 0 0) ∧
        IsEmpty (G.EulerianTrail 1 1) := by
  refine ⟨openTrailMultigraph, by decide, by decide, ?_, ?_⟩ <;>
  · rw [← Fintype.card_eq_zero_iff]; decide

end Witnesses

end DirectedMultigraph
