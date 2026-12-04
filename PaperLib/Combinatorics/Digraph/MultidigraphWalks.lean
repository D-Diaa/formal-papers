/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Digraph.DirectedMultigraphBridge
public import PaperLib.Combinatorics.Quiver.Eulerian
public import PaperLib.Combinatorics.Graph.Eulerian
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Directed Multigraph Walks, Adjacency Matrix Powers, Strong Components, and Eulerian Trails

This module develops walk-shortening and cycle-extraction results, adjacency-matrix walk-counting
formulas, strong and sink component theory, and the directed Euler--Hierholzer circuit and open
trail characterizations for directed multigraphs (`DirectedMultigraph V E`):

1. **Walk shortening and cycle containment**:
   `DirectedMultigraph.exists_arrowWalk_lt_length_of_not_isPath`,
   `DirectedMultigraph.exists_isPath_arrowWalk_le_length`, and
   `DirectedMultigraph.exists_isCycle_of_not_isPath_arrowWalk`.
2. **Adjacency matrix and walk counting**: `DirectedMultigraph.adjMatrix`,
   `DirectedMultigraph.adjMatrix_def`, `DirectedMultigraph.adjMatrix_apply`, and
   `DirectedMultigraph.adjMatrix_pow_apply_eq_card_arrowWalk`.
3. **Strong connectivity and sink components**: `DirectedMultigraph.StrongRel`,
   `DirectedMultigraph.strongRel_def`, `DirectedMultigraph.strongRel_equivalence`,
   `DirectedMultigraph.strongRel_iff_exists_isPath`,
   `DirectedMultigraph.isStronglyConnected_induce_strongComponent`,
   `DirectedMultigraph.IsSinkComponent`, `DirectedMultigraph.isSinkComponent_def`, and
   `DirectedMultigraph.exists_isSinkComponent`.
4. **Directed Euler--Hierholzer theorems and bidirectionalization**:
   `DirectedMultigraph.IsEulerianArrowTrail`, `DirectedMultigraph.isEulerianArrowTrail_def`,
   `DirectedMultigraph.HasEulerianCircuit`, `DirectedMultigraph.hasEulerianCircuit_def`,
   `DirectedMultigraph.hasEulerianCircuit_iff_of_isWeaklyConnected`,
   `DirectedMultigraph.exists_isEulerianArrowTrail_iff_of_isWeaklyConnected`,
   `DirectedMultigraph.isBalanced_bidir`, and `DirectedMultigraph.hasEulerianCircuit_bidir`.
-/

public section

open Finset Function
open scoped Graph

namespace DirectedMultigraph

/-! ### Walk Shortening and Cycle Containment -/

section

variable {V E : Type*}

private theorem exists_quiverWalk_lt_length_of_not_isPath (Q : V → V → Type*) {u v : V}
    (p : TauCeti.ArrowWalk Q u v) (hp : ¬ p.IsPath) :
    ∃ q : TauCeti.ArrowWalk Q u v,
      q.length < p.length ∧ q.vertices ⊆ p.vertices ∧ q.arrows ⊆ p.arrows := by
  let instQ : Quiver V := ⟨Q⟩
  induction p with
  | nil => exact absurd (TauCeti.ArrowWalk.isPath_nil u) hp
  | @cons w z p' e ih =>
    change TauCeti.ArrowWalk Q u w at p'
    change Q w z at e
    by_cases hp' : p'.IsPath
    · have hz : z ∈ p'.vertices := by
        by_contra hnot
        apply hp
        rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
        exact List.Nodup.concat hnot ((TauCeti.ArrowWalk.isPath_def p').mp hp')
      obtain ⟨q₁, q₂, hcomp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V instQ u w p' z hz
      change TauCeti.ArrowWalk Q u z at q₁
      change TauCeti.ArrowWalk Q z w at q₂
      change p' = q₁.comp q₂ at hcomp
      refine ⟨q₁, ?_, ?_, ?_⟩
      · have hlen : p'.length = q₁.length + q₂.length := by
          rw [hcomp]
          exact @Quiver.Path.length_comp V instQ u z q₁ w q₂
        change q₁.length < p'.length + 1
        omega
      · intro x hx
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        refine List.mem_append_left _ ?_
        rw [hcomp, TauCeti.ArrowWalk.vertices_comp]
        have hend : q₁.vertices.dropLast ++ [z] = q₁.vertices :=
          @Quiver.Path.dropLast_append_end_eq V instQ u z q₁
        rw [← hend, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | hxz
        · exact List.mem_append_left _ hx
        · subst hxz
          exact List.mem_append_right _ (@Quiver.Path.start_mem_vertices V instQ _ w q₂)
      · intro a ha
        rw [TauCeti.ArrowWalk.arrows_cons]
        refine List.mem_append_left _ ?_
        rw [hcomp, TauCeti.ArrowWalk.arrows_comp]
        exact List.mem_append_left _ ha
    · obtain ⟨q', hlen', hv', ha'⟩ := ih hp'
      refine ⟨q'.cons e, ?_, ?_, ?_⟩
      · change q'.length + 1 < p'.length + 1
        omega
      · rw [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_cons,
          List.concat_eq_append, List.concat_eq_append]
        exact List.append_subset.mpr
          ⟨List.subset_append_of_subset_left _ hv', List.subset_append_right _ _⟩
      · rw [TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_cons]
        exact List.append_subset.mpr
          ⟨List.subset_append_of_subset_left _ ha', List.subset_append_right _ _⟩

private theorem exists_quiverIsCycle_of_not_isPath (Q : V → V → Type*) {u v : V}
    (p : TauCeti.ArrowWalk Q u v) (hp : ¬ p.IsPath) :
    ∃ z ∈ p.vertices, ∃ c : TauCeti.ArrowWalk Q z z, c.IsCycle ∧ c.arrows ⊆ p.arrows := by
  let instQ : Quiver V := ⟨Q⟩
  induction p with
  | nil => exact absurd (TauCeti.ArrowWalk.isPath_nil u) hp
  | @cons w z p' e ih =>
    change TauCeti.ArrowWalk Q u w at p'
    change Q w z at e
    by_cases hp' : p'.IsPath
    · have hz : z ∈ p'.vertices := by
        by_contra hnot
        apply hp
        rw [TauCeti.ArrowWalk.isPath_def, TauCeti.ArrowWalk.vertices_cons]
        exact List.Nodup.concat hnot ((TauCeti.ArrowWalk.isPath_def p').mp hp')
      obtain ⟨q₁, q₂, hcomp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V instQ u w p' z hz
      change TauCeti.ArrowWalk Q u z at q₁
      change TauCeti.ArrowWalk Q z w at q₂
      change p' = q₁.comp q₂ at hcomp
      have hq₂ : q₂.IsPath := (hcomp ▸ hp').of_comp_right
      refine ⟨z, ?_, q₂.cons e, hq₂.isCycle_cons e, ?_⟩
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ hz
      · intro a ha
        rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
        rw [TauCeti.ArrowWalk.arrows_cons]
        rcases ha with ha | rfl
        · refine List.mem_append_left _ ?_
          rw [hcomp, TauCeti.ArrowWalk.arrows_comp]
          exact List.mem_append_right _ ha
        · exact List.mem_append_right _ (List.mem_singleton_self _)
    · obtain ⟨z, hz, c, hc, ha⟩ := ih hp'
      refine ⟨z, ?_, c, hc, ?_⟩
      · rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
        exact List.mem_append_left _ hz
      · rw [TauCeti.ArrowWalk.arrows_cons]
        exact List.subset_append_of_subset_left _ ha

/-- Any non-simple directed arrow walk strictly shortens to a walk with the same endpoints,
visiting a subset of vertices and traversing a subset of arrows. -/
theorem exists_arrowWalk_lt_length_of_not_isPath {G : DirectedMultigraph V E} {u v : V}
    {p : TauCeti.ArrowWalk G.Arrow u v} (hp : ¬ p.IsPath) :
    ∃ q : TauCeti.ArrowWalk G.Arrow u v,
      q.length < p.length ∧ q.vertices ⊆ p.vertices ∧ q.arrows ⊆ p.arrows :=
  exists_quiverWalk_lt_length_of_not_isPath G.Arrow p hp

/-- Every directed arrow walk contains a simple directed path between the same endpoints of at most
the same length, visiting a subset of vertices and traversing a subset of arrows. -/
theorem exists_isPath_arrowWalk_le_length {G : DirectedMultigraph V E} {u v : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) :
    ∃ q : TauCeti.ArrowWalk G.Arrow u v,
      q.IsPath ∧ q.length ≤ p.length ∧ q.vertices ⊆ p.vertices ∧ q.arrows ⊆ p.arrows := by
  suffices h : ∀ (n : ℕ) (p : TauCeti.ArrowWalk G.Arrow u v), p.length = n →
      ∃ q : TauCeti.ArrowWalk G.Arrow u v,
        q.IsPath ∧ q.length ≤ n ∧ q.vertices ⊆ p.vertices ∧ q.arrows ⊆ p.arrows from
    h p.length p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hn
    by_cases hp : p.IsPath
    · exact ⟨p, hp, hn.le, List.Subset.refl _, List.Subset.refl _⟩
    · obtain ⟨q₁, hlt, hv₁, ha₁⟩ := exists_arrowWalk_lt_length_of_not_isPath hp
      have hlt' : q₁.length < n := hn ▸ hlt
      obtain ⟨q, hq, hle, hv₂, ha₂⟩ := ih q₁.length hlt' q₁ rfl
      exact ⟨q, hq, hle.trans hlt'.le, List.Subset.trans hv₂ hv₁, List.Subset.trans ha₂ ha₁⟩

/-- Any non-simple directed arrow walk contains a directed cycle based at some vertex of the walk
and traversing only arrows of the walk. -/
theorem exists_isCycle_of_not_isPath_arrowWalk {G : DirectedMultigraph V E} {u v : V}
    {p : TauCeti.ArrowWalk G.Arrow u v} (hp : ¬ p.IsPath) :
    ∃ z ∈ p.vertices, ∃ c : TauCeti.ArrowWalk G.Arrow z z, c.IsCycle ∧ c.arrows ⊆ p.arrows :=
  exists_quiverIsCycle_of_not_isPath G.Arrow p hp

end

/-! ### Adjacency Matrix and Walk Counting -/

section

variable {V E : Type*}

private def arrowWalkZeroEquiv (G : DirectedMultigraph V E) (i j : V) :
    {p : TauCeti.ArrowWalk G.Arrow i j // p.length = 0} ≃ PLift (i = j) where
  toFun p := ⟨@Quiver.Path.eq_of_length_zero V ⟨G.Arrow⟩ i j p.1 p.2⟩
  invFun h :=
    match h with
    | ⟨rfl⟩ => ⟨TauCeti.ArrowWalk.nil (Q := G.Arrow) i, rfl⟩
  left_inv := by
    rintro ⟨p, hp⟩
    have hij : i = j := @Quiver.Path.eq_of_length_zero V ⟨G.Arrow⟩ i j p hp
    subst hij
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  right_inv := by
    rintro ⟨rfl⟩
    rfl

private def arrowWalkSuccEquiv (G : DirectedMultigraph V E) (i j : V) (k : ℕ) :
    {p : TauCeti.ArrowWalk G.Arrow i j // p.length = k + 1} ≃
      Σ w : V, {p' : TauCeti.ArrowWalk G.Arrow i w // p'.length = k} × G.Arrow w j where
  toFun
    | ⟨p, hp⟩ => by
      cases p with
      | nil => simp at hp
      | @cons w _ p' e => exact ⟨w, ⟨p', Nat.succ_inj.mp hp⟩, e⟩
  invFun
    | ⟨_, ⟨p', hp'⟩, e⟩ => ⟨p'.cons e, congrArg Nat.succ hp'⟩
  left_inv
    | ⟨p, hp⟩ => by
      cases p with
      | nil => simp at hp
      | cons _ _ => rfl
  right_inv
    | ⟨_, ⟨_, _⟩, _⟩ => rfl

/-- Finite type instance on directed arrow walks of a fixed length `k` from `i` to `j` in a finite
directed multigraph. -/
noncomputable instance instFintypeArrowWalkLength [Fintype V] [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (i j : V) (k : ℕ) :
    Fintype {p : TauCeti.ArrowWalk G.Arrow i j // p.length = k} := by
  classical
  induction k generalizing j with
  | zero =>
    exact Fintype.ofEquiv (PLift (i = j))
      { toFun := fun
          | ⟨rfl⟩ => ⟨TauCeti.ArrowWalk.nil (Q := G.Arrow) i, rfl⟩
        invFun := fun p ↦ ⟨@Quiver.Path.eq_of_length_zero V ⟨G.Arrow⟩ i j p.1 p.2⟩
        left_inv := by rintro ⟨rfl⟩; rfl
        right_inv := by
          rintro ⟨p, hp⟩
          have hij : i = j := @Quiver.Path.eq_of_length_zero V ⟨G.Arrow⟩ i j p hp
          subst hij
          cases p with
          | nil => rfl
          | cons _ _ => simp at hp }
  | succ k ih =>
    let _ : ∀ w : V, Fintype {p' : TauCeti.ArrowWalk G.Arrow i w // p'.length = k} := ih
    exact Fintype.ofEquiv
      (Σ w : V, {p' : TauCeti.ArrowWalk G.Arrow i w // p'.length = k} × G.Arrow w j)
      { toFun := fun ⟨_, ⟨p', hp'⟩, e⟩ ↦ ⟨p'.cons e, congrArg Nat.succ hp'⟩
        invFun := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | @cons w _ p' e => exact ⟨w, ⟨p', Nat.succ_inj.mp hp⟩, e⟩
        left_inv := fun ⟨_, ⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp at hp
          | cons _ _ => rfl }

/-- Adjacency matrix of `G` over a semiring `R`, whose `(i, j)` entry counts edges from `i` to
`j`. -/
@[expose] def adjMatrix (G : DirectedMultigraph V E) (R : Type*) [Semiring R] [Fintype E]
    [DecidableEq V] : Matrix V V R :=
  fun i j ↦ ((Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card : R)

/-- Definitional expansion of `DirectedMultigraph.adjMatrix`. -/
theorem adjMatrix_def (G : DirectedMultigraph V E) (R : Type*) [Semiring R] [Fintype E]
    [DecidableEq V] :
    G.adjMatrix R =
      fun i j ↦ ((Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card : R) := rfl

/-- Entry formula for `DirectedMultigraph.adjMatrix`. -/
@[simp]
theorem adjMatrix_apply (G : DirectedMultigraph V E) (R : Type*) [Semiring R] [Fintype E]
    [DecidableEq V] (i j : V) :
    G.adjMatrix R i j =
      ((Finset.univ.filter fun e : E ↦ G.src e = i ∧ G.tgt e = j).card : R) := rfl

private theorem card_arrow_eq_card_filter [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (w j : V) [Fintype (G.Arrow w j)] :
    Fintype.card (G.Arrow w j) =
      (Finset.univ.filter fun e : E ↦ G.src e = w ∧ G.tgt e = j).card := by
  classical
  rw [Fintype.card_subtype]

/-- The `(i, j)` entry of the `k`-th power of `G.adjMatrix R` equals the number of directed arrow
walks of length `k` from `i` to `j` in `G`, cast to `R`. -/
theorem adjMatrix_pow_apply_eq_card_arrowWalk (G : DirectedMultigraph V E) (R : Type*) [Semiring R]
    [Fintype V] [Fintype E] [DecidableEq V] (k : ℕ) (i j : V) :
    ((G.adjMatrix R ^ k) i j) =
      (Fintype.card {p : TauCeti.ArrowWalk G.Arrow i j // p.length = k} : R) := by
  classical
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, Fintype.card_congr (arrowWalkZeroEquiv G i j)]
    by_cases hij : i = j
    · subst hij
      simp
    · have hemp : IsEmpty (PLift (i = j)) := ⟨fun ⟨h⟩ ↦ hij h⟩
      simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, Fintype.card_congr (arrowWalkSuccEquiv G i j k),
      Fintype.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih w, adjMatrix_apply, ← card_arrow_eq_card_filter G w j, Fintype.card_prod, Nat.cast_mul]

end

/-! ### Strong Connectivity, Strong Components, and Sink Components -/

section

variable {V E : Type*}

/-- Mutual reachability relation on vertices of `G`: `u` and `v` lie in the same strongly
connected component. -/
@[expose] def StrongRel (G : DirectedMultigraph V E) (u v : V) : Prop :=
  G.Reaches u v ∧ G.Reaches v u

/-- Definitional expansion of `DirectedMultigraph.StrongRel`. -/
theorem strongRel_def (G : DirectedMultigraph V E) (u v : V) :
    G.StrongRel u v ↔ G.Reaches u v ∧ G.Reaches v u := Iff.rfl

/-- `G.StrongRel` is an equivalence relation on `V`. -/
theorem strongRel_equivalence (G : DirectedMultigraph V E) : Equivalence G.StrongRel where
  refl u := ⟨Reaches.refl G u, Reaches.refl G u⟩
  symm h := ⟨h.2, h.1⟩
  trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Two vertices are mutually reachable in `G` if and only if there exist simple directed arrow
paths between them in both directions. -/
theorem strongRel_iff_exists_isPath (G : DirectedMultigraph V E) (u v : V) :
    G.StrongRel u v ↔
      (∃ p : TauCeti.ArrowWalk G.Arrow u v, p.IsPath) ∧
        (∃ q : TauCeti.ArrowWalk G.Arrow v u, q.IsPath) := by
  have hreach (x y : V) :
      G.Reaches x y ↔ ∃ p : TauCeti.ArrowWalk G.Arrow x y, p.IsPath := by
    rw [G.reaches_iff_nonempty_arrowWalk]
    refine ⟨fun ⟨p⟩ ↦ ?_, fun ⟨p, _⟩ ↦ ⟨p⟩⟩
    obtain ⟨q, hq, _⟩ := p.exists_isPath_arrows_subset
    exact ⟨q, hq⟩
  rw [strongRel_def, hreach u v, hreach v u]

/-- The submultidigraph induced on the strong component `{w | G.StrongRel v w}` of any vertex `v`
is strongly connected. -/
theorem isStronglyConnected_induce_strongComponent (G : DirectedMultigraph V E) (v : V) :
    (G.induce {w | G.StrongRel v w}).IsStronglyConnected := by
  have hset : {w | G.StrongRel v w} = (G.toDigraph.toSCC v).carrier := by
    ext w
    simp only [Set.mem_ofPred_eq, strongRel_def, reaches_def, Digraph.SCC.mem_carrier,
      Digraph.toSCC_eq_iff, and_comm]
  rw [isStronglyConnected_iff_toDigraph, toDigraph_induce, hset]
  refine ⟨⟨⟨v, rfl⟩⟩, G.toDigraph.isStronglyConnected_induce_scc (G.toDigraph.toSCC v)⟩

/-- A vertex subset `S : Set V` is a sink strong component of `G` if `S` is a strong component of
`G` and no edge of `G` leaves `S`. -/
@[expose] def IsSinkComponent (G : DirectedMultigraph V E) (S : Set V) : Prop :=
  (∃ v, S = {w | G.StrongRel v w}) ∧ ∀ e : E, G.src e ∈ S → G.tgt e ∈ S

/-- Definitional expansion of `DirectedMultigraph.IsSinkComponent`. -/
theorem isSinkComponent_def (G : DirectedMultigraph V E) (S : Set V) :
    G.IsSinkComponent S ↔
      (∃ v, S = {w | G.StrongRel v w}) ∧ ∀ e : E, G.src e ∈ S → G.tgt e ∈ S := Iff.rfl

/-- Every finite nonempty directed multigraph admits at least one sink strong component. -/
theorem exists_isSinkComponent [Finite V] [Nonempty V] (G : DirectedMultigraph V E) :
    ∃ S : Set V, G.IsSinkComponent S := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨C, hC, _⟩ := G.toDigraph.exists_isSink_le (G.toDigraph.toSCC v₀)
  obtain ⟨v, hv⟩ := G.toDigraph.toSCC_surjective C
  refine ⟨C.carrier, ⟨v, ?_⟩, fun e he ↦ ?_⟩
  · ext w
    simp only [Digraph.SCC.mem_carrier, ← hv, Digraph.toSCC_eq_iff, Set.mem_ofPred_eq,
      strongRel_def, reaches_def, and_comm]
  · exact hC.mem_carrier_of_adj he ((G.toDigraph_adj (G.src e) (G.tgt e)).mpr ⟨e, rfl, rfl⟩)

end

/-! ### Directed Euler--Hierholzer Theorems and Bidirectionalized Multigraphs -/

section

variable {V E : Type*}

/-- A directed arrow walk `p` in `G` is an Eulerian arrow trail if its traversed arrows are
duplicate-free and every edge `e : E` appears in `p.arrows`. -/
@[expose] def IsEulerianArrowTrail (G : DirectedMultigraph V E) {u v : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) : Prop :=
  p.arrows.Nodup ∧ ∀ e : E, ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩ ∈ p.arrows

/-- Definitional expansion of `DirectedMultigraph.IsEulerianArrowTrail`. -/
theorem isEulerianArrowTrail_def (G : DirectedMultigraph V E) {u v : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) :
    G.IsEulerianArrowTrail p ↔
      p.arrows.Nodup ∧ ∀ e : E, ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩ ∈ p.arrows := Iff.rfl

/-- A directed multigraph `G` admits an Eulerian circuit if there exist a vertex `v` and a closed
Eulerian arrow trail `p : TauCeti.ArrowWalk G.Arrow v v`. -/
@[expose] def HasEulerianCircuit (G : DirectedMultigraph V E) : Prop :=
  ∃ (v : V) (p : TauCeti.ArrowWalk G.Arrow v v), G.IsEulerianArrowTrail p

/-- Definitional expansion of `DirectedMultigraph.HasEulerianCircuit`. -/
theorem hasEulerianCircuit_def (G : DirectedMultigraph V E) :
    G.HasEulerianCircuit ↔
      ∃ (v : V) (p : TauCeti.ArrowWalk G.Arrow v v), G.IsEulerianArrowTrail p := Iff.rfl

private theorem map_toTotalList_eq_arrows [Quiver V] {u v : V} (p : Quiver.Path u v) :
    p.toTotalList.map
        (fun a : Quiver.Total V ↦ (⟨a.left, a.right, a.hom⟩ : Σ x y : V, x ⟶ y)) =
      TauCeti.ArrowWalk.arrows (Q := fun x y : V ↦ x ⟶ y) p := by
  induction p with
  | nil =>
    simp [TauCeti.ArrowWalk.arrows_nil]
  | @cons b c p e ih =>
    rw [Quiver.Path.toTotalList_cons, List.map_append, List.map_singleton,
      TauCeti.ArrowWalk.arrows_cons, ih]

private theorem isEulerianArrowTrail_iff_quiver (G : DirectedMultigraph V E) {u v : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) :
    G.IsEulerianArrowTrail p ↔ @Quiver.IsEulerianTrail V ⟨G.Arrow⟩ u v p := by
  let instQ : Quiver V := ⟨G.Arrow⟩
  have hmap := @map_toTotalList_eq_arrows V instQ u v p
  have hinj : Injective
      (fun a : @Quiver.Total V instQ ↦ (⟨a.left, a.right, a.hom⟩ : Σ x y, G.Arrow x y)) := by
    rintro ⟨x₁, y₁, e₁⟩ ⟨x₂, y₂, e₂⟩ h
    cases h
    rfl
  rw [isEulerianArrowTrail_def, @Quiver.isEulerianTrail_def V instQ u v p, ← hmap,
    List.nodup_map_iff hinj]
  refine and_congr_right fun _ ↦ ⟨fun h a ↦ ?_, fun h e ↦ ?_⟩
  · rcases a with ⟨x, y, ⟨e, rfl, rfl⟩⟩
    rw [← List.mem_map_of_injective hinj]
    exact h e
  · have hmem := h ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩
    rwa [← List.mem_map_of_injective hinj] at hmem

private theorem hasEulerianCircuit_iff_quiver (G : DirectedMultigraph V E) :
    G.HasEulerianCircuit ↔ @Quiver.HasEulerianCircuit V ⟨G.Arrow⟩ := by
  let : Quiver V := ⟨G.Arrow⟩
  rw [hasEulerianCircuit_def, Quiver.hasEulerianCircuit_def]
  simp only [isEulerianArrowTrail_iff_quiver]

private theorem quiver_outDegree_eq_outdeg [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    @Quiver.outDegree V ⟨G.Arrow⟩ v = G.outdeg v := by
  classical
  let instQ : Quiver V := ⟨G.Arrow⟩
  have _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ inferInstanceAs (Fintype (G.Arrow a b))
  rw [@Quiver.outDegree_def V instQ v]
  have e : @Quiver.Star V instQ v ≃ G.outEdges v :=
    { toFun := fun ⟨w, a⟩ ↦ ⟨a.1, (G.mem_outEdges v a.1).mpr a.2.1⟩
      invFun := fun f ↦ ⟨G.tgt f.1, ⟨f.1, (G.mem_outEdges v f.1).mp f.2, rfl⟩⟩
      left_inv := by
        rintro ⟨w, ⟨a, hs, rfl⟩⟩
        rfl
      right_inv := by
        rintro ⟨f, hf⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, outdeg_def]

private theorem quiver_inDegree_eq_indeg [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) (v : V) :
    @Quiver.inDegree V ⟨G.Arrow⟩ v = G.indeg v := by
  classical
  let instQ : Quiver V := ⟨G.Arrow⟩
  have _ : ∀ a b : V, Fintype (a ⟶ b) := fun a b ↦ inferInstanceAs (Fintype (G.Arrow a b))
  rw [@Quiver.inDegree_def V instQ v]
  have e : @Quiver.Costar V instQ v ≃ G.inEdges v :=
    { toFun := fun ⟨w, a⟩ ↦ ⟨a.1, (G.mem_inEdges v a.1).mpr a.2.2⟩
      invFun := fun f ↦ ⟨G.src f.1, ⟨f.1, rfl, (G.mem_inEdges v f.1).mp f.2⟩⟩
      left_inv := by
        rintro ⟨w, ⟨a, rfl, ht⟩⟩
        rfl
      right_inv := by
        rintro ⟨f, hf⟩
        rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, indeg_def]

private theorem quiver_isBalanced_iff [Fintype E] [DecidableEq V]
    (G : DirectedMultigraph V E) :
    @Quiver.IsBalanced V ⟨G.Arrow⟩ ↔ G.IsBalanced := by
  let : Quiver V := ⟨G.Arrow⟩
  rw [Quiver.isBalanced_iff, isBalanced_iff]
  refine forall_congr' fun v ↦ ?_
  rw [quiver_inDegree_eq_indeg, quiver_outDegree_eq_outdeg]

private theorem quiver_underlyingGraph_eq (G : DirectedMultigraph V E) :
    @TauCeti.Quiver.underlyingGraph V ⟨G.Arrow⟩ = G.toDigraph.toSimpleGraphInclusive := by
  let : Quiver V := ⟨G.Arrow⟩
  ext u v
  simp only [TauCeti.Quiver.underlyingGraph_adj, Digraph.toSimpleGraphInclusive,
    SimpleGraph.fromRel_adj, toDigraph_adj]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
    exact ⟨fun ⟨⟨e, hs, ht⟩⟩ ↦ ⟨e, hs, ht⟩, fun ⟨e, hs, ht⟩ ↦ ⟨⟨e, hs, ht⟩⟩⟩

/-- **Directed Euler--Hierholzer Circuit Theorem**: a finite weakly connected directed multigraph
admits an Eulerian circuit if and only if it is balanced. -/
theorem hasEulerianCircuit_iff_of_isWeaklyConnected [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hw : G.IsWeaklyConnected) :
    G.HasEulerianCircuit ↔ G.IsBalanced := by
  let : Quiver V := ⟨G.Arrow⟩
  have _ : ∀ u w : V, Finite (u ⟶ w) := fun u w ↦ inferInstanceAs (Finite (G.Arrow u w))
  have hconn : (TauCeti.Quiver.underlyingGraph V).Connected := by
    rw [quiver_underlyingGraph_eq]
    exact (isWeaklyConnected_iff_toDigraph G).mp hw
  rw [hasEulerianCircuit_iff_quiver, ← quiver_isBalanced_iff]
  exact Quiver.hasEulerianCircuit_iff_of_isWeaklyConnected V hconn

private theorem count_fst_arrows_add_ite [DecidableEq V] (G : DirectedMultigraph V E) {u v : V}
    (p : TauCeti.ArrowWalk G.Arrow u v) (x : V) :
    (p.arrows.map (fun a ↦ a.1)).count x + (if x = v then 1 else 0) =
      (p.arrows.map (fun a ↦ a.2.1)).count x + (if x = u then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons y z p' e ih =>
    simp only [TauCeti.ArrowWalk.arrows_cons, List.map_append, List.map_singleton,
      List.count_append, List.count_singleton, beq_iff_eq, eq_comm (b := x)]
    omega

private theorem card_filter_eq_count_of_nodup [DecidableEq V] {α : Type*} [DecidableEq α]
    (L : List α) (hL : L.Nodup) (f : α → V) (x : V) :
    (L.toFinset.filter fun a ↦ f a = x).card = (L.map f).count x := by
  have hfeq : L.toFinset.filter (fun a ↦ f a = x) = (L.filter fun a ↦ f a == x).toFinset := by
    ext a
    simp [beq_iff_eq]
  have hlen : ∀ l : List α, (l.filter fun a ↦ f a == x).length = (l.map f).count x := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.filter_cons, List.map_cons, List.count_cons]
      split_ifs <;> simp [List.length_cons, ih]
  rw [hfeq, List.toFinset_card_of_nodup (hL.filter _), hlen]

private theorem degrees_eq_count_of_isEulerianArrowTrail [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} {u v : V} {p : TauCeti.ArrowWalk G.Arrow u v}
    (hp : G.IsEulerianArrowTrail p) (x : V) :
    G.outdeg x = (p.arrows.map (fun a ↦ a.1)).count x ∧
      G.indeg x = (p.arrows.map (fun a ↦ a.2.1)).count x := by
  classical
  have hout :
      G.outdeg x =
        (p.arrows.toFinset.filter fun a : Σ a b, G.Arrow a b ↦ a.1 = x).card := by
    rw [outdeg_def, outEdges_def]
    refine Finset.card_bij (fun e _ ↦ ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at he ⊢
      exact ⟨hp.2 e, he⟩
    · intro e₁ _ e₂ _ h
      exact congrArg (fun a : Σ x y, G.Arrow x y ↦ a.2.2.1) h
    · rintro ⟨a, b, ⟨e, rfl, rfl⟩⟩ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at ha ⊢
      exact ⟨e, ha.2, rfl⟩
  have hin :
      G.indeg x =
        (p.arrows.toFinset.filter fun a : Σ a b, G.Arrow a b ↦ a.2.1 = x).card := by
    rw [indeg_def, inEdges_def]
    refine Finset.card_bij (fun e _ ↦ ⟨G.src e, G.tgt e, ⟨e, rfl, rfl⟩⟩) ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at he ⊢
      exact ⟨hp.2 e, he⟩
    · intro e₁ _ e₂ _ h
      exact congrArg (fun a : Σ x y, G.Arrow x y ↦ a.2.2.1) h
    · rintro ⟨a, b, ⟨e, rfl, rfl⟩⟩ ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset] at ha ⊢
      exact ⟨e, ha.2, rfl⟩
  rw [hout, hin, card_filter_eq_count_of_nodup p.arrows hp.1 (fun a ↦ a.1) x,
    card_filter_eq_count_of_nodup p.arrows hp.1 (fun a ↦ a.2.1) x]
  exact ⟨rfl, rfl⟩

private def adjoinArc (G : DirectedMultigraph V E) (t s : V) :
    DirectedMultigraph V (Option E) where
  src o := Option.elim o t G.src
  tgt o := Option.elim o s G.tgt

private theorem adjoinArc_src_none (G : DirectedMultigraph V E) (t s : V) :
    (adjoinArc G t s).src none = t := rfl

private theorem adjoinArc_src_some (G : DirectedMultigraph V E) (t s : V) (e : E) :
    (adjoinArc G t s).src (some e) = G.src e := rfl

private theorem adjoinArc_tgt_none (G : DirectedMultigraph V E) (t s : V) :
    (adjoinArc G t s).tgt none = s := rfl

private theorem adjoinArc_tgt_some (G : DirectedMultigraph V E) (t s : V) (e : E) :
    (adjoinArc G t s).tgt (some e) = G.tgt e := rfl

private theorem adjoinArc_isWeaklyConnected {G : DirectedMultigraph V E}
    (hw : G.IsWeaklyConnected) (t s : V) :
    (adjoinArc G t s).IsWeaklyConnected := by
  rw [isWeaklyConnected_iff_toDigraph] at hw ⊢
  refine hw.mono ?_
  intro u v huv
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at huv ⊢
  refine ⟨huv.1, huv.2.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩
  · rcases (toDigraph_adj G u v).mp h with ⟨e, hs, ht⟩
    exact (toDigraph_adj (adjoinArc G t s) u v).mpr ⟨some e, hs, ht⟩
  · rcases (toDigraph_adj G v u).mp h with ⟨e, hs, ht⟩
    exact (toDigraph_adj (adjoinArc G t s) v u).mpr ⟨some e, hs, ht⟩

private theorem adjoinArc_outdeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (t s v : V) :
    (adjoinArc G t s).outdeg v = G.outdeg v + if v = t then 1 else 0 := by
  classical
  rw [outdeg_def, outEdges_def, outdeg_def, outEdges_def]
  have hsplit :
      (Finset.univ.filter fun o : Option E ↦ (adjoinArc G t s).src o = v) =
        (Finset.univ.filter fun e : E ↦ G.src e = v).image some ∪
          (if v = t then {none} else ∅) := by
    ext (_ | e)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjoinArc_src_none,
        Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
      split_ifs with hvt
      · simp [hvt]
      · simp [Ne.symm hvt]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjoinArc_src_some,
        Finset.mem_union, Finset.mem_image, Option.some.injEq, exists_eq_right]
      split_ifs with hvt
      · simp
      · simp
  rw [hsplit]
  split_ifs with hvt
  · rw [Finset.card_union_of_disjoint (by simp),
      Finset.card_image_of_injective _ (Option.some_injective E), Finset.card_singleton]
  · simp [Finset.card_image_of_injective _ (Option.some_injective E)]

private theorem adjoinArc_indeg [Fintype E] [DecidableEq V] (G : DirectedMultigraph V E)
    (t s v : V) :
    (adjoinArc G t s).indeg v = G.indeg v + if v = s then 1 else 0 := by
  classical
  rw [indeg_def, inEdges_def, indeg_def, inEdges_def]
  have hsplit :
      (Finset.univ.filter fun o : Option E ↦ (adjoinArc G t s).tgt o = v) =
        (Finset.univ.filter fun e : E ↦ G.tgt e = v).image some ∪
          (if v = s then {none} else ∅) := by
    ext (_ | e)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjoinArc_tgt_none,
        Finset.mem_union, Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or]
      split_ifs with hvs
      · simp [hvs]
      · simp [Ne.symm hvs]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjoinArc_tgt_some,
        Finset.mem_union, Finset.mem_image, Option.some.injEq, exists_eq_right]
      split_ifs with hvs
      · simp
      · simp
  rw [hsplit]
  split_ifs with hvs
  · rw [Finset.card_union_of_disjoint (by simp),
      Finset.card_image_of_injective _ (Option.some_injective E), Finset.card_singleton]
  · simp [Finset.card_image_of_injective _ (Option.some_injective E)]

private theorem exists_unliftAdjoinWalk {G : DirectedMultigraph V E} {t s : V} :
    ∀ {x y : V} (q : TauCeti.ArrowWalk (adjoinArc G t s).Arrow x y),
      (∀ a ∈ q.arrows, a.2.2.1 ≠ none) →
      ∃ p : TauCeti.ArrowWalk G.Arrow x y,
        p.arrows.map
          (fun a : Σ u w, G.Arrow u w ↦
            (⟨a.1, a.2.1, ⟨some a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩⟩ :
              Σ u w, (adjoinArc G t s).Arrow u w)) = q.arrows := by
  let instQ' : Quiver V := ⟨(adjoinArc G t s).Arrow⟩
  let instQ : Quiver V := ⟨G.Arrow⟩
  intro x y q
  induction q with
  | nil =>
    intro _
    exact ⟨@Quiver.Path.nil V instQ x,
      by simp [TauCeti.ArrowWalk.arrows_nil (Q := G.Arrow),
        TauCeti.ArrowWalk.arrows_nil (Q := (adjoinArc G t s).Arrow)]⟩
  | @cons z _ q' a ih =>
    intro hno
    rcases a with ⟨_ | e, hs, ht⟩
    · exact absurd rfl (hno ⟨z, _, ⟨none, hs, ht⟩⟩
        (by
          rw [TauCeti.ArrowWalk.arrows_cons (Q := (adjoinArc G t s).Arrow)]
          exact List.mem_append_right _ (List.mem_singleton_self _)))
    · obtain ⟨p', hp'⟩ := ih fun b hb ↦
        hno b (by
          rw [TauCeti.ArrowWalk.arrows_cons (Q := (adjoinArc G t s).Arrow)]
          exact List.mem_append_left _ hb)
      refine ⟨@Quiver.Path.cons V instQ _ z _ p' ⟨e, hs, ht⟩, ?_⟩
      rw [TauCeti.ArrowWalk.arrows_cons (Q := G.Arrow),
        TauCeti.ArrowWalk.arrows_cons (Q := (adjoinArc G t s).Arrow),
        List.map_append, List.map_singleton, hp']

private theorem exists_open_eulerian_of_two_imbalanced [Finite V] [Fintype E] [DecidableEq V]
    {G : DirectedMultigraph V E} (hw : G.IsWeaklyConnected) {s t : V} (hst : s ≠ t)
    (hs : G.outdeg s = G.indeg s + 1) (ht : G.indeg t = G.outdeg t + 1)
    (hother : ∀ v : V, v ≠ s → v ≠ t → G.outdeg v = G.indeg v) :
    ∃ (u v : V) (p : TauCeti.ArrowWalk G.Arrow u v), G.IsEulerianArrowTrail p := by
  let G' := adjoinArc G t s
  have hG'_bal : G'.IsBalanced := by
    rw [isBalanced_iff]
    intro v
    rw [adjoinArc_indeg, adjoinArc_outdeg]
    by_cases hvs : v = s
    · subst hvs
      simp [hst, hs]
    · by_cases hvt : v = t
      · subst hvt
        simp [Ne.symm hst, ht]
      · simp [hvs, hvt, hother v hvs hvt]
  obtain ⟨w, P, hP⟩ :=
    (hasEulerianCircuit_iff_of_isWeaklyConnected (adjoinArc_isWeaklyConnected hw t s)).mpr hG'_bal
  have hnone_mem : (⟨t, s, ⟨none, rfl, rfl⟩⟩ : Σ x y, G'.Arrow x y) ∈ P.arrows :=
    hP.2 none
  obtain ⟨P₁, P₂, hP_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hnone_mem
  let Q : TauCeti.ArrowWalk G'.Arrow s t := P₂.comp P₁
  have hP_arrows :
      P.arrows = P₁.arrows ++ (⟨t, s, ⟨none, rfl, rfl⟩⟩ :: P₂.arrows) := by
    rw [hP_eq, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_comp,
      TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil, List.nil_append,
      List.singleton_append]
  have hP_nodup : (P₁.arrows ++ (⟨t, s, ⟨none, rfl, rfl⟩⟩ :: P₂.arrows)).Nodup := by
    simpa only [hP_arrows] using hP.1
  obtain ⟨hP₁_nd, hcons_nd, hdisj₁⟩ := List.nodup_append.mp hP_nodup
  obtain ⟨hnone_not_P₂, hP₂_nd⟩ := List.nodup_cons.mp hcons_nd
  have hQ_nodup : Q.arrows.Nodup := by
    rw [TauCeti.ArrowWalk.arrows_comp]
    refine hP₂_nd.append hP₁_nd fun a ha₂ ha₁ ↦ ?_
    exact hdisj₁ a ha₁ a (List.mem_cons_of_mem _ ha₂) rfl
  have hQ_no_none : ∀ a ∈ Q.arrows, a.2.2.1 ≠ none := by
    rintro ⟨x, y, ⟨o, hx, hy⟩⟩ ha ho
    dsimp only at ho
    subst ho
    obtain rfl : t = x := hx
    obtain rfl : s = y := hy
    rw [TauCeti.ArrowWalk.arrows_comp, List.mem_append] at ha
    rcases ha with ha₂ | ha₁
    · exact hnone_not_P₂ ha₂
    · exact hdisj₁ _ ha₁ _ List.mem_cons_self rfl
  obtain ⟨p, hp_map⟩ := exists_unliftAdjoinWalk Q hQ_no_none
  refine ⟨s, t, p, ?_, ?_⟩
  · rw [← hp_map] at hQ_nodup
    exact List.Nodup.of_map _ hQ_nodup
  · intro e
    have hsome_P :
        (⟨G.src e, G.tgt e, ⟨some e, rfl, rfl⟩⟩ : Σ x y, G'.Arrow x y) ∈ P.arrows :=
      hP.2 (some e)
    rw [hP_arrows, List.mem_append, List.mem_cons] at hsome_P
    have hsome_Q :
        (⟨G.src e, G.tgt e, ⟨some e, rfl, rfl⟩⟩ : Σ x y, G'.Arrow x y) ∈ Q.arrows := by
      rw [TauCeti.ArrowWalk.arrows_comp, List.mem_append]
      rcases hsome_P with h₁ | hne | h₂
      · exact .inr h₁
      · cases hne
      · exact .inl h₂
    rw [← hp_map, List.mem_map] at hsome_Q
    obtain ⟨⟨x, y, ⟨e', hs', ht'⟩⟩, hmem', heq'⟩ := hsome_Q
    have he_eq : e' = e :=
      Option.some.inj (congrArg (fun a : Σ u w, G'.Arrow u w ↦ a.2.2.1) heq')
    subst he_eq
    rcases hs' with rfl
    rcases ht' with rfl
    exact hmem'

/-- **Directed Euler--Hierholzer Trail Theorem**: a finite weakly connected directed multigraph
admits an Eulerian arrow trail (open or closed) if and only if every vertex has
`|outdeg v - indeg v| ≤ 1` and at most two vertices have `outdeg v ≠ indeg v`. -/
theorem exists_isEulerianArrowTrail_iff_of_isWeaklyConnected [Fintype V] [Fintype E]
    [DecidableEq V] {G : DirectedMultigraph V E} (hw : G.IsWeaklyConnected) :
    (∃ (u v : V) (p : TauCeti.ArrowWalk G.Arrow u v), G.IsEulerianArrowTrail p) ↔
      (∀ v : V, Int.natAbs ((G.outdeg v : ℤ) - G.indeg v) ≤ 1) ∧
        (Finset.univ.filter fun v : V ↦ G.outdeg v ≠ G.indeg v).card ≤ 2 := by
  constructor
  · rintro ⟨u, v, p, hp⟩
    have hdeg : ∀ x : V,
        G.outdeg x + (if x = v then 1 else 0) = G.indeg x + (if x = u then 1 else 0) := by
      intro x
      obtain ⟨hout, hin⟩ := degrees_eq_count_of_isEulerianArrowTrail hp x
      rw [hout, hin]
      exact count_fst_arrows_add_ite G p x
    refine ⟨fun x ↦ ?_, ?_⟩
    · have hx := hdeg x
      split_ifs at hx <;> omega
    · have hsub : (Finset.univ.filter fun x : V ↦ G.outdeg x ≠ G.indeg x) ⊆ {u, v} := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        have hxeq := hdeg x
        by_cases hxu : x = u
        · exact .inl hxu
        · by_cases hxv : x = v
          · exact .inr hxv
          · simp only [hxu, ↓reduceIte, hxv] at hxeq
            exact absurd hxeq hx
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le u {v})
  · rintro ⟨habs, hcard⟩
    let D : Finset V := Finset.univ.filter fun v : V ↦ G.outdeg v ≠ G.indeg v
    rcases D.eq_empty_or_nonempty with hemp | hne
    · have hbal : G.IsBalanced := by
        rw [isBalanced_iff]
        intro v
        by_contra hne_v
        have hv : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ v, Ne.symm hne_v⟩
        rw [hemp] at hv
        exact Finset.notMem_empty v hv
      obtain ⟨v, p, hp⟩ := (hasEulerianCircuit_iff_of_isWeaklyConnected hw).mpr hbal
      exact ⟨v, v, p, hp⟩
    · have hsum_out : ∑ v : V, (G.outdeg v : ℤ) = Fintype.card E := by
        exact_mod_cast G.sum_outdeg_eq_card
      have hsum_in : ∑ v : V, (G.indeg v : ℤ) = Fintype.card E := by
        exact_mod_cast G.sum_indeg_eq_card
      have hsum_zero : ∑ v : V, ((G.outdeg v : ℤ) - G.indeg v) = 0 := by
        rw [Finset.sum_sub_distrib, hsum_out, hsum_in, sub_self]
      have hsum_D : ∑ v ∈ D, ((G.outdeg v : ℤ) - G.indeg v) = 0 := by
        rw [← hsum_zero]
        refine Finset.sum_subset (Finset.subset_univ D) fun v _ hvD ↦ ?_
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not] at hvD
        simp [hvD]
      have hD_ne_one : D.card ≠ 1 := by
        intro h1
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        have haD : a ∈ D := ha ▸ Finset.mem_singleton_self a
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at haD
        rw [ha, Finset.sum_singleton] at hsum_D
        omega
      have hD_two : D.card = 2 := by
        have hpos : 0 < D.card := hne.card_pos
        change D.card ≤ 2 at hcard
        omega
      obtain ⟨a, b, hab, hD_eq⟩ := Finset.card_eq_two.mp hD_two
      have haD : a ∈ D := hD_eq ▸ Finset.mem_insert_self a {b}
      have hbD : b ∈ D := hD_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and] at haD hbD
      rw [hD_eq, Finset.sum_pair hab] at hsum_D
      have habs_a := habs a
      have habs_b := habs b
      have hother : ∀ v : V, v ≠ a → v ≠ b → G.outdeg v = G.indeg v := by
        intro v hva hvb
        by_contra hne_v
        have hvD : v ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne_v⟩
        rw [hD_eq, Finset.mem_insert, Finset.mem_singleton] at hvD
        rcases hvD with rfl | rfl <;> contradiction
      have hcases :
          (G.outdeg a = G.indeg a + 1 ∧ G.indeg b = G.outdeg b + 1) ∨
            (G.outdeg b = G.indeg b + 1 ∧ G.indeg a = G.outdeg a + 1) := by
        omega
      rcases hcases with ⟨ha1, hb1⟩ | ⟨hb1, ha1⟩
      · exact exists_open_eulerian_of_two_imbalanced hw hab ha1 hb1 hother
      · exact exists_open_eulerian_of_two_imbalanced hw hab.symm hb1 ha1
          fun v hvb hva ↦ hother v hva hvb

/-- Bidirectionalizing a multigraph `G` by replacing each edge `e` with a pair of opposite directed
arcs `s e → t e` and `t e → s e` yields a balanced directed multigraph. -/
theorem isBalanced_bidir {G : Graph V E} [Fintype E] [DecidableEq V] {s t : E → V}
    (_hst : ∀ e : E, G.IsLink e (s e) (t e)) :
    (⟨fun ei : E × Fin 2 ↦ if ei.2 = 0 then s ei.1 else t ei.1,
      fun ei : E × Fin 2 ↦ if ei.2 = 0 then t ei.1 else s ei.1⟩ :
        DirectedMultigraph V (E × Fin 2)).IsBalanced := by
  let B : DirectedMultigraph V (E × Fin 2) :=
    ⟨fun ei ↦ if ei.2 = 0 then s ei.1 else t ei.1,
     fun ei ↦ if ei.2 = 0 then t ei.1 else s ei.1⟩
  let flip : E × Fin 2 → E × Fin 2 := fun ei ↦ (ei.1, 1 - ei.2)
  have hflip_inv : Function.Involutive flip := by
    rintro ⟨e, i⟩
    fin_cases i <;> rfl
  have hflip_src : ∀ ei : E × Fin 2, B.src (flip ei) = B.tgt ei := by
    rintro ⟨e, i⟩
    fin_cases i <;> rfl
  have hflip_tgt : ∀ ei : E × Fin 2, B.tgt (flip ei) = B.src ei := by
    rintro ⟨e, i⟩
    fin_cases i <;> rfl
  rw [isBalanced_iff]
  intro v
  rw [indeg_def, outdeg_def, inEdges_def, outEdges_def]
  refine Finset.card_bij (fun ei _ ↦ flip ei) ?_ ?_ ?_
  · intro ei hei
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hei ⊢
    exact (hflip_src ei).trans hei
  · intro ei₁ _ ei₂ _ h
    exact hflip_inv.injective h
  · intro ei' hei'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hei' ⊢
    refine ⟨flip ei', ?_, hflip_inv ei'⟩
    exact (hflip_tgt ei').trans hei'

private theorem reachable_bidir_of_walk {G : Graph V E} {s t : E → V}
    (hst : ∀ e : E, G.IsLink e (s e) (t e)) {u w : V} (p : G.Walk u w) :
    let B : DirectedMultigraph V (E × Fin 2) :=
      ⟨fun ei ↦ if ei.2 = 0 then s ei.1 else t ei.1,
       fun ei ↦ if ei.2 = 0 then t ei.1 else s ei.1⟩
    (@TauCeti.Quiver.underlyingGraph V ⟨B.Arrow⟩).Reachable u w := by
  intro B
  let instQ : Quiver V := ⟨B.Arrow⟩
  induction p with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons a b c e hlink _ ih =>
    by_cases hab : a = b
    · exact hab ▸ ih
    · have hhom : Nonempty (a ⟶ b) := by
        rcases (hst e).eq_and_eq_or_eq_and_eq hlink with ⟨hsa, htb⟩ | ⟨hsb, hta⟩
        · exact ⟨⟨(e, 0), hsa, htb⟩⟩
        · exact ⟨⟨(e, 1), hta, hsb⟩⟩
      obtain ⟨arr⟩ := hhom
      exact (SimpleGraph.Adj.reachable
        (TauCeti.Quiver.underlyingGraph_adj_of_hom arr hab)).trans ih

/-- The bidirectionalization of a connected finite multigraph admits a directed Eulerian
circuit. -/
theorem hasEulerianCircuit_bidir [Finite V] [Finite E] {G : Graph V E}
    (hconn : G.Connected) {s t : E → V} (hst : ∀ e : E, G.IsLink e (s e) (t e)) :
    (⟨fun ei : E × Fin 2 ↦ if ei.2 = 0 then s ei.1 else t ei.1,
      fun ei : E × Fin 2 ↦ if ei.2 = 0 then t ei.1 else s ei.1⟩ :
        DirectedMultigraph V (E × Fin 2)).HasEulerianCircuit := by
  classical
  have : Fintype E := Fintype.ofFinite E
  let B : DirectedMultigraph V (E × Fin 2) :=
    ⟨fun ei ↦ if ei.2 = 0 then s ei.1 else t ei.1,
     fun ei ↦ if ei.2 = 0 then t ei.1 else s ei.1⟩
  have hB_bal : B.IsBalanced := isBalanced_bidir (G := G) hst
  let instQ : Quiver V := ⟨B.Arrow⟩
  have _ : ∀ u w : V, Finite (u ⟶ w) := fun u w ↦ inferInstanceAs (Finite (B.Arrow u w))
  have hQ_bal : @Quiver.IsBalanced V instQ := (quiver_isBalanced_iff B).mpr hB_bal
  obtain ⟨v₀, hv₀⟩ := hconn.nonempty
  have hreach_V : ∀ w ∈ V(G), (TauCeti.Quiver.underlyingGraph V).Reachable v₀ w := by
    intro w hw
    obtain ⟨_, ⟨walk⟩⟩ := Graph.reachable_def.mp (hconn.reachable hv₀ hw)
    exact reachable_bidir_of_walk hst walk
  have hreach_act :
      ∀ u : V, @Quiver.IsActive V instQ u → (TauCeti.Quiver.underlyingGraph V).Reachable v₀ u := by
    rintro u ⟨w, ⟨⟨⟨e, i⟩, hs, _⟩⟩ | ⟨⟨⟨e, i⟩, _, ht⟩⟩⟩
    · apply hreach_V
      fin_cases i
      · exact hs ▸ (hst e).left_mem
      · exact hs ▸ (hst e).right_mem
    · apply hreach_V
      fin_cases i
      · exact ht ▸ (hst e).right_mem
      · exact ht ▸ (hst e).left_mem
  rw [hasEulerianCircuit_iff_quiver, Quiver.hasEulerianCircuit_def]
  exact ⟨v₀, (@Quiver.exists_closed_isEulerianTrail_iff V instQ _ _ v₀).mpr
    ⟨hQ_bal, hreach_act⟩⟩

end

end DirectedMultigraph
