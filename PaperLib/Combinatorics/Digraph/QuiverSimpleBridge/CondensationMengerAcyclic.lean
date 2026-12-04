/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.QuiverSimpleBridge.CarrierWalkEquiv
public import PaperLib.Combinatorics.Digraph.Tournament
public import TauCeti.Combinatorics.Digraph.Connectivity
public import TauCeti.Combinatorics.Digraph.DirectedCycle

import TauCeti.Combinatorics.Digraph.Menger

/-!
# Acyclicity, Condensation DAGs, Arc-Reversed Menger Duality, and Tournament Hamiltonian Paths

This module connects `TauCeti.Combinatorics.Digraph.{Connectivity,DirectedCycle,Menger}` with
`PaperLib.Combinatorics.Digraph.{Acyclic,ArcReversal,Components,Tournament}` and
`PaperLib.Combinatorics.Digraph.QuiverSimpleBridge.CarrierWalkEquiv`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.Combinatorics.DigraphInterop.IsTopologicalOrder`: finite bijection
  `σ : V ≃ Fin (Fintype.card V)` strictly increasing along every directed arc of `D`.
* `PaperLib.Combinatorics.DigraphInterop.sccCondensationReverseIso`: canonical digraph isomorphism
  `D.reverse.condensation ≃ D.condensation.reverse` induced by `Digraph.sccReverseEquiv`.
* `PaperLib.Combinatorics.DigraphInterop.sccCondensationIsoSelfOfIsAcyclic`: canonical digraph
  isomorphism `D ≃ D.condensation` for any acyclic digraph `D`.
* `PaperLib.Combinatorics.DigraphInterop.IsHamiltonianArrowWalk`: simple directed `ArrowWalk`
  visiting every vertex of `V`.

## Main results

* **Acyclicity, directed cycles, topological orders, and arc-reversal acyclicity**:
  * `PaperLib.Combinatorics.DigraphInterop.isAcyclic_iff_no_arc_liesOnCycle`,
    `PaperLib.Combinatorics.DigraphInterop.isAcyclic_tfae_bridge`: five-way equivalence linking
    `Digraph.IsAcyclic`, quiver acyclicity, absence of `ArrowWalk.IsCycle`, absence of
    cycle-lying arcs (`ArrowWalk.LiesOnCycle`), and triviality of closed `ArrowWalk`s.
  * `PaperLib.Combinatorics.DigraphInterop.isAcyclic_and_stronglyConnected_iff_subsingleton`:
    acyclic strongly connected digraphs have subsingleton vertex types.
  * `PaperLib.Combinatorics.DigraphInterop.isAcyclic_iff_exists_topologicalOrder`,
    `PaperLib.Combinatorics.DigraphInterop.isTopologicalOrder_strictMono_vertices`,
    `PaperLib.Combinatorics.DigraphInterop.isTopologicalOrder_reverse_iff`: finite topological
    orderings and converse symmetry.
  * `PaperLib.Combinatorics.DigraphInterop.isAcyclic_reverseArc_iff_no_alt_walk`: reversing an arc
    `(u, v)` in an acyclic digraph preserves acyclicity if and only if no alternative directed walk
    of length at least `2` runs from `u` to `v`.
* **Strongly connected components and condensation DAG bridges**:
  * `PaperLib.Combinatorics.DigraphInterop.sccCondensation_exists_linearOrder`,
    `PaperLib.Combinatorics.DigraphInterop.sccCondensation_exists_topologicalOrder`: strict linear
    and finite topological orderings of `D.condensation`.
  * `PaperLib.Combinatorics.DigraphInterop.sccCondensation_eq_bot_iff_forall_adj_liesOnCycle` and
    `isStronglyConnected_iff_preconnected_and_condensation_eq_bot` (in
    `PaperLib.Combinatorics.DigraphInterop`): characterization of trivial condensation via
    `ArrowWalk.LiesOnCycle` and strong connectivity.
* **Arc-reversed Menger separator and connectivity duality**:
  * `PaperLib.Combinatorics.DigraphInterop.isVertexSeparator_reverse_iff`,
    `PaperLib.Combinatorics.DigraphInterop.exists_internallyDisjoint_paths_reverse_iff`,
    `PaperLib.Combinatorics.DigraphInterop.menger_arcReverse_duality`,
    `PaperLib.Combinatorics.DigraphInterop.menger_arcReverse_minSeparator_maxPaths`,
    `PaperLib.Combinatorics.DigraphInterop.menger_arcReverse_capacitated_duality`: dual Menger
    theorems relating `s`-`t` vertex separators in `D` to internally disjoint `t`-`s` directed
    paths in `D.reverse`.
  * `PaperLib.Combinatorics.DigraphInterop.isArcReachable_reverse_iff`,
    `PaperLib.Combinatorics.DigraphInterop.isArcStrong_reverse_iff`,
    `PaperLib.Combinatorics.DigraphInterop.isVertexStrong_reverse_iff`: invariance of `k`-arc and
    `k`-vertex strong connectivity under global arc reversal.
* **Rédei's theorem and tournament Hamiltonian arrow walks**:
  * `PaperLib.Combinatorics.DigraphInterop.IsHamiltonianArrowWalk.length_add_one`,
    `PaperLib.Combinatorics.DigraphInterop.isHamiltonianArrowWalk_reverse_iff`,
    `PaperLib.Combinatorics.DigraphInterop.tournament_exists_hamiltonianArrowWalk`,
    `PaperLib.Combinatorics.DigraphInterop.acyclic_tournament_unique_hamiltonian_vertices`,
    `PaperLib.Combinatorics.DigraphInterop.acyclic_tournament_unique_topologicalOrder`,
    `PaperLib.Combinatorics.DigraphInterop.existsUnique_topologicalOrder_of_acyclic_tournament`:
    Rédei's existence theorem for finite tournaments, reversal invariance, and uniqueness of the
    Hamiltonian path and topological ordering in acyclic finite tournaments.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer,
  2009, Sections 1.4, 2.1, 5.1, 5.3, and 5.4.
* [R. Diestel, *Graph Theory*][diestel2025] (2025), 6th ed., Graduate Texts in Mathematics 173,
  Springer, Ch. 1, Ch. 3, and Ch. 10, doi:10.1007/978-3-662-70107-2.
* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927), 96–115.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.

## Tags

directed graph, acyclicity, topological order, condensation, Menger theorem, tournament,
Hamiltonian path
-/

public section

open Finset Function Relation
open Combinatorics.DigraphInterop

namespace PaperLib

namespace Combinatorics.DigraphInterop

/-! ### 1. Directed Cycle-Freeness, Topological Orders, and Single-Arc Reversal Acyclicity -/

section AcyclicAndTopologicalOrder

variable {V : Type*}

/-- A digraph `D` is acyclic if and only if no arc of `D` lies on a directed cycle in
`TauCeti.Combinatorics.Digraph.DirectedCycle`. -/
theorem isAcyclic_iff_no_arc_liesOnCycle {D : Digraph V} :
    D.IsAcyclic ↔
      ∀ ⦃u v : V⦄ (h : D.Adj u v),
        ¬ TauCeti.ArrowWalk.LiesOnCycle (Q := D.AdjHom) (PLift.up h) := by
  constructor
  · intro hD u v huv hcycle
    have hvu : ReflTransGen D.Adj v u := (Digraph.liesOnCycle_adjHom_iff huv).mp hcycle
    exact hD u (TransGen.head' huv hvu)
  · intro hno v hvv
    obtain ⟨w, hvw, hwv⟩ := TransGen.head'_iff.mp hvv
    exact hno hvw ((Digraph.liesOnCycle_adjHom_iff hvw).mpr hwv)

/-- Five-way equivalence connecting `Digraph.IsAcyclic`, `TauCeti.Quiver.IsAcyclic`, absence of
directed cycles, absence of cycle-lying arcs, and zero-length closed `ArrowWalk`s. -/
theorem isAcyclic_tfae_bridge (D : Digraph V) :
    List.TFAE
      [D.IsAcyclic,
       @TauCeti.Quiver.IsAcyclic V ⟨D.AdjHom⟩,
       ¬ ∃ (v : V) (c : TauCeti.ArrowWalk D.AdjHom v v), c.IsCycle,
       ∀ ⦃u v : V⦄ (h : D.Adj u v), ¬ TauCeti.ArrowWalk.LiesOnCycle (Q := D.AdjHom) (PLift.up h),
       ∀ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v), p.length = 0] := by
  tfae_have 1 ↔ 2 := Digraph.isAcyclic_iff_quiverIsAcyclic
  tfae_have 1 ↔ 3 := Digraph.isAcyclic_iff_not_exists_isCycle
  tfae_have 1 ↔ 4 := isAcyclic_iff_no_arc_liesOnCycle
  tfae_have 1 ↔ 5 := Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero
  tfae_finish

/-- An acyclic digraph is strongly connected if and only if its vertex type is a subsingleton. -/
theorem isAcyclic_and_stronglyConnected_iff_subsingleton {D : Digraph V} (hacyc : D.IsAcyclic) :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ ↔ Subsingleton V := by
  rw [Digraph.isStronglyConnected_iff]
  constructor
  · intro h
    exact ⟨fun u v ↦ hacyc.eq_of_reflTransGen (h u v) (h v u)⟩
  · intro _ u v
    rw [Subsingleton.elim u v]

/-- A finite bijection `σ : V ≃ Fin (Fintype.card V)` is a *topological ordering* of a digraph `D`
if every directed arc `(u, v)` satisfies `σ u < σ v`. -/
def IsTopologicalOrder [Fintype V] (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) : Prop :=
  ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v

/-- Characterization of `IsTopologicalOrder` by strict monotonicity along every directed arc. -/
@[grind =]
theorem isTopologicalOrder_iff [Fintype V] {D : Digraph V} {σ : V ≃ Fin (Fintype.card V)} :
    IsTopologicalOrder D σ ↔ ∀ ⦃u v : V⦄, D.Adj u v → σ u < σ v :=
  Iff.rfl

/-- A topological ordering strictly increases along each directed arc `(u, v)`. -/
theorem IsTopologicalOrder.lt_of_adj [Fintype V] {D : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsTopologicalOrder D σ) {u v : V}
    (huv : D.Adj u v) : σ u < σ v :=
  hσ huv

/-- Every bijection `σ : V ≃ Fin (Fintype.card V)` is a topological ordering of the empty
digraph `⊥`. -/
@[simp]
theorem isTopologicalOrder_bot [Fintype V] (σ : V ≃ Fin (Fintype.card V)) :
    IsTopologicalOrder (⊥ : Digraph V) σ :=
  fun _ _ h ↦ False.elim h

/-- Every bijection `σ : V ≃ Fin (Fintype.card V)` on an empty vertex type is a topological
ordering of any digraph `D`. -/
theorem isTopologicalOrder_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V)
    (σ : V ≃ Fin (Fintype.card V)) : IsTopologicalOrder D σ :=
  fun u _ _ ↦ isEmptyElim u

/-- Topological orderings are downward closed under spanning subdigraph inclusion. -/
theorem IsTopologicalOrder.anti [Fintype V] {D₁ D₂ : Digraph V} {σ : V ≃ Fin (Fintype.card V)}
    (hle : D₁ ≤ D₂) (hσ : IsTopologicalOrder D₂ σ) : IsTopologicalOrder D₁ σ :=
  fun _ _ huv ↦ hσ (hle huv)

/-- A topological ordering strictly increases along positive-length reachability. -/
theorem IsTopologicalOrder.lt_of_transGen [Fintype V] {D : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsTopologicalOrder D σ) {u v : V}
    (huv : TransGen D.Adj u v) : σ u < σ v := by
  induction huv with
  | single h => exact hσ h
  | tail _ hxy ih => exact ih.trans (hσ hxy)

/-- Any finite digraph admitting a topological ordering is acyclic. -/
theorem IsTopologicalOrder.isAcyclic [Fintype V] {D : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsTopologicalOrder D σ) : D.IsAcyclic :=
  fun v hv ↦ lt_irrefl (σ v) (hσ.lt_of_transGen hv)

/-- Every directed arrow walk in a topologically ordered finite digraph visits vertices in strictly
increasing topological index order. -/
theorem isTopologicalOrder_strictMono_vertices [Fintype V] {D : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} (hσ : IsTopologicalOrder D σ) {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    (p.vertices.map σ).Pairwise (· < ·) := by
  have hchain : (p.vertices.map σ).IsChain (· < ·) := by
    rw [List.isChain_map]
    exact (Digraph.isChain_vertices p).imp fun _ _ huv ↦ hσ huv
  exact List.isChain_iff_pairwise.mp hchain

/-- Reversing the numbering of a finite topological ordering via `Fin.revPerm` yields a topological
ordering of the converse digraph `D.reverse`. -/
theorem isTopologicalOrder_reverse_iff [Fintype V] {D : Digraph V}
    {σ : V ≃ Fin (Fintype.card V)} :
    IsTopologicalOrder D.reverse (σ.trans Fin.revPerm) ↔ IsTopologicalOrder D σ := by
  simp only [isTopologicalOrder_iff, Digraph.reverse_adj, Equiv.trans_apply, Fin.revPerm_apply]
  constructor
  · intro h u v huv
    exact Fin.rev_lt_rev.mp (h huv)
  · intro h u v huv
    exact Fin.rev_lt_rev.mpr (h huv)

/-- **Finite topological ordering theorem**: a finite digraph `D` is acyclic if and only if it
admits a topological ordering `σ : V ≃ Fin (Fintype.card V)`. -/
theorem isAcyclic_iff_exists_topologicalOrder [Fintype V] {D : Digraph V} :
    D.IsAcyclic ↔ ∃ σ : V ≃ Fin (Fintype.card V), IsTopologicalOrder D σ :=
  Digraph.isAcyclic_iff_exists_equiv_fin

private def arrowWalkCast {D₁ D₂ : Digraph V} (h : D₁ = D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) : TauCeti.ArrowWalk D₂.AdjHom s t :=
  h ▸ p

private theorem length_arrowWalkCast {D₁ D₂ : Digraph V} (h : D₁ = D₂) {s t : V}
    (p : TauCeti.ArrowWalk D₁.AdjHom s t) :
    (arrowWalkCast h p).length = p.length := by
  subst h
  rfl

private lemma arrowWalk_avoid_reverseArc {D : Digraph V} {u v s t : V}
    (hnotuv : ¬ (D.reverseArc u v).Adj u v)
    {q : TauCeti.ArrowWalk (D.reverseArc u v).AdjHom s t}
    (hvu : (D.reverseArc u v).Adj v u)
    (hq : (⟨v, u, ⟨hvu⟩⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) ∉ q.arrows) :
    ∀ a ∈ q.arrows, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u) := by
  rintro ⟨x, y, e⟩ he
  constructor
  · rintro ⟨hx, hy⟩
    dsimp only at hx hy
    subst x y
    exact hnotuv e.down
  · rintro ⟨hx, hy⟩
    dsimp only at hx hy
    subst x y
    have heq : (⟨v, u, e⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) = ⟨v, u, ⟨hvu⟩⟩ := rfl
    exact hq (heq ▸ he)

/-- Reversing an arc `(u, v)` of an acyclic digraph `D` preserves acyclicity if and only if `D`
contains no alternative directed walk from `u` to `v` of length at least `2`. -/
theorem isAcyclic_reverseArc_iff_no_alt_walk {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) :
    (D.reverseArc u v).IsAcyclic ↔ ¬ ∃ p : TauCeti.ArrowWalk D.AdjHom u v, 2 ≤ p.length := by
  have hne : u ≠ v := hD.isLoopless.ne_of_adj huv
  have hvu : ¬ D.Adj v u := hD.isOriented huv
  have hnotuv' : ¬ (D.reverseArc u v).Adj u v := by
    rw [Digraph.reverseArc_adj_left_right]
    exact hvu
  have hvu' : (D.reverseArc u v).Adj v u :=
    (Digraph.reverseArc_adj_right_left D u v).mpr huv
  constructor
  · -- Step 1: Any `u`-`v` walk of length `≥ 2` in acyclic `D` avoids `{u, v}` and closes with
    -- `(v, u)` to form a positive-length closed walk in `D.reverseArc u v`.
    rintro hrev ⟨p, hp2⟩
    have hpath : p.IsPath := hD.isPath_arrowWalk p
    have havoid : ∀ a ∈ p.arrows, ¬ (a.1 = u ∧ a.2.1 = v) ∧ ¬ (a.1 = v ∧ a.2.1 = u) := by
      rintro ⟨x, y, e⟩ he
      constructor
      · rintro ⟨hx, hy⟩
        dsimp only at hx hy
        subst hx hy
        have hcons := hpath.eq_cons_of_mem_arrows he
        rw [hcons] at hp2
        simp at hp2
      · rintro ⟨hx, hy⟩
        dsimp only at hx hy
        subst hx hy
        exact hvu e.down
    let q : TauCeti.ArrowWalk (D.reverseArc u v).AdjHom u v := arrowWalkMapReverseArc p havoid
    have hclosed : (q.cons ⟨hvu'⟩).length = 0 :=
      (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hrev) u (q.cons ⟨hvu'⟩)
    simp at hclosed
  · -- Step 2: Any directed cycle `c` in `D.reverseArc u v` must traverse `(v, u)`, and splitting
    -- `c` at `(v, u)` transports to a `u`-`v` walk of length `≥ 2` in `D`.
    intro hno
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]
    rintro ⟨w, c, hc⟩
    by_cases hmem : (⟨v, u, ⟨hvu'⟩⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) ∈ c.arrows
    · obtain ⟨p₁, p₂, hceq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
      let q : TauCeti.ArrowWalk (D.reverseArc u v).AdjHom u v := p₂.comp p₁
      have hnod : c.arrows.Nodup := hc.nodup_arrows
      have hq_not_vu : (⟨v, u, ⟨hvu'⟩⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) ∉ q.arrows := by
        rw [hceq] at hnod
        simp only [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil, List.nil_append, List.singleton_append] at hnod
        intro hqmem
        have hq' : (⟨v, u, ⟨hvu'⟩⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) ∈
            p₁.arrows ∨ (⟨v, u, ⟨hvu'⟩⟩ : Σ x y, (D.reverseArc u v).AdjHom x y) ∈ p₂.arrows := by
          simpa [q, TauCeti.ArrowWalk.arrows_comp, or_comm] using hqmem
        rw [List.nodup_append] at hnod
        rcases hq' with h1 | h2
        · exact hnod.2.2 _ h1 _ (List.mem_cons_self ..) rfl
        · exact (List.nodup_cons.mp hnod.2.1).1 h2
      have hq_avoid := arrowWalk_avoid_reverseArc hnotuv' hvu' hq_not_vu
      let p : TauCeti.ArrowWalk D.AdjHom u v :=
        arrowWalkCast (D.reverseArc_reverseArc u v) (arrowWalkMapReverseArc q hq_avoid)
      have hplen : p.length = q.length := by
        rw [length_arrowWalkCast, length_arrowWalkMapReverseArc]
      have hqlen_ge2 : 2 ≤ q.length := by
        let instQ : Quiver V := ⟨(D.reverseArc u v).AdjHom⟩
        by_contra hlt
        have hle1 : q.length ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
        · exact hne (Quiver.Path.eq_of_length_zero q h0)
        · obtain ⟨x, e, r, hrlen, _⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q h1
          have hxv : x = v := Quiver.Path.eq_of_length_zero r hrlen
          subst hxv
          exact hnotuv' e.down
      exact hno ⟨p, hplen.symm ▸ hqlen_ge2⟩
    · have hc_avoid := arrowWalk_avoid_reverseArc hnotuv' hvu' hmem
      let cD : TauCeti.ArrowWalk D.AdjHom w w :=
        arrowWalkCast (D.reverseArc_reverseArc u v) (arrowWalkMapReverseArc c hc_avoid)
      have hcD_len : cD.length = c.length := by
        rw [length_arrowWalkCast, length_arrowWalkMapReverseArc]
      have hzero : cD.length = 0 :=
        (Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD) w cD
      have hpos : 0 < c.length := (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.1
      omega

end AcyclicAndTopologicalOrder

/-! ### 2. Strongly Connected Components and Condensation DAG Bridges -/

section CondensationDAG

variable {V : Type*}

/-- Every digraph's condensation admits a strict linear topological order on its strongly
connected components. -/
theorem sccCondensation_exists_linearOrder (D : Digraph V) :
    ∃ l : LinearOrder (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩),
      ∀ ⦃C₁ C₂ : @Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩⦄,
        D.condensation.Adj C₁ C₂ → @LT.lt _ l.toLT C₁ C₂ :=
  Digraph.isAcyclic_iff_exists_linearOrder.mp (Digraph.isAcyclic_condensation D)

/-- Every finite digraph's condensation admits a finite topological numbering. -/
theorem sccCondensation_exists_topologicalOrder (D : Digraph V)
    [Fintype (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)] :
    ∃ σ : (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩) ≃
      Fin (Fintype.card (@Quiver.StronglyConnectedComponent V ⟨D.AdjHom⟩)),
      IsTopologicalOrder D.condensation σ :=
  isAcyclic_iff_exists_topologicalOrder.mp (Digraph.isAcyclic_condensation D)

/-- Canonical digraph isomorphism `D.reverse.condensation ≃ D.condensation.reverse` induced by
`Digraph.sccReverseEquiv`. -/
def sccCondensationReverseIso (D : Digraph V) :
    D.reverse.condensation.Iso D.condensation.reverse where
  toEquiv := D.sccReverseEquiv
  map_rel_iff' := by
    intro C₁ C₂
    simp only [Digraph.reverse_adj, Digraph.condensation_adj]
    constructor
    · rintro ⟨hne, u, v, hu, hv, huv⟩
      refine ⟨fun h ↦ hne ((congrArg D.sccReverseEquiv h).symm), v, u, ?_, ?_, huv⟩
      · exact D.sccReverseEquiv.injective (by
          simpa only [← Digraph.toSCC_def, Digraph.sccReverseEquiv_toSCC] using hv)
      · exact D.sccReverseEquiv.injective (by
          simpa only [← Digraph.toSCC_def, Digraph.sccReverseEquiv_toSCC] using hu)
    · rintro ⟨hne, u, v, hu, hv, huv⟩
      refine ⟨fun h ↦ hne (D.sccReverseEquiv.injective h.symm), v, u, ?_, ?_, huv⟩
      · simpa only [← Digraph.toSCC_def, Digraph.sccReverseEquiv_toSCC] using
          congrArg D.sccReverseEquiv hv
      · simpa only [← Digraph.toSCC_def, Digraph.sccReverseEquiv_toSCC] using
          congrArg D.sccReverseEquiv hu

/-- Underlying bijection of `sccCondensationReverseIso`. -/
@[simp, grind =]
theorem sccCondensationReverseIso_apply (D : Digraph V) (C : D.reverse.SCC) :
    sccCondensationReverseIso D C = D.sccReverseEquiv C :=
  (rfl)

/-- Inverse bijection of `sccCondensationReverseIso`. -/
@[simp, grind =]
theorem sccCondensationReverseIso_symm_apply (D : Digraph V) (C : D.SCC) :
    (sccCondensationReverseIso D).symm C = D.sccReverseEquiv.symm C :=
  (rfl)

/-- The condensation digraph `D.condensation` has no arcs if and only if every arc of `D` lies on
a directed cycle. -/
theorem sccCondensation_eq_bot_iff_forall_adj_liesOnCycle {D : Digraph V} :
    D.condensation = ⊥ ↔
      ∀ ⦃u v : V⦄ (h : D.Adj u v), TauCeti.ArrowWalk.LiesOnCycle (Q := D.AdjHom) (PLift.up h) := by
  constructor
  · intro hbot u v huv
    rw [Digraph.liesOnCycle_adjHom_iff huv]
    by_contra hnot
    have hne : @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u ≠
        @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v := by
      intro heq
      exact hnot ((Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp heq).2)
    have hadj : D.condensation.Adj
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) :=
      (Digraph.condensation_adj D _ _).mpr ⟨hne, u, v, rfl, rfl, huv⟩
    rw [hbot] at hadj
    exact hadj
  · intro hcyc
    ext C₁ C₂
    simp only [Digraph.bot_adj, iff_false, Digraph.condensation_adj]
    rintro ⟨hne, u, v, rfl, rfl, huv⟩
    have hvu : ReflTransGen D.Adj v u := (Digraph.liesOnCycle_adjHom_iff huv).mp (hcyc huv)
    exact hne (Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mpr ⟨.single huv, hvu⟩)

/-- A digraph `D` is strongly connected if and only if its underlying simple graph is preconnected
and its condensation DAG is empty (`⊥`). -/
theorem isStronglyConnected_iff_preconnected_and_condensation_eq_bot {D : Digraph V} :
    @Quiver.IsStronglyConnected V ⟨D.AdjHom⟩ ↔
      D.toSimpleGraphInclusive.Preconnected ∧ D.condensation = ⊥ := by
  rw [Digraph.isStronglyConnected_iff_preconnected_and_forall_liesOnCycle,
    sccCondensation_eq_bot_iff_forall_adj_liesOnCycle]

/-- Every acyclic digraph `D` is canonically isomorphic to its own condensation `D.condensation`. -/
noncomputable def sccCondensationIsoSelfOfIsAcyclic {D : Digraph V} (hD : D.IsAcyclic) :
    D.Iso D.condensation where
  toEquiv := Equiv.ofBijective (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩)
    ⟨fun u v heq ↦
      have h := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp heq
      hD.eq_of_reflTransGen h.1 h.2,
     @Quiver.StronglyConnectedComponent.mk_surjective V ⟨D.AdjHom⟩⟩
  map_rel_iff' := by
    intro u v
    change D.condensation.Adj
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ u)
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) ↔ D.Adj u v
    rw [Digraph.condensation_adj]
    constructor
    · rintro ⟨_, x, y, hx, hy, hxy⟩
      have hxu : x = u :=
        have h := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hx
        hD.eq_of_reflTransGen h.1 h.2
      have hyv : y = v :=
        have h := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp hy
        hD.eq_of_reflTransGen h.1 h.2
      exact hxu ▸ hyv ▸ hxy
    · intro huv
      refine ⟨fun heq ↦ ?_, u, v, rfl, rfl, huv⟩
      have h := Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp heq
      exact hD.isLoopless.ne_of_adj huv (hD.eq_of_reflTransGen h.1 h.2)

/-- Forward action of `sccCondensationIsoSelfOfIsAcyclic` sends each vertex `v` to its strongly
connected component `[v]`. -/
@[simp, grind =]
theorem sccCondensationIsoSelfOfIsAcyclic_apply {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    sccCondensationIsoSelfOfIsAcyclic hD v =
      @Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v :=
  (rfl)

/-- Inverse action of `sccCondensationIsoSelfOfIsAcyclic` recovers `v` from its component `[v]`. -/
@[simp, grind =]
theorem sccCondensationIsoSelfOfIsAcyclic_symm_mk {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    (sccCondensationIsoSelfOfIsAcyclic hD).symm
        (@Quiver.StronglyConnectedComponent.mk V ⟨D.AdjHom⟩ v) = v := by
  simpa only [sccCondensationIsoSelfOfIsAcyclic_apply] using
    (sccCondensationIsoSelfOfIsAcyclic hD).symm_apply_apply v

end CondensationDAG

/-! ### 3. Arc-Reversed Menger Separator and Connectivity Duality -/

section MengerArcReverseDuality

variable {V : Type*}

/-- A finite vertex set `X` is an `s`-`t` vertex separator in `D` if and only if `X` is a `t`-`s`
vertex separator in `D.reverse`. -/
theorem isVertexSeparator_reverse_iff {D : Digraph V} {X : Finset V} {s t : V} :
    (t ∉ X ∧ s ∉ X ∧ ¬ TauCeti.ReachableAvoiding D.reverse.AdjHom (X : Set V) t s) ↔
      (s ∉ X ∧ t ∉ X ∧ ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t) := by
  rw [reachableAvoiding_reverse_iff]
  tauto

/-- Families of `k` internally disjoint directed paths from `t` to `s` in `D.reverse` correspond
bijectively to families of `k` internally disjoint directed paths from `s` to `t` in `D`. -/
theorem exists_internallyDisjoint_paths_reverse_iff {D : Digraph V} {s t : V} (k : ℕ) :
    (∃ P : Fin k → TauCeti.ArrowWalk D.reverse.AdjHom t s,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ↔
      (∃ P : Fin k → TauCeti.ArrowWalk D.AdjHom s t,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) := by
  constructor
  · rintro ⟨Q, hpath, hdisj⟩
    refine ⟨fun i ↦ (arrowWalkReverseEquiv D s t).symm (Q i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · rw [← isPath_arrowWalkReverse_iff, ← arrowWalkReverseEquiv_apply, Equiv.apply_symm_apply]
      exact hpath i
    · dsimp only
      rw [← internallyDisjoint_arrowWalkReverse_iff, ← arrowWalkReverseEquiv_apply,
        ← arrowWalkReverseEquiv_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact hdisj hij
  · rintro ⟨P, hpath, hdisj⟩
    refine ⟨fun i ↦ arrowWalkReverseEquiv D s t (P i), fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa only [arrowWalkReverseEquiv_apply, isPath_arrowWalkReverse_iff] using hpath i
    · simpa only [arrowWalkReverseEquiv_apply, internallyDisjoint_arrowWalkReverse_iff] using
        hdisj hij

/-- **Arc-reversed Menger separator duality**: on a finite digraph `D`, every vertex set `X` of
cardinality `< k` avoiding `s` and `t` leaves `t` reachable from `s` in `D` if and only if there
exist `k` pairwise internally disjoint directed paths from `t` to `s` in the converse digraph
`D.reverse`. -/
theorem menger_arcReverse_duality [Finite V] (D : Digraph V) {s t : V} (k : ℕ) :
    (∀ X : Finset V, s ∉ X → t ∉ X → #X < k →
        TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t) ↔
      ∃ P : Fin k → TauCeti.ArrowWalk D.reverse.AdjHom t s,
        (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  rw [Digraph.forall_reachableAvoiding_iff_exists_paths,
    ← exists_internallyDisjoint_paths_reverse_iff]

/-- **Simultaneous dual Menger min-cut / max-path witness**: for non-adjacent distinct vertices
`s ≠ t` in a finite digraph `D`, a single minimum vertex separator `X` of cardinality `k` separates
`s` from `t` in `D` and `t` from `s` in `D.reverse`, matched simultaneously by `k` internally
disjoint directed paths in `D` and their `k` reversed paths in `D.reverse`. -/
theorem menger_arcReverse_minSeparator_maxPaths [Finite V] (D : Digraph V) {s t : V}
    (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    ∃ (k : ℕ) (P : Fin k → TauCeti.ArrowWalk D.AdjHom s t)
      (Q : Fin k → TauCeti.ArrowWalk D.reverse.AdjHom t s) (X : Finset V),
      Injective P ∧ Injective Q ∧
        (∀ i, (P i).IsPath) ∧ (∀ i, (Q i).IsPath) ∧
        (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
        (Pairwise fun i j ↦ (Q i).InternallyDisjoint (Q j)) ∧
        s ∉ X ∧ t ∉ X ∧
        ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t ∧
        ¬ TauCeti.ReachableAvoiding D.reverse.AdjHom (X : Set V) t s ∧
        #X = k := by
  obtain ⟨k, P, X, hPinj, hPpath, hPdisj, hsX, htX, hsep, hcard⟩ :=
    Digraph.exists_paths_vertexSeparator_card_eq (D := D) hst hadj
  refine ⟨k, P, fun i ↦ arrowWalkReverseEquiv D s t (P i), X,
    hPinj, (arrowWalkReverseEquiv D s t).injective.comp hPinj,
    hPpath,
    fun i ↦ by simpa only [arrowWalkReverseEquiv_apply, isPath_arrowWalkReverse_iff] using hPpath i,
    hPdisj,
    fun i j hij ↦ by
      simpa only [arrowWalkReverseEquiv_apply, internallyDisjoint_arrowWalkReverse_iff] using
        hPdisj hij,
    hsX, htX, hsep, fun hrev ↦ hsep (reachableAvoiding_reverse_iff.mp hrev), hcard⟩

/-- **Capacitated arc-reversed Menger duality**: for vertex capacities `c : V → ℕ` and non-adjacent
distinct `s ≠ t` in a finite digraph `D`, there exist `k` directed paths from `t` to `s` in
`D.reverse` respecting `c` on internal vertices and an `s`-`t` vertex separator `X` in `D` with
`∑ v ∈ X, c v = k`. -/
theorem menger_arcReverse_capacitated_duality [Finite V] [DecidableEq V] (D : Digraph V)
    (c : V → ℕ) {s t : V} (hst : s ≠ t) (hadj : ¬ D.Adj s t) :
    ∃ (k : ℕ) (Q : Fin k → TauCeti.ArrowWalk D.reverse.AdjHom t s) (X : Finset V),
      (∀ i, (Q i).IsPath) ∧
        (∀ v, v ≠ t → v ≠ s → #{i | v ∈ (Q i).vertices} ≤ c v) ∧
        s ∉ X ∧ t ∉ X ∧
        ¬ TauCeti.ReachableAvoiding D.AdjHom (X : Set V) s t ∧
        ∑ v ∈ X, c v = k := by
  obtain ⟨k, P, X, hPpath, hPcap, hsX, htX, hsep, hsum⟩ :=
    Digraph.exists_paths_vertexSeparator_sum_eq (D := D) c hst hadj
  refine ⟨k, fun i ↦ arrowWalkReverseEquiv D s t (P i), X,
    fun i ↦ by simpa only [arrowWalkReverseEquiv_apply, isPath_arrowWalkReverse_iff] using hPpath i,
    fun v hvt hvs ↦ ?_, hsX, htX, hsep, hsum⟩
  have hset : Finset.filter (fun i ↦ v ∈ (arrowWalkReverseEquiv D s t (P i)).vertices) Finset.univ =
      Finset.filter (fun i ↦ v ∈ (P i).vertices) Finset.univ := by
    ext i
    simp [vertices_arrowWalkReverse]
  rw [hset]
  exact hPcap v hvs hvt

private def sigmaAdjHomReverseEquiv (D : Digraph V) :
    (Σ u v : V, D.AdjHom u v) ≃ (Σ u v : V, D.reverse.AdjHom u v) where
  toFun a := ⟨a.2.1, a.1, ⟨a.2.2.down⟩⟩
  invFun a := ⟨a.2.1, a.1, ⟨a.2.2.down⟩⟩
  left_inv := fun ⟨_, _, ⟨_⟩⟩ ↦ rfl
  right_inv := fun ⟨_, _, ⟨_⟩⟩ ↦ rfl

private theorem deleteArrows_reverse_eq (D : Digraph V)
    (F : Set (Σ u v : V, D.reverse.AdjHom u v)) :
    D.reverse.deleteArrows F =
      (D.deleteArrows ((sigmaAdjHomReverseEquiv D) ⁻¹' F)).reverse := by
  ext u v
  simp only [Digraph.reverse_adj, Digraph.deleteArrows_adj, Set.mem_preimage]
  exact ⟨fun ⟨⟨hvu⟩, hnot⟩ ↦ ⟨⟨hvu⟩, hnot⟩, fun ⟨⟨hvu⟩, hnot⟩ ↦ ⟨⟨hvu⟩, hnot⟩⟩

/-- `k`-arc reachability from `t` to `s` in `D.reverse` is equivalent to `k`-arc reachability from
`s` to `t` in `D`. -/
@[scoped simp]
theorem isArcReachable_reverse_iff {D : Digraph V} {k : ℕ} {s t : V} :
    TauCeti.IsArcReachable D.reverse.AdjHom k t s ↔ TauCeti.IsArcReachable D.AdjHom k s t := by
  classical
  rw [Digraph.isArcReachable_iff, Digraph.isArcReachable_iff]
  constructor
  · intro h F hF
    let F' : Finset (Σ u v : V, D.reverse.AdjHom u v) :=
      F.map (sigmaAdjHomReverseEquiv D).toEmbedding
    have hreach := h F' (by simpa [F'] using hF)
    rw [deleteArrows_reverse_eq, Digraph.reflTransGen_reverse_iff] at hreach
    have hpre : (sigmaAdjHomReverseEquiv D) ⁻¹' (F' : Set _) = (F : Set _) := by
      ext a
      simp [F']
    rwa [hpre] at hreach
  · intro h F hF
    let F' : Finset (Σ u v : V, D.AdjHom u v) :=
      F.map (sigmaAdjHomReverseEquiv D).symm.toEmbedding
    have hreach := h F' (by simpa [F'] using hF)
    rw [deleteArrows_reverse_eq, Digraph.reflTransGen_reverse_iff]
    have hpre : (sigmaAdjHomReverseEquiv D) ⁻¹' (F : Set _) = (F' : Set _) := by
      ext a
      simp only [Set.mem_preimage, Finset.mem_coe, F', Finset.mem_map, Equiv.coe_toEmbedding]
      exact ⟨fun ha ↦ ⟨sigmaAdjHomReverseEquiv D a, ha,
          (sigmaAdjHomReverseEquiv D).symm_apply_apply a⟩,
        fun ⟨b, hb, hba⟩ ↦ by rw [← hba, Equiv.apply_symm_apply]; exact hb⟩
    rwa [hpre]

private lemma isArcStrong_of_reverse {D : Digraph V} {k : ℕ}
    (h : TauCeti.IsArcStrong D.reverse.AdjHom k) : TauCeti.IsArcStrong D.AdjHom k := by
  rw [Digraph.isArcStrong_iff]
  intro F hF s t
  have hreach : TauCeti.IsArcReachable D.AdjHom k s t :=
    isArcReachable_reverse_iff.mp ((Digraph.isArcReachable_iff).mpr fun F' hF' ↦
      (Digraph.isArcStrong_iff.mp h) F' hF' t s)
  exact (Digraph.isArcReachable_iff.mp hreach) F hF

/-- `k`-arc strong connectivity is invariant under global arc reversal `D ↦ D.reverse`. -/
@[scoped simp]
theorem isArcStrong_reverse_iff {D : Digraph V} {k : ℕ} :
    TauCeti.IsArcStrong D.reverse.AdjHom k ↔ TauCeti.IsArcStrong D.AdjHom k :=
  ⟨isArcStrong_of_reverse, fun h ↦ isArcStrong_of_reverse (D := D.reverse) (by simpa using h)⟩

/-- `k`-vertex strong connectivity is invariant under global arc reversal `D ↦ D.reverse`. -/
@[scoped simp]
theorem isVertexStrong_reverse_iff {D : Digraph V} {k : ℕ} :
    TauCeti.IsVertexStrong D.reverse.AdjHom k ↔ TauCeti.IsVertexStrong D.AdjHom k := by
  rw [Digraph.isVertexStrong_iff, Digraph.isVertexStrong_iff]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun X hX s t ↦ ?_⟩
    have hr := h X hX t s
    rw [← Digraph.reverse_induce, Digraph.reflTransGen_reverse_iff] at hr
    exact hr
  · rintro ⟨hk, h⟩
    refine ⟨hk, fun X hX s t ↦ ?_⟩
    rw [← Digraph.reverse_induce, Digraph.reflTransGen_reverse_iff]
    exact h X hX t s

end MengerArcReverseDuality

/-! ### 4. Rédei's Theorem and Tournament Hamiltonian ArrowWalks -/

section TournamentHamiltonianWalks

variable {V : Type*}

/-- A directed walk `p : TauCeti.ArrowWalk D.AdjHom s t` in a digraph `D` is a
*Hamiltonian arrow walk* (directed Hamiltonian path) if it is a simple path visiting every vertex
of `V`. -/
def IsHamiltonianArrowWalk {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) : Prop :=
  p.IsPath ∧ ∀ v : V, v ∈ p.vertices

/-- Characterization of `IsHamiltonianArrowWalk` by path simplicity and vertex coverage. -/
@[grind =]
theorem isHamiltonianArrowWalk_iff {D : Digraph V} {s t : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} :
    IsHamiltonianArrowWalk p ↔ p.IsPath ∧ ∀ v : V, v ∈ p.vertices :=
  Iff.rfl

/-- Every Hamiltonian arrow walk is a simple directed path (`ArrowWalk.IsPath`). -/
theorem IsHamiltonianArrowWalk.isPath {D : Digraph V} {s t : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : IsHamiltonianArrowWalk p) : p.IsPath :=
  hp.1

/-- Every vertex of `V` appears in the vertex sequence of a Hamiltonian arrow walk. -/
theorem IsHamiltonianArrowWalk.mem_vertices {D : Digraph V} {s t : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : IsHamiltonianArrowWalk p) (v : V) :
    v ∈ p.vertices :=
  hp.2 v

/-- The vertex list of a Hamiltonian arrow walk has no duplicates. -/
theorem IsHamiltonianArrowWalk.vertices_nodup {D : Digraph V} {s t : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : IsHamiltonianArrowWalk p) : p.vertices.Nodup :=
  (TauCeti.ArrowWalk.isPath_def p).mp hp.1

/-- The empty walk `ArrowWalk.nil v` is Hamiltonian if and only if `V` is a subsingleton. -/
@[simp]
theorem isHamiltonianArrowWalk_nil_iff {D : Digraph V} {v : V} :
    IsHamiltonianArrowWalk (TauCeti.ArrowWalk.nil v : TauCeti.ArrowWalk D.AdjHom v v) ↔
      Subsingleton V := by
  rw [isHamiltonianArrowWalk_iff]
  constructor
  · rintro ⟨_, hall⟩
    exact ⟨fun a b ↦ by
      have ha : a = v := by simpa using hall a
      have hb : b = v := by simpa using hall b
      exact ha.trans hb.symm⟩
  · intro _
    exact ⟨TauCeti.ArrowWalk.isPath_nil v, fun w ↦ by
      rw [Subsingleton.elim w v]
      simp⟩

/-- Every Hamiltonian arrow walk on a finite vertex type `V` has length `Fintype.card V - 1`
(equivalently, `p.length + 1 = Fintype.card V`). -/
theorem IsHamiltonianArrowWalk.length_add_one [Fintype V] {D : Digraph V} {s t : V}
    {p : TauCeti.ArrowWalk D.AdjHom s t} (hp : IsHamiltonianArrowWalk p) :
    p.length + 1 = Fintype.card V := by
  classical
  have hnod : p.vertices.Nodup := hp.vertices_nodup
  have hlen_v : p.vertices.length = p.length + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
      TauCeti.ArrowWalk.length_arrows]
  have hfin : p.vertices.toFinset = Finset.univ := by
    ext v
    simp [hp.mem_vertices v]
  have hcard : p.vertices.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnod, hfin, Finset.card_univ]
  omega

/-- Reversing an arrow walk preserves and reflects the Hamiltonian path property. -/
theorem isHamiltonianArrowWalk_reverse_iff {D : Digraph V} {s t : V}
    (p : TauCeti.ArrowWalk D.AdjHom s t) :
    IsHamiltonianArrowWalk (arrowWalkReverseEquiv D s t p) ↔ IsHamiltonianArrowWalk p := by
  simp only [isHamiltonianArrowWalk_iff, arrowWalkReverseEquiv_apply, isPath_arrowWalkReverse_iff,
    vertices_arrowWalkReverse, List.mem_reverse]

/-- **Rédei's theorem for finite tournaments**: every tournament `D` on a finite nonempty vertex
type `V` admits a directed Hamiltonian arrow walk `p : TauCeti.ArrowWalk D.AdjHom s t` of length
`Fintype.card V - 1`. -/
theorem tournament_exists_hamiltonianArrowWalk [Fintype V] [Nonempty V] {D : Digraph V}
    (hD : D.IsTournament) :
    ∃ (s t : V) (p : TauCeti.ArrowWalk D.AdjHom s t),
      IsHamiltonianArrowWalk p ∧ p.length + 1 = Fintype.card V := by
  obtain ⟨s, t, p, hpath, hmem, hlen⟩ := hD.exists_hamiltonian_path
  exact ⟨s, t, p, ⟨hpath, hmem⟩, hlen⟩

/-- In an acyclic tournament, any two Hamiltonian arrow walks visit the exact same vertex
sequence and therefore share the same start and end vertices. -/
theorem acyclic_tournament_unique_hamiltonian_vertices {D : Digraph V}
    (hT : D.IsTournament) (hA : D.IsAcyclic) {s₁ t₁ s₂ t₂ : V}
    {p₁ : TauCeti.ArrowWalk D.AdjHom s₁ t₁} {p₂ : TauCeti.ArrowWalk D.AdjHom s₂ t₂}
    (hp₁ : IsHamiltonianArrowWalk p₁) (hp₂ : IsHamiltonianArrowWalk p₂) :
    p₁.vertices = p₂.vertices ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have instTrans : IsTrans V D.Adj := hT.isTrans_iff_irrefl_transGen.mpr hA
  have hpw₁ : p₁.vertices.Pairwise D.Adj :=
    List.isChain_iff_pairwise.mp (Digraph.isChain_vertices p₁)
  have hpw₂ : p₂.vertices.Pairwise D.Adj :=
    List.isChain_iff_pairwise.mp (Digraph.isChain_vertices p₂)
  have hperm : p₁.vertices.Perm p₂.vertices :=
    (List.perm_ext_iff_of_nodup hp₁.vertices_nodup hp₂.vertices_nodup).mpr
      fun v ↦ ⟨fun _ ↦ hp₂.mem_vertices v, fun _ ↦ hp₁.mem_vertices v⟩
  have hv : p₁.vertices = p₂.vertices :=
    hperm.eq_of_pairwise (fun {a b} _ _ hab hba ↦ (hT.isOriented hab hba).elim) hpw₁ hpw₂
  have hs : s₁ = s₂ := by
    have h1 := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p₁
    have h2 := TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows p₂
    rw [h1, h2] at hv
    exact (List.cons.inj hv).1
  have ht : t₁ = t₂ := by
    have h1 : p₁.vertices.getLast? = some t₁ := p₁.vertices_getLast?
    have h2 : p₂.vertices.getLast? = some t₂ := p₂.vertices_getLast?
    rw [hv, h2] at h1
    exact Option.some.inj h1.symm
  exact ⟨hv, hs, ht⟩

private lemma topologicalOrder_comp_strictMono [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) {τ₁ τ₂ : V ≃ Fin (Fintype.card V)}
    (hτ₁ : IsTopologicalOrder D τ₁) (hτ₂ : IsTopologicalOrder D τ₂) :
    StrictMono (τ₁.symm.trans τ₂) := by
  intro i j hij
  have hne : τ₁.symm i ≠ τ₁.symm j := fun h ↦ hij.ne (τ₁.symm.injective h)
  have hdisj : D.Adj (τ₁.symm i) (τ₁.symm j) ∨ D.Adj (τ₁.symm j) (τ₁.symm i) :=
    hT.adj_or_adj hne
  rcases hdisj with hadj | hadj
  · exact hτ₂ hadj
  · have hji : j < i := by simpa using hτ₁ hadj
    exact (hij.asymm hji).elim

private lemma strictMono_fin_self_le {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f)
    (i : Fin n) : i ≤ f i := by
  rcases i with ⟨k, hk⟩
  induction k with
  | zero => exact Fin.mk_le_mk.mpr (Nat.zero_le _)
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have h1 : (⟨k, hk'⟩ : Fin n) ≤ f ⟨k, hk'⟩ := ih hk'
    have h2 : f ⟨k, hk'⟩ < f ⟨k + 1, hk⟩ := hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    exact Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2))

/-- Any two topological orderings of a finite tournament coincide. -/
theorem acyclic_tournament_unique_topologicalOrder [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) {σ₁ σ₂ : V ≃ Fin (Fintype.card V)}
    (h₁ : IsTopologicalOrder D σ₁) (h₂ : IsTopologicalOrder D σ₂) :
    σ₁ = σ₂ := by
  -- Step 1: Completeness of `D` makes both `σ₂ ∘ σ₁⁻¹` and `σ₁ ∘ σ₂⁻¹` strictly monotone on `Fin`.
  have h12 : StrictMono (σ₁.symm.trans σ₂) := topologicalOrder_comp_strictMono hT h₁ h₂
  have h21 : StrictMono (σ₂.symm.trans σ₁) := topologicalOrder_comp_strictMono hT h₂ h₁
  -- Step 2: Every strictly monotone self-map of `Fin n` is inflationary, forcing `σ₁ = σ₂`.
  ext v
  have ha : σ₁ v ≤ σ₂ v := by simpa using strictMono_fin_self_le h12 (σ₁ v)
  have hb : σ₂ v ≤ σ₁ v := by simpa using strictMono_fin_self_le h21 (σ₂ v)
  exact le_antisymm ha hb

/-- Every finite acyclic tournament admits a unique topological ordering. -/
theorem existsUnique_topologicalOrder_of_acyclic_tournament [Fintype V] {D : Digraph V}
    (hT : D.IsTournament) (hA : D.IsAcyclic) :
    ∃! σ : V ≃ Fin (Fintype.card V), IsTopologicalOrder D σ := by
  obtain ⟨σ, hσ⟩ := isAcyclic_iff_exists_topologicalOrder.mp hA
  exact ⟨σ, hσ, fun τ hτ ↦ (acyclic_tournament_unique_topologicalOrder hT hσ hτ).symm⟩

end TournamentHamiltonianWalks

/-! ### 5. Concrete Non-Vacuity Examples -/

section Examples

-- Concrete finite witness on `Fin 4` exercising nontrivial SCC condensation (`D.condensation ≠ ⊥`
-- and `D.condensation.IsAcyclic`) together with dual `k = 2` Menger vertex-separator and
-- reversed-path duality on a 4-vertex diamond digraph.
example :
    (∃ D : Digraph (Fin 4), D.condensation ≠ ⊥ ∧ D.condensation.IsAcyclic) ∧
      (∃ (E : Digraph (Fin 4)) (X : Finset (Fin 4)),
        (0 : Fin 4) ∉ X ∧ (3 : Fin 4) ∉ X ∧ #X = 2 ∧
          ¬ TauCeti.ReachableAvoiding E.AdjHom (X : Set (Fin 4)) 0 3 ∧
          ¬ TauCeti.ReachableAvoiding E.reverse.AdjHom (X : Set (Fin 4)) 3 0 ∧
          ∃ P : Fin 2 → TauCeti.ArrowWalk E.reverse.AdjHom 3 0,
            (∀ i, (P i).IsPath) ∧ Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) := by
  constructor
  · -- Step 1: Exhibit a 4-vertex digraph with two 2-cycles joined by `1 → 2`.
    let D : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)⟩
    refine ⟨D, ?_, Digraph.isAcyclic_condensation D⟩
    intro hbot
    have h12 : D.Adj 1 2 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hnot : ¬ ReflTransGen D.Adj 2 1 := by
      intro hr
      have hstay : ∀ ⦃x y : Fin 4⦄, ReflTransGen D.Adj x y → (x = 2 ∨ x = 3) → (y = 2 ∨ y = 3) := by
        intro x y hxy hx
        induction hxy with
        | refl => exact hx
        | tail _ hstep ih =>
          rcases ih with rfl | rfl <;>
            rcases hstep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
            first | exact Or.inl h | exact Or.inr h | exact absurd h (by decide)
      rcases hstay hr (Or.inl rfl) with h | h <;> exact absurd h (by decide)
    have hne : @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ 1 ≠
        @Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ 2 := by
      intro heq
      exact hnot ((Digraph.stronglyConnectedComponent_mk_eq_mk_iff.mp heq).2)
    have hadj : D.condensation.Adj
        (@Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ 1)
        (@Quiver.StronglyConnectedComponent.mk (Fin 4) ⟨D.AdjHom⟩ 2) :=
      (Digraph.condensation_adj D _ _).mpr ⟨hne, 1, 2, rfl, rfl, h12⟩
    rw [hbot] at hadj
    exact hadj
  · -- Step 2: Verify `X = {1, 2}` separates `0` from `3` in the 4-vertex diamond while two
    -- internally disjoint reversed paths run from `3` to `0` in `E.reverse`.
    let E : Digraph (Fin 4) :=
      ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 3) ∨ (u = 2 ∧ v = 3)⟩
    let X : Finset (Fin 4) := {1, 2}
    have hsep : ¬ TauCeti.ReachableAvoiding E.AdjHom (X : Set (Fin 4)) 0 3 := by
      let instQ : Quiver (Fin 4) := ⟨E.AdjHom⟩
      rw [TauCeti.reachableAvoiding_def]
      rintro ⟨p, hp⟩
      have hne03 : (0 : Fin 4) ≠ 3 := by decide
      have hlen : p.length ≠ 0 := fun h0 ↦ hne03 (Quiver.Path.eq_of_length_zero p h0)
      obtain ⟨w, e, r, hpeq, _⟩ := (Quiver.Path.length_ne_zero_iff_eq_comp p).mp hlen
      have hwmem : w ∈ p.vertices := by
        rw [hpeq]
        have hcomp : (((TauCeti.ArrowWalk.nil 0).cons e).comp r).vertices = 0 :: r.vertices :=
          TauCeti.ArrowWalk.vertices_nil_cons_comp (Q := E.AdjHom) e r
        have hrv : TauCeti.ArrowWalk.vertices (Q := E.AdjHom) r =
            w :: (TauCeti.ArrowWalk.arrows (Q := E.AdjHom) r).map (fun a ↦ a.2.1) :=
          TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows (Q := E.AdjHom) r
        change w ∈ (((TauCeti.ArrowWalk.nil 0).cons e).comp r).vertices
        rw [hcomp]
        change w ∈ 0 :: TauCeti.ArrowWalk.vertices (Q := E.AdjHom) r
        rw [hrv]
        exact List.mem_cons_of_mem 0 (List.mem_cons_self ..)
      rcases e.down with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩
      · exact hp 1 hwmem (by simp [X])
      · exact hp 2 hwmem (by simp [X])
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    have h31 : E.reverse.Adj 3 1 := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h10 : E.reverse.Adj 1 0 := Or.inl ⟨rfl, rfl⟩
    have h32 : E.reverse.Adj 3 2 := Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have h20 : E.reverse.Adj 2 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
    let q₀ : TauCeti.ArrowWalk E.reverse.AdjHom 3 0 :=
      ((TauCeti.ArrowWalk.nil 3).cons ⟨h31⟩).cons ⟨h10⟩
    let q₁ : TauCeti.ArrowWalk E.reverse.AdjHom 3 0 :=
      ((TauCeti.ArrowWalk.nil 3).cons ⟨h32⟩).cons ⟨h20⟩
    refine ⟨E, X, by decide, by decide, by decide, hsep,
      fun hr ↦ hsep (reachableAvoiding_reverse_iff.mp hr),
      fun i ↦ if i = 0 then q₀ else q₁, ?_, ?_⟩
    · intro i
      fin_cases i
      · rw [TauCeti.ArrowWalk.isPath_def]
        have hv : q₀.vertices = [3, 1, 0] := by simp [q₀]
        simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, hv]
        decide
      · rw [TauCeti.ArrowWalk.isPath_def]
        have hv : q₁.vertices = [3, 2, 0] := by simp [q₁]
        simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hv]
        decide
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Fin.mk_one, one_ne_zero,
          TauCeti.ArrowWalk.internallyDisjoint_def]
        intro v hv0 hv1
        have hv0' : v ∈ ([3, 1, 0] : List (Fin 4)) := by simpa [q₀] using hv0
        have hv1' : v ∈ ([3, 2, 0] : List (Fin 4)) := by simpa [q₁] using hv1
        fin_cases v <;> simp at hv0' hv1' ⊢
      · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Fin.zero_eta,
          TauCeti.ArrowWalk.internallyDisjoint_def]
        intro v hv1 hv0
        have hv1' : v ∈ ([3, 2, 0] : List (Fin 4)) := by simpa [q₁] using hv1
        have hv0' : v ∈ ([3, 1, 0] : List (Fin 4)) := by simpa [q₀] using hv0
        fin_cases v <;> simp at hv0' hv1' ⊢
      · exact (hij rfl).elim

-- Concrete finite witness on `Fin 3` exercising `IsTopologicalOrder` on an acyclic digraph and
-- `IsHamiltonianArrowWalk` on the cyclic tournament `Digraph.cycTournamentFinThree`.
example :
    (∃ (D : Digraph (Fin 3)) (σ : Fin 3 ≃ Fin (Fintype.card (Fin 3))),
        D ≠ ⊥ ∧ D.IsAcyclic ∧ IsTopologicalOrder D σ) ∧
      (∃ (s t : Fin 3) (p : TauCeti.ArrowWalk Digraph.cycTournamentFinThree.AdjHom s t),
        IsHamiltonianArrowWalk p ∧ p.length + 1 = 3 ∧
          ¬ Digraph.cycTournamentFinThree.IsAcyclic) := by
  constructor
  · let D : Digraph (Fin 3) := ⟨fun u v ↦ u < v⟩
    let σ : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := Equiv.refl (Fin 3)
    have htop : IsTopologicalOrder D σ := fun _ _ h ↦ h
    refine ⟨D, σ, ?_, htop.isAcyclic, htop⟩
    intro hbot
    have h01 : D.Adj 0 1 := by decide
    rw [hbot] at h01
    exact h01
  · obtain ⟨s, t, p, hham, hlen⟩ :=
      tournament_exists_hamiltonianArrowWalk Digraph.isTournament_cycTournamentFinThree
    refine ⟨s, t, p, hham, by simpa using hlen, ?_⟩
    intro hacyc
    exact Digraph.not_isTrans_cycTournamentFinThree
      (Digraph.isTournament_cycTournamentFinThree.isTrans_iff_irrefl_transGen.mpr hacyc)

end Examples

end Combinatorics.DigraphInterop

end PaperLib
