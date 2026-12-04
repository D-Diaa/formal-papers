/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.Eulerian
public import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Defs
public import TauCeti.Combinatorics.Graph.Serre.Multigraph

import PaperLib.Combinatorics.RigiditySymmetricFrameworks.GainGraph.Balanced

/-!
# Group-Labeled Immersions on Serre Graphs: Trails, Transitions, Shifting, and Transitivity

Foundational definitions and API for trails, circuits, transitions, single-vertex gain shifting,
Eulerian trail lifting, and group-labeled immersions on `TauCeti.SerreGraph`, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* Trails & circuits: `Path.edges`, `Path.vertices`, `Path.IsTrail`, `Path.IsCircuit`.
* Transitions & shifting: `IsTransitionAt`, `dartListTransitions`, `Path.internalTransitions`,
  `Path.circuitTransitions`, `shiftAt`, `circuitNotMemSwitchEquiv`.
* Group-labeled immersions: `GainImmersion`, `GainImmersion.accommodatingLabeling`,
  `GainImmersion.transitions`, `GainImmersion.usedEdge`, `GainImmersion.usedEdgeSet`,
  `GainImmersion.unusedGraph`, `GainImmersion.IsFull`, `GainImmersion.IsNearFullAt`,
  `GainImmersion.IsNearFull`, `GainImmersion.refl`, `GainImmersion.ofSwitchingEquiv`,
  `GainImmersion.ofSwitchingEquivLeft`, `GainImmersion.ofSwitchingEquivRight`,
  `GainImmersion.mapPath`, `GainImmersion.comp`.
* Predicates & witness graph: `HasGainImmersion`, `HasFullImmersion`, `HasNearFullImmersionAt`,
  `HasNearFullImmersion`, `doubleSegment`.

## Main results

* `Path.IsTrail.isReduced`, `Path.isTransitionAt_of_mem_internalTransitions`,
  `Path.circuitTransitions_nodup_of_isCircuit`,
  `Path.forall_isTransitionAt_of_mem_circuitTransitions`.
* `isSwitchingEquiv_iff_reflTransGen_shiftAt`, `pathGain_switchGain_eq`,
  `pathGain_switchGain_closed_eq_one_iff`, `pathGain_switchGain_mem_normal_iff`,
  `isSwitchingEquiv_pathGain_mem_normal_iff`, `pathGain_switchGain_mem_conj_iff`.
* `toGraph_inc_iff_exists_src`, `ncard_darts_src_eq_degree`, `isEven_toGraph_iff_even_ncard_src`,
  `exists_path_of_toGraph_walk`, `exists_eulerian_circuit_of_isEven`,
  `exists_eulerian_closed_trail_of_isEven`.
* `GainImmersion.mapE_isCircuit`, `GainImmersion.isCircuit_mapPath_of_eulerian`,
  `GainImmersion.exists_eulerian_circuit_mapPath`, `GainImmersion.isEven_unusedGraph`,
  `GainImmersion.isNearFullAt_iff_unique_nontrivial_component`,
  `GainImmersion.comp_isFull`, `GainImmersion.comp_isNearFullAt`.
* `HasGainImmersion.trans`, `HasFullImmersion.trans`, and `has{Gain,Full,NearFullAt,NearFull}*`
  switching congruences (`_congr_left`, `_congr_right`, `_congr`).
* `hasFullImmersion_segment_self`, `hasNearFullImmersionAt_segment_doubleSegment`,
  `not_hasFullImmersion_segment_doubleSegment`.

## References

* T. Zaslavsky, *Signed graphs*, Discrete Applied Mathematics **4** (1982), 47–74,
  `doi:10.1016/0166-218x(82)90033-6`.
* T. Zaslavsky, *Biased graphs. I. Bias, balance, and gains*, Journal of Combinatorial Theory,
  Series B **47** (1989), 32–52, `doi:10.1016/0095-8956(89)90063-4`.
* N. Robertson and P. Seymour, *Graph minors XXIII. Nash-Williams' immersion conjecture*,
  Journal of Combinatorial Theory, Series B **100** (2010), 181–205,
  `doi:10.1016/j.jctb.2009.07.003`.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics, vol. 173, Springer, Berlin,
  2017, `doi:10.1007/978-3-662-53622-3`, ISBN 978-3-662-53621-6.
* J.-P. Serre, *Trees*, Springer-Verlag, Berlin, 1980, `doi:10.1007/978-3-642-61856-7`.

## Tags

Serre graph, gain graph, group-labeled immersion, trail, transition, Eulerian circuit,
switching equivalence
-/

public section

universe u v u' v' u'' v'' w

namespace PaperLib.SerreGraph

open Set
open TauCeti (SerreGraph)
open TauCeti.SerreGraph
open scoped Graph Sym2

/-! ### Path edges, vertices, trails, and circuits -/

section TrailsCircuits
variable (G : SerreGraph.{u, v})

/-- The ordered list of undirected edges traversed by a directed Serre path `p`. -/
@[expose] def Path.edges {u v : G.V} (p : G.Path u v) : List G.Edge := (Path.darts G p).map G.edge
theorem Path.edges_def {u v : G.V} (p : G.Path u v) :
    Path.edges G p = (Path.darts G p).map G.edge := rfl
@[simp, grind =] theorem Path.edges_nil (u : G.V) :
    Path.edges G (.nil : G.Path u u) = [] := by simp [Path.edges]
@[simp, grind =] theorem Path.edges_cons {u v w : G.V} (p : G.Path u v) (e : Quiver.Hom v w) :
    Path.edges G (p.cons e) = Path.edges G p ++ [G.edge e.1] := by simp [Path.edges]
@[simp, grind =] theorem Path.edges_toPath {u v : G.V} (e : Quiver.Hom u v) :
    Path.edges G e.toPath = [G.edge e.1] := by simp [Path.edges]
@[simp, grind =] theorem Path.edges_comp {u v w : G.V} (p : G.Path u v) (q : G.Path v w) :
    Path.edges G (p.comp q) = Path.edges G p ++ Path.edges G q := by simp [Path.edges]
@[simp, grind =] theorem Path.edges_reverse {u v : G.V} (p : G.Path u v) :
    Path.edges G p.reverse = (Path.edges G p).reverse := by
  simp [Path.edges, List.map_map, Function.comp_def, List.map_reverse]
@[simp, grind =] theorem Path.edges_cast {u v u' v' : G.V} (hu : u = u') (hv : v = v')
    (p : G.Path u v) : Path.edges G (p.cast hu hv) = Path.edges G p := by subst hu hv; rfl
@[simp, grind =] theorem Path.length_edges {u v : G.V} (p : G.Path u v) :
    (Path.edges G p).length = p.length := by simp [Path.edges]
theorem Path.mem_edges_iff {u v : G.V} (p : G.Path u v) (e : G.Edge) :
    e ∈ Path.edges G p ↔ ∃ d ∈ Path.darts G p, G.edge d = e := by simp [Path.edges]
@[simp, grind =] theorem Path.edges_toWalk {u v : G.V} (p : G.Path u v) :
    (Path.toWalk G p).edges = Path.edges G p := by
  induction p with | nil => simp | cons p e ih => simp [ih]

/-- The ordered list of vertices visited by a Serre path `p`, starting at `u` and ending at `v`. -/
@[expose] def Path.vertices {u : G.V} : ∀ {v : G.V}, G.Path u v → List G.V
  | _, .nil => [u]
  | w, .cons p _ => Path.vertices p ++ [w]
@[simp, grind =] theorem Path.vertices_nil (u : G.V) :
    Path.vertices G (.nil : G.Path u u) = [u] := rfl
@[simp, grind =] theorem Path.vertices_cons {u v w : G.V} (p : G.Path u v) (e : Quiver.Hom v w) :
    Path.vertices G (p.cons e) = Path.vertices G p ++ [w] := rfl
@[simp, grind =] theorem Path.vertices_toPath {u v : G.V} (e : Quiver.Hom u v) :
    Path.vertices G e.toPath = [u, v] := rfl
@[simp, grind =] theorem Path.length_vertices {u v : G.V} (p : G.Path u v) :
    (Path.vertices G p).length = p.length + 1 := by
  induction p with | nil => rfl | cons p e ih => simp [ih]
@[simp, grind =] theorem Path.support_toWalk {u v : G.V} (p : G.Path u v) :
    (Path.toWalk G p).support = Path.vertices G p := by
  induction p with
  | nil => simp
  | cons p e ih => simp [Graph.Walk.support_append, Graph.IsLink.toWalk_eq_cons, ih]
@[simp, grind =] theorem Path.vertices_comp {u v w : G.V} (p : G.Path u v) (q : G.Path v w) :
    Path.vertices G (p.comp q) = Path.vertices G p ++ (Path.vertices G q).tail := by
  rw [← Path.support_toWalk, Path.toWalk_comp, Graph.Walk.support_append, Path.support_toWalk,
    Path.support_toWalk]
@[simp, grind =] theorem Path.vertices_cast {u v u' v' : G.V} (hu : u = u') (hv : v = v')
    (p : G.Path u v) : Path.vertices G (p.cast hu hv) = Path.vertices G p := by subst hu hv; rfl
@[simp] theorem Path.start_mem_vertices {u v : G.V} (p : G.Path u v) : u ∈ Path.vertices G p := by
  rw [← Path.support_toWalk]; exact (Path.toWalk G p).start_mem_support
@[simp] theorem Path.end_mem_vertices {u v : G.V} (p : G.Path u v) : v ∈ Path.vertices G p := by
  rw [← Path.support_toWalk]; exact (Path.toWalk G p).end_mem_support

/-- The source of any dart in `p` belongs to `Path.vertices G p`. -/
theorem Path.mem_vertices_of_mem_darts_src {u v : G.V} (p : G.Path u v) {d : G.E}
    (hd : d ∈ Path.darts G p) : G.src d ∈ Path.vertices G p := by
  induction p with
  | nil => simp at hd
  | cons p e ih =>
    rcases by simpa using hd with hd | rfl
    · exact List.mem_append_left _ (ih hd)
    · rw [e.2.1]; exact List.mem_append_left _ (Path.end_mem_vertices G p)

/-- The target of any dart in `p` belongs to `Path.vertices G p`. -/
theorem Path.mem_vertices_of_mem_darts_tgt {u v : G.V} (p : G.Path u v) {d : G.E}
    (hd : d ∈ Path.darts G p) : G.tgt d ∈ Path.vertices G p := by
  induction p with
  | nil => simp at hd
  | cons p e ih =>
    rcases by simpa using hd with hd | rfl
    · exact List.mem_append_left _ (ih hd)
    · rw [e.2.2]; simp

@[simp, grind =] theorem Path.vertices_reverse {u v : G.V} (p : G.Path u v) :
    Path.vertices G p.reverse = (Path.vertices G p).reverse := by
  induction p with
  | nil => rfl
  | @cons a b p e ih =>
    have hhead : (Path.vertices G p).reverse.head? = some a := by
      rw [List.head?_reverse]; cases p <;> simp
    rw [Quiver.Path.reverse, Path.vertices_comp, Path.vertices_toPath, ih, Path.vertices_cons,
      List.reverse_append, List.reverse_singleton]
    cases hr : (Path.vertices G p).reverse with
    | nil => simp [hr] at hhead
    | cons x xs => simp only [hr, List.head?_cons, Option.some.injEq] at hhead; subst hhead; simp

/-- A Serre path is a trail if its underlying undirected edges are pairwise distinct. -/
def Path.IsTrail {u v : G.V} (p : G.Path u v) : Prop := (Path.edges G p).Nodup
theorem Path.isTrail_def {u v : G.V} (p : G.Path u v) :
    Path.IsTrail G p ↔ (Path.edges G p).Nodup := Iff.rfl
@[simp] theorem Path.isTrail_nil (u : G.V) :
    Path.IsTrail G (.nil : G.Path u u) := by simp [Path.IsTrail]
@[simp] theorem Path.isTrail_toPath {u v : G.V} (e : Quiver.Hom u v) :
    Path.IsTrail G e.toPath := by simp [Path.IsTrail]
@[simp] theorem Path.isTrail_reverse_iff {u v : G.V} (p : G.Path u v) :
    Path.IsTrail G p.reverse ↔ Path.IsTrail G p := by simp [Path.IsTrail]
@[simp] theorem Path.isTrail_cast_iff {u v u' v' : G.V} (hu : u = u') (hv : v = v')
    (p : G.Path u v) : Path.IsTrail G (p.cast hu hv) ↔ Path.IsTrail G p := by subst hu hv; rfl
theorem Path.IsTrail.of_cast {u v u' v' : G.V} {hu : u = u'} {hv : v = v'} {p : G.Path u v}
    (h : Path.IsTrail G p) : Path.IsTrail G (p.cast hu hv) :=
  (Path.isTrail_cast_iff G hu hv p).mpr h
theorem Path.isTrail_comp_iff {u v w : G.V} (p : G.Path u v) (q : G.Path v w) :
    Path.IsTrail G (p.comp q) ↔
      Path.IsTrail G p ∧ Path.IsTrail G q ∧ List.Disjoint (Path.edges G p) (Path.edges G q) := by
  simp only [Path.IsTrail, Path.edges_comp, List.nodup_append, List.Disjoint]
  exact ⟨fun ⟨hp, hq, h⟩ ↦ ⟨hp, hq, fun a ha hb ↦ h a ha a hb rfl⟩,
    fun ⟨hp, hq, h⟩ ↦ ⟨hp, hq, fun a ha b hb hab ↦ h ha (hab ▸ hb)⟩⟩
theorem Path.IsTrail.of_comp_left {u v w : G.V} {p : G.Path u v} {q : G.Path v w}
    (h : Path.IsTrail G (p.comp q)) : Path.IsTrail G p := ((Path.isTrail_comp_iff G p q).mp h).1
theorem Path.IsTrail.of_comp_right {u v w : G.V} {p : G.Path u v} {q : G.Path v w}
    (h : Path.IsTrail G (p.comp q)) : Path.IsTrail G q := ((Path.isTrail_comp_iff G p q).mp h).2.1

/-- Every trail in a Serre graph is reduced (contains no immediate backtrack). -/
theorem Path.IsTrail.isReduced {u v : G.V} {p : G.Path u v} (h : Path.IsTrail G p) :
    Path.IsReduced G p := by
  induction p with
  | nil => exact Path.isReduced_nil G _
  | cons p e ih =>
    cases p with
    | nil => exact Path.isReduced_toPath G e
    | cons p f =>
      rw [Path.isTrail_def, Path.edges_cons, List.nodup_append] at h
      exact (Path.isReduced_cons_cons G p f e).mpr ⟨ih h.1, fun hrev ↦
        h.2.2 _ (by rw [Path.edges_cons, hrev, G.edge_rev]; simp) _ (List.mem_singleton_self _) rfl⟩

/-- A circuit in a Serre graph is a closed trail of length at least `1`. -/
def Path.IsCircuit {u : G.V} (p : G.Path u u) : Prop := Path.IsTrail G p ∧ 1 ≤ p.length
theorem Path.isCircuit_def {u : G.V} (p : G.Path u u) :
    Path.IsCircuit G p ↔ Path.IsTrail G p ∧ 1 ≤ p.length := Iff.rfl
@[simp] theorem Path.isCircuit_reverse_iff {u : G.V} (p : G.Path u u) :
    Path.IsCircuit G p.reverse ↔ Path.IsCircuit G p := by simp [Path.IsCircuit]
theorem Path.IsCircuit.isTrail {u : G.V} {p : G.Path u u} (h : Path.IsCircuit G p) :
    Path.IsTrail G p := h.1
theorem Path.IsCircuit.length_pos {u : G.V} {p : G.Path u u} (h : Path.IsCircuit G p) :
    0 < p.length := h.2
theorem Path.IsCircuit.edges_ne_nil {u : G.V} {p : G.Path u u} (h : Path.IsCircuit G p) :
    Path.edges G p ≠ [] := fun hemp ↦ by
  have := congrArg List.length hemp; rw [Path.length_edges, List.length_nil] at this
  have := h.2; omega

end TrailsCircuits

/-! ### Transitions on Serre graphs -/

section Transitions
variable (G : SerreGraph.{u, v})

/-- `t : Sym2 G.E` is a transition at `v` if it consists of two distinct darts starting at `v`. -/
def IsTransitionAt (v : G.V) (t : Sym2 G.E) : Prop :=
  ∃ d₁ d₂ : G.E, t = s(d₁, d₂) ∧ G.src d₁ = v ∧ G.src d₂ = v ∧ d₁ ≠ d₂
theorem isTransitionAt_def (v : G.V) (t : Sym2 G.E) : IsTransitionAt G v t ↔
    ∃ d₁ d₂ : G.E, t = s(d₁, d₂) ∧ G.src d₁ = v ∧ G.src d₂ = v ∧ d₁ ≠ d₂ := Iff.rfl

/-- Characterization of `IsTransitionAt` on an unordered pair `s(d₁, d₂)`. -/
theorem isTransitionAt_mk_iff (v : G.V) (d₁ d₂ : G.E) :
    IsTransitionAt G v s(d₁, d₂) ↔ G.src d₁ = v ∧ G.src d₂ = v ∧ d₁ ≠ d₂ := by
  refine ⟨fun ⟨a, b, h, ha, hb, hab⟩ ↦ ?_, fun ⟨h1, h2, hne⟩ ↦ ⟨d₁, d₂, rfl, h1, h2, hne⟩⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨ha, hb, hab⟩, ⟨hb, ha, hab.symm⟩]

/-- Consecutive transitions `[s(G.rev d₁, d₂), ..., s(G.rev dₙ₋₁, dₙ)]` of a list of darts. -/
@[expose] def dartListTransitions : List G.E → List (Sym2 G.E)
  | [] | [_] => []
  | d₁ :: d₂ :: ds => s(G.rev d₁, d₂) :: dartListTransitions (d₂ :: ds)
@[simp] theorem dartListTransitions_nil : dartListTransitions G [] = [] := rfl
@[simp] theorem dartListTransitions_singleton (d : G.E) : dartListTransitions G [d] = [] := rfl
@[simp] theorem dartListTransitions_cons_cons (d₁ d₂ : G.E) (ds : List G.E) :
    dartListTransitions G (d₁ :: d₂ :: ds) =
      s(G.rev d₁, d₂) :: dartListTransitions G (d₂ :: ds) := rfl
@[simp] theorem length_dartListTransitions (l : List G.E) :
    (dartListTransitions G l).length = l.length - 1 := by
  match l with
  | [] | [_] => rfl
  | _ :: d₂ :: ds => simp [dartListTransitions_cons_cons, length_dartListTransitions (d₂ :: ds)]

private theorem dartListTransitions_append (l₁ l₂ : List G.E) :
    dartListTransitions G (l₁ ++ l₂) = dartListTransitions G l₁ ++
      (match l₁.getLast?, l₂.head? with | some d₁, some d₂ => [s(G.rev d₁, d₂)] | _, _ => []) ++
      dartListTransitions G l₂ := by
  match l₁ with
  | [] => simp
  | [_] => cases l₂ <;> simp
  | _ :: b :: as =>
    have ih := dartListTransitions_append (b :: as) l₂
    simp only [List.cons_append, dartListTransitions_cons_cons, List.getLast?_cons_cons] at ih ⊢
    rw [ih]

theorem dartListTransitions_reverse_map_rev (l : List G.E) :
    dartListTransitions G (l.reverse.map G.rev) = (dartListTransitions G l).reverse := by
  match l with
  | [] | [_] => rfl
  | a :: b :: bs =>
    have ih := dartListTransitions_reverse_map_rev (b :: bs)
    rw [List.reverse_cons, List.map_append, List.map_singleton, dartListTransitions_append, ih,
      dartListTransitions_cons_cons, List.reverse_cons, dartListTransitions_singleton,
      List.append_nil, show (List.map G.rev (bs.reverse ++ [b])).getLast? = some (G.rev b) by simp]
    simp [Sym2.eq_swap]

private theorem getElem_dartListTransitions (l : List G.E) (i : ℕ)
    (hi : i < (dartListTransitions G l).length) :
    (dartListTransitions G l)[i] = s(G.rev (l[i]'(by rw [length_dartListTransitions] at hi; omega)),
      l[i + 1]'(by rw [length_dartListTransitions] at hi; omega)) := by
  match l with
  | [] | [_] => simp at hi
  | _ :: d₂ :: ds =>
    cases i with
    | zero => rfl
    | succ j => simpa using getElem_dartListTransitions (d₂ :: ds) j (by simpa using hi)

private theorem mem_dartListTransitions_iff (l : List G.E) (t : Sym2 G.E) :
    t ∈ dartListTransitions G l ↔
      ∃ (i : ℕ) (hi : i + 1 < l.length), t = s(G.rev (l[i]'(by omega)), l[i + 1]) := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi, h⟩ ↦ ⟨i, by rw [length_dartListTransitions] at hi; omega,
      h.symm.trans (getElem_dartListTransitions G l i hi)⟩,
    fun ⟨i, hi, h⟩ ↦ ⟨i, by rw [length_dartListTransitions]; omega,
      (getElem_dartListTransitions G l i (by rw [length_dartListTransitions]; omega)).trans h.symm⟩⟩

private theorem isChain_tgt_eq_src_darts {u v : G.V} (p : G.Path u v) :
    (Path.darts G p).IsChain fun d₁ d₂ ↦ G.tgt d₁ = G.src d₂ := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [Path.darts_cons, List.isChain_append]
    refine ⟨ih, by simp, fun d₁ hd₁ d₂ hd₂ ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hd₂
    rw [← hd₂, Path.tgt_eq_of_mem_getLast?_darts G p hd₁, e.2.1]

/-- The list of internal transitions of a Serre path `p`. -/
@[expose] def Path.internalTransitions {u v : G.V} (p : G.Path u v) : List (Sym2 G.E) :=
  dartListTransitions G (Path.darts G p)
theorem Path.internalTransitions_def {u v : G.V} (p : G.Path u v) :
    Path.internalTransitions G p = dartListTransitions G (Path.darts G p) := rfl
@[simp, grind =] theorem Path.length_internalTransitions {u v : G.V} (p : G.Path u v) :
    (Path.internalTransitions G p).length = p.length - 1 := by simp [Path.internalTransitions]
@[simp, grind =] theorem Path.internalTransitions_reverse {u v : G.V} (p : G.Path u v) :
    Path.internalTransitions G p.reverse = (Path.internalTransitions G p).reverse := by
  rw [Path.internalTransitions_def, Path.darts_reverse, dartListTransitions_reverse_map_rev]; rfl
theorem Path.mem_internalTransitions_reverse_iff {u v : G.V} (p : G.Path u v) (t : Sym2 G.E) :
    t ∈ Path.internalTransitions G p.reverse ↔ t ∈ Path.internalTransitions G p := by simp

/-- Internal transitions of `p.comp q`, including the junction transition. -/
theorem Path.internalTransitions_comp {u v w : G.V} (p : G.Path u v) (q : G.Path v w) :
    Path.internalTransitions G (p.comp q) = Path.internalTransitions G p ++
      (match (Path.darts G p).getLast?, (Path.darts G q).head? with
       | some d₁, some d₂ => [s(G.rev d₁, d₂)] | _, _ => []) ++ Path.internalTransitions G q := by
  rw [Path.internalTransitions_def, Path.darts_comp, dartListTransitions_append]; rfl

/-- Every internal transition of a reduced Serre path is a valid transition at a visited vertex. -/
theorem Path.isTransitionAt_of_mem_internalTransitions {u v : G.V} {p : G.Path u v}
    (hp : Path.IsReduced G p) {t : Sym2 G.E} (ht : t ∈ Path.internalTransitions G p) :
    ∃ w ∈ Path.vertices G p, IsTransitionAt G w t := by
  rw [Path.internalTransitions_def, mem_dartListTransitions_iff] at ht; obtain ⟨i, hi, rfl⟩ := ht
  have hchain := List.isChain_iff_getElem.mp (isChain_tgt_eq_src_darts G p) i hi
  have hred := List.isChain_iff_getElem.mp ((Path.isReduced_iff_isChain G p).mp hp) i hi
  refine ⟨G.src (Path.darts G p)[i + 1],
    Path.mem_vertices_of_mem_darts_src G p (List.getElem_mem hi), ?_⟩
  rw [isTransitionAt_mk_iff, G.src_rev]; exact ⟨hchain, rfl, hred.symm⟩

/-- All transitions of a closed path `p : G.Path u u`, prepending the wrap-around transition. -/
@[expose] def Path.circuitTransitions {u : G.V} (p : G.Path u u) : List (Sym2 G.E) :=
  match Path.darts G p with
  | [] => []
  | d₁ :: ds =>
      s(G.rev ((d₁ :: ds).getLast (List.cons_ne_nil _ _)), d₁) :: Path.internalTransitions G p
theorem Path.circuitTransitions_def {u : G.V} (p : G.Path u u) :
    Path.circuitTransitions G p = match Path.darts G p with
      | [] => []
      | d₁ :: ds => s(G.rev ((d₁ :: ds).getLast (List.cons_ne_nil _ _)), d₁) ::
          Path.internalTransitions G p := rfl

/-- Every internal transition of a closed path belongs to `Path.circuitTransitions`. -/
theorem Path.mem_circuitTransitions_of_mem_internalTransitions {u : G.V} {p : G.Path u u}
    {t : Sym2 G.E} (ht : t ∈ Path.internalTransitions G p) : t ∈ Path.circuitTransitions G p := by
  rw [Path.circuitTransitions_def]
  cases h : Path.darts G p with
  | nil => simp [Path.internalTransitions_def, h] at ht
  | cons d₁ ds => exact List.mem_cons_of_mem _ ht

/-- A nonempty closed path of length `n` has `n` circuit transitions. -/
theorem Path.length_circuitTransitions {u : G.V} (p : G.Path u u) (hp : 1 ≤ p.length) :
    (Path.circuitTransitions G p).length = p.length := by
  rw [Path.circuitTransitions_def]
  cases h : Path.darts G p with
  | nil => have := congrArg List.length h; rw [Path.length_darts, List.length_nil] at this; omega
  | cons d₁ ds => simp only [List.length_cons, Path.length_internalTransitions]; omega

@[simp] theorem Path.mem_circuitTransitions_reverse_iff {u : G.V} (p : G.Path u u)
    (t : Sym2 G.E) : t ∈ Path.circuitTransitions G p.reverse ↔ t ∈ Path.circuitTransitions G p := by
  rw [Path.circuitTransitions_def, Path.circuitTransitions_def]
  cases h : Path.darts G p with
  | nil => simp [show Path.darts G p.reverse = [] by rw [Path.darts_reverse, h]; rfl]
  | cons d₁ ds =>
    let dₙ := (d₁ :: ds).getLast (List.cons_ne_nil d₁ ds)
    have hrl : (d₁ :: ds).reverse.map G.rev =
        G.rev dₙ :: (d₁ :: ds).dropLast.reverse.map G.rev := by
      conv_lhs => rw [← List.dropLast_append_getLast (List.cons_ne_nil d₁ ds)]
      simp [dₙ]
    have hlast : (G.rev dₙ :: (d₁ :: ds).dropLast.reverse.map G.rev).getLast
        (List.cons_ne_nil _ _) = G.rev d₁ :=
      Option.some.inj <| (List.getLast?_eq_some_getLast _).symm.trans <| by
        rw [← hrl, List.getLast?_eq_some_getLast (by simp), List.getLast_map (by simp),
          List.getLast_reverse]; rfl
    rw [show Path.darts G p.reverse = _ by rw [Path.darts_reverse, h, hrl]]
    simp only [hlast, G.rev_rev, List.mem_cons, Path.mem_internalTransitions_reverse_iff,
      Sym2.eq_swap (a := d₁) (b := G.rev dₙ), dₙ]

private theorem index_eq_of_nodup_edges {l : List G.E} (hl : (l.map G.edge).Nodup)
    {a b : ℕ} (ha : a < l.length) (hb : b < l.length) (hab : G.edge l[a] = G.edge l[b]) :
    a = b := by
  have hnod := List.nodup_iff_injective_getElem.mp hl
  exact Fin.val_eq_of_eq (@hnod ⟨a, by simpa using ha⟩ ⟨b, by simpa using hb⟩ (by simpa using hab))

private theorem sym2_rev_pair_inj_of_nodup_edges {l : List G.E} (hl : (l.map G.edge).Nodup)
    {i j i' j' : ℕ} (hi : i < l.length) (hj : j < l.length) (hi' : i' < l.length)
    (hj' : j' < l.length) (heq : s(G.rev l[i], l[j]) = s(G.rev l[i'], l[j'])) :
    i = i' ∧ j = j' := by
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact ⟨index_eq_of_nodup_edges G hl hi hi' (by rw [← G.edge_rev l[i], h1, G.edge_rev]),
      index_eq_of_nodup_edges G hl hj hj' (congrArg G.edge h2)⟩
  · cases index_eq_of_nodup_edges G hl hi hj' (by rw [← G.edge_rev l[i], h1])
    exact absurd h1 (G.rev_ne _)

/-- All transitions in `Path.circuitTransitions G p` are pairwise distinct when `p` is a circuit. -/
theorem Path.circuitTransitions_nodup_of_isCircuit {u : G.V} {p : G.Path u u}
    (hp : Path.IsCircuit G p) : (Path.circuitTransitions G p).Nodup := by
  have hnod : ((Path.darts G p).map G.edge).Nodup := hp.isTrail
  have hnod_int : (Path.internalTransitions G p).Nodup := by
    rw [Path.internalTransitions_def, List.nodup_iff_injective_getElem]
    rintro ⟨i, hi⟩ ⟨j, hj⟩ heq; simp only at heq
    rw [getElem_dartListTransitions, getElem_dartListTransitions] at heq
    exact Fin.ext (sym2_rev_pair_inj_of_nodup_edges G hnod _ _ _ _ heq).1
  rw [Path.circuitTransitions_def]
  cases h : Path.darts G p with
  | nil => simp
  | cons d₁ ds =>
    rw [List.nodup_cons]; refine ⟨fun hmem ↦ ?_, hnod_int⟩
    rw [Path.internalTransitions_def, mem_dartListTransitions_iff] at hmem
    obtain ⟨i, hi, heq⟩ := hmem; have hlen : 0 < (Path.darts G p).length := by rw [h]; simp
    have hlast : (d₁ :: ds).getLast (List.cons_ne_nil d₁ ds) =
        (Path.darts G p)[(Path.darts G p).length - 1]'(by omega) := by
      simp [h, List.getLast_eq_getElem]
    rw [hlast, show d₁ = (Path.darts G p)[0]'hlen by simp [h]] at heq
    have := (sym2_rev_pair_inj_of_nodup_edges G hnod _ _ _ _ heq).1; omega

/-- Every circuit transition of a circuit `p` is a valid transition at a vertex visited by `p`. -/
theorem Path.forall_isTransitionAt_of_mem_circuitTransitions {u : G.V} {p : G.Path u u}
    (hp : Path.IsCircuit G p) :
    ∀ t ∈ Path.circuitTransitions G p, ∃ w ∈ Path.vertices G p, IsTransitionAt G w t := by
  intro t ht; rw [Path.circuitTransitions_def] at ht
  cases h : Path.darts G p with
  | nil => simp [h] at ht
  | cons d₁ ds =>
    rcases by simpa [h] using ht with rfl | ht
    · refine ⟨u, Path.start_mem_vertices G p, (isTransitionAt_mk_iff ..).mpr ?_⟩
      rw [G.src_rev]
      refine ⟨Path.tgt_eq_of_mem_getLast?_darts G p (by rw [h, List.getLast?_eq_some_getLast]; rfl),
        Path.src_eq_of_mem_head?_darts G p (by rw [h]; rfl), fun heq ↦ ?_⟩
      cases ds with
      | nil => exact G.rev_ne d₁ heq
      | cons d₂ ds' =>
        have hnod : ((d₁ :: d₂ :: ds').map G.edge).Nodup := by
          have := hp.isTrail; rw [Path.isTrail_def, Path.edges_def, h] at this; exact this
        have h0 := index_eq_of_nodup_edges G hnod (a := 0) (b := (d₁ :: d₂ :: ds').length - 1)
          (by simp) (by simp) (by
            rw [← List.getLast_eq_getElem (by simp), ← G.edge_rev ((d₁ :: d₂ :: ds').getLast _),
              heq]; rfl)
        simp only [List.length_cons] at h0; omega
    · exact Path.isTransitionAt_of_mem_internalTransitions G hp.isTrail.isReduced ht

end Transitions

/-! ### Single-vertex shifting and switching equivalence -/

section Shifting
variable (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]

/-- Shifting a dart labelling `γ : G.E → Γ` by `α : Γ` at vertex `x : G.V`. -/
@[expose] def shiftAt [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) : G.E → Γ :=
  G.switchGain γ (Function.update 1 x α⁻¹)
theorem shiftAt_def [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) :
    shiftAt G γ x α = G.switchGain γ (Function.update 1 x α⁻¹) := rfl
theorem shiftAt_eq_switchGain [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) :
    shiftAt G γ x α = G.switchGain γ (Function.update 1 x α⁻¹) := rfl
theorem isSwitchingEquiv_shiftAt [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) :
    G.IsSwitchingEquiv γ (shiftAt G γ x α) := G.isSwitchingEquiv_switchGain γ _
variable {G} in
theorem IsGainAssignment.shiftAt [DecidableEq G.V] {γ : G.E → Γ} (hγ : G.IsGainAssignment γ)
    (x : G.V) (α : Γ) : G.IsGainAssignment (shiftAt G γ x α) := hγ.switchGain _
theorem shiftAt_of_src_eq_of_tgt_ne [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) {e : G.E}
    (hs : G.src e = x) (ht : G.tgt e ≠ x) : shiftAt G γ x α e = α * γ e := by simp [shiftAt, hs, ht]
theorem shiftAt_of_src_ne_of_tgt_eq [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) {e : G.E}
    (hs : G.src e ≠ x) (ht : G.tgt e = x) :
    shiftAt G γ x α e = γ e * α⁻¹ := by simp [shiftAt, hs, ht]
theorem shiftAt_of_loop [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) {e : G.E}
    (hs : G.src e = x) (ht : G.tgt e = x) :
    shiftAt G γ x α e = α * γ e * α⁻¹ := by simp [shiftAt, hs, ht]
theorem shiftAt_of_ne_ne [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α : Γ) {e : G.E}
    (hs : G.src e ≠ x) (ht : G.tgt e ≠ x) : shiftAt G γ x α e = γ e := by simp [shiftAt, hs, ht]
@[simp, grind =] theorem shiftAt_one [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) :
    shiftAt G γ x 1 = γ := by
  rw [shiftAt_def, show Function.update (1 : G.V → Γ) x (1 : Γ)⁻¹ = 1 by
    ext v; by_cases hv : v = x <;> simp [hv], G.switchGain_one]
@[simp, grind =] theorem shiftAt_shiftAt [DecidableEq G.V] (γ : G.E → Γ) (x : G.V) (α β : Γ) :
    shiftAt G (shiftAt G γ x α) x β = shiftAt G γ x (β * α) := by
  rw [shiftAt_def, shiftAt_def, shiftAt_def, G.switchGain_switchGain]
  congr 1; ext v; by_cases hv : v = x <;> simp [hv, mul_inv_rev]

/-- On a finite-vertex Serre graph, switching equivalence is generated by `shiftAt`. -/
theorem isSwitchingEquiv_iff_reflTransGen_shiftAt [Finite G.V] [DecidableEq G.V]
    (γ₁ γ₂ : G.E → Γ) : G.IsSwitchingEquiv γ₁ γ₂ ↔
      Relation.ReflTransGen (fun a b ↦ ∃ x α, b = shiftAt G a x α) γ₁ γ₂ := by
  have _ : Fintype G.V := Fintype.ofFinite G.V; refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨η, rfl⟩
    suffices ∀ (s : Finset G.V) (φ : G.V → Γ), (∀ v ∉ s, φ v = 1) →
        Relation.ReflTransGen (fun a b ↦ ∃ x α, b = shiftAt G a x α) γ₁ (G.switchGain γ₁ φ) from
      this Finset.univ η (fun _ hv ↦ absurd (Finset.mem_univ _) hv)
    intro s; induction s using Finset.induction_on with
    | empty =>
      intro φ hφ
      rw [show φ = 1 from funext fun v ↦ hφ v (Finset.notMem_empty v), G.switchGain_one]
    | @insert x s _ ih =>
      intro φ hφ; let φ' : G.V → Γ := Function.update φ x 1
      have hφ' : ∀ v ∉ s, φ' v = 1 := fun v hv ↦ by
        by_cases hvx : v = x; · simp [φ', hvx]
        rw [show φ' v = φ v from Function.update_of_ne hvx _ _]; exact hφ v (by simp [hv, hvx])
      refine (ih φ' hφ').tail ⟨x, (φ x)⁻¹, ?_⟩
      rw [shiftAt_def, inv_inv, G.switchGain_switchGain]
      congr 1; ext v; by_cases hvx : v = x <;> simp [φ', hvx]
  · induction h with
    | refl => exact IsSwitchingEquiv.refl G γ₁
    | tail _ hstep ih =>
      rcases hstep with ⟨x, α, rfl⟩; exact ih.trans (isSwitchingEquiv_shiftAt G _ x α)

/-- Path gain under a switched labelling `G.switchGain γ η` conjugates at endpoints. -/
theorem pathGain_switchGain_eq (γ : G.E → Γ) (η : G.V → Γ) {u v : G.V} (p : G.Path u v) :
    G.pathGain (G.switchGain γ η) p = (η u)⁻¹ * G.pathGain γ p * η v := G.pathGain_switchGain γ η p

/-- Closed-path gain is `1` under `G.switchGain γ η` iff it is `1` under `γ`. -/
theorem pathGain_switchGain_closed_eq_one_iff (γ : G.E → Γ) (η : G.V → Γ) {x : G.V}
    (c : G.Path x x) : G.pathGain (G.switchGain γ η) c = 1 ↔ G.pathGain γ c = 1 := by
  rw [G.pathGain_switchGain_closed]
  exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun g ↦ η x * g * (η x)⁻¹) h,
    fun h ↦ by simp [h]⟩

/-- Membership of a closed-path gain in a normal subgroup is invariant under switching. -/
theorem pathGain_switchGain_mem_normal_iff (γ : G.E → Γ) (η : G.V → Γ)
    (N : _root_.Subgroup Γ) [N.Normal] {x : G.V} (c : G.Path x x) :
    G.pathGain (G.switchGain γ η) c ∈ N ↔ G.pathGain γ c ∈ N := by
  rw [G.pathGain_switchGain_closed]
  exact ⟨fun h ↦ by simpa [mul_assoc] using (‹N.Normal›.conj_mem _ h (η x)),
    fun h ↦ by simpa [mul_assoc] using (‹N.Normal›.conj_mem' _ h (η x))⟩

/-- Membership of a closed-path gain in a normal subgroup is invariant under `IsSwitchingEquiv`. -/
theorem isSwitchingEquiv_pathGain_mem_normal_iff {γ γ' : G.E → Γ}
    (hsw : G.IsSwitchingEquiv γ γ') (N : _root_.Subgroup Γ) [N.Normal] {x : G.V}
    (c : G.Path x x) : G.pathGain γ' c ∈ N ↔ G.pathGain γ c ∈ N := by
  rcases hsw with ⟨η, rfl⟩; exact pathGain_switchGain_mem_normal_iff G γ η N c

/-- Closed-path gain under `G.switchGain γ η` lies in `(η x)⁻¹ * H * η x` iff the original
gain lies in `H`. -/
theorem pathGain_switchGain_mem_conj_iff (γ : G.E → Γ) (η : G.V → Γ)
    (H : _root_.Subgroup Γ) {x : G.V} (c : G.Path x x) :
    G.pathGain (G.switchGain γ η) c ∈ H.map (MulAut.conj (η x)⁻¹).toMonoidHom ↔
      G.pathGain γ c ∈ H := by
  rw [Subgroup.mem_map_equiv]; erw [MulAut.conj_symm_apply]
  rw [G.pathGain_switchGain_closed]; simp [mul_assoc]

/-- Bijection between circuits based at `x` with gain outside `H` under `γ` and circuits based
at `x` with gain outside `(η x)⁻¹ * H * η x` under `G.switchGain γ η`. -/
@[expose] def circuitNotMemSwitchEquiv (γ : G.E → Γ) (η : G.V → Γ)
    (H : _root_.Subgroup Γ) (x : G.V) :
    {c : G.Path x x // Path.IsCircuit G c ∧ G.pathGain γ c ∉ H} ≃
      {c : G.Path x x // Path.IsCircuit G c ∧
        G.pathGain (G.switchGain γ η) c ∉ H.map (MulAut.conj (η x)⁻¹).toMonoidHom} :=
  Equiv.subtypeEquivRight fun c ↦
    and_congr_right fun _ ↦ not_congr (pathGain_switchGain_mem_conj_iff G γ η H c).symm

end Shifting

/-! ### Bridge to `G.toGraph`: incidence, degrees, and Eulerian trail lifting -/

section ToGraphBridge
variable (G : SerreGraph.{u, v})

/-- `e` is incident to `v` in `G.toGraph` iff some dart representing `e` has source `v`. -/
theorem toGraph_inc_iff_exists_src (e : G.Edge) (v : G.V) :
    G.toGraph.Inc e v ↔ ∃ d : G.E, G.edge d = e ∧ G.src d = v := by
  refine ⟨fun ⟨_, hlink⟩ ↦ ?_, fun ⟨d, he, hs⟩ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := G.exists_hom_of_toGraph_isLink hlink; exact ⟨f.1, hf, f.2.1⟩
  · subst he hs; exact ⟨G.tgt d, by simpa only [dart_val] using G.toGraph_isLink_edge (G.dart d)⟩

/-- On a finite-dart Serre graph, `{d : G.E | G.src d = v}.ncard = G.toGraph.degree v`. -/
theorem ncard_darts_src_eq_degree [Finite G.E] (v : G.V) :
    {d : G.E | G.src d = v}.ncard = G.toGraph.degree v := by
  classical
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Fintype G.E := Fintype.ofFinite G.E; have _ : Fintype G.Edge := Fintype.ofFinite _
  have _ : Finite E(G.toGraph) := inferInstance
  let D : Finset G.E := Finset.univ.filter fun d ↦ G.src d = v
  let I : Finset G.Edge := Finset.univ.filter fun e ↦ G.toGraph.Inc e v
  let L : Finset G.Edge := Finset.univ.filter fun e ↦ G.toGraph.IsLoopAt e v
  have hD : {d : G.E | G.src d = v}.ncard = D.card := by simp [← Set.ncard_coe_finset, D]
  have hI : (G.toGraph.incidenceSet v).ncard = I.card := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [I])
  have hL : (G.toGraph.loopSet v).ncard = L.card := by
    rw [← Set.ncard_coe_finset]; exact congrArg Set.ncard (Set.ext fun _ ↦ by simp [L])
  have hmaps : ∀ d ∈ D, G.edge d ∈ I := fun d hd ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (toGraph_inc_iff_exists_src G (G.edge d) v).mpr ⟨d, rfl, (Finset.mem_filter.mp hd).2⟩⟩
  rw [hD, G.toGraph.degree_eq_ncard_add_ncard_of_finite v, hI, hL,
    Finset.card_eq_sum_card_fiberwise (f := G.edge) hmaps]
  have hfib : ∀ e ∈ I, (D.filter fun d ↦ G.edge d = e).card = 1 + if e ∈ L then 1 else 0 := by
    intro e he
    obtain ⟨d₀, rfl, hd₀⟩ := (toGraph_inc_iff_exists_src G e v).mp (Finset.mem_filter.mp he).2
    by_cases hloop : G.edge d₀ ∈ L
    · have hlt : G.tgt d₀ = v := by
        have hlink := (Finset.mem_filter.mp hloop).2
        rw [Graph.IsLoopAt, G.toGraph_isLink, G.edgeEnds_edge, hd₀, Sym2.eq_iff] at hlink
        exact hlink.elim (fun h ↦ h.2) (fun h ↦ h.2)
      have hset : (D.filter fun d ↦ G.edge d = G.edge d₀) = {d₀, G.rev d₀} := by
        ext d; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, G.edge_eq_iff,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨And.right, by
          rintro (rfl | rfl); exacts [⟨hd₀, .inl rfl⟩, ⟨by rw [G.src_rev, hlt], .inr rfl⟩]⟩
      rw [hset, ite_eq_left_iff.mpr fun h ↦ absurd hloop h, Finset.card_pair (G.rev_ne d₀).symm]
    · have hne : G.tgt d₀ ≠ v := fun ht ↦ hloop <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [Graph.IsLoopAt, G.toGraph_isLink, G.edgeEnds_edge, hd₀, ht]⟩
      have hset : (D.filter fun d ↦ G.edge d = G.edge d₀) = {d₀} := by
        ext d; simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, G.edge_eq_iff,
          Finset.mem_singleton]
        exact ⟨fun ⟨hs, h⟩ ↦ h.elim id fun hr ↦ absurd (G.src_rev d₀ ▸ hr ▸ hs) hne,
          by rintro rfl; exact ⟨hd₀, .inl rfl⟩⟩
      rw [hset, ite_eq_right_iff.mpr fun h ↦ absurd h hloop, Finset.card_singleton]
  have hLI : L ⊆ I := fun e he ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.inc_left⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_ite_mem, Finset.inter_eq_right.mpr hLI, Finset.sum_const, smul_eq_mul, mul_one]

/-- A finite-dart Serre graph has even `G.toGraph` iff every vertex has evenly many
outgoing darts. -/
theorem isEven_toGraph_iff_even_ncard_src [Finite G.E] :
    G.toGraph.IsEven ↔ ∀ v : G.V, Even {d : G.E | G.src d = v}.ncard := by
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite E(G.toGraph) := inferInstance
  rw [G.toGraph.isEven_iff_forall_even_degree]
  simp only [G.vertexSet_toGraph, Set.mem_univ, true_implies, ncard_darts_src_eq_degree G]

/-- Every walk in `G.toGraph` lifts to a Serre path with the same edge list and vertex list. -/
theorem exists_path_of_toGraph_walk {u v : G.V} (w : G.toGraph.Walk u v) :
    ∃ p : G.Path u v, Path.edges G p = w.edges ∧ Path.vertices G p = w.support :=
  let ⟨p, hp⟩ := G.exists_path_toWalk w
  ⟨p, by rw [← Path.edges_toWalk, hp], by rw [← Path.support_toWalk, hp]⟩

private def liftWalkToActive :
    {u v : G.V} → G.toGraph.Walk u v → (G.toGraph.induce G.toGraph.activeVertexSet).Walk u v
  | _, _, .nil => .nil
  | _, _, .cons e h w =>
    .cons e ((Graph.induce_isLink ..).mpr ⟨h, Graph.mem_activeVertexSet_iff.mpr ⟨e, h.inc_left⟩,
      Graph.mem_activeVertexSet_iff.mpr ⟨e, h.inc_right⟩⟩) (liftWalkToActive w)

/-- Every finite-edge even active-connected Serre graph with at least one dart admits an Eulerian
circuit based at any active vertex `u`. -/
theorem exists_eulerian_circuit_of_isEven [Finite G.E] (heven : G.toGraph.IsEven)
    (hconn : G.toGraph.IsActiveConnected) [hne : Nonempty G.E] {u : G.V}
    (hu : u ∈ G.toGraph.activeVertexSet) :
    ∃ c : G.Path u u, Path.IsCircuit G c ∧ ∀ e : G.Edge, e ∈ Path.edges G c := by
  let A : Set G.V := G.toGraph.activeVertexSet; let H : Graph G.V G.Edge := G.toGraph.induce A
  have hVA : V(H) = A := by simp [H, A]
  have hA_fin : A.Finite := (Set.finite_range G.src).subset fun v hv ↦ by
    obtain ⟨e, he⟩ := Graph.mem_activeVertexSet_iff.mp hv
    obtain ⟨d, _, rfl⟩ := (toGraph_inc_iff_exists_src G e v).mp he; exact ⟨d, rfl⟩
  have _ : Finite V(H) := hVA ▸ hA_fin.to_subtype
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite E(H) := inferInstance
  have hH_link : ∀ e x y, H.IsLink e x y ↔ G.toGraph.IsLink e x y := fun e x y ↦ by
    simp only [H, Graph.induce_isLink, A, Graph.mem_activeVertexSet_iff]
    exact ⟨And.left, fun h ↦ ⟨h, ⟨e, h.inc_left⟩, ⟨e, h.inc_right⟩⟩⟩
  have hH_even : H.IsEven := (H.isEven_iff_forall_even_degree).mpr fun x _ ↦ by
    have hinc : H.incidenceSet x = G.toGraph.incidenceSet x :=
      Set.ext fun e ↦ by simp only [Graph.mem_incidenceSet, Graph.Inc, hH_link]
    have hloop : H.loopSet x = G.toGraph.loopSet x :=
      Set.ext fun e ↦ by simp only [Graph.mem_loopSet, Graph.IsLoopAt, hH_link]
    rw [H.degree_def, H.eDegree_def, hinc, hloop, ← G.toGraph.eDegree_def, ← G.toGraph.degree_def]
    exact ((G.toGraph.isEven_def.mp heven) x (by simp)).2
  have hH_conn : H.Connected := Graph.connected_iff_forall_reachable.mpr ⟨⟨u, hVA.symm ▸ hu⟩,
    fun x y hx hy ↦ by
      obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp
        (G.toGraph.isActiveConnected_def.mp hconn (hVA ▸ hx) (hVA ▸ hy))
      exact (liftWalkToActive G w).reachable hx⟩
  obtain ⟨wH, hwH⟩ :=
    (hH_conn.exists_isEulerianTrail_self_iff (u := u) (hVA.symm ▸ hu)).mpr hH_even
  obtain ⟨c, hce, _⟩ := exists_path_of_toGraph_walk G (wH.mapLe (G.toGraph.induce_le (by simp)))
  have hall : ∀ e : G.Edge, e ∈ Path.edges G c := fun e ↦ by
    obtain ⟨d, rfl⟩ := G.edge_surjective e; rw [hce, Graph.Walk.edges_mapLe_eq_edges]
    exact ((Graph.Walk.isEulerianTrail_def wH).mp hwH).2 ((hH_link _ _ _).mpr
      (by simpa only [dart_val] using G.toGraph_isLink_edge (G.dart d))).edge_mem
  have htrail : Path.IsTrail G c := by
    rw [Path.isTrail_def, hce, Graph.Walk.edges_mapLe_eq_edges]
    exact (Graph.Walk.isTrail_def wH).mp ((Graph.Walk.isEulerianTrail_def wH).mp hwH).1
  obtain ⟨d⟩ := hne; have hpos := List.length_pos_of_mem (hall (G.edge d))
  rw [Path.length_edges] at hpos; exact ⟨c, ⟨htrail, hpos⟩, hall⟩

/-- Every finite-edge even active-connected Serre graph admits a closed Eulerian trail at `u`,
allowing `G.E` to be empty. -/
theorem exists_eulerian_closed_trail_of_isEven [Finite G.E] (heven : G.toGraph.IsEven)
    (hconn : G.toGraph.IsActiveConnected) (u : G.V)
    (hu : Nonempty G.E → u ∈ G.toGraph.activeVertexSet) :
    ∃ c : G.Path u u, Path.IsTrail G c ∧ ∀ e : G.Edge, e ∈ Path.edges G c := by
  by_cases hne : Nonempty G.E
  · obtain ⟨c, hc, hall⟩ := exists_eulerian_circuit_of_isEven G heven hconn (hu hne)
    exact ⟨c, hc.isTrail, hall⟩
  · exact ⟨.nil, Path.isTrail_nil G u, fun e ↦ let ⟨d, _⟩ := G.edge_surjective e; absurd ⟨d⟩ hne⟩

end ToGraphBridge

/-! ### Group-labeled immersions, full/near-full immersions, and transitivity -/

section Immersions

private theorem cast_toPath_eq_toPath_cast {G : SerreGraph.{u, v}} {a b a' b' : G.V}
    (ha : a = a') (hb : b = b') (e : Quiver.Hom a b) :
    e.toPath.cast ha hb = (e.cast ha hb).toPath := by subst ha hb; rfl

/-- Auxiliary reversal compatibility for a single-dart path. -/
theorem dart_toPath_rev (G : SerreGraph.{u, v}) (e : G.E) :
    ((G.dart (G.rev e)).toPath).cast (G.src_rev e) (G.tgt_rev e) =
      ((G.dart e).toPath).reverse := by
  rw [show ((G.dart e).toPath).reverse = (Quiver.reverse (G.dart e)).toPath by
    simp [Quiver.Hom.toPath, Quiver.Path.reverse], cast_toPath_eq_toPath_cast]
  congr 1; apply Subtype.ext
  have hcast : ∀ {a b a' b' : G.V} (ha : a = a') (hb : b = b') (f : Quiver.Hom a b),
      (f.cast ha hb).1 = f.1 := by rintro _ _ _ _ rfl rfl _; rfl
  rw [hcast, G.dart_val, G.reverse_val, G.dart_val]

/-- A group-labeled immersion of `(H, γH)` into `(G, γG)` maps vertices injectively and darts to
nonempty, reversal-compatible, pairwise edge-disjoint trails whose gains under a switched
labelling match `γH`. -/
structure GainImmersion (H : SerreGraph.{u, v}) (G : SerreGraph.{u', v'})
    {Γ : Type w} [Group Γ] (γH : H.E → Γ) (γG : G.E → Γ) where
  /-- Injective map on branch vertices. -/
  mapV : H.V → G.V
  /-- Branch vertices are distinct. -/
  mapV_inj : Function.Injective mapV
  /-- Branch trail associated to each dart of `H`. -/
  mapE : ∀ e : H.E, G.Path (mapV (H.src e)) (mapV (H.tgt e))
  /-- Every branch trail has length at least `1`. -/
  mapE_nonempty : ∀ e : H.E, 1 ≤ (mapE e).length
  /-- Reversing a dart reverses its branch trail. -/
  mapE_rev : ∀ e : H.E,
    (mapE (H.rev e)).cast (congrArg mapV (H.src_rev e)) (congrArg mapV (H.tgt_rev e)) =
      (mapE e).reverse
  /-- Each branch walk is a trail (no repeated undirected edges). -/
  mapE_isTrail : ∀ e : H.E, Path.IsTrail G (mapE e)
  /-- Distinct undirected edges of `H` map to edge-disjoint branch trails in `G`. -/
  edge_disjoint : ∀ e₁ e₂ : H.E, H.edge e₁ ≠ H.edge e₂ →
    List.Disjoint (Path.edges G (mapE e₁)) (Path.edges G (mapE e₂))
  /-- Vertex potential witnessing the accommodating shifting of `γG`. -/
  potential : G.V → Γ
  /-- Branch-trail gains under the shifted labelling match `γH`. -/
  mapE_gain : ∀ e : H.E, G.pathGain (G.switchGain γG potential) (mapE e) = γH e

namespace GainImmersion

section BasicAPI
variable {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}} {Γ : Type w} [Group Γ]
variable {γH : H.E → Γ} {γG : G.E → Γ}

/-- The accommodating labelling `G.switchGain γG ι.potential` realizing `ι`'s branch-trail gains. -/
@[expose] def accommodatingLabeling (ι : GainImmersion H G γH γG) : G.E → Γ :=
  G.switchGain γG ι.potential
theorem accommodatingLabeling_def (ι : GainImmersion H G γH γG) :
    ι.accommodatingLabeling = G.switchGain γG ι.potential := rfl
@[grind =] theorem accommodatingLabeling_apply (ι : GainImmersion H G γH γG) (e : G.E) :
    ι.accommodatingLabeling e = (ι.potential (G.src e))⁻¹ * γG e * ι.potential (G.tgt e) := rfl
theorem isSwitchingEquiv_accommodatingLabeling (ι : GainImmersion H G γH γG) :
    G.IsSwitchingEquiv γG ι.accommodatingLabeling := G.isSwitchingEquiv_switchGain γG ι.potential
@[simp] theorem mapE_gain_accommodatingLabeling (ι : GainImmersion H G γH γG) (e : H.E) :
    G.pathGain ι.accommodatingLabeling (ι.mapE e) = γH e := ι.mapE_gain e
@[simp] theorem mapE_rev_edges (ι : GainImmersion H G γH γG) (e : H.E) :
    Path.edges G (ι.mapE (H.rev e)) = (Path.edges G (ι.mapE e)).reverse := by
  simpa using congrArg (Path.edges G) (ι.mapE_rev e)

/-- The branch trail of a loop dart `H.src e = H.tgt e` is a circuit in `G`. -/
theorem mapE_isCircuit (ι : GainImmersion H G γH γG) {e : H.E} (hloop : H.src e = H.tgt e) :
    Path.IsCircuit G ((ι.mapE e).cast rfl (congrArg ι.mapV hloop.symm)) :=
  ⟨(Path.isTrail_cast_iff G ..).mpr (ι.mapE_isTrail e), by
    rw [← Path.length_edges G, Path.edges_cast, Path.length_edges G]; exact ι.mapE_nonempty e⟩

/-- The set of unoriented internal transitions occurring along branch trails of `ι`. -/
@[expose] def transitions (ι : GainImmersion H G γH γG) : Set (Sym2 G.E) :=
  {t | ∃ d : H.E, t ∈ Path.internalTransitions G (ι.mapE d)}
theorem mem_transitions_iff (ι : GainImmersion H G γH γG) (t : Sym2 G.E) :
    t ∈ ι.transitions ↔ ∃ d : H.E, t ∈ Path.internalTransitions G (ι.mapE d) := Iff.rfl

/-- An edge `e : G.Edge` is used by `ι` if it lies on some branch trail `ι.mapE d`. -/
def usedEdge (ι : GainImmersion H G γH γG) (e : G.Edge) : Prop :=
  ∃ d : H.E, e ∈ Path.edges G (ι.mapE d)
theorem usedEdge_def (ι : GainImmersion H G γH γG) (e : G.Edge) :
    ι.usedEdge e ↔ ∃ d : H.E, e ∈ Path.edges G (ι.mapE d) := Iff.rfl
theorem usedEdge_iff (ι : GainImmersion H G γH γG) (e : G.Edge) :
    ι.usedEdge e ↔ ∃ d : H.E, e ∈ Path.edges G (ι.mapE d) := Iff.rfl

/-- The set of undirected edges of `G` used by `ι`. -/
@[expose] def usedEdgeSet (ι : GainImmersion H G γH γG) : Set G.Edge := {e : G.Edge | ι.usedEdge e}
theorem usedEdgeSet_def (ι : GainImmersion H G γH γG) :
    ι.usedEdgeSet = {e : G.Edge | ι.usedEdge e} := rfl
@[simp, grind =] theorem mem_usedEdgeSet_iff (ι : GainImmersion H G γH γG) (e : G.Edge) :
    e ∈ ι.usedEdgeSet ↔ ι.usedEdge e := Iff.rfl

/-- The spanning subgraph of `G.toGraph` obtained by deleting all edges used by `ι`. -/
@[expose] def unusedGraph (ι : GainImmersion H G γH γG) : Graph G.V G.Edge :=
  G.toGraph.deleteEdges ι.usedEdgeSet
theorem unusedGraph_def (ι : GainImmersion H G γH γG) :
    ι.unusedGraph = G.toGraph.deleteEdges ι.usedEdgeSet := rfl
@[simp] theorem vertexSet_unusedGraph (ι : GainImmersion H G γH γG) :
    V(ι.unusedGraph) = Set.univ := by simp [unusedGraph]
@[grind =] theorem unusedGraph_isLink_iff (ι : GainImmersion H G γH γG) (e : G.Edge) (u v : G.V) :
    ι.unusedGraph.IsLink e u v ↔ G.toGraph.IsLink e u v ∧ ¬ ι.usedEdge e := by simp [unusedGraph]

/-- `ι` is full if every undirected edge of `G` is used by some branch trail of `ι`. -/
def IsFull (ι : GainImmersion H G γH γG) : Prop := ∀ e : G.Edge, ι.usedEdge e
theorem isFull_def (ι : GainImmersion H G γH γG) : ι.IsFull ↔ ∀ e : G.Edge, ι.usedEdge e := Iff.rfl
theorem isFull_iff (ι : GainImmersion H G γH γG) : ι.IsFull ↔ ∀ e : G.Edge, ι.usedEdge e := Iff.rfl

/-- `ι` is `x`-near-full if every vertex incident to an unused edge is reachable from `ι.mapV x`
in `ι.unusedGraph`. -/
def IsNearFullAt (ι : GainImmersion H G γH γG) (x : H.V) : Prop :=
  ∀ e : G.Edge, ¬ ι.usedEdge e → ∀ v : G.V, G.toGraph.Inc e v →
    ι.unusedGraph.Reachable (ι.mapV x) v
theorem isNearFullAt_def (ι : GainImmersion H G γH γG) (x : H.V) :
    ι.IsNearFullAt x ↔ ∀ e : G.Edge, ¬ ι.usedEdge e → ∀ v : G.V, G.toGraph.Inc e v →
      ι.unusedGraph.Reachable (ι.mapV x) v := Iff.rfl
theorem isNearFullAt_iff (ι : GainImmersion H G γH γG) (x : H.V) :
    ι.IsNearFullAt x ↔ ∀ e : G.Edge, ¬ ι.usedEdge e → ∀ v : G.V, G.toGraph.Inc e v →
      ι.unusedGraph.Reachable (ι.mapV x) v := Iff.rfl

/-- `ι` is near-full if it is `x`-near-full for some vertex `x : H.V`. -/
def IsNearFull (ι : GainImmersion H G γH γG) : Prop := ∃ x : H.V, ι.IsNearFullAt x
theorem isNearFull_def (ι : GainImmersion H G γH γG) :
    ι.IsNearFull ↔ ∃ x : H.V, ι.IsNearFullAt x := Iff.rfl
theorem isNearFull_iff (ι : GainImmersion H G γH γG) :
    ι.IsNearFull ↔ ∃ x : H.V, ι.IsNearFullAt x := Iff.rfl

/-- Every full immersion is `x`-near-full for every vertex `x : H.V`. -/
theorem IsFull.isNearFullAt {ι : GainImmersion H G γH γG} (h : ι.IsFull) (x : H.V) :
    ι.IsNearFullAt x := fun e he ↦ absurd (h e) he

/-- If every unused edge is incident to `ι.mapV x`, then `ι` is `x`-near-full. -/
theorem isNearFullAt_of_unused_inc (ι : GainImmersion H G γH γG) {x : H.V}
    (h : ∀ e : G.Edge, ¬ ι.usedEdge e → G.toGraph.Inc e (ι.mapV x)) : ι.IsNearFullAt x := by
  intro e he v hv; obtain ⟨z, hlink⟩ := h e he; obtain ⟨u, hlink'⟩ := hv
  rcases Graph.IsLink.left_eq_or_eq hlink' hlink with rfl | rfl
  · exact Graph.reachable_self_iff.mpr (by simp)
  · exact ((ι.unusedGraph_isLink_iff e (ι.mapV x) v).mpr ⟨hlink, he⟩).reachable

/-- `ι` is `x`-near-full iff every active vertex of `ι.unusedGraph` is reachable from `ι.mapV x`. -/
theorem isNearFullAt_iff_forall_reachable (ι : GainImmersion H G γH γG) (x : H.V) :
    ι.IsNearFullAt x ↔
      ∀ v ∈ ι.unusedGraph.activeVertexSet, ι.unusedGraph.Reachable (ι.mapV x) v := by
  refine ⟨fun h v hv ↦ ?_, fun h e he v ⟨w, hw⟩ ↦ h v (Graph.mem_activeVertexSet_iff.mpr
    ⟨e, w, (ι.unusedGraph_isLink_iff e v w).mpr ⟨hw, he⟩⟩)⟩
  obtain ⟨e, w, hw⟩ := Graph.mem_activeVertexSet_iff.mp hv
  obtain ⟨hlink, hnot⟩ := (ι.unusedGraph_isLink_iff e v w).mp hw; exact h e hnot v hlink.inc_left

/-- `ι` is `x`-near-full iff `ι.unusedGraph` has at most one nontrivial connected component
(`IsActiveConnected`) and, whenever it exists, that component contains `ι.mapV x`. -/
theorem isNearFullAt_iff_unique_nontrivial_component (ι : GainImmersion H G γH γG) (x : H.V) :
    ι.IsNearFullAt x ↔
      ι.unusedGraph.IsActiveConnected ∧
        (ι.unusedGraph.activeVertexSet.Nonempty → ι.mapV x ∈ ι.unusedGraph.activeVertexSet) := by
  rw [ι.isNearFullAt_iff_forall_reachable, ι.unusedGraph.isActiveConnected_def]
  refine ⟨fun h ↦ ⟨fun u hu v hv ↦ (h u hu).symm.trans (h v hv), fun ⟨v, hv⟩ ↦ ?_⟩,
    fun ⟨hconn, hmem⟩ v hv ↦ hconn (hmem ⟨v, hv⟩) hv⟩
  obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp (h v hv)
  cases w with
  | nil => exact hv
  | cons e he _ => exact Graph.mem_activeVertexSet_iff.mpr ⟨e, he.inc_left⟩

private theorem even_degree_iff_even_ncard_edgeCut {α β : Type*} (K : Graph α β) [Finite E(K)]
    {v : α} (hv : v ∈ V(K)) : Even (K.degree v) ↔ Even (K.edgeCut {v}).ncard := by
  have hdeg := K.sum_degree_eq_two_mul_ncard_induce_add_ncard_edgeCut (S := {v}) (by simpa using hv)
  rw [Finset.sum_singleton, Finset.coe_singleton] at hdeg
  rw [hdeg, Nat.even_add, iff_true_intro (even_two_mul _), true_iff]

private theorem even_sum_iff_even_card_filter_odd {α : Type*} (s : Finset α) (f : α → ℕ)
    [DecidablePred fun x ↦ Odd (f x)] :
    Even (∑ x ∈ s, f x) ↔ Even (s.filter fun x ↦ Odd (f x)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.filter_insert]; split_ifs with hodd
    · rw [Finset.card_insert_of_notMem (by simp [ha]), Nat.even_add, Nat.even_add_one,
        iff_false_intro (Nat.not_even_iff_odd.mpr hodd), false_iff, ih]
    · rw [Nat.even_add, iff_true_intro (Nat.not_odd_iff_even.mp hodd), true_iff, ih]

/-- Deleting the branch trails of an immersion of an even finite-dart graph `H` into an even
finite-dart graph `G` leaves an even unused subgraph `ι.unusedGraph`. -/
theorem isEven_unusedGraph [Finite G.E] [Finite H.E] (ι : GainImmersion H G γH γG)
    (hG : G.toGraph.IsEven) (hH : H.toGraph.IsEven) : ι.unusedGraph.IsEven := by
  classical
  have _ : Finite G.Edge := Finite.of_surjective G.edge G.edge_surjective
  have _ : Finite H.Edge := Finite.of_surjective H.edge H.edge_surjective
  have _ : Fintype G.Edge := Fintype.ofFinite G.Edge; have _ : Fintype H.Edge := Fintype.ofFinite _
  have _ : Finite E(G.toGraph) := inferInstance; have _ : Finite E(H.toGraph) := inferInstance
  have _ : Finite E(ι.unusedGraph) :=
    (Set.toFinite E(G.toGraph)).subset Graph.deleteEdges_le.edgeSet_mono
  rw [ι.unusedGraph.isEven_iff_forall_even_degree]; intro v _
  rw [even_degree_iff_even_ncard_edgeCut ι.unusedGraph (by simp), unusedGraph_def,
    G.toGraph.edgeCut_deleteEdges]
  have hadd := Set.ncard_inter_add_ncard_sdiff_eq_ncard (G.toGraph.edgeCut {v}) ι.usedEdgeSet
    (Set.toFinite _)
  have hGcut : Even (G.toGraph.edgeCut {v}).ncard :=
    (even_degree_iff_even_ncard_edgeCut G.toGraph (by simp)).mp
      ((G.toGraph.isEven_iff_forall_even_degree.mp hG) v (by simp))
  suffices hU : Even (G.toGraph.edgeCut {v} ∩ ι.usedEdgeSet).ncard by
    obtain ⟨k, hk⟩ := hGcut; obtain ⟨m, hm⟩ := hU; exact ⟨k - m, by omega⟩
  let d : H.Edge → H.E := fun eH ↦ (H.edge_surjective eH).choose
  have hd : ∀ eH, H.edge (d eH) = eH := fun eH ↦ (H.edge_surjective eH).choose_spec
  let F : H.Edge → Finset G.Edge := fun eH ↦
    Finset.univ.filter fun eG ↦ eG ∈ Path.edges G (ι.mapE (d eH)) ∧ eG ∈ G.toGraph.edgeCut {v}
  have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset H.Edge) F := fun e₁ _ e₂ _ hne ↦
    Finset.disjoint_left.mpr fun eG h1 h2 ↦ ι.edge_disjoint (d e₁) (d e₂)
      (by rw [hd, hd]; exact hne) (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hF_union : ((Finset.univ.biUnion F : Finset G.Edge) : Set G.Edge) =
      G.toGraph.edgeCut {v} ∩ ι.usedEdgeSet := by
    ext eG; simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_iUnion, Set.mem_univ,
      exists_true_left, Finset.mem_coe, F, Finset.mem_filter, Set.mem_inter_iff,
      mem_usedEdgeSet_iff]
    refine ⟨fun ⟨eH, _, h1, h2⟩ ↦ ⟨h2, d eH, h1⟩,
      fun ⟨hcut, d', hd'⟩ ↦ ⟨H.edge d', Finset.mem_univ _, ?_, hcut⟩⟩
    rcases (H.edge_eq_iff (d (H.edge d')) d').mp (hd (H.edge d')) with h | h
    · rw [h]; exact hd'
    · rw [h, ι.mapE_rev_edges, List.mem_reverse]; exact hd'
  rw [← hF_union, Set.ncard_coe_finset, Finset.card_biUnion hF_disj,
    even_sum_iff_even_card_filter_odd]
  have hFeven : ∀ eH : H.Edge, Even (F eH).card ↔
      (ι.mapV (H.src (d eH)) = v ↔ ι.mapV (H.tgt (d eH)) = v) := fun eH ↦ by
    have hset : ((F eH : Finset G.Edge) : Set G.Edge) =
        {eG | eG ∈ (Path.toWalk G (ι.mapE (d eH))).edges} ∩ G.toGraph.edgeCut {v} := by
      ext eG; simp [F, Path.edges_toWalk]
    have htrail : (Path.toWalk G (ι.mapE (d eH))).IsTrail :=
      (Graph.Walk.isTrail_def _).mpr (by rw [Path.edges_toWalk]; exact ι.mapE_isTrail (d eH))
    rw [← Set.ncard_coe_finset, hset]
    simpa using htrail.even_ncard_setOf_mem_edges_inter_edgeCut_iff ({v} : Set G.V)
  by_cases hv : ∃ w : H.V, ι.mapV w = v
  · obtain ⟨w, rfl⟩ := hv
    have hfilt : ((Finset.univ.filter fun eH : H.Edge ↦ Odd (F eH).card : Finset H.Edge) :
        Set H.Edge) = H.toGraph.edgeCut {w} := by
      ext eH; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hlink : H.toGraph.IsLink eH (H.src (d eH)) (H.tgt (d eH)) := by
        simpa only [dart_val, hd eH] using H.toGraph_isLink_edge (H.dart (d eH))
      rw [← Nat.not_even_iff_odd, hFeven, ι.mapV_inj.eq_iff, ι.mapV_inj.eq_iff,
        hlink.mem_edgeCut_iff]; simp only [Set.mem_singleton_iff]; tauto
    rw [← Set.ncard_coe_finset, hfilt]
    exact (even_degree_iff_even_ncard_edgeCut H.toGraph (by simp)).mp
      ((H.toGraph.isEven_iff_forall_even_degree.mp hH) w (by simp))
  · rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun eH _ hodd ↦
      Nat.not_even_iff_odd.mpr hodd ((hFeven eH).mpr
        ⟨fun h ↦ absurd ⟨_, h⟩ hv, fun h ↦ absurd ⟨_, h⟩ hv⟩))]; exact Even.zero

end BasicAPI

/-- The identity immersion of `(G, γ)` into itself. -/
@[expose] def refl (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ] (γ : G.E → Γ) :
    GainImmersion G G γ γ where
  mapV := id; mapV_inj := Function.injective_id; mapE e := (G.dart e).toPath
  mapE_nonempty _ := by simp
  mapE_rev := dart_toPath_rev G; mapE_isTrail e := Path.isTrail_toPath G (G.dart e)
  edge_disjoint e₁ e₂ h e he₁ he₂ := by
    simp only [Path.edges_toPath, G.dart_val, List.mem_singleton] at he₁ he₂
    exact h (he₁.symm.trans he₂)
  potential := 1; mapE_gain _ := by simp

/-- The identity immersion is full. -/
theorem refl_isFull (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ] (γ : G.E → Γ) :
    (GainImmersion.refl G γ).IsFull := fun e ↦
  let ⟨d, hd⟩ := G.edge_surjective e; ⟨d, by simp [refl, ← hd]⟩

/-- Switching-equivalent labellings on the same Serre graph admit a full immersion. -/
@[expose] noncomputable def ofSwitchingEquiv (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    {γ₁ γ₂ : G.E → Γ} (h : G.IsSwitchingEquiv γ₁ γ₂) : GainImmersion G G γ₁ γ₂ where
  mapV := id; mapV_inj := Function.injective_id; mapE e := (G.dart e).toPath
  mapE_nonempty _ := by simp
  mapE_rev := dart_toPath_rev G; mapE_isTrail e := Path.isTrail_toPath G (G.dart e)
  edge_disjoint e₁ e₂ hne := (GainImmersion.refl G γ₁).edge_disjoint e₁ e₂ hne
  potential := h.symm.choose
  mapE_gain e := by rw [G.pathGain_toPath, G.dart_val]; exact (congrFun h.symm.choose_spec e).symm

/-- `GainImmersion.ofSwitchingEquiv` is full. -/
theorem ofSwitchingEquiv_isFull (G : SerreGraph.{u, v}) {Γ : Type w} [Group Γ]
    {γ₁ γ₂ : G.E → Γ} (h : G.IsSwitchingEquiv γ₁ γ₂) :
    (GainImmersion.ofSwitchingEquiv G h).IsFull := fun e ↦
  let ⟨d, hd⟩ := G.edge_surjective e; ⟨d, by simp [ofSwitchingEquiv, ← hd]⟩

/-- Transport an immersion across a switching equivalence of the target labelling `γG`,
preserving `mapV`, `mapE`, `usedEdge`, and `unusedGraph` definitionally. -/
@[expose] noncomputable def ofSwitchingEquivRight {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γG γG' : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : G.IsSwitchingEquiv γG γG') : GainImmersion H G γH γG' :=
  { ι with
    potential := h.symm.choose * ι.potential
    mapE_gain := fun e ↦ by
      rw [← G.switchGain_switchGain, ← h.symm.choose_spec]; exact ι.mapE_gain e }

@[simp] theorem ofSwitchingEquivRight_isFull_iff {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γG γG' : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : G.IsSwitchingEquiv γG γG') :
    (ι.ofSwitchingEquivRight h).IsFull ↔ ι.IsFull := Iff.rfl
@[simp] theorem ofSwitchingEquivRight_isNearFullAt_iff {H : SerreGraph.{u, v}}
    {G : SerreGraph.{u', v'}} {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γG γG' : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : G.IsSwitchingEquiv γG γG') (x : H.V) :
    (ι.ofSwitchingEquivRight h).IsNearFullAt x ↔ ι.IsNearFullAt x := Iff.rfl

/-- Transport an immersion across a switching equivalence of the pattern labelling `γH`,
preserving `mapV` and `mapE` definitionally. -/
@[expose] noncomputable def ofSwitchingEquivLeft {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH γH' : H.E → Γ} {γG : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : H.IsSwitchingEquiv γH γH') : GainImmersion H G γH' γG := by
  classical
  let τ : G.V → Γ := fun v ↦ if hv : ∃ w : H.V, ι.mapV w = v then h.choose hv.choose else 1
  have hτ : ∀ w : H.V, τ (ι.mapV w) = h.choose w := fun w ↦ by
    dsimp only [τ]; split_ifs with hv
    exacts [congrArg h.choose (ι.mapV_inj hv.choose_spec), absurd ⟨w, rfl⟩ hv]
  exact { ι with
    potential := ι.potential * τ
    mapE_gain := fun e ↦ by
      rw [← G.switchGain_switchGain, G.pathGain_switchGain, ι.mapE_gain, hτ, hτ,
        ← H.switchGain_apply, ← congrFun h.choose_spec e] }

@[simp] theorem ofSwitchingEquivLeft_isFull_iff {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH γH' : H.E → Γ} {γG : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : H.IsSwitchingEquiv γH γH') :
    (ι.ofSwitchingEquivLeft h).IsFull ↔ ι.IsFull := by
  simp only [IsFull, usedEdge, ofSwitchingEquivLeft]
@[simp] theorem ofSwitchingEquivLeft_isNearFullAt_iff {H : SerreGraph.{u, v}}
    {G : SerreGraph.{u', v'}} {Γ : Type w} [Group Γ] {γH γH' : H.E → Γ} {γG : G.E → Γ}
    (ι : GainImmersion H G γH γG) (h : H.IsSwitchingEquiv γH γH') (x : H.V) :
    (ι.ofSwitchingEquivLeft h).IsNearFullAt x ↔ ι.IsNearFullAt x := by
  simp only [IsNearFullAt, unusedGraph, usedEdgeSet, usedEdge, ofSwitchingEquivLeft]

section MapPathAndComp
variable {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}} {Γ : Type w} [Group Γ]
variable {γH : H.E → Γ} {γG : G.E → Γ}

/-- Push a path `p` in `H` forward along `ι` by concatenating branch trails. -/
@[expose] def mapPath (ι : GainImmersion H G γH γG) {a : H.V} :
    ∀ {b : H.V}, H.Path a b → G.Path (ι.mapV a) (ι.mapV b)
  | _, .nil => .nil
  | _, .cons p e =>
      (ι.mapPath p).comp ((ι.mapE e.1).cast (congrArg ι.mapV e.2.1) (congrArg ι.mapV e.2.2))
@[simp] theorem mapPath_nil (ι : GainImmersion H G γH γG) (a : H.V) :
    ι.mapPath (.nil : H.Path a a) = .nil := rfl
@[simp] theorem mapPath_cons (ι : GainImmersion H G γH γG) {a b c : H.V} (p : H.Path a b)
    (e : Quiver.Hom b c) : ι.mapPath (p.cons e) =
      (ι.mapPath p).comp ((ι.mapE e.1).cast (congrArg ι.mapV e.2.1) (congrArg ι.mapV e.2.2)) := rfl
@[simp] theorem mapPath_toPath (ι : GainImmersion H G γH γG) {a b : H.V} (e : Quiver.Hom a b) :
    ι.mapPath e.toPath = (ι.mapE e.1).cast (congrArg ι.mapV e.2.1) (congrArg ι.mapV e.2.2) := by
  change (Quiver.Path.nil : G.Path _ _).comp _ = _; simp
@[simp] theorem mapPath_comp (ι : GainImmersion H G γH γG) {a b c : H.V} (p : H.Path a b)
    (q : H.Path b c) : ι.mapPath (p.comp q) = (ι.mapPath p).comp (ι.mapPath q) := by
  induction q with
  | nil => simp
  | cons q e ih => simp [Quiver.Path.comp_cons, ih, Quiver.Path.comp_assoc]
@[simp] theorem mapPath_cast (ι : GainImmersion H G γH γG) {a b a' b' : H.V} (ha : a = a')
    (hb : b = b') (p : H.Path a b) :
    ι.mapPath (p.cast ha hb) = (ι.mapPath p).cast (congrArg ι.mapV ha) (congrArg ι.mapV hb) := by
  subst ha hb; rfl
@[simp] theorem mapPath_reverse (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b) :
    ι.mapPath p.reverse = (ι.mapPath p).reverse := by
  induction p with
  | nil => rfl
  | @cons x y p e ih =>
    rw [Quiver.Path.reverse, ι.mapPath_comp, ι.mapPath_cons, Quiver.Path.reverse_comp, ih]
    congr 1; rw [ι.mapPath_toPath]
    have hval : (Quiver.reverse e).1 = H.rev e.1 := H.reverse_val e
    rcases e with ⟨d, rfl, rfl⟩
    have hcast : ∀ {f : H.E} (_ : f = H.rev d) (ha : ι.mapV (H.src f) = ι.mapV (H.tgt d))
        (hb : ι.mapV (H.tgt f) = ι.mapV (H.src d)), (ι.mapE f).cast ha hb =
          (ι.mapE (H.rev d)).cast (congrArg ι.mapV (H.src_rev d))
            (congrArg ι.mapV (H.tgt_rev d)) := by rintro _ rfl _ _; rfl
    exact (hcast hval _ _).trans (ι.mapE_rev d)
theorem pathGain_mapPath (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b) :
    G.pathGain (G.switchGain γG ι.potential) (ι.mapPath p) = H.pathGain γH p := by
  induction p with
  | nil => simp
  | cons p e ih =>
    rw [ι.mapPath_cons, G.pathGain_comp, G.pathGain_cast, ι.mapE_gain, ih, H.pathGain_cons]
theorem edges_mapPath (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b) :
    Path.edges G (ι.mapPath p) = (Path.darts H p).flatMap fun d ↦ Path.edges G (ι.mapE d) := by
  induction p with | nil => simp | cons p e ih => simp [ih]
theorem mem_edges_mapPath_iff (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b)
    (e : G.Edge) :
    e ∈ Path.edges G (ι.mapPath p) ↔ ∃ d ∈ Path.darts H p, e ∈ Path.edges G (ι.mapE d) := by
  rw [ι.edges_mapPath, List.mem_flatMap]
theorem edges_mapPath_subset (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b) :
    {e : G.Edge | e ∈ Path.edges G (ι.mapPath p)} ⊆ ι.usedEdgeSet := fun _ he ↦
  let ⟨d, _, hed⟩ := (ι.mem_edges_mapPath_iff p _).mp he; ⟨d, hed⟩

private theorem mem_edges_mapPath_of_mem_edges (ι : GainImmersion H G γH γG) {a b : H.V}
    {p : H.Path a b} {d : H.E} (hd : H.edge d ∈ Path.edges H p) {eG : G.Edge}
    (heG : eG ∈ Path.edges G (ι.mapE d)) : eG ∈ Path.edges G (ι.mapPath p) := by
  obtain ⟨d', hd', hdeq⟩ := (Path.mem_edges_iff H p (H.edge d)).mp hd
  refine (ι.mem_edges_mapPath_iff p eG).mpr ⟨d', hd', ?_⟩
  rcases (H.edge_eq_iff d' d).mp hdeq with rfl | rfl; exacts [heG, by simpa using heG]

/-- Pushing a trail forward along an immersion yields a trail. -/
theorem isTrail_mapPath (ι : GainImmersion H G γH γG) {a b : H.V} {p : H.Path a b}
    (hp : Path.IsTrail H p) : Path.IsTrail G (ι.mapPath p) := by
  induction p with
  | nil => exact Path.isTrail_nil G _
  | cons p e ih =>
    rw [Path.isTrail_def, Path.edges_cons, List.nodup_append] at hp
    rw [ι.mapPath_cons, Path.isTrail_comp_iff]
    refine ⟨ih hp.1, (Path.isTrail_cast_iff G ..).mpr (ι.mapE_isTrail e.1), fun g hg1 hg2 ↦ ?_⟩
    rw [Path.edges_cast] at hg2; obtain ⟨d, hd, hgd⟩ := (ι.mem_edges_mapPath_iff p g).mp hg1
    exact ι.edge_disjoint d e.1 (hp.2.2 _ ((Path.mem_edges_iff H p _).mpr ⟨d, hd, rfl⟩) _
      (List.mem_singleton_self _)) hgd hg2

/-- Pushing a path forward along an immersion never decreases its length. -/
theorem length_mapPath_ge (ι : GainImmersion H G γH γG) {a b : H.V} (p : H.Path a b) :
    p.length ≤ (ι.mapPath p).length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    have hcl : ((ι.mapE e.1).cast (congrArg ι.mapV e.2.1) (congrArg ι.mapV e.2.2)).length =
        (ι.mapE e.1).length := by rw [← Path.length_edges G, Path.edges_cast, Path.length_edges G]
    rw [ι.mapPath_cons, Quiver.Path.length_comp, hcl, Quiver.Path.length_cons]
    have := ι.mapE_nonempty e.1; omega

/-- Pushing a circuit forward along an immersion yields a circuit. -/
theorem isCircuit_mapPath (ι : GainImmersion H G γH γG) {x : H.V} {c : H.Path x x}
    (hc : Path.IsCircuit H c) : Path.IsCircuit G (ι.mapPath c) :=
  ⟨ι.isTrail_mapPath hc.isTrail, hc.length_pos.trans_le (ι.length_mapPath_ge c)⟩

/-- Every internal transition of `ι.mapE d` for `d ∈ Path.darts H p` lies in `ι.mapPath p`. -/
theorem mem_internalTransitions_mapPath_of_mem_darts (ι : GainImmersion H G γH γG)
    {a b : H.V} {p : H.Path a b} {d : H.E} (hd : d ∈ Path.darts H p) {t : Sym2 G.E}
    (ht : t ∈ Path.internalTransitions G (ι.mapE d)) :
    t ∈ Path.internalTransitions G (ι.mapPath p) := by
  induction p with
  | nil => simp at hd
  | cons p e ih =>
    rw [ι.mapPath_cons, Path.internalTransitions_comp]
    rcases by simpa using hd with hd | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ (ih hd))
    · refine List.mem_append_right _ ?_
      simpa [Path.internalTransitions_def, Path.darts_cast] using ht

/-- Every internal transition of `ι.mapE d` for `H.edge d ∈ Path.edges H p` lies in
`ι.mapPath p`. -/
theorem mem_internalTransitions_mapPath_of_mem_edges (ι : GainImmersion H G γH γG)
    {a b : H.V} {p : H.Path a b} {d : H.E} (hd : H.edge d ∈ Path.edges H p) {t : Sym2 G.E}
    (ht : t ∈ Path.internalTransitions G (ι.mapE d)) :
    t ∈ Path.internalTransitions G (ι.mapPath p) := by
  obtain ⟨d', hd', hdeq⟩ := (Path.mem_edges_iff H p (H.edge d)).mp hd
  refine ι.mem_internalTransitions_mapPath_of_mem_darts hd' ?_
  rcases (H.edge_eq_iff d' d).mp hdeq with rfl | rfl
  · exact ht
  · have hcast := congrArg (Path.internalTransitions G) (ι.mapE_rev d)
    rw [Path.internalTransitions_def, Path.darts_cast, ← Path.internalTransitions_def,
      Path.internalTransitions_reverse] at hcast
    rwa [hcast, List.mem_reverse]

/-- Lifting an Eulerian circuit of `H` along a full immersion produces an Eulerian circuit of `G`
realizing all branch-trail internal transitions as circuit transitions. -/
theorem isCircuit_mapPath_of_eulerian (ι : GainImmersion H G γH γG) (hfull : ι.IsFull)
    {x : H.V} {cH : H.Path x x} (hc : Path.IsCircuit H cH)
    (hcov : ∀ eH : H.Edge, eH ∈ Path.edges H cH) :
    Path.IsCircuit G (ι.mapPath cH) ∧ (∀ eG : G.Edge, eG ∈ Path.edges G (ι.mapPath cH)) ∧
      (∀ d : H.E, ∀ t ∈ Path.internalTransitions G (ι.mapE d),
        t ∈ Path.circuitTransitions G (ι.mapPath cH)) :=
  ⟨ι.isCircuit_mapPath hc, fun eG ↦ let ⟨d, hd⟩ := hfull eG
    ι.mem_edges_mapPath_of_mem_edges (hcov (H.edge d)) hd,
    fun d _ ht ↦ Path.mem_circuitTransitions_of_mem_internalTransitions G
      (ι.mem_internalTransitions_mapPath_of_mem_edges (hcov (H.edge d)) ht)⟩

/-- Under a full immersion from a finite-edge even active-connected graph `H`, an Eulerian circuit
of `H` based at `x` lifts to an Eulerian circuit of `G`. -/
theorem exists_eulerian_circuit_mapPath (ι : GainImmersion H G γH γG)
    [Finite H.E] [Nonempty H.E] (hfull : ι.IsFull) (heven : H.toGraph.IsEven)
    (hconn : H.toGraph.IsActiveConnected) {x : H.V} (hx : x ∈ H.toGraph.activeVertexSet) :
    ∃ cH : H.Path x x, Path.IsCircuit G (ι.mapPath cH) ∧
      (∀ eG : G.Edge, eG ∈ Path.edges G (ι.mapPath cH)) ∧
      (∀ d : H.E, ∀ t ∈ Path.internalTransitions G (ι.mapE d),
        t ∈ Path.circuitTransitions G (ι.mapPath cH)) :=
  let ⟨cH, hcH, hcov⟩ := exists_eulerian_circuit_of_isEven H heven hconn hx
  ⟨cH, ι.isCircuit_mapPath_of_eulerian hfull hcH hcov⟩

/-- Pushing edge-disjoint paths in `H` forward along `ι` preserves edge-disjointness in `G`. -/
theorem edge_disjoint_mapPath (ι : GainImmersion H G γH γG) {a b c d : H.V}
    {p : H.Path a b} {q : H.Path c d} (h : List.Disjoint (Path.edges H p) (Path.edges H q)) :
    List.Disjoint (Path.edges G (ι.mapPath p)) (Path.edges G (ι.mapPath q)) := by
  intro g hgp hgq; obtain ⟨d₁, hd₁, hgd₁⟩ := (ι.mem_edges_mapPath_iff p g).mp hgp
  obtain ⟨d₂, hd₂, hgd₂⟩ := (ι.mem_edges_mapPath_iff q g).mp hgq
  exact ι.edge_disjoint d₁ d₂ (fun heq ↦ h ((Path.mem_edges_iff H p _).mpr ⟨d₁, hd₁, rfl⟩)
    ((Path.mem_edges_iff H q _).mpr ⟨d₂, hd₂, heq.symm⟩)) hgd₁ hgd₂

/-- Composition of group-labeled immersions `H₁ → H₂` and `H₂ → G`. -/
@[expose] noncomputable def comp {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (ι₁ : GainImmersion H₁ H₂ γ₁ γ₂) (ι₂ : GainImmersion H₂ G γ₂ γG) :
    GainImmersion H₁ G γ₁ γG := by
  classical
  let η' : G.V → Γ := fun v ↦ if hv : ∃ w, ι₂.mapV w = v then ι₁.potential hv.choose else 1
  have hη' : ∀ w, η' (ι₂.mapV w) = ι₁.potential w := fun w ↦ by
    dsimp only [η']; split_ifs with hv
    exacts [congrArg ι₁.potential (ι₂.mapV_inj hv.choose_spec), absurd ⟨w, rfl⟩ hv]
  exact {
    mapV := ι₂.mapV ∘ ι₁.mapV, mapV_inj := ι₂.mapV_inj.comp ι₁.mapV_inj
    mapE := fun e ↦ ι₂.mapPath (ι₁.mapE e)
    mapE_nonempty := fun e ↦ (ι₁.mapE_nonempty e).trans (ι₂.length_mapPath_ge (ι₁.mapE e))
    mapE_rev := fun e ↦ by
      rw [← ι₂.mapPath_cast (congrArg ι₁.mapV (H₁.src_rev e)) (congrArg ι₁.mapV (H₁.tgt_rev e)),
        ι₁.mapE_rev, ι₂.mapPath_reverse]
    mapE_isTrail := fun e ↦ ι₂.isTrail_mapPath (ι₁.mapE_isTrail e)
    edge_disjoint := fun e₁ e₂ hne ↦ ι₂.edge_disjoint_mapPath (ι₁.edge_disjoint e₁ e₂ hne)
    potential := ι₂.potential * η'
    mapE_gain := fun e ↦ by
      rw [← G.switchGain_switchGain, G.pathGain_switchGain, ι₂.pathGain_mapPath]
      simp only [Function.comp_apply, hη']; rw [← H₂.pathGain_switchGain, ι₁.mapE_gain] }

@[simp] theorem comp_mapV {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (ι₁ : GainImmersion H₁ H₂ γ₁ γ₂) (ι₂ : GainImmersion H₂ G γ₂ γG) (v : H₁.V) :
    (ι₁.comp ι₂).mapV v = ι₂.mapV (ι₁.mapV v) := rfl
theorem comp_mapE {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (ι₁ : GainImmersion H₁ H₂ γ₁ γ₂) (ι₂ : GainImmersion H₂ G γ₂ γG) (e : H₁.E) :
    (ι₁.comp ι₂).mapE e = ι₂.mapPath (ι₁.mapE e) := rfl

/-- Composition of full group-labeled immersions is full. -/
theorem comp_isFull {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    {ι₁ : GainImmersion H₁ H₂ γ₁ γ₂} {ι₂ : GainImmersion H₂ G γ₂ γG}
    (h₁ : ι₁.IsFull) (h₂ : ι₂.IsFull) : (ι₁.comp ι₂).IsFull := fun e ↦
  let ⟨d₂, hed₂⟩ := h₂ e; let ⟨d₁, hd₁⟩ := h₁ (H₂.edge d₂)
  ⟨d₁, ι₂.mem_edges_mapPath_of_mem_edges hd₁ hed₂⟩

private theorem comp_not_usedEdge_of_not_usedEdge {H₁ : SerreGraph.{u, v}}
    {H₂ : SerreGraph.{u', v'}} {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ}
    {γG : G.E → Γ} (ι₁ : GainImmersion H₁ H₂ γ₁ γ₂) (ι₂ : GainImmersion H₂ G γ₂ γG)
    {d₂ : H₂.E} (hd₂ : ¬ ι₁.usedEdge (H₂.edge d₂)) {e : G.Edge}
    (he : e ∈ Path.edges G (ι₂.mapE d₂)) : ¬ (ι₁.comp ι₂).usedEdge e := by
  intro ⟨d₁, hed₁⟩; rw [comp_mapE] at hed₁
  obtain ⟨d₂', hd₂', hed₂'⟩ := (ι₂.mem_edges_mapPath_iff (ι₁.mapE d₁) e).mp hed₁
  by_cases hsame : H₂.edge d₂ = H₂.edge d₂'
  · exact hd₂ ⟨d₁, (Path.mem_edges_iff H₂ (ι₁.mapE d₁) _).mpr ⟨d₂', hd₂', hsame.symm⟩⟩
  · exact ι₂.edge_disjoint d₂ d₂' hsame he hed₂'

private def liftWalkToDeleteEdges {G : SerreGraph.{u, v}} {F : Set G.Edge} :
    {a b : G.V} → (w : G.toGraph.Walk a b) → (∀ e ∈ w.edges, e ∉ F) →
      (G.toGraph.deleteEdges F).Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons e h w, hw =>
    .cons e ((Graph.deleteEdges_isLink ..).mpr ⟨h, hw e (by simp)⟩)
      (liftWalkToDeleteEdges w fun f hf ↦ hw f (by simp [hf]))

private theorem edges_liftWalkToDeleteEdges {G : SerreGraph.{u, v}} {F : Set G.Edge} {a b : G.V}
    (w : G.toGraph.Walk a b) (hw : ∀ e ∈ w.edges, e ∉ F) :
    (liftWalkToDeleteEdges w hw).edges = w.edges := by
  induction w with
  | nil => simp [liftWalkToDeleteEdges]
  | cons _ _ _ ih => simp [liftWalkToDeleteEdges, ih]

private theorem comp_reachable_of_unused_walk {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (ι₁ : GainImmersion H₁ H₂ γ₁ γ₂) (ι₂ : GainImmersion H₂ G γ₂ γG) {a b : H₂.V}
    (w : ι₁.unusedGraph.Walk a b) :
    (ι₁.comp ι₂).unusedGraph.Reachable (ι₂.mapV a) (ι₂.mapV b) := by
  induction w with
  | nil => exact Graph.reachable_self_iff.mpr (by simp)
  | @cons x y z f hf _ ih =>
    obtain ⟨hf_link, hf_not⟩ := (ι₁.unusedGraph_isLink_iff f x y).mp hf
    obtain ⟨d₂, hd₂⟩ := H₂.exists_hom_of_toGraph_isLink hf_link
    let p := (ι₂.mapE d₂.1).cast (congrArg ι₂.mapV d₂.2.1) (congrArg ι₂.mapV d₂.2.2)
    have hp_unused : ∀ e ∈ (Path.toWalk G p).edges, e ∉ (ι₁.comp ι₂).usedEdgeSet := fun e he ↦
      comp_not_usedEdge_of_not_usedEdge ι₁ ι₂ (hd₂.symm ▸ hf_not)
        (by rw [Path.edges_toWalk, Path.edges_cast] at he; exact he)
    exact ((liftWalkToDeleteEdges (Path.toWalk G p) hp_unused).reachable (by simp)).trans ih

/-- Transitivity of near-full immersions: if `ι₂` is `x`-near-full, `ι₁` is `y`-near-full, and
`ι₁.mapV y = x`, then `ι₁.comp ι₂` is `y`-near-full. -/
theorem comp_isNearFullAt {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    {ι₁ : GainImmersion H₁ H₂ γ₁ γ₂} {ι₂ : GainImmersion H₂ G γ₂ γG}
    {x : H₂.V} {y : H₁.V} (h₂ : ι₂.IsNearFullAt x) (h₁ : ι₁.IsNearFullAt y)
    (hxy : ι₁.mapV y = x) : (ι₁.comp ι₂).IsNearFullAt y := by
  classical
  intro e he v hv; rw [comp_mapV, hxy]
  by_cases h₂e : ι₂.usedEdge e
  · obtain ⟨d₂, hed₂⟩ := h₂e
    have hd₂_not : ¬ ι₁.usedEdge (H₂.edge d₂) := fun ⟨d₁, hd₁⟩ ↦
      he ⟨d₁, ι₂.mem_edges_mapPath_of_mem_edges hd₁ hed₂⟩
    obtain ⟨_, ⟨w₁⟩⟩ := Graph.reachable_def.mp (hxy ▸ h₁ (H₂.edge d₂) hd₂_not (H₂.src d₂)
      ((toGraph_inc_iff_exists_src H₂ _ _).mpr ⟨d₂, rfl, rfl⟩))
    have hp_unused : ∀ g ∈ (Path.toWalk G (ι₂.mapE d₂)).edges,
        g ∉ (ι₁.comp ι₂).usedEdgeSet := fun g hg ↦
      comp_not_usedEdge_of_not_usedEdge ι₁ ι₂ hd₂_not (Path.edges_toWalk G _ ▸ hg)
    let wU := liftWalkToDeleteEdges (Path.toWalk G (ι₂.mapE d₂)) hp_unused
    obtain ⟨w, hvw⟩ := hv
    have hv_supp := wU.mem_support_of_isLink_of_mem_edges
      (((ι₁.comp ι₂).unusedGraph_isLink_iff e v w).mpr ⟨hvw, he⟩)
      (by rw [edges_liftWalkToDeleteEdges, Path.edges_toWalk]; exact hed₂)
    exact (comp_reachable_of_unused_walk ι₁ ι₂ w₁).trans
      ((wU.takeUntil v hv_supp).reachable (by simp))
  · refine (h₂ e h₂e v hv).mono (G.toGraph.deleteEdges_anti_right fun g ⟨d₁, hg⟩ ↦ ?_)
    rw [comp_mapE] at hg
    obtain ⟨d₂, _, hgd₂⟩ := (ι₂.mem_edges_mapPath_iff (ι₁.mapE d₁) g).mp hg; exact ⟨d₂, hgd₂⟩

end MapPathAndComp
end GainImmersion

/-- The accommodating labelling of an immersion into a gain assignment is a gain assignment. -/
theorem IsGainAssignment.accommodatingLabeling {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}}
    {Γ : Type w} [Group Γ] {γH : H.E → Γ} {γG : G.E → Γ}
    (hγG : G.IsGainAssignment γG) (ι : GainImmersion H G γH γG) :
    G.IsGainAssignment ι.accommodatingLabeling := hγG.switchGain ι.potential

section ImmersionPredicates
variable (H : SerreGraph.{u, v}) (G : SerreGraph.{u', v'}) {Γ : Type w} [Group Γ]
variable (γH : H.E → Γ) (γG : G.E → Γ)

/-- Existence of a group-labeled immersion from `(H, γH)` into `(G, γG)`. -/
def HasGainImmersion : Prop := Nonempty (GainImmersion H G γH γG)
theorem hasGainImmersion_def :
    HasGainImmersion H G γH γG ↔ Nonempty (GainImmersion H G γH γG) := Iff.rfl
theorem hasGainImmersion_iff :
    HasGainImmersion H G γH γG ↔ Nonempty (GainImmersion H G γH γG) := Iff.rfl

/-- Existence of a full group-labeled immersion from `(H, γH)` into `(G, γG)`. -/
def HasFullImmersion : Prop := ∃ ι : GainImmersion H G γH γG, ι.IsFull
theorem hasFullImmersion_def :
    HasFullImmersion H G γH γG ↔ ∃ ι : GainImmersion H G γH γG, ι.IsFull := Iff.rfl
theorem hasFullImmersion_iff :
    HasFullImmersion H G γH γG ↔ ∃ ι : GainImmersion H G γH γG, ι.IsFull := Iff.rfl

/-- Existence of an `x`-near-full group-labeled immersion from `(H, γH)` into `(G, γG)`. -/
def HasNearFullImmersionAt (x : H.V) : Prop := ∃ ι : GainImmersion H G γH γG, ι.IsNearFullAt x
theorem hasNearFullImmersionAt_def (x : H.V) :
    HasNearFullImmersionAt H G γH γG x ↔ ∃ ι : GainImmersion H G γH γG, ι.IsNearFullAt x := Iff.rfl
theorem hasNearFullImmersionAt_iff (x : H.V) :
    HasNearFullImmersionAt H G γH γG x ↔ ∃ ι : GainImmersion H G γH γG, ι.IsNearFullAt x := Iff.rfl

/-- Existence of a near-full group-labeled immersion from `(H, γH)` into `(G, γG)`. -/
def HasNearFullImmersion : Prop := ∃ ι : GainImmersion H G γH γG, ι.IsNearFull
theorem hasNearFullImmersion_def :
    HasNearFullImmersion H G γH γG ↔ ∃ ι : GainImmersion H G γH γG, ι.IsNearFull := Iff.rfl
theorem hasNearFullImmersion_iff :
    HasNearFullImmersion H G γH γG ↔ ∃ ι : GainImmersion H G γH γG, ι.IsNearFull := Iff.rfl

end ImmersionPredicates

/-- Transitivity of `HasGainImmersion`. -/
theorem HasGainImmersion.trans {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {Γ : Type w} [Group Γ]
    {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (h₁ : HasGainImmersion H₁ H₂ γ₁ γ₂) (h₂ : HasGainImmersion H₂ G γ₂ γG) :
    HasGainImmersion H₁ G γ₁ γG := let ⟨ι₁⟩ := h₁; let ⟨ι₂⟩ := h₂; ⟨ι₁.comp ι₂⟩

/-- Transitivity of `HasFullImmersion`. -/
theorem HasFullImmersion.trans {H₁ : SerreGraph.{u, v}} {H₂ : SerreGraph.{u', v'}}
    {G : SerreGraph.{u'', v''}} {Γ : Type w} [Group Γ]
    {γ₁ : H₁.E → Γ} {γ₂ : H₂.E → Γ} {γG : G.E → Γ}
    (h₁ : HasFullImmersion H₁ H₂ γ₁ γ₂) (h₂ : HasFullImmersion H₂ G γ₂ γG) :
    HasFullImmersion H₁ G γ₁ γG :=
  let ⟨ι₁, hf₁⟩ := h₁; let ⟨ι₂, hf₂⟩ := h₂; ⟨ι₁.comp ι₂, GainImmersion.comp_isFull hf₁ hf₂⟩

section SwitchingCongr
variable {H : SerreGraph.{u, v}} {G : SerreGraph.{u', v'}} {Γ : Type w} [Group Γ]
variable {γH γH' : H.E → Γ} {γG γG' : G.E → Γ}

theorem hasGainImmersion_congr_left (h : H.IsSwitchingEquiv γH γH') :
    HasGainImmersion H G γH γG ↔ HasGainImmersion H G γH' γG :=
  ⟨fun ⟨ι⟩ ↦ ⟨ι.ofSwitchingEquivLeft h⟩, fun ⟨ι⟩ ↦ ⟨ι.ofSwitchingEquivLeft h.symm⟩⟩
theorem hasGainImmersion_congr_right (h : G.IsSwitchingEquiv γG γG') :
    HasGainImmersion H G γH γG ↔ HasGainImmersion H G γH γG' :=
  ⟨fun ⟨ι⟩ ↦ ⟨ι.ofSwitchingEquivRight h⟩, fun ⟨ι⟩ ↦ ⟨ι.ofSwitchingEquivRight h.symm⟩⟩
theorem hasGainImmersion_congr (hH : H.IsSwitchingEquiv γH γH') (hG : G.IsSwitchingEquiv γG γG') :
    HasGainImmersion H G γH γG ↔ HasGainImmersion H G γH' γG' :=
  (hasGainImmersion_congr_left hH).trans (hasGainImmersion_congr_right hG)
theorem hasFullImmersion_congr_left (h : H.IsSwitchingEquiv γH γH') :
    HasFullImmersion H G γH γG ↔ HasFullImmersion H G γH' γG :=
  ⟨fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h, (ι.ofSwitchingEquivLeft_isFull_iff h).mpr hf⟩,
    fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h.symm,
      (ι.ofSwitchingEquivLeft_isFull_iff h.symm).mpr hf⟩⟩
theorem hasFullImmersion_congr_right (h : G.IsSwitchingEquiv γG γG') :
    HasFullImmersion H G γH γG ↔ HasFullImmersion H G γH γG' :=
  ⟨fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h, hf⟩,
    fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h.symm, hf⟩⟩
theorem hasFullImmersion_congr (hH : H.IsSwitchingEquiv γH γH') (hG : G.IsSwitchingEquiv γG γG') :
    HasFullImmersion H G γH γG ↔ HasFullImmersion H G γH' γG' :=
  (hasFullImmersion_congr_left hH).trans (hasFullImmersion_congr_right hG)
theorem hasNearFullImmersionAt_congr_left (h : H.IsSwitchingEquiv γH γH') (x : H.V) :
    HasNearFullImmersionAt H G γH γG x ↔ HasNearFullImmersionAt H G γH' γG x :=
  ⟨fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h, (ι.ofSwitchingEquivLeft_isNearFullAt_iff h x).mpr hf⟩,
    fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h.symm,
      (ι.ofSwitchingEquivLeft_isNearFullAt_iff h.symm x).mpr hf⟩⟩
theorem hasNearFullImmersionAt_congr_right (h : G.IsSwitchingEquiv γG γG') (x : H.V) :
    HasNearFullImmersionAt H G γH γG x ↔ HasNearFullImmersionAt H G γH γG' x :=
  ⟨fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h, hf⟩,
    fun ⟨ι, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h.symm, hf⟩⟩
theorem hasNearFullImmersionAt_congr (hH : H.IsSwitchingEquiv γH γH')
    (hG : G.IsSwitchingEquiv γG γG') (x : H.V) :
    HasNearFullImmersionAt H G γH γG x ↔ HasNearFullImmersionAt H G γH' γG' x :=
  (hasNearFullImmersionAt_congr_left hH x).trans (hasNearFullImmersionAt_congr_right hG x)
theorem hasNearFullImmersion_congr_left (h : H.IsSwitchingEquiv γH γH') :
    HasNearFullImmersion H G γH γG ↔ HasNearFullImmersion H G γH' γG :=
  ⟨fun ⟨ι, x, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h, x,
      (ι.ofSwitchingEquivLeft_isNearFullAt_iff h x).mpr hf⟩,
    fun ⟨ι, x, hf⟩ ↦ ⟨ι.ofSwitchingEquivLeft h.symm, x,
      (ι.ofSwitchingEquivLeft_isNearFullAt_iff h.symm x).mpr hf⟩⟩
theorem hasNearFullImmersion_congr_right (h : G.IsSwitchingEquiv γG γG') :
    HasNearFullImmersion H G γH γG ↔ HasNearFullImmersion H G γH γG' :=
  ⟨fun ⟨ι, x, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h, x, hf⟩,
    fun ⟨ι, x, hf⟩ ↦ ⟨ι.ofSwitchingEquivRight h.symm, x, hf⟩⟩
theorem hasNearFullImmersion_congr (hH : H.IsSwitchingEquiv γH γH')
    (hG : G.IsSwitchingEquiv γG γG') :
    HasNearFullImmersion H G γH γG ↔ HasNearFullImmersion H G γH' γG' :=
  (hasNearFullImmersion_congr_left hH).trans (hasNearFullImmersion_congr_right hG)

end SwitchingCongr
end Immersions

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- The digon Serre graph on two vertices `Bool` with two parallel undirected edges. -/
@[expose] def doubleSegment : SerreGraph.{0, 0} where
  V := Bool; E := Bool × Bool; src e := e.2; rev e := (e.1, !e.2)
  rev_rev e := by cases e; simp
  rev_ne e := by cases e with | mk a b => cases b <;> simp

@[simp] theorem doubleSegment_src (e : Bool × Bool) : doubleSegment.src e = e.2 := rfl
@[simp] theorem doubleSegment_rev (e : Bool × Bool) : doubleSegment.rev e = (e.1, !e.2) := rfl
@[simp] theorem doubleSegment_tgt (e : Bool × Bool) : doubleSegment.tgt e = !e.2 := rfl

private theorem doubleSegment_path_length_parity {a b : doubleSegment.V}
    (p : doubleSegment.Path a b) : p.length % 2 = 0 ↔ a = b := by
  induction p with
  | nil => simp
  | @cons x y p e ih =>
    rcases e with ⟨⟨i, c⟩, hx, hy⟩; simp only [doubleSegment_src, doubleSegment_tgt] at hx hy
    have hmod : (p.length + 1) % 2 = 0 ↔ ¬ (p.length % 2 = 0) := by omega
    rw [Quiver.Path.length_cons, hmod, ih, ← hy, hx]
    exact (by decide : ∀ u v : Bool, (¬ (u = v)) ↔ u = !v) a x

/-- Positive `[Nontrivial]` witness: `segment` admits a full immersion into itself over
`Multiplicative ℤ`. -/
theorem hasFullImmersion_segment_self : HasFullImmersion segment segment
    (1 : segment.E → Multiplicative ℤ) (1 : segment.E → Multiplicative ℤ) :=
  ⟨GainImmersion.refl segment 1, GainImmersion.refl_isFull segment 1⟩

/-- Positive `[Nontrivial]` witness: `segment` admits a `false`-near-full immersion into
`doubleSegment` over `Multiplicative ℤ`. -/
theorem hasNearFullImmersionAt_segment_doubleSegment : HasNearFullImmersionAt segment doubleSegment
    (1 : segment.E → Multiplicative ℤ) (1 : doubleSegment.E → Multiplicative ℤ) false := by
  refine ⟨{
    mapV := id, mapV_inj := Function.injective_id
    mapE := fun b ↦ (doubleSegment.dart (false, b)).toPath
    mapE_nonempty := fun b ↦ (Quiver.Path.length_toPath (doubleSegment.dart (false, b))).ge
    mapE_rev := fun b ↦ dart_toPath_rev doubleSegment (false, b)
    mapE_isTrail := fun _ ↦ Path.isTrail_toPath doubleSegment _
    edge_disjoint := fun b₁ b₂ hne ↦ absurd ((segment.edge_eq_iff b₁ b₂).mpr <| by
      cases b₁ <;> cases b₂; exacts [.inl rfl, .inr rfl, .inr rfl, .inl rfl]) hne
    potential := 1
    mapE_gain := fun b ↦ by rw [doubleSegment.switchGain_one]; exact doubleSegment.pathGain_one _ },
    GainImmersion.isNearFullAt_of_unused_inc _ fun e _ ↦ ?_⟩
  obtain ⟨⟨i, b⟩, rfl⟩ := doubleSegment.edge_surjective e
  rw [toGraph_inc_iff_exists_src doubleSegment]
  cases b; exacts [⟨(i, false), rfl, rfl⟩,
    ⟨(i, false), by rw [← doubleSegment.edge_rev (i, true)]; rfl, rfl⟩]

/-- Negative `[Nontrivial]` witness: `segment` admits no full immersion into `doubleSegment` over
`Multiplicative ℤ` (showing `HasNearFullImmersionAt` does not imply `HasFullImmersion`). -/
theorem not_hasFullImmersion_segment_doubleSegment : ¬ HasFullImmersion segment doubleSegment
    (1 : segment.E → Multiplicative ℤ) (1 : doubleSegment.E → Multiplicative ℤ) := by
  rintro ⟨ι, hfull⟩
  have hodd : (ι.mapE false).length % 2 = 1 := by
    have := (doubleSegment_path_length_parity (ι.mapE false)).not.mpr
      fun h ↦ Bool.false_ne_true (ι.mapV_inj h); omega
  have hall : ∀ e : doubleSegment.Edge, e ∈ Path.edges doubleSegment (ι.mapE false) := fun e ↦ by
    obtain ⟨d, hd⟩ := hfull e; cases d; · exact hd
    have hrev := ι.mapE_rev_edges false; rw [show segment.rev false = true from rfl] at hrev
    rwa [hrev, List.mem_reverse] at hd
  let e₀ := doubleSegment.edge (false, false); let e₁ := doubleSegment.edge (true, false)
  have he01 : e₀ ≠ e₁ := fun h ↦ ((doubleSegment.edge_eq_iff _ _).mp h).elim
    (fun h ↦ Bool.false_ne_true (congrArg Prod.fst h))
    fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)
  have hperm : (Path.edges doubleSegment (ι.mapE false)).Perm [e₀, e₁] :=
    (List.perm_ext_iff_of_nodup (ι.mapE_isTrail false) (by simp [he01])).mpr fun e ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun _ ↦ ?_, fun _ ↦ hall e⟩
      obtain ⟨⟨i, b⟩, rfl⟩ := doubleSegment.edge_surjective e; cases i <;> cases b
      exacts [.inl rfl, .inl (by rw [← doubleSegment.edge_rev (false, true)]; rfl), .inr rfl,
        .inr (by rw [← doubleSegment.edge_rev (true, true)]; rfl)]
  have hlen : (ι.mapE false).length = 2 := by
    rw [← Path.length_edges doubleSegment, hperm.length_eq]; rfl
  omega

end Witnesses

end PaperLib.SerreGraph
