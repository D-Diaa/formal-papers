module

public import PaperLib.Combinatorics.SimpleGraph.Multigraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multigraph Walks, Bridges, Incidence Matrices, and Euler's Theorem

This module builds the walk, trail, path, cycle, connectivity, bridge, matrix, and Eulerian
traversability theory for canonical edge-indexed undirected multigraphs
`Combinatorics.Multigraph V E`.

## Main declarations

- `Combinatorics.Multigraph.Walk`: edge-explicit walks `Walk G u v` distinguishing parallel edges
  and self-loops, with `length`, `edges`, `support`, `edgeMultiset`, `copy`, `append`, `reverse`,
  `map`, and path extraction.
- `Combinatorics.Multigraph.Walk.IsTrail`, `Combinatorics.Multigraph.Walk.IsPath`,
  `Combinatorics.Multigraph.Walk.IsCycle`: trails (`edges.Nodup`), paths (`support.Nodup`), and
  cycles (allowing 1-cycles at loops and 2-cycles on parallel edges).
- `Combinatorics.Multigraph.Reachable`, `Combinatorics.Multigraph.ConnectedComponent`,
  `Combinatorics.Multigraph.Preconnected`, `Combinatorics.Multigraph.Connected`,
  `Combinatorics.Multigraph.IsActiveConnected`: connectivity and active connectivity on
  non-isolated vertices.
- `Combinatorics.Multigraph.IsBridge`, `Combinatorics.Multigraph.isBridge_iff`,
  `Combinatorics.Multigraph.isBridge_iff_not_mem_cycle`: edge-cut and cycle characterizations of
  multigraph bridges.
- `Combinatorics.Multigraph.degreeMatrix`, `Combinatorics.Multigraph.adjacencyMatrix`,
  `Combinatorics.Multigraph.laplacianMatrix`, `Combinatorics.Multigraph.unsignedIncidenceMatrix`,
  `Combinatorics.Multigraph.Orientation`, `Combinatorics.Multigraph.signedIncidenceMatrix`:
  unsigned incidence identity `B * Bᵀ = D + A` over `ZMod 2` (and over any `CommSemiring` for
  loopless multigraphs), and oriented signed incidence identity `B_O * B_Oᵀ = L` with real
  Laplacian quadratic form `xᵀ L x = ∑ e, (x (O.tgt e) - x (O.src e)) ^ 2 ≥ 0`.
- `Combinatorics.Multigraph.IsEulerianTrail`, `Combinatorics.Multigraph.IsEulerianCircuit`,
  `Combinatorics.Multigraph.exists_eulerianCircuit_iff`,
  `Combinatorics.Multigraph.exists_eulerianCircuit_at_iff`,
  `Combinatorics.Multigraph.exists_eulerianTrail_of_ne_iff`,
  `Combinatorics.Multigraph.exists_open_eulerianTrail_iff`: Euler's complete closed-circuit and
  two-odd-vertex open-trail characterizations for finite-edge multigraphs.
- `Combinatorics.Multigraph.konigsbergMultigraph`: the classical seven-bridge Königsberg
  multigraph, proved to admit neither an Eulerian circuit nor an open Eulerian trail, alongside
  positive Eulerian circuit and open-trail witnesses.

## Source correspondence

- `sec:mg_walks_eulerian`: overview of edge-explicit walks, incidence matrices, and Euler's theorem.
- `def:mg_walks`: `Combinatorics.Multigraph.Walk`, `Combinatorics.Multigraph.Walk.length`,
  `Combinatorics.Multigraph.Walk.edges`, `Combinatorics.Multigraph.Walk.support`,
  `Combinatorics.Multigraph.Walk.edgeMultiset`, `Combinatorics.Multigraph.Walk.append`,
  `Combinatorics.Multigraph.Walk.reverse`.
- `def:mg_trails_paths_cycles`: `Combinatorics.Multigraph.Walk.IsTrail`,
  `Combinatorics.Multigraph.Walk.IsPath`, `Combinatorics.Multigraph.Walk.IsCycle`,
  `Combinatorics.Multigraph.Walk.IsPath.isTrail`,
  `Combinatorics.Multigraph.Walk.exists_isPath_subset`,
  `Combinatorics.Multigraph.Walk.walkVertexDegree`,
  `Combinatorics.Multigraph.Walk.even_walkVertexDegree_iff`.
- `def:mg_connectivity_bridges`: `Combinatorics.Multigraph.Reachable`,
  `Combinatorics.Multigraph.ConnectedComponent`,
  `Combinatorics.Multigraph.connectedComponentEquivToSimpleGraph`,
  `Combinatorics.Multigraph.IsActiveConnected`, `Combinatorics.Multigraph.IsBridge`,
  `Combinatorics.Multigraph.isBridge_iff`, `Combinatorics.Multigraph.isBridge_iff_not_mem_cycle`.
- `thm:mg_incidence_matrices`: `Combinatorics.Multigraph.degreeMatrix`,
  `Combinatorics.Multigraph.adjacencyMatrix`, `Combinatorics.Multigraph.laplacianMatrix`,
  `Combinatorics.Multigraph.unsignedIncidenceMatrix`,
  `Combinatorics.Multigraph.unsignedIncidenceMatrix_mul_transpose_zmod_two`,
  `Combinatorics.Multigraph.unsignedIncidenceMatrix_mul_transpose_of_isLoopless`,
  `Combinatorics.Multigraph.Orientation`, `Combinatorics.Multigraph.signedIncidenceMatrix`,
  `Combinatorics.Multigraph.signedIncidenceMatrix_mul_transpose_of_isLoopless`,
  `Combinatorics.Multigraph.laplacianMatrix_real_quadForm_eq`,
  `Combinatorics.Multigraph.laplacianMatrix_real_quadForm_nonneg`.
- `thm:mg_eulerian`: `Combinatorics.Multigraph.IsEulerianTrail`,
  `Combinatorics.Multigraph.IsEulerianCircuit`,
  `Combinatorics.Multigraph.exists_eulerianCircuit_iff`,
  `Combinatorics.Multigraph.exists_eulerianCircuit_at_iff`,
  `Combinatorics.Multigraph.exists_eulerianTrail_of_ne_iff`,
  `Combinatorics.Multigraph.exists_open_eulerianTrail_iff`.
- `ex:mg_konigsberg`: `Combinatorics.Multigraph.konigsbergMultigraph`,
  `Combinatorics.Multigraph.konigsbergMultigraph_not_exists_eulerianCircuit`,
  `Combinatorics.Multigraph.konigsbergMultigraph_not_exists_open_eulerianTrail`,
  `Combinatorics.Multigraph.mixedMultigraph_exists_eulerianCircuit`,
  `Combinatorics.Multigraph.thetaMultigraph_exists_open_eulerianTrail`.
-/

public section

namespace Combinatorics

namespace Multigraph

universe u v u' v'

section Walks

variable {V : Type u} {E : Type v} {W : Type u'} {F : Type v'}

/-- An edge-explicit walk from `u` to `v` in a multigraph `G`. Recording each traversed edge
`e : E` distinguishes parallel edges and allows self-loop steps. -/
inductive Walk (G : Multigraph V E) : V → V → Type (max u v)
  /-- The trivial empty walk at vertex `u`. -/
  | nil {u : V} : Walk G u u
  /-- Prepend a single step along edge `e` linking `u` to `v` onto a walk from `v` to `w`. -/
  | cons {u v w : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w) : Walk G u w

namespace Walk

variable {G : Multigraph V E}

/-- The length (number of edge traversals) of a walk. -/
def length {u v : V} : Walk G u v → ℕ
  | .nil => 0
  | .cons _ _ p => p.length + 1

/-- The list of edges traversed by a walk in order. -/
def edges {u v : V} : Walk G u v → List E
  | .nil => []
  | .cons e _ p => e :: p.edges

/-- The list of vertices visited by a walk in order, including both endpoints. -/
def support {u v : V} : Walk G u v → List V
  | .nil => [u]
  | .cons _ _ p => u :: p.support

/-- The multiset of edges traversed by a walk. -/
def edgeMultiset {u v : V} (p : Walk G u v) : Multiset E :=
  Multiset.ofList p.edges

/-- Transport a walk along equalities of its endpoints. -/
def copy {u v u' v' : V} (p : Walk G u v) (hu : u = u') (hv : v = v') : Walk G u' v' :=
  hu ▸ hv ▸ p

/-- Concatenate two walks whose middle endpoint matches. -/
def append {u v w : V} : Walk G u v → Walk G v w → Walk G u w
  | .nil, q => q
  | .cons e h p, q => .cons e h (p.append q)

/-- Accumulator-based walk reversal. -/
def reverseAux {u v w : V} : Walk G u v → Walk G u w → Walk G v w
  | .nil, q => q
  | .cons e h p, q => p.reverseAux (.cons e h.symm q)

/-- Reverse a walk from `u` to `v` into a walk from `v` to `u`. -/
def reverse {u v : V} (p : Walk G u v) : Walk G v u :=
  p.reverseAux .nil

/-- Map a walk along a multigraph homomorphism `f : G.Hom H`. -/
def map {H : Multigraph W F} (f : G.Hom H) {u v : V} :
    Walk G u v → Walk H (f.toVertex u) (f.toVertex v)
  | .nil => .nil
  | .cons e h p => .cons (f.toEdge e) (f.map_isLink h) (p.map f)

@[simp, grind =] theorem length_nil {u : V} : (Walk.nil : Walk G u u).length = 0 := by rfl

@[simp, grind =] theorem length_cons {u v w : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w) :
    (Walk.cons e h p).length = p.length + 1 := by rfl

@[simp, grind =] theorem edges_nil {u : V} : (Walk.nil : Walk G u u).edges = [] := by rfl

@[simp, grind =] theorem edges_cons {u v w : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w) :
    (Walk.cons e h p).edges = e :: p.edges := by rfl

@[simp, grind =] theorem support_nil {u : V} : (Walk.nil : Walk G u u).support = [u] := by rfl

@[simp, grind =] theorem support_cons {u v w : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w) :
    (Walk.cons e h p).support = u :: p.support := by rfl

theorem edgeMultiset_def {u v : V} (p : Walk G u v) :
    p.edgeMultiset = Multiset.ofList p.edges := by rfl

@[simp, grind =] theorem copy_rfl_rfl {u v : V} (p : Walk G u v) : p.copy rfl rfl = p := by rfl

@[simp, grind =] theorem length_copy {u v u' v' : V} (p : Walk G u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).length = p.length := by subst hu; subst hv; rfl

@[simp, grind =] theorem edges_copy {u v u' v' : V} (p : Walk G u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).edges = p.edges := by subst hu; subst hv; rfl

@[simp, grind =] theorem support_copy {u v u' v' : V} (p : Walk G u v) (hu : u = u') (hv : v = v') :
    (p.copy hu hv).support = p.support := by subst hu; subst hv; rfl

@[simp, grind =] theorem nil_append {u v : V} (p : Walk G u v) :
    (Walk.nil : Walk G u u).append p = p := by rfl

@[simp, grind =] theorem cons_append {u v w z : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w)
    (q : Walk G w z) : (Walk.cons e h p).append q = Walk.cons e h (p.append q) := by rfl

@[simp, grind =] theorem append_nil {u v : V} (p : Walk G u v) : p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem append_assoc {u v w z : V} (p : Walk G u v) (q : Walk G v w) (r : Walk G w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem length_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]; omega

@[simp, grind =] theorem edges_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem edgeMultiset_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edgeMultiset = p.edgeMultiset + q.edgeMultiset := by
  simp [edgeMultiset]

@[simp, grind =] theorem support_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).support = p.support ++ q.support.tail := by
  induction p with
  | nil => cases q <;> simp
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem length_edges {u v : V} (p : Walk G u v) : p.edges.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem length_support {u v : V} (p : Walk G u v) :
    p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

theorem start_mem_support {u v : V} (p : Walk G u v) : u ∈ p.support := by
  cases p <;> simp

theorem end_mem_support {u v : V} (p : Walk G u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

theorem mem_support_of_mem_edges {u v x : V} {e : E} (p : Walk G u v)
    (he : e ∈ p.edges) (hx : x ∈ G.ends e) : x ∈ p.support := by
  induction p with
  | nil => simp at he
  | cons _ h p ih =>
    simp only [edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [h.ends_eq, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · simp
      · exact List.mem_cons_of_mem _ p.start_mem_support
    · exact List.mem_cons_of_mem _ (ih he')

@[simp, grind =] theorem reverseAux_append {u v w z : V} (p : Walk G u v) (q : Walk G u w)
    (r : Walk G w z) : (p.reverseAux q).append r = p.reverseAux (q.append r) := by
  induction p with
  | nil => rfl
  | cons e h p ih => exact ih (.cons e h.symm q)

theorem reverseAux_eq_reverse_append {u v w : V} (p : Walk G u v) (q : Walk G u w) :
    p.reverseAux q = p.reverse.append q := by
  rw [reverse, reverseAux_append]; rfl

@[simp, grind =] theorem reverse_nil {u : V} : (Walk.nil : Walk G u u).reverse = Walk.nil := by rfl

@[simp, grind =] theorem reverse_cons {u v w : V} (e : E) (h : G.IsLink e u v) (p : Walk G v w) :
    (Walk.cons e h p).reverse = p.reverse.append (Walk.cons e h.symm .nil) := by
  rw [reverse, reverseAux, reverseAux_eq_reverse_append]

@[simp, grind =] theorem reverse_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).reverse = q.reverse.append p.reverse := by
  induction p with
  | nil => simp
  | cons _ _ _ ih => simp [ih, append_assoc]

@[simp, grind =] theorem length_reverse {u v : V} (p : Walk G u v) :
    p.reverse.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem edges_reverse {u v : V} (p : Walk G u v) :
    p.reverse.edges = p.edges.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem edgeMultiset_reverse {u v : V} (p : Walk G u v) :
    p.reverse.edgeMultiset = p.edgeMultiset := by
  simp [edgeMultiset]

@[simp, grind =] theorem support_reverse {u v : V} (p : Walk G u v) :
    p.reverse.support = p.support.reverse := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ih]

@[simp, grind =] theorem reverse_reverse {u v : V} (p : Walk G u v) : p.reverse.reverse = p := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [reverse_cons, reverse_append, ih]

@[simp, grind =] theorem length_map {H : Multigraph W F} (f : G.Hom H) {u v : V} (p : Walk G u v) :
    (p.map f).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [map, ih]

@[simp, grind =] theorem edges_map {H : Multigraph W F} (f : G.Hom H) {u v : V} (p : Walk G u v) :
    (p.map f).edges = p.edges.map f.toEdge := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [map, ih]

@[simp, grind =] theorem support_map {H : Multigraph W F} (f : G.Hom H) {u v : V} (p : Walk G u v) :
    (p.map f).support = p.support.map f.toVertex := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [map, ih]

/-- Split a walk `p : Walk G u v` at any vertex `x ∈ p.support` into a prefix and suffix whose
edges concatenate to `p.edges`. -/
theorem splitAt_support {u v x : V} (p : Walk G u v) (hx : x ∈ p.support) :
    ∃ (p₁ : Walk G u x) (p₂ : Walk G x v),
      p.edges = p₁.edges ++ p₂.edges ∧ p.length = p₁.length + p₂.length := by
  induction p with
  | nil =>
    simp only [support_nil, List.mem_singleton] at hx
    subst hx; exact ⟨.nil, .nil, rfl, rfl⟩
  | cons e h p ih =>
    simp only [support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨.nil, .cons e h p, rfl, by simp⟩
    · rcases ih hx' with ⟨p₁, p₂, hedges, hlen⟩
      exact ⟨.cons e h p₁, p₂, by simp [hedges], by simp [hlen]; omega⟩

/-- Rotate a closed walk `p : Walk G u u` to any base vertex `x ∈ p.support`, preserving the
edge multiset (as a list permutation) and length. -/
theorem rotateClosed {u x : V} (p : Walk G u u) (hx : x ∈ p.support) :
    ∃ q : Walk G x x, q.edges.Perm p.edges ∧ q.length = p.length := by
  rcases p.splitAt_support hx with ⟨p₁, p₂, hedges, hlen⟩
  refine ⟨p₂.append p₁, ?_, by simp [hlen]; omega⟩
  rw [edges_append, hedges]; exact List.perm_append_comm

/-- Split a walk `p : Walk G u v` at any edge `e ∈ p.edges` into prefix, single step along `e`,
and suffix. -/
theorem splitAt_edge {u v : V} {e : E} (p : Walk G u v) (he : e ∈ p.edges) :
    ∃ (a b : V) (_ : G.IsLink e a b) (p₁ : Walk G u a) (p₂ : Walk G b v),
      p.edges = p₁.edges ++ e :: p₂.edges := by
  induction p with
  | nil => simp at he
  | cons e' h p ih =>
    simp only [edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · exact ⟨_, _, h, .nil, p, rfl⟩
    · rcases ih he' with ⟨a, b, hlink, p₁, p₂, hedges⟩
      exact ⟨a, b, hlink, .cons e' h p₁, p₂, by simp [hedges]⟩

/-- Lift a walk in `G.deleteEdges S` into `G` by forgetting the edge exclusion proof. -/
def ofDeleteEdges {S : Set E} {u v : V} : Walk (G.deleteEdges S) u v → Walk G u v
  | .nil => .nil
  | .cons e h p => .cons e.1 ((G.deleteEdges_isLink_iff S).1 h) (ofDeleteEdges p)

@[simp, grind =] theorem edges_ofDeleteEdges {S : Set E} {u v : V}
    (p : Walk (G.deleteEdges S) u v) : (ofDeleteEdges p).edges = p.edges.map Subtype.val := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ofDeleteEdges, ih]

@[simp, grind =] theorem length_ofDeleteEdges {S : Set E} {u v : V}
    (p : Walk (G.deleteEdges S) u v) : (ofDeleteEdges p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ofDeleteEdges, ih]

@[simp, grind =] theorem support_ofDeleteEdges {S : Set E} {u v : V}
    (p : Walk (G.deleteEdges S) u v) : (ofDeleteEdges p).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [ofDeleteEdges, ih]

/-- Restrict a walk in `G` whose edges avoid `S` to a walk in `G.deleteEdges S`. -/
def toDeleteEdges {S : Set E} {u v : V} :
    (p : Walk G u v) → (∀ e ∈ p.edges, e ∉ S) → Walk (G.deleteEdges S) u v
  | .nil, _ => .nil
  | .cons e h p, hp =>
    .cons ⟨e, hp e (by simp)⟩ ((G.deleteEdges_isLink_iff S).2 h)
      (toDeleteEdges p fun e' he' ↦ hp e' (by simp [he']))

theorem edges_toDeleteEdges_map {S : Set E} {u v : V} (p : Walk G u v)
    (hp : ∀ e ∈ p.edges, e ∉ S) : (toDeleteEdges p hp).edges.map Subtype.val = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ _ ih => simp [toDeleteEdges, ih]

/-- A walk is a trail if it traverses no edge more than once (`p.edges.Nodup`). -/
def IsTrail {u v : V} (p : Walk G u v) : Prop :=
  p.edges.Nodup

/-- A walk is a path if all vertices in its support are pairwise distinct. -/
def IsPath {u v : V} (p : Walk G u v) : Prop :=
  p.support.Nodup

/-- A closed walk is a cycle if it is a nonempty trail whose tail support has no repeated
vertices (allowing 1-cycles at self-loops and 2-cycles on parallel edges). -/
def IsCycle {u : V} (p : Walk G u u) : Prop :=
  p.IsTrail ∧ 0 < p.length ∧ p.support.tail.Nodup

@[simp, grind =] theorem isTrail_iff {u v : V} (p : Walk G u v) : p.IsTrail ↔ p.edges.Nodup :=
  Iff.rfl

@[simp, grind =] theorem isPath_iff {u v : V} (p : Walk G u v) : p.IsPath ↔ p.support.Nodup :=
  Iff.rfl

theorem isCycle_iff {u : V} (p : Walk G u u) :
    p.IsCycle ↔ p.IsTrail ∧ 0 < p.length ∧ p.support.tail.Nodup := Iff.rfl

/-- Every path in a multigraph is a trail. -/
theorem IsPath.isTrail {u v : V} {p : Walk G u v} (hp : p.IsPath) : p.IsTrail := by
  induction p with
  | nil => simp [IsTrail]
  | cons e h p ih =>
    rw [isPath_iff, support_cons, List.nodup_cons] at hp
    rw [isTrail_iff, edges_cons, List.nodup_cons]
    exact ⟨fun he ↦ hp.1 (p.mem_support_of_mem_edges he h.left_mem), ih hp.2⟩

theorem IsTrail.reverse {u v : V} {p : Walk G u v} (hp : p.IsTrail) : p.reverse.IsTrail := by
  simpa [IsTrail, edges_reverse] using hp

theorem IsTrail.length_le_card [Fintype E] {u v : V} {p : Walk G u v} (hp : p.IsTrail) :
    p.length ≤ Fintype.card E := by
  rw [← p.length_edges]
  exact List.Nodup.length_le_card hp

private theorem eq_start_or_exists_edge_of_mem_support {a b : V} (r : Walk G a b) {y : V}
    (hy : y ∈ r.support) : y = a ∨ ∃ e₀ ∈ r.edges, y ∈ G.ends e₀ := by
  induction r with
  | nil => simp only [support_nil, List.mem_singleton] at hy; exact Or.inl hy
  | cons e₀ h₀ _ ih =>
    simp only [support_cons, List.mem_cons] at hy
    rcases hy with rfl | hy'
    · exact Or.inl rfl
    · rcases ih hy' with rfl | ⟨e'', he'', hy''⟩
      · exact Or.inr ⟨e₀, by simp, h₀.right_mem⟩
      · exact Or.inr ⟨e'', List.mem_cons_of_mem _ he'', hy''⟩

/-- Every walk from `u` to `v` contains a path from `u` to `v` using a subset of its edges. -/
theorem exists_isPath_subset {u v : V} (p : Walk G u v) :
    ∃ q : Walk G u v, q.IsPath ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
  suffices ∀ n : ℕ, ∀ {u v : V} (p : Walk G u v), p.length ≤ n →
      ∃ q : Walk G u v,
        q.IsPath ∧ (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ x ∈ q.support, x ∈ p.support) by
    rcases this p.length p le_rfl with ⟨q, hpath, hedges, _⟩
    exact ⟨q, hpath, hedges⟩
  intro n
  induction n with
  | zero =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp [IsPath], by simp, by simp⟩
    | cons _ _ _ => simp at hp
  | succ n ih =>
    intro u v p hp
    cases p with
    | nil => exact ⟨.nil, by simp [IsPath], by simp, by simp⟩
    | cons e h p' =>
      by_cases hu : u ∈ p'.support
      · rcases p'.splitAt_support hu with ⟨p₁, p₂, hedges, hlen⟩
        have hp₂ : p₂.length ≤ n := by simp only [length_cons] at hp; omega
        rcases ih p₂ hp₂ with ⟨q, hqpath, hqedges, hqsupp⟩
        refine ⟨q, hqpath, fun e' he' ↦ ?_, fun x hx ↦ ?_⟩
        · exact List.mem_cons_of_mem _ (hedges ▸ List.mem_append_right _ (hqedges e' he'))
        · have hmem₂ : x ∈ p₂.support := hqsupp x hx
          cases p₂ with
          | nil =>
            simp only [support_nil, List.mem_singleton] at hmem₂
            subst hmem₂; exact List.mem_cons_self
          | cons e₂ h₂ p₂' =>
            simp only [support_cons, List.mem_cons] at hmem₂
            rcases hmem₂ with rfl | hmem₂'
            · exact List.mem_cons_self
            · rcases eq_start_or_exists_edge_of_mem_support p₂' hmem₂' with rfl | ⟨e'', he'', hx''⟩
              · exact List.mem_cons_of_mem _
                  (p'.mem_support_of_mem_edges (by rw [hedges]; simp) h₂.right_mem)
              · exact List.mem_cons_of_mem _
                  (p'.mem_support_of_mem_edges (by rw [hedges]; simp [he'']) hx'')
      · have hp' : p'.length ≤ n := by simp only [length_cons] at hp; omega
        rcases ih p' hp' with ⟨q, hqpath, hqedges, hqsupp⟩
        refine ⟨.cons e h q, ?_, ?_, ?_⟩
        · rw [isPath_iff, support_cons, List.nodup_cons]
          exact ⟨fun huq ↦ hu (hqsupp u huq), hqpath⟩
        · intro e' he'
          simp only [edges_cons, List.mem_cons] at he'
          rcases he' with rfl | he''
          · simp
          · exact List.mem_cons_of_mem _ (hqedges e' he'')
        · intro x hx
          simp only [support_cons, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hqsupp x hx')

/-- Total incidence weight of the edges traversed by walk `p` at vertex `x`. -/
noncomputable def walkVertexDegree {u v : V} (p : Walk G u v) (x : V) : ℕ :=
  (p.edges.map (G.edgeIncidenceCount x)).sum

@[simp, grind =] theorem walkVertexDegree_nil {u : V} (x : V) :
    (Walk.nil : Walk G u u).walkVertexDegree x = 0 := by rfl

@[simp, grind =] theorem walkVertexDegree_cons {u v w : V} (e : E) (h : G.IsLink e u v)
    (p : Walk G v w) (x : V) :
    (Walk.cons e h p).walkVertexDegree x = G.edgeIncidenceCount x e + p.walkVertexDegree x := by
  rfl

theorem walkVertexDegree_append {u v w : V} (p : Walk G u v) (q : Walk G v w) (x : V) :
    (p.append q).walkVertexDegree x = p.walkVertexDegree x + q.walkVertexDegree x := by
  simp [walkVertexDegree, edges_append]

/-- Parity invariant of any multigraph walk: the edge-incidence contribution of a walk from `u`
to `v` at vertex `x` has the same parity as `1_{x = u} + 1_{x = v}`. -/
theorem walkVertexDegree_zmod_two [DecidableEq V] {u v : V} (p : Walk G u v) (x : V) :
    ((p.walkVertexDegree x : ℕ) : ZMod 2) =
      (if u = x then (1 : ZMod 2) else 0) + (if v = x then 1 else 0) := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  induction p with
  | nil =>
    simp only [walkVertexDegree_nil, Nat.cast_zero]
    split_ifs <;> simp [← two_mul, htwo]
  | cons e h p ih =>
    rw [walkVertexDegree_cons, Nat.cast_add, ih, G.edgeIncidenceCount_of_isLink h x, Nat.cast_add]
    have hc : ∀ a : V, ((if a = x then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
        if a = x then (1 : ZMod 2) else 0 := fun a ↦ by split_ifs <;> simp
    rw [hc, hc]
    split_ifs <;> simp [← two_mul, htwo]

/-- A walk's incidence degree at `x` is even iff `x` is not a distinct endpoint of the walk. -/
theorem even_walkVertexDegree_iff {u v : V} (p : Walk G u v) (x : V) :
    Even (p.walkVertexDegree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v) := by
  classical
  have hz : Even (p.walkVertexDegree x) ↔ ((p.walkVertexDegree x : ℕ) : ZMod 2) = 0 := by
    rw [even_iff_two_dvd, ZMod.natCast_eq_zero_iff]
  rw [hz, walkVertexDegree_zmod_two]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h20 : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases huv : u = v
  · subst huv; by_cases hxu : u = x <;> simp [hxu, h20]
  · by_cases hxu : u = x <;> by_cases hxv : v = x
    · exact absurd (hxu.trans hxv.symm) huv
    · subst hxu; simp [huv, hxv, h10]
    · subst hxv; simp [huv, h10]
    · simp [hxu, hxv, huv, Ne.symm hxu, Ne.symm hxv]

theorem even_walkVertexDegree_closed {u : V} (p : Walk G u u) (x : V) :
    Even (p.walkVertexDegree x) :=
  (p.even_walkVertexDegree_iff x).2 fun h ↦ absurd rfl h

theorem IsTrail.walkVertexDegree_eq_sum_filter [Fintype E] {u v : V} {p : Walk G u v}
    (hp : p.IsTrail) (x : V) [DecidablePred (· ∈ p.edges)] :
    p.walkVertexDegree x =
      ∑ e ∈ Finset.univ.filter (· ∈ p.edges), G.edgeIncidenceCount x e := by
  classical
  have htoFinset : Finset.univ.filter (· ∈ p.edges) = p.edges.toFinset := by ext e; simp
  rw [htoFinset, walkVertexDegree, List.sum_toFinset _ hp]

theorem IsTrail.walkVertexDegree_add_deleteEdges [Fintype E] {u v : V} {p : Walk G u v}
    (hp : p.IsTrail) [Fintype {e : E // e ∉ {e | e ∈ p.edges}}] (x : V) :
    (G.deleteEdges {e | e ∈ p.edges}).vertexDegree x + p.walkVertexDegree x =
      G.vertexDegree x := by
  classical
  rw [hp.walkVertexDegree_eq_sum_filter]
  exact G.deleteEdges_vertexDegree_add {e | e ∈ p.edges} x

end Walk

end Walks

section ConnectivityAndBridges

variable {V : Type u} {E : Type v}

/-- Vertex `v` is reachable from `u` in `G` if there exists a multigraph walk from `u` to `v`. -/
def Reachable (G : Multigraph V E) (u v : V) : Prop :=
  Nonempty (Walk G u v)

theorem reachable_iff (G : Multigraph V E) {u v : V} :
    G.Reachable u v ↔ Nonempty (Walk G u v) := Iff.rfl

theorem Reachable.refl (G : Multigraph V E) (u : V) : G.Reachable u u := ⟨.nil⟩

theorem Reachable.symm {G : Multigraph V E} {u v : V} (h : G.Reachable u v) : G.Reachable v u :=
  h.elim fun p ↦ ⟨p.reverse⟩

theorem Reachable.trans {G : Multigraph V E} {u v w : V}
    (h₁ : G.Reachable u v) (h₂ : G.Reachable v w) : G.Reachable u w :=
  h₁.elim fun p ↦ h₂.elim fun q ↦ ⟨p.append q⟩

theorem reachable_iff_toSimpleGraph_reachable (G : Multigraph V E) {u v : V} :
    G.Reachable u v ↔ G.toSimpleGraph.Reachable u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons u v w e h p ih =>
      by_cases huv : u = v
      · subst huv; exact ih
      · exact (SimpleGraph.Adj.reachable
          ((G.toSimpleGraph_adj).2 ((G.adj_iff).2 ⟨huv, e, h.ends_eq⟩))).trans ih
  · rintro ⟨p⟩
    induction p with
    | nil => exact Reachable.refl G _
    | cons h p ih =>
      rcases ((G.adj_iff).1 ((G.toSimpleGraph_adj).1 h)).2 with ⟨e, he⟩
      exact Reachable.trans ((G.reachable_iff).2 ⟨Walk.cons e ((G.isLink_iff).2 he) .nil⟩) ih

/-- The type of connected components of a multigraph `G`, as the quotient of `V` by
`G.Reachable`. -/
def ConnectedComponent (G : Multigraph V E) : Type u :=
  Quot G.Reachable

/-- The canonical projection sending each vertex to its connected component. -/
def connectedComponentMk (G : Multigraph V E) (v : V) : G.ConnectedComponent :=
  Quot.mk G.Reachable v

theorem connectedComponentMk_eq_iff (G : Multigraph V E) {u v : V} :
    G.connectedComponentMk u = G.connectedComponentMk v ↔ G.Reachable u v := by
  refine Quot.eq.trans ⟨fun h ↦ ?_, Relation.EqvGen.rel _ _⟩
  induction h with
  | rel _ _ h => exact h
  | refl _ => exact Reachable.refl G _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Connected components of a multigraph coincide canonically with connected components of its
underlying simple graph. -/
def connectedComponentEquivToSimpleGraph (G : Multigraph V E) :
    G.ConnectedComponent ≃ G.toSimpleGraph.ConnectedComponent where
  toFun := Quot.lift G.toSimpleGraph.connectedComponentMk fun _ _ h ↦
    SimpleGraph.ConnectedComponent.sound ((G.reachable_iff_toSimpleGraph_reachable).1 h)
  invFun := Quot.lift G.connectedComponentMk fun _ _ h ↦
    Quot.sound ((G.reachable_iff_toSimpleGraph_reachable).2 h)
  left_inv x := by induction x using Quot.ind with | _ v => rfl
  right_inv x := by induction x using Quot.ind with | _ v => rfl

/-- A multigraph is preconnected if every pair of vertices is mutually reachable. -/
def Preconnected (G : Multigraph V E) : Prop :=
  ∀ u v : V, G.Reachable u v

/-- A multigraph is connected if its vertex set is nonempty and it is preconnected. -/
def Connected (G : Multigraph V E) : Prop :=
  Nonempty V ∧ G.Preconnected

/-- A multigraph is actively connected if every pair of non-isolated vertices is mutually
reachable. -/
def IsActiveConnected (G : Multigraph V E) : Prop :=
  ∀ u v : V, ¬ G.IsIsolated u → ¬ G.IsIsolated v → G.Reachable u v

theorem isActiveConnected_iff (G : Multigraph V E) :
    G.IsActiveConnected ↔ ∀ u v : V, ¬ G.IsIsolated u → ¬ G.IsIsolated v → G.Reachable u v :=
  Iff.rfl

theorem Preconnected.isActiveConnected {G : Multigraph V E} (hG : G.Preconnected) :
    G.IsActiveConnected := fun u v _ _ ↦ hG u v

theorem Connected.isActiveConnected {G : Multigraph V E} (hG : G.Connected) :
    G.IsActiveConnected := hG.2.isActiveConnected

/-- An edge `e` of `G` is a bridge if deleting `e` disconnects its endpoints. -/
def IsBridge (G : Multigraph V E) (e : E) : Prop :=
  ∀ u v : V, G.IsLink e u v → ¬ (G.deleteEdges {e}).Reachable u v

theorem not_isBridge_of_isLoop (G : Multigraph V E) {e : E} (he : G.IsLoop e) :
    ¬ G.IsBridge e := by
  rcases (G.isLoop_iff_exists).1 he with ⟨v, hv⟩
  exact fun hbr ↦ hbr v v ((G.isLink_iff).2 hv) (Reachable.refl _ v)

/-- Edge-cut characterization of multigraph bridges: `e` is a bridge iff there exists a vertex cut
`S ⊆ V` crossed uniquely by `e`. -/
theorem isBridge_iff (G : Multigraph V E) (e : E) :
    G.IsBridge e ↔
      ∃ S : Set V, ∀ e' : E, (∃ u ∈ S, ∃ v ∉ S, G.IsLink e' u v) ↔ e' = e := by
  constructor
  · intro hbr
    rcases G.exists_isLink e with ⟨a, b, hab⟩
    refine ⟨{w : V | (G.deleteEdges {e}).Reachable a w}, fun e' ↦ ?_⟩
    constructor
    · rintro ⟨u, hu, v, hv, hlink⟩
      by_contra hne
      have hstep : (G.deleteEdges {e}).Reachable u v :=
        ⟨Walk.cons ⟨e', by simpa using hne⟩ ((G.deleteEdges_isLink_iff {e}).2 hlink) .nil⟩
      exact hv (hu.trans hstep)
    · rintro rfl
      exact ⟨a, Reachable.refl _ a, b, hbr a b hab, hab⟩
  · rintro ⟨S, hS⟩ u v huv ⟨p⟩
    rcases (hS e).2 rfl with ⟨x, hxS, y, hyS, hxy⟩
    have hstay : ∀ {w₁ w₂ : V} (q : Walk (G.deleteEdges {e}) w₁ w₂), w₁ ∈ S → w₂ ∈ S := by
      intro w₁ w₂ q
      induction q with
      | nil => exact _root_.id
      | cons e' h' q ih =>
        intro hw₁; apply ih; by_contra hw'
        exact e'.2 ((hS e'.1).1 ⟨_, hw₁, _, hw', (G.deleteEdges_isLink_iff {e}).1 h'⟩)
    rcases Sym2.eq_iff.1 (huv.ends_eq.symm.trans hxy.ends_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hyS (hstay p hxS)
    · exact hyS (hstay p.reverse hxS)

/-- Cycle characterization of multigraph bridges: `e` is a bridge iff `e` lies on no cycle of `G`.
-/
theorem isBridge_iff_not_mem_cycle (G : Multigraph V E) (e : E) :
    G.IsBridge e ↔ ¬ ∃ (w : V) (p : Walk G w w), p.IsCycle ∧ e ∈ p.edges := by
  constructor
  · rintro hbr ⟨w, p, hcyc, he⟩
    rcases p.splitAt_edge he with ⟨a, b, hlink, p₁, p₂, hedges⟩
    have hnodup : (p₁.edges ++ e :: p₂.edges).Nodup := hedges ▸ hcyc.1
    rw [List.nodup_append] at hnodup
    have he₁ : e ∉ p₁.edges := fun h ↦ hnodup.2.2 e h e (by simp) rfl
    have he₂ : e ∉ p₂.edges := (List.nodup_cons.1 hnodup.2.1).1
    have hq : ∀ e' ∈ (p₂.append p₁).edges, e' ∉ ({e} : Set E) := by
      intro e' he' hEq
      have hEq' : e' = e := hEq
      subst hEq'
      rw [Walk.edges_append, List.mem_append] at he'
      exact he'.elim he₂ he₁
    exact hbr a b hlink ⟨((p₂.append p₁).toDeleteEdges hq).reverse⟩
  · intro hnocyc u v huv ⟨q⟩
    rcases q.exists_isPath_subset with ⟨qpath, hpath, _⟩
    let q' : Walk G u v := Walk.ofDeleteEdges qpath
    have henot : e ∉ q'.edges := by
      intro hmem
      rw [Walk.edges_ofDeleteEdges, List.mem_map] at hmem
      rcases hmem with ⟨⟨e', he'⟩, _, hEq⟩
      exact he' hEq
    have hq'path : q'.IsPath := by
      simpa [Walk.IsPath, q', Walk.support_ofDeleteEdges] using hpath
    have hcyc : (Walk.cons e huv.symm q').IsCycle := by
      refine ⟨?_, by simp, by simpa [Walk.support_cons] using hq'path⟩
      rw [Walk.isTrail_iff, Walk.edges_cons, List.nodup_cons]
      exact ⟨henot, hq'path.isTrail⟩
    exact hnocyc ⟨v, Walk.cons e huv.symm q', hcyc, by simp⟩

end ConnectivityAndBridges

section IncidenceMatrices

open scoped Matrix

variable {V : Type u} {E : Type v}

/-- The diagonal degree matrix `D(G)` of a finite-edge multigraph `G` over a semiring `R`. -/
noncomputable def degreeMatrix (R : Type*) [Semiring R] [Fintype E]
    (G : Multigraph V E) : Matrix V V R := by
  classical
  exact Matrix.diagonal fun v : V ↦ (G.vertexDegree v : R)

/-- The off-diagonal adjacency matrix `A(G)` of a finite-edge multigraph `G` over a semiring `R`,
with entry `G.edgeMultiplicity u v` for `u ≠ v` and `0` on the diagonal. -/
noncomputable def adjacencyMatrix (R : Type*) [Semiring R] [Fintype E]
    (G : Multigraph V E) : Matrix V V R := by
  classical
  exact Matrix.of fun u v ↦ if u = v then 0 else (G.edgeMultiplicity u v : R)

/-- The combinatorial Laplacian matrix `L(G) = D(G) - A(G)` of a finite-edge multigraph `G` over a
ring `R`. -/
noncomputable def laplacianMatrix (R : Type*) [Ring R] [Fintype E]
    (G : Multigraph V E) : Matrix V V R :=
  G.degreeMatrix R - G.adjacencyMatrix R

/-- The unsigned incidence matrix `B(G) : Matrix V E R` with entry `G.edgeIncidenceCount v e`
(counting loops with weight `2`). -/
noncomputable def unsignedIncidenceMatrix (R : Type*) [Semiring R]
    (G : Multigraph V E) : Matrix V E R :=
  Matrix.of fun v e ↦ (G.edgeIncidenceCount v e : R)

theorem degreeMatrix_apply [DecidableEq V] {R : Type*} [Semiring R] [Fintype E]
    (G : Multigraph V E) (u v : V) :
    G.degreeMatrix R u v = if u = v then (G.vertexDegree u : R) else 0 := by
  classical
  simp only [degreeMatrix, Matrix.diagonal_apply]
  split_ifs <;> rfl

theorem adjacencyMatrix_apply [DecidableEq V] {R : Type*} [Semiring R] [Fintype E]
    (G : Multigraph V E) (u v : V) :
    G.adjacencyMatrix R u v = if u = v then 0 else (G.edgeMultiplicity u v : R) := by
  classical
  simp only [adjacencyMatrix, Matrix.of_apply]
  split_ifs <;> rfl

theorem laplacianMatrix_def {R : Type*} [Ring R] [Fintype E] (G : Multigraph V E) :
    G.laplacianMatrix R = G.degreeMatrix R - G.adjacencyMatrix R := by rfl

@[simp, grind =] theorem unsignedIncidenceMatrix_apply {R : Type*} [Semiring R]
    (G : Multigraph V E) (v : V) (e : E) :
    G.unsignedIncidenceMatrix R v e = (G.edgeIncidenceCount v e : R) := by rfl

private theorem edgeIncidenceCount_mul_of_ne [DecidableEq V] (G : Multigraph V E)
    {u v : V} (huv : u ≠ v) (e : E) :
    G.edgeIncidenceCount u e * G.edgeIncidenceCount v e =
      if G.ends e = s(u, v) then 1 else 0 := by
  rcases G.exists_isLink e with ⟨a, b, hab⟩
  rw [G.edgeIncidenceCount_of_isLink hab u, G.edgeIncidenceCount_of_isLink hab v, hab.ends_eq]
  simp only [Sym2.eq_iff]
  by_cases hau : a = u <;> by_cases hbu : b = u <;> by_cases hav : a = v <;> by_cases hbv : b = v
  all_goals first
    | exact absurd (hau.symm.trans hav) huv
    | exact absurd (hbu.symm.trans hbv) huv
    | simp [hau, hbu, hav, hbv, huv, huv.symm]

/-- Modulo `2`, every finite-edge multigraph (including multigraphs with self-loops) satisfies
`B * Bᵀ = D + A`. -/
theorem unsignedIncidenceMatrix_mul_transpose_zmod_two [Fintype E] (G : Multigraph V E) :
    G.unsignedIncidenceMatrix (ZMod 2) * (G.unsignedIncidenceMatrix (ZMod 2))ᵀ =
      G.degreeMatrix (ZMod 2) + G.adjacencyMatrix (ZMod 2) := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedIncidenceMatrix_apply,
    Matrix.add_apply, degreeMatrix_apply, adjacencyMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, add_zero, vertexDegree_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsq : ∀ x : ZMod 2, x * x = x := by decide
    exact hsq _
  · simp only [huv, ↓reduceIte, zero_add, edgeMultiplicity_def, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Nat.cast_mul, G.edgeIncidenceCount_mul_of_ne huv e]

/-- For a loopless finite-edge multigraph `G`, `B * Bᵀ = D + A` holds over every commutative
semiring `R`. -/
theorem unsignedIncidenceMatrix_mul_transpose_of_isLoopless {R : Type*} [CommSemiring R]
    [Fintype E] (G : Multigraph V E) (hG : G.IsLoopless) :
    G.unsignedIncidenceMatrix R * (G.unsignedIncidenceMatrix R)ᵀ =
      G.degreeMatrix R + G.adjacencyMatrix R := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, unsignedIncidenceMatrix_apply,
    Matrix.add_apply, degreeMatrix_apply, adjacencyMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, add_zero, vertexDegree_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [edgeIncidenceCount_def]
    have hnl : G.ends e ≠ s(u, u) := fun hEq ↦ (G.isLoopless_iff).1 hG e (by simp [hEq])
    simp only [hnl, ↓reduceIte]
    split_ifs <;> simp
  · simp only [huv, ↓reduceIte, zero_add, edgeMultiplicity_def, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← Nat.cast_mul, G.edgeIncidenceCount_mul_of_ne huv e]

/-- An orientation of an undirected multigraph `G`, assigning a source and target vertex to every
edge consistent with `G.ends`. -/
@[ext]
structure Orientation (G : Multigraph V E) : Type (max u v) where
  /-- The source endpoint of each edge. -/
  src : E → V
  /-- The target endpoint of each edge. -/
  tgt : E → V
  /-- Compatibility with the undirected endpoint pair. -/
  ends_eq : ∀ e : E, G.ends e = s(src e, tgt e)

/-- Every multigraph admits at least one orientation. -/
theorem exists_orientation (G : Multigraph V E) : Nonempty G.Orientation := by
  have h : ∀ e : E, ∃ p : V × V, G.ends e = s(p.1, p.2) := fun e ↦ by
    rcases G.exists_isLink e with ⟨a, b, hab⟩
    exact ⟨(a, b), hab.ends_eq⟩
  choose f hf using h
  exact ⟨{ src := fun e ↦ (f e).1, tgt := fun e ↦ (f e).2, ends_eq := hf }⟩

/-- The signed incidence matrix `B_O : Matrix V E R` of an orientation `O` of `G`, assigning `+1`
at `O.tgt e`, `-1` at `O.src e`, and `0` for self-loops and non-incident vertices. -/
noncomputable def signedIncidenceMatrix (R : Type*) [Ring R] {G : Multigraph V E}
    (O : G.Orientation) : Matrix V E R := by
  classical
  exact Matrix.of fun v e ↦ (if O.tgt e = v then (1 : R) else 0) - if O.src e = v then 1 else 0

theorem signedIncidenceMatrix_apply [DecidableEq V] {R : Type*} [Ring R] {G : Multigraph V E}
    (O : G.Orientation) (v : V) (e : E) :
    signedIncidenceMatrix R O v e =
      (if O.tgt e = v then (1 : R) else 0) - if O.src e = v then 1 else 0 := by
  classical
  simp only [signedIncidenceMatrix, Matrix.of_apply]
  congr 1 <;> split_ifs <;> rfl

/-- For any loopless finite-edge multigraph `G` and any orientation `O`, the signed incidence
matrix factors the combinatorial Laplacian as `B_O * B_Oᵀ = L(G)` over every commutative ring
`R` (in particular over `ℝ`). -/
theorem signedIncidenceMatrix_mul_transpose_of_isLoopless {R : Type*} [CommRing R] [Fintype E]
    {G : Multigraph V E} (hG : G.IsLoopless) (O : G.Orientation) :
    signedIncidenceMatrix R O * (signedIncidenceMatrix R O)ᵀ = G.laplacianMatrix R := by
  classical
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, signedIncidenceMatrix_apply,
    laplacianMatrix_def, Matrix.sub_apply, degreeMatrix_apply, adjacencyMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, sub_zero, vertexDegree_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hlink : G.IsLink e (O.src e) (O.tgt e) := (G.isLink_iff).2 (O.ends_eq e)
    have hne : O.src e ≠ O.tgt e := hG.ne_of_isLink hlink
    rw [G.edgeIncidenceCount_of_isLink hlink u]
    by_cases hs : O.src e = u <;> by_cases ht : O.tgt e = u
    · exact absurd (hs.trans ht.symm) hne
    · simp [hs, ht]
    · simp [hs, ht]
    · simp [hs, ht]
  · simp only [huv, ↓reduceIte, zero_sub, edgeMultiplicity_def, Finset.card_eq_sum_ones,
      Nat.cast_sum, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hne : O.src e ≠ O.tgt e := hG.ne_of_isLink ((G.isLink_iff).2 (O.ends_eq e))
    rw [O.ends_eq e]
    simp only [Sym2.eq_iff]
    by_cases hsu : O.src e = u <;> by_cases htu : O.tgt e = u <;>
      by_cases hsv : O.src e = v <;> by_cases htv : O.tgt e = v
    all_goals first
      | exact absurd (hsu.trans htu.symm) hne
      | exact absurd (hsv.trans htv.symm) hne
      | exact absurd (hsu.symm.trans hsv) huv
      | exact absurd (htu.symm.trans htv) huv
      | simp [hsu, htu, hsv, htv, huv, Ne.symm huv]

/-- Over `ℝ`, the Laplacian quadratic form of a loopless finite multigraph equals the sum of
squared edge differences along any orientation `O`. -/
theorem laplacianMatrix_real_quadForm_eq [Fintype V] [Fintype E] {G : Multigraph V E}
    (hG : G.IsLoopless) (O : G.Orientation) (x : V → ℝ) :
    ∑ u : V, ∑ v : V, x u * G.laplacianMatrix ℝ u v * x v =
      ∑ e : E, (x (O.tgt e) - x (O.src e)) ^ 2 := by
  classical
  rw [← signedIncidenceMatrix_mul_transpose_of_isLoopless (R := ℝ) hG O]
  have hrow : ∀ e : E,
      ∑ u : V, x u * signedIncidenceMatrix ℝ O u e = x (O.tgt e) - x (O.src e) := fun e ↦ by
    simp_rw [signedIncidenceMatrix_apply, mul_sub, Finset.sum_sub_distrib]
    simp [mul_ite]
  have h1 : ∀ u v : V,
      x u * (signedIncidenceMatrix ℝ O * (signedIncidenceMatrix ℝ O)ᵀ) u v * x v =
      ∑ e : E, (x u * signedIncidenceMatrix ℝ O u e) * (x v * signedIncidenceMatrix ℝ O v e) := by
    intro u v
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  simp_rw [h1]
  trans ∑ e : E, ∑ u : V, ∑ v : V,
      (x u * signedIncidenceMatrix ℝ O u e) * (x v * signedIncidenceMatrix ℝ O v e)
  · trans ∑ u : V, ∑ e : E, ∑ v : V,
        (x u * signedIncidenceMatrix ℝ O u e) * (x v * signedIncidenceMatrix ℝ O v e)
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [← hrow e, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm

/-- The combinatorial Laplacian of any loopless finite multigraph is positive semidefinite over
`ℝ`. -/
theorem laplacianMatrix_real_quadForm_nonneg [Fintype V] [Fintype E] {G : Multigraph V E}
    (hG : G.IsLoopless) (x : V → ℝ) :
    0 ≤ ∑ u : V, ∑ v : V, x u * G.laplacianMatrix ℝ u v * x v := by
  rcases G.exists_orientation with ⟨O⟩
  rw [laplacianMatrix_real_quadForm_eq hG O x]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end IncidenceMatrices

section Eulerian

variable {V : Type u} {E : Type v}

/-- A walk `p : Walk G u v` is an Eulerian trail of `G` if it traverses every edge of `G`
exactly once (i.e., `p` is a trail containing every `e : E`). -/
def IsEulerianTrail (G : Multigraph V E) {u v : V} (p : Walk G u v) : Prop :=
  p.IsTrail ∧ ∀ e : E, e ∈ p.edges

/-- A closed walk `p : Walk G u u` is an Eulerian circuit of `G` if it is an Eulerian trail. -/
def IsEulerianCircuit (G : Multigraph V E) {u : V} (p : Walk G u u) : Prop :=
  G.IsEulerianTrail p

theorem isEulerianTrail_iff (G : Multigraph V E) {u v : V} (p : Walk G u v) :
    G.IsEulerianTrail p ↔ p.IsTrail ∧ ∀ e : E, e ∈ p.edges := Iff.rfl

theorem isEulerianCircuit_iff (G : Multigraph V E) {u : V} (p : Walk G u u) :
    G.IsEulerianCircuit p ↔ p.IsTrail ∧ ∀ e : E, e ∈ p.edges := Iff.rfl

theorem isEulerianTrail_iff_count_eq_one [DecidableEq E] (G : Multigraph V E) {u v : V}
    (p : Walk G u v) : G.IsEulerianTrail p ↔ ∀ e : E, p.edges.count e = 1 := by
  constructor
  · rintro ⟨htrail, hcov⟩ e
    exact (List.nodup_iff_count_le_one.1 htrail e).antisymm (List.count_pos_iff.2 (hcov e))
  · intro hcount
    refine ⟨List.nodup_iff_count_le_one.2 fun e ↦ le_of_eq (hcount e), fun e ↦ ?_⟩
    exact List.count_pos_iff.1 (by rw [hcount e]; omega)

theorem IsEulerianTrail.walkVertexDegree_eq [Fintype E] {G : Multigraph V E} {u v : V}
    {p : Walk G u v} (hp : G.IsEulerianTrail p) (x : V) :
    p.walkVertexDegree x = G.vertexDegree x := by
  classical
  rw [hp.1.walkVertexDegree_eq_sum_filter, vertexDegree_def]
  have hfilt : Finset.univ.filter (· ∈ p.edges) = Finset.univ := by ext e; simp [hp.2 e]
  rw [hfilt]

theorem IsEulerianTrail.even_vertexDegree_iff [Fintype E] {G : Multigraph V E} {u v : V}
    {p : Walk G u v} (hp : G.IsEulerianTrail p) (x : V) :
    Even (G.vertexDegree x) ↔ (u ≠ v → x ≠ u ∧ x ≠ v) := by
  rw [← hp.walkVertexDegree_eq x]
  exact p.even_walkVertexDegree_iff x

theorem IsEulerianTrail.isActiveConnected {G : Multigraph V E} {u v : V} {p : Walk G u v}
    (hp : G.IsEulerianTrail p) : G.IsActiveConnected := by
  intro x y hx hy
  rcases (G.not_isIsolated_iff).1 hx with ⟨ex, hex⟩
  rcases (G.not_isIsolated_iff).1 hy with ⟨ey, hey⟩
  rcases p.splitAt_support (p.mem_support_of_mem_edges (hp.2 ex) hex) with ⟨px₁, _, _, _⟩
  rcases p.splitAt_support (p.mem_support_of_mem_edges (hp.2 ey) hey) with ⟨py₁, _, _, _⟩
  exact ⟨px₁.reverse.append py₁⟩

/-- In a finite-edge multigraph whose every vertex has even degree, any non-isolated vertex is the
base of a nonempty closed trail. -/
private theorem exists_nonempty_closed_trail_of_even [Fintype E] {G : Multigraph V E}
    (heven : ∀ v : V, Even (G.vertexDegree v)) {u : V} (hu : ¬ G.IsIsolated u) :
    ∃ p : Walk G u u, p.IsTrail ∧ 0 < p.length := by
  classical
  let S : Set ℕ := {k : ℕ | ∃ (w : V) (p : Walk G u w), p.IsTrail ∧ p.length = k}
  have hne : S.Nonempty := ⟨0, u, .nil, by simp [Walk.IsTrail], rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card E, by rintro k ⟨_, p, hp, rfl⟩; exact hp.length_le_card⟩
  rcases Nat.sSup_mem hne hbdd with ⟨w, p, hp, hplen⟩
  have hpos : 0 < p.length := by
    rcases (G.not_isIsolated_iff).1 hu with ⟨e₀, he₀⟩
    rcases (G.inc_iff_exists_isLink).1 ((G.inc_iff).2 he₀) with ⟨v₀, hv₀⟩
    have hle : 1 ≤ sSup S := le_csSup hbdd ⟨v₀, Walk.cons e₀ hv₀ .nil, by simp [Walk.IsTrail], rfl⟩
    omega
  have hwu : w = u := by
    by_contra hne_wu
    have hodd : ¬ Even (p.walkVertexDegree w) := by
      rw [p.even_walkVertexDegree_iff w]
      exact fun h ↦ (h (Ne.symm hne_wu)).2 rfl
    have hadd := hp.walkVertexDegree_add_deleteEdges w
    have hrem_pos : 0 < (G.deleteEdges {e | e ∈ p.edges}).vertexDegree w := by
      by_contra hzero
      have hz : (G.deleteEdges {e | e ∈ p.edges}).vertexDegree w = 0 := by omega
      rw [hz, zero_add] at hadd
      exact hodd (hadd ▸ heven w)
    rw [vertexDegree_pos_iff, not_isIsolated_iff] at hrem_pos
    rcases hrem_pos with ⟨⟨e', he'⟩, hw'⟩
    rw [deleteEdges_ends] at hw'
    rcases (G.inc_iff_exists_isLink).1 ((G.inc_iff).2 hw') with ⟨w', hwlink⟩
    let p' : Walk G u w' := p.append (Walk.cons e' hwlink .nil)
    have hp'trail : p'.IsTrail := by
      rw [Walk.isTrail_iff, Walk.edges_append]
      simp only [Walk.edges_cons, Walk.edges_nil]
      rw [List.nodup_append]
      refine ⟨hp, by simp, fun a ha b hb hEq ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      subst hb; subst hEq; exact he' ha
    have hle' : p'.length ≤ sSup S := le_csSup hbdd ⟨w', p', hp'trail, rfl⟩
    simp only [p', Walk.length_append, Walk.length_cons, Walk.length_nil] at hle'
    omega
  subst hwu; exact ⟨p, hp, hpos⟩

/-- Given a walk `r` starting in `p.support` and an edge `e₁ ∉ p.edges` incident to the end of
`r`, there is an edge `e₂ ∉ p.edges` incident to some vertex in `p.support`. -/
private theorem exists_unused_edge_on_support {G : Multigraph V E} {u v₀ v₁ : V}
    (p : Walk G u u) (r : Walk G v₀ v₁) (hv₀ : v₀ ∈ p.support)
    {e₁ : E} (he₁ : e₁ ∉ p.edges) (hv₁ : v₁ ∈ G.ends e₁) :
    ∃ x ∈ p.support, ∃ e₂ : E, e₂ ∉ p.edges ∧ x ∈ G.ends e₂ := by
  induction r with
  | nil => exact ⟨_, hv₀, e₁, he₁, hv₁⟩
  | cons e h _ ih =>
    by_cases he : e ∈ p.edges
    · exact ih (p.mem_support_of_mem_edges he h.right_mem) hv₁
    · exact ⟨_, hv₀, e, he, h.left_mem⟩

/-- Euler's complete multigraph circuit theorem: a finite-edge multigraph on a nonempty vertex set
admits a closed Eulerian circuit traversing every edge in `E` exactly once if and only if it is
connected on non-isolated vertices and every vertex has even degree (counting loops twice). -/
theorem exists_eulerianCircuit_iff [Fintype E] [Nonempty V] (G : Multigraph V E) :
    (∃ (u : V) (p : Walk G u u), G.IsEulerianCircuit p) ↔
      G.IsActiveConnected ∧ ∀ v : V, Even (G.vertexDegree v) := by
  classical
  constructor
  · rintro ⟨u, p, hp⟩
    exact ⟨hp.isActiveConnected, fun v ↦ (hp.even_vertexDegree_iff v).2 fun h ↦ absurd rfl h⟩
  · rintro ⟨hconn, heven⟩
    by_cases hE : IsEmpty E
    · rcases ‹Nonempty V› with ⟨u⟩
      exact ⟨u, .nil, by simp [Walk.IsTrail], fun e ↦ hE.elim e⟩
    · rw [not_isEmpty_iff] at hE
      rcases hE with ⟨e₀⟩
      rcases G.exists_isLink e₀ with ⟨u₀, _, hu₀⟩
      have hact₀ : ¬ G.IsIsolated u₀ := (G.not_isIsolated_iff).2 ⟨e₀, hu₀.left_mem⟩
      rcases exists_nonempty_closed_trail_of_even heven hact₀ with ⟨p₀, hp₀, hp₀pos⟩
      let S : Set ℕ :=
        {k : ℕ | ∃ (u : V) (p : Walk G u u), p.IsTrail ∧ 0 < p.length ∧ p.length = k}
      have hSne : S.Nonempty := ⟨p₀.length, u₀, p₀, hp₀, hp₀pos, rfl⟩
      have hSbdd : BddAbove S :=
        ⟨Fintype.card E, by rintro k ⟨_, p, hp, _, rfl⟩; exact hp.length_le_card⟩
      rcases Nat.sSup_mem hSne hSbdd with ⟨u, p, hp, hppos, hplen⟩
      refine ⟨u, p, hp, fun e₁ ↦ ?_⟩
      by_contra he₁
      rcases G.exists_isLink e₁ with ⟨v₁, _, hv₁⟩
      have hact₁ : ¬ G.IsIsolated v₁ := (G.not_isIsolated_iff).2 ⟨e₁, hv₁.left_mem⟩
      have hactu : ¬ G.IsIsolated u := by
        cases p with
        | nil => simp at hppos
        | cons e' h' _ => exact (G.not_isIsolated_iff).2 ⟨e', h'.left_mem⟩
      rcases hconn u v₁ hactu hact₁ with ⟨r⟩
      rcases exists_unused_edge_on_support p r p.start_mem_support he₁ hv₁.left_mem with
        ⟨x, hxsupp, e₂, he₂, hxe₂⟩
      let H := G.deleteEdges {e | e ∈ p.edges}
      have hHeven : ∀ v : V, Even (H.vertexDegree v) := by
        intro v
        have hadd : H.vertexDegree v + p.walkVertexDegree v = G.vertexDegree v :=
          hp.walkVertexDegree_add_deleteEdges v
        rcases heven v with ⟨k, hk⟩
        rcases p.even_walkVertexDegree_closed v with ⟨m, hm⟩
        rw [hk, hm] at hadd
        exact ⟨k - m, by omega⟩
      have hHx : ¬ H.IsIsolated x :=
        (H.not_isIsolated_iff).2 ⟨⟨e₂, he₂⟩, by simpa [H, deleteEdges_ends] using hxe₂⟩
      rcases exists_nonempty_closed_trail_of_even hHeven hHx with ⟨qH, hqHtrail, hqHpos⟩
      rcases p.rotateClosed hxsupp with ⟨prot, hperm, hrotlen⟩
      let q : Walk G x x := Walk.ofDeleteEdges qH
      have hqtrail : q.IsTrail := by
        rw [Walk.isTrail_iff, Walk.edges_ofDeleteEdges]
        exact hqHtrail.map Subtype.val_injective
      have hdisj : ∀ e ∈ prot.edges, e ∉ q.edges := by
        intro e he hqmem
        rw [Walk.edges_ofDeleteEdges, List.mem_map] at hqmem
        rcases hqmem with ⟨⟨e', he'⟩, _, hEq⟩
        subst hEq; exact he' (hperm.subset he)
      let pnew : Walk G x x := prot.append q
      have hpnew_trail : pnew.IsTrail := by
        rw [Walk.isTrail_iff, Walk.edges_append, List.nodup_append]
        refine ⟨hperm.nodup_iff.2 hp, hqtrail, fun a ha b hb hEq ↦ ?_⟩
        subst hEq; exact hdisj a ha hb
      have hpnew_len : pnew.length = p.length + qH.length := by simp [pnew, hrotlen, q]
      have hle' : pnew.length ≤ sSup S := le_csSup hSbdd ⟨x, pnew, hpnew_trail, by omega, rfl⟩
      omega

/-- Fixed-base-vertex version of Euler's multigraph circuit theorem. -/
theorem exists_eulerianCircuit_at_iff [Fintype E] (G : Multigraph V E) (u : V) :
    (∃ p : Walk G u u, G.IsEulerianCircuit p) ↔
      (IsEmpty E ∨ ¬ G.IsIsolated u) ∧ G.IsActiveConnected ∧ ∀ v : V, Even (G.vertexDegree v) := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨?_, hp.isActiveConnected, fun v ↦ (hp.even_vertexDegree_iff v).2 fun h ↦ absurd rfl h⟩
    by_cases hE : IsEmpty E
    · exact Or.inl hE
    · right
      rw [not_isEmpty_iff] at hE
      rcases hE with ⟨e⟩
      cases p with
      | nil => exact absurd (hp.2 e) (by simp)
      | cons e' h' _ => exact (G.not_isIsolated_iff).2 ⟨e', h'.left_mem⟩
  · rintro ⟨hu, hconn, heven⟩
    have : Nonempty V := ⟨u⟩
    rcases (G.exists_eulerianCircuit_iff).2 ⟨hconn, heven⟩ with ⟨v, p, hp⟩
    rcases hu with hE | hactu
    · exact ⟨.nil, by simp [Walk.IsTrail], fun e ↦ hE.elim e⟩
    · rcases (G.not_isIsolated_iff).1 hactu with ⟨e, he⟩
      rcases p.rotateClosed (p.mem_support_of_mem_edges (hp.2 e) he) with ⟨q, hperm, _⟩
      exact ⟨q, hperm.nodup_iff.2 hp.1, fun e' ↦ hperm.mem_iff.2 (hp.2 e')⟩

/-- Two-odd-vertex criterion for an open Eulerian trail between prescribed distinct vertices `u ≠ v`
in a finite-edge multigraph. -/
theorem exists_eulerianTrail_of_ne_iff [Fintype E] (G : Multigraph V E) {u v : V} (huv : u ≠ v) :
    (∃ p : Walk G u v, G.IsEulerianTrail p) ↔
      G.IsActiveConnected ∧ ∀ w : V, Odd (G.vertexDegree w) ↔ w = u ∨ w = v := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨hp.isActiveConnected, fun w ↦ ?_⟩
    rw [← Nat.not_even_iff_odd, hp.even_vertexDegree_iff w]
    by_cases hwu : w = u <;> by_cases hwv : w = v <;> simp [huv, hwu, hwv]
  · rintro ⟨hconn, hodd⟩
    let G' : Multigraph V (Option E) :=
      { ends := fun o ↦ match o with | none => s(u, v) | some e => G.ends e }
    have hdeg' : ∀ w : V,
        G'.vertexDegree w = G.vertexDegree w + (if u = w then 1 else 0) +
          (if v = w then 1 else 0) := by
      intro w
      rw [vertexDegree_def, vertexDegree_def, Fintype.sum_option]
      have hnone : G'.edgeIncidenceCount w none =
          (if u = w then 1 else 0) + (if v = w then 1 else 0) :=
        G'.edgeIncidenceCount_of_isLink ((G'.isLink_iff).2 rfl) w
      have hsome : ∀ e : E, G'.edgeIncidenceCount w (some e) = G.edgeIncidenceCount w e := by
        intro e; simp [edgeIncidenceCount_def, G']
      simp_rw [hsome, hnone]; omega
    have heven' : ∀ w : V, Even (G'.vertexDegree w) := by
      intro w; rw [hdeg' w]
      by_cases hwu : w = u
      · subst hwu
        rcases (hodd w).2 (Or.inl rfl) with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        simp only [↓reduceIte, huv.symm, hk]; omega
      · by_cases hwv : w = v
        · subst hwv
          rcases (hodd w).2 (Or.inr rfl) with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          simp only [↓reduceIte, huv, hk]; omega
        · rcases Nat.not_odd_iff_even.1 (fun h ↦ ((hodd w).1 h).elim hwu hwv) with ⟨k, hk⟩
          refine ⟨k, ?_⟩
          simp only [Ne.symm hwu, Ne.symm hwv, ↓reduceIte, hk]; omega
    have hact_u : ¬ G.IsIsolated u := by
      rw [← vertexDegree_pos_iff]
      rcases (hodd u).2 (Or.inl rfl) with ⟨k, hk⟩; omega
    have hact_v : ¬ G.IsIsolated v := by
      rw [← vertexDegree_pos_iff]
      rcases (hodd v).2 (Or.inr rfl) with ⟨k, hk⟩; omega
    let incl : G.Hom G' :=
      { toVertex := _root_.id, toEdge := some, map_ends := fun _ ↦ by simp [G'] }
    have hconn' : G'.IsActiveConnected := by
      intro x y hx hy
      have hactG : ∀ z : V, ¬ G'.IsIsolated z → ¬ G.IsIsolated z := by
        intro z hz
        rcases (G'.not_isIsolated_iff).1 hz with ⟨o, ho⟩
        cases o with
        | none =>
          simp only [G', Sym2.mem_iff] at ho
          exact ho.elim (fun h ↦ h ▸ hact_u) (fun h ↦ h ▸ hact_v)
        | some e => exact (G.not_isIsolated_iff).2 ⟨e, ho⟩
      rcases hconn x y (hactG x hx) (hactG y hy) with ⟨r⟩
      exact ⟨r.map incl⟩
    have : Nonempty V := ⟨u⟩
    rcases (G'.exists_eulerianCircuit_iff).2 ⟨hconn', heven'⟩ with ⟨w₀, C, hC⟩
    rcases C.splitAt_edge (hC.2 none) with ⟨a, b, hlink, p₁, p₂, hedges⟩
    have hnodup : (p₁.edges ++ none :: p₂.edges).Nodup := hedges ▸ hC.1
    rw [List.nodup_append] at hnodup
    have hn₁ : none ∉ p₁.edges := fun h ↦ hnodup.2.2 none h none (by simp) rfl
    have hn₂ : none ∉ p₂.edges := (List.nodup_cons.1 hnodup.2.1).1
    let Q : Walk G' b a := p₂.append p₁
    have hQtrail : Q.IsTrail := by
      rw [Walk.isTrail_iff, Walk.edges_append, List.nodup_append]
      exact ⟨(List.nodup_cons.1 hnodup.2.1).2, hnodup.1,
        fun x hx y hy hEq ↦ hnodup.2.2 y hy x (List.mem_cons_of_mem _ hx) hEq.symm⟩
    have hQnone : none ∉ Q.edges := by
      rw [Walk.edges_append, List.mem_append]; exact fun h ↦ h.elim hn₂ hn₁
    have hQcov : ∀ e : E, some e ∈ Q.edges := by
      intro e
      have hmem := hC.2 (some e)
      rw [hedges, List.mem_append, List.mem_cons] at hmem
      rw [Walk.edges_append, List.mem_append]
      rcases hmem with h1 | hEq | h2
      · exact Or.inr h1
      · exact absurd hEq (by simp)
      · exact Or.inl h2
    have liftWalk : ∀ {x y : V} (q : Walk G' x y), none ∉ q.edges →
        ∃ qG : Walk G x y, qG.edges.map some = q.edges := by
      intro x y q
      induction q with
      | nil => intro _; exact ⟨.nil, rfl⟩
      | cons o h q' ih =>
        intro hno
        cases o with
        | none => exact absurd (by simp) hno
        | some e =>
          rcases ih (fun hm ↦ hno (List.mem_cons_of_mem _ hm)) with ⟨qG', hqG'⟩
          exact ⟨Walk.cons e ((G.isLink_iff).2 h.ends_eq) qG', by simp [hqG']⟩
    rcases liftWalk Q hQnone with ⟨qG, hqG⟩
    have hqGtrail : qG.IsTrail := List.Nodup.of_map some (hqG.symm ▸ hQtrail)
    have hqGcov : ∀ e : E, e ∈ qG.edges := by
      intro e
      have hmem : some e ∈ qG.edges.map some := hqG.symm ▸ hQcov e
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e', he', hEq⟩
      exact Option.some.inj hEq ▸ he'
    rcases Sym2.eq_iff.1 hlink.ends_eq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨qG.reverse, hqGtrail.reverse, fun e ↦ by simpa [Walk.edges_reverse] using hqGcov e⟩
    · exact ⟨qG, hqGtrail, hqGcov⟩

/-- Existential two-odd-vertex open Eulerian trail criterion for finite multigraphs. -/
theorem exists_open_eulerianTrail_iff [Fintype V] [Fintype E] (G : Multigraph V E) :
    (∃ (u v : V), u ≠ v ∧ ∃ p : Walk G u v, G.IsEulerianTrail p) ↔
      G.IsActiveConnected ∧
        (Finset.univ.filter (fun w : V ↦ Odd (G.vertexDegree w))).card = 2 := by
  classical
  constructor
  · rintro ⟨u, v, huv, p, hp⟩
    have hspec := (G.exists_eulerianTrail_of_ne_iff huv).1 ⟨p, hp⟩
    refine ⟨hspec.1, ?_⟩
    have hfilt : Finset.univ.filter (fun w : V ↦ Odd (G.vertexDegree w)) = {u, v} := by
      ext w; simp [hspec.2 w]
    rw [hfilt, Finset.card_pair huv]
  · rintro ⟨hconn, hcard⟩
    rcases Finset.card_eq_two.1 hcard with ⟨u, v, huv, hfilt⟩
    have hodd : ∀ w : V, Odd (G.vertexDegree w) ↔ w = u ∨ w = v := by
      intro w
      have hw : w ∈ Finset.univ.filter (fun z : V ↦ Odd (G.vertexDegree z)) ↔
          w ∈ ({u, v} : Finset V) := by rw [hfilt]
      simpa using hw
    rcases (G.exists_eulerianTrail_of_ne_iff huv).2 ⟨hconn, hodd⟩ with ⟨p, hp⟩
    exact ⟨u, v, huv, p, hp⟩

end Eulerian

section EulerianWitnesses

/-- The classical Seven Bridges of Königsberg multigraph on four land-mass vertices `Fin 4` and
seven bridge edges `Fin 7`, with vertex degrees `5, 3, 3, 3`. -/
def konigsbergMultigraph : Multigraph (Fin 4) (Fin 7) where
  ends
    | ⟨0, _⟩ => s((0 : Fin 4), (1 : Fin 4))
    | ⟨1, _⟩ => s((0 : Fin 4), (1 : Fin 4))
    | ⟨2, _⟩ => s((0 : Fin 4), (2 : Fin 4))
    | ⟨3, _⟩ => s((0 : Fin 4), (2 : Fin 4))
    | ⟨4, _⟩ => s((0 : Fin 4), (3 : Fin 4))
    | ⟨5, _⟩ => s((1 : Fin 4), (3 : Fin 4))
    | ⟨6, _⟩ => s((2 : Fin 4), (3 : Fin 4))

theorem konigsbergMultigraph_vertexDegree_zero : konigsbergMultigraph.vertexDegree 0 = 5 := by
  classical
  rw [vertexDegree_def, Fin.sum_univ_seven]
  simp [konigsbergMultigraph, edgeIncidenceCount_def]

theorem konigsbergMultigraph_vertexDegree_one : konigsbergMultigraph.vertexDegree 1 = 3 := by
  classical
  rw [vertexDegree_def, Fin.sum_univ_seven]
  simp [konigsbergMultigraph, edgeIncidenceCount_def]

theorem konigsbergMultigraph_vertexDegree_two : konigsbergMultigraph.vertexDegree 2 = 3 := by
  classical
  rw [vertexDegree_def, Fin.sum_univ_seven]
  simp [konigsbergMultigraph, edgeIncidenceCount_def]

theorem konigsbergMultigraph_vertexDegree_three : konigsbergMultigraph.vertexDegree 3 = 3 := by
  classical
  rw [vertexDegree_def, Fin.sum_univ_seven]
  simp [konigsbergMultigraph, edgeIncidenceCount_def]

/-- The Königsberg multigraph admits no Eulerian circuit. -/
theorem konigsbergMultigraph_not_exists_eulerianCircuit :
    ¬ ∃ (u : Fin 4) (p : Walk konigsbergMultigraph u u),
      konigsbergMultigraph.IsEulerianCircuit p := by
  rw [konigsbergMultigraph.exists_eulerianCircuit_iff]
  rintro ⟨_, heven⟩
  have h0 := heven 0
  rw [konigsbergMultigraph_vertexDegree_zero] at h0
  exact absurd h0 (by decide)

/-- The Königsberg multigraph admits no open Eulerian trail (all four vertices have odd degree). -/
theorem konigsbergMultigraph_not_exists_open_eulerianTrail :
    ¬ ∃ (u v : Fin 4), u ≠ v ∧ ∃ p : Walk konigsbergMultigraph u v,
      konigsbergMultigraph.IsEulerianTrail p := by
  classical
  rw [konigsbergMultigraph.exists_open_eulerianTrail_iff]
  rintro ⟨_, hcard⟩
  have hfilt : Finset.univ.filter (fun w : Fin 4 ↦ Odd (konigsbergMultigraph.vertexDegree w)) =
      Finset.univ := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    fin_cases w
    · change Odd (konigsbergMultigraph.vertexDegree 0)
      rw [konigsbergMultigraph_vertexDegree_zero]; exact ⟨2, rfl⟩
    · change Odd (konigsbergMultigraph.vertexDegree 1)
      rw [konigsbergMultigraph_vertexDegree_one]; exact ⟨1, rfl⟩
    · change Odd (konigsbergMultigraph.vertexDegree 2)
      rw [konigsbergMultigraph_vertexDegree_two]; exact ⟨1, rfl⟩
    · change Odd (konigsbergMultigraph.vertexDegree 3)
      rw [konigsbergMultigraph_vertexDegree_three]; exact ⟨1, rfl⟩
  rw [hfilt, Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- The mixed 3-edge multigraph (with a self-loop and two parallel edges) admits an Eulerian
circuit. -/
theorem mixedMultigraph_exists_eulerianCircuit :
    ∃ (u : Fin 2) (p : Walk mixedMultigraph u u), mixedMultigraph.IsEulerianCircuit p := by
  rw [mixedMultigraph.exists_eulerianCircuit_iff]
  refine ⟨?_, ?_⟩
  · intro u v _ _
    have h01 : mixedMultigraph.Reachable 0 1 :=
      ⟨Walk.cons 1 ((mixedMultigraph.isLink_iff).2 (by simp [mixedMultigraph_ends])) .nil⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.refl _ 0
    · exact h01
    · exact h01.symm
    · exact Reachable.refl _ 1
  · intro v
    fin_cases v
    · change Even (mixedMultigraph.vertexDegree 0)
      rw [mixedMultigraph_vertexDegree_zero]; exact ⟨2, rfl⟩
    · change Even (mixedMultigraph.vertexDegree 1)
      rw [mixedMultigraph_vertexDegree_one]; exact ⟨1, rfl⟩

/-- The 3-edge dipole multigraph admits an open Eulerian trail from vertex `0` to vertex `1`. -/
theorem thetaMultigraph_exists_open_eulerianTrail :
    ∃ p : Walk thetaMultigraph 0 1, thetaMultigraph.IsEulerianTrail p := by
  rw [thetaMultigraph.exists_eulerianTrail_of_ne_iff (by decide)]
  refine ⟨?_, ?_⟩
  · intro u v _ _
    have h01 : thetaMultigraph.Reachable 0 1 :=
      ⟨Walk.cons 0 ((thetaMultigraph.isLink_iff).2 (by simp [thetaMultigraph_ends])) .nil⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.refl _ 0
    · exact h01
    · exact h01.symm
    · exact Reachable.refl _ 1
  · intro w
    have h3 : Odd 3 := ⟨1, rfl⟩
    fin_cases w <;> simp [thetaMultigraph_vertexDegree, h3]

end EulerianWitnesses

end Multigraph

end Combinatorics
