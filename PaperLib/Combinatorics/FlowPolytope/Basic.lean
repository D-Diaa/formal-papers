module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Ordered Directed Multigraphs and Integer Exit Flows

Foundational theory of ordered directed multigraphs on `Fin m` whose edges are oriented strictly
from smaller to larger vertices (`src e < dst e`), together with nonnegative integer flows
admitting vertex exits to a common sink (`ExitFlow`, `IndegExitFlow`).

## Main declarations

- **Ordered directed multigraphs**: `OrderedEdge`, `OrderedDigraph`, `OrderedDigraph.indeg`,
  `OrderedDigraph.outdeg`, `OrderedDigraph.edgeLengthSum`, `OrderedDigraph.edgeLengthSum_le`,
  `OrderedDigraph.IsTerminal`, `OrderedDigraph.reindex`, `completeOrderedDigraph`,
  `indeg_completeOrderedDigraph`, `outdeg_completeOrderedDigraph`.
- **Integer exit flows**: `IsExitFlow`, `ExitFlow`, `IndegExitFlow`, `ExitFlow.zero`,
  `ExitFlow.sum_exit_add_sum_cut_edge`, `ExitFlow.exit_le_sum_supply`,
  `ExitFlow.edge_le_sum_supply`, `ExitFlow.instFinite`, `ExitFlow.instFintype`,
  `ExitFlow.equivOfEdgeEquiv`.
- **Flow counts & terminal uniqueness**: `exitFlowCard`, `indegExitFlowCard`,
  `exitFlowCard_eq_of_edgeEquiv`, `indegExitFlowCard_eq_of_edgeEquiv`,
  `OrderedDigraph.IsTerminal.unique_indegExitFlow`,
  `OrderedDigraph.IsTerminal.indegExitFlowCard_eq_one`, `indegExitFlowCard_complete_one`.
- **Nontrivial witnesses**: `starDigraphThree`, `pathDigraphThree`,
  `isTerminal_starDigraphThree`, `not_isTerminal_pathDigraphThree`,
  `exists_nontrivial_indegExitFlow_pathDigraphThree`, `exists_isTerminal_orderedDigraph`,
  `exists_not_isTerminal_orderedDigraph`.
-/

@[expose] public section

namespace FlowPolytope

open Finset

/-! ### Ordered edges and ordered directed multigraphs -/

/-- An ordered pair of vertices `(i, j)` in `Fin m` with `i < j`. -/
abbrev OrderedEdge (m : ℕ) : Type := { p : Fin m × Fin m // p.1 < p.2 }

/-- A directed multigraph on vertex set `Fin m` indexed by an edge type `E`, where every edge
points strictly from a smaller vertex to a larger vertex. -/
@[ext]
structure OrderedDigraph (m : ℕ) (E : Type*) where
  /-- Source (tail) vertex of each edge. -/
  src : E → Fin m
  /-- Destination (head) vertex of each edge. -/
  dst : E → Fin m
  /-- Every edge is directed strictly from a smaller vertex to a larger vertex. -/
  src_lt_dst : ∀ e, src e < dst e

namespace OrderedDigraph

section Basic

variable {m : ℕ} {E : Type*}

/-- Indegree of vertex `i` in `G`, counting parallel edges with multiplicity. -/
def indeg [Fintype E] (G : OrderedDigraph m E) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun e ↦ G.dst e = i).card

theorem indeg_def [Fintype E] (G : OrderedDigraph m E) (i : Fin m) :
    G.indeg i = (Finset.univ.filter fun e ↦ G.dst e = i).card := rfl

/-- Outdegree of vertex `i` in `G`, counting parallel edges with multiplicity. -/
def outdeg [Fintype E] (G : OrderedDigraph m E) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun e ↦ G.src e = i).card

theorem outdeg_def [Fintype E] (G : OrderedDigraph m E) (i : Fin m) :
    G.outdeg i = (Finset.univ.filter fun e ↦ G.src e = i).card := rfl

/-- Sum of edge lengths `dst e - src e` across all edges of `G`. -/
def edgeLengthSum [Fintype E] (G : OrderedDigraph m E) : ℕ :=
  ∑ e : E, ((G.dst e : ℕ) - (G.src e : ℕ))

theorem edgeLengthSum_def [Fintype E] (G : OrderedDigraph m E) :
    G.edgeLengthSum = ∑ e : E, ((G.dst e : ℕ) - (G.src e : ℕ)) := rfl

@[simp, grind =]
theorem indeg_eq_zero_iff [Fintype E] (G : OrderedDigraph m E) (i : Fin m) :
    G.indeg i = 0 ↔ ∀ e : E, G.dst e ≠ i := by
  simp [indeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

@[simp, grind =]
theorem outdeg_eq_zero_iff [Fintype E] (G : OrderedDigraph m E) (i : Fin m) :
    G.outdeg i = 0 ↔ ∀ e : E, G.src e ≠ i := by
  simp [outdeg_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- Every edge of `G` has length at most `m - 1`, so `G.edgeLengthSum ≤ (m - 1) * |E|`. -/
theorem edgeLengthSum_le [Fintype E] (G : OrderedDigraph m E) :
    G.edgeLengthSum ≤ (m - 1) * Fintype.card E := by
  rw [edgeLengthSum_def]
  calc
    ∑ e : E, ((G.dst e : ℕ) - (G.src e : ℕ))
        ≤ ∑ _e : E, (m - 1) := by
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hdst : (G.dst e : ℕ) < m := (G.dst e).isLt
          omega
    _ = (m - 1) * Fintype.card E := by
          simp [Nat.mul_comm]

/-- A directed multigraph `G` is terminal if no vertex has both an incoming and an outgoing edge,
meaning no reduction step applies to `G`. -/
def IsTerminal (G : OrderedDigraph m E) : Prop :=
  ∀ e₁ e₂ : E, G.dst e₁ ≠ G.src e₂

theorem isTerminal_def (G : OrderedDigraph m E) :
    G.IsTerminal = ∀ e₁ e₂ : E, G.dst e₁ ≠ G.src e₂ := rfl

theorem isTerminal_iff (G : OrderedDigraph m E) :
    G.IsTerminal ↔ ∀ e₁ e₂ : E, G.dst e₁ ≠ G.src e₂ := Iff.rfl

/-- In a terminal graph, every edge starts at a vertex of indegree zero. -/
theorem IsTerminal.indeg_src_eq_zero [Fintype E] {G : OrderedDigraph m E} (hG : G.IsTerminal)
    (e : E) : G.indeg (G.src e) = 0 :=
  (G.indeg_eq_zero_iff (G.src e)).2 fun e₁ ↦ hG e₁ e

end Basic

section Reindex

variable {m : ℕ} {E₁ E₂ E₃ : Type*}

/-- Reindex the edges of an `OrderedDigraph` along an equivalence `e : E₂ ≃ E₁`. -/
def reindex (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) : OrderedDigraph m E₂ where
  src x := G.src (e x)
  dst x := G.dst (e x)
  src_lt_dst x := G.src_lt_dst (e x)

@[simp, grind =]
theorem reindex_src (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) (x : E₂) :
    (G.reindex e).src x = G.src (e x) := rfl

@[simp, grind =]
theorem reindex_dst (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) (x : E₂) :
    (G.reindex e).dst x = G.dst (e x) := rfl

@[simp]
theorem reindex_refl (G : OrderedDigraph m E₁) :
    G.reindex (Equiv.refl E₁) = G := by
  ext x <;> rfl

@[simp]
theorem reindex_trans (G : OrderedDigraph m E₁) (e₁ : E₂ ≃ E₁) (e₂ : E₃ ≃ E₂) :
    (G.reindex e₁).reindex e₂ = G.reindex (e₂.trans e₁) := by
  ext x <;> rfl

/-- An edge bijection intertwining `dst` preserves vertex indegrees. -/
theorem indeg_eq_of_edgeEquiv [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (e : E₁ ≃ E₂) (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) (i : Fin m) :
    G₁.indeg i = G₂.indeg i := by
  simp only [indeg_def]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hdst x, hx]
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hdst (e.symm y), e.apply_symm_apply, hy]

/-- An edge bijection intertwining `src` preserves vertex outdegrees. -/
theorem outdeg_eq_of_edgeEquiv [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (e : E₁ ≃ E₂) (hsrc : ∀ x, G₂.src (e x) = G₁.src x) (i : Fin m) :
    G₁.outdeg i = G₂.outdeg i := by
  simp only [outdeg_def]
  refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    rw [hsrc x, hx]
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hsrc (e.symm y), e.apply_symm_apply, hy]

/-- An edge bijection intertwining `src` and `dst` preserves `edgeLengthSum`. -/
theorem edgeLengthSum_eq_of_edgeEquiv [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (e : E₁ ≃ E₂) (hsrc : ∀ x, G₂.src (e x) = G₁.src x)
    (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) :
    G₁.edgeLengthSum = G₂.edgeLengthSum := by
  simp only [edgeLengthSum_def]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  rw [hsrc x, hdst x]

/-- An edge bijection intertwining `src` and `dst` preserves terminality. -/
theorem isTerminal_iff_of_edgeEquiv {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (e : E₁ ≃ E₂) (hsrc : ∀ x, G₂.src (e x) = G₁.src x)
    (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) :
    G₁.IsTerminal ↔ G₂.IsTerminal := by
  constructor
  · intro h y₁ y₂
    have h1 := h (e.symm y₁) (e.symm y₂)
    rwa [← hdst (e.symm y₁), ← hsrc (e.symm y₂), e.apply_symm_apply, e.apply_symm_apply] at h1
  · intro h x₁ x₂
    have h2 := h (e x₁) (e x₂)
    rwa [hdst x₁, hsrc x₂] at h2

@[simp, grind =]
theorem indeg_reindex [Fintype E₁] [Fintype E₂] (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁)
    (i : Fin m) : (G.reindex e).indeg i = G.indeg i :=
  indeg_eq_of_edgeEquiv e (fun _ ↦ rfl) i

@[simp, grind =]
theorem outdeg_reindex [Fintype E₁] [Fintype E₂] (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁)
    (i : Fin m) : (G.reindex e).outdeg i = G.outdeg i :=
  outdeg_eq_of_edgeEquiv e (fun _ ↦ rfl) i

@[simp, grind =]
theorem edgeLengthSum_reindex [Fintype E₁] [Fintype E₂] (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) :
    (G.reindex e).edgeLengthSum = G.edgeLengthSum :=
  edgeLengthSum_eq_of_edgeEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)

@[simp, grind =]
theorem isTerminal_reindex_iff (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) :
    (G.reindex e).IsTerminal ↔ G.IsTerminal :=
  isTerminal_iff_of_edgeEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)

end Reindex

end OrderedDigraph

/-- The complete ordered directed graph `K_m` on `Fin m`, with one edge `i → j` for each `i < j`. -/
def completeOrderedDigraph (m : ℕ) : OrderedDigraph m (OrderedEdge m) where
  src p := p.1.1
  dst p := p.1.2
  src_lt_dst p := p.2

@[simp, grind =]
theorem completeOrderedDigraph_src (m : ℕ) (p : OrderedEdge m) :
    (completeOrderedDigraph m).src p = p.1.1 := rfl

@[simp, grind =]
theorem completeOrderedDigraph_dst (m : ℕ) (p : OrderedEdge m) :
    (completeOrderedDigraph m).dst p = p.1.2 := rfl

/-- Vertex `i` in `completeOrderedDigraph m` has indegree `i.val`. -/
@[simp, grind =]
theorem indeg_completeOrderedDigraph (m : ℕ) (i : Fin m) :
    (completeOrderedDigraph m).indeg i = i.val := by
  rw [OrderedDigraph.indeg_def]
  have hbij :
      (Finset.univ.filter fun p : OrderedEdge m ↦ p.1.2 = i).card =
        (Finset.univ : Finset (Fin i.val)).card := by
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1.1.val, ?_⟩ : Fin i.val)) ?_ ?_ ?_
    · have hlt : p.1.1 < p.1.2 := p.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp] at hlt
      exact hlt
    · intro p _
      exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      apply Subtype.ext
      apply Prod.ext
      · apply Fin.ext
        exact congrArg (Fin.val : Fin i.val → ℕ) hEq
      · rw [hp₁, hp₂]
    · intro k _
      have hk : k.val < m := lt_trans k.isLt i.isLt
      refine ⟨⟨(⟨k.val, hk⟩, i), k.isLt⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · exact Fin.ext rfl
  rw [Finset.card_univ, Fintype.card_fin] at hbij
  exact hbij

/-- Vertex `i` in `completeOrderedDigraph m` has outdegree `m - 1 - i.val`. -/
theorem outdeg_completeOrderedDigraph (m : ℕ) (i : Fin m) :
    (completeOrderedDigraph m).outdeg i = m - 1 - i.val := by
  rw [OrderedDigraph.outdeg_def]
  have hbij :
      (Finset.univ.filter fun p : OrderedEdge m ↦ p.1.1 = i).card =
        (Finset.univ : Finset (Fin (m - 1 - i.val))).card := by
    refine Finset.card_bij
      (fun p hp ↦ (⟨p.1.2.val - i.val - 1, ?_⟩ : Fin (m - 1 - i.val))) ?_ ?_ ?_
    · have hlt : p.1.1 < p.1.2 := p.2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp] at hlt
      have h2 : p.1.2.val < m := p.1.2.isLt
      have h1 : i.val < p.1.2.val := hlt
      omega
    · intro p _
      exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : i.val < p₁.1.2.val := hp₁ ▸ p₁.2
      have h2 : i.val < p₂.1.2.val := hp₂ ▸ p₂.2
      have hv : p₁.1.2.val - i.val - 1 = p₂.1.2.val - i.val - 1 := congrArg Fin.val hEq
      apply Subtype.ext
      apply Prod.ext
      · rw [hp₁, hp₂]
      · apply Fin.ext
        omega
    · intro k _
      have hk : i.val + 1 + k.val < m := by
        have hklt : k.val < m - 1 - i.val := k.isLt
        have hi : i.val < m := i.isLt
        omega
      refine ⟨⟨(i, ⟨i.val + 1 + k.val, hk⟩), ?_⟩, ?_, ?_⟩
      · change i.val < i.val + 1 + k.val
        omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      · apply Fin.ext
        dsimp
        omega
  rw [Finset.card_univ, Fintype.card_fin] at hbij
  exact hbij

/-- The complete ordered graph on one vertex has no edges and is therefore terminal. -/
theorem isTerminal_completeOrderedDigraph_one :
    (completeOrderedDigraph 1).IsTerminal := by
  intro e₁ _
  have h1 := e₁.2
  omega

/-! ### Integer flows with vertex exits -/

section ExitFlows

variable {m : ℕ} {E : Type*}

/-- Flow-conservation predicate for an edge flow `f : E → ℕ` and exit flow `b : Fin m → ℕ` on an
ordered directed multigraph `G` with vertex supply vector `a : Fin m → ℕ`. -/
def IsExitFlow [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ)
    (f : E → ℕ) (b : Fin m → ℕ) : Prop :=
  ∀ i : Fin m,
    b i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = i), f e =
      a i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = i), f e

theorem isExitFlow_def [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ)
    (f : E → ℕ) (b : Fin m → ℕ) :
    IsExitFlow G a f b =
      ∀ i : Fin m,
        b i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = i), f e =
          a i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = i), f e := rfl

@[simp, grind =]
theorem isExitFlow_iff [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ)
    (f : E → ℕ) (b : Fin m → ℕ) :
    IsExitFlow G a f b ↔
      ∀ i : Fin m,
        b i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = i), f e =
          a i + ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = i), f e := Iff.rfl

/-- A nonnegative integer flow on an ordered directed multigraph `G` with vertex supplies `a` and
exits from every vertex to a common sink. -/
@[ext]
structure ExitFlow [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ) where
  /-- Nonnegative integer flow assigned to each directed edge. -/
  edge : E → ℕ
  /-- Nonnegative integer flow exiting each vertex to the sink. -/
  exit : Fin m → ℕ
  /-- Conservation of flow at every vertex. -/
  balance : IsExitFlow G a edge exit

/-- Integer exit flows on `G` whose supply at each vertex `i` equals `G.indeg i`. -/
abbrev IndegExitFlow [Fintype E] (G : OrderedDigraph m E) : Type _ :=
  ExitFlow G G.indeg

namespace ExitFlow

variable [Fintype E]

/-- The trivial exit flow sending zero along every edge and exiting the full supply `a i` at
each vertex `i`. -/
def zero (G : OrderedDigraph m E) (a : Fin m → ℕ) : ExitFlow G a where
  edge := 0
  exit := a
  balance i := by simp

@[simp, grind =]
theorem zero_edge (G : OrderedDigraph m E) (a : Fin m → ℕ) (e : E) :
    (zero G a).edge e = 0 := rfl

@[simp, grind =]
theorem zero_exit (G : OrderedDigraph m E) (a : Fin m → ℕ) (i : Fin m) :
    (zero G a).exit i = a i := rfl

/-- Every ordered directed multigraph and supply vector admits at least the zero-edge exit flow. -/
instance instNonempty (G : OrderedDigraph m E) (a : Fin m → ℕ) :
    Nonempty (ExitFlow G a) :=
  ⟨zero G a⟩

/-- Prefix sum identity for an exit flow: summing flow conservation over `{0, …, i}` expresses the
total supply on `{0, …, i}` as the exits from `{0, …, i}` plus the flow on edges crossing the cut
`(≤ i, > i)`. -/
theorem sum_exit_add_sum_cut_edge {G : OrderedDigraph m E} {a : Fin m → ℕ}
    (F : ExitFlow G a) (i : Fin m) :
    ∑ j ∈ Finset.univ.filter (· ≤ i), F.exit j +
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e), F.edge e =
      ∑ j ∈ Finset.univ.filter (· ≤ i), a j := by
  have hsum :
      ∑ j ∈ Finset.univ.filter (· ≤ i),
          (F.exit j + ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = j), F.edge e) =
        ∑ j ∈ Finset.univ.filter (· ≤ i),
          (a j + ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = j), F.edge e) :=
    Finset.sum_congr rfl fun j _ ↦ F.balance j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have hsrc :
      ∑ j ∈ Finset.univ.filter (· ≤ i),
          ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e = j), F.edge e =
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ≤ i), F.edge e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.src) (t := Finset.univ.filter (· ≤ i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h ↦ ⟨h ▸ hj, h⟩, fun h ↦ h.2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he
  have hdst :
      ∑ j ∈ Finset.univ.filter (· ≤ i),
          ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e = j), F.edge e =
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e ≤ i), F.edge e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := G.dst) (t := Finset.univ.filter (· ≤ i))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨fun h ↦ ⟨h ▸ hj, h⟩, fun h ↦ h.2⟩
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      exact he
  have hpart :
      ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ≤ i), F.edge e =
        ∑ e ∈ Finset.univ.filter (fun e ↦ G.dst e ≤ i), F.edge e +
          ∑ e ∈ Finset.univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e), F.edge e := by
    classical
    have hunion :
        Finset.univ.filter (fun e ↦ G.src e ≤ i) =
          Finset.univ.filter (fun e ↦ G.dst e ≤ i) ∪
            Finset.univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hle
        by_cases hd : G.dst e ≤ i
        · exact Or.inl hd
        · exact Or.inr ⟨hle, lt_of_not_ge hd⟩
      · rintro (hd | ⟨hle, _⟩)
        · exact le_of_lt (lt_of_lt_of_le (G.src_lt_dst e) hd)
        · exact hle
    have hdisj :
        Disjoint (Finset.univ.filter (fun e ↦ G.dst e ≤ i))
          (Finset.univ.filter (fun e ↦ G.src e ≤ i ∧ i < G.dst e)) := by
      rw [Finset.disjoint_filter]
      intro e _ hd hgt
      exact not_lt_of_ge hd hgt.2
    rw [hunion, Finset.sum_union hdisj]
  rw [hsrc, hdst, hpart] at hsum
  omega

/-- Every vertex exit value is bounded above by the total supply `∑ j, a j`. -/
theorem exit_le_sum_supply {G : OrderedDigraph m E} {a : Fin m → ℕ}
    (F : ExitFlow G a) (i : Fin m) :
    F.exit i ≤ ∑ j : Fin m, a j := by
  have hpref := F.sum_exit_add_sum_cut_edge i
  have hmem : i ∈ Finset.univ.filter (· ≤ i) := by simp
  have hle1 : F.exit i ≤ ∑ j ∈ Finset.univ.filter (· ≤ i), F.exit j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hle2 : ∑ j ∈ Finset.univ.filter (· ≤ i), a j ≤ ∑ j : Fin m, a j :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- Every edge flow value is bounded above by the total supply `∑ j, a j`. -/
theorem edge_le_sum_supply {G : OrderedDigraph m E} {a : Fin m → ℕ}
    (F : ExitFlow G a) (e : E) :
    F.edge e ≤ ∑ j : Fin m, a j := by
  have hpref := F.sum_exit_add_sum_cut_edge (G.src e)
  have hmem : e ∈ Finset.univ.filter (fun e' ↦ G.src e' ≤ G.src e ∧ G.src e < G.dst e') := by
    simp [G.src_lt_dst e]
  have hle1 :
      F.edge e ≤
        ∑ e' ∈ Finset.univ.filter (fun e' ↦ G.src e' ≤ G.src e ∧ G.src e < G.dst e'),
          F.edge e' :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
  have hle2 : ∑ j ∈ Finset.univ.filter (· ≤ G.src e), a j ≤ ∑ j : Fin m, a j :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

/-- The space of integer exit flows with fixed vertex supplies on a finite ordered directed
multigraph is finite. -/
instance instFinite (G : OrderedDigraph m E) (a : Fin m → ℕ) :
    Finite (ExitFlow G a) := by
  let B : ℕ := ∑ j : Fin m, a j
  let embed : ExitFlow G a → (E → Fin (B + 1)) × (Fin m → Fin (B + 1)) := fun F ↦
    (fun e ↦ ⟨F.edge e, Nat.lt_succ_of_le (F.edge_le_sum_supply e)⟩,
      fun i ↦ ⟨F.exit i, Nat.lt_succ_of_le (F.exit_le_sum_supply i)⟩)
  refine Finite.of_injective embed fun F₁ F₂ h ↦ ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  ext e
  · exact congrArg Fin.val (congrFun h1 e)
  · exact congrArg Fin.val (congrFun h2 e)

/-- Canonical `Fintype` instance on `ExitFlow G a`. -/
noncomputable instance instFintype (G : OrderedDigraph m E) (a : Fin m → ℕ) :
    Fintype (ExitFlow G a) :=
  Fintype.ofFinite (ExitFlow G a)

/-- Transport exit flows along an edge bijection intertwining `src` and `dst`. -/
def equivOfEdgeEquiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x)
    (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) :
    ExitFlow G₁ a ≃ ExitFlow G₂ a where
  toFun F :=
    { edge := fun y ↦ F.edge (e.symm y)
      exit := F.exit
      balance := fun i ↦ by
        have hbal := F.balance i
        have hsumSrc :
            ∑ y ∈ Finset.univ.filter (fun y ↦ G₂.src y = i), F.edge (e.symm y) =
              ∑ x ∈ Finset.univ.filter (fun x ↦ G₁.src x = i), F.edge x := by
          refine Finset.sum_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [← hsrc (e.symm y), e.apply_symm_apply, hy]
          · intro y₁ _ y₂ _ h
            exact e.symm.injective h
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨e x, ?_, e.symm_apply_apply x⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hsrc x, hx]
          · intro _ _
            rfl
        have hsumDst :
            ∑ y ∈ Finset.univ.filter (fun y ↦ G₂.dst y = i), F.edge (e.symm y) =
              ∑ x ∈ Finset.univ.filter (fun x ↦ G₁.dst x = i), F.edge x := by
          refine Finset.sum_bij (fun y _ ↦ e.symm y) ?_ ?_ ?_ ?_
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            rw [← hdst (e.symm y), e.apply_symm_apply, hy]
          · intro y₁ _ y₂ _ h
            exact e.symm.injective h
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨e x, ?_, e.symm_apply_apply x⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hdst x, hx]
          · intro _ _
            rfl
        rw [hsumSrc, hsumDst]
        exact hbal }
  invFun F :=
    { edge := fun x ↦ F.edge (e x)
      exit := F.exit
      balance := fun i ↦ by
        have hbal := F.balance i
        have hsumSrc :
            ∑ x ∈ Finset.univ.filter (fun x ↦ G₁.src x = i), F.edge (e x) =
              ∑ y ∈ Finset.univ.filter (fun y ↦ G₂.src y = i), F.edge y := by
          refine Finset.sum_bij (fun x _ ↦ e x) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [hsrc x, hx]
          · intro x₁ _ x₂ _ h
            exact e.injective h
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hsrc (e.symm y), e.apply_symm_apply, hy]
          · intro _ _
            rfl
        have hsumDst :
            ∑ x ∈ Finset.univ.filter (fun x ↦ G₁.dst x = i), F.edge (e x) =
              ∑ y ∈ Finset.univ.filter (fun y ↦ G₂.dst y = i), F.edge y := by
          refine Finset.sum_bij (fun x _ ↦ e x) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            rw [hdst x, hx]
          · intro x₁ _ x₂ _ h
            exact e.injective h
          · intro y hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
            refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← hdst (e.symm y), e.apply_symm_apply, hy]
          · intro _ _
            rfl
        rw [hsumSrc, hsumDst]
        exact hbal }
  left_inv F := by
    ext x
    · simp
    · rfl
  right_inv F := by
    ext y
    · simp
    · rfl

@[simp, grind =]
theorem equivOfEdgeEquiv_apply_edge {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x) (hdst : ∀ x, G₂.dst (e x) = G₁.dst x)
    (F : ExitFlow G₁ a) (y : E₂) :
    (equivOfEdgeEquiv a e hsrc hdst F).edge y = F.edge (e.symm y) := rfl

@[simp, grind =]
theorem equivOfEdgeEquiv_apply_exit {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x) (hdst : ∀ x, G₂.dst (e x) = G₁.dst x)
    (F : ExitFlow G₁ a) (i : Fin m) :
    (equivOfEdgeEquiv a e hsrc hdst F).exit i = F.exit i := rfl

@[simp, grind =]
theorem equivOfEdgeEquiv_symm_apply_edge {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x) (hdst : ∀ x, G₂.dst (e x) = G₁.dst x)
    (F : ExitFlow G₂ a) (x : E₁) :
    ((equivOfEdgeEquiv a e hsrc hdst).symm F).edge x = F.edge (e x) := rfl

@[simp, grind =]
theorem equivOfEdgeEquiv_symm_apply_exit {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x) (hdst : ∀ x, G₂.dst (e x) = G₁.dst x)
    (F : ExitFlow G₂ a) (i : Fin m) :
    ((equivOfEdgeEquiv a e hsrc hdst).symm F).exit i = F.exit i := rfl

end ExitFlow

/-! ### Flow counts and uniqueness on terminal graphs -/

/-- Number of nonnegative integer exit flows on `G` with supply vector `a`. -/
noncomputable def exitFlowCard [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ) : ℕ :=
  Fintype.card (ExitFlow G a)

theorem exitFlowCard_def [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ) :
    exitFlowCard G a = Fintype.card (ExitFlow G a) := rfl

/-- Every ordered directed multigraph and supply vector admits at least one exit flow. -/
theorem exitFlowCard_pos [Fintype E] (G : OrderedDigraph m E) (a : Fin m → ℕ) :
    0 < exitFlowCard G a :=
  Fintype.card_pos

/-- Number of nonnegative integer exit flows on `G` with indegree supplies `G.indeg`. -/
noncomputable def indegExitFlowCard [Fintype E] (G : OrderedDigraph m E) : ℕ :=
  exitFlowCard G G.indeg

theorem indegExitFlowCard_def [Fintype E] (G : OrderedDigraph m E) :
    indegExitFlowCard G = exitFlowCard G G.indeg := rfl

/-- Every ordered directed multigraph admits at least one indegree exit flow. -/
theorem indegExitFlowCard_pos [Fintype E] (G : OrderedDigraph m E) :
    0 < indegExitFlowCard G :=
  exitFlowCard_pos G G.indeg

/-- Edge bijections intertwining `src` and `dst` preserve `exitFlowCard`. -/
theorem exitFlowCard_eq_of_edgeEquiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (a : Fin m → ℕ) (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x)
    (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) :
    exitFlowCard G₁ a = exitFlowCard G₂ a :=
  Fintype.card_congr (ExitFlow.equivOfEdgeEquiv a e hsrc hdst)

/-- Edge bijections intertwining `src` and `dst` preserve `indegExitFlowCard`. -/
theorem indegExitFlowCard_eq_of_edgeEquiv {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    {G₁ : OrderedDigraph m E₁} {G₂ : OrderedDigraph m E₂}
    (e : E₁ ≃ E₂)
    (hsrc : ∀ x, G₂.src (e x) = G₁.src x)
    (hdst : ∀ x, G₂.dst (e x) = G₁.dst x) :
    indegExitFlowCard G₁ = indegExitFlowCard G₂ := by
  have hindeg : G₁.indeg = G₂.indeg :=
    funext (OrderedDigraph.indeg_eq_of_edgeEquiv e hdst)
  rw [indegExitFlowCard_def, indegExitFlowCard_def, hindeg]
  exact exitFlowCard_eq_of_edgeEquiv G₂.indeg e hsrc hdst

@[simp, grind =]
theorem indegExitFlowCard_reindex {E₁ E₂ : Type*} [Fintype E₁] [Fintype E₂]
    (G : OrderedDigraph m E₁) (e : E₂ ≃ E₁) :
    indegExitFlowCard (G.reindex e) = indegExitFlowCard G :=
  indegExitFlowCard_eq_of_edgeEquiv e (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- In a terminal ordered directed multigraph, the unique indegree exit flow is the zero-edge
flow `ExitFlow.zero G G.indeg` (with `edge = 0` and `exit = G.indeg`). -/
theorem OrderedDigraph.IsTerminal.unique_indegExitFlow [Fintype E] {G : OrderedDigraph m E}
    (hG : G.IsTerminal) (F : IndegExitFlow G) :
    F = ExitFlow.zero G G.indeg := by
  have hedge : ∀ e : E, F.edge e = 0 := by
    intro e
    have hbal := F.balance (G.src e)
    have hdstEmpty : Finset.univ.filter (fun e₁ : E ↦ G.dst e₁ = G.src e) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e₁ _
      exact hG e₁ e
    have hindeg0 : G.indeg (G.src e) = 0 := hG.indeg_src_eq_zero e
    rw [hindeg0, hdstEmpty, Finset.sum_empty, Nat.add_zero] at hbal
    have hmem : e ∈ Finset.univ.filter (fun e' : E ↦ G.src e' = G.src e) := by simp
    have hle : F.edge e ≤ ∑ e' ∈ Finset.univ.filter (fun e' : E ↦ G.src e' = G.src e), F.edge e' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem
    omega
  ext x
  · exact hedge x
  · have hbal := F.balance x
    simp only [hedge, Finset.sum_const_zero, Nat.add_zero] at hbal
    exact hbal

/-- Every terminal ordered directed multigraph has exactly one indegree exit flow. -/
theorem OrderedDigraph.IsTerminal.indegExitFlowCard_eq_one [Fintype E] {G : OrderedDigraph m E}
    (hG : G.IsTerminal) :
    indegExitFlowCard G = 1 := by
  rw [indegExitFlowCard_def, exitFlowCard_def]
  let _ : Unique (IndegExitFlow G) :=
    { default := ExitFlow.zero G G.indeg
      uniq := hG.unique_indegExitFlow }
  exact Fintype.card_unique

/-- The complete ordered graph on one vertex admits a unique indegree exit flow. -/
theorem indegExitFlowCard_complete_one :
    indegExitFlowCard (completeOrderedDigraph 1) = 1 :=
  isTerminal_completeOrderedDigraph_one.indegExitFlowCard_eq_one

end ExitFlows

/-! ### Nontrivial witnesses on `Fin 3` -/

section Witnesses

/-- The terminal star on `Fin 3` with two edges `0 → 1` and `0 → 2`. -/
def starDigraphThree : OrderedDigraph 3 (Fin 2) where
  src _ := 0
  dst e := if e = 0 then 1 else 2
  src_lt_dst e := by
    fin_cases e <;> decide

/-- The non-terminal directed path `0 → 1 → 2` on `Fin 3`. -/
def pathDigraphThree : OrderedDigraph 3 (Fin 2) where
  src e := if e = 0 then 0 else 1
  dst e := if e = 0 then 1 else 2
  src_lt_dst e := by
    fin_cases e <;> decide

/-- The star `0 → 1, 0 → 2` on `Fin 3` is terminal. -/
theorem isTerminal_starDigraphThree : starDigraphThree.IsTerminal := by
  intro e₁ e₂
  fin_cases e₁ <;> fin_cases e₂ <;> decide

/-- The terminal star on `Fin 3` has exactly one indegree exit flow. -/
theorem indegExitFlowCard_starDigraphThree :
    indegExitFlowCard starDigraphThree = 1 :=
  isTerminal_starDigraphThree.indegExitFlowCard_eq_one

/-- The directed path `0 → 1 → 2` on `Fin 3` is not terminal. -/
theorem not_isTerminal_pathDigraphThree : ¬ pathDigraphThree.IsTerminal := by
  intro h
  exact h 0 1 rfl

/-- The directed path `0 → 1 → 2` admits a nonzero indegree exit flow sending `1` unit along the
edge `1 → 2`. -/
theorem exists_nontrivial_indegExitFlow_pathDigraphThree :
    ∃ F : IndegExitFlow pathDigraphThree,
      F ≠ ExitFlow.zero pathDigraphThree pathDigraphThree.indeg := by
  let F : IndegExitFlow pathDigraphThree :=
    { edge := fun e ↦ if e = 0 then 0 else 1
      exit := fun i ↦ if i = 2 then 2 else 0
      balance := fun i ↦ by
        fin_cases i <;> decide }
  refine ⟨F, fun h ↦ ?_⟩
  have h1 : F.edge 1 = (ExitFlow.zero pathDigraphThree pathDigraphThree.indeg).edge 1 :=
    congrArg (fun x ↦ x.edge 1) h
  simp [F] at h1

/-- Non-vacuity witness: there exists a terminal ordered directed multigraph on `Fin 3` with two
edges. -/
theorem exists_isTerminal_orderedDigraph :
    ∃ G : OrderedDigraph 3 (Fin 2), G.IsTerminal :=
  ⟨starDigraphThree, isTerminal_starDigraphThree⟩

/-- Non-tautology witness: there exists a non-terminal ordered directed multigraph on `Fin 3` with
two edges. -/
theorem exists_not_isTerminal_orderedDigraph :
    ∃ G : OrderedDigraph 3 (Fin 2), ¬ G.IsTerminal :=
  ⟨pathDigraphThree, not_isTerminal_pathDigraphThree⟩

end Witnesses

end FlowPolytope
