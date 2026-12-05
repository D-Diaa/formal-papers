/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import TauCeti.Combinatorics.Network.Excess

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Series–Parallel Digraphs and SP-Tree Decompositions

Edge-version two-terminal series–parallel directed multigraphs represented over an explicit arrow
family `Q : V → V → Type v` via binary decomposition trees (`SPTree`). Every well-formed
`sp`-tree encodes an acyclic two-terminal subdigraph `(V_ω, E_ω)` with distinct start and end
terminals `(u_ω, v_ω)`, inner vertices `V_ω^\circ = V_ω \ {u_ω, v_ω}`, disjoint arrow
decompositions across sibling subtrees, and binary position addressing (`IsPos`, `node`, `allPos`).

## Main declarations

* `Combinatorics.Network.SPNodeKind`, `Combinatorics.Network.SPTree`: inductive `sp`-tree nodes
  (`leaf` / `q`, `series` / `s`, `parallel` / `p`), terminals (`startNode`, `endNode`), vertex
  sets, inner vertices, arrow sets, and restriction of `TauCeti.Assignment`.
* `Combinatorics.Network.SPTree.IsWellFormed`, `Combinatorics.Network.SPTree.IsSPDecompFor`,
  `Combinatorics.Network.IsSeriesParallelDigraph`: well-formed `sp`-decompositions and edge-version
  series–parallel digraph predicate.
* `Combinatorics.Network.SPTree.IsPos`, `Combinatorics.Network.SPTree.node`,
  `Combinatorics.Network.SPTree.allPos`, `Combinatorics.Network.SPTree.nodeFinset`: binary tree
  positions (`List Bool`), subtree addressing, boundary isolation, and incomparable-subtree
  disjointness.
* `Combinatorics.Network.exists_nontrivial_isSeriesParallelDigraph`: nontrivial diamond witness.
-/

@[expose] public section

namespace Combinatorics.Network

universe u v w

/-! ### 1. SP-Trees, Subdigraphs, and Assignment Restriction -/

/-- Node classification of a series–parallel decomposition tree: leaf (`q`), series (`s`), or
parallel (`p`). -/
inductive SPNodeKind : Type
  | q
  | s
  | p
  deriving DecidableEq, Repr

/-- Binary decomposition tree of an edge-version two-terminal series–parallel directed multigraph
over vertex type `V` and arrow family `Q`. -/
inductive SPTree (V : Type u) (Q : V → V → Type v) : Type (max u v)
  | leaf (u v : V) (e : Q u v) : SPTree V Q
  | series (left right : SPTree V Q) : SPTree V Q
  | parallel (left right : SPTree V Q) : SPTree V Q

namespace SPTree

section Structural

variable {V : Type u} {Q : V → V → Type v}

/-- Designated start terminal `u_ω` of an `sp`-tree `t`. -/
def startNode : SPTree V Q → V
  | leaf u _ _ => u
  | series l _ => l.startNode
  | parallel l _ => l.startNode

@[simp, grind =] theorem startNode_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).startNode = u := rfl

@[simp, grind =] theorem startNode_series (l r : SPTree V Q) :
    (series l r).startNode = l.startNode := rfl

@[simp, grind =] theorem startNode_parallel (l r : SPTree V Q) :
    (parallel l r).startNode = l.startNode := rfl

/-- Designated end terminal `v_ω` of an `sp`-tree `t`. -/
def endNode : SPTree V Q → V
  | leaf _ v _ => v
  | series _ r => r.endNode
  | parallel l _ => l.endNode

@[simp, grind =] theorem endNode_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).endNode = v := rfl

@[simp, grind =] theorem endNode_series (l r : SPTree V Q) :
    (series l r).endNode = r.endNode := rfl

@[simp, grind =] theorem endNode_parallel (l r : SPTree V Q) :
    (parallel l r).endNode = l.endNode := rfl

/-- Node type (`q`, `s`, or `p`) at the root of `t`. -/
def kind : SPTree V Q → SPNodeKind
  | leaf _ _ _ => .q
  | series _ _ => .s
  | parallel _ _ => .p

@[simp, grind =] theorem kind_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).kind = .q := rfl

@[simp, grind =] theorem kind_series (l r : SPTree V Q) :
    (series l r).kind = .s := rfl

@[simp, grind =] theorem kind_parallel (l r : SPTree V Q) :
    (parallel l r).kind = .p := rfl

/-- Number of tree nodes in `t`. -/
def size : SPTree V Q → ℕ
  | leaf _ _ _ => 1
  | series l r => 1 + l.size + r.size
  | parallel l r => 1 + l.size + r.size

@[simp, grind =] theorem size_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).size = 1 := rfl

@[simp, grind =] theorem size_series (l r : SPTree V Q) :
    (series l r).size = 1 + l.size + r.size := rfl

@[simp, grind =] theorem size_parallel (l r : SPTree V Q) :
    (parallel l r).size = 1 + l.size + r.size := rfl

theorem size_pos (t : SPTree V Q) : 0 < t.size := by
  cases t <;> simp [size]

/-- Vertex set `V_ω` of the subdigraph represented by `t`. -/
def vertexSet : SPTree V Q → Set V
  | leaf u v _ => {u, v}
  | series l r => l.vertexSet ∪ r.vertexSet
  | parallel l r => l.vertexSet ∪ r.vertexSet

@[simp, grind =] theorem vertexSet_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).vertexSet = {u, v} := rfl

@[simp, grind =] theorem vertexSet_series (l r : SPTree V Q) :
    (series l r).vertexSet = l.vertexSet ∪ r.vertexSet := rfl

@[simp, grind =] theorem vertexSet_parallel (l r : SPTree V Q) :
    (parallel l r).vertexSet = l.vertexSet ∪ r.vertexSet := rfl

/-- Inner vertices `V_ω^\circ := V_ω \ {u_ω, v_ω}` of the subdigraph represented by `t`. -/
def innerVertices (t : SPTree V Q) : Set V :=
  t.vertexSet \ {t.startNode, t.endNode}

theorem innerVertices_def (t : SPTree V Q) :
    t.innerVertices = t.vertexSet \ {t.startNode, t.endNode} := rfl

@[simp, grind =] theorem mem_innerVertices_iff (t : SPTree V Q) (x : V) :
    x ∈ t.innerVertices ↔ x ∈ t.vertexSet ∧ x ≠ t.startNode ∧ x ≠ t.endNode := by
  simp [innerVertices_def, not_or]

/-- List of all arrows represented by the leaves of `t`. -/
def arrowList : SPTree V Q → List (Σ x y : V, Q x y)
  | leaf u v e => [⟨u, v, e⟩]
  | series l r => l.arrowList ++ r.arrowList
  | parallel l r => l.arrowList ++ r.arrowList

@[simp, grind =] theorem arrowList_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).arrowList = [⟨u, v, e⟩] := rfl

@[simp, grind =] theorem arrowList_series (l r : SPTree V Q) :
    (series l r).arrowList = l.arrowList ++ r.arrowList := rfl

@[simp, grind =] theorem arrowList_parallel (l r : SPTree V Q) :
    (parallel l r).arrowList = l.arrowList ++ r.arrowList := rfl

/-- Arrow set `E_ω` of the subdigraph represented by `t`. -/
def arrowSet (t : SPTree V Q) : Set (Σ x y : V, Q x y) :=
  {a | a ∈ t.arrowList}

theorem arrowSet_def (t : SPTree V Q) : t.arrowSet = {a | a ∈ t.arrowList} := rfl

@[simp, grind =] theorem mem_arrowSet_iff (t : SPTree V Q) (a : Σ x y : V, Q x y) :
    a ∈ t.arrowSet ↔ a ∈ t.arrowList := Iff.rfl

@[simp, grind =] theorem arrowSet_leaf (u v : V) (e : Q u v) :
    (leaf u v e : SPTree V Q).arrowSet = {⟨u, v, e⟩} := by
  ext a; simp [arrowSet_def]

@[simp, grind =] theorem arrowSet_series (l r : SPTree V Q) :
    (series l r).arrowSet = l.arrowSet ∪ r.arrowSet := by
  ext a; simp [arrowSet_def]

@[simp, grind =] theorem arrowSet_parallel (l r : SPTree V Q) :
    (parallel l r).arrowSet = l.arrowSet ∪ r.arrowSet := by
  ext a; simp [arrowSet_def]

/-- Restriction of an arrow assignment `f` to the arrows of `t` (zero outside `t.arrowSet`). -/
noncomputable def restrict (t : SPTree V Q) {K : Type w} [Zero K]
    (f : TauCeti.Assignment Q K) : TauCeti.Assignment Q K := by
  classical
  exact fun x y e ↦ if (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet then f e else 0

theorem restrict_def (t : SPTree V Q) {K : Type w} [Zero K] (f : TauCeti.Assignment Q K) :
    t.restrict f =
      (by
        classical
        exact fun x y e ↦ if (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet then f e else 0) :=
  rfl

@[simp] theorem restrict_apply_mem (t : SPTree V Q) {K : Type w} [Zero K]
    (f : TauCeti.Assignment Q K) {x y : V} {e : Q x y}
    (he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet) :
    t.restrict f e = f e := by
  classical simp [restrict_def, he]

@[simp] theorem restrict_apply_notMem (t : SPTree V Q) {K : Type w} [Zero K]
    (f : TauCeti.Assignment Q K) {x y : V} {e : Q x y}
    (he : (⟨x, y, e⟩ : Σ x y, Q x y) ∉ t.arrowSet) :
    t.restrict f e = 0 := by
  classical simp [restrict_def, he]

theorem restrict_nonneg (t : SPTree V Q) {K : Type w} [Zero K] [Preorder K]
    {f : TauCeti.Assignment Q K} (hf : 0 ≤ f) : 0 ≤ t.restrict f := by
  classical
  intro x y e
  by_cases he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet
  · rw [restrict_apply_mem t f he]; exact hf x y e
  · rw [restrict_apply_notMem t f he]; exact (le_rfl : (0 : K) ≤ 0)

@[simp] theorem restrict_zero (t : SPTree V Q) {K : Type w} [Zero K] :
    t.restrict (0 : TauCeti.Assignment Q K) = 0 := by
  classical
  funext x y e
  by_cases he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet <;> simp [he]

@[simp] theorem restrict_add (t : SPTree V Q) {K : Type w} [AddZeroClass K]
    (f g : TauCeti.Assignment Q K) :
    t.restrict (f + g) = t.restrict f + t.restrict g := by
  classical
  funext x y e
  by_cases he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet <;> simp [he]

@[simp] theorem restrict_sub (t : SPTree V Q) {K : Type w} [AddGroup K]
    (f g : TauCeti.Assignment Q K) :
    t.restrict (f - g) = t.restrict f - t.restrict g := by
  classical
  funext x y e
  by_cases he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet <;> simp [he]

@[simp] theorem restrict_smul (t : SPTree V Q) {R K : Type*} [Zero K] [SMulZeroClass R K]
    (c : R) (f : TauCeti.Assignment Q K) :
    t.restrict (c • f) = c • t.restrict f := by
  classical
  funext x y e
  by_cases he : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet <;> simp [he]

theorem restrict_union_disjoint {t₁ t₂ : SPTree V Q} (hdisj : Disjoint t₁.arrowSet t₂.arrowSet)
    {K : Type w} [AddZeroClass K] (f : TauCeti.Assignment Q K) {t : SPTree V Q}
    (ht : t.arrowSet = t₁.arrowSet ∪ t₂.arrowSet) :
    t.restrict f = t₁.restrict f + t₂.restrict f := by
  classical
  funext x y e
  by_cases h1 : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t₁.arrowSet
  · have h2 : (⟨x, y, e⟩ : Σ x y, Q x y) ∉ t₂.arrowSet := Set.disjoint_left.mp hdisj h1
    have htmem : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet := ht ▸ Or.inl h1
    simp [htmem, h1, h2]
  · by_cases h2 : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t₂.arrowSet
    · have htmem : (⟨x, y, e⟩ : Σ x y, Q x y) ∈ t.arrowSet := ht ▸ Or.inr h2
      simp [htmem, h1, h2]
    · have htnot : (⟨x, y, e⟩ : Σ x y, Q x y) ∉ t.arrowSet := by simp [ht, h1, h2]
      simp [htnot, h1, h2]

end Structural

/-! ### 2. Well-Formedness and Full SP-Decompositions -/

section WellFormed

variable {V : Type u} {Q : V → V → Type v}

/-- Structural well-formedness of an `sp`-tree `t`: every leaf is a non-loop arc, series
compositions glue at a unique shared terminal `l.endNode = r.startNode`, parallel compositions
share only `{startNode, endNode}`, and sibling arrow sets are disjoint. -/
def IsWellFormed : SPTree V Q → Prop
  | leaf u v _ => u ≠ v
  | series l r =>
      l.IsWellFormed ∧ r.IsWellFormed ∧ l.endNode = r.startNode ∧
        l.vertexSet ∩ r.vertexSet = {l.endNode} ∧ Disjoint l.arrowSet r.arrowSet
  | parallel l r =>
      l.IsWellFormed ∧ r.IsWellFormed ∧ l.startNode = r.startNode ∧ l.endNode = r.endNode ∧
        l.vertexSet ∩ r.vertexSet = {l.startNode, l.endNode} ∧ Disjoint l.arrowSet r.arrowSet

theorem isWellFormed_leaf {u v : V} {e : Q u v} :
    (leaf u v e : SPTree V Q).IsWellFormed ↔ u ≠ v := Iff.rfl

theorem isWellFormed_series {l r : SPTree V Q} :
    (series l r).IsWellFormed ↔
      l.IsWellFormed ∧ r.IsWellFormed ∧ l.endNode = r.startNode ∧
        l.vertexSet ∩ r.vertexSet = {l.endNode} ∧ Disjoint l.arrowSet r.arrowSet := Iff.rfl

theorem isWellFormed_parallel {l r : SPTree V Q} :
    (parallel l r).IsWellFormed ↔
      l.IsWellFormed ∧ r.IsWellFormed ∧ l.startNode = r.startNode ∧ l.endNode = r.endNode ∧
        l.vertexSet ∩ r.vertexSet = {l.startNode, l.endNode} ∧ Disjoint l.arrowSet r.arrowSet :=
  Iff.rfl

/-- An `sp`-tree `T` is a complete two-terminal decomposition of `(V, Q)` with start node `u₀`
and end node `v₀` if it is well-formed, covers all vertices and all arrows of `Q`, and has
terminals `(u₀, v₀)`. -/
def IsSPDecompFor (T : SPTree V Q) (u₀ v₀ : V) : Prop :=
  T.IsWellFormed ∧ T.startNode = u₀ ∧ T.endNode = v₀ ∧
    T.vertexSet = Set.univ ∧ T.arrowSet = Set.univ

theorem isSPDecompFor_def (T : SPTree V Q) (u₀ v₀ : V) :
    T.IsSPDecompFor u₀ v₀ ↔
      T.IsWellFormed ∧ T.startNode = u₀ ∧ T.endNode = v₀ ∧
        T.vertexSet = Set.univ ∧ T.arrowSet = Set.univ := Iff.rfl

namespace IsWellFormed

theorem left_of_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) : l.IsWellFormed :=
  h.1

theorem right_of_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) : r.IsWellFormed :=
  h.2.1

theorem endNode_eq_startNode {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    l.endNode = r.startNode := h.2.2.1

theorem inter_vertexSet_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    l.vertexSet ∩ r.vertexSet = {l.endNode} := h.2.2.2.1

theorem disjoint_arrowSet_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    Disjoint l.arrowSet r.arrowSet := h.2.2.2.2

theorem left_of_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) : l.IsWellFormed :=
  h.1

theorem right_of_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) : r.IsWellFormed :=
  h.2.1

theorem startNode_eq_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) :
    l.startNode = r.startNode := h.2.2.1

theorem endNode_eq_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) :
    l.endNode = r.endNode := h.2.2.2.1

theorem inter_vertexSet_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) :
    l.vertexSet ∩ r.vertexSet = {l.startNode, l.endNode} := h.2.2.2.2.1

theorem disjoint_arrowSet_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) :
    Disjoint l.arrowSet r.arrowSet := h.2.2.2.2.2

theorem startNode_mem {t : SPTree V Q} (h : t.IsWellFormed) : t.startNode ∈ t.vertexSet := by
  induction t with
  | leaf u v _ => simp
  | series l _ ihl _ => exact Or.inl (ihl h.left_of_series)
  | parallel l _ ihl _ => exact Or.inl (ihl h.left_of_parallel)

theorem endNode_mem {t : SPTree V Q} (h : t.IsWellFormed) : t.endNode ∈ t.vertexSet := by
  induction t with
  | leaf u v _ => simp
  | series _ r _ ihr => exact Or.inr (ihr h.right_of_series)
  | parallel l _ ihl _ => exact Or.inl (ihl h.left_of_parallel)

theorem startNode_ne_endNode {t : SPTree V Q} (h : t.IsWellFormed) : t.startNode ≠ t.endNode := by
  induction t with
  | leaf u v _ => exact h
  | series l r ihl _ =>
    intro heq
    have hm1 : l.startNode ∈ l.vertexSet := startNode_mem h.left_of_series
    have hm2 : l.startNode ∈ r.vertexSet := heq ▸ endNode_mem h.right_of_series
    have hinter : l.startNode ∈ l.vertexSet ∩ r.vertexSet := ⟨hm1, hm2⟩
    rw [h.inter_vertexSet_series, Set.mem_singleton_iff] at hinter
    exact ihl h.left_of_series hinter
  | parallel l _ ihl _ => exact ihl h.left_of_parallel

theorem endNode_notMem_left_of_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    r.endNode ∉ l.vertexSet := by
  intro hm
  have hinter : r.endNode ∈ l.vertexSet ∩ r.vertexSet := ⟨hm, endNode_mem h.right_of_series⟩
  rw [h.inter_vertexSet_series, Set.mem_singleton_iff, h.endNode_eq_startNode] at hinter
  exact startNode_ne_endNode h.right_of_series hinter.symm

theorem startNode_notMem_right_of_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    l.startNode ∉ r.vertexSet := by
  intro hm
  have hinter : l.startNode ∈ l.vertexSet ∩ r.vertexSet := ⟨startNode_mem h.left_of_series, hm⟩
  rw [h.inter_vertexSet_series, Set.mem_singleton_iff] at hinter
  exact startNode_ne_endNode h.left_of_series hinter

theorem mem_vertexSet_of_mem_arrowSet {t : SPTree V Q} (h : t.IsWellFormed)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) : a.1 ∈ t.vertexSet ∧ a.2.1 ∈ t.vertexSet := by
  induction t with
  | leaf u v e =>
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha
    subst ha; simp
  | series l r ihl ihr =>
    simp only [arrowSet_series, Set.mem_union] at ha
    rcases ha with hl | hr
    · obtain ⟨h1, h2⟩ := ihl h.left_of_series hl; exact ⟨Or.inl h1, Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := ihr h.right_of_series hr; exact ⟨Or.inr h1, Or.inr h2⟩
  | parallel l r ihl ihr =>
    simp only [arrowSet_parallel, Set.mem_union] at ha
    rcases ha with hl | hr
    · obtain ⟨h1, h2⟩ := ihl h.left_of_parallel hl; exact ⟨Or.inl h1, Or.inl h2⟩
    · obtain ⟨h1, h2⟩ := ihr h.right_of_parallel hr; exact ⟨Or.inr h1, Or.inr h2⟩

theorem src_ne_tgt_of_mem_arrowSet {t : SPTree V Q} (h : t.IsWellFormed)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) : a.1 ≠ a.2.1 := by
  induction t with
  | leaf u v e =>
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha
    subst ha; exact h
  | series l r ihl ihr =>
    rcases (arrowSet_series l r ▸ ha) with hl | hr
    · exact ihl h.left_of_series hl
    · exact ihr h.right_of_series hr
  | parallel l r ihl ihr =>
    rcases (arrowSet_parallel l r ▸ ha) with hl | hr
    · exact ihl h.left_of_parallel hl
    · exact ihr h.right_of_parallel hr

theorem tgt_ne_startNode_of_mem_arrowSet {t : SPTree V Q} (h : t.IsWellFormed)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) : a.2.1 ≠ t.startNode := by
  induction t with
  | leaf u v e =>
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha
    subst ha; exact h.symm
  | series l r ihl _ =>
    rcases (arrowSet_series l r ▸ ha) with hl | hr
    · exact ihl h.left_of_series hl
    · have h2 := (mem_vertexSet_of_mem_arrowSet h.right_of_series hr).2
      intro heq
      rw [startNode_series] at heq
      exact startNode_notMem_right_of_series h (heq ▸ h2)
  | parallel l r ihl ihr =>
    rcases (arrowSet_parallel l r ▸ ha) with hl | hr
    · exact ihl h.left_of_parallel hl
    · rw [startNode_parallel, h.startNode_eq_parallel]
      exact ihr h.right_of_parallel hr

theorem src_ne_endNode_of_mem_arrowSet {t : SPTree V Q} (h : t.IsWellFormed)
    {a : Σ x y : V, Q x y} (ha : a ∈ t.arrowSet) : a.1 ≠ t.endNode := by
  induction t with
  | leaf u v e =>
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha
    subst ha; exact h
  | series l r _ ihr =>
    rcases (arrowSet_series l r ▸ ha) with hl | hr
    · have h1 := (mem_vertexSet_of_mem_arrowSet h.left_of_series hl).1
      intro heq
      rw [endNode_series] at heq
      exact endNode_notMem_left_of_series h (heq ▸ h1)
    · exact ihr h.right_of_series hr
  | parallel l r ihl ihr =>
    rcases (arrowSet_parallel l r ▸ ha) with hl | hr
    · exact ihl h.left_of_parallel hl
    · rw [endNode_parallel, h.endNode_eq_parallel]
      exact ihr h.right_of_parallel hr

theorem exists_mem_arrowSet_src {t : SPTree V Q} (h : t.IsWellFormed) :
    ∃ a ∈ t.arrowSet, a.1 = t.startNode := by
  induction t with
  | leaf u v e => exact ⟨⟨u, v, e⟩, by simp, rfl⟩
  | series l r ihl _ =>
    obtain ⟨a, ha, hsrc⟩ := ihl h.left_of_series
    exact ⟨a, (arrowSet_series l r).symm ▸ Set.mem_union_left _ ha, hsrc⟩
  | parallel l r ihl _ =>
    obtain ⟨a, ha, hsrc⟩ := ihl h.left_of_parallel
    exact ⟨a, (arrowSet_parallel l r).symm ▸ Set.mem_union_left _ ha, hsrc⟩

theorem exists_mem_arrowSet_tgt {t : SPTree V Q} (h : t.IsWellFormed) :
    ∃ a ∈ t.arrowSet, a.2.1 = t.endNode := by
  induction t with
  | leaf u v e => exact ⟨⟨u, v, e⟩, by simp, rfl⟩
  | series l r _ ihr =>
    obtain ⟨a, ha, htgt⟩ := ihr h.right_of_series
    exact ⟨a, (arrowSet_series l r).symm ▸ Set.mem_union_right _ ha, htgt⟩
  | parallel l r ihl _ =>
    obtain ⟨a, ha, htgt⟩ := ihl h.left_of_parallel
    exact ⟨a, (arrowSet_parallel l r).symm ▸ Set.mem_union_left _ ha, htgt⟩

theorem innerVertices_left_subset_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    l.innerVertices ⊆ (series l r).innerVertices := by
  intro x hx
  simp only [mem_innerVertices_iff, vertexSet_series, startNode_series, endNode_series] at hx ⊢
  refine ⟨Or.inl hx.1, hx.2.1, ?_⟩
  intro heq
  exact endNode_notMem_left_of_series h (heq ▸ hx.1)

theorem innerVertices_right_subset_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    r.innerVertices ⊆ (series l r).innerVertices := by
  intro x hx
  simp only [mem_innerVertices_iff, vertexSet_series, startNode_series, endNode_series] at hx ⊢
  refine ⟨Or.inr hx.1, ?_, hx.2.2⟩
  intro heq
  exact startNode_notMem_right_of_series h (heq ▸ hx.1)

theorem endNode_mem_innerVertices_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    l.endNode ∈ (series l r).innerVertices := by
  simp only [mem_innerVertices_iff, vertexSet_series, startNode_series, endNode_series]
  refine ⟨Or.inl (endNode_mem h.left_of_series), ?_, ?_⟩
  · exact (startNode_ne_endNode h.left_of_series).symm
  · rw [h.endNode_eq_startNode]
    exact startNode_ne_endNode h.right_of_series

theorem innerVertices_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) :
    (series l r).innerVertices = l.innerVertices ∪ {l.endNode} ∪ r.innerVertices := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [mem_innerVertices_iff, vertexSet_series, startNode_series, endNode_series,
      Set.mem_union, Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨hl | hr, hxs, hxt⟩
    · by_cases hm : x = l.endNode
      · exact Or.inl (Or.inr hm)
      · exact Or.inl (Or.inl ⟨hl, hxs, hm⟩)
    · by_cases hm : x = r.startNode
      · exact Or.inl (Or.inr (h.endNode_eq_startNode ▸ hm))
      · exact Or.inr ⟨hr, hm, hxt⟩
  · rintro x ((hx | rfl) | hx)
    · exact innerVertices_left_subset_series h hx
    · exact endNode_mem_innerVertices_series h
    · exact innerVertices_right_subset_series h hx

theorem disjoint_innerVertices_right_of_series {l r : SPTree V Q}
    (h : (series l r).IsWellFormed) : Disjoint l.innerVertices r.vertexSet := by
  rw [Set.disjoint_left]
  intro x hx hr
  have hinter : x ∈ l.vertexSet ∩ r.vertexSet := ⟨(mem_innerVertices_iff l x).mp hx |>.1, hr⟩
  rw [h.inter_vertexSet_series, Set.mem_singleton_iff] at hinter
  exact ((mem_innerVertices_iff l x).mp hx).2.2 hinter

theorem disjoint_innerVertices_left_of_series {l r : SPTree V Q}
    (h : (series l r).IsWellFormed) : Disjoint r.innerVertices l.vertexSet := by
  rw [Set.disjoint_left]
  intro x hx hl
  have hinter : x ∈ l.vertexSet ∩ r.vertexSet := ⟨hl, (mem_innerVertices_iff r x).mp hx |>.1⟩
  rw [h.inter_vertexSet_series, Set.mem_singleton_iff, h.endNode_eq_startNode] at hinter
  exact ((mem_innerVertices_iff r x).mp hx).2.1 hinter

theorem innerVertices_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) :
    (parallel l r).innerVertices = l.innerVertices ∪ r.innerVertices := by
  ext x
  simp only [mem_innerVertices_iff, vertexSet_parallel, startNode_parallel, endNode_parallel,
    Set.mem_union]
  rw [← h.startNode_eq_parallel, ← h.endNode_eq_parallel]
  tauto

theorem disjoint_innerVertices_right_of_parallel {l r : SPTree V Q}
    (h : (parallel l r).IsWellFormed) : Disjoint l.innerVertices r.vertexSet := by
  rw [Set.disjoint_left]
  intro x hx hr
  have hinter : x ∈ l.vertexSet ∩ r.vertexSet := ⟨(mem_innerVertices_iff l x).mp hx |>.1, hr⟩
  rw [h.inter_vertexSet_parallel, Set.mem_insert_iff, Set.mem_singleton_iff] at hinter
  rcases hinter with hs | ht
  · exact ((mem_innerVertices_iff l x).mp hx).2.1 hs
  · exact ((mem_innerVertices_iff l x).mp hx).2.2 ht

theorem disjoint_innerVertices_left_of_parallel {l r : SPTree V Q}
    (h : (parallel l r).IsWellFormed) : Disjoint r.innerVertices l.vertexSet := by
  rw [Set.disjoint_left]
  intro x hx hl
  have hinter : x ∈ l.vertexSet ∩ r.vertexSet := ⟨hl, (mem_innerVertices_iff r x).mp hx |>.1⟩
  rw [h.inter_vertexSet_parallel, Set.mem_insert_iff, Set.mem_singleton_iff,
    h.startNode_eq_parallel, h.endNode_eq_parallel] at hinter
  rcases hinter with hs | ht
  · exact ((mem_innerVertices_iff r x).mp hx).2.1 hs
  · exact ((mem_innerVertices_iff r x).mp hx).2.2 ht

theorem nodup_arrowList {t : SPTree V Q} (h : t.IsWellFormed) : t.arrowList.Nodup := by
  induction t with
  | leaf u v e => simp
  | series l r ihl ihr =>
    rw [arrowList_series, List.nodup_append]
    refine ⟨ihl h.left_of_series, ihr h.right_of_series, fun a hal b hbr hab ↦ ?_⟩
    subst hab
    exact Set.disjoint_left.mp h.disjoint_arrowSet_series ((mem_arrowSet_iff l a).mpr hal)
      ((mem_arrowSet_iff r a).mpr hbr)
  | parallel l r ihl ihr =>
    rw [arrowList_parallel, List.nodup_append]
    refine ⟨ihl h.left_of_parallel, ihr h.right_of_parallel, fun a hal b hbr hab ↦ ?_⟩
    subst hab
    exact Set.disjoint_left.mp h.disjoint_arrowSet_parallel ((mem_arrowSet_iff l a).mpr hal)
      ((mem_arrowSet_iff r a).mpr hbr)

theorem restrict_series {l r : SPTree V Q} (h : (series l r).IsWellFormed) {K : Type w}
    [AddZeroClass K] (f : TauCeti.Assignment Q K) :
    (series l r).restrict f = l.restrict f + r.restrict f :=
  restrict_union_disjoint h.disjoint_arrowSet_series f (arrowSet_series l r)

theorem restrict_parallel {l r : SPTree V Q} (h : (parallel l r).IsWellFormed) {K : Type w}
    [AddZeroClass K] (f : TauCeti.Assignment Q K) :
    (parallel l r).restrict f = l.restrict f + r.restrict f :=
  restrict_union_disjoint h.disjoint_arrowSet_parallel f (arrowSet_parallel l r)

end IsWellFormed

end WellFormed

/-! ### 3. Tree Positions, Subtree Addressing, and Boundary Invariants -/

section Positions

variable {V : Type u} {Q : V → V → Type v}

/-- Optional subtree lookup at a binary path `p : List Bool` (`false` = left, `true` = right). -/
def subtree? : SPTree V Q → List Bool → Option (SPTree V Q)
  | t, [] => some t
  | leaf _ _ _, _ :: _ => none
  | series l _, false :: p => l.subtree? p
  | series _ r, true :: p => r.subtree? p
  | parallel l _, false :: p => l.subtree? p
  | parallel _ r, true :: p => r.subtree? p

theorem subtree?_append (t : SPTree V Q) (p q : List Bool) :
    t.subtree? (p ++ q) = (t.subtree? p).bind (·.subtree? q) := by
  induction p generalizing t with
  | nil => simp [subtree?]
  | cons b p ih =>
    cases t with
    | leaf u v e => simp [subtree?]
    | series l r => cases b <;> exact ih _
    | parallel l r => cases b <;> exact ih _

/-- Predicate expressing that `p : List Bool` addresses a valid node in `t`. -/
def IsPos (t : SPTree V Q) (p : List Bool) : Prop :=
  (t.subtree? p).isSome

theorem isPos_def (t : SPTree V Q) (p : List Bool) : t.IsPos p ↔ (t.subtree? p).isSome := Iff.rfl

@[simp] theorem isPos_nil (t : SPTree V Q) : t.IsPos [] := by simp [isPos_def, subtree?]

@[simp, grind =] theorem isPos_leaf (u v : V) (e : Q u v) (p : List Bool) :
    (leaf u v e : SPTree V Q).IsPos p ↔ p = [] := by
  cases p <;> simp [isPos_def, subtree?]

@[simp, grind =] theorem isPos_series_false (l r : SPTree V Q) (p : List Bool) :
    (series l r).IsPos (false :: p) ↔ l.IsPos p := Iff.rfl

@[simp, grind =] theorem isPos_series_true (l r : SPTree V Q) (p : List Bool) :
    (series l r).IsPos (true :: p) ↔ r.IsPos p := Iff.rfl

@[simp, grind =] theorem isPos_parallel_false (l r : SPTree V Q) (p : List Bool) :
    (parallel l r).IsPos (false :: p) ↔ l.IsPos p := Iff.rfl

@[simp, grind =] theorem isPos_parallel_true (l r : SPTree V Q) (p : List Bool) :
    (parallel l r).IsPos (true :: p) ↔ r.IsPos p := Iff.rfl

/-- Subtree of `t` at position `p` (defaulting to `t` when `¬ t.IsPos p`). -/
def node (t : SPTree V Q) (p : List Bool) : SPTree V Q :=
  (t.subtree? p).getD t

@[simp, grind =] theorem node_nil (t : SPTree V Q) : t.node [] = t := by
  simp [node, subtree?]

theorem subtree?_eq_some_node {t : SPTree V Q} {p : List Bool} (hp : t.IsPos p) :
    t.subtree? p = some (t.node p) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [node, hs]

@[simp, grind =] theorem node_series_false (l r : SPTree V Q) (p : List Bool) (hp : l.IsPos p) :
    (series l r).node (false :: p) = l.node p := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [node, subtree?, hs]

@[simp, grind =] theorem node_series_true (l r : SPTree V Q) (p : List Bool) (hp : r.IsPos p) :
    (series l r).node (true :: p) = r.node p := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [node, subtree?, hs]

@[simp, grind =] theorem node_parallel_false (l r : SPTree V Q) (p : List Bool) (hp : l.IsPos p) :
    (parallel l r).node (false :: p) = l.node p := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [node, subtree?, hs]

@[simp, grind =] theorem node_parallel_true (l r : SPTree V Q) (p : List Bool) (hp : r.IsPos p) :
    (parallel l r).node (true :: p) = r.node p := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hp
  simp [node, subtree?, hs]

theorem node_append {t : SPTree V Q} {p q : List Bool} (hp : t.IsPos p) :
    (t.node p).IsPos q ↔ t.IsPos (p ++ q) := by
  simp [isPos_def, subtree?_append, subtree?_eq_some_node hp]

theorem node_node {t : SPTree V Q} {p q : List Bool} (hp : t.IsPos p)
    (hq : (t.node p).IsPos q) : (t.node p).node q = t.node (p ++ q) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hq
  have hs2 : t.subtree? (p ++ q) = some s := by
    rw [subtree?_append, subtree?_eq_some_node hp, Option.bind_some, hs]
  have h1 : (t.node p).node q = s := by
    calc
      (t.node p).node q = ((t.node p).subtree? q).getD (t.node p) := rfl
      _ = s := by rw [hs]; rfl
  have h2 : t.node (p ++ q) = s := by simp [node, hs2]
  exact h1.trans h2.symm

/-- Complete list of all valid node positions in `t`. -/
def allPos : SPTree V Q → List (List Bool)
  | leaf _ _ _ => [[]]
  | series l r => [] :: (l.allPos.map (false :: ·) ++ r.allPos.map (true :: ·))
  | parallel l r => [] :: (l.allPos.map (false :: ·) ++ r.allPos.map (true :: ·))

@[simp] theorem mem_allPos_iff (t : SPTree V Q) (p : List Bool) :
    p ∈ t.allPos ↔ t.IsPos p := by
  induction t generalizing p with
  | leaf u v e => cases p <;> simp [allPos]
  | series l r ihl ihr =>
    cases p with
    | nil => simp [allPos]
    | cons b p => cases b <;> simp [allPos, ihl, ihr]
  | parallel l r ihl ihr =>
    cases p with
    | nil => simp [allPos]
    | cons b p => cases b <;> simp [allPos, ihl, ihr]

theorem nodup_allPos (t : SPTree V Q) : t.allPos.Nodup := by
  induction t with
  | leaf u v e => simp [allPos]
  | series l r ihl ihr =>
    simp only [allPos, List.nodup_cons, List.mem_append, List.mem_map, not_or, not_exists]
    refine ⟨⟨fun _ h ↦ List.cons_ne_nil _ _ h.2, fun _ h ↦ List.cons_ne_nil _ _ h.2⟩,
      List.nodup_append.mpr ⟨ihl.map (List.cons_injective), ihr.map (List.cons_injective), ?_⟩⟩
    intro x hx1 y hx2 hxy
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, rfl⟩ := hx2
    exact Bool.noConfusion (List.cons.inj hxy).1
  | parallel l r ihl ihr =>
    simp only [allPos, List.nodup_cons, List.mem_append, List.mem_map, not_or, not_exists]
    refine ⟨⟨fun _ h ↦ List.cons_ne_nil _ _ h.2, fun _ h ↦ List.cons_ne_nil _ _ h.2⟩,
      List.nodup_append.mpr ⟨ihl.map (List.cons_injective), ihr.map (List.cons_injective), ?_⟩⟩
    intro x hx1 y hx2 hxy
    simp only [List.mem_map] at hx1 hx2
    obtain ⟨_, _, rfl⟩ := hx1
    obtain ⟨_, _, rfl⟩ := hx2
    exact Bool.noConfusion (List.cons.inj hxy).1

/-- Finite set of all valid node positions in `t`. -/
def nodeFinset (t : SPTree V Q) : Finset (List Bool) :=
  t.allPos.toFinset

@[simp] theorem mem_nodeFinset (t : SPTree V Q) (p : List Bool) :
    p ∈ t.nodeFinset ↔ t.IsPos p := by
  simp [nodeFinset]

theorem isPos_of_prefix {t : SPTree V Q} {p q : List Bool} (hpq : p <+: q) (hq : t.IsPos q) :
    t.IsPos p := by
  obtain ⟨r, rfl⟩ := hpq
  cases hsub : t.subtree? p with
  | some s => simp [isPos_def, hsub]
  | none => simp [isPos_def, subtree?_append, hsub] at hq

theorem IsWellFormed.node {t : SPTree V Q} (ht : t.IsWellFormed) {p : List Bool}
    (hp : t.IsPos p) : (t.node p).IsWellFormed := by
  induction p generalizing t with
  | nil => simpa using ht
  | cons b p ih =>
    cases t with
    | leaf u v e => simp at hp
    | series l r =>
      cases b
      · rw [node_series_false l r p hp]; exact ih ht.left_of_series hp
      · rw [node_series_true l r p hp]; exact ih ht.right_of_series hp
    | parallel l r =>
      cases b
      · rw [node_parallel_false l r p hp]; exact ih ht.left_of_parallel hp
      · rw [node_parallel_true l r p hp]; exact ih ht.right_of_parallel hp

theorem IsPos.vertexSet_subset {t : SPTree V Q} {p : List Bool} (hp : t.IsPos p) :
    (t.node p).vertexSet ⊆ t.vertexSet := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases t with
    | leaf u v e => simp at hp
    | series l r =>
      cases b
      · rw [node_series_false l r p hp]; exact (ih hp).trans Set.subset_union_left
      · rw [node_series_true l r p hp]; exact (ih hp).trans Set.subset_union_right
    | parallel l r =>
      cases b
      · rw [node_parallel_false l r p hp]; exact (ih hp).trans Set.subset_union_left
      · rw [node_parallel_true l r p hp]; exact (ih hp).trans Set.subset_union_right

theorem IsPos.arrowSet_subset {t : SPTree V Q} {p : List Bool} (hp : t.IsPos p) :
    (t.node p).arrowSet ⊆ t.arrowSet := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases t with
    | leaf u v e => simp at hp
    | series l r =>
      cases b
      · rw [node_series_false l r p hp, arrowSet_series]; exact (ih hp).trans Set.subset_union_left
      · rw [node_series_true l r p hp, arrowSet_series]; exact (ih hp).trans Set.subset_union_right
    | parallel l r =>
      cases b
      · rw [node_parallel_false l r p hp, arrowSet_parallel]
        exact (ih hp).trans Set.subset_union_left
      · rw [node_parallel_true l r p hp, arrowSet_parallel]
        exact (ih hp).trans Set.subset_union_right

theorem IsWellFormed.innerVertices_node_subset {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p) : (t.node p).innerVertices ⊆ t.innerVertices := by
  induction p generalizing t with
  | nil => simp
  | cons b p ih =>
    cases t with
    | leaf u v e => simp at hp
    | series l r =>
      cases b
      · rw [node_series_false l r p hp]
        exact (ih ht.left_of_series hp).trans (ht.innerVertices_left_subset_series)
      · rw [node_series_true l r p hp]
        exact (ih ht.right_of_series hp).trans (ht.innerVertices_right_subset_series)
    | parallel l r =>
      cases b
      · rw [node_parallel_false l r p hp]
        refine (ih ht.left_of_parallel hp).trans ?_
        rw [ht.innerVertices_parallel]; exact Set.subset_union_left
      · rw [node_parallel_true l r p hp]
        refine (ih ht.right_of_parallel hp).trans ?_
        rw [ht.innerVertices_parallel]; exact Set.subset_union_right

theorem IsWellFormed.arrow_notMem_innerVertices_of_notMem {t : SPTree V Q} (ht : t.IsWellFormed)
    {p : List Bool} (hp : t.IsPos p) {a : Σ x y : V, Q x y}
    (ha : a ∈ t.arrowSet) (hna : a ∉ (t.node p).arrowSet) :
    a.1 ∉ (t.node p).innerVertices ∧ a.2.1 ∉ (t.node p).innerVertices := by
  induction p generalizing t with
  | nil => exact absurd ha (by simpa using hna)
  | cons b p ih =>
    cases t with
    | leaf u v e => simp at hp
    | series l r =>
      cases b
      · rw [node_series_false l r p hp] at hna ⊢
        rcases (arrowSet_series l r ▸ ha) with hal | har
        · exact ih ht.left_of_series hp hal hna
        · obtain ⟨h1, h2⟩ := ht.right_of_series.mem_vertexSet_of_mem_arrowSet har
          have hsub := ht.left_of_series.innerVertices_node_subset hp
          exact ⟨fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_series
              (hsub hc) h1,
            fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_series
              (hsub hc) h2⟩
      · rw [node_series_true l r p hp] at hna ⊢
        rcases (arrowSet_series l r ▸ ha) with hal | har
        · obtain ⟨h1, h2⟩ := ht.left_of_series.mem_vertexSet_of_mem_arrowSet hal
          have hsub := ht.right_of_series.innerVertices_node_subset hp
          exact ⟨fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_left_of_series
              (hsub hc) h1,
            fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_left_of_series
              (hsub hc) h2⟩
        · exact ih ht.right_of_series hp har hna
    | parallel l r =>
      cases b
      · rw [node_parallel_false l r p hp] at hna ⊢
        rcases (arrowSet_parallel l r ▸ ha) with hal | har
        · exact ih ht.left_of_parallel hp hal hna
        · obtain ⟨h1, h2⟩ := ht.right_of_parallel.mem_vertexSet_of_mem_arrowSet har
          have hsub := ht.left_of_parallel.innerVertices_node_subset hp
          exact ⟨fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_parallel
              (hsub hc) h1,
            fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_right_of_parallel
              (hsub hc) h2⟩
      · rw [node_parallel_true l r p hp] at hna ⊢
        rcases (arrowSet_parallel l r ▸ ha) with hal | har
        · obtain ⟨h1, h2⟩ := ht.left_of_parallel.mem_vertexSet_of_mem_arrowSet hal
          have hsub := ht.right_of_parallel.innerVertices_node_subset hp
          exact ⟨fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_left_of_parallel
              (hsub hc) h1,
            fun hc ↦ Set.disjoint_left.mp ht.disjoint_innerVertices_left_of_parallel
              (hsub hc) h2⟩
        · exact ih ht.right_of_parallel hp har hna

theorem IsWellFormed.disjoint_arrowSet_of_incomp {t : SPTree V Q} (ht : t.IsWellFormed)
    {p q : List Bool} (hp : t.IsPos p) (hq : t.IsPos q)
    (hpq : ¬ (p <+: q)) (hqp : ¬ (q <+: p)) :
    Disjoint (t.node p).arrowSet (t.node q).arrowSet := by
  induction p generalizing t q with
  | nil => exact absurd (List.nil_prefix) hpq
  | cons b p ih =>
    cases q with
    | nil => exact absurd (List.nil_prefix) hqp
    | cons b' q =>
      cases t with
      | leaf u v e => simp at hp
      | series l r =>
        cases b <;> cases b'
        · rw [node_series_false l r p hp, node_series_false l r q hq]
          exact ih ht.left_of_series hp hq (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · rw [node_series_false l r p hp, node_series_true l r q hq]
          exact ht.disjoint_arrowSet_series.mono (IsPos.arrowSet_subset hp)
            (IsPos.arrowSet_subset hq)
        · rw [node_series_true l r p hp, node_series_false l r q hq]
          exact ht.disjoint_arrowSet_series.symm.mono (IsPos.arrowSet_subset hp)
            (IsPos.arrowSet_subset hq)
        · rw [node_series_true l r p hp, node_series_true l r q hq]
          exact ih ht.right_of_series hp hq (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
      | parallel l r =>
        cases b <;> cases b'
        · rw [node_parallel_false l r p hp, node_parallel_false l r q hq]
          exact ih ht.left_of_parallel hp hq (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · rw [node_parallel_false l r p hp, node_parallel_true l r q hq]
          exact ht.disjoint_arrowSet_parallel.mono (IsPos.arrowSet_subset hp)
            (IsPos.arrowSet_subset hq)
        · rw [node_parallel_true l r p hp, node_parallel_false l r q hq]
          exact ht.disjoint_arrowSet_parallel.symm.mono (IsPos.arrowSet_subset hp)
            (IsPos.arrowSet_subset hq)
        · rw [node_parallel_true l r p hp, node_parallel_true l r q hq]
          exact ih ht.right_of_parallel hp hq (fun h ↦ hpq (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
            (fun h ↦ hqp (List.cons_prefix_cons.mpr ⟨rfl, h⟩))

theorem exists_leaf_pos_of_mem_arrowSet {t : SPTree V Q} {a : Σ x y : V, Q x y}
    (ha : a ∈ t.arrowSet) : ∃ p, t.IsPos p ∧ t.node p = leaf a.1 a.2.1 a.2.2 := by
  induction t with
  | leaf u v e =>
    simp only [arrowSet_leaf, Set.mem_singleton_iff] at ha
    subst ha; exact ⟨[], isPos_nil _, node_nil _⟩
  | series l r ihl ihr =>
    rcases (arrowSet_series l r ▸ ha) with hl | hr
    · obtain ⟨p, hp, hnode⟩ := ihl hl
      exact ⟨false :: p, hp, by simpa [hp] using hnode⟩
    · obtain ⟨p, hp, hnode⟩ := ihr hr
      exact ⟨true :: p, hp, by simpa [hp] using hnode⟩
  | parallel l r ihl ihr =>
    rcases (arrowSet_parallel l r ▸ ha) with hl | hr
    · obtain ⟨p, hp, hnode⟩ := ihl hl
      exact ⟨false :: p, hp, by simpa [hp] using hnode⟩
    · obtain ⟨p, hp, hnode⟩ := ihr hr
      exact ⟨true :: p, hp, by simpa [hp] using hnode⟩

end Positions

end SPTree

/-- Predicate asserting that `(V, Q)` is an edge-version two-terminal series–parallel digraph
with start node `u₀` and end node `v₀`. -/
def IsSeriesParallelDigraph {V : Type u} (Q : V → V → Type v) (u₀ v₀ : V) : Prop :=
  ∃ T : SPTree V Q, T.IsSPDecompFor u₀ v₀

theorem isSeriesParallelDigraph_def {V : Type u} (Q : V → V → Type v) (u₀ v₀ : V) :
    IsSeriesParallelDigraph Q u₀ v₀ ↔ ∃ T : SPTree V Q, T.IsSPDecompFor u₀ v₀ := Iff.rfl

/-! ### 4. Positive Witness -/

section Witness

private inductive spFin3Hom : Fin 3 → Fin 3 → Type
  | a01 : spFin3Hom 0 1
  | a12 : spFin3Hom 1 2
  | a02 : spFin3Hom 0 2

/-- Positive witness: a three-vertex diamond digraph built from series and parallel
compositions admits a complete `sp`-decomposition from `0` to `2`. -/
theorem exists_nontrivial_isSeriesParallelDigraph :
    ∃ (V : Type) (Q : V → V → Type) (u₀ v₀ : V),
      Nontrivial V ∧ IsSeriesParallelDigraph Q u₀ v₀ := by
  let l01 : SPTree (Fin 3) spFin3Hom := SPTree.leaf 0 1 spFin3Hom.a01
  let l12 : SPTree (Fin 3) spFin3Hom := SPTree.leaf 1 2 spFin3Hom.a12
  let l02 : SPTree (Fin 3) spFin3Hom := SPTree.leaf 0 2 spFin3Hom.a02
  let sNode : SPTree (Fin 3) spFin3Hom := SPTree.series l01 l12
  let T : SPTree (Fin 3) spFin3Hom := SPTree.parallel sNode l02
  refine ⟨Fin 3, spFin3Hom, 0, 2, inferInstance, T, ?_⟩
  have hwf_l01 : l01.IsWellFormed := SPTree.isWellFormed_leaf.mpr (by decide)
  have hwf_l12 : l12.IsWellFormed := SPTree.isWellFormed_leaf.mpr (by decide)
  have hwf_l02 : l02.IsWellFormed := SPTree.isWellFormed_leaf.mpr (by decide)
  have hwf_s : sNode.IsWellFormed := by
    refine ⟨hwf_l01, hwf_l12, rfl, ?_, ?_⟩
    · ext x; fin_cases x <;> simp [l01, l12]
    · rw [Set.disjoint_left]
      rintro ⟨x, y, e⟩ hx hy
      cases e <;> simp [l01, l12] at hx hy
  have hwf : T.IsWellFormed := by
    refine ⟨hwf_s, hwf_l02, rfl, rfl, ?_, ?_⟩
    · ext x; fin_cases x <;> simp [sNode, l01, l12, l02]
    · rw [Set.disjoint_left]
      rintro ⟨x, y, e⟩ hx hy
      cases e <;> simp [sNode, l01, l12, l02] at hx hy
  refine ⟨hwf, rfl, rfl, ?_, ?_⟩
  · ext x; fin_cases x <;> simp [T, sNode, l01, l12, l02]
  · ext ⟨x, y, e⟩
    cases e <;> simp [T, sNode, l01, l12, l02]

end Witness

end Combinatorics.Network
